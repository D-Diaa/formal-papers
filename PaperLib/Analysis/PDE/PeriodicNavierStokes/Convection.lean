module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes.FourierOperators
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding

import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Periodic Three-Dimensional Navier--Stokes Convection and Vortex-Stretching Estimates

This module develops subcritical (`Hˢ × Hˢ → L²`, `s > 3/4`) and tame (`Hˢ × L² → L²`, `s > 3/2`)
Sobolev multiplication, directional vector convection `(u · ∇) v`, skew-symmetry, the `L²`
uniqueness bound, the vorticity-convection commutator identity, and the `7/5`--`8/5` stretching
estimate on `𝕋³ = (ℝ / 2πℤ)³`.

## Main declarations

* Products: `PeriodicNavierStokes.prodConst`, `PeriodicNavierStokes.scalarMul`,
  `PeriodicNavierStokes.norm_scalarMul_le`, `PeriodicNavierStokes.scalarMul_eq_mul`,
  `PeriodicNavierStokes.scalarLInfMul`, `PeriodicNavierStokes.norm_scalarLInfMul_le`.
* Vector convection: `PeriodicNavierStokes.vecConvect`, `PeriodicNavierStokes.lInfConvect`,
  `PeriodicNavierStokes.norm_vecConvect_le`, `PeriodicNavierStokes.norm_lInfConvect_le`,
  `PeriodicNavierStokes.isRealValued_vecConvect`, `PeriodicNavierStokes.isRealValued_lInfConvect`.
* Skew-symmetry & uniqueness: `PeriodicNavierStokes.re_inner_vecConvect_self`,
  `PeriodicNavierStokes.re_inner_lInfConvect_self`,
  `PeriodicNavierStokes.abs_re_inner_vecConvect_divFree_le`.
* Vortex-stretching identity & `7/5`--`8/5` bound:
  `PeriodicNavierStokes.spectralCurl_vecConvect_coeff`,
  `PeriodicNavierStokes.spectralCurl_vecConvect`,
  `PeriodicNavierStokes.re_inner_vecNegLaplacian_vecConvect_eq`,
  `PeriodicNavierStokes.exists_norm_re_inner_vecNegLaplacian_vecConvect_le`.
-/

public section

noncomputable section

open PeriodicBox hiding mul mul_comm mul_assoc add_mul mul_add sub_mul mul_sub smul_mul mul_smul
  zero_mul mul_zero
open scoped ENNReal InnerProductSpace DiscreteConvolution

namespace PeriodicNavierStokes

/-! ### 1. Subcritical Sobolev Product and Tame `L∞` Multiplication -/

section ScalarProducts

/-- Subcritical `Hˢ × Hˢ → L²` (`s > 3/4`) Sobolev product constant
`C_prod(s) = ((2π)³)⁻¹/² (∑' k, (1 + |k|²) ^ (-2s))^(1/2)`. -/
def prodConst (s : ℝ) : ℝ := embeddingConst torusSides (2 * s)

theorem prodConst_def (s : ℝ) : prodConst s = embeddingConst torusSides (2 * s) := by rfl

theorem prodConst_nonneg (s : ℝ) : 0 ≤ prodConst s := embeddingConst_nonneg torusSides (2 * s)

/-- For `s > 3/4`, `prodConst s` is strictly positive. -/
theorem prodConst_pos {s : ℝ} (hs : 3 / 4 < s) : 0 < prodConst s :=
  embeddingConst_pos torusSides (by norm_num; linarith)

private theorem tsum_sq_sobolevWeight_mul_enorm (s : ℝ) (a : PeriodicBoxSobolev torusSides s) :
    ENNReal.ofReal (boxVol torusSides) *
        ∑' k, (ENNReal.ofReal (sobolevWeight torusSides s k) * ‖a.coeff k‖ₑ) ^ 2 =
      ENNReal.ofReal (‖a‖ ^ 2) := by
  have hs : HasSum (fun k ↦ boxVol torusSides *
      (sobolevWeight torusSides s k * ‖a.coeff k‖) ^ 2) (‖a‖ ^ 2) := by
    convert hasSum_norm_sq a using 2 with k; rw [mul_pow, sobolevWeight_sq, mul_assoc]
  rw [← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (boxVol_pos torusSides).le (sq_nonneg _))
      hs.summable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_mul (boxVol_pos torusSides).le,
    ENNReal.ofReal_pow (mul_nonneg (sobolevWeight_nonneg _ _ _) (norm_nonneg _)),
    ENNReal.ofReal_mul (sobolevWeight_nonneg _ _ _), ofReal_norm]

private def mkL2Conv (c : (Fin 3 → ℤ) → ℂ) {B : ℝ}
    (hle : ENNReal.ofReal (boxVol torusSides) * ∑' k, ‖c k‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2)) :
    PeriodicBoxSobolev torusSides 0 where
  coeff := c
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    have h1 : ∑' k, ENNReal.ofReal ((normWeight torusSides 0 k * ‖c k‖) ^ 2) ≤
        ENNReal.ofReal (B ^ 2) := by
      refine le_trans (le_of_eq ?_) hle
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg _ _ _) (norm_nonneg _)),
        ENNReal.ofReal_mul (normWeight_nonneg _ _ _), mul_pow,
        ← ENNReal.ofReal_pow (normWeight_nonneg _ _ _), normWeight_sq, Real.rpow_zero, mul_one,
        ofReal_norm]
    have hsum := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).congr
      fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    convert hsum using 1
    ext k; simp [ENNReal.toReal_ofNat, Real.norm_of_nonneg (normWeight_nonneg _ _ _)]

private theorem norm_mkL2Conv_le {c : (Fin 3 → ℤ) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ENNReal.ofReal (boxVol torusSides) * ∑' k, ‖c k‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2)) :
    ‖mkL2Conv c hle‖ ≤ B := by
  have h0 := tsum_sq_sobolevWeight_mul_enorm 0 (mkL2Conv c hle)
  simp only [sobolevWeight_zero_left, ENNReal.ofReal_one, one_mul] at h0
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 (h0.symm.trans_le hle))

private theorem ennreal_inner_le_l2 {ι : Type*} (f g : ι → ℝ≥0∞) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, g i ^ 2) ^ (1 / 2 : ℝ) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (ENNReal.inner_le_Lp_mul_Lq s f g Real.HolderConjugate.two_two).trans ?_
  simp only [ENNReal.rpow_two]; gcongr <;> exact sum_le_tsum s

private theorem tsum_sq_scalarConv_enorm_le {s : ℝ} (hs : 3 / 4 < s)
    (a b : PeriodicBoxSobolev torusSides s) :
    ENNReal.ofReal (boxVol torusSides) *
        ∑' k, (∑' m : Fin 3 → ℤ, ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ) ^ 2 ≤
      ENNReal.ofReal ((prodConst s * ‖a‖ * ‖b‖) ^ 2) := by
  set S : ℝ≥0∞ := ∑' k : Fin 3 → ℤ, ENNReal.ofReal ((1 + freqSq torusSides k) ^ (-(2 * s)))
  let α := fun m ↦ ENNReal.ofReal (sobolevWeight torusSides s m) * ‖a.coeff m‖ₑ
  let β := fun m ↦ ENNReal.ofReal (sobolevWeight torusSides s m) * ‖b.coeff m‖ₑ
  have h1pos (n : Fin 3 → ℤ) : 0 ≤ (1 + freqSq torusSides n) ^ (-(2 * s)) :=
    Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides n]) _
  have hpt (k : Fin 3 → ℤ) :
      (∑' m : Fin 3 → ℤ, ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ) ^ 2 ≤
        S * ∑' m, α m ^ 2 * β (k - m) ^ 2 := by
    let f : (Fin 3 → ℤ) → ℝ≥0∞ := fun m ↦
      ENNReal.ofReal (sobolevWeight torusSides (-s) m * sobolevWeight torusSides (-s) (k - m))
    let g : (Fin 3 → ℤ) → ℝ≥0∞ := fun m ↦ α m * β (k - m)
    have hw (n : Fin 3 → ℤ) :
        ENNReal.ofReal (sobolevWeight torusSides (-s) n) *
          ENNReal.ofReal (sobolevWeight torusSides s n) = 1 := by
      rw [← ENNReal.ofReal_mul (sobolevWeight_nonneg _ _ _), ← sobolevWeight_add,
        neg_add_cancel, sobolevWeight_zero_left, ENNReal.ofReal_one]
    have hfg (m : Fin 3 → ℤ) : ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ = f m * g m := by
      simp only [f, g, α, β, ENNReal.ofReal_mul (sobolevWeight_nonneg _ _ _)]
      calc ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ
          = (ENNReal.ofReal (sobolevWeight torusSides (-s) m) *
              ENNReal.ofReal (sobolevWeight torusSides s m)) * ‖a.coeff m‖ₑ *
            ((ENNReal.ofReal (sobolevWeight torusSides (-s) (k - m)) *
              ENNReal.ofReal (sobolevWeight torusSides s (k - m))) * ‖b.coeff (k - m)‖ₑ) := by
            rw [hw m, hw (k - m), one_mul, one_mul]
        _ = _ := by ring
    have hf_le (m : Fin 3 → ℤ) : f m ^ 2 ≤
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 + freqSq torusSides m) ^ (-(2 * s))) +
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 + freqSq torusSides (k - m)) ^ (-(2 * s))) := by
      have hsq (n : Fin 3 → ℤ) : (sobolevWeight torusSides (-s) n ^ 2) ^ 2 =
          (1 + freqSq torusSides n) ^ (-(2 * s)) := by
        rw [sobolevWeight_sq, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by linarith [freqSq_nonneg torusSides n])]
        congr 1; push_cast; ring
      have ham : (sobolevWeight torusSides (-s) m * sobolevWeight torusSides (-s) (k - m)) ^ 2 ≤
          2⁻¹ * (1 + freqSq torusSides m) ^ (-(2 * s)) +
          2⁻¹ * (1 + freqSq torusSides (k - m)) ^ (-(2 * s)) := by
        rw [mul_pow, ← hsq m, ← hsq (k - m)]
        linarith [two_mul_le_add_sq (sobolevWeight torusSides (-s) m ^ 2)
          (sobolevWeight torusSides (-s) (k - m) ^ 2)]
      have htwo : (0 : ℝ) ≤ 2⁻¹ := by norm_num
      have hle := ENNReal.ofReal_le_ofReal ham
      rw [ENNReal.ofReal_pow (mul_nonneg (sobolevWeight_nonneg _ _ _)
          (sobolevWeight_nonneg _ _ _)),
        ENNReal.ofReal_add (mul_nonneg htwo (h1pos m)) (mul_nonneg htwo (h1pos (k - m))),
        ENNReal.ofReal_mul htwo, ENNReal.ofReal_mul htwo,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at hle
      exact hle
    have hSf : ∑' m, f m ^ 2 ≤ S := by
      have hshift : (∑' m : Fin 3 → ℤ,
          ENNReal.ofReal ((1 + freqSq torusSides (k - m)) ^ (-(2 * s)))) = S :=
        (Equiv.subLeft k).tsum_eq fun n ↦ ENNReal.ofReal ((1 + freqSq torusSides n) ^ (-(2 * s)))
      refine (tsum_le_tsum hf_le).trans_eq ?_
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hshift]
      simp only [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, S]
    have hCS : (∑' m, f m * g m) ^ 2 ≤ (∑' m, f m ^ 2) * ∑' m, g m ^ 2 := by
      calc (∑' m, f m * g m) ^ 2
          ≤ ((∑' m, f m ^ 2) ^ (1 / 2 : ℝ) * (∑' m, g m ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
            gcongr; exact ennreal_inner_le_l2 f g
        _ = (∑' m, f m ^ 2) * ∑' m, g m ^ 2 := by
            rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]; norm_num
    simp_rw [hfg]
    exact hCS.trans (mul_le_mul' hSf (tsum_le_tsum fun m ↦ by simp [g, mul_pow]))
  have hS : S = ENNReal.ofReal (∑' k : Fin 3 → ℤ, (1 + freqSq torusSides k) ^ (-(2 * s))) :=
    (ENNReal.ofReal_tsum_of_nonneg h1pos
      (summable_inv_one_add_freqSq_rpow torusSides (by norm_num; linarith))).symm
  have hV : ENNReal.ofReal (boxVol torusSides) * ENNReal.ofReal (boxVol torusSides)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (boxVol_pos torusSides).le,
      mul_inv_cancel₀ (boxVol_pos torusSides).ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal (boxVol torusSides) *
          ∑' k, (∑' m : Fin 3 → ℤ, ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ) ^ 2
      ≤ ENNReal.ofReal (boxVol torusSides) * ∑' k, S * ∑' m, α m ^ 2 * β (k - m) ^ 2 := by
        gcongr with k; exact hpt k
    _ = ENNReal.ofReal (boxVol torusSides) * (S * ((∑' m, α m ^ 2) * ∑' n, β n ^ 2)) := by
        congr 1; rw [ENNReal.tsum_mul_left]; congr 1; rw [_root_.tsum_comm]
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun m ↦ by
          rw [ENNReal.tsum_mul_left, ← (Equiv.subRight m).tsum_eq fun n ↦ β n ^ 2]; rfl
    _ = (ENNReal.ofReal (boxVol torusSides)⁻¹ * S) *
          (ENNReal.ofReal (boxVol torusSides) * ∑' m, α m ^ 2) *
          (ENNReal.ofReal (boxVol torusSides) * ∑' n, β n ^ 2) := by
        calc ENNReal.ofReal (boxVol torusSides) * (S * ((∑' m, α m ^ 2) * ∑' n, β n ^ 2))
            = (ENNReal.ofReal (boxVol torusSides) * ENNReal.ofReal (boxVol torusSides)⁻¹) *
                (ENNReal.ofReal (boxVol torusSides) * S * (∑' m, α m ^ 2) * ∑' n, β n ^ 2) := by
              rw [hV, one_mul]; ring
          _ = _ := by ring
    _ = ENNReal.ofReal ((prodConst s * ‖a‖ * ‖b‖) ^ 2) := by
        rw [hS, tsum_sq_sobolevWeight_mul_enorm s a, tsum_sq_sobolevWeight_mul_enorm s b,
          ← ENNReal.ofReal_mul (inv_nonneg.2 (boxVol_pos torusSides).le),
          ← embeddingConst_sq torusSides (2 * s), ← prodConst_def,
          ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        congr 1; ring

private theorem summable_norm_sq_of_nonneg {s : ℝ} (hs : 0 ≤ s)
    (a : PeriodicBoxSobolev torusSides s) : Summable fun m : Fin 3 → ℤ ↦ ‖a.coeff m‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    ((hasSum_norm_sq a).summable.mul_left (boxVol torusSides)⁻¹)
  have h1m : 1 ≤ (1 + freqSq torusSides m) ^ s :=
    Real.one_le_rpow (le_add_of_nonneg_right (freqSq_nonneg _ _)) hs
  exact (le_inv_mul_iff₀ (boxVol_pos torusSides)).2 <| by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1m (boxVol_pos torusSides).le) (sq_nonneg ‖a.coeff m‖)
    simpa [mul_one] using hmul

private theorem summable_coeff_mul_sub {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂)
    (a : PeriodicBoxSobolev torusSides s₁) (b : PeriodicBoxSobolev torusSides s₂)
    (k : Fin 3 → ℤ) : Summable fun m : Fin 3 → ℤ ↦ a.coeff m * b.coeff (k - m) := by
  refine ((summable_norm_sq_of_nonneg h1 a).add
    ((Equiv.subLeft k).summable_iff.2 (summable_norm_sq_of_nonneg h2 b))).of_norm_bounded
    fun m ↦ by
      simp only [Function.comp_apply, Equiv.subLeft_apply, norm_mul]
      nlinarith [sq_nonneg (‖a.coeff m‖ - ‖b.coeff (k - m)‖)]

private theorem enorm_conv_tsum_le {u v : (Fin 3 → ℤ) → ℂ} {B : ℝ}
    (hle : ENNReal.ofReal (boxVol torusSides) *
      ∑' k, (∑' m : Fin 3 → ℤ, ‖u m‖ₑ * ‖v (k - m)‖ₑ) ^ 2 ≤ ENNReal.ofReal (B ^ 2)) :
    ENNReal.ofReal (boxVol torusSides) * ∑' k, ‖∑' m : Fin 3 → ℤ, u m * v (k - m)‖ₑ ^ 2 ≤
      ENNReal.ofReal (B ^ 2) := by
  refine le_trans ?_ hle
  gcongr with k
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun m ↦ by rw [eNorm_mul])

/-- Subcritical Fourier convolution product `Hˢ × Hˢ → L²` for `s > 3/4`. -/
def scalarMul {s : ℝ} (hs : 3 / 4 < s) (a b : PeriodicBoxSobolev torusSides s) :
    PeriodicBoxSobolev torusSides 0 :=
  mkL2Conv (fun k ↦ ∑' m : Fin 3 → ℤ, a.coeff m * b.coeff (k - m))
    (enorm_conv_tsum_le (tsum_sq_scalarConv_enorm_le hs a b))

theorem scalarMul_def {s : ℝ} (hs : 3 / 4 < s) (a b : PeriodicBoxSobolev torusSides s) :
    (scalarMul hs a b).coeff = fun k ↦ ∑' m : Fin 3 → ℤ, a.coeff m * b.coeff (k - m) := by rfl

@[simp, grind =] theorem scalarMul_coeff {s : ℝ} (hs : 3 / 4 < s)
    (a b : PeriodicBoxSobolev torusSides s) (k : Fin 3 → ℤ) :
    (scalarMul hs a b).coeff k = ∑' m : Fin 3 → ℤ, a.coeff m * b.coeff (k - m) := by rfl

/-- Subcritical bilinear product estimate: `‖scalarMul hs a b‖ ≤ prodConst s * ‖a‖ * ‖b‖`. -/
theorem norm_scalarMul_le {s : ℝ} (hs : 3 / 4 < s) (a b : PeriodicBoxSobolev torusSides s) :
    ‖scalarMul hs a b‖ ≤ prodConst s * ‖a‖ * ‖b‖ :=
  norm_mkL2Conv_le (mul_nonneg (mul_nonneg (prodConst_nonneg s) (norm_nonneg a)) (norm_nonneg b)) _

theorem scalarMul_comm {s : ℝ} (hs : 3 / 4 < s) (a b : PeriodicBoxSobolev torusSides s) :
    scalarMul hs a b = scalarMul hs b a := by
  ext k; simp only [scalarMul_coeff]
  rw [← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun m ↦ by simp [_root_.mul_comm]

theorem scalarMul_add {s : ℝ} (hs : 3 / 4 < s) (a b c : PeriodicBoxSobolev torusSides s) :
    scalarMul hs a (b + c) = scalarMul hs a b + scalarMul hs a c := by
  ext k; simp only [scalarMul_coeff, add_coeff, mul_add]
  exact (summable_coeff_mul_sub (by linarith) (by linarith) a b k).tsum_add
    (summable_coeff_mul_sub (by linarith) (by linarith) a c k)

theorem add_scalarMul {s : ℝ} (hs : 3 / 4 < s) (a b c : PeriodicBoxSobolev torusSides s) :
    scalarMul hs (a + b) c = scalarMul hs a c + scalarMul hs b c := by
  ext k; simp only [scalarMul_coeff, add_coeff, add_mul]
  exact (summable_coeff_mul_sub (by linarith) (by linarith) a c k).tsum_add
    (summable_coeff_mul_sub (by linarith) (by linarith) b c k)

theorem scalarMul_smul {s : ℝ} (hs : 3 / 4 < s) (c : ℂ)
    (a b : PeriodicBoxSobolev torusSides s) : scalarMul hs a (c • b) = c • scalarMul hs a b := by
  ext k; simp only [scalarMul_coeff, smul_coeff, mul_left_comm, tsum_mul_left]

theorem smul_scalarMul {s : ℝ} (hs : 3 / 4 < s) (c : ℂ)
    (a b : PeriodicBoxSobolev torusSides s) : scalarMul hs (c • a) b = c • scalarMul hs a b := by
  ext k; simp only [scalarMul_coeff, smul_coeff, mul_assoc, tsum_mul_left]

private theorem conj_conv_coeff {s₁ s₂ : ℝ} (a : PeriodicBoxSobolev torusSides s₁)
    (b : PeriodicBoxSobolev torusSides s₂) (k : Fin 3 → ℤ) :
    starRingEnd ℂ (∑' m : Fin 3 → ℤ, a.coeff m * b.coeff (k - m)) =
      ∑' m : Fin 3 → ℤ, (conj a).coeff m * (conj b).coeff (-k - m) := by
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, conj_coeff]
  rw [show k - -m = -(-k - m) by ext j; simp [Pi.sub_apply, Pi.neg_apply]; ring]

theorem conj_scalarMul {s : ℝ} (hs : 3 / 4 < s) (a b : PeriodicBoxSobolev torusSides s) :
    conj (scalarMul hs a b) = scalarMul hs (conj a) (conj b) := by
  ext k; simp only [conj_coeff, scalarMul_coeff, conj_conv_coeff, neg_neg]

/-- For `s > 3/2`, `scalarMul` coincides with the inclusion into `L²` of `PeriodicBox.mul`. -/
theorem scalarMul_eq_mul {s : ℝ} (hs : 3 / 2 < s) (a b : PeriodicBoxSobolev torusSides s) :
    scalarMul (by linarith : 3 / 4 < s) a b =
      inclusion (by linarith : (0 : ℝ) ≤ s) (PeriodicBox.mul (by norm_num; linarith) a b) := by
  ext k; simp

private theorem tsum_sq_lInfConv_enorm_le {s : ℝ} (hs : 3 / 2 < s)
    (a : PeriodicBoxSobolev torusSides s) (b : PeriodicBoxSobolev torusSides 0) :
    ENNReal.ofReal (boxVol torusSides) *
        ∑' k, (∑' m : Fin 3 → ℤ, ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ) ^ 2 ≤
      ENNReal.ofReal ((embeddingConst torusSides s * ‖a‖ * ‖b‖) ^ 2) := by
  let α := fun m ↦ ‖a.coeff m‖ₑ
  let β := fun m ↦ ‖b.coeff m‖ₑ
  have hpt (k : Fin 3 → ℤ) :
      (∑' m : Fin 3 → ℤ, ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ) = (α ⋆ᵣ₊ β) k := by
    rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]
    exact tsum_congr fun m ↦ by simp [α, β]
  have ha : ∑' m, α m ≤ ENNReal.ofReal (embeddingConst torusSides s * ‖a‖) := by
    rw [show (∑' m, α m) = ENNReal.ofReal (∑' m, ‖a.coeff m‖) from by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (summable_norm_coeff (by norm_num; linarith) a)]
      exact tsum_congr fun m ↦ (ofReal_norm _).symm]
    exact ENNReal.ofReal_le_ofReal (tsum_norm_coeff_le (by norm_num; linarith) a)
  have hb : ENNReal.ofReal (boxVol torusSides) * ∑' m, β m ^ 2 = ENNReal.ofReal (‖b‖ ^ 2) := by
    simpa only [sobolevWeight_zero_left, ENNReal.ofReal_one, one_mul] using
      tsum_sq_sobolevWeight_mul_enorm 0 b
  calc ENNReal.ofReal (boxVol torusSides) *
          ∑' k, (∑' m : Fin 3 → ℤ, ‖a.coeff m‖ₑ * ‖b.coeff (k - m)‖ₑ) ^ 2
      = ENNReal.ofReal (boxVol torusSides) * ∑' k, (α ⋆ᵣ₊ β) k ^ 2 := by simp_rw [hpt]
    _ ≤ ENNReal.ofReal (boxVol torusSides) * ((∑' m, α m) ^ 2 * ∑' m, β m ^ 2) := by
        gcongr; exact DiscreteConvolution.tsum_addRingConvolution_sq_le' α β
    _ = (∑' m, α m) ^ 2 * (ENNReal.ofReal (boxVol torusSides) * ∑' m, β m ^ 2) := by ring
    _ ≤ ENNReal.ofReal (embeddingConst torusSides s * ‖a‖) ^ 2 * ENNReal.ofReal (‖b‖ ^ 2) := by
        rw [hb]; gcongr
    _ = ENNReal.ofReal ((embeddingConst torusSides s * ‖a‖ * ‖b‖) ^ 2) := by
        rw [← ENNReal.ofReal_pow (mul_nonneg (embeddingConst_nonneg _ _) (norm_nonneg _)),
          ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring

/-- Tame `Hˢ × L² → L²` multiplication for `s > 3/2`. -/
def scalarLInfMul {s : ℝ} (hs : 3 / 2 < s) (a : PeriodicBoxSobolev torusSides s)
    (b : PeriodicBoxSobolev torusSides 0) : PeriodicBoxSobolev torusSides 0 :=
  mkL2Conv (fun k ↦ ∑' m : Fin 3 → ℤ, a.coeff m * b.coeff (k - m))
    (enorm_conv_tsum_le (tsum_sq_lInfConv_enorm_le hs a b))

theorem scalarLInfMul_def {s : ℝ} (hs : 3 / 2 < s) (a : PeriodicBoxSobolev torusSides s)
    (b : PeriodicBoxSobolev torusSides 0) :
    (scalarLInfMul hs a b).coeff = fun k ↦ ∑' m : Fin 3 → ℤ, a.coeff m * b.coeff (k - m) := by rfl

@[simp, grind =] theorem scalarLInfMul_coeff {s : ℝ} (hs : 3 / 2 < s)
    (a : PeriodicBoxSobolev torusSides s) (b : PeriodicBoxSobolev torusSides 0) (k : Fin 3 → ℤ) :
    (scalarLInfMul hs a b).coeff k = ∑' m : Fin 3 → ℤ, a.coeff m * b.coeff (k - m) := by rfl

/-- Tame `L∞` product bound: `‖scalarLInfMul hs a b‖ ≤ embeddingConst torusSides s * ‖a‖ * ‖b‖`. -/
theorem norm_scalarLInfMul_le {s : ℝ} (hs : 3 / 2 < s) (a : PeriodicBoxSobolev torusSides s)
    (b : PeriodicBoxSobolev torusSides 0) :
    ‖scalarLInfMul hs a b‖ ≤ embeddingConst torusSides s * ‖a‖ * ‖b‖ :=
  norm_mkL2Conv_le (mul_nonneg (mul_nonneg (embeddingConst_nonneg _ _) (norm_nonneg _))
    (norm_nonneg _)) _

end ScalarProducts

/-! ### 2. Vector Convection Operators `(u · ∇) v` -/

section VectorConvection

/-- Directional vector convection `(u · ∇) v : Hˢ × Hˢ⁺¹ → L²` (`s > 3/4`). -/
def vecConvect {s : ℝ} (hs : 3 / 4 < s) (u : VecSobolev s) (v : VecSobolev (s + 1)) :
    VecSobolev 0 :=
  ofComponents fun i ↦ ∑ j : Fin 3,
    scalarMul hs (u j) (inclusion (by linarith : s ≤ s + 1 - 1) (spectralGrad j v i))

theorem vecConvect_def {s : ℝ} (hs : 3 / 4 < s) (u : VecSobolev s) (v : VecSobolev (s + 1)) :
    vecConvect hs u v = ofComponents fun i ↦ ∑ j : Fin 3,
      scalarMul hs (u j) (inclusion (by linarith : s ≤ s + 1 - 1) (spectralGrad j v i)) := by rfl

@[simp, grind =] theorem vecCoeff_vecConvect {s : ℝ} (hs : 3 / 4 < s) (u : VecSobolev s)
    (v : VecSobolev (s + 1)) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (vecConvect hs u v) k i = ∑ j : Fin 3, ∑' m : Fin 3 → ℤ,
      vecCoeff u m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff v (k - m) i) := by
  simp only [vecConvect_def, vecCoeff_ofComponents, sum_coeff, scalarMul_coeff, inclusion_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ tsum_congr fun m ↦ ?_
  rw [← vecCoeff_def, ← vecCoeff_def, vecCoeff_spectralGrad]

/-- Tame directional vector convection `(u · ∇) v : Hˢ × H¹ → L²` (`s > 3/2`). -/
def lInfConvect {s : ℝ} (hs : 3 / 2 < s) (u : VecSobolev s) (v : VecSobolev 1) : VecSobolev 0 :=
  ofComponents fun i ↦ ∑ j : Fin 3,
    scalarLInfMul hs (u j) (inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1) (spectralGrad j v i))

theorem lInfConvect_def {s : ℝ} (hs : 3 / 2 < s) (u : VecSobolev s) (v : VecSobolev 1) :
    lInfConvect hs u v = ofComponents fun i ↦ ∑ j : Fin 3,
      scalarLInfMul hs (u j) (inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1) (spectralGrad j v i)) := by
  rfl

@[simp, grind =] theorem vecCoeff_lInfConvect {s : ℝ} (hs : 3 / 2 < s) (u : VecSobolev s)
    (v : VecSobolev 1) (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (lInfConvect hs u v) k i = ∑ j : Fin 3, ∑' m : Fin 3 → ℤ,
      vecCoeff u m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff v (k - m) i) := by
  simp only [lInfConvect_def, vecCoeff_ofComponents, sum_coeff, scalarLInfMul_coeff,
    inclusion_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ tsum_congr fun m ↦ ?_
  rw [← vecCoeff_def, ← vecCoeff_def, vecCoeff_spectralGrad]

private theorem norm_convect_sum_le {s t C : ℝ} (hC : 0 ≤ C) (u : VecSobolev s)
    (v : VecSobolev t) {f : Fin 3 → Fin 3 → PeriodicBoxSobolev torusSides 0}
    (hf : ∀ j i, ‖f j i‖ ≤ C * ‖u j‖ * ‖(spectralGrad j v) i‖) :
    ‖ofComponents fun i ↦ ∑ j : Fin 3, f j i‖ ≤ 3 * C * ‖u‖ * ‖v‖ := by
  rw [show (ofComponents fun i ↦ ∑ j : Fin 3, f j i) = ∑ j : Fin 3, ofComponents (f j) from
    vecSobolev_ext fun k i ↦ by simp [vecCoeff_def]]
  refine (norm_sum_le _ _).trans ?_
  have hterm (j : Fin 3) : ‖ofComponents (f j)‖ ≤ C * ‖u‖ * ‖v‖ := by
    have huj : ‖u j‖ ≤ ‖u‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [vecSobolev_norm_sq_eq_sum]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (Finset.mem_univ j)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [vecSobolev_norm_sq_eq_sum]
    calc ∑ i : Fin 3, ‖(ofComponents (f j)) i‖ ^ 2
        ≤ ∑ i : Fin 3, (C * ‖u‖ * ‖(spectralGrad j v) i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [ofComponents_apply]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hf j i).trans (by gcongr)) 2
      _ = (C * ‖u‖) ^ 2 * ‖spectralGrad j v‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum, ← vecSobolev_norm_sq_eq_sum]
      _ ≤ (C * ‖u‖) ^ 2 * ‖v‖ ^ 2 := by gcongr; exact norm_spectralGrad_le j v
      _ = (C * ‖u‖ * ‖v‖) ^ 2 := by ring
  calc ∑ j : Fin 3, ‖ofComponents (f j)‖
      ≤ ∑ _j : Fin 3, C * ‖u‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 3 * C * ‖u‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Subcritical vector convection estimate: `‖vecConvect hs u v‖ ≤ 3 * prodConst s * ‖u‖ * ‖v‖`. -/
theorem norm_vecConvect_le {s : ℝ} (hs : 3 / 4 < s) (u : VecSobolev s) (v : VecSobolev (s + 1)) :
    ‖vecConvect hs u v‖ ≤ 3 * prodConst s * ‖u‖ * ‖v‖ :=
  norm_convect_sum_le (prodConst_nonneg s) u v fun _ _ ↦ (norm_scalarMul_le hs _ _).trans <|
    mul_le_mul_of_nonneg_left (norm_inclusion_le _ _)
      (mul_nonneg (prodConst_nonneg s) (norm_nonneg _))

/-- Tame vector convection estimate:
`‖lInfConvect hs u v‖ ≤ 3 * embeddingConst torusSides s * ‖u‖ * ‖v‖`. -/
theorem norm_lInfConvect_le {s : ℝ} (hs : 3 / 2 < s) (u : VecSobolev s) (v : VecSobolev 1) :
    ‖lInfConvect hs u v‖ ≤ 3 * embeddingConst torusSides s * ‖u‖ * ‖v‖ :=
  norm_convect_sum_le (embeddingConst_nonneg _ _) u v fun _ _ ↦
    (norm_scalarLInfMul_le hs _ _).trans <| mul_le_mul_of_nonneg_left (norm_inclusion_le _ _)
      (mul_nonneg (embeddingConst_nonneg _ _) (norm_nonneg _))

private theorem isRealValued_convect_of_coeff {s₁ s₂ : ℝ} {u : VecSobolev s₁}
    (hu : IsRealValued u) {v : VecSobolev s₂} (hv : IsRealValued v) {w : VecSobolev 0}
    (hw : ∀ k i, vecCoeff w k i = ∑ j : Fin 3, ∑' m : Fin 3 → ℤ,
      vecCoeff u m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff v (k - m) i)) :
    IsRealValued w := (isRealValued_iff w).2 fun k i ↦ by
  simp only [hw, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have h1 : -k - -m = -(k - m) := by ext r; simp [Pi.sub_apply, Pi.neg_apply]; ring
  have h2 : (((-(k - m)) j : ℝ) : ℂ) = -(((k - m) j : ℝ) : ℂ) := by simp [Pi.neg_apply]
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [(isRealValued_iff u).1 hu m j, h1, (isRealValued_iff v).1 hv (k - m) i, h2]
  ring

theorem isRealValued_vecConvect {s : ℝ} (hs : 3 / 4 < s) {u : VecSobolev s}
    {v : VecSobolev (s + 1)} (hu : IsRealValued u) (hv : IsRealValued v) :
    IsRealValued (vecConvect hs u v) :=
  isRealValued_convect_of_coeff hu hv (vecCoeff_vecConvect hs u v)

theorem isRealValued_lInfConvect {s : ℝ} (hs : 3 / 2 < s) {u : VecSobolev s} {v : VecSobolev 1}
    (hu : IsRealValued u) (hv : IsRealValued v) : IsRealValued (lInfConvect hs u v) :=
  isRealValued_convect_of_coeff hu hv (vecCoeff_lInfConvect hs u v)

theorem vecConvect_add_left {s : ℝ} (hs : 3 / 4 < s) (u₁ u₂ : VecSobolev s)
    (v : VecSobolev (s + 1)) :
    vecConvect hs (u₁ + u₂) v = vecConvect hs u₁ v + vecConvect hs u₂ v :=
  vecSobolev_ext fun k i ↦ by
    simp [vecConvect_def, add_scalarMul, Finset.sum_add_distrib]

theorem vecConvect_add_right {s : ℝ} (hs : 3 / 4 < s) (u : VecSobolev s)
    (v₁ v₂ : VecSobolev (s + 1)) :
    vecConvect hs u (v₁ + v₂) = vecConvect hs u v₁ + vecConvect hs u v₂ :=
  vecSobolev_ext fun k i ↦ by
    simp [vecConvect_def, scalarMul_add, Finset.sum_add_distrib]

theorem vecConvect_smul_left {s : ℝ} (hs : 3 / 4 < s) (c : ℂ) (u : VecSobolev s)
    (v : VecSobolev (s + 1)) : vecConvect hs (c • u) v = c • vecConvect hs u v :=
  vecSobolev_ext fun k i ↦ by simp [vecConvect_def, smul_scalarMul, Finset.mul_sum]

theorem vecConvect_smul_right {s : ℝ} (hs : 3 / 4 < s) (c : ℂ) (u : VecSobolev s)
    (v : VecSobolev (s + 1)) : vecConvect hs u (c • v) = c • vecConvect hs u v :=
  vecSobolev_ext fun k i ↦ by simp [vecConvect_def, scalarMul_smul, Finset.mul_sum]

@[simp] theorem vecConvect_zero_left {s : ℝ} (hs : 3 / 4 < s) (v : VecSobolev (s + 1)) :
    vecConvect hs 0 v = 0 := by simpa using vecConvect_smul_left hs 0 0 v

@[simp] theorem vecConvect_zero_right {s : ℝ} (hs : 3 / 4 < s) (u : VecSobolev s) :
    vecConvect hs u 0 = 0 := by simpa using vecConvect_smul_right hs 0 u 0

theorem vecConvect_sub_left {s : ℝ} (hs : 3 / 4 < s) (u₁ u₂ : VecSobolev s)
    (v : VecSobolev (s + 1)) :
    vecConvect hs (u₁ - u₂) v = vecConvect hs u₁ v - vecConvect hs u₂ v := by
  rw [sub_eq_add_neg, vecConvect_add_left, show -u₂ = (-1 : ℂ) • u₂ by simp,
    vecConvect_smul_left, neg_one_smul, sub_eq_add_neg]

theorem vecConvect_sub_right {s : ℝ} (hs : 3 / 4 < s) (u : VecSobolev s)
    (v₁ v₂ : VecSobolev (s + 1)) :
    vecConvect hs u (v₁ - v₂) = vecConvect hs u v₁ - vecConvect hs u v₂ := by
  rw [sub_eq_add_neg, vecConvect_add_right, show -v₂ = (-1 : ℂ) • v₂ by simp,
    vecConvect_smul_right, neg_one_smul, sub_eq_add_neg]

end VectorConvection

/-! ### 3. Skew-Symmetry, Uniqueness Bound, and Vortex-Stretching Identities -/

section SkewSymmetryAndVorticity

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private theorem enorm_conj_complex (z : ℂ) : ‖starRingEnd ℂ z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]

private theorem summable_triple_of_enorm_conv {s₂ : ℝ} (h02 : 0 ≤ s₂)
    (v : VecSobolev s₂) (u dv : (Fin 3 → ℤ) → ℂ)
    (hconv : ENNReal.ofReal (boxVol torusSides) *
      ∑' k, (∑' m : Fin 3 → ℤ, ‖u (k - m)‖ₑ * ‖dv m‖ₑ) ^ 2 < ⊤) (i : Fin 3) :
    Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      starRingEnd ℂ (vecCoeff v p.1 i) * (u (p.1 - p.2) * dv p.2) := by
  refine Summable.of_norm <| tsum_eNorm_ne_top_iff_summable_norm.1 ?_
  have h1 : (∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
      ‖starRingEnd ℂ (vecCoeff v p.1 i) * (u (p.1 - p.2) * dv p.2)‖ₑ) =
      ∑' k, ‖vecCoeff v k i‖ₑ * ∑' m, ‖u (k - m)‖ₑ * ‖dv m‖ₑ := by
    rw [tsum_prod']; refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [eNorm_mul, eNorm_mul, enorm_conj_complex]
  have hV : ENNReal.ofReal (boxVol torusSides) ≠ 0 := (ENNReal.ofReal_pos.2 (boxVol_pos _)).ne'
  have hv0 : ∑' k, ‖vecCoeff v k i‖ₑ ^ 2 < ⊤ := by
    have hle := tsum_sq_sobolevWeight_mul_enorm 0 (inclusion h02 (v i))
    simp only [sobolevWeight_zero_left, ENNReal.ofReal_one, one_mul, inclusion_coeff] at hle
    have hlt : ENNReal.ofReal (boxVol torusSides) * ∑' k, ‖vecCoeff v k i‖ₑ ^ 2 < ⊤ := by
      simpa only [vecCoeff_def] using hle ▸ ENNReal.ofReal_lt_top
    rcases ENNReal.mul_lt_top_iff.1 hlt with ⟨_, h⟩ | h | h
    · exact h
    · exact absurd h hV
    · simp [h]
  have hc0 : ∑' k, (∑' m, ‖u (k - m)‖ₑ * ‖dv m‖ₑ) ^ 2 < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.1 hconv with ⟨_, h⟩ | h | h
    · exact h
    · exact absurd h hV
    · simp [h]
  rw [h1]
  exact (lt_of_le_of_lt (ennreal_inner_le_l2 _ _) (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hv0.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hc0.ne))).ne

private theorem inner_vec_eq_tsum_prod {s₂ : ℝ} (h02 : 0 ≤ s₂) (v : VecSobolev s₂)
    {w : VecSobolev 0} (F : Fin 3 → Fin 3 → (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℂ)
    (hw : ∀ k i, vecCoeff w k i = ∑ j : Fin 3, ∑' m : Fin 3 → ℤ, F i j (k, m))
    (hsumm : ∀ i j, Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      starRingEnd ℂ (vecCoeff v p.1 i) * F i j p) :
    ⟪vecInclusion h02 v, w⟫_ℂ = (((2 * Real.pi) ^ 3 : ℝ) : ℂ) *
      ∑ i : Fin 3, ∑ j : Fin 3, ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        starRingEnd ℂ (vecCoeff v p.1 i) * F i j p := by
  have hsum_k : HasSum (fun k ↦ (((2 * Real.pi) ^ 3 : ℝ) : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3,
      ∑' m : Fin 3 → ℤ, starRingEnd ℂ (vecCoeff v k i) * F i j (k, m))
      ⟪vecInclusion h02 v, w⟫_ℂ := by
    refine (hasSum_vecSobolev_inner (vecInclusion h02 v) w).congr_fun fun k ↦ ?_
    simp only [freqSq_torusSides, Real.rpow_zero, mul_one, vecInclusion_coeff, hw]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
  rw [← hsum_k.tsum_eq, tsum_mul_left]; congr 1
  rw [Summable.tsum_finsetSum (fun i _ ↦ summable_sum fun j _ ↦ (hsumm i j).prod)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun j _ ↦ (hsumm i j).prod)]
  exact Finset.sum_congr rfl fun j _ ↦ ((hsumm i j).tsum_prod).symm

private theorem re_inner_convect_self_aux {s₁ s₂ : ℝ} (h02 : 0 ≤ s₂)
    {u : VecSobolev s₁} (hreal : IsRealValued u) (hdiv : IsDivFree u)
    {v : VecSobolev s₂} {w : VecSobolev 0}
    (hw : ∀ k i, vecCoeff w k i = ∑ j : Fin 3, ∑' m : Fin 3 → ℤ,
      vecCoeff u (k - m) j * (Complex.I * ((m j : ℝ) : ℂ) * vecCoeff v m i))
    (hsumm : ∀ i j : Fin 3, Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      starRingEnd ℂ (vecCoeff v p.1 i) *
        (vecCoeff u (p.1 - p.2) j * (Complex.I * ((p.2 j : ℝ) : ℂ) * vecCoeff v p.2 i))) :
    (⟪vecInclusion h02 v, w⟫_ℂ).re = 0 := by
  let G : Fin 3 → Fin 3 → (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℂ := fun i j p ↦
    vecCoeff u (p.1 - p.2) j * (Complex.I * ((p.2 j : ℝ) : ℂ) * vecCoeff v p.2 i)
  rw [inner_vec_eq_tsum_prod h02 v G hw hsumm, Complex.re_ofReal_mul, Complex.re_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  set T : ℂ := ∑ j : Fin 3, ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
    starRingEnd ℂ (vecCoeff v p.1 i) * G i j p
  have hT : T = ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
      ∑ j : Fin 3, starRingEnd ℂ (vecCoeff v p.1 i) * G i j p :=
    (Summable.tsum_finsetSum fun j _ ↦ hsumm i j).symm
  have hconj : starRingEnd ℂ T = -T := by
    rw [hT, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum,
      ← (Equiv.prodComm (Fin 3 → ℤ) (Fin 3 → ℤ)).tsum_eq, ← tsum_neg]
    refine tsum_congr fun p ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Complex.conjCLE_apply, map_sum,
      G, map_mul, starRingEnd_self_apply, Complex.conj_I, Complex.conj_ofReal,
      ← (isRealValued_iff u).1 hreal, neg_sub]
    have hd1 : ∑ j : Fin 3, ((p.1 j : ℝ) : ℂ) * vecCoeff u (p.1 - p.2) j =
        ∑ j : Fin 3, ((p.2 j : ℝ) : ℂ) * vecCoeff u (p.1 - p.2) j := by
      have h0 := (isDivFree_iff u).1 hdiv (p.1 - p.2)
      simp only [Pi.sub_apply, Int.cast_sub, Complex.ofReal_sub, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero] at h0; exact h0
    calc ∑ j : Fin 3, vecCoeff v p.2 i * (vecCoeff u (p.1 - p.2) j *
            (-Complex.I * ((p.1 j : ℝ) : ℂ) * starRingEnd ℂ (vecCoeff v p.1 i)))
        = -Complex.I * starRingEnd ℂ (vecCoeff v p.1 i) * vecCoeff v p.2 i *
            ∑ j : Fin 3, ((p.1 j : ℝ) : ℂ) * vecCoeff u (p.1 - p.2) j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -Complex.I * starRingEnd ℂ (vecCoeff v p.1 i) * vecCoeff v p.2 i *
            ∑ j : Fin 3, ((p.2 j : ℝ) : ℂ) * vecCoeff u (p.1 - p.2) j := by rw [hd1]
      _ = -(∑ j : Fin 3, starRingEnd ℂ (vecCoeff v p.1 i) * (vecCoeff u (p.1 - p.2) j *
            (Complex.I * ((p.2 j : ℝ) : ℂ) * vecCoeff v p.2 i))) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [show T.re = -T.re from by simpa [Complex.conj_re] using congrArg Complex.re hconj]

/-- Skew-symmetry of subcritical convection `(u · ∇) v` (`s > 3/4`) for real-valued
divergence-free `u`. -/
theorem re_inner_vecConvect_self {s : ℝ} (hs : 3 / 4 < s) {u : VecSobolev s}
    (hu : IsRealValued u) (hdiv : IsDivFree u) (v : VecSobolev (s + 1)) :
    (⟪vecInclusion (by linarith : 0 ≤ s + 1) v, vecConvect hs u v⟫_ℂ).re = 0 := by
  refine re_inner_convect_self_aux (by linarith) hu hdiv (fun k i ↦ ?_) (fun i j ↦ ?_)
  · rw [vecCoeff_vecConvect]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun m ↦ by simp
  · refine summable_triple_of_enorm_conv (by linarith) v (fun m ↦ vecCoeff u m j)
      (fun m ↦ Complex.I * ((m j : ℝ) : ℂ) * vecCoeff v m i) ?_ i
    refine lt_of_le_of_lt (le_of_eq ?_) <| lt_of_le_of_lt (tsum_sq_scalarConv_enorm_le hs (u j)
      (inclusion (by linarith : s ≤ s + 1 - 1) (spectralGrad j v i))) ENNReal.ofReal_lt_top
    congr 1; refine tsum_congr fun k ↦ ?_; congr 1
    rw [← (Equiv.subLeft k).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, inclusion_coeff]
    rw [← vecCoeff_def, ← vecCoeff_def, vecCoeff_spectralGrad]

/-- Skew-symmetry of tame `L∞` convection `(u · ∇) v` (`s > 3/2`) for real-valued
divergence-free `u` and `v : VecSobolev 1`. -/
theorem re_inner_lInfConvect_self {s : ℝ} (hs : 3 / 2 < s) {u : VecSobolev s}
    (hu : IsRealValued u) (hdiv : IsDivFree u) (v : VecSobolev 1) :
    (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) v, lInfConvect hs u v⟫_ℂ).re = 0 := by
  refine re_inner_convect_self_aux (by norm_num) hu hdiv (fun k i ↦ ?_) (fun i j ↦ ?_)
  · rw [vecCoeff_lInfConvect]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun m ↦ by simp
  · refine summable_triple_of_enorm_conv (by norm_num) v (fun m ↦ vecCoeff u m j)
      (fun m ↦ Complex.I * ((m j : ℝ) : ℂ) * vecCoeff v m i) ?_ i
    refine lt_of_le_of_lt (le_of_eq ?_) <| lt_of_le_of_lt (tsum_sq_lInfConv_enorm_le hs (u j)
      (inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1) (spectralGrad j v i))) ENNReal.ofReal_lt_top
    congr 1; refine tsum_congr fun k ↦ ?_; congr 1
    rw [← (Equiv.subLeft k).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, inclusion_coeff]
    rw [← vecCoeff_def, ← vecCoeff_def, vecCoeff_spectralGrad]

private theorem vecSobolev_tsum_enorm_sq_of_eq_zero {s : ℝ} (hs : s = 0) (u : VecSobolev s) :
    ENNReal.ofReal (boxVol torusSides) * ∑' k, ∑ i : Fin 3, ‖vecCoeff u k i‖ₑ ^ 2 =
      ENNReal.ofReal (‖u‖ ^ 2) := by
  subst hs
  have hsum : ∑' k, ∑ i : Fin 3, ‖vecCoeff u k i‖ₑ ^ 2 =
      ∑ i : Fin 3, ∑' k, ‖vecCoeff u k i‖ₑ ^ 2 := by
    simp only [Fin.sum_univ_three, tsum_add]
  rw [hsum, Finset.mul_sum, vecSobolev_norm_sq_eq_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [sobolevWeight_zero_left, ENNReal.ofReal_one, one_mul, vecCoeff_def] using
    tsum_sq_sobolevWeight_mul_enorm 0 (u i)

/-- `L²` uniqueness estimate for divergence-free `w ∈ H¹` and `u₁ ∈ H²`:
`|Re ⟨w, (w · ∇) u₁⟩_{L²}| ≤ √3 * C_emb(2) * ‖w‖_{L²} * ‖curl w‖_{L²} * ‖u₁‖_{H²}`. -/
theorem abs_re_inner_vecConvect_divFree_le (w : VecSobolev 1) (hdiv : IsDivFree w)
    (u₁ : VecSobolev 2) :
    |(⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w,
        vecConvect (by norm_num : (3 : ℝ) / 4 < 1) w
          (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u₁)⟫_ℂ).re| ≤
      Real.sqrt 3 * embeddingConst torusSides 2 *
        ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖spectralCurl w‖ * ‖u₁‖ := by
  let u₁' := vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u₁
  let conv := vecConvect (by norm_num : (3 : ℝ) / 4 < 1) w u₁'
  let F : Fin 3 → Fin 3 → (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℂ := fun i j p ↦
    vecCoeff w (p.1 - p.2) j * (Complex.I * ((p.2 j : ℝ) : ℂ) * vecCoeff u₁ p.2 i)
  have hw (k : Fin 3 → ℤ) (i : Fin 3) :
      vecCoeff conv k i = ∑ j : Fin 3, ∑' m : Fin 3 → ℤ, F i j (k, m) := by
    rw [vecCoeff_vecConvect]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun m ↦ by simp [F, u₁']
  have hsumm (i j : Fin 3) : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      starRingEnd ℂ (vecCoeff w p.1 i) * F i j p := by
    refine summable_triple_of_enorm_conv (by norm_num) w (fun m ↦ vecCoeff w m j)
      (fun m ↦ Complex.I * ((m j : ℝ) : ℂ) * vecCoeff u₁ m i) ?_ i
    refine lt_of_le_of_lt (le_of_eq ?_) <| lt_of_le_of_lt
      (tsum_sq_scalarConv_enorm_le (by norm_num : (3 : ℝ) / 4 < 1) (w j)
        (inclusion (by norm_num : (1 : ℝ) ≤ 1 + 1 - 1) (spectralGrad j u₁' i)))
      ENNReal.ofReal_lt_top
    congr 1; refine tsum_congr fun k ↦ ?_; congr 1
    rw [← (Equiv.subLeft k).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, inclusion_coeff]
    rw [← vecCoeff_def, ← vecCoeff_def, vecCoeff_spectralGrad, vecInclusion_coeff]
  have hinner : ⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w, conv⟫_ℂ =
      (((2 * Real.pi) ^ 3 : ℝ) : ℂ) * ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        ∑ i : Fin 3, ∑ j : Fin 3, starRingEnd ℂ (vecCoeff w p.1 i) * F i j p := by
    rw [inner_vec_eq_tsum_prod (by norm_num) w F hw hsumm]; congr 1
    rw [Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hsumm i j]
    exact Finset.sum_congr rfl fun i _ ↦ (Summable.tsum_finsetSum fun j _ ↦ hsumm i j).symm
  have hswap (k m : Fin 3 → ℤ) :
      (∑ i : Fin 3, ∑ j : Fin 3, starRingEnd ℂ (vecCoeff w k i) * F i j (k, m)) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (Complex.I * ((k j : ℝ) : ℂ) * starRingEnd ℂ (vecCoeff w k i)) *
            vecCoeff w (k - m) j * vecCoeff u₁ m i := by
    have hd : ∑ j : Fin 3, ((m j : ℝ) : ℂ) * vecCoeff w (k - m) j =
        ∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeff w (k - m) j := by
      have h0 := (isDivFree_iff w).1 hdiv (k - m)
      simp only [Pi.sub_apply, Int.cast_sub, Complex.ofReal_sub, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero] at h0; exact h0.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ j : Fin 3, starRingEnd ℂ (vecCoeff w k i) * F i j (k, m)
        = starRingEnd ℂ (vecCoeff w k i) * Complex.I * vecCoeff u₁ m i *
            ∑ j : Fin 3, ((m j : ℝ) : ℂ) * vecCoeff w (k - m) j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [F]; ring
      _ = starRingEnd ℂ (vecCoeff w k i) * Complex.I * vecCoeff u₁ m i *
            ∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeff w (k - m) j := by rw [hd]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let V := ENNReal.ofReal (boxVol torusSides)
  have hV_half : V ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) = V := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have hm_bd (m : Fin 3 → ℤ) :
      V * ∑' k, ∑ i : Fin 3, ∑ j : Fin 3,
        ‖vecCoeff (spectralGrad j w) k i‖ₑ * (‖vecCoeff w (k - m) j‖ₑ * ‖vecCoeff u₁ m i‖ₑ) ≤
      ENNReal.ofReal (‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖spectralCurl w‖) *
        (∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ) := by
    let A : (Fin 3 → ℤ) × Fin 3 × Fin 3 → ℝ≥0∞ := fun q ↦
      ‖vecCoeff (spectralGrad q.2.2 w) q.1 q.2.1‖ₑ
    let B : (Fin 3 → ℤ) × Fin 3 × Fin 3 → ℝ≥0∞ := fun q ↦
      ‖vecCoeff w (q.1 - m) q.2.2‖ₑ * ‖vecCoeff u₁ m q.2.1‖ₑ
    have hsum_q : (∑' k, ∑ i : Fin 3, ∑ j : Fin 3, ‖vecCoeff (spectralGrad j w) k i‖ₑ *
        (‖vecCoeff w (k - m) j‖ₑ * ‖vecCoeff u₁ m i‖ₑ)) =
        ∑' q : (Fin 3 → ℤ) × Fin 3 × Fin 3, A q * B q := by
      rw [tsum_prod']; refine tsum_congr fun k ↦ ?_
      rw [tsum_prod']; simp [A, B, tsum_fintype, Fin.sum_univ_three]
    have hA : V * ∑' q, A q ^ 2 = ENNReal.ofReal (‖spectralCurl w‖ ^ 2) := by
      have hq : (∑' q, A q ^ 2) =
          ∑ j : Fin 3, ∑' k, ∑ i : Fin 3, ‖vecCoeff (spectralGrad j w) k i‖ₑ ^ 2 := by
        rw [tsum_prod']
        simp_rw [tsum_prod', tsum_fintype]
        simp only [Fin.sum_univ_three, tsum_add, A]
        ring
      rw [hq, Finset.mul_sum]
      simp_rw [show ∀ j : Fin 3, V * ∑' k, ∑ i : Fin 3, ‖vecCoeff (spectralGrad j w) k i‖ₑ ^ 2 =
          ENNReal.ofReal (‖spectralGrad j w‖ ^ 2) from fun j ↦
            vecSobolev_tsum_enorm_sq_of_eq_zero (by norm_num : (1 : ℝ) - 1 = 0) (spectralGrad j w),
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
        ← norm_sq_spectralCurl_eq_sum_spectralGrad hdiv]
    have hB : V * ∑' q, B q ^ 2 =
        ENNReal.ofReal (‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ ^ 2) *
          ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ ^ 2 := by
      have hq : (∑' q, B q ^ 2) =
          (∑' k, ∑ j : Fin 3,
            ‖vecCoeff (vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w) (k - m) j‖ₑ ^ 2) *
            ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ ^ 2 := by
        rw [tsum_prod']
        simp_rw [tsum_prod', tsum_fintype]
        simp only [Fin.sum_univ_three, tsum_add, B, mul_pow, vecInclusion_coeff]
        simp_rw [ENNReal.tsum_mul_right]; ring
      have hshift : (∑' k, ∑ j : Fin 3,
          ‖vecCoeff (vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w) (k - m) j‖ₑ ^ 2) =
          ∑' k, ∑ j : Fin 3,
            ‖vecCoeff (vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w) k j‖ₑ ^ 2 :=
        (Equiv.subRight m).tsum_eq fun k ↦
          ∑ j : Fin 3, ‖vecCoeff (vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w) k j‖ₑ ^ 2
      have hVw : V * ∑' k, ∑ j : Fin 3,
            ‖vecCoeff (vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w) k j‖ₑ ^ 2 =
          ENNReal.ofReal (‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ ^ 2) :=
        vecSobolev_tsum_enorm_sq_of_eq_zero rfl (vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w)
      rw [hq, ← mul_assoc, hshift, hVw]
    have hsqrt : (∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ := by
      simp only [Fin.sum_univ_three]
      have hr (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      calc (‖vecCoeff u₁ m 0‖ₑ ^ 2 + ‖vecCoeff u₁ m 1‖ₑ ^ 2 + ‖vecCoeff u₁ m 2‖ₑ ^ 2) ^ (1 / 2 : ℝ)
          ≤ (‖vecCoeff u₁ m 0‖ₑ ^ 2 + ‖vecCoeff u₁ m 1‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
              (‖vecCoeff u₁ m 2‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
        _ ≤ (‖vecCoeff u₁ m 0‖ₑ ^ 2) ^ (1 / 2 : ℝ) + (‖vecCoeff u₁ m 1‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
              (‖vecCoeff u₁ m 2‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
            gcongr; exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
        _ = _ := by simp only [hr]
    calc V * ∑' k, ∑ i : Fin 3, ∑ j : Fin 3,
            ‖vecCoeff (spectralGrad j w) k i‖ₑ * (‖vecCoeff w (k - m) j‖ₑ * ‖vecCoeff u₁ m i‖ₑ)
        = V * ∑' q, A q * B q := by rw [hsum_q]
      _ ≤ V * ((∑' q, A q ^ 2) ^ (1 / 2 : ℝ) * (∑' q, B q ^ 2) ^ (1 / 2 : ℝ)) := by
          gcongr; exact ennreal_inner_le_l2 A B
      _ = (V * ∑' q, A q ^ 2) ^ (1 / 2 : ℝ) * (V * ∑' q, B q ^ 2) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          calc V * ((∑' q, A q ^ 2) ^ (1 / 2 : ℝ) * (∑' q, B q ^ 2) ^ (1 / 2 : ℝ))
              = (V ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) * _ := by rw [hV_half]
            _ = _ := by ring
      _ = ENNReal.ofReal ‖spectralCurl w‖ *
            ENNReal.ofReal ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ *
            (∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [hA, hB, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          have hpow (x : ℝ) (hx : 0 ≤ x) :
              ENNReal.ofReal (x ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal x := by
            rw [ENNReal.ofReal_pow hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
          rw [hpow _ (norm_nonneg _), hpow _ (norm_nonneg _)]; ring
      _ ≤ ENNReal.ofReal (‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖spectralCurl w‖) *
            ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm (ENNReal.ofReal ‖spectralCurl w‖)]
          gcongr
  have hu1_sum : (∑' m : Fin 3 → ℤ, ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt 3 * embeddingConst torusSides 2 * ‖u₁‖) := by
    have hswap_u : (∑' m : Fin 3 → ℤ, ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ) =
        ∑ i : Fin 3, ∑' m : Fin 3 → ℤ, ‖(u₁ i).coeff m‖ₑ := by
      simp only [Fin.sum_univ_three, tsum_add, vecCoeff_def]
    have hcomp (i : Fin 3) : ∑' m : Fin 3 → ℤ, ‖(u₁ i).coeff m‖ₑ ≤
        ENNReal.ofReal (embeddingConst torusSides 2 * ‖u₁ i‖) := by
      rw [show (∑' m, ‖(u₁ i).coeff m‖ₑ) = ENNReal.ofReal (∑' m, ‖(u₁ i).coeff m‖) from by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
          (summable_norm_coeff (by norm_num) (u₁ i))]
        exact tsum_congr fun m ↦ (ofReal_norm _).symm]
      exact ENNReal.ofReal_le_ofReal (tsum_norm_coeff_le (by norm_num) (u₁ i))
    have hnorm_sum : ∑ i : Fin 3, ‖u₁ i‖ ≤ Real.sqrt 3 * ‖u₁‖ := by
      refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), vecSobolev_norm_sq_eq_sum]
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (‖u₁ 0‖ - ‖u₁ 1‖), sq_nonneg (‖u₁ 1‖ - ‖u₁ 2‖),
        sq_nonneg (‖u₁ 0‖ - ‖u₁ 2‖)]
    rw [hswap_u]
    refine (Finset.sum_le_sum fun i _ ↦ hcomp i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (embeddingConst_nonneg _ _)
      (norm_nonneg _), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal <| by
      calc embeddingConst torusSides 2 * ∑ i : Fin 3, ‖u₁ i‖
          ≤ embeddingConst torusSides 2 * (Real.sqrt 3 * ‖u₁‖) := by
            gcongr; exact embeddingConst_nonneg _ _
        _ = Real.sqrt 3 * embeddingConst torusSides 2 * ‖u₁‖ := by ring
  have hen : ENNReal.ofReal |(⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w, conv⟫_ℂ).re| ≤
      ENNReal.ofReal (Real.sqrt 3 * embeddingConst torusSides 2 *
        ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖spectralCurl w‖ * ‖u₁‖) := by
    calc ENNReal.ofReal |(⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w, conv⟫_ℂ).re|
        ≤ ‖⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w, conv⟫_ℂ‖ₑ := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
      _ = V * ‖∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
            ∑ i : Fin 3, ∑ j : Fin 3, starRingEnd ℂ (vecCoeff w p.1 i) * F i j p‖ₑ := by
          rw [hinner, eNorm_mul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), ← boxVol_torusSides]
      _ ≤ V * ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
            ‖∑ i : Fin 3, ∑ j : Fin 3, starRingEnd ℂ (vecCoeff w p.1 i) * F i j p‖ₑ := by
          gcongr; exact eNorm_tsum_le_tsum_eNorm
      _ ≤ V * ∑' m : Fin 3 → ℤ, ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, ∑ j : Fin 3,
            ‖vecCoeff (spectralGrad j w) k i‖ₑ *
              (‖vecCoeff w (k - m) j‖ₑ * ‖vecCoeff u₁ m i‖ₑ) := by
          gcongr; rw [← (Equiv.prodComm (Fin 3 → ℤ) (Fin 3 → ℤ)).tsum_eq, tsum_prod']
          refine tsum_le_tsum fun m ↦ tsum_le_tsum fun k ↦ ?_
          simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
          rw [hswap k m]
          refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (eNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_))
          rw [eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul, enorm_conj_complex, vecCoeff_spectralGrad,
            eNorm_mul, eNorm_mul]; ring
      _ = ∑' m : Fin 3 → ℤ, V * ∑' k, ∑ i : Fin 3, ∑ j : Fin 3,
            ‖vecCoeff (spectralGrad j w) k i‖ₑ *
              (‖vecCoeff w (k - m) j‖ₑ * ‖vecCoeff u₁ m i‖ₑ) := by
          rw [← ENNReal.tsum_mul_left]
      _ ≤ ∑' m : Fin 3 → ℤ, ENNReal.ofReal (‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ *
            ‖spectralCurl w‖) * ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ := tsum_le_tsum hm_bd
      _ = ENNReal.ofReal (‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖spectralCurl w‖) *
            ∑' m : Fin 3 → ℤ, ∑ i : Fin 3, ‖vecCoeff u₁ m i‖ₑ := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖spectralCurl w‖) *
            ENNReal.ofReal (Real.sqrt 3 * embeddingConst torusSides 2 * ‖u₁‖) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; congr 1; ring
  have hnn : 0 ≤ Real.sqrt 3 * embeddingConst torusSides 2 *
      ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ * ‖spectralCurl w‖ * ‖u₁‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (embeddingConst_nonneg _ _)) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 hen

private theorem curl_symm_id (m q a b : Fin 3 → ℂ)
    (hm : ∑ j : Fin 3, m j * a j = 0) (hq : ∑ j : Fin 3, q j * b j = 0) (i : Fin 3) :
    let dot := fun x y : Fin 3 → ℂ ↦ ∑ j : Fin 3, x j * y j
    let cross := fun (x y : Fin 3 → ℂ) (r : Fin 3) ↦ match r with
      | ⟨0, _⟩ => x 1 * y 2 - x 2 * y 1
      | ⟨1, _⟩ => x 2 * y 0 - x 0 * y 2
      | ⟨2, _⟩ => x 0 * y 1 - x 1 * y 0
    dot a q * cross m b i + dot b m * cross q a i +
      dot (cross m a) q * b i + dot (cross q b) m * a i = 0 := by
  simp only [Fin.sum_univ_three] at hm hq ⊢
  rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only
  · linear_combination (m 1 * a 2 - m 2 * a 1) * hq + (q 1 * b 2 - q 2 * b 1) * hm
  · linear_combination (m 2 * a 0 - m 0 * a 2) * hq + (q 2 * b 0 - q 0 * b 2) * hm
  · linear_combination (m 0 * a 1 - m 1 * a 0) * hq + (q 0 * b 1 - q 1 * b 0) * hm

/-- Fourier-coordinate vorticity commutator identity:
`curl ((u · ∇) u) = (u · ∇) ω - (ω · ∇) u` for divergence-free `u : VecSobolev 2`. -/
theorem spectralCurl_vecConvect_coeff {u : VecSobolev 2} (hdiv : IsDivFree u)
    (k : Fin 3 → ℤ) (i : Fin 3) :
    vecCoeff (spectralCurl (vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
      (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u)
      (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u))) k i =
    vecCoeff (lInfConvect (by norm_num : (3 : ℝ) / 2 < 2) u
        (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u)) -
      vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
        (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
        (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)) k i := by
  let conv := vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
    (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u)
    (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)
  let T1 : Fin 3 → (Fin 3 → ℤ) → ℂ := fun r m ↦ ∑ j : Fin 3,
    vecCoeff u m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff u (k - m) r)
  have hs_conv (j r : Fin 3) : Summable fun m : Fin 3 → ℤ ↦
      vecCoeff u m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff u (k - m) r) := by
    have h := summable_coeff_mul_sub (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1 + 1 - 1) (u j)
      (spectralGrad j (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u) r) k
    exact h.congr fun m ↦ by
      rw [← vecCoeff_def, ← vecCoeff_def, vecCoeff_spectralGrad, vecInclusion_coeff]
  have hs_uO (j : Fin 3) : Summable fun m : Fin 3 → ℤ ↦
      vecCoeff u m j *
        (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff (spectralCurl u) (k - m) i) := by
    have h := summable_coeff_mul_sub (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1 - 1) (u j)
      (spectralGrad j (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u)) i) k
    exact h.congr fun m ↦ by
      rw [← vecCoeff_def, ← vecCoeff_def, vecCoeff_spectralGrad, vecInclusion_coeff]
  have hs_Ou (j : Fin 3) : Summable fun m : Fin 3 → ℤ ↦
      vecCoeff (spectralCurl u) m j *
        (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff u (k - m) i) := by
    have h := summable_coeff_mul_sub (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1 + 1 - 1)
      (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u) j)
      (spectralGrad j (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u) i) k
    exact h.congr fun m ↦ by
      rw [← vecCoeff_def, ← vecCoeff_def, vecInclusion_coeff, vecCoeff_spectralGrad,
        vecInclusion_coeff]
  have hs_T1 (r : Fin 3) : Summable (T1 r) := summable_sum fun j _ ↦ hs_conv j r
  have hconv_eq (r : Fin 3) : vecCoeff conv k r = ∑' m, T1 r m := by
    simp only [conv, vecCoeff_vecConvect, vecInclusion_coeff]
    exact (Summable.tsum_finsetSum fun j _ ↦ hs_conv j r).symm
  let A : (Fin 3 → ℤ) → ℂ := fun m ↦
    match i with
    | ⟨0, _⟩ => Complex.I * (((k 1 : ℝ) : ℂ) * T1 2 m - ((k 2 : ℝ) : ℂ) * T1 1 m)
    | ⟨1, _⟩ => Complex.I * (((k 2 : ℝ) : ℂ) * T1 0 m - ((k 0 : ℝ) : ℂ) * T1 2 m)
    | ⟨2, _⟩ => Complex.I * (((k 0 : ℝ) : ℂ) * T1 1 m - ((k 1 : ℝ) : ℂ) * T1 0 m)
  let B : (Fin 3 → ℤ) → ℂ := fun m ↦ ∑ j : Fin 3,
    vecCoeff u m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff (spectralCurl u) (k - m) i)
  let C : (Fin 3 → ℤ) → ℂ := fun m ↦ ∑ j : Fin 3,
    vecCoeff (spectralCurl u) m j * (Complex.I * (((k - m) j : ℝ) : ℂ) * vecCoeff u (k - m) i)
  let H : (Fin 3 → ℤ) → ℂ := fun m ↦ A m - (B m - C m)
  have hsA : Summable A := by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      exact (((hs_T1 _).mul_left _).sub ((hs_T1 _).mul_left _)).mul_left _
  have hsB : Summable B := summable_sum fun j _ ↦ hs_uO j
  have hsC : Summable C := summable_sum fun j _ ↦ hs_Ou j
  have hsH : Summable H := hsA.sub (hsB.sub hsC)
  have hLHS : vecCoeff (spectralCurl conv) k i = ∑' m : Fin 3 → ℤ, A m := by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [A, vecCoeff_spectralCurl_zero, vecCoeff_spectralCurl_one,
        vecCoeff_spectralCurl_two, hconv_eq, ← tsum_mul_left,
        ← ((hs_T1 _).mul_left _).tsum_sub ((hs_T1 _).mul_left _)]
  have hRHS1 : vecCoeff (lInfConvect (by norm_num : (3 : ℝ) / 2 < 2) u
        (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))) k i =
      ∑' m : Fin 3 → ℤ, B m := by
    simp only [vecCoeff_lInfConvect, vecInclusion_coeff]
    exact (Summable.tsum_finsetSum fun j _ ↦ hs_uO j).symm
  have hRHS2 : vecCoeff (vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
        (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
        (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)) k i =
      ∑' m : Fin 3 → ℤ, C m := by
    simp only [vecCoeff_vecConvect, vecInclusion_coeff]
    exact (Summable.tsum_finsetSum fun j _ ↦ hs_Ou j).symm
  have hsymm (m : Fin 3 → ℤ) : H m + H (k - m) = 0 := by
    have hid := curl_symm_id (fun j ↦ ((m j : ℝ) : ℂ)) (fun j ↦ (((k - m) j : ℝ) : ℂ))
      (vecCoeff u m) (vecCoeff u (k - m)) ((isDivFree_iff u).1 hdiv m)
      ((isDivFree_iff u).1 hdiv (k - m)) i
    have hkj (j : Fin 3) : ((k j : ℝ) : ℂ) = ((m j : ℝ) : ℂ) + (((k - m) j : ℝ) : ℂ) := by
      simp [Int.cast_sub]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      · simp only [H, A, B, C, T1, sub_sub_cancel, Fin.sum_univ_three, hkj,
          vecCoeff_spectralCurl_zero, vecCoeff_spectralCurl_one,
          vecCoeff_spectralCurl_two] at hid ⊢
        linear_combination Complex.I ^ 2 * hid
  have hsum_zero : ∑' m, H m = 0 := by
    have h2 : (2 : ℂ) * ∑' m, H m = 0 := by
      calc (2 : ℂ) * ∑' m, H m = ∑' m, H m + ∑' m, H (k - m) := by
            rw [two_mul, ← (Equiv.subLeft k).tsum_eq]; rfl
        _ = ∑' m, (H m + H (k - m)) := (hsH.tsum_add ((Equiv.subLeft k).summable_iff.2 hsH)).symm
        _ = 0 := by simp [hsymm]
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [vecCoeff_sub, hLHS, hRHS1, hRHS2]
  have heq : ∑' m, H m = (∑' m, A m) - ((∑' m, B m) - ∑' m, C m) := by
    rw [show H = fun m ↦ A m - (B m - C m) from rfl, hsA.tsum_sub (hsB.sub hsC), hsB.tsum_sub hsC]
  exact sub_eq_zero.1 (heq.symm.trans hsum_zero)

/-- Vorticity-convection commutator in `VecSobolev (-1)` for divergence-free `u : VecSobolev 2`:
`curl ((u · ∇) u) = (u · ∇) ω - (ω · ∇) u`. -/
theorem spectralCurl_vecConvect {u : VecSobolev 2} (hdiv : IsDivFree u) :
    vecInclusion (by norm_num : (-1 : ℝ) ≤ 0 - 1)
      (spectralCurl (vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
        (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u)
        (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u))) =
    vecInclusion (by norm_num : (-1 : ℝ) ≤ 0)
      (lInfConvect (by norm_num : (3 : ℝ) / 2 < 2) u
          (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u)) -
        vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
          (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
          (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)) :=
  vecSobolev_ext fun k i ↦ by
    simpa only [vecInclusion_coeff] using spectralCurl_vecConvect_coeff hdiv k i

/-- Enstrophy-convection identity: for real-valued divergence-free `u : VecSobolev 2`,
`Re ⟨-Δ u, (u · ∇) u⟩_{L²} = -Re ⟨ω, (ω · ∇) u⟩_{L²}`. -/
theorem re_inner_vecNegLaplacian_vecConvect_eq {u : VecSobolev 2}
    (hu : IsRealValued u) (hdiv : IsDivFree u) :
    (⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u),
        vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
          (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u)
          (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)⟫_ℂ).re =
      -(⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl u),
          vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
            (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
            (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)⟫_ℂ).re := by
  let conv := vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
    (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u)
    (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)
  let uO := lInfConvect (by norm_num : (3 : ℝ) / 2 < 2) u
    (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
  let Ou := vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
    (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
    (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)
  have hinner : ⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u), conv⟫_ℂ =
      ⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl u), uO - Ou⟫_ℂ := by
    refine (hasSum_vecSobolev_inner _ conv).unique
      ((hasSum_vecSobolev_inner _ (uO - Ou)).congr_fun fun k ↦ ?_)
    congr 1
    have hadj : (∑ i : Fin 3, starRingEnd ℂ (vecCoeff (vecNegLaplacian
          (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u)) k i) * vecCoeff conv k i) =
        ∑ i : Fin 3, starRingEnd ℂ (vecCoeff (spectralCurl u) k i) *
          vecCoeff (spectralCurl conv) k i := by
      simp_rw [vecNegLaplacian_coeff_eq_spectralCurl_spectralCurl (hdiv.vecInclusion _)]
      simp only [Fin.sum_univ_three, vecCoeff_spectralCurl_zero, vecCoeff_spectralCurl_one,
        vecCoeff_spectralCurl_two, vecInclusion_coeff, map_mul, map_sub, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    rw [hadj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecInclusion_coeff, spectralCurl_vecConvect_coeff hdiv k i]
  have hskew : (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl u), uO⟫_ℂ).re = 0 := by
    have h0 := re_inner_lInfConvect_self (by norm_num : (3 : ℝ) / 2 < 2) hu hdiv
      (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
    rw [vecInclusion_comp] at h0
    exact h0
  rw [hinner, inner_sub_right, Complex.sub_re, hskew, zero_sub]

/-- Enstrophy-stretching `7/5`--`8/5` bound: there exists `C₀ > 0` such that for every
real-valued, divergence-free `u : VecSobolev 2`,
`|Re ⟨-Δ u, (u · ∇) u⟩_{L²}| ≤ C₀ * ‖u‖_{H¹} ^ (7/5) * ‖u‖_{H²} ^ (8/5)`. -/
theorem exists_norm_re_inner_vecNegLaplacian_vecConvect_le :
    ∃ C₀ > 0, ∀ u : VecSobolev 2, IsRealValued u → IsDivFree u →
      |(⟪vecNegLaplacian (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) u),
          vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
            (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u)
            (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u)⟫_ℂ).re| ≤
        C₀ * ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((7 : ℝ) / 5) *
          ‖u‖ ^ ((8 : ℝ) / 5) := by
  refine ⟨3 * prodConst (4 / 5), mul_pos (by norm_num) (prodConst_pos (by norm_num)),
    fun u hu hdiv ↦ ?_⟩
  rw [re_inner_vecNegLaplacian_vecConvect_eq hu hdiv, abs_neg]
  have hconv_eq : vecConvect (by norm_num : (3 : ℝ) / 4 < 1)
        (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl u))
        (vecInclusion (by norm_num : (1 : ℝ) + 1 ≤ 2) u) =
      vecConvect (by norm_num : (3 : ℝ) / 4 < 4 / 5)
        (vecInclusion (by norm_num : (4 / 5 : ℝ) ≤ 2 - 1) (spectralCurl u))
        (vecInclusion (by norm_num : (4 / 5 : ℝ) + 1 ≤ 2) u) :=
    vecSobolev_ext fun k i ↦ by simp
  rw [hconv_eq]
  have hω0 : ‖vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl u)‖ ≤
      ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ := by
    have heq : vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl u) =
        vecInclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (spectralCurl (vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u)) :=
      vecSobolev_ext fun k i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> simp
    rw [heq]; exact (norm_vecInclusion_le _ _).trans (norm_spectralCurl_le _)
  have hω_int : ‖vecInclusion (by norm_num : (4 / 5 : ℝ) ≤ 2 - 1) (spectralCurl u)‖ ≤
      ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5) * ‖u‖ ^ ((4 : ℝ) / 5) := by
    have hi := vecSobolev_interpolation (r := 0) (t := 4 / 5) (θ := 4 / 5)
      (by norm_num) (by norm_num : (4 : ℝ) / 5 ≤ 2 - 1) (by norm_num) (by norm_num) (by norm_num)
      (spectralCurl u)
    rw [show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num] at hi
    exact hi.trans (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hω0 (by norm_num))
      (Real.rpow_le_rpow (norm_nonneg _) (norm_spectralCurl_le u) (by norm_num))
      (by positivity) (by positivity))
  have hu_int : ‖vecInclusion (by norm_num : (4 / 5 : ℝ) + 1 ≤ 2) u‖ ≤
      ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5) * ‖u‖ ^ ((4 : ℝ) / 5) := by
    have hi := vecSobolev_interpolation (r := 1) (t := 4 / 5 + 1) (θ := 4 / 5)
      (by norm_num) (by norm_num : (4 : ℝ) / 5 + 1 ≤ 2) (by norm_num) (by norm_num) (by norm_num) u
    simpa only [show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num] using hi
  let ω0 := vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl u)
  let ω45 := vecInclusion (by norm_num : (4 / 5 : ℝ) ≤ 2 - 1) (spectralCurl u)
  let u95 := vecInclusion (by norm_num : (4 / 5 : ℝ) + 1 ≤ 2) u
  have hcs : |(⟪ω0, vecConvect (by norm_num : (3 : ℝ) / 4 < 4 / 5) ω45 u95⟫_ℂ).re| ≤
      ‖ω0‖ * ‖vecConvect (by norm_num : (3 : ℝ) / 4 < 4 / 5) ω45 u95‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hprod : ‖ω0‖ * ‖vecConvect (by norm_num : (3 : ℝ) / 4 < 4 / 5) ω45 u95‖ ≤
      ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ * (3 * prodConst (4 / 5) * ‖ω45‖ * ‖u95‖) :=
    mul_le_mul hω0 (norm_vecConvect_le (by norm_num : (3 : ℝ) / 4 < 4 / 5) ω45 u95)
      (norm_nonneg _) (norm_nonneg _)
  have hC : 0 ≤ 3 * prodConst (4 / 5) := mul_nonneg (by norm_num) (prodConst_nonneg _)
  have hpow : ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ *
      (3 * prodConst (4 / 5) *
        (‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5) * ‖u‖ ^ ((4 : ℝ) / 5)) *
        (‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5) * ‖u‖ ^ ((4 : ℝ) / 5))) =
      3 * prodConst (4 / 5) * ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((7 : ℝ) / 5) *
        ‖u‖ ^ ((8 : ℝ) / 5) := by
    have h1 : ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ *
        ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5) *
        ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5) =
        ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((7 : ℝ) / 5) := by
      set x := ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖
      have hx : 0 ≤ x := norm_nonneg _
      calc x * x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5)
          = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + 1 / 5 + 1 / 5) := by
            rw [← Real.rpow_add_of_nonneg hx zero_le_one (by norm_num),
              ← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
        _ = x ^ ((7 : ℝ) / 5) := by congr 1; norm_num
    have h2 : ‖u‖ ^ ((4 : ℝ) / 5) * ‖u‖ ^ ((4 : ℝ) / 5) = ‖u‖ ^ ((8 : ℝ) / 5) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
      congr 1; norm_num
    calc _ = 3 * prodConst (4 / 5) *
            (‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ *
              ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5) *
              ‖vecInclusion (by norm_num : (1 : ℝ) ≤ 2) u‖ ^ ((1 : ℝ) / 5)) *
            (‖u‖ ^ ((4 : ℝ) / 5) * ‖u‖ ^ ((4 : ℝ) / 5)) := by ring
      _ = _ := by rw [h1, h2]
  exact (hcs.trans hprod).trans <| (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hω_int hC) hu_int (norm_nonneg _)
    (mul_nonneg hC (by positivity))) (norm_nonneg _)).trans_eq hpow

end SkewSymmetryAndVorticity

end PeriodicNavierStokes
