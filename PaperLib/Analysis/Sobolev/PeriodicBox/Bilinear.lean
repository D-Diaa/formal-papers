module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Periodic Sobolev Interpolation and Subcritical Bilinear Multiplication

This module develops complex Sobolev interpolation and subcritical bilinear multiplication
estimates on periodic box Sobolev spaces `PeriodicBoxSobolev L s` (`PeriodicBox.Basic`,
`PeriodicBox.Embedding`):

1. **Complex Sobolev interpolation (`r ≤ s ≤ t`)**:
   `PeriodicBox.norm_inclusion_le_rpow_mul_rpow` establishes logarithmic convexity
   `‖u‖_{Hˢ} ≤ ‖u‖_{Hʳ} ^ (1 - θ) * ‖u‖_{Hᵗ} ^ θ` for `s = (1 - θ) r + θ t`, `θ ∈ [0, 1]`.
2. **Subcritical and `L²` Sobolev bilinear multiplication (`0 ≤ r ≤ d / 2 < σ`)**:
   Fourier convolution defines a bounded bilinear operator
   `lowRegMul L hr hrd hσ :`
   `PeriodicBoxSobolev L σ →L[ℂ] PeriodicBoxSobolev L r →L[ℂ] PeriodicBoxSobolev L r`
   with explicit constant `lowRegMulConst L r σ = 2 ^ (r + 1) * embeddingConst L σ`, conjugation
   symmetry, compatibility with the supercritical algebra product `mul` when `r ≤ σ`, and
   exact evaluation `lowRegMul_single_zero` against a constant mode.

## Main declarations

* Interpolation: `PeriodicBox.norm_inclusion_le_rpow_mul_rpow`.
* Subcritical bilinear multiplication: `PeriodicBox.lowRegMulConst`,
  `PeriodicBox.lowRegMulConst_def`, `PeriodicBox.lowRegMulConst_nonneg`,
  `PeriodicBox.lowRegMulConst_pos`, `PeriodicBox.lowRegMulConst_eq_algConst`,
  `PeriodicBox.lowRegMul`, `PeriodicBox.lowRegMul_def`, `PeriodicBox.lowRegMul_coeff`,
  `PeriodicBox.norm_lowRegMul_le`, `PeriodicBox.opNorm_lowRegMul_le`,
  `PeriodicBox.conj_lowRegMul`, `PeriodicBox.lowRegMul_eq_mul_of_gt`,
  `PeriodicBox.lowRegMul_single_zero`.
-/

public section

noncomputable section

open scoped ENNReal DiscreteConvolution

namespace PeriodicBox

/-! ### 1. Complex Sobolev Interpolation -/

section Interpolation

variable {d : ℕ}

/-- **Sobolev interpolation inequality**: for `r ≤ s ≤ t` and `s = (1 - θ) r + θ t` with
`θ ∈ [0, 1]`, `‖inclusion _ u‖ ≤ ‖inclusion _ u‖ ^ (1 - θ) * ‖u‖ ^ θ` for every
`u : PeriodicBoxSobolev L t`. -/
theorem norm_inclusion_le_rpow_mul_rpow (L : Fin d → ℝ) {r s t θ : ℝ} (hrs : r ≤ s) (hst : s ≤ t)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hs : s = (1 - θ) * r + θ * t) (u : PeriodicBoxSobolev L t) :
    ‖inclusion (by linarith : s ≤ t) u‖ ≤ ‖inclusion (by linarith : r ≤ t) u‖ ^ (1 - θ) * ‖u‖ ^ θ :=
  norm_interpolation hθ.1 hθ.2 hs u (hrs.trans hst) hst

end Interpolation

/-! ### Shared Convolution & `ℝ≥0∞` Helpers -/

section Helpers

variable {d : ℕ}

private theorem ennreal_rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
  norm_num [ENNReal.rpow_two] at h; exact h

private theorem tsum_enorm_coeff_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) :
    (∑' k, ‖u.coeff k‖ₑ) ≤ ENNReal.ofReal (embeddingConst L s * ‖u‖) := by
  have h1 : (∑' k, ‖u.coeff k‖ₑ) = ENNReal.ofReal (∑' k, ‖u.coeff k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_coeff hs u)]
    exact tsum_congr fun k ↦ (ofReal_norm _).symm
  rw [h1]; exact ENNReal.ofReal_le_ofReal (tsum_norm_coeff_le hs u)

private theorem tsum_sq_enormWeight_mul_enorm_eq {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) :
    (∑' k, (ENNReal.ofReal (normWeight L s k) * ‖u.coeff k‖ₑ) ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hsum : HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)),
    ENNReal.ofReal_mul (normWeight_nonneg L s k), ofReal_norm]

private theorem memℓp_conv_of_enorm_sq_le {L : Fin d → ℝ} {s₁ s₂ t C : ℝ}
    (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂)
    (hbound : ∑' k, (ENNReal.ofReal (normWeight L t k) *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤ ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2)) :
    Memℓp (fun k ↦ normWeight L t k • ∑' m, u.coeff m * v.coeff (k - m)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hle : ∑' k, ENNReal.ofReal
      ((normWeight L t k * ‖∑' m, u.coeff m * v.coeff (k - m)‖) ^ 2) ≤
      ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2) := by
    refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hbound
    rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)),
      ENNReal.ofReal_mul (normWeight_nonneg L t k), ofReal_norm]
  have hsum := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).congr
    fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  convert hsum using 1; ext k
  simp [ENNReal.toReal_ofNat, Real.norm_of_nonneg (normWeight_nonneg L t k)]

private theorem norm_conv_le_of_enorm_sq_le {L : Fin d → ℝ} {s₁ s₂ t C : ℝ} (hC : 0 ≤ C)
    (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂)
    (hbound : ∑' k, (ENNReal.ofReal (normWeight L t k) *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤ ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2)) :
    ‖(⟨fun k ↦ ∑' m, u.coeff m * v.coeff (k - m),
        memℓp_conv_of_enorm_sq_le u v hbound⟩ : PeriodicBoxSobolev L t)‖ ≤ C * ‖u‖ * ‖v‖ := by
  have hsq : ENNReal.ofReal (‖(⟨fun k ↦ ∑' m, u.coeff m * v.coeff (k - m),
      memℓp_conv_of_enorm_sq_le u v hbound⟩ : PeriodicBoxSobolev L t)‖ ^ 2) ≤
      ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2) :=
    (tsum_sq_enormWeight_mul_enorm_eq _).symm.trans_le hbound
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hC (norm_nonneg u)) (norm_nonneg v)) two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)

private def mkConvCLM (L : Fin d → ℝ) (s₁ s₂ t C : ℝ) (hC : 0 ≤ C)
    (hsumm : ∀ (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂) (k : Fin d → ℤ),
      Summable fun m : Fin d → ℤ ↦ u.coeff m * v.coeff (k - m))
    (hbound : ∀ (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂),
      ∑' k, (ENNReal.ofReal (normWeight L t k) * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
        ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2)) :
    PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₂ →L[ℂ] PeriodicBoxSobolev L t :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun u v ↦ ⟨fun k ↦ ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m),
        memℓp_conv_of_enorm_sq_le u v (hbound u v)⟩)
      (fun u₁ u₂ v ↦ by
        ext k; simp only [add_coeff, _root_.add_mul]
        exact (hsumm u₁ v k).tsum_add (hsumm u₂ v k))
      (fun c u v ↦ by ext k; simp only [smul_coeff, _root_.mul_assoc, tsum_mul_left])
      (fun u v₁ v₂ ↦ by
        ext k; simp only [add_coeff, _root_.mul_add]
        exact (hsumm u v₁ k).tsum_add (hsumm u v₂ k))
      (fun c u v ↦ by ext k; simp only [smul_coeff, mul_left_comm, tsum_mul_left]))
    C (fun u v ↦ norm_conv_le_of_enorm_sq_le hC u v (hbound u v))

end Helpers

/-! ### 2. Subcritical and `L²` Sobolev Bilinear Multiplication -/

section LowRegMul

variable {d : ℕ}

/-- Constant `2 ^ (r + 1) * embeddingConst L σ` governing subcritical Sobolev multiplication
`H^σ × H^r → H^r` for `0 ≤ r ≤ d / 2 < σ`. -/
def lowRegMulConst (L : Fin d → ℝ) (r σ : ℝ) : ℝ :=
  (2 : ℝ) ^ (r + 1) * embeddingConst L σ

theorem lowRegMulConst_def (L : Fin d → ℝ) (r σ : ℝ) :
    lowRegMulConst L r σ = (2 : ℝ) ^ (r + 1) * embeddingConst L σ := by rfl

theorem lowRegMulConst_nonneg (L : Fin d → ℝ) (r σ : ℝ) : 0 ≤ lowRegMulConst L r σ :=
  mul_nonneg (by positivity) (embeddingConst_nonneg L σ)

theorem lowRegMulConst_pos (L : Fin d → ℝ) (r : ℝ) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    0 < lowRegMulConst L r σ :=
  mul_pos (by positivity) (embeddingConst_pos L hσ)

theorem lowRegMulConst_eq_algConst (L : Fin d → ℝ) (s : ℝ) :
    lowRegMulConst L s s = algConst L s := by rw [lowRegMulConst_def, algConst_def]

private theorem normWeight_add_le_of_freqSq_le (L : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {m n : Fin d → ℤ} (hmn : freqSq L m ≤ freqSq L n) :
    normWeight L r (m + n) ≤ (2 : ℝ) ^ r * normWeight L r n := by
  have hfreq : freqSq L (m + n) ≤ 4 * freqSq L n := by
    have hsum : freqSq L (m + n) ≤ 2 * freqSq L m + 2 * freqSq L n := by
      rw [freqSq_def, freqSq_def, freqSq_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [freq_add]; nlinarith [sq_nonneg (freq L m j - freq L n j)]
    linarith
  have h4 : (4 : ℝ) ^ (r / 2) = (2 : ℝ) ^ r := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hw : sobolevWeight L r (m + n) ≤ (2 : ℝ) ^ r * sobolevWeight L r n := by
    rw [sobolevWeight_def, sobolevWeight_def, ← h4,
      ← Real.mul_rpow (by norm_num) (by linarith [freqSq_nonneg L n])]
    exact Real.rpow_le_rpow (by linarith [freqSq_nonneg L (m + n)]) (by linarith) (by linarith)
  simp only [normWeight_def]
  exact (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg (boxVol L))).trans_eq (by ring)

private theorem summable_lowReg_conv {L : Fin d → ℝ} {r σ : ℝ} (hr : 0 ≤ r)
    (hσ : (d : ℝ) / 2 < σ) (u : PeriodicBoxSobolev L σ) (v : PeriodicBoxSobolev L r)
    (k : Fin d → ℤ) : Summable fun m : Fin d → ℤ ↦ u.coeff m * v.coeff (k - m) := by
  have hbound (m : Fin d → ℤ) : ‖v.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (norm_coeff_le v (k - m))
    rw [normWeight_def]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_sobolevWeight L hr _)
  exact ((summable_norm_coeff hσ u).mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖v‖)).of_norm_bounded
    fun m ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _)

private theorem tsum_sq_lowReg_conv_enorm_le {L : Fin d → ℝ} {r σ : ℝ} (hr : 0 ≤ r)
    (hrd : r ≤ (d : ℝ) / 2) (hσ : (d : ℝ) / 2 < σ) (u : PeriodicBoxSobolev L σ)
    (v : PeriodicBoxSobolev L r) :
    ∑' k, (ENNReal.ofReal (normWeight L r k) *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
      ENNReal.ofReal ((lowRegMulConst L r σ * ‖u‖ * ‖v‖) ^ 2) := by
  classical
  let ω (s : ℝ) (k : Fin d → ℤ) : ℝ≥0∞ := ENNReal.ofReal (normWeight L s k)
  let T₁ (k m : Fin d → ℤ) : ℝ≥0∞ :=
    if freqSq L m ≤ freqSq L (k - m) then ‖u.coeff m‖ₑ * ‖v.coeff (k - m)‖ₑ else 0
  let T₂ (k m : Fin d → ℤ) : ℝ≥0∞ :=
    if freqSq L (k - m) < freqSq L m then ‖u.coeff m‖ₑ * ‖v.coeff (k - m)‖ₑ else 0
  have hsplit (k m : Fin d → ℤ) : ‖u.coeff m * v.coeff (k - m)‖ₑ = T₁ k m + T₂ k m := by
    dsimp only [T₁, T₂]; rw [eNorm_mul]
    by_cases h₁ : freqSq L m ≤ freqSq L (k - m)
    · simp [h₁, not_lt.2 h₁]
    · simp [h₁, lt_of_not_ge h₁]
  have hregion1 :
      ∑' k, (ω r k * ∑' m, T₁ k m) ^ 2 ≤
        ENNReal.ofReal (((2 : ℝ) ^ r * embeddingConst L σ * ‖u‖ * ‖v‖) ^ 2) := by
    let α : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ ‖u.coeff m‖ₑ
    let β : (Fin d → ℤ) → ℝ≥0∞ := fun n ↦ ω r n * ‖v.coeff n‖ₑ
    have hpt1 (k : Fin d → ℤ) :
        ω r k * ∑' m, T₁ k m ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (α ⋆ᵣ₊ β) k := by
      conv_rhs =>
        rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine _root_.tsum_le_tsum fun m ↦ ?_
      simp only [T₁, α, β, Equiv.subLeft_apply, sub_sub_cancel]; split_ifs with hmn
      · have hw : ω r k ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * ω r (k - m) := by
          dsimp only [ω]; rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (by simpa using normWeight_add_le_of_freqSq_le L hr (m := m) (n := k - m) hmn)
        calc ω r k * (‖u.coeff m‖ₑ * ‖v.coeff (k - m)‖ₑ) ≤
              (ENNReal.ofReal ((2 : ℝ) ^ r) * ω r (k - m)) *
                (‖u.coeff m‖ₑ * ‖v.coeff (k - m)‖ₑ) := by gcongr
          _ = ENNReal.ofReal ((2 : ℝ) ^ r) *
                (‖u.coeff m‖ₑ * (ω r (k - m) * ‖v.coeff (k - m)‖ₑ)) := by ring
      · simp
    calc ∑' k, (ω r k * ∑' m, T₁ k m) ^ 2 ≤
          ∑' k, (ENNReal.ofReal ((2 : ℝ) ^ r) * (α ⋆ᵣ₊ β) k) ^ 2 :=
        _root_.tsum_le_tsum fun k ↦ pow_le_pow_left' (hpt1 k) 2
      _ = ENNReal.ofReal ((2 : ℝ) ^ r) ^ 2 * ∑' k, (α ⋆ᵣ₊ β) k ^ 2 := by
        simp_rw [mul_pow, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) ^ 2 * ((∑' m, α m) ^ 2 * ∑' n, β n ^ 2) := by
        gcongr; exact DiscreteConvolution.tsum_addRingConvolution_sq_le' α β
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) ^ 2 *
            (ENNReal.ofReal (embeddingConst L σ * ‖u‖) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2)) := by
        rw [tsum_sq_enormWeight_mul_enorm_eq v]; gcongr; exact tsum_enorm_coeff_le hσ u
      _ = ENNReal.ofReal (((2 : ℝ) ^ r * embeddingConst L σ * ‖u‖ * ‖v‖) ^ 2) := by
        have hC : 0 ≤ embeddingConst L σ := embeddingConst_nonneg L σ
        rw [← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_pow (mul_nonneg hC (norm_nonneg u)),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
  have hregion2 :
      ∑' k, (ω r k * ∑' m, T₂ k m) ^ 2 ≤
        ENNReal.ofReal (((2 : ℝ) ^ r * embeddingConst L σ * ‖u‖ * ‖v‖) ^ 2) := by
    let A : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ ω σ m * ‖u.coeff m‖ₑ
    let B : (Fin d → ℤ) → ℝ≥0∞ := fun n ↦ ω r n * ‖v.coeff n‖ₑ
    let K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞ := fun k n ↦
      if freqSq L n < freqSq L (k - n) then
        ENNReal.ofReal (sobolevWeight L (r - σ) (k - n) * (sobolevWeight L r n)⁻¹)
      else 0
    have hpt2 (k : Fin d → ℤ) :
        ω r k * ∑' m, T₂ k m ≤
          ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) *
            ∑' n, (A (k - n) * K k n) * B n := by
      conv_lhs => rw [← (Equiv.subLeft k).tsum_eq]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine _root_.tsum_le_tsum fun n ↦ ?_
      simp only [T₂, A, B, K, Equiv.subLeft_apply, sub_sub_cancel]; split_ifs with hnm
      · have hS_nn : 0 ≤ sobolevWeight L (r - σ) (k - n) * (sobolevWeight L r n)⁻¹ :=
          mul_nonneg (sobolevWeight_nonneg _ _ _) (inv_nonneg.2 (sobolevWeight_nonneg _ _ _))
        have hw : ω r k ≤
            ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) *
              (ω σ (k - n) *
                ENNReal.ofReal (sobolevWeight L (r - σ) (k - n) * (sobolevWeight L r n)⁻¹) *
                ω r n) := by
          dsimp only [ω]
          rw [← ENNReal.ofReal_mul (normWeight_nonneg L σ (k - n)),
            ← ENNReal.ofReal_mul (mul_nonneg (normWeight_nonneg L σ (k - n)) hS_nn),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := normWeight_add_le_of_freqSq_le L hr (m := n) (n := k - n) hnm.le
          rw [add_sub_cancel] at h1; refine h1.trans_eq ?_
          simp only [normWeight_def]
          have hV : Real.sqrt (boxVol L) ≠ 0 := (Real.sqrt_pos.2 (boxVol_pos L)).ne'
          have hS : sobolevWeight L r n ≠ 0 := (sobolevWeight_pos L r n).ne'
          have hadd := sobolevWeight_add L σ (r - σ) (k - n)
          rw [show σ + (r - σ) = r by ring] at hadd; rw [hadd]; field_simp [hV, hS]
        calc ω r k * (‖u.coeff (k - n)‖ₑ * ‖v.coeff n‖ₑ) ≤
              (ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) *
                (ω σ (k - n) *
                  ENNReal.ofReal (sobolevWeight L (r - σ) (k - n) * (sobolevWeight L r n)⁻¹) *
                  ω r n)) * (‖u.coeff (k - n)‖ₑ * ‖v.coeff n‖ₑ) := by gcongr
          _ = ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) *
                ((ω σ (k - n) * ‖u.coeff (k - n)‖ₑ *
                  ENNReal.ofReal (sobolevWeight L (r - σ) (k - n) * (sobolevWeight L r n)⁻¹)) *
                  (ω r n * ‖v.coeff n‖ₑ)) := by ring
      · simp
    have hcs (k : Fin d → ℤ) :
        (∑' n, (A (k - n) * K k n) * B n) ^ 2 ≤
          (∑' n, (A (k - n) * K k n) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
      have h := ENNReal.inner_le_Lp_mul_Lq_tsum
        (fun n ↦ A (k - n) * K k n) B Real.HolderConjugate.two_two
      have h1 := pow_le_pow_left' h 2
      rw [mul_pow, ennreal_rpow_half_sq, ennreal_rpow_half_sq] at h1
      simp only [ENNReal.rpow_two] at h1
      rwa [show (∑' i, B i ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) from
        tsum_sq_enormWeight_mul_enorm_eq v] at h1
    have hkernel (m : Fin d → ℤ) :
        ∑' n, K (m + n) n ^ 2 ≤ ENNReal.ofReal (∑' n, (1 + freqSq L n) ^ (-σ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ Real.rpow_nonneg (by linarith [freqSq_nonneg L n]) _)
        (summable_inv_one_add_freqSq_rpow L hσ)]
      refine _root_.tsum_le_tsum fun n ↦ ?_
      dsimp only [K]; rw [add_sub_cancel_right]; split_ifs with hnm
      · have hS_nn : 0 ≤ sobolevWeight L (r - σ) m * (sobolevWeight L r n)⁻¹ :=
          mul_nonneg (sobolevWeight_nonneg _ _ _) (inv_nonneg.2 (sobolevWeight_nonneg _ _ _))
        rw [← ENNReal.ofReal_pow hS_nn]; refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, inv_pow, sobolevWeight_sq, sobolevWeight_sq,
          ← Real.rpow_neg (by linarith [freqSq_nonneg L n])]
        have hm1 : 1 ≤ 1 + freqSq L n := le_add_of_nonneg_right (freqSq_nonneg L n)
        have hle := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm1)
          (by linarith : 1 + freqSq L n ≤ 1 + freqSq L m) (sub_nonpos.2 (hrd.trans hσ.le))
        refine (mul_le_mul_of_nonneg_right hle
          (Real.rpow_nonneg (zero_le_one.trans hm1) (-r))).trans_eq ?_
        rw [← Real.rpow_add (zero_lt_one.trans_le hm1)]; congr 1; ring
      · simp
    have htonelli :
        ∑' k, ∑' n, (A (k - n) * K k n) ^ 2 ≤
          ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (∑' n, (1 + freqSq L n) ^ (-σ)) := by
      calc ∑' k, ∑' n, (A (k - n) * K k n) ^ 2 =
            ∑' n, ∑' k, (A (k - n) * K k n) ^ 2 := _root_.tsum_comm
        _ = ∑' n, ∑' m, A m ^ 2 * K (m + n) n ^ 2 := tsum_congr fun n ↦ by
            rw [← (Equiv.addRight n).tsum_eq]; exact tsum_congr fun m ↦ by simp [mul_pow]
        _ = ∑' m, A m ^ 2 * ∑' n, K (m + n) n ^ 2 := by
            rw [_root_.tsum_comm]; exact tsum_congr fun m ↦ ENNReal.tsum_mul_left
        _ ≤ ∑' m, A m ^ 2 * ENNReal.ofReal (∑' n, (1 + freqSq L n) ^ (-σ)) :=
            _root_.tsum_le_tsum fun m ↦ mul_le_mul_right (hkernel m) _
        _ = ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (∑' n, (1 + freqSq L n) ^ (-σ)) := by
            rw [ENNReal.tsum_mul_right, tsum_sq_enormWeight_mul_enorm_eq u]
    calc ∑' k, (ω r k * ∑' m, T₂ k m) ^ 2 ≤
          ∑' k, (ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) *
            ∑' n, (A (k - n) * K k n) * B n) ^ 2 :=
        _root_.tsum_le_tsum fun k ↦ pow_le_pow_left' (hpt2 k) 2
      _ = ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) ^ 2 *
            ∑' k, (∑' n, (A (k - n) * K k n) * B n) ^ 2 := by
          simp_rw [mul_pow, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) ^ 2 *
            ((∑' k, ∑' n, (A (k - n) * K k n) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2)) := by
        rw [← ENNReal.tsum_mul_right]; gcongr with k; exact hcs k
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r * (Real.sqrt (boxVol L))⁻¹) ^ 2 *
            (ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (∑' n, (1 + freqSq L n) ^ (-σ)) *
              ENNReal.ofReal (‖v‖ ^ 2)) := by gcongr
      _ = ENNReal.ofReal (((2 : ℝ) ^ r * embeddingConst L σ * ‖u‖ * ‖v‖) ^ 2) := by
        have hsum_nn : 0 ≤ ∑' n, (1 + freqSq L n) ^ (-σ) :=
          tsum_nonneg fun n ↦ Real.rpow_nonneg (by linarith [freqSq_nonneg L n]) _
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, inv_pow, Real.sq_sqrt (boxVol_pos L).le,
          show (2 ^ r * embeddingConst L σ * ‖u‖ * ‖v‖) ^ 2 =
            ((2 : ℝ) ^ r) ^ 2 * embeddingConst L σ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 by ring,
          embeddingConst_sq]; ring
  calc
    ∑' k, (ω r k * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
        ∑' k, (ω r k * ((∑' m, T₁ k m) + ∑' m, T₂ k m)) ^ 2 := by
      refine _root_.tsum_le_tsum fun k ↦ ?_
      gcongr
      · calc
          ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ≤ ∑' m, ‖u.coeff m * v.coeff (k - m)‖ₑ :=
            eNorm_tsum_le_tsum_eNorm
          _ = (∑' m, T₁ k m) + ∑' m, T₂ k m := by rw [tsum_congr (hsplit k), _root_.tsum_add]
    _ ≤ ∑' k, 2 * ((ω r k * ∑' m, T₁ k m) ^ 2 + (ω r k * ∑' m, T₂ k m) ^ 2) :=
      _root_.tsum_le_tsum fun k ↦ by rw [_root_.mul_add]; exact ennreal_add_sq_le _ _
    _ = 2 * ((∑' k, (ω r k * ∑' m, T₁ k m) ^ 2) + ∑' k, (ω r k * ∑' m, T₂ k m) ^ 2) := by
      rw [ENNReal.tsum_mul_left, _root_.tsum_add]
    _ ≤ 2 * (ENNReal.ofReal (((2 : ℝ) ^ r * embeddingConst L σ * ‖u‖ * ‖v‖) ^ 2) +
          ENNReal.ofReal (((2 : ℝ) ^ r * embeddingConst L σ * ‖u‖ * ‖v‖) ^ 2)) := by gcongr
    _ = ENNReal.ofReal ((lowRegMulConst L r σ * ‖u‖ * ‖v‖) ^ 2) := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; rw [lowRegMulConst_def, Real.rpow_add two_pos, Real.rpow_one]; ring

/-- Continuous bilinear multiplication `H^σ × H^r →L[ℂ] H^r` via Fourier convolution for
`0 ≤ r ≤ d / 2 < σ`. -/
def lowRegMul (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hrd : r ≤ (d : ℝ) / 2)
    (hσ : (d : ℝ) / 2 < σ) :
    PeriodicBoxSobolev L σ →L[ℂ] PeriodicBoxSobolev L r →L[ℂ] PeriodicBoxSobolev L r :=
  mkConvCLM L σ r r (lowRegMulConst L r σ) (lowRegMulConst_nonneg L r σ)
    (summable_lowReg_conv hr hσ) (tsum_sq_lowReg_conv_enorm_le hr hrd hσ)

theorem lowRegMul_def (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hrd : r ≤ (d : ℝ) / 2)
    (hσ : (d : ℝ) / 2 < σ) (u : PeriodicBoxSobolev L σ) (v : PeriodicBoxSobolev L r) :
    (lowRegMul L hr hrd hσ u v).coeff = fun k ↦ ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by
  rfl

@[simp, grind =] theorem lowRegMul_coeff (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r)
    (hrd : r ≤ (d : ℝ) / 2) (hσ : (d : ℝ) / 2 < σ) (u : PeriodicBoxSobolev L σ)
    (v : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    (lowRegMul L hr hrd hσ u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

/-- Sobolev norm bound `‖lowRegMul L hr hrd hσ u v‖ ≤ lowRegMulConst L r σ * ‖u‖ * ‖v‖`. -/
theorem norm_lowRegMul_le (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hrd : r ≤ (d : ℝ) / 2)
    (hσ : (d : ℝ) / 2 < σ) (u : PeriodicBoxSobolev L σ) (v : PeriodicBoxSobolev L r) :
    ‖lowRegMul L hr hrd hσ u v‖ ≤ lowRegMulConst L r σ * ‖u‖ * ‖v‖ :=
  norm_conv_le_of_enorm_sq_le (lowRegMulConst_nonneg L r σ) u v
    (tsum_sq_lowReg_conv_enorm_le hr hrd hσ u v)

/-- Operator norm bound `‖lowRegMul L hr hrd hσ‖ ≤ lowRegMulConst L r σ`. -/
theorem opNorm_lowRegMul_le (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hrd : r ≤ (d : ℝ) / 2)
    (hσ : (d : ℝ) / 2 < σ) : ‖lowRegMul L hr hrd hσ‖ ≤ lowRegMulConst L r σ :=
  LinearMap.mkContinuous₂_norm_le _ (lowRegMulConst_nonneg L r σ) (norm_lowRegMul_le L hr hrd hσ)

/-- Complex conjugation distributes over `lowRegMul`. -/
theorem conj_lowRegMul (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hrd : r ≤ (d : ℝ) / 2)
    (hσ : (d : ℝ) / 2 < σ) (u : PeriodicBoxSobolev L σ) (v : PeriodicBoxSobolev L r) :
    conj (lowRegMul L hr hrd hσ u v) = lowRegMul L hr hrd hσ (conj u) (conj v) := by
  ext k; simp only [conj_coeff, lowRegMul_coeff]
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul]; congr 2; abel_nf

/-- Compatibility of `lowRegMul` with the supercritical Banach algebra product `mul` when
`0 ≤ r ≤ d / 2 < σ`. -/
theorem lowRegMul_eq_mul_of_gt (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hrd : r ≤ (d : ℝ) / 2)
    (hσ : (d : ℝ) / 2 < σ) (u v : PeriodicBoxSobolev L σ) :
    inclusion (by linarith : r ≤ σ) (mul hσ u v) =
      lowRegMul L hr hrd hσ u (inclusion (by linarith : r ≤ σ) v) := by
  ext k; simp

/-- Evaluating `lowRegMul` against a constant mode `single L σ 0 c` scales `v` by `c`. -/
theorem lowRegMul_single_zero (L : Fin d → ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hrd : r ≤ (d : ℝ) / 2)
    (hσ : (d : ℝ) / 2 < σ) (c : ℂ) (v : PeriodicBoxSobolev L r) :
    lowRegMul L hr hrd hσ (single L σ 0 c) v = c • v := by
  ext k; simp only [lowRegMul_coeff, single_coeff, smul_coeff]
  rw [tsum_eq_single (0 : Fin d → ℤ) fun m hm ↦ by simp [hm]]; simp

end LowRegMul

end PeriodicBox
