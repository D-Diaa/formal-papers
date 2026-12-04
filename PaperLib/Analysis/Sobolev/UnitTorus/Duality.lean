module

public import PaperLib.Analysis.Sobolev.UnitTorus.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Toroidal Sobolev Duality, Riesz Representation, Basis Modes, and `L²` Identification

This module complements `PaperLib.Analysis.Sobolev.UnitTorus.Basic` with:

1. **Real duality pairing and Riesz representation**: `dualPairing` and `dualPairingCLM` between
   `ToroidalSobolev n s` and `ToroidalSobolev n (-s)`, their vector versions `vecDualPairing` and
   `vecDualPairingCLM`, the Riesz multiplier equivalence `rieszEquiv`, the dual supremum norm
   identity `norm_eq_sSup_dualPairing`, and strong dual isometric equivalences `toDualEquiv` and
   `zeroMeanToDualEquiv`.
2. **Real Fourier basis modes, spectral truncation, and nontriviality**: real cosine and sine modes
   `singleCos` and `singleSin`, nontriviality of `ToroidalSobolev n s` and `ToroidalZeroMean n s`
   (`zeroMean_nontrivial` for `0 < n`), and finite-ball spectral truncation `freqTrunc` with
   strong convergence `tendsto_freqTrunc`.
3. **Plancherel `L²(UnitAddTorus (Fin n); ℝ)` identification**: the isometric real linear
   equivalence `toL2 : ToroidalSobolev n 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n)))`,
   explicit identification of `singleCos` and `singleSin`, and agreement of `dualPairing` at `s = 0`
   with the `L²` integral pairing (`dualPairing_zero_eq_integral`).

## Main declarations

* Duality and Riesz representation: `UnitAddTorus.dualPairing`, `UnitAddTorus.dualPairingCLM`,
  `UnitAddTorus.vecDualPairing`, `UnitAddTorus.vecDualPairing_comm`,
  `UnitAddTorus.vecDualPairingCLM`, `UnitAddTorus.rieszEquiv`,
  `UnitAddTorus.norm_dualPairingCLM_apply`, `UnitAddTorus.zeroMeanRieszEquiv`,
  `UnitAddTorus.toDualEquiv`, `UnitAddTorus.zeroMeanToDualEquiv`.
* Basis modes, truncation, and norm characterization: `UnitAddTorus.singleCos`,
  `UnitAddTorus.norm_singleCos_one_one`, `UnitAddTorus.singleSin`,
  `UnitAddTorus.norm_sq_singleSin_of_ne_zero`, `UnitAddTorus.inner_singleCos_singleSin`,
  `UnitAddTorus.zeroMean_nontrivial`, `UnitAddTorus.norm_eq_sSup_dualPairing`,
  `UnitAddTorus.freqTrunc`, `UnitAddTorus.tendsto_freqTrunc`.
* `L²` identification: `UnitAddTorus.toL2`, `UnitAddTorus.norm_toL2`, `UnitAddTorus.inner_toL2`,
  `UnitAddTorus.toL2_symm_coeff`, `UnitAddTorus.mFourierCoeff_toL2`, `UnitAddTorus.toL2_singleCos`,
  `UnitAddTorus.toL2_singleSin`, `UnitAddTorus.dualPairing_zero_eq_integral`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### 1. Real Duality Pairing and Riesz Representation -/

section DualityAndRiesz

variable {n : ℕ} {s : ℝ}

/-- The real duality pairing `⟨g, f⟩_𝕋 = Re ∑' ξ, g.coeff ξ * f.coeff (-ξ)` between
`ToroidalSobolev n s` and `ToroidalSobolev n (-s)`. -/
def dualPairing (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) : ℝ :=
  Complex.re (∑' ξ : Fin n → ℤ, g.coeff ξ * f.coeff (-ξ))

theorem dualPairing_def (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) :
    dualPairing g f = Complex.re (∑' ξ : Fin n → ℤ, g.coeff ξ * f.coeff (-ξ)) := by rfl

private theorem norm_coeff_mul_coeff_neg (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s))
    (ξ : Fin n → ℤ) :
    ‖g.coeff ξ * f.coeff (-ξ)‖ = ‖toℓ2 g ξ‖ * ‖toℓ2 f ξ‖ := by
  have hw : besselWeight s ξ * besselWeight (-s) ξ = 1 := by
    rw [← besselWeight_add, add_neg_cancel, besselWeight_zero_left]
  rw [norm_mul, f.hermitian ξ, Complex.norm_conj, toℓ2_apply, toℓ2_apply, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, norm_besselWeight, norm_besselWeight]
  calc
    ‖g.coeff ξ‖ * ‖f.coeff ξ‖ =
        (besselWeight s ξ * besselWeight (-s) ξ) * (‖g.coeff ξ‖ * ‖f.coeff ξ‖) := by
          rw [hw, one_mul]
    _ = (besselWeight s ξ * ‖g.coeff ξ‖) * (besselWeight (-s) ξ * ‖f.coeff ξ‖) := by ring

/-- The complex duality series `ξ ↦ g.coeff ξ * f.coeff (-ξ)` is absolutely summable. -/
theorem summable_dualPairing (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) :
    Summable fun ξ : Fin n → ℤ ↦ g.coeff ξ * f.coeff (-ξ) := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]; norm_num
  have hs := lp.summable_mul hpq (toℓ2 g) (toℓ2 f)
  refine Summable.of_norm ?_
  simpa only [norm_coeff_mul_coeff_neg] using hs

/-- The real duality series converges unconditionally to `dualPairing g f`. -/
theorem hasSum_dualPairing (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) :
    HasSum (fun ξ : Fin n → ℤ ↦ Complex.re (g.coeff ξ * f.coeff (-ξ))) (dualPairing g f) := by
  rw [dualPairing_def]
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.hasSum (summable_dualPairing g f).hasSum

/-- Because `g` and `f` are Hermitian, the complex sum `∑' ξ, g.coeff ξ * f.coeff (-ξ)` is
already real and equals `(dualPairing g f : ℂ)`. -/
theorem ofReal_dualPairing (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) :
    (dualPairing g f : ℂ) = ∑' ξ : Fin n → ℤ, g.coeff ξ * f.coeff (-ξ) := by
  let S := ∑' ξ : Fin n → ℤ, g.coeff ξ * f.coeff (-ξ)
  have hconj : starRingEnd ℂ S = S := by
    have h1 := (Complex.conjCLE.toContinuousLinearMap.hasSum
      (summable_dualPairing g f).hasSum).tsum_eq
    have h2 : (∑' ξ : Fin n → ℤ, starRingEnd ℂ (g.coeff ξ * f.coeff (-ξ))) = S := by
      change (∑' ξ : Fin n → ℤ, starRingEnd ℂ (g.coeff ξ * f.coeff (-ξ))) =
        ∑' ξ : Fin n → ℤ, g.coeff ξ * f.coeff (-ξ)
      rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq (fun ξ ↦ g.coeff ξ * f.coeff (-ξ))]
      congr 1; ext ξ
      simp [g.hermitian ξ, f.hermitian ξ, mul_comm]
    exact h1.symm.trans h2
  rw [dualPairing_def]
  exact Complex.ext (by simp) (Complex.conj_eq_iff_im.1 hconj).symm

/-- Cauchy–Schwarz bound for `dualPairing`: `|dualPairing g f| ≤ ‖g‖ * ‖f‖`. -/
theorem abs_dualPairing_le (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) :
    |dualPairing g f| ≤ ‖g‖ * ‖f‖ := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]; norm_num
  have hcs := lp.tsum_mul_le_mul_norm' hpq (toℓ2 g) (toℓ2 f)
  rw [norm_toℓ2, norm_toℓ2] at hcs
  calc
    |dualPairing g f| ≤ ‖∑' ξ : Fin n → ℤ, g.coeff ξ * f.coeff (-ξ)‖ :=
          Complex.abs_re_le_norm _
    _ ≤ ∑' ξ : Fin n → ℤ, ‖g.coeff ξ * f.coeff (-ξ)‖ :=
          norm_tsum_le_tsum_norm (summable_dualPairing g f).norm
    _ = ∑' ξ : Fin n → ℤ, ‖toℓ2 g ξ‖ * ‖toℓ2 f ξ‖ := by
          simp_rw [norm_coeff_mul_coeff_neg]
    _ ≤ ‖g‖ * ‖f‖ := hcs

/-- Symmetry of the duality pairing (modulo `- -s = s` via `recast`). -/
theorem dualPairing_comm (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) :
    dualPairing g f = dualPairing f (recast (neg_neg s).symm g) := by
  rw [dualPairing_def, dualPairing_def]
  congr 1
  have hneg := (Equiv.neg (Fin n → ℤ)).tsum_eq (fun ξ ↦ g.coeff ξ * f.coeff (-ξ))
  rw [← hneg]
  congr 1; ext ξ
  simp [mul_comm]

/-- Continuous bilinear duality pairing
`ToroidalSobolev n s →L[ℝ] ToroidalSobolev n (-s) →L[ℝ] ℝ`. -/
def dualPairingCLM (n : ℕ) (s : ℝ) :
    ToroidalSobolev n s →L[ℝ] ToroidalSobolev n (-s) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun g ↦
        { toFun := fun f ↦ dualPairing g f
          map_add' := fun f₁ f₂ ↦ by
            simp only [dualPairing_def]
            have hadd : (fun ξ ↦ g.coeff ξ * (f₁ + f₂).coeff (-ξ)) =
                fun ξ ↦ g.coeff ξ * f₁.coeff (-ξ) + g.coeff ξ * f₂.coeff (-ξ) :=
              funext fun ξ ↦ by simp [mul_add]
            rw [hadd, (summable_dualPairing g f₁).tsum_add (summable_dualPairing g f₂),
              Complex.add_re]
          map_smul' := fun r f ↦ by
            simp only [dualPairing_def, RingHom.id_apply, smul_eq_mul]
            have hmul : (fun ξ ↦ g.coeff ξ * (r • f).coeff (-ξ)) =
                fun ξ ↦ (r : ℂ) * (g.coeff ξ * f.coeff (-ξ)) :=
              funext fun ξ ↦ by simp; ring
            rw [hmul, tsum_mul_left, Complex.re_ofReal_mul] }
      map_add' := fun g₁ g₂ ↦ by
        ext f
        simp only [dualPairing_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have hadd : (fun ξ ↦ (g₁ + g₂).coeff ξ * f.coeff (-ξ)) =
            fun ξ ↦ g₁.coeff ξ * f.coeff (-ξ) + g₂.coeff ξ * f.coeff (-ξ) :=
          funext fun ξ ↦ by simp [add_mul]
        rw [hadd, (summable_dualPairing g₁ f).tsum_add (summable_dualPairing g₂ f),
          Complex.add_re]
      map_smul' := fun r g ↦ by
        ext f
        simp only [dualPairing_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        have hmul : (fun ξ ↦ (r • g).coeff ξ * f.coeff (-ξ)) =
            fun ξ ↦ (r : ℂ) * (g.coeff ξ * f.coeff (-ξ)) :=
          funext fun ξ ↦ by simp [mul_assoc]
        rw [hmul, tsum_mul_left, Complex.re_ofReal_mul] }
    1 fun g f ↦ by
      rw [one_mul, Real.norm_eq_abs]; exact abs_dualPairing_le g f

theorem dualPairingCLM_def (n : ℕ) (s : ℝ) (g : ToroidalSobolev n s)
    (f : ToroidalSobolev n (-s)) : dualPairingCLM n s g f = dualPairing g f := by rfl

@[simp, grind =] theorem dualPairingCLM_apply (n : ℕ) (s : ℝ) (g : ToroidalSobolev n s)
    (f : ToroidalSobolev n (-s)) : dualPairingCLM n s g f = dualPairing g f := by rfl

/-- Vector duality pairing between `ToroidalVec n s` and `ToroidalVec n (-s)`. -/
def vecDualPairing (u : ToroidalVec n s) (v : ToroidalVec n (-s)) : ℝ :=
  ∑ j : Fin n, dualPairing (u j) (v j)

theorem vecDualPairing_def (u : ToroidalVec n s) (v : ToroidalVec n (-s)) :
    vecDualPairing u v = ∑ j : Fin n, dualPairing (u j) (v j) := by rfl

/-- Symmetry of the vector duality pairing (modulo `- -s = s` via `recast`). -/
theorem vecDualPairing_comm (u : ToroidalVec n s) (v : ToroidalVec n (-s)) :
    vecDualPairing u v =
      vecDualPairing v (WithLp.toLp 2 fun j ↦ recast (neg_neg s).symm (u j)) := by
  simp only [vecDualPairing_def]
  exact Finset.sum_congr rfl fun j _ ↦ dualPairing_comm (u j) (v j)

/-- Cauchy–Schwarz bound for `vecDualPairing`: `|vecDualPairing u v| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_vecDualPairing_le (u : ToroidalVec n s) (v : ToroidalVec n (-s)) :
    |vecDualPairing u v| ≤ ‖u‖ * ‖v‖ := by
  have h1 : |vecDualPairing u v| ≤ ∑ j : Fin n, ‖u j‖ * ‖v j‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ abs_dualPairing_le (u j) (v j))
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ ‖u j‖) (fun j ↦ ‖v j‖)
  have hu : √(∑ j : Fin n, ‖u j‖ ^ 2) = ‖u‖ := by
    rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]
  have hv : √(∑ j : Fin n, ‖v j‖ ^ 2) = ‖v‖ := by
    rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]
  rw [hu, hv] at h2
  exact h1.trans h2

/-- Continuous bilinear vector duality pairing
`ToroidalVec n s →L[ℝ] ToroidalVec n (-s) →L[ℝ] ℝ`. -/
def vecDualPairingCLM (n : ℕ) (s : ℝ) :
    ToroidalVec n s →L[ℝ] ToroidalVec n (-s) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ vecDualPairing u v
          map_add' := fun v₁ v₂ ↦ by
            simp only [vecDualPairing_def, PiLp.add_apply, ← dualPairingCLM_apply, map_add,
              Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            simp only [vecDualPairing_def, PiLp.smul_apply, ← dualPairingCLM_apply, map_smul,
              smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [vecDualPairing_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          PiLp.add_apply, ← dualPairingCLM_apply, map_add, FunLike.coe_add, Pi.add_apply,
          Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext v
        simp only [vecDualPairing_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          PiLp.smul_apply, ← dualPairingCLM_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply] }
    1 fun u v ↦ by
      rw [one_mul, Real.norm_eq_abs]; exact abs_vecDualPairing_le u v

theorem vecDualPairingCLM_def (n : ℕ) (s : ℝ) (u : ToroidalVec n s) (v : ToroidalVec n (-s)) :
    vecDualPairingCLM n s u v = vecDualPairing u v := by rfl

@[simp, grind =] theorem vecDualPairingCLM_apply (n : ℕ) (s : ℝ) (u : ToroidalVec n s)
    (v : ToroidalVec n (-s)) : vecDualPairingCLM n s u v = vecDualPairing u v := by rfl

private theorem besselWeight_riesz_eq (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight (-s) ξ * besselWeight (2 * s) ξ = besselWeight s ξ := by
  rw [← besselWeight_add]; congr 1; ring

private theorem besselWeight_riesz_inv (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight (2 * (-s)) ξ * besselWeight (2 * s) ξ = 1 := by
  rw [← besselWeight_add, show 2 * (-s) + 2 * s = 0 by ring, besselWeight_zero_left]

/-- The Riesz multiplier isomorphism `ToroidalSobolev n s ≃ₗᵢ[ℝ] ToroidalSobolev n (-s)`,
multiplying the `ξ`-th Fourier coefficient by `(1 + waveNormSq ξ) ^ s = besselWeight (2 * s) ξ`. -/
def rieszEquiv (n : ℕ) (s : ℝ) : ToroidalSobolev n s ≃ₗᵢ[ℝ] ToroidalSobolev n (-s) where
  toFun u :=
    { coeff := fun ξ ↦ (besselWeight (2 * s) ξ : ℂ) * u.coeff ξ
      hermitian := fun ξ ↦ by
        simp [besselWeight_neg_right, u.hermitian ξ, Complex.conj_ofReal]
      memℓp := by
        convert u.memℓp using 1
        ext ξ
        simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, besselWeight_riesz_eq] }
  map_add' u v := by ext ξ; simp only [add_coeff, mul_add]
  map_smul' r u := by ext ξ; simp only [smul_coeff, RingHom.id_apply]; ring
  invFun w :=
    { coeff := fun ξ ↦ (besselWeight (2 * (-s)) ξ : ℂ) * w.coeff ξ
      hermitian := fun ξ ↦ by
        simp [besselWeight_neg_right, w.hermitian ξ, Complex.conj_ofReal]
      memℓp := by
        convert w.memℓp using 1
        ext ξ
        simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          show besselWeight s ξ * besselWeight (2 * (-s)) ξ = besselWeight (-s) ξ by
            rw [← besselWeight_add]; congr 1; ring] }
  left_inv u := by
    ext ξ
    simp only [← mul_assoc, ← Complex.ofReal_mul, besselWeight_riesz_inv, Complex.ofReal_one,
      one_mul]
  right_inv w := by
    ext ξ
    simp only [← mul_assoc, ← Complex.ofReal_mul,
      show besselWeight (2 * s) ξ * besselWeight (2 * (-s)) ξ = 1 by
        rw [mul_comm, besselWeight_riesz_inv], Complex.ofReal_one, one_mul]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tsum, norm_sq_eq_tsum]
    congr 1; ext ξ
    have h0 : 0 < 1 + waveNormSq ξ :=
      zero_lt_one.trans_le (le_add_of_nonneg_right (waveNormSq_nonneg ξ))
    change (1 + waveNormSq ξ) ^ (-s) * ‖(besselWeight (2 * s) ξ : ℂ) * u.coeff ξ‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, norm_besselWeight, mul_pow, besselWeight_sq,
      ← mul_assoc, ← Real.rpow_add h0]
    congr 2; ring

@[simp, grind =] theorem rieszEquiv_coeff (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s)
    (ξ : Fin n → ℤ) :
    (rieszEquiv n s u).coeff ξ = (besselWeight (2 * s) ξ : ℂ) * u.coeff ξ := by rfl

@[simp, grind =] theorem rieszEquiv_symm_coeff (n : ℕ) (s : ℝ) (w : ToroidalSobolev n (-s))
    (ξ : Fin n → ℤ) :
    ((rieszEquiv n s).symm w).coeff ξ = (besselWeight (2 * (-s)) ξ : ℂ) * w.coeff ξ := by rfl

/-- The Riesz multiplier intertwines `dualPairing` with the `H^s` inner product:
`dualPairing g (rieszEquiv n s v) = ⟪v, g⟫_ℝ`. -/
@[simp] theorem dualPairing_rieszEquiv (g v : ToroidalSobolev n s) :
    dualPairing g (rieszEquiv n s v) = ⟪v, g⟫_ℝ := by
  rw [dualPairing_def, inner_eq_re_tsum]
  congr 2; ext ξ
  rw [rieszEquiv_coeff, besselWeight_neg_right, v.hermitian ξ, Complex.real_smul,
    ← besselWeight_sq s ξ, show (2 * s : ℝ) = s + s by ring, besselWeight_add, ← sq]
  push_cast; ring

/-- `dualPairing g w = ⟪(rieszEquiv n s).symm w, g⟫_ℝ`. -/
theorem dualPairing_eq_inner_rieszEquiv_symm (g : ToroidalSobolev n s)
    (w : ToroidalSobolev n (-s)) :
    dualPairing g w = ⟪(rieszEquiv n s).symm w, g⟫_ℝ := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    dualPairing_rieszEquiv g ((rieszEquiv n s).symm w)

/-- Operator norm of `dualPairingCLM n s g` equals `‖g‖`. -/
theorem norm_dualPairingCLM_apply (g : ToroidalSobolev n s) :
    ‖dualPairingCLM n s g‖ = ‖g‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦ by
      rw [dualPairingCLM_apply, Real.norm_eq_abs]; exact abs_dualPairing_le g f)
    ?_
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have h : ‖g‖ * ‖g‖ ≤ ‖dualPairingCLM n s g‖ * ‖g‖ := by
      calc
        ‖g‖ * ‖g‖ = dualPairing g (rieszEquiv n s g) := by
              rw [dualPairing_rieszEquiv, real_inner_self_eq_norm_sq, sq]
        _ = ‖dualPairingCLM n s g (rieszEquiv n s g)‖ := by
              rw [dualPairingCLM_apply, Real.norm_of_nonneg (by
                rw [dualPairing_rieszEquiv, real_inner_self_eq_norm_sq]; exact sq_nonneg _)]
        _ ≤ ‖dualPairingCLM n s g‖ * ‖rieszEquiv n s g‖ := (dualPairingCLM n s g).le_opNorm _
        _ = ‖dualPairingCLM n s g‖ * ‖g‖ := by rw [LinearIsometryEquiv.norm_map]
    exact le_of_mul_le_mul_right h (norm_pos_iff.2 hg)

/-- Isometric real linear equivalence
`ToroidalSobolev n (-s) ≃ₗᵢ[ℝ] StrongDual ℝ (ToroidalSobolev n s)` induced by `dualPairingCLM`. -/
def toDualEquiv (n : ℕ) (s : ℝ) :
    ToroidalSobolev n (-s) ≃ₗᵢ[ℝ] StrongDual ℝ (ToroidalSobolev n s) where
  toFun f := (dualPairingCLM n s).flip f
  map_add' f₁ f₂ := by ext g; simp
  map_smul' r f := by ext g; simp
  invFun φ := rieszEquiv n s ((InnerProductSpace.toDual ℝ (ToroidalSobolev n s)).symm φ)
  left_inv f := by
    have hfl : (dualPairingCLM n s).flip f =
        InnerProductSpace.toDual ℝ (ToroidalSobolev n s) ((rieszEquiv n s).symm f) := by
      ext g; simp [dualPairing_eq_inner_rieszEquiv_symm]
    change rieszEquiv n s ((InnerProductSpace.toDual ℝ (ToroidalSobolev n s)).symm
      ((dualPairingCLM n s).flip f)) = f
    rw [hfl, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  right_inv φ := by
    ext g
    change dualPairing g (rieszEquiv n s
      ((InnerProductSpace.toDual ℝ (ToroidalSobolev n s)).symm φ)) = φ g
    simp
  norm_map' f := by
    have hfl : (dualPairingCLM n s).flip f =
        InnerProductSpace.toDual ℝ (ToroidalSobolev n s) ((rieszEquiv n s).symm f) := by
      ext g; simp [dualPairing_eq_inner_rieszEquiv_symm]
    change ‖(dualPairingCLM n s).flip f‖ = ‖f‖
    rw [hfl, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

@[simp, grind =] theorem toDualEquiv_apply_apply (f : ToroidalSobolev n (-s))
    (g : ToroidalSobolev n s) :
    toDualEquiv n s f g = dualPairing g f := by rfl

/-- Zero-mean Riesz multiplier equivalence `ToroidalZeroMean n s ≃ₗᵢ[ℝ] ToroidalZeroMean n (-s)`. -/
def zeroMeanRieszEquiv (n : ℕ) (s : ℝ) :
    ToroidalZeroMean n s ≃ₗᵢ[ℝ] ToroidalZeroMean n (-s) where
  toFun u := ⟨rieszEquiv n s u.1, by simp⟩
  map_add' u v := Subtype.ext (map_add (rieszEquiv n s) u.1 v.1)
  map_smul' r u := Subtype.ext (map_smul (rieszEquiv n s) r u.1)
  invFun w := ⟨(rieszEquiv n s).symm w.1, by simp⟩
  left_inv u := Subtype.ext ((rieszEquiv n s).left_inv u.1)
  right_inv w := Subtype.ext ((rieszEquiv n s).right_inv w.1)
  norm_map' u := (rieszEquiv n s).norm_map u.1

@[simp, grind =] theorem zeroMeanRieszEquiv_coe (u : ToroidalZeroMean n s) :
    (zeroMeanRieszEquiv n s u : ToroidalSobolev n (-s)) = rieszEquiv n s u := by rfl

@[simp, grind =] theorem zeroMeanRieszEquiv_symm_coe (w : ToroidalZeroMean n (-s)) :
    ((zeroMeanRieszEquiv n s).symm w : ToroidalSobolev n s) = (rieszEquiv n s).symm w := by rfl

/-- Isometric real linear equivalence
`ToroidalZeroMean n (-s) ≃ₗᵢ[ℝ] StrongDual ℝ (ToroidalZeroMean n s)` induced by `dualPairing`. -/
def zeroMeanToDualEquiv (n : ℕ) (s : ℝ) :
    ToroidalZeroMean n (-s) ≃ₗᵢ[ℝ] StrongDual ℝ (ToroidalZeroMean n s) where
  toFun f := ((dualPairingCLM n s).flip f.1).comp (toroidalZeroMeanSubmodule n s).subtypeL
  map_add' f₁ f₂ := by ext g; simp
  map_smul' r f := by ext g; simp
  invFun φ := zeroMeanRieszEquiv n s
    ((InnerProductSpace.toDual ℝ (ToroidalZeroMean n s)).symm φ)
  left_inv f := by
    have hfl : ((dualPairingCLM n s).flip f.1).comp (toroidalZeroMeanSubmodule n s).subtypeL =
        InnerProductSpace.toDual ℝ (ToroidalZeroMean n s) ((zeroMeanRieszEquiv n s).symm f) := by
      ext g
      change dualPairing (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) =
        ⟪(zeroMeanRieszEquiv n s).symm f, g⟫_ℝ
      rw [dualPairing_eq_inner_rieszEquiv_symm]
      rfl
    change zeroMeanRieszEquiv n s ((InnerProductSpace.toDual ℝ (ToroidalZeroMean n s)).symm
      (((dualPairingCLM n s).flip f.1).comp (toroidalZeroMeanSubmodule n s).subtypeL)) = f
    rw [hfl, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  right_inv φ := by
    ext g
    change dualPairing (g : ToroidalSobolev n s) (rieszEquiv n s
      ((InnerProductSpace.toDual ℝ (ToroidalZeroMean n s)).symm φ).1) = φ g
    rw [dualPairing_rieszEquiv, ToroidalZeroMean.inner_subtype,
      InnerProductSpace.toDual_symm_apply]
  norm_map' f := by
    have hfl : ((dualPairingCLM n s).flip f.1).comp (toroidalZeroMeanSubmodule n s).subtypeL =
        InnerProductSpace.toDual ℝ (ToroidalZeroMean n s) ((zeroMeanRieszEquiv n s).symm f) := by
      ext g
      change dualPairing (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) =
        ⟪(zeroMeanRieszEquiv n s).symm f, g⟫_ℝ
      rw [dualPairing_eq_inner_rieszEquiv_symm]
      rfl
    change ‖((dualPairingCLM n s).flip f.1).comp (toroidalZeroMeanSubmodule n s).subtypeL‖ = ‖f‖
    rw [hfl, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

@[simp, grind =] theorem zeroMeanToDualEquiv_apply_apply (f : ToroidalZeroMean n (-s))
    (g : ToroidalZeroMean n s) :
    zeroMeanToDualEquiv n s f g =
      dualPairing (g : ToroidalSobolev n s) (f : ToroidalSobolev n (-s)) := by rfl

end DualityAndRiesz

/-! ### 2. Basis Modes, Truncation, and Nontriviality -/

section ModesAndTruncation

variable {n : ℕ} {s : ℝ}

private theorem memℓp_two_of_support_subset {c : (Fin n → ℤ) → ℂ} {S : Set (Fin n → ℤ)}
    (hS : S.Finite) (hc : ∀ η, η ∉ S → c η = 0) :
    Memℓp (fun η ↦ besselWeight s η • c η) 2 := by
  refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by norm_num : (0 : ℝ≥0∞) ≤ 2)
  refine hS.subset fun η hη ↦ ?_
  by_contra hnot
  exact hη (by simp [hc η hnot])

/-- The real cosine Fourier mode `ξ ↦ cos(2π ξ·x)` in `ToroidalSobolev n s`,
with coefficients `(1 / 2) δ_{η, ξ} + (1 / 2) δ_{η, -ξ}`. -/
def singleCos (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) : ToroidalSobolev n s where
  coeff η := (1 / 2 : ℂ) * (if η = ξ then 1 else 0) + (1 / 2 : ℂ) * (if η = -ξ then 1 else 0)
  hermitian η := by
    have h1 : (-η = ξ ↔ η = -ξ) := neg_eq_iff_eq_neg
    have h2 : (-η = -ξ ↔ η = ξ) := neg_inj
    simp only [h1, h2, map_add, map_mul, map_div₀, map_one, map_ofNat]
    split_ifs <;> simp
  memℓp := memℓp_two_of_support_subset ((Set.finite_singleton ξ).union (Set.finite_singleton (-ξ)))
    fun η hη ↦ by
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hη
      simp [hη.1, hη.2]

theorem singleCos_def (n : ℕ) (s : ℝ) (ξ η : Fin n → ℤ) :
    (singleCos n s ξ).coeff η =
      (1 / 2 : ℂ) * (if η = ξ then 1 else 0) + (1 / 2 : ℂ) * (if η = -ξ then 1 else 0) := by
  rfl

@[simp, grind =] theorem singleCos_coeff (n : ℕ) (s : ℝ) (ξ η : Fin n → ℤ) :
    (singleCos n s ξ).coeff η =
      (1 / 2 : ℂ) * (if η = ξ then 1 else 0) + (1 / 2 : ℂ) * (if η = -ξ then 1 else 0) := by
  rfl

/-- `singleCos` is even in the wavevector `ξ`. -/
theorem singleCos_neg (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) :
    singleCos n s (-ξ) = singleCos n s ξ := by
  ext η; simp [add_comm]

/-- For nonzero `ξ`, `singleCos n s ξ` has zero mean. -/
theorem singleCos_coeff_zero_of_ne_zero {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    (singleCos n s ξ).coeff 0 = 0 := by
  simp [Ne.symm hξ, Ne.symm (neg_ne_zero.2 hξ)]

/-- Norm of the constant mode `singleCos n s 0` is `1`. -/
theorem norm_singleCos_zero (n : ℕ) (s : ℝ) : ‖singleCos n s 0‖ = 1 := by
  have hsq : ‖singleCos n s 0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_tsum, tsum_eq_single (0 : Fin n → ℤ)]
    · simp; norm_num
    · intro η hη; simp [hη]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Squared norm of `singleCos n s ξ` for `ξ ≠ 0` is `(1 + waveNormSq ξ) ^ s / 2`. -/
theorem norm_sq_singleCos_of_ne_zero {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    ‖singleCos n s ξ‖ ^ 2 = (1 + waveNormSq ξ) ^ s / 2 := by
  have hne : ξ ≠ -ξ := fun h ↦ hξ (by
    ext j; have hj := congrFun h j; simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢; omega)
  have hsum : (∑' η : Fin n → ℤ, (1 + waveNormSq η) ^ s * ‖(singleCos n s ξ).coeff η‖ ^ 2) =
      ∑ η ∈ ({ξ, -ξ} : Finset (Fin n → ℤ)),
        (1 + waveNormSq η) ^ s * ‖(singleCos n s ξ).coeff η‖ ^ 2 := by
    refine tsum_eq_sum fun η hη ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hη
    simp [hη.1, hη.2]
  rw [norm_sq_eq_tsum, hsum, Finset.sum_pair hne]
  have hval : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  simp only [singleCos_coeff, ite_true, hne, hne.symm, ite_false, mul_one, mul_zero,
    add_zero, zero_add, waveNormSq_neg, hval]
  ring

/-- Canonical unit-norm witness in `H¹_#(𝕋¹)`: `‖singleCos 1 1 (fun _ ↦ 1)‖ = 1`. -/
theorem norm_singleCos_one_one : ‖singleCos 1 1 (fun _ ↦ 1)‖ = 1 := by
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  have hsq : ‖singleCos 1 1 (fun _ ↦ 1)‖ ^ 2 = 1 := by
    rw [norm_sq_singleCos_of_ne_zero hne, waveNormSq_def]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- The real sine Fourier mode `ξ ↦ sin(2π ξ·x)` in `ToroidalSobolev n s`,
with coefficients `(i / 2) δ_{η, -ξ} - (i / 2) δ_{η, ξ}`. -/
def singleSin (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) : ToroidalSobolev n s where
  coeff η :=
    (Complex.I / 2) * (if η = -ξ then 1 else 0) - (Complex.I / 2) * (if η = ξ then 1 else 0)
  hermitian η := by
    have h1 : (-η = -ξ ↔ η = ξ) := neg_inj
    have h2 : (-η = ξ ↔ η = -ξ) := neg_eq_iff_eq_neg
    simp only [h1, h2, map_sub, map_mul, map_div₀, Complex.conj_I, map_ofNat]
    split_ifs <;> simp <;> ring
  memℓp := memℓp_two_of_support_subset ((Set.finite_singleton ξ).union (Set.finite_singleton (-ξ)))
    fun η hη ↦ by
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hη
      simp [hη.1, hη.2]

theorem singleSin_def (n : ℕ) (s : ℝ) (ξ η : Fin n → ℤ) :
    (singleSin n s ξ).coeff η =
      (Complex.I / 2) * (if η = -ξ then 1 else 0) -
        (Complex.I / 2) * (if η = ξ then 1 else 0) := by
  rfl

@[simp, grind =] theorem singleSin_coeff (n : ℕ) (s : ℝ) (ξ η : Fin n → ℤ) :
    (singleSin n s ξ).coeff η =
      (Complex.I / 2) * (if η = -ξ then 1 else 0) -
        (Complex.I / 2) * (if η = ξ then 1 else 0) := by
  rfl

@[simp] theorem singleSin_zero (n : ℕ) (s : ℝ) : singleSin n s 0 = 0 := by
  ext η; simp

/-- `singleSin` is odd in the wavevector `ξ`. -/
theorem singleSin_neg (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) :
    singleSin n s (-ξ) = -singleSin n s ξ := by
  ext η; simp

/-- Every `singleSin` mode has zero mean. -/
theorem singleSin_coeff_zero (n : ℕ) (s : ℝ) (ξ : Fin n → ℤ) :
    (singleSin n s ξ).coeff 0 = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp [Ne.symm hξ, Ne.symm (neg_ne_zero.2 hξ)]

/-- Squared norm of `singleSin n s ξ` for `ξ ≠ 0` is `(1 + waveNormSq ξ) ^ s / 2`. -/
theorem norm_sq_singleSin_of_ne_zero {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    ‖singleSin n s ξ‖ ^ 2 = (1 + waveNormSq ξ) ^ s / 2 := by
  have hne : ξ ≠ -ξ := fun h ↦ hξ (by
    ext j; have hj := congrFun h j; simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢; omega)
  have hsum : (∑' η : Fin n → ℤ, (1 + waveNormSq η) ^ s * ‖(singleSin n s ξ).coeff η‖ ^ 2) =
      ∑ η ∈ ({ξ, -ξ} : Finset (Fin n → ℤ)),
        (1 + waveNormSq η) ^ s * ‖(singleSin n s ξ).coeff η‖ ^ 2 := by
    refine tsum_eq_sum fun η hη ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hη
    simp [hη.1, hη.2]
  rw [norm_sq_eq_tsum, hsum, Finset.sum_pair hne]
  have hval : ‖Complex.I / 2‖ ^ 2 = 1 / 4 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]; norm_num
  have hval' : ‖-(Complex.I / 2)‖ ^ 2 = 1 / 4 := by rw [norm_neg]; exact hval
  simp only [singleSin_coeff, ite_true, hne, hne.symm, ite_false, mul_one, mul_zero,
    zero_sub, sub_zero, waveNormSq_neg, hval, hval']
  ring

/-- `singleCos n s ξ` and `singleSin n s ξ` are orthogonal in `ToroidalSobolev n s`. -/
theorem inner_singleCos_singleSin (ξ : Fin n → ℤ) :
    ⟪singleCos n s ξ, singleSin n s ξ⟫_ℝ = 0 := by
  rw [inner_eq_re_tsum]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hne : ξ ≠ -ξ := fun h ↦ hξ (by
      ext j; have hj := congrFun h j; simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢; omega)
    have hsum : (∑' η : Fin n → ℤ, ((1 + waveNormSq η) ^ s : ℝ) •
        (starRingEnd ℂ ((singleCos n s ξ).coeff η) * (singleSin n s ξ).coeff η)) =
        ∑ η ∈ ({ξ, -ξ} : Finset (Fin n → ℤ)), ((1 + waveNormSq η) ^ s : ℝ) •
          (starRingEnd ℂ ((singleCos n s ξ).coeff η) * (singleSin n s ξ).coeff η) := by
      refine tsum_eq_sum fun η hη ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hη
      simp [hη.1, hη.2]
    rw [hsum, Finset.sum_pair hne]
    simp [hne, hne.symm, waveNormSq_neg, Complex.real_smul]

instance : Nontrivial (ToroidalSobolev n s) :=
  ⟨⟨singleCos n s 0, 0, fun h ↦ by
    have h0 := congrArg (fun u : ToroidalSobolev n s ↦ u.coeff 0) h
    simp at h0⟩⟩

/-- When `0 < n`, `ToroidalZeroMean n s` is nontrivial, witnessed by the first coordinate
fundamental cosine mode `singleCos n s (Pi.single ⟨0, hn⟩ 1)`. -/
theorem zeroMean_nontrivial {n : ℕ} (hn : 0 < n) (s : ℝ) :
    Nontrivial (ToroidalZeroMean n s) := by
  let ξ₀ : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have hξ₀ : ξ₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    simp [ξ₀] at h0
  have hne : ξ₀ ≠ -ξ₀ := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    simp [ξ₀] at h0
  refine ⟨⟨⟨singleCos n s ξ₀,
    mem_toroidalZeroMeanSubmodule.2 (singleCos_coeff_zero_of_ne_zero hξ₀)⟩, 0, fun h ↦ ?_⟩⟩
  have hcoeff := congrArg (fun w : ToroidalZeroMean n s ↦ w.1.coeff ξ₀) h
  simp only [singleCos_coeff, ite_true, hne, ite_false, mul_one, mul_zero, add_zero,
    ZeroMemClass.coe_zero, zero_coeff] at hcoeff
  norm_num at hcoeff

/-- Dual supremum norm characterization `‖g‖ = sSup {|dualPairing g f| / ‖f‖ : f ≠ 0}`. -/
theorem norm_eq_sSup_dualPairing (g : ToroidalSobolev n s) :
    ‖g‖ = sSup ((fun f : ToroidalSobolev n (-s) ↦ |dualPairing g f| / ‖f‖) '' {f | f ≠ 0}) := by
  let S : Set ℝ := (fun f : ToroidalSobolev n (-s) ↦ |dualPairing g f| / ‖f‖) '' {f | f ≠ 0}
  have hne : S.Nonempty := ⟨_, ⟨singleCos n (-s) 0, fun h ↦ by
    have h0 := congrArg (fun u : ToroidalSobolev n (-s) ↦ u.coeff 0) h
    simp at h0, rfl⟩⟩
  have hbdd : ∀ y ∈ S, y ≤ ‖g‖ := by
    rintro y ⟨f, hf, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.2 hf)).2 (abs_dualPairing_le g f)
  refine le_antisymm ?_ (csSup_le hne hbdd)
  rcases eq_or_ne g 0 with rfl | hg
  · rw [norm_zero]
    obtain ⟨_, f, hf, rfl⟩ := hne
    exact (div_nonneg (abs_nonneg _) (norm_nonneg _)).trans
      (le_csSup ⟨‖(0 : ToroidalSobolev n s)‖, hbdd⟩ ⟨f, hf, rfl⟩)
  · have hr : rieszEquiv n s g ≠ 0 := fun h ↦ hg ((rieszEquiv n s).map_eq_zero_iff.1 h)
    have hmem : |dualPairing g (rieszEquiv n s g)| / ‖rieszEquiv n s g‖ ∈ S :=
      ⟨rieszEquiv n s g, hr, rfl⟩
    have heq : |dualPairing g (rieszEquiv n s g)| / ‖rieszEquiv n s g‖ = ‖g‖ := by
      rw [dualPairing_rieszEquiv, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map,
        abs_of_nonneg (sq_nonneg _), sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hg)]
    exact heq ▸ le_csSup ⟨‖g‖, hbdd⟩ hmem

private theorem besselWeight_freqTrunc_le (m : ℕ) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    besselWeight s ξ * ‖if waveNormSq ξ ≤ (m : ℝ) ^ 2 then u.coeff ξ else 0‖ ≤
      1 * (besselWeight s ξ * ‖u.coeff ξ‖) := by
  rw [one_mul]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, mul_zero]; exact mul_nonneg (besselWeight_nonneg s ξ) (norm_nonneg _)

/-- Finite-ball spectral truncation `S_m : ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s`
retaining modes with `waveNormSq ξ ≤ (m : ℝ) ^ 2`. -/
def freqTrunc (n : ℕ) (s : ℝ) (m : ℕ) : ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { coeff := fun ξ ↦ if waveNormSq ξ ≤ (m : ℝ) ^ 2 then u.coeff ξ else 0
          hermitian := fun ξ ↦ by
            rw [waveNormSq_neg]
            split_ifs
            · exact u.hermitian ξ
            · simp
          memℓp := memℓp_of_forall_le zero_le_one (besselWeight_freqTrunc_le m u) }
      map_add' := fun u v ↦ by ext ξ; simp only [add_coeff]; split_ifs <;> simp
      map_smul' := fun r u ↦ by ext ξ; simp only [smul_coeff]; split_ifs <;> simp }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (besselWeight_freqTrunc_le m u)

theorem freqTrunc_def (n : ℕ) (s : ℝ) (m : ℕ) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (freqTrunc n s m u).coeff ξ = if waveNormSq ξ ≤ (m : ℝ) ^ 2 then u.coeff ξ else 0 := by rfl

@[simp, grind =] theorem freqTrunc_coeff (n : ℕ) (s : ℝ) (m : ℕ) (u : ToroidalSobolev n s)
    (ξ : Fin n → ℤ) :
    (freqTrunc n s m u).coeff ξ = if waveNormSq ξ ≤ (m : ℝ) ^ 2 then u.coeff ξ else 0 := by rfl

/-- `freqTrunc n s m` is a contraction. -/
theorem norm_freqTrunc_le (n : ℕ) (s : ℝ) (m : ℕ) (u : ToroidalSobolev n s) :
    ‖freqTrunc n s m u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le (u := u) (v := freqTrunc n s m u) zero_le_one
    (besselWeight_freqTrunc_le m u)

/-- `freqTrunc n s m` is idempotent. -/
@[simp] theorem freqTrunc_idem (n : ℕ) (s : ℝ) (m : ℕ) (u : ToroidalSobolev n s) :
    freqTrunc n s m (freqTrunc n s m u) = freqTrunc n s m u := by
  ext ξ; simp only [freqTrunc_coeff]; split_ifs <;> simp

/-- Strong convergence of finite-ball truncations: `freqTrunc n s m u → u` as `m → ∞`. -/
theorem tendsto_freqTrunc (u : ToroidalSobolev n s) :
    Tendsto (fun m ↦ freqTrunc n s m u) atTop (𝓝 u) := by
  refine tendsto_of_tendsto_coeff (hasSum_sq_besselWeight_mul_norm_coeff u).summable ?_ ?_
  · intro ξ
    let M : ℕ := Nat.ceil (waveNormSq ξ) + 1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    have hle : waveNormSq ξ ≤ (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ M by omega).trans hm
      have hceil : waveNormSq ξ ≤ m :=
        (Nat.le_ceil _).trans (by exact_mod_cast hm.trans' (Nat.le_succ _))
      nlinarith
    simp [hle]
  · refine Eventually.of_forall fun m ξ ↦ ?_
    rw [freqTrunc_coeff]
    split_ifs
    · rw [sub_self, norm_zero, mul_zero, zero_pow two_ne_zero]; positivity
    · simp only [zero_sub, norm_neg, le_refl]

end ModesAndTruncation

/-! ### 3. Isometric Identification with `L²(𝕋ⁿ; ℝ)` (`toL2`) -/

section L2Identification

variable {n : ℕ}

private def lpCastMeasure {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin n))} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h f) ξ = UnitAddTorus.mFourierCoeff f ξ := by
  subst h; rfl

private theorem coeFn_lpCastMeasure_symm {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₂) :
    ((lpCastMeasure h).symm f : α → ℂ) =ᵐ[μ₁] f := by subst h; rfl

private def mFourierReprVol (n : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) ≃ₗᵢ[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n))).trans
    UnitAddTorus.mFourierBasis.repr

private theorem mFourierReprVol_apply (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) (ξ : Fin n → ℤ) :
    mFourierReprVol n f ξ = UnitAddTorus.mFourierCoeff f ξ :=
  (UnitAddTorus.mFourierBasis_repr _ ξ).trans (mFourierCoeff_lpCastMeasure _ f ξ)

private theorem mFourierReprVol_symm_single (n : ℕ) (ξ : Fin n → ℤ) (c : ℂ) :
    ((mFourierReprVol n).symm (lp.single 2 ξ c) : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
      fun z ↦ c * UnitAddTorus.mFourier ξ z := by
  let f : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) :=
    c • UnitAddTorus.mFourierLp (d := Fin n) 2 ξ
  have h1 : UnitAddTorus.mFourierBasis.repr.symm (lp.single 2 ξ c) = f := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, ← UnitAddTorus.coe_mFourierBasis,
      HilbertBasis.repr_self]
    ext η
    simp [lp.single_apply, Pi.single_apply]
  have h2 : ((mFourierReprVol n).symm (lp.single 2 ξ c) : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
      (f : UnitAddTorus (Fin n) → ℂ) := by
    change ((lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n))).symm
      (UnitAddTorus.mFourierBasis.repr.symm (lp.single 2 ξ c)) : UnitAddTorus (Fin n) → ℂ) =ᵐ[_] _
    rw [h1]
    exact coeFn_lpCastMeasure_symm _ f
  have h3 : (f : UnitAddTorus (Fin n) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle]
      fun z ↦ c * UnitAddTorus.mFourier ξ z := by
    filter_upwards [Lp.coeFn_smul c (UnitAddTorus.mFourierLp (d := Fin n) 2 ξ),
      UnitAddTorus.coeFn_mFourierLp (d := Fin n) 2 ξ] with z h1z h2z
    rw [h1z, Pi.smul_apply, smul_eq_mul, h2z]
  exact h2.trans (h3.filter_mono
    (le_of_eq (congrArg ae (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n)))))

private def toComplexL2 (n : ℕ) :
    ToroidalSobolev n 0 →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) where
  toFun u := (mFourierReprVol n).symm (toℓ2 u)
  map_add' u v := by rw [map_add, map_add]
  map_smul' r u := by
    have h1 : r • toℓ2 u = (r : ℂ) • toℓ2 u := by
      ext η
      rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul]
    have h2 : r • (mFourierReprVol n).symm (toℓ2 u) =
        (r : ℂ) • (mFourierReprVol n).symm (toℓ2 u) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul r ((mFourierReprVol n).symm (toℓ2 u)),
        Lp.coeFn_smul (r : ℂ) ((mFourierReprVol n).symm (toℓ2 u))] with z hz1 hz2
      rw [hz1, hz2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [map_smul, RingHom.id_apply, h1, map_smul, h2]
  norm_map' u := by
    change ‖(mFourierReprVol n).symm (toℓ2 u)‖ = ‖u‖
    rw [LinearIsometryEquiv.norm_map, norm_toℓ2]

private theorem norm_ofReal_compLpL (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    ‖Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin n))) f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with z hz
  rw [hz, Complex.ofRealCLM_apply, Complex.norm_real]

private theorem re_compLpL_ofReal_compLpL (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin n)))
      (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin n))) f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL
      (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin n))) f),
    Complex.ofRealCLM.coeFn_compLpL f] with z hz1 hz2
  simp [hz1, hz2]

private theorem ofReal_compLpL_re_toComplexL2 (n : ℕ) (u : ToroidalSobolev n 0) :
    Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin n)))
      (Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin n))) (toComplexL2 n u)) =
        toComplexL2 n u := by
  let μ : Measure (UnitAddTorus (Fin n)) := volume
  let F : Lp ℂ 2 μ := toComplexL2 n u
  let G : Lp ℂ 2 μ := Complex.conjLIE.toContinuousLinearMap.compLpL 2 μ F
  have hg : (G : UnitAddTorus (Fin n) → ℂ) =ᵐ[μ] fun z ↦ starRingEnd ℂ (F z) :=
    Complex.conjLIE.toContinuousLinearMap.coeFn_compLpL F
  have hGF : G = F := by
    apply (mFourierReprVol n).injective
    ext ξ
    have hGF_coeff :
        UnitAddTorus.mFourierCoeff G ξ = starRingEnd ℂ (UnitAddTorus.mFourierCoeff F (-ξ)) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have h1 : (∫ z : UnitAddTorus (Fin n), mFourier (-ξ) z • G z) =
          ∫ z : UnitAddTorus (Fin n), starRingEnd ℂ (mFourier (- -ξ) z • F z) := by
        refine integral_congr_ae (hg.mono fun z hz ↦ ?_)
        simp only [neg_neg, smul_eq_mul, hz, map_mul, mFourier_neg]
      rw [h1, integral_conj]
    have hm1 : UnitAddTorus.mFourierCoeff F (-ξ) = u.coeff (-ξ) := by
      rw [← mFourierReprVol_apply]
      change mFourierReprVol n ((mFourierReprVol n).symm (toℓ2 u)) (-ξ) = u.coeff (-ξ)
      rw [LinearIsometryEquiv.apply_symm_apply, toℓ2_apply, besselWeight_zero_left,
        Complex.ofReal_one, one_mul]
    have hm2 : UnitAddTorus.mFourierCoeff F ξ = u.coeff ξ := by
      rw [← mFourierReprVol_apply]
      change mFourierReprVol n ((mFourierReprVol n).symm (toℓ2 u)) ξ = u.coeff ξ
      rw [LinearIsometryEquiv.apply_symm_apply, toℓ2_apply, besselWeight_zero_left,
        Complex.ofReal_one, one_mul]
    rw [mFourierReprVol_apply, mFourierReprVol_apply, hGF_coeff, hm1, hm2, u.hermitian ξ,
      Complex.conj_conj]
  have hconj : (fun z : UnitAddTorus (Fin n) ↦ starRingEnd ℂ (F z)) =ᵐ[μ] F :=
    hg.symm.trans (by rw [hGF])
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLpL 2 μ F),
    Complex.reCLM.coeFn_compLpL F, hconj] with z hz1 hz2 hzc
  have him : (F z).im = 0 := Complex.conj_eq_iff_im.1 hzc
  rw [hz1, Complex.ofRealCLM_apply, hz2, Complex.reCLM_apply]
  exact Complex.ext rfl him.symm

private theorem hermitian_mFourierCoeff_ofReal (n : ℕ)
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n)))) (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (Complex.ofRealCLM.compLpL 2 volume f) (-ξ) =
      starRingEnd ℂ (UnitAddTorus.mFourierCoeff (Complex.ofRealCLM.compLpL 2 volume f) ξ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hae := Complex.ofRealCLM.coeFn_compLpL f
  have h1 : (∫ z : UnitAddTorus (Fin n),
      mFourier (- -ξ) z • (Complex.ofRealCLM.compLpL 2 volume f) z) =
      ∫ z : UnitAddTorus (Fin n), starRingEnd ℂ (mFourier (-ξ) z • (f z : ℂ)) := by
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    simp only [neg_neg, smul_eq_mul, hz, Complex.ofRealCLM_apply, map_mul, mFourier_neg,
      Complex.conj_conj, Complex.conj_ofReal]
  have h2 : (∫ z : UnitAddTorus (Fin n),
      mFourier (-ξ) z • (Complex.ofRealCLM.compLpL 2 volume f) z) =
      ∫ z : UnitAddTorus (Fin n), mFourier (-ξ) z • (f z : ℂ) := by
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    simp only [smul_eq_mul, hz, Complex.ofRealCLM_apply]
  rw [h1, h2, integral_conj]

/-- Isometric real linear equivalence between `ToroidalSobolev n 0` and the real Hilbert space
`L²(UnitAddTorus (Fin n); ℝ)`. -/
def toL2 (n : ℕ) :
    ToroidalSobolev n 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n))) where
  toFun u := Complex.reCLM.compLpL 2 volume (toComplexL2 n u)
  map_add' u v := by rw [map_add, map_add]
  map_smul' r u := by rw [map_smul, map_smul, RingHom.id_apply]
  invFun f :=
    { coeff := fun ξ ↦ UnitAddTorus.mFourierCoeff (Complex.ofRealCLM.compLpL 2 volume f) ξ
      hermitian := hermitian_mFourierCoeff_ofReal n f
      memℓp := by
        have hm := lp.memℓp (mFourierReprVol n (Complex.ofRealCLM.compLpL 2 volume f))
        convert hm using 1
        ext ξ
        rw [mFourierReprVol_apply, Complex.real_smul, besselWeight_zero_left, Complex.ofReal_one,
          one_mul] }
  left_inv u := by
    ext ξ
    have hcoeff : UnitAddTorus.mFourierCoeff
        (Complex.ofRealCLM.compLpL 2 volume (Complex.reCLM.compLpL 2 volume (toComplexL2 n u)))
        ξ = UnitAddTorus.mFourierCoeff (toComplexL2 n u) ξ := by
      rw [ofReal_compLpL_re_toComplexL2]
    change UnitAddTorus.mFourierCoeff
        (Complex.ofRealCLM.compLpL 2 volume (Complex.reCLM.compLpL 2 volume (toComplexL2 n u)))
        ξ = u.coeff ξ
    rw [hcoeff, ← mFourierReprVol_apply]
    change mFourierReprVol n ((mFourierReprVol n).symm (toℓ2 u)) ξ = u.coeff ξ
    rw [LinearIsometryEquiv.apply_symm_apply, toℓ2_apply, besselWeight_zero_left,
      Complex.ofReal_one, one_mul]
  right_inv f := by
    have hcomp : toComplexL2 n
        { coeff := fun ξ ↦ UnitAddTorus.mFourierCoeff (Complex.ofRealCLM.compLpL 2 volume f) ξ
          hermitian := hermitian_mFourierCoeff_ofReal n f
          memℓp := by
            have hm := lp.memℓp (mFourierReprVol n (Complex.ofRealCLM.compLpL 2 volume f))
            convert hm using 1; ext ξ
            rw [mFourierReprVol_apply, Complex.real_smul, besselWeight_zero_left,
              Complex.ofReal_one, one_mul] } =
        Complex.ofRealCLM.compLpL 2 volume f := by
      apply (mFourierReprVol n).injective
      ext ξ
      change mFourierReprVol n ((mFourierReprVol n).symm _) ξ = _
      rw [LinearIsometryEquiv.apply_symm_apply, mFourierReprVol_apply]
      simp [toℓ2_apply]
    dsimp only
    rw [hcomp, re_compLpL_ofReal_compLpL]
  norm_map' u := by
    change ‖Complex.reCLM.compLpL 2 volume (toComplexL2 n u)‖ = ‖u‖
    rw [← norm_ofReal_compLpL, ofReal_compLpL_re_toComplexL2, (toComplexL2 n).norm_map]

/-- `toL2` preserves the `L²` norm. -/
theorem norm_toL2 (n : ℕ) (u : ToroidalSobolev n 0) : ‖toL2 n u‖ = ‖u‖ :=
  (toL2 n).norm_map u

/-- `toL2` preserves the real Hilbert inner product. -/
theorem inner_toL2 (n : ℕ) (u v : ToroidalSobolev n 0) : ⟪toL2 n u, toL2 n v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (toL2 n).inner_map_map u v

/-- The Fourier coefficients of `(toL2 n).symm f` are the Haar Fourier coefficients of `f`. -/
theorem toL2_symm_coeff (n : ℕ) (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n))))
    (ξ : Fin n → ℤ) :
    ((toL2 n).symm f).coeff ξ = UnitAddTorus.mFourierCoeff (fun z ↦ (f z : ℂ)) ξ := by
  change UnitAddTorus.mFourierCoeff (Complex.ofRealCLM.compLpL 2 volume f) ξ = _
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae ((Complex.ofRealCLM.coeFn_compLpL f).mono fun z hz ↦ by
    simp [hz, smul_eq_mul])

/-- The Haar Fourier coefficients of `toL2 n u` recover `u.coeff`. -/
@[simp] theorem mFourierCoeff_toL2 (n : ℕ) (u : ToroidalSobolev n 0) (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (toL2 n u z : ℂ)) ξ = u.coeff ξ := by
  rw [← toL2_symm_coeff n (toL2 n u) ξ, LinearIsometryEquiv.symm_apply_apply]

/-- `toL2 n` maps `singleCos n 0 ξ` to `z ↦ (UnitAddTorus.mFourier ξ z).re` almost everywhere. -/
theorem toL2_singleCos (n : ℕ) (ξ : Fin n → ℤ) :
    (toL2 n (singleCos n 0 ξ) : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      fun z ↦ (UnitAddTorus.mFourier ξ z).re := by
  have hℓ : toℓ2 (singleCos n 0 ξ) =
      (1 / 2 : ℂ) • lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 ξ 1 +
        (1 / 2 : ℂ) • lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 (-ξ) 1 := by
    ext η
    rw [toℓ2_apply, besselWeight_zero_left, Complex.ofReal_one, one_mul, singleCos_coeff,
      lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp [smul_eq_mul]
  have hc : toComplexL2 n (singleCos n 0 ξ) =
      (1 / 2 : ℂ) • (mFourierReprVol n).symm (lp.single 2 ξ 1) +
        (1 / 2 : ℂ) • (mFourierReprVol n).symm (lp.single 2 (-ξ) 1) := by
    change (mFourierReprVol n).symm (toℓ2 (singleCos n 0 ξ)) = _
    rw [hℓ, map_add, map_smul, map_smul]
  have hre := Complex.reCLM.coeFn_compLpL (toComplexL2 n (singleCos n 0 ξ))
  have hsum := Lp.coeFn_add ((1 / 2 : ℂ) • (mFourierReprVol n).symm (lp.single 2 ξ 1))
    ((1 / 2 : ℂ) • (mFourierReprVol n).symm (lp.single 2 (-ξ) 1))
  have hs1 := Lp.coeFn_smul (1 / 2 : ℂ) ((mFourierReprVol n).symm (lp.single 2 ξ 1))
  have hs2 := Lp.coeFn_smul (1 / 2 : ℂ) ((mFourierReprVol n).symm (lp.single 2 (-ξ) 1))
  filter_upwards [hre, hsum, hs1, hs2, mFourierReprVol_symm_single n ξ 1,
    mFourierReprVol_symm_single n (-ξ) 1] with z h1 h2 h3 h4 h5 h6
  change (Complex.reCLM.compLpL 2 volume (toComplexL2 n (singleCos n 0 ξ))) z = _
  rw [h1, Complex.reCLM_apply, hc, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
    h5, h6, one_mul, one_mul, mFourier_neg]
  simp [smul_eq_mul, Complex.add_re, Complex.mul_re]; ring

/-- `toL2 n` maps `singleSin n 0 ξ` to `z ↦ (UnitAddTorus.mFourier ξ z).im` almost everywhere. -/
theorem toL2_singleSin (n : ℕ) (ξ : Fin n → ℤ) :
    (toL2 n (singleSin n 0 ξ) : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      fun z ↦ (UnitAddTorus.mFourier ξ z).im := by
  have hℓ : toℓ2 (singleSin n 0 ξ) =
      (-Complex.I / 2) • lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 ξ 1 +
        (Complex.I / 2) • lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 (-ξ) 1 := by
    ext η
    rw [toℓ2_apply, besselWeight_zero_left, Complex.ofReal_one, one_mul, singleSin_coeff,
      lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp [smul_eq_mul]
    split_ifs <;> ring
  have hc : toComplexL2 n (singleSin n 0 ξ) =
      (-Complex.I / 2) • (mFourierReprVol n).symm (lp.single 2 ξ 1) +
        (Complex.I / 2) • (mFourierReprVol n).symm (lp.single 2 (-ξ) 1) := by
    change (mFourierReprVol n).symm (toℓ2 (singleSin n 0 ξ)) = _
    rw [hℓ, map_add, map_smul, map_smul]
  have hre := Complex.reCLM.coeFn_compLpL (toComplexL2 n (singleSin n 0 ξ))
  have hsum := Lp.coeFn_add ((-Complex.I / 2) • (mFourierReprVol n).symm (lp.single 2 ξ 1))
    ((Complex.I / 2) • (mFourierReprVol n).symm (lp.single 2 (-ξ) 1))
  have hs1 := Lp.coeFn_smul (-Complex.I / 2) ((mFourierReprVol n).symm (lp.single 2 ξ 1))
  have hs2 := Lp.coeFn_smul (Complex.I / 2) ((mFourierReprVol n).symm (lp.single 2 (-ξ) 1))
  filter_upwards [hre, hsum, hs1, hs2, mFourierReprVol_symm_single n ξ 1,
    mFourierReprVol_symm_single n (-ξ) 1] with z h1 h2 h3 h4 h5 h6
  change (Complex.reCLM.compLpL 2 volume (toComplexL2 n (singleSin n 0 ξ))) z = _
  rw [h1, Complex.reCLM_apply, hc, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
    h5, h6, one_mul, one_mul, mFourier_neg]
  simp [smul_eq_mul, Complex.add_re, Complex.mul_re]; ring

/-- On `ToroidalSobolev n 0`, `dualPairing` agrees with the `L²(𝕋ⁿ; ℝ)` integral pairing
`∫ z, toL2 n g z * toL2 n f z`. -/
theorem dualPairing_zero_eq_integral (g f : ToroidalSobolev n 0) :
    dualPairing g (recast (neg_zero : -(0 : ℝ) = 0).symm f) =
      ∫ z : UnitAddTorus (Fin n), toL2 n g z * toL2 n f z := by
  have hint : ∫ z : UnitAddTorus (Fin n), toL2 n g z * toL2 n f z = ⟪g, f⟫_ℝ := by
    rw [← inner_toL2 n g f, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.inner_apply, mul_comm]
  rw [hint, dualPairing_def, inner_eq_re_tsum]
  congr 1
  have hneg := (Equiv.neg (Fin n → ℤ)).tsum_eq
    (fun ξ ↦ ((1 + waveNormSq ξ) ^ (0 : ℝ) : ℝ) • (starRingEnd ℂ (g.coeff ξ) * f.coeff ξ))
  rw [← hneg]
  congr 1; ext ξ
  simp [g.hermitian ξ]

end L2Identification

end UnitAddTorus
