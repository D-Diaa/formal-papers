module

public import PaperLib.NumberTheory.ClassFieldHecke.RademacherExpansion

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rademacher's Exact Formula for `1 / Δ(q)` via Ford-Circle Telescoping

Completes the pure-proof under standard Lean axioms of Rademacher's convergent Kloosterman–Bessel
expansion for the
Fourier coefficients of `1 / Δ(q)` using Ford-circle arcs over
`CircleMethod.kloostermanCirclePairsNat N`, exact antiderivative telescoping via
`rademacherAntideriv`, weight-12 `SL(2, ℤ)` transformation of `CuspForm.discriminant`, the
`Real.besselI` Fourier–Laplace integral from `RademacherExpansion`, and an explicit `O(N⁻¹⁰)`
tail estimate.

## Main declarations

- `TauCeti.tendsto_sum_rademacherInverseDeltaTerm`: partial-sum convergence of the Rademacher
  `I₁₃` Kloosterman–Bessel series to `invDeltaCoeffTaylor (n + 1)` for every `n ≥ 1`.
-/

open scoped BigOperators MatrixGroups ModularForm Topology
open MeasureTheory Complex
open UpperHalfPlane hiding I

namespace TauCeti.RademacherProof

/-! ### 1. Ford-Circle Parameterization and Antiderivative FTC -/

private noncomputable def fordCurve (h k : ℕ) (t : ℝ) : ℂ :=
  (h : ℂ) / (k : ℂ) + I / ((k : ℂ) ^ 2 * (1 + (t : ℂ) * I))

private lemma fordCurve_im (h : ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (fordCurve h k t).im = 1 / ((k : ℝ) ^ 2 * (1 + t ^ 2)) := by
  dsimp only [fordCurve]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have ht0 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have h1 : (I / ((k : ℂ) ^ 2 * (1 + (t : ℂ) * I))) =
      ((t : ℂ) + I) / (((k : ℝ) ^ 2 * (1 + t ^ 2) : ℝ) : ℂ) := by
    have hden1 : (1 : ℂ) + (t : ℂ) * I ≠ 0 := one_add_mul_I_ne_zero t
    have hden2 : (((k : ℝ) ^ 2 * (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (pow_ne_zero 2 hk0) ht0
    have hmul : I * (((k : ℝ) ^ 2 * (1 + t ^ 2) : ℝ) : ℂ) =
        ((t : ℂ) + I) * ((k : ℂ) ^ 2 * (1 + (t : ℂ) * I)) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hk0)) hden1) hden2]
    exact hmul
  rw [Complex.add_im, h1]
  have hreal : ((h : ℂ) / (k : ℂ)).im = 0 := by
    rw [show (h : ℂ) / (k : ℂ) = (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  rw [hreal, zero_add, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
    zero_add]

private lemma fordCurve_im_pos (h : ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    0 < (fordCurve h k t).im := by
  rw [fordCurve_im h hk t]
  positivity

private noncomputable def fordCurveUHP (h k : ℕ) (hk : 1 ≤ k) (t : ℝ) : ℍ :=
  ⟨fordCurve h k t, fordCurve_im_pos h hk t⟩

private lemma hasDerivAt_fordCurve (h : ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (fordCurve h k) (1 / ((k : ℂ) ^ 2 * (1 + (t : ℂ) * I) ^ 2)) t := by
  have hkC : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (by omega : k ≠ 0))
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * I) I t := by
    have ha := (hasDerivAt_const t (1 : ℂ)).add
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I)
    convert ha using 1
    · ext s; simp
    · simp
  have h2 : HasDerivAt (fun s : ℝ ↦ (k : ℂ) ^ 2 * (1 + (s : ℂ) * I)) ((k : ℂ) ^ 2 * I) t :=
    h1.const_mul ((k : ℂ) ^ 2)
  have hinv := h2.inv (mul_ne_zero hkC (one_add_mul_I_ne_zero t))
  have h3 := (hasDerivAt_const t ((h : ℂ) / (k : ℂ))).add (hinv.const_mul I)
  convert h3 using 1
  · ext s; simp [fordCurve, div_eq_mul_inv]
  · have hden := one_add_mul_I_ne_zero t
    field_simp [hkC, hden]
    ring_nf; simp [Complex.I_sq]

private lemma fordCurve_eq_of_unimodular {h₁ h₂ k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hunim : (h₂ : ℤ) * (k₁ : ℤ) - (h₁ : ℤ) * (k₂ : ℤ) = 1) :
    fordCurve h₁ k₁ ((k₂ : ℝ) / (k₁ : ℝ)) = fordCurve h₂ k₂ (-((k₁ : ℝ) / (k₂ : ℝ))) := by
  dsimp only [fordCurve]
  have hk1C : (k₁ : ℂ) ≠ 0 := by exact_mod_cast (by omega : k₁ ≠ 0)
  have hk2C : (k₂ : ℂ) ≠ 0 := by exact_mod_cast (by omega : k₂ ≠ 0)
  have hunimC : (h₂ : ℂ) * (k₁ : ℂ) - (h₁ : ℂ) * (k₂ : ℂ) = 1 := by exact_mod_cast hunim
  have hd1 : (1 : ℂ) + (((k₂ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * I ≠ 0 := one_add_mul_I_ne_zero _
  have hd2 : (1 : ℂ) + ((-((k₁ : ℝ) / (k₂ : ℝ)) : ℝ) : ℂ) * I ≠ 0 := one_add_mul_I_ne_zero _
  have hne1 : (k₁ : ℂ) ^ 2 * (1 + (((k₂ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk1C) hd1
  have hne2 : (k₂ : ℂ) ^ 2 * (1 + ((-((k₁ : ℝ) / (k₂ : ℝ)) : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk2C) hd2
  have hlhs : (k₁ : ℂ) ^ 2 * (1 + (((k₂ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * I) =
      (k₁ : ℂ) * ((k₁ : ℂ) + (k₂ : ℂ) * I) := by push_cast; field_simp [hk1C]
  have hrhs : (k₂ : ℂ) ^ 2 * (1 + ((-((k₁ : ℝ) / (k₂ : ℝ)) : ℝ) : ℂ) * I) =
      (k₂ : ℂ) * ((k₂ : ℂ) - (k₁ : ℂ) * I) := by push_cast; field_simp [hk2C]; ring
  rw [hlhs, hrhs]
  have hne1' : (k₁ : ℂ) + (k₂ : ℂ) * I ≠ 0 := by
    intro h; apply hne1; rw [hlhs, h, mul_zero]
  have hne2' : (k₂ : ℂ) - (k₁ : ℂ) * I ≠ 0 := by
    intro h; apply hne2; rw [hrhs, h, mul_zero]
  have hlhs_div : (h₁ : ℂ) / (k₁ : ℂ) + I / ((k₁ : ℂ) * ((k₁ : ℂ) + (k₂ : ℂ) * I)) =
      ((h₁ : ℂ) * ((k₁ : ℂ) + (k₂ : ℂ) * I) + I) / ((k₁ : ℂ) * ((k₁ : ℂ) + (k₂ : ℂ) * I)) := by
    rw [div_add_div _ _ hk1C (mul_ne_zero hk1C hne1'), div_eq_div_iff
      (mul_ne_zero hk1C (mul_ne_zero hk1C hne1')) (mul_ne_zero hk1C hne1')]
    ring
  have hrhs_div : (h₂ : ℂ) / (k₂ : ℂ) + I / ((k₂ : ℂ) * ((k₂ : ℂ) - (k₁ : ℂ) * I)) =
      ((h₂ : ℂ) * ((k₂ : ℂ) - (k₁ : ℂ) * I) + I) / ((k₂ : ℂ) * ((k₂ : ℂ) - (k₁ : ℂ) * I)) := by
    rw [div_add_div _ _ hk2C (mul_ne_zero hk2C hne2'), div_eq_div_iff
      (mul_ne_zero hk2C (mul_ne_zero hk2C hne2')) (mul_ne_zero hk2C hne2')]
    ring
  rw [hlhs_div, hrhs_div, div_eq_div_iff (mul_ne_zero hk1C hne1') (mul_ne_zero hk2C hne2')]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have key :
      ((h₁ : ℂ) * ((k₁ : ℂ) + (k₂ : ℂ) * I) + I) * ((k₂ : ℂ) * ((k₂ : ℂ) - (k₁ : ℂ) * I)) -
      ((h₂ : ℂ) * ((k₂ : ℂ) - (k₁ : ℂ) * I) + I) * ((k₁ : ℂ) * ((k₁ : ℂ) + (k₂ : ℂ) * I)) =
      ((h₁ : ℂ) * (k₂ : ℂ) - (h₂ : ℂ) * (k₁ : ℂ) + 1) *
        (2 * (k₁ : ℂ) * (k₂ : ℂ) + ((k₂ : ℂ) ^ 2 - (k₁ : ℂ) ^ 2) * I) := by
    ring_nf; simp [hI2]; ring
  have hz : (h₁ : ℂ) * (k₂ : ℂ) - (h₂ : ℂ) * (k₁ : ℂ) + 1 = 0 := by linear_combination -hunimC
  rw [hz, zero_mul] at key
  linear_combination key

private lemma fordCurve_add_one (h : ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    fordCurve (h + k) k t = fordCurve h k t + 1 := by
  dsimp only [fordCurve]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp [hkC]
  ring

private noncomputable def fordIntegrand (n h k : ℕ) (hk : 1 ≤ k) (t : ℝ) : ℂ :=
  (_root_.ModularForm.discriminant (fordCurveUHP h k hk t))⁻¹ *
    Complex.exp (-2 * Real.pi * I * (n : ℂ) * fordCurve h k t) *
    (1 / ((k : ℂ) ^ 2 * (1 + (t : ℂ) * I) ^ 2))

private lemma continuous_fordIntegrand (n h : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (fordIntegrand n h k hk) := by
  have hval_cont : Continuous (fordCurve h k) := by
    unfold fordCurve
    refine Continuous.add continuous_const
      (Continuous.div continuous_const (by fun_prop) fun t ↦ ?_)
    exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast (by omega : k ≠ 0)))
      (one_add_mul_I_ne_zero t)
  have hcurve_cont : Continuous (fordCurveUHP h k hk) :=
    continuous_induced_rng.mpr hval_cont
  have hΔ_cont :
      Continuous fun t : ℝ ↦ _root_.ModularForm.discriminant (fordCurveUHP h k hk t) := by
    have hhol := (ModularFormClass.holo CuspForm.discriminant).continuous
    rw [show (CuspForm.discriminant : ℍ → ℂ) = _root_.ModularForm.discriminant from
      CuspForm.coe_discriminant] at hhol
    exact hhol.comp hcurve_cont
  refine Continuous.mul (Continuous.mul (hΔ_cont.inv₀ fun t ↦
    _root_.ModularForm.discriminant_ne_zero _) ?_) ?_
  · exact Complex.continuous_exp.comp (Continuous.mul continuous_const hval_cont)
  · refine Continuous.div continuous_const (by fun_prop) fun t ↦ ?_
    exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast (by omega : k ≠ 0)))
      (pow_ne_zero 2 (one_add_mul_I_ne_zero t))

private lemma integral_fordIntegrand_eq_sub (n h : ℕ) {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    ∫ t in a..b, fordIntegrand n h k hk t =
      rademacherAntideriv n (fordCurve h k b) - rademacherAntideriv n (fordCurve h k a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ rademacherAntideriv n (fordCurve h k t)) (fun t _ ↦ ?_)
    ((continuous_fordIntegrand n h hk).intervalIntegrable a b)
  have h1 := hasDerivAt_rademacherAntideriv n (fordCurve_im_pos h hk t)
  have h2 := hasDerivAt_fordCurve h hk t
  simpa [fordIntegrand, fordCurveUHP, Function.comp_def] using h1.comp t h2

/-! ### 2. `SL(2, ℤ)` Transformation and Full-Line Bessel Evaluation -/

private noncomputable def slMatrixOfModInv (h h' k m : ℕ)
    (hm : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ)) : SL(2, ℤ) :=
  ⟨!![(h' : ℤ), -(m : ℤ); (k : ℤ), -(h : ℤ)], by
    rw [Matrix.det_fin_two_of]; linarith⟩

private lemma slMatrixOfModInv_denom (h h' : ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (hm : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ)) (t : ℝ) :
    UpperHalfPlane.denom (slMatrixOfModInv h h' k m hm) (fordCurveUHP h k hk t) =
      I / ((k : ℂ) * (1 + (t : ℂ) * I)) := by
  rw [ModularGroup.denom_apply]
  have h10 : ((slMatrixOfModInv h h' k m hm : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (k : ℂ) := by
    simp [slMatrixOfModInv]
  have h11 : ((slMatrixOfModInv h h' k m hm : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) = -(h : ℂ) := by
    simp [slMatrixOfModInv]
  rw [h10, h11]
  change (k : ℂ) * fordCurve h k t + -(h : ℂ) = I / ((k : ℂ) * (1 + (t : ℂ) * I))
  dsimp only [fordCurve]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hden := one_add_mul_I_ne_zero t
  field_simp [hkC, hden]
  ring

private noncomputable def shiftedLineUHP (h' k : ℕ) (t : ℝ) : ℍ :=
  ⟨(h' : ℂ) / (k : ℂ) + I * (1 + (t : ℂ) * I), by
    have hre : ((h' : ℂ) / (k : ℂ)).im = 0 := by
      rw [show (h' : ℂ) / (k : ℂ) = (((h' : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    simp [hre]⟩

private lemma slMatrixOfModInv_smul (h h' : ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (hm : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ)) (t : ℝ) :
    slMatrixOfModInv h h' k m hm • fordCurveUHP h k hk t = shiftedLineUHP h' k t := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have h00 : (((algebraMap ℤ ℝ) ((slMatrixOfModInv h h' k m hm : Matrix (Fin 2) (Fin 2) ℤ) 0 0) :
      ℝ) : ℂ) = (h' : ℂ) := by simp [slMatrixOfModInv]
  have h01 : (((algebraMap ℤ ℝ) ((slMatrixOfModInv h h' k m hm : Matrix (Fin 2) (Fin 2) ℤ) 0 1) :
      ℝ) : ℂ) = -(m : ℂ) := by simp [slMatrixOfModInv]
  have h10 : (((algebraMap ℤ ℝ) ((slMatrixOfModInv h h' k m hm : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
      ℝ) : ℂ) = (k : ℂ) := by simp [slMatrixOfModInv]
  have h11 : (((algebraMap ℤ ℝ) ((slMatrixOfModInv h h' k m hm : Matrix (Fin 2) (Fin 2) ℤ) 1 1) :
      ℝ) : ℂ) = -(h : ℂ) := by simp [slMatrixOfModInv]
  rw [h00, h01, h10, h11]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hden := one_add_mul_I_ne_zero t
  have hden_eq : (k : ℂ) * (fordCurveUHP h k hk t : ℂ) + -(h : ℂ) =
      I / ((k : ℂ) * (1 + (t : ℂ) * I)) := by
    change (k : ℂ) * fordCurve h k t + -(h : ℂ) = I / ((k : ℂ) * (1 + (t : ℂ) * I))
    dsimp only [fordCurve]
    field_simp [hkC, hden]
    ring
  rw [hden_eq]
  change ((h' : ℂ) * fordCurve h k t + -(m : ℂ)) /
      (I / ((k : ℂ) * (1 + (t : ℂ) * I))) =
    (h' : ℂ) / (k : ℂ) + I * (1 + (t : ℂ) * I)
  dsimp only [fordCurve]
  have hmC : (h : ℂ) * (h' : ℂ) + 1 = (m : ℂ) * (k : ℂ) := by exact_mod_cast hm
  have hden' : (1 : ℂ) + I * (t : ℂ) ≠ 0 := by rwa [mul_comm I]
  rw [div_eq_iff (div_ne_zero Complex.I_ne_zero (mul_ne_zero hkC hden))]
  field_simp [hkC, hden, hden']
  linear_combination (k : ℂ) * (1 + (t : ℂ) * I) * hmC -
    (k : ℂ) * (1 + (t : ℂ) * I) * Complex.I_sq

private lemma fordIntegrand_transformed (n h h' : ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (hm : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ)) (t : ℝ) :
    fordIntegrand n h k hk t =
      ((k : ℂ) ^ 14)⁻¹ *
        ((_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹ *
          Complex.exp (-2 * Real.pi * I * (n : ℂ) * (h : ℂ) / (k : ℂ)) *
          Complex.exp (((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
          (1 + (t : ℂ) * I) ^ 14) := by
  let g := slMatrixOfModInv h h' k m hm
  have hg : Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hslash :=
    SlashInvariantForm.slash_action_eqn' CuspForm.discriminant hg (fordCurveUHP h k hk t)
  have hcoe : (CuspForm.discriminant : ℍ → ℂ) = _root_.ModularForm.discriminant :=
    CuspForm.coe_discriminant
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ g • fordCurveUHP h k hk t =
      shiftedLineUHP h' k t := slMatrixOfModInv_smul h h' hk m hm t
  have hdenom :
      ((Matrix.SpecialLinearGroup.mapGL ℝ g 1 0 : ℝ) : ℂ) * (fordCurveUHP h k hk t : ℂ) +
        (Matrix.SpecialLinearGroup.mapGL ℝ g 1 1 : ℝ) =
      I / ((k : ℂ) * (1 + (t : ℂ) * I)) := by
    simpa [ModularGroup.denom_apply] using slMatrixOfModInv_denom h h' hk m hm t
  rw [hcoe, hsmul, hdenom] at hslash
  have hpow12 : (I / ((k : ℂ) * (1 + (t : ℂ) * I))) ^ (12 : ℤ) =
      ((k : ℂ) ^ 12 * (1 + (t : ℂ) * I) ^ 12)⁻¹ := by
    rw [zpow_ofNat, div_pow, mul_pow,
      show I ^ 12 = (I ^ 2) ^ 6 by ring, Complex.I_sq]
    norm_num
  rw [hpow12] at hslash
  have hΔinv : (_root_.ModularForm.discriminant (fordCurveUHP h k hk t))⁻¹ =
      (_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹ *
        ((k : ℂ) ^ 12 * (1 + (t : ℂ) * I) ^ 12)⁻¹ := by
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have htC : (1 : ℂ) + (t : ℂ) * I ≠ 0 := one_add_mul_I_ne_zero t
    have hne : ((k : ℂ) ^ 12 * (1 + (t : ℂ) * I) ^ 12) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 12 hkC) (pow_ne_zero 12 htC)
    rw [hslash, mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  dsimp only [fordIntegrand]
  rw [hΔinv]
  have hexp : Complex.exp (-2 * Real.pi * I * (n : ℂ) * fordCurve h k t) =
      Complex.exp (-2 * Real.pi * I * (n : ℂ) * (h : ℂ) / (k : ℂ)) *
        Complex.exp (((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [fordCurve]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hden := one_add_mul_I_ne_zero t
    push_cast
    field_simp [hkC, hden]
    ring_nf; simp [Complex.I_sq]
  rw [hexp]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hden := one_add_mul_I_ne_zero t
  field_simp [hkC, hden]

private lemma shiftedLineUHP_im (h' k : ℕ) (t : ℝ) : (shiftedLineUHP h' k t).im = 1 := by
  change ((h' : ℂ) / (k : ℂ) + I * (1 + (t : ℂ) * I)).im = 1
  have hre : ((h' : ℂ) / (k : ℂ)).im = 0 := by
    rw [show (h' : ℂ) / (k : ℂ) = (((h' : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  simp [hre]

private lemma inv_one_add_mul_I (t : ℝ) :
    ((1 : ℂ) + (t : ℂ) * I)⁻¹ = ((1 : ℂ) - (t : ℂ) * I) / ((1 + t ^ 2 : ℝ) : ℂ) := by
  have ht0 : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_div_assoc', div_eq_one_iff_eq ht0]
  push_cast; ring_nf; simp [Complex.I_sq]

private lemma re_ofReal_div_one_add_mul_I (c t : ℝ) :
    ((c : ℂ) / (1 + (t : ℂ) * I)).re = c / (1 + t ^ 2) := by
  rw [div_eq_mul_inv, inv_one_add_mul_I, mul_div_assoc', Complex.div_ofReal_re, Complex.mul_re]
  simp

private lemma invDeltaRem_bound_const :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h' k : ℕ) (t : ℝ),
      ‖(_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹‖ ≤ C := by
  let r : ℝ := Real.exp (-2 * Real.pi)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsumm := (summable_norm_invDeltaCoeffTaylor_mul_pow hr0 hr1).comp_injective
    Nat.succ_injective
  refine ⟨Real.exp (2 * Real.pi) + ∑' j : ℕ, ‖invDeltaCoeffTaylor (j + 1)‖ * r ^ j,
    add_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ ↦ by positivity), fun h' k t ↦ ?_⟩
  have hsplit : (_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹ =
      Complex.exp (-2 * Real.pi * I * (shiftedLineUHP h' k t : ℂ)) +
        invDeltaRem (shiftedLineUHP h' k t) := by
    rw [invDeltaRem_def]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * I * (shiftedLineUHP h' k t : ℂ)).re = 2 * Real.pi := by
      rw [show -2 * (Real.pi : ℂ) * I * (shiftedLineUHP h' k t : ℂ) =
        ((-2 * Real.pi : ℝ) : ℂ) * (I * (shiftedLineUHP h' k t : ℂ)) by push_cast; ring,
        Complex.mul_re]
      simp [show (shiftedLineUHP h' k t).im = 1 from shiftedLineUHP_im h' k t]
    rw [hre]
  · have hqnorm : ‖Function.Periodic.qParam 1 (shiftedLineUHP h' k t)‖ = r := by
      dsimp only [Function.Periodic.qParam, r]
      rw [Complex.ofReal_one, div_one, Complex.norm_exp]
      rw [show 2 * (Real.pi : ℂ) * I * (shiftedLineUHP h' k t : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) * (I * (shiftedLineUHP h' k t : ℂ)) by push_cast; ring,
        Complex.mul_re]
      simp [show (shiftedLineUHP h' k t).im = 1 from shiftedLineUHP_im h' k t]
    have hrem := hasSum_invDeltaRem (shiftedLineUHP h' k t)
    have hr_ne : r ≠ 0 := Real.exp_ne_zero _
    have hnsumm : Summable fun j : ℕ ↦
        ‖invDeltaCoeffTaylor (j + 1) * Function.Periodic.qParam 1 (shiftedLineUHP h' k t) ^ j‖ := by
      refine (hsumm.mul_left r⁻¹).congr fun j ↦ ?_
      rw [norm_mul, norm_pow, hqnorm, Function.comp_apply, pow_succ']
      field_simp [hr_ne]
    rw [← hrem.tsum_eq]
    refine (norm_tsum_le_tsum_norm hnsumm).trans_eq ?_
    congr 1; ext j
    rw [norm_mul, norm_pow, hqnorm]

private lemma norm_fordIntegrand_le (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h h' k m : ℕ) (hk : 1 ≤ k)
      (_ : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ)) (t : ℝ),
      ‖fordIntegrand n h k hk t‖ ≤ M / ((k : ℝ) ^ 14 * (1 + t ^ 2) ^ 7) := by
  obtain ⟨C, hC0, hC⟩ := invDeltaRem_bound_const
  refine ⟨C * Real.exp (2 * Real.pi * (n : ℝ)), by positivity, fun h h' k m hk hm t ↦ ?_⟩
  rw [fordIntegrand_transformed n h h' hk m hm t]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_div, norm_mul, norm_mul, norm_pow,
    norm_one_add_mul_I]
  have h1 : ‖Complex.exp (-2 * Real.pi * I * (n : ℂ) * (h : ℂ) / (k : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (h : ℂ) / (k : ℂ)).re = 0 := by
      have : -2 * (Real.pi : ℂ) * I * (n : ℂ) * (h : ℂ) / (k : ℂ) =
          (((-2 * Real.pi * (n : ℝ) * (h : ℝ) / (k : ℝ)) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]; simp
    rw [hre, Real.exp_zero]
  have h2 : ‖Complex.exp (((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) /
      (1 + (t : ℂ) * I))‖ ≤ Real.exp (2 * Real.pi * (n : ℝ)) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rw [re_ofReal_div_one_add_mul_I, div_div]
    have hden1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (1 + t ^ 2) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [sq_nonneg t]
    exact div_le_self (by positivity) hden1
  have hsqrt14 : Real.sqrt (1 + t ^ 2) ^ 14 = (1 + t ^ 2) ^ 7 := by
    rw [show (14 : ℕ) = 2 * 7 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [h1, mul_one, hsqrt14]
  have hnum : ‖(_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹‖ *
      ‖Complex.exp (((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) /
        (1 + (t : ℂ) * I))‖ ≤ C * Real.exp (2 * Real.pi * (n : ℝ)) :=
    mul_le_mul (hC h' k t) h2 (norm_nonneg _) hC0
  have hk0 : (k : ℝ) ^ 14 ≠ 0 := by positivity
  have ht0 : (1 + t ^ 2) ^ 7 ≠ 0 := by positivity
  calc ((k : ℝ) ^ 14)⁻¹ * (‖(_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹‖ *
          ‖Complex.exp (((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) /
            (1 + (t : ℂ) * I))‖ / (1 + t ^ 2) ^ 7)
      = (‖(_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹‖ *
          ‖Complex.exp (((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) /
            (1 + (t : ℂ) * I))‖) / ((k : ℝ) ^ 14 * (1 + t ^ 2) ^ 7) := by
          field_simp [hk0, ht0]
    _ ≤ C * Real.exp (2 * Real.pi * (n : ℝ)) / ((k : ℝ) ^ 14 * (1 + t ^ 2) ^ 7) :=
        div_le_div_of_nonneg_right hnum (by positivity)

private lemma integrable_fordIntegrand (n h h' : ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (hm : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ)) :
    Integrable (fordIntegrand n h k hk) := by
  obtain ⟨M, hM0, hM⟩ := norm_fordIntegrand_le n
  refine (integrable_inv_one_add_sq.const_mul (M / (k : ℝ) ^ 14)).mono'
    (continuous_fordIntegrand n h hk).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  refine (hM h h' k m hk hm t).trans ?_
  have h1 : (1 + t ^ 2) ^ 1 ≤ (1 + t ^ 2) ^ 7 :=
    pow_le_pow_right₀ (by nlinarith) (by omega)
  rw [pow_one] at h1
  rw [show M / (k : ℝ) ^ 14 * (1 + t ^ 2)⁻¹ = M / ((k : ℝ) ^ 14 * (1 + t ^ 2)) by
    rw [← div_eq_mul_inv, div_div]]
  exact div_le_div_of_nonneg_left hM0 (by positivity)
    (mul_le_mul_of_nonneg_left h1 (by positivity))

private lemma integral_invDeltaRem_zero (n h' : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t : ℝ, invDeltaRem (shiftedLineUHP h' k t) *
        Complex.exp (((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ 14 = 0 := by
  let B : ℂ := ((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ)
  let r : ℝ := Real.exp (-2 * Real.pi)
  let F : ℕ → ℝ → ℂ := fun j t ↦
    invDeltaCoeffTaylor (j + 1) * Function.Periodic.qParam 1 (shiftedLineUHP h' k t) ^ j *
      Complex.exp (B / (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ 14
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (‖invDeltaCoeffTaylor (j + 1)‖ * r ^ j * Real.exp (2 * Real.pi * (n : ℝ))) * (1 + t ^ 2)⁻¹
  have hqnorm : ∀ t : ℝ, ‖Function.Periodic.qParam 1 (shiftedLineUHP h' k t)‖ = r := fun t ↦ by
    dsimp only [Function.Periodic.qParam, r]
    rw [Complex.ofReal_one, div_one, Complex.norm_exp]
    rw [show 2 * (Real.pi : ℂ) * I * (shiftedLineUHP h' k t : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * (I * (shiftedLineUHP h' k t : ℂ)) by push_cast; ring,
      Complex.mul_re]
    simp [show (shiftedLineUHP h' k t).im = 1 from shiftedLineUHP_im h' k t]
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j ↦ by
    have hcont : Continuous (F j) := by
      unfold F Function.Periodic.qParam shiftedLineUHP
      refine Continuous.div (Continuous.mul (Continuous.mul continuous_const ?_) ?_) (by fun_prop)
        fun t ↦ pow_ne_zero 14 (one_add_mul_I_ne_zero t)
      · exact (Complex.continuous_exp.comp (by fun_prop)).pow j
      · exact Complex.continuous_exp.comp (Continuous.div continuous_const (by fun_prop) fun t ↦
          one_add_mul_I_ne_zero t)
    exact hcont.aestronglyMeasurable
  have hbound_le : ∀ j, ∀ᵐ t ∂volume, ‖F j t‖ ≤ bound j t := fun j ↦
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only [F, bound]
      rw [norm_div, norm_mul, norm_mul, norm_pow, hqnorm t, div_eq_mul_inv, ← norm_inv]
      have hB : ‖Complex.exp (B / (1 + (t : ℂ) * I))‖ ≤ Real.exp (2 * Real.pi * (n : ℝ)) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [B]
        rw [re_ofReal_div_one_add_mul_I, div_div]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact div_le_self (by positivity) (by nlinarith [sq_nonneg t])
      have hinv14 := norm_inv_one_add_mul_I_pow_le (m := 14) (by omega) t
      rw [← inv_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hinv14 (norm_nonneg _)
        (by positivity)
  have hsumm_c : Summable fun j : ℕ ↦ ‖invDeltaCoeffTaylor (j + 1)‖ * r ^ j := by
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hr_ne : r ≠ 0 := Real.exp_ne_zero _
    have h1 := ((summable_norm_invDeltaCoeffTaylor_mul_pow hr0 hr1).comp_injective
      Nat.succ_injective).mul_left r⁻¹
    refine h1.congr fun j ↦ ?_
    rw [Function.comp_apply, pow_succ']
    field_simp [hr_ne]
  have hsum_bound : ∀ᵐ t ∂volume, Summable (fun j ↦ bound j t) :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa only [bound, mul_assoc] using
        hsumm_c.mul_right (Real.exp (2 * Real.pi * (n : ℝ)) * (1 + t ^ 2)⁻¹)
  have hint_bound : Integrable (fun t : ℝ ↦ ∑' j, bound j t) := by
    have htsum : (fun t : ℝ ↦ ∑' j, bound j t) =
        fun t : ℝ ↦ ((∑' j : ℕ, ‖invDeltaCoeffTaylor (j + 1)‖ * r ^ j) *
          Real.exp (2 * Real.pi * (n : ℝ))) * (1 + t ^ 2)⁻¹ := by
      ext t
      dsimp only [bound]
      rw [tsum_mul_right, tsum_mul_right]
    rw [htsum]
    exact integrable_inv_one_add_sq.const_mul _
  have hF_hasSum : ∀ᵐ t ∂volume, HasSum (fun j ↦ F j t)
      (invDeltaRem (shiftedLineUHP h' k t) *
        Complex.exp (B / (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ 14) :=
    Filter.Eventually.of_forall fun t ↦ by
      have hrem := (hasSum_invDeltaRem (shiftedLineUHP h' k t)).mul_right
        (Complex.exp (B / (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ 14)
      rw [mul_div_assoc'] at hrem
      refine hrem.congr_fun fun j ↦ ?_
      dsimp only [F]; ring
  have hterm_zero : ∀ j : ℕ, ∫ t : ℝ, F j t = 0 := fun j ↦ by
    have hrew : F j = fun t : ℝ ↦
        (invDeltaCoeffTaylor (j + 1) *
          Complex.exp (2 * Real.pi * I * (j : ℂ) * (h' : ℂ) / (k : ℂ))) *
        (Complex.exp (((-2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) +
          B / (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ 14) := by
      ext t
      dsimp only [F, Function.Periodic.qParam, shiftedLineUHP]
      rw [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      have hexp :
          Complex.exp ((j : ℂ) * (2 * Real.pi * I *
            ((h' : ℂ) / (k : ℂ) + I * (1 + (t : ℂ) * I)))) *
          Complex.exp (B / (1 + (t : ℂ) * I)) =
          Complex.exp (2 * Real.pi * I * (j : ℂ) * (h' : ℂ) / (k : ℂ)) *
          Complex.exp (((-2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * (1 + (t : ℂ) * I) +
            B / (1 + (t : ℂ) * I)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
      calc invDeltaCoeffTaylor (j + 1) *
              Complex.exp ((j : ℂ) * (2 * Real.pi * I *
                ((h' : ℂ) / (k : ℂ) + I * (1 + (t : ℂ) * I)))) *
              Complex.exp (B / (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ 14
          = invDeltaCoeffTaylor (j + 1) *
              (Complex.exp ((j : ℂ) * (2 * Real.pi * I *
                ((h' : ℂ) / (k : ℂ) + I * (1 + (t : ℂ) * I)))) *
                Complex.exp (B / (1 + (t : ℂ) * I))) / (1 + (t : ℂ) * I) ^ 14 := by ring
        _ = _ := by rw [hexp]; ring
    rw [hrew, integral_const_mul,
      integral_exp_add_div_one_add_mul_I_pow_of_nonpos (m := 14) (by omega)
        (A := -2 * Real.pi * (j : ℝ)) (by nlinarith [Real.pi_pos]) B, mul_zero]
  have hhs := hasSum_integral_of_dominated_convergence bound hF_meas hbound_le hsum_bound
    hint_bound hF_hasSum
  exact hhs.unique (by simpa only [hterm_zero] using hasSum_zero)

private lemma integral_fordIntegrand_eq_bessel {n : ℕ} (hn : 1 ≤ n) (h h' : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (m : ℕ) (hm : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ)) :
    ∫ t : ℝ, fordIntegrand n h k hk t =
      ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (-2 * Real.pi * I * (((h' : ℤ) + (n : ℤ) * (h : ℤ) : ℤ) : ℂ) / (k : ℂ)) /
          (k : ℂ)) *
        (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ)) : ℂ) := by
  let B : ℂ := ((2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ)
  let phase : ℂ := Complex.exp (-2 * Real.pi * I * (n : ℂ) * (h : ℂ) / (k : ℂ))
  have hsplit : fordIntegrand n h k hk = fun t : ℝ ↦
      ((k : ℂ) ^ 14)⁻¹ * phase *
        (Complex.exp (-2 * Real.pi * I * (h' : ℂ) / (k : ℂ)) *
          (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (1 + (t : ℂ) * I) + B / (1 + (t : ℂ) * I)) /
            (1 + (t : ℂ) * I) ^ 14) +
        invDeltaRem (shiftedLineUHP h' k t) * Complex.exp (B / (1 + (t : ℂ) * I)) /
          (1 + (t : ℂ) * I) ^ 14) := by
    ext t
    rw [fordIntegrand_transformed n h h' hk m hm t]
    have hΔ : (_root_.ModularForm.discriminant (shiftedLineUHP h' k t))⁻¹ =
        Complex.exp (-2 * Real.pi * I * (shiftedLineUHP h' k t : ℂ)) +
          invDeltaRem (shiftedLineUHP h' k t) := by
      rw [invDeltaRem_def]; ring
    rw [hΔ]
    have hexp : Complex.exp (-2 * Real.pi * I * (shiftedLineUHP h' k t : ℂ)) *
        Complex.exp (B / (1 + (t : ℂ) * I)) =
        Complex.exp (-2 * Real.pi * I * (h' : ℂ) / (k : ℂ)) *
          Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (1 + (t : ℂ) * I) + B / (1 + (t : ℂ) * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp only [shiftedLineUHP]
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    calc ((k : ℂ) ^ 14)⁻¹ *
          ((Complex.exp (-2 * Real.pi * I * (shiftedLineUHP h' k t : ℂ)) +
              invDeltaRem (shiftedLineUHP h' k t)) * phase *
            Complex.exp (B / (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ 14)
        = ((k : ℂ) ^ 14)⁻¹ * phase *
          (Complex.exp (-2 * Real.pi * I * (shiftedLineUHP h' k t : ℂ)) *
              Complex.exp (B / (1 + (t : ℂ) * I)) / (1 + (t : ℂ) * I) ^ 14 +
            invDeltaRem (shiftedLineUHP h' k t) * Complex.exp (B / (1 + (t : ℂ) * I)) /
              (1 + (t : ℂ) * I) ^ 14) := by ring
      _ = _ := by rw [hexp, mul_div_assoc']
  have hint_main : Integrable fun t : ℝ ↦
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (1 + (t : ℂ) * I) + B / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ 14 := by
    refine (integrable_inv_one_add_sq.const_mul
      (Real.exp (2 * Real.pi + 2 * Real.pi * (n : ℝ)))).mono' ?_
      (Filter.Eventually.of_forall fun t ↦ ?_)
    · refine (Continuous.div (Complex.continuous_exp.comp (Continuous.add (by fun_prop)
        (Continuous.div continuous_const (by fun_prop) fun t ↦ one_add_mul_I_ne_zero t)))
        (by fun_prop) fun t ↦ pow_ne_zero 14 (one_add_mul_I_ne_zero t)).aestronglyMeasurable
    · rw [norm_div, Complex.norm_exp, div_eq_mul_inv, ← norm_inv]
      have hre : (((2 * Real.pi : ℝ) : ℂ) * (1 + (t : ℂ) * I) + B / (1 + (t : ℂ) * I)).re ≤
          2 * Real.pi + 2 * Real.pi * (n : ℝ) := by
        rw [Complex.add_re]
        have h1 : (((2 * Real.pi : ℝ) : ℂ) * (1 + (t : ℂ) * I)).re = 2 * Real.pi := by simp
        have h2 : (B / (1 + (t : ℂ) * I)).re ≤ 2 * Real.pi * (n : ℝ) := by
          dsimp only [B]
          rw [re_ofReal_div_one_add_mul_I, div_div]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          exact div_le_self (by positivity) (by nlinarith [sq_nonneg t])
        linarith
      have hinv14 := norm_inv_one_add_mul_I_pow_le (m := 14) (by omega) t
      rw [← inv_pow]
      exact mul_le_mul (Real.exp_le_exp.mpr hre) hinv14 (norm_nonneg _) (Real.exp_nonneg _)
  have hint_rem : Integrable fun t : ℝ ↦
      invDeltaRem (shiftedLineUHP h' k t) * Complex.exp (B / (1 + (t : ℂ) * I)) /
        (1 + (t : ℂ) * I) ^ 14 := by
    have hfull := integrable_fordIntegrand n h h' hk m hm
    rw [hsplit] at hfull
    have hc : (((k : ℂ) ^ 14)⁻¹ * phase) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (pow_ne_zero 14 (by exact_mod_cast (by omega : k ≠ 0))))
        (Complex.exp_ne_zero _)
    have hsum : Integrable fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * I * (h' : ℂ) / (k : ℂ)) *
          (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (1 + (t : ℂ) * I) + B / (1 + (t : ℂ) * I)) /
            (1 + (t : ℂ) * I) ^ 14) +
        invDeltaRem (shiftedLineUHP h' k t) * Complex.exp (B / (1 + (t : ℂ) * I)) /
          (1 + (t : ℂ) * I) ^ 14 :=
      (hfull.const_mul (((k : ℂ) ^ 14)⁻¹ * phase)⁻¹).congr
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
    exact (hsum.sub (hint_main.const_mul
      (Complex.exp (-2 * Real.pi * I * (h' : ℂ) / (k : ℂ))))).congr
      (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring)
  rw [hsplit, integral_const_mul, integral_add (hint_main.const_mul _) hint_rem,
    integral_invDeltaRem_zero n h' hk, add_zero, integral_const_mul]
  have hA : (0 : ℝ) < 2 * Real.pi := by positivity
  have hB : (0 : ℝ) < 2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2 := by positivity
  rw [integral_exp_add_inv_div_one_add_mul_I_pow (m := 14) (by omega) hA hB]
  have hAB : 2 * Real.pi / (2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 / (n : ℝ) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hkR : (k : ℝ) ≠ 0 := by positivity
    field_simp [hpi, hkR]
  have harg : 2 * Real.sqrt (2 * Real.pi * (2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2)) =
      4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ) := by
    rw [show 2 * Real.pi * (2 * Real.pi * (n : ℝ) / (k : ℝ) ^ 2) =
        (2 * Real.pi / (k : ℝ)) ^ 2 * (n : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have hrpow : ((k : ℝ) ^ 2 / (n : ℝ)) ^ ((13 : ℝ) / 2) =
      (k : ℝ) ^ 13 / (n : ℝ) ^ ((13 : ℝ) / 2) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have h13 : (((14 - 1 : ℕ) : ℝ)) = (13 : ℝ) := by norm_num
  rw [hAB, harg, h13, hrpow]
  have hphase : phase * Complex.exp (-2 * Real.pi * I * (h' : ℂ) / (k : ℂ)) =
      Complex.exp (-2 * Real.pi * I * (((h' : ℤ) + (n : ℤ) * (h : ℤ) : ℤ) : ℂ) / (k : ℂ)) := by
    dsimp only [phase]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  calc ((k : ℂ) ^ 14)⁻¹ * phase *
        (Complex.exp (-2 * Real.pi * I * (h' : ℂ) / (k : ℂ)) *
          ((2 * Real.pi * ((k : ℝ) ^ 13 / (n : ℝ) ^ ((13 : ℝ) / 2)) *
            Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ)) : ℝ) : ℂ))
      = ((k : ℂ) ^ 14)⁻¹ * (phase * Complex.exp (-2 * Real.pi * I * (h' : ℂ) / (k : ℂ))) *
          ((2 * Real.pi * ((k : ℝ) ^ 13 / (n : ℝ) ^ ((13 : ℝ) / 2)) : ℝ) : ℂ) *
          (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ)) : ℂ) := by
        push_cast; ring
    _ = ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-2 * Real.pi * I * (((h' : ℤ) + (n : ℤ) * (h : ℤ) : ℤ) : ℂ) / (k : ℂ)) /
            (k : ℂ)) *
          (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ)) : ℂ) := by
        rw [hphase]; push_cast; field_simp [hkC]

private lemma sum_units_integral_fordIntegrand {n : ℕ} (hn : 1 ≤ n) {k : ℕ} [NeZero k]
    (hk : 1 ≤ k) :
    (∑ u : (ZMod k)ˣ, ∫ t : ℝ, fordIntegrand n ((u : ZMod k).val) k hk t) =
      ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
        (Int.kloostermanSum (-1) (n : ℤ) k / (k : ℂ)) *
        (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ)) : ℂ) := by
  have hterm : ∀ u : (ZMod k)ˣ,
      ∫ t : ℝ, fordIntegrand n ((u : ZMod k).val) k hk t =
        ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
          (ZMod.stdExpChar k ((-1 : ZMod k) * ((-(u⁻¹ : (ZMod k)ˣ) : (ZMod k)ˣ) : ZMod k) +
            (n : ZMod k) * (((-(u⁻¹ : (ZMod k)ˣ) : (ZMod k)ˣ)⁻¹ : (ZMod k)ˣ) : ZMod k)) /
              (k : ℂ)) *
          (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ)) : ℂ) := fun u ↦ by
    let v : (ZMod k)ˣ := -(u⁻¹)
    let h : ℕ := (u : ZMod k).val
    let h' : ℕ := (v : ZMod k).val
    have hmod : ((h * h' + 1 : ℕ) : ZMod k) = 0 := by
      push_cast [h, h', v]
      simp [Units.mul_inv]
    have hdvd : k ∣ h * h' + 1 := (ZMod.natCast_eq_zero_iff (h * h' + 1) k).mp hmod
    let m : ℕ := (h * h' + 1) / k
    have hm : (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ) := by
      have := Nat.div_mul_cancel hdvd
      exact_mod_cast this.symm
    rw [integral_fordIntegrand_eq_bessel hn h h' hk m hm]
    congr 2; congr 1
    have hchar :
        ZMod.stdExpChar k ((-1 : ZMod k) * (v : ZMod k) +
          (n : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) =
        Complex.exp (-2 * Real.pi * I * (((h' : ℤ) + (n : ℤ) * (h : ℤ) : ℤ) : ℂ) / (k : ℂ)) := by
      have hv_inv : ((v⁻¹ : (ZMod k)ˣ) : ZMod k) = -(u : ZMod k) := by
        dsimp only [v]; simp
      have hcast : (-1 : ZMod k) * (v : ZMod k) + (n : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k) =
          ((-((h' : ℤ) + (n : ℤ) * (h : ℤ)) : ℤ) : ZMod k) := by
        rw [hv_inv]
        dsimp only [h, h']
        push_cast
        simp
        ring
      rw [hcast, ZMod.stdExpChar_intCast, CircleMethod.stdExp_def]
      congr 1; push_cast; ring
    rw [hchar]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
  congr 2; congr 1
  rw [Int.kloostermanSum_eq_sum]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast]
  let e : (ZMod k)ˣ ≃ (ZMod k)ˣ :=
    { toFun := fun u ↦ -(u⁻¹)
      invFun := fun v ↦ -(v⁻¹)
      left_inv := fun u ↦ by simp
      right_inv := fun v ↦ by simp }
  exact Fintype.sum_equiv e
    (fun u ↦ ZMod.stdExpChar k ((-1 : ZMod k) * (e u : ZMod k) +
      (n : ZMod k) * (((e u)⁻¹ : (ZMod k)ˣ) : ZMod k)))
    (fun v ↦ ZMod.stdExpChar k ((-1 : ZMod k) * (v : ZMod k) +
      (n : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)))
    fun _ ↦ rfl

/-! ### 3. Exact Ford-Circle Telescoping on `CircleMethod.kloostermanCirclePairsNat N` -/

private def fordLeftNum (k a : ℕ) : ℕ := Nat.modInvNat a k

private def fordRightNum (k a : ℕ) : ℕ :=
  if k = 1 then 0 else k - Nat.modInvNat a k

private lemma fordLeftNum_lt {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : fordLeftNum k a < k := by
  have : NeZero k := ⟨by omega⟩
  exact Nat.modInvNat_lt a

private lemma fordLeftNum_mul_modEq {k : ℕ} (_hk : 1 ≤ k) {a : ℕ} (hcop : Nat.Coprime a k) :
    ((a : ℤ) * (fordLeftNum k a : ℤ)) ≡ 1 [ZMOD (k : ℤ)] := by
  simpa [fordLeftNum] using Int.natCast_modEq_iff.mpr (Nat.mul_modInvNat_modEq_one hcop)

private lemma fordRightNum_lt_of_coprime {k : ℕ} (hk : 1 ≤ k) {a : ℕ} (hcop : Nat.Coprime a k) :
    fordRightNum k a < k := by
  dsimp only [fordRightNum]
  split_ifs with h1
  · omega
  · have hpos : 0 < Nat.modInvNat a k := by
      by_contra h0
      have hz : Nat.modInvNat a k = 0 := by omega
      have hm := fordLeftNum_mul_modEq hk hcop
      rw [fordLeftNum, hz, Nat.cast_zero, mul_zero] at hm
      have hdvd : (k : ℤ) ∣ 1 := Int.modEq_zero_iff_dvd.mp hm.symm
      have := Int.le_of_dvd zero_lt_one hdvd
      omega
    omega

private lemma fordRightNum_mul_modEq {k : ℕ} (hk : 1 ≤ k) {a : ℕ} (hcop : Nat.Coprime a k) :
    ((a : ℤ) * (fordRightNum k a : ℤ)) ≡ -1 [ZMOD (k : ℤ)] := by
  have hL := fordLeftNum_mul_modEq hk hcop
  dsimp only [fordRightNum]
  split_ifs with h1
  · subst h1; simp [Int.ModEq]
  · have : NeZero k := ⟨by omega⟩
    have hle : Nat.modInvNat a k ≤ k := (Nat.modInvNat_lt a).le
    rw [Nat.cast_sub hle]
    have hmul : (a : ℤ) * ((k : ℤ) - (Nat.modInvNat a k : ℤ)) =
        (a : ℤ) * (k : ℤ) - (a : ℤ) * (fordLeftNum k a : ℤ) := by
      dsimp only [fordLeftNum]; ring
    rw [hmul]
    have h0 : (a : ℤ) * (k : ℤ) ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (k : ℤ) (a : ℤ))
    simpa using h0.sub hL

private lemma fordLeftNum_zmod {k : ℕ} (hk : 1 ≤ k) {a : ℕ} :
    ((fordLeftNum k a : ℕ) : ZMod k) = (a : ZMod k)⁻¹ := by
  have : NeZero k := ⟨by omega⟩
  exact Nat.natCast_modInvNat a k

private lemma fordRightNum_zmod {k : ℕ} (hk : 1 ≤ k) {a : ℕ} :
    ((fordRightNum k a : ℕ) : ZMod k) = -(a : ZMod k)⁻¹ := by
  have : NeZero k := ⟨by omega⟩
  dsimp only [fordRightNum]
  split_ifs with h1
  · subst h1; exact Subsingleton.elim _ _
  · have hle : Nat.modInvNat a k ≤ k := (Nat.modInvNat_lt a).le
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Nat.natCast_modInvNat a k]

private lemma zmod_inv_eq_unit_inv {k : ℕ} (hk : 1 ≤ k) {a : ℕ} (hcop : Nat.Coprime a k) :
    ((((ZMod.isUnit_iff_coprime a k).mpr hcop).unit⁻¹ : (ZMod k)ˣ) : ZMod k) =
      (a : ZMod k)⁻¹ := by
  have : NeZero k := ⟨by omega⟩
  let u := ((ZMod.isUnit_iff_coprime a k).mpr hcop).unit
  have ha : (a : ZMod k) * (a : ZMod k)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one a hcop
  have hu : (u : ZMod k) = (a : ZMod k) := IsUnit.unit_spec _
  calc ((u⁻¹ : (ZMod k)ˣ) : ZMod k)
      = ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * ((a : ZMod k) * (a : ZMod k)⁻¹) := by rw [ha, mul_one]
    _ = (((u⁻¹ : (ZMod k)ˣ) : ZMod k) * (u : ZMod k)) * (a : ZMod k)⁻¹ := by rw [hu, mul_assoc]
    _ = (a : ZMod k)⁻¹ := by rw [Units.inv_mul, one_mul]

private lemma fordLeftNum_coprime {k : ℕ} (hk : 1 ≤ k) {a : ℕ} (hcop : Nat.Coprime a k) :
    Nat.Coprime (fordLeftNum k a) k := by
  rw [← ZMod.isUnit_iff_coprime, fordLeftNum_zmod hk, ← zmod_inv_eq_unit_inv hk hcop]
  exact Units.isUnit _

private lemma fordRightNum_coprime {k : ℕ} (hk : 1 ≤ k) {a : ℕ} (hcop : Nat.Coprime a k) :
    Nat.Coprime (fordRightNum k a) k := by
  rw [← ZMod.isUnit_iff_coprime, fordRightNum_zmod hk, ← zmod_inv_eq_unit_inv hk hcop]
  exact (Units.isUnit _).neg

private lemma exists_modInv_mul_add_one {h k : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime h k) :
    ∃ h' m : ℕ, (h : ℤ) * (h' : ℤ) + 1 = (m : ℤ) * (k : ℤ) := by
  have : NeZero k := ⟨by omega⟩
  let u := ((ZMod.isUnit_iff_coprime h k).mpr hcop).unit
  let h' : ℕ := ((-(u⁻¹ : (ZMod k)ˣ) : (ZMod k)ˣ) : ZMod k).val
  have hmod : ((h * h' + 1 : ℕ) : ZMod k) = 0 := by
    push_cast [h']
    rw [ZMod.natCast_zmod_val, mul_neg,
      show (h : ZMod k) = (u : ZMod k) from (IsUnit.unit_spec _).symm, Units.mul_inv]
    simp
  have hdvd : k ∣ h * h' + 1 := (ZMod.natCast_eq_zero_iff (h * h' + 1) k).mp hmod
  refine ⟨h', (h * h' + 1) / k, ?_⟩
  exact_mod_cast (Nat.div_mul_cancel hdvd).symm

private lemma sum_Ioc_coprime_eq_units {k N : ℕ} [NeZero k] (hk : 1 ≤ k) {α : Type*}
    [AddCommMonoid α] (f : ℕ → α) (g : ℕ → ℕ) (hg_lt : ∀ a, Nat.Coprime a k → g a < k)
    (hg_bij : ∃ e : (ZMod k)ˣ ≃ (ZMod k)ˣ,
      ∀ a (hcop : Nat.Coprime a k),
        ((g a : ℕ) : ZMod k) = (e ((ZMod.isUnit_iff_coprime a k).mpr hcop).unit : ZMod k)) :
    ∑ a ∈ (Finset.Ioc N (k + N)).filter (fun a ↦ Nat.Coprime a k), f (g a) =
      ∑ u : (ZMod k)ˣ, f ((u : ZMod k).val) := by
  obtain ⟨e, he⟩ := hg_bij
  refine Finset.sum_nbij (fun a ↦ if h : Nat.Coprime a k then
      e ((ZMod.isUnit_iff_coprime a k).mpr h).unit else 1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at ha₁ ha₂
    dsimp only at hEq
    split_ifs at hEq with h₁ h₂
    · have hunit := e.injective hEq
      have hz : (a₁ : ZMod k) = (a₂ : ZMod k) := by
        have := congrArg Units.val hunit
        simpa [IsUnit.unit_spec] using this
      rw [ZMod.natCast_eq_natCast_iff] at hz
      rcases le_total a₁ a₂ with hle | hle
      · have hdvd : k ∣ a₂ - a₁ := (Nat.modEq_iff_dvd' hle).mp hz
        have hlt : a₂ - a₁ < k := by omega
        have hz0 : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hdvd : k ∣ a₁ - a₂ := (Nat.modEq_iff_dvd' hle).mp hz.symm
        have hlt : a₁ - a₂ < k := by omega
        have hz0 : a₁ - a₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    · exact absurd ha₂.2 h₂
    · exact absurd ha₁.2 h₁
    · exact absurd ha₁.2 h₁
  · intro u _
    let v : (ZMod k)ˣ := e.symm u
    let r : ℕ := (v : ZMod k).val
    have hr_lt : r < k := ZMod.val_lt _
    let q : ℕ := (N + k - r) / k
    let a : ℕ := r + q * k
    have ha_lo : N < a := by
      have h1 : N + k - r < q * k + k := by
        dsimp only [q]; exact Nat.lt_div_mul_add (by omega)
      omega
    have ha_hi : a ≤ k + N := by
      have h2 : q * k ≤ N + k - r := Nat.div_mul_le_self (N + k - r) k
      omega
    have haz : (a : ZMod k) = (v : ZMod k) := by
      dsimp only [a, r]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
    have hcop : Nat.Coprime a k := by
      rw [← ZMod.isUnit_iff_coprime, haz]
      exact v.isUnit
    refine ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha_lo, ha_hi⟩, hcop⟩),
      ?_⟩
    have hunit : ((ZMod.isUnit_iff_coprime a k).mpr hcop).unit = v := by
      ext; simpa [IsUnit.unit_spec] using haz
    simp [hcop, hunit, v]
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have hval := congrArg ZMod.val (he a ha.2)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hg_lt a ha.2)] at hval
    rw [hval, dite_eq_left ha.2]

private lemma sum_Ioc_coprime_fordLeft {k N : ℕ} [NeZero k] (hk : 1 ≤ k) {α : Type*}
    [AddCommMonoid α] (f : ℕ → α) :
    ∑ a ∈ (Finset.Ioc N (k + N)).filter (fun a ↦ Nat.Coprime a k), f (fordLeftNum k a) =
      ∑ u : (ZMod k)ˣ, f ((u : ZMod k).val) :=
  sum_Ioc_coprime_eq_units hk f (fordLeftNum k) (fun a _ ↦ fordLeftNum_lt hk a)
    ⟨Equiv.inv (ZMod k)ˣ, fun a hcop ↦ by
      rw [fordLeftNum_zmod hk, Equiv.inv_apply, zmod_inv_eq_unit_inv hk hcop]⟩

private lemma sum_Ioc_coprime_fordRight {k N : ℕ} [NeZero k] (hk : 1 ≤ k) {α : Type*}
    [AddCommMonoid α] (f : ℕ → α) :
    ∑ a ∈ (Finset.Ioc N (k + N)).filter (fun a ↦ Nat.Coprime a k), f (fordRightNum k a) =
      ∑ u : (ZMod k)ˣ, f ((u : ZMod k).val) :=
  sum_Ioc_coprime_eq_units hk f (fordRightNum k) (fun _ hcop ↦ fordRightNum_lt_of_coprime hk hcop)
    ⟨(Equiv.inv (ZMod k)ˣ).trans (Equiv.neg (ZMod k)ˣ), fun a hcop ↦ by
      simp [fordRightNum_zmod hk, zmod_inv_eq_unit_inv hk hcop]⟩

private lemma sum_kloostermanCirclePairsNat_split {N : ℕ} {α : Type*} [AddCommMonoid α]
    (F : ℕ → ℕ → α) :
    ∑ p ∈ CircleMethod.kloostermanCirclePairsNat N, F p.1 p.2 =
      ∑ k ∈ Finset.Icc 1 N, ∑ a ∈ (Finset.Ioc N (k + N)).filter (fun a ↦ Nat.Coprime a k),
        F k a := by
  trans ∑ x ∈ (Finset.Icc 1 N).sigma (fun k ↦ (Finset.Ioc N (k + N)).filter (fun a ↦
      Nat.Coprime a k)), F x.1 x.2
  · refine Finset.sum_nbij (fun p ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [CircleMethod.mem_kloostermanCirclePairsNat] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩, hp.2.2.2.2⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simpa using h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_Ioc] at hx
      exact ⟨(x.1, x.2),
        Finset.mem_coe.mpr (CircleMethod.mem_kloostermanCirclePairsNat.mpr
          ⟨hx.1.1, hx.1.2, hx.2.1.1, hx.2.1.2, hx.2.2⟩), rfl⟩
  · exact Finset.sum_sigma _ _ _

private noncomputable def fordIntegrandVal (n h k : ℕ) (t : ℝ) : ℂ :=
  if hk : 1 ≤ k then fordIntegrand n h k hk t else 0

private lemma fordIntegrandVal_of_pos (n h : ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    fordIntegrandVal n h k t = fordIntegrand n h k hk t := by
  simp [fordIntegrandVal, hk]

private lemma ford_pair_involution_mem {N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ CircleMethod.kloostermanCirclePairsNat N) :
    (p.2 - p.1, p.2) ∈ CircleMethod.kloostermanCirclePairsNat N := by
  rw [CircleMethod.mem_kloostermanCirclePairsNat] at hp ⊢
  obtain ⟨h1, h2, h3, h4, hcop⟩ := hp
  refine ⟨by omega, by omega, h3, by omega, ?_⟩
  have hadd : p.2 - p.1 + p.1 = p.2 := by omega
  have hcop1 : Nat.Coprime (p.2 - p.1) p.1 := by
    have := hcop
    rw [← hadd, Nat.coprime_add_self_left] at this
    exact this
  have hcop2 : Nat.Coprime (p.1 + (p.2 - p.1)) (p.2 - p.1) :=
    Nat.coprime_add_self_left.mpr hcop1.symm
  rwa [show p.1 + (p.2 - p.1) = p.2 by omega] at hcop2

private lemma ford_endpoint_matching {N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ CircleMethod.kloostermanCirclePairsNat N) :
    let k := p.1
    let r := p.2 - p.1
    let h₁ := fordRightNum k p.2
    let h₂ := fordLeftNum r p.2
    if p = (N, N + 1) then
      fordCurve h₁ k ((r : ℝ) / (k : ℝ)) = fordCurve h₂ r (-((k : ℝ) / (r : ℝ))) + 1
    else
      fordCurve h₁ k ((r : ℝ) / (k : ℝ)) = fordCurve h₂ r (-((k : ℝ) / (r : ℝ))) := by
  intro k r h₁ h₂
  have hpm := (CircleMethod.mem_kloostermanCirclePairsNat).mp hp
  obtain ⟨hk1, hkN, hNa, ha_le, hcop_ak⟩ := hpm
  have hr1 : 1 ≤ r := by omega
  have hadd : r + k = p.2 := by omega
  have hcop_kr : Nat.Coprime k r := by
    have h1 : Nat.Coprime (r + k) k := by simpa [hadd] using hcop_ak
    exact (Nat.coprime_add_self_left.mp h1).symm
  have hcop_ar : Nat.Coprime p.2 r := by
    have h1 : Nat.Coprime (k + r) r := Nat.coprime_add_self_left.mpr hcop_kr
    rwa [show k + r = p.2 by omega] at h1
  have hh1_lt : h₁ < k := fordRightNum_lt_of_coprime hk1 hcop_ak
  have hh2_lt : h₂ < r := fordLeftNum_lt hr1 p.2
  have hmod1 : ((h₁ : ℤ) * (r : ℤ)) ≡ -1 [ZMOD (k : ℤ)] := by
    have hm := fordRightNum_mul_modEq hk1 hcop_ak
    have hshift : (p.2 : ℤ) ≡ (r : ℤ) [ZMOD (k : ℤ)] := by
      rw [← hadd, Nat.cast_add]
      exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    simpa [mul_comm] using (hshift.symm.mul_right (h₁ : ℤ)).trans hm
  have hmod2 : ((h₂ : ℤ) * (k : ℤ)) ≡ 1 [ZMOD (r : ℤ)] := by
    have hm := fordLeftNum_mul_modEq hr1 hcop_ar
    have hshift : (p.2 : ℤ) ≡ (k : ℤ) [ZMOD (r : ℤ)] := by
      rw [← hadd, Nat.cast_add]
      exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    simpa [mul_comm] using (hshift.symm.mul_right (h₂ : ℤ)).trans hm
  let D : ℤ := (h₂ : ℤ) * (k : ℤ) - (h₁ : ℤ) * (r : ℤ)
  have hDk : D ≡ 1 [ZMOD (k : ℤ)] := by
    have h0 : (h₂ : ℤ) * (k : ℤ) ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (k : ℤ) (h₂ : ℤ))
    simpa [D] using h0.sub hmod1
  have hDr : D ≡ 1 [ZMOD (r : ℤ)] := by
    have h0 : (h₁ : ℤ) * (r : ℤ) ≡ 0 [ZMOD (r : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (r : ℤ) (h₁ : ℤ))
    simpa [D] using hmod2.sub h0
  have hDkr : D ≡ 1 [ZMOD ((k : ℤ) * (r : ℤ))] := by
    have hcopZ : IsCoprime (k : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_kr
    have hd1 : (k : ℤ) ∣ D - 1 := Int.modEq_iff_dvd.mp hDk.symm
    have hd2 : (r : ℤ) ∣ D - 1 := Int.modEq_iff_dvd.mp hDr.symm
    exact (Int.modEq_iff_dvd.mpr (hcopZ.mul_dvd hd1 hd2)).symm
  split_ifs with heq
  · have hr_eq : r = 1 := by
      have hk_eq : p.1 = N := congrArg Prod.fst heq
      have ha_eq : p.2 = N + 1 := congrArg Prod.snd heq
      omega
    have hh2_zero : h₂ = 0 := by omega
    have hunim : ((h₂ + 1 : ℕ) : ℤ) * (k : ℤ) - (h₁ : ℤ) * (r : ℤ) = 1 := by
      rw [hh2_zero, hr_eq]
      have hdvd : (k : ℤ) ∣ (1 - (-(h₁ : ℤ))) := by
        simpa [D, hh2_zero, hr_eq] using Int.modEq_iff_dvd.mp hDk
      have hdvd' : (k : ℤ) ∣ ((k : ℤ) - (h₁ : ℤ) - 1) := by
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨1 - q, by linarith⟩
      have hbd1 : (0 : ℤ) ≤ (k : ℤ) - (h₁ : ℤ) - 1 := by omega
      have hbd2 : (k : ℤ) - (h₁ : ℤ) - 1 < (k : ℤ) := by omega
      obtain ⟨q, hq⟩ := hdvd'
      have hq0 : q = 0 := by nlinarith
      push_cast; nlinarith
    have hcurve := fordCurve_eq_of_unimodular hk1 hr1 hunim
    rw [hcurve, ← hr_eq, fordCurve_add_one h₂ hr1]
  · have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr_eq : r = 1 := by omega
      have hk_eq : p.1 = N := by omega
      have ha_eq : p.2 = N + 1 := by omega
      exact heq (Prod.ext hk_eq ha_eq)
    have hunim : D = 1 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hDkr.symm
      have hlo : -((k : ℤ) * (r : ℤ)) < D - 1 := by
        have h1 : (h₁ : ℤ) ≤ (k : ℤ) - 1 := by omega
        have h2 : (0 : ℤ) ≤ (h₂ : ℤ) * (k : ℤ) := by positivity
        nlinarith
      have hhi : D - 1 < (k : ℤ) * (r : ℤ) := by
        have h1 : (h₂ : ℤ) ≤ (r : ℤ) - 1 := by omega
        have h2 : (0 : ℤ) ≤ (h₁ : ℤ) * (r : ℤ) := by positivity
        nlinarith
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      linarith
    exact fordCurve_eq_of_unimodular hk1 hr1 hunim

private lemma ford_telescoping (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ CircleMethod.kloostermanCirclePairsNat N,
      ((∫ t in (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)))..0,
          fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
       (∫ t in (0 : ℝ)..(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
          fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t))) =
      invDeltaCoeffTaylor (n + 1) := by
  let P := CircleMethod.kloostermanCirclePairsNat N
  let G := rademacherAntideriv n
  have hftc : ∀ p ∈ P,
      ((∫ t in (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)))..0,
          fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
       (∫ t in (0 : ℝ)..(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
          fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t)) =
      (G (fordCurve (fordLeftNum p.1 p.2) p.1 0) -
          G (fordCurve (fordRightNum p.1 p.2) p.1 0)) +
      (G (fordCurve (fordRightNum p.1 p.2) p.1 (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))) -
          G (fordCurve (fordLeftNum p.1 p.2) p.1 (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))))) := by
    intro p hp
    have hk : 1 ≤ p.1 := ((CircleMethod.mem_kloostermanCirclePairsNat).mp hp).1
    have hL : ∫ t in (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)))..0,
          fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t =
        G (fordCurve (fordLeftNum p.1 p.2) p.1 0) -
          G (fordCurve (fordLeftNum p.1 p.2) p.1 (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)))) := by
      simp_rw [fordIntegrandVal_of_pos _ _ hk]
      exact integral_fordIntegrand_eq_sub n _ hk _ _
    have hR : ∫ t in (0 : ℝ)..(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
          fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t =
        G (fordCurve (fordRightNum p.1 p.2) p.1 (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))) -
          G (fordCurve (fordRightNum p.1 p.2) p.1 0) := by
      simp_rw [fordIntegrandVal_of_pos _ _ hk]
      exact integral_fordIntegrand_eq_sub n _ hk _ _
    rw [hL, hR]; ring
  rw [Finset.sum_congr rfl hftc, Finset.sum_add_distrib]
  have hmid : ∑ p ∈ P,
      (G (fordCurve (fordLeftNum p.1 p.2) p.1 0) -
        G (fordCurve (fordRightNum p.1 p.2) p.1 0)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    rw [sum_kloostermanCirclePairsNat_split (fun k a ↦ G (fordCurve (fordLeftNum k a) k 0)),
      sum_kloostermanCirclePairsNat_split (fun k a ↦ G (fordCurve (fordRightNum k a) k 0))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have : NeZero k := ⟨by omega⟩
    rw [sum_Ioc_coprime_fordLeft hk1 (fun h ↦ G (fordCurve h k 0)),
      sum_Ioc_coprime_fordRight hk1 (fun h ↦ G (fordCurve h k 0))]
  rw [hmid, zero_add, Finset.sum_sub_distrib]
  have hreidx :
      ∑ p ∈ P, G (fordCurve (fordLeftNum p.1 p.2) p.1 (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)))) =
      ∑ p ∈ P, G (fordCurve (fordLeftNum (p.2 - p.1) p.2) (p.2 - p.1)
        (-((p.1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)))) := by
    refine Finset.sum_nbij (fun p ↦ (p.2 - p.1, p.2)) (fun p hp ↦ ford_pair_involution_mem hp)
      ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      dsimp only at h
      have hm1 := (CircleMethod.mem_kloostermanCirclePairsNat).mp (Finset.mem_coe.mp hp₁)
      have hm2 := (CircleMethod.mem_kloostermanCirclePairsNat).mp (Finset.mem_coe.mp hp₂)
      have ⟨hf, hs⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) hs
    · intro p hp
      have hm := (CircleMethod.mem_kloostermanCirclePairsNat).mp (Finset.mem_coe.mp hp)
      refine ⟨(p.2 - p.1, p.2), Finset.mem_coe.mpr (ford_pair_involution_mem hp), ?_⟩
      dsimp only
      exact Prod.ext (by omega) rfl
    · intro p hp
      have hm := (CircleMethod.mem_kloostermanCirclePairsNat).mp hp
      have hsub : p.2 - (p.2 - p.1) = p.1 := by omega
      simp [hsub]
  rw [hreidx, ← Finset.sum_sub_distrib]
  have hmemN : (N, N + 1) ∈ P := by
    rw [CircleMethod.mem_kloostermanCirclePairsNat]
    refine ⟨hN, le_rfl, by omega, by omega, ?_⟩
    simp
  rw [Finset.sum_eq_single (N, N + 1)]
  · have hmatch := ford_endpoint_matching hmemN
    simp only [ite_true] at hmatch
    rw [hmatch]
    exact rademacherAntideriv_add_one n _
  · intro p hp hne
    have hmatch := ford_endpoint_matching hp
    simp only [hne, ↓reduceIte] at hmatch
    rw [hmatch, sub_self]
  · intro hnot; exact False.elim (hnot hmemN)

/-! ### 4. Tail Estimates and Convergence of Rademacher's Series -/

private lemma card_kloostermanCirclePairsNat_le (N : ℕ) :
    (CircleMethod.kloostermanCirclePairsNat N).card ≤ N ^ 2 := by
  have hsum : (CircleMethod.kloostermanCirclePairsNat N).card =
      ∑ _p ∈ CircleMethod.kloostermanCirclePairsNat N, (1 : ℕ) := by simp
  rw [hsum, sum_kloostermanCirclePairsNat_split (fun _ _ ↦ (1 : ℕ))]
  calc ∑ k ∈ Finset.Icc 1 N,
        ∑ _a ∈ (Finset.Ioc N (k + N)).filter (fun a ↦ Nat.Coprime a k), (1 : ℕ)
      ≤ ∑ k ∈ Finset.Icc 1 N, k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        calc ((Finset.Ioc N (k + N)).filter (fun a ↦ Nat.Coprime a k)).card
            ≤ (Finset.Ioc N (k + N)).card := Finset.card_filter_le _ _
          _ = k := by rw [Nat.card_Ioc]; omega
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, N := Finset.sum_le_sum fun k hk ↦ (Finset.mem_Icc.mp hk).2
    _ = N ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, sq]

private lemma tail_integral_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ p ∈ CircleMethod.kloostermanCirclePairsNat N,
        ‖∫ t in Set.Iic (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))),
            fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t‖ +
        ‖∫ t in Set.Ioi (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
            fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t‖ ≤ B / (N : ℝ) ^ 12 := by
  obtain ⟨M, hM0, hM⟩ := norm_fordIntegrand_le n
  let I0 : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hI0 : 0 ≤ I0 := integral_nonneg fun t ↦ by positivity
  refine ⟨128 * M * I0, by positivity, fun N hN p hp ↦ ?_⟩
  have hpm := (CircleMethod.mem_kloostermanCirclePairsNat).mp hp
  obtain ⟨hk1, _hkN, hNa, _ha_le, hcop_ak⟩ := hpm
  let k := p.1
  let r := p.2 - p.1
  have hrk_sum : (N : ℝ) ≤ (k : ℝ) + (r : ℝ) := by
    have : N ≤ k + r := by omega
    exact_mod_cast this
  have hsq_lb : (N : ℝ) ^ 2 / 2 ≤ (k : ℝ) ^ 2 + (r : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) - (r : ℝ))]
  have hkey : ∀ (h : ℕ) (hcop : Nat.Coprime h k) (t : ℝ),
      ((r : ℝ) / (k : ℝ)) ≤ |t| →
      ‖fordIntegrandVal n h k t‖ ≤ (64 * M / (N : ℝ) ^ 12) * (1 + t ^ 2)⁻¹ := by
    intro h hcop t ht
    obtain ⟨h', m, hm⟩ := exists_modInv_mul_add_one hk1 hcop
    rw [fordIntegrandVal_of_pos _ _ hk1]
    refine (hM h h' k m hk1 hm t).trans ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkt : (r : ℝ) ≤ (k : ℝ) * |t| := by
      simpa [mul_comm] using (div_le_iff₀ hk_pos).mp ht
    have hkt2 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * t ^ 2 := by
      have h1 : (r : ℝ) ^ 2 ≤ ((k : ℝ) * |t|) ^ 2 := by nlinarith
      rwa [mul_pow, sq_abs] at h1
    have hbase : (N : ℝ) ^ 2 / 2 ≤ (k : ℝ) ^ 2 * (1 + t ^ 2) := by linarith
    have hpow6 : ((N : ℝ) ^ 2 / 2) ^ 6 ≤ ((k : ℝ) ^ 2 * (1 + t ^ 2)) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hbase 6
    have hk1R : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hfactor : (1 + t ^ 2) ≤ (k : ℝ) ^ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
    have hden_lb : ((N : ℝ) ^ 12 / 64) * (1 + t ^ 2) ≤ (k : ℝ) ^ 14 * (1 + t ^ 2) ^ 7 := by
      have h1 : ((N : ℝ) ^ 2 / 2) ^ 6 = (N : ℝ) ^ 12 / 64 := by ring
      have h2 : ((k : ℝ) ^ 2 * (1 + t ^ 2)) ^ 6 * ((k : ℝ) ^ 2 * (1 + t ^ 2)) =
          (k : ℝ) ^ 14 * (1 + t ^ 2) ^ 7 := by ring
      rw [← h1, ← h2]
      exact mul_le_mul hpow6 hfactor (by positivity) (by positivity)
    have hrewrite : (64 * M / (N : ℝ) ^ 12) * (1 + t ^ 2)⁻¹ =
        M / (((N : ℝ) ^ 12 / 64) * (1 + t ^ 2)) := by
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have ht0 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hN0, ht0]
    rw [hrewrite]
    exact div_le_div_of_nonneg_left hM0 (by positivity) hden_lb
  have hbound_set : ∀ (s : Set ℝ) (_hs_meas : MeasurableSet s) (h : ℕ) (hcop : Nat.Coprime h k),
      (∀ t ∈ s, ((r : ℝ) / (k : ℝ)) ≤ |t|) →
      ‖∫ t in s, fordIntegrandVal n h k t‖ ≤ 64 * M * I0 / (N : ℝ) ^ 12 := by
    intro s hs_meas h hcop hs
    have hg_int : Integrable (fun t : ℝ ↦ (64 * M / (N : ℝ) ^ 12) * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    calc ‖∫ t in s, fordIntegrandVal n h k t‖
        ≤ ∫ t in s, (64 * M / (N : ℝ) ^ 12) * (1 + t ^ 2)⁻¹ := by
          refine norm_integral_le_of_norm_le hg_int.integrableOn ?_
          filter_upwards [ae_restrict_mem hs_meas] with t ht
          exact hkey h hcop t (hs t ht)
      _ ≤ ∫ t : ℝ, (64 * M / (N : ℝ) ^ 12) * (1 + t ^ 2)⁻¹ :=
          setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun t ↦ by positivity)
      _ = 64 * M * I0 / (N : ℝ) ^ 12 := by
          rw [integral_const_mul]; dsimp only [I0]; ring
  have h1 := hbound_set (Set.Iic (-((r : ℝ) / (k : ℝ)))) measurableSet_Iic (fordLeftNum k p.2)
    (fordLeftNum_coprime hk1 hcop_ak) fun t ht ↦ by
      rw [Set.mem_Iic] at ht
      have hpos : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
      rw [abs_of_nonpos (by linarith)]
      linarith
  have h2 := hbound_set (Set.Ioi ((r : ℝ) / (k : ℝ))) measurableSet_Ioi (fordRightNum k p.2)
    (fordRightNum_coprime hk1 hcop_ak) fun t ht ↦ by
      rw [Set.mem_Ioi] at ht
      have hpos : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
      rw [abs_of_nonneg (by linarith)]
      exact ht.le
  dsimp only [k, r] at h1 h2
  calc ‖∫ t in Set.Iic (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))),
          fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t‖ +
        ‖∫ t in Set.Ioi (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
          fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t‖
      ≤ 64 * M * I0 / (N : ℝ) ^ 12 + 64 * M * I0 / (N : ℝ) ^ 12 := add_le_add h1 h2
    _ = 128 * M * I0 / (N : ℝ) ^ 12 := by ring

/-- Partial sums of Rademacher's Kloosterman–Bessel series for `1 / Δ(q)` converge to
`invDeltaCoeffTaylor (n + 1)` for every `n ≥ 1`. -/
public theorem tendsto_sum_rademacherInverseDeltaTerm {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ c ∈ Finset.range N,
        ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
          (Int.kloostermanSum (-1) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
          (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ))
      Filter.atTop (nhds (invDeltaCoeffTaylor (n + 1))) := by
  obtain ⟨B, hB0, hB⟩ := tail_integral_bound n
  have hdiff : ∀ N : ℕ, 1 ≤ N →
      ‖(∑ c ∈ Finset.range N,
          ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
            (Int.kloostermanSum (-1) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
            (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)) -
        invDeltaCoeffTaylor (n + 1)‖ ≤ B / (N : ℝ) ^ 10 := by
    intro N hN
    have hsum_eq :
        (∑ c ∈ Finset.range N,
          ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
            (Int.kloostermanSum (-1) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
            (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)) =
        ∑ p ∈ CircleMethod.kloostermanCirclePairsNat N,
          ((∫ t in Set.Iic (0 : ℝ), fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
           (∫ t in Set.Ioi (0 : ℝ), fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t)) := by
      have hidx : (∑ c ∈ Finset.range N,
          ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
            (Int.kloostermanSum (-1) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
            (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)) =
          ∑ k ∈ Finset.Icc 1 N,
            ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
              (Int.kloostermanSum (-1) (n : ℤ) k / (k : ℂ)) *
              (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / (k : ℝ)) : ℂ) := by
        refine Finset.sum_nbij (fun c ↦ c + 1) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ by
            dsimp only at h; omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega)), by
            dsimp only; have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega⟩)
          (fun _ _ ↦ rfl)
        rw [Finset.mem_range] at hc
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hidx, sum_kloostermanCirclePairsNat_split (fun k a ↦
        (∫ t in Set.Iic (0 : ℝ), fordIntegrandVal n (fordLeftNum k a) k t) +
        (∫ t in Set.Ioi (0 : ℝ), fordIntegrandVal n (fordRightNum k a) k t))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have : NeZero k := ⟨by omega⟩
      rw [Finset.sum_add_distrib,
        sum_Ioc_coprime_fordLeft hk1 (fun h ↦ ∫ t in Set.Iic (0 : ℝ), fordIntegrandVal n h k t),
        sum_Ioc_coprime_fordRight hk1 (fun h ↦ ∫ t in Set.Ioi (0 : ℝ), fordIntegrandVal n h k t),
        ← Finset.sum_add_distrib, ← sum_units_integral_fordIntegrand hn hk1]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [fordIntegrandVal_of_pos _ _ hk1]
      have hcop_u : Nat.Coprime ((u : ZMod k).val) k := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact u.isUnit
      obtain ⟨h', m, hm⟩ := exists_modInv_mul_add_one hk1 hcop_u
      have hint := integrable_fordIntegrand n ((u : ZMod k).val) h' hk1 m hm
      exact (intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn).symm
    rw [hsum_eq, ← ford_telescoping n hN, ← Finset.sum_sub_distrib]
    have hterm_sub : ∀ p ∈ CircleMethod.kloostermanCirclePairsNat N,
        ((∫ t in Set.Iic (0 : ℝ), fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
         (∫ t in Set.Ioi (0 : ℝ), fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t)) -
        ((∫ t in (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)))..0,
            fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
         (∫ t in (0 : ℝ)..(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
            fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t)) =
        (∫ t in Set.Iic (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))),
            fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
        (∫ t in Set.Ioi (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
            fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t) := by
      intro p hp
      have hpm := (CircleMethod.mem_kloostermanCirclePairsNat).mp hp
      have hk1 : 1 ≤ p.1 := hpm.1
      have hcopL := fordLeftNum_coprime hk1 hpm.2.2.2.2
      have hcopR := fordRightNum_coprime hk1 hpm.2.2.2.2
      obtain ⟨hL', mL, hmL⟩ := exists_modInv_mul_add_one hk1 hcopL
      obtain ⟨hR', mR, hmR⟩ := exists_modInv_mul_add_one hk1 hcopR
      have hintL : Integrable (fordIntegrandVal n (fordLeftNum p.1 p.2) p.1) := by
        simpa only [funext (fordIntegrandVal_of_pos n _ hk1)] using
          integrable_fordIntegrand n (fordLeftNum p.1 p.2) hL' hk1 mL hmL
      have hintR : Integrable (fordIntegrandVal n (fordRightNum p.1 p.2) p.1) := by
        simpa only [funext (fordIntegrandVal_of_pos n _ hk1)] using
          integrable_fordIntegrand n (fordRightNum p.1 p.2) hR' hk1 mR hmR
      have h1 := intervalIntegral.integral_Iic_sub_Iic hintL.integrableOn hintL.integrableOn
        (a := -(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))) (b := 0)
      have h2 := intervalIntegral.integral_Ioi_sub_Ioi hintR.integrableOn
        (a := 0) (b := (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))) (by positivity)
      rw [← h1, ← h2]; ring
    rw [Finset.sum_congr rfl hterm_sub]
    calc ‖∑ p ∈ CircleMethod.kloostermanCirclePairsNat N,
            ((∫ t in Set.Iic (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))),
                fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
             (∫ t in Set.Ioi (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
                fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t))‖
        ≤ ∑ p ∈ CircleMethod.kloostermanCirclePairsNat N,
            ‖(∫ t in Set.Iic (-(((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ))),
                fordIntegrandVal n (fordLeftNum p.1 p.2) p.1 t) +
             (∫ t in Set.Ioi (((p.2 - p.1 : ℕ) : ℝ) / (p.1 : ℝ)),
                fordIntegrandVal n (fordRightNum p.1 p.2) p.1 t)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ CircleMethod.kloostermanCirclePairsNat N, (B / (N : ℝ) ^ 12) :=
          Finset.sum_le_sum fun p hp ↦ (norm_add_le _ _).trans (hB N hN p hp)
      _ = ((CircleMethod.kloostermanCirclePairsNat N).card : ℝ) * (B / (N : ℝ) ^ 12) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) ^ 2) * (B / (N : ℝ) ^ 12) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_kloostermanCirclePairsNat_le N
      _ = B / (N : ℝ) ^ 10 := by
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          field_simp [hN0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Filter.Tendsto (fun N : ℕ ↦ B / (N : ℝ) ^ 10) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 10) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow).const_mul B
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 := hdiff N (le_trans (le_max_right _ _) hN)
  have h2 := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  exact h1.trans_lt h2

end TauCeti.RademacherProof
