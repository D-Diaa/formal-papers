module

public import PaperLib.Analysis.Complex.DeBranges.Parseval
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Concrete Witnesses for Hermite--Biehler Functions and De Branges Spaces

This module constructs explicit positive and negative witnesses for the de Branges theory:

1. **Polynomial witness `z ↦ z + I`**:
   satisfies `IsHermiteBiehler`, has constant reproducing kernel `1 / π`, contains `1` in
   `\mathcal{H}^2(· + I)`, and excludes `deBrangesA (· + I) = id`.
2. **Exponential witness `z ↦ Complex.exp (-I * z)`**:
   satisfies `IsHermiteBiehler` and `HasEntireExponentialType · 1`, admits `id : ℝ → ℝ` as a phase
   function, and excludes `deBrangesA` from `\mathcal{H}^2` via phase-derivative bounds.
3. **Sharpness counterexample `z ↦ 1 - I * z`**:
   satisfies `IsHermiteBiehler` without real zeros, has `deBrangesA E = 1 ∈ \mathcal{H}^2(E)`
   with `Z(A) = ∅`, and explicitly exhibits failure of the Parseval series over `Z(A)` when the
   non-membership hypothesis `deBrangesA E ∉ \mathcal{H}^2(E)` is dropped.

## Main declarations

* `PaperLib.Complex.isHermiteBiehler_add_I`, `PaperLib.Complex.deBrangesKernel_add_I`,
  `PaperLib.Complex.isInDeBrangesSpace_const_one_add_I`,
  `PaperLib.Complex.not_isInDeBrangesSpace_deBrangesA_add_I`
* `PaperLib.Complex.isHermiteBiehler_cexp_neg_I_mul`,
  `PaperLib.Complex.hasEntireExponentialType_cexp_neg_I_mul`,
  `PaperLib.Complex.isDeBrangesPhase_cexp_neg_I_mul_id`,
  `PaperLib.Complex.not_isInDeBrangesSpace_deBrangesA_cexp_neg_I_mul`
* `PaperLib.Complex.isHermiteBiehler_one_sub_I_mul`
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

open Complex

namespace PaperLib.Complex

section ConcreteWitnesses

/-- The linear polynomial `z ↦ z + I` is a Hermite--Biehler function without real zeros. -/
theorem isHermiteBiehler_add_I : IsHermiteBiehler (fun z : ℂ ↦ z + I) := by
  rw [isHermiteBiehler_def]
  refine ⟨differentiable_id.add (differentiable_const I), fun z hz ↦ ?_⟩
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, add_zero]
  nlinarith

/-- Explicit reproducing kernel formula for `E z = z + I`: `deBrangesKernel (· + I) w z = 1 / π`.
-/
theorem deBrangesKernel_add_I (w z : ℂ) :
    deBrangesKernel (fun u : ℂ ↦ u + I) w z = 1 / (Real.pi : ℂ) := by
  have hc1 : Continuous (deBrangesKernel (fun u : ℂ ↦ u + I) w) :=
    (differentiable_deBrangesKernel (differentiable_id.add (differentiable_const I)) w).continuous
  refine funext_iff.mp (hc1.ext_on (dense_compl_singleton (starRingEnd ℂ w)) continuous_const
    fun u hu ↦ ?_) z
  have hcm : ∀ s : ℂ, conjMirror (fun t : ℂ ↦ t + I) s = s - I := fun s ↦ by
    simp [conjMirror_apply, sub_eq_add_neg]
  rw [deBrangesKernel_of_ne _ hu, hcm, hcm]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub : u - starRingEnd ℂ w ≠ 0 := sub_ne_zero.mpr hu
  field_simp [hpi, I_ne_zero, hsub]; ring

/-- The constant function `1` belongs to `IsInDeBrangesSpace (· + I) 2`. -/
theorem isInDeBrangesSpace_const_one_add_I :
    IsInDeBrangesSpace (fun z : ℂ ↦ z + I) 2 (fun _ ↦ 1) := by
  have hK : deBrangesKernel (fun u : ℂ ↦ u + I) 0 = fun _ ↦ 1 / (Real.pi : ℂ) :=
    funext (deBrangesKernel_add_I 0)
  have hmem := (deBrangesKernel_mem_deBrangesSpace isHermiteBiehler_add_I
    (fun x h0 ↦ by have := congrArg Complex.im h0; simp at this) (p := 2) (by norm_num) 0).smul
    (Real.pi : ℂ)
  rw [hK] at hmem
  convert hmem using 1; ext z
  rw [mul_one_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-- For `E z = z + I`, `deBrangesA E = id` does not belong to `IsInDeBrangesSpace (· + I) 2`. -/
theorem not_isInDeBrangesSpace_deBrangesA_add_I :
    ¬ IsInDeBrangesSpace (fun z : ℂ ↦ z + I) 2 (deBrangesA (fun z : ℂ ↦ z + I)) := by
  intro hA
  have h_eq : ∀ x : ℝ, ‖deBrangesA (fun z : ℂ ↦ z + I) (x : ℂ) / ((x : ℂ) + I)‖ ^ 2 =
      x ^ 2 / (x ^ 2 + 1) := fun x ↦ by
    have hA_x : deBrangesA (fun z : ℂ ↦ z + I) (x : ℂ) = (x : ℂ) := by
      simp only [deBrangesA_apply, conjMirror_apply, map_add, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hA_x, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hint := hA.integrable_sq_div isHermiteBiehler_add_I
    (fun x h0 ↦ by have := congrArg Complex.im h0; simp at this)
  simp_rw [h_eq] at hint
  have h_ge : ∀ x : ℝ, 1 ≤ x → (1 / 2 : ℝ) ≤ x ^ 2 / (x ^ 2 + 1) := fun x hx ↦ by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h_int_1 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ici 1) := by
    refine hint.integrableOn.mono' (aestronglyMeasurable_const)
      (ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (by norm_num)]; exact h_ge x hx
  have h_not : ¬ IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ici (1 : ℝ)) := by
    rw [integrableOn_const_iff]; simp
  exact h_not h_int_1

/-- The exponential function `z ↦ Complex.exp (-I * z)` is Hermite--Biehler without real zeros. -/
theorem isHermiteBiehler_cexp_neg_I_mul :
    IsHermiteBiehler (fun z : ℂ ↦ Complex.exp (-I * z)) := by
  rw [isHermiteBiehler_def]
  refine ⟨(differentiable_id.const_mul (-I)).cexp, fun z hz ↦ ?_⟩
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_lt_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, neg_zero, zero_mul, zero_sub]
  linarith

/-- `z ↦ Complex.exp (-I * z)` has exponential type `1`. -/
theorem hasEntireExponentialType_cexp_neg_I_mul :
    HasEntireExponentialType (fun z : ℂ ↦ Complex.exp (-I * z)) 1 := by
  rw [hasEntireExponentialType_def]
  refine ⟨(differentiable_id.const_mul (-I)).cexp, fun ε hε ↦ ⟨1, zero_lt_one, fun z ↦ ?_⟩⟩
  rw [one_mul, Complex.norm_exp, Real.exp_le_exp]
  have him : (-I * z).re = z.im := by simp
  rw [him]
  exact (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans
    (le_mul_of_one_le_left (norm_nonneg z) (by linarith)))

/-- `id : ℝ → ℝ` is a de Branges phase function for `z ↦ Complex.exp (-I * z)`. -/
theorem isDeBrangesPhase_cexp_neg_I_mul_id :
    IsDeBrangesPhase (fun z : ℂ ↦ Complex.exp (-I * z)) id := by
  rw [isDeBrangesPhase_def]
  refine ⟨contDiff_id, fun x ↦ ?_⟩
  rw [← Complex.exp_add, id_eq, show -I * (x : ℂ) + I * (x : ℂ) = 0 by ring, Complex.exp_zero,
    Complex.one_im]

/-- For `E z = Complex.exp (-I * z)`, `deBrangesA E ∉ IsInDeBrangesSpace E 2`. -/
theorem not_isInDeBrangesSpace_deBrangesA_cexp_neg_I_mul :
    ¬ IsInDeBrangesSpace (fun z : ℂ ↦ Complex.exp (-I * z)) 2
      (deBrangesA (fun z : ℂ ↦ Complex.exp (-I * z))) :=
  not_mem_deBrangesSpace_deBrangesA_of_phase_deriv_bounds isHermiteBiehler_cexp_neg_I_mul
    (fun _ ↦ Complex.exp_ne_zero _) isDeBrangesPhase_cexp_neg_I_mul_id (c := 1) (C := 1)
    one_pos fun x ↦ by simp

/-- Sharpness counterexample: `E z = 1 - I * z` is Hermite--Biehler without real zeros, yet
`deBrangesA E = 1 ∈ \mathcal{H}^2(E)` and `Z(A) = ∅`, so Parseval's identity over `Z(A)` fails. -/
theorem isHermiteBiehler_one_sub_I_mul :
    IsHermiteBiehler (fun z : ℂ ↦ 1 - I * z) ∧
      IsInDeBrangesSpace (fun z : ℂ ↦ 1 - I * z) 2 (deBrangesA (fun z : ℂ ↦ 1 - I * z)) ∧
      (deBrangesKernel (fun z : ℂ ↦ 1 - I * z) 0 0).re ≠
        ∑' t : {t : ℝ // deBrangesA (fun z : ℂ ↦ 1 - I * z) (t : ℂ) = 0},
          ‖deBrangesKernel (fun z : ℂ ↦ 1 - I * z) 0 (t.1 : ℂ)‖ ^ 2 /
            (deBrangesKernel (fun z : ℂ ↦ 1 - I * z) (t.1 : ℂ) (t.1 : ℂ)).re := by
  have hE : IsHermiteBiehler (fun z : ℂ ↦ 1 - I * z) := by
    rw [isHermiteBiehler_def]
    refine ⟨(differentiable_const 1).sub (differentiable_id.const_mul I), fun z hz ↦ ?_⟩
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      zero_mul, one_mul, zero_sub]
    nlinarith
  have hA_eq : deBrangesA (fun z : ℂ ↦ 1 - I * z) = fun _ ↦ 1 := by
    ext z; simp only [deBrangesA_apply, conjMirror_apply, map_sub, map_one, map_mul,
      Complex.conj_I, starRingEnd_self_apply]
    ring
  have hE0 : ∀ x : ℝ, (1 - I * (x : ℂ)) ≠ 0 := fun x h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have h_uhp : IsInUpperHalfPlaneHardy 2 (fun z : ℂ ↦ 1 / (1 - I * z)) := by
    rw [isInUpperHalfPlaneHardy_def]
    refine ⟨fun z hz ↦ analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul
        analyticAt_id)) (hE.ne_zero_of_mem_openUpperHalfPlane hz),
      ⟨Real.sqrt Real.pi, Real.sqrt_nonneg _, fun y hy ↦ ?_⟩⟩
    have h_eq : (fun x : ℝ ↦ ‖(1 : ℂ) / (1 - I * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) =
        fun x : ℝ ↦ (1 / (1 + y) ^ 2) * (1 + (x / (1 + y)) ^ 2)⁻¹ := by
      ext x
      have hnorm : ‖(1 : ℂ) - I * ((x : ℂ) + I * (y : ℂ))‖ ^ 2 = (1 + y) ^ 2 + x ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [norm_div, norm_one, one_div, inv_pow, hnorm]
      field_simp [show (1 + y) ^ 2 ≠ 0 by positivity]
    have hint : Integrable (fun x : ℝ ↦ ‖(1 : ℂ) / (1 - I * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2)
        volume := by
      rw [h_eq]; exact (integrable_inv_one_add_sq.comp_div (by positivity)).const_mul _
    have haes : AEStronglyMeasurable
        (fun x : ℝ ↦ (1 : ℂ) / (1 - I * ((x : ℂ) + I * (y : ℂ)))) volume :=
      (continuous_const.div (continuous_const.sub (continuous_const.mul
        (continuous_ofReal.add continuous_const))) fun x ↦ hE.ne_zero_of_mem_openUpperHalfPlane
          (mem_openUpperHalfPlane_iff.mpr (by simp [hy]))).aestronglyMeasurable
    have hm := (memLp_two_iff_integrable_sq_norm haes).mpr hint
    refine ⟨hm, (eLpNorm_two_le_iff_integral_sq_le (Real.sqrt_nonneg _) hm).mpr ?_⟩
    rw [h_eq, integral_const_mul, Measure.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
      (1 + y), smul_eq_mul, integral_univ_inv_one_add_sq, abs_of_pos (by positivity),
      Real.sq_sqrt Real.pi_pos.le]
    have h1y : 0 < 1 + y := by linarith
    calc 1 / (1 + y) ^ 2 * ((1 + y) * Real.pi) = Real.pi / (1 + y) := by field_simp [h1y.ne']
      _ ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  have hA_mem : IsInDeBrangesSpace (fun z : ℂ ↦ 1 - I * z) 2
      (deBrangesA (fun z : ℂ ↦ 1 - I * z)) := by
    rw [hA_eq, isInDeBrangesSpace_iff]
    refine ⟨differentiable_const 1, h_uhp, ?_⟩
    have hcm : (fun z : ℂ ↦ Complex.conjMirror (fun _ : ℂ ↦ (1 : ℂ)) z / (1 - I * z)) =
        fun z : ℂ ↦ 1 / (1 - I * z) := by ext z; simp [conjMirror_apply]
    rwa [hcm]
  have h_empty : IsEmpty {t : ℝ // deBrangesA (fun z : ℂ ↦ 1 - I * z) (t : ℂ) = 0} := by
    refine ⟨fun ⟨t, ht⟩ ↦ ?_⟩; rw [hA_eq] at ht; exact one_ne_zero ht
  have hpos := deBrangesKernel_self_pos hE hE0 0
  have htsum0 : ∑' t : {t : ℝ // deBrangesA (fun z : ℂ ↦ 1 - I * z) (t : ℂ) = 0},
      ‖deBrangesKernel (fun z : ℂ ↦ 1 - I * z) 0 (t.1 : ℂ)‖ ^ 2 /
        (deBrangesKernel (fun z : ℂ ↦ 1 - I * z) (t.1 : ℂ) (t.1 : ℂ)).re = 0 :=
    tsum_empty
  exact ⟨hE, hA_mem, by rw [htsum0]; exact hpos.ne'⟩

end ConcreteWitnesses

end PaperLib.Complex
