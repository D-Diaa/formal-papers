module

public import PaperLib.Analysis.PDE.SubgraphCalculus.Divergence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Planar Gaussian Moments, Exponential-Decay Subgraph Bounds, and Divergence Witnesses

This module provides reusable planar Gaussian integrability and moment identities on
`EuclideanSpace ℝ (Fin 2)`, quadratic-exponential decay criteria on `subgraphSet h η`, and
explicit non-degenerate planar Gaussian integration-by-parts and curved Gaussian-bell subgraph
divergence witnesses.

## Main declarations

* Planar Gaussian moments and decay bounds (`SubgraphCalculus`):
  `SubgraphCalculus.integrable_exp_neg_mul_norm_sq`,
  `SubgraphCalculus.integrable_coord_sq_exp_neg_mul_norm_sq`,
  `SubgraphCalculus.integrable_norm_sq_exp_neg_mul_norm_sq`,
  `SubgraphCalculus.integral_exp_neg_mul_norm_sq`,
  `SubgraphCalculus.integral_coord_sq_exp_neg_mul_norm_sq`,
  `SubgraphCalculus.integral_norm_sq_exp_neg_mul_norm_sq`,
  `SubgraphCalculus.gaussian_planar_moment_values`,
  `SubgraphCalculus.contDiff_exp_neg_norm_sq`,
  `SubgraphCalculus.partialDeriv_exp_neg_norm_sq_planar`,
  `SubgraphCalculus.partialDeriv_exp_neg_norm_sq_3d`,
  `SubgraphCalculus.integrable_poly_exp_planar`,
  `SubgraphCalculus.integrableOn_subgraphSet_of_planar_nonneg_bound`.
* Curved-surface and Gaussian-IBP witnesses (`SubgraphCalculus`):
  `SubgraphCalculus.gaussianPlanarIBPWitness`,
  `SubgraphCalculus.curvedGaussianBellEta`, `SubgraphCalculus.curvedGaussianBellEta_def`,
  `SubgraphCalculus.curvedGaussianBellEta_apply`,
  `SubgraphCalculus.curvedGaussianBellDivergenceWitness`.
-/

@[expose] public section

noncomputable section

namespace SubgraphCalculus

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Planar Gaussian Moments and Exponential-Decay Subgraph Criteria -/

section GaussianMoments

private lemma integrable_one_d_sq_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) volume := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)

private lemma integral_one_d_mul_sq_gaussian {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq ha
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) volume :=
    integrable_one_d_sq_gaussian ha
  have hprod : Integrable (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq ha
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2))
      (Real.exp (-a * x ^ 2) - 2 * a * (x ^ 2 * Real.exp (-a * x ^ 2))) x := fun x ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
        ((-a * (2 * x)) * Real.exp (-a * x ^ 2)) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-a * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-a)
      simpa [mul_comm] using hpow.exp
    convert (hasDerivAt_id' x).mul hexp using 1
    ring
  have hzero : (∫ x : ℝ, (Real.exp (-a * x ^ 2) - 2 * a * (x ^ 2 * Real.exp (-a * x ^ 2)))) =
      0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (h1.sub (h2.const_mul (2 * a))) hprod
  rw [integral_sub h1 (h2.const_mul (2 * a)), integral_const_mul, integral_gaussian a] at hzero
  have h2a : 0 < 2 * a := by positivity
  have hm : (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) * (2 * a) = Real.sqrt (Real.pi / a) := by
    linarith
  have hdiv : (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) = Real.sqrt (Real.pi / a) / (2 * a) :=
    eq_div_of_mul_eq h2a.ne' hm
  rw [hdiv]
  ring

private lemma exp_neg_mul_norm_sq_eq (a x y : ℝ) :
    Real.exp (-a * ‖planarVec x y‖ ^ 2) =
      Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2) := by
  rw [norm_planarVec_sq, mul_add, ← Real.exp_add]

/-- Integrability of the planar Gaussian `xy ↦ exp (-a * ‖xy‖ ^ 2)` for `a > 0`. -/
theorem integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-a * ‖xy‖ ^ 2)) volume := by
  rw [integrable_planar_iff_prod, Measure.volume_eq_prod]
  have hfn : (fun p : ℝ × ℝ ↦ Real.exp (-a * ‖planarVec p.1 p.2‖ ^ 2)) =
      fun p : ℝ × ℝ ↦ Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2) :=
    funext fun p ↦ exp_neg_mul_norm_sq_eq a p.1 p.2
  rw [hfn]
  exact (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)

/-- Integrability of the second coordinate moment `xy ↦ xy i ^ 2 * exp (-a * ‖xy‖ ^ 2)` on `ℝ²`. -/
theorem integrable_coord_sq_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦ xy i ^ 2 * Real.exp (-a * ‖xy‖ ^ 2))
      volume := by
  rw [integrable_planar_iff_prod, Measure.volume_eq_prod]
  fin_cases i
  · change Integrable (fun p : ℝ × ℝ ↦
        (planarVec p.1 p.2 0) ^ 2 * Real.exp (-a * ‖planarVec p.1 p.2‖ ^ 2)) (volume.prod volume)
    have hfn : (fun p : ℝ × ℝ ↦
        (planarVec p.1 p.2 0) ^ 2 * Real.exp (-a * ‖planarVec p.1 p.2‖ ^ 2)) =
        fun p : ℝ × ℝ ↦ (p.1 ^ 2 * Real.exp (-a * p.1 ^ 2)) * Real.exp (-a * p.2 ^ 2) := by
      funext p; rw [planarVec_apply_zero, exp_neg_mul_norm_sq_eq]; ring
    rw [hfn]
    exact (integrable_one_d_sq_gaussian ha).mul_prod (integrable_exp_neg_mul_sq ha)
  · change Integrable (fun p : ℝ × ℝ ↦
        (planarVec p.1 p.2 1) ^ 2 * Real.exp (-a * ‖planarVec p.1 p.2‖ ^ 2)) (volume.prod volume)
    have hfn : (fun p : ℝ × ℝ ↦
        (planarVec p.1 p.2 1) ^ 2 * Real.exp (-a * ‖planarVec p.1 p.2‖ ^ 2)) =
        fun p : ℝ × ℝ ↦ Real.exp (-a * p.1 ^ 2) * (p.2 ^ 2 * Real.exp (-a * p.2 ^ 2)) := by
      funext p; rw [planarVec_apply_one, exp_neg_mul_norm_sq_eq]; ring
    rw [hfn]
    exact (integrable_exp_neg_mul_sq ha).mul_prod (integrable_one_d_sq_gaussian ha)

/-- Integrability of `xy ↦ ‖xy‖ ^ 2 * exp (-a * ‖xy‖ ^ 2)` on `ℝ²` for `a > 0`. -/
theorem integrable_norm_sq_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦ ‖xy‖ ^ 2 * Real.exp (-a * ‖xy‖ ^ 2))
      volume := by
  have hfn : (fun xy : EuclideanSpace ℝ (Fin 2) ↦ ‖xy‖ ^ 2 * Real.exp (-a * ‖xy‖ ^ 2)) =
      fun xy ↦ xy 0 ^ 2 * Real.exp (-a * ‖xy‖ ^ 2) +
        xy 1 ^ 2 * Real.exp (-a * ‖xy‖ ^ 2) := by
    funext xy
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_mul]
  rw [hfn]
  exact (integrable_coord_sq_exp_neg_mul_norm_sq ha 0).add
    (integrable_coord_sq_exp_neg_mul_norm_sq ha 1)

/-- Closed-form planar Gaussian integral `∫ xy, exp (-a * ‖xy‖ ^ 2) = π / a` for `a > 0`. -/
theorem integral_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    (∫ xy : EuclideanSpace ℝ (Fin 2), Real.exp (-a * ‖xy‖ ^ 2)) = Real.pi / a := by
  rw [integral_planar_eq_iterated_fst_outer (integrable_exp_neg_mul_norm_sq ha)]
  simp_rw [exp_neg_mul_norm_sq_eq, integral_const_mul, integral_mul_const, integral_gaussian a]
  rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le ha.le), Real.sqrt_mul_self
    (div_nonneg Real.pi_pos.le ha.le)]

/-- Closed-form planar Gaussian coordinate moment
`∫ xy, xy i ^ 2 * exp (-a * ‖xy‖ ^ 2) = π / (2a²)`. -/
theorem integral_coord_sq_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    (∫ xy : EuclideanSpace ℝ (Fin 2), xy i ^ 2 * Real.exp (-a * ‖xy‖ ^ 2)) =
      Real.pi / (2 * a ^ 2) := by
  have hsq : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / a) = Real.pi / a :=
    Real.mul_self_sqrt (div_nonneg Real.pi_pos.le ha.le)
  fin_cases i
  · change (∫ xy : EuclideanSpace ℝ (Fin 2), xy 0 ^ 2 * Real.exp (-a * ‖xy‖ ^ 2)) = _
    rw [integral_planar_eq_iterated_fst_outer (integrable_coord_sq_exp_neg_mul_norm_sq ha 0)]
    have hfn : (fun x : ℝ ↦ ∫ y : ℝ,
        planarVec x y 0 ^ 2 * Real.exp (-a * ‖planarVec x y‖ ^ 2)) =
        fun x : ℝ ↦ (x ^ 2 * Real.exp (-a * x ^ 2)) * ∫ y : ℝ, Real.exp (-a * y ^ 2) := by
      funext x
      have hcomm : (fun y : ℝ ↦ planarVec x y 0 ^ 2 * Real.exp (-a * ‖planarVec x y‖ ^ 2)) =
          fun y : ℝ ↦ (x ^ 2 * Real.exp (-a * x ^ 2)) * Real.exp (-a * y ^ 2) := by
        funext y; rw [planarVec_apply_zero, exp_neg_mul_norm_sq_eq]; ring
      rw [hcomm, integral_const_mul]
    rw [hfn, integral_mul_const, integral_one_d_mul_sq_gaussian ha, integral_gaussian a,
      mul_assoc, hsq]
    field_simp [ha.ne']
  · change (∫ xy : EuclideanSpace ℝ (Fin 2), xy 1 ^ 2 * Real.exp (-a * ‖xy‖ ^ 2)) = _
    rw [integral_planar_eq_iterated_snd_outer (integrable_coord_sq_exp_neg_mul_norm_sq ha 1)]
    have hfn : (fun y : ℝ ↦ ∫ x : ℝ,
        planarVec x y 1 ^ 2 * Real.exp (-a * ‖planarVec x y‖ ^ 2)) =
        fun y : ℝ ↦ (y ^ 2 * Real.exp (-a * y ^ 2)) * ∫ x : ℝ, Real.exp (-a * x ^ 2) := by
      funext y
      simp_rw [planarVec_apply_one, exp_neg_mul_norm_sq_eq]
      have hcomm : (fun x : ℝ ↦ y ^ 2 * (Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2))) =
          fun x : ℝ ↦ (y ^ 2 * Real.exp (-a * y ^ 2)) * Real.exp (-a * x ^ 2) := by
        funext x; ring
      rw [hcomm, integral_const_mul]
    rw [hfn, integral_mul_const, integral_one_d_mul_sq_gaussian ha, integral_gaussian a,
      mul_assoc, hsq]
    field_simp [ha.ne']

/-- Closed-form planar radial Gaussian moment `∫ xy, ‖xy‖ ^ 2 * exp (-a * ‖xy‖ ^ 2) = π / a²`. -/
theorem integral_norm_sq_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    (∫ xy : EuclideanSpace ℝ (Fin 2), ‖xy‖ ^ 2 * Real.exp (-a * ‖xy‖ ^ 2)) = Real.pi / a ^ 2 := by
  have hfn : (fun xy : EuclideanSpace ℝ (Fin 2) ↦ ‖xy‖ ^ 2 * Real.exp (-a * ‖xy‖ ^ 2)) =
      fun xy ↦ xy 0 ^ 2 * Real.exp (-a * ‖xy‖ ^ 2) +
        xy 1 ^ 2 * Real.exp (-a * ‖xy‖ ^ 2) := by
    funext xy; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_mul]
  rw [hfn, integral_add (integrable_coord_sq_exp_neg_mul_norm_sq ha 0)
      (integrable_coord_sq_exp_neg_mul_norm_sq ha 1),
    integral_coord_sq_exp_neg_mul_norm_sq ha 0, integral_coord_sq_exp_neg_mul_norm_sq ha 1]
  ring

/-- Summary of planar Gaussian integrals for `a = 1` and `a = 2`. -/
theorem gaussian_planar_moment_values :
    (∫ xy : EuclideanSpace ℝ (Fin 2), Real.exp (-2 * ‖xy‖ ^ 2)) = Real.pi / 2 ∧
      (∫ xy : EuclideanSpace ℝ (Fin 2), xy 0 ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) = Real.pi / 8 ∧
      (∫ xy : EuclideanSpace ℝ (Fin 2), ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) = Real.pi / 4 ∧
      (∫ xy : EuclideanSpace ℝ (Fin 2), Real.exp (-‖xy‖ ^ 2)) = Real.pi ∧
      (∫ xy : EuclideanSpace ℝ (Fin 2), ‖xy‖ ^ 2 * Real.exp (-‖xy‖ ^ 2)) = Real.pi := by
  refine ⟨integral_exp_neg_mul_norm_sq two_pos, ?_, ?_, ?_, ?_⟩
  · simpa [show (2 * (2 : ℝ) ^ 2 : ℝ) = 8 by norm_num] using
      integral_coord_sq_exp_neg_mul_norm_sq two_pos 0
  · simpa [show ((2 : ℝ) ^ 2 : ℝ) = 4 by norm_num] using
      integral_norm_sq_exp_neg_mul_norm_sq two_pos
  · simpa [one_mul, div_one] using integral_exp_neg_mul_norm_sq one_pos
  · simpa [one_mul, div_one] using integral_norm_sq_exp_neg_mul_norm_sq one_pos

/-- Global `C^∞` smoothness of `w ↦ exp (-c * ‖w‖ ^ 2)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_exp_neg_norm_sq {d : ℕ} (c : ℝ) :
    ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖w‖ ^ 2)) := by
  have hfn : (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖w‖ ^ 2)) =
      fun w ↦ Real.exp (-c * ⟪w, w⟫_ℝ) := by
    funext w; rw [real_inner_self_eq_norm_sq]
  rw [hfn]
  exact (contDiff_const.mul (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id)).exp

/-- Coordinate partial derivative of the planar Gaussian `w ↦ exp (-c * ‖w‖ ^ 2)`. -/
theorem partialDeriv_exp_neg_norm_sq_planar (c : ℝ) (i : Fin 2)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c * ‖w‖ ^ 2)) xy =
      -2 * c * xy i * Real.exp (-c * ‖xy‖ ^ 2) := by
  have hf_eq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c * ‖w‖ ^ 2)) =
      fun w ↦ Real.exp (-c * (w 0 ^ 2 + w 1 ^ 2)) := by
    funext w; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xy :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) xy :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2)
      ((2 * xy 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xy := by
    simpa [mul_comm] using (h0.pow 2)
  have hsq1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2)
      ((2 * xy 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) xy := by
    simpa [mul_comm] using (h1.pow 2)
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -c * (w 0 ^ 2 + w 1 ^ 2))
      ((-c) • (((2 * xy 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((2 * xy 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) xy :=
    (hsq0.add hsq1).const_mul (-c)
  have hexp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c * ‖w‖ ^ 2))
      (Real.exp (-c * (xy 0 ^ 2 + xy 1 ^ 2)) •
        ((-c) • (((2 * xy 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          ((2 * xy 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))) xy := by
    rw [hf_eq]; exact hnorm.exp
  rw [partialDeriv_apply, hexp.fderiv]
  fin_cases i <;>
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.single] <;> ring

/-- Coordinate partial derivative of the cylinder-Gaussian `q ↦ exp (-c * ‖projPlanar q‖ ^ 2)`
on `EuclideanSpace ℝ (Fin 3)`. -/
theorem partialDeriv_exp_neg_norm_sq_3d (c : ℝ) (j : Fin 3)
    (p : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv j (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-c * ‖projPlanar q‖ ^ 2)) p =
      if j = 2 then 0 else -2 * c * p j * Real.exp (-c * ‖projPlanar p‖ ^ 2) := by
  have hf_eq : (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-c * ‖projPlanar q‖ ^ 2)) =
      fun q ↦ Real.exp (-c * (q 0 ^ 2 + q 1 ^ 2)) := by
    funext q; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hsq0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 ^ 2)
      ((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p := by
    simpa [mul_comm] using (h0.pow 2)
  have hsq1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 ^ 2)
      ((2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
    simpa [mul_comm] using (h1.pow 2)
  have hnorm : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ -c * (q 0 ^ 2 + q 1 ^ 2))
      ((-c) • (((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
        ((2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) p :=
    (hsq0.add hsq1).const_mul (-c)
  have hexp : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-c * ‖projPlanar q‖ ^ 2))
      (Real.exp (-c * (p 0 ^ 2 + p 1 ^ 2)) •
        ((-c) • (((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
          ((2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))))) p := by
    rw [hf_eq]; exact hnorm.exp
  rw [partialDeriv_apply, hexp.fderiv]
  fin_cases j <;>
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.single,
      projPlanar_apply] <;> ring

private lemma norm_sq_mul_exp_neg_le (c r : ℝ) (hc : 0 < c) :
    r ^ 2 * Real.exp (-c * r ^ 2) ≤ (2 / c) * Real.exp (-(c / 2) * r ^ 2) := by
  have h1 : (c / 2) * r ^ 2 ≤ Real.exp ((c / 2) * r ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * r ^ 2)]
  have h2 : r ^ 2 ≤ (2 / c) * Real.exp ((c / 2) * r ^ 2) := by
    calc r ^ 2 = (2 / c) * ((c / 2) * r ^ 2) := by field_simp [hc.ne']
      _ ≤ (2 / c) * Real.exp ((c / 2) * r ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc r ^ 2 * Real.exp (-c * r ^ 2)
      ≤ ((2 / c) * Real.exp ((c / 2) * r ^ 2)) * Real.exp (-c * r ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 / c) * (Real.exp ((c / 2) * r ^ 2) * Real.exp (-c * r ^ 2)) := by ring
    _ = (2 / c) * Real.exp (-(c / 2) * r ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Integrability of any a.e. strongly measurable planar function bounded by
`C * (1 + ‖xy‖ ^ 2) * exp (-c * ‖xy‖ ^ 2)` with `c > 0`. -/
theorem integrable_poly_exp_planar {P : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP_meas : AEStronglyMeasurable P volume) {C : ℝ} {c : ℝ} (hc : 0 < c)
    (hP_bound : ∀ xy, |P xy| ≤ C * (1 + ‖xy‖ ^ 2) * Real.exp (-c * ‖xy‖ ^ 2)) :
    Integrable P volume := by
  have hC : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
      (max C 0 * (1 + 2 / c)) * Real.exp (-(c / 2) * ‖xy‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (half_pos hc)).const_mul (max C 0 * (1 + 2 / c))
  refine hC.mono' hP_meas (Eventually.of_forall fun xy ↦ ?_)
  have h1 : Real.exp (-c * ‖xy‖ ^ 2) ≤ Real.exp (-(c / 2) * ‖xy‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖xy‖])
  have h2 := norm_sq_mul_exp_neg_le c ‖xy‖ hc
  have hsum : (1 + ‖xy‖ ^ 2) * Real.exp (-c * ‖xy‖ ^ 2) ≤
      (1 + 2 / c) * Real.exp (-(c / 2) * ‖xy‖ ^ 2) := by
    rw [add_mul, one_mul, add_mul, one_mul]
    exact add_le_add h1 h2
  calc ‖P xy‖ = |P xy| := Real.norm_eq_abs _
    _ ≤ C * (1 + ‖xy‖ ^ 2) * Real.exp (-c * ‖xy‖ ^ 2) := hP_bound xy
    _ ≤ max C 0 * ((1 + ‖xy‖ ^ 2) * Real.exp (-c * ‖xy‖ ^ 2)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left C 0)
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
    _ ≤ max C 0 * ((1 + 2 / c) * Real.exp (-(c / 2) * ‖xy‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (le_max_right C 0)
    _ = (max C 0 * (1 + 2 / c)) * Real.exp (-(c / 2) * ‖xy‖ ^ 2) := by ring

/-- Subgraph integrability from a uniform upper bound `η xy ≤ M` and a planar integrable majorant
`g xy ≥ 0` bounding `|f (embedPlanarVertical xy z)|` on each vertical column `(-h, η xy]`. -/
theorem integrableOn_subgraphSet_of_planar_nonneg_bound
    {h M : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη_meas : Measurable η)
    (hη_le : ∀ xy, η xy ≤ M)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_meas : Measurable f)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_int : Integrable g volume)
    (hg_nonneg : ∀ xy, 0 ≤ g xy)
    (hf_bound : ∀ xy z, z ∈ Set.Ioc (-h) (η xy) → |f (embedPlanarVertical xy z)| ≤ g xy) :
    IntegrableOn f (subgraphSet h η) volume := by
  rw [integrableOn_subgraphSet_iff_planar_interval hη_meas, Measure.volume_eq_prod]
  let ind : ℝ → ℝ := (Set.Ioc (-h) M).indicator (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ g q.1 * ind q.2)
      (volume.prod volume) := hg_int.mul_prod hind_int
  have hmeas : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Set.Ioc (-h) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2)
      (volume.prod volume) := by
    have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioc (-h) (η q.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hη_meas.comp measurable_fst))
    have h_ind : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (Set.Ioc (-h) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2) =
        {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioc (-h) (η q.1)}.indicator
          (fun q ↦ f (embedPlanarVertical q.1 q.2)) := by
      funext q; simp [Set.indicator_apply]
    rw [h_ind]
    exact (hf_meas.comp planarVerticalEquiv.continuous.measurable).aestronglyMeasurable.indicator
      hS
  refine hdom.mono' hmeas (Eventually.of_forall fun ⟨xy, z⟩ ↦ ?_)
  dsimp only
  by_cases hz : z ∈ Set.Ioc (-h) (η xy)
  · have hzM : z ∈ Set.Ioc (-h) M := ⟨hz.1, hz.2.trans (hη_le xy)⟩
    rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
    simpa [ind, Set.indicator_of_mem hzM] using hf_bound xy z hz
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact mul_nonneg (hg_nonneg xy) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)

end GaussianMoments

/-! ### 2. Planar Gaussian Integration-by-Parts and Curved-Surface Divergence Witnesses -/

section GaussianWitnesses

/-- **Planar Gaussian integration-by-parts witness:**
for `f(w) = exp(-‖w‖²)` and `g(w) = w₀ exp(-‖w‖²)` on `ℝ²`,
`∫ ∂₀ f * g = -π / 4 = - ∫ f * ∂₀ g`. -/
theorem gaussianPlanarIBPWitness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun xy ↦ Real.exp (-‖xy‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun xy ↦ xy 0 * Real.exp (-‖xy‖ ^ 2)
    (∫ xy : EuclideanSpace ℝ (Fin 2), partialDeriv 0 f xy * g xy) = -(Real.pi / 4) ∧
      -(∫ xy : EuclideanSpace ℝ (Fin 2), f xy * partialDeriv 0 g xy) = -(Real.pi / 4) := by
  intro f g
  have hf_cd : ContDiff ℝ ⊤ f := by
    have hfn : f = fun xy : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-1 * ‖xy‖ ^ 2) := by
      funext xy; simp [f]
    rw [hfn]
    exact contDiff_exp_neg_norm_sq (d := 2) 1
  have hg_cd : ContDiff ℝ ⊤ g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul hf_cd
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by simp)
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
  have hdf0 : ∀ xy : EuclideanSpace ℝ (Fin 2),
      partialDeriv 0 f xy = -2 * xy 0 * Real.exp (-‖xy‖ ^ 2) := fun xy ↦ by
    have h := partialDeriv_exp_neg_norm_sq_planar 1 0 xy
    have hfn : f = fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-1 * ‖w‖ ^ 2) := by
      funext w; simp [f]
    rw [hfn, h]; ring_nf
  have hdg0 : ∀ xy : EuclideanSpace ℝ (Fin 2),
      partialDeriv 0 g xy = (1 - 2 * xy 0 ^ 2) * Real.exp (-‖xy‖ ^ 2) := fun xy ↦ by
    have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) xy :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have h0' : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) xy = 1 := by
      change partialDeriv 0 (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w) xy = 1
      rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))]
      simp [EuclideanSpace.single]
    rw [show g = fun w ↦ w 0 * f w from rfl,
      partialDeriv_fun_mul (f := fun w ↦ w 0) (g := f) 0 h0 (hf_diff xy), h0', hdf0 xy]
    dsimp [f]; ring
  have hfg_eq : (fun xy : EuclideanSpace ℝ (Fin 2) ↦ f xy * g xy) =
      fun xy ↦ xy 0 * Real.exp (-2 * ‖xy‖ ^ 2) := by
    funext xy
    dsimp [f, g]
    rw [show Real.exp (-‖xy‖ ^ 2) * (xy 0 * Real.exp (-‖xy‖ ^ 2)) =
        xy 0 * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) by ring, ← Real.exp_add]
    congr 2; ring
  have hpfg_eq : (fun xy : EuclideanSpace ℝ (Fin 2) ↦ partialDeriv 0 f xy * g xy) =
      fun xy ↦ -2 * (xy 0 ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := by
    funext xy
    rw [hdf0 xy]
    dsimp [g]
    rw [show (-2 * xy 0 * Real.exp (-‖xy‖ ^ 2)) * (xy 0 * Real.exp (-‖xy‖ ^ 2)) =
        -2 * (xy 0 ^ 2 * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))) by ring, ← Real.exp_add]
    congr 3; ring
  have hfpg_eq : (fun xy : EuclideanSpace ℝ (Fin 2) ↦ f xy * partialDeriv 0 g xy) =
      fun xy ↦ Real.exp (-2 * ‖xy‖ ^ 2) - 2 * (xy 0 ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := by
    funext xy
    rw [hdg0 xy]
    dsimp [f]
    rw [show Real.exp (-‖xy‖ ^ 2) * ((1 - 2 * xy 0 ^ 2) * Real.exp (-‖xy‖ ^ 2)) =
        (1 - 2 * xy 0 ^ 2) * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) by ring,
      ← Real.exp_add, show -‖xy‖ ^ 2 + -‖xy‖ ^ 2 = -2 * ‖xy‖ ^ 2 by ring]
    ring
  have hfg_int : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦ f xy * g xy) volume := by
    rw [hfg_eq]
    have hmeas : AEStronglyMeasurable
        (fun xy : EuclideanSpace ℝ (Fin 2) ↦ xy 0 * Real.exp (-2 * ‖xy‖ ^ 2)) volume :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
        (contDiff_exp_neg_norm_sq (d := 2) 2).continuous).aestronglyMeasurable
    refine integrable_poly_exp_planar hmeas (C := 1) two_pos fun xy ↦ ?_
    have h0 : |xy 0| ≤ ‖xy‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy 0
    have hle : |xy 0| ≤ 1 + ‖xy‖ ^ 2 := by nlinarith [norm_nonneg xy]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hpfg_int : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
      partialDeriv 0 f xy * g xy) volume := by
    rw [hpfg_eq]
    exact (integrable_coord_sq_exp_neg_mul_norm_sq two_pos 0).const_mul (-2)
  have hfpg_int : Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
      f xy * partialDeriv 0 g xy) volume := by
    rw [hfpg_eq]
    exact (integrable_exp_neg_mul_norm_sq two_pos).sub
      ((integrable_coord_sq_exp_neg_mul_norm_sq two_pos 0).const_mul 2)
  have hibp := integral_partialDeriv_mul_eq_neg_integral_mul_partialDeriv 0 hf_diff hg_diff
    hfg_int hpfg_int hfpg_int
  have hval : (∫ xy : EuclideanSpace ℝ (Fin 2), partialDeriv 0 f xy * g xy) = -(Real.pi / 4) := by
    rw [hpfg_eq, integral_const_mul, gaussian_planar_moment_values.2.1]
    ring
  exact ⟨hval, by rw [← hibp, hval]⟩

/-- Smooth curved Gaussian-bell surface `η(xy) = exp(-‖xy‖²)` above the bed `z = -1`. -/
def curvedGaussianBellEta (xy : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (-‖xy‖ ^ 2)

theorem curvedGaussianBellEta_def (xy : EuclideanSpace ℝ (Fin 2)) :
    curvedGaussianBellEta xy = Real.exp (-‖xy‖ ^ 2) := rfl

@[simp, grind =]
theorem curvedGaussianBellEta_apply (xy : EuclideanSpace ℝ (Fin 2)) :
    curvedGaussianBellEta xy = Real.exp (-‖xy‖ ^ 2) := rfl

/-- **Curved Gaussian-bell subgraph divergence witness:** over
`subgraphSet 1 curvedGaussianBellEta`, for `F(p) = (p₀ exp(-‖π p‖²), p₁ exp(-‖π p‖²), 0)`,
surface curvature induces positive flux `2 ‖xy‖² exp(-2‖xy‖²)` and both sides of the subgraph
divergence theorem equal `π / 2`. -/
theorem curvedGaussianBellDivergenceWitness :
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun p ↦ embedPlanarVertical (Real.exp (-‖projPlanar p‖ ^ 2) • projPlanar p) 0
    (∀ xy, -1 ≤ curvedGaussianBellEta xy) ∧
      (∀ xy, surfaceFluxIntegrand F curvedGaussianBellEta xy =
        2 * ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) ∧
      (∫ p in subgraphSet 1 curvedGaussianBellEta, spatialDiv F p) = Real.pi / 2 ∧
      (∫ xy : EuclideanSpace ℝ (Fin 2), surfaceFluxIntegrand F curvedGaussianBellEta xy) =
        Real.pi / 2 := by
  intro F
  have hη_ge : ∀ xy, -1 ≤ curvedGaussianBellEta xy := fun xy ↦ by
    rw [curvedGaussianBellEta_apply]; linarith [Real.exp_pos (-‖xy‖ ^ 2)]
  have hη_le : ∀ xy, curvedGaussianBellEta xy ≤ 1 := fun xy ↦ by
    rw [curvedGaussianBellEta_apply]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖xy‖])
  have hη_fn : curvedGaussianBellEta = fun w : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-1 * ‖w‖ ^ 2) := by
    funext w; simp [curvedGaussianBellEta_apply]
  have hη_cd : ContDiff ℝ 1 curvedGaussianBellEta := by
    have hcd : ContDiff ℝ ⊤ curvedGaussianBellEta := by
      rw [hη_fn]
      exact contDiff_exp_neg_norm_sq (d := 2) 1
    exact hcd.of_le le_top
  have hη_deriv : ∀ i : Fin 2, ∀ xy,
      partialDeriv i curvedGaussianBellEta xy = -2 * xy i * Real.exp (-‖xy‖ ^ 2) := fun i xy ↦ by
    have h := partialDeriv_exp_neg_norm_sq_planar 1 i xy
    rw [hη_fn, h]
    ring_nf
  have hflux_eq : ∀ xy, surfaceFluxIntegrand F curvedGaussianBellEta xy =
      2 * ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2) := fun xy ↦ by
    rw [surfaceFluxIntegrand_eq]
    have hF0 : F (embedPlanarVertical xy (curvedGaussianBellEta xy)) 0 =
        xy 0 * Real.exp (-‖xy‖ ^ 2) := by
      simp [F, PiLp.smul_apply, mul_comm]
    have hF1 : F (embedPlanarVertical xy (curvedGaussianBellEta xy)) 1 =
        xy 1 * Real.exp (-‖xy‖ ^ 2) := by
      simp [F, PiLp.smul_apply, mul_comm]
    have hF2 : F (embedPlanarVertical xy (curvedGaussianBellEta xy)) 2 = 0 := by simp [F]
    rw [hF0, hF1, hF2, hη_deriv 0 xy, hη_deriv 1 xy]
    have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnorm : xy 0 ^ 2 + xy 1 ^ 2 = ‖xy‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    calc 0 - xy 0 * Real.exp (-‖xy‖ ^ 2) * (-2 * xy 0 * Real.exp (-‖xy‖ ^ 2)) -
          xy 1 * Real.exp (-‖xy‖ ^ 2) * (-2 * xy 1 * Real.exp (-‖xy‖ ^ 2))
        = 2 * (xy 0 ^ 2 + xy 1 ^ 2) * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) := by ring
      _ = 2 * ‖xy‖ ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2) := by rw [hexp2, hnorm]
  have hflux_int_val :
      (∫ xy : EuclideanSpace ℝ (Fin 2), surfaceFluxIntegrand F curvedGaussianBellEta xy) =
        Real.pi / 2 := by
    simp_rw [hflux_eq, mul_assoc, integral_const_mul, gaussian_planar_moment_values.2.2.1]
    ring
  have hproj : ContDiff ℝ ⊤ (projPlanar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :=
    projPlanar.contDiff
  have hexp3_cd : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖projPlanar p‖ ^ 2)) := by
    have hfn : (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖projPlanar p‖ ^ 2)) =
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-1 * ‖w‖ ^ 2)) ∘ projPlanar := by
      funext p; simp
    rw [hfn]
    exact (contDiff_exp_neg_norm_sq (d := 2) 1).comp hproj
  have hF_cd : ContDiffOn ℝ 1 F Set.univ := by
    have hcd : ContDiff ℝ ⊤ F :=
      contDiff_embedPlanarVertical.comp ((hexp3_cd.smul hproj).prodMk contDiff_const)
    exact (hcd.of_le le_top).contDiffOn
  have hF_coord : ∀ i : Fin 2, (fun p : EuclideanSpace ℝ (Fin 3) ↦ F p i.castSucc) =
      fun p ↦ p i.castSucc * Real.exp (-‖projPlanar p‖ ^ 2) := fun i ↦ by
    funext p
    fin_cases i <;> simp [F, PiLp.smul_apply, projPlanar_apply, mul_comm]
  have hF_two : (fun p : EuclideanSpace ℝ (Fin 3) ↦ F p 2) = 0 := funext fun p ↦ by simp [F]
  have hexp2_cd : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2)) := by
    simpa only [neg_one_mul] using contDiff_exp_neg_norm_sq (d := 2) 1
  have hF_int : ∀ i : Fin 2,
      IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet 1 curvedGaussianBellEta) volume := by
    intro i
    rw [hF_coord i]
    have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        p i.castSucc * Real.exp (-‖projPlanar p‖ ^ 2)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous.mul
        hexp3_cd.continuous).measurable
    have hm2 : AEStronglyMeasurable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
        (1 + ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) volume :=
      ((continuous_const.add (continuous_norm.pow 2)).mul hexp2_cd.continuous).aestronglyMeasurable
    refine integrableOn_subgraphSet_of_planar_nonneg_bound hη_cd.continuous.measurable hη_le hm3
      (integrable_poly_exp_planar hm2 (C := 1) one_pos fun xy ↦ ?_)
      (fun xy ↦ mul_nonneg (by linarith [sq_nonneg ‖xy‖]) (Real.exp_pos _).le) fun xy z _ ↦ ?_
    · rw [abs_of_nonneg (mul_nonneg (by linarith [sq_nonneg ‖xy‖]) (Real.exp_pos _).le),
        neg_one_mul, one_mul]
    · have hi : |xy i| ≤ ‖xy‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy i
      have hcoord : (embedPlanarVertical xy z) i.castSucc = xy i := by
        fin_cases i <;> simp
      rw [hcoord, projPlanar_embedPlanarVertical, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg xy]) (Real.exp_pos _).le
  have hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet 1 curvedGaussianBellEta)
        volume := by
    intro j
    have h_horiz : ∀ i : Fin 2,
        IntegrableOn (partialDeriv i.castSucc (fun p ↦ F p i.castSucc))
          (subgraphSet 1 curvedGaussianBellEta) volume := by
      intro i
      have hEq : partialDeriv i.castSucc (fun p ↦ F p i.castSucc) =
          fun p ↦ (1 - 2 * p i.castSucc ^ 2) * Real.exp (-‖projPlanar p‖ ^ 2) := by
        funext p
        rw [hF_coord i]
        have hi_d : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i.castSucc) p :=
          (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).differentiableAt
        have hexp : Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦
            Real.exp (-‖projPlanar q‖ ^ 2)) :=
          hexp3_cd.differentiable (by simp)
        have hpi : partialDeriv i.castSucc
            (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i.castSucc) p = 1 := by
          change partialDeriv i.castSucc
            (fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc) q) p = 1
          rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc)]
          fin_cases i <;> simp [EuclideanSpace.single]
        have he_i := partialDeriv_exp_neg_norm_sq_3d 1 i.castSucc p
        have hne : i.castSucc ≠ 2 := by fin_cases i <;> decide
        simp only [neg_one_mul, hne, ↓reduceIte] at he_i
        rw [partialDeriv_fun_mul (f := fun q ↦ q i.castSucc)
          (g := fun q ↦ Real.exp (-‖projPlanar q‖ ^ 2)) i.castSucc hi_d (hexp p), hpi, he_i]
        ring
      rw [hEq]
      have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
          (1 - 2 * p i.castSucc ^ 2) * Real.exp (-‖projPlanar p‖ ^ 2)) :=
        ((continuous_const.sub (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous.pow 2))).mul
          hexp3_cd.continuous).measurable
      have hm2 : AEStronglyMeasurable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
          2 * (1 + ‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2)) volume :=
        ((continuous_const.mul (continuous_const.add (continuous_norm.pow 2))).mul
          hexp2_cd.continuous).aestronglyMeasurable
      refine integrableOn_subgraphSet_of_planar_nonneg_bound hη_cd.continuous.measurable hη_le hm3
        (integrable_poly_exp_planar hm2 (C := 2) one_pos fun xy ↦ ?_)
        (fun xy ↦ mul_nonneg (by linarith [sq_nonneg ‖xy‖]) (Real.exp_pos _).le) fun xy z _ ↦ ?_
      · rw [abs_of_nonneg (mul_nonneg (by linarith [sq_nonneg ‖xy‖]) (Real.exp_pos _).le),
          neg_one_mul]
      · have hi : |xy i| ≤ ‖xy‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xy i
        have hcoord : (embedPlanarVertical xy z) i.castSucc = xy i := by fin_cases i <;> simp
        rw [hcoord, projPlanar_embedPlanarVertical, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [abs_le]
        constructor <;> nlinarith [sq_abs (xy i), sq_le_sq.mpr (show |xy i| ≤ |‖xy‖| by
          simpa [abs_of_nonneg (norm_nonneg xy)] using hi)]
    fin_cases j
    · exact h_horiz 0
    · exact h_horiz 1
    · change IntegrableOn (partialDeriv 2 (fun p ↦ F p 2)) _ _
      rw [hF_two]
      exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp)
        (measurableSet_subgraphSet hη_cd.continuous.measurable)
  have hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F curvedGaussianBellEta xy i.castSucc *
        partialDeriv i curvedGaussianBellEta xy) volume := by
    intro i
    have hEq : (fun xy ↦ surfaceEval F curvedGaussianBellEta xy i.castSucc *
        partialDeriv i curvedGaussianBellEta xy) =
        fun xy ↦ -2 * (xy i ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := by
      funext xy
      rw [surfaceEval_apply]
      have hcoord : F (embedPlanarVertical xy (curvedGaussianBellEta xy)) i.castSucc =
          xy i * Real.exp (-‖xy‖ ^ 2) := by
        rw [congrFun (hF_coord i) _]
        have hcc : (embedPlanarVertical xy (curvedGaussianBellEta xy)) i.castSucc = xy i := by
          fin_cases i <;> simp
        rw [hcc, projPlanar_embedPlanarVertical]
      rw [hcoord, hη_deriv i xy]
      have hexp2 : Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2) = Real.exp (-2 * ‖xy‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc xy i * Real.exp (-‖xy‖ ^ 2) * (-2 * xy i * Real.exp (-‖xy‖ ^ 2))
          = -2 * (xy i ^ 2 * (Real.exp (-‖xy‖ ^ 2) * Real.exp (-‖xy‖ ^ 2))) := by ring
        _ = -2 * (xy i ^ 2 * Real.exp (-2 * ‖xy‖ ^ 2)) := by rw [hexp2]
    rw [hEq]
    exact (integrable_coord_sq_exp_neg_mul_norm_sq two_pos i).const_mul (-2)
  have hbot0 : ∀ xy, bottomEval F 1 xy 2 = 0 := fun xy ↦ by simp [F]
  obtain ⟨_, hdiv_eq⟩ := integral_spatialDiv_subgraphSet_eq_surfaceFlux_of_bottom_zero
    hη_cd hη_ge isOpen_univ (Set.subset_univ _) hF_cd hF_int hdF_int hsurf_int hbot0
  exact ⟨hη_ge, hflux_eq, hdiv_eq.trans hflux_int_val, hflux_int_val⟩

end GaussianWitnesses

end SubgraphCalculus

end
