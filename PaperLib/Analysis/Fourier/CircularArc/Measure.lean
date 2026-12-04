/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Curve

/-!
# Hausdorff Arc-Length Measure and Bochner Integration on Circular Arcs

This module develops the angular geometry, polar angle representation, one-dimensional Euclidean
Hausdorff measure, and Bochner arc-length integration on open circular arcs and the unit circle in
`EuclideanSpace ℝ (Fin 2)`:

* `PaperLib.EuclideanSpace.circleVec`: the smooth `2π`-periodic unit-speed parametrization
  `θ ↦ (cos θ, sin θ)` of the unit circle `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.EuclideanSpace.planarToComplex` and `PaperLib.EuclideanSpace.planarAngle`: the
  `ℝ`-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending
  `x ↦ x 0 + I * x 1`, the principal polar angle
  `planarAngle z = (planarToComplex z).arg ∈ (-π, π]`, and inner-product identities
  `⟪z, circleVec θ⟫_ℝ = ‖z‖ * cos (planarAngle z - θ)`.
* `PaperLib.EuclideanSpace.circleArc`: the open circular arc `circleVec '' Set.Ioo (-α + β) (α + β)`
  of half-width `α` centered at angle `β`.
* `PaperLib.MeasureTheory.euclideanHausdorffMeasure_restrict_circleArc` and
  `PaperLib.MeasureTheory.euclideanHausdorffMeasure_restrict_unitCircle`: identification of `μHE[1]`
  restricted to `circleArc α β` (for `0 ≤ α ≤ π`) and `Metric.sphere 0 1` with pushforwards of
  Lebesgue measure along `circleVec`, via the weighted area formula for Lipschitz curves.
* `PaperLib.MeasureTheory.setIntegral_circleArc`, `PaperLib.MeasureTheory.setIntegral_unitCircle`,
  `PaperLib.MeasureTheory.setIntegral_unitCircle_zero_two_pi`,
  `PaperLib.MeasureTheory.integrableOn_circleArc_iff`, and
  `PaperLib.MeasureTheory.integrableOn_unitCircle_iff`: unconditional Bochner integral and
  integrability identities on circular arcs and the unit circle, plus finite pairwise-disjoint
  multi-arc formulas and sharpness witnesses (`α = π / 2` and `α = 2π`).

## Main declarations

* `PaperLib.EuclideanSpace.circleVec`, `PaperLib.EuclideanSpace.planarToComplex`,
  `PaperLib.EuclideanSpace.planarAngle`, `PaperLib.EuclideanSpace.circleArc`
* `PaperLib.EuclideanSpace.norm_mul_cos_planarAngle`,
  `PaperLib.EuclideanSpace.norm_mul_sin_planarAngle`,
  `PaperLib.EuclideanSpace.inner_circleVec_right`, `PaperLib.EuclideanSpace.inner_circleVec_left`
* `PaperLib.MeasureTheory.euclideanHausdorffMeasure_restrict_circleArc`,
  `PaperLib.MeasureTheory.euclideanHausdorffMeasure_circleArc`,
  `PaperLib.MeasureTheory.euclideanHausdorffMeasure_real_circleArc`
* `PaperLib.MeasureTheory.euclideanHausdorffMeasure_restrict_unitCircle`,
  `PaperLib.MeasureTheory.euclideanHausdorffMeasure_unitCircle`,
  `PaperLib.MeasureTheory.euclideanHausdorffMeasure_real_unitCircle`
* `PaperLib.MeasureTheory.setIntegral_circleArc`, `PaperLib.MeasureTheory.setIntegral_unitCircle`,
  `PaperLib.MeasureTheory.setIntegral_unitCircle_zero_two_pi`,
  `PaperLib.MeasureTheory.integrableOn_circleArc_iff`,
  `PaperLib.MeasureTheory.integrableOn_unitCircle_iff`
* `PaperLib.MeasureTheory.euclideanHausdorffMeasure_biUnion_circleArc`,
  `PaperLib.MeasureTheory.euclideanHausdorffMeasure_real_biUnion_circleArc`,
  `PaperLib.MeasureTheory.setIntegral_biUnion_circleArc`
* `PaperLib.MeasureTheory.euclideanHausdorffMeasure_real_semicircle`,
  `PaperLib.MeasureTheory.euclideanHausdorffMeasure_circleArc_two_pi_ne`
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.EuclideanSpace

/-! ### 1. Angular Parametrization, Complex Identification, Polar Angle, and Circular Arcs -/

/-- The unit-speed angular parametrization `θ ↦ (cos θ, sin θ)` of the unit circle in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `PaperLib.EuclideanSpace.circleVec`. -/
lemma circleVec_def (θ : ℝ) : circleVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

/-- The `0`-th coordinate of `circleVec θ` is `cos θ`. -/
@[simp, grind =]
theorem circleVec_apply_zero (θ : ℝ) : circleVec θ 0 = Real.cos θ := by rfl

/-- The `1`-st coordinate of `circleVec θ` is `sin θ`. -/
@[simp, grind =]
theorem circleVec_apply_one (θ : ℝ) : circleVec θ 1 = Real.sin θ := by rfl

/-- Every point `circleVec θ` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_circleVec (θ : ℝ) : ‖circleVec θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    circleVec_apply_zero, circleVec_apply_one, Real.cos_sq_add_sin_sq, one_pow]

/-- Every point `circleVec θ` lies on the unit circle `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem circleVec_mem_sphere (θ : ℝ) :
    circleVec θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp

/-- The angular parametrization `circleVec` is `2π`-periodic. -/
theorem periodic_circleVec : Function.Periodic circleVec (2 * Real.pi) := fun θ ↦ by
  ext i
  fin_cases i <;> simp

/-- Shifting `θ` by `2π` leaves `circleVec θ` unchanged. -/
@[simp, grind =]
theorem circleVec_add_two_pi (θ : ℝ) : circleVec (θ + 2 * Real.pi) = circleVec θ :=
  periodic_circleVec θ

/-- The angular parametrization `circleVec` is smooth (`C^n` for every `n`). -/
@[fun_prop]
theorem contDiff_circleVec {n : WithTop ℕ∞} : ContDiff ℝ n circleVec := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

/-- The angular parametrization `circleVec` is continuous. -/
@[fun_prop]
theorem continuous_circleVec : Continuous circleVec :=
  (contDiff_circleVec (n := 0)).continuous

/-- The derivative of `circleVec` at `θ` is `(-sin θ, cos θ)`. -/
theorem hasDerivAt_circleVec (θ : ℝ) :
    HasDerivAt circleVec (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]) θ := by
  have hpi : HasDerivAt (fun t : ℝ ↦ ![Real.cos t, Real.sin t])
      ![-Real.sin θ, Real.cos θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos θ
    · simpa using Real.hasDerivAt_sin θ
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    θ hpi

/-- `circleVec` is differentiable at every angle `θ`. -/
@[fun_prop]
theorem differentiableAt_circleVec (θ : ℝ) : DifferentiableAt ℝ circleVec θ :=
  (hasDerivAt_circleVec θ).differentiableAt

/-- `circleVec` is globally differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_circleVec : Differentiable ℝ circleVec :=
  differentiableAt_circleVec

/-- The derivative of `circleVec` has unit Euclidean norm everywhere. -/
@[simp, grind =]
theorem norm_deriv_circleVec (θ : ℝ) : ‖deriv circleVec θ‖ = 1 := by
  rw [(hasDerivAt_circleVec θ).deriv, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, one_pow]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- The angular parametrization `circleVec` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_circleVec : LipschitzWith 1 circleVec := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_circleVec fun θ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_deriv_circleVec, NNReal.coe_one]

/-- The `ℝ`-linear isometric equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℂ`, sending
`x ↦ (x 0 : ℂ) + Complex.I * (x 1 : ℂ)` with inverse `z ↦ (z.re, z.im)`. -/
noncomputable def planarToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by
    simp only [PiLp.add_apply, Complex.ofReal_add]
    ring
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
      RingHom.id_apply]
    ring
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  norm_map' x := by
    dsimp
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hre : ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)).re = x 0 := by simp
    have him : ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)).im = x 1 := by simp
    rw [hre, him]
    ring

/-- Forward evaluation of `planarToComplex`. -/
theorem planarToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by rfl

/-- The `0`-th coordinate of `planarToComplex.symm z` is `z.re`. -/
@[simp, grind =]
theorem planarToComplex_symm_apply_zero (z : ℂ) : planarToComplex.symm z 0 = z.re := by rfl

/-- The `1`-st coordinate of `planarToComplex.symm z` is `z.im`. -/
@[simp, grind =]
theorem planarToComplex_symm_apply_one (z : ℂ) : planarToComplex.symm z 1 = z.im := by rfl

/-- `planarToComplex` maps `circleVec θ` to `exp (I * θ)`. -/
@[simp, grind =]
theorem planarToComplex_circleVec (θ : ℝ) :
    planarToComplex (circleVec θ) = Complex.exp (Complex.I * θ) := by
  rw [planarToComplex_apply, circleVec_apply_zero, circleVec_apply_one, mul_comm Complex.I (θ : ℂ),
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private lemma planarToComplex_circleVec_eq_circleMap (θ : ℝ) :
    planarToComplex (circleVec θ) = circleMap 0 1 θ := by
  rw [planarToComplex_circleVec, circleMap_zero, Complex.ofReal_one, one_mul, mul_comm]

/-- On any open interval `(a, b)` of length `b - a ≤ 2π`, `circleVec` is injective. -/
theorem injOn_circleVec_of_sub_le {a b : ℝ} (h : b - a ≤ 2 * Real.pi) :
    Set.InjOn circleVec (Set.Ioo a b) := by
  intro x hx y hy hxy
  have hmap : circleMap 0 1 x = circleMap 0 1 y := by
    rw [← planarToComplex_circleVec_eq_circleMap, ← planarToComplex_circleVec_eq_circleMap, hxy]
  exact injOn_circleMap_of_abs_sub_le' one_ne_zero h (Ioo_subset_Ico_self hx)
    (Ioo_subset_Ico_self hy) hmap

/-- On every half-open period interval `(a, a + 2π]`, `circleVec` is injective. -/
theorem injOn_circleVec_Ioc (a : ℝ) : Set.InjOn circleVec (Set.Ioc a (a + 2 * Real.pi)) := by
  intro x hx y hy hxy
  have hmap : circleMap 0 1 x = circleMap 0 1 y := by
    rw [← planarToComplex_circleVec_eq_circleMap, ← planarToComplex_circleVec_eq_circleMap, hxy]
  have hneg : circleMap 0 1 (-x) = circleMap 0 1 (-y) := by
    simpa [conj_circleMap_zero] using congrArg (starRingEnd ℂ) hmap
  have h_ico : ∀ {t : ℝ}, t ∈ Set.Ioc a (a + 2 * Real.pi) →
      -t ∈ Set.Ico (-(a + 2 * Real.pi)) (-a) :=
    fun ht ↦ ⟨neg_le_neg ht.2, neg_lt_neg ht.1⟩
  have heq := injOn_circleMap_of_abs_sub_le' (c := 0) one_ne_zero (by linarith) (h_ico hx)
    (h_ico hy) hneg
  linarith

/-- The image of `(-π, π]` under `circleVec` is the unit circle `Metric.sphere 0 1`. -/
theorem image_circleVec_Ioc_neg_pi_pi :
    circleVec '' Set.Ioc (-Real.pi) Real.pi = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨θ, -, rfl⟩
    exact circleVec_mem_sphere θ
  · have hnorm : ‖planarToComplex x‖ = 1 := by
      rw [planarToComplex.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx
    obtain ⟨θ, hθ, hexp⟩ := Complex.norm_eq_one_iff'.mp hnorm
    refine ⟨θ, hθ, planarToComplex.injective ?_⟩
    rw [planarToComplex_circleVec, mul_comm, hexp]

/-- The principal polar angle `planarAngle z ∈ (-π, π]` of `z : EuclideanSpace ℝ (Fin 2)`, defined
as `(planarToComplex z).arg` (with `planarAngle 0 = 0`). -/
noncomputable def planarAngle (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (planarToComplex z).arg

/-- Definitional unfolding of `PaperLib.EuclideanSpace.planarAngle`. -/
lemma planarAngle_def (z : EuclideanSpace ℝ (Fin 2)) :
    planarAngle z = (planarToComplex z).arg := by rfl

/-- First polar coordinate identity `‖z‖ * cos (planarAngle z) = z 0`, valid for all `z` including
`0`. -/
theorem norm_mul_cos_planarAngle (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ * Real.cos (planarAngle z) = z 0 := by
  have h := Complex.norm_mul_cos_arg (planarToComplex z)
  rwa [planarToComplex.norm_map, ← planarAngle_def, planarToComplex_apply, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_im, sub_zero, add_zero] at h

/-- Second polar coordinate identity `‖z‖ * sin (planarAngle z) = z 1`, valid for all `z` including
`0`. -/
theorem norm_mul_sin_planarAngle (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ * Real.sin (planarAngle z) = z 1 := by
  have h := Complex.norm_mul_sin_arg (planarToComplex z)
  rwa [planarToComplex.norm_map, ← planarAngle_def, planarToComplex_apply, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_re, zero_add, zero_add] at h

/-- The Euclidean inner product `⟪z, circleVec θ⟫_ℝ` equals `‖z‖ * cos (planarAngle z - θ)`. -/
theorem inner_circleVec_right (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ⟪z, circleVec θ⟫_ℝ = ‖z‖ * Real.cos (planarAngle z - θ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, real_inner_eq_re_inner, real_inner_eq_re_inner]
  simp only [RCLike.inner_apply, conj_trivial, circleVec_apply_zero, circleVec_apply_one,
    RCLike.re_to_real]
  rw [Real.cos_sub, ← norm_mul_cos_planarAngle z, ← norm_mul_sin_planarAngle z]
  ring

/-- The Euclidean inner product `⟪circleVec θ, z⟫_ℝ` equals `‖z‖ * cos (θ - planarAngle z)`. -/
theorem inner_circleVec_left (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪circleVec θ, z⟫_ℝ = ‖z‖ * Real.cos (θ - planarAngle z) := by
  rw [real_inner_comm, inner_circleVec_right, ← Real.cos_neg (planarAngle z - θ), neg_sub]

/-- Positive scalar multiplication preserves `planarAngle`. -/
theorem planarAngle_smul_of_pos {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 2)) :
    planarAngle (c • z) = planarAngle z := by
  rw [planarAngle_def, planarAngle_def, planarToComplex.map_smul, Complex.real_smul,
    Complex.arg_real_mul _ hc]

/-- The open circular arc of half-width `α` centered at angle `β` on the unit circle in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleArc (α β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  circleVec '' Set.Ioo (-α + β) (α + β)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.circleArc`. -/
lemma circleArc_def (α β : ℝ) :
    circleArc α β = circleVec '' Set.Ioo (-α + β) (α + β) := by rfl

/-- Membership characterization for `PaperLib.EuclideanSpace.circleArc`. -/
@[grind =]
theorem mem_circleArc_iff {α β : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ circleArc α β ↔ ∃ θ ∈ Set.Ioo (-α + β) (α + β), circleVec θ = x := by rfl

/-- Every circular arc `circleArc α β` is a subset of the unit circle `Metric.sphere 0 1`. -/
theorem circleArc_subset_sphere (α β : ℝ) :
    circleArc α β ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rintro _ ⟨θ, -, rfl⟩
  exact circleVec_mem_sphere θ

/-- For nonpositive half-width `α ≤ 0`, `circleArc α β` is empty. -/
theorem circleArc_eq_empty_of_nonpos {α : ℝ} (hα : α ≤ 0) (β : ℝ) : circleArc α β = ∅ := by
  rw [circleArc_def, Set.Ioo_eq_empty (by linarith), Set.image_empty]

/-- For half-width `α > π`, the open circular arc `circleArc α β` covers the entire unit circle
`Metric.sphere 0 1`. -/
theorem circleArc_eq_sphere_of_pi_lt {α : ℝ} (hα : Real.pi < α) (β : ℝ) :
    circleArc α β = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Subset.antisymm (circleArc_subset_sphere α β) fun x hx ↦ ?_
  have hx' : x ∈ circleVec '' Set.Ioc (-Real.pi) Real.pi := by
    rwa [image_circleVec_Ioc_neg_pi_pi]
  obtain ⟨θ₀, _, rfl⟩ := hx'
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos θ₀ (β - Real.pi)
  refine ⟨θ₀ + k • (2 * Real.pi), ⟨?_, ?_⟩, periodic_circleVec.zsmul k θ₀⟩
  · linarith [hk.1]
  · linarith [hk.2]

/-- Every circular arc `circleArc α β` is Borel measurable. -/
theorem measurableSet_circleArc (α β : ℝ) : MeasurableSet (circleArc α β) := by
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [circleArc_eq_empty_of_nonpos hα0 β]
    exact MeasurableSet.empty
  rcases le_or_gt α Real.pi with hαπ | hαπ
  · rw [circleArc_def]
    exact measurableSet_Ioo.image_of_continuousOn_injOn continuous_circleVec.continuousOn
      (injOn_circleVec_of_sub_le (by linarith))
  · rw [circleArc_eq_sphere_of_pi_lt hαπ β]
    exact isClosed_sphere.measurableSet

end PaperLib.EuclideanSpace

namespace PaperLib.MeasureTheory

open PaperLib.EuclideanSpace

/-! ### 2. Hausdorff Arc-Length Measure and Bochner Integration -/

private lemma measurableEmbedding_domRestrict_circleVec_Ioo {a b : ℝ}
    (h : b - a ≤ 2 * Real.pi) :
    MeasurableEmbedding ((Set.Ioo a b).domRestrict circleVec) :=
  ContinuousOn.measurableEmbedding measurableSet_Ioo continuous_circleVec.continuousOn
    (injOn_circleVec_of_sub_le h)

private lemma measurableEmbedding_domRestrict_circleVec_Ioc (a : ℝ) :
    MeasurableEmbedding ((Set.Ioc a (a + 2 * Real.pi)).domRestrict circleVec) :=
  ContinuousOn.measurableEmbedding measurableSet_Ioc continuous_circleVec.continuousOn
    (injOn_circleVec_Ioc a)

/-- For `0 ≤ α ≤ π` and any center angle `β`, one-dimensional Euclidean Hausdorff measure `μHE[1]`
restricted to `circleArc α β` equals the pushforward of Lebesgue measure on `(-α + β, α + β)`
along `circleVec`. -/
theorem euclideanHausdorffMeasure_restrict_circleArc {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (β : ℝ) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (circleArc α β) =
      (volume.restrict (Set.Ioo (-α + β) (α + β))).map circleVec := by
  rcases hα0.eq_or_lt with rfl | _
  · simp [circleArc_eq_empty_of_nonpos]
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  set a := -α + β
  set b := α + β
  have hab : b - a ≤ 2 * Real.pi := by linarith
  have hinj : Set.InjOn circleVec (Set.Ioo a b) := injOn_circleVec_of_sub_le hab
  let w : ℝ → ℝ≥0∞ := (Set.Ioo a b).indicator fun θ ↦ g (circleVec θ)
  have hw : Measurable w := (hg.comp continuous_circleVec.measurable).indicator measurableSet_Ioo
  have harea := lipschitzWith_circleVec.lipschitzOnWith.lintegral_enorm_deriv_mul_eq_lintegral_tsum
    (a := a) (b := b) hw
  have hlhs : ∫⁻ t in Set.Icc a b, ‖deriv circleVec t‖ₑ * w t =
      ∫⁻ y, g y ∂(volume.restrict (Set.Ioo a b)).map circleVec := by
    have hnorm1 : ∀ t, ‖deriv circleVec t‖ₑ * w t = w t := fun t ↦ by
      rw [← ofReal_norm, norm_deriv_circleVec, ENNReal.ofReal_one, one_mul]
    simp_rw [hnorm1]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self,
      lintegral_map hg continuous_circleVec.measurable]
  have hrhs : ∫⁻ y, ∑' t : ↥(Set.Icc a b ∩ circleVec ⁻¹' {y}), w t ∂μHE[1] =
      ∫⁻ y, g y ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (circleArc α β) := by
    rw [← lintegral_indicator (measurableSet_circleArc α β)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ circleArc α β
    · obtain ⟨θ₀, hθ₀, rfl⟩ := hy
      have hθ₀_mem : θ₀ ∈ Set.Icc a b ∩ circleVec ⁻¹' {circleVec θ₀} :=
        ⟨Ioo_subset_Icc_self hθ₀, rfl⟩
      rw [tsum_eq_single ⟨θ₀, hθ₀_mem⟩,
        indicator_of_mem (mem_circleArc_iff.mpr ⟨θ₀, hθ₀, rfl⟩)]
      · dsimp [w]
        exact indicator_of_mem hθ₀ _
      · rintro ⟨t, _, ht_eq⟩ hne
        by_cases ht_ioo : t ∈ Set.Ioo a b
        · exact False.elim (hne (Subtype.ext (hinj ht_ioo hθ₀ ht_eq)))
        · simp [w, indicator_of_notMem ht_ioo]
    · rw [indicator_of_notMem hy]
      refine tsum_eq_zero_iff.mpr fun ⟨t, _, ht_eq⟩ ↦ ?_
      have ht_not : t ∉ Set.Ioo a b := fun ht_ioo ↦ hy ⟨t, ht_ioo, ht_eq⟩
      exact indicator_of_notMem ht_not _
  exact hrhs.symm.trans (harea.symm.trans hlhs)

/-- For `0 ≤ α ≤ π` and any `β`, the one-dimensional Euclidean Hausdorff measure of
`circleArc α β` is `ENNReal.ofReal (2 * α)`. -/
theorem euclideanHausdorffMeasure_circleArc {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (β : ℝ) :
    μHE[1] (circleArc α β) = ENNReal.ofReal (2 * α) := by
  rw [← Measure.restrict_apply_univ, euclideanHausdorffMeasure_restrict_circleArc hα0 hαπ β,
    Measure.map_apply continuous_circleVec.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  congr 1
  ring

/-- For `0 ≤ α ≤ π` and any `β`, the real-valued one-dimensional Euclidean Hausdorff measure of
`circleArc α β` is `2 * α`. -/
theorem euclideanHausdorffMeasure_real_circleArc {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (β : ℝ) :
    (μHE[1] (circleArc α β)).toReal = 2 * α := by
  rw [euclideanHausdorffMeasure_circleArc hα0 hαπ β, ENNReal.toReal_ofReal (by positivity)]

/-- One-dimensional Euclidean Hausdorff measure `μHE[1]` restricted to the unit circle
`Metric.sphere 0 1` equals the pushforward of Lebesgue measure on `(-π, π]` along `circleVec`. -/
theorem euclideanHausdorffMeasure_restrict_unitCircle :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)).map circleVec := by
  have hsphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      circleArc Real.pi 0 ∪ {circleVec Real.pi} := by
    rw [← image_circleVec_Ioc_neg_pi_pi, ← Set.Ioo_union_right (by linarith [Real.pi_pos]),
      Set.image_union, Set.image_singleton, circleArc_def, add_zero, add_zero]
  have hnull : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) {circleVec Real.pi} = 0 := by
    rw [Measure.euclideanHausdorffMeasure_one]
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2))
      (show (0 : ℝ) < 1 by norm_num)
    exact measure_singleton _
  have hdisj : Disjoint (circleArc Real.pi 0) {circleVec Real.pi} := by
    rw [disjoint_singleton_right]
    rintro ⟨θ, hθ, hθ_eq⟩
    have hinj := injOn_circleVec_Ioc (-Real.pi)
    have hθ_ioc : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hπ_ioc : Real.pi ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have heq := hinj hθ_ioc hπ_ioc hθ_eq
    linarith [hθ.2]
  rw [hsphere, Measure.restrict_union hdisj (measurableSet_singleton _),
    Measure.restrict_eq_zero.mpr hnull, add_zero,
    euclideanHausdorffMeasure_restrict_circleArc Real.pi_pos.le le_rfl 0, add_zero, add_zero,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- The unit circle `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)` has one-dimensional
Euclidean Hausdorff measure `2π`. -/
theorem euclideanHausdorffMeasure_unitCircle :
    μHE[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal (2 * Real.pi) := by
  rw [← Measure.restrict_apply_univ, euclideanHausdorffMeasure_restrict_unitCircle,
    Measure.map_apply continuous_circleVec.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc]
  congr 1
  ring

/-- The real-valued one-dimensional Euclidean Hausdorff measure of the unit circle
`Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)` is `2π`. -/
theorem euclideanHausdorffMeasure_real_unitCircle :
    (μHE[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal = 2 * Real.pi := by
  rw [euclideanHausdorffMeasure_unitCircle, ENNReal.toReal_ofReal Real.two_pi_pos.le]

private lemma map_circleVec_restrict_eq_map_domRestrict {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.restrict s).map circleVec =
      (volume.comap (Subtype.val : s → ℝ)).map (s.domRestrict circleVec) := by
  have hcomp : s.domRestrict circleVec = circleVec ∘ (Subtype.val : s → ℝ) := rfl
  rw [hcomp, ← Measure.map_map continuous_circleVec.measurable measurable_subtype_coe,
    (MeasurableEmbedding.subtype_coe hs).map_comap, Subtype.range_coe]

/-- For `0 ≤ α ≤ π`, any `β`, and any function `f : EuclideanSpace ℝ (Fin 2) → E` (without any
measurability assumption on `f`), `f` is integrable on `circleArc α β` with respect to `μHE[1]` if
and only if `θ ↦ f (circleVec θ)` is interval integrable on `(-α + β)..(α + β)`. -/
theorem integrableOn_circleArc_iff {E : Type*} [NormedAddCommGroup E] {α : ℝ} (hα0 : 0 ≤ α)
    (hαπ : α ≤ Real.pi) (β : ℝ) {f : EuclideanSpace ℝ (Fin 2) → E} :
    IntegrableOn f (circleArc α β) μHE[1] ↔
      IntervalIntegrable (fun θ ↦ f (circleVec θ)) volume (-α + β) (α + β) := by
  set s := Set.Ioo (-α + β) (α + β)
  have hab : (α + β) - (-α + β) ≤ 2 * Real.pi := by linarith
  have hemb := measurableEmbedding_domRestrict_circleVec_Ioo hab
  have hsub := MeasurableEmbedding.subtype_coe (measurableSet_Ioo : MeasurableSet s)
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_circleArc hα0 hαπ β,
    map_circleVec_restrict_eq_map_domRestrict measurableSet_Ioo, hemb.integrable_map_iff]
  have hcomp : f ∘ s.domRestrict circleVec = (fun θ ↦ f (circleVec θ)) ∘ (Subtype.val : s → ℝ) :=
    rfl
  rw [hcomp, ← hsub.integrable_map_iff, hsub.map_comap, Subtype.range_coe, ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]

/-- A function `f : EuclideanSpace ℝ (Fin 2) → E` is integrable on the unit circle
`Metric.sphere 0 1` with respect to `μHE[1]` if and only if `θ ↦ f (circleVec θ)` is interval
integrable on `(-π)..π`. -/
theorem integrableOn_unitCircle_iff {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} :
    IntegrableOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) μHE[1] ↔
      IntervalIntegrable (fun θ ↦ f (circleVec θ)) volume (-Real.pi) Real.pi := by
  have heq : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) = Set.Ioc (-Real.pi) Real.pi := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  set s := Set.Ioc (-Real.pi) Real.pi
  have hemb : MeasurableEmbedding (s.domRestrict circleVec) :=
    heq ▸ measurableEmbedding_domRestrict_circleVec_Ioc (-Real.pi)
  have hsub := MeasurableEmbedding.subtype_coe (measurableSet_Ioc : MeasurableSet s)
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_unitCircle,
    map_circleVec_restrict_eq_map_domRestrict measurableSet_Ioc, hemb.integrable_map_iff]
  have hcomp : f ∘ s.domRestrict circleVec = (fun θ ↦ f (circleVec θ)) ∘ (Subtype.val : s → ℝ) :=
    rfl
  rw [hcomp, ← hsub.integrable_map_iff, hsub.map_comap, Subtype.range_coe, ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]

/-- For `0 ≤ α ≤ π`, any `β`, and any function `f : EuclideanSpace ℝ (Fin 2) → E` into a real
normed space (without any measurability or integrability hypothesis on `f`), the Bochner integral
of `f` over `circleArc α β` with respect to `μHE[1]` equals the interval integral of
`θ ↦ f (circleVec θ)` over `(-α + β)..(α + β)`. -/
theorem setIntegral_circleArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) (β : ℝ) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x in circleArc α β, f x ∂μHE[1] = ∫ θ in (-α + β)..(α + β), f (circleVec θ) := by
  set s := Set.Ioo (-α + β) (α + β)
  have hab : (α + β) - (-α + β) ≤ 2 * Real.pi := by linarith
  have hemb := measurableEmbedding_domRestrict_circleVec_Ioo hab
  rw [euclideanHausdorffMeasure_restrict_circleArc hα0 hαπ β,
    map_circleVec_restrict_eq_map_domRestrict measurableSet_Ioo, hemb.integral_map]
  change ∫ x : s, f (circleVec (x : ℝ)) ∂volume.comap Subtype.val = _
  rw [integral_subtype_comap measurableSet_Ioo (fun θ ↦ f (circleVec θ)),
    intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- For any function `f : EuclideanSpace ℝ (Fin 2) → E` into a real normed space (without any
measurability or integrability hypothesis on `f`), the Bochner integral of `f` over the unit circle
`Metric.sphere 0 1` with respect to `μHE[1]` equals `∫ θ in (-π)..π, f (circleVec θ)`. -/
theorem setIntegral_unitCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ∂μHE[1] =
      ∫ θ in (-Real.pi)..Real.pi, f (circleVec θ) := by
  have heq : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) = Set.Ioc (-Real.pi) Real.pi := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  set s := Set.Ioc (-Real.pi) Real.pi
  have hemb : MeasurableEmbedding (s.domRestrict circleVec) :=
    heq ▸ measurableEmbedding_domRestrict_circleVec_Ioc (-Real.pi)
  rw [euclideanHausdorffMeasure_restrict_unitCircle,
    map_circleVec_restrict_eq_map_domRestrict measurableSet_Ioc, hemb.integral_map]
  change ∫ x : s, f (circleVec (x : ℝ)) ∂volume.comap Subtype.val = _
  rw [integral_subtype_comap measurableSet_Ioc (fun θ ↦ f (circleVec θ)),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- For any function `f : EuclideanSpace ℝ (Fin 2) → E` into a real normed space, the Bochner
integral of `f` over `Metric.sphere 0 1` with respect to `μHE[1]` equals
`∫ θ in 0..(2 * π), f (circleVec θ)`. -/
theorem setIntegral_unitCircle_zero_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ∂μHE[1] =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleVec θ) := by
  rw [setIntegral_unitCircle]
  have hper : Function.Periodic (fun θ ↦ f (circleVec θ)) (2 * Real.pi) :=
    periodic_circleVec.comp f
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift

/-- For a finite family of pairwise-disjoint circular arcs `circleArc (α i) (β i)` (`i ∈ s`) with
`0 ≤ α i ≤ π`, the one-dimensional Euclidean Hausdorff measure of their union is
`∑ i ∈ s, ENNReal.ofReal (2 * α i)`. -/
theorem euclideanHausdorffMeasure_biUnion_circleArc {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (hα0 : ∀ i ∈ s, 0 ≤ α i) (hαπ : ∀ i ∈ s, α i ≤ Real.pi)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ circleArc (α i) (β i)) :
    μHE[1] (⋃ i ∈ s, circleArc (α i) (β i)) = ∑ i ∈ s, ENNReal.ofReal (2 * α i) := by
  rw [measure_biUnion_finset hdisj (fun i _ ↦ measurableSet_circleArc (α i) (β i))]
  exact Finset.sum_congr rfl fun i hi ↦ euclideanHausdorffMeasure_circleArc (hα0 i hi) (hαπ i hi)
    (β i)

/-- For a finite family of pairwise-disjoint circular arcs `circleArc (α i) (β i)` (`i ∈ s`) with
`0 ≤ α i ≤ π`, the real-valued one-dimensional Euclidean Hausdorff measure of their union is
`∑ i ∈ s, 2 * α i`. -/
theorem euclideanHausdorffMeasure_real_biUnion_circleArc {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (hα0 : ∀ i ∈ s, 0 ≤ α i) (hαπ : ∀ i ∈ s, α i ≤ Real.pi)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ circleArc (α i) (β i)) :
    (μHE[1] (⋃ i ∈ s, circleArc (α i) (β i))).toReal = ∑ i ∈ s, 2 * α i := by
  rw [euclideanHausdorffMeasure_biUnion_circleArc s α β hα0 hαπ hdisj,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i hi ↦
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (hα0 i hi))

/-- For a finite family of pairwise-disjoint circular arcs `circleArc (α i) (β i)` (`i ∈ s`) with
`0 ≤ α i ≤ π` and any `f : EuclideanSpace ℝ (Fin 2) → E` integrable on each arc, the Bochner
integral of `f` over the union equals the sum of the parameter integrals
`∑ i ∈ s, ∫ θ in (-α i + β i)..(α i + β i), f (circleVec θ)`. -/
theorem setIntegral_biUnion_circleArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (α β : ι → ℝ) (hα0 : ∀ i ∈ s, 0 ≤ α i)
    (hαπ : ∀ i ∈ s, α i ≤ Real.pi)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ circleArc (α i) (β i))
    {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : ∀ i ∈ s, IntegrableOn f (circleArc (α i) (β i)) μHE[1]) :
    ∫ x in ⋃ i ∈ s, circleArc (α i) (β i), f x ∂μHE[1] =
      ∑ i ∈ s, ∫ θ in (-α i + β i)..(α i + β i), f (circleVec θ) := by
  rw [integral_biUnion_finset s (fun i _ ↦ measurableSet_circleArc (α i) (β i)) hdisj hf]
  exact Finset.sum_congr rfl fun i hi ↦ setIntegral_circleArc (hα0 i hi) (hαπ i hi) (β i) f

/-- Positive concrete witness: the open semicircle `circleArc (π / 2) 0` has one-dimensional
Euclidean Hausdorff measure `π`. -/
theorem euclideanHausdorffMeasure_real_semicircle :
    (μHE[1] (circleArc (Real.pi / 2) 0)).toReal = Real.pi := by
  rw [euclideanHausdorffMeasure_real_circleArc (by positivity) (by linarith [Real.pi_pos]) 0]
  ring

/-- Hypothesis-sharpness witness: for `α = 2π > π`, the open arc `circleArc (2π) 0` wraps around
the entire unit circle, so its Hausdorff measure is `2π` rather than `2 * (2π) = 4π`. -/
theorem euclideanHausdorffMeasure_circleArc_two_pi_ne :
    μHE[1] (circleArc (2 * Real.pi) 0) ≠ ENNReal.ofReal (2 * (2 * Real.pi)) := by
  rw [circleArc_eq_sphere_of_pi_lt (by linarith [Real.pi_pos]) 0,
    euclideanHausdorffMeasure_unitCircle]
  intro h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith [Real.pi_pos]

end PaperLib.MeasureTheory
