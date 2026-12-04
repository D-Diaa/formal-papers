module

public import PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.WeakGradient
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Star-Ball-Convex Polygonal Elements, Sobolev Seminorms, and Averaged Taylor Polynomials

This module develops star-ball-convex polygonal element geometry, higher-order Sobolev seminorms on
polygonal interiors, and ball-averaged Taylor polynomials on `EuclideanSpace ℝ (Fin 2)`:

1. **Star-ball-convex polygonal elements**:
   `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.PolygonalElement.openInterior`
   and `IsStarBallConvex` (`B(x₀, ρ h_T) ⊆ T° ⊆ B(x₀, h_T)` with star-convexity of `T°` from every
   point of the inscribed ball), together with `IsStarBallConvex.of_convex` and diameter bounds.
2. **Higher-order Sobolev seminorms**: `sobolevTopSeminormSq` on
   `TauCeti.Wkp volume T.openInterior 2 (m + 1)` and `sobolevSeminormSqOfContDiff` for classical
   `C^{m+1}` functions, bridged via `sobolevTopSeminormSq_eq_sobolevSeminormSqOfContDiff`.
3. **Ball-averaged Taylor polynomial**: `avgTaylorPoly x₀ hT ρ m f` of degree `m`, membership
   `avgTaylorPoly_mem_polyFunSubmodule`, and directional derivative commute
   `fderiv_avgTaylorPoly_eq`.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.PolygonalElement.openInterior`,
  `IsStarBallConvex`, `sobolevTopSeminormSq`, `sobolevSeminormSqOfContDiff`,
  `sobolevTopSeminormSq_eq_sobolevSeminormSqOfContDiff`, `avgTaylorPoly`,
  `avgTaylorPoly_mem_polyFunSubmodule`, `fderiv_avgTaylorPoly_eq`.
-/

public section

noncomputable section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. Star-Ball-Convex Polygonal Elements -/

namespace PolygonalElement

variable {N : ℕ}

/-- Open polygonal interior `T°` packaged as `TopologicalSpace.Opens Vec2`. -/
@[expose] def openInterior (T : PolygonalElement N) : Opens Vec2 :=
  ⟨T.interiorSet, T.isOpen_interiorSet⟩

theorem openInterior_def (T : PolygonalElement N) :
    T.openInterior = ⟨T.interiorSet, T.isOpen_interiorSet⟩ := rfl

@[simp, grind =]
theorem coe_openInterior (T : PolygonalElement N) :
    (T.openInterior : Set Vec2) = T.interiorSet := rfl

end PolygonalElement

/-- Star-ball convexity (Brenner–Scott chunkiness condition) of a polygonal element `T` with
center `x₀`, diameter scale `hT > 0`, and shape parameter `ρ ∈ (0, 1]`: `T` is star-ball regular
and `T.interiorSet` is star-shaped with respect to every point `y ∈ Metric.ball x₀ (ρ * hT)`. -/
structure IsStarBallConvex {N : ℕ} (T : PolygonalElement N) (x₀ : Vec2) (hT ρ : ℝ) : Prop
    extends IsStarBallRegular T x₀ hT ρ where
  /-- Every segment from a point in the inscribed ball `B(x₀, ρ hT)` to a point in `T°` stays
  inside `T°`. -/
  star_convex : ∀ x ∈ T.interiorSet, ∀ y ∈ Metric.ball x₀ (ρ * hT),
    segment ℝ y x ⊆ T.interiorSet

section StarBallConvexAPI

variable {N : ℕ}

/-- Every star-ball-regular polygonal element has nonempty open interior. -/
theorem IsStarBallRegular.interiorSet_nonempty {T : PolygonalElement N} {x₀ : Vec2} {hT ρ : ℝ}
    (hreg : IsStarBallRegular T x₀ hT ρ) : T.interiorSet.Nonempty :=
  ⟨x₀, hreg.ball_subset (Metric.mem_ball_self (mul_pos hreg.ρ_pos hreg.hT_pos))⟩

/-- Every star-ball-convex polygonal element has nonempty open interior. -/
theorem IsStarBallConvex.interiorSet_nonempty {T : PolygonalElement N} {x₀ : Vec2} {hT ρ : ℝ}
    (hconv : IsStarBallConvex T x₀ hT ρ) : T.interiorSet.Nonempty :=
  hconv.toIsStarBallRegular.interiorSet_nonempty

/-- Any convex star-ball-regular polygonal element is star-ball convex. -/
theorem IsStarBallConvex.of_convex {T : PolygonalElement N} {x₀ : Vec2} {hT ρ : ℝ}
    (hreg : IsStarBallRegular T x₀ hT ρ) (hcx : Convex ℝ T.interiorSet) :
    IsStarBallConvex T x₀ hT ρ where
  toIsStarBallRegular := hreg
  star_convex _ hx _ hy := hcx.segment_subset (hreg.ball_subset hy) hx

/-- Distance bound `‖x - y‖ < 2 * hT` between `x ∈ T°` and `y ∈ B(x₀, ρ hT)`. -/
theorem IsStarBallConvex.norm_sub_lt_two_mul {T : PolygonalElement N} {x₀ : Vec2} {hT ρ : ℝ}
    (hconv : IsStarBallConvex T x₀ hT ρ) {x y : Vec2} (hx : x ∈ T.interiorSet)
    (hy : y ∈ Metric.ball x₀ (ρ * hT)) :
    ‖x - y‖ < 2 * hT := by
  have hx0 : ‖x - x₀‖ < hT := by simpa [dist_eq_norm] using hconv.subset_ball hx
  have hy0 : ‖y - x₀‖ < ρ * hT := by simpa [dist_eq_norm] using hy
  have hρhT : ρ * hT ≤ hT := mul_le_of_le_one_left hconv.hT_pos.le hconv.ρ_le_one
  calc ‖x - y‖
    _ = ‖(x - x₀) - (y - x₀)‖ := by congr 1; abel
    _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
    _ < hT + ρ * hT := add_lt_add hx0 hy0
    _ ≤ hT + hT := by linarith
    _ = 2 * hT := by ring

end StarBallConvexAPI

/-! ### 2. Higher-Order Sobolev Seminorms on Polygonal Interiors -/

section SobolevSeminorm

variable {N : ℕ}

/-- Top-order squared Sobolev seminorm `|u|_{H^{m+1}(T°)}^2 = ∫_{T°} ‖D^{m+1} u‖^2` on
`TauCeti.Wkp volume T.openInterior 2 (m + 1)`. -/
@[expose] def sobolevTopSeminormSq (T : PolygonalElement N) (m : ℕ)
    (u : TauCeti.Wkp volume T.openInterior 2 (m + 1)) : ℝ :=
  ∫ x in T.interiorSet, ‖TauCeti.Wkp.iteratedGradient m u x‖ ^ 2

theorem sobolevTopSeminormSq_def (T : PolygonalElement N) (m : ℕ)
    (u : TauCeti.Wkp volume T.openInterior 2 (m + 1)) :
    sobolevTopSeminormSq T m u =
      ∫ x in T.interiorSet, ‖TauCeti.Wkp.iteratedGradient m u x‖ ^ 2 := rfl

theorem sobolevTopSeminormSq_nonneg (T : PolygonalElement N) (m : ℕ)
    (u : TauCeti.Wkp volume T.openInterior 2 (m + 1)) :
    0 ≤ sobolevTopSeminormSq T m u := by
  rw [sobolevTopSeminormSq_def]
  exact setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _

/-- Identity `sobolevTopSeminormSq T m u = ‖TauCeti.Wkp.iteratedGradient m u‖ ^ 2`. -/
theorem sobolevTopSeminormSq_eq_norm_sq (T : PolygonalElement N) (m : ℕ)
    (u : TauCeti.Wkp volume T.openInterior 2 (m + 1)) :
    sobolevTopSeminormSq T m u = ‖TauCeti.Wkp.iteratedGradient m u‖ ^ 2 := by
  rw [sobolevTopSeminormSq_def, ← PolygonalElement.coe_openInterior]
  exact MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient m u)

/-- Classical top-order squared Sobolev seminorm `∫_{T°} ‖D^{m+1} u(x)‖^2 dx` for a scalar
function `u : Vec2 → ℝ`. -/
@[expose] def sobolevSeminormSqOfContDiff (T : PolygonalElement N) (m : ℕ) (u : Vec2 → ℝ) : ℝ :=
  ∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2

theorem sobolevSeminormSqOfContDiff_def (T : PolygonalElement N) (m : ℕ) (u : Vec2 → ℝ) :
    sobolevSeminormSqOfContDiff T m u =
      ∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2 := rfl

theorem sobolevSeminormSqOfContDiff_nonneg (T : PolygonalElement N) (m : ℕ) (u : Vec2 → ℝ) :
    0 ≤ sobolevSeminormSqOfContDiff T m u := by
  rw [sobolevSeminormSqOfContDiff_def]
  exact setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _

/-- Agreement of the weak and classical top-order squared seminorms when `u` is represented a.e.
on `T°` by a `C^{m+1}(T°)` function `f`. -/
theorem sobolevTopSeminormSq_eq_sobolevSeminormSqOfContDiff (T : PolygonalElement N) (m : ℕ)
    (u : TauCeti.Wkp volume T.openInterior 2 (m + 1)) {f : Vec2 → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f T.interiorSet)
    (hu : (TauCeti.Wkp.value (m + 1) u : Vec2 → ℝ) =ᵐ[volume.restrict T.interiorSet] f) :
    sobolevTopSeminormSq T m u = sobolevSeminormSqOfContDiff T m f := by
  rw [sobolevTopSeminormSq_def, sobolevSeminormSqOfContDiff_def]
  have hae := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume)
    (Omega := T.openInterior) m u hf hu
  refine setIntegral_congr_ae T.isOpen_interiorSet.measurableSet ?_
  filter_upwards [(ae_restrict_iff' T.isOpen_interiorSet.measurableSet).mp hae] with x hx hgrad
  rw [hx hgrad, TauCeti.norm_iteratedGradientChain]

end SobolevSeminorm

/-! ### 3. Shared Measure-Theoretic Helpers on Polygonal Interiors -/

section MeasureHelpers

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma finiteMeasure_interiorSet {N : ℕ} (T : PolygonalElement N) :
    IsFiniteMeasure (volume.restrict T.interiorSet) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact T.isBounded_interiorSet.measure_lt_top⟩

private lemma memLp_two_of_continuous {N : ℕ} (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict T.interiorSet) := by
  have _ := finiteMeasure_interiorSet T
  obtain ⟨M, hM⟩ := T.isBounded_interiorSet.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem T.isOpen_interiorSet.measurableSet fun x hx ↦
      hM x (subset_closure hx))

private lemma memLp_two_vec_of_continuous {N : ℕ} (T : PolygonalElement N) {f : Vec2 → Vec2}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict T.interiorSet) := by
  have _ := finiteMeasure_interiorSet T
  obtain ⟨M, hM⟩ := T.isBounded_interiorSet.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem T.isOpen_interiorSet.measurableSet fun x hx ↦
      hM x (subset_closure hx))

private lemma integrableOn_sq_of_continuous {N : ℕ} (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) :
    IntegrableOn (fun x ↦ f x ^ 2) T.interiorSet volume :=
  ((hf.pow 2).continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
    |>.mono_set subset_closure)

private lemma integrableOn_vec_sq_of_continuous {N : ℕ} (T : PolygonalElement N)
    {f : Vec2 → Vec2} (hf : Continuous f) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) T.interiorSet volume :=
  (((hf.norm).pow 2).continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
    |>.mono_set subset_closure)

private lemma integrableOn_fderiv_norm_sq {N : ℕ} (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : ContDiff ℝ 1 f) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) T.interiorSet volume :=
  (((hf.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
    T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure)

private lemma integrableOn_iteratedFDeriv_norm_sq {N : ℕ} (T : PolygonalElement N) {k : ℕ}
    {f : Vec2 → ℝ} (hf : ContDiff ℝ k f) :
    IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ k f x‖ ^ 2) T.interiorSet volume :=
  (((hf.continuous_iteratedFDeriv le_rfl).norm.pow 2).continuousOn.integrableOn_compact
    T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure)

private lemma contDiff_memLp_iteratedFDeriv {N : ℕ} (T : PolygonalElement N) {m : ℕ}
    {u : Vec2 → ℝ} (hu : ContDiff ℝ (m + 1) u) :
    ∀ j ≤ m + 1, MemLp (iteratedFDeriv ℝ j u) 2 (volume.restrict T.interiorSet) := by
  intro j hj
  have _ := finiteMeasure_interiorSet T
  have hc : Continuous (iteratedFDeriv ℝ j u) :=
    hu.continuous_iteratedFDeriv (by exact_mod_cast hj)
  obtain ⟨M, hM⟩ := T.isBounded_interiorSet.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M
    (ae_restrict_of_forall_mem T.isOpen_interiorSet.measurableSet fun x hx ↦
      hM x (subset_closure hx))

private lemma setIntegral_sq_add_le {N : ℕ} (T : PolygonalElement N) {f g : Vec2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in T.interiorSet, (f x + g x) ^ 2) ≤
      2 * (∫ x in T.interiorSet, f x ^ 2) + 2 * (∫ x in T.interiorSet, g x ^ 2) := by
  have h1 : IntegrableOn (fun x ↦ 2 * f x ^ 2) T.interiorSet volume :=
    (integrableOn_sq_of_continuous T hf).const_mul 2
  have h2 : IntegrableOn (fun x ↦ 2 * g x ^ 2) T.interiorSet volume :=
    (integrableOn_sq_of_continuous T hg).const_mul 2
  calc ∫ x in T.interiorSet, (f x + g x) ^ 2
    _ ≤ ∫ x in T.interiorSet, (2 * f x ^ 2 + 2 * g x ^ 2) :=
        setIntegral_mono_on (integrableOn_sq_of_continuous T (hf.add hg)) (h1.add h2)
          T.isOpen_interiorSet.measurableSet fun x _ ↦ by nlinarith [sq_nonneg (f x - g x)]
    _ = 2 * (∫ x in T.interiorSet, f x ^ 2) + 2 * (∫ x in T.interiorSet, g x ^ 2) := by
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

private lemma setIntegral_vec_sq_add_le {N : ℕ} (T : PolygonalElement N) {f g : Vec2 → Vec2}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in T.interiorSet, ‖f x + g x‖ ^ 2) ≤
      2 * (∫ x in T.interiorSet, ‖f x‖ ^ 2) + 2 * (∫ x in T.interiorSet, ‖g x‖ ^ 2) := by
  have h1 : IntegrableOn (fun x ↦ 2 * ‖f x‖ ^ 2) T.interiorSet volume :=
    (integrableOn_vec_sq_of_continuous T hf).const_mul 2
  have h2 : IntegrableOn (fun x ↦ 2 * ‖g x‖ ^ 2) T.interiorSet volume :=
    (integrableOn_vec_sq_of_continuous T hg).const_mul 2
  calc ∫ x in T.interiorSet, ‖f x + g x‖ ^ 2
    _ ≤ ∫ x in T.interiorSet, (2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2) :=
        setIntegral_mono_on (integrableOn_vec_sq_of_continuous T (hf.add hg)) (h1.add h2)
          T.isOpen_interiorSet.measurableSet fun x _ ↦ by
            have hsq : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
            nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
    _ = 2 * (∫ x in T.interiorSet, ‖f x‖ ^ 2) + 2 * (∫ x in T.interiorSet, ‖g x‖ ^ 2) := by
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

end MeasureHelpers

/-! ### 4. Ball-Averaged Taylor Polynomial and Dupont–Scott Error Estimates -/

section AveragedTaylor

/-- For a star-ball-convex element `T`, every convex combination `(1 - t) • y + t • x` with
`t ∈ [0, 1]`, `y ∈ Metric.ball x₀ (ρ * hT)`, and `x ∈ T.interiorSet` lies in `T.interiorSet`. -/
theorem IsStarBallConvex.mem_interiorSet_segment {N : ℕ} {T : PolygonalElement N}
    {x₀ : Vec2} {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ) {x y : Vec2}
    (hx : x ∈ T.interiorSet) (hy : y ∈ Metric.ball x₀ (ρ * hT)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    y + t • (x - y) ∈ T.interiorSet :=
  hconv.star_convex x hx y hy
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩

private def coordBasisVec (a : Fin 2) : Vec2 :=
  EuclideanSpace.single a 1

private lemma norm_coordBasisVec_le_one (a : Fin 2) : ‖coordBasisVec a‖ ≤ 1 := by
  simp [coordBasisVec]

private lemma vec2_eq_sum_coordBasisVec (w : Vec2) :
    w = ∑ a : Fin 2, w a • coordBasisVec a := by
  ext i
  fin_cases i <;> simp [coordBasisVec]

private lemma continuous_vec2_of_coords {ψ : Vec2 → Vec2}
    (h0 : Continuous fun x ↦ ψ x 0) (h1 : Continuous fun x ↦ ψ x 1) :
    Continuous ψ := by
  have heq : ψ = fun x ↦ (ψ x 0) • coordBasisVec 0 + (ψ x 1) • coordBasisVec 1 := by
    ext x i; fin_cases i <;> simp [coordBasisVec]
  rw [heq]
  exact (h0.smul continuous_const).add (h1.smul continuous_const)

private lemma continuousMultilinearMap_apply_const_eq_sum {k : ℕ}
    (M : Vec2 [×k]→L[ℝ] ℝ) (w : Vec2) :
    M (fun _ ↦ w) =
      ∑ α : Fin k → Fin 2,
        M (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, w (α j) := by
  have hw : (fun _ : Fin k ↦ w) = fun _ ↦ ∑ a : Fin 2, w a • coordBasisVec a :=
    funext fun _ ↦ vec2_eq_sum_coordBasisVec w
  rw [hw]
  change M.toMultilinearMap (fun _ ↦ ∑ a : Fin 2, w a • coordBasisVec a) = _
  rw [MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

private lemma prod_sub_eq_sum_powerset {k : ℕ} (α : Fin k → Fin 2) (x y : Vec2) :
    (∏ j : Fin k, (x (α j) - y (α j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Finset.univ \ S, (-y (α j))) * (∏ j ∈ S, x (α j)) := by
  simp_rw [sub_eq_add_neg, add_comm (x _)]
  rw [Finset.prod_add]
  refine Finset.sum_bijective (fun S : Finset (Fin k) ↦ Finset.univ \ S)
    ⟨fun S₁ S₂ h ↦ by simpa using congrArg (fun T ↦ Finset.univ \ T) h,
     fun S ↦ ⟨Finset.univ \ S, by simp⟩⟩
    (fun S ↦ by simp) (fun S _ ↦ ?_)
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]

private lemma prod_coord_mem_polyFunSubmodule {k m : ℕ} (hkm : k ≤ m) (α : Fin k → Fin 2)
    (S : Finset (Fin k)) :
    (fun x : Vec2 ↦ ∏ j ∈ S, x (α j)) ∈ Module.polyFunSubmodule Vec2 m := by
  let P : MvPolynomial (Fin 2) ℝ := ∏ j ∈ S, MvPolynomial.X (α j)
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨P, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    have hdeg : ∀ I : Finset (Fin k),
        (∏ j ∈ I, (MvPolynomial.X (α j) : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ I.card := by
      classical
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | @insert a I ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          calc (MvPolynomial.X (α a) *
                ∏ j ∈ I, (MvPolynomial.X (α j) : MvPolynomial (Fin 2) ℝ)).totalDegree
            _ ≤ (MvPolynomial.X (α a) : MvPolynomial (Fin 2) ℝ).totalDegree +
                  (∏ j ∈ I, (MvPolynomial.X (α j) : MvPolynomial (Fin 2) ℝ)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ ≤ 1 + I.card := Nat.add_le_add (by simp) ih
            _ = I.card + 1 := Nat.add_comm 1 _
    exact (hdeg S).trans (((Finset.card_le_univ S).trans_eq (Fintype.card_fin k)).trans hkm)
  · simp only [P, map_prod, MvPolynomial.eval_X]

/-- Ball-averaged Taylor polynomial `Q^m f(x)` of degree `m` over `Metric.ball x₀ (ρ * hT)`. -/
@[expose] def avgTaylorPoly (x₀ : Vec2) (hT ρ : ℝ) (m : ℕ) (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (volume.real (Metric.ball x₀ (ρ * hT)))⁻¹ *
    ∫ y in Metric.ball x₀ (ρ * hT),
      ∑ k ∈ Finset.range (m + 1),
        (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y)

theorem avgTaylorPoly_def (x₀ : Vec2) (hT ρ : ℝ) (m : ℕ) (f : Vec2 → ℝ) (x : Vec2) :
    avgTaylorPoly x₀ hT ρ m f x =
      (volume.real (Metric.ball x₀ (ρ * hT)))⁻¹ *
        ∫ y in Metric.ball x₀ (ρ * hT),
          ∑ k ∈ Finset.range (m + 1),
            (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y) :=
  rfl

/-- The ball-averaged Taylor polynomial `avgTaylorPoly x₀ hT ρ m f` belongs to
`Module.polyFunSubmodule Vec2 m` whenever the derivatives of `f` through order `m` are
integrable on `Metric.ball x₀ (ρ * hT)`. -/
theorem avgTaylorPoly_mem_polyFunSubmodule {x₀ : Vec2} {hT ρ : ℝ} (m : ℕ) {f : Vec2 → ℝ}
    (hf_int : ∀ j ≤ m, IntegrableOn (iteratedFDeriv ℝ j f) (Metric.ball x₀ (ρ * hT)) volume) :
    avgTaylorPoly x₀ hT ρ m f ∈ Module.polyFunSubmodule Vec2 m := by
  let B := Metric.ball x₀ (ρ * hT)
  let c : ∀ k : ℕ, (Fin k → Fin 2) → Finset (Fin k) → ℝ := fun k α S ↦
    (volume.real B)⁻¹ * (Nat.factorial k : ℝ)⁻¹ *
      ∫ y in B, iteratedFDeriv ℝ k f y (fun j ↦ coordBasisVec (α j)) *
        ∏ j ∈ Finset.univ \ S, (-y (α j))
  let q : Vec2 → ℝ := ∑ k ∈ Finset.range (m + 1), ∑ α : Fin k → Fin 2,
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      c k α S • (fun x : Vec2 ↦ ∏ j ∈ S, x (α j))
  have hq_mem : q ∈ Module.polyFunSubmodule Vec2 m :=
    Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun α _ ↦
      Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _
        (prod_coord_mem_polyFunSubmodule (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) α S)
  have hterm_int : ∀ (k : ℕ) (_hk : k ≤ m) (α : Fin k → Fin 2) (S : Finset (Fin k)),
      IntegrableOn (fun y ↦ iteratedFDeriv ℝ k f y (fun j ↦ coordBasisVec (α j)) *
        ∏ j ∈ Finset.univ \ S, (-y (α j))) B volume := by
    intro k hk α S
    have hk_int : Integrable (iteratedFDeriv ℝ k f) (volume.restrict B) := hf_int k hk
    have hM : Integrable (fun y ↦ iteratedFDeriv ℝ k f y (fun j ↦ coordBasisVec (α j)))
        (volume.restrict B) :=
      ContinuousLinearMap.integrable_comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Vec2) ℝ
          (fun j ↦ coordBasisVec (α j))) hk_int
    have hcont : Continuous fun y : Vec2 ↦ ∏ j ∈ Finset.univ \ S, (-y (α j)) := by
      continuity
    obtain ⟨Mc, hMc⟩ := (isCompact_closedBall x₀ |ρ * hT|).exists_bound_of_continuousOn
      hcont.continuousOn
    refine (hM.bdd_mul (c := Mc) hcont.aestronglyMeasurable ?_).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy_cb : y ∈ Metric.closedBall x₀ |ρ * hT| := by
      rw [Metric.mem_closedBall]; exact (Metric.mem_ball.mp hy).le.trans (le_abs_self _)
    simpa using hMc y hy_cb
  have hq_eq : avgTaylorPoly x₀ hT ρ m f = q := by
    ext x
    rw [avgTaylorPoly_def]
    have hpt : ∀ y : Vec2,
        (∑ k ∈ Finset.range (m + 1),
          (Nat.factorial k : ℝ)⁻¹ * iteratedFDeriv ℝ k f y (fun _ ↦ x - y)) =
        ∑ k ∈ Finset.range (m + 1), ∑ α : Fin k → Fin 2,
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            ((Nat.factorial k : ℝ)⁻¹ *
              (iteratedFDeriv ℝ k f y (fun j ↦ coordBasisVec (α j)) *
                ∏ j ∈ Finset.univ \ S, (-y (α j)))) *
            (∏ j ∈ S, x (α j)) := by
      intro y
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [continuousMultilinearMap_apply_const_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp_rw [PiLp.sub_apply]
      rw [prod_sub_eq_sum_powerset, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun α _ ↦
      integrable_finsetSum _ fun S _ ↦
        ((hterm_int k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) α S).const_mul _).mul_const _,
      Finset.mul_sum]
    simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun S _ ↦
      ((hterm_int k hk_le α S).const_mul _).mul_const _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finsetSum _ fun S _ ↦
      ((hterm_int k hk_le α S).const_mul _).mul_const _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [c]; ring
  rwa [hq_eq]

/-! #### Directional Derivative of `avgTaylorPoly` -/

private lemma hasFDerivAt_continuousMultilinearMap_sub {k : ℕ} (M : Vec2 [×k]→L[ℝ] ℝ)
    (y x : Vec2) :
    HasFDerivAt (fun z : Vec2 ↦ M (fun _ : Fin k ↦ z - y))
      (∑ j : Fin k, M.toContinuousLinearMap (fun _ : Fin k ↦ x - y) j) x := by
  have hsub : HasFDerivAt (fun z : Vec2 ↦ z - y) (ContinuousLinearMap.id ℝ Vec2) x :=
    (hasFDerivAt_id x).sub_const y
  have hvec : HasFDerivAt (fun z : Vec2 ↦ fun _ : Fin k ↦ z - y)
      (ContinuousLinearMap.pi fun _ : Fin k ↦ ContinuousLinearMap.id ℝ Vec2) x :=
    hasFDerivAt_pi.mpr fun _ ↦ hsub
  refine ((M.hasFDerivAt (x := fun _ : Fin k ↦ x - y)).comp x hvec).congr_fderiv ?_
  ext v
  simp [ContinuousMultilinearMap.linearDeriv_apply]

private lemma iteratedFDeriv_eq_of_eventuallyEq {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : E} (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F},
      f =ᶠ[𝓝 y] g → iteratedFDeriv ℝ k f y = iteratedFDeriv ℝ k g y := by
  induction k with
  | zero =>
      intro F _ _ f g hfg
      ext; simp [iteratedFDeriv_zero_apply, Filter.Eventually.self_of_nhds hfg]
  | succ k ih =>
      intro F _ _ f g hfg
      have hfderiv : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := by
        obtain ⟨s, hs_sub, hs_open, hy_s⟩ := eventually_nhds_iff.mp hfg
        refine eventually_nhds_iff.mpr ⟨s, fun z hz ↦ ?_, hs_open, hy_s⟩
        exact Filter.EventuallyEq.fderiv_eq (eventually_nhds_iff.mpr ⟨s, hs_sub, hs_open, hz⟩)
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply]
      congr 1; exact ih hfderiv

private lemma fderiv_iteratedFDeriv_sub_symm {k : ℕ} {f : Vec2 → ℝ} {y : Vec2}
    (hf : ContDiffAt ℝ (k + 1) f y) (x v : Vec2) :
    fderiv ℝ (fun z : Vec2 ↦ iteratedFDeriv ℝ (k + 1) f y (fun _ ↦ z - y)) x v =
      (k + 1 : ℝ) * iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w v) y (fun _ ↦ x - y) := by
  rw [(hasFDerivAt_continuousMultilinearMap_sub (iteratedFDeriv ℝ (k + 1) f y) y x).fderiv,
    FunLike.coe_sum, Finset.sum_apply]
  simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have hterm : ∀ j : Fin (k + 1),
      iteratedFDeriv ℝ (k + 1) f y (Function.update (fun _ ↦ x - y) j v) =
      iteratedFDeriv ℝ k (fun w ↦ fderiv ℝ f w v) y (fun _ ↦ x - y) := by
    induction k generalizing f with
    | zero =>
        intro j
        rcases j with ⟨_ | _, hj⟩
        · have hupd : Function.update (fun _ : Fin 1 ↦ x - y) ⟨0, hj⟩ v = fun _ ↦ v := by
            funext i; fin_cases i; rfl
          rw [hupd, iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply]
        · omega
    | succ k ih =>
        intro j
        refine Fin.lastCases ?_ ?_ j
        · have hupd : Function.update (fun _ : Fin (k + 2) ↦ x - y) (Fin.last (k + 1)) v =
              Fin.snoc (fun _ : Fin (k + 1) ↦ x - y) v := by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp
          rw [hupd, iteratedFDeriv_succ_apply_right]
          simp only [Fin.init_snoc, Fin.snoc_last]
          have hfun : (fun w ↦ fderiv ℝ f w v) =
              (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ f) := rfl
          have hle1 : ((k + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (k + 1 + 1 : ℕ) := by
            exact_mod_cast (by omega : k + 1 + 1 ≤ k + 1 + 1)
          have hle2 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (k + 1 : ℕ) := le_rfl
          rw [hfun, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
            (hf.fderiv_right hle1) hle2]
          rfl
        · intro i
          have hupd : Function.update (fun _ : Fin (k + 2) ↦ x - y) i.castSucc v =
              Fin.snoc (Function.update (fun _ : Fin (k + 1) ↦ x - y) i v) (x - y) := by
            funext r
            refine Fin.lastCases ?_ ?_ r
            · rw [Fin.snoc_last, Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last i))]
            · intro r'
              rw [Fin.snoc_castSucc]
              by_cases hir : r' = i
              · subst hir; simp
              · rw [Function.update_of_ne (Fin.castSucc_inj.ne.mpr hir),
                  Function.update_of_ne hir]
          rw [hupd, iteratedFDeriv_succ_apply_right]
          simp only [Fin.init_snoc, Fin.snoc_last]
          have hfunw : (fun w ↦ fderiv ℝ f w (x - y)) =
              (ContinuousLinearMap.apply ℝ ℝ (x - y)) ∘ (fderiv ℝ f) := rfl
          have hle1 : ((k + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (k + 1 + 1 : ℕ) := by
            exact_mod_cast (by omega : k + 1 + 1 ≤ k + 1 + 1)
          have hle2 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (k + 1 : ℕ) := le_rfl
          have hfw_cd : ContDiffAt ℝ (k + 1) (fun w ↦ fderiv ℝ f w (x - y)) y :=
            (ContinuousLinearMap.apply ℝ ℝ (x - y)).contDiff.contDiffAt.comp y
              (hf.fderiv_right hle1)
          have hstep := ih hfw_cd i
          rw [hfunw] at hstep
          have hcompw := congrArg (fun M ↦ M (Function.update (fun _ ↦ x - y) i v))
            ((ContinuousLinearMap.apply ℝ ℝ (x - y)).iteratedFDeriv_comp_left
              (hf.fderiv_right hle1) hle2)
          rw [hcompw] at hstep
          refine hstep.trans ?_
          have hev_cd : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f z :=
            (hf.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))).eventually (by norm_num)
          have hev_eq : (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ f u (x - y)) w v) =ᶠ[𝓝 y]
              fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ f u v) w (x - y) := by
            filter_upwards [hev_cd] with z hz
            have hder : ∀ w : Vec2, fderiv ℝ (fun u ↦ fderiv ℝ f u w) z =
                (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) z) := fun w ↦
              (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt).comp z
                ((hz.fderiv_right (by exact_mod_cast (by omega : 1 + 1 ≤ 2))).differentiableAt
                  one_ne_zero).hasFDerivAt).fderiv
            rw [hder (x - y), hder v]
            exact (hz.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq v (x - y)
          rw [← hfunw, iteratedFDeriv_eq_of_eventuallyEq k hev_eq, iteratedFDeriv_succ_apply_right]
          have hfv_cd : ContDiffAt ℝ (k + 1) (fun w ↦ fderiv ℝ f w v) y :=
            (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp y (hf.fderiv_right hle1)
          have hcomp_xy : (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ f u v) w (x - y)) =
              (ContinuousLinearMap.apply ℝ ℝ (x - y)) ∘ (fderiv ℝ (fun u ↦ fderiv ℝ f u v)) := rfl
          rw [hcomp_xy, (ContinuousLinearMap.apply ℝ ℝ (x - y)).iteratedFDeriv_comp_left
            (hfv_cd.fderiv_right (le_rfl : ((k : ℕ) : WithTop ℕ∞) + 1 ≤ k + 1))
            (le_rfl : ((k : ℕ) : WithTop ℕ∞) ≤ k)]
          rfl
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

private lemma continuous_cmm_apply_sub (k : ℕ) (x : Vec2) :
    Continuous fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ p.1 (fun _ ↦ x - p.2) := by
  have heq : (fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ p.1 (fun _ ↦ x - p.2)) =
      fun p ↦ ∑ α : Fin k → Fin 2,
        p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j) := by
    ext p; exact continuousMultilinearMap_apply_const_eq_sum p.1 (x - p.2)
  have hsum_eq : (fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦
      ∑ α : Fin k → Fin 2, p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j)) =
      ∑ α : Fin k → Fin 2, fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦
        p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j) := by
    ext p; simp
  rw [heq, hsum_eq]
  refine Finset.sum_induction
    (fun α : Fin k → Fin 2 ↦ fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦
      p.1 (fun j ↦ coordBasisVec (α j)) * ∏ j : Fin k, (x - p.2) (α j))
    (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb) continuous_const fun α _ ↦ ?_
  have h1 : Continuous fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ p.1 (fun j ↦ coordBasisVec (α j)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Vec2) ℝ
      (fun j ↦ coordBasisVec (α j))).continuous.comp continuous_fst
  have h2 : Continuous fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ ∏ j : Fin k, (x - p.2) (α j) := by
    have hpeq : (fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ ∏ j : Fin k, (x - p.2) (α j)) =
        ∏ j : Fin k, fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ (x - p.2) (α j) := by ext p; simp
    rw [hpeq]
    refine Finset.prod_induction
      (fun j : Fin k ↦ fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ (x - p.2) (α j))
      (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun j _ ↦ ?_
    have hc : (fun p : (Vec2 [×k]→L[ℝ] ℝ) × Vec2 ↦ (x - p.2) (α j)) =
        fun p ↦ x (α j) - EuclideanSpace.proj (𝕜 := ℝ) (α j) p.2 := funext fun _ ↦ rfl
    rw [hc]
    exact continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (α j)).continuous.comp continuous_snd)
  exact h1.mul h2

/-- Directional derivative identity `D_x (Q^{k+1} f)(x)(v) = Q^k (D f(·)(v))(x)`. -/
theorem fderiv_avgTaylorPoly_eq {x₀ : Vec2} {hT ρ : ℝ} (k : ℕ) {f : Vec2 → ℝ}
    (hf_int : ∀ j ≤ k + 1, IntegrableOn (iteratedFDeriv ℝ j f) (Metric.ball x₀ (ρ * hT)) volume)
    (hf_cd : ∀ y ∈ Metric.ball x₀ (ρ * hT), ContDiffAt ℝ (k + 1) f y) (x v : Vec2) :
    fderiv ℝ (avgTaylorPoly x₀ hT ρ (k + 1) f) x v =
      avgTaylorPoly x₀ hT ρ k (fun w ↦ fderiv ℝ f w v) x := by
  let B := Metric.ball x₀ (ρ * hT)
  let F : Vec2 → Vec2 → ℝ := fun z y ↦
    ∑ j ∈ Finset.range (k + 2),
      (Nat.factorial j : ℝ)⁻¹ * iteratedFDeriv ℝ j f y (fun _ ↦ z - y)
  let F' : Vec2 → Vec2 → Vec2 →L[ℝ] ℝ := fun z y ↦
    ∑ j ∈ Finset.range (k + 2), (Nat.factorial j : ℝ)⁻¹ •
      ∑ i : Fin j, (iteratedFDeriv ℝ j f y).toContinuousLinearMap (fun _ : Fin j ↦ z - y) i
  have hF_deriv : ∀ z : Vec2, ∀ y : Vec2, HasFDerivAt (fun w ↦ F w y) (F' z y) z := by
    intro z y
    convert HasFDerivAt.sum fun j _ ↦
      (hasFDerivAt_continuousMultilinearMap_sub (iteratedFDeriv ℝ j f y) y z).const_smul
        ((Nat.factorial j : ℝ)⁻¹) using 1
    ext w; simp [F]
  have hF_meas : ∀ z : Vec2, AEStronglyMeasurable (F z) (volume.restrict B) := fun z ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ AEStronglyMeasurable.const_mul
      ((continuous_cmm_apply_sub j z).comp_aestronglyMeasurable
        ((hf_int j (by have := Finset.mem_range.mp hj; omega)).aestronglyMeasurable.prodMk
          aestronglyMeasurable_id)) _
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict B) := by
    have hcomp_meas : ∀ a : Fin 2,
        AEStronglyMeasurable (fun y ↦ F' x y (coordBasisVec a)) (volume.restrict B) := by
      intro a
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun n : ℕ ↦ ((hF_meas (x + ((n + 1 : ℝ)⁻¹) • coordBasisVec a)).sub
          (hF_meas x)).const_smul (n + 1 : ℝ))
        (Eventually.of_forall fun y ↦ ?_)
      have hinv_nhds : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹))
          Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
      have ht :=
        (((hF_deriv x y).hasLineDerivAt (coordBasisVec a)).tendsto_slope_zero).comp hinv_nhds
      refine ht.congr fun n ↦ ?_
      simp only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_inv]
    have heq_F' : F' x = fun y ↦
        (F' x y (coordBasisVec 0)) • (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        (F' x y (coordBasisVec 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 1) := by
      ext y w
      simp only [Fin.isValue, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      conv_lhs =>
        rw [vec2_eq_sum_coordBasisVec w, Fin.sum_univ_two, map_add, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul]
      ring
    rw [heq_F']
    exact ((hcomp_meas 0).smul_const _).add ((hcomp_meas 1).smul_const _)
  let R₀ : ℝ := ‖x - x₀‖ + 1 + |ρ * hT|
  have hR₀ : 0 ≤ R₀ := by positivity
  let bound : Vec2 → ℝ := fun y ↦
    ∑ j ∈ Finset.range (k + 2),
      (Nat.factorial j : ℝ)⁻¹ * (j * R₀ ^ (j - 1)) * ‖iteratedFDeriv ℝ j f y‖
  have hbound_int : IntegrableOn bound B volume :=
    integrable_finsetSum _ fun j hj ↦
      ((hf_int j (by have := Finset.mem_range.mp hj; omega)).norm).const_mul _
  have hF'_bound : ∀ᵐ y ∂volume.restrict B, ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy z hz
    have hy_ball : y ∈ Metric.ball x₀ (ρ * hT) := hy
    have hzy : ‖z - y‖ ≤ R₀ := by
      have hz1 : ‖z - x‖ < 1 := by simpa [dist_eq_norm] using hz
      have hy1 : ‖y - x₀‖ < ρ * hT := by simpa [dist_eq_norm] using hy_ball
      have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - x₀‖ + ‖y - x₀‖ := by
        calc ‖z - y‖
          _ = ‖(z - x) + (x - x₀) - (y - x₀)‖ := by congr 1; abel
          _ ≤ ‖(z - x) + (x - x₀)‖ + ‖y - x₀‖ := norm_sub_le _ _
          _ ≤ ‖z - x‖ + ‖x - x₀‖ + ‖y - x₀‖ := by linarith [norm_add_le (z - x) (x - x₀)]
      linarith [le_abs_self (ρ * hT)]
    calc ‖F' z y‖
      _ ≤ ∑ j ∈ Finset.range (k + 2),
            ‖(Nat.factorial j : ℝ)⁻¹ • ∑ i : Fin j,
              (iteratedFDeriv ℝ j f y).toContinuousLinearMap (fun _ : Fin j ↦ z - y) i‖ :=
          norm_sum_le _ _
      _ ≤ bound y := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_
            (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) j.factorial))
          calc ‖∑ i : Fin j,
                (iteratedFDeriv ℝ j f y).toContinuousLinearMap (fun _ : Fin j ↦ z - y) i‖
            _ ≤ ∑ i : Fin j,
                  ‖(iteratedFDeriv ℝ j f y).toContinuousLinearMap (fun _ : Fin j ↦ z - y) i‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _i : Fin j, R₀ ^ (j - 1) * ‖iteratedFDeriv ℝ j f y‖ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [ContinuousLinearMap.opNorm_le_iff
                  (mul_nonneg (pow_nonneg hR₀ _) (norm_nonneg _))]
                intro w
                simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply]
                calc ‖iteratedFDeriv ℝ j f y (Function.update (fun _ ↦ z - y) i w)‖
                  _ ≤ ‖iteratedFDeriv ℝ j f y‖ *
                        ∏ r : Fin j, ‖Function.update (fun _ ↦ z - y) i w r‖ :=
                      (iteratedFDeriv ℝ j f y).le_opNorm _
                  _ ≤ ‖iteratedFDeriv ℝ j f y‖ * (R₀ ^ (j - 1) * ‖w‖) := by
                      rcases j with _ | j'
                      · exact Fin.elim0 i
                      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                        rw [Fin.prod_univ_succAbove _ i]
                        simp only [Function.update_self, Nat.add_sub_cancel]
                        have hrest : ∀ r : Fin j',
                            ‖Function.update (fun _ ↦ z - y) i w (i.succAbove r)‖ ≤ R₀ := fun r ↦ by
                          rw [Function.update_of_ne (Fin.succAbove_ne i r)]
                          exact hzy
                        calc ‖w‖ * ∏ r : Fin j',
                              ‖Function.update (fun _ ↦ z - y) i w (i.succAbove r)‖
                          _ ≤ ‖w‖ * ∏ _r : Fin j', R₀ :=
                              mul_le_mul_of_nonneg_left
                                (finset_prod_le_prod Finset.univ (fun _ _ ↦ norm_nonneg _)
                                  fun r _ ↦ hrest r)
                                (norm_nonneg _)
                          _ = R₀ ^ j' * ‖w‖ := by
                              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
                  _ = R₀ ^ (j - 1) * ‖iteratedFDeriv ℝ j f y‖ * ‖w‖ := by ring
            _ = (j : ℝ) * R₀ ^ (j - 1) * ‖iteratedFDeriv ℝ j f y‖ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hF_int : Integrable (F x) (volume.restrict B) := by
    refine integrable_finsetSum _ fun j hj ↦ Integrable.const_mul ?_ _
    have hdom := hf_int j (by have := Finset.mem_range.mp hj; omega)
    obtain ⟨M_x, hM_x⟩ := (isCompact_closedBall x₀ |ρ * hT|).exists_bound_of_continuousOn
      (((continuous_const.sub continuous_id).norm).pow j).continuousOn
    refine (hdom.norm.const_mul M_x).mono'
      ((continuous_cmm_apply_sub j x).comp_aestronglyMeasurable
        (hdom.aestronglyMeasurable.prodMk aestronglyMeasurable_id)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy_cb : y ∈ Metric.closedBall x₀ |ρ * hT| := by
      rw [Metric.mem_closedBall]; exact (Metric.mem_ball.mp hy).le.trans (le_abs_self _)
    calc ‖iteratedFDeriv ℝ j f y (fun _ ↦ x - y)‖
      _ ≤ ‖iteratedFDeriv ℝ j f y‖ * ∏ _r : Fin j, ‖x - y‖ :=
          (iteratedFDeriv ℝ j f y).le_opNorm _
      _ = ‖x - y‖ ^ j * ‖iteratedFDeriv ℝ j f y‖ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ M_x * ‖iteratedFDeriv ℝ j f y‖ :=
          mul_le_mul_of_nonneg_right (by simpa using hM_x y hy_cb) (norm_nonneg _)
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F')
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bound hbound_int
    (Eventually.of_forall fun y z _ ↦ hF_deriv z y)
  have hF'_int : Integrable (F' x) (volume.restrict B) := by
    refine hbound_int.mono' hF'_meas ?_
    filter_upwards [hF'_bound] with y hy
    exact hy x (Metric.mem_ball_self zero_lt_one)
  have havg_eq : avgTaylorPoly x₀ hT ρ (k + 1) f =
      fun z ↦ (volume.real B)⁻¹ * ∫ y in B, F z y := rfl
  rw [havg_eq, (hint_deriv.const_mul ((volume.real B)⁻¹)).fderiv, smul_apply,
    smul_eq_mul, avgTaylorPoly_def]
  congr 1
  have hlin : (ContinuousLinearMap.apply ℝ ℝ v) (∫ y in B, F' x y) = ∫ y in B, F' x y v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hF'_int).symm
  change (ContinuousLinearMap.apply ℝ ℝ v) (∫ y in B, F' x y) = _
  rw [hlin]
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  dsimp [F']
  rw [Finset.sum_range_succ']
  have hzero : ((Nat.factorial 0 : ℝ))⁻¹ • ∑ i : Fin 0,
      (iteratedFDeriv ℝ 0 f y).toContinuousLinearMap (fun _ : Fin 0 ↦ x - y) i = 0 := by
    simp
  rw [add_apply, hzero, zero_apply, add_zero, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hsymm := fderiv_iteratedFDeriv_sub_symm ((hf_cd y hy).of_le (by exact_mod_cast hj_le)) x v
  rw [(hasFDerivAt_continuousMultilinearMap_sub (iteratedFDeriv ℝ (j + 1) f y) y x).fderiv,
    FunLike.coe_sum, Finset.sum_apply] at hsymm
  simp only [smul_apply, sum_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply, smul_eq_mul] at hsymm ⊢
  rw [hsymm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
  have hne : (j : ℝ) + 1 ≠ 0 := by positivity
  calc ((j + 1 : ℝ)⁻¹ * (Nat.factorial j : ℝ)⁻¹) *
        ((j + 1 : ℝ) * iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w v) y (fun _ ↦ x - y))
    _ = ((j + 1 : ℝ)⁻¹ * (j + 1 : ℝ)) *
          ((Nat.factorial j : ℝ)⁻¹ *
            iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w v) y (fun _ ↦ x - y)) := by ring
    _ = (Nat.factorial j : ℝ)⁻¹ *
          iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w v) y (fun _ ↦ x - y) := by
        rw [inv_mul_cancel₀ hne, one_mul]


end AveragedTaylor

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin
