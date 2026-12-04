module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.ExtChartAt
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Star-Shaped Poincaré Homotopy Operator and Cylinder Homotopy Bridge

This module constructs the smooth star-shaped Poincaré homotopy operator on differential forms
defined on an open star-convex subset `U` of a real normed vector space `E`, establishes the
Cartan homotopy formula in every degree (including degree zero via the fundamental theorem of
calculus along radial segments), deduces the `C^∞` star-shaped and convex Poincaré lemmas and
vanishing of positive-degree de Rham cohomology, and packages the cylinder homotopy operator and
homotopy invariance of de Rham cohomology on smooth manifolds (possibly with boundary or corners).

All results are proved under standard Lean axioms.

## Main declarations

* `Geometry.MorsePoincare.deRhamHomotopyOp`: the real-linear star-shaped Poincaré homotopy
  operator `SmoothForm 𝓘(ℝ, E) U ℝ (k + 1) →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) U ℝ k`.
* `Geometry.MorsePoincare.cartan_homotopy_formula_line`: the cochain-homotopy identity
  `d (K α) + K (d α) = α` on an open star-convex domain `U ⊆ E` in every positive degree.
* `Geometry.MorsePoincare.cartan_homotopy_formula_line_zero`: the degree-zero radial homotopy
  identity `(K (df))_x = f_x - f_{x₀}` on an open star-convex domain `U ⊆ E`.
* `Geometry.MorsePoincare.poincare_closed_isExact_on_starConvex`: every closed smooth form of
  positive degree on an open star-convex domain is exact.
* `Geometry.MorsePoincare.subsingleton_deRhamCohomology_of_starConvex`: positive-degree de Rham
  cohomology of an open star-convex domain vanishes.
* `Geometry.MorsePoincare.closedForms_zero_const_on_starConvex`: closed smooth `0`-forms on an
  open star-convex domain are constant.
* `Geometry.MorsePoincare.cylinderHomotopyOp`: the real-linear cylinder homotopy operator on
  smooth forms over `M × [0, 1]`.
* `Geometry.MorsePoincare.cylinderHomotopyOp_cartan_formula`: the cochain-homotopy identity
  `d (H φ) + H (d φ) = ι₁^* φ - ι₀^* φ` for `cylinderHomotopyOp`.
* `Geometry.MorsePoincare.deRham_homotopyInvariance_bridge` and
  `Geometry.MorsePoincare.deRhamHomotopyEquiv`: homotopy invariance and homotopy
  equivalence isomorphisms on de Rham cohomology.
* `Geometry.MorsePoincare.deRham_ball_witness`: non-vacuity witness on the open unit disk in `ℝ²`.
-/

public section

noncomputable section

open AffineMap Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Geometry.MorsePoincare

section StarConvexDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- View the value of a rough form on an open subset `U` of `E` as an alternating map on the
ambient model space `E`. -/
private def toFlat {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) (x : U) : E [⋀^Fin k]→L[ℝ] ℝ :=
  α x

/-- Extension by zero of a rough differential form on an open subset `U` of `E` to the ambient
normed vector space `E`. -/
private def extendToAmbient {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) (y : E) : E [⋀^Fin k]→L[ℝ] ℝ := by
  classical
  exact if hy : y ∈ (U : Set E) then toFlat α ⟨y, hy⟩ else 0

/-- Restriction of a flat ambient differential form on `E` to an open subset `U` of `E`. -/
private def restrictToOpens {U : Opens E} {k : ℕ}
    (β : E → E [⋀^Fin k]→L[ℝ] ℝ) : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k :=
  fun x ↦ β (x : E)

private theorem extendToAmbient_apply_of_mem {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) {y : E} (hy : y ∈ (U : Set E)) :
    extendToAmbient α y = toFlat α ⟨y, hy⟩ := by
  classical
  simp only [extendToAmbient]
  exact dite_eq_left hy

private theorem extendToAmbient_apply_of_notMem {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) {y : E} (hy : y ∉ (U : Set E)) :
    extendToAmbient α y = 0 := by
  classical
  simp only [extendToAmbient]
  exact dite_eq_right hy

private theorem extendToAmbient_coe {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) (x : U) :
    extendToAmbient α (x : E) = toFlat α x :=
  extendToAmbient_apply_of_mem α x.2

private theorem extendToAmbient_restrictToOpens_of_mem {U : Opens E} {k : ℕ}
    (β : E → E [⋀^Fin k]→L[ℝ] ℝ) {y : E} (hy : y ∈ (U : Set E)) :
    extendToAmbient (restrictToOpens (U := U) β) y = β y :=
  extendToAmbient_apply_of_mem (restrictToOpens (U := U) β) hy

private theorem extendToAmbient_add {U : Opens E} {k : ℕ}
    (α₁ α₂ : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) :
    extendToAmbient (α₁ + α₂) = extendToAmbient α₁ + extendToAmbient α₂ := by
  funext y
  by_cases hy : y ∈ (U : Set E)
  · simp only [Pi.add_apply, extendToAmbient_apply_of_mem _ hy]
    rfl
  · simp only [Pi.add_apply, extendToAmbient_apply_of_notMem _ hy, add_zero]

private theorem extendToAmbient_smul {U : Opens E} {k : ℕ} (c : ℝ)
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) :
    extendToAmbient (c • α) = c • extendToAmbient α := by
  funext y
  by_cases hy : y ∈ (U : Set E)
  · simp only [Pi.smul_apply, extendToAmbient_apply_of_mem _ hy]
    rfl
  · simp only [Pi.smul_apply, extendToAmbient_apply_of_notMem _ hy, smul_zero]

/-- Every point of an open subset `U` of `E` maps to its ambient coordinate under its preferred
extended chart. -/
private theorem extChartAt_opens_apply {U : Opens E} (x y : U) :
    extChartAt 𝓘(ℝ, E) x y = (y : E) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

/-- Every point of `U` lies in the source of the preferred extended chart at any point of `U`. -/
private theorem mem_extChartAt_opens_source {U : Opens E} (x y : U) :
    y ∈ (extChartAt 𝓘(ℝ, E) x).source := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

/-- On an open subset `U` of `E`, every tangent coordinate change between inherited charts is the
identity map on `E`. -/
private theorem tangentCoordChange_opens {U : Opens E} (x y z : U) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) x y z v = v := by
  have heq : (extChartAt 𝓘(ℝ, E) y ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (z : E)] id := by
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    have hmem : w ∈ (extChartAt 𝓘(ℝ, E) x).target := by
      rwa [U.extChartAt_opens_target x]
    have hcoe : (((extChartAt 𝓘(ℝ, E) x).symm w : U) : E) = w := by
      rw [← extChartAt_opens_apply x ((extChartAt 𝓘(ℝ, E) x).symm w)]
      exact (extChartAt 𝓘(ℝ, E) x).right_inv hmem
    rw [Function.comp_apply, extChartAt_opens_apply, hcoe, id_eq]
  rw [tangentCoordChange_def, extChartAt_opens_apply]
  have hfderiv :
      fderivWithin ℝ (extChartAt 𝓘(ℝ, E) y ∘ (extChartAt 𝓘(ℝ, E) x).symm)
          (range 𝓘(ℝ, E)) (z : E) =
        fderivWithin ℝ id (range 𝓘(ℝ, E)) (z : E) :=
    (heq.filter_mono nhdsWithin_le_nhds).fderivWithin_eq (heq.self_of_nhds)
  rw [hfderiv]
  simp [modelWithCornersSelf_coe, range_id, fderivWithin_univ]

/-- The chart expression of a rough form on an open subset `U` of `E` agrees with its extension
by zero on all of `U`. -/
private theorem inChartAt_opens_eq_extendToAmbient {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) (x : U) {z : E} (hz : z ∈ (U : Set E)) :
    α.inChartAt x z = extendToAmbient α z := by
  let y : U := ⟨z, hz⟩
  have hxy : extChartAt 𝓘(ℝ, E) x y = z := extChartAt_opens_apply x y
  ext v
  rw [← hxy, TauCeti.RoughForm.inChartAt_chart_apply α x (mem_extChartAt_opens_source x y) v]
  simp_rw [tangentCoordChange_opens]
  rw [hxy, extendToAmbient_apply_of_mem α hz]
  rfl

/-- Near every point `x : U`, the chart expression of `α` eventually equals `extendToAmbient α`. -/
private theorem inChartAt_opens_eventuallyEq_extendToAmbient {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) (x : U) :
    α.inChartAt x =ᶠ[𝓝 (x : E)] extendToAmbient α := by
  filter_upwards [U.isOpen.mem_nhds x.2] with z hz
  exact inChartAt_opens_eq_extendToAmbient α x hz

/-- A rough form on an open subset `U` of `E` is `C^n` as a manifold form if and only if its
ambient extension is `ContDiffOn` of order `n` on `U`. -/
private theorem isSmoothForm_opens_iff_contDiffOn {U : Opens E} {k : ℕ} {n : WithTop ℕ∞}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E) n α ↔ ContDiffOn ℝ n (extendToAmbient α) (U : Set E) := by
  constructor
  · intro hα z hz
    let x : U := ⟨z, hz⟩
    have hc : ContDiffWithinAt ℝ n (α.inChartAt x) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
      hα.contDiffWithinAt_inChartAt_self x
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_opens_apply] at hc
    have heq := inChartAt_opens_eventuallyEq_extendToAmbient α x
    exact (hc.congr_of_eventuallyEq heq.symm).contDiffWithinAt
  · intro hα
    refine TauCeti.IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ ?_
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_opens_apply]
    have hcat : ContDiffAt ℝ n (extendToAmbient α) (x : E) :=
      (hα (x : E) x.2).contDiffAt (U.isOpen.mem_nhds x.2)
    exact hcat.congr_of_eventuallyEq (inChartAt_opens_eventuallyEq_extendToAmbient α x)

/-- On an open subset `U` of `E`, the manifold exterior derivative equals the flat exterior
derivative of the ambient extension. -/
private theorem mextDeriv_opens_eq_extDeriv {U : Opens E} {k : ℕ}
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ k) (x : U) :
    toFlat (TauCeti.mextDeriv α) x = extDeriv (extendToAmbient α) (x : E) := by
  rw [toFlat, TauCeti.mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ,
    extChartAt_opens_apply]
  exact (inChartAt_opens_eventuallyEq_extendToAmbient α x).extDeriv_eq

/-- Restricting the ambient Poincaré homotopy operator of a smooth form on an open star-convex
subset `U` yields a smooth form on `U`. -/
private theorem isSmoothForm_poincareHomotopy_restrict {U : Opens E} {x₀ : E}
    (hU : StarConvex ℝ x₀ (U : Set E)) {k : ℕ}
    (α : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1)) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E) ∞
      (restrictToOpens (U := U) (TauCeti.poincareHomotopy x₀ (extendToAmbient α.1))) := by
  have hα : ContDiffOn ℝ (⊤ : ℕ∞) (extendToAmbient α.1) (U : Set E) := by
    exact_mod_cast (isSmoothForm_opens_iff_contDiffOn α.1).mp α.isSmoothForm
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (TauCeti.poincareHomotopy x₀ (extendToAmbient α.1)) (U : Set E) :=
    hU.contDiffOn_poincareHomotopy U.isOpen hα
  rw [isSmoothForm_opens_iff_contDiffOn]
  have hK' : ContDiffOn ℝ ∞
      (TauCeti.poincareHomotopy x₀ (extendToAmbient α.1)) (U : Set E) := by
    exact_mod_cast hK
  exact hK'.congr fun y hy ↦ extendToAmbient_restrictToOpens_of_mem _ hy

/-- The **star-shaped Poincaré homotopy operator** on smooth differential forms over an open
star-convex subset `U ⊆ E` with centre `x₀`:
`(K α)_x = ∫ t in 0..1, t^k • (α_{x₀ + t (x - x₀)}).curryLeft (x - x₀)`. -/
def deRhamHomotopyOp {U : Opens E} (x₀ : E) (hU : StarConvex ℝ x₀ (U : Set E)) (k : ℕ) :
    TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1) →ₗ[ℝ] TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ k where
  toFun α :=
    ⟨restrictToOpens (U := U) (TauCeti.poincareHomotopy x₀ (extendToAmbient α.1)),
      (isSmoothForm_poincareHomotopy_restrict hU α).mem_smoothBundleForms⟩
  map_add' α₁ α₂ := by
    refine Subtype.ext (funext fun x ↦ ?_)
    have h₁ : ContinuousOn (extendToAmbient α₁.1) (segment ℝ x₀ (x : E)) :=
      ((isSmoothForm_opens_iff_contDiffOn α₁.1).mp α₁.isSmoothForm).continuousOn.mono
        (hU.segment_subset x.2)
    have h₂ : ContinuousOn (extendToAmbient α₂.1) (segment ℝ x₀ (x : E)) :=
      ((isSmoothForm_opens_iff_contDiffOn α₂.1).mp α₂.isSmoothForm).continuousOn.mono
        (hU.segment_subset x.2)
    change TauCeti.poincareHomotopy x₀ (extendToAmbient (α₁.1 + α₂.1)) (x : E) =
      TauCeti.poincareHomotopy x₀ (extendToAmbient α₁.1) (x : E) +
        TauCeti.poincareHomotopy x₀ (extendToAmbient α₂.1) (x : E)
    rw [extendToAmbient_add]
    exact TauCeti.poincareHomotopy_add_apply h₁ h₂
  map_smul' c α := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change TauCeti.poincareHomotopy x₀ (extendToAmbient (c • α.1)) (x : E) =
      c • TauCeti.poincareHomotopy x₀ (extendToAmbient α.1) (x : E)
    rw [extendToAmbient_smul, TauCeti.poincareHomotopy_smul, Pi.smul_apply]

/-- Evaluation of `deRhamHomotopyOp` as an explicit radial integral over `[0, 1]`. -/
@[simp]
theorem deRhamHomotopyOp_apply {U : Opens E} (x₀ : E) (hU : StarConvex ℝ x₀ (U : Set E)) (k : ℕ)
    (α : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1)) (x : U) :
    (deRhamHomotopyOp x₀ hU k α).1 x =
      intervalIntegral (E := E [⋀^Fin k]→L[ℝ] ℝ) (fun t : ℝ ↦ t ^ k •
        ContinuousAlternatingMap.curryLeft (E := E) (F := ℝ)
          (α.1 ⟨AffineMap.lineMap x₀ (x : E) (Set.projIcc 0 1 zero_le_one t : ℝ),
            hU.segment_subset x.2
              (lineMap_mem_segment ℝ x₀ (x : E)
                (Set.projIcc 0 1 zero_le_one t).2)⟩)
          ((x : E) - x₀)) 0 1 MeasureTheory.volume := by
  change TauCeti.poincareHomotopy x₀ (extendToAmbient α.1) (x : E) = _
  rw [TauCeti.poincareHomotopy_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
  have hmem : AffineMap.lineMap x₀ (x : E) t ∈ (U : Set E) :=
    hU.segment_subset x.2 (lineMap_mem_segment ℝ x₀ (x : E) ht')
  rw [extendToAmbient_apply_of_mem α.1 hmem]
  have hproj : (Set.projIcc 0 1 zero_le_one t : ℝ) = t :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht')
  have hpt : (⟨AffineMap.lineMap x₀ (x : E) t, hmem⟩ : U) =
      ⟨AffineMap.lineMap x₀ (x : E) (Set.projIcc 0 1 zero_le_one t : ℝ),
        hU.segment_subset x.2
          (lineMap_mem_segment ℝ x₀ (x : E) (Set.projIcc 0 1 zero_le_one t).2)⟩ :=
    Subtype.ext (congrArg (AffineMap.lineMap x₀ (x : E)) hproj.symm)
  rw [toFlat, hpt]

/-- The star-shaped Poincaré homotopy operator vanishes at the centre `x₀`. -/
theorem deRhamHomotopyOp_self {U : Opens E} (x₀ : E) (hx₀ : x₀ ∈ U)
    (hU : StarConvex ℝ x₀ (U : Set E)) (k : ℕ)
    (α : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1)) :
    (deRhamHomotopyOp x₀ hU k α).1 ⟨x₀, hx₀⟩ = 0 := by
  change TauCeti.poincareHomotopy x₀ (extendToAmbient α.1) x₀ = (0 : E [⋀^Fin k]→L[ℝ] ℝ)
  exact TauCeti.poincareHomotopy_self x₀ (extendToAmbient α.1)

/-- **Cartan / Poincaré homotopy formula on open star-shaped domains.** For every smooth
`(k + 1)`-form `α` on an open subset `U ⊆ E` star-convex with respect to `x₀`,
`d (K α) + K (d α) = α`. -/
theorem cartan_homotopy_formula_line {U : Opens E} (x₀ : E) (hU : StarConvex ℝ x₀ (U : Set E))
    (k : ℕ) (α : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) k (deRhamHomotopyOp x₀ hU k α) +
      deRhamHomotopyOp x₀ hU (k + 1) (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) α) = α := by
  refine Subtype.ext (funext fun x ↦ ?_)
  simp only [Submodule.coe_add, Pi.add_apply, TauCeti.mextDerivₗ_apply]
  change @Eq (E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (toFlat (TauCeti.mextDeriv (deRhamHomotopyOp x₀ hU k α).1) x +
      toFlat (deRhamHomotopyOp x₀ hU (k + 1) (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) α)).1 x)
    (toFlat α.1 x)
  have hterm :
      toFlat (deRhamHomotopyOp x₀ hU (k + 1) (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) α)).1 x =
        TauCeti.poincareHomotopy x₀ (extendToAmbient (TauCeti.mextDeriv α.1)) (x : E) := by
    change TauCeti.poincareHomotopy x₀
      (extendToAmbient (TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) α).1) (x : E) = _
    rw [TauCeti.mextDerivₗ_apply]
  have h1 : toFlat (TauCeti.mextDeriv (deRhamHomotopyOp x₀ hU k α).1) x =
      extDeriv (TauCeti.poincareHomotopy x₀ (extendToAmbient α.1)) (x : E) := by
    rw [mextDeriv_opens_eq_extDeriv]
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact extendToAmbient_restrictToOpens_of_mem _ hy
  have h2 : TauCeti.poincareHomotopy x₀ (extendToAmbient (TauCeti.mextDeriv α.1)) (x : E) =
      TauCeti.poincareHomotopy x₀ (extDeriv (extendToAmbient α.1)) (x : E) := by
    refine TauCeti.poincareHomotopy_congr fun y hy ↦ ?_
    have hyU : y ∈ (U : Set E) := hU.segment_subset x.2 hy
    rw [extendToAmbient_apply_of_mem (TauCeti.mextDeriv α.1) hyU]
    exact mextDeriv_opens_eq_extDeriv α.1 ⟨y, hyU⟩
  have hα1 : ContDiffOn ℝ 1 (extendToAmbient α.1) (U : Set E) :=
    ((isSmoothForm_opens_iff_contDiffOn α.1).mp α.isSmoothForm).of_le (by simp)
  rw [hterm, h1, h2]
  exact (hU.extDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv U.isOpen hα1 x.2).trans
    (extendToAmbient_coe α.1 x)

/-- For a differentiable flat `0`-form `g : E → E [⋀^Fin 0]→L[ℝ] ℝ`, contracting `extDeriv g y`
on the left with `v : E` recovers the Fréchet derivative `fderiv ℝ g y v`. -/
private theorem extDeriv_zero_curryLeft {g : E → E [⋀^Fin 0]→L[ℝ] ℝ} {y : E}
    (v : E) :
    (extDeriv g y).curryLeft v = fderiv ℝ g y v := by
  ext w
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
  exact congrArg (fderiv ℝ g y v) (Subsingleton.elim _ w)

/-- **Degree-zero radial Cartan homotopy formula on open star-shaped domains.** Applying the
star-shaped Poincaré homotopy operator `K` to the exterior derivative of a smooth `0`-form `f`
recovers the difference `f(x) - f(x₀)` via the fundamental theorem of calculus along the segment
from `x₀` to `x`. -/
theorem cartan_homotopy_formula_line_zero {U : Opens E} (x₀ : E) (hx₀ : x₀ ∈ U)
    (hU : StarConvex ℝ x₀ (U : Set E)) (f : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ 0) (x : U) :
    (deRhamHomotopyOp x₀ hU 0 (TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 f)).1 x =
      Sub.sub (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f.1 x) (f.1 ⟨x₀, hx₀⟩) := by
  have hLHS : toFlat (deRhamHomotopyOp x₀ hU 0 (TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 f)).1 x =
      TauCeti.poincareHomotopy x₀ (extendToAmbient (TauCeti.mextDeriv f.1)) (x : E) := by
    change TauCeti.poincareHomotopy x₀
      (extendToAmbient (TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 f).1) (x : E) = _
    rw [TauCeti.mextDerivₗ_apply]
  change toFlat (deRhamHomotopyOp x₀ hU 0 (TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 f)).1 x =
    toFlat f.1 x - toFlat f.1 ⟨x₀, hx₀⟩
  rw [hLHS]
  have hf1 : ContDiffOn ℝ 1 (extendToAmbient f.1) (U : Set E) :=
    ((isSmoothForm_opens_iff_contDiffOn f.1).mp f.isSmoothForm).of_le (by simp)
  have hmaps : MapsTo (AffineMap.lineMap x₀ (x : E)) (Icc (0 : ℝ) 1) (U : Set E) := fun _ ht ↦
    hU.segment_subset x.2 (lineMap_mem_segment ℝ x₀ (x : E) ht)
  have hK : TauCeti.poincareHomotopy x₀ (extendToAmbient (TauCeti.mextDeriv f.1)) (x : E) =
      ∫ t in (0 : ℝ)..1,
        fderiv ℝ (extendToAmbient f.1) (AffineMap.lineMap x₀ (x : E) t) ((x : E) - x₀) := by
    rw [TauCeti.poincareHomotopy_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
    have hmem : AffineMap.lineMap x₀ (x : E) t ∈ (U : Set E) := hmaps ht'
    rw [pow_zero, one_smul, extendToAmbient_apply_of_mem (TauCeti.mextDeriv f.1) hmem,
      mextDeriv_opens_eq_extDeriv f.1 ⟨_, hmem⟩, extDeriv_zero_curryLeft]
  have hcont : ContinuousOn (fun t : ℝ ↦ extendToAmbient f.1 (AffineMap.lineMap x₀ (x : E) t))
      (Icc 0 1) :=
    hf1.continuousOn.comp AffineMap.lineMap_continuous.continuousOn hmaps
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ extendToAmbient f.1 (AffineMap.lineMap x₀ (x : E) t))
        (fderiv ℝ (extendToAmbient f.1) (AffineMap.lineMap x₀ (x : E) t) ((x : E) - x₀)) t := by
    intro t ht
    have hmem : AffineMap.lineMap x₀ (x : E) t ∈ (U : Set E) := hmaps (Ioo_subset_Icc_self ht)
    have hfd : HasFDerivAt (extendToAmbient f.1)
        (fderiv ℝ (extendToAmbient f.1) (AffineMap.lineMap x₀ (x : E) t))
        (AffineMap.lineMap x₀ (x : E) t) :=
      ((hf1.differentiableOn one_ne_zero _ hmem).differentiableAt
        (U.isOpen.mem_nhds hmem)).hasFDerivAt
    exact hfd.comp_hasDerivAt t hasDerivAt_lineMap
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (extendToAmbient f.1) (AffineMap.lineMap x₀ (x : E) t) ((x : E) - x₀))
      MeasureTheory.volume 0 1 := by
    have hfd_cont : ContinuousOn (fderiv ℝ (extendToAmbient f.1)) (U : Set E) :=
      (hf1.continuousOn_fderivWithin U.isOpen.uniqueDiffOn le_rfl).congr fun y hy ↦
        (fderivWithin_of_isOpen U.isOpen hy).symm
    exact ((ContinuousLinearMap.apply ℝ _ ((x : E) - x₀)).continuous.comp_continuousOn
      (hfd_cont.comp AffineMap.lineMap_continuous.continuousOn hmaps)).intervalIntegrable_of_Icc
        zero_le_one
  rw [hK, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint,
    AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, extendToAmbient_coe,
    extendToAmbient_apply_of_mem f.1 hx₀]

/-- For a closed smooth `(k + 1)`-form `α` on an open star-convex domain, `K α` is an explicit
smooth primitive of `α` (which also vanishes at `x₀` by `deRhamHomotopyOp_self`). -/
theorem mextDerivₗ_deRhamHomotopyOp_of_closed {U : Opens E} (x₀ : E)
    (hU : StarConvex ℝ x₀ (U : Set E)) (k : ℕ)
    {α : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1)}
    (hα : α ∈ TauCeti.closedForms 𝓘(ℝ, E) U (k + 1)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) k (deRhamHomotopyOp x₀ hU k α) = α := by
  have hdα : TauCeti.mextDerivₗ 𝓘(ℝ, E) (k + 1) α = 0 :=
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) α).mp hα
  have hcart := cartan_homotopy_formula_line x₀ hU k α
  rwa [hdα, map_zero, add_zero] at hcart

/-- **C^∞ Star-Shaped Poincaré Lemma.** Every closed smooth differential form of positive degree
on an open star-convex subset of a real normed vector space is exact. -/
theorem poincare_closed_isExact_on_starConvex {U : Opens E} (x₀ : E)
    (hU : StarConvex ℝ x₀ (U : Set E)) (k : ℕ)
    {α : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1)}
    (hα : α ∈ TauCeti.closedForms 𝓘(ℝ, E) U (k + 1)) :
    α ∈ TauCeti.exactForms 𝓘(ℝ, E) U (k + 1) := by
  rw [TauCeti.exactForms_succ, LinearMap.mem_range]
  exact ⟨deRhamHomotopyOp x₀ hU k α, mextDerivₗ_deRhamHomotopyOp_of_closed x₀ hU k hα⟩

/-- On an open star-convex domain, the submodules of exact and closed smooth forms coincide in
every positive degree. -/
theorem exactForms_succ_eq_closedForms_of_starConvex {U : Opens E} (x₀ : E)
    (hU : StarConvex ℝ x₀ (U : Set E)) (k : ℕ) :
    TauCeti.exactForms 𝓘(ℝ, E) U (k + 1) = TauCeti.closedForms 𝓘(ℝ, E) U (k + 1) :=
  le_antisymm (TauCeti.exactForms_le_closedForms 𝓘(ℝ, E) (k + 1)) fun _ hα ↦
    poincare_closed_isExact_on_starConvex x₀ hU k hα

/-- Positive-degree de Rham cohomology of an open star-convex subset of a real normed vector
space vanishes. -/
theorem subsingleton_deRhamCohomology_of_starConvex {U : Opens E} (x₀ : E)
    (hU : StarConvex ℝ x₀ (U : Set E)) (k : ℕ) :
    Subsingleton (TauCeti.deRhamCohomology 𝓘(ℝ, E) U (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective 𝓘(ℝ, E) (k + 1) c
  rw [TauCeti.deRhamCohomology.mk_eq_zero_iff]
  exact poincare_closed_isExact_on_starConvex x₀ hU k φ.2

/-- **C^∞ Convex Poincaré Lemma.** Every closed smooth differential form of positive degree on a
nonempty open convex subset of a real normed vector space is exact. -/
theorem poincare_closed_isExact_on_convex {U : Opens E} (hU : Convex ℝ (U : Set E))
    (x₀ : E) (hx₀ : x₀ ∈ U) (k : ℕ)
    {α : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ (k + 1)}
    (hα : α ∈ TauCeti.closedForms 𝓘(ℝ, E) U (k + 1)) :
    α ∈ TauCeti.exactForms 𝓘(ℝ, E) U (k + 1) :=
  poincare_closed_isExact_on_starConvex x₀ (hU.starConvex hx₀) k hα

/-- **Degree-zero Poincaré lemma on open star-shaped domains.** Every closed smooth `0`-form on
an open subset `U ⊆ E` star-convex with respect to `x₀ ∈ U` is constant on `U`. -/
theorem closedForms_zero_const_on_starConvex {U : Opens E} (x₀ : E) (hx₀ : x₀ ∈ U)
    (hU : StarConvex ℝ x₀ (U : Set E)) {f : TauCeti.SmoothForm 𝓘(ℝ, E) U ℝ 0}
    (hf : f ∈ TauCeti.closedForms 𝓘(ℝ, E) U 0) (x : U) :
    (f.1 x : E [⋀^Fin 0]→L[ℝ] ℝ) = (f.1 ⟨x₀, hx₀⟩ : E [⋀^Fin 0]→L[ℝ] ℝ) := by
  have hdf : TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 f = 0 :=
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) f).mp hf
  have hzero := cartan_homotopy_formula_line_zero x₀ hx₀ hU f x
  rw [hdf, map_zero] at hzero
  exact sub_eq_zero.mp (show Sub.sub (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f.1 x) (f.1 ⟨x₀, hx₀⟩) = 0 from
    hzero.symm)

end StarConvexDomain

section CylinderHomotopy

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) {I' : ModelWithCorners ℝ E' H'}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The **cylinder homotopy operator** on smooth differential forms over `M × [0, 1]`, packaged
as a real-linear map
`SmoothForm (I.prod (𝓡∂ 1)) (M × [0, 1]) ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k`. -/
def cylinderHomotopyOp (k : ℕ) :
    TauCeti.SmoothForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) ℝ (k + 1) →ₗ[ℝ]
      TauCeti.SmoothForm I M ℝ k where
  toFun φ :=
    have : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := ∞) (by simp)
    ⟨TauCeti.homotopyOperator φ.1,
      (TauCeti.IsSmoothForm.homotopyOperator φ.isSmoothForm).mem_smoothBundleForms⟩
  map_add' φ ψ :=
    Subtype.ext (TauCeti.homotopyOperator_add
      (φ.isSmoothForm.of_le (by simp)) (ψ.isSmoothForm.of_le (by simp)))
  map_smul' c φ :=
    Subtype.ext (TauCeti.homotopyOperator_smul c φ.1)

/-- The underlying rough form of `cylinderHomotopyOp` is `TauCeti.homotopyOperator`. -/
@[simp]
theorem cylinderHomotopyOp_apply (k : ℕ)
    (φ : TauCeti.SmoothForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) ℝ (k + 1)) :
    (cylinderHomotopyOp I M k φ).1 = TauCeti.homotopyOperator φ.1 := by
  rfl

/-- **Cartan cochain-homotopy formula on the cylinder `M × [0, 1]`.** For any smooth `(k + 1)`-form
`φ` on `M × [0, 1]`,
`d (H φ) + H (d φ) = ι₁^* φ - ι₀^* φ`,
where `ιₜ(x) = (x, t)` are the top and bottom slice inclusions. -/
theorem cylinderHomotopyOp_cartan_formula (k : ℕ)
    (φ : TauCeti.SmoothForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) ℝ (k + 1)) :
    TauCeti.mextDerivₗ I k (cylinderHomotopyOp I M k φ) +
      cylinderHomotopyOp I M (k + 1) (TauCeti.mextDerivₗ (I.prod (𝓡∂ 1)) (k + 1) φ) =
      TauCeti.SmoothForm.mpullback (I := I) (I' := I.prod (𝓡∂ 1))
          (fun x : M ↦ (x, (1 : Icc (0 : ℝ) 1)))
          (contMDiff_id.prodMk contMDiff_const) φ -
        TauCeti.SmoothForm.mpullback (I := I) (I' := I.prod (𝓡∂ 1))
          (fun x : M ↦ (x, (0 : Icc (0 : ℝ) 1)))
          (contMDiff_id.prodMk contMDiff_const) φ := by
  refine Subtype.ext (funext fun x ↦ ?_)
  simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
    TauCeti.mextDerivₗ_apply, cylinderHomotopyOp_apply, TauCeti.SmoothForm.coe_mpullback]
  exact TauCeti.mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv
    (φ.isSmoothForm.of_le (by simp)) x

variable {I M}

/-- **Homotopy invariance bridge for de Rham cohomology.** Smoothly homotopic maps `f, g : M → M'`
induce the same linear map on de Rham cohomology in every degree. -/
theorem deRham_homotopyInvariance_bridge [IsManifold I' 2 M']
    {f g : M → M'} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M'} (hF : ContMDiff (I.prod (𝓡∂ 1)) I' ∞ F)
    (h₀ : ∀ x, F (x, 0) = f x) (h₁ : ∀ x, F (x, 1) = g x) (k : ℕ) :
    TauCeti.deRhamCohomology.map f hf k = TauCeti.deRhamCohomology.map g hg k :=
  TauCeti.deRhamCohomology.map_eq_of_homotopy hf hg hF h₀ h₁ k

/-- **Homotopy equivalence bridge for de Rham cohomology.** A smooth homotopy equivalence between
smooth manifolds `M` and `M'` (possibly with boundary or corners) induces a linear equivalence
`H^k(M') ≃ₗ[ℝ] H^k(M)` in every degree. -/
def deRhamHomotopyEquiv [IsManifold I' ∞ M']
    {f : M → M'} {g : M' → M} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : M' × Icc (0 : ℝ) 1 → M'} (hG : ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) (k : ℕ) :
    TauCeti.deRhamCohomology I' M' k ≃ₗ[ℝ] TauCeti.deRhamCohomology I M k :=
  TauCeti.deRhamCohomology.equivOfHomotopy hf hg hF hF₀ hF₁ hG hG₀ hG₁ k

/-- Forward action of `deRhamHomotopyEquiv` is pullback along `f`. -/
@[simp]
theorem deRhamHomotopyEquiv_apply [IsManifold I' ∞ M']
    {f : M → M'} {g : M' → M} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : M' × Icc (0 : ℝ) 1 → M'} (hG : ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) (k : ℕ)
    (c : TauCeti.deRhamCohomology I' M' k) :
    deRhamHomotopyEquiv hf hg hF hF₀ hF₁ hG hG₀ hG₁ k c =
      TauCeti.deRhamCohomology.map f hf k c := by
  exact TauCeti.deRhamCohomology.equivOfHomotopy_apply hf hg hF hF₀ hF₁ hG hG₀ hG₁ k c

/-- Inverse action of `deRhamHomotopyEquiv` is pullback along `g`. -/
@[simp]
theorem deRhamHomotopyEquiv_symm_apply [IsManifold I' ∞ M']
    {f : M → M'} {g : M' → M} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g)
    {F : M × Icc (0 : ℝ) 1 → M} (hF : ContMDiff (I.prod (𝓡∂ 1)) I ∞ F)
    (hF₀ : ∀ x, F (x, 0) = g (f x)) (hF₁ : ∀ x, F (x, 1) = x)
    {G : M' × Icc (0 : ℝ) 1 → M'} (hG : ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ G)
    (hG₀ : ∀ y, G (y, 0) = f (g y)) (hG₁ : ∀ y, G (y, 1) = y) (k : ℕ)
    (c : TauCeti.deRhamCohomology I M k) :
    (deRhamHomotopyEquiv hf hg hF hF₀ hF₁ hG hG₀ hG₁ k).symm c =
      TauCeti.deRhamCohomology.map g hg k c := by
  exact TauCeti.deRhamCohomology.equivOfHomotopy_symm_apply hf hg hF hF₀ hF₁ hG hG₀ hG₁ k c

end CylinderHomotopy

section Witness

/-- **Non-vacuity witness on the open unit ball in `ℝ²`.** On the star-convex open unit ball
`U = B(0, 1) ⊆ ℝ²`, the differential `α = d(x₀)` of the first coordinate function is a nonzero
closed smooth `1`-form, and the star-shaped Poincaré homotopy operator `deRhamHomotopyOp` yields
an explicit smooth `0`-form primitive `η` with `dη = α`, `η(0) = 0`, and `η(x) = x₀`. -/
theorem deRham_ball_witness :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := Metric.mem_ball_self zero_lt_one
    let hU : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).starConvex h0
    ∃ α : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U ℝ 1,
      α ≠ 0 ∧
      α ∈ TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U 1 ∧
      let η := deRhamHomotopyOp (0 : EuclideanSpace ℝ (Fin 2)) hU 0 α
      TauCeti.mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 η = α ∧
      η.1 ⟨0, h0⟩ = 0 ∧
      ∀ x : U, η.1 x 0 = (x : EuclideanSpace ℝ (Fin 2)) 0 := by
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := Metric.mem_ball_self zero_lt_one
  let hU : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).starConvex h0
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hf_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
      (fun x : U ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) :=
    (coord0.contDiff.contMDiff).comp contMDiff_subtype_val
  let f : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U ℝ 0 :=
    ⟨TauCeti.RoughForm.ofFunction 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun x : U ↦ (x : EuclideanSpace ℝ (Fin 2)) 0),
      (TauCeti.isSmoothForm_ofFunction_iff.mpr hf_smooth).mem_smoothBundleForms⟩
  let α : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U ℝ 1 :=
    TauCeti.mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f
  have hα_closed : α ∈ TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U 1 :=
    TauCeti.mextDerivₗ_mem_closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f
  have hη_eval : ∀ x : U,
      (deRhamHomotopyOp (0 : EuclideanSpace ℝ (Fin 2)) hU 0 α).1 x 0 =
        (x : EuclideanSpace ℝ (Fin 2)) 0 := by
    intro x
    have hcart := cartan_homotopy_formula_line_zero 0 h0 hU f x
    have hpt := congrArg (fun β : EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ ↦ β 0) hcart
    change (deRhamHomotopyOp 0 hU 0 α).1 x 0 = f.1 x 0 - f.1 ⟨0, h0⟩ 0 at hpt
    have hfx : f.1 x 0 = (x : EuclideanSpace ℝ (Fin 2)) 0 :=
      TauCeti.RoughForm.ofFunction_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (f := fun y : U ↦ (y : EuclideanSpace ℝ (Fin 2)) 0) x 0
    have hf0 : f.1 ⟨0, h0⟩ 0 = 0 :=
      (TauCeti.RoughForm.ofFunction_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (f := fun y : U ↦ (y : EuclideanSpace ℝ (Fin 2)) 0) ⟨0, h0⟩ 0).trans rfl
    linarith
  have hα_ne : α ≠ 0 := by
    intro hzero
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) ((1 : ℝ) / 2)
    have hp : p ∈ U := by
      change p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖p i‖ ^ 2 = (1 : ℝ) / 4 := by
        rw [Fin.sum_univ_two]
        simp [p]
        norm_num
      rw [hsum]
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
    have h1 := hη_eval ⟨p, hp⟩
    have h2 : (deRhamHomotopyOp (0 : EuclideanSpace ℝ (Fin 2)) hU 0 α).1 ⟨p, hp⟩ 0 = 0 := by
      simp [hzero]
    have hp0 : p 0 = (1 : ℝ) / 2 := by
      change (EuclideanSpace.single (0 : Fin 2) ((1 : ℝ) / 2)).ofLp 0 = (1 : ℝ) / 2
      simp
    linarith
  refine ⟨α, hα_ne, hα_closed, ?_, ?_, hη_eval⟩
  · exact mextDerivₗ_deRhamHomotopyOp_of_closed 0 hU 0 hα_closed
  · exact deRhamHomotopyOp_self 0 h0 hU 0 α

end Witness

end Geometry.MorsePoincare
