module

public import PaperLib.Dynamics.TransientCenter.Basic
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Canonical Open-Domain Maximal Local Flow

This module constructs the canonical open `C¹` regularity domain and maximal local flow of an
arbitrary vector field `f : E → E` on a real normed or Banach space. Viewing
`PaperLib.Dynamics.regDomain f = {x | ContDiffAt ℝ 1 f x}` as a boundaryless open submanifold of
`E`, we package `TauCeti`'s `maximalIntegralCurveInterval` and `maximalIntegralCurve` into
`PaperLib.Dynamics.localFlowInterval` and `PaperLib.Dynamics.localFlow` and establish their
complete ODE, cocycle, openness, joint `C¹` smoothness, uniqueness, time-reversal,
compact-trapping, and global-flow compatibility APIs.

## Main declarations

- `PaperLib.Dynamics.regDomain`, `PaperLib.Dynamics.localFlowInterval`,
  `PaperLib.Dynamics.localFlow`: canonical open `C¹` regularity domain and maximal local flow of
  any vector field `f : E → E`.
- `PaperLib.Dynamics.hasDerivAt_localFlow`,
  `PaperLib.Dynamics.hasDerivAt_comp_orbitalDeriv_localFlow`, `PaperLib.Dynamics.localFlow_add`,
  `PaperLib.Dynamics.mem_localFlowInterval_localFlow_iff`,
  `PaperLib.Dynamics.localFlow_neg_apply_localFlow`: ODE, observable chain rule, and partial-flow
  cocycle.
- `PaperLib.Dynamics.isOpen_localFlowDomain`, `PaperLib.Dynamics.contDiffAt_localFlow`,
  `PaperLib.Dynamics.continuousAt_localFlow`: open natural domain and joint `C¹` smoothness on
  Banach spaces.
- `PaperLib.Dynamics.subset_and_eqOn_localFlow_of_isOpen_ordConnected`,
  `PaperLib.Dynamics.Ico_subset_and_eqOn_localFlow`,
  `PaperLib.Dynamics.Ici_subset_and_eqOn_localFlow`,
  `PaperLib.Dynamics.Icc_subset_localFlowInterval_of_isCompact`,
  `PaperLib.Dynamics.Ici_subset_localFlowInterval_of_isCompact`,
  `PaperLib.Dynamics.localFlowInterval_eq_univ_of_isCompact`: uniqueness, forward comparison, and
  compact trapping.
- `PaperLib.Dynamics.localFlowInterval_eq_univ_of_isFlowOf`,
  `PaperLib.Dynamics.localFlow_eq_of_isFlowOf`: global-flow compatibility.
- `PaperLib.Dynamics.localFlow_id_eq_exp`,
  `PaperLib.Dynamics.not_mem_regDomain_abs_zero_and_localFlowInterval_eq_empty`: explicit examples
  for `x' = x` (global exponential flow) and `y ↦ |y|` at `0` (empty existence interval at a
  non-`C¹` point).
-/

public section

open Dynamics Filter Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace PaperLib.Dynamics

section LocalFlowAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical `C¹` regularity domain `{x | ContDiffAt ℝ 1 f x}` of `f : E → E`. -/
@[expose]
def regDomain (f : E → E) : Set E := {x | ContDiffAt ℝ 1 f x}

/-- Definitional expansion of `PaperLib.Dynamics.regDomain`. -/
theorem regDomain_def (f : E → E) : regDomain f = {x | ContDiffAt ℝ 1 f x} := rfl

/-- Membership in `PaperLib.Dynamics.regDomain` is `C¹` regularity at `x`. -/
@[simp, grind =]
theorem mem_regDomain_iff {f : E → E} {x : E} : x ∈ regDomain f ↔ ContDiffAt ℝ 1 f x := Iff.rfl

/-- The `C¹` regularity domain `regDomain f` is open in `E`. -/
theorem isOpen_regDomain (f : E → E) : IsOpen (regDomain f) :=
  isOpen_iff_mem_nhds.mpr fun _ hx ↦ ContDiffAt.eventually hx (by simp)

/-- Every vector field `f : E → E` is `C¹` on `regDomain f`. -/
theorem contDiffOn_regDomain (f : E → E) : ContDiffOn ℝ 1 f (regDomain f) :=
  fun _ hx ↦ (mem_regDomain_iff.mp hx).contDiffWithinAt

/-- For a globally `C¹` vector field, `regDomain f` is all of `E`. -/
theorem regDomain_eq_univ_of_contDiff {f : E → E} (hf : ContDiff ℝ 1 f) : regDomain f = univ :=
  eq_univ_of_forall fun _ ↦ mem_regDomain_iff.mpr hf.contDiffAt

/-- Pointwise negation preserves `regDomain`. -/
@[simp]
theorem regDomain_neg (f : E → E) : regDomain (fun x ↦ -f x) = regDomain f := by
  ext x; simp only [mem_regDomain_iff]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Function negation preserves `regDomain`. -/
@[simp]
theorem regDomain_neg_pi (f : E → E) : regDomain (-f) = regDomain f := regDomain_neg f

private abbrev regSubmanifold (f : E → E) : Opens E := ⟨regDomain f, isOpen_regDomain f⟩

private abbrev regVectorField (f : E → E) (x : regSubmanifold f) : TangentSpace 𝓘(ℝ, E) x := f x.1

private theorem contMDiff_regVectorField (f : E → E) :
    CMDiff 1 (fun x : regSubmanifold f ↦
      (⟨x, regVectorField f x⟩ : TangentBundle 𝓘(ℝ, E) (regSubmanifold f))) := by
  let M : Opens E := regSubmanifold f
  intro x; rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x
  have hcoord : (fun y : M ↦ (tr ⟨y, regVectorField f y⟩).2) =ᶠ[𝓝 x] (fun y : M ↦ f y.1) := by
    filter_upwards [tr.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E _ x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E)) (U := M) x] with y hy hsymm
    rw [← tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (regVectorField f y)]
    let z : E := tr.continuousLinearMapAt ℝ y (regVectorField f y)
    have hz := hsymm z
    have hmodel :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      exact DFunLike.congr_fun
        (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E)) (x : E) (y : E) (y : E)) z
    rw [tr.symmL_continuousLinearMapAt hy (regVectorField f y), hmodel,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz
    exact hz.symm
  exact ((mem_regDomain_iff.mp x.2).contMDiffAt.comp x
    (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := M) x)).congr_of_eventuallyEq hcoord

/-- The maximal open interval of existence `J(x)` of `γ' = f ∘ γ` inside `regDomain f` starting at
`x` at time `0` (and `∅` if `x ∉ regDomain f`). -/
noncomputable def localFlowInterval (f : E → E) (x : E) : Set ℝ :=
  let _ := Classical.dec (x ∈ regDomain f)
  if hx : x ∈ regDomain f then
    maximalIntegralCurveInterval (regVectorField f) (⟨x, hx⟩ : regSubmanifold f)
  else ∅

/-- The maximal local flow `φ_t(x)` of `f : E → E` inside `regDomain f`, extended by `x` outside
`localFlowInterval f x`. -/
noncomputable def localFlow (f : E → E) (t : ℝ) (x : E) : E :=
  let _ := Classical.dec (x ∈ regDomain f)
  if hx : x ∈ regDomain f then
    Subtype.val (maximalIntegralCurve (regVectorField f) (⟨x, hx⟩ : regSubmanifold f) t)
  else x

private lemma localFlowInterval_eq_of_mem {f : E → E} {x : E} (hx : x ∈ regDomain f) :
    localFlowInterval f x = maximalIntegralCurveInterval (regVectorField f) ⟨x, hx⟩ := by
  simp [localFlowInterval, hx]

private lemma localFlow_eq_of_mem_regDomain {f : E → E} {x : E} (hx : x ∈ regDomain f) (t : ℝ) :
    localFlow f t x =
      Subtype.val (maximalIntegralCurve (regVectorField f) (⟨x, hx⟩ : regSubmanifold f) t) := by
  simp [localFlow, hx]

/-- The maximal local-flow interval `localFlowInterval f x` is open in `ℝ`. -/
theorem isOpen_localFlowInterval (f : E → E) (x : E) : IsOpen (localFlowInterval f x) := by
  by_cases hx : x ∈ regDomain f
  · rw [localFlowInterval_eq_of_mem hx]; exact isOpen_maximalIntegralCurveInterval
  · simp [localFlowInterval, hx]

/-- The maximal local-flow interval `localFlowInterval f x` is order-connected. -/
theorem ordConnected_localFlowInterval (f : E → E) (x : E) :
    (localFlowInterval f x).OrdConnected := by
  by_cases hx : x ∈ regDomain f
  · rw [localFlowInterval_eq_of_mem hx]; exact ordConnected_maximalIntegralCurveInterval
  · simp [localFlowInterval, hx, ordConnected_empty]

/-- Any point with nonempty `localFlowInterval f x` belongs to `regDomain f`. -/
theorem mem_regDomain_of_mem_localFlowInterval {f : E → E} {x : E} {t : ℝ}
    (ht : t ∈ localFlowInterval f x) : x ∈ regDomain f := by
  by_contra hx; simp [localFlowInterval, hx] at ht

/-- Time `0` belongs to `localFlowInterval f x` whenever any time does. -/
theorem zero_mem_localFlowInterval_of_mem {f : E → E} {x : E} {t : ℝ}
    (ht : t ∈ localFlowInterval f x) : (0 : ℝ) ∈ localFlowInterval f x := by
  have hx := mem_regDomain_of_mem_localFlowInterval ht
  rw [localFlowInterval_eq_of_mem hx] at ht ⊢
  exact zero_mem_maximalIntegralCurveInterval_of_mem ht

/-- On a Banach space, `0 ∈ localFlowInterval f x` whenever `f` is `C¹` at `x`. -/
theorem zero_mem_localFlowInterval [CompleteSpace E] {f : E → E} {x : E}
    (hx : ContDiffAt ℝ 1 f x) : (0 : ℝ) ∈ localFlowInterval f x := by
  rw [localFlowInterval_eq_of_mem (mem_regDomain_iff.mpr hx)]
  exact zero_mem_maximalIntegralCurveInterval (contMDiff_regVectorField f).contMDiffAt

/-- On a Banach space, `0 ∈ localFlowInterval f x` if and only if `f` is `C¹` at `x`. -/
theorem zero_mem_localFlowInterval_iff [CompleteSpace E] {f : E → E} {x : E} :
    (0 : ℝ) ∈ localFlowInterval f x ↔ ContDiffAt ℝ 1 f x :=
  ⟨fun h ↦ mem_regDomain_iff.mp (mem_regDomain_of_mem_localFlowInterval h),
    zero_mem_localFlowInterval⟩

/-- At time `0`, the local flow fixes every point. -/
@[simp]
theorem localFlow_zero (f : E → E) (x : E) : localFlow f 0 x = x := by
  by_cases hx : x ∈ regDomain f
  · rw [localFlow_eq_of_mem_regDomain hx, maximalIntegralCurve_zero]
  · simp [localFlow, hx]

/-- Outside `localFlowInterval f x`, `localFlow f t x` takes the junk value `x`. -/
@[simp]
theorem localFlow_eq_of_not_mem {f : E → E} {t : ℝ} {x : E} (ht : t ∉ localFlowInterval f x) :
    localFlow f t x = x := by
  by_cases hx : x ∈ regDomain f
  · rw [localFlowInterval_eq_of_mem hx] at ht
    rw [localFlow_eq_of_mem_regDomain hx, maximalIntegralCurve_eq_of_not_mem ht]
  · simp [localFlow, hx]

/-- Along `localFlowInterval f x`, `localFlow f t x` remains in `regDomain f`. -/
theorem localFlow_mem_regDomain {f : E → E} {t : ℝ} {x : E} (ht : t ∈ localFlowInterval f x) :
    localFlow f t x ∈ regDomain f := by
  have hx := mem_regDomain_of_mem_localFlowInterval ht
  rw [localFlow_eq_of_mem_regDomain hx]; exact (maximalIntegralCurve (regVectorField f) ⟨x, hx⟩ t).2

private lemma hasDerivWithinAt_val_of_isMIntegralCurveOn {f : E → E} {s : Set ℝ}
    {γM : ℝ → regSubmanifold f}
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM (regVectorField f) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ (γM r : E)) (f (γM t : E)) s t := by
  have hpush := hγ.map_of_mfderiv_eq (f := (Subtype.val : regSubmanifold f → E))
    (W := fun x : E ↦ (f x : TangentSpace 𝓘(ℝ, E) x))
    (fun _ _ ↦ (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := regSubmanifold f)).mdifferentiableAt
      one_ne_zero)
    (fun r _ ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, E)) (γM r) (f (γM r : E)))
  exact (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) t ht

private lemma isMIntegralCurveOn_lift_of_hasDerivWithinAt {f : E → E} {s : Set ℝ} {γ : ℝ → E}
    (hmem : ∀ t ∈ s, γ t ∈ regDomain f)
    (hderiv : ∀ t ∈ s, HasDerivWithinAt γ (f (γ t)) s t) {x₀ : E} (hx₀ : x₀ ∈ regDomain f)
    [DecidablePred (· ∈ regDomain f)] :
    let γM : ℝ → regSubmanifold f := fun t ↦ if h : γ t ∈ regDomain f then ⟨γ t, h⟩ else ⟨x₀, hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM (regVectorField f) s := by
  intro γM t ht
  have hγM_val : ∀ r ∈ s, (γM r : E) = γ r := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem r hr)]
  refine ⟨tendsto_subtype_rng.mpr ((hderiv t ht).continuousWithinAt.congr hγM_val (hγM_val t ht)),
    ?_⟩
  have hchart_val : ∀ r ∈ s, writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM r = γ r := fun r hrs ↦ by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hderiv_self : HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (f (γM t : E))) s t := by
    rw [hγM_val t ht, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hderiv t ht).hasFDerivWithinAt
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_self.congr hchart_val (hchart_val t ht)

/-- At every `t ∈ localFlowInterval f x`, `s ↦ localFlow f s x` solves `γ' = f ∘ γ`. -/
theorem hasDerivAt_localFlow {f : E → E} {t : ℝ} {x : E} (ht : t ∈ localFlowInterval f x) :
    HasDerivAt (fun s ↦ localFlow f s x) (f (localFlow f t x)) t := by
  have hx := mem_regDomain_of_mem_localFlowInterval ht
  have htM : t ∈ maximalIntegralCurveInterval (regVectorField f) ⟨x, hx⟩ := by
    rwa [← localFlowInterval_eq_of_mem hx]
  have hdw := hasDerivWithinAt_val_of_isMIntegralCurveOn
    (isMIntegralCurveOn_maximalIntegralCurve (x := (⟨x, hx⟩ : regSubmanifold f))
      (contMDiff_regVectorField f)) htM
  simp_rw [← localFlow_eq_of_mem_regDomain hx, ← localFlowInterval_eq_of_mem hx] at hdw
  exact hdw.hasDerivAt ((isOpen_localFlowInterval f x).mem_nhds ht)

/-- Chain rule for a differentiable scalar observable along `localFlow`. -/
theorem hasDerivAt_comp_orbitalDeriv_localFlow {f : E → E} {u : E → ℝ} {t : ℝ} {x : E}
    (ht : t ∈ localFlowInterval f x) (hu : DifferentiableAt ℝ u (localFlow f t x)) :
    HasDerivAt (fun s ↦ u (localFlow f s x)) (orbitalDeriv f u (localFlow f t x)) t := by
  rw [orbitalDeriv_def]; exact hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_localFlow ht)

/-- Domain-aware cocycle law for `localFlow`. -/
theorem localFlow_add {f : E → E} {t s : ℝ} {x : E}
    (ht : t ∈ localFlowInterval f x) (hts : t + s ∈ localFlowInterval f x) :
    localFlow f (t + s) x = localFlow f s (localFlow f t x) := by
  have hx := mem_regDomain_of_mem_localFlowInterval ht
  have htM : t ∈ maximalIntegralCurveInterval (regVectorField f) ⟨x, hx⟩ := by
    rwa [← localFlowInterval_eq_of_mem hx]
  have htsM : t + s ∈ maximalIntegralCurveInterval (regVectorField f) ⟨x, hx⟩ := by
    rwa [← localFlowInterval_eq_of_mem hx]
  have hft : (⟨localFlow f t x, localFlow_mem_regDomain ht⟩ : regSubmanifold f) =
      maximalIntegralCurve (regVectorField f) ⟨x, hx⟩ t :=
    Subtype.ext (localFlow_eq_of_mem_regDomain hx t)
  rw [localFlow_eq_of_mem_regDomain hx (t + s),
    localFlow_eq_of_mem_regDomain (localFlow_mem_regDomain ht) s, hft,
    TauCeti.maximalIntegralCurve_add (contMDiff_regVectorField f) htM htsM]

/-- Restarting `localFlow` at time `t ∈ localFlowInterval f x` shifts `localFlowInterval` by
`-t`. -/
@[simp]
theorem mem_localFlowInterval_localFlow_iff {f : E → E} {t s : ℝ} {x : E}
    (ht : t ∈ localFlowInterval f x) :
    s ∈ localFlowInterval f (localFlow f t x) ↔ t + s ∈ localFlowInterval f x := by
  have hx := mem_regDomain_of_mem_localFlowInterval ht
  have htM : t ∈ maximalIntegralCurveInterval (regVectorField f) ⟨x, hx⟩ := by
    rwa [← localFlowInterval_eq_of_mem hx]
  have hft : (⟨localFlow f t x, localFlow_mem_regDomain ht⟩ : regSubmanifold f) =
      maximalIntegralCurve (regVectorField f) ⟨x, hx⟩ t :=
    Subtype.ext (localFlow_eq_of_mem_regDomain hx t)
  rw [localFlowInterval_eq_of_mem (localFlow_mem_regDomain ht), localFlowInterval_eq_of_mem hx,
    hft]
  exact TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
    (contMDiff_regVectorField f) htM

/-- Flowing forward for `t ∈ localFlowInterval f x` and then backward for `-t` returns to `x`. -/
theorem localFlow_neg_apply_localFlow {f : E → E} {t : ℝ} {x : E}
    (ht : t ∈ localFlowInterval f x) : localFlow f (-t) (localFlow f t x) = x := by
  have h0 : t + -t ∈ localFlowInterval f x := by
    simpa only [add_neg_cancel] using zero_mem_localFlowInterval_of_mem ht
  rw [← localFlow_add ht h0, add_neg_cancel, localFlow_zero]

/-- On a Banach space, the natural domain `{(x, t) | t ∈ localFlowInterval f x}` is open in
`E × ℝ`. -/
theorem isOpen_localFlowDomain [CompleteSpace E] (f : E → E) :
    IsOpen {p : E × ℝ | p.2 ∈ localFlowInterval f p.1} := by
  have hopenM := TauCeti.isOpen_maximalIntegralCurveFlowDomain (contMDiff_regVectorField f)
  have hmap : IsOpenMap (Prod.map (Subtype.val : regSubmanifold f → E) (id : ℝ → ℝ)) :=
    (isOpen_regDomain f).isOpenMap_subtype_val.prodMap IsOpenMap.id
  have himg : Prod.map (Subtype.val : regSubmanifold f → E) id ''
      TauCeti.maximalIntegralCurveFlowDomain (regVectorField f) =
      {p : E × ℝ | p.2 ∈ localFlowInterval f p.1} := by
    ext ⟨x, t⟩
    simp only [mem_image, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq,
      TauCeti.mem_maximalIntegralCurveFlowDomain, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, _, hys, hyx, hst⟩ ↦ hyx ▸ hst ▸ (localFlowInterval_eq_of_mem y.2).symm ▸ hys,
      fun ht ↦ ⟨⟨x, mem_regDomain_of_mem_localFlowInterval ht⟩, t,
        by rwa [← localFlowInterval_eq_of_mem (mem_regDomain_of_mem_localFlowInterval ht)],
        rfl, rfl⟩⟩
  exact himg ▸ hmap _ hopenM

/-- On a Banach space, `(x, t) ↦ localFlow f t x` is jointly `C¹` at every `(x, t)` with
`t ∈ localFlowInterval f x`. -/
theorem contDiffAt_localFlow [CompleteSpace E] {f : E → E} {x : E} {t : ℝ}
    (ht : t ∈ localFlowInterval f x) :
    ContDiffAt ℝ 1 (fun p : E × ℝ ↦ localFlow f p.2 p.1) (x, t) := by
  have hx := mem_regDomain_of_mem_localFlowInterval ht
  let x₀ : regSubmanifold f := ⟨x, hx⟩
  have htM : (x₀, t) ∈ TauCeti.maximalIntegralCurveFlowDomain (regVectorField f) := by
    rw [TauCeti.mem_maximalIntegralCurveFlowDomain, ← localFlowInterval_eq_of_mem hx]; exact ht
  have hflowM : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 1
      (fun q : regSubmanifold f × ℝ ↦
        Subtype.val (maximalIntegralCurve (regVectorField f) q.1 q.2)) (x₀, t) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := regSubmanifold f)).contMDiffAt.comp (x₀, t)
      ((TauCeti.contMDiffOn_maximalIntegralCurve le_rfl (contMDiff_regVectorField f)).contMDiffAt
        ((TauCeti.isOpen_maximalIntegralCurveFlowDomain (contMDiff_regVectorField f)).mem_nhds htM))
  have hchart_val : ∀ q : regSubmanifold f, extChartAt 𝓘(ℝ, E) x₀ q = q.1 := fun _ ↦ by
    simp [Opens.chartAt_eq]
  have hx₀_chart : extChartAt 𝓘(ℝ, E) x₀ x₀ = x := hchart_val x₀
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) x₀).symm x := by
    rw [← hx₀_chart]
    exact (contMDiffWithinAt_extChartAt_symm_range_self x₀).contMDiffAt
      (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)
  let G : E × ℝ → regSubmanifold f × ℝ := fun p ↦ ((extChartAt 𝓘(ℝ, E) x₀).symm p.1, p.2)
  have hG : ContMDiffAt 𝓘(ℝ, E × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 1 G (x, t) :=
    (hsymm.comp (x, t) contDiff_fst.contMDiff.contMDiffAt).prodMk
      contDiff_snd.contMDiff.contMDiffAt
  have hG_eq : G (x, t) = (x₀, t) := Prod.ext (by
    dsimp only [G]; rw [← hx₀_chart]
    exact (extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀)) rfl
  refine (contMDiffAt_iff_contDiffAt.mp (hflowM.comp_of_eq hG hG_eq)).congr_of_eventuallyEq ?_
  have hnhds : {p : E × ℝ | p.1 ∈ regDomain f} ∈ 𝓝 (x, t) :=
    ((isOpen_regDomain f).preimage continuous_fst).mem_nhds hx
  filter_upwards [hnhds] with ⟨y, s⟩ hy
  dsimp only [Set.mem_ofPred_eq] at hy
  have hsymm_y : (extChartAt 𝓘(ℝ, E) x₀).symm y = ⟨y, hy⟩ := by
    have hy_src : (⟨y, hy⟩ : regSubmanifold f) ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by
      simp [Opens.chartAt_eq]
    have hchart_y : extChartAt 𝓘(ℝ, E) x₀ ⟨y, hy⟩ = y := hchart_val ⟨y, hy⟩
    conv_lhs => rw [← hchart_y]
    exact (extChartAt 𝓘(ℝ, E) x₀).left_inv hy_src
  change localFlow f s y =
    Subtype.val (maximalIntegralCurve (regVectorField f) ((extChartAt 𝓘(ℝ, E) x₀).symm y) s)
  rw [hsymm_y, localFlow_eq_of_mem_regDomain hy]

/-- On a Banach space, `(x, t) ↦ localFlow f t x` is jointly continuous at every `(x, t)` with
`t ∈ localFlowInterval f x`. -/
theorem continuousAt_localFlow [CompleteSpace E] {f : E → E} {x : E} {t : ℝ}
    (ht : t ∈ localFlowInterval f x) :
    ContinuousAt (fun p : E × ℝ ↦ localFlow f p.2 p.1) (x, t) :=
  (contDiffAt_localFlow ht).continuousAt

/-- Any solution `γ` of `γ' = f ∘ γ` staying in `regDomain f` on an open order-connected interval
`I ∋ 0` with `γ 0 = x` is a restriction of `localFlow f · x`. -/
theorem subset_and_eqOn_localFlow_of_isOpen_ordConnected {f : E → E} {x : E} {I : Set ℝ}
    {γ : ℝ → E} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    (hγ0 : γ 0 = x) (hγ : ∀ t ∈ I, γ t ∈ regDomain f ∧ HasDerivAt γ (f (γ t)) t) :
    I ⊆ localFlowInterval f x ∧ EqOn (fun t ↦ localFlow f t x) γ I := by
  classical
  have hx : x ∈ regDomain f := hγ0 ▸ (hγ 0 h0I).1
  let x₀ : regSubmanifold f := ⟨x, hx⟩
  let γM : ℝ → regSubmanifold f := fun s ↦ if h : γ s ∈ regDomain f then ⟨γ s, h⟩ else x₀
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM (regVectorField f) I :=
    isMIntegralCurveOn_lift_of_hasDerivWithinAt (fun s hs ↦ (hγ s hs).1)
      (fun s hs ↦ (hγ s hs).2.hasDerivWithinAt) hx
  have hγM0 : γM 0 = x₀ := by ext; dsimp only [γM, x₀]; rw [dite_eq_left (hγ0 ▸ hx)]; exact hγ0
  have hsubM : I ⊆ maximalIntegralCurveInterval (regVectorField f) x₀ := by
    intro t ht
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hI_open _ (min_rec' (· ∈ I) h0I ht)
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hI_open _ (max_rec' (· ∈ I) h0I ht)
    have ha_mem : min 0 t - ε₀ / 2 ∈ I := hball₀ <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε₀)]
      exact half_lt_self hε₀
    have hb_mem : max 0 t + ε₁ / 2 ∈ I := hball₁ <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε₁)]
      exact half_lt_self hε₁
    exact (hγM_ic.mono (Ioo_subset_Icc_self.trans
      (hI_ord.out ha_mem hb_mem))).subset_maximalIntegralCurveInterval
      ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩ hγM0
      ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  have heqM : EqOn (maximalIntegralCurve (regVectorField f) x₀) γM I :=
    ((isMIntegralCurveOn_maximalIntegralCurve
        (contMDiff_regVectorField f)).mono hsubM).eqOn_of_isPreconnected
      hγM_ic hI_ord.isPreconnected h0I (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun _ _ ↦ (contMDiff_regVectorField f).contMDiffAt)
      (maximalIntegralCurve_zero.trans hγM0.symm)
  rw [localFlowInterval_eq_of_mem hx]
  refine ⟨hsubM, fun t ht ↦ ?_⟩
  dsimp only; rw [localFlow_eq_of_mem_regDomain hx]
  have hval := congrArg Subtype.val (heqM ht)
  dsimp only [γM] at hval; rwa [dite_eq_left (hγ t ht).1] at hval

/-- On a Banach space, any curve `γ` on `[0, T)` (`T > 0`) staying in `regDomain f` with
`γ 0 = x` that is differentiable within `[0, ∞)` at every `t ∈ [0, T)` (right-differentiable at
`0` and two-sided differentiable on `(0, T)`) with derivative `f (γ t)` satisfies
`Ico 0 T ⊆ localFlowInterval f x` and agrees with `localFlow f · x` on `Ico 0 T`. -/
theorem Ico_subset_and_eqOn_localFlow [CompleteSpace E] {f : E → E} {x : E} {T : ℝ} {γ : ℝ → E}
    (hT : 0 < T) (hγ0 : γ 0 = x)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ regDomain f ∧ HasDerivWithinAt γ (f (γ t)) (Ici 0) t) :
    Ico 0 T ⊆ localFlowInterval f x ∧ EqOn (fun t ↦ localFlow f t x) γ (Ico 0 T) := by
  obtain ⟨J, δ, hJo, hJord, h0J, hδ0, hδsol, -, hIco, -⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_regDomain f) (contDiffOn_regDomain f)
      (hγ0 ▸ (hγ 0 ⟨le_rfl, hT⟩).1)
  obtain ⟨hJsub, heq_δ⟩ :=
    subset_and_eqOn_localFlow_of_isOpen_ordConnected hJo hJord h0J hδ0 hδsol
  obtain ⟨hsubJ, heq_γ⟩ := hIco T γ hT hγ0 hγ
  exact ⟨hsubJ.trans hJsub, fun t ht ↦ (heq_δ (hsubJ ht)).trans (heq_γ ht).symm⟩

/-- On a Banach space, any curve `γ` on `[0, ∞)` staying in `regDomain f` with `γ 0 = x` that is
differentiable within `[0, ∞)` at every `t ≥ 0` (right-differentiable at `0` and two-sided
differentiable on `(0, ∞)`) with derivative `f (γ t)` satisfies `Ici 0 ⊆ localFlowInterval f x` and
agrees with `localFlow f · x` on `Ici 0`. -/
theorem Ici_subset_and_eqOn_localFlow [CompleteSpace E] {f : E → E} {x : E} {γ : ℝ → E}
    (hγ0 : γ 0 = x)
    (hγ : ∀ t ∈ Ici 0, γ t ∈ regDomain f ∧ HasDerivWithinAt γ (f (γ t)) (Ici 0) t) :
    Ici 0 ⊆ localFlowInterval f x ∧ EqOn (fun t ↦ localFlow f t x) γ (Ici 0) := by
  have hstep : ∀ t ≥ 0, t ∈ localFlowInterval f x ∧ localFlow f t x = γ t := fun t ht ↦ by
    have h := Ico_subset_and_eqOn_localFlow (T := t + 1) (by linarith) hγ0 fun s hs ↦ hγ s hs.1
    exact ⟨h.1 ⟨ht, by linarith⟩, h.2 ⟨ht, by linarith⟩⟩
  exact ⟨fun t ht ↦ (hstep t ht).1, fun t ht ↦ (hstep t ht).2⟩

/-- A global integral curve `γ : ℝ → E` staying in `regDomain f` with `γ 0 = x` forces
`localFlowInterval f x = univ` and `localFlow f t x = γ t` for all `t`. -/
theorem localFlowInterval_eq_univ_and_eq_of_hasDerivAt {f : E → E} {x : E} {γ : ℝ → E}
    (hγ0 : γ 0 = x) (hγ : ∀ t : ℝ, γ t ∈ regDomain f ∧ HasDerivAt γ (f (γ t)) t) :
    localFlowInterval f x = univ ∧ ∀ t : ℝ, localFlow f t x = γ t := by
  have h := subset_and_eqOn_localFlow_of_isOpen_ordConnected isOpen_univ ordConnected_univ
    (mem_univ 0) hγ0 fun t _ ↦ hγ t
  exact ⟨eq_univ_iff_forall.mpr fun t ↦ h.1 (mem_univ t), fun t ↦ h.2 (mem_univ t)⟩

/-- At any `C¹` equilibrium `f x = 0`, `localFlowInterval f x = univ` and `localFlow f t x = x`. -/
theorem localFlow_eq_of_equilibrium {f : E → E} {x : E} (hx : ContDiffAt ℝ 1 f x) (hf0 : f x = 0) :
    localFlowInterval f x = univ ∧ ∀ t : ℝ, localFlow f t x = x :=
  localFlowInterval_eq_univ_and_eq_of_hasDerivAt rfl fun t ↦
    ⟨mem_regDomain_iff.mpr hx, hf0 ▸ hasDerivAt_const t x⟩

private lemma neg_mem_and_localFlow_neg_of_mem {f : E → E} {t : ℝ} {x : E}
    (ht : -t ∈ localFlowInterval f x) :
    t ∈ localFlowInterval (fun y ↦ -f y) x ∧
      localFlow (fun y ↦ -f y) t x = localFlow f (-t) x := by
  let I : Set ℝ := (fun r : ℝ ↦ -r) ⁻¹' localFlowInterval f x
  have hI_ord : I.OrdConnected := ⟨fun _ ha _ hb _ hr ↦
    (ordConnected_localFlowInterval f x).out hb ha ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩⟩
  have h0I : (0 : ℝ) ∈ I := by
    simpa only [I, mem_preimage, neg_zero] using zero_mem_localFlowInterval_of_mem ht
  have huniq := subset_and_eqOn_localFlow_of_isOpen_ordConnected (f := fun y ↦ -f y) (x := x)
    (γ := fun s ↦ localFlow f (-s) x) ((isOpen_localFlowInterval f x).preimage continuous_neg)
    hI_ord h0I (by simp only [neg_zero, localFlow_zero]) fun r hr ↦ by
      rw [regDomain_neg]
      exact ⟨localFlow_mem_regDomain hr, by
        simpa only [Function.comp_def, neg_one_smul] using
          (hasDerivAt_localFlow hr).scomp r (hasDerivAt_neg r)⟩
  exact ⟨huniq.1 ht, huniq.2 ht⟩

/-- Time-reversal symmetry for `localFlowInterval`. -/
@[simp]
theorem mem_localFlowInterval_neg_iff {f : E → E} {t : ℝ} {x : E} :
    t ∈ localFlowInterval (fun y ↦ -f y) x ↔ -t ∈ localFlowInterval f x :=
  ⟨fun h ↦ by simpa only [neg_neg] using
    (neg_mem_and_localFlow_neg_of_mem (f := fun y ↦ -f y) (t := -t) (x := x)
      (by simpa only [neg_neg] using h)).1,
    fun h ↦ (neg_mem_and_localFlow_neg_of_mem h).1⟩

/-- Time-reversal symmetry for `localFlowInterval (-f)`. -/
@[simp]
theorem mem_localFlowInterval_neg_pi_iff {f : E → E} {t : ℝ} {x : E} :
    t ∈ localFlowInterval (-f) x ↔ -t ∈ localFlowInterval f x := mem_localFlowInterval_neg_iff

/-- Time-reversal symmetry for `localFlow`. -/
@[simp]
theorem localFlow_neg (f : E → E) (t : ℝ) (x : E) :
    localFlow (fun y ↦ -f y) t x = localFlow f (-t) x := by
  by_cases ht : -t ∈ localFlowInterval f x
  · exact (neg_mem_and_localFlow_neg_of_mem ht).2
  · have ht' : t ∉ localFlowInterval (fun y ↦ -f y) x := by rwa [mem_localFlowInterval_neg_iff]
    rw [localFlow_eq_of_not_mem ht', localFlow_eq_of_not_mem ht]

/-- Time-reversal symmetry for `localFlow (-f)`. -/
@[simp]
theorem localFlow_neg_pi (f : E → E) (t : ℝ) (x : E) : localFlow (-f) t x = localFlow f (-t) x :=
  localFlow_neg f t x

private lemma isCompact_preimage_regSubmanifold {f : E → E} {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ regDomain f) :
    IsCompact ((Subtype.val : regSubmanifold f → E) ⁻¹' K) := by
  refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
  convert hK using 1; ext y
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hKU hy, hy⟩⟩

/-- **Compact trapping on `[0, T]`**: if `localFlow f · x` stays inside a compact subset
`K ⊆ regDomain f` on `localFlowInterval f x ∩ Icc 0 T` (`0 ≤ T`), then
`Icc 0 T ⊆ localFlowInterval f x`. -/
theorem Icc_subset_localFlowInterval_of_isCompact [CompleteSpace E] {f : E → E} {x : E}
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ regDomain f) (hx : x ∈ regDomain f)
    {T : ℝ} (hT : 0 ≤ T)
    (hmaps : MapsTo (fun t ↦ localFlow f t x) (localFlowInterval f x ∩ Icc 0 T) K) :
    Icc 0 T ⊆ localFlowInterval f x := by
  rcases eq_or_lt_of_le hT with rfl | -
  · rw [Icc_self, singleton_subset_iff]; exact zero_mem_localFlowInterval (mem_regDomain_iff.mp hx)
  by_contra hnot
  let J : Set ℝ := maximalIntegralCurveInterval (regVectorField f) ⟨x, hx⟩
  rw [localFlowInterval_eq_of_mem hx] at hnot hmaps
  have hvM := contMDiff_regVectorField f
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hbdd : BddAbove J := by
    by_contra hunb; refine hnot fun t ht ↦ ?_
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact ordConnected_maximalIntegralCurveInterval.out h0J hs ⟨ht.1, hts.le⟩
  have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
  have hb_le_T : sSup J ≤ T := by
    by_contra hTlt; refine hnot fun t ht ↦ ?_
    obtain ⟨s, hs, hTs, -⟩ := hlub.exists_between (not_le.mp hTlt)
    exact ordConnected_maximalIntegralCurveInterval.out h0J hs ⟨ht.1, ht.2.trans hTs.le⟩
  obtain ⟨a, ha, hb0, hIoo⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
  obtain ⟨t, htIoo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
    (eventually_notMem_nhdsLT_maximalIntegralCurve hvM hlub
      (isCompact_preimage_regSubmanifold hK hKU))).exists
  have ht_mem : localFlow f t x ∈ K :=
    hmaps ⟨hIoo ⟨ha.trans htIoo.1, htIoo.2⟩, ⟨htIoo.1.le, htIoo.2.le.trans hb_le_T⟩⟩
  rw [localFlow_eq_of_mem_regDomain hx] at ht_mem; exact htK ht_mem

/-- **Forward compact trapping on `[0, ∞)`**: if `localFlow f · x` stays inside a compact subset
`K ⊆ regDomain f` on `localFlowInterval f x ∩ Ici 0`, then `Ici 0 ⊆ localFlowInterval f x`. -/
theorem Ici_subset_localFlowInterval_of_isCompact [CompleteSpace E] {f : E → E} {x : E}
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ regDomain f) (hx : x ∈ regDomain f)
    (hmaps : MapsTo (fun t ↦ localFlow f t x) (localFlowInterval f x ∩ Ici 0) K) :
    Ici 0 ⊆ localFlowInterval f x := by
  rw [localFlowInterval_eq_of_mem hx]
  refine Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo
    (contMDiff_regVectorField f) (isCompact_preimage_regSubmanifold hK hKU) fun t ht ↦ ?_
  change Subtype.val (maximalIntegralCurve (regVectorField f) (⟨x, hx⟩ : regSubmanifold f) t) ∈ K
  rw [← localFlow_eq_of_mem_regDomain hx]
  exact hmaps ⟨by rw [localFlowInterval_eq_of_mem hx]; exact ht.1, ht.2⟩

/-- **Two-sided compact trapping**: if `localFlow f · x` stays inside a compact subset
`K ⊆ regDomain f` on `localFlowInterval f x`, then `localFlowInterval f x = univ`. -/
theorem localFlowInterval_eq_univ_of_isCompact [CompleteSpace E] {f : E → E} {x : E}
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ regDomain f) (hx : x ∈ regDomain f)
    (hmaps : MapsTo (fun t ↦ localFlow f t x) (localFlowInterval f x) K) :
    localFlowInterval f x = univ := by
  rw [localFlowInterval_eq_of_mem hx]
  refine maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo
    (contMDiff_regVectorField f) (isCompact_preimage_regSubmanifold hK hKU) fun t ht ↦ ?_
  change Subtype.val (maximalIntegralCurve (regVectorField f) (⟨x, hx⟩ : regSubmanifold f) t) ∈ K
  rw [← localFlow_eq_of_mem_regDomain hx]
  exact hmaps (by rwa [localFlowInterval_eq_of_mem hx])

/-- If a globally `C¹` vector field `f` generates a global flow `φ`, then
`localFlowInterval f x = univ` for every `x`. -/
theorem localFlowInterval_eq_univ_of_isFlowOf {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (x : E) : localFlowInterval f x = univ :=
  (localFlowInterval_eq_univ_and_eq_of_hasDerivAt (φ.map_zero_apply x) fun t ↦
    ⟨mem_regDomain_iff.mpr hf.contDiffAt, isFlowOf_iff.mp hφ x t⟩).1

/-- If a globally `C¹` vector field `f` generates a global flow `φ`, then `localFlow f t x = φ t x`
for all `t` and `x`. -/
theorem localFlow_eq_of_isFlowOf {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (t : ℝ) (x : E) : localFlow f t x = φ t x :=
  (localFlowInterval_eq_univ_and_eq_of_hasDerivAt (φ.map_zero_apply x) fun s ↦
    ⟨mem_regDomain_iff.mpr hf.contDiffAt, isFlowOf_iff.mp hφ x s⟩).2 t

end LocalFlowAPI

/-! ### Concrete Examples -/

section LocalFlowExamples

/-- The maximal local flow of `x' = x` on `ℝ` is defined on all of `ℝ` and equals
`Real.exp t * x`. -/
theorem localFlow_id_eq_exp (t x : ℝ) :
    localFlowInterval (fun y : ℝ ↦ y) x = univ ∧
      localFlow (fun y : ℝ ↦ y) t x = Real.exp t * x :=
  ⟨localFlowInterval_eq_univ_of_isFlowOf isFlowOf_expFlow contDiff_id x,
    (localFlow_eq_of_isFlowOf isFlowOf_expFlow contDiff_id t x).trans (expFlow_apply t x)⟩

/-- The vector field `y ↦ |y|` fails `C¹` regularity at `0`, so `0 ∉ regDomain abs` and
`localFlowInterval abs 0 = ∅`. -/
theorem not_mem_regDomain_abs_zero_and_localFlowInterval_eq_empty :
    (0 : ℝ) ∉ regDomain (fun y : ℝ ↦ |y|) ∧
      localFlowInterval (fun y : ℝ ↦ |y|) 0 = ∅ := by
  have hnot : (0 : ℝ) ∉ regDomain (fun y : ℝ ↦ |y|) := fun h ↦ by
    have hd := ((mem_regDomain_iff.mp h).differentiableAt one_ne_zero).hasDerivAt
    have hpos : HasDerivWithinAt (fun y : ℝ ↦ |y|) 1 (Ici 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hy ↦ abs_of_nonneg hy) abs_zero
    have hneg : HasDerivWithinAt (fun y : ℝ ↦ |y|) (-1) (Iic 0) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun _ hy ↦ abs_of_nonpos hy) (by simp)
    have h1 := (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hpos.derivWithin (uniqueDiffWithinAt_Ici 0))
    have h2 := (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hneg.derivWithin (uniqueDiffWithinAt_Iic 0))
    linarith
  exact ⟨hnot, eq_empty_iff_forall_notMem.mpr fun _ ht ↦
    hnot (mem_regDomain_of_mem_localFlowInterval ht)⟩

end LocalFlowExamples

end PaperLib.Dynamics
