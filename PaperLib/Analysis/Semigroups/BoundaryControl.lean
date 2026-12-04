module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Abstract Linear Boundary Control Systems and Fattorini Homogenization

Formalizes abstract real linear boundary-initial value problems (BIVPs) and the Fattorini
homogenization method (Fattorini 1968; Curtain–Zwart, Ch. 10) on real Banach spaces `Z` (state)
and `U` (boundary control):

1. `IsW1pInterval`: interval Sobolev class `W^{1,p}(0, T; U)` with `L¹` integrability, FTC on
   `[0, T]`, linearity, CLM postcomposition, and `C¹` / `HasDerivAt` constructors.
2. `BoundaryControlOperator`: bundles `Amax`, `Bop`, `dom_le`, `S`, `generator_eq`, lifting `D₀`,
   and bounded `opD₀ = Amax ∘ D₀`, with closed-graph constructor `ofIsClosed` and kernel/domain API.
3. Bochner–Duhamel `L¹` regularity: integrability of `s ↦ S.realOperator (t - s) (g s)`,
   continuity on `[0, T]` via DCT, and closed-graph integrated Cauchy identity.
4. `IsBIVPClassicalSolution`, `bivpMildSolution`, `IsBIVPMildSolution`, Fattorini trick,
   mild well-posedness (`prop:semigroups-bcp-well-posed`), and sharp/separated Fattorini error
   estimators (`cor:semigroups-bcp-error-estimator`).
5. `diagBoundaryControlOperator`: infinite-dimensional witness on `ℓ²(ℕ; ℝ)` with `opD₀ = 0`,
   `S.HasGrowthBound (-1) 1`, `D₀ 1 ≠ 0`, and nontrivial `IsBIVPMildSolution` bound.

## Main declarations

* `SemigroupTheory.IsW1pInterval`, `SemigroupTheory.BoundaryControlOperator`,
  `SemigroupTheory.BoundaryControlOperator.ofIsClosed`,
  `SemigroupTheory.BoundaryControlOperator.opD₀`,
  `SemigroupTheory.BoundaryControlOperator.kerSubmodule`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.integrableOn_realOperator_sub`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.continuousOn_duhamel_of_integrableOn`.
* `SemigroupTheory.IsBIVPClassicalSolution`,
  `SemigroupTheory.BoundaryControlOperator.bivpMildSolution`,
  `SemigroupTheory.IsBIVPMildSolution`, `SemigroupTheory.BoundaryControlOperator.wellPosed`.
* `SemigroupTheory.IsBIVPMildSolution.norm_sub_le`,
  `SemigroupTheory.BoundaryControlOperator.norm_bivpMildSolution_sub_le_opNorm`.
* `SemigroupTheory.diagBoundaryControlOperator`.
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace SemigroupTheory
open TauCeti TauCeti.Semigroups
/-! ### 1. Sobolev interval regularity `IsW1pInterval` -/
section W1pInterval
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {p : ℝ≥0∞} {T : ℝ} {u u' v v' : ℝ → U}

/-- Interval Sobolev class `W^{1,p}(0, T; U)` with continuous representative on `[0, T]`. -/
def IsW1pInterval (p : ℝ≥0∞) (T : ℝ) (u u' : ℝ → U) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ MemLp u p (volume.restrict (Ioo 0 T)) ∧
    MemLp u' p (volume.restrict (Ioo 0 T)) ∧
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1
theorem isW1pInterval_def (p : ℝ≥0∞) (T : ℝ) (u u' : ℝ → U) : IsW1pInterval p T u u' =
    (ContinuousOn u (Icc 0 T) ∧ MemLp u p (volume.restrict (Ioo 0 T)) ∧
      MemLp u' p (volume.restrict (Ioo 0 T)) ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1) := by rw [IsW1pInterval]
@[simp, grind =]
theorem isW1pInterval_iff : IsW1pInterval p T u u' ↔
    ContinuousOn u (Icc 0 T) ∧ MemLp u p (volume.restrict (Ioo 0 T)) ∧
      MemLp u' p (volume.restrict (Ioo 0 T)) ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1 := Iff.rfl
theorem IsW1pInterval.completeSpace (hu : IsW1pInterval p T u u') : CompleteSpace U :=
  hu.2.2.2.completeSpace
theorem IsW1pInterval.continuousOn (hu : IsW1pInterval p T u u') : ContinuousOn u (Icc 0 T) := hu.1
theorem IsW1pInterval.memLp (hu : IsW1pInterval p T u u') :
    MemLp u p (volume.restrict (Ioo 0 T)) := hu.2.1
theorem IsW1pInterval.memLp_deriv (hu : IsW1pInterval p T u u') :
    MemLp u' p (volume.restrict (Ioo 0 T)) := hu.2.2.1
theorem IsW1pInterval.hasWeakLineDerivOn (hu : IsW1pInterval p T u u') :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1 := hu.2.2.2

/-- For `1 ≤ p`, the weak derivative `u'` is Bochner integrable on `(0, T)`. -/
theorem IsW1pInterval.integrableOn_deriv (hu : IsW1pInterval p T u u') (hp : 1 ≤ p) :
    IntegrableOn u' (Ioo 0 T) volume :=
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  hu.memLp_deriv.integrable hp
theorem IsW1pInterval.integrableOn_Ioc_deriv (hu : IsW1pInterval p T u u') (hp : 1 ≤ p) :
    IntegrableOn u' (Ioc 0 T) volume :=
  Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo (hu.integrableOn_deriv hp)
theorem IsW1pInterval.integrableOn_Ioc (hu : IsW1pInterval p T u u') (hp : 1 ≤ p) :
    IntegrableOn u (Ioc 0 T) volume :=
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo (hu.memLp.integrable hp)
theorem IsW1pInterval.intervalIntegrable_deriv (hu : IsW1pInterval p T u u') (hp : 1 ≤ p)
    (hT : 0 ≤ T) : IntervalIntegrable u' volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (hu.integrableOn_deriv hp)

/-- Fundamental theorem of calculus for `IsW1pInterval`: `∫ r in s..t, u' r = u t - u s`. -/
theorem IsW1pInterval.integral_eq_sub (hu : IsW1pInterval p T u u') (hp : 1 ≤ p) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : ∫ r in s..t, u' r = u t - u s :=
  hu.hasWeakLineDerivOn.integral_eq_sub (hu.integrableOn_deriv hp) hu.continuousOn
    EventuallyEq.rfl hs ht
theorem IsW1pInterval.congr_ae_deriv (hu : IsW1pInterval p T u u')
    (h : u' =ᵐ[volume.restrict (Ioo 0 T)] v') : IsW1pInterval p T u v' :=
  ⟨hu.continuousOn, hu.memLp, hu.memLp_deriv.ae_eq h, hu.hasWeakLineDerivOn.congr_ae_deriv h⟩
theorem isW1pInterval_zero [CompleteSpace U] (p : ℝ≥0∞) (T : ℝ) : IsW1pInterval p T (0 : ℝ → U) 0 :=
  ⟨continuousOn_const, MemLp.zero, MemLp.zero, hasWeakLineDerivOn_zero⟩
theorem isW1pInterval_const [CompleteSpace U] (p : ℝ≥0∞) (T : ℝ) (c : U) :
    IsW1pInterval p T (fun _ ↦ c) 0 :=
  ⟨continuousOn_const, continuousOn_const.memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self p, MemLp.zero, hasWeakLineDerivOn_const c⟩
theorem IsW1pInterval.add (hu : IsW1pInterval p T u u') (hv : IsW1pInterval p T v v') :
    IsW1pInterval p T (u + v) (u' + v') :=
  ⟨hu.continuousOn.add hv.continuousOn, hu.memLp.add hv.memLp,
    hu.memLp_deriv.add hv.memLp_deriv, hu.hasWeakLineDerivOn.add hv.hasWeakLineDerivOn⟩
theorem IsW1pInterval.smul (hu : IsW1pInterval p T u u') (c : ℝ) :
    IsW1pInterval p T (c • u) (c • u') :=
  ⟨hu.continuousOn.const_smul c, hu.memLp.const_smul c, hu.memLp_deriv.const_smul c,
    hu.hasWeakLineDerivOn.const_smul c⟩
theorem IsW1pInterval.neg (hu : IsW1pInterval p T u u') : IsW1pInterval p T (-u) (-u') :=
  ⟨hu.continuousOn.neg, hu.memLp.neg, hu.memLp_deriv.neg, hu.hasWeakLineDerivOn.neg⟩
theorem IsW1pInterval.sub (hu : IsW1pInterval p T u u') (hv : IsW1pInterval p T v v') :
    IsW1pInterval p T (u - v) (u' - v') :=
  ⟨hu.continuousOn.sub hv.continuousOn, hu.memLp.sub hv.memLp,
    hu.memLp_deriv.sub hv.memLp_deriv, hu.hasWeakLineDerivOn.sub hv.hasWeakLineDerivOn⟩
theorem IsW1pInterval.clm_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (hu : IsW1pInterval p T u u') (L : U →L[ℝ] V) :
    IsW1pInterval p T (fun t ↦ L (u t)) (fun t ↦ L (u' t)) :=
  ⟨L.continuous.comp_continuousOn hu.continuousOn, hu.memLp.continuousLinearMap_comp L,
    hu.memLp_deriv.continuousLinearMap_comp L, hu.hasWeakLineDerivOn.clm_comp L⟩

/-- A continuous function on `[0, T]` with continuous derivative `u'` on `(0, T)` lies in
`IsW1pInterval p T u u'`. -/
theorem IsW1pInterval.of_hasDerivAt [CompleteSpace U] (huc : ContinuousOn u (Icc 0 T))
    (hu' : ContinuousOn u' (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t) :
    IsW1pInterval p T u u' := by
  refine ⟨huc, huc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p,
    hu'.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p,
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((huc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hu'.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun t ht ↦ ?_⟩
  simpa using (hd t ht).hasFDerivAt.hasLineDerivAt 1

theorem IsW1pInterval.of_hasDerivWithinAt [CompleteSpace U] (hu' : ContinuousOn u' (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) : IsW1pInterval p T u u' :=
  IsW1pInterval.of_hasDerivAt (fun t ht ↦ (hd t ht).continuousWithinAt) hu' fun t ht ↦
    (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Every `C¹` function on `[0, T]` belongs to `IsW1pInterval p T u (deriv u)`. -/
theorem IsW1pInterval.of_contDiffOn [CompleteSpace U] (hu : ContDiffOn ℝ 1 u (Icc 0 T)) :
    IsW1pInterval p T u (deriv u) := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨hu.continuousOn, hu.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self p, by simp [Ioo_eq_empty_of_le hT], ?_⟩
    exact hasWeakLineDerivOn_of_hasLineDerivAt
      ((hu.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (fun _ hx ↦ False.elim (by simp [Ioo_eq_empty_of_le hT] at hx))
      (fun _ hx ↦ False.elim (by simp [Ioo_eq_empty_of_le hT] at hx))
  · have hdw := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (derivWithin u (Icc 0 T) t) t := fun t ht ↦
      ((hu.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    exact (IsW1pInterval.of_hasDerivAt hu.continuousOn hdw hd).congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ (hd t ht).deriv.symm))

end W1pInterval

/-! ### 2. Abstract boundary control operator `BoundaryControlOperator` -/

/-- Abstract real linear boundary control system on Banach spaces `Z` (state) and `U`
(control). -/
@[ext]
structure BoundaryControlOperator (Z U : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] where
  /-- Maximal linear operator `Amax` on `Z`. -/
  Amax : Z →ₗ.[ℝ] Z
  /-- Boundary operator `Bop` into `U`. -/
  Bop : Z →ₗ.[ℝ] U
  /-- Domain inclusion `Amax.domain ≤ Bop.domain`. -/
  dom_le : Amax.domain ≤ Bop.domain
  /-- Semigroup `S` generated by `Amax|_{\ker Bop}`. -/
  S : StronglyContinuousSemigroup Z
  /-- Identification `S.generator = Amax|_{\ker Bop}`. -/
  generator_eq : S.generator = Amax.domRestrict (Submodule.map Amax.domain.subtype
    (LinearMap.ker (Bop.toFun.comp (Submodule.inclusion dom_le))))
  /-- Continuous linear lifting `D₀ : U →L[ℝ] Z`. -/
  D₀ : U →L[ℝ] Z
  /-- Range of `D₀` lies in `Amax.domain`. -/
  D₀_mem_domain : ∀ u : U, D₀ u ∈ Amax.domain
  /-- Right-inverse property `Bop (D₀ u) = u`. -/
  Bop_D₀ : ∀ u : U, Bop ⟨D₀ u, dom_le (D₀_mem_domain u)⟩ = u
  /-- Continuity of `u ↦ Amax (D₀ u)`. -/
  continuous_Amax_D₀ : Continuous (fun u : U ↦ Amax ⟨D₀ u, D₀_mem_domain u⟩)

namespace BoundaryControlOperator

section OperatorAPI

variable {Z U : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

private def opD₀Linear (Amax : Z →ₗ.[ℝ] Z) (D₀ : U →L[ℝ] Z)
    (D₀_mem_domain : ∀ u : U, D₀ u ∈ Amax.domain) : U →ₗ[ℝ] Z where
  toFun u := Amax ⟨D₀ u, D₀_mem_domain u⟩
  map_add' u v := by
    have hmk : (⟨D₀ (u + v), D₀_mem_domain (u + v)⟩ : Amax.domain) =
        ⟨D₀ u, D₀_mem_domain u⟩ + ⟨D₀ v, D₀_mem_domain v⟩ := by ext; simp [map_add]
    rw [hmk, Amax.map_add]
  map_smul' c u := by
    have hmk : (⟨D₀ (c • u), D₀_mem_domain (c • u)⟩ : Amax.domain) =
        c • ⟨D₀ u, D₀_mem_domain u⟩ := by ext; simp [map_smul]
    rw [hmk, Amax.map_smul, RingHom.id_apply]

/-- Convenience constructor deriving `continuous_Amax_D₀` via `ContinuousLinearMap.ofIsClosedGraph`
when `Amax.IsClosed`. -/
def ofIsClosed (Amax : Z →ₗ.[ℝ] Z) (hAmax : Amax.IsClosed) (Bop : Z →ₗ.[ℝ] U)
    (dom_le : Amax.domain ≤ Bop.domain) (S : StronglyContinuousSemigroup Z)
    (generator_eq : S.generator = Amax.domRestrict (Submodule.map Amax.domain.subtype
      (LinearMap.ker (Bop.toFun.comp (Submodule.inclusion dom_le)))))
    (D₀ : U →L[ℝ] Z) (D₀_mem_domain : ∀ u : U, D₀ u ∈ Amax.domain)
    (Bop_D₀ : ∀ u : U, Bop ⟨D₀ u, dom_le (D₀_mem_domain u)⟩ = u) :
    BoundaryControlOperator Z U :=
  let g := opD₀Linear Amax D₀ D₀_mem_domain
  have hg_closed : IsClosed (g.graph : Set (U × Z)) := by
    have hgraph : (g.graph : Set (U × Z)) =
        (fun p : U × Z ↦ (D₀ p.1, p.2)) ⁻¹' (Amax.graph : Set (Z × Z)) := by
      ext ⟨u, z⟩
      simp only [LinearMap.mem_graph_iff, SetLike.mem_coe, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      exact ⟨fun h ↦ ⟨⟨D₀ u, D₀_mem_domain u⟩, rfl, h.symm⟩, fun ⟨x, hxu, hxz⟩ ↦ by
        have hx : x = ⟨D₀ u, D₀_mem_domain u⟩ := Subtype.ext hxu
        exact (hx ▸ hxz).symm⟩
    rw [hgraph]; exact hAmax.preimage ((D₀.continuous.comp continuous_fst).prodMk continuous_snd)
  { Amax, Bop, dom_le, S, generator_eq, D₀, D₀_mem_domain, Bop_D₀,
    continuous_Amax_D₀ := (ContinuousLinearMap.ofIsClosedGraph hg_closed).continuous }

section OfIsClosedSimp
variable (Amax : Z →ₗ.[ℝ] Z) (hAmax : Amax.IsClosed) (Bop : Z →ₗ.[ℝ] U)
  (dom_le : Amax.domain ≤ Bop.domain) (S : StronglyContinuousSemigroup Z)
  (gen_eq : S.generator = Amax.domRestrict (Submodule.map Amax.domain.subtype
    (LinearMap.ker (Bop.toFun.comp (Submodule.inclusion dom_le)))))
  (D₀ : U →L[ℝ] Z) (hD₀ : ∀ u : U, D₀ u ∈ Amax.domain)
  (hB : ∀ u : U, Bop ⟨D₀ u, dom_le (hD₀ u)⟩ = u)
@[simp] theorem ofIsClosed_Amax :
    (ofIsClosed Amax hAmax Bop dom_le S gen_eq D₀ hD₀ hB).Amax = Amax := by rw [ofIsClosed]
@[simp] theorem ofIsClosed_Bop :
    (ofIsClosed Amax hAmax Bop dom_le S gen_eq D₀ hD₀ hB).Bop = Bop := by rw [ofIsClosed]
@[simp] theorem ofIsClosed_S :
    (ofIsClosed Amax hAmax Bop dom_le S gen_eq D₀ hD₀ hB).S = S := by rw [ofIsClosed]
@[simp] theorem ofIsClosed_D₀ :
    (ofIsClosed Amax hAmax Bop dom_le S gen_eq D₀ hD₀ hB).D₀ = D₀ := by rw [ofIsClosed]
end OfIsClosedSimp

variable (sys : BoundaryControlOperator Z U)

/-- The bounded linear operator `Amax ∘ D₀ : U →L[ℝ] Z` appearing in Fattorini homogenization. -/
def opD₀ : U →L[ℝ] Z where
  toLinearMap := opD₀Linear sys.Amax sys.D₀ sys.D₀_mem_domain
  cont := sys.continuous_Amax_D₀

theorem opD₀_def : (sys.opD₀ : U → Z) = fun u ↦ sys.Amax ⟨sys.D₀ u, sys.D₀_mem_domain u⟩ := by
  ext u; rw [opD₀]; rfl
@[simp, grind =]
theorem opD₀_apply (u : U) : sys.opD₀ u = sys.Amax ⟨sys.D₀ u, sys.D₀_mem_domain u⟩ := by
  rw [opD₀]; rfl

/-- The kernel submodule `D(Amax) ∩ \ker Bop` inside `Z`. -/
def kerSubmodule : Submodule ℝ Z := Submodule.map sys.Amax.domain.subtype
  (LinearMap.ker (sys.Bop.toFun.comp (Submodule.inclusion sys.dom_le)))

@[simp, grind =]
theorem mem_kerSubmodule_iff (z : Z) :
    z ∈ sys.kerSubmodule ↔ ∃ hz : z ∈ sys.Amax.domain, sys.Bop ⟨z, sys.dom_le hz⟩ = 0 := by
  rw [kerSubmodule, Submodule.mem_map]
  exact ⟨fun ⟨⟨_, hy⟩, hyker, rfl⟩ ↦ ⟨hy, LinearMap.mem_ker.mp hyker⟩,
    fun ⟨hz, hBz⟩ ↦ ⟨⟨z, hz⟩, LinearMap.mem_ker.mpr hBz, rfl⟩⟩

theorem kerSubmodule_le_Amax_domain : sys.kerSubmodule ≤ sys.Amax.domain :=
  fun _ hz ↦ ((sys.mem_kerSubmodule_iff _).mp hz).1
theorem generator_domain_eq_kerSubmodule : sys.S.generator.domain = sys.kerSubmodule := by
  rw [sys.generator_eq, LinearPMap.domRestrict_domain,
    inf_eq_left.mpr (Submodule.map_subtype_le _ _), kerSubmodule]

/-- Characterization of `S.generator.domain`: `z ∈ D(A₀)` iff `z ∈ D(Amax)` and `Bop z = 0`. -/
@[grind =]
theorem mem_generator_domain_iff (z : Z) :
    z ∈ sys.S.generator.domain ↔ ∃ hz : z ∈ sys.Amax.domain, sys.Bop ⟨z, sys.dom_le hz⟩ = 0 := by
  rw [sys.generator_domain_eq_kerSubmodule, sys.mem_kerSubmodule_iff]
@[simp, grind =] theorem mem_S_domain_iff (z : Z) :
    z ∈ sys.S.domain ↔ ∃ hz : z ∈ sys.Amax.domain, sys.Bop ⟨z, sys.dom_le hz⟩ = 0 := by
  rw [← sys.S.generator_domain, sys.mem_generator_domain_iff]

theorem mem_Amax_domain_of_mem_generator_domain {z : Z} (hz : z ∈ sys.S.generator.domain) :
    z ∈ sys.Amax.domain := ((sys.mem_generator_domain_iff z).mp hz).1
theorem Bop_eq_zero_of_mem_generator_domain {z : Z} (hz : z ∈ sys.S.generator.domain) :
    sys.Bop ⟨z, sys.dom_le (sys.mem_Amax_domain_of_mem_generator_domain hz)⟩ = 0 :=
  ((sys.mem_generator_domain_iff z).mp hz).2

/-- On `S.generator.domain`, `S.generator` agrees with `Amax`. -/
theorem A₀_eq_Amax (z : sys.S.generator.domain) :
    sys.S.generator z = sys.Amax ⟨(z : Z), sys.mem_Amax_domain_of_mem_generator_domain z.2⟩ := by
  have hle : sys.S.generator ≤ sys.Amax := by rw [sys.generator_eq]; exact LinearPMap.domRestrict_le
  exact hle.2 (x := z) (y := ⟨(z : Z), sys.mem_Amax_domain_of_mem_generator_domain z.2⟩) rfl

/-- Injectivity of the Dirichlet lifting `D₀ : U →L[ℝ] Z`. -/
theorem D₀_injective : Function.Injective sys.D₀ := fun u₁ u₂ h ↦ by
  simpa only [sys.Bop_D₀] using congrArg sys.Bop
    (Subtype.ext h : (⟨sys.D₀ u₁, sys.dom_le (sys.D₀_mem_domain u₁)⟩ : sys.Bop.domain) =
      ⟨sys.D₀ u₂, sys.dom_le (sys.D₀_mem_domain u₂)⟩)

/-- Subtracting `D₀ (Bop z)` projects any `z ∈ D(Amax)` into `D(A₀)`. -/
theorem sub_D₀_Bop_mem_generator_domain (z : sys.Amax.domain) :
    (z : Z) - sys.D₀ (sys.Bop ⟨(z : Z), sys.dom_le z.2⟩) ∈ sys.S.generator.domain := by
  refine (sys.mem_generator_domain_iff _).mpr
    ⟨sys.Amax.domain.sub_mem z.2 (sys.D₀_mem_domain _), ?_⟩
  have hmk : (⟨(z : Z) - sys.D₀ (sys.Bop ⟨(z : Z), sys.dom_le z.2⟩),
      sys.dom_le (sys.Amax.domain.sub_mem z.2 (sys.D₀_mem_domain _))⟩ : sys.Bop.domain) =
      ⟨(z : Z), sys.dom_le z.2⟩ - ⟨sys.D₀ _, sys.dom_le (sys.D₀_mem_domain _)⟩ := Subtype.ext rfl
  rw [hmk, sys.Bop.map_sub, sys.Bop_D₀, sub_self]

/-- Splitting of `Amax`: `Amax z = S.generator (z - D₀ (Bop z)) + opD₀ (Bop z)`. -/
theorem Amax_eq_generator_sub_D₀_Bop_add_opD₀ (z : sys.Amax.domain) :
    sys.Amax z = sys.S.generator ⟨(z : Z) - sys.D₀ (sys.Bop ⟨(z : Z), sys.dom_le z.2⟩),
        sys.sub_D₀_Bop_mem_generator_domain z⟩ + sys.opD₀ (sys.Bop ⟨(z : Z), sys.dom_le z.2⟩) := by
  rw [sys.A₀_eq_Amax ⟨_, sys.sub_D₀_Bop_mem_generator_domain z⟩, opD₀_apply]
  have hmk : (⟨(z : Z) - sys.D₀ (sys.Bop ⟨(z : Z), sys.dom_le z.2⟩),
      sys.mem_Amax_domain_of_mem_generator_domain (sys.sub_D₀_Bop_mem_generator_domain z)⟩ :
      sys.Amax.domain) = z - ⟨sys.D₀ _, sys.D₀_mem_domain _⟩ := Subtype.ext rfl
  rw [hmk, sys.Amax.map_sub, sub_add_cancel]

end OperatorAPI

end BoundaryControlOperator

end SemigroupTheory

/-! ### 3. Bochner–Duhamel `L¹` integrability, continuity, and closed-graph identity on `[0, T]` -/

namespace TauCeti.Semigroups

section L1Duhamel

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private lemma aestronglyMeasurable_realOperator_apply {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (S : StronglyContinuousSemigroup Z) {τ : α → ℝ} {ψ : α → Z}
    (hτ : AEMeasurable τ ν) (hψ : AEStronglyMeasurable ψ ν) :
    AEStronglyMeasurable (fun a ↦ S.realOperator (τ a) (ψ a)) ν := by
  have hjoint := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun a ↦ S.continuous_realOperator_apply (hψ.mk ψ a))
    (fun r ↦ (S.realOperator r).continuous.comp_stronglyMeasurable hψ.stronglyMeasurable_mk)
  refine (hjoint.comp_measurable (hτ.measurable_mk.prodMk measurable_id)).aestronglyMeasurable.congr
    ?_
  filter_upwards [hτ.ae_eq_mk, hψ.ae_eq_mk] with a haτ haψ
  dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]; rw [haτ, haψ]

/-- For `g ∈ L¹(0, T; Z)` and `t ∈ [0, T]`, `s ↦ S(t - s) g(s)` is integrable on `(0, t]`. -/
theorem StronglyContinuousSemigroup.integrableOn_realOperator_sub
    (S : StronglyContinuousSemigroup Z) {T : ℝ} {g : ℝ → Z}
    (hg : IntegrableOn g (Ioc 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (g s)) (Ioc 0 t) volume := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have hg_t := hg.mono_set (Ioc_subset_Ioc_right ht.2)
  have hτ : AEMeasurable (fun s : ℝ ↦ t - s) (volume.restrict (Ioc 0 t)) :=
    (measurable_const.sub measurable_id).aemeasurable
  refine (hg_t.norm.const_mul (M * Real.exp (max ω 0 * T))).mono'
    (aestronglyMeasurable_realOperator_apply S hτ hg_t.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hbd := hb.norm_le_mul_exp_max_zero_mul_of_le (t := t - s) (t₀ := T)
    (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
  exact ((S.realOperator (t - s)).le_opNorm (g s)).trans
    (mul_le_mul_of_nonneg_right hbd (norm_nonneg (g s)))

/-- For `g ∈ L¹(0, T; Z)` and `x : Z`, `t ↦ S(t) x + ∫₀ᵗ S(t - s) g(s) ds` is continuous on
`[0, T]`. -/
theorem StronglyContinuousSemigroup.continuousOn_duhamel_of_integrableOn
    (S : StronglyContinuousSemigroup Z) {T : ℝ} {g : ℝ → Z}
    (hg : IntegrableOn g (Ioc 0 T) volume) (x : Z) :
    ContinuousOn (fun t ↦ S.realOperator t x + ∫ s in Ioc 0 t, S.realOperator (t - s) (g s))
      (Icc 0 T) := by
  refine ((S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self).add fun t₀ ht₀ ↦ ?_
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  let C : ℝ := M * Real.exp (max ω 0 * T)
  let H : ℝ → ℝ → Z := fun t s ↦ (Ioc 0 t).indicator (fun s ↦ S.realOperator (t - s) (g s)) s
  have h_eq : ∀ t ∈ Icc 0 T,
      (∫ s in Ioc 0 t, S.realOperator (t - s) (g s)) = ∫ s in Ioc 0 T, H t s := fun t ht ↦ by
    dsimp only [H]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2)]
  have hmeas : ∀ᶠ t in 𝓝[Icc 0 T] t₀, AEStronglyMeasurable (H t) (volume.restrict (Ioc 0 T)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc, Set.inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
    exact (S.integrableOn_realOperator_sub hg ht).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝[Icc 0 T] t₀, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      ‖H t s‖ ≤ C * ‖g s‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    by_cases hs : s ∈ Ioc 0 t
    · dsimp only [H]; rw [Set.indicator_of_mem hs]
      have hbd := hb.norm_le_mul_exp_max_zero_mul_of_le (t := t - s) (t₀ := T)
        (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
      exact ((S.realOperator (t - s)).le_opNorm (g s)).trans
        (mul_le_mul_of_nonneg_right hbd (norm_nonneg (g s)))
    · dsimp only [H]; rw [Set.indicator_of_notMem hs, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg (g s))
  have hlim : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun t ↦ H t s) (𝓝[Icc 0 T] t₀) (𝓝 (H t₀ s)) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne t₀), ae_restrict_mem measurableSet_Ioc]
      with s hsne hs
    rcases lt_or_gt_of_ne hsne with hst | hts
    · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, H t s = S.realOperator (t - s) (g s) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hst)] with t ht
        dsimp only [H]; rw [Set.indicator_of_mem (⟨hs.1, le_of_lt ht⟩ : s ∈ Ioc 0 t)]
      rw [show H t₀ s = S.realOperator (t₀ - s) (g s) by
        dsimp only [H]; rw [Set.indicator_of_mem (⟨hs.1, hst.le⟩ : s ∈ Ioc 0 t₀)]]
      exact (S.tendsto_realOperator_apply (((continuous_id.sub continuous_const).tendsto
        t₀).mono_left nhdsWithin_le_nhds) tendsto_const_nhds).congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, H t s = 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hts)] with t ht
        dsimp only [H]
        rw [Set.indicator_of_notMem (fun h : s ∈ Ioc 0 t ↦ (not_le_of_gt (mem_Iio.mp ht)) h.2)]
      rw [show H t₀ s = 0 by
        dsimp only [H]
        rw [Set.indicator_of_notMem (fun h : s ∈ Ioc 0 t₀ ↦ (not_le_of_gt hts) h.2)]]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend := tendsto_integral_filter_of_dominated_convergence (fun s ↦ C * ‖g s‖)
    hmeas hbound (hg.norm.const_mul C) hlim
  rw [← h_eq t₀ ht₀] at htend
  exact htend.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (h_eq t ht).symm)

private lemma closed_integral_mem_domain {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {A : Z →ₗ.[ℝ] Z} (hA : A.IsClosed) {φ ψ : ι → Z}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (hmem : ∀ s, (φ s, ψ s) ∈ A.graph) :
    ∃ hdom : (∫ s, φ s ∂μ) ∈ A.domain, A ⟨∫ s, φ s ∂μ, hdom⟩ = ∫ s, ψ s ∂μ := by
  have : CompleteSpace A.graph := hA.isComplete.completeSpace_coe
  let g : ι → A.graph := fun s ↦ ⟨(φ s, ψ s), hmem s⟩
  have hiso : Isometry (Subtype.val : A.graph → Z × Z) := isometry_subtype_coe
  have hg : Integrable g μ := by
    rw [← hiso.lipschitzWith.integrable_comp_iff_of_antilipschitz hiso.antilipschitzWith rfl]
    exact hφ.prodMk hψ
  have hp : (∫ s, (φ s, ψ s) ∂μ) ∈ A.graph :=
    (A.graph.subtypeL.integral_comp_comm hg) ▸ (∫ s, g s ∂μ).property
  rw [integral_pair hφ hψ] at hp
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp hp
  dsimp only at hz1 hz2
  exact ⟨hz1 ▸ z.property, hz2 ▸ congrArg A (Subtype.ext hz1.symm)⟩

private lemma integral_duhamel_of_integrableOn_mem_domain
    (S : StronglyContinuousSemigroup Z) {T : ℝ} {g : ℝ → Z}
    (hg : IntegrableOn g (Ioc 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ hut : (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (g s)) ∈ S.generator.domain,
      S.generator ⟨_, hut⟩ =
        (∫ s in Ioc 0 t, S.realOperator (t - s) (g s)) - ∫ s in Ioc 0 t, g s := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp only [Ioc_self, setIntegral_empty, sub_zero]
    exact ⟨S.generator.domain.zero_mem, S.generator.map_zero⟩
  · obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    have hM : 0 ≤ M := zero_le_one.trans hb.one_le
    let C : ℝ := M * Real.exp (max ω 0 * T)
    let K : ℝ → ℝ → Z := fun r s ↦ if s < r then S.realOperator (r - s) (g s) else 0
    have hg_t := hg.mono_set (Ioc_subset_Ioc_right ht.2)
    let μt : Measure ℝ := volume.restrict (Ioc 0 t)
    have hjoint_meas := aestronglyMeasurable_realOperator_apply S
      (measurable_fst.sub measurable_snd).aemeasurable
      (hg_t.aestronglyMeasurable.comp_snd (μ := μt))
    have hK_eq : Function.uncurry K =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ S.realOperator (p.1 - p.2) (g p.2)) := by
      ext ⟨r, s⟩; simp [K, Set.indicator_apply]
    have hK_int : Integrable (Function.uncurry K) (μt.prod μt) := by
      have hbd : Integrable (fun p : ℝ × ℝ ↦ C * ‖g p.2‖) (μt.prod μt) := by
        simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod (hg_t.norm.const_mul C)
      refine hbd.mono' (by
        rw [hK_eq]
        exact hjoint_meas.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet) ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), p ∈ Ioc 0 t ×ˢ Ioc 0 t := by
        change ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))), _
        rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with ⟨r, s⟩ hrs
      dsimp only [Function.uncurry, K]
      split_ifs with hsr
      · have hbd' := hb.norm_le_mul_exp_max_zero_mul_of_le (t := r - s) (t₀ := T)
          (sub_nonneg.mpr hsr.le) (by linarith [hrs.2.1, hrs.1.2, ht.2])
        exact ((S.realOperator (r - s)).le_opNorm (g s)).trans
          (mul_le_mul_of_nonneg_right hbd' (norm_nonneg (g s)))
      · simpa only [norm_zero] using mul_nonneg (by positivity) (norm_nonneg (g s))
    have houter_eq : (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (g s)) =
        ∫ r in Ioc 0 t, ∫ s in Ioc 0 t, K r s :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [integral_Ioc_eq_integral_Ioo]
        have hsub : Ioo 0 r = Iio r ∩ Ioc 0 t := Set.ext fun s ↦
          ⟨fun h ↦ ⟨h.2, h.1, h.2.le.trans hr.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
        rw [show (fun s ↦ K r s) = (Iio r).indicator (fun s ↦ S.realOperator (r - s) (g s)) from
          funext fun s ↦ by simp [K, Set.indicator_apply],
          integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hsub]
    have hinner_eq : ∀ s ∈ Ioc 0 t,
        (∫ r in Ioc 0 t, K r s) = ∫ u in Ioc 0 (t - s), S.realOperator u (g s) := fun s hs ↦ by
      have hinter : Ioi s ∩ Ioc 0 t = Ioc s t := Set.ext fun r ↦
        ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
      rw [show (fun r ↦ K r s) = (Ioi s).indicator (fun r ↦ S.realOperator (r - s) (g s)) from
        funext fun r ↦ by simp [K, Set.indicator_apply],
        integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hinter, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_comp_sub_right (fun u ↦ S.realOperator u (g s)) s, sub_self,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    let φ : ℝ → Z := fun s ↦ ∫ u in Ioc 0 (t - s), S.realOperator u (g s)
    let ψ : ℝ → Z := fun s ↦ S.realOperator (t - s) (g s) - g s
    have hint_eq : (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (g s)) =
        ∫ s in Ioc 0 t, φ s := houter_eq.trans
      ((integral_integral_swap hK_int).trans (setIntegral_congr_fun measurableSet_Ioc hinner_eq))
    have hφ_int : IntegrableOn φ (Ioc 0 t) volume := hK_int.integral_prod_right.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hinner_eq s hs)
    have hStg_int := S.integrableOn_realOperator_sub hg ht
    have hgraph : ∀ s, (φ s, ψ s) ∈ S.generator.graph := fun s ↦
      (LinearPMap.mem_graph_iff S.generator).mpr
        ⟨⟨φ s, S.generator_domain.symm ▸ S.integral_orbit_mem_domain (g s) (t - s)⟩, rfl,
          S.generator_integral_orbit (g s) (t - s)⟩
    obtain ⟨hdom_int, hmap_int⟩ :=
      closed_integral_mem_domain S.isClosed_generator hφ_int (hStg_int.sub hg_t) hgraph
    exact ⟨hint_eq.symm ▸ hdom_int, (congrArg S.generator (Subtype.ext hint_eq)).trans
      (hmap_int.trans (integral_sub hStg_int hg_t))⟩

end L1Duhamel
end TauCeti.Semigroups
namespace SemigroupTheory
open TauCeti TauCeti.Semigroups
/-! ### 4. BIVP classical/mild solutions, Fattorini trick, and well-posedness -/
section BIVPSolutions

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : Z →ₗ.[ℝ] Z} {T : ℝ} {g : ℝ → Z} {x : Z} {u : ℝ → Z}

/-- Classical solution of `u'(t) = A u(t) + g(t)`, `u(0) = x` on `[0, T]`. -/
def IsInhomogeneousClassicalSolutionOn (A : Z →ₗ.[ℝ] Z) (T : ℝ) (g : ℝ → Z) (x : Z)
    (u : ℝ → Z) : Prop :=
  u 0 = x ∧ ∃ u' : ℝ → Z, ContinuousOn u' (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ A.domain,
      HasDerivWithinAt u (u' t) (Icc 0 T) t ∧ u' t = A ⟨u t, hut⟩ + g t

theorem isInhomogeneousClassicalSolutionOn_def (A : Z →ₗ.[ℝ] Z) (T : ℝ) (g : ℝ → Z) (x : Z)
    (u : ℝ → Z) :
    IsInhomogeneousClassicalSolutionOn A T g x u = (u 0 = x ∧ ∃ u' : ℝ → Z,
      ContinuousOn u' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ A.domain,
        HasDerivWithinAt u (u' t) (Icc 0 T) t ∧ u' t = A ⟨u t, hut⟩ + g t) := by
  rw [IsInhomogeneousClassicalSolutionOn]

@[simp, grind =]
theorem isInhomogeneousClassicalSolutionOn_iff :
    IsInhomogeneousClassicalSolutionOn A T g x u ↔ u 0 = x ∧ ∃ u' : ℝ → Z,
      ContinuousOn u' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ A.domain,
        HasDerivWithinAt u (u' t) (Icc 0 T) t ∧ u' t = A ⟨u t, hut⟩ + g t := Iff.rfl

/-- Every classical solution of `u' = S.generator u + g` on `[0, T]` with `L¹` forcing `g`
equals the Duhamel formula on `[0, T]`. -/
theorem IsInhomogeneousClassicalSolutionOn.eq_duhamel_of_integrableOn [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z}
    (hu : IsInhomogeneousClassicalSolutionOn S.generator T g x u)
    (hg : IntegrableOn g (Ioc 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = S.realOperator t x + ∫ s in Ioc 0 t, S.realOperator (t - s) (g s) := by
  have hu0 : u 0 = x := hu.1
  have hum : ∀ s, s ∈ Icc 0 T → u s ∈ S.generator.domain :=
    fun s hs ↦ (hu.2.choose_spec.2 s hs).choose
  have hud : ∀ s (hs : s ∈ Icc 0 T),
      HasDerivWithinAt u (S.generator ⟨u s, hum s hs⟩ + g s) (Icc 0 T) s := fun s hs ↦ by
    obtain ⟨_, hd, heq⟩ := hu.2.choose_spec.2 s hs; rwa [heq] at hd
  have huc : ContinuousOn u (Icc 0 T) := fun s hs ↦ (hud s hs).continuousWithinAt
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [hu0, S.realOperator_zero_apply, Ioc_self, setIntegral_empty, add_zero]
  · let φ : ℝ → Z := fun s ↦ S.realOperator (t - s) (u s)
    have hφ_cont : ContinuousOn φ (Icc 0 t) := S.continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn (huc.mono (Icc_subset_Icc_right ht.2))
    have hφ_deriv : ∀ s ∈ Ioo 0 t,
        HasDerivWithinAt φ (S.realOperator (t - s) (g s)) (Ioi s) s := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hdom : u s ∈ S.domain := by rw [← S.generator_domain]; exact hum s hsT
      let a : Z := S.generator ⟨u s, hum s hsT⟩
      have hfull := S.realOperator_hasDerivWithinAt_Ici ⟨u s, hdom⟩ (sub_pos.mpr hs.2).le
      rw [S.realOperator_generator_map ⟨u s, hdom⟩] at hfull
      have hback : HasDerivWithinAt (fun r ↦ S.realOperator (t - r) (u s))
          (-S.realOperator (t - s) a) (Ici s) s :=
        ((hfull.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hs.2))).comp_const_sub t s).hasDerivWithinAt
      have hu_d : HasDerivWithinAt u (a + g s) (Ici s) s :=
        ((hud s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hu_d hback
      have hsum := (S.tendsto_realOperator_apply (((continuous_sub_left t).tendsto s).mono_left
        nhdsWithin_le_nhds) hu_d).add hback
      rw [← map_neg, ← map_add, show (a + g s) + -a = g s by abel] at hsum
      have hres : HasDerivWithinAt φ (S.realOperator (t - s) (g s)) (Ici s) s := by
        rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
        exact hsum.congr fun r ↦ by
          simp only [φ, slope_def_module, map_smul, map_sub, smul_sub]; abel
      exact hres.mono Ioi_subset_Ici_self
    have hint : IntervalIntegrable (fun s ↦ S.realOperator (t - s) (g s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (S.integrableOn_realOperator_sub hg ht)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht_pos.le
      hφ_cont hφ_deriv hint
    simp only [φ, sub_self, sub_zero, S.realOperator_zero_apply, hu0,
      intervalIntegral.integral_of_le ht_pos.le] at hftc
    exact eq_add_of_sub_eq' hftc.symm

end BIVPSolutions

section BIVPClassical

variable {Z U : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {sys : BoundaryControlOperator Z U} {T : ℝ} {f f₁ f₂ : ℝ → Z}
  {zb zb₁ zb₂ : ℝ → U} {z₀ z₀₁ z₀₂ : Z} {z z₁ z₂ : ℝ → Z}

/-- Classical solution of `z'(t) = Amax z(t) + f(t)`, `Bop z(t) = zb(t)`, `z(0) = z₀` on
`[0, T]`. -/
def IsBIVPClassicalSolution (sys : BoundaryControlOperator Z U) (T : ℝ) (f : ℝ → Z) (zb : ℝ → U)
    (z₀ : Z) (z : ℝ → Z) : Prop :=
  z 0 = z₀ ∧ ∃ z' : ℝ → Z, ContinuousOn z' (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∃ hzt : z t ∈ sys.Amax.domain,
      HasDerivWithinAt z (z' t) (Icc 0 T) t ∧ z' t = sys.Amax ⟨z t, hzt⟩ + f t ∧
      sys.Bop ⟨z t, sys.dom_le hzt⟩ = zb t

theorem isBIVPClassicalSolution_def (sys : BoundaryControlOperator Z U) (T : ℝ) (f : ℝ → Z)
    (zb : ℝ → U) (z₀ : Z) (z : ℝ → Z) :
    IsBIVPClassicalSolution sys T f zb z₀ z = (z 0 = z₀ ∧ ∃ z' : ℝ → Z,
      ContinuousOn z' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hzt : z t ∈ sys.Amax.domain,
        HasDerivWithinAt z (z' t) (Icc 0 T) t ∧ z' t = sys.Amax ⟨z t, hzt⟩ + f t ∧
        sys.Bop ⟨z t, sys.dom_le hzt⟩ = zb t) := by rw [IsBIVPClassicalSolution]

@[simp, grind =]
theorem isBIVPClassicalSolution_iff :
    IsBIVPClassicalSolution sys T f zb z₀ z ↔ z 0 = z₀ ∧ ∃ z' : ℝ → Z,
      ContinuousOn z' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hzt : z t ∈ sys.Amax.domain,
        HasDerivWithinAt z (z' t) (Icc 0 T) t ∧ z' t = sys.Amax ⟨z t, hzt⟩ + f t ∧
        sys.Bop ⟨z t, sys.dom_le hzt⟩ = zb t := Iff.rfl

theorem IsBIVPClassicalSolution.apply_zero (hz : IsBIVPClassicalSolution sys T f zb z₀ z) :
    z 0 = z₀ := hz.1
theorem IsBIVPClassicalSolution.mem_domain (hz : IsBIVPClassicalSolution sys T f zb z₀ z)
    {t : ℝ} (ht : t ∈ Icc 0 T) : z t ∈ sys.Amax.domain := (hz.2.choose_spec.2 t ht).choose
theorem IsBIVPClassicalSolution.hasDerivWithinAt (hz : IsBIVPClassicalSolution sys T f zb z₀ z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt z (sys.Amax ⟨z t, hz.mem_domain ht⟩ + f t) (Icc 0 T) t := by
  obtain ⟨_, hd, heq, _⟩ := hz.2.choose_spec.2 t ht; rwa [heq] at hd
theorem IsBIVPClassicalSolution.Bop_eq (hz : IsBIVPClassicalSolution sys T f zb z₀ z)
    {t : ℝ} (ht : t ∈ Icc 0 T) : sys.Bop ⟨z t, sys.dom_le (hz.mem_domain ht)⟩ = zb t :=
  (hz.2.choose_spec.2 t ht).choose_spec.2.2
theorem IsBIVPClassicalSolution.continuousOn (hz : IsBIVPClassicalSolution sys T f zb z₀ z) :
    ContinuousOn z (Icc 0 T) := fun _ ht ↦ (hz.hasDerivWithinAt ht).continuousWithinAt

/-- Classical BIVP solutions satisfy `z₀ - D₀ (zb 0) ∈ D(A₀)` when `0 ≤ T`. -/
theorem IsBIVPClassicalSolution.sub_D₀_zero_mem_domain (hT : 0 ≤ T)
    (hz : IsBIVPClassicalSolution sys T f zb z₀ z) : z₀ - sys.D₀ (zb 0) ∈ sys.S.domain := by
  have h0 := left_mem_Icc.mpr hT
  rw [← sys.S.generator_domain, ← hz.apply_zero, ← hz.Bop_eq h0]
  exact sys.sub_D₀_Bop_mem_generator_domain ⟨z 0, hz.mem_domain h0⟩

theorem IsBIVPClassicalSolution.add (hz₁ : IsBIVPClassicalSolution sys T f₁ zb₁ z₀₁ z₁)
    (hz₂ : IsBIVPClassicalSolution sys T f₂ zb₂ z₀₂ z₂) :
    IsBIVPClassicalSolution sys T (f₁ + f₂) (zb₁ + zb₂) (z₀₁ + z₀₂) (z₁ + z₂) := by
  obtain ⟨h0₁, z₁', hz₁'_cont, hz₁_d⟩ := hz₁
  obtain ⟨h0₂, z₂', hz₂'_cont, hz₂_d⟩ := hz₂
  refine ⟨by simp [h0₁, h0₂], z₁' + z₂', hz₁'_cont.add hz₂'_cont, fun t ht ↦ ?_⟩
  obtain ⟨ht₁, hd₁, heq₁, hB₁⟩ := hz₁_d t ht
  obtain ⟨ht₂, hd₂, heq₂, hB₂⟩ := hz₂_d t ht
  have hmem := sys.Amax.domain.add_mem ht₁ ht₂
  refine ⟨hmem, hd₁.add hd₂, ?_, ?_⟩
  · simp only [Pi.add_apply, heq₁, heq₂]
    rw [(Subtype.ext rfl : (⟨z₁ t + z₂ t, hmem⟩ : sys.Amax.domain) =
      ⟨z₁ t, ht₁⟩ + ⟨z₂ t, ht₂⟩), sys.Amax.map_add]; abel
  · simp only [Pi.add_apply]
    rw [(Subtype.ext rfl : (⟨z₁ t + z₂ t, sys.dom_le hmem⟩ : sys.Bop.domain) =
      ⟨z₁ t, sys.dom_le ht₁⟩ + ⟨z₂ t, sys.dom_le ht₂⟩), sys.Bop.map_add, hB₁, hB₂]

theorem IsBIVPClassicalSolution.smul (hz : IsBIVPClassicalSolution sys T f zb z₀ z) (c : ℝ) :
    IsBIVPClassicalSolution sys T (c • f) (c • zb) (c • z₀) (c • z) := by
  obtain ⟨h0, z', hz'_cont, hz_d⟩ := hz
  refine ⟨by simp [h0], c • z', hz'_cont.const_smul c, fun t ht ↦ ?_⟩
  obtain ⟨htz, hd, heq, hB⟩ := hz_d t ht
  have hmem := sys.Amax.domain.smul_mem c htz
  refine ⟨hmem, hd.const_smul c, ?_, ?_⟩
  · simp only [Pi.smul_apply, heq, smul_add]
    rw [(Subtype.ext rfl : (⟨c • z t, hmem⟩ : sys.Amax.domain) = c • ⟨z t, htz⟩),
      sys.Amax.map_smul]
  · simp only [Pi.smul_apply]
    rw [(Subtype.ext rfl : (⟨c • z t, sys.dom_le hmem⟩ : sys.Bop.domain) =
      c • ⟨z t, sys.dom_le htz⟩), sys.Bop.map_smul, hB]

theorem IsBIVPClassicalSolution.neg (hz : IsBIVPClassicalSolution sys T f zb z₀ z) :
    IsBIVPClassicalSolution sys T (-f) (-zb) (-z₀) (-z) := by
  simpa only [neg_one_smul] using hz.smul (-1 : ℝ)
theorem IsBIVPClassicalSolution.sub (hz₁ : IsBIVPClassicalSolution sys T f₁ zb₁ z₀₁ z₁)
    (hz₂ : IsBIVPClassicalSolution sys T f₂ zb₂ z₀₂ z₂) :
    IsBIVPClassicalSolution sys T (f₁ - f₂) (zb₁ - zb₂) (z₀₁ - z₀₂) (z₁ - z₂) := by
  simpa only [sub_eq_add_neg] using hz₁.add hz₂.neg

end BIVPClassical

namespace BoundaryControlOperator

variable {Z U : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  (sys : BoundaryControlOperator Z U)

/-- Explicit Fattorini mild solution formula (`def:semigroups-bcp-mild-sol`). -/
def bivpMildSolution (f : ℝ → Z) (zb zb' : ℝ → U) (z₀ : Z) (t : ℝ) : Z :=
  sys.D₀ (zb t) + sys.S.realOperator t (z₀ - sys.D₀ (zb 0)) +
    ∫ s in Ioc 0 t, sys.S.realOperator (t - s) (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s))

theorem bivpMildSolution_def (f : ℝ → Z) (zb zb' : ℝ → U) (z₀ : Z) :
    sys.bivpMildSolution f zb zb' z₀ = fun t ↦ sys.D₀ (zb t) +
      sys.S.realOperator t (z₀ - sys.D₀ (zb 0)) +
      ∫ s in Ioc 0 t, sys.S.realOperator (t - s) (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) := by
  ext t; rw [bivpMildSolution]

@[simp, grind =]
theorem bivpMildSolution_apply (f : ℝ → Z) (zb zb' : ℝ → U) (z₀ : Z) (t : ℝ) :
    sys.bivpMildSolution f zb zb' z₀ t = sys.D₀ (zb t) +
      sys.S.realOperator t (z₀ - sys.D₀ (zb 0)) +
      ∫ s in Ioc 0 t, sys.S.realOperator (t - s) (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) := by
  rw [bivpMildSolution]

theorem bivpMildSolution_zero_right (f : ℝ → Z) (zb zb' : ℝ → U) (z₀ : Z) :
    sys.bivpMildSolution f zb zb' z₀ 0 = z₀ := by simp [bivpMildSolution_apply]
theorem bivpMildSolution_zero_data (t : ℝ) : sys.bivpMildSolution 0 0 0 0 t = 0 := by
  rw [bivpMildSolution_apply]
  simp only [Pi.zero_apply, map_zero, sub_zero, add_zero, integral_zero]
theorem bivpMildSolution_smul (c : ℝ) (f : ℝ → Z) (zb zb' : ℝ → U) (z₀ : Z) (t : ℝ) :
    sys.bivpMildSolution (c • f) (c • zb) (c • zb') (c • z₀) t =
      c • sys.bivpMildSolution f zb zb' z₀ t := by
  rw [bivpMildSolution_apply, bivpMildSolution_apply]
  simp only [Pi.smul_apply, map_smul, ← smul_sub, ← smul_add]; rw [integral_smul]; module
theorem bivpMildSolution_neg (f : ℝ → Z) (zb zb' : ℝ → U) (z₀ : Z) (t : ℝ) :
    sys.bivpMildSolution (-f) (-zb) (-zb') (-z₀) t = -sys.bivpMildSolution f zb zb' z₀ t := by
  simpa only [neg_one_smul] using sys.bivpMildSolution_smul (-1 : ℝ) f zb zb' z₀ t

theorem bivpMildSolution_add {T : ℝ} {f₁ f₂ : ℝ → Z} {zb₁ zb₁' zb₂ zb₂' : ℝ → U}
    (hg₁ : IntegrableOn (fun s ↦ f₁ s - sys.D₀ (zb₁' s) + sys.opD₀ (zb₁ s)) (Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun s ↦ f₂ s - sys.D₀ (zb₂' s) + sys.opD₀ (zb₂ s)) (Ioc 0 T) volume)
    (z₀₁ z₀₂ : Z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sys.bivpMildSolution (f₁ + f₂) (zb₁ + zb₂) (zb₁' + zb₂') (z₀₁ + z₀₂) t =
      sys.bivpMildSolution f₁ zb₁ zb₁' z₀₁ t + sys.bivpMildSolution f₂ zb₂ zb₂' z₀₂ t := by
  have hint_sum : (∫ s in Ioc 0 t, sys.S.realOperator (t - s)
      ((f₁ + f₂) s - sys.D₀ ((zb₁' + zb₂') s) + sys.opD₀ ((zb₁ + zb₂) s))) =
      (∫ s in Ioc 0 t, sys.S.realOperator (t - s) (f₁ s - sys.D₀ (zb₁' s) + sys.opD₀ (zb₁ s))) +
        ∫ s in Ioc 0 t, sys.S.realOperator (t - s) (f₂ s - sys.D₀ (zb₂' s) + sys.opD₀ (zb₂ s)) := by
    rw [← integral_add (sys.S.integrableOn_realOperator_sub hg₁ ht)
      (sys.S.integrableOn_realOperator_sub hg₂ ht)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [Pi.add_apply]
    rw [show f₁ s + f₂ s - sys.D₀ (zb₁' s + zb₂' s) + sys.opD₀ (zb₁ s + zb₂ s) =
      (f₁ s - sys.D₀ (zb₁' s) + sys.opD₀ (zb₁ s)) +
        (f₂ s - sys.D₀ (zb₂' s) + sys.opD₀ (zb₂ s)) by simp only [map_add]; abel, map_add]
  rw [bivpMildSolution_apply, bivpMildSolution_apply, bivpMildSolution_apply, hint_sum]
  simp only [Pi.add_apply, map_add]
  rw [show z₀₁ + z₀₂ - (sys.D₀ (zb₁ 0) + sys.D₀ (zb₂ 0)) =
    (z₀₁ - sys.D₀ (zb₁ 0)) + (z₀₂ - sys.D₀ (zb₂ 0)) by abel, map_add]; abel

theorem bivpMildSolution_sub {T : ℝ} {f₁ f₂ : ℝ → Z} {zb₁ zb₁' zb₂ zb₂' : ℝ → U}
    (hg₁ : IntegrableOn (fun s ↦ f₁ s - sys.D₀ (zb₁' s) + sys.opD₀ (zb₁ s)) (Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun s ↦ f₂ s - sys.D₀ (zb₂' s) + sys.opD₀ (zb₂ s)) (Ioc 0 T) volume)
    (z₀₁ z₀₂ : Z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sys.bivpMildSolution (f₁ - f₂) (zb₁ - zb₂) (zb₁' - zb₂') (z₀₁ - z₀₂) t =
      sys.bivpMildSolution f₁ zb₁ zb₁' z₀₁ t - sys.bivpMildSolution f₂ zb₂ zb₂' z₀₂ t := by
  have hg₂_neg : IntegrableOn
      (fun s ↦ (-f₂) s - sys.D₀ ((-zb₂') s) + sys.opD₀ ((-zb₂) s)) (Ioc 0 T) volume := by
    rw [show (fun s ↦ (-f₂) s - sys.D₀ ((-zb₂') s) + sys.opD₀ ((-zb₂) s)) =
      -(fun s ↦ f₂ s - sys.D₀ (zb₂' s) + sys.opD₀ (zb₂ s)) from by
        ext s; simp only [Pi.neg_apply, map_neg]; abel]
    exact hg₂.neg
  simpa only [sub_eq_add_neg, sys.bivpMildSolution_neg] using
    sys.bivpMildSolution_add hg₁ hg₂_neg z₀₁ (-z₀₂) ht

end BoundaryControlOperator

section BIVPMild

variable {Z U : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {sys : BoundaryControlOperator Z U} {T : ℝ} {f f₁ f₂ : ℝ → Z}
  {zb zb' zb₁ zb₁' zb₂ zb₂' : ℝ → U} {z₀ z₀₁ z₀₂ : Z} {z z₁ z₂ w : ℝ → Z}

/-- Mild BIVP solution on `[0, T]` in integrated Fattorini form (`def:semigroups-bcp-mild-sol`). -/
def IsBIVPMildSolution (sys : BoundaryControlOperator Z U) (T : ℝ) (f : ℝ → Z) (zb zb' : ℝ → U)
    (z₀ : Z) (z : ℝ → Z) : Prop :=
  ContinuousOn z (Icc 0 T) ∧ ContinuousOn zb (Icc 0 T) ∧
    IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume ∧ z 0 = z₀ ∧
    ∀ t ∈ Icc 0 T,
      ∃ hξt : (∫ s in Ioc 0 t, (z s - sys.D₀ (zb s))) ∈ sys.S.generator.domain,
        sys.S.generator ⟨∫ s in Ioc 0 t, (z s - sys.D₀ (zb s)), hξt⟩ =
          (z t - sys.D₀ (zb t)) - (z₀ - sys.D₀ (zb 0)) -
            ∫ s in Ioc 0 t, (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s))

theorem isBIVPMildSolution_def (sys : BoundaryControlOperator Z U) (T : ℝ) (f : ℝ → Z)
    (zb zb' : ℝ → U) (z₀ : Z) (z : ℝ → Z) :
    IsBIVPMildSolution sys T f zb zb' z₀ z =
      (ContinuousOn z (Icc 0 T) ∧ ContinuousOn zb (Icc 0 T) ∧
        IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume ∧
        z 0 = z₀ ∧ ∀ t ∈ Icc 0 T,
          ∃ hξt : (∫ s in Ioc 0 t, (z s - sys.D₀ (zb s))) ∈ sys.S.generator.domain,
            sys.S.generator ⟨∫ s in Ioc 0 t, (z s - sys.D₀ (zb s)), hξt⟩ =
              (z t - sys.D₀ (zb t)) - (z₀ - sys.D₀ (zb 0)) -
                ∫ s in Ioc 0 t, (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s))) := by
  rw [IsBIVPMildSolution]

@[simp, grind =]
theorem isBIVPMildSolution_iff :
    IsBIVPMildSolution sys T f zb zb' z₀ z ↔
      ContinuousOn z (Icc 0 T) ∧ ContinuousOn zb (Icc 0 T) ∧
        IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume ∧
        z 0 = z₀ ∧ ∀ t ∈ Icc 0 T,
          ∃ hξt : (∫ s in Ioc 0 t, (z s - sys.D₀ (zb s))) ∈ sys.S.generator.domain,
            sys.S.generator ⟨∫ s in Ioc 0 t, (z s - sys.D₀ (zb s)), hξt⟩ =
              (z t - sys.D₀ (zb t)) - (z₀ - sys.D₀ (zb 0)) -
                ∫ s in Ioc 0 t, (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) := Iff.rfl

theorem IsBIVPMildSolution.continuousOn (hz : IsBIVPMildSolution sys T f zb zb' z₀ z) :
    ContinuousOn z (Icc 0 T) := hz.1
theorem IsBIVPMildSolution.continuousOn_boundary (hz : IsBIVPMildSolution sys T f zb zb' z₀ z) :
    ContinuousOn zb (Icc 0 T) := hz.2.1
theorem IsBIVPMildSolution.integrableOn_homogenized (hz : IsBIVPMildSolution sys T f zb zb' z₀ z) :
    IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume := hz.2.2.1
theorem IsBIVPMildSolution.apply_zero (hz : IsBIVPMildSolution sys T f zb zb' z₀ z) :
    z 0 = z₀ := hz.2.2.2.1
theorem IsBIVPMildSolution.integral_mem_domain (hz : IsBIVPMildSolution sys T f zb zb' z₀ z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioc 0 t, (z s - sys.D₀ (zb s))) ∈ sys.S.generator.domain := (hz.2.2.2.2 t ht).choose
theorem IsBIVPMildSolution.map_integral_eq (hz : IsBIVPMildSolution sys T f zb zb' z₀ z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    sys.S.generator ⟨∫ s in Ioc 0 t, (z s - sys.D₀ (zb s)), hz.integral_mem_domain ht⟩ =
      (z t - sys.D₀ (zb t)) - (z₀ - sys.D₀ (zb 0)) -
        ∫ s in Ioc 0 t, (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) := (hz.2.2.2.2 t ht).choose_spec

theorem IsBIVPMildSolution.congr (hT : 0 ≤ T) (hz : IsBIVPMildSolution sys T f zb zb' z₀ z)
    (heq : Set.EqOn z w (Icc 0 T)) : IsBIVPMildSolution sys T f zb zb' z₀ w := by
  refine ⟨hz.continuousOn.congr heq.symm, hz.continuousOn_boundary,
    hz.integrableOn_homogenized, (heq (left_mem_Icc.mpr hT)).symm.trans hz.apply_zero,
    fun t ht ↦ ?_⟩
  have hint : ∫ s in Ioc 0 t, (z s - sys.D₀ (zb s)) = ∫ s in Ioc 0 t, (w s - sys.D₀ (zb s)) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [heq ⟨hs.1.le, hs.2.trans ht.2⟩]
  refine ⟨hint ▸ hz.integral_mem_domain ht, ?_⟩
  calc sys.S.generator ⟨_, hint ▸ hz.integral_mem_domain ht⟩
      = sys.S.generator ⟨_, hz.integral_mem_domain ht⟩ := congrArg _ (Subtype.ext hint.symm)
    _ = (w t - sys.D₀ (zb t)) - (z₀ - sys.D₀ (zb 0)) -
          ∫ s in Ioc 0 t, (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) := by
        rw [hz.map_integral_eq ht, heq ht]

theorem IsBIVPMildSolution.add (hz₁ : IsBIVPMildSolution sys T f₁ zb₁ zb₁' z₀₁ z₁)
    (hz₂ : IsBIVPMildSolution sys T f₂ zb₂ zb₂' z₀₂ z₂) :
    IsBIVPMildSolution sys T (f₁ + f₂) (zb₁ + zb₂) (zb₁' + zb₂') (z₀₁ + z₀₂) (z₁ + z₂) := by
  have hg_eq : (fun s ↦ (f₁ + f₂) s - sys.D₀ ((zb₁' + zb₂') s) + sys.opD₀ ((zb₁ + zb₂) s)) =
      fun s ↦ (f₁ s - sys.D₀ (zb₁' s) + sys.opD₀ (zb₁ s)) +
        (f₂ s - sys.D₀ (zb₂' s) + sys.opD₀ (zb₂ s)) := by
    ext s; simp only [Pi.add_apply, map_add]; abel
  refine ⟨hz₁.continuousOn.add hz₂.continuousOn, hz₁.continuousOn_boundary.add
    hz₂.continuousOn_boundary, hg_eq ▸ hz₁.integrableOn_homogenized.add
      hz₂.integrableOn_homogenized, by simp [hz₁.apply_zero, hz₂.apply_zero], fun t ht ↦ ?_⟩
  have hi : ∀ {w : ℝ → Z} {wb : ℝ → U}, ContinuousOn w (Icc 0 T) → ContinuousOn wb (Icc 0 T) →
      IntegrableOn (fun s ↦ w s - sys.D₀ (wb s)) (Ioc 0 t) volume := fun hw hwb ↦
    ((hw.sub (sys.D₀.continuous.comp_continuousOn hwb)).integrableOn_compact
      isCompact_Icc).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hint_ξ : ∫ s in Ioc 0 t, ((z₁ + z₂) s - sys.D₀ ((zb₁ + zb₂) s)) =
      (∫ s in Ioc 0 t, (z₁ s - sys.D₀ (zb₁ s))) + ∫ s in Ioc 0 t, (z₂ s - sys.D₀ (zb₂ s)) := by
    rw [← integral_add (hi hz₁.continuousOn hz₁.continuousOn_boundary)
      (hi hz₂.continuousOn hz₂.continuousOn_boundary)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      simp only [Pi.add_apply, map_add]; abel
  have hint_g : ∫ s in Ioc 0 t,
      ((f₁ + f₂) s - sys.D₀ ((zb₁' + zb₂') s) + sys.opD₀ ((zb₁ + zb₂) s)) =
      (∫ s in Ioc 0 t, (f₁ s - sys.D₀ (zb₁' s) + sys.opD₀ (zb₁ s))) +
        ∫ s in Ioc 0 t, (f₂ s - sys.D₀ (zb₂' s) + sys.opD₀ (zb₂ s)) := by
    rw [← integral_add (hz₁.integrableOn_homogenized.mono_set (Ioc_subset_Ioc_right ht.2))
      (hz₂.integrableOn_homogenized.mono_set (Ioc_subset_Ioc_right ht.2))]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrFun hg_eq s
  have hmem := hint_ξ ▸ sys.S.generator.domain.add_mem
    (hz₁.integral_mem_domain ht) (hz₂.integral_mem_domain ht)
  refine ⟨hmem, ?_⟩
  rw [(Subtype.ext hint_ξ : (⟨_, hmem⟩ : sys.S.generator.domain) =
      ⟨_, hz₁.integral_mem_domain ht⟩ + ⟨_, hz₂.integral_mem_domain ht⟩),
    sys.S.generator.map_add, hz₁.map_integral_eq ht, hz₂.map_integral_eq ht, hint_g]
  simp only [Pi.add_apply, map_add]; abel

theorem IsBIVPMildSolution.smul (hz : IsBIVPMildSolution sys T f zb zb' z₀ z) (c : ℝ) :
    IsBIVPMildSolution sys T (c • f) (c • zb) (c • zb') (c • z₀) (c • z) := by
  have hg_eq : (fun s ↦ (c • f) s - sys.D₀ ((c • zb') s) + sys.opD₀ ((c • zb) s)) =
      fun s ↦ c • (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) := by
    ext s; simp only [Pi.smul_apply, map_smul, smul_add, smul_sub]
  refine ⟨hz.continuousOn.const_smul c, hz.continuousOn_boundary.const_smul c,
    hg_eq ▸ hz.integrableOn_homogenized.smul c, by simp [hz.apply_zero], fun t ht ↦ ?_⟩
  have hint_ξ : ∫ s in Ioc 0 t, ((c • z) s - sys.D₀ ((c • zb) s)) =
      c • ∫ s in Ioc 0 t, (z s - sys.D₀ (zb s)) := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      simp only [Pi.smul_apply, map_smul, smul_sub]
  have hint_g : ∫ s in Ioc 0 t, ((c • f) s - sys.D₀ ((c • zb') s) + sys.opD₀ ((c • zb) s)) =
      c • ∫ s in Ioc 0 t, (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrFun hg_eq s
  have hmem := hint_ξ ▸ sys.S.generator.domain.smul_mem c (hz.integral_mem_domain ht)
  refine ⟨hmem, ?_⟩
  rw [(Subtype.ext hint_ξ : (⟨_, hmem⟩ : sys.S.generator.domain) =
      c • ⟨_, hz.integral_mem_domain ht⟩),
    sys.S.generator.map_smul, hz.map_integral_eq ht, hint_g]
  simp only [Pi.smul_apply, map_smul]; module

theorem IsBIVPMildSolution.neg (hz : IsBIVPMildSolution sys T f zb zb' z₀ z) :
    IsBIVPMildSolution sys T (-f) (-zb) (-zb') (-z₀) (-z) := by
  simpa only [neg_one_smul] using hz.smul (-1 : ℝ)
theorem IsBIVPMildSolution.sub (hz₁ : IsBIVPMildSolution sys T f₁ zb₁ zb₁' z₀₁ z₁)
    (hz₂ : IsBIVPMildSolution sys T f₂ zb₂ zb₂' z₀₂ z₂) :
    IsBIVPMildSolution sys T (f₁ - f₂) (zb₁ - zb₂) (zb₁' - zb₂') (z₀₁ - z₀₂) (z₁ - z₂) := by
  simpa only [sub_eq_add_neg] using hz₁.add hz₂.neg

/-! ### 5. Fattorini trick and mild well-posedness (`prop:semigroups-bcp-well-posed`) -/

/-- **Fattorini trick (classical reduction)**: if `z` is a classical BIVP solution on `[0, T]`
and `zb` has continuous derivative `zb'` within `[0, T]`, then `ξ(t) = z(t) - D₀(zb(t))` is a
classical solution on `[0, T]` of `ξ'(t) = A₀ ξ(t) + (f t - D₀ (zb' t) + opD₀ (zb t))`. -/
theorem IsBIVPClassicalSolution.sub_D₀_isInhomogeneousClassicalSolutionOn
    (hz : IsBIVPClassicalSolution sys T f zb z₀ z) (hzb' : ContinuousOn zb' (Icc 0 T))
    (hzb : ∀ t ∈ Icc 0 T, HasDerivWithinAt zb (zb' t) (Icc 0 T) t) :
    IsInhomogeneousClassicalSolutionOn sys.S.generator T
      (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (z₀ - sys.D₀ (zb 0))
      (fun t ↦ z t - sys.D₀ (zb t)) := by
  obtain ⟨hz0, z', hz'_cont, hz_d⟩ := hz
  refine ⟨by simp [hz0], fun t ↦ z' t - sys.D₀ (zb' t),
    hz'_cont.sub (sys.D₀.continuous.comp_continuousOn hzb'), fun t ht ↦ ?_⟩
  obtain ⟨hzt, hd, heq, hBz⟩ := hz_d t ht
  have hξ_mem : z t - sys.D₀ (zb t) ∈ sys.S.generator.domain := by
    simpa only [hBz] using sys.sub_D₀_Bop_mem_generator_domain ⟨z t, hzt⟩
  have hsplit := sys.Amax_eq_generator_sub_D₀_Bop_add_opD₀ ⟨z t, hzt⟩
  have hmk : (⟨z t - sys.D₀ (zb t), hξ_mem⟩ : sys.S.generator.domain) =
      ⟨(⟨z t, hzt⟩ : sys.Amax.domain) - sys.D₀ (sys.Bop ⟨z t, sys.dom_le hzt⟩),
        sys.sub_D₀_Bop_mem_generator_domain ⟨z t, hzt⟩⟩ :=
    Subtype.ext (congrArg (fun u ↦ z t - sys.D₀ u) hBz.symm)
  refine ⟨hξ_mem, hd.sub (sys.D₀.hasFDerivAt.comp_hasDerivWithinAt t (hzb t ht)), ?_⟩
  dsimp only; rw [heq, hsplit, ← hmk, hBz]; abel

private lemma integrableOn_classical_homogenized (sys : BoundaryControlOperator Z U) {T : ℝ}
    {f : ℝ → Z} (hf : IntegrableOn f (Ioc 0 T) volume) {zb zb' : ℝ → U}
    (hzb : ContinuousOn zb (Icc 0 T)) (hzb' : ContinuousOn zb' (Icc 0 T)) :
    IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume :=
  (hf.sub ((sys.D₀.continuous.comp_continuousOn hzb').integrableOn_compact
    isCompact_Icc |>.mono_set Ioc_subset_Icc_self)).add
    ((sys.opD₀.continuous.comp_continuousOn hzb).integrableOn_compact
      isCompact_Icc |>.mono_set Ioc_subset_Icc_self)

/-- Every classical BIVP solution with `L¹` forcing `f` and `C¹` boundary data `(zb, zb')`
equals `bivpMildSolution` on `[0, T]`. -/
theorem IsBIVPClassicalSolution.eq_bivpMildSolution (hf : IntegrableOn f (Ioc 0 T) volume)
    (hzb' : ContinuousOn zb' (Icc 0 T))
    (hzb : ∀ t ∈ Icc 0 T, HasDerivWithinAt zb (zb' t) (Icc 0 T) t)
    (hz : IsBIVPClassicalSolution sys T f zb z₀ z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    z t = sys.bivpMildSolution f zb zb' z₀ t := by
  have hξ := hz.sub_D₀_isInhomogeneousClassicalSolutionOn hzb' hzb
  have hg_int := integrableOn_classical_homogenized sys hf
    (fun s hs ↦ (hzb s hs).continuousWithinAt) hzb'
  rw [sys.bivpMildSolution_apply, add_assoc]
  exact eq_add_of_sub_eq' (hξ.eq_duhamel_of_integrableOn hg_int ht)

/-- Continuity of `bivpMildSolution` on `[0, T]`. -/
theorem BoundaryControlOperator.continuousOn_bivpMildSolution (sys : BoundaryControlOperator Z U)
    (hzb : ContinuousOn zb (Icc 0 T))
    (hg : IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume)
    (z₀ : Z) : ContinuousOn (sys.bivpMildSolution f zb zb' z₀) (Icc 0 T) := by
  have heq : EqOn (sys.bivpMildSolution f zb zb' z₀)
      (fun t ↦ sys.D₀ (zb t) + (sys.S.realOperator t (z₀ - sys.D₀ (zb 0)) +
        ∫ s in Ioc 0 t, sys.S.realOperator (t - s) (f s - sys.D₀ (zb' s) + sys.opD₀ (zb s))))
      (Icc 0 T) := fun t _ ↦ by rw [sys.bivpMildSolution_apply, add_assoc]
  exact ((sys.D₀.continuous.comp_continuousOn hzb).add
    (sys.S.continuousOn_duhamel_of_integrableOn hg _)).congr heq

/-- `bivpMildSolution` satisfies `IsBIVPMildSolution` on `[0, T]`. -/
theorem BoundaryControlOperator.isBIVPMildSolution_bivpMildSolution
    (sys : BoundaryControlOperator Z U) (hzb : ContinuousOn zb (Icc 0 T))
    (hg : IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume)
    (z₀ : Z) : IsBIVPMildSolution sys T f zb zb' z₀ (sys.bivpMildSolution f zb zb' z₀) := by
  refine ⟨sys.continuousOn_bivpMildSolution hzb hg z₀, hzb, hg,
    sys.bivpMildSolution_zero_right f zb zb' z₀, fun t ht ↦ ?_⟩
  let g : ℝ → Z := fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)
  let x : Z := z₀ - sys.D₀ (zb 0)
  have hm_hom := sys.S.isMildSolution_realOperator x
  obtain ⟨hdom_f, hmap_f⟩ := integral_duhamel_of_integrableOn_mem_domain sys.S hg ht
  have hint_hom : IntegrableOn (fun r ↦ sys.S.realOperator r x) (Ioc 0 t) volume :=
    ((sys.S.continuous_realOperator_apply x).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_f : IntegrableOn (fun r ↦ ∫ s in Ioc 0 r, sys.S.realOperator (r - s) (g s))
      (Ioc 0 t) volume := by
    have hcont := (sys.S.continuousOn_duhamel_of_integrableOn hg 0).mono (Icc_subset_Icc_right ht.2)
    exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun r _ ↦ by dsimp only; rw [map_zero, zero_add]) measurableSet_Ioc
  have hint_split : (∫ r in Ioc 0 t, (sys.bivpMildSolution f zb zb' z₀ r - sys.D₀ (zb r))) =
      (∫ r in Ioc 0 t, sys.S.realOperator r x) +
        ∫ r in Ioc 0 t, ∫ s in Ioc 0 r, sys.S.realOperator (r - s) (g s) := by
    rw [← integral_add hint_hom hint_f]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by rw [sys.bivpMildSolution_apply]; abel
  have hmem := hint_split ▸ sys.S.generator.domain.add_mem
    (hm_hom.integral_mem_domain ht.1) hdom_f
  refine ⟨hmem, ?_⟩
  rw [(Subtype.ext hint_split : (⟨_, hmem⟩ : sys.S.generator.domain) =
      ⟨_, hm_hom.integral_mem_domain ht.1⟩ + ⟨_, hdom_f⟩),
    sys.S.generator.map_add, hm_hom.map_integral_eq_sub ht.1, hmap_f, sys.bivpMildSolution_apply]
  dsimp only [x, g]; abel

/-- Every `IsBIVPMildSolution` agrees with `bivpMildSolution` on `[0, T]` (`0 ≤ T`). -/
theorem IsBIVPMildSolution.eq_bivpMildSolution (hT : 0 ≤ T)
    (hz : IsBIVPMildSolution sys T f zb zb' z₀ z) :
    Set.EqOn z (sys.bivpMildSolution f zb zb' z₀) (Icc 0 T) := by
  have hdiff := hz.sub (sys.isBIVPMildSolution_bivpMildSolution hz.continuousOn_boundary
    hz.integrableOn_homogenized z₀)
  rw [sub_self, sub_self, sub_self, sub_self] at hdiff
  let v : ℝ → Z := z - sys.bivpMildSolution f zb zb' z₀
  let V : ℝ → Z := fun t ↦ ∫ s in (0 : ℝ)..t, v s
  have hV_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (v t) (Icc 0 T) t := fun t ht ↦ by
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hdiff.continuousOn.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
      (hdiff.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hdiff.continuousOn t ht)
  have hV_class : IsInhomogeneousClassicalSolutionOn sys.S.generator T 0 0 V := by
    refine ⟨by simp [V], v, hdiff.continuousOn, fun t ht ↦ ?_⟩
    have hV_eq : V t = ∫ s in Ioc 0 t, (v s - sys.D₀ ((0 : ℝ → U) s)) := by
      simp [V, intervalIntegral.integral_of_le ht.1]
    have hmem : V t ∈ sys.S.generator.domain := hV_eq ▸ hdiff.integral_mem_domain ht
    refine ⟨hmem, hV_deriv t ht, ?_⟩
    rw [(Subtype.ext hV_eq : (⟨V t, hmem⟩ : sys.S.generator.domain) =
      ⟨∫ s in Ioc 0 t, (v s - sys.D₀ ((0 : ℝ → U) s)), hdiff.integral_mem_domain ht⟩),
      hdiff.map_integral_eq ht]
    simp only [v, Pi.sub_apply, Pi.zero_apply, map_zero, sub_zero, add_zero, integral_zero]
  have hV_zero : EqOn V (fun _ ↦ 0) (Icc 0 T) := fun t ht ↦ by
    simpa using hV_class.eq_duhamel_of_integrableOn integrableOn_zero ht
  intro t ht
  rcases hT.eq_or_lt with rfl | hT_pos
  · rw [show t = 0 from le_antisymm ht.2 ht.1, hz.apply_zero, sys.bivpMildSolution_zero_right]
  · have hdz := (hasDerivWithinAt_const t (Icc 0 T) (0 : Z)).congr
      (fun s hs ↦ hV_zero hs) (hV_zero ht)
    exact sub_eq_zero.mp ((uniqueDiffOn_Icc hT_pos t ht).eq_deriv (Icc 0 T) (hV_deriv t ht) hdz)

/-- Uniqueness of `IsBIVPMildSolution` on `[0, T]` (`0 ≤ T`). -/
theorem IsBIVPMildSolution.unique (hT : 0 ≤ T) (hz₁ : IsBIVPMildSolution sys T f zb zb' z₀ z₁)
    (hz₂ : IsBIVPMildSolution sys T f zb zb' z₀ z₂) : Set.EqOn z₁ z₂ (Icc 0 T) :=
  fun _ ht ↦ (hz₁.eq_bivpMildSolution hT ht).trans (hz₂.eq_bivpMildSolution hT ht).symm

/-- Uniqueness of `IsBIVPClassicalSolution` on `[0, T]`. -/
theorem IsBIVPClassicalSolution.unique (hz₁ : IsBIVPClassicalSolution sys T f zb z₀ z₁)
    (hz₂ : IsBIVPClassicalSolution sys T f zb z₀ z₂) : Set.EqOn z₁ z₂ (Icc 0 T) := by
  have hdiff := hz₁.sub hz₂
  rw [sub_self, sub_self, sub_self] at hdiff
  have hcl := hdiff.sub_D₀_isInhomogeneousClassicalSolutionOn continuousOn_const
    (fun t _ ↦ (hasDerivAt_const t (0 : U)).hasDerivWithinAt)
  simp only [Pi.zero_apply, map_zero, sub_zero, add_zero] at hcl
  intro t ht
  have hz := hcl.eq_duhamel_of_integrableOn integrableOn_zero ht
  simp only [Pi.sub_apply, map_zero, integral_zero, add_zero] at hz
  exact sub_eq_zero.mp hz

/-- Every classical BIVP solution with `L¹` forcing `f` and `C¹` boundary data `(zb, zb')`
on `[0, T]` (`0 ≤ T`) is an `IsBIVPMildSolution`. -/
theorem IsBIVPClassicalSolution.isBIVPMildSolution (hT : 0 ≤ T)
    (hf : IntegrableOn f (Ioc 0 T) volume) (hzb' : ContinuousOn zb' (Icc 0 T))
    (hzb : ∀ t ∈ Icc 0 T, HasDerivWithinAt zb (zb' t) (Icc 0 T) t)
    (hz : IsBIVPClassicalSolution sys T f zb z₀ z) : IsBIVPMildSolution sys T f zb zb' z₀ z :=
  (sys.isBIVPMildSolution_bivpMildSolution (fun s hs ↦ (hzb s hs).continuousWithinAt)
    (integrableOn_classical_homogenized sys hf (fun s hs ↦ (hzb s hs).continuousWithinAt) hzb')
    z₀).congr hT fun _ ht ↦ (hz.eq_bivpMildSolution hf hzb' hzb ht).symm

/-- Characterization of `IsBIVPMildSolution` on `[0, T]` (`0 ≤ T`). -/
theorem isBIVPMildSolution_iff_eqOn_bivpMildSolution (sys : BoundaryControlOperator Z U) {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → Z} {zb zb' : ℝ → U} (hzb : ContinuousOn zb (Icc 0 T))
    (hg : IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume)
    (z₀ : Z) (z : ℝ → Z) :
    IsBIVPMildSolution sys T f zb zb' z₀ z ↔
      Set.EqOn z (sys.bivpMildSolution f zb zb' z₀) (Icc 0 T) :=
  ⟨fun hz ↦ hz.eq_bivpMildSolution hT,
    fun heq ↦ (sys.isBIVPMildSolution_bivpMildSolution hzb hg z₀).congr hT heq.symm⟩

/-- **Mild well-posedness (`prop:semigroups-bcp-well-posed`)**: for `0 ≤ T`, `1 ≤ p`,
`f ∈ L^p(0, T; Z)`, `IsW1pInterval p T zb zb'`, and arbitrary `z₀ : Z`,
`sys.bivpMildSolution f zb zb' z₀` is continuous on `[0, T]`, satisfies `IsBIVPMildSolution`,
and is unique on `[0, T]`. -/
theorem BoundaryControlOperator.wellPosed (sys : BoundaryControlOperator Z U) {p : ℝ≥0∞} {T : ℝ}
    (hT : 0 ≤ T) (hp : 1 ≤ p) {f : ℝ → Z} (hf : MemLp f p (volume.restrict (Ioo 0 T)))
    {zb zb' : ℝ → U} (hzb : IsW1pInterval p T zb zb') (z₀ : Z) :
    ContinuousOn (sys.bivpMildSolution f zb zb' z₀) (Icc 0 T) ∧
      IsBIVPMildSolution sys T f zb zb' z₀ (sys.bivpMildSolution f zb zb' z₀) ∧
      ∀ z : ℝ → Z, IsBIVPMildSolution sys T f zb zb' z₀ z →
        Set.EqOn z (sys.bivpMildSolution f zb zb' z₀) (Icc 0 T) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  have hf_int : IntegrableOn f (Ioc 0 T) volume :=
    Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo (hf.integrable hp)
  have hg_int : IntegrableOn (fun s ↦ f s - sys.D₀ (zb' s) + sys.opD₀ (zb s)) (Ioc 0 T) volume :=
    (hf_int.sub (sys.D₀.integrable_comp (hzb.integrableOn_Ioc_deriv hp))).add
      (((sys.opD₀.continuous.comp_continuousOn hzb.continuousOn).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)
  exact ⟨sys.continuousOn_bivpMildSolution hzb.continuousOn hg_int z₀,
    sys.isBIVPMildSolution_bivpMildSolution hzb.continuousOn hg_int z₀,
    fun _ hz ↦ hz.eq_bivpMildSolution hT⟩

end BIVPMild

/-! ### 6. A posteriori Fattorini error estimators (`cor:semigroups-bcp-error-estimator`) -/

section ErrorEstimator

variable {Z U : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

private lemma integrableOn_exp_mul {T ω M t : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioc 0 t) volume) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ M * Real.exp (ω * (t - s)) * ψ s) (Ioc 0 t) volume := by
  have hcont : AEStronglyMeasurable (fun s ↦ M * Real.exp (ω * (t - s)))
      (volume.restrict (Ioc 0 t)) := (Continuous.aestronglyMeasurable (by fun_prop)).restrict
  refine hψ.bdd_mul (c := M * Real.exp (max ω 0 * T)) hcont
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
  exact (mul_le_mul_of_nonneg_right (le_max_left ω 0) (sub_nonneg.mpr hs.2)).trans
    (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (le_max_right ω 0))

private lemma norm_bivpMildSolution_residual_le (sys : BoundaryControlOperator Z U) {T ω M : ℝ}
    (hb : sys.S.HasGrowthBound ω M) {δ : ℝ → Z} {δb δb' : ℝ → U} (δ₀ : Z)
    (hδg : IntegrableOn (fun s ↦ δ s - sys.D₀ (δb' s) + sys.opD₀ (δb s)) (Ioc 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖sys.bivpMildSolution δ δb δb' δ₀ t‖ ≤
      ‖sys.D₀ (δb t)‖ + M * Real.exp (ω * t) * ‖δ₀ - sys.D₀ (δb 0)‖ +
        ∫ s in Ioc 0 t,
          M * Real.exp (ω * (t - s)) * ‖δ s - sys.D₀ (δb' s) + sys.opD₀ (δb s)‖ := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  rw [sys.bivpMildSolution_apply]
  have h1 : ‖sys.S.realOperator t (δ₀ - sys.D₀ (δb 0))‖ ≤
      M * Real.exp (ω * t) * ‖δ₀ - sys.D₀ (δb 0)‖ :=
    ((sys.S.realOperator t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht.1) (norm_nonneg _))
  have h2 : ‖∫ s in Ioc 0 t,
      sys.S.realOperator (t - s) (δ s - sys.D₀ (δb' s) + sys.opD₀ (δb s))‖ ≤
      ∫ s in Ioc 0 t,
        M * Real.exp (ω * (t - s)) * ‖δ s - sys.D₀ (δb' s) + sys.opD₀ (δb s)‖ :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (sys.S.integrableOn_realOperator_sub hδg ht).norm
      (integrableOn_exp_mul hM ((hδg.mono_set (Ioc_subset_Ioc_right ht.2)).norm) ht)
      measurableSet_Ioc fun s hs ↦ ((sys.S.realOperator (t - s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb.bound (t - s) (sub_nonneg.mpr hs.2)) (norm_nonneg _)))
  have htri : ‖sys.D₀ (δb t) + sys.S.realOperator t (δ₀ - sys.D₀ (δb 0)) +
      ∫ s in Ioc 0 t, sys.S.realOperator (t - s) (δ s - sys.D₀ (δb' s) + sys.opD₀ (δb s))‖ ≤
      ‖sys.D₀ (δb t)‖ + ‖sys.S.realOperator t (δ₀ - sys.D₀ (δb 0))‖ +
        ‖∫ s in Ioc 0 t, sys.S.realOperator (t - s) (δ s - sys.D₀ (δb' s) + sys.opD₀ (δb s))‖ :=
    add_le_add (norm_add_le _ _) le_rfl |>.trans' (norm_add_le _ _)
  linarith [htri, h1, h2]

/-- **Sharp integral Fattorini error estimator**: compares any two BIVP mild solutions `z₁` and
`z₂` under `S.HasGrowthBound ω M`. -/
theorem IsBIVPMildSolution.norm_sub_le {sys : BoundaryControlOperator Z U} {T ω M : ℝ}
    (hb : sys.S.HasGrowthBound ω M) {f₁ f₂ : ℝ → Z} {zb₁ zb₁' zb₂ zb₂' : ℝ → U}
    {z₀₁ z₀₂ : Z} {z₁ z₂ : ℝ → Z} (hz₁ : IsBIVPMildSolution sys T f₁ zb₁ zb₁' z₀₁ z₁)
    (hz₂ : IsBIVPMildSolution sys T f₂ zb₂ zb₂' z₀₂ z₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z₂ t - z₁ t‖ ≤ ‖sys.D₀ ((zb₂ - zb₁) t)‖ +
        M * Real.exp (ω * t) * ‖(z₀₂ - z₀₁) - sys.D₀ ((zb₂ - zb₁) 0)‖ +
        ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) *
          ‖(f₂ - f₁) s - sys.D₀ ((zb₂' - zb₁') s) + sys.opD₀ ((zb₂ - zb₁) s)‖ := by
  have hdiff := hz₂.sub hz₁
  rw [← Pi.sub_apply, hdiff.eq_bivpMildSolution (ht.1.trans ht.2) ht]
  exact norm_bivpMildSolution_residual_le sys hb (z₀₂ - z₀₁) hdiff.integrableOn_homogenized ht

/-- Sharp integral Fattorini error estimator on `bivpMildSolution` under `L^p` and `W^{1,p}`
data (`1 ≤ p`). -/
theorem BoundaryControlOperator.norm_bivpMildSolution_sub_le (sys : BoundaryControlOperator Z U)
    {p : ℝ≥0∞} {T ω M : ℝ} (hp : 1 ≤ p) (hb : sys.S.HasGrowthBound ω M) {f₁ f₂ : ℝ → Z}
    (hf₁ : MemLp f₁ p (volume.restrict (Ioo 0 T))) (hf₂ : MemLp f₂ p (volume.restrict (Ioo 0 T)))
    {zb₁ zb₁' zb₂ zb₂' : ℝ → U} (hzb₁ : IsW1pInterval p T zb₁ zb₁')
    (hzb₂ : IsW1pInterval p T zb₂ zb₂') (z₀₁ z₀₂ : Z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖sys.bivpMildSolution f₂ zb₂ zb₂' z₀₂ t - sys.bivpMildSolution f₁ zb₁ zb₁' z₀₁ t‖ ≤
      ‖sys.D₀ ((zb₂ - zb₁) t)‖ + M * Real.exp (ω * t) * ‖(z₀₂ - z₀₁) - sys.D₀ ((zb₂ - zb₁) 0)‖ +
        ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) *
          ‖(f₂ - f₁) s - sys.D₀ ((zb₂' - zb₁') s) + sys.opD₀ ((zb₂ - zb₁) s)‖ :=
  (sys.wellPosed (ht.1.trans ht.2) hp hf₁ hzb₁ z₀₁).2.1.norm_sub_le hb
    (sys.wellPosed (ht.1.trans ht.2) hp hf₂ hzb₂ z₀₂).2.1 ht

/-- **Separated operator-norm Fattorini error estimator (`cor:semigroups-bcp-error-estimator`)**
for two BIVP mild solutions `z₁` and `z₂` with `L^p` interior residual and `W^{1,p}` boundary
residual. -/
theorem IsBIVPMildSolution.norm_sub_le_opNorm {sys : BoundaryControlOperator Z U} {p : ℝ≥0∞}
    {T ω M : ℝ} (hp : 1 ≤ p) (hb : sys.S.HasGrowthBound ω M) {f₁ f₂ : ℝ → Z}
    (hδ : MemLp (f₂ - f₁) p (volume.restrict (Ioo 0 T))) {zb₁ zb₁' zb₂ zb₂' : ℝ → U}
    (hδb : IsW1pInterval p T (zb₂ - zb₁) (zb₂' - zb₁')) {z₀₁ z₀₂ : Z} {z₁ z₂ : ℝ → Z}
    (hz₁ : IsBIVPMildSolution sys T f₁ zb₁ zb₁' z₀₁ z₁)
    (hz₂ : IsBIVPMildSolution sys T f₂ zb₂ zb₂' z₀₂ z₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z₂ t - z₁ t‖ ≤ ‖sys.D₀‖ * ‖(zb₂ - zb₁) t‖ +
        M * Real.exp (ω * t) * ‖(z₀₂ - z₀₁) - sys.D₀ ((zb₂ - zb₁) 0)‖ +
        ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) *
          (‖sys.opD₀‖ * ‖(zb₂ - zb₁) s‖ + ‖sys.D₀‖ * ‖(zb₂' - zb₁') s‖ + ‖(f₂ - f₁) s‖) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have hδ_int := (Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo (hδ.integrable hp)).mono_set
    (Ioc_subset_Ioc_right ht.2)
  have hrhs_int := integrableOn_exp_mul (ω := ω) hM
    ((((hδb.integrableOn_Ioc hp).mono_set (Ioc_subset_Ioc_right ht.2)).norm.const_mul
      ‖sys.opD₀‖).add (((hδb.integrableOn_Ioc_deriv hp).mono_set
        (Ioc_subset_Ioc_right ht.2)).norm.const_mul ‖sys.D₀‖) |>.add hδ_int.norm) ht
  have hlhs_int := integrableOn_exp_mul (ω := ω) hM
    (((hz₂.sub hz₁).integrableOn_homogenized.mono_set (Ioc_subset_Ioc_right ht.2)).norm) ht
  have hint_le : (∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) *
      ‖(f₂ - f₁) s - sys.D₀ ((zb₂' - zb₁') s) + sys.opD₀ ((zb₂ - zb₁) s)‖) ≤
      ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) *
        (‖sys.opD₀‖ * ‖(zb₂ - zb₁) s‖ + ‖sys.D₀‖ * ‖(zb₂' - zb₁') s‖ + ‖(f₂ - f₁) s‖) := by
    refine setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun s _ ↦
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖(f₂ - f₁) s - sys.D₀ ((zb₂' - zb₁') s) + sys.opD₀ ((zb₂ - zb₁) s)‖
        ≤ ‖(f₂ - f₁) s - sys.D₀ ((zb₂' - zb₁') s)‖ + ‖sys.opD₀ ((zb₂ - zb₁) s)‖ :=
          norm_add_le _ _
      _ ≤ (‖(f₂ - f₁) s‖ + ‖sys.D₀ ((zb₂' - zb₁') s)‖) + ‖sys.opD₀ ((zb₂ - zb₁) s)‖ :=
          add_le_add (_root_.norm_sub_le _ _) le_rfl
      _ ≤ (‖(f₂ - f₁) s‖ + ‖sys.D₀‖ * ‖(zb₂' - zb₁') s‖) + ‖sys.opD₀‖ * ‖(zb₂ - zb₁) s‖ :=
          add_le_add (add_le_add le_rfl (sys.D₀.le_opNorm _)) (sys.opD₀.le_opNorm _)
      _ = _ := by ring
  linarith [hz₁.norm_sub_le hb hz₂ ht, sys.D₀.le_opNorm ((zb₂ - zb₁) t), hint_le]

/-- Separated operator-norm Fattorini error estimator (`cor:semigroups-bcp-error-estimator`)
directly on `bivpMildSolution` under `L^p` interior and `W^{1,p}` boundary data (`1 ≤ p`). -/
theorem BoundaryControlOperator.norm_bivpMildSolution_sub_le_opNorm
    (sys : BoundaryControlOperator Z U) {p : ℝ≥0∞} {T ω M : ℝ} (hp : 1 ≤ p)
    (hb : sys.S.HasGrowthBound ω M) {f₁ f₂ : ℝ → Z}
    (hf₁ : MemLp f₁ p (volume.restrict (Ioo 0 T))) (hf₂ : MemLp f₂ p (volume.restrict (Ioo 0 T)))
    {zb₁ zb₁' zb₂ zb₂' : ℝ → U} (hzb₁ : IsW1pInterval p T zb₁ zb₁')
    (hzb₂ : IsW1pInterval p T zb₂ zb₂') (z₀₁ z₀₂ : Z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖sys.bivpMildSolution f₂ zb₂ zb₂' z₀₂ t - sys.bivpMildSolution f₁ zb₁ zb₁' z₀₁ t‖ ≤
      ‖sys.D₀‖ * ‖(zb₂ - zb₁) t‖ + M * Real.exp (ω * t) * ‖(z₀₂ - z₀₁) - sys.D₀ ((zb₂ - zb₁) 0)‖ +
        ∫ s in Ioc 0 t, M * Real.exp (ω * (t - s)) *
          (‖sys.opD₀‖ * ‖(zb₂ - zb₁) s‖ + ‖sys.D₀‖ * ‖(zb₂' - zb₁') s‖ + ‖(f₂ - f₁) s‖) :=
  (sys.wellPosed (ht.1.trans ht.2) hp hf₁ hzb₁ z₀₁).2.1.norm_sub_le_opNorm hp hb
    (hf₂.sub hf₁) (hzb₂.sub hzb₁) (sys.wellPosed (ht.1.trans ht.2) hp hf₂ hzb₂ z₀₂).2.1 ht

end ErrorEstimator

/-! ### 7. Infinite-dimensional non-vacuity witness on `ℓ²(ℕ; ℝ)` -/

section Witness

private abbrev L2SeqReal : Type := lp (fun _ : ℕ ↦ ℝ) 2

private def diagSemigroup : StronglyContinuousSemigroup L2SeqReal :=
  StronglyContinuousSemigroup.ofLpMultiplication (p := 2) (by norm_num)
    (fun n : ℕ ↦ (n : ℝ) + 1) 1 (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma diagSemigroup_hasGrowthBound : diagSemigroup.HasGrowthBound (-1) 1 :=
  StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound (p := 2) (by norm_num)
    (fun n : ℕ ↦ (n : ℝ) + 1) 1 (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])

private def diagDirichletVec : L2SeqReal :=
  ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), by
    change Memℓp (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]
    refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      Nat.succ_injective).congr fun n ↦ ?_
    simp only [Function.comp_def, Real.rpow_two, one_div, Real.norm_eq_abs, sq_abs, inv_pow,
      Nat.cast_succ]⟩

private lemma diagDirichletVec_not_mem_domain :
    diagDirichletVec ∉ diagSemigroup.generator.domain := by
  rw [diagSemigroup.generator_domain, diagSemigroup,
    StronglyContinuousSemigroup.ofLpMultiplication_mem_domain_iff]
  intro hmem
  have hsum : Summable (fun n : ℕ ↦ ‖((n : ℝ) + 1) * diagDirichletVec n‖ ^ (2 : ℝ)) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp hmem
  have hconst : (fun n : ℕ ↦ ‖((n : ℝ) + 1) * diagDirichletVec n‖ ^ (2 : ℝ)) = fun _ ↦ 1 := by
    ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    change ‖((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))‖ ^ (2 : ℝ) = 1
    rw [mul_one_div_cancel hne, norm_one, Real.one_rpow]
  rw [hconst] at hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

private abbrev diagAmax : L2SeqReal →ₗ.[ℝ] L2SeqReal :=
  diagSemigroup.generator.supSpanSingleton diagDirichletVec 0 diagDirichletVec_not_mem_domain

private abbrev diagBop : L2SeqReal →ₗ.[ℝ] ℝ :=
  (LinearPMap.mk diagSemigroup.generator.domain 0).supSpanSingleton diagDirichletVec (1 : ℝ)
    diagDirichletVec_not_mem_domain

private lemma diagAmax_D₀_eq_zero (u : ℝ) : diagAmax ⟨u • diagDirichletVec,
    Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨u, rfl⟩)⟩ = 0 := by
  rw [LinearPMap.supSpanSingleton_apply_smul_self, smul_zero]
private lemma diagBop_D₀_eq (u : ℝ) : diagBop ⟨u • diagDirichletVec,
    Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨u, rfl⟩)⟩ = u := by
  rw [LinearPMap.supSpanSingleton_apply_smul_self, RingHom.id_apply, smul_eq_mul, mul_one]
private lemma integral_exp_neg_zero (t : ℝ) :
    ∫ u in (0 : ℝ)..t, Real.exp (-u) = 1 - Real.exp (-t) := by
  have hd : ∀ u ∈ Set.uIcc 0 t, HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-u)) u :=
    fun u _ ↦ by simpa [Function.comp_def] using ((hasDerivAt_id u).neg.exp).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [neg_zero, Real.exp_zero]; ring

/-- Infinite-dimensional witness of a `BoundaryControlOperator` on `ℓ²(ℕ; ℝ)` with `U = ℝ`,
diagonal contraction semigroup `S(t) x = (n ↦ exp (-(n + 1) t) * x n)`, non-domain Dirichlet
vector `d₀ n = 1 / (n + 1)`, `D₀ c = c • d₀`, and `opD₀ = 0`. -/
def diagBoundaryControlOperator : BoundaryControlOperator (lp (fun _ : ℕ ↦ ℝ) 2) ℝ where
  Amax := diagAmax
  Bop := diagBop
  dom_le := le_rfl
  S := diagSemigroup
  generator_eq := by
    refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
    · ext x
      rw [LinearPMap.domRestrict_domain, inf_eq_left.mpr (Submodule.map_subtype_le _ _),
        Submodule.mem_map]
      refine ⟨fun hx ↦ ⟨⟨x, Submodule.mem_sup_left hx⟩, LinearMap.mem_ker.mpr ?_, rfl⟩,
        fun ⟨y, hyker, hyx⟩ ↦ ?_⟩
      · have h1 := LinearPMap.supSpanSingleton_apply_mk
          (LinearPMap.mk diagSemigroup.generator.domain (0 : _ →ₗ[ℝ] ℝ)) diagDirichletVec (1 : ℝ)
          diagDirichletVec_not_mem_domain x hx (0 : ℝ)
        have hmk : (⟨x, Submodule.mem_sup_left hx⟩ : diagBop.domain) =
            ⟨x + (0 : ℝ) • diagDirichletVec, Submodule.mem_sup.2
              ⟨x, hx, _, Submodule.mem_span_singleton.2 ⟨0, rfl⟩, rfl⟩⟩ := Subtype.ext (by simp)
        exact (congrArg diagBop hmk).trans (by simpa using h1)
      · obtain ⟨s, c, hsy, hBy⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton
          (LinearPMap.mk diagSemigroup.generator.domain (0 : _ →ₗ[ℝ] ℝ)) (1 : ℝ)
          diagDirichletVec_not_mem_domain y
        have hc0 : c = 0 := by
          have hy0 : diagBop y = 0 := LinearMap.mem_ker.mp hyker
          rw [hy0] at hBy; simpa using hBy.symm
        change (y : L2SeqReal) = x at hyx
        rw [← hyx, hsy, hc0, zero_smul, add_zero]; exact s.2
    · have hdom : x ∈ diagAmax.domain := Submodule.mem_sup_left hx₁
      have h1 := LinearPMap.supSpanSingleton_apply_mk diagSemigroup.generator diagDirichletVec 0
        diagDirichletVec_not_mem_domain x hx₁ (0 : ℝ)
      have hmk : (⟨x, hdom⟩ : diagAmax.domain) =
          ⟨x + (0 : ℝ) • diagDirichletVec, Submodule.mem_sup.2
            ⟨x, hx₁, _, Submodule.mem_span_singleton.2 ⟨0, rfl⟩, rfl⟩⟩ := Subtype.ext (by simp)
      have hle : diagAmax.domRestrict (Submodule.map diagAmax.domain.subtype
          (LinearMap.ker (diagBop.toFun.comp (Submodule.inclusion le_rfl)))) ≤ diagAmax :=
        LinearPMap.domRestrict_le
      refine Eq.trans ?_ (hle.2 (x := ⟨x, hx₂⟩) (y := ⟨x, hdom⟩) rfl).symm
      rw [hmk, h1]; simp
  D₀ := (ContinuousLinearMap.id ℝ ℝ).smulRight diagDirichletVec
  D₀_mem_domain u := Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨u, rfl⟩)
  Bop_D₀ u := diagBop_D₀_eq u
  continuous_Amax_D₀ := continuous_const.congr fun u ↦ (diagAmax_D₀_eq_zero u).symm

private lemma diagBoundaryControlOperator_S_eq :
    diagBoundaryControlOperator.S = diagSemigroup := by rw [diagBoundaryControlOperator]
private lemma diagBoundaryControlOperator_D₀_eq :
    diagBoundaryControlOperator.D₀ = (ContinuousLinearMap.id ℝ ℝ).smulRight diagDirichletVec := by
  rw [diagBoundaryControlOperator]
private lemma diagBoundaryControlOperator_Amax_eq :
    diagBoundaryControlOperator.Amax = diagAmax := by rw [diagBoundaryControlOperator]

/-- Non-vanishing of `diagBoundaryControlOperator.D₀ 1`. -/
theorem diagBoundaryControlOperator_D₀_one_ne_zero : diagBoundaryControlOperator.D₀ 1 ≠ 0 :=
  fun h ↦ by
    have h0 : (diagBoundaryControlOperator.D₀ 1) 0 = 0 :=
      congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h
    have h1 : (diagBoundaryControlOperator.D₀ 1) 0 = 1 := by
      rw [diagBoundaryControlOperator_D₀_eq]; simp [diagDirichletVec]
    linarith

/-- On `diagBoundaryControlOperator`, `opD₀ = 0`. -/
theorem diagBoundaryControlOperator_opD₀_eq_zero : diagBoundaryControlOperator.opD₀ = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [diagBoundaryControlOperator.opD₀_apply]
  have hmem := diagBoundaryControlOperator.D₀_mem_domain u
  have hmem' : u • diagDirichletVec ∈ diagAmax.domain :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨u, rfl⟩)
  have hval : diagBoundaryControlOperator.D₀ u = u • diagDirichletVec := by
    rw [diagBoundaryControlOperator_D₀_eq]; simp
  rw [LinearPMap.congr_fun diagBoundaryControlOperator_Amax_eq hmem (hval ▸ hmem')]
  exact (congrArg diagAmax (Subtype.ext hval :
    (⟨diagBoundaryControlOperator.D₀ u, hval ▸ hmem'⟩ : diagAmax.domain) =
      ⟨u • diagDirichletVec, hmem'⟩)).trans (diagAmax_D₀_eq_zero u)

/-- `diagBoundaryControlOperator.S` satisfies `HasGrowthBound (-1) 1`. -/
theorem diagBoundaryControlOperator_hasGrowthBound :
    diagBoundaryControlOperator.S.HasGrowthBound (-1) 1 := by
  rw [diagBoundaryControlOperator_S_eq]; exact diagSemigroup_hasGrowthBound

/-- The linear ramp boundary control `zb(t) = t` on `[0, T]` (`0 ≤ T`, `f = 0`, `z₀ = 0`)
produces a genuine `IsBIVPMildSolution` on `diagBoundaryControlOperator`. -/
theorem diagBoundaryControlOperator_isBIVPMildSolution {T : ℝ} (hT : 0 ≤ T) :
    IsBIVPMildSolution diagBoundaryControlOperator T 0 (fun t ↦ t) (fun _ ↦ 1) 0
      (diagBoundaryControlOperator.bivpMildSolution 0 (fun t ↦ t) (fun _ ↦ 1) 0) :=
  (diagBoundaryControlOperator.wellPosed (p := 2) hT (by norm_num)
    (MemLp.zero : MemLp (0 : ℝ → lp (fun _ : ℕ ↦ ℝ) 2) 2 (volume.restrict (Ioo 0 T)))
    (IsW1pInterval.of_hasDerivWithinAt continuousOn_const
      (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)) 0).2.1

/-- The mild solution witness at `t = 1` is nonzero: its `0`-th coordinate equals `exp (-1)`. -/
theorem diagBoundaryControlOperator_mild_witness_ne_zero :
    diagBoundaryControlOperator.bivpMildSolution 0 (fun t ↦ t) (fun _ ↦ 1) 0 1 ≠ 0 ∧
      Real.exp (-1) ≤
        ‖diagBoundaryControlOperator.bivpMildSolution 0 (fun t ↦ t) (fun _ ↦ 1) 0 1‖ := by
  let z := diagBoundaryControlOperator.bivpMildSolution 0 (fun t ↦ t) (fun _ ↦ 1) 0
  have hint : IntegrableOn
      (fun s ↦ diagSemigroup.realOperator (1 - s) (-diagDirichletVec)) (Ioc 0 1) volume :=
    diagSemigroup.integrableOn_realOperator_sub (integrableOn_const measure_Ioc_lt_top.ne)
      (right_mem_Icc.mpr zero_le_one)
  have hev : (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) (z 1) = Real.exp (-1) := by
    dsimp only [z]
    rw [diagBoundaryControlOperator.bivpMildSolution_apply,
      diagBoundaryControlOperator_opD₀_eq_zero, diagBoundaryControlOperator_S_eq,
      diagBoundaryControlOperator_D₀_eq]
    simp only [Pi.zero_apply, zero_apply, add_zero, zero_sub,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, sub_zero,
      map_zero, map_add]
    rw [← (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).integral_comp_comm hint.integrable]
    have hcoord : ∫ s in Ioc 0 1,
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0)
          (diagSemigroup.realOperator (1 - s) (-diagDirichletVec)) =
        ∫ s in (0 : ℝ)..1, -(Real.exp (-(1 - s))) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      change (diagSemigroup.realOperator (1 - s) (-diagDirichletVec)) 0 = _
      rw [map_neg, lp.coeFn_neg, Pi.neg_apply, StronglyContinuousSemigroup.realOperator_def,
        diagSemigroup, StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply,
        Real.coe_toNNReal (1 - s) (sub_nonneg.mpr hs.2)]
      simp [diagDirichletVec]
    rw [hcoord, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-u)) 1, sub_zero, sub_self,
      integral_exp_neg_zero]
    change diagDirichletVec 0 + -(1 - Real.exp (-1)) = Real.exp (-1)
    have hd0 : diagDirichletVec 0 = 1 := by simp [diagDirichletVec]
    rw [hd0]; ring
  have hpos : 0 ≤ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) (z 1) := by
    rw [hev]; exact (Real.exp_pos (-1)).le
  have hle : Real.exp (-1) ≤ ‖z 1‖ := by
    rw [← hev, ← Real.norm_of_nonneg hpos]
    exact lp.norm_apply_le_norm (by norm_num) (z 1) 0
  exact ⟨fun h0 ↦ by change z 1 = 0 at h0; rw [h0, norm_zero] at hle; linarith [Real.exp_pos (-1)],
    hle⟩

/-- Explicit a posteriori Fattorini bound on `diagBoundaryControlOperator` for `zb(t) = t`:
`‖z t‖ ≤ (t + 1 - Real.exp (-t)) * ‖D₀ 1‖` for all `t ∈ [0, T]`. -/
theorem diagBoundaryControlOperator_mild_witness_bound {T : ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖diagBoundaryControlOperator.bivpMildSolution 0 (fun s ↦ s) (fun _ ↦ 1) 0 t‖ ≤
      (t + 1 - Real.exp (-t)) * ‖diagBoundaryControlOperator.D₀ 1‖ := by
  have hbound := diagBoundaryControlOperator.norm_bivpMildSolution_sub_le_opNorm (p := 2)
    (by norm_num) diagBoundaryControlOperator_hasGrowthBound (MemLp.zero) (MemLp.zero)
    (isW1pInterval_zero 2 T) (IsW1pInterval.of_hasDerivWithinAt continuousOn_const
      (fun s _ ↦ (hasDerivAt_id s).hasDerivWithinAt)) 0 0 ht
  have h0data : diagBoundaryControlOperator.bivpMildSolution 0 0 0 0 t = 0 :=
    diagBoundaryControlOperator.bivpMildSolution_zero_data t
  have hD₀_norm : ‖diagBoundaryControlOperator.D₀‖ = ‖diagBoundaryControlOperator.D₀ 1‖ := by
    rw [diagBoundaryControlOperator_D₀_eq, ContinuousLinearMap.norm_smulRight_apply,
      ContinuousLinearMap.norm_id, one_mul]
    simp
  have heq_int : ∫ s in Ioc 0 t, (1 : ℝ) * Real.exp ((-1 : ℝ) * (t - s)) *
      ((0 : ℝ) * ‖s‖ + ‖diagBoundaryControlOperator.D₀ 1‖ * ‖(1 : ℝ)‖) =
      (1 - Real.exp (-t)) * ‖diagBoundaryControlOperator.D₀ 1‖ := by
    simp only [zero_mul, zero_add, one_mul, Real.norm_eq_abs, abs_one, mul_one, neg_mul,
      ← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-u)) t, sub_zero, sub_self,
      integral_exp_neg_zero]
  rw [h0data, sub_zero] at hbound
  simp only [Pi.sub_apply, Pi.zero_apply, id_eq, sub_zero, map_zero, norm_zero, mul_zero,
    add_zero, hD₀_norm, Real.norm_of_nonneg ht.1, diagBoundaryControlOperator_opD₀_eq_zero]
    at hbound
  rw [heq_int] at hbound
  exact hbound.trans_eq (by ring)

end Witness

end SemigroupTheory
