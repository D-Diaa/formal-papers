module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.Finiteness
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.NumberedFiber

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Bijection
import TauCeti.Analysis.Complex.Circle
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.GroupTheory.Finiteness
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Maps.Proper.SecondCountable

/-!
# Countability of Fundamental Groups, Metrizability of Universal Covers, and van Kampen Vanishing

Point-set countability, Urysohn metrizability, finite-index subgroup counting, and Seifert--van
Kampen vanishing on locally path-connected, semilocally simply connected spaces:

1. **Path-homotopy and fundamental-group countability**: second-countability of `Path x y` and
   countability of `Path.Homotopic.Quotient x y`, `FundamentalGroup X x`, and its abelianization
   over second-countable and separable metrizable spaces.
2. **Universal and subgroup covers**: fibre countability, two-way second-countability, and Urysohn
   separability/metrizability of `TauCeti.UniversalCover x₀` and
   `TauCeti.UniversalCover.SubgroupQuotient x₀ H` (including the finite-index converse).
3. **Finite-index subgroups and degree-`n` coverings**: Marshall Hall finiteness of index-`n`
   subgroups (`n ≠ 0`), countability of finite-index subgroups, `[Nontrivial]` and `n ≠ 0`
   witnesses, `TauCeti.ConnectedPointedCoverClass.recoveredSubgroupEquiv`, and finiteness of
   `TauCeti.ConnectedPointedCoverClass` and `TauCeti.ConnectedCoverClass`.
4. **Seifert--van Kampen vanishing**: triviality of `FundamentalGroup X x`, `PathConnectedSpace X`,
   and `SimplyConnectedSpace X` from ambient-null-homotopic covers with path-connected pairwise
   intersections, plus `[Nontrivial]` witnesses on `Set.Icc (0 : ℝ) 1` and `Circle`.

## Main declarations

* Path-homotopy and `π₁` countability: `Path.instSecondCountableTopology`,
  `Path.Homotopic.Quotient.countable_of_semilocallySimplyConnectedOn`,
  `Path.Homotopic.Quotient.instCountable`, `FundamentalGroup.instCountable`,
  `FundamentalGroup.instCountableAbelianization`,
  `Path.Homotopic.Quotient.countable_of_separableSpace_of_semilocallySimplyConnectedOn`,
  `Path.Homotopic.Quotient.countable_of_separableSpace`,
  `FundamentalGroup.countable_of_separableSpace`,
  `FundamentalGroup.countable_abelianization_of_separableSpace`.
* Universal and subgroup covers: `TauCeti.UniversalCover.countable_fiber_proj`,
  `TauCeti.UniversalCover.countable_fiber_subgroupQuotientProj`,
  `TauCeti.UniversalCover.instSecondCountableTopology`,
  `TauCeti.UniversalCover.instSecondCountableTopologySubgroupQuotient`,
  `TauCeti.UniversalCover.secondCountableTopology_iff`,
  `TauCeti.UniversalCover.secondCountableTopology_subgroupQuotient_iff`,
  `TauCeti.UniversalCover.separableSpace_and_metrizableSpace_of_t3Space`,
  `TauCeti.UniversalCover.separableSpace_and_metrizableSpace_subgroupQuotient_of_t3Space`,
  `TauCeti.UniversalCover.separableSpace_and_metrizableSpace_of_separableSpace`,
  `TauCeti.UniversalCover.separableSpace_and_metrizableSpace_subgroupQuotient_of_separableSpace`,
  `TauCeti.UniversalCover.finite_fiber_subgroupQuotientProj_of_finiteIndex`,
  `TauCeti.UniversalCover.separableSpace_and_metrizableSpace_subgroupQuotient_iff`.
* Finite-index subgroups and covers: `Subgroup.finite_setOf_index_eq`,
  `Subgroup.finite_subtype_index_eq`, `Subgroup.countable_setOf_index_ne_zero`,
  `Subgroup.instCountableSubtypeFiniteIndex`,
  `Subgroup.nonempty_and_finite_setOf_index_eq_two_multiplicative_int`,
  `Subgroup.fg_and_infinite_setOf_index_eq_zero_multiplicative_int_prod`,
  `TauCeti.ConnectedPointedCover.recoveredSubgroup`,
  `TauCeti.ConnectedPointedCoverClass.recoveredSubgroup`,
  `TauCeti.ConnectedPointedCoverClass.recoveredSubgroup_injective`,
  `TauCeti.ConnectedPointedCoverClass.recoveredSubgroup_bijective`,
  `TauCeti.ConnectedPointedCoverClass.recoveredSubgroupEquiv`,
  `TauCeti.ConnectedPointedCoverClass.finite`, `TauCeti.ConnectedCoverClass.finite`.
* Van Kampen vanishing: `TauCeti.FundamentalGroup.subsingleton_and_homotopic_refl_of_cover`,
  `TauCeti.FundamentalGroup.subsingleton_and_homotopic_refl_of_cover_range_eq_bot`,
  `TauCeti.FundamentalGroup.subsingleton_and_homotopic_refl_of_cover_isPathHomotopyTrivial`,
  `TauCeti.pathConnectedSpace_and_simplyConnectedSpace_of_cover`,
  `TauCeti.simplyConnectedSpace_of_cover_range_eq_bot`,
  `TauCeti.simplyConnectedSpace_of_cover_isPathHomotopyTrivial`,
  `TauCeti.simplyConnectedSpace_of_binary_cover`,
  `TauCeti.exists_nontrivial_simplyConnected_binary_cover_icc`,
  `TauCeti.circle_punctured_arcs_not_simplyConnected`.
-/

public section
open CategoryTheory Filter Function Set Topology TopologicalSpace
universe u

/-! ### Countability of Path-Homotopy Quotients and Fundamental Groups -/

section PathAndFundamentalGroupCountability

variable {X : Type*} [TopologicalSpace X]

namespace Path

/-- When `X` is second-countable, the path space `Path x y` equipped with the subspace topology
induced from the compact-open mapping space `C(unitInterval, X)` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] (x y : X) :
    SecondCountableTopology (Path x y) := by
  have hemb : IsEmbedding (Path.toContinuousMap : Path x y → C(unitInterval, X)) :=
    ⟨⟨rfl⟩, fun _ _ h ↦ Path.ext (funext fun t ↦ DFunLike.congr_fun h t)⟩
  exact hemb.secondCountableTopology

end Path

/-- On a locally path-connected, second-countable space `X`, if `X` is semilocally simply connected
along the image of every path from `x` to `y`, then the endpoint-fixing path-homotopy quotient
`Path.Homotopic.Quotient x y` is countable. -/
theorem Path.Homotopic.Quotient.countable_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] [SecondCountableTopology X] {x y : X}
    (hslsc : ∀ p : Path x y, SemilocallySimplyConnectedOn (Set.range p)) :
    Countable (Path.Homotopic.Quotient x y) := by
  have _ := Path.Homotopic.Quotient.discreteTopology_of_semilocallySimplyConnectedOn hslsc
  have hq : IsQuotientMap (Path.Homotopic.Quotient.mk : Path x y → Path.Homotopic.Quotient x y) :=
    ⟨⟨rfl⟩, Quotient.mk''_surjective⟩
  have _ : SeparableSpace (Path.Homotopic.Quotient x y) := hq.separableSpace
  exact separableSpace_iff_countable.mp inferInstance

namespace Path.Homotopic.Quotient

/-- On a locally path-connected, second-countable, semilocally simply connected space `X`, every
path-homotopy quotient `Path.Homotopic.Quotient x y` is countable. -/
instance instCountable [LocallyPathConnectedSpace X]
    [SecondCountableTopology X] [TauCeti.SemilocallySimplyConnectedSpace X] (x y : X) :
    Countable (Path.Homotopic.Quotient x y) :=
  countable_of_semilocallySimplyConnectedOn fun p ↦ .of_semilocallySimplyConnectedSpace (range p)

end Path.Homotopic.Quotient

namespace FundamentalGroup

/-- On a locally path-connected, second-countable, semilocally simply connected space `X`, the
fundamental group `FundamentalGroup X x` at any basepoint `x` is countable. -/
instance instCountable [LocallyPathConnectedSpace X] [SecondCountableTopology X]
    [TauCeti.SemilocallySimplyConnectedSpace X] (x : X) : Countable (FundamentalGroup X x) :=
  Function.Injective.countable (f := FundamentalGroup.toPath) fun _ _ h ↦ CategoryTheory.End.ext h

/-- On a locally path-connected, second-countable, semilocally simply connected space `X`, the
abelianized fundamental group `Abelianization (FundamentalGroup X x)` is countable. -/
instance instCountableAbelianization [LocallyPathConnectedSpace X]
    [SecondCountableTopology X] [TauCeti.SemilocallySimplyConnectedSpace X] (x : X) :
    Countable (Group.Abelianization (FundamentalGroup X x)) :=
  Quotient.countable

end FundamentalGroup

private lemma secondCountable_of_separable_metrizable (Y : Type*) [TopologicalSpace Y]
    [SeparableSpace Y] [MetrizableSpace Y] : SecondCountableTopology Y := by
  let _ : UniformSpace Y := pseudoMetrizableSpaceUniformity Y
  have _ := pseudoMetrizableSpaceUniformity_countably_generated Y
  exact UniformSpace.secondCountable_of_separable Y

/-- On a locally path-connected, separable, metrizable space `X`, if `X` is semilocally simply
connected along the image of every path from `x` to `y`, then `Path.Homotopic.Quotient x y` is
countable. -/
theorem Path.Homotopic.Quotient.countable_of_separableSpace_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] [SeparableSpace X] [MetrizableSpace X] {x y : X}
    (hslsc : ∀ p : Path x y, SemilocallySimplyConnectedOn (Set.range p)) :
    Countable (Path.Homotopic.Quotient x y) :=
  have _ := secondCountable_of_separable_metrizable X
  countable_of_semilocallySimplyConnectedOn hslsc

/-- On a locally path-connected, separable, metrizable, semilocally simply connected space `X`,
every path-homotopy quotient `Path.Homotopic.Quotient x y` is countable. -/
theorem Path.Homotopic.Quotient.countable_of_separableSpace [LocallyPathConnectedSpace X]
    [SeparableSpace X] [MetrizableSpace X] [TauCeti.SemilocallySimplyConnectedSpace X] (x y : X) :
    Countable (Path.Homotopic.Quotient x y) :=
  countable_of_separableSpace_of_semilocallySimplyConnectedOn fun p ↦
    .of_semilocallySimplyConnectedSpace (Set.range p)

/-- On a locally path-connected, separable, metrizable, semilocally simply connected space `X`,
the fundamental group `FundamentalGroup X x` at any basepoint `x` is countable. -/
theorem FundamentalGroup.countable_of_separableSpace [LocallyPathConnectedSpace X]
    [SeparableSpace X] [MetrizableSpace X] [TauCeti.SemilocallySimplyConnectedSpace X] (x : X) :
    Countable (FundamentalGroup X x) := by
  have _ := secondCountable_of_separable_metrizable X; infer_instance

/-- On a locally path-connected, separable, metrizable, semilocally simply connected space `X`,
the abelianization `Abelianization (FundamentalGroup X x)` is countable. -/
theorem FundamentalGroup.countable_abelianization_of_separableSpace [LocallyPathConnectedSpace X]
    [SeparableSpace X] [MetrizableSpace X] [TauCeti.SemilocallySimplyConnectedSpace X] (x : X) :
    Countable (Group.Abelianization (FundamentalGroup X x)) := by
  have _ := secondCountable_of_separable_metrizable X; infer_instance

end PathAndFundamentalGroupCountability

/-! ### Second-Countability and Urysohn Metrizability of Universal and Subgroup Covers -/

section UniversalAndSubgroupCoverMetrizability

private lemma isCoveringMap_secondCountable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SecondCountableTopology X] {p : E → X} (hp : IsCoveringMap p)
    (hcnt : ∀ x, Countable (p ⁻¹' {x})) : SecondCountableTopology E := by
  choose hd U hxU hUo hpUo H _ using hp
  obtain ⟨S, hSc, hScov⟩ :=
    TopologicalSpace.countable_cover_nhds fun x ↦ (hUo x).mem_nhds (hxU x)
  have : Countable S := hSc.to_subtype
  have hcov : (⋃ s : S, p ⁻¹' U s.1) = univ := by
    ext e; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, Subtype.exists]
    simpa only [mem_iUnion, exists_prop] using (hScov.symm ▸ mem_univ (p e) : p e ∈ ⋃ x ∈ S, U x)
  have (s : S) : SecondCountableTopology (p ⁻¹' U s.1) := by
    let _ := hd s.1; have := hcnt s.1; exact (H s.1).isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (fun s : S ↦ hpUo s.1) hcov

private lemma isCoveringMap_t3Space {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T3Space X] {p : E → X} (hp : IsCoveringMap p) : T3Space E := by
  have ht0 : T0Space E := (t0Space_iff_inseparable E).mpr fun e₁ _ hins ↦
    let ⟨φ, he₁, hφ⟩ := hp.isLocalHomeomorph e₁
    φ.injOn he₁ ((hins.mem_open_iff φ.open_source).mp he₁) (hφ ▸ (hins.map hp.continuous).eq)
  have hreg : RegularSpace E := RegularSpace.of_exists_mem_nhds_isClosed_subset fun e W hW ↦ by
    obtain ⟨hd, U, hxU, hUo, hpUo, H, hH⟩ := hp (p e); let _ := hd
    let i₀ : p ⁻¹' {p e} := (H ⟨e, hxU⟩).2
    let S : Set E := Subtype.val '' (Prod.snd ∘ H ⁻¹' {i₀})
    let O : Set E := Subtype.val '' (Prod.snd ∘ H ⁻¹' ({i₀}ᶜ))
    have hSo : IsOpen S := hpUo.isOpenMap_subtype_val _
      ((isOpen_discrete {i₀}).preimage (continuous_snd.comp H.continuous))
    have hOo : IsOpen O := hpUo.isOpenMap_subtype_val _
      ((isOpen_discrete ({i₀}ᶜ)).preimage (continuous_snd.comp H.continuous))
    obtain ⟨W₀, hW₀sub, hW₀o, heW₀⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem hW (hSo.mem_nhds ⟨⟨e, hxU⟩, rfl, rfl⟩))
    obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hC_sub⟩ :=
      (closed_nhds_basis (p e)).mem_iff.mp
        (Filter.inter_mem ((hp.isOpenMap W₀ hW₀o).mem_nhds ⟨e, heW₀, rfl⟩) (hUo.mem_nhds hxU))
    refine ⟨p ⁻¹' C ∩ Oᶜ, ?_, (hC_closed.preimage hp.continuous).inter hOo.isClosed_compl, ?_⟩
    · refine Filter.inter_mem (hp.continuous.continuousAt.preimage_mem_nhds hC_nhds) ?_
      refine Filter.mem_of_superset (hSo.mem_nhds ⟨⟨e, hxU⟩, rfl, rfl⟩) ?_
      rintro z ⟨⟨z', hz'U⟩, hz'_eq, rfl⟩ ⟨⟨z'', hz''U⟩, hz''_ne, hz_eq⟩
      cases Subtype.ext hz_eq; exact hz''_ne hz'_eq
    · rintro z ⟨hzC, hzO⟩
      have hzU : p z ∈ U := (hC_sub hzC).2
      have hzi₀ : (H ⟨z, hzU⟩).2 = i₀ := by by_contra hne; exact hzO ⟨⟨z, hzU⟩, hne, rfl⟩
      obtain ⟨w, hwW₀, hpw⟩ := (hC_sub hzC).1
      obtain ⟨⟨w', hw'U⟩, hw'_i₀, rfl⟩ := (hW₀sub hwW₀).2
      have hzw : z = w' := congrArg Subtype.val (H.injective
        (Prod.ext (Subtype.ext (by rw [hH, hH, hpw])) (hzi₀.trans hw'_i₀.symm)))
      rw [hzw]; exact (hW₀sub hwW₀).1
  infer_instance

private lemma isProperMap_t3Space {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T3Space E] {p : E → X} (hp : IsProperMap p) (hsurj : Surjective p) : T3Space X := by
  have ht1 : T1Space X := ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    simpa only [image_singleton] using hp.isClosedMap {x} isClosed_singleton⟩
  have hreg : RegularSpace X := ⟨fun {s y} hs hy ↦ by
    rcases SeparatedNhds.of_isCompact_isClosed (hp.isCompact_preimage isCompact_singleton)
      (hs.preimage hp.continuous) ((disjoint_singleton_left.mpr hy).preimage p)
      with ⟨U, V, hUo, hVo, hyU, hsV, hUV⟩
    have hsep : SeparatedNhds s {y} :=
      ⟨kernImage p V, kernImage p U, isClosedMap_iff_kernImage.mp hp.isClosedMap hVo,
        isClosedMap_iff_kernImage.mp hp.isClosedMap hUo, subset_kernImage_iff.mpr hsV,
        subset_kernImage_iff.mpr hyU, disjoint_left.mpr fun z hzV hzU ↦ by
          obtain ⟨x, rfl⟩ := hsurj z; exact disjoint_left.mp hUV.symm (hzV rfl) (hzU rfl)⟩
    simpa only [nhdsSet_singleton] using hsep.disjoint_nhdsSet⟩
  infer_instance

namespace TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [TauCeti.SemilocallySimplyConnectedSpace X]

/-- Over a locally path-connected, second-countable, semilocally simply connected space `X`, every
fibre `(proj : UniversalCover x₀ → X) ⁻¹' {x}` of the based-path universal cover is countable. -/
theorem countable_fiber_proj [SecondCountableTopology X] (x₀ x : X) :
    Countable ((proj : UniversalCover x₀ → X) ⁻¹' {x}) := by
  refine Function.Injective.countable
    (f := fun e : (proj : UniversalCover x₀ → X) ⁻¹' {x} ↦
      cast (congrArg (Path.Homotopic.Quotient x₀) (Set.mem_singleton_iff.mp e.2)) e.1.path) ?_
  rintro ⟨⟨x₁, q₁⟩, hx₁⟩ ⟨⟨x₂, q₂⟩, hx₂⟩ h
  have h1 : x = x₁ := (Set.mem_singleton_iff.mp hx₁).symm
  have h2 : x = x₂ := (Set.mem_singleton_iff.mp hx₂).symm
  subst h1; subst h2
  exact Subtype.ext (congrArg (UniversalCover.mk x) h)

/-- Over a locally path-connected, second-countable, semilocally simply connected space `X`, every
fibre `subgroupQuotientProj x₀ H ⁻¹' {x}` of any subgroup quotient cover is countable. -/
theorem countable_fiber_subgroupQuotientProj [SecondCountableTopology X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (x : X) :
    Countable (subgroupQuotientProj x₀ H ⁻¹' {x}) := by
  have := countable_fiber_proj x₀ x
  let q : (proj : UniversalCover x₀ → X) ⁻¹' {x} → subgroupQuotientProj x₀ H ⁻¹' {x} :=
    fun e ↦ ⟨subgroupQuotientMap x₀ H e.1, by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, subgroupQuotientMap_apply,
        subgroupQuotientProj_mk] using e.2⟩
  refine Function.Surjective.countable (f := q) ?_
  rintro ⟨y, hy⟩
  induction y using Quotient.inductionOn' with
  | h e =>
    have he : proj e = x := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, subgroupQuotientProj_mk] using hy
    exact ⟨⟨e, Set.mem_singleton_iff.mpr he⟩, Subtype.ext (subgroupQuotientMap_apply x₀ H e)⟩

/-- The based-path universal cover `UniversalCover x₀` of a locally path-connected,
second-countable, semilocally simply connected space `X` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] (x₀ : X) :
    SecondCountableTopology (UniversalCover x₀) :=
  isCoveringMap_secondCountable (isCoveringMap x₀) (countable_fiber_proj x₀)

/-- Every subgroup quotient cover `SubgroupQuotient x₀ H` of a locally path-connected,
second-countable, semilocally simply connected space `X` is second-countable. -/
instance instSecondCountableTopologySubgroupQuotient [SecondCountableTopology X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    SecondCountableTopology (SubgroupQuotient x₀ H) :=
  isCoveringMap_secondCountable (isCoveringMap_subgroupQuotientProj x₀ H)
    (countable_fiber_subgroupQuotientProj x₀ H)

/-- On a path-connected, locally path-connected, semilocally simply connected space `X`, the
based-path universal cover `UniversalCover x₀` is second-countable if and only if `X` is
second-countable. -/
theorem secondCountableTopology_iff [PathConnectedSpace X] (x₀ : X) :
    SecondCountableTopology (UniversalCover x₀) ↔ SecondCountableTopology X :=
  ⟨fun _ ↦ ((isCoveringMap x₀).isOpenQuotientMap proj_surjective).secondCountableTopology,
    fun _ ↦ inferInstance⟩

/-- On a path-connected, locally path-connected, semilocally simply connected space `X`, the
subgroup quotient cover `SubgroupQuotient x₀ H` is second-countable if and only if `X` is
second-countable. -/
theorem secondCountableTopology_subgroupQuotient_iff [PathConnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    SecondCountableTopology (SubgroupQuotient x₀ H) ↔ SecondCountableTopology X :=
  ⟨fun _ ↦ ((isCoveringMap_subgroupQuotientProj x₀ H).isOpenQuotientMap
      (subgroupQuotientProj_surjective x₀ H)).secondCountableTopology,
    fun _ ↦ inferInstance⟩

/-- Urysohn metrizability of the universal cover: over a second-countable $T_3$ locally
path-connected, semilocally simply connected space `X`, `UniversalCover x₀` is separable and
metrizable. -/
theorem separableSpace_and_metrizableSpace_of_t3Space [SecondCountableTopology X] [T3Space X]
    (x₀ : X) : SeparableSpace (UniversalCover x₀) ∧ MetrizableSpace (UniversalCover x₀) :=
  have _ := isCoveringMap_t3Space (isCoveringMap x₀)
  ⟨inferInstance, metrizableSpace_of_t3_secondCountable (UniversalCover x₀)⟩

/-- Urysohn metrizability of subgroup quotient covers: over a second-countable $T_3$ locally
path-connected, semilocally simply connected space `X`, `SubgroupQuotient x₀ H` is separable and
metrizable. -/
theorem separableSpace_and_metrizableSpace_subgroupQuotient_of_t3Space [SecondCountableTopology X]
    [T3Space X] (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    SeparableSpace (SubgroupQuotient x₀ H) ∧ MetrizableSpace (SubgroupQuotient x₀ H) :=
  have _ := isCoveringMap_t3Space (isCoveringMap_subgroupQuotientProj x₀ H)
  ⟨inferInstance, metrizableSpace_of_t3_secondCountable (SubgroupQuotient x₀ H)⟩

/-- Over a separable, metrizable, locally path-connected, semilocally simply connected space `X`,
the universal cover `UniversalCover x₀` is separable and metrizable. -/
theorem separableSpace_and_metrizableSpace_of_separableSpace [SeparableSpace X] [MetrizableSpace X]
    (x₀ : X) : SeparableSpace (UniversalCover x₀) ∧ MetrizableSpace (UniversalCover x₀) :=
  have _ := secondCountable_of_separable_metrizable X
  separableSpace_and_metrizableSpace_of_t3Space x₀

/-- Over a separable, metrizable, locally path-connected, semilocally simply connected space `X`,
every subgroup quotient cover `SubgroupQuotient x₀ H` is separable and metrizable. -/
theorem separableSpace_and_metrizableSpace_subgroupQuotient_of_separableSpace [SeparableSpace X]
    [MetrizableSpace X] (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    SeparableSpace (SubgroupQuotient x₀ H) ∧ MetrizableSpace (SubgroupQuotient x₀ H) :=
  have _ := secondCountable_of_separable_metrizable X
  separableSpace_and_metrizableSpace_subgroupQuotient_of_t3Space x₀ H

/-- For a finite-index subgroup `H ≤ FundamentalGroup X x₀`, every fibre of
`subgroupQuotientProj x₀ H` is finite (including empty fibres outside `pathComponent x₀`). -/
theorem finite_fiber_subgroupQuotientProj_of_finiteIndex (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.FiniteIndex] (x : X) :
    Finite (subgroupQuotientProj x₀ H ⁻¹' {x}) := by
  have hbase : Finite (subgroupQuotientProj x₀ H ⁻¹' {x₀}) := by
    have : PathConnectedSpace (SubgroupQuotient x₀ H) :=
      (isQuotientCoveringMap_subgroupQuotientMap x₀ H).surjective.pathConnectedSpace
        (isQuotientCoveringMap_subgroupQuotientMap x₀ H).isCoveringMap.continuous
    let bf : subgroupQuotientProj x₀ H ⁻¹' {x₀} :=
      ⟨SubgroupQuotient.basepoint x₀ H,
        Set.mem_singleton_iff.mpr (subgroupQuotientProj_basepoint x₀ H)⟩
    have hcard : Nat.card (subgroupQuotientProj x₀ H ⁻¹' {x₀}) = H.index :=
      ((isCoveringMap_subgroupQuotientProj x₀ H).card_fiber_eq_index bf).trans
        (congrArg Subgroup.index (range_mapOfEq_subgroupQuotientProj x₀ H))
    exact Nat.finite_of_card_ne_zero (hcard.trans_ne Subgroup.FiniteIndex.index_ne_zero)
  cases isEmpty_or_nonempty (subgroupQuotientProj x₀ H ⁻¹' {x}) with
  | inl _ => infer_instance
  | inr hne =>
    obtain ⟨e⟩ := hne
    have hj : Joined x₀ x := by
      change x ∈ pathComponent x₀; rw [← range_subgroupQuotientProj x₀ H]
      exact ⟨e.1, Set.mem_singleton_iff.mp e.2⟩
    exact Finite.of_equiv _
      (coveringFiberEquiv (isCoveringMap_subgroupQuotientProj x₀ H)
        (Path.Homotopic.Quotient.mk hj.somePath))

/-- Over a path-connected, locally path-connected, semilocally simply connected space `X`, for any
finite-index subgroup `H ≤ FundamentalGroup X x₀`, `SubgroupQuotient x₀ H` is separable and
metrizable if and only if `X` is separable and metrizable. -/
theorem separableSpace_and_metrizableSpace_subgroupQuotient_iff [PathConnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.FiniteIndex] :
    SeparableSpace (SubgroupQuotient x₀ H) ∧ MetrizableSpace (SubgroupQuotient x₀ H) ↔
      SeparableSpace X ∧ MetrizableSpace X := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_,
    fun ⟨_, _⟩ ↦ separableSpace_and_metrizableSpace_subgroupQuotient_of_separableSpace x₀ H⟩
  have hcov := isCoveringMap_subgroupQuotientProj x₀ H
  have hsurj := subgroupQuotientProj_surjective x₀ H
  have hprop := hcov.isProperMap (finite_fiber_subgroupQuotientProj_of_finiteIndex x₀ H)
  have _ := secondCountable_of_separable_metrizable (SubgroupQuotient x₀ H)
  have _ := hprop.secondCountableTopology hsurj
  have _ := isProperMap_t3Space hprop hsurj
  exact ⟨(hcov.isQuotientMap hsurj).separableSpace, metrizableSpace_of_t3_secondCountable X⟩

end TauCeti.UniversalCover
end UniversalAndSubgroupCoverMetrizability

/-! ### Finite-Index Subgroups of Finitely Generated Groups and Degree-`n` Coverings -/

section FiniteIndexSubgroupsAndCoverClassification

private noncomputable def pointedCosetEquivFin {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (H : {H : Subgroup G // H.index = n}) : G ⧸ H.1 ≃ Fin n :=
  have : H.1.FiniteIndex := ⟨H.2.symm ▸ hn⟩
  let e₀ : G ⧸ H.1 ≃ Fin n := Finite.equivFinOfCardEq H.2
  e₀.trans (Equiv.swap (e₀ ((1 : G) : G ⧸ H.1)) ⟨0, Nat.pos_of_ne_zero hn⟩)

private lemma pointedCosetEquivFin_one {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (H : {H : Subgroup G // H.index = n}) :
    pointedCosetEquivFin hn H ((1 : G) : G ⧸ H.1) = ⟨0, Nat.pos_of_ne_zero hn⟩ := by
  simp [pointedCosetEquivFin]

private noncomputable def pointedCosetPermHom {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (H : {H : Subgroup G // H.index = n}) : G →* Equiv.Perm (Fin n) where
  toFun g := (pointedCosetEquivFin hn H).symm.trans
    ((MulAction.toPerm g).trans (pointedCosetEquivFin hn H))
  map_one' := by ext y; simp [MulAction.toPerm_apply]
  map_mul' _ _ := by ext y; simp [MulAction.toPerm_apply, mul_smul]

private lemma mem_iff_pointedCosetPermHom_apply_zero {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (H : {H : Subgroup G // H.index = n}) (g : G) :
    g ∈ H.1 ↔
      pointedCosetPermHom hn H g ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩ := by
  have hsymm :
      (pointedCosetEquivFin hn H).symm ⟨0, Nat.pos_of_ne_zero hn⟩ = ((1 : G) : G ⧸ H.1) := by
    rw [← pointedCosetEquivFin_one hn H, Equiv.symm_apply_apply]
  have hsmul : g • ((1 : G) : G ⧸ H.1) = (g : G ⧸ H.1) := by
    change ((g * 1 : G) : G ⧸ H.1) = (g : G ⧸ H.1); rw [mul_one]
  change g ∈ H.1 ↔
    pointedCosetEquivFin hn H (g • (pointedCosetEquivFin hn H).symm ⟨0, Nat.pos_of_ne_zero hn⟩) =
      ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [hsymm, hsmul, ← pointedCosetEquivFin_one hn H,
    (pointedCosetEquivFin hn H).injective.eq_iff, QuotientGroup.eq]; simp

/-- Marshall Hall's finiteness theorem: for every finitely generated group `G` and `n ≠ 0`,
`{H : Subgroup G | H.index = n}` is finite (`n ≠ 0` guards `Subgroup.index = 0` on infinite
indices). -/
theorem Subgroup.finite_setOf_index_eq {G : Type*} [Group G] [Group.FG G] {n : ℕ} (hn : n ≠ 0) :
    {H : Subgroup G | H.index = n}.Finite := by
  have : Monoid.FG G := Group.fg_iff_monoid_fg.mp inferInstance
  refine Set.finite_coe_iff.mp (Finite.of_injective (pointedCosetPermHom hn) fun H₁ H₂ h ↦ ?_)
  ext g
  rw [mem_iff_pointedCosetPermHom_apply_zero hn H₁ g,
    mem_iff_pointedCosetPermHom_apply_zero hn H₂ g, h]

/-- For every finitely generated group `G` and `n ≠ 0`, `{H : Subgroup G // H.index = n}` is
finite. -/
theorem Subgroup.finite_subtype_index_eq {G : Type*} [Group G] [Group.FG G] {n : ℕ} (hn : n ≠ 0) :
    Finite {H : Subgroup G // H.index = n} :=
  (Subgroup.finite_setOf_index_eq hn).to_subtype

/-- For every finitely generated group `G`, `{H : Subgroup G | H.index ≠ 0}` is countable. -/
theorem Subgroup.countable_setOf_index_ne_zero {G : Type*} [Group G] [Group.FG G] :
    {H : Subgroup G | H.index ≠ 0}.Countable := by
  have heq : {H : Subgroup G | H.index ≠ 0} = ⋃ n : {n : ℕ // n ≠ 0}, {H | H.index = n.1} := by
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun h ↦ ⟨H.index, h, rfl⟩, fun ⟨_, hn, hH⟩ ↦ hH ▸ hn⟩
  rw [heq]; exact Set.countable_iUnion fun n ↦ (Subgroup.finite_setOf_index_eq n.2).countable

namespace Subgroup

/-- For every finitely generated group `G`, `{H : Subgroup G // H.FiniteIndex}` is countable. -/
instance instCountableSubtypeFiniteIndex {G : Type*} [Group G] [Group.FG G] :
    Countable {H : Subgroup G // H.FiniteIndex} := by
  have := (Subgroup.countable_setOf_index_ne_zero (G := G)).to_subtype
  refine Function.Injective.countable
    (f := fun H : {H : Subgroup G // H.FiniteIndex} ↦
      (⟨H.1, H.2.index_ne_zero⟩ : {H : Subgroup G | H.index ≠ 0})) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ h; exact Subtype.ext (Subtype.mk.inj h)

end Subgroup

/-- Domain-authentic `[Nontrivial]` non-vacuity witness on `Multiplicative ℤ`: its index-`2`
subgroup slice is nonempty and finite. -/
theorem Subgroup.nonempty_and_finite_setOf_index_eq_two_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ Group.FG (Multiplicative ℤ) ∧
      {H : Subgroup (Multiplicative ℤ) | H.index = 2}.Nonempty ∧
      {H : Subgroup (Multiplicative ℤ) | H.index = 2}.Finite := by
  have hfg : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  refine ⟨inferInstance, hfg,
    ⟨Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (2 : ℤ)), ?_⟩,
    Subgroup.finite_setOf_index_eq two_ne_zero⟩
  change (Subgroup.toAddSubgroup'
    (Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (2 : ℤ)))).index = 2
  rw [Subgroup.toAddSubgroup'.apply_symm_apply, Int.index_zmultiples]; rfl

/-- Sharpness witness for the totalized-value guard `hn : n ≠ 0` in
`Subgroup.finite_setOf_index_eq`: `Multiplicative (ℤ × ℤ)` is nontrivial and finitely generated,
yet `{H | H.index = 0}` is infinite because infinitely many cyclic subgroups `ℤ · (1, k)` have
infinite index (`Subgroup.index = 0`). -/
theorem Subgroup.fg_and_infinite_setOf_index_eq_zero_multiplicative_int_prod :
    Nontrivial (Multiplicative (ℤ × ℤ)) ∧ Group.FG (Multiplicative (ℤ × ℤ)) ∧
      {H : Subgroup (Multiplicative (ℤ × ℤ)) | H.index = 0}.Infinite := by
  refine ⟨inferInstance, AddGroup.fg_iff_mul_fg.mp inferInstance, ?_⟩
  let A : ℕ → AddSubgroup (ℤ × ℤ) := fun k ↦ AddSubgroup.zmultiples ((1 : ℤ), (k : ℤ))
  have hinf_idx : ∀ k : ℕ, (Subgroup.toAddSubgroup'.symm (A k)).index = 0 := fun k ↦ by
    change (Subgroup.toAddSubgroup' (Subgroup.toAddSubgroup'.symm (A k))).index = 0
    rw [Subgroup.toAddSubgroup'.apply_symm_apply, AddSubgroup.index_eq_zero_iff_infinite]
    refine Infinite.of_injective (fun m : ℤ ↦ (((0 : ℤ), m) : (ℤ × ℤ) ⧸ A k)) fun m₁ m₂ hm ↦ ?_
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hm)
    have hc1 : c = 0 := by simpa using congrArg Prod.fst hc
    have hc2 := congrArg Prod.snd hc; rw [hc1, zero_zsmul] at hc2
    change (0 : ℤ) = -m₁ + m₂ at hc2; omega
  refine Set.infinite_coe_iff.mp <| Infinite.of_injective
    (fun k : ℕ ↦ (⟨Subgroup.toAddSubgroup'.symm (A k), hinf_idx k⟩ :
      {H : Subgroup (Multiplicative (ℤ × ℤ)) | H.index = 0})) fun i j hij ↦ ?_
  have hA : A i = A j := Subgroup.toAddSubgroup'.symm.injective (congrArg Subtype.val hij)
  have hmem : ((1 : ℤ), (i : ℤ)) ∈ A j := hA ▸ AddSubgroup.mem_zmultiples _
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hc1 : c = 1 := by simpa using congrArg Prod.fst hc
  have hc2 := congrArg Prod.snd hc; rw [hc1, one_smul] at hc2
  exact Nat.cast_injective hc2.symm

namespace TauCeti
section CoverFiniteness
variable {X : Type u} [TopologicalSpace X]

/-- The index-`n` subgroup of `FundamentalGroup X x₀` recovered by a pointed connected degree-`n`
cover `c : ConnectedPointedCover (X := TopCat.of X) x₀ n`. -/
@[expose] noncomputable def ConnectedPointedCover.recoveredSubgroup [LocallyPathConnectedSpace X]
    {x₀ : X} {n : ℕ} (c : ConnectedPointedCover (X := TopCat.of X) x₀ n) :
    {H : Subgroup (FundamentalGroup X x₀) // H.index = n} :=
  ⟨(FundamentalGroup.mapOfEq ⟨c.cover.proj, c.cover.isCoveringMap_proj.continuous⟩
      (Set.mem_singleton_iff.mp c.e.2)).range,
    let ⟨ν⟩ := c.nonempty_equiv_fin
    by rw [← c.cover.isCoveringMap_proj.card_fiber_eq_index c.e, Nat.card_congr ν, Nat.card_fin]⟩

/-- Defining formula for `ConnectedPointedCover.recoveredSubgroup`. -/
theorem ConnectedPointedCover.recoveredSubgroup_def [LocallyPathConnectedSpace X] {x₀ : X} {n : ℕ}
    (c : ConnectedPointedCover (X := TopCat.of X) x₀ n) :
    c.recoveredSubgroup =
      ⟨(FundamentalGroup.mapOfEq ⟨c.cover.proj, c.cover.isCoveringMap_proj.continuous⟩
          (Set.mem_singleton_iff.mp c.e.2)).range,
        let ⟨ν⟩ := c.nonempty_equiv_fin
        by rw [← c.cover.isCoveringMap_proj.card_fiber_eq_index c.e, Nat.card_congr ν,
          Nat.card_fin]⟩ := rfl

/-- Underlying subgroup of `ConnectedPointedCover.recoveredSubgroup` as the range of the induced
map on `FundamentalGroup`. -/
@[simp, grind =]
theorem ConnectedPointedCover.coe_recoveredSubgroup [LocallyPathConnectedSpace X] {x₀ : X} {n : ℕ}
    (c : ConnectedPointedCover (X := TopCat.of X) x₀ n) :
    (c.recoveredSubgroup : Subgroup (FundamentalGroup X x₀)) =
      (FundamentalGroup.mapOfEq ⟨c.cover.proj, c.cover.isCoveringMap_proj.continuous⟩
        (Set.mem_singleton_iff.mp c.e.2)).range := rfl

private theorem recoveredSubgroup_eq_of_iso [LocallyPathConnectedSpace X]
    {x₀ : X} {n : ℕ} {c c' : ConnectedPointedCover (X := TopCat.of X) x₀ n}
    (h : ConnectedPointedCoverIso c c') : c.recoveredSubgroup = c'.recoveredSubgroup := by
  obtain ⟨f, hf⟩ := connectedPointedCoverIso_def.mp h
  let e : (c.cover : TopCat) ≃ₜ (c'.cover : TopCat) :=
    TopCat.homeoOfIso ((CoveringSpace.FullSubcategory.totalSpace (TopCat.of X) _).mapIso f)
  have hcomp : ⇑c'.cover.proj ∘ e = ⇑c.cover.proj :=
    funext fun z ↦ ConcreteCategory.congr_hom (CoveringSpace.FullSubcategory.w f.hom) z
  exact Subtype.ext ((IsCoveringMap.exists_homeomorph_comp_eq_iff_range_eq
    c.cover.isCoveringMap_proj c'.cover.isCoveringMap_proj
    (Set.mem_singleton_iff.mp c.e.2) (Set.mem_singleton_iff.mp c'.e.2)).mp ⟨e, hf, hcomp⟩)

/-- The index-`n` subgroup of `FundamentalGroup X x₀` recovered by a pointed connected degree-`n`
covering isomorphism class in `ConnectedPointedCoverClass (X := TopCat.of X) x₀ n`. -/
@[expose] noncomputable def ConnectedPointedCoverClass.recoveredSubgroup
    [LocallyPathConnectedSpace X] {x₀ : X} {n : ℕ}
    (C : ConnectedPointedCoverClass (X := TopCat.of X) x₀ n) :
    {H : Subgroup (FundamentalGroup X x₀) // H.index = n} :=
  ((ConnectedPointedCoverClass.mk_surjective C).choose).recoveredSubgroup

/-- Defining formula for `ConnectedPointedCoverClass.recoveredSubgroup`. -/
theorem ConnectedPointedCoverClass.recoveredSubgroup_def [LocallyPathConnectedSpace X] {x₀ : X}
    {n : ℕ} (C : ConnectedPointedCoverClass (X := TopCat.of X) x₀ n) :
    C.recoveredSubgroup = ((ConnectedPointedCoverClass.mk_surjective C).choose).recoveredSubgroup :=
  rfl

/-- Evaluation of `ConnectedPointedCoverClass.recoveredSubgroup` on a quotient representative
`ConnectedPointedCoverClass.mk c`. -/
@[simp, grind =]
theorem ConnectedPointedCoverClass.recoveredSubgroup_mk [LocallyPathConnectedSpace X] {x₀ : X}
    {n : ℕ} (c : ConnectedPointedCover (X := TopCat.of X) x₀ n) :
    (ConnectedPointedCoverClass.mk c).recoveredSubgroup = c.recoveredSubgroup :=
  recoveredSubgroup_eq_of_iso (ConnectedPointedCoverClass.mk_eq_mk_iff.mp
    (ConnectedPointedCoverClass.mk_surjective (ConnectedPointedCoverClass.mk c)).choose_spec)

/-- Over any locally path-connected base `X` (without needing path-connectedness or semilocal
simple connectivity), `ConnectedPointedCoverClass.recoveredSubgroup` is injective. -/
theorem ConnectedPointedCoverClass.recoveredSubgroup_injective [LocallyPathConnectedSpace X]
    (x₀ : X) (n : ℕ) :
    Function.Injective
      (ConnectedPointedCoverClass.recoveredSubgroup (X := X) (x₀ := x₀) (n := n)) := by
  intro C C' h
  obtain ⟨c, rfl⟩ := ConnectedPointedCoverClass.mk_surjective C
  obtain ⟨c', rfl⟩ := ConnectedPointedCoverClass.mk_surjective C'
  rw [recoveredSubgroup_mk, recoveredSubgroup_mk] at h
  exact ConnectedPointedCoverClass.mk_eq_mk_of_range_eq c c' (congrArg Subtype.val h)

/-- Over a locally path-connected, semilocally simply connected space `X`, for any `n ≠ 0`,
`ConnectedPointedCoverClass.recoveredSubgroup` is a bijection onto `{H // H.index = n}`. -/
theorem ConnectedPointedCoverClass.recoveredSubgroup_bijective [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {n : ℕ} (hn : n ≠ 0) :
    Function.Bijective
      (ConnectedPointedCoverClass.recoveredSubgroup (X := X) (x₀ := x₀) (n := n)) := by
  refine ⟨ConnectedPointedCoverClass.recoveredSubgroup_injective x₀ n, ?_⟩
  rintro ⟨H, hH⟩
  let p := UniversalCover.subgroupCover x₀ H
  let e := UniversalCover.subgroupCoverBasepointFiber x₀ H
  have : PathConnectedSpace (UniversalCover.SubgroupQuotient x₀ H) :=
    (UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ H).surjective.pathConnectedSpace
      (UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ H).isCoveringMap.continuous
  let bf : UniversalCover.subgroupQuotientProj x₀ H ⁻¹' {x₀} :=
    ⟨UniversalCover.SubgroupQuotient.basepoint x₀ H,
      Set.mem_singleton_iff.mpr (UniversalCover.subgroupQuotientProj_basepoint x₀ H)⟩
  have hquot : Nat.card (UniversalCover.subgroupQuotientProj x₀ H ⁻¹' {x₀}) = n :=
    (((UniversalCover.isCoveringMap_subgroupQuotientProj x₀ H).card_fiber_eq_index bf).trans
      (congrArg Subgroup.index (UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ H))).trans hH
  have hcard : Nat.card (⇑p.proj ⁻¹' {x₀}) = n :=
    (Nat.card_congr (UniversalCover.subgroupCoverFiberEquivSubgroupQuotient x₀ H)).trans hquot
  have : Finite (⇑p.proj ⁻¹' {x₀}) := Nat.finite_of_card_ne_zero (hcard.trans_ne hn)
  let ν : ⇑p.proj ⁻¹' {x₀} ≃ Fin n := Finite.equivFinOfCardEq hcard
  refine ⟨ConnectedPointedCoverClass.mk ⟨p, e, ⟨ν⟩⟩, ?_⟩
  rw [ConnectedPointedCoverClass.recoveredSubgroup_mk]
  refine Subtype.ext (Eq.trans ?_ (UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ H))
  refine (IsCoveringMap.exists_homeomorph_comp_eq_iff_range_eq p.isCoveringMap_proj
    (UniversalCover.isCoveringMap_subgroupQuotientProj x₀ H)
    (Set.mem_singleton_iff.mp e.2) (UniversalCover.subgroupQuotientProj_basepoint x₀ H)).mp
    ⟨UniversalCover.subgroupCoverTotalSpaceHomeomorph x₀ H, ?_,
      funext (UniversalCover.subgroupQuotientProj_subgroupCoverTotalSpaceHomeomorph x₀ H)⟩
  have he := congrArg Subtype.val
    (UniversalCover.subgroupCoverFiberEquivSubgroupQuotient_apply_basepoint x₀ H)
  rwa [UniversalCover.subgroupCoverFiberEquivSubgroupQuotient_apply_coe,
    UniversalCover.SubgroupQuotient.basepointFiber_coe] at he

/-- Canonical equivalence between pointed connected `n`-sheeted covering isomorphism classes of
`(X, x₀)` and subgroups of `FundamentalGroup X x₀` of index `n` (`n ≠ 0`). -/
@[expose] noncomputable def ConnectedPointedCoverClass.recoveredSubgroupEquiv
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) {n : ℕ} (hn : n ≠ 0) :
    ConnectedPointedCoverClass (X := TopCat.of X) x₀ n ≃
      {H : Subgroup (FundamentalGroup X x₀) // H.index = n} :=
  Equiv.ofBijective ConnectedPointedCoverClass.recoveredSubgroup
    (ConnectedPointedCoverClass.recoveredSubgroup_bijective x₀ hn)

/-- Defining formula for `ConnectedPointedCoverClass.recoveredSubgroupEquiv`. -/
theorem ConnectedPointedCoverClass.recoveredSubgroupEquiv_def [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {n : ℕ} (hn : n ≠ 0) :
    ConnectedPointedCoverClass.recoveredSubgroupEquiv x₀ hn =
      Equiv.ofBijective ConnectedPointedCoverClass.recoveredSubgroup
        (ConnectedPointedCoverClass.recoveredSubgroup_bijective x₀ hn) := rfl

/-- Applying `ConnectedPointedCoverClass.recoveredSubgroupEquiv` returns
`ConnectedPointedCoverClass.recoveredSubgroup`. -/
@[simp, grind =]
theorem ConnectedPointedCoverClass.recoveredSubgroupEquiv_apply [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {n : ℕ} (hn : n ≠ 0)
    (C : ConnectedPointedCoverClass (X := TopCat.of X) x₀ n) :
    ConnectedPointedCoverClass.recoveredSubgroupEquiv x₀ hn C = C.recoveredSubgroup := rfl

/-- Recovering the subgroup from `(recoveredSubgroupEquiv x₀ hn).symm H` returns `H`. -/
@[simp, grind =]
theorem ConnectedPointedCoverClass.recoveredSubgroup_recoveredSubgroupEquiv_symm
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) {n : ℕ} (hn : n ≠ 0)
    (H : {H : Subgroup (FundamentalGroup X x₀) // H.index = n}) :
    ((ConnectedPointedCoverClass.recoveredSubgroupEquiv x₀ hn).symm H).recoveredSubgroup = H :=
  (ConnectedPointedCoverClass.recoveredSubgroupEquiv x₀ hn).apply_symm_apply H

/-- Over any locally path-connected space `X` whose fundamental group `FundamentalGroup X x₀` is
finitely generated, `(X, x₀)` admits only finitely many pointed `n`-sheeted connected covering
spaces up to pointed isomorphism over `X` for each `n ≠ 0` (holding in particular when `X` is
path-connected, locally path-connected, and semilocally simply connected). -/
theorem ConnectedPointedCoverClass.finite [LocallyPathConnectedSpace X] {x₀ : X}
    [Group.FG (FundamentalGroup X x₀)] {n : ℕ} (hn : n ≠ 0) :
    Finite (ConnectedPointedCoverClass (X := TopCat.of X) x₀ n) :=
  have := Subgroup.finite_subtype_index_eq (G := FundamentalGroup X x₀) hn
  Finite.of_injective _ (ConnectedPointedCoverClass.recoveredSubgroup_injective x₀ n)

/-- Over any locally path-connected space `X` whose fundamental group `FundamentalGroup X x₀` is
finitely generated, `(X, x₀)` admits only finitely many unpointed `n`-sheeted connected covering
spaces up to isomorphism over `X` for each `n ≠ 0`. -/
theorem ConnectedCoverClass.finite [LocallyPathConnectedSpace X] {x₀ : X}
    [Group.FG (FundamentalGroup X x₀)] {n : ℕ} (hn : n ≠ 0) :
    Finite (ConnectedCoverClass (X := TopCat.of X) x₀ n) :=
  have := ConnectedPointedCoverClass.finite (X := X) (x₀ := x₀) hn
  Finite.of_surjective _ (ConnectedPointedCoverClass.forgetPoint_surjective hn)

end CoverFiniteness
end TauCeti
end FiniteIndexSubgroupsAndCoverClassification

/-! ### Seifert--van Kampen Triviality Criterion from Ambient-Null-Homotopic Covers -/

namespace TauCeti
section VanKampenTriviality
variable {X : Type*} [TopologicalSpace X] {ι : Type*} {U : ι → Set X} {x : X}

/-- **Seifert--van Kampen triviality criterion (part 1, loop form)**: if `(U i)` covers `X` by
neighbourhoods containing `x` with path-connected pairwise intersections `U i ∩ U j`, and every
loop based at `x` inside any `U i` is null-homotopic in `X`, then `FundamentalGroup X x` is a
subsingleton and every loop in `X` based at `x` is null-homotopic in `X`. -/
theorem FundamentalGroup.subsingleton_and_homotopic_refl_of_cover
    (hCover : ∀ y : X, ∃ i, U i ∈ 𝓝 y) (hx : ∀ i, x ∈ U i)
    (hpc : ∀ i j, IsPathConnected (U i ∩ U j))
    (hnull : ∀ (i : ι) (γ : Path x x), Set.range γ ⊆ U i → γ.Homotopic (Path.refl x)) :
    Subsingleton (_root_.FundamentalGroup X x) ∧
      ∀ γ : Path x x, γ.Homotopic (Path.refl x) := by
  have hrange : ∀ i,
      (_root_.FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) ⟨x, hx i⟩).range = ⊥ :=
    fun i ↦ (FundamentalGroup.map_range_eq_bot_iff _ _).mpr fun γ ↦
      hnull i _ (by rintro _ ⟨t, rfl⟩; exact (γ t).2)
  have htop : (⊤ : Subgroup (_root_.FundamentalGroup X x)) = ⊥ := by
    rw [← FundamentalGroup.iSup_range_map_subtypeVal_eq_top hCover hx hpc]
    exact iSup_eq_bot.mpr hrange
  have hsub : Subsingleton (_root_.FundamentalGroup X x) :=
    ⟨fun g₁ g₂ ↦ (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top g₁)).trans
      (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top g₂)).symm⟩
  exact ⟨hsub, subsingleton_fundamentalGroup_iff.mp hsub⟩

/-- **Seifert--van Kampen triviality criterion (part 1, homomorphism-range form)**: if `(U i)`
covers `X` by neighbourhoods containing `x` with path-connected pairwise intersections and each
inclusion `U i ↪ X` induces the trivial homomorphism `π₁(U i, x) → π₁(X, x)`, then
`FundamentalGroup X x` is trivial and every loop at `x` in `X` is null-homotopic. -/
theorem FundamentalGroup.subsingleton_and_homotopic_refl_of_cover_range_eq_bot
    (hCover : ∀ y : X, ∃ i, U i ∈ 𝓝 y) (hx : ∀ i, x ∈ U i)
    (hpc : ∀ i j, IsPathConnected (U i ∩ U j))
    (htriv : ∀ i,
      (_root_.FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) ⟨x, hx i⟩).range = ⊥) :
    Subsingleton (_root_.FundamentalGroup X x) ∧
      ∀ γ : Path x x, γ.Homotopic (Path.refl x) := by
  refine FundamentalGroup.subsingleton_and_homotopic_refl_of_cover hCover hx hpc fun i γ hγ ↦ ?_
  have h := (FundamentalGroup.map_range_eq_bot_iff
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U i, X)) ⟨x, hx i⟩).mp
    (htriv i) (γ.codRestrict fun t ↦ hγ (Set.mem_range_self t))
  rwa [Path.map_codRestrict] at h

/-- **Seifert--van Kampen triviality criterion (part 1, `IsPathHomotopyTrivial` form)**: if `(U i)`
covers `X` by path-homotopy-trivial neighbourhoods containing `x` with path-connected pairwise
intersections, then `FundamentalGroup X x` is trivial and every loop at `x` is null-homotopic. -/
theorem FundamentalGroup.subsingleton_and_homotopic_refl_of_cover_isPathHomotopyTrivial
    (hCover : ∀ y : X, ∃ i, U i ∈ 𝓝 y) (hx : ∀ i, x ∈ U i)
    (hpc : ∀ i j, IsPathConnected (U i ∩ U j))
    (htriv : ∀ i, IsPathHomotopyTrivial (U i)) :
    Subsingleton (_root_.FundamentalGroup X x) ∧
      ∀ γ : Path x x, γ.Homotopic (Path.refl x) :=
  FundamentalGroup.subsingleton_and_homotopic_refl_of_cover hCover hx hpc fun i γ hγ ↦
    isPathHomotopyTrivial_def.mp (htriv i) γ (Path.refl x) hγ (by simpa using hx i)

/-- **Seifert--van Kampen triviality criterion (part 2)**: if `(U i)` covers `X` by neighbourhoods
containing `x` with path-connected pairwise intersections `U i ∩ U j`, and every loop at `x` in
each `U i` is null-homotopic in `X`, then `X` is path-connected and globally simply connected. -/
theorem pathConnectedSpace_and_simplyConnectedSpace_of_cover
    (hCover : ∀ y : X, ∃ i, U i ∈ 𝓝 y) (hx : ∀ i, x ∈ U i)
    (hpc : ∀ i j, IsPathConnected (U i ∩ U j))
    (hnull : ∀ (i : ι) (γ : Path x x), Set.range γ ⊆ U i → γ.Homotopic (Path.refl x)) :
    PathConnectedSpace X ∧ SimplyConnectedSpace X := by
  obtain ⟨hsub, _⟩ :=
    FundamentalGroup.subsingleton_and_homotopic_refl_of_cover hCover hx hpc hnull
  have hpath : PathConnectedSpace X := ⟨⟨x⟩, fun y₁ y₂ ↦ by
    have hj : ∀ y : X, Joined x y := fun y ↦
      let ⟨i, hi⟩ := hCover y
      ((hpc i i).joinedIn x ⟨hx i, hx i⟩ y ⟨mem_of_mem_nhds hi, mem_of_mem_nhds hi⟩).joined
    exact (hj y₁).symm.trans (hj y₂)⟩
  exact ⟨hpath, @simplyConnectedSpace_of_subsingleton_fundamentalGroup X _ hpath x hsub⟩

/-- Homomorphism-range variant of `pathConnectedSpace_and_simplyConnectedSpace_of_cover`: if each
inclusion `U i ↪ X` has trivial induced range on `π₁`, then `X` is globally simply connected. -/
theorem simplyConnectedSpace_of_cover_range_eq_bot
    (hCover : ∀ y : X, ∃ i, U i ∈ 𝓝 y) (hx : ∀ i, x ∈ U i)
    (hpc : ∀ i j, IsPathConnected (U i ∩ U j))
    (htriv : ∀ i,
      (_root_.FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) ⟨x, hx i⟩).range = ⊥) :
    SimplyConnectedSpace X :=
  (pathConnectedSpace_and_simplyConnectedSpace_of_cover hCover hx hpc
    (fun _ γ _ ↦ (FundamentalGroup.subsingleton_and_homotopic_refl_of_cover_range_eq_bot
      hCover hx hpc htriv).2 γ)).2

/-- `IsPathHomotopyTrivial` variant of `pathConnectedSpace_and_simplyConnectedSpace_of_cover`: if
each `U i` is path-homotopy-trivial in `X`, then `X` is globally simply connected. -/
theorem simplyConnectedSpace_of_cover_isPathHomotopyTrivial
    (hCover : ∀ y : X, ∃ i, U i ∈ 𝓝 y) (hx : ∀ i, x ∈ U i)
    (hpc : ∀ i j, IsPathConnected (U i ∩ U j))
    (htriv : ∀ i, IsPathHomotopyTrivial (U i)) :
    SimplyConnectedSpace X :=
  (pathConnectedSpace_and_simplyConnectedSpace_of_cover hCover hx hpc fun i γ hγ ↦
    isPathHomotopyTrivial_def.mp (htriv i) γ (Path.refl x) hγ (by simpa using hx i)).2

/-- **Binary Seifert--van Kampen triviality criterion**: if `X` is covered by the interiors of two
path-connected subsets `A, B ⊆ X` with `x ∈ A`, `x ∈ B`, and `A ∩ B` path-connected, and every loop
based at `x` in `A` or in `B` is null-homotopic in `X`, then `X` is globally simply connected. -/
theorem simplyConnectedSpace_of_binary_cover {A B : Set X}
    (hAB : interior A ∪ interior B = Set.univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB' : IsPathConnected (A ∩ B))
    (hxA : x ∈ A) (hxB : x ∈ B)
    (hnullA : ∀ γ : Path x x, Set.range γ ⊆ A → γ.Homotopic (Path.refl x))
    (hnullB : ∀ γ : Path x x, Set.range γ ⊆ B → γ.Homotopic (Path.refl x)) :
    SimplyConnectedSpace X :=
  (pathConnectedSpace_and_simplyConnectedSpace_of_cover
    (U := fun b : Bool ↦ bif b then A else B) (x := x)
    (fun y ↦ by
      rcases (hAB ▸ Set.mem_univ y : y ∈ interior A ∪ interior B) with hy | hy
      exacts [⟨true, mem_interior_iff_mem_nhds.mp hy⟩, ⟨false, mem_interior_iff_mem_nhds.mp hy⟩])
    (fun b ↦ by cases b <;> assumption)
    (fun b b' ↦ by
      cases b <;> cases b' <;>
        simp only [Bool.cond_true, Bool.cond_false, Set.inter_self, Set.inter_comm B A] <;>
        assumption)
    (fun b γ hγ ↦ by cases b; exacts [hnullB γ hγ, hnullA γ hγ])).2

/-- Domain-authentic `[Nontrivial]` positive witness for `simplyConnectedSpace_of_binary_cover`:
the closed unit interval `Set.Icc (0 : ℝ) 1` covered by `[0, 3/4)` and `(1/4, 1]` around `1/2`
satisfies all hypotheses of the binary cover criterion and is simply connected. -/
theorem exists_nontrivial_simplyConnected_binary_cover_icc :
    let X := Set.Icc (0 : ℝ) 1
    let A : Set X := {t : X | (t : ℝ) < 3 / 4}
    let B : Set X := {t : X | 1 / 4 < (t : ℝ)}
    let x₀ : X := ⟨1 / 2, by norm_num, by norm_num⟩
    Nontrivial X ∧ interior A ∪ interior B = Set.univ ∧
      IsPathConnected A ∧ IsPathConnected B ∧ IsPathConnected (A ∩ B) ∧
      x₀ ∈ A ∧ x₀ ∈ B ∧
      (∀ γ : Path x₀ x₀, Set.range γ ⊆ A → γ.Homotopic (Path.refl x₀)) ∧
      (∀ γ : Path x₀ x₀, Set.range γ ⊆ B → γ.Homotopic (Path.refl x₀)) ∧
      SimplyConnectedSpace X := by
  intro X A B x₀
  have hnt : Nontrivial X :=
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦
      zero_ne_one (congrArg Subtype.val h)⟩
  have hcov : interior A ∪ interior B = Set.univ := by
    rw [(isOpen_lt continuous_subtype_val continuous_const).interior_eq,
      (isOpen_lt continuous_const continuous_subtype_val).interior_eq]
    ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_contra! h; linarith [h.1, h.2]
  have hxA : x₀ ∈ A := by change (1 / 2 : ℝ) < 3 / 4; norm_num
  have hxB : x₀ ∈ B := by change (1 / 4 : ℝ) < 1 / 2; norm_num
  have hconvA : IsSimplyConnected (Subtype.val '' A : Set ℝ) := by
    have heq : (Subtype.val '' A : Set ℝ) = Set.Ico 0 (3 / 4) := Set.ext fun r ↦ ⟨fun ⟨s, hs, hr⟩ ↦
      ⟨hr ▸ s.2.1, hr ▸ hs⟩, fun ⟨h0, h3⟩ ↦ ⟨⟨r, h0, by linarith⟩, h3, rfl⟩⟩
    exact heq ▸ (convex_Ico (0 : ℝ) (3 / 4)).isSimplyConnected ⟨1 / 2, by norm_num, by norm_num⟩
  have hconvB : IsSimplyConnected (Subtype.val '' B : Set ℝ) := by
    have heq : (Subtype.val '' B : Set ℝ) = Set.Ioc (1 / 4) 1 := Set.ext fun r ↦ ⟨fun ⟨s, hs, hr⟩ ↦
      ⟨hr ▸ hs, hr ▸ s.2.2⟩, fun ⟨h4, h1⟩ ↦ ⟨⟨r, by linarith, h1⟩, h4, rfl⟩⟩
    exact heq ▸ (convex_Ioc (1 / 4 : ℝ) 1).isSimplyConnected ⟨1 / 2, by norm_num, by norm_num⟩
  have hconvAB : IsPathConnected (A ∩ B) := by
    have heq : (Subtype.val '' (A ∩ B) : Set ℝ) = Set.Ioo (1 / 4) (3 / 4) := Set.ext fun r ↦
      ⟨fun ⟨_, ⟨h3, h4⟩, hr⟩ ↦ ⟨hr ▸ h4, hr ▸ h3⟩,
        fun ⟨h4, h3⟩ ↦ ⟨⟨r, by linarith, by linarith⟩, ⟨h3, h4⟩, rfl⟩⟩
    exact IsEmbedding.subtypeVal.isPathConnected_iff.mpr
      (heq ▸ (convex_Ioo (1 / 4 : ℝ) (3 / 4)).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩)
  have hscA : IsSimplyConnected A :=
    have _ : SimplyConnectedSpace ↥(Subtype.val '' A : Set ℝ) := hconvA
    (IsEmbedding.subtypeVal.homeomorphImage A).toHomotopyEquiv.simplyConnectedSpace
  have hscB : IsSimplyConnected B :=
    have _ : SimplyConnectedSpace ↥(Subtype.val '' B : Set ℝ) := hconvB
    (IsEmbedding.subtypeVal.homeomorphImage B).toHomotopyEquiv.simplyConnectedSpace
  have hnullA : ∀ γ : Path x₀ x₀, Set.range γ ⊆ A → γ.Homotopic (Path.refl x₀) := fun γ hγ ↦
    ⟨((isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hscA).2 x₀ γ
      (Set.range_subset_iff.mp hγ)).choose⟩
  have hnullB : ∀ γ : Path x₀ x₀, Set.range γ ⊆ B → γ.Homotopic (Path.refl x₀) := fun γ hγ ↦
    ⟨((isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hscB).2 x₀ γ
      (Set.range_subset_iff.mp hγ)).choose⟩
  exact ⟨hnt, hcov, hscA.isPathConnected, hscB.isPathConnected, hconvAB, hxA, hxB, hnullA, hnullB,
    simplyConnectedSpace_of_binary_cover hcov hscA.isPathConnected hscB.isPathConnected hconvAB
      hxA hxB hnullA hnullB⟩

/-- Sharpness witness for path-connectedness of pairwise intersections in
`simplyConnectedSpace_of_binary_cover`: `Circle` is covered by the two simply connected punctured
open arcs `{i}ᶜ` and `{-i}ᶜ` containing `1`, yet their intersection `{i}ᶜ ∩ {-i}ᶜ` is not
path-connected and `SimplyConnectedSpace Circle` fails. -/
theorem circle_punctured_arcs_not_simplyConnected :
    let pI : Circle := Circle.exp (Real.pi / 2)
    let A : Set Circle := {pI}ᶜ
    let B : Set Circle := {-pI}ᶜ
    Nontrivial Circle ∧ interior A ∪ interior B = Set.univ ∧
      IsSimplyConnected A ∧ IsSimplyConnected B ∧
      (1 : Circle) ∈ A ∧ (1 : Circle) ∈ B ∧
      (∀ γ : Path (1 : Circle) 1, Set.range γ ⊆ A → γ.Homotopic (Path.refl 1)) ∧
      (∀ γ : Path (1 : Circle) 1, Set.range γ ⊆ B → γ.Homotopic (Path.refl 1)) ∧
      ¬ IsPathConnected (A ∩ B) ∧ ¬ SimplyConnectedSpace Circle := by
  intro pI A B
  have hpI_coe : (pI : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    have hmul : ↑(Real.pi / 2) * Complex.I = Real.pi / 2 * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_pi_div_two_mul_I]
  have hpI_ne_neg : pI ≠ -pI := fun h ↦ by
    have hc := congrArg (fun z : Circle ↦ (z : ℂ).im) h
    simp only [Circle.coe_neg, Complex.neg_im, hpI_coe, Complex.I_im] at hc; linarith
  have hre_ne : ∀ {w : Circle}, (w : ℂ).re ≠ 0 → w ∈ A ∩ B := fun hw ↦
    ⟨fun h ↦ hw (by simpa [hpI_coe] using congrArg (fun z : Circle ↦ (z : ℂ).re) h),
      fun h ↦ hw (by simpa [hpI_coe] using congrArg (fun z : Circle ↦ (z : ℂ).re) h)⟩
  obtain ⟨h1A, h1B⟩ : (1 : Circle) ∈ A ∩ B := hre_ne (by simp)
  have hnt : Nontrivial Circle := ⟨1, -1, fun h ↦ by
    have hc := congrArg (fun z : Circle ↦ (z : ℂ).re) h; norm_num at hc⟩
  have hcov : interior A ∪ interior B = Set.univ := by
    rw [isClosed_singleton.isOpen_compl.interior_eq, isClosed_singleton.isOpen_compl.interior_eq]
    ext z; simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_contra! h; exact hpI_ne_neg (h.1.symm.trans h.2)
  have hsc_compl : ∀ p : Circle, IsSimplyConnected ({p}ᶜ : Set Circle) := fun p ↦ by
    let e : ({p}ᶜ : Set Circle) ≃ₜ
        ({Circle.homeomorphSphere p}ᶜ : Set (Metric.sphere (0 : ℂ) 1)) :=
      Circle.homeomorphSphere.subtype fun _ ↦ by simp [Circle.homeomorphSphere.injective.eq_iff]
    let _ := contractibleSpace_sphere_compl_singleton (Circle.homeomorphSphere p)
    have _ : SimplyConnectedSpace ({Circle.homeomorphSphere p}ᶜ : Set (Metric.sphere (0 : ℂ) 1)) :=
      SimplyConnectedSpace.ofContractible _
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hscA : IsSimplyConnected A := hsc_compl pI
  have hscB : IsSimplyConnected B := hsc_compl (-pI)
  have hnullA : ∀ γ : Path (1 : Circle) 1, Set.range γ ⊆ A → γ.Homotopic (Path.refl 1) :=
    fun γ hγ ↦ ⟨((isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hscA).2 1 γ
      (Set.range_subset_iff.mp hγ)).choose⟩
  have hnullB : ∀ γ : Path (1 : Circle) 1, Set.range γ ⊆ B → γ.Homotopic (Path.refl 1) :=
    fun γ hγ ↦ ⟨((isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hscB).2 1 γ
      (Set.range_subset_iff.mp hγ)).choose⟩
  have hnpc : ¬ IsPathConnected (A ∩ B) := fun hpc ↦ by
    obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 ⟨h1A, h1B⟩ (-1) (hre_ne (by simp))
    have hcont : ContinuousOn (fun t : ℝ ↦ (Circle.coordinate (γ.extend t)).re) (Set.Icc 0 1) :=
      (Complex.continuous_re.comp
        (Circle.coordinate.continuous.comp γ.continuous_extend)).continuousOn
    have h0 : (0 : ℝ) ∈
        Set.Icc ((Circle.coordinate (γ.extend 1)).re) ((Circle.coordinate (γ.extend 0)).re) := by
      rw [γ.extend_zero, γ.extend_one]
      simp only [Circle.coordinate_apply, Circle.coe_one, Circle.coe_neg, Complex.one_re,
        Complex.neg_re, Set.mem_Icc]; constructor <;> norm_num
    obtain ⟨t₀, ht₀I, ht₀⟩ := intermediate_value_Icc' zero_le_one hcont h0
    dsimp only at ht₀; rw [γ.extend_apply ht₀I, Circle.coordinate_apply] at ht₀
    have hsq := Circle.re_sq_add_im_sq (γ ⟨t₀, ht₀I⟩); rw [ht₀] at hsq
    rcases sq_eq_one_iff.mp (by linarith : (γ ⟨t₀, ht₀I⟩ : ℂ).im ^ 2 = 1) with him1 | himm1
    · exact (hγ ⟨t₀, ht₀I⟩).1 (Circle.ext (Complex.ext (by simp [ht₀, hpI_coe])
        (by simp [him1, hpI_coe])))
    · exact (hγ ⟨t₀, ht₀I⟩).2 (Circle.ext (Complex.ext (by simp [ht₀, hpI_coe])
        (by simp [himm1, hpI_coe])))
  exact ⟨hnt, hcov, hscA, hscB, h1A, h1B, hnullA, hnullB, hnpc, Circle.not_simplyConnectedSpace⟩

end VanKampenTriviality
end TauCeti
end
