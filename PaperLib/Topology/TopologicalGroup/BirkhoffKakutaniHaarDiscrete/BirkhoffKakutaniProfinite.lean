/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Separation
import TauCeti.Topology.LocallyClosed

/-!
# Separation, Subgroup Topology, Van Dantzig Profiniteness, and Left-Invariant Metrization

This module develops four foundational pillars of topological group theory on top of `Mathlib`,
`TauCeti`, and `PaperLib.Topology.Algebra.Group.BirkhoffKakutani` under standard Lean axioms:

1. **Uniformizability and separation**: every topological group carries canonical left and right
   uniformities (`IsTopologicalGroup.leftUniformSpace`, `IsTopologicalGroup.rightUniformSpace`)
   inducing its topology and making it completely regular
   (`IsTopologicalGroup.completelyRegularSpace`, `IsTopologicalGroup.regularSpace`). For
   topological groups, $T_0$, $T_1$, $T_2$ (Hausdorff), $T_3$, $T_{3.5}$ (Tychonoff), and closedness
   of $\{1\}$ are all equivalent
   (`PaperLib.Topology.TopologicalGroup.topologicalGroup_separation_tfae`).
2. **Open, discrete, and locally compact subgroups**: characterization of open subgroups via
   neighborhoods of `1` (`PaperLib.Topology.TopologicalGroup.subgroup_isOpen_iff_mem_nhds_one`),
   compact-group finite-index criteria
   (`PaperLib.Topology.TopologicalGroup.openSubgroup_iff_isClosed_and_finite_quotient`), triviality
   in preconnected groups
   (`PaperLib.Topology.TopologicalGroup.openSubgroup_eq_top_of_preconnectedSpace`), and closedness
   of locally compact subgroups in Hausdorff groups
   (`PaperLib.Topology.TopologicalGroup.locallyCompactSubgroup_isClosed`, derived via
   `TauCeti.isLocallyClosed_of_locallyCompactSpace`).
3. **Identity component and Van Dantzig's profinite characterization**: structural properties of
   `Subgroup.connectedComponentOfOne G`
   (`PaperLib.Topology.TopologicalGroup.connectedComponentOfOne_closed_normal_quotient`), the
   evaluation homomorphism `PaperLib.Topology.TopologicalGroup.openNormalEvalHom` into finite
   discrete quotients, Van Dantzig's six-way characterization of compact profinite groups
   (`PaperLib.Topology.TopologicalGroup.vanDantzig_compact_totallyDisconnected_profinite`),
   topological group isomorphism onto the closed evaluation range
   (`PaperLib.Topology.TopologicalGroup.vanDantzigCompactContinuousMulEquivRange`), and Van
   Dantzig's characterization of locally profinite groups
   (`PaperLib.Topology.TopologicalGroup.vanDantzig_locallyProfinite_tfae`).
4. **Left-invariant Birkhoff–Kakutani metrization**: an explicit dyadic symmetric-chain premetric
   `PaperLib.Topology.TopologicalGroup.birkhoffKakutaniLeftPreNNDist` generating a compatible
   left-invariant pseudometric
   (`PaperLib.Topology.TopologicalGroup.leftInvariantPseudoMetricSpaceOfBasis`) with two-sided
   dyadic comparison bounds, full left-invariant metrizability equivalences
   (`PaperLib.Topology.TopologicalGroup.birkhoffKakutani_leftInvariant_tfae`), and concrete
   positive and negative examples (`Multiplicative ℝ`, `ℝ → Multiplicative (ZMod 2)`, `Circle`,
   `CantorGroup`, indiscrete `Multiplicative (ZMod 2)`, and `ℚ ≤ Multiplicative ℝ`).

## Main definitions

* `PaperLib.Topology.TopologicalGroup.openNormalEvalHom`: canonical homomorphism from `G` into the
  product of discrete normal quotients `∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup`.
* `PaperLib.Topology.TopologicalGroup.vanDantzigCompactContinuousMulEquivRange`: topological group
  isomorphism `G ≃ₜ* (openNormalEvalHom G).range` for compact Hausdorff totally disconnected `G`.
* `PaperLib.Topology.TopologicalGroup.birkhoffKakutaniLeftPreNNDist`: left-invariant dyadic
  pre-distance `(1 / 2) ^ n` associated to a sequence of identity neighborhoods `V : ℕ → Set G`.
* `PaperLib.Topology.TopologicalGroup.leftInvariantPseudoMetricSpaceOfBasis`: compatible
  left-invariant `PseudoMetricSpace G` built from a symmetric cubed-shrinking neighborhood basis.
* `PaperLib.Topology.TopologicalGroup.multiplicativeRatSubgroup`: dense non-closed rational
  subgroup `ℚ ≤ Multiplicative ℝ`.

## Main results

* `PaperLib.Topology.TopologicalGroup.isTopologicalGroup_uniformizable`,
  `PaperLib.Topology.TopologicalGroup.topologicalGroup_separation_tfae`: uniformizability and
  six-way equivalence of separation axioms on topological groups.
* `PaperLib.Topology.TopologicalGroup.locallyCompactSubgroup_isClosed`,
  `PaperLib.Topology.TopologicalGroup.locallyCompactSpace_subgroup_iff_isClosed`,
  `PaperLib.Topology.TopologicalGroup.openSubgroup_isClosed_clopen_quotientDiscrete`: open,
  discrete, and locally compact subgroup topology.
* `PaperLib.Topology.TopologicalGroup.connectedComponentOfOne_closed_normal_quotient`,
  `PaperLib.Topology.TopologicalGroup.vanDantzig_compact_totallyDisconnected_profinite`,
  `PaperLib.Topology.TopologicalGroup.isClosed_range_openNormalEvalHom`,
  `PaperLib.Topology.TopologicalGroup.vanDantzig_locallyProfinite_tfae`,
  `PaperLib.Topology.TopologicalGroup.vanDantzig_locallyProfinite_compact_openNormalSubgroup_basis`:
  identity connected component and Van Dantzig's theorems for compact and locally profinite groups.
* `PaperLib.Topology.TopologicalGroup.leftInvariantPseudoMetricSpaceOfBasis_dist_le`,
  `PaperLib.Topology.TopologicalGroup.half_mul_birkhoffKakutaniLeftPreNNDist_le_dist`,
  `PaperLib.Topology.TopologicalGroup.birkhoffKakutani_firstCountable_leftInvariantPseudoMetric`,
  `PaperLib.Topology.TopologicalGroup.birkhoffKakutani_firstCountable_leftInvariantMetric`,
  `PaperLib.Topology.TopologicalGroup.birkhoffKakutani_firstCountable_iff_metrizable`,
  `PaperLib.Topology.TopologicalGroup.metrizableSpace_iff_firstCountable_and_t0`,
  `PaperLib.Topology.TopologicalGroup.birkhoffKakutani_leftInvariant_tfae`: left-invariant
  Birkhoff–Kakutani pseudometrization, dyadic bounds, and metrization characterizations.

## References

* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966), Hermann,
  Paris; Addison-Wesley Publishing Co., Reading, Mass, Ch. III (Topological Groups), §§1–4,
  MR205210.
* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 2*][bourbaki1966b] (1966), Hermann,
  Paris; Addison-Wesley Publishing Co., Reading, Mass, Ch. IX (Use of Real Numbers in General
  Topology), §3, MR979295.
* [R. Engelking, *General Topology*][engelking1989] (1989), Heldermann Verlag, Berlin, Ch. 6 & Ch.
  8, ISBN 3-88538-006-4, MR1039321.

## Tags

topological group, uniformizable, separation axioms, open subgroup, locally compact subgroup,
van Dantzig, profinite, locally profinite, Birkhoff–Kakutani, left-invariant metric
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal Pointwise SetRel Uniformity
open _root_.TopologicalGroup (IsLeftInvariantDist IsLocallyProfinite CantorGroup
  circleOrderTwoSubgroup birkhoffKakutaniPreNNDist birkhoffKakutaniPreNNDist_def
  exists_symm_antitone_basis_nhds_one_cube pseudoMetrizableSpace_of_firstCountableTopology
  isLocallyProfinite_iff_totallyDisconnectedSpace
  exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
  isLocallyProfinite_cantorGroup t2Space_quotient_connectedComponentOfOne)

universe u

namespace PaperLib.Topology.TopologicalGroup

/-! ### 1. Uniformizability and Separation Axioms -/

section UniformizabilityAndSeparation

/-- Uniformizability of a topological group `(G, t)`: both `IsTopologicalGroup.leftUniformSpace G`
and `IsTopologicalGroup.rightUniformSpace G` induce the given topology `t`, and `G` is
completely regular. -/
theorem isTopologicalGroup_uniformizable (G : Type*) [Group G] [t : TopologicalSpace G]
    [IsTopologicalGroup G] :
    (IsTopologicalGroup.leftUniformSpace G).toTopologicalSpace = t ∧
      (IsTopologicalGroup.rightUniformSpace G).toTopologicalSpace = t ∧
      CompletelyRegularSpace G :=
  ⟨rfl, rfl, inferInstance⟩

/-- Six-way equivalence of separation axioms on any topological group `G`: `T0Space`, `T1Space`,
`T2Space`, `T3Space`, `T35Space`, and closedness of `{1}`. -/
theorem topologicalGroup_separation_tfae (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    List.TFAE
      [T0Space G,
       T1Space G,
       T2Space G,
       T3Space G,
       T35Space G,
       IsClosed ({1} : Set G)] := by
  tfae_have 5 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_have 1 → 5 := fun _ ↦ inferInstance
  tfae_have 3 ↔ 6 := IsTopologicalGroup.t2Space_iff_one_closed
  tfae_finish

end UniformizabilityAndSeparation

/-! ### 2. Open, Discrete, and Locally Compact Subgroups -/

section SubgroupTopology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a preconnected topological group `G`, the only open subgroup is `⊤`. -/
theorem openSubgroup_eq_top_of_preconnectedSpace [PreconnectedSpace G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) : H = ⊤ :=
  SetLike.coe_injective <|
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, H.one_mem⟩

/-- A subgroup `H ≤ G` is open if and only if `(H : Set G) ∈ 𝓝 (1 : G)`. -/
theorem subgroup_isOpen_iff_mem_nhds_one (H : Subgroup G) :
    IsOpen (H : Set G) ↔ (H : Set G) ∈ 𝓝 (1 : G) :=
  ⟨fun hH ↦ hH.mem_nhds H.one_mem, fun h1 ↦ H.isOpen_of_mem_nhds h1⟩

/-- In a compact topological group `G`, a subgroup `H ≤ G` is open if and only if it is closed and
has finite index (`Finite (G ⧸ H)`). -/
theorem openSubgroup_iff_isClosed_and_finite_quotient [CompactSpace G] (H : Subgroup G) :
    IsOpen (H : Set G) ↔ IsClosed (H : Set G) ∧ Finite (G ⧸ H) := by
  refine ⟨fun hH ↦ ⟨H.isClosed_of_isOpen hH, H.quotient_finite_of_isOpen hH⟩,
    fun ⟨hclosed, hfin⟩ ↦ ?_⟩
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex H hclosed

/-- Every locally compact subgroup `H ≤ G` of a Hausdorff topological group `G` is closed, because
`H` is locally closed in `G`. -/
theorem locallyCompactSubgroup_isClosed [T2Space G] (H : Subgroup G) [LocallyCompactSpace H] :
    IsClosed (H : Set G) :=
  H.isClosed_of_isLocallyClosed TauCeti.isLocallyClosed_of_locallyCompactSpace

/-- In a locally compact Hausdorff topological group `G`, a subgroup `H ≤ G` is locally compact if
and only if it is closed. -/
theorem locallyCompactSpace_subgroup_iff_isClosed [T2Space G] [LocallyCompactSpace G]
    (H : Subgroup G) : LocallyCompactSpace H ↔ IsClosed (H : Set G) :=
  ⟨fun _ ↦ locallyCompactSubgroup_isClosed H, fun hH ↦ hH.locallyCompactSpace⟩

end SubgroupTopology

/-- Canonical synthesis of open, closed, clopen, discrete, and locally compact subgroup properties
for any topological group `G` and subgroup `H ≤ G`. -/
theorem openSubgroup_isClosed_clopen_quotientDiscrete (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    (IsOpen (H : Set G) → IsClopen (H : Set G)) ∧
    (DiscreteTopology (G ⧸ H) ↔ IsOpen (H : Set G)) ∧
    (CompactSpace G → IsOpen (H : Set G) → Finite (G ⧸ H)) ∧
    (PreconnectedSpace G → IsOpen (H : Set G) → H = ⊤) ∧
    (IsOpen (H : Set G) ↔ (H : Set G) ∈ 𝓝 (1 : G)) ∧
    (T2Space G → DiscreteTopology H → IsClosed (H : Set G)) ∧
    (T2Space G → LocallyCompactSpace H → IsClosed (H : Set G)) :=
  ⟨fun hH ↦ ⟨H.isClosed_of_isOpen hH, hH⟩,
   QuotientGroup.discreteTopology_iff,
   fun _ hH ↦ H.quotient_finite_of_isOpen hH,
   fun _ hH ↦ openSubgroup_eq_top_of_preconnectedSpace H hH,
   subgroup_isOpen_iff_mem_nhds_one H,
   fun _ _ ↦ Subgroup.isClosed_of_discreteTopology,
   fun _ _ ↦ locallyCompactSubgroup_isClosed H⟩

/-! ### 3. Identity Component `G⁰` and Van Dantzig's Profinite Characterization -/

section ConnectedComponentAndVanDantzig

/-- Properties of the identity connected component `Subgroup.connectedComponentOfOne G`: it is
closed, normal, and contained in every open subgroup of `G`, the quotient
`G ⧸ Subgroup.connectedComponentOfOne G` is Hausdorff and totally disconnected, and when `G` is
preconnected we have `Subgroup.connectedComponentOfOne G = ⊤` and every neighborhood of `1`
generates `G`. -/
theorem connectedComponentOfOne_closed_normal_quotient (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsClosed (Subgroup.connectedComponentOfOne G : Set G) ∧
    (Subgroup.connectedComponentOfOne G).Normal ∧
    (∀ H : Subgroup G, IsOpen (H : Set G) → Subgroup.connectedComponentOfOne G ≤ H) ∧
    T2Space (G ⧸ Subgroup.connectedComponentOfOne G) ∧
    TotallyDisconnectedSpace (G ⧸ Subgroup.connectedComponentOfOne G) ∧
    (PreconnectedSpace G → Subgroup.connectedComponentOfOne G = ⊤) ∧
    (PreconnectedSpace G → ∀ {s : Set G}, s ∈ 𝓝 (1 : G) → Subgroup.closure s = ⊤) :=
  ⟨Subgroup.isClosed_connectedComponentOfOne,
   Subgroup.normal_connectedComponentOfOne,
   fun _ hH ↦ Subgroup.connectedComponentOfOne_le_of_isOpen hH,
   t2Space_quotient_connectedComponentOfOne G,
   QuotientGroup.totallyDisconnectedSpace_connectedComponentOfOne,
   fun _ ↦ Subgroup.connectedComponentOfOne_eq_top,
   fun _ _ hs ↦ Subgroup.closure_eq_top_of_mem_nhds_one hs⟩

/-- Canonical evaluation homomorphism from `G` into the product of its discrete quotients by open
normal subgroups `∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup`. -/
def openNormalEvalHom (G : Type u) [Group G] [TopologicalSpace G] :
    G →* ∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup where
  toFun g U := (g : G ⧸ U.toSubgroup)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem openNormalEvalHom_apply (G : Type u) [Group G] [TopologicalSpace G]
    (g : G) (U : OpenNormalSubgroup G) :
    openNormalEvalHom G g U = (g : G ⧸ U.toSubgroup) := by
  rfl

/-- The evaluation homomorphism `openNormalEvalHom G` is continuous. -/
@[fun_prop]
theorem continuous_openNormalEvalHom (G : Type u) [Group G] [TopologicalSpace G] :
    Continuous (openNormalEvalHom G) :=
  continuous_pi fun _ ↦ QuotientGroup.continuous_mk

/-- The kernel of `openNormalEvalHom G` is the infimum of all open normal subgroups of `G`. -/
theorem ker_openNormalEvalHom (G : Type u) [Group G] [TopologicalSpace G] :
    (openNormalEvalHom G).ker = ⨅ U : OpenNormalSubgroup G, U.toSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, funext_iff, Subgroup.mem_iInf]
  refine forall_congr' fun U ↦ ?_
  rw [openNormalEvalHom_apply, Pi.one_apply, QuotientGroup.eq_one_iff]

/-- `openNormalEvalHom G` is injective if and only if the intersection of all open normal
subgroups of `G` is trivial. -/
theorem openNormalEvalHom_injective_iff (G : Type u) [Group G] [TopologicalSpace G] :
    Function.Injective (openNormalEvalHom G) ↔
      (⨅ U : OpenNormalSubgroup G, U.toSubgroup) = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_openNormalEvalHom]

/-- Any topological group `G` whose open normal subgroups have trivial intersection is totally
disconnected. -/
theorem totallyDisconnectedSpace_of_iInf_openNormalSubgroup_eq_bot (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (hbot : (⨅ U : OpenNormalSubgroup G, U.toSubgroup) = ⊥) :
    TotallyDisconnectedSpace G := by
  have hinj : Function.Injective (openNormalEvalHom G) :=
    (openNormalEvalHom_injective_iff G).mpr hbot
  have _ : TotallyDisconnectedSpace (∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup) :=
    inferInstance
  exact ⟨isTotallyDisconnected_of_image (continuous_openNormalEvalHom G).continuousOn hinj
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- **Van Dantzig's profinite characterization** for compact Hausdorff topological groups `G`: total
disconnectedness, admitting a neighborhood basis at `1` of clopen normal subgroups, trivial
intersection of open normal subgroups, and closed topological embedding into the product of finite
discrete quotients `∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup` are all equivalent. -/
theorem vanDantzig_compact_totallyDisconnected_profinite (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    List.TFAE
      [TotallyDisconnectedSpace G,
       (𝓝 (1 : G)).HasBasis (fun _ : OpenNormalSubgroup G ↦ True) (fun U ↦ (U : Set G)),
       ∀ s ∈ 𝓝 (1 : G), ∃ U : OpenNormalSubgroup G, (U : Set G) ⊆ s,
       IsClosedEmbedding (openNormalEvalHom G),
       Function.Injective (openNormalEvalHom G) ∧
         IsClosed ((openNormalEvalHom G).range :
           Set (∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup)),
       (⨅ U : OpenNormalSubgroup G, U.toSubgroup) = ⊥] := by
  tfae_have 1 → 3 := fun htd s hs ↦ by
    have _ : TotallyDisconnectedSpace G := htd
    have _ : ZeroDimensionalSpace G := inferInstance
    obtain ⟨U, hU_sub⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
        (mem_interior_iff_mem_nhds.mpr hs)
    exact ⟨U, hU_sub.trans interior_subset⟩
  tfae_have 3 → 2 := fun hbasis ↦
    Filter.hasBasis_iff.mpr fun s ↦
      ⟨fun hs ↦ let ⟨U, hU⟩ := hbasis s hs; ⟨U, trivial, hU⟩,
       fun ⟨U, _, hUs⟩ ↦ Filter.mem_of_superset U.toOpenSubgroup.mem_nhds_one hUs⟩
  tfae_have 2 → 3 := fun hbasis s hs ↦
    let ⟨U, _, hU⟩ := hbasis.mem_iff.mp hs; ⟨U, hU⟩
  tfae_have 3 → 6 := fun hbasis ↦ by
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    by_contra hg1
    have hmem : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
      isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hg1)
    obtain ⟨U, hU⟩ := hbasis ({g}ᶜ) hmem
    exact hU (Subgroup.mem_iInf.mp hg U) rfl
  tfae_have 6 → 4 := fun hbot ↦
    (continuous_openNormalEvalHom G).isClosedEmbedding
      ((openNormalEvalHom_injective_iff G).mpr hbot)
  tfae_have 4 → 5 := fun hemb ↦ ⟨hemb.injective, hemb.isClosed_range⟩
  tfae_have 5 → 6 := fun ⟨hinj, _⟩ ↦ (openNormalEvalHom_injective_iff G).mp hinj
  tfae_have 6 → 1 := fun hbot ↦ totallyDisconnectedSpace_of_iInf_openNormalSubgroup_eq_bot G hbot
  tfae_finish

private lemma isClosedEmbedding_openNormalEvalHom (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    IsClosedEmbedding (openNormalEvalHom G) :=
  ((vanDantzig_compact_totallyDisconnected_profinite G).out 1 4).mp ‹_›

/-- For a compact Hausdorff totally disconnected group `G`, the canonical evaluation homomorphism
`openNormalEvalHom G` induces a topological group isomorphism `G ≃ₜ* (openNormalEvalHom G).range`
onto a closed subgroup of the product of the finite discrete groups `G ⧸ U.toSubgroup`. -/
noncomputable def vanDantzigCompactContinuousMulEquivRange (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] :
    G ≃ₜ* (openNormalEvalHom G).range :=
  (ContinuousMonoidHom.mk (openNormalEvalHom G)
    (continuous_openNormalEvalHom G)).equivRangeOfIsEmbedding
    (isClosedEmbedding_openNormalEvalHom G).isEmbedding

@[simp, grind =]
theorem vanDantzigCompactContinuousMulEquivRange_apply (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (g : G) :
    ((vanDantzigCompactContinuousMulEquivRange G g :
      ∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup)) = openNormalEvalHom G g :=
  congrArg Subtype.val
    (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply
      ⟨openNormalEvalHom G, continuous_openNormalEvalHom G⟩
      (isClosedEmbedding_openNormalEvalHom G).isEmbedding g)

/-- In a compact Hausdorff totally disconnected group `G`, `(openNormalEvalHom G).range` is a
closed subgroup of `∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup`, and every factor
`G ⧸ U.toSubgroup` is a finite discrete topological group. -/
theorem isClosed_range_openNormalEvalHom (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    IsClosed ((openNormalEvalHom G).range :
      Set (∀ U : OpenNormalSubgroup G, G ⧸ U.toSubgroup)) ∧
    ∀ U : OpenNormalSubgroup G,
      Finite (G ⧸ U.toSubgroup) ∧ DiscreteTopology (G ⧸ U.toSubgroup) ∧
        IsTopologicalGroup (G ⧸ U.toSubgroup) :=
  ⟨(isClosedEmbedding_openNormalEvalHom G).isClosed_range,
   fun U ↦ ⟨U.toSubgroup.quotient_finite_of_isOpen U.toOpenSubgroup.isOpen,
     QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen, inferInstance⟩⟩

/-- **Van Dantzig's locally profinite characterization**: for any topological group `G`, being
locally profinite (`IsLocallyProfinite G`) is equivalent to being Hausdorff, locally compact, and
totally disconnected; to being Hausdorff and locally compact with a neighborhood basis of compact
open subgroups at `1`; and to being Hausdorff and containing at least one compact open totally
disconnected subgroup. -/
theorem vanDantzig_locallyProfinite_tfae (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    List.TFAE
      [IsLocallyProfinite G,
       T2Space G ∧ LocallyCompactSpace G ∧ TotallyDisconnectedSpace G,
       T2Space G ∧ LocallyCompactSpace G ∧
         (𝓝 (1 : G)).HasBasis (fun K : OpenSubgroup G ↦ CompactSpace K) (fun K ↦ (K : Set G)),
       T2Space G ∧ ∃ K : OpenSubgroup G, CompactSpace K ∧ TotallyDisconnectedSpace K] := by
  tfae_have 1 ↔ 2 := isLocallyProfinite_iff_totallyDisconnectedSpace G
  tfae_have 1 → 3 := fun ⟨ht2, hlc, hbase⟩ ↦
    ⟨ht2, hlc, Filter.hasBasis_iff.mpr fun s ↦
      ⟨fun hs ↦ let ⟨K, hKc, hKs⟩ := hbase s hs; ⟨K, hKc, hKs⟩,
       fun ⟨K, _, hKs⟩ ↦ Filter.mem_of_superset K.mem_nhds_one hKs⟩⟩
  tfae_have 3 → 1 := fun ⟨ht2, hlc, hbasis⟩ ↦
    ⟨ht2, hlc, fun s hs ↦ let ⟨K, hKc, hKs⟩ := hbasis.mem_iff.mp hs; ⟨K, hKc, hKs⟩⟩
  tfae_have 1 → 4 := fun h1 ↦ by
    have _ : T2Space G := h1.1
    have _ : LocallyCompactSpace G := h1.2.1
    have _ : TotallyDisconnectedSpace G := h1.totallyDisconnectedSpace
    obtain ⟨K, hKc, -⟩ := h1.2.2 Set.univ Filter.univ_mem
    exact ⟨h1.1, K, hKc, inferInstance⟩
  tfae_have 4 → 2 := fun ⟨ht2, K, hKc, hKtd⟩ ↦ by
    have _ : T2Space G := ht2
    have _ : CompactSpace K := hKc
    have _ : TotallyDisconnectedSpace K := hKtd
    have hK_comp : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr hKc
    have hwlc : WeaklyLocallyCompactSpace G :=
      ⟨fun x ↦ ⟨x • (K : Set G),
        (Homeomorph.mulLeft x).isCompact_image.mpr hK_comp,
        (K.isOpen.leftCoset x).mem_nhds ⟨1, K.one_mem, mul_one x⟩⟩⟩
    have hlc : LocallyCompactSpace G := inferInstance
    have hcc_sub : connectedComponent (1 : G) ⊆ K :=
      K.isClopen.connectedComponent_subset K.one_mem
    have himg : ((↑) : K → G) '' (((↑) : K → G) ⁻¹' connectedComponent (1 : G)) =
        connectedComponent (1 : G) := by
      rw [Set.image_preimage_eq_iff, Subtype.range_val]
      exact hcc_sub
    have hcc_pre : IsPreconnected (((↑) : K → G) ⁻¹' connectedComponent (1 : G)) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp <|
        himg.symm ▸ isPreconnected_connectedComponent
    have hcc_subsingle : (connectedComponent (1 : G)).Subsingleton := by
      rw [← himg]
      exact hcc_pre.subsingleton.image _
    have htd : TotallyDisconnectedSpace G :=
      totallyDisconnectedSpace_iff_connectedComponent_one.mpr
        (Set.eq_singleton_iff_unique_mem.mpr
          ⟨mem_connectedComponent, fun y hy ↦ hcc_subsingle hy mem_connectedComponent⟩)
    exact ⟨ht2, hlc, htd⟩
  tfae_finish

/-- Every locally profinite group `G` admits a compact open subgroup `K` that is profinite and
itself admits a neighborhood basis at `1` of clopen normal subgroups `U : OpenNormalSubgroup K`
together with a closed embedding `openNormalEvalHom K`. -/
theorem vanDantzig_locallyProfinite_compact_openNormalSubgroup_basis (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsLocallyProfinite G) :
    ∃ K : OpenSubgroup G,
      CompactSpace K ∧ T2Space K ∧ TotallyDisconnectedSpace K ∧
        (𝓝 (1 : K)).HasBasis (fun _ : OpenNormalSubgroup K ↦ True) (fun U ↦ (U : Set K)) ∧
        IsClosedEmbedding (openNormalEvalHom K) := by
  have _ : T2Space G := hG.1
  have _ : LocallyCompactSpace G := hG.2.1
  have _ : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  obtain ⟨K, hKc, -⟩ :=
    exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (Filter.univ_mem : (Set.univ : Set G) ∈ 𝓝 (1 : G))
  have _ : CompactSpace K := hKc
  have _ : T2Space K := inferInstance
  have hK_td : TotallyDisconnectedSpace K := inferInstance
  have hK_tfae := vanDantzig_compact_totallyDisconnected_profinite K
  have hK_basis :
      (𝓝 (1 : K)).HasBasis (fun _ : OpenNormalSubgroup K ↦ True) (fun U ↦ (U : Set K)) :=
    (hK_tfae.out 1 2).mp hK_td
  have hK_emb : IsClosedEmbedding (openNormalEvalHom K) :=
    (hK_tfae.out 1 4).mp hK_td
  exact ⟨K, hKc, inferInstance, hK_td, hK_basis, hK_emb⟩

end ConnectedComponentAndVanDantzig

/-! ### 4. Birkhoff–Kakutani Left-Invariant Metrization -/

section LeftInvariantMetrization

section LeftPreMetric

/-- The left-invariant Birkhoff–Kakutani dyadic pre-distance associated to a sequence
`V : ℕ → Set G`, assigning `(1 / 2) ^ n` for the least `n` with `x⁻¹ * y ∉ V n`, and `0` if
`x⁻¹ * y ∈ V n` for all `n`. -/
noncomputable def birkhoffKakutaniLeftPreNNDist {G : Type*} [Group G] (V : ℕ → Set G)
    (x y : G) : ℝ≥0 := by
  classical
  exact if h : ∃ n, x⁻¹ * y ∉ V n then (1 / 2) ^ Nat.find h else 0

/-- Dyadic lower-bound characterization of `birkhoffKakutaniLeftPreNNDist V` for antitone
neighborhood chains `V : ℕ → Set G`. -/
theorem half_pow_le_birkhoffKakutaniLeftPreNNDist_iff {G : Type*} [Group G] {V : ℕ → Set G}
    (hanti : Antitone V) {x y : G} {n : ℕ} :
    (1 / 2 : ℝ≥0) ^ n ≤ birkhoffKakutaniLeftPreNNDist V x y ↔ x⁻¹ * y ∉ V n := by
  classical
  have hr₁ : (0 : ℝ≥0) < 1 / 2 := half_pos one_pos
  have hr₂ : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  dsimp only [birkhoffKakutaniLeftPreNNDist]
  split_ifs with h
  · rw [(pow_right_strictAnti₀ hr₁ hr₂).le_iff_ge, Nat.find_le_iff]
    exact ⟨fun ⟨m, hmn, hm⟩ hn ↦ hm (hanti hmn hn), fun hn ↦ ⟨n, le_rfl, hn⟩⟩
  · push Not at h
    simp only [h n, not_true, (pow_pos hr₁ n).not_ge]

/-- `birkhoffKakutaniLeftPreNNDist V x y` is always bounded above by `1`. -/
theorem birkhoffKakutaniLeftPreNNDist_le_one {G : Type*} [Group G] (V : ℕ → Set G)
    (x y : G) : birkhoffKakutaniLeftPreNNDist V x y ≤ 1 := by
  classical
  dsimp only [birkhoffKakutaniLeftPreNNDist]
  split_ifs with h
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact zero_le_one

/-- `birkhoffKakutaniLeftPreNNDist V x y` vanishes if and only if `x⁻¹ * y ∈ V n` for all `n`. -/
theorem birkhoffKakutaniLeftPreNNDist_eq_zero_iff {G : Type*} [Group G] (V : ℕ → Set G)
    (x y : G) : birkhoffKakutaniLeftPreNNDist V x y = 0 ↔ ∀ n, x⁻¹ * y ∈ V n := by
  classical
  dsimp only [birkhoffKakutaniLeftPreNNDist]
  split_ifs with h
  · constructor
    · intro h0
      exact False.elim ((pow_pos (half_pos one_pos : (0 : ℝ≥0) < 1 / 2) (Nat.find h)).ne' h0)
    · intro hall
      obtain ⟨n, hn⟩ := h
      exact False.elim (hn (hall n))
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `birkhoffKakutaniLeftPreNNDist V` is unconditionally left-invariant for any `V : ℕ → Set G`. -/
@[simp, grind =]
theorem birkhoffKakutaniLeftPreNNDist_mul_left {G : Type*} [Group G] (V : ℕ → Set G)
    (x y g : G) :
    birkhoffKakutaniLeftPreNNDist V (g * x) (g * y) = birkhoffKakutaniLeftPreNNDist V x y := by
  classical
  have hmul : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by simp [mul_inv_rev, mul_assoc]
  simp only [birkhoffKakutaniLeftPreNNDist, hmul]

/-- `birkhoffKakutaniLeftPreNNDist V` vanishes on the diagonal whenever `(1 : G) ∈ V n` for all
`n`. -/
theorem birkhoffKakutaniLeftPreNNDist_self {G : Type*} [Group G] {V : ℕ → Set G}
    (h1 : ∀ n, (1 : G) ∈ V n) (x : G) : birkhoffKakutaniLeftPreNNDist V x x = 0 :=
  (birkhoffKakutaniLeftPreNNDist_eq_zero_iff V x x).mpr fun n ↦ by simpa using h1 n

/-- Symmetry of `birkhoffKakutaniLeftPreNNDist V` when each `V n` is symmetric under inversion. -/
theorem birkhoffKakutaniLeftPreNNDist_comm {G : Type*} [Group G] {V : ℕ → Set G}
    (hsymm : ∀ n, (V n)⁻¹ = V n) (x y : G) :
    birkhoffKakutaniLeftPreNNDist V x y = birkhoffKakutaniLeftPreNNDist V y x := by
  classical
  have hiff : ∀ n, x⁻¹ * y ∈ V n ↔ y⁻¹ * x ∈ V n := fun n ↦ by
    nth_rw 1 [← hsymm n]
    simp only [Set.mem_inv, mul_inv_rev, inv_inv]
  simp only [birkhoffKakutaniLeftPreNNDist, hiff]

/-- Inversion duality between `birkhoffKakutaniLeftPreNNDist V` and right-invariant
`birkhoffKakutaniPreNNDist V` for symmetric `V`. -/
theorem birkhoffKakutaniLeftPreNNDist_eq_right_inv {G : Type*} [Group G] {V : ℕ → Set G}
    (hsymm : ∀ n, (V n)⁻¹ = V n) (x y : G) :
    birkhoffKakutaniLeftPreNNDist V x y = birkhoffKakutaniPreNNDist V x⁻¹ y⁻¹ := by
  classical
  have hiff : ∀ n, x⁻¹ * y ∈ V n ↔ y⁻¹ * (x⁻¹)⁻¹ ∈ V n := fun n ↦ by
    nth_rw 1 [← hsymm n]
    simp only [Set.mem_inv, mul_inv_rev, inv_inv]
  simp only [birkhoffKakutaniLeftPreNNDist, birkhoffKakutaniPreNNDist_def, hiff]

/-- Four-point dyadic inequality for `birkhoffKakutaniLeftPreNNDist V` when `V` is antitone and
satisfies `V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n`. -/
theorem birkhoffKakutaniLeftPreNNDist_four_point_le {G : Type*} [Group G] {V : ℕ → Set G}
    (hanti : Antitone V) (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n)
    (x₁ x₂ x₃ x₄ : G) :
    birkhoffKakutaniLeftPreNNDist V x₁ x₄ ≤
      2 * max (birkhoffKakutaniLeftPreNNDist V x₁ x₂)
        (max (birkhoffKakutaniLeftPreNNDist V x₂ x₃) (birkhoffKakutaniLeftPreNNDist V x₃ x₄)) := by
  classical
  nth_rw 1 [birkhoffKakutaniLeftPreNNDist]
  split_ifs with H
  · rw [← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ]
    simp only [le_max_iff, half_pow_le_birkhoffKakutaniLeftPreNNDist_iff hanti, ← not_and_or]
    rintro ⟨h₁₂, h₂₃, h₃₄⟩
    have hmem : (x₁⁻¹ * x₂) * (x₂⁻¹ * x₃) * (x₃⁻¹ * x₄) ∈ V (Nat.find H) :=
      hcube (Nat.find H) (Set.mul_mem_mul (Set.mul_mem_mul h₁₂ h₂₃) h₃₄)
    have hprod : (x₁⁻¹ * x₂) * (x₂⁻¹ * x₃) * (x₃⁻¹ * x₄) = x₁⁻¹ * x₄ := by simp [mul_assoc]
    rw [hprod] at hmem
    exact Nat.find_spec H hmem
  · exact zero_le

/-- If a symmetric nonnegative pre-distance `d : G → G → ℝ≥0` with vanishing diagonal on `G` is
left-invariant, then `PseudoMetricSpace.ofPreNNDist d` is left-invariant. -/
theorem isLeftInvariantDist_ofPreNNDist {G : Type*} [Group G] (d : G → G → ℝ≥0)
    (hd_self : ∀ x, d x x = 0) (hd_comm : ∀ x y, d x y = d y x)
    (hd_inv : ∀ x y g, d (g * x) (g * y) = d x y) :
    IsLeftInvariantDist
      (@dist G (PseudoMetricSpace.ofPreNNDist d hd_self hd_comm).toDist) := by
  intro x y g
  simp only [PseudoMetricSpace.dist_ofPreNNDist, NNReal.coe_inj]
  have hsurj : Function.Surjective (List.map (g * ·) : List G → List G) := fun l ↦
    ⟨l.map (g⁻¹ * ·), by simp [List.map_map]⟩
  refine (hsurj.iInf_congr _ fun l ↦ ?_).symm
  have hcons : g * x :: l.map (g * ·) = (x :: l).map (g * ·) := rfl
  have happ : l.map (g * ·) ++ [g * y] = (l ++ [y]).map (g * ·) := by simp
  rw [hcons, happ, List.zipWith_map]
  simp only [hd_inv]

/-- For a left-invariant pseudometric `m` on `(G, t)`, `m.toUniformSpace` equals
`IsTopologicalGroup.leftUniformSpace G` iff `m.toUniformSpace.toTopologicalSpace = t`. -/
theorem toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq {G : Type*} [Group G]
    [t : TopologicalSpace G] [IsTopologicalGroup G] (m : PseudoMetricSpace G)
    (hd : IsLeftInvariantDist (@dist G m.toDist)) :
    m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ↔
      m.toUniformSpace.toTopologicalSpace = t := by
  refine ⟨fun h ↦ h ▸ rfl, fun htop ↦ UniformSpace.ext ?_⟩
  have hnhds : @nhds G t 1 = @nhds G m.toUniformSpace.toTopologicalSpace 1 := by rw [htop]
  have hbasis_left :
      (𝓤[IsTopologicalGroup.leftUniformSpace G]).HasBasis (fun ε : ℝ ↦ 0 < ε)
        fun ε ↦ { p : G × G | @dist G m.toDist (p.1⁻¹ * p.2) 1 < ε } := by
    change (comap (fun p : G × G ↦ p.1⁻¹ * p.2) (@nhds G t 1)).HasBasis _ _
    rw [hnhds]
    exact (@Metric.nhds_basis_ball G m 1).comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  have hdist_eq : ∀ p : G × G, @dist G m.toDist p.1 p.2 = @dist G m.toDist (p.1⁻¹ * p.2) 1 := by
    intro p
    have h1 : @dist G m.toDist p.1 p.2 = @dist G m.toDist 1 (p.1⁻¹ * p.2) := by
      simpa using hd 1 (p.1⁻¹ * p.2) p.1
    exact h1.trans (@dist_comm G m 1 (p.1⁻¹ * p.2))
  simpa only [hdist_eq] using (@Metric.uniformity_basis_dist G m).eq_of_same_basis
    (by simpa only [← hdist_eq] using hbasis_left)

/-- Metric-space specialization of
`toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq`. -/
theorem metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq {G : Type*}
    [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G] (m : MetricSpace G)
    (hd : IsLeftInvariantDist (@dist G m.toDist)) :
    m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ↔
      m.toUniformSpace.toTopologicalSpace = t :=
  toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m.toPseudoMetricSpace hd

private theorem ofPreNNDist_birkhoffKakutaniLeft_toUniformSpace_eq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {V : ℕ → Set G}
    (hV : (𝓝 (1 : G)).HasAntitoneBasis V) (hsymm : ∀ n, (V n)⁻¹ = V n)
    (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) :
    (PseudoMetricSpace.ofPreNNDist (birkhoffKakutaniLeftPreNNDist V)
      (birkhoffKakutaniLeftPreNNDist_self fun n ↦ mem_of_mem_nhds (hV.mem n))
      (birkhoffKakutaniLeftPreNNDist_comm hsymm)).toUniformSpace =
      IsTopologicalGroup.leftUniformSpace G := by
  let d := birkhoffKakutaniLeftPreNNDist V
  have hd_self : ∀ x, d x x = 0 :=
    birkhoffKakutaniLeftPreNNDist_self fun n ↦ mem_of_mem_nhds (hV.mem n)
  have hd_comm : ∀ x y, d x y = d y x := birkhoffKakutaniLeftPreNNDist_comm hsymm
  let I : PseudoMetricSpace G := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  have hdist_le : ∀ x y, @dist G I.toDist x y ≤ d x y :=
    PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm
  have hd_le : ∀ x y, ↑(d x y) ≤ 2 * @dist G I.toDist x y :=
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm
      (birkhoffKakutaniLeftPreNNDist_four_point_le hV.antitone hcube)
  have hB : (𝓤[IsTopologicalGroup.leftUniformSpace G]).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ { p : G × G | p.1⁻¹ * p.2 ∈ V n } :=
    hV.toHasBasis.comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  apply UniformSpace.ext
  refine (@Metric.uniformity_basis_dist_pow G I (1 / 2) hr.1 hr.2).ext hB ?_ ?_
  · refine fun n hn ↦ ⟨n, hn, fun p hp ↦ (hdist_le p.1 p.2).trans_lt ?_⟩
    have hpow : ((1 / 2 : ℝ) ^ n) = (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by norm_num
    rw [hpow, NNReal.coe_lt_coe, ← not_le,
      half_pow_le_birkhoffKakutaniLeftPreNNDist_iff hV.antitone, Classical.not_not]
    exact hp
  · refine fun n _ ↦ ⟨n + 1, trivial, fun p hp ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hp ⊢
    contrapose! hp
    refine le_trans ?_ ((div_le_iff₀' zero_lt_two).2 (hd_le p.1 p.2))
    have hle : (1 / 2 : ℝ≥0) ^ n ≤ d p.1 p.2 :=
      (half_pow_le_birkhoffKakutaniLeftPreNNDist_iff hV.antitone).2 hp
    have hcast : ((1 / 2 : ℝ) ^ n) ≤ (d p.1 p.2 : ℝ) := by exact_mod_cast hle
    simpa [pow_succ, div_eq_mul_inv] using div_le_div_of_nonneg_right hcast zero_le_two

/-- Left-invariant `PseudoMetricSpace` constructed directly from an antitone symmetric cubed
neighborhood basis `V : ℕ → Set G` of `𝓝 1` via the dyadic chain premetric
`birkhoffKakutaniLeftPreNNDist V`. -/
@[instance_reducible]
noncomputable def leftInvariantPseudoMetricSpaceOfBasis (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (V : ℕ → Set G)
    (hV : (𝓝 (1 : G)).HasAntitoneBasis V) (hsymm : ∀ n, (V n)⁻¹ = V n)
    (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) :
    PseudoMetricSpace G :=
  @PseudoMetricSpace.replaceUniformity G (IsTopologicalGroup.leftUniformSpace G)
    (PseudoMetricSpace.ofPreNNDist (birkhoffKakutaniLeftPreNNDist V)
      (birkhoffKakutaniLeftPreNNDist_self fun n ↦ mem_of_mem_nhds (hV.mem n))
      (birkhoffKakutaniLeftPreNNDist_comm hsymm))
    (congrArg (@uniformity G)
      (ofPreNNDist_birkhoffKakutaniLeft_toUniformSpace_eq hV hsymm hcube).symm)

@[simp]
theorem leftInvariantPseudoMetricSpaceOfBasis_toUniformSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (V : ℕ → Set G)
    (hV : (𝓝 (1 : G)).HasAntitoneBasis V) (hsymm : ∀ n, (V n)⁻¹ = V n)
    (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) :
    (leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube).toUniformSpace =
      IsTopologicalGroup.leftUniformSpace G := by
  rfl

@[simp]
theorem leftInvariantPseudoMetricSpaceOfBasis_toTopologicalSpace (G : Type*) [Group G]
    [t : TopologicalSpace G] [IsTopologicalGroup G] (V : ℕ → Set G)
    (hV : (𝓝 (1 : G)).HasAntitoneBasis V) (hsymm : ∀ n, (V n)⁻¹ = V n)
    (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) :
    (leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube).toUniformSpace.toTopologicalSpace =
      t := by
  rfl

/-- The pseudometric `leftInvariantPseudoMetricSpaceOfBasis` is left-invariant. -/
theorem isLeftInvariantDist_leftInvariantPseudoMetricSpaceOfBasis (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (V : ℕ → Set G)
    (hV : (𝓝 (1 : G)).HasAntitoneBasis V) (hsymm : ∀ n, (V n)⁻¹ = V n)
    (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) :
    IsLeftInvariantDist
      (@dist G (leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube).toDist) :=
  isLeftInvariantDist_ofPreNNDist (birkhoffKakutaniLeftPreNNDist V)
    (birkhoffKakutaniLeftPreNNDist_self fun n ↦ mem_of_mem_nhds (hV.mem n))
    (birkhoffKakutaniLeftPreNNDist_comm hsymm)
    (birkhoffKakutaniLeftPreNNDist_mul_left V)

/-- Upper dyadic bound for `leftInvariantPseudoMetricSpaceOfBasis`:
`d_L(x, y) ≤ ρ_L(x, y)`. -/
theorem leftInvariantPseudoMetricSpaceOfBasis_dist_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (V : ℕ → Set G)
    (hV : (𝓝 (1 : G)).HasAntitoneBasis V) (hsymm : ∀ n, (V n)⁻¹ = V n)
    (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) (x y : G) :
    @dist G (leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube).toDist x y ≤
      (birkhoffKakutaniLeftPreNNDist V x y : ℝ) :=
  PseudoMetricSpace.dist_ofPreNNDist_le (birkhoffKakutaniLeftPreNNDist V)
    (birkhoffKakutaniLeftPreNNDist_self fun n ↦ mem_of_mem_nhds (hV.mem n))
    (birkhoffKakutaniLeftPreNNDist_comm hsymm) x y

/-- Lower dyadic bound for `leftInvariantPseudoMetricSpaceOfBasis`:
`(1 / 2) * ρ_L(x, y) ≤ d_L(x, y)`. -/
theorem half_mul_birkhoffKakutaniLeftPreNNDist_le_dist (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (V : ℕ → Set G)
    (hV : (𝓝 (1 : G)).HasAntitoneBasis V) (hsymm : ∀ n, (V n)⁻¹ = V n)
    (hcube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) (x y : G) :
    (1 / 2 : ℝ) * (birkhoffKakutaniLeftPreNNDist V x y : ℝ) ≤
      @dist G (leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube).toDist x y := by
  have h : (birkhoffKakutaniLeftPreNNDist V x y : ℝ) ≤
      2 * @dist G (leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube).toDist x y :=
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist (birkhoffKakutaniLeftPreNNDist V)
      (birkhoffKakutaniLeftPreNNDist_self fun n ↦ mem_of_mem_nhds (hV.mem n))
      (birkhoffKakutaniLeftPreNNDist_comm hsymm)
      (birkhoffKakutaniLeftPreNNDist_four_point_le hV.antitone hcube) x y
  rw [one_div]
  exact (inv_mul_le_iff₀ zero_lt_two).2 h

end LeftPreMetric

section MainMetrization

/-- **Birkhoff–Kakutani left-invariant pseudometrization**: every first-countable topological group
`(G, t)` admits a left-invariant `PseudoMetricSpace` structure inducing
`IsTopologicalGroup.leftUniformSpace G` (and hence `t`), built directly from a symmetric cubed
shrinking basis of `𝓝 1`. -/
theorem birkhoffKakutani_firstCountable_leftInvariantPseudoMetric (G : Type*) [Group G]
    [t : TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] :
    ∃ m : PseudoMetricSpace G,
      m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ∧
        m.toUniformSpace.toTopologicalSpace = t ∧
        ∀ x y g : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y := by
  obtain ⟨V, hV, hsymm, hcube⟩ := exists_symm_antitone_basis_nhds_one_cube G
  let m := leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube
  exact ⟨m,
    leftInvariantPseudoMetricSpaceOfBasis_toUniformSpace G V hV hsymm hcube,
    leftInvariantPseudoMetricSpaceOfBasis_toTopologicalSpace G V hV hsymm hcube,
    isLeftInvariantDist_leftInvariantPseudoMetricSpaceOfBasis G V hV hsymm hcube⟩

/-- **Birkhoff–Kakutani left-invariant metrization theorem**: every first-countable `T0Space`
(equivalently Hausdorff) topological group `(G, t)` admits a `MetricSpace` structure whose
uniformity equals `IsTopologicalGroup.leftUniformSpace G`, whose induced topology equals `t`, and
whose distance is left-invariant. -/
theorem birkhoffKakutani_firstCountable_leftInvariantMetric (G : Type*) [Group G]
    [t : TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] [T0Space G] :
    ∃ m : MetricSpace G,
      m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ∧
        m.toUniformSpace.toTopologicalSpace = t ∧
        ∀ x y g : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y := by
  obtain ⟨m₀, hunif, htop, hinv⟩ := birkhoffKakutani_firstCountable_leftInvariantPseudoMetric G
  have _ : @T0Space G m₀.toUniformSpace.toTopologicalSpace := htop ▸ ‹T0Space G›
  let m : MetricSpace G := @MetricSpace.ofT0PseudoMetricSpace G m₀ ‹_›
  exact ⟨m, hunif, htop, hinv⟩

/-- Hausdorff specialization of `birkhoffKakutani_firstCountable_leftInvariantMetric`. -/
theorem birkhoffKakutani_firstCountable_leftInvariantMetric_of_t2 (G : Type*) [Group G]
    [t : TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] [T2Space G] :
    ∃ m : MetricSpace G,
      m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ∧
        m.toUniformSpace.toTopologicalSpace = t ∧
        ∀ x y g : G, @dist G m.toDist (g * x) (g * y) = @dist G m.toDist x y :=
  birkhoffKakutani_firstCountable_leftInvariantMetric G

/-- **Birkhoff–Kakutani metrizability characterization**: a `T0Space` (equivalently Hausdorff)
topological group is first-countable if and only if it is metrizable. -/
theorem birkhoffKakutani_firstCountable_iff_metrizable (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] :
    FirstCountableTopology G ↔ TopologicalSpace.MetrizableSpace G :=
  ⟨fun _ ↦ by
    obtain ⟨m, -, rfl, -⟩ := birkhoffKakutani_firstCountable_leftInvariantMetric G
    let _ : MetricSpace G := m
    exact inferInstance,
   fun _ ↦ inferInstance⟩

/-- Without separation assumptions, a topological group `G` is metrizable if and only if it is
both first-countable and `T0Space` (equivalently Hausdorff). -/
theorem metrizableSpace_iff_firstCountable_and_t0 (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    TopologicalSpace.MetrizableSpace G ↔ FirstCountableTopology G ∧ T0Space G :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
   fun ⟨hfc, ht0⟩ ↦ have _ := ht0; (birkhoffKakutani_firstCountable_iff_metrizable G).mp hfc⟩

/-- Five-way equivalence of left-invariant Birkhoff–Kakutani metrizability conditions for a
`T0Space` topological group `(G, t)`. -/
theorem birkhoffKakutani_leftInvariant_tfae (G : Type*) [Group G] [t : TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] :
    List.TFAE
      [FirstCountableTopology G,
       (𝓝 (1 : G)).IsCountablyGenerated,
       TopologicalSpace.MetrizableSpace G,
       ∃ m : MetricSpace G,
         m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ∧
           IsLeftInvariantDist (@dist G m.toDist),
       ∃ m : MetricSpace G,
         m.toUniformSpace.toTopologicalSpace = t ∧
           IsLeftInvariantDist (@dist G m.toDist)] := by
  tfae_have 1 → 2 := fun h ↦ h.nhds_generated_countable 1
  tfae_have 2 → 1 := fun h ↦ ⟨fun x ↦ by
    rw [← map_mul_left_nhds_one x]
    exact Filter.map.isCountablyGenerated _ _⟩
  tfae_have 1 ↔ 3 := birkhoffKakutani_firstCountable_iff_metrizable G
  tfae_have 1 → 4 := fun _ ↦
    let ⟨m, hunif, _, hinv⟩ := birkhoffKakutani_firstCountable_leftInvariantMetric G
    ⟨m, hunif, hinv⟩
  tfae_have 4 → 1 := fun ⟨m, hunif, _⟩ ↦ by
    have hcg : (𝓤[m.toUniformSpace]).IsCountablyGenerated := by
      let _ : MetricSpace G := m
      exact inferInstance
    exact @UniformSpace.firstCountableTopology G (IsTopologicalGroup.leftUniformSpace G)
      (hunif ▸ hcg)
  tfae_have 4 ↔ 5 := exists_congr fun m ↦ and_congr_left fun hd ↦
    metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m hd
  tfae_finish

end MainMetrization

section Examples

/-- Positive example: `Multiplicative ℝ` is a nontrivial first-countable Hausdorff topological
group admitting a compatible left-invariant metric. -/
theorem exists_leftInvariant_metricSpace_multiplicative_real :
    Nontrivial (Multiplicative ℝ) ∧
      IsTopologicalGroup (Multiplicative ℝ) ∧
      FirstCountableTopology (Multiplicative ℝ) ∧
      T2Space (Multiplicative ℝ) ∧
      ∃ m : MetricSpace (Multiplicative ℝ),
        m.toUniformSpace = IsTopologicalGroup.leftUniformSpace (Multiplicative ℝ) ∧
          m.toUniformSpace.toTopologicalSpace =
            (inferInstance : TopologicalSpace (Multiplicative ℝ)) ∧
          ∀ x y g : Multiplicative ℝ, @dist _ m.toDist (g * x) (g * y) = @dist _ m.toDist x y :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    birkhoffKakutani_firstCountable_leftInvariantMetric (Multiplicative ℝ)⟩

/-- Negative example: the uncountable product `ℝ → Multiplicative (ZMod 2)` is a compact Hausdorff
totally disconnected topological group that is not first-countable, not metrizable, and admits no
compatible left-invariant metric. -/
theorem not_metrizableSpace_real_pi_multiplicative_zmod_two :
    CompactSpace (ℝ → Multiplicative (ZMod 2)) ∧
      T2Space (ℝ → Multiplicative (ZMod 2)) ∧
      TotallyDisconnectedSpace (ℝ → Multiplicative (ZMod 2)) ∧
      ¬ FirstCountableTopology (ℝ → Multiplicative (ZMod 2)) ∧
      ¬ TopologicalSpace.MetrizableSpace (ℝ → Multiplicative (ZMod 2)) ∧
      ¬ ∃ m : MetricSpace (ℝ → Multiplicative (ZMod 2)),
          m.toUniformSpace = IsTopologicalGroup.leftUniformSpace (ℝ → Multiplicative (ZMod 2)) ∧
            ∀ x y g : ℝ → Multiplicative (ZMod 2),
              @dist _ m.toDist (g * x) (g * y) = @dist _ m.toDist x y := by
  have hnot_fc : ¬ FirstCountableTopology (ℝ → Multiplicative (ZMod 2)) :=
    TopologicalSpace.not_firstCountableTopology_pi
  have hnot_met : ¬ TopologicalSpace.MetrizableSpace (ℝ → Multiplicative (ZMod 2)) :=
    fun h ↦ hnot_fc ((birkhoffKakutani_firstCountable_iff_metrizable _).mpr h)
  have hnot_left : ¬ ∃ m : MetricSpace (ℝ → Multiplicative (ZMod 2)),
      m.toUniformSpace = IsTopologicalGroup.leftUniformSpace (ℝ → Multiplicative (ZMod 2)) ∧
        ∀ x y g : ℝ → Multiplicative (ZMod 2),
          @dist _ m.toDist (g * x) (g * y) = @dist _ m.toDist x y :=
    fun ⟨m, hunif, _⟩ ↦ hnot_fc <| by
      have hcg : (𝓤[m.toUniformSpace]).IsCountablyGenerated := by
        let _ : MetricSpace (ℝ → Multiplicative (ZMod 2)) := m
        exact inferInstance
      exact @UniformSpace.firstCountableTopology (ℝ → Multiplicative (ZMod 2))
        (IsTopologicalGroup.leftUniformSpace _) (hunif ▸ hcg)
  exact ⟨inferInstance, inferInstance, inferInstance, hnot_fc, hnot_met, hnot_left⟩

/-- Contrast example: `Circle` is a compact connected Hausdorff metrizable group that is not
totally disconnected and whose only open subgroup is `⊤`. -/
theorem circle_connected_metrizable_openSubgroup_eq_top :
    ConnectedSpace Circle ∧ CompactSpace Circle ∧ T2Space Circle ∧
      TopologicalSpace.MetrizableSpace Circle ∧ ¬ TotallyDisconnectedSpace Circle ∧
      ∀ H : OpenSubgroup Circle, H.toSubgroup = ⊤ := by
  have hnot_td : ¬ TotallyDisconnectedSpace Circle := fun htd ↦ by
    have _ : Subsingleton Circle := subsingleton_of_preconnected_totallyDisconnected
    have h1 : (1 : Circle) = -1 := Subsingleton.elim _ _
    have h2 : (1 : ℂ) = -1 := congrArg Subtype.val h1
    norm_num at h2
  exact ⟨inferInstance, inferInstance, inferInstance,
    (birkhoffKakutani_firstCountable_iff_metrizable Circle).mp inferInstance,
    hnot_td, fun H ↦ openSubgroup_eq_top_of_preconnectedSpace H.toSubgroup H.isOpen⟩

/-- Profinite metrizable example: `CantorGroup` is a compact Hausdorff totally disconnected,
locally profinite, infinite, first-countable, and metrizable topological group. -/
theorem cantorGroup_profinite_metrizable :
    CompactSpace CantorGroup ∧
      T2Space CantorGroup ∧
      TotallyDisconnectedSpace CantorGroup ∧
      IsLocallyProfinite CantorGroup ∧
      FirstCountableTopology CantorGroup ∧
      TopologicalSpace.MetrizableSpace CantorGroup ∧
      Infinite CantorGroup := by
  have hnontriv : Nontrivial circleOrderTwoSubgroup :=
    ⟨⟨⟨1, Or.inl rfl⟩, ⟨-1, Or.inr rfl⟩, fun h ↦ by
      have hval : (1 : ℂ) = -1 := congrArg (fun z ↦ (z.1 : ℂ)) h
      norm_num at hval⟩⟩
  have hinf : Infinite CantorGroup := Pi.infinite_of_left
  exact ⟨inferInstance, inferInstance, inferInstance,
    isLocallyProfinite_cantorGroup, inferInstance,
    (birkhoffKakutani_firstCountable_iff_metrizable _).mp inferInstance, hinf⟩

/-- Sharpness of `[T0Space G]`: `Multiplicative (ZMod 2)` with the indiscrete topology `⊤` is a
nontrivial finite first-countable pseudometrizable topological group admitting a compatible
left-invariant pseudometric, yet fails `T0Space` and `MetrizableSpace`. -/
theorem not_t0Space_indiscrete_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Finite (Multiplicative (ZMod 2)) ∧
      @IsTopologicalGroup (Multiplicative (ZMod 2)) ⊤ _ ∧
      @FirstCountableTopology (Multiplicative (ZMod 2)) ⊤ ∧
      @TopologicalSpace.PseudoMetrizableSpace (Multiplicative (ZMod 2)) ⊤ ∧
      (∃ m : PseudoMetricSpace (Multiplicative (ZMod 2)),
        m.toUniformSpace.toTopologicalSpace = ⊤ ∧
          ∀ x y g : Multiplicative (ZMod 2),
            @dist _ m.toDist (g * x) (g * y) = @dist _ m.toDist x y) ∧
      ¬ @T0Space (Multiplicative (ZMod 2)) ⊤ ∧
      ¬ @TopologicalSpace.MetrizableSpace (Multiplicative (ZMod 2)) ⊤ := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊤
  have hgrp : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
    { continuous_mul := continuous_top, continuous_inv := continuous_top }
  have hm : ∃ m : PseudoMetricSpace (Multiplicative (ZMod 2)),
      m.toUniformSpace.toTopologicalSpace = ⊤ ∧
        ∀ x y g : Multiplicative (ZMod 2),
          @dist _ m.toDist (g * x) (g * y) = @dist _ m.toDist x y := by
    obtain ⟨m, -, htop_m, hinv⟩ :=
      birkhoffKakutani_firstCountable_leftInvariantPseudoMetric (Multiplicative (ZMod 2))
    exact ⟨m, htop_m, hinv⟩
  have hpmet : TopologicalSpace.PseudoMetrizableSpace (Multiplicative (ZMod 2)) :=
    pseudoMetrizableSpace_of_firstCountableTopology
  have hnot_t0 : ¬ T0Space (Multiplicative (ZMod 2)) := fun _ ↦ by
    have hinsep : Inseparable (Multiplicative.ofAdd (0 : ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2)) := by
      change 𝓝 (Multiplicative.ofAdd (0 : ZMod 2)) = 𝓝 (Multiplicative.ofAdd (1 : ZMod 2))
      simp [nhds_top]
    exact zero_ne_one (Multiplicative.ofAdd.injective hinsep.eq)
  have hnot_met : ¬ TopologicalSpace.MetrizableSpace (Multiplicative (ZMod 2)) := fun _ ↦
    hnot_t0 inferInstance
  exact ⟨inferInstance, inferInstance, hgrp, inferInstance, hpmet, hm, hnot_t0, hnot_met⟩

/-- The rational subgroup `ℚ ≤ Multiplicative ℝ`. -/
noncomputable def multiplicativeRatSubgroup : Subgroup (Multiplicative ℝ) :=
  AddSubgroup.toSubgroup (Rat.castHom ℝ : ℚ →+ ℝ).range

/-- Membership characterization for `multiplicativeRatSubgroup`. -/
theorem mem_multiplicativeRatSubgroup_iff {x : Multiplicative ℝ} :
    x ∈ multiplicativeRatSubgroup ↔ ∃ q : ℚ, (q : ℝ) = Multiplicative.toAdd x :=
  Iff.rfl

@[simp]
theorem ofAdd_ratCast_mem_multiplicativeRatSubgroup (q : ℚ) :
    Multiplicative.ofAdd (q : ℝ) ∈ multiplicativeRatSubgroup :=
  ⟨q, rfl⟩

/-- `Multiplicative.ofAdd √2` does not belong to `multiplicativeRatSubgroup`. -/
theorem ofAdd_sqrt_two_notMem_multiplicativeRatSubgroup :
    Multiplicative.ofAdd √2 ∉ multiplicativeRatSubgroup := fun hsqrt ↦ by
  obtain ⟨q, hq⟩ := mem_multiplicativeRatSubgroup_iff.mp hsqrt
  exact irrational_sqrt_two ⟨q, hq⟩

/-- `multiplicativeRatSubgroup` is dense in `Multiplicative ℝ`. -/
theorem dense_multiplicativeRatSubgroup :
    Dense (multiplicativeRatSubgroup : Set (Multiplicative ℝ)) := by
  rw [dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true, mem_closure_iff_nhds]
  intro U hU
  let W : Set ℝ := Multiplicative.ofAdd ⁻¹' interior U
  have hW_open : IsOpen W := isOpen_interior.preimage continuous_id
  have hxW : Multiplicative.toAdd x ∈ W :=
    mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hW_open ⟨Multiplicative.toAdd x, hxW⟩
  exact ⟨Multiplicative.ofAdd (q : ℝ), interior_subset hq,
    ofAdd_ratCast_mem_multiplicativeRatSubgroup q⟩

/-- Non-closed subgroup example: `multiplicativeRatSubgroup` in the Hausdorff group
`Multiplicative ℝ` is nontrivial and dense, hence not closed, not discrete, and not locally
compact. -/
theorem multiplicativeRatSubgroup_not_closed_not_locallyCompact :
    Nontrivial multiplicativeRatSubgroup ∧
      ¬ IsClosed (multiplicativeRatSubgroup : Set (Multiplicative ℝ)) ∧
      ¬ DiscreteTopology multiplicativeRatSubgroup ∧
      ¬ LocallyCompactSpace multiplicativeRatSubgroup := by
  have hmem1 : Multiplicative.ofAdd (1 : ℝ) ∈ multiplicativeRatSubgroup := by
    simpa using ofAdd_ratCast_mem_multiplicativeRatSubgroup 1
  have hne1 : (⟨Multiplicative.ofAdd (1 : ℝ), hmem1⟩ : multiplicativeRatSubgroup) ≠ 1 := by
    intro h
    have hval : (1 : ℝ) = 0 := congrArg (fun z : multiplicativeRatSubgroup ↦
      Multiplicative.toAdd (z : Multiplicative ℝ)) h
    norm_num at hval
  have hnontriv : Nontrivial multiplicativeRatSubgroup := ⟨⟨_, 1, hne1⟩⟩
  have hnot_closed : ¬ IsClosed (multiplicativeRatSubgroup : Set (Multiplicative ℝ)) := by
    intro hclosed
    have hsqrt :
        Multiplicative.ofAdd √2 ∈ (multiplicativeRatSubgroup : Set (Multiplicative ℝ)) := by
      rw [← hclosed.closure_eq, dense_multiplicativeRatSubgroup.closure_eq]
      trivial
    exact ofAdd_sqrt_two_notMem_multiplicativeRatSubgroup hsqrt
  have hnot_disc : ¬ DiscreteTopology multiplicativeRatSubgroup :=
    fun _ ↦ hnot_closed Subgroup.isClosed_of_discreteTopology
  have hnot_lc : ¬ LocallyCompactSpace multiplicativeRatSubgroup :=
    fun _ ↦ hnot_closed (locallyCompactSubgroup_isClosed multiplicativeRatSubgroup)
  exact ⟨hnontriv, hnot_closed, hnot_disc, hnot_lc⟩

end Examples

end LeftInvariantMetrization

end PaperLib.Topology.TopologicalGroup
