module

public import PaperLib.Topology.GeneralizedOpen.AOpen
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Basic

/-!
# Semi-Open Subspace Stability, Decompositions, and Semi-Continuous Maps

This module extends the theory of Levine's semi-open sets (`TopologicalSpace.IsSemiOpen`) in
arbitrary topological spaces $X$ and $Y$ with nowhere-dense frontier decompositions, subspace
heredity, connected extensions via derived sets, and semi-continuous maps:

1. **Nowhere dense characterizations and the included boundary**: characterization of
   `IsNowhereDense A` by open neighborhoods containing nonempty disjoint open subsets, nowhere
   denseness of the frontier of any open set, and the included boundary
   `TopologicalSpace.includedBoundary A := A ∩ frontier A`, which is nowhere dense whenever $A$
   is semi-open.
2. **Subspace heredity, decomposition, and connected unions**: stability of semi-openness under
   restriction to an intermediate subspace $A \subseteq Y \subseteq X$
   (`TopologicalSpace.IsSemiOpen.preimage_subtypeVal`), decomposition of a semi-open set as a
   disjoint union of an open set and a nowhere dense set
   (`TopologicalSpace.IsSemiOpen.exists_open_union_nowhereDense`), and sufficiency of
   connectedness with an empty-derived-set boundary
   (`TopologicalSpace.IsSemiOpen.of_open_union_derivedSet_empty`).
3. **Semi-continuous maps and continuity sets**: `TopologicalSpace.IsSemiContinuous f`
   ($f^{-1}(O)$ is semi-open for every open $O \subseteq Y$), pointwise semi-open neighborhood
   and discrete-codomain characterizations, meagreness of the discontinuity locus when $Y$ is
   second-countable (`TopologicalSpace.isMeagre_not_continuousAt_of_isSemiContinuous`), and
   nowhere denseness of the discontinuity locus when $Y$ is finite
   (`TopologicalSpace.isNowhereDense_not_continuousAt_of_isSemiContinuous_finite`).

## Main declarations

- `TopologicalSpace.isNowhereDense_iff_forall_open_exists_nonempty_disjoint`,
  `TopologicalSpace.isNowhereDense_frontier_of_isOpen`: open-subset characterization of nowhere
  dense sets and nowhere denseness of open frontiers.
- `TopologicalSpace.includedBoundary`, `TopologicalSpace.includedBoundary_def`,
  `TopologicalSpace.mem_includedBoundary`, `TopologicalSpace.includedBoundary_subset`,
  `TopologicalSpace.includedBoundary_subset_frontier`,
  `TopologicalSpace.isNowhereDense_includedBoundary_of_isSemiOpen`: the included boundary of a
  subset and its nowhere denseness for semi-open sets.
- `TopologicalSpace.IsSemiOpen.preimage_subtypeVal`,
  `TopologicalSpace.IsSemiOpen.eq_interior_union_includedBoundary`,
  `TopologicalSpace.IsSemiOpen.exists_open_union_nowhereDense`,
  `TopologicalSpace.IsSemiOpen.of_open_union_derivedSet_empty`: subspace inheritance,
  nowhere-dense decomposition, and connected union criterion for semi-open sets.
- `TopologicalSpace.IsSemiContinuous`, `TopologicalSpace.isSemiContinuous_def`,
  `TopologicalSpace.isSemiContinuous_iff`, `Continuous.isSemiContinuous`,
  `TopologicalSpace.isSemiContinuous_iff_exists_isSemiOpen_image_subset`,
  `TopologicalSpace.isSemiContinuous_iff_forall_mem_isSemiOpen_preimage_singleton`:
  semi-continuity and its neighborhood and discrete characterizations.
- `TopologicalSpace.isMeagre_not_continuousAt_of_isSemiContinuous`,
  `TopologicalSpace.isNowhereDense_not_continuousAt_of_isSemiContinuous_finite`: smallness of
  the discontinuity locus of a semi-continuous map.
-/

public section

namespace TopologicalSpace

open Set

section NowhereDenseAndIncludedBoundary

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is nowhere dense if and only if every nonempty open subset
$U \subseteq X$ contains a nonempty open subset $V \subseteq U$ disjoint from $A$. -/
theorem isNowhereDense_iff_forall_open_exists_nonempty_disjoint {A : Set X} :
    IsNowhereDense A ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ Disjoint V A := by
  constructor
  · intro hA U hU hUne
    refine ⟨U \ closure A, sdiff_subset, hU.sdiff isClosed_closure, ?_,
      disjoint_sdiff_left.mono_right subset_closure⟩
    by_contra hV
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hV
    have hsub : U ⊆ interior (closure A) := interior_maximal hV hU
    rw [hA, subset_empty_iff] at hsub
    exact hUne.ne_empty hsub
  · intro h
    by_contra hA
    have hne : (interior (closure A)).Nonempty := nonempty_iff_ne_empty.mpr hA
    obtain ⟨V, hVU, hVo, ⟨x, hxV⟩, hdisj⟩ := h (interior (closure A)) isOpen_interior hne
    obtain ⟨y, hyV, hyA⟩ := mem_closure_iff.mp (interior_subset (hVU hxV)) V hVo hxV
    exact hdisj.notMem_of_mem_left hyV hyA

/-- The frontier of any open subset $O \subseteq X$ is nowhere dense. -/
theorem isNowhereDense_frontier_of_isOpen {O : Set X} (hO : IsOpen O) :
    IsNowhereDense (frontier O) := by
  rw [isClosed_frontier.isNowhereDense_iff, hO.frontier_eq, eq_empty_iff_forall_notMem]
  intro x hx
  have hxcl : x ∈ closure O := (interior_subset hx).1
  obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.mp hxcl _ isOpen_interior hx
  exact (interior_subset hyU).2 hyO

/-- The **included boundary** of a subset $A \subseteq X$ is the portion of its topological
frontier belonging to $A$, namely $A \cap \mathrm{Fr}(A)$. -/
def includedBoundary (A : Set X) : Set X :=
  A ∩ frontier A

/-- Explicit equational unfolding of `TopologicalSpace.includedBoundary`. -/
lemma includedBoundary_def (A : Set X) :
    includedBoundary A = A ∩ frontier A := by
  rfl

/-- Pointwise membership characterization of `TopologicalSpace.includedBoundary`. -/
@[simp, grind =]
lemma mem_includedBoundary {A : Set X} {x : X} :
    x ∈ includedBoundary A ↔ x ∈ A ∧ x ∈ frontier A := by
  rfl

/-- The included boundary of $A$ is a subset of $A$. -/
theorem includedBoundary_subset {A : Set X} : includedBoundary A ⊆ A :=
  inter_subset_left

/-- The included boundary of $A$ is a subset of $\mathrm{Fr}(A)$. -/
theorem includedBoundary_subset_frontier {A : Set X} : includedBoundary A ⊆ frontier A :=
  inter_subset_right

/-- For every semi-open subset $A \subseteq X$, its included boundary $A \cap \mathrm{Fr}(A)$ is
nowhere dense. -/
theorem isNowhereDense_includedBoundary_of_isSemiOpen {A : Set X} (hA : IsSemiOpen A) :
    IsNowhereDense (includedBoundary A) := by
  refine (isNowhereDense_frontier_of_isOpen (isOpen_interior (s := A))).mono fun x hx ↦ ?_
  rw [mem_includedBoundary] at hx
  rw [isOpen_interior.frontier_eq]
  exact ⟨hA hx.1, hx.2.2⟩

end NowhereDenseAndIncludedBoundary

section SemiOpenStructure

variable {X : Type*} [TopologicalSpace X]

/-- If $A \subseteq Y \subseteq X$ and $A$ is semi-open in $X$, then $A$ is semi-open in the
subspace $Y$. -/
theorem IsSemiOpen.preimage_subtypeVal {A Y : Set X} (hAY : A ⊆ Y) (hA : IsSemiOpen A) :
    IsSemiOpen ((↑) ⁻¹' A : Set Y) := by
  rw [isSemiOpen_iff]
  intro y hy
  rw [mem_closure_iff]
  intro V hVo hyV
  rw [isOpen_induced_iff] at hVo
  obtain ⟨U, hUo, rfl⟩ := hVo
  have hycl : (y : X) ∈ closure (interior A) := hA hy
  obtain ⟨z, hzU, hziA⟩ := mem_closure_iff.mp hycl U hUo hyV
  have hzY : z ∈ Y := hAY (interior_subset hziA)
  refine ⟨⟨z, hzY⟩, hzU, ?_⟩
  have hWsub : ((↑) ⁻¹' (U ∩ interior A) : Set Y) ⊆ interior ((↑) ⁻¹' A : Set Y) :=
    interior_maximal (fun _ hw ↦ interior_subset (s := A) hw.2)
      ((hUo.inter isOpen_interior).preimage continuous_subtype_val)
  exact hWsub ⟨hzU, hziA⟩

/-- Every semi-open subset $A \subseteq X$ is the union of its interior and its included
boundary. -/
theorem IsSemiOpen.eq_interior_union_includedBoundary {A : Set X} (hA : IsSemiOpen A) :
    A = interior A ∪ includedBoundary A := by
  refine Subset.antisymm (fun x hx ↦ ?_) (union_subset interior_subset includedBoundary_subset)
  by_cases hxi : x ∈ interior A
  · exact Or.inl hxi
  · exact Or.inr (mem_includedBoundary.mpr ⟨hx, closure_mono interior_subset (hA hx), hxi⟩)

/-- Every semi-open subset $A \subseteq X$ is the disjoint union of an open set and a nowhere
dense set. -/
theorem IsSemiOpen.exists_open_union_nowhereDense {A : Set X} (hA : IsSemiOpen A) :
    ∃ O B : Set X, IsOpen O ∧ Disjoint O B ∧ IsNowhereDense B ∧ A = O ∪ B :=
  ⟨interior A, includedBoundary A, isOpen_interior,
    disjoint_interior_frontier.mono_right includedBoundary_subset_frontier,
    isNowhereDense_includedBoundary_of_isSemiOpen hA,
    hA.eq_interior_union_includedBoundary⟩

/-- If $O \subseteq X$ is nonempty and open, $O \cup B$ is connected, and $B$ has empty derived
set, then $O \cup B$ is semi-open. -/
theorem IsSemiOpen.of_open_union_derivedSet_empty {O B : Set X} (hOne : O.Nonempty)
    (hOo : IsOpen O) (hconn : IsConnected (O ∪ B)) (hBd : derivedSet B = ∅) :
    IsSemiOpen (O ∪ B) := by
  have hBclosed : IsClosed B :=
    (isClosed_iff_derivedSet_subset B).mpr (by rw [hBd]; exact empty_subset B)
  let K : Set X := B \ closure O
  have hKclosed : IsClosed K := by
    refine isClosed_of_closure_subset fun z hz ↦ ?_
    have hzB : z ∈ B := hBclosed.closure_subset (closure_mono sdiff_subset hz)
    refine ⟨hzB, fun hzO ↦ ?_⟩
    have hnotacc : ¬ AccPt z (Filter.principal B) := by
      rw [← mem_derivedSet, hBd]
      exact id
    rw [accPt_iff_nhds] at hnotacc
    push Not at hnotacc
    obtain ⟨U, hU, hUsub⟩ := hnotacc
    obtain ⟨y, hyU, hyK⟩ := mem_closure_iff_nhds.mp hz U hU
    have hyz : y = z := hUsub y ⟨hyU, hyK.1⟩
    exact hyK.2 (hyz ▸ hzO)
  have hdisj : Disjoint (closure O) K := disjoint_sdiff_self_right
  have hsub : O ∪ B ⊆ closure O ∪ K := by
    intro x hx
    rcases hx with hxO | hxB
    · exact Or.inl (subset_closure hxO)
    · by_cases hxcl : x ∈ closure O
      · exact Or.inl hxcl
      · exact Or.inr ⟨hxB, hxcl⟩
  have hneO : ((O ∪ B) ∩ closure O).Nonempty := by
    obtain ⟨x, hxO⟩ := hOne
    exact ⟨x, Or.inl hxO, subset_closure hxO⟩
  have hKempty : K = ∅ := by
    by_contra hKne
    obtain ⟨x, hxK⟩ := nonempty_iff_ne_empty.mpr hKne
    have hneK : ((O ∪ B) ∩ K).Nonempty := ⟨x, Or.inr hxK.1, hxK⟩
    obtain ⟨y, -, hyO, hyK⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected
      (closure O) K isClosed_closure hKclosed hsub hneO hneK
    exact hdisj.notMem_of_mem_left hyO hyK
  have hBsub : B ⊆ closure O := sdiff_eq_empty.mp hKempty
  have hOBsub : O ∪ B ⊆ closure O := union_subset subset_closure hBsub
  exact hOBsub.trans (closure_mono (interior_maximal subset_union_left hOo))

end SemiOpenStructure

section SemiContinuous

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $f \colon X \to Y$ between topological spaces is **semi-continuous** if the preimage
$f^{-1}(O)$ of every open subset $O \subseteq Y$ is semi-open in $X$. -/
def IsSemiContinuous (f : X → Y) : Prop :=
  ∀ O : Set Y, IsOpen O → IsSemiOpen (f ⁻¹' O)

/-- Explicit equational unfolding of `TopologicalSpace.IsSemiContinuous`. -/
lemma isSemiContinuous_def (f : X → Y) :
    IsSemiContinuous f = (∀ O : Set Y, IsOpen O → IsSemiOpen (f ⁻¹' O)) := by
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsSemiContinuous`. -/
@[simp, grind =]
lemma isSemiContinuous_iff {f : X → Y} :
    IsSemiContinuous f ↔ ∀ O : Set Y, IsOpen O → IsSemiOpen (f ⁻¹' O) := by
  rfl

/-- Every continuous map between topological spaces is semi-continuous. -/
theorem _root_.Continuous.isSemiContinuous {f : X → Y} (hf : Continuous f) :
    IsSemiContinuous f :=
  isSemiContinuous_iff.mpr fun _ hO ↦ (hO.preimage hf).isSemiOpen

/-- A map $f \colon X \to Y$ is semi-continuous if and only if for every $p \in X$ and every open
neighborhood $O \subseteq Y$ of $f(p)$, there exists a semi-open set $A \subseteq X$ with
$p \in A$ and $f(A) \subseteq O$. -/
theorem isSemiContinuous_iff_exists_isSemiOpen_image_subset {f : X → Y} :
    IsSemiContinuous f ↔
      ∀ p : X, ∀ O : Set Y, IsOpen O → f p ∈ O →
        ∃ A : Set X, IsSemiOpen A ∧ p ∈ A ∧ f '' A ⊆ O := by
  rw [isSemiContinuous_iff]
  refine ⟨fun hf _ O hO hpO ↦ ⟨f ⁻¹' O, hf O hO, hpO, image_preimage_subset f O⟩, fun h O hO ↦ ?_⟩
  have heq : f ⁻¹' O = ⋃₀ {A : Set X | IsSemiOpen A ∧ A ⊆ f ⁻¹' O} := by
    refine Subset.antisymm (fun p hp ↦ ?_) (sUnion_subset fun _ hA ↦ hA.2)
    obtain ⟨A, hA, hpA, hAO⟩ := h p O hO hp
    exact ⟨A, ⟨hA, image_subset_iff.mp hAO⟩, hpA⟩
  rw [heq]
  exact IsSemiOpen.sUnion fun _ hA ↦ hA.1

/-- When $Y$ has the discrete topology, $f \colon X \to Y$ is semi-continuous if and only if
every point $p \in X$ lies in a semi-open set on which $f$ takes the constant value $f(p)$. -/
theorem isSemiContinuous_iff_forall_mem_isSemiOpen_preimage_singleton [DiscreteTopology Y]
    {f : X → Y} :
    IsSemiContinuous f ↔ ∀ p : X, ∃ A : Set X, IsSemiOpen A ∧ p ∈ A ∧ f '' A ⊆ {f p} := by
  rw [isSemiContinuous_iff_exists_isSemiOpen_image_subset]
  refine ⟨fun h p ↦ h p {f p} (isOpen_discrete {f p}) (mem_singleton (f p)),
    fun h p O _ hpO ↦ ?_⟩
  obtain ⟨A, hA, hpA, hAp⟩ := h p
  exact ⟨A, hA, hpA, hAp.trans (singleton_subset_iff.mpr hpO)⟩

private lemma not_continuousAt_subset_biUnion_includedBoundary {f : X → Y} {B : Set (Set Y)}
    (hB : IsTopologicalBasis B) :
    {x : X | ¬ ContinuousAt f x} ⊆ ⋃ O ∈ B, includedBoundary (f ⁻¹' O) := by
  intro x hx
  rw [mem_ofPred_eq, continuousAt_def] at hx
  push Not at hx
  obtain ⟨U, hU, hfU⟩ := hx
  obtain ⟨O, hOB, hxO, hOU⟩ := hB.mem_nhds_iff.mp hU
  refine mem_iUnion₂.mpr ⟨O, hOB, mem_includedBoundary.mpr ⟨hxO, subset_closure hxO, ?_⟩⟩
  intro hxi
  exact hfU (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hxi) (preimage_mono hOU))

/-- If $f \colon X \to Y$ is semi-continuous and $Y$ is second-countable, then the set of
points at which $f$ fails to be continuous is meagre in $X$. -/
theorem isMeagre_not_continuousAt_of_isSemiContinuous [SecondCountableTopology Y] {f : X → Y}
    (hf : IsSemiContinuous f) :
    IsMeagre {x : X | ¬ ContinuousAt f x} := by
  have hsub :=
    not_continuousAt_subset_biUnion_includedBoundary (f := f) (isBasis_countableBasis Y)
  have hm : IsMeagre (⋃ O ∈ countableBasis Y, includedBoundary (f ⁻¹' O)) :=
    isMeagre_biUnion (countable_countableBasis Y) fun O hO ↦
      (isNowhereDense_includedBoundary_of_isSemiOpen
        (isSemiContinuous_iff.mp hf O (isOpen_of_mem_countableBasis hO))).isMeagre
  exact hm.mono hsub

/-- If $f \colon X \to Y$ is semi-continuous and $Y$ is finite, then the set of points at which
$f$ fails to be continuous is nowhere dense in $X$. -/
theorem isNowhereDense_not_continuousAt_of_isSemiContinuous_finite [Finite Y] {f : X → Y}
    (hf : IsSemiContinuous f) :
    IsNowhereDense {x : X | ¬ ContinuousAt f x} := by
  have hsub : {x : X | ¬ ContinuousAt f x} ⊆
      ⋃ O : {O : Set Y // IsOpen O}, includedBoundary (f ⁻¹' O.1) := by
    intro x hx
    obtain ⟨O, hO, hxO⟩ := mem_iUnion₂.mp
      (not_continuousAt_subset_biUnion_includedBoundary isTopologicalBasis_opens hx)
    exact mem_iUnion.mpr ⟨⟨O, hO⟩, hxO⟩
  have hnd : IsNowhereDense (⋃ O : {O : Set Y // IsOpen O}, includedBoundary (f ⁻¹' O.1)) :=
    IsNowhereDense.iUnion fun O ↦
      isNowhereDense_includedBoundary_of_isSemiOpen (isSemiContinuous_iff.mp hf O.1 O.2)
  exact hnd.mono hsub

end SemiContinuous

end TopologicalSpace
