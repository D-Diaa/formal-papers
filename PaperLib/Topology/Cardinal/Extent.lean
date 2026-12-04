/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Cardinal.Spread
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.ContinuousMap.FunctionallyCountable
public import PaperLib.Topology.SelectionPrinciples.SetStarCovering

/-!
# Topological Extent and the Alexandrov Duplicate

This module develops the topological *extent* $e(X)$ (`TopologicalSpace.topologicalExtent`) and the
*Alexandrov duplicate* $A(X)$ (`TopologicalSpace.AlexandrovDuplicate`) of a topological space $X$,
establishing the fundamental connection between countable extent of $X$ and set star-Lindelöfness
of $A(X)$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `TopologicalSpace.topologicalExtent`: the topological extent $e(X)$, defined as the supremum of
  the cardinalities of closed discrete subspaces of $X$.
* `TopologicalSpace.AlexandrovDuplicate`, `TopologicalSpace.AlexandrovDuplicate.inl`,
  `TopologicalSpace.AlexandrovDuplicate.inr`, `TopologicalSpace.AlexandrovDuplicate.proj`,
  `TopologicalSpace.instTopologicalSpaceAlexandrovDuplicate`: the Alexandrov duplicate
  $A(X) = X \times \{0, 1\}$ with isolated second copy and canonical projection $\pi : A(X) \to X$.

## Main results

* `TopologicalSpace.topologicalExtent_le_iff`, `TopologicalSpace.topologicalExtent_eq_zero_iff`,
  `TopologicalSpace.topologicalExtent_le_topologicalSpread`,
  `TopologicalSpace.topologicalExtent_le_cardinalMk`,
  `TopologicalSpace.topologicalExtent_eq_card_of_discreteTopology`: threshold characterization,
  empty-space and discrete-space formulas, and the bounds $e(X) \le s(X)$ and $e(X) \le \#X$.
* `Topology.IsClosedEmbedding.topologicalExtent_le`, `IsClosed.topologicalExtent_subtype_le`,
  `Homeomorph.topologicalExtent_eq`: monotonicity under closed embeddings and homeomorphism
  invariance.
* `TopologicalSpace.topologicalExtent_le_aleph0_iff_hasCountableExtent`,
  `TopologicalSpace.topologicalExtent_lt_aleph_one_iff_hasCountableExtent`,
  `TopologicalSpace.HasCountableExtent.of_countablyCompactSpace`,
  `TopologicalSpace.topologicalExtent_lt_aleph_one_of_countablyCompactSpace`: equivalences
  $e(X) \le \aleph_0 \iff e(X) < \aleph_1 \iff \mathrm{HasCountableExtent}(X)$ and the countable
  extent bound for countably compact spaces.
* `TopologicalSpace.isOpen_alexandrovDuplicate_iff`,
  `TopologicalSpace.isClopen_image_inr_of_isClosed_discrete`, `TopologicalSpace.continuous_proj`,
  `TopologicalSpace.isClosedMap_proj`, `TopologicalSpace.t1Space_alexandrovDuplicate`,
  `TopologicalSpace.t2Space_alexandrovDuplicate`,
  `TopologicalSpace.countablyCompactSpace_alexandrovDuplicate`: open-set characterization,
  clopenness of $D \times \{1\}$ for closed discrete $D \subseteq X$, closed continuous projection,
  and preservation of $T_1$, $T_2$, and countable compactness.
* `TopologicalSpace.hasCountableExtent_of_isSetStarLindelofSpace_alexandrovDuplicate`,
  `TopologicalSpace.topologicalExtent_lt_aleph_one_of_isSetStarLindelofSpace_alexandrovDuplicate`,
  `TopologicalSpace.hasCountableExtent_of_isSetStronglyStarLindelofSpace_alexandrovDuplicate`,
  `TopologicalSpace.isSetStarLindelofSpace_of_alexandrovDuplicate`,
  `TopologicalSpace.isSetStronglyStarLindelofSpace_of_alexandrovDuplicate`: set star-Lindelöfness
  of $A(X)$ forces $e(X) < \aleph_1$ and projects onto $X$, with sharpness witnesses on discrete
  $\mathbb{R}$ and the first uncountable ordinal $\Omega_0$.

## References

* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989, ISBN 3-88538-006-4.
* R. Hodel, *Cardinal Functions I*, in *Handbook of Set-Theoretic Topology*, North-Holland, 1984,
  pp. 1–61, `doi:10.1016/b978-0-444-86580-9.50004-5`.
* I. Juhász, *Cardinal Functions in Topology, Ten Years Later*, Mathematical Centre Tracts 123,
  Mathematisch Centrum, Amsterdam, 1980.
* J. E. Vaughan, *Countably Compact and Sequentially Compact Spaces*, in *Handbook of
  Set-Theoretic Topology*, North-Holland, 1984, pp. 569–602,
  `doi:10.1016/b978-0-444-86580-9.50015-x`.

## Tags

topological extent, Alexandrov duplicate, closed discrete subspace, countable extent,
set star-Lindelöf
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

open PaperLib.TopologicalSpace

/-! ### Topological extent -/

section Extent

open Cardinal

universe u

/-- The *topological extent* $e(X)$ of a topological space $X$ is the supremum of the
cardinalities of closed discrete subspaces of $X$. -/
@[expose] noncomputable def topologicalExtent (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {#D | (D : Set X) (_ : IsClosed D) (_ : DiscreteTopology ↥D)}

/-- Definitional unfolding of `TopologicalSpace.topologicalExtent`. -/
lemma topologicalExtent_def (X : Type u) [TopologicalSpace X] :
    topologicalExtent X = sSup {#D | (D : Set X) (_ : IsClosed D) (_ : DiscreteTopology ↥D)} :=
  rfl

/-- For any topological space $X$, the defining set of cardinalities of closed discrete subspaces
for `TopologicalSpace.topologicalExtent` is bounded below. -/
theorem bddBelow_topologicalExtent_set (X : Type u) [TopologicalSpace X] :
    BddBelow {#D | (D : Set X) (_ : IsClosed D) (_ : DiscreteTopology ↥D)} :=
  OrderBot.bddBelow _

/-- For any topological space $X$, the defining set of cardinalities of closed discrete subspaces
for `TopologicalSpace.topologicalExtent` is bounded above by $\#X$. -/
theorem bddAbove_topologicalExtent_set (X : Type u) [TopologicalSpace X] :
    BddAbove {#D | (D : Set X) (_ : IsClosed D) (_ : DiscreteTopology ↥D)} := by
  refine ⟨#X, ?_⟩
  rintro κ ⟨D, -, -, rfl⟩
  exact mk_set_le D

/-- For any topological space $X$, the defining set of cardinalities of closed discrete subspaces
for `TopologicalSpace.topologicalExtent` is nonempty (witnessed by $\emptyset$). -/
theorem nonempty_topologicalExtent_set (X : Type u) [TopologicalSpace X] :
    {#D | (D : Set X) (_ : IsClosed D) (_ : DiscreteTopology ↥D)}.Nonempty :=
  ⟨#(∅ : Set X), ∅, isClosed_empty, inferInstance, rfl⟩

/-- In a topological space $X$, every closed discrete subspace $D \subseteq X$ satisfies
$\#D \le e(X)$. -/
theorem card_le_topologicalExtent_of_isClosed_discreteTopology {X : Type u} [TopologicalSpace X]
    {D : Set X} (hD_closed : IsClosed D) (hD_disc : DiscreteTopology ↥D) :
    #D ≤ topologicalExtent X :=
  le_csSup (bddAbove_topologicalExtent_set X) ⟨D, hD_closed, hD_disc, rfl⟩

/-- Threshold characterization of `TopologicalSpace.topologicalExtent`: for a topological space $X$
and cardinal $\kappa$, $e(X) \le \kappa$ if and only if every closed discrete subspace
$D \subseteq X$ has cardinality at most $\kappa$. -/
theorem topologicalExtent_le_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    topologicalExtent X ≤ κ ↔ ∀ D : Set X, IsClosed D → DiscreteTopology ↥D → #D ≤ κ := by
  rw [topologicalExtent_def, csSup_le_iff (bddAbove_topologicalExtent_set X)
    (nonempty_topologicalExtent_set X)]
  exact ⟨fun h D hDc hDd ↦ h #D ⟨D, hDc, hDd, rfl⟩,
    by rintro h c ⟨D, hDc, hDd, rfl⟩; exact h D hDc hDd⟩

/-- In an empty topological space $X$, the extent $e(X)$ is $0$. -/
@[simp, grind =]
theorem topologicalExtent_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    topologicalExtent X = 0 := by
  refine nonpos_iff_eq_zero.mp (topologicalExtent_le_iff.mpr ?_)
  rintro D - -
  rw [Set.eq_empty_of_isEmpty D]
  simp

/-- For a $T_1$ topological space $X$, the extent $e(X)$ equals $0$ if and only if $X$ is
empty. -/
@[simp, grind =]
theorem topologicalExtent_eq_zero_iff (X : Type u) [TopologicalSpace X] [T1Space X] :
    topologicalExtent X = 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun hE ↦ @topologicalExtent_of_isEmpty X _ hE⟩
  have h1 : (1 : Cardinal.{u}) ≤ 0 := by
    simpa using (card_le_topologicalExtent_of_isClosed_discreteTopology (D := ({x} : Set X))
      isClosed_singleton inferInstance).trans_eq h
  exact not_le_of_gt zero_lt_one h1

/-- For any topological space $X$, the extent is at most the spread: $e(X) \le s(X)$. -/
theorem topologicalExtent_le_topologicalSpread (X : Type u) [TopologicalSpace X] :
    topologicalExtent X ≤ topologicalSpread X :=
  topologicalExtent_le_iff.mpr fun _ _ hDd ↦ card_le_topologicalSpread_of_discreteTopology hDd

/-- For any topological space $X$, the extent is at most the cardinality of $X$: $e(X) \le \#X$. -/
theorem topologicalExtent_le_cardinalMk (X : Type u) [TopologicalSpace X] :
    topologicalExtent X ≤ #X :=
  topologicalExtent_le_iff.mpr fun D _ _ ↦ mk_set_le D

/-- Monotonicity of `TopologicalSpace.topologicalExtent` under closed topological embeddings: if
$f : X \to Y$ is a closed embedding between spaces in the same universe, $e(X) \le e(Y)$. -/
theorem _root_.Topology.IsClosedEmbedding.topologicalExtent_le {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsClosedEmbedding f) :
    topologicalExtent X ≤ topologicalExtent Y := by
  rw [topologicalExtent_le_iff]
  intro D hDc hDd
  have hclosed : IsClosed (f '' D) := hf.isClosedMap D hDc
  have hemb : IsEmbedding (fun x : ↥D ↦ f x.1) := hf.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : Set.range (fun x : ↥D ↦ f x.1) = f '' D := by ext y; simp
  let hhomeo : ↥D ≃ₜ ↥(f '' D) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hdisc : DiscreteTopology ↥(f '' D) := hhomeo.discreteTopology_iff.mp hDd
  rw [Cardinal.mk_congr hhomeo.toEquiv]
  exact card_le_topologicalExtent_of_isClosed_discreteTopology hclosed hdisc

/-- Homeomorphic topological spaces in the same universe have equal topological extent. -/
theorem _root_.Homeomorph.topologicalExtent_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : topologicalExtent X = topologicalExtent Y :=
  le_antisymm e.isClosedEmbedding.topologicalExtent_le e.symm.isClosedEmbedding.topologicalExtent_le

/-- Closed-subspace monotonicity of extent: for any closed subset $F \subseteq X$,
$e(F) \le e(X)$. -/
theorem _root_.IsClosed.topologicalExtent_subtype_le {X : Type u} [TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) : topologicalExtent ↥F ≤ topologicalExtent X :=
  hF.isClosedEmbedding_subtypeVal.topologicalExtent_le

/-- The extent of a discrete topological space $X$ equals its cardinality $\#X$. -/
theorem topologicalExtent_eq_card_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : topologicalExtent X = #X := by
  refine le_antisymm (topologicalExtent_le_cardinalMk X) ?_
  simpa using card_le_topologicalExtent_of_isClosed_discreteTopology (D := (Set.univ : Set X))
    isClosed_univ inferInstance

/-- A topological space $X$ satisfies $e(X) \le \aleph_0$ if and only if $X$ has countable extent
(`TopologicalSpace.HasCountableExtent`). -/
theorem topologicalExtent_le_aleph0_iff_hasCountableExtent (X : Type u) [TopologicalSpace X] :
    topologicalExtent X ≤ Cardinal.aleph0 ↔ HasCountableExtent X := by
  rw [topologicalExtent_le_iff, hasCountableExtent_iff]
  refine forall_congr' fun D ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact Cardinal.mk_le_aleph0_iff.trans Set.countable_coe_iff

/-- If $X$ has countable extent, then $e(X) \le \aleph_0$. -/
theorem HasCountableExtent.topologicalExtent_le_aleph0 {X : Type u} [TopologicalSpace X]
    (hX : HasCountableExtent X) : topologicalExtent X ≤ Cardinal.aleph0 :=
  (topologicalExtent_le_aleph0_iff_hasCountableExtent X).mpr hX

/-- A topological space $X$ satisfies $e(X) < \aleph_1$ if and only if $X$ has countable extent
(`TopologicalSpace.HasCountableExtent`). -/
theorem topologicalExtent_lt_aleph_one_iff_hasCountableExtent (X : Type u) [TopologicalSpace X] :
    topologicalExtent X < Cardinal.aleph 1 ↔ HasCountableExtent X := by
  rw [← Cardinal.succ_aleph0, Order.lt_succ_iff,
    topologicalExtent_le_aleph0_iff_hasCountableExtent]

/-- If $X$ has countable extent, then $e(X) < \aleph_1$. -/
theorem HasCountableExtent.topologicalExtent_lt_aleph_one {X : Type u} [TopologicalSpace X]
    (hX : HasCountableExtent X) : topologicalExtent X < Cardinal.aleph 1 :=
  (topologicalExtent_lt_aleph_one_iff_hasCountableExtent X).mpr hX

/-- Every countably compact topological space has countable extent (every closed discrete subspace
is finite, hence countable). -/
theorem HasCountableExtent.of_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [CountablyCompactSpace X] : HasCountableExtent X := by
  intro D hD_closed hD_disc
  by_contra hncnt
  have : Infinite ↥D :=
    not_finite_iff_infinite.mp fun hfin ↦
      hncnt (Set.countable_coe_iff.mpr hfin.to_countable)
  let γ : ℕ ↪ ↥D := Infinite.natEmbedding ↥D
  obtain ⟨a, haD, ha_cl⟩ :=
    isCountablyCompact_iff_seq_clusterPt.mp hD_closed.isCountablyCompact
      (fun n ↦ (γ n).1) (Filter.Eventually.of_forall fun n ↦ (γ n).2)
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({(⟨a, haD⟩ : ↥D)} : Set ↥D))
  have haU : a ∈ U := by
    have hmem : (⟨a, haD⟩ : ↥D) ∈ Subtype.val ⁻¹' U := hUeq ▸ mem_singleton _
    exact hmem
  have hfreq : ∃ᶠ n in atTop, γ n = ⟨a, haD⟩ := by
    refine (Filter.frequently_map.mp
      (clusterPt_iff_frequently.mp ha_cl U (hUo.mem_nhds haU))).mono fun n hn ↦ ?_
    have hmem : γ n ∈ Subtype.val ⁻¹' U := hn
    rw [hUeq, mem_singleton_iff] at hmem
    exact hmem
  have hinf_eq : {n : ℕ | γ n = ⟨a, haD⟩}.Infinite := Nat.frequently_atTop_iff_infinite.mp hfreq
  exact hinf_eq.not_finite ((Set.Subsingleton.finite fun i hi j hj ↦
    γ.injective (hi.trans hj.symm)))

/-- Every countably compact topological space $X$ satisfies $e(X) < \aleph_1$. -/
theorem topologicalExtent_lt_aleph_one_of_countablyCompactSpace (X : Type u) [TopologicalSpace X]
    [CountablyCompactSpace X] : topologicalExtent X < Cardinal.aleph 1 :=
  (HasCountableExtent.of_countablyCompactSpace X).topologicalExtent_lt_aleph_one

end Extent

/-! ### The Alexandrov duplicate -/

section AlexandrovDuplicate

universe u

/-- The *Alexandrov duplicate* $A(X) = X \times \{0, 1\}$ of a topological space $X$, represented
as the disjoint sum $X \oplus X$ with a dedicated topology in which points in the second copy are
isolated and basic neighborhoods of $(x, 0)$ take the form
$(V \times \{0, 1\}) \setminus \{(x, 1)\}$ for open neighborhoods $V$ of $x$ in $X$. -/
@[expose] def AlexandrovDuplicate (X : Type u) : Type u :=
  X ⊕ X

namespace AlexandrovDuplicate

/-- Inclusion of $X$ into the non-isolated copy $X \times \{0\}$ of `AlexandrovDuplicate X`. -/
@[expose] def inl {X : Type u} (x : X) : AlexandrovDuplicate X :=
  Sum.inl x

/-- Inclusion of $X$ into the isolated copy $X \times \{1\}$ of `AlexandrovDuplicate X`. -/
@[expose] def inr {X : Type u} (x : X) : AlexandrovDuplicate X :=
  Sum.inr x

/-- Canonical projection $\pi : A(X) \to X$ collapsing both copies onto $X$. -/
@[expose] def proj {X : Type u} : AlexandrovDuplicate X → X :=
  Sum.elim id id

/-- Definitional unfolding of `TopologicalSpace.AlexandrovDuplicate.inl`. -/
lemma inl_def {X : Type u} : (inl : X → AlexandrovDuplicate X) = Sum.inl :=
  rfl

/-- Definitional unfolding of `TopologicalSpace.AlexandrovDuplicate.inr`. -/
lemma inr_def {X : Type u} : (inr : X → AlexandrovDuplicate X) = Sum.inr :=
  rfl

/-- Definitional unfolding of `TopologicalSpace.AlexandrovDuplicate.proj`. -/
lemma proj_def {X : Type u} : (proj : AlexandrovDuplicate X → X) = Sum.elim id id :=
  rfl

@[simp, grind =]
theorem proj_inl {X : Type u} (x : X) : proj (inl x) = x :=
  rfl

@[simp, grind =]
theorem proj_inr {X : Type u} (x : X) : proj (inr x) = x :=
  rfl

@[simp, grind =]
theorem inl_inj {X : Type u} {x y : X} : inl x = inl y ↔ x = y :=
  ⟨fun h ↦ by cases h; rfl, congrArg inl⟩

@[simp, grind =]
theorem inr_inj {X : Type u} {x y : X} : inr x = inr y ↔ x = y :=
  ⟨fun h ↦ by cases h; rfl, congrArg inr⟩

@[simp]
theorem inl_ne_inr {X : Type u} (x y : X) : inl x ≠ inr y :=
  Sum.inl_ne_inr

@[simp]
theorem inr_ne_inl {X : Type u} (x y : X) : inr x ≠ inl y :=
  Sum.inr_ne_inl

/-- The inclusion `AlexandrovDuplicate.inl` is injective. -/
theorem inl_injective {X : Type u} : Function.Injective (inl : X → AlexandrovDuplicate X) :=
  fun _ _ h ↦ inl_inj.mp h

/-- The inclusion `AlexandrovDuplicate.inr` is injective. -/
theorem inr_injective {X : Type u} : Function.Injective (inr : X → AlexandrovDuplicate X) :=
  fun _ _ h ↦ inr_inj.mp h

/-- Every point of `AlexandrovDuplicate X` belongs either to the first copy `inl` or to the
second copy `inr`. -/
theorem eq_inl_or_inr {X : Type u} (z : AlexandrovDuplicate X) :
    (∃ x : X, z = inl x) ∨ (∃ x : X, z = inr x) := by
  rcases z with x | x
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- Case-analysis eliminator for `TopologicalSpace.AlexandrovDuplicate`. -/
@[expose]
def casesOn {X : Type u} {motive : AlexandrovDuplicate X → Sort*}
    (z : AlexandrovDuplicate X) (inl : ∀ x, motive (inl x)) (inr : ∀ x, motive (inr x)) :
    motive z :=
  Sum.casesOn z inl inr

@[simp, grind =]
theorem casesOn_inl {X : Type u} {motive : AlexandrovDuplicate X → Sort*}
    (x : X) (inl : ∀ x, motive (inl x)) (inr : ∀ x, motive (inr x)) :
    casesOn (AlexandrovDuplicate.inl x) inl inr = inl x :=
  rfl

@[simp, grind =]
theorem casesOn_inr {X : Type u} {motive : AlexandrovDuplicate X → Sort*}
    (x : X) (inl : ∀ x, motive (inl x)) (inr : ∀ x, motive (inr x)) :
    casesOn (AlexandrovDuplicate.inr x) inl inr = inr x :=
  rfl

@[simp]
theorem range_inl_union_range_inr (X : Type u) :
    Set.range (inl : X → AlexandrovDuplicate X) ∪ Set.range inr = Set.univ := by
  ext z
  rcases eq_inl_or_inr (z := z) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp

/-- The ranges of `AlexandrovDuplicate.inl` and `AlexandrovDuplicate.inr` are disjoint. -/
theorem disjoint_range_inl_range_inr (X : Type u) :
    Disjoint (Set.range (inl : X → AlexandrovDuplicate X)) (Set.range inr) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact inr_ne_inl y x hy

@[simp]
theorem compl_range_inl (X : Type u) :
    (Set.range (inl : X → AlexandrovDuplicate X))ᶜ = Set.range inr := by
  ext z
  rcases eq_inl_or_inr (z := z) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp

@[simp]
theorem compl_range_inr (X : Type u) :
    (Set.range (inr : X → AlexandrovDuplicate X))ᶜ = Set.range inl := by
  ext z
  rcases eq_inl_or_inr (z := z) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp

/-- The preimage of a subset $S \subseteq X$ under `AlexandrovDuplicate.proj` is the union of its
images in the two copies. -/
theorem proj_preimage_eq {X : Type u} (S : Set X) :
    proj ⁻¹' S = (inl '' S) ∪ (inr '' S) := by
  ext z
  rcases eq_inl_or_inr (z := z) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp

end AlexandrovDuplicate

/-- The canonical topology on the Alexandrov duplicate $A(X)$: a subset $U \subseteq A(X)$ is open
if and only if every point $(x, 0) \in U$ admits an open neighborhood $V$ of $x$ in $X$ such that
$V \times \{0\} \subseteq U$ and $(V \setminus \{x\}) \times \{1\} \subseteq U$. -/
instance instTopologicalSpaceAlexandrovDuplicate {X : Type u} [TopologicalSpace X] :
    TopologicalSpace (AlexandrovDuplicate X) where
  IsOpen U := ∀ x : X, AlexandrovDuplicate.inl x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, AlexandrovDuplicate.inl y ∈ U ∧ (y ≠ x → AlexandrovDuplicate.inr y ∈ U)
  isOpen_univ x _ :=
    ⟨Set.univ, isOpen_univ, mem_univ x, fun _ _ ↦ ⟨mem_univ _, fun _ ↦ mem_univ _⟩⟩
  isOpen_inter s t hs ht x hx := by
    obtain ⟨V₁, hV₁o, hxV₁, hV₁⟩ := hs x hx.1
    obtain ⟨V₂, hV₂o, hxV₂, hV₂⟩ := ht x hx.2
    exact ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, ⟨hxV₁, hxV₂⟩, fun y hy ↦
      ⟨⟨(hV₁ y hy.1).1, (hV₂ y hy.2).1⟩, fun hyx ↦ ⟨(hV₁ y hy.1).2 hyx, (hV₂ y hy.2).2 hyx⟩⟩⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U, hUS, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨V, hVo, hxV, hV⟩ := hS U hUS x hxU
    exact ⟨V, hVo, hxV, fun y hy ↦
      ⟨mem_sUnion.mpr ⟨U, hUS, (hV y hy).1⟩, fun hyx ↦ mem_sUnion.mpr ⟨U, hUS, (hV y hy).2 hyx⟩⟩⟩

/-- Open-set characterization of the Alexandrov duplicate topology on `AlexandrovDuplicate X`. -/
theorem isOpen_alexandrovDuplicate_iff {X : Type u} [TopologicalSpace X]
    {U : Set (AlexandrovDuplicate X)} :
    IsOpen U ↔ ∀ x : X, AlexandrovDuplicate.inl x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∀ y ∈ V, AlexandrovDuplicate.inl y ∈ U ∧ (y ≠ x → AlexandrovDuplicate.inr y ∈ U) :=
  Iff.rfl

/-- Every point $(x, 1)$ in the second copy of $A(X)$ is isolated. -/
theorem isOpen_singleton_inr {X : Type u} [TopologicalSpace X] (x : X) :
    IsOpen ({AlexandrovDuplicate.inr x} : Set (AlexandrovDuplicate X)) := by
  rw [isOpen_alexandrovDuplicate_iff]
  intro y hy
  simp at hy

/-- Every subset of the second copy $X \times \{1\}$ is open in $A(X)$. -/
theorem isOpen_image_inr {X : Type u} [TopologicalSpace X] (B : Set X) :
    IsOpen (AlexandrovDuplicate.inr '' B) := by
  rw [isOpen_alexandrovDuplicate_iff]
  intro y hy
  simp at hy

/-- The first copy $X \times \{0\}$ is closed in $A(X)$. -/
theorem isClosed_range_inl {X : Type u} [TopologicalSpace X] :
    IsClosed (Set.range (AlexandrovDuplicate.inl : X → AlexandrovDuplicate X)) := by
  rw [← isOpen_compl_iff, AlexandrovDuplicate.compl_range_inl, isOpen_alexandrovDuplicate_iff]
  intro y hy
  simp at hy

/-- For any closed discrete subset $B \subseteq X$, the image $B \times \{1\}$ is clopen in
$A(X)$. -/
theorem isClopen_image_inr_of_isClosed_discrete {X : Type u} [TopologicalSpace X]
    {B : Set X} (hB_closed : IsClosed B) (hB_disc : DiscreteTopology ↥B) :
    IsClopen (AlexandrovDuplicate.inr '' B) := by
  refine ⟨?_, isOpen_image_inr B⟩
  rw [← isOpen_compl_iff, isOpen_alexandrovDuplicate_iff]
  intro x _
  by_cases hxB : x ∈ B
  · obtain ⟨V, hVo, hxV, hVB⟩ := discreteTopology_subtype_iff_exists_isOpen.mp hB_disc ⟨x, hxB⟩
    refine ⟨V, hVo, hxV, fun y hyV ↦ ⟨by simp, fun hyx ↦ ?_⟩⟩
    simp only [mem_compl_iff, mem_image, AlexandrovDuplicate.inr_inj, exists_eq_right]
    exact fun hyB ↦ hyx (mem_singleton_iff.mp (hVB ⟨hyV, hyB⟩))
  · refine ⟨Bᶜ, hB_closed.isOpen_compl, hxB, fun y hyBc ↦ ⟨by simp, fun _ ↦ ?_⟩⟩
    simp only [mem_compl_iff, mem_image, AlexandrovDuplicate.inr_inj, exists_eq_right]
    exact hyBc

/-- For every subset $B \subseteq X$, the image $B \times \{1\}$ carries the discrete subspace
topology in $A(X)$. -/
theorem discreteTopology_image_inr {X : Type u} [TopologicalSpace X] (B : Set X) :
    DiscreteTopology ↥(AlexandrovDuplicate.inr '' B) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, x, hxB, rfl⟩
  rw [isOpen_induced_iff]
  refine ⟨{AlexandrovDuplicate.inr x}, isOpen_singleton_inr x, ?_⟩
  ext ⟨z, hz⟩
  simp [Subtype.ext_iff]

/-- The inclusion `AlexandrovDuplicate.inl : X → AlexandrovDuplicate X` is continuous. -/
theorem continuous_inl {X : Type u} [TopologicalSpace X] :
    Continuous (AlexandrovDuplicate.inl : X → AlexandrovDuplicate X) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hVo, hxV, hV⟩ := isOpen_alexandrovDuplicate_iff.mp hU x hx
  exact ⟨V, fun y hyV ↦ (hV y hyV).1, hVo, hxV⟩

/-- The canonical projection `AlexandrovDuplicate.proj : AlexandrovDuplicate X → X` is
continuous. -/
theorem continuous_proj {X : Type u} [TopologicalSpace X] :
    Continuous (AlexandrovDuplicate.proj : AlexandrovDuplicate X → X) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_alexandrovDuplicate_iff]
  intro x hx
  exact ⟨U, hU, hx, fun y hyU ↦ ⟨hyU, fun _ ↦ hyU⟩⟩

/-- The canonical projection `AlexandrovDuplicate.proj : AlexandrovDuplicate X → X` is a closed
map. -/
theorem isClosedMap_proj {X : Type u} [TopologicalSpace X] :
    IsClosedMap (AlexandrovDuplicate.proj : AlexandrovDuplicate X → X) := by
  intro F hF
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hx_inl : AlexandrovDuplicate.inl x ∈ Fᶜ :=
    fun hmem ↦ hx ⟨AlexandrovDuplicate.inl x, hmem, rfl⟩
  have hx_inr : AlexandrovDuplicate.inr x ∈ Fᶜ :=
    fun hmem ↦ hx ⟨AlexandrovDuplicate.inr x, hmem, rfl⟩
  obtain ⟨V, hVo, hxV, hV⟩ := isOpen_alexandrovDuplicate_iff.mp hF.isOpen_compl x hx_inl
  refine ⟨V, fun y hyV ↦ ?_, hVo, hxV⟩
  rintro ⟨z, hzF, rfl⟩
  rcases AlexandrovDuplicate.eq_inl_or_inr (z := z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (hV w hyV).1 hzF
  · by_cases hwx : w = x
    · subst hwx; exact hx_inr hzF
    · exact (hV w hyV).2 hwx hzF

/-- The canonical projection `AlexandrovDuplicate.proj : AlexandrovDuplicate X → X` is
surjective. -/
theorem surjective_proj {X : Type u} :
    Function.Surjective (AlexandrovDuplicate.proj : AlexandrovDuplicate X → X) :=
  fun x ↦ ⟨AlexandrovDuplicate.inl x, rfl⟩

/-- When $X$ is $T_1$, every singleton $\{(x, 1)\}$ is closed in $A(X)$. -/
theorem isClosed_singleton_inr {X : Type u} [TopologicalSpace X] [T1Space X] (x : X) :
    IsClosed ({AlexandrovDuplicate.inr x} : Set (AlexandrovDuplicate X)) := by
  rw [← isOpen_compl_iff, isOpen_alexandrovDuplicate_iff]
  intro y _
  by_cases hyx : y = x
  · subst hyx
    refine ⟨Set.univ, isOpen_univ, mem_univ y, fun w _ ↦ ⟨by simp, fun hwy ↦ ?_⟩⟩
    simp [hwy]
  · obtain ⟨V, hVo, hyV, hxV⟩ := t1Space_iff_exists_open.mp ‹T1Space X› hyx
    refine ⟨V, hVo, hyV, fun w hwV ↦ ⟨by simp, fun _ ↦ ?_⟩⟩
    simp only [mem_compl_iff, mem_singleton_iff, AlexandrovDuplicate.inr_inj]
    rintro rfl
    exact hxV hwV

/-- If $X$ is a $T_1$ topological space, then its Alexandrov duplicate $A(X)$ is also $T_1$. -/
theorem t1Space_alexandrovDuplicate {X : Type u} [TopologicalSpace X] [T1Space X] :
    T1Space (AlexandrovDuplicate X) := by
  rw [t1Space_iff_exists_open]
  intro z₁ z₂ hne
  rcases AlexandrovDuplicate.eq_inl_or_inr (z := z₁) with ⟨x₁, rfl⟩ | ⟨x₁, rfl⟩ <;>
    rcases AlexandrovDuplicate.eq_inl_or_inr (z := z₂) with ⟨x₂, rfl⟩ | ⟨x₂, rfl⟩
  · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg AlexandrovDuplicate.inl h)
    obtain ⟨U, hUo, hx₁U, hx₂U⟩ := t1Space_iff_exists_open.mp ‹T1Space X› hx
    exact ⟨AlexandrovDuplicate.proj ⁻¹' U, hUo.preimage continuous_proj, hx₁U, hx₂U⟩
  · by_cases hx : x₁ = x₂
    · subst hx
      exact ⟨({AlexandrovDuplicate.inr x₁} : Set (AlexandrovDuplicate X))ᶜ,
        (isClosed_singleton_inr x₁).isOpen_compl, by simp, by simp⟩
    · obtain ⟨U, hUo, hx₁U, hx₂U⟩ := t1Space_iff_exists_open.mp ‹T1Space X› hx
      exact ⟨AlexandrovDuplicate.proj ⁻¹' U, hUo.preimage continuous_proj, hx₁U, hx₂U⟩
  · exact ⟨{AlexandrovDuplicate.inr x₁}, isOpen_singleton_inr x₁, rfl, by simp⟩
  · refine ⟨{AlexandrovDuplicate.inr x₁}, isOpen_singleton_inr x₁, rfl, fun h ↦ ?_⟩
    exact hne (Set.mem_singleton_iff.mp h).symm

/-- If $X$ is a Hausdorff ($T_2$) topological space, then its Alexandrov duplicate $A(X)$ is also
Hausdorff. -/
theorem t2Space_alexandrovDuplicate {X : Type u} [TopologicalSpace X] [T2Space X] :
    T2Space (AlexandrovDuplicate X) := by
  rw [t2Space_iff]
  intro z₁ z₂ hne
  rcases AlexandrovDuplicate.eq_inl_or_inr (z := z₁) with ⟨x₁, rfl⟩ | ⟨x₁, rfl⟩ <;>
    rcases AlexandrovDuplicate.eq_inl_or_inr (z := z₂) with ⟨x₂, rfl⟩ | ⟨x₂, rfl⟩
  · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg AlexandrovDuplicate.inl h)
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hx₁U₁, hx₂U₂, hdisj⟩ := t2_separation hx
    exact ⟨AlexandrovDuplicate.proj ⁻¹' U₁, AlexandrovDuplicate.proj ⁻¹' U₂,
      hU₁o.preimage continuous_proj, hU₂o.preimage continuous_proj, hx₁U₁, hx₂U₂,
      hdisj.preimage AlexandrovDuplicate.proj⟩
  · by_cases hx : x₁ = x₂
    · subst hx
      exact ⟨({AlexandrovDuplicate.inr x₁} : Set (AlexandrovDuplicate X))ᶜ,
        {AlexandrovDuplicate.inr x₁}, (isClosed_singleton_inr x₁).isOpen_compl,
        isOpen_singleton_inr x₁, by simp, rfl, disjoint_compl_left⟩
    · obtain ⟨U₁, U₂, hU₁o, _, hx₁U₁, hx₂U₂, hdisj⟩ := t2_separation hx
      refine ⟨AlexandrovDuplicate.proj ⁻¹' U₁, {AlexandrovDuplicate.inr x₂},
        hU₁o.preimage continuous_proj, isOpen_singleton_inr x₂, hx₁U₁, rfl, ?_⟩
      rw [Set.disjoint_singleton_right]
      exact fun hx₂U₁ ↦ Set.disjoint_left.mp hdisj hx₂U₁ hx₂U₂
  · by_cases hx : x₁ = x₂
    · subst hx
      exact ⟨{AlexandrovDuplicate.inr x₁},
        ({AlexandrovDuplicate.inr x₁} : Set (AlexandrovDuplicate X))ᶜ,
        isOpen_singleton_inr x₁, (isClosed_singleton_inr x₁).isOpen_compl,
        rfl, by simp, disjoint_compl_right⟩
    · obtain ⟨U₁, U₂, _, hU₂o, hx₁U₁, hx₂U₂, hdisj⟩ := t2_separation hx
      refine ⟨{AlexandrovDuplicate.inr x₁}, AlexandrovDuplicate.proj ⁻¹' U₂,
        isOpen_singleton_inr x₁, hU₂o.preimage continuous_proj, rfl, hx₂U₂, ?_⟩
      rw [Set.disjoint_singleton_left]
      exact fun hx₁U₂ ↦ Set.disjoint_left.mp hdisj hx₁U₁ hx₁U₂
  · refine ⟨{AlexandrovDuplicate.inr x₁}, {AlexandrovDuplicate.inr x₂},
      isOpen_singleton_inr x₁, isOpen_singleton_inr x₂, rfl, rfl, ?_⟩
    rw [Set.disjoint_singleton]
    exact fun h ↦ hne (congrArg AlexandrovDuplicate.inr (AlexandrovDuplicate.inr_inj.mp h))

/-- If $X$ is countably compact, then its Alexandrov duplicate $A(X)$ is also countably compact. -/
theorem countablyCompactSpace_alexandrovDuplicate {X : Type u} [TopologicalSpace X]
    [CountablyCompactSpace X] : CountablyCompactSpace (AlexandrovDuplicate X) := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
  intro U hUo hUcov
  -- Step 1: Cover the first copy `range inl` by a finite subfamily `F`.
  have hVo : ∀ n : ℕ, IsOpen (AlexandrovDuplicate.inl ⁻¹' U n) :=
    fun n ↦ (hUo n).preimage continuous_inl
  have hVcov : (Set.univ : Set X) ⊆ ⋃ n, AlexandrovDuplicate.inl ⁻¹' U n := by
    intro x _
    rcases mem_iUnion.mp (hUcov (mem_univ (AlexandrovDuplicate.inl x))) with ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨F, hFcov⟩ := CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover hVo hVcov
  let C : Set (AlexandrovDuplicate X) := ⋃ n ∈ F, U n
  have hC_inl : ∀ x : X, AlexandrovDuplicate.inl x ∈ C := fun x ↦ by
    rcases mem_iUnion₂.mp (hFcov (mem_univ x)) with ⟨n, hnF, hxn⟩
    exact mem_iUnion₂.mpr ⟨n, hnF, hxn⟩
  -- Step 2: Show that the uncovered remainder `S = Cᶜ ⊆ range inr` is finite.
  let S : Set (AlexandrovDuplicate X) := Cᶜ
  have hS_fin : S.Finite := by
    by_contra hS_inf
    have hS_infinite : S.Infinite := hS_inf
    let γ : ℕ ↪ S := hS_infinite.natEmbedding
    have hγ_inr : ∀ k : ℕ, ∃ x : X, AlexandrovDuplicate.inr x = (γ k).1 := by
      intro k
      rcases AlexandrovDuplicate.eq_inl_or_inr (z := (γ k).1) with ⟨x, hxeq⟩ | ⟨x, hxeq⟩
      · exact False.elim ((γ k).2 (hxeq ▸ hC_inl x))
      · exact ⟨x, hxeq.symm⟩
    choose x hx_eq using hγ_inr
    have hx_inj : Function.Injective x := fun i j hij ↦
      γ.injective (Subtype.ext ((hx_eq i).symm.trans ((congrArg AlexandrovDuplicate.inr hij).trans
        (hx_eq j))))
    obtain ⟨a, _, ha_cl⟩ :=
      isCountablyCompact_iff_seq_clusterPt.mp CountablyCompactSpace.isCountablyCompact_univ x
        (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
    rcases mem_iUnion₂.mp (hC_inl a) with ⟨n₀, hn₀F, haU⟩
    obtain ⟨V, hVo, haV, hV⟩ := isOpen_alexandrovDuplicate_iff.mp (hUo n₀) a haU
    have hfreq : ∃ᶠ k in atTop, x k ∈ V :=
      clusterPt_iff_frequently.mp ha_cl V (hVo.mem_nhds haV)
    have hinf : {k : ℕ | x k ∈ V}.Infinite := Nat.frequently_atTop_iff_infinite.mp hfreq
    have hsub : {k : ℕ | x k = a}.Subsingleton :=
      fun i hi j hj ↦ hx_inj (hi.trans hj.symm)
    obtain ⟨k, hxkV, hxka⟩ := (hinf.sdiff hsub.finite).nonempty
    have hmemC : AlexandrovDuplicate.inr (x k) ∈ C :=
      mem_iUnion₂.mpr ⟨n₀, hn₀F, (hV (x k) hxkV).2 hxka⟩
    exact (γ k).2 (hx_eq k ▸ hmemC)
  -- Step 3: Cover the finite remainder `S` by a finite subfamily `F'` and combine `F ∪ F'`.
  have hS_cov : S ⊆ ⋃ n, U n := fun z _ ↦ hUcov (mem_univ z)
  obtain ⟨F', hF'cov⟩ := hS_fin.isCompact.elim_finite_subcover U hUo hS_cov
  refine ⟨F ∪ F', fun z _ ↦ ?_⟩
  by_cases hzC : z ∈ C
  · rcases mem_iUnion₂.mp hzC with ⟨n, hnF, hzn⟩
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_union_left _ hnF, hzn⟩
  · rcases mem_iUnion₂.mp (hF'cov hzC) with ⟨n, hnF', hzn⟩
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_union_right _ hnF', hzn⟩

end AlexandrovDuplicate

/-! ### Set star-Lindelöfness on the Alexandrov duplicate -/

section SetStarLindelofAlexandrovDuplicate

universe u

/-- If the Alexandrov duplicate $A(X)$ is set star-Lindelöf, then $X$ has countable extent
(`TopologicalSpace.HasCountableExtent`). -/
theorem hasCountableExtent_of_isSetStarLindelofSpace_alexandrovDuplicate (X : Type*)
    [TopologicalSpace X] [Topology.IsSetStarLindelofSpace (AlexandrovDuplicate X)] :
    HasCountableExtent X := by
  intro D hD_closed hD_disc
  have hclopen : IsClopen (AlexandrovDuplicate.inr '' D) :=
    isClopen_image_inr_of_isClosed_discrete hD_closed hD_disc
  have : Topology.IsSetStarLindelofSpace ↥(AlexandrovDuplicate.inr '' D) :=
    hclopen.isSetStarLindelofSpace
  have : DiscreteTopology ↥(AlexandrovDuplicate.inr '' D) :=
    discreteTopology_image_inr D
  have hcnt_univ : (Set.univ : Set ↥(AlexandrovDuplicate.inr '' D)).Countable := by
    by_contra hncnt
    exact Topology.not_isSetStarLindelofSpace_of_discreteTopology_of_not_countable hncnt
      inferInstance
  have hcnt_img : (AlexandrovDuplicate.inr '' D).Countable :=
    Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hcnt_univ)
  exact (AlexandrovDuplicate.inr_injective.preimage_image D) ▸
    hcnt_img.preimage AlexandrovDuplicate.inr_injective

/-- If the Alexandrov duplicate $A(X)$ is set star-Lindelöf, then $e(X) < \aleph_1$. -/
theorem topologicalExtent_lt_aleph_one_of_isSetStarLindelofSpace_alexandrovDuplicate
    (X : Type u) [TopologicalSpace X] [Topology.IsSetStarLindelofSpace (AlexandrovDuplicate X)] :
    topologicalExtent X < Cardinal.aleph 1 :=
  HasCountableExtent.topologicalExtent_lt_aleph_one
    (hasCountableExtent_of_isSetStarLindelofSpace_alexandrovDuplicate X)

/-- If the Alexandrov duplicate $A(X)$ is set strongly star-Lindelöf, then $X$ has countable
extent (`TopologicalSpace.HasCountableExtent`). -/
theorem hasCountableExtent_of_isSetStronglyStarLindelofSpace_alexandrovDuplicate (X : Type*)
    [TopologicalSpace X] [Topology.IsSetStronglyStarLindelofSpace (AlexandrovDuplicate X)] :
    HasCountableExtent X :=
  have : Topology.IsSetStarLindelofSpace (AlexandrovDuplicate X) := inferInstance
  hasCountableExtent_of_isSetStarLindelofSpace_alexandrovDuplicate X

/-- If the Alexandrov duplicate $A(X)$ is set strongly star-Lindelöf, then $e(X) < \aleph_1$. -/
theorem topologicalExtent_lt_aleph_one_of_isSetStronglyStarLindelofSpace_alexandrovDuplicate
    (X : Type u) [TopologicalSpace X]
    [Topology.IsSetStronglyStarLindelofSpace (AlexandrovDuplicate X)] :
    topologicalExtent X < Cardinal.aleph 1 :=
  HasCountableExtent.topologicalExtent_lt_aleph_one
    (hasCountableExtent_of_isSetStronglyStarLindelofSpace_alexandrovDuplicate X)

/-- If the Alexandrov duplicate $A(X)$ is set star-Lindelöf, then $X$ is set star-Lindelöf. -/
theorem isSetStarLindelofSpace_of_alexandrovDuplicate (X : Type*) [TopologicalSpace X]
    [Topology.IsSetStarLindelofSpace (AlexandrovDuplicate X)] :
    Topology.IsSetStarLindelofSpace X :=
  Topology.IsSetStarLindelofSpace.of_continuous_surjective continuous_proj surjective_proj

/-- If the Alexandrov duplicate $A(X)$ is set strongly star-Lindelöf, then $X$ is set strongly
star-Lindelöf. -/
theorem isSetStronglyStarLindelofSpace_of_alexandrovDuplicate (X : Type*) [TopologicalSpace X]
    [Topology.IsSetStronglyStarLindelofSpace (AlexandrovDuplicate X)] :
    Topology.IsSetStronglyStarLindelofSpace X :=
  Topology.IsSetStronglyStarLindelofSpace.of_continuous_surjective continuous_proj surjective_proj

/-- Sharpness witness: the Alexandrov duplicate of $\mathbb{R}$ equipped with the discrete topology
is not set star-Lindelöf. -/
theorem not_isSetStarLindelofSpace_alexandrovDuplicate_discrete_real :
    ¬ @Topology.IsSetStarLindelofSpace (AlexandrovDuplicate ℝ)
        (@instTopologicalSpaceAlexandrovDuplicate ℝ ⊥) := by
  let : TopologicalSpace ℝ := ⊥
  intro hSL
  exact not_hasCountableExtent_discrete_real
    (@hasCountableExtent_of_isSetStarLindelofSpace_alexandrovDuplicate ℝ ⊥ hSL)

/-- Sharpness witness: the Alexandrov duplicate of the first uncountable ordinal
`TopologicalSpace.FirstUncountableOrdinal` is set strongly star-Lindelöf (being countably
compact). -/
theorem isSetStronglyStarLindelofSpace_alexandrovDuplicate_firstUncountableOrdinal :
    Topology.IsSetStronglyStarLindelofSpace (AlexandrovDuplicate FirstUncountableOrdinal) := by
  have : CountablyCompactSpace (AlexandrovDuplicate FirstUncountableOrdinal) :=
    have := countablyCompactSpace_firstUncountableOrdinal
    countablyCompactSpace_alexandrovDuplicate
  exact inferInstance

/-- Sharpness witness: the first uncountable ordinal `TopologicalSpace.FirstUncountableOrdinal`
satisfies $e(\Omega_0) < \aleph_1$. -/
theorem topologicalExtent_firstUncountableOrdinal_lt_aleph_one :
    topologicalExtent FirstUncountableOrdinal < Cardinal.aleph 1 :=
  have := countablyCompactSpace_firstUncountableOrdinal
  topologicalExtent_lt_aleph_one_of_countablyCompactSpace FirstUncountableOrdinal

end SetStarLindelofAlexandrovDuplicate

end TopologicalSpace
