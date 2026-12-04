/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Sets.IdealTopology
public import PaperLib.SetTheory.Cardinal.IdealSaturation
public import PaperLib.Order.Filter.Stationary
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Order

/-!
# Resolvable, Irresolvable, and Strongly Irresolvable Spaces

A topological space $X$ is *irresolvable* (`TopologicalSpace.IsIrresolvable`) if every two dense
subsets of $X$ intersect, and *strongly irresolvable* (`TopologicalSpace.IsStronglyIrresolvable`)
if $X$ is nonempty and every nonempty open subset of $X$ is irresolvable (equivalently, $X$ is
nonempty and the intersection of any two dense subsets of $X$ is dense). Resolvability is the
negation of irresolvability: $X$ admits a partition into two disjoint dense subsets.

Building on `TopologicalSpace.nowhereDenseIdeal`, `Order.Ideal.IsSaturated`, and
`Order.Ideal.complFilter`, this module develops the basic theory of irresolvable and strongly
irresolvable spaces, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Irresolvability and strong irresolvability**: basic unfolding lemmas, nonemptiness, existence
   of disjoint dense subsets for resolvable spaces, and passage to nonempty open subspaces.
2. **Ideal saturation and the dense-set filter**: in a strongly irresolvable space, every set
   outside `nowhereDenseIdeal` has nonempty interior, every antichain modulo `nowhereDenseIdeal`
   has cardinality at most `#X`, `nowhereDenseIdeal` is `(#X)⁺`-saturated (hence `ℵ₁`-saturated
   on countable strongly irresolvable spaces), and the dual filter `nowhereDenseIdeal.complFilter`
   coincides with the family of dense subsets.
3. **Comfort–Feng union theorem and strongly irresolvable open subspaces**: no irresolvable space
   is covered by resolvable subspaces (`not_isIrresolvable_of_iUnion_eq_univ`), and hence every
   irresolvable space contains a nonempty open strongly irresolvable subspace
   (`IsIrresolvable.exists_isOpen_nonempty_isStronglyIrresolvable`).
4. **Canonical witnesses**: strong irresolvability for nonempty discrete and subsingleton spaces
   (including `Unit` and discrete `ℕ`), and resolvability for empty spaces, nontrivial indiscrete
   spaces (including indiscrete `Bool`), and the Euclidean line `ℝ`.

## Main definitions

* `TopologicalSpace.IsIrresolvable`: predicate asserting that every two dense subsets of a
  topological space intersect.
* `TopologicalSpace.IsStronglyIrresolvable`: predicate asserting that a topological space is
  nonempty and every nonempty open subset is irresolvable.

## Main results

* `TopologicalSpace.isIrresolvable_def`, `TopologicalSpace.isIrresolvable_iff`,
  `TopologicalSpace.IsIrresolvable.nonempty`,
  `TopologicalSpace.not_isIrresolvable_iff_exists_disjoint_dense`: definitional API, nonemptiness,
  and disjoint dense set characterization of resolvability.
* `TopologicalSpace.isStronglyIrresolvable_def`, `TopologicalSpace.isStronglyIrresolvable_iff`,
  `TopologicalSpace.IsStronglyIrresolvable.nonempty`,
  `TopologicalSpace.IsStronglyIrresolvable.isIrresolvable`,
  `TopologicalSpace.IsStronglyIrresolvable.open_subtype`: definitional API and stability under
  nonempty open subspaces.
* `TopologicalSpace.IsStronglyIrresolvable.nonempty_interior_of_notMem_nowhereDenseIdeal`,
  `TopologicalSpace.IsStronglyIrresolvable.card_le_of_isModAntichain_nowhereDenseIdeal`,
  `TopologicalSpace.IsStronglyIrresolvable.isSaturated_succ_nowhereDenseIdeal`,
  `TopologicalSpace.IsStronglyIrresolvable.isSaturated_aleph_one_nowhereDenseIdeal`:
  interior criterion and `(#X)⁺`-saturation (hence `ℵ₁`-saturation in the countable case) of the
  nowhere dense ideal.
* `TopologicalSpace.IsStronglyIrresolvable.mem_complFilter_nowhereDenseIdeal_iff_dense`,
  `TopologicalSpace.IsStronglyIrresolvable.dense_inter`,
  `TopologicalSpace.isStronglyIrresolvable_iff_forall_dense_inter`: identification of the dual
  filter with dense sets and characterization of strong irresolvability via density of binary
  intersections of dense sets.
* `TopologicalSpace.not_isIrresolvable_of_iUnion_eq_univ`,
  `TopologicalSpace.IsIrresolvable.exists_isOpen_nonempty_isStronglyIrresolvable`:
  the Comfort–Feng union theorem and existence of a nonempty open strongly irresolvable subspace.
* `TopologicalSpace.isStronglyIrresolvable_discrete`,
  `TopologicalSpace.isStronglyIrresolvable_subsingleton`,
  `TopologicalSpace.isStronglyIrresolvable_unit`,
  `TopologicalSpace.isStronglyIrresolvable_nat_discrete`,
  `TopologicalSpace.not_isIrresolvable_of_isEmpty`, `TopologicalSpace.not_isIrresolvable_empty`,
  `TopologicalSpace.not_isIrresolvable_indiscrete`,
  `TopologicalSpace.not_isIrresolvable_indiscrete_bool`, `TopologicalSpace.not_isIrresolvable_real`:
  positive and negative witnesses.

## References

* E. Hewitt, *A problem of set-theoretic topology*, Duke Math. J. **10** (1943), no. 2, 309–333,
  `doi:10.1215/s0012-7094-43-01029-4`.
* N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann, Paris /
  Addison-Wesley, Reading, MA, 1966, MR205210, Zbl `0301.54001`.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**, Heldermann
  Verlag, Berlin, 1989, ISBN `3-88538-006-4`, MR1039321, Zbl `0684.54001`.
* W. W. Comfort and L. Feng, *The union of resolvable spaces is resolvable*, Math. Japon. **38**
  (1993), 413–414.
* W. W. Comfort and S. García-Ferreira, *Resolvability: A selective survey and some new results*,
  Topology Appl. **74** (1996), no. 1–3, 149–167, `doi:10.1016/s0166-8641(96)00052-1`.

## Tags

resolvable space, irresolvable space, strongly irresolvable space, nowhere dense ideal,
ideal saturation, Comfort-Feng theorem
-/

public section

open Filter Set Topology Cardinal

namespace TopologicalSpace

universe u v

/-! ### Private continuous-bijection transport helpers -/

private lemma isIrresolvable_of_continuous_bijective {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (hf_cont : Continuous f) (hf_bij : Function.Bijective f)
    (hB : ∀ D₁ D₂ : Set B, Dense D₁ → Dense D₂ → (D₁ ∩ D₂).Nonempty) :
    ∀ D₁ D₂ : Set A, Dense D₁ → Dense D₂ → (D₁ ∩ D₂).Nonempty := by
  intro D₁ D₂ hD₁ hD₂
  have hsurj : DenseRange f := hf_bij.surjective.denseRange
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩ :=
    hB (f '' D₁) (f '' D₂) (hsurj.dense_image hf_cont hD₁) (hsurj.dense_image hf_cont hD₂)
  exact ⟨x₁, hx₁, hf_bij.1 heq.symm ▸ hx₂⟩

/-! ### Irresolvable and strongly irresolvable spaces -/

section Definitions

/-- A topological space $X$ is *irresolvable* if every two dense subsets of $X$ have nonempty
intersection. Equivalently, $X$ cannot be partitioned into two disjoint dense subsets. -/
@[expose] def IsIrresolvable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D₁ D₂ : Set X, Dense D₁ → Dense D₂ → (D₁ ∩ D₂).Nonempty

private lemma isIrresolvable_subtype_of_image_val {X : Type u} [TopologicalSpace X]
    {U : Set X} {W : Set U} (h : IsIrresolvable (((↑) : U → X) '' W : Set X)) :
    IsIrresolvable W := by
  let W' : Set X := ((↑) : U → X) '' W
  let f : W → W' := fun w ↦ ⟨w.1.1, ⟨w.1, w.2, rfl⟩⟩
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : W' ↦ (z : X)) hab)),
     fun ⟨_, u, huW, rfl⟩ ↦ ⟨⟨u, huW⟩, rfl⟩⟩
  exact isIrresolvable_of_continuous_bijective hf_cont hf_bij h

/-- Explicit equational unfolding of `TopologicalSpace.IsIrresolvable`. -/
theorem isIrresolvable_def (X : Type u) [TopologicalSpace X] :
    IsIrresolvable X = (∀ D₁ D₂ : Set X, Dense D₁ → Dense D₂ → (D₁ ∩ D₂).Nonempty) :=
  rfl

/-- Membership-style equivalence unfolding `TopologicalSpace.IsIrresolvable`. -/
theorem isIrresolvable_iff {X : Type u} [TopologicalSpace X] :
    IsIrresolvable X ↔ ∀ D₁ D₂ : Set X, Dense D₁ → Dense D₂ → (D₁ ∩ D₂).Nonempty :=
  Iff.rfl

/-- Every irresolvable topological space is nonempty. -/
theorem IsIrresolvable.nonempty {X : Type u} [TopologicalSpace X] (h : IsIrresolvable X) :
    Nonempty X := by
  obtain ⟨x, _⟩ := h Set.univ Set.univ dense_univ dense_univ
  exact ⟨x⟩

/-- A topological space fails to be irresolvable (i.e., is *resolvable*) if and only if it admits
two disjoint dense subsets. -/
theorem not_isIrresolvable_iff_exists_disjoint_dense {X : Type u} [TopologicalSpace X] :
    ¬ IsIrresolvable X ↔ ∃ D₁ D₂ : Set X, Dense D₁ ∧ Dense D₂ ∧ Disjoint D₁ D₂ := by
  rw [isIrresolvable_iff]
  push Not
  simp only [← Set.disjoint_iff_inter_eq_empty]

/-- A topological space $X$ is *strongly irresolvable* if it is nonempty and every nonempty open
subset of $X$ is irresolvable in the subspace topology. -/
@[expose] def IsStronglyIrresolvable (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ U : Set X, IsOpen U → U.Nonempty → IsIrresolvable U

/-- Explicit equational unfolding of `TopologicalSpace.IsStronglyIrresolvable`. -/
theorem isStronglyIrresolvable_def (X : Type u) [TopologicalSpace X] :
    IsStronglyIrresolvable X =
      (Nonempty X ∧ ∀ U : Set X, IsOpen U → U.Nonempty → IsIrresolvable U) :=
  rfl

/-- Membership-style equivalence unfolding `TopologicalSpace.IsStronglyIrresolvable`. -/
theorem isStronglyIrresolvable_iff {X : Type u} [TopologicalSpace X] :
    IsStronglyIrresolvable X ↔
      Nonempty X ∧ ∀ U : Set X, IsOpen U → U.Nonempty → IsIrresolvable U :=
  Iff.rfl

/-- Every strongly irresolvable topological space is nonempty. -/
theorem IsStronglyIrresolvable.nonempty {X : Type u} [TopologicalSpace X]
    (h : IsStronglyIrresolvable X) : Nonempty X :=
  h.1

/-- Every strongly irresolvable topological space is irresolvable. -/
theorem IsStronglyIrresolvable.isIrresolvable {X : Type u} [TopologicalSpace X]
    (h : IsStronglyIrresolvable X) : IsIrresolvable X := by
  have : Nonempty X := h.1
  intro D₁ D₂ hD₁ hD₂
  obtain ⟨x, hx₁, hx₂⟩ := h.2 Set.univ isOpen_univ Set.univ_nonempty
    ((Subtype.val : ↥(Set.univ : Set X) → X) ⁻¹' D₁)
    ((Subtype.val : ↥(Set.univ : Set X) → X) ⁻¹' D₂)
    (hD₁.preimage (isOpen_univ (X := X)).isOpenMap_subtype_val)
    (hD₂.preimage (isOpen_univ (X := X)).isOpenMap_subtype_val)
  exact ⟨x, hx₁, hx₂⟩

/-- Every nonempty open subspace of a strongly irresolvable space is strongly irresolvable. -/
theorem IsStronglyIrresolvable.open_subtype {X : Type u} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty)
    (hX : IsStronglyIrresolvable X) : IsStronglyIrresolvable U :=
  ⟨hUne.to_subtype, fun W hW hWne ↦
    isIrresolvable_subtype_of_image_val (hX.2 _ (hU.isOpenMap_subtype_val W hW) (hWne.image _))⟩

end Definitions

/-! ### Nowhere dense ideal saturation and the dense-set filter -/

section NowhereDenseSaturation

variable {X : Type u} [TopologicalSpace X]

/-- In a strongly irresolvable space, every subset not belonging to the nowhere dense ideal has
nonempty interior. -/
theorem IsStronglyIrresolvable.nonempty_interior_of_notMem_nowhereDenseIdeal
    (hX : IsStronglyIrresolvable X) {s : Set X}
    (hs : s ∉ (nowhereDenseIdeal : Order.Ideal (Set X))) :
    (interior s).Nonempty := by
  rw [mem_nowhereDenseIdeal_iff, IsNowhereDense] at hs
  let V : Set X := interior (closure s)
  have hV_open : IsOpen V := isOpen_interior
  have hV_ne : V.Nonempty := nonempty_iff_ne_empty.mpr hs
  by_contra hint
  rw [not_nonempty_iff_eq_empty] at hint
  have hD₁ : Dense (((↑) : V → X) ⁻¹' s) := by
    rw [dense_iff_inter_open]
    intro W hW ⟨w, hwW⟩
    have hW'_open : IsOpen ((↑) '' W : Set X) := hV_open.isOpenMap_subtype_val W hW
    obtain ⟨_, ⟨v, hvW, rfl⟩, hys⟩ :=
      mem_closure_iff.mp (interior_subset w.2) _ hW'_open ⟨w, hwW, rfl⟩
    exact ⟨v, hvW, hys⟩
  have hD₂ : Dense (((↑) : V → X) ⁻¹' sᶜ) := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    have hW'_open : IsOpen ((↑) '' W : Set X) := hV_open.isOpenMap_subtype_val W hW
    have hnot_sub : ¬ ((↑) '' W : Set X) ⊆ s := by
      intro hsub
      have hsub_int : ((↑) '' W : Set X) ⊆ interior s := interior_maximal hsub hW'_open
      rw [hint, subset_empty_iff] at hsub_int
      exact (hWne.image _).ne_empty hsub_int
    obtain ⟨_, ⟨v, hvW, rfl⟩, hys⟩ := not_subset.mp hnot_sub
    exact ⟨v, hvW, hys⟩
  obtain ⟨_, hv₁, hv₂⟩ := hX.2 V hV_open hV_ne _ _ hD₁ hD₂
  exact hv₂ hv₁

/-- In a strongly irresolvable space $X$, every antichain modulo `nowhereDenseIdeal` has
cardinality at most `#X`. -/
theorem IsStronglyIrresolvable.card_le_of_isModAntichain_nowhereDenseIdeal
    (hX : IsStronglyIrresolvable X) {A : Set (Set X)}
    (hA : (nowhereDenseIdeal : Order.Ideal (Set X)).IsModAntichain A) :
    #A ≤ #X := by
  rw [Order.Ideal.isModAntichain_iff] at hA
  have hne : ∀ a : A, (interior (a : Set X)).Nonempty :=
    fun a ↦ hX.nonempty_interior_of_notMem_nowhereDenseIdeal (hA.1 a.1 a.2)
  let f : A → X := fun a ↦ Classical.choose (hne a)
  have hf : ∀ a : A, f a ∈ interior (a : Set X) := fun a ↦ Classical.choose_spec (hne a)
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne_ab
    have hnwd : IsNowhereDense ((a : Set X) ∩ (b : Set X)) := by
      simpa only [mem_nowhereDenseIdeal_iff] using
        hA.2 a.2 b.2 (fun h ↦ hne_ab (Subtype.ext h))
    have hopen : IsOpen (interior (a : Set X) ∩ interior (b : Set X)) :=
      isOpen_interior.inter isOpen_interior
    have hsub : interior (a : Set X) ∩ interior (b : Set X) ⊆ closure ((a : Set X) ∩ (b : Set X)) :=
      (inter_subset_inter interior_subset interior_subset).trans subset_closure
    have hsub_int : interior (a : Set X) ∩ interior (b : Set X) ⊆
        interior (closure ((a : Set X) ∩ (b : Set X))) :=
      interior_maximal hsub hopen
    rw [hnwd, subset_empty_iff] at hsub_int
    have hmem : f a ∈ interior (a : Set X) ∩ interior (b : Set X) := ⟨hf a, hab ▸ hf b⟩
    rw [hsub_int] at hmem
    exact hmem
  exact Cardinal.mk_le_of_injective hinj

/-- For every strongly irresolvable space $X$, `nowhereDenseIdeal` is `(#X)⁺`-saturated. -/
theorem IsStronglyIrresolvable.isSaturated_succ_nowhereDenseIdeal
    (hX : IsStronglyIrresolvable X) :
    (nowhereDenseIdeal : Order.Ideal (Set X)).IsSaturated (Order.succ #X) := by
  rw [Order.Ideal.isSaturated_iff]
  intro A hA
  exact Order.lt_succ_of_le (hX.card_le_of_isModAntichain_nowhereDenseIdeal hA)

/-- For every countable strongly irresolvable space $X$, `nowhereDenseIdeal` is
`ℵ₁`-saturated. -/
theorem IsStronglyIrresolvable.isSaturated_aleph_one_nowhereDenseIdeal
    [Countable X] (hX : IsStronglyIrresolvable X) :
    (nowhereDenseIdeal : Order.Ideal (Set X)).IsSaturated (Cardinal.aleph 1 : Cardinal.{u}) := by
  refine hX.isSaturated_succ_nowhereDenseIdeal.mono ?_
  calc
    Order.succ #X ≤ Order.succ (Cardinal.aleph0 : Cardinal.{u}) :=
      Order.succ_le_succ Cardinal.mk_le_aleph0
    _ = (Cardinal.aleph 1 : Cardinal.{u}) := Cardinal.succ_aleph0

/-- In a strongly irresolvable space, a subset belongs to the filter dual to `nowhereDenseIdeal`
if and only if it is dense. -/
theorem IsStronglyIrresolvable.mem_complFilter_nowhereDenseIdeal_iff_dense
    (hX : IsStronglyIrresolvable X) {A : Set X} :
    A ∈ (nowhereDenseIdeal : Order.Ideal (Set X)).complFilter ↔ Dense A := by
  rw [Order.Ideal.mem_complFilter_iff, mem_nowhereDenseIdeal_iff]
  constructor
  · intro hnwd
    rw [IsNowhereDense] at hnwd
    have hint_emp : interior Aᶜ = ∅ :=
      eq_empty_of_subset_empty ((interior_mono subset_closure).trans hnwd.le)
    rw [dense_iff_closure_eq, closure_eq_compl_interior_compl, hint_emp, compl_empty]
  · intro hA
    by_contra hnot
    obtain ⟨_, hx⟩ := hX.nonempty_interior_of_notMem_nowhereDenseIdeal
      (by rwa [mem_nowhereDenseIdeal_iff])
    rw [interior_compl, hA.closure_eq, compl_univ] at hx
    exact hx

/-- In a strongly irresolvable space, the intersection of any two dense subsets is dense. -/
theorem IsStronglyIrresolvable.dense_inter (hX : IsStronglyIrresolvable X)
    {D₁ D₂ : Set X} (h₁ : Dense D₁) (h₂ : Dense D₂) : Dense (D₁ ∩ D₂) := by
  rw [← hX.mem_complFilter_nowhereDenseIdeal_iff_dense] at h₁ h₂ ⊢
  exact Filter.inter_mem h₁ h₂

/-- A topological space is strongly irresolvable if and only if it is nonempty and the
intersection of any two dense subsets is dense. -/
theorem isStronglyIrresolvable_iff_forall_dense_inter :
    IsStronglyIrresolvable X ↔
      Nonempty X ∧ ∀ D₁ D₂ : Set X, Dense D₁ → Dense D₂ → Dense (D₁ ∩ D₂) := by
  refine ⟨fun hX ↦ ⟨hX.nonempty, fun _ _ h₁ h₂ ↦ hX.dense_inter h₁ h₂⟩, ?_⟩
  rintro ⟨hne, h⟩
  refine ⟨hne, fun U hU hUne D₁ D₂ hD₁ hD₂ ↦ ?_⟩
  have hdense : ∀ {A : Set U}, Dense A → Dense (((↑) '' A : Set X) ∪ Uᶜ) := by
    intro A hA
    rw [dense_iff_inter_open]
    intro V hV ⟨x, hxV⟩
    by_cases hVU : (V ∩ Uᶜ).Nonempty
    · obtain ⟨y, hyV, hyUc⟩ := hVU
      exact ⟨y, hyV, Or.inr hyUc⟩
    · have hVU_sub : V ⊆ U := fun z hzV ↦ by
        by_contra hzU
        exact hVU ⟨z, hzV, hzU⟩
      obtain ⟨y, hyW, hyA⟩ := dense_iff_inter_open.mp hA (((↑) : U → X) ⁻¹' V)
        (hV.preimage continuous_subtype_val) ⟨⟨x, hVU_sub hxV⟩, hxV⟩
      exact ⟨y, hyW, Or.inl ⟨y, hyA, rfl⟩⟩
  have hinter : Dense ((((↑) '' D₁ : Set X) ∪ Uᶜ) ∩ (((↑) '' D₂ : Set X) ∪ Uᶜ)) :=
    h _ _ (hdense hD₁) (hdense hD₂)
  obtain ⟨_, hxU, hx₁, hx₂⟩ := dense_iff_inter_open.mp hinter U hU hUne
  rcases hx₁ with ⟨y₁, hy₁, rfl⟩ | hxUc
  · rcases hx₂ with ⟨y₂, hy₂, heq⟩ | hxUc
    · exact ⟨y₁, hy₁, Subtype.ext heq.symm ▸ hy₂⟩
    · exact (hxUc y₁.2).elim
  · exact (hxUc hxU).elim

end NowhereDenseSaturation

/-! ### Comfort–Feng union theorem and open strongly irresolvable subspaces -/

section ComfortFeng

private lemma dense_transport {X : Type u} {ι : Type v}
    {Y : ι → Set X} {C : ∀ i, Set (Y i)} {x : X} {i j : ι} (hij : i = j)
    (hi : x ∈ Y i) (hj : x ∈ Y j) (h : (⟨x, hj⟩ : Y j) ∈ C j) :
    (⟨x, hi⟩ : Y i) ∈ C i := by
  subst hij
  exact h

/-- **Comfort–Feng Theorem**: if a topological space $X$ is covered by a family of resolvable
subspaces, then $X$ itself is resolvable. -/
theorem not_isIrresolvable_of_iUnion_eq_univ {X : Type u} [TopologicalSpace X] {ι : Type v}
    {Y : ι → Set X} (hcov : (⋃ i, Y i) = Set.univ) (hres : ∀ i, ¬ IsIrresolvable (Y i)) :
    ¬ IsIrresolvable X := by
  -- Step 1: Fix a well-ordering of `ι` and assign each point `x : X` to its least covering index.
  have wf : WellFounded (WellOrderingRel : ι → ι → Prop) :=
    (WellOrderingRel.isWellOrder (α := ι)).wf
  have hx_nonempty : ∀ x : X, {i : ι | x ∈ Y i}.Nonempty := fun x ↦
    Set.mem_iUnion.mp (hcov.ge (Set.mem_univ x))
  let idx : X → ι := fun x ↦ wf.min {i : ι | x ∈ Y i} (hx_nonempty x)
  have hidx_mem : ∀ x : X, x ∈ Y (idx x) := fun x ↦ wf.min_mem _ (hx_nonempty x)
  have hidx_min : ∀ x : X, ∀ {j : ι}, x ∈ Y j → ¬ WellOrderingRel j (idx x) :=
    fun x {j} hj ↦ wf.not_lt_min _ hj
  -- Step 2: Select disjoint dense subsets `(A i, B i)` in each `Y i` and stitch along `idx`.
  have hpair : ∀ i : ι, ∃ A B : Set (Y i), Dense A ∧ Dense B ∧ Disjoint A B :=
    fun i ↦ not_isIrresolvable_iff_exists_disjoint_dense.mp (hres i)
  let A : ∀ i : ι, Set (Y i) := fun i ↦ Classical.choose (hpair i)
  let B : ∀ i : ι, Set (Y i) := fun i ↦ Classical.choose (Classical.choose_spec (hpair i))
  have hA_dense : ∀ i : ι, Dense (A i) :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpair i))).1
  have hB_dense : ∀ i : ι, Dense (B i) :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpair i))).2.1
  have hAB_disj : ∀ i : ι, Disjoint (A i) (B i) :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpair i))).2.2
  let D₁ : Set X := {x : X | (⟨x, hidx_mem x⟩ : Y (idx x)) ∈ A (idx x)}
  let D₂ : Set X := {x : X | (⟨x, hidx_mem x⟩ : Y (idx x)) ∈ B (idx x)}
  have hdisj : Disjoint D₁ D₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (hAB_disj (idx x)) hx₁ hx₂
  -- Step 3: Show any family of dense selections stitched along `idx` is dense in `X`.
  have h_dense_choice : ∀ (C : ∀ i, Set (Y i)), (∀ i, Dense (C i)) →
      Dense {x : X | (⟨x, hidx_mem x⟩ : Y (idx x)) ∈ C (idx x)} := by
    intro C hC_dense
    rw [dense_iff_inter_open]
    intro U hU ⟨x₀, hx₀⟩
    have hSne : {i : ι | (U ∩ Y i).Nonempty}.Nonempty :=
      ⟨idx x₀, x₀, hx₀, hidx_mem x₀⟩
    let i₀ : ι := wf.min {i : ι | (U ∩ Y i).Nonempty} hSne
    obtain ⟨y, hyU, hyY⟩ := wf.min_mem _ hSne
    obtain ⟨z, hzW, hzC⟩ := dense_iff_inter_open.mp (hC_dense i₀)
      (((↑) : Y i₀ → X) ⁻¹' U) (hU.preimage continuous_subtype_val) ⟨⟨y, hyY⟩, hyU⟩
    have hz_eq : idx (z : X) = i₀ := by
      have h1 : ¬ WellOrderingRel i₀ (idx (z : X)) := hidx_min (z : X) z.2
      have h2 : ¬ WellOrderingRel (idx (z : X)) i₀ :=
        wf.not_lt_min _ (⟨(z : X), hzW, hidx_mem (z : X)⟩ : idx (z : X) ∈ {i | (U ∩ Y i).Nonempty})
      rcases trichotomous_of WellOrderingRel (idx (z : X)) i₀ with hlt | heq | hgt
      · exact (h2 hlt).elim
      · exact heq
      · exact (h1 hgt).elim
    exact ⟨z, hzW, dense_transport hz_eq (hidx_mem (z : X)) z.2 hzC⟩
  exact not_isIrresolvable_iff_exists_disjoint_dense.mpr
    ⟨D₁, D₂, h_dense_choice A hA_dense, h_dense_choice B hB_dense, hdisj⟩

/-- Every irresolvable topological space contains a nonempty open strongly irresolvable
subspace. -/
theorem IsIrresolvable.exists_isOpen_nonempty_isStronglyIrresolvable
    {X : Type u} [TopologicalSpace X] (hX : IsIrresolvable X) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsStronglyIrresolvable U := by
  let F : Set (Set X) := {W : Set X | IsOpen W ∧ ¬ IsIrresolvable W}
  let V₀ : Set X := ⋃₀ F
  -- Step 1: By Comfort–Feng, `V₀` is resolvable and therefore cannot be dense in `X`.
  have hV₀_not_irres : ¬ IsIrresolvable V₀ := by
    let Y : F → Set V₀ := fun W ↦ ((↑) : V₀ → X) ⁻¹' (W : Set X)
    have hcov : (⋃ W : F, Y W) = Set.univ := by
      ext ⟨x, W, hWF, hxW⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨W, hWF⟩, hxW⟩
    have hres : ∀ W : F, ¬ IsIrresolvable (Y W) := by
      intro W hYW
      apply W.2.2
      let f : ↥(W : Set X) → ↥(Y W) :=
        fun w ↦ ⟨⟨w.1, subset_sUnion_of_mem W.2 w.2⟩, w.2⟩
      have hf_cont : Continuous f := (continuous_subtype_val.subtype_mk _).subtype_mk _
      have hf_bij : Function.Bijective f :=
        ⟨fun _ _ hab ↦ Subtype.ext (congrArg (fun z : Y W ↦ (z.1 : X)) hab),
         fun ⟨⟨x, _⟩, hxW⟩ ↦ ⟨⟨x, hxW⟩, rfl⟩⟩
      exact isIrresolvable_of_continuous_bijective hf_cont hf_bij hYW
    exact not_isIrresolvable_of_iUnion_eq_univ hcov hres
  have hV₀_not_dense : ¬ Dense V₀ := by
    intro hV₀_dense
    obtain ⟨A, B, hA, hB, hAB⟩ := not_isIrresolvable_iff_exists_disjoint_dense.mp hV₀_not_irres
    exact not_isIrresolvable_iff_exists_disjoint_dense.mpr
      ⟨_, _, hV₀_dense.denseRange_val.dense_image continuous_subtype_val hA,
        hV₀_dense.denseRange_val.dense_image continuous_subtype_val hB,
        Set.disjoint_image_of_injective Subtype.val_injective hAB⟩ hX
  -- Step 2: The nonempty open complement `(closure V₀)ᶜ` is strongly irresolvable.
  let U : Set X := (closure V₀)ᶜ
  have hU_open : IsOpen U := isClosed_closure.isOpen_compl
  have hU_ne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hU_emp
    apply hV₀_not_dense
    rw [dense_iff_closure_eq, ← compl_empty, ← hU_emp, compl_compl]
  refine ⟨U, hU_open, hU_ne, hU_ne.to_subtype, fun W hW ⟨w, hwW⟩ ↦ ?_⟩
  by_contra hW_not_irres
  have hW'_mem : (((↑) : U → X) '' W : Set X) ∈ F :=
    ⟨hU_open.isOpenMap_subtype_val W hW,
      fun hW'_irres ↦ hW_not_irres (isIrresolvable_subtype_of_image_val hW'_irres)⟩
  have hW'_sub : (((↑) : U → X) '' W : Set X) ⊆ closure V₀ :=
    (subset_sUnion_of_mem hW'_mem).trans subset_closure
  exact w.2 (hW'_sub ⟨w, hwW, rfl⟩)

end ComfortFeng

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Every nonempty discrete topological space is strongly irresolvable. -/
theorem isStronglyIrresolvable_discrete {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] [Nonempty X] : IsStronglyIrresolvable X := by
  refine ⟨inferInstance, fun U _ ⟨x, hxU⟩ D₁ D₂ hD₁ hD₂ ↦ ?_⟩
  have hmem : ∀ {D : Set U}, Dense D → (⟨x, hxU⟩ : U) ∈ D := fun {D} hD ↦ by
    obtain ⟨_, hy_eq, hyD⟩ := dense_iff_inter_open.mp hD _
      (isOpen_discrete ({(⟨x, hxU⟩ : U)} : Set U)) ⟨⟨x, hxU⟩, rfl⟩
    exact (mem_singleton_iff.mp hy_eq) ▸ hyD
  exact ⟨⟨x, hxU⟩, hmem hD₁, hmem hD₂⟩

/-- Every nonempty subsingleton topological space is strongly irresolvable. -/
theorem isStronglyIrresolvable_subsingleton {X : Type u} [TopologicalSpace X]
    [Subsingleton X] [Nonempty X] : IsStronglyIrresolvable X :=
  isStronglyIrresolvable_discrete

/-- The one-point space `Unit` is strongly irresolvable. -/
theorem isStronglyIrresolvable_unit : IsStronglyIrresolvable Unit :=
  isStronglyIrresolvable_subsingleton

/-- The natural numbers equipped with the discrete topology `⊥` form a strongly irresolvable
space. -/
theorem isStronglyIrresolvable_nat_discrete : @IsStronglyIrresolvable ℕ ⊥ :=
  @isStronglyIrresolvable_discrete ℕ ⊥ (discreteTopology_bot ℕ) inferInstance

/-- Every empty topological space is resolvable (not irresolvable). -/
theorem not_isIrresolvable_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X] :
    ¬ IsIrresolvable X :=
  fun h ↦ (not_nonempty_iff.mpr inferInstance) h.nonempty

/-- The empty type `Empty` is not irresolvable. -/
theorem not_isIrresolvable_empty : ¬ IsIrresolvable Empty :=
  not_isIrresolvable_of_isEmpty

/-- Every nontrivial type equipped with the indiscrete topology `⊤` is resolvable. -/
theorem not_isIrresolvable_indiscrete {X : Type u} [Nontrivial X] :
    ¬ @IsIrresolvable X ⊤ := by
  let _ : TopologicalSpace X := ⊤
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd_sing : ∀ z : X, Dense ({z} : Set X) := by
    intro z
    rw [dense_iff_inter_open]
    intro U hU hUne
    rcases (isOpen_top_iff U).mp hU with rfl | rfl
    · exact (hUne.ne_empty rfl).elim
    · exact ⟨z, trivial, rfl⟩
  exact not_isIrresolvable_iff_exists_disjoint_dense.mpr
    ⟨{x}, {y}, hd_sing x, hd_sing y, disjoint_singleton.mpr hxy⟩

/-- The two-point space `Bool` equipped with the indiscrete topology `⊤` is resolvable. -/
theorem not_isIrresolvable_indiscrete_bool : ¬ @IsIrresolvable Bool ⊤ :=
  not_isIrresolvable_indiscrete

/-- The Euclidean real line `ℝ` is resolvable, witnessed by the disjoint dense subsets $\mathbb{Q}$
and $\mathbb{R} \setminus \mathbb{Q}$. -/
theorem not_isIrresolvable_real : ¬ IsIrresolvable ℝ := by
  refine not_isIrresolvable_iff_exists_disjoint_dense.mpr
    ⟨Set.range ((↑) : ℚ → ℝ), {x : ℝ | Irrational x},
      Rat.denseRange_cast, dense_irrational, ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨q, rfl⟩ hx_irr
  exact Rat.not_irrational q hx_irr

end Witnesses

end TopologicalSpace
