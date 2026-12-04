module

public import PaperLib.Combinatorics.GraphMinor.Treewidth

import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger

/-!
# Separation Triples, Brambles, Seymour–Thomas Duality, and Grid Treewidth

Foundations of vertex separation triples, brambles and hitting sets, weak and strong
Seymour–Thomas bramble–treewidth duality via the Bellenbaum–Diestel Menger induction, and the
truncated-cross bramble lower bound for rectangular grid graphs.

## Main definitions

* `PaperLib.SimpleGraph.IsSeparationTriple`: vertex separation triples `(V₁, S, V₂)` of order at
  most `k`.
* `PaperLib.SimpleGraph.Touches`, `PaperLib.SimpleGraph.IsBramble`,
  `PaperLib.SimpleGraph.IsBrambleCover`, `PaperLib.SimpleGraph.brambleOrder`,
  `PaperLib.SimpleGraph.brambleNumber`: touching vertex sets, brambles, hitting sets, minimum
  hitting-set order, and graph bramble number.
* `PaperLib.SimpleGraph.IsBrambleAdmissible`: `ℬ`-admissible tree decompositions of bag bound `k`.
* `PaperLib.SimpleGraph.rectGridGraph`: the $m \times n$ rectangular grid graph on
  `Fin m × Fin n`.

## Main results

* `PaperLib.SimpleGraph.isSeparationTriple_iff_of_finite`,
  `PaperLib.SimpleGraph.isSeparationTriple_symm`: finite characterization and symmetry of
  separation triples.
* `PaperLib.SimpleGraph.IsTreeDecomposition.exists_bag_isBrambleCover`,
  `PaperLib.SimpleGraph.IsBramble.brambleOrder_le_treewidth_add_one`,
  `PaperLib.SimpleGraph.brambleNumber_le_treewidth_add_one`: weak Seymour–Thomas duality via
  Helly's subtree theorem.
* `PaperLib.SimpleGraph.IsBramble.exists_isBrambleAdmissible`,
  `PaperLib.SimpleGraph.treewidth_le_iff_forall_brambleOrder_le`,
  `PaperLib.SimpleGraph.treewidth_add_one_eq_brambleNumber`,
  `PaperLib.SimpleGraph.le_treewidth_iff_exists_isBramble`: strong Seymour–Thomas bramble–treewidth
  duality.
* `PaperLib.SimpleGraph.le_brambleNumber_rectGridGraph`,
  `PaperLib.SimpleGraph.le_treewidth_rectGridGraph`: truncated-cross bramble lower bounds
  `r + 1 ≤ brambleNumber (rectGridGraph r r)` and `r ≤ (rectGridGraph r r).treewidth` for `2 ≤ r`.

## References

* Paul D. Seymour and Robin Thomas, *Graph searching and a min-max theorem for tree-width*,
  *J. Combin. Theory Ser. B* **58** (1993), no. 1, 22–33.
* Patrick Bellenbaum and Reinhard Diestel, *Two short proofs concerning tree-decompositions*,
  *Combin. Probab. Comput.* **11** (2002), no. 6, 541–547.
* Neil Robertson and Paul D. Seymour, *Graph minors. II. Algorithmic aspects of tree-width*,
  *J. Algorithms* **7** (1986), no. 3, 309–322.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex Separation Triples -/

section SeparationTriples

variable {V : Type*}

/-- A triple `(V₁, S, V₂)` of pairwise disjoint vertex sets covering `V` is a *separation triple*
of order at most `k` in `G` if `S` is finite of cardinality `S.ncard ≤ k` and no edge of `G` joins
`V₁` to `V₂`. -/
@[expose] def IsSeparationTriple (G : SimpleGraph V) (k : ℕ) (V₁ S V₂ : Set V) : Prop :=
  S.Finite ∧ S.ncard ≤ k ∧ Disjoint V₁ S ∧ Disjoint V₁ V₂ ∧ Disjoint S V₂ ∧
    V₁ ∪ S ∪ V₂ = Set.univ ∧ ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v

/-- On a finite vertex type `V`, `IsSeparationTriple G k V₁ S V₂` reduces to `S.ncard ≤ k`,
pairwise disjointness, covering `Set.univ`, and absence of `V₁`–`V₂` edges. -/
theorem isSeparationTriple_iff_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ}
    {V₁ S V₂ : Set V} :
    IsSeparationTriple G k V₁ S V₂ ↔
      S.ncard ≤ k ∧ Disjoint V₁ S ∧ Disjoint V₁ V₂ ∧ Disjoint S V₂ ∧
        V₁ ∪ S ∪ V₂ = Set.univ ∧ ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Set.toFinite S, h⟩⟩

/-- Symmetry of `IsSeparationTriple` under swapping the two sides `V₁` and `V₂`. -/
theorem isSeparationTriple_symm {G : SimpleGraph V} {k : ℕ} {V₁ S V₂ : Set V}
    (h : IsSeparationTriple G k V₁ S V₂) :
    IsSeparationTriple G k V₂ S V₁ := by
  obtain ⟨hfin, hcard, hd1S, hd12, hdS2, huniv, hno⟩ := h
  refine ⟨hfin, hcard, hdS2.symm, hd12.symm, hd1S.symm, ?_,
    fun u v hu2 hv1 hadj ↦ hno hv1 hu2 hadj.symm⟩
  rw [← huniv]
  ext x
  simp only [Set.mem_union]
  tauto

end SeparationTriples

/-! ### 2. Brambles, Hitting Sets, and Weak Duality -/

section BramblesAndWeakDuality

variable {V I : Type*}

/-- Two vertex subsets `A, B ⊆ V` *touch* in `G` if they intersect or some edge of `G` joins a
vertex of `A` to a vertex of `B`. -/
@[expose] def Touches (G : SimpleGraph V) (A B : Set V) : Prop :=
  (A ∩ B).Nonempty ∨ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

/-- Symmetry of `Touches`. -/
theorem Touches.symm {G : SimpleGraph V} {A B : Set V} (h : Touches G A B) :
    Touches G B A :=
  h.elim (fun ⟨v, hvA, hvB⟩ ↦ Or.inl ⟨v, hvB, hvA⟩)
    (fun ⟨x, hx, y, hy, hadj⟩ ↦ Or.inr ⟨y, hy, x, hx, hadj.symm⟩)

/-- A family `ℬ : Set (Set V)` is a *bramble* in `G` if every `B ∈ ℬ` induces a connected subgraph
of `G` and every pair of members touches in `G`. -/
@[expose] def IsBramble (G : SimpleGraph V) (ℬ : Set (Set V)) : Prop :=
  (∀ B ∈ ℬ, (G.induce B).Connected) ∧ ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, Touches G B₁ B₂

/-- Every member of a bramble induces a connected subgraph of `G`. -/
theorem IsBramble.connected_of_mem {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ)
    {B : Set V} (hB : B ∈ ℬ) : (G.induce B).Connected :=
  hℬ.1 B hB

/-- Every member of a bramble is nonempty. -/
theorem IsBramble.nonempty_of_mem {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ)
    {B : Set V} (hB : B ∈ ℬ) : B.Nonempty :=
  let ⟨⟨v, hv⟩⟩ := (hℬ.connected_of_mem hB).nonempty
  ⟨v, hv⟩

/-- Any two members of a bramble touch in `G`. -/
theorem IsBramble.touches {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ)
    {B₁ B₂ : Set V} (h₁ : B₁ ∈ ℬ) (h₂ : B₂ ∈ ℬ) : Touches G B₁ B₂ :=
  hℬ.2 B₁ h₁ B₂ h₂

/-- The empty collection `∅` is a bramble in every graph `G`. -/
theorem isBramble_empty (G : SimpleGraph V) : IsBramble G ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- For every vertex `v : V`, `{{v}}` is a bramble in `G`. -/
theorem isBramble_singleton_singleton (G : SimpleGraph V) (v : V) : IsBramble G {{v}} :=
  ⟨by rintro _ rfl; exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩,
   by rintro _ rfl _ rfl; exact Or.inl ⟨v, rfl, rfl⟩⟩

/-- A vertex subset `S : Set V` *covers* (or *hits*) `ℬ : Set (Set V)` if `S` intersects every
`B ∈ ℬ`. -/
@[expose] def IsBrambleCover (ℬ : Set (Set V)) (S : Set V) : Prop :=
  ∀ B ∈ ℬ, (S ∩ B).Nonempty

/-- Every subset `S` covers the empty family `∅`. -/
theorem isBrambleCover_empty (S : Set V) : IsBrambleCover (∅ : Set (Set V)) S :=
  fun _ h ↦ h.elim

/-- The *order* `brambleOrder ℬ` of a family `ℬ : Set (Set V)` on a finite vertex type `V` is the
minimum `S.ncard` over all hitting sets `S` of `ℬ`. -/
noncomputable def brambleOrder [Finite V] (ℬ : Set (Set V)) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, IsBrambleCover ℬ S ∧ (Set.toFinite S).toFinset.card = k}

/-- Every hitting set `S` of `ℬ` on a finite vertex type `V` bounds `brambleOrder ℬ` from above by
`S.ncard`. -/
theorem IsBrambleCover.brambleOrder_le_ncard [Finite V] {ℬ : Set (Set V)} {S : Set V}
    (hS : IsBrambleCover ℬ S) : brambleOrder ℬ ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm⟩

/-- Every bramble `ℬ` on a finite vertex type `V` admits a hitting set achieving `brambleOrder ℬ`.
-/
theorem IsBramble.exists_isBrambleCover_ncard_eq [Finite V] {G : SimpleGraph V}
    {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ) :
    ∃ S : Set V, IsBrambleCover ℬ S ∧ S.ncard = brambleOrder ℬ :=
  let ⟨S, hS, hcard⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ S : Set V, IsBrambleCover ℬ S ∧ (Set.toFinite S).toFinset.card = k})
    ⟨(Set.toFinite (Set.univ : Set V)).toFinset.card, Set.univ,
      fun _ hB ↦ let ⟨v, hv⟩ := hℬ.nonempty_of_mem hB; ⟨v, Set.mem_univ v, hv⟩, rfl⟩
  ⟨S, hS, (Set.ncard_eq_toFinset_card S (Set.toFinite S)).trans hcard⟩

/-- Characterization of `brambleOrder ℬ ≤ k` for a bramble `ℬ` on a finite vertex type `V`. -/
theorem IsBramble.brambleOrder_le_iff [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) {k : ℕ} :
    brambleOrder ℬ ≤ k ↔ ∃ S : Set V, IsBrambleCover ℬ S ∧ S.ncard ≤ k :=
  ⟨fun hle ↦ let ⟨S, hS, hcard⟩ := hℬ.exists_isBrambleCover_ncard_eq; ⟨S, hS, hcard ▸ hle⟩,
   fun ⟨_, hS, hcard⟩ ↦ hS.brambleOrder_le_ncard.trans hcard⟩

/-- The empty collection on a finite vertex type `V` has bramble order `0`. -/
@[simp]
theorem brambleOrder_empty [Finite V] : brambleOrder (∅ : Set (Set V)) = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using (isBrambleCover_empty (∅ : Set V)).brambleOrder_le_ncard

private lemma brambleOrder_singleton_singleton [Finite V] (v : V) :
    brambleOrder ({{v}} : Set (Set V)) = 1 := by
  have hcov : IsBrambleCover ({{v}} : Set (Set V)) {v} := by rintro _ rfl; exact ⟨v, rfl, rfl⟩
  refine le_antisymm (by simpa using hcov.brambleOrder_le_ncard) ?_
  obtain ⟨S, hS, hcard⟩ :=
    (isBramble_singleton_singleton (⊤ : SimpleGraph V) v).exists_isBrambleCover_ncard_eq
  rw [← hcard]
  obtain ⟨x, hxS, -⟩ := hS {v} rfl
  exact (Set.ncard_pos (Set.toFinite S)).mpr ⟨x, hxS⟩

/-- The *bramble number* `brambleNumber G` of a finite simple graph `G : SimpleGraph V` is the
supremum of `brambleOrder ℬ` over all brambles `ℬ` in `G`. -/
noncomputable def brambleNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup (brambleOrder '' {ℬ : Set (Set V) | IsBramble G ℬ})

private lemma bddAbove_brambleOrder_image [Finite V] (G : SimpleGraph V) :
    BddAbove (brambleOrder '' {ℬ : Set (Set V) | IsBramble G ℬ}) := by
  refine ⟨Nat.card V, ?_⟩
  rintro _ ⟨ℬ, hℬ, rfl⟩
  have huniv : IsBrambleCover ℬ Set.univ :=
    fun _ hB ↦ let ⟨v, hv⟩ := hℬ.nonempty_of_mem hB; ⟨v, Set.mem_univ v, hv⟩
  simpa using huniv.brambleOrder_le_ncard

/-- Every bramble `ℬ` in a finite simple graph `G` has `brambleOrder ℬ ≤ brambleNumber G`. -/
theorem IsBramble.brambleOrder_le_brambleNumber [Finite V] {G : SimpleGraph V}
    {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ) : brambleOrder ℬ ≤ brambleNumber G :=
  le_csSup (bddAbove_brambleOrder_image G) ⟨ℬ, hℬ, rfl⟩

private lemma exists_isBramble_brambleOrder_eq_brambleNumber [Finite V] (G : SimpleGraph V) :
    ∃ ℬ : Set (Set V), IsBramble G ℬ ∧ brambleOrder ℬ = brambleNumber G :=
  Nat.sSup_mem (s := brambleOrder '' {ℬ : Set (Set V) | IsBramble G ℬ})
    ⟨brambleOrder (∅ : Set (Set V)), ∅, isBramble_empty G, rfl⟩
    (bddAbove_brambleOrder_image G)

private lemma one_le_brambleNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ brambleNumber G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (brambleOrder_singleton_singleton v) ▸
    (isBramble_singleton_singleton G v).brambleOrder_le_brambleNumber

/-- By Helly's subtree theorem, every tree decomposition `(T, X)` of `G` contains a bag `X t`
covering any finite bramble `ℬ` in `G`. -/
theorem IsTreeDecomposition.exists_bag_isBrambleCover {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) (hfin : ℬ.Finite) :
    ∃ t : I, IsBrambleCover ℬ (X t) := by
  have : Finite ℬ := hfin.to_subtype
  obtain ⟨t, ht⟩ := hTD.isTree.iInter_nonempty_of_preconnected
    (F := fun B : ℬ ↦ bagFiber X B.1)
    (fun B ↦ (hTD.connected_bagFiber (hℬ.connected_of_mem B.2)).preconnected)
    (fun B₁ B₂ ↦ hTD.bagFiber_inter_nonempty (hℬ.touches B₁.2 B₂.2))
  exact ⟨t, fun B hB ↦ Set.mem_iInter.mp ht ⟨B, hB⟩⟩

/-- **Weak Seymour–Thomas Duality (per-bramble)**: every bramble `ℬ` in a finite graph `G` has
`brambleOrder ℬ ≤ G.treewidth + 1`. -/
theorem IsBramble.brambleOrder_le_treewidth_add_one [Finite V] {G : SimpleGraph V}
    {ℬ : Set (Set V)} (hℬ : IsBramble G ℬ) : brambleOrder ℬ ≤ G.treewidth + 1 := by
  obtain ⟨_, _, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  obtain ⟨t, ht⟩ := IsTreeDecomposition.exists_bag_isBrambleCover hTD hℬ (Set.toFinite ℬ)
  exact ht.brambleOrder_le_ncard.trans (hbags t).2

/-- **Weak Seymour–Thomas Duality**: for every finite simple graph `G`,
`brambleNumber G ≤ G.treewidth + 1`. -/
theorem brambleNumber_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    brambleNumber G ≤ G.treewidth + 1 :=
  csSup_le ⟨brambleOrder (∅ : Set (Set V)), ∅, isBramble_empty G, rfl⟩
    (by rintro _ ⟨ℬ, hℬ, rfl⟩; exact hℬ.brambleOrder_le_treewidth_add_one)

end BramblesAndWeakDuality

/-! ### 3. Strong Seymour–Thomas Bramble–Treewidth Duality -/

section SeymourThomasDuality

variable {V I : Type*}

/-- A tree decomposition `(T, X)` of `G` is *`ℬ`-admissible of bound `k`* if every bag `X t`
covering `ℬ` is finite of cardinality at most `k`. -/
@[expose] def IsBrambleAdmissible (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (ℬ : Set (Set V)) (k : ℕ) : Prop :=
  G.IsTreeDecomposition T X ∧
    ∀ t : I, IsBrambleCover ℬ (X t) → (X t).Finite ∧ (X t).ncard ≤ k

private lemma isBrambleAdmissible_of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {ℬ : Set (Set V)} {k : ℕ} (h : IsBrambleAdmissible G T X ℬ k) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (X' : Fin n → Set V),
      IsBrambleAdmissible G T' X' ℬ k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, T.comap e, X ∘ e, ?_, fun t ht ↦ h.2 (e t) ht⟩
  exact h.1.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }

private lemma isTree_pathGraph_two : (pathGraph 2).IsTree := by
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, isAcyclic_pathGraph 2⟩
  fin_cases a <;> fin_cases b
  · exact .refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact .refl _

private lemma connected_induce_walk_support {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : (G.induce {z : V | z ∈ p.support}).Connected := by
  classical
  let S : Set V := {z : V | z ∈ p.support}
  have to_u : ∀ z : S, (G.induce S).Reachable ⟨u, p.start_mem_support⟩ z := fun ⟨z, hz⟩ ↦
    ⟨(p.takeUntil z hz).induce S fun _ hx ↦ Walk.support_takeUntil_subset_support p hz hx⟩
  exact (connected_iff _).mpr ⟨fun a b ↦ (to_u a).symm.trans (to_u b), ⟨⟨u, p.start_mem_support⟩⟩⟩

private lemma connected_induce_component_supp (G : SimpleGraph V) (U : Set V)
    (C : (G.induce U).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have : Nonempty (Subtype.val '' C.supp) := ⟨⟨x₀.1, x₀, hx₀, rfl⟩⟩
  refine ⟨fun ⟨_, x, hx, hu⟩ ⟨_, y, hy, hv⟩ ↦ ?_⟩
  subst hu hv
  have hreach : (G.induce U).Reachable x y :=
    ConnectedComponent.exact (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : U} (q : (G.induce U).Walk a b) (ha : a ∈ C.supp),
      ∃ hb : b ∈ C.supp,
        (G.induce (Subtype.val '' C.supp)).Reachable ⟨a.1, a, ha, rfl⟩ ⟨b.1, b, hb, rfl⟩ := by
    intro a b q ha
    induction q with
    | nil => exact ⟨ha, Reachable.refl _⟩
    | @cons a a' _ hadj _ ih =>
      have ha' : a' ∈ C.supp := by
        rw [C.mem_supp_iff] at ha ⊢
        exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans ha
      obtain ⟨hb, hrb⟩ := ih ha'
      have hadj' : (G.induce (Subtype.val '' C.supp)).Adj
          ⟨a.1, a, ha, rfl⟩ ⟨a'.1, a', ha', rfl⟩ := hadj
      exact ⟨hb, hadj'.reachable.trans hrb⟩
  exact (hwalk p hx).2

private lemma exists_mem_of_walk_component_to_notMem {G : SimpleGraph V} {X : Set V}
    {C : (G.induce Xᶜ).ConnectedComponent} {u v : V} (q : G.Walk u v)
    (hu : u ∈ Subtype.val '' C.supp) (hv : v ∉ Subtype.val '' C.supp) :
    ∃ w ∈ q.support, w ∈ X := by
  by_contra hno
  push Not at hno
  have hsub : ∀ w ∈ q.support, w ∈ Xᶜ := fun w hw ↦ hno w hw
  let q' : (G.induce Xᶜ).Walk ⟨u, hsub u q.start_mem_support⟩ ⟨v, hsub v q.end_mem_support⟩ :=
    q.induce Xᶜ hsub
  obtain ⟨⟨u', hu'X⟩, hu'C, hu'eq⟩ := hu
  have hu_eq : (⟨u, hsub u q.start_mem_support⟩ : ↥Xᶜ) = ⟨u', hu'X⟩ := Subtype.ext hu'eq.symm
  have hmk : (G.induce Xᶜ).connectedComponentMk ⟨v, hsub v q.end_mem_support⟩ = C := by
    rw [← (C.mem_supp_iff ⟨u', hu'X⟩).mp hu'C, ← hu_eq]
    exact (ConnectedComponent.eq.mpr ⟨q'⟩).symm
  exact hv ⟨⟨v, hsub v q.end_mem_support⟩, (C.mem_supp_iff _).mpr hmk, rfl⟩

private def IsCompDecomp (G : SimpleGraph V) (X U : Set V) (ℬ : Set (Set V))
    (k : ℕ) {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) (W : Fin n → Set V) : Prop :=
  T.IsTree ∧ (∀ t, W t ⊆ X ∪ U) ∧ W r = X ∧ (X ∪ U ⊆ ⋃ t, W t) ∧
    (∀ ⦃u v : V⦄, u ∈ X ∪ U → v ∈ X ∪ U → G.Adj u v → ∃ t, u ∈ W t ∧ v ∈ W t) ∧
    (∀ v ∈ X ∪ U, (T.induce {t | v ∈ W t}).Preconnected) ∧
    (∀ t, IsBrambleCover ℬ (W t) → (W t).Finite ∧ (W t).ncard ≤ k)

private lemma isCompDecomp_nonTouching [Finite V] {G : SimpleGraph V} {X U : Set V}
    {ℬ : Set (Set V)} {k : ℕ} (hX_le : X.ncard ≤ k)
    {B₀ : Set V} (hB₀ : B₀ ∈ ℬ) (hnot : ¬ Touches G U B₀) :
    let W : Fin 2 → Set V := fun
      | 0 => X
      | 1 => U ∪ (X \ B₀)
    IsCompDecomp G X U ℬ k (pathGraph 2) 0 W := by
  intro W
  have hU_disj_B₀ : Disjoint U B₀ :=
    Set.disjoint_left.mpr fun x hxU hxB ↦ hnot (Or.inl ⟨x, hxU, hxB⟩)
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  refine ⟨isTree_pathGraph_two, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · exact Set.subset_union_left
    · exact Set.union_subset Set.subset_union_right
        (Set.sdiff_subset.trans Set.subset_union_left)
  · intro v hv
    simp only [Set.mem_iUnion]
    rcases hv with hvX | hvU
    · exact ⟨0, hvX⟩
    · exact ⟨1, Or.inl hvU⟩
  · intro u v hu hv hadj
    rcases hu with huX | huU <;> rcases hv with hvX | hvU
    · exact ⟨0, huX, hvX⟩
    · have hu_notB : u ∉ B₀ := fun huB ↦ hnot (Or.inr ⟨v, hvU, u, huB, hadj.symm⟩)
      exact ⟨1, Or.inr ⟨huX, hu_notB⟩, Or.inl hvU⟩
    · have hv_notB : v ∉ B₀ := fun hvB ↦ hnot (Or.inr ⟨u, huU, v, hvB, hadj⟩)
      exact ⟨1, Or.inl huU, Or.inr ⟨hvX, hv_notB⟩⟩
    · exact ⟨1, Or.inl huU, Or.inl hvU⟩
  · intro v _ ⟨a, _⟩ ⟨b, _⟩
    fin_cases a <;> fin_cases b
    · exact .refl _
    · exact Adj.reachable h01
    · exact Adj.reachable h01.symm
    · exact .refl _
  · intro t hcov
    fin_cases t
    · exact ⟨Set.toFinite _, hX_le⟩
    · exfalso
      obtain ⟨w, hwW, hwB⟩ := hcov B₀ hB₀
      rcases hwW with hwU | ⟨_, hw_notB⟩
      · exact Set.disjoint_left.mp hU_disj_B₀ hwU hwB
      · exact hw_notB hwB

private lemma isCompDecomp_touching [Finite V] {G : SimpleGraph V} {X : Set V}
    {C : (G.induce Xᶜ).ConnectedComponent} {ℬ : Set (Set V)} {k : ℕ}
    (hℬ : IsBramble G ℬ) (hX_cov : IsBrambleCover ℬ X)
    (hX_ord : X.ncard = brambleOrder ℬ) (hX_le : X.ncard ≤ k)
    {n : ℕ} {T : SimpleGraph (Fin n)} {V_bag : Fin n → Set V}
    (hAdm : IsBrambleAdmissible G T V_bag (insert (Subtype.val '' C.supp) ℬ) k)
    {t₀ : Fin n} (ht₀_cov : IsBrambleCover ℬ (V_bag t₀))
    (ht₀_disj : Disjoint (V_bag t₀) (Subtype.val '' C.supp)) :
    let U : Set V := Subtype.val '' C.supp
    let S : V → Set (Fin n) := fun x ↦
      {t : Fin n | ∀ F : Set (Fin n), (T.induce F).Preconnected →
        t₀ ∈ F → (∀ u, x ∈ V_bag u → u ∈ F) → t ∈ F}
    let W : Fin n → Set V := fun t ↦ (V_bag t ∩ U) ∪ {x ∈ X | t ∈ S x}
    IsCompDecomp G X U ℬ k T t₀ W := by
  classical
  intro U S W
  have hTD : G.IsTreeDecomposition T V_bag := hAdm.1
  have hT : T.IsTree := hTD.isTree
  have hXU_disj : Disjoint X U := Set.disjoint_left.mpr fun _ hxX ⟨⟨_, hyc⟩, _, rfl⟩ ↦
    hyc hxX
  have ht₀_S (x : V) : t₀ ∈ S x := fun _ _ ht₀ _ ↦ ht₀
  have hV_sub_S (u : V) (t : Fin n) (hx : u ∈ V_bag t) : t ∈ S u :=
    fun _ _ _ hF ↦ hF t hx
  have hS_preconn (x : V) : (T.induce (S x)).Preconnected := by
    rw [hT.preconnected_induce_iff_forall_isPath_subset]
    intro u v hu hv p hp w hw F hF ht₀ hFx
    exact (hT.preconnected_induce_iff_forall_isPath_subset.mp hF)
      (hu F hF ht₀ hFx) (hv F hF ht₀ hFx) hp hw
  have hsep_ge : ∀ Sep : Set V, G.IsABSeparator X (V_bag t₀) Sep → X.ncard ≤ Sep.ncard := by
    intro Sep hSep
    rw [hX_ord]
    refine IsBrambleCover.brambleOrder_le_ncard fun B hB ↦ ?_
    obtain ⟨a, haX, haB⟩ := hX_cov B hB
    obtain ⟨b, hbV, hbB⟩ := ht₀_cov B hB
    obtain ⟨p⟩ := (hℬ.connected_of_mem hB).preconnected ⟨a, haB⟩ ⟨b, hbB⟩
    let ι : G.induce B →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
    obtain ⟨z, hz_supp, hz_sep⟩ := hSep haX hbV (p.map ι)
    rw [Walk.support_map, List.mem_map] at hz_supp
    obtain ⟨⟨z', hz'B⟩, _, rfl⟩ := hz_supp
    exact ⟨z', hz_sep, hz'B⟩
  obtain ⟨a, b, p, haX, hbV, hp_path, hp_disj⟩ :=
    G.exists_disjoint_paths_menger X (V_bag t₀) X.ncard hsep_ge
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    exact hp_disj i j hne (a i) (Walk.start_mem_support (p i))
      (by rw [hij]; exact Walk.start_mem_support (p j))
  have ha_surj : ∀ x ∈ X, ∃ i : Fin X.ncard, a i = x := by
    let _ : Fintype V := Fintype.ofFinite V
    have hXfin : X.Finite := Set.toFinite X
    let sX : Finset V := hXfin.toFinset
    have hcard_eq : Fintype.card (Fin X.ncard) = Fintype.card sX := by
      rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card X hXfin]
    let f : Fin X.ncard → sX := fun i ↦ ⟨a i, hXfin.mem_toFinset.mpr (haX i)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ ha_inj (congrArg Subtype.val hij)
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
    intro x hxX
    obtain ⟨i, hi⟩ := hf_surj ⟨x, hXfin.mem_toFinset.mpr hxX⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hp_inter_X : ∀ (i : Fin X.ncard) {z : V}, z ∈ (p i).support → z ∈ X → z = a i := by
    intro i z hz hzX
    obtain ⟨j, hj⟩ := ha_surj z hzX
    by_cases hij : i = j
    · exact hj.symm.trans (congrArg a hij.symm)
    · exact False.elim (hp_disj i j hij z hz (by rw [← hj]; exact Walk.start_mem_support (p j)))
  have hp_disj_U : ∀ i : Fin X.ncard, ∀ z ∈ (p i).support, z ∉ U := by
    intro i z hz hzU
    have hb_notU : b i ∉ U := Set.disjoint_left.mp ht₀_disj (hbV i)
    let q := (p i).dropUntil z hz
    obtain ⟨w, hwq, hwX⟩ := exists_mem_of_walk_component_to_notMem q hzU hb_notU
    have hwp : w ∈ (p i).support := Walk.support_dropUntil_subset_support _ _ hwq
    have hwa : w = a i := hp_inter_X i hwp hwX
    have hza_ne : z ≠ a i := fun h ↦
      Set.disjoint_left.mp hXU_disj (by rw [h]; exact haX i) hzU
    have hnodup : (p i).support.Nodup := (hp_path i).support_nodup
    rw [← Walk.take_spec (p i) hz, Walk.support_append, List.nodup_append] at hnodup
    have hcons : ∀ {u v : V} (w : G.Walk u v), w.support = u :: w.support.tail := by
      intro u v w; cases w <;> rfl
    have hq_cons : q.support = z :: q.support.tail := hcons q
    have hwa_tail : a i ∈ q.support.tail := by
      have hwq' : a i ∈ q.support := hwa ▸ hwq
      rw [hq_cons] at hwq'
      exact (List.mem_cons.mp hwq').resolve_left hza_ne.symm
    exact hnodup.2.2 (a i) (Walk.start_mem_support ((p i).takeUntil z hz))
      (a i) hwa_tail rfl
  have hbag_hits_path : ∀ (i : Fin X.ncard) {t : Fin n}, t ∈ S (a i) →
      ∃ y ∈ V_bag t, y ∈ (p i).support := by
    intro i t htS
    let P_set : Set V := {z : V | z ∈ (p i).support}
    let F : Set (Fin n) := bagFiber V_bag P_set
    have hF_preconn : (T.induce F).Preconnected :=
      (hTD.connected_bagFiber (connected_induce_walk_support (p i))).preconnected
    have ht₀F : t₀ ∈ F := ⟨b i, hbV i, Walk.end_mem_support (p i)⟩
    have hFx : ∀ u, a i ∈ V_bag u → u ∈ F := fun u hu ↦ ⟨a i, hu, Walk.start_mem_support (p i)⟩
    obtain ⟨y, hyV, hyP⟩ := htS F hF_preconn ht₀F hFx
    exact ⟨y, hyV, hyP⟩
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rintro v (⟨_, hvU⟩ | ⟨hvX, _⟩)
    · exact Or.inr hvU
    · exact Or.inl hvX
  · ext v
    simp only [W, Set.mem_union, Set.mem_inter_iff, Set.mem_sep_iff]
    constructor
    · rintro (⟨hvV, hvU⟩ | ⟨hvX, _⟩)
      · exact False.elim (Set.disjoint_left.mp ht₀_disj hvV hvU)
      · exact hvX
    · intro hvX
      exact Or.inr ⟨hvX, ht₀_S v⟩
  · rintro v (hvX | hvU)
    · exact Set.mem_iUnion.mpr ⟨t₀, Or.inr ⟨hvX, ht₀_S v⟩⟩
    · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
      exact Set.mem_iUnion.mpr ⟨t, Or.inl ⟨ht, hvU⟩⟩
  · intro u v hu hv hadj
    rcases hu with huX | huU <;> rcases hv with hvX | hvU
    · exact ⟨t₀, Or.inr ⟨huX, ht₀_S u⟩, Or.inr ⟨hvX, ht₀_S v⟩⟩
    · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨t, Or.inr ⟨huX, hV_sub_S u t htu⟩, Or.inl ⟨htv, hvU⟩⟩
    · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨t, Or.inl ⟨htu, huU⟩, Or.inr ⟨hvX, hV_sub_S v t htv⟩⟩
    · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨t, Or.inl ⟨htu, huU⟩, Or.inl ⟨htv, hvU⟩⟩
  · rintro v (hvX | hvU)
    · have hnotU : v ∉ U := fun hvU ↦ Set.disjoint_left.mp hXU_disj hvX hvU
      have hset : {t : Fin n | v ∈ W t} = S v := by
        ext t
        simp only [W, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun hU ↦ False.elim (hnotU hU.2)) (fun hS ↦ hS.2),
          fun hS ↦ Or.inr ⟨hvX, hS⟩⟩
      change (T.induce {t : Fin n | v ∈ W t}).Preconnected
      rw [hset]
      exact hS_preconn v
    · have hnotX : v ∉ X := fun hvX ↦ Set.disjoint_left.mp hXU_disj hvX hvU
      have hset : {t : Fin n | v ∈ W t} = {t : Fin n | v ∈ V_bag t} := by
        ext t
        simp only [W, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun hV ↦ hV.1) (fun hX ↦ False.elim (hnotX hX.1)),
          fun hV ↦ Or.inl ⟨hV, hvU⟩⟩
      change (T.induce {t : Fin n | v ∈ W t}).Preconnected
      rw [hset]
      exact hTD.preconnected_fiber v
  · intro t hW_cov
    refine ⟨Set.toFinite _, ?_⟩
    by_cases hV_hitU : (V_bag t ∩ U).Nonempty
    · have hV_cov : IsBrambleCover (insert U ℬ) (V_bag t) := by
        rintro B (rfl | hB)
        · exact hV_hitU
        · obtain ⟨z, hzW, hzB⟩ := hW_cov B hB
          rcases hzW with ⟨hzV, _⟩ | ⟨_, hzS⟩
          · exact ⟨z, hzV, hzB⟩
          · let F : Set (Fin n) := bagFiber V_bag B
            have hF_preconn : (T.induce F).Preconnected :=
              (hTD.connected_bagFiber (hℬ.connected_of_mem hB)).preconnected
            have ht₀F : t₀ ∈ F := ht₀_cov B hB
            have hFz : ∀ u, z ∈ V_bag u → u ∈ F := fun u hu ↦ ⟨z, hu, hzB⟩
            exact hzS F hF_preconn ht₀F hFz
      have hV_card : (V_bag t).ncard ≤ k := (hAdm.2 t hV_cov).2
      let A_t : Set V := {x ∈ X | t ∈ S x}
      have hA_le : A_t.ncard ≤ (V_bag t \ U).ncard := by
        let pick : V → V := fun x ↦
          if hx : x ∈ X ∧ t ∈ S x then
            let i := (ha_surj x hx.1).choose
            have hi : a i = x := (ha_surj x hx.1).choose_spec
            (hbag_hits_path i (hi ▸ hx.2)).choose
          else x
        have hpick_spec {x : V} (hx : x ∈ A_t) :
            let i := (ha_surj x hx.1).choose
            pick x ∈ V_bag t ∧ pick x ∈ (p i).support := by
          dsimp only [pick]
          split_ifs with h
          · have hi : a (ha_surj x hx.1).choose = x := (ha_surj x hx.1).choose_spec
            have hS : t ∈ S (a (ha_surj x hx.1).choose) := by rw [hi]; exact hx.2
            exact (hbag_hits_path (ha_surj x hx.1).choose hS).choose_spec
          · exact (h hx).elim
        have hmaps : ∀ x ∈ A_t, pick x ∈ V_bag t \ U := fun x hx ↦ by
          have hspec := hpick_spec hx
          exact ⟨hspec.1, hp_disj_U _ _ hspec.2⟩
        have hinj : Set.InjOn pick A_t := fun x₁ hx₁ x₂ hx₂ heq ↦ by
          let i₁ := (ha_surj x₁ hx₁.1).choose
          let i₂ := (ha_surj x₂ hx₂.1).choose
          have hi₁ : a i₁ = x₁ := (ha_surj x₁ hx₁.1).choose_spec
          have hi₂ : a i₂ = x₂ := (ha_surj x₂ hx₂.1).choose_spec
          have h1 := (hpick_spec hx₁).2
          have h2 := heq ▸ (hpick_spec hx₂).2
          have hi_eq : i₁ = i₂ := by
            by_contra hne
            exact hp_disj i₁ i₂ hne (pick x₁) h1 h2
          rw [← hi₁, ← hi₂, hi_eq]
        exact Set.ncard_le_ncard_of_injOn pick hmaps hinj (Set.toFinite _)
      have hsplit : (V_bag t ∩ U).ncard + (V_bag t \ U).ncard = (V_bag t).ncard :=
        Set.ncard_inter_add_ncard_sdiff_eq_ncard (V_bag t) U (Set.toFinite _)
      have hW_le : (W t).ncard ≤ (V_bag t ∩ U).ncard + A_t.ncard :=
        Set.ncard_union_le (V_bag t ∩ U) A_t
      omega
    · have hV_empty : V_bag t ∩ U = ∅ := Set.not_nonempty_iff_eq_empty.mp hV_hitU
      have hW_sub : W t ⊆ X := by
        intro v hv
        rcases hv with hvU | hvX
        · rw [hV_empty] at hvU; exact hvU.elim
        · exact hvX.1
      exact (Set.ncard_le_ncard hW_sub (Set.toFinite X)).trans hX_le

private def glueTree {Comp : Type*} {nC : Comp → ℕ}
    (TC : ∀ C, SimpleGraph (Fin (nC C))) (rC : ∀ C, Fin (nC C)) :
    SimpleGraph (Option (Σ C : Comp, Fin (nC C))) where
  Adj
    | none, some ⟨C, t⟩ => t = rC C
    | some ⟨C, t⟩, none => t = rC C
    | some ⟨C₁, t₁⟩, some ⟨C₂, t₂⟩ => ∃ h : C₁ = C₂, (TC C₂).Adj (h ▸ t₁) t₂
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨C₁, t₁⟩) (_ | ⟨C₂, t₂⟩) hadj
    · exact hadj
    · exact hadj
    · exact hadj
    · rcases hadj with ⟨rfl, h⟩; exact ⟨rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨C, t⟩) hadj
    · exact hadj
    · rcases hadj with ⟨w, h⟩
      rw [show w = rfl from rfl] at h
      exact (TC C).ne_of_adj h rfl⟩

private lemma walk_dropLast_same_comp {Comp : Type*} {nC : Comp → ℕ}
    {TC : ∀ C, SimpleGraph (Fin (nC C))} {rC : ∀ C, Fin (nC C)} :
    ∀ {u v : Option (Σ C : Comp, Fin (nC C))}
      (q : (glueTree TC rC).Walk u v),
      (∀ z ∈ q.support.dropLast, z ≠ none) →
      ∀ {C₁ t₁ C₂ t₂}, u = some ⟨C₁, t₁⟩ → q.penultimate = some ⟨C₂, t₂⟩ → C₁ = C₂ := by
  intro u v q hdrop C₁ t₁ C₂ t₂ hu hpen
  induction q generalizing C₁ t₁ with
  | nil =>
    rw [hu] at hpen
    exact congrArg Sigma.fst (Option.some.inj hpen)
  | @cons a b c hadj q' ih =>
    cases q' with
    | nil =>
      change a = some ⟨C₂, t₂⟩ at hpen
      rw [hu] at hpen
      exact congrArg Sigma.fst (Option.some.inj hpen)
    | @cons b d c' hadj' q'' =>
      have hne_q'' : q''.support ≠ [] := Walk.support_ne_nil q''
      have hne_cons : (Walk.cons hadj' q'').support ≠ [] := Walk.support_ne_nil _
      have h_drop_eq :
          (Walk.cons hadj (Walk.cons hadj' q'')).support.dropLast =
            a :: (Walk.cons hadj' q'').support.dropLast := by
        change (a :: (Walk.cons hadj' q'').support).dropLast = _
        exact List.dropLast_cons_of_ne_nil hne_cons
      have h_q'_drop_eq :
          (Walk.cons hadj' q'').support.dropLast = b :: q''.support.dropLast := by
        change (b :: q''.support).dropLast = _
        exact List.dropLast_cons_of_ne_nil hne_q''
      have hb_mem : b ∈ (Walk.cons hadj (Walk.cons hadj' q'')).support.dropLast := by
        rw [h_drop_eq, h_q'_drop_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hb_ne : b ≠ none := hdrop b hb_mem
      rcases hb_eq : b with _ | ⟨C', t'⟩
      · exact (hb_ne hb_eq).elim
      · rw [hu, hb_eq] at hadj
        rcases hadj with ⟨hCC', _⟩
        have hdrop' : ∀ z ∈ (Walk.cons hadj' q'').support.dropLast, z ≠ none := fun z hz ↦
          hdrop z (by rw [h_drop_eq]; exact List.mem_cons_of_mem _ hz)
        have hpen' : (Walk.cons hadj' q'').penultimate = some ⟨C₂, t₂⟩ := by
          simpa [Walk.penultimate] using hpen
        exact hCC'.trans (ih hdrop' hb_eq hpen')

private lemma glue_isCompDecomp [Finite V] {G : SimpleGraph V} {X : Set V}
    {ℬ : Set (Set V)} {k : ℕ} (hX_le : X.ncard ≤ k)
    (nC : (G.induce Xᶜ).ConnectedComponent → ℕ)
    (TC : ∀ C, SimpleGraph (Fin (nC C)))
    (rC : ∀ C, Fin (nC C))
    (WC : ∀ C, Fin (nC C) → Set V)
    (hC : ∀ C, IsCompDecomp G X (Subtype.val '' C.supp) ℬ k (TC C) (rC C) (WC C)) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (Z : Fin n → Set V),
      IsBrambleAdmissible G T Z ℬ k := by
  classical
  let Comp := (G.induce Xᶜ).ConnectedComponent
  let I := Option (Σ C : Comp, Fin (nC C))
  have : Finite Comp := inferInstance
  have : Finite I := inferInstance
  let T : SimpleGraph I := glueTree TC rC
  have hT : T.IsTree := by
    refine ⟨?_, ?_⟩
    · have to_none : ∀ a : I, T.Reachable none a := by
        rintro (_ | ⟨C, t⟩)
        · exact .refl _
        · have hadj0 : T.Adj none (some ⟨C, rC C⟩) := rfl
          obtain ⟨p⟩ := (hC C).1.connected (rC C) t
          let φ : TC C →g T :=
            { toFun := fun s ↦ some ⟨C, s⟩
              map_rel' := fun h ↦ ⟨rfl, h⟩ }
          exact hadj0.reachable.trans ⟨p.map φ⟩
      exact (connected_iff _).mpr ⟨fun a b ↦ (to_none a).symm.trans (to_none b), ⟨none⟩⟩
    · intro a c hc
      by_cases hnone : none ∈ c.support
      · have hcr : (c.rotate none hnone).IsCycle := hc.rotate hnone
        have hlen3 : 3 ≤ (c.rotate none hnone).length := hcr.three_le_length
        cases hcr_eq : c.rotate none hnone with
        | nil => exact (hcr.not_nil (by rw [hcr_eq]; exact Walk.Nil.nil)).elim
        | @cons _ v _ hadj1 q =>
          have hv_ne : v ≠ none := (T.ne_of_adj hadj1).symm
          rcases hv_eq : v with _ | ⟨C₁, t₁⟩
          · exact (hv_ne hv_eq).elim
          · rw [hv_eq] at hadj1
            have ht₁ : t₁ = rC C₁ := hadj1
            have hq_not_nil : ¬ q.Nil := by
              intro hnil
              have hq0 : q.length = 0 := Walk.length_eq_zero_iff.mpr hnil
              have hlen3' := hlen3
              rw [hcr_eq, Walk.length_cons] at hlen3'
              omega
            have hq_nodup : q.support.Nodup := by
              have hnodup := hcr.support_nodup
              rw [hcr_eq, Walk.support_cons] at hnodup
              exact hnodup
            have hq_drop : ∀ z ∈ q.support.dropLast, z ≠ none := by
              intro z hz hzn
              subst hzn
              have hlast : q.support.getLast (Walk.support_ne_nil q) = none := by simp
              have hsplit := List.dropLast_append_getLast (Walk.support_ne_nil q)
              rw [hlast] at hsplit
              rw [← hsplit, List.nodup_append] at hq_nodup
              exact hq_nodup.2.2 none hz none (List.mem_singleton.mpr rfl) rfl
            have hadj2 : T.Adj q.penultimate none := by
              have hp := (c.rotate none hnone).adj_penultimate hcr.not_nil
              have hpen_eq : (c.rotate none hnone).penultimate = q.penultimate := by
                rw [hcr_eq]
                cases hq : q with
                | nil => exact (hq_not_nil (by rw [hq]; exact Walk.Nil.nil)).elim
                | cons _ _ => rfl
              rwa [hpen_eq] at hp
            rcases hpen_eq : q.penultimate with _ | ⟨C₂, t₂⟩
            · exact (T.ne_of_adj hadj2) hpen_eq
            · have ht₂ : t₂ = rC C₂ := by rw [hpen_eq] at hadj2; exact hadj2
              have hC_eq : C₁ = C₂ :=
                walk_dropLast_same_comp q hq_drop hv_eq hpen_eq
              have hpen_cr : (c.rotate none hnone).penultimate = some ⟨C₂, t₂⟩ := by
                rw [hcr_eq]
                cases hq : q with
                | nil => exact (hq_not_nil (by rw [hq]; exact Walk.Nil.nil)).elim
                | cons _ _ => simpa [hq] using hpen_eq
              have hsnd_cr : (c.rotate none hnone).snd = some ⟨C₁, t₁⟩ := by
                rw [hcr_eq, Walk.snd_cons, hv_eq]
              have heq_sp :
                  (c.rotate none hnone).snd = (c.rotate none hnone).penultimate := by
                rw [hsnd_cr, hpen_cr, ht₁, ht₂, hC_eq]
              exact hcr.snd_ne_penultimate heq_sp
      · rcases ha_eq : a with _ | ⟨C₀, t₀⟩
        · exact hnone (ha_eq ▸ c.start_mem_support)
        · let S₀ : Set I := {z : I | ∃ t : Fin (nC C₀), z = some ⟨C₀, t⟩}
          have hwalk_S₀ : ∀ {u v : I} (q : T.Walk u v),
              u ∈ S₀ → none ∉ q.support → ∀ z ∈ q.support, z ∈ S₀ := by
            intro u v q hu hno z hz
            induction q with
            | nil =>
              rw [Walk.support_nil, List.mem_singleton] at hz
              exact hz ▸ hu
            | @cons x y w hxy q' ih =>
              have hy_ne : y ≠ none := fun h ↦
                hno (List.mem_cons_of_mem _ (h ▸ q'.start_mem_support))
              rcases hx : x with _ | ⟨Cx, tx⟩
              · exact (hno (hx ▸ Walk.start_mem_support _)).elim
              · rcases hy : y with _ | ⟨Cy, ty⟩
                · exact (hy_ne hy).elim
                · rcases hu with ⟨t', ht'⟩
                  have hCx : Cx = C₀ :=
                    (Sigma.ext_iff.mp (Option.some.inj (hx.symm.trans ht'))).1
                  subst hCx
                  rw [hx, hy] at hxy
                  rcases hxy with ⟨rfl, _⟩
                  rcases List.mem_cons.mp hz with rfl | hzq'
                  · exact ⟨tx, hx⟩
                  · exact ih ⟨ty, hy⟩ (fun h ↦ hno (List.mem_cons_of_mem _ h)) hzq'
          have hc_sub : ∀ z ∈ c.support, z ∈ S₀ :=
            hwalk_S₀ c ⟨t₀, ha_eq⟩ hnone
          let cS := c.induce S₀ hc_sub
          have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hc_sub).symm ▸ hc)
          have hS₀_eq : ∀ {C : Comp} {t : Fin (nC C)}, (some ⟨C, t⟩ : I) ∈ S₀ → C = C₀ := by
            rintro C t ⟨t', ht⟩
            exact (Sigma.ext_iff.mp (Option.some.inj ht)).1
          let f : T.induce S₀ →g TC C₀ :=
            { toFun := fun ⟨z, _⟩ ↦ match z with
                | some ⟨C, t⟩ => if h : C = C₀ then h ▸ t else t₀
                | none => t₀
              map_rel' := by
                rintro ⟨_ | ⟨C₁, t₁⟩, h₁⟩ ⟨_ | ⟨C₂, t₂⟩, h₂⟩ hadj
                · rcases h₁ with ⟨_, h⟩; cases h
                · rcases h₁ with ⟨_, h⟩; cases h
                · rcases h₂ with ⟨_, h⟩; cases h
                · have hC₁ : C₁ = C₀ := hS₀_eq h₁
                  rcases hadj with ⟨rfl, hadj'⟩
                  cases hC₁
                  simp only [↓reduceDIte]
                  exact hadj' }
          have hf_val : ∀ {C : Comp} (t : Fin (nC C)) (h : (some ⟨C, t⟩ : I) ∈ S₀)
              (hC : C = C₀), f ⟨some ⟨C, t⟩, h⟩ = hC ▸ t := fun {C} t _ hC ↦ by
            change (if h' : C = C₀ then h' ▸ t else t₀) = hC ▸ t
            simp only [hC, ↓reduceDIte]
          have hrec : ∀ {A B : Comp} (h : A = B) (x : Fin (nC A)), HEq (h ▸ x) x := by
            rintro A _ rfl x; exact HEq.rfl
          have hfinj : Function.Injective f := by
            rintro ⟨_ | ⟨C₁, t₁⟩, h₁⟩ ⟨_ | ⟨C₂, t₂⟩, h₂⟩ heq
            · rcases h₁ with ⟨_, h⟩; cases h
            · rcases h₁ with ⟨_, h⟩; cases h
            · rcases h₂ with ⟨_, h⟩; cases h
            · have hC₁ : C₁ = C₀ := hS₀_eq h₁
              have hC₂ : C₂ = C₀ := hS₀_eq h₂
              rw [hf_val t₁ h₁ hC₁, hf_val t₂ h₂ hC₂] at heq
              have hheq : HEq t₁ t₂ :=
                (hrec hC₁ t₁).symm.trans ((heq_of_eq heq).trans (hrec hC₂ t₂))
              exact Subtype.ext (congrArg some (Sigma.ext (hC₁.trans hC₂.symm) hheq))
          exact (hC C₀).1.isAcyclic (cS.map f) (hcS.map hfinj)
  let Z : I → Set V := fun
    | none => X
    | some ⟨C, t⟩ => WC C t
  have hAdmI : IsBrambleAdmissible G T Z ℬ k := by
    refine ⟨⟨hT, ?_, ?_, ?_⟩, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hvX : v ∈ X
      · exact ⟨none, hvX⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩
        have hvU : v ∈ Subtype.val '' C.supp :=
          ⟨⟨v, hvX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        obtain ⟨_, ⟨t, rfl⟩, hvt⟩ := (hC C).2.2.2.1 (Or.inr hvU)
        exact ⟨some ⟨C, t⟩, hvt⟩
    · intro u v hadj
      by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
      · exact ⟨none, huX, hvX⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩
        have hvU : v ∈ Subtype.val '' C.supp :=
          ⟨⟨v, hvX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        obtain ⟨t, htu, htv⟩ := (hC C).2.2.2.2.1 (Or.inl huX) (Or.inr hvU) hadj
        exact ⟨some ⟨C, t⟩, htu, htv⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨u, huX⟩
        have huU : u ∈ Subtype.val '' C.supp :=
          ⟨⟨u, huX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        obtain ⟨t, htu, htv⟩ := (hC C).2.2.2.2.1 (Or.inr huU) (Or.inl hvX) hadj
        exact ⟨some ⟨C, t⟩, htu, htv⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨u, huX⟩
        have huU : u ∈ Subtype.val '' C.supp :=
          ⟨⟨u, huX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        have hadj' : (G.induce Xᶜ).Adj ⟨u, huX⟩ ⟨v, hvX⟩ := hadj
        have hmk : (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩ = C :=
          (ConnectedComponent.eq.mpr ⟨hadj'.toWalk⟩).symm
        have hvU : v ∈ Subtype.val '' C.supp :=
          ⟨⟨v, hvX⟩, (C.mem_supp_iff _).mpr hmk, rfl⟩
        obtain ⟨t, htu, htv⟩ := (hC C).2.2.2.2.1 (Or.inr huU) (Or.inr hvU) hadj
        exact ⟨some ⟨C, t⟩, htu, htv⟩
    · intro v
      by_cases hvX : v ∈ X
      · have hv_root : v ∈ Z none := hvX
        have to_none : ∀ a : {t : I | v ∈ Z t},
            (T.induce {t : I | v ∈ Z t}).Reachable ⟨none, hv_root⟩ a := by
          rintro ⟨_ | ⟨C, t⟩, hvt⟩
          · exact .refl _
          · have hv_rC : v ∈ Z (some ⟨C, rC C⟩) := by
              change v ∈ WC C (rC C)
              rw [(hC C).2.2.1]
              exact hvX
            have hadj0 : (T.induce {t : I | v ∈ Z t}).Adj
                ⟨none, hv_root⟩ ⟨some ⟨C, rC C⟩, hv_rC⟩ := rfl
            obtain ⟨p⟩ := (hC C).2.2.2.2.2.1 v (Or.inl hvX)
              ⟨rC C, hv_rC⟩ ⟨t, hvt⟩
            let φ : (TC C).induce {s | v ∈ WC C s} →g T.induce {s | v ∈ Z s} :=
              { toFun := fun ⟨s, hs⟩ ↦ ⟨some ⟨C, s⟩, hs⟩
                map_rel' := fun h ↦ ⟨rfl, h⟩ }
            exact hadj0.reachable.trans ⟨p.map φ⟩
        exact fun a b ↦ (to_none a).symm.trans (to_none b)
      · let C₀ := (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩
        have hvU₀ : v ∈ Subtype.val '' C₀.supp :=
          ⟨⟨v, hvX⟩, (C₀.mem_supp_iff _).mpr rfl, rfl⟩
        rintro ⟨_ | ⟨C₁, t₁⟩, h₁⟩ ⟨_ | ⟨C₂, t₂⟩, h₂⟩
        · exact (hvX h₁).elim
        · exact (hvX h₁).elim
        · exact (hvX h₂).elim
        · have hC₁ : C₁ = C₀ := by
            rcases (hC C₁).2.1 t₁ h₁ with hvX' | ⟨_, hyC₁, rfl⟩
            · exact (hvX hvX').elim
            · exact ((C₁.mem_supp_iff _).mp hyC₁).symm
          have hC₂ : C₂ = C₀ := by
            rcases (hC C₂).2.1 t₂ h₂ with hvX' | ⟨_, hyC₂, rfl⟩
            · exact (hvX hvX').elim
            · exact ((C₂.mem_supp_iff _).mp hyC₂).symm
          subst hC₁ hC₂
          obtain ⟨p⟩ := (hC C₀).2.2.2.2.2.1 v (Or.inr hvU₀) ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
          let φ : (TC C₀).induce {s | v ∈ WC C₀ s} →g T.induce {s | v ∈ Z s} :=
            { toFun := fun ⟨s, hs⟩ ↦ ⟨some ⟨C₀, s⟩, hs⟩
              map_rel' := fun h ↦ ⟨rfl, h⟩ }
          exact ⟨p.map φ⟩
    · rintro (_ | ⟨C, t⟩) hcov
      · exact ⟨Set.toFinite _, hX_le⟩
      · exact (hC C).2.2.2.2.2.2 t hcov
  exact isBrambleAdmissible_of_finite hAdmI

private lemma exists_isBrambleAdmissible_aux [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hord : ∀ ℬ' : Set (Set V), IsBramble G ℬ' → brambleOrder ℬ' ≤ k) :
    ∀ (m : ℕ) (ℬ : Set (Set V)), IsBramble G ℬ →
      (Set.univ : Set (Set V)).ncard - ℬ.ncard = m →
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
        IsBrambleAdmissible G T X ℬ k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ℬ hℬ hm
    classical
    obtain ⟨X, hX_cov, hX_ord⟩ := hℬ.exists_isBrambleCover_ncard_eq
    have hX_le : X.ncard ≤ k := hX_ord.symm ▸ hord ℬ hℬ
    have hX_disj : ∀ C : (G.induce Xᶜ).ConnectedComponent,
        Disjoint X (Subtype.val '' C.supp) := fun C ↦
      Set.disjoint_left.mpr fun _ hxX ⟨⟨_, hyc⟩, _, rfl⟩ ↦ hyc hxX
    let Comp := (G.induce Xᶜ).ConnectedComponent
    have h_ih_comp : ∀ C : Comp, (∀ B ∈ ℬ, Touches G (Subtype.val '' C.supp) B) →
        ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (V_bag : Fin n → Set V),
          IsBrambleAdmissible G T V_bag (insert (Subtype.val '' C.supp) ℬ) k := by
      intro C htouch
      let U : Set V := Subtype.val '' C.supp
      have hU_conn : (G.induce U).Connected := connected_induce_component_supp G Xᶜ C
      have hℬ' : IsBramble G (insert U ℬ) := by
        refine ⟨?_, ?_⟩
        · rintro B (rfl | hB)
          · exact hU_conn
          · exact hℬ.connected_of_mem hB
        · rintro B₁ (rfl | h₁) B₂ (rfl | h₂)
          · obtain ⟨⟨x, hx⟩⟩ := hU_conn.nonempty
            exact Or.inl ⟨x, hx, hx⟩
          · exact htouch B₂ h₂
          · exact (htouch B₁ h₁).symm
          · exact hℬ.touches h₁ h₂
      have hU_notMem : U ∉ ℬ := fun hUℬ ↦ by
        obtain ⟨x, hxX, hxU⟩ := hX_cov U hUℬ
        exact Set.disjoint_left.mp (hX_disj C) hxX hxU
      have hcard_ins : (insert U ℬ).ncard = ℬ.ncard + 1 :=
        Set.ncard_insert_of_notMem hU_notMem (Set.toFinite ℬ)
      have hcard_le : (insert U ℬ).ncard ≤ (Set.univ : Set (Set V)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      have hm' : (Set.univ : Set (Set V)).ncard - (insert U ℬ).ncard < m := by omega
      exact ih _ hm' (insert U ℬ) hℬ' rfl
    by_cases h_early : ∃ (C : Comp) (_ : ∀ B ∈ ℬ, Touches G (Subtype.val '' C.supp) B)
        (n : ℕ) (T : SimpleGraph (Fin n)) (V_bag : Fin n → Set V),
        IsBrambleAdmissible G T V_bag (insert (Subtype.val '' C.supp) ℬ) k ∧
        (∀ t : Fin n, IsBrambleCover ℬ (V_bag t) →
          (V_bag t ∩ Subtype.val '' C.supp).Nonempty)
    · rcases h_early with ⟨C, _, n, T, V_bag, hAdm, hhit⟩
      refine ⟨n, T, V_bag, hAdm.1, fun t ht ↦ hAdm.2 t ?_⟩
      rintro B (rfl | hB)
      · exact hhit t ht
      · exact ht B hB
    · push Not at h_early
      have hcomp_data : ∀ C : Comp, ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : Fin n)
          (W : Fin n → Set V), IsCompDecomp G X (Subtype.val '' C.supp) ℬ k T r W := by
        intro C
        by_cases htouch : ∀ B ∈ ℬ, Touches G (Subtype.val '' C.supp) B
        · obtain ⟨n, T, V_bag, hAdm⟩ := h_ih_comp C htouch
          obtain ⟨t₀, ht₀_cov, ht₀_empty⟩ := h_early C htouch n T V_bag hAdm
          have ht₀_disj : Disjoint (V_bag t₀) (Subtype.val '' C.supp) :=
            Set.disjoint_iff_inter_eq_empty.mpr ht₀_empty
          exact ⟨n, T, t₀, _,
            isCompDecomp_touching hℬ hX_cov hX_ord hX_le hAdm ht₀_cov ht₀_disj⟩
        · push Not at htouch
          obtain ⟨B₀, hB₀, hnot⟩ := htouch
          exact ⟨2, pathGraph 2, 0, _,
            isCompDecomp_nonTouching hX_le hB₀ hnot⟩
      exact glue_isCompDecomp hX_le
        (fun C ↦ (hcomp_data C).choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose_spec.choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose_spec.choose_spec.choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose_spec.choose_spec.choose_spec)

/-- **Bellenbaum–Diestel Bramble-Admissible Tree-Decomposition Lemma**: if every bramble in a
finite simple graph `G` has order at most `k`, then every bramble `ℬ` in `G` admits a finite
`ℬ`-admissible tree decomposition of bound `k`. -/
theorem IsBramble.exists_isBrambleAdmissible [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    {k : ℕ} (hord : ∀ ℬ' : Set (Set V), IsBramble G ℬ' → brambleOrder ℬ' ≤ k)
    (hℬ : IsBramble G ℬ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      IsBrambleAdmissible G T X ℬ k :=
  exists_isBrambleAdmissible_aux G k hord _ ℬ hℬ rfl

/-- **Seymour–Thomas Treewidth–Bramble Equivalence**: for a finite simple graph `G`,
`G.treewidth ≤ k` if and only if every bramble in `G` has order at most `k + 1`. -/
theorem treewidth_le_iff_forall_brambleOrder_le [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treewidth ≤ k ↔ ∀ ℬ : Set (Set V), IsBramble G ℬ → brambleOrder ℬ ≤ k + 1 := by
  refine ⟨fun htw ℬ hℬ ↦ hℬ.brambleOrder_le_treewidth_add_one.trans (Nat.add_le_add_right htw 1),
    fun h ↦ ?_⟩
  obtain ⟨n, T, X, hTD, hbags⟩ := (isBramble_empty G).exists_isBrambleAdmissible h
  exact treewidth_le_iff.mpr ⟨n, T, X, hTD, fun t ↦ hbags t (isBrambleCover_empty _)⟩

/-- **Seymour–Thomas Duality Theorem**: for every nonempty finite simple graph `G`,
`G.treewidth + 1 = brambleNumber G`. -/
theorem treewidth_add_one_eq_brambleNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth + 1 = brambleNumber G := by
  have hpos : 1 ≤ brambleNumber G := one_le_brambleNumber G
  have hweak : brambleNumber G ≤ G.treewidth + 1 := brambleNumber_le_treewidth_add_one G
  have hle : G.treewidth ≤ brambleNumber G - 1 := by
    rw [treewidth_le_iff_forall_brambleOrder_le]
    intro ℬ hℬ
    have hb := hℬ.brambleOrder_le_brambleNumber
    omega
  omega

/-- **Seymour–Thomas Certificate Characterization**: for a nonempty finite simple graph `G`,
`k ≤ G.treewidth` if and only if `G` admits a bramble of order at least `k + 1`. -/
theorem le_treewidth_iff_exists_isBramble [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.treewidth ↔ ∃ ℬ : Set (Set V), IsBramble G ℬ ∧ k + 1 ≤ brambleOrder ℬ := by
  refine ⟨fun hle ↦ ?_, fun ⟨ℬ, hℬ, hord⟩ ↦ ?_⟩
  · obtain ⟨ℬ, hℬ, heq⟩ := exists_isBramble_brambleOrder_eq_brambleNumber G
    have hdu := treewidth_add_one_eq_brambleNumber G
    exact ⟨ℬ, hℬ, by omega⟩
  · have hweak := hℬ.brambleOrder_le_treewidth_add_one
    omega

end SeymourThomasDuality

/-! ### 4. Rectangular Grid Graph and Truncated-Cross Bramble Lower Bound -/

section RectGrid

/-- The $m \times n$ rectangular grid graph on `Fin m × Fin n`, where two vertices are adjacent iff
one coordinate is equal and the other differs by `1`. -/
def rectGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨fun _ _ h ↦ h.elim
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

/-- Adjacency characterization for `rectGridGraph m n`. -/
theorem rectGridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
        (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := Iff.rfl

private def rectGridCross {r : ℕ} (i j : Fin (r - 1)) : Set (Fin r × Fin r) :=
  {u | (u.1.val = i.val ∧ u.2.val < r - 1) ∨ (u.2.val = j.val ∧ u.1.val < r - 1)}

private def rectGridBottomRow (r : ℕ) : Set (Fin r × Fin r) :=
  {u | u.1.val = r - 1 ∧ u.2.val < r - 1}

private def rectGridRightCol (r : ℕ) : Set (Fin r × Fin r) :=
  {u | u.2.val = r - 1}

private lemma reachable_induce_horiz {r k : ℕ} {S : Set (Fin r × Fin r)} (hkr : k ≤ r)
    (i : Fin r) (hmem : ∀ c : ℕ, (hc : c < k) → (i, ⟨c, lt_of_lt_of_le hc hkr⟩) ∈ S)
    (c : ℕ) (hc : c < k) (h0 : 0 < k) :
    ((rectGridGraph r r).induce S).Reachable
      ⟨(i, ⟨0, lt_of_lt_of_le h0 hkr⟩), hmem 0 h0⟩
      ⟨(i, ⟨c, lt_of_lt_of_le hc hkr⟩), hmem c hc⟩ := by
  induction c with
  | zero => exact .refl _
  | succ c ih =>
    have hc' : c < k := Nat.lt_of_succ_lt hc
    have hadj : ((rectGridGraph r r).induce S).Adj
        ⟨(i, ⟨c, lt_of_lt_of_le hc' hkr⟩), hmem c hc'⟩
        ⟨(i, ⟨c + 1, lt_of_lt_of_le hc hkr⟩), hmem (c + 1) hc⟩ :=
      Or.inl ⟨rfl, Or.inl rfl⟩
    exact (ih hc').trans hadj.reachable

private lemma reachable_induce_vert {r k : ℕ} {S : Set (Fin r × Fin r)} (hkr : k ≤ r)
    (j : Fin r) (hmem : ∀ a : ℕ, (ha : a < k) → (⟨a, lt_of_lt_of_le ha hkr⟩, j) ∈ S)
    (a : ℕ) (ha : a < k) (h0 : 0 < k) :
    ((rectGridGraph r r).induce S).Reachable
      ⟨(⟨0, lt_of_lt_of_le h0 hkr⟩, j), hmem 0 h0⟩
      ⟨(⟨a, lt_of_lt_of_le ha hkr⟩, j), hmem a ha⟩ := by
  induction a with
  | zero => exact .refl _
  | succ a ih =>
    have ha' : a < k := Nat.lt_of_succ_lt ha
    have hadj : ((rectGridGraph r r).induce S).Adj
        ⟨(⟨a, lt_of_lt_of_le ha' hkr⟩, j), hmem a ha'⟩
        ⟨(⟨a + 1, lt_of_lt_of_le ha hkr⟩, j), hmem (a + 1) ha⟩ :=
      Or.inr ⟨rfl, Or.inl rfl⟩
    exact (ih ha').trans hadj.reachable

private lemma connected_induce_rectGridCross {r : ℕ} (hr : 2 ≤ r) (i j : Fin (r - 1)) :
    ((rectGridGraph r r).induce (rectGridCross i j)).Connected := by
  have hk : r - 1 ≤ r := Nat.sub_le r 1
  have h0 : 0 < r - 1 := by omega
  let i' : Fin r := ⟨i.val, by omega⟩
  let j' : Fin r := ⟨j.val, by omega⟩
  have hcenter : (i', j') ∈ rectGridCross i j := .inl ⟨rfl, j.isLt⟩
  have hrow : ∀ c : ℕ, (hc : c < r - 1) →
      (i', ⟨c, lt_of_lt_of_le hc hk⟩) ∈ rectGridCross i j := fun _ hc ↦ .inl ⟨rfl, hc⟩
  have hcol : ∀ a : ℕ, (ha : a < r - 1) →
      (⟨a, lt_of_lt_of_le ha hk⟩, j') ∈ rectGridCross i j := fun _ ha ↦ .inr ⟨rfl, ha⟩
  have to_center : ∀ x : rectGridCross i j,
      ((rectGridGraph r r).induce (rectGridCross i j)).Reachable ⟨(i', j'), hcenter⟩ x := by
    rintro ⟨⟨a, b⟩, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · have ha_eq : a = i' := Fin.ext ha
      have hres := (reachable_induce_horiz hk i' hrow j.val j.isLt h0).symm.trans
        (reachable_induce_horiz hk i' hrow b.val hb h0)
      have hsrc : (⟨(i', ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), hrow j.val j.isLt⟩ :
          rectGridCross i j) = ⟨(i', j'), hcenter⟩ := Subtype.ext (Prod.ext rfl rfl)
      have hdst : (⟨(i', ⟨b.val, lt_of_lt_of_le hb hk⟩), hrow b.val hb⟩ :
          rectGridCross i j) = ⟨(a, b), .inl ⟨ha, hb⟩⟩ :=
        Subtype.ext (Prod.ext ha_eq.symm (Fin.ext rfl))
      rwa [hsrc, hdst] at hres
    · have hb_eq : b = j' := Fin.ext hb
      have hres := (reachable_induce_vert hk j' hcol i.val i.isLt h0).symm.trans
        (reachable_induce_vert hk j' hcol a.val ha h0)
      have hsrc : (⟨(⟨i.val, lt_of_lt_of_le i.isLt hk⟩, j'), hcol i.val i.isLt⟩ :
          rectGridCross i j) = ⟨(i', j'), hcenter⟩ := Subtype.ext (Prod.ext rfl rfl)
      have hdst : (⟨(⟨a.val, lt_of_lt_of_le ha hk⟩, j'), hcol a.val ha⟩ :
          rectGridCross i j) = ⟨(a, b), .inr ⟨hb, ha⟩⟩ :=
        Subtype.ext (Prod.ext (Fin.ext rfl) hb_eq.symm)
      rwa [hsrc, hdst] at hres
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (to_center x).symm.trans (to_center y), ⟨⟨(i', j'), hcenter⟩⟩⟩

private lemma connected_induce_rectGridBottomRow {r : ℕ} (hr : 2 ≤ r) :
    ((rectGridGraph r r).induce (rectGridBottomRow r)).Connected := by
  have hk : r - 1 ≤ r := Nat.sub_le r 1
  have h0 : 0 < r - 1 := by omega
  let r' : Fin r := ⟨r - 1, by omega⟩
  have hrow : ∀ c : ℕ, (hc : c < r - 1) →
      (r', ⟨c, lt_of_lt_of_le hc hk⟩) ∈ rectGridBottomRow r := fun _ hc ↦ ⟨rfl, hc⟩
  have to_base : ∀ x : rectGridBottomRow r,
      ((rectGridGraph r r).induce (rectGridBottomRow r)).Reachable
        ⟨(r', ⟨0, lt_of_lt_of_le h0 hk⟩), hrow 0 h0⟩ x := by
    rintro ⟨⟨a, b⟩, ha, hb⟩
    have hres := reachable_induce_horiz hk r' hrow b.val hb h0
    have hdst : (⟨(r', ⟨b.val, lt_of_lt_of_le hb hk⟩), hrow b.val hb⟩ :
        rectGridBottomRow r) = ⟨(a, b), ha, hb⟩ :=
      Subtype.ext (Prod.ext (Fin.ext ha.symm) (Fin.ext rfl))
    rwa [hdst] at hres
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (to_base x).symm.trans (to_base y), ⟨⟨(r', ⟨0, lt_of_lt_of_le h0 hk⟩), hrow 0 h0⟩⟩⟩

private lemma connected_induce_rectGridRightCol {r : ℕ} (hr : 2 ≤ r) :
    ((rectGridGraph r r).induce (rectGridRightCol r)).Connected := by
  have h0 : 0 < r := by omega
  let r' : Fin r := ⟨r - 1, by omega⟩
  have hcol : ∀ a : ℕ, (ha : a < r) → (⟨a, ha⟩, r') ∈ rectGridRightCol r := fun _ _ ↦ rfl
  have to_base : ∀ x : rectGridRightCol r,
      ((rectGridGraph r r).induce (rectGridRightCol r)).Reachable
        ⟨(⟨0, h0⟩, r'), hcol 0 h0⟩ x := by
    rintro ⟨⟨a, b⟩, hb⟩
    have hres := reachable_induce_vert le_rfl r' hcol a.val a.isLt h0
    have hdst : (⟨(⟨a.val, a.isLt⟩, r'), hcol a.val a.isLt⟩ :
        rectGridRightCol r) = ⟨(a, b), hb⟩ :=
      Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hb.symm))
    rwa [hdst] at hres
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (to_base x).symm.trans (to_base y), ⟨⟨(⟨0, h0⟩, r'), hcol 0 h0⟩⟩⟩

private def truncatedCrossBramble (r : ℕ) : Set (Set (Fin r × Fin r)) :=
  {B | ∃ i j : Fin (r - 1), B = rectGridCross i j} ∪ {rectGridBottomRow r, rectGridRightCol r}

private lemma isBramble_truncatedCrossBramble {r : ℕ} (hr : 2 ≤ r) :
    IsBramble (rectGridGraph r r) (truncatedCrossBramble r) := by
  have hcb : ∀ i j : Fin (r - 1),
      Touches (rectGridGraph r r) (rectGridCross i j) (rectGridBottomRow r) :=
    fun i j ↦ Or.inr ⟨(⟨r - 2, by omega⟩, ⟨j.val, by omega⟩),
      .inr ⟨rfl, by dsimp; omega⟩,
      (⟨r - 1, by omega⟩, ⟨j.val, by omega⟩), ⟨rfl, j.isLt⟩,
      .inr ⟨rfl, .inl (by dsimp; omega)⟩⟩
  have hcr : ∀ i j : Fin (r - 1),
      Touches (rectGridGraph r r) (rectGridCross i j) (rectGridRightCol r) :=
    fun i j ↦ Or.inr ⟨(⟨i.val, by omega⟩, ⟨r - 2, by omega⟩),
      .inl ⟨rfl, by dsimp; omega⟩,
      (⟨i.val, by omega⟩, ⟨r - 1, by omega⟩), rfl,
      .inl ⟨rfl, .inl (by dsimp; omega)⟩⟩
  have hbr : Touches (rectGridGraph r r) (rectGridBottomRow r) (rectGridRightCol r) :=
    Or.inr ⟨(⟨r - 1, by omega⟩, ⟨r - 2, by omega⟩),
      ⟨rfl, by dsimp; omega⟩,
      (⟨r - 1, by omega⟩, ⟨r - 1, by omega⟩), rfl,
      .inl ⟨rfl, .inl (by dsimp; omega)⟩⟩
  refine ⟨?_, ?_⟩
  · rintro B (⟨i, j, rfl⟩ | rfl | hB)
    · exact connected_induce_rectGridCross hr i j
    · exact connected_induce_rectGridBottomRow hr
    · rw [Set.mem_singleton_iff] at hB; subst hB; exact connected_induce_rectGridRightCol hr
  · rintro B₁ (⟨i₁, j₁, rfl⟩ | rfl | h₁) B₂ (⟨i₂, j₂, rfl⟩ | rfl | h₂)
    · exact Or.inl ⟨(⟨i₁.val, by omega⟩, ⟨j₂.val, by omega⟩),
        .inl ⟨rfl, j₂.isLt⟩, .inr ⟨rfl, i₁.isLt⟩⟩
    · exact hcb i₁ j₁
    · rw [Set.mem_singleton_iff] at h₂; subst h₂; exact hcr i₁ j₁
    · exact (hcb i₂ j₂).symm
    · exact Or.inl ⟨(⟨r - 1, by omega⟩, ⟨0, by omega⟩),
        ⟨rfl, by dsimp; omega⟩, ⟨rfl, by dsimp; omega⟩⟩
    · rw [Set.mem_singleton_iff] at h₂; subst h₂; exact hbr
    · rw [Set.mem_singleton_iff] at h₁; subst h₁; exact (hcr i₂ j₂).symm
    · rw [Set.mem_singleton_iff] at h₁; subst h₁; exact hbr.symm
    · rw [Set.mem_singleton_iff] at h₁ h₂; subst h₁ h₂
      exact Or.inl ⟨(⟨0, by omega⟩, ⟨r - 1, by omega⟩), rfl, rfl⟩

private lemma le_ncard_of_hits_truncatedCross {r : ℕ} (hr : 2 ≤ r) {H : Set (Fin r × Fin r)}
    (hcross : ∀ i j : Fin (r - 1), (H ∩ rectGridCross i j).Nonempty)
    (hbot : (H ∩ rectGridBottomRow r).Nonempty)
    (hright : (H ∩ rectGridRightCol r).Nonempty) : r + 1 ≤ H.ncard := by
  classical
  let Hright : Set (Fin r × Fin r) := H ∩ rectGridRightCol r
  let Hbot : Set (Fin r × Fin r) := H ∩ rectGridBottomRow r
  let Hint : Set (Fin r × Fin r) := {u ∈ H | u.1.val < r - 1 ∧ u.2.val < r - 1}
  have h1 : 1 ≤ Hright.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hright
  have h2 : 1 ≤ Hbot.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hbot
  have hdisj_rb : Disjoint Hright Hbot := by
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    have hru : u.2.val = r - 1 := hu1.2
    have hbu : u.2.val < r - 1 := hu2.2.2
    omega
  have hdisj_rbi : Disjoint (Hright ∪ Hbot) Hint := by
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hu1 with hr_mem | hb_mem
    · have hru : u.2.val = r - 1 := hr_mem.2
      have hiu : u.2.val < r - 1 := hu2.2.2
      omega
    · have hbu : u.1.val = r - 1 := hb_mem.2.1
      have hiu : u.1.val < r - 1 := hu2.2.1
      omega
  have hsub : (Hright ∪ Hbot) ∪ Hint ⊆ H := by
    rintro u ((hu | hu) | hu) <;> exact hu.1
  have hrow_or_col :
      (∀ i : Fin (r - 1), ∃ u ∈ Hint, u.1.val = i.val) ∨
        (∀ j : Fin (r - 1), ∃ u ∈ Hint, u.2.val = j.val) := by
    by_contra! hboth
    rcases hboth with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    obtain ⟨u, huH, huC⟩ := hcross i j
    rcases huC with ⟨hu1, hu2⟩ | ⟨hu2, hu1⟩
    · exact hi u ⟨huH, by omega, hu2⟩ hu1
    · exact hj u ⟨huH, hu1, by omega⟩ hu2
  have h3 : r - 1 ≤ Hint.ncard := by
    rcases hrow_or_col with hrows | hcols
    · choose f hf_mem hf_val using hrows
      have hinj : Set.InjOn f (Set.univ : Set (Fin (r - 1))) := fun i₁ _ i₂ _ heq ↦
        Fin.ext (by rw [← hf_val i₁, ← hf_val i₂, heq])
      have hle := Set.ncard_le_ncard_of_injOn f (fun i _ ↦ hf_mem i) hinj (Set.toFinite _)
      simpa [Set.ncard_univ] using hle
    · choose f hf_mem hf_val using hcols
      have hinj : Set.InjOn f (Set.univ : Set (Fin (r - 1))) := fun j₁ _ j₂ _ heq ↦
        Fin.ext (by rw [← hf_val j₁, ← hf_val j₂, heq])
      have hle := Set.ncard_le_ncard_of_injOn f (fun j _ ↦ hf_mem j) hinj (Set.toFinite _)
      simpa [Set.ncard_univ] using hle
  have hcard_u1 : (Hright ∪ Hbot).ncard = Hright.ncard + Hbot.ncard :=
    Set.ncard_union_eq hdisj_rb (Set.toFinite _) (Set.toFinite _)
  have hcard_u2 : ((Hright ∪ Hbot) ∪ Hint).ncard = (Hright ∪ Hbot).ncard + Hint.ncard :=
    Set.ncard_union_eq hdisj_rbi (Set.toFinite _) (Set.toFinite _)
  have hcard_le : ((Hright ∪ Hbot) ∪ Hint).ncard ≤ H.ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- **Square-grid bramble lower bound**: for every `r ≥ 2`, the $r \times r$ rectangular grid graph
has bramble number at least `r + 1`. -/
theorem le_brambleNumber_rectGridGraph {r : ℕ} (hr : 2 ≤ r) :
    r + 1 ≤ brambleNumber (rectGridGraph r r) := by
  have hℬ := isBramble_truncatedCrossBramble hr
  obtain ⟨H, hcov, hcard⟩ := hℬ.exists_isBrambleCover_ncard_eq
  have hge : r + 1 ≤ brambleOrder (truncatedCrossBramble r) := by
    rw [← hcard]
    exact le_ncard_of_hits_truncatedCross hr
      (fun i j ↦ hcov (rectGridCross i j) (Or.inl ⟨i, j, rfl⟩))
      (hcov (rectGridBottomRow r) (Or.inr (Or.inl rfl)))
      (hcov (rectGridRightCol r) (Or.inr (Or.inr rfl)))
  exact hge.trans hℬ.brambleOrder_le_brambleNumber

/-- **Square-grid treewidth lower bound**: for every `r ≥ 2`, the $r \times r$ rectangular grid
graph has treewidth at least `r`. -/
theorem le_treewidth_rectGridGraph {r : ℕ} (hr : 2 ≤ r) :
    r ≤ (rectGridGraph r r).treewidth := by
  have hbn := le_brambleNumber_rectGridGraph hr
  have hweak := brambleNumber_le_treewidth_add_one (rectGridGraph r r)
  omega

end RectGrid

/-! ### Non-vacuity example -/

section Examples

example :
    IsSeparationTriple (pathGraph 3) 1 ({0} : Set (Fin 3)) ({1} : Set (Fin 3))
      ({2} : Set (Fin 3)) ∧
    2 ≤ (rectGridGraph 2 2).treewidth := by
  refine ⟨isSeparationTriple_iff_of_finite.mpr ⟨by simp, Set.disjoint_singleton.mpr (by decide),
    Set.disjoint_singleton.mpr (by decide), Set.disjoint_singleton.mpr (by decide), ?_, ?_⟩,
    le_treewidth_rectGridGraph (by omega)⟩
  · ext x; fin_cases x <;> simp
  · rintro _ _ rfl rfl hadj; revert hadj; decide

end Examples

end PaperLib.SimpleGraph
