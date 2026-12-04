module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Card

/-!
# Finite Multigraph Spanning-Tree Basis Exchange

Under standard Lean axioms, combinatorics of connected edge subsets in a finite multigraph `(V,
E)` given by endpoint
maps `u v : E → V`. Establishes that every connected edge set contains a spanning tree of
cardinality `|V| - 1`, minimal connected edge sets have cardinality `|V| - 1`, and both spanning
trees and their complements in a connected finite multigraph `S` are connected under single-edge
swap moves.

## Main declarations

- `TopologicalSpace.MultiGraph.edgeRel`, `TopologicalSpace.MultiGraph.GraphConn`
- `TopologicalSpace.MultiGraph.finite_of_graphConn`, `TopologicalSpace.MultiGraph.numComp`
- `TopologicalSpace.MultiGraph.reach_empty_iff`, `TopologicalSpace.MultiGraph.numComp_empty`
- `TopologicalSpace.MultiGraph.reach_insert_iff_of_reach`,
  `TopologicalSpace.MultiGraph.numComp_insert_of_reach`,
  `TopologicalSpace.MultiGraph.numComp_insert_of_not_reach`
- `TopologicalSpace.MultiGraph.graphConn_iff_numComp_eq_one`,
  `TopologicalSpace.MultiGraph.card_le_numComp_add_card`
- `TopologicalSpace.MultiGraph.exists_spanning_tree_subset`,
  `TopologicalSpace.MultiGraph.spanning_tree_card_of_minimal`,
  `TopologicalSpace.MultiGraph.compl_spanning_tree_swap_reachable`
-/

@[expose] public section

namespace TopologicalSpace.MultiGraph

/-- Symmetric adjacency relation on vertices induced by an edge subset `T : Finset E`. -/
def edgeRel {V E : Type*} (u v : E → V) (T : Finset E) (x y : V) : Prop :=
  ∃ e ∈ T, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)

/-- Definitional unfolding of `edgeRel`. -/
@[simp] theorem edgeRel_def {V E : Type*} (u v : E → V) (T : Finset E) (x y : V) :
    edgeRel u v T x y ↔ ∃ e ∈ T, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x) := Iff.rfl

lemma edgeRel_symm {V E : Type*} {u v : E → V} {T : Finset E} {x y : V}
    (h : edgeRel u v T x y) : edgeRel u v T y x := by
  obtain ⟨e, he, hxy | hyx⟩ := h
  · exact ⟨e, he, Or.inr hxy⟩
  · exact ⟨e, he, Or.inl hyx⟩

lemma reach_symm {V E : Type*} {u v : E → V} {T : Finset E} {x y : V}
    (h : Relation.ReflTransGen (edgeRel u v T) x y) :
    Relation.ReflTransGen (edgeRel u v T) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (edgeRel_symm hstep) ih

lemma reach_mono {V E : Type*} {u v : E → V} {T₁ T₂ : Finset E} (hsub : T₁ ⊆ T₂)
    {x y : V} (h : Relation.ReflTransGen (edgeRel u v T₁) x y) :
    Relation.ReflTransGen (edgeRel u v T₂) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hbc⟩ := hstep
    exact ih.tail ⟨e, hsub he, hbc⟩

/-- Connectedness of a multigraph on nonempty vertex set `V` using edge subset `T : Finset E`. -/
def GraphConn {V E : Type*} (u v : E → V) (T : Finset E) : Prop :=
  Nonempty V ∧ ∀ x y : V, Relation.ReflTransGen (edgeRel u v T) x y

/-- Definitional unfolding of `GraphConn`. -/
@[simp] theorem graphConn_def {V E : Type*} (u v : E → V) (T : Finset E) :
    GraphConn u v T ↔ Nonempty V ∧ ∀ x y : V, Relation.ReflTransGen (edgeRel u v T) x y := Iff.rfl

lemma finite_of_graphConn {V E : Type*} {u v : E → V} {S : Finset E}
    (h : GraphConn u v S) : Finite V := by
  obtain ⟨x₀⟩ := h.1
  have hsub : (Set.univ : Set V) ⊆ {x₀} ∪ (u '' (S : Set E)) ∪ (v '' (S : Set E)) := by
    intro y _
    cases h.2 x₀ y with
    | refl => exact Or.inl (Or.inl rfl)
    | tail _ hstep =>
      obtain ⟨e, he, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := hstep
      · exact Or.inr ⟨e, he, rfl⟩
      · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  exact Set.finite_univ_iff.mp
    ((((Set.finite_singleton x₀).union (S.finite_toSet.image u)).union
      (S.finite_toSet.image v)).subset hsub)

/-- Equivalence relation of reachability along `edgeRel u v T`. -/
def reachSetoid {V E : Type*} (u v : E → V) (T : Finset E) : Setoid V where
  r := Relation.ReflTransGen (edgeRel u v T)
  iseqv := ⟨fun _ ↦ .refl, fun h ↦ reach_symm h, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] lemma reachSetoid_rel {V E : Type*} (u v : E → V) (T : Finset E) :
    (reachSetoid u v T).r = Relation.ReflTransGen (edgeRel u v T) := rfl

/-- Number of connected components of the multigraph `(V, T)`. -/
noncomputable def numComp {V E : Type*} (u v : E → V) (T : Finset E) : ℕ :=
  Nat.card (Quotient (reachSetoid u v T))

theorem numComp_def {V E : Type*} (u v : E → V) (T : Finset E) :
    numComp u v T = Nat.card (Quotient (reachSetoid u v T)) := rfl

lemma reach_empty_iff {V E : Type*} {u v : E → V} {x y : V} :
    Relation.ReflTransGen (edgeRel u v ∅) x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  induction h with
  | refl => rfl
  | tail _ hstep => obtain ⟨e, he, _⟩ := hstep; exact (Finset.notMem_empty e he).elim

lemma numComp_empty {V E : Type*} (u v : E → V) :
    numComp u v (∅ : Finset E) = Nat.card V :=
  (Nat.card_congr
    { toFun := Quotient.mk (reachSetoid u v ∅)
      invFun := Quotient.lift id fun _ _ h ↦ reach_empty_iff.mp h
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }).symm

lemma reach_insert_iff_of_reach {V E : Type*} [DecidableEq E] {u v : E → V}
    {T : Finset E} {e : E} (huv : Relation.ReflTransGen (edgeRel u v T) (u e) (v e))
    {x y : V} :
    Relation.ReflTransGen (edgeRel u v (insert e T)) x y ↔
      Relation.ReflTransGen (edgeRel u v T) x y := by
  refine ⟨fun h ↦ ?_, reach_mono (Finset.subset_insert e T)⟩
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e', he', hxy⟩ := hstep
    rcases Finset.mem_insert.mp he' with rfl | he'T
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans huv
      · exact ih.trans (reach_symm huv)
    · exact ih.tail ⟨e', he'T, hxy⟩

lemma numComp_insert_of_reach {V E : Type*} [DecidableEq E] {u v : E → V}
    {T : Finset E} {e : E} (huv : Relation.ReflTransGen (edgeRel u v T) (u e) (v e)) :
    numComp u v (insert e T) = numComp u v T :=
  Nat.card_congr
    { toFun := Quotient.lift (Quotient.mk _) fun _ _ h ↦
        Quotient.sound ((reach_insert_iff_of_reach huv).mp h)
      invFun := Quotient.lift (Quotient.mk _) fun _ _ h ↦
        Quotient.sound ((reach_insert_iff_of_reach huv).mpr h)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }

lemma reach_insert_iff {V E : Type*} [DecidableEq E] {u v : E → V}
    {T : Finset E} {e : E} {x y : V} :
    Relation.ReflTransGen (edgeRel u v (insert e T)) x y ↔
      Relation.ReflTransGen (edgeRel u v T) x y ∨
        (Relation.ReflTransGen (edgeRel u v T) x (u e) ∧
          Relation.ReflTransGen (edgeRel u v T) (v e) y) ∨
        (Relation.ReflTransGen (edgeRel u v T) x (v e) ∧
          Relation.ReflTransGen (edgeRel u v T) (u e) y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | tail _ hstep ih =>
      obtain ⟨e', he', hbc⟩ := hstep
      rcases Finset.mem_insert.mp he' with rfl | he'T
      · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
      · have hs : edgeRel u v T _ _ := ⟨e', he'T, hbc⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.tail hs)
        · exact Or.inr (Or.inl ⟨h1, h2.tail hs⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.tail hs⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono (Finset.subset_insert e T) h
    · exact ((reach_mono (Finset.subset_insert e T) h1).tail
        ⟨e, Finset.mem_insert_self e T, Or.inl ⟨rfl, rfl⟩⟩).trans
        (reach_mono (Finset.subset_insert e T) h2)
    · exact ((reach_mono (Finset.subset_insert e T) h1).tail
        ⟨e, Finset.mem_insert_self e T, Or.inr ⟨rfl, rfl⟩⟩).trans
        (reach_mono (Finset.subset_insert e T) h2)

lemma numComp_insert_of_not_reach {V E : Type*} [Finite V] [DecidableEq E]
    {u v : E → V} {T : Finset E} {e : E}
    (huv : ¬ Relation.ReflTransGen (edgeRel u v T) (u e) (v e)) :
    numComp u v (insert e T) + 1 = numComp u v T := by
  classical
  let Q := Quotient (reachSetoid u v T)
  let Q' := Quotient (reachSetoid u v (insert e T))
  let q : Q → Q' := Quotient.lift (Quotient.mk _) fun _ _ h ↦
    Quotient.sound (reach_mono (Finset.subset_insert e T) h)
  let cu : Q := Quotient.mk _ (u e)
  let cv : Q := Quotient.mk _ (v e)
  have hne : cu ≠ cv := fun h ↦ huv (Quotient.exact h)
  have hq_uv : q cu = q cv :=
    Quotient.sound (Relation.ReflTransGen.single
      ⟨e, Finset.mem_insert_self e T, Or.inl ⟨rfl, rfl⟩⟩)
  have hbij : Function.Bijective (fun a : {a : Q // a ≠ cv} ↦ q a.1) := by
    refine ⟨fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · induction a₁ using Quotient.inductionOn with
      | h x₁ =>
        induction a₂ using Quotient.inductionOn with
        | h x₂ =>
          rcases reach_insert_iff.mp (Quotient.exact heq) with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Quotient.sound h1
          · exact absurd (Quotient.sound (reach_symm h2)) ha₂
          · exact absurd (Quotient.sound h1) ha₁
    · induction y using Quotient.inductionOn with
      | h x =>
        by_cases hx : (Quotient.mk (reachSetoid u v T) x : Q) = cv
        · exact ⟨⟨cu, hne⟩, by dsimp only; rw [hq_uv, ← hx]; rfl⟩
        · exact ⟨⟨Quotient.mk _ x, hx⟩, rfl⟩
  have hcard1 : Nat.card {a : Q // a ≠ cv} = Nat.card Q' :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  have : Fintype Q := Fintype.ofFinite Q
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨cv⟩
  have hsub : Fintype.card {a : Q // a ≠ cv} = Fintype.card Q - Fintype.card {a : Q // a = cv} :=
    Fintype.card_subtype_compl (fun a : Q ↦ a = cv)
  have hcard_eq : Fintype.card {a : Q // a = cv} = 1 := Fintype.card_unique
  have hcard2 : Nat.card {a : Q // a ≠ cv} + 1 = Nat.card Q := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; omega
  change Nat.card Q' + 1 = Nat.card Q
  omega

lemma graphConn_iff_numComp_eq_one {V E : Type*} [Finite V] {u v : E → V} {T : Finset E} :
    GraphConn u v T ↔ Nonempty V ∧ numComp u v T = 1 := by
  constructor
  · rintro ⟨⟨x₀⟩, hreach⟩
    have : Unique (Quotient (reachSetoid u v T)) :=
      { default := Quotient.mk _ x₀
        uniq := fun q ↦ Quotient.inductionOn q fun x ↦ Quotient.sound (hreach x x₀) }
    exact ⟨⟨x₀⟩, Nat.card_unique⟩
  · rintro ⟨hne, h1⟩
    have : Fintype (Quotient (reachSetoid u v T)) := Fintype.ofFinite _
    have hss : Subsingleton (Quotient (reachSetoid u v T)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact h1.le)
    exact ⟨hne, fun x y ↦ Quotient.exact
      (hss.elim (Quotient.mk (reachSetoid u v T) x) (Quotient.mk (reachSetoid u v T) y))⟩

lemma card_le_numComp_add_card {V E : Type*} [Finite V] {u v : E → V} (T : Finset E) :
    Nat.card V ≤ numComp u v T + T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [numComp_empty]
  | insert e T' he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases h : Relation.ReflTransGen (edgeRel u v T') (u e) (v e)
    · rw [numComp_insert_of_reach h]; omega
    · have := numComp_insert_of_not_reach h; omega

lemma exists_erase_numComp_eq_of_lt {V E : Type*} [Finite V] [DecidableEq E]
    {u v : E → V} (T : Finset E) (hlt : Nat.card V < numComp u v T + T.card) :
    ∃ e ∈ T, numComp u v (T.erase e) = numComp u v T := by
  induction T using Finset.induction_on with
  | empty =>
    rw [numComp_empty, Finset.card_empty, add_zero] at hlt
    exact absurd hlt (lt_irrefl _)
  | insert a T' ha ih =>
    by_cases h : Relation.ReflTransGen (edgeRel u v T') (u a) (v a)
    · exact ⟨a, Finset.mem_insert_self a T',
        by rw [Finset.erase_insert ha, numComp_insert_of_reach h]⟩
    · have hstep := numComp_insert_of_not_reach h
      rw [Finset.card_insert_of_notMem ha] at hlt
      obtain ⟨e, heT', heq⟩ := ih (by omega)
      have hea : e ≠ a := fun hEq ↦ ha (hEq ▸ heT')
      refine ⟨e, Finset.mem_insert_of_mem heT', ?_⟩
      rw [Finset.erase_insert_of_ne hea.symm]
      have hnot' : ¬ Relation.ReflTransGen (edgeRel u v (T'.erase e)) (u a) (v a) := fun hr ↦
        h (reach_mono (Finset.erase_subset e T') hr)
      have hstep' := numComp_insert_of_not_reach hnot'
      omega

lemma exists_spanning_tree_subset {V E : Type*} [Finite V] {u v : E → V}
    {S : Finset E} (hS : GraphConn u v S) :
    ∃ T ⊆ S, GraphConn u v T ∧ T.card = Nat.card V - 1 := by
  classical
  suffices ∀ k : ℕ, ∀ T : Finset E, T ⊆ S → GraphConn u v T → T.card ≤ k →
      ∃ T₀ ⊆ T, GraphConn u v T₀ ∧ T₀.card = Nat.card V - 1 from
    this S.card S (Finset.Subset.refl S) hS le_rfl
  intro k
  induction k with
  | zero =>
    intro T _ hT hle
    have h1 := (graphConn_iff_numComp_eq_one.mp hT).2
    have hbound := card_le_numComp_add_card (u := u) (v := v) T
    exact ⟨T, Finset.Subset.refl T, hT, by omega⟩
  | succ k ih =>
    intro T hTS hT hle
    have h1 := (graphConn_iff_numComp_eq_one.mp hT).2
    have hbound := card_le_numComp_add_card (u := u) (v := v) T
    by_cases heq : T.card = Nat.card V - 1
    · exact ⟨T, Finset.Subset.refl T, hT, heq⟩
    · have hpos : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨hT.1, inferInstance⟩
      obtain ⟨e, heT, hnc⟩ := exists_erase_numComp_eq_of_lt (u := u) (v := v) T (by omega)
      have hT' : GraphConn u v (T.erase e) :=
        graphConn_iff_numComp_eq_one.mpr ⟨hT.1, hnc.trans h1⟩
      have hce := Finset.card_erase_add_one heT
      obtain ⟨T₀, hsub, hT₀, hT₀c⟩ :=
        ih (T.erase e) ((Finset.erase_subset e T).trans hTS) hT' (by omega)
      exact ⟨T₀, hsub.trans (Finset.erase_subset e T), hT₀, hT₀c⟩

lemma spanning_tree_card_of_minimal {V E : Type*} [Finite V] [DecidableEq E]
    {u v : E → V} {T : Finset E} (hT : GraphConn u v T)
    (hmin : ∀ e ∈ T, ¬ GraphConn u v (T.erase e)) :
    T.card = Nat.card V - 1 := by
  have h1 := (graphConn_iff_numComp_eq_one.mp hT).2
  have hbound := card_le_numComp_add_card (u := u) (v := v) T
  have hpos : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨hT.1, inferInstance⟩
  by_contra hne
  obtain ⟨e, heT, hnc⟩ := exists_erase_numComp_eq_of_lt (u := u) (v := v) T (by omega)
  exact hmin e heT (graphConn_iff_numComp_eq_one.mpr ⟨hT.1, hnc.trans h1⟩)

lemma exists_bridge_in_path {V E : Type*} {u v : E → V} {T₀ T₂ : Finset E}
    {x y : V} (hpath : Relation.ReflTransGen (edgeRel u v T₂) x y)
    (hnot : ¬ Relation.ReflTransGen (edgeRel u v T₀) x y) :
    ∃ e ∈ T₂, ¬ Relation.ReflTransGen (edgeRel u v T₀) (u e) (v e) := by
  induction hpath with
  | refl => exact absurd .refl hnot
  | @tail b c _ hstep ih =>
    by_cases hb : Relation.ReflTransGen (edgeRel u v T₀) x b
    · obtain ⟨e, he, hbc⟩ := hstep
      refine ⟨e, he, fun huv ↦ hnot ?_⟩
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb.trans huv
      · exact hb.trans (reach_symm huv)
    · exact ih hb

lemma spanning_tree_swap_reachable {V E : Type*} [Finite V] [DecidableEq E]
    {u v : E → V} {S : Finset E} :
    ∀ k : ℕ, ∀ T₁ T₂ : Finset E, T₁ ⊆ S → T₂ ⊆ S →
      GraphConn u v T₁ → T₁.card = Nat.card V - 1 →
      GraphConn u v T₂ → T₂.card = Nat.card V - 1 →
      (T₁ \ T₂).card ≤ k →
      Relation.ReflTransGen
        (fun A B : Finset E ↦ A ⊆ S ∧ B ⊆ S ∧
          GraphConn u v A ∧ A.card = Nat.card V - 1 ∧
          GraphConn u v B ∧ B.card = Nat.card V - 1 ∧
          ∃ e₁ ∈ A, ∃ e₂ ∈ B, A.erase e₁ = B.erase e₂) T₁ T₂ := by
  intro k
  induction k with
  | zero =>
    intro T₁ T₂ _ _ _ hc₁ _ hc₂ hle
    have hsub : T₁ ⊆ T₂ :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
    rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
  | succ k ih =>
    intro T₁ T₂ hT₁S hT₂S hT₁ hc₁ hT₂ hc₂ hle
    by_cases hEq : T₁ = T₂
    · rw [hEq]
    · have hne : (T₁ \ T₂).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hEq (Finset.eq_of_subset_of_card_le hempty (by omega))
      obtain ⟨e₁, he₁⟩ := hne
      have he₁T₁ : e₁ ∈ T₁ := (Finset.mem_sdiff.mp he₁).1
      let T₀ : Finset E := T₁.erase e₁
      have hT₀_ins : insert e₁ T₀ = T₁ := Finset.insert_erase he₁T₁
      have hT₀_card : T₀.card + 1 = T₁.card := Finset.card_erase_add_one he₁T₁
      have hT₁_nc : numComp u v T₁ = 1 := (graphConn_iff_numComp_eq_one.mp hT₁).2
      have hT₀_not_reach : ¬ Relation.ReflTransGen (edgeRel u v T₀) (u e₁) (v e₁) := by
        intro hr
        have hnc := numComp_insert_of_reach (T := T₀) (e := e₁) hr
        rw [hT₀_ins] at hnc
        have hbound := card_le_numComp_add_card (u := u) (v := v) T₀
        have hpos : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨hT₁.1, inferInstance⟩
        omega
      have hT₀_nc : numComp u v T₀ = 2 := by
        have hstep := numComp_insert_of_not_reach (T := T₀) (e := e₁) hT₀_not_reach
        rw [hT₀_ins, hT₁_nc] at hstep; omega
      obtain ⟨e₂, he₂T₂, he₂_not_reach⟩ :=
        exists_bridge_in_path (hT₂.2 (u e₁) (v e₁)) hT₀_not_reach
      have he₂_not_T₀ : e₂ ∉ T₀ := fun hmem ↦
        he₂_not_reach (Relation.ReflTransGen.single ⟨e₂, hmem, Or.inl ⟨rfl, rfl⟩⟩)
      let T₁' : Finset E := insert e₂ T₀
      have hT₁'S : T₁' ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hT₂S he₂T₂, (Finset.erase_subset e₁ T₁).trans hT₁S⟩
      have hT₁'_nc : numComp u v T₁' = 1 := by
        have hstep := numComp_insert_of_not_reach (T := T₀) (e := e₂) he₂_not_reach
        change numComp u v (insert e₂ T₀) = 1; omega
      have hT₁'_conn : GraphConn u v T₁' := graphConn_iff_numComp_eq_one.mpr ⟨hT₁.1, hT₁'_nc⟩
      have hT₁'_card : T₁'.card = Nat.card V - 1 := by
        change (insert e₂ T₀).card = Nat.card V - 1
        rw [Finset.card_insert_of_notMem he₂_not_T₀]; omega
      have hstep_adj :
          T₁ ⊆ S ∧ T₁' ⊆ S ∧
            GraphConn u v T₁ ∧ T₁.card = Nat.card V - 1 ∧
            GraphConn u v T₁' ∧ T₁'.card = Nat.card V - 1 ∧
            ∃ a ∈ T₁, ∃ b ∈ T₁', T₁.erase a = T₁'.erase b :=
        ⟨hT₁S, hT₁'S, hT₁, hc₁, hT₁'_conn, hT₁'_card,
          e₁, he₁T₁, e₂, Finset.mem_insert_self e₂ T₀, (Finset.erase_insert he₂_not_T₀).symm⟩
      have hdiff_sub : T₁' \ T₂ ⊆ (T₁ \ T₂).erase e₁ := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_erase, Finset.mem_sdiff]
        rcases Finset.mem_insert.mp hx.1 with rfl | hxT₀
        · exact absurd he₂T₂ hx.2
        · exact ⟨(Finset.mem_erase.mp hxT₀).1, (Finset.mem_erase.mp hxT₀).2, hx.2⟩
      have h1 := Finset.card_le_card hdiff_sub
      have h2 := Finset.card_erase_add_one he₁
      exact Relation.ReflTransGen.head hstep_adj
        (ih T₁' T₂ hT₁'S hT₂S hT₁'_conn hT₁'_card hT₂ hc₂ (by omega))

lemma compl_spanning_tree_swap_reachable {V E : Type*} [Finite V] [DecidableEq E]
    {u v : E → V} {S : Finset E} (hS : GraphConn u v S)
    {C₁ C₂ : Finset E} (hC₁S : C₁ ⊆ S) (hC₂S : C₂ ⊆ S)
    (hC₁ : GraphConn u v (S \ C₁)) (hc₁ : C₁.card = S.card - (Nat.card V - 1))
    (hC₂ : GraphConn u v (S \ C₂)) (hc₂ : C₂.card = S.card - (Nat.card V - 1)) :
    Relation.ReflTransGen
      (fun A B : Finset E ↦ A ⊆ S ∧ B ⊆ S ∧
        GraphConn u v (S \ A) ∧ A.card = S.card - (Nat.card V - 1) ∧
        GraphConn u v (S \ B) ∧ B.card = S.card - (Nat.card V - 1) ∧
        ∃ a ∈ A, ∃ b ∈ B, A.erase a = B.erase b) C₁ C₂ := by
  have hS_bound : Nat.card V - 1 ≤ S.card := by
    have h1 := (graphConn_iff_numComp_eq_one.mp hS).2
    have h2 := card_le_numComp_add_card (u := u) (v := v) S; omega
  have hT₁_card : (S \ C₁).card = Nat.card V - 1 := by rw [Finset.card_sdiff_of_subset hC₁S]; omega
  have hT₂_card : (S \ C₂).card = Nat.card V - 1 := by rw [Finset.card_sdiff_of_subset hC₂S]; omega
  have hpath := spanning_tree_swap_reachable (u := u) (v := v) (S := S)
    ((S \ C₁) \ (S \ C₂)).card (S \ C₁) (S \ C₂)
    Finset.sdiff_subset Finset.sdiff_subset hC₁ hT₁_card hC₂ hT₂_card le_rfl
  have hmap : ∀ {T₁ T₂ : Finset E},
      Relation.ReflTransGen
        (fun A B : Finset E ↦ A ⊆ S ∧ B ⊆ S ∧
          GraphConn u v A ∧ A.card = Nat.card V - 1 ∧
          GraphConn u v B ∧ B.card = Nat.card V - 1 ∧
          ∃ e₁ ∈ A, ∃ e₂ ∈ B, A.erase e₁ = B.erase e₂) T₁ T₂ →
      Relation.ReflTransGen
        (fun A B : Finset E ↦ A ⊆ S ∧ B ⊆ S ∧
          GraphConn u v (S \ A) ∧ A.card = S.card - (Nat.card V - 1) ∧
          GraphConn u v (S \ B) ∧ B.card = S.card - (Nat.card V - 1) ∧
          ∃ a ∈ A, ∃ b ∈ B, A.erase a = B.erase b) (S \ T₁) (S \ T₂) := by
    intro T₁ T₂ hr
    induction hr with
    | refl => exact .refl
    | @tail A B _ hstep ih =>
      obtain ⟨hAS, hBS, hAc, hAcard, hBc, hBcard, e₁, he₁A, e₂, he₂B, her⟩ := hstep
      by_cases heq : A = B
      · rwa [heq] at ih
      · have h12 : e₁ ≠ e₂ := fun h ↦ by
          subst h; exact heq (by rw [← Finset.insert_erase he₁A, ← Finset.insert_erase he₂B, her])
        have he₂_not_A : e₂ ∉ A := fun hmem ↦
          (Finset.mem_erase.mp (her ▸ Finset.mem_erase.mpr ⟨h12.symm, hmem⟩)).1 rfl
        have he₁_not_B : e₁ ∉ B := fun hmem ↦
          (Finset.mem_erase.mp (her.symm ▸ Finset.mem_erase.mpr ⟨h12, hmem⟩)).1 rfl
        refine ih.tail ⟨Finset.sdiff_subset, Finset.sdiff_subset,
          by rwa [Finset.sdiff_sdiff_eq_self hAS], by rw [Finset.card_sdiff_of_subset hAS, hAcard],
          by rwa [Finset.sdiff_sdiff_eq_self hBS], by rw [Finset.card_sdiff_of_subset hBS, hBcard],
          e₂, Finset.mem_sdiff.mpr ⟨hBS he₂B, he₂_not_A⟩,
          e₁, Finset.mem_sdiff.mpr ⟨hAS he₁A, he₁_not_B⟩, ?_⟩
        ext x
        simp only [Finset.mem_erase, Finset.mem_sdiff]
        have hmem := Finset.ext_iff.mp her x
        simp only [Finset.mem_erase] at hmem
        exact ⟨fun ⟨hx2, hxS, hxA⟩ ↦
            ⟨fun h1 ↦ hxA (h1 ▸ he₁A), hxS, fun hxB ↦ hxA (hmem.mpr ⟨hx2, hxB⟩).2⟩,
          fun ⟨hx1, hxS, hxB⟩ ↦
            ⟨fun h2 ↦ hxB (h2 ▸ he₂B), hxS, fun hxA ↦ hxB (hmem.mp ⟨hx1, hxA⟩).2⟩⟩
  simpa only [Finset.sdiff_sdiff_eq_self hC₁S, Finset.sdiff_sdiff_eq_self hC₂S] using hmap hpath

end TopologicalSpace.MultiGraph
