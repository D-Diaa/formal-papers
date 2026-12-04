module

public import TauCeti.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.Linarith

/-!
# Two-Intersecting 3-Uniform Hypergraphs

A `3`-uniform hypergraph $H$ is **two-intersecting** (`IsTwoIntersecting`) if every two distinct
edges $e_1, e_2 \in E(H)$ intersect in exactly $2$ vertices ($|e_1 \cap e_2| = 2$).

The fundamental dichotomy theorem for two-intersecting `3`-uniform hypergraphs states that either
$|E(H)| \le 4$ (as realized by $K_4^{(3)}$, where all four triples sit inside a $4$-element vertex
set and share no common pair) or all edges of $H$ contain a common $2$-element pair $\{u, v\}$
(forming a sunflower with kernel $\{u, v\}$).

## Main declarations

- `TauCeti.UniformHypergraph.IsTwoIntersecting`,
  `TauCeti.UniformHypergraph.isTwoIntersecting_def`,
  `TauCeti.UniformHypergraph.isTwoIntersecting_iff`,
  `TauCeti.UniformHypergraph.instDecidablePredIsTwoIntersecting`,
  `TauCeti.UniformHypergraph.IsTwoIntersecting.mono`,
  `TauCeti.UniformHypergraph.isTwoIntersecting_empty`: definition, decidability, monotonicity,
  and empty base case for two-intersecting `3`-uniform hypergraphs.
- `TauCeti.UniformHypergraph.IsTwoIntersecting.card_le_four_or_exists_pair_subset`:
  dichotomy theorem showing every two-intersecting `3`-uniform hypergraph has at most `4` edges
  or a common `2`-element pair contained in all edges.
- `TauCeti.UniformHypergraph.isTwoIntersecting_complete_three_fin4`,
  `TauCeti.UniformHypergraph.card_edges_complete_three_fin4`,
  `TauCeti.UniformHypergraph.not_exists_pair_subset_complete_three_fin4`,
  `TauCeti.UniformHypergraph.sunflowerFiveThreeFin7`,
  `TauCeti.UniformHypergraph.isTwoIntersecting_sunflowerFiveThreeFin7`,
  `TauCeti.UniformHypergraph.card_edges_sunflowerFiveThreeFin7`,
  `TauCeti.UniformHypergraph.pair_subset_sunflowerFiveThreeFin7`,
  `TauCeti.UniformHypergraph.not_isTwoIntersecting_complete_three_fin5`:
  sharpness and separation witnesses.
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

section TwoIntersecting

variable {V : Type*}

/-- A `3`-uniform hypergraph `H` is **two-intersecting** if every two distinct edges intersect in
exactly `2` vertices. -/
def IsTwoIntersecting [DecidableEq V] (H : UniformHypergraph 3 V) : Prop :=
  ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) = 2

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsTwoIntersecting`. -/
theorem isTwoIntersecting_def [DecidableEq V] (H : UniformHypergraph 3 V) :
    H.IsTwoIntersecting = (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) = 2) :=
  rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsTwoIntersecting`. -/
theorem isTwoIntersecting_iff [DecidableEq V] {H : UniformHypergraph 3 V} :
    H.IsTwoIntersecting ↔ ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) = 2 :=
  Iff.rfl

/-- Decidability of `TauCeti.UniformHypergraph.IsTwoIntersecting`. -/
instance instDecidablePredIsTwoIntersecting [DecidableEq V] :
    DecidablePred (IsTwoIntersecting (V := V)) :=
  fun H ↦ decidable_of_iff
    (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) = 2)
    isTwoIntersecting_iff.symm

/-- Edge-subset monotonicity of `IsTwoIntersecting`: any subhypergraph of a two-intersecting
`3`-uniform hypergraph is two-intersecting. -/
theorem IsTwoIntersecting.mono [DecidableEq V] {H₁ H₂ : UniformHypergraph 3 V}
    (h₂ : H₂.IsTwoIntersecting) (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsTwoIntersecting :=
  fun _ he₁ _ he₂ hne ↦ h₂ _ (hsub he₁) _ (hsub he₂) hne

/-- The empty `3`-uniform hypergraph is vacuously two-intersecting. -/
theorem isTwoIntersecting_empty [DecidableEq V] : (empty 3 V).IsTwoIntersecting := by
  intro e₁ he₁
  simp [edges_empty] at he₁

private lemma edge_eq_insert_pair_of_inter_eq [DecidableEq V] {H : UniformHypergraph 3 V}
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges)
    {u v : V} (huv : u ≠ v) (hinter : e₁ ∩ e₂ = {u, v}) :
    ∃ a : V, a ∉ ({u, v} : Finset V) ∧ e₁ = insert a {u, v} := by
  have hsub : ({u, v} : Finset V) ⊆ e₁ := hinter ▸ inter_subset_left
  have hcard1 : #e₁ = 3 := H.edge_card e₁ he₁
  have hcard_uv : #({u, v} : Finset V) = 2 := card_pair huv
  have hdiff_card : #(e₁ \ {u, v}) = 1 := by
    rw [card_sdiff_of_subset hsub, hcard1, hcard_uv]
  obtain ⟨a, ha_eq⟩ := card_eq_one.mp hdiff_card
  have ha_mem : a ∈ e₁ \ {u, v} := ha_eq ▸ mem_singleton_self a
  have ha_not : a ∉ ({u, v} : Finset V) := (mem_sdiff.mp ha_mem).2
  refine ⟨a, ha_not, ?_⟩
  rw [← singleton_union, ← ha_eq, sdiff_union_self_eq_union, union_eq_left.mpr hsub]

private lemma subset_four_and_mem_of_not_pair_subset [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsTwoIntersecting) {u v a b : V} (huv : u ≠ v)
    (hauv : a ∉ ({u, v} : Finset V)) (hbuv : b ∉ ({u, v} : Finset V)) (hab : a ≠ b)
    (he₁ : insert a ({u, v} : Finset V) ∈ H.edges)
    (he₂ : insert b ({u, v} : Finset V) ∈ H.edges)
    {e : Finset V} (he : e ∈ H.edges) (hnot : ¬ ({u, v} : Finset V) ⊆ e) :
    e ⊆ {u, v, a, b} ∧ a ∈ e ∧ b ∈ e ∧ #(e ∩ {u, v}) = 1 := by
  have hne₁ : e ≠ insert a ({u, v} : Finset V) := by
    intro hEq
    exact hnot (hEq ▸ subset_insert a _)
  have hne₂ : e ≠ insert b ({u, v} : Finset V) := by
    intro hEq
    exact hnot (hEq ▸ subset_insert b _)
  have hc₁ : #(e ∩ insert a ({u, v} : Finset V)) = 2 := hH e he _ he₁ hne₁
  have hc₂ : #(e ∩ insert b ({u, v} : Finset V)) = 2 := hH e he _ he₂ hne₂
  have hinter_uv_le : #(e ∩ {u, v}) ≤ 1 := by
    by_contra hgt
    have heq_set : e ∩ {u, v} = {u, v} := by
      refine eq_of_subset_of_card_le inter_subset_right ?_
      rw [card_pair huv]
      omega
    exact hnot (heq_set ▸ inter_subset_left)
  have ha_mem : a ∈ e := by
    by_contra ha_not
    have heq_inter : e ∩ insert a ({u, v} : Finset V) = e ∩ {u, v} := by
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hx, rfl | hmem⟩
        · exact False.elim (ha_not hx)
        · exact ⟨hx, hmem⟩
      · rintro ⟨hx, hmem⟩
        exact ⟨hx, Or.inr hmem⟩
    rw [heq_inter] at hc₁
    omega
  have hb_mem : b ∈ e := by
    by_contra hb_not
    have heq_inter : e ∩ insert b ({u, v} : Finset V) = e ∩ {u, v} := by
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hx, rfl | hmem⟩
        · exact False.elim (hb_not hx)
        · exact ⟨hx, hmem⟩
      · rintro ⟨hx, hmem⟩
        exact ⟨hx, Or.inr hmem⟩
    rw [heq_inter] at hc₂
    omega
  have hinter_uv_ge : 1 ≤ #(e ∩ {u, v}) := by
    have hsub1 : e ∩ insert a ({u, v} : Finset V) ⊆ insert a (e ∩ {u, v}) := by
      intro x hx
      simp only [mem_inter, mem_insert] at hx ⊢
      rcases hx with ⟨hxe, rfl | hxuv⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxe, hxuv⟩
    have hcard_le : #(e ∩ insert a ({u, v} : Finset V)) ≤ #(insert a (e ∩ {u, v})) :=
      card_le_card hsub1
    have hcard_ins : #(insert a (e ∩ {u, v})) ≤ #(e ∩ {u, v}) + 1 := card_insert_le _ _
    omega
  have hinter_uv_eq : #(e ∩ {u, v}) = 1 := by omega
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hinter_uv_eq
  have hw_mem : w ∈ e ∩ {u, v} := hw_eq ▸ mem_singleton_self w
  have hw_e : w ∈ e := (mem_inter.mp hw_mem).1
  have hw_uv : w ∈ ({u, v} : Finset V) := (mem_inter.mp hw_mem).2
  have hwa : w ≠ a := fun hEq ↦ hauv (hEq ▸ hw_uv)
  have hwb : w ≠ b := fun hEq ↦ hbuv (hEq ▸ hw_uv)
  have hsub_wab : ({w, a, b} : Finset V) ⊆ e := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard_wab : #({w, a, b} : Finset V) = 3 := by
    rw [card_insert_of_notMem, card_pair hab]
    simp [hwa, hwb]
  have he_eq : {w, a, b} = e :=
    eq_of_subset_of_card_le hsub_wab (by rw [H.edge_card e he, hcard_wab])
  refine ⟨?_, ha_mem, hb_mem, hinter_uv_eq⟩
  rw [← he_eq]
  intro x hx
  simp only [mem_insert, mem_singleton] at hx hw_uv ⊢
  rcases hx with rfl | rfl | rfl
  · rcases hw_uv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma subset_four_of_mem_edges [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsTwoIntersecting) {u v a b : V} (huv : u ≠ v)
    (hauv : a ∉ ({u, v} : Finset V)) (hbuv : b ∉ ({u, v} : Finset V)) (hab : a ≠ b)
    (he₁ : insert a ({u, v} : Finset V) ∈ H.edges)
    (he₂ : insert b ({u, v} : Finset V) ∈ H.edges)
    {e₃ : Finset V} (he₃ : e₃ ∈ H.edges) (hnot₃ : ¬ ({u, v} : Finset V) ⊆ e₃)
    {e : Finset V} (he : e ∈ H.edges) :
    e ⊆ {u, v, a, b} := by
  by_cases hpair : ({u, v} : Finset V) ⊆ e
  · obtain ⟨hsub₃, -, -, hcard₃_uv⟩ :=
      subset_four_and_mem_of_not_pair_subset hH huv hauv hbuv hab he₁ he₂ he₃ hnot₃
    have hne : e ≠ e₃ := fun hEq ↦ hnot₃ (hEq ▸ hpair)
    have hc : #(e ∩ e₃) = 2 := hH e he e₃ he₃ hne
    have hab_mem : a ∈ e ∨ b ∈ e := by
      by_contra hnone
      push Not at hnone
      have hsub_inter : e ∩ e₃ ⊆ e₃ ∩ {u, v} := by
        intro x hx
        rcases mem_inter.mp hx with ⟨hxe, hxe₃⟩
        have hx4 := hsub₃ hxe₃
        simp only [mem_insert, mem_singleton] at hx4
        rcases hx4 with rfl | rfl | rfl | rfl
        · exact mem_inter.mpr ⟨hxe₃, mem_insert_self _ _⟩
        · exact mem_inter.mpr ⟨hxe₃, mem_insert_of_mem (mem_singleton_self _)⟩
        · exact False.elim (hnone.1 hxe)
        · exact False.elim (hnone.2 hxe)
      have hle := card_le_card hsub_inter
      omega
    rcases hab_mem with ha | hb
    · have hsub_e : insert a ({u, v} : Finset V) ⊆ e := insert_subset ha hpair
      have hcard_e : #(insert a ({u, v} : Finset V)) = 3 := by
        rw [card_insert_of_notMem hauv, card_pair huv]
      have heq : insert a ({u, v} : Finset V) = e :=
        eq_of_subset_of_card_le hsub_e (by rw [H.edge_card e he, hcard_e])
      rw [← heq]
      intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hsub_e : insert b ({u, v} : Finset V) ⊆ e := insert_subset hb hpair
      have hcard_e : #(insert b ({u, v} : Finset V)) = 3 := by
        rw [card_insert_of_notMem hbuv, card_pair huv]
      have heq : insert b ({u, v} : Finset V) = e :=
        eq_of_subset_of_card_le hsub_e (by rw [H.edge_card e he, hcard_e])
      rw [← heq]
      intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · exact (subset_four_and_mem_of_not_pair_subset hH huv hauv hbuv hab he₁ he₂ he hpair).1

/-- **Two-intersecting `3`-uniform hypergraph dichotomy**: every two-intersecting `3`-uniform
hypergraph either has at most `4` edges or has a common `2`-element vertex pair `{u, v}` contained
in all of its edges. -/
theorem IsTwoIntersecting.card_le_four_or_exists_pair_subset [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsTwoIntersecting) :
    #H.edges ≤ 4 ∨ ∃ u v : V, u ≠ v ∧ ∀ e ∈ H.edges, ({u, v} : Finset V) ⊆ e := by
  by_cases hle4 : #H.edges ≤ 4
  · exact Or.inl hle4
  · have hge2 : 1 < #H.edges := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp hge2
    have hc12 : #(e₁ ∩ e₂) = 2 := hH e₁ he₁ e₂ he₂ hne
    obtain ⟨u, v, huv, hinter⟩ := card_eq_two.mp hc12
    by_cases hpair : ∀ e ∈ H.edges, ({u, v} : Finset V) ⊆ e
    · exact Or.inr ⟨u, v, huv, hpair⟩
    · push Not at hpair
      obtain ⟨e₃, he₃, hnot₃⟩ := hpair
      obtain ⟨a, hauv, he₁_eq⟩ := edge_eq_insert_pair_of_inter_eq he₁ huv hinter
      have hinter' : e₂ ∩ e₁ = {u, v} := by rwa [inter_comm]
      obtain ⟨b, hbuv, he₂_eq⟩ := edge_eq_insert_pair_of_inter_eq he₂ huv hinter'
      have hab : a ≠ b := by
        intro hEq
        apply hne
        rw [he₁_eq, he₂_eq, hEq]
      have he₁' : insert a ({u, v} : Finset V) ∈ H.edges := he₁_eq ▸ he₁
      have he₂' : insert b ({u, v} : Finset V) ∈ H.edges := he₂_eq ▸ he₂
      have hsub_pow : H.edges ⊆ ({u, v, a, b} : Finset V).powersetCard 3 := by
        intro e he
        refine mem_powersetCard.mpr ⟨?_, H.edge_card e he⟩
        exact subset_four_of_mem_edges hH huv hauv hbuv hab he₁' he₂' he₃ hnot₃ he
      have hcard_S : #({u, v, a, b} : Finset V) ≤ 4 := by
        refine (card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        simp
      have hcard_le : #H.edges ≤ 4 := by
        calc
          #H.edges ≤ #(Finset.powersetCard 3 ({u, v, a, b} : Finset V)) := card_le_card hsub_pow
          _ = (#({u, v, a, b} : Finset V)).choose 3 := card_powersetCard _ _
          _ ≤ Nat.choose 4 3 := Nat.choose_le_choose 3 hcard_S
          _ = 4 := by decide
      exact False.elim (hle4 hcard_le)

end TwoIntersecting

section Witnesses

/-- The complete `3`-uniform hypergraph `K_4^{(3)}` on `Fin 4` is two-intersecting. -/
theorem isTwoIntersecting_complete_three_fin4 :
    (complete 3 (Fin 4)).IsTwoIntersecting := by
  intro e₁ he₁ e₂ he₂ hne
  rw [mem_edges_complete] at he₁ he₂
  have hunion : #(e₁ ∪ e₂) ≤ 4 := by
    simpa [Fintype.card_fin] using card_le_univ (e₁ ∪ e₂)
  have hformula := card_inter_add_card_union e₁ e₂
  have hlt : #(e₁ ∩ e₂) < 3 := by
    by_contra hge
    have hle : #(e₁ ∩ e₂) ≤ #e₁ := card_le_card inter_subset_left
    have heq1 : e₁ ∩ e₂ = e₁ := eq_of_subset_of_card_le inter_subset_left (by omega)
    have heq2 : e₁ ∩ e₂ = e₂ := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  omega

/-- The complete `3`-uniform hypergraph `K_4^{(3)}` has exactly `4` edges. -/
theorem card_edges_complete_three_fin4 :
    #(complete 3 (Fin 4)).edges = 4 := by
  rw [card_edges_complete, Fintype.card_fin]
  decide

/-- The complete `3`-uniform hypergraph `K_4^{(3)}` has no common `2`-element pair contained in
all edges, showing tightness of `4` in `IsTwoIntersecting.card_le_four_or_exists_pair_subset`. -/
theorem not_exists_pair_subset_complete_three_fin4 :
    ¬ ∃ u v : Fin 4, u ≠ v ∧ ∀ e ∈ (complete 3 (Fin 4)).edges, ({u, v} : Finset (Fin 4)) ⊆ e := by
  rintro ⟨u, v, -, hall⟩
  have he : (Finset.univ.erase u : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).edges := by
    rw [mem_edges_complete, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  have hu : u ∈ (Finset.univ.erase u : Finset (Fin 4)) := hall _ he (mem_insert_self u _)
  exact (mem_erase.mp hu).1 rfl

/-- A `5`-edge `3`-uniform sunflower on `Fin 7` with kernel `{0, 1}` and petals `{2}, …, {6}`. -/
def sunflowerFiveThreeFin7 : UniformHypergraph 3 (Fin 7) where
  edges := (Finset.univ.filter (fun x : Fin 7 ↦ 2 ≤ x.val)).image
    fun x ↦ ({0, 1, x} : Finset (Fin 7))
  edge_card := by
    intro e he
    rcases mem_image.mp he with ⟨x, hx, rfl⟩
    rw [mem_filter] at hx
    have hx0 : x ≠ 0 := fun h ↦ by subst h; simp at hx
    have hx1 : x ≠ 1 := fun h ↦ by subst h; simp at hx
    rw [card_insert_of_notMem, card_pair hx1.symm]
    simp [hx0.symm]

/-- `sunflowerFiveThreeFin7` is two-intersecting. -/
theorem isTwoIntersecting_sunflowerFiveThreeFin7 :
    sunflowerFiveThreeFin7.IsTwoIntersecting := by
  intro e₁ he₁ e₂ he₂ hne
  simp only [sunflowerFiveThreeFin7, mem_image, mem_filter] at he₁ he₂
  rcases he₁ with ⟨x, hx, rfl⟩
  rcases he₂ with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun hEq ↦ hne (congrArg (fun z ↦ ({0, 1, z} : Finset (Fin 7))) hEq)
  have hinter : ({0, 1, x} : Finset (Fin 7)) ∩ {0, 1, y} = {0, 1} := by
    ext z
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz1, hz2⟩
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;> simp_all
    · rintro (rfl | rfl) <;> simp
  rw [hinter]
  decide

/-- `sunflowerFiveThreeFin7` has `5` edges. -/
theorem card_edges_sunflowerFiveThreeFin7 :
    #sunflowerFiveThreeFin7.edges = 5 := by
  simp only [sunflowerFiveThreeFin7]
  rw [card_image_of_injOn]
  · decide
  · intro x hx y hy hEq
    rw [mem_coe, mem_filter] at hx hy
    by_contra hxy
    have hEq' : ({0, 1, x} : Finset (Fin 7)) = {0, 1, y} := hEq
    have hx_mem : x ∈ ({0, 1, y} : Finset (Fin 7)) := hEq' ▸ by simp
    simp only [mem_insert, mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | hEq''
    · simp at hx
    · simp at hx
    · exact hxy hEq''

/-- Every edge of `sunflowerFiveThreeFin7` contains the kernel pair `{0, 1}`. -/
theorem pair_subset_sunflowerFiveThreeFin7 :
    ∀ e ∈ sunflowerFiveThreeFin7.edges, ({0, 1} : Finset (Fin 7)) ⊆ e := by
  intro e he
  simp only [sunflowerFiveThreeFin7] at he
  rcases mem_image.mp he with ⟨x, -, rfl⟩
  intro z hz
  simp only [mem_insert, mem_singleton] at hz ⊢
  rcases hz with rfl | rfl <;> simp

/-- Negative witness: `K_5^{(3)}` (`complete 3 (Fin 5)`) is not two-intersecting, since e.g.
`{0, 1, 2}` and `{0, 3, 4}` intersect in size `1`. -/
theorem not_isTwoIntersecting_complete_three_fin5 :
    ¬ (complete 3 (Fin 5)).IsTwoIntersecting := by
  intro h
  have h1 : ({0, 1, 2} : Finset (Fin 5)) ∈ (complete 3 (Fin 5)).edges :=
    mem_edges_complete.mpr (by decide)
  have h2 : ({0, 3, 4} : Finset (Fin 5)) ∈ (complete 3 (Fin 5)).edges :=
    mem_edges_complete.mpr (by decide)
  have hcard := h _ h1 _ h2 (by decide)
  have hval : #(({0, 1, 2} : Finset (Fin 5)) ∩ {0, 3, 4}) = 1 := by decide
  omega

end Witnesses

end TauCeti.UniformHypergraph
