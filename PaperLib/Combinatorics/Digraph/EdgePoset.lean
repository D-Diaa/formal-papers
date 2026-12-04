module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Cover
public import Mathlib.Order.Height
public import Mathlib.Order.Preorder.Chain

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Edge Posets of Acyclic Digraphs, Global Poset Height, and Cover-$N$-Freeness

This module develops global chain height on partial orders, cover-$N$-freeness (Hasse diagram
$N$-freeness), edge posets of acyclic digraphs and acyclic arrow families, the directed-walk
length correspondence, the Felsner--Manneville representation characterization, and strict
separation witnesses:

1. **Global poset height (`Order.posetGlobalHeight`)**:
   the maximum cardinality of a strictly increasing chain in a poset `P`, with `ℕ∞`-height
   bridges, attainment on finite posets, cardinality upper bounds, `OrderIso` and `OrderDual`
   invariance, rank-map upper bounds `Order.posetGlobalHeight_le_of_rank_map`, two-element
   bounds, and concrete evaluations on `Empty`, `Unit`, `Fin n`, and `Bool × Bool`.
2. **Cover-$N$-freeness (`Order.IsCoverNFree`) and cover-twin-freeness (`Order.IsCoverTwinFree`)**:
   absence of Hasse-$N$ configurations `c ⋖ a`, `d ⋖ a`, `d ⋖ b`, `¬ c ⋖ b`, with `OrderIso`
   invariance, self-duality under `OrderDual`, triviality on subsingletons and linear orders,
   characterization via `SimpleGraph.hasse`, and the strict weakening
   `Order.IsNFree.isCoverNFree` holding for arbitrary partial orders.
3. **Edge posets (`Digraph.EdgePoset`, `Digraph.ArrowEdgePoset`)**:
   partial order on the arc set of an acyclic digraph (`e₁ ≤ e₂ ↔ e₁ = e₂ ∨ ReflTransGen
   D.Adj e₁.dst e₂.src`), unconditional covering characterization
   `Digraph.EdgePoset.covBy_iff_dst_eq_src`, isomorphism and reversal transport, exact
   correspondence between `TauCeti.ArrowWalk` lengths and global poset height, and cover-$N$-free
   and cover-twin-free properties.
4. **Representation characterizations and separation witnesses**:
   every finite cover-$N$-free poset is order-isomorphic to `Digraph.ArrowEdgePoset hQ` of a
   finite acyclic arrow family (multidigraph), and is order-isomorphic to `Digraph.EdgePoset hA`
   of a finite acyclic simple digraph if and only if it is both cover-$N$-free and
   cover-twin-free. Concrete witnesses on `Bool × Bool` (separating simple digraphs from
   multidigraphs) and a five-vertex acyclic digraph (separating `Order.IsCoverNFree` from
   `PaperLib.Order.IsNFree`, with global height `3`) complete the picture.

## Main declarations

- `Order.posetGlobalHeight`, `Order.posetGlobalHeight_cast_eq_chainHeight`,
  `Order.le_posetGlobalHeight_of_isChain`, `Order.exists_isChain_eq_posetGlobalHeight`,
  `Order.posetGlobalHeight_le_card`, `Order.posetGlobalHeight_orderIso`,
  `Order.posetGlobalHeight_eq_zero_iff_isEmpty`, `Order.posetGlobalHeight_le_of_rank_map`
- `Order.IsCoverNFree`, `Order.OrderIso.isCoverNFree_iff`, `Order.isCoverNFree_orderDual_iff`,
  `Order.isCoverNFree_iff_no_hasseN`, `Order.IsNFree.isCoverNFree`, `Order.IsCoverTwinFree`
- `Digraph.EdgePoset`, `Digraph.EdgePoset.equivArcSet`, `Digraph.EdgePoset.le_iff`,
  `Digraph.EdgePoset.lt_iff`, `Digraph.EdgePoset.covBy_iff_dst_eq_src`,
  `Digraph.Iso.edgePosetOrderIso`, `Digraph.EdgePoset.reverseOrderIso`
- `Digraph.EdgePoset.arrowWalk_length_le_posetGlobalHeight`,
  `Digraph.EdgePoset.exists_arrowWalk_length_ge_of_isChain`,
  `Digraph.EdgePoset.exists_arrowWalk_length_eq_posetGlobalHeight`
- `Digraph.ArrowEdgePoset`, `Digraph.isCoverNFree_edgePoset`, `Digraph.isCoverTwinFree_edgePoset`,
  `Digraph.exists_orderIso_arrowEdgePoset_of_isCoverNFree`,
  `Order.isCoverNFree_iff_exists_arrowEdgePoset`,
  `Digraph.exists_orderIso_edgePoset_of_isCoverNFree_and_isCoverTwinFree`,
  `Order.isCoverNFree_and_isCoverTwinFree_iff_exists_edgePoset`
- `Digraph.not_exists_orderIso_edgePoset_bool_prod_bool`, `Digraph.witnessDigraph`,
  `Digraph.not_isNFree_edgePoset_witnessDigraph`,
  `Digraph.posetGlobalHeight_edgePoset_witnessDigraph`
-/

@[expose] public section

universe u

open Function Relation

namespace Order

section PosetGlobalHeight

/-- The global chain height of a poset `P`: the maximum cardinality of a strictly increasing
chain in `P` (projected from `ℕ∞` to `ℕ`, coinciding with the exact maximum cardinality whenever
`P` is finite). -/
noncomputable def posetGlobalHeight (P : Type*) [PartialOrder P] : ℕ :=
  ((Set.univ : Set P).chainHeight (· < ·)).toNat

/-- Definitional unfolding of `Order.posetGlobalHeight`. -/
theorem posetGlobalHeight_def (P : Type*) [PartialOrder P] :
    posetGlobalHeight P = ((Set.univ : Set P).chainHeight (· < ·)).toNat := rfl

/-- Reversing the order preserves `Order.posetGlobalHeight`. -/
theorem posetGlobalHeight_orderDual (P : Type*) [PartialOrder P] :
    posetGlobalHeight Pᵒᵈ = posetGlobalHeight P := by
  let hrel : ((· < · : Pᵒᵈ → Pᵒᵈ → Prop) ≃r flip (· < · : P → P → Prop)) :=
    { toEquiv := OrderDual.ofDual, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have him : hrel '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective OrderDual.ofDual.surjective
  have hch := Set.chainHeight_eq_of_relIso (Set.univ : Set Pᵒᵈ) hrel
  rw [him, Set.chainHeight_flip] at hch
  rw [posetGlobalHeight_def, posetGlobalHeight_def, ← hch]

variable {P : Type*} [PartialOrder P]

/-- Casting `Order.posetGlobalHeight P` to `ℕ∞` recovers `Set.chainHeight (· < ·)` on
`Set.univ`. -/
theorem posetGlobalHeight_cast_eq_chainHeight [Finite P] :
    (posetGlobalHeight P : ℕ∞) = (Set.univ : Set P).chainHeight (· < ·) := by
  have hne : (Set.univ : Set P).chainHeight (· < ·) ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite Set.univ (· < ·) Set.finite_univ
  simpa only [posetGlobalHeight_def] using ENat.natCast_toNat hne

/-- Any strictly increasing chain in a finite poset `P` has cardinality at most
`Order.posetGlobalHeight P`. -/
theorem le_posetGlobalHeight_of_isChain [Finite P] {t : Set P} (hc : IsChain (· < ·) t) :
    t.ncard ≤ posetGlobalHeight P := by
  have hne : (Set.univ : Set P).chainHeight (· < ·) ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite Set.univ (· < ·) Set.finite_univ
  rw [Set.ncard_def, posetGlobalHeight_def]
  exact ENat.toNat_le_toNat
    (Set.encard_le_chainHeight_of_isChain Set.univ t (Set.subset_univ t) hc) hne

/-- Every finite poset `P` admits a strictly increasing chain attaining
`Order.posetGlobalHeight P`. -/
theorem exists_isChain_eq_posetGlobalHeight [Finite P] :
    ∃ t : Set P, t.ncard = posetGlobalHeight P ∧ IsChain (· < ·) t := by
  obtain ⟨t, -, henc, hc⟩ :=
    Set.exists_eq_chainHeight_of_finite (Set.univ : Set P) (· < ·) Set.finite_univ
  exact ⟨t, by rw [Set.ncard_def, henc, posetGlobalHeight_def], hc⟩

/-- The global chain height of a finite poset `P` is at most `Fintype.card P`. -/
theorem posetGlobalHeight_le_card [Fintype P] :
    posetGlobalHeight P ≤ Fintype.card P := by
  have hle : (Set.univ : Set P).chainHeight (· < ·) ≤ (Set.univ : Set P).encard :=
    Set.chainHeight_le_encard Set.univ (· < ·)
  rw [← posetGlobalHeight_cast_eq_chainHeight, Set.encard_univ,
    ENat.card_eq_coe_fintype_card] at hle
  exact Nat.cast_le.mp hle

/-- Order isomorphisms preserve `Order.posetGlobalHeight`. -/
theorem posetGlobalHeight_orderIso {Q : Type*} [PartialOrder Q] (e : P ≃o Q) :
    posetGlobalHeight Q = posetGlobalHeight P := by
  let hrel : ((· < · : P → P → Prop) ≃r (· < · : Q → Q → Prop)) :=
    { toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} ↦ e.lt_iff_lt }
  have him : hrel '' Set.univ = Set.univ := Set.image_univ_of_surjective e.surjective
  have hch := Set.chainHeight_eq_of_relIso (Set.univ : Set P) hrel
  rw [him] at hch
  rw [posetGlobalHeight_def, posetGlobalHeight_def, hch]

/-- A finite poset has global chain height `0` if and only if it is empty. -/
theorem posetGlobalHeight_eq_zero_iff_isEmpty [Finite P] :
    posetGlobalHeight P = 0 ↔ IsEmpty P := by
  rw [← Nat.cast_inj (R := ℕ∞), posetGlobalHeight_cast_eq_chainHeight, Nat.cast_zero,
    Set.chainHeight_eq_zero_iff, Set.univ_eq_empty_iff]

/-- A finite poset has positive global chain height if and only if it is nonempty. -/
theorem posetGlobalHeight_pos_iff_nonempty [Finite P] :
    0 < posetGlobalHeight P ↔ Nonempty P := by
  rw [Nat.pos_iff_ne_zero, ne_eq, posetGlobalHeight_eq_zero_iff_isEmpty, not_isEmpty_iff]

/-- Every empty poset has global chain height `0`. -/
theorem posetGlobalHeight_of_isEmpty [IsEmpty P] : posetGlobalHeight P = 0 :=
  posetGlobalHeight_eq_zero_iff_isEmpty.mpr ‹_›

/-- Every nonempty subsingleton poset has global chain height `1`. -/
theorem posetGlobalHeight_of_subsingleton [Subsingleton P] [Nonempty P] :
    posetGlobalHeight P = 1 := by
  have hc : IsChain (· < ·) (Set.univ : Set P) := fun a _ b _ hab ↦
    (hab (Subsingleton.elim a b)).elim
  have hch := Set.encard_eq_chainHeight_of_isChain (Set.univ : Set P) hc
  have hcard : (Set.univ : Set P).encard = 1 := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_unique, Nat.cast_one]
  rw [posetGlobalHeight_def, ← hch, hcard, ENat.toNat_one]

/-- Every finite linearly ordered type has global chain height equal to its cardinality. -/
theorem posetGlobalHeight_of_linearOrder {L : Type*} [LinearOrder L] [Fintype L] :
    posetGlobalHeight L = Fintype.card L := by
  have hc : IsChain (· < ·) (Set.univ : Set L) := isChain_of_trichotomous _
  have hch := Set.encard_eq_chainHeight_of_isChain (Set.univ : Set L) hc
  apply Nat.cast_injective (R := ℕ∞)
  rw [posetGlobalHeight_cast_eq_chainHeight, ← hch, Set.encard_univ, ENat.card_eq_coe_fintype_card]

/-- If `f : P → ℕ` strictly increases along `<` and takes values strictly below `k`, then
`Order.posetGlobalHeight P ≤ k`. -/
theorem posetGlobalHeight_le_of_rank_map (f : P → ℕ) (hf : ∀ ⦃x y : P⦄, x < y → f x < f y)
    {k : ℕ} (hk : ∀ x : P, f x < k) : posetGlobalHeight P ≤ k := by
  have hle : (Set.univ : Set P).chainHeight (· < ·) ≤ k := by
    rw [Set.chainHeight_eq_iSup]
    refine iSup_le fun t ↦ ?_
    have hinj : Set.InjOn f t.1 := fun x hx y hy hxy ↦ by
      by_contra hne
      rcases t.2.2 hx hy hne with hlt | hlt
      · exact (hf hlt).ne hxy
      · exact (hf hlt).ne hxy.symm
    have him : f '' t.1 ⊆ (Finset.range k : Set ℕ) := by
      rintro _ ⟨x, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hk x))
    calc
      t.1.encard = (f '' t.1).encard := (hinj.encard_image).symm
      _ ≤ (Finset.range k : Set ℕ).encard := Set.encard_le_encard him
      _ = k := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  rw [posetGlobalHeight_def]
  exact ENat.toNat_le_of_le_natCast hle

/-- If every element of `P` equals `a` or `b`, then `Order.posetGlobalHeight P ≤ 2`. -/
theorem posetGlobalHeight_le_two_of_forall_eq_or (a b : P) (hab : ∀ x : P, x = a ∨ x = b) :
    posetGlobalHeight P ≤ 2 := by
  classical
  have hle : (Set.univ : Set P).chainHeight (· < ·) ≤ 2 := by
    refine (Set.chainHeight_le_encard Set.univ (· < ·)).trans ?_
    have hsub : (Set.univ : Set P) ⊆ {a, b} := fun x _ ↦ hab x
    refine (Set.encard_le_encard hsub).trans ?_
    exact (Set.encard_insert_le {b} a).trans_eq (by rw [Set.encard_singleton]; norm_num)
  rw [posetGlobalHeight_def]
  exact ENat.toNat_le_of_le_natCast hle

/-- If `P` contains no three-element strict chain `a < b < c`, then `Order.posetGlobalHeight P ≤ 2`.
-/
theorem posetGlobalHeight_le_two_of_not_lt_lt (h : ∀ a b c : P, a < b → ¬ b < c) :
    posetGlobalHeight P ≤ 2 := by
  classical
  refine posetGlobalHeight_le_of_rank_map (fun x ↦ if ∃ a : P, a < x then 1 else 0)
    (fun x y hxy ↦ ?_) (fun x ↦ by split_ifs <;> omega)
  have hnx : ¬ ∃ a : P, a < x := fun ⟨a, hax⟩ ↦ h a x y hax hxy
  have hy : ∃ a : P, a < y := ⟨x, hxy⟩
  simp [hnx, hy]

/-- Any strictly monotone embedding `f : Fin k → P` into a finite poset witnesses
`k ≤ Order.posetGlobalHeight P`. -/
theorem le_posetGlobalHeight_of_strictMono [Finite P] {k : ℕ} (f : Fin k → P)
    (hf : StrictMono f) : k ≤ posetGlobalHeight P := by
  have hc : IsChain (· < ·) (Set.range f) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_or_gt_of_ne (fun hij ↦ hne (congrArg f hij)) with hlt | hgt
    · exact Or.inl (hf hlt)
    · exact Or.inr (hf hgt)
  have hcard : (Set.range f).ncard = k := by
    rw [Set.ncard_range_of_injective hf.injective, Nat.card_fin]
  simpa only [hcard] using le_posetGlobalHeight_of_isChain hc

section GlobalHeightWitnesses

/-- The empty poset has global chain height `0`. -/
@[simp] theorem posetGlobalHeight_empty : posetGlobalHeight Empty = 0 :=
  posetGlobalHeight_of_isEmpty

/-- The one-element poset `Unit` has global chain height `1`. -/
@[simp] theorem posetGlobalHeight_unit : posetGlobalHeight Unit = 1 :=
  posetGlobalHeight_of_subsingleton

/-- The finite chain `Fin n` has global chain height `n`. -/
@[simp] theorem posetGlobalHeight_fin (n : ℕ) : posetGlobalHeight (Fin n) = n := by
  rw [posetGlobalHeight_of_linearOrder, Fintype.card_fin]

/-- Concrete witness: `Order.posetGlobalHeight (Fin 3) = 3`. -/
theorem posetGlobalHeight_fin_three : posetGlobalHeight (Fin 3) = 3 := posetGlobalHeight_fin 3

/-- Concrete witness: the Boolean square `Bool × Bool` has global chain height `3`. -/
theorem posetGlobalHeight_bool_prod_bool : posetGlobalHeight (Bool × Bool) = 3 := by
  refine le_antisymm ?_ ?_
  · refine posetGlobalHeight_le_of_rank_map (fun p ↦ p.1.toNat + p.2.toNat) (fun x y hxy ↦ ?_)
      (fun p ↦ by cases p.1 <;> cases p.2 <;> decide)
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at hxy
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert hxy <;> decide
  · refine le_posetGlobalHeight_of_strictMono
      ![(false, false), (false, true), (true, true)] ?_
    intro i j hij
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def]
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

end GlobalHeightWitnesses
end PosetGlobalHeight

section CoverNFree

/-- A preorder `P` is *cover-$N$-free* (or has an $N$-free Hasse diagram) if whenever `c ⋖ a`,
`d ⋖ a`, and `d ⋖ b`, the relation `c ⋖ b` also holds. -/
def IsCoverNFree (P : Type*) [Preorder P] : Prop :=
  ∀ ⦃a b c d : P⦄, c ⋖ a → d ⋖ a → d ⋖ b → c ⋖ b

/-- Definitional unfolding of `Order.IsCoverNFree`. -/
lemma isCoverNFree_def (P : Type*) [Preorder P] :
    IsCoverNFree P = ∀ ⦃a b c d : P⦄, c ⋖ a → d ⋖ a → d ⋖ b → c ⋖ b := rfl

/-- Characterization of `Order.IsCoverNFree`. -/
@[grind =] theorem isCoverNFree_iff {P : Type*} [Preorder P] :
    IsCoverNFree P ↔ ∀ ⦃a b c d : P⦄, c ⋖ a → d ⋖ a → d ⋖ b → c ⋖ b := .rfl

/-- Transporting cover-$N$-freeness along an order isomorphism. -/
theorem IsCoverNFree.of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    (hP : IsCoverNFree P) : IsCoverNFree Q := by
  intro a b c d hca hda hdb
  rw [← e.apply_symm_apply c, ← e.apply_symm_apply b, apply_covBy_apply_iff e]
  exact hP ((apply_covBy_apply_iff e.symm).mpr hca) ((apply_covBy_apply_iff e.symm).mpr hda)
    ((apply_covBy_apply_iff e.symm).mpr hdb)

/-- Cover-$N$-freeness is invariant under order isomorphisms. -/
theorem OrderIso.isCoverNFree_iff {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    IsCoverNFree P ↔ IsCoverNFree Q :=
  ⟨fun hP ↦ hP.of_orderIso e, fun hQ ↦ hQ.of_orderIso e.symm⟩

/-- Cover-$N$-freeness is self-dual under `OrderDual`. -/
theorem isCoverNFree_orderDual_iff {P : Type*} [Preorder P] :
    IsCoverNFree Pᵒᵈ ↔ IsCoverNFree P := by
  constructor
  · intro h a b c d hca hda hdb
    exact toDual_covBy_toDual_iff.mp (h hdb.toDual hda.toDual hca.toDual)
  · intro h a b c d hca hda hdb
    exact ofDual_covBy_ofDual_iff.mp
      (h (ofDual_covBy_ofDual_iff.mp hdb) (ofDual_covBy_ofDual_iff.mp hda)
        (ofDual_covBy_ofDual_iff.mp hca))

/-- The order dual of a cover-$N$-free preorder is cover-$N$-free. -/
theorem IsCoverNFree.orderDual {P : Type*} [Preorder P] (h : IsCoverNFree P) :
    IsCoverNFree Pᵒᵈ := isCoverNFree_orderDual_iff.mpr h

/-- Every subsingleton preorder is cover-$N$-free. -/
theorem IsCoverNFree.of_subsingleton (P : Type*) [Preorder P] [Subsingleton P] :
    IsCoverNFree P := by
  intro a b c _ hca
  exact (ne_of_lt hca.lt (Subsingleton.elim c a)).elim

/-- Every linear order is cover-$N$-free. -/
theorem IsCoverNFree.of_linearOrder (P : Type*) [LinearOrder P] : IsCoverNFree P := by
  intro a b c d hca hda hdb
  rcases lt_trichotomy c d with hcd | rfl | hdc
  · exact (hca.2 hcd hda.lt).elim
  · exact hdb
  · exact (hda.2 hdc hca.lt).elim

/-- A directed Hasse edge `(SimpleGraph.hasse P).Adj x y` with `x < y` is equivalent to `x ⋖ y`.
-/
theorem covBy_iff_hasse_adj_and_lt {P : Type*} [Preorder P] {x y : P} :
    x ⋖ y ↔ (SimpleGraph.hasse P).Adj x y ∧ x < y := by
  rw [SimpleGraph.hasse_adj]
  refine ⟨fun h ↦ ⟨Or.inl h, h.lt⟩, ?_⟩
  rintro ⟨h | h, hlt⟩
  · exact h
  · exact (lt_asymm hlt h.lt).elim

/-- Directed Hasse-graph characterization: a preorder `P` is cover-$N$-free if and only if its
Hasse diagram `SimpleGraph.hasse P` contains no upward-oriented $N$-configuration `c ⋖ a`,
`d ⋖ a`, `d ⋖ b` with no Hasse edge between `c` and `b`. -/
theorem isCoverNFree_iff_no_hasseN {P : Type*} [Preorder P] :
    IsCoverNFree P ↔
      ¬ ∃ a b c d : P,
        (SimpleGraph.hasse P).Adj c a ∧ c < a ∧
        (SimpleGraph.hasse P).Adj d a ∧ d < a ∧
        (SimpleGraph.hasse P).Adj d b ∧ d < b ∧
        ¬ (SimpleGraph.hasse P).Adj c b := by
  constructor
  · rintro h ⟨a, b, c, d, hca, hca', hda, hda', hdb, hdb', hcb⟩
    have hcov : c ⋖ b := h (covBy_iff_hasse_adj_and_lt.mpr ⟨hca, hca'⟩)
      (covBy_iff_hasse_adj_and_lt.mpr ⟨hda, hda'⟩) (covBy_iff_hasse_adj_and_lt.mpr ⟨hdb, hdb'⟩)
    exact hcb ((covBy_iff_hasse_adj_and_lt.mp hcov).1)
  · intro h a b c d hca hda hdb
    by_contra hcb
    have hnot : ¬ (SimpleGraph.hasse P).Adj c b := by
      rw [SimpleGraph.hasse_adj]
      rintro (h₁ | h₂)
      · exact hcb h₁
      · exact hda.2 (lt_trans hdb.lt h₂.lt) hca.lt
    exact h ⟨a, b, c, d, Or.inl hca, hca.lt, Or.inl hda, hda.lt, Or.inl hdb, hdb.lt, hnot⟩

/-- Construct an order embedding `PaperLib.Order.NPoset ↪o P` from four elements
`x₀, x₁, x₂, x₃ : P` satisfying the exact comparability table of `PaperLib.Order.NPoset`. -/
def nPosetEmbeddingOfFour {P : Type*} [PartialOrder P]
    (x₀ x₁ x₂ x₃ : P)
    (h02 : x₀ ≤ x₂) (h12 : x₁ ≤ x₂) (h13 : x₁ ≤ x₃)
    (h01 : ¬ x₀ ≤ x₁) (h10 : ¬ x₁ ≤ x₀) (h03 : ¬ x₀ ≤ x₃) (h30 : ¬ x₃ ≤ x₀)
    (h20 : ¬ x₂ ≤ x₀) (h21 : ¬ x₂ ≤ x₁) (h31 : ¬ x₃ ≤ x₁)
    (h23 : ¬ x₂ ≤ x₃) (h32 : ¬ x₃ ≤ x₂) : PaperLib.Order.NPoset ↪o P where
  toFun z := match z.val with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃
  inj' a b hab := by
    rcases a with ⟨i⟩; rcases b with ⟨j⟩
    fin_cases i <;> fin_cases j <;> dsimp only at hab <;>
      [rfl; exact absurd hab.le h01; exact absurd hab.ge h20; exact absurd hab.le h03;
       exact absurd hab.le h10; rfl; exact absurd hab.ge h21; exact absurd hab.ge h31;
       exact absurd hab.le h20; exact absurd hab.le h21; rfl; exact absurd hab.le h23;
       exact absurd hab.le h30; exact absurd hab.le h31; exact absurd hab.le h32; rfl]
  map_rel_iff' {a b} := by
    rcases a with ⟨i⟩; rcases b with ⟨j⟩
    fin_cases i <;> fin_cases j <;> rw [PaperLib.Order.NPoset.le_iff] <;>
      [exact iff_of_true le_rfl (Or.inl rfl); exact iff_of_false h01 (by decide);
       exact iff_of_true h02 (by decide); exact iff_of_false h03 (by decide);
       exact iff_of_false h10 (by decide); exact iff_of_true le_rfl (Or.inl rfl);
       exact iff_of_true h12 (by decide); exact iff_of_true h13 (by decide);
       exact iff_of_false h20 (by decide); exact iff_of_false h21 (by decide);
       exact iff_of_true le_rfl (Or.inl rfl); exact iff_of_false h23 (by decide);
       exact iff_of_false h30 (by decide); exact iff_of_false h31 (by decide);
       exact iff_of_false h32 (by decide); exact iff_of_true le_rfl (Or.inl rfl)]

/-- Every $N$-free partial order `P` (in the induced-subposet sense `PaperLib.Order.IsNFree P`) is
cover-$N$-free. -/
theorem IsNFree.isCoverNFree {P : Type*} [PartialOrder P] (h : PaperLib.Order.IsNFree P) :
    IsCoverNFree P := by
  intro a b c d hca hda hdb
  by_cases hcd : c = d
  · exact hcd ▸ hdb
  by_cases hab : a = b
  · exact hab ▸ hca
  have hncd : ¬ c ≤ d := fun hle ↦ hca.2 (lt_of_le_of_ne hle hcd) hda.lt
  have hndc : ¬ d ≤ c := fun hle ↦ hda.2 (lt_of_le_of_ne hle (Ne.symm hcd)) hca.lt
  have hnab : ¬ a ≤ b := fun hle ↦ hdb.2 hda.lt (lt_of_le_of_ne hle hab)
  have hnba : ¬ b ≤ a := fun hle ↦ hda.2 hdb.lt (lt_of_le_of_ne hle (Ne.symm hab))
  have hnbc : ¬ b ≤ c := fun hle ↦ hda.2 (lt_of_lt_of_le hdb.lt hle) hca.lt
  have hcb_le : c ≤ b := by
    by_contra hncb
    exact h.false (nPosetEmbeddingOfFour c d a b hca.le hda.le hdb.le
      hncd hndc hncb hnbc hca.lt.not_ge hda.lt.not_ge hdb.lt.not_ge hnab hnba)
  have hcb_lt : c < b := lt_of_le_not_ge hcb_le hnbc
  by_contra hncov
  obtain ⟨m, hcm, hmb⟩ := (not_covBy_iff hcb_lt).mp hncov
  have hndm : ¬ d ≤ m := fun hdm ↦ by
    have hne : d ≠ m := fun heq ↦ hncd (hcm.trans_eq heq.symm).le
    exact hdb.2 (lt_of_le_of_ne hdm hne) hmb
  have hnmd : ¬ m ≤ d := fun hmd ↦ hncd (hcm.trans_le hmd).le
  have hnam : ¬ a ≤ m := fun ham ↦ hnab (ham.trans hmb.le)
  have hnma : ¬ m ≤ a := fun hma ↦ by
    rcases eq_or_lt_of_le hma with rfl | hlt
    · exact hnab hmb.le
    · exact hca.2 hcm hlt
  exact h.false (nPosetEmbeddingOfFour d c a m hda.le hca.le hcm.le
    hndc hncd hndm hnmd hda.lt.not_ge hca.lt.not_ge hcm.not_ge hnam hnma)

/-- A preorder `P` is *cover-twin-free* if no two distinct elements share both a lower cover and an
upper cover. This property characterizes simple digraph edge posets among cover-$N$-free posets.
-/
def IsCoverTwinFree (P : Type*) [Preorder P] : Prop :=
  ∀ ⦃x y : P⦄, (∃ a : P, a ⋖ x ∧ a ⋖ y) → (∃ b : P, x ⋖ b ∧ y ⋖ b) → x = y

/-- Definitional unfolding of `Order.IsCoverTwinFree`. -/
lemma isCoverTwinFree_def (P : Type*) [Preorder P] :
    IsCoverTwinFree P =
      ∀ ⦃x y : P⦄, (∃ a : P, a ⋖ x ∧ a ⋖ y) → (∃ b : P, x ⋖ b ∧ y ⋖ b) → x = y := rfl

/-- Characterization of `Order.IsCoverTwinFree`. -/
@[grind =] theorem isCoverTwinFree_iff {P : Type*} [Preorder P] :
    IsCoverTwinFree P ↔
      ∀ ⦃x y : P⦄, (∃ a : P, a ⋖ x ∧ a ⋖ y) → (∃ b : P, x ⋖ b ∧ y ⋖ b) → x = y := .rfl

/-- Transporting cover-twin-freeness along an order isomorphism. -/
theorem IsCoverTwinFree.of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    (hP : IsCoverTwinFree P) : IsCoverTwinFree Q := by
  intro x y ⟨a, hax, hay⟩ ⟨b, hxb, hyb⟩
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
  exact congrArg e (hP ⟨e.symm a, (apply_covBy_apply_iff e.symm).mpr hax,
    (apply_covBy_apply_iff e.symm).mpr hay⟩ ⟨e.symm b, (apply_covBy_apply_iff e.symm).mpr hxb,
    (apply_covBy_apply_iff e.symm).mpr hyb⟩)

/-- Cover-twin-freeness is invariant under order isomorphisms. -/
theorem OrderIso.isCoverTwinFree_iff {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    IsCoverTwinFree P ↔ IsCoverTwinFree Q :=
  ⟨fun hP ↦ hP.of_orderIso e, fun hQ ↦ hQ.of_orderIso e.symm⟩

/-- Cover-twin-freeness is self-dual under `OrderDual`. -/
theorem isCoverTwinFree_orderDual_iff {P : Type*} [Preorder P] :
    IsCoverTwinFree Pᵒᵈ ↔ IsCoverTwinFree P := by
  constructor
  · intro h x y ⟨a, hax, hay⟩ ⟨b, hxb, hyb⟩
    exact congrArg OrderDual.ofDual (h ⟨OrderDual.toDual b, hxb.toDual, hyb.toDual⟩
      ⟨OrderDual.toDual a, hax.toDual, hay.toDual⟩)
  · intro h x y ⟨a, hax, hay⟩ ⟨b, hxb, hyb⟩
    exact congrArg OrderDual.toDual (h ⟨OrderDual.ofDual b,
      ofDual_covBy_ofDual_iff.mp hxb, ofDual_covBy_ofDual_iff.mp hyb⟩
      ⟨OrderDual.ofDual a, ofDual_covBy_ofDual_iff.mp hax,
        ofDual_covBy_ofDual_iff.mp hay⟩)

/-- Every subsingleton preorder is cover-twin-free. -/
theorem IsCoverTwinFree.of_subsingleton (P : Type*) [Preorder P] [Subsingleton P] :
    IsCoverTwinFree P := fun x y _ _ ↦ Subsingleton.elim x y

/-- Every linear order is cover-twin-free. -/
theorem IsCoverTwinFree.of_linearOrder (P : Type*) [LinearOrder P] : IsCoverTwinFree P := by
  intro x y ⟨a, hax, hay⟩ _
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact (hay.2 hax.lt hxy).elim
  · rfl
  · exact (hax.2 hay.lt hyx).elim

/-- In a finite partial order, `x < y` holds if and only if `x` and `y` are joined by a
nonempty sequence of covering relations `Relation.TransGen (· ⋖ ·) x y`. -/
theorem transGen_covBy_iff_lt {P : Type*} [PartialOrder P] [Finite P] {x y : P} :
    TransGen (· ⋖ ·) x y ↔ x < y := by
  constructor
  · intro h
    induction h with
    | single hcov => exact hcov.lt
    | tail _ hcov ih => exact ih.trans hcov.lt
  · intro hxy
    have : IsTrans P (flip (· < · : P → P → Prop)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
    have : Std.Irrefl (flip (· < · : P → P → Prop)) := ⟨lt_irrefl⟩
    have hwf : WellFounded (flip (· < · : P → P → Prop)) :=
      Finite.wellFounded_of_trans_of_irrefl (flip (· < ·))
    have hgen : ∀ a : P, a < y → TransGen (· ⋖ ·) a y := by
      intro a
      induction a using hwf.induction with
      | h a ih =>
        intro hay
        let S : Set P := {z : P | a < z ∧ z ≤ y}
        have hSne : S.Nonempty := ⟨y, hay, le_rfl⟩
        have hwf_lt : WellFounded (· < · : P → P → Prop) :=
          Finite.wellFounded_of_trans_of_irrefl (· < ·)
        let z := hwf_lt.min S hSne
        have hz : z ∈ S := hwf_lt.min_mem S hSne
        have hcov : a ⋖ z := ⟨hz.1, fun w haw hwz ↦
          absurd hwz (hwf_lt.not_lt_min S (show w ∈ S from ⟨haw, hwz.le.trans hz.2⟩))⟩
        rcases eq_or_lt_of_le hz.2 with hzy | hzy
        · rw [hzy] at hcov
          exact TransGen.single hcov
        · exact TransGen.head hcov (ih z hz.1 hzy)
    exact hgen x hxy

/-- In a finite partial order, `x ≤ y` holds if and only if `Relation.ReflTransGen (· ⋖ ·) x y`.
-/
theorem reflTransGen_covBy_iff_le {P : Type*} [PartialOrder P] [Finite P] {x y : P} :
    ReflTransGen (· ⋖ ·) x y ↔ x ≤ y := by
  rw [reflTransGen_iff_eq_or_transGen, transGen_covBy_iff_lt, le_iff_eq_or_lt]
  exact or_congr eq_comm Iff.rfl

end CoverNFree

end Order

namespace Digraph

section EdgePoset

/-- The edge poset `P_E(D)` of an acyclic digraph `D`: its elements are the directed arcs
`D.Adj src dst`, ordered by `e₁ ≤ e₂ ↔ e₁ = e₂ ∨ ReflTransGen D.Adj e₁.dst e₂.src`. -/
@[ext]
structure EdgePoset {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) where
  /-- The tail (source) vertex of the arc. -/
  src : V
  /-- The head (target) vertex of the arc. -/
  dst : V
  /-- Witness that `(src, dst)` is an arc of `D`. -/
  adj : D.Adj src dst

namespace EdgePoset

variable {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)

/-- Canonical bijection between `EdgePoset hD` and `D.arcSet`. -/
def equivArcSet : EdgePoset hD ≃ D.arcSet where
  toFun e := ⟨(e.src, e.dst), e.adj⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivArcSet_apply (e : EdgePoset hD) :
    (equivArcSet hD e : V × V) = (e.src, e.dst) := rfl

@[simp, grind =] theorem equivArcSet_symm_apply (p : D.arcSet) :
    (equivArcSet hD).symm p = ⟨p.1.1, p.1.2, p.2⟩ := rfl

instance instDecidableEq [DecidableEq V] : DecidableEq (EdgePoset hD) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.src = e₂.src ∧ e₁.dst = e₂.dst) EdgePoset.ext_iff.symm

noncomputable instance instFintype [Fintype V] : Fintype (EdgePoset hD) := by
  classical exact Fintype.ofEquiv D.arcSet (equivArcSet hD).symm

instance instFinite [Finite V] : Finite (EdgePoset hD) :=
  Finite.of_equiv D.arcSet (equivArcSet hD).symm

/-- The cardinality of `EdgePoset hD` on a finite vertex type equals `D.arcCount`. -/
theorem card_eq_arcCount [Fintype V] : Fintype.card (EdgePoset hD) = D.arcCount := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (equivArcSet hD), Nat.card_coe_set_eq,
    arcCount_def]

instance instPartialOrder : PartialOrder (EdgePoset hD) where
  le e₁ e₂ := e₁ = e₂ ∨ ReflTransGen D.Adj e₁.dst e₂.src
  le_refl _ := Or.inl rfl
  le_trans e₁ e₂ e₃ h₁₂ h₂₃ := by
    rcases h₁₂ with rfl | h₁
    · exact h₂₃
    rcases h₂₃ with rfl | h₂
    · exact Or.inr h₁
    exact Or.inr ((h₁.tail e₂.adj).trans h₂)
  le_antisymm e₁ e₂ h₁₂ h₂₁ := by
    rcases h₁₂ with rfl | h₁
    · rfl
    rcases h₂₁ with rfl | h₂
    · rfl
    exact (hD e₁.src (TransGen.head' e₁.adj ((h₁.tail e₂.adj).trans h₂))).elim

variable {hD}

/-- Weak order characterization in `EdgePoset hD`. -/
theorem le_iff {e₁ e₂ : EdgePoset hD} :
    e₁ ≤ e₂ ↔ e₁ = e₂ ∨ ReflTransGen D.Adj e₁.dst e₂.src := .rfl

/-- Strict order characterization in `EdgePoset hD`: `e₁ < e₂` holds if and only if
`ReflTransGen D.Adj e₁.dst e₂.src`. -/
@[grind =] theorem lt_iff {e₁ e₂ : EdgePoset hD} :
    e₁ < e₂ ↔ ReflTransGen D.Adj e₁.dst e₂.src := by
  constructor
  · rintro ⟨h₁₂, hnot⟩
    rcases le_iff.mp h₁₂ with rfl | hreach
    · exact absurd (Or.inl rfl) hnot
    · exact hreach
  · intro hreach
    refine ⟨le_iff.mpr (Or.inr hreach), fun h₂₁ ↦ ?_⟩
    have heq : e₁ = e₂ := le_antisymm (le_iff.mpr (Or.inr hreach)) h₂₁
    rw [← heq] at hreach
    exact hD e₁.src (TransGen.head' e₁.adj hreach)

/-- Consecutive arcs (`e₁.dst = e₂.src`) are strictly ordered in `EdgePoset hD`. -/
theorem lt_of_dst_eq_src {e₁ e₂ : EdgePoset hD} (h : e₁.dst = e₂.src) : e₁ < e₂ :=
  lt_iff.mpr (h ▸ ReflTransGen.refl)

/-- Covering characterization in `EdgePoset hD`: `e₁ ⋖ e₂` if and only if `e₁.dst = e₂.src`,
unconditionally for every acyclic digraph `D`. -/
@[simp, grind =] theorem covBy_iff_dst_eq_src {e₁ e₂ : EdgePoset hD} :
    e₁ ⋖ e₂ ↔ e₁.dst = e₂.src := by
  constructor
  · rintro ⟨hlt, hno⟩
    rcases reflTransGen_iff_eq_or_transGen.mp (lt_iff.mp hlt) with heq | htr
    · exact heq.symm
    · obtain ⟨w, hadj, hrest⟩ := TransGen.head'_iff.mp htr
      exact (hno (lt_of_dst_eq_src (e₂ := ⟨e₁.dst, w, hadj⟩) rfl) (lt_iff.mpr hrest)).elim
  · intro heq
    refine ⟨lt_of_dst_eq_src heq, fun e₃ h₁₃ h₃₂ ↦ ?_⟩
    have h₁ : ReflTransGen D.Adj e₂.src e₃.src := heq ▸ lt_iff.mp h₁₃
    have h₂ : ReflTransGen D.Adj e₃.dst e₂.src := lt_iff.mp h₃₂
    rcases reflTransGen_iff_eq_or_transGen.mp h₁ with hEq | htr
    · exact hD e₃.src (TransGen.head' e₃.adj (h₂.trans (hEq ▸ ReflTransGen.refl)))
    · exact hD e₃.src ((TransGen.head' e₃.adj h₂).trans htr)

/-- Reversing an acyclic digraph `D` corresponds to taking the order dual of its edge poset. -/
def reverseOrderIso (hD : D.IsAcyclic) :
    EdgePoset hD.reverse ≃o (EdgePoset hD)ᵒᵈ where
  toFun e := OrderDual.toDual ⟨e.dst, e.src, e.adj⟩
  invFun e := ⟨(OrderDual.ofDual e).dst, (OrderDual.ofDual e).src, (OrderDual.ofDual e).adj⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {e₁ e₂} := by
    change OrderDual.toDual (⟨e₁.dst, e₁.src, e₁.adj⟩ : EdgePoset hD) ≤
      OrderDual.toDual ⟨e₂.dst, e₂.src, e₂.adj⟩ ↔ e₁ ≤ e₂
    rw [OrderDual.toDual_le_toDual, le_iff, le_iff, reflTransGen_reverse_iff]
    refine or_congr ?_ Iff.rfl
    constructor
    · intro h
      ext <;> [exact (congrArg EdgePoset.dst h).symm; exact (congrArg EdgePoset.src h).symm]
    · intro h
      ext <;> [exact (congrArg EdgePoset.dst h).symm; exact (congrArg EdgePoset.src h).symm]

@[simp, grind =] theorem reverseOrderIso_apply (hD : D.IsAcyclic) (e : EdgePoset hD.reverse) :
    reverseOrderIso hD e = OrderDual.toDual ⟨e.dst, e.src, e.adj⟩ := rfl

@[simp, grind =] theorem reverseOrderIso_symm_apply (hD : D.IsAcyclic) (e : (EdgePoset hD)ᵒᵈ) :
    (reverseOrderIso hD).symm e =
      ⟨(OrderDual.ofDual e).dst, (OrderDual.ofDual e).src, (OrderDual.ofDual e).adj⟩ := rfl

end EdgePoset

private theorem reflTransGen_map_iso_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {u v : V} :
    ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · intro h
    suffices ∀ {x y : W}, ReflTransGen E.Adj x y → ReflTransGen D.Adj (φ.symm x) (φ.symm y) by
      simpa using this h
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Digraph isomorphisms induce order isomorphisms between edge posets. -/
def Iso.edgePosetOrderIso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (hD : D.IsAcyclic) (hE : E.IsAcyclic) : EdgePoset hD ≃o EdgePoset hE where
  toFun e := ⟨φ e.src, φ e.dst, φ.map_rel_iff.mpr e.adj⟩
  invFun e := ⟨φ.symm e.src, φ.symm e.dst, φ.symm.map_rel_iff.mpr e.adj⟩
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp
  map_rel_iff' {e₁ e₂} := by
    change (⟨φ e₁.src, φ e₁.dst, _⟩ : EdgePoset hE) ≤ ⟨φ e₂.src, φ e₂.dst, _⟩ ↔ e₁ ≤ e₂
    rw [EdgePoset.le_iff, EdgePoset.le_iff, reflTransGen_map_iso_iff φ]
    refine or_congr ?_ Iff.rfl
    constructor
    · intro h
      ext <;> apply φ.injective
      · exact congrArg EdgePoset.src h
      · exact congrArg EdgePoset.dst h
    · intro h; subst h; rfl

@[simp, grind =] theorem Iso.edgePosetOrderIso_apply {V W : Type*} {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (hD : D.IsAcyclic) (hE : E.IsAcyclic) (e : EdgePoset hD) :
    φ.edgePosetOrderIso hD hE e = ⟨φ e.src, φ e.dst, φ.map_rel_iff.mpr e.adj⟩ := rfl

@[simp, grind =] theorem Iso.edgePosetOrderIso_symm_apply {V W : Type*} {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (hD : D.IsAcyclic) (hE : E.IsAcyclic) (e : EdgePoset hE) :
    (φ.edgePosetOrderIso hD hE).symm e =
      ⟨φ.symm e.src, φ.symm e.dst, φ.symm.map_rel_iff.mpr e.adj⟩ := rfl

end EdgePoset

section WalkChainCorrespondence

namespace EdgePoset

variable {V : Type*} {D : Digraph V} {hD : D.IsAcyclic}

/-- The list of edges in `EdgePoset hD` traversed by a directed walk `p`. -/
def arrowWalkEdges {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) : List (EdgePoset hD) :=
  p.arrows.map fun a ↦ ⟨a.1, a.2.1, a.2.2.down⟩

@[simp] theorem arrowWalkEdges_nil (u : V) :
    arrowWalkEdges (hD := hD) (TauCeti.ArrowWalk.nil u) = [] := by
  rw [arrowWalkEdges, TauCeti.ArrowWalk.arrows_nil, List.map_nil]

@[simp] theorem arrowWalkEdges_cons {u w v : V} (p : TauCeti.ArrowWalk D.AdjHom u w)
    (e : D.AdjHom w v) :
    arrowWalkEdges (hD := hD) (p.cons e) = arrowWalkEdges p ++ [⟨w, v, e.down⟩] := by
  rw [arrowWalkEdges, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton]
  rfl

@[simp] theorem length_arrowWalkEdges {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (arrowWalkEdges (hD := hD) p).length = p.length := by
  rw [arrowWalkEdges, List.length_map, TauCeti.ArrowWalk.length_arrows]

private lemma reach_end_of_mem_arrowWalkEdges {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    {e : EdgePoset hD} (he : e ∈ arrowWalkEdges (hD := hD) p) :
    ReflTransGen D.Adj e.dst v := by
  induction p with
  | nil => rw [arrowWalkEdges_nil] at he; simp at he
  | @cons w z q a ih =>
    let q' : TauCeti.ArrowWalk D.AdjHom u w := q
    let a' : D.AdjHom w z := a
    have he' : e ∈ arrowWalkEdges (hD := hD) (q'.cons a') := he
    rw [arrowWalkEdges_cons, List.mem_append, List.mem_singleton] at he'
    rcases he' with hq | rfl
    · exact (ih hq).tail a'.down
    · exact .refl

/-- The edges traversed by a walk in an acyclic digraph form a strictly increasing chain in
`EdgePoset hD` with no duplicate edges. -/
theorem nodup_and_isChain_arrowWalkEdges {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (arrowWalkEdges (hD := hD) p).Nodup ∧
      IsChain (· < ·) {e : EdgePoset hD | e ∈ arrowWalkEdges (hD := hD) p} := by
  induction p with
  | nil => simp [arrowWalkEdges_nil]
  | @cons w z q a ih =>
    let q' : TauCeti.ArrowWalk D.AdjHom u w := q
    let a' : D.AdjHom w z := a
    let e₀ : EdgePoset hD := ⟨w, z, a'.down⟩
    have hlt_all : ∀ e ∈ arrowWalkEdges (hD := hD) q', e < e₀ := fun e he ↦
      lt_iff.mpr (reach_end_of_mem_arrowWalkEdges q' he)
    have hnot : e₀ ∉ arrowWalkEdges (hD := hD) q' :=
      fun hmem ↦ lt_irrefl e₀ (hlt_all e₀ hmem)
    have hnodup : (arrowWalkEdges (hD := hD) (q'.cons a')).Nodup := by
      rw [arrowWalkEdges_cons, List.nodup_append]
      exact ⟨ih.1, List.nodup_singleton e₀, fun x hx y hy ↦ by
        rw [List.mem_singleton] at hy; subst hy; exact fun h ↦ by subst h; exact hnot hx⟩
    have hset : {e : EdgePoset hD | e ∈ arrowWalkEdges (hD := hD) (q'.cons a')} =
        insert e₀ {e : EdgePoset hD | e ∈ arrowWalkEdges (hD := hD) q'} := by
      ext e
      rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_ofPred_eq, arrowWalkEdges_cons,
        List.mem_append, List.mem_singleton, or_comm]
    have hchain : IsChain (· < ·) (insert e₀ {e : EdgePoset hD | e ∈ arrowWalkEdges q'}) :=
      ih.2.insert fun e he _ ↦ Or.inr (hlt_all e he)
    exact ⟨hnodup, hset ▸ hchain⟩

/-- Every directed walk `p : TauCeti.ArrowWalk D.AdjHom u v` yields a strict chain in
`EdgePoset hD` of cardinality `p.length`. -/
theorem exists_isChain_ncard_eq_length {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ t : Set (EdgePoset hD), t.ncard = p.length ∧ IsChain (· < ·) t := by
  classical
  let l := arrowWalkEdges (hD := hD) p
  obtain ⟨hnodup, hchain⟩ := nodup_and_isChain_arrowWalkEdges (hD := hD) p
  refine ⟨{e | e ∈ l}, ?_, hchain⟩
  have hcoe : ({e | e ∈ l} : Set (EdgePoset hD)) = (l.toFinset : Set (EdgePoset hD)) := by
    ext e; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, length_arrowWalkEdges]

/-- On a finite acyclic digraph, the length of every directed walk is at most
`Order.posetGlobalHeight (EdgePoset hD)`. -/
theorem arrowWalk_length_le_posetGlobalHeight [Finite V] {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    p.length ≤ Order.posetGlobalHeight (EdgePoset hD) := by
  obtain ⟨t, hcard, hchain⟩ := exists_isChain_ncard_eq_length (hD := hD) p
  exact hcard ▸ Order.le_posetGlobalHeight_of_isChain hchain

private theorem exists_arrowWalk_end_dst_of_isChain :
    ∀ (n : ℕ) (t : Set (EdgePoset hD)), t.Finite → t.Nonempty → t.ncard = n →
      IsChain (· < ·) t →
      ∀ eMax ∈ t, (∀ e ∈ t, e ≤ eMax) →
        ∃ (u : V) (p : TauCeti.ArrowWalk D.AdjHom u eMax.dst), t.ncard ≤ p.length := by
  intro n
  induction n with
  | zero =>
    intro t ht hne hcard
    exfalso
    have hpos : 0 < t.ncard := (Set.ncard_pos ht).mpr hne
    omega
  | succ k ih =>
    intro t ht _ hcard hc eMax heMax htop
    let t' : Set (EdgePoset hD) := t \ {eMax}
    have ht'_fin : t'.Finite := ht.sdiff
    have ht'_card : t'.ncard = k := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr heMax), Set.ncard_singleton, hcard]
      simp
    rcases eq_or_ne k 0 with rfl | hk
    · refine ⟨eMax.src, (TauCeti.ArrowWalk.nil eMax.src).cons ⟨eMax.adj⟩, ?_⟩
      change t.ncard ≤ 1
      omega
    · have ht'_ne : t'.Nonempty := (Set.ncard_pos ht'_fin).mp (by omega)
      obtain ⟨ePrev, hePrev, hePrev_max⟩ := ht'_fin.exists_maximal ht'_ne
      have hePrev_top : ∀ e ∈ t', e ≤ ePrev := by
        intro e he
        rcases eq_or_ne e ePrev with rfl | hne
        · exact le_rfl
        · rcases (hc.mono Set.sdiff_subset) he hePrev hne with hlt | hgt
          · exact hlt.le
          · exact (not_le_of_gt hgt (hePrev_max he hgt.le)).elim
      obtain ⟨u, p, hp⟩ := ih t' ht'_fin ht'_ne ht'_card (hc.mono Set.sdiff_subset) ePrev
        hePrev hePrev_top
      have hlt : ePrev < eMax := lt_of_le_of_ne (htop ePrev hePrev.1) hePrev.2
      obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (lt_iff.mp hlt)
      refine ⟨u, (p.comp q).cons ⟨eMax.adj⟩, ?_⟩
      have hcomp : (p.comp q).length = p.length + q.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u ePrev.dst p eMax.src q
      change t.ncard ≤ (p.comp q).length + 1
      omega

/-- Every finite nonempty strict chain `t` in `EdgePoset hD` produces a directed walk in `D` of
length at least `t.ncard`. -/
theorem exists_arrowWalk_length_ge_of_isChain {t : Set (EdgePoset hD)} (ht : t.Finite)
    (hne : t.Nonempty) (hc : IsChain (· < ·) t) :
    ∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), t.ncard ≤ p.length := by
  obtain ⟨eMax, heMax, hmax⟩ := ht.exists_maximal hne
  have htop : ∀ e ∈ t, e ≤ eMax := fun e he ↦ by
    rcases eq_or_ne e eMax with rfl | hne'
    · exact le_rfl
    · rcases hc he heMax hne' with hlt | hgt
      · exact hlt.le
      · exact (not_le_of_gt hgt (hmax he hgt.le)).elim
  obtain ⟨u, p, hp⟩ := exists_arrowWalk_end_dst_of_isChain t.ncard t ht hne rfl hc eMax heMax htop
  exact ⟨u, eMax.dst, p, hp⟩

/-- When `EdgePoset hD` has positive global chain height on a finite vertex type, some directed
walk in `D` attains length `Order.posetGlobalHeight (EdgePoset hD)`. -/
theorem exists_arrowWalk_length_eq_posetGlobalHeight_of_pos [Finite V]
    (hpos : 0 < Order.posetGlobalHeight (EdgePoset hD)) :
    ∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v),
      p.length = Order.posetGlobalHeight (EdgePoset hD) := by
  obtain ⟨t, hcard, hc⟩ := Order.exists_isChain_eq_posetGlobalHeight (P := EdgePoset hD)
  have hne : t.Nonempty := (Set.ncard_pos (Set.toFinite t)).mp (by omega)
  obtain ⟨u, v, p, hp⟩ := exists_arrowWalk_length_ge_of_isChain (Set.toFinite t) hne hc
  exact ⟨u, v, p, le_antisymm (arrowWalk_length_le_posetGlobalHeight p) (hcard ▸ hp)⟩

/-- On any finite nonempty acyclic digraph, some directed walk attains length equal to
`Order.posetGlobalHeight (EdgePoset hD)`. -/
theorem exists_arrowWalk_length_eq_posetGlobalHeight [Finite V] [Nonempty V] :
    ∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v),
      p.length = Order.posetGlobalHeight (EdgePoset hD) := by
  rcases Nat.eq_zero_or_pos (Order.posetGlobalHeight (EdgePoset hD)) with h0 | hpos
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨v, v, TauCeti.ArrowWalk.nil v, h0.symm⟩
  · exact exists_arrowWalk_length_eq_posetGlobalHeight_of_pos hpos

end EdgePoset
end WalkChainCorrespondence

section ArrowEdgePoset

/-- The edge poset of an acyclic explicit arrow family (multidigraph) `Q : V → V → Type*`
satisfying `@TauCeti.Quiver.IsAcyclic V ⟨Q⟩`, allowing parallel arcs between the same endpoints. -/
structure ArrowEdgePoset {V : Type*} {Q : V → V → Type*}
    (hQ : @TauCeti.Quiver.IsAcyclic V ⟨Q⟩) where
  /-- The source vertex of the arrow. -/
  src : V
  /-- The target vertex of the arrow. -/
  dst : V
  /-- The underlying arrow in `Q src dst`. -/
  arrow : Q src dst

namespace ArrowEdgePoset

variable {V : Type*} {Q : V → V → Type*} (hQ : @TauCeti.Quiver.IsAcyclic V ⟨Q⟩)

/-- Canonical bijection between `ArrowEdgePoset hQ` and `Σ u v : V, Q u v`. -/
def equivSigma : ArrowEdgePoset hQ ≃ Σ u v : V, Q u v where
  toFun e := ⟨e.src, e.dst, e.arrow⟩
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite [Finite V] [∀ u v : V, Finite (Q u v)] : Finite (ArrowEdgePoset hQ) :=
  Finite.of_equiv (Σ u v : V, Q u v) (equivSigma hQ).symm

noncomputable instance instFintype [Fintype V] [∀ u v : V, Fintype (Q u v)] :
    Fintype (ArrowEdgePoset hQ) :=
  Fintype.ofEquiv (Σ u v : V, Q u v) (equivSigma hQ).symm

private lemma not_transGen_self (hQ : @TauCeti.Quiver.IsAcyclic V ⟨Q⟩) (u : V) :
    ¬ TransGen (fun x y : V ↦ Nonempty (Q x y)) u u := by
  intro huu
  obtain ⟨w, hwu, ⟨a⟩⟩ := TransGen.tail'_iff.mp huu
  obtain ⟨q⟩ := (@Quiver.reachable_iff_reflTransGen V ⟨Q⟩ u w).mpr hwu
  let q' : TauCeti.ArrowWalk Q u w := q
  exact (@TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos V ⟨Q⟩).mp hQ (q'.cons a)
    (Nat.succ_pos _)

instance instPartialOrder : PartialOrder (ArrowEdgePoset hQ) where
  le e₁ e₂ := e₁ = e₂ ∨ ReflTransGen (fun x y : V ↦ Nonempty (Q x y)) e₁.dst e₂.src
  le_refl _ := Or.inl rfl
  le_trans e₁ e₂ e₃ h₁₂ h₂₃ := by
    rcases h₁₂ with rfl | h₁
    · exact h₂₃
    rcases h₂₃ with rfl | h₂
    · exact Or.inr h₁
    exact Or.inr ((h₁.tail ⟨e₂.arrow⟩).trans h₂)
  le_antisymm e₁ e₂ h₁₂ h₂₁ := by
    rcases h₁₂ with rfl | h₁
    · rfl
    rcases h₂₁ with rfl | h₂
    · rfl
    exact (not_transGen_self hQ e₁.src
      (TransGen.head' ⟨e₁.arrow⟩ ((h₁.tail ⟨e₂.arrow⟩).trans h₂))).elim

variable {hQ}

/-- Weak order characterization in `ArrowEdgePoset hQ`. -/
theorem le_iff {e₁ e₂ : ArrowEdgePoset hQ} :
    e₁ ≤ e₂ ↔ e₁ = e₂ ∨ ReflTransGen (fun x y : V ↦ Nonempty (Q x y)) e₁.dst e₂.src := .rfl

/-- Strict order characterization in `ArrowEdgePoset hQ`. -/
@[grind =] theorem lt_iff {e₁ e₂ : ArrowEdgePoset hQ} :
    e₁ < e₂ ↔ ReflTransGen (fun x y : V ↦ Nonempty (Q x y)) e₁.dst e₂.src := by
  constructor
  · rintro ⟨h₁₂, hnot⟩
    rcases le_iff.mp h₁₂ with rfl | hreach
    · exact absurd (Or.inl rfl) hnot
    · exact hreach
  · intro hreach
    refine ⟨le_iff.mpr (Or.inr hreach), fun h₂₁ ↦ ?_⟩
    have heq : e₁ = e₂ := le_antisymm (le_iff.mpr (Or.inr hreach)) h₂₁
    rw [← heq] at hreach
    exact not_transGen_self hQ e₁.src (TransGen.head' ⟨e₁.arrow⟩ hreach)

/-- Consecutive arrows (`e₁.dst = e₂.src`) are strictly ordered in `ArrowEdgePoset hQ`. -/
theorem lt_of_dst_eq_src {e₁ e₂ : ArrowEdgePoset hQ} (h : e₁.dst = e₂.src) : e₁ < e₂ :=
  lt_iff.mpr (h ▸ ReflTransGen.refl)

/-- Covering characterization in `ArrowEdgePoset hQ`: `e₁ ⋖ e₂` if and only if `e₁.dst = e₂.src`,
unconditionally for every acyclic arrow family `Q`. -/
@[simp, grind =] theorem covBy_iff_dst_eq_src {e₁ e₂ : ArrowEdgePoset hQ} :
    e₁ ⋖ e₂ ↔ e₁.dst = e₂.src := by
  constructor
  · rintro ⟨hlt, hno⟩
    rcases reflTransGen_iff_eq_or_transGen.mp (lt_iff.mp hlt) with heq | htr
    · exact heq.symm
    · obtain ⟨w, ⟨a⟩, hrest⟩ := TransGen.head'_iff.mp htr
      exact (hno (lt_of_dst_eq_src (e₂ := ⟨e₁.dst, w, a⟩) rfl) (lt_iff.mpr hrest)).elim
  · intro heq
    refine ⟨lt_of_dst_eq_src heq, fun e₃ h₁₃ h₃₂ ↦ ?_⟩
    have h₁ : ReflTransGen (fun x y : V ↦ Nonempty (Q x y)) e₂.src e₃.src := heq ▸ lt_iff.mp h₁₃
    have h₂ : ReflTransGen (fun x y : V ↦ Nonempty (Q x y)) e₃.dst e₂.src := lt_iff.mp h₃₂
    rcases reflTransGen_iff_eq_or_transGen.mp h₁ with hEq | htr
    · exact not_transGen_self hQ e₃.src
        (TransGen.head' ⟨e₃.arrow⟩ (h₂.trans (hEq ▸ ReflTransGen.refl)))
    · exact not_transGen_self hQ e₃.src ((TransGen.head' ⟨e₃.arrow⟩ h₂).trans htr)

end ArrowEdgePoset

/-- Canonical order isomorphism identifying `EdgePoset hD` with `ArrowEdgePoset` on `D.AdjHom`.
-/
def EdgePoset.orderIsoArrowEdgePoset {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    EdgePoset hD ≃o ArrowEdgePoset (isAcyclic_iff_quiverIsAcyclic.mp hD) where
  toFun e := ⟨e.src, e.dst, ⟨e.adj⟩⟩
  invFun e := ⟨e.src, e.dst, e.arrow.down⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {e₁ e₂} := by
    have hreach : ∀ {u v : V},
        ReflTransGen (fun x y : V ↦ Nonempty (D.AdjHom x y)) u v ↔ ReflTransGen D.Adj u v := by
      intro u v
      constructor
      · intro h
        induction h with
        | refl => exact .refl
        | tail _ hadj ih => exact ih.tail hadj.some.down
      · intro h
        induction h with
        | refl => exact .refl
        | tail _ hadj ih => exact ih.tail ⟨⟨hadj⟩⟩
    change (⟨e₁.src, e₁.dst, ⟨e₁.adj⟩⟩ :
        ArrowEdgePoset (isAcyclic_iff_quiverIsAcyclic.mp hD)) ≤
      ⟨e₂.src, e₂.dst, ⟨e₂.adj⟩⟩ ↔ e₁ ≤ e₂
    rw [ArrowEdgePoset.le_iff, EdgePoset.le_iff, hreach]
    refine or_congr ?_ Iff.rfl
    constructor
    · intro h
      ext <;> [exact congrArg ArrowEdgePoset.src h; exact congrArg ArrowEdgePoset.dst h]
    · intro h
      subst h
      rfl

end ArrowEdgePoset

section CoverNFreeCharacterization

/-- The edge poset of any acyclic digraph is cover-$N$-free. -/
theorem isCoverNFree_edgePoset {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    Order.IsCoverNFree (EdgePoset hD) := by
  intro a b c d hca hda hdb
  rw [EdgePoset.covBy_iff_dst_eq_src] at hca hda hdb ⊢
  exact hca.trans (hda.symm.trans hdb)

/-- The edge poset of any acyclic digraph is cover-twin-free. -/
theorem isCoverTwinFree_edgePoset {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    Order.IsCoverTwinFree (EdgePoset hD) := by
  intro x y ⟨a, hax, hay⟩ ⟨b, hxb, hyb⟩
  rw [EdgePoset.covBy_iff_dst_eq_src] at hax hay hxb hyb
  ext
  · exact hax.symm.trans hay
  · exact hxb.trans hyb.symm

/-- The edge poset of any acyclic arrow family (multidigraph) is cover-$N$-free. -/
theorem isCoverNFree_arrowEdgePoset {V : Type*} {Q : V → V → Type*}
    (hQ : @TauCeti.Quiver.IsAcyclic V ⟨Q⟩) :
    Order.IsCoverNFree (ArrowEdgePoset hQ) := by
  intro a b c d hca hda hdb
  rw [ArrowEdgePoset.covBy_iff_dst_eq_src] at hca hda hdb ⊢
  exact hca.trans (hda.symm.trans hdb)

private def coverOutSet {P : Type*} [Preorder P] (x : P) : Set P := {z : P | x ⋖ z}

private def coverInSet {P : Type*} [Preorder P] (y : P) : Set P :=
  {z : P | ∃ x : P, x ⋖ y ∧ x ⋖ z}

private abbrev CoverVertex (P : Type u) : Type u := Set P ⊕ (P ⊕ P)

private noncomputable def coverOutNode {P : Type*} [Preorder P] (x : P) : CoverVertex P := by
  classical
  exact if (coverOutSet x).Nonempty then Sum.inl (coverOutSet x) else Sum.inr (Sum.inr x)

private noncomputable def coverInNode {P : Type*} [Preorder P] (y : P) : CoverVertex P := by
  classical
  exact if (coverInSet y).Nonempty then Sum.inl (coverInSet y) else Sum.inr (Sum.inl y)

private lemma coverOutNode_eq_coverInNode_iff {P : Type*} [Preorder P]
    (hN : Order.IsCoverNFree P) {x y : P} :
    coverOutNode x = coverInNode y ↔ x ⋖ y := by
  classical
  simp only [coverOutNode, coverInNode]
  constructor
  · intro heq
    split_ifs at heq with hx hy
    · have hset : coverOutSet x = coverInSet y := Sum.inl.inj heq
      obtain ⟨z, hxz⟩ := hx
      have hzin : z ∈ coverInSet y := hset ▸ hxz
      obtain ⟨x', hx'y, hx'z⟩ := hzin
      exact hN hxz hx'z hx'y
    · exact absurd heq (by simp)
  · intro hxy
    have hx : (coverOutSet x).Nonempty := ⟨y, hxy⟩
    have hy : (coverInSet y).Nonempty := ⟨y, x, hxy, hxy⟩
    simp only [hx, hy, ↓reduceIte]
    congr 1
    ext z
    exact ⟨fun hxz ↦ ⟨x, hxy, hxz⟩, fun ⟨x', hx'y, hx'z⟩ ↦ hN hxy hx'y hx'z⟩

private noncomputable def coverDigraph (P : Type*) [Preorder P] : Digraph (CoverVertex P) where
  Adj u v := ∃ x : P, coverInNode x = u ∧ coverOutNode x = v

private lemma transGen_coverDigraph_bounds {P : Type*} [Preorder P] (hN : Order.IsCoverNFree P)
    {u v : CoverVertex P} (huv : TransGen (coverDigraph P).Adj u v) :
    ∃ x y : P, coverInNode x = u ∧ coverOutNode y = v ∧ (x = y ∨ x < y) := by
  induction huv with
  | single hadj =>
    obtain ⟨x, hx1, hx2⟩ := hadj
    exact ⟨x, x, hx1, hx2, Or.inl rfl⟩
  | tail _ hadj ih =>
    obtain ⟨x, y, hx, hy, hxy⟩ := ih
    obtain ⟨z, hz1, hz2⟩ := hadj
    have hyz : y ⋖ z := (coverOutNode_eq_coverInNode_iff hN).mp (hy.trans hz1.symm)
    refine ⟨x, z, hx, hz2, Or.inr ?_⟩
    rcases hxy with rfl | hlt
    · exact hyz.lt
    · exact hlt.trans hyz.lt

private theorem isAcyclic_coverDigraph {P : Type*} [Preorder P] (hN : Order.IsCoverNFree P) :
    (coverDigraph P).IsAcyclic := by
  intro u huu
  obtain ⟨x, y, hx, hy, hxy⟩ := transGen_coverDigraph_bounds hN huu
  have hyx : y ⋖ x := (coverOutNode_eq_coverInNode_iff hN).mp (hy.trans hx.symm)
  rcases hxy with rfl | hlt
  · exact lt_irrefl _ hyx.lt
  · exact lt_asymm hlt hyx.lt

private abbrev coverArrowFamily (P : Type u) [Preorder P]
    (u v : CoverVertex P) : Type u :=
  {x : P // coverInNode x = u ∧ coverOutNode x = v}

private lemma transGen_coverDigraph_of_path {P : Type*} [Preorder P] (u : CoverVertex P) :
    ∀ {v : CoverVertex P} (p : @Quiver.Path (CoverVertex P) ⟨coverArrowFamily P⟩ u v),
      0 < (@Quiver.Path.length (CoverVertex P) ⟨coverArrowFamily P⟩ u v p) →
      TransGen (coverDigraph P).Adj u v := by
  intro v p
  induction p with
  | nil =>
    intro hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  | @cons w z q a ih =>
    intro _
    let q' : TauCeti.ArrowWalk (coverArrowFamily P) u w := q
    let a' : coverArrowFamily P w z := a
    have hadj : (coverDigraph P).Adj w z := ⟨a'.1, a'.2⟩
    rcases Nat.eq_zero_or_pos q'.length with hq0 | hqpos
    · have hwu : u = w :=
        @Quiver.Path.eq_of_length_zero (CoverVertex P) ⟨coverArrowFamily P⟩ u w q' hq0
      exact hwu ▸ TransGen.single hadj
    · exact (ih hqpos).tail hadj

private theorem isAcyclic_coverArrowFamily {P : Type*} [Preorder P]
    (hN : Order.IsCoverNFree P) :
    @TauCeti.Quiver.IsAcyclic (CoverVertex P) ⟨coverArrowFamily P⟩ := by
  rw [@TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos (CoverVertex P) ⟨coverArrowFamily P⟩]
  intro u p hpos
  exact isAcyclic_coverDigraph hN u (transGen_coverDigraph_of_path u p hpos)

private lemma transGen_covBy_iff_reflTransGen_coverDigraph {P : Type*} [Preorder P]
    (hN : Order.IsCoverNFree P) {x y : P} :
    TransGen (· ⋖ ·) x y ↔ ReflTransGen (coverDigraph P).Adj (coverOutNode x) (coverInNode y) := by
  constructor
  · intro h
    induction h with
    | single hcov => exact ((coverOutNode_eq_coverInNode_iff hN).mpr hcov) ▸ ReflTransGen.refl
    | @tail z w _ hzw ih =>
      have hadj : (coverDigraph P).Adj (coverInNode z) (coverOutNode z) := ⟨z, rfl, rfl⟩
      exact ((coverOutNode_eq_coverInNode_iff hN).mpr hzw) ▸ (ih.tail hadj)
  · suffices ∀ {u v : CoverVertex P}, ReflTransGen (coverDigraph P).Adj u v →
        ∀ a b : P, coverOutNode a = u → coverInNode b = v → TransGen (· ⋖ ·) a b by
      intro h
      exact this h x y rfl rfl
    intro u v huv
    induction huv with
    | refl =>
      intro a b ha hb
      exact TransGen.single ((coverOutNode_eq_coverInNode_iff hN).mp (ha.trans hb.symm))
    | @tail w z _ hwz ih =>
      intro a b ha hb
      obtain ⟨c, hc1, hc2⟩ := hwz
      exact (ih a c ha hc1).tail ((coverOutNode_eq_coverInNode_iff hN).mp (hc2.trans hb.symm))

private lemma reflTransGen_coverArrowFamily_iff {P : Type*} [Preorder P] {u v : CoverVertex P} :
    ReflTransGen (fun a b : CoverVertex P ↦ Nonempty (coverArrowFamily P a b)) u v ↔
      ReflTransGen (coverDigraph P).Adj u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail ⟨hadj.some.1, hadj.some.2⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih =>
      obtain ⟨x, hx1, hx2⟩ := hadj
      exact ih.tail ⟨⟨x, hx1, hx2⟩⟩

/-- **Felsner--Manneville representation theorem (multidigraph form)**: every finite
cover-$N$-free partial order `P : Type u` is order-isomorphic to the edge poset
`ArrowEdgePoset hQ` of a finite acyclic explicit arrow family `Q`. -/
theorem exists_orderIso_arrowEdgePoset_of_isCoverNFree {P : Type u} [PartialOrder P] [Finite P]
    (hN : Order.IsCoverNFree P) :
    ∃ (V' : Type u) (_ : Finite V') (Q : V' → V' → Type u)
      (_ : ∀ u v, Finite (Q u v)) (hQ : @TauCeti.Quiver.IsAcyclic V' ⟨Q⟩),
      Nonempty (P ≃o ArrowEdgePoset hQ) := by
  let hQ : @TauCeti.Quiver.IsAcyclic (CoverVertex P) ⟨coverArrowFamily P⟩ :=
    isAcyclic_coverArrowFamily hN
  have hfinV : Finite (CoverVertex P) := inferInstance
  have hfinQ : ∀ u v : CoverVertex P, Finite (coverArrowFamily P u v) := fun _ _ ↦ inferInstance
  refine ⟨CoverVertex P, hfinV, coverArrowFamily P, hfinQ, hQ, ⟨?_⟩⟩
  refine
    { toFun := fun x ↦ ⟨coverInNode x, coverOutNode x, ⟨x, rfl, rfl⟩⟩
      invFun := fun e ↦ e.arrow.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, ⟨x, hx1, hx2⟩⟩ ↦ by subst hx1 hx2; rfl
      map_rel_iff' := fun {x y} ↦ ?_ }
  change (⟨coverInNode x, coverOutNode x, ⟨x, rfl, rfl⟩⟩ : ArrowEdgePoset hQ) ≤
    ⟨coverInNode y, coverOutNode y, ⟨y, rfl, rfl⟩⟩ ↔ x ≤ y
  rw [ArrowEdgePoset.le_iff, reflTransGen_coverArrowFamily_iff,
    ← transGen_covBy_iff_reflTransGen_coverDigraph hN, Order.transGen_covBy_iff_lt, le_iff_eq_or_lt]
  refine or_congr ?_ Iff.rfl
  exact ⟨fun h ↦ (congrArg (fun e : ArrowEdgePoset hQ ↦ e.arrow.1) h), fun h ↦ by subst h; rfl⟩

private lemma inj_nodes_of_isCoverTwinFree {P : Type*} [Preorder P] (hT : Order.IsCoverTwinFree P)
    {x y : P} (hin : coverInNode x = coverInNode y) (hout : coverOutNode x = coverOutNode y) :
    x = y := by
  classical
  simp only [coverInNode] at hin
  simp only [coverOutNode] at hout
  by_cases hix : (coverInSet x).Nonempty <;> by_cases hiy : (coverInSet y).Nonempty <;>
    simp only [hix, hiy, ↓reduceIte] at hin
  · by_cases hox : (coverOutSet x).Nonempty <;> by_cases hoy : (coverOutSet y).Nonempty <;>
      simp only [hox, hoy, ↓reduceIte] at hout
    · have hin_eq : coverInSet x = coverInSet y := Sum.inl.inj hin
      have hout_eq : coverOutSet x = coverOutSet y := Sum.inl.inj hout
      obtain ⟨_, a, hax, _⟩ := hix
      have hx_in : x ∈ coverInSet y := hin_eq ▸ ⟨a, hax, hax⟩
      obtain ⟨a', ha'y, ha'x⟩ := hx_in
      obtain ⟨b, hxb⟩ := hox
      have hyb : y ⋖ b := show b ∈ coverOutSet y from hout_eq ▸ (show b ∈ coverOutSet x from hxb)
      exact hT ⟨a', ha'x, ha'y⟩ ⟨b, hxb, hyb⟩
    · exact absurd hout (by simp)
    · exact absurd hout (by simp)
    · exact Sum.inr.inj (Sum.inr.inj hout)
  · exact absurd hin (by simp)
  · exact absurd hin (by simp)
  · exact Sum.inl.inj (Sum.inr.inj hin)

/-- **Simple-digraph representation theorem**: every finite partial order `P : Type u` that is both
cover-$N$-free and cover-twin-free is order-isomorphic to `EdgePoset hA` for a finite acyclic
simple digraph `A`. -/
theorem exists_orderIso_edgePoset_of_isCoverNFree_and_isCoverTwinFree {P : Type u} [PartialOrder P]
    [Finite P] (hN : Order.IsCoverNFree P) (hT : Order.IsCoverTwinFree P) :
    ∃ (V' : Type u) (_ : Finite V') (A : Digraph V') (hA : A.IsAcyclic),
      Nonempty (P ≃o EdgePoset hA) := by
  classical
  let hA : (coverDigraph P).IsAcyclic := isAcyclic_coverDigraph hN
  refine ⟨CoverVertex P, inferInstance, coverDigraph P, hA, ⟨?_⟩⟩
  refine
    { toFun := fun x ↦ ⟨coverInNode x, coverOutNode x, ⟨x, rfl, rfl⟩⟩
      invFun := fun e ↦ Classical.choose e.adj
      left_inv := fun x ↦ by
        have hspec := Classical.choose_spec
          (⟨x, rfl, rfl⟩ : (coverDigraph P).Adj (coverInNode x) (coverOutNode x))
        exact inj_nodes_of_isCoverTwinFree hT hspec.1 hspec.2
      right_inv := fun e ↦ by
        have hspec := Classical.choose_spec e.adj
        ext <;> [exact hspec.1; exact hspec.2]
      map_rel_iff' := fun {x y} ↦ ?_ }
  change (⟨coverInNode x, coverOutNode x, ⟨x, rfl, rfl⟩⟩ : EdgePoset hA) ≤
    ⟨coverInNode y, coverOutNode y, ⟨y, rfl, rfl⟩⟩ ↔ x ≤ y
  rw [EdgePoset.le_iff, ← transGen_covBy_iff_reflTransGen_coverDigraph hN,
    Order.transGen_covBy_iff_lt, le_iff_eq_or_lt]
  refine or_congr ?_ Iff.rfl
  exact ⟨fun h ↦ inj_nodes_of_isCoverTwinFree hT
      (congrArg EdgePoset.src h) (congrArg EdgePoset.dst h),
    fun h ↦ by subst h; rfl⟩

end CoverNFreeCharacterization
end Digraph

namespace Order

/-- **Felsner--Manneville characterization**: a finite partial order `P : Type u` is cover-$N$-free
if and only if it is order-isomorphic to `Digraph.ArrowEdgePoset hQ` for a finite acyclic explicit
arrow family `Q` on a finite vertex type `V' : Type u`. -/
theorem isCoverNFree_iff_exists_arrowEdgePoset {P : Type u} [PartialOrder P]
    [Finite P] :
    IsCoverNFree P ↔
      ∃ (V' : Type u) (_ : Finite V') (Q : V' → V' → Type u)
        (_ : ∀ u v, Finite (Q u v)) (hQ : @TauCeti.Quiver.IsAcyclic V' ⟨Q⟩),
        Nonempty (P ≃o Digraph.ArrowEdgePoset hQ) := by
  refine ⟨Digraph.exists_orderIso_arrowEdgePoset_of_isCoverNFree, ?_⟩
  rintro ⟨_, _, _, _, hQ, ⟨e⟩⟩
  exact (OrderIso.isCoverNFree_iff e).mpr (Digraph.isCoverNFree_arrowEdgePoset hQ)

/-- **Simple-digraph edge-poset characterization**: a finite partial order `P : Type u` is
order-isomorphic to `Digraph.EdgePoset hA` of some finite acyclic simple digraph `A` if and only
if `P` is both cover-$N$-free and cover-twin-free. -/
theorem isCoverNFree_and_isCoverTwinFree_iff_exists_edgePoset {P : Type u}
    [PartialOrder P] [Finite P] :
    IsCoverNFree P ∧ IsCoverTwinFree P ↔
      ∃ (V' : Type u) (_ : Finite V') (A : Digraph V') (hA : A.IsAcyclic),
        Nonempty (P ≃o Digraph.EdgePoset hA) := by
  refine ⟨fun ⟨hN, hT⟩ ↦
      Digraph.exists_orderIso_edgePoset_of_isCoverNFree_and_isCoverTwinFree hN hT, ?_⟩
  rintro ⟨_, _, _, hA, ⟨e⟩⟩
  exact ⟨(OrderIso.isCoverNFree_iff e).mpr (Digraph.isCoverNFree_edgePoset hA),
    (OrderIso.isCoverTwinFree_iff e).mpr (Digraph.isCoverTwinFree_edgePoset hA)⟩

private lemma bool_prod_covBy_iff (x y : Bool × Bool) :
    x ⋖ y ↔ (x.1 < y.1 ∧ x.2 = y.2) ∨ (x.2 < y.2 ∧ x.1 = y.1) := by
  rw [Prod.covBy_iff, Bool.covBy_iff, Bool.covBy_iff]

/-- The Boolean square `Bool × Bool` is cover-$N$-free. -/
theorem isCoverNFree_bool_prod_bool : IsCoverNFree (Bool × Bool) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ hca hda hdb
  rw [bool_prod_covBy_iff] at hca hda hdb ⊢
  rcases hca with ⟨hca1, rfl⟩ | ⟨hca2, rfl⟩ <;> rcases hda with ⟨hda1, hda2⟩ | ⟨hda2, hda1⟩
  · rcases Bool.lt_iff.mp hca1 with ⟨rfl, rfl⟩
    rcases Bool.lt_iff.mp hda1 with ⟨rfl, _⟩
    subst hda2; exact hdb
  · rcases Bool.lt_iff.mp hca1 with ⟨rfl, rfl⟩
    rcases Bool.lt_iff.mp hda2 with ⟨rfl, hc2⟩
    subst hc2 hda1
    rcases hdb with ⟨hdb1, _⟩ | ⟨hdb2, hdb1⟩
    · exact Bool.noConfusion (Bool.lt_iff.mp hdb1).1
    · rcases Bool.lt_iff.mp hdb2 with ⟨_, hb2⟩
      rw [← hdb1, hb2]; exact Or.inl ⟨by decide, rfl⟩
  · rcases Bool.lt_iff.mp hca2 with ⟨rfl, rfl⟩
    rcases Bool.lt_iff.mp hda1 with ⟨rfl, hc1⟩
    subst hc1 hda2
    rcases hdb with ⟨hdb1, hdb2⟩ | ⟨hdb2, _⟩
    · rcases Bool.lt_iff.mp hdb1 with ⟨_, hb1⟩
      rw [← hdb2, hb1]; exact Or.inr ⟨by decide, rfl⟩
    · exact Bool.noConfusion (Bool.lt_iff.mp hdb2).1
  · rcases Bool.lt_iff.mp hca2 with ⟨rfl, rfl⟩
    rcases Bool.lt_iff.mp hda2 with ⟨rfl, _⟩
    subst hda1; exact hdb

/-- The Boolean square `Bool × Bool` fails cover-twin-freeness on `(false, true)` and
`(true, false)`. -/
theorem not_isCoverTwinFree_bool_prod_bool : ¬ IsCoverTwinFree (Bool × Bool) := by
  intro hT
  have h1 : ((false, false) : Bool × Bool) ⋖ (false, true) :=
    (bool_prod_covBy_iff _ _).mpr (by decide)
  have h2 : ((false, false) : Bool × Bool) ⋖ (true, false) :=
    (bool_prod_covBy_iff _ _).mpr (by decide)
  have h3 : ((false, true) : Bool × Bool) ⋖ (true, true) :=
    (bool_prod_covBy_iff _ _).mpr (by decide)
  have h4 : ((true, false) : Bool × Bool) ⋖ (true, true) :=
    (bool_prod_covBy_iff _ _).mpr (by decide)
  have heq : (false, true) = (true, false) := hT ⟨(false, false), h1, h2⟩ ⟨(true, true), h3, h4⟩
  exact absurd heq (by decide)

end Order

namespace Digraph
section SeparationWitnesses

/-- The Boolean square `Bool × Bool` is cover-$N$-free yet is not order-isomorphic to
`EdgePoset hA` for any simple acyclic digraph `A` on any vertex type `V` (showing that
cover-twin-freeness is genuinely required for simple digraphs, whereas multidigraphs represent
`Bool × Bool` by parallel edges). -/
theorem not_exists_orderIso_edgePoset_bool_prod_bool :
    ¬ ∃ (V : Type*) (A : Digraph V) (hA : A.IsAcyclic),
      Nonempty ((Bool × Bool) ≃o EdgePoset hA) := by
  rintro ⟨V, A, hA, ⟨e⟩⟩
  have hT : Order.IsCoverTwinFree (Bool × Bool) :=
    (Order.OrderIso.isCoverTwinFree_iff e).mpr (isCoverTwinFree_edgePoset hA)
  exact Order.not_isCoverTwinFree_bool_prod_bool hT

/-- Five-vertex acyclic digraph `{0→1, 1→2, 1→3, 3→4, 0→3}` on `Fin 5` whose edge poset separates
cover-$N$-freeness from $N$-freeness (`PaperLib.Order.IsNFree`). -/
def witnessDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 3)

lemma witnessDigraph_adj_iff (u v : Fin 5) :
    witnessDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
        (u = 0 ∧ v = 3) := .rfl

instance instDecidableRelWitnessDigraph : DecidableRel witnessDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

/-- `Digraph.witnessDigraph` is acyclic because every arc strictly increases the vertex index. -/
theorem isAcyclic_witnessDigraph : witnessDigraph.IsAcyclic := by
  refine isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ ?_⟩
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The edge poset of `witnessDigraph` is cover-$N$-free. -/
theorem isCoverNFree_edgePoset_witnessDigraph :
    Order.IsCoverNFree (EdgePoset isAcyclic_witnessDigraph) :=
  isCoverNFree_edgePoset isAcyclic_witnessDigraph

private lemma witnessDigraph_reach_le {u v : Fin 5} (h : ReflTransGen witnessDigraph.Adj u v) :
    u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | @tail w z _ hwz ih =>
    have hlt : w < z := by
      rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact ih.trans hlt.le

private lemma witnessDigraph_two_reach {v : Fin 5} (h : ReflTransGen witnessDigraph.Adj 2 v) :
    v = 2 := by
  suffices ∀ u : Fin 5, ReflTransGen witnessDigraph.Adj u v → u = 2 → v = 2 from this 2 h rfl
  intro u huv hu
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact hu
  | head h2 _ _ =>
    subst hu
    rcases h2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      exact absurd h0 (by decide)

/-- Explicit order embedding `PaperLib.Order.NPoset ↪o EdgePoset isAcyclic_witnessDigraph` sending
`0 ↦ (0 → 3)`, `1 ↦ (0 → 1)`, `2 ↦ (3 → 4)`, `3 ↦ (1 → 2)`. -/
def nPosetEmbeddingWitnessDigraph :
    PaperLib.Order.NPoset ↪o EdgePoset isAcyclic_witnessDigraph :=
  let nle {e₁ e₂ : EdgePoset isAcyclic_witnessDigraph} (h1 : e₁.dst ≠ e₂.dst)
      (h2 : ¬ e₁.dst ≤ e₂.src) : ¬ e₁ ≤ e₂ := fun h ↦ by
    rcases EdgePoset.le_iff.mp h with heq | hreach
    · exact h1 (congrArg EdgePoset.dst heq)
    · exact h2 (witnessDigraph_reach_le hreach)
  Order.nPosetEmbeddingOfFour
    ⟨0, 3, by decide⟩ ⟨0, 1, by decide⟩ ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩
    (EdgePoset.le_iff.mpr (Or.inr ReflTransGen.refl))
    (EdgePoset.le_iff.mpr (Or.inr (ReflTransGen.single (by decide))))
    (EdgePoset.le_iff.mpr (Or.inr ReflTransGen.refl))
    (nle (by decide) (by decide)) (nle (by decide) (by decide))
    (nle (by decide) (by decide)) (nle (by decide) (by decide))
    (nle (by decide) (by decide)) (nle (by decide) (by decide))
    (nle (by decide) (by decide)) (nle (by decide) (by decide))
    (fun h ↦ by
      rcases EdgePoset.le_iff.mp h with heq | hreach
      · exact absurd (congrArg EdgePoset.dst heq) (by decide)
      · exact absurd (witnessDigraph_two_reach hreach) (by decide))

/-- The edge poset of `witnessDigraph` is not $N$-free (`¬ PaperLib.Order.IsNFree`), witnessing
that `Order.IsCoverNFree` is strictly weaker than `PaperLib.Order.IsNFree` even among finite edge
posets of simple acyclic digraphs. -/
theorem not_isNFree_edgePoset_witnessDigraph :
    ¬ PaperLib.Order.IsNFree (EdgePoset isAcyclic_witnessDigraph) :=
  fun h ↦ h.false nPosetEmbeddingWitnessDigraph

/-- Directed walk `0 → 1 → 3 → 4` of length `3` in `witnessDigraph`. -/
def witnessWalk : TauCeti.ArrowWalk witnessDigraph.AdjHom 0 4 :=
  (((TauCeti.ArrowWalk.nil 0).cons (⟨by decide⟩ : witnessDigraph.AdjHom 0 1)).cons
    (⟨by decide⟩ : witnessDigraph.AdjHom 1 3)).cons (⟨by decide⟩ : witnessDigraph.AdjHom 3 4)

/-- The global chain height of `EdgePoset isAcyclic_witnessDigraph` is `3`, matching the longest
directed walk `0 → 1 → 3 → 4`. -/
theorem posetGlobalHeight_edgePoset_witnessDigraph :
    Order.posetGlobalHeight (EdgePoset isAcyclic_witnessDigraph) = 3 := by
  refine le_antisymm ?_ ?_
  · refine Order.posetGlobalHeight_le_of_rank_map
      (fun e ↦ if e.src.val < 3 then e.src.val else 2) (fun e₁ e₂ hlt ↦ ?_) (fun e ↦ by
        have hlt5 := e.src.isLt; split_ifs <;> omega)
    rcases e₁ with ⟨s₁, d₁, hadj₁⟩
    rcases e₂ with ⟨s₂, d₂, hadj₂⟩
    have hreach : d₁.val ≤ s₂.val := witnessDigraph_reach_le (EdgePoset.lt_iff.mp hlt)
    have hsrc2 : s₂.val = 0 ∨ s₂.val = 1 ∨ s₂.val = 3 := by
      rcases hadj₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rcases hadj₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only at hreach ⊢; split_ifs <;> omega
    · have h2 : s₂ = 2 := witnessDigraph_two_reach (EdgePoset.lt_iff.mp hlt)
      simp [h2] at hsrc2
    · dsimp only at hreach ⊢; split_ifs <;> omega
    · omega
    · dsimp only at hreach ⊢; split_ifs <;> omega
  · have hlen : witnessWalk.length = 3 := rfl
    rw [← hlen]
    exact EdgePoset.arrowWalk_length_le_posetGlobalHeight (hD := isAcyclic_witnessDigraph)
      witnessWalk

end SeparationWitnesses

end Digraph
