module

public import PaperLib.Combinatorics.Hypergraph.Girth

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact-One Colorings and Uniform `1 / 3`-Marginals on `3`-Uniform Hyperforests

This module develops exact-one colorings `Hypergraph.IsExactOneColoring` and
`Hypergraph.exactOneColorings` on hypergraphs, and proves the fundamental extension, triple-sum,
and marginal-distribution theorems for finite `3`-uniform Berge-acyclic hypergraphs (hyperforests):
any prescribed values on at most two vertices extend to an exact-one coloring unless two adjacent
vertices are both assigned `true`; three vertices sum to `1` under every exact-one coloring if and
only if they are pairwise distinct and form a hyperedge; and there exists a probability
distribution supported on `H.exactOneColorings` assigning marginal probability `1 / 3` to every
vertex.

## Main declarations

- `Hypergraph.IsExactOneColoring`, `Hypergraph.isExactOneColoring_def`,
  `Hypergraph.isExactOneColoring_iff`, `Hypergraph.exactOneColorings`,
  `Hypergraph.exactOneColorings_def`, `Hypergraph.mem_exactOneColorings_iff`,
  `Hypergraph.finite_exactOneColorings`, `Hypergraph.isExactOneColoring_iff_sum_eq_one`,
  `Hypergraph.IsExactOneColoring.triple_sum_eq_one`: exact-one colorings and finite-sum
  characterizations.
- `Hypergraph.exists_exactOneColoring_one`, `Hypergraph.exists_exactOneColoring_two`,
  `Hypergraph.exists_exactOneColoring_ne`, `Hypergraph.forall_exactOneColoring_sum_eq_one_iff`:
  one- and two-vertex extension, vertex separation, and the triple-sum hyperedge characterization
  on finite `3`-uniform Berge-acyclic hypergraphs.
- `Hypergraph.exists_exactOneColoring_prob_marginal_third`: existence of a probability distribution
  supported on `H.exactOneColorings` with uniform marginal `1 / 3` at every vertex.
- `Hypergraph.exists_exactOneColoring_witnesses`: `[Nontrivial]` separation witnesses on `Fin 3`.
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section ExactOneColorings

variable {V : Type*}

/-- A `Bool`-valued coloring `ε : V(H) → Bool` is an *exact-one coloring* of `H` if every
hyperedge `e ∈ E(H)` contains a unique vertex `v : V(H)` assigned `true`. -/
def IsExactOneColoring (H : Hypergraph V) (ε : V(H) → Bool) : Prop :=
  ∀ e ∈ E(H), ∃! v : V(H), (v : V) ∈ e ∧ ε v = true

/-- Definitional unfolding of `Hypergraph.IsExactOneColoring`. -/
lemma isExactOneColoring_def (H : Hypergraph V) (ε : V(H) → Bool) :
    H.IsExactOneColoring ε ↔ ∀ e ∈ E(H), ∃! v : V(H), (v : V) ∈ e ∧ ε v = true := Iff.rfl

/-- Characterization of `Hypergraph.IsExactOneColoring`. -/
@[grind =]
theorem isExactOneColoring_iff {H : Hypergraph V} {ε : V(H) → Bool} :
    H.IsExactOneColoring ε ↔ ∀ e ∈ E(H), ∃! v : V(H), (v : V) ∈ e ∧ ε v = true := Iff.rfl

/-- The set of all exact-one colorings of `H`. -/
def exactOneColorings (H : Hypergraph V) : Set (V(H) → Bool) :=
  {ε | H.IsExactOneColoring ε}

/-- Definitional unfolding of `Hypergraph.exactOneColorings`. -/
lemma exactOneColorings_def (H : Hypergraph V) :
    H.exactOneColorings = {ε | H.IsExactOneColoring ε} := rfl

/-- Membership characterization for `Hypergraph.exactOneColorings`. -/
@[simp, grind =]
theorem mem_exactOneColorings_iff {H : Hypergraph V} {ε : V(H) → Bool} :
    ε ∈ H.exactOneColorings ↔ H.IsExactOneColoring ε := Iff.rfl

/-- When `V(H)` is finite, the set `H.exactOneColorings` is finite. -/
theorem finite_exactOneColorings {H : Hypergraph V} (hV : V(H).Finite) :
    H.exactOneColorings.Finite := by
  have : Finite V(H) := hV.to_subtype
  exact Set.toFinite _

/-- Sum characterization of `Hypergraph.IsExactOneColoring` when `V(H)` is finite. -/
theorem isExactOneColoring_iff_sum_eq_one {H : Hypergraph V} (hV : V(H).Finite)
    [DecidablePred (· ∈ V(H))] (ε : V(H) → Bool) :
    H.IsExactOneColoring ε ↔
      ∀ e (he : e ∈ E(H)),
        ∑ v ∈ (H.finite_of_mem_edgeSet hV he).toFinset,
          (if h : v ∈ V(H) then (if ε ⟨v, h⟩ then (1 : ℕ) else 0) else 0) = 1 := by
  classical
  refine forall₂_congr fun e he ↦ ?_
  set ef := (H.finite_of_mem_edgeSet hV he).toFinset
  have hsum_eq :
      ∑ v ∈ ef, (if h : v ∈ V(H) then (if ε ⟨v, h⟩ then (1 : ℕ) else 0) else 0) =
        (ef.filter fun v ↦ ∃ h : v ∈ V(H), ε ⟨v, h⟩ = true).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ V(H)
    · cases hε : ε ⟨v, hv⟩ <;> simp [hv, hε]
    · simp [hv]
  rw [hsum_eq, Finset.card_eq_one]
  constructor
  · rintro ⟨⟨v, hvV⟩, ⟨hve, hεv⟩, huniq⟩
    refine ⟨v, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, ef, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hxe, hxV, hεx⟩
      exact congrArg Subtype.val (huniq ⟨x, hxV⟩ ⟨hxe, hεx⟩)
    · rintro rfl
      exact ⟨hve, hvV, hεv⟩
  · rintro ⟨v, hfilt⟩
    have hvmem : v ∈ ef.filter fun x ↦ ∃ h : x ∈ V(H), ε ⟨x, h⟩ = true := by
      rw [hfilt]; exact Finset.mem_singleton_self v
    simp only [Finset.mem_filter, ef, Set.Finite.mem_toFinset] at hvmem
    obtain ⟨hve, hvV, hεv⟩ := hvmem
    refine ⟨⟨v, hvV⟩, ⟨hve, hεv⟩, fun y hy ↦ Subtype.ext ?_⟩
    have hymem : y.1 ∈ ef.filter fun x ↦ ∃ h : x ∈ V(H), ε ⟨x, h⟩ = true := by
      simp only [Finset.mem_filter, ef, Set.Finite.mem_toFinset]
      exact ⟨hy.1, y.2, hy.2⟩
    rw [hfilt, Finset.mem_singleton] at hymem
    exact hymem

private lemma exactOne_triple_iff {H : Hypergraph V} {ε : V(H) → Bool} {u v w : V(H)}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (∃! x : V(H), (x : V) ∈ ({u.1, v.1, w.1} : Set V) ∧ ε x = true) ↔
      (if ε u then (1 : ℕ) else 0) + (if ε v then 1 else 0) + (if ε w then 1 else 0) = 1 := by
  have hmem : ∀ x : V(H), (x : V) ∈ ({u.1, v.1, w.1} : Set V) ↔ x = u ∨ x = v ∨ x = w := fun x ↦ by
    simp [Subtype.ext_iff]
  simp_rw [hmem]
  cases hu : ε u <;> cases hv : ε v <;> cases hw : ε w <;>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, zero_ne_one, Nat.reduceAdd,
      OfNat.ofNat_ne_one, iff_false, iff_true]
  · rintro ⟨_, ⟨rfl | rfl | rfl, h⟩, _⟩ <;> simp_all
  · exact ⟨w, ⟨Or.inr (Or.inr rfl), hw⟩,
      fun _ ⟨h, _⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨v, ⟨Or.inr (Or.inl rfl), hv⟩,
      fun _ ⟨h, _⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp_all⟩
  · rintro ⟨_, _, h⟩
    exact hvw ((h v ⟨Or.inr (Or.inl rfl), hv⟩).trans (h w ⟨Or.inr (Or.inr rfl), hw⟩).symm)
  · exact ⟨u, ⟨Or.inl rfl, hu⟩,
      fun _ ⟨h, _⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp_all⟩
  · rintro ⟨_, _, h⟩
    exact huw ((h u ⟨Or.inl rfl, hu⟩).trans (h w ⟨Or.inr (Or.inr rfl), hw⟩).symm)
  · rintro ⟨_, _, h⟩
    exact huv ((h u ⟨Or.inl rfl, hu⟩).trans (h v ⟨Or.inr (Or.inl rfl), hv⟩).symm)
  · rintro ⟨_, _, h⟩
    exact huv ((h u ⟨Or.inl rfl, hu⟩).trans (h v ⟨Or.inr (Or.inl rfl), hv⟩).symm)

/-- On a `3`-element hyperedge `{u.1, v.1, w.1} ∈ E(H)` with pairwise distinct `u, v, w : V(H)`,
an exact-one coloring satisfies `(if ε u then 1 else 0) + (if ε v then 1 else 0) +
(if ε w then 1 else 0) = 1`. -/
theorem IsExactOneColoring.triple_sum_eq_one {H : Hypergraph V} {ε : V(H) → Bool}
    (hε : H.IsExactOneColoring ε) {u v w : V(H)} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (he : ({u.1, v.1, w.1} : Set V) ∈ E(H)) :
    (if ε u then (1 : ℕ) else 0) + (if ε v then 1 else 0) + (if ε w then 1 else 0) = 1 :=
  (exactOne_triple_iff huv hvw huw).mp (hε _ he)

private lemma isAcyclic_of_isSubhypergraph {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂)
    (hA : H₂.IsAcyclic) : H₁.IsAcyclic :=
  fun _ w hw ↦ hA (w.ofSubhypergraph hsub) (hw.ofSubhypergraph hsub)

private lemma isUniform_of_isSubhypergraph {H₁ H₂ : Hypergraph V} {r : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (hu : H₂.IsUniform r) : H₁.IsUniform r :=
  fun e he ↦ hu e (hsub.2 he)

private lemma exists_third_of_ncard_eq_three {s : Set V} (h3 : s.ncard = 3)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := by
  have hpair_sub : ({a, b} : Set V) ⊆ s := by rintro x (rfl | rfl) <;> assumption
  have hdiff : (s \ {a, b}).ncard = 1 := by
    rw [Set.ncard_sdiff hpair_sub, h3, Set.ncard_pair hab]
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hdiff
  have hcmem : c ∈ s \ {a, b} := hc ▸ Set.mem_singleton c
  refine ⟨c, fun h ↦ hcmem.2 (Or.inl h), fun h ↦ hcmem.2 (Or.inr h), Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp (hc ▸ ⟨hx, by simp [hxa, hxb]⟩)))
  · rintro (rfl | rfl | rfl) <;> [exact ha; exact hb; exact hcmem.1]

private lemma exists_triple_of_ncard_eq_three {s : Set V} (hfin : s.Finite) (h3 : s.ncard = 3) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := (Set.ncard_pos hfin).mp (by omega : 0 < s.ncard)
  have h2 : (s \ {a}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha), h3, Set.ncard_singleton]
  obtain ⟨b, hb⟩ := (Set.ncard_pos hfin.sdiff).mp (by omega : 0 < (s \ {a}).ncard)
  have hab : a ≠ b := fun h ↦ hb.2 (Set.mem_singleton_iff.mpr h.symm)
  obtain ⟨c, hca, hcb, hs⟩ := exists_third_of_ncard_eq_three h3 ha hb.1 hab
  exact ⟨a, b, c, hab, hcb.symm, hca.symm, hs⟩

private lemma edgeClosed_componentOf (H : Hypergraph V) (a : V) :
    ∀ e ∈ E(H), ∀ x ∈ e, x ∈ H.componentOf a → e ⊆ H.componentOf a := by
  intro e he x hxe hxa y hye
  rw [mem_componentOf_iff] at hxa ⊢
  exact hxa.trans (VertReachable.of_mem_edgeSet he hxe hye)

private lemma lift_exactOne_on_subset {H : Hypergraph V} {S : Set V} {e : Set V}
    {ε : V(H) → Bool} {εS : V(H.induce S) → Bool}
    (hagree : ∀ (v : V(H)) (hv : v.1 ∈ S), ε v = εS ⟨v.1, v.2, hv⟩)
    (heS : e ⊆ S) (huniqS : ∃! v : V(H.induce S), (v : V) ∈ e ∧ εS v = true) :
    ∃! v : V(H), (v : V) ∈ e ∧ ε v = true := by
  obtain ⟨v, ⟨hve, hεv⟩, huniq⟩ := huniqS
  refine ⟨⟨v.1, v.2.1⟩, ⟨hve, by rw [hagree ⟨v.1, v.2.1⟩ v.2.2]; exact hεv⟩, fun y ⟨hye, hεy⟩ ↦ ?_⟩
  have hyS : y.1 ∈ S := heS hye
  rw [hagree y hyS] at hεy
  exact Subtype.ext (congrArg (fun z : V(H.induce S) ↦ z.1) (huniq ⟨y.1, y.2, hyS⟩ ⟨hye, hεy⟩))

private lemma induce_edgeClosed_partition {H : Hypergraph V} {S : Set V}
    (hclosed : ∀ e ∈ E(H), ∀ x ∈ e, x ∈ S → e ⊆ S) (hne : H.HasNonemptyEdges)
    {ε₁ : V(H.induce S) → Bool} {ε₂ : V(H.induce (V(H) \ S)) → Bool}
    (h₁ : (H.induce S).IsExactOneColoring ε₁)
    (h₂ : (H.induce (V(H) \ S)).IsExactOneColoring ε₂) :
    ∃ ε : V(H) → Bool,
      H.IsExactOneColoring ε ∧
      (∀ (v : V(H)) (hv : v.1 ∈ S), ε v = ε₁ ⟨v.1, v.2, hv⟩) ∧
      (∀ (v : V(H)) (hv : v.1 ∉ S), ε v = ε₂ ⟨v.1, v.2, v.2, hv⟩) := by
  classical
  let ε : V(H) → Bool := fun v ↦
    if hv : v.1 ∈ S then ε₁ ⟨v.1, v.2, hv⟩ else ε₂ ⟨v.1, v.2, v.2, hv⟩
  have h1 : ∀ (v : V(H)) (hv : v.1 ∈ S), ε v = ε₁ ⟨v.1, v.2, hv⟩ := fun v hv ↦ by simp [ε, hv]
  have h2 : ∀ (v : V(H)) (hv : v.1 ∈ V(H) \ S), ε v = ε₂ ⟨v.1, v.2, hv⟩ := fun v hv ↦ by
    simp [ε, hv.2]
  refine ⟨ε, fun e he ↦ ?_, h1, fun v hv ↦ h2 v ⟨v.2, hv⟩⟩
  obtain ⟨x, hxe⟩ := hne e he
  by_cases hxS : x ∈ S
  · have heS : e ⊆ S := hclosed e he x hxe hxS
    exact lift_exactOne_on_subset h1 heS (h₁ e ⟨he, heS⟩)
  · have heNS : e ⊆ V(H) \ S := fun y hye ↦
      ⟨H.mem_vertexSet_of_mem_edgeSet he hye, fun hyS ↦ hxS (hclosed e he y hye hyS hxe)⟩
    exact lift_exactOne_on_subset h2 heNS (h₂ e ⟨he, heNS⟩)

private lemma glue_four_exactOne {H : Hypergraph V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (he : ({a, b, c} : Set V) ∈ E(H))
    (hu3 : H.IsUniform 3) (hA : H.IsAcyclic)
    (εa : V((H.deleteEdge {a, b, c}).induce ((H.deleteEdge {a, b, c}).componentOf a)) → Bool)
    (εb : V((H.deleteEdge {a, b, c}).induce ((H.deleteEdge {a, b, c}).componentOf b)) → Bool)
    (εc : V((H.deleteEdge {a, b, c}).induce ((H.deleteEdge {a, b, c}).componentOf c)) → Bool)
    (εR : V((H.deleteEdge {a, b, c}).induce
      (V(H) \ (((H.deleteEdge {a, b, c}).componentOf a ∪ (H.deleteEdge {a, b, c}).componentOf b) ∪
        (H.deleteEdge {a, b, c}).componentOf c))) → Bool)
    (hεa : ((H.deleteEdge {a, b, c}).induce
      ((H.deleteEdge {a, b, c}).componentOf a)).IsExactOneColoring εa)
    (hεb : ((H.deleteEdge {a, b, c}).induce
      ((H.deleteEdge {a, b, c}).componentOf b)).IsExactOneColoring εb)
    (hεc : ((H.deleteEdge {a, b, c}).induce
      ((H.deleteEdge {a, b, c}).componentOf c)).IsExactOneColoring εc)
    (hεR : ((H.deleteEdge {a, b, c}).induce
      (V(H) \ (((H.deleteEdge {a, b, c}).componentOf a ∪ (H.deleteEdge {a, b, c}).componentOf b) ∪
        (H.deleteEdge {a, b, c}).componentOf c))).IsExactOneColoring εR)
    (hsum :
      let H' := H.deleteEdge {a, b, c}
      have haV : a ∈ V(H') := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      have hbV : b ∈ V(H') := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      have hcV : c ∈ V(H') := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      (if εa ⟨a, haV, H'.mem_componentOf_self haV⟩ then (1 : ℕ) else 0) +
      (if εb ⟨b, hbV, H'.mem_componentOf_self hbV⟩ then 1 else 0) +
      (if εc ⟨c, hcV, H'.mem_componentOf_self hcV⟩ then 1 else 0) = 1) :
    ∃ ε : V(H) → Bool,
      H.IsExactOneColoring ε ∧
      (∀ (v : V(H)) (hv : v.1 ∈ (H.deleteEdge {a, b, c}).componentOf a), ε v = εa ⟨v.1, v.2, hv⟩) ∧
      (∀ (v : V(H)) (hv : v.1 ∈ (H.deleteEdge {a, b, c}).componentOf b), ε v = εb ⟨v.1, v.2, hv⟩) ∧
      (∀ (v : V(H)) (hv : v.1 ∈ (H.deleteEdge {a, b, c}).componentOf c), ε v = εc ⟨v.1, v.2, hv⟩) ∧
      (∀ (v : V(H)) (hv : v.1 ∈ V(H) \
        (((H.deleteEdge {a, b, c}).componentOf a ∪ (H.deleteEdge {a, b, c}).componentOf b) ∪
          (H.deleteEdge {a, b, c}).componentOf c)), ε v = εR ⟨v.1, v.2, hv⟩) := by
  classical
  let e : Set V := {a, b, c}
  let H' := H.deleteEdge e
  let Ca := H'.componentOf a
  let Cb := H'.componentOf b
  let Cc := H'.componentOf c
  let R := V(H) \ ((Ca ∪ Cb) ∪ Cc)
  have hd_ab : Disjoint Ca Cb := hA.disjoint_componentOf_deleteEdge he (by simp) (by simp) hab
  have hd_ac : Disjoint Ca Cc := hA.disjoint_componentOf_deleteEdge he (by simp) (by simp) hac
  have hd_bc : Disjoint Cb Cc := hA.disjoint_componentOf_deleteEdge he (by simp) (by simp) hbc
  have hne' : H'.HasNonemptyEdges :=
    (isUniform_of_isSubhypergraph (H.isSubhypergraph_deleteEdge e) hu3).hasNonemptyEdges (by omega)
  let ε : V(H) → Bool := fun v ↦
    if ha : v.1 ∈ Ca then εa ⟨v.1, v.2, ha⟩
    else if hb : v.1 ∈ Cb then εb ⟨v.1, v.2, hb⟩
    else if hc : v.1 ∈ Cc then εc ⟨v.1, v.2, hc⟩
    else εR ⟨v.1, v.2, v.2, fun h ↦ by rcases h with (h | h) | h <;> contradiction⟩
  have hε_a : ∀ (v : V(H)) (hv : v.1 ∈ Ca), ε v = εa ⟨v.1, v.2, hv⟩ := fun v hv ↦ by simp [ε, hv]
  have hε_b : ∀ (v : V(H)) (hv : v.1 ∈ Cb), ε v = εb ⟨v.1, v.2, hv⟩ := fun v hv ↦ by
    simp [ε, Set.disjoint_right.mp hd_ab hv, hv]
  have hε_c : ∀ (v : V(H)) (hv : v.1 ∈ Cc), ε v = εc ⟨v.1, v.2, hv⟩ := fun v hv ↦ by
    simp [ε, Set.disjoint_right.mp hd_ac hv, Set.disjoint_right.mp hd_bc hv, hv]
  have hε_R : ∀ (v : V(H)) (hv : v.1 ∈ R), ε v = εR ⟨v.1, v.2, hv⟩ := fun v hv ↦ by
    have hna : v.1 ∉ Ca := fun h ↦ hv.2 (Or.inl (Or.inl h))
    have hnb : v.1 ∉ Cb := fun h ↦ hv.2 (Or.inl (Or.inr h))
    have hnc : v.1 ∉ Cc := fun h ↦ hv.2 (Or.inr h)
    simp [ε, hna, hnb, hnc]
  refine ⟨ε, fun f hf ↦ ?_, hε_a, hε_b, hε_c, hε_R⟩
  by_cases hfe : f = e
  · subst hfe
    have haV : a ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
    have hbV : b ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
    have hcV : c ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
    refine (exactOne_triple_iff (H := H) (ε := ε) (u := ⟨a, haV⟩) (v := ⟨b, hbV⟩)
        (w := ⟨c, hcV⟩) (Subtype.coe_ne_coe.mp hab) (Subtype.coe_ne_coe.mp hbc)
        (Subtype.coe_ne_coe.mp hac)).mpr ?_
    rw [hε_a ⟨a, haV⟩ (H'.mem_componentOf_self haV),
      hε_b ⟨b, hbV⟩ (H'.mem_componentOf_self hbV),
      hε_c ⟨c, hcV⟩ (H'.mem_componentOf_self hcV)]
    exact hsum
  · have hf' : f ∈ E(H') := ⟨hf, hfe⟩
    obtain ⟨x, hxf⟩ := hne' f hf'
    by_cases hxa : x ∈ Ca
    · exact lift_exactOne_on_subset (H := H') hε_a (edgeClosed_componentOf H' a f hf' x hxf hxa)
        (hεa f ⟨hf', edgeClosed_componentOf H' a f hf' x hxf hxa⟩)
    · by_cases hxb : x ∈ Cb
      · exact lift_exactOne_on_subset (H := H') hε_b (edgeClosed_componentOf H' b f hf' x hxf hxb)
          (hεb f ⟨hf', edgeClosed_componentOf H' b f hf' x hxf hxb⟩)
      · by_cases hxc : x ∈ Cc
        · exact lift_exactOne_on_subset (H := H') hε_c (edgeClosed_componentOf H' c f hf' x hxf hxc)
            (hεc f ⟨hf', edgeClosed_componentOf H' c f hf' x hxf hxc⟩)
        · have hfR : f ⊆ R := fun y hyf ↦
            ⟨H.mem_vertexSet_of_mem_edgeSet hf hyf, fun h ↦ by
              rcases h with (hya | hyb) | hyc
              · exact hxa (edgeClosed_componentOf H' a f hf' y hyf hya hxf)
              · exact hxb (edgeClosed_componentOf H' b f hf' y hyf hyb hxf)
              · exact hxc (edgeClosed_componentOf H' c f hf' y hyf hyc hxf)⟩
          exact lift_exactOne_on_subset (H := H') hε_R hfR (hεR f ⟨hf', hfR⟩)

private lemma ncard_edgeSet_deleteEdge_induce_lt {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) (S : Set V) :
    E((H.deleteEdge e).induce S).ncard < E(H).ncard := by
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hss : E((H.deleteEdge e).induce S) ⊂ E(H) :=
    ⟨fun _ hf ↦ hf.1.1, fun hsub ↦ (hsub he).1.2 rfl⟩
  exact Set.ncard_lt_ncard hss hEfin

private lemma exists_exactOneColoring_of_empty_or_one {H : Hypergraph V} (hV : V(H).Finite)
    (hu3 : H.IsUniform 3) (hA : H.IsAcyclic) :
    H.exactOneColorings.Nonempty ∧
      ∀ (u : V(H)) (b : Bool), ∃ ε ∈ H.exactOneColorings, ε u = b := by
  suffices h : ∀ n (H : Hypergraph V), V(H).Finite → H.IsUniform 3 → H.IsAcyclic →
      E(H).ncard = n →
      H.exactOneColorings.Nonempty ∧
        ∀ (u : V(H)) (b : Bool), ∃ ε ∈ H.exactOneColorings, ε u = b from
    h E(H).ncard H hV hu3 hA rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hV hu3 hA hcard
    by_cases hE : E(H) = ∅
    · refine ⟨⟨fun _ ↦ false, fun _ hf ↦ (hE ▸ hf).elim⟩,
        fun _ b ↦ ⟨fun _ ↦ b, fun _ hf ↦ (hE ▸ hf).elim, rfl⟩⟩
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hE
      obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ :=
        exists_triple_of_ncard_eq_three (hu3.finite_of_mem he) (hu3.ncard_eq he)
      let e : Set V := {a, b, c}
      let H' := H.deleteEdge e
      have hsub : ∀ f S, ((H.deleteEdge f).induce S).IsSubhypergraph H := fun f S ↦
        ((H.deleteEdge f).isSubhypergraph_induce S).trans (H.isSubhypergraph_deleteEdge f)
      have hIH : ∀ {f : Set V}, f ∈ E(H) → ∀ S,
          ((H.deleteEdge f).induce S).exactOneColorings.Nonempty ∧
          ∀ (u : V((H.deleteEdge f).induce S)) (val : Bool),
            ∃ ε ∈ ((H.deleteEdge f).induce S).exactOneColorings, ε u = val := fun {f} hf S ↦
        ih E((H.deleteEdge f).induce S).ncard (hcard ▸ ncard_edgeSet_deleteEdge_induce_lt hV hf S)
          ((H.deleteEdge f).induce S) (hV.subset (hsub f S).1)
          (isUniform_of_isSubhypergraph (hsub f S) hu3)
          (isAcyclic_of_isSubhypergraph (hsub f S) hA) rfl
      have hperm_one : ∀ {x y z : V}, x ≠ y → y ≠ z → x ≠ z → ({x, y, z} : Set V) ∈ E(H) →
          ∀ (u : V(H)) (val : Bool), u.1 ∈ (H.deleteEdge {x, y, z}).componentOf x →
            ∃ ε ∈ H.exactOneColorings, ε u = val := by
        intro x y z hxy hyz hxz he' u val hux
        let Hx := H.deleteEdge ({x, y, z} : Set V)
        have hxV : x ∈ V(Hx) := H.mem_vertexSet_of_mem_edgeSet he' (by simp)
        have hyV : y ∈ V(Hx) := H.mem_vertexSet_of_mem_edgeSet he' (by simp)
        have hzV : z ∈ V(Hx) := H.mem_vertexSet_of_mem_edgeSet he' (by simp)
        obtain ⟨εx, hεx, hεxu⟩ := (hIH he' (Hx.componentOf x)).2 ⟨u.1, u.2, hux⟩ val
        obtain ⟨εy, hεy, hεyy⟩ := (hIH he' (Hx.componentOf y)).2
          ⟨y, hyV, Hx.mem_componentOf_self hyV⟩ (!(εx ⟨x, hxV, Hx.mem_componentOf_self hxV⟩))
        obtain ⟨εz, hεz, hεzz⟩ := (hIH he' (Hx.componentOf z)).2
          ⟨z, hzV, Hx.mem_componentOf_self hzV⟩ false
        obtain ⟨εR, hεR⟩ := (hIH he' (V(H) \
          ((Hx.componentOf x ∪ Hx.componentOf y) ∪ Hx.componentOf z))).1
        obtain ⟨ε, hε, hε_x, _, _, _⟩ :=
          glue_four_exactOne hxy hyz hxz he' hu3 hA εx εy εz εR hεx hεy hεz hεR (by
            simp only [hεyy, hεzz]
            cases εx ⟨x, hxV, Hx.mem_componentOf_self hxV⟩ <;> simp)
        exact ⟨ε, hε, (hε_x u hux).trans hεxu⟩
      have h1 : ∀ (u : V(H)) (val : Bool), ∃ ε ∈ H.exactOneColorings, ε u = val := by
        intro u val
        by_cases hua : u.1 ∈ H'.componentOf a
        · exact hperm_one hab hbc hac he u val hua
        · by_cases hub : u.1 ∈ H'.componentOf b
          · have hba : ({b, a, c} : Set V) = e := by ext x; simp [e]; tauto
            exact hperm_one hab.symm hac hbc (hba.symm ▸ he) u val (by simpa [H', hba] using hub)
          · by_cases huc : u.1 ∈ H'.componentOf c
            · have hca : ({c, a, b} : Set V) = e := by ext x; simp [e]; tauto
              exact hperm_one hac.symm hab hbc.symm (hca.symm ▸ he) u val
                (by simpa [H', hca] using huc)
            · let R := V(H) \ ((H'.componentOf a ∪ H'.componentOf b) ∪ H'.componentOf c)
              have haV : a ∈ V(H') := H.mem_vertexSet_of_mem_edgeSet he (by simp)
              have hbV : b ∈ V(H') := H.mem_vertexSet_of_mem_edgeSet he (by simp)
              have hcV : c ∈ V(H') := H.mem_vertexSet_of_mem_edgeSet he (by simp)
              have huR : u.1 ∈ R := ⟨u.2, fun h ↦ by rcases h with (h | h) | h <;> contradiction⟩
              obtain ⟨εR, hεR, hεRu⟩ := (hIH he R).2 ⟨u.1, u.2, huR⟩ val
              obtain ⟨εa, hεa, hεaa⟩ := (hIH he (H'.componentOf a)).2
                ⟨a, haV, H'.mem_componentOf_self haV⟩ true
              obtain ⟨εb, hεb, hεbb⟩ := (hIH he (H'.componentOf b)).2
                ⟨b, hbV, H'.mem_componentOf_self hbV⟩ false
              obtain ⟨εc, hεc, hεcc⟩ := (hIH he (H'.componentOf c)).2
                ⟨c, hcV, H'.mem_componentOf_self hcV⟩ false
              obtain ⟨ε, hε, _, _, _, hε_R⟩ :=
                glue_four_exactOne hab hbc hac he hu3 hA εa εb εc εR hεa hεb hεc hεR (by
                  simp only [hεaa, hεbb, hεcc]; rfl)
              exact ⟨ε, hε, (hε_R u huR).trans hεRu⟩
      obtain ⟨ε, hε, _⟩ := h1 ⟨a, H.mem_vertexSet_of_mem_edgeSet he (by simp)⟩ false
      exact ⟨⟨ε, hε⟩, h1⟩

/-- **Single-vertex extension for exact-one colorings on `3`-uniform hyperforests.** In a finite
`3`-uniform Berge-acyclic hypergraph, any prescribed value `b : Bool` at a vertex `u : V(H)`
extends to an exact-one coloring. -/
theorem exists_exactOneColoring_one {H : Hypergraph V} (hV : V(H).Finite)
    (hu3 : H.IsUniform 3) (hA : H.IsAcyclic) (u : V(H)) (b : Bool) :
    ∃ ε ∈ H.exactOneColorings, ε u = b :=
  (exists_exactOneColoring_of_empty_or_one hV hu3 hA).2 u b

/-- **Two-vertex extension for exact-one colorings on `3`-uniform hyperforests.** In a finite
`3`-uniform Berge-acyclic hypergraph, any prescribed values `(b₁, b₂)` on two distinct vertices
`u ≠ v` extend to an exact-one coloring unless `u` and `v` are adjacent and both prescribed
`true`. -/
theorem exists_exactOneColoring_two {H : Hypergraph V} (hV : V(H).Finite)
    (hu3 : H.IsUniform 3) (hA : H.IsAcyclic) {u v : V(H)} (huv : u ≠ v)
    {b₁ b₂ : Bool} (hbad : ¬ (b₁ = true ∧ b₂ = true ∧ H.Adj u.1 v.1)) :
    ∃ ε ∈ H.exactOneColorings, ε u = b₁ ∧ ε v = b₂ := by
  suffices h : ∀ n (H : Hypergraph V), V(H).Finite → H.IsUniform 3 → H.IsAcyclic →
      E(H).ncard = n → ∀ {u v : V(H)}, u ≠ v → ∀ {b₁ b₂ : Bool},
      ¬ (b₁ = true ∧ b₂ = true ∧ H.Adj u.1 v.1) →
      ∃ ε ∈ H.exactOneColorings, ε u = b₁ ∧ ε v = b₂ from
    h E(H).ncard H hV hu3 hA rfl huv hbad
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hV hu3 hA hcard u v huv b₁ b₂ hbad
    by_cases hreach : H.VertReachable u.1 v.1
    · obtain ⟨p, hp⟩ := vertReachable_iff_exists_isPath.mp hreach
      have hfirst : ∀ {a b : V} (p : H.Walk a b), a ≠ b → p.IsPath →
          ∃ (x : V) (e : Set V) (_ : e ∈ E(H)) (_ : a ∈ e) (_ : x ∈ e) (_ : a ≠ x)
            (q : H.Walk x b), e ∉ q.edges := by
        intro a b p hab hp
        cases p with
        | nil _ => exact (hab rfl).elim
        | cons e he ha hx hax q => exact ⟨_, e, he, ha, hx, hax, q, (List.nodup_cons.mp hp.2).1⟩
      obtain ⟨x, e, he, hu_e, hx_e, hux, q, he_not_q⟩ := hfirst p (Subtype.coe_ne_coe.mpr huv) hp
      obtain ⟨y, hyu, hyx, heq⟩ :=
        exists_third_of_ncard_eq_three (hu3.ncard_eq he) hu_e hx_e hux
      subst heq
      let e : Set V := {u.1, x, y}
      let H' := H.deleteEdge e
      let Cu := H'.componentOf u.1
      let Cx := H'.componentOf x
      let Cy := H'.componentOf y
      let R := V(H) \ ((Cu ∪ Cx) ∪ Cy)
      have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      have hyV : y ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      have hsub : ∀ S, (H'.induce S).IsSubhypergraph H := fun S ↦
        (H'.isSubhypergraph_induce S).trans (H.isSubhypergraph_deleteEdge e)
      have hlift : ∀ {a b : V} (w : H.Walk a b), e ∉ w.edges → H'.VertReachable a b := by
        intro a b w hw
        induction w with
        | nil ha => exact VertReachable.refl ha
        | cons f hf ha hb _ _ ihw =>
          exact (VertReachable.of_mem_edgeSet (H := H')
            ⟨hf, fun h0 ↦ hw (h0 ▸ List.mem_cons_self)⟩ ha hb).trans
            (ihw fun h0 ↦ hw (List.mem_cons_of_mem _ h0))
      have hvCx : v.1 ∈ Cx := mem_componentOf_iff.mpr (hlift q he_not_q)
      obtain ⟨εR, hεR⟩ := (exists_exactOneColoring_of_empty_or_one (hV.subset (hsub R).1)
        (isUniform_of_isSubhypergraph (hsub R) hu3) (isAcyclic_of_isSubhypergraph (hsub R) hA)).1
      obtain ⟨εu, hεu, hεuu⟩ := exists_exactOneColoring_one (hV.subset (hsub Cu).1)
        (isUniform_of_isSubhypergraph (hsub Cu) hu3) (isAcyclic_of_isSubhypergraph (hsub Cu) hA)
        ⟨u.1, u.2, H'.mem_componentOf_self u.2⟩ b₁
      by_cases hxv : x = v.1
      · have hadj : H.Adj u.1 v.1 := ⟨e, he, by simp [e], by rw [← hxv]; simp [e]⟩
        have hnotboth : ¬ (b₁ = true ∧ b₂ = true) := fun hb ↦ hbad ⟨hb.1, hb.2, hadj⟩
        obtain ⟨εx, hεx, hεxx⟩ := exists_exactOneColoring_one (hV.subset (hsub Cx).1)
          (isUniform_of_isSubhypergraph (hsub Cx) hu3) (isAcyclic_of_isSubhypergraph (hsub Cx) hA)
          ⟨x, hxV, H'.mem_componentOf_self hxV⟩ b₂
        obtain ⟨εy, hεy, hεyy⟩ := exists_exactOneColoring_one (hV.subset (hsub Cy).1)
          (isUniform_of_isSubhypergraph (hsub Cy) hu3) (isAcyclic_of_isSubhypergraph (hsub Cy) hA)
          ⟨y, hyV, H'.mem_componentOf_self hyV⟩ (!(b₁ || b₂))
        obtain ⟨ε, hε, hε_u, hε_x, _, _⟩ :=
          glue_four_exactOne hux hyx.symm hyu.symm he hu3 hA εu εx εy εR hεu hεx hεy hεR (by
            simp only [hεuu, hεxx, hεyy]
            cases b₁ <;> cases b₂ <;> simp_all)
        refine ⟨ε, hε, (hε_u u (H'.mem_componentOf_self u.2)).trans hεuu, ?_⟩
        rw [hε_x v hvCx]
        have hxv' : (⟨v.1, v.2, hvCx⟩ : V(H'.induce Cx)) = ⟨x, hxV, H'.mem_componentOf_self hxV⟩ :=
          Subtype.ext hxv.symm
        rw [hxv', hεxx]
      · have hxv' : (⟨x, hxV, H'.mem_componentOf_self hxV⟩ : V(H'.induce Cx)) ≠
            ⟨v.1, v.2, hvCx⟩ := fun h ↦ hxv (congrArg Subtype.val h)
        obtain ⟨εx, hεx, hεxx, hεxv⟩ :=
          ih E(H'.induce Cx).ncard (hcard ▸ ncard_edgeSet_deleteEdge_induce_lt hV he Cx)
            (H'.induce Cx) (hV.subset (hsub Cx).1)
            (isUniform_of_isSubhypergraph (hsub Cx) hu3)
            (isAcyclic_of_isSubhypergraph (hsub Cx) hA) rfl hxv' (b₁ := false) (b₂ := b₂)
            (by simp)
        obtain ⟨εy, hεy, hεyy⟩ := exists_exactOneColoring_one (hV.subset (hsub Cy).1)
          (isUniform_of_isSubhypergraph (hsub Cy) hu3) (isAcyclic_of_isSubhypergraph (hsub Cy) hA)
          ⟨y, hyV, H'.mem_componentOf_self hyV⟩ (!b₁)
        obtain ⟨ε, hε, hε_u, hε_x, _, _⟩ :=
          glue_four_exactOne hux hyx.symm hyu.symm he hu3 hA εu εx εy εR hεu hεx hεy hεR (by
            simp only [hεuu, hεxx, hεyy]; cases b₁ <;> simp)
        exact ⟨ε, hε, (hε_u u (H'.mem_componentOf_self u.2)).trans hεuu,
          (hε_x v hvCx).trans hεxv⟩
    · let C := H.componentOf u.1
      have hvC : v.1 ∉ C := fun hmem ↦ hreach (mem_componentOf_iff.mp hmem)
      obtain ⟨ε₁, hε₁, hε₁u⟩ := exists_exactOneColoring_one
        (hV.subset (H.isSubhypergraph_induce C).1)
        (isUniform_of_isSubhypergraph (H.isSubhypergraph_induce C) hu3)
        (isAcyclic_of_isSubhypergraph (H.isSubhypergraph_induce C) hA)
        ⟨u.1, u.2, H.mem_componentOf_self u.2⟩ b₁
      obtain ⟨ε₂, hε₂, hε₂v⟩ := exists_exactOneColoring_one
        (hV.subset (H.isSubhypergraph_induce (V(H) \ C)).1)
        (isUniform_of_isSubhypergraph (H.isSubhypergraph_induce (V(H) \ C)) hu3)
        (isAcyclic_of_isSubhypergraph (H.isSubhypergraph_induce (V(H) \ C)) hA)
        ⟨v.1, v.2, v.2, hvC⟩ b₂
      obtain ⟨ε, hε, hε_1, hε_2⟩ := induce_edgeClosed_partition
        (edgeClosed_componentOf H u.1) (hu3.hasNonemptyEdges (by omega)) hε₁ hε₂
      exact ⟨ε, hε, (hε_1 u (H.mem_componentOf_self u.2)).trans hε₁u, (hε_2 v hvC).trans hε₂v⟩

/-- Distinct vertices in a finite `3`-uniform Berge-acyclic hypergraph are separated by exact-one
colorings. -/
theorem exists_exactOneColoring_ne {H : Hypergraph V} (hV : V(H).Finite)
    (hu3 : H.IsUniform 3) (hA : H.IsAcyclic) {u v : V(H)} (huv : u ≠ v) :
    ∃ ε ∈ H.exactOneColorings, ε u ≠ ε v := by
  obtain ⟨ε, hε, hu, hv⟩ := exists_exactOneColoring_two hV hu3 hA huv
    (b₁ := true) (b₂ := false) (by simp)
  exact ⟨ε, hε, by simp [hu, hv]⟩

/-- **Triple-sum characterization of hyperedges on `3`-uniform hyperforests.** For a finite
`3`-uniform Berge-acyclic hypergraph `H` and any `u, v, w : V(H)` (repetitions allowed), every
exact-one coloring `ε` satisfies `(if ε u then 1 else 0) + (if ε v then 1 else 0) +
(if ε w then 1 else 0) = 1` if and only if `u, v, w` are pairwise distinct and
`{u.1, v.1, w.1} ∈ E(H)`. -/
theorem forall_exactOneColoring_sum_eq_one_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hu3 : H.IsUniform 3) (hA : H.IsAcyclic) (u v w : V(H)) :
    (∀ ε ∈ H.exactOneColorings,
      (if ε u then (1 : ℕ) else 0) + (if ε v then 1 else 0) + (if ε w then 1 else 0) = 1) ↔
      u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ ({u.1, v.1, w.1} : Set V) ∈ E(H) := by
  constructor
  · intro hall
    have huv : u ≠ v := by
      rintro rfl
      obtain ⟨ε, hε, hεu⟩ := exists_exactOneColoring_one hV hu3 hA u true
      have h1 := hall ε hε
      simp [hεu] at h1
      omega
    have hvw : v ≠ w := by
      rintro rfl
      obtain ⟨ε, hε, hεv⟩ := exists_exactOneColoring_one hV hu3 hA v true
      have h1 := hall ε hε
      simp [hεv] at h1
    have huw : u ≠ w := by
      rintro rfl
      obtain ⟨ε, hε, hεu⟩ := exists_exactOneColoring_one hV hu3 hA u true
      have h1 := hall ε hε
      simp [hεu] at h1
    refine ⟨huv, hvw, huw, ?_⟩
    have hg4 : (4 : ℕ∞) ≤ H.egirth := by
      rw [egirth_eq_top_iff_isAcyclic.mpr hA]; exact le_top
    rw [mem_edgeSet_of_pairwise_adj_of_four_le_egirth hu3 hg4 (Subtype.coe_ne_coe.mpr huv)
      (Subtype.coe_ne_coe.mpr hvw) (Subtype.coe_ne_coe.mpr huw)]
    have hadj_of_hall : ∀ {x y z : V(H)}, x ≠ y →
        (∀ ε ∈ H.exactOneColorings,
          (if ε x then (1 : ℕ) else 0) + (if ε y then 1 else 0) + (if ε z then 1 else 0) = 1) →
        H.Adj x.1 y.1 := by
      intro x y z hxy hxyz
      by_contra hnot
      obtain ⟨ε, hε, hx, hy⟩ := exists_exactOneColoring_two hV hu3 hA hxy
        (b₁ := true) (b₂ := true) (by simp [hnot])
      have h1 := hxyz ε hε
      simp [hx, hy] at h1
      omega
    exact ⟨hadj_of_hall (z := w) huv hall,
      hadj_of_hall (z := u) hvw (fun ε hε ↦ by have := hall ε hε; omega),
      hadj_of_hall (z := v) huw (fun ε hε ↦ by have := hall ε hε; omega)⟩
  · rintro ⟨huv, hvw, huw, he⟩ ε hε
    exact hε.triple_sum_eq_one huv hvw huw he

private def exactOneTriple (b₁ b₂ b₃ : Bool) : Prop :=
  (if b₁ then (1 : ℕ) else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) = 1

private instance (b₁ b₂ b₃ : Bool) : Decidable (exactOneTriple b₁ b₂ b₃) :=
  inferInstanceAs (Decidable (_ = _))

private lemma sum_false_eq_two_thirds {ι : Type*} [Fintype ι] {r : ι → ℝ} {k : ι → Bool}
    (h1 : ∑ i, r i = 1) (h3 : ∑ i, r i * (if k i then (1 : ℝ) else 0) = 1 / 3) :
    ∑ i, r i * (if k i then (0 : ℝ) else 1) = 2 / 3 := by
  have hadd : ∑ i, r i * (if k i then (1 : ℝ) else 0) +
      ∑ i, r i * (if k i then (0 : ℝ) else 1) = ∑ i, r i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by cases k i <;> simp
  linarith

private lemma sum_exactOneTriple_pair {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} {g : α → Bool} {h : β → Bool}
    (hp1 : ∑ x : α, p x = 1) (hp3 : ∑ x : α, p x * (if g x then (1 : ℝ) else 0) = 1 / 3)
    (hq1 : ∑ y : β, q y = 1) (hq3 : ∑ y : β, q y * (if h y then (1 : ℝ) else 0) = 1 / 3)
    (b : Bool) :
    ∑ x : α, ∑ y : β, (if exactOneTriple b (g x) (h y) then p x * q y else 0) = 4 / 9 := by
  have hpF := sum_false_eq_two_thirds hp1 hp3
  have hqF := sum_false_eq_two_thirds hq1 hq3
  cases b
  · have hrew : ∀ x y, (if exactOneTriple false (g x) (h y) then p x * q y else 0) =
        (p x * (if g x then (1 : ℝ) else 0)) * (q y * (if h y then (0 : ℝ) else 1)) +
        (p x * (if g x then (0 : ℝ) else 1)) * (q y * (if h y then (1 : ℝ) else 0)) := fun x y ↦ by
      cases g x <;> cases h y <;> simp [exactOneTriple]
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp3, hpF, hq3, hqF]
    ring
  · have hrew : ∀ x y, (if exactOneTriple true (g x) (h y) then p x * q y else 0) =
        (p x * (if g x then (0 : ℝ) else 1)) * (q y * (if h y then (0 : ℝ) else 1)) := fun x y ↦ by
      cases g x <;> cases h y <;> simp [exactOneTriple]
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, hpF, hqF]
    ring

private lemma exists_exactOneColoring_prob_base {H : Hypergraph V} (hV : V(H).Finite)
    (hE : E(H) = ∅) :
    ∃ w : (V(H) → Bool) → ℝ,
      (∀ ε, 0 ≤ w ε) ∧ (∀ ε, ε ∉ H.exactOneColorings → w ε = 0) ∧
      (∑ ε ∈ (H.finite_exactOneColorings hV).toFinset, w ε = 1) ∧
      ∀ v : V(H),
        ∑ ε ∈ (H.finite_exactOneColorings hV).toFinset,
          w ε * (if ε v then (1 : ℝ) else 0) = 1 / 3 := by
  classical
  let _ : Fintype V(H) := hV.fintype
  let w : (V(H) → Bool) → ℝ := fun ε ↦ ∏ v : V(H), if ε v then (1 / 3 : ℝ) else 2 / 3
  have hsupp : ∀ ε, ε ∉ H.exactOneColorings → w ε = 0 := fun _ h ↦
    (h fun _ hf ↦ (hE ▸ hf).elim).elim
  have hsum_univ : ∀ f : (V(H) → Bool) → ℝ,
      ∑ ε ∈ (H.finite_exactOneColorings hV).toFinset, w ε * f ε =
        ∑ ε : V(H) → Bool, w ε * f ε := fun _ ↦
    Finset.sum_subset (Finset.subset_univ _) fun ε _ hmem ↦ by
      rw [Set.Finite.mem_toFinset] at hmem; simp [hsupp ε hmem]
  have htot : ∑ ε : V(H) → Bool, w ε = 1 := by
    have h1 := (Fintype.prod_sum (fun (_ : V(H)) (b : Bool) ↦
      if b then (1 / 3 : ℝ) else 2 / 3)).symm
    simpa [w, Fintype.sum_bool] using h1.trans (by norm_num)
  refine ⟨w, fun ε ↦ Finset.prod_nonneg fun v _ ↦ by cases ε v <;> norm_num, hsupp,
    by simpa using (hsum_univ (fun _ ↦ 1)).trans (by simpa using htot), fun v₀ ↦ ?_⟩
  rw [hsum_univ]
  let g : V(H) → Bool → ℝ := fun v b ↦
    if v = v₀ then (if b then 1 / 3 else 0) else (if b then 1 / 3 else 2 / 3)
  have hprod_eq : ∀ ε : V(H) → Bool,
      w ε * (if ε v₀ then (1 : ℝ) else 0) = ∏ v : V(H), g v (ε v) := fun ε ↦ by
    dsimp only [w, g]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    have hrest : ∏ x ∈ Finset.univ.erase v₀, (if ε x then (1 / 3 : ℝ) else 2 / 3) =
        ∏ x ∈ Finset.univ.erase v₀, g x (ε x) :=
      Finset.prod_congr rfl fun x hx ↦ by simp [g, (Finset.mem_erase.mp hx).1]
    rw [hrest, mul_right_comm]
    congr 1; cases ε v₀ <;> simp
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    Finset.prod_eq_one fun x hx ↦ by simp [g, (Finset.mem_erase.mp hx).1]; norm_num, mul_one]
  simp [g]

private lemma prod_four_marginal_fst {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] {wa : α → ℝ} {wb : β → ℝ} {wc : γ → ℝ} {wR : δ → ℝ}
    {ga : α → Bool} {gb : β → Bool} {gc : γ → Bool}
    (hwb1 : ∑ x, wb x = 1) (hwb3 : ∑ x, wb x * (if gb x then (1 : ℝ) else 0) = 1 / 3)
    (hwc1 : ∑ x, wc x = 1) (hwc3 : ∑ x, wc x * (if gc x then (1 : ℝ) else 0) = 1 / 3)
    (hwR1 : ∑ x, wR x = 1) (f : α → ℝ) :
    ∑ xa : α, ∑ xb : β, ∑ xc : γ, ∑ xR : δ,
      (if exactOneTriple (ga xa) (gb xb) (gc xc) then
        (9 / 4 : ℝ) * (wa xa * wb xb * wc xc * wR xR) else 0) * f xa =
      ∑ xa : α, wa xa * f xa := by
  refine Finset.sum_congr rfl fun xa _ ↦ ?_
  have hinner :
      ∑ xb, ∑ xc, ∑ xR,
        (if exactOneTriple (ga xa) (gb xb) (gc xc) then
          (9 / 4 : ℝ) * (wa xa * wb xb * wc xc * wR xR) else 0) * f xa =
        (9 / 4 : ℝ) * (wa xa * f xa) * (∑ xR, wR xR) *
          ∑ xb, ∑ xc, if exactOneTriple (ga xa) (gb xb) (gc xc) then wb xb * wc xc else 0 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xb _ ↦ Finset.sum_congr rfl fun xc _ ↦ ?_
    by_cases ht : exactOneTriple (ga xa) (gb xb) (gc xc)
    · simp only [ht, ↓reduceIte]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [ht]
  rw [hinner, hwR1, sum_exactOneTriple_pair hwb1 hwb3 hwc1 hwc3 (ga xa)]; ring

private lemma prod_four_marginal {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {wa : α → ℝ} {wb : β → ℝ} {wc : γ → ℝ} {wR : δ → ℝ}
    {ga : α → Bool} {gb : β → Bool} {gc : γ → Bool}
    (hwa1 : ∑ x, wa x = 1) (hwa3 : ∑ x, wa x * (if ga x then (1 : ℝ) else 0) = 1 / 3)
    (hwb1 : ∑ x, wb x = 1) (hwb3 : ∑ x, wb x * (if gb x then (1 : ℝ) else 0) = 1 / 3)
    (hwc1 : ∑ x, wc x = 1) (hwc3 : ∑ x, wc x * (if gc x then (1 : ℝ) else 0) = 1 / 3)
    (hwR1 : ∑ x, wR x = 1) :
    let W : α × β × γ × δ → ℝ := fun p ↦
      if exactOneTriple (ga p.1) (gb p.2.1) (gc p.2.2.1) then
        (9 / 4 : ℝ) * (wa p.1 * wb p.2.1 * wc p.2.2.1 * wR p.2.2.2) else 0
    (∀ f : α → ℝ, ∑ p, W p * f p.1 = ∑ x, wa x * f x) ∧
    (∀ f : β → ℝ, ∑ p, W p * f p.2.1 = ∑ x, wb x * f x) ∧
    (∀ f : γ → ℝ, ∑ p, W p * f p.2.2.1 = ∑ x, wc x * f x) ∧
    (∀ f : δ → ℝ, ∑ p, W p * f p.2.2.2 = ∑ x, wR x * f x) := by
  intro W
  have hperm12 : ∀ a b c, exactOneTriple a b c ↔ exactOneTriple b a c := fun _ _ _ ↦ by
    dsimp only [exactOneTriple]; omega
  have hperm13 : ∀ a b c, exactOneTriple a b c ↔ exactOneTriple c a b := fun _ _ _ ↦ by
    dsimp only [exactOneTriple]; omega
  refine ⟨fun f ↦ by simpa only [Fintype.sum_prod_type, W] using
      prod_four_marginal_fst hwb1 hwb3 hwc1 hwc3 hwR1 f,
    fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · simp only [Fintype.sum_prod_type, W]; rw [Finset.sum_comm]
    have hcongr : ∀ xb xa xc xR,
        (if exactOneTriple (ga xa) (gb xb) (gc xc) then
          (9 / 4 : ℝ) * (wa xa * wb xb * wc xc * wR xR) else 0) * f xb =
        (if exactOneTriple (gb xb) (ga xa) (gc xc) then
          (9 / 4 : ℝ) * (wb xb * wa xa * wc xc * wR xR) else 0) * f xb := fun xb xa xc xR ↦ by
      by_cases ht : exactOneTriple (ga xa) (gb xb) (gc xc)
      · simp only [ht, (hperm12 _ _ _).mp ht, ↓reduceIte]; ring
      · simp only [ht, show ¬ exactOneTriple (gb xb) (ga xa) (gc xc) from
          fun h ↦ ht ((hperm12 _ _ _).mpr h), ↓reduceIte]
    simp_rw [hcongr]
    exact prod_four_marginal_fst hwa1 hwa3 hwc1 hwc3 hwR1 f
  · simp only [Fintype.sum_prod_type, W]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    have hcongr : ∀ xc xa xb xR,
        (if exactOneTriple (ga xa) (gb xb) (gc xc) then
          (9 / 4 : ℝ) * (wa xa * wb xb * wc xc * wR xR) else 0) * f xc =
        (if exactOneTriple (gc xc) (ga xa) (gb xb) then
          (9 / 4 : ℝ) * (wc xc * wa xa * wb xb * wR xR) else 0) * f xc := fun xc xa xb xR ↦ by
      by_cases ht : exactOneTriple (ga xa) (gb xb) (gc xc)
      · simp only [ht, (hperm13 _ _ _).mp ht, ↓reduceIte]; ring
      · simp only [ht, show ¬ exactOneTriple (gc xc) (ga xa) (gb xb) from
          fun h ↦ ht ((hperm13 _ _ _).mpr h), ↓reduceIte]
    simp_rw [hcongr]
    exact prod_four_marginal_fst hwa1 hwa3 hwb1 hwb3 hwR1 f
  · simp only [Fintype.sum_prod_type, W]
    have hfactor :
        ∑ xa, ∑ xb, ∑ xc, ∑ xR,
          (if exactOneTriple (ga xa) (gb xb) (gc xc) then
            (9 / 4 : ℝ) * (wa xa * wb xb * wc xc * wR xR) else 0) * f xR =
          (∑ xa, (9 / 4 : ℝ) * wa xa *
            (∑ xb, ∑ xc, if exactOneTriple (ga xa) (gb xb) (gc xc) then wb xb * wc xc else 0)) *
            (∑ xR, wR xR * f xR) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xb _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xc _ ↦ ?_
      by_cases ht : exactOneTriple (ga xa) (gb xb) (gc xc)
      · simp only [ht, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp [ht]
    rw [hfactor]
    have hconst : (∑ xa, (9 / 4 : ℝ) * wa xa *
        (∑ xb, ∑ xc, if exactOneTriple (ga xa) (gb xb) (gc xc) then wb xb * wc xc else 0)) = 1 := by
      simp_rw [sum_exactOneTriple_pair hwb1 hwb3 hwc1 hwc3]
      simpa only [show ∀ xa, (9 / 4 : ℝ) * wa xa * (4 / 9) = wa xa from fun _ ↦ by ring] using hwa1
    rw [hconst, one_mul]

private lemma exists_exactOneColoring_prob_aux :
    ∀ (n : ℕ) {V : Type*} (H : Hypergraph V) (hV : V(H).Finite),
      H.IsUniform 3 → H.IsAcyclic → E(H).ncard = n →
      ∃ w : (V(H) → Bool) → ℝ,
        (∀ ε, 0 ≤ w ε) ∧ (∀ ε, ε ∉ H.exactOneColorings → w ε = 0) ∧
        (∑ ε ∈ (H.finite_exactOneColorings hV).toFinset, w ε = 1) ∧
        ∀ v : V(H),
          ∑ ε ∈ (H.finite_exactOneColorings hV).toFinset,
            w ε * (if ε v then (1 : ℝ) else 0) = 1 / 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V H hV hu3 hA hcard
    by_cases hE : E(H) = ∅
    · exact exists_exactOneColoring_prob_base hV hE
    · classical
      let _ : Fintype V(H) := hV.fintype
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hE
      obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ :=
        exists_triple_of_ncard_eq_three (hu3.finite_of_mem he) (hu3.ncard_eq he)
      let e : Set V := {a, b, c}; let H' := H.deleteEdge e
      let Ca := H'.componentOf a; let Cb := H'.componentOf b; let Cc := H'.componentOf c
      let R := V(H) \ ((Ca ∪ Cb) ∪ Cc)
      have haV : a ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      have hbV : b ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      have hcV : c ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he (by simp)
      have hd_ab : Disjoint Ca Cb := hA.disjoint_componentOf_deleteEdge he (by simp) (by simp) hab
      have hd_ac : Disjoint Ca Cc := hA.disjoint_componentOf_deleteEdge he (by simp) (by simp) hac
      have hd_bc : Disjoint Cb Cc := hA.disjoint_componentOf_deleteEdge he (by simp) (by simp) hbc
      have hsub : ∀ S, (H'.induce S).IsSubhypergraph H := fun S ↦
        (H'.isSubhypergraph_induce S).trans (H.isSubhypergraph_deleteEdge e)
      have hsum_part : ∀ {G : Hypergraph V} (hVG : V(G).Finite) [Fintype V(G)]
          {wG : (V(G) → Bool) → ℝ}, (∀ ε, ε ∉ G.exactOneColorings → wG ε = 0) →
          ∀ (f : (V(G) → Bool) → ℝ),
            ∑ ε ∈ (G.finite_exactOneColorings hVG).toFinset, wG ε * f ε =
              ∑ ε : V(G) → Bool, wG ε * f ε := fun _ _ _ hsupp _ ↦
        Finset.sum_subset (Finset.subset_univ _) fun ε _ hmem ↦ by
          rw [Set.Finite.mem_toFinset] at hmem; simp [hsupp ε hmem]
      have hIH_full : ∀ (S : Set V) [Fintype V(H'.induce S)],
          ∃ wS : (V(H'.induce S) → Bool) → ℝ,
            (∀ ε, 0 ≤ wS ε) ∧ (∀ ε, ε ∉ (H'.induce S).exactOneColorings → wS ε = 0) ∧
            (∑ ε, wS ε = 1) ∧ ∀ v, ∑ ε, wS ε * (if ε v then (1 : ℝ) else 0) = 1 / 3 := by
        intro S _
        have hVS : V(H'.induce S).Finite := hV.subset (hsub S).1
        obtain ⟨wS, hw0, hwS, hw1, hw3⟩ := ih E(H'.induce S).ncard
          (hcard ▸ ncard_edgeSet_deleteEdge_induce_lt hV he S) (H'.induce S) hVS
          (isUniform_of_isSubhypergraph (hsub S) hu3) (isAcyclic_of_isSubhypergraph (hsub S) hA) rfl
        exact ⟨wS, hw0, hwS,
          by simpa using (hsum_part hVS hwS (fun _ ↦ 1)).symm.trans (by simpa using hw1),
          fun v ↦ (hsum_part hVS hwS _).symm.trans (hw3 v)⟩
      let _ : Fintype V(H'.induce Ca) := (hV.subset (hsub Ca).1).fintype
      let _ : Fintype V(H'.induce Cb) := (hV.subset (hsub Cb).1).fintype
      let _ : Fintype V(H'.induce Cc) := (hV.subset (hsub Cc).1).fintype
      let _ : Fintype V(H'.induce R) := (hV.subset (hsub R).1).fintype
      obtain ⟨wa, hwa0, hwaS, hwa1', hwa3'⟩ := hIH_full Ca
      obtain ⟨wb, hwb0, hwbS, hwb1', hwb3'⟩ := hIH_full Cb
      obtain ⟨wc, hwc0, hwcS, hwc1', hwc3'⟩ := hIH_full Cc
      obtain ⟨wR, hwR0, hwRS, hwR1', hwR3'⟩ := hIH_full R
      let resA : (V(H) → Bool) → (V(H'.induce Ca) → Bool) := fun ε v ↦ ε ⟨v.1, v.2.1⟩
      let resB : (V(H) → Bool) → (V(H'.induce Cb) → Bool) := fun ε v ↦ ε ⟨v.1, v.2.1⟩
      let resC : (V(H) → Bool) → (V(H'.induce Cc) → Bool) := fun ε v ↦ ε ⟨v.1, v.2.1⟩
      let resR : (V(H) → Bool) → (V(H'.induce R) → Bool) := fun ε v ↦ ε ⟨v.1, v.2.1⟩
      let ProdTy := (V(H'.induce Ca) → Bool) × (V(H'.induce Cb) → Bool) ×
        (V(H'.induce Cc) → Bool) × (V(H'.induce R) → Bool)
      let splitEquiv : (V(H) → Bool) ≃ ProdTy :=
        { toFun := fun ε ↦ (resA ε, resB ε, resC ε, resR ε)
          invFun := fun ⟨εa, εb, εc, εR⟩ v ↦
            if ha : v.1 ∈ Ca then εa ⟨v.1, v.2, ha⟩
            else if hb : v.1 ∈ Cb then εb ⟨v.1, v.2, hb⟩
            else if hc : v.1 ∈ Cc then εc ⟨v.1, v.2, hc⟩
            else εR ⟨v.1, v.2, v.2, fun h ↦ by rcases h with (h | h) | h <;> contradiction⟩
          left_inv := fun ε ↦ funext fun v ↦ by
            by_cases ha : v.1 ∈ Ca
            · simp [resA, ha]
            · by_cases hb : v.1 ∈ Cb
              · simp [resB, ha, hb]
              · by_cases hc : v.1 ∈ Cc <;> simp [resC, resR, ha, hb, hc]
          right_inv := fun ⟨εa, εb, εc, εR⟩ ↦
            Prod.ext (funext fun v ↦ by simp only [resA, v.2.2, ↓reduceDIte])
              (Prod.ext (funext fun v ↦ by
                  simp only [resB, Set.disjoint_right.mp hd_ab v.2.2, v.2.2, ↓reduceDIte])
                (Prod.ext (funext fun v ↦ by
                    simp only [resC, Set.disjoint_right.mp hd_ac v.2.2,
                      Set.disjoint_right.mp hd_bc v.2.2, v.2.2, ↓reduceDIte])
                  (funext fun v ↦ by
                    have hna : v.1 ∉ Ca := fun h ↦ v.2.2.2 (Or.inl (Or.inl h))
                    have hnb : v.1 ∉ Cb := fun h ↦ v.2.2.2 (Or.inl (Or.inr h))
                    have hnc : v.1 ∉ Cc := fun h ↦ v.2.2.2 (Or.inr h)
                    simp only [resR, hna, hnb, hnc, ↓reduceDIte]))) }
      let a' : V(H'.induce Ca) := ⟨a, haV, H'.mem_componentOf_self haV⟩
      let b' : V(H'.induce Cb) := ⟨b, hbV, H'.mem_componentOf_self hbV⟩
      let c' : V(H'.induce Cc) := ⟨c, hcV, H'.mem_componentOf_self hcV⟩
      let W : ProdTy → ℝ := fun p ↦
        if exactOneTriple (p.1 a') (p.2.1 b') (p.2.2.1 c') then
          (9 / 4 : ℝ) * (wa p.1 * wb p.2.1 * wc p.2.2.1 * wR p.2.2.2) else 0
      let w : (V(H) → Bool) → ℝ := fun ε ↦ W (splitEquiv ε)
      obtain ⟨hmA, hmB, hmC, hmR⟩ := prod_four_marginal
        (ga := fun εa ↦ εa a') (gb := fun εb ↦ εb b') (gc := fun εc ↦ εc c')
        hwa1' (hwa3' a') hwb1' (hwb3' b') hwc1' (hwc3' c') hwR1'
      have hw0 : ∀ ε, 0 ≤ w ε := fun ε ↦ by
        dsimp only [w, W]; split_ifs
        · exact mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg (mul_nonneg (hwa0 _) (hwb0 _)) (hwc0 _)) (hwR0 _))
        · exact le_rfl
      have hwS : ∀ ε, ε ∉ H.exactOneColorings → w ε = 0 := fun ε hnot ↦ by
        by_contra hne0
        have hne0' : (if exactOneTriple (resA ε a') (resB ε b') (resC ε c') then
            (9 / 4 : ℝ) * (wa (resA ε) * wb (resB ε) * wc (resC ε) * wR (resR ε)) else 0) ≠ 0 :=
          hne0
        split_ifs at hne0' with htri
        · have hεa : (H'.induce Ca).IsExactOneColoring (resA ε) :=
            by_contra fun h0 ↦ hne0' (by simp [hwaS _ h0])
          have hεb : (H'.induce Cb).IsExactOneColoring (resB ε) :=
            by_contra fun h0 ↦ hne0' (by simp [hwbS _ h0])
          have hεc : (H'.induce Cc).IsExactOneColoring (resC ε) :=
            by_contra fun h0 ↦ hne0' (by simp [hwcS _ h0])
          have hεR : (H'.induce R).IsExactOneColoring (resR ε) :=
            by_contra fun h0 ↦ hne0' (by simp [hwRS _ h0])
          obtain ⟨ε', hε', hε_a, hε_b, hε_c, hε_R⟩ :=
            glue_four_exactOne hab hbc hac he hu3 hA (resA ε) (resB ε) (resC ε) (resR ε)
              hεa hεb hεc hεR htri
          have heq : ε' = ε := funext fun v ↦ by
            by_cases ha : v.1 ∈ Ca
            · exact hε_a v ha
            · by_cases hb : v.1 ∈ Cb
              · exact hε_b v hb
              · by_cases hc : v.1 ∈ Cc
                · exact hε_c v hc
                · exact hε_R v ⟨v.2, fun h ↦ by rcases h with (h | h) | h <;> contradiction⟩
          exact hnot (heq ▸ hε')
        · exact hne0' rfl
      refine ⟨w, hw0, hwS, ?_, fun v ↦ ?_⟩
      · have htot : ∑ ε : V(H) → Bool, w ε * 1 = ∑ εa, wa εa * 1 :=
          (Fintype.sum_equiv splitEquiv _ (fun p ↦ W p * 1) (fun _ ↦ rfl)).trans (hmA (fun _ ↦ 1))
        exact (by simpa only [mul_one] using (hsum_part hV hwS (fun _ ↦ 1)).trans htot :
          ∑ ε ∈ (H.finite_exactOneColorings hV).toFinset, w ε = ∑ εa, wa εa).trans hwa1'
      · rw [hsum_part hV hwS]
        by_cases hva : v.1 ∈ Ca
        · exact ((Fintype.sum_equiv splitEquiv _
              (fun p ↦ W p * (if p.1 ⟨v.1, v.2, hva⟩ then (1 : ℝ) else 0)) (fun _ ↦ rfl)).trans
            (hmA (fun εa ↦ if εa ⟨v.1, v.2, hva⟩ then (1 : ℝ) else 0))).trans
            (hwa3' ⟨v.1, v.2, hva⟩)
        · by_cases hvb : v.1 ∈ Cb
          · exact ((Fintype.sum_equiv splitEquiv _
                (fun p ↦ W p * (if p.2.1 ⟨v.1, v.2, hvb⟩ then (1 : ℝ) else 0)) (fun _ ↦ rfl)).trans
              (hmB (fun εb ↦ if εb ⟨v.1, v.2, hvb⟩ then (1 : ℝ) else 0))).trans
              (hwb3' ⟨v.1, v.2, hvb⟩)
          · by_cases hvc : v.1 ∈ Cc
            · exact ((Fintype.sum_equiv splitEquiv _
                  (fun p ↦ W p * (if p.2.2.1 ⟨v.1, v.2, hvc⟩ then (1 : ℝ) else 0))
                  (fun _ ↦ rfl)).trans
                (hmC (fun εc ↦ if εc ⟨v.1, v.2, hvc⟩ then (1 : ℝ) else 0))).trans
                (hwc3' ⟨v.1, v.2, hvc⟩)
            · have hvR : v.1 ∈ R := ⟨v.2, fun h ↦ by rcases h with (h | h) | h <;> contradiction⟩
              exact ((Fintype.sum_equiv splitEquiv _
                  (fun p ↦ W p * (if p.2.2.2 ⟨v.1, v.2, hvR⟩ then (1 : ℝ) else 0))
                  (fun _ ↦ rfl)).trans
                (hmR (fun εR ↦ if εR ⟨v.1, v.2, hvR⟩ then (1 : ℝ) else 0))).trans
                (hwR3' ⟨v.1, v.2, hvR⟩)

/-- **Uniform `1 / 3`-marginal distribution on exact-one colorings of `3`-uniform hyperforests.**
For every finite `3`-uniform Berge-acyclic hypergraph `H`, there exists a probability distribution
`w` supported on `H.exactOneColorings` under which every vertex `v : V(H)` receives `true` with
probability `1 / 3`. -/
theorem exists_exactOneColoring_prob_marginal_third {H : Hypergraph V} (hV : V(H).Finite)
    (hu3 : H.IsUniform 3) (hA : H.IsAcyclic) :
    ∃ w : (V(H) → Bool) → ℝ,
      (∀ ε, 0 ≤ w ε) ∧
      (∀ ε, ε ∉ H.exactOneColorings → w ε = 0) ∧
      (∑ ε ∈ (H.finite_exactOneColorings hV).toFinset, w ε = 1) ∧
      ∀ v : V(H),
        ∑ ε ∈ (H.finite_exactOneColorings hV).toFinset,
          w ε * (if ε v then (1 : ℝ) else 0) = 1 / 3 :=
  exists_exactOneColoring_prob_aux E(H).ncard H hV hu3 hA rfl

end ExactOneColorings

section NonVacuityWitnesses

/-- `[Nontrivial]` separation witnesses for `IsExactOneColoring` on `Fin 3`: the single-edge
`3`-uniform hypergraph on `Fin 3` is Berge acyclic (`egirth = ⊤`), admits an exact-one coloring,
and admits a coloring that is not exact-one. -/
theorem exists_exactOneColoring_witnesses :
    ∃ H : Hypergraph (Fin 3), H.IsUniform 3 ∧ H.egirth = ⊤ ∧
      (∃ ε, H.IsExactOneColoring ε) ∧ (∃ ε, ¬ H.IsExactOneColoring ε) := by
  let H3 : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H3, ?_, ?_, ?_, ?_⟩
  · rintro e rfl
    exact ⟨Set.toFinite _, by simp⟩
  · rw [egirth_eq_top_iff_isAcyclic]
    intro u w hw
    have hle : w.edges.length ≤ 1 := by
      calc w.edges.length
          = w.edges.toFinset.card := (List.toFinset_card_of_nodup hw.2.2).symm
        _ ≤ ({Set.univ} : Finset (Set (Fin 3))).card := Finset.card_le_card fun e he ↦ by
            have hmem : e ∈ E(H3) := w.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp he)
            simpa [H3] using hmem
        _ = 1 := by simp
    rw [Walk.length_edges] at hle
    have := hw.1
    omega
  · refine ⟨fun v ↦ v.1 == 0, ?_⟩
    rintro e rfl
    refine ⟨⟨0, Set.mem_univ 0⟩, ⟨Set.mem_univ 0, by decide⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
    apply Subtype.ext
    simpa using hy
  · refine ⟨fun _ ↦ false, fun h ↦ ?_⟩
    obtain ⟨v, ⟨_, hv⟩, _⟩ := h Set.univ rfl
    simp at hv

end NonVacuityWitnesses

end Hypergraph
