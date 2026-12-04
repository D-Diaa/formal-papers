module

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Induced-Cycle Length Bound for Incomparability Graphs of Preorders

This module defines the incomparability simple graph `SimpleGraph.incomparabilityGraph r` of a
binary relation `r : V → V → Prop` and establishes the sharp upper bound `≤ 4` on the lengths of
induced and chordless cycles whenever `r` is reflexive and transitive (a preorder):

1. **Incomparability graphs (`SimpleGraph.incomparabilityGraph`)**: connects distinct vertices
   `u ≠ v` satisfying `¬ r u v ∧ ¬ r v u`, with `_def`, `@[simp, grind =]` adjacency
   characterization, decidable adjacency, and simplification under reflexivity.
2. **General induced-cycle bound (`SimpleGraph.not_hasInducedCycle_incomparabilityGraph_of_five_le`,
   `SimpleGraph.eq_three_or_four_of_hasInducedCycle_incomparabilityGraph`)**: no incomparability
   graph of a reflexive-transitive relation contains an induced cycle `cycleGraph m` for `m ≥ 5`;
   every induced cycle of length `m ≥ 3` has `m = 3` or `m = 4`.
3. **Walk chordless-cycle bound
   (`SimpleGraph.length_eq_three_or_four_of_isCycle_isChordless_incomparabilityGraph`)**: every
   chordless simple cycle `c` in `incomparabilityGraph r` satisfies `c.length = 3 ∨ c.length = 4`.
4. **Preorder specializations and concrete `Fin 4` / `Fin 5` witnesses**: `[Preorder V]`
   corollaries for `(· ≤ ·)`, an explicit reflexive-transitive relation on `Fin 4` whose
   incomparability graph is isomorphic to `cycleGraph 4` (attaining `HasInducedCycle 4`), and
   nonexistence of any reflexive-transitive relation on `Fin 5` whose incomparability graph is
   isomorphic to `cycleGraph 5`.

## Main declarations

* `SimpleGraph.incomparabilityGraph`, `SimpleGraph.instDecidableRelIncomparabilityGraph`,
  `SimpleGraph.incomparabilityGraph_def`, `SimpleGraph.incomparabilityGraph_adj`,
  `SimpleGraph.incomparabilityGraph_adj_iff_of_refl`.
* `SimpleGraph.not_hasInducedCycle_incomparabilityGraph_of_five_le`,
  `SimpleGraph.eq_three_or_four_of_hasInducedCycle_incomparabilityGraph`.
* `SimpleGraph.HasInducedCycle.of_isCycle_isChordless`,
  `SimpleGraph.length_eq_three_or_four_of_isCycle_isChordless_incomparabilityGraph`.
* `SimpleGraph.not_hasInducedCycle_incomparabilityGraph_le_of_five_le`,
  `SimpleGraph.eq_three_or_four_of_hasInducedCycle_incomparabilityGraph_le`,
  `SimpleGraph.length_eq_three_or_four_of_isCycle_isChordless_incomparabilityGraph_le`.
* `SimpleGraph.exists_iso_incomparabilityGraph_cycleGraph_four`,
  `SimpleGraph.not_exists_iso_incomparabilityGraph_cycleGraph_five`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Incomparability Graphs of Binary Relations -/

/-- The **incomparability graph** of a binary relation `r : V → V → Prop`: distinct vertices
`u ≠ v` are adjacent if and only if neither `r u v` nor `r v u` holds. -/
def incomparabilityGraph {V : Type*} (r : V → V → Prop) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ r u v ∧ ¬ r v u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.incomparabilityGraph`. -/
instance instDecidableRelIncomparabilityGraph {V : Type*} (r : V → V → Prop)
    [DecidableEq V] [DecidableRel r] : DecidableRel (incomparabilityGraph r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ r u v ∧ ¬ r v u))

/-- Definitional expansion of `SimpleGraph.incomparabilityGraph`. -/
lemma incomparabilityGraph_def {V : Type*} (r : V → V → Prop) :
    incomparabilityGraph r =
      { Adj := fun u v ↦ u ≠ v ∧ ¬ r u v ∧ ¬ r v u
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.incomparabilityGraph`. -/
@[simp, grind =]
theorem incomparabilityGraph_adj {V : Type*} {r : V → V → Prop} {u v : V} :
    (incomparabilityGraph r).Adj u v ↔ u ≠ v ∧ ¬ r u v ∧ ¬ r v u :=
  Iff.rfl

/-- When `r` is reflexive, two vertices are adjacent in `incomparabilityGraph r` if and only if
neither `r u v` nor `r v u` holds. -/
theorem incomparabilityGraph_adj_iff_of_refl {V : Type*} {r : V → V → Prop}
    (hr : ∀ x, r x x) {u v : V} :
    (incomparabilityGraph r).Adj u v ↔ ¬ r u v ∧ ¬ r v u :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun huv ↦ h.1 (huv ▸ hr u), h.1, h.2⟩⟩

/-! ### 2. Induced-Cycle Length Bound for Preorders -/

private def cycleGraphReflectTwo (n : ℕ) : cycleGraph (n + 3) ≃g cycleGraph (n + 3) where
  toFun i := 2 - i
  invFun i := 2 - i
  left_inv i := sub_sub_cancel _ i
  right_inv i := sub_sub_cancel _ i
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, cycleGraph_adj, sub_sub_sub_cancel_left, or_comm]

private lemma cycleGraph_adj_succ_of_lt {m k : ℕ} (hk : k + 1 < m) :
    (cycleGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  rw [cycleGraph_adj']
  right
  rw [Fin.sub_val_of_le (show (⟨k, by omega⟩ : Fin m) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k)]
  simp

private lemma cycleGraph_adj_zero_sub_one {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  rw [cycleGraph_adj']
  left
  rw [Fin.coe_sub_iff_lt.mpr (show (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ from by
    simp [Fin.lt_def]; omega)]
  simp only
  omega

private lemma not_cycleGraph_adj_of_bounds {m a b : ℕ} (ha : a < m) (hb : b < m)
    (hlo : a + 2 ≤ b) (hhi : b ≤ a + (m - 2)) :
    ¬ (cycleGraph m).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro hadj
  rw [cycleGraph_adj'] at hadj
  rcases hadj with h | h
  · rw [Fin.coe_sub_iff_lt.mpr (show (⟨a, ha⟩ : Fin m) < ⟨b, hb⟩ from by
      simp [Fin.lt_def]; omega)] at h
    dsimp only at h
    omega
  · rw [Fin.sub_val_of_le (show (⟨a, ha⟩ : Fin m) ≤ ⟨b, hb⟩ from by
      simp [Fin.le_def]; omega)] at h
    dsimp only at h
    omega

private lemma rel_or_rel_of_not_adj {V : Type*} {r : V → V → Prop}
    (hrefl : ∀ x, r x x) {m : ℕ} (f : cycleGraph m ↪g incomparabilityGraph r)
    {u v : Fin m} (hnadj : ¬ (cycleGraph m).Adj u v) :
    r (f u) (f v) ∨ r (f v) (f u) := by
  have h1 : ¬ (incomparabilityGraph r).Adj (f u) (f v) := fun h ↦ hnadj (f.map_adj_iff.mp h)
  rw [incomparabilityGraph_adj_iff_of_refl hrefl] at h1
  tauto

private lemma not_rel_of_adj {V : Type*} {r : V → V → Prop}
    (hrefl : ∀ x, r x x) {m : ℕ} (f : cycleGraph m ↪g incomparabilityGraph r)
    {u v : Fin m} (hadj : (cycleGraph m).Adj u v) :
    ¬ r (f u) (f v) := by
  have h1 : (incomparabilityGraph r).Adj (f u) (f v) := f.map_adj_iff.mpr hadj
  exact ((incomparabilityGraph_adj_iff_of_refl hrefl).mp h1).1

private lemma rel_succ_of_rel {V : Type*} {r : V → V → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    {m : ℕ} (f : cycleGraph m ↪g incomparabilityGraph r)
    {i k : ℕ} (hi : i < m) (hk : k < m) (hk1 : k + 1 < m)
    (hrik : r (f ⟨i, hi⟩) (f ⟨k, hk⟩))
    (hnadj : ¬ (cycleGraph m).Adj ⟨i, hi⟩ ⟨k + 1, hk1⟩) :
    r (f ⟨i, hi⟩) (f ⟨k + 1, hk1⟩) := by
  rcases rel_or_rel_of_not_adj hrefl f hnadj with h | h
  · exact h
  · exfalso
    have hrk1k : r (f ⟨k + 1, hk1⟩) (f ⟨k, hk⟩) := htrans h hrik
    exact not_rel_of_adj hrefl f (cycleGraph_adj_succ_of_lt hk1).symm hrk1k

private lemma not_embedding_cycleGraph_of_rel_zero_two {V : Type*} {r : V → V → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    {m : ℕ} (hm : 5 ≤ m) (f : cycleGraph m ↪g incomparabilityGraph r)
    (h02 : r (f ⟨0, by omega⟩) (f ⟨2, by omega⟩)) :
    False := by
  have h0k : ∀ k : ℕ, 2 ≤ k → k ≤ m - 2 → ∀ hk : k < m,
      r (f ⟨0, by omega⟩) (f ⟨k, hk⟩) := by
    intro k hk2 hkm2
    induction k, hk2 using Nat.le_induction with
    | base => intro _; exact h02
    | succ k hk2 ih =>
      intro hk1
      exact rel_succ_of_rel hrefl htrans f (by omega) (by omega) hk1
        (ih (by omega) (by omega))
        (not_cycleGraph_adj_of_bounds (by omega) hk1 (by omega) (by omega))
  have h03 : r (f ⟨0, by omega⟩) (f ⟨3, by omega⟩) :=
    h0k 3 (by omega) (by omega) (by omega)
  have h13 : r (f ⟨1, by omega⟩) (f ⟨3, by omega⟩) := by
    have hn13 : ¬ (cycleGraph m).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ :=
      not_cycleGraph_adj_of_bounds (by omega) (by omega) (by omega) (by omega)
    rcases rel_or_rel_of_not_adj hrefl f hn13 with h | h
    · exact h
    · exfalso
      exact not_rel_of_adj hrefl f (cycleGraph_adj_succ_of_lt (by omega)) (htrans h03 h)
  have h1k : ∀ k : ℕ, 3 ≤ k → k ≤ m - 1 → ∀ hk : k < m,
      r (f ⟨1, by omega⟩) (f ⟨k, hk⟩) := by
    intro k hk3 hkm1
    induction k, hk3 using Nat.le_induction with
    | base => intro _; exact h13
    | succ k hk3 ih =>
      intro hk1
      exact rel_succ_of_rel hrefl htrans f (by omega) (by omega) hk1
        (ih (by omega) (by omega))
        (not_cycleGraph_adj_of_bounds (by omega) hk1 (by omega) (by omega))
  have h1last : r (f ⟨1, by omega⟩) (f ⟨m - 1, by omega⟩) :=
    h1k (m - 1) (by omega) (by omega) (by omega)
  have hn2last : ¬ (cycleGraph m).Adj ⟨2, by omega⟩ ⟨m - 1, by omega⟩ :=
    not_cycleGraph_adj_of_bounds (by omega) (by omega) (by omega) (by omega)
  rcases rel_or_rel_of_not_adj hrefl f hn2last with h | h
  · exact not_rel_of_adj hrefl f (cycleGraph_adj_zero_sub_one (by omega)) (htrans h02 h)
  · exact not_rel_of_adj hrefl f (cycleGraph_adj_succ_of_lt (by omega)) (htrans h1last h)

/-- For any reflexive and transitive relation `r : V → V → Prop` and any `m ≥ 5`, the
incomparability graph `incomparabilityGraph r` contains no induced `m`-cycle. -/
theorem not_hasInducedCycle_incomparabilityGraph_of_five_le {V : Type*} {r : V → V → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    {m : ℕ} (hm : 5 ≤ m) :
    ¬ (incomparabilityGraph r).HasInducedCycle m := by
  intro hcyc
  rw [hasInducedCycle_iff] at hcyc
  obtain ⟨f⟩ := hcyc
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hn02 : ¬ (cycleGraph (n + 3)).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
    not_cycleGraph_adj_of_bounds (by omega) (by omega) (by omega) (by omega)
  rcases rel_or_rel_of_not_adj hrefl f hn02 with h02 | h20
  · exact not_embedding_cycleGraph_of_rel_zero_two hrefl htrans hm f h02
  · let f' : cycleGraph (n + 3) ↪g incomparabilityGraph r :=
      f.comp (cycleGraphReflectTwo n).toEmbedding
    have h02' : r (f' ⟨0, by omega⟩) (f' ⟨2, by omega⟩) := by
      have h2 : (⟨2, by omega⟩ : Fin (n + 3)) = 2 := by
        ext; simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
      have hz : (cycleGraphReflectTwo n) ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
        change 2 - (0 : Fin (n + 3)) = ⟨2, by omega⟩
        rw [sub_zero, h2]
      have ht : (cycleGraphReflectTwo n) ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
        change 2 - ⟨2, by omega⟩ = (0 : Fin (n + 3))
        rw [h2, sub_self]
      change r (f ((cycleGraphReflectTwo n) ⟨0, by omega⟩))
        (f ((cycleGraphReflectTwo n) ⟨2, by omega⟩))
      rw [hz, ht]
      exact h20
    exact not_embedding_cycleGraph_of_rel_zero_two hrefl htrans hm f' h02'

/-- For any reflexive and transitive relation `r : V → V → Prop`, every induced cycle of length
`m ≥ 3` in `incomparabilityGraph r` has length `3` or `4`. -/
theorem eq_three_or_four_of_hasInducedCycle_incomparabilityGraph {V : Type*} {r : V → V → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    {m : ℕ} (hm : 3 ≤ m) (hcyc : (incomparabilityGraph r).HasInducedCycle m) :
    m = 3 ∨ m = 4 := by
  rcases lt_or_ge m 5 with hlt | hge
  · omega
  · exact (not_hasInducedCycle_incomparabilityGraph_of_five_le hrefl htrans hge hcyc).elim

/-! ### 3. Chordless Simple Cycles in Incomparability Graphs -/

private def cycleGraphEmbeddingOfIsChordless {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) :
    cycleGraph c.length ↪g G where
  toFun i := c.getVert i.val
  inj' _ _ hij := Fin.ext <| hc.getVert_injOn' (by simp; omega) (by simp; omega) hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) :
        G.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val := hc.getVert_injOn' (by simp) (by simp; omega)
          (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
        omega
      · have hb1 : a.val + 1 = b.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]
        omega
    exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

/-- Any chordless simple cycle `c` in `G` witnesses an induced cycle of length `c.length`. -/
theorem HasInducedCycle.of_isCycle_isChordless {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) :
    G.HasInducedCycle c.length :=
  (hasInducedCycle_iff G c.length).mpr ⟨cycleGraphEmbeddingOfIsChordless hc hcl⟩

/-- For any reflexive and transitive relation `r : V → V → Prop`, every chordless simple cycle
`c` in `incomparabilityGraph r` has length `3` or `4`. -/
theorem length_eq_three_or_four_of_isCycle_isChordless_incomparabilityGraph
    {V : Type*} {r : V → V → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    {u : V} {c : (incomparabilityGraph r).Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) :
    c.length = 3 ∨ c.length = 4 :=
  eq_three_or_four_of_hasInducedCycle_incomparabilityGraph hrefl htrans hc.three_le_length
    (HasInducedCycle.of_isCycle_isChordless hc hcl)

/-! ### 4. Preorder Specializations and Concrete Witnesses on `Fin 4` and `Fin 5` -/

/-- For any `[Preorder V]` and `m ≥ 5`, `incomparabilityGraph (· ≤ · : V → V → Prop)` contains
no induced `m`-cycle. -/
theorem not_hasInducedCycle_incomparabilityGraph_le_of_five_le {V : Type*} [Preorder V]
    {m : ℕ} (hm : 5 ≤ m) :
    ¬ (incomparabilityGraph (· ≤ · : V → V → Prop)).HasInducedCycle m :=
  not_hasInducedCycle_incomparabilityGraph_of_five_le le_refl (fun _ _ _ ↦ le_trans) hm

/-- For any `[Preorder V]`, every induced cycle of length `m ≥ 3` in
`incomparabilityGraph (· ≤ · : V → V → Prop)` has length `3` or `4`. -/
theorem eq_three_or_four_of_hasInducedCycle_incomparabilityGraph_le {V : Type*} [Preorder V]
    {m : ℕ} (hm : 3 ≤ m)
    (hcyc : (incomparabilityGraph (· ≤ · : V → V → Prop)).HasInducedCycle m) :
    m = 3 ∨ m = 4 :=
  eq_three_or_four_of_hasInducedCycle_incomparabilityGraph le_refl (fun _ _ _ ↦ le_trans) hm hcyc

/-- For any `[Preorder V]`, every chordless simple cycle `c` in
`incomparabilityGraph (· ≤ · : V → V → Prop)` has length `3` or `4`. -/
theorem length_eq_three_or_four_of_isCycle_isChordless_incomparabilityGraph_le
    {V : Type*} [Preorder V] {u : V}
    {c : (incomparabilityGraph (· ≤ · : V → V → Prop)).Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) :
    c.length = 3 ∨ c.length = 4 :=
  length_eq_three_or_four_of_isCycle_isChordless_incomparabilityGraph
    le_refl (fun _ _ _ ↦ le_trans) hc hcl

/-- Concrete `[Nontrivial]` witness on `Fin 4`: there exists a reflexive-transitive relation `r`
on `Fin 4` whose incomparability graph is isomorphic to `cycleGraph 4` and hence has an induced
`4`-cycle. -/
theorem exists_iso_incomparabilityGraph_cycleGraph_four :
    ∃ r : Fin 4 → Fin 4 → Prop,
      Nontrivial (Fin 4) ∧ (∀ x, r x x) ∧ (∀ ⦃x y z⦄, r x y → r y z → r x z) ∧
        Nonempty (cycleGraph 4 ≃g incomparabilityGraph r) ∧
        (incomparabilityGraph r).HasInducedCycle 4 := by
  let r : Fin 4 → Fin 4 → Prop := fun x y ↦ x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)
  have hrefl : ∀ x, r x x := fun _ ↦ Or.inl rfl
  have htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z := by
    intro x y z
    exact (show ∀ a b c : Fin 4, r a b → r b c → r a c by decide) x y z
  have hadj : ∀ u v : Fin 4, (cycleGraph 4).Adj u v ↔ (incomparabilityGraph r).Adj u v := by
    decide
  let hiso : cycleGraph 4 ≃g incomparabilityGraph r :=
    { toEquiv := Equiv.refl (Fin 4)
      map_rel_iff' := fun {u v} ↦ (hadj u v).symm }
  exact ⟨r, inferInstance, hrefl, htrans, ⟨hiso⟩,
    (hasInducedCycle_iff (incomparabilityGraph r) 4).mpr ⟨hiso.toEmbedding⟩⟩

/-- Concrete `[Nontrivial]` negative witness on `Fin 5`: no reflexive-transitive relation `r` on
`Fin 5` has an incomparability graph isomorphic to `cycleGraph 5`. -/
theorem not_exists_iso_incomparabilityGraph_cycleGraph_five :
    ¬ ∃ r : Fin 5 → Fin 5 → Prop,
      (∀ x, r x x) ∧ (∀ ⦃x y z⦄, r x y → r y z → r x z) ∧
        Nonempty (cycleGraph 5 ≃g incomparabilityGraph r) := by
  rintro ⟨r, hrefl, htrans, ⟨e⟩⟩
  exact not_hasInducedCycle_incomparabilityGraph_of_five_le hrefl htrans (by omega)
    ((hasInducedCycle_iff (incomparabilityGraph r) 5).mpr ⟨e.toEmbedding⟩)

end SimpleGraph
