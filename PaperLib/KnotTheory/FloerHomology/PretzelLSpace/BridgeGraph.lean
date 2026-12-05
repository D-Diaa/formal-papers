module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Pretzel Bridge Connectivity and Canonical Opposite-Pair Reduction

This module formalizes the combinatorial bridge-graph connectivity and twist-pair reduction theory
of Montesinos pretzel link parameter lists:

1. **Pretzel bridge connectivity**: `PaperLib.KnotTheory.IsSingleComponentPretzel`, the planar
   bridge graph `PaperLib.KnotTheory.pretzelBridgeGraph` on `Bool × Fin p.length`, and the
   connectivity characterization `PaperLib.KnotTheory.pretzelBridgeGraph_connected_iff`.
2. **Canonical opposite-pair reduction**: `PaperLib.KnotTheory.pretzelPairReduce` together with
   its exact multiplicity formula, permutation invariance, `[q, -q]`-cancellation, negation
   equivariance, absence of nonzero opposite pairs, and idempotence.

## Main definitions

- `PaperLib.KnotTheory.IsSingleComponentPretzel`: single-component pretzel parity condition on
  `List ℤ`.
- `PaperLib.KnotTheory.pretzelBridgeGraph`: planar bridge incidence graph on
  `Bool × Fin p.length`.
- `PaperLib.KnotTheory.pretzelPairReduce`: canonical opposite-pair twist reduction on `List ℤ`.

## Main results

- `PaperLib.KnotTheory.pretzelBridgeGraph_connected_iff`: connectivity characterization of the
  pretzel bridge graph.
- `PaperLib.KnotTheory.count_pretzelPairReduce`,
  `PaperLib.KnotTheory.pretzelPairReduce_eq_of_perm`,
  `PaperLib.KnotTheory.pretzelPairReduce_append_pair`,
  `PaperLib.KnotTheory.pretzelPairReduce_map_neg`,
  `PaperLib.KnotTheory.not_mem_and_neg_mem_pretzelPairReduce`,
  `PaperLib.KnotTheory.pretzelPairReduce_idem`: multiplicity formula, permutation invariance,
  cancellation, negation equivariance, reducedness, and idempotence.

## References

- A. Kawauchi, *A Survey of Knot Theory*, Birkhäuser, 1996, doi:10.1007/978-3-0348-9227-8.
- T. Lidman and A. H. Moore, *Pretzel knots with L-space surgeries*, Michigan Math. J., 2016,
  doi:10.1307/mmj/1457101813.
- G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter, 2003, doi:10.1515/9783110198034,
  ISBN 3-11-017005-1.

## Tags

knot theory, pretzel knots, bridge graph, opposite-pair reduction
-/

public section

namespace PaperLib.KnotTheory

/-! ### 1. Pretzel Bridge Graph and Single-Component Parity -/

/-- Single-component pretzel parity condition on `p : List ℤ`: either `p` has a unique even entry,
or `p` has odd length and every entry is odd. -/
@[expose] def IsSingleComponentPretzel (p : List ℤ) : Prop :=
  p.countP (fun x : ℤ ↦ decide (Even x)) = 1 ∨ (Odd p.length ∧ ∀ x ∈ p, Odd x)

/-- Unfolded definition of `PaperLib.KnotTheory.IsSingleComponentPretzel`. -/
theorem isSingleComponentPretzel_def (p : List ℤ) :
    IsSingleComponentPretzel p =
      (p.countP (fun x : ℤ ↦ decide (Even x)) = 1 ∨ (Odd p.length ∧ ∀ x ∈ p, Odd x)) := rfl

/-- Equivalence unfolding `PaperLib.KnotTheory.IsSingleComponentPretzel`. -/
@[grind =] theorem isSingleComponentPretzel_iff (p : List ℤ) :
    IsSingleComponentPretzel p ↔
      p.countP (fun x : ℤ ↦ decide (Even x)) = 1 ∨ (Odd p.length ∧ ∀ x ∈ p, Odd x) := Iff.rfl

/-- Decidability of `PaperLib.KnotTheory.IsSingleComponentPretzel`. -/
instance instDecidableIsSingleComponentPretzel (p : List ℤ) :
    Decidable (IsSingleComponentPretzel p) := inferInstanceAs (Decidable (_ ∨ _))

/-- Positive all-odd witness: `[1, 1, 1]` satisfies `IsSingleComponentPretzel`. -/
theorem isSingleComponentPretzel_one_one_one : IsSingleComponentPretzel [1, 1, 1] := by decide

/-- Positive unique-even witness: `[2, 1, 1]` satisfies `IsSingleComponentPretzel`. -/
theorem isSingleComponentPretzel_two_one_one : IsSingleComponentPretzel [2, 1, 1] := by decide

/-- Negative empty witness: `[]` fails `IsSingleComponentPretzel`. -/
theorem not_isSingleComponentPretzel_nil : ¬ IsSingleComponentPretzel [] := by decide

/-- Negative even-length all-odd witness: `[1, 1]` fails `IsSingleComponentPretzel`. -/
theorem not_isSingleComponentPretzel_one_one : ¬ IsSingleComponentPretzel [1, 1] := by decide

/-- Negative multiple-even witness: `[2, 2]` fails `IsSingleComponentPretzel`. -/
theorem not_isSingleComponentPretzel_two_two : ¬ IsSingleComponentPretzel [2, 2] := by decide

private abbrev nextCol {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private abbrev bridgeStep (p : List ℤ) (u v : Bool × Fin p.length) : Prop :=
  (Even p[u.2.val] ∧ v.1 = !u.1 ∧ v.2 = u.2) ∨
    (Odd p[u.2.val] ∧ v.1 = !u.1 ∧ v.2 = nextCol u.2)

/-- Planar bridge incidence graph `G_br(p)` on `Bool × Fin p.length`, joining `(false, i)` to
`(true, i)` when `Even p[i.val]`, and joining `(false, i)` to `(true, σ i)` and `(true, i)` to
`(false, σ i)` when `Odd p[i.val]` where `σ i = ⟨(i.val + 1) % p.length, ...⟩`. -/
def pretzelBridgeGraph (p : List ℤ) : SimpleGraph (Bool × Fin p.length) :=
  SimpleGraph.fromRel fun u v ↦
    (Even p[u.2.val] ∧ v.1 = !u.1 ∧ v.2 = u.2) ∨
      (Odd p[u.2.val] ∧ v.1 = !u.1 ∧ v.2 = ⟨(u.2.val + 1) % p.length, Nat.mod_lt _ (Fin.pos u.2)⟩)

/-- Unfolded definition of `PaperLib.KnotTheory.pretzelBridgeGraph`. -/
theorem pretzelBridgeGraph_def (p : List ℤ) :
    pretzelBridgeGraph p = SimpleGraph.fromRel fun u v ↦
      (Even p[u.2.val] ∧ v.1 = !u.1 ∧ v.2 = u.2) ∨
        (Odd p[u.2.val] ∧ v.1 = !u.1 ∧
          v.2 = ⟨(u.2.val + 1) % p.length, Nat.mod_lt _ (Fin.pos u.2)⟩) := by
  rw [pretzelBridgeGraph]

private lemma bridgeStep_ne {p : List ℤ} {u v : Bool × Fin p.length}
    (h : bridgeStep p u v) : u ≠ v := by
  rintro rfl; rcases h with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> cases u.1 <;> simp at hb

private lemma pretzelBridgeGraph_adj_step (p : List ℤ) (u v : Bool × Fin p.length) :
    (pretzelBridgeGraph p).Adj u v ↔ bridgeStep p u v ∨ bridgeStep p v u := by
  rw [pretzelBridgeGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim bridgeStep_ne fun h' ↦ (bridgeStep_ne h').symm, h⟩⟩

/-- Adjacency characterization of `PaperLib.KnotTheory.pretzelBridgeGraph`. -/
@[simp, grind =] theorem pretzelBridgeGraph_adj (p : List ℤ) (u v : Bool × Fin p.length) :
    (pretzelBridgeGraph p).Adj u v ↔
      ((Even p[u.2.val] ∧ v.1 = !u.1 ∧ v.2 = u.2) ∨
        (Odd p[u.2.val] ∧ v.1 = !u.1 ∧
          v.2 = ⟨(u.2.val + 1) % p.length, Nat.mod_lt _ (Fin.pos u.2)⟩)) ∨
      ((Even p[v.2.val] ∧ u.1 = !v.1 ∧ u.2 = v.2) ∨
        (Odd p[v.2.val] ∧ u.1 = !v.1 ∧
          u.2 = ⟨(v.2.val + 1) % p.length, Nat.mod_lt _ (Fin.pos v.2)⟩)) :=
  pretzelBridgeGraph_adj_step p u v

private lemma reach_closed {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hclosed : ∀ u v, G.Adj u v → P u → P v) {u v : V} (hr : G.Reachable u v) (hu : P u) : P v := by
  obtain ⟨w⟩ := hr
  induction w with | nil => exact hu | cons hadj _ ih => exact ih (hclosed _ _ hadj hu)

private lemma step_parity_preserve (p : List ℤ) (heven_len : Even p.length)
    (hall_odd : ∀ x ∈ p, Odd x) {u v : Bool × Fin p.length} (hs : bridgeStep p u v) :
    (v.1 = (v.2.val % 2 == 1)) ↔ (u.1 = (u.2.val % 2 == 1)) := by
  rcases hs with ⟨hev, _, _⟩ | ⟨_, hvb, hvi⟩
  · exact absurd hev (Int.not_even_iff_odd.mpr (hall_odd p[u.2.val] (List.getElem_mem _)))
  · obtain ⟨m, hm⟩ := heven_len; have hu_lt := u.2.isLt
    have hmod : ((u.2.val + 1) % p.length) % 2 = (u.2.val + 1) % 2 := by
      by_cases hwrap : u.2.val + 1 < p.length; · rw [Nat.mod_eq_of_lt hwrap]
      rw [show u.2.val + 1 = p.length by omega, Nat.mod_self, hm]; omega
    rw [hvb, hvi]; dsimp [nextCol]; rw [hmod]; cases u.1 <;> simp <;> omega

private lemma step_interval_preserve (p : List ℤ) {r k : Fin p.length}
    (hr : Even p[r.val]) (hk : Even p[k.val]) {u v : Bool × Fin p.length} (hs : bridgeStep p u v) :
    (r.val < u.2.val ∧ u.2.val ≤ k.val) ↔ (r.val < v.2.val ∧ v.2.val ≤ k.val) := by
  rcases hs with ⟨_, _, hvi⟩ | ⟨hodd, _, hvi⟩; · rw [hvi]
  have hur : u.2.val ≠ r.val := fun h ↦ Int.not_even_iff_odd.mpr hodd (by simpa [h] using hr)
  have huk : u.2.val ≠ k.val := fun h ↦ Int.not_even_iff_odd.mpr hodd (by simpa [h] using hk)
  have hu_lt := u.2.isLt; have hk_lt := k.isLt; rw [hvi]; dsimp [nextCol]
  by_cases hwrap : u.2.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt hwrap]; omega
  · rw [show u.2.val + 1 = p.length by omega, Nat.mod_self]; omega

private lemma exists_two_even_of_two_le_countP :
    ∀ p : List ℤ, 2 ≤ p.countP (fun x : ℤ ↦ decide (Even x)) →
      ∃ r k : Fin p.length, r.val < k.val ∧ Even p[r.val] ∧ Even p[k.val]
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.countP_cons] at h
    by_cases hx : Even x
    · simp only [hx, decide_true, ↓reduceIte] at h
      have hxs : 0 < xs.countP (fun y : ℤ ↦ decide (Even y)) := by omega
      obtain ⟨y, hy_mem, hy_ev⟩ := List.countP_pos_iff.mp hxs
      obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hy_mem
      exact ⟨⟨0, by simp⟩, ⟨idx + 1, Nat.succ_lt_succ hidx_lt⟩, Nat.zero_lt_succ idx,
        by simpa using hx, by simpa using of_decide_eq_true hy_ev⟩
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨r, k, hrk, hr, hk⟩ := exists_two_even_of_two_le_countP xs h
      exact ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩,
        Nat.succ_lt_succ hrk, by simpa using hr, by simpa using hk⟩

private lemma exists_unique_even_of_countP_eq_one :
    ∀ p : List ℤ, p.countP (fun x : ℤ ↦ decide (Even x)) = 1 →
      ∃ r : Fin p.length, Even p[r.val] ∧ ∀ i : Fin p.length, i ≠ r → Odd p[i.val]
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.countP_cons] at h
    by_cases hx : Even x
    · simp only [hx, decide_true, ↓reduceIte] at h
      have hxs : xs.countP (fun y : ℤ ↦ decide (Even y)) = 0 := by omega
      refine ⟨⟨0, by simp⟩, by simpa using hx, fun i hi ↦ ?_⟩
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hi)
      have hj_lt : j < xs.length := by have := i.isLt; simp at this; omega
      have hnot_ev := (List.countP_eq_zero.mp hxs) xs[j] (List.getElem_mem hj_lt)
      simpa [hj] using Int.not_even_iff_odd.mp (by simpa using hnot_ev)
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨r, hr_ev, hr_odd⟩ := exists_unique_even_of_countP_eq_one xs h
      refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, by simpa using hr_ev, fun i hi ↦ ?_⟩
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · simpa [hi0] using Int.not_even_iff_odd.mp hx
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi_pos)
        have hj_lt : j < xs.length := by have := i.isLt; simp at this; omega
        have hj_ne : (⟨j, hj_lt⟩ : Fin xs.length) ≠ r := fun heq ↦ hi <| by
          ext; simpa [hj] using congrArg (fun z : Fin xs.length ↦ z.val + 1) heq
        simpa [hj] using hr_odd ⟨j, hj_lt⟩ hj_ne

private lemma reach_unique_even (p : List ℤ) {r : Fin p.length} (hr_ev : Even p[r.val])
    (hr_odd : ∀ i : Fin p.length, i ≠ r → Odd p[i.val]) :
    ∀ k : ℕ, k < p.length → ∀ b : Bool,
      (pretzelBridgeGraph p).Reachable (false, r)
        (b, ⟨(r.val + p.length - k) % p.length, Nat.mod_lt _ r.pos⟩)
  | 0, _, b => by
    have hidx : (⟨(r.val + p.length) % p.length, Nat.mod_lt _ r.pos⟩ : Fin p.length) = r := by
      ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    rw [Nat.sub_zero, hidx]
    cases b; · exact SimpleGraph.Reachable.refl _
    exact SimpleGraph.Adj.reachable ((pretzelBridgeGraph_adj_step p (false, r) (true, r)).mpr
      (Or.inl (Or.inl ⟨hr_ev, rfl, rfl⟩)))
  | k + 1, hk, b => by
    let ik1 : Fin p.length := ⟨(r.val + p.length - (k + 1)) % p.length, Nat.mod_lt _ r.pos⟩
    let ik : Fin p.length := ⟨(r.val + p.length - k) % p.length, Nat.mod_lt _ r.pos⟩
    have hik1_ne : ik1 ≠ r := fun heq ↦ by
      have hval := congrArg Fin.val heq; dsimp [ik1] at hval; have := r.isLt
      by_cases hge : k + 1 ≤ r.val
      · rw [show r.val + p.length - (k + 1) = (r.val - (k + 1)) + p.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hnext : nextCol ik1 = ik := by
      ext; dsimp [nextCol, ik1, ik]; have := r.isLt
      rw [Nat.mod_add_mod, show (r.val + p.length - (k + 1)) + 1 = r.val + p.length - k by omega]
    have hadj : (pretzelBridgeGraph p).Adj (b, ik1) (!b, ik) :=
      (pretzelBridgeGraph_adj_step p _ _).mpr
        (Or.inl (Or.inr ⟨hr_odd ik1 hik1_ne, rfl, hnext.symm⟩))
    exact (reach_unique_even p hr_ev hr_odd k (Nat.lt_of_succ_lt hk) (!b)).trans
      hadj.symm.reachable

private lemma reach_all_odd_step (p : List ℤ) (hn : 0 < p.length) (hall_odd : ∀ x ∈ p, Odd x) :
    ∀ (k : ℕ) (hk : k < p.length) (b : Bool),
      (pretzelBridgeGraph p).Reachable (b, ⟨0, hn⟩) (if k % 2 = 0 then b else !b, ⟨k, hk⟩)
  | 0, _, b => by simp
  | k + 1, hk1, b => by
    have hk : k < p.length := Nat.lt_of_succ_lt hk1
    let bk := if k % 2 = 0 then b else !b
    have hnext : nextCol (⟨k, hk⟩ : Fin p.length) = ⟨k + 1, hk1⟩ := by
      ext; simp [Nat.mod_eq_of_lt hk1]
    have hadj : (pretzelBridgeGraph p).Adj (bk, ⟨k, hk⟩) (!bk, ⟨k + 1, hk1⟩) :=
      (pretzelBridgeGraph_adj_step p _ _).mpr
        (Or.inl (Or.inr ⟨hall_odd p[k] (List.getElem_mem hk), rfl, hnext.symm⟩))
    have hbool : (!bk) = (if (k + 1) % 2 = 0 then b else !b) := by
      dsimp [bk]; by_cases hk0 : k % 2 = 0 <;>
        [simp [hk0, show (k + 1) % 2 = 1 by omega]; simp [hk0, show (k + 1) % 2 = 0 by omega]]
    simpa [hbool] using (reach_all_odd_step p hn hall_odd k hk b).trans hadj.reachable

/-- For every half-twist parameter list `p : List ℤ`, `pretzelBridgeGraph p` is connected if and
only if `p` satisfies `IsSingleComponentPretzel p`. -/
theorem pretzelBridgeGraph_connected_iff (p : List ℤ) :
    (pretzelBridgeGraph p).Connected ↔ IsSingleComponentPretzel p := by
  constructor
  · intro hconn
    obtain ⟨⟨_, i0⟩⟩ := hconn.nonempty; have hn : 0 < p.length := i0.pos
    rcases Nat.lt_trichotomy (p.countP (fun x : ℤ ↦ decide (Even x))) 1 with hc0 | hc1 | hc2
    · have hc_zero : p.countP (fun x : ℤ ↦ decide (Even x)) = 0 := by omega
      have hall_odd : ∀ x ∈ p, Odd x := fun x hx ↦
        Int.not_even_iff_odd.mp (by simpa using (List.countP_eq_zero.mp hc_zero) x hx)
      refine Or.inr ⟨Nat.not_even_iff_odd.mp fun heven_len ↦ ?_, hall_odd⟩
      let P : Bool × Fin p.length → Prop := fun u ↦ u.1 = (u.2.val % 2 == 1)
      have hclosed : ∀ u v, (pretzelBridgeGraph p).Adj u v → P u → P v := fun u v hadj ↦ by
        rcases (pretzelBridgeGraph_adj_step p u v).mp hadj with hs | hs
        · exact (step_parity_preserve p heven_len hall_odd hs).mpr
        · exact (step_parity_preserve p heven_len hall_odd hs).mp
      have hp1 := reach_closed hclosed (hconn (false, ⟨0, hn⟩) (true, ⟨0, hn⟩)) (by simp [P])
      simp [P] at hp1
    · exact Or.inl hc1
    · exfalso
      obtain ⟨r, k, hrk, hr_ev, hk_ev⟩ := exists_two_even_of_two_le_countP p hc2
      let P : Bool × Fin p.length → Prop := fun u ↦ r.val < u.2.val ∧ u.2.val ≤ k.val
      have hclosed : ∀ u v, (pretzelBridgeGraph p).Adj u v → P u → P v := fun u v hadj ↦ by
        rcases (pretzelBridgeGraph_adj_step p u v).mp hadj with hs | hs
        · exact (step_interval_preserve p hr_ev hk_ev hs).mp
        · exact (step_interval_preserve p hr_ev hk_ev hs).mpr
      exact lt_irrefl r.val
        (reach_closed hclosed (hconn (false, k) (false, r)) ⟨hrk, le_rfl⟩).1
  · rintro (hc1 | ⟨⟨m, hm⟩, hall_odd⟩)
    · obtain ⟨r, hr_ev, hr_odd⟩ := exists_unique_even_of_countP_eq_one p hc1
      rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨(false, r), fun ⟨b, i⟩ ↦ ?_⟩
      let k := (r.val + p.length - i.val) % p.length
      have hi_val : (r.val + p.length - k) % p.length = i.val := by
        have hi_lt := i.isLt; have hr_lt := r.isLt
        by_cases hle : i.val ≤ r.val
        · have hk_val : k = r.val - i.val := by
            dsimp [k]; rw [show r.val + p.length - i.val = (r.val - i.val) + p.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hk_val, show r.val + p.length - (r.val - i.val) = i.val + p.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        · rw [show k = r.val + p.length - i.val from Nat.mod_eq_of_lt (by omega),
            show r.val + p.length - (r.val + p.length - i.val) = i.val by omega,
            Nat.mod_eq_of_lt hi_lt]
      have hi_eq : (⟨(r.val + p.length - k) % p.length, Nat.mod_lt _ r.pos⟩ : Fin p.length) = i :=
        Fin.ext hi_val
      simpa [hi_eq] using reach_unique_even p hr_ev hr_odd k (Nat.mod_lt _ r.pos) b
    · have hn : 0 < p.length := by omega
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨(false, ⟨0, hn⟩), fun ⟨b, i⟩ ↦ ?_⟩
      have hreach_last := reach_all_odd_step p hn hall_odd (2 * m) (by omega) false
      simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte] at hreach_last
      have hnext_last : nextCol (⟨2 * m, by omega⟩ : Fin p.length) = ⟨0, hn⟩ := by
        ext; simp [← hm]
      have hadj_wrap : (pretzelBridgeGraph p).Adj (false, ⟨2 * m, by omega⟩) (true, ⟨0, hn⟩) :=
        (pretzelBridgeGraph_adj_step p _ _).mpr
          (Or.inl (Or.inr ⟨hall_odd p[2 * m] (List.getElem_mem _), rfl, hnext_last.symm⟩))
      have h0_true := hreach_last.trans hadj_wrap.reachable
      have hstep_i := reach_all_odd_step p hn hall_odd i.val i.isLt
        (if i.val % 2 = 0 then b else !b)
      have hbi : (if i.val % 2 = 0 then (if i.val % 2 = 0 then b else !b)
          else !(if i.val % 2 = 0 then b else !b)) = b := by split_ifs <;> simp
      have hstep_i' : (pretzelBridgeGraph p).Reachable
          (if i.val % 2 = 0 then b else !b, ⟨0, hn⟩) (b, i) := by simpa [hbi] using hstep_i
      cases h0b : (if i.val % 2 = 0 then b else !b) <;> rw [h0b] at hstep_i' <;>
        [exact hstep_i'; exact h0_true.trans hstep_i']

/-! ### 2. Canonical Opposite-Pair Reduction -/

private def pairReduceBlock (p : List ℤ) (j : ℕ) : List ℤ :=
  List.replicate (p.count ((j : ℤ) + 1) - p.count (-((j : ℤ) + 1))) ((j : ℤ) + 1) ++
    List.replicate (p.count (-((j : ℤ) + 1)) - p.count ((j : ℤ) + 1)) (-((j : ℤ) + 1))

/-- Canonical opposite-pair twist reduction `red(p)` of `p : List ℤ`, concatenating
`p.count 0 % 2` copies of `0` with, for `k = 1, ..., (p.map Int.natAbs).sum`,
`p.count k - p.count (-k)` copies of `k` followed by `p.count (-k) - p.count k` copies of `-k`. -/
@[expose] def pretzelPairReduce (p : List ℤ) : List ℤ :=
  List.replicate (p.count 0 % 2) (0 : ℤ) ++
    (List.range (p.map Int.natAbs).sum).flatMap fun j : ℕ ↦
      List.replicate (p.count ((j : ℤ) + 1) - p.count (-((j : ℤ) + 1))) ((j : ℤ) + 1) ++
        List.replicate (p.count (-((j : ℤ) + 1)) - p.count ((j : ℤ) + 1)) (-((j : ℤ) + 1))

/-- Unfolded definition of `PaperLib.KnotTheory.pretzelPairReduce`. -/
theorem pretzelPairReduce_def (p : List ℤ) :
    pretzelPairReduce p = List.replicate (p.count 0 % 2) (0 : ℤ) ++
      (List.range (p.map Int.natAbs).sum).flatMap fun j : ℕ ↦
        List.replicate (p.count ((j : ℤ) + 1) - p.count (-((j : ℤ) + 1))) ((j : ℤ) + 1) ++
          List.replicate (p.count (-((j : ℤ) + 1)) - p.count ((j : ℤ) + 1)) (-((j : ℤ) + 1)) := rfl

private lemma pretzelPairReduce_eq_blocks (p : List ℤ) :
    pretzelPairReduce p = List.replicate (p.count 0 % 2) (0 : ℤ) ++
      (List.range (p.map Int.natAbs).sum).flatMap (pairReduceBlock p) := rfl

/-- Opposite-pair reduction of the empty list is empty. -/
@[simp, grind =] theorem pretzelPairReduce_nil : pretzelPairReduce [] = [] := rfl

private lemma natAbs_le_sum_map_natAbs :
    ∀ {p : List ℤ} {x : ℤ}, x ∈ p → x.natAbs ≤ (p.map Int.natAbs).sum
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hmem; · omega
    have := natAbs_le_sum_map_natAbs hmem; omega

private lemma count_flatMap_range :
    ∀ (m : ℕ) (f : ℕ → List ℤ) (x : ℤ),
      ((List.range m).flatMap f).count x = ((List.range m).map fun j ↦ (f j).count x).sum
  | 0, _, _ => by simp
  | m + 1, f, x => by
    rw [List.range_succ, List.flatMap_append, List.count_append, count_flatMap_range m f x,
      List.map_append, List.sum_append]; simp

private lemma sum_map_range_eq_single {m i : ℕ} (hi : i < m) (g : ℕ → ℕ)
    (hzero : ∀ j < m, j ≠ i → g j = 0) : ((List.range m).map g).sum = g i := by
  induction m with
  | zero => omega
  | succ m' ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · have h0 : ((List.range i).map g).sum = 0 := List.sum_eq_zero_iff.mpr fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        exact hzero j (Nat.lt_succ_of_lt (List.mem_range.mp hj))
          (Nat.ne_of_lt (List.mem_range.mp hj))
      omega
    · rw [ih hlt fun j hj ↦ hzero j (Nat.lt_succ_of_lt hj),
        hzero m' (Nat.lt_succ_self m') (Nat.ne_of_gt hlt)]; omega

private lemma count_replicate_int_of_ne {n : ℕ} {a x : ℤ} (h : a ≠ x) :
    (List.replicate n a).count x = 0 := by rw [List.count_replicate, beq_false_of_ne h]; rfl

private lemma count_pairReduceBlock_of_ne (p : List ℤ) (j : ℕ) {x : ℤ}
    (h1 : ((j : ℤ) + 1) ≠ x) (h2 : -((j : ℤ) + 1) ≠ x) : (pairReduceBlock p j).count x = 0 := by
  rw [pairReduceBlock, List.count_append, count_replicate_int_of_ne h1,
    count_replicate_int_of_ne h2]

/-- Exact multiplicity formula for `pretzelPairReduce`: `0` appears `p.count 0 % 2` times, and each
nonzero `x : ℤ` appears `p.count x - p.count (-x)` times (with truncating natural subtraction). -/
@[simp, grind =] theorem count_pretzelPairReduce (p : List ℤ) (x : ℤ) :
    (pretzelPairReduce p).count x =
      if x = 0 then p.count 0 % 2 else p.count x - p.count (-x) := by
  rw [pretzelPairReduce_eq_blocks, List.count_append, count_flatMap_range]
  split_ifs with hx0
  · subst hx0
    have h0 : ((List.range (p.map Int.natAbs).sum).map fun j ↦
        (pairReduceBlock p j).count 0).sum = 0 := List.sum_eq_zero_iff.mpr fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact count_pairReduceBlock_of_ne p j (by omega) (by omega)
    rw [h0, add_zero, List.count_replicate_self]
  · rw [count_replicate_int_of_ne (Ne.symm hx0), zero_add]
    by_cases hle : x.natAbs ≤ (p.map Int.natAbs).sum
    · have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
      let i := x.natAbs - 1
      rw [sum_map_range_eq_single (show i < (p.map Int.natAbs).sum by omega)]
      · rw [pairReduceBlock, show ((i : ℤ) + 1) = (x.natAbs : ℤ) by omega, List.count_append]
        rcases Int.natAbs_eq x with hx_pos | hx_neg
        · rw [← hx_pos, List.count_replicate_self, count_replicate_int_of_ne (by omega), add_zero]
        · rw [show -((x.natAbs : ℤ)) = x from hx_neg.symm, show (x.natAbs : ℤ) = -x by omega,
            count_replicate_int_of_ne (by omega), List.count_replicate_self, zero_add]
      · intro j _ hjne
        exact count_pairReduceBlock_of_ne p j
          (fun heq ↦ hjne (by have : x.natAbs = j + 1 := by rw [← heq]; omega
                              omega))
          (fun heq ↦ hjne (by have : x.natAbs = j + 1 := by rw [← heq]; omega
                              omega))
    · rw [List.count_eq_zero.mpr fun hm ↦ hle (natAbs_le_sum_map_natAbs hm), Nat.zero_sub]
      refine List.sum_eq_zero_iff.mpr fun y hy ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy; have hj_lt := List.mem_range.mp hj
      exact count_pairReduceBlock_of_ne p j
        (fun heq ↦ by have : x.natAbs = j + 1 := by rw [← heq]; omega
                      omega)
        (fun heq ↦ by have : x.natAbs = j + 1 := by rw [← heq]; omega
                      omega)

private lemma flatMap_range_extend {α : Type*} (f : ℕ → List α) {m M : ℕ} (hle : m ≤ M)
    (hz : ∀ j, m ≤ j → f j = []) : (List.range M).flatMap f = (List.range m).flatMap f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, List.range_succ, List.flatMap_append, ih (Nat.le_add_right m d),
      List.flatMap_singleton, hz (m + d) (Nat.le_add_right m d), List.append_nil]

private lemma pairReduceBlock_eq_nil_of_le (p : List ℤ) (j : ℕ)
    (hj : (p.map Int.natAbs).sum ≤ j) : pairReduceBlock p j = [] := by
  have h1 : ((j : ℤ) + 1) ∉ p := fun hm ↦ by have := natAbs_le_sum_map_natAbs hm; omega
  have h2 : (-((j : ℤ) + 1)) ∉ p := fun hm ↦ by have := natAbs_le_sum_map_natAbs hm; omega
  rw [pairReduceBlock, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]; rfl

private lemma pretzelPairReduce_eq_of_count_eq {p₁ p₂ : List ℤ}
    (hc : ∀ x : ℤ, (pretzelPairReduce p₁).count x = (pretzelPairReduce p₂).count x) :
    pretzelPairReduce p₁ = pretzelPairReduce p₂ := by
  have h0 : p₁.count 0 % 2 = p₂.count 0 % 2 := by simpa using hc 0
  rw [pretzelPairReduce_eq_blocks, pretzelPairReduce_eq_blocks, h0]; congr 1
  rw [← flatMap_range_extend (pairReduceBlock p₁) (le_max_left _ _)
      (pairReduceBlock_eq_nil_of_le p₁),
    ← flatMap_range_extend (pairReduceBlock p₂) (le_max_right _ _)
      (pairReduceBlock_eq_nil_of_le p₂)]
  refine List.flatMap_congr fun j _ ↦ ?_
  have ha := hc ((j : ℤ) + 1); have hb := hc (-((j : ℤ) + 1))
  simp only [count_pretzelPairReduce, show ((j : ℤ) + 1) ≠ 0 by omega,
    show (-((j : ℤ) + 1)) ≠ 0 by omega, ↓reduceIte, neg_neg] at ha hb
  rw [pairReduceBlock, pairReduceBlock, ha, hb]

/-- `pretzelPairReduce` is invariant under arbitrary list permutations. -/
theorem pretzelPairReduce_eq_of_perm {p₁ p₂ : List ℤ} (h : p₁.Perm p₂) :
    pretzelPairReduce p₁ = pretzelPairReduce p₂ :=
  pretzelPairReduce_eq_of_count_eq fun x ↦ by simp [h.count_eq]

/-- Appending an opposite twist pair `[q, -q]` cancels identically under `pretzelPairReduce`. -/
@[simp, grind =] theorem pretzelPairReduce_append_pair (p : List ℤ) (q : ℤ) :
    pretzelPairReduce (p ++ [q, -q]) = pretzelPairReduce p := by
  refine pretzelPairReduce_eq_of_count_eq fun x ↦ ?_
  simp only [count_pretzelPairReduce]
  split_ifs with hx0
  · subst hx0; rw [List.count_append]
    by_cases hq0 : q = 0
    · subst hq0; rw [show ([0, -0] : List ℤ).count 0 = 2 from rfl]; omega
    · rw [List.count_cons, List.count_cons, List.count_nil]
      simp [beq_false_of_ne hq0, beq_false_of_ne (neg_ne_zero.mpr hq0)]
  · rw [List.count_append, List.count_append]
    have hperm : ([q, -q] : List ℤ).Perm [-q, q] := List.Perm.swap (-q) q []
    have hmap : ([-q, q] : List ℤ).count (-x) = ([q, -q] : List ℤ).count x := by
      simpa using List.count_map_of_injective [q, -q] (fun z : ℤ ↦ -z) neg_injective x
    have hsymm := hmap.symm.trans (hperm.symm.count_eq (a := -x)); omega

/-- Elementwise negation commutes with `pretzelPairReduce`. -/
@[simp, grind =] theorem pretzelPairReduce_map_neg (p : List ℤ) :
    pretzelPairReduce (p.map (- ·)) = (pretzelPairReduce p).map (- ·) := by
  have hcount_neg : ∀ (l : List ℤ) (z : ℤ), (l.map (- ·)).count z = l.count (-z) := fun l z ↦ by
    simpa using List.count_map_of_injective l (fun y : ℤ ↦ -y) neg_injective (-z)
  have hsum : ((p.map (- ·)).map Int.natAbs).sum = (p.map Int.natAbs).sum := by
    simp [List.map_map, Function.comp_def]
  rw [pretzelPairReduce_eq_blocks, pretzelPairReduce_eq_blocks, hsum, List.map_append,
    show (p.map (- ·)).count 0 = p.count 0 by simpa using hcount_neg p 0,
    show (List.replicate (p.count 0 % 2) (0 : ℤ)).map (- ·) =
      List.replicate (p.count 0 % 2) (0 : ℤ) by simp]
  congr 1; rw [List.map_flatMap]; refine List.flatMap_congr fun j _ ↦ ?_
  rw [pairReduceBlock, pairReduceBlock, List.map_append, List.map_replicate, List.map_replicate,
    hcount_neg, hcount_neg, neg_neg]
  set a := p.count (-((j : ℤ) + 1)); set b := p.count ((j : ℤ) + 1)
  rcases le_total a b with hab | hba <;>
    [simp [Nat.sub_eq_zero_of_le hab]; simp [Nat.sub_eq_zero_of_le hba]]

/-- For every `p : List ℤ` and nonzero `x : ℤ`, `pretzelPairReduce p` never contains both `x` and
`-x`. -/
theorem not_mem_and_neg_mem_pretzelPairReduce (p : List ℤ) {x : ℤ} (hx : x ≠ 0) :
    ¬ (x ∈ pretzelPairReduce p ∧ -x ∈ pretzelPairReduce p) := by
  rintro ⟨h1, h2⟩
  have c1 := List.count_pos_iff.mpr h1; have c2 := List.count_pos_iff.mpr h2
  simp only [count_pretzelPairReduce, hx, neg_ne_zero.mpr hx, ↓reduceIte, neg_neg] at c1 c2
  omega

/-- `pretzelPairReduce` is idempotent on `List ℤ`. -/
@[simp, grind =] theorem pretzelPairReduce_idem (p : List ℤ) :
    pretzelPairReduce (pretzelPairReduce p) = pretzelPairReduce p := by
  refine pretzelPairReduce_eq_of_count_eq fun x ↦ ?_
  by_cases hx0 : x = 0; · subst hx0; simp
  simp only [count_pretzelPairReduce, hx0, neg_ne_zero.mpr hx0, ↓reduceIte, neg_neg]; omega

end PaperLib.KnotTheory
