module

public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# General Interval-Separable Bellman Dynamic Programming

Foundational theory for interval-separable Bellman dynamic programming over integer compositions
`Composition N` in an ordered commutative additive monoid `R`:

* **Interval-separable composition cost**: `PaperLib.Optimization.LotSizing.intervalCompCost`
  assigns to `c : Composition N` the block sum `∑ r : Fin c.length, blockCost (c.sizeUpTo r)
  (c.sizeUpTo (r + 1))`, with boundary formulas (`intervalCompCost_zero`,
  `intervalCompCost_single`), cast and last-block append operations (`castComp`, `appendLast`,
  `intervalCompCost_appendLast`), a canonical last-block splitting decomposition
  (`exists_appendLast_of_pos`), and `AddMonoidHom` naturality (`intervalCompCost_map`).
* **Memoized `O(N^2)` dynamic program**: `PaperLib.Optimization.LotSizing.dpTable` (computed via
  the reversed prefix table `dpTableRev` and backward scan `dpBestScan`), scalar optimum
  `dpMinCost`, optimal predecessor `dpPred`, and constructive composition recovery `dpOptComp`,
  proving Bellman optimality (`dpMinCost_le_add`, `dpMinCost_pred_eq`,
  `dpMinCost_le_intervalCompCost`, `intervalCompCost_dpOptComp`, `isMin_dpOptComp`,
  `dpMinCost_eq_inf'`) and preservation under monotone / strictly monotone `AddMonoidHom`s
  (`dpMinCost_map`).
* **Strict uniqueness certificate**: computable certificate
  `PaperLib.Optimization.LotSizing.HasUniqueDPChain` (with `Decidable` instance
  `instDecidableHasUniqueDPChain`) guaranteeing strict global uniqueness of `dpOptComp` in any
  linearly ordered cancellative additive monoid (`lt_intervalCompCost_of_ne_of_hasUniqueDPChain`,
  `intervalCompCost_eq_dpMinCost_iff_of_hasUniqueDPChain`).
* **Non-vacuity and sharpness witnesses**: concrete 3-period non-linear interval-cost instances on
  `ℚ` (satisfying `HasUniqueDPChain`) and `ℕ` (admitting two distinct tied minimizers and refuting
  `HasUniqueDPChain`), verified internally as `private` declarations.

## Main definitions

* `PaperLib.Optimization.LotSizing.intervalCompCost`, `PaperLib.Optimization.LotSizing.castComp`,
  `PaperLib.Optimization.LotSizing.appendLast`.
* `PaperLib.Optimization.LotSizing.dpBestScan`, `PaperLib.Optimization.LotSizing.dpTableRev`,
  `PaperLib.Optimization.LotSizing.dpTable`, `PaperLib.Optimization.LotSizing.dpMinCost`,
  `PaperLib.Optimization.LotSizing.dpPred`, `PaperLib.Optimization.LotSizing.dpBacktrackFuel`,
  `PaperLib.Optimization.LotSizing.dpOptComp`.
* `PaperLib.Optimization.LotSizing.HasUniqueDPChain`,
  `PaperLib.Optimization.LotSizing.instDecidableHasUniqueDPChain`.

## Main results

* `PaperLib.Optimization.LotSizing.intervalCompCost_def`,
  `PaperLib.Optimization.LotSizing.intervalCompCost_zero`,
  `PaperLib.Optimization.LotSizing.intervalCompCost_single`,
  `PaperLib.Optimization.LotSizing.castComp_rfl`,
  `PaperLib.Optimization.LotSizing.intervalCompCost_castComp`,
  `PaperLib.Optimization.LotSizing.intervalCompCost_appendLast`,
  `PaperLib.Optimization.LotSizing.exists_appendLast_of_pos`,
  `PaperLib.Optimization.LotSizing.intervalCompCost_map`.
* `PaperLib.Optimization.LotSizing.dpMinCost_zero`,
  `PaperLib.Optimization.LotSizing.dpMinCost_le_add`, `PaperLib.Optimization.LotSizing.dpPred_lt`,
  `PaperLib.Optimization.LotSizing.dpMinCost_pred_eq`,
  `PaperLib.Optimization.LotSizing.dpMinCost_le_intervalCompCost`,
  `PaperLib.Optimization.LotSizing.intervalCompCost_dpOptComp`,
  `PaperLib.Optimization.LotSizing.isMin_dpOptComp`,
  `PaperLib.Optimization.LotSizing.dpMinCost_eq_inf'`,
  `PaperLib.Optimization.LotSizing.dpMinCost_map`.
* `PaperLib.Optimization.LotSizing.lt_intervalCompCost_of_ne_of_hasUniqueDPChain`,
  `PaperLib.Optimization.LotSizing.intervalCompCost_eq_dpMinCost_iff_of_hasUniqueDPChain`.

## References

* Y. Pochet and L. A. Wolsey, *Production Planning by Mixed Integer Programming*, Springer, 2006,
  `doi:10.1007/0-387-33477-7`.
* R. E. Bellman and S. E. Dreyfus, *Applied Dynamic Programming*, Princeton University Press,
  1962, `doi:10.1515/9781400874651`.
-/

public section

namespace PaperLib.Optimization.LotSizing

/-! ### Interval-separable costs over compositions -/

section IntervalCost

variable {R : Type*} [AddCommMonoid R]

/-- Total interval-separable cost of a composition `c : Composition N`, summing
`blockCost (c.sizeUpTo r) (c.sizeUpTo (r + 1))` over the blocks `r : Fin c.length`. -/
@[expose]
def intervalCompCost (blockCost : ℕ → ℕ → R) {N : ℕ} (c : Composition N) : R :=
  ∑ r : Fin c.length, blockCost (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1))

/-- Definitional formula for `PaperLib.Optimization.LotSizing.intervalCompCost`. -/
theorem intervalCompCost_def (blockCost : ℕ → ℕ → R) {N : ℕ} (c : Composition N) :
    intervalCompCost blockCost c =
      ∑ r : Fin c.length, blockCost (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := rfl

/-- Every composition of `0` has zero interval-separable cost. -/
@[simp, grind =]
theorem intervalCompCost_zero (blockCost : ℕ → ℕ → R) (c : Composition 0) :
    intervalCompCost blockCost c = 0 := by
  have hlen : c.length = 0 := c.length_eq_zero.mpr rfl
  simp [intervalCompCost_def, hlen]

/-- The single-block composition of `N > 0` has interval cost `blockCost 0 N`. -/
@[simp, grind =]
theorem intervalCompCost_single (blockCost : ℕ → ℕ → R) {N : ℕ} (hN : 0 < N) :
    intervalCompCost blockCost (Composition.single N hN) = blockCost 0 N := by
  rw [intervalCompCost_def]
  have hlen : (Composition.single N hN).length = 1 := Composition.single_length hN
  rw [← (Fin.castOrderIso hlen).symm.toEquiv.sum_comp, Fin.sum_univ_one]
  have h1 : (Composition.single N hN).sizeUpTo 1 = N := by
    simpa [hlen] using (Composition.single N hN).sizeUpTo_length
  simp [Composition.sizeUpTo_zero, h1]

/-- Cast a composition along a natural-number equality `m = n`. -/
@[expose]
def castComp {m n : ℕ} (h : m = n) (c : Composition m) : Composition n := c.cast h

/-- Definitional formula for `PaperLib.Optimization.LotSizing.castComp`. -/
theorem castComp_def {m n : ℕ} (h : m = n) (c : Composition m) : castComp h c = c.cast h := rfl

@[simp, grind =]
theorem castComp_rfl {n : ℕ} (c : Composition n) : castComp rfl c = c := rfl

@[simp, grind =]
theorem castComp_blocks {m n : ℕ} (h : m = n) (c : Composition m) :
    (castComp h c).blocks = c.blocks := rfl

/-- Casting a composition preserves its number of blocks. -/
theorem castComp_length {m n : ℕ} (h : m = n) (c : Composition m) :
    (castComp h c).length = c.length := rfl

@[simp, grind =]
theorem castComp_sizeUpTo {m n : ℕ} (h : m = n) (c : Composition m) (i : ℕ) :
    (castComp h c).sizeUpTo i = c.sizeUpTo i := rfl

@[simp, grind =]
theorem intervalCompCost_castComp (blockCost : ℕ → ℕ → R) {m n : ℕ} (h : m = n)
    (c : Composition m) :
    intervalCompCost blockCost (castComp h c) = intervalCompCost blockCost c := by
  subst h; rfl

/-- Append a final positive block of size `L` to a composition `c : Composition i`. -/
@[expose]
def appendLast {i : ℕ} (c : Composition i) (L : ℕ) (hL : 0 < L) : Composition (i + L) :=
  Composition.append c (Composition.single L hL)

/-- Definitional formula for `PaperLib.Optimization.LotSizing.appendLast`. -/
theorem appendLast_def {i : ℕ} (c : Composition i) (L : ℕ) (hL : 0 < L) :
    appendLast c L hL = Composition.append c (Composition.single L hL) := rfl

@[simp, grind =]
theorem appendLast_blocks {i : ℕ} (c : Composition i) (L : ℕ) (hL : 0 < L) :
    (appendLast c L hL).blocks = c.blocks ++ [L] := rfl

/-- Appending a final block increases the composition length by one. -/
theorem appendLast_length {i : ℕ} (c : Composition i) (L : ℕ) (hL : 0 < L) :
    (appendLast c L hL).length = c.length + 1 := by simp [Composition.length]

/-- Prefix sums up to `r ≤ c.length` are unchanged by `appendLast`. -/
theorem appendLast_sizeUpTo_of_le {i : ℕ} (c : Composition i) (L : ℕ) (hL : 0 < L)
    {r : ℕ} (hr : r ≤ c.length) :
    (appendLast c L hL).sizeUpTo r = c.sizeUpTo r := by
  simp [Composition.sizeUpTo, List.take_append_of_le_length hr]

/-- Appending a final block `[L]` to `c : Composition i` adds `blockCost i (i + L)` to the
interval cost. -/
@[simp, grind =]
theorem intervalCompCost_appendLast (blockCost : ℕ → ℕ → R) {i : ℕ} (c : Composition i)
    (L : ℕ) (hL : 0 < L) :
    intervalCompCost blockCost (appendLast c L hL) =
      intervalCompCost blockCost c + blockCost i (i + L) := by
  rw [intervalCompCost_def, intervalCompCost_def]
  let d := appendLast c L hL
  have hlen : d.length = c.length + 1 := appendLast_length c L hL
  rw [← (Fin.castOrderIso hlen).symm.toEquiv.sum_comp, Fin.sum_univ_castSucc]
  have hpre :
      (∑ r : Fin c.length,
          blockCost (d.sizeUpTo ((Fin.castOrderIso hlen).symm.toEquiv r.castSucc))
            (d.sizeUpTo (((Fin.castOrderIso hlen).symm.toEquiv r.castSucc : ℕ) + 1))) =
        ∑ r : Fin c.length, blockCost (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr0 : (r : ℕ) ≤ c.length := r.isLt.le
    have hr1 : (r : ℕ) + 1 ≤ c.length := r.isLt
    change blockCost (d.sizeUpTo (r : ℕ)) (d.sizeUpTo ((r : ℕ) + 1)) = _
    rw [appendLast_sizeUpTo_of_le c L hL hr0, appendLast_sizeUpTo_of_le c L hL hr1]
  have hlast0 : d.sizeUpTo ((Fin.castOrderIso hlen).symm.toEquiv (Fin.last c.length)) = i := by
    change d.sizeUpTo c.length = i
    exact (appendLast_sizeUpTo_of_le c L hL le_rfl).trans c.sizeUpTo_length
  have hlast1 :
      d.sizeUpTo (((Fin.castOrderIso hlen).symm.toEquiv (Fin.last c.length) : ℕ) + 1) =
        i + L := by
    change d.sizeUpTo (c.length + 1) = i + L
    simpa [hlen] using d.sizeUpTo_length
  rw [hpre, hlast0, hlast1]

/-- Any composition of a positive integer `k + 1` splits off its last block `(i, k + 1]`,
decomposing both the composition and its interval-separable cost. -/
theorem exists_appendLast_of_pos (blockCost : ℕ → ℕ → R) {k : ℕ} (c : Composition (k + 1)) :
    ∃ (i : ℕ), i ≤ k ∧ ∃ (c' : Composition i) (hL : 0 < k + 1 - i),
      intervalCompCost blockCost c = intervalCompCost blockCost c' + blockCost i (k + 1) ∧
        c = castComp (Nat.add_sub_of_le (Nat.lt_of_sub_pos hL).le)
          (appendLast c' (k + 1 - i) hL) := by
  have hne : c.blocks ≠ [] := by
    intro hnil
    have hzero : k + 1 = 0 := c.blocks_eq_nil.mp hnil
    omega
  let bs := c.blocks.dropLast
  let L := c.blocks.getLast hne
  have hsplit : bs ++ [L] = c.blocks := List.dropLast_append_getLast hne
  have hbsPos : ∀ {x : ℕ}, x ∈ bs → 0 < x := fun hx ↦
    c.blocks_pos (hsplit ▸ List.mem_append_left [L] hx)
  have hLpos : 0 < L := c.blocks_pos (List.getLast_mem hne)
  let i := bs.sum
  have hsum : i + L = k + 1 := by
    simpa [i, List.sum_append] using (congrArg List.sum hsplit).trans c.blocks_sum
  have hi : i ≤ k := by omega
  have hLsub : 0 < k + 1 - i := by omega
  have hLeq : L = k + 1 - i := by omega
  let c' : Composition i := ⟨bs, fun hx ↦ hbsPos hx, rfl⟩
  have heq_cast : i + (k + 1 - i) = k + 1 := Nat.add_sub_of_le (Nat.lt_of_sub_pos hLsub).le
  have hc : c = castComp heq_cast (appendLast c' (k + 1 - i) hLsub) := by
    ext1; simp [castComp_blocks, appendLast_blocks, c', ← hLeq, hsplit]
  refine ⟨i, hi, c', hLsub, ?_, hc⟩
  conv_lhs => rw [hc]
  rw [intervalCompCost_castComp, intervalCompCost_appendLast, heq_cast]

/-- Any `AddMonoidHom` commutes with `intervalCompCost`. -/
theorem intervalCompCost_map {S : Type*} [AddCommMonoid S] (φ : R →+ S)
    (blockCost : ℕ → ℕ → R) {N : ℕ} (c : Composition N) :
    intervalCompCost (fun i j ↦ φ (blockCost i j)) c = φ (intervalCompCost blockCost c) := by
  rw [intervalCompCost_def, intervalCompCost_def, map_sum]

end IntervalCost

/-! ### Memoized `O(N^2)` dynamic programming table and optimality -/

section DynamicProgram

variable {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Backward scan step over a reversed DP prefix table `xs` starting at index `idx`, minimizing
`entry.1 + blockCost i target` over `0 ≤ i ≤ idx` (preferring the smaller index on ties). -/
@[expose]
def dpBestScan (blockCost : ℕ → ℕ → R) (target : ℕ) :
    List (R × ℕ) → ℕ → R × ℕ → R × ℕ
  | [], _, best => best
  | entry :: _, 0, best =>
    let cand := entry.1 + blockCost 0 target
    if cand ≤ best.1 then (cand, 0) else best
  | entry :: rest, idx + 1, best =>
    let cand := entry.1 + blockCost (idx + 1) target
    let nextBest := if cand ≤ best.1 then (cand, idx + 1) else best
    dpBestScan blockCost target rest idx nextBest

/-- Reversed `O(N^2)` memoized DP table `[(dpMinCost N, dpPred N), ..., (dpMinCost 0, 0)]`. -/
@[expose]
def dpTableRev (blockCost : ℕ → ℕ → R) : ℕ → List (R × ℕ)
  | 0 => [(0, 0)]
  | k + 1 =>
    let prev := dpTableRev blockCost k
    let nextEntry := match prev with
      | [] => (0, 0)
      | entry :: rest =>
        dpBestScan blockCost (k + 1) rest (k - 1) (entry.1 + blockCost k (k + 1), k)
    nextEntry :: prev

/-- Forward `O(N^2)` memoized DP table recording `(dpMinCost k, dpPred k)` for `0 ≤ k ≤ N`. -/
@[expose]
def dpTable (blockCost : ℕ → ℕ → R) (N : ℕ) : List (R × ℕ) :=
  (dpTableRev blockCost N).reverse

/-- Optimal DP cost up to horizon `N`, extracted from `dpTableRev`. -/
@[expose]
def dpMinCost (blockCost : ℕ → ℕ → R) (N : ℕ) : R :=
  ((dpTableRev blockCost N).headD (0, 0)).1

/-- Optimal last split index `< k + 1` at horizon `k + 1` (and `0` at `0`). -/
@[expose]
def dpPred (blockCost : ℕ → ℕ → R) (N : ℕ) : ℕ :=
  ((dpTableRev blockCost N).headD (0, 0)).2

/-- Structural backtracking helper reconstructing block sizes from a reversed DP table using an
explicit step budget `fuel`. -/
@[expose]
def dpBacktrackFuel {α : Type*} : ℕ → ℕ → List (α × ℕ) → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | _ + 1, 0, _, acc => acc
  | _ + 1, k + 1, [], acc => (k + 1) :: acc
  | fuel + 1, k + 1, entry :: rest, acc =>
    let p := entry.2
    if p < k + 1 then
      dpBacktrackFuel fuel p (rest.drop (k - p)) ((k + 1 - p) :: acc)
    else
      (k + 1) :: acc

private lemma getElem_eq_headD_drop {α : Type*} (d : α) :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length), l[j] = (l.drop j).headD d
  | [], _, hj => by cases hj
  | _ :: _, 0, _ => rfl
  | _ :: xs, j + 1, hj => by
    simpa using getElem_eq_headD_drop d xs j (Nat.lt_of_succ_lt_succ hj)

private lemma dpBestScan_le_best (blockCost : ℕ → ℕ → R) (target : ℕ) :
    ∀ (xs : List (R × ℕ)) (idx : ℕ) (best : R × ℕ),
      (dpBestScan blockCost target xs idx best).1 ≤ best.1
  | [], _, _ => le_rfl
  | entry :: _, 0, best => by
    dsimp [dpBestScan]; split_ifs with h <;> [exact h; exact le_rfl]
  | entry :: rest, idx + 1, best => by
    dsimp [dpBestScan]
    refine (dpBestScan_le_best blockCost target rest idx _).trans ?_
    split_ifs with h <;> [exact h; exact le_rfl]

private lemma dpBestScan_le_mem (blockCost : ℕ → ℕ → R) (target : ℕ) :
    ∀ (xs : List (R × ℕ)) (idx : ℕ) (best : R × ℕ),
      xs.length = idx + 1 → ∀ (j : ℕ) (hj : j < xs.length),
        (dpBestScan blockCost target xs idx best).1 ≤ xs[j].1 + blockCost (idx - j) target
  | [], _, _, _, _, hj => by cases hj
  | entry :: rest, 0, best, hlen, j, hj => by
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj (by simpa using hlen))
    subst hrest
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    dsimp [dpBestScan]; split_ifs with h <;> [exact le_rfl; exact (not_le.mp h).le]
  | entry :: rest, idx + 1, best, _, 0, _ => by
    dsimp [dpBestScan]
    refine (dpBestScan_le_best blockCost target rest idx _).trans ?_
    split_ifs with h <;> [exact le_rfl; exact (not_le.mp h).le]
  | entry :: rest, idx + 1, best, hlen, j + 1, hj => by
    have hrest : rest.length = idx + 1 := Nat.succ.inj (by simpa using hlen)
    dsimp [dpBestScan]
    simpa [Nat.succ_sub_succ] using
      dpBestScan_le_mem blockCost target rest idx _ hrest j (Nat.lt_of_succ_lt_succ hj)

private lemma dpBestScan_spec (blockCost : ℕ → ℕ → R) (target : ℕ) :
    ∀ (xs : List (R × ℕ)) (idx : ℕ) (best : R × ℕ),
      xs.length = idx + 1 →
      dpBestScan blockCost target xs idx best = best ∨
        ∃ (j : ℕ) (_ : j < xs.length),
          dpBestScan blockCost target xs idx best = (xs[j].1 + blockCost (idx - j) target, idx - j)
  | [], _, _, hlen => by simp at hlen
  | _ :: rest, 0, best, hlen => by
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj (by simpa using hlen))
    subst hrest; dsimp [dpBestScan]
    split_ifs <;> [exact Or.inr ⟨0, Nat.zero_lt_one, rfl⟩; exact Or.inl rfl]
  | entry :: rest, idx + 1, best, hlen => by
    have hrest : rest.length = idx + 1 := Nat.succ.inj (by simpa using hlen)
    dsimp [dpBestScan]
    rcases dpBestScan_spec blockCost target rest idx _ hrest with h | ⟨j, hj, hres⟩
    · rw [h]; split_ifs <;> [exact Or.inr ⟨0, Nat.zero_lt_succ _, rfl⟩; exact Or.inl rfl]
    · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, by simpa [Nat.succ_sub_succ] using hres⟩

@[simp, grind =]
theorem dpTableRev_length (blockCost : ℕ → ℕ → R) :
    ∀ N : ℕ, (dpTableRev blockCost N).length = N + 1
  | 0 => rfl
  | k + 1 => by simp [dpTableRev, dpTableRev_length blockCost k]

@[simp, grind =]
theorem dpTable_length (blockCost : ℕ → ℕ → R) (N : ℕ) :
    (dpTable blockCost N).length = N + 1 := by simp [dpTable]

@[simp, grind =]
theorem dpTable_zero (blockCost : ℕ → ℕ → R) : dpTable blockCost 0 = [(0, 0)] := rfl

@[simp, grind =]
theorem dpMinCost_zero (blockCost : ℕ → ℕ → R) : dpMinCost blockCost 0 = 0 := rfl

@[simp, grind =]
theorem dpPred_zero (blockCost : ℕ → ℕ → R) : dpPred blockCost 0 = 0 := rfl

private lemma dpTableRev_drop (blockCost : ℕ → ℕ → R) :
    ∀ k p : ℕ, p ≤ k → (dpTableRev blockCost k).drop (k - p) = dpTableRev blockCost p
  | 0, 0, _ => rfl
  | k + 1, p, hp => by
    rcases Nat.eq_or_lt_of_le hp with rfl | hlt
    · simp
    · rw [show k + 1 - p = (k - p) + 1 by omega]
      dsimp [dpTableRev]
      rw [List.drop_succ_cons]
      exact dpTableRev_drop blockCost k p (Nat.lt_succ_iff.mp hlt)

private lemma dpTableRev_head_eq (blockCost : ℕ → ℕ → R) (N : ℕ) :
    (dpTableRev blockCost N).headD (0, 0) = (dpMinCost blockCost N, dpPred blockCost N) := by
  cases h : dpTableRev blockCost N with
  | nil => have hlen := dpTableRev_length blockCost N; rw [h] at hlen; simp at hlen
  | cons hd tl => simp [dpMinCost, dpPred, h]

private lemma dpTableRev_split (blockCost : ℕ → ℕ → R) (N : ℕ) :
    ∃ (entry : R × ℕ) (rest : List (R × ℕ)),
      dpTableRev blockCost N = entry :: rest ∧
        entry = (dpMinCost blockCost N, dpPred blockCost N) ∧ rest.length = N := by
  cases h : dpTableRev blockCost N with
  | nil => have hlen := dpTableRev_length blockCost N; rw [h] at hlen; simp at hlen
  | cons entry rest =>
    have hlen : (entry :: rest).length = N + 1 := h ▸ dpTableRev_length blockCost N
    refine ⟨entry, rest, rfl, ?_, Nat.succ.inj (by simpa using hlen)⟩
    simpa [h] using dpTableRev_head_eq blockCost N

private lemma dpTableRev_getElem (blockCost : ℕ → ℕ → R) {N j : ℕ} (hj : j ≤ N) :
    (dpTableRev blockCost N)[j]'(by rw [dpTableRev_length]; exact Nat.lt_succ_of_le hj) =
      (dpMinCost blockCost (N - j), dpPred blockCost (N - j)) := by
  rw [getElem_eq_headD_drop (0, 0)]
  have hdrop := dpTableRev_drop blockCost N (N - j) (Nat.sub_le N j)
  rw [Nat.sub_sub_self hj] at hdrop
  rw [hdrop, dpTableRev_head_eq]

private lemma dpTableRev_tail_getElem_fst (blockCost : ℕ → ℕ → R) {k j : ℕ}
    {entry : R × ℕ} {rest : List (R × ℕ)} (hprev : dpTableRev blockCost (k + 1) = entry :: rest)
    (hj : j < rest.length) :
    rest[j].1 = dpMinCost blockCost (k - j) := by
  have hlen : rest.length = k + 1 := by
    have := hprev ▸ dpTableRev_length blockCost (k + 1); exact Nat.succ.inj (by simpa using this)
  have _hj1 : j + 1 ≤ k + 1 := by rw [hlen] at hj; omega
  have hdrop_eq : (dpTableRev blockCost (k + 1)).drop (j + 1) = dpTableRev blockCost (k - j) := by
    have h := dpTableRev_drop blockCost (k + 1) (k - j) (by omega)
    rwa [show k + 1 - (k - j) = j + 1 by omega] at h
  have hget : rest[j] = ((dpTableRev blockCost (k + 1)).drop (j + 1)).headD (0, 0) := by
    rw [getElem_eq_headD_drop (0, 0), hprev]; rfl
  rw [hget, hdrop_eq, dpTableRev_head_eq]

/-- Entry `k` of `dpTable blockCost N` records `(dpMinCost blockCost k, dpPred blockCost k)` for
every `k ≤ N`. -/
theorem dpTable_getElem (blockCost : ℕ → ℕ → R) {N k : ℕ} (hk : k ≤ N) :
    (dpTable blockCost N)[k]'(by rw [dpTable_length]; exact Nat.lt_succ_of_le hk) =
      (dpMinCost blockCost k, dpPred blockCost k) := by
  have hrev_len : (dpTableRev blockCost N).length = N + 1 := dpTableRev_length blockCost N
  simp only [dpTable, List.getElem_reverse]
  have heq : (dpTableRev blockCost N).length - 1 - k = N - k := by rw [hrev_len]; omega
  simp_rw [heq]
  rw [dpTableRev_getElem blockCost (Nat.sub_le N k), Nat.sub_sub_self hk]

/-- Bellman transition inequality: for every `i < k + 1`, the DP value at `k + 1` is at most
`dpMinCost blockCost i + blockCost i (k + 1)`. -/
theorem dpMinCost_le_add (blockCost : ℕ → ℕ → R) {k i : ℕ} (hik : i < k + 1) :
    dpMinCost blockCost (k + 1) ≤ dpMinCost blockCost i + blockCost i (k + 1) := by
  obtain ⟨entry, rest, hprev, hhd, _⟩ := dpTableRev_split blockCost k
  have hdp : dpMinCost blockCost (k + 1) =
      (dpBestScan blockCost (k + 1) rest (k - 1) (entry.1 + blockCost k (k + 1), k)).1 := by
    simp [dpMinCost, dpTableRev, hprev]
  rw [hdp]
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hik) with rfl | hlt
  · simpa [hhd] using dpBestScan_le_best blockCost (i + 1) rest (i - 1)
      (entry.1 + blockCost i (i + 1), i)
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.lt_of_le_of_lt (Nat.zero_le i) hlt).ne'
    have hrest_len : rest.length = k' + 1 := by
      have := hprev ▸ dpTableRev_length blockCost (k' + 1); exact Nat.succ.inj (by simpa using this)
    let j := k' - i
    have hj : j < rest.length := by rw [hrest_len]; omega
    have hmem := dpBestScan_le_mem blockCost (k' + 2) rest k'
      (entry.1 + blockCost (k' + 1) (k' + 2), k' + 1) hrest_len j hj
    have hfst := dpTableRev_tail_getElem_fst blockCost hprev hj
    rw [show k' - j = i by omega] at hfst hmem
    rwa [hfst] at hmem

private lemma dpPred_spec_aux (blockCost : ℕ → ℕ → R) (k : ℕ) :
    dpPred blockCost (k + 1) < k + 1 ∧
      dpMinCost blockCost (k + 1) =
        dpMinCost blockCost (dpPred blockCost (k + 1)) +
          blockCost (dpPred blockCost (k + 1)) (k + 1) := by
  obtain ⟨entry, rest, hprev, hhd, hrest_len⟩ := dpTableRev_split blockCost k
  have hpair : (dpMinCost blockCost (k + 1), dpPred blockCost (k + 1)) =
      dpBestScan blockCost (k + 1) rest (k - 1) (entry.1 + blockCost k (k + 1), k) := by
    simp [dpMinCost, dpPred, dpTableRev, hprev]
  cases k with
  | zero =>
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero hrest_len
    subst hrest
    simp only [Nat.zero_add, dpBestScan] at hpair
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    rw [hhd] at h1; simp only at h1 h2; rw [h2]; exact ⟨Nat.zero_lt_one, h1⟩
  | succ k' =>
    change (dpMinCost blockCost (k' + 2), dpPred blockCost (k' + 2)) =
      dpBestScan blockCost (k' + 2) rest k' (entry.1 + blockCost (k' + 1) (k' + 2), k' + 1) at hpair
    rcases dpBestScan_spec blockCost (k' + 2) rest k'
        (entry.1 + blockCost (k' + 1) (k' + 2), k' + 1) hrest_len with h | ⟨j, hj, hres⟩
    · rw [h] at hpair
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      rw [hhd] at h1; simp only at h1 h2; rw [h2]; exact ⟨Nat.lt_succ_self (k' + 1), h1⟩
    · rw [hres] at hpair
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      simp only at h1 h2
      rw [dpTableRev_tail_getElem_fst blockCost hprev hj] at h1
      rw [h2]; exact ⟨by omega, h1⟩

/-- The chosen predecessor at `k + 1` is strictly less than `k + 1`. -/
theorem dpPred_lt (blockCost : ℕ → ℕ → R) (k : ℕ) : dpPred blockCost (k + 1) < k + 1 :=
  (dpPred_spec_aux blockCost k).1

/-- The DP value at `k + 1` is realized at the chosen predecessor `dpPred blockCost (k + 1)`. -/
theorem dpMinCost_pred_eq (blockCost : ℕ → ℕ → R) (k : ℕ) :
    dpMinCost blockCost (k + 1) =
      dpMinCost blockCost (dpPred blockCost (k + 1)) +
        blockCost (dpPred blockCost (k + 1)) (k + 1) :=
  (dpPred_spec_aux blockCost k).2

private lemma dpBacktrackFuel_acc {α : Type*} :
    ∀ (fuel cur : ℕ) (tbl : List (α × ℕ)) (acc : List ℕ),
      dpBacktrackFuel fuel cur tbl acc = dpBacktrackFuel fuel cur tbl [] ++ acc
  | 0, _, _, acc => by simp [dpBacktrackFuel]
  | _ + 1, 0, _, acc => by simp [dpBacktrackFuel]
  | _ + 1, _ + 1, [], acc => by simp [dpBacktrackFuel]
  | fuel + 1, k + 1, entry :: rest, acc => by
    dsimp [dpBacktrackFuel]; split_ifs
    · rw [dpBacktrackFuel_acc fuel entry.2 (rest.drop (k - entry.2)) ((k + 1 - entry.2) :: acc),
        dpBacktrackFuel_acc fuel entry.2 (rest.drop (k - entry.2)) [k + 1 - entry.2]]
      simp
    · simp

private lemma dpTableRev_succ_split (blockCost : ℕ → ℕ → R) (k : ℕ) :
    ∃ (entry : R × ℕ),
      dpTableRev blockCost (k + 1) = entry :: dpTableRev blockCost k ∧
        entry.2 = dpPred blockCost (k + 1) := by
  obtain ⟨entry, rest, hrev, hhd, _⟩ := dpTableRev_split blockCost (k + 1)
  have hrest : rest = dpTableRev blockCost k := by
    have ht := congrArg List.tail hrev; simpa [dpTableRev] using ht.symm
  exact ⟨entry, hrest ▸ hrev, congrArg Prod.snd hhd⟩

private lemma dpBacktrackFuel_fuel_congr (blockCost : ℕ → ℕ → R) :
    ∀ (fuel₁ fuel₂ cur : ℕ), cur ≤ fuel₁ → cur ≤ fuel₂ →
      dpBacktrackFuel fuel₁ cur (dpTableRev blockCost cur) [] =
        dpBacktrackFuel fuel₂ cur (dpTableRev blockCost cur) []
  | 0, 0, 0, _, _ | 0, _ + 1, 0, _, _ | _ + 1, 0, 0, _, _ | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, k + 1, h1, h2 => by
    obtain ⟨entry, hrev, hp_eq⟩ := dpTableRev_succ_split blockCost k
    have hlt : entry.2 < k + 1 := hp_eq ▸ dpPred_lt blockCost k
    have hdrop : (dpTableRev blockCost k).drop (k - entry.2) = dpTableRev blockCost entry.2 :=
      dpTableRev_drop blockCost k entry.2 (Nat.lt_succ_iff.mp hlt)
    rw [hrev]; dsimp [dpBacktrackFuel]; simp only [hlt, ↓reduceIte, hdrop]
    rw [dpBacktrackFuel_acc f1 entry.2 (dpTableRev blockCost entry.2) [k + 1 - entry.2],
      dpBacktrackFuel_acc f2 entry.2 (dpTableRev blockCost entry.2) [k + 1 - entry.2]]
    congr 1; exact dpBacktrackFuel_fuel_congr blockCost f1 f2 entry.2 (by omega) (by omega)

private lemma dpBacktrackFuel_succ (blockCost : ℕ → ℕ → R) (k : ℕ) :
    dpBacktrackFuel (k + 1) (k + 1) (dpTableRev blockCost (k + 1)) [] =
      dpBacktrackFuel (dpPred blockCost (k + 1)) (dpPred blockCost (k + 1))
        (dpTableRev blockCost (dpPred blockCost (k + 1))) [] ++
        [k + 1 - dpPred blockCost (k + 1)] := by
  obtain ⟨entry, hrev, hp_eq⟩ := dpTableRev_succ_split blockCost k
  have hlt : dpPred blockCost (k + 1) < k + 1 := dpPred_lt blockCost k
  have hdrop : (dpTableRev blockCost k).drop (k - entry.2) = dpTableRev blockCost entry.2 :=
    dpTableRev_drop blockCost k entry.2 (hp_eq ▸ Nat.lt_succ_iff.mp hlt)
  rw [hrev]; dsimp [dpBacktrackFuel]; simp only [hp_eq, hlt, ↓reduceIte]
  rw [← hp_eq, hdrop, hp_eq, dpBacktrackFuel_acc k (dpPred blockCost (k + 1))
    (dpTableRev blockCost (dpPred blockCost (k + 1))) [k + 1 - dpPred blockCost (k + 1)]]
  congr 1
  exact dpBacktrackFuel_fuel_congr blockCost k (dpPred blockCost (k + 1))
    (dpPred blockCost (k + 1)) (Nat.lt_succ_iff.mp hlt) le_rfl

/-- Every block size produced by `dpBacktrackFuel` on `dpTableRev blockCost N` is positive, and
their sum equals `N`. -/
theorem dpBacktrackFuel_pos_sum (blockCost : ℕ → ℕ → R) :
    ∀ N : ℕ,
      (∀ {x : ℕ}, x ∈ dpBacktrackFuel N N (dpTableRev blockCost N) [] → 0 < x) ∧
        (dpBacktrackFuel N N (dpTableRev blockCost N) []).sum = N
  | 0 => ⟨fun hx ↦ by simp [dpBacktrackFuel] at hx, by simp [dpBacktrackFuel]⟩
  | k + 1 => by
    have hlt : dpPred blockCost (k + 1) < k + 1 := dpPred_lt blockCost k
    have ih := dpBacktrackFuel_pos_sum blockCost (dpPred blockCost (k + 1))
    rw [dpBacktrackFuel_succ blockCost k]
    constructor
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih.1 hx
      · omega
    · rw [List.sum_append, ih.2, List.sum_singleton]; omega

/-- Computably reconstruct an optimal composition of `N` from the `O(N^2)` memoized DP table. -/
@[expose]
def dpOptComp (blockCost : ℕ → ℕ → R) (N : ℕ) : Composition N where
  blocks := dpBacktrackFuel N N (dpTableRev blockCost N) []
  blocks_pos := (dpBacktrackFuel_pos_sum blockCost N).1
  blocks_sum := (dpBacktrackFuel_pos_sum blockCost N).2

@[simp, grind =]
theorem dpOptComp_zero (blockCost : ℕ → ℕ → R) :
    dpOptComp blockCost 0 = Composition.ones 0 := by
  ext1; simp [dpOptComp, dpBacktrackFuel]

/-- One-step recursive decomposition of `dpOptComp` at `k + 1` in terms of
`dpPred blockCost (k + 1)`. -/
theorem dpOptComp_succ (blockCost : ℕ → ℕ → R) (k : ℕ) :
    dpOptComp blockCost (k + 1) =
      castComp
        (Nat.add_sub_of_le (Nat.lt_of_sub_pos (Nat.sub_pos_of_lt (dpPred_lt blockCost k))).le)
        (appendLast (dpOptComp blockCost (dpPred blockCost (k + 1)))
          (k + 1 - dpPred blockCost (k + 1)) (Nat.sub_pos_of_lt (dpPred_lt blockCost k))) := by
  ext1; simpa [dpOptComp, castComp_blocks, appendLast_blocks] using dpBacktrackFuel_succ blockCost k

/-- The optimal composition `dpOptComp blockCost N` attains cost `dpMinCost blockCost N`. -/
@[simp, grind =]
theorem intervalCompCost_dpOptComp (blockCost : ℕ → ℕ → R) :
    ∀ N : ℕ, intervalCompCost blockCost (dpOptComp blockCost N) = dpMinCost blockCost N
  | 0 => by simp
  | k + 1 => by
    have hlt : dpPred blockCost (k + 1) < k + 1 := dpPred_lt blockCost k
    have ih := intervalCompCost_dpOptComp blockCost (dpPred blockCost (k + 1))
    rw [dpOptComp_succ blockCost k, intervalCompCost_castComp, intervalCompCost_appendLast, ih,
      Nat.add_sub_of_le hlt.le, ← dpMinCost_pred_eq]

/-- Every composition `c : Composition N` has interval cost at least `dpMinCost blockCost N`. -/
theorem dpMinCost_le_intervalCompCost [IsOrderedAddMonoid R] (blockCost : ℕ → ℕ → R) :
    ∀ {N : ℕ} (c : Composition N), dpMinCost blockCost N ≤ intervalCompCost blockCost c
  | 0, c => by simp
  | k + 1, c => by
    obtain ⟨i, hi, c', hL, hcost, -⟩ := exists_appendLast_of_pos blockCost c
    have hstep := dpMinCost_le_add blockCost (Nat.lt_succ_of_le hi)
    have hmono := add_le_add_left (dpMinCost_le_intervalCompCost blockCost c') (blockCost i (k + 1))
    exact hstep.trans (hmono.trans_eq hcost.symm)

/-- Global optimality of `dpOptComp`: its interval cost is minimal among all `c : Composition N`. -/
theorem isMin_dpOptComp [IsOrderedAddMonoid R] (blockCost : ℕ → ℕ → R) (N : ℕ)
    (c : Composition N) :
    intervalCompCost blockCost (dpOptComp blockCost N) ≤ intervalCompCost blockCost c := by
  rw [intervalCompCost_dpOptComp]; exact dpMinCost_le_intervalCompCost blockCost c

/-- `dpMinCost` equals the `Finset.inf'` of `intervalCompCost` over all `Composition N`. -/
theorem dpMinCost_eq_inf' [IsOrderedAddMonoid R] (blockCost : ℕ → ℕ → R) (N : ℕ) :
    dpMinCost blockCost N =
      (Finset.univ : Finset (Composition N)).inf' Finset.univ_nonempty
        (intervalCompCost blockCost) := by
  refine le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun c _ ↦ dpMinCost_le_intervalCompCost blockCost c) ?_
  calc
    (Finset.univ : Finset (Composition N)).inf' Finset.univ_nonempty
        (intervalCompCost blockCost) ≤
        intervalCompCost blockCost (dpOptComp blockCost N) :=
      Finset.inf'_le _ (Finset.mem_univ _)
    _ = dpMinCost blockCost N := intervalCompCost_dpOptComp blockCost N

/-- Monotone `AddMonoidHom`s commute with `dpMinCost`. -/
theorem dpMinCost_map_of_monotone {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : Monotone φ) (blockCost : ℕ → ℕ → R) :
    ∀ N : ℕ, dpMinCost (fun i j ↦ φ (blockCost i j)) N = φ (dpMinCost blockCost N)
  | 0 => by simp
  | k + 1 => by
    let blockCost' : ℕ → ℕ → S := fun i j ↦ φ (blockCost i j)
    refine le_antisymm ?_ ?_
    · let p := dpPred blockCost (k + 1)
      have hp : p < k + 1 := dpPred_lt blockCost k
      have ih := dpMinCost_map_of_monotone φ hφ blockCost p
      calc
        dpMinCost blockCost' (k + 1) ≤ dpMinCost blockCost' p + blockCost' p (k + 1) :=
          dpMinCost_le_add blockCost' hp
        _ = φ (dpMinCost blockCost p + blockCost p (k + 1)) := by rw [ih, map_add]
        _ = φ (dpMinCost blockCost (k + 1)) := by rw [← dpMinCost_pred_eq blockCost k]
    · let q := dpPred blockCost' (k + 1)
      have hq : q < k + 1 := dpPred_lt blockCost' k
      have ih := dpMinCost_map_of_monotone φ hφ blockCost q
      calc
        φ (dpMinCost blockCost (k + 1)) ≤ φ (dpMinCost blockCost q + blockCost q (k + 1)) :=
          hφ (dpMinCost_le_add blockCost hq)
        _ = dpMinCost blockCost' q + blockCost' q (k + 1) := by rw [map_add, ← ih]
        _ = dpMinCost blockCost' (k + 1) := (dpMinCost_pred_eq blockCost' k).symm

/-- Strictly monotone `AddMonoidHom`s commute with `dpMinCost`. -/
theorem dpMinCost_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : StrictMono φ) (blockCost : ℕ → ℕ → R) (N : ℕ) :
    dpMinCost (fun i j ↦ φ (blockCost i j)) N = φ (dpMinCost blockCost N) :=
  dpMinCost_map_of_monotone φ hφ.monotone blockCost N

private lemma dpBestScan_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : StrictMono φ) (blockCost : ℕ → ℕ → R) (target : ℕ) :
    ∀ (xs : List (R × ℕ)) (idx : ℕ) (best : R × ℕ),
      dpBestScan (fun i j ↦ φ (blockCost i j)) target
          (xs.map fun p ↦ (φ p.1, p.2)) idx (φ best.1, best.2) =
        let res := dpBestScan blockCost target xs idx best
        (φ res.1, res.2)
  | [], _, _ => rfl
  | entry :: _, 0, best => by
    rw [List.map_cons]; dsimp [dpBestScan]; rw [← map_add φ]
    by_cases h : entry.1 + blockCost 0 target ≤ best.1 <;> simp only [h, ↓reduceIte, hφ.le_iff_le]
  | entry :: rest, idx + 1, best => by
    rw [List.map_cons]; dsimp [dpBestScan]; rw [← map_add φ]
    by_cases h : entry.1 + blockCost (idx + 1) target ≤ best.1
    · simp only [h, ↓reduceIte, hφ.le_iff_le]
      simpa [map_add] using dpBestScan_map φ hφ blockCost target rest idx
        (entry.1 + blockCost (idx + 1) target, idx + 1)
    · simp only [h, ↓reduceIte, hφ.le_iff_le]
      exact dpBestScan_map φ hφ blockCost target rest idx best

/-- Strictly monotone `AddMonoidHom`s map `dpTableRev` entrywise by `φ` on costs while
preserving chosen predecessors. -/
theorem dpTableRev_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : StrictMono φ) (blockCost : ℕ → ℕ → R) :
    ∀ N : ℕ,
      dpTableRev (fun i j ↦ φ (blockCost i j)) N =
        (dpTableRev blockCost N).map fun p ↦ (φ p.1, p.2)
  | 0 => by simp [dpTableRev]
  | k + 1 => by
    have ih := dpTableRev_map φ hφ blockCost k
    obtain ⟨entry, rest, hprev, _, _⟩ := dpTableRev_split blockCost k
    dsimp [dpTableRev]; rw [ih, hprev, List.map_cons]; dsimp
    have hscan := dpBestScan_map φ hφ blockCost (k + 1) rest (k - 1)
      (entry.1 + blockCost k (k + 1), k)
    rw [map_add φ] at hscan; dsimp only at hscan; rw [hscan]; rfl

/-- Strictly monotone `AddMonoidHom`s map `dpTable` entrywise by `φ` on costs while
preserving chosen predecessors. -/
theorem dpTable_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : StrictMono φ) (blockCost : ℕ → ℕ → R) (N : ℕ) :
    dpTable (fun i j ↦ φ (blockCost i j)) N = (dpTable blockCost N).map fun p ↦ (φ p.1, p.2) := by
  simp [dpTable, dpTableRev_map φ hφ blockCost N, List.map_reverse]

/-- Strictly monotone `AddMonoidHom`s preserve `dpPred`. -/
theorem dpPred_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : StrictMono φ) (blockCost : ℕ → ℕ → R) (N : ℕ) :
    dpPred (fun i j ↦ φ (blockCost i j)) N = dpPred blockCost N := by
  have hrev := dpTableRev_map φ hφ blockCost N
  obtain ⟨entry, rest, h, _, _⟩ := dpTableRev_split blockCost N
  simp [dpPred, hrev, h]

private lemma dpBacktrackFuel_map {α β : Type*} (f : α → β) :
    ∀ (fuel cur : ℕ) (tbl : List (α × ℕ)) (acc : List ℕ),
      dpBacktrackFuel fuel cur (tbl.map fun p ↦ (f p.1, p.2)) acc =
        dpBacktrackFuel fuel cur tbl acc
  | 0, _, _, _ | _ + 1, 0, _, _ | _ + 1, _ + 1, [], _ => rfl
  | fuel + 1, k + 1, entry :: rest, acc => by
    rw [List.map_cons]; dsimp [dpBacktrackFuel]; split_ifs
    · rw [← List.map_drop]
      exact dpBacktrackFuel_map f fuel entry.2 (rest.drop (k - entry.2))
        ((k + 1 - entry.2) :: acc)
    · rfl

/-- Strictly monotone `AddMonoidHom`s preserve `dpOptComp`. -/
theorem dpOptComp_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : StrictMono φ) (blockCost : ℕ → ℕ → R) (N : ℕ) :
    dpOptComp (fun i j ↦ φ (blockCost i j)) N = dpOptComp blockCost N := by
  ext1; simp [dpOptComp, dpTableRev_map φ hφ blockCost N, dpBacktrackFuel_map]

end DynamicProgram

/-! ### Strict uniqueness certificate -/

section StrictUniqueness

variable {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Strict uniqueness certificate for the DP chain up to horizon `N`: at every intermediate horizon
`1 ≤ k ≤ N`, every non-selected predecessor `i < k` (`i ≠ dpPred blockCost k`) is strictly more
expensive than `dpMinCost blockCost k`. -/
@[expose]
def HasUniqueDPChain (blockCost : ℕ → ℕ → R) (N : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ i : ℕ, i < k → i ≠ dpPred blockCost k →
    dpMinCost blockCost k < dpMinCost blockCost i + blockCost i k

/-- Definitional formula for `PaperLib.Optimization.LotSizing.HasUniqueDPChain`. -/
theorem hasUniqueDPChain_def (blockCost : ℕ → ℕ → R) (N : ℕ) :
    HasUniqueDPChain blockCost N =
      ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ i : ℕ, i < k → i ≠ dpPred blockCost k →
        dpMinCost blockCost k < dpMinCost blockCost i + blockCost i k := rfl

@[simp]
theorem hasUniqueDPChain_zero (blockCost : ℕ → ℕ → R) : HasUniqueDPChain blockCost 0 := by
  intro k hk1 hk0; omega

@[simp]
theorem hasUniqueDPChain_one (blockCost : ℕ → ℕ → R) : HasUniqueDPChain blockCost 1 := by
  intro k hk1 hkN i hik hne
  have hk : k = 1 := by omega
  subst hk
  have hp : dpPred blockCost 1 = 0 := by
    have hlt : dpPred blockCost 1 < 1 := dpPred_lt blockCost 0
    omega
  exact (hne (by omega)).elim

/-- Bounded finite-index characterization of `HasUniqueDPChain`. -/
theorem hasUniqueDPChain_iff_fin (blockCost : ℕ → ℕ → R) (N : ℕ) :
    HasUniqueDPChain blockCost N ↔
      ∀ k : Fin N, ∀ i : Fin ((k : ℕ) + 1),
        (i : ℕ) ≠ dpPred blockCost ((k : ℕ) + 1) →
          dpMinCost blockCost ((k : ℕ) + 1) <
            dpMinCost blockCost i + blockCost i ((k : ℕ) + 1) := by
  constructor
  · intro h k i hne; exact h (k.1 + 1) (Nat.succ_pos _) k.isLt i.1 i.isLt hne
  · intro h k hk1 hkN i hik hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact h ⟨m, by omega⟩ ⟨i, hik⟩ hne

/-- Computable decidability of `PaperLib.Optimization.LotSizing.HasUniqueDPChain`. -/
instance instDecidableHasUniqueDPChain (blockCost : ℕ → ℕ → R) (N : ℕ) :
    Decidable (HasUniqueDPChain blockCost N) :=
  decidable_of_iff' _ (hasUniqueDPChain_iff_fin blockCost N)

/-- Strictly monotone `AddMonoidHom`s preserve `HasUniqueDPChain`. -/
theorem hasUniqueDPChain_map {S : Type*} [AddCommMonoid S] [LinearOrder S]
    (φ : R →+ S) (hφ : StrictMono φ) (blockCost : ℕ → ℕ → R) (N : ℕ) :
    HasUniqueDPChain (fun i j ↦ φ (blockCost i j)) N ↔ HasUniqueDPChain blockCost N := by
  simp only [hasUniqueDPChain_iff_fin, dpPred_map φ hφ, dpMinCost_map φ hφ, ← map_add φ,
    hφ.lt_iff_lt]

private lemma lt_intervalCompCost_of_ne_aux [IsOrderedCancelAddMonoid R]
    (blockCost : ℕ → ℕ → R) {N : ℕ} (huniq : HasUniqueDPChain blockCost N) :
    ∀ (M : ℕ), M ≤ N → ∀ c : Composition M, c ≠ dpOptComp blockCost M →
      dpMinCost blockCost M < intervalCompCost blockCost c
  | 0, _, c, hc => (hc (by ext1; simp [dpOptComp_zero])).elim
  | k + 1, hkN, c, hc => by
    obtain ⟨i, hi, c', hL, hcost, hc_eq⟩ := exists_appendLast_of_pos blockCost c
    by_cases hip : i = dpPred blockCost (k + 1)
    · subst hip
      have hc' : c' ≠ dpOptComp blockCost (dpPred blockCost (k + 1)) := by
        intro hc'eq; apply hc
        rw [hc_eq, dpOptComp_succ blockCost k]; ext1
        simp [castComp_blocks, appendLast_blocks, hc'eq]
      have hp_lt : dpPred blockCost (k + 1) < k + 1 := dpPred_lt blockCost k
      have ih := lt_intervalCompCost_of_ne_aux blockCost huniq (dpPred blockCost (k + 1))
        (hp_lt.le.trans hkN) c' hc'
      have hstrict := add_lt_add_left ih (blockCost (dpPred blockCost (k + 1)) (k + 1))
      rwa [← dpMinCost_pred_eq blockCost k, ← hcost] at hstrict
    · have hgap := huniq (k + 1) (Nat.succ_pos k) hkN i (Nat.lt_succ_of_le hi) hip
      have hle := add_le_add_left (dpMinCost_le_intervalCompCost blockCost c') (blockCost i (k + 1))
      exact hgap.trans_le (hle.trans_eq hcost.symm)

/-- Under `HasUniqueDPChain blockCost N` in a linearly ordered cancellative additive monoid, every
composition other than `dpOptComp blockCost N` has strictly greater cost than `dpMinCost`. -/
theorem lt_intervalCompCost_of_ne_of_hasUniqueDPChain [IsOrderedCancelAddMonoid R]
    (blockCost : ℕ → ℕ → R) {N : ℕ} (huniq : HasUniqueDPChain blockCost N)
    {c : Composition N} (hc : c ≠ dpOptComp blockCost N) :
    dpMinCost blockCost N < intervalCompCost blockCost c :=
  lt_intervalCompCost_of_ne_aux blockCost huniq N le_rfl c hc

/-- Under `HasUniqueDPChain blockCost N` in a linearly ordered cancellative additive monoid, a
composition achieves `dpMinCost blockCost N` if and only if it equals `dpOptComp blockCost N`. -/
theorem intervalCompCost_eq_dpMinCost_iff_of_hasUniqueDPChain [IsOrderedCancelAddMonoid R]
    (blockCost : ℕ → ℕ → R) {N : ℕ} (huniq : HasUniqueDPChain blockCost N)
    (c : Composition N) :
    intervalCompCost blockCost c = dpMinCost blockCost N ↔ c = dpOptComp blockCost N := by
  constructor
  · intro heq; by_contra hc
    have hlt := lt_intervalCompCost_of_ne_of_hasUniqueDPChain blockCost huniq hc
    rw [heq] at hlt; exact lt_irrefl _ hlt
  · rintro rfl; exact intervalCompCost_dpOptComp blockCost N

end StrictUniqueness

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete 3-period non-linear rational interval cost with a unique 2-block minimizer `[1, 2]`
of total cost `23 / 2`. -/
private def uniqueCost3 (i j : ℕ) : ℚ :=
  3 + ((j - i : ℕ) : ℚ) ^ 2 + (1 / 2 : ℚ) * ((i : ℚ) - 1) ^ 2 * ((j - i : ℕ) : ℚ)

private lemma dpTableRev_uniqueCost3_one :
    dpTableRev uniqueCost3 1 = [(9 / 2, 0), (0, 0)] := by
  dsimp [dpTableRev, dpBestScan]; simp only [uniqueCost3]; norm_num

private lemma dpTableRev_uniqueCost3_two :
    dpTableRev uniqueCost3 2 = [(8, 0), (9 / 2, 0), (0, 0)] := by
  rw [dpTableRev, dpTableRev_uniqueCost3_one]
  dsimp [dpBestScan]; simp only [uniqueCost3]; split_ifs <;> norm_num

private lemma dpTableRev_uniqueCost3_three :
    dpTableRev uniqueCost3 3 = [(23 / 2, 1), (8, 0), (9 / 2, 0), (0, 0)] := by
  rw [dpTableRev, dpTableRev_uniqueCost3_two]
  dsimp [dpBestScan]; simp only [uniqueCost3]; split_ifs <;> norm_num

/-- `uniqueCost3` satisfies the strict uniqueness certificate on `N = 3`. -/
private theorem hasUniqueDPChain_uniqueCost3 : HasUniqueDPChain uniqueCost3 3 := by
  rw [hasUniqueDPChain_iff_fin]
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, IsEmpty.forall_iff,
    and_true]
  dsimp only [dpPred, dpMinCost]
  rw [dpTableRev_uniqueCost3_one, dpTableRev_uniqueCost3_two, dpTableRev_uniqueCost3_three]
  simp only [dpTableRev, List.headD_cons, uniqueCost3]
  norm_num

/-- The DP minimum cost of `uniqueCost3` over `N = 3` equals `23 / 2`. -/
private theorem dpMinCost_uniqueCost3 : dpMinCost uniqueCost3 3 = 23 / 2 := by
  rw [dpMinCost, dpTableRev_uniqueCost3_three]; rfl

/-- The unique optimal composition for `uniqueCost3` on `N = 3` has blocks `[1, 2]`. -/
private theorem dpOptComp_uniqueCost3_blocks : (dpOptComp uniqueCost3 3).blocks = [1, 2] := by
  dsimp [dpOptComp]; rw [dpTableRev_uniqueCost3_three]; rfl

/-- Every composition of `3` distinct from `dpOptComp uniqueCost3 3` has cost strictly exceeding
`23 / 2`. -/
private theorem uniqueCost3_lt_of_ne {c : Composition 3} (hc : c ≠ dpOptComp uniqueCost3 3) :
    23 / 2 < intervalCompCost uniqueCost3 c := by
  rw [← dpMinCost_uniqueCost3]
  exact lt_intervalCompCost_of_ne_of_hasUniqueDPChain uniqueCost3 hasUniqueDPChain_uniqueCost3 hc

/-- Concrete 3-period non-linear natural-number interval cost `3 + (j - i)^2`, where `[1, 2]` and
`[2, 1]` both achieve the minimum cost `11`. -/
private def tieCost3 (i j : ℕ) : ℕ :=
  3 + (j - i) ^ 2

/-- `tieCost3` refutes `HasUniqueDPChain` on `N = 3` due to the tie between `[1, 2]` and
`[2, 1]`. -/
private theorem not_hasUniqueDPChain_tieCost3 : ¬ HasUniqueDPChain tieCost3 3 := by decide

/-- The DP minimum cost of `tieCost3` over `N = 3` equals `11`. -/
private theorem dpMinCost_tieCost3 : dpMinCost tieCost3 3 = 11 := by decide

/-- Witness composition `[1, 2]` of `3` achieving the minimum cost `11` for `tieCost3`. -/
private def tieCompOneTwo3 : Composition 3 :=
  ⟨[1, 2], fun {x} hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide, by decide⟩

/-- Witness composition `[2, 1]` of `3` achieving the minimum cost `11` for `tieCost3`. -/
private def tieCompTwoOne3 : Composition 3 :=
  ⟨[2, 1], fun {x} hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide, by decide⟩

/-- The two tied witness compositions for `tieCost3` are distinct and both attain cost `11`. -/
private theorem tieCost3_two_min_witnesses :
    tieCompOneTwo3 ≠ tieCompTwoOne3 ∧
      intervalCompCost tieCost3 tieCompOneTwo3 = 11 ∧
      intervalCompCost tieCost3 tieCompTwoOne3 = 11 := by
  refine ⟨by decide, by decide, by decide⟩

end Witnesses

end PaperLib.Optimization.LotSizing
