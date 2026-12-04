module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperLib.Computability.Complexity.ShortPathReachability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barrier-Expansion Combinatorics and Analytic Space Bounds for Directed Reachability

Functional specification, soundness, completeness, size bounds, and real-analytic space bounds for
the outer barrier-expansion loop of the sublinear-space, polynomial-time directed `s`–`t`
connectivity algorithm of Barnes, Buss, Ruzzo, and Schieber (1998), proved under standard Lean
axioms.

Given an `n`-vertex directed graph `I` and short-path horizon `d = bbrsBlocks n = 2 ^ ⌊√(log₂ n)⌋`,
each round maintains a history of `(vertex, radius)` pairs defining a covered set `U` and a current
frontier `B` disjoint from `U` such that every edge leaving `U` lands in `U ∪ B`. Choosing the
step `j* ∈ {1, …, d}` minimizing the shell expansion ratio `|A_{j*}| / |A_{j*-1}|` via exact
integer cross-multiplication adds `A_{j*-1}` to `U` and sets the next frontier to
`A_{j*} \ A_{j*-1}`. Because `(S_{j*} / S_{j*-1})^d ≤ S_d / S_0 ≤ n`, the cumulative history and
frontier size stays bounded by `32 * (n * (Nat.log2 n + 1) / d) + 32`, and after `n` rounds the
frontier is empty so `I.t ∈ U ↔ I ∈ STCON`.

## Main definitions

* `PaperLib.Computability.barrierInCovered`, `PaperLib.Computability.barrierInFrontierReach`,
  `PaperLib.Computability.barrierInShell`, `PaperLib.Computability.barrierShellSize`:
  short-path shell membership and cardinality queries.
* `PaperLib.Computability.barrierBestStep`, `PaperLib.Computability.barrierBestTriple`,
  `PaperLib.Computability.barrierBestJ`: exact cross-multiplication minimizer for the shell
  expansion ratio over `{1, …, bbrsBlocks I.n}`.
* `PaperLib.Computability.barrierInit`, `PaperLib.Computability.barrierStep`,
  `PaperLib.Computability.barrierSolve`: functional outer loop and decision procedure for `STCON`.

## Main results

* `PaperLib.Computability.barrier_traj_bounds`: along every round `k`, all vertices in `histU`,
  `frontier` lie in `{0, …, I.n - 1}`, all radii in `histR` lie in `{0, …, bbrsBlocks I.n - 1}`,
  `histU.length = histR.length`, and
  `histU.length + frontier.length ≤ 32 * (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) + 32`.
* `PaperLib.Computability.barrierSolve_eq_true_iff`: `barrierSolve I = true ↔ I ∈ STCON`.
* `PaperLib.Computability.bbrs_space_terms_le_sublinear`: real-analytic domination of all
  block-Savitch and barrier-expansion space terms by
  `K * (n / 2 ^ ((1 / 2) * √(log₂ n))) + K`.

## References

* G. Barnes, J. F. Buss, W. L. Ruzzo, and B. Schieber, "A sublinear space, polynomial time
  algorithm for directed s-t connectivity", *SIAM Journal on Computing* 27 (1998), no. 5,
  1273–1282, Section 3 (`doi:10.1137/S0097539793256272`).
-/

public section

noncomputable section

namespace PaperLib.Computability

open Cslib Cslib.Complexity

/-! ### 1. Functional Specification of Barrier Expansion -/

/-- Whether vertex `v` is covered by the history `(histU, histR)` via `shortReach`. -/
@[expose] def barrierInCovered (I : STCONInstance) (histU histR : List ℕ) (v : ℕ) : Bool :=
  (List.range histU.length).any fun idx ↦
    shortReach I (histU.getD idx 0) v (histR.getD idx 0)

/-- Whether vertex `v` is reachable from `frontier` within `j` steps via `shortReach`. -/
@[expose] def barrierInFrontierReach (I : STCONInstance) (frontier : List ℕ) (j v : ℕ) : Bool :=
  (List.range frontier.length).any fun idx ↦
    shortReach I (frontier.getD idx 0) v j

/-- Uncovered `j`-shell membership predicate. -/
@[expose] def barrierInShell (I : STCONInstance) (histU histR frontier : List ℕ) (j v : ℕ) : Bool :=
  !(barrierInCovered I histU histR v) && barrierInFrontierReach I frontier j v

/-- Cardinality of the uncovered `j`-shell. -/
@[expose] def barrierShellSize (I : STCONInstance) (histU histR frontier : List ℕ) (j : ℕ) : ℕ :=
  (List.range I.n).countP fun v ↦ barrierInShell I histU histR frontier j v

/-- Single fold step minimizing `S (t + 1) / S t` via exact integer cross-multiplication. -/
@[expose] def barrierBestStep (S : ℕ → ℕ) (acc : ℕ × ℕ × ℕ) (t : ℕ) : ℕ × ℕ × ℕ :=
  let num := S (t + 1)
  let den := S t
  if acc.1 = 0 ∨ num * acc.2.2 ≤ acc.2.1 * den then (t + 1, num, den) else acc

/-- Fold over `t = 0, …, bbrsBlocks I.n - 1` returning `(j*, S j*, S (j* - 1))`. -/
@[expose] def barrierBestTriple (I : STCONInstance) (histU histR frontier : List ℕ) : ℕ × ℕ × ℕ :=
  (List.range (bbrsBlocks I.n)).foldl
    (barrierBestStep (barrierShellSize I histU histR frontier)) (0, 0, 0)

/-- Optimal expansion radius `j* ∈ {1, …, bbrsBlocks I.n}` minimizing the shell ratio. -/
@[expose] def barrierBestJ (I : STCONInstance) (histU histR frontier : List ℕ) : ℕ :=
  (barrierBestTriple I histU histR frontier).1

/-- Initial barrier-expansion state `([], [], [I.s])`. -/
@[expose] def barrierInit (I : STCONInstance) : List ℕ × List ℕ × List ℕ :=
  ([], [], [(I.s : ℕ)])

/-- One round of barrier expansion. -/
@[expose] def barrierStep (I : STCONInstance) (st : List ℕ × List ℕ × List ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let histU := st.1
  let histR := st.2.1
  let frontier := st.2.2
  if frontier.isEmpty then st
  else
    let jStar := barrierBestJ I histU histR frontier
    let histU' := histU ++ frontier
    let histR' := histR ++ List.replicate frontier.length (jStar - 1)
    let frontier' := (List.range I.n).filter fun v ↦
      !(barrierInCovered I histU histR v) &&
      barrierInFrontierReach I frontier jStar v &&
      !(barrierInFrontierReach I frontier (jStar - 1) v)
    (histU', histR', frontier')

/-- Complete barrier-expansion decision procedure for `STCON` (iterating `I.n` rounds). -/
@[expose] def barrierSolve (I : STCONInstance) : Bool :=
  let st := (barrierStep I)^[I.n] (barrierInit I)
  barrierInCovered I st.1 st.2.1 (I.t : ℕ)

@[simp] theorem barrierInCovered_nil (I : STCONInstance) (v : ℕ) :
    barrierInCovered I [] [] v = false := rfl

@[simp] theorem barrierInFrontierReach_nil (I : STCONInstance) (j v : ℕ) :
    barrierInFrontierReach I [] j v = false := rfl

@[simp] theorem barrierInShell_nil_frontier (I : STCONInstance) (histU histR : List ℕ)
    (j v : ℕ) : barrierInShell I histU histR [] j v = false := by
  simp [barrierInShell]

@[simp] theorem barrierStep_nil_frontier (I : STCONInstance) (histU histR : List ℕ) :
    barrierStep I (histU, histR, []) = (histU, histR, []) := rfl

theorem barrierInCovered_eq_any (I : STCONInstance) (histU histR : List ℕ) (v : ℕ) :
    barrierInCovered I histU histR v =
      (List.range histU.length).any fun idx ↦
        shortReach I (histU.getD idx 0) v (histR.getD idx 0) := rfl

theorem barrierInFrontierReach_eq_any (I : STCONInstance) (frontier : List ℕ) (j v : ℕ) :
    barrierInFrontierReach I frontier j v =
      (List.range frontier.length).any fun idx ↦
        shortReach I (frontier.getD idx 0) v j := rfl

theorem barrierInShell_eq_and (I : STCONInstance) (histU histR frontier : List ℕ) (j v : ℕ) :
    barrierInShell I histU histR frontier j v =
      (!(barrierInCovered I histU histR v) && barrierInFrontierReach I frontier j v) := rfl

theorem barrierShellSize_eq_countP (I : STCONInstance) (histU histR frontier : List ℕ) (j : ℕ) :
    barrierShellSize I histU histR frontier j =
      (List.range I.n).countP fun v ↦ barrierInShell I histU histR frontier j v := rfl

theorem barrierBestStep_eq_ite (S : ℕ → ℕ) (acc : ℕ × ℕ × ℕ) (t : ℕ) :
    barrierBestStep S acc t =
      if acc.1 = 0 ∨ S (t + 1) * acc.2.2 ≤ acc.2.1 * S t then (t + 1, S (t + 1), S t)
      else acc := rfl

theorem barrierStep_of_ne_nil (I : STCONInstance) (histU histR frontier : List ℕ)
    (hf : frontier ≠ []) :
    barrierStep I (histU, histR, frontier) =
      (histU ++ frontier,
        histR ++ List.replicate frontier.length (barrierBestJ I histU histR frontier - 1),
        (List.range I.n).filter fun v ↦
          !(barrierInCovered I histU histR v) &&
          barrierInFrontierReach I frontier (barrierBestJ I histU histR frontier) v &&
          !(barrierInFrontierReach I frontier (barrierBestJ I histU histR frontier - 1) v)) := by
  dsimp only [barrierStep]
  have he : frontier.isEmpty = false := by
    cases frontier with
    | nil => exact absurd rfl hf
    | cons _ _ => rfl
  simp [he]

theorem barrierSolve_eq_inCovered (I : STCONInstance) :
    barrierSolve I =
      barrierInCovered I ((barrierStep I)^[I.n] (barrierInit I)).1
        ((barrierStep I)^[I.n] (barrierInit I)).2.1 (I.t : ℕ) := rfl

/-! ### 2. Exact Cross-Multiplication Minimizer and Geometric-Mean Ratio Bound -/

private lemma barrierBestStep_foldl_spec {S : ℕ → ℕ} {d : ℕ}
    (hpos : ∀ j ≤ d, 1 ≤ S j) :
    ∀ m, 1 ≤ m → m ≤ d →
      let res := (List.range m).foldl (barrierBestStep S) (0, 0, 0)
      1 ≤ res.1 ∧ res.1 ≤ m ∧ res.2.1 = S res.1 ∧ res.2.2 = S (res.1 - 1) ∧
        ∀ j, 1 ≤ j → j ≤ m → res.2.1 * S (j - 1) ≤ S j * res.2.2 := by
  intro m hm hmd
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, barrierBestStep, true_or, ↓reduceIte]
      refine ⟨le_rfl, le_rfl, trivial, trivial, fun j hj1 hj2 ↦ ?_⟩
      have : j = 1 := by omega
      subst this; exact le_rfl
    | succ m' =>
      obtain ⟨h1, h2, hnum, hden, hmin⟩ := ih (by omega) (by omega)
      set acc := (List.range (m' + 1)).foldl (barrierBestStep S) (0, 0, 0)
      dsimp only [barrierBestStep]
      have hacc1_ne : acc.1 ≠ 0 := by omega
      have hden_pos : 1 ≤ acc.2.2 := by rw [hden]; exact hpos (acc.1 - 1) (by omega)
      split_ifs with hcond
      · rcases hcond with h0 | hcmp
        · exact absurd h0 hacc1_ne
        · refine ⟨by omega, by omega, rfl, rfl, fun j hj1 hjm ↦ ?_⟩
          rcases eq_or_lt_of_le hjm with rfl | hlt
          · exact le_rfl
          · have hj_prev := hmin j hj1 (by omega)
            have hmul : (S (m' + 1 + 1) * S (j - 1)) * acc.2.2 ≤
                (S j * S (m' + 1)) * acc.2.2 := by
              calc (S (m' + 1 + 1) * S (j - 1)) * acc.2.2
                  = (S (m' + 1 + 1) * acc.2.2) * S (j - 1) := by ring
                _ ≤ (acc.2.1 * S (m' + 1)) * S (j - 1) := Nat.mul_le_mul_right _ hcmp
                _ = (acc.2.1 * S (j - 1)) * S (m' + 1) := by ring
                _ ≤ (S j * acc.2.2) * S (m' + 1) := Nat.mul_le_mul_right _ hj_prev
                _ = (S j * S (m' + 1)) * acc.2.2 := by ring
            exact Nat.le_of_mul_le_mul_right hmul hden_pos
      · push Not at hcond
        refine ⟨h1, by omega, hnum, hden, fun j hj1 hjm ↦ ?_⟩
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · simp only [Nat.add_sub_cancel]
          exact Nat.le_of_lt hcond.2
        · exact hmin j hj1 (by omega)

private lemma min_ratio_le_rpow {S : ℕ → ℕ} {d n jStar : ℕ} (hd : 1 ≤ d)
    (hpos : ∀ j ≤ d, 1 ≤ S j) (hSd : S d ≤ n) (hj1 : 1 ≤ jStar) (hjd : jStar ≤ d)
    (hmin : ∀ j, 1 ≤ j → j ≤ d → S jStar * S (j - 1) ≤ S j * S (jStar - 1)) :
    (S jStar : ℝ) / (S (jStar - 1) : ℝ) ≤ Real.exp (Real.log (n : ℝ) / (d : ℝ)) := by
  have hden_pos : (0 : ℝ) < (S (jStar - 1) : ℝ) := by
    exact_mod_cast (hpos (jStar - 1) (by omega))
  have hS0_pos : (1 : ℝ) ≤ (S 0 : ℝ) := by exact_mod_cast (hpos 0 (Nat.zero_le _))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := (hpos d le_rfl).trans hSd
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set q : ℝ := (S jStar : ℝ) / (S (jStar - 1) : ℝ)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_pow : q ^ d ≤ (n : ℝ) := by
    have hq_pow_div : ∀ k ≤ d, q ^ k ≤ (S k : ℝ) / (S 0 : ℝ) := by
      intro k hk
      induction k with
      | zero =>
        have h0 : (S 0 : ℝ) ≠ 0 := by
          exact_mod_cast (by have := hpos 0 (Nat.zero_le _); omega : S 0 ≠ 0)
        simp [div_self h0]
      | succ k ih =>
        have hk_pos : (0 : ℝ) < (S k : ℝ) := by exact_mod_cast (hpos k (by omega))
        have hnat : S jStar * S k ≤ S (k + 1) * S (jStar - 1) := by
          simpa using hmin (k + 1) (by omega) (by omega)
        have hq_le : q ≤ (S (k + 1) : ℝ) / (S k : ℝ) :=
          (div_le_div_iff₀ hden_pos hk_pos).mpr (by exact_mod_cast hnat)
        calc q ^ (k + 1) = q ^ k * q := pow_succ q k
          _ ≤ ((S k : ℝ) / (S 0 : ℝ)) * ((S (k + 1) : ℝ) / (S k : ℝ)) :=
                mul_le_mul (ih (by omega)) hq_le hq_nonneg (by positivity)
          _ = (S (k + 1) : ℝ) / (S 0 : ℝ) := by field_simp [hk_pos.ne']
    have hSd_le : (S d : ℝ) / (S 0 : ℝ) ≤ (n : ℝ) := by
      calc (S d : ℝ) / (S 0 : ℝ) ≤ (S d : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hS0_pos
        _ = (S d : ℝ) := div_one _
        _ ≤ (n : ℝ) := by exact_mod_cast hSd
    exact (hq_pow_div d le_rfl).trans hSd_le
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (S jStar : ℝ) := by exact_mod_cast (hpos jStar hjd)
    positivity
  have hlog : (d : ℝ) * Real.log q ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hq_pos d) hq_pow
    rwa [Real.log_pow] at h1
  have hlog_div : Real.log q ≤ Real.log (n : ℝ) / (d : ℝ) :=
    (le_div_iff₀ hd_pos).mpr (by linarith)
  calc q = Real.exp (Real.log q) := (Real.exp_log hq_pos).symm
    _ ≤ Real.exp (Real.log (n : ℝ) / (d : ℝ)) := Real.exp_le_exp.mpr hlog_div

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith

private lemma sq_add_one_le_two_pow {r : ℕ} (hr : 6 ≤ r) : (r + 1) ^ 2 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h6 : 6 ≤ r
    · have hih := ih h6
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have hquad : (r + 1 + 1) ^ 2 ≤ 2 * (r + 1) ^ 2 := by nlinarith
      omega
    · have hr5 : r = 5 := by omega
      subst hr5
      norm_num

/-! ### 3. Barrier-Expansion Invariants, Size Bounds, and Correctness -/

private def coveredSet (I : STCONInstance) (histU histR : List ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun v ↦ barrierInCovered I histU histR v.1 = true

private def frontierSet (I : STCONInstance) (frontier : List ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun v ↦ v.1 ∈ frontier

private def shellSet (I : STCONInstance) (histU histR frontier : List ℕ) (j : ℕ) :
    Finset (Fin I.n) :=
  Finset.univ.filter fun v ↦ barrierInShell I histU histR frontier j v.1 = true

private lemma mem_coveredSet_iff (I : STCONInstance) {histU histR : List ℕ}
    (hlen : histU.length = histR.length)
    (hu : ∀ u ∈ histU, u < I.n) (hr : ∀ r ∈ histR, r < bbrsBlocks I.n) (v : Fin I.n) :
    v ∈ coveredSet I histU histR ↔
      ∃ idx < histU.length, ∃ (hidx : histU.getD idx 0 < I.n),
        Relation.RelatesWithinSteps I.Adj ⟨histU.getD idx 0, hidx⟩ v (histR.getD idx 0) := by
  simp only [coveredSet, Finset.mem_filter, Finset.mem_univ, true_and, barrierInCovered,
    List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨idx, hidx, hsr⟩
    have hu_idx : histU.getD idx 0 < I.n := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact hu _ (List.getElem_mem hidx)
    have hr_idx : histR.getD idx 0 ≤ bbrsBlocks I.n := by
      have hidx' : idx < histR.length := hlen ▸ hidx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
      exact (hr _ (List.getElem_mem hidx')).le
    rw [shortReach_eq_true_iff hu_idx v.isLt hr_idx] at hsr
    exact ⟨idx, hidx, hu_idx, hsr⟩
  · rintro ⟨idx, hidx, hu_idx, hrel⟩
    have hr_idx : histR.getD idx 0 ≤ bbrsBlocks I.n := by
      have hidx' : idx < histR.length := hlen ▸ hidx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
      exact (hr _ (List.getElem_mem hidx')).le
    exact ⟨idx, hidx, (shortReach_eq_true_iff hu_idx v.isLt hr_idx).mpr hrel⟩

private lemma barrierInFrontierReach_iff (I : STCONInstance) {frontier : List ℕ}
    (hf : ∀ u ∈ frontier, u < I.n) {j : ℕ} (hj : j ≤ bbrsBlocks I.n) (v : Fin I.n) :
    barrierInFrontierReach I frontier j v.1 = true ↔
      ∃ u ∈ frontier, ∃ (hu : u < I.n), Relation.RelatesWithinSteps I.Adj ⟨u, hu⟩ v j := by
  simp only [barrierInFrontierReach, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨idx, hidx, hsr⟩
    have hu_mem : frontier[idx] ∈ frontier := List.getElem_mem hidx
    have hu_lt : frontier[idx] < I.n := hf _ hu_mem
    have hget : frontier.getD idx 0 = frontier[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hget, shortReach_eq_true_iff hu_lt v.isLt hj] at hsr
    exact ⟨frontier[idx], hu_mem, hu_lt, hsr⟩
  · rintro ⟨u, hu_mem, hu_lt, hrel⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu_mem
    refine ⟨idx, hidx, ?_⟩
    have hget : frontier.getD idx 0 = frontier[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hget]
    exact (shortReach_eq_true_iff hu_lt v.isLt hj).mpr hrel

private lemma countP_range_eq_card_finset (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun v : Fin n ↦ p v.1 = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range n).filter p).Nodup := List.nodup_range.filter p
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun (a : ℕ) ha ↦
      ⟨a, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (List.mem_filter.mp (List.mem_toFinset.mp ha)).2)
    (fun a₁ _ a₂ _ heq ↦ by simpa using congrArg Fin.val heq)
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hv⟩), rfl⟩)

private lemma barrierShellSize_eq_card (I : STCONInstance) (histU histR frontier : List ℕ)
    (j : ℕ) :
    barrierShellSize I histU histR frontier j = (shellSet I histU histR frontier j).card :=
  countP_range_eq_card_finset I.n (fun v ↦ barrierInShell I histU histR frontier j v)

private lemma length_eq_card_frontierSet (I : STCONInstance) {frontier : List ℕ}
    (hnd : frontier.Nodup) (hbound : ∀ u ∈ frontier, u < I.n) :
    frontier.length = (frontierSet I frontier).card := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun (a : ℕ) ha ↦ ⟨a, hbound a (List.mem_toFinset.mp ha)⟩)
    (fun a ha ↦ by simp [frontierSet, List.mem_toFinset.mp ha])
    (fun a₁ _ a₂ _ heq ↦ by simpa using congrArg Fin.val heq)
    (fun v hv ↦ by
      simp only [frontierSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v.1, List.mem_toFinset.mpr hv, rfl⟩)

private structure BarrierInv (I : STCONInstance) (k : ℕ)
    (st : List ℕ × List ℕ × List ℕ) : Prop where
  len_eq : st.1.length = st.2.1.length
  histU_lt : ∀ u ∈ st.1, u < I.n
  histR_lt : ∀ r ∈ st.2.1, r < bbrsBlocks I.n
  frontier_lt : ∀ u ∈ st.2.2, u < I.n
  frontier_nodup : st.2.2.Nodup
  frontier_disj : ∀ v : Fin I.n, v ∈ frontierSet I st.2.2 → v ∉ coveredSet I st.1 st.2.1
  src_mem : I.s ∈ coveredSet I st.1 st.2.1 ∨ I.s ∈ frontierSet I st.2.2
  reach_cov : ∀ v ∈ coveredSet I st.1 st.2.1, Relation.ReflTransGen I.Adj I.s v
  reach_front : ∀ v ∈ frontierSet I st.2.2, Relation.ReflTransGen I.Adj I.s v
  barrier : ∀ u v : Fin I.n, u ∈ coveredSet I st.1 st.2.1 → I.Adj u v →
    v ∈ coveredSet I st.1 st.2.1 ∨ v ∈ frontierSet I st.2.2
  progress : st.2.2 = [] ∨ k ≤ (coveredSet I st.1 st.2.1).card
  size_nat : st.1.length ≤ (coveredSet I st.1 st.2.1).card
  size_real : ((st.1.length + st.2.2.length : ℕ) : ℝ) ≤
    1 + (Real.exp (Real.log (I.n : ℝ) / (bbrsBlocks I.n : ℝ)) - 1) *
      ((coveredSet I st.1 st.2.1).card : ℝ)

private lemma barrierInv_init (I : STCONInstance) : BarrierInv I 0 (barrierInit I) where
  len_eq := rfl
  histU_lt := by simp [barrierInit]
  histR_lt := by simp [barrierInit]
  frontier_lt := by simp [barrierInit, I.s.isLt]
  frontier_nodup := List.nodup_singleton _
  frontier_disj := by simp [barrierInit, coveredSet, barrierInCovered]
  src_mem := Or.inr (by simp [barrierInit, frontierSet])
  reach_cov := by simp [barrierInit, coveredSet, barrierInCovered]
  reach_front := by
    intro v hv
    simp only [barrierInit, frontierSet, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_singleton] at hv
    have hveq : v = I.s := Fin.ext hv
    rw [hveq]
  barrier := by simp [barrierInit, coveredSet, barrierInCovered]
  progress := Or.inr (Nat.zero_le _)
  size_nat := Nat.zero_le _
  size_real := by simp [barrierInit, coveredSet, barrierInCovered]

private lemma barrierInv_step (I : STCONInstance) {k : ℕ} {st : List ℕ × List ℕ × List ℕ}
    (hinv : BarrierInv I k st) : BarrierInv I (k + 1) (barrierStep I st) := by
  rcases st with ⟨histU, histR, frontier⟩
  dsimp only [barrierStep]
  by_cases hempty : frontier.isEmpty = true
  · simp only [hempty, ↓reduceIte]
    have hfnil : frontier = [] := List.isEmpty_iff.mp hempty
    exact { hinv with progress := Or.inl hfnil }
  · have hemptyF : frontier.isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [hemptyF, Bool.false_eq_true, ↓reduceIte]
    have hlen_eq : histU.length = histR.length := hinv.len_eq
    have hfne : frontier ≠ [] := fun h ↦ hempty (by simp [h])
    set d := bbrsBlocks I.n
    have hd_pos : 1 ≤ d := bbrsBlocks_pos I.n
    set U := coveredSet I histU histR
    set B := frontierSet I frontier
    set S := barrierShellSize I histU histR frontier
    have hA0 : shellSet I histU histR frontier 0 = B := by
      ext v
      simp only [shellSet, B, frontierSet, Finset.mem_filter, Finset.mem_univ, true_and,
        barrierInShell, Bool.and_eq_true, Bool.not_eq_true']
      rw [barrierInFrontierReach_iff I hinv.frontier_lt (Nat.zero_le _)]
      constructor
      · rintro ⟨_, u, hu_mem, hu_lt, hrel⟩
        rw [Relation.relatesWithinSteps_iff_relatesInSteps_reflGen] at hrel
        have hfin := Relation.RelatesInSteps.zero hrel
        have hval : u = v.1 := congrArg Fin.val hfin
        rwa [← hval]
      · intro hv
        have hv_notU : barrierInCovered I histU histR v.1 = false := by
          have := hinv.frontier_disj v (by simp [frontierSet, hv])
          simpa [coveredSet] using this
        refine ⟨hv_notU, v.1, hv, v.isLt, ?_⟩
        rw [Relation.relatesWithinSteps_iff_relatesInSteps_reflGen]
        exact Relation.relatesInSteps_self v 0
    have hA_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ ≤ d →
        shellSet I histU histR frontier j₁ ⊆ shellSet I histU histR frontier j₂ := by
      intro j₁ j₂ hj12 hj2 v hv
      simp only [shellSet, Finset.mem_filter, Finset.mem_univ, true_and, barrierInShell,
        Bool.and_eq_true, Bool.not_eq_true'] at hv ⊢
      refine ⟨hv.1, ?_⟩
      rw [barrierInFrontierReach_iff I hinv.frontier_lt hj2]
      rw [barrierInFrontierReach_iff I hinv.frontier_lt (hj12.trans hj2)] at hv
      obtain ⟨u, hu_mem, hu_lt, hrel⟩ := hv.2
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hj12
      refine ⟨u, hu_mem, hu_lt, ?_⟩
      rw [Relation.RelatesWithinSteps.add_iff]
      refine ⟨v, hrel, ?_⟩
      rw [Relation.relatesWithinSteps_iff_relatesInSteps_reflGen]
      exact Relation.relatesInSteps_self v δ
    have hB_pos : 1 ≤ B.card := by
      rw [← length_eq_card_frontierSet I hinv.frontier_nodup hinv.frontier_lt]
      exact List.length_pos_of_ne_nil hfne
    have hS_pos : ∀ j ≤ d, 1 ≤ S j := by
      intro j hj
      dsimp only [S]
      rw [barrierShellSize_eq_card]
      calc 1 ≤ B.card := hB_pos
        _ = (shellSet I histU histR frontier 0).card := by rw [hA0]
        _ ≤ (shellSet I histU histR frontier j).card :=
            Finset.card_le_card (hA_mono (Nat.zero_le j) hj)
    have hSd_le : S d ≤ I.n := by
      dsimp only [S]
      rw [barrierShellSize_eq_card]
      calc (shellSet I histU histR frontier d).card ≤ (Finset.univ : Finset (Fin I.n)).card :=
            Finset.card_le_univ _
        _ = I.n := by simp
    set jStar := barrierBestJ I histU histR frontier
    have hjSpec : 1 ≤ jStar ∧ jStar ≤ d ∧
        (barrierBestTriple I histU histR frontier).2.1 = S jStar ∧
        (barrierBestTriple I histU histR frontier).2.2 = S (jStar - 1) ∧
        ∀ j, 1 ≤ j → j ≤ d →
          (barrierBestTriple I histU histR frontier).2.1 * S (j - 1) ≤
            S j * (barrierBestTriple I histU histR frontier).2.2 :=
      barrierBestStep_foldl_spec hS_pos d hd_pos le_rfl
    obtain ⟨hj1, hjd, hnum, hden, hmin⟩ := hjSpec
    set histU' := histU ++ frontier
    set histR' := histR ++ List.replicate frontier.length (jStar - 1)
    set frontier' := (List.range I.n).filter fun v ↦
      !(barrierInCovered I histU histR v) &&
      barrierInFrontierReach I frontier jStar v &&
      !(barrierInFrontierReach I frontier (jStar - 1) v)
    have hlen' : histU'.length = histR'.length := by
      simp [histU', histR', hlen_eq]
    have hu' : ∀ u ∈ histU', u < I.n := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hinv.histU_lt u h1
      · exact hinv.frontier_lt u h2
    have hr' : ∀ r ∈ histR', r < d := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hinv.histR_lt r h1
      · rw [List.mem_replicate] at h2
        omega
    have hf'_lt : ∀ u ∈ frontier', u < I.n := fun u hu ↦
      List.mem_range.mp (List.mem_filter.mp hu).1
    have hf'_nd : frontier'.Nodup := List.nodup_range.filter _
    set W := shellSet I histU histR frontier (jStar - 1)
    set Astar := shellSet I histU histR frontier jStar
    have hW_sub_Astar : W ⊆ Astar := hA_mono (by omega) hjd
    have hU_disj_W : Disjoint U W := by
      rw [Finset.disjoint_left]
      intro v hvU hvW
      simp only [U, coveredSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
      simp only [W, shellSet, Finset.mem_filter, Finset.mem_univ, true_and, barrierInShell,
        Bool.and_eq_true, Bool.not_eq_true'] at hvW
      rw [hvU] at hvW; cases hvW.1
    have hU'_eq : coveredSet I histU' histR' = U ∪ W := by
      ext v
      rw [Finset.mem_union, mem_coveredSet_iff I hlen' hu' hr',
        mem_coveredSet_iff I hinv.len_eq hinv.histU_lt hinv.histR_lt]
      simp only [W, shellSet, Finset.mem_filter, Finset.mem_univ, true_and, barrierInShell,
        Bool.and_eq_true, Bool.not_eq_true']
      rw [barrierInFrontierReach_iff I hinv.frontier_lt (by omega)]
      constructor
      · rintro ⟨idx, hidx, hu_idx, hrel⟩
        by_cases hlt : idx < histU.length
        · left
          have hgU : histU'.getD idx 0 = histU.getD idx 0 := by
            simp [histU', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have hgR : histR'.getD idx 0 = histR.getD idx 0 := by
            simp [histR', List.getD_eq_getElem?_getD,
              List.getElem?_append_left (hinv.len_eq ▸ hlt)]
          refine ⟨idx, hlt, hgU ▸ hu_idx, ?_⟩
          convert hrel using 1
          · exact Fin.ext hgU.symm
          · exact hgR.symm
        · by_cases hvU : barrierInCovered I histU histR v.1 = true
          · left
            exact (mem_coveredSet_iff I hinv.len_eq hinv.histU_lt hinv.histR_lt v).mp
              (by simp [coveredSet, hvU])
          · right
            have hvF : barrierInCovered I histU histR v.1 = false := Bool.eq_false_iff.mpr hvU
            refine ⟨hvF, ?_⟩
            have hge : histU.length ≤ idx := not_lt.mp hlt
            have hsub_lt : idx - histU.length < frontier.length := by
              simp only [histU', List.length_append] at hidx; omega
            have hgU : histU'.getD idx 0 = frontier[idx - histU.length] := by
              simp [histU', List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
                List.getElem?_eq_getElem hsub_lt]
            have hgR : histR'.getD idx 0 = jStar - 1 := by
              have hge' : histR.length ≤ idx := hlen_eq ▸ hge
              have hsub' : idx - histR.length < frontier.length := hlen_eq ▸ hsub_lt
              simp [histR', List.getD_eq_getElem?_getD, List.getElem?_append_right hge', hsub']
            refine ⟨frontier[idx - histU.length], List.getElem_mem hsub_lt,
              hinv.frontier_lt _ (List.getElem_mem hsub_lt), ?_⟩
            convert hrel using 1
            · exact Fin.ext hgU.symm
            · exact hgR.symm
      · rintro (⟨idx, hlt, hu_idx, hrel⟩ | ⟨_, u, hu_mem, hu_lt, hrel⟩)
        · have hlt' : idx < histU'.length := by simp [histU']; omega
          have hgU : histU'.getD idx 0 = histU.getD idx 0 := by
            simp [histU', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have hgR : histR'.getD idx 0 = histR.getD idx 0 := by
            simp [histR', List.getD_eq_getElem?_getD,
              List.getElem?_append_left (hlen_eq ▸ hlt)]
          refine ⟨idx, hlt', hgU.symm ▸ hu_idx, ?_⟩
          rw [hgR]
          convert hrel using 1
          exact Fin.ext hgU
        · obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hu_mem
          have hidx' : histU.length + j < histU'.length := by simp [histU', hj_lt]
          have hgU : histU'.getD (histU.length + j) 0 = frontier[j] := by
            simp [histU', List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_right _ _),
              List.getElem?_eq_getElem hj_lt]
          have hgR : histR'.getD (histU.length + j) 0 = jStar - 1 := by
            have hge' : histR.length ≤ histU.length + j := by omega
            have hsub : histU.length + j - histR.length = j := by omega
            simp [histR', List.getD_eq_getElem?_getD, List.getElem?_append_right hge', hsub, hj_lt]
          refine ⟨histU.length + j, hidx', hgU.symm ▸ hu_lt, ?_⟩
          rw [hgR]
          convert hrel using 1
          exact Fin.ext hgU
    have hB'_eq : frontierSet I frontier' = Astar \ W := by
      ext v
      simp only [frontierSet, Astar, W, shellSet, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, frontier', List.mem_filter, List.mem_range, v.isLt,
        barrierInShell, Bool.and_eq_true, Bool.not_eq_true']
      cases barrierInCovered I histU histR v.1 <;>
        cases barrierInFrontierReach I frontier jStar v.1 <;>
        cases barrierInFrontierReach I frontier (jStar - 1) v.1 <;> simp
    have hU'_card : (coveredSet I histU' histR').card = U.card + W.card := by
      rw [hU'_eq, Finset.card_union_of_disjoint hU_disj_W]
    have hB'_card : (frontierSet I frontier').card = Astar.card - W.card := by
      rw [hB'_eq, Finset.card_sdiff_of_subset hW_sub_Astar]
    have hB_sub_W : B ⊆ W := by rw [← hA0]; exact hA_mono (Nat.zero_le _) (by omega)
    have hW_ge_B : B.card ≤ W.card := Finset.card_le_card hB_sub_W
    have hW_eq_S : W.card = S (jStar - 1) :=
      (barrierShellSize_eq_card I histU histR frontier _).symm
    have hAstar_eq_S : Astar.card = S jStar :=
      (barrierShellSize_eq_card I histU histR frontier _).symm
    have hB'_real : (frontier'.length : ℝ) ≤
        (Real.exp (Real.log (I.n : ℝ) / (d : ℝ)) - 1) * (W.card : ℝ) := by
      rw [length_eq_card_frontierSet I hf'_nd hf'_lt, hB'_card]
      have hratio := min_ratio_le_rpow hd_pos hS_pos hSd_le hj1 hjd
        (fun j hj1' hjd' ↦ by simpa [hnum, hden] using hmin j hj1' hjd')
      have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
        rw [hW_eq_S]; exact_mod_cast (hS_pos (jStar - 1) (by omega))
      have hle_W : W.card ≤ Astar.card := Finset.card_le_card hW_sub_Astar
      rw [Nat.cast_sub hle_W]
      rw [← hW_eq_S, ← hAstar_eq_S] at hratio
      have hmul := (div_le_iff₀ hW_pos).mp hratio
      linarith
    refine
      { len_eq := hlen'
        histU_lt := hu'
        histR_lt := hr'
        frontier_lt := hf'_lt
        frontier_nodup := hf'_nd
        frontier_disj := ?_
        src_mem := ?_
        reach_cov := ?_
        reach_front := ?_
        barrier := ?_
        progress := ?_
        size_nat := ?_
        size_real := ?_ }
    · intro v hvB' hvU'
      rw [hB'_eq, Finset.mem_sdiff] at hvB'
      rw [hU'_eq, Finset.mem_union] at hvU'
      rcases hvU' with hvU | hvW
      · simp only [Astar, shellSet, Finset.mem_filter, Finset.mem_univ, true_and,
          barrierInShell, Bool.and_eq_true, Bool.not_eq_true'] at hvB'
        simp only [U, coveredSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
        rw [hvU] at hvB'; cases hvB'.1.1
      · exact hvB'.2 hvW
    · left
      rw [hU'_eq, Finset.mem_union]
      rcases hinv.src_mem with hsU | hsB
      · exact Or.inl hsU
      · exact Or.inr (hB_sub_W hsB)
    · intro v hvU'
      rw [hU'_eq, Finset.mem_union] at hvU'
      rcases hvU' with hvU | hvW
      · exact hinv.reach_cov v hvU
      · simp only [W, shellSet, Finset.mem_filter, Finset.mem_univ, true_and, barrierInShell,
          Bool.and_eq_true] at hvW
        rw [barrierInFrontierReach_iff I hinv.frontier_lt (by omega)] at hvW
        obtain ⟨u, hu_mem, hu_lt, hrel⟩ := hvW.2
        exact (hinv.reach_front ⟨u, hu_lt⟩ (by simp [frontierSet, hu_mem])).trans hrel.reflTransGen
    · intro v hvB'
      rw [hB'_eq, Finset.mem_sdiff] at hvB'
      have hvA := hvB'.1
      simp only [Astar, shellSet, Finset.mem_filter, Finset.mem_univ, true_and, barrierInShell,
        Bool.and_eq_true] at hvA
      rw [barrierInFrontierReach_iff I hinv.frontier_lt hjd] at hvA
      obtain ⟨u, hu_mem, hu_lt, hrel⟩ := hvA.2
      exact (hinv.reach_front ⟨u, hu_lt⟩ (by simp [frontierSet, hu_mem])).trans hrel.reflTransGen
    · intro x y hxU' hxy
      rw [hU'_eq, Finset.mem_union] at hxU' ⊢
      rw [hB'_eq, Finset.mem_sdiff]
      rcases hxU' with hxU | hxW
      · rcases hinv.barrier x y hxU hxy with hyU | hyB
        · exact Or.inl (Or.inl hyU)
        · exact Or.inl (Or.inr (hB_sub_W hyB))
      · by_cases hyU : y ∈ U
        · exact Or.inl (Or.inl hyU)
        · by_cases hyW : y ∈ W
          · exact Or.inl (Or.inr hyW)
          · right
            refine ⟨?_, hyW⟩
            simp only [Astar, shellSet, Finset.mem_filter, Finset.mem_univ, true_and,
              barrierInShell, Bool.and_eq_true, Bool.not_eq_true']
            have hyU_f : barrierInCovered I histU histR y.1 = false := by
              simpa [U, coveredSet] using hyU
            refine ⟨hyU_f, ?_⟩
            rw [barrierInFrontierReach_iff I hinv.frontier_lt hjd]
            simp only [W, shellSet, Finset.mem_filter, Finset.mem_univ, true_and,
              barrierInShell, Bool.and_eq_true] at hxW
            rw [barrierInFrontierReach_iff I hinv.frontier_lt (by omega)] at hxW
            obtain ⟨u, hu_mem, hu_lt, hrel⟩ := hxW.2
            refine ⟨u, hu_mem, hu_lt, ?_⟩
            rw [show jStar = (jStar - 1) + 1 by omega, Relation.RelatesWithinSteps.succ_iff]
            exact ⟨x, hrel, Relation.ReflGen.single hxy⟩
    · right
      rw [hU'_card]
      rcases hinv.progress with hnil | hprog
      · exact absurd hnil hfne
      · have hprog' : k ≤ U.card := hprog
        omega
    · rw [hU'_card, List.length_append,
        length_eq_card_frontierSet I hinv.frontier_nodup hinv.frontier_lt]
      dsimp only
      have hsz : histU.length ≤ U.card := hinv.size_nat
      have hB_le : (frontierSet I frontier).card ≤ W.card := hW_ge_B
      omega
    · rw [hU'_card, List.length_append]
      push_cast
      have hprev := hinv.size_real
      push_cast at hprev
      linarith

private lemma barrierInv_iterate (I : STCONInstance) (k : ℕ) :
    BarrierInv I k ((barrierStep I)^[k] (barrierInit I)) := by
  induction k with
  | zero => exact barrierInv_init I
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact barrierInv_step I ih

/-- **Uniform trajectory validity and sublinear size bound**: for every round `k`, all stored
vertices lie in `{0, …, I.n - 1}`, all stored radii lie in `{0, …, bbrsBlocks I.n - 1}`, the two
history lists have equal length, and `histU.length + frontier.length` is bounded by
`32 * (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) + 32`. -/
theorem barrier_traj_bounds (I : STCONInstance) (k : ℕ) :
    let st := (barrierStep I)^[k] (barrierInit I)
    st.1.length = st.2.1.length ∧
      (∀ u ∈ st.1, u < I.n) ∧
      (∀ r ∈ st.2.1, r < bbrsBlocks I.n) ∧
      (∀ u ∈ st.2.2, u < I.n) ∧
      st.1.length + st.2.2.length ≤
        32 * (I.n * (Nat.log2 I.n + 1) / bbrsBlocks I.n) + 32 := by
  have hinv := barrierInv_iterate I k
  set st := (barrierStep I)^[k] (barrierInit I)
  refine ⟨hinv.len_eq, hinv.histU_lt, hinv.histR_lt, hinv.frontier_lt, ?_⟩
  set n := I.n
  set r := bbrsDepth n
  set d := bbrsBlocks n
  have hd_pos : 1 ≤ d := bbrsBlocks_pos n
  by_cases hr6 : r < 6
  · have hd_le : d ≤ 32 := by
      have : r ≤ 5 := by omega
      rw [show d = 2 ^ r from bbrsBlocks_eq n]
      exact (Nat.pow_le_pow_right (by decide) this).trans (by norm_num)
    have hdisj : Disjoint (coveredSet I st.1 st.2.1) (frontierSet I st.2.2) := by
      rw [Finset.disjoint_right]
      exact hinv.frontier_disj
    have htot : st.1.length + st.2.2.length ≤ n := by
      rw [length_eq_card_frontierSet I hinv.frontier_nodup hinv.frontier_lt]
      calc st.1.length + (frontierSet I st.2.2).card
          ≤ (coveredSet I st.1 st.2.1).card + (frontierSet I st.2.2).card :=
            Nat.add_le_add_right hinv.size_nat _
        _ = (coveredSet I st.1 st.2.1 ∪ frontierSet I st.2.2).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    have hdiv : n ≤ d * (n / d) + d := by
      have h1 := Nat.div_add_mod n d
      have h2 := Nat.mod_lt n hd_pos
      omega
    have hmul1 : d * (n / d) ≤ 32 * (n / d) := Nat.mul_le_mul_right _ hd_le
    have hdiv_mono : n / d ≤ n * (Nat.log2 n + 1) / d :=
      Nat.div_le_div_right (Nat.le_mul_of_pos_right n (Nat.succ_pos _))
    have hmul2 : 32 * (n / d) ≤ 32 * (n * (Nat.log2 n + 1) / d) :=
      Nat.mul_le_mul_left 32 hdiv_mono
    omega
  · have hr_ge : 6 ≤ r := not_lt.mp hr6
    have hsq_le : (r + 1) ^ 2 ≤ d := by
      rw [show d = 2 ^ r from bbrsBlocks_eq n]
      exact sq_add_one_le_two_pow hr_ge
    have hlog2_lt : Nat.log2 n < (r + 1) ^ 2 := by
      simpa [sq] using lt_succ_bbrsDepth_sq n
    have hlog2_le : Nat.log2 n + 1 ≤ d := by omega
    have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by
      have hn_lt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast I.n_pos
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2e
      calc Real.log (n : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (Nat.log2 n + 1)) :=
            Real.log_le_log hn_pos (by exact_mod_cast hn_lt.le)
        _ = ((Nat.log2 n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_lt1 (by positivity)
        _ = ((Nat.log2 n + 1 : ℕ) : ℝ) := mul_one _
    have hx0 : 0 ≤ Real.log (n : ℝ) / (d : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast I.n_pos)) (by positivity)
    have hx1 : Real.log (n : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hd_pos)]
      exact hlog_le.trans (by exact_mod_cast hlog2_le)
    have hexp : Real.exp (Real.log (n : ℝ) / (d : ℝ)) - 1 ≤
        2 * ((Nat.log2 n + 1 : ℕ) : ℝ) / (d : ℝ) := by
      have h1 := exp_le_one_add_two_mul hx0 hx1
      have h2 : Real.log (n : ℝ) / (d : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
      have h3 : 2 * (Real.log (n : ℝ) / (d : ℝ)) ≤ 2 * ((Nat.log2 n + 1 : ℕ) : ℝ) / (d : ℝ) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith
    have hU_le : ((coveredSet I st.1 st.2.1).card : ℝ) ≤ (n : ℝ) := by
      have hcard : (coveredSet I st.1 st.2.1).card ≤ n := by
        calc (coveredSet I st.1 st.2.1).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_univ _
          _ = n := by simp
      exact_mod_cast hcard
    have hreal : ((st.1.length + st.2.2.length : ℕ) : ℝ) ≤
        1 + 2 * ((n * (Nat.log2 n + 1) : ℕ) : ℝ) / (d : ℝ) := by
      calc ((st.1.length + st.2.2.length : ℕ) : ℝ)
          ≤ 1 + (Real.exp (Real.log (n : ℝ) / (d : ℝ)) - 1) *
              ((coveredSet I st.1 st.2.1).card : ℝ) := hinv.size_real
        _ ≤ 1 + (2 * ((Nat.log2 n + 1 : ℕ) : ℝ) / (d : ℝ)) * (n : ℝ) := by
            gcongr
        _ = 1 + 2 * ((n * (Nat.log2 n + 1) : ℕ) : ℝ) / (d : ℝ) := by
            push_cast; ring
    have hnat_div : ((n * (Nat.log2 n + 1) : ℕ) : ℝ) / (d : ℝ) ≤
        ((n * (Nat.log2 n + 1) / d + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hd_pos)]
      have hmod := Nat.div_add_mod (n * (Nat.log2 n + 1)) d
      have hlt := Nat.mod_lt (n * (Nat.log2 n + 1)) hd_pos
      have hle : n * (Nat.log2 n + 1) ≤ (n * (Nat.log2 n + 1) / d + 1) * d := by
        have : (n * (Nat.log2 n + 1) / d + 1) * d = d * (n * (Nat.log2 n + 1) / d) + d := by ring
        omega
      exact_mod_cast hle
    have hbound_r : ((st.1.length + st.2.2.length : ℕ) : ℝ) ≤
        ((32 * (n * (Nat.log2 n + 1) / d) + 32 : ℕ) : ℝ) := by
      rw [mul_div_assoc] at hreal
      push_cast at hreal hnat_div ⊢
      linarith
    exact_mod_cast hbound_r

/-- After `I.n` rounds of `barrierStep`, the frontier list is guaranteed to be empty. -/
theorem barrier_frontier_nil (I : STCONInstance) :
    ((barrierStep I)^[I.n] (barrierInit I)).2.2 = [] := by
  have hinv := barrierInv_iterate I I.n
  set st := (barrierStep I)^[I.n] (barrierInit I)
  rcases hinv.progress with hnil | hge
  · exact hnil
  · by_contra hne
    have hdisj : Disjoint (coveredSet I st.1 st.2.1) (frontierSet I st.2.2) := by
      rw [Finset.disjoint_right]
      exact hinv.frontier_disj
    have hB_pos : 1 ≤ (frontierSet I st.2.2).card := by
      rw [← length_eq_card_frontierSet I hinv.frontier_nodup hinv.frontier_lt]
      exact List.length_pos_of_ne_nil hne
    have htot : (coveredSet I st.1 st.2.1).card + (frontierSet I st.2.2).card ≤ I.n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (coveredSet I st.1 st.2.1 ∪ frontierSet I st.2.2).card
          ≤ (Finset.univ : Finset (Fin I.n)).card := Finset.card_le_univ _
        _ = I.n := by simp
    omega

/-- **Soundness and completeness of `barrierSolve`**: `barrierSolve I = true ↔ I ∈ STCON`. -/
theorem barrierSolve_eq_true_iff (I : STCONInstance) :
    barrierSolve I = true ↔ I ∈ STCON := by
  have hinv := barrierInv_iterate I I.n
  set st := (barrierStep I)^[I.n] (barrierInit I)
  have hfront_nil : st.2.2 = [] := barrier_frontier_nil I
  have hF_empty : frontierSet I st.2.2 = ∅ := by simp [frontierSet, hfront_nil]
  have hs_cov : I.s ∈ coveredSet I st.1 st.2.1 := by
    rcases hinv.src_mem with hs | hs
    · exact hs
    · rw [hF_empty] at hs; simp at hs
  rw [mem_STCON]
  dsimp only [barrierSolve]
  constructor
  · intro ht
    change barrierInCovered I st.1 st.2.1 I.t.1 = true at ht
    exact hinv.reach_cov I.t (by simp [coveredSet, ht])
  · intro hreach
    have hall : ∀ v : Fin I.n, Relation.ReflTransGen I.Adj I.s v →
        v ∈ coveredSet I st.1 st.2.1 := by
      intro v hv
      induction hv with
      | refl => exact hs_cov
      | tail _ hstep ih =>
        rcases hinv.barrier _ _ ih hstep with hy | hy
        · exact hy
        · rw [hF_empty] at hy; simp at hy
    simpa [coveredSet] using hall I.t hreach

/-! ### 4. Real-Analytic Domination of Sublinear Space Terms -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have he : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have he1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he

private lemma sq_add_one_sq_le_two_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2 + 1) ^ 2 ≤ 24576 * (2 : ℝ) ^ (x / 2) := by
  set y : ℝ := (Real.log 2 / 2) * x
  have hy_nonneg : 0 ≤ y := by
    have := half_lt_log_two
    positivity
  have h2pow : (2 : ℝ) ^ (x / 2) = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1; dsimp only [y]; ring
  rw [h2pow]
  have h1 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy_nonneg
  have h4 : y ^ 4 / 24 ≤ Real.exp y := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp y hy_nonneg 4
  have hy_ge : x / 4 ≤ y := by
    have := half_lt_log_two
    dsimp only [y]; nlinarith
  have hpow4 : (x / 4) ^ 4 ≤ y ^ 4 :=
    pow_le_pow_left₀ (by positivity) hy_ge 4
  have hquad : (x ^ 2 + 1) ^ 2 ≤ 2 * x ^ 4 + 2 := by
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  nlinarith

private lemma sq_add_one_cube_le_two_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2 + 1) ^ 3 ≤ 24000000 * (2 : ℝ) ^ (x / 2) := by
  set y : ℝ := (Real.log 2 / 2) * x
  have hy_nonneg : 0 ≤ y := by
    have := half_lt_log_two
    positivity
  have h2pow : (2 : ℝ) ^ (x / 2) = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1; dsimp only [y]; ring
  rw [h2pow]
  have h1 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy_nonneg
  have h6 : y ^ 6 / 720 ≤ Real.exp y := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp y hy_nonneg 6
  have hy_ge : x / 4 ≤ y := by
    have := half_lt_log_two
    dsimp only [y]; nlinarith
  have hpow6 : (x / 4) ^ 6 ≤ y ^ 6 :=
    pow_le_pow_left₀ (by positivity) hy_ge 6
  have hcube : (x ^ 2 + 1) ^ 3 ≤ 8 * x ^ 6 + 8 := by
    by_cases hx1 : x ≤ 1
    · have h1' : x ^ 2 ≤ 1 := by nlinarith
      have h2' : (x ^ 2 + 1) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      have h6' : 0 ≤ x ^ 6 := by positivity
      linarith
    · push Not at hx1
      have h1' : x ^ 2 + 1 ≤ 2 * x ^ 2 := by nlinarith
      have h2' : (x ^ 2 + 1) ^ 3 ≤ (2 * x ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1' 3
      have h3' : (2 * x ^ 2) ^ 3 = 8 * x ^ 6 := by ring
      linarith
  have hpow_exp : (x / 4) ^ 6 = x ^ 6 / 4096 := by ring
  linarith

private lemma bbrsDepth_bounds_sqrt_logb {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (Real.logb 2 (n : ℝ)) - 2 ≤ (bbrsDepth n : ℝ) ∧
      (bbrsDepth n : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
  set L : ℝ := Real.logb 2 (n : ℝ)
  set x : ℝ := Real.sqrt L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_nonneg : 0 ≤ L := by
    rw [show L = Real.log (n : ℝ) / Real.log 2 from rfl]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by linarith [half_lt_log_two])
  have hx_sq : x ^ 2 = L := Real.sq_sqrt hL_nonneg
  have hlog2_le_L : (Nat.log2 n : ℝ) ≤ L := by
    have hpow : (2 : ℝ) ^ (Nat.log2 n : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.log2_self_le (by omega)
    calc (Nat.log2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.log2 n : ℝ)) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  have hL_lt_log2 : L < (Nat.log2 n : ℝ) + 1 := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ ((Nat.log2 n + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_log2_self (n := n))
    calc L = Real.logb 2 (n : ℝ) := rfl
      _ < Real.logb 2 ((2 : ℝ) ^ ((Nat.log2 n + 1 : ℕ) : ℝ)) :=
          Real.logb_lt_logb (by norm_num) hn_pos hpow
      _ = ((Nat.log2 n + 1 : ℕ) : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)
      _ = (Nat.log2 n : ℝ) + 1 := by push_cast; ring
  have hupper : (bbrsDepth n : ℝ) ≤ x := by
    have hsq : ((bbrsDepth n : ℝ)) ^ 2 ≤ x ^ 2 := by
      rw [hx_sq]
      have hnat : (bbrsDepth n) * (bbrsDepth n) ≤ Nat.log2 n := bbrsDepth_sq_le n
      have hreal : ((bbrsDepth n : ℝ)) ^ 2 ≤ (Nat.log2 n : ℝ) := by
        rw [sq]; exact_mod_cast hnat
      exact hreal.trans hlog2_le_L
    nlinarith [Real.sqrt_nonneg L]
  have hlower : x - 2 ≤ (bbrsDepth n : ℝ) := by
    by_cases hx2 : x ≤ 2
    · have : (0 : ℝ) ≤ (bbrsDepth n : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at hx2
      have hnat : Nat.log2 n < (bbrsDepth n + 1) * (bbrsDepth n + 1) :=
        lt_succ_bbrsDepth_sq n
      have hreal : (Nat.log2 n : ℝ) < ((bbrsDepth n : ℝ) + 1) ^ 2 := by
        have : (Nat.log2 n : ℝ) < ((bbrsDepth n + 1 : ℕ) : ℝ) * ((bbrsDepth n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at this; linarith
      have hlt_sq : (x - 1) ^ 2 < ((bbrsDepth n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (bbrsDepth n)]
  exact ⟨hlower, hupper⟩

/-- **Real-analytic sublinear space domination**: for `c = 1 / 2`, all block-Savitch and
barrier-expansion work-tape space terms are dominated uniformly for all `n ≥ 1` by
`K * (n / 2 ^ ((1 / 2) * √(log₂ n))) + K` for an explicit constant `K : ℕ`. -/
theorem bbrs_space_terms_le_sublinear :
    ∃ K : ℕ, ∀ {n : ℕ}, 1 ≤ n →
      (((bbrsDepth n + 1) * (bbrsBlocks n + bbrsBlockSize n + 1) +
        (n * (Nat.log2 n + 1) / bbrsBlocks n) * (Nat.log2 n + 1) +
        (Nat.log2 n + 1) ^ 3 : ℕ) : ℝ) ≤
      (K : ℝ) * ((n : ℝ) / (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)))) +
        (K : ℝ) := by
  refine ⟨800000000, fun {n} hn ↦ ?_⟩
  set L : ℝ := Real.logb 2 (n : ℝ)
  set x : ℝ := Real.sqrt L
  set Q : ℝ := (n : ℝ) / (2 : ℝ) ^ ((1 / 2 : ℝ) * x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_nonneg : 0 ≤ L := by
    rw [show L = Real.log (n : ℝ) / Real.log 2 from rfl]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by linarith [half_lt_log_two])
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg L
  have hx_sq : x ^ 2 = L := Real.sq_sqrt hL_nonneg
  have h2L : (2 : ℝ) ^ L = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hQ_eq : Q = (2 : ℝ) ^ (x ^ 2 - x / 2) := by
    dsimp only [Q]
    rw [← h2L, ← hx_sq, ← Real.rpow_sub (by norm_num)]
    congr 1; ring
  have hQ_pos : 0 < Q := by positivity
  obtain ⟨hr_lo, hr_hi⟩ := bbrsDepth_bounds_sqrt_logb hn
  have hb_pos : (0 : ℝ) < (bbrsBlocks n : ℝ) := by exact_mod_cast (bbrsBlocks_pos n)
  have hb_cast : (bbrsBlocks n : ℝ) = (2 : ℝ) ^ (bbrsDepth n : ℝ) := by
    rw [bbrsBlocks_eq, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hb_le : (bbrsBlocks n : ℝ) ≤ (2 : ℝ) ^ x := by
    rw [hb_cast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_hi
  have h2x_le_4b : (2 : ℝ) ^ x ≤ 4 * (bbrsBlocks n : ℝ) := by
    rw [hb_cast]
    have h1 : (2 : ℝ) ^ (x - 2) ≤ (2 : ℝ) ^ (bbrsDepth n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_lo
    rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h1
    linarith
  have hlog2_le : (Nat.log2 n : ℝ) ≤ x ^ 2 := by
    rw [hx_sq]
    have hpow : (2 : ℝ) ^ (Nat.log2 n : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.log2_self_le (by omega)
    calc (Nat.log2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.log2 n : ℝ)) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  -- Term A: n * (log2 n + 1)^2 / b ≤ 98304 * Q
  have htermA : (n : ℝ) * ((Nat.log2 n : ℝ) + 1) ^ 2 / (bbrsBlocks n : ℝ) ≤ 98304 * Q := by
    have h1 : ((Nat.log2 n : ℝ) + 1) ^ 2 ≤ (x ^ 2 + 1) ^ 2 := by gcongr
    have h2 : (x ^ 2 + 1) ^ 2 ≤ 24576 * (2 : ℝ) ^ (x / 2) :=
      sq_add_one_sq_le_two_rpow_half hx_nonneg
    have h3 : (2 : ℝ) ^ x = (2 : ℝ) ^ (x / 2) * (2 : ℝ) ^ (x / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h4 : (2 : ℝ) ^ (x / 2) / (bbrsBlocks n : ℝ) ≤ 4 / (2 : ℝ) ^ (x / 2) := by
      rw [div_le_div_iff₀ hb_pos (by positivity)]
      linarith [h2x_le_4b, h3]
    calc (n : ℝ) * ((Nat.log2 n : ℝ) + 1) ^ 2 / (bbrsBlocks n : ℝ)
        ≤ (n : ℝ) * (24576 * (2 : ℝ) ^ (x / 2)) / (bbrsBlocks n : ℝ) := by
          gcongr; exact h1.trans h2
      _ = 24576 * (n : ℝ) * ((2 : ℝ) ^ (x / 2) / (bbrsBlocks n : ℝ)) := by ring
      _ ≤ 24576 * (n : ℝ) * (4 / (2 : ℝ) ^ (x / 2)) := by gcongr
      _ = 98304 * Q := by
          dsimp only [Q]
          rw [show (1 / 2 : ℝ) * x = x / 2 by ring]
          ring
  -- Term B: (x + 1) * 2^x ≤ 2 * Q + 32
  have htermB : (x + 1) * (2 : ℝ) ^ x ≤ 2 * Q + 32 := by
    by_cases hx3 : x ≤ 3
    · have h2x : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hx3
      have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      nlinarith
    · push Not at hx3
      have hexp_x : x + 1 ≤ 2 * (2 : ℝ) ^ x := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have h1 := Real.add_one_le_exp (Real.log 2 * x)
        have h2 := half_lt_log_two
        nlinarith
      have hexp_ge : 2 * x ≤ x ^ 2 - x / 2 := by nlinarith
      have hpow_ge : (2 : ℝ) ^ x * (2 : ℝ) ^ x ≤ Q := by
        rw [hQ_eq, ← Real.rpow_add (by norm_num), show x + x = 2 * x by ring]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      have : (x + 1) * (2 : ℝ) ^ x ≤ 2 * ((2 : ℝ) ^ x * (2 : ℝ) ^ x) := by
        have : 0 ≤ (2 : ℝ) ^ x := by positivity
        nlinarith
      linarith
  -- Term C: (log2 n + 1)^2 ≤ 49152 * Q + 786432 and (log2 n + 1)^3 ≤ 48000000 * Q + 768000000
  have h2half_le : (2 : ℝ) ^ (x / 2) ≤ 2 * Q + 32 := by
    have hpow : (2 : ℝ) ^ (x / 2) ≤ (2 : ℝ) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hpos2 : 0 ≤ (2 : ℝ) ^ x := by positivity
    nlinarith
  have htermC : ((Nat.log2 n : ℝ) + 1) ^ 2 ≤ 49152 * Q + 786432 := by
    have h1 : ((Nat.log2 n : ℝ) + 1) ^ 2 ≤ (x ^ 2 + 1) ^ 2 := by gcongr
    have h2 := sq_add_one_sq_le_two_rpow_half hx_nonneg
    linarith
  have htermC3 : ((Nat.log2 n : ℝ) + 1) ^ 3 ≤ 48000000 * Q + 768000000 := by
    have h1 : ((Nat.log2 n : ℝ) + 1) ^ 3 ≤ (x ^ 2 + 1) ^ 3 := by gcongr
    have h2 := sq_add_one_cube_le_two_rpow_half hx_nonneg
    linarith
  -- Combine all ℕ terms via cast monotonicity
  have hdiv_le : ((n * (Nat.log2 n + 1) / bbrsBlocks n : ℕ) : ℝ) ≤
      (n : ℝ) * ((Nat.log2 n : ℝ) + 1) / (bbrsBlocks n : ℝ) := by
    rw [le_div_iff₀ hb_pos]
    have hnat : n * (Nat.log2 n + 1) / bbrsBlocks n * bbrsBlocks n ≤ n * (Nat.log2 n + 1) :=
      Nat.div_mul_le_self _ _
    have hreal : ((n * (Nat.log2 n + 1) / bbrsBlocks n : ℕ) : ℝ) * (bbrsBlocks n : ℝ) ≤
        ((n * (Nat.log2 n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    exact hreal
  have hq_le : (bbrsBlockSize n : ℝ) ≤ (n : ℝ) / (bbrsBlocks n : ℝ) + 1 := by
    have h1 : (bbrsBlockSize n : ℝ) ≤ ((n / bbrsBlocks n + 1 : ℕ) : ℝ) := by
      exact_mod_cast bbrsBlockSize_le_div_add_one n
    have h2 : ((n / bbrsBlocks n : ℕ) : ℝ) ≤ (n : ℝ) / (bbrsBlocks n : ℝ) := by
      rw [le_div_iff₀ hb_pos]
      exact_mod_cast Nat.div_mul_le_self n (bbrsBlocks n)
    push_cast at h1; linarith
  have hr_le_log : (bbrsDepth n : ℝ) ≤ (Nat.log2 n : ℝ) := by
    exact_mod_cast bbrsDepth_le_log2 n
  have hrb : ((bbrsDepth n : ℝ) + 1) * (bbrsBlocks n : ℝ) ≤ 2 * Q + 32 := by
    calc ((bbrsDepth n : ℝ) + 1) * (bbrsBlocks n : ℝ)
        ≤ (x + 1) * (2 : ℝ) ^ x := by gcongr
      _ ≤ 2 * Q + 32 := htermB
  have hrq : ((bbrsDepth n : ℝ) + 1) * (bbrsBlockSize n : ℝ) ≤
      98304 * Q + (49152 * Q + 786432) := by
    have h1 : ((bbrsDepth n : ℝ) + 1) * ((n : ℝ) / (bbrsBlocks n : ℝ)) ≤
        (n : ℝ) * ((Nat.log2 n : ℝ) + 1) ^ 2 / (bbrsBlocks n : ℝ) := by
      have hlog1 : (1 : ℝ) ≤ (Nat.log2 n : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log2 n)]
      have hsq : (bbrsDepth n : ℝ) + 1 ≤ ((Nat.log2 n : ℝ) + 1) ^ 2 := by nlinarith
      calc ((bbrsDepth n : ℝ) + 1) * ((n : ℝ) / (bbrsBlocks n : ℝ))
          = (n : ℝ) * ((bbrsDepth n : ℝ) + 1) / (bbrsBlocks n : ℝ) := by ring
        _ ≤ (n : ℝ) * ((Nat.log2 n : ℝ) + 1) ^ 2 / (bbrsBlocks n : ℝ) := by gcongr
    have h2 : (bbrsDepth n : ℝ) + 1 ≤ ((Nat.log2 n : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (Nat.log2 n : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : ((bbrsDepth n : ℝ) + 1) * (bbrsBlockSize n : ℝ) ≤
        ((bbrsDepth n : ℝ) + 1) * ((n : ℝ) / (bbrsBlocks n : ℝ) + 1) := by gcongr
    linarith
  have hr1 : (bbrsDepth n : ℝ) + 1 ≤ ((Nat.log2 n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ (Nat.log2 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hmid : ((n * (Nat.log2 n + 1) / bbrsBlocks n : ℕ) : ℝ) * ((Nat.log2 n : ℝ) + 1) ≤
      98304 * Q := by
    calc ((n * (Nat.log2 n + 1) / bbrsBlocks n : ℕ) : ℝ) * ((Nat.log2 n : ℝ) + 1)
        ≤ ((n : ℝ) * ((Nat.log2 n : ℝ) + 1) / (bbrsBlocks n : ℝ)) * ((Nat.log2 n : ℝ) + 1) := by
          gcongr
      _ = (n : ℝ) * ((Nat.log2 n : ℝ) + 1) ^ 2 / (bbrsBlocks n : ℝ) := by ring
      _ ≤ 98304 * Q := htermA
  push_cast
  have hgoal_expand :
      ((bbrsDepth n : ℝ) + 1) * ((bbrsBlocks n : ℝ) + (bbrsBlockSize n : ℝ) + 1) =
        ((bbrsDepth n : ℝ) + 1) * (bbrsBlocks n : ℝ) +
          ((bbrsDepth n : ℝ) + 1) * (bbrsBlockSize n : ℝ) + ((bbrsDepth n : ℝ) + 1) := by ring
  linarith

end PaperLib.Computability
