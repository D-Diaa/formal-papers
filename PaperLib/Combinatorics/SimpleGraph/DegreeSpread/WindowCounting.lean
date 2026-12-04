/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DegreeSpread.Basic
public import PaperLib.Combinatorics.SimpleGraph.DegreeSpread.AlignedWindow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Window-Counting Lower Bounds for Degree Spreads

General window-counting theory (under standard Lean axioms) for the $k$-degree spread number of
finite sequences and finite simple graphs, building on `SimpleGraph.Basic` and
`SimpleGraph.AlignedWindow`:

1. **Window slack closed form**: piecewise formula for `SimpleGraph.windowSlack` ($\varepsilon_t(x)$
   equals $(x - \delta) \bmod (k + 1)$ below $\delta + t(k + 1)$ and $x - (\delta + t(k + 1))$
   above), nonnegativity on $[\delta, \infty)$, zero locus characterization, and the fundamental
   weight-slack identity.
2. **General window-counting bounds**: double-counting identities expressing the sum of window
   weights in terms of aligned window counts, exact slack-inclusive lower bounds for arbitrary
   finite sequences and finite simple graphs, and the relaxed linear window lower bound
   $f_t(n, m, \delta, k) \le \mathrm{sp}(G, k)$.
3. **Optimal parameter characterization**: exact adjacent-step difference formula comparing
   $f_t$ and $f_{t+1}$, monotonicity thresholds, and full characterization of all positive integer
   maximizers of $t \mapsto f_t(n, m, \delta, k)$ at $t_0 = \max\{1, \lceil 2x \rceil\}$ (plus
   $t_0 + 1$ when $2x$ is a positive integer).
4. **Equality characterization**: exact necessary and sufficient conditions for equality in both
   the slack-inclusive bound and the relaxed bound $f_t = \mathrm{sp}(G, k)$, together with the
   resulting multiplicity and average-degree bounds $t \cdot \mathrm{sp}(G, k) \le |V| \le
   (t + 1) \cdot \mathrm{sp}(G, k)$ and $t - 1 \le 2x \le t$.
5. **Packed-sequence extremality**: exact evaluation $\mathrm{sp}_k(P(n, s)) = \min(n, s)$,
   equivalence between the maximised window bound $s^*(n, m, \delta, k)$ and the supremum of
   $\lceil f_t(n, m, \delta, k) \rceil$ over $t \ge 1$ (and over $1 \le t \le n$ when
   $2m < n(\delta + n(k + 1))$), extremality of $s^*$ as the minimum $k$-spread over all
   $\delta$-sequences of length $n \ge 2$ with sum $2m$, the graph corollary
   $s^*(|V|, |E|, \delta(G), k) \le \mathrm{sp}(G, k)$, and concrete sharpness evaluations.

## Main declarations

- `SimpleGraph.mul_windowWeight_eq_add_windowSlack`, `SimpleGraph.windowSlack_eq_mod`,
  `SimpleGraph.windowSlack_eq_sub`, `SimpleGraph.windowSlack_nonneg`,
  `SimpleGraph.windowSlack_eq_zero_iff`.
- `SimpleGraph.sum_windowWeight_seq`, `SimpleGraph.sum_mul_windowWeight_seq`,
  `SimpleGraph.mul_seqSpreadNum_ge_of_windowSlack`,
  `SimpleGraph.seqSpreadNum_ge_windowLowerBound_add_slack`,
  `SimpleGraph.windowLowerBound_le_seqSpreadNum_of_sum_le`,
  `SimpleGraph.windowLowerBound_le_seqSpreadNum`,
  `SimpleGraph.alignedWindowCount_eq_degreeWindowCount`,
  `SimpleGraph.alignedWindowCount_le_degreeSpreadNum`,
  `SimpleGraph.sum_windowWeight_eq_sum_alignedWindowCount`,
  `SimpleGraph.sum_mul_windowWeight_graph`,
  `SimpleGraph.mul_degreeSpreadNum_ge_of_windowSlack`,
  `SimpleGraph.degreeSpreadNum_ge_windowLowerBound_add_slack`,
  `SimpleGraph.windowLowerBound_le_degreeSpreadNum`.
- `SimpleGraph.windowLowerBound_sub_succ`, `SimpleGraph.windowLowerBound_ge_succ_iff`,
  `SimpleGraph.windowLowerBound_eq_succ_iff`, `SimpleGraph.windowLowerBound_lt_succ_iff`,
  `SimpleGraph.windowLowerBound_gt_succ_iff`, `SimpleGraph.windowLowerBound_le_argmax`,
  `SimpleGraph.windowLowerBound_eq_argmax_iff`.
- `SimpleGraph.degreeSpreadNum_eq_windowLowerBound_add_slack_iff`,
  `SimpleGraph.degreeSpreadNum_eq_windowLowerBound_iff`,
  `SimpleGraph.windowLowerBound_eq_degreeSpreadNum_bounds`.
- `SimpleGraph.seqSpreadNum_packedSeq`, `SimpleGraph.seqSpreadNum_packedSeq_of_le`,
  `SimpleGraph.natCeil_windowLowerBound_le_maxWindowBound`,
  `SimpleGraph.exists_natCeil_windowLowerBound_eq_maxWindowBound`,
  `SimpleGraph.iSup_natCeil_windowLowerBound_eq_maxWindowBound`,
  `SimpleGraph.sup_Icc_natCeil_windowLowerBound_eq_maxWindowBound`,
  `SimpleGraph.maxWindowBound_le_seqSpreadNum_of_isDeltaSequence`,
  `SimpleGraph.exists_isDeltaSequence_seqSpreadNum_eq_maxWindowBound`,
  `SimpleGraph.maxWindowBound_eq_sInf_seqSpreadNum`,
  `SimpleGraph.maxWindowBound_le_degreeSpreadNum`.
- `SimpleGraph.maxWindowBound_four_three_one_zero`,
  `SimpleGraph.windowLowerBound_pathGraph_four_eq_repetitionNumber`.
-/

public section

namespace SimpleGraph

/-! ### 1. Window Slack Closed Form and Weight-Slack Identity -/

section WindowSlackClosedForm

/-- Fundamental integer identity relating `SimpleGraph.windowWeight` and
`SimpleGraph.windowSlack`:
`(k + 1) * u_t(x) = (δ + t * (k + 1) - x) + ε_t(x)`. -/
theorem mul_windowWeight_eq_add_windowSlack (δ k t x : ℕ) :
    ((k + 1 : ℕ) : ℤ) * (windowWeight δ k t x : ℤ) =
      ((δ + t * (k + 1) : ℕ) : ℤ) - (x : ℤ) + windowSlack δ k t x := by
  rw [windowSlack_def]
  ring

/-- Inside the covered interval `[δ, δ + t * (k + 1))`, the window slack equals the remainder
`(x - δ) % (k + 1)`. -/
theorem windowSlack_eq_mod {δ k t x : ℕ} (hx1 : δ ≤ x) (hx2 : x < δ + t * (k + 1)) :
    windowSlack δ k t x = (((x - δ) % (k + 1) : ℕ) : ℤ) := by
  have hkpos : 0 < k + 1 := Nat.succ_pos k
  let i : ℕ := (x - δ) / (k + 1)
  have hi : i < t := (Nat.div_lt_iff_lt_mul hkpos).mpr (by omega)
  have hmem : x ∈ alignedWindow δ k i := mem_alignedWindow_div hx1
  have hw : windowWeight δ k t x = t - i := windowWeight_of_mem_alignedWindow hi hmem
  have hdiv : i * (k + 1) + (x - δ) % (k + 1) = x - δ := by
    rw [mul_comm]
    exact Nat.div_add_mod (x - δ) (k + 1)
  rw [windowSlack_def, hw]
  have hti : ((t - i : ℕ) : ℤ) = (t : ℤ) - (i : ℤ) := Int.ofNat_sub (Nat.le_of_lt hi)
  have hxd : ((x - δ : ℕ) : ℤ) = (x : ℤ) - (δ : ℤ) := Int.ofNat_sub hx1
  have hdivZ : (i : ℤ) * ((k : ℤ) + 1) + (((x - δ) % (k + 1) : ℕ) : ℤ) = (x : ℤ) - (δ : ℤ) := by
    have hcast : ((i * (k + 1) + (x - δ) % (k + 1) : ℕ) : ℤ) = ((x - δ : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hdiv
    rw [hxd] at hcast
    push_cast at hcast
    exact hcast
  rw [hti]
  push_cast
  linarith

/-- At or above `δ + t * (k + 1)`, the window slack grows linearly as
`x - (δ + t * (k + 1))`. -/
theorem windowSlack_eq_sub {δ k t x : ℕ} (hx : δ + t * (k + 1) ≤ x) :
    windowSlack δ k t x = (x : ℤ) - ((δ + t * (k + 1) : ℕ) : ℤ) := by
  rw [windowSlack_def, windowWeight_eq_zero_of_le hx]
  simp

/-- For every `x ≥ δ`, the window slack `windowSlack δ k t x` is nonnegative. -/
theorem windowSlack_nonneg {δ k t x : ℕ} (hx : δ ≤ x) : 0 ≤ windowSlack δ k t x := by
  by_cases h : x < δ + t * (k + 1)
  · rw [windowSlack_eq_mod hx h]
    exact Nat.cast_nonneg _
  · rw [windowSlack_eq_sub (Nat.le_of_not_lt h)]
    omega

/-- For `x ≥ δ`, the window slack vanishes if and only if `x = δ + i * (k + 1)` for some
`i ≤ t`. -/
theorem windowSlack_eq_zero_iff {δ k t x : ℕ} (hx : δ ≤ x) :
    windowSlack δ k t x = 0 ↔ ∃ i ≤ t, x = δ + i * (k + 1) := by
  by_cases h : x < δ + t * (k + 1)
  · rw [windowSlack_eq_mod hx h]
    constructor
    · intro h0
      have hmod : (x - δ) % (k + 1) = 0 := Int.ofNat.inj h0
      have hkpos : 0 < k + 1 := Nat.succ_pos k
      let i : ℕ := (x - δ) / (k + 1)
      have hi : i < t := (Nat.div_lt_iff_lt_mul hkpos).mpr (by omega)
      have hdiv : i * (k + 1) + (x - δ) % (k + 1) = x - δ := by
        rw [mul_comm]
        exact Nat.div_add_mod (x - δ) (k + 1)
      exact ⟨i, Nat.le_of_lt hi, by omega⟩
    · rintro ⟨i, _, rfl⟩
      have hsub : δ + i * (k + 1) - δ = i * (k + 1) := Nat.add_sub_cancel_left _ _
      rw [hsub, Nat.mul_mod_left]
      rfl
  · have hge : δ + t * (k + 1) ≤ x := Nat.le_of_not_lt h
    rw [windowSlack_eq_sub hge]
    constructor
    · intro h0
      exact ⟨t, le_rfl, by omega⟩
    · rintro ⟨i, hit, rfl⟩
      have hle : i * (k + 1) ≤ t * (k + 1) := Nat.mul_le_mul_right (k + 1) hit
      have heq : δ + i * (k + 1) = δ + t * (k + 1) := by omega
      omega

end WindowSlackClosedForm

/-! ### 2. General Window-Counting Bounds for Sequences and Graphs -/

section GeneralWindowCounting

private lemma two_mul_sum_range_sub (t : ℕ) :
    2 * ∑ i ∈ Finset.range t, (t - i) = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    have hmul :
        2 * ((∑ i ∈ Finset.range t, (t - i)) + (t + 1)) =
          2 * (∑ i ∈ Finset.range t, (t - i)) + 2 * (t + 1) := Nat.mul_add _ _ _
    rw [hmul, ih]
    ring

/-- Double-counting identity for finite sequences: the sum of window weights equals the
triangular-weighted sum of aligned sequence window counts. -/
theorem sum_windowWeight_seq {n : ℕ} (d : Fin n → ℕ) (δ k t : ℕ) :
    ∑ v : Fin n, windowWeight δ k t (d v) =
      ∑ i ∈ Finset.range t, (t - i) * seqWindowCount d (δ + i * (k + 1)) k := by
  simp_rw [windowWeight_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [seqWindowCount_def]
  congr 1
  ext v
  simp [mem_alignedWindow]

/-- Integer weight-slack identity summed over a finite sequence `d : Fin n → ℕ`. -/
theorem sum_mul_windowWeight_seq {n : ℕ} (d : Fin n → ℕ) (δ k t : ℕ) :
    ((k + 1 : ℕ) : ℤ) * (∑ v : Fin n, (windowWeight δ k t (d v) : ℤ)) =
      (n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - (∑ v : Fin n, (d v : ℤ)) +
        ∑ v : Fin n, windowSlack δ k t (d v) := by
  rw [Finset.mul_sum]
  simp_rw [mul_windowWeight_eq_add_windowSlack]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Clearing-denominators integer window-counting bound for any finite sequence `d : Fin n → ℕ`. -/
theorem mul_seqSpreadNum_ge_of_windowSlack {n : ℕ} (d : Fin n → ℕ) (δ k t : ℕ) :
    2 * (((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - (∑ v : Fin n, (d v : ℤ))) +
        ∑ v : Fin n, windowSlack δ k t (d v)) ≤
      (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (seqSpreadNum d k : ℤ) := by
  have hnat : 2 * ∑ v : Fin n, windowWeight δ k t (d v) ≤ t * (t + 1) * seqSpreadNum d k := by
    calc
      2 * ∑ v : Fin n, windowWeight δ k t (d v)
          = 2 * ∑ i ∈ Finset.range t, (t - i) * seqWindowCount d (δ + i * (k + 1)) k := by
        rw [sum_windowWeight_seq]
      _ ≤ 2 * ∑ i ∈ Finset.range t, (t - i) * seqSpreadNum d k := by
        refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ ↦ ?_)
        exact Nat.mul_le_mul_left (t - i) (seqWindowCount_le_seqSpreadNum d _ k)
      _ = (2 * ∑ i ∈ Finset.range t, (t - i)) * seqSpreadNum d k := by
        rw [← Finset.sum_mul, mul_assoc]
      _ = t * (t + 1) * seqSpreadNum d k := by rw [two_mul_sum_range_sub]
  have hmul :
      2 * ((k + 1) * ∑ v : Fin n, windowWeight δ k t (d v)) ≤
        ((k + 1) * t * (t + 1)) * seqSpreadNum d k := by
    have h1 := Nat.mul_le_mul_left (k + 1) hnat
    linarith
  have hmulZ :
      2 * (((k + 1 : ℕ) : ℤ) * ∑ v : Fin n, (windowWeight δ k t (d v) : ℤ)) ≤
        (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (seqSpreadNum d k : ℤ) := by
    exact_mod_cast hmul
  rwa [sum_mul_windowWeight_seq] at hmulZ

/-- Slack-inclusive real lower bound on `SimpleGraph.seqSpreadNum` for any finite sequence with
entry sum `2 * m`. -/
theorem seqSpreadNum_ge_windowLowerBound_add_slack {n m δ k t : ℕ} {d : Fin n → ℕ}
    (ht : 1 ≤ t) (hsum : ∑ v : Fin n, d v = 2 * m) :
    (2 * (((n : ℝ) * ((δ : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) - 2 * (m : ℝ)) +
        ∑ v : Fin n, (windowSlack δ k t (d v) : ℝ))) /
      (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) ≤ (seqSpreadNum d k : ℝ) := by
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_le_iff₀ hden]
  have hint := mul_seqSpreadNum_ge_of_windowSlack d δ k t
  have hsumZ : (∑ v : Fin n, (d v : ℤ)) = 2 * (m : ℤ) := by exact_mod_cast hsum
  rw [hsumZ] at hint
  have hreal :
      (2 * (((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) +
          ∑ v : Fin n, windowSlack δ k t (d v)) : ℤ) ≤
        ((((k + 1) * t * (t + 1) : ℕ) : ℤ) * (seqSpreadNum d k : ℤ) : ℤ) := hint
  have hreal' :
      ((2 * (((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) +
          ∑ v : Fin n, windowSlack δ k t (d v)) : ℤ) : ℝ) ≤
        (((((k + 1) * t * (t + 1) : ℕ) : ℤ) * (seqSpreadNum d k : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hreal
  push_cast at hreal'
  linarith

/-- Linear window lower bound for any finite sequence bounded below by `δ` with sum at most
`2 * m`. -/
theorem windowLowerBound_le_seqSpreadNum_of_sum_le {n m δ k t : ℕ} {d : Fin n → ℕ}
    (ht : 1 ≤ t) (hδ : ∀ v : Fin n, δ ≤ d v) (hsum : ∑ v : Fin n, d v ≤ 2 * m) :
    windowLowerBound n m δ k t ≤ (seqSpreadNum d k : ℝ) := by
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [windowLowerBound_def, div_le_iff₀ hden]
  have hint := mul_seqSpreadNum_ge_of_windowSlack d δ k t
  have hslack : 0 ≤ ∑ v : Fin n, windowSlack δ k t (d v) :=
    Finset.sum_nonneg fun v _ ↦ windowSlack_nonneg (hδ v)
  have hsumZ : (∑ v : Fin n, (d v : ℤ)) ≤ 2 * (m : ℤ) := by exact_mod_cast hsum
  have hleZ :
      2 * ((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) ≤
        (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (seqSpreadNum d k : ℤ) := by
    linarith
  have hleR :
      ((2 * ((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) : ℤ) : ℝ) ≤
        (((((k + 1) * t * (t + 1) : ℕ) : ℤ) * (seqSpreadNum d k : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hleZ
  push_cast at hleR
  linarith

/-- Linear window lower bound for any finite sequence bounded below by `δ` with sum `2 * m`. -/
theorem windowLowerBound_le_seqSpreadNum {n m δ k t : ℕ} {d : Fin n → ℕ}
    (ht : 1 ≤ t) (hδ : ∀ v : Fin n, δ ≤ d v) (hsum : ∑ v : Fin n, d v = 2 * m) :
    windowLowerBound n m δ k t ≤ (seqSpreadNum d k : ℝ) :=
  windowLowerBound_le_seqSpreadNum_of_sum_le ht hδ hsum.le

/-- `G.alignedWindowCount k i` is the degree-window count on `[δ(G) + i(k + 1), ...]`. -/
theorem alignedWindowCount_eq_degreeWindowCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k i : ℕ) :
    G.alignedWindowCount k i = G.degreeWindowCount (G.minDegree + i * (k + 1)) k := by
  rw [alignedWindowCount_def, alignedWindow_def, degreeWindowCount_def]

/-- Every aligned window count of `G` is bounded above by `G.degreeSpreadNum k`. -/
theorem alignedWindowCount_le_degreeSpreadNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k i : ℕ) :
    G.alignedWindowCount k i ≤ G.degreeSpreadNum k := by
  rw [alignedWindowCount_eq_degreeWindowCount]
  exact G.degreeWindowCount_le_degreeSpreadNum _ k

/-- Double-counting identity for finite simple graphs: the sum of vertex window weights equals
the triangular-weighted sum of aligned window counts. -/
theorem sum_windowWeight_eq_sum_alignedWindowCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k t : ℕ) :
    ∑ v : V, windowWeight G.minDegree k t (G.degree v) =
      ∑ i ∈ Finset.range t, (t - i) * G.alignedWindowCount k i := by
  simp_rw [windowWeight_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
    G.alignedWindowCount_eq_card_filter]

/-- Integer weight-slack identity summed over all vertices of a finite simple graph `G`. -/
theorem sum_mul_windowWeight_graph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k t : ℕ) :
    ((k + 1 : ℕ) : ℤ) * (∑ v : V, (windowWeight G.minDegree k t (G.degree v) : ℤ)) =
      (Fintype.card V : ℤ) * ((G.minDegree : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) -
        2 * (G.edgeFinset.card : ℤ) +
        ∑ v : V, windowSlack G.minDegree k t (G.degree v) := by
  rw [Finset.mul_sum]
  simp_rw [mul_windowWeight_eq_add_windowSlack]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hdeg : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg]
  push_cast
  ring

/-- Clearing-denominators integer window-counting bound for a finite simple graph `G`. -/
theorem mul_degreeSpreadNum_ge_of_windowSlack {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k t : ℕ) :
    2 * (((Fintype.card V : ℤ) * ((G.minDegree : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) -
        2 * (G.edgeFinset.card : ℤ)) +
        ∑ v : V, windowSlack G.minDegree k t (G.degree v)) ≤
      (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (G.degreeSpreadNum k : ℤ) := by
  have hnat :
      2 * ∑ v : V, windowWeight G.minDegree k t (G.degree v) ≤
        t * (t + 1) * G.degreeSpreadNum k := by
    calc
      2 * ∑ v : V, windowWeight G.minDegree k t (G.degree v)
          = 2 * ∑ i ∈ Finset.range t, (t - i) * G.alignedWindowCount k i := by
        rw [sum_windowWeight_eq_sum_alignedWindowCount]
      _ ≤ 2 * ∑ i ∈ Finset.range t, (t - i) * G.degreeSpreadNum k := by
        refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ ↦ ?_)
        exact Nat.mul_le_mul_left (t - i) (G.alignedWindowCount_le_degreeSpreadNum k i)
      _ = (2 * ∑ i ∈ Finset.range t, (t - i)) * G.degreeSpreadNum k := by
        rw [← Finset.sum_mul, mul_assoc]
      _ = t * (t + 1) * G.degreeSpreadNum k := by rw [two_mul_sum_range_sub]
  have hmul :
      2 * ((k + 1) * ∑ v : V, windowWeight G.minDegree k t (G.degree v)) ≤
        ((k + 1) * t * (t + 1)) * G.degreeSpreadNum k := by
    have h1 := Nat.mul_le_mul_left (k + 1) hnat
    linarith
  have hmulZ :
      2 * (((k + 1 : ℕ) : ℤ) * ∑ v : V, (windowWeight G.minDegree k t (G.degree v) : ℤ)) ≤
        (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (G.degreeSpreadNum k : ℤ) := by
    exact_mod_cast hmul
  rwa [sum_mul_windowWeight_graph] at hmulZ

/-- General window-counting lower bound with nonnegative slack term for a finite simple
graph `G`. -/
theorem degreeSpreadNum_ge_windowLowerBound_add_slack {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (ht : 1 ≤ t) :
    (2 * (((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
        2 * (G.edgeFinset.card : ℝ)) +
        ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ))) /
      (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) ≤ (G.degreeSpreadNum k : ℝ) := by
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_le_iff₀ hden]
  have hreal :
      ((2 * (((Fintype.card V : ℤ) * ((G.minDegree : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) -
          2 * (G.edgeFinset.card : ℤ)) +
          ∑ v : V, windowSlack G.minDegree k t (G.degree v)) : ℤ) : ℝ) ≤
        (((((k + 1) * t * (t + 1) : ℕ) : ℤ) * (G.degreeSpreadNum k : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast G.mul_degreeSpreadNum_ge_of_windowSlack k t
  push_cast at hreal
  linarith

/-- Relaxed linear window lower bound `f_t(|V|, |E|, δ(G), k) ≤ sp(G, k)` for every `t ≥ 1`. -/
theorem windowLowerBound_le_degreeSpreadNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (ht : 1 ≤ t) :
    windowLowerBound (Fintype.card V) G.edgeFinset.card G.minDegree k t ≤
      (G.degreeSpreadNum k : ℝ) := by
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hslack : (0 : ℝ) ≤ ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ) :=
    Finset.sum_nonneg fun v _ ↦ by
      exact_mod_cast windowSlack_nonneg (G.minDegree_le_degree v)
  have h1 :
      windowLowerBound (Fintype.card V) G.edgeFinset.card G.minDegree k t ≤
        (2 * (((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
            2 * (G.edgeFinset.card : ℝ)) +
            ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ))) /
          (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) := by
    rw [windowLowerBound_def]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  exact h1.trans (G.degreeSpreadNum_ge_windowLowerBound_add_slack ht)

end GeneralWindowCounting

/-! ### 3. Optimal Parameter `t` Characterization -/

section OptimalParameter

/-- Exact adjacent-step difference formula comparing `windowLowerBound` at `t` and `t + 1`. -/
theorem windowLowerBound_sub_succ {n m δ k t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k t - windowLowerBound n m δ k (t + 1) =
      2 * (n : ℝ) * ((t : ℝ) - 2 * x) /
        ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  rw [windowLowerBound_eq_of_avg hn (by omega) hd hx,
    windowLowerBound_eq_of_avg hn (Nat.succ_pos t) hd hx]
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [ht0, ht1, ht2]
  ring

private lemma windowLowerBound_step_coeff_pos {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) :
    (0 : ℝ) < 2 * (n : ℝ) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Adjacent comparison: `f_{t+1} ≤ f_t` if and only if `2x ≤ t`. -/
theorem windowLowerBound_ge_succ_iff {n m δ k t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k (t + 1) ≤ windowLowerBound n m δ k t ↔ 2 * x ≤ (t : ℝ) := by
  have hdiff := windowLowerBound_sub_succ hn ht hd hx
  have hc := windowLowerBound_step_coeff_pos hn ht
  have hfac :
      windowLowerBound n m δ k t - windowLowerBound n m δ k (t + 1) =
        (2 * (n : ℝ) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2))) * ((t : ℝ) - 2 * x) := by
    rw [hdiff]
    ring
  constructor
  · intro hle
    have hnonneg : 0 ≤ windowLowerBound n m δ k t - windowLowerBound n m δ k (t + 1) :=
      sub_nonneg.mpr hle
    rw [hfac] at hnonneg
    have := nonneg_of_mul_nonneg_right hnonneg hc
    linarith
  · intro hle
    have hnonneg : 0 ≤ windowLowerBound n m δ k t - windowLowerBound n m δ k (t + 1) := by
      rw [hfac]
      exact mul_nonneg hc.le (by linarith)
    linarith

/-- Adjacent equality: `f_{t+1} = f_t` if and only if `t = 2x`. -/
theorem windowLowerBound_eq_succ_iff {n m δ k t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k (t + 1) = windowLowerBound n m δ k t ↔ (t : ℝ) = 2 * x := by
  have hdiff := windowLowerBound_sub_succ hn ht hd hx
  have hc := windowLowerBound_step_coeff_pos hn ht
  have hfac :
      windowLowerBound n m δ k t - windowLowerBound n m δ k (t + 1) =
        (2 * (n : ℝ) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2))) * ((t : ℝ) - 2 * x) := by
    rw [hdiff]
    ring
  constructor
  · intro heq
    have h0 : windowLowerBound n m δ k t - windowLowerBound n m δ k (t + 1) = 0 := by linarith
    rw [hfac] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 (ne_of_gt hc)
    · linarith
  · intro heq
    have h0 : windowLowerBound n m δ k t - windowLowerBound n m δ k (t + 1) = 0 := by
      rw [hfac, heq]
      ring
    linarith

/-- Strict ascent condition: `f_t < f_{t+1}` if and only if `t < 2x`. -/
theorem windowLowerBound_lt_succ_iff {n m δ k t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k t < windowLowerBound n m δ k (t + 1) ↔ (t : ℝ) < 2 * x := by
  rw [← not_le, windowLowerBound_ge_succ_iff hn ht hd hx, not_le]

/-- Strict descent condition: `f_{t+1} < f_t` if and only if `2x < t`. -/
theorem windowLowerBound_gt_succ_iff {n m δ k t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k (t + 1) < windowLowerBound n m δ k t ↔ 2 * x < (t : ℝ) := by
  constructor
  · intro hlt
    have hle := (windowLowerBound_ge_succ_iff hn ht hd hx).mp hlt.le
    have hne : (t : ℝ) ≠ 2 * x := fun heq ↦
      ne_of_lt hlt ((windowLowerBound_eq_succ_iff hn ht hd hx).mpr heq)
    exact lt_of_le_of_ne hle hne.symm
  · intro hlt
    have hle := (windowLowerBound_ge_succ_iff hn ht hd hx).mpr hlt.le
    have hne : windowLowerBound n m δ k (t + 1) ≠ windowLowerBound n m δ k t := fun heq ↦
      ne_of_gt hlt ((windowLowerBound_eq_succ_iff hn ht hd hx).mp heq)
    exact lt_of_le_of_ne hle hne

private lemma windowLowerBound_strict_lt_of_lt_argmax {n m δ k : ℕ} (hn : 0 < n)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1))
    {t : ℕ} (ht : 1 ≤ t) (hlt : t < max 1 ⌈2 * x⌉₊) :
    windowLowerBound n m δ k t < windowLowerBound n m δ k (max 1 ⌈2 * x⌉₊) := by
  set t₀ : ℕ := max 1 ⌈2 * x⌉₊
  have hstep : ∀ r : ℕ, t + (r + 1) ≤ t₀ →
      windowLowerBound n m δ k t < windowLowerBound n m δ k (t + (r + 1)) := by
    intro r
    induction r with
    | zero =>
      intro hle
      have hlt' : t < ⌈2 * x⌉₊ := by omega
      exact (windowLowerBound_lt_succ_iff hn ht hd hx).mpr (Nat.lt_ceil.mp hlt')
    | succ r ih =>
      intro hle
      have hstep1 := ih (by omega)
      have hlt' : t + (r + 1) < ⌈2 * x⌉₊ := by omega
      have hstep2 :
          windowLowerBound n m δ k (t + (r + 1)) <
            windowLowerBound n m δ k (t + (r + 1) + 1) :=
        (windowLowerBound_lt_succ_iff hn (by omega) hd hx).mpr (Nat.lt_ceil.mp hlt')
      have heq : t + (r + 1 + 1) = t + (r + 1) + 1 := by omega
      rw [heq]
      exact hstep1.trans hstep2
  have heq : t + ((t₀ - t - 1) + 1) = t₀ := by omega
  rw [← heq]
  exact hstep (t₀ - t - 1) (by omega)

private lemma windowLowerBound_anti_from_argmax {n m δ k : ℕ} (hn : 0 < n)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1))
    {s t : ℕ} (hs : max 1 ⌈2 * x⌉₊ ≤ s) (hst : s ≤ t) :
    windowLowerBound n m δ k t ≤ windowLowerBound n m δ k s := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, s + r = t := ⟨t - s, by omega⟩
  clear hst
  induction r with
  | zero => simp
  | succ r ih =>
    have hsr : 1 ≤ s + r := by omega
    have hceil : ⌈2 * x⌉₊ ≤ s + r := by omega
    have h2x : 2 * x ≤ ((s + r : ℕ) : ℝ) := Nat.ceil_le.mp hceil
    have hstep := (windowLowerBound_ge_succ_iff hn hsr hd hx).mpr h2x
    have heq : s + (r + 1) = (s + r) + 1 := by omega
    rw [heq]
    exact hstep.trans ih

/-- Global maximality: over all `t ≥ 1`, `windowLowerBound n m δ k t` is maximised at
`t₀ = max 1 ⌈2x⌉₊`. -/
theorem windowLowerBound_le_argmax {n m δ k t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k t ≤ windowLowerBound n m δ k (max 1 ⌈2 * x⌉₊) := by
  rcases lt_or_ge t (max 1 ⌈2 * x⌉₊) with hlt | hge
  · exact (windowLowerBound_strict_lt_of_lt_argmax hn hd hx ht hlt).le
  · exact windowLowerBound_anti_from_argmax hn hd hx le_rfl hge

/-- Complete maximizer characterization: for `t ≥ 1`, `f_t` attains the global maximum
`f_{max 1 ⌈2x⌉₊}` if and only if `t = max 1 ⌈2x⌉₊` or `2x = j ∈ ℕ` with `t = j + 1`. -/
theorem windowLowerBound_eq_argmax_iff {n m δ k t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {d x : ℝ} (hd : d = 2 * (m : ℝ) / (n : ℝ)) (hx : x = (d - (δ : ℝ)) / ((k : ℝ) + 1)) :
    windowLowerBound n m δ k t = windowLowerBound n m δ k (max 1 ⌈2 * x⌉₊) ↔
      t = max 1 ⌈2 * x⌉₊ ∨ ∃ j : ℕ, 2 * x = (j : ℝ) ∧ t = j + 1 := by
  set t₀ : ℕ := max 1 ⌈2 * x⌉₊
  have ht₀ : 1 ≤ t₀ := le_max_left 1 _
  have h2x_le : 2 * x ≤ (t₀ : ℝ) := Nat.ceil_le.mp (le_max_right 1 _)
  constructor
  · intro heq
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (windowLowerBound_strict_lt_of_lt_argmax hn hd hx ht hlt))
    · exact Or.inl rfl
    · by_cases hsucc : t = t₀ + 1
      · subst hsucc
        have ht₀_eq : (t₀ : ℝ) = 2 * x := (windowLowerBound_eq_succ_iff hn ht₀ hd hx).mp heq
        exact Or.inr ⟨t₀, ht₀_eq.symm, rfl⟩
      · have hge2 : t₀ + 2 ≤ t := by omega
        have hstep1 : windowLowerBound n m δ k (t₀ + 1) ≤ windowLowerBound n m δ k t₀ :=
          (windowLowerBound_ge_succ_iff hn ht₀ hd hx).mpr h2x_le
        have h2x_lt : 2 * x < ((t₀ + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        have hstep2 : windowLowerBound n m δ k (t₀ + 2) < windowLowerBound n m δ k (t₀ + 1) :=
          (windowLowerBound_gt_succ_iff hn (by omega) hd hx).mpr h2x_lt
        have hstep3 : windowLowerBound n m δ k t ≤ windowLowerBound n m δ k (t₀ + 2) :=
          windowLowerBound_anti_from_argmax hn hd hx (by omega) hge2
        exact absurd heq (ne_of_lt (hstep3.trans_lt (hstep2.trans_le hstep1)))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · rfl
    · by_cases hj0 : j = 0
      · subst hj0
        have hceil : ⌈2 * x⌉₊ = 0 := by
          rw [hj]
          simp
        have ht₀_eq : t₀ = 1 := by simp [t₀, hceil]
        rw [ht₀_eq]
      · have hceil : ⌈2 * x⌉₊ = j := by
          rw [hj]
          exact Nat.ceil_natCast j
        have ht₀_eq : t₀ = j := by
          have : 1 ≤ j := Nat.pos_of_ne_zero hj0
          simp [t₀, hceil, this]
        rw [ht₀_eq]
        exact (windowLowerBound_eq_succ_iff hn (by omega) hd hx).mpr hj.symm

end OptimalParameter

/-! ### 4. Equality Characterization -/

section EqualityCharacterization

/-- Equality in the slack-inclusive window-counting bound holds if and only if each of the first
`t` aligned windows attains the full degree spread number `G.degreeSpreadNum k`. -/
theorem degreeSpreadNum_eq_windowLowerBound_add_slack_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (ht : 1 ≤ t) :
    (2 * (((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
        2 * (G.edgeFinset.card : ℝ)) +
        ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ))) /
      (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) = (G.degreeSpreadNum k : ℝ) ↔
      ∀ i < t, G.alignedWindowCount k i = G.degreeSpreadNum k := by
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_eq_iff (ne_of_gt hden)]
  have hsum_eq :
      2 * (((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
          2 * (G.edgeFinset.card : ℝ)) +
          ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ)) =
        ((2 * (k + 1) * ∑ i ∈ Finset.range t, (t - i) * G.alignedWindowCount k i : ℕ) : ℝ) := by
    have hZ :
        2 * (((Fintype.card V : ℤ) * ((G.minDegree : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) -
            2 * (G.edgeFinset.card : ℤ)) +
            ∑ v : V, windowSlack G.minDegree k t (G.degree v)) =
          ((2 * (k + 1) *
              ∑ i ∈ Finset.range t, (t - i) * G.alignedWindowCount k i : ℕ) : ℤ) := by
      have h1 := G.sum_mul_windowWeight_graph k t
      have h2 := G.sum_windowWeight_eq_sum_alignedWindowCount k t
      have h2Z :
          (∑ v : V, (windowWeight G.minDegree k t (G.degree v) : ℤ)) =
            ((∑ i ∈ Finset.range t, (t - i) * G.alignedWindowCount k i : ℕ) : ℤ) := by
        exact_mod_cast h2
      rw [h2Z] at h1
      push_cast at h1 ⊢
      linarith
    have hR :
        ((2 * (((Fintype.card V : ℤ) * ((G.minDegree : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) -
            2 * (G.edgeFinset.card : ℤ)) +
            ∑ v : V, windowSlack G.minDegree k t (G.degree v)) : ℤ) : ℝ) =
          (((2 * (k + 1) *
              ∑ i ∈ Finset.range t, (t - i) * G.alignedWindowCount k i : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at hR ⊢
    linarith
  have hrhs_eq :
      (G.degreeSpreadNum k : ℝ) * (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) =
        ((2 * (k + 1) * ∑ i ∈ Finset.range t, (t - i) * G.degreeSpreadNum k : ℕ) : ℝ) := by
    have hnat :
        2 * (k + 1) * ∑ i ∈ Finset.range t, (t - i) * G.degreeSpreadNum k =
          G.degreeSpreadNum k * ((k + 1) * t * (t + 1)) := by
      rw [← Finset.sum_mul]
      have htri := two_mul_sum_range_sub t
      have : 2 * (k + 1) * ((∑ i ∈ Finset.range t, (t - i)) * G.degreeSpreadNum k) =
          (k + 1) * ((2 * ∑ i ∈ Finset.range t, (t - i)) * G.degreeSpreadNum k) := by ring
      rw [this, htri]
      ring
    rw [hnat]
    push_cast
    ring
  rw [hsum_eq, hrhs_eq, Nat.cast_inj]
  have hpos : 0 < 2 * (k + 1) := by omega
  rw [mul_right_inj' (ne_of_gt hpos)]
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ ↦
    Nat.mul_le_mul_left (t - i) (G.alignedWindowCount_le_degreeSpreadNum k i))]
  constructor
  · intro h i hi
    have hEq := h i (Finset.mem_range.mpr hi)
    exact mul_left_cancel₀ (by omega : t - i ≠ 0) hEq
  · intro h i hi
    rw [h i (Finset.mem_range.mp hi)]

private lemma alignedWindowCount_eq_degreeCount_of_grid {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ}
    (hgrid : ∀ v : V, ∃ i ≤ t, G.degree v = G.minDegree + i * (k + 1)) (i : ℕ) :
    G.alignedWindowCount k i = G.degreeCount (G.minDegree + i * (k + 1)) := by
  rw [alignedWindowCount_def]
  refine Finset.sum_eq_single (G.minDegree + i * (k + 1)) ?_ ?_
  · intro j hj hne
    rw [G.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hdeg
    obtain ⟨i', _, hi'⟩ := hgrid v
    rw [mem_alignedWindow] at hj
    have hjeq : j = G.minDegree + i' * (k + 1) := hdeg.symm.trans hi'
    have hlt : i' < i + 1 := by
      by_contra hge
      have hmul : (i + 1) * (k + 1) ≤ i' * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
      have : i * (k + 1) + (k + 1) ≤ i' * (k + 1) := by rwa [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hgt : i ≤ i' := by
      by_contra hlt'
      have hmul : (i' + 1) * (k + 1) ≤ i * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
      have : i' * (k + 1) + (k + 1) ≤ i * (k + 1) := by rwa [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have : i' = i := by omega
    subst this
    exact hne hjeq
  · intro hnot
    exact absurd (mem_alignedWindow.mpr ⟨le_rfl, Nat.le_add_right _ _⟩) hnot

private lemma sum_degreeCount_grid_eq_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ}
    (hgrid : ∀ v : V, ∃ i ≤ t, G.degree v = G.minDegree + i * (k + 1)) :
    ∑ i ∈ Finset.range (t + 1), G.degreeCount (G.minDegree + i * (k + 1)) = Fintype.card V := by
  classical
  have hpart :
      (Finset.univ : Finset V) =
        (Finset.range (t + 1)).biUnion
          (fun i ↦ Finset.univ.filter fun v ↦ G.degree v = G.minDegree + i * (k + 1)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and,
      true_iff]
    obtain ⟨i, hi, hdeg⟩ := hgrid v
    exact ⟨i, Nat.lt_succ_of_le hi, hdeg⟩
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.range (t + 1)) : Set ℕ)
        (fun i ↦ Finset.univ.filter fun v ↦ G.degree v = G.minDegree + i * (k + 1)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    have heq : G.minDegree + i * (k + 1) = G.minDegree + j * (k + 1) := hvi.symm.trans hvj
    have hmul : i * (k + 1) = j * (k + 1) := Nat.add_left_cancel heq
    exact hij (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul)
  calc
    ∑ i ∈ Finset.range (t + 1), G.degreeCount (G.minDegree + i * (k + 1))
        = ∑ i ∈ Finset.range (t + 1),
            (Finset.univ.filter fun v ↦ G.degree v = G.minDegree + i * (k + 1)).card := by
      refine Finset.sum_congr rfl fun i _ ↦ G.degreeCount_def _
    _ = ((Finset.range (t + 1)).biUnion
          (fun i ↦ Finset.univ.filter fun v ↦ G.degree v = G.minDegree + i * (k + 1))).card :=
      (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset V).card := by rw [← hpart]
    _ = Fintype.card V := Finset.card_univ

/-- Exact characterization of equality in the relaxed linear window lower bound
`windowLowerBound |V| |E| δ(G) k t = sp(G, k)`. -/
theorem degreeSpreadNum_eq_windowLowerBound_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (ht : 1 ≤ t) :
    windowLowerBound (Fintype.card V) G.edgeFinset.card G.minDegree k t =
        (G.degreeSpreadNum k : ℝ) ↔
      (∀ v : V, ∃ i ≤ t, G.degree v = G.minDegree + i * (k + 1)) ∧
      (∀ i < t, G.degreeCount (G.minDegree + i * (k + 1)) = G.degreeSpreadNum k) ∧
      G.degreeCount (G.minDegree + t * (k + 1)) = Fintype.card V - t * G.degreeSpreadNum k ∧
      Fintype.card V - t * G.degreeSpreadNum k ≤ G.degreeSpreadNum k := by
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  constructor
  · intro heq
    have hslack_nn : ∀ v : V, (0 : ℝ) ≤ (windowSlack G.minDegree k t (G.degree v) : ℝ) :=
      fun v ↦ by exact_mod_cast windowSlack_nonneg (G.minDegree_le_degree v)
    have hsum_nn : (0 : ℝ) ≤ ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ) :=
      Finset.sum_nonneg fun v _ ↦ hslack_nn v
    have hmid_ge :
        windowLowerBound (Fintype.card V) G.edgeFinset.card G.minDegree k t ≤
          (2 * (((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
              2 * (G.edgeFinset.card : ℝ)) +
              ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ))) /
            (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) := by
      rw [windowLowerBound_def]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    have hmid_le := G.degreeSpreadNum_ge_windowLowerBound_add_slack (k := k) ht
    have hmid_eq :
        (2 * (((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
            2 * (G.edgeFinset.card : ℝ)) +
            ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ))) /
          (((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1)) = (G.degreeSpreadNum k : ℝ) :=
      le_antisymm hmid_le (heq ▸ hmid_ge)
    have hslack_sum_zero : ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ) = 0 := by
      have hnum :
          2 * (((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
              2 * (G.edgeFinset.card : ℝ)) +
              ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ)) =
            2 * ((Fintype.card V : ℝ) * ((G.minDegree : ℝ) + (t : ℝ) * ((k : ℝ) + 1)) -
              2 * (G.edgeFinset.card : ℝ)) := by
        have h1 := (div_eq_iff (ne_of_gt hden)).mp hmid_eq
        have heq' := heq
        rw [windowLowerBound_def] at heq'
        have h2 := (div_eq_iff (ne_of_gt hden)).mp heq'
        linarith
      linarith
    have hgrid : ∀ v : V, ∃ i ≤ t, G.degree v = G.minDegree + i * (k + 1) := by
      intro v
      have hvR : (windowSlack G.minDegree k t (G.degree v) : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hslack_nn w).mp hslack_sum_zero
          v (Finset.mem_univ v)
      have hvZ : windowSlack G.minDegree k t (G.degree v) = 0 := by exact_mod_cast hvR
      exact (windowSlack_eq_zero_iff (G.minDegree_le_degree v)).mp hvZ
    have hwin := (G.degreeSpreadNum_eq_windowLowerBound_add_slack_iff ht).mp hmid_eq
    have hdeg_i : ∀ i < t, G.degreeCount (G.minDegree + i * (k + 1)) = G.degreeSpreadNum k := by
      intro i hi
      rw [← alignedWindowCount_eq_degreeCount_of_grid G hgrid i]
      exact hwin i hi
    have htot := sum_degreeCount_grid_eq_card G hgrid
    rw [Finset.sum_range_succ] at htot
    have hsum_t :
        ∑ i ∈ Finset.range t, G.degreeCount (G.minDegree + i * (k + 1)) =
          t * G.degreeSpreadNum k := by
      calc
        ∑ i ∈ Finset.range t, G.degreeCount (G.minDegree + i * (k + 1))
            = ∑ _i ∈ Finset.range t, G.degreeSpreadNum k :=
          Finset.sum_congr rfl fun i hi ↦ hdeg_i i (Finset.mem_range.mp hi)
        _ = t * G.degreeSpreadNum k := by simp
    rw [hsum_t] at htot
    have hlast :
        G.degreeCount (G.minDegree + t * (k + 1)) = Fintype.card V - t * G.degreeSpreadNum k := by
      omega
    have hlast_le : G.degreeCount (G.minDegree + t * (k + 1)) ≤ G.degreeSpreadNum k := by
      rw [← alignedWindowCount_eq_degreeCount_of_grid G hgrid t]
      exact G.alignedWindowCount_le_degreeSpreadNum k t
    exact ⟨hgrid, hdeg_i, hlast, hlast ▸ hlast_le⟩
  · rintro ⟨hgrid, hdeg_i, _, _⟩
    have hslack_zero : ∑ v : V, (windowSlack G.minDegree k t (G.degree v) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hvZ : windowSlack G.minDegree k t (G.degree v) = 0 :=
        (windowSlack_eq_zero_iff (G.minDegree_le_degree v)).mpr (hgrid v)
      exact_mod_cast hvZ
    have hwin : ∀ i < t, G.alignedWindowCount k i = G.degreeSpreadNum k := by
      intro i hi
      rw [alignedWindowCount_eq_degreeCount_of_grid G hgrid i]
      exact hdeg_i i hi
    have hmid := (G.degreeSpreadNum_eq_windowLowerBound_add_slack_iff ht).mpr hwin
    rw [hslack_zero, add_zero] at hmid
    rw [windowLowerBound_def]
    exact hmid

/-- Consequence of equality `windowLowerBound |V| |E| δ(G) k t = sp(G, k)`: vertex-count
sandwich `t * sp(G, k) ≤ |V| ≤ (t + 1) * sp(G, k)` and optimal-parameter interval
`t - 1 ≤ 2x ≤ t`. -/
theorem windowLowerBound_eq_degreeSpreadNum_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k t : ℕ} (ht : 1 ≤ t) (hV : 0 < Fintype.card V)
    (heq : windowLowerBound (Fintype.card V) G.edgeFinset.card G.minDegree k t =
      (G.degreeSpreadNum k : ℝ))
    {d x : ℝ} (hd : d = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ))
    (hx : x = (d - (G.minDegree : ℝ)) / ((k : ℝ) + 1)) :
    t * G.degreeSpreadNum k ≤ Fintype.card V ∧
    Fintype.card V ≤ (t + 1) * G.degreeSpreadNum k ∧
    (t : ℝ) - 1 ≤ 2 * x ∧
    2 * x ≤ (t : ℝ) := by
  obtain ⟨hgrid, hdeg_i, hlast, hlast_le⟩ :=
    (G.degreeSpreadNum_eq_windowLowerBound_iff ht).mp heq
  have htot := sum_degreeCount_grid_eq_card G hgrid
  rw [Finset.sum_range_succ] at htot
  have hsum_t :
      ∑ i ∈ Finset.range t, G.degreeCount (G.minDegree + i * (k + 1)) =
        t * G.degreeSpreadNum k := by
    calc
      ∑ i ∈ Finset.range t, G.degreeCount (G.minDegree + i * (k + 1))
          = ∑ _i ∈ Finset.range t, G.degreeSpreadNum k :=
        Finset.sum_congr rfl fun i hi ↦ hdeg_i i (Finset.mem_range.mp hi)
      _ = t * G.degreeSpreadNum k := by simp
  rw [hsum_t] at htot
  have hts_le : t * G.degreeSpreadNum k ≤ Fintype.card V := by omega
  have hV_le : Fintype.card V ≤ (t + 1) * G.degreeSpreadNum k := by
    have : Fintype.card V - t * G.degreeSpreadNum k ≤ G.degreeSpreadNum k := hlast_le
    nlinarith
  have havg := windowLowerBound_eq_of_avg hV (by omega : 0 < t) hd hx
  rw [heq] at havg
  have hden : (0 : ℝ) < (t : ℝ) * ((t : ℝ) + 1) := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hprod :
      (G.degreeSpreadNum k : ℝ) * ((t : ℝ) * ((t : ℝ) + 1)) =
        2 * (Fintype.card V : ℝ) * ((t : ℝ) - x) := by
    exact (eq_div_iff (ne_of_gt hden)).mp havg
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hts_leR : (t : ℝ) * (G.degreeSpreadNum k : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hts_le
  have hV_leR : (Fintype.card V : ℝ) ≤ ((t : ℝ) + 1) * (G.degreeSpreadNum k : ℝ) := by
    exact_mod_cast hV_le
  have hlow : (t : ℝ) - 1 ≤ 2 * x := by
    have h1 : 2 * (Fintype.card V : ℝ) * ((t : ℝ) - x) ≤
        ((t : ℝ) + 1) * (Fintype.card V : ℝ) := by
      nlinarith
    nlinarith
  have hhigh : 2 * x ≤ (t : ℝ) := by
    have h2 : (t : ℝ) * (Fintype.card V : ℝ) ≤
        2 * (Fintype.card V : ℝ) * ((t : ℝ) - x) := by
      nlinarith
    nlinarith
  exact ⟨hts_le, hV_le, hlow, hhigh⟩

end EqualityCharacterization

/-! ### 5. Packed-Sequence Extremality -/

section PackedSequenceExtremality

private lemma card_filter_div_eq_le {n s : ℕ} (hs : 1 ≤ s) (q : ℕ)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, i.val / s = q) :
    S.card ≤ s := by
  have hs0 : 0 < s := by omega
  let f : Fin n → Fin s := fun i ↦ ⟨i.val % s, Nat.mod_lt i.val hs0⟩
  have hinj : Set.InjOn f S := by
    intro i hi j hj hij
    have hmod : i.val % s = j.val % s := congrArg Fin.val hij
    have hdiv : i.val / s = j.val / s := (hS i hi).trans (hS j hj).symm
    have hi_eq := Nat.div_add_mod i.val s
    have hj_eq := Nat.div_add_mod j.val s
    exact Fin.ext (by rw [← hi_eq, ← hj_eq, hdiv, hmod])
  calc
    S.card ≤ (Finset.univ : Finset (Fin s)).card :=
      Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = s := by simp

private lemma seqWindowCount_packedSeq_le {n δ k s : ℕ} (hs : 1 ≤ s) (p : ℕ) :
    seqWindowCount (packedSeq n δ k s) p k ≤ s := by
  rw [seqWindowCount_def]
  set S := Finset.univ.filter fun i : Fin n ↦
    p ≤ packedSeq n δ k s i ∧ packedSeq n δ k s i ≤ p + k
  by_cases hSne : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hSne
    refine card_filter_div_eq_le hs (i₀.val / s) S fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have hi₀' := (Finset.mem_filter.mp hi₀).2
    simp only [packedSeq_apply] at hi' hi₀'
    have hle1 : i.val / s ≤ i₀.val / s := by
      by_contra hgt
      have hmul : (i₀.val / s + 1) * (k + 1) ≤ (i.val / s) * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (by omega)
      have : (i₀.val / s) * (k + 1) + (k + 1) ≤ (i.val / s) * (k + 1) := by
        rwa [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hle2 : i₀.val / s ≤ i.val / s := by
      by_contra hgt
      have hmul : (i.val / s + 1) * (k + 1) ≤ (i₀.val / s) * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (by omega)
      have : (i.val / s) * (k + 1) + (k + 1) ≤ (i₀.val / s) * (k + 1) := by
        rwa [Nat.add_mul, Nat.one_mul] at hmul
      omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
    exact Nat.zero_le s

/-- The `k`-spread number of the packed sequence `packedSeq n δ k s` equals `min n s` whenever
`1 ≤ s`. -/
theorem seqSpreadNum_packedSeq {n δ k s : ℕ} (hs : 1 ≤ s) :
    seqSpreadNum (packedSeq n δ k s) k = min n s := by
  apply le_antisymm
  · refine le_min (seqSpreadNum_le_card _ _) ?_
    rw [seqSpreadNum_le_iff]
    exact fun p ↦ seqWindowCount_packedSeq_le hs p
  · refine le_trans ?_ (seqWindowCount_le_seqSpreadNum (packedSeq n δ k s) δ k)
    rw [seqWindowCount_def]
    let g : Fin (min n s) → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_left n s)⟩
    have hinj : Set.InjOn g (Finset.univ : Finset (Fin (min n s))) := by
      intro a _ b _ hab
      exact Fin.ext (by simpa [g] using congrArg Fin.val hab)
    have hmaps :
        Set.MapsTo g (Finset.univ : Finset (Fin (min n s)))
          (Finset.univ.filter fun i : Fin n ↦
            δ ≤ packedSeq n δ k s i ∧ packedSeq n δ k s i ≤ δ + k) := by
      intro j _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, packedSeq_apply, g]
      have hj : j.val < s := lt_of_lt_of_le j.isLt (Nat.min_le_right n s)
      rw [Nat.div_eq_of_lt hj]
      omega
    calc
      min n s = (Finset.univ : Finset (Fin (min n s))).card := by simp
      _ ≤ (Finset.univ.filter fun i : Fin n ↦
            δ ≤ packedSeq n δ k s i ∧ packedSeq n δ k s i ≤ δ + k).card :=
        Finset.card_le_card_of_injOn g hmaps hinj

/-- When `1 ≤ s ≤ n`, the `k`-spread number of `packedSeq n δ k s` equals `s`. -/
theorem seqSpreadNum_packedSeq_of_le {n δ k s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    seqSpreadNum (packedSeq n δ k s) k = s := by
  rw [seqSpreadNum_packedSeq hs, Nat.min_eq_right hsn]

private lemma seqWindowCount_packedSeq_aligned {n δ k s q : ℕ} (hs : 1 ≤ s) (hq : q < n / s) :
    seqWindowCount (packedSeq n δ k s) (δ + q * (k + 1)) k = s := by
  apply le_antisymm (seqWindowCount_packedSeq_le hs _)
  rw [seqWindowCount_def]
  have hs0 : 0 < s := by omega
  have hbound : q * s + s ≤ n := by
    have h1 : (q + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s hq
    have h2 : (n / s) * s ≤ n := Nat.div_mul_le_self n s
    linarith
  let g : Fin s → Fin n := fun r ↦ ⟨q * s + r.val, by omega⟩
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin s)) := by
    intro a _ b _ hab
    have hval : q * s + a.val = q * s + b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hmaps :
      Set.MapsTo g (Finset.univ : Finset (Fin s))
        (Finset.univ.filter fun i : Fin n ↦
          δ + q * (k + 1) ≤ packedSeq n δ k s i ∧
            packedSeq n δ k s i ≤ δ + q * (k + 1) + k) := by
    intro r _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, packedSeq_apply, g]
    have hdiv : (q * s + r.val) / s = q := by
      rw [mul_comm q s, Nat.mul_add_div hs0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    rw [hdiv]
    omega
  calc
    s = (Finset.univ : Finset (Fin s)).card := by simp
    _ ≤ (Finset.univ.filter fun i : Fin n ↦
          δ + q * (k + 1) ≤ packedSeq n δ k s i ∧
            packedSeq n δ k s i ≤ δ + q * (k + 1) + k).card :=
      Finset.card_le_card_of_injOn g hmaps hinj

private lemma packedSeqSum_window_identity {n δ k s : ℕ} (hs : 1 ≤ s) :
    (((k + 1) * (n / s) * (n / s + 1) : ℕ) : ℤ) * (s : ℤ) =
      2 * ((n : ℤ) * ((δ : ℤ) + ((n / s : ℕ) : ℤ) * ((k : ℤ) + 1)) -
        (packedSeqSum n δ k s : ℤ)) := by
  set t : ℕ := n / s
  have hslack : ∑ i : Fin n, windowSlack δ k t (packedSeq n δ k s i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine (windowSlack_eq_zero_iff (by simp [packedSeq_apply])).mpr ?_
    exact ⟨i.val / s, Nat.div_le_div_right i.isLt.le, by simp [packedSeq_apply]⟩
  have hsum_d : (∑ i : Fin n, (packedSeq n δ k s i : ℤ)) = (packedSeqSum n δ k s : ℤ) := by
    exact_mod_cast (packedSeqSum_eq_sum_packedSeq n δ k s).symm
  have hsum_w :
      2 * ∑ i : Fin n, windowWeight δ k t (packedSeq n δ k s i) = t * (t + 1) * s := by
    rw [sum_windowWeight_seq]
    calc
      2 * ∑ q ∈ Finset.range t, (t - q) * seqWindowCount (packedSeq n δ k s) (δ + q * (k + 1)) k
          = 2 * ∑ q ∈ Finset.range t, (t - q) * s := by
        congr 1
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [seqWindowCount_packedSeq_aligned hs (Finset.mem_range.mp hq)]
      _ = (2 * ∑ q ∈ Finset.range t, (t - q)) * s := by rw [← Finset.sum_mul, mul_assoc]
      _ = t * (t + 1) * s := by rw [two_mul_sum_range_sub]
  have hid := sum_mul_windowWeight_seq (packedSeq n δ k s) δ k t
  rw [hsum_d, hslack, add_zero] at hid
  have hsum_wZ :
      2 * ∑ i : Fin n, (windowWeight δ k t (packedSeq n δ k s i) : ℤ) =
        ((t * (t + 1) * s : ℕ) : ℤ) := by
    exact_mod_cast hsum_w
  have h2 := congrArg (fun z : ℤ ↦ 2 * z) hid
  have hrearr :
      2 * (((k + 1 : ℕ) : ℤ) * ∑ i : Fin n, (windowWeight δ k t (packedSeq n δ k s i) : ℤ)) =
        ((k + 1 : ℕ) : ℤ) * (2 * ∑ i : Fin n, (windowWeight δ k t (packedSeq n δ k s i) : ℤ)) := by
    ring
  rw [hrearr, hsum_wZ] at h2
  push_cast at h2 ⊢
  linarith

/-- For every `t ≥ 1`, `⌈windowLowerBound n m δ k t⌉₊ ≤ maxWindowBound n m δ k`. -/
theorem natCeil_windowLowerBound_le_maxWindowBound {n m δ k t : ℕ}
    (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) (ht : 1 ≤ t) :
    ⌈windowLowerBound n m δ k t⌉₊ ≤ maxWindowBound n m δ k := by
  set s := maxWindowBound n m δ k
  have hs1 : 1 ≤ s := one_le_maxWindowBound hn hm
  have hsn : s ≤ n := maxWindowBound_le_self hn hm
  have hsum : ∑ i : Fin n, packedSeq n δ k s i ≤ 2 * m := by
    rw [← packedSeqSum_eq_sum_packedSeq]
    exact packedSeqSum_maxWindowBound_le hn hm
  have hδ : ∀ i : Fin n, δ ≤ packedSeq n δ k s i := fun i ↦ by
    simp [packedSeq_apply]
  have hle := windowLowerBound_le_seqSpreadNum_of_sum_le (k := k) ht hδ hsum
  rw [seqSpreadNum_packedSeq_of_le hs1 hsn] at hle
  exact Nat.ceil_le.mpr hle

/-- Attainment of `maxWindowBound n m δ k`: there exists `t ≥ 1` with
`⌈windowLowerBound n m δ k t⌉₊ = maxWindowBound n m δ k`. -/
theorem exists_natCeil_windowLowerBound_eq_maxWindowBound {n m δ k : ℕ}
    (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) :
    ∃ t : ℕ, 1 ≤ t ∧ ⌈windowLowerBound n m δ k t⌉₊ = maxWindowBound n m δ k := by
  set s := maxWindowBound n m δ k
  have hs1 : 1 ≤ s := one_le_maxWindowBound hn hm
  have hsn : s ≤ n := maxWindowBound_le_self hn hm
  by_cases hs_eq : s = 1
  · refine ⟨2 * m + 1, by omega, ?_⟩
    apply le_antisymm (natCeil_windowLowerBound_le_maxWindowBound hn hm (by omega))
    rw [show maxWindowBound n m δ k = 1 from hs_eq]
    have hge1 : 2 * m + 1 ≤ δ + (2 * m + 1) * (k + 1) := by nlinarith
    have hnum_nat : 2 * m < n * (δ + (2 * m + 1) * (k + 1)) := by nlinarith
    have hnum :
        (0 : ℝ) < (n : ℝ) * ((δ : ℝ) + ((2 * m + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) - 2 * (m : ℝ) := by
      have hcast : ((2 * m : ℕ) : ℝ) < ((n * (δ + (2 * m + 1) * (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnum_nat
      push_cast at hcast ⊢
      linarith
    have hden :
        (0 : ℝ) < ((k : ℝ) + 1) * ((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) + 1) := by
      positivity
    have hpos : (0 : ℝ) < windowLowerBound n m δ k (2 * m + 1) := by
      rw [windowLowerBound_def]
      exact div_pos (by linarith) hden
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
  · have hs2 : 2 ≤ s := by omega
    set s' : ℕ := s - 1
    have hs'1 : 1 ≤ s' := by omega
    have hs'lt : s' < s := by omega
    have hgt_sum : 2 * m < packedSeqSum n δ k s' := by
      by_contra hle
      have hle' : packedSeqSum n δ k s' ≤ 2 * m := Nat.le_of_not_lt hle
      have hmem : s ≤ s' := maxWindowBound_le hs'1 hle'
      omega
    set t : ℕ := n / s'
    have ht1 : 1 ≤ t := Nat.div_pos (by omega) (by omega)
    refine ⟨t, ht1, ?_⟩
    apply le_antisymm (natCeil_windowLowerBound_le_maxWindowBound hn hm ht1)
    have hid := packedSeqSum_window_identity (n := n) (δ := δ) (k := k) hs'1
    have hgtZ : (2 * (m : ℤ)) < (packedSeqSum n δ k s' : ℤ) := by exact_mod_cast hgt_sum
    have hltZ :
        (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (s' : ℤ) <
          2 * ((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) := by
      change (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (s' : ℤ) = _ at hid
      linarith
    have hltR :
        (((((k + 1) * t * (t + 1) : ℕ) : ℤ) * (s' : ℤ) : ℤ) : ℝ) <
          ((2 * ((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hltZ
    push_cast at hltR
    have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
      have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hs'_lt : (s' : ℝ) < windowLowerBound n m δ k t := by
      rw [windowLowerBound_def, lt_div_iff₀ hden]
      linarith
    have hceil_gt : s' < ⌈windowLowerBound n m δ k t⌉₊ := Nat.lt_ceil.mpr hs'_lt
    omega

/-- The maximised window bound equals the supremum of `⌈windowLowerBound n m δ k t⌉₊` over all
positive integers `t = r + 1`. -/
theorem iSup_natCeil_windowLowerBound_eq_maxWindowBound {n m δ k : ℕ}
    (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) :
    (⨆ r : ℕ, ⌈windowLowerBound n m δ k (r + 1)⌉₊) = maxWindowBound n m δ k := by
  have hbdd : BddAbove (Set.range fun r : ℕ ↦ ⌈windowLowerBound n m δ k (r + 1)⌉₊) := by
    refine ⟨maxWindowBound n m δ k, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact natCeil_windowLowerBound_le_maxWindowBound hn hm (Nat.succ_pos r)
  apply le_antisymm
  · exact ciSup_le fun r ↦ natCeil_windowLowerBound_le_maxWindowBound hn hm (Nat.succ_pos r)
  · obtain ⟨t, ht, heq⟩ := exists_natCeil_windowLowerBound_eq_maxWindowBound (k := k) hn hm
    have hle : ⌈windowLowerBound n m δ k ((t - 1) + 1)⌉₊ ≤
        ⨆ r : ℕ, ⌈windowLowerBound n m δ k (r + 1)⌉₊ :=
      le_ciSup hbdd (t - 1)
    have ht' : t - 1 + 1 = t := by omega
    rw [ht', heq] at hle
    exact hle

/-- Under the graph-range upper bound `2 * m < n * (δ + n * (k + 1))`, the maximum over
`t ∈ Finset.Icc 1 n` already attains `maxWindowBound n m δ k`. -/
theorem sup_Icc_natCeil_windowLowerBound_eq_maxWindowBound {n m δ k : ℕ}
    (hn : 1 ≤ n) (hm : n * δ ≤ 2 * m) (hhi : 2 * m < n * (δ + n * (k + 1))) :
    (Finset.Icc 1 n).sup (fun t ↦ ⌈windowLowerBound n m δ k t⌉₊) = maxWindowBound n m δ k := by
  set s := maxWindowBound n m δ k
  have hs1 : 1 ≤ s := one_le_maxWindowBound hn hm
  have hsn : s ≤ n := maxWindowBound_le_self hn hm
  apply le_antisymm
  · exact Finset.sup_le fun t ht ↦
      natCeil_windowLowerBound_le_maxWindowBound hn hm (Finset.mem_Icc.mp ht).1
  · by_cases hs_eq : s = 1
    · rw [hs_eq]
      have hnum :
          (0 : ℝ) < (n : ℝ) * ((δ : ℝ) + (n : ℝ) * ((k : ℝ) + 1)) - 2 * (m : ℝ) := by
        have hcast : ((2 * m : ℕ) : ℝ) < ((n * (δ + n * (k + 1)) : ℕ) : ℝ) := by
          exact_mod_cast hhi
        push_cast at hcast ⊢
        linarith
      have hden : (0 : ℝ) < ((k : ℝ) + 1) * (n : ℝ) * ((n : ℝ) + 1) := by
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hpos : (0 : ℝ) < windowLowerBound n m δ k n := by
        rw [windowLowerBound_def]
        exact div_pos (by linarith) hden
      have h1 : 1 ≤ ⌈windowLowerBound n m δ k n⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
      exact h1.trans (Finset.le_sup (f := fun t ↦ ⌈windowLowerBound n m δ k t⌉₊)
        (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    · set s' : ℕ := s - 1
      have hs'1 : 1 ≤ s' := by omega
      have hgt_sum : 2 * m < packedSeqSum n δ k s' := by
        by_contra hle
        have hmem : s ≤ s' := maxWindowBound_le hs'1 (Nat.le_of_not_lt hle)
        omega
      set t : ℕ := n / s'
      have ht1 : 1 ≤ t := Nat.div_pos (by omega) (by omega)
      have htn : t ≤ n := Nat.div_le_self n s'
      have hid := packedSeqSum_window_identity (n := n) (δ := δ) (k := k) hs'1
      have hgtZ : (2 * (m : ℤ)) < (packedSeqSum n δ k s' : ℤ) := by exact_mod_cast hgt_sum
      have hltZ :
          (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (s' : ℤ) <
            2 * ((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) := by
        change (((k + 1) * t * (t + 1) : ℕ) : ℤ) * (s' : ℤ) = _ at hid
        linarith
      have hltR :
          (((((k + 1) * t * (t + 1) : ℕ) : ℤ) * (s' : ℤ) : ℤ) : ℝ) <
            ((2 * ((n : ℤ) * ((δ : ℤ) + (t : ℤ) * ((k : ℤ) + 1)) - 2 * (m : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hltZ
      push_cast at hltR
      have hden : (0 : ℝ) < ((k : ℝ) + 1) * (t : ℝ) * ((t : ℝ) + 1) := by
        have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hs'_lt : (s' : ℝ) < windowLowerBound n m δ k t := by
        rw [windowLowerBound_def, lt_div_iff₀ hden]
        linarith
      have hceil_ge : s ≤ ⌈windowLowerBound n m δ k t⌉₊ := by
        have := Nat.lt_ceil.mpr hs'_lt
        omega
      exact hceil_ge.trans (Finset.le_sup (f := fun j ↦ ⌈windowLowerBound n m δ k j⌉₊)
        (Finset.mem_Icc.mpr ⟨ht1, htn⟩))

/-- Every $\delta$-sequence of length `n` with sum `2 * m` has `k`-spread number at least
`maxWindowBound n m δ k`. -/
theorem maxWindowBound_le_seqSpreadNum_of_isDeltaSequence {n m δ k : ℕ} {d : Fin n → ℕ}
    (hd : IsDeltaSequence δ d) (hsum : ∑ i : Fin n, d i = 2 * m) :
    maxWindowBound n m δ k ≤ seqSpreadNum d k := by
  have hn : 1 ≤ n := hd.pos
  have hm : n * δ ≤ 2 * m := hsum ▸ hd.mul_le_sum
  obtain ⟨t, ht, heq⟩ := exists_natCeil_windowLowerBound_eq_maxWindowBound (k := k) hn hm
  rw [← heq]
  exact Nat.ceil_le.mpr (windowLowerBound_le_seqSpreadNum ht hd.le_apply hsum)

/-- Existence of an extremal $\delta$-sequence attaining `maxWindowBound n m δ k`: for `2 ≤ n`
and `n * δ ≤ 2 * m`, shifting the last entry of `packedSeq n δ k s*` by `2m - Σ(n, s*)` yields
a $\delta$-sequence of sum `2 * m` and `k`-spread number exactly `maxWindowBound n m δ k`. -/
theorem exists_isDeltaSequence_seqSpreadNum_eq_maxWindowBound {n m δ k : ℕ}
    (hn : 2 ≤ n) (hm : n * δ ≤ 2 * m) :
    ∃ d : Fin n → ℕ, IsDeltaSequence δ d ∧ (∑ i : Fin n, d i = 2 * m) ∧
      seqSpreadNum d k = maxWindowBound n m δ k := by
  have hn1 : 1 ≤ n := by omega
  set s : ℕ := maxWindowBound n m δ k
  have hs1 : 1 ≤ s := one_le_maxWindowBound hn1 hm
  have hsn : s ≤ n := maxWindowBound_le_self hn1 hm
  have hsum_le : packedSeqSum n δ k s ≤ 2 * m := packedSeqSum_maxWindowBound_le hn1 hm
  set r : ℕ := 2 * m - packedSeqSum n δ k s
  let last : Fin n := ⟨n - 1, by omega⟩
  let d : Fin n → ℕ := fun i ↦ packedSeq n δ k s i + if i = last then r else 0
  have hmono : Monotone d := by
    intro i j hij
    have hp : packedSeq n δ k s i ≤ packedSeq n δ k s j := monotone_packedSeq n δ k s hij
    by_cases hi : i = last
    · have hj : j = last := Fin.ext (by
        have h1 : i.val ≤ j.val := hij
        have h2 : i.val = n - 1 := congrArg Fin.val hi
        omega)
      simp only [d, hi, hj, ↓reduceIte]
      exact le_rfl
    · simp only [d, hi, ↓reduceIte, add_zero]
      exact hp.trans (Nat.le_add_right _ _)
  have hdelta : IsDeltaSequence δ d := by
    refine (isDeltaSequence_iff δ d).mpr ⟨hmono, by omega, ?_⟩
    have h0ne : (⟨0, by omega⟩ : Fin n) ≠ last := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only [last] at this
      omega
    simp [d, h0ne, packedSeq_apply, Nat.div_eq_of_lt (by omega : 0 < s)]
  have hsum : ∑ i : Fin n, d i = 2 * m := by
    simp only [d, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← packedSeqSum_eq_sum_packedSeq]
    omega
  have hspread : seqSpreadNum d k = s := by
    apply le_antisymm
    · rw [seqSpreadNum_le_iff]
      intro p
      rw [seqWindowCount_def]
      set S := Finset.univ.filter fun i : Fin n ↦ p ≤ d i ∧ d i ≤ p + k
      by_cases hlast : last ∈ S
      · refine card_filter_div_eq_le hs1 (last.val / s) S fun i hi ↦ ?_
        have hi' := (Finset.mem_filter.mp hi).2
        have hlast' := (Finset.mem_filter.mp hlast).2
        have hle1 : i.val / s ≤ last.val / s := Nat.div_le_div_right (by
          change i.val ≤ n - 1
          omega)
        by_cases hilast : i = last
        · rw [hilast]
        · have hdi : d i = packedSeq n δ k s i := by simp [d, hilast]
          have hdlast : d last = packedSeq n δ k s last + r := by simp [d]
          rw [hdi, packedSeq_apply] at hi'
          rw [hdlast, packedSeq_apply] at hlast'
          have hle2 : last.val / s ≤ i.val / s := by
            by_contra hgt
            have hmul : (i.val / s + 1) * (k + 1) ≤ (last.val / s) * (k + 1) :=
              Nat.mul_le_mul_right (k + 1) (by omega)
            have : (i.val / s) * (k + 1) + (k + 1) ≤ (last.val / s) * (k + 1) := by
              rwa [Nat.add_mul, Nat.one_mul] at hmul
            omega
          omega
      · have hsub :
            S ⊆ Finset.univ.filter fun i : Fin n ↦
              p ≤ packedSeq n δ k s i ∧ packedSeq n δ k s i ≤ p + k := by
          intro i hi
          have hne : i ≠ last := fun heq ↦ hlast (heq ▸ hi)
          have hi' := (Finset.mem_filter.mp hi).2
          have hdi : d i = packedSeq n δ k s i := by simp [d, hne]
          rw [hdi] at hi'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩
        calc
          S.card ≤ (Finset.univ.filter fun i : Fin n ↦
              p ≤ packedSeq n δ k s i ∧ packedSeq n δ k s i ≤ p + k).card :=
            Finset.card_le_card hsub
          _ = seqWindowCount (packedSeq n δ k s) p k := (seqWindowCount_def _ _ _).symm
          _ ≤ s := seqWindowCount_packedSeq_le hs1 p
    · exact maxWindowBound_le_seqSpreadNum_of_isDeltaSequence hdelta hsum
  exact ⟨d, hdelta, hsum, hspread⟩

/-- Infimum characterization: for `2 ≤ n` and `n * δ ≤ 2 * m`, `maxWindowBound n m δ k` is the
exact minimum `k`-spread number over all $\delta$-sequences of length `n` with sum `2 * m`. -/
theorem maxWindowBound_eq_sInf_seqSpreadNum {n m δ k : ℕ} (hn : 2 ≤ n) (hm : n * δ ≤ 2 * m) :
    maxWindowBound n m δ k =
      sInf {s : ℕ | ∃ d : Fin n → ℕ, IsDeltaSequence δ d ∧
        (∑ i : Fin n, d i = 2 * m) ∧ seqSpreadNum d k = s} := by
  obtain ⟨d₀, hd₀, hsum₀, hsp₀⟩ :=
    exists_isDeltaSequence_seqSpreadNum_eq_maxWindowBound (k := k) hn hm
  have hne :
      ({s : ℕ | ∃ d : Fin n → ℕ, IsDeltaSequence δ d ∧
        (∑ i : Fin n, d i = 2 * m) ∧ seqSpreadNum d k = s}).Nonempty :=
    ⟨maxWindowBound n m δ k, d₀, hd₀, hsum₀, hsp₀⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro s ⟨d, hd, hsum, rfl⟩
    exact maxWindowBound_le_seqSpreadNum_of_isDeltaSequence hd hsum
  · exact Nat.sInf_le ⟨d₀, hd₀, hsum₀, hsp₀⟩

/-- Graph corollary of packed-sequence extremality: for every nonempty finite simple graph `G`,
`maxWindowBound |V| |E| δ(G) k ≤ sp(G, k)`. -/
theorem maxWindowBound_le_degreeSpreadNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V) (k : ℕ) :
    maxWindowBound (Fintype.card V) G.edgeFinset.card G.minDegree k ≤ G.degreeSpreadNum k := by
  have hm : Fintype.card V * G.minDegree ≤ 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      Fintype.card V * G.minDegree = ∑ _v : V, G.minDegree := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
  obtain ⟨t, ht, heq⟩ := exists_natCeil_windowLowerBound_eq_maxWindowBound (k := k) hV hm
  rw [← heq]
  exact Nat.ceil_le.mpr (G.windowLowerBound_le_degreeSpreadNum ht)

end PackedSequenceExtremality

/-! ### 6. Concrete Sharpness Benchmarks -/

section ConcreteBenchmarks

/-- Concrete evaluation: for `n = 4, m = 3, δ = 1, k = 0` (the parameters of `P₄`), the
maximised window bound equals `2`. -/
theorem maxWindowBound_four_three_one_zero : maxWindowBound 4 3 1 0 = 2 := by
  apply le_antisymm
  · refine maxWindowBound_le (by decide) ?_
    rw [packedSeqSum_eq_closed_form (by decide)]
  · by_contra hlt
    have h1 : maxWindowBound 4 3 1 0 = 1 := by
      have hge := one_le_maxWindowBound (n := 4) (m := 3) (δ := 1) (k := 0)
        (by decide) (by decide)
      omega
    have hsum := packedSeqSum_maxWindowBound_le (n := 4) (m := 3) (δ := 1) (k := 0)
      (by decide) (by decide)
    rw [h1, packedSeqSum_eq_closed_form (by decide)] at hsum
    omega

/-- On `pathGraph 4` (`n = 4, m = 3, δ = 1`), the linear window lower bound at `t = 2, k = 0`
attains `(pathGraph 4).repetitionNumber = 2` sharply. -/
theorem windowLowerBound_pathGraph_four_eq_repetitionNumber :
    windowLowerBound (Fintype.card (Fin 4)) (pathGraph 4).edgeFinset.card
        (pathGraph 4).minDegree 0 2 =
      ((pathGraph 4).repetitionNumber : ℝ) := by
  have hcard : Fintype.card (Fin 4) = 4 := by decide
  have hedges : (pathGraph 4).edgeFinset.card = 3 := by decide
  have hmin : (pathGraph 4).minDegree = 1 := by decide
  rw [hcard, hedges, hmin, repetitionNumber_pathGraph_four, windowLowerBound_def]
  norm_num

end ConcreteBenchmarks

end SimpleGraph
