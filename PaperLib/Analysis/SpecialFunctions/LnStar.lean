/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.IteratedLog

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Iterated Logarithm Star Function

This module defines the real iterated logarithm star function `Real.lnStar` ($\ln^*(a)$), the
minimum number of iterated applications of $\ln$ required to bring $a$ to at most $1$ (equivalently
the least $k \in \mathbb{N}$ such that $a \le \exp^{(k)}(1)$). It develops order-equivalence
characterizations with `Real.iteratedExp`, monotonicity, functional equations under `Real.exp` and
`Real.log`, divergence to $+\infty$, comparison with the strict `< 1` threshold away from the
tetration tower $\{\exp^{(k)}(1)\}_{k \in \mathbb{N}}$, and explicit boundary witnesses, all proved
under standard Lean axioms.

## Main definitions

* `Real.lnStar`: the minimum number of applications of `Real.log` needed to reach a value `≤ 1`.

## Main results

* `Real.iteratedExp_one_ge_add`, `Real.iteratedExp_one_ge_succ`, `Real.exists_le_iteratedExp_one`,
  `Real.one_lt_iteratedLog_of_iteratedExp_lt`, `Real.iteratedLog_le_one_of_le_iteratedExp_succ`,
  `Real.exists_iteratedLog_le_one`: iterated exponential tower lower bounds and existence of a
  threshold iterate below $1$.
* `Real.lnStar_def`, `Real.lnStar_eq_find_le_iteratedExp`: `@Nat.find` formula for `Real.lnStar`
  and its equivalence with the first tetration threshold `a ≤ Real.iteratedExp k 1`.
* `Real.iteratedLog_lnStar_le_one`, `Real.one_lt_iteratedLog_of_lt_lnStar`,
  `Real.le_iteratedExp_lnStar`, `Real.iteratedExp_lt_of_lt_lnStar`,
  `Real.lnStar_le_iff_le_iteratedExp`, `Real.lt_lnStar_iff_iteratedExp_lt`,
  `Real.lnStar_eq_iff`, `Real.lnStar_eq_iff_iteratedLog`, `Real.iteratedLog_pos_of_le_lnStar`:
  order characterizations and positivity preservation up to index `Real.lnStar a`.
* `Real.lnStar_eq_zero_iff`, `Real.lnStar_pos_iff`, `Real.lnStar_zero`, `Real.lnStar_one`,
  `Real.lnStar_iteratedExp_one`, `Real.monotone_lnStar`, `Real.lnStar_exp`, `Real.lnStar_log`,
  `Real.iteratedLog_succ_lnStar_le_zero`, `Real.lnStar_le_floor`, `Real.lnStar_nat_le`,
  `Real.tendsto_lnStar_atTop`: structural identities, functional equations, and asymptotics.
* `Real.exists_iteratedLog_lt_one`, `Real.lnStar_eq_find_iteratedLog_lt_of_ne`: agreement with
  the strict `< 1` iterated-logarithm threshold away from $\{\exp^{(k)}(1)\}_{k \in \mathbb{N}}$.
* `Real.lnStar_two`, `Real.lnStar_exp_two`, `Real.find_iteratedLog_lt_one_exp_one`: exact
  evaluations and the boundary discrepancy between $\le 1$ and $< 1$ at $e$.

## References

* R. E. Tarjan, *Efficiency of a good but not linear set union algorithm*, J. ACM 22 (1975),
  no. 2, 215–225.
* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  MIT Press (Chapter 3, Growth of Functions).

## Tags

iterated logarithm, tetration, special functions
-/

public section

noncomputable section

open Filter

namespace Real

/-! ### Tetration tower growth and threshold existence -/

/-- Additive tower lower bound: shifting the tetration index increases `Real.iteratedExp · 1` by
at least the shift, `Real.iteratedExp k 1 + m ≤ Real.iteratedExp (k + m) 1`. -/
theorem iteratedExp_one_ge_add (k m : ℕ) : iteratedExp k 1 + m ≤ iteratedExp (k + m) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := iteratedExp_add_one_le_succ (k + m) 1
    rw [show k + (m + 1) = (k + m) + 1 by ring]
    push_cast
    linarith

/-- Linear tower lower bound: `(k : ℝ) + 1 ≤ Real.iteratedExp k 1` for every `k : ℕ`. -/
theorem iteratedExp_one_ge_succ (k : ℕ) : (k : ℝ) + 1 ≤ iteratedExp k 1 := by
  simpa [add_comm] using iteratedExp_one_ge_add 0 k

/-- Every real number is eventually dominated by the tetration tower `Real.iteratedExp k 1`. -/
theorem exists_le_iteratedExp_one (a : ℝ) : ∃ k : ℕ, a ≤ iteratedExp k 1 := by
  obtain ⟨k, hk⟩ := exists_nat_ge a
  exact ⟨k, hk.trans (by linarith [iteratedExp_one_ge_succ k])⟩

/-- If `Real.iteratedExp j 1 < a`, then `1 < Real.iteratedLog j a`. -/
theorem one_lt_iteratedLog_of_iteratedExp_lt {a : ℝ} {j : ℕ} (hj : iteratedExp j 1 < a) :
    1 < iteratedLog j a := by
  have h0 : iteratedExp j 0 < iteratedExp j 1 := iteratedExp_zero_lt_one j
  have hlt := strictMonoOn_iteratedLog j h0 (h0.trans hj) hj
  rwa [iteratedLog_iteratedExp] at hlt

/-- If `Real.iteratedExp m 1 < a` and `a ≤ Real.iteratedExp (m + 1) 1`, then
`Real.iteratedLog (m + 1) a ≤ 1`. -/
theorem iteratedLog_le_one_of_le_iteratedExp_succ {a : ℝ} {m : ℕ}
    (hm : iteratedExp m 1 < a) (ha : a ≤ iteratedExp (m + 1) 1) :
    iteratedLog (m + 1) a ≤ 1 := by
  have hm0 : iteratedExp (m + 1) 0 < a := by rwa [iteratedExp_succ_zero]
  have hm1 : iteratedExp (m + 1) 0 < iteratedExp (m + 1) 1 := iteratedExp_zero_lt_one (m + 1)
  have hle := monotoneOn_iteratedLog (m + 1) hm0 hm1 ha
  rwa [iteratedLog_iteratedExp] at hle

/-- Every real number admits an iterate `k : ℕ` with `Real.iteratedLog k a ≤ 1`. -/
theorem exists_iteratedLog_le_one (a : ℝ) : ∃ k : ℕ, iteratedLog k a ≤ 1 := by
  classical
  by_cases ha : a ≤ 1
  · exact ⟨0, by simpa using ha⟩
  · have hex := exists_le_iteratedExp_one a
    have hk : a ≤ iteratedExp (Nat.find hex) 1 := Nat.find_spec hex
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, iteratedExp_zero] at hk
      exact ha hk
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [hm_eq] at hk
    have hm : iteratedExp m 1 < a := by
      by_contra! hle
      exact Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self m) hle
    exact ⟨m + 1, iteratedLog_le_one_of_le_iteratedExp_succ hm hk⟩

/-! ### Definition and order characterizations of `Real.lnStar` -/

/-- The iterated logarithm star function `Real.lnStar a` ($\ln^*(a)$): the minimum number of
applications of `Real.log` needed to reach a value `≤ 1`. -/
@[expose] def lnStar (a : ℝ) : ℕ :=
  @Nat.find (fun k ↦ iteratedLog k a ≤ 1) (Classical.decPred _) (exists_iteratedLog_le_one a)

/-- Definitional `@Nat.find` formula for `Real.lnStar`. -/
theorem lnStar_def (a : ℝ) :
    lnStar a =
      @Nat.find (fun k ↦ iteratedLog k a ≤ 1) (Classical.decPred _)
        (exists_iteratedLog_le_one a) :=
  rfl

/-- Iterating `Real.log` `Real.lnStar a` times reaches a value `≤ 1`. -/
theorem iteratedLog_lnStar_le_one (a : ℝ) : iteratedLog (lnStar a) a ≤ 1 := by
  rw [lnStar_def]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_iteratedLog_le_one a)

/-- Below `Real.lnStar a`, every iterated logarithm remains strictly greater than `1`. -/
theorem one_lt_iteratedLog_of_lt_lnStar {a : ℝ} {k : ℕ} (hk : k < lnStar a) :
    1 < iteratedLog k a := by
  rw [lnStar_def] at hk
  by_contra! hle
  exact @Nat.find_min _ (Classical.decPred _) (exists_iteratedLog_le_one a) k hk hle

/-- `Real.lnStar a` coincides with the least `k : ℕ` such that `a ≤ Real.iteratedExp k 1`. -/
theorem lnStar_eq_find_le_iteratedExp (a : ℝ) :
    lnStar a =
      @Nat.find (fun k ↦ a ≤ iteratedExp k 1) (Classical.decPred _)
        (exists_le_iteratedExp_one a) := by
  classical
  have hex := exists_le_iteratedExp_one a
  have hhex := exists_iteratedLog_le_one a
  have hdec : @Nat.find (fun k ↦ a ≤ iteratedExp k 1) (Classical.decPred _) hex = Nat.find hex :=
    congrArg (fun d ↦ @Nat.find _ d hex) (Subsingleton.elim _ _)
  rw [lnStar_def, hdec]
  have hk_spec : a ≤ iteratedExp (Nat.find hex) 1 := Nat.find_spec hex
  have hk_min : ∀ j < Nat.find hex, iteratedExp j 1 < a := fun j hj ↦ by
    by_contra! hle
    exact Nat.find_min hex hj hle
  have hlog_spec : iteratedLog (Nat.find hex) a ≤ 1 := by
    rcases eq_or_ne (Nat.find hex) 0 with h0 | hk0
    · rw [h0, iteratedExp_zero] at hk_spec
      simpa [h0] using hk_spec
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hm_lt : m < Nat.find hex := by omega
      have hsucc : a ≤ iteratedExp (m + 1) 1 := by simpa [hm_eq] using hk_spec
      rw [hm_eq]
      exact iteratedLog_le_one_of_le_iteratedExp_succ (hk_min m hm_lt) hsucc
  have hlog_min : ∀ j < Nat.find hex, ¬ iteratedLog j a ≤ 1 := fun j hj ↦
    (one_lt_iteratedLog_of_iteratedExp_lt (hk_min j hj)).not_ge
  refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) hhex (Nat.find hex) hlog_spec) ?_
  by_contra! hlt
  exact hlog_min _ hlt (@Nat.find_spec _ (Classical.decPred _) hhex)

/-- Upper tetration bound: `a ≤ Real.iteratedExp (Real.lnStar a) 1`. -/
theorem le_iteratedExp_lnStar (a : ℝ) : a ≤ iteratedExp (lnStar a) 1 := by
  have hk := @Nat.find_spec _ (Classical.decPred _) (exists_le_iteratedExp_one a)
  rwa [← lnStar_eq_find_le_iteratedExp a] at hk

/-- Lower tetration bound: if `k < Real.lnStar a`, then `Real.iteratedExp k 1 < a`. -/
theorem iteratedExp_lt_of_lt_lnStar {a : ℝ} {k : ℕ} (hk : k < lnStar a) :
    iteratedExp k 1 < a := by
  rw [lnStar_eq_find_le_iteratedExp a] at hk
  by_contra! hle
  exact @Nat.find_min _ (Classical.decPred _) (exists_le_iteratedExp_one a) k hk hle

/-- Order equivalence: `Real.lnStar a ≤ k ↔ a ≤ Real.iteratedExp k 1`. -/
theorem lnStar_le_iff_le_iteratedExp {a : ℝ} {k : ℕ} :
    lnStar a ≤ k ↔ a ≤ iteratedExp k 1 :=
  ⟨fun h ↦ (le_iteratedExp_lnStar a).trans (iteratedExp_le_of_le h 1),
   fun h ↦ by
     by_contra! hlt
     exact (iteratedExp_lt_of_lt_lnStar hlt).not_ge h⟩

/-- Strict order equivalence: `k < Real.lnStar a ↔ Real.iteratedExp k 1 < a`. -/
theorem lt_lnStar_iff_iteratedExp_lt {a : ℝ} {k : ℕ} :
    k < lnStar a ↔ iteratedExp k 1 < a := by
  rw [← not_le, ← not_le, lnStar_le_iff_le_iteratedExp]

/-- Exact characterization of `Real.lnStar a = k` via the tetration tower. -/
theorem lnStar_eq_iff {a : ℝ} {k : ℕ} :
    lnStar a = k ↔ a ≤ iteratedExp k 1 ∧ ∀ j < k, iteratedExp j 1 < a := by
  constructor
  · rintro rfl
    exact ⟨le_iteratedExp_lnStar a, fun _ hj ↦ iteratedExp_lt_of_lt_lnStar hj⟩
  · rintro ⟨hle, hlt⟩
    refine le_antisymm (lnStar_le_iff_le_iteratedExp.mpr hle) ?_
    by_contra! hk
    exact (hlt (lnStar a) hk).not_ge (le_iteratedExp_lnStar a)

/-- Exact characterization of `Real.lnStar a = k` via iterated logarithms. -/
theorem lnStar_eq_iff_iteratedLog {a : ℝ} {k : ℕ} :
    lnStar a = k ↔ iteratedLog k a ≤ 1 ∧ ∀ j < k, 1 < iteratedLog j a := by
  constructor
  · rintro rfl
    exact ⟨iteratedLog_lnStar_le_one a, fun _ hj ↦ one_lt_iteratedLog_of_lt_lnStar hj⟩
  · rintro ⟨hle, hlt⟩
    refine le_antisymm ?_ ?_
    · rw [lnStar_def]
      exact @Nat.find_min' _ (Classical.decPred _) (exists_iteratedLog_le_one a) k hle
    · by_contra! hk
      exact (hlt (lnStar a) hk).not_ge (iteratedLog_lnStar_le_one a)

/-- Every iterated logarithm up to index `Real.lnStar a` stays strictly positive when `0 < a`. -/
theorem iteratedLog_pos_of_le_lnStar {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : k ≤ lnStar a) :
    0 < iteratedLog k a := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · by_cases h0 : lnStar a = 0
    · simpa [h0] using ha
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hm_lt : m < lnStar a := hm ▸ Nat.lt_succ_self m
      have h1 : 1 < iteratedLog m a := one_lt_iteratedLog_of_lt_lnStar hm_lt
      rw [hm, iteratedLog_succ]
      exact log_pos h1
  · exact zero_lt_one.trans (one_lt_iteratedLog_of_lt_lnStar hlt)

/-! ### Structural properties, functional equations, and asymptotics -/

/-- `Real.lnStar a = 0 ↔ a ≤ 1`. -/
@[simp]
theorem lnStar_eq_zero_iff {a : ℝ} : lnStar a = 0 ↔ a ≤ 1 := by
  rw [← Nat.le_zero, lnStar_le_iff_le_iteratedExp, iteratedExp_zero]

/-- `0 < Real.lnStar a ↔ 1 < a`. -/
theorem lnStar_pos_iff {a : ℝ} : 0 < lnStar a ↔ 1 < a := by
  simpa using (lt_lnStar_iff_iteratedExp_lt (a := a) (k := 0))

/-- Evaluation at zero: `Real.lnStar 0 = 0`. -/
@[simp]
theorem lnStar_zero : lnStar 0 = 0 :=
  lnStar_eq_zero_iff.mpr zero_le_one

/-- Evaluation at one: `Real.lnStar 1 = 0`. -/
@[simp]
theorem lnStar_one : lnStar 1 = 0 :=
  lnStar_eq_zero_iff.mpr le_rfl

/-- Exact evaluation on the tetration tower: `Real.lnStar (Real.iteratedExp k 1) = k`. -/
@[simp, grind =]
theorem lnStar_iteratedExp_one (k : ℕ) : lnStar (iteratedExp k 1) = k := by
  refine lnStar_eq_iff.mpr ⟨le_rfl, fun j hj ↦ ?_⟩
  exact iteratedExp_lt_of_lt hj 1

/-- Monotonicity of `Real.lnStar` on `ℝ`. -/
theorem monotone_lnStar : Monotone lnStar := by
  intro a b hab
  exact lnStar_le_iff_le_iteratedExp.mpr (hab.trans (le_iteratedExp_lnStar b))

/-- Functional equation for `Real.exp`: for `0 < x`,
`Real.lnStar (Real.exp x) = Real.lnStar x + 1`. -/
theorem lnStar_exp {x : ℝ} (hx : 0 < x) : lnStar (exp x) = lnStar x + 1 := by
  refine lnStar_eq_iff.mpr ⟨?_, fun j hj ↦ ?_⟩
  · rw [iteratedExp_succ, exp_le_exp]
    exact le_iteratedExp_lnStar x
  · cases j with
    | zero => simpa [iteratedExp_zero] using one_lt_exp_iff.mpr hx
    | succ m =>
      rw [iteratedExp_succ, exp_lt_exp]
      exact iteratedExp_lt_of_lt_lnStar (Nat.lt_of_succ_lt_succ hj)

/-- Functional equation for `Real.log`: for `1 < a`,
`Real.lnStar a = Real.lnStar (Real.log a) + 1`. -/
theorem lnStar_log {a : ℝ} (ha : 1 < a) : lnStar a = lnStar (log a) + 1 := by
  have hlog : 0 < log a := log_pos ha
  conv_lhs => rw [← exp_log (zero_lt_one.trans ha)]
  exact lnStar_exp hlog

/-- One additional logarithm beyond `Real.lnStar a` becomes nonpositive when `0 < a`. -/
theorem iteratedLog_succ_lnStar_le_zero {a : ℝ} (ha : 0 < a) :
    iteratedLog (lnStar a + 1) a ≤ 0 := by
  rw [iteratedLog_succ]
  exact log_nonpos (iteratedLog_pos_of_le_lnStar ha le_rfl).le (iteratedLog_lnStar_le_one a)

/-- Floor upper bound: `Real.lnStar a ≤ ⌊a⌋₊` for every `a : ℝ`. -/
theorem lnStar_le_floor (a : ℝ) : lnStar a ≤ ⌊a⌋₊ := by
  by_cases ha : 0 ≤ a
  · exact lnStar_le_iff_le_iteratedExp.mpr
      ((Nat.lt_floor_add_one a).le.trans (iteratedExp_one_ge_succ ⌊a⌋₊))
  · have ha_neg : a < 0 := lt_of_not_ge ha
    simp [lnStar_eq_zero_iff.mpr (ha_neg.le.trans zero_le_one)]

/-- Linear natural-number upper bound: `Real.lnStar (n : ℝ) ≤ n`. -/
theorem lnStar_nat_le (n : ℕ) : lnStar (n : ℝ) ≤ n :=
  (lnStar_le_floor (n : ℝ)).trans (by simp)

/-- Divergence of `Real.lnStar` to `+∞` as `a → +∞`. -/
theorem tendsto_lnStar_atTop : Tendsto lnStar atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨iteratedExp N 1 + 1, fun a ha ↦ ?_⟩
  exact (lt_lnStar_iff_iteratedExp_lt.mpr (by linarith)).le

/-! ### Comparison with the strict `< 1` threshold and explicit witnesses -/

/-- Every real number admits an iterate `k : ℕ` with `Real.iteratedLog k a < 1`. -/
theorem exists_iteratedLog_lt_one (a : ℝ) : ∃ k : ℕ, iteratedLog k a < 1 := by
  by_cases ha : a ≤ 0
  · exact ⟨0, by simpa using ha.trans_lt zero_lt_one⟩
  · have ha_pos : 0 < a := lt_of_not_ge ha
    exact ⟨lnStar a + 1, (iteratedLog_succ_lnStar_le_zero ha_pos).trans_lt zero_lt_one⟩

/-- Away from the tetration tower `{Real.iteratedExp k 1 | k : ℕ}`, stopping at `≤ 1` agrees
with stopping at `< 1`. -/
theorem lnStar_eq_find_iteratedLog_lt_of_ne {a : ℝ} (hne : ∀ k : ℕ, a ≠ iteratedExp k 1) :
    lnStar a =
      @Nat.find (fun k ↦ iteratedLog k a < 1) (Classical.decPred _)
        (exists_iteratedLog_lt_one a) := by
  have hlt_exp : a < iteratedExp (lnStar a) 1 :=
    lt_of_le_of_ne (le_iteratedExp_lnStar a) (hne (lnStar a))
  have hspec : iteratedLog (lnStar a) a < 1 := by
    cases hk : lnStar a with
    | zero =>
      rw [hk, iteratedExp_zero] at hlt_exp
      simpa [iteratedLog_zero] using hlt_exp
    | succ m =>
      have hm_lt : m < lnStar a := hk ▸ Nat.lt_succ_self m
      have hm_exp : iteratedExp m 1 < a := iteratedExp_lt_of_lt_lnStar hm_lt
      have hm0 : iteratedExp (m + 1) 0 < a := by rwa [iteratedExp_succ_zero]
      have hm1 : iteratedExp (m + 1) 0 < iteratedExp (m + 1) 1 := iteratedExp_zero_lt_one (m + 1)
      have hstrict := strictMonoOn_iteratedLog (m + 1) hm0 hm1 (hk ▸ hlt_exp)
      rwa [iteratedLog_iteratedExp] at hstrict
  refine le_antisymm ?_
    (@Nat.find_min' _ (Classical.decPred _) (exists_iteratedLog_lt_one a) (lnStar a) hspec)
  by_contra! hlt
  have hge := one_lt_iteratedLog_of_lt_lnStar hlt
  exact hge.not_gt (@Nat.find_spec _ (Classical.decPred _) (exists_iteratedLog_lt_one a))

/-- Exact evaluation `Real.lnStar 2 = 1`. -/
theorem lnStar_two : lnStar 2 = 1 := by
  refine lnStar_eq_iff.mpr ⟨?_, fun j hj ↦ ?_⟩
  · simpa [iteratedExp_one] using exp_one_gt_two.le
  · have hj0 : j = 0 := by omega
    subst hj0
    norm_num

/-- Exact evaluation `Real.lnStar (Real.exp 2) = 2`. -/
theorem lnStar_exp_two : lnStar (exp 2) = 2 := by
  rw [lnStar_exp zero_lt_two, lnStar_two]

/-- Boundary discrepancy witness at `a = Real.exp 1`: stopping at `≤ 1` yields
`Real.lnStar (exp 1) = 1`, whereas stopping strictly below `1` yields `2`. -/
theorem find_iteratedLog_lt_one_exp_one :
    lnStar (exp 1) = 1 ∧
    @Nat.find (fun k ↦ iteratedLog k (exp 1) < 1) (Classical.decPred _)
      (exists_iteratedLog_lt_one (exp 1)) = 2 := by
  set k := @Nat.find (fun k ↦ iteratedLog k (exp 1) < 1) (Classical.decPred _)
    (exists_iteratedLog_lt_one (exp 1))
  refine ⟨by simpa [iteratedExp_one] using lnStar_iteratedExp_one 1, ?_⟩
  have hle : k ≤ 2 :=
    @Nat.find_min' _ (Classical.decPred _) (exists_iteratedLog_lt_one (exp 1)) 2 (by
      simp [iteratedLog_succ, log_exp])
  refine le_antisymm hle ?_
  by_contra! hlt
  have hspec := @Nat.find_spec _ (Classical.decPred _) (exists_iteratedLog_lt_one (exp 1))
  change iteratedLog k (exp 1) < 1 at hspec
  interval_cases k
  · simp only [iteratedLog_zero] at hspec
    linarith [exp_one_gt_two]
  · simp only [iteratedLog_succ, iteratedLog_zero, log_exp] at hspec
    exact lt_irrefl (1 : ℝ) hspec

end Real
