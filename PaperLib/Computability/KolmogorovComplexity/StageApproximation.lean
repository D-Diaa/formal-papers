/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Computability.KolmogorovComplexity.Uncomputability

/-!
# Stage-Wise Computable Upper Approximation to Prefix-Free Kolmogorov Complexity

This module constructs a canonical primitive-recursive, stage-wise, monotonically non-increasing,
program-backed upper approximation `Computability.prefixComplexityStageApprox` ($K_s(x)$) to
prefix-free Kolmogorov complexity `Computability.prefixComplexity` ($K(x)$) over binary words
`List Bool`, proves the stage-wise Kraft inequality and sublevel counting bounds at every
stage, establishes eventual stabilization to $K(x)$, and proves that no computable monotonically
non-decreasing approximation can converge pointwise to $K$. All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Starting from a fixed universal prefix `π` simulating `Computability.selfDelimMachine` on
`Computability.univPrefixMachine`, every word `x : List Bool` admits a primitive-recursive fallback
program `π ++ selfDelim x` outputting `x`. At each stage `s`, the approximating program
`Computability.prefixComplexityStageProg s x` inspects stages `0, ..., s - 1` of the
conflict-trimmed prefix-free stage evaluator `Computability.evalPrefixStage univPrefixCode` and
retains the shortest program found so far that outputs `x`. Taking program lengths yields
`Computability.prefixComplexityStageApprox s x`, which is primitive recursive, satisfies
$K_s(x) \ge 1$ and $\sum_x 2^{-K_s(x)} \le 1$ at every stage $s$ (because every value is realized
by a program in the prefix-free halting domain of `Computability.univPrefixMachine`), decreases
monotonically in $s$, and stabilizes at $K(x)$ once an optimal program for $x$ halts. Conversely,
Berry's paradox rules out any computable monotone non-decreasing approximation converging pointwise
to $K$.

## Main definitions

- `Computability.prefixComplexityStageProg`: stage-`s` shortest halting program for `x` on
  `Computability.univPrefixMachine` up to stage `s`.
- `Computability.prefixComplexityStageApprox`: stage-`s` upper approximation $K_s(x)$ defined as
  the length of `Computability.prefixComplexityStageProg s x`.

## Main results

- `Computability.prefixComplexityStageApprox_def`: definitional formula for
  `Computability.prefixComplexityStageApprox`.
- `Computability.primrec₂_prefixComplexityStageProg`,
  `Computability.primrec₂_prefixComplexityStageApprox`,
  `Computability.computable₂_prefixComplexityStageApprox`: primitive recursiveness and computability
  of the stage approximation.
- `Computability.mem_univPrefixMachine_prefixComplexityStageProg`,
  `Computability.prefixComplexityStageProg_injective`,
  `Computability.isPrefixFree_range_prefixComplexityStageProg`,
  `Computability.one_le_prefixComplexityStageApprox`: program soundness, injectivity, stage-wise
  prefix-freeness, and positive length lower bound.
- `Computability.sum_two_inv_pow_prefixComplexityStageApprox_le_one`,
  `Computability.summable_two_inv_pow_prefixComplexityStageApprox`,
  `Computability.tsum_two_inv_pow_prefixComplexityStageApprox_le_one`,
  `Computability.card_filter_finset_prefixComplexityStageApprox_le`,
  `Computability.card_filter_finset_prefixComplexityStageApprox_le_real`,
  `Computability.card_filter_prefixComplexityStageApprox_le`,
  `Computability.card_filter_prefixComplexityStageApprox_le_real`: stage-wise Kraft inequality and
  sublevel cardinality bounds over arbitrary finite sets and fixed-length binary words.
- `Computability.prefixComplexity_le_prefixComplexityStageApprox`,
  `Computability.prefixComplexityStageApprox_succ_le`,
  `Computability.prefixComplexityStageApprox_antitone`,
  `Computability.eventually_prefixComplexityStageApprox_eq`,
  `Computability.tendsto_prefixComplexityStageApprox`,
  `Computability.tendsto_real_prefixComplexityStageApprox`: upper-bound property, antitone
  monotonicity, eventual stabilization, and convergence in `ℕ` and `ℝ`.
- `Computability.not_exists_computable_monotone_tendsto_prefixComplexity`: impossibility of a
  computable monotonically non-decreasing approximation converging pointwise to $K$.

## References

- M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  4th ed., Springer, Cham, 2019, ISBN 978-3-030-11297-4.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Theory and
  Applications of Computability, Springer, New York, 2010, ISBN 978-0-387-95567-4.
- A. Nies, *Computability and Randomness*, Oxford Logic Guides **51**, Oxford University Press,
  Oxford, 2009, doi:10.1093/acprof:oso/9780199230761.001.0001, ISBN 978-0-19-923076-1.
- A. Shen, V. A. Uspensky, and N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs **220**, American Mathematical Society, Providence, RI, 2017,
  doi:10.1090/surv/220.

## Tags

Kolmogorov complexity, prefix-free complexity, upper semicomputability, stage approximation, Kraft
inequality, Berry's paradox
-/

public section

namespace Computability

open InformationTheory

section DefinitionAndComputability

private noncomputable def fallbackPrefix : List Bool :=
  Classical.choose (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine)

private lemma univPrefixMachine_fallbackPrefix (p y : List Bool) :
    univPrefixMachine (fallbackPrefix ++ p) y = selfDelimMachine p y :=
  Classical.choose_spec (universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine) p y

private noncomputable def fallbackPrefixProg (x : List Bool) : List Bool :=
  fallbackPrefix ++ selfDelim x

private lemma primrec_fallbackPrefixProg : Primrec fallbackPrefixProg :=
  Primrec.list_append.comp (Primrec.const fallbackPrefix) primrec_selfDelim

private lemma mem_univPrefixMachine_fallbackPrefixProg (x : List Bool) :
    x ∈ univPrefixMachine (fallbackPrefixProg x) [] := by
  rw [fallbackPrefixProg, univPrefixMachine_fallbackPrefix, selfDelimMachine_selfDelim]
  exact Part.mem_some x

private noncomputable def stageUpdate (x : List Bool) (t : ℕ) (best : List Bool) : List Bool :=
  if evalPrefixStage univPrefixCode (stageProg t) [] t = some x ∧
      (stageProg t).length < best.length then
    stageProg t
  else
    best

/-- Stage-`s` best prefix-free program for `x` on `Computability.univPrefixMachine`, initialized to
a fixed primitive-recursive self-delimiting fallback program and updated at each stage `t < s`
whenever `Computability.evalPrefixStage univPrefixCode (stageProg t) [] t` outputs `x` via a
strictly shorter program. -/
noncomputable def prefixComplexityStageProg : ℕ → List Bool → List Bool
  | 0, x => fallbackPrefixProg x
  | s + 1, x => stageUpdate x s (prefixComplexityStageProg s x)

/-- Stage-`s` program-backed upper approximation $K_s(x)$ to `Computability.prefixComplexity x`,
defined as the length of `Computability.prefixComplexityStageProg s x`. -/
noncomputable def prefixComplexityStageApprox (s : ℕ) (x : List Bool) : ℕ :=
  (prefixComplexityStageProg s x).length

/-- Definitional characterization of `Computability.prefixComplexityStageApprox` as the length of
`Computability.prefixComplexityStageProg`. -/
lemma prefixComplexityStageApprox_def (s : ℕ) (x : List Bool) :
    prefixComplexityStageApprox s x = (prefixComplexityStageProg s x).length := by
  rfl

/-- The stage-wise approximating program `Computability.prefixComplexityStageProg` is primitive
recursive in `(s, x)`. -/
theorem primrec₂_prefixComplexityStageProg : Primrec₂ prefixComplexityStageProg := by
  have hx : Primrec (fun p : List Bool × (ℕ × List Bool) ↦ p.1) := Primrec.fst
  have ht : Primrec (fun p : List Bool × (ℕ × List Bool) ↦ p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hbest : Primrec (fun p : List Bool × (ℕ × List Bool) ↦ p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hprog : Primrec (fun p : List Bool × (ℕ × List Bool) ↦ stageProg p.2.1) :=
    primrec_stageProg.comp ht
  have heval : Primrec (fun p : List Bool × (ℕ × List Bool) ↦
      evalPrefixStage univPrefixCode (stageProg p.2.1) [] p.2.1) :=
    (primrec_evalPrefixStage_stageProg univPrefixCode).comp ((Primrec.const []).pair ht)
  have hcond : PrimrecPred (fun p : List Bool × (ℕ × List Bool) ↦
      evalPrefixStage univPrefixCode (stageProg p.2.1) [] p.2.1 = some p.1 ∧
        (stageProg p.2.1).length < p.2.2.length) :=
    (Primrec.eq.comp heval (Primrec.option_some.comp hx)).and
      (Primrec.nat_lt.comp (Primrec.list_length.comp hprog) (Primrec.list_length.comp hbest))
  have hstep : Primrec₂ (fun x (tb : ℕ × List Bool) ↦ stageUpdate x tb.1 tb.2) :=
    Primrec.ite hcond hprog hbest
  have hrec := (Primrec.nat_rec primrec_fallbackPrefixProg hstep).swap
  refine hrec.of_eq fun s x ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.swap] at ih ⊢
    change Nat.rec (fallbackPrefixProg x) (fun n IH ↦ stageUpdate x n IH) (s + 1) =
      prefixComplexityStageProg (s + 1) x
    rw [prefixComplexityStageProg]
    exact congr_arg (stageUpdate x s) ih

/-- The stage-wise complexity approximation `Computability.prefixComplexityStageApprox` is primitive
recursive in `(s, x)`. -/
theorem primrec₂_prefixComplexityStageApprox : Primrec₂ prefixComplexityStageApprox :=
  Primrec.list_length.comp primrec₂_prefixComplexityStageProg

/-- The stage-wise complexity approximation `Computability.prefixComplexityStageApprox` is
computable in `(s, x)`. -/
theorem computable₂_prefixComplexityStageApprox : Computable₂ prefixComplexityStageApprox :=
  primrec₂_prefixComplexityStageApprox.to_comp

end DefinitionAndComputability

section SoundnessAndKraft

/-- At every stage `s`, `Computability.prefixComplexityStageProg s x` is a valid program on
`Computability.univPrefixMachine` producing `x`. -/
theorem mem_univPrefixMachine_prefixComplexityStageProg (s : ℕ) (x : List Bool) :
    x ∈ univPrefixMachine (prefixComplexityStageProg s x) [] := by
  induction s with
  | zero => exact mem_univPrefixMachine_fallbackPrefixProg x
  | succ s ih =>
    simp only [prefixComplexityStageProg, stageUpdate]
    split_ifs with h
    · rw [← evalPrefixCode_univPrefixCode]
      exact mem_evalPrefixCode_iff.mpr ⟨s, h.1⟩
    · exact ih

/-- For every stage `s`, the program map `x ↦ Computability.prefixComplexityStageProg s x` is
injective. -/
theorem prefixComplexityStageProg_injective (s : ℕ) :
    Function.Injective (prefixComplexityStageProg s) := by
  intro x₁ x₂ h
  have h₁ := mem_univPrefixMachine_prefixComplexityStageProg s x₁
  have h₂ := mem_univPrefixMachine_prefixComplexityStageProg s x₂
  rw [h] at h₁
  exact Part.mem_unique h₁ h₂

/-- For every stage `s`, the range of `Computability.prefixComplexityStageProg s` is a prefix-free
set of binary words. -/
theorem isPrefixFree_range_prefixComplexityStageProg (s : ℕ) :
    InformationTheory.IsPrefixFree (Set.range (prefixComplexityStageProg s)) := by
  have hsub : Set.range (prefixComplexityStageProg s) ⊆
      {p : List Bool | (univPrefixMachine p []).Dom} := by
    rintro _ ⟨x, rfl⟩
    exact (mem_univPrefixMachine_prefixComplexityStageProg s x).fst
  exact (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []).anti hsub

/-- At every stage `s`, every word `x` satisfies `1 ≤ prefixComplexityStageApprox s x`. -/
theorem one_le_prefixComplexityStageApprox (s : ℕ) (x : List Bool) :
    1 ≤ prefixComplexityStageApprox s x := by
  have hne : prefixComplexityStageProg s x ≠ [] :=
    ne_nil_of_mem_univPrefixMachine (mem_univPrefixMachine_prefixComplexityStageProg s x)
  rw [prefixComplexityStageApprox_def]
  exact Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)

/-- Finite stage-wise Kraft inequality: for every stage `s` and finite set `F` of binary words,
`∑ x ∈ F, (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s x ≤ 1`. -/
theorem sum_two_inv_pow_prefixComplexityStageApprox_le_one (s : ℕ) (F : Finset (List Bool)) :
    ∑ x ∈ F, (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s x ≤ 1 := by
  let emb : List Bool ↪ List Bool :=
    ⟨prefixComplexityStageProg s, prefixComplexityStageProg_injective s⟩
  have hsub : ((F.map emb : Finset (List Bool)) : Set (List Bool)) ⊆
      Set.range (prefixComplexityStageProg s) := by
    intro _ hp
    rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hkraft :=
    ((isPrefixFree_range_prefixComplexityStageProg s).anti hsub).sum_two_inv_pow_length_le_one
  simpa [emb, prefixComplexityStageApprox_def] using hkraft

private noncomputable def stageProgRange (s : ℕ) (x : List Bool) :
    Set.range (prefixComplexityStageProg s) :=
  ⟨prefixComplexityStageProg s x, ⟨x, rfl⟩⟩

private lemma stageProgRange_injective (s : ℕ) : Function.Injective (stageProgRange s) :=
  fun _ _ h ↦ prefixComplexityStageProg_injective s (Subtype.ext_iff.mp h)

/-- For every stage `s`, the Kraft family `x ↦ (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s x` is
summable in `ℝ`. -/
theorem summable_two_inv_pow_prefixComplexityStageApprox (s : ℕ) :
    Summable (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s x) := by
  have hcomp : (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s x) =
      (fun p : Set.range (prefixComplexityStageProg s) ↦ (2 : ℝ)⁻¹ ^ p.1.length) ∘
        stageProgRange s := rfl
  rw [hcomp]
  exact (isPrefixFree_range_prefixComplexityStageProg s).summable_two_inv_pow_length.comp_injective
    (stageProgRange_injective s)

/-- Infinite stage-wise Kraft inequality: for every stage `s`,
`∑' x : List Bool, (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s x ≤ 1`. -/
theorem tsum_two_inv_pow_prefixComplexityStageApprox_le_one (s : ℕ) :
    ∑' x : List Bool, (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s x ≤ 1 := by
  have hpf := isPrefixFree_range_prefixComplexityStageProg s
  refine ((summable_two_inv_pow_prefixComplexityStageApprox s).tsum_le_tsum_of_inj
    (stageProgRange s) (stageProgRange_injective s)
    (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr zero_le_two) _)
    (fun _ ↦ le_rfl)
    hpf.summable_two_inv_pow_length).trans hpf.tsum_two_inv_pow_length_le_one

/-- Stage-wise sublevel counting bound over any finite set `S` of binary words: at most `2 ^ r`
words in `S` have `prefixComplexityStageApprox s w ≤ r`. -/
theorem card_filter_finset_prefixComplexityStageApprox_le
    (s : ℕ) (S : Finset (List Bool)) (r : ℕ) :
    (S.filter (fun w ↦ prefixComplexityStageApprox s w ≤ r)).card ≤ 2 ^ r := by
  let F := S.filter (fun w ↦ prefixComplexityStageApprox s w ≤ r)
  have hkraft := sum_two_inv_pow_prefixComplexityStageApprox_le_one s F
  have hle : (F.card : ℝ) * (2 : ℝ)⁻¹ ^ r ≤
      ∑ w ∈ F, (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw ↦
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Finset.mem_filter.mp hw).2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h1 : (F.card : ℝ) * (2 : ℝ)⁻¹ ^ r ≤ 1 := hle.trans hkraft
  have hcardR : (F.card : ℝ) ≤ (2 : ℝ) ^ r := by
    calc (F.card : ℝ)
        = (F.card : ℝ) * (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ r := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
      _ ≤ 1 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = (2 : ℝ) ^ r := one_mul _
  exact_mod_cast hcardR

/-- Real-threshold stage-wise sublevel counting bound over any finite set `S` of binary words: for
every `t : ℝ`, the number of words in `S` satisfying `(prefixComplexityStageApprox s w : ℝ) ≤ t` is
at most `(2 : ℝ) ^ t`. -/
theorem card_filter_finset_prefixComplexityStageApprox_le_real
    (s : ℕ) (S : Finset (List Bool)) (t : ℝ)
    [DecidablePred (fun w ↦ (prefixComplexityStageApprox s w : ℝ) ≤ t)] :
    ((S.filter (fun w ↦ (prefixComplexityStageApprox s w : ℝ) ≤ t)).card : ℝ) ≤ (2 : ℝ) ^ t := by
  let F := S.filter (fun w ↦ (prefixComplexityStageApprox s w : ℝ) ≤ t)
  have hkraft := sum_two_inv_pow_prefixComplexityStageApprox_le_one s F
  have hle : (F.card : ℝ) * ((2 : ℝ) ^ t)⁻¹ ≤
      ∑ w ∈ F, (2 : ℝ)⁻¹ ^ prefixComplexityStageApprox s w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hwt : (prefixComplexityStageApprox s w : ℝ) ≤ t := (Finset.mem_filter.mp hw).2
    have hpow : (2 : ℝ) ^ (prefixComplexityStageApprox s w : ℝ) ≤ (2 : ℝ) ^ t :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hwt
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (prefixComplexityStageApprox s w : ℝ) :=
      Real.rpow_pos_of_pos zero_lt_two _
    have hinv : ((2 : ℝ) ^ t)⁻¹ ≤ ((2 : ℝ) ^ (prefixComplexityStageApprox s w : ℝ))⁻¹ :=
      inv_anti₀ hpos hpow
    simpa [Real.rpow_natCast, inv_pow] using hinv
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos zero_lt_two t
  have h1 : (F.card : ℝ) * ((2 : ℝ) ^ t)⁻¹ ≤ 1 := hle.trans hkraft
  calc (F.card : ℝ)
      = (F.card : ℝ) * ((2 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ t := by
          rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    _ ≤ 1 * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = (2 : ℝ) ^ t := one_mul _

/-- Stage-wise sublevel counting bound over length-`n` words: at most `2 ^ r` words of length `n`
have `prefixComplexityStageApprox s w ≤ r`. -/
theorem card_filter_prefixComplexityStageApprox_le (s n r : ℕ) :
    ((stringsOfLength n).filter (fun w ↦ prefixComplexityStageApprox s w ≤ r)).card ≤ 2 ^ r :=
  card_filter_finset_prefixComplexityStageApprox_le s (stringsOfLength n) r

/-- Real-threshold stage-wise sublevel counting bound over length-`n` words: for every `t : ℝ`,
the number of length-`n` words satisfying `(prefixComplexityStageApprox s w : ℝ) ≤ t` is at most
`(2 : ℝ) ^ t`. -/
theorem card_filter_prefixComplexityStageApprox_le_real (s n : ℕ) (t : ℝ)
    [DecidablePred (fun w ↦ (prefixComplexityStageApprox s w : ℝ) ≤ t)] :
    (((stringsOfLength n).filter
        (fun w ↦ (prefixComplexityStageApprox s w : ℝ) ≤ t)).card : ℝ) ≤ (2 : ℝ) ^ t :=
  card_filter_finset_prefixComplexityStageApprox_le_real s (stringsOfLength n) t

end SoundnessAndKraft

section MonotonicityAndConvergence

/-- At every stage `s`, `Computability.prefixComplexityStageApprox s x` upper-bounds
`Computability.prefixComplexity x`. -/
theorem prefixComplexity_le_prefixComplexityStageApprox (s : ℕ) (x : List Bool) :
    prefixComplexity x ≤ prefixComplexityStageApprox s x :=
  prefixComplexity_le (mem_univPrefixMachine_prefixComplexityStageProg s x)

/-- Stepwise monotonicity:
`prefixComplexityStageApprox (s + 1) x ≤ prefixComplexityStageApprox s x`. -/
theorem prefixComplexityStageApprox_succ_le (s : ℕ) (x : List Bool) :
    prefixComplexityStageApprox (s + 1) x ≤ prefixComplexityStageApprox s x := by
  simp only [prefixComplexityStageApprox_def, prefixComplexityStageProg, stageUpdate]
  split_ifs with h
  · exact Nat.le_of_lt h.2
  · exact le_rfl

/-- For every binary word `x`, the stage approximation `s ↦ prefixComplexityStageApprox s x` is
monotonically non-increasing (`Antitone`). -/
theorem prefixComplexityStageApprox_antitone (x : List Bool) :
    Antitone (fun s ↦ prefixComplexityStageApprox s x) :=
  antitone_nat_of_succ_le fun s ↦ prefixComplexityStageApprox_succ_le s x

/-- For every binary word `x`, `Computability.prefixComplexityStageApprox s x` eventually
stabilizes at `Computability.prefixComplexity x`. -/
theorem eventually_prefixComplexityStageApprox_eq (x : List Bool) :
    ∀ᶠ s in Filter.atTop, prefixComplexityStageApprox s x = prefixComplexity x := by
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexity x
  rw [← evalPrefixCode_univPrefixCode] at hx
  obtain ⟨s₀, hs₀⟩ := mem_evalPrefixCode_iff.mp hx
  have hprog : stageProg s₀ = p := stageProg_eq_of_mem_evalPrefixStage hs₀
  have heval : evalPrefixStage univPrefixCode (stageProg s₀) [] s₀ = some x := by
    simpa [hprog] using hs₀
  have hstep : prefixComplexityStageApprox (s₀ + 1) x ≤ p.length := by
    simp only [prefixComplexityStageApprox_def, prefixComplexityStageProg, stageUpdate]
    split_ifs with h
    · simp only [hprog, le_rfl]
    · by_contra hgt
      exact h ⟨heval, by simpa [hprog] using Nat.lt_of_not_ge hgt⟩
  refine Filter.eventually_atTop.mpr ⟨s₀ + 1, fun s hs ↦ ?_⟩
  exact le_antisymm
    (((prefixComplexityStageApprox_antitone x hs).trans hstep).trans_eq hlen)
    (prefixComplexity_le_prefixComplexityStageApprox s x)

/-- Pointwise convergence in `ℕ`: for every `x`, `prefixComplexityStageApprox s x` converges to
`prefixComplexity x` as `s → ∞`. -/
theorem tendsto_prefixComplexityStageApprox (x : List Bool) :
    Filter.Tendsto (fun s ↦ prefixComplexityStageApprox s x) Filter.atTop
      (nhds (prefixComplexity x)) :=
  tendsto_const_nhds.congr'
    ((eventually_prefixComplexityStageApprox_eq x).mono fun _ hs ↦ hs.symm)

/-- Pointwise convergence in `ℝ`: for every `x`, `(prefixComplexityStageApprox s x : ℝ)` converges
to `(prefixComplexity x : ℝ)` as `s → ∞`. -/
theorem tendsto_real_prefixComplexityStageApprox (x : List Bool) :
    Filter.Tendsto (fun s ↦ (prefixComplexityStageApprox s x : ℝ)) Filter.atTop
      (nhds (prefixComplexity x : ℝ)) :=
  tendsto_const_nhds.congr'
    ((eventually_prefixComplexityStageApprox_eq x).mono fun _ hs ↦ by simp only [hs])

end MonotonicityAndConvergence

section NoMonotoneLowerApproximation

/-- No computable monotonically non-decreasing stage approximation can converge pointwise to
`Computability.prefixComplexity`. -/
theorem not_exists_computable_monotone_tendsto_prefixComplexity :
    ¬ ∃ K_hat : ℕ → List Bool → ℕ,
        Computable₂ K_hat ∧
          (∀ x, Monotone (fun s ↦ K_hat s x)) ∧
          (∀ x, Filter.Tendsto (fun s ↦ K_hat s x) Filter.atTop (nhds (prefixComplexity x))) := by
  rintro ⟨K_hat, hcomp, hmono, htend⟩
  have hev (x : List Bool) : ∀ᶠ s in Filter.atTop, K_hat s x = prefixComplexity x := by
    simpa only [nhds_discrete, Filter.tendsto_pure] using htend x
  have hle (s : ℕ) (x : List Bool) : K_hat s x ≤ prefixComplexity x := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev x)
    exact (hmono x (le_max_left s N)).trans_eq (hN (max s N) (le_max_right s N))
  let p : ℕ → ℕ → Bool := fun m n ↦ decide (m ≤ K_hat n.unpair.1 (stageProg n))
  have hp : Partrec₂ (fun m n ↦ (Part.some (p m n) : Part Bool)) := by
    have hK : Computable (fun q : ℕ × ℕ ↦ K_hat q.2.unpair.1 (stageProg q.2)) :=
      hcomp.comp
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp)
        ((primrec_stageProg.comp Primrec.snd).to_comp)
    have hdec : Computable (fun q : ℕ × ℕ ↦ decide (q.1 ≤ K_hat q.2.unpair.1 (stageProg q.2))) :=
      Computable₂.comp Primrec.nat_le.decide.to_comp Computable.fst hK
    exact hdec.partrec.to₂
  have hdom (m : ℕ) : (Nat.rfind (fun n ↦ Part.some (p m n))).Dom := by
    obtain ⟨x, hx⟩ := forall_exists_le_prefixComplexity m
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev x)
    let n₀ : ℕ := Nat.pair N (Encodable.encode x)
    have htrue : p m n₀ = true := by
      simp only [p, n₀, Nat.unpair_pair, stageProg_pair_encode, hN N le_rfl, decide_eq_true_eq]
      exact hx
    obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := p m) htrue
    exact hn.fst
  let κ : ℕ → ℕ := fun m ↦ (Nat.rfind (fun n ↦ Part.some (p m n))).get (hdom m)
  have hκ : Computable κ :=
    (Partrec.rfind hp).of_eq_tot fun m ↦ Part.get_mem (hdom m)
  refine not_exists_computable_forall_le_prefixComplexity
    ⟨fun m ↦ stageProg (κ m), primrec_stageProg.to_comp.comp hκ, fun m ↦ ?_⟩
  have hspec : p m (κ m) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (hdom m)))).symm
  have hm : m ≤ K_hat (κ m).unpair.1 (stageProg (κ m)) :=
    decide_eq_true_eq.mp hspec
  exact hm.trans (hle (κ m).unpair.1 (stageProg (κ m)))

end NoMonotoneLowerApproximation

end Computability

end
