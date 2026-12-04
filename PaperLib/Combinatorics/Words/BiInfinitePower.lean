module

public import PaperLib.Combinatorics.Words.FractionalPower
public import PaperLib.Combinatorics.Words.InfiniteWord

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Powers on Infinite Words, Bi-Infinite Quasiperiods, and Uniform Morphisms

This module builds on `PaperLib.Combinatorics.Words.FractionalPower` (`List.IsFractionalPower`,
`List.IsPowerFreeWord`, `List.IsStrictPowerFreeWord`) and
`PaperLib.Combinatorics.Words.InfiniteWord` to develop repetition avoidance on one-sided
(`ℕ → α`) and bi-infinite (`ℤ → α`) words, weak quasiperiods of bi-infinite words, and block
slicing and letter-density convergence for uniform morphisms:
1. Small bridges and rational cross-multiplication lemmas on `List` extending
   `PaperLib.Combinatorics.Words.FractionalPower`
   (`List.isPowerFreeWord_two_iff_isSquarefreeWord`, `List.IsFractionalPower.take`,
   `List.isPowerFreeWord_div_iff`, `List.isStrictPowerFreeWord_div_iff`).
2. One-sided and bi-infinite `r`- and `r⁺`-power-freeness over `r : ℝ`
   (`InfiniteWord.IsPowerFreeOneSided`, `InfiniteWord.IsPlusPowerFreeOneSided`,
   `InfiniteWord.IsPowerFreeBiInfinite`, `InfiniteWord.IsPlusPowerFreeBiInfinite`), index and
   slice characterizations, bi-infinite squarefreeness (`InfiniteWord.IsSquarefreeBiInfinite`),
   threshold monotonicity and boundary negations for `r ≤ 1` / `r < 1`, and weak quasiperiods of
   bi-infinite words (`InfiniteWord.IsBiQuasiperiod`) with their bounded-gap characterization.
3. Uniform morphisms on bi-infinite words (`InfiniteWord.applyUniformMorph`), aligned block-slice
   expansions (`biSlice_applyUniformMorph_one`, `biSlice_applyUniformMorph_mul`), and empirical
   tile letter-count convergence (`InfiniteWord.tendsto_letterFreq_applyUniformMorph`).
4. Concrete binary and bi-infinite witnesses verifying non-vacuity and sharpness.

## Main declarations

* `List.isPowerFreeWord_two_iff_isSquarefreeWord`, `List.IsFractionalPower.take`,
  `List.isPowerFreeWord_div_iff`, `List.isStrictPowerFreeWord_div_iff`,
  `List.isPowerFreeWord_div_iff_bounded`, `List.isStrictPowerFreeWord_div_iff_bounded`.
* `InfiniteWord.IsPowerFreeOneSided`, `InfiniteWord.isPowerFreeOneSided_iff_forall`,
  `InfiniteWord.isPowerFreeOneSided_iff_forall_of_one_lt`,
  `InfiniteWord.isPowerFreeOneSided_iff_not_exists_slice`.
* `InfiniteWord.IsPlusPowerFreeOneSided`, `InfiniteWord.isPlusPowerFreeOneSided_iff_forall`,
  `InfiniteWord.isPlusPowerFreeOneSided_iff_forall_of_one_le`,
  `InfiniteWord.isPlusPowerFreeOneSided_iff_not_exists_slice`.
* `InfiniteWord.IsPowerFreeBiInfinite`, `InfiniteWord.isPowerFreeBiInfinite_iff_forall`,
  `InfiniteWord.isPowerFreeBiInfinite_iff_forall_of_one_lt`,
  `InfiniteWord.isPowerFreeBiInfinite_iff_not_exists_slice`,
  `InfiniteWord.isPowerFreeBiInfinite_two_iff_isSquarefreeBiInfinite`.
* `InfiniteWord.IsPlusPowerFreeBiInfinite`, `InfiniteWord.isPlusPowerFreeBiInfinite_iff_forall`,
  `InfiniteWord.isPlusPowerFreeBiInfinite_iff_forall_of_one_le`,
  `InfiniteWord.isPlusPowerFreeBiInfinite_iff_not_exists_slice`,
  `InfiniteWord.isPlusPowerFreeBiInfinite_two_iff_no_overlaps`,
  `InfiniteWord.isPlusPowerFreeBiInfinite_two_iff_isOverlapFreeWord`.
* `InfiniteWord.IsSquarefreeBiInfinite`, `InfiniteWord.isSquarefreeBiInfinite_iff_forall`.
* `InfiniteWord.IsBiQuasiperiod`, `InfiniteWord.isBiQuasiperiod_def`,
  `InfiniteWord.isBiQuasiperiod_iff`, `InfiniteWord.IsBiQuasiperiod.mem_biLanguage`,
  `InfiniteWord.isBiQuasiperiod_iff_bounded_gaps`.
* `InfiniteWord.applyUniformMorph`, `InfiniteWord.applyUniformMorph_def`,
  `InfiniteWord.applyUniformMorph_mul_add`, `InfiniteWord.exists_mul_add_of_pos`,
  `InfiniteWord.biSlice_applyUniformMorph_one`, `InfiniteWord.biSlice_applyUniformMorph_mul`,
  `InfiniteWord.tendsto_letterFreq_applyUniformMorph`.
-/

public section

/-! ### 1. Bridges to `List.IsFractionalPower` and Rational Cross-Multiplication -/

namespace List

section ListBridges

variable {α : Type*}

/-- `List.IsSquareFree` (`SquareFree.lean`) is equivalent to `List.IsSquarefreeWord`
(`OverlapFree.lean`). -/
private theorem isSquareFree_iff_isSquarefreeWord {w : List α} :
    IsSquareFree w ↔ IsSquarefreeWord w := by
  constructor
  · intro h u hu ⟨x, hx, hux⟩
    exact h x hx (hux ▸ hu)
  · intro h x hx hinf
    exact h (x ++ x) hinf ⟨x, hx, rfl⟩

/-- A finite word `w` is `2`-free (`List.IsPowerFreeWord 2 w`) if and only if it is squarefree
(`List.IsSquarefreeWord w`). -/
theorem isPowerFreeWord_two_iff_isSquarefreeWord {w : List α} :
    IsPowerFreeWord 2 w ↔ IsSquarefreeWord w :=
  isPowerFreeWord_two_iff_isSquareFree.trans isSquareFree_iff_isSquarefreeWord

/-- Truncating a fractional power `w` of period `p` to any prefix length `m ≥ p` preserves
period `p`. -/
theorem IsFractionalPower.take {w : List α} {p m : ℕ} (h : IsFractionalPower w p)
    (hpm : p ≤ m) : IsFractionalPower (w.take m) p :=
  isFractionalPower_iff_hasBoundedPeriod.mpr
    ((isFractionalPower_iff_hasBoundedPeriod.mp h).take hpm)

private lemma div_le_div_nat_iff {a b p len : ℕ} (hb : 0 < b) (hp : 0 < p) :
    (a : ℝ) / (b : ℝ) ≤ (len : ℝ) / (p : ℝ) ↔ a * p ≤ b * len := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [div_le_div_iff₀ hbR hpR]
  exact_mod_cast (show (a : ℝ) * (p : ℝ) ≤ (len : ℝ) * (b : ℝ) ↔ a * p ≤ b * len by
    rw [mul_comm (len : ℝ)]; exact_mod_cast Iff.rfl)

private lemma div_lt_div_nat_iff {a b p len : ℕ} (hb : 0 < b) (hp : 0 < p) :
    (a : ℝ) / (b : ℝ) < (len : ℝ) / (p : ℝ) ↔ a * p < b * len := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [div_lt_div_iff₀ hbR hpR]
  exact_mod_cast (show (a : ℝ) * (p : ℝ) < (len : ℝ) * (b : ℝ) ↔ a * p < b * len by
    rw [mul_comm (len : ℝ)]; exact_mod_cast Iff.rfl)

/-- Rational cross-multiplication characterization of `List.IsPowerFreeWord ((a : ℝ) / b)` for
arbitrary integers `a, b : ℕ` with `0 < b`. -/
theorem isPowerFreeWord_div_iff {a b : ℕ} (hb : 0 < b) {w : List α} :
    IsPowerFreeWord ((a : ℝ) / (b : ℝ)) w ↔
      ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p → b * u.length < a * p := by
  rw [isPowerFreeWord_iff]
  refine ⟨fun h u hu p hp ↦ ?_, fun h u hu p hp ↦ ?_⟩
  · by_contra! hle
    exact h u hu p hp ((div_le_div_nat_iff hb hp.pos).mpr hle)
  · rw [div_le_div_nat_iff hb hp.pos]
    exact not_le_of_gt (h u hu p hp)

/-- Rational cross-multiplication characterization of `List.IsStrictPowerFreeWord ((a : ℝ) / b)`
for arbitrary integers `a, b : ℕ` with `0 < b`. -/
theorem isStrictPowerFreeWord_div_iff {a b : ℕ} (hb : 0 < b) {w : List α} :
    IsStrictPowerFreeWord ((a : ℝ) / (b : ℝ)) w ↔
      ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p → b * u.length ≤ a * p := by
  rw [isStrictPowerFreeWord_iff]
  refine ⟨fun h u hu p hp ↦ ?_, fun h u hu p hp ↦ ?_⟩
  · by_contra! hlt
    exact h u hu p hp ((div_lt_div_nat_iff hb hp.pos).mpr hlt)
  · rw [div_lt_div_nat_iff hb hp.pos]
    exact not_lt_of_ge (h u hu p hp)

/-- Decidable bounded `tails`/`inits` form of `List.isPowerFreeWord_div_iff`. -/
theorem isPowerFreeWord_div_iff_bounded {a b : ℕ} (hb : 0 < b) {w : List α} :
    IsPowerFreeWord ((a : ℝ) / (b : ℝ)) w ↔
      ∀ t ∈ w.tails, ∀ u ∈ t.inits, ∀ p ∈ List.range (u.length + 1),
        HasBoundedPeriod u p → b * u.length < a * p := by
  rw [isPowerFreeWord_div_iff hb]
  refine ⟨fun h t ht u hut p _ hp ↦ ?_, fun h u hu p hp ↦ ?_⟩
  · exact h u (infix_iff_mem_tails_inits.mpr ⟨t, ht, hut⟩) p
      (isFractionalPower_iff_hasBoundedPeriod.mpr hp)
  · obtain ⟨t, ht, hut⟩ := infix_iff_mem_tails_inits.mp hu
    exact h t ht u hut p (List.mem_range.mpr (Nat.lt_succ_of_le hp.le_length))
      (isFractionalPower_iff_hasBoundedPeriod.mp hp)

/-- Decidable bounded `tails`/`inits` form of `List.isStrictPowerFreeWord_div_iff`. -/
theorem isStrictPowerFreeWord_div_iff_bounded {a b : ℕ} (hb : 0 < b) {w : List α} :
    IsStrictPowerFreeWord ((a : ℝ) / (b : ℝ)) w ↔
      ∀ t ∈ w.tails, ∀ u ∈ t.inits, ∀ p ∈ List.range (u.length + 1),
        HasBoundedPeriod u p → b * u.length ≤ a * p := by
  rw [isStrictPowerFreeWord_div_iff hb]
  refine ⟨fun h t ht u hut p _ hp ↦ ?_, fun h u hu p hp ↦ ?_⟩
  · exact h u (infix_iff_mem_tails_inits.mpr ⟨t, ht, hut⟩) p
      (isFractionalPower_iff_hasBoundedPeriod.mpr hp)
  · obtain ⟨t, ht, hut⟩ := infix_iff_mem_tails_inits.mp hu
    exact h t ht u hut p (List.mem_range.mpr (Nat.lt_succ_of_le hp.le_length))
      (isFractionalPower_iff_hasBoundedPeriod.mp hp)

end ListBridges

end List

/-! ### 2. One-Sided and Bi-Infinite Power-Freeness and Bi-Infinite Quasiperiods -/

namespace InfiniteWord

section InfinitePowerFree

variable {α : Type*}

private lemma exists_infSlice_of_infix_infSlice {w : ℕ → α} {i n : ℕ} {v : List α}
    (hv : v <:+: infSlice w i n) : ∃ j : ℕ, v = infSlice w j v.length := by
  rcases hv with ⟨s, _, hst⟩
  have hlen : s.length + v.length ≤ n := by
    have := congrArg List.length hst
    simp only [List.length_append, length_infSlice] at this
    omega
  refine ⟨i + s.length, ?_⟩
  have heq : v = ((infSlice w i n).drop s.length).take v.length := by
    rw [← hst, List.append_assoc, List.drop_left, List.take_left]
  conv_lhs => rw [heq, infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)]

private lemma exists_biSlice_of_infix_biSlice {w : ℤ → α} {i : ℤ} {n : ℕ} {v : List α}
    (hv : v <:+: biSlice w i n) : ∃ j : ℤ, v = biSlice w j v.length := by
  rcases hv with ⟨s, _, hst⟩
  have hlen : s.length + v.length ≤ n := by
    have := congrArg List.length hst
    simp only [List.length_append, length_biSlice] at this
    omega
  refine ⟨i + (s.length : ℤ), ?_⟩
  have heq : v = ((biSlice w i n).drop s.length).take v.length := by
    rw [← hst, List.append_assoc, List.drop_left, List.take_left]
  conv_lhs => rw [heq, biSlice_drop, biSlice_take, Nat.min_eq_left (by omega)]

/-- A one-sided infinite word `w : ℕ → α` is `r`-power-free (`r : ℝ`) if every finite factor of
`w` is `r`-power-free (`List.IsPowerFreeWord r u`). -/
@[expose] def IsPowerFreeOneSided (r : ℝ) (w : ℕ → α) : Prop :=
  ∀ u ∈ oneSidedWordFactors w, List.IsPowerFreeWord r u

theorem isPowerFreeOneSided_def (r : ℝ) (w : ℕ → α) :
    IsPowerFreeOneSided r w = (∀ u ∈ oneSidedWordFactors w, List.IsPowerFreeWord r u) :=
  rfl

theorem isPowerFreeOneSided_iff {r : ℝ} {w : ℕ → α} :
    IsPowerFreeOneSided r w ↔ ∀ u ∈ oneSidedWordFactors w, List.IsPowerFreeWord r u :=
  Iff.rfl

/-- Monotonicity of `InfiniteWord.IsPowerFreeOneSided` in the exponent `r : ℝ`. -/
theorem IsPowerFreeOneSided.mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {w : ℕ → α}
    (hw : IsPowerFreeOneSided r₁ w) : IsPowerFreeOneSided r₂ w :=
  fun u hu ↦ (hw u hu).mono h

/-- No one-sided infinite word is `r`-power-free when `r ≤ 1` (every length-1 factor has
exponent `1 ≥ r`). -/
theorem not_isPowerFreeOneSided_of_le_one {r : ℝ} (hr : r ≤ 1) (w : ℕ → α) :
    ¬ IsPowerFreeOneSided r w := by
  intro hw
  have h1 : List.IsPowerFreeWord r [w 0] := hw [w 0] ⟨0, by simp⟩
  have hfrac : List.IsFractionalPower [w 0] 1 :=
    List.isFractionalPower_length (List.cons_ne_nil _ _)
  exact h1 [w 0] List.infix_rfl 1 hfrac (by simpa using hr)

/-- Indexwise characterization of `InfiniteWord.IsPowerFreeOneSided`. -/
theorem isPowerFreeOneSided_iff_forall {r : ℝ} {w : ℕ → α} :
    IsPowerFreeOneSided r w ↔
      ∀ (i p q : ℕ), 1 ≤ q → q ≤ p →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) < r := by
  constructor
  · intro hw i p q hq1 hqp hper
    have hbd : List.HasBoundedPeriod (infSlice w i p) q :=
      List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
        simp only [length_infSlice] at ht
        simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht⟩
    have hfrac := List.isFractionalPower_iff_hasBoundedPeriod.mpr hbd
    have hnp := hw (infSlice w i p) ⟨i, by simp⟩ (infSlice w i p) List.infix_rfl q hfrac
    simpa only [length_infSlice, not_le] using hnp
  · rintro h u ⟨i, hi⟩ v hv q hfrac
    rw [← hi] at hv
    obtain ⟨j, hj⟩ := exists_infSlice_of_infix_infSlice hv
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp (hj ▸ hfrac)
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_infSlice] at hqp hper
    have hlt := h j v.length q hq1 hqp fun t ht ↦ by
      simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht
    exact not_le_of_gt hlt

/-- Strict `q < p` indexwise characterization of `InfiniteWord.IsPowerFreeOneSided` for
`1 < r`. -/
theorem isPowerFreeOneSided_iff_forall_of_one_lt {r : ℝ} (hr : 1 < r) {w : ℕ → α} :
    IsPowerFreeOneSided r w ↔
      ∀ (i p q : ℕ), q < p → 1 ≤ q →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) < r := by
  rw [isPowerFreeOneSided_iff_forall]
  refine ⟨fun h i p q hqp hq1 hper ↦ h i p q hq1 hqp.le hper, fun h i p q hq1 hqp hper ↦ ?_⟩
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self hq0] using hr
  · exact h i p q hlt hq1 hper

/-- Slice non-existence characterization of `InfiniteWord.IsPowerFreeOneSided`. -/
theorem isPowerFreeOneSided_iff_not_exists_slice {r : ℝ} {w : ℕ → α} :
    IsPowerFreeOneSided r w ↔
      ¬ ∃ (i p q : ℕ), r ≤ (p : ℝ) / (q : ℝ) ∧ List.IsFractionalPower (infSlice w i p) q := by
  rw [isPowerFreeOneSided_iff_forall]
  constructor
  · rintro h ⟨i, p, q, hle, hfrac⟩
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp hfrac
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_infSlice] at hqp hper
    exact not_lt_of_ge hle (h i p q hq1 hqp fun t ht ↦ by
      simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht)
  · intro h i p q hq1 hqp hper
    by_contra! hle
    refine h ⟨i, p, q, hle, List.isFractionalPower_iff_hasBoundedPeriod.mpr ?_⟩
    exact List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
      simp only [length_infSlice] at ht
      simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht⟩

/-- A one-sided infinite word `w : ℕ → α` is `r⁺`-power-free (`r : ℝ`) if every finite factor of
`w` is `r⁺`-power-free (`List.IsStrictPowerFreeWord r u`). -/
@[expose] def IsPlusPowerFreeOneSided (r : ℝ) (w : ℕ → α) : Prop :=
  ∀ u ∈ oneSidedWordFactors w, List.IsStrictPowerFreeWord r u

theorem isPlusPowerFreeOneSided_def (r : ℝ) (w : ℕ → α) :
    IsPlusPowerFreeOneSided r w =
      (∀ u ∈ oneSidedWordFactors w, List.IsStrictPowerFreeWord r u) :=
  rfl

theorem isPlusPowerFreeOneSided_iff {r : ℝ} {w : ℕ → α} :
    IsPlusPowerFreeOneSided r w ↔
      ∀ u ∈ oneSidedWordFactors w, List.IsStrictPowerFreeWord r u :=
  Iff.rfl

/-- Monotonicity of `InfiniteWord.IsPlusPowerFreeOneSided` in the exponent `r : ℝ`. -/
theorem IsPlusPowerFreeOneSided.mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {w : ℕ → α}
    (hw : IsPlusPowerFreeOneSided r₁ w) : IsPlusPowerFreeOneSided r₂ w :=
  fun u hu ↦ (hw u hu).mono h

/-- Every `r`-power-free one-sided infinite word is `r⁺`-power-free. -/
theorem IsPowerFreeOneSided.isPlusPowerFreeOneSided {r : ℝ} {w : ℕ → α}
    (hw : IsPowerFreeOneSided r w) : IsPlusPowerFreeOneSided r w :=
  fun u hu ↦ (hw u hu).isStrictPowerFreeWord

/-- Any `r₁⁺`-power-free one-sided infinite word is `r₂`-power-free for `r₁ < r₂`. -/
theorem IsPlusPowerFreeOneSided.isPowerFreeOneSided_of_lt {r₁ r₂ : ℝ} (h : r₁ < r₂) {w : ℕ → α}
    (hw : IsPlusPowerFreeOneSided r₁ w) : IsPowerFreeOneSided r₂ w :=
  fun u hu ↦ (hw u hu).isPowerFreeWord_of_lt h

/-- No one-sided infinite word is `r⁺`-power-free when `r < 1`. -/
theorem not_isPlusPowerFreeOneSided_of_lt_one {r : ℝ} (hr : r < 1) (w : ℕ → α) :
    ¬ IsPlusPowerFreeOneSided r w := by
  intro hw
  have h1 : List.IsStrictPowerFreeWord r [w 0] := hw [w 0] ⟨0, by simp⟩
  have hfrac : List.IsFractionalPower [w 0] 1 :=
    List.isFractionalPower_length (List.cons_ne_nil _ _)
  exact h1 [w 0] List.infix_rfl 1 hfrac (by simpa using hr)

/-- Indexwise characterization of `InfiniteWord.IsPlusPowerFreeOneSided`. -/
theorem isPlusPowerFreeOneSided_iff_forall {r : ℝ} {w : ℕ → α} :
    IsPlusPowerFreeOneSided r w ↔
      ∀ (i p q : ℕ), 1 ≤ q → q ≤ p →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) ≤ r := by
  constructor
  · intro hw i p q hq1 hqp hper
    have hbd : List.HasBoundedPeriod (infSlice w i p) q :=
      List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
        simp only [length_infSlice] at ht
        simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht⟩
    have hfrac := List.isFractionalPower_iff_hasBoundedPeriod.mpr hbd
    have hnp := hw (infSlice w i p) ⟨i, by simp⟩ (infSlice w i p) List.infix_rfl q hfrac
    simpa only [length_infSlice, not_lt] using hnp
  · rintro h u ⟨i, hi⟩ v hv q hfrac
    rw [← hi] at hv
    obtain ⟨j, hj⟩ := exists_infSlice_of_infix_infSlice hv
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp (hj ▸ hfrac)
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_infSlice] at hqp hper
    have hle := h j v.length q hq1 hqp fun t ht ↦ by
      simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht
    exact not_lt_of_ge hle

/-- Strict `q < p` indexwise characterization of `InfiniteWord.IsPlusPowerFreeOneSided` for
`1 ≤ r`. -/
theorem isPlusPowerFreeOneSided_iff_forall_of_one_le {r : ℝ} (hr : 1 ≤ r) {w : ℕ → α} :
    IsPlusPowerFreeOneSided r w ↔
      ∀ (i p q : ℕ), q < p → 1 ≤ q →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) ≤ r := by
  rw [isPlusPowerFreeOneSided_iff_forall]
  refine ⟨fun h i p q hqp hq1 hper ↦ h i p q hq1 hqp.le hper, fun h i p q hq1 hqp hper ↦ ?_⟩
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self hq0] using hr
  · exact h i p q hlt hq1 hper

/-- Slice non-existence characterization of `InfiniteWord.IsPlusPowerFreeOneSided`. -/
theorem isPlusPowerFreeOneSided_iff_not_exists_slice {r : ℝ} {w : ℕ → α} :
    IsPlusPowerFreeOneSided r w ↔
      ¬ ∃ (i p q : ℕ), r < (p : ℝ) / (q : ℝ) ∧ List.IsFractionalPower (infSlice w i p) q := by
  rw [isPlusPowerFreeOneSided_iff_forall]
  constructor
  · rintro h ⟨i, p, q, hlt, hfrac⟩
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp hfrac
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_infSlice] at hqp hper
    exact not_le_of_gt hlt (h i p q hq1 hqp fun t ht ↦ by
      simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht)
  · intro h i p q hq1 hqp hper
    by_contra! hlt
    refine h ⟨i, p, q, hlt, List.isFractionalPower_iff_hasBoundedPeriod.mpr ?_⟩
    exact List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
      simp only [length_infSlice] at ht
      simpa only [getElem_infSlice, Nat.add_assoc] using hper t ht⟩

/-- A bi-infinite word `w : ℤ → α` is `r`-power-free (`r : ℝ`) if every finite factor of `w` is
`r`-power-free (`List.IsPowerFreeWord r u`). -/
@[expose] def IsPowerFreeBiInfinite (r : ℝ) (w : ℤ → α) : Prop :=
  ∀ u ∈ biLanguage w, List.IsPowerFreeWord r u

theorem isPowerFreeBiInfinite_def (r : ℝ) (w : ℤ → α) :
    IsPowerFreeBiInfinite r w = (∀ u ∈ biLanguage w, List.IsPowerFreeWord r u) :=
  rfl

theorem isPowerFreeBiInfinite_iff {r : ℝ} {w : ℤ → α} :
    IsPowerFreeBiInfinite r w ↔ ∀ u ∈ biLanguage w, List.IsPowerFreeWord r u :=
  Iff.rfl

/-- Monotonicity of `InfiniteWord.IsPowerFreeBiInfinite` in the exponent `r : ℝ`. -/
theorem IsPowerFreeBiInfinite.mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {w : ℤ → α}
    (hw : IsPowerFreeBiInfinite r₁ w) : IsPowerFreeBiInfinite r₂ w :=
  fun u hu ↦ (hw u hu).mono h

/-- No bi-infinite word is `r`-power-free when `r ≤ 1`. -/
theorem not_isPowerFreeBiInfinite_of_le_one {r : ℝ} (hr : r ≤ 1) (w : ℤ → α) :
    ¬ IsPowerFreeBiInfinite r w := by
  intro hw
  have h1 : List.IsPowerFreeWord r [w 0] := hw [w 0] ⟨0, by simp⟩
  have hfrac : List.IsFractionalPower [w 0] 1 :=
    List.isFractionalPower_length (List.cons_ne_nil _ _)
  exact h1 [w 0] List.infix_rfl 1 hfrac (by simpa using hr)

/-- Indexwise characterization of `InfiniteWord.IsPowerFreeBiInfinite`. -/
theorem isPowerFreeBiInfinite_iff_forall {r : ℝ} {w : ℤ → α} :
    IsPowerFreeBiInfinite r w ↔
      ∀ (i : ℤ) (p q : ℕ), 1 ≤ q → q ≤ p →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) < r := by
  constructor
  · intro hw i p q hq1 hqp hper
    have hbd : List.HasBoundedPeriod (biSlice w i p) q :=
      List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
        simp only [length_biSlice] at ht
        rw [getElem_biSlice, getElem_biSlice]
        simpa only [Nat.cast_add, add_assoc] using hper t ht⟩
    have hfrac := List.isFractionalPower_iff_hasBoundedPeriod.mpr hbd
    have hnp := hw (biSlice w i p) ⟨i, by simp⟩ (biSlice w i p) List.infix_rfl q hfrac
    simpa only [length_biSlice, not_le] using hnp
  · rintro h u ⟨i, hi⟩ v hv q hfrac
    rw [← hi] at hv
    obtain ⟨j, hj⟩ := exists_biSlice_of_infix_biSlice hv
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp (hj ▸ hfrac)
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_biSlice] at hqp hper
    have hlt := h j v.length q hq1 hqp fun t ht ↦ by
      have h1 := hper t ht
      rw [getElem_biSlice, getElem_biSlice] at h1
      simpa only [Nat.cast_add, add_assoc] using h1
    exact not_le_of_gt hlt

/-- Strict `q < p` indexwise characterization of `InfiniteWord.IsPowerFreeBiInfinite` for
`1 < r`. -/
theorem isPowerFreeBiInfinite_iff_forall_of_one_lt {r : ℝ} (hr : 1 < r) {w : ℤ → α} :
    IsPowerFreeBiInfinite r w ↔
      ∀ (i : ℤ) (p q : ℕ), q < p → 1 ≤ q →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) < r := by
  rw [isPowerFreeBiInfinite_iff_forall]
  refine ⟨fun h i p q hqp hq1 hper ↦ h i p q hq1 hqp.le hper, fun h i p q hq1 hqp hper ↦ ?_⟩
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self hq0] using hr
  · exact h i p q hlt hq1 hper

/-- Slice non-existence characterization of `InfiniteWord.IsPowerFreeBiInfinite`. -/
theorem isPowerFreeBiInfinite_iff_not_exists_slice {r : ℝ} {w : ℤ → α} :
    IsPowerFreeBiInfinite r w ↔
      ¬ ∃ (i : ℤ) (p q : ℕ),
        r ≤ (p : ℝ) / (q : ℝ) ∧ List.IsFractionalPower (biSlice w i p) q := by
  rw [isPowerFreeBiInfinite_iff_forall]
  constructor
  · rintro h ⟨i, p, q, hle, hfrac⟩
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp hfrac
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_biSlice] at hqp hper
    exact not_lt_of_ge hle (h i p q hq1 hqp fun t ht ↦ by
      have h1 := hper t ht
      rw [getElem_biSlice, getElem_biSlice] at h1
      simpa only [Nat.cast_add, add_assoc] using h1)
  · intro h i p q hq1 hqp hper
    by_contra! hle
    refine h ⟨i, p, q, hle, List.isFractionalPower_iff_hasBoundedPeriod.mpr ?_⟩
    exact List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
      simp only [length_biSlice] at ht
      rw [getElem_biSlice, getElem_biSlice]
      simpa only [Nat.cast_add, add_assoc] using hper t ht⟩

/-- A bi-infinite word `w : ℤ → α` is `r⁺`-power-free (`r : ℝ`) if every finite factor of `w` is
`r⁺`-power-free (`List.IsStrictPowerFreeWord r u`). -/
@[expose] def IsPlusPowerFreeBiInfinite (r : ℝ) (w : ℤ → α) : Prop :=
  ∀ u ∈ biLanguage w, List.IsStrictPowerFreeWord r u

theorem isPlusPowerFreeBiInfinite_def (r : ℝ) (w : ℤ → α) :
    IsPlusPowerFreeBiInfinite r w = (∀ u ∈ biLanguage w, List.IsStrictPowerFreeWord r u) :=
  rfl

theorem isPlusPowerFreeBiInfinite_iff {r : ℝ} {w : ℤ → α} :
    IsPlusPowerFreeBiInfinite r w ↔ ∀ u ∈ biLanguage w, List.IsStrictPowerFreeWord r u :=
  Iff.rfl

/-- Monotonicity of `InfiniteWord.IsPlusPowerFreeBiInfinite` in the exponent `r : ℝ`. -/
theorem IsPlusPowerFreeBiInfinite.mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {w : ℤ → α}
    (hw : IsPlusPowerFreeBiInfinite r₁ w) : IsPlusPowerFreeBiInfinite r₂ w :=
  fun u hu ↦ (hw u hu).mono h

/-- Every `r`-power-free bi-infinite word is `r⁺`-power-free. -/
theorem IsPowerFreeBiInfinite.isPlusPowerFreeBiInfinite {r : ℝ} {w : ℤ → α}
    (hw : IsPowerFreeBiInfinite r w) : IsPlusPowerFreeBiInfinite r w :=
  fun u hu ↦ (hw u hu).isStrictPowerFreeWord

/-- Any `r₁⁺`-power-free bi-infinite word is `r₂`-power-free for `r₁ < r₂`. -/
theorem IsPlusPowerFreeBiInfinite.isPowerFreeBiInfinite_of_lt {r₁ r₂ : ℝ} (h : r₁ < r₂)
    {w : ℤ → α} (hw : IsPlusPowerFreeBiInfinite r₁ w) : IsPowerFreeBiInfinite r₂ w :=
  fun u hu ↦ (hw u hu).isPowerFreeWord_of_lt h

/-- No bi-infinite word is `r⁺`-power-free when `r < 1`. -/
theorem not_isPlusPowerFreeBiInfinite_of_lt_one {r : ℝ} (hr : r < 1) (w : ℤ → α) :
    ¬ IsPlusPowerFreeBiInfinite r w := by
  intro hw
  have h1 : List.IsStrictPowerFreeWord r [w 0] := hw [w 0] ⟨0, by simp⟩
  have hfrac : List.IsFractionalPower [w 0] 1 :=
    List.isFractionalPower_length (List.cons_ne_nil _ _)
  exact h1 [w 0] List.infix_rfl 1 hfrac (by simpa using hr)

/-- Indexwise characterization of `InfiniteWord.IsPlusPowerFreeBiInfinite`. -/
theorem isPlusPowerFreeBiInfinite_iff_forall {r : ℝ} {w : ℤ → α} :
    IsPlusPowerFreeBiInfinite r w ↔
      ∀ (i : ℤ) (p q : ℕ), 1 ≤ q → q ≤ p →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) ≤ r := by
  constructor
  · intro hw i p q hq1 hqp hper
    have hbd : List.HasBoundedPeriod (biSlice w i p) q :=
      List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
        simp only [length_biSlice] at ht
        rw [getElem_biSlice, getElem_biSlice]
        simpa only [Nat.cast_add, add_assoc] using hper t ht⟩
    have hfrac := List.isFractionalPower_iff_hasBoundedPeriod.mpr hbd
    have hnp := hw (biSlice w i p) ⟨i, by simp⟩ (biSlice w i p) List.infix_rfl q hfrac
    simpa only [length_biSlice, not_lt] using hnp
  · rintro h u ⟨i, hi⟩ v hv q hfrac
    rw [← hi] at hv
    obtain ⟨j, hj⟩ := exists_biSlice_of_infix_biSlice hv
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp (hj ▸ hfrac)
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_biSlice] at hqp hper
    have hle := h j v.length q hq1 hqp fun t ht ↦ by
      have h1 := hper t ht
      rw [getElem_biSlice, getElem_biSlice] at h1
      simpa only [Nat.cast_add, add_assoc] using h1
    exact not_lt_of_ge hle

/-- Strict `q < p` indexwise characterization of `InfiniteWord.IsPlusPowerFreeBiInfinite` for
`1 ≤ r`. -/
theorem isPlusPowerFreeBiInfinite_iff_forall_of_one_le {r : ℝ} (hr : 1 ≤ r) {w : ℤ → α} :
    IsPlusPowerFreeBiInfinite r w ↔
      ∀ (i : ℤ) (p q : ℕ), q < p → 1 ≤ q →
        (∀ t : ℕ, t + q < p → w (i + t) = w (i + t + q)) → (p : ℝ) / (q : ℝ) ≤ r := by
  rw [isPlusPowerFreeBiInfinite_iff_forall]
  refine ⟨fun h i p q hqp hq1 hper ↦ h i p q hq1 hqp.le hper, fun h i p q hq1 hqp hper ↦ ?_⟩
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self hq0] using hr
  · exact h i p q hlt hq1 hper

/-- Slice non-existence characterization of `InfiniteWord.IsPlusPowerFreeBiInfinite`. -/
theorem isPlusPowerFreeBiInfinite_iff_not_exists_slice {r : ℝ} {w : ℤ → α} :
    IsPlusPowerFreeBiInfinite r w ↔
      ¬ ∃ (i : ℤ) (p q : ℕ),
        r < (p : ℝ) / (q : ℝ) ∧ List.IsFractionalPower (biSlice w i p) q := by
  rw [isPlusPowerFreeBiInfinite_iff_forall]
  constructor
  · rintro h ⟨i, p, q, hlt, hfrac⟩
    have hbd := List.isFractionalPower_iff_hasBoundedPeriod.mp hfrac
    rcases List.hasBoundedPeriod_iff_getElem.mp hbd with ⟨hq1, hqp, hper⟩
    simp only [length_biSlice] at hqp hper
    exact not_le_of_gt hlt (h i p q hq1 hqp fun t ht ↦ by
      have h1 := hper t ht
      rw [getElem_biSlice, getElem_biSlice] at h1
      simpa only [Nat.cast_add, add_assoc] using h1)
  · intro h i p q hq1 hqp hper
    by_contra! hlt
    refine h ⟨i, p, q, hlt, List.isFractionalPower_iff_hasBoundedPeriod.mpr ?_⟩
    exact List.hasBoundedPeriod_iff_getElem.mpr ⟨hq1, by simp [hqp], fun t ht ↦ by
      simp only [length_biSlice] at ht
      rw [getElem_biSlice, getElem_biSlice]
      simpa only [Nat.cast_add, add_assoc] using hper t ht⟩

/-- A bi-infinite word `w : ℤ → α` is `2⁺`-power-free if and only if it contains no overlaps
`a x a x a` (`1 ≤ n`, `∀ t ≤ n, w (i + t) = w (i + t + n)`). -/
theorem isPlusPowerFreeBiInfinite_two_iff_no_overlaps {w : ℤ → α} :
    IsPlusPowerFreeBiInfinite 2 w ↔
      ∀ (i : ℤ) (n : ℕ), 1 ≤ n → ¬ (∀ t ≤ n, w (i + t) = w (i + t + n)) := by
  rw [isPlusPowerFreeBiInfinite_iff_forall_of_one_le (by norm_num)]
  constructor
  · intro hw i n hn hover
    have hle := hw i (2 * n + 1) n (by omega) hn (fun t ht ↦ hover t (by omega))
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hnpos] at hle
    push_cast at hle
    linarith
  · intro hno i p q hqp hq1 hper
    by_contra! hgt
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    rw [lt_div_iff₀ hqpos] at hgt
    have h2qp : 2 * q + 1 ≤ p := by
      have hlt_nat : 2 * q < p := by exact_mod_cast (by linarith : (2 : ℝ) * (q : ℝ) < (p : ℝ))
      omega
    exact hno i q hq1 (fun t ht ↦ hper t (by omega))

/-- A bi-infinite word `w : ℤ → α` is `2⁺`-power-free if and only if every finite factor of `w` is
overlap-free (`List.IsOverlapFreeWord`). -/
theorem isPlusPowerFreeBiInfinite_two_iff_isOverlapFreeWord {w : ℤ → α} :
    IsPlusPowerFreeBiInfinite 2 w ↔ ∀ u ∈ biLanguage w, List.IsOverlapFreeWord u := by
  simp only [isPlusPowerFreeBiInfinite_iff, List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord]

/-- A bi-infinite word `w : ℤ → α` is squarefree if every finite factor of `w` is squarefree. -/
@[expose] def IsSquarefreeBiInfinite (w : ℤ → α) : Prop :=
  ∀ u ∈ biLanguage w, List.IsSquarefreeWord u

theorem isSquarefreeBiInfinite_def (w : ℤ → α) :
    IsSquarefreeBiInfinite w = (∀ u ∈ biLanguage w, List.IsSquarefreeWord u) :=
  rfl

theorem isSquarefreeBiInfinite_iff {w : ℤ → α} :
    IsSquarefreeBiInfinite w ↔ ∀ u ∈ biLanguage w, List.IsSquarefreeWord u :=
  Iff.rfl

/-- A bi-infinite word `w` is `2`-power-free if and only if `w` is squarefree. -/
theorem isPowerFreeBiInfinite_two_iff_isSquarefreeBiInfinite {w : ℤ → α} :
    IsPowerFreeBiInfinite 2 w ↔ IsSquarefreeBiInfinite w := by
  simp only [isPowerFreeBiInfinite_iff, isSquarefreeBiInfinite_iff,
    List.isPowerFreeWord_two_iff_isSquarefreeWord]

/-- Indexwise characterization of `InfiniteWord.IsSquarefreeBiInfinite`. -/
theorem isSquarefreeBiInfinite_iff_forall {w : ℤ → α} :
    IsSquarefreeBiInfinite w ↔
      ∀ (i : ℤ) (n : ℕ), 1 ≤ n → ¬ (∀ t < n, w (i + t) = w (i + t + n)) := by
  constructor
  · intro hw i n hn hsq
    have hslice_eq : biSlice w i n = biSlice w (i + (n : ℤ)) n := by
      refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
      simp only [length_biSlice] at ht
      rw [getElem_biSlice, getElem_biSlice, add_assoc, add_comm (n : ℤ) (t : ℤ), ← add_assoc]
      exact hsq t ht
    have h2n : biSlice w i (2 * n) = biSlice w i n ++ biSlice w i n := by
      rw [show 2 * n = n + n by omega, biSlice_add, ← hslice_eq]
    refine hw (biSlice w i (2 * n)) ⟨i, by simp⟩ (biSlice w i (2 * n)) List.infix_rfl
      ⟨biSlice w i n, List.ne_nil_of_length_pos (by simp; omega), h2n⟩
  · rintro hno u ⟨i, hi⟩ v hv ⟨x, hx, rfl⟩
    rw [← hi] at hv
    obtain ⟨j, hj⟩ := exists_biSlice_of_infix_biSlice hv
    set n := x.length
    have hn : 1 ≤ n := List.length_pos_of_ne_nil hx
    have hlen_xx : (x ++ x).length = n + n := by rw [List.length_append]
    rw [hlen_xx] at hj
    have hj' : x ++ x = biSlice w j n ++ biSlice w (j + (n : ℤ)) n := by
      rw [← biSlice_add, hj]
    obtain ⟨hx1, hx2⟩ := List.append_inj hj' (by simp [n])
    refine hno j n hn fun t ht ↦ ?_
    have hget := congrArg (fun l : List α ↦ l[t]?) (hx1.symm.trans hx2)
    have ht1 : t < (biSlice w j n).length := by simp [ht]
    have ht2 : t < (biSlice w (j + (n : ℤ)) n).length := by simp [ht]
    rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2, Option.some.injEq,
      getElem_biSlice, getElem_biSlice, add_assoc, add_comm (n : ℤ) (t : ℤ), ← add_assoc] at hget
    exact hget

/-- A nonempty finite word `u : List α` is a weak quasiperiod of a bi-infinite word `w : ℤ → α`
if every integer coordinate `i : ℤ` is covered by an occurrence `biSlice w j u.length = u`
with `j ≤ i < j + u.length`. -/
@[expose] def IsBiQuasiperiod (u : List α) (w : ℤ → α) : Prop :=
  u ≠ [] ∧ ∀ i : ℤ, ∃ j : ℤ, j ≤ i ∧ i < j + (u.length : ℤ) ∧ biSlice w j u.length = u

theorem isBiQuasiperiod_def (u : List α) (w : ℤ → α) :
    IsBiQuasiperiod u w =
      (u ≠ [] ∧ ∀ i : ℤ, ∃ j : ℤ, j ≤ i ∧ i < j + (u.length : ℤ) ∧ biSlice w j u.length = u) :=
  rfl

theorem isBiQuasiperiod_iff {u : List α} {w : ℤ → α} :
    IsBiQuasiperiod u w ↔
      u ≠ [] ∧ ∀ i : ℤ, ∃ j : ℤ, j ≤ i ∧ i < j + (u.length : ℤ) ∧ biSlice w j u.length = u :=
  Iff.rfl

/-- Every weak quasiperiod of `w` is a factor in `biLanguage w`. -/
theorem IsBiQuasiperiod.mem_biLanguage {u : List α} {w : ℤ → α} (hu : IsBiQuasiperiod u w) :
    u ∈ biLanguage w := by
  obtain ⟨j, _, _, hj⟩ := hu.2 0
  exact ⟨j, hj⟩

/-- Bounded-gap occurrence characterization of weak quasiperiods for bi-infinite words:
for `0 < u.length`, `u` is a weak quasiperiod of `w` iff `u` occurs at least once in `w` and
every occurrence at `j` admits both a successor occurrence `j' ∈ (j, j + |u|]` and a predecessor
occurrence `j' ∈ [j - |u|, j)`. -/
theorem isBiQuasiperiod_iff_bounded_gaps {u : List α} (hu : 0 < u.length) (w : ℤ → α) :
    IsBiQuasiperiod u w ↔
      (∃ j0 : ℤ, biSlice w j0 u.length = u) ∧
        (∀ j : ℤ, biSlice w j u.length = u →
          (∃ j' : ℤ, j < j' ∧ j' ≤ j + (u.length : ℤ) ∧ biSlice w j' u.length = u) ∧
          (∃ j' : ℤ, j - (u.length : ℤ) ≤ j' ∧ j' < j ∧ biSlice w j' u.length = u)) := by
  set L : ℤ := (u.length : ℤ)
  have hL : 0 < L := Int.natCast_pos.mpr hu
  constructor
  · rintro ⟨_, hcov⟩
    refine ⟨?_, fun j hj ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨j0, _, _, hj0⟩ := hcov 0; exact ⟨j0, hj0⟩
    · obtain ⟨j', hj'1, hj'2, hj'⟩ := hcov (j + L)
      exact ⟨j', by omega, hj'1, hj'⟩
    · obtain ⟨j', hj'1, hj'2, hj'⟩ := hcov (j - 1)
      exact ⟨j', by omega, by omega, hj'⟩
  · rintro ⟨⟨j0, hj0⟩, hgaps⟩
    refine ⟨List.ne_nil_of_length_pos hu, fun i ↦ ?_⟩
    have hfwd : ∀ (d : ℕ) (j : ℤ), j ≤ i → (i - j).toNat ≤ d → biSlice w j u.length = u →
        ∃ j' : ℤ, j' ≤ i ∧ i < j' + L ∧ biSlice w j' u.length = u := by
      intro d
      induction d with
      | zero =>
        intro j hji hd hj
        have hij : i = j := by omega
        subst hij
        exact ⟨i, le_rfl, by omega, hj⟩
      | succ d ih =>
        intro j hji hd hj
        by_cases hilt : i < j + L
        · exact ⟨j, hji, hilt, hj⟩
        · obtain ⟨j1, hj1_gt, hj1_le, hj1⟩ := (hgaps j hj).1
          exact ih j1 (by omega) (by omega) hj1
    have hbwd : ∀ (d : ℕ) (j : ℤ), i < j → (j - i).toNat ≤ d → biSlice w j u.length = u →
        ∃ j' : ℤ, j' ≤ i ∧ i < j' + L ∧ biSlice w j' u.length = u := by
      intro d
      induction d with
      | zero =>
        intro j hij hd
        omega
      | succ d ih =>
        intro j hij hd hj
        obtain ⟨j1, hj1_ge, hj1_lt, hj1⟩ := (hgaps j hj).2
        by_cases hj1_le : j1 ≤ i
        · exact ⟨j1, hj1_le, by omega, hj1⟩
        · exact ih j1 (by omega) (by omega) hj1
    rcases le_or_gt j0 i with hle | hlt
    · exact hfwd (i - j0).toNat j0 hle le_rfl hj0
    · exact hbwd (j0 - i).toNat j0 hlt le_rfl hj0

end InfinitePowerFree

/-! ### 3. Bi-Infinite Uniform Morphisms, Block Slicing, and Letter Frequencies -/

section UniformMorphism

variable {α β : Type*}

/-- Application of an `L`-uniform morphism `σ : α → Fin L → β` (`[NeZero L]`) to a bi-infinite
word `w : ℤ → α`, mapping `n = q * L + r` (`0 ≤ r < L`) to `σ (w q) r`. -/
@[expose] def applyUniformMorph {L : ℕ} [NeZero L] (σ : α → Fin L → β) (w : ℤ → α) (n : ℤ) :
    β :=
  σ (w (n / (L : ℤ))) ⟨(n % (L : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg n (Int.natCast_ne_zero.mpr (NeZero.ne L)))).mpr
      (Int.emod_lt_of_pos n (Int.natCast_pos.mpr (NeZero.pos L)))⟩

theorem applyUniformMorph_def {L : ℕ} [NeZero L] (σ : α → Fin L → β) (w : ℤ → α) (n : ℤ) :
    applyUniformMorph σ w n =
      σ (w (n / (L : ℤ))) ⟨(n % (L : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg n (Int.natCast_ne_zero.mpr (NeZero.ne L)))).mpr
          (Int.emod_lt_of_pos n (Int.natCast_pos.mpr (NeZero.pos L)))⟩ :=
  rfl

/-- Evaluation of `applyUniformMorph` on block-aligned indices `q * L + r` with `r < L`. -/
@[simp] theorem applyUniformMorph_mul_add {L : ℕ} [NeZero L] (σ : α → Fin L → β) (w : ℤ → α)
    (q : ℤ) (r : ℕ) (hr : r < L) :
    applyUniformMorph σ w (q * L + r) = σ (w q) ⟨r, hr⟩ := by
  have hL : 0 < L := NeZero.pos L
  have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  have hrL : (r : ℤ) < (L : ℤ) := Int.ofNat_lt.mpr hr
  have hdiv : (q * (L : ℤ) + (r : ℤ)) / (L : ℤ) = q := by
    rw [Int.add_ediv_of_dvd_left (dvd_mul_left (L : ℤ) q),
      Int.mul_ediv_cancel q hLpos.ne', Int.ediv_eq_zero_of_lt hr0 hrL, add_zero]
  have hmod : (q * (L : ℤ) + (r : ℤ)) % (L : ℤ) = (r : ℤ) := by
    rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
      Int.emod_eq_of_lt hr0 hrL]
  simp only [applyUniformMorph_def, hdiv, hmod, Int.toNat_natCast]

/-- Euclidean decomposition `i = k * L + r` (`r < L`) for an integer coordinate `i : ℤ` relative
to a nonzero block length `L`. -/
theorem exists_mul_add_of_pos (L : ℕ) [NeZero L] (i : ℤ) :
    ∃ (k : ℤ) (r : ℕ), r < L ∧ i = k * L + r := by
  have hL : 0 < L := NeZero.pos L
  have hne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hL.ne'
  have hpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  refine ⟨i / L, (i % L).toNat,
    (Int.toNat_lt (Int.emod_nonneg i hne)).mpr (Int.emod_lt_of_pos i hpos), ?_⟩
  have h1 := Int.mul_ediv_add_emod i L
  have h2 : ((i % L).toNat : ℤ) = i % L := Int.toNat_of_nonneg (Int.emod_nonneg i hne)
  rw [← h2, mul_comm (L : ℤ)] at h1
  exact h1.symm

/-- Single-block slice of `applyUniformMorph σ w` starting at `k * L`. -/
theorem biSlice_applyUniformMorph_one {L : ℕ} [NeZero L]
    (σ : α → Fin L → β) (w : ℤ → α) (k : ℤ) :
    biSlice (applyUniformMorph σ w) (k * L) L = List.ofFn (σ (w k)) := by
  refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
  simp only [length_biSlice] at hj1
  rw [getElem_biSlice, List.getElem_ofFn]
  exact applyUniformMorph_mul_add σ w k j hj1

/-- General `m`-block slice of `applyUniformMorph σ w` starting at `k * L`. -/
theorem biSlice_applyUniformMorph_mul {L : ℕ} [NeZero L]
    (σ : α → Fin L → β) (w : ℤ → α) (k : ℤ) :
    ∀ m : ℕ,
      biSlice (applyUniformMorph σ w) (k * L) (m * L) =
        (List.ofFn fun j : Fin m ↦ List.ofFn (σ (w (k + j)))).flatten
  | 0 => by simp
  | m + 1 => by
    have hsucc : (m + 1) * L = m * L + L := Nat.succ_mul m L
    have hk : k * (L : ℤ) + ((m * L : ℕ) : ℤ) = (k + (m : ℤ)) * (L : ℤ) := by
      push_cast; ring
    rw [hsucc, biSlice_add, hk, biSlice_applyUniformMorph_mul σ w k m,
      biSlice_applyUniformMorph_one, List.ofFn_succ', List.concat_eq_append,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl

private lemma count_ofFn_eq_card_filter {β : Type*} [DecidableEq β] :
    ∀ (L : ℕ) (f : Fin L → β) (b : β),
      (List.ofFn f).count b =
        ((Finset.range L).filter (fun r : ℕ ↦ ∃ hr : r < L, f ⟨r, hr⟩ = b)).card
  | 0, f, b => by simp
  | L + 1, f, b => by
    have hrange : Finset.range (L + 1) = insert L (Finset.range L) := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_range]
      omega
    rw [List.ofFn_succ', List.concat_eq_append, List.count_append, List.count_singleton,
      count_ofFn_eq_card_filter L (fun i : Fin L ↦ f i.castSucc) b,
      hrange, Finset.filter_insert]
    have hcongr :
        (Finset.range L).filter (fun r : ℕ ↦ ∃ hr : r < L + 1, f ⟨r, hr⟩ = b) =
          (Finset.range L).filter
            (fun r : ℕ ↦ ∃ hr : r < L, f ⟨r, Nat.lt_succ_of_lt hr⟩ = b) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hr, _, hfr⟩ ↦ ⟨hr, hr, hfr⟩, fun ⟨hr, _, hfr⟩ ↦ ⟨hr, Nat.lt_succ_of_lt hr, hfr⟩⟩
    rw [hcongr]
    by_cases hlast : f (Fin.last L) = b
    · have hex : ∃ hr : L < L + 1, f ⟨L, hr⟩ = b := ⟨Nat.lt_succ_self L, hlast⟩
      simp only [hex, ↓reduceIte, hlast, beq_self_eq_true]
      rw [Finset.card_insert_of_notMem (by simp)]
      rfl
    · have hnex : ¬ ∃ hr : L < L + 1, f ⟨L, hr⟩ = b := fun ⟨_, h⟩ ↦ hlast h
      have hbeq : (f (Fin.last L) == b) = false := beq_false_of_ne hlast
      simp only [hnex, ↓reduceIte, hbeq, Bool.false_eq_true, add_zero]
      rfl

/-- **Uniform tile letter-count density theorem**: if every image block `σ a` of an `L`-uniform
morphism `σ : α → Fin L → β` (`[NeZero L]`) contains a fixed letter `b : β` exactly `c` times,
then the empirical frequency of `b` in `applyUniformMorph σ w` converges to `(c : ℝ) / (L : ℝ)`. -/
theorem tendsto_letterFreq_applyUniformMorph [DecidableEq β]
    {L : ℕ} [NeZero L] (σ : α → Fin L → β) (w : ℤ → α) (b : β) (c : ℕ)
    (hcount : ∀ a : α, (List.ofFn (σ a)).count b = c) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter (fun i : ℕ ↦ applyUniformMorph σ w i = b)).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds ((c : ℝ) / (L : ℝ))) := by
  have hL : 0 < L := NeZero.pos L
  set W := applyUniformMorph σ w
  have hc_le : c ≤ L := by
    have h0 := hcount (w 0)
    have hlen := List.count_le_length (a := b) (l := List.ofFn (σ (w 0)))
    rw [List.length_ofFn] at hlen
    omega
  have hblock : ∀ q : ℕ,
      ((Finset.Ico (q * L) ((q + 1) * L)).filter (fun i : ℕ ↦ W i = b)).card = c := by
    intro q
    set M := q * L
    have hM_succ : (q + 1) * L = M + L := Nat.succ_mul q L
    have hbij :
        ((Finset.Ico M (M + L)).filter (fun i : ℕ ↦ W i = b)).card =
          ((Finset.range L).filter
            (fun r : ℕ ↦ ∃ hr : r < L, σ (w (q : ℤ)) ⟨r, hr⟩ = b)).card := by
      refine Finset.card_bij (fun i _ ↦ i - M)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun r hr ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        have hr_lt : i - M < L := by omega
        refine ⟨Finset.mem_range.mpr hr_lt, hr_lt, ?_⟩
        have hsub : ((i - M : ℕ) : ℤ) = (i : ℤ) - (M : ℤ) := Int.ofNat_sub hi.1.1
        have hi_eq : (i : ℤ) = (q : ℤ) * (L : ℤ) + ((i - M : ℕ) : ℤ) := by
          rw [hsub]
          simp only [M, Nat.cast_mul]
          ring
        simpa only [W, hi_eq, applyUniformMorph_mul_add σ w (q : ℤ) (i - M) hr_lt] using hi.2
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
        omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hr
        rcases hr with ⟨hr_lt, _, hfr⟩
        refine ⟨M + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
          by omega⟩
        have hi_eq : ((M + r : ℕ) : ℤ) = (q : ℤ) * (L : ℤ) + (r : ℤ) := by
          simp only [M, Nat.cast_add, Nat.cast_mul]
        simpa only [W, hi_eq, applyUniformMorph_mul_add σ w (q : ℤ) r hr_lt] using hfr
    rw [hM_succ, hbij, ← count_ofFn_eq_card_filter L (σ (w (q : ℤ))) b, hcount (w (q : ℤ))]
  have hmult : ∀ Q : ℕ,
      ((Finset.range (Q * L)).filter (fun i : ℕ ↦ W i = b)).card = Q * c := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      have hunion : Finset.range ((Q + 1) * L) =
          Finset.range (Q * L) ∪ Finset.Ico (Q * L) ((Q + 1) * L) := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
          (Nat.mul_le_mul_right L (Nat.le_succ Q))).symm
      have hdisj : Disjoint
          ((Finset.range (Q * L)).filter (fun i : ℕ ↦ W i = b))
          ((Finset.Ico (Q * L) ((Q + 1) * L)).filter (fun i : ℕ ↦ W i = b)) :=
        Finset.disjoint_filter_filter
          (by rw [← Nat.Ico_zero_eq_range]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblock Q,
        Nat.succ_mul]
  have hbounds : ∀ N : ℕ,
      (N / L) * c ≤ ((Finset.range N).filter (fun i : ℕ ↦ W i = b)).card ∧
        ((Finset.range N).filter (fun i : ℕ ↦ W i = b)).card ≤ (N / L) * c + N % L := by
    intro N
    set Q := N / L
    set M := Q * L
    set R := N % L
    have hQR : M + R = N := by
      dsimp only [M]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod N L
    have hunion : Finset.range N = Finset.range M ∪ Finset.Ico M N := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)).symm
    have hdisj : Disjoint
        ((Finset.range M).filter (fun i : ℕ ↦ W i = b))
        ((Finset.Ico M N).filter (fun i : ℕ ↦ W i = b)) :=
      Finset.disjoint_filter_filter
        (by rw [← Nat.Ico_zero_eq_range]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hmult Q]
    have hrem_le : ((Finset.Ico M N).filter (fun i : ℕ ↦ W i = b)).card ≤ R := by
      calc ((Finset.Ico M N).filter (fun i : ℕ ↦ W i = b)).card
          ≤ (Finset.Ico M N).card := Finset.card_filter_le _ _
        _ = N - M := Nat.card_Ico _ _
        _ = R := by omega
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hrem_le _⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h_err_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ (L : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_lo_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ (c : ℝ) / (L : ℝ) - (L : ℝ) / (N : ℝ))
        Filter.atTop (nhds ((c : ℝ) / (L : ℝ))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h_err_tendsto
  have h_hi_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ (c : ℝ) / (L : ℝ) + (L : ℝ) / (N : ℝ))
        Filter.atTop (nhds ((c : ℝ) / (L : ℝ))) := by
    simpa only [add_zero] using tendsto_const_nhds.add h_err_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_tendsto h_hi_tendsto
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rcases hbounds N with ⟨hlo, _⟩
    have hQR : (N / L) * L + N % L = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N L
    have hRlt : N % L < L := Nat.mod_lt N hL
    have hc_le_R : (c : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hc_le
    have hR_le_R : ((N % L : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hRlt.le
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hR_nn : (0 : ℝ) ≤ ((N % L : ℕ) : ℝ) := Nat.cast_nonneg _
    have hN_eq : (N : ℝ) = ((N / L : ℕ) : ℝ) * (L : ℝ) + ((N % L : ℕ) : ℝ) := by
      exact_mod_cast hQR.symm
    have hlo_R : ((N / L : ℕ) : ℝ) * (c : ℝ) ≤
        (((Finset.range N).filter (fun i : ℕ ↦ W i = b)).card : ℝ) := by
      exact_mod_cast hlo
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hLpos hNpos]
    nlinarith
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rcases hbounds N with ⟨_, hhi⟩
    have hQR : (N / L) * L + N % L = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N L
    have hRlt : N % L < L := Nat.mod_lt N hL
    have hR_le_R : ((N % L : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hRlt.le
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hR_nn : (0 : ℝ) ≤ ((N % L : ℕ) : ℝ) := Nat.cast_nonneg _
    have hN_eq : (N : ℝ) = ((N / L : ℕ) : ℝ) * (L : ℝ) + ((N % L : ℕ) : ℝ) := by
      exact_mod_cast hQR.symm
    have hhi_R : (((Finset.range N).filter (fun i : ℕ ↦ W i = b)).card : ℝ) ≤
        ((N / L : ℕ) : ℝ) * (c : ℝ) + ((N % L : ℕ) : ℝ) := by
      exact_mod_cast hhi
    rw [div_le_iff₀ hNpos]
    have hmul : ((c : ℝ) / (L : ℝ) + (L : ℝ) / (N : ℝ)) * (N : ℝ) =
        ((c : ℝ) * (N : ℝ)) / (L : ℝ) + (L : ℝ) := by
      rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hNpos.ne']
    rw [hmul]
    refine le_of_mul_le_mul_right ?_ hLpos
    have hmul2 : ((c : ℝ) * (N : ℝ) / (L : ℝ) + (L : ℝ)) * (L : ℝ) =
        (c : ℝ) * (N : ℝ) + (L : ℝ) * (L : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hLpos.ne']
    rw [hmul2]
    nlinarith

end UniformMorphism

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Positive fractional-power witness: `[false, true, false, true, false]` (`01010`) is a
fractional power of period `2` (`(5/2)`-power). -/
private theorem isFractionalPower_five_halves_witness :
    List.IsFractionalPower [false, true, false, true, false] 2 :=
  List.isFractionalPower_iff_hasBoundedPeriod.mpr (by decide)

/-- Separation witness: `[false, true, false, true, false]` (`01010`) is `(5/2)⁺`-power-free
(`List.IsStrictPowerFreeWord (5 / 2)`) but neither `(5/2)`-power-free nor `2⁺`-power-free. -/
private theorem separation_five_halves_witness :
    List.IsStrictPowerFreeWord (5 / 2 : ℝ) [false, true, false, true, false] ∧
      ¬ List.IsPowerFreeWord (5 / 2 : ℝ) [false, true, false, true, false] ∧
      ¬ List.IsStrictPowerFreeWord (2 : ℝ) [false, true, false, true, false] := by
  refine ⟨?_, ?_, ?_⟩
  · have h52 : (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
    rw [h52, List.isStrictPowerFreeWord_div_iff_bounded (by decide)]
    decide
  · intro h
    have hnp := h [false, true, false, true, false] List.infix_rfl 2
      isFractionalPower_five_halves_witness
    norm_num at hnp
  · intro h
    have hnp := h [false, true, false, true, false] List.infix_rfl 2
      isFractionalPower_five_halves_witness
    norm_num at hnp

/-- Positive `(7/3)⁺`-power-free witness: `[false, true, false, false, true, false]` (`010010`)
is `(7/3)⁺`-power-free (`List.IsStrictPowerFreeWord (7 / 3)`). -/
private theorem isStrictPowerFreeWord_seven_thirds_witness :
    List.IsStrictPowerFreeWord (7 / 3 : ℝ) [false, true, false, false, true, false] := by
  have h73 : (7 / 3 : ℝ) = ((7 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num
  rw [h73, List.isStrictPowerFreeWord_div_iff_bounded (by decide)]
  decide

/-- Non-vacuous threshold witness: the constant word `fun _ : ℕ ↦ false` is not `1`-power-free
(nor `r`-power-free for any `r ≤ 1`). -/
theorem not_isPowerFreeOneSided_one_const :
    ¬ IsPowerFreeOneSided 1 (fun _ : ℕ ↦ false) :=
  not_isPowerFreeOneSided_of_le_one le_rfl _

/-- Bi-infinite weak quasiperiod witness: `[true, false]` is a weak quasiperiod of the period-2
alternating bi-infinite word `i ↦ decide (i % 2 = 0)`. -/
private theorem isBiQuasiperiod_alternating_witness :
    IsBiQuasiperiod [true, false] (fun i : ℤ ↦ decide (i % 2 = 0)) := by
  refine ⟨by decide, fun i ↦ ?_⟩
  rcases Int.emod_two_eq_zero_or_one i with h0 | h1
  · refine ⟨i, le_rfl, by simp, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    simp only [length_biSlice, List.length_cons, List.length_nil, zero_add] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [getElem_biSlice, CharP.cast_eq_zero, add_zero, h0, decide_true,
        List.getElem_cons_zero]
    · simp only [getElem_biSlice, Nat.cast_one, Int.add_emod, h0, zero_add]
      rfl
  · refine ⟨i - 1, by omega, by simp; omega, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    simp only [length_biSlice, List.length_cons, List.length_nil, zero_add] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have hmod : (i - 1) % 2 = 0 := by omega
      simp only [getElem_biSlice, CharP.cast_eq_zero, add_zero, hmod, decide_true,
        List.getElem_cons_zero]
    · have hmod : (i - 1 + ((1 : ℕ) : ℤ)) % 2 = 1 := by omega
      simp only [getElem_biSlice, hmod]
      rfl

/-- Negative bi-infinite weak quasiperiod witness: `[true]` is not a weak quasiperiod of
`i ↦ decide (i % 2 = 0)` since consecutive occurrences have gap `2 > 1`. -/
theorem not_isBiQuasiperiod_singleton_alternating :
    ¬ IsBiQuasiperiod [true] (fun i : ℤ ↦ decide (i % 2 = 0)) := by
  rintro ⟨_, hcov⟩
  obtain ⟨j, hj1, hj2, hj⟩ := hcov 1
  simp only [List.length_singleton, Nat.cast_one] at hj2 hj
  obtain rfl : j = 1 := by omega
  have h0 := congrArg (·[0]?) hj
  simp [biSlice_def] at h0

end Witnesses

end InfiniteWord
