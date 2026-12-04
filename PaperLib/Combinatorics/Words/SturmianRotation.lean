module

public import PaperLib.Combinatorics.Words.SturmianWords
public import PaperLib.Combinatorics.Words.FibonacciWord

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Rotation Coding and Abelian Characterization of Sturmian Words

This module establishes irrational circle-rotation codings and full balance and abelian-complexity
characterizations of one-sided Sturmian words `w : ℕ → α` under standard Lean axioms: lower and
upper rotation codings, existence of an irrational rotation coding and its uniform open-interval
corollary, the Morse–Hedlund balance equivalence (`Sturmian ↔ binary + 1-balanced + aperiodic`),
the Coven–Hedlund theorem (`ρ_w(n) = 2` for `n ≥ 1`), characterizations via rationally independent
letter frequencies, and verification that `List.fibonacciWord` is Sturmian.

## Main declarations

* `InfiniteWord.IsLowerRotationCoding`, `InfiniteWord.IsUpperRotationCoding`,
  `InfiniteWord.IsSturmianOneSided.exists_rotation_coding`,
  `InfiniteWord.IsSturmianOneSided.exists_rotation_coding_open_interval`.
* `InfiniteWord.isSturmianOneSided_iff_isBalancedWord_and_not_eventually_periodic`,
  `InfiniteWord.isSturmianOneSided_iff_binary_isBalancedWord_and_not_eventually_periodic`.
* `InfiniteWord.coven_hedlund_oneSided`,
  `InfiniteWord.isSturmianOneSided_iff_abelianComplexity_two_and_rationally_independent`,
  `InfiniteWord.isSturmianOneSided_iff_abelianComplexity_two_and_active_rationally_independent`,
  `InfiniteWord.isSturmianOneSided_fibonacciWord`.
-/

public section

open Filter

namespace InfiniteWord

/-! ### 1. Irrational Rotation Coding and Balance Characterization -/

section RotationCoding

variable {α : Type*}

/-- Lower circle-rotation coding predicate: `w : ℕ → α` takes values in `{a, b}` (`a ≠ b`), with
`w n = a ↔ Int.fract (x + n * α₀) < 1 - α₀` and `w n = b ↔ 1 - α₀ ≤ Int.fract (x + n * α₀)`. -/
def IsLowerRotationCoding (w : ℕ → α) (a b : α) (x α₀ : ℝ) : Prop :=
  a ≠ b ∧ ∀ n : ℕ, (w n = a ↔ Int.fract (x + (n : ℝ) * α₀) < 1 - α₀) ∧
    (w n = b ↔ 1 - α₀ ≤ Int.fract (x + (n : ℝ) * α₀))

/-- Definitional unfolding of `InfiniteWord.IsLowerRotationCoding`. -/
theorem isLowerRotationCoding_def (w : ℕ → α) (a b : α) (x α₀ : ℝ) :
    IsLowerRotationCoding w a b x α₀ = (a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ Int.fract (x + (n : ℝ) * α₀) < 1 - α₀) ∧
      (w n = b ↔ 1 - α₀ ≤ Int.fract (x + (n : ℝ) * α₀))) := by rfl

/-- Characterization of `InfiniteWord.IsLowerRotationCoding`. -/
@[simp, grind =] theorem isLowerRotationCoding_iff {w : ℕ → α} {a b : α} {x α₀ : ℝ} :
    IsLowerRotationCoding w a b x α₀ ↔ a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ Int.fract (x + (n : ℝ) * α₀) < 1 - α₀) ∧
      (w n = b ↔ 1 - α₀ ≤ Int.fract (x + (n : ℝ) * α₀)) := by rfl

/-- Upper circle-rotation coding predicate: `w : ℕ → α` takes values in `{a, b}` (`a ≠ b`),
with `w n = a ↔ 0 < Int.fract (x + n * α₀) ≤ 1 - α₀` and
`w n = b ↔ Int.fract (x + n * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + n * α₀)`. -/
def IsUpperRotationCoding (w : ℕ → α) (a b : α) (x α₀ : ℝ) : Prop :=
  a ≠ b ∧ ∀ n : ℕ,
    (w n = a ↔ 0 < Int.fract (x + (n : ℝ) * α₀) ∧ Int.fract (x + (n : ℝ) * α₀) ≤ 1 - α₀) ∧
    (w n = b ↔ Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀))

/-- Definitional unfolding of `InfiniteWord.IsUpperRotationCoding`. -/
theorem isUpperRotationCoding_def (w : ℕ → α) (a b : α) (x α₀ : ℝ) :
    IsUpperRotationCoding w a b x α₀ = (a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ 0 < Int.fract (x + (n : ℝ) * α₀) ∧ Int.fract (x + (n : ℝ) * α₀) ≤ 1 - α₀) ∧
      (w n = b ↔ Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀))) := by
  rfl

/-- Characterization of `InfiniteWord.IsUpperRotationCoding`. -/
@[simp, grind =] theorem isUpperRotationCoding_iff {w : ℕ → α} {a b : α} {x α₀ : ℝ} :
    IsUpperRotationCoding w a b x α₀ ↔ a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ 0 < Int.fract (x + (n : ℝ) * α₀) ∧ Int.fract (x + (n : ℝ) * α₀) ≤ 1 - α₀) ∧
      (w n = b ↔ Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀)) := by
  rfl

private lemma count_infSlice_add_one [DecidableEq α] (w : ℕ → α) (b : α) (k : ℕ) :
    (infSlice w 0 (k + 1)).count b = (infSlice w 0 k).count b + if w k = b then 1 else 0 := by
  have hsp := infSlice_add w 0 k 1; rw [Nat.zero_add, infSlice_one] at hsp
  rw [hsp, List.count_append, List.count_singleton]; simp [beq_iff_eq]

private lemma count_infSlice_eq_sub [DecidableEq α] (w : ℕ → α) (b : α) (i n : ℕ) :
    (infSlice w i n).count b + (infSlice w 0 i).count b = (infSlice w 0 (i + n)).count b := by
  have hsp := infSlice_add w 0 i n; rw [Nat.zero_add] at hsp; rw [hsp, List.count_append]; omega

private lemma eventually_periodic_of_isBalancedOnLetter_of_rat [DecidableEq α]
    {w : ℕ → α} {a b : α} (hrange : ∀ n : ℕ, w n = a ∨ w n = b)
    (hb : IsBalancedOnLetter w b 1) {α₀ : ℝ} (hα0 : 0 ≤ α₀)
    (hdisc : ∀ n i : ℕ, |((infSlice w i n).count b : ℝ) - (n : ℝ) * α₀| ≤ 1)
    (hrat : ¬ Irrational α₀) : IsEventuallyPeriodicOneSided w := by
  obtain ⟨q_rat, hq_eq⟩ := exists_rat_of_not_irrational hrat
  set q : ℕ := q_rat.den
  have hq_pos : 0 < q := q_rat.pos
  have hp_nonneg : 0 ≤ q_rat.num :=
    Rat.num_nonneg.2 (by exact_mod_cast (hq_eq ▸ hα0 : (0 : ℝ) ≤ (q_rat : ℝ)))
  set p : ℕ := q_rat.num.toNat
  have hqp : (q : ℝ) * α₀ = (p : ℝ) := by
    rw [hq_eq, Rat.cast_def]
    have hp_r : (p : ℝ) = (q_rat.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp_nonneg
    rw [hp_r, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hq_pos.ne')]
  have hcount_mul : ∀ r m : ℕ,
      |((infSlice w r (m * q)).count b : ℝ) - (m : ℝ) * (p : ℝ)| ≤ 1 := fun r m ↦ by
    have h1 := hdisc (m * q) r
    have h2 : ((m * q : ℕ) : ℝ) * α₀ = (m : ℝ) * (p : ℝ) := by push_cast; rw [mul_assoc, hqp]
    rwa [h2] at h1
  have hcase : (∀ k : ℕ, p ≤ (infSlice w k q).count b) ∨
      (∀ k : ℕ, (infSlice w k q).count b ≤ p) := by
    by_contra hboth; push Not at hboth
    obtain ⟨k₁, hk₁⟩ := hboth.1; obtain ⟨k₂, hk₂⟩ := hboth.2
    have hbal := isBalancedOnLetter_iff.1 hb q k₂ k₁; omega
  have hsum_blocks : ∀ r m : ℕ,
      (infSlice w r (m * q)).count b =
        ∑ j ∈ Finset.range m, (infSlice w (r + j * q) q).count b := fun r m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.add_one_mul, infSlice_add, List.count_append]
  have hfin_bad : ∀ r : ℕ, ∃ J : ℕ, ∀ j ≥ J, (infSlice w (r + j * q) q).count b = p := fun r ↦ by
    by_cases hex : ∃ j₀ : ℕ, (infSlice w (r + j₀ * q) q).count b ≠ p
    · obtain ⟨j₀, hj₀⟩ := hex
      refine ⟨j₀ + 1, fun j hj ↦ ?_⟩
      by_contra hj_ne
      set m : ℕ := j + 1
      have hsub : ({j₀, j} : Finset ℕ) ⊆ Finset.range m := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
      rcases hcase with hge | hle
      · have hpair_le :
            2 ≤ ∑ t ∈ ({j₀, j} : Finset ℕ), ((infSlice w (r + t * q) q).count b - p) := by
          rw [Finset.sum_pair (by omega)]
          have := hge (r + j₀ * q); have := hge (r + j * q); omega
        have hdiff_sum := hpair_le.trans (Finset.sum_le_sum_of_subset hsub)
        have hadd : ∑ t ∈ Finset.range m, (((infSlice w (r + t * q) q).count b - p) + p) =
            ∑ t ∈ Finset.range m, (infSlice w (r + t * q) q).count b :=
          Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hge _)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          ← hsum_blocks] at hadd
        have hcast : (m : ℝ) * (p : ℝ) + 2 ≤ ((infSlice w r (m * q)).count b : ℝ) := by
          exact_mod_cast (by omega : m * p + 2 ≤ (infSlice w r (m * q)).count b)
        linarith [(abs_le.1 (hcount_mul r m)).2]
      · have hpair_le :
            2 ≤ ∑ t ∈ ({j₀, j} : Finset ℕ), (p - (infSlice w (r + t * q) q).count b) := by
          rw [Finset.sum_pair (by omega)]
          have := hle (r + j₀ * q); have := hle (r + j * q); omega
        have hdiff_sum := hpair_le.trans (Finset.sum_le_sum_of_subset hsub)
        have hadd : ∑ t ∈ Finset.range m, ((p - (infSlice w (r + t * q) q).count b) +
            (infSlice w (r + t * q) q).count b) = ∑ _ ∈ Finset.range m, p :=
          Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hle _)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          ← hsum_blocks] at hadd
        have hcast : ((infSlice w r (m * q)).count b : ℝ) + 2 ≤ (m : ℝ) * (p : ℝ) := by
          exact_mod_cast (by omega : (infSlice w r (m * q)).count b + 2 ≤ m * p)
        linarith [(abs_le.1 (hcount_mul r m)).1]
    · push Not at hex; exact ⟨0, fun j _ ↦ hex j⟩
  classical
  choose J hJ using hfin_bad
  let Jmax : ℕ := (Finset.range q).sup J
  refine ⟨q, hq_pos, Jmax * q, fun k hk ↦ ?_⟩
  have hconst : ∀ i ≥ Jmax * q, (infSlice w i q).count b = p := fun i hi ↦ by
    have hdiv_ge : J (i % q) ≤ i / q :=
      (Finset.le_sup (Finset.mem_range.2 (Nat.mod_lt i hq_pos))).trans
        ((Nat.le_div_iff_mul_le hq_pos).2 hi)
    have hdm : i % q + (i / q) * q = i := by
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.div_add_mod i q
    simpa [hdm] using hJ (i % q) (i / q) hdiv_ge
  have hstep : (infSlice w k q).count b + (if w (k + q) = b then 1 else 0) =
      (if w k = b then 1 else 0) + (infSlice w (k + 1) q).count b := by
    have h1 := infSlice_add w k 1 q; have h2 := infSlice_add w k q 1
    rw [show 1 + q = q + 1 by omega] at h1
    have hc := congrArg (List.count b) (h2.symm.trans h1)
    simpa only [infSlice_one, List.count_append, List.count_singleton, beq_iff_eq] using hc
  rw [hconst k hk, hconst (k + 1) (by omega)] at hstep
  rcases hrange k with hka | hkb <;> rcases hrange (k + q) with hqka | hqkb
  · rw [hqka, hka]
  · by_cases hab : a = b
    · rw [hqkb, hka, hab]
    · rw [hqkb, hka] at hstep; simp only [hab, ↓reduceIte] at hstep; omega
  · by_cases hab : a = b
    · rw [hqka, hkb, hab]
    · rw [hqka, hkb] at hstep; simp only [hab, ↓reduceIte] at hstep; omega
  · rw [hqkb, hkb]

private lemma floor_step_iff_fract {t α₀ : ℝ} (h0 : 0 < α₀) (h1 : α₀ < 1) :
    ⌊t + α₀⌋ = ⌊t⌋ + 1 ↔ 1 - α₀ ≤ Int.fract t := by
  have hfl : t = (⌊t⌋ : ℝ) + Int.fract t := (Int.floor_add_fract t).symm
  have hfr0 := Int.fract_nonneg t; have hfr1 := Int.fract_lt_one t
  constructor
  · intro h; by_contra hlt; push Not at hlt
    have : ⌊t + α₀⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    omega
  · intro hge; exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma ceil_step_iff_fract {t α₀ : ℝ} (h0 : 0 < α₀) (h1 : α₀ < 1) :
    ⌈t + α₀⌉ = ⌈t⌉ + 1 ↔ Int.fract t = 0 ∨ 1 - α₀ < Int.fract t := by
  have hfl : t = (⌊t⌋ : ℝ) + Int.fract t := (Int.floor_add_fract t).symm
  have hfr0 := Int.fract_nonneg t; have hfr1 := Int.fract_lt_one t
  rcases eq_or_lt_of_le hfr0 with hzero | hpos
  · have hct : ⌈t⌉ = ⌊t⌋ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
    have hcta : ⌈t + α₀⌉ = ⌊t⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp [hzero.symm, hct, hcta]
  · have hct : ⌈t⌉ = ⌊t⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    by_cases hgt : 1 - α₀ < Int.fract t
    · have hcta : ⌈t + α₀⌉ = ⌊t⌋ + 2 :=
        Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp only [hgt, or_true, iff_true, hct, hcta]; omega
    · push Not at hgt
      have hcta : ⌈t + α₀⌉ = ⌊t⌋ + 1 :=
        Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp only [hct, hcta, hpos.ne', false_or, not_lt.2 hgt, iff_false]; omega

private lemma exists_rotation_coding_of_balanced_aperiodic [DecidableEq α] {w : ℕ → α}
    {a b : α} (hab : a ≠ b) (hrange : ∀ n : ℕ, w n = a ∨ w n = b)
    (hb : IsBalancedOnLetter w b 1) (hnot_ep : ¬ IsEventuallyPeriodicOneSided w) :
    ∃ x α₀ : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 < α₀ ∧ α₀ < 1 ∧ Irrational α₀ ∧
      HasLetterFrequency w (fun c ↦ if c = b then α₀ else if c = a then 1 - α₀ else 0) ∧
      (IsLowerRotationCoding w a b x α₀ ∨ IsUpperRotationCoding w a b x α₀) := by
  obtain ⟨α₀, hα0, hα1, hdisc, htend_b⟩ := exists_slope_and_frequency_of_isBalancedOnLetter hb
  have hirr : Irrational α₀ := by
    by_contra hrat
    exact hnot_ep (eventually_periodic_of_isBalancedOnLetter_of_rat hrange hb hα0 hdisc hrat)
  have hα_pos : 0 < α₀ := lt_of_le_of_ne hα0 fun h ↦ hirr ⟨0, by simp [h]⟩
  have hα_lt : α₀ < 1 := lt_of_le_of_ne hα1 fun h ↦ hirr ⟨1, by simp [h]⟩
  have hfreq :
      HasLetterFrequency w (fun c ↦ if c = b then α₀ else if c = a then 1 - α₀ else 0) := by
    rw [hasLetterFrequency_iff]; intro c
    by_cases hcb : c = b
    · subst c; simpa using htend_b
    · by_cases hca : c = a
      · subst c; simp only [hcb, ↓reduceIte]
        have hsum_ab : ∀ n : ℕ, (infSlice w 0 n).count a + (infSlice w 0 n).count b = n :=
          fun n ↦ by
            have hid : ∀ u : List α, (∀ x ∈ u, x = a ∨ x = b) →
                u.count a + u.count b = u.length := fun u ↦ by
              induction u with
              | nil => intro _; simp
              | cons x u ih =>
                intro hu
                have hr := ih fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
                rw [List.count_cons, List.count_cons, List.length_cons]
                rcases hu x List.mem_cons_self with rfl | rfl
                · simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hab]; omega
                · simp only [beq_iff_eq, hab.symm, ↓reduceIte]; omega
            simpa [length_infSlice] using hid (infSlice w 0 n) fun x hx ↦ by
              obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.1 hx
              rw [getElem_infSlice]; exact hrange (0 + k)
        refine (tendsto_const_nhds.sub htend_b).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hs : ((infSlice w 0 n).count a : ℝ) + ((infSlice w 0 n).count b : ℝ) = (n : ℝ) := by
          exact_mod_cast hsum_ab n
        field_simp [hn_ne]; linarith
      · simp only [hcb, hca, ↓reduceIte]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have hzero : (infSlice w 0 n).count c = 0 := List.count_eq_zero.2 fun hmem ↦ by
          obtain ⟨k, _, hkc⟩ := List.mem_iff_getElem.1 hmem; rw [getElem_infSlice] at hkc
          rcases hrange (0 + k) with h | h
          · exact hca (hkc.symm.trans h)
          · exact hcb (hkc.symm.trans h)
        simp [hzero]
  let S : ℕ → ℕ := fun k ↦ (infSlice w 0 k).count b
  let g : ℕ → ℝ := fun k ↦ (S k : ℝ) - (k : ℝ) * α₀
  have hg_diff : ∀ i j : ℕ, |g i - g j| ≤ 1 := fun i j ↦ by
    wlog hij : j ≤ i generalizing i j
    · rw [abs_sub_comm]; exact this j i (by omega)
    have hsub : (S i : ℝ) - (S j : ℝ) = ((infSlice w j (i - j)).count b : ℝ) := by
      have hc := count_infSlice_eq_sub w b j (i - j)
      rw [show j + (i - j) = i by omega] at hc
      have : ((infSlice w j (i - j)).count b : ℝ) + (S j : ℝ) = (S i : ℝ) := by exact_mod_cast hc
      linarith
    have hdiff_eq : g i - g j =
        ((infSlice w j (i - j)).count b : ℝ) - ((i - j : ℕ) : ℝ) * α₀ := by
      dsimp only [g]; rw [Nat.cast_sub hij]; linarith
    rw [hdiff_eq]; exact hdisc (i - j) j
  have hg_bdd : BddAbove (Set.range g) := ⟨g 0 + 1, by
    rintro _ ⟨k, rfl⟩; linarith [(abs_le.1 (hg_diff k 0)).2]⟩
  set M : ℝ := sSup (Set.range g)
  have hg_le_M : ∀ k : ℕ, g k ≤ M := fun k ↦ le_csSup hg_bdd ⟨k, rfl⟩
  have hM_sub_le : ∀ k : ℕ, M - 1 ≤ g k := fun k ↦ by
    have : M ≤ g k + 1 := csSup_le (Set.range_nonempty g) (by
      rintro _ ⟨j, rfl⟩; linarith [(abs_le.1 (hg_diff j k)).2])
    linarith
  set x : ℝ := Int.fract M
  have hfract_shift : ∀ n : ℕ,
      Int.fract (M + (n : ℝ) * α₀) = Int.fract (x + (n : ℝ) * α₀) := fun n ↦ by
    have hM_eq : M + (n : ℝ) * α₀ = (x + (n : ℝ) * α₀) + (⌊M⌋ : ℝ) := by
      dsimp only [x]; linarith [Int.floor_add_fract M]
    rw [hM_eq, Int.fract_add_intCast]
  have hcases : (∀ k : ℕ, M - 1 < g k) ∨ (∀ k : ℕ, g k < M) := by
    by_contra hboth; push Not at hboth
    obtain ⟨k₁, hk₁⟩ := hboth.1; obtain ⟨k₂, hk₂⟩ := hboth.2
    have h1 : g k₁ = M - 1 := le_antisymm hk₁ (hM_sub_le k₁)
    have h2 : g k₂ = M := le_antisymm (hg_le_M k₂) hk₂
    have hdiff : ((S k₂ : ℝ) - (S k₁ : ℝ) - 1) = ((k₂ : ℝ) - (k₁ : ℝ)) * α₀ := by
      have : g k₂ - g k₁ = 1 := by linarith
      dsimp only [g] at this; linarith
    by_cases hk_eq : k₁ = k₂
    · subst hk_eq; linarith
    · have hne0 : ((k₂ : ℝ) - (k₁ : ℝ)) ≠ 0 := by
        intro hz; exact hk_eq (Nat.cast_injective (R := ℝ) (by linarith)).symm
      refine hirr ⟨((S k₂ : ℚ) - (S k₁ : ℚ) - 1) / ((k₂ : ℚ) - (k₁ : ℚ)), ?_⟩
      push_cast; rw [div_eq_iff hne0]; linarith
  refine ⟨x, α₀, Int.fract_nonneg M, Int.fract_lt_one M, hα_pos, hα_lt, hirr, hfreq, ?_⟩
  rcases hcases with hlow | hupp
  · left
    have hS_floor : ∀ k : ℕ, (S k : ℤ) = ⌊M + (k : ℝ) * α₀⌋ := fun k ↦ by
      have h1 := hlow k; have h2 := hg_le_M k; dsimp only [g] at h1 h2
      exact (Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩).symm
    refine ⟨hab, fun n ↦ ?_⟩
    have hstep_b : w n = b ↔ 1 - α₀ ≤ Int.fract (x + (n : ℝ) * α₀) := by
      rw [← hfract_shift n, ← floor_step_iff_fract hα_pos hα_lt]
      have hSn := hS_floor n; have hSn1 := hS_floor (n + 1)
      rw [show M + ((n + 1 : ℕ) : ℝ) * α₀ = M + (n : ℝ) * α₀ + α₀ by push_cast; ring] at hSn1
      rw [← hSn, ← hSn1]; dsimp only [S]; rw [count_infSlice_add_one]
      split_ifs with hwb
      · simp [hwb]
      · simp only [hwb, false_iff]; omega
    refine ⟨?_, hstep_b⟩
    rcases hrange n with hna | hnb
    · simp only [hna, true_iff]; linarith [hstep_b.not.1 fun h ↦ hab (hna.symm.trans h)]
    · simp only [hnb, hab.symm, false_iff, not_lt]; exact hstep_b.1 hnb
  · right
    have hS_ceil : ∀ k : ℕ, (S k : ℤ) = ⌈M + (k : ℝ) * α₀⌉ - 1 := fun k ↦ by
      have h1 := hM_sub_le k; have h2 := hupp k; dsimp only [g] at h1 h2
      have hc : ⌈M + (k : ℝ) * α₀⌉ = (S k : ℤ) + 1 :=
        Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
    refine ⟨hab, fun n ↦ ?_⟩
    have hstep_b : w n = b ↔
        Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀) := by
      rw [← hfract_shift n, ← ceil_step_iff_fract hα_pos hα_lt]
      have hSn := hS_ceil n; have hSn1 := hS_ceil (n + 1)
      rw [show M + ((n + 1 : ℕ) : ℝ) * α₀ = M + (n : ℝ) * α₀ + α₀ by push_cast; ring] at hSn1
      dsimp only [S] at hSn hSn1; rw [count_infSlice_add_one] at hSn1
      split_ifs at hSn1 with hwb <;> [simp only [hwb, true_iff]; simp only [hwb, false_iff]] <;>
        omega
    refine ⟨?_, hstep_b⟩
    rcases hrange n with hna | hnb
    · simp only [hna, true_iff]
      have hnot := hstep_b.not.1 fun h ↦ hab (hna.symm.trans h); push Not at hnot
      exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnot.1), hnot.2⟩
    · simp only [hnb, hab.symm, false_iff]
      rintro ⟨hgt0, hle⟩; rcases hstep_b.1 hnb with h0 | hgt1 <;> linarith

private lemma floor_add_eq_of_cut_iff {t₁ t₂ α₀ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ < 1)
    (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ < 1) (k : ℕ)
    (hcut : Int.fract (-((k : ℝ) * α₀)) ≤ t₁ ↔ Int.fract (-((k : ℝ) * α₀)) ≤ t₂) :
    ⌊t₁ + (k : ℝ) * α₀⌋ = ⌊t₂ + (k : ℝ) * α₀⌋ := by
  set y : ℝ := (k : ℝ) * α₀
  have hy_eq : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
  have hfr0 := Int.fract_nonneg y; have hfr1 := Int.fract_lt_one y
  rcases eq_or_lt_of_le hfr0 with hzero | hpos
  · exact (Int.floor_eq_iff (z := ⌊y⌋) |>.2 ⟨by linarith, by linarith⟩).trans
      (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
  · have hneg_fr : Int.fract (-y) = 1 - Int.fract y := by
      have hfl : ⌊-y⌋ = -⌊y⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [Int.fract, hfl]; push_cast; linarith
    rw [hneg_fr] at hcut
    by_cases h1 : 1 - Int.fract y ≤ t₁
    · have h2 := hcut.1 h1
      exact (Int.floor_eq_iff (z := ⌊y⌋ + 1) |>.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).trans (Int.floor_eq_iff.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).symm
    · have h2 : ¬ (1 - Int.fract y ≤ t₂) := fun h ↦ h1 (hcut.2 h); push Not at h1 h2
      exact (Int.floor_eq_iff (z := ⌊y⌋) |>.2 ⟨by linarith, by linarith⟩).trans
        (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm

private lemma ceil_add_eq_of_cut_iff {t₁ t₂ α₀ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ < 1)
    (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ < 1) (k : ℕ)
    (hcut : Int.fract (-((k : ℝ) * α₀)) < t₁ ↔ Int.fract (-((k : ℝ) * α₀)) < t₂) :
    ⌈t₁ + (k : ℝ) * α₀⌉ = ⌈t₂ + (k : ℝ) * α₀⌉ := by
  set y : ℝ := (k : ℝ) * α₀
  have hy_eq : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
  have hfr0 := Int.fract_nonneg y; have hfr1 := Int.fract_lt_one y
  rcases eq_or_lt_of_le hfr0 with hzero | hpos
  · have hneg_fr : Int.fract (-y) = 0 := by
      rw [show -y = ((-⌊y⌋ : ℤ) : ℝ) by push_cast; linarith, Int.fract_intCast]
    rw [hneg_fr] at hcut
    by_cases h1 : 0 < t₁
    · have h2 := hcut.1 h1
      exact (Int.ceil_eq_iff (z := ⌊y⌋ + 1) |>.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).trans (Int.ceil_eq_iff.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).symm
    · have h2 : ¬ (0 < t₂) := fun h ↦ h1 (hcut.2 h)
      rw [le_antisymm (not_lt.1 h1) ht₁0, le_antisymm (not_lt.1 h2) ht₂0]
  · have hneg_fr : Int.fract (-y) = 1 - Int.fract y := by
      have hfl : ⌊-y⌋ = -⌊y⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [Int.fract, hfl]; push_cast; linarith
    rw [hneg_fr] at hcut
    by_cases h1 : 1 - Int.fract y < t₁
    · have h2 := hcut.1 h1
      exact (Int.ceil_eq_iff (z := ⌊y⌋ + 2) |>.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).trans (Int.ceil_eq_iff.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).symm
    · have h2 : ¬ (1 - Int.fract y < t₂) := fun h ↦ h1 (hcut.2 h); push Not at h1 h2
      exact (Int.ceil_eq_iff (z := ⌊y⌋ + 1) |>.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).trans (Int.ceil_eq_iff.2 ⟨by push_cast; linarith,
        by push_cast; linarith⟩).symm

private lemma oneSidedComplexity_le_add_one_of_lowerRotation {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    (hrot : IsLowerRotationCoding w a b x α₀) (n : ℕ) :
    oneSidedComplexity w n ≤ n + 1 := by
  classical
  let c : ℕ → ℝ := fun k ↦ Int.fract (-((k : ℝ) * α₀))
  let cnt : ℕ → ℕ := fun i ↦
    ((Finset.range (n + 1)).filter fun k ↦ c k ≤ Int.fract (x + (i : ℝ) * α₀)).card
  have hcnt_pos : ∀ i : ℕ, 1 ≤ cnt i := fun i ↦
    Finset.card_pos.2 ⟨0, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.succ_pos n), by simp [c, Int.fract_nonneg]⟩⟩
  have hcnt_le : ∀ i : ℕ, cnt i ≤ n + 1 := fun i ↦
    (Finset.card_filter_le _ _).trans (by simp)
  let Φ : ℕ → Fin (n + 1) := fun i ↦ ⟨cnt i - 1, by have := hcnt_pos i; have := hcnt_le i; omega⟩
  have hsame : ∀ i₁ i₂ : ℕ, Φ i₁ = Φ i₂ → infSlice w i₁ n = infSlice w i₂ n := fun i₁ i₂ hΦ ↦ by
    set t₁ : ℝ := Int.fract (x + (i₁ : ℝ) * α₀); set t₂ : ℝ := Int.fract (x + (i₂ : ℝ) * α₀)
    have hcard_eq : cnt i₁ = cnt i₂ := by
      have hv : cnt i₁ - 1 = cnt i₂ - 1 := congrArg Fin.val hΦ
      have := hcnt_pos i₁; have := hcnt_pos i₂; omega
    have hS_eq : ((Finset.range (n + 1)).filter fun k ↦ c k ≤ t₁) =
        ((Finset.range (n + 1)).filter fun k ↦ c k ≤ t₂) := by
      rcases le_total t₁ t₂ with hle | hle
      · exact Finset.eq_of_subset_of_card_le
          (fun k hk ↦ Finset.mem_filter.2
            ⟨(Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2.trans hle⟩) hcard_eq.ge
      · exact (Finset.eq_of_subset_of_card_le
          (fun k hk ↦ Finset.mem_filter.2
            ⟨(Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2.trans hle⟩) hcard_eq.le).symm
    have hfl : ∀ k ≤ n, ⌊t₁ + (k : ℝ) * α₀⌋ = ⌊t₂ + (k : ℝ) * α₀⌋ := fun k hk ↦
      floor_add_eq_of_cut_iff (Int.fract_nonneg _) (Int.fract_lt_one _)
        (Int.fract_nonneg _) (Int.fract_lt_one _) k (by
          have hmem : k ∈ (Finset.range (n + 1)).filter (fun k ↦ c k ≤ t₁) ↔
              k ∈ (Finset.range (n + 1)).filter (fun k ↦ c k ≤ t₂) := by rw [hS_eq]
          simpa only [Finset.mem_filter, Finset.mem_range, show k < n + 1 by omega, true_and]
            using hmem)
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [length_infSlice] at hj; rw [getElem_infSlice, getElem_infSlice]
    have hfr_eq : ∀ i : ℕ, Int.fract (x + ((i + j : ℕ) : ℝ) * α₀) =
        Int.fract (Int.fract (x + (i : ℝ) * α₀) + (j : ℝ) * α₀) := fun i ↦ by
      have h1 : x + ((i + j : ℕ) : ℝ) * α₀ =
          (Int.fract (x + (i : ℝ) * α₀) + (j : ℝ) * α₀) + (⌊x + (i : ℝ) * α₀⌋ : ℝ) := by
        push_cast; linarith [Int.floor_add_fract (x + (i : ℝ) * α₀)]
      rw [h1, Int.fract_add_intCast]
    have hiff_b : w (i₁ + j) = b ↔ w (i₂ + j) = b := by
      rw [(hrot.2 (i₁ + j)).2, (hrot.2 (i₂ + j)).2, hfr_eq i₁, hfr_eq i₂,
        ← floor_step_iff_fract hα0 hα1, ← floor_step_iff_fract hα0 hα1]
      change ⌊t₁ + (j : ℝ) * α₀ + α₀⌋ = ⌊t₁ + (j : ℝ) * α₀⌋ + 1 ↔
        ⌊t₂ + (j : ℝ) * α₀ + α₀⌋ = ⌊t₂ + (j : ℝ) * α₀⌋ + 1
      rw [show t₁ + (j : ℝ) * α₀ + α₀ = t₁ + ((j + 1 : ℕ) : ℝ) * α₀ by push_cast; ring,
        show t₂ + (j : ℝ) * α₀ + α₀ = t₂ + ((j + 1 : ℕ) : ℝ) * α₀ by push_cast; ring,
        hfl j (by omega), hfl (j + 1) (by omega)]
    by_cases hb1 : w (i₁ + j) = b
    · rw [hb1, hiff_b.1 hb1]
    · have ha1 := (hrot.2 (i₁ + j)).1.2 (lt_of_not_ge fun h ↦ hb1 ((hrot.2 _).2.2 h))
      have ha2 := (hrot.2 (i₂ + j)).1.2 (lt_of_not_ge fun h ↦ hb1 (hiff_b.2 ((hrot.2 _).2.2 h)))
      rw [ha1, ha2]
  have hsub : oneSidedLanguageOfLength w n ⊆
      (fun r : Fin (n + 1) ↦ if h : ∃ i : ℕ, Φ i = r then infSlice w h.choose n else []) ''
        Set.univ := by
    rintro u ⟨i, rfl⟩
    refine ⟨Φ i, Set.mem_univ _, ?_⟩
    have hex : ∃ j : ℕ, Φ j = Φ i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]; exact hsame hex.choose i hex.choose_spec
  rw [oneSidedComplexity_def]
  calc (oneSidedLanguageOfLength w n).ncard
      ≤ ((fun r : Fin (n + 1) ↦
          if h : ∃ i : ℕ, Φ i = r then infSlice w h.choose n else []) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set (Fin (n + 1))).ncard := Set.ncard_image_le Set.finite_univ
    _ = n + 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma oneSidedComplexity_le_add_one_of_upperRotation {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hirr : Irrational α₀)
    (hrot : IsUpperRotationCoding w a b x α₀) (n : ℕ) :
    oneSidedComplexity w n ≤ n + 1 := by
  classical
  let c : ℕ → ℝ := fun k ↦ Int.fract (-((k : ℝ) * α₀))
  let Ψ : ℕ → ℕ := fun i ↦
    ((Finset.range (n + 1)).filter fun k ↦ c k < Int.fract (x + (i : ℝ) * α₀)).card
  let Ψ' : ℕ → Fin (n + 1) := fun i ↦ ⟨Ψ i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hΨ_le : ∀ i : ℕ, Ψ i ≤ n + 1 := fun i ↦ (Finset.card_filter_le _ _).trans (by simp)
  have hsame : ∀ i₁ i₂ : ℕ, Ψ' i₁ = Ψ' i₂ → infSlice w i₁ n = infSlice w i₂ n := fun i₁ i₂ hΨ ↦ by
    set t₁ : ℝ := Int.fract (x + (i₁ : ℝ) * α₀); set t₂ : ℝ := Int.fract (x + (i₂ : ℝ) * α₀)
    have hmod_eq : Ψ i₁ % (n + 1) = Ψ i₂ % (n + 1) := congrArg Fin.val hΨ
    have hcase_0_top : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ < 1 → 0 ≤ u₂ → u₂ < 1 →
        ((Finset.range (n + 1)).filter fun k ↦ c k < u₁).card = 0 →
        ((Finset.range (n + 1)).filter fun k ↦ c k < u₂).card = n + 1 →
        ∀ k ≤ n, ⌈u₂ + (k : ℝ) * α₀⌉ = ⌈u₁ + (k : ℝ) * α₀⌉ + 1 := by
      intro u₁ u₂ hu₁0 hu₁1 hu₂0 hu₂1 h0 htop k hk
      have hu₁_eq : u₁ = 0 := le_antisymm (not_lt.1 fun hpos ↦ by
        have hmem0 : 0 ∈ (Finset.range (n + 1)).filter (fun k ↦ c k < u₁) :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos n), by simpa [c] using hpos⟩
        have hpos_card : 0 < ((Finset.range (n + 1)).filter fun k ↦ c k < u₁).card :=
          Finset.card_pos.2 ⟨0, hmem0⟩
        omega) hu₁0
      have hall : ∀ r ≤ n, c r < u₂ := fun r hr ↦ by
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun r ↦ c r < u₂)
          (Finset.range (n + 1))) (by simp [htop])
        have hmem : r ∈ (Finset.range (n + 1)).filter fun r ↦ c r < u₂ :=
          heq.symm ▸ Finset.mem_range.2 (by omega)
        exact (Finset.mem_filter.1 hmem).2
      have hu₂_pos : 0 < u₂ := by simpa [c] using hall 0 (Nat.zero_le n)
      rw [hu₁_eq, zero_add]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.cast_zero, zero_mul, add_zero, Int.ceil_zero, zero_add]
        exact Int.ceil_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
      · set y : ℝ := (k : ℝ) * α₀
        have hy_not_int : ∀ z : ℤ, y ≠ (z : ℝ) := fun z hz ↦ by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
          exact hirr ⟨(z : ℚ) / (k : ℚ), by push_cast; field_simp [hk_ne]; linarith⟩
        have hfr_pos : 0 < Int.fract y := lt_of_le_of_ne (Int.fract_nonneg y) fun h ↦
          hy_not_int ⌊y⌋ (by linarith [Int.floor_add_fract y])
        have hfr_lt := Int.fract_lt_one y
        have hfl_eq : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
        have hneg_fr : c k = 1 - Int.fract y := by
          have hfl : ⌊-y⌋ = -⌊y⌋ - 1 :=
            Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
          dsimp only [c]; rw [Int.fract, hfl]; push_cast; linarith
        have hlt_u2 : 1 - Int.fract y < u₂ := hneg_fr ▸ hall k hk
        have hc1 : ⌈y⌉ = ⌊y⌋ + 1 :=
          Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hc2 : ⌈u₂ + y⌉ = ⌊y⌋ + 2 :=
          Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        omega
    have hceil_diff : ∀ j < n,
        (⌈t₁ + ((j + 1 : ℕ) : ℝ) * α₀⌉ = ⌈t₁ + (j : ℝ) * α₀⌉ + 1 ↔
          ⌈t₂ + ((j + 1 : ℕ) : ℝ) * α₀⌉ = ⌈t₂ + (j : ℝ) * α₀⌉ + 1) := fun j hj ↦ by
      by_cases h1 : Ψ i₁ = Ψ i₂
      · have hS_eq : ((Finset.range (n + 1)).filter fun k ↦ c k < t₁) =
            ((Finset.range (n + 1)).filter fun k ↦ c k < t₂) := by
          rcases le_total t₁ t₂ with hle | hle
          · exact Finset.eq_of_subset_of_card_le
              (fun r hr ↦ Finset.mem_filter.2
                ⟨(Finset.mem_filter.1 hr).1, lt_of_lt_of_le (Finset.mem_filter.1 hr).2 hle⟩) h1.ge
          · exact (Finset.eq_of_subset_of_card_le
              (fun r hr ↦ Finset.mem_filter.2
                ⟨(Finset.mem_filter.1 hr).1, lt_of_lt_of_le (Finset.mem_filter.1 hr).2 hle⟩)
                h1.le).symm
        have hce : ∀ k ≤ n, ⌈t₁ + (k : ℝ) * α₀⌉ = ⌈t₂ + (k : ℝ) * α₀⌉ := fun k hk ↦
          ceil_add_eq_of_cut_iff (Int.fract_nonneg _) (Int.fract_lt_one _)
            (Int.fract_nonneg _) (Int.fract_lt_one _) k (by
              have hmem : k ∈ (Finset.range (n + 1)).filter (fun k ↦ c k < t₁) ↔
                  k ∈ (Finset.range (n + 1)).filter (fun k ↦ c k < t₂) := by rw [hS_eq]
              simpa only [Finset.mem_filter, Finset.mem_range, show k < n + 1 by omega, true_and]
                using hmem)
        rw [hce j (by omega), hce (j + 1) (by omega)]
      · have h0_or : (Ψ i₁ = 0 ∧ Ψ i₂ = n + 1) ∨ (Ψ i₁ = n + 1 ∧ Ψ i₂ = 0) := by
          rcases lt_or_eq_of_le (hΨ_le i₁) with h1lt | h1eq <;>
            rcases lt_or_eq_of_le (hΨ_le i₂) with h2lt | h2eq
          · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod_eq
            exact absurd hmod_eq h1
          · rw [Nat.mod_eq_of_lt h1lt, h2eq, Nat.mod_self] at hmod_eq
            exact Or.inl ⟨hmod_eq, h2eq⟩
          · rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod_eq
            exact Or.inr ⟨h1eq, hmod_eq.symm⟩
          · exact absurd (h1eq.trans h2eq.symm) h1
        rcases h0_or with ⟨h10, h2top⟩ | ⟨h1top, h20⟩
        · have e1 := hcase_0_top (Int.fract_nonneg _) (Int.fract_lt_one _)
            (Int.fract_nonneg _) (Int.fract_lt_one _) h10 h2top j (by omega)
          have e2 := hcase_0_top (Int.fract_nonneg _) (Int.fract_lt_one _)
            (Int.fract_nonneg _) (Int.fract_lt_one _) h10 h2top (j + 1) (by omega)
          dsimp only [t₁, t₂]
          rw [e1, e2]; constructor <;> intro h <;> omega
        · have e1 := hcase_0_top (Int.fract_nonneg _) (Int.fract_lt_one _)
            (Int.fract_nonneg _) (Int.fract_lt_one _) h20 h1top j (by omega)
          have e2 := hcase_0_top (Int.fract_nonneg _) (Int.fract_lt_one _)
            (Int.fract_nonneg _) (Int.fract_lt_one _) h20 h1top (j + 1) (by omega)
          dsimp only [t₁, t₂]
          rw [e1, e2]; constructor <;> intro h <;> omega
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [length_infSlice] at hj; rw [getElem_infSlice, getElem_infSlice]
    have hfr_eq : ∀ i : ℕ, Int.fract (x + ((i + j : ℕ) : ℝ) * α₀) =
        Int.fract (Int.fract (x + (i : ℝ) * α₀) + (j : ℝ) * α₀) := fun i ↦ by
      have h1 : x + ((i + j : ℕ) : ℝ) * α₀ =
          (Int.fract (x + (i : ℝ) * α₀) + (j : ℝ) * α₀) + (⌊x + (i : ℝ) * α₀⌋ : ℝ) := by
        push_cast; linarith [Int.floor_add_fract (x + (i : ℝ) * α₀)]
      rw [h1, Int.fract_add_intCast]
    have hiff_b : w (i₁ + j) = b ↔ w (i₂ + j) = b := by
      rw [(hrot.2 (i₁ + j)).2, (hrot.2 (i₂ + j)).2, hfr_eq i₁, hfr_eq i₂,
        ← ceil_step_iff_fract hα0 hα1, ← ceil_step_iff_fract hα0 hα1]
      change ⌈t₁ + (j : ℝ) * α₀ + α₀⌉ = ⌈t₁ + (j : ℝ) * α₀⌉ + 1 ↔
        ⌈t₂ + (j : ℝ) * α₀ + α₀⌉ = ⌈t₂ + (j : ℝ) * α₀⌉ + 1
      rw [show t₁ + (j : ℝ) * α₀ + α₀ = t₁ + ((j + 1 : ℕ) : ℝ) * α₀ by push_cast; ring,
        show t₂ + (j : ℝ) * α₀ + α₀ = t₂ + ((j + 1 : ℕ) : ℝ) * α₀ by push_cast; ring]
      exact hceil_diff j hj
    by_cases hb1 : w (i₁ + j) = b
    · rw [hb1, hiff_b.1 hb1]
    · have ha1 : w (i₁ + j) = a := by
        have hnot := (hrot.2 (i₁ + j)).2.not.1 hb1; push Not at hnot
        exact (hrot.2 (i₁ + j)).1.2 ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnot.1), hnot.2⟩
      have ha2 : w (i₂ + j) = a := by
        have hnot := (hrot.2 (i₂ + j)).2.not.1 fun h ↦ hb1 (hiff_b.2 h); push Not at hnot
        exact (hrot.2 (i₂ + j)).1.2 ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnot.1), hnot.2⟩
      rw [ha1, ha2]
  have hsub : oneSidedLanguageOfLength w n ⊆
      (fun r : Fin (n + 1) ↦ if h : ∃ i : ℕ, Ψ' i = r then infSlice w h.choose n else []) ''
        Set.univ := by
    rintro u ⟨i, rfl⟩
    refine ⟨Ψ' i, Set.mem_univ _, ?_⟩
    have hex : ∃ j : ℕ, Ψ' j = Ψ' i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]; exact hsame hex.choose i hex.choose_spec
  rw [oneSidedComplexity_def]
  calc (oneSidedLanguageOfLength w n).ncard
      ≤ ((fun r : Fin (n + 1) ↦
          if h : ∃ i : ℕ, Ψ' i = r then infSlice w h.choose n else []) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set (Fin (n + 1))).ncard := Set.ncard_image_le Set.finite_univ
    _ = n + 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Irrational rotation coding of Sturmian words**: every binary Sturmian word `w : ℕ → α`
taking values in `{a, b}` (`a ≠ b`) is either a lower or an upper coding of an irrational circle
rotation by slope `α₀ ∈ (0, 1)` starting at `x ∈ [0, 1)`, with letter frequencies `1 - α₀` for `a`
and `α₀` for `b`. -/
theorem IsSturmianOneSided.exists_rotation_coding [Finite α] [DecidableEq α] {w : ℕ → α}
    (hw : IsSturmianOneSided w) {a b : α} (hab : a ≠ b) (hrange : ∀ n : ℕ, w n = a ∨ w n = b) :
    ∃ x α₀ : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 < α₀ ∧ α₀ < 1 ∧ Irrational α₀ ∧
      HasLetterFrequency w (fun c ↦ if c = b then α₀ else if c = a then 1 - α₀ else 0) ∧
      (IsLowerRotationCoding w a b x α₀ ∨ IsUpperRotationCoding w a b x α₀) :=
  exists_rotation_coding_of_balanced_aperiodic hab hrange
    (isBalancedWord_iff.1 hw.isBalancedWord b) hw.not_isEventuallyPeriodicOneSided

/-- **Uniform open-interval rotation coding corollary**: for every binary Sturmian word `w : ℕ → α`
taking values in `{a, b}` (`a ≠ b`), there exist `x ∈ [0, 1)` and irrational `α₀ ∈ (0, 1)` such
that `w` has letter frequencies `1 - α₀` for `a` and `α₀` for `b`, and for every `n : ℕ`:
* `0 < Int.fract (x + n * α₀) ∧ Int.fract (x + n * α₀) < 1 - α₀ → w n = a`, and
* `1 - α₀ < Int.fract (x + n * α₀) → w n = b`. -/
theorem IsSturmianOneSided.exists_rotation_coding_open_interval [Finite α] [DecidableEq α]
    {w : ℕ → α} (hw : IsSturmianOneSided w) {a b : α} (hab : a ≠ b)
    (hrange : ∀ n : ℕ, w n = a ∨ w n = b) :
    ∃ x α₀ : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 < α₀ ∧ α₀ < 1 ∧ Irrational α₀ ∧
      HasLetterFrequency w (fun c ↦ if c = b then α₀ else if c = a then 1 - α₀ else 0) ∧
      (∀ n : ℕ, 0 < Int.fract (x + (n : ℝ) * α₀) → Int.fract (x + (n : ℝ) * α₀) < 1 - α₀ →
        w n = a) ∧
      (∀ n : ℕ, 1 - α₀ < Int.fract (x + (n : ℝ) * α₀) → w n = b) := by
  obtain ⟨x, α₀, hx0, hx1, hα0, hα1, hirr, hfreq, hrot⟩ := hw.exists_rotation_coding hab hrange
  refine ⟨x, α₀, hx0, hx1, hα0, hα1, hirr, hfreq, ?_, ?_⟩
  · intro n hpos hlt
    rcases hrot with hl | hu
    · exact (hl.2 n).1.2 hlt
    · exact (hu.2 n).1.2 ⟨hpos, hlt.le⟩
  · intro n hgt
    rcases hrot with hl | hu
    · exact (hl.2 n).2.2 hgt.le
    · exact (hu.2 n).2.2 (Or.inr hgt)

/-- **Morse–Hedlund balance characterization**: a one-sided infinite word `w : ℕ → α` over a finite
alphabet is Sturmian if and only if it takes values in two distinct letters, is globally
`1`-balanced, and is not eventually periodic. -/
theorem isSturmianOneSided_iff_isBalancedWord_and_not_eventually_periodic [Finite α]
    [DecidableEq α] {w : ℕ → α} :
    IsSturmianOneSided w ↔
      (∃ a b : α, a ≠ b ∧ ∀ n : ℕ, w n = a ∨ w n = b) ∧
      IsBalancedWord w 1 ∧ ¬ IsEventuallyPeriodicOneSided w := by
  constructor
  · intro hw
    exact ⟨hw.exists_two_letters, hw.isBalancedWord, hw.not_isEventuallyPeriodicOneSided⟩
  · rintro ⟨⟨a, b, hab, hrange⟩, hbal, hnot_ep⟩
    obtain ⟨x, α₀, _, _, hα0, hα1, hirr, _, hrot⟩ :=
      exists_rotation_coding_of_balanced_aperiodic hab hrange
        (isBalancedWord_iff.1 hbal b) hnot_ep
    rw [isSturmianOneSided_iff]; intro n
    have hlo := add_one_le_oneSidedComplexity_of_not_eventually_periodic w hnot_ep n
    have hhi : oneSidedComplexity w n ≤ n + 1 := by
      rcases hrot with hl | hu
      · exact oneSidedComplexity_le_add_one_of_lowerRotation hα0 hα1 hl n
      · exact oneSidedComplexity_le_add_one_of_upperRotation hα0 hα1 hirr hu n
    exact le_antisymm hhi hlo

private lemma exists_two_exhaust_of_card_eq_two [Fintype α] (hcard : Fintype.card α = 2) :
    ∃ a b : α, a ≠ b ∧ ∀ c : α, c = a ∨ c = b := by
  classical
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.1 (Finset.card_univ (α := α) ▸ hcard)
  refine ⟨a, b, hab, fun c ↦ ?_⟩
  have hmem : c ∈ ({a, b} : Finset α) := hpair ▸ Finset.mem_univ c
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- **Binary Morse–Hedlund balance characterization**: over a two-letter alphabet, `w : ℕ → α` is
Sturmian if and only if it is globally `1`-balanced and not eventually periodic. -/
theorem isSturmianOneSided_iff_binary_isBalancedWord_and_not_eventually_periodic [Fintype α]
    [DecidableEq α] (hcard : Fintype.card α = 2) {w : ℕ → α} :
    IsSturmianOneSided w ↔ IsBalancedWord w 1 ∧ ¬ IsEventuallyPeriodicOneSided w := by
  rw [isSturmianOneSided_iff_isBalancedWord_and_not_eventually_periodic]
  obtain ⟨a, b, hab, huniv⟩ := exists_two_exhaust_of_card_eq_two hcard
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨a, b, hab, fun n ↦ huniv (w n)⟩, h⟩⟩

end RotationCoding

/-! ### 2. Coven–Hedlund Characterization and Rationally Independent Frequencies -/

section CovenHedlund

variable {α : Type*} [DecidableEq α]

/-- **Coven–Hedlund theorem (1973)**: a one-sided infinite word `w : ℕ → α` over a finite alphabet
is Sturmian if and only if it is not eventually periodic and has constant abelian complexity
`oneSidedAbelianComplexity w n = 2` for all `n ≥ 1`. -/
theorem coven_hedlund_oneSided [Finite α] (w : ℕ → α) :
    IsSturmianOneSided w ↔
      ¬ IsEventuallyPeriodicOneSided w ∧
        ∀ n : ℕ, 1 ≤ n → oneSidedAbelianComplexity w n = 2 := by
  constructor
  · intro hw
    have hnot_ep := hw.not_isEventuallyPeriodicOneSided
    have hbal := hw.isBalancedWord
    obtain ⟨a, b, hab, hrange⟩ := hw.exists_two_letters
    refine ⟨hnot_ep, fun n hn ↦ ?_⟩
    let g : α → Bool := fun c ↦ decide (c = b)
    let ι : Bool → α := fun t ↦ if t then b else a
    have hι_inj : Function.Injective ι := fun x y h ↦ by
      cases x <;> cases y <;> simp [ι, hab, hab.symm] at h ⊢
    have hcomp : ι ∘ (g ∘ w) = w := by
      ext k; rcases hrange k with hk | hk <;> simp [ι, g, hk, hab]
    have hab_eq : oneSidedAbelianComplexity w n = oneSidedAbelianComplexity (g ∘ w) n := by
      conv_lhs => rw [← hcomp]
      exact oneSidedAbelianComplexity_comp_injective hι_inj (g ∘ w) n
    have hbal_bool : IsBalancedWord (g ∘ w) 1 := by
      have htrue : IsBalancedOnLetter (g ∘ w) true 1 :=
        (isBalancedOnLetter_comp_injective hι_inj (g ∘ w) true 1).1
          (by simpa [hcomp, ι] using isBalancedWord_iff.1 hbal b)
      rw [isBalancedWord_iff]; intro t
      cases t
      · exact (isBalancedOnLetter_bool_iff (g ∘ w) 1).1 htrue
      · exact htrue
    have hle2 : oneSidedAbelianComplexity w n ≤ 2 := by
      rw [hab_eq]; simpa using oneSidedAbelianComplexity_le_of_isBalancedWord hbal_bool n
    have hpos := oneSidedAbelianComplexity_pos w n
    have hne1 : oneSidedAbelianComplexity w n ≠ 1 := fun h1 ↦
      hnot_ep (isPeriodicOneSided_of_oneSidedAbelianComplexity_eq_one
        hn h1).2.isEventuallyPeriodicOneSided
    omega
  · rintro ⟨hnot_ep, hab2⟩
    have hbal : IsBalancedWord w 1 :=
      isBalancedWord_of_oneSidedAbelianComplexity_le fun n hn ↦ (hab2 n hn).le
    have hp1 : oneSidedComplexity w 1 = 2 := by
      rw [← oneSidedAbelianComplexity_one_eq_oneSidedComplexity, hab2 1 le_rfl]
    obtain ⟨u, v, huv, hpair⟩ := Set.ncard_eq_two.1 (oneSidedComplexity_def w 1 ▸ hp1)
    obtain ⟨i, rfl⟩ : u ∈ oneSidedLanguageOfLength w 1 := by rw [hpair]; simp
    obtain ⟨j, rfl⟩ : v ∈ oneSidedLanguageOfLength w 1 := by rw [hpair]; simp
    simp only [infSlice_one] at huv hpair
    have htwo : ∃ a b : α, a ≠ b ∧ ∀ n : ℕ, w n = a ∨ w n = b := by
      refine ⟨w i, w j, fun h ↦ huv (by rw [h]), fun n ↦ ?_⟩
      have hmem : [w n] ∈ ({[w i], [w j]} : Set (List α)) := hpair ▸ ⟨n, infSlice_one w n⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, and_true] using hmem
    exact isSturmianOneSided_iff_isBalancedWord_and_not_eventually_periodic.2 ⟨htwo, hbal, hnot_ep⟩

private lemma linearIndependent_rat_two_of_irrational {α₀ : ℝ} (hirr : Irrational α₀) :
    LinearIndependent ℚ (fun t : Bool ↦ if t then α₀ else 1 - α₀) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Rat.smul_def] at hsum
  have hdiff : ((c true - c false : ℚ) : ℝ) * α₀ = -(c false : ℝ) := by push_cast; linarith
  have hct_cf : c true = c false := by
    by_contra hne
    have hne_r : (c true : ℝ) - (c false : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.2 hne
    refine hirr ⟨-(c false) / (c true - c false), ?_⟩
    push_cast; rw [div_eq_iff hne_r]; linarith
  have hcf0 : c false = 0 := by
    rw [hct_cf, sub_self, Rat.cast_zero, zero_mul] at hdiff
    exact_mod_cast (show (c false : ℝ) = 0 by linarith)
  intro t; cases t <;> [exact hcf0; exact hct_cf.trans hcf0]

/-- **Abelian complexity and rational independence (binary alphabet)**: over a two-letter alphabet,
`w : ℕ → α` is Sturmian if and only if `oneSidedAbelianComplexity w n = 2` for all `n ≥ 1` and
`w` has rationally independent letter frequencies. -/
theorem isSturmianOneSided_iff_abelianComplexity_two_and_rationally_independent [Fintype α]
    (hcard : Fintype.card α = 2) (w : ℕ → α) :
    IsSturmianOneSided w ↔
      (∀ n : ℕ, 1 ≤ n → oneSidedAbelianComplexity w n = 2) ∧
        HasRationallyIndependentFrequencies w := by
  constructor
  · intro hw
    have hab2 := ((coven_hedlund_oneSided w).1 hw).2
    obtain ⟨a, b, hab, hrange⟩ := hw.exists_two_letters
    obtain ⟨_, α₀, _, _, _, _, hirr, hfreq, _⟩ := hw.exists_rotation_coding hab hrange
    refine ⟨hab2,
      hasRationallyIndependentFrequencies_iff.2 ⟨admitsLetterFrequencies_iff.2 ⟨_, hfreq⟩, ?_⟩⟩
    rw [hfreq.letterFrequency_eq]
    have huniv : ∀ c : α, c = a ∨ c = b := by
      obtain ⟨x, y, _, hxy_u⟩ := exists_two_exhaust_of_card_eq_two hcard
      intro c
      rcases hxy_u a with rfl | rfl <;> rcases hxy_u b with rfl | rfl
      · exact absurd rfl hab
      · exact hxy_u c
      · exact (hxy_u c).symm
      · exact absurd rfl hab
    let e : Bool ≃ α :=
      { toFun := fun t ↦ if t then b else a
        invFun := fun c ↦ decide (c = b)
        left_inv := fun t ↦ by cases t <;> simp [hab]
        right_inv := fun c ↦ by rcases huniv c with rfl | rfl <;> simp [hab] }
    have hcomp_eq : (fun c : α ↦ if c = b then α₀ else if c = a then 1 - α₀ else 0) ∘ e =
        (fun t : Bool ↦ if t then α₀ else 1 - α₀) := by
      ext t; cases t <;> simp [e, hab]
    exact (linearIndependent_equiv' (R := ℚ) e hcomp_eq).1
      (linearIndependent_rat_two_of_irrational hirr)
  · rintro ⟨hab2, hri⟩
    have hnot_ep : ¬ IsEventuallyPeriodicOneSided w := fun hep ↦
      not_hasRationallyIndependentFrequencies_of_isEventuallyPeriodicOneSided (by omega) hep hri
    exact (coven_hedlund_oneSided w).2 ⟨hnot_ep, hab2⟩

/-- **Abelian complexity and rational independence (general finite alphabet)**: over any finite
alphabet `α`, `w : ℕ → α` is Sturmian if and only if `oneSidedAbelianComplexity w n = 2` for all
`n ≥ 1` and `w` takes values in two distinct letters whose induced binary word has rationally
independent letter frequencies. -/
theorem isSturmianOneSided_iff_abelianComplexity_two_and_active_rationally_independent [Finite α]
    (w : ℕ → α) :
    IsSturmianOneSided w ↔
      (∀ n : ℕ, 1 ≤ n → oneSidedAbelianComplexity w n = 2) ∧
      ∃ (a b : α) (f : Bool → ℝ), a ≠ b ∧ (∀ n : ℕ, w n = a ∨ w n = b) ∧
        HasLetterFrequency (fun n ↦ decide (w n = b)) f ∧ LinearIndependent ℚ f := by
  constructor
  · intro hw
    have hab2 := ((coven_hedlund_oneSided w).1 hw).2
    obtain ⟨a, b, hab, hrange⟩ := hw.exists_two_letters
    obtain ⟨_, α₀, _, _, _, _, hirr, hfreq, _⟩ := hw.exists_rotation_coding hab hrange
    have := Fintype.ofFinite α
    refine ⟨hab2, a, b, (fun t : Bool ↦ if t then α₀ else 1 - α₀), hab, hrange, ?_,
      linearIndependent_rat_two_of_irrational hirr⟩
    have hcomp := hfreq.comp (fun c : α ↦ decide (c = b))
    have hfn_eq : (fun t : Bool ↦ ∑ c ∈ Finset.univ.filter (fun c : α ↦ decide (c = b) = t),
        if c = b then α₀ else if c = a then 1 - α₀ else 0) =
        (fun t : Bool ↦ if t then α₀ else 1 - α₀) := by
      ext t; cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        rw [Finset.sum_eq_single a]
        · simp [hab]
        · intro c hc hca; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp [hc, hca]
        · intro ha_not; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha_not
          exact absurd ha_not hab
      · simp only [↓reduceIte, decide_eq_true_eq]
        rw [Finset.sum_eq_single b]
        · simp
        · intro c hc hcb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact absurd hc hcb
        · simp
    rwa [hfn_eq] at hcomp
  · rintro ⟨hab2, a, b, f, hab, hrange, hfreq, hli⟩
    have hnot_ep : ¬ IsEventuallyPeriodicOneSided w := fun hep ↦ by
      obtain ⟨p, hp, N₀, hper⟩ := hep
      have hep_bool : IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = b)) :=
        ⟨p, hp, N₀, fun i hi ↦ by dsimp only; rw [hper i hi]⟩
      have hri_bool : HasRationallyIndependentFrequencies (fun n ↦ decide (w n = b)) :=
        hasRationallyIndependentFrequencies_iff.2
          ⟨admitsLetterFrequencies_iff.2 ⟨f, hfreq⟩, by rwa [hfreq.letterFrequency_eq]⟩
      exact not_hasRationallyIndependentFrequencies_of_isEventuallyPeriodicOneSided
        (by decide) hep_bool hri_bool
    exact (coven_hedlund_oneSided w).2 ⟨hnot_ep, hab2⟩

end CovenHedlund

/-! ### 3. Concrete Sturmian Witness: the Infinite Fibonacci Word -/

section FibonacciWitness

private lemma count_true_infSlice_eq_card_filter (w : ℕ → Bool) (N : ℕ) :
    (infSlice w 0 N).count true = ((Finset.range N).filter fun i ↦ w i = true).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [count_infSlice_add_one, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

private lemma fib_sub_goldenRatio_mul_fib (j : ℕ) :
    (Nat.fib j : ℝ) - (1 - 1 / Real.goldenRatio) * (Nat.fib (j + 2) : ℝ) =
      -Real.goldenConj ^ (j + 2) := by
  set α : ℝ := 1 - 1 / Real.goldenRatio
  have hα_eq : α = (-Real.goldenConj) ^ 2 := by
    have hsq := Real.goldenConj_sq
    dsimp only [α]
    rw [one_div, Real.inv_goldenRatio]
    linarith [show (-Real.goldenConj) ^ 2 = Real.goldenConj ^ 2 by ring]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp [hα_eq]
    | 1 =>
      have hsq := Real.goldenConj_sq
      have hcube : Real.goldenConj ^ 3 = 2 * Real.goldenConj + 1 := by
        calc Real.goldenConj ^ 3 = Real.goldenConj * Real.goldenConj ^ 2 := by ring
          _ = Real.goldenConj * (Real.goldenConj + 1) := by rw [hsq]
          _ = Real.goldenConj ^ 2 + Real.goldenConj := by ring
          _ = 2 * Real.goldenConj + 1 := by rw [hsq]; ring
      rw [hα_eq]; norm_num [Nat.fib_add_two]; linarith
    | j + 2 =>
      have h1 := ih j (by omega); have h2 := ih (j + 1) (by omega)
      have hf1 : (Nat.fib (j + 2) : ℝ) = (Nat.fib j : ℝ) + (Nat.fib (j + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := j)
      have hf2 : (Nat.fib (j + 4) : ℝ) = (Nat.fib (j + 2) : ℝ) + (Nat.fib (j + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := j + 2)
      have hsq := Real.goldenConj_sq
      calc (Nat.fib (j + 2) : ℝ) - α * (Nat.fib (j + 2 + 2) : ℝ)
          = ((Nat.fib j : ℝ) - α * (Nat.fib (j + 2) : ℝ)) +
              ((Nat.fib (j + 1) : ℝ) - α * (Nat.fib (j + 1 + 2) : ℝ)) := by
            rw [show j + 2 + 2 = j + 4 from rfl, show j + 1 + 2 = j + 3 from rfl, hf2, hf1]; ring
        _ = -Real.goldenConj ^ (j + 2) + -Real.goldenConj ^ (j + 1 + 2) := by rw [h1, h2]
        _ = -Real.goldenConj ^ (j + 2) * Real.goldenConj ^ 2 := by rw [hsq]; ring
        _ = -Real.goldenConj ^ (j + 2 + 2) := by ring

private lemma fibonacciWord_prefix_count_eq_floor (N : ℕ) :
    ((infSlice List.fibonacciWord 0 N).count true : ℤ) =
      ⌊((N + 1 : ℕ) : ℝ) * (1 - 1 / Real.goldenRatio)⌋ := by
  set α : ℝ := 1 - 1 / Real.goldenRatio
  set r : ℝ := -Real.goldenConj with hr_def
  have hr_pos : 0 < r := by linarith [Real.goldenConj_neg]
  have hr_lt1 : r < 1 := by linarith [Real.neg_one_lt_goldenConj]
  have hr_sq : r ^ 2 = 1 - r := by
    have := Real.goldenConj_sq
    rw [hr_def]; linarith [show (-Real.goldenConj) ^ 2 = Real.goldenConj ^ 2 by ring]
  have hα_eq : α = r ^ 2 := by
    dsimp only [α]; rw [one_div, Real.inv_goldenRatio, ← hr_def, hr_sq]
  have hind : ∀ (n m : ℕ), m ≤ Nat.fib (n + 2) →
      (if Even n then r ^ (n + 2) else r ^ (n + 3)) ≤
        ((m + 1 : ℕ) : ℝ) * α - (((List.fibonacciWordIter n).take m).count true : ℝ) ∧
      ((m + 1 : ℕ) : ℝ) * α - (((List.fibonacciWordIter n).take m).count true : ℝ) ≤
        (if Even n then 1 - r ^ (n + 3) else 1 - r ^ (n + 2)) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm
      match n with
      | 0 =>
        have h2r2 : 2 * r ^ 2 = 1 - r ^ 3 := by nlinarith
        have hev0 : Even 0 := ⟨0, rfl⟩
        simp only [hev0, ↓reduceIte]
        interval_cases m
        · have hc : ((List.fibonacciWordIter 0).take 0).count true = 0 := by decide
          rw [hc, hα_eq]; push_cast; constructor <;> nlinarith
        · have hc : ((List.fibonacciWordIter 0).take 1).count true = 0 := by decide
          rw [hc, hα_eq]; push_cast; constructor <;> nlinarith
      | 1 =>
        have hm2 : m ≤ 2 := by simpa [Nat.fib_add_two] using hm
        have h2r2 : 2 * r ^ 2 = 1 - r ^ 3 := by nlinarith
        have h3r2 : 3 * r ^ 2 - 1 = r ^ 4 := by nlinarith
        simp only [Nat.not_even_one, ↓reduceIte]
        interval_cases m
        · have hc : ((List.fibonacciWordIter 1).take 0).count true = 0 := by decide
          rw [hc, hα_eq]; push_cast; constructor <;> nlinarith
        · have hc : ((List.fibonacciWordIter 1).take 1).count true = 0 := by decide
          rw [hc, hα_eq]; push_cast; constructor <;> nlinarith
        · have hc : ((List.fibonacciWordIter 1).take 2).count true = 1 := by decide
          rw [hc, hα_eq]; push_cast; constructor <;> nlinarith
      | k + 2 =>
        rw [List.fibonacciWordIter_add_two]
        have hev_iff : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
        have hodd_iff : Even (k + 1) ↔ ¬ Even k := by simp [Nat.even_add]
        by_cases hle : m ≤ Nat.fib (k + 3)
        · rw [List.take_append_of_le_length (by rw [List.length_fibonacciWordIter]; exact hle)]
          have hstep := ih (k + 1) (by omega) m hle
          have hr_pow_dec : ∀ a : ℕ, r ^ (a + 2) ≤ r ^ a := fun a ↦ by
            rw [show r ^ (a + 2) = r ^ a * r ^ 2 by ring]
            have : r ^ 2 ≤ 1 := by nlinarith
            nlinarith [pow_nonneg hr_pos.le a]
          by_cases hk : Even k
          · simp only [hev_iff.2 hk, ↓reduceIte]
            simp only [hodd_iff, hk, not_true_eq_false, ↓reduceIte] at hstep
            exact ⟨hstep.1, hstep.2.trans (by linarith [hr_pow_dec (k + 3)])⟩
          · simp only [hev_iff, hk, ↓reduceIte]
            simp only [hodd_iff, hk, not_false_eq_true, ↓reduceIte] at hstep
            exact ⟨(hr_pow_dec (k + 3)).trans hstep.1, hstep.2⟩
        · push Not at hle
          set m' : ℕ := m - Nat.fib (k + 3)
          have hfib_step : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) :=
            Nat.fib_add_two
          have hm'_le : m' ≤ Nat.fib (k + 2) := by omega
          have htake : (List.fibonacciWordIter (k + 1) ++ List.fibonacciWordIter k).take m =
              List.fibonacciWordIter (k + 1) ++ (List.fibonacciWordIter k).take m' := by
            rw [List.take_append, List.length_fibonacciWordIter,
              List.take_of_length_le (by rw [List.length_fibonacciWordIter]; exact hle.le)]
          rw [htake, List.count_append, List.count_true_fibonacciWordIter]
          have hdecomp : ((m + 1 : ℕ) : ℝ) * α -
              ((Nat.fib (k + 1) + ((List.fibonacciWordIter k).take m').count true : ℕ) : ℝ) =
              Real.goldenConj ^ (k + 3) + (((m' + 1 : ℕ) : ℝ) * α -
                (((List.fibonacciWordIter k).take m').count true : ℝ)) := by
            have hf := fib_sub_goldenRatio_mul_fib (k + 1)
            have hm_r : (m : ℝ) = (Nat.fib (k + 3) : ℝ) + (m' : ℝ) := by
              exact_mod_cast (by omega : m = Nat.fib (k + 3) + m')
            push_cast; rw [hm_r]; dsimp only [α]; linarith
          rw [hdecomp]
          have hstep := ih k (by omega) m' hm'_le
          have hpsi_pow : Real.goldenConj ^ (k + 3) = (-1 : ℝ) ^ (k + 3) * r ^ (k + 3) := by
            rw [← mul_pow, hr_def]; ring_nf
          have hdiff_r : r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 4) := by
            calc r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 2) * (1 - r) := by ring
              _ = r ^ (k + 2) * r ^ 2 := by rw [← hr_sq]
              _ = r ^ (k + 4) := by ring
          have hr_pow_dec : r ^ (k + 5) ≤ r ^ (k + 3) := by
            rw [show r ^ (k + 5) = r ^ (k + 3) * r ^ 2 by ring]
            nlinarith [pow_nonneg hr_pos.le (k + 3)]
          by_cases hk : Even k
          · have hneg : (-1 : ℝ) ^ (k + 3) = -1 := by
              obtain ⟨t, rfl⟩ := hk
              rw [show t + t + 3 = 2 * (t + 1) + 1 by omega, pow_add, pow_mul]; norm_num
            rw [hpsi_pow, hneg]; simp only [hev_iff.2 hk, ↓reduceIte, hk] at hstep ⊢
            constructor <;> linarith [pow_nonneg hr_pos.le (k + 3)]
          · have hpos1 : (-1 : ℝ) ^ (k + 3) = 1 := by
              obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.1 hk
              rw [show 2 * t + 1 + 3 = 2 * (t + 2) by omega, pow_mul]; norm_num
            rw [hpsi_pow, hpos1]; simp only [hev_iff, hk, ↓reduceIte] at hstep ⊢
            constructor <;> linarith [pow_nonneg hr_pos.le (k + 3)]
  have hle : N ≤ Nat.fib (N + 2) := by
    induction N with
    | zero => simp [Nat.fib_add_two]
    | succ n ih =>
      cases n with
      | zero => simp [Nat.fib_add_two]
      | succ m =>
        have h1 : Nat.fib (m + 1 + 1 + 2) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) :=
          Nat.fib_add_two
        have h2 : 0 < Nat.fib (m + 2) := Nat.fib_pos.2 (by omega)
        omega
  have hcnt : (infSlice List.fibonacciWord 0 N).count true =
      ((List.fibonacciWordIter N).take N).count true := by
    rw [count_true_infSlice_eq_card_filter, List.card_filter_fibonacciWord_eq_count_take hle]
  obtain ⟨h1, h2⟩ := hind N N hle
  have htight1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) * α -
      ((infSlice List.fibonacciWord 0 N).count true : ℝ) := by
    rw [hcnt]; split_ifs at h1 <;> exact lt_of_lt_of_le (pow_pos hr_pos _) h1
  have htight2 : ((N + 1 : ℕ) : ℝ) * α -
      ((infSlice List.fibonacciWord 0 N).count true : ℝ) < 1 := by
    rw [hcnt]; split_ifs at h2
    · exact lt_of_le_of_lt h2 (by linarith [pow_pos hr_pos (N + 3)])
    · exact lt_of_le_of_lt h2 (by linarith [pow_pos hr_pos (N + 2)])
  push_cast at htight1 htight2
  exact (Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩).symm

/-- **Concrete Sturmian witness**: the infinite Fibonacci word `List.fibonacciWord : ℕ → Bool` is a
Sturmian one-sided word. -/
theorem isSturmianOneSided_fibonacciWord : IsSturmianOneSided List.fibonacciWord := by
  set α : ℝ := 1 - 1 / Real.goldenRatio
  have hnot_ep : ¬ IsEventuallyPeriodicOneSided List.fibonacciWord := by
    rintro ⟨p, hp, N₀, hper⟩
    exact List.fibonacciWord_not_eventually_periodic p hp N₀ hper
  have hbal_true : IsBalancedOnLetter List.fibonacciWord true 1 := by
    rw [isBalancedOnLetter_iff]; intro n i j
    have hslice : ∀ m : ℕ, ((infSlice List.fibonacciWord m n).count true : ℤ) =
        ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ - ⌊((m + 1 : ℕ) : ℝ) * α⌋ := fun m ↦ by
      have hc := count_infSlice_eq_sub List.fibonacciWord true m n
      have h1 := fibonacciWord_prefix_count_eq_floor (m + n)
      have h2 := fibonacciWord_prefix_count_eq_floor m
      dsimp only [α] at *; omega
    rw [hslice i, hslice j]
    have hbd : ∀ m : ℕ, ⌊(n : ℝ) * α⌋ ≤
          ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ - ⌊((m + 1 : ℕ) : ℝ) * α⌋ ∧
        ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ - ⌊((m + 1 : ℕ) : ℝ) * α⌋ ≤ ⌊(n : ℝ) * α⌋ + 1 := fun m ↦ by
      have hsum : ((m + n + 1 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + (n : ℝ) * α := by
        push_cast; ring
      have hlo : ((⌊((m + 1 : ℕ) : ℝ) * α⌋ + ⌊(n : ℝ) * α⌋ : ℤ) : ℝ) ≤
          ((m + n + 1 : ℕ) : ℝ) * α := by
        rw [Int.cast_add]
        linarith [hsum, Int.floor_le (((m + 1 : ℕ) : ℝ) * α), Int.floor_le ((n : ℝ) * α)]
      have hhi : ((m + n + 1 : ℕ) : ℝ) * α <
          ((⌊((m + 1 : ℕ) : ℝ) * α⌋ + ⌊(n : ℝ) * α⌋ + 2 : ℤ) : ℝ) := by
        rw [Int.cast_add, Int.cast_add, Int.cast_two]
        linarith [hsum, Int.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * α),
          Int.lt_floor_add_one ((n : ℝ) * α)]
      have := Int.le_floor.2 hlo; have := Int.floor_lt.2 hhi; omega
    have := hbd i; have := hbd j; omega
  have hbal : IsBalancedWord List.fibonacciWord 1 := isBalancedWord_iff.2 fun b ↦ by
    cases b <;> [exact (isBalancedOnLetter_bool_iff List.fibonacciWord 1).1 hbal_true;
      exact hbal_true]
  exact (isSturmianOneSided_iff_binary_isBalancedWord_and_not_eventually_periodic
    (by decide)).2 ⟨hbal, hnot_ep⟩

end FibonacciWitness
end InfiniteWord
