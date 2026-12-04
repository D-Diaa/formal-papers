module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite-Alphabet Two-Sided Linear Recurrences and Periodic Partitions

This module establishes elementary combinatorial and arithmetic periodicity results for sequences
taking values in a finite alphabet and satisfying a two-sided deterministic linear recurrence on an
integer interval, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Fourier.isPeriodicOnInterval_of_linearRecurrence`: a finite-alphabet sequence
  satisfying a two-sided linear recurrence with nonzero extreme coefficients on a sufficiently long
  interval is periodic on the entire interval with bounded period.
* `PaperLib.Fourier.diff_eq_zero_of_linearRecurrence`: if the lag-`Q` difference of a
  bounded-integer complex sequence satisfies such a recurrence on a sufficiently long interval and
  `Q` is divisible by all admissible periods, then the lag-`Q` difference vanishes identically on
  the interval.
* `PaperLib.Fourier.exists_periodicPartition_of_badSet_card_le`: given a bounded set of exceptional
  indices outside which long gaps exhibit `Q`-periodicity, the domain `[0, N]` admits a partition
  into fewer than `D` intervals on each of which the sequences are `D`-periodic (for any multiple
  `D` of `Q`).
* `PaperLib.Fourier.support_above_badSet_le`: upper bound on the tail support count above each
  exceptional index in terms of the number of remaining exceptional indices.
* `PaperLib.Fourier.sum_inv_card_ge_eq_harmonic`: identity relating the sum of reciprocals of
  upper-tail counts in a finite set of natural numbers to the harmonic sum.
-/

public section

namespace PaperLib.Fourier

private lemma nat_add_sub_int_toNat {n q : ℕ} {j : ℤ} (h : j ≤ (n : ℤ)) :
    Int.toNat (((n + q : ℕ) : ℤ) - j) = Int.toNat ((n : ℤ) - j) + q := by
  omega

private lemma isPeriodicOnInterval_of_linearRecurrence_pos
    {m : ℕ} (hm : 1 ≤ m) {p : ℤ → ℂ} (hp_top : p (m : ℤ) ≠ 0) (hp_bot : p (-(m : ℤ)) ≠ 0)
    {B : Finset ℂ} {u : ℕ → ℂ} {a b : ℕ} (hab : B.card ^ (2 * m) + 2 * m ≤ b - a)
    (hu_mem : ∀ n, a ≤ n → n ≤ b → u n ∈ B)
    (hrec : ∀ n, a + m ≤ n → n + m ≤ b →
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, p j * u (Int.toNat ((n : ℤ) - j)) = 0) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B.card ^ (2 * m) ∧
      ∀ n, a ≤ n → n + q ≤ b → u (n + q) = u n := by
  have hab' : a + B.card ^ (2 * m) + 2 * m ≤ b := by omega
  let f : Fin (B.card ^ (2 * m) + 1) → (Fin (2 * m) → B) := fun i k =>
    ⟨u (a + i.val + k.val), hu_mem _ (by omega) (by omega)⟩
  have hcard : Fintype.card (Fin (2 * m) → B) < Fintype.card (Fin (B.card ^ (2 * m) + 1)) := by
    simp [Fintype.card_pi, Fintype.card_coe]
  obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_or : i₁.val < i₂.val ∨ i₂.val < i₁.val := by
    rcases lt_trichotomy i₁.val i₂.val with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) hne
    · exact Or.inr h
  obtain ⟨j₁, j₂, hjlt, hjfeq⟩ :
      ∃ j₁ j₂ : Fin (B.card ^ (2 * m) + 1), j₁.val < j₂.val ∧ f j₁ = f j₂ := by
    rcases hlt_or with h | h
    · exact ⟨i₁, i₂, h, hfeq⟩
    · exact ⟨i₂, i₁, h, hfeq.symm⟩
  set c : ℕ := a + j₁.val
  set q : ℕ := j₂.val - j₁.val
  have hq1 : 1 ≤ q := by omega
  have hq_le : q ≤ B.card ^ (2 * m) := by omega
  have hc_ge : a ≤ c := by omega
  have hcq_le : c + q + 2 * m ≤ b := by omega
  have hblock : ∀ k : ℕ, k < 2 * m → u (c + k + q) = u (c + k) := by
    intro k hk
    have hcongr := congr_arg (fun g => (g ⟨k, hk⟩ : ℂ)) hjfeq
    have hidx : a + j₂.val + k = c + k + q := by omega
    simpa [f, c, hidx] using hcongr.symm
  have hfwd : ∀ k : ℕ, c + k + q ≤ b → u (c + k + q) = u (c + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkb
      by_cases hk : k < 2 * m
      · exact hblock k hk
      · have hk2m : 2 * m ≤ k := by omega
        set n₁ : ℕ := c + k - m
        have hn₁_lo : a + m ≤ n₁ := by omega
        have hn₁_hi : n₁ + m ≤ b := by omega
        have hn₂_lo : a + m ≤ n₁ + q := by omega
        have hn₂_hi : n₁ + q + m ≤ b := by omega
        have h1 := hrec n₁ hn₁_lo hn₁_hi
        have h2 := hrec (n₁ + q) hn₂_lo hn₂_hi
        have hmem : (-(m : ℤ)) ∈ Finset.Icc (-(m : ℤ)) m := by
          simp
        rw [← Finset.add_sum_erase _ _ hmem] at h1 h2
        have hsum_eq :
            ∑ j ∈ (Finset.Icc (-(m : ℤ)) m).erase (-(m : ℤ)),
              p j * u (Int.toNat (((n₁ + q : ℕ) : ℤ) - j)) =
            ∑ j ∈ (Finset.Icc (-(m : ℤ)) m).erase (-(m : ℤ)),
              p j * u (Int.toNat ((n₁ : ℤ) - j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj_ne : j ≠ -(m : ℤ) := (Finset.mem_erase.mp hj).1
          have hj_icc : -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ) :=
            Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
          have hj_le_n₁ : j ≤ (n₁ : ℤ) := by omega
          rw [nat_add_sub_int_toNat hj_le_n₁]
          set k' : ℕ := Int.toNat ((n₁ : ℤ) - j) - c
          have hk'_eq : Int.toNat ((n₁ : ℤ) - j) = c + k' := by omega
          have hk'_lt : k' < k := by omega
          have hk'_le : c + k' + q ≤ b := by omega
          rw [hk'_eq, ih k' hk'_lt hk'_le]
        have htop1 : Int.toNat ((n₁ : ℤ) - -(m : ℤ)) = c + k := by omega
        have htop2 : Int.toNat (((n₁ + q : ℕ) : ℤ) - -(m : ℤ)) = c + k + q := by omega
        rw [htop1] at h1
        rw [htop2, hsum_eq] at h2
        have hmul : p (-(m : ℤ)) * u (c + k + q) = p (-(m : ℤ)) * u (c + k) := by
          linear_combination h2 - h1
        exact mul_left_cancel₀ hp_bot hmul
  have hbwd : ∀ d : ℕ, d ≤ c - a → u (c - d + q) = u (c - d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hda
      by_cases hd0 : d = 0
      · subst hd0
        simpa using hblock 0 (by omega)
      · have hd1 : 1 ≤ d := by omega
        set n₁ : ℕ := c - d + m
        have hn₁_lo : a + m ≤ n₁ := by omega
        have hn₁_hi : n₁ + m ≤ b := by omega
        have hn₂_lo : a + m ≤ n₁ + q := by omega
        have hn₂_hi : n₁ + q + m ≤ b := by omega
        have h1 := hrec n₁ hn₁_lo hn₁_hi
        have h2 := hrec (n₁ + q) hn₂_lo hn₂_hi
        have hmem : (m : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := by
          simp
        rw [← Finset.add_sum_erase _ _ hmem] at h1 h2
        have hsum_eq :
            ∑ j ∈ (Finset.Icc (-(m : ℤ)) m).erase (m : ℤ),
              p j * u (Int.toNat (((n₁ + q : ℕ) : ℤ) - j)) =
            ∑ j ∈ (Finset.Icc (-(m : ℤ)) m).erase (m : ℤ),
              p j * u (Int.toNat ((n₁ : ℤ) - j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj_ne : j ≠ (m : ℤ) := (Finset.mem_erase.mp hj).1
          have hj_icc : -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ) :=
            Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
          have hj_le_n₁ : j ≤ (n₁ : ℤ) := by omega
          rw [nat_add_sub_int_toNat hj_le_n₁]
          set x : ℕ := Int.toNat ((n₁ : ℤ) - j)
          by_cases hxc : x < c
          · set d' : ℕ := c - x
            have hx_eq : x = c - d' := by omega
            have hd'_lt : d' < d := by omega
            have hd'_le : d' ≤ c - a := by omega
            rw [hx_eq, ih d' hd'_lt hd'_le]
          · set k' : ℕ := x - c
            have hx_eq : x = c + k' := by omega
            have hk'_lt : k' < 2 * m := by omega
            rw [hx_eq, hblock k' hk'_lt]
        have hbot1 : Int.toNat ((n₁ : ℤ) - (m : ℤ)) = c - d := by omega
        have hbot2 : Int.toNat (((n₁ + q : ℕ) : ℤ) - (m : ℤ)) = c - d + q := by omega
        rw [hbot1] at h1
        rw [hbot2, hsum_eq] at h2
        have hmul : p (m : ℤ) * u (c - d + q) = p (m : ℤ) * u (c - d) := by
          linear_combination h2 - h1
        exact mul_left_cancel₀ hp_top hmul
  refine ⟨q, hq1, hq_le, fun n hna hnb => ?_⟩
  by_cases hnc : c ≤ n
  · have h := hfwd (n - c) (by omega)
    have h1 : c + (n - c) = n := by omega
    simpa [h1] using h
  · have h := hbwd (c - n) (by omega)
    have h1 : c - (c - n) = n := by omega
    simpa [h1] using h

/-- A sequence taking values in a finite alphabet `B ⊆ ℂ` and satisfying a two-sided deterministic
linear recurrence of order `m` (with nonzero extreme coefficients) on an interval `[a, b]` of
length at least `|B|^(2m) + 2m` is periodic on `[a, b]` with some period `1 ≤ q ≤ |B|^(2m)`. -/
theorem isPeriodicOnInterval_of_linearRecurrence
    {m : ℕ} {p : ℤ → ℂ} (hp_top : p (m : ℤ) ≠ 0) (hp_bot : p (-(m : ℤ)) ≠ 0)
    {B : Finset ℂ} {u : ℕ → ℂ} {a b : ℕ} (hab : B.card ^ (2 * m) + 2 * m ≤ b - a)
    (hu_mem : ∀ n, a ≤ n → n ≤ b → u n ∈ B)
    (hrec : ∀ n, a + m ≤ n → n + m ≤ b →
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, p j * u (Int.toNat ((n : ℤ) - j)) = 0) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B.card ^ (2 * m) ∧
      ∀ n, a ≤ n → n + q ≤ b → u (n + q) = u n := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, le_rfl, by simp, fun n hna hnb => ?_⟩
    have hzero : ∀ k, a ≤ k → k ≤ b → u k = 0 := by
      intro k hka hkb
      have hk := hrec k (by omega) (by omega)
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, sub_zero,
        Int.toNat_natCast] at hk
      exact (mul_eq_zero.mp hk).resolve_left hp_top
    rw [hzero (n + 1) (by omega) hnb, hzero n hna (by omega)]
  · exact isPeriodicOnInterval_of_linearRecurrence_pos (by omega) hp_top hp_bot hab hu_mem hrec

private lemma periodic_mul_of_periodic {u : ℕ → ℂ} {a b q : ℕ}
    (hper : ∀ n, a ≤ n → n + q ≤ b → u (n + q) = u n) :
    ∀ k n : ℕ, a ≤ n → n + k * q ≤ b → u (n + k * q) = u n := by
  intro k
  induction k with
  | zero =>
    intro n _ _
    simp
  | succ k ih =>
    intro n hna hnb
    have hidx : n + (k + 1) * q = (n + k * q) + q := by ring
    have hstep : u ((n + k * q) + q) = u (n + k * q) := hper (n + k * q) (by omega) (by omega)
    rw [hidx, hstep, ih n hna (by omega)]

private lemma diff_eq_zero_of_periodic_bounded {f : ℕ → ℤ} {M_R Q N a b : ℕ}
    (hQ_pos : 0 < Q) (ha : Q + 1 ≤ a) (hb : b ≤ N)
    (hf_bdd : ∀ n ∈ Finset.Icc 1 N, (f n).natAbs ≤ M_R)
    (hper : ∀ n, a ≤ n → n + Q ≤ b → f n - f (n + Q) = f (n - Q) - f n)
    (hlen : (4 * M_R + 2) * Q ≤ b - a) :
    ∀ n, a ≤ n → n ≤ b → f (n - Q) = f n := by
  have hshift : ∀ j n : ℕ, a ≤ n → n + j * Q ≤ b →
      f (n + j * Q - Q) - f (n + j * Q) = f (n - Q) - f n := by
    intro j
    induction j with
    | zero =>
      intro n _ _
      simp
    | succ j ih =>
      intro n hna hnb
      have hidx : n + (j + 1) * Q = (n + j * Q) + Q := by ring
      have hsub : n + (j + 1) * Q - Q = n + j * Q := by omega
      rw [hsub, hidx, hper (n + j * Q) (by omega) (by omega), ih n hna (by omega)]
  have htelescope : ∀ j n : ℕ, a ≤ n → n + j * Q ≤ b →
      f (n - Q) - f (n + j * Q) = ((j + 1 : ℕ) : ℤ) * (f (n - Q) - f n) := by
    intro j
    induction j with
    | zero =>
      intro n _ _
      simp
    | succ j ih =>
      intro n hna hnb
      have hidx : n + (j + 1) * Q = (n + j * Q) + Q := by ring
      have hprev := ih n hna (by omega)
      have hst := hshift (j + 1) n hna hnb
      have hsub : n + (j + 1) * Q - Q = n + j * Q := by omega
      rw [hsub] at hst
      push_cast at hprev ⊢
      linarith
  have hfwd_zero : ∀ n : ℕ, a ≤ n → n + (2 * M_R) * Q ≤ b → f (n - Q) = f n := by
    intro n hna hnb
    have htel := htelescope (2 * M_R) n hna hnb
    have h1 : (f (n - Q)).natAbs ≤ M_R := hf_bdd (n - Q) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 : (f (n + (2 * M_R) * Q)).natAbs ≤ M_R :=
      hf_bdd (n + (2 * M_R) * Q) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have habs : (f (n - Q) - f (n + (2 * M_R) * Q)).natAbs ≤ 2 * M_R := by omega
    rw [htel, Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hd0 : (f (n - Q) - f n).natAbs = 0 := by
      by_contra hne
      have h1' : 1 ≤ (f (n - Q) - f n).natAbs := Nat.one_le_iff_ne_zero.mpr hne
      have h2' : 2 * M_R + 1 ≤ (2 * M_R + 1) * (f (n - Q) - f n).natAbs :=
        Nat.le_mul_of_pos_right _ h1'
      omega
    have hdiff0 : f (n - Q) - f n = 0 := Int.natAbs_eq_zero.mp hd0
    omega
  intro n hna hnb
  set r : ℕ := 2 * M_R + 1
  have h2Mr_le : (2 * M_R) * Q ≤ r * Q := Nat.mul_le_mul_right Q (by omega)
  by_cases hright : n + r * Q ≤ b
  · exact hfwd_zero n hna (by omega)
  · have hleft : a + r * Q ≤ n := by
      have h2r : 2 * (r * Q) ≤ b - a := by
        have : 2 * (r * Q) = (4 * M_R + 2) * Q := by ring
        omega
      omega
    set n₀ : ℕ := n - r * Q
    have hn₀_a : a ≤ n₀ := by omega
    have hn₀_eq : n₀ + r * Q = n := by omega
    have hstep := hshift r n₀ hn₀_a (by omega)
    rw [hn₀_eq] at hstep
    have h0 : f (n₀ - Q) = f n₀ := hfwd_zero n₀ hn₀_a (by omega)
    omega

/-- If the lag-`Q` difference of a complex sequence with integer coordinates bounded by `M_R`
takes values in a finite alphabet `B` and satisfies a two-sided deterministic linear recurrence
of order `m` on an interval `[a, b]` of length at least `max(|B|^(2m) + 2m, (4 M_R + 2) Q)`,
and `Q` is divisible by every period `1 ≤ q ≤ |B|^(2m)`, then the lag-`Q` difference vanishes
identically on `[a, b]`. -/
theorem diff_eq_zero_of_linearRecurrence
    {m : ℕ} {p : ℤ → ℂ} (hp_top : p (m : ℤ) ≠ 0) (hp_bot : p (-(m : ℤ)) ≠ 0)
    {R : Finset ℤ} {M_R : ℕ} (hMR : ∀ r ∈ R, r.natAbs ≤ M_R)
    {Q : ℕ} (hQ_pos : 0 < Q)
    {B : Finset ℂ}
    (hQ_dvd : ∀ q : ℕ, 1 ≤ q → q ≤ B.card ^ (2 * m) → q ∣ Q)
    {N : ℕ} {A B_seq : ℕ → ℤ}
    (hA : ∀ n ∈ Finset.Icc 1 N, A n ∈ R)
    (hB : ∀ n ∈ Finset.Icc 1 N, B_seq n ∈ R)
    {a b : ℕ} (ha : Q + 1 ≤ a) (hb : b ≤ N)
    (hlen : max (B.card ^ (2 * m) + 2 * m) ((4 * M_R + 2) * Q) ≤ b - a)
    (hu_mem : ∀ n, a ≤ n → n ≤ b →
      (((A (n - Q) : ℂ) - (B_seq (n - Q) : ℂ) * Complex.I) / 2 -
        ((A n : ℂ) - (B_seq n : ℂ) * Complex.I) / 2) ∈ B)
    (hrec : ∀ n, a + m ≤ n → n + m ≤ b →
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
        p j *
          (((A (Int.toNat ((n : ℤ) - j) - Q) : ℂ) -
              (B_seq (Int.toNat ((n : ℤ) - j) - Q) : ℂ) * Complex.I) / 2 -
            ((A (Int.toNat ((n : ℤ) - j)) : ℂ) -
              (B_seq (Int.toNat ((n : ℤ) - j)) : ℂ) * Complex.I) / 2) = 0) :
    ∀ n, a ≤ n → n ≤ b → A (n - Q) = A n ∧ B_seq (n - Q) = B_seq n := by
  let u : ℕ → ℂ := fun n =>
    (((A (n - Q) : ℂ) - (B_seq (n - Q) : ℂ) * Complex.I) / 2 -
      ((A n : ℂ) - (B_seq n : ℂ) * Complex.I) / 2)
  have hlen1 : B.card ^ (2 * m) + 2 * m ≤ b - a := le_trans (le_max_left _ _) hlen
  have hlen2 : (4 * M_R + 2) * Q ≤ b - a := le_trans (le_max_right _ _) hlen
  obtain ⟨q, hq1, hq_le, hq_per⟩ :=
    isPeriodicOnInterval_of_linearRecurrence hp_top hp_bot hlen1 hu_mem hrec
  obtain ⟨k, hk⟩ := hQ_dvd q hq1 hq_le
  have hkq : k * q = Q := by linarith
  have hQ_per : ∀ n, a ≤ n → n + Q ≤ b → u (n + Q) = u n := by
    intro n hna hnb
    rw [← hkq] at hnb ⊢
    exact periodic_mul_of_periodic hq_per k n hna hnb
  have hu_re : ∀ n, (u n).re = ((A (n - Q) : ℝ) - (A n : ℝ)) / 2 := by
    intro n
    simp [u]
    ring
  have hu_im : ∀ n, (u n).im = -(((B_seq (n - Q) : ℝ) - (B_seq n : ℝ)) / 2) := by
    intro n
    simp [u]
    ring
  have hA_per : ∀ n, a ≤ n → n + Q ≤ b → A n - A (n + Q) = A (n - Q) - A n := by
    intro n hna hnb
    have hre := congr_arg Complex.re (hQ_per n hna hnb)
    rw [hu_re, hu_re, Nat.add_sub_cancel] at hre
    have hreal : (A n : ℝ) - (A (n + Q) : ℝ) = (A (n - Q) : ℝ) - (A n : ℝ) := by linarith
    exact_mod_cast hreal
  have hB_per : ∀ n, a ≤ n → n + Q ≤ b → B_seq n - B_seq (n + Q) = B_seq (n - Q) - B_seq n := by
    intro n hna hnb
    have him := congr_arg Complex.im (hQ_per n hna hnb)
    rw [hu_im, hu_im, Nat.add_sub_cancel] at him
    have hreal : (B_seq n : ℝ) - (B_seq (n + Q) : ℝ) = (B_seq (n - Q) : ℝ) - (B_seq n : ℝ) := by
      linarith
    exact_mod_cast hreal
  have hA_zero := diff_eq_zero_of_periodic_bounded hQ_pos ha hb
    (fun n hn => hMR _ (hA n hn)) hA_per hlen2
  have hB_zero := diff_eq_zero_of_periodic_bounded hQ_pos ha hb
    (fun n hn => hMR _ (hB n hn)) hB_per hlen2
  intro n hna hnb
  exact ⟨hA_zero n hna hnb, hB_zero n hna hnb⟩

private lemma exists_bracket_of_orderEmb {k : ℕ} (u : Fin (k + 1) ↪o ℕ) (z : ℕ)
    (hlo : u 0 ≤ z) (hhi : z < u (Fin.last k)) :
    ∃ i : Fin k, u i.castSucc ≤ z ∧ z < u i.succ := by
  induction k with
  | zero =>
    simp [Fin.last] at hhi
    omega
  | succ k ih =>
    by_cases hcmp : u (Fin.last k).castSucc ≤ z
    · exact ⟨Fin.last k, hcmp, hhi⟩
    · let castEmb : Fin (k + 1) ↪o Fin (k + 2) :=
        ⟨Fin.castSuccEmb, fun {_ _} => Iff.rfl⟩
      let u' : Fin (k + 1) ↪o ℕ := castEmb.trans u
      have hlo' : u' 0 ≤ z := hlo
      have hhi' : z < u' (Fin.last k) := by
        change z < u (Fin.last k).castSucc
        omega
      obtain ⟨i, hi1, hi2⟩ := ih u' hlo' hhi'
      exact ⟨i.castSucc, hi1, hi2⟩

private lemma orderEmb_zero_eq_of_min {s : Finset ℕ} {n : ℕ} (hcard : s.card = n + 1)
    {m : ℕ} (hm : m ∈ s) (hmin : ∀ x ∈ s, m ≤ x) :
    s.orderEmbOfFin hcard 0 = m := by
  have hmem : s.orderEmbOfFin hcard 0 ∈ s := Finset.orderEmbOfFin_mem s hcard 0
  have hge : m ≤ s.orderEmbOfFin hcard 0 := hmin _ hmem
  obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), s.orderEmbOfFin hcard r = m := by
    have hrng := Finset.range_orderEmbOfFin s hcard
    have : m ∈ Set.range (s.orderEmbOfFin hcard) := by
      rw [hrng]
      exact hm
    exact this
  have hle : s.orderEmbOfFin hcard 0 ≤ m := by
    rw [← hr]
    exact (s.orderEmbOfFin hcard).monotone (Fin.zero_le r)
  omega

private lemma orderEmb_last_eq_of_max {s : Finset ℕ} {n : ℕ} (hcard : s.card = n + 1)
    {M : ℕ} (hM : M ∈ s) (hmax : ∀ x ∈ s, x ≤ M) :
    s.orderEmbOfFin hcard (Fin.last n) = M := by
  have hmem : s.orderEmbOfFin hcard (Fin.last n) ∈ s :=
    Finset.orderEmbOfFin_mem s hcard (Fin.last n)
  have hle : s.orderEmbOfFin hcard (Fin.last n) ≤ M := hmax _ hmem
  obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), s.orderEmbOfFin hcard r = M := by
    have hrng := Finset.range_orderEmbOfFin s hcard
    have : M ∈ Set.range (s.orderEmbOfFin hcard) := by
      rw [hrng]
      exact hM
    exact this
  have hge : M ≤ s.orderEmbOfFin hcard (Fin.last n) := by
    rw [← hr]
    exact (s.orderEmbOfFin hcard).monotone (Fin.le_last r)
  omega

/-- Given a finite bad set `T ⊆ [Q + m + 1, N - m]` outside which every long gap exhibits
`Q`-periodicity, and a multiple `D ≥ 2` of `Q` exceeding `(Q + 2m + 1) + |T| + (|T| + 1)(L₀ + 2)`,
there exists a partition `0 = s_0 < s_1 < ⋯ < s_L = N + 1` with `1 ≤ L < D` such that `A` and
`B_seq` are `D`-periodic on every interval `[s_j, s_{j+1})`. -/
theorem exists_periodicPartition_of_badSet_card_le
    {Q D L₀ m N : ℕ} (hQ_pos : 0 < Q) (hQ_dvd : Q ∣ D) (hD2 : 2 ≤ D)
    {A B_seq : ℕ → ℤ} {T : Finset ℕ}
    (hT_sub : ∀ t ∈ T, Q + m + 1 ≤ t ∧ t ≤ N - m)
    (hgap : ∀ c d : ℕ, Q + m ≤ c → d ≤ N - m + 1 →
      (∀ t ∈ T, ¬ (c < t ∧ t < d)) →
      L₀ + 2 ≤ d - c + 2 * m →
      ∀ n : ℕ, c + 1 ≤ n → n + Q < d → A (n + Q) = A n ∧ B_seq (n + Q) = B_seq n)
    (hD_big : (Q + 2 * m + 1) + T.card + (T.card + 1) * (L₀ + 2) < D) :
    ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
      ∃ s : Fin (L + 1) → ℕ,
        StrictMono s ∧
        s 0 = 0 ∧
        s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
        ∀ j : Fin L,
          (∀ n : ℕ, s j.castSucc ≤ n → n + D < s j.succ → A (n + D) = A n) ∧
          (∀ n : ℕ, 1 ≤ n → s j.castSucc ≤ n → n + D < s j.succ → B_seq (n + D) = B_seq n) := by
  by_cases hN_small : N < Q + 2 * m + 1
  · refine ⟨N + 1, by omega, by omega, fun i => i.val, ?_, rfl, rfl, fun j => ?_⟩
    · intro i₁ i₂ h
      exact h
    · refine ⟨fun n hn1 hn2 => ?_, fun n _ hn1 hn2 => ?_⟩
      · exfalso
        change j.val ≤ n at hn1
        change n + D < j.val + 1 at hn2
        omega
      · exfalso
        change j.val ≤ n at hn1
        change n + D < j.val + 1 at hn2
        omega
  · have hN_big : Q + 2 * m + 1 ≤ N := by omega
    let U : Finset ℕ := insert (Q + m) (insert (N - m + 1) T)
    have hQm_not_T : Q + m ∉ T := by
      intro h
      have := (hT_sub _ h).1
      omega
    have hNm_not_T : N - m + 1 ∉ T := by
      intro h
      have := (hT_sub _ h).2
      omega
    have hQm_ne_Nm : Q + m ≠ N - m + 1 := by omega
    have hU_card : U.card = (T.card + 1) + 1 := by
      dsimp [U]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hNm_not_T]
      · simp [Finset.mem_insert, hQm_ne_Nm, hQm_not_T]
    let k : ℕ := T.card + 1
    let u : Fin (k + 1) ↪o ℕ := U.orderEmbOfFin hU_card
    have hu0 : u 0 = Q + m := by
      apply orderEmb_zero_eq_of_min hU_card
      · simp [U]
      · intro x hx
        simp only [U, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact le_rfl
        · omega
        · have := (hT_sub x hx).1
          omega
    have hu_last : u (Fin.last k) = N - m + 1 := by
      apply orderEmb_last_eq_of_max hU_card
      · simp [U]
      · intro x hx
        simp only [U, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · omega
        · exact le_rfl
        · have := (hT_sub x hx).2
          omega
    let P_pre : Finset ℕ := Finset.Icc 0 (Q + m)
    let P_suf : Finset ℕ := Finset.Icc (N - m + 1) (N + 1)
    let G : Fin k → Finset ℕ := fun i =>
      if L₀ + 2 ≤ u i.succ - u i.castSucc + 2 * m then {u i.castSucc + 1}
      else Finset.Ico (u i.castSucc + 1) (u i.succ)
    let P : Finset ℕ := ((P_pre ∪ P_suf) ∪ T) ∪ Finset.univ.biUnion G
    have h0_P : 0 ∈ P := by
      simp [P, P_pre]
    have hN1_P : N + 1 ∈ P := by
      have : N - m + 1 ≤ N + 1 := by omega
      simp [P, P_suf, this]
    have hU_sub_P : U ⊆ P := by
      intro x hx
      simp only [U, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · simp [P, P_pre]
      · have : N - m + 1 ≤ N + 1 := by omega
        simp [P, P_suf, this]
      · simp [P, hx]
    have hP_le_N1 : ∀ x ∈ P, x ≤ N + 1 := by
      intro x hx
      simp only [P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with ((hx | hx) | hx) | ⟨i, hi⟩
      · simp only [P_pre, Finset.mem_Icc] at hx
        omega
      · simp only [P_suf, Finset.mem_Icc] at hx
        omega
      · have := (hT_sub x hx).2
        omega
      · have hci_lt_di : u i.castSucc < u i.succ := u.strictMono i.castSucc_lt_succ
        have hdi_le : u i.succ ≤ N - m + 1 := by
          rw [← hu_last]
          exact u.monotone (Fin.le_last i.succ)
        dsimp [G] at hi
        split_ifs at hi with hlong
        · simp only [Finset.mem_singleton] at hi
          omega
        · simp only [Finset.mem_Ico] at hi
          omega
    have hG_card : ∀ i : Fin k, (G i).card ≤ L₀ + 2 := by
      intro i
      dsimp [G]
      split_ifs with hlong
      · simp
      · simp only [Nat.card_Ico]
        omega
    have hP_card_le : P.card ≤ (Q + 2 * m + 2) + T.card + (T.card + 1) * (L₀ + 2) := by
      have h1 : P.card ≤ ((P_pre ∪ P_suf) ∪ T).card + (Finset.univ.biUnion G).card :=
        Finset.card_union_le _ _
      have h2 : ((P_pre ∪ P_suf) ∪ T).card ≤ (P_pre ∪ P_suf).card + T.card :=
        Finset.card_union_le _ _
      have h3 : (P_pre ∪ P_suf).card ≤ P_pre.card + P_suf.card := Finset.card_union_le _ _
      have hpre : P_pre.card = Q + m + 1 := by simp [P_pre]
      have hsuf : P_suf.card = m + 1 := by
        simp only [P_suf, Nat.card_Icc]
        omega
      have hbi : (Finset.univ.biUnion G).card ≤ (T.card + 1) * (L₀ + 2) := by
        calc (Finset.univ.biUnion G).card
            ≤ ∑ i : Fin k, (G i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, (L₀ + 2) := Finset.sum_le_sum (fun i _ => hG_card i)
          _ = (T.card + 1) * (L₀ + 2) := by simp [k]
      omega
    have hP_ge2 : 2 ≤ P.card := by
      have hsub : ({0, N + 1} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0_P
        · exact hN1_P
      have h2 : ({0, N + 1} : Finset ℕ).card = 2 := by
        rw [Finset.card_pair]
        omega
      exact h2 ▸ Finset.card_le_card hsub
    set L : ℕ := P.card - 1
    have hL1 : 1 ≤ L := by omega
    have hLD : L < D := by omega
    have hLcard : P.card = L + 1 := by omega
    let s : Fin (L + 1) ↪o ℕ := P.orderEmbOfFin hLcard
    have hs0 : s 0 = 0 :=
      orderEmb_zero_eq_of_min hLcard h0_P (fun x _ => Nat.zero_le x)
    have hsL : s ⟨L, Nat.lt_succ_self L⟩ = N + 1 :=
      orderEmb_last_eq_of_max hLcard hN1_P hP_le_N1
    have hc1_mem_P : ∀ i : Fin k, u i.castSucc + 1 ∈ P := by
      intro i
      have hlt : u i.castSucc < u i.succ := u.strictMono i.castSucc_lt_succ
      by_cases heq : u i.castSucc + 1 = u i.succ
      · rw [heq]
        exact hU_sub_P (Finset.orderEmbOfFin_mem U hU_card i.succ)
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        dsimp [G]
        split_ifs with hlong
        · simp
        · simp only [Finset.mem_Ico]
          omega
    have hno_between : ∀ (j : Fin L) (z : ℕ), s j.castSucc < z → z < s j.succ → z ∉ P := by
      intro j z h1 h2 hz
      have hrng := Finset.range_orderEmbOfFin P hLcard
      have : z ∈ Set.range s := by
        dsimp [s]
        rw [hrng]
        exact hz
      obtain ⟨r, rfl⟩ := this
      have hr1 : j.castSucc < r := s.lt_iff_lt.mp h1
      have hr2 : r < j.succ := s.lt_iff_lt.mp h2
      have : j.val < r.val := hr1
      have : r.val < j.val + 1 := hr2
      omega
    have hper_D : ∀ (j : Fin L) (n : ℕ), s j.castSucc ≤ n → n + D < s j.succ →
        A (n + D) = A n ∧ B_seq (n + D) = B_seq n := by
      intro j n hn1 hn2
      have hx1_not_P : s j.castSucc + 1 ∉ P := hno_between j (s j.castSucc + 1) (by omega)
        (by omega)
      have hx_ge : Q + m ≤ s j.castSucc := by
        by_contra hlt
        push Not at hlt
        apply hx1_not_P
        have : s j.castSucc + 1 ∈ P_pre := by
          simp only [P_pre, Finset.mem_Icc]
          omega
        simp [P, this]
      have hx1_lt : s j.castSucc + 1 < N - m + 1 := by
        by_contra hge
        push Not at hge
        apply hx1_not_P
        have hsj_le : s j.succ ≤ N + 1 := hP_le_N1 _ (Finset.orderEmbOfFin_mem P hLcard j.succ)
        have : s j.castSucc + 1 ∈ P_suf := by
          simp only [P_suf, Finset.mem_Icc]
          omega
        simp [P, this]
      obtain ⟨i, hi_lo, hi_hi⟩ := exists_bracket_of_orderEmb u (s j.castSucc + 1)
        (by rw [hu0]; omega) (by rw [hu_last]; exact hx1_lt)
      have hci_lt_x1 : u i.castSucc < s j.castSucc + 1 := by
        by_contra hle
        have heq : s j.castSucc + 1 = u i.castSucc := by omega
        exact hx1_not_P (heq ▸ hU_sub_P (Finset.orderEmbOfFin_mem U hU_card i.castSucc))
      have hci1_le_x : u i.castSucc + 1 ≤ s j.castSucc := by
        by_contra hlt
        have heq : s j.castSucc = u i.castSucc := by omega
        exact hx1_not_P (heq ▸ hc1_mem_P i)
      have hy_le_di : s j.succ ≤ u i.succ := by
        have hdi_P : u i.succ ∈ P := hU_sub_P (Finset.orderEmbOfFin_mem U hU_card i.succ)
        have hrng := Finset.range_orderEmbOfFin P hLcard
        have : u i.succ ∈ Set.range s := by
          dsimp [s]
          rw [hrng]
          exact hdi_P
        obtain ⟨r, hr⟩ := this
        have hlt_r : j.castSucc < r := by
          apply s.lt_iff_lt.mp
          rw [hr]
          omega
        have hle_r : j.succ ≤ r := by
          change j.val + 1 ≤ r.val
          change j.val < r.val at hlt_r
          omega
        rw [← hr]
        exact s.monotone hle_r
      have hlong : L₀ + 2 ≤ u i.succ - u i.castSucc + 2 * m := by
        by_contra hshort
        apply hx1_not_P
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        dsimp [G]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hshort)]
        simp only [Finset.mem_Ico]
        omega
      have hnoT : ∀ t ∈ T, ¬ (u i.castSucc < t ∧ t < u i.succ) := by
        intro t ht ⟨ht1, ht2⟩
        have htU : t ∈ U := by simp [U, ht]
        have hrng := Finset.range_orderEmbOfFin U hU_card
        have : t ∈ Set.range u := by
          dsimp [u]
          rw [hrng]
          exact htU
        obtain ⟨r, rfl⟩ := this
        have hr1 : i.castSucc < r := u.lt_iff_lt.mp ht1
        have hr2 : r < i.succ := u.lt_iff_lt.mp ht2
        have : i.val < r.val := hr1
        have : r.val < i.val + 1 := hr2
        omega
      have hci_ge : Q + m ≤ u i.castSucc := by
        rw [← hu0]
        exact u.monotone (Fin.zero_le i.castSucc)
      have hdi_le : u i.succ ≤ N - m + 1 := by
        rw [← hu_last]
        exact u.monotone (Fin.le_last i.succ)
      have hstep : ∀ k : ℕ, Q ∣ k → n + k < u i.succ →
          A (n + k) = A n ∧ B_seq (n + k) = B_seq n := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hQk hnk
          by_cases hk0 : k = 0
          · subst hk0
            simp
          · have hQk_le : Q ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hQk
            have hk_sub_lt : k - Q < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) hQ_pos
            have hQ_sub : Q ∣ k - Q := Nat.dvd_sub hQk dvd_rfl
            have hprev := ih (k - Q) hk_sub_lt hQ_sub (by omega)
            have hq := hgap (u i.castSucc) (u i.succ) hci_ge hdi_le hnoT hlong
              (n + (k - Q)) (by omega) (by omega)
            have hidx : n + (k - Q) + Q = n + k := by omega
            rw [hidx] at hq
            exact ⟨hq.1.trans hprev.1, hq.2.trans hprev.2⟩
      exact hstep D hQ_dvd (by omega)
    refine ⟨L, hL1, hLD, s, s.strictMono, hs0, hsL, fun j => ?_⟩
    exact ⟨fun n hn1 hn2 => (hper_D j n hn1 hn2).1,
      fun n _ hn1 hn2 => (hper_D j n hn1 hn2).2⟩

/-- Upper bound on the number of elements of `S ⊆ (-∞, N + Q + m]` lying at or above any
exceptional index `t ∈ T`, when `S` avoids every sufficiently long gap between consecutive
elements of `T ∪ {N - m + 1}`. -/
theorem support_above_badSet_le
    {Q L₀ m N : ℕ} {S : Finset ℤ} {T : Finset ℕ}
    (hS_top : ∀ n ∈ S, n ≤ (N : ℤ) + Q + m)
    (hT_sub : ∀ t ∈ T, Q + m + 1 ≤ t ∧ t ≤ N - m)
    (hgap : ∀ c d : ℕ, Q + m + 1 ≤ c → d ≤ N - m + 1 →
      (∀ t ∈ T, ¬ (c < t ∧ t < d)) →
      L₀ + 2 ≤ d - c + 2 * m →
      ∀ n : ℕ, c < n → n < d → (n : ℤ) ∉ S) :
    ∀ t ∈ T,
      ({n ∈ S | (t : ℤ) ≤ n}.card : ℕ) ≤
        (L₀ + Q + 2 * m + 2) * ({u ∈ T | t ≤ u}.card) := by
  intro t ht
  have ht_bounds := hT_sub t ht
  let Tt : Finset ℕ := {u ∈ T | t ≤ u}
  have ht_Tt : t ∈ Tt := by simp [Tt, ht]
  let k : ℕ := Tt.card
  have hk_pos : 1 ≤ k := Finset.one_le_card.mpr ⟨t, ht_Tt⟩
  let U : Finset ℕ := insert (N - m + 1) Tt
  have hNm_not_Tt : N - m + 1 ∉ Tt := by
    intro h
    have h1 := (hT_sub _ (Finset.mem_filter.mp h).1).2
    omega
  have hU_card : U.card = k + 1 := by
    dsimp [U, k]
    exact Finset.card_insert_of_notMem hNm_not_Tt
  let v : Fin (k + 1) ↪o ℕ := U.orderEmbOfFin hU_card
  have hv0 : v 0 = t := by
    apply orderEmb_zero_eq_of_min hU_card
    · simp [U, ht_Tt]
    · intro x hx
      simp only [U, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · omega
      · exact (Finset.mem_filter.mp hx).2
  have hv_last : v (Fin.last k) = N - m + 1 := by
    apply orderEmb_last_eq_of_max hU_card
    · simp [U]
    · intro x hx
      simp only [U, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · have := (hT_sub x (Finset.mem_filter.mp hx).1).2
        omega
  let Tail : Finset ℕ := Finset.Icc (N - m + 1) (N + Q + m)
  let G : Fin k → Finset ℕ := fun i =>
    if L₀ + 2 ≤ v i.succ - v i.castSucc + 2 * m then {v i.castSucc}
    else Finset.Ico (v i.castSucc) (v i.succ)
  let Cover : Finset ℕ := Tail ∪ Finset.univ.biUnion G
  have hsub : {n ∈ S | (t : ℤ) ≤ n} ⊆ Cover.image (fun x : ℕ => (x : ℤ)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnS, htn⟩
    set x : ℕ := n.toNat
    have hx_eq : (x : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have htx : t ≤ x := by omega
    have hx_top : x ≤ N + Q + m := by
      have := hS_top n hnS
      omega
    refine Finset.mem_image.mpr ⟨x, ?_, hx_eq⟩
    by_cases htail : N - m + 1 ≤ x
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨htail, hx_top⟩)
    · apply Finset.mem_union_right
      obtain ⟨i, hi_lo, hi_hi⟩ := exists_bracket_of_orderEmb v x
        (by rw [hv0]; exact htx) (by rw [hv_last]; omega)
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      dsimp [G]
      split_ifs with hlong
      · simp only [Finset.mem_singleton]
        by_contra hne
        have hci_lt_x : v i.castSucc < x := by omega
        have hci_ge : Q + m + 1 ≤ v i.castSucc := by
          have : t ≤ v i.castSucc := by
            rw [← hv0]
            exact v.monotone (Fin.zero_le i.castSucc)
          omega
        have hdi_le : v i.succ ≤ N - m + 1 := by
          rw [← hv_last]
          exact v.monotone (Fin.le_last i.succ)
        have hnoT : ∀ w ∈ T, ¬ (v i.castSucc < w ∧ w < v i.succ) := by
          intro w hw ⟨hw1, hw2⟩
          have htw : t ≤ w := by
            have : t ≤ v i.castSucc := by
              rw [← hv0]
              exact v.monotone (Fin.zero_le i.castSucc)
            omega
          have hwU : w ∈ U := by
            simp [U, Tt, hw, htw]
          have hrng := Finset.range_orderEmbOfFin U hU_card
          have : w ∈ Set.range v := by
            dsimp [v]
            rw [hrng]
            exact hwU
          obtain ⟨r, rfl⟩ := this
          have hr1 : i.castSucc < r := v.lt_iff_lt.mp hw1
          have hr2 : r < i.succ := v.lt_iff_lt.mp hw2
          have : i.val < r.val := hr1
          have : r.val < i.val + 1 := hr2
          omega
        have hnotS := hgap (v i.castSucc) (v i.succ) hci_ge hdi_le hnoT hlong x hci_lt_x hi_hi
        exact hnotS (hx_eq ▸ hnS)
      · exact Finset.mem_Ico.mpr ⟨hi_lo, hi_hi⟩
  have hG_card : ∀ i : Fin k, (G i).card ≤ L₀ + 1 := by
    intro i
    dsimp [G]
    split_ifs with hlong
    · simp
    · simp only [Nat.card_Ico]
      omega
  have hTail_card : Tail.card = Q + 2 * m := by
    simp only [Tail, Nat.card_Icc]
    omega
  have hCover_card : Cover.card ≤ (Q + 2 * m) + k * (L₀ + 1) := by
    calc Cover.card
        ≤ Tail.card + (Finset.univ.biUnion G).card := Finset.card_union_le _ _
      _ ≤ (Q + 2 * m) + ∑ i : Fin k, (G i).card := by
          rw [hTail_card]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (Q + 2 * m) + ∑ _i : Fin k, (L₀ + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hG_card i)) _
      _ = (Q + 2 * m) + k * (L₀ + 1) := by simp
  calc ({n ∈ S | (t : ℤ) ≤ n}.card : ℕ)
      ≤ (Cover.image (fun x : ℕ => (x : ℤ))).card := Finset.card_le_card hsub
    _ ≤ Cover.card := Finset.card_image_le
    _ ≤ (Q + 2 * m) + k * (L₀ + 1) := hCover_card
    _ ≤ k * (Q + 2 * m) + k * (L₀ + 1) := by
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hk_pos) _
    _ ≤ (L₀ + Q + 2 * m + 2) * k := by
        nlinarith

/-- For any finite set `T ⊆ ℕ`, summing the reciprocals of the upper-tail cardinalities
`|{u ∈ T | t ≤ u}|` over `t ∈ T` equals the harmonic sum `∑_{k=1}^{|T|} 1/k`. -/
theorem sum_inv_card_ge_eq_harmonic (T : Finset ℕ) :
    ∑ t ∈ T, (1 : ℝ) / ({u ∈ T | t ≤ u}.card : ℝ) =
      ∑ k ∈ Finset.Icc 1 T.card, (1 : ℝ) / (k : ℝ) := by
  suffices h : ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n →
      ∑ t ∈ S, (1 : ℝ) / ({u ∈ S | t ≤ u}.card : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) from h T.card T rfl
  intro n
  induction n with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero.mp hS]
    simp
  | succ n ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m : ℕ := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    set S' : Finset ℕ := S.erase m
    have hS'_card : S'.card = n := by
      change (S.erase m).card = n
      rw [Finset.card_erase_of_mem hm_mem]
      omega
    have hm_filter : {u ∈ S | m ≤ u} = S := by
      ext u
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hu
      exact Finset.min'_le S u hu
    have hrest : ∀ t ∈ S', {u ∈ S | t ≤ u} = {u ∈ S' | t ≤ u} := by
      intro t ht
      have ht_ne : t ≠ m := (Finset.mem_erase.mp ht).1
      have ht_mem : t ∈ S := (Finset.mem_erase.mp ht).2
      have hm_lt_t : m < t := lt_of_le_of_ne (Finset.min'_le S t ht_mem) ht_ne.symm
      ext u
      simp only [Finset.mem_filter, S', Finset.mem_erase]
      constructor
      · rintro ⟨huS, htu⟩
        exact ⟨⟨by omega, huS⟩, htu⟩
      · rintro ⟨⟨_, huS⟩, htu⟩
        exact ⟨huS, htu⟩
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_Icc : n + 1 ∉ Finset.Icc 1 n := by
      simp
    rw [← Finset.add_sum_erase _ _ hm_mem, hm_filter, hS]
    have hsum_eq :
        ∑ t ∈ S', (1 : ℝ) / ({u ∈ S | t ≤ u}.card : ℝ) =
        ∑ t ∈ S', (1 : ℝ) / ({u ∈ S' | t ≤ u}.card : ℝ) :=
      Finset.sum_congr rfl (fun t ht => by rw [hrest t ht])
    rw [hsum_eq, ih S' hS'_card, hIcc, Finset.sum_insert hnot_Icc]

end PaperLib.Fourier

end
