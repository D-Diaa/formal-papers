module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalTwoSquares
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi's Four-Squares Theorem and Level-2 Obstruction Identity in `ℤ⟦X⟧`

Purely algebraic telescoping proof of Jacobi's four-squares theorem from
`svTheta3Series ^ 2 = 1 + 4 * svChi4Lambert`, yielding
`svTheta4Series ^ 4 - svTheta2Pow4 = svNegX svE2Level2` and
`svSeriesP1 = svSeriesT2A - svSeriesT4A`.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace TauCeti

/-! ## Section 3: Algebraic Telescoping Proof of Jacobi's Four-Squares Theorem -/

/-- Individual Lambert summand $L_m(X) = X^m / (1 - X^m) = \sum_{r \ge 1} X^{r m}$. -/
noncomputable def svLambertTerm (m : ℕ) : ℤ⟦X⟧ :=
  (PowerSeries.X : ℤ⟦X⟧) ^ m * svInvOneSubXPow m

private theorem coeff_svLambertTerm {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (svLambertTerm m).coeff n = if 1 ≤ n ∧ m ∣ n then 1 else 0 := by
  rw [svLambertTerm, mul_comm, PowerSeries.coeff_mul_X_pow']
  split_ifs with hmn h1 h2
  · rw [svInvOneSubXPow_def, coeff_svSubPow]
    have hdvd : m ∣ n - m := (Nat.dvd_sub_iff_left hmn (dvd_refl m)).mpr h1.2
    simp [hdvd]
  · rw [svInvOneSubXPow_def, coeff_svSubPow]
    have hndvd : ¬ m ∣ n - m := fun hd ↦ by
      have : m ∣ (n - m) + m := dvd_add hd (dvd_refl m)
      rw [Nat.sub_add_cancel hmn] at this
      exact h1 ⟨by omega, this⟩
    simp [hndvd]
  · exfalso
    have hle : m ≤ n := Nat.le_of_dvd (by omega) h2.2
    omega
  · rfl

private theorem coeff_svLambertTerm_mul_eq_zero {m n : ℕ} (h : n < m) (g : ℤ⟦X⟧) :
    (svLambertTerm m * g).coeff n = 0 := by
  have hnot : ¬ m ≤ n := by omega
  rw [svLambertTerm, mul_assoc, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ m),
    PowerSeries.coeff_mul_X_pow']
  simp only [hnot, ↓reduceIte]

private theorem svLambertTerm_mul_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    svLambertTerm a * svLambertTerm b =
      svLambertTerm (a + b) * (1 + svLambertTerm a + svLambertTerm b) := by
  have h1a := one_sub_X_pow_mul_svInvOneSubXPow ha
  have h1b := one_sub_X_pow_mul_svInvOneSubXPow hb
  have h1ab := one_sub_X_pow_mul_svInvOneSubXPow (show 1 ≤ a + b by omega)
  have hL : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a =
      (PowerSeries.X : ℤ⟦X⟧) ^ a := by
    rw [svLambertTerm, ← mul_assoc, mul_comm (1 - _), mul_assoc, h1a, mul_one]
  have hLb : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) * svLambertTerm b =
      (PowerSeries.X : ℤ⟦X⟧) ^ b := by
    rw [svLambertTerm, ← mul_assoc, mul_comm (1 - _), mul_assoc, h1b, mul_one]
  have hLab : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) * svLambertTerm (a + b) =
      (PowerSeries.X : ℤ⟦X⟧) ^ (a + b) := by
    rw [svLambertTerm, ← mul_assoc, mul_comm (1 - _), mul_assoc, h1ab, mul_one]
  have hmul : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) * (svLambertTerm a * svLambertTerm b) =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) *
      (svLambertTerm (a + b) * (1 + svLambertTerm a + svLambertTerm b)) := by
    calc _ = ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a) *
              ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) * svLambertTerm b) *
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) := by ring
      _ = (PowerSeries.X : ℤ⟦X⟧) ^ a * (PowerSeries.X : ℤ⟦X⟧) ^ b *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) := by rw [hL, hLb]
      _ = (PowerSeries.X : ℤ⟦X⟧) ^ (a + b) *
            ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) +
              (PowerSeries.X : ℤ⟦X⟧) ^ a * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) +
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (PowerSeries.X : ℤ⟦X⟧) ^ b) := by
          rw [pow_add]; ring
      _ = ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) * svLambertTerm (a + b)) *
            ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) +
              ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a) *
                (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) +
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) *
                ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) * svLambertTerm b)) := by rw [hL, hLb, hLab]
      _ = _ := by ring
  have hinv := congrArg
    (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (a + b) * ·) hmul
  have hunit : (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (a + b)) *
      ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b))) = 1 := by
    calc _ = (svInvOneSubXPow a * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a)) *
              (svInvOneSubXPow b * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b)) *
              (svInvOneSubXPow (a + b) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b))) := by ring
      _ = 1 := by rw [mul_comm (svInvOneSubXPow a), mul_comm (svInvOneSubXPow b),
          mul_comm (svInvOneSubXPow (a + b)), h1a, h1b, h1ab]; ring
  calc svLambertTerm a * svLambertTerm b
      = 1 * (svLambertTerm a * svLambertTerm b) := (one_mul _).symm
    _ = (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (a + b)) *
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b))) *
          (svLambertTerm a * svLambertTerm b) := by rw [hunit]
    _ = (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (a + b)) *
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + b))) *
          (svLambertTerm (a + b) * (1 + svLambertTerm a + svLambertTerm b)) := by
        simpa [mul_assoc] using hinv
    _ = svLambertTerm (a + b) * (1 + svLambertTerm a + svLambertTerm b) := by
        rw [hunit, one_mul]

private theorem svLambertTerm_mul_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    svLambertTerm a * svLambertTerm b =
      svLambertTerm (b - a) * (svLambertTerm a - svLambertTerm b) - svLambertTerm b := by
  have hb : 1 ≤ b := by omega
  have hd : 1 ≤ b - a := by omega
  have hba : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt hab)
  have h1a := one_sub_X_pow_mul_svInvOneSubXPow ha
  have h1b := one_sub_X_pow_mul_svInvOneSubXPow hb
  have h1d := one_sub_X_pow_mul_svInvOneSubXPow hd
  have hLa : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a =
      (PowerSeries.X : ℤ⟦X⟧) ^ a := by
    rw [svLambertTerm, ← mul_assoc, mul_comm (1 - _), mul_assoc, h1a, mul_one]
  have hLb : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) * svLambertTerm b =
      (PowerSeries.X : ℤ⟦X⟧) ^ b := by
    rw [svLambertTerm, ← mul_assoc, mul_comm (1 - _), mul_assoc, h1b, mul_one]
  have hLd : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) * svLambertTerm (b - a) =
      (PowerSeries.X : ℤ⟦X⟧) ^ (b - a) := by
    rw [svLambertTerm, ← mul_assoc, mul_comm (1 - _), mul_assoc, h1d, mul_one]
  have hXb : (PowerSeries.X : ℤ⟦X⟧) ^ b =
      (PowerSeries.X : ℤ⟦X⟧) ^ a * (PowerSeries.X : ℤ⟦X⟧) ^ (b - a) := by
    rw [← pow_add, hba]
  have hmul : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) * (svLambertTerm a * svLambertTerm b) =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) *
      (svLambertTerm (b - a) * (svLambertTerm a - svLambertTerm b) - svLambertTerm b) := by
    calc _ = ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a) *
              ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) * svLambertTerm b) *
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) := by ring
      _ = (PowerSeries.X : ℤ⟦X⟧) ^ a * (PowerSeries.X : ℤ⟦X⟧) ^ b *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) := by rw [hLa, hLb]
      _ = (PowerSeries.X : ℤ⟦X⟧) ^ (b - a) *
            ((PowerSeries.X : ℤ⟦X⟧) ^ a * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) -
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (PowerSeries.X : ℤ⟦X⟧) ^ b) -
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) *
            (PowerSeries.X : ℤ⟦X⟧) ^ b := by rw [hXb]; ring
      _ = ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) * svLambertTerm (b - a)) *
            (((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a) *
                (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) -
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) *
                ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) * svLambertTerm b)) -
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a)) *
            ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) * svLambertTerm b) := by rw [hLa, hLb, hLd]
      _ = _ := by ring
  have hinv := congrArg
    (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (b - a) * ·) hmul
  have hunit : (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (b - a)) *
      ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a))) = 1 := by
    calc _ = (svInvOneSubXPow a * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a)) *
              (svInvOneSubXPow b * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b)) *
              (svInvOneSubXPow (b - a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a))) := by ring
      _ = 1 := by rw [mul_comm (svInvOneSubXPow a), mul_comm (svInvOneSubXPow b),
          mul_comm (svInvOneSubXPow (b - a)), h1a, h1b, h1d]; ring
  calc svLambertTerm a * svLambertTerm b
      = 1 * (svLambertTerm a * svLambertTerm b) := (one_mul _).symm
    _ = (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (b - a)) *
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a))) *
          (svLambertTerm a * svLambertTerm b) := by rw [hunit]
    _ = (svInvOneSubXPow a * svInvOneSubXPow b * svInvOneSubXPow (b - a)) *
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ b) *
            (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (b - a))) *
          (svLambertTerm (b - a) * (svLambertTerm a - svLambertTerm b) - svLambertTerm b) := by
        simpa [mul_assoc] using hinv
    _ = svLambertTerm (b - a) * (svLambertTerm a - svLambertTerm b) - svLambertTerm b := by
        rw [hunit, one_mul]

private theorem chi4_odd_eq (j : ℕ) : chi4 (2 * j + 1) = (-1 : ℤ) ^ j := by
  rw [chi4_def]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (2 * (k + k) + 1) % 4 = 1 := by omega
    simp [h1, Even.neg_one_pow ⟨k, rfl⟩]
  · have h1 : (2 * (2 * k + 1) + 1) % 4 = 3 := by omega
    simp [h1, Odd.neg_one_pow ⟨k, rfl⟩]

private theorem coeff_svLambertTerm_sq_add {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (svLambertTerm a ^ 2 + svLambertTerm a).coeff n =
      if 1 ≤ n ∧ a ∣ n then ((n / a : ℕ) : ℤ) else 0 := by
  have h1a := one_sub_X_pow_mul_svInvOneSubXPow ha
  have hEq : svLambertTerm a ^ 2 + svLambertTerm a =
      (PowerSeries.X : ℤ⟦X⟧) ^ a * svInvOneSubXPow a ^ 2 := by
    have hL : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a =
        (PowerSeries.X : ℤ⟦X⟧) ^ a := by
      rw [svLambertTerm, ← mul_assoc, mul_comm (1 - _), mul_assoc, h1a, mul_one]
    calc svLambertTerm a ^ 2 + svLambertTerm a
        = svLambertTerm a * (svLambertTerm a + 1) := by ring
      _ = svLambertTerm a * ((svInvOneSubXPow a * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a)) *
            (svLambertTerm a + 1)) := by rw [mul_comm (svInvOneSubXPow a), h1a, one_mul]
      _ = svLambertTerm a * (svInvOneSubXPow a *
            ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * svLambertTerm a +
              (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a))) := by ring
      _ = svLambertTerm a * (svInvOneSubXPow a * 1) := by rw [hL]; ring
      _ = (PowerSeries.X : ℤ⟦X⟧) ^ a * svInvOneSubXPow a ^ 2 := by rw [svLambertTerm]; ring
  rw [hEq, mul_comm, PowerSeries.coeff_mul_X_pow']
  split_ifs with han h1 h2
  · rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcoeff : ∀ i : ℕ, (svInvOneSubXPow a).coeff i = if a ∣ i then 1 else 0 := fun i ↦ by
      rw [svInvOneSubXPow_def, coeff_svSubPow]; split_ifs <;> simp
    simp_rw [hcoeff]
    obtain ⟨q, hq⟩ := h1.2
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => omega
      | succ _ => omega
    have hsub : n - a = a * (q - 1) := by
      rw [hq, Nat.mul_sub_left_distrib, mul_one]
    have hdiv : n / a = q := by rw [hq, Nat.mul_div_right q (by omega)]
    rw [hdiv, hsub]
    have hdrop : ∑ i ∈ Finset.range (a * (q - 1) + 1),
        (if a ∣ i then (1 : ℤ) else 0) * (if a ∣ a * (q - 1) - i then 1 else 0) =
        ∑ i ∈ (Finset.range (a * (q - 1) + 1)).filter (fun i ↦ a ∣ i),
          (if a ∣ i then (1 : ℤ) else 0) * (if a ∣ a * (q - 1) - i then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
      have hnd : ¬ a ∣ i := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hi, hd⟩)
      simp [hnd]
    have hfilt : ∑ i ∈ (Finset.range (a * (q - 1) + 1)).filter (fun i ↦ a ∣ i),
        (if a ∣ i then (1 : ℤ) else 0) * (if a ∣ a * (q - 1) - i then 1 else 0) =
        ∑ r ∈ Finset.range q, (1 : ℤ) := by
      symm
      refine Finset.sum_nbij (fun r ↦ a * r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_filter, Finset.mem_range]
        have : a * r ≤ a * (q - 1) := Nat.mul_le_mul_left a (by omega)
        exact ⟨by omega, dvd_mul_right a r⟩
      · intro r₁ _ r₂ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨r, rfl⟩ := hi.2
        refine ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
        have : a * r ≤ a * (q - 1) := by omega
        have := Nat.le_of_mul_le_mul_left this (by omega : 0 < a)
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        have hd2 : a ∣ a * (q - 1) - a * r :=
          ⟨q - 1 - r, (Nat.mul_sub_left_distrib a (q - 1) r).symm⟩
        simp [dvd_mul_right a r, hd2]
    rw [hdrop, hfilt]; simp
  · rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [svInvOneSubXPow_def, coeff_svSubPow, coeff_svSubPow]
    split_ifs with hdi hdsub
    · exfalso
      have htot : a ∣ i + (n - a - i) := dvd_add hdi hdsub
      rw [Nat.add_sub_cancel' (by omega)] at htot
      have : a ∣ (n - a) + a := dvd_add htot (dvd_refl a)
      rw [Nat.sub_add_cancel han] at this
      exact h1 ⟨by omega, this⟩
    · simp
    · simp
    · simp
  · exfalso
    have := Nat.le_of_dvd (by omega) h2.2
    omega
  · rfl

/-- Core telescoping identity: for all $n \ge 1$,
$[X^n](2 A_\chi^2 + A_\chi) = \sum_{d \mid n, \, 4 \nmid d} d$. -/
theorem coeff_two_mul_svChi4Lambert_sq_add (n : ℕ) (hn : 1 ≤ n) :
    (2 * svChi4Lambert ^ 2 + svChi4Lambert).coeff n =
      ∑ d ∈ n.divisors.filter (fun d ↦ ¬ 4 ∣ d), (d : ℤ) := by
  set M := n
  have hn1 : 1 ≤ n := hn
  set A : ℤ⟦X⟧ := ∑ j ∈ Finset.range (M + 1),
    PowerSeries.C (chi4 (2 * j + 1)) * svLambertTerm (2 * j + 1)
  have hA_eq : ∀ k ≤ M, svChi4Lambert.coeff k = A.coeff k := fun k hk ↦ by
    rw [coeff_svChi4Lambert, map_sum]
    have hterm : ∀ j, (PowerSeries.C (chi4 (2 * j + 1)) * svLambertTerm (2 * j + 1)).coeff k =
        chi4 (2 * j + 1) * (if 1 ≤ k ∧ (2 * j + 1) ∣ k then 1 else 0) := fun j ↦ by
      rw [PowerSeries.coeff_C_mul, coeff_svLambertTerm (by omega)]
    simp_rw [hterm]
    cases k with
    | zero => simp
    | succ k' =>
      set m := k' + 1
      have hm : 1 ≤ m := Nat.succ_pos k'
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte, hm, true_and, mul_ite, mul_one, mul_zero]
      have hfilt : ∑ d ∈ m.divisors, chi4 d =
          ∑ d ∈ m.divisors.filter (fun d ↦ d % 2 = 1), chi4 d := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
        have hne : d % 2 ≠ 1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
        have : d % 4 = 0 ∨ d % 4 = 2 := by omega
        rcases this with h | h <;> simp [chi4_def, h]
      rw [hfilt]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun j ↦ 2 * j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hj.2, by omega⟩, by omega⟩
      · intro j₁ _ j₂ _ h; dsimp at h; omega
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
        refine ⟨d / 2, ?_, by dsimp; omega⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        have hle : d ≤ m := Nat.le_of_dvd (by omega) hd.1.1
        exact ⟨by omega, by simpa [show 2 * (d / 2) + 1 = d by omega] using hd.1.1⟩
      · intro j _; rfl
  have h2A : (2 * svChi4Lambert ^ 2 + svChi4Lambert).coeff n = (2 * A ^ 2 + A).coeff n := by
    rw [map_add, map_add, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, sq, sq,
      coeff_mul_eq_of_coeff_eq (fun k hk ↦ hA_eq k hk) (fun k hk ↦ hA_eq k hk), hA_eq n le_rfl]
  rw [h2A]
  set f : ℕ → ℤ⟦X⟧ := fun m ↦ svLambertTerm m
  -- Identity (2) for A^2: sum over all i, j in range (M+1)
  have hId2 : (A ^ 2).coeff n =
      (∑ k ∈ Finset.Icc 1 (n / 2),
        PowerSeries.C (-(-1 : ℤ) ^ k) * (f (2 * k) *
          (PowerSeries.C (k : ℤ) + 2 * ∑ j ∈ Finset.range k, f (2 * j + 1)))).coeff n := by
    have hsq : A ^ 2 = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        PowerSeries.C ((-1 : ℤ) ^ (i + j)) *
          (f (2 * (i + j + 1)) * (1 + f (2 * i + 1) + f (2 * j + 1))) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [chi4_odd_eq, chi4_odd_eq, show (PowerSeries.C ((-1 : ℤ) ^ i) * f (2 * i + 1)) *
          (PowerSeries.C ((-1 : ℤ) ^ j) * f (2 * j + 1)) =
          PowerSeries.C ((-1 : ℤ) ^ (i + j)) * (f (2 * i + 1) * f (2 * j + 1)) by
        rw [pow_add, map_mul]; ring]
      rw [svLambertTerm_mul_add (by omega) (by omega),
        show (2 * i + 1) + (2 * j + 1) = 2 * (i + j + 1) by omega]
    rw [hsq, map_sum, map_sum]
    simp_rw [map_sum]
    -- Group pairs (i, j) by k = i + j + 1; terms with 2k > n have coeff n = 0!
    rw [← Finset.sum_product']
    have hsplit : ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) *
          (f (2 * (p.1 + p.2 + 1)) * (1 + f (2 * p.1 + 1) + f (2 * p.2 + 1)))).coeff n =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        ∑ i ∈ Finset.range k,
          (PowerSeries.C (-(-1 : ℤ) ^ k) *
            (f (2 * k) * (1 + f (2 * i + 1) + f (2 * (k - 1 - i) + 1)))).coeff n := by
      have hfilt : ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) *
            (f (2 * (p.1 + p.2 + 1)) * (1 + f (2 * p.1 + 1) + f (2 * p.2 + 1)))).coeff n =
        ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p ↦ p.1 + p.2 + 1 ≤ n / 2),
          (PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) *
            (f (2 * (p.1 + p.2 + 1)) * (1 + f (2 * p.1 + 1) + f (2 * p.2 + 1)))).coeff n := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
        have hnotle : ¬ p.1 + p.2 + 1 ≤ n / 2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        have hgt : n < 2 * (p.1 + p.2 + 1) := by omega
        rw [PowerSeries.coeff_C_mul, coeff_svLambertTerm_mul_eq_zero hgt, mul_zero]
      rw [hfilt, Finset.sum_sigma']
      symm
      refine Finset.sum_nbij (fun s : Σ _ : ℕ, ℕ ↦ (s.2, s.1 - 1 - s.2)) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro ⟨k₁, i₁⟩ h₁ ⟨k₂, i₂⟩ h₂ hEq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h₁ h₂
        have hi : i₁ = i₂ := congrArg Prod.fst hEq
        have hj : k₁ - 1 - i₁ = k₂ - 1 - i₂ := congrArg Prod.snd hEq
        have hk : k₁ = k₂ := by omega
        subst hk hi; rfl
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨i + j + 1, i⟩, ?_, Prod.ext rfl (by dsimp; omega)⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨by omega, hp.2⟩, by omega⟩
      · intro ⟨k, i⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hs
        have hsum : i + (k - 1 - i) + 1 = k := by omega
        have hsgn : (-1 : ℤ) ^ (i + (k - 1 - i)) = -(-1 : ℤ) ^ k := by
          have hpow : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (i + (k - 1 - i)) * (-1) := by
            rw [← pow_succ, hsum]
          linarith
        rw [hsum, hsgn]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    have hinner : ∑ i ∈ Finset.range k, (1 + f (2 * i + 1) + f (2 * (k - 1 - i) + 1)) =
        PowerSeries.C (k : ℤ) + 2 * ∑ j ∈ Finset.range k, f (2 * j + 1) := by
      simp_rw [Finset.sum_add_distrib]
      have h1 : (∑ _ ∈ Finset.range k, (1 : ℤ⟦X⟧)) = PowerSeries.C (k : ℤ) := by
        simp [map_natCast]
      have hrefl : ∑ i ∈ Finset.range k, f (2 * (k - 1 - i) + 1) =
          ∑ j ∈ Finset.range k, f (2 * j + 1) :=
        Finset.sum_range_reflect (fun j ↦ f (2 * j + 1)) k
      rw [h1, hrefl, two_mul, add_assoc]
    rw [hinner]
  -- Identity (1) for A^2: split i = j and i ≠ j (2 * ∑_{i < j})
  have hId1 : (A ^ 2).coeff n =
      ((∑ j ∈ Finset.range (M + 1), f (2 * j + 1) ^ 2) +
       (∑ k ∈ Finset.Icc 1 (n / 2),
         PowerSeries.C ((-1 : ℤ) ^ k) * (f (2 * k) *
           (2 * ∑ j ∈ Finset.range k, f (2 * j + 1)))) +
       (∑ j ∈ Finset.range (M + 1),
         PowerSeries.C (if j % 2 = 1 then 2 else 0) * f (2 * j + 1))).coeff n := by
    have hsq_split : A ^ 2 =
        (∑ j ∈ Finset.range (M + 1), f (2 * j + 1) ^ 2) +
        2 * ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 < p.2),
          PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) * (f (2 * p.1 + 1) * f (2 * p.2 + 1)) := by
      rw [sq]; dsimp only [A]; rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      set S := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
      have hpart : ∀ g : ℕ × ℕ → ℤ⟦X⟧,
          (∀ p, g (p.2, p.1) = g p) →
          ∑ p ∈ S, g p =
            (∑ j ∈ Finset.range (M + 1), g (j, j)) +
            2 * ∑ p ∈ S.filter (fun p ↦ p.1 < p.2), g p := fun g hsym ↦ by
        have hlt_gt : ∑ p ∈ S.filter (fun p ↦ p.2 < p.1), g p =
            ∑ p ∈ S.filter (fun p ↦ p.1 < p.2), g p := by
          refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
          · intro ⟨a, b⟩ h; simp only [S, Finset.mem_filter, Finset.mem_product] at h ⊢
            exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
          · intro _ _ _ _ h; exact Prod.swap_injective h
          · intro ⟨a, b⟩ h
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h
            exact ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2⟩), rfl⟩
          · intro p _; exact (hsym p).symm
        have heq_diag : ∑ p ∈ S.filter (fun p ↦ p.1 = p.2), g p =
            ∑ j ∈ Finset.range (M + 1), g (j, j) := by
          symm
          refine Finset.sum_nbij (fun j ↦ (j, j)) ?_ ?_ ?_ ?_
          · intro j hj; simp [S, hj]
          · intro _ _ _ _ h; exact congrArg Prod.fst h
          · intro ⟨a, b⟩ h
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h
            exact ⟨a, Finset.mem_coe.mpr h.1.1, Prod.ext rfl h.2⟩
          · intro _ _; rfl
        have hdisj : ∑ p ∈ S, g p =
            ∑ p ∈ S.filter (fun p ↦ p.1 = p.2), g p +
            ∑ p ∈ S.filter (fun p ↦ p.1 < p.2), g p +
            ∑ p ∈ S.filter (fun p ↦ p.2 < p.1), g p := by
          rw [← Finset.sum_union, ← Finset.sum_union]
          · congr 1
            ext ⟨a, b⟩
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro h
              rcases lt_trichotomy a b with hlt | rfl | hgt
              · left; right; exact ⟨h, hlt⟩
              · left; left; exact ⟨h, rfl⟩
              · right; exact ⟨h, hgt⟩
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          · rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_filter] at h1 h2; omega
        rw [hdisj, heq_diag, hlt_gt, two_mul]; ring
      have hsym : ∀ p : ℕ × ℕ,
          (PowerSeries.C (chi4 (2 * p.2 + 1)) * f (2 * p.2 + 1)) *
            (PowerSeries.C (chi4 (2 * p.1 + 1)) * f (2 * p.1 + 1)) =
          (PowerSeries.C (chi4 (2 * p.1 + 1)) * f (2 * p.1 + 1)) *
            (PowerSeries.C (chi4 (2 * p.2 + 1)) * f (2 * p.2 + 1)) := fun _ ↦ mul_comm _ _
      rw [hpart _ hsym]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chi4_odd_eq]
        calc (PowerSeries.C ((-1 : ℤ) ^ j) * f (2 * j + 1)) *
              (PowerSeries.C ((-1 : ℤ) ^ j) * f (2 * j + 1))
            = PowerSeries.C (((-1 : ℤ) ^ j) ^ 2) * f (2 * j + 1) ^ 2 := by
              rw [sq, map_mul]; ring
          _ = f (2 * j + 1) ^ 2 := by
              rw [show ((-1 : ℤ) ^ j) ^ 2 = 1 by rw [← pow_mul, mul_comm]; simp]; simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [chi4_odd_eq, chi4_odd_eq, pow_add, map_mul]; ring
    rw [hsq_split]
    have hlt_rw :
        ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 < p.2),
          PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) * (f (2 * p.1 + 1) * f (2 * p.2 + 1)) =
        (∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 < p.2),
          PowerSeries.C ((-1 : ℤ) ^ (p.2 - p.1)) *
            (f (2 * (p.2 - p.1)) * (f (2 * p.1 + 1) - f (2 * p.2 + 1)))) -
        (∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 < p.2),
          PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) * f (2 * p.2 + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hsgn : (-1 : ℤ) ^ (p.1 + p.2) = (-1 : ℤ) ^ (p.2 - p.1) := by
        have hpar : p.1 + p.2 = (p.2 - p.1) + 2 * p.1 := by omega
        have hev : (-1 : ℤ) ^ (2 * p.1) = 1 := Even.neg_one_pow ⟨p.1, by omega⟩
        rw [hpar, pow_add, hev, mul_one]
      rw [svLambertTerm_mul_sub (by omega : 1 ≤ 2 * p.1 + 1) (by omega),
        show (2 * p.2 + 1) - (2 * p.1 + 1) = 2 * (p.2 - p.1) by omega, mul_sub, ← hsgn]
    rw [hlt_rw, mul_sub]
    -- First sum: telescope by k = p.2 - p.1
    have htele :
        (2 * ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p ↦ p.1 < p.2),
          PowerSeries.C ((-1 : ℤ) ^ (p.2 - p.1)) *
            (f (2 * (p.2 - p.1)) * (f (2 * p.1 + 1) - f (2 * p.2 + 1)))).coeff n =
        (∑ k ∈ Finset.Icc 1 (n / 2),
          PowerSeries.C ((-1 : ℤ) ^ k) * (f (2 * k) *
            (2 * ∑ j ∈ Finset.range k, f (2 * j + 1)))).coeff n := by
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sum]
      have hfilt :
          ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 < p.2),
            (PowerSeries.C ((-1 : ℤ) ^ (p.2 - p.1)) *
              (f (2 * (p.2 - p.1)) * (f (2 * p.1 + 1) - f (2 * p.2 + 1)))).coeff n =
          ∑ k ∈ Finset.Icc 1 (n / 2),
            ∑ i ∈ Finset.range (M + 1 - k),
              (PowerSeries.C ((-1 : ℤ) ^ k) *
                (f (2 * k) * (f (2 * i + 1) - f (2 * (i + k) + 1)))).coeff n := by
        have hdrop :
            ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 < p.2),
              (PowerSeries.C ((-1 : ℤ) ^ (p.2 - p.1)) *
                (f (2 * (p.2 - p.1)) * (f (2 * p.1 + 1) - f (2 * p.2 + 1)))).coeff n =
            ∑ p ∈ ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
                (fun p ↦ p.1 < p.2)).filter (fun p ↦ p.2 - p.1 ≤ n / 2),
              (PowerSeries.C ((-1 : ℤ) ^ (p.2 - p.1)) *
                (f (2 * (p.2 - p.1)) * (f (2 * p.1 + 1) - f (2 * p.2 + 1)))).coeff n := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          have hnotle : ¬ p.2 - p.1 ≤ n / 2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
          have hgt : n < 2 * (p.2 - p.1) := by omega
          rw [PowerSeries.coeff_C_mul, coeff_svLambertTerm_mul_eq_zero hgt, mul_zero]
        rw [hdrop, Finset.sum_sigma']
        symm
        refine Finset.sum_nbij (fun s : Σ _ : ℕ, ℕ ↦ (s.2, s.2 + s.1)) ?_ ?_ ?_ ?_
        · intro ⟨k, i⟩ hs
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · intro ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ hEq
          have hi : i₁ = i₂ := congrArg Prod.fst hEq
          have hk : i₁ + k₁ = i₂ + k₂ := congrArg Prod.snd hEq
          have : k₁ = k₂ := by omega
          subst hi this; rfl
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨⟨j - i, i⟩, ?_, Prod.ext rfl (by dsimp; omega)⟩
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
          exact ⟨⟨by omega, hp.2⟩, by omega⟩
        · intro ⟨k, i⟩ _
          simp only [show i + k - i = k by omega]
      rw [hfilt, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [← map_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have htel_sum : ∑ i ∈ Finset.range (M + 1 - k), (f (2 * i + 1) - f (2 * (i + k) + 1)) =
          (∑ j ∈ Finset.range k, f (2 * j + 1)) -
          (∑ j ∈ Finset.Ico (M + 1 - k) (M + 1), f (2 * j + 1)) := by
        rw [Finset.sum_sub_distrib]
        have hshift : ∑ i ∈ Finset.range (M + 1 - k), f (2 * (i + k) + 1) =
            ∑ j ∈ Finset.Ico k (M + 1), f (2 * j + 1) := by
          refine Finset.sum_nbij (fun i ↦ i + k) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
          · intro _ _ _ _ h; dsimp at h; omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
            exact ⟨j - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro _ _; rfl
        rw [hshift]
        have h1 := Finset.sum_range_add_sum_Ico (fun j ↦ f (2 * j + 1))
          (by omega : M + 1 - k ≤ M + 1)
        have h2 := Finset.sum_range_add_sum_Ico (fun j ↦ f (2 * j + 1)) (by omega : k ≤ M + 1)
        -- Subtracting both splits gives the exact telescoping identity
        have hcomb : (∑ j ∈ Finset.range (M + 1 - k), f (2 * j + 1)) +
            (∑ j ∈ Finset.Ico (M + 1 - k) (M + 1), f (2 * j + 1)) =
            (∑ j ∈ Finset.range k, f (2 * j + 1)) +
            (∑ j ∈ Finset.Ico k (M + 1), f (2 * j + 1)) := h1.trans h2.symm
        calc (∑ j ∈ Finset.range (M + 1 - k), f (2 * j + 1)) -
              ∑ j ∈ Finset.Ico k (M + 1), f (2 * j + 1)
            = ((∑ j ∈ Finset.range (M + 1 - k), f (2 * j + 1)) +
                ∑ j ∈ Finset.Ico (M + 1 - k) (M + 1), f (2 * j + 1)) -
                ∑ j ∈ Finset.Ico k (M + 1), f (2 * j + 1) -
                ∑ j ∈ Finset.Ico (M + 1 - k) (M + 1), f (2 * j + 1) := by abel
          _ = (∑ j ∈ Finset.range k, f (2 * j + 1)) -
                ∑ j ∈ Finset.Ico (M + 1 - k) (M + 1), f (2 * j + 1) := by rw [hcomb]; abel
      rw [htel_sum, mul_sub, mul_sub, map_sub]
      have htail_zero : (PowerSeries.C ((-1 : ℤ) ^ k) *
          (f (2 * k) * ∑ j ∈ Finset.Ico (M + 1 - k) (M + 1), f (2 * j + 1))).coeff n = 0 := by
        rw [PowerSeries.coeff_C_mul, Finset.mul_sum, map_sum]
        have hz : ∀ j ∈ Finset.Ico (M + 1 - k) (M + 1),
            (f (2 * k) * f (2 * j + 1)).coeff n = 0 := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hdeg : n < 2 * k + (2 * j + 1) := by omega
          rw [show f (2 * k) * f (2 * j + 1) =
              ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + (2 * j + 1))) *
                (svInvOneSubXPow (2 * k) * svInvOneSubXPow (2 * j + 1)) by
            simp only [f, svLambertTerm, pow_add]; ring]
          have hnot : ¬ 2 * k + (2 * j + 1) ≤ n := by omega
          rw [mul_comm, PowerSeries.coeff_mul_X_pow']
          simp only [hnot, ↓reduceIte]
        rw [Finset.sum_eq_zero hz, mul_zero]
      rw [htail_zero, sub_zero,
        show PowerSeries.C ((-1 : ℤ) ^ k) *
            (f (2 * k) * (PowerSeries.C 2 * ∑ j ∈ Finset.range k, f (2 * j + 1))) =
          PowerSeries.C 2 * (PowerSeries.C ((-1 : ℤ) ^ k) *
            (f (2 * k) * ∑ j ∈ Finset.range k, f (2 * j + 1))) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    -- Second sum: sum over i < j of (-1)^(i+j) = -(if j % 2 = 1 then 1 else 0)
    have hrem : -(2 * ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p ↦ p.1 < p.2),
          PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) * f (2 * p.2 + 1)) =
        ∑ j ∈ Finset.range (M + 1),
          PowerSeries.C (if j % 2 = 1 then 2 else 0) * f (2 * j + 1) := by
      have hgroup :
          ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p ↦ p.1 < p.2),
            PowerSeries.C ((-1 : ℤ) ^ (p.1 + p.2)) * f (2 * p.2 + 1) =
          ∑ j ∈ Finset.range (M + 1),
            (∑ i ∈ Finset.range j, PowerSeries.C ((-1 : ℤ) ^ (i + j))) * f (2 * j + 1) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_sigma']
        symm
        refine Finset.sum_nbij (fun s : Σ _ : ℕ, ℕ ↦ (s.2, s.1)) ?_ ?_ ?_ ?_
        · intro ⟨j, i⟩ hs; simp only [Finset.mem_sigma, Finset.mem_range] at hs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, hs.1⟩, hs.2⟩
        · intro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ hEq
          have hi : i₁ = i₂ := congrArg Prod.fst hEq
          have hj : j₁ = j₂ := congrArg Prod.snd hEq
          subst hi hj; rfl
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact ⟨⟨j, i⟩, by simp [hp.1.2, hp.2], rfl⟩
        · intro _ _; rfl
      rw [hgroup, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum_alt : (∑ i ∈ Finset.range j, (-1 : ℤ) ^ (i + j)) =
          if j % 2 = 1 then -1 else 0 := by
        have hsum_i : ∀ j : ℕ,
            ∑ i ∈ Finset.range j, (-1 : ℤ) ^ i = if j % 2 = 1 then 1 else 0 := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            rw [Finset.sum_range_succ, ih]
            rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · have h1 : (k + k) % 2 ≠ 1 := by omega
              have h2 : (k + k + 1) % 2 = 1 := by omega
              simp [h1, h2, Even.neg_one_pow ⟨k, rfl⟩]
            · have h1 : (2 * k + 1) % 2 = 1 := by omega
              have h2 : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
              simp [h1, h2, Odd.neg_one_pow ⟨k, rfl⟩]
        calc ∑ i ∈ Finset.range j, (-1 : ℤ) ^ (i + j)
            = (-1 : ℤ) ^ j * ∑ i ∈ Finset.range j, (-1 : ℤ) ^ i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
          _ = (-1 : ℤ) ^ j * (if j % 2 = 1 then 1 else 0) := by rw [hsum_i j]
          _ = if j % 2 = 1 then -1 else 0 := by
              split_ifs with hj
              · rw [mul_one]; exact Odd.neg_one_pow ⟨j / 2, by omega⟩
              · simp
      rw [← map_sum, hsum_alt]
      split_ifs
      · rw [map_neg, map_one, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl]; ring
      · rw [map_zero]; ring
    rw [map_add, map_sub, htele, map_add, map_add]
    have hrem_c := congrArg (PowerSeries.coeff n) hrem
    rw [map_neg] at hrem_c
    linarith
  -- Add Identity (1) and Identity (2): the double sums cancel identically!
  have h2A_comb : (2 * A ^ 2 + A).coeff n =
      (∑ j ∈ Finset.range (M + 1), (f (2 * j + 1) ^ 2 + f (2 * j + 1))).coeff n +
      (∑ k ∈ Finset.Icc 1 (n / 2),
        PowerSeries.C (-(-1 : ℤ) ^ k * (k : ℤ)) * f (2 * k)).coeff n := by
    have h2eq : (2 * A ^ 2).coeff n = (A ^ 2).coeff n + (A ^ 2).coeff n := by
      rw [two_mul, map_add]
    have hA_comb : (∑ j ∈ Finset.range (M + 1), f (2 * j + 1) ^ 2) +
        (∑ j ∈ Finset.range (M + 1),
          PowerSeries.C (if j % 2 = 1 then 2 else 0) * f (2 * j + 1)) + A =
        ∑ j ∈ Finset.range (M + 1), (f (2 * j + 1) ^ 2 + f (2 * j + 1)) := by
      dsimp only [A]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [chi4_odd_eq]
      have h1 : (if j % 2 = 1 then (2 : ℤ) else 0) + (-1 : ℤ) ^ j = 1 := by
        rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have : (k + k) % 2 ≠ 1 := by omega
          simp [this, Even.neg_one_pow ⟨k, rfl⟩]
        · have : (2 * k + 1) % 2 = 1 := by omega
          simp [this, Odd.neg_one_pow ⟨k, rfl⟩]
      calc f (2 * j + 1) ^ 2 +
              PowerSeries.C (if j % 2 = 1 then (2 : ℤ) else 0) * f (2 * j + 1) +
              PowerSeries.C ((-1 : ℤ) ^ j) * f (2 * j + 1)
          = f (2 * j + 1) ^ 2 +
              PowerSeries.C ((if j % 2 = 1 then (2 : ℤ) else 0) + (-1 : ℤ) ^ j) *
                f (2 * j + 1) := by
            rw [map_add]; ring
        _ = f (2 * j + 1) ^ 2 + f (2 * j + 1) := by rw [h1]; simp
    have hcancel :
        (∑ k ∈ Finset.Icc 1 (n / 2),
          PowerSeries.C ((-1 : ℤ) ^ k) * (f (2 * k) *
            (2 * ∑ j ∈ Finset.range k, f (2 * j + 1)))) +
        (∑ k ∈ Finset.Icc 1 (n / 2),
          PowerSeries.C (-(-1 : ℤ) ^ k) * (f (2 * k) *
            (PowerSeries.C (k : ℤ) + 2 * ∑ j ∈ Finset.range k, f (2 * j + 1)))) =
        ∑ k ∈ Finset.Icc 1 (n / 2),
          PowerSeries.C (-(-1 : ℤ) ^ k * (k : ℤ)) * f (2 * k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_neg]; ring
    have h1 := congrArg (PowerSeries.coeff n) hA_comb
    have h2 := congrArg (PowerSeries.coeff n) hcancel
    rw [map_add, map_add] at h1
    rw [map_add] at h2
    rw [map_add, h2eq]
    nth_rw 1 [hId1]
    rw [hId2]
    simp only [map_add]
    linarith
  rw [h2A_comb, map_sum, map_sum]
  -- Evaluate the two divisor sums at X^n
  have hsum1 : ∑ j ∈ Finset.range (M + 1), (f (2 * j + 1) ^ 2 + f (2 * j + 1)).coeff n =
      ∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 1), ((n / d : ℕ) : ℤ) := by
    have hterm : ∀ j, (f (2 * j + 1) ^ 2 + f (2 * j + 1)).coeff n =
        if (2 * j + 1) ∣ n then ((n / (2 * j + 1) : ℕ) : ℤ) else 0 := fun j ↦ by
      rw [show f (2 * j + 1) = svLambertTerm (2 * j + 1) from rfl,
        coeff_svLambertTerm_sq_add (by omega)]
      simp only [hn1, true_and]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j ↦ 2 * j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hj.2, by omega⟩, by omega⟩
    · intro _ _ _ _ h; dsimp at h; omega
    · intro d hd; simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      refine ⟨d / 2, ?_, by dsimp; omega⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hd.1.1
      exact ⟨by omega, by simpa [show 2 * (d / 2) + 1 = d by omega] using hd.1.1⟩
    · intro _ _; rfl
  have hsum2 : ∑ k ∈ Finset.Icc 1 (n / 2),
        (PowerSeries.C (-(-1 : ℤ) ^ k * (k : ℤ)) * f (2 * k)).coeff n =
      ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ 2 * k ∣ n),
        (-(-1 : ℤ) ^ k * (k : ℤ)) := by
    have hterm : ∀ k ∈ Finset.Icc 1 (n / 2),
        (PowerSeries.C (-(-1 : ℤ) ^ k * (k : ℤ)) * f (2 * k)).coeff n =
        if 2 * k ∣ n then (-(-1 : ℤ) ^ k * (k : ℤ)) else 0 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [PowerSeries.coeff_C_mul, show f (2 * k) = svLambertTerm (2 * k) from rfl,
        coeff_svLambertTerm (by omega)]
      simp only [hn1, true_and, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  rw [hsum1, hsum2]
  -- Split n = 2^e * u with u odd, and evaluate both sides explicitly!
  set e := n.factorization 2
  set u := ordCompl[2] n
  have hu_odd : u % 2 = 1 := by
    have hcop : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two (by omega)
    have := Nat.coprime_two_left.mp hcop
    exact Nat.odd_iff.mp this
  have hne_eq : 2 ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hne_eq; omega
  set σu : ℤ := ∑ d ∈ u.divisors, (d : ℤ)
  have hpart1 : ∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 1), ((n / d : ℕ) : ℤ) =
      ((2 ^ e : ℕ) : ℤ) * σu := by
    have hfilt_u : n.divisors.filter (fun d ↦ d % 2 = 1) = u.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hodd⟩
        refine ⟨?_, by omega⟩
        have hcop : Nat.Coprime d (2 ^ e) :=
          (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right e
        exact hcop.dvd_of_dvd_mul_left (hne_eq.symm ▸ hdvd)
      · rintro ⟨hdvd, _⟩
        have hd_odd : d % 2 = 1 := by
          by_contra h
          have : 2 ∣ d := by omega
          have : 2 ∣ u := dvd_trans this hdvd
          omega
        exact ⟨⟨dvd_trans hdvd ⟨2 ^ e, by rw [mul_comm, hne_eq]⟩, by omega⟩, hd_odd⟩
    rw [hfilt_u]
    have hbij : ∑ d ∈ u.divisors, ((n / d : ℕ) : ℤ) =
        ∑ d ∈ u.divisors, ((2 ^ e : ℕ) : ℤ) * ((u / d : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Nat.mem_divisors] at hd
      rw [← hne_eq, Nat.mul_div_assoc _ hd.1, Nat.cast_mul]
    rw [hbij, ← Finset.mul_sum]
    congr 1
    exact Nat.sum_div_divisors u (fun d ↦ (d : ℤ))
  have hpart2 : ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ 2 * k ∣ n),
        (-(-1 : ℤ) ^ k * (k : ℤ)) =
      (if e = 0 then 0 else (3 - ((2 ^ e : ℕ) : ℤ))) * σu := by
    cases he_eq : e with
    | zero =>
      simp only [↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have h2n : 2 ∣ n := dvd_trans (dvd_mul_right 2 k) hk.2
      have hu_eq : u = n := by simpa [he_eq] using hne_eq
      omega
    | succ e' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hne' : 2 ^ (e' + 1) * u = n := by simpa [he_eq] using hne_eq
      -- k ranges over 2^r * d with 0 ≤ r ≤ e' and d ∈ u.divisors!
      have hbij : ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ 2 * k ∣ n),
            (-(-1 : ℤ) ^ k * (k : ℤ)) =
          ∑ r ∈ Finset.range (e' + 1), ∑ d ∈ u.divisors,
            (-(-1 : ℤ) ^ (2 ^ r * d) * ((2 ^ r * d : ℕ) : ℤ)) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ 2 ^ p.1 * p.2) ?_ ?_ ?_ ?_
        · intro ⟨r, d⟩ hp
          simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
          have h2k_dvd : 2 * (2 ^ r * d) ∣ n := by
            rw [← hne', ← mul_assoc, ← pow_succ']
            exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hp.2.1
          have hle : 2 * (2 ^ r * d) ≤ n := Nat.le_of_dvd (by omega) h2k_dvd
          have hpos : 1 ≤ 2 ^ r * d := Nat.mul_pos (pow_pos (by omega) r) hd_pos
          exact ⟨⟨hpos, by omega⟩, h2k_dvd⟩
        · intro ⟨r₁, d₁⟩ h₁ ⟨r₂, d₂⟩ h₂ hEq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range,
            Nat.mem_divisors] at h₁ h₂
          have hd1_odd : d₁ % 2 = 1 := by
            by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ d₁) h₁.2.1; omega
          have hd2_odd : d₂ % 2 = 1 := by
            by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ d₂) h₂.2.1; omega
          have hcop1 : Nat.Coprime (2 ^ r₁) d₂ :=
            (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd2_odd)).pow_left r₁
          have hcop2 : Nat.Coprime (2 ^ r₂) d₁ :=
            (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd1_odd)).pow_left r₂
          have hpow_eq : 2 ^ r₁ = 2 ^ r₂ :=
            Nat.dvd_antisymm (hcop1.dvd_of_dvd_mul_right ⟨d₁, hEq.symm⟩)
              (hcop2.dvd_of_dvd_mul_right ⟨d₂, hEq⟩)
          have hr : r₁ = r₂ := Nat.pow_right_injective (by omega : 1 < 2) hpow_eq
          subst hr
          exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) r₁) hEq)
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
          set r := k.factorization 2
          set d := ordCompl[2] k
          have hrd : 2 ^ r * d = k := Nat.ordProj_mul_ordCompl_eq_self k 2
          have hd_odd : d % 2 = 1 :=
            Nat.odd_iff.mp (Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega)))
          have h2k : 2 ^ (r + 1) * d ∣ 2 ^ (e' + 1) * u := by
            rw [pow_succ', mul_assoc, hrd, hne']; exact hk.2
          have hr_le : r ≤ e' := by
            have hcop_u : Nat.Coprime (2 ^ (r + 1)) u :=
              (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu_odd)).pow_left (r + 1)
            have hpow_dvd : 2 ^ (r + 1) ∣ 2 ^ (e' + 1) :=
              hcop_u.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ d) h2k)
            have := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp hpow_dvd
            omega
          have hd_dvd : d ∣ u := by
            have hcop_2 : Nat.Coprime d (2 ^ (e' + 1)) :=
              (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd_odd)).pow_right (e' + 1)
            exact hcop_2.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left d _) h2k)
          refine ⟨(r, d), Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩⟩), hrd⟩
        · intro _ _; rfl
      rw [hbij]
      have hr_eval : ∀ r ∈ Finset.range (e' + 1),
          (∑ d ∈ u.divisors, -(-1 : ℤ) ^ (2 ^ r * d) * ((2 ^ r * d : ℕ) : ℤ)) =
          (if r = 0 then (1 : ℤ) else -((2 ^ r : ℕ) : ℤ)) * σu := by
        intro r _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Nat.mem_divisors] at hd
        have hd_odd : d % 2 = 1 := by
          by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ d) hd.1; omega
        cases r with
        | zero =>
          simp only [↓reduceIte, pow_zero, one_mul]
          rw [Odd.neg_one_pow ⟨d / 2, by omega⟩]; ring
        | succ r' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_mul]
          rw [Even.neg_one_pow ⟨2 ^ r' * d, by rw [pow_succ']; ring⟩]; ring
      rw [Finset.sum_congr rfl hr_eval, ← Finset.sum_mul]
      congr 1
      have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range (m + 1),
          (if r = 0 then (1 : ℤ) else -((2 ^ r : ℕ) : ℤ)) =
          3 - ((2 ^ (m + 1) : ℕ) : ℤ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          push_cast [pow_succ']
          ring
      exact hgeom e'
  have hrhs : ∑ d ∈ n.divisors.filter (fun d ↦ ¬ 4 ∣ d), (d : ℤ) =
      (if e = 0 then (1 : ℤ) else 3) * σu := by
    cases he_eq : e with
    | zero =>
      simp only [↓reduceIte, one_mul]
      have hu_eq : u = n := by simpa [he_eq] using hne_eq
      rw [← hu_eq]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
      intro hd h4
      have : 2 ∣ u := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hd.1
      omega
    | succ e' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hne' : 2 ^ (e' + 1) * u = n := by simpa [he_eq] using hne_eq
      have hsplit : n.divisors.filter (fun d ↦ ¬ 4 ∣ d) =
          u.divisors ∪ u.divisors.image (2 * ·) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hn4⟩
          by_cases h2d : 2 ∣ d
          · right
            obtain ⟨q, rfl⟩ := h2d
            have hq_odd : q % 2 = 1 := by omega
            have hcop : Nat.Coprime q (2 ^ (e' + 1)) :=
              (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hq_odd)).pow_right (e' + 1)
            have hq_dvd : q ∣ u :=
              hcop.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left q 2) (hne'.symm ▸ hdvd))
            exact ⟨q, ⟨hq_dvd, by omega⟩, rfl⟩
          · left
            have hd_odd : d % 2 = 1 := by omega
            have hcop : Nat.Coprime d (2 ^ (e' + 1)) :=
              (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd_odd)).pow_right (e' + 1)
            exact ⟨hcop.dvd_of_dvd_mul_left (hne'.symm ▸ hdvd), by omega⟩
        · rintro (⟨hdvd, _⟩ | ⟨q, ⟨hq_dvd, _⟩, rfl⟩)
          · have hd_odd : d % 2 = 1 := by
              by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ d) hdvd; omega
            have hdn : d ∣ n := dvd_trans hdvd ⟨2 ^ (e' + 1), by rw [mul_comm, hne']⟩
            exact ⟨⟨hdn, by omega⟩, by omega⟩
          · have hq_odd : q % 2 = 1 := by
              by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ q) hq_dvd; omega
            have h2q : 2 * q ∣ n := by
              rw [← hne', pow_succ']
              exact mul_dvd_mul (dvd_mul_right 2 (2 ^ e')) hq_dvd
            exact ⟨⟨h2q, by omega⟩, by omega⟩
      rw [hsplit, Finset.sum_union, Finset.sum_image]
      · simp_rw [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
        ring
      · intro a _ b _ h; dsimp at h; omega
      · rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Nat.mem_divisors] at hd1
        rw [Finset.mem_image] at hd2
        obtain ⟨q, _, rfl⟩ := hd2
        have : 2 ∣ u := dvd_trans (dvd_mul_right 2 q) hd1.1
        omega
  rw [hpart1, hpart2, hrhs]
  cases e <;> simp; ring

/-- Jacobi's four-squares theorem in `ℤ⟦X⟧`. -/
theorem coeff_svTheta3Series_pow_four (n : ℕ) (hn : 1 ≤ n) :
    (svTheta3Series ^ 4).coeff n =
      8 * ∑ d ∈ n.divisors.filter (fun d ↦ ¬ 4 ∣ d), (d : ℤ) := by
  have h4 : svTheta3Series ^ 4 = 1 + 8 * (2 * svChi4Lambert ^ 2 + svChi4Lambert) := by
    calc svTheta3Series ^ 4 = (svTheta3Series ^ 2) ^ 2 := by ring
      _ = (1 + 4 * svChi4Lambert) ^ 2 := by rw [svTheta3Series_sq_eq]
      _ = 1 + 8 * (2 * svChi4Lambert ^ 2 + svChi4Lambert) := by ring
  have hn0 : n ≠ 0 := by omega
  rw [h4, map_add, PowerSeries.coeff_one, show (8 : ℤ⟦X⟧) = PowerSeries.C 8 from rfl,
    PowerSeries.coeff_C_mul, coeff_two_mul_svChi4Lambert_sq_add n hn]
  simp only [hn0, ↓reduceIte, zero_add]

/-- Level-$2$ weight-$2$ Jacobi identity:
$\theta_4(X)^4 - \theta_2(X)^4 = E_2^{(2)}(-X)$. -/
theorem svTheta4Series_pow_four_sub_svTheta2Pow4 :
    svTheta4Series ^ 4 - svTheta2Pow4 = svNegX svE2Level2 := by
  ext n
  rw [map_sub, coeff_svNegX, coeff_svE2Level2, coeff_svTheta2Pow4]
  have hth4 : (svTheta4Series ^ 4).coeff n = (-1 : ℤ) ^ n * (svTheta3Series ^ 4).coeff n := by
    have hneg : svTheta4Series = svNegX svTheta3Series := by
      rw [svTheta3Series_def, svNegX_svNegX]
    rw [hneg, ← svNegX_pow, coeff_svNegX]
  rw [hth4]
  cases n with
  | zero =>
    rw [svTheta3Series_def, ← svNegX_pow, coeff_svNegX, pow_zero, one_mul, one_mul]
    have h0 : (svTheta4Series ^ 4).coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_svTheta4Series]
      simp
    simp [h0]
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hn0 : n ≠ 0 := by omega
    rw [coeff_svTheta3Series_pow_four n hn]
    simp only [hn0, ↓reduceIte]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmod : n % 2 ≠ 1 := by omega
      simp only [hmod, ↓reduceIte, sub_zero, Even.neg_one_pow ⟨k, hk⟩, one_mul]
      -- For even n = 2k ≥ 2, ∑_{d | n, 4 ∤ d} d = 3 * ∑_{d | n, d odd} d
      set e := n.factorization 2
      set u := ordCompl[2] n
      have hne_eq : 2 ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n 2
      have hu_odd : u % 2 = 1 :=
        Nat.odd_iff.mp (Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega)))
      have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hne_eq; omega
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) ⟨k, by omega⟩
      have hodd_set : n.divisors.filter (fun d ↦ d % 2 = 1) = u.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hodd⟩
          have hcop : Nat.Coprime d (2 ^ e) :=
            (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right e
          exact ⟨hcop.dvd_of_dvd_mul_left (hne_eq.symm ▸ hdvd), by omega⟩
        · rintro ⟨hdvd, _⟩
          have hd_odd : d % 2 = 1 := by
            by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ d) hdvd; omega
          exact ⟨⟨dvd_trans hdvd ⟨2 ^ e, by rw [mul_comm, hne_eq]⟩, by omega⟩, hd_odd⟩
      have hn4_set : n.divisors.filter (fun d ↦ ¬ 4 ∣ d) =
          u.divisors ∪ u.divisors.image (2 * ·) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hn4⟩
          by_cases h2d : 2 ∣ d
          · right
            obtain ⟨q, rfl⟩ := h2d
            have hq_odd : q % 2 = 1 := by omega
            have hcop : Nat.Coprime q (2 ^ e) :=
              (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hq_odd)).pow_right e
            exact ⟨q, ⟨hcop.dvd_of_dvd_mul_left
              (dvd_trans (dvd_mul_left q 2) (hne_eq.symm ▸ hdvd)), by omega⟩, rfl⟩
          · left
            have hd_odd : d % 2 = 1 := by omega
            have hcop : Nat.Coprime d (2 ^ e) :=
              (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd_odd)).pow_right e
            exact ⟨hcop.dvd_of_dvd_mul_left (hne_eq.symm ▸ hdvd), by omega⟩
        · rintro (⟨hdvd, _⟩ | ⟨q, ⟨hq_dvd, _⟩, rfl⟩)
          · have hd_odd : d % 2 = 1 := by
              by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ d) hdvd; omega
            have hdn : d ∣ n := dvd_trans hdvd ⟨2 ^ e, by rw [mul_comm, hne_eq]⟩
            exact ⟨⟨hdn, by omega⟩, by omega⟩
          · have hq_odd : q % 2 = 1 := by
              by_contra h; have : 2 ∣ u := dvd_trans (by omega : 2 ∣ q) hq_dvd; omega
            have h2q : 2 * q ∣ n := by
              rw [← hne_eq]
              exact mul_dvd_mul (dvd_pow_self 2 (by omega)) hq_dvd
            exact ⟨⟨h2q, by omega⟩, by omega⟩
      rw [hodd_set, hn4_set, Finset.sum_union, Finset.sum_image]
      · simp_rw [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]; ring
      · intro a _ b _ h; dsimp at h; omega
      · rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Nat.mem_divisors] at hd1
        rw [Finset.mem_image] at hd2
        obtain ⟨q, _, rfl⟩ := hd2
        have : 2 ∣ u := dvd_trans (dvd_mul_right 2 q) hd1.1
        omega
    · have hmod : n % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte, Odd.neg_one_pow ⟨k, hk⟩]
      have hfilt1 : n.divisors.filter (fun d ↦ ¬ 4 ∣ d) = n.divisors := by
        refine Finset.filter_true_of_mem fun d hd h4 ↦ ?_
        rw [Nat.mem_divisors] at hd
        have : 2 ∣ n := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hd.1
        omega
      have hfilt2 : n.divisors.filter (fun d ↦ d % 2 = 1) = n.divisors := by
        refine Finset.filter_true_of_mem fun d hd ↦ ?_
        rw [Nat.mem_divisors] at hd
        by_contra h
        have : 2 ∣ n := dvd_trans (by omega : 2 ∣ d) hd.1
        omega
      rw [hfilt1, hfilt2]; ring

/-- Decomposition of the weight-2 level-2 obstruction series:
$P_1(s) = T_{2A}(s) - T_{4A}(s)$. -/
theorem svSeriesP1_eq_sub : svSeriesP1 = svSeriesT2A - svSeriesT4A := by
  rw [svSeriesP1_def, svSeriesT2A_def, svSeriesT4A_def,
    ← svTheta4Series_pow_four_sub_svTheta2Pow4]
  ring

end TauCeti
