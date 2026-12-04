module

public import PaperLib.NumberTheory.Pell.GeneralizedPell.OrbitFiniteness
public import PaperLib.NumberTheory.Pell.GeneralizedPell.ContinuedFraction

import PaperLib.NumberTheory.Zsqrtd.SignedPell
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative Pell Solvability, Legendre–Dirichlet, and Generalized Pell Orbit Finiteness

Arithmetic and continued-fraction theory of the negative Pell equation `x ^ 2 - d * y ^ 2 = -1`,
modular obstructions, the Legendre–Dirichlet theorem for primes `p ≡ 1 (mod 4)`, and finite
fundamental-domain representatives for generalized Pell orbits `x ^ 2 - d * y ^ 2 = N`.
All results are proved under standard Lean axioms.

## Main declarations

* `sqrtCFMinPeriod`, `negativePell_solvable_iff_oddPeriodLength`,
  `negativePell_fundamental_convergent`, `negativePell_allPositive_iff_oddPowers`,
  `negativePell_realVal_oddPower`, modular obstructions.
* `primeOneModFour_negativePell_alwaysSolvable`, `primeOneModFour_oddPeriodLength`.
* `generalizedPell_normN_finiteOrbitClasses`, `generalizedPell_boundedFundamentalDomain`,
  `generalizedPell_d5_norm4_orbit_witness`, `generalizedPell_d7_normNeg3_orbit_witness`.
-/

public section

namespace NumberTheory.ChakravalaErdosKac

/-! ### Private Arithmetic and Continued-Fraction Helpers -/

private lemma two_le_of_pos_not_isSquare {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) : 2 ≤ d :=
  by by_contra hlt; exact hns ⟨1, by omega⟩

private lemma irrational_sqrt_int {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    Irrational (Real.sqrt (d : ℝ)) := by
  have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  rw [show (d : ℝ) = (d.toNat : ℝ) by exact_mod_cast hd_eq.symm]
  exact irrational_sqrt_natCast_iff.mpr fun ⟨r, hr⟩ ↦
    hns ⟨(r : ℤ), by exact_mod_cast hd_eq.symm.trans (by exact_mod_cast hr)⟩

private lemma not_isSquare_prime_int {p : ℕ} (hp : p.Prime) : ¬ IsSquare (p : ℤ) := by
  rintro ⟨r, hr⟩
  have hr2 : r.natAbs * r.natAbs = p :=
    (by exact_mod_cast (by simpa [Int.natAbs_mul] using congrArg Int.natAbs hr.symm))
  rcases hp.eq_one_or_self_of_dvd r.natAbs ⟨r.natAbs, hr2.symm⟩ with h1 | hp'
  · rw [h1, one_mul] at hr2; exact hp.ne_one hr2.symm
  · rw [hp'] at hr2; have := hp.two_le; nlinarith

private lemma sq_emod_four_eq_zero_or_one (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring]; omega
  · right; rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega

private lemma nat_isSquare_left_of_coprime_mul_eq_sq {u v w : ℕ} (hcop : Nat.Coprime u v)
    (huv : u * v = w ^ 2) : IsSquare u := by
  rw [Nat.isSquare_iff_even_factorization]; intro q hq
  have hmul := Nat.factorization_mul_apply_of_coprime hcop (p := q)
  rw [huv, Nat.factorization_pow] at hmul; by_cases hu0 : u.factorization q = 0
  · rw [hu0]; exact Even.zero
  · have hnqv : ¬ q ∣ v := fun hqv ↦ hq.ne_one <| Nat.eq_one_of_dvd_one <| hcop.symm ▸
      Nat.dvd_gcd hqv (not_not.mp fun hnd ↦ hu0 (Nat.factorization_eq_zero_of_not_dvd hnd))
    rw [Nat.factorization_eq_zero_of_not_dvd hnqv, add_zero] at hmul
    exact ⟨w.factorization q, by simpa [two_smul] using hmul.symm⟩

private lemma nat_coprime_mul_eq_prime_sq {p x y z : ℕ} (hp : p.Prime) (hcop : Nat.Coprime x y)
    (hxy : x * y = p * z ^ 2) (hdvd : p ∣ x) : ∃ u v : ℕ, x = p * u ^ 2 ∧ y = v ^ 2 := by
  obtain ⟨x', rfl⟩ := hdvd
  have hxy' : x' * y = z ^ 2 := mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hxy])
  have hcop' := hcop.coprime_dvd_left ⟨p, mul_comm p x'⟩
  obtain ⟨u, hu⟩ := nat_isSquare_left_of_coprime_mul_eq_sq hcop' hxy'
  obtain ⟨v, hv⟩ := nat_isSquare_left_of_coprime_mul_eq_sq hcop'.symm (mul_comm x' y ▸ hxy')
  exact ⟨u, v, by rw [hu, sq], by rw [hv, sq]⟩

section PQHelpers
open PaperLib.NumberTheory.Pell (pqaG pqaB pqaP pqaQ pqaDigit pqaDigitInt_def pqaDigit_def
  pqaP_zero pqaQ_zero pqaP_succ pqaQ_succ pqaG_zero pqaG_one pqaG_add_two pqaG_eq_convNum_sub
  pqaB_eq_convDen pqaDigit_eq_cfPartQuot pqaQ_eq_one_iff_pqaDigit_eq_two_mul)

private lemma pqaGB_eq_conv {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) (k : ℕ) :
    pqaG d 0 1 k = PaperLib.Dynamics.convNum (Real.sqrt d) k ∧
      pqaB d 0 1 k = (Dynamics.convDen (Real.sqrt d) k : ℤ) :=
  ⟨by simpa using pqaG_eq_convNum_sub (P₀ := 0) (Q₀ := 1) hd hns one_ne_zero (one_dvd _) k,
   by simpa using pqaB_eq_convDen (P₀ := 0) (Q₀ := 1) hd hns one_ne_zero (one_dvd _) k⟩

private lemma pqaDigit_ge_one_of_zero_one {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    ∀ n : ℕ, 1 ≤ pqaDigit d 0 1 n
  | 0 => by
    rw [pqaDigit_def, pqaP_zero, pqaQ_zero, pqaDigitInt_def]
    simp only [zero_lt_one, ↓reduceIte, zero_add, Int.ediv_one]
    exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt d.toNat)
  | n + 1 => by
    have hpos : 0 < d := (by omega)
    rw [show pqaDigit d 0 1 (n + 1) = (Dynamics.cfPartQuot (Real.sqrt d) (n + 1) : ℤ) by
      simpa using pqaDigit_eq_cfPartQuot (P₀ := 0) (Q₀ := 1) hpos hns one_ne_zero (one_dvd _)
        (n + 1)]
    exact Dynamics.one_le_cfPartQuot_succ (irrational_sqrt_int hpos hns) n

private lemma pqaG_monotone_of_zero_one {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    Monotone (pqaG d 0 1) := by
  have hpos (n : ℕ) : 1 ≤ pqaG d 0 1 n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · rw [pqaG_zero, mul_one, sub_zero]; exact pqaDigit_ge_one_of_zero_one hd hns 0
      · rw [pqaG_one]; nlinarith [pqaDigit_ge_one_of_zero_one hd hns 1, ih 0 (by omega)]
      · rw [pqaG_add_two]
        nlinarith [pqaDigit_ge_one_of_zero_one hd hns (k + 2),
          ih (k + 1) (by omega), ih k (by omega)]
  refine monotone_nat_of_le_succ fun n ↦ ?_; rcases n with _ | k
  · rw [pqaG_one]; nlinarith [pqaDigit_ge_one_of_zero_one hd hns 1, hpos 0]
  · rw [pqaG_add_two]
    nlinarith [pqaDigit_ge_one_of_zero_one hd hns (k + 2), hpos (k + 1), hpos k]

private lemma rat_num_den_of_isCoprime {a b : ℤ} (hb : 0 < b) (hcop : IsCoprime a b) :
    ((a : ℚ) / b).num = a ∧ (((a : ℚ) / b).den : ℤ) = b := by
  set q : ℚ := (a : ℚ) / b
  have hcrossZ : q.num * b = a * (q.den : ℤ) := by
    have h := congrArg (· * (b : ℚ) * (q.den : ℚ))
      (show (q.num : ℚ) / q.den = (a : ℚ) / b by rw [← Rat.cast_def, Rat.cast_id])
    rw [div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hb.ne'), mul_right_comm _ (b : ℚ),
      div_mul_cancel₀ _ (by exact_mod_cast q.pos.ne')] at h; exact_mod_cast h
  have hqc : IsCoprime (q.den : ℤ) q.num :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)).symm
  have hden_eq : (q.den : ℤ) = b := le_antisymm
    (Int.le_of_dvd hb (hqc.dvd_of_dvd_mul_left ⟨a, by linarith⟩))
    (Int.le_of_dvd (by exact_mod_cast q.pos) (hcop.symm.dvd_of_dvd_mul_left ⟨q.num, by linarith⟩))
  exact ⟨mul_right_cancel₀ hb.ne' (by rw [hcrossZ, hden_eq]), hden_eq⟩

private lemma pqa_of_coprime_approx {d a b : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hb : 0 < b) (hcop : IsCoprime a b)
    (happrox : |(a : ℝ) / b - Real.sqrt d| < 1 / (2 * (b : ℝ) ^ 2)) :
    ∃ i : ℕ, pqaG d 0 1 i = a ∧ pqaB d 0 1 i = b := by
  have hd_pos : 0 < d := (by omega); have hirr := irrational_sqrt_int hd_pos hns
  set q : ℚ := (a : ℚ) / b; obtain ⟨hq_num, hq_den⟩ := rat_num_den_of_isCoprime hb hcop
  obtain ⟨i, hi⟩ := Real.exists_convs_eq_rat (q := q) (by
    rwa [abs_sub_comm, show (q : ℝ) = (a : ℝ) / b by push_cast [q]; rfl,
      show (q.den : ℝ) = b by rw [← Int.cast_natCast q.den, hq_den]])
  have hconv : (Real.sqrt d).convergent i = q :=
    (by exact_mod_cast (Real.convs_eq_convergent (Real.sqrt d) i).symm.trans hi)
  exact ⟨i, by
      rw [(pqaGB_eq_conv hd_pos hns i).1,
        PaperLib.Dynamics.convNum_eq_num_convergent hirr i, hconv, hq_num],
    by rw [(pqaGB_eq_conv hd_pos hns i).2,
      ← Dynamics.den_convergent_eq_convDen hirr i, hconv, hq_den]⟩

private lemma neg_pell_approx {d x y : ℤ} (hd : 2 ≤ d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hsol : x ^ 2 - d * y ^ 2 = -1) : |(x : ℝ) / y - Real.sqrt d| < 1 / (2 * (y : ℝ) ^ 2) := by
  have hsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ d))
  have h1 : 1 < Real.sqrt d := (by rw [Real.lt_sqrt zero_le_one]; exact_mod_cast (by omega : 1 < d))
  have hyR : (0 : ℝ) < y := (by exact_mod_cast hy)
  have hsum_gt : 2 * (y : ℝ) < (x : ℝ) + (y : ℝ) * Real.sqrt d := by
    rcases eq_or_ne y 1 with rfl | hy1
    · push_cast; linarith [show (1 : ℝ) ≤ x by exact_mod_cast hx]
    · have : (y : ℝ) < x :=
        (by exact_mod_cast (by nlinarith [show 2 ≤ y by omega] : y < x))
      nlinarith
  have hsum_pos : 0 < (x : ℝ) + (y : ℝ) * Real.sqrt d := (by positivity)
  rw [show (x : ℝ) / y - Real.sqrt d = -1 / ((y : ℝ) * ((x : ℝ) + (y : ℝ) * Real.sqrt d)) by
      have : (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2 = -1 := (by exact_mod_cast hsol)
      field_simp [hyR.ne', hsum_pos.ne']; nlinarith [hsq, this],
    abs_div, abs_neg, abs_one, abs_of_pos (mul_pos hyR hsum_pos)]
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

private lemma pqa_zero_one_period_step {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    {m : ℕ} (hm : 0 < m) (hQm : pqaQ d 0 1 m = 1) :
    ∀ t : ℕ, pqaP d 0 1 (m + 1 + t) = pqaP d 0 1 (1 + t) ∧
      pqaQ d 0 1 (m + 1 + t) = pqaQ d 0 1 (1 + t) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have ha0 : pqaDigit d 0 1 0 = (Nat.sqrt d.toNat : ℤ) :=
    (by simp [pqaDigit_def, pqaDigitInt_def])
  have hdig : pqaDigit d 0 1 (j + 1) = 2 * Nat.sqrt d.toNat :=
    ha0 ▸ (pqaQ_eq_one_iff_pqaDigit_eq_two_mul hd hns j).mp hQm
  have hPm : pqaP d 0 1 (j + 1) = Nat.sqrt d.toNat := by
    have := pqaDigit_def d 0 1 (j + 1); rw [hQm, pqaDigitInt_def] at this
    simp only [zero_lt_one, ↓reduceIte, Int.ediv_one] at this; omega
  have hP0 : pqaP d 0 1 (j + 1 + 1) = pqaP d 0 1 1 := by
    rw [pqaP_succ, hdig, hQm, hPm, pqaP_succ, pqaP_zero, pqaQ_zero, ha0]; ring
  have hQ0 : pqaQ d 0 1 (j + 1 + 1) = pqaQ d 0 1 1 := by
    rw [pqaQ_succ, hQm, Int.ediv_one, pqaQ_succ, pqaQ_zero, Int.ediv_one, hP0]
  intro t; induction t with
  | zero => exact ⟨hP0, hQ0⟩
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc 1 t 1]
    have hP_t : pqaP d 0 1 (j + 1 + 1 + t + 1) = pqaP d 0 1 (1 + t + 1) := by
      rw [pqaP_succ, pqaP_succ, show pqaDigit d 0 1 (j + 1 + 1 + t) =
          pqaDigit d 0 1 (1 + t) by
        rw [pqaDigit_def, pqaDigit_def, ih.1, ih.2], ih.1, ih.2]
    exact ⟨hP_t, by rw [pqaQ_succ, pqaQ_succ, ih.2, hP_t]⟩

end PQHelpers

/-! ### Section 1: Minimal √d Continued-Fraction Period, Negative Pell, and Obstructions -/

section NegativePellSection
open Dynamics (convDen)
open PaperLib.Dynamics (convNum)
open PaperLib.NumberTheory.Pell (pqaG pqaB pqaQ pqaG_zero pqa_norm_invariant pqaQ_pos_of_zero_one
  exists_pqaQ_eq_one_of_sqrt isFundamental_of_sqrtCFPeriod natSqrt_sq_lt_and_lt_succ_sq
  fundOneSol fundOneX fundOneX_def fundOneY_def one_lt_fundOneX fundOneY_pos
  eq_fundOneSol_of_isFundamental isFundamental_fundOneSol odd_x_iff_even_y_of_odd_d)

/-- Minimal positive period length `m ≥ 1` of the PQa continued-fraction expansion of `√d`
(least `m ≥ 1` with `PaperLib.NumberTheory.Pell.pqaQ d 0 1 m = 1`) for nonsquare `d ≥ 2`,
defaulting to `0` otherwise. -/
noncomputable def sqrtCFMinPeriod (d : ℤ) : ℕ := by
  classical exact if h : 2 ≤ d ∧ ¬ IsSquare d then
    Nat.find (exists_pqaQ_eq_one_of_sqrt h.1 h.2) + 1 else 0

/-- For nonsquare `d ≥ 2`, `sqrtCFMinPeriod d` is strictly positive. -/
theorem sqrtCFMinPeriod_pos {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) : 0 < sqrtCFMinPeriod d := by
  classical rw [sqrtCFMinPeriod, dite_eq_left ⟨hd, hns⟩]; exact Nat.succ_pos _

/-- For nonsquare `d ≥ 2`, `PaperLib.NumberTheory.Pell.pqaQ d 0 1 (sqrtCFMinPeriod d) = 1`. -/
theorem pqaQ_sqrtCFMinPeriod_eq_one {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    pqaQ d 0 1 (sqrtCFMinPeriod d) = 1 := by
  classical rw [sqrtCFMinPeriod, dite_eq_left ⟨hd, hns⟩]
  exact Nat.find_spec (exists_pqaQ_eq_one_of_sqrt hd hns)

/-- Minimality of `sqrtCFMinPeriod d`: `PaperLib.NumberTheory.Pell.pqaQ d 0 1 k ≠ 1` for
`1 ≤ k < sqrtCFMinPeriod d`. -/
theorem pqaQ_ne_one_lt_sqrtCFMinPeriod {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < sqrtCFMinPeriod d) : pqaQ d 0 1 k ≠ 1 := by
  classical rw [sqrtCFMinPeriod, dite_eq_left ⟨hd, hns⟩] at hk2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  exact Nat.find_min (exists_pqaQ_eq_one_of_sqrt hd hns) (by omega)

/-- Any `k ≥ 1` with `PaperLib.NumberTheory.Pell.pqaQ d 0 1 k = 1` satisfies
`sqrtCFMinPeriod d ≤ k`. -/
theorem sqrtCFMinPeriod_le_of_pqaQ_eq_one {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    {k : ℕ} (hk1 : 1 ≤ k) (hQk : pqaQ d 0 1 k = 1) : sqrtCFMinPeriod d ≤ k := by
  by_contra! hlt; exact pqaQ_ne_one_lt_sqrtCFMinPeriod hd hns hk1 hlt hQk

/-- Characterization of `sqrtCFMinPeriod d` as least `m > 0` with
`PaperLib.NumberTheory.Pell.pqaQ d 0 1 m = 1`. -/
theorem sqrtCFMinPeriod_eq_of_pqaQ {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    {m : ℕ} (hm : 0 < m) (hQm : pqaQ d 0 1 m = 1)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < m → pqaQ d 0 1 k ≠ 1) : sqrtCFMinPeriod d = m := by
  refine le_antisymm (sqrtCFMinPeriod_le_of_pqaQ_eq_one hd hns hm hQm) ?_
  by_contra! hlt; exact hmin _ (sqrtCFMinPeriod_pos hd hns) hlt (pqaQ_sqrtCFMinPeriod_eq_one hd hns)

/-- Outside nonsquare `d ≥ 2`, `sqrtCFMinPeriod d` defaults to `0`. -/
theorem sqrtCFMinPeriod_of_not {d : ℤ} (h : ¬ (2 ≤ d ∧ ¬ IsSquare d)) : sqrtCFMinPeriod d = 0 := by
  classical rw [sqrtCFMinPeriod, dite_eq_right h]

/-- Periodicity of `Q_m = 1` at positive multiples `c * sqrtCFMinPeriod d` (`c ≥ 1`). -/
theorem pqaQ_mul_sqrtCFMinPeriod_eq_one {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (c : ℕ) (hc : 1 ≤ c) : pqaQ d 0 1 (c * sqrtCFMinPeriod d) = 1 := by
  set m := sqrtCFMinPeriod d; have hm := sqrtCFMinPeriod_pos hd hns
  have hQm := pqaQ_sqrtCFMinPeriod_eq_one hd hns
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc; induction k with
  | zero => simpa using hQm
  | succ k ih =>
    have hkm : 1 ≤ (k + 1) * m := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos k) hm)
    rw [show (k + 1 + 1) * m = m + 1 + ((k + 1) * m - 1) by rw [Nat.add_mul, one_mul]; omega,
      (pqa_zero_one_period_step hd hns hm hQm ((k + 1) * m - 1)).2,
      show 1 + ((k + 1) * m - 1) = (k + 1) * m by omega]
    exact ih (Nat.succ_pos k)

private lemma fundSign_neg_of_neg_pell {d x y : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hsol : x ^ 2 - d * y ^ 2 = -1) : Pell.fundSign d = -1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl; rcases eq_or_ne y 0 with rfl | hy
    · norm_num at hsol
    · nlinarith [Int.one_le_abs hy, sq_abs y]
  have hy0 : y ≠ 0 := (by rintro rfl; nlinarith [sq_nonneg x])
  refine (Pell.fundSign_eq_one_or_neg_one hd hns).resolve_left fun hpos ↦ ?_
  obtain ⟨k, -, hkx, hky⟩ := (Pell.isSignedPellSolution_pos_iff_exists_pell hd hns).mp
    ⟨Int.one_le_abs hx0, Int.one_le_abs hy0, Or.inr (by simpa [sq_abs] using hsol)⟩
  have hnorm := Pell.pellX_sq_sub_mul_pellY_sq d k
  rw [← hkx, ← hky, sq_abs, sq_abs, hpos, one_pow] at hnorm
  linarith

private lemma neg_pell_convergent_of_fund {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hneg : Pell.fundSign d = -1) : ∃ n : ℕ, pqaG d 0 1 n = Pell.fundX d ∧
      pqaB d 0 1 n = Pell.fundY d ∧ pqaQ d 0 1 (n + 1) = 1 ∧ Odd (n + 1) := by
  have hfy := Pell.one_le_fundY hd hns
  have hsol : Pell.fundX d ^ 2 - d * Pell.fundY d ^ 2 = -1 := (by rw [← Pell.fundSign_def, hneg])
  obtain ⟨n, hGn, hBn⟩ := pqa_of_coprime_approx hd hns hfy
    ⟨-Pell.fundX d, d * Pell.fundY d, by linear_combination -hsol⟩
    (neg_pell_approx hd (Pell.one_le_fundX d) hfy hsol)
  have hinv := (pqa_norm_invariant (P₀ := 0) (Q₀ := 1) hns one_ne_zero (one_dvd _) n).1
  rw [hGn, hBn, hsol, mul_one] at hinv; have hQp := pqaQ_pos_of_zero_one hd hns (n + 1)
  rcases neg_one_pow_eq_or (R := ℤ) (n + 1) with hp | hn
  · rw [hp, one_mul] at hinv; omega
  · rw [hn, neg_one_mul] at hinv; exact ⟨n, hGn, hBn, by omega,
      (Nat.even_or_odd (n + 1)).resolve_left fun hev ↦ by rw [hev.neg_one_pow] at hn; omega⟩

private lemma oddPeriod_conv_eq_fund {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hodd : Odd (sqrtCFMinPeriod d)) :
    let L := sqrtCFMinPeriod d
    0 < convNum (Real.sqrt d) (L - 1) ∧ 0 < (convDen (Real.sqrt d) (L - 1) : ℤ) ∧
      convNum (Real.sqrt d) (L - 1) ^ 2 - d * (convDen (Real.sqrt d) (L - 1) : ℤ) ^ 2 = -1 ∧
      Pell.fundSign d = -1 ∧ convNum (Real.sqrt d) (L - 1) = Pell.fundX d ∧
      (convDen (Real.sqrt d) (L - 1) : ℤ) = Pell.fundY d := by
  have hd2 := two_le_of_pos_not_isSquare hd hns; set L := sqrtCFMinPeriod d
  have hL := sqrtCFMinPeriod_pos hd2 hns; have hQL := pqaQ_sqrtCFMinPeriod_eq_one hd2 hns
  have hinv := (pqa_norm_invariant (P₀ := 0) (Q₀ := 1) hns one_ne_zero (one_dvd _) (L - 1)).1
  rw [Nat.sub_add_cancel hL, hQL, mul_one, mul_one, hodd.neg_one_pow] at hinv
  obtain ⟨hp_eq, hq_eq⟩ := pqaGB_eq_conv hd hns (L - 1)
  have hpq : convNum (Real.sqrt d) (L - 1) ^ 2 - d * (convDen (Real.sqrt d) (L - 1) : ℤ) ^ 2 = -1 :=
    (by rwa [← hp_eq, ← hq_eq])
  have hq_pos : 0 < (convDen (Real.sqrt d) (L - 1) : ℤ) :=
    (by exact_mod_cast Dynamics.one_le_convDen (irrational_sqrt_int hd hns) (L - 1))
  have hp_pos : 0 < convNum (Real.sqrt d) (L - 1) := by
    rw [← hp_eq]; have := pqaG_monotone_of_zero_one hd2 hns (Nat.zero_le (L - 1))
    rw [pqaG_zero, mul_one, sub_zero] at this; linarith [pqaDigit_ge_one_of_zero_one hd2 hns 0]
  have hneg := fundSign_neg_of_neg_pell hd2 hns hpq
  obtain ⟨n, _, _, hQn, _⟩ := neg_pell_convergent_of_fund hd2 hns hneg
  have hL_le := sqrtCFMinPeriod_le_of_pqaQ_eq_one hd2 hns (Nat.succ_pos n) hQn
  have hmono := pqaG_monotone_of_zero_one hd2 hns (by omega : L - 1 ≤ n)
  have hmin := Pell.fundX_le_of_isSignedPellSolution (by omega) (by rw [hq_eq]; omega) (Or.inr hinv)
  have hp_fx : convNum (Real.sqrt d) (L - 1) = Pell.fundX d := (by rw [← hp_eq]; omega)
  exact ⟨hp_pos, hq_pos, hpq, hneg, hp_fx, Pell.IsSignedPellSolution.eq_of_x_eq hd2 (Or.inr hpq)
    (hp_fx ▸ Pell.isSignedPellSolution_fund hd2 hns) (by omega) (by omega)
    (Pell.one_le_fundY hd2 hns)⟩

/-- **Negative Pell odd-period criterion**: for non-square `d > 0`, `x ^ 2 - d * y ^ 2 = -1`
is solvable in integers iff `sqrtCFMinPeriod d` is odd. -/
theorem negativePell_solvable_iff_oddPeriodLength {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ↔ Odd (sqrtCFMinPeriod d) := by
  have hd2 := two_le_of_pos_not_isSquare hd hns; set m := sqrtCFMinPeriod d
  have hm := sqrtCFMinPeriod_pos hd2 hns; have hQm := pqaQ_sqrtCFMinPeriod_eq_one hd2 hns
  constructor
  · rintro ⟨x, y, hsol⟩; have hneg := fundSign_neg_of_neg_pell hd2 hns hsol
    obtain ⟨n, hGn, _, hQn, _⟩ := neg_pell_convergent_of_fund hd2 hns hneg
    have hle := sqrtCFMinPeriod_le_of_pqaQ_eq_one hd2 hns (Nat.succ_pos n) hQn
    by_contra hnot; have hev := Nat.not_odd_iff_even.mp hnot
    obtain ⟨hfx, -, -, -⟩ := isFundamental_of_sqrtCFPeriod hd2
      (natSqrt_sq_lt_and_lt_succ_sq hd hns) hm hQm
      fun _ ↦ pqaQ_ne_one_lt_sqrtCFMinPeriod hd2 hns
    have h1sol := eq_fundOneSol_of_isFundamental
      (Pell.isFundamental_pell_two_of_fundSign_eq_neg_one hd2 hns hneg).2
    have hlt_g : Pell.fundX d < pqaG d 0 1 (m - 1) := by
      have h := Pell.pellX_lt_pellX_of_lt hd2 hns le_rfl (by decide : 1 < 2)
      rwa [Pell.pellX_one, ← show fundOneX d = Pell.pellX d 2 by
          rw [fundOneX_def, ← h1sol]; rfl,
        ← (by rwa [ite_eq_left hev] at hfx : pqaG d 0 1 (m - 1) = fundOneX d)] at h
    have hmono : pqaG d 0 1 (m - 1) ≤ Pell.fundX d :=
      (by simpa [hGn] using pqaG_monotone_of_zero_one hd2 hns (by omega : m - 1 ≤ n))
    omega
  · intro hodd
    have hinv := (pqa_norm_invariant (P₀ := 0) (Q₀ := 1) hns one_ne_zero (one_dvd _) (m - 1)).1
    rw [Nat.sub_add_cancel hm, hQm, mul_one, mul_one, hodd.neg_one_pow] at hinv
    exact ⟨pqaG d 0 1 (m - 1), pqaB d 0 1 (m - 1), hinv⟩

/-- When `sqrtCFMinPeriod d` is odd, the `(L - 1)`-th convergent `(p₀, q₀)` of `√d` satisfies
`0 < p₀`, `0 < q₀`, `p₀ ^ 2 - d * q₀ ^ 2 = -1`, and its square equals
`PaperLib.NumberTheory.Pell.fundOneSol d`. -/
theorem negativePell_fundamental_convergent {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hodd : Odd (sqrtCFMinPeriod d)) :
    let L := sqrtCFMinPeriod d; let p₀ := convNum (Real.sqrt d) (L - 1)
    let q₀ := (convDen (Real.sqrt d) (L - 1) : ℤ)
    0 < p₀ ∧ 0 < q₀ ∧ p₀ ^ 2 - d * q₀ ^ 2 = -1 ∧
      (fundOneSol d).x = p₀ ^ 2 + d * q₀ ^ 2 ∧ (fundOneSol d).y = 2 * p₀ * q₀ := by
  have hd2 := two_le_of_pos_not_isSquare hd hns
  obtain ⟨hp_pos, hq_pos, hpq, hneg, hp_fx, hq_fy⟩ := oddPeriod_conv_eq_fund hd hns hodd
  have h1sol := eq_fundOneSol_of_isFundamental
    (Pell.isFundamental_pell_two_of_fundSign_eq_neg_one hd2 hns hneg).2
  refine ⟨hp_pos, hq_pos, hpq, ?_, ?_⟩
  · rw [← h1sol, Pell.Solution₁.x_mk, show (2 : ℕ) = 1 + 1 by rfl, Pell.pellX_succ,
      Pell.pellX_one, Pell.pellY_one, hp_fx, hq_fy]; ring
  · rw [← h1sol, Pell.Solution₁.y_mk, show (2 : ℕ) = 1 + 1 by rfl, Pell.pellY_succ,
      Pell.pellX_one, Pell.pellY_one, hp_fx, hq_fy]; ring

/-- When `sqrtCFMinPeriod d` is odd, positive integer solutions `(x, y)` to `x ^ 2 - d * y ^ 2 = -1`
are precisely the odd powers `(p₀ + q₀ √d) ^ (2 * m + 1)` in `ℤ√d`. -/
theorem negativePell_allPositive_iff_oddPowers {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hodd : Odd (sqrtCFMinPeriod d)) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 - d * y ^ 2 = -1 ↔ ∃ m : ℕ,
      (⟨x, y⟩ : ℤ√d) = ⟨convNum (Real.sqrt d) (sqrtCFMinPeriod d - 1),
        (convDen (Real.sqrt d) (sqrtCFMinPeriod d - 1) : ℤ)⟩ ^ (2 * m + 1) := by
  have hd2 := two_le_of_pos_not_isSquare hd hns
  obtain ⟨_, _, _, hneg, hp_fx, hq_fy⟩ := oddPeriod_conv_eq_fund hd hns hodd
  rw [show (⟨convNum (Real.sqrt d) (sqrtCFMinPeriod d - 1),
        (convDen (Real.sqrt d) (sqrtCFMinPeriod d - 1) : ℤ)⟩ : ℤ√d) = Pell.fundZsqrtd d from
    Zsqrtd.ext hp_fx hq_fy]
  constructor
  · intro hsol
    obtain ⟨k, -, hkx, hky⟩ := (Pell.isSignedPellSolution_pos_iff_exists_pell hd2 hns).mp
      ⟨by omega, by omega, Or.inr hsol⟩
    have hnorm := Pell.pellX_sq_sub_mul_pellY_sq d k; rw [← hkx, ← hky, hsol, hneg] at hnorm
    obtain ⟨m, rfl⟩ := (Nat.even_or_odd k).resolve_left fun hev ↦
      by rw [hev.neg_one_pow] at hnorm; omega
    exact ⟨m, Zsqrtd.ext hkx hky⟩
  · rintro ⟨m, hm⟩; have hnorm := congrArg Zsqrtd.norm hm
    rw [Zsqrtd.norm_def, show x * x - d * y * y = x ^ 2 - d * y ^ 2 by ring,
      show (Pell.fundZsqrtd d ^ (2 * m + 1)).norm = (Pell.fundZsqrtd d).norm ^ (2 * m + 1) by
        simpa [Zsqrtd.normMonoidHom] using
          map_pow (Zsqrtd.normMonoidHom (d := d)) (Pell.fundZsqrtd d) (2 * m + 1),
      Pell.norm_fundZsqrtd, hneg, Odd.neg_one_pow ⟨m, rfl⟩] at hnorm; exact hnorm

/-- Real radical odd-power representation for positive solutions to `x ^ 2 - d * y ^ 2 = -1`. -/
theorem negativePell_realVal_oddPower {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hodd : Odd (sqrtCFMinPeriod d)) {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hsol : x ^ 2 - d * y ^ 2 = -1) : ∃ m : ℕ, (x : ℝ) + (y : ℝ) * Real.sqrt d =
      ((convNum (Real.sqrt d) (sqrtCFMinPeriod d - 1) : ℝ) +
        (convDen (Real.sqrt d) (sqrtCFMinPeriod d - 1) : ℝ) * Real.sqrt d) ^ (2 * m + 1) := by
  obtain ⟨m, hm⟩ := (negativePell_allPositive_iff_oddPowers hd hns hodd hx hy).mp hsol
  exact ⟨m, by
    simpa [map_pow] using congrArg
      (Zsqrtd.lift ⟨Real.sqrt d, by rw [← sq, Real.sq_sqrt (by exact_mod_cast hd.le)]⟩) hm⟩

/-- **Modular obstruction at primes `q ≡ 3 (mod 4)`**: if a prime `q ≡ 3 (mod 4)` divides `d`,
then `x ^ 2 - d * y ^ 2 = -1` has no integer solution. -/
theorem not_negativePell_of_prime_three_mod_four_dvd {d : ℤ} {q : ℕ} (hq : q.Prime)
    (hq3 : q % 4 = 3) (hdvd : (q : ℤ) ∣ d) : ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩; have : Fact q.Prime := ⟨hq⟩; obtain ⟨t, rfl⟩ := hdvd
  have hcast : ((x ^ 2 + 1 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr ⟨t * y ^ 2, by linear_combination hxy⟩
  exact ((ZMod.exists_sq_eq_neg_one_iff (p := q)).mp ⟨(x : ZMod q), by
    rw [← sq]; exact (eq_neg_of_add_eq_zero_left (by simpa using hcast)).symm⟩) hq3

/-- **Modular obstruction at `4 ∣ d`**: if `4 ∣ d`, `x ^ 2 - d * y ^ 2 = -1` is unsolvable. -/
theorem not_negativePell_of_four_dvd {d : ℤ} (hdvd : (4 : ℤ) ∣ d) :
    ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩; obtain ⟨t, rfl⟩ := hdvd; have := sq_emod_four_eq_zero_or_one x
  have : x ^ 2 = 4 * (t * y ^ 2) - 1 := (by linear_combination hxy); omega

/-- **Modular obstruction at `d ≡ 3 (mod 4)`**: if `d % 4 = 3`, `x ^ 2 - d * y ^ 2 = -1`
is unsolvable. -/
theorem not_negativePell_of_mod_four_eq_three {d : ℤ} (hd3 : d % 4 = 3) :
    ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩; have hmod : (x ^ 2 - d * y ^ 2) % 4 = (-1 : ℤ) % 4 := (by rw [hxy])
  rw [Int.sub_emod, Int.mul_emod, hd3] at hmod
  rcases sq_emod_four_eq_zero_or_one x with hx | hx <;>
    rcases sq_emod_four_eq_zero_or_one y with hy | hy <;> rw [hx, hy] at hmod <;> omega

private lemma even_period_of_unsolvable {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hun : ¬ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) : Even (sqrtCFMinPeriod d) :=
  Nat.not_odd_iff_even.mp <| mt (negativePell_solvable_iff_oddPeriodLength hd hns).mpr hun

/-- If `d > 0` is nonsquare and divisible by a prime `q ≡ 3 (mod 4)`, `sqrtCFMinPeriod d` is
even. -/
theorem even_sqrtCFMinPeriod_of_prime_three_mod_four_dvd {d : ℤ} {q : ℕ} (hd : 0 < d)
    (hns : ¬ IsSquare d) (hq : q.Prime) (hq3 : q % 4 = 3) (hdvd : (q : ℤ) ∣ d) :
    Even (sqrtCFMinPeriod d) :=
  even_period_of_unsolvable hd hns (not_negativePell_of_prime_three_mod_four_dvd hq hq3 hdvd)

/-- If `d > 0` is nonsquare and divisible by `4`, `sqrtCFMinPeriod d` is even. -/
theorem even_sqrtCFMinPeriod_of_four_dvd {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hdvd : (4 : ℤ) ∣ d) : Even (sqrtCFMinPeriod d) :=
  even_period_of_unsolvable hd hns (not_negativePell_of_four_dvd hdvd)

/-- If `d > 0` is nonsquare and `d % 4 = 3`, `sqrtCFMinPeriod d` is even. -/
theorem even_sqrtCFMinPeriod_of_mod_four_eq_three {d : ℤ} (hd : 0 < d) (hns : ¬ IsSquare d)
    (hd3 : d % 4 = 3) : Even (sqrtCFMinPeriod d) :=
  even_period_of_unsolvable hd hns (not_negativePell_of_mod_four_eq_three hd3)

/-! ### Section 2: Legendre–Dirichlet Theorem for Primes `p ≡ 1 (mod 4)` -/

/-- **Legendre–Dirichlet theorem**: for every prime `p ≡ 1 (mod 4)`, `x ^ 2 - p * y ^ 2 = -1`
has a positive integer solution `(x, y)` with `0 < x` and `0 < y`. -/
theorem primeOneModFour_negativePell_alwaysSolvable {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ^ 2 - (p : ℤ) * y ^ 2 = -1 := by
  have hp5 : 5 ≤ p := (by have := hp.two_le; omega); have hp_ge2Z : (2 : ℤ) ≤ p := (by omega)
  have hns := not_isSquare_prime_int hp; let s := fundOneSol (p : ℤ)
  have hx1 : 1 < s.x := (by simpa [s, fundOneX_def] using one_lt_fundOneX hp_ge2Z hns)
  have hy0 : 0 < s.y := (by simpa [s, fundOneY_def] using fundOneY_pos hp_ge2Z hns)
  have hprop := s.prop
  have hodd_x : Odd s.x := by
    by_contra hx_not; obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hx_not
    have hmod : (s.x ^ 2 - (p : ℤ) * s.y ^ 2) % 4 = 1 := (by rw [hprop]; norm_num)
    rw [Int.sub_emod, Int.mul_emod, show (p : ℤ) % 4 = 1 by omega,
      show s.x ^ 2 % 4 = 0 by rw [show s.x ^ 2 = 4 * k ^ 2 by rw [hk]; ring]; omega] at hmod
    rcases sq_emod_four_eq_zero_or_one s.y with h | h <;> rw [h] at hmod <;> omega
  have heven_y := (odd_x_iff_even_y_of_odd_d (Int.odd_iff.mpr (by omega)) hprop).mp hodd_x
  lift s.x to ℕ using (by omega) with xN hxN; lift s.y to ℕ using (by omega) with yN hyN
  obtain ⟨z, hz⟩ : ∃ z, yN = 2 * z := (by obtain ⟨k, hk⟩ := heven_y; exact ⟨k.toNat, by omega⟩)
  have hxN_ge5 : 5 ≤ xN := (by nlinarith [show (2 : ℤ) ≤ yN by omega])
  have hxN_odd : Odd xN := (by obtain ⟨k, hk⟩ := hodd_x; exact ⟨k.toNat, by omega⟩)
  set a : ℕ := (xN - 1) / 2; set b : ℕ := (xN + 1) / 2; have hb_eq : b = a + 1 := (by omega)
  have hab : a * b = p * z ^ 2 := by
    obtain ⟨k, hk⟩ := hxN_odd
    have hZ : (4 : ℤ) * (a * b : ℕ) = (4 : ℤ) * (p * z ^ 2 : ℕ) := by
      push_cast; rw [show (xN : ℤ) = 2 * a + 1 by exact_mod_cast (by omega : xN = 2 * a + 1),
        show (yN : ℤ) = 2 * z by exact_mod_cast hz] at hprop
      rw [show (b : ℤ) = a + 1 by exact_mod_cast hb_eq]; linear_combination hprop
    exact_mod_cast mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hZ
  have hcop : Nat.Coprime a b := hb_eq ▸ Nat.coprime_of_dvd fun q hq hqa hqb ↦
    hq.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hqa).mp hqb))
  rcases hp.dvd_mul.mp ⟨z ^ 2, hab⟩ with hpa | hpb
  · exfalso; obtain ⟨u, v, ha_eq, hb_eq2⟩ := nat_coprime_mul_eq_prime_sq hp hcop hab hpa
    have hv2 : 2 ≤ v := (by have : 3 ≤ v ^ 2 := (by rw [← hb_eq2]; omega); nlinarith)
    have hv_lt : (v : ℤ) < xN := (by have := Nat.le_self_pow two_ne_zero v; omega)
    have hsol' : (v : ℤ) ^ 2 - (p : ℤ) * (u : ℤ) ^ 2 = 1 := by zify at ha_eq hb_eq2 hb_eq; linarith
    have hmin := (isFundamental_fundOneSol hp_ge2Z hns).2.2 (show 1 <
      (Pell.Solution₁.mk (v : ℤ) (u : ℤ) hsol').x by simp only [Pell.Solution₁.x_mk]; omega)
    simp only [Pell.Solution₁.x_mk] at hmin; rw [← hxN] at hmin; omega
  · obtain ⟨u, v, hb_eq2, ha_eq⟩ :=
      nat_coprime_mul_eq_prime_sq hp hcop.symm (mul_comm a b ▸ hab) hpb
    have hv_pos : (0 : ℤ) < v := (by have : 0 < v ^ 2 := (by rw [← ha_eq]; omega); nlinarith)
    have hu_pos : (0 : ℤ) < u :=
      (by exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb_eq2; omega)
    zify at ha_eq hb_eq2 hb_eq; exact ⟨v, u, hv_pos, hu_pos, by linarith⟩

/-- Corollary of Legendre–Dirichlet: for every prime `p ≡ 1 (mod 4)`, `sqrtCFMinPeriod p` is
odd. -/
theorem primeOneModFour_oddPeriodLength {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    Odd (sqrtCFMinPeriod (p : ℤ)) := by
  obtain ⟨x, y, -, -, hsol⟩ := primeOneModFour_negativePell_alwaysSolvable hp hp1
  exact (negativePell_solvable_iff_oddPeriodLength (by omega : (0 : ℤ) < p)
    (not_isSquare_prime_int hp)).mp ⟨x, y, hsol⟩

end NegativePellSection

/-! ### Section 3: Generalized Pell Orbit Finiteness, Fundamental Domain, and Witnesses -/

section GeneralizedPellSection
open _root_.Pell (Solution₁)
open PaperLib.NumberTheory.Pell (GenSolution fundOneSol fundOneX fundOneY fundOneX_def fundOneY_def
  one_lt_fundOneX fundOneY_pos eq_fundOneSol_of_isFundamental odd_zpow_smul_iff)

/-- **Generalized Pell orbit finiteness**: for nonsquare `d ≥ 2` and any `N : ℤ`,
`Quotient (PaperLib.NumberTheory.Pell.GenSolution.fundOrbitSetoid d N)` is finite. -/
theorem generalizedPell_normN_finiteOrbitClasses {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (N : ℤ) : Finite (Quotient (GenSolution.fundOrbitSetoid d N)) :=
  GenSolution.finite_quotient_fundOrbitSetoid hd hns N

/-- **Explicit bounded fundamental-domain representative theorem**: for nonsquare `d ≥ 2` and
`N : ℤ`, there exists `R : Finset (PaperLib.NumberTheory.Pell.GenSolution d N)` meeting every orbit
with explicit quadratic and linear coordinate bounds. -/
theorem generalizedPell_boundedFundamentalDomain {d : ℤ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (N : ℤ) : ∃ R : Finset (GenSolution d N),
      (∀ s : GenSolution d N, ∃ r ∈ R, (GenSolution.fundOrbitSetoid d N).r r s) ∧
      ∀ r ∈ R, (0 < N → 2 * r.y ^ 2 ≤ N * (fundOneY d) ^ 2 ∧
          2 * r.x ^ 2 ≤ N * ((fundOneX d) ^ 2 + 1)) ∧
        (N < 0 → 2 * d * r.y ^ 2 ≤ (-N) * (fundOneX d + 1) ∧
          2 * r.x ^ 2 ≤ (-N) * (fundOneX d + 1)) ∧
        (N = 0 → r.x = 0 ∧ r.y = 0) ∧
        |r.x| ≤ (|N| + 1) * (fundOneX d ^ 2 + fundOneX d + 1) ∧
        |r.y| ≤ (|N| + 1) * (fundOneY d ^ 2 + fundOneX d + 1) := by
  classical
  set ε := fundOneSol d
  have hεx : 1 < ε.x := (by simpa [ε, fundOneX_def] using one_lt_fundOneX hd hns)
  have hεy : 0 < ε.y := (by simpa [ε, fundOneY_def] using fundOneY_pos hd hns)
  set Bx : ℤ := (|N| + 1) * (ε.x ^ 2 + ε.x + 1); set By : ℤ := (|N| + 1) * (ε.y ^ 2 + ε.x + 1)
  let cond : GenSolution d N → Prop := fun r ↦
    (0 < N → 2 * r.y ^ 2 ≤ N * ε.y ^ 2 ∧ 2 * r.x ^ 2 ≤ N * (ε.x ^ 2 + 1)) ∧
    (N < 0 → 2 * d * r.y ^ 2 ≤ (-N) * (ε.x + 1) ∧ 2 * r.x ^ 2 ≤ (-N) * (ε.x + 1)) ∧
    (N = 0 → r.x = 0 ∧ r.y = 0) ∧ |r.x| ≤ Bx ∧ |r.y| ≤ By
  let valid := ((Finset.Icc (-Bx) Bx).product (Finset.Icc (-By) By)).filter fun p ↦
    ∃ h : p.1 ^ 2 - d * p.2 ^ 2 = N, cond (GenSolution.mk p.1 p.2 h)
  let R : Finset (GenSolution d N) := valid.attach.image fun p ↦
    GenSolution.mk p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.choose
  refine ⟨R, ?_, fun r hr ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
    rw [fundOneX_def, fundOneY_def]; exact (Finset.mem_filter.mp p.2).2.choose_spec⟩
  intro s
  have abs_le_sq (z : ℤ) : |z| ≤ z ^ 2 :=
    if hz : z = 0 then by simp [hz] else by have := Int.one_le_abs hz; nlinarith [sq_abs z]
  have hxy_bd (t : GenSolution d N)
      (hp : 0 < N → 2 * t.y ^ 2 ≤ N * ε.y ^ 2 ∧ 2 * t.x ^ 2 ≤ N * (ε.x ^ 2 + 1))
      (hn : N < 0 → 2 * d * t.y ^ 2 ≤ (-N) * (ε.x + 1) ∧ 2 * t.x ^ 2 ≤ (-N) * (ε.x + 1))
      (hz : N = 0 → t.x = 0 ∧ t.y = 0) : cond t := by
    refine ⟨hp, hn, hz, (abs_le_sq t.x).trans ?_, (abs_le_sq t.y).trans ?_⟩ <;>
      rcases lt_trichotomy N 0 with hN | hN | hN <;> simp only [Bx, By] <;>
      [have := (hn hN).2; rw [(hz hN).1, zero_pow two_ne_zero, hN, abs_zero]; have := (hp hN).2;
       have := (hn hN).1; rw [(hz hN).2, zero_pow two_ne_zero, hN, abs_zero]; have := (hp hN).1] <;>
      nlinarith [neg_le_abs N, le_abs_self N, abs_nonneg N, hεx, sq_nonneg ε.y]
  have hrep : ∃ n : ℤ, cond (ε ^ n • s) := by
    rcases lt_trichotomy N 0 with hN | rfl | hN
    · have hy0 := GenSolution.y_ne_zero_of_neg hN s; set t := if 0 < s.y then s else -s
      have ht_y : 0 < t.y := by
        dsimp [t]; split_ifs with h
        · exact h
        · rw [GenSolution.y_neg]; omega
      obtain ⟨n, hn⟩ :=
        GenSolution.exists_isMinimalPosY_of_pos_y hN (zero_lt_one.trans hεx) hεy.le ht_y
      have hbd := hn.two_mul_d_mul_y_sq_le hεx hεy.le
      have hsm : (ε ^ n • (-s)).y = -(ε ^ n • s).y := by
        rw [GenSolution.smul_neg, GenSolution.y_neg]
      have hysq : (ε ^ n • t).y ^ 2 = (ε ^ n • s).y ^ 2 := by
        by_cases hs : 0 < s.y
        · rw [show t = s from ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        · rw [show t = -s from ite_eq_right_iff.mpr fun h ↦ absurd h hs, hsm, neg_sq]
      rw [hysq] at hbd; exact ⟨n, hxy_bd _ (fun _ ↦ by omega)
        (fun _ ↦ ⟨hbd, by have := (ε ^ n • s).prop_x; nlinarith⟩) (fun _ ↦ by omega)⟩
    · obtain ⟨hx0, hy0⟩ := GenSolution.eq_zero_of_not_isSquare hns s
      exact ⟨0, hxy_bd _ (fun _ ↦ by omega) (fun _ ↦ by omega) fun _ ↦ by simp [hx0, hy0]⟩
    · obtain ⟨n, hn⟩ := GenSolution.exists_two_mul_y_sq_le_of_pos hN hεy.ne' s
      have := mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ d)
      have := congrArg (N * ·) ε.prop_y; have := (ε ^ n • s).prop_x
      exact ⟨n, hxy_bd _ (fun _ ↦ ⟨hn, by linarith⟩) (fun _ ↦ by omega) (fun _ ↦ by omega)⟩
  obtain ⟨n, hn⟩ := hrep; set r := ε ^ n • s
  have hmem : (r.x, r.y) ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp hn.2.2.2.1), Finset.mem_Icc.mpr (abs_le.mp hn.2.2.2.2)⟩,
    r.prop, by rwa [GenSolution.ext_coords (GenSolution.x_mk _ _ _) (GenSolution.y_mk _ _ _)]⟩
  refine ⟨GenSolution.mk r.x r.y (Finset.mem_filter.mp hmem).2.choose,
    Finset.mem_image.mpr ⟨⟨(r.x, r.y), hmem⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
  rw [GenSolution.fundOrbitSetoid_r, GenSolution.orbitRel_iff]; refine ⟨-n, ?_⟩
  rw [GenSolution.ext_coords (GenSolution.x_mk _ _ _) (GenSolution.y_mk _ _ _)]
  change ε ^ (-n) • (ε ^ n • s) = s
  rw [← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

private lemma fundOneSol_eq_mk_of {d x y : ℤ} (hx : 1 < x) (hy : 0 < y)
    (hp : x ^ 2 - d * y ^ 2 = 1) (hk : ∀ b : Solution₁ d, 1 < b.x → b.x < x →
      1 ≤ |b.y| → b.x ^ 2 = 1 + d * |b.y| ^ 2 → False) : fundOneSol d = Solution₁.mk x y hp := by
  refine (eq_fundOneSol_of_isFundamental ⟨by rw [Solution₁.x_mk]; exact hx,
    by rw [Solution₁.y_mk]; exact hy, fun {b} hb ↦ ?_⟩).symm
  by_contra! hlt; simp only [Solution₁.x_mk] at hlt
  exact hk b hb hlt (Int.one_le_abs (Solution₁.y_ne_zero_of_one_lt_x hb))
    (by have := b.prop; rw [← sq_abs b.y] at this; linarith)

private lemma fundOneSol_five : fundOneSol 5 = Solution₁.mk 9 4 (by decide) :=
  fundOneSol_eq_mk_of (by decide) (by decide) (by decide) fun b _ _ _ hsq ↦ by
    have : |b.y| ≤ 3 := (by nlinarith)
    rcases (by omega : |b.y| = 1 ∨ |b.y| = 2 ∨ |b.y| = 3) with h | h | h <;>
      rw [h] at hsq <;> interval_cases b.x <;> omega

private lemma fundOneSol_seven : fundOneSol 7 = Solution₁.mk 8 3 (by decide) :=
  fundOneSol_eq_mk_of (by decide) (by decide) (by decide) fun b _ _ _ hsq ↦ by
    have : |b.y| ≤ 2 := (by nlinarith)
    rcases (by omega : |b.y| = 1 ∨ |b.y| = 2) with h | h <;>
      rw [h] at hsq <;> interval_cases b.x <;> omega

/-- Generalized Pell orbit witness for `x ^ 2 - 5 * y ^ 2 = 4`. -/
theorem generalizedPell_d5_norm4_orbit_witness :
    Finite (Quotient (GenSolution.fundOrbitSetoid 5 4)) ∧
    let s₂₀ : GenSolution 5 4 := GenSolution.mk 2 0 (by decide)
    let s₃₁ : GenSolution 5 4 := GenSolution.mk 3 1 (by decide)
    let s₃m₁ : GenSolution 5 4 := GenSolution.mk 3 (-1) (by decide)
    let s₇₃ : GenSolution 5 4 := GenSolution.mk 7 3 (by decide)
    let sm₂₀ : GenSolution 5 4 := GenSolution.mk (-2) 0 (by decide)
    ¬ (GenSolution.fundOrbitSetoid 5 4).r s₂₀ s₃₁ ∧
    ¬ (GenSolution.fundOrbitSetoid 5 4).r s₃₁ s₃m₁ ∧
    ¬ (GenSolution.fundOrbitSetoid 5 4).r s₂₀ sm₂₀ ∧
    (GenSolution.fundOrbitSetoid 5 4).r s₃m₁ s₇₃ := by
  have hns := not_isSquare_prime_int (by norm_num : Nat.Prime 5)
  refine ⟨generalizedPell_normN_finiteOrbitClasses (by decide) hns 4, ?_⟩; dsimp only
  let s₂₀ : GenSolution 5 4 := GenSolution.mk 2 0 (by decide)
  let s₃₁ : GenSolution 5 4 := GenSolution.mk 3 1 (by decide)
  have hε := fundOneSol_five; have hεx : (fundOneSol 5).x = 9 := hε ▸ rfl
  have hεy : (fundOneSol 5).y = 4 := hε ▸ rfl
  have hix : (fundOneSol 5)⁻¹.x = 9 := (by rw [Solution₁.x_inv, hεx])
  have hiy : (fundOneSol 5)⁻¹.y = -4 := (by rw [Solution₁.y_inv, hεy])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [GenSolution.fundOrbitSetoid_r, GenSolution.orbitRel_iff]; rintro ⟨n, hn⟩
    have hpar : ¬ (Odd (fundOneSol 5).x ∧ Odd (fundOneSol 5).y) := (by rw [hεx, hεy]; decide)
    have h1 := (odd_zpow_smul_iff hpar s₂₀ n).mp
      ⟨by rw [congrArg GenSolution.x hn, GenSolution.x_mk]; decide,
       by rw [congrArg GenSolution.y hn, GenSolution.y_mk]; decide⟩
    simp only [s₂₀, GenSolution.x_mk] at h1; exact absurd h1.1 (by decide)
  · rw [GenSolution.fundOrbitSetoid_r, GenSolution.orbitRel_iff]; rintro ⟨n, hn⟩
    have hpow : ∀ k : ℕ, (0 < (fundOneSol 5 ^ k • s₃₁).x ∧ 1 ≤ (fundOneSol 5 ^ k • s₃₁).y) ∧
        (0 < ((fundOneSol 5)⁻¹ ^ (k + 1) • s₃₁).x ∧
        ((fundOneSol 5)⁻¹ ^ (k + 1) • s₃₁).y ≤ -3) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, one_smul, pow_one, GenSolution.x_smul, GenSolution.y_smul, hix, hiy]
        simp only [s₃₁, GenSolution.x_mk, GenSolution.y_mk]
        exact ⟨⟨by decide, le_rfl⟩, ⟨by omega, by omega⟩⟩
      | succ k ih =>
        rw [pow_succ', mul_smul, pow_succ', mul_smul]
        generalize fundOneSol 5 ^ k • s₃₁ = t at ih ⊢
        generalize (fundOneSol 5)⁻¹ ^ (k + 1) • s₃₁ = u at ih ⊢
        rw [GenSolution.x_smul, GenSolution.y_smul, GenSolution.x_smul, GenSolution.y_smul,
          hεx, hεy, hix, hiy]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hy := congrArg GenSolution.y hn; rw [GenSolution.y_mk] at hy
    rcases n with k | k
    · have h := (hpow k).1.2; rw [Int.ofNat_eq_natCast, zpow_natCast] at hy
      dsimp only [s₃₁] at h; rw [hy] at h; omega
    · have h := (hpow k).2.2; rw [zpow_negSucc, ← inv_pow] at hy
      dsimp only [s₃₁] at h; rw [hy] at h; omega
  · rw [GenSolution.fundOrbitSetoid_r, GenSolution.orbitRel_iff]; rintro ⟨n, hn⟩
    have hax : 0 < (fundOneSol 5).x := (by rw [hεx]; decide)
    have hx := (GenSolution.x_pos_zpow_smul_iff_of_pos
      (by decide : (0 : ℤ) < 4) hax s₂₀ n).mpr (by decide)
    have hx' := congrArg GenSolution.x hn; rw [GenSolution.x_mk] at hx'
    dsimp only [s₂₀] at hx; rw [hx'] at hx; omega
  · rw [GenSolution.fundOrbitSetoid_r, GenSolution.orbitRel_iff]
    exact ⟨1, by rw [zpow_one, hε]; apply GenSolution.ext_coords <;>
      simp [Solution₁.x_mk, Solution₁.y_mk]⟩

/-- Generalized Pell orbit witness for `x ^ 2 - 7 * y ^ 2 = -3`: cardinality `4`. -/
theorem generalizedPell_d7_normNeg3_orbit_witness :
    Nat.card (Quotient (GenSolution.fundOrbitSetoid 7 (-3))) = 4 := by
  have hns := not_isSquare_prime_int (by norm_num : Nat.Prime 7); have hε := fundOneSol_seven
  have hax : 1 < (fundOneSol 7).x := (by rw [hε, Solution₁.x_mk]; decide)
  rw [GenSolution.fundOrbitSetoid_def,
    GenSolution.card_quotient_eq_two_mul_posY (by decide : (-3 : ℤ) < 0) hax]
  let r₁ : GenSolution 7 (-3) := GenSolution.mk 2 1 (by decide)
  let r₂ : GenSolution 7 (-3) := GenSolution.mk (-2) 1 (by decide)
  have hne : r₁ ≠ r₂ := fun h ↦ by have := congrArg GenSolution.x h; simp [r₁, r₂] at this
  let R : Finset (GenSolution 7 (-3)) := {r₁, r₂}
  have hmin : ∀ r ∈ R, GenSolution.IsMinimalPosY (fundOneSol 7) r := fun r hr ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;>
      simp [GenSolution.isMinimalPosY_iff, hε, r₁, r₂, Solution₁.x_mk, Solution₁.y_mk]
  have hcover : ∀ t : GenSolution 7 (-3), GenSolution.IsMinimalPosY (fundOneSol 7) t →
      ∃ r ∈ R, r = t ∨ fundOneSol 7 • r = t ∨ (fundOneSol 7)⁻¹ • r = t := fun t ht ↦ by
    have hbd := ht.two_mul_d_mul_y_sq_le hax (by rw [hε, Solution₁.y_mk]; decide)
    rw [hε, Solution₁.x_mk] at hbd; have hty_eq1 : t.y = 1 := (by nlinarith [ht.1])
    have htx_sq : t.x ^ 2 = 2 ^ 2 := (by have := t.prop; rw [hty_eq1] at this; linarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp htx_sq with htx | htx
    · exact ⟨r₁, Finset.mem_insert_self _ _, Or.inl (GenSolution.ext_coords
        (by rw [GenSolution.x_mk]; exact htx.symm) (by rw [GenSolution.y_mk]; exact hty_eq1.symm))⟩
    · exact ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inl
        (GenSolution.ext_coords (by rw [GenSolution.x_mk]; exact htx.symm)
          (by rw [GenSolution.y_mk]; exact hty_eq1.symm))⟩
  have hdisj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → fundOneSol 7 • a ≠ b ∧ (fundOneSol 7)⁻¹ • a ≠ b := by
    intro a ha b hb hab; rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab |
      (constructor <;> intro h <;> have hy := congrArg GenSolution.y h <;>
        simp [hε, r₁, r₂, Solution₁.x_inv, Solution₁.y_inv, Solution₁.x_mk, Solution₁.y_mk] at hy)
  have hposY := GenSolution.card_posY_fundOrbit_eq_of_minimal_reps
    (by decide : (2 : ℤ) ≤ 7) hns (by decide : (-3 : ℤ) < 0) R hmin hcover hdisj
  rw [GenSolution.posYFundOrbitSetoid_def] at hposY; rw [hposY, Finset.card_pair hne]

end GeneralizedPellSection

end NumberTheory.ChakravalaErdosKac

end
