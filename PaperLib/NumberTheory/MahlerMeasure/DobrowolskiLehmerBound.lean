module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.MahlerMeasure.CantorStrausVandermonde
import PaperLib.NumberTheory.MahlerMeasure.JensenMahlerHeight
import PaperLib.NumberTheory.MahlerMeasure.KroneckerCyclotomicUnit
import PaperLib.NumberTheory.MahlerMeasure.SmythMahlerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dobrowolski's Theorem on Lehmer's Problem

This module proves Dobrowolski's asymptotic lower bound on the Mahler measure of nonzero
non-cyclotomic algebraic integers of degree `d ≥ 3`,
$$\log M(\alpha) \ge c \left(\frac{\log \log d}{\log d}\right)^3$$
with the explicit constant `c = 1 / 100000`, proved unconditionally under standard Lean axioms from
`PaperLib.NumberTheory.MahlerMeasure.CantorStrausVandermonde` and Chebyshev prime estimates.

## Main results

* **Single-prime bound and Dobrowolski's theorem**:
  `PaperLib.NumberField.dobrowolski_single_prime_bound`,
  `PaperLib.NumberField.dobrowolski_mahlerMeasure_lower_bound`,
  `PaperLib.Polynomial.dobrowolski_mahlerMeasure_lower_bound`, and
  `PaperLib.NumberField.dobrowolski_theorem`.

Internal non-vacuity sanity checks for the plastic cubic and Lehmer's degree-10 reciprocal
polynomial are also verified as private witnesses.

## References

* E. Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*,
  Acta Arith. 34 (1979), 391–401.
* D. C. Cantor and E. G. Straus, *On a conjecture of D. H. Lehmer*, Acta Arith. 42 (1982),
  97–100.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Section 4.4.
-/

open scoped Polynomial Real
open Polynomial (X C)

public section

namespace PaperLib.NumberField

private theorem minpoly_natDegree_le_of_mem_adjoin {F : Type*} [Field F] [CharZero F]
    {α β : F} (hα : IsAlgebraic ℚ α) (hβ : β ∈ IntermediateField.adjoin ℚ ({α} : Set F)) :
    (minpoly ℚ β).natDegree ≤ (minpoly ℚ α).natDegree := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have hβ_int : IsIntegral ℚ β :=
    (Algebra.IsIntegral.isIntegral (R := ℚ)
      (⟨β, hβ⟩ : IntermediateField.adjoin ℚ ({α} : Set F))).map (IntermediateField.val _)
  have hle : IntermediateField.adjoin ℚ ({β} : Set F) ≤
      IntermediateField.adjoin ℚ ({α} : Set F) :=
    IntermediateField.adjoin_simple_le_iff.mpr hβ
  have hfin_le : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set F)) ≤
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set F)) :=
    Submodule.finrank_mono (show (IntermediateField.adjoin ℚ ({β} : Set F)).toSubalgebra.toSubmodule
      ≤ (IntermediateField.adjoin ℚ ({α} : Set F)).toSubalgebra.toSubmodule from hle)
  rwa [IntermediateField.adjoin.finrank hβ_int, IntermediateField.adjoin.finrank hα.isIntegral]
    at hfin_le

private theorem minpoly_int_natDegree_eq {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) :
    (minpoly ℤ α).natDegree = (minpoly ℚ α).natDegree := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα,
    (minpoly.monic hα).natDegree_map (algebraMap ℤ ℚ)]

end PaperLib.NumberField

/-! ### Section 4: Single-prime bound, Chebyshev bounds, and Dobrowolski's theorem -/

namespace PaperLib.NumberField

/-- **Single-prime Mahler measure lower bound**: every nonzero non-cyclotomic algebraic integer
`α` of degree `d` satisfies `log M(α) ≥ log 2 / (16 d + 2)`. -/
theorem dobrowolski_single_prime_bound {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    Real.log 2 / (16 * ((minpoly ℚ α).natDegree : ℝ) + 2) ≤
      Real.log (TauCeti.mahlerMeasure α) := by
  suffices h : ∀ d : ℕ, ∀ α : F, IsIntegral ℤ α → α ≠ 0 → (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
      (minpoly ℚ α).natDegree = d →
      Real.log 2 / (16 * (d : ℝ) + 2) ≤ Real.log (TauCeti.mahlerMeasure α) from
    h _ α hα h0 hnot rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro α hα h0 hnot hd
    by_cases hd2 : d ≤ 2
    · have h25 :=
        PaperLib.NumberField.log_mahlerMeasure_ge_two_fifths_of_degree_le_two hα h0 hnot
          (hd.symm ▸ hd2)
      have hlog2_lt := Real.log_two_lt_d9
      calc Real.log 2 / (16 * (d : ℝ) + 2)
        _ ≤ Real.log 2 / 2 := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num))
            (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
        _ ≤ 2 / 5 := by linarith
        _ ≤ Real.log (TauCeti.mahlerMeasure α) := h25
    · push Not at hd2
      obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (4 * d) (by omega)
      have hp_deg_le : (minpoly ℚ (α ^ p)).natDegree ≤ d := by
        rw [← hd]
        exact minpoly_natDegree_le_of_mem_adjoin hα.tower_top.isAlgebraic
          (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
      by_cases hlt : (minpoly ℚ (α ^ p)).natDegree < d
      · obtain ⟨β, hβ_int, hβ0, hβnot, hβ_deg, hβ_log⟩ :=
          PaperLib.NumberField.exists_degree_reduction_of_pow_natDegree_lt hα h0 hnot hp_prime
            (hd.symm ▸ hlt)
        rw [hd] at hβ_deg
        have hih := ih _ hβ_deg β hβ_int hβ0 hβnot rfl
        have hden_le : 16 * ((minpoly ℚ β).natDegree : ℝ) + 2 ≤ 16 * (d : ℝ) + 2 := by
          have : ((minpoly ℚ β).natDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hβ_deg.le
          linarith
        calc Real.log 2 / (16 * (d : ℝ) + 2)
          _ ≤ Real.log 2 / (16 * ((minpoly ℚ β).natDegree : ℝ) + 2) :=
              div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity) hden_le
          _ ≤ Real.log (TauCeti.mahlerMeasure β) := hih
          _ ≤ Real.log (TauCeti.mahlerMeasure α) := hβ_log
      · have hdeg_eq : (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree := by omega
        have hcs := PaperLib.NumberField.cantorStraus_master_inequality hα h0 hnot (m := 1) le_rfl
          (P := {p}) (by simpa using hp_prime) (by simpa using hdeg_eq)
        simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul, ↓reduceIte,
          zero_add, hd] at hcs
        have h11 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
        rw [h11] at hcs
        have hlog_p : Real.log 2 + Real.log (2 * (d : ℝ)) ≤ Real.log (p : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]
          apply Real.log_le_log (by positivity)
          have h4d : (4 * d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
          linarith
        have hcoeff_le : 2 * (1 + (p : ℝ)) ≤ 16 * (d : ℝ) + 2 := by
          have hp_leR : (p : ℝ) ≤ 8 * (d : ℝ) := by exact_mod_cast (by omega : p ≤ 8 * d)
          linarith
        have hlogM_nonneg : 0 ≤ Real.log (TauCeti.mahlerMeasure α) :=
          le_of_lt (PaperLib.NumberField.log_mahlerMeasure_pos_of_not_rootOfUnity hα h0 hnot)
        have hstep : Real.log 2 ≤ (16 * (d : ℝ) + 2) * Real.log (TauCeti.mahlerMeasure α) :=
          (by linarith : Real.log 2 ≤ 2 * (1 + (p : ℝ)) * Real.log (TauCeti.mahlerMeasure α)).trans
            (mul_le_mul_of_nonneg_right hcoeff_le hlogM_nonneg)
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private theorem theta_ge_two_fifths {n : ℕ} (hn : 4225 ≤ n) :
    (2 : ℝ) / 5 * (n : ℝ) ≤ Chebyshev.theta n := by
  have hpsi : (n : ℝ) * Real.log 2 ≤ Chebyshev.psi n := Chebyshev.psi_ge_of_seven_le (by omega)
  have hdiff : Chebyshev.psi n - Chebyshev.theta n ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    Chebyshev.psi_sub_theta_le (by exact_mod_cast (by omega : 1 ≤ n))
  set y : ℝ := Real.sqrt (n : ℝ)
  have hy_sq : y ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hy_ge : (65 : ℝ) ≤ y := by
    rw [show (65 : ℝ) = Real.sqrt (65 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 65 ^ 2 ≤ n))
  have hy_pos : 0 < y := by linarith
  have hlog_n : Real.log (n : ℝ) = 2 * Real.log y := by rw [← hy_sq, Real.log_pow]; ring
  have hlog_y : Real.log y ≤ y / 32 - 1 + 5 * Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < y / 32 by positivity)
    rw [Real.log_div hy_pos.ne' (by norm_num),
      show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h1
    linarith
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have h4log : 4 * Real.log y ≤ (Real.log 2 - 2 / 5) * y := by nlinarith
  have h2sqrt : 2 * y * Real.log (n : ℝ) ≤ (Real.log 2 - 2 / 5) * (n : ℝ) := by
    rw [hlog_n, ← hy_sq]; nlinarith [h4log]
  linarith

private theorem primeCounting_le_four_mul_div_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpi := Chebyshev.pi_le_log4_mul_div hn1
  rw [Nat.floor_natCast] at hpi
  set y : ℝ := Real.sqrt (n : ℝ)
  have hy_sq : y ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog_sqrt : Real.log y = Real.log (n : ℝ) / 2 := Real.log_sqrt (by positivity)
  have hlog_y : Real.log y ≤ y / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < y / 2 by positivity)
    rw [Real.log_div hy_pos.ne' (by norm_num)] at h1
    linarith [Real.log_two_lt_d9]
  have hterm1 : Real.log 4 * (n : ℝ) / Real.log y =
      4 * Real.log 2 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [hlog4, hlog_sqrt]; field_simp [hlog_pos.ne']; ring
  have hterm2 : y ≤ (4 - 4 * Real.log 2) * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hlog_n : Real.log (n : ℝ) = 2 * Real.log y := by linarith
    rw [hlog_n, ← hy_sq]
    have hlog2_lt := Real.log_two_lt_d9
    nlinarith
  have hsum : Real.log 4 * (n : ℝ) / Real.log y + y ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [hterm1]
    have : 4 * Real.log 2 * (n : ℝ) / Real.log (n : ℝ) +
        (4 - 4 * Real.log 2) * (n : ℝ) / Real.log (n : ℝ) =
        4 * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith
  exact hpi.trans hsum

private theorem log_div_self_le_inv_exp {u : ℝ} (hu : 0 < u) :
    Real.log u / u ≤ 1 / Real.exp 1 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < u / Real.exp 1 by positivity)
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  rw [div_le_iff₀ hu]
  have h2 : u / Real.exp 1 = 1 / Real.exp 1 * u := by ring
  linarith

private theorem log_div_self_antiOn :
    AntitoneOn (fun u : ℝ ↦ Real.log u / u) (Set.Ici (Real.exp 1)) := by
  intro u hu v _ huv
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hu_pos : 0 < u := lt_of_lt_of_le hexp_pos hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h1
  have h2 : u * (Real.log v - Real.log u) ≤ v - u := by
    have := mul_le_mul_of_nonneg_left h1 hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith
  have hlogu : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]; exact Real.log_le_log hexp_pos hu
  rw [div_le_div_iff₀ hv_pos hu_pos]
  nlinarith

private theorem log_log_div_log_antiOn :
    AntitoneOn (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x)
      (Set.Ici (Real.exp (Real.exp 1))) := fun x hx y hy hxy ↦
  log_div_self_antiOn
    (by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hx)
    (by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hy)
    (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hx) hxy)

private theorem exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < 16 := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
  calc Real.exp (Real.exp 1)
    _ < Real.exp (Real.log 16) :=
        Real.exp_lt_exp.mpr (by linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9])
    _ = 16 := Real.exp_log (by norm_num)

private theorem dobrowolski_rhs_le_single_prime_small {d : ℕ} (hd : 3 ≤ d) :
    (1 : ℝ) / 100000 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤
      Real.log 2 / (16 * (80000 : ℝ) + 2) := by
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_ge1 : (1 : ℝ) ≤ Real.log (d : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hcube : (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤ (1 / Real.exp 1) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg (Real.log_nonneg hlogd_ge1) hlogd_pos.le)
      (log_div_self_le_inv_exp hlogd_pos) 3
  have hexp_cube : (20 : ℝ) < (Real.exp 1) ^ 3 := by
    have h1 : (2718 / 1000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    have h2 : (20 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
    linarith [h1, h2]
  have hlog2_gt := Real.log_two_gt_d9
  have hnum : (1 : ℝ) / 100000 * (1 / Real.exp 1) ^ 3 ≤ Real.log 2 / (16 * (80000 : ℝ) + 2) := by
    rw [one_div (Real.exp 1), inv_pow, ← div_eq_mul_inv,
      div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (mul_le_mul_of_nonneg_left hcube (by positivity)).trans hnum

private theorem dobrowolski_large_degree_step {d : ℕ} (hd : 80000 ≤ d) {logM : ℝ}
    (hlogM_nonneg : 0 ≤ logM)
    (hcs :
      let L := Real.log (d : ℝ)
      let LL := Real.log L
      let n := ⌊100 * L * (L / LL)⌋₊
      let P := Nat.primesLE n
      let m := ⌊15 * (L / LL)⌋₊
      (m : ℝ) * (∑ p ∈ P, Real.log (p : ℝ)) ≤
        ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 2 * ((m + P.card : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)) +
        (((m + P.card : ℕ) : ℝ) / 2) * Real.log (((m + P.card : ℕ) : ℝ) * (d : ℝ)) +
        ((m + P.card : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ)) * logM) :
    (1 : ℝ) / 100000 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤ logM := by
  set L : ℝ := Real.log (d : ℝ)
  set LL : ℝ := Real.log L
  set q : ℝ := L / LL
  have hL_gt11 : (11 : ℝ) < L := by
    have h16 : (16 : ℝ) * Real.log 2 ≤ L := by
      rw [show (16 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (16 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ 16 ≤ d))
    linarith [Real.log_two_gt_d9]
  have hLL_gt2 : (2 : ℝ) < LL := by
    have h8 : (3 : ℝ) * Real.log 2 < LL := by
      rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by positivity) (by norm_num; linarith)
    linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hq_gt : (39 : ℝ) / 10 < q := by
    have hanti : LL / L ≤ Real.log 11 / 11 :=
      log_div_self_antiOn (show Real.exp 1 ≤ 11 by linarith [Real.exp_one_lt_d9])
        (show Real.exp 1 ≤ L by linarith [Real.exp_one_lt_d9]) hL_gt11.le
    have hlog11 : Real.log 11 < (4 : ℝ) * Real.log 2 := by
      rw [show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hratio_lt : LL / L < 10 / 39 := by linarith [Real.log_two_lt_d9]
    have hq_inv : q⁻¹ = LL / L := by simp [q]
    rw [← inv_lt_inv₀ (by positivity) (by positivity)] at hratio_lt
    simpa [hq_inv] using hratio_lt
  have hq_pos : 0 < q := by linarith
  have hq_lt_L : q < L := (div_lt_iff₀ hLL_pos).mpr (by nlinarith)
  have hLL_lt_L : LL < 26 / 100 * L := by
    have := (lt_div_iff₀ hLL_pos).mp hq_gt; linarith
  set n : ℕ := ⌊100 * L * q⌋₊
  set P : Finset ℕ := Nat.primesLE n
  set m : ℕ := ⌊15 * q⌋₊
  set s : ℕ := P.card
  have hn_ge : 4225 ≤ n := by
    have : 4290 ≤ n := Nat.le_floor (by exact_mod_cast (by nlinarith : (4290 : ℝ) ≤ 100 * L * q))
    omega
  have hm_ge : 58 ≤ m := Nat.le_floor (by exact_mod_cast (by linarith : (58 : ℝ) ≤ 15 * q))
  have hn_le : (n : ℝ) ≤ 100 * L * q := Nat.floor_le (by positivity)
  have hn_ge_x : 99 * L * q ≤ (n : ℝ) := by
    have := Nat.sub_one_lt_floor (100 * L * q); nlinarith
  have hm_le : (m : ℝ) ≤ 15 * q := Nat.floor_le (by positivity)
  have hm_ge_q : (147 : ℝ) / 10 * q ≤ (m : ℝ) := by
    have := Nat.sub_one_lt_floor (15 * q); linarith
  have hlhs_ge : (582 : ℝ) * L * q ^ 2 ≤ (m : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log n]
    have htheta := theta_ge_two_fifths hn_ge
    have htheta_ge : (2 : ℝ) / 5 * (99 * L * q) ≤ Chebyshev.theta n := by linarith
    have hmul := mul_le_mul hm_ge_q htheta_ge (by positivity) (by positivity)
    calc (582 : ℝ) * L * q ^ 2
      _ ≤ (147 / 10 * q) * (2 / 5 * (99 * L * q)) := by
          have : 0 ≤ L * q ^ 2 := by positivity
          linarith
      _ ≤ (m : ℝ) * Chebyshev.theta n := hmul
  have hlogn_ge : (15 : ℝ) / 8 * LL ≤ Real.log (n : ℝ) := by
    have h99 : 99 * L ^ 2 / LL ≤ (n : ℝ) := by
      have : 99 * L * q = 99 * L ^ 2 / LL := by simp [q]; ring
      linarith
    have hlog_ge := Real.log_le_log (by positivity) h99
    rw [Real.log_div (by positivity) hLL_pos.ne',
      Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow] at hlog_ge
    have hlog99 : (6 : ℝ) * Real.log 2 < Real.log 99 := by
      rw [show (6 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have hlogLL : Real.log LL ≤ LL / 8 + 3 * Real.log 2 - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < LL / 8 by positivity)
      rw [Real.log_div hLL_pos.ne' (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h1
      linarith
    simp only [Nat.cast_ofNat, LL] at hlog_ge
    linarith [Real.log_two_gt_d9]
  have hs_le : (s : ℝ) ≤ 214 * q ^ 2 := by
    rw [show s = Nat.primeCounting n from Nat.primesLE_card_eq_primeCounting n]
    have hpi := primeCounting_le_four_mul_div_log (by omega : 2 ≤ n)
    have h1 : 4 * (n : ℝ) / Real.log (n : ℝ) ≤ 4 * (100 * L * q) / ((15 : ℝ) / 8 * LL) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hlogn_ge
    have h2 : 4 * (100 * L * q) / ((15 : ℝ) / 8 * LL) = (640 : ℝ) / 3 * q ^ 2 := by
      simp only [q]; field_simp [hLL_pos.ne']; ring
    have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
    linarith [hq2_nn]
  have hms_le : ((m + s : ℕ) : ℝ) ≤ 218 * q ^ 2 := by
    rw [Nat.cast_add]
    have h15q : 15 * q ≤ 4 * q ^ 2 := by nlinarith [hq_gt]
    linarith
  have hT1_le : ((m : ℝ) ^ 2 / 2) *
      Real.log (Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)) ≤ 192 * L * q ^ 2 := by
    have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
    have hratio : ((m + s : ℕ) : ℝ) / (m : ℝ) ≤ 15 * L := by
      rw [div_le_iff₀ hm_posR]
      have h1 : 15 * L * (147 / 10 * q) ≤ 15 * L * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_ge_q (by positivity)
      have h2 : 218 * q ^ 2 ≤ 15 * L * (147 / 10 * q) := by
        have hqL : q ^ 2 ≤ L * q := by nlinarith [hq_lt_L, hq_pos]
        have hLq_nn : 0 ≤ L * q := by positivity
        linarith [hLq_nn]
      linarith
    have harg_le : Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ) ≤
        Real.exp 2 * (15 * L) * (d : ℝ) := by
      rw [show Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ) =
        Real.exp 2 * (((m + s : ℕ) : ℝ) / (m : ℝ)) * (d : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (Real.exp_pos 2).le)
        (by positivity)
    have hlog_le : Real.log (Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)) ≤
        (17 : ℝ) / 10 * L := by
      have h1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hL_pos.ne', Real.log_exp] at h1
      have hlog15 : Real.log 15 < (4 : ℝ) * Real.log 2 := by
        rw [show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) by
          rw [Real.log_pow]; norm_num]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      linarith [Real.log_two_lt_d9]
    have hlog_nonneg : 0 ≤ Real.log (Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)) := by
      apply Real.log_nonneg
      rw [show Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ) =
        Real.exp 2 * (((m + s : ℕ) : ℝ) / (m : ℝ)) * (d : ℝ) by ring]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
          ((one_le_div hm_posR).mpr (by exact_mod_cast Nat.le_add_right m s)))
        (by exact_mod_cast (by omega : 1 ≤ d))
    have hm2_le : (m : ℝ) ^ 2 / 2 ≤ 225 / 2 * q ^ 2 := by
      have hsq : (m : ℝ) ^ 2 ≤ (15 * q) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      linarith
    have hmul := mul_le_mul hm2_le hlog_le hlog_nonneg (by positivity)
    have hLq2_nn : 0 ≤ L * q ^ 2 := by positivity
    calc ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 2 * ((m + s : ℕ) : ℝ) * (d : ℝ) / (m : ℝ))
      _ ≤ 225 / 2 * q ^ 2 * (17 / 10 * L) := hmul
      _ = 765 / 4 * (L * q ^ 2) := by ring
      _ ≤ 192 * L * q ^ 2 := by linarith
  have hT2_le : (((m + s : ℕ) : ℝ) / 2) * Real.log (((m + s : ℕ) : ℝ) * (d : ℝ)) ≤
      222 * L * q ^ 2 := by
    have hq2_le_L2 : q ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hq_pos.le hq_lt_L.le 2
    have harg_le : ((m + s : ℕ) : ℝ) * (d : ℝ) ≤ 218 * L ^ 2 * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
    have hlog_le : Real.log (((m + s : ℕ) : ℝ) * (d : ℝ)) ≤ (203 : ℝ) / 100 * L := by
      have h1 := Real.log_le_log (by positivity) harg_le
      conv_rhs at h1 =>
        rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hL_pos.ne'))
            (Nat.cast_ne_zero.mpr (by omega)),
          Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
      have hlog218 : Real.log 218 < (8 : ℝ) * Real.log 2 := by
        rw [show (8 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (8 : ℕ)) by
          rw [Real.log_pow]; norm_num]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      simp only [Nat.cast_ofNat] at h1
      linarith [Real.log_two_lt_d9]
    have hlog_nonneg : 0 ≤ Real.log (((m + s : ℕ) : ℝ) * (d : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (by omega : 1 ≤ m + s)) (by exact_mod_cast (by omega : 1 ≤ d)))
    have hmul := mul_le_mul (by linarith : ((m + s : ℕ) : ℝ) / 2 ≤ 109 * q ^ 2)
      hlog_le hlog_nonneg (by positivity)
    have hLq2_nn : 0 ≤ L * q ^ 2 := by positivity
    calc (((m + s : ℕ) : ℝ) / 2) * Real.log (((m + s : ℕ) : ℝ) * (d : ℝ))
      _ ≤ 109 * q ^ 2 * (203 / 100 * L) := hmul
      _ = 22127 / 100 * (L * q ^ 2) := by ring
      _ ≤ 222 * L * q ^ 2 := by linarith
  have hsumP_le : ∑ p ∈ P, (p : ℝ) ≤ (s : ℝ) * (n : ℝ) :=
    (Finset.sum_le_sum fun p hp ↦ Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hT3_coeff : ((m + s : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ)) ≤ 5000000 * L * q ^ 5 := by
    have hsn : (s : ℝ) * (n : ℝ) ≤ 21400 * L * q ^ 3 := by
      have h1 := mul_le_mul hs_le hn_le (Nat.cast_nonneg n) (by positivity)
      linarith [show 214 * q ^ 2 * (100 * L * q) = 21400 * L * q ^ 3 by ring]
    have hm_le3 : (m : ℝ) ≤ 15 * L * q ^ 3 := by
      have h1 : (1 : ℝ) ≤ L * q ^ 2 := by
        have hq2_ge1 : (1 : ℝ) ≤ q ^ 2 := by nlinarith [hq_gt]
        nlinarith [hL_gt11]
      have h2 : 15 * q ≤ 15 * q * (L * q ^ 2) := le_mul_of_one_le_right (by positivity) h1
      linarith [show 15 * q * (L * q ^ 2) = 15 * L * q ^ 3 by ring]
    have hprod := mul_le_mul hms_le (by linarith : (m : ℝ) + ∑ p ∈ P, (p : ℝ) ≤ 21415 * L * q ^ 3)
      (by positivity) (by positivity)
    have hLq5_nn : 0 ≤ L * q ^ 5 := by positivity
    calc ((m + s : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ))
      _ ≤ 218 * q ^ 2 * (21415 * L * q ^ 3) := hprod
      _ = 4668470 * (L * q ^ 5) := by ring
      _ ≤ 5000000 * L * q ^ 5 := by linarith
  have hgap : (168 : ℝ) * L * q ^ 2 ≤ 5000000 * L * q ^ 5 * logM := by
    have hT3_le := mul_le_mul_of_nonneg_right hT3_coeff hlogM_nonneg
    dsimp only at hcs
    linarith
  have hdiv : (168 : ℝ) / (5000000 * q ^ 3) ≤ logM := by
    rw [div_le_iff₀ (by positivity)]
    have hLq2_pos : 0 < L * q ^ 2 := by positivity
    have hrew : (168 : ℝ) * (L * q ^ 2) ≤ (logM * (5000000 * q ^ 3)) * (L * q ^ 2) := by
      linarith [show (logM * (5000000 * q ^ 3)) * (L * q ^ 2) = 5000000 * L * q ^ 5 * logM by ring]
    exact le_of_mul_le_mul_right hrew hLq2_pos
  have hfinal : (1 : ℝ) / 100000 * (LL / L) ^ 3 ≤ (168 : ℝ) / (5000000 * q ^ 3) := by
    rw [show LL / L = q⁻¹ by simp [q], inv_pow,
      show (1 : ℝ) / 100000 * (q ^ 3)⁻¹ = 50 / (5000000 * q ^ 3) by field_simp [hq_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact hfinal.trans hdiv

/-- **Dobrowolski's theorem (explicit algebraic integer form)**: every nonzero non-cyclotomic
algebraic integer `α` of degree `d ≥ 3` satisfies
`(1 / 100000) * (log (log d) / log d) ^ 3 ≤ log M(α)`. -/
theorem dobrowolski_mahlerMeasure_lower_bound {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    (hd : 3 ≤ (minpoly ℚ α).natDegree) :
    (1 : ℝ) / 100000 *
      (Real.log (Real.log ((minpoly ℚ α).natDegree : ℝ)) /
        Real.log ((minpoly ℚ α).natDegree : ℝ)) ^ 3 ≤
      Real.log (TauCeti.mahlerMeasure α) := by
  suffices h : ∀ d : ℕ, 3 ≤ d → ∀ α : F, IsIntegral ℤ α → α ≠ 0 →
      (∀ n : ℕ, 0 < n → α ^ n ≠ 1) → (minpoly ℚ α).natDegree = d →
      (1 : ℝ) / 100000 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 ≤
        Real.log (TauCeti.mahlerMeasure α) from
    h _ hd α hα h0 hnot rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd3 α hα h0 hnot hd
    by_cases hd_small : d < 80000
    · have hsp := dobrowolski_single_prime_bound hα h0 hnot
      rw [hd] at hsp
      have hden_le : 16 * (d : ℝ) + 2 ≤ 16 * (80000 : ℝ) + 2 := by
        have : (d : ℝ) ≤ 80000 := Nat.cast_le.mpr hd_small.le; linarith
      exact (dobrowolski_rhs_le_single_prime_small hd3).trans
        ((div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity) hden_le).trans
          hsp)
    · push Not at hd_small
      set L : ℝ := Real.log (d : ℝ)
      set LL : ℝ := Real.log L
      set n : ℕ := ⌊100 * L * (L / LL)⌋₊
      set P : Finset ℕ := Nat.primesLE n
      set m : ℕ := ⌊15 * (L / LL)⌋₊
      by_cases hdrop : ∃ p ∈ P, (minpoly ℚ (α ^ p)).natDegree < d
      · rcases hdrop with ⟨p, hp_mem, hp_lt⟩
        obtain ⟨β, hβ_int, hβ0, hβnot, hβ_deg, hβ_log⟩ :=
          PaperLib.NumberField.exists_degree_reduction_of_pow_natDegree_lt hα h0 hnot
            (Nat.mem_primesLE.mp hp_mem).2 (hd.symm ▸ hp_lt)
        rw [hd] at hβ_deg
        set d' := (minpoly ℚ β).natDegree
        by_cases hd'2 : d' ≤ 2
        · have h25 := PaperLib.NumberField.log_mahlerMeasure_ge_two_fifths_of_degree_le_two
            hβ_int hβ0 hβnot hd'2
          have hsmall := dobrowolski_rhs_le_single_prime_small hd3
          have hlog2_lt := Real.log_two_lt_d9
          linarith
        · push Not at hd'2
          by_cases hd'_small : d' < 80000
          · have hsp := dobrowolski_single_prime_bound hβ_int hβ0 hβnot
            have hden_le : 16 * (d' : ℝ) + 2 ≤ 16 * (80000 : ℝ) + 2 := by
              have : (d' : ℝ) ≤ 80000 := Nat.cast_le.mpr hd'_small.le; linarith
            exact (dobrowolski_rhs_le_single_prime_small hd3).trans
              ((div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity)
                hden_le).trans (hsp.trans hβ_log))
          · push Not at hd'_small
            have hih := ih d' hβ_deg (by omega) β hβ_int hβ0 hβnot rfl
            have hexp16 := exp_exp_one_lt_sixteen
            have hanti : Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) ≤
                Real.log (Real.log (d' : ℝ)) / Real.log (d' : ℝ) :=
              log_log_div_log_antiOn
                (hexp16.le.trans (by exact_mod_cast (by omega : 16 ≤ d')))
                (hexp16.le.trans (by exact_mod_cast (by omega : 16 ≤ d)))
                (Nat.cast_le.mpr hβ_deg.le)
            have hlogd_ge1 : (1 : ℝ) ≤ Real.log (d : ℝ) := by
              rw [← Real.log_exp 1]
              exact Real.log_le_log (Real.exp_pos 1)
                (by
                  have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
                  linarith [Real.exp_one_lt_d9])
            have hratio_nn : 0 ≤ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) :=
              div_nonneg (Real.log_nonneg hlogd_ge1) (by linarith)
            exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hanti 3)
              (by positivity)).trans (hih.trans hβ_log)
      · push Not at hdrop
        have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
        have hP_deg : ∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree := by
          intro p hp
          have hle : (minpoly ℚ (α ^ p)).natDegree ≤ d := by
            rw [← hd]
            exact minpoly_natDegree_le_of_mem_adjoin hα.tower_top.isAlgebraic
              (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
          have hge := hdrop p hp
          omega
        have hm_ge2 : 2 ≤ m := by
          have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
          have hL_ge : (11 : ℝ) < L := by
            have h16 : (16 : ℝ) * Real.log 2 ≤ L := by
              rw [show (16 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (16 : ℕ)) by
                rw [Real.log_pow]; norm_num]
              exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ 16 ≤ d))
            linarith [Real.log_two_gt_d9]
          have hLL_pos : 0 < LL := Real.log_pos (by linarith)
          have hratio := log_div_self_le_inv_exp hL_pos
          have hq_ge : Real.exp 1 ≤ L / LL := by
            rw [le_div_iff₀ hLL_pos]
            have h1 := (div_le_iff₀ hL_pos).mp hratio
            have h2 : Real.exp 1 * (1 / Real.exp 1 * L) = L := by
              field_simp [(Real.exp_pos 1).ne']
            nlinarith [Real.exp_pos 1]
          exact Nat.le_floor (by linarith [Real.exp_one_gt_d9])
        have hcs := PaperLib.NumberField.cantorStraus_master_inequality hα h0 hnot
          (by omega : 1 ≤ m) hP_prime hP_deg
        have hm_ne1 : m ≠ 1 := by omega
        simp only [hm_ne1, ↓reduceIte, hd] at hcs
        exact dobrowolski_large_degree_step hd_small
          (le_of_lt (PaperLib.NumberField.log_mahlerMeasure_pos_of_not_rootOfUnity hα h0 hnot)) hcs

/-- **Dobrowolski's theorem (existential form)**: there exists an absolute constant `c > 0`,
independent of the ambient field `F` of characteristic zero, such that every nonzero
non-cyclotomic algebraic integer `α ∈ F` of degree `d ≥ 3` satisfies
`c * (log (log d) / log d) ^ 3 ≤ log M(α)`. -/
theorem dobrowolski_theorem.{u} :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] [CharZero F] (α : F),
      IsIntegral ℤ α → α ≠ 0 → (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
      3 ≤ (minpoly ℚ α).natDegree →
      c * (Real.log (Real.log ((minpoly ℚ α).natDegree : ℝ)) /
        Real.log ((minpoly ℚ α).natDegree : ℝ)) ^ 3 ≤
      Real.log (TauCeti.mahlerMeasure α) :=
  ⟨1 / 100000, by positivity, fun _ _ _ _ hα h0 hnot hd ↦
    dobrowolski_mahlerMeasure_lower_bound hα h0 hnot hd⟩

end PaperLib.NumberField

namespace PaperLib.Polynomial

open _root_.Polynomial

private theorem minpoly_int_eq_of_monic_irreducible {P : ℤ[X]} (hm : P.Monic)
    (hirr : Irreducible P) {α : ℂ} (hroot : Polynomial.aeval α P = 0) :
    minpoly ℤ α = P := by
  have hα : IsIntegral ℤ α := ⟨P, hm, hroot⟩
  have hirrQ : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hm.isPrimitive).mp hirr
  have hrootQ : Polynomial.aeval α (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    exact hroot
  have hminQ : minpoly ℚ α = P.map (Int.castRingHom ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirrQ hrootQ (hm.map (Int.castRingHom ℚ))).symm
  have hmap_eq : (minpoly ℤ α).map (Int.castRingHom ℚ) = P.map (Int.castRingHom ℚ) := by
    rw [← hminQ]; exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα).symm
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq

/-- **Dobrowolski's theorem (polynomial form)**: every monic irreducible non-cyclotomic integer
polynomial `P` of degree `d ≥ 3` with `P(0) ≠ 0` satisfies
`(1 / 100000) * (log (log d) / log d) ^ 3 ≤ log M(P)`. -/
theorem dobrowolski_mahlerMeasure_lower_bound {P : ℤ[X]} (hm : P.Monic) (hirr : Irreducible P)
    (hdeg : 3 ≤ P.natDegree) (h0 : P.coeff 0 ≠ 0)
    (hnot : ∀ n : ℕ, 0 < n → P ≠ Polynomial.cyclotomic n ℤ) :
    (1 : ℝ) / 100000 *
      (Real.log (Real.log (P.natDegree : ℝ)) / Real.log (P.natDegree : ℝ)) ^ 3 ≤
      Real.log (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hdegC : (P.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hm.map (Int.castRingHom ℂ)).ne_zero,
      hm.natDegree_map (Int.castRingHom ℂ)]
    intro h
    have : P.natDegree = 0 := by exact_mod_cast h
    omega
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (P.map (Int.castRingHom ℂ)) hdegC
  have hα_aeval : Polynomial.aeval α P = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα_root
  have hα_int : IsIntegral ℤ α := ⟨P, hm, hα_aeval⟩
  have hminZ : minpoly ℤ α = P := minpoly_int_eq_of_monic_irreducible hm hirr hα_aeval
  have hα0 : α ≠ 0 := fun h ↦ h0 <| by
    rw [h, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hα_aeval
    simpa using hα_aeval
  have hαnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1 := fun n hn hpow ↦ by
    have hM1 :=
      (PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff hα_int hα0).mpr ⟨n, hn, hpow⟩
    obtain ⟨k, hk, hcyc⟩ :=
      (PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff_minpoly_eq_cyclotomic
        hα_int hα0).mp hM1
    exact hnot k hk (hminZ ▸ hcyc)
  have hdeg_eq : (minpoly ℚ α).natDegree = P.natDegree := by
    rw [← PaperLib.NumberField.minpoly_int_natDegree_eq hα_int, hminZ]
  have hM_eq : TauCeti.mahlerMeasure α = (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [PaperLib.NumberField.mahlerMeasure_eq_minpoly_int hα_int, hminZ]
  have hres := PaperLib.NumberField.dobrowolski_mahlerMeasure_lower_bound hα_int hα0 hαnot
    (hdeg_eq.symm ▸ hdeg)
  rwa [hdeg_eq, hM_eq] at hres

end PaperLib.Polynomial

/-! ### Section 5: Non-vacuity and instantiated sanity witnesses -/

namespace PaperLib.Polynomial

open _root_.Polynomial

private theorem lehmerPoly_exists_real_root_ge :
    ∃ r : ℝ, (11 : ℝ) / 10 ≤ r ∧ r ≤ 6 / 5 ∧
      (lehmerPoly.map (Int.castRingHom ℝ)).eval r = 0 := by
  let f : ℝ → ℝ := fun x ↦ (lehmerPoly.map (Int.castRingHom ℝ)).eval x
  have hcont : ContinuousOn f (Set.Icc (11 / 10) (6 / 5)) :=
    (lehmerPoly.map (Int.castRingHom ℝ)).continuous.continuousOn
  have hf_lo : f (11 / 10) ≤ 0 := by
    simp only [f, lehmerPoly_def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hf_hi : 0 ≤ f (6 / 5) := by
    simp only [f, lehmerPoly_def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ :=
    intermediate_value_Icc (by norm_num : (11 : ℝ) / 10 ≤ 6 / 5) hcont ⟨hf_lo, hf_hi⟩
  exact ⟨r, hr1, hr2, hr0⟩

private theorem lehmerPoly_eval_complex_of_real {r : ℝ}
    (hr0 : (lehmerPoly.map (Int.castRingHom ℝ)).eval r = 0) :
    (lehmerPoly.map (Int.castRingHom ℂ)).eval (r : ℂ) = 0 := by
  have hcomp : lehmerPoly.map (Int.castRingHom ℂ) =
      (lehmerPoly.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; congr 1
  rw [hcomp, Polynomial.eval_map]
  have hhom := Polynomial.hom_eval₂ (lehmerPoly.map (Int.castRingHom ℝ))
    (RingHom.id ℝ) (algebraMap ℝ ℂ) r
  have h1 : Polynomial.eval₂ (RingHom.id ℝ) r (lehmerPoly.map (Int.castRingHom ℝ)) = 0 := hr0
  simpa [h1] using hhom.symm

private theorem lehmerPoly_mahlerMeasure_ge_eleven_tenths :
    (11 : ℝ) / 10 ≤ (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨r, hr_ge, _, hr0⟩ := lehmerPoly_exists_real_root_ge
  set LC : ℂ[X] := lehmerPoly.map (Int.castRingHom ℂ)
  have hmC : LC.Monic := lehmerPoly_monic.map (Int.castRingHom ℂ)
  have hmem : (r : ℂ) ∈ LC.roots :=
    (Polynomial.mem_roots hmC.ne_zero).mpr (lehmerPoly_eval_complex_of_real hr0)
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmC.leadingCoeff, norm_one, one_mul]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  rw [hs, Multiset.map_cons, Multiset.prod_cons]
  have hprod_ge : (1 : ℝ) ≤ (s.map fun a ↦ max 1 ‖a‖).prod :=
    Multiset.one_le_prod fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩; exact le_max_left 1 ‖a‖
  have hnorm_r : (11 : ℝ) / 10 ≤ max 1 ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hr_ge.trans (le_max_right 1 r)
  nlinarith

/-- **Smyth plastic polynomial witness for Dobrowolski's theorem**: the plastic polynomial
`X ^ 3 - X - 1` is monic, irreducible, non-reciprocal, of degree `3`, with Mahler measure equal to
the plastic constant, and strictly satisfies Dobrowolski's lower bound. -/
private theorem smythPlasticPoly_dobrowolski_witness :
    smythPlasticPoly.Monic ∧ Irreducible smythPlasticPoly ∧
      ¬ PaperLib.Polynomial.IsReciprocal smythPlasticPoly ∧ smythPlasticPoly.natDegree = 3 ∧
      (smythPlasticPoly.map (Int.castRingHom ℂ)).mahlerMeasure =
        PaperLib.Real.smythPlasticConstant ∧
      (1 : ℝ) / 100000 *
        (Real.log (Real.log (smythPlasticPoly.natDegree : ℝ)) /
          Real.log (smythPlasticPoly.natDegree : ℝ)) ^ 3 <
        Real.log (smythPlasticPoly.map (Int.castRingHom ℂ)).mahlerMeasure := by
  refine ⟨smythPlasticPoly_monic, smythPlasticPoly_irreducible,
    smythPlasticPoly_not_isReciprocal, smythPlasticPoly_natDegree,
    smythPlasticPoly_mahlerMeasure_eq, ?_⟩
  rw [smythPlasticPoly_natDegree, smythPlasticPoly_mahlerMeasure_eq]
  have hsmall := PaperLib.NumberField.dobrowolski_rhs_le_single_prime_small (d := 3) le_rfl
  have hlog2_lt := Real.log_two_lt_d9
  have hlog_ge : (1 : ℝ) - 10000 / 13247 ≤ Real.log ((13247 : ℝ) / 10000) := by
    simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 13247 / 10000 by norm_num)
  have hlog_lt := Real.log_lt_log (by norm_num) PaperLib.Real.smythPlasticConstant_gt
  linarith

/-- **Lehmer polynomial witness for Dobrowolski's theorem**: Lehmer's degree-10 reciprocal
polynomial satisfies `1 < M(L) < θ₀` (the plastic constant) and strictly exceeds Dobrowolski's
lower bound. -/
private theorem lehmerPoly_dobrowolski_witness :
    lehmerPoly.Monic ∧ Irreducible lehmerPoly ∧ PaperLib.Polynomial.IsReciprocal lehmerPoly ∧
      lehmerPoly.natDegree = 10 ∧
      1 < (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure < PaperLib.Real.smythPlasticConstant ∧
      (1 : ℝ) / 100000 *
        (Real.log (Real.log (lehmerPoly.natDegree : ℝ)) /
          Real.log (lehmerPoly.natDegree : ℝ)) ^ 3 <
        Real.log (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure := by
  refine ⟨lehmerPoly_monic, lehmerPoly_irreducible, lehmerPoly_isReciprocal,
    lehmerPoly_natDegree, lehmerPoly_mahlerMeasure_gt_one,
    lehmerPoly_mahlerMeasure_lt_plasticConstant, ?_⟩
  rw [lehmerPoly_natDegree]
  have hsmall := PaperLib.NumberField.dobrowolski_rhs_le_single_prime_small (d := 10) (by omega)
  have hlog2_lt := Real.log_two_lt_d9
  have hlog_ge : (1 : ℝ) - 10 / 11 ≤ Real.log ((11 : ℝ) / 10) := by
    simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)
  have hlog_le := Real.log_le_log (by norm_num) lehmerPoly_mahlerMeasure_ge_eleven_tenths
  linarith

end PaperLib.Polynomial

namespace PaperLib.NumberField

/-- **Algebraic integer witness for Dobrowolski's theorem**: a complex root `α` of Lehmer's
polynomial is a nonzero non-cyclotomic algebraic integer of degree `10` with
`minpoly ℤ α = lehmerPoly` and `1 < M(α) < θ₀`, strictly satisfying Dobrowolski's lower bound. -/
private theorem lehmerRoot_dobrowolski_witness :
    ∃ α : ℂ, Polynomial.aeval α PaperLib.Polynomial.lehmerPoly = 0 ∧
      minpoly ℤ α = PaperLib.Polynomial.lehmerPoly ∧ IsIntegral ℤ α ∧ α ≠ 0 ∧
      (∀ n : ℕ, 0 < n → α ^ n ≠ 1) ∧ (minpoly ℚ α).natDegree = 10 ∧
      1 < TauCeti.mahlerMeasure α ∧
      TauCeti.mahlerMeasure α < PaperLib.Real.smythPlasticConstant ∧
      (1 : ℝ) / 100000 *
        (Real.log (Real.log ((minpoly ℚ α).natDegree : ℝ)) /
          Real.log ((minpoly ℚ α).natDegree : ℝ)) ^ 3 <
        Real.log (TauCeti.mahlerMeasure α) := by
  obtain ⟨r, hr_ge, _, hr0⟩ := PaperLib.Polynomial.lehmerPoly_exists_real_root_ge
  set α : ℂ := (r : ℂ)
  have hα_aeval : Polynomial.aeval α PaperLib.Polynomial.lehmerPoly = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      PaperLib.Polynomial.lehmerPoly_eval_complex_of_real hr0
  have hα_int : IsIntegral ℤ α :=
    ⟨PaperLib.Polynomial.lehmerPoly, PaperLib.Polynomial.lehmerPoly_monic, hα_aeval⟩
  have hminZ : minpoly ℤ α = PaperLib.Polynomial.lehmerPoly :=
    PaperLib.Polynomial.minpoly_int_eq_of_monic_irreducible
      PaperLib.Polynomial.lehmerPoly_monic
      PaperLib.Polynomial.lehmerPoly_irreducible hα_aeval
  have hα0 : α ≠ 0 := by simp only [α, ne_eq, Complex.ofReal_eq_zero]; linarith
  have hdeg : (minpoly ℚ α).natDegree = 10 := by
    rw [← minpoly_int_natDegree_eq hα_int, hminZ, PaperLib.Polynomial.lehmerPoly_natDegree]
  have hM_eq : TauCeti.mahlerMeasure α =
      (PaperLib.Polynomial.lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [PaperLib.NumberField.mahlerMeasure_eq_minpoly_int hα_int, hminZ]
  have hw := PaperLib.Polynomial.lehmerPoly_dobrowolski_witness
  have hM_gt : 1 < TauCeti.mahlerMeasure α := hM_eq ▸ hw.2.2.2.2.1
  have hαnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1 := fun n hn hpow ↦ by
    have hM1 :=
      (PaperLib.NumberField.kronecker_mahlerMeasure_eq_one_iff hα_int hα0).mpr ⟨n, hn, hpow⟩
    linarith
  refine ⟨α, hα_aeval, hminZ, hα_int, hα0, hαnot, hdeg, hM_gt, hM_eq ▸ hw.2.2.2.2.2.1, ?_⟩
  rw [hdeg, hM_eq]
  simpa [PaperLib.Polynomial.lehmerPoly_natDegree] using hw.2.2.2.2.2.2

end PaperLib.NumberField
