/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Transcendental.BeukersIntegral
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.Divisor.ProgressionLcm.BatemanAsymptotic
import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import PaperLib.NumberTheory.Transcendental.LinearFormCriterion
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.LcmUpto

/-!
# Irrationality of $\zeta(2)$ and Apéry's Theorem for $\zeta(3)$

This module establishes the transcendence and irrationality of $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$
via Hermite–Lindemann transcendence of $\pi$, together with Frits Beukers' (1979) triple-integral
proof of Apéry's theorem that $\mathrm{Re}\,\zeta(3)$ is irrational. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Real.transcendental_rat_riemannZeta_two`: transcendence of $\mathrm{Re}\,\zeta(2)$ over
  $\mathbb{Q}$.
* `Real.irrational_riemannZeta_two`: irrationality of $\mathrm{Re}\,\zeta(2)$.
* `Real.exists_int_linearForm_beukersIntegral`: rational linear-form decomposition
  $I_n = u_n / \mathrm{lcm}(1, \dots, n)^3 + v_n\,\mathrm{Re}\,\zeta(3)$ of
  `Real.beukersIntegral n`.
* `Real.three_lt_four_mul_log_one_add_sqrt_two`: threshold inequality
  $3 < 4\log(1 + \sqrt{2})$.
* `Nat.eventually_lcmUpto_pow_three_le_exp`: asymptotic exponential upper bound
  $\mathrm{lcm}(1, \dots, n)^3 \le \exp((3 + \delta) n)$ deduced from the Bateman–Kalb–Stenger
  asymptotic `PaperLib.Nat.tendsto_log_progressionLcm_div` at $(1, 1)$.
* `Real.irrational_riemannZeta_three`: Apéry's theorem ($\mathrm{Re}\,\zeta(3)$ is irrational).

## References

* F. Beukers, *A note on the irrationality of ζ(2) and ζ(3)* (1979), Bulletin of the London
  Mathematical Society 11(3), 268--272, doi:10.1112/blms/11.3.268.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. Silverman, *An Introduction to the Theory
  of Numbers*][hardy2008introduction] (2008), Oxford University Press, ISBN 978-0-19-921986-5.
* R. Apéry, *Irrationalité de $\zeta(2)$ et $\zeta(3)$* (1979), Astérisque 61, 11--13.
* P. T. Bateman, J. Kalb, and A. Stenger, *A limit involving least common multiples* (2002),
  The American Mathematical Monthly 109, Problem 10797.

## Tags

riemann zeta, Apery's theorem, irrationality, transcendence, Beukers integral
-/

public section

open Filter Polynomial
open scoped Topology

section IrrationalZetaTwo

namespace Real

/-- The real Riemann zeta value $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$ is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_riemannZeta_two : Transcendental ℚ (riemannZeta 2).re := by
  intro halg
  have hpi_sq_alg : IsAlgebraic ℚ (Real.pi ^ 2) := by
    rw [show Real.pi ^ 2 = (6 : ℝ) * (riemannZeta 2).re by
      rw [Harmonic.riemannZeta_two_re]
      ring]
    exact (isAlgebraic_natCast 6).mul halg
  let a : integralClosure ℚ ℝ := ⟨Real.pi ^ 2, hpi_sq_alg.isIntegral⟩
  have hpi_int : IsIntegral (integralClosure ℚ ℝ) Real.pi :=
    ⟨X ^ 2 - C a, by monicity!, by simp [a]⟩
  exact Real.transcendental_rat_pi (hpi_int.trans_isAlgebraic ℚ)

/-- The real Riemann zeta value $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$ is irrational. -/
theorem irrational_riemannZeta_two : Irrational (riemannZeta 2).re :=
  transcendental_rat_riemannZeta_two.irrational

end Real

end IrrationalZetaTwo

section LinearFormAndApery

namespace Real

private lemma beukersMonomialIntegral_lt_linearForm {n r s : ℕ} (hr : r ≤ n) (hsr : s < r) :
    ∃ u : ℤ, beukersMonomialIntegral r s = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3) := by
  rw [beukersMonomialIntegral_of_lt hsr]
  set d : ℕ := Nat.lcmUpto n
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
  have hdiff_pos : 0 < r - s := Nat.sub_pos_of_lt hsr
  have hdiff_dvd : r - s ∣ d := Nat.dvd_lcmUpto hdiff_pos (by omega)
  let q : ℕ → ℕ := fun m ↦ (d / (r - s)) * (d / m) ^ 2
  refine ⟨∑ m ∈ Finset.Icc (s + 1) r, (q m : ℤ), ?_⟩
  rw [Int.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_mem := Finset.mem_Icc.mp hm
  have hm_pos : 0 < m := by omega
  have hm_dvd : m ∣ d := Nat.dvd_lcmUpto hm_pos (le_trans hm_mem.2 hr)
  have h1 : d = (r - s) * (d / (r - s)) := (Nat.mul_div_cancel' hdiff_dvd).symm
  have h2 : d = m * (d / m) := (Nat.mul_div_cancel' hm_dvd).symm
  have hd3 : (d : ℝ) ^ 3 = (((r - s : ℕ) : ℝ) * (m : ℝ) ^ 2) * (q m : ℝ) := by
    exact_mod_cast show d ^ 3 = ((r - s) * m ^ 2) * ((d / (r - s)) * (d / m) ^ 2) by
      calc d ^ 3 = d * d ^ 2 := by ring
        _ = ((r - s) * (d / (r - s))) * (m * (d / m)) ^ 2 := by rw [← h1, ← h2]
        _ = ((r - s) * m ^ 2) * ((d / (r - s)) * (d / m) ^ 2) := by ring
  have hden_ne : ((r - s : ℕ) : ℝ) * (m : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hdiff_pos.ne')
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm_pos.ne'))
  rw [Int.cast_natCast, div_mul_div_comm, one_mul, div_eq_div_iff hden_ne (pow_ne_zero 3 hd0),
    one_mul]
  exact hd3.trans (mul_comm _ _)

private lemma beukersMonomialIntegral_linearForm {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    ∃ u v : ℤ, beukersMonomialIntegral r s =
      (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3) + (v : ℝ) * (riemannZeta 3).re := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [beukersMonomialIntegral_symm]
    obtain ⟨u, hu⟩ := beukersMonomialIntegral_lt_linearForm hs hrs
    exact ⟨u, 0, by simp [hu]⟩
  · rw [beukersMonomialIntegral_self]
    set d : ℕ := Nat.lcmUpto n
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
    let q : ℕ → ℕ := fun m ↦ 2 * (d / m) ^ 3
    refine ⟨-∑ m ∈ Finset.Icc 1 r, (q m : ℤ), 2, ?_⟩
    rw [Int.cast_neg, Int.cast_sum, neg_div, Finset.sum_div, mul_sub, sub_eq_add_neg, add_comm,
      Int.cast_ofNat]
    congr 1
    rw [Finset.mul_sum]
    have hsum : (∑ x ∈ Finset.Icc 1 r, 2 * (1 / (x : ℝ) ^ 3)) =
        ∑ i ∈ Finset.Icc 1 r, ((q i : ℤ) : ℝ) / (d : ℝ) ^ 3 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_mem := Finset.mem_Icc.mp hm
      have hm_dvd : m ∣ d := Nat.dvd_lcmUpto hm_mem.1 (le_trans hm_mem.2 hr)
      have h2 : d = m * (d / m) := (Nat.mul_div_cancel' hm_dvd).symm
      have hd3 : 2 * (d : ℝ) ^ 3 = (m : ℝ) ^ 3 * (q m : ℝ) := by
        exact_mod_cast show 2 * d ^ 3 = m ^ 3 * (2 * (d / m) ^ 3) by
          calc 2 * d ^ 3 = 2 * (m * (d / m)) ^ 3 := by rw [← h2]
            _ = m ^ 3 * (2 * (d / m) ^ 3) := by ring
      have hm3_ne : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_mem.1))
      rw [Int.cast_natCast, mul_one_div, div_eq_div_iff hm3_ne (pow_ne_zero 3 hd0)]
      exact hd3.trans (mul_comm _ _)
    rw [hsum]
  · obtain ⟨u, hu⟩ := beukersMonomialIntegral_lt_linearForm hr hsr
    exact ⟨u, 0, by simp [hu]⟩

/-- Rational linear-form representation of Beukers' triple integral: for every $n \in \mathbb{N}$,
there exist integers $u, v \in \mathbb{Z}$ such that
$I_n = \frac{u}{\mathrm{lcm}(1, \dots, n)^3} + v\,\mathrm{Re}\,\zeta(3)$. -/
theorem exists_int_linearForm_beukersIntegral (n : ℕ) :
    ∃ u v : ℤ,
      beukersIntegral n = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3) + (v : ℝ) * (riemannZeta 3).re := by
  let p : ℤ[X] := Polynomial.shiftedLegendre n
  have hsum_form : ∀ (S : Finset (ℕ × ℕ)), (∀ rs ∈ S, rs.1 ≤ n ∧ rs.2 ≤ n) →
      ∃ u v : ℤ,
        (∑ rs ∈ S, ((p.coeff rs.1 * p.coeff rs.2 : ℤ) : ℝ) *
            beukersMonomialIntegral rs.1 rs.2) =
          (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3) + (v : ℝ) * (riemannZeta 3).re := by
    classical
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | @insert a S ha ih =>
      have ha_mem := hS a (Finset.mem_insert_self a S)
      obtain ⟨u₁, v₁, h₁⟩ := beukersMonomialIntegral_linearForm ha_mem.1 ha_mem.2
      obtain ⟨u₂, v₂, h₂⟩ := ih fun rs hrs ↦ hS rs (Finset.mem_insert_of_mem hrs)
      refine ⟨(p.coeff a.1 * p.coeff a.2) * u₁ + u₂, (p.coeff a.1 * p.coeff a.2) * v₁ + v₂, ?_⟩
      rw [Finset.sum_insert ha, h₁, h₂]
      simp only [Int.cast_add, Int.cast_mul, mul_add, mul_div_assoc', add_div]
      ring
  obtain ⟨u, v, huv⟩ := hsum_form ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) fun rs hrs ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrs
    exact ⟨Nat.lt_succ_iff.mp hrs.1, Nat.lt_succ_iff.mp hrs.2⟩
  refine ⟨u, v, ?_⟩
  rw [beukersIntegral_eq_sum_beukersMonomialIntegral n, ← Finset.sum_product']
  exact huv

/-- Quantitative threshold inequality $3 < 4 \log(1 + \sqrt{2})$ underlying Beukers' proof. -/
theorem three_lt_four_mul_log_one_add_sqrt_two :
    (3 : ℝ) < 4 * Real.log (1 + Real.sqrt 2) := by
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hexp3_lt : Real.exp 3 < (1 + Real.sqrt 2) ^ 4 := by
    have hexp3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow3 : (Real.exp 1) ^ 3 < 3 ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsq1 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by
      calc (1 + Real.sqrt 2) ^ 2
          = 1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
        _ = 3 + 2 * Real.sqrt 2 := by rw [hsq2]; ring
    have hpow4 : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
      calc (1 + Real.sqrt 2) ^ 4
          = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = (3 + 2 * Real.sqrt 2) ^ 2 := by rw [hsq1]
        _ = 9 + 12 * Real.sqrt 2 + 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 17 + 12 * Real.sqrt 2 := by rw [hsq2]; ring
    linarith [hpow3, hpow4, h1_lt_sqrt2, hexp3_eq]
  have hlog : (3 : ℝ) < Real.log ((1 + Real.sqrt 2) ^ 4) :=
    (Real.lt_log_iff_exp_lt (pow_pos (by positivity) 4)).mpr hexp3_lt
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

private lemma eventually_beukersIntegral_le_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      beukersIntegral n ≤ Real.exp (-(4 * Real.log (1 + Real.sqrt 2) - δ) * (n : ℝ)) := by
  let c₀ : ℝ := 4 * Real.log (1 + Real.sqrt 2)
  have h1ps2_pos : 0 < 1 + Real.sqrt 2 := by positivity
  have hinv_eq : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [h1ps2_pos.ne']
    linarith [hsq]
  have h1 : (1 + Real.sqrt 2)⁻¹ = Real.exp (-Real.log (1 + Real.sqrt 2)) := by
    rw [Real.exp_neg, Real.exp_log h1ps2_pos]
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (δ * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  filter_upwards [eventually_ge_atTop 1,
    htend.eventually_ge_atTop ((1 / 4 : ℝ) * Real.exp c₀)] with n hn hcn
  have hpow_eq : (Real.sqrt 2 - 1) ^ (4 * (n - 1)) = Real.exp c₀ * Real.exp (-c₀ * (n : ℝ)) := by
    rw [hinv_eq, h1, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one]
    dsimp only [c₀]
    ring
  calc beukersIntegral n
      ≤ 1 / 4 * (Real.sqrt 2 - 1) ^ (4 * (n - 1)) := beukersIntegral_le hn
    _ = ((1 / 4 : ℝ) * Real.exp c₀) * Real.exp (-c₀ * (n : ℝ)) := by rw [hpow_eq]; ring
    _ ≤ Real.exp (δ * (n : ℝ)) * Real.exp (-c₀ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcn (Real.exp_pos _).le
    _ = Real.exp (-(c₀ - δ) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

end Real

namespace Nat

/-- Asymptotic exponential upper bound on $\mathrm{lcm}(1, \dots, n)^3$: for every $\delta > 0$,
eventually $\mathrm{lcm}(1, \dots, n)^3 \le \exp((3 + \delta) n)$ as $n \to \infty$, deduced from
the Bateman–Kalb–Stenger asymptotic `PaperLib.Nat.tendsto_log_progressionLcm_div` at
$(a, b) = (1, 1)$. -/
theorem eventually_lcmUpto_pow_three_le_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((Nat.lcmUpto n ^ 3 : ℕ) : ℝ) ≤ Real.exp ((3 + δ) * (n : ℝ)) := by
  have hlim := PaperLib.Nat.tendsto_log_progressionLcm_div (a := 1) (b := 1) zero_lt_one
    zero_lt_one (Nat.coprime_one_left 1)
  simp only [Nat.cast_one, PaperLib.Nat.coprimeRecipMean_one, mul_one] at hlim
  have hlt : ∀ᶠ n : ℕ in atTop,
      Real.log (PaperLib.Nat.progressionLcm 1 1 n : ℝ) / (n : ℝ) < 1 + δ / 3 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 1, hlt] with n hn hlog_lt
  have hlog_le : Real.log (PaperLib.Nat.progressionLcm 1 1 n : ℝ) ≤ (1 + δ / 3) * (n : ℝ) :=
    ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hlog_lt).le
  have hlcm_le : Nat.lcmUpto n ≤ PaperLib.Nat.progressionLcm 1 1 n := by
    rw [PaperLib.Nat.progressionLcm_one_one]
    exact Nat.le_of_dvd (Nat.lcmUpto_pos (n + 1)) (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ n))
  have hlcm_pos : (0 : ℝ) < Nat.lcmUpto n := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  have hexp_le : (Nat.lcmUpto n : ℝ) ≤ Real.exp ((1 + δ / 3) * (n : ℝ)) :=
    (Real.log_le_iff_le_exp hlcm_pos).mp
      ((Real.log_le_log hlcm_pos (Nat.cast_le.mpr hlcm_le)).trans hlog_le)
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ hlcm_pos.le hexp_le 3).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end Nat

namespace Real

/-- **Apéry's theorem**: the real Riemann zeta value $\mathrm{Re}\,\zeta(3)$ is irrational. -/
theorem irrational_riemannZeta_three : Irrational (riemannZeta 3).re := by
  let u : ℕ → ℤ := fun n ↦ (exists_int_linearForm_beukersIntegral n).choose
  let v : ℕ → ℤ := fun n ↦ (exists_int_linearForm_beukersIntegral n).choose_spec.choose
  have hlin : ∀ n : ℕ,
      beukersIntegral n =
        (u n : ℝ) / ((Nat.lcmUpto n ^ 3 : ℕ) : ℝ) + (v n : ℝ) * (riemannZeta 3).re :=
    fun n ↦ by
      rw [Nat.cast_pow]
      exact (exists_int_linearForm_beukersIntegral n).choose_spec.choose_spec
  refine Real.irrational_of_linearForm_bounds
    (α := (riemannZeta 3).re) (c₀ := 4 * Real.log (1 + Real.sqrt 2)) (c₂ := 3)
    (u := u) (v := v) (D := fun n ↦ Nat.lcmUpto n ^ 3)
    three_lt_four_mul_log_one_add_sqrt_two
    (fun n ↦ Nat.one_le_pow 3 (Nat.lcmUpto n) (Nat.lcmUpto_pos n))
    (Eventually.of_forall fun n ↦ ?_) (fun δ hδ ↦ ?_)
    (fun _ ↦ Nat.eventually_lcmUpto_pow_three_le_exp)
  · rw [← hlin n]
    exact (beukersIntegral_pos n).ne'
  · filter_upwards [eventually_beukersIntegral_le_exp hδ] with n hn
    rw [← hlin n, abs_of_pos (beukersIntegral_pos n)]
    exact hn

end Real

end LinearFormAndApery
