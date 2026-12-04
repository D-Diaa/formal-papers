module

public import PaperLib.NumberTheory.ArithmeticFunction.MoebiusLogSum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Explicit Higher-Order Upper Bounds for Coprime Möbius Logarithmic Sums

This module establishes explicit upper bounds under standard Lean axioms for the coprime-restricted
Möbius logarithmic sum `ArithmeticFunction.checkMoebiusSum` of order $k \ge 2$, together with the
first-order $(q = 1, \sigma = 1) \implies (q \ge 1, \sigma \ge 1)$ reduction and a counterexample
demonstrating sharpness of the threshold $X \ge 1$.

## Main declarations

- `ArithmeticFunction.checkMoebiusSum_two_one_le`: unweighted second-order bound
  $\check{m}_1^{(2)}(X, 1) \le 2 \log X$ for all $X \ge 1$.
- `ArithmeticFunction.checkMoebiusSum_le_of_two_le`: general higher-order bound
  $\check{m}_q^{(k)}(X, \sigma) \le \frac{q}{\varphi(q)}(k + (\sigma - 1)\log X)(\log X)^{k - 1}$
  for all $q \ge 1$, $k \ge 2$, $X \ge 1$, and $\sigma \ge 1$.
- `ArithmeticFunction.checkMoebiusSum_one_le_of_unweighted`: reduction of the general first-order
  bound for $(q \ge 1, X \ge 1, \sigma \ge 1)$ to an unweighted bound $\check{m}_1^{(1)}(Y, 1) \le
  C$ ($Y \ge 1$).
- `ArithmeticFunction.checkMoebiusSum_two_div_two_sharp`: domain-sharpness counterexample showing
  that the upper-bound formula fails on $0 < X < 1$.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction.Moebius BigOperators Interval Topology

namespace ArithmeticFunction

/-! ### 1. Logarithmic, Euler--Mascheroni, and first Stieltjes sequence estimates -/

private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  have hcont_mid : ContinuousOn (fun u : ℝ ↦ 2 / (1 - u ^ 2)) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht0]
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun u hu ↦ ?_
    have hu1 : u < 1 := hu.2.trans_lt ht1
    nlinarith [hu.1]
  have hint_eq : Real.log ((1 + t) / (1 - t)) = ∫ u in (0 : ℝ)..t, 2 / (1 - u ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.log ((1 + u) / (1 - u))) ?_ hcont_mid.intervalIntegrable]
    · simp
    · intro u hu
      rw [Set.uIcc_of_le ht0, Set.mem_Icc] at hu
      have hu1 : u < 1 := hu.2.trans_lt ht1
      have h1p : 0 < 1 + u := by linarith [hu.1]
      have h1m : 0 < 1 - u := by linarith
      have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
        (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).log h1p.ne').congr_deriv
          (by simp only [Pi.add_apply, one_div]; ring)
      have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - u)) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).log h1m.ne').congr_deriv
          (by simp only [Pi.sub_apply]; ring)
      have hfun : (fun x ↦ Real.log (1 + x) - Real.log (1 - x)) =ᶠ[𝓝 u]
          (fun x ↦ Real.log ((1 + x) / (1 - x))) := by
        filter_upwards [lt_mem_nhds (by linarith : (-1 : ℝ) < u),
          gt_mem_nhds hu1] with x hx1 hx2
        rw [Real.log_div (by linarith) (by linarith)]
      have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
      exact ((hd1.sub hd2).congr_of_eventuallyEq hfun.symm).congr_deriv
        (by field_simp [h1p.ne', h1m.ne', hden]; ring)
  have hpoly_int :
      (∫ u in (0 : ℝ)..t, 2 * (1 + u ^ 2 + u ^ 4)) = 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)) ?_
      ((by fun_prop : Continuous (fun u : ℝ ↦ 2 * (1 + u ^ 2 + u ^ 4))).intervalIntegrable 0 t)]
    · simp
    · intro u _
      have hd := ((hasDerivAt_id' u).add (((hasDerivAt_id' u).pow 3).div_const 3)).add
        (((hasDerivAt_id' u).pow 5).div_const 5)
      exact ((hd.const_mul 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have htail_int :
      (∫ u in (0 : ℝ)..t, 2 * u ^ 6 / (1 - t ^ 2)) = 2 * t ^ 7 / (7 * (1 - t ^ 2)) := by
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ 2 * u ^ 7 / (7 * (1 - t ^ 2))) ?_
      ((by fun_prop : Continuous (fun u : ℝ ↦ 2 * u ^ 6 / (1 - t ^ 2))).intervalIntegrable 0 t)]
    · simp
    · intro u _
      exact (((((hasDerivAt_id' u).pow 7).const_mul 2).div_const
        (7 * (1 - t ^ 2))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by field_simp [h1t2]; ring)
  rw [hint_eq]
  constructor
  · rw [← hpoly_int]
    refine intervalIntegral.integral_mono_on ht0
      ((by fun_prop : Continuous (fun u : ℝ ↦ 2 * (1 + u ^ 2 + u ^ 4))).intervalIntegrable 0 t)
      hcont_mid.intervalIntegrable fun u hu ↦ ?_
    have hu1 : u < 1 := hu.2.trans_lt ht1
    rw [le_div_iff₀ (by nlinarith [hu.1])]
    have hrem : 0 ≤ 2 * u ^ 6 := by positivity
    linarith [show 2 * (1 + u ^ 2 + u ^ 4) * (1 - u ^ 2) = 2 - 2 * u ^ 6 by ring]
  · have hrhs_eq :
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) =
          ∫ u in (0 : ℝ)..t, (2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - t ^ 2)) := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun u : ℝ ↦ 2 * (1 + u ^ 2 + u ^ 4))).intervalIntegrable 0 t)
        ((by fun_prop : Continuous (fun u : ℝ ↦ 2 * u ^ 6 / (1 - t ^ 2))).intervalIntegrable 0 t),
        hpoly_int, htail_int]
      ring
    rw [hrhs_eq]
    refine intervalIntegral.integral_mono_on ht0 hcont_mid.intervalIntegrable
      ((by fun_prop : Continuous (fun u : ℝ ↦
        2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - t ^ 2))).intervalIntegrable 0 t) fun u hu ↦ ?_
    have hu1 : u < 1 := hu.2.trans_lt ht1
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hid : 2 / (1 - u ^ 2) = 2 * (1 + u ^ 2 + u ^ 4) + 2 * u ^ 6 / (1 - u ^ 2) := by
      field_simp [h1u2.ne']
      ring
    rw [hid]
    have htail_le : 2 * u ^ 6 / (1 - u ^ 2) ≤ 2 * u ^ 6 / (1 - t ^ 2) := by
      rw [div_le_div_iff₀ h1u2 h1t2]
      have hu6 : 0 ≤ 2 * u ^ 6 := by positivity
      have hut : u ^ 2 ≤ t ^ 2 := by nlinarith [hu.1, hu.2]
      nlinarith
    linarith

private lemma log_two_bounds :
    (693147 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_three_bounds :
    (109860 / 100000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 109862 / 100000 := by
  have hb := log_one_add_div_one_sub_bounds (t := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  have heq : ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) = (3 / 2 : ℝ) := by norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num)] at hb
  norm_num at hb
  have h2 := log_two_bounds
  constructor <;> linarith

private lemma log_five_bounds :
    (160943 / 100000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 160944 / 100000 := by
  have hb := log_one_add_div_one_sub_bounds (t := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  have heq : ((1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ))) = (5 / 4 : ℝ) := by norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num), h4] at hb
  norm_num at hb
  have h2 := log_two_bounds
  constructor <;> linarith

private lemma harmonic_sub_log_sub_gamma_tight {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ) + 1) ≤ (harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant ≤ 1 / (2 * (k : ℝ)) := by
  set b : ℕ → ℝ := fun n ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) -
    1 / (2 * ((n + 1 : ℕ) : ℝ))
  set c : ℕ → ℝ := fun n ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) -
    1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    set m : ℕ := n + 1
    have hm1 : 1 ≤ m := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    set t : ℝ := 1 / (2 * (m : ℝ) + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hlog_eq : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
        Real.log ((1 + t) / (1 - t)) := by
      rw [← Real.log_div (by positivity) hmR.ne']
      congr 1
      simp only [t, Nat.cast_add, Nat.cast_one]
      have hden1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have hden2 : 1 - 1 / (2 * (m : ℝ) + 1) ≠ 0 := by
        have hlt : 1 / (2 * (m : ℝ) + 1) < 1 := ht1
        linarith
      field_simp [hmR.ne', hden1, hden2]
      ring
    have hub := (log_one_add_div_one_sub_bounds ht0 ht1).2
    have htsimple :
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) ≤
          2 * t / (1 - t ^ 2) := by
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
      rw [le_div_iff₀ h1t2]
      have hid : 2 * t - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) * (1 - t ^ 2) - 2 * t ^ 7 / 7 =
          t ^ 3 * (140 + 28 * t ^ 2 + 12 * t ^ 4) / 105 := by ring
      have hnn : 0 ≤ t ^ 3 * (140 + 28 * t ^ 2 + 12 * t ^ 4) / 105 := by positivity
      have hmul :
          2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) * (1 - t ^ 2) =
            2 * (t + t ^ 3 / 3 + t ^ 5 / 5) * (1 - t ^ 2) + 2 * t ^ 7 / 7 := by
        field_simp [h1t2.ne']
      linarith
    have hrat :
        1 / ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ)) + 1 / (2 * (m : ℝ)) =
          2 * t / (1 - t ^ 2) := by
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have h1t2_eq : 1 - t ^ 2 = 4 * (m : ℝ) * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 := by
        dsimp only [t]
        field_simp [h2m1_ne]
        ring
      rw [h1t2_eq, Nat.cast_add, Nat.cast_one]
      dsimp only [t]
      field_simp [hmR.ne', hm1_ne, h2m1_ne]
      ring
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      ring
    change (harmonic m : ℝ) - Real.log (m : ℝ) - 1 / (2 * (m : ℝ)) ≤
      (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ))
    linarith [hharm, hlog_eq, hub, htsimple, hrat]
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun n ↦ by
    set m : ℕ := n + 1
    have hm1 : 1 ≤ m := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    set t : ℝ := 1 / (2 * (m : ℝ) + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hlog_eq : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
        Real.log ((1 + t) / (1 - t)) := by
      rw [← Real.log_div (by positivity) hmR.ne']
      congr 1
      simp only [t, Nat.cast_add, Nat.cast_one]
      have hden1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have hden2 : 1 - 1 / (2 * (m : ℝ) + 1) ≠ 0 := by
        have hlt : 1 / (2 * (m : ℝ) + 1) < 1 := ht1
        linarith
      field_simp [hmR.ne', hden1, hden2]
      ring
    have hlb := (log_one_add_div_one_sub_bounds ht0 ht1).1
    have hcubic : 2 * (t + t ^ 3 / 3) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) := by
      linarith [show (0 : ℝ) ≤ t ^ 5 / 5 by positivity]
    have hd1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have hd3 : 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
    have hrat :
        2 * (t + t ^ 3 / 3) -
          (1 / ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) + 1 / (2 * (m : ℝ) + 1)) =
          (16 * (m : ℝ) ^ 2 + 22 * (m : ℝ) + 9) /
            (3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 3 * (2 * ((m : ℝ) + 1) + 1)) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      field_simp [hd1, hd2, hd3]
      ring
    have hrat_nn :
        0 ≤ (16 * (m : ℝ) ^ 2 + 22 * (m : ℝ) + 9) /
          (3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 3 * (2 * ((m : ℝ) + 1) + 1)) := by
      positivity
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      ring
    change (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) -
        1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) ≤
      (harmonic m : ℝ) - Real.log (m : ℝ) - 1 / (2 * (m : ℝ) + 1)
    linarith [hharm, hlog_eq, hlb, hcubic, hrat, hrat_nn]
  have htend_base :
      Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have htend_b : Tendsto b atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (by norm_num))
    simpa [b] using htend_base.sub h0
  have htend_c : Tendsto c atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (by norm_num)).atTop_add tendsto_const_nhds)
    simpa [c] using htend_base.sub h0
  have hb_le : b (k - 1) ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto htend_b (eventually_ge_atTop (k - 1) |>.mono fun n hn ↦ hb_mono hn)
  have hc_ge : Real.eulerMascheroniConstant ≤ c (k - 1) :=
    le_of_tendsto htend_c (eventually_ge_atTop (k - 1) |>.mono fun n hn ↦ hc_anti hn)
  have hk_sub : k - 1 + 1 = k := by omega
  simp only [b, c, hk_sub] at hb_le hc_ge
  constructor <;> linarith

private lemma eulerMascheroniConstant_tight_bounds :
    (573 / 1000 : ℝ) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ 583 / 1000 := by
  have hb5 := harmonic_sub_log_sub_gamma_tight (k := 5) (by norm_num)
  have hh5 : (harmonic 5 : ℝ) = 137 / 60 := by norm_num [harmonic, Finset.sum_range_succ]
  rw [hh5] at hb5
  norm_num at hb5
  have hl5 := log_five_bounds
  constructor <;> linarith

private noncomputable def logHarmonicSum (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)

private lemma logHarmonicSum_succ (k : ℕ) :
    logHarmonicSum (k + 1) =
      logHarmonicSum k + Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  simp only [logHarmonicSum]
  rw [Finset.sum_Icc_succ_top (by omega)]

private noncomputable def stieltjesSeq (k : ℕ) : ℝ :=
  Real.log (k : ℝ) ^ 2 - 2 * logHarmonicSum k + Real.log (k : ℝ) / (k : ℝ)

private lemma stieltjesSeq_step_bounds {k : ℕ} (hk : 5 ≤ k) :
    0 ≤ stieltjesSeq k - stieltjesSeq (k + 1) ∧
      stieltjesSeq k - stieltjesSeq (k + 1) ≤
        (1 / 4 : ℝ) *
          ((2 - 2 * Real.log ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 -
            (2 - 2 * Real.log (k : ℝ)) / (k : ℝ) ^ 2) := by
  set h : ℝ → ℝ := fun x ↦ 2 * Real.log x / x
  set h' : ℝ → ℝ := fun x ↦ (2 - 2 * Real.log x) / x ^ 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk5R : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcont_prod : ContinuousOn (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * h' x)
      (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := by
    rw [Set.uIcc_of_le (by linarith)]
    refine (continuousOn_id.sub continuousOn_const |>.sub continuousOn_const).mul ?_
    refine (continuousOn_const.sub (continuousOn_const.mul ?_)).div
      (continuousOn_id.pow 2) (fun x hx ↦ by nlinarith [hx.1, hk5R])
    exact Real.continuousOn_log.mono fun x hx ↦ by
      rw [Set.mem_Icc] at hx
      exact (by linarith [hx.1] : x ≠ 0)
  have hstep_id :
      stieltjesSeq k - stieltjesSeq (k + 1) =
        ∫ x in (k : ℝ)..((k : ℝ) + 1), (x - (k : ℝ) - 1 / 2) * h' x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (x - (k : ℝ) - 1 / 2) * h x - Real.log x ^ 2) ?_
      hcont_prod.intervalIntegrable]
    · simp only [stieltjesSeq, logHarmonicSum_succ, hk1_eq, h]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_pos.ne', hk1_ne]
      ring
    · intro x hx
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hhd : HasDerivAt h (h' x) x :=
        (((Real.hasDerivAt_log hx_pos.ne').const_mul 2).div (hasDerivAt_id' x)
          hx_pos.ne').congr_deriv (by dsimp only [h']; field_simp [hx_pos.ne'])
      have hd1 := (((hasDerivAt_id' x).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)).mul hhd
      have hd2 := (Real.hasDerivAt_log hx_pos.ne').pow 2
      exact ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp only [h]; field_simp [hx_pos.ne']; norm_num)
  have hzero_int : ∀ c : ℝ,
      (∫ x in (k : ℝ)..((k : ℝ) + 1), (x - (k : ℝ) - 1 / 2) * c) = 0 := by
    intro c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (1 / 2 : ℝ) * (x - (k : ℝ) - 1 / 2) ^ 2 * c) ?_
      ((by fun_prop : Continuous (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * c)).intervalIntegrable _ _)]
    · ring
    · intro x _
      have hd := ((((hasDerivAt_id' x).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)).pow 2).const_mul
        (1 / 2 : ℝ) |>.mul_const c
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hh'_mono : MonotoneOn h' (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · refine (continuousOn_const.sub (continuousOn_const.mul ?_)).div
        (continuousOn_id.pow 2) (fun x hx ↦ by nlinarith [hx.1, hk5R])
      exact Real.continuousOn_log.mono fun x hx ↦ by
        rw [Set.mem_Icc] at hx
        exact (by linarith [hx.1] : x ≠ 0)
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hx2_ne : x ^ 2 ≠ 0 := by positivity
      exact (((differentiableAt_const _).sub
        ((Real.differentiableAt_log hx_pos.ne').const_mul 2)).div
        (differentiableAt_id.pow 2) hx2_ne).differentiableWithinAt
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hx2_ne : x ^ 2 ≠ 0 := by positivity
      have hd : HasDerivAt h' ((4 * Real.log x - 6) / x ^ 3) x := by
        have hd_num := (hasDerivAt_const x (2 : ℝ)).sub
          ((Real.hasDerivAt_log hx_pos.ne').const_mul 2)
        exact ((hd_num.div ((hasDerivAt_id' x).pow 2) hx2_ne).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by dsimp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hx_pos.ne']; ring)
      rw [hd.deriv]
      have hk5x : (5 : ℝ) ≤ x := by linarith [hx.1]
      have hlog5 : (160943 / 100000 : ℝ) ≤ Real.log x :=
        log_five_bounds.1.trans (Real.log_le_log (by norm_num) hk5x)
      exact div_nonneg (by linarith) (by positivity)
  rw [hstep_id]
  constructor
  · set c₀ := h' ((k : ℝ) + 1 / 2)
    have hshift :
        (∫ x in (k : ℝ)..((k : ℝ) + 1), (x - (k : ℝ) - 1 / 2) * h' x) =
          ∫ x in (k : ℝ)..((k : ℝ) + 1), (x - (k : ℝ) - 1 / 2) * (h' x - c₀) := by
      have hsub : (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * (h' x - c₀)) =
          (fun x ↦ (x - (k : ℝ) - 1 / 2) * h' x - (x - (k : ℝ) - 1 / 2) * c₀) := by
        ext x
        ring
      rw [hsub, intervalIntegral.integral_sub hcont_prod.intervalIntegrable
        ((by fun_prop : Continuous (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * c₀)).intervalIntegrable
          _ _), hzero_int, sub_zero]
    rw [hshift]
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ ?_
    have hmid_mem : (k : ℝ) + 1 / 2 ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    rcases le_or_gt x ((k : ℝ) + 1 / 2) with hle | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr (hh'_mono hx hmid_mem hle))
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (hh'_mono hmid_mem hx hgt.le))
  · set cm := (h' (k : ℝ) + h' ((k : ℝ) + 1)) / 2
    have hshift :
        (∫ x in (k : ℝ)..((k : ℝ) + 1), (x - (k : ℝ) - 1 / 2) * h' x) =
          ∫ x in (k : ℝ)..((k : ℝ) + 1), (x - (k : ℝ) - 1 / 2) * (h' x - cm) := by
      have hsub : (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * (h' x - cm)) =
          (fun x ↦ (x - (k : ℝ) - 1 / 2) * h' x - (x - (k : ℝ) - 1 / 2) * cm) := by
        ext x
        ring
      rw [hsub, intervalIntegral.integral_sub hcont_prod.intervalIntegrable
        ((by fun_prop : Continuous (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * cm)).intervalIntegrable
          _ _), hzero_int, sub_zero]
    rw [hshift, hk1_eq]
    have hconst_int :
        (∫ _ in (k : ℝ)..((k : ℝ) + 1), (1 / 4 : ℝ) * (h' ((k : ℝ) + 1) - h' (k : ℝ))) =
          (1 / 4 : ℝ) * (h' ((k : ℝ) + 1) - h' (k : ℝ)) := by
      simp
    rw [← hconst_int]
    have hsub_cont : ContinuousOn
        (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * (h' x - cm)) (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := by
      have hsub : (fun x : ℝ ↦ (x - (k : ℝ) - 1 / 2) * (h' x - cm)) =
          (fun x ↦ (x - (k : ℝ) - 1 / 2) * h' x - (x - (k : ℝ) - 1 / 2) * cm) := by
        ext x
        ring
      rw [hsub]
      exact hcont_prod.sub (by fun_prop)
    refine intervalIntegral.integral_mono_on (by linarith) hsub_cont.intervalIntegrable
      intervalIntegrable_const fun x hx ↦ ?_
    have hk_mem : (k : ℝ) ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨le_rfl, by linarith⟩
    have hk1_mem : (k : ℝ) + 1 ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, le_rfl⟩
    have hlo := hh'_mono hk_mem hx hx.1
    have hhi := hh'_mono hx hk1_mem hx.2
    have habs1 : |x - (k : ℝ) - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have habs2 : |h' x - cm| ≤ (h' ((k : ℝ) + 1) - h' (k : ℝ)) / 2 := by
      dsimp only [cm]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc (x - (k : ℝ) - 1 / 2) * (h' x - cm)
        ≤ |(x - (k : ℝ) - 1 / 2) * (h' x - cm)| := le_abs_self _
      _ = |x - (k : ℝ) - 1 / 2| * |h' x - cm| := abs_mul _ _
      _ ≤ (1 / 2) * ((h' ((k : ℝ) + 1) - h' (k : ℝ)) / 2) :=
          mul_le_mul habs1 habs2 (abs_nonneg _) (by norm_num)
      _ = (1 / 4 : ℝ) * (h' ((k : ℝ) + 1) - h' (k : ℝ)) := by ring

private lemma exists_stieltjesLimit :
    ∃ aInf : ℝ, (137 / 1000 : ℝ) ≤ aInf ∧ aInf ≤ 150 / 1000 ∧
      ∀ k : ℕ, 5 ≤ k →
        0 ≤ stieltjesSeq k - aInf ∧
          stieltjesSeq k - aInf ≤ (Real.log (k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) := by
  have htele : ∀ k d : ℕ, 5 ≤ k →
      0 ≤ stieltjesSeq k - stieltjesSeq (k + d) ∧
        stieltjesSeq k - stieltjesSeq (k + d) ≤
          (Real.log (k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) := by
    intro k d hk
    suffices hfull :
        0 ≤ stieltjesSeq k - stieltjesSeq (k + d) ∧
          stieltjesSeq k - stieltjesSeq (k + d) ≤
            (1 / 4 : ℝ) *
              ((2 - 2 * Real.log ((k + d : ℕ) : ℝ)) / ((k + d : ℕ) : ℝ) ^ 2 -
                (2 - 2 * Real.log (k : ℝ)) / (k : ℝ) ^ 2) by
      refine ⟨hfull.1, hfull.2.trans ?_⟩
      have hkd5 : (5 : ℝ) ≤ ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k + d)
      have hlog_kd : (1 : ℝ) ≤ Real.log ((k + d : ℕ) : ℝ) := by
        linarith [log_five_bounds.1.trans (Real.log_le_log (by norm_num) hkd5)]
      have hneg_term : (2 - 2 * Real.log ((k + d : ℕ) : ℝ)) / ((k + d : ℕ) : ℝ) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := by positivity
      calc (1 / 4 : ℝ) *
              ((2 - 2 * Real.log ((k + d : ℕ) : ℝ)) / ((k + d : ℕ) : ℝ) ^ 2 -
                (2 - 2 * Real.log (k : ℝ)) / (k : ℝ) ^ 2)
          ≤ (1 / 4 : ℝ) * (0 - (2 - 2 * Real.log (k : ℝ)) / (k : ℝ) ^ 2) := by gcongr
        _ = (Real.log (k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) := by field_simp [hk2_ne]; ring
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := stieltjesSeq_step_bounds (k := k + d) (by omega)
      have hkd1 : k + (d + 1) = k + d + 1 := by omega
      rw [hkd1]
      constructor <;> linarith [ih.1, ih.2, hstep.1, hstep.2]
  set f : ℕ → ℝ := fun n ↦ stieltjesSeq (n + 5)
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun n ↦ by
    have hstep := (stieltjesSeq_step_bounds (k := n + 5) (by omega)).1
    dsimp only [f]
    have h1 : n + 1 + 5 = n + 5 + 1 := by omega
    rw [h1]
    linarith
  have hf_bdd : BddBelow (Set.range f) := by
    refine ⟨stieltjesSeq 5 - 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hb := (htele 5 n le_rfl).2
    have h5 : (Real.log ((5 : ℕ) : ℝ) - 1) / (2 * ((5 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      have hl5 := log_five_bounds.2
      norm_num at hl5 ⊢
      linarith
    have h5n : 5 + n = n + 5 := by omega
    rw [h5n] at hb
    dsimp only [f]
    linarith
  set aInf := ⨅ n : ℕ, f n
  have htend : Tendsto f atTop (𝓝 aInf) := tendsto_atTop_ciInf hf_anti hf_bdd
  have hk_bounds : ∀ k : ℕ, 5 ≤ k →
      0 ≤ stieltjesSeq k - aInf ∧
        stieltjesSeq k - aInf ≤ (Real.log (k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) := by
    intro k hk
    have htend_k : Tendsto (fun d : ℕ ↦ stieltjesSeq k - stieltjesSeq (k + d))
        atTop (𝓝 (stieltjesSeq k - aInf)) := by
      have hsub : (fun d : ℕ ↦ stieltjesSeq k - stieltjesSeq (k + d)) =
          (fun d : ℕ ↦ stieltjesSeq k - f (d + (k - 5))) := by
        ext d
        dsimp only [f]
        congr 2
        omega
      rw [hsub]
      exact tendsto_const_nhds.sub (htend.comp (tendsto_add_atTop_nat (k - 5)))
    refine ⟨ge_of_tendsto htend_k (Eventually.of_forall fun d ↦ (htele k d hk).1),
      le_of_tendsto htend_k (Eventually.of_forall fun d ↦ (htele k d hk).2)⟩
  have hL1 : logHarmonicSum 1 = 0 := by simp [logHarmonicSum]
  have hL2 : logHarmonicSum 2 = Real.log 2 / 2 := by
    rw [logHarmonicSum_succ 1, hL1]
    norm_num
  have hL3 : logHarmonicSum 3 = Real.log 2 / 2 + Real.log 3 / 3 := by
    rw [logHarmonicSum_succ 2, hL2]
    norm_num
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hL4 : logHarmonicSum 4 = Real.log 2 + Real.log 3 / 3 := by
    rw [logHarmonicSum_succ 3, hL3]
    norm_num [h4]
    ring
  have hL5 : logHarmonicSum 5 = Real.log 2 + Real.log 3 / 3 + Real.log 5 / 5 := by
    rw [logHarmonicSum_succ 4, hL4]
    norm_num
  have ha5 : (1495 / 10000 : ℝ) ≤ stieltjesSeq 5 ∧ stieltjesSeq 5 ≤ 1500 / 10000 := by
    simp only [stieltjesSeq, hL5]
    norm_num
    have hl2 := log_two_bounds
    have hl3 := log_three_bounds
    have hl5 := log_five_bounds
    constructor <;> nlinarith
  have hb5 := hk_bounds 5 le_rfl
  norm_num at hb5
  have hl5 := log_five_bounds
  refine ⟨aInf, ?_, ?_, hk_bounds⟩ <;> linarith

/-! ### 2. Remainder function for the second-order Möbius identity -/

private lemma log_le_linear_five {m : ℕ} (hm : 5 ≤ m) :
    Real.log (m : ℝ) ≤ (1 / 5 : ℝ) * (m : ℝ) + 62 / 100 := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : Real.log ((m : ℝ) / 5) ≤ (m : ℝ) / 5 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hdiv
  linarith [log_five_bounds.2]

private noncomputable def stieltjesRemainderPhi (B : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  y * (2 * (harmonic k : ℝ) * Real.log y - 2 * logHarmonicSum k - Real.log y ^ 2 -
    2 * Real.eulerMascheroniConstant * (harmonic k : ℝ)) - B * (k : ℝ)

private lemma stieltjesRemainderPhi_diag_bounds {aInf : ℝ}
    (ha_err : ∀ k : ℕ, 5 ≤ k →
      0 ≤ stieltjesSeq k - aInf ∧
        stieltjesSeq k - aInf ≤ (Real.log (k : ℝ) - 1) / (2 * (k : ℝ) ^ 2))
    (hB_lo : (-545 / 1000 : ℝ) ≤ aInf - 2 * Real.eulerMascheroniConstant ^ 2)
    (hB_hi : aInf - 2 * Real.eulerMascheroniConstant ^ 2 ≤ -505 / 1000)
    {m : ℕ} (hm1 : 1 ≤ m) :
    (-4 / 5 : ℝ) ≤
        stieltjesRemainderPhi (aInf - 2 * Real.eulerMascheroniConstant ^ 2) m (m : ℝ) ∧
      stieltjesRemainderPhi (aInf - 2 * Real.eulerMascheroniConstant ^ 2) m (m : ℝ) ≤ -2 / 5 := by
  set γ := Real.eulerMascheroniConstant
  set B := aInf - 2 * γ ^ 2
  have hg_bds := eulerMascheroniConstant_tight_bounds
  rcases lt_or_ge m 5 with hm5 | hm5
  · have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    have hl2 := log_two_bounds
    have hl3 := log_three_bounds
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hL1 : logHarmonicSum 1 = 0 := by simp [logHarmonicSum]
    have hL2 : logHarmonicSum 2 = Real.log 2 / 2 := by rw [logHarmonicSum_succ 1, hL1]; norm_num
    have hL3 : logHarmonicSum 3 = Real.log 2 / 2 + Real.log 3 / 3 := by
      rw [logHarmonicSum_succ 2, hL2]; norm_num
    have hL4 : logHarmonicSum 4 = Real.log 2 + Real.log 3 / 3 := by
      rw [logHarmonicSum_succ 3, hL3]; norm_num [hl4]; ring
    rcases hm_cases with rfl | rfl | rfl | rfl
    · have hh : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
      simp only [stieltjesRemainderPhi, hh, hL1]
      norm_num
      constructor <;> linarith
    · have hh : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic, Finset.sum_range_succ]
      simp only [stieltjesRemainderPhi, hh, hL2]
      norm_num
      constructor <;> nlinarith
    · have hh : (harmonic 3 : ℝ) = 11 / 6 := by norm_num [harmonic, Finset.sum_range_succ]
      simp only [stieltjesRemainderPhi, hh, hL3]
      norm_num
      constructor <;> nlinarith
    · have hh : (harmonic 4 : ℝ) = 25 / 12 := by norm_num [harmonic, Finset.sum_range_succ]
      have hl2_sq_lo : (693147 / 1000000 : ℝ) ^ 2 ≤ Real.log 2 ^ 2 := by nlinarith [hl2.1]
      have hl2_sq_hi : Real.log 2 ^ 2 ≤ (693148 / 1000000 : ℝ) ^ 2 := by
        nlinarith [hl2.1, hl2.2]
      simp only [stieltjesRemainderPhi, hh, hL4]
      push_cast
      rw [hl4, show (2 * Real.log 2) ^ 2 = 4 * Real.log 2 ^ 2 by ring]
      norm_num at hl2_sq_lo hl2_sq_hi
      constructor <;> linarith [hl2.1, hl2.2, hl3.1, hl3.2, hg_bds.1, hg_bds.2, hB_lo, hB_hi]
  · set rm := (harmonic m : ℝ) - Real.log (m : ℝ) - γ
    set em := stieltjesSeq m - aInf
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hrm := harmonic_sub_log_sub_gamma_tight hm1
    have hem := ha_err m hm5
    have hφ_eq : stieltjesRemainderPhi B m (m : ℝ) =
        (2 * (m : ℝ) * rm - 1) * Real.log (m : ℝ) + (m : ℝ) * em -
          2 * γ * (m : ℝ) * rm := by
      have hHm : (harmonic m : ℝ) = Real.log (m : ℝ) + γ + rm := by dsimp only [rm]; ring
      have hLm : 2 * logHarmonicSum m =
          Real.log (m : ℝ) ^ 2 + Real.log (m : ℝ) / (m : ℝ) - aInf - em := by
        dsimp only [em, stieltjesSeq]
        ring
      simp only [stieltjesRemainderPhi, B, hHm, hLm]
      field_simp [hm_pos.ne']
      ring
    rw [hφ_eq]
    have h2mrm_hi : 2 * (m : ℝ) * rm ≤ 1 := by
      calc 2 * (m : ℝ) * rm ≤ 2 * (m : ℝ) * (1 / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hrm.2 (by positivity)
        _ = 1 := by field_simp [hm_pos.ne']
    have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    have h2mrm_lo : 10 / 11 ≤ 2 * (m : ℝ) * rm := by
      calc (10 / 11 : ℝ) ≤ 2 * (m : ℝ) * (1 / (2 * (m : ℝ) + 1)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]
            linarith
        _ ≤ 2 * (m : ℝ) * rm := mul_le_mul_of_nonneg_left hrm.1 (by positivity)
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hlog_lin := log_le_linear_five hm5
    have hterm1_lo : (-15 / 100 : ℝ) ≤ (2 * (m : ℝ) * rm - 1) * Real.log (m : ℝ) := by
      have hsub_lo : -1 / (2 * (m : ℝ) + 1) ≤ 2 * (m : ℝ) * rm - 1 := by
        have h1 : 2 * (m : ℝ) * (1 / (2 * (m : ℝ) + 1)) - 1 = -1 / (2 * (m : ℝ) + 1) := by
          have hd : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hd]
          ring
        linarith [mul_le_mul_of_nonneg_left hrm.1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
      have hlog_div : Real.log (m : ℝ) / (2 * (m : ℝ) + 1) ≤ 15 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc (-15 / 100 : ℝ) ≤ -(Real.log (m : ℝ) / (2 * (m : ℝ) + 1)) := by linarith
        _ = (-1 / (2 * (m : ℝ) + 1)) * Real.log (m : ℝ) := by ring
        _ ≤ (2 * (m : ℝ) * rm - 1) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right hsub_lo hlog_nn
    have hterm1_hi : (2 * (m : ℝ) * rm - 1) * Real.log (m : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_nn
    have hmem_hi : (m : ℝ) * em ≤ 1 / 10 := by
      calc (m : ℝ) * em ≤ (m : ℝ) * ((Real.log (m : ℝ) - 1) / (2 * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hem.2 hm_pos.le
        _ = (Real.log (m : ℝ) - 1) / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']
        _ ≤ 1 / 10 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
    have hmem_lo : 0 ≤ (m : ℝ) * em := mul_nonneg hm_pos.le hem.1
    constructor <;> nlinarith [hg_bds.1, hg_bds.2]

private lemma stieltjesRemainderPhi_deriv_k1_nonneg {aInf : ℝ}
    (ha_err : ∀ k : ℕ, 5 ≤ k →
      0 ≤ stieltjesSeq k - aInf ∧
        stieltjesSeq k - aInf ≤ (Real.log (k : ℝ) - 1) / (2 * (k : ℝ) ^ 2))
    (hB_lo : (-545 / 1000 : ℝ) ≤ aInf - 2 * Real.eulerMascheroniConstant ^ 2)
    {k : ℕ} (hk1 : 1 ≤ k) :
    0 ≤ (2 * (harmonic k : ℝ) * Real.log ((k : ℝ) + 1) - 2 * logHarmonicSum k -
        Real.log ((k : ℝ) + 1) ^ 2 - 2 * Real.eulerMascheroniConstant * (harmonic k : ℝ)) +
      2 * ((harmonic k : ℝ) - Real.log ((k : ℝ) + 1)) := by
  set γ := Real.eulerMascheroniConstant
  set B := aInf - 2 * γ ^ 2
  have hg_bds := eulerMascheroniConstant_tight_bounds
  rcases lt_or_ge k 4 with hk4 | hk4
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have hl2 := log_two_bounds
    have hl3 := log_three_bounds
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hL1 : logHarmonicSum 1 = 0 := by simp [logHarmonicSum]
    have hL2 : logHarmonicSum 2 = Real.log 2 / 2 := by rw [logHarmonicSum_succ 1, hL1]; norm_num
    have hL3 : logHarmonicSum 3 = Real.log 2 / 2 + Real.log 3 / 3 := by
      rw [logHarmonicSum_succ 2, hL2]; norm_num
    rcases hk_cases with rfl | rfl | rfl
    · have hh : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
      rw [hh, hL1]
      norm_num
      nlinarith [hg_bds.1, hg_bds.2]
    · have hh : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic, Finset.sum_range_succ]
      rw [hh, hL2]
      norm_num
      nlinarith [hg_bds.1, hg_bds.2]
    · have hh : (harmonic 3 : ℝ) = 11 / 6 := by norm_num [harmonic, Finset.sum_range_succ]
      rw [hh, hL3]
      norm_num [hl4]
      nlinarith [hg_bds.1, hg_bds.2]
  · set m := k + 1
    have hm5 : 5 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hmR : ((m : ℕ) : ℝ) = (k : ℝ) + 1 := by dsimp only [m]; push_cast; ring
    set rm := (harmonic m : ℝ) - Real.log (m : ℝ) - γ
    set em := stieltjesSeq m - aInf
    have hHk : (harmonic k : ℝ) = Real.log (m : ℝ) + γ + rm - 1 / (m : ℝ) := by
      have hsucc : (harmonic m : ℝ) = (harmonic k : ℝ) + 1 / (m : ℝ) := by
        dsimp only [m]
        rw [harmonic_succ]
        push_cast
        ring
      dsimp only [rm]
      linarith
    have hLk : 2 * logHarmonicSum k =
        Real.log (m : ℝ) ^ 2 - Real.log (m : ℝ) / (m : ℝ) - aInf - em := by
      have hLsucc := logHarmonicSum_succ k
      change logHarmonicSum m = logHarmonicSum k + Real.log (m : ℝ) / (m : ℝ) at hLsucc
      dsimp only [em, stieltjesSeq]
      linarith
    have hφ'_eq :
        (2 * (harmonic k : ℝ) * Real.log ((k : ℝ) + 1) - 2 * logHarmonicSum k -
          Real.log ((k : ℝ) + 1) ^ 2 - 2 * γ * (harmonic k : ℝ)) +
          2 * ((harmonic k : ℝ) - Real.log ((k : ℝ) + 1)) =
        B + 2 * γ + (2 * rm - 1 / (m : ℝ)) * Real.log (m : ℝ) + em +
          2 * (1 - γ) * rm - (2 - 2 * γ) / (m : ℝ) := by
      dsimp only [B]
      rw [← hmR, hHk, hLk]
      field_simp [hm_pos.ne']
      ring
    rw [hφ'_eq]
    have hrm := harmonic_sub_log_sub_gamma_tight hm1
    have hem := ha_err m hm5
    have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hlog_lin := log_le_linear_five hm5
    have hlog_term : (-3 / 100 : ℝ) ≤ (2 * rm - 1 / (m : ℝ)) * Real.log (m : ℝ) := by
      have hsub : -1 / ((m : ℝ) * (2 * (m : ℝ) + 1)) ≤ 2 * rm - 1 / (m : ℝ) := by
        have hd : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        have h1 : 2 * (1 / (2 * (m : ℝ) + 1)) - 1 / (m : ℝ) =
            -1 / ((m : ℝ) * (2 * (m : ℝ) + 1)) := by
          field_simp [hm_pos.ne', hd]
          ring
        linarith [hrm.1]
      have hdiv : Real.log (m : ℝ) / ((m : ℝ) * (2 * (m : ℝ) + 1)) ≤ 3 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc (-3 / 100 : ℝ) ≤ -(Real.log (m : ℝ) / ((m : ℝ) * (2 * (m : ℝ) + 1))) := by linarith
        _ = (-1 / ((m : ℝ) * (2 * (m : ℝ) + 1))) * Real.log (m : ℝ) := by ring
        _ ≤ (2 * rm - 1 / (m : ℝ)) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right hsub hlog_nn
    have hrm_pos : 0 < rm := lt_of_lt_of_le (by positivity) hrm.1
    have hrm_nn : 0 ≤ 2 * (1 - γ) * rm :=
      mul_nonneg (by linarith [hg_bds.2]) hrm_pos.le
    have htail_le : (2 - 2 * γ) / (m : ℝ) ≤ 2 / 10 := by
      rw [div_le_iff₀ hm_pos]
      linarith [hg_bds.1]
    linarith [hB_lo, hg_bds.1, hem.1]

private lemma abs_stieltjesRemainderPhi_le {aInf : ℝ}
    (ha_err : ∀ k : ℕ, 5 ≤ k →
      0 ≤ stieltjesSeq k - aInf ∧
        stieltjesSeq k - aInf ≤ (Real.log (k : ℝ) - 1) / (2 * (k : ℝ) ^ 2))
    (hB_lo : (-545 / 1000 : ℝ) ≤ aInf - 2 * Real.eulerMascheroniConstant ^ 2)
    (hB_hi : aInf - 2 * Real.eulerMascheroniConstant ^ 2 ≤ -505 / 1000)
    {y : ℝ} (hy : 1 ≤ y) :
    |stieltjesRemainderPhi (aInf - 2 * Real.eulerMascheroniConstant ^ 2) ⌊y⌋₊ y| ≤ 4 / 5 := by
  set γ := Real.eulerMascheroniConstant
  set B := aInf - 2 * γ ^ 2
  have hg_bds := eulerMascheroniConstant_tight_bounds
  set k := ⌊y⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hy)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_le : (k : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (k : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one y
  set φ' : ℝ → ℝ := fun t ↦
    (2 * (harmonic k : ℝ) * Real.log t - 2 * logHarmonicSum k - Real.log t ^ 2 -
      2 * γ * (harmonic k : ℝ)) + 2 * ((harmonic k : ℝ) - Real.log t)
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt (stieltjesRemainderPhi B k) (φ' t) t := by
    intro t ht_pos
    have hd_log := Real.hasDerivAt_log ht_pos.ne'
    have hd_in := (((hd_log.const_mul (2 * (harmonic k : ℝ))).sub_const
      (2 * logHarmonicSum k)).sub (hd_log.pow 2)).sub_const (2 * γ * (harmonic k : ℝ))
    exact ((((hasDerivAt_id' t).mul hd_in).sub_const (B * (k : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [φ', Pi.sub_apply, Pi.pow_apply]; field_simp [ht_pos.ne']; ring)
  have hφ'_anti : AntitoneOn φ' (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · have hlog_c : ContinuousOn Real.log (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        Real.continuousOn_log.mono fun t ht ↦ by
          rw [Set.mem_Icc] at ht
          exact (by linarith [ht.1] : t ≠ 0)
      exact (((continuousOn_const.mul hlog_c).sub continuousOn_const).sub
        (hlog_c.pow 2)).sub continuousOn_const |>.add (continuousOn_const.mul
          (continuousOn_const.sub hlog_c))
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hd_log := Real.differentiableAt_log ht_pos.ne'
      exact (((((hd_log.const_mul _).sub_const _).sub (hd_log.pow 2)).sub_const _).add
        ((differentiableAt_const _).sub hd_log |>.const_mul 2)).differentiableWithinAt
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hd_log := Real.hasDerivAt_log ht_pos.ne'
      have hd : HasDerivAt φ' (2 * ((harmonic k : ℝ) - Real.log t - 1) / t) t := by
        have hd1 := (((hd_log.const_mul (2 * (harmonic k : ℝ))).sub_const
          (2 * logHarmonicSum k)).sub (hd_log.pow 2)).sub_const (2 * γ * (harmonic k : ℝ))
        have hd2 := ((hasDerivAt_const t (harmonic k : ℝ)).sub hd_log).const_mul 2
        exact ((hd1.add hd2).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by field_simp [ht_pos.ne']; norm_num; ring)
      rw [hd.deriv]
      have hH1 : (harmonic k : ℝ) - Real.log (k : ℝ) ≤ 1 := by
        rcases eq_or_lt_of_le hk1 with hkeq | hk2
        · rw [← hkeq]
          have hh1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
          rw [hh1, Nat.cast_one, Real.log_one]
          linarith
        · have hb := (harmonic_sub_log_sub_gamma_tight hk1).2
          have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have h2k : 1 / (2 * (k : ℝ)) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith [hg_bds.2]
      have hlog_ge : Real.log (k : ℝ) ≤ Real.log t := Real.log_le_log hk_pos ht.1.le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le
  have hφ'_k1_nn : 0 ≤ φ' ((k : ℝ) + 1) :=
    stieltjesRemainderPhi_deriv_k1_nonneg ha_err hB_lo hk1
  have hφ_mono : MonotoneOn (stieltjesRemainderPhi B k) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · have hlog_c : ContinuousOn Real.log (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        Real.continuousOn_log.mono fun t ht ↦ by
          rw [Set.mem_Icc] at ht
          exact (by linarith [ht.1] : t ≠ 0)
      exact (continuousOn_id.mul ((((continuousOn_const.mul hlog_c).sub
        continuousOn_const).sub (hlog_c.pow 2)).sub continuousOn_const)).sub continuousOn_const
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      exact (hφ_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      rw [(hφ_deriv t (by linarith [ht.1])).deriv]
      have ht_mem : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨ht.1.le, ht.2.le⟩
      have hk1_mem : (k : ℝ) + 1 ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, le_rfl⟩
      exact hφ'_k1_nn.trans (hφ'_anti ht_mem hk1_mem ht.2.le)
  have hy_mem : y ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨hk_le, hy_lt.le⟩
  have hk_mem : (k : ℝ) ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have hk1_mem : (k : ℝ) + 1 ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, le_rfl⟩
  have hlo : (-4 / 5 : ℝ) ≤ stieltjesRemainderPhi B k y :=
    (stieltjesRemainderPhi_diag_bounds ha_err hB_lo hB_hi hk1).1.trans (hφ_mono hk_mem hy_mem hk_le)
  have hφ_k1 :
      stieltjesRemainderPhi B k ((k : ℝ) + 1) =
        B + 2 * γ + stieltjesRemainderPhi B (k + 1) ((k + 1 : ℕ) : ℝ) := by
    have hk1R : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hsucc : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      ring
    have hLsucc := logHarmonicSum_succ k
    simp only [stieltjesRemainderPhi, hsucc, hLsucc, hk1R]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1_ne]
    ring
  have hhi : stieltjesRemainderPhi B k y ≤ 4 / 5 := by
    have h1 := hφ_mono hy_mem hk1_mem hy_lt.le
    have h2 := (stieltjesRemainderPhi_diag_bounds ha_err hB_lo hB_hi (m := k + 1) (by omega)).2
    linarith [hφ_k1, hB_hi, hg_bds.2]
  exact abs_le.mpr ⟨by linarith, hhi⟩

/-! ### 3. Möbius floor-sum helper and explicit upper bounds -/

private lemma sum_moebius_sum_floor_div {X : ℝ} (hX : 1 ≤ X) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) * (∑ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊, w (n * j)) =
      w 1 := by
  set N := ⌊X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun n ↦ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊)
    (f := fun p ↦ (μ p.1 : ℝ) * w (p.1 * p.2))]
  have hbij :
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊),
          (μ p.1 : ℝ) * w (p.1 * p.2) =
        ∑ q ∈ (Finset.Icc 1 N).sigma (fun m ↦ m.divisors), (μ q.2 : ℝ) * w q.1 := by
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) (fun q _ ↦ ⟨q.2, q.1 / q.2⟩)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp.1.1
      have hj_fl : (p.2 : ℝ) ≤ (⌊X / (p.1 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hp.2.2
      have hj_le : (p.2 : ℝ) ≤ X / (p.1 : ℝ) :=
        hj_fl.trans (Nat.floor_le (div_pos (by linarith) hn_pos).le)
      have hmul_le : p.1 * p.2 ≤ N := by
        refine Nat.le_floor ?_
        calc ((p.1 * p.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by push_cast; ring
          _ ≤ (p.1 : ℝ) * (X / (p.1 : ℝ)) := by gcongr
          _ = X := mul_div_cancel₀ X hn_pos.ne'
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1 hp.2.1
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, Nat.one_le_iff_ne_zero.mp hmul_pos⟩⟩
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
      have hd1 : 1 ≤ q.2 := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
      have hd_le : q.2 ≤ N := (Nat.le_of_dvd hq.1.1 hq.2.1).trans hq.1.2
      have hdiv1 : 1 ≤ q.1 / q.2 := Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2.1) hd1
      have hd_pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hd1
      have hdiv_le : q.1 / q.2 ≤ ⌊X / (q.2 : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀' hd_pos]
        have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hq.2.1
        have hq1_fl : (q.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq.1.2
        calc (q.2 : ℝ) * ((q.1 / q.2 : ℕ) : ℝ) = (q.1 : ℝ) := by exact_mod_cast hmul
          _ ≤ (N : ℝ) := hq1_fl
          _ ≤ X := Nat.floor_le (by linarith)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le⟩,
        Finset.mem_Icc.mpr ⟨hdiv1, hdiv_le⟩⟩
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
    · intro q hq
      rw [Finset.mem_sigma, Nat.mem_divisors] at hq
      exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) HEq.rfl
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ m ∈ Finset.Icc 1 N,
      ∑ d ∈ m.divisors, (μ d : ℝ) * w m = if m = 1 then w 1 else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmu_sum : ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
      have h1 : ∑ d ∈ m.divisors, (μ d : ℝ) =
          ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m := by
        rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal fun a b ↦
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hq_ne : m / d ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors hd))
            (Nat.pos_of_mem_divisors hd)).ne'
        simp [hq_ne]
      rw [h1, mul_comm, ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]
    rw [← Finset.sum_mul, hmu_sum]
    split_ifs with hm_eq
    · subst hm_eq
      ring
    · ring
  rw [Finset.sum_congr rfl hinner]
  simp [Finset.mem_Icc, hN1]

/-- Unweighted second-order Möbius logarithmic sum bound under standard Lean axioms: for every
$X \ge 1$, $\check{m}_1^{(2)}(X, 1) \le 2 \log X$. -/
theorem checkMoebiusSum_two_one_le {X : ℝ} (hX : 1 ≤ X) :
    checkMoebiusSum 1 2 X 1 ≤ 2 * Real.log X := by
  rcases lt_or_ge X 3 with hX3 | hX3
  · set U := Real.log X
    have hU : 0 ≤ U := Real.log_nonneg hX
    have hexpU : Real.exp U = X := Real.exp_log (by linarith)
    rw [← hexpU, checkMoebiusSum_succ_eq_integral 1 le_rfl hU 1]
    have hcont := continuousOn_checkMoebiusSum_exp 1 le_rfl hU 1
    have hle1 : ∀ v ∈ Set.Icc (0 : ℝ) U, checkMoebiusSum 1 1 (Real.exp v) 1 ≤ 1 := by
      intro v hv
      have ht1 : 1 ≤ Real.exp v := Real.one_le_exp hv.1
      have ht3 : Real.exp v < 3 := by
        calc Real.exp v ≤ Real.exp U := Real.exp_le_exp.mpr hv.2
          _ = X := hexpU
          _ < 3 := hX3
      rcases lt_or_ge (Real.exp v) 2 with ht2 | ht2
      · rw [checkMoebiusSum_one_of_one_le_lt_two 1 1 ht1 ht2 1, pow_one]
        have hlt : Real.log (Real.exp v) ≤ Real.log 2 :=
          Real.log_le_log (Real.exp_pos v) ht2.le
        linarith [log_two_bounds.2]
      · have hfl : ⌊Real.exp v⌋₊ = 2 :=
          Nat.floor_eq_iff (by positivity) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hI2 : (Finset.Icc 1 2).filter (Nat.Coprime · 1) = {1, 2} := by decide
        rw [checkMoebiusSum_apply, hfl, hI2, Finset.sum_pair (by decide)]
        have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
        have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
        simp only [hmu1, hmu2, Real.rpow_one, pow_one, Nat.cast_one, div_one, Int.cast_one,
          Int.cast_neg]
        rw [Real.log_div (Real.exp_pos v).ne' (by norm_num)]
        have hlog_v : Real.log (Real.exp v) ≤ Real.log 3 :=
          Real.log_le_log (Real.exp_pos v) ht3.le
        linarith [log_two_bounds.2, log_three_bounds.2]
    have hint_le :
        (∫ v in (0 : ℝ)..U, checkMoebiusSum 1 1 (Real.exp v) 1) ≤ ∫ _ in (0 : ℝ)..U, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hU hcont.intervalIntegrable intervalIntegrable_const hle1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_le
    norm_num
    linarith
  · obtain ⟨aInf, ha_lo, ha_hi, ha_err⟩ := exists_stieltjesLimit
    set γ := Real.eulerMascheroniConstant
    set B := aInf - 2 * γ ^ 2
    have hg_bds := eulerMascheroniConstant_tight_bounds
    have hB_lo : (-545 / 1000 : ℝ) ≤ B := by dsimp only [B]; nlinarith [hg_bds.1, hg_bds.2]
    have hB_hi : B ≤ -505 / 1000 := by dsimp only [B]; nlinarith [hg_bds.1, hg_bds.2]
    have hfloor_id := sum_moebius_sum_floor_div hX (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      at hfloor_id
    have hharm_sum : ∀ k : ℕ,
        (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) = (harmonic k : ℝ) := by
      intro k
      rw [harmonic, Rat.cast_sum]
      refine Finset.sum_bij' (fun j _ ↦ j - 1) (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro i hi
        rw [Finset.mem_range] at hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        omega
      · intro i _
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub]
        push_cast
        ring
    have hharm_id := sum_moebius_sum_floor_div hX (fun m ↦ (1 : ℝ) / (m : ℝ))
    have hharm_simp : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (μ n : ℝ) * (∑ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊, (1 : ℝ) / ((n * j : ℕ) : ℝ)) =
          (μ n : ℝ) / (n : ℝ) * (harmonic ⌊X / (n : ℝ)⌋₊ : ℝ) := by
      intro n _
      have hrew : ∀ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊,
          (1 : ℝ) / ((n * j : ℕ) : ℝ) = (1 / (n : ℝ)) * ((1 : ℝ) / (j : ℝ)) := by
        intro j _
        push_cast
        ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hharm_sum]
      ring
    rw [Finset.sum_congr rfl hharm_simp] at hharm_id
    simp only [Nat.cast_one, div_one] at hharm_id
    have hS2_id := sum_moebius_sum_floor_div hX (fun m ↦ 2 * Real.log (X / (m : ℝ)) / (m : ℝ))
    have hS2_simp : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (μ n : ℝ) * (∑ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊,
            2 * Real.log (X / ((n * j : ℕ) : ℝ)) / ((n * j : ℕ) : ℝ)) =
          (μ n : ℝ) / (n : ℝ) *
            (2 * (harmonic ⌊X / (n : ℝ)⌋₊ : ℝ) * Real.log (X / (n : ℝ)) -
              2 * logHarmonicSum ⌊X / (n : ℝ)⌋₊) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hX_pos : 0 < X := by linarith
      have hrew : ∀ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊,
          2 * Real.log (X / ((n * j : ℕ) : ℝ)) / ((n * j : ℕ) : ℝ) =
            (1 / (n : ℝ)) * (2 * Real.log (X / (n : ℝ)) * ((1 : ℝ) / (j : ℝ))) -
              (1 / (n : ℝ)) * (2 * (Real.log (j : ℝ) / (j : ℝ))) := by
        intro j hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hdiv : X / ((n * j : ℕ) : ℝ) = (X / (n : ℝ)) / (j : ℝ) := by
          rw [Nat.cast_mul, div_div]
        rw [hdiv, Real.log_div (div_pos hX_pos hn_pos).ne' hj_pos.ne', Nat.cast_mul]
        field_simp [hn_pos.ne', hj_pos.ne']
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hharm_sum]
      simp only [logHarmonicSum]
      ring
    rw [Finset.sum_congr rfl hS2_simp] at hS2_id
    simp only [Nat.cast_one, div_one] at hS2_id
    have hcm_eq : checkMoebiusSum 1 2 X 1 =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / (n : ℝ) * Real.log (X / (n : ℝ)) ^ 2 := by
      rw [checkMoebiusSum_apply]
      have hfilt : (Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · 1) = Finset.Icc 1 ⌊X⌋₊ := by
        ext n
        simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Real.rpow_one]
    have hdiff :
        2 * Real.log X - checkMoebiusSum 1 2 X 1 - 2 * γ - B / X =
          (1 / X) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            (μ n : ℝ) * stieltjesRemainderPhi B ⌊X / (n : ℝ)⌋₊ (X / (n : ℝ)) := by
      have hX_ne : X ≠ 0 := by linarith
      have hlhs_rew :
          2 * Real.log X - checkMoebiusSum 1 2 X 1 - 2 * γ - B / X =
            (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / (n : ℝ) *
              (2 * (harmonic ⌊X / (n : ℝ)⌋₊ : ℝ) * Real.log (X / (n : ℝ)) -
                2 * logHarmonicSum ⌊X / (n : ℝ)⌋₊)) -
            (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / (n : ℝ) * Real.log (X / (n : ℝ)) ^ 2) -
            (2 * γ) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              (μ n : ℝ) / (n : ℝ) * (harmonic ⌊X / (n : ℝ)⌋₊ : ℝ)) -
            (B / X) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) * (⌊X / (n : ℝ)⌋₊ : ℝ)) := by
        rw [hS2_id, hcm_eq, hharm_id, hfloor_id, mul_one, mul_one]
      rw [hlhs_rew, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_ne : (n : ℝ) ≠ 0 := by
        exact_mod_cast (by linarith [(Finset.mem_Icc.mp hn).1] : n ≠ 0)
      simp only [stieltjesRemainderPhi, γ]
      field_simp [hX_ne, hn_ne]
    have habs_le :
        |∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            (μ n : ℝ) * stieltjesRemainderPhi B ⌊X / (n : ℝ)⌋₊ (X / (n : ℝ))| ≤
          (⌊X⌋₊ : ℝ) * (4 / 5) := by
      calc |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, _|
          ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              |(μ n : ℝ) * stieltjesRemainderPhi B ⌊X / (n : ℝ)⌋₊ (X / (n : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊X⌋₊, (4 / 5 : ℝ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_Icc] at hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
            have hn_fl : (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hn.2
            have hnX : (n : ℝ) ≤ X := hn_fl.trans (Nat.floor_le (by linarith))
            have hy1 : 1 ≤ X / (n : ℝ) := (one_le_div hn_pos).mpr hnX
            have hmu_abs : |(μ n : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            rw [abs_mul]
            calc |(μ n : ℝ)| * |stieltjesRemainderPhi B ⌊X / (n : ℝ)⌋₊ (X / (n : ℝ))|
                ≤ 1 * (4 / 5) :=
                  mul_le_mul hmu_abs
                    (abs_stieltjesRemainderPhi_le ha_err hB_lo hB_hi hy1)
                    (abs_nonneg _) zero_le_one
              _ = 4 / 5 := one_mul _
        _ = (⌊X⌋₊ : ℝ) * (4 / 5) := by simp [Nat.card_Icc]
    have hsum_ge :
        -(⌊X⌋₊ : ℝ) * (4 / 5) ≤
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            (μ n : ℝ) * stieltjesRemainderPhi B ⌊X / (n : ℝ)⌋₊ (X / (n : ℝ)) := by
      linarith [(abs_le.mp habs_le).1]
    have herr_lb :
        -(4 / 5 : ℝ) ≤ 2 * Real.log X - checkMoebiusSum 1 2 X 1 - 2 * γ - B / X := by
      rw [hdiff]
      have hX_pos : 0 < X := by linarith
      have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
      calc -(4 / 5 : ℝ) = (1 / X) * (-X * (4 / 5)) := by field_simp [hX_pos.ne']
        _ ≤ (1 / X) * (-(⌊X⌋₊ : ℝ) * (4 / 5)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (1 / X) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, _ :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hBX_ge : (-545 / 3000 : ℝ) ≤ B / X := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hB_lo]
    linarith [hg_bds.1]

/-- Explicit upper bound for `checkMoebiusSum` of order $k \ge 2$ under standard Lean axioms: for
all $q \ge 1$, $k \ge 2$, $X \ge 1$, and $\sigma \ge 1$,
$\check{m}_q^{(k)}(X, \sigma) \le
  \frac{q}{\varphi(q)} \bigl(k + (\sigma - 1)\log X\bigr) (\log X)^{k - 1}$. -/
theorem checkMoebiusSum_le_of_two_le {q k : ℕ} {X σ : ℝ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (hσ : 1 ≤ σ) :
    checkMoebiusSum q k X σ ≤
      ((q : ℝ) / (q.totient : ℝ)) * ((k : ℝ) + (σ - 1) * Real.log X) * (Real.log X) ^ (k - 1) := by
  have h1_two_sigma : ∀ Y : ℝ, 1 ≤ Y →
      checkMoebiusSum 1 2 Y σ ≤ (2 + (σ - 1) * Real.log Y) * Real.log Y := by
    intro Y hY
    set U := Real.log Y
    have hU : 0 ≤ U := Real.log_nonneg hY
    have hexpU : Real.exp U = Y := Real.exp_log (by linarith)
    set ε := σ - 1
    have hε : 0 ≤ ε := by linarith
    have hσ_eq : σ = 1 + ε := by dsimp only [ε]; ring
    rw [← hexpU, hσ_eq, checkMoebiusSum_two_one_add_eq 1 hU ε]
    set w : ℝ → ℝ := fun v ↦ ε * Real.exp (-ε * v) * (6 + 6 * ε * (U - v) + ε ^ 2 * (U - v) ^ 2)
    have hw_cont : Continuous w := by fun_prop
    have hg_cont := continuousOn_checkMoebiusSum_exp 1 (k := 2) (by norm_num) hU 1
    have hint_le :
        (∫ v in (0 : ℝ)..U, w v * checkMoebiusSum 1 2 (Real.exp v) 1) ≤
          ∫ v in (0 : ℝ)..U, w v * (2 * v) := by
      refine intervalIntegral.integral_mono_on hU
        ((hw_cont.continuousOn.mul hg_cont).intervalIntegrable)
        ((hw_cont.mul (continuous_const.mul continuous_id) :
          Continuous fun v ↦ w v * (2 * v)).intervalIntegrable 0 U) fun v hv ↦ ?_
      have hw_nn : 0 ≤ w v := by
        dsimp only [w]
        have hUv : 0 ≤ U - v := by linarith [hv.2]
        positivity
      have h2 := checkMoebiusSum_two_one_le (Real.one_le_exp hv.1)
      rw [Real.log_exp] at h2
      exact mul_le_mul_of_nonneg_left h2 hw_nn
    have hw_eval :
        (∫ v in (0 : ℝ)..U, w v * (2 * v)) =
          2 * ((2 + ε * U) * U - 2 * U * Real.exp (-ε * U)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v ↦ -2 * Real.exp (-ε * v) *
          (v * (2 + 4 * ε * (U - v) + ε ^ 2 * (U - v) ^ 2) + (2 * (U - v) + ε * (U - v) ^ 2)))
        (f' := fun v ↦ w v * (2 * v))
        ?_ ((hw_cont.mul (continuous_const.mul continuous_id) :
          Continuous fun v ↦ w v * (2 * v)).intervalIntegrable 0 U)]
      · simp only [sub_self, mul_zero, add_zero, sub_zero, Real.exp_zero]
        ring
      · intro v _
        have hexp_d : HasDerivAt (fun x ↦ Real.exp (-ε * x)) (-ε * Real.exp (-ε * v)) v :=
          (((hasDerivAt_id' v).const_mul (-ε)).exp).congr_deriv (by ring)
        have hU_v : HasDerivAt (fun x ↦ U - x) (-1) v :=
          ((hasDerivAt_const v U).sub (hasDerivAt_id' v)).congr_deriv (by ring)
        have hp1 := (((hasDerivAt_const v 2).add (hU_v.const_mul (4 * ε))).add
          ((hU_v.pow 2).const_mul (ε ^ 2)))
        have hp2 := (hU_v.const_mul 2).add ((hU_v.pow 2).const_mul ε)
        have hpoly := ((hasDerivAt_id' v).mul hp1).add hp2
        exact (((hexp_d.const_mul (-2)).mul hpoly).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp only [w, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, neg_mul]; ring)
    have htop := checkMoebiusSum_two_one_le (Real.one_le_exp hU)
    rw [Real.log_exp] at htop
    have hexp_mul :
        Real.exp (-ε * U) * checkMoebiusSum 1 2 (Real.exp U) 1 ≤
          Real.exp (-ε * U) * (2 * U) :=
      mul_le_mul_of_nonneg_left htop (Real.exp_nonneg _)
    linarith [hw_eval, hint_le, hexp_mul]
  have h1_k : ∀ m : ℕ, 2 ≤ m → ∀ Y : ℝ, 1 ≤ Y →
      checkMoebiusSum 1 m Y σ ≤ ((m : ℝ) + (σ - 1) * Real.log Y) * (Real.log Y) ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
      · intro Y hY
        simpa using h1_two_sigma Y hY
      · intro Y hY
        set U := Real.log Y
        have hU : 0 ≤ U := Real.log_nonneg hY
        have hexpU : Real.exp U = Y := Real.exp_log (by linarith)
        have hm1 : 1 ≤ m := by omega
        rw [← hexpU, checkMoebiusSum_succ_eq_integral 1 hm1 hU σ]
        have hg_cont := continuousOn_checkMoebiusSum_exp 1 hm1 hU σ
        have hint_le :
            (∫ v in (0 : ℝ)..U, checkMoebiusSum 1 m (Real.exp v) σ) ≤
              ∫ v in (0 : ℝ)..U, ((m : ℝ) + (σ - 1) * v) * v ^ (m - 1) := by
          refine intervalIntegral.integral_mono_on hU hg_cont.intervalIntegrable
            ((by fun_prop : Continuous (fun v : ℝ ↦
              ((m : ℝ) + (σ - 1) * v) * v ^ (m - 1))).intervalIntegrable 0 U) fun v hv ↦ ?_
          simpa [Real.log_exp] using ih hm2 (Real.exp v) (Real.one_le_exp hv.1)
        have hpoly_eval :
            (∫ v in (0 : ℝ)..U, ((m : ℝ) + (σ - 1) * v) * v ^ (m - 1)) =
              U ^ m + (σ - 1) * U ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun v ↦ v ^ m + (σ - 1) * v ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) ?_
            ((by fun_prop : Continuous (fun v : ℝ ↦
              ((m : ℝ) + (σ - 1) * v) * v ^ (m - 1))).intervalIntegrable 0 U)]
          · have hm0 : m ≠ 0 := by omega
            simp [zero_pow hm0]
          · intro v _
            have hd1 := (hasDerivAt_id' v).pow m
            have hd2 := (((hasDerivAt_id' v).pow (m + 1)).const_mul (σ - 1)).div_const
              ((m + 1 : ℕ) : ℝ)
            have hm_sub : m - 1 + 1 = m := by omega
            have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hvm : v ^ m = v * v ^ (m - 1) := by
              conv_lhs => rw [← hm_sub, pow_succ']
            exact ((hd1.add hd2).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
              (by simp only [Nat.add_sub_cancel]; field_simp [hm1_ne]; rw [hvm]; ring)
        have hmul_le := mul_le_mul_of_nonneg_left hint_le (by positivity :
          (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        rw [hpoly_eval] at hmul_le
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hrhs :
            ((m + 1 : ℕ) : ℝ) * (U ^ m + (σ - 1) * U ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
              (((m + 1 : ℕ) : ℝ) + (σ - 1) * U) * U ^ m := by
          field_simp [hm1_ne]
          ring
        rw [hrhs] at hmul_le
        exact hmul_le
  have hmod := checkMoebiusSum_le_totient_mul_of_one (k := k) hσ
    (g := fun Y ↦ ((k : ℝ) + (σ - 1) * Real.log Y) * (Real.log Y) ^ (k - 1))
    (fun Y hY ↦ by
      have hl : 0 ≤ Real.log Y := Real.log_nonneg hY
      have hε : 0 ≤ σ - 1 := by linarith
      positivity)
    (fun {Y Z} hY hYZ ↦ by
      have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
      have hlZ : 0 ≤ Real.log Z := Real.log_nonneg (hY.trans hYZ)
      have hlYZ : Real.log Y ≤ Real.log Z := Real.log_le_log (by linarith) hYZ
      have hε : 0 ≤ σ - 1 := by linarith
      exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ hlY hlYZ _)
        (pow_nonneg hlY _) (by positivity))
    (h1_k k hk) hq hX
  linarith

/-- Reduction of the general first-order upper bound to an unweighted $(q = 1, \sigma = 1)$
bound: if $\check{m}_1^{(1)}(Y, 1) \le C$ for all $Y \ge 1$ with $C \ge 0$, then
$\check{m}_q^{(1)}(X, \sigma) \le C \frac{q}{\varphi(q)} (1 + (\sigma - 1)\log X)$ for all
$q \ge 1$, $X \ge 1$, and $\sigma \ge 1$. -/
theorem checkMoebiusSum_one_le_of_unweighted {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ Y : ℝ, 1 ≤ Y → checkMoebiusSum 1 1 Y 1 ≤ C)
    {q : ℕ} {X σ : ℝ} (hq : 1 ≤ q) (hX : 1 ≤ X) (hσ : 1 ≤ σ) :
    checkMoebiusSum q 1 X σ ≤
      C * ((q : ℝ) / (q.totient : ℝ)) * (1 + (σ - 1) * Real.log X) := by
  have h1_sigma : ∀ Y : ℝ, 1 ≤ Y →
      checkMoebiusSum 1 1 Y σ ≤ C * (1 + (σ - 1) * Real.log Y) := by
    intro Y hY
    set U := Real.log Y
    have hU : 0 ≤ U := Real.log_nonneg hY
    have hexpU : Real.exp U = Y := Real.exp_log (by linarith)
    set ε := σ - 1
    have hε : 0 ≤ ε := by linarith
    have hσ_eq : σ = 1 + ε := by dsimp only [ε]; ring
    rw [← hexpU, hσ_eq, checkMoebiusSum_one_add_eq 1 hU ε]
    set w : ℝ → ℝ := fun v ↦ ε * Real.exp (-ε * v) * (2 + ε * (U - v))
    have hw_cont : Continuous w := by fun_prop
    have hg_cont := continuousOn_checkMoebiusSum_exp 1 le_rfl hU 1
    have hint_le :
        (∫ v in (0 : ℝ)..U, w v * checkMoebiusSum 1 1 (Real.exp v) 1) ≤
          ∫ v in (0 : ℝ)..U, w v * C := by
      refine intervalIntegral.integral_mono_on hU
        ((hw_cont.continuousOn.mul hg_cont).intervalIntegrable)
        ((hw_cont.mul continuous_const : Continuous fun v ↦ w v * C).intervalIntegrable 0 U)
        fun v hv ↦ ?_
      have hw_nn : 0 ≤ w v := by
        dsimp only [w]
        have hUv : 0 ≤ U - v := by linarith [hv.2]
        positivity
      exact mul_le_mul_of_nonneg_left (hC (Real.exp v) (Real.one_le_exp hv.1)) hw_nn
    have hw_eval :
        (∫ v in (0 : ℝ)..U, w v * C) = C * (1 + ε * U - Real.exp (-ε * U)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v ↦ -C * Real.exp (-ε * v) * (1 + ε * (U - v)))
        (f' := fun v ↦ w v * C) ?_
        ((hw_cont.mul continuous_const : Continuous fun v ↦ w v * C).intervalIntegrable 0 U)]
      · simp only [sub_self, mul_zero, add_zero, sub_zero, Real.exp_zero]
        ring
      · intro v _
        have hexp_d : HasDerivAt (fun x ↦ Real.exp (-ε * x)) (-ε * Real.exp (-ε * v)) v :=
          (((hasDerivAt_id' v).const_mul (-ε)).exp).congr_deriv (by ring)
        have hlin_d := (hasDerivAt_const v 1).add
          (((hasDerivAt_const v U).sub (hasDerivAt_id' v)).const_mul ε)
        exact (((hexp_d.const_mul (-C)).mul hlin_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp only [w, Pi.add_apply, Pi.sub_apply, neg_mul]; ring)
    have hexp_mul :
        Real.exp (-ε * U) * checkMoebiusSum 1 1 (Real.exp U) 1 ≤ Real.exp (-ε * U) * C :=
      mul_le_mul_of_nonneg_left (hC (Real.exp U) (Real.one_le_exp hU)) (Real.exp_nonneg _)
    linarith [hw_eval, hint_le, hexp_mul]
  have hmod := checkMoebiusSum_le_totient_mul_of_one (k := 1) hσ
    (g := fun Y ↦ C * (1 + (σ - 1) * Real.log Y))
    (fun Y hY ↦ by
      have hl : 0 ≤ Real.log Y := Real.log_nonneg hY
      have hε : 0 ≤ σ - 1 := by linarith
      positivity)
    (fun {Y Z} hY hYZ ↦ by
      have hlYZ : Real.log Y ≤ Real.log Z := Real.log_le_log (by linarith) hYZ
      have hε : 0 ≤ σ - 1 := by linarith
      exact mul_le_mul_of_nonneg_left (by nlinarith) hC0)
    h1_sigma hq hX
  linarith

/-- Domain-sharpness counterexample: at $q = 1$, $k = 2$, $X = 1 / 2 \in (0, 1)$, and $\sigma = 1$,
$\check{m}_1^{(2)}(1 / 2, 1) = 0$ whereas the upper-bound formula evaluates to $-2\log 2 < 0$. -/
theorem checkMoebiusSum_two_div_two_sharp :
    checkMoebiusSum 1 2 (1 / 2 : ℝ) 1 = 0 ∧
      ((1 : ℝ) / ((1 : ℕ).totient : ℝ)) * ((2 : ℝ) + (1 - 1) * Real.log (1 / 2 : ℝ)) *
          (Real.log (1 / 2 : ℝ)) ^ (2 - 1) <
        checkMoebiusSum 1 2 (1 / 2 : ℝ) 1 := by
  have h0 : checkMoebiusSum 1 2 (1 / 2 : ℝ) 1 = 0 :=
    checkMoebiusSum_eq_zero_of_lt_one 1 2 (by norm_num) 1
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  refine ⟨h0, ?_⟩
  rw [h0, hlog_half]
  norm_num [Nat.totient_one]
  linarith [log_two_bounds.1]

end ArithmeticFunction
