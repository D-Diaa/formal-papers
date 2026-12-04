module

public import PaperLib.NumberTheory.ArithmeticFunction.SquarefreeDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Split Möbius–von Mangoldt Identities and Monotonicity Transfer

This module proves the first- and second-order split Möbius–von Mangoldt identities at an
arbitrary threshold $Y \in [1, x]$ coupling the unweighted Möbius reciprocal and logarithmic sums
$m(x)$ and $\check{m}_1^{(1)}(x, 1)$ to the von Mangoldt remainders $E_1(y)$ and $E_2(c, y)$,
together with the elementary monotonicity transfer lemma bounding $|E_1(y)|$ from a bound on
$|E_2(c, t)|$. All results hold unconditionally under standard Lean axioms.

## Main results

- `PaperLib.ArithmeticFunction.log_mul_moebiusReciprocalSum_eq`: first-order split identity for
  $(\log x)\,m(x)$ at threshold $Y \in [1, x]$.
- `PaperLib.ArithmeticFunction.log_sub_gamma_mul_one_sub_checkMoebiusSum_eq`: second-order split
  identity for $(\log x - \gamma)(1 - \check{m}_1^{(1)}(x, 1))$ at threshold $Y \in [1, x]$.
- `PaperLib.ArithmeticFunction.abs_vonMangoldtErrorOne_le_of_errorTwo`: monotonicity transfer from
  second-order remainder bounds $|E_2(c, t)| \le A + B / \sqrt{t} + C / t$ to first-order bounds
  $|E_1(y)|$.

## References

- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
- M. Balazard, *Elementary remarks on Möbius' function*, Ann. Sci. Math. Québec **36** (2012),
  no. 1, 1–14.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators Interval Topology

namespace PaperLib.ArithmeticFunction

/-! ### 1. Private Dirichlet-Convolution and Integration Helpers -/

private lemma sum_Icc_split {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 b, f n = ∑ n ∈ Finset.Icc 1 a, f n + ∑ n ∈ Finset.Ioc a b, f n := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma posLog_div_of_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Real.posLog (a / b) = Real.log (a / b) :=
  Real.posLog_eq_log
    (by rw [abs_of_nonneg (div_nonneg (by linarith) hb.le)]; exact (one_le_div hb).mpr hba)

private lemma posLog_div_of_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    Real.posLog (a / b) = 0 :=
  (Real.posLog_eq_zero_iff _).mpr
    (by rw [abs_of_nonneg (div_nonneg ha hb.le)]; exact (div_le_one hb).mpr hab)

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = (fun x ↦ ∑ i ∈ s, f i x) := by ext x; exact Finset.sum_apply x s f
  rwa [← heq]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_fun s hs), ih hs]

private lemma natFloor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    ⌊x / (n : ℝ)⌋₊ = ⌊x⌋₊ / n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hn]
    exact Nat.le_floor (by
      exact_mod_cast (le_div_iff₀ hn0).mp (Nat.floor_le (div_nonneg hx hn0.le)))
  · rw [Nat.le_floor_iff (div_nonneg hx hn0.le), le_div_iff₀ hn0]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ n : ((⌊x⌋₊ / n : ℕ) : ℝ) * n ≤ ⌊x⌋₊).trans
      (Nat.floor_le hx)

private lemma sum_Icc_div_mul_conv {x : ℝ} (hx : 0 ≤ x) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, F n j) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ n ∈ k.divisors, F n (k / n) := by
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, F n j) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 (⌊x⌋₊ / n), F n j :=
    Finset.sum_congr rfl fun n hn ↦ by rw [natFloor_div_natCast_eq hx (Finset.mem_Icc.mp hn).1]
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 * p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    have hn1 : 1 ≤ p.1 := hp.1.1; have hj1 : 1 ≤ p.2 := hp.2.1
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
      by linarith [(Nat.le_div_iff_mul_le hn1).mp hp.2.2, Nat.mul_comm p.2 p.1]⟩,
      dvd_mul_right p.1 p.2, by positivity⟩
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    have hq2_pos : 1 ≤ q.2 := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
    exact ⟨⟨hq2_pos, (Nat.le_of_dvd hq.1.1 hq.2.1).trans hq.1.2⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2.1) hq2_pos, Nat.div_le_div_right hq.1.2⟩⟩
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) (heq_of_eq rfl)
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rw [Nat.mul_div_cancel_left p.2 hp.1.1]

private lemma checkMoebiusSum_eq_sum {x : ℝ} {k : ℕ} :
    ArithmeticFunction.checkMoebiusSum 1 k x 1 =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * Real.log (x / (n : ℝ)) ^ k := by
  rw [ArithmeticFunction.checkMoebiusSum_apply,
    show (Finset.Icc 1 ⌊x⌋₊).filter (Nat.Coprime · 1) = Finset.Icc 1 ⌊x⌋₊ by ext n; simp]
  exact Finset.sum_congr rfl fun n _ ↦ by simp

private lemma neg_moebius_pmul_log_eq_moebius_mul_vonMangoldt :
    -((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) =
      (μ : ArithmeticFunction ℝ) * Λ := by
  have hζ_mul : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ) =
      1 := by simp
  have hmul_ζ :
      (-((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log)) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
        ((μ : ArithmeticFunction ℝ) * Λ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    rw [mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [neg_mul, neg_apply, ArithmeticFunction.mul_apply,
        ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        ArithmeticFunction.intCoe_apply]
      rw [← Finset.sum_neg_distrib]
      have hsum_zero :
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (n : ℝ)) = 0 := by
        rw [← Finset.sum_mul]
        have hμζ : (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ)) = if n = 1 then 1 else 0 := by
          have h := congr_arg (fun F : ArithmeticFunction ℤ ↦ (F n : ℝ))
            ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
          have h' : (∑ x ∈ n.divisorsAntidiagonal,
              (μ x.1 : ℝ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 : ℝ)) =
              if n = 1 then 1 else 0 := by
            simpa [Int.cast_sum] using h
          refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans h'
          have hx2 : x.2 ≠ 0 :=
            right_ne_zero_of_mul ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm ▸ hn)
          simp [hx2]
        rw [hμζ]
        split_ifs with hn1
        · subst hn1; simp
        · simp
      have hdiff :
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.2 : ℝ)) =
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (n : ℝ)) -
            ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.1 : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hmul_eq : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx1 : (x.1 : ℝ) ≠ 0 := by
          exact_mod_cast left_ne_zero_of_mul (hmul_eq.symm ▸ hn)
        have hx2 : (x.2 : ℝ) ≠ 0 := by
          exact_mod_cast right_ne_zero_of_mul (hmul_eq.symm ▸ hn)
        have hlog : Real.log (n : ℝ) = Real.log (x.1 : ℝ) + Real.log (x.2 : ℝ) := by
          rw [← hmul_eq, Nat.cast_mul, Real.log_mul hx1 hx2]
        rw [hlog]; ring
      rw [hdiff, hsum_zero, zero_sub]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul
        ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm ▸ hn)
      simp [hx2]
  have := congr_arg (· * (μ : ArithmeticFunction ℝ)) hmul_ζ
  simpa only [mul_assoc, hζ_mul, mul_one] using this

private lemma sum_Icc_moebius_div_mul_vonMangoldtReciprocalSum {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) =
      -(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) * Real.log (k : ℝ) / (k : ℝ)) := by
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (((μ : ArithmeticFunction ℝ) * Λ) k / (k : ℝ)) := by
    have hrew : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊,
          (μ n : ℝ) * Λ d / ((n * d : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [vonMangoldtReciprocalSum_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_mul]; ring
    rw [hrew, sum_Icc_div_mul_conv hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b ↦ ((μ : ArithmeticFunction ℝ) a) * Λ b),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun n hn ↦ by
      simp only [ArithmeticFunction.intCoe_apply]
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hn).1]
  rw [h1, ← neg_moebius_pmul_log_eq_moebius_mul_vonMangoldt, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp [ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply, neg_div]

private lemma sum_Ioc_moebius_div {a b : ℝ} (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (μ n : ℝ) / (n : ℝ)) =
      moebiusReciprocalSum b - moebiusReciprocalSum a := by
  have := sum_Icc_split (Nat.floor_mono hab) (fun n ↦ (μ n : ℝ) / (n : ℝ))
  rw [moebiusReciprocalSum_eq_sum, moebiusReciprocalSum_eq_sum]; linarith

/-! ### 2. First-Order Split Möbius–von Mangoldt Identity -/

/-- First-order split Möbius–von Mangoldt identity at threshold $Y \in [1, x]$. -/
theorem log_mul_moebiusReciprocalSum_eq {x Y : ℝ} (hY : 1 ≤ Y) (hYx : Y ≤ x) :
    Real.log x * moebiusReciprocalSum x =
      -(∑ n ∈ Finset.Icc 1 ⌊x / Y⌋₊,
          (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))) -
        (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ))) +
        (ArithmeticFunction.checkMoebiusSum 1 1 x 1 -
          ArithmeticFunction.checkMoebiusSum 1 1 (x / Y) 1) +
        vonMangoldtErrorOne Y * moebiusReciprocalSum (x / Y) := by
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := by linarith
  have hxy_ge1 : 1 ≤ x / Y := (one_le_div hY0).mpr hYx
  set A : ℕ := ⌊x / Y⌋₊; set B : ℕ := ⌊x⌋₊
  have hfl_le : A ≤ B := Nat.floor_mono (div_le_self hx0.le hY)
  have hfull : (Real.log x - Real.eulerMascheroniConstant) * moebiusReciprocalSum x =
      -(∑ n ∈ Finset.Icc 1 B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))) := by
    have hconv := sum_Icc_moebius_div_mul_vonMangoldtReciprocalSum hx0.le
    have hexp : (∑ n ∈ Finset.Icc 1 B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))) =
        (∑ n ∈ Finset.Icc 1 B, (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) -
          (Real.log x - Real.eulerMascheroniConstant) * moebiusReciprocalSum x +
          ∑ n ∈ Finset.Icc 1 B, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      simp only [vonMangoldtErrorOne_eq, moebiusReciprocalSum_eq_sum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [Real.log_div hx0.ne' hn0.ne']; ring
    linarith
  rw [sum_Icc_split hfl_le] at hfull
  have htail_S : (∑ n ∈ Finset.Ioc A B,
        (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) =
      (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ))) -
        vonMangoldtReciprocalSum Y * moebiusReciprocalSum (x / Y) := by
    have hswap : (∑ n ∈ Finset.Ioc A B,
          (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) =
        ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          Λ d / (d : ℝ) * ∑ n ∈ Finset.Ioc A ⌊x / (d : ℝ)⌋₊, (μ n : ℝ) / (n : ℝ) := by
      have hl : (∑ n ∈ Finset.Ioc A B,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) =
          ∑ n ∈ Finset.Ioc A B,
            ∑ d ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, (μ n : ℝ) / (n : ℝ) * (Λ d / (d : ℝ)) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [vonMangoldtReciprocalSum_eq_sum, Finset.mul_sum]
      have hr : (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
            Λ d / (d : ℝ) * ∑ n ∈ Finset.Ioc A ⌊x / (d : ℝ)⌋₊, (μ n : ℝ) / (n : ℝ)) =
          ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
            ∑ n ∈ Finset.Ioc A ⌊x / (d : ℝ)⌋₊, (μ n : ℝ) / (n : ℝ) * (Λ d / (d : ℝ)) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
      rw [hl, hr, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
        have hn_gt : x / Y < (p.1 : ℝ) := (Nat.floor_lt (div_nonneg hx0.le hY0.le)).mp hp.1.1
        have hn0 : (0 : ℝ) < (p.1 : ℝ) := by linarith [div_pos hx0 hY0]
        have hd0 : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp.2.1
        have hmul : (p.2 : ℝ) * (p.1 : ℝ) ≤ x :=
          (le_div_iff₀ hn0).mp ((Nat.le_floor_iff (div_nonneg hx0.le hn0.le)).mp hp.2.2)
        have hlt_x : x < Y * (p.1 : ℝ) := by rwa [div_lt_iff₀ hY0, mul_comm] at hn_gt
        exact ⟨⟨hp.2.1, Nat.le_floor (by nlinarith)⟩,
          ⟨hp.1.1, (Nat.le_floor_iff (div_nonneg hx0.le hd0.le)).mpr
            ((le_div_iff₀ hd0).mpr (by linarith))⟩⟩
      · intro q hq; simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
        have hd0 : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq.1.1
        have hmul : (q.2 : ℝ) * (q.1 : ℝ) ≤ x :=
          (le_div_iff₀ hd0).mp ((Nat.le_floor_iff (div_nonneg hx0.le hd0.le)).mp hq.2.2)
        have hn0 : (0 : ℝ) < (q.2 : ℝ) := by
          have := (Nat.one_le_floor_iff (x / Y)).mpr hxy_ge1; exact_mod_cast (by omega : 0 < q.2)
        exact ⟨⟨hq.2.1, Nat.le_floor (by nlinarith [(by exact_mod_cast hq.1.1 : (1 : ℝ) ≤ q.1)])⟩,
          ⟨hq.1.1, (Nat.le_floor_iff (div_nonneg hx0.le hn0.le)).mpr
            ((le_div_iff₀ hn0).mpr (by linarith))⟩⟩
    have hrew : (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          Λ d / (d : ℝ) * ∑ n ∈ Finset.Ioc A ⌊x / (d : ℝ)⌋₊, (μ n : ℝ) / (n : ℝ)) =
        ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ)) -
          Λ d / (d : ℝ) * moebiusReciprocalSum (x / Y)) :=
      Finset.sum_congr rfl fun d hd ↦ by
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have hd_le : (d : ℝ) ≤ Y :=
          (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hY0.le)
        rw [sum_Ioc_moebius_div (div_le_div_of_nonneg_left hx0.le hd0 hd_le), mul_sub]
    rw [hswap, hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, vonMangoldtReciprocalSum_eq_sum]
  have htail_log : (∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) * Real.log (x / (n : ℝ))) =
      ArithmeticFunction.checkMoebiusSum 1 1 x 1 -
        ArithmeticFunction.checkMoebiusSum 1 1 (x / Y) 1 -
        Real.log Y * moebiusReciprocalSum (x / Y) := by
    have hsplit_m := sum_Icc_split hfl_le (fun n ↦ (μ n : ℝ) / (n : ℝ) * Real.log (x / (n : ℝ)))
    have hpref : (∑ n ∈ Finset.Icc 1 A, (μ n : ℝ) / (n : ℝ) * Real.log (x / (n : ℝ))) =
        ArithmeticFunction.checkMoebiusSum 1 1 (x / Y) 1 +
          Real.log Y * moebiusReciprocalSum (x / Y) := by
      rw [checkMoebiusSum_eq_sum, moebiusReciprocalSum_eq_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hlog : Real.log (x / (n : ℝ)) = Real.log (x / Y / (n : ℝ)) + Real.log Y := by
        rw [← Real.log_mul (div_pos (div_pos hx0 hY0) hn0).ne' hY0.ne']
        congr 1; field_simp [hY0.ne', hn0.ne']
      rw [pow_one, hlog]; ring
    rw [checkMoebiusSum_eq_sum]; simp only [pow_one]; linarith
  have htail_E1 : (∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))) =
      (∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) * vonMangoldtReciprocalSum (x / (n : ℝ))) -
      (∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) * Real.log (x / (n : ℝ))) +
      (moebiusReciprocalSum x - moebiusReciprocalSum (x / Y)) * Real.eulerMascheroniConstant := by
    rw [← sum_Ioc_moebius_div (div_le_self hx0.le hY), Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [vonMangoldtErrorOne_eq]; ring
  rw [htail_E1, htail_S, htail_log] at hfull
  rw [vonMangoldtErrorOne_eq]; linarith

/-! ### 3. Second-Order Split Möbius–von Mangoldt Identity and Monotonicity Transfer -/

private lemma intervalIntegrable_const_div {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ C / t) volume a b :=
  ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt (by linarith [ht.1]))

private lemma integral_const_div_eq {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, C / t) = C * Real.log (b / a) := by
  have hrew : (fun t : ℝ ↦ C / t) = (fun t : ℝ ↦ C * t⁻¹) := by ext t; rw [div_eq_mul_inv]
  rw [hrew, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

private lemma intervalIntegrable_vonMangoldtReciprocalSum_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ vonMangoldtReciprocalSum t / t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (integrableOn_mul_sum_Icc (fun n : ℕ ↦ Λ n / (n : ℝ)) (m := 1) ha.le
    (continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (by linarith [ht.1])).integrableOn_Icc).congr_fun
    (fun t _ ↦ by rw [vonMangoldtReciprocalSum_eq_sum]; ring) measurableSet_Icc

private lemma vonMangoldtLogSum_sub_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    vonMangoldtLogSum b - vonMangoldtLogSum a = ∫ t in a..b, vonMangoldtReciprocalSum t / t := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set N : ℕ := ⌊b⌋₊
  set f : ℕ → ℝ → ℝ := fun n ↦ (Set.Ici (n : ℝ)).indicator (fun u : ℝ ↦ Λ n / (n : ℝ) / u)
  have hterm : ∀ t ∈ Set.Ioc a b,
      vonMangoldtReciprocalSum t / t = ∑ n ∈ Finset.Icc 1 N, f n t := by
    intro t ht; have ht0 : 0 < t := lt_trans ha ht.1
    rw [vonMangoldtReciprocalSum_eq_sum]
    rw [Finset.sum_div, sum_Icc_split (Nat.floor_mono ht.2) (fun n ↦ f n t)]
    have hleft : (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n t) = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, Λ n / (n : ℝ) / t :=
      Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem
        ((by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊t⌋₊).trans
          (Nat.floor_le ht0.le)) _
    have hright : (∑ n ∈ Finset.Ioc ⌊t⌋₊ N, f n t) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (by
        simp only [Set.mem_Ici, not_le]; exact (Nat.floor_lt ht0.le).mp (Finset.mem_Ioc.mp hn).1) _
    rw [hleft, hright, add_zero]
  have hint_ind : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable (f n) volume a b := fun n _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_const_div ha hab)).indicator measurableSet_Ici
  have hsingle : ∀ n ∈ Finset.Icc 1 N,
      (∫ t in a..b, f n t) =
        Λ n / (n : ℝ) * (Real.posLog (b / (n : ℝ)) - Real.posLog (a / (n : ℝ))) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_le_b : (n : ℝ) ≤ b :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ N).trans (Nat.floor_le hb.le)
    have hmeas_eq :
        (Set.Ioc a b ∩ Set.Ici (n : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioc (max a (n : ℝ)) b := by
      have hae : ∀ᵐ u : ℝ ∂volume, u ≠ (n : ℝ) := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hae] with u hu
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, max_lt_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, lt_of_le_of_ne h3 hu.symm⟩, h2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2.le⟩⟩
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_indicator measurableSet_Ici,
      MeasureTheory.setIntegral_congr_set hmeas_eq,
      ← intervalIntegral.integral_of_le (max_le hab hn_le_b),
      integral_const_div_eq (lt_of_lt_of_le ha (le_max_left a _)) hb,
      posLog_div_of_le hn0 hn_le_b]
    by_cases hna : (n : ℝ) ≤ a
    · rw [max_eq_left hna, posLog_div_of_le hn0 hna,
        Real.log_div hb.ne' ha.ne', Real.log_div hb.ne' hn0.ne', Real.log_div ha.ne' hn0.ne']; ring
    · push Not at hna
      rw [max_eq_right hna.le, posLog_div_of_ge ha.le hn0 hna.le, sub_zero]
  have hsum_posLog : ∀ {u : ℝ}, 0 < u → u ≤ b →
      vonMangoldtLogSum u = ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ)) := by
    intro u hu hub; rw [vonMangoldtLogSum_eq_sum]
    rw [sum_Icc_split (Nat.floor_mono hub) (fun n ↦ Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ)))]
    have hleft : (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ))) =
        ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Λ n / (n : ℝ) * Real.log (u / (n : ℝ)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hn_le : (n : ℝ) ≤ u :=
          (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊u⌋₊).trans (Nat.floor_le hu.le)
        rw [posLog_div_of_le hn0 hn_le]
    have hright : (∑ n ∈ Finset.Ioc ⌊u⌋₊ N, Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ))) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hu_lt : u < (n : ℝ) := (Nat.floor_lt hu.le).mp (Finset.mem_Ioc.mp hn).1
        rw [posLog_div_of_ge hu.le (lt_trans hu hu_lt) hu_lt.le, mul_zero]
    rw [hleft, hright, add_zero]
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hterm,
    ← intervalIntegral.integral_of_le hab, intervalIntegral_finset_sum (Finset.Icc 1 N) hint_ind,
    Finset.sum_congr rfl hsingle, hsum_posLog hb (le_refl b), hsum_posLog ha hab,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma intervalIntegrable_log_sub_gamma_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ (Real.log y - Real.eulerMascheroniConstant) / y) volume a b :=
  ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.div ((Real.continuousOn_log.mono fun y hy ↦
      ne_of_gt (by linarith [hy.1])).sub continuousOn_const) continuousOn_id
      fun y hy ↦ ne_of_gt (by linarith [hy.1]))

private lemma vonMangoldtErrorOne_div_eq :
    (fun y : ℝ ↦ vonMangoldtErrorOne y / y) =
      (fun y : ℝ ↦
        vonMangoldtReciprocalSum y / y - (Real.log y - Real.eulerMascheroniConstant) / y) := by
  ext y; rw [vonMangoldtErrorOne_eq]; ring

private lemma intervalIntegrable_vonMangoldtErrorOne_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ vonMangoldtErrorOne y / y) volume a b := by
  rw [vonMangoldtErrorOne_div_eq]
  exact (intervalIntegrable_vonMangoldtReciprocalSum_div ha hab).sub
    (intervalIntegrable_log_sub_gamma_div ha hab)

private lemma vonMangoldtErrorTwo_sub_eq_integral {c z : ℝ} (hz : 1 ≤ z) :
    vonMangoldtErrorTwo c z + c = ∫ y in (1 : ℝ)..z, vonMangoldtErrorOne y / y := by
  have hL2 := vonMangoldtLogSum_sub_eq_integral (a := 1) (b := z) (by norm_num) hz
  rw [vonMangoldtLogSum_one, sub_zero] at hL2
  have hpoly : (∫ y in (1 : ℝ)..z, (Real.log y - Real.eulerMascheroniConstant) / y) =
      Real.log z ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log z := by
    have hd : ∀ y ∈ Set.uIcc (1 : ℝ) z,
        HasDerivAt (fun t : ℝ ↦ Real.log t ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log t)
          ((Real.log y - Real.eulerMascheroniConstant) / y) y := by
      intro y hy; rw [Set.uIcc_of_le hz] at hy; have hy0 : 0 < y := by linarith [hy.1]
      exact ((((Real.hasDerivAt_log hy0.ne').pow 2).div_const 2).sub
        ((Real.hasDerivAt_log hy0.ne').const_mul Real.eulerMascheroniConstant)).congr_deriv
        (by field_simp [hy0.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (intervalIntegrable_log_sub_gamma_div (by norm_num) hz)]; simp
  rw [vonMangoldtErrorOne_div_eq, intervalIntegral.integral_sub
    (intervalIntegrable_vonMangoldtReciprocalSum_div (by norm_num) hz)
    (intervalIntegrable_log_sub_gamma_div (by norm_num) hz), ← hL2, hpoly]
  rw [vonMangoldtErrorTwo_eq]; ring

private lemma sum_Icc_moebius_div_mul_vonMangoldtLogSum {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * vonMangoldtLogSum (x / (n : ℝ))) =
      ArithmeticFunction.checkMoebiusSum 1 2 x 1 -
        Real.log x * ArithmeticFunction.checkMoebiusSum 1 1 x 1 := by
  have hx0 : 0 < x := by linarith
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * vonMangoldtLogSum (x / (n : ℝ))) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        (((μ : ArithmeticFunction ℝ) * Λ) k / (k : ℝ)) * Real.log (x / (k : ℝ)) := by
    have hrew : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * vonMangoldtLogSum (x / (n : ℝ))) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊,
          (μ n : ℝ) * Λ d / ((n * d : ℕ) : ℝ) * Real.log (x / ((n * d : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [vonMangoldtLogSum_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [div_div, Nat.cast_mul]; ring
    rw [hrew, sum_Icc_div_mul_conv hx0.le]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b ↦ ((μ : ArithmeticFunction ℝ) a) * Λ b),
      Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn ↦ by
      simp only [ArithmeticFunction.intCoe_apply]
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hn).1]
  rw [h1, ← neg_moebius_pmul_log_eq_moebius_mul_vonMangoldt,
    checkMoebiusSum_eq_sum, checkMoebiusSum_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  simp only [neg_apply, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.log_apply, ArithmeticFunction.intCoe_apply, pow_one]
  rw [Real.log_div hx0.ne' hk0.ne']; ring

/-- Second-order split Möbius–von Mangoldt identity at threshold $Y \in [1, x]$. -/
theorem log_sub_gamma_mul_one_sub_checkMoebiusSum_eq {x Y : ℝ} (hY : 1 ≤ Y) (hYx : Y ≤ x)
    (c : ℝ) :
    (Real.log x - Real.eulerMascheroniConstant) *
        (1 - ArithmeticFunction.checkMoebiusSum 1 1 x 1) =
      -((1 / 2 : ℝ) * ArithmeticFunction.checkMoebiusSum 1 2 x 1 - Real.log x +
          Real.eulerMascheroniConstant) -
        vonMangoldtErrorTwo c Y * moebiusReciprocalSum (x / Y) +
        (∫ y in (1 : ℝ)..Y, moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y)) +
        ∑ n ∈ Finset.Icc 1 ⌊x / Y⌋₊,
          (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo c (x / (n : ℝ)) := by
  have hx : 1 ≤ x := hY.trans hYx
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := by linarith
  set A : ℕ := ⌊x / Y⌋₊; set B : ℕ := ⌊x⌋₊
  have hfl_le : A ≤ B := Nat.floor_mono (div_le_self hx0.le hY)
  have hbase : (1 / 2 : ℝ) * ArithmeticFunction.checkMoebiusSum 1 2 x 1 -
        (Real.log x - Real.eulerMascheroniConstant) * ArithmeticFunction.checkMoebiusSum 1 1 x 1 =
      c * moebiusReciprocalSum x +
        ∑ n ∈ Finset.Icc 1 B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo c (x / (n : ℝ)) := by
    have hconv := sum_Icc_moebius_div_mul_vonMangoldtLogSum hx
    have hexp : (∑ n ∈ Finset.Icc 1 B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo c (x / (n : ℝ))) =
        (∑ n ∈ Finset.Icc 1 B, (μ n : ℝ) / (n : ℝ) * vonMangoldtLogSum (x / (n : ℝ))) -
          (1 / 2 : ℝ) * ArithmeticFunction.checkMoebiusSum 1 2 x 1 +
          Real.eulerMascheroniConstant * ArithmeticFunction.checkMoebiusSum 1 1 x 1 -
          c * moebiusReciprocalSum x := by
      rw [checkMoebiusSum_eq_sum, checkMoebiusSum_eq_sum, moebiusReciprocalSum_eq_sum,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [vonMangoldtErrorTwo_eq]; simp only [pow_one]; ring
    linarith
  rw [sum_Icc_split hfl_le] at hbase
  set g : ℕ → ℝ → ℝ := fun n ↦ (Set.Iic (x / (n : ℝ))).indicator
    (fun u : ℝ ↦ (μ n : ℝ) / (n : ℝ) * (vonMangoldtErrorOne u / u))
  have htail_ind : ∀ n ∈ Finset.Ioc A B,
      (μ n : ℝ) / (n : ℝ) * (vonMangoldtErrorTwo c (x / (n : ℝ)) + c) =
        ∫ y in (1 : ℝ)..Y, g n y := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have := (Nat.one_le_floor_iff (x / Y)).mpr ((one_le_div hY0).mpr hYx)
      have := (Finset.mem_Ioc.mp hn).1; omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hxn_ge1 : 1 ≤ x / (n : ℝ) := (one_le_div hn0).mpr
      ((by exact_mod_cast (Finset.mem_Ioc.mp hn).2 : (n : ℝ) ≤ B).trans (Nat.floor_le hx0.le))
    have hxn_lt_Y : x / (n : ℝ) < Y := by
      have hgt : x / Y < (n : ℝ) :=
        (Nat.floor_lt (div_nonneg hx0.le hY0.le)).mp (Finset.mem_Ioc.mp hn).1
      rw [div_lt_iff₀ hn0]; rwa [div_lt_iff₀ hY0, mul_comm] at hgt
    rw [vonMangoldtErrorTwo_sub_eq_integral hxn_ge1, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hY, MeasureTheory.setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic, min_eq_right hxn_lt_Y.le, ← intervalIntegral.integral_of_le hxn_ge1]
  have hint_n : ∀ n ∈ Finset.Ioc A B, IntervalIntegrable (g n) volume 1 Y := fun n _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hY).mp
      (intervalIntegrable_vonMangoldtErrorOne_div (by norm_num) hY)).const_mul
      ((μ n : ℝ) / (n : ℝ))).indicator measurableSet_Iic
  have hpointwise : ∀ y ∈ Set.Ioc (1 : ℝ) Y, (∑ n ∈ Finset.Ioc A B, g n y) =
      (moebiusReciprocalSum (x / y) - moebiusReciprocalSum (x / Y)) *
        (vonMangoldtErrorOne y / y) := by
    intro y hy; have hy0 : 0 < y := by linarith [hy.1]
    have hfl_y1 : A ≤ ⌊x / y⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_left hx0.le hy0 hy.2)
    have hfl_y2 : ⌊x / y⌋₊ ≤ B := Nat.floor_mono (div_le_self hx0.le hy.1.le)
    have hd : Disjoint (Finset.Ioc A ⌊x / y⌋₊) (Finset.Ioc ⌊x / y⌋₊ B) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Ioc] at h1 h2; omega
    have hu : Finset.Ioc A ⌊x / y⌋₊ ∪ Finset.Ioc ⌊x / y⌋₊ B = Finset.Ioc A B := by
      ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hr : (∑ n ∈ Finset.Ioc ⌊x / y⌋₊ B, g n y) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (by
        simp only [Set.mem_Iic, not_le]
        have hgt : x / y < (n : ℝ) :=
          (Nat.floor_lt (div_nonneg hx0.le hy0.le)).mp (Finset.mem_Ioc.mp hn).1
        have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos hx0 hy0) hgt
        rw [div_lt_iff₀ hn0]; linarith [(div_lt_iff₀ hy0).mp hgt]) _
    rw [← hu, Finset.sum_union hd, hr, add_zero,
      ← sum_Ioc_moebius_div (div_le_div_of_nonneg_left hx0.le hy0 hy.2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem ?_ _
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Ioc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ x / y :=
      (by exact_mod_cast (Finset.mem_Ioc.mp hn).2 : (n : ℝ) ≤ ⌊x / y⌋₊).trans
        (Nat.floor_le (div_nonneg hx0.le hy0.le))
    exact (le_div_iff₀ hn0).mpr (by linarith [(le_div_iff₀ hy0).mp hn_le])
  have hsum_tail : c * moebiusReciprocalSum x +
        ∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo c (x / (n : ℝ)) =
      c * moebiusReciprocalSum (x / Y) +
        ∫ y in (1 : ℝ)..Y, (moebiusReciprocalSum (x / y) - moebiusReciprocalSum (x / Y)) *
          (vonMangoldtErrorOne y / y) := by
    have hc_split : c * moebiusReciprocalSum x +
          ∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo c (x / (n : ℝ)) =
        c * moebiusReciprocalSum (x / Y) +
          ∑ n ∈ Finset.Ioc A B,
            (μ n : ℝ) / (n : ℝ) * (vonMangoldtErrorTwo c (x / (n : ℝ)) + c) := by
      have hadd : (∑ n ∈ Finset.Ioc A B,
            (μ n : ℝ) / (n : ℝ) * (vonMangoldtErrorTwo c (x / (n : ℝ)) + c)) =
          (∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo c (x / (n : ℝ))) +
            c * ∑ n ∈ Finset.Ioc A B, (μ n : ℝ) / (n : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hadd, sum_Ioc_moebius_div (div_le_self hx0.le hY)]; ring
    rw [hc_split]; congr 1
    rw [Finset.sum_congr rfl htail_ind, ← intervalIntegral_finset_sum _ hint_n,
      intervalIntegral.integral_of_le hY, intervalIntegral.integral_of_le hY]
    exact setIntegral_congr_fun measurableSet_Ioc hpointwise
  have hint_m2 : IntervalIntegrable
      (fun y : ℝ ↦ moebiusReciprocalSum (x / Y) * (vonMangoldtErrorOne y / y)) volume 1 Y :=
    (intervalIntegrable_vonMangoldtErrorOne_div (by norm_num : (0 : ℝ) < 1) hY).const_mul _
  have hint_m1_sub : IntervalIntegrable
      (fun y : ℝ ↦ (moebiusReciprocalSum (x / y) - moebiusReciprocalSum (x / Y)) *
        (vonMangoldtErrorOne y / y)) volume 1 Y :=
    (intervalIntegrable_finset_sum_fun _ hint_n).congr fun y hy ↦ by
      rw [Set.uIoc_of_le hY] at hy; exact hpointwise y hy
  have hint_m1 : IntervalIntegrable
      (fun y : ℝ ↦ moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y)) volume 1 Y := by
    simpa [sub_mul] using hint_m1_sub.add hint_m2
  have hint_diff :
      (∫ y in (1 : ℝ)..Y, (moebiusReciprocalSum (x / y) - moebiusReciprocalSum (x / Y)) *
        (vonMangoldtErrorOne y / y)) =
      (∫ y in (1 : ℝ)..Y, moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y)) -
        moebiusReciprocalSum (x / Y) * (∫ y in (1 : ℝ)..Y, vonMangoldtErrorOne y / y) := by
    rw [show (fun y : ℝ ↦ (moebiusReciprocalSum (x / y) - moebiusReciprocalSum (x / Y)) *
          (vonMangoldtErrorOne y / y)) =
        (fun y : ℝ ↦ moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y) -
          moebiusReciprocalSum (x / Y) * (vonMangoldtErrorOne y / y)) by ext y; ring,
      intervalIntegral.integral_sub hint_m1 hint_m2, intervalIntegral.integral_const_mul]
  rw [hint_diff, ← vonMangoldtErrorTwo_sub_eq_integral (c := c) hY] at hsum_tail
  linarith

/-- Monotonicity transfer: a bound on $E_2(c, t)$ for $t \ge T_0$ yields an explicit bound on
$E_1(y)$ for $y \ge T_0 e^\delta$. -/
theorem abs_vonMangoldtErrorOne_le_of_errorTwo {c A B C T₀ δ y : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT₀ : 1 ≤ T₀) (hδ : 0 < δ)
    (hy : T₀ * Real.exp δ ≤ y)
    (hE2 : ∀ t, T₀ ≤ t → |vonMangoldtErrorTwo c t| ≤ A + B / Real.sqrt t + C / t) :
    |vonMangoldtErrorOne y| ≤
      δ / 2 + (2 / δ) * (A + B * Real.exp (δ / 2) / Real.sqrt y + C * Real.exp δ / y) := by
  have hexp_pos : 0 < Real.exp δ := Real.exp_pos δ
  have hexp_ge1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
  have hy_ge_T0 : T₀ ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  set y1 : ℝ := y * Real.exp (-δ); set y2 : ℝ := y * Real.exp δ
  set M : ℝ := A + B * Real.exp (δ / 2) / Real.sqrt y + C * Real.exp δ / y
  have hy1_ge : T₀ ≤ y1 := by
    have h1 := mul_le_mul_of_nonneg_right hy (Real.exp_pos (-δ)).le
    have h2 : T₀ * Real.exp δ * Real.exp (-δ) = T₀ := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hy1_pos : 0 < y1 := by linarith
  have hy1_le_y : y1 ≤ y := by nlinarith [Real.exp_le_one_iff.mpr (by linarith : -δ ≤ 0)]
  have hy_le_y2 : y ≤ y2 := by nlinarith
  have hlog_y1 : Real.log y1 = Real.log y - δ := by
    rw [Real.log_mul hy0.ne' (Real.exp_pos (-δ)).ne', Real.log_exp]; ring
  have hlog_y2 : Real.log y2 = Real.log y + δ := by
    rw [Real.log_mul hy0.ne' hexp_pos.ne', Real.log_exp]
  have hlo_int : vonMangoldtLogSum y - vonMangoldtLogSum y1 ≤ δ * vonMangoldtReciprocalSum y := by
    rw [vonMangoldtLogSum_sub_eq_integral hy1_pos hy1_le_y,
      show δ * vonMangoldtReciprocalSum y = ∫ t in y1..y, vonMangoldtReciprocalSum y / t by
        rw [integral_const_div_eq hy1_pos hy0, Real.log_div hy0.ne' hy1_pos.ne', hlog_y1]; ring]
    exact intervalIntegral.integral_mono_on hy1_le_y
      (intervalIntegrable_vonMangoldtReciprocalSum_div hy1_pos hy1_le_y)
      (intervalIntegrable_const_div hy1_pos hy1_le_y) fun t ht ↦
        div_le_div_of_nonneg_right (vonMangoldtReciprocalSum_mono ht.2) (by linarith [ht.1])
  have hhi_int : δ * vonMangoldtReciprocalSum y ≤ vonMangoldtLogSum y2 - vonMangoldtLogSum y := by
    rw [vonMangoldtLogSum_sub_eq_integral hy0 hy_le_y2,
      show δ * vonMangoldtReciprocalSum y = ∫ t in y..y2, vonMangoldtReciprocalSum y / t by
        rw [integral_const_div_eq hy0 (by linarith), Real.log_div (by linarith) hy0.ne',
          hlog_y2]; ring]
    exact intervalIntegral.integral_mono_on hy_le_y2
      (intervalIntegrable_const_div hy0 hy_le_y2)
      (intervalIntegrable_vonMangoldtReciprocalSum_div hy0 hy_le_y2) fun t ht ↦
        div_le_div_of_nonneg_right (vonMangoldtReciprocalSum_mono ht.1) (by linarith [ht.1])
  have hbound_mono : ∀ t : ℝ, y1 ≤ t → A + B / Real.sqrt t + C / t ≤ M := by
    intro t ht
    have hsq_y1 : Real.sqrt y1 = Real.sqrt y / Real.exp (δ / 2) := by
      have hsq_exp : Real.sqrt (Real.exp (-δ)) = (Real.exp (δ / 2))⁻¹ := by
        rw [Real.exp_neg, Real.sqrt_inv, show Real.exp δ = Real.exp (δ / 2) ^ 2 by
          rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le]
      rw [show y1 = y * Real.exp (-δ) from rfl, Real.sqrt_mul hy0.le, hsq_exp, ← div_eq_mul_inv]
    have hB_le : B / Real.sqrt t ≤ B * Real.exp (δ / 2) / Real.sqrt y := by
      have h1 := div_le_div_of_nonneg_left hB (Real.sqrt_pos.mpr hy1_pos) (Real.sqrt_le_sqrt ht)
      rwa [hsq_y1, div_div_eq_mul_div] at h1
    have hC_le : C / t ≤ C * Real.exp δ / y := by
      have h1 := div_le_div_of_nonneg_left hC hy1_pos ht
      have h2 : C / y1 = C * Real.exp δ / y := by
        simp only [y1, Real.exp_neg]; field_simp [hy0.ne', hexp_pos.ne']
      linarith
    linarith
  have hE2_y1 := abs_le.mp ((hE2 y1 hy1_ge).trans (hbound_mono y1 (le_refl y1)))
  have hE2_y := abs_le.mp ((hE2 y hy_ge_T0).trans (hbound_mono y hy1_le_y))
  have hE2_y2 := abs_le.mp ((hE2 y2 (hy_ge_T0.trans hy_le_y2)).trans
    (hbound_mono y2 (hy1_le_y.trans hy_le_y2)))
  have hdiff_hi : vonMangoldtLogSum y2 - vonMangoldtLogSum y =
      δ * (Real.log y - Real.eulerMascheroniConstant) + δ ^ 2 / 2 +
        vonMangoldtErrorTwo c y2 - vonMangoldtErrorTwo c y := by
    rw [vonMangoldtErrorTwo_eq, vonMangoldtErrorTwo_eq, hlog_y2]; ring
  have hdiff_lo : vonMangoldtLogSum y - vonMangoldtLogSum y1 =
      δ * (Real.log y - Real.eulerMascheroniConstant) - δ ^ 2 / 2 +
        vonMangoldtErrorTwo c y - vonMangoldtErrorTwo c y1 := by
    rw [vonMangoldtErrorTwo_eq, vonMangoldtErrorTwo_eq, hlog_y1]; ring
  have hM0 : 0 ≤ M := by positivity
  have habs_mul : |δ * vonMangoldtErrorOne y| ≤ δ ^ 2 / 2 + 2 * M :=
    abs_le.mpr ⟨by rw [vonMangoldtErrorOne_eq]; linarith, by rw [vonMangoldtErrorOne_eq]; linarith⟩
  rw [abs_mul, abs_of_pos hδ] at habs_mul
  have hdiv := (le_div_iff₀' hδ).mpr habs_mul
  have hrhs : (δ ^ 2 / 2 + 2 * M) / δ = δ / 2 + (2 / δ) * M := by field_simp [hδ.ne']
  linarith

end PaperLib.ArithmeticFunction

