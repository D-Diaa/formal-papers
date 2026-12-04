module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Meromorphic.Counting.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Non-Zero $a$-Values of the Riemann Zeta Function on the Critical Line

This module defines the multiplicity-weighted counting functions for $a$-values of the Riemann
zeta function $\zeta(s)$ in the right half-plane $\mathrm{Re}(s) > 0$, $0 < \mathrm{Im}(s) < T$,
and on the critical line $\mathrm{Re}(s) = 1/2$, together with the open conjecture (due to Selberg
and highlighted by Lester) that $0\%$ of non-zero $a$-values of $\zeta(s)$ lie on the critical
line.

## Main declarations

* `RiemannZeta.aValueCount`: number of $a$-values of $\zeta(s)$ (with multiplicity) in
  $\mathrm{Re}(s) > 0$, $0 < \mathrm{Im}(s) < T$.
* `RiemannZeta.aValueCriticalCount`: number of $a$-values of $\zeta(s)$ (with multiplicity) on
  $\mathrm{Re}(s) = 1/2$, $0 < \mathrm{Im}(s) < T$.
* `RiemannZeta.LesterConjecture`: open conjecture stating that for every $a \in \mathbb{C} \setminus
  \{0\}$, $\lim_{T \to \infty} N_{a,0}(T) / N_a(T) = 0$.
* `RiemannZeta.exists_riemannZeta_ne_of_re_ge`: right half-plane $a$-value-free region for
  $\zeta(s)$.
* `RiemannZeta.aValueCriticalCount_le_aValueCount`: monotonicity inequality
  $N_{a,0}(T) \le N_a(T)$.
-/

public section

open Filter Set Topology

namespace RiemannZeta

/-- The number of $a$-values of the Riemann zeta function $\zeta(s)$, counted with multiplicity,
in the region $\mathrm{Re}(s) > 0$, $0 < \mathrm{Im}(s) < T$. -/
noncomputable def aValueCount (a : ℂ) (T : ℝ) : ℕ :=
  TauCeti.zeroCount (fun s ↦ riemannZeta s - a) {s : ℂ | s ≠ 1}
    {s : ℂ | 0 < s.re ∧ 0 < s.im ∧ s.im < T}

/-- The number of $a$-values of the Riemann zeta function $\zeta(s)$, counted with multiplicity,
on the critical line segment $\mathrm{Re}(s) = 1/2$, $0 < \mathrm{Im}(s) < T$. -/
noncomputable def aValueCriticalCount (a : ℂ) (T : ℝ) : ℕ :=
  TauCeti.zeroCount (fun s ↦ riemannZeta s - a) {s : ℂ | s ≠ 1}
    {s : ℂ | s.re = 1 / 2 ∧ 0 < s.im ∧ s.im < T}

/-- Definition unfolding lemma for `RiemannZeta.aValueCount`. -/
theorem aValueCount_def (a : ℂ) (T : ℝ) :
    aValueCount a T = TauCeti.zeroCount (fun s ↦ riemannZeta s - a) {s : ℂ | s ≠ 1}
      {s : ℂ | 0 < s.re ∧ 0 < s.im ∧ s.im < T} := by rfl

/-- Definition unfolding lemma for `RiemannZeta.aValueCriticalCount`. -/
theorem aValueCriticalCount_def (a : ℂ) (T : ℝ) :
    aValueCriticalCount a T = TauCeti.zeroCount (fun s ↦ riemannZeta s - a) {s : ℂ | s ≠ 1}
      {s : ℂ | s.re = 1 / 2 ∧ 0 < s.im ∧ s.im < T} := by rfl

/-- Weak form of Selberg's conjecture on critical-line $a$-values of the Riemann zeta function
(Selberg, *Proc. Amalfi Conf. Analytic Number Theory*, 1992, pp. 367--385; Lester, *IMRN* 2015,
no. 9, 2406--2436): for every non-zero $a \in \mathbb{C}$, $0\%$ of the $a$-values of $\zeta(s)$
lie on the critical line $\mathrm{Re}(s) = 1/2$. -/
def LesterConjecture : Prop :=
  ∀ a : ℂ, a ≠ 0 →
    Tendsto (fun T : ℝ ↦ (aValueCriticalCount a T : ℝ) / (aValueCount a T : ℝ))
      atTop (𝓝 0)

/-- Characterization lemma for `RiemannZeta.LesterConjecture`. -/
theorem lesterConjecture_iff :
    LesterConjecture ↔
      ∀ a : ℂ, a ≠ 0 →
        Tendsto (fun T : ℝ ↦ (aValueCriticalCount a T : ℝ) / (aValueCount a T : ℝ))
          atTop (𝓝 0) := by rfl

private theorem summable_nat_add_one_cpow {s : ℂ} (hs1 : 1 < s.re) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
  refine Summable.of_norm ?_
  have h := Real.summable_nat_rpow_inv.mpr hs1
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcast : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_div, norm_one, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, one_div]
  norm_cast

private theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ (2 : ℝ) ^ (-(s.re - 2)) * (∑' n : ℕ, ((n + 2 : ℝ) ^ (-(2 : ℝ)))) := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum_s : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := summable_nat_add_one_cpow hs1
  rw [hsum_s.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, add_sub_cancel_left]
  have hsum2 : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) ^ (-(2 : ℝ)))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)
    have hshift := (summable_nat_add_iff 2).mpr h
    refine hshift.congr fun n ↦ ?_
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 2 : ℝ))]
    norm_cast
  have hsum_norm : Summable (fun n : ℕ ↦ ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
    ((summable_nat_add_iff 1).mpr hsum_s.norm)
  have hle : ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      (2 : ℝ) ^ (-(s.re - 2)) * ((n + 2 : ℝ) ^ (-(2 : ℝ))) := by
    intro n
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have h2le : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    have hcast : (((n + 1 : ℕ) : ℂ) + 1) = ((n + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, one_div,
      ← Real.rpow_neg hpos.le]
    have hsplit : -s.re = -(s.re - 2) + -(2 : ℝ) := by ring
    rw [hsplit, Real.rpow_add hpos]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) h2le (by linarith)
  calc ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (2 : ℝ) ^ (-(s.re - 2)) * ((n + 2 : ℝ) ^ (-(2 : ℝ))) :=
        hsum_norm.tsum_le_tsum hle (hsum2.mul_left _)
    _ = (2 : ℝ) ^ (-(s.re - 2)) * ∑' n : ℕ, ((n + 2 : ℝ) ^ (-(2 : ℝ))) := tsum_mul_left

private theorem norm_riemannZeta_sub_one_sub_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1 - (2 : ℂ) ^ (-s)‖ ≤
      (3 : ℝ) ^ (-(s.re - 2)) * (∑' n : ℕ, ((n + 3 : ℝ) ^ (-(2 : ℝ)))) := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum_s : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := summable_nat_add_one_cpow hs1
  rw [hsum_s.tsum_eq_zero_add]
  have hsum_s1 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s) :=
    (summable_nat_add_iff 1).mpr hsum_s
  rw [hsum_s1.tsum_eq_zero_add]
  have h1 : (1 : ℂ) / ((0 : ℕ) + 1 : ℂ) ^ s = 1 := by simp
  have h2 : (1 : ℂ) / (((0 + 1 : ℕ) : ℂ) + 1) ^ s = (2 : ℂ) ^ (-s) := by
    rw [Complex.cpow_neg, one_div]; norm_num
  rw [h1, h2]
  have hsimp : (1 + ((2 : ℂ) ^ (-s) + ∑' n : ℕ, 1 / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s)) - 1 -
      (2 : ℂ) ^ (-s) = ∑' n : ℕ, 1 / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s := by ring
  rw [hsimp]
  have hsum3 : Summable (fun n : ℕ ↦ ((n + 3 : ℝ) ^ (-(2 : ℝ)))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)
    have hshift := (summable_nat_add_iff 3).mpr h
    refine hshift.congr fun n ↦ ?_
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 3 : ℝ))]
    norm_cast
  have hsum_norm : Summable (fun n : ℕ ↦ ‖1 / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
    ((summable_nat_add_iff 1).mpr hsum_s1.norm)
  have hle : ∀ n : ℕ, ‖1 / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      (3 : ℝ) ^ (-(s.re - 2)) * ((n + 3 : ℝ) ^ (-(2 : ℝ))) := by
    intro n
    have hpos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have h3le : (3 : ℝ) ≤ (n + 3 : ℝ) := by linarith
    have hcast : (((n + 1 + 1 : ℕ) : ℂ) + 1) = ((n + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, one_div,
      ← Real.rpow_neg hpos.le]
    have hsplit : -s.re = -(s.re - 2) + -(2 : ℝ) := by ring
    rw [hsplit, Real.rpow_add hpos]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) h3le (by linarith)
  calc ‖∑' n : ℕ, 1 / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖1 / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (3 : ℝ) ^ (-(s.re - 2)) * ((n + 3 : ℝ) ^ (-(2 : ℝ))) :=
        hsum_norm.tsum_le_tsum hle (hsum3.mul_left _)
    _ = (3 : ℝ) ^ (-(s.re - 2)) * ∑' n : ℕ, ((n + 3 : ℝ) ^ (-(2 : ℝ))) := tsum_mul_left

/-- For every $a \in \mathbb{C}$, there is a right half-plane $\mathrm{Re}(s) \ge \sigma_a$ free
of $a$-values of the Riemann zeta function. -/
theorem exists_riemannZeta_ne_of_re_ge (a : ℂ) :
    ∃ σ_a : ℝ, 2 ≤ σ_a ∧ ∀ s : ℂ, σ_a ≤ s.re → riemannZeta s ≠ a := by
  by_cases ha : a = 1
  · subst ha
    set C : ℝ := ∑' n : ℕ, ((n + 3 : ℝ) ^ (-(2 : ℝ)))
    have hC : 0 ≤ C := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    have htend : Tendsto (fun x : ℝ ↦ (2 / 3 : ℝ) ^ x * (9 * C)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (2 / 3 : ℝ) ^ x) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one (2 / 3 : ℝ) (by norm_num) (by norm_num)
      simpa using h0.mul_const (9 * C)
    obtain ⟨σ₀, hσ₀⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
    refine ⟨max 2 σ₀, le_max_left _ _, fun s hs hEq ↦ ?_⟩
    have hs2 : 2 ≤ s.re := (le_max_left 2 σ₀).trans hs
    have hbd := norm_riemannZeta_sub_one_sub_two_le hs2
    have h2cast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hEq, sub_self, zero_sub, norm_neg, h2cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.neg_re] at hbd
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
    have hrat : (2 / 3 : ℝ) ^ s.re * (9 * C) < 1 / 2 := by
      have hdist := hσ₀ s.re ((le_max_right 2 σ₀).trans hs)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
    have hEq3 : (3 : ℝ) ^ (-(s.re - 2)) * C =
        (2 : ℝ) ^ (-s.re) * ((2 / 3 : ℝ) ^ s.re * (9 * C)) := by
      have h3 : (3 : ℝ) ^ (-(s.re - 2)) = (3 : ℝ) ^ (-s.re) * 9 := by
        rw [show -(s.re - 2) = -s.re + 2 by ring, Real.rpow_add (by norm_num)]
        norm_num
      rw [h3, Real.div_rpow (by norm_num) (by norm_num)]
      have hinv : (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ s.re = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      have h3inv : ((3 : ℝ) ^ s.re)⁻¹ = (3 : ℝ) ^ (-s.re) := by
        rw [Real.rpow_neg (by norm_num)]
      rw [div_eq_mul_inv, h3inv]
      calc (3 : ℝ) ^ (-s.re) * 9 * C
          = ((2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ s.re) * ((3 : ℝ) ^ (-s.re) * 9 * C) := by
              rw [hinv, one_mul]
        _ = (2 : ℝ) ^ (-s.re) * ((2 : ℝ) ^ s.re * (3 : ℝ) ^ (-s.re) * (9 * C)) := by ring
    rw [hEq3] at hbd
    have hlt : (2 : ℝ) ^ (-s.re) * ((2 / 3 : ℝ) ^ s.re * (9 * C)) < (2 : ℝ) ^ (-s.re) * 1 := by
      nlinarith
    linarith
  · set C : ℝ := ∑' n : ℕ, ((n + 2 : ℝ) ^ (-(2 : ℝ)))
    have hC : 0 ≤ C := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    have hpos : 0 < ‖a - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
    have htend : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (-(x - 2)) * C) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (-x)) atTop (𝓝 0) := by
        have h := tendsto_rpow_atTop_of_base_lt_one (1 / 2 : ℝ) (by norm_num) (by norm_num)
        refine h.congr fun x ↦ ?_
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      have h2 : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (-x) * (4 * C)) atTop (𝓝 0) := by
        simpa using h1.mul_const (4 * C)
      refine h2.congr fun x ↦ ?_
      rw [show -(x - 2) = -x + 2 by ring, Real.rpow_add (by norm_num)]
      norm_num; ring
    obtain ⟨σ₀, hσ₀⟩ := (Metric.tendsto_atTop.mp htend) (‖a - 1‖ / 2) (half_pos hpos)
    refine ⟨max 2 σ₀, le_max_left _ _, fun s hs hEq ↦ ?_⟩
    have hs2 : 2 ≤ s.re := (le_max_left 2 σ₀).trans hs
    have hbd := norm_riemannZeta_sub_one_le hs2
    rw [hEq] at hbd
    have hdist := hσ₀ s.re ((le_max_right 2 σ₀).trans hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    linarith

/-- If $T \le 0$, then $N_a(T) = 0$. -/
@[simp]
theorem aValueCount_of_nonpos (a : ℂ) {T : ℝ} (hT : T ≤ 0) : aValueCount a T = 0 := by
  rw [aValueCount_def]
  have hemp : {s : ℂ | 0 < s.re ∧ 0 < s.im ∧ s.im < T} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2; linarith
  rw [hemp, TauCeti.zeroCount_empty]

/-- If $T \le 0$, then $N_{a,0}(T) = 0$. -/
@[simp]
theorem aValueCriticalCount_of_nonpos (a : ℂ) {T : ℝ} (hT : T ≤ 0) :
    aValueCriticalCount a T = 0 := by
  rw [aValueCriticalCount_def]
  have hemp : {s : ℂ | s.re = 1 / 2 ∧ 0 < s.im ∧ s.im < T} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2; linarith
  rw [hemp, TauCeti.zeroCount_empty]

/-- For every $a \in \mathbb{C}$ and $T \in \mathbb{R}$, the number of critical-line $a$-values
up to height $T$ does not exceed the total number of right-half-plane $a$-values up to height
$T$. -/
theorem aValueCriticalCount_le_aValueCount (a : ℂ) (T : ℝ) :
    aValueCriticalCount a T ≤ aValueCount a T := by
  by_cases hT : T ≤ 0
  · simp [aValueCriticalCount_of_nonpos a hT, aValueCount_of_nonpos a hT]
  push Not at hT
  rw [aValueCriticalCount_def, aValueCount_def]
  refine TauCeti.zeroCount_mono (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩) ?_
  obtain ⟨σ_a, hσ_a, hne⟩ := exists_riemannZeta_ne_of_re_ge a
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Metric.ball (1 : ℂ) δ, s ≠ 1 → riemannZeta s ≠ a := by
    have hlim := riemannZeta_residue_one
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ₁, hδ₁, hclose⟩ := hlim (1 / 2) (by norm_num)
    set δ : ℝ := min δ₁ (1 / (2 * (‖a‖ + 1)))
    refine ⟨δ, lt_min hδ₁ (by positivity), fun s hs hs1 hEq ↦ ?_⟩
    have h1 := hclose (Set.mem_compl_singleton_iff.mpr hs1)
      (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _))
    rw [Complex.dist_eq] at h1
    have hge : 1 / 2 ≤ ‖(s - 1) * riemannZeta s‖ := by
      have htri := norm_sub_norm_le 1 ((s - 1) * riemannZeta s)
      rw [norm_one, norm_sub_rev] at htri; linarith
    rw [hEq, norm_mul] at hge
    have hs_lt : ‖s - 1‖ < 1 / (2 * (‖a‖ + 1)) := by
      have hmem := lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _)
      rwa [Complex.dist_eq] at hmem
    have hmul : ‖s - 1‖ * ‖a‖ < 1 / (2 * (‖a‖ + 1)) * (‖a‖ + 1) := by
      have ha_lt : ‖a‖ < ‖a‖ + 1 := by linarith
      calc ‖s - 1‖ * ‖a‖ ≤ ‖s - 1‖ * (‖a‖ + 1) :=
            mul_le_mul_of_nonneg_left ha_lt.le (norm_nonneg _)
        _ < 1 / (2 * (‖a‖ + 1)) * (‖a‖ + 1) :=
            mul_lt_mul_of_pos_right hs_lt (by positivity)
    have hhalf : 1 / (2 * (‖a‖ + 1)) * (‖a‖ + 1) = 1 / 2 := by field_simp
    linarith
  let K : Set ℂ := (Icc (0 : ℝ) σ_a ×ℂ Icc (0 : ℝ) T) \ Metric.ball (1 : ℂ) δ
  have hK_comp : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).diff Metric.isOpen_ball
  have hK_sub : K ⊆ ({1}ᶜ : Set ℂ) := fun s hs h1 ↦ by
    rw [Set.mem_singleton_iff] at h1
    exact hs.2 (h1 ▸ Metric.mem_ball_self hδpos)
  have hsub : {s : ℂ | 0 < s.re ∧ 0 < s.im ∧ s.im < T} ∩
      Function.support (fun z ↦ (MeromorphicOn.divisor (fun s ↦ riemannZeta s - a)
        {s : ℂ | s ≠ 1} z).toNat) ⊆
      {s ∈ K | riemannZeta s - a = 0} := by
    intro s ⟨hs, hsupp⟩
    have hs1 : s ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.im h1; simp at this; linarith [hs.2.1]
    have han : AnalyticAt ℂ (fun s ↦ riemannZeta s - a) s :=
      (analyticOn_riemannZeta s hs1).sub analyticAt_const
    have hzero : riemannZeta s - a = 0 := by
      by_contra hnz
      have hmer : MeromorphicOn (fun s ↦ riemannZeta s - a) {s : ℂ | s ≠ 1} := fun z hz ↦
        ((analyticOn_riemannZeta z hz).sub analyticAt_const).meromorphicAt
      have hdiv : MeromorphicOn.divisor (fun s ↦ riemannZeta s - a) {s : ℂ | s ≠ 1} s = 0 := by
        rw [MeromorphicOn.divisor_apply hmer hs1]
        have hord : meromorphicOrderAt (fun s ↦ riemannZeta s - a) s = 0 := by
          rw [han.meromorphicOrderAt_eq, (han.analyticOrderAt_eq_zero).mpr hnz]; rfl
        simp [hord]
      rw [Function.mem_support, hdiv] at hsupp
      exact hsupp rfl
    have hEq : riemannZeta s = a := sub_eq_zero.mp hzero
    refine ⟨⟨⟨⟨hs.1.le, ?_⟩, ⟨hs.2.1.le, hs.2.2.le⟩⟩, ?_⟩, hzero⟩
    · by_contra hgt; push Not at hgt; exact hne s hgt.le hEq
    · intro hball; exact hδ s hball hs1 hEq
  refine Set.Finite.subset ?_ hsub
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num : (1 : Cardinal) < Module.rank ℝ ℂ)
      (1 : ℂ)).isPreconnected
  have hz0 : (σ_a : ℂ) ∈ ({1}ᶜ : Set ℂ) := fun h1 ↦ by
    have := congrArg Complex.re h1; simp at this; linarith
  have hne0 : riemannZeta (σ_a : ℂ) - a ≠ 0 :=
    sub_ne_zero.mpr (hne (σ_a : ℂ) (by simp))
  exact AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
    (analyticOn_riemannZeta.sub analyticOnNhd_const) hpre hz0 hne0 hK_comp hK_sub

end RiemannZeta
