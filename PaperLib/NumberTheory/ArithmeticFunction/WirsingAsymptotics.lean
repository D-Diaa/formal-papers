module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import PaperLib.NumberTheory.ArithmeticFunction.WirsingEulerProduct
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Defs.Filter

import PaperLib.NumberTheory.ArithmeticFunction.WirsingPrimeMeans
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Wirsing–Odoni Asymptotics for Bounded Completely Multiplicative Functions

This module proves the logarithmic summatory asymptotic and the main Wirsing–Odoni asymptotic
formula for nonnegative bounded completely multiplicative arithmetic functions satisfying
$\sum_{p \le x} f(p) = \xi \frac{x}{\log x} + O(x / (\log x)^r)$ ($\xi > 0$, $r > 1$),
under standard Lean axioms:

- `ArithmeticFunction.exists_abs_sum_div_sub_rpow_le`: quantitative logarithmic summatory
  asymptotic
  $\sum_{1 \le n \le x} f(n)/n = (P / \Gamma(\xi + 1)) (\log x)^\xi + O((\log x)^{\xi + 1 - r'})$
  with $r' = \min(r, 3/2)$, obtained via Rankin's bound, Selberg's logarithmic identity, the
  Selberg–Wirsing differential inequality on the iterated logarithmic sum, and Mellin
  identification against the Abelian Dirichlet-series limit;
- `ArithmeticFunction.tendsto_sum_Icc_div_mul_log_rpow`: the Wirsing–Odoni asymptotic
  $\sum_{1 \le n \le x} f(n) \sim (P / \Gamma(\xi)) x (\log x)^{\xi - 1}$ as $x \to \infty$,
  derived from the weighted logarithmic sum via Dirichlet convolution and an elementary
  power-cutoff squeeze.

## Main declarations

- `ArithmeticFunction.exists_abs_sum_div_sub_rpow_le`
- `ArithmeticFunction.tendsto_sum_Icc_div_mul_log_rpow`
-/

public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction Topology

namespace ArithmeticFunction

/-! ### Auxiliary Summatory Functions and Rankin Upper Bound -/

private noncomputable def logSum (f : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)

private noncomputable def iterLogSum (f : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n / (n : ℝ)) * Real.log (x / (n : ℝ))

private lemma logSum_nonneg {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (x : ℝ) :
    0 ≤ logSum f x :=
  Finset.sum_nonneg fun n _ ↦ div_nonneg (hf_nonneg n) n.cast_nonneg

private lemma measurable_logSum (f : ArithmeticFunction ℝ) : Measurable (logSum f) :=
  (measurable_from_top (f := fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ))).comp
    Nat.measurable_floor

private lemma logSum_le_self {f : ArithmeticFunction ℝ}
    (hf_le : ∀ n, f n ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    logSum f x ≤ x := by
  calc logSum f x ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact (div_le_one (by linarith)).mpr ((hf_le n).trans hn1)
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

private lemma exists_logSum_le_rpow
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ B₀ > 0, ∀ x : ℝ, 2 ≤ x → logSum f x ≤ B₀ * (Real.log x) ^ ξ := by
  obtain ⟨B, hB_pos, hB⟩ := exists_rpow_mul_tsum_div_rpow_le hf_nonneg hf_le hf hξ hr hprime
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B₀ : ℝ := max (Real.exp 1 * B) (Real.exp 1 / (Real.log 2) ^ ξ)
  refine ⟨B₀, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt (Real.exp 1) x with hx_big | hx_small
  · have hlogx_ge1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_big
    set η : ℝ := (Real.log x)⁻¹
    have hη_pos : 0 < η := inv_pos.mpr hlogx_pos
    have hsum := summable_div_rpow_one_add hf_nonneg hf_le hη_pos
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        f n / (n : ℝ) ≤ Real.exp 1 * (f n / (n : ℝ) ^ (1 + η)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn_le_x : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx_pos.le)
      have hpow_le : (n : ℝ) ^ η ≤ Real.exp 1 := by
        calc (n : ℝ) ^ η ≤ x ^ η := Real.rpow_le_rpow hn_pos.le hn_le_x hη_pos.le
          _ = Real.exp (Real.log x * η) := Real.rpow_def_of_pos hx_pos η
          _ = Real.exp 1 := by rw [mul_inv_cancel₀ hlogx_pos.ne']
      rw [mul_div_assoc', div_le_div_iff₀ hn_pos (Real.rpow_pos_of_pos hn_pos _),
        Real.rpow_add hn_pos, Real.rpow_one]
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow_le hn_pos.le) (hf_nonneg n)
      linarith
    have hS_le : logSum f x ≤ Real.exp 1 * ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := by
      calc logSum f x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              Real.exp 1 * (f n / (n : ℝ) ^ (1 + η)) := Finset.sum_le_sum hterm
        _ = Real.exp 1 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ) ^ (1 + η) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp 1 * ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) :=
              mul_le_mul_of_nonneg_left
                (hsum.sum_le_tsum _ fun n _ ↦ div_nonneg (hf_nonneg n)
                  (Real.rpow_nonneg n.cast_nonneg _))
                (Real.exp_pos 1).le
    have htsum_le : ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) ≤ B * (Real.log x) ^ ξ := by
      have hbd := hB η hη_pos (inv_le_one_of_one_le₀ hlogx_ge1)
      rw [Real.inv_rpow hlogx_pos.le ξ, ← div_eq_inv_mul,
        div_le_iff₀ (Real.rpow_pos_of_pos hlogx_pos ξ)] at hbd
      exact hbd
    calc logSum f x ≤ Real.exp 1 * (B * (Real.log x) ^ ξ) :=
          hS_le.trans (mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos 1).le)
      _ = (Real.exp 1 * B) * (Real.log x) ^ ξ := by ring
      _ ≤ B₀ * (Real.log x) ^ ξ := by gcongr; exact le_max_left _ _
  · have hlog_le : (Real.log 2) ^ ξ ≤ (Real.log x) ^ ξ :=
      Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hx) hξ.le
    calc logSum f x ≤ Real.exp 1 := (logSum_le_self hf_le hx_pos.le).trans hx_small.le
      _ = (Real.exp 1 / (Real.log 2) ^ ξ) * (Real.log 2) ^ ξ := by
            field_simp [(Real.rpow_pos_of_pos hlog2_pos ξ).ne']
      _ ≤ (Real.exp 1 / (Real.log 2) ^ ξ) * (Real.log x) ^ ξ :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ B₀ * (Real.log x) ^ ξ := by gcongr; exact le_max_right _ _

/-! ### Dirichlet Convolution Sum-Swap and Selberg Logarithmic Identity -/

private lemma sum_Icc_divisorsAntidiagonal (a b : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ n.divisorsAntidiagonal, a p.1 * b p.2) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, a d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, b m := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 ⌊x⌋₊) (t := fun n ↦ n.divisorsAntidiagonal)
        (f := fun s ↦ a s.2.1 * b s.2.2),
      ← Finset.sum_sigma (s := Finset.Icc 1 ⌊x⌋₊) (t := fun d ↦ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊)
        (f := fun s ↦ a s.1 * b s.2)]
  refine Finset.sum_bij (fun s _ ↦ ⟨s.2.1, s.2.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hs ⊢
    rcases hs with ⟨⟨_, hnx⟩, ⟨hdm, hn0⟩⟩
    have hd1 : 1 ≤ s.2.1 := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_mul] at hdm; exact hn0 hdm.symm
    have hm1 : 1 ≤ s.2.2 := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at hdm; exact hn0 hdm.symm
    have hd_pos : (0 : ℝ) < s.2.1 := by exact_mod_cast hd1
    have hdm_le : s.2.1 * s.2.2 ≤ ⌊x⌋₊ := hdm.le.trans hnx
    refine ⟨⟨hd1, (Nat.le_mul_of_pos_right s.2.1 hm1).trans hdm_le⟩, ⟨hm1, Nat.le_floor ?_⟩⟩
    rw [le_div_iff₀ hd_pos, mul_comm]
    simpa only [Nat.cast_mul] using (Nat.cast_le.mpr hdm_le).trans (Nat.floor_le hx)
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hs₁ hs₂
    have h1 : s₁.2.1 = s₂.2.1 := congrArg Sigma.fst h
    have h2 : s₁.2.2 = s₂.2.2 := eq_of_heq (Sigma.mk.inj h).2
    have hn : s₁.1 = s₂.1 := by rw [← hs₁.2.1, ← hs₂.2.1, h1, h2]
    rcases s₁ with ⟨n₁, ⟨d₁, m₁⟩⟩; rcases s₂ with ⟨n₂, ⟨d₂, m₂⟩⟩
    simp only at h1 h2 hn; subst hn h1 h2; rfl
  · intro t ht
    simp only [Finset.mem_sigma, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨hd1, _⟩, ⟨hm1, hm_le⟩⟩
    have hd_pos : (0 : ℝ) < t.1 := by exact_mod_cast hd1
    have hdm_le_x : ((t.1 * t.2 : ℕ) : ℝ) ≤ x := by
      have hm_real : (t.2 : ℝ) ≤ x / (t.1 : ℝ) :=
        (Nat.cast_le.mpr hm_le).trans (Nat.floor_le (div_nonneg hx hd_pos.le))
      rw [Nat.cast_mul, mul_comm]
      exact (le_div_iff₀ hd_pos).mp hm_real
    refine ⟨⟨t.1 * t.2, (t.1, t.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    have hpos : 1 ≤ t.1 * t.2 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact ⟨⟨hpos, Nat.le_floor hdm_le_x⟩, ⟨trivial, by omega⟩⟩

private lemma mul_log_eq_sum_divisorsAntidiagonal
    {f : ArithmeticFunction ℝ} (hf : f.IsCompletelyMultiplicative) (n : ℕ) :
    f n * Real.log (n : ℝ) = ∑ p ∈ n.divisorsAntidiagonal, f p.1 * (f p.2 * Λ p.2) := by
  have h1 : ∑ p ∈ n.divisorsAntidiagonal, f p.1 * (f p.2 * Λ p.2) =
      f n * ∑ p ∈ n.divisorsAntidiagonal, Λ p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← mul_assoc, ← hf.map_mul p.1 p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1]
  rw [h1, Nat.sum_divisorsAntidiagonal' (f := fun _ m ↦ Λ m), ArithmeticFunction.vonMangoldt_sum]

private lemma sum_Icc_mul_log_eq
    {f : ArithmeticFunction ℝ} (hf : f.IsCompletelyMultiplicative) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, f d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m := by
  simp_rw [mul_log_eq_sum_divisorsAntidiagonal hf]
  exact sum_Icc_divisorsAntidiagonal (fun d ↦ f d) (fun m ↦ f m * Λ m) hx

private lemma sum_Icc_mul_log_div_eq
    {f : ArithmeticFunction ℝ} (hf : f.IsCompletelyMultiplicative) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ) / (n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (f d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m / (m : ℝ) := by
  have hcongr : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ) / (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ p ∈ n.divisorsAntidiagonal, (f p.1 / (p.1 : ℝ)) * (f p.2 * Λ p.2 / (p.2 : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_log_eq_sum_divisorsAntidiagonal hf n, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmul : (n : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1.symm
    rw [hmul]; ring
  rw [hcongr]
  exact sum_Icc_divisorsAntidiagonal (fun d ↦ f d / (d : ℝ)) (fun m ↦ f m * Λ m / (m : ℝ)) hx

private lemma logSum_mul_log_sub_iterLogSum
    {f : ArithmeticFunction ℝ} (hf : f.IsCompletelyMultiplicative) (ξ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    logSum f x * Real.log x - (1 + ξ) * iterLogSum f x =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (f d / (d : ℝ)) *
        ((∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m / (m : ℝ)) -
          ξ * Real.log (x / (d : ℝ))) := by
  have hx_pos : 0 < x := by linarith
  have hJ : iterLogSum f x =
      logSum f x * Real.log x - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ) / (n : ℝ) := by
    rw [iterLogSum, logSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div hx_pos.ne' hn_pos.ne']; ring
  have hS : logSum f x * Real.log x - iterLogSum f x =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (f d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m / (m : ℝ) := by
    rw [← sum_Icc_mul_log_div_eq hf hx_pos.le]; linarith
  have hxiJ : ξ * iterLogSum f x =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (f d / (d : ℝ)) * (ξ * Real.log (x / (d : ℝ))) := by
    rw [iterLogSum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc logSum f x * Real.log x - (1 + ξ) * iterLogSum f x
      = (logSum f x * Real.log x - iterLogSum f x) - ξ * iterLogSum f x := by ring
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (f d / (d : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m / (m : ℝ)) -
            ξ * Real.log (x / (d : ℝ))) := by
          rw [hS, hxiJ, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_abs_selberg_defect_le
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ C₅ > 0, ∀ x : ℝ, 2 ≤ x →
      |logSum f x * Real.log x - (1 + ξ) * iterLogSum f x| ≤
        C₅ * (Real.log x) ^ (ξ + 2 - min r (3 / 2)) := by
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_logSum_le_rpow hf_nonneg hf_le hf hξ hr hprime
  obtain ⟨C₄, hC₄_pos, hC₄⟩ :=
    exists_abs_sum_Icc_mul_vonMangoldt_div_sub_le hf_nonneg hf_le hξ hprime
  set r' : ℝ := min r (3 / 2)
  have h2r'_pos : 0 < 2 - r' := by linarith [min_le_right r (3 / 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set κ : ℝ := 1 + 2 / Real.log 2
  have hκ_pos : 0 < κ := by positivity
  set C₅ : ℝ := C₄ * κ ^ (2 - r') * B₀
  refine ⟨C₅, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
  have hlogx_plus : Real.log x + 2 ≤ κ * Real.log x := by
    have h2 : 2 ≤ (2 / Real.log 2) * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
    dsimp only [κ]; linarith
  rw [logSum_mul_log_sub_iterLogSum hf ξ (by linarith)]
  calc |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (f d / (d : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m / (m : ℝ)) -
            ξ * Real.log (x / (d : ℝ)))|
      ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          (f d / (d : ℝ)) * (C₄ * (Real.log x + 2) ^ (2 - r')) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < d := by linarith
        have hd_le_x : (d : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le hx_pos.le)
        have hxd_ge1 : 1 ≤ x / (d : ℝ) := (one_le_div hd_pos).mpr hd_le_x
        have hlog_le : Real.log (x / (d : ℝ)) + 2 ≤ Real.log x + 2 := by
          linarith [Real.log_le_log (by linarith) (div_le_self hx_pos.le hd1)]
        have hpow_le : (Real.log (x / (d : ℝ)) + 2) ^ (2 - r') ≤ (Real.log x + 2) ^ (2 - r') :=
          Real.rpow_le_rpow (by linarith [Real.log_nonneg hxd_ge1]) hlog_le h2r'_pos.le
        rw [abs_mul, abs_of_nonneg (div_nonneg (hf_nonneg d) hd_pos.le)]
        exact mul_le_mul_of_nonneg_left
          ((hC₄ (x / (d : ℝ)) hxd_ge1).trans (mul_le_mul_of_nonneg_left hpow_le hC₄_pos.le))
          (div_nonneg (hf_nonneg d) hd_pos.le)
    _ = logSum f x * (C₄ * (Real.log x + 2) ^ (2 - r')) := by rw [← Finset.sum_mul, logSum]
    _ ≤ (B₀ * (Real.log x) ^ ξ) * (C₄ * (κ * Real.log x) ^ (2 - r')) :=
        mul_le_mul (hB₀ x hx)
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) hlogx_plus h2r'_pos.le) hC₄_pos.le)
          (by positivity) (by positivity)
    _ = C₅ * (Real.log x) ^ (ξ + 2 - r') := by
        rw [Real.mul_rpow hκ_pos.le hlogx_pos.le]
        have hadd : (Real.log x) ^ ξ * (Real.log x) ^ (2 - r') =
            (Real.log x) ^ (ξ + 2 - r') := by
          rw [← Real.rpow_add hlogx_pos]; congr 1; ring
        dsimp only [C₅]
        calc B₀ * (Real.log x) ^ ξ * (C₄ * (κ ^ (2 - r') * (Real.log x) ^ (2 - r')))
            = C₄ * κ ^ (2 - r') * B₀ * ((Real.log x) ^ ξ * (Real.log x) ^ (2 - r')) := by ring
          _ = C₄ * κ ^ (2 - r') * B₀ * (Real.log x) ^ (ξ + 2 - r') := by rw [hadd]

/-! ### Selberg–Wirsing Differential Inequality and Convergence -/

private lemma iterLogSum_eq_sum_Icc_of_mem_Icc
    (f : ArithmeticFunction ℝ) {k : ℕ} {t : ℝ}
    (ht_lo : (k : ℝ) ≤ t) (ht_hi : t ≤ (k : ℝ) + 1) :
    iterLogSum f t = ∑ n ∈ Finset.Icc 1 k, (f n / (n : ℝ)) * Real.log (t / (n : ℝ)) := by
  rcases eq_or_lt_of_le ht_hi with rfl | hlt
  · have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      have : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [iterLogSum, hfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hcast : ((k : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]
    rw [hcast, Real.log_one, mul_zero, add_zero]
  · have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht_lo)).mpr ⟨ht_lo, hlt⟩
    rw [iterLogSum, hfl]

private lemma abs_iterLogSum_scaled_sub_le_on_unit
    {f : ArithmeticFunction ℝ} {ξ r' C₅ : ℝ} (hr' : 1 < r')
    (hdef : ∀ x : ℝ, 2 ≤ x →
      |logSum f x * Real.log x - (1 + ξ) * iterLogSum f x| ≤
        C₅ * (Real.log x) ^ (ξ + 2 - r'))
    {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : (k : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ (k : ℝ) + 1) :
    |iterLogSum f b * (Real.log b) ^ (-(ξ + 1)) -
        iterLogSum f a * (Real.log a) ^ (-(ξ + 1))| ≤
      (C₅ / (r' - 1)) * ((Real.log a) ^ (1 - r') - (Real.log b) ^ (1 - r')) := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  let Jk : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 k, (f n / (n : ℝ)) * Real.log (t / (n : ℝ))
  let Qk : ℝ → ℝ := fun t ↦ Jk t * (Real.log t) ^ (-(ξ + 1))
  let Sk : ℝ := ∑ n ∈ Finset.Icc 1 k, f n / (n : ℝ)
  let gk : ℝ → ℝ := fun t ↦
    t⁻¹ * (Sk * Real.log t - (1 + ξ) * Jk t) * (Real.log t) ^ (-(ξ + 2))
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hJk_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt Jk (t⁻¹ * Sk) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hterm : ∀ n ∈ Finset.Icc 1 k,
        HasDerivAt (fun u : ℝ ↦ (f n / (n : ℝ)) * Real.log (u / (n : ℝ)))
          (t⁻¹ * (f n / (n : ℝ))) t := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hd : HasDerivAt (fun u : ℝ ↦ Real.log (u / (n : ℝ))) t⁻¹ t :=
        (((hasDerivAt_id t).div_const (n : ℝ)).log (div_pos ht_pos hn_pos).ne').congr_deriv
          (by dsimp only [id_eq]; field_simp [ht_pos.ne', hn_pos.ne'])
      exact (hd.const_mul (f n / (n : ℝ))).congr_deriv (by ring)
    exact (HasDerivAt.fun_sum hterm).congr_deriv (by dsimp only [Sk]; rw [Finset.mul_sum])
  have hQk_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt Qk (gk t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hpow : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (-(ξ + 1)))
        ((-(ξ + 1) * (Real.log t) ^ (-(ξ + 1) - 1)) * t⁻¹) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')).comp t (Real.hasDerivAt_log ht_pos.ne')
    refine ((hJk_deriv t ht).mul hpow).congr_deriv ?_
    dsimp only [gk]
    have hexp : (Real.log t) ^ (-(ξ + 1)) = Real.log t * (Real.log t) ^ (-(ξ + 2)) := by
      calc (Real.log t) ^ (-(ξ + 1))
          = (Real.log t) ^ (1 + -(ξ + 2)) := by congr 1; ring
        _ = Real.log t * (Real.log t) ^ (-(ξ + 2)) := by rw [Real.rpow_add hlog_pos, Real.rpow_one]
    rw [hexp, show -(ξ + 1) - 1 = -(ξ + 2) by ring]; ring
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc a b) :=
    continuousOn_id.inv₀ fun t ht ↦ (by linarith [ht.1] : t ≠ 0)
  have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0)
  have hgk_int : IntervalIntegrable gk volume a b := by
    have hcont : ContinuousOn gk (Set.Icc a b) :=
      (hinv_cont.mul ((continuousOn_const.mul hlog_cont).sub
        (continuousOn_const.mul (HasDerivAt.continuousOn hJk_deriv)))).mul
        (hlog_cont.rpow_const fun t ht ↦ Or.inl (Real.log_pos (by linarith [ht.1])).ne')
    rw [← Set.uIcc_of_le hab] at hcont
    exact hcont.intervalIntegrable
  have hrhs_int0 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-r')) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-r')) (Set.Icc a b) :=
      hinv_cont.mul (hlog_cont.rpow_const fun t ht ↦ Or.inl (Real.log_pos (by linarith [ht.1])).ne')
    rw [← Set.uIcc_of_le hab] at hcont
    exact hcont.intervalIntegrable
  have hftc : iterLogSum f b * (Real.log b) ^ (-(ξ + 1)) -
      iterLogSum f a * (Real.log a) ^ (-(ξ + 1)) = ∫ t in a..b, gk t := by
    have hQa : iterLogSum f a * (Real.log a) ^ (-(ξ + 1)) = Qk a := by
      dsimp only [Qk, Jk]; rw [iterLogSum_eq_sum_Icc_of_mem_Icc f ha (hab.trans hb)]
    have hQb : iterLogSum f b * (Real.log b) ^ (-(ξ + 1)) = Qk b := by
      dsimp only [Qk, Jk]; rw [iterLogSum_eq_sum_Icc_of_mem_Icc f (ha.trans hab) hb]
    rw [hQa, hQb, intervalIntegral.integral_eq_sub_of_hasDerivAt hQk_deriv hgk_int]
  have hbound_Ioo : ∀ t ∈ Set.Ioo a b, |gk t| ≤ C₅ * (t⁻¹ * (Real.log t) ^ (-r')) := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ht_pos.le).mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hSk : Sk = logSum f t := by rw [logSum, hfl]
    have hJk : Jk t = iterLogSum f t :=
      (iterLogSum_eq_sum_Icc_of_mem_Icc f (by linarith [ht.1]) (by linarith [ht.2])).symm
    dsimp only [gk]
    rw [hSk, hJk, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht_pos),
      abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
    calc t⁻¹ * |logSum f t * Real.log t - (1 + ξ) * iterLogSum f t| *
            (Real.log t) ^ (-(ξ + 2))
        ≤ t⁻¹ * (C₅ * (Real.log t) ^ (ξ + 2 - r')) * (Real.log t) ^ (-(ξ + 2)) := by
          gcongr; exact hdef t ht2
      _ = C₅ * (t⁻¹ * ((Real.log t) ^ (ξ + 2 - r') * (Real.log t) ^ (-(ξ + 2)))) := by ring
      _ = C₅ * (t⁻¹ * (Real.log t) ^ (-r')) := by
          rw [← Real.rpow_add hlog_pos]; congr 3; ring
  have hint_mono : ∫ t in a..b, |gk t| ≤ ∫ t in a..b, C₅ * (t⁻¹ * (Real.log t) ^ (-r')) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hgk_int.abs)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hrhs_int0.const_mul C₅))
      measurableSet_Ioo hbound_Ioo
  have hint_eval : ∫ t in a..b, C₅ * (t⁻¹ * (Real.log t) ^ (-r')) =
      (C₅ / (r' - 1)) * ((Real.log a) ^ (1 - r') - (Real.log b) ^ (1 - r')) := by
    have hne : 1 - r' ≠ 0 := by linarith
    have hne' : r' - 1 ≠ 0 := by linarith
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (1 - r') / (1 - r'))
          (t⁻¹ * (Real.log t) ^ (-r')) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hpow := (Real.hasDerivAt_rpow_const (p := 1 - r') (Or.inl hlog_pos.ne')).comp t
        (Real.hasDerivAt_log ht_pos.ne')
      refine (hpow.div_const (1 - r')).congr_deriv ?_
      rw [show (1 - r') - 1 = -r' by ring]; field_simp [hne]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hrhs_int0]
    field_simp [hne, hne']; ring
  rw [hftc]
  exact ((intervalIntegral.abs_integral_le_integral_abs hab).trans hint_mono).trans_eq hint_eval

private lemma abs_iterLogSum_scaled_sub_le
    {f : ArithmeticFunction ℝ} {ξ r' C₅ : ℝ} (hr' : 1 < r')
    (hdef : ∀ x : ℝ, 2 ≤ x →
      |logSum f x * Real.log x - (1 + ξ) * iterLogSum f x| ≤
        C₅ * (Real.log x) ^ (ξ + 2 - r')) :
    ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      |iterLogSum f b * (Real.log b) ^ (-(ξ + 1)) -
          iterLogSum f a * (Real.log a) ^ (-(ξ + 1))| ≤
        (C₅ / (r' - 1)) * ((Real.log a) ^ (1 - r') - (Real.log b) ^ (1 - r')) := by
  let Q : ℝ → ℝ := fun t ↦ iterLogSum f t * (Real.log t) ^ (-(ξ + 1))
  let Φ : ℝ → ℝ := fun t ↦ (C₅ / (r' - 1)) * (Real.log t) ^ (1 - r')
  suffices h : ∀ m : ℕ, ∀ a b : ℝ, 2 ≤ a → a ≤ b → ⌊b⌋₊ - ⌊a⌋₊ = m →
      |Q b - Q a| ≤ Φ a - Φ b by
    intro a b ha hab
    have h1 := h (⌊b⌋₊ - ⌊a⌋₊) a b ha hab rfl
    dsimp only [Q, Φ] at h1; linarith
  intro m
  induction m with
  | zero =>
    intro a b ha hab hm
    have hfl_eq : ⌊b⌋₊ = ⌊a⌋₊ := by have := Nat.floor_mono hab; omega
    have hb_hi : b ≤ (⌊a⌋₊ : ℝ) + 1 := by rw [← hfl_eq]; exact (Nat.lt_floor_add_one b).le
    have hunit := abs_iterLogSum_scaled_sub_le_on_unit hr' hdef (Nat.le_floor ha)
      (Nat.floor_le (by linarith)) hab hb_hi
    dsimp only [Q, Φ]; linarith
  | succ m ih =>
    intro a b ha hab hm
    set k : ℕ := ⌊a⌋₊
    have hk2 : 2 ≤ k := Nat.le_floor ha
    have ha_lo : (k : ℝ) ≤ a := Nat.floor_le (by linarith)
    have ha_hi : a ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one a).le
    have hk1_le_b : (k : ℝ) + 1 ≤ b := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ ⌊b⌋₊)
      have h2 := h1.trans (Nat.floor_le (by linarith))
      push_cast at h2; exact h2
    have hstep1 := abs_iterLogSum_scaled_sub_le_on_unit hr' hdef hk2 ha_lo ha_hi le_rfl
    have hfl_k1 : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      have : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    have hstep2 := ih ((k : ℝ) + 1) b (by linarith) hk1_le_b (by rw [hfl_k1]; omega)
    have htri : |Q b - Q a| ≤ |Q b - Q ((k : ℝ) + 1)| + |Q ((k : ℝ) + 1) - Q a| := by
      rw [show Q b - Q a = (Q b - Q ((k : ℝ) + 1)) + (Q ((k : ℝ) + 1) - Q a) by ring]
      exact abs_add_le _ _
    dsimp only [Q, Φ] at htri hstep2 ⊢; linarith

private lemma exists_const_abs_logSum_sub_le
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ A : ℝ, ∃ K₀ > 0, ∀ x : ℝ, 2 ≤ x →
      |logSum f x - A * (Real.log x) ^ ξ| ≤
        K₀ * (Real.log x) ^ (ξ + 1 - min r (3 / 2)) := by
  obtain ⟨C₅, hC₅_pos, hdef⟩ := exists_abs_selberg_defect_le hf_nonneg hf_le hf hξ hr hprime
  set r' : ℝ := min r (3 / 2)
  have hr'_gt : 1 < r' := lt_min hr (by norm_num)
  let Q : ℝ → ℝ := fun t ↦ iterLogSum f t * (Real.log t) ^ (-(ξ + 1))
  have hQ_diff : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      |Q b - Q a| ≤ (C₅ / (r' - 1)) * (Real.log a) ^ (1 - r') := fun {a b} ha hab ↦ by
    have h1 := abs_iterLogSum_scaled_sub_le hr'_gt hdef ha hab
    have hnn : 0 ≤ (Real.log b) ^ (1 - r') := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hC₅_pos.le (by linarith)))
  have hlim_zero : Tendsto (fun n : ℕ ↦ (C₅ / (r' - 1)) * (Real.log ((n : ℝ) + 2)) ^ (1 - r'))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < r' - 1)).comp hlog).const_mul
      (C₅ / (r' - 1))
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  have hcauchy : CauchySeq (fun n : ℕ ↦ Q ((n : ℝ) + 2)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_zero) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hC₅_pos.le (by linarith))
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _))] at hlt
    rw [Real.dist_eq, abs_sub_comm]
    exact (hQ_diff hm2 hle).trans_lt hlt
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hQc : ∀ x : ℝ, 2 ≤ x → |Q x - c| ≤ (C₅ / (r' - 1)) * (Real.log x) ^ (1 - r') := by
    intro x hx
    rw [abs_sub_comm]
    refine le_of_tendsto (hc_lim.sub_const (Q x)).abs ?_
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    have hxn : x ≤ (n : ℝ) + 2 := by
      have h1 : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hn)
      linarith
    exact hQ_diff hx hxn
  set A : ℝ := (1 + ξ) * c
  set K₀ : ℝ := C₅ + (1 + ξ) * (C₅ / (r' - 1))
  refine ⟨A, K₀, by positivity, fun x hx ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hJ_sub : |iterLogSum f x - c * (Real.log x) ^ (ξ + 1)| ≤
      (C₅ / (r' - 1)) * (Real.log x) ^ (ξ + 2 - r') := by
    have hid : iterLogSum f x - c * (Real.log x) ^ (ξ + 1) =
        (Q x - c) * (Real.log x) ^ (ξ + 1) := by
      dsimp only [Q]
      rw [sub_mul, mul_assoc, ← Real.rpow_add hlog_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
    calc |Q x - c| * (Real.log x) ^ (ξ + 1)
        ≤ ((C₅ / (r' - 1)) * (Real.log x) ^ (1 - r')) * (Real.log x) ^ (ξ + 1) :=
          mul_le_mul_of_nonneg_right (hQc x hx) (Real.rpow_pos_of_pos hlog_pos _).le
      _ = (C₅ / (r' - 1)) * ((Real.log x) ^ (1 - r') * (Real.log x) ^ (ξ + 1)) := by ring
      _ = (C₅ / (r' - 1)) * (Real.log x) ^ (ξ + 2 - r') := by
          rw [← Real.rpow_add hlog_pos]; congr 2; ring
  have hcomb : |logSum f x * Real.log x - A * (Real.log x) ^ (ξ + 1)| ≤
      K₀ * (Real.log x) ^ (ξ + 2 - r') := by
    rw [show logSum f x * Real.log x - A * (Real.log x) ^ (ξ + 1) =
        (logSum f x * Real.log x - (1 + ξ) * iterLogSum f x) +
          (1 + ξ) * (iterLogSum f x - c * (Real.log x) ^ (ξ + 1)) by dsimp only [A]; ring]
    have htri : |(logSum f x * Real.log x - (1 + ξ) * iterLogSum f x) +
        (1 + ξ) * (iterLogSum f x - c * (Real.log x) ^ (ξ + 1))| ≤
        |logSum f x * Real.log x - (1 + ξ) * iterLogSum f x| +
          (1 + ξ) * |iterLogSum f x - c * (Real.log x) ^ (ξ + 1)| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + ξ)]
    calc |(logSum f x * Real.log x - (1 + ξ) * iterLogSum f x) +
            (1 + ξ) * (iterLogSum f x - c * (Real.log x) ^ (ξ + 1))|
        ≤ |logSum f x * Real.log x - (1 + ξ) * iterLogSum f x| +
            (1 + ξ) * |iterLogSum f x - c * (Real.log x) ^ (ξ + 1)| := htri
      _ ≤ C₅ * (Real.log x) ^ (ξ + 2 - r') +
            (1 + ξ) * ((C₅ / (r' - 1)) * (Real.log x) ^ (ξ + 2 - r')) :=
          add_le_add (hdef x hx) (mul_le_mul_of_nonneg_left hJ_sub (by linarith))
      _ = K₀ * (Real.log x) ^ (ξ + 2 - r') := by dsimp only [K₀]; ring
  have hmul : |logSum f x - A * (Real.log x) ^ ξ| * Real.log x ≤
      (K₀ * (Real.log x) ^ (ξ + 1 - r')) * Real.log x := by
    have hlhs : |logSum f x - A * (Real.log x) ^ ξ| * Real.log x =
        |logSum f x * Real.log x - A * (Real.log x) ^ (ξ + 1)| := by
      rw [← abs_of_pos hlog_pos, ← abs_mul, abs_of_pos hlog_pos]
      congr 1; rw [sub_mul, mul_assoc, Real.rpow_add hlog_pos, Real.rpow_one]
    have hrhs : (K₀ * (Real.log x) ^ (ξ + 1 - r')) * Real.log x =
        K₀ * (Real.log x) ^ (ξ + 2 - r') := by
      calc (K₀ * (Real.log x) ^ (ξ + 1 - r')) * Real.log x
          = K₀ * ((Real.log x) ^ (ξ + 1 - r') * (Real.log x) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = K₀ * (Real.log x) ^ (ξ + 2 - r') := by
            rw [← Real.rpow_add hlog_pos]; congr 2; ring
    rw [hlhs, hrhs]; exact hcomb
  exact le_of_mul_le_mul_right hmul hlog_pos

/-! ### Mellin Identification and Logarithmic Summatory Asymptotic -/

private lemma integrableOn_and_integral_Ioi_rpow_mul_log_rpow
    {η α : ℝ} (hη : 0 < η) (hα : -1 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 - η) * (Real.log t) ^ α) (Set.Ioi 1) ∧
    ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - η) * (Real.log t) ^ α =
      η ^ (-(α + 1)) * Real.Gamma (α + 1) := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (u / η)
  let φ' : ℝ → ℝ := fun u ↦ η⁻¹ * Real.exp (u / η)
  let g : ℝ → ℝ := fun t ↦ t ^ (-1 - η) * (Real.log t) ^ α
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, φ]
    refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr (div_pos hu hη), fun ht ↦
      ⟨η * Real.log t, mul_pos hη (Real.log_pos ht), by
        rw [mul_div_cancel_left₀ _ hη.ne', Real.exp_log (by linarith)]⟩⟩
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun _ _ _ _ h ↦
    (div_left_inj₀ hη.ne').mp (Real.exp_injective h)
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Set.Ioi 0) u := fun u _ ↦
    ((((hasDerivAt_id u).div_const η).exp).congr_deriv
      (by dsimp only [φ', id_eq]; ring)).hasDerivWithinAt
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      |φ' u| • g (φ u) = η ^ (-(α + 1)) * (Real.exp (-u) * u ^ ((α + 1) - 1)) := by
    intro u (hu : 0 < u)
    dsimp only [φ, φ', g]
    rw [smul_eq_mul, abs_of_pos (mul_pos (inv_pos.mpr hη) (Real.exp_pos _)), Real.log_exp,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.div_rpow hu.le hη.le,
      add_sub_cancel_right]
    have hexp : Real.exp (u / η) * Real.exp (u / η * (-1 - η)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; field_simp [hη.ne']; ring
    have hηpow : η⁻¹ * (η ^ α)⁻¹ = η ^ (-(α + 1)) := by
      rw [← Real.rpow_neg_one η, ← Real.rpow_neg hη.le, ← Real.rpow_add hη]; congr 1; ring
    calc η⁻¹ * Real.exp (u / η) * (Real.exp (u / η * (-1 - η)) * (u ^ α / η ^ α))
        = (η⁻¹ * (η ^ α)⁻¹) * ((Real.exp (u / η) * Real.exp (u / η * (-1 - η))) * u ^ α) := by
          rw [div_eq_mul_inv]; ring
      _ = η ^ (-(α + 1)) * (Real.exp (-u) * u ^ α) := by rw [hexp, hηpow]
  have hgam_int : IntegrableOn
      (fun u : ℝ ↦ η ^ (-(α + 1)) * (Real.exp (-u) * u ^ ((α + 1) - 1))) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (by linarith : 0 < α + 1)).const_mul _
  have hpull_int : IntegrableOn (fun u : ℝ ↦ |φ' u| • g (φ u)) (Set.Ioi 0) :=
    hgam_int.congr_fun (fun u hu ↦ (hcongr u hu).symm) measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · rw [← hφ_img]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj g).mpr hpull_int
  · calc ∫ t in Set.Ioi (1 : ℝ), g t
        = ∫ t in φ '' Set.Ioi (0 : ℝ), g t := by rw [hφ_img]
      _ = ∫ u in Set.Ioi (0 : ℝ), |φ' u| • g (φ u) :=
          integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
      _ = ∫ u in Set.Ioi (0 : ℝ), η ^ (-(α + 1)) * (Real.exp (-u) * u ^ ((α + 1) - 1)) :=
          setIntegral_congr_fun measurableSet_Ioi hcongr
      _ = η ^ (-(α + 1)) * Real.Gamma (α + 1) := by
          rw [integral_const_mul, ← Real.Gamma_eq_integral (by linarith : 0 < α + 1)]

private lemma mul_integral_Ioi_rpow_mul_logSum_eq_tsum
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    η * ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - η) * logSum f t =
      ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    if n = 0 then 0 else (Set.Ici (n : ℝ)).indicator (fun u ↦ (f n / (n : ℝ)) * u ^ (-1 - η)) t
  have hF_nn : ∀ n t, 0 ≤ F n t := fun n t ↦ by
    dsimp only [F]
    split_ifs with hn
    · exact le_rfl
    · exact Set.indicator_nonneg (fun u hu ↦ mul_nonneg (div_nonneg (hf_nonneg n) n.cast_nonneg)
        (Real.rpow_nonneg (n.cast_nonneg.trans hu) _)) t
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (1 : ℝ))) := fun n ↦ by
    dsimp only [F]
    split_ifs with hn
    · exact integrable_zero _ _ _
    · change IntegrableOn
        ((Set.Ici (n : ℝ)).indicator (fun u ↦ (f n / (n : ℝ)) * u ^ (-1 - η))) (Set.Ioi 1)
      rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
      have hbase : IntegrableOn (fun u : ℝ ↦ (f n / (n : ℝ)) * u ^ (-1 - η)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - η < -1) zero_lt_one).const_mul _
      exact hbase.mono_set Set.inter_subset_right
  have hF_eval : ∀ n : ℕ, ∫ t in Set.Ioi (1 : ℝ), F n t =
      η⁻¹ * (f n / (n : ℝ) ^ (1 + η)) := fun n ↦ by
    dsimp only [F]
    split_ifs with hn
    · subst hn; simp
    · rw [setIntegral_indicator measurableSet_Ici]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hset : ∫ t in Set.Ioi (1 : ℝ) ∩ Set.Ici (n : ℝ), (f n / (n : ℝ)) * t ^ (-1 - η) =
          ∫ t in Set.Ioi (n : ℝ), (f n / (n : ℝ)) * t ^ (-1 - η) := by
        rcases eq_or_lt_of_le hn1 with rfl | hgt
        · rw [Nat.cast_one, Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
        · have hge : (1 : ℝ) < n := by exact_mod_cast hgt
          rw [Set.inter_eq_right.mpr fun t ht ↦ hge.trans_le ht, integral_Ici_eq_integral_Ioi]
      rw [hset, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -1 - η < -1) hn_pos,
        show (-1 - η) + 1 = -η by ring, Real.rpow_neg hn_pos.le, Real.rpow_add hn_pos,
        Real.rpow_one]
      have hpow_ne : (n : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hn_pos η).ne'
      field_simp [hη.ne', hn_pos.ne', hpow_ne]
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (1 : ℝ), ‖F n t‖ := by
    have hnorm : ∀ n, ∫ t in Set.Ioi (1 : ℝ), ‖F n t‖ = η⁻¹ * (f n / (n : ℝ) ^ (1 + η)) := by
      intro n; rw [← hF_eval n]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ Real.norm_of_nonneg (hF_nn n t)
    simp_rw [hnorm]
    exact (summable_div_rpow_one_add hf_nonneg hf_le hη).mul_left η⁻¹
  have htsum_eq : ∀ t ∈ Set.Ioi (1 : ℝ), ∑' n : ℕ, F n t = t ^ (-1 - η) * logSum f t := by
    intro t (ht : 1 < t)
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊t⌋₊)]
    · rw [logSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_le : (n : ℝ) ≤ t :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
      dsimp only [F]
      rw [ite_eq_right (by omega), Set.indicator_of_mem (Set.mem_Ici.mpr hn_le)]; ring
    · intro n hn
      dsimp only [F]
      by_cases hn0 : n = 0
      · rw [ite_eq_left hn0]
      · rw [ite_eq_right hn0]
        have hgt : ⌊t⌋₊ < n := by
          simp only [Finset.mem_Icc, not_and, not_le] at hn
          exact hn (Nat.one_le_iff_ne_zero.mpr hn0)
        exact Set.indicator_of_notMem
          (not_le.mpr ((Nat.lt_floor_add_one t).trans_le (by exact_mod_cast hgt))) _
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hint_eq : ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - η) * logSum f t =
      η⁻¹ * ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := by
    calc ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - η) * logSum f t
        = ∫ t in Set.Ioi (1 : ℝ), ∑' n : ℕ, F n t :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (htsum_eq t ht).symm
      _ = ∑' n : ℕ, ∫ t in Set.Ioi (1 : ℝ), F n t := hswap.symm
      _ = ∑' n : ℕ, η⁻¹ * (f n / (n : ℝ) ^ (1 + η)) := by simp_rw [hF_eval]
      _ = η⁻¹ * ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := tsum_mul_left
  rw [hint_eq, mul_inv_cancel_left₀ hη.ne']

private lemma tendsto_rpow_mul_tsum_of_logSum_asymp
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {ξ r' A K₀ B₀ : ℝ} (hξ : 0 < ξ) (hr'1 : 1 < r') (hr'2 : r' ≤ 3 / 2)
    (hK₀_pos : 0 < K₀) (hB₀_pos : 0 < B₀)
    (hB₀ : ∀ x : ℝ, 2 ≤ x → logSum f x ≤ B₀ * (Real.log x) ^ ξ)
    (hA : ∀ x : ℝ, 2 ≤ x → |logSum f x - A * (Real.log x) ^ ξ| ≤
      K₀ * (Real.log x) ^ (ξ + 1 - r')) :
    Tendsto (fun η : ℝ ↦ η ^ ξ * ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η))
      (𝓝[>] 0) (𝓝 (A * Real.Gamma (ξ + 1))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M₁ : ℝ := 2 + |A| * (Real.log 2) ^ ξ
  set M₂ : ℝ := K₀ * Real.Gamma (ξ + 2 - r')
  have hpow_zero : ∀ α : ℝ, 0 < α → Tendsto (fun η : ℝ ↦ η ^ α) (𝓝[>] 0) (𝓝 0) := fun α hα ↦ by
    have h : Tendsto (fun η : ℝ ↦ η ^ α) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [Real.zero_rpow hα.ne'] at h
  have hzero : Tendsto (fun η : ℝ ↦ M₁ * η ^ (ξ + 1) + M₂ * η ^ (r' - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hpow_zero (ξ + 1) (by linarith)).const_mul M₁
    have h2 := (hpow_zero (r' - 1) (by linarith)).const_mul M₂
    simpa only [mul_zero, add_zero] using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  obtain ⟨hInt_main, hEval_main⟩ :=
    integrableOn_and_integral_Ioi_rpow_mul_log_rpow hη (by linarith : -1 < ξ)
  obtain ⟨hInt_err, hEval_err⟩ :=
    integrableOn_and_integral_Ioi_rpow_mul_log_rpow hη (by linarith : -1 < ξ + 1 - r')
  have hInt_S : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - η) * logSum f t) (Set.Ioi 1) := by
    have hmaj : IntegrableOn
        (fun t : ℝ ↦ 2 * t ^ (-1 - η) + B₀ * (t ^ (-1 - η) * (Real.log t) ^ ξ)) (Set.Ioi 1) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - η < -1) zero_lt_one).const_mul 2).add
        (hInt_main.const_mul B₀)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-1 - η) * logSum f t)
        (volume.restrict (Set.Ioi 1)) :=
      ((ContinuousOn.rpow_const continuousOn_id fun t (ht : 1 < t) ↦
        Or.inl (by dsimp only [id_eq]; linarith)).aestronglyMeasurable measurableSet_Ioi).mul
        (measurable_logSum f).aestronglyMeasurable
    refine hmaj.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦ ?_)
    have hpow_nn : 0 ≤ t ^ (-1 - η) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (mul_nonneg hpow_nn (logSum_nonneg hf_nonneg t))]
    have hS_bd : logSum f t ≤ 2 + B₀ * (Real.log t) ^ ξ := by
      rcases lt_or_ge t 2 with ht2 | ht2
      · have h1 := (logSum_le_self hf_le (by linarith)).trans ht2.le
        have h2 : 0 ≤ B₀ * (Real.log t) ^ ξ :=
          mul_nonneg hB₀_pos.le (Real.rpow_nonneg (Real.log_pos ht).le ξ)
        linarith
      · linarith [hB₀ t ht2]
    exact (mul_le_mul_of_nonneg_left hS_bd hpow_nn).trans_eq (by ring)
  let D : ℝ → ℝ := fun t ↦ t ^ (-1 - η) * (logSum f t - A * (Real.log t) ^ ξ)
  have hD_int : IntegrableOn D (Set.Ioi 1) := by
    have heq : D = fun t ↦ t ^ (-1 - η) * logSum f t - A * (t ^ (-1 - η) * (Real.log t) ^ ξ) := by
      ext t; dsimp only [D]; ring
    rw [heq]; exact hInt_S.sub (hInt_main.const_mul A)
  have hdiff_eq : η ^ ξ * (∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)) - A * Real.Gamma (ξ + 1) =
      η ^ (ξ + 1) * ∫ t in Set.Ioi (1 : ℝ), D t := by
    rw [← mul_integral_Ioi_rpow_mul_logSum_eq_tsum hf_nonneg hf_le hη]
    have hη_exp : η ^ ξ * η = η ^ (ξ + 1) := by rw [Real.rpow_add hη, Real.rpow_one]
    have hmain_eq : A * Real.Gamma (ξ + 1) =
        η ^ (ξ + 1) * ∫ t in Set.Ioi (1 : ℝ), A * (t ^ (-1 - η) * (Real.log t) ^ ξ) := by
      rw [integral_const_mul, hEval_main]
      have hcancel : η ^ (ξ + 1) * η ^ (-(ξ + 1)) = 1 := by
        rw [← Real.rpow_add hη, add_neg_cancel, Real.rpow_zero]
      calc A * Real.Gamma (ξ + 1)
          = (η ^ (ξ + 1) * η ^ (-(ξ + 1))) * (A * Real.Gamma (ξ + 1)) := by rw [hcancel, one_mul]
        _ = η ^ (ξ + 1) * (A * (η ^ (-(ξ + 1)) * Real.Gamma (ξ + 1))) := by ring
    have hsub_int : (∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - η) * logSum f t) -
        (∫ t in Set.Ioi (1 : ℝ), A * (t ^ (-1 - η) * (Real.log t) ^ ξ)) =
        ∫ t in Set.Ioi (1 : ℝ), D t := by
      rw [← integral_sub hInt_S (hInt_main.const_mul A)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [D]; ring
    rw [← mul_assoc, hη_exp, hmain_eq, ← mul_sub, hsub_int]
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), D t =
      (∫ t in Set.Ioc (1 : ℝ) 2, D t) + ∫ t in Set.Ioi (2 : ℝ), D t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hD_int.mono_set Set.Ioc_subset_Ioi_self)
        (hD_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
  have hI1 : |∫ t in Set.Ioc (1 : ℝ) 2, D t| ≤ M₁ := by
    have hmaj1 : IntegrableOn (fun _ : ℝ ↦ M₁) (Set.Ioc 1 2) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hbd1 := norm_integral_le_of_norm_le (f := D) hmaj1
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hpow_le : t ^ (-1 - η) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith)
        have hlog_le : (Real.log t) ^ ξ ≤ (Real.log 2) ^ ξ :=
          Real.rpow_le_rpow (Real.log_pos ht.1).le (Real.log_le_log ht_pos ht.2) hξ.le
        rw [Real.norm_eq_abs]; dsimp only [D]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
        calc t ^ (-1 - η) * |logSum f t - A * (Real.log t) ^ ξ|
            ≤ 1 * (|logSum f t| + |A * (Real.log t) ^ ξ|) :=
              mul_le_mul hpow_le (abs_sub _ _) (abs_nonneg _) zero_le_one
          _ = logSum f t + |A| * (Real.log t) ^ ξ := by
              rw [one_mul, abs_of_nonneg (logSum_nonneg hf_nonneg t), abs_mul,
                abs_of_nonneg (Real.rpow_nonneg (Real.log_pos ht.1).le ξ)]
          _ ≤ 2 + |A| * (Real.log 2) ^ ξ :=
              add_le_add ((logSum_le_self hf_le ht_pos.le).trans ht.2)
                (mul_le_mul_of_nonneg_left hlog_le (abs_nonneg A)))
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by norm_num)] at hbd1
    linarith
  have hI2 : |∫ t in Set.Ioi (2 : ℝ), D t| ≤
      K₀ * (η ^ (-(ξ + 2 - r')) * Real.Gamma (ξ + 2 - r')) := by
    have hmaj2 := (hInt_err.mono_set (Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))).const_mul K₀
    have hbd2 := norm_integral_le_of_norm_le (f := D) hmaj2
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 2 < t) ↦ by
        have hpow_nn : 0 ≤ t ^ (-1 - η) := Real.rpow_nonneg (by linarith) _
        rw [Real.norm_eq_abs]; dsimp only [D]; rw [abs_mul, abs_of_nonneg hpow_nn]
        exact (mul_le_mul_of_nonneg_left (hA t ht.le) hpow_nn).trans_eq (by ring))
    rw [Real.norm_eq_abs, integral_const_mul] at hbd2
    have hmono := setIntegral_mono_set hInt_err
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_pos ht).le _))
      (Eventually.of_forall (Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2)))
    rw [hEval_err, show ξ + 1 - r' + 1 = ξ + 2 - r' by ring] at hmono
    exact hbd2.trans (mul_le_mul_of_nonneg_left hmono hK₀_pos.le)
  rw [Real.norm_eq_abs, hdiff_eq, hsplit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη _)]
  have hη_comb : η ^ (ξ + 1) * (K₀ * (η ^ (-(ξ + 2 - r')) * Real.Gamma (ξ + 2 - r'))) =
      M₂ * η ^ (r' - 1) := by
    have hexp : η ^ (ξ + 1) * η ^ (-(ξ + 2 - r')) = η ^ (r' - 1) := by
      rw [← Real.rpow_add hη]; congr 1; ring
    dsimp only [M₂]
    calc η ^ (ξ + 1) * (K₀ * (η ^ (-(ξ + 2 - r')) * Real.Gamma (ξ + 2 - r')))
        = K₀ * Real.Gamma (ξ + 2 - r') * (η ^ (ξ + 1) * η ^ (-(ξ + 2 - r'))) := by ring
      _ = K₀ * Real.Gamma (ξ + 2 - r') * η ^ (r' - 1) := by rw [hexp]
  calc η ^ (ξ + 1) * |(∫ t in Set.Ioc (1 : ℝ) 2, D t) + ∫ t in Set.Ioi (2 : ℝ), D t|
      ≤ η ^ (ξ + 1) * (M₁ + K₀ * (η ^ (-(ξ + 2 - r')) * Real.Gamma (ξ + 2 - r'))) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hI1 hI2))
          (Real.rpow_pos_of_pos hη _).le
    _ = M₁ * η ^ (ξ + 1) + M₂ * η ^ (r' - 1) := by
        rw [mul_add, mul_comm (η ^ (ξ + 1)) M₁, hη_comb]

/-- Quantitative logarithmic summatory asymptotic for bounded completely multiplicative functions:
if `0 ≤ f n ≤ 1`, `f` is completely multiplicative,
`∑_{p ≤ x} f p = ξ x / log x + O(x / (log x)^r)` with `ξ > 0` and `r > 1`, and the ordered Euler
product `∏_{p ≤ x} eulerRatio f ξ p` converges to `P`, then
`∑_{1 ≤ n ≤ x} f n / n = (P / Γ(ξ + 1)) (log x)^ξ + O((log x)^(ξ + 1 - min r (3 / 2)))`
for all `x ≥ 2`. -/
theorem exists_abs_sum_div_sub_rpow_le
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r))
    {P : ℝ}
    (hP : Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p)
      Filter.atTop (𝓝 P)) :
    ∃ K₀ > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) -
          (P / Real.Gamma (ξ + 1)) * (Real.log x) ^ ξ| ≤
        K₀ * (Real.log x) ^ (ξ + 1 - min r (3 / 2)) := by
  obtain ⟨A, K₀, hK₀_pos, hA⟩ := exists_const_abs_logSum_sub_le hf_nonneg hf_le hf hξ hr hprime
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_logSum_le_rpow hf_nonneg hf_le hf hξ hr hprime
  have hlim_P := tendsto_rpow_mul_tsum_div_rpow hf_nonneg hf_le hf hξ hr hprime hP
  have hlim_A := tendsto_rpow_mul_tsum_of_logSum_asymp hf_nonneg hf_le hξ
    (lt_min hr (by norm_num)) (min_le_right r (3 / 2)) hK₀_pos hB₀_pos hB₀ hA
  have hAP : A * Real.Gamma (ξ + 1) = P := tendsto_nhds_unique hlim_A hlim_P
  have hA_eq : A = P / Real.Gamma (ξ + 1) :=
    eq_div_of_mul_eq (Real.Gamma_pos_of_pos (by linarith)).ne' hAP
  rw [hA_eq] at hA
  exact ⟨K₀, hK₀_pos, hA⟩

/-! ### Main Wirsing–Odoni Asymptotic -/

private lemma tendsto_logSum_div_rpow
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r))
    {P : ℝ}
    (hP : Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p)
      Filter.atTop (𝓝 P)) :
    Tendsto (fun x : ℝ ↦ logSum f x / (Real.log x) ^ ξ)
      atTop (𝓝 (P / Real.Gamma (ξ + 1))) := by
  obtain ⟨K₀, _, hK₀⟩ := exists_abs_sum_div_sub_rpow_le hf_nonneg hf_le hf hξ hr hprime hP
  set r' : ℝ := min r (3 / 2)
  have hr'_gt : 1 < r' := lt_min hr (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun x : ℝ ↦ K₀ * (Real.log x) ^ (1 - r')) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < r' - 1)).comp
      Real.tendsto_log_atTop).const_mul K₀
    rw [mul_zero] at h0
    exact h0.congr fun x ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow_pos : 0 < (Real.log x) ^ ξ := Real.rpow_pos_of_pos hlog_pos ξ
  rw [Real.norm_eq_abs, show logSum f x / (Real.log x) ^ ξ - P / Real.Gamma (ξ + 1) =
      (logSum f x - (P / Real.Gamma (ξ + 1)) * (Real.log x) ^ ξ) / (Real.log x) ^ ξ by
    field_simp [hpow_pos.ne'], abs_div, abs_of_pos hpow_pos]
  calc |logSum f x - (P / Real.Gamma (ξ + 1)) * (Real.log x) ^ ξ| / (Real.log x) ^ ξ
      ≤ (K₀ * (Real.log x) ^ (ξ + 1 - r')) / (Real.log x) ^ ξ :=
        div_le_div_of_nonneg_right (hK₀ x hx) hpow_pos.le
    _ = K₀ * (Real.log x) ^ (1 - r') := by
        rw [mul_div_assoc, ← Real.rpow_sub hlog_pos]; congr 2; ring

private lemma tendsto_logSum_div_const_div_rpow
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r))
    {P : ℝ}
    (hP : Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p)
      Filter.atTop (𝓝 P))
    {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun x : ℝ ↦ logSum f (x / Y) / (Real.log x) ^ ξ)
      atTop (𝓝 (P / Real.Gamma (ξ + 1))) := by
  have h1 := (tendsto_logSum_div_rpow hf_nonneg hf_le hf hξ hr hprime hP).comp
    (tendsto_id.atTop_div_const hY)
  have hratio : Tendsto (fun x : ℝ ↦ (Real.log (x / Y) / Real.log x) ^ ξ) atTop (𝓝 1) := by
    have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (x / Y) / Real.log x) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 - Real.log Y / Real.log x) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.log_div (by linarith) hY.ne', sub_div, div_self (Real.log_pos (by linarith)).ne']
    have hpow := (Real.continuousAt_rpow_const 1 ξ (Or.inl one_ne_zero)).tendsto.comp hlog_ratio
    rwa [Real.one_rpow] at hpow
  have hprod := h1.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 * Y))] with x hx
  dsimp only [Function.comp_apply, id_eq]
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxY : 2 ≤ x / Y := (le_div_iff₀ hY).mpr ((le_max_right _ _).trans hx)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogxY_pos : 0 < Real.log (x / Y) := Real.log_pos (by linarith)
  rw [Real.div_rpow hlogxY_pos.le hlogx_pos.le]
  field_simp [(Real.rpow_pos_of_pos hlogxY_pos ξ).ne', (Real.rpow_pos_of_pos hlogx_pos ξ).ne']

private lemma abs_sum_Icc_mul_log_sub_le
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ δ Y x : ℝ} (hY2 : 2 ≤ Y) (hx2Y : 2 * Y ≤ x)
    (hY_vm : ∀ t : ℝ, Y ≤ t → |(∑ m ∈ Finset.Icc 1 ⌊t⌋₊, f m * Λ m) - ξ * t| ≤ δ * t) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) - ξ * x * logSum f (x / Y)| ≤
      δ * x * logSum f (x / Y) +
        (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, Λ m) * x * (logSum f x - logSum f (x / Y)) := by
  have hY_pos : 0 < Y := by linarith
  have hx_pos : 0 < x := by linarith
  set C_Y : ℝ := ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, Λ m
  have hCY_nn : 0 ≤ C_Y := Finset.sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hfl_le : ⌊x / Y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self hx_pos.le (by linarith))
  have hfl_ge1 : 1 ≤ ⌊x / Y⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hY_pos]; linarith)
  have hIcc_split : ∀ g : ℕ → ℝ,
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, g d =
        (∑ d ∈ Finset.Icc 1 ⌊x / Y⌋₊, g d) + ∑ d ∈ Finset.Ioc ⌊x / Y⌋₊ ⌊x⌋₊, g d := fun g ↦ by
    have h1 : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊x / Y⌋₊ ∪ Finset.Ioc ⌊x / Y⌋₊ ⌊x⌋₊ := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊x / Y⌋₊) (Finset.Ioc ⌊x / Y⌋₊ ⌊x⌋₊) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [h1, Finset.sum_union hdisj]
  have hhead : |(∑ d ∈ Finset.Icc 1 ⌊x / Y⌋₊,
      f d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m) - ξ * x * logSum f (x / Y)| ≤
      δ * x * logSum f (x / Y) := by
    have hmain_eq : ξ * x * logSum f (x / Y) =
        ∑ d ∈ Finset.Icc 1 ⌊x / Y⌋₊, f d * (ξ * (x / (d : ℝ))) := by
      rw [logSum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmain_eq, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x / Y⌋₊,
            |f d * ((∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m) - ξ * (x / (d : ℝ)))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring)
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x / Y⌋₊, f d * (δ * (x / (d : ℝ))) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hd_le : (d : ℝ) ≤ x / Y :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans
              (Nat.floor_le (div_nonneg hx_pos.le hY_pos.le))
          have hY_le : Y ≤ x / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos, mul_comm]; exact (le_div_iff₀ hY_pos).mp hd_le
          rw [abs_mul, abs_of_nonneg (hf_nonneg d)]
          exact mul_le_mul_of_nonneg_left (hY_vm (x / (d : ℝ)) hY_le) (hf_nonneg d)
      _ = δ * x * logSum f (x / Y) := by
          rw [logSum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htail : |∑ d ∈ Finset.Ioc ⌊x / Y⌋₊ ⌊x⌋₊,
      f d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m| ≤
      C_Y * x * (logSum f x - logSum f (x / Y)) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hf_nonneg d)
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hf_nonneg m) vonMangoldt_nonneg))]
    have hdiff_S : logSum f x - logSum f (x / Y) =
        ∑ d ∈ Finset.Ioc ⌊x / Y⌋₊ ⌊x⌋₊, f d / (d : ℝ) := by
      have hsp := hIcc_split (fun d ↦ f d / (d : ℝ)); dsimp only [logSum]; linarith
    rw [hdiff_S, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_gt : ⌊x / Y⌋₊ < d := (Finset.mem_Ioc.mp hd).1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd_le_x : (d : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hx_pos.le)
    have hxd_lt_Y : x / (d : ℝ) < Y := by
      have hxY_lt : x / Y < (d : ℝ) :=
        (Nat.lt_floor_add_one (x / Y)).trans_le (by exact_mod_cast hd_gt)
      rw [div_lt_iff₀ hd_pos, mul_comm]; exact (div_lt_iff₀ hY_pos).mp hxY_lt
    have hinner : ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m ≤ C_Y :=
      (Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_left vonMangoldt_nonneg (hf_le m)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.floor_mono hxd_lt_Y.le))
          (fun _ _ _ ↦ vonMangoldt_nonneg))
    have hfd_le : f d ≤ x * (f d / (d : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hd_pos]
      exact (mul_le_mul_of_nonneg_left hd_le_x (hf_nonneg d)).trans_eq (mul_comm _ _)
    calc f d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f m * Λ m
        ≤ f d * C_Y := mul_le_mul_of_nonneg_left hinner (hf_nonneg d)
      _ ≤ (x * (f d / (d : ℝ))) * C_Y := mul_le_mul_of_nonneg_right hfd_le hCY_nn
      _ = C_Y * x * (f d / (d : ℝ)) := by ring
  rw [sum_Icc_mul_log_eq hf hx_pos.le, hIcc_split, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hhead htail)

private lemma tendsto_sum_Icc_mul_log_div
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r))
    {P : ℝ}
    (hP : Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p)
      Filter.atTop (𝓝 P)) :
    Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) /
        (x * (Real.log x) ^ ξ))
      atTop (𝓝 (P / Real.Gamma ξ)) := by
  obtain ⟨P', hP'_pos, hP'⟩ :=
    exists_pos_tendsto_prod_primesLE_eulerRatio hf_nonneg hf_le hξ hr hprime
  have hP_pos : 0 < P := by rwa [tendsto_nhds_unique hP hP']
  have hgam_pos : 0 < Real.Gamma ξ := Real.Gamma_pos_of_pos hξ
  have hgam1_pos : 0 < Real.Gamma (ξ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hxi_gam : ξ * (P / Real.Gamma (ξ + 1)) = P / Real.Gamma ξ := by
    rw [Real.Gamma_add_one hξ.ne']; field_simp [hξ.ne', hgam_pos.ne']
  have hS_lim := tendsto_logSum_div_rpow hf_nonneg hf_le hf hξ hr hprime hP
  have hVM := tendsto_inv_mul_sum_Icc_mul_vonMangoldt hf_nonneg hf_le hξ hr hprime
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L0 : ℝ := P / Real.Gamma (ξ + 1)
  have hL0_pos : 0 < L0 := div_pos hP_pos hgam1_pos
  set δ : ℝ := ε / (2 * (L0 + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp hVM) δ hδ_pos
  set Y : ℝ := max 2 Y₀
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hY_vm : ∀ t : ℝ, Y ≤ t → |(∑ m ∈ Finset.Icc 1 ⌊t⌋₊, f m * Λ m) - ξ * t| ≤ δ * t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have h1 := (hY₀ t ((le_max_right 2 Y₀).trans ht)).le
    rw [Real.dist_eq] at h1
    rw [show (∑ m ∈ Finset.Icc 1 ⌊t⌋₊, f m * Λ m) - ξ * t =
        t * (t⁻¹ * (∑ m ∈ Finset.Icc 1 ⌊t⌋₊, f m * Λ m) - ξ) by field_simp [ht_pos.ne'],
      abs_mul, abs_of_pos ht_pos]
    exact (mul_le_mul_of_nonneg_left h1 ht_pos.le).trans_eq (by ring)
  set C_Y : ℝ := ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, Λ m
  have hSY_lim :=
    tendsto_logSum_div_const_div_rpow hf_nonneg hf_le hf hξ hr hprime hP (by linarith : 0 < Y)
  have hrhs_lim : Tendsto (fun x : ℝ ↦
      δ * (logSum f (x / Y) / (Real.log x) ^ ξ) +
      C_Y * ((logSum f x - logSum f (x / Y)) / (Real.log x) ^ ξ) +
      ξ * |logSum f (x / Y) / (Real.log x) ^ ξ - L0|) atTop (𝓝 (δ * L0)) := by
    have h2 : Tendsto (fun x : ℝ ↦ C_Y * ((logSum f x - logSum f (x / Y)) / (Real.log x) ^ ξ))
        atTop (𝓝 0) := by
      have h0 := (hS_lim.sub hSY_lim).const_mul C_Y
      rw [sub_self, mul_zero] at h0
      exact h0.congr fun x ↦ by rw [sub_div]
    have h3 : Tendsto (fun x : ℝ ↦ ξ * |logSum f (x / Y) / (Real.log x) ^ ξ - L0|)
        atTop (𝓝 0) := by
      simpa only [L0, sub_self, abs_zero, mul_zero] using ((hSY_lim.sub_const L0).abs).const_mul ξ
    simpa only [add_zero] using ((hSY_lim.const_mul δ).add h2).add h3
  have hδL0_lt : δ * L0 < ε := by
    dsimp only [δ]
    calc ε / (2 * (L0 + 1)) * L0 = ε * (L0 / (2 * (L0 + 1))) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := mul_one ε
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hrhs_lim.eventually (gt_mem_nhds hδL0_lt))
  refine ⟨max (max 2 (2 * Y)) X₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := ((le_max_left 2 (2 * Y)).trans (le_max_left _ _)).trans hx
  have hx2Y : 2 * Y ≤ x := ((le_max_right 2 (2 * Y)).trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow_pos : 0 < (Real.log x) ^ ξ := Real.rpow_pos_of_pos hlogx_pos ξ
  have hden_pos : 0 < x * (Real.log x) ^ ξ := mul_pos hx_pos hpow_pos
  have hmain_bd := abs_sum_Icc_mul_log_sub_le hf_nonneg hf_le hf hY2 hx2Y hY_vm
  have hdiv_bd : |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) / (x * (Real.log x) ^ ξ) -
      ξ * (logSum f (x / Y) / (Real.log x) ^ ξ)| ≤
      δ * (logSum f (x / Y) / (Real.log x) ^ ξ) +
      C_Y * ((logSum f x - logSum f (x / Y)) / (Real.log x) ^ ξ) := by
    rw [show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) / (x * (Real.log x) ^ ξ) -
        ξ * (logSum f (x / Y) / (Real.log x) ^ ξ) =
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) - ξ * x * logSum f (x / Y)) /
          (x * (Real.log x) ^ ξ) by field_simp [hx_pos.ne', hpow_pos.ne'],
      abs_div, abs_of_pos hden_pos]
    exact (div_le_div_of_nonneg_right hmain_bd hden_pos.le).trans_eq
      (by dsimp only [C_Y]; field_simp [hx_pos.ne', hpow_pos.ne'])
  rw [Real.dist_eq, show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) /
      (x * (Real.log x) ^ ξ) - P / Real.Gamma ξ =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) / (x * (Real.log x) ^ ξ) -
        ξ * (logSum f (x / Y) / (Real.log x) ^ ξ)) +
      ξ * (logSum f (x / Y) / (Real.log x) ^ ξ - L0) by rw [← hxi_gam]; dsimp only [L0]; ring]
  refine ((abs_add_le _ _).trans ?_).trans_lt (hX₀ x ((le_max_right _ _).trans hx))
  rw [abs_mul, abs_of_pos hξ]
  exact add_le_add hdiv_bd le_rfl

/-- Wirsing–Odoni asymptotic for bounded completely multiplicative functions: if `0 ≤ f n ≤ 1`,
`f` is completely multiplicative, `∑_{p ≤ x} f p = ξ x / log x + O(x / (log x)^r)` with `ξ > 0`
and `r > 1`, and the ordered Euler product `∏_{p ≤ x} eulerRatio f ξ p` converges to `P`, then
`(∑_{1 ≤ n ≤ x} f n) / (x * (log x)^(ξ - 1)) → P / Γ(ξ)` as `x → ∞`. -/
theorem tendsto_sum_Icc_div_mul_log_rpow
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r))
    {P : ℝ}
    (hP : Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p)
      Filter.atTop (𝓝 P)) :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / (x * (Real.log x) ^ (ξ - 1)))
      Filter.atTop (𝓝 (P / Real.Gamma ξ)) := by
  obtain ⟨P', hP'_pos, hP'⟩ :=
    exists_pos_tendsto_prod_primesLE_eulerRatio hf_nonneg hf_le hξ hr hprime
  have hP_pos : 0 < P := by rwa [tendsto_nhds_unique hP hP']
  set ℓ : ℝ := P / Real.Gamma ξ
  have hℓ_pos : 0 < ℓ := div_pos hP_pos (Real.Gamma_pos_of_pos hξ)
  have hL := tendsto_sum_Icc_mul_log_div hf_nonneg hf_le hf hξ hr hprime hP
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℝ), hL.eventually (lt_mem_nhds ha)] with x hx hLa
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hL_le : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ) ≤
        Real.log x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn_le : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx_pos.le)
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hn_pos hn_le) (hf_nonneg n)).trans_eq
        (mul_comm _ _)
    have hpow_eq : (Real.log x) ^ ξ = Real.log x * (Real.log x) ^ (ξ - 1) := by
      calc (Real.log x) ^ ξ = (Real.log x) ^ (1 + (ξ - 1)) := by congr 1; ring
        _ = Real.log x * (Real.log x) ^ (ξ - 1) := by rw [Real.rpow_add hlogx_pos, Real.rpow_one]
    have hden_pos : 0 < x * (Real.log x) ^ ξ := mul_pos hx_pos (Real.rpow_pos_of_pos hlogx_pos ξ)
    refine hLa.trans_le ((div_le_div_of_nonneg_right hL_le hden_pos.le).trans_eq ?_)
    rw [hpow_eq]
    field_simp [hx_pos.ne', hlogx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos (ξ - 1)).ne']
  · have hb_pos : 0 < b := hℓ_pos.trans hb
    set δ : ℝ := min (1 / 4) ((b - ℓ) / (2 * b))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have h1δ_pos : 0 < 1 - δ := by linarith [min_le_left (1 / 4) ((b - ℓ) / (2 * b))]
    have hlim_lt : (1 - δ)⁻¹ * ℓ < b := by
      rw [inv_mul_lt_iff₀ h1δ_pos]
      have hδ_le : δ ≤ (b - ℓ) / (2 * b) := min_le_right _ _
      have h1 : (b + ℓ) / (2 * b) ≤ 1 - δ := by
        have : 1 - (b - ℓ) / (2 * b) = (b + ℓ) / (2 * b) := by field_simp [hb_pos.ne']; ring
        linarith
      have h2 : (b + ℓ) / (2 * b) * b = (b + ℓ) / 2 := by field_simp [hb_pos.ne']
      nlinarith
    have hsmall : Tendsto (fun x : ℝ ↦ x ^ (-δ) * (Real.log x) ^ (1 - ξ)) atTop (𝓝 0) := by
      refine (isLittleO_log_rpow_rpow_atTop (1 - ξ) hδ_pos).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_neg hx.le, div_eq_inv_mul]
    have hupper_lim : Tendsto (fun x : ℝ ↦
        x ^ (-δ) * (Real.log x) ^ (1 - ξ) +
        (1 - δ)⁻¹ * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) /
          (x * (Real.log x) ^ ξ))) atTop (𝓝 ((1 - δ)⁻¹ * ℓ)) := by
      simpa only [zero_add] using hsmall.add (hL.const_mul (1 - δ)⁻¹)
    filter_upwards [eventually_ge_atTop (2 : ℝ), hupper_lim.eventually (gt_mem_nhds hlim_lt)]
      with x hx hup
    have hx_pos : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    set N₁ : ℕ := ⌊x ^ (1 - δ)⌋₊
    have hN₁_ge1 : 1 ≤ N₁ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hx1 h1δ_pos.le)
    have hN₁_le : N₁ ≤ ⌊x⌋₊ := Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1 - δ ≤ 1)).trans_eq (Real.rpow_one x))
    have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n =
        (∑ n ∈ Finset.Icc 1 N₁, f n) + ∑ n ∈ Finset.Ioc N₁ ⌊x⌋₊, f n := by
      have h1 : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 N₁ ∪ Finset.Ioc N₁ ⌊x⌋₊ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 N₁) (Finset.Ioc N₁ ⌊x⌋₊) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [h1, Finset.sum_union hdisj]
    have hpart1 : ∑ n ∈ Finset.Icc 1 N₁, f n ≤ x ^ (1 - δ) := by
      calc ∑ n ∈ Finset.Icc 1 N₁, f n ≤ ∑ _n ∈ Finset.Icc 1 N₁, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ hf_le n
        _ = (N₁ : ℝ) := by simp
        _ ≤ x ^ (1 - δ) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
    have hpart2 : ∑ n ∈ Finset.Ioc N₁ ⌊x⌋₊, f n ≤
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) / ((1 - δ) * Real.log x) := by
      rw [le_div_iff₀ (mul_pos h1δ_pos hlogx_pos), mul_comm, Finset.mul_sum]
      calc ∑ n ∈ Finset.Ioc N₁ ⌊x⌋₊, ((1 - δ) * Real.log x) * f n
          ≤ ∑ n ∈ Finset.Ioc N₁ ⌊x⌋₊, f n * Real.log (n : ℝ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hxδ_lt : x ^ (1 - δ) < (n : ℝ) :=
              (Nat.lt_floor_add_one (x ^ (1 - δ))).trans_le
                (by exact_mod_cast (Finset.mem_Ioc.mp hn).1)
            have hlog_le : (1 - δ) * Real.log x ≤ Real.log (n : ℝ) := by
              rw [← Real.log_rpow hx_pos]
              exact Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hxδ_lt.le
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog_le (hf_nonneg n)
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn ↦ Finset.mem_Icc.mpr
                ⟨le_of_lt (lt_of_le_of_lt hN₁_ge1 (Finset.mem_Ioc.mp hn).1),
                  (Finset.mem_Ioc.mp hn).2⟩)
              (fun n hn _ ↦ mul_nonneg (hf_nonneg n)
                (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1)))
    have hden_pos : 0 < x * (Real.log x) ^ (ξ - 1) :=
      mul_pos hx_pos (Real.rpow_pos_of_pos hlogx_pos _)
    have hpow1 : x ^ (1 - δ) / (x * (Real.log x) ^ (ξ - 1)) =
        x ^ (-δ) * (Real.log x) ^ (1 - ξ) := by
      have hx1δ : x ^ (1 - δ) = x * x ^ (-δ) := by
        rw [show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hx_pos, Real.rpow_one]
      have hlog1ξ : ((Real.log x) ^ (ξ - 1))⁻¹ = (Real.log x) ^ (1 - ξ) := by
        rw [← Real.rpow_neg hlogx_pos.le]; congr 1; ring
      rw [hx1δ, div_eq_mul_inv, mul_inv, hlog1ξ]; field_simp [hx_pos.ne']
    have hpow2 : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) / ((1 - δ) * Real.log x)) /
        (x * (Real.log x) ^ (ξ - 1)) =
        (1 - δ)⁻¹ * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) /
          (x * (Real.log x) ^ ξ)) := by
      have hpow_eq : (Real.log x) ^ ξ = Real.log x * (Real.log x) ^ (ξ - 1) := by
        calc (Real.log x) ^ ξ = (Real.log x) ^ (1 + (ξ - 1)) := by congr 1; ring
          _ = Real.log x * (Real.log x) ^ (ξ - 1) := by rw [Real.rpow_add hlogx_pos, Real.rpow_one]
      rw [hpow_eq]
      field_simp [hx_pos.ne', h1δ_pos.ne', hlogx_pos.ne',
        (Real.rpow_pos_of_pos hlogx_pos (ξ - 1)).ne']
    calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / (x * (Real.log x) ^ (ξ - 1))
        ≤ (x ^ (1 - δ) +
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) / ((1 - δ) * Real.log x)) /
            (x * (Real.log x) ^ (ξ - 1)) := by
          rw [hsplit]; exact div_le_div_of_nonneg_right (add_le_add hpart1 hpart2) hden_pos.le
      _ = x ^ (-δ) * (Real.log x) ^ (1 - ξ) +
            (1 - δ)⁻¹ * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * Real.log (n : ℝ)) /
              (x * (Real.log x) ^ ξ)) := by rw [add_div, hpow1, hpow2]
      _ < b := hup

end ArithmeticFunction
