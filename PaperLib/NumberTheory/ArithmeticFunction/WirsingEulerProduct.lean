module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import PaperLib.NumberTheory.ArithmeticFunction.WirsingPrimeMeans
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Ordered Euler Product Convergence and Abelian Limit for Completely Multiplicative Functions

This module establishes ordered Euler product convergence, uniform Dirichlet-series boundedness,
and the real-axis Abelian limit for bounded nonnegative completely multiplicative functions
satisfying $\sum_{p \le x} f(p) = \xi \frac{x}{\log x} + O(x / (\log x)^r)$ ($\xi > 0$,
$r > 1$), proved under standard Lean axioms:

- `ArithmeticFunction.eulerRatio` and `ArithmeticFunction.eulerRatio_def`;
- `ArithmeticFunction.exists_pos_tendsto_prod_primesLE_eulerRatio`: strict positivity and
  convergence of the ordered Euler product $\prod_{p \le x} (1 - p^{-1})^\xi (1 - f(p)/p)^{-1}$;
- `ArithmeticFunction.summable_div_rpow_one_add`: absolute summability of
  $\sum_n f(n) n^{-1 - \eta}$ for $\eta > 0$;
- `ArithmeticFunction.exists_rpow_mul_tsum_div_rpow_le`: uniform boundedness of
  $\eta^\xi \sum_n f(n) n^{-1 - \eta}$ on $(0, 1]$;
- `ArithmeticFunction.tendsto_rpow_mul_tsum_div_rpow`: Abelian limit
  $\lim_{\eta \to 0^+} \eta^\xi \sum_n f(n) n^{-1 - \eta} = P_f$.

## Main declarations

- `ArithmeticFunction.eulerRatio`, `ArithmeticFunction.eulerRatio_def`
- `ArithmeticFunction.exists_pos_tendsto_prod_primesLE_eulerRatio`
- `ArithmeticFunction.summable_div_rpow_one_add`
- `ArithmeticFunction.exists_rpow_mul_tsum_div_rpow_le`
- `ArithmeticFunction.tendsto_rpow_mul_tsum_div_rpow`
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction Topology

namespace ArithmeticFunction

/-! ### Euler Product Ratio -/

/-- The local Euler product factor `(1 - p⁻¹) ^ ξ * (1 - f p / p)⁻¹` at `p : ℕ` for
parameter `ξ : ℝ`. -/
noncomputable def eulerRatio (f : ArithmeticFunction ℝ) (ξ : ℝ) (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) ^ ξ * (1 - f p / (p : ℝ))⁻¹

/-- Defining equation for `ArithmeticFunction.eulerRatio`. -/
lemma eulerRatio_def (f : ArithmeticFunction ℝ) (ξ : ℝ) (p : ℕ) :
    eulerRatio f ξ p = (1 - (p : ℝ)⁻¹) ^ ξ * (1 - f p / (p : ℝ))⁻¹ := rfl

private lemma neg_log_one_sub_sub_nonneg_of_lt_one {u : ℝ} (hu : u < 1) :
    0 ≤ -Real.log (1 - u) - u := by
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hu)]

private lemma neg_log_one_sub_sub_le_two_sq {u : ℝ} (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : -Real.log (1 - u) - u ≤ u ^ 2 / (1 - u) := by
    have hrw : 1 - (1 - u)⁻¹ = -u / (1 - u) := by field_simp; ring
    have hrw2 : -(-u / (1 - u)) - u = u ^ 2 / (1 - u) := by field_simp; ring
    linarith
  have h3 : u ^ 2 / (1 - u) ≤ u ^ 2 / (1 / 2) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
  linarith

private noncomputable def eulerDefect (f : ArithmeticFunction ℝ) (ξ η : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then
    (-Real.log (1 - f p / (p : ℝ) ^ (1 + η)) - f p / (p : ℝ) ^ (1 + η)) -
      ξ * (-Real.log (1 - (p : ℝ) ^ (-(1 + η))) - (p : ℝ) ^ (-(1 + η)))
  else 0

private lemma inv_prime_le_half {p : ℕ} (hp : p.Prime) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
  rw [one_div]
  exact inv_anti₀ two_pos (by exact_mod_cast hp.two_le)

private lemma abs_eulerDefect_le {f : ArithmeticFunction ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 ≤ η) (p : ℕ) :
    |eulerDefect f ξ η p| ≤ 2 * (1 + ξ) * (1 / (p : ℝ) ^ 2) := by
  by_cases hp : p.Prime
  · rw [eulerDefect, ite_eq_left hp]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp_rpow_ge : (p : ℝ) ≤ (p : ℝ) ^ (1 + η) := by
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hpow_pos : 0 < (p : ℝ) ^ (1 + η) := Real.rpow_pos_of_pos hp_pos _
    have hinv_le : (p : ℝ) ^ (-(1 + η)) ≤ (p : ℝ)⁻¹ := by
      rw [Real.rpow_neg hp_pos.le]; exact inv_anti₀ hp_pos hp_rpow_ge
    have hinv_nn : (0 : ℝ) ≤ (p : ℝ) ^ (-(1 + η)) := Real.rpow_nonneg hp_pos.le _
    have hinv_half : (p : ℝ) ^ (-(1 + η)) ≤ 1 / 2 := hinv_le.trans (inv_prime_le_half hp)
    have hfp_nn : 0 ≤ f p / (p : ℝ) ^ (1 + η) := div_nonneg (hf_nonneg p) hpow_pos.le
    have hfp_le : f p / (p : ℝ) ^ (1 + η) ≤ (p : ℝ) ^ (-(1 + η)) := by
      rw [Real.rpow_neg hp_pos.le, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hpow_pos.le) (hf_le p)
    have hfp_half : f p / (p : ℝ) ^ (1 + η) ≤ 1 / 2 := hfp_le.trans hinv_half
    have h1_nn := neg_log_one_sub_sub_nonneg_of_lt_one (by linarith : f p / (p : ℝ) ^ (1 + η) < 1)
    have h1_ub : -Real.log (1 - f p / (p : ℝ) ^ (1 + η)) - f p / (p : ℝ) ^ (1 + η) ≤
        2 * (1 / (p : ℝ) ^ 2) := by
      have hsq := neg_log_one_sub_sub_le_two_sq hfp_half
      have hsq_le : (f p / (p : ℝ) ^ (1 + η)) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        calc (f p / (p : ℝ) ^ (1 + η)) ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 :=
              pow_le_pow_left₀ hfp_nn (hfp_le.trans hinv_le) 2
          _ = 1 / (p : ℝ) ^ 2 := by rw [inv_pow, one_div]
      linarith
    have h2_nn := neg_log_one_sub_sub_nonneg_of_lt_one (by linarith : (p : ℝ) ^ (-(1 + η)) < 1)
    have h2_ub : -Real.log (1 - (p : ℝ) ^ (-(1 + η))) - (p : ℝ) ^ (-(1 + η)) ≤
        2 * (1 / (p : ℝ) ^ 2) := by
      have hsq := neg_log_one_sub_sub_le_two_sq hinv_half
      have hsq_le : ((p : ℝ) ^ (-(1 + η))) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        calc ((p : ℝ) ^ (-(1 + η))) ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 :=
              pow_le_pow_left₀ hinv_nn hinv_le 2
          _ = 1 / (p : ℝ) ^ 2 := by rw [inv_pow, one_div]
      linarith
    calc |(-Real.log (1 - f p / (p : ℝ) ^ (1 + η)) - f p / (p : ℝ) ^ (1 + η)) -
            ξ * (-Real.log (1 - (p : ℝ) ^ (-(1 + η))) - (p : ℝ) ^ (-(1 + η)))|
        ≤ |-Real.log (1 - f p / (p : ℝ) ^ (1 + η)) - f p / (p : ℝ) ^ (1 + η)| +
            |ξ * (-Real.log (1 - (p : ℝ) ^ (-(1 + η))) - (p : ℝ) ^ (-(1 + η)))| := abs_sub _ _
      _ = (-Real.log (1 - f p / (p : ℝ) ^ (1 + η)) - f p / (p : ℝ) ^ (1 + η)) +
            ξ * (-Real.log (1 - (p : ℝ) ^ (-(1 + η))) - (p : ℝ) ^ (-(1 + η))) := by
          rw [abs_of_nonneg h1_nn, abs_mul, abs_of_pos hξ, abs_of_nonneg h2_nn]
      _ ≤ 2 * (1 / (p : ℝ) ^ 2) + ξ * (2 * (1 / (p : ℝ) ^ 2)) :=
          add_le_add h1_ub (mul_le_mul_of_nonneg_left h2_ub hξ.le)
      _ = 2 * (1 + ξ) * (1 / (p : ℝ) ^ 2) := by ring
  · rw [eulerDefect, ite_eq_right hp, abs_zero]; positivity

private lemma summable_eulerDefect {f : ArithmeticFunction ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 ≤ η) :
    Summable (eulerDefect f ξ η) :=
  ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (1 + ξ))).of_norm_bounded fun p ↦ by
    simpa only [Real.norm_eq_abs] using abs_eulerDefect_le hf_nonneg hf_le hξ hη p

private lemma primeDeviation_mul_rpow_neg_bound {f : ArithmeticFunction ℝ} {ξ C₁ r' η t : ℝ}
    (hC₁ : 0 ≤ C₁) (hη : 0 ≤ η) (ht : 2 ≤ t)
    (hE : |primeDeviation f ξ t| ≤ C₁ * (t / Real.log t ^ r')) :
    |primeDeviation f ξ t| * t ^ (-2 - η) ≤ C₁ * (t⁻¹ * Real.log t ^ (-r')) := by
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have ht_rpow : t ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have ht2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  calc |primeDeviation f ξ t| * t ^ (-2 - η)
      ≤ (C₁ * (t / Real.log t ^ r')) * t ^ (-2 - η) :=
        mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg ht_pos.le _)
    _ = C₁ * (t⁻¹ * Real.log t ^ (-r')) * t ^ (-η) := by
        rw [Real.rpow_neg hlogt_pos.le, show (-2 - η : ℝ) = -2 + (-η) by ring,
          Real.rpow_add ht_pos, ht2, div_eq_mul_inv, sq]
        field_simp [ht_pos.ne']
    _ ≤ C₁ * (t⁻¹ * Real.log t ^ (-r')) * 1 := by
        have hb : 0 ≤ C₁ * (t⁻¹ * Real.log t ^ (-r')) :=
          mul_nonneg hC₁ (mul_nonneg (inv_nonneg.mpr ht_pos.le) (Real.rpow_nonneg hlogt_pos.le _))
        exact mul_le_mul_of_nonneg_left ht_rpow hb
    _ = C₁ * (t⁻¹ * Real.log t ^ (-r')) := mul_one _

/-! ### Ordered Euler Product Convergence and Abelian Mellin Limit -/

private lemma tendsto_floor_add_one_atTop :
    Tendsto (fun x : ℝ ↦ ⌊x⌋₊ + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun x hx ↦ ?_⟩
  have hle : b ≤ ⌊x⌋₊ := Nat.le_floor hx
  omega

private lemma tendsto_prod_primesLE_eulerRatio_exp
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p) Filter.atTop
      (𝓝 (Real.exp ((∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t / t ^ 2) +
        ∑' p : ℕ, eulerDefect f ξ 0 p))) := by
  obtain ⟨_, _, hL₁, _⟩ := tendsto_sum_primesLE_sub_div_integral hξ hr hprime
  have hsum_d := summable_eulerDefect hf_nonneg hf_le hξ le_rfl
  have hlim_d : Tendsto (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, eulerDefect f ξ 0 p)
      atTop (𝓝 (∑' p : ℕ, eulerDefect f ξ 0 p)) := by
    have heq (x : ℝ) : ∑ p ∈ Nat.primesLE ⌊x⌋₊, eulerDefect f ξ 0 p =
        ∑ p ∈ Finset.range (⌊x⌋₊ + 1), eulerDefect f ξ 0 p := by
      rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.Prime
      · rw [ite_eq_left hp]
      · rw [ite_eq_right hp, eulerDefect, ite_eq_right hp]
    simp_rw [heq]
    exact hsum_d.hasSum.tendsto_sum_nat.comp tendsto_floor_add_one_atTop
  have hlim_exp := (Real.continuous_exp.tendsto _).comp (hL₁.add hlim_d)
  refine hlim_exp.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  have hpos_fac : ∀ p ∈ Nat.primesLE ⌊x⌋₊, 0 < eulerRatio f ξ p := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have h1p : 0 < 1 - (p : ℝ)⁻¹ := by linarith [inv_prime_le_half hpp]
    have hfp : 0 < 1 - f p / (p : ℝ) := by
      have : f p / (p : ℝ) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right (hf_le p) hp_pos.le).trans
          (by simpa [one_div] using inv_prime_le_half hpp)
      linarith
    exact mul_pos (Real.rpow_pos_of_pos h1p ξ) (inv_pos.mpr hfp)
  rw [← Real.exp_log (Finset.prod_pos hpos_fac)]
  congr 1
  rw [Real.log_prod (fun p hp ↦ (hpos_fac p hp).ne'), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primesLE hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
  have h1p : 0 < 1 - (p : ℝ)⁻¹ := by linarith [inv_prime_le_half hpp]
  have hfp : 0 < 1 - f p / (p : ℝ) := by
    have : f p / (p : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (hf_le p) hp_pos.le).trans
        (by simpa [one_div] using inv_prime_le_half hpp)
    linarith
  rw [eulerRatio_def, Real.log_mul (Real.rpow_pos_of_pos h1p ξ).ne' (inv_pos.mpr hfp).ne',
    Real.log_rpow h1p, Real.log_inv, eulerDefect, ite_eq_left hpp]
  simp only [add_zero, Real.rpow_one, Real.rpow_neg_one]
  ring

/-- Convergence and strict positivity of the ordered Euler product `∏_{p ≤ x} eulerRatio f ξ p`. -/
theorem exists_pos_tendsto_prod_primesLE_eulerRatio
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ P > 0, Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p)
      Filter.atTop (𝓝 P) :=
  ⟨_, Real.exp_pos _, tendsto_prod_primesLE_eulerRatio_exp hf_nonneg hf_le hξ hr hprime⟩

/-- Absolute summability of the Dirichlet series `∑ f(n) / n^(1 + η)` for every `η > 0`. -/
theorem summable_div_rpow_one_add
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ ↦ f n / (n : ℝ) ^ (1 + η)) :=
  (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + η)).of_nonneg_of_le
    (fun n ↦ div_nonneg (hf_nonneg n) (Real.rpow_nonneg n.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right (hf_le n) (Real.rpow_nonneg n.cast_nonneg _))

private lemma one_le_tsum_div_rpow_one_add
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf_one : f 1 = 1) {η : ℝ} (hη : 0 < η) :
    1 ≤ ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := by
  have hle := (summable_div_rpow_one_add hf_nonneg hf_le hη).sum_le_tsum ({1} : Finset ℕ)
    (fun n _ ↦ div_nonneg (hf_nonneg n) (Real.rpow_nonneg n.cast_nonneg _))
  simpa [hf_one] using hle

private lemma one_le_riemannZeta_re_one_add {η : ℝ} (hη : 0 < η) :
    1 ≤ (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
  have hhas := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (by linarith : 1 < 1 + η)
  have hle := hhas.summable.sum_le_tsum ({1} : Finset ℕ) (fun _ _ ↦ by positivity)
  rw [hhas.tsum_eq] at hle
  simpa using hle

private lemma riemannZeta_re_one_add_le {η : ℝ} (hη : 0 < η) :
    (riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 + η⁻¹ := by
  have hs : 1 < 1 + η := by linarith
  have h1 := (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).tsum_eq
  have h2 := ZetaAsymptotics.zeta_limit_aux1 hs
  have h3 : 0 ≤ ZetaAsymptotics.termTSum (1 + η) :=
    tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) (1 + η)
  have hcongr : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + η))) =
      ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η) := by
    congr 1 with n; rw [Real.rpow_neg (by positivity), one_div]
  rw [← h1, hcongr]
  rw [show 1 + η - 1 = η by ring, one_div] at h2
  nlinarith

private lemma aestronglyMeasurable_primeDeviation_mul_rpow
    (f : ArithmeticFunction ℝ) (ξ s : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ primeDeviation f ξ t * t ^ s)
      (volume.restrict (Set.Ioi 2)) := by
  have h1 : AEStronglyMeasurable (primeDeviation f ξ) (volume.restrict (Set.Ioi 2)) :=
    (measurable_primeDeviation f ξ).aestronglyMeasurable
  have h2 : ContinuousOn (fun t : ℝ ↦ t ^ s) (Set.Ioi 2) :=
    ContinuousOn.rpow_const continuousOn_id fun t (ht : 2 < t) ↦ Or.inl (by linarith)
  exact h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)

private lemma integrableOn_primeDeviation_mul_rpow_neg
    {f : ArithmeticFunction ℝ} {ξ r η : ℝ} (hξ : 0 < ξ) (hr : 1 < r) (hη : 0 ≤ η)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    IntegrableOn (fun t : ℝ ↦ primeDeviation f ξ t * t ^ (-2 - η)) (Set.Ioi 2) := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  have hr'_gt : 1 < min r (3 / 2) := lt_min hr (by norm_num)
  have hmaj := (integrableOn_inv_mul_log_rpow_neg hr'_gt le_rfl).const_mul C₁
  refine hmaj.mono' (aestronglyMeasurable_primeDeviation_mul_rpow f ξ (-2 - η))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 2 < t) ↦ ?_)
  have ht_pos : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
  exact primeDeviation_mul_rpow_neg_bound hC₁_pos.le hη ht.le (hE t ht.le)

private lemma log_zeta_rpow_neg_mul_tsum_eq
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r η : ℝ} (hξ : 0 < ξ) (hr : 1 < r) (hη : 0 < η)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    Real.log ((riemannZeta ((1 + η : ℝ) : ℂ)).re ^ (-ξ) *
        ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)) =
      ((1 + η) * ∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η)) +
        ∑' p : ℕ, eulerDefect f ξ η p := by
  obtain ⟨C₁, _, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  have hF_pos : 0 < ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := by
    linarith [one_le_tsum_div_rpow_one_add hf_nonneg hf_le hf.map_one hη]
  have hZ_pos : 0 < (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
    linarith [one_le_riemannZeta_re_one_add hη]
  let g : ℕ →*₀ ℝ :=
    { toFun := fun n ↦ f n / (n : ℝ) ^ (1 + η)
      map_zero' := by simp
      map_one' := by simp [hf.map_one]
      map_mul' := fun a b ↦ by
        rw [hf.map_mul a b, Nat.cast_mul, Real.mul_rpow a.cast_nonneg b.cast_nonneg,
          div_mul_div_comm] }
  let z : ℕ →*₀ ℝ :=
    { toFun := fun n ↦ (n : ℝ) ^ (-(1 + η))
      map_zero' := by rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith)
      map_one' := by rw [Nat.cast_one]; exact Real.one_rpow _
      map_mul' := fun a b ↦ by rw [Nat.cast_mul, Real.mul_rpow a.cast_nonneg b.cast_nonneg] }
  have hg_sum : Summable (fun n ↦ ‖g n‖) :=
    (summable_div_rpow_one_add hf_nonneg hf_le hη).congr fun n ↦
      (Real.norm_of_nonneg (div_nonneg (hf_nonneg n) (Real.rpow_nonneg n.cast_nonneg _))).symm
  have hz_sum : Summable (fun n ↦ ‖z n‖) :=
    (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (by linarith : 1 < 1 + η)).summable.congr fun n ↦
      (Real.norm_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)).symm
  have hprod_f : Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ) ^ (1 + η))⁻¹)
      atTop (𝓝 (∑' n : ℕ, f n / (n : ℝ) ^ (1 + η))) :=
    ((EulerProduct.eulerProduct_completely_multiplicative hg_sum).comp
      (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  have hprod_z : Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ) ^ (-(1 + η)))⁻¹)
      atTop (𝓝 ((riemannZeta ((1 + η : ℝ) : ℂ)).re)) := by
    have h := (EulerProduct.eulerProduct_completely_multiplicative hz_sum).comp
      (tendsto_add_atTop_nat 1)
    have htz : ∑' n : ℕ, z n = (riemannZeta ((1 + η : ℝ) : ℂ)).re :=
      (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (by linarith : 1 < 1 + η)).tsum_eq
    rw [htz] at h
    exact h.congr fun _ ↦ rfl
  have hlhs_lim : Tendsto (fun N : ℕ ↦
      ∑ p ∈ Nat.primesLE N,
        (ξ * Real.log (1 - (p : ℝ) ^ (-(1 + η))) - Real.log (1 - f p / (p : ℝ) ^ (1 + η))))
      atTop (𝓝 (Real.log ((riemannZeta ((1 + η : ℝ) : ℂ)).re ^ (-ξ) *
        ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)))) := by
    have hcomb := (((Real.continuousAt_log hZ_pos.ne').tendsto.comp hprod_z).const_mul (-ξ)).add
      ((Real.continuousAt_log hF_pos.ne').tendsto.comp hprod_f)
    have hlim_eq : -ξ * Real.log ((riemannZeta ((1 + η : ℝ) : ℂ)).re) +
        Real.log (∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)) =
        Real.log ((riemannZeta ((1 + η : ℝ) : ℂ)).re ^ (-ξ) *
          ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hZ_pos _).ne' hF_pos.ne', Real.log_rpow hZ_pos]
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hzp : ∀ p ∈ Nat.primesLE N, 0 < 1 - (p : ℝ) ^ (-(1 + η)) := fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primesLE hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hge : (p : ℝ) ≤ (p : ℝ) ^ (1 + η) := by
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hle : (p : ℝ) ^ (-(1 + η)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hp_pos.le]
        exact (inv_anti₀ hp_pos hge).trans (inv_prime_le_half hpp)
      linarith
    have hfp : ∀ p ∈ Nat.primesLE N, 0 < 1 - f p / (p : ℝ) ^ (1 + η) := fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primesLE hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hge : (p : ℝ) ≤ (p : ℝ) ^ (1 + η) := by
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hdiv_le : f p / (p : ℝ) ^ (1 + η) ≤ 1 / 2 := by
        rw [div_eq_mul_inv]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (by positivity)) (hf_le p)).trans
          ((inv_anti₀ hp_pos hge).trans (inv_prime_le_half hpp))
      linarith
    rw [Real.log_prod (fun p hp ↦ inv_ne_zero (hzp p hp).ne'),
      Real.log_prod (fun p hp ↦ inv_ne_zero (hfp p hp).ne')]
    simp only [Real.log_inv, Finset.sum_neg_distrib, mul_neg]
    rw [neg_mul, neg_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hrhs_def : Tendsto (fun N : ℕ ↦ ∑ p ∈ Nat.primesLE N, eulerDefect f ξ η p)
      atTop (𝓝 (∑' p : ℕ, eulerDefect f ξ η p)) := by
    have hsum_d := summable_eulerDefect hf_nonneg hf_le hξ hη.le
    have heq (N : ℕ) : ∑ p ∈ Nat.primesLE N, eulerDefect f ξ η p =
        ∑ p ∈ Finset.range (N + 1), eulerDefect f ξ η p := by
      rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.Prime
      · rw [ite_eq_left hp]
      · rw [ite_eq_right hp, eulerDefect, ite_eq_right hp]
    simp_rw [heq]
    exact hsum_d.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hE_int := integrableOn_primeDeviation_mul_rpow_neg hξ hr hη.le hprime
  have hrhs_abel : Tendsto (fun N : ℕ ↦ ∑ p ∈ Nat.primesLE N, (f p - ξ) / (p : ℝ) ^ (1 + η))
      atTop (𝓝 ((1 + η) * ∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η))) := by
    let E : ℝ → ℝ := primeDeviation f ξ
    have hlim_bd : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 + η)) * E (N : ℝ)) atTop (𝓝 0) := by
      set C_bd : ℝ := C₁ / Real.log 2 ^ min r (3 / 2)
      have hzero : Tendsto (fun N : ℕ ↦ C_bd * (N : ℝ) ^ (-η)) atTop (𝓝 0) := by
        have h0 := ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul C_bd
        rw [mul_zero] at h0
        exact h0.congr fun _ ↦ rfl
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hN_pos : (0 : ℝ) < N := by linarith
      have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two hN2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlogN_pow : Real.log 2 ^ min r (3 / 2) ≤ Real.log (N : ℝ) ^ min r (3 / 2) :=
        Real.rpow_le_rpow hlog2_pos.le hlogN
          (by linarith [lt_min hr (by norm_num : (1 : ℝ) < 3 / 2)])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN_pos _)]
      calc (N : ℝ) ^ (-(1 + η)) * |E (N : ℝ)|
          ≤ (N : ℝ) ^ (-(1 + η)) * (C₁ * ((N : ℝ) / Real.log (N : ℝ) ^ min r (3 / 2))) :=
            mul_le_mul_of_nonneg_left (hE N hN2) (Real.rpow_nonneg hN_pos.le _)
        _ ≤ (N : ℝ) ^ (-(1 + η)) * (C₁ * ((N : ℝ) / Real.log 2 ^ min r (3 / 2))) := by gcongr
        _ = C_bd * (N : ℝ) ^ (-η) := by
            rw [show -(1 + η) = -1 + (-η) by ring, Real.rpow_add hN_pos, Real.rpow_neg_one]
            dsimp only [C_bd]; field_simp [hN_pos.ne']
    have hlim_int : Tendsto
        (fun N : ℕ ↦ (1 + η) * ∫ t in Set.Ioc (2 : ℝ) (N : ℝ), E t * t ^ (-2 - η))
        atTop (𝓝 ((1 + η) * ∫ t in Set.Ioi (2 : ℝ), E t * t ^ (-2 - η))) := by
      have hi := intervalIntegral_tendsto_integral_Ioi (2 : ℝ) hE_int tendsto_natCast_atTop_atTop
      refine (Tendsto.congr' ?_ hi).const_mul (1 + η)
      filter_upwards [eventually_ge_atTop 2] with N hN
      exact intervalIntegral.integral_of_le (by exact_mod_cast hN)
    have hsum_lim := hlim_bd.add hlim_int
    rw [zero_add] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) (N : ℝ),
        HasDerivAt (fun u : ℝ ↦ u ^ (-(1 + η))) (-(1 + η) * t ^ (-2 - η)) t := fun t ht ↦ by
      refine (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0))).congr_deriv ?_
      have hsub : -(1 + η) - 1 = -2 - η := by ring
      rw [hsub]
    have hd_cont : ContinuousOn (fun t : ℝ ↦ -(1 + η) * t ^ (-2 - η)) (Set.Icc (2 : ℝ) N) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (by linarith [ht.1] : t ≠ 0))
    have hs := primeDeviation_abel_sum f ξ (N : ℝ) hderiv hd_cont
    have hlhs : ∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊, (p : ℝ) ^ (-(1 + η)) * (f p - ξ) =
        ∑ p ∈ Nat.primesLE N, (f p - ξ) / (p : ℝ) ^ (1 + η) := by
      rw [Nat.floor_natCast]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.rpow_neg p.cast_nonneg, div_eq_mul_inv, mul_comm]
    have hint : ∫ t in Set.Ioc (2 : ℝ) (N : ℝ), (-(1 + η) * t ^ (-2 - η)) * E t =
        -((1 + η) * ∫ t in Set.Ioc (2 : ℝ) (N : ℝ), E t * t ^ (-2 - η)) := by
      have h1 : (fun t : ℝ ↦ (-(1 + η) * t ^ (-2 - η)) * E t) =
          fun t : ℝ ↦ -(1 + η) * (E t * t ^ (-2 - η)) := by ext t; ring
      rw [h1, integral_const_mul, neg_mul]
    rw [hlhs, hint, sub_neg_eq_add] at hs
    exact hs.symm
  have hrhs_all : Tendsto (fun N : ℕ ↦
      ∑ p ∈ Nat.primesLE N,
        (ξ * Real.log (1 - (p : ℝ) ^ (-(1 + η))) - Real.log (1 - f p / (p : ℝ) ^ (1 + η))))
      atTop (𝓝 (((1 + η) * ∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η)) +
        ∑' p : ℕ, eulerDefect f ξ η p)) := by
    refine (hrhs_abel.add hrhs_def).congr fun N ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    rw [eulerDefect, ite_eq_left hpp, Real.rpow_neg p.cast_nonneg]
    ring
  exact tendsto_nhds_unique hlhs_lim hrhs_all

/-- Uniform boundedness of `η ^ ξ * ∑' n, f n / n ^ (1 + η)` for `0 < η ≤ 1`. -/
theorem exists_rpow_mul_tsum_div_rpow_le
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ B > 0, ∀ η : ℝ, 0 < η → η ≤ 1 →
      η ^ ξ * (∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)) ≤ B := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  set r' : ℝ := min r (3 / 2)
  have hr'_gt : 1 < r' := lt_min hr (by norm_num)
  have hmaj_int : IntegrableOn (fun t : ℝ ↦ C₁ * (t⁻¹ * Real.log t ^ (-r'))) (Set.Ioi 2) :=
    (integrableOn_inv_mul_log_rpow_neg hr'_gt le_rfl).const_mul C₁
  set I₀ : ℝ := ∫ t in Set.Ioi (2 : ℝ), C₁ * (t⁻¹ * Real.log t ^ (-r'))
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 2 < t) ↦
      mul_nonneg hC₁_pos.le (mul_nonneg (inv_nonneg.mpr (by linarith))
        (Real.rpow_nonneg (Real.log_pos (by linarith)).le _))
  have hsum_d : Summable (fun p : ℕ ↦ 2 * (1 + ξ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (1 + ξ))
  set D₀ : ℝ := ∑' p : ℕ, 2 * (1 + ξ) * (1 / (p : ℝ) ^ 2)
  set M_log : ℝ := 2 * I₀ + D₀
  set B : ℝ := (2 : ℝ) ^ ξ * Real.exp M_log
  refine ⟨B, by positivity, fun η hη_pos hη_le1 ↦ ?_⟩
  have hlog_eq := log_zeta_rpow_neg_mul_tsum_eq hf_nonneg hf_le hf hξ hr hη_pos hprime
  have hZ_pos : 0 < (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
    linarith [one_le_riemannZeta_re_one_add hη_pos]
  have hF_pos : 0 < ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := by
    linarith [one_le_tsum_div_rpow_one_add hf_nonneg hf_le hf.map_one hη_pos]
  have h_int_bd : ∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η) ≤ I₀ := by
    refine setIntegral_mono_on (integrableOn_primeDeviation_mul_rpow_neg hξ hr hη_pos.le hprime)
      hmaj_int measurableSet_Ioi fun t (ht : 2 < t) ↦ ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg (by linarith) _)).trans
      (primeDeviation_mul_rpow_neg_bound hC₁_pos.le hη_pos.le ht.le (hE t ht.le))
  have h_def_bd : ∑' p : ℕ, eulerDefect f ξ η p ≤ D₀ :=
    (summable_eulerDefect hf_nonneg hf_le hξ hη_pos.le).tsum_le_tsum
      (fun p ↦ (le_abs_self _).trans (abs_eulerDefect_le hf_nonneg hf_le hξ hη_pos.le p)) hsum_d
  have h1 : (1 + η) * ∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η) ≤ 2 * I₀ := by
    rcases le_or_gt 0 (∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η)) with hnn | hneg
    · exact mul_le_mul (by linarith) h_int_bd hnn zero_le_two
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le).trans (by positivity)
  have hlog_bd : Real.log ((riemannZeta ((1 + η : ℝ) : ℂ)).re ^ (-ξ) *
      ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)) ≤ M_log := by
    rw [hlog_eq]
    exact add_le_add h1 h_def_bd
  have hratio_bd : (riemannZeta ((1 + η : ℝ) : ℂ)).re ^ (-ξ) *
      ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) ≤ Real.exp M_log := by
    have hpos := mul_pos (Real.rpow_pos_of_pos hZ_pos (-ξ)) hF_pos
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_bd
  have hηZ_bd : (η * (riemannZeta ((1 + η : ℝ) : ℂ)).re) ^ ξ ≤ (2 : ℝ) ^ ξ := by
    have hηZ_le : η * (riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 2 := by
      calc η * (riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ η * (1 + η⁻¹) :=
            mul_le_mul_of_nonneg_left (riemannZeta_re_one_add_le hη_pos) hη_pos.le
        _ = η + 1 := by field_simp [hη_pos.ne']
        _ ≤ 2 := by linarith
    exact Real.rpow_le_rpow (mul_nonneg hη_pos.le hZ_pos.le) hηZ_le hξ.le
  have hid : η ^ ξ * ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) =
      (η * (riemannZeta ((1 + η : ℝ) : ℂ)).re) ^ ξ *
        ((riemannZeta ((1 + η : ℝ) : ℂ)).re ^ (-ξ) * ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)) := by
    rw [Real.mul_rpow hη_pos.le hZ_pos.le, mul_assoc, ← mul_assoc ((riemannZeta _).re ^ ξ),
      ← Real.rpow_add hZ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hid]
  exact mul_le_mul hηZ_bd hratio_bd (by positivity) (by positivity)

/-- Abelian limit for `η ^ ξ * ∑' n, f n / n ^ (1 + η)` as `η → 0⁺`. -/
theorem tendsto_rpow_mul_tsum_div_rpow
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    (hf : f.IsCompletelyMultiplicative)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r))
    {P : ℝ}
    (hP : Filter.Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, eulerRatio f ξ p)
      Filter.atTop (𝓝 P)) :
    Filter.Tendsto (fun η : ℝ ↦ η ^ ξ * (∑' n : ℕ, f n / (n : ℝ) ^ (1 + η)))
      (𝓝[>] 0) (𝓝 P) := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  set r' : ℝ := min r (3 / 2)
  have hr'_gt : 1 < r' := lt_min hr (by norm_num)
  have hP_eq : P = Real.exp ((∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t / t ^ 2) +
      ∑' p : ℕ, eulerDefect f ξ 0 p) :=
    tendsto_nhds_unique hP
      (tendsto_prod_primesLE_eulerRatio_exp hf_nonneg hf_le hξ hr hprime)
  have hlim_int : Tendsto
      (fun η : ℝ ↦ ∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η))
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t / t ^ 2)) := by
    let bound : ℝ → ℝ := fun t ↦ C₁ * (t⁻¹ * Real.log t ^ (-r'))
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi (2 : ℝ))) :=
      (integrableOn_inv_mul_log_rpow_neg hr'_gt le_rfl).const_mul C₁
    have hF_meas : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun t : ℝ ↦ primeDeviation f ξ t * t ^ (-2 - η))
          (volume.restrict (Set.Ioi 2)) :=
      Eventually.of_forall fun η ↦ aestronglyMeasurable_primeDeviation_mul_rpow f ξ (-2 - η)
    have h_bound : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Ioi (2 : ℝ))),
        ‖primeDeviation f ξ t * t ^ (-2 - η)‖ ≤ bound t := by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact primeDeviation_mul_rpow_neg_bound hC₁_pos.le hη.le ht.le (hE t ht.le)
    have h_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi (2 : ℝ))),
        Tendsto (fun η : ℝ ↦ primeDeviation f ξ t * t ^ (-2 - η)) (𝓝[>] 0)
          (𝓝 (primeDeviation f ξ t / t ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
      have ht_pos : 0 < t := by linarith
      have hcont : Continuous (fun η : ℝ ↦ primeDeviation f ξ t * t ^ (-2 - η)) :=
        continuous_const.mul (continuous_const.rpow (continuous_const.sub continuous_id)
          (fun _ ↦ Or.inl ht_pos.ne'))
      have heq : primeDeviation f ξ t * t ^ (-2 - (0 : ℝ)) = primeDeviation f ξ t / t ^ 2 := by
        rw [sub_zero, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
          Real.rpow_natCast, div_eq_mul_inv]
      rw [← heq]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int h_lim
  have hlim_def : Tendsto (fun η : ℝ ↦ ∑' p : ℕ, eulerDefect f ξ η p)
      (𝓝[>] 0) (𝓝 (∑' p : ℕ, eulerDefect f ξ 0 p)) := by
    have hsum_d : Summable (fun p : ℕ ↦ 2 * (1 + ξ) * (1 / (p : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (1 + ξ))
    refine tendsto_tsum_of_dominated_convergence hsum_d (fun p ↦ ?_) ?_
    · by_cases hp : p.Prime
      · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        have h1p : 0 < 1 - (p : ℝ)⁻¹ := by linarith [inv_prime_le_half hp]
        have hfp : 0 < 1 - f p / (p : ℝ) := by
          have : f p / (p : ℝ) ≤ 1 / 2 :=
            (div_le_div_of_nonneg_right (hf_le p) hp_pos.le).trans
              (by simpa [one_div] using inv_prime_le_half hp)
          linarith
        have hcont : ContinuousAt (fun η : ℝ ↦ eulerDefect f ξ η p) 0 := by
          have hr1 : ContinuousAt (fun η : ℝ ↦ (p : ℝ) ^ (1 + η)) 0 :=
            ContinuousAt.rpow continuousAt_const (continuousAt_const.add continuousAt_id)
              (Or.inl hp_pos.ne')
          have hr2 : ContinuousAt (fun η : ℝ ↦ (p : ℝ) ^ (-(1 + η))) 0 :=
            ContinuousAt.rpow continuousAt_const ((continuousAt_const.add continuousAt_id).neg)
              (Or.inl hp_pos.ne')
          have hl1 : ContinuousAt (fun η : ℝ ↦ Real.log (1 - f p / (p : ℝ) ^ (1 + η))) 0 :=
            (Real.continuousAt_log (by simpa using hfp.ne')).comp
              (continuousAt_const.sub (continuousAt_const.div hr1 (by simpa using hp_pos.ne')))
          have hl2 : ContinuousAt (fun η : ℝ ↦ Real.log (1 - (p : ℝ) ^ (-(1 + η)))) 0 :=
            (Real.continuousAt_log (by simpa [Real.rpow_neg_one] using h1p.ne')).comp
              (continuousAt_const.sub hr2)
          simp only [eulerDefect, ite_eq_left hp]
          exact ((hl1.neg.sub (continuousAt_const.div hr1 (by simpa using hp_pos.ne'))).sub
            (continuousAt_const.mul (hl2.neg.sub hr2)))
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      · simp only [eulerDefect, ite_eq_right hp]
        exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) p
      rw [Real.norm_eq_abs]
      exact abs_eulerDefect_le hf_nonneg hf_le hξ hη.le p
  have h1η_nhds : Tendsto (fun η : ℝ ↦ (1 : ℝ) + η) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Tendsto (fun η : ℝ ↦ (1 : ℝ) + η) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [add_zero] using h
  have hlim_ratio : Tendsto
      (fun η : ℝ ↦ (riemannZeta ((1 + η : ℝ) : ℂ)).re ^ (-ξ) *
        ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η))
      (𝓝[>] 0) (𝓝 P) := by
    have hmul_int : Tendsto
        (fun η : ℝ ↦ (1 + η) * ∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t * t ^ (-2 - η))
        (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t / t ^ 2)) := by
      have h0 := h1η_nhds.mul hlim_int
      rw [one_mul] at h0
      exact h0
    have hlog_lim := hmul_int.add hlim_def
    have hexp_lim := (Real.continuous_exp.tendsto _).comp hlog_lim
    rw [← hP_eq] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    dsimp only [Function.comp_apply]
    have hZ_pos : 0 < (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
      linarith [one_le_riemannZeta_re_one_add hη]
    have hF_pos : 0 < ∑' n : ℕ, f n / (n : ℝ) ^ (1 + η) := by
      linarith [one_le_tsum_div_rpow_one_add hf_nonneg hf_le hf.map_one hη]
    rw [← log_zeta_rpow_neg_mul_tsum_eq hf_nonneg hf_le hf hξ hr hη hprime,
      Real.exp_log (mul_pos (Real.rpow_pos_of_pos hZ_pos _) hF_pos)]
  have hlim_ηZ : Tendsto (fun η : ℝ ↦ (η * (riemannZeta ((1 + η : ℝ) : ℂ)).re) ^ ξ)
      (𝓝[>] 0) (𝓝 1) := by
    have h_shift : Tendsto (fun η : ℝ ↦ 1 + η) (𝓝[>] (0 : ℝ)) (𝓝[>] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1η_nhds
        (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by simp [hη])
    have h_mul : Tendsto (fun η : ℝ ↦ η * (riemannZeta ((1 + η : ℝ) : ℂ)).re)
        (𝓝[>] 0) (𝓝 1) := by
      refine (tendsto_sub_mul_tsum_nat_rpow.comp h_shift).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      dsimp only [Function.comp_apply]
      have hhas := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (by linarith : 1 < 1 + η)
      rw [show (1 + η) - 1 = η by ring, ← hhas.tsum_eq]
      congr 1; refine tsum_congr fun n ↦ ?_
      rw [Real.rpow_neg n.cast_nonneg, one_div]
    have hrpow := (Real.continuousAt_rpow_const 1 ξ (Or.inl one_ne_zero)).tendsto.comp h_mul
    rw [Real.one_rpow] at hrpow
    exact hrpow.congr fun _ ↦ rfl
  have hprod := hlim_ηZ.mul hlim_ratio
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hZ_pos : 0 < (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
    linarith [one_le_riemannZeta_re_one_add hη]
  rw [Real.mul_rpow hη.le hZ_pos.le, mul_assoc, ← mul_assoc ((riemannZeta _).re ^ ξ),
    ← Real.rpow_add hZ_pos, add_neg_cancel, Real.rpow_zero, one_mul]

end ArithmeticFunction
