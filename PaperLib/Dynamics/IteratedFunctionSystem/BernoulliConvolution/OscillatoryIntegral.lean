module

public import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.LittlewoodPaleyKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Van der Corput Oscillatory Integrals under Transversality

This module proves the uniform one-dimensional oscillatory integral bound for Littlewood–Paley
difference-of-Gaussians projections of $C^2$ transverse functions:

Given a compact interval $[a', b'] \subset (0, 1]$ and $C^2$ parameters $(M_0, M_1, M_2, \delta_1,
\kappa)$, `PaperLib.Dynamics.exists_oscillatoryIntegral_transversality_bound` produces constants
$C_1, c_2, C_3 > 0$ independent of $j \in \mathbb{N}$, $T > 0$, and $\Phi$ such that whenever
$|\Phi| \le M_0$, $|\Phi'| \le M_1$, $|\Phi''| \le M_2$, and $|\Phi(r)| + \kappa |\Phi'(r)| \ge
\delta_1$ on $[a', b']$,
$$\left|\int_{a'}^{b'} (r - a')(b' - r)\,\psi(T r^j \Phi(r))\,dr\right| \le
C_1 \left(1 + \frac{j + 1}{T (a')^j}\right)
\exp\!\left(-c_2 \left(\frac{T (a')^j}{j + 1}\right)^2\right) +
\frac{C_3 (j + 1)^3}{T^2 (a')^{2j}}.$$

The proof partitions $[a', b']$ into uniform grid subintervals $J_k = [x_k, x_{k+1}]$ of step
$h \lesssim (j + 1)^{-1}$, bounds non-resonant intervals directly via Gaussian decay of $\psi$,
performs a single integration by parts against $\Psi(T r^j \Phi(r))$ on resonant intervals where
$|r^j \Phi'(r) + j r^{j-1} \Phi(r)| \gtrsim (a')^j$, and telescopes interior resonant boundary
terms so only transitions between resonant and non-resonant blocks survive.

## Main declarations

- `PaperLib.Dynamics.exists_oscillatoryIntegral_transversality_bound`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

private lemma aestronglyMeasurable_of_hasDerivAt_Icc {a' b' : ℝ} (_hab' : a' < b')
    {f f' : ℝ → ℝ} (hfc : ContinuousOn f (Set.Icc a' b'))
    (hd : ∀ r ∈ Set.Ioo a' b', HasDerivAt f (f' r) r) :
    AEStronglyMeasurable f' (volume.restrict (Set.Ioo a' b')) := by
  let s : ℕ → Set ℝ := fun n ↦ Set.Ioo a' (b' - ((n + 1 : ℕ) : ℝ)⁻¹)
  let g : ℕ → ℝ → ℝ := fun n ↦
    (s n).indicator (fun r : ℝ ↦ (f (r + ((n + 1 : ℕ) : ℝ)⁻¹) - f r) * ((n + 1 : ℕ) : ℝ))
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioo a' b')) := by
    intro n
    have hc_on : ContinuousOn
        (fun r : ℝ ↦ (f (r + ((n + 1 : ℕ) : ℝ)⁻¹) - f r) * ((n + 1 : ℕ) : ℝ)) (s n) := by
      have h1 : ContinuousOn (fun r : ℝ ↦ f (r + ((n + 1 : ℕ) : ℝ)⁻¹)) (s n) :=
        hfc.comp (continuous_id.add continuous_const).continuousOn fun r hr ↦
          ⟨by linarith [hr.1, show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity],
            by linarith [hr.2]⟩
      have h2 : ContinuousOn f (s n) := hfc.mono fun r hr ↦
        ⟨hr.1.le, by linarith [hr.2, show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity]⟩
      exact (h1.sub h2).mul continuousOn_const
    exact ((aestronglyMeasurable_indicator_iff
      (measurableSet_Ioo : MeasurableSet (s n))).mpr
      (hc_on.aestronglyMeasurable measurableSet_Ioo)).restrict
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have ht : Tendsto (fun n : ℕ ↦ r + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 r) := by
    have h0 := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_apply, add_zero] using (tendsto_const_nhds (x := r)).add h0
  have harg : Tendsto (fun n : ℕ ↦ r + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n : ℕ ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity]⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd r hr)).comp harg
  have hev : ∀ᶠ n : ℕ in atTop,
      g n r = slope f r (r + ((n + 1 : ℕ) : ℝ)⁻¹) := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hr.2)
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_inv : ((n + 1 : ℕ) : ℝ)⁻¹ < b' - r := by
      have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact hle.trans_lt hN
    have hmem : r ∈ s n := ⟨hr.1, by linarith⟩
    dsimp [g]
    rw [Set.indicator_of_mem hmem, slope_def_field, add_sub_cancel_left, div_eq_mul_inv, inv_inv]
  exact hslope.congr' (hev.mono fun _ h ↦ h.symm)

private lemma telescoping_indicator_sub (a : ℕ → ℝ) (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), a k * (f (k + 1) - f k) =
      a M * f (M + 1) - a 0 * f 0 +
        ∑ k ∈ Finset.range M, (a k - a (k + 1)) * f (k + 1) := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma gaussianTailAntideriv_sub_le (u₁ u₂ : ℝ) :
    let W : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 16)
    |W u₂ - W u₁| ≤ 4 * Real.sqrt Real.pi := by
  intro W
  have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 16 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hgauss : ∫ t : ℝ, Real.exp (-(1 / 16 : ℝ) * t ^ 2) = 4 * Real.sqrt Real.pi := by
    rw [integral_gaussian, show Real.pi / (1 / 16 : ℝ) = 16 * Real.pi by ring,
      Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiff : W u₂ - W u₁ = ∫ t in u₁..u₂, Real.exp (-t ^ 2 / 16) := by
    dsimp [W]
    rw [← intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := u₂) (c := u₁)] <;>
      exact (Continuous.intervalIntegrable (by fun_prop)) _ _
  rw [hdiff]
  have hbound : ∀ x y : ℝ, x ≤ y →
      |∫ t in x..y, Real.exp (-t ^ 2 / 16)| ≤ 4 * Real.sqrt Real.pi := by
    intro x y hxy
    rw [intervalIntegral.integral_of_le hxy,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le)]
    calc (∫ t in Set.Ioc x y, Real.exp (-t ^ 2 / 16))
        = ∫ t in Set.Ioc x y, Real.exp (-(1 / 16 : ℝ) * t ^ 2) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          ring_nf
      _ ≤ ∫ t : ℝ, Real.exp (-(1 / 16 : ℝ) * t ^ 2) :=
          setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ = 4 * Real.sqrt Real.pi := hgauss
  rcases le_total u₁ u₂ with h | h
  · exact hbound u₁ u₂ h
  · rw [intervalIntegral.integral_symm u₂ u₁, abs_neg]
    exact hbound u₂ u₁ h

private lemma powerWeighted_deriv_facts {a' b' δ₁ κ M₀ M₁ M₂ : ℝ} (ha' : 0 < a') (_hb' : b' ≤ 1)
    (hδ₁ : 0 < δ₁) (hκ : 0 < κ) (j : ℕ) {Φ Φ' Φ'' : ℝ → ℝ}
    (hΦ1 : ∀ r ∈ Set.Icc a' b', HasDerivAt Φ (Φ' r) r)
    (hΦ2 : ∀ r ∈ Set.Icc a' b', HasDerivAt Φ' (Φ'' r) r)
    (hB0 : ∀ r ∈ Set.Icc a' b', |Φ r| ≤ M₀) (hB1 : ∀ r ∈ Set.Icc a' b', |Φ' r| ≤ M₁)
    (hB2 : ∀ r ∈ Set.Icc a' b', |Φ'' r| ≤ M₂)
    (hTr : ∀ r ∈ Set.Icc a' b', δ₁ ≤ |Φ r| + κ * |Φ' r|) :
    let F : ℝ → ℝ := fun r ↦ r ^ j * Φ r
    let F' : ℝ → ℝ := fun r ↦ (j : ℝ) * r ^ (j - 1) * Φ r + r ^ j * Φ' r
    let F'' : ℝ → ℝ := fun r ↦
      (j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2) * Φ r +
        2 * (j : ℝ) * r ^ (j - 1) * Φ' r + r ^ j * Φ'' r
    let η : ℝ := a' * δ₁ / (2 * a' + 4 * κ * ((j + 1 : ℕ) : ℝ))
    let C_F2 : ℝ := M₀ / a' ^ 2 + 2 * M₁ / a' + M₂
    (∀ r ∈ Set.Icc a' b', HasDerivAt F (F' r) r) ∧
    (∀ r ∈ Set.Icc a' b', HasDerivAt F' (F'' r) r) ∧
    (∀ r ∈ Set.Icc a' b', |F'' r| ≤ r ^ j * C_F2 * ((j + 1 : ℕ) : ℝ) ^ 2) ∧
    (∀ r ∈ Set.Icc a' b', |Φ r| < η → (δ₁ / (4 * κ)) * r ^ j ≤ |F' r|) := by
  intro F F' F'' η C_F2
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr hlt ↦ ?_⟩
  · rw [show F = (fun x ↦ x ^ j) * Φ from rfl]
    exact ((hasDerivAt_pow j r).mul (hΦ1 r hr)).congr_deriv (by dsimp [F'])
  · rcases j with _ | _ | m
    · simpa [F', F''] using hΦ2 r hr
    · have heq : F' = Φ + id * Φ' := funext fun t ↦ by simp [F']
      rw [heq]
      exact ((hΦ1 r hr).add ((hasDerivAt_id r).mul (hΦ2 r hr))).congr_deriv
        (by dsimp [F'']; simp; ring)
    · have hd1 := ((hasDerivAt_pow (m + 1) r).const_mul (((m + 2 : ℕ) : ℝ))).mul (hΦ1 r hr)
      have hd2 := (hasDerivAt_pow (m + 2) r).mul (hΦ2 r hr)
      have heq : F' = (fun y : ℝ ↦ ((m + 2 : ℕ) : ℝ) * y ^ (m + 1)) * Φ +
          (fun x : ℝ ↦ x ^ (m + 2)) * Φ' := funext fun t ↦ by dsimp [F']
      rw [heq]
      refine (hd1.add hd2).congr_deriv ?_
      dsimp [F'']
      push_cast
      ring
  · have hr_pos : 0 < r := ha'.trans_le hr.1
    have har : a' ≤ r := hr.1
    have hM0_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hB0 r hr)
    have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hB1 r hr)
    have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hB2 r hr)
    rcases j with _ | _ | m
    · dsimp [F'']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero, pow_zero, one_mul]
      calc |Φ'' r| ≤ M₂ := hB2 r hr
        _ ≤ C_F2 := by
            dsimp [C_F2]
            linarith [div_nonneg hM0_nn (sq_nonneg a'),
              div_nonneg (mul_nonneg zero_le_two hM1_nn) ha'.le]
        _ = C_F2 * ((0 + 1 : ℕ) : ℝ) ^ 2 := by norm_num
    · simp only [F'', Nat.cast_one, tsub_self, Nat.cast_zero, mul_zero, zero_mul, zero_add,
        pow_zero, mul_one, pow_one, Nat.reduceAdd, Nat.cast_ofNat]
      have h1 : |2 * Φ' r + r * Φ'' r| ≤ 2 * M₁ + r * M₂ := by
        calc |2 * Φ' r + r * Φ'' r|
            ≤ |2 * Φ' r| + |r * Φ'' r| := abs_add_le _ _
          _ = 2 * |Φ' r| + r * |Φ'' r| := by
              rw [abs_mul, abs_of_nonneg zero_le_two, abs_mul, abs_of_nonneg hr_pos.le]
          _ ≤ 2 * M₁ + r * M₂ := add_le_add (mul_le_mul_of_nonneg_left (hB1 r hr) zero_le_two)
              (mul_le_mul_of_nonneg_left (hB2 r hr) hr_pos.le)
      have h2 : 2 * M₁ ≤ r * (2 * M₁ / a') := by
        rw [mul_div_assoc', le_div_iff₀ ha']
        nlinarith
      calc |2 * Φ' r + r * Φ'' r| ≤ r * (2 * M₁ / a' + M₂) := by linarith
        _ ≤ r * (M₀ / a' ^ 2 + 2 * M₁ / a' + M₂) :=
            mul_le_mul_of_nonneg_left (by linarith [div_nonneg hM0_nn (sq_nonneg a')]) hr_pos.le
        _ ≤ r * C_F2 * (2 : ℝ) ^ 2 := by
            have hC : 0 ≤ C_F2 := by positivity
            nlinarith [mul_nonneg hr_pos.le hC]
    · have hm_tri : |F'' r| ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * M₀ +
          2 * ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * M₁ + r ^ (m + 2) * M₂ := by
        dsimp [F'']
        rw [show m + 1 + 1 = m + 2 by omega]
        have h_1 : |((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * Φ r| ≤
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ m * M₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hr_pos.le m)]
          exact mul_le_mul_of_nonneg_left (hB0 r hr) (by positivity)
        have h_2 : |2 * ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * Φ' r| ≤
            2 * ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * M₁ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hr_pos.le (m + 1))]
          exact mul_le_mul_of_nonneg_left (hB1 r hr) (by positivity)
        have h_3 : |r ^ (m + 2) * Φ'' r| ≤ r ^ (m + 2) * M₂ := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le (m + 2))]
          exact mul_le_mul_of_nonneg_left (hB2 r hr) (by positivity)
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h_3)).trans
          (add_le_add (add_le_add h_1 h_2) le_rfl)
      have hrm : r ^ m ≤ r ^ (m + 2) / a' ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ha'), pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le har 2) (pow_nonneg hr_pos.le m)
      have hrm1 : r ^ (m + 1) ≤ r ^ (m + 2) / a' := by
        rw [le_div_iff₀ ha', pow_succ]
        exact mul_le_mul_of_nonneg_left har (pow_nonneg hr_pos.le (m + 1))
      have hm_le : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have h2m_le : 2 * ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (2 : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have h1_le : (1 : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        nlinarith
      calc |F'' r|
          ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * (r ^ (m + 2) / a' ^ 2) * M₀ +
              ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * (r ^ (m + 2) / a') * M₁ +
              ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * r ^ (m + 2) * M₂ := by
            have hd0 := mul_le_mul_of_nonneg_right
              (mul_le_mul hm_le hrm (by positivity) (by positivity)) hM0_nn
            have hd1 := mul_le_mul_of_nonneg_right
              (mul_le_mul h2m_le hrm1 (by positivity) (by positivity)) hM1_nn
            have hd2 := mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (pow_nonneg hr_pos.le (m + 2)) h1_le) hM2_nn
            exact hm_tri.trans (add_le_add (add_le_add hd0 hd1) hd2)
        _ ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * (r ^ (m + 2) / a' ^ 2) * M₀ +
              2 * ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * (r ^ (m + 2) / a') * M₁ +
              ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * r ^ (m + 2) * M₂ := by
            have : 0 ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * (r ^ (m + 2) / a') * M₁ := by positivity
            linarith
        _ = r ^ (m + 2) * (M₀ / a' ^ 2 + 2 * M₁ / a' + M₂) * ((m + 2 + 1 : ℕ) : ℝ) ^ 2 := by
            ring
  · have hr_pos : 0 < r := ha'.trans_le hr.1
    have hη_le : η ≤ δ₁ / 2 := by
      dsimp [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show (0 : ℝ) < κ * ((j + 1 : ℕ) : ℝ) by positivity]
    have hΦ_lt : |Φ r| < δ₁ / 2 := hlt.trans_le hη_le
    have hΦ'_ge : δ₁ / (2 * κ) < |Φ' r| := by
      rw [div_lt_iff₀' (by positivity)]
      linarith [hTr r hr]
    rcases j with _ | m
    · simp only [F', Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
      linarith [show δ₁ / (4 * κ) ≤ δ₁ / (2 * κ) by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith]
    · have hpow_le : r ^ m ≤ r ^ (m + 1) / a' := by
        rw [le_div_iff₀ ha', pow_succ]
        exact mul_le_mul_of_nonneg_left hr.1 (pow_nonneg hr_pos.le m)
      have hterm1 : |((m + 1 : ℕ) : ℝ) * r ^ m * Φ r| < (δ₁ / (4 * κ)) * r ^ (m + 1) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg hr_pos.le m)]
        have h1 : ((m + 1 : ℕ) : ℝ) * r ^ m * |Φ r| ≤
            ((m + 1 : ℕ) : ℝ) * (r ^ (m + 1) / a') * η :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) hlt.le
            (abs_nonneg _) (by positivity)
        have h2 : ((m + 1 : ℕ) : ℝ) / a' * η < δ₁ / (4 * κ) := by
          dsimp [η]
          have hpos_den : 0 < 2 * a' + 4 * κ * ((m + 2 : ℕ) : ℝ) := by positivity
          rw [show ((m + 1 : ℕ) : ℝ) / a' * (a' * δ₁ / (2 * a' + 4 * κ * ((m + 1 + 1 : ℕ) : ℝ))) =
              ((m + 1 : ℕ) : ℝ) * δ₁ / (2 * a' + 4 * κ * ((m + 2 : ℕ) : ℝ)) by
            field_simp [ha'.ne']]
          rw [div_lt_div_iff₀ hpos_den (by positivity)]
          have h1_lt : ((m + 1 : ℕ) : ℝ) * (4 * κ) ≤ ((m + 2 : ℕ) : ℝ) * (4 * κ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1)) (by positivity)
          calc ((m + 1 : ℕ) : ℝ) * δ₁ * (4 * κ)
              = δ₁ * (((m + 1 : ℕ) : ℝ) * (4 * κ)) := by ring
            _ ≤ δ₁ * (4 * κ * ((m + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hδ₁.le
            _ < δ₁ * (2 * a' + 4 * κ * ((m + 2 : ℕ) : ℝ)) :=
                mul_lt_mul_of_pos_left (by linarith [ha']) hδ₁
        calc ((m + 1 : ℕ) : ℝ) * r ^ m * |Φ r|
            ≤ ((m + 1 : ℕ) : ℝ) * (r ^ (m + 1) / a') * η := h1
          _ = (((m + 1 : ℕ) : ℝ) / a' * η) * r ^ (m + 1) := by ring
          _ < (δ₁ / (4 * κ)) * r ^ (m + 1) :=
              mul_lt_mul_of_pos_right h2 (pow_pos hr_pos (m + 1))
      have hterm2 : (δ₁ / (2 * κ)) * r ^ (m + 1) < |r ^ (m + 1) * Φ' r| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le (m + 1)), mul_comm (r ^ (m + 1))]
        exact mul_lt_mul_of_pos_right hΦ'_ge (pow_pos hr_pos (m + 1))
      have htri : |r ^ (m + 1) * Φ' r| - |((m + 1 : ℕ) : ℝ) * r ^ m * Φ r| ≤ |F' r| := by
        rw [sub_le_iff_le_add]
        calc |r ^ (m + 1) * Φ' r|
            = |F' r - ((m + 1 : ℕ) : ℝ) * r ^ m * Φ r| := by
              congr 1; dsimp [F']; ring
          _ ≤ |F' r| + |((m + 1 : ℕ) : ℝ) * r ^ m * Φ r| := abs_sub _ _
      linarith [show (δ₁ / (2 * κ)) * r ^ (m + 1) - (δ₁ / (4 * κ)) * r ^ (m + 1) =
        (δ₁ / (4 * κ)) * r ^ (m + 1) by ring]

private lemma resonant_ibp_interval_bound
    {a' b' c_d C_F2 T M₀ M₁ x₀ x₁ : ℝ} (ha' : 0 < a') (hb' : b' ≤ 1) (hc_d : 0 < c_d)
    (hC_F2 : 0 ≤ C_F2) (hT : 0 < T) (_hM₀ : 0 ≤ M₀) (hx01 : x₀ ≤ x₁)
    (hsub : Set.Icc x₀ x₁ ⊆ Set.Icc a' b') (hsub_oo : Set.Ioo x₀ x₁ ⊆ Set.Ioo a' b')
    (j : ℕ) {Φ Φ' Φ'' : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Icc a' b')) (hΦ'_cont : ContinuousOn Φ' (Set.Icc a' b'))
    (hΦ''_meas : AEStronglyMeasurable Φ'' (volume.restrict (Set.Ioo a' b')))
    (hB0 : ∀ r ∈ Set.Icc a' b', |Φ r| ≤ M₀) (hB1 : ∀ r ∈ Set.Icc a' b', |Φ' r| ≤ M₁)
    (hF1 : ∀ r ∈ Set.Icc a' b', HasDerivAt (fun t ↦ t ^ j * Φ t)
      ((j : ℝ) * r ^ (j - 1) * Φ r + r ^ j * Φ' r) r)
    (hF2 : ∀ r ∈ Set.Icc a' b', HasDerivAt
      (fun t ↦ (j : ℝ) * t ^ (j - 1) * Φ t + t ^ j * Φ' t)
      ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2) * Φ r +
        2 * (j : ℝ) * r ^ (j - 1) * Φ' r + r ^ j * Φ'' r) r)
    (hF2_bd : ∀ r ∈ Set.Icc a' b',
      |(j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2) * Φ r +
        2 * (j : ℝ) * r ^ (j - 1) * Φ' r + r ^ j * Φ'' r| ≤
        r ^ j * C_F2 * ((j + 1 : ℕ) : ℝ) ^ 2)
    (hF1_ge : ∀ r ∈ Set.Icc x₀ x₁,
      c_d * r ^ j ≤ |(j : ℝ) * r ^ (j - 1) * Φ r + r ^ j * Φ' r|) :
    let χ : ℝ → ℝ := fun r ↦ (r - a') * (b' - r)
    let F : ℝ → ℝ := fun r ↦ r ^ j * Φ r
    let F' : ℝ → ℝ := fun r ↦ (j : ℝ) * r ^ (j - 1) * Φ r + r ^ j * Φ' r
    let C_H : ℝ := c_d⁻¹ ^ 2 + C_F2 * c_d⁻¹ ^ 3
    ∃ I_der : ℝ,
      (∫ r in x₀..x₁, χ r * gaussianDiffKernel (T * F r)) =
        ((χ x₁ / (T * F' x₁)) * gaussianDiffAntideriv (T * F x₁) -
          (χ x₀ / (T * F' x₀)) * gaussianDiffAntideriv (T * F x₀)) - I_der ∧
      |I_der| ≤ (16 * Real.sqrt Real.pi * C_H) * ((j + 1 : ℕ) : ℝ) ^ 2 /
        (T ^ 2 * a' ^ (2 * j)) := by
  intro χ F F' C_H
  let χ' : ℝ → ℝ := fun r ↦ a' + b' - 2 * r
  let F'' : ℝ → ℝ := fun r ↦
    (j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2) * Φ r +
      2 * (j : ℝ) * r ^ (j - 1) * Φ' r + r ^ j * Φ'' r
  have hχ_deriv : ∀ r : ℝ, HasDerivAt χ (χ' r) r := fun r ↦ by
    rw [show χ = (fun x ↦ id x - a') * (fun x ↦ b' - id x) from rfl]
    exact (((hasDerivAt_id r).sub_const a').mul ((hasDerivAt_id r).const_sub b')).congr_deriv
      (by dsimp [χ']; ring)
  have hχ_bounds : ∀ r ∈ Set.Icc a' b', 0 ≤ χ r ∧ χ r ≤ 1 ∧ |χ' r| ≤ 1 := fun r hr ↦ by
    have h1 : 0 ≤ r - a' := sub_nonneg.mpr hr.1
    have h2 : 0 ≤ b' - r := sub_nonneg.mpr hr.2
    refine ⟨mul_nonneg h1 h2,
      by nlinarith [show r - a' ≤ 1 by linarith [hr.2], show b' - r ≤ 1 by linarith [hr.1]],
      abs_le.mpr ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩⟩
  have hF'_cont : ContinuousOn F' (Set.Icc a' b') :=
    ((Continuous.continuousOn (by fun_prop)).mul hΦ_cont).add
      ((continuous_pow j).continuousOn.mul hΦ'_cont)
  have hF'_ge_a : ∀ r ∈ Set.Icc x₀ x₁, c_d * a' ^ j ≤ |F' r| := fun r hr ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le (hsub hr).1 j) hc_d.le).trans
      (hF1_ge r hr)
  have hF'_ne : ∀ r ∈ Set.Icc x₀ x₁, F' r ≠ 0 := fun r hr h0 ↦ by
    have := hF'_ge_a r hr
    rw [h0, abs_zero] at this
    linarith [show 0 < c_d * a' ^ j by positivity]
  let s : ℝ := if 0 < F' x₀ then 1 else -1
  have hF'_sign : ∀ r ∈ Set.Icc x₀ x₁, |F' r| = s * F' r := by
    have hcont_k : ContinuousOn F' (Set.Icc x₀ x₁) := hF'_cont.mono hsub
    rcases lt_or_gt_of_ne (hF'_ne x₀ ⟨le_rfl, hx01⟩) with hneg | hpos
    · have hs_eq : s = -1 := by dsimp [s]; simp only [not_lt.mpr hneg.le, ↓reduceIte]
      have hall_neg : ∀ r ∈ Set.Icc x₀ x₁, F' r < 0 := fun r hr ↦ by
        by_contra hge
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hr.1
          (hcont_k.mono fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩) ⟨hneg.le, not_lt.mp hge⟩
        exact hF'_ne c ⟨hc_mem.1, hc_mem.2.trans hr.2⟩ hc_eq
      intro r hr
      rw [abs_of_neg (hall_neg r hr), hs_eq]; ring
    · have hs_eq : s = 1 := by dsimp [s]; simp only [hpos, ↓reduceIte]
      have hall_pos : ∀ r ∈ Set.Icc x₀ x₁, 0 < F' r := fun r hr ↦ by
        by_contra hle
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hr.1
          (hcont_k.mono fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩) ⟨not_lt.mp hle, hpos.le⟩
        exact hF'_ne c ⟨hc_mem.1, hc_mem.2.trans hr.2⟩ hc_eq
      intro r hr
      rw [abs_of_pos (hall_pos r hr), hs_eq, one_mul]
  let H : ℝ → ℝ := fun r ↦ χ r / (T * F' r)
  let H' : ℝ → ℝ := fun r ↦ (χ' r * (T * F' r) - χ r * (T * F'' r)) / (T * F' r) ^ 2
  let V : ℝ → ℝ := fun r ↦ gaussianDiffAntideriv (T * F r)
  let V' : ℝ → ℝ := fun r ↦ T * F' r * gaussianDiffKernel (T * F r)
  have hH_deriv : ∀ r ∈ Set.Icc x₀ x₁, HasDerivAt H (H' r) r := fun r hr ↦
    (hχ_deriv r).div ((hF2 r (hsub hr)).const_mul T) (mul_ne_zero hT.ne' (hF'_ne r hr))
  have hV_deriv : ∀ r ∈ Set.Icc x₀ x₁, HasDerivAt V (V' r) r := fun r hr ↦ by
    have hc := (hasDerivAt_gaussianDiffAntideriv (T * F r)).comp r ((hF1 r (hsub hr)).const_mul T)
    change HasDerivAt (gaussianDiffAntideriv ∘ fun y ↦ T * (y ^ j * Φ y)) (V' r) r
    exact hc.congr_deriv (by dsimp [V']; ring)
  have hH_cont : ContinuousOn H (Set.uIcc x₀ x₁) := by
    rw [Set.uIcc_of_le hx01]
    exact fun r hr ↦ (hH_deriv r hr).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn V (Set.uIcc x₀ x₁) := by
    rw [Set.uIcc_of_le hx01]
    exact fun r hr ↦ (hV_deriv r hr).continuousAt.continuousWithinAt
  have hH'_meas : AEStronglyMeasurable H' (volume.restrict (Set.Ioc x₀ x₁)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hsub_ic : Set.Ioo x₀ x₁ ⊆ Set.Icc a' b' := Set.Ioo_subset_Icc_self.trans hsub
    have h1_cont : ContinuousOn (fun r : ℝ ↦
        (j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2) * Φ r +
          2 * (j : ℝ) * r ^ (j - 1) * Φ' r) (Set.Ioo x₀ x₁) :=
      (((continuous_const.mul (continuous_pow (j - 2))).continuousOn.mul
          (hΦ_cont.mono hsub_ic)).add
        ((continuous_const.mul (continuous_pow (j - 1))).continuousOn.mul
          (hΦ'_cont.mono hsub_ic)))
    have hF''_meas : AEStronglyMeasurable F'' (volume.restrict (Set.Ioo x₀ x₁)) := by
      have h1 : AEStronglyMeasurable (fun r : ℝ ↦
          (j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2) * Φ r +
            2 * (j : ℝ) * r ^ (j - 1) * Φ' r) (volume.restrict (Set.Ioo x₀ x₁)) :=
        h1_cont.aestronglyMeasurable measurableSet_Ioo
      have h2 : AEStronglyMeasurable (fun r : ℝ ↦ r ^ j * Φ'' r)
          (volume.restrict (Set.Ioo x₀ x₁)) :=
        ((continuous_pow j).measurable.aestronglyMeasurable).mul
          (hΦ''_meas.mono_measure (Measure.restrict_mono hsub_oo le_rfl))
      exact h1.add h2
    have hχ'_cont : Continuous χ' := continuous_const.sub (continuous_const.mul continuous_id)
    have hχ_cont : Continuous χ :=
      (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
    have hnum : AEStronglyMeasurable (fun r : ℝ ↦ χ' r * (T * F' r) - χ r * (T * F'' r))
        (volume.restrict (Set.Ioo x₀ x₁)) := by
      have hm1 : AEStronglyMeasurable (fun r : ℝ ↦ χ' r * (T * F' r))
          (volume.restrict (Set.Ioo x₀ x₁)) :=
        (hχ'_cont.continuousOn.mul ((hF'_cont.mono hsub_ic).const_mul T)).aestronglyMeasurable
          measurableSet_Ioo
      have hm2 : AEStronglyMeasurable (fun r : ℝ ↦ χ r * (T * F'' r))
          (volume.restrict (Set.Ioo x₀ x₁)) :=
        (hχ_cont.measurable.aestronglyMeasurable).mul (hF''_meas.const_mul T)
      exact hm1.sub hm2
    have hden_inv : AEStronglyMeasurable (fun r : ℝ ↦ ((T * F' r) ^ 2)⁻¹)
        (volume.restrict (Set.Ioo x₀ x₁)) :=
      ((((hF'_cont.mono hsub_ic).const_mul T).pow 2).inv₀
        (fun r hr ↦ pow_ne_zero 2
          (mul_ne_zero hT.ne' (hF'_ne r ⟨hr.1.le, hr.2.le⟩)))).aestronglyMeasurable
        measurableSet_Ioo
    rw [show H' = fun r : ℝ ↦ (χ' r * (T * F' r) - χ r * (T * F'' r)) * ((T * F' r) ^ 2)⁻¹ from
      funext fun r ↦ div_eq_mul_inv _ _]
    exact hnum.mul hden_inv
  have hH'_bound : ∀ r ∈ Set.Icc x₀ x₁,
      |H' r| ≤ (C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T * a' ^ (2 * j))) * |F' r| := by
    intro r hr
    have hrI := hsub hr
    have hr_pos : 0 < r := ha'.trans_le hrI.1
    have h1 : c_d * r ^ j ≤ |F' r| := hF1_ge r hr
    have h2 : |F'' r| ≤ r ^ j * C_F2 * ((j + 1 : ℕ) : ℝ) ^ 2 := hF2_bd r hrI
    have hχb := hχ_bounds r hrI
    have hF'r_pos : 0 < |F' r| := (show 0 < c_d * a' ^ j by positivity).trans_le (hF'_ge_a r hr)
    have hden_pos : 0 < T * |F' r| ^ 2 := by positivity
    have hinv1 : (|F' r|)⁻¹ ^ 2 ≤ c_d⁻¹ ^ 2 / r ^ (2 * j) := by
      have hle := inv_anti₀ (show 0 < c_d * r ^ j by positivity) h1
      calc (|F' r|)⁻¹ ^ 2
          ≤ (c_d * r ^ j)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
        _ = c_d⁻¹ ^ 2 / r ^ (2 * j) := by
            have hrj : r ^ j ≠ 0 := (pow_pos hr_pos j).ne'
            rw [show r ^ (2 * j) = (r ^ j) ^ 2 by rw [← pow_mul, mul_comm]]
            field_simp [hrj, hc_d.ne']
    have hinv2 : |F'' r| / |F' r| ^ 3 ≤ C_F2 * ((j + 1 : ℕ) : ℝ) ^ 2 * c_d⁻¹ ^ 3 / r ^ (2 * j) := by
      have hle := pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (show 0 < c_d * r ^ j by positivity) h1) 3
      calc |F'' r| / |F' r| ^ 3
          = |F'' r| * (|F' r|)⁻¹ ^ 3 := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ (r ^ j * C_F2 * ((j + 1 : ℕ) : ℝ) ^ 2) * (c_d * r ^ j)⁻¹ ^ 3 :=
            mul_le_mul h2 hle (by positivity) (by positivity)
        _ = C_F2 * ((j + 1 : ℕ) : ℝ) ^ 2 * c_d⁻¹ ^ 3 / r ^ (2 * j) := by
            have hrj : r ^ j ≠ 0 := (pow_pos hr_pos j).ne'
            rw [show r ^ (2 * j) = (r ^ j) ^ 2 by rw [← pow_mul, mul_comm]]
            field_simp [hrj, hc_d.ne']
    have har_pow : a' ^ (2 * j) ≤ r ^ (2 * j) := pow_le_pow_left₀ ha'.le hrI.1 (2 * j)
    have hj1_ge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    calc |H' r|
        = |χ' r * F' r - χ r * F'' r| / (T * |F' r| ^ 2) := by
          dsimp [H']
          rw [abs_div, abs_pow, abs_mul, abs_of_nonneg hT.le,
            show χ' r * (T * F' r) - χ r * (T * F'' r) =
              T * (χ' r * F' r - χ r * F'' r) by ring,
            abs_mul, abs_of_nonneg hT.le, mul_pow]
          field_simp [hT.ne']
      _ ≤ (|χ' r| * |F' r| + |χ r| * |F'' r|) / (T * |F' r| ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|F' r| + |F'' r|) / (T * |F' r| ^ 2) := by
          refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hden_pos.le
          · exact mul_le_of_le_one_left (abs_nonneg _) hχb.2.2
          · rw [abs_of_nonneg hχb.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hχb.2.1
      _ = ((|F' r|)⁻¹ ^ 2 + |F'' r| / |F' r| ^ 3) / T * |F' r| := by
          field_simp [hT.ne', hF'r_pos.ne']
      _ ≤ (c_d⁻¹ ^ 2 / r ^ (2 * j) + C_F2 * ((j + 1 : ℕ) : ℝ) ^ 2 * c_d⁻¹ ^ 3 / r ^ (2 * j)) /
            T * |F' r| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add hinv1 hinv2) hT.le)
            (abs_nonneg _)
      _ ≤ (C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T * r ^ (2 * j))) * |F' r| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [← add_div, div_div, mul_comm (r ^ (2 * j)) T]
          refine div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ T * r ^ (2 * j))
          dsimp [C_H]
          nlinarith [sq_nonneg c_d⁻¹]
      _ ≤ (C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T * a' ^ (2 * j))) * |F' r| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left har_pow hT.le)) (abs_nonneg _)
  have hH'_int : IntervalIntegrable H' volume x₀ x₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx01]
    have hbd_loc : ∀ r ∈ Set.Ioc x₀ x₁, ‖H' r‖ ≤
        (C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T * a' ^ (2 * j))) * ((j : ℝ) * M₀ + M₁) := by
      intro r hr
      have hr_cc : r ∈ Set.Icc x₀ x₁ := ⟨hr.1.le, hr.2⟩
      have hrI := hsub hr_cc
      have hF'_ub : |F' r| ≤ (j : ℝ) * M₀ + M₁ := by
        dsimp [F']
        have hr_ge : 0 ≤ r := (ha'.trans_le hrI.1).le
        have hr_le : r ≤ 1 := hrI.2.trans hb'
        calc |(j : ℝ) * r ^ (j - 1) * Φ r + r ^ j * Φ' r|
            ≤ |(j : ℝ) * r ^ (j - 1) * Φ r| + |r ^ j * Φ' r| := abs_add_le _ _
          _ = (j : ℝ) * r ^ (j - 1) * |Φ r| + r ^ j * |Φ' r| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                abs_of_nonneg (pow_nonneg hr_ge _), abs_mul, abs_of_nonneg (pow_nonneg hr_ge _)]
          _ ≤ (j : ℝ) * 1 * M₀ + 1 * M₁ := add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hr_ge hr_le) (Nat.cast_nonneg _))
                (hB0 r hrI) (abs_nonneg _) (by positivity))
              (mul_le_mul (pow_le_one₀ hr_ge hr_le) (hB1 r hrI) (abs_nonneg _) zero_le_one)
          _ = (j : ℝ) * M₀ + M₁ := by ring
      rw [Real.norm_eq_abs]
      exact (hH'_bound r hr_cc).trans (mul_le_mul_of_nonneg_left hF'_ub (by positivity))
    have hconst_int : IntegrableOn
        (fun _ : ℝ ↦ (C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T * a' ^ (2 * j))) * ((j : ℝ) * M₀ + M₁))
        (Set.Ioc x₀ x₁) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    exact hconst_int.mono' hH'_meas (ae_restrict_of_forall_mem measurableSet_Ioc hbd_loc)
  have hV'_int : IntervalIntegrable V' volume x₀ x₁ := by
    have hcont_v' : ContinuousOn V' (Set.Icc x₀ x₁) :=
      ((hF'_cont.mono hsub).const_mul T).mul
        (continuous_gaussianDiffKernel.comp_continuousOn
          (((continuous_pow j).continuousOn.mul (hΦ_cont.mono hsub)).const_mul T))
    exact (hcont_v'.mono (by rw [Set.uIcc_of_le hx01])).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hH_cont hV_cont
    (fun r hr ↦ hH_deriv r (by
      rw [min_eq_left hx01, max_eq_right hx01] at hr; exact ⟨hr.1.le, hr.2.le⟩))
    (fun r hr ↦ hV_deriv r (by
      rw [min_eq_left hx01, max_eq_right hx01] at hr; exact ⟨hr.1.le, hr.2.le⟩))
    hH'_int hV'_int
  have hI_eq : ∫ r in x₀..x₁, χ r * gaussianDiffKernel (T * F r) =
      ∫ r in x₀..x₁, H r * V' r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hx01] at hr
    dsimp [H, V']
    field_simp [hT.ne', hF'_ne r hr]
  rw [hI_eq, hibp]
  refine ⟨∫ r in x₀..x₁, H' r * V r, rfl, ?_⟩
  have hc_exp : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2 / 16)) := by fun_prop
  have hbare_cont : ContinuousOn (fun r : ℝ ↦ T * F' r * Real.exp (-(T * F r) ^ 2 / 16))
      (Set.Icc x₀ x₁) :=
    ((hF'_cont.mono hsub).const_mul T).mul
      (hc_exp.continuousOn.comp
        (((continuous_pow j).continuousOn.mul (hΦ_cont.mono hsub)).const_mul T)
        (fun _ _ ↦ Set.mem_univ _))
  have hbare_int : IntervalIntegrable
      (fun r : ℝ ↦ T * F' r * Real.exp (-(T * F r) ^ 2 / 16)) volume x₀ x₁ :=
    (hbare_cont.mono (by rw [Set.uIcc_of_le hx01])).intervalIntegrable
  let gW : ℝ → ℝ := fun r ↦ s * (T * F' r * Real.exp (-(T * F r) ^ 2 / 16))
  have hgW_int : IntervalIntegrable gW volume x₀ x₁ := hbare_int.const_mul s
  let c_ibp : ℝ := 2 * C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T ^ 2 * a' ^ (2 * j))
  have hpt_int : ∀ r ∈ Set.Icc x₀ x₁, |H' r * V r| ≤ c_ibp * gW r := fun r hr ↦ by
    calc |H' r * V r|
        = |H' r| * |V r| := abs_mul _ _
      _ ≤ ((C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T * a' ^ (2 * j))) * (s * F' r)) *
            (2 * Real.exp (-(T * F r) ^ 2 / 16)) := by
          rw [← hF'_sign r hr]
          exact mul_le_mul (hH'_bound r hr) (abs_gaussianDiffAntideriv_le _)
            (abs_nonneg _) (by positivity)
      _ = c_ibp * gW r := by
          dsimp [c_ibp, gW]; field_simp [hT.ne']
  let W : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2 / 16)
  have hW_ftc : ∫ r in x₀..x₁, gW r = s * (W (T * F x₁) - W (T * F x₀)) := by
    dsimp [gW]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hW_deriv : ∀ r ∈ Set.Icc x₀ x₁,
        HasDerivAt (fun t ↦ W (T * F t)) (T * F' r * Real.exp (-(T * F r) ^ 2 / 16)) r := by
      intro r hr
      have hW1 : HasDerivAt W (Real.exp (-(T * F r) ^ 2 / 16)) (T * F r) :=
        intervalIntegral.integral_hasDerivAt_right
          (hc_exp.intervalIntegrable _ _)
          hc_exp.stronglyMeasurable.stronglyMeasurableAtFilter
          hc_exp.continuousAt
      rw [show (fun t ↦ W (T * F t)) = W ∘ (fun t ↦ T * F t) from rfl]
      exact (hW1.comp r ((hF1 r (hsub hr)).const_mul T)).congr_deriv (by ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hW_deriv r (by rwa [Set.uIcc_of_le hx01] at hr)) hbare_int
  have hnorm_der : |∫ r in x₀..x₁, H' r * V r| ≤ ∫ r in x₀..x₁, |H' r * V r| := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun r ↦ H' r * V r) hx01)
  have hint_abs : IntervalIntegrable (fun r ↦ |H' r * V r|) volume x₀ x₁ :=
    (hH'_int.mul_continuousOn (hV_cont.mono (by rw [Set.uIcc_of_le hx01]))).abs
  have hmono_der := intervalIntegral.integral_mono_on hx01 hint_abs (hgW_int.const_mul c_ibp)
    (fun r hr ↦ hpt_int r hr)
  rw [intervalIntegral.integral_const_mul, hW_ftc] at hmono_der
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hW_bd : s * (W (T * F x₁) - W (T * F x₀)) ≤ 4 * Real.sqrt Real.pi := by
    calc s * (W (T * F x₁) - W (T * F x₀))
        ≤ |s * (W (T * F x₁) - W (T * F x₀))| := le_abs_self _
      _ = |W (T * F x₁) - W (T * F x₀)| := by rw [abs_mul, hs_abs, one_mul]
      _ ≤ 4 * Real.sqrt Real.pi := gaussianTailAntideriv_sub_le (T * F x₀) (T * F x₁)
  calc |∫ r in x₀..x₁, H' r * V r|
      ≤ c_ibp * (s * (W (T * F x₁) - W (T * F x₀))) := hnorm_der.trans hmono_der
    _ ≤ c_ibp * (4 * Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left hW_bd (by dsimp [c_ibp]; positivity)
    _ ≤ (16 * Real.sqrt Real.pi * C_H) * ((j + 1 : ℕ) : ℝ) ^ 2 / (T ^ 2 * a' ^ (2 * j)) := by
        dsimp [c_ibp]
        have h1 : 8 * Real.sqrt Real.pi * C_H * ((j + 1 : ℕ) : ℝ) ^ 2 ≤
            16 * Real.sqrt Real.pi * C_H * ((j + 1 : ℕ) : ℝ) ^ 2 := by
          have : 0 ≤ Real.sqrt Real.pi * C_H * ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
          linarith
        calc (2 * C_H * ((j + 1 : ℕ) : ℝ) ^ 2 / (T ^ 2 * a' ^ (2 * j))) * (4 * Real.sqrt Real.pi)
            = (8 * Real.sqrt Real.pi * C_H * ((j + 1 : ℕ) : ℝ) ^ 2) / (T ^ 2 * a' ^ (2 * j)) := by
              ring
          _ ≤ (16 * Real.sqrt Real.pi * C_H) * ((j + 1 : ℕ) : ℝ) ^ 2 /
                (T ^ 2 * a' ^ (2 * j)) :=
              div_le_div_of_nonneg_right h1 (by positivity)

/-- **One-Dimensional Oscillatory Integral Bound under Transversality**:
for any compact interval $[a', b'] \subset (0, 1]$ and transversality parameters
$(\delta_1, \kappa, M_0, M_1, M_2)$, there exist constants $C_1, c_2, C_3 > 0$ depending only on
$(a', b', \delta_1, \kappa, M_0, M_1, M_2)$ such that for every $j \in \mathbb{N}$, $T > 0$, and
$C^2$ function $\Phi$ on $[a', b']$ satisfying $|\Phi| \le M_0$, $|\Phi'| \le M_1$,
$|\Phi''| \le M_2$, and $|\Phi(r)| + \kappa |\Phi'(r)| \ge \delta_1$ on $[a', b']$,
$$\left|\int_{a'}^{b'} (r - a')(b' - r)\,\psi(T r^j \Phi(r))\,dr\right| \le
C_1 \left(1 + \frac{j + 1}{T (a')^j}\right)
\exp\!\left(-c_2 \left(\frac{T (a')^j}{j + 1}\right)^2\right) +
\frac{C_3 (j + 1)^3}{T^2 (a')^{2j}}.$$ -/
theorem exists_oscillatoryIntegral_transversality_bound
    {a' b' δ₁ κ M₀ M₁ M₂ : ℝ} (ha' : 0 < a') (hab' : a' < b') (hb' : b' ≤ 1)
    (hδ₁ : 0 < δ₁) (hκ : 0 < κ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∀ (j : ℕ) {T : ℝ} (_ : 0 < T) (Φ Φ' Φ'' : ℝ → ℝ)
        (_ : ∀ r ∈ Set.Icc a' b', HasDerivAt Φ (Φ' r) r)
        (_ : ∀ r ∈ Set.Icc a' b', HasDerivAt Φ' (Φ'' r) r)
        (_ : ∀ r ∈ Set.Icc a' b', |Φ r| ≤ M₀)
        (_ : ∀ r ∈ Set.Icc a' b', |Φ' r| ≤ M₁)
        (_ : ∀ r ∈ Set.Icc a' b', |Φ'' r| ≤ M₂)
        (_ : ∀ r ∈ Set.Icc a' b', δ₁ ≤ |Φ r| + κ * |Φ' r|),
        |∫ r in a'..b', (r - a') * (b' - r) * gaussianDiffKernel (T * r ^ j * Φ r)| ≤
          C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) *
            Real.exp (-c₂ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2) +
          C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / (T ^ 2 * a' ^ (2 * j)) := by
  let c_d : ℝ := δ₁ / (4 * κ)
  let C_F2 : ℝ := M₀ / a' ^ 2 + 2 * M₁ / a' + M₂
  let C_H : ℝ := c_d⁻¹ ^ 2 + C_F2 * c_d⁻¹ ^ 3
  let c₀ : ℝ := a' * δ₁ / (2 * a' + 4 * κ)
  let c₂ : ℝ := c₀ ^ 2 / 64
  let A_K : ℝ := 2 * M₁ * (2 * a' + 4 * κ) / (a' * δ₁) + 2
  let C₁ : ℝ := max 1 (2 * A_K / c_d)
  let C₃ : ℝ := 16 * Real.sqrt Real.pi * C_H * A_K
  have hc_d : 0 < c_d := by positivity
  have hC_F2 : 0 ≤ C_F2 := by positivity
  have hC_H : 0 < C_H := by positivity
  have hc₀ : 0 < c₀ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hA_K : 0 < A_K := by positivity
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨C₁, hC₁, c₂, hc₂, C₃, hC₃, ?_⟩
  intro j T hT Φ Φ' Φ'' hΦ1 hΦ2 hB0 hB1 hB2 hTr
  classical
  let χ : ℝ → ℝ := fun r ↦ (r - a') * (b' - r)
  have hχ_bounds : ∀ r ∈ Set.Icc a' b', 0 ≤ χ r ∧ χ r ≤ 1 := fun r hr ↦
    ⟨mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2),
      by nlinarith [show r - a' ≤ 1 by linarith [hr.2], show b' - r ≤ 1 by linarith [hr.1]]⟩
  let F : ℝ → ℝ := fun r ↦ r ^ j * Φ r
  let F' : ℝ → ℝ := fun r ↦ (j : ℝ) * r ^ (j - 1) * Φ r + r ^ j * Φ' r
  let η : ℝ := a' * δ₁ / (2 * a' + 4 * κ * ((j + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_lb : c₀ / ((j + 1 : ℕ) : ℝ) ≤ η := by
    dsimp [c₀, η]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos ha' hδ₁).le
    nlinarith [ha']
  obtain ⟨hF1, hF2, hF2_bd, hF1_lb⟩ :=
    powerWeighted_deriv_facts ha' hb' hδ₁ hκ j hΦ1 hΦ2 hB0 hB1 hB2 hTr
  have hΦ_cont : ContinuousOn Φ (Set.Icc a' b') :=
    fun r hr ↦ (hΦ1 r hr).continuousAt.continuousWithinAt
  have hΦ'_cont : ContinuousOn Φ' (Set.Icc a' b') :=
    fun r hr ↦ (hΦ2 r hr).continuousAt.continuousWithinAt
  have hΦ''_meas : AEStronglyMeasurable Φ'' (volume.restrict (Set.Ioo a' b')) :=
    aestronglyMeasurable_of_hasDerivAt_Icc hab' hΦ'_cont fun r hr ↦
      hΦ2 r ⟨hr.1.le, hr.2.le⟩
  let arg : ℝ := (b' - a') * (2 * M₁ / η)
  let M : ℕ := Nat.ceil arg
  let K : ℕ := M + 1
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hK_le : (K : ℝ) ≤ A_K * ((j + 1 : ℕ) : ℝ) := by
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have harg_le : arg ≤ (2 * M₁ * (2 * a' + 4 * κ) / (a' * δ₁)) * ((j + 1 : ℕ) : ℝ) := by
      dsimp [arg, η]
      have hba1 : b' - a' ≤ 1 := by linarith
      have hden : 2 * a' + 4 * κ * ((j + 1 : ℕ) : ℝ) ≤
          (2 * a' + 4 * κ) * ((j + 1 : ℕ) : ℝ) := by nlinarith [ha']
      calc (b' - a') * (2 * M₁ / (a' * δ₁ / (2 * a' + 4 * κ * ((j + 1 : ℕ) : ℝ))))
          ≤ 1 * (2 * M₁ / (a' * δ₁ / (2 * a' + 4 * κ * ((j + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_right hba1 (by positivity)
        _ = 2 * M₁ * (2 * a' + 4 * κ * ((j + 1 : ℕ) : ℝ)) / (a' * δ₁) := by
            rw [one_mul, div_div_eq_mul_div]
        _ ≤ 2 * M₁ * ((2 * a' + 4 * κ) * ((j + 1 : ℕ) : ℝ)) / (a' * δ₁) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden (by positivity))
              (by positivity)
        _ = (2 * M₁ * (2 * a' + 4 * κ) / (a' * δ₁)) * ((j + 1 : ℕ) : ℝ) := by ring
    have hceil : (M : ℝ) < arg + 1 := Nat.ceil_lt_add_one (by dsimp [arg]; positivity)
    have hK_eq : (K : ℝ) = (M : ℝ) + 1 := by simp [K]
    calc (K : ℝ) = (M : ℝ) + 1 := hK_eq
      _ ≤ arg + 2 := by linarith
      _ ≤ (2 * M₁ * (2 * a' + 4 * κ) / (a' * δ₁)) * ((j + 1 : ℕ) : ℝ) + 2 := by linarith
      _ ≤ (2 * M₁ * (2 * a' + 4 * κ) / (a' * δ₁)) * ((j + 1 : ℕ) : ℝ) +
            2 * ((j + 1 : ℕ) : ℝ) := by linarith
      _ = A_K * ((j + 1 : ℕ) : ℝ) := by dsimp [A_K]; ring
  let h : ℝ := (b' - a') / (K : ℝ)
  have hh_pos : 0 < h := by positivity
  have hMh : M₁ * h ≤ η / 2 := by
    have hK_ge : arg ≤ (K : ℝ) := (Nat.le_ceil arg).trans (by dsimp [K]; push_cast; linarith)
    have hh_le : h ≤ η / (2 * M₁) := by
      dsimp [h]
      rw [div_le_div_iff₀ hK_pos (by positivity)]
      calc (b' - a') * (2 * M₁)
          = arg * η := by dsimp [arg]; field_simp [hη_pos.ne']
        _ ≤ (K : ℝ) * η := mul_le_mul_of_nonneg_right hK_ge hη_pos.le
        _ = η * (K : ℝ) := mul_comm _ _
    calc M₁ * h ≤ M₁ * (η / (2 * M₁)) := mul_le_mul_of_nonneg_left hh_le hM₁.le
      _ = η / 2 := by field_simp [hM₁.ne']
  let x : ℕ → ℝ := fun k ↦ a' + (k : ℝ) * h
  have hx0 : x 0 = a' := by simp [x]
  have hxK : x K = b' := by dsimp [x, h]; field_simp [hK_pos.ne']; ring
  have hx_mono : ∀ k : ℕ, x k ≤ x (k + 1) := fun k ↦ by dsimp [x]; push_cast; linarith
  have hx_mem : ∀ k ≤ K, x k ∈ Set.Icc a' b' := fun k hk ↦ by
    refine ⟨by dsimp [x]; nlinarith [hh_pos.le], ?_⟩
    have hle : (k : ℝ) * h ≤ (K : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
    rw [← hxK]; dsimp [x]; linarith
  have hx_sub : ∀ k < K, Set.Icc (x k) (x (k + 1)) ⊆ Set.Icc a' b' := fun k hk r hr ↦
    ⟨(hx_mem k hk.le).1.trans hr.1, hr.2.trans (hx_mem (k + 1) hk).2⟩
  let integrand : ℝ → ℝ := fun r ↦ χ r * gaussianDiffKernel (T * F r)
  have hint_cont : ContinuousOn integrand (Set.Icc a' b') :=
    ((continuous_id.sub continuous_const |>.mul
      (continuous_const.sub continuous_id)).continuousOn).mul
      (continuous_gaussianDiffKernel.comp_continuousOn
        (((continuous_pow j).continuousOn.mul hΦ_cont).const_mul T))
  have hint_split : ∫ r in a'..b', integrand r =
      ∑ k ∈ Finset.range K, ∫ r in x k..x (k + 1), integrand r := by
    rw [← hx0, ← hxK]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).symm
    exact (hint_cont.mono (by
      rw [Set.uIcc_of_le (hx_mono k)]
      exact hx_sub k hk)).intervalIntegrable
  let isRes : ℕ → Prop := fun k ↦ ∃ r₀ ∈ Set.Icc (x k) (x (k + 1)), |Φ r₀| < η / 2
  let E_tail : ℝ := Real.exp (-c₂ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2)
  have harg_exp : ∀ {r : ℝ}, η / 2 ≤ |Φ r| → a' ≤ r →
      c₂ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ (T * F r) ^ 2 / 16 := by
    intro r hrΦ har
    have hr_pos : 0 < r := ha'.trans_le har
    have h1 : c₀ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ)) ≤ 2 * |T * F r| := by
      calc c₀ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ))
          = T * a' ^ j * (c₀ / ((j + 1 : ℕ) : ℝ)) := by ring
        _ ≤ T * r ^ j * η := mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ha'.le har j) hT.le) hη_lb (by positivity) (by positivity)
        _ = 2 * (T * r ^ j * (η / 2)) := by ring
        _ ≤ 2 * (T * r ^ j * |Φ r|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrΦ (by positivity)) zero_le_two
        _ = 2 * |T * F r| := by
            dsimp [F]
            rw [abs_mul, abs_mul, abs_of_nonneg hT.le, abs_of_nonneg (pow_nonneg hr_pos.le j)]
            ring
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow] at hsq
    have hsq_eq : (2 * |T * F r|) ^ 2 = 4 * (T * F r) ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [hsq_eq] at hsq
    dsimp [c₂]
    linarith
  have hnonres_bound : ∀ k < K, ¬ isRes k →
      |∫ r in x k..x (k + 1), integrand r| ≤ (x (k + 1) - x k) * E_tail := by
    intro k hk hnr
    have hsub := hx_sub k hk
    have hpt : ∀ r ∈ Set.Icc (x k) (x (k + 1)), |integrand r| ≤ E_tail := by
      intro r hr
      have hrI := hsub hr
      have hΦ_ge : η / 2 ≤ |Φ r| := by
        by_contra hlt; exact hnr ⟨r, hr, not_le.mp hlt⟩
      have hexp : c₂ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ (T * F r) ^ 2 / 8 :=
        (harg_exp hΦ_ge hrI.1).trans (by linarith [sq_nonneg (T * F r)])
      have hψ : |gaussianDiffKernel (T * F r)| ≤ E_tail :=
        (abs_gaussianDiffKernel_le _).trans (Real.exp_le_exp.mpr (by linarith))
      dsimp [integrand]
      rw [abs_mul, abs_of_nonneg (hχ_bounds r hrI).1]
      exact (mul_le_mul (hχ_bounds r hrI).2 hψ (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    rw [intervalIntegral.integral_of_le (hx_mono k)]
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := volume.restrict (Set.Ioc (x k) (x (k + 1)))) (C := E_tail)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_eq_abs]; exact hpt r ⟨hr.1.le, hr.2⟩)
    rw [Real.norm_eq_abs, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_real_Ioc_of_le (hx_mono k), mul_comm] at hnorm
    exact hnorm
  have hres_Φ_lt : ∀ k < K, isRes k → ∀ r ∈ Set.Icc (x k) (x (k + 1)), |Φ r| < η := by
    rintro k hk ⟨r₀, hr₀, hΦ₀⟩ r hr
    have hsub := hx_sub k hk
    have hconv : Convex ℝ (Set.Icc a' b') := convex_Icc a' b'
    have hdiff_r : |Φ r - Φ r₀| ≤ M₁ * |r - r₀| := by
      simpa [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hΦ1 t ht).hasDerivWithinAt)
        (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hB1 t ht) (hsub hr₀) (hsub hr)
    have hr_dist : |r - r₀| ≤ h := by
      rw [abs_le]; dsimp [x] at hr hr₀
      have : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      exact ⟨by linarith [hr.1, hr₀.2], by linarith [hr.2, hr₀.1]⟩
    have htri : |Φ r| ≤ |Φ r - Φ r₀| + |Φ r₀| := by
      simpa [sub_add_cancel] using abs_add_le (Φ r - Φ r₀) (Φ r₀)
    linarith [hdiff_r.trans ((mul_le_mul_of_nonneg_left hr_dist hM₁.le).trans hMh)]
  have hres_F' : ∀ k < K, isRes k → ∀ r ∈ Set.Icc (x k) (x (k + 1)), c_d * r ^ j ≤ |F' r| :=
    fun k hk hres r hr ↦ hF1_lb r (hx_sub k hk hr) (hres_Φ_lt k hk hres r hr)
  let f : ℕ → ℝ := fun k ↦ (χ (x k) / (T * F' (x k))) * gaussianDiffAntideriv (T * F (x k))
  let a : ℕ → ℝ := fun k ↦ if isRes k then 1 else 0
  let I : ℕ → ℝ := fun k ↦ ∫ r in x k..x (k + 1), integrand r
  have hres_ibp : ∀ k < K, isRes k →
      |I k - (f (k + 1) - f k)| ≤
        (16 * Real.sqrt Real.pi * C_H) * ((j + 1 : ℕ) : ℝ) ^ 2 / (T ^ 2 * a' ^ (2 * j)) := by
    intro k hk hres
    have hsub_oo : Set.Ioo (x k) (x (k + 1)) ⊆ Set.Ioo a' b' := fun r hr ↦
      ⟨(hx_mem k hk.le).1.trans_lt hr.1, hr.2.trans_le (hx_mem (k + 1) hk).2⟩
    obtain ⟨I_der, hI_eq, hI_bd⟩ := resonant_ibp_interval_bound ha' hb' hc_d hC_F2 hT hM₀
      (hx_mono k) (hx_sub k hk) hsub_oo j hΦ_cont hΦ'_cont hΦ''_meas hB0 hB1 hF1 hF2 hF2_bd
      (hres_F' k hk hres)
    have hsub_eq : I k - (f (k + 1) - f k) = -I_der := by
      dsimp [I, f]; rw [hI_eq]; ring
    rw [hsub_eq, abs_neg]
    exact hI_bd
  have hsplit_sum : ∑ k ∈ Finset.range K, I k =
      (∑ k ∈ Finset.range K, if isRes k then 0 else I k) +
      (∑ k ∈ Finset.range K, a k * (f (k + 1) - f k)) +
      (∑ k ∈ Finset.range K, if isRes k then I k - (f (k + 1) - f k) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [a]; split_ifs <;> ring
  have hsum1 : |∑ k ∈ Finset.range K, if isRes k then 0 else I k| ≤ E_tail := by
    calc |∑ k ∈ Finset.range K, if isRes k then 0 else I k|
        ≤ ∑ k ∈ Finset.range K, |if isRes k then 0 else I k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, (x (k + 1) - x k) * E_tail := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          split_ifs with hr
          · rw [abs_zero]
            exact mul_nonneg (sub_nonneg.mpr (hx_mono k)) (Real.exp_pos _).le
          · exact hnonres_bound k (Finset.mem_range.mp hk) hr
      _ = (∑ k ∈ Finset.range K, (x (k + 1) - x k)) * E_tail := (Finset.sum_mul _ _ _).symm
      _ = (b' - a') * E_tail := by rw [Finset.sum_range_sub x K, hx0, hxK]
      _ ≤ 1 * E_tail := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = E_tail := one_mul _
  have hsum2 : |∑ k ∈ Finset.range K, a k * (f (k + 1) - f k)| ≤
      (2 * A_K / c_d) * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) * E_tail := by
    have hf0 : f 0 = 0 := by dsimp [f, χ]; rw [hx0, sub_self, zero_mul, zero_div, zero_mul]
    have hfK : f K = 0 := by dsimp [f, χ]; rw [hxK, sub_self, mul_zero, zero_div, zero_mul]
    have htel : ∑ k ∈ Finset.range K, a k * (f (k + 1) - f k) =
        ∑ k ∈ Finset.range M, (a k - a (k + 1)) * f (k + 1) := by
      dsimp [K]
      rw [telescoping_indicator_sub a f M, hf0, show M + 1 = K by rfl, hfK]
      ring
    rw [htel]
    have hnode : ∀ k ∈ Finset.range M,
        |(a k - a (k + 1)) * f (k + 1)| ≤ (2 / c_d) / (T * a' ^ j) * E_tail := by
      intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      have h_cross : ∀ k₁ k₂ : ℕ, k₁ < K → k₂ < K → isRes k₁ → ¬ isRes k₂ →
          x (k + 1) ∈ Set.Icc (x k₁) (x k₁ + h) → x (k + 1) ∈ Set.Icc (x k₂) (x k₂ + h) →
          |f (k + 1)| ≤ (2 / c_d) / (T * a' ^ j) * E_tail := by
        intro k₁ k₂ hk₁ _ hr₁ hr₂ hm₁ hm₂
        have heq_step : ∀ m : ℕ, x (m + 1) = x m + h := fun m ↦ by
          dsimp [x]; push_cast; ring
        have hm₁' : x (k + 1) ∈ Set.Icc (x k₁) (x (k₁ + 1)) := by rwa [heq_step]
        have hm₂' : x (k + 1) ∈ Set.Icc (x k₂) (x (k₂ + 1)) := by rwa [heq_step]
        have hmem_I : x (k + 1) ∈ Set.Icc a' b' := hx_mem (k + 1) (by omega)
        have hF'_bd : c_d * a' ^ j ≤ |F' (x (k + 1))| :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le hmem_I.1 j) hc_d.le).trans
            (hres_F' k₁ hk₁ hr₁ (x (k + 1)) hm₁')
        have hΦ_ge : η / 2 ≤ |Φ (x (k + 1))| := by
          by_contra hlt; exact hr₂ ⟨x (k + 1), hm₂', not_le.mp hlt⟩
        have hexp : c₂ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
            (T * F (x (k + 1))) ^ 2 / 16 :=
          (harg_exp hΦ_ge hmem_I.1).trans (by linarith [sq_nonneg (T * F (x (k + 1)))])
        have hΨ_bd : |gaussianDiffAntideriv (T * F (x (k + 1)))| ≤ 2 * E_tail :=
          (abs_gaussianDiffAntideriv_le _).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
        have hχ_k : |χ (x (k + 1)) / (T * F' (x (k + 1)))| ≤ 1 / (T * c_d * a' ^ j) := by
          rw [abs_div, abs_of_nonneg (hχ_bounds _ hmem_I).1, abs_mul, abs_of_nonneg hT.le]
          exact div_le_div₀ zero_le_one (hχ_bounds _ hmem_I).2 (by positivity)
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF'_bd hT.le)
        dsimp [f]
        rw [abs_mul]
        calc |χ (x (k + 1)) / (T * F' (x (k + 1)))| * |gaussianDiffAntideriv (T * F (x (k + 1)))|
            ≤ (1 / (T * c_d * a' ^ j)) * (2 * E_tail) :=
              mul_le_mul hχ_k hΨ_bd (abs_nonneg _) (by positivity)
          _ = (2 / c_d) / (T * a' ^ j) * E_tail := by ring
      have heq_step : ∀ m : ℕ, x (m + 1) = x m + h := fun m ↦ by dsimp [x]; push_cast; ring
      have hm_self : x (k + 1) ∈ Set.Icc (x k) (x k + h) := by
        rw [← heq_step]; exact ⟨hx_mono k, le_rfl⟩
      have hm_next : x (k + 1) ∈ Set.Icc (x (k + 1)) (x (k + 1) + h) := by
        rw [← heq_step]; exact ⟨le_rfl, hx_mono (k + 1)⟩
      by_cases h1 : isRes k <;> by_cases h2 : isRes (k + 1)
      · simp only [a, h1, h2, ↓reduceIte, sub_self, zero_mul, abs_zero]; positivity
      · have hdiff : |a k - a (k + 1)| = 1 := by simp [a, h1, h2]
        rw [abs_mul, hdiff, one_mul]
        exact h_cross k (k + 1) (by omega) (by omega) h1 h2 hm_self hm_next
      · have hdiff : |a k - a (k + 1)| = 1 := by simp [a, h1, h2]
        rw [abs_mul, hdiff, one_mul]
        exact h_cross (k + 1) k (by omega) (by omega) h2 h1 hm_next hm_self
      · simp only [a, h1, h2, ↓reduceIte, sub_self, zero_mul, abs_zero]
        positivity
    calc |∑ k ∈ Finset.range M, (a k - a (k + 1)) * f (k + 1)|
        ≤ ∑ k ∈ Finset.range M, |(a k - a (k + 1)) * f (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range M, (2 / c_d) / (T * a' ^ j) * E_tail :=
          Finset.sum_le_sum hnode
      _ = (M : ℝ) * ((2 / c_d) / (T * a' ^ j) * E_tail) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (A_K * ((j + 1 : ℕ) : ℝ)) * ((2 / c_d) / (T * a' ^ j) * E_tail) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (show (M : ℝ) ≤ (K : ℝ) by dsimp [K]; push_cast; linarith).trans hK_le
      _ = (2 * A_K / c_d) * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) * E_tail := by ring
  have hsum3 : |∑ k ∈ Finset.range K, if isRes k then I k - (f (k + 1) - f k) else 0| ≤
      C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / (T ^ 2 * a' ^ (2 * j)) := by
    calc |∑ k ∈ Finset.range K, if isRes k then I k - (f (k + 1) - f k) else 0|
        ≤ ∑ k ∈ Finset.range K, |if isRes k then I k - (f (k + 1) - f k) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range K,
            (16 * Real.sqrt Real.pi * C_H) * ((j + 1 : ℕ) : ℝ) ^ 2 / (T ^ 2 * a' ^ (2 * j)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          split_ifs with hr
          · exact hres_ibp k (Finset.mem_range.mp hk) hr
          · rw [abs_zero]; positivity
      _ = (K : ℝ) * ((16 * Real.sqrt Real.pi * C_H) * ((j + 1 : ℕ) : ℝ) ^ 2 /
            (T ^ 2 * a' ^ (2 * j))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (A_K * ((j + 1 : ℕ) : ℝ)) * ((16 * Real.sqrt Real.pi * C_H) *
            ((j + 1 : ℕ) : ℝ) ^ 2 / (T ^ 2 * a' ^ (2 * j))) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / (T ^ 2 * a' ^ (2 * j)) := by
          dsimp [C₃]; ring
  calc |∫ r in a'..b', (r - a') * (b' - r) * gaussianDiffKernel (T * r ^ j * Φ r)|
      = |∑ k ∈ Finset.range K, I k| := by
        rw [show (fun r ↦ (r - a') * (b' - r) * gaussianDiffKernel (T * r ^ j * Φ r)) = integrand
          from funext fun r ↦ by dsimp [integrand, χ, F]; rw [mul_assoc T]]
        rw [hint_split]
    _ ≤ |∑ k ∈ Finset.range K, if isRes k then 0 else I k| +
          |∑ k ∈ Finset.range K, a k * (f (k + 1) - f k)| +
          |∑ k ∈ Finset.range K, if isRes k then I k - (f (k + 1) - f k) else 0| := by
        rw [hsplit_sum]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ E_tail + (2 * A_K / c_d) * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) * E_tail +
          C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / (T ^ 2 * a' ^ (2 * j)) :=
        add_le_add (add_le_add hsum1 hsum2) hsum3
    _ ≤ C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) * E_tail +
          C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / (T ^ 2 * a' ^ (2 * j)) := by
        refine add_le_add ?_ le_rfl
        have h1 : (1 : ℝ) ≤ C₁ := le_max_left _ _
        have h2 : 2 * A_K / c_d ≤ C₁ := le_max_right _ _
        have hsum_coef : 1 + (2 * A_K / c_d) * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) ≤
            C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) := by
          have hr_nn : 0 ≤ ((j + 1 : ℕ) : ℝ) / (T * a' ^ j) := by positivity
          calc 1 + (2 * A_K / c_d) * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j))
              ≤ C₁ + C₁ * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) :=
                add_le_add h1 (mul_le_mul_of_nonneg_right h2 hr_nn)
            _ = C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) := by ring
        calc E_tail + (2 * A_K / c_d) * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) * E_tail
            = (1 + (2 * A_K / c_d) * (((j + 1 : ℕ) : ℝ) / (T * a' ^ j))) * E_tail := by ring
          _ ≤ (C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (T * a' ^ j))) * E_tail :=
              mul_le_mul_of_nonneg_right hsum_coef (Real.exp_pos _).le

end PaperLib.Dynamics
