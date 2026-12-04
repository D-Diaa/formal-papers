module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuous Kronecker Lemma, Power-Weighted Averaging, and Integrating-Factor Decay

This module develops continuous and shifted discrete Kronecker lemmas, power-weighted continuous
and discrete Cesàro decay theorems, and first-order differential and discrete integrating-factor
bounds and asymptotic decay criteria:

1. **Continuous Kronecker's lemma (Attouch–Chbani–Riahi)**: if `φ ∈ L¹((δ, ∞))` and `ψ` is
   positive, monotone on `[δ, ∞)`, and diverges to `+∞`, then `ψ * φ` is interval-integrable on
   `[δ, t]` (`MeasureTheory.intervalIntegrable_mul_of_monotoneOn`) and
   `(ψ t)⁻¹ * ∫ s in δ..t, ψ s * φ s → 0` as `t → +∞`
   (`Filter.tendsto_inv_mul_integral_kronecker`).
2. **Power-weighted continuous Cesàro decay**: for `p > 0`, `T > 0`, and `h` continuous on
   `[T, ∞)` with `h t → 0`, one has `t ^ (-p) * ∫ s in T..t, s ^ (p - 1) * h s → 0` as `t → +∞`
   (`Filter.tendsto_rpow_neg_mul_integral_rpow_mul_zero`).
3. **Shifted discrete Kronecker lemmas and power-weighted sum decay**: shifted `Ico` and `Icc`
   versions of Kronecker's lemma deduced from `Filter.tendsto_inv_smul_sum_kronecker`
   (`Filter.tendsto_inv_mul_sum_Ico_kronecker`, `Filter.tendsto_inv_mul_sum_Icc_kronecker`), and
   discrete power-weighted Cesàro decay
   `(k : ℝ) ^ (-p) * ∑ i ∈ Finset.Ico K k, (i : ℝ) ^ (p - 1) * h i → 0`
   (`Filter.tendsto_rpow_neg_mul_sum_Ico_rpow_mul_zero`).
4. **Differential and discrete integrating-factor decay and boundedness**: asymptotic decay for
   nonnegative solutions of `w' + c * w ≤ c * h` when `∫ c = +∞` and `h → 0`
   (`ODE.tendsto_zero_of_deriv_add_mul_le`), explicit power-law and uniform bounds for
   `E' + (c / t) * E ≤ C / t` (`ODE.le_of_deriv_add_div_le`, `ODE.le_max_of_deriv_add_div_le`),
   and exact product and uniform bounds for the implicit discrete analogue
   `E (k + 1) - E k + (c / (k + 1)) * E (k + 1) ≤ C / (k + 1)`
   (`Filter.le_prod_add_of_diff_add_div_succ_le`, `Filter.le_of_diff_add_div_succ_le`).
5. **Non-vacuity and sharpness witnesses**: active witness `φ(s) = s⁻²`, `ψ(t) = t` on `[1, ∞)`
   (`Filter.tendsto_inv_mul_integral_rpow_neg_two`), bounded-weight sharpness counterexample
   `ψ ≡ 1` (`Filter.not_tendsto_inv_mul_integral_kronecker_of_const`), and integrable-damping
   sharpness counterexample `c(t) = t⁻²`, `w(t) = exp(t⁻¹)`
   (`ODE.not_tendsto_zero_of_integrable_damping`).

## Main declarations

* `MeasureTheory.intervalIntegrable_mul_of_monotoneOn`: interval integrability of `ψ * φ` on
  `δ..t` (`δ ≤ t`) for monotone `ψ` on `[δ, ∞)` and `φ ∈ L¹((δ, ∞))`.
* `Filter.tendsto_inv_mul_integral_kronecker`: continuous Kronecker's lemma for `L¹((δ, ∞))`
  functions and diverging positive monotone weights.
* `Filter.tendsto_rpow_neg_mul_integral_rpow_mul_zero`: power-weighted continuous Cesàro decay.
* `Filter.tendsto_inv_mul_sum_Ico_kronecker`, `Filter.tendsto_inv_mul_sum_Icc_kronecker`: shifted
  discrete Kronecker lemmas on `Finset.Ico` and `Finset.Icc`.
* `Filter.tendsto_rpow_neg_mul_sum_Ico_rpow_mul_zero`: power-weighted discrete Cesàro decay.
* `ODE.tendsto_zero_of_deriv_add_mul_le`: integrating-factor asymptotic decay for
  `w' + c * w ≤ c * h`.
* `ODE.le_of_deriv_add_div_le`, `ODE.le_max_of_deriv_add_div_le`: power-law and uniform
  integrating-factor bounds for `E' + (c / t) * E ≤ C / t`.
* `Filter.le_prod_add_of_diff_add_div_succ_le`, `Filter.le_of_diff_add_div_succ_le`: exact product
  and uniform bounds for implicit first-order discrete damping inequalities.
* `Filter.tendsto_inv_mul_integral_rpow_neg_two`,
  `Filter.not_tendsto_inv_mul_integral_kronecker_of_const`,
  `ODE.not_tendsto_zero_of_integrable_damping`: active non-vacuity and sharpness witnesses.
-/

public section

open Filter Finset MeasureTheory Set Topology

/-! ### Continuous Kronecker's lemma -/

namespace MeasureTheory

/-- If `φ` is integrable on `(δ, ∞)` and `ψ` is monotone on `[δ, ∞)`, then `s ↦ ψ s * φ s` is
interval-integrable on `δ..t` for every `t ≥ δ`. -/
theorem intervalIntegrable_mul_of_monotoneOn {δ t : ℝ} {φ ψ : ℝ → ℝ}
    (ht : δ ≤ t) (hφ : IntegrableOn φ (Ioi δ)) (hψ : MonotoneOn ψ (Ici δ)) :
    IntervalIntegrable (fun s ↦ ψ s * φ s) volume δ t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioc δ t)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
      (hψ.mono (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))).aestronglyMeasurable
  refine (hφ.mono_set Ioc_subset_Ioi_self).bdd_mul (c := max |ψ δ| |ψ t|) hψ_meas ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left |ψ δ| |ψ t|)).trans
      ((neg_abs_le (ψ δ)).trans (hψ Set.self_mem_Ici hs.1.le hs.1.le)),
    (hψ hs.1.le ht hs.2).trans ((le_abs_self (ψ t)).trans (le_max_right |ψ δ| |ψ t|))⟩

end MeasureTheory

namespace Filter

private lemma tendsto_inv_mul_integral_kronecker_nonneg {δ : ℝ} {φ ψ : ℝ → ℝ}
    (hφ_nonneg : ∀ s ∈ Ioi δ, 0 ≤ φ s) (hφ_int : IntegrableOn φ (Ioi δ))
    (hψ_pos : ∀ s ∈ Ici δ, 0 < ψ s) (hψ_mono : MonotoneOn ψ (Ici δ))
    (hψ_top : Tendsto ψ atTop atTop) :
    Tendsto (fun t ↦ (ψ t)⁻¹ * ∫ s in δ..t, ψ s * φ s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim :
      Tendsto (fun M ↦ (∫ s in Ioi δ, φ s) - ∫ s in δ..M, φ s) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∫ s in Ioi δ, φ s)).sub
      (intervalIntegral_tendsto_integral_Ioi δ hφ_int tendsto_id)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
  set M : ℝ := max δ M₀
  have hδM : δ ≤ M := le_max_left δ M₀
  have hM_tail : (∫ s in Ioi δ, φ s) - ∫ s in δ..M, φ s < ε / 2 := by
    have hdist := hM₀ M (le_max_right δ M₀)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hhead_lim : Tendsto (fun t ↦ (ψ t)⁻¹ * ∫ s in δ..M, ψ s * φ s) atTop (𝓝 0) := by
    simpa [zero_mul] using hψ_top.inv_tendsto_atTop.mul_const (∫ s in δ..M, ψ s * φ s)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhead_lim) (ε / 2) (half_pos hε)
  refine ⟨max M N₀, fun t ht ↦ ?_⟩
  have hMt : M ≤ t := (le_max_left M N₀).trans ht
  have hδt : δ ≤ t := hδM.trans hMt
  have hψt_pos : 0 < ψ t := hψ_pos t hδt
  have hint_δM := intervalIntegrable_mul_of_monotoneOn hδM hφ_int hψ_mono
  have hint_Mt := intervalIntegrable_mul_of_monotoneOn hMt
    (hφ_int.mono_set (Ioi_subset_Ioi hδM)) (hψ_mono.mono (Ici_subset_Ici.mpr hδM))
  have hφ_δM : IntervalIntegrable φ volume δ M :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδM).mpr (hφ_int.mono_set Ioc_subset_Ioi_self)
  have hφ_Mt : IntervalIntegrable φ volume M t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hMt).mpr
      (hφ_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hδM)))
  have hnonneg : 0 ≤ ∫ s in δ..t, ψ s * φ s := by
    rw [intervalIntegral.integral_of_le hδt]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg (hψ_pos s hs.1.le).le (hφ_nonneg s hs.1)
  have htail_le : ∫ s in M..t, ψ s * φ s ≤ ψ t * ∫ s in M..t, φ s := by
    rw [intervalIntegral.integral_of_le hMt, intervalIntegral.integral_of_le hMt,
      ← integral_const_mul]
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hMt).mp hint_Mt)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hMt).mp hφ_Mt).const_mul (ψ t))
      measurableSet_Ioc fun s hs ↦
        mul_le_mul_of_nonneg_right (hψ_mono (hδM.trans hs.1.le) hδt hs.2)
          (hφ_nonneg s (lt_of_le_of_lt hδM hs.1))
  have hφ_le_Ioi : ∫ s in δ..t, φ s ≤ ∫ s in Ioi δ, φ s := by
    rw [intervalIntegral.integral_of_le hδt]
    exact setIntegral_mono_set hφ_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hφ_nonneg))
      Ioc_subset_Ioi_self.eventuallySubset
  have hφ_Mt_lt : ∫ s in M..t, φ s < ε / 2 := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hφ_δM hφ_Mt]
  have hhead_lt : (ψ t)⁻¹ * ∫ s in δ..M, ψ s * φ s < ε / 2 := by
    have hdist := hN₀ t ((le_max_right M N₀).trans ht)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have htail_mul : (ψ t)⁻¹ * ∫ s in M..t, ψ s * φ s < ε / 2 := by
    calc
      (ψ t)⁻¹ * ∫ s in M..t, ψ s * φ s ≤ (ψ t)⁻¹ * (ψ t * ∫ s in M..t, φ s) :=
        mul_le_mul_of_nonneg_left htail_le (inv_nonneg.mpr hψt_pos.le)
      _ = ∫ s in M..t, φ s := by rw [← mul_assoc, inv_mul_cancel₀ hψt_pos.ne', one_mul]
      _ < ε / 2 := hφ_Mt_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hψt_pos.le) hnonneg),
    ← intervalIntegral.integral_add_adjacent_intervals hint_δM hint_Mt, mul_add]
  linarith

/-- **Continuous Kronecker's lemma (Attouch–Chbani–Riahi).** Let `δ : ℝ`, let `φ : ℝ → ℝ` be
integrable on `(δ, ∞)`, and let `ψ : ℝ → ℝ` be strictly positive and monotone on `[δ, ∞)` with
`ψ t → +∞` as `t → +∞`. Then `(ψ t)⁻¹ * ∫ s in δ..t, ψ s * φ s → 0` as `t → +∞`. -/
theorem tendsto_inv_mul_integral_kronecker {δ : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi δ)) (hψ_pos : ∀ s ∈ Ici δ, 0 < ψ s)
    (hψ_mono : MonotoneOn ψ (Ici δ)) (hψ_top : Tendsto ψ atTop atTop) :
    Tendsto (fun t ↦ (ψ t)⁻¹ * ∫ s in δ..t, ψ s * φ s) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_inv_mul_integral_kronecker_nonneg
    (φ := fun s ↦ |φ s|) (fun _ _ ↦ abs_nonneg _) hφ.abs hψ_pos hψ_mono hψ_top)
  filter_upwards [eventually_ge_atTop δ] with t ht
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hψ_pos t ht).le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hψ_pos t ht).le)
  calc
    ‖∫ s in δ..t, ψ s * φ s‖ ≤ ∫ s in δ..t, ‖ψ s * φ s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ = ∫ s in δ..t, ψ s * |φ s| := intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hψ_pos s hs.1)]

/-! ### Power-weighted continuous Cesàro decay -/

/-- **Power-weighted continuous Cesàro decay.** For `p > 0`, `T > 0`, and a function `h : ℝ → ℝ`
that is continuous on `[T, ∞)` and converges to `0` at `+∞`, the weighted average
`t ^ (-p) * ∫ s in T..t, s ^ (p - 1) * h s` converges to `0` as `t → +∞`. -/
theorem tendsto_rpow_neg_mul_integral_rpow_mul_zero {p T : ℝ} {h : ℝ → ℝ}
    (hp : 0 < p) (hT : 0 < T) (hh_cont : ContinuousOn h (Ici T))
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun t ↦ t ^ (-p) * ∫ s in T..t, s ^ (p - 1) * h s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hh_lim) (p * ε / 2) (by positivity)
  set M : ℝ := max T M₀
  have hTM : T ≤ M := le_max_left T M₀
  have hM_pos : 0 < M := lt_of_lt_of_le hT hTM
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (p - 1)) (Ici T) := fun s hs ↦
    (Real.continuousAt_rpow_const s (p - 1) (Or.inl (lt_of_lt_of_le hT hs).ne')).continuousWithinAt
  have hint_fn : ContinuousOn (fun s : ℝ ↦ s ^ (p - 1) * h s) (Ici T) := hpow_cont.mul hh_cont
  have hhead_lim :
      Tendsto (fun t : ℝ ↦ t ^ (-p) * |∫ s in T..M, s ^ (p - 1) * h s|) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_rpow_neg_atTop hp).mul_const |∫ s in T..M, s ^ (p - 1) * h s|
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhead_lim) (ε / 2) (half_pos hε)
  refine ⟨max M N₀, fun t ht ↦ ?_⟩
  have hMt : M ≤ t := (le_max_left M N₀).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT (hTM.trans hMt)
  have hsub_Mt : Set.uIcc M t ⊆ Ici T := by
    rw [Set.uIcc_of_le hMt]; exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hTM)
  have hint_TM : IntervalIntegrable (fun s ↦ s ^ (p - 1) * h s) volume T M :=
    (hint_fn.mono (by rw [Set.uIcc_of_le hTM]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint_Mt : IntervalIntegrable (fun s ↦ s ^ (p - 1) * h s) volume M t :=
    (hint_fn.mono hsub_Mt).intervalIntegrable
  have hpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (p - 1)) volume M t :=
    (hpow_cont.mono hsub_Mt).intervalIntegrable
  have htail_bound : |∫ s in M..t, s ^ (p - 1) * h s| ≤ (ε / 2) * t ^ p := by
    calc
      |∫ s in M..t, s ^ (p - 1) * h s| ≤ ∫ s in M..t, |s ^ (p - 1) * h s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ s ^ (p - 1) * h s) hMt
      _ ≤ ∫ s in M..t, s ^ (p - 1) * (p * ε / 2) :=
        intervalIntegral.integral_mono_on hMt hint_Mt.abs (hpow_int.mul_const _) fun s hs ↦ by
          have hs_pos : 0 < s := lt_of_lt_of_le hM_pos hs.1
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
          have hdist := hM₀ s ((le_max_right T M₀).trans hs.1)
          rw [Real.dist_eq, sub_zero] at hdist
          exact mul_le_mul_of_nonneg_left hdist.le (Real.rpow_nonneg hs_pos.le _)
      _ = ((t ^ p - M ^ p) / p) * (p * ε / 2) := by
        rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith))]
        ring_nf
      _ ≤ (t ^ p / p) * (p * ε / 2) := by
        have hMp : 0 ≤ M ^ p := Real.rpow_nonneg hM_pos.le p
        exact mul_le_mul_of_nonneg_right (by gcongr; linarith) (by positivity)
      _ = (ε / 2) * t ^ p := by field_simp [hp.ne']
  have hhead_lt : t ^ (-p) * |∫ s in T..M, s ^ (p - 1) * h s| < ε / 2 := by
    have hdist := hN₀ t ((le_max_right M N₀).trans ht)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (abs_nonneg _))] at hdist
    exact hdist
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
    ← intervalIntegral.integral_add_adjacent_intervals hint_TM hint_Mt]
  calc
    t ^ (-p) * |(∫ s in T..M, s ^ (p - 1) * h s) + ∫ s in M..t, s ^ (p - 1) * h s|
        ≤ t ^ (-p) * |∫ s in T..M, s ^ (p - 1) * h s| +
          t ^ (-p) * |∫ s in M..t, s ^ (p - 1) * h s| := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg ht_pos.le _)
    _ ≤ t ^ (-p) * |∫ s in T..M, s ^ (p - 1) * h s| + t ^ (-p) * ((ε / 2) * t ^ p) := by gcongr
    _ = t ^ (-p) * |∫ s in T..M, s ^ (p - 1) * h s| + ε / 2 := by
      rw [mul_left_comm, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ < ε := by linarith

/-! ### Shifted discrete Kronecker lemmas and power-weighted sum decay -/

/-- **Shifted discrete Kronecker's lemma (`Finset.Ico` form).** Let `K₀ : ℕ`, let `φ : ℕ → ℝ`
have convergent shifted partial sums `∑ j ∈ Finset.Ico K₀ n, φ j → c`, and let `ψ : ℕ → ℝ` be
positive and nondecreasing on `[K₀, ∞)` with `ψ k → +∞`. Then
`(ψ k)⁻¹ * ∑ j ∈ Finset.Ico K₀ k, ψ j * φ j → 0` as `k → ∞`. -/
theorem tendsto_inv_mul_sum_Ico_kronecker {K₀ : ℕ} {φ ψ : ℕ → ℝ} {c : ℝ}
    (hφ : Tendsto (fun n ↦ ∑ j ∈ Finset.Ico K₀ n, φ j) atTop (𝓝 c))
    (hψ_pos : ∀ k ≥ K₀, 0 < ψ k)
    (hψ_mono : ∀ k₁ k₂, K₀ ≤ k₁ → k₁ ≤ k₂ → ψ k₁ ≤ ψ k₂)
    (hψ_top : Tendsto ψ atTop atTop) :
    Tendsto (fun k ↦ (ψ k)⁻¹ * ∑ j ∈ Finset.Ico K₀ k, ψ j * φ j) atTop (𝓝 0) := by
  have hshift : Tendsto (fun m ↦ K₀ + m) atTop atTop :=
    (tendsto_add_atTop_nat K₀).congr fun m ↦ Nat.add_comm m K₀
  have ha_lim : Tendsto (fun n ↦ ∑ m ∈ Finset.range n, φ (K₀ + m)) atTop (𝓝 c) :=
    (hφ.comp hshift).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hkron := tendsto_inv_smul_sum_kronecker
    (fun m ↦ hψ_pos (K₀ + m) (Nat.le_add_right K₀ m))
    (fun m₁ m₂ hm ↦ hψ_mono (K₀ + m₁) (K₀ + m₂)
      (Nat.le_add_right K₀ m₁) (Nat.add_le_add_left hm K₀))
    (hψ_top.comp hshift) ha_lim
  rw [← tendsto_add_atTop_iff_nat K₀]
  refine hkron.congr fun n ↦ ?_
  simp only [smul_eq_mul, Nat.add_comm K₀ n]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

/-- **Shifted discrete Kronecker's lemma (`Finset.Icc` form).** Let `K₀ : ℕ`, let `φ : ℕ → ℝ`
have convergent shifted partial sums `∑ j ∈ Finset.Icc K₀ n, φ j → c`, and let `ψ : ℕ → ℝ` be
positive and nondecreasing on `[K₀, ∞)` with `ψ k → +∞`. Then
`(ψ k)⁻¹ * ∑ j ∈ Finset.Icc K₀ k, ψ j * φ j → 0` as `k → ∞`. -/
theorem tendsto_inv_mul_sum_Icc_kronecker {K₀ : ℕ} {φ ψ : ℕ → ℝ} {c : ℝ}
    (hφ : Tendsto (fun n ↦ ∑ j ∈ Finset.Icc K₀ n, φ j) atTop (𝓝 c))
    (hψ_pos : ∀ k ≥ K₀, 0 < ψ k)
    (hψ_mono : ∀ k₁ k₂, K₀ ≤ k₁ → k₁ ≤ k₂ → ψ k₁ ≤ ψ k₂)
    (hψ_top : Tendsto ψ atTop atTop) :
    Tendsto (fun k ↦ (ψ k)⁻¹ * ∑ j ∈ Finset.Icc K₀ k, ψ j * φ j) atTop (𝓝 0) := by
  have hφ_Ico : Tendsto (fun n ↦ ∑ j ∈ Finset.Ico K₀ n, φ j) atTop (𝓝 c) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hφ.congr fun n ↦ by rw [← Finset.Ico_succ_right_eq_Icc]; rfl
  have hφ_zero : Tendsto φ atTop (𝓝 0) := by
    refine (by simpa [sub_self] using hφ.sub hφ_Ico :
      Tendsto (fun k ↦ (∑ j ∈ Finset.Icc K₀ k, φ j) - ∑ j ∈ Finset.Ico K₀ k, φ j)
        atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hIcc : Finset.Icc K₀ k = Finset.Ico K₀ (k + 1) := (Finset.Ico_succ_right_eq_Icc K₀ k).symm
    rw [hIcc, Finset.sum_Ico_succ_top hk, add_sub_cancel_left]
  have hsum : Tendsto
      (fun k ↦ (ψ k)⁻¹ * (∑ j ∈ Finset.Ico K₀ k, ψ j * φ j) + φ k) atTop (𝓝 0) := by
    simpa [add_zero] using
      (tendsto_inv_mul_sum_Ico_kronecker hφ_Ico hψ_pos hψ_mono hψ_top).add hφ_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hIcc : Finset.Icc K₀ k = Finset.Ico K₀ (k + 1) := (Finset.Ico_succ_right_eq_Icc K₀ k).symm
  rw [hIcc, Finset.sum_Ico_succ_top hk, mul_add,
    ← mul_assoc, inv_mul_cancel₀ (hψ_pos k hk).ne', one_mul]

private lemma sum_Ico_rpow_sub_one_le {p : ℝ} {M k : ℕ} (hp : 0 < p) (hM : 1 ≤ M) (hMk : M ≤ k) :
    ∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) ≤ max 1 p⁻¹ * (k : ℝ) ^ p := by
  by_cases hp1 : 1 ≤ p
  · have hstep : ∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) ≤
        ∑ _i ∈ Finset.Ico M k, (k : ℝ) ^ (p - 1) :=
      Finset.sum_le_sum fun i hi ↦
        Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le)
          (by linarith)
    calc
      ∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1)
          ≤ ((k - M : ℕ) : ℝ) * (k : ℝ) ^ (p - 1) := by
        simpa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using hstep
      _ ≤ (k : ℝ) * (k : ℝ) ^ (p - 1) := by gcongr; exact_mod_cast Nat.sub_le k M
      _ = (k : ℝ) ^ p := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hM.trans hMk)
        rw [← Real.rpow_one_add' hk_pos.le (by linarith)]; ring_nf
      _ ≤ max 1 p⁻¹ * (k : ℝ) ^ p := by
        simpa using mul_le_mul_of_nonneg_right (le_max_left 1 p⁻¹)
          (Real.rpow_nonneg (Nat.cast_nonneg k) p)
  · push Not at hp1
    have hterm : ∀ j : ℕ, p * ((j + 1 : ℕ) : ℝ) ^ (p - 1) ≤
        ((j + 1 : ℕ) : ℝ) ^ p - (j : ℝ) ^ p := fun j ↦ by
      rcases j with _ | j
      · simpa [Real.zero_rpow hp.ne'] using hp1.le
      · set a : ℝ := ((j + 1 : ℕ) : ℝ)
        set b : ℝ := ((j + 2 : ℕ) : ℝ)
        have ha_pos : 0 < a := by positivity
        have hab : a < b := by dsimp [a, b]; push_cast; linarith
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
          (fun x ↦ p * x ^ (p - 1)) hab
          (fun x hx ↦ (Real.continuousAt_rpow_const x p
            (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt)
          (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos hx.1).ne'))
        have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
        rw [hba, div_one] at hslope
        have hmono : b ^ (p - 1) ≤ ξ ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hξ.1) hξ.2.le (by linarith)
        simpa [a, b, hslope] using mul_le_mul_of_nonneg_left hmono hp.le
    have hsum_eq : ∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) =
        ∑ j ∈ Finset.Ico (M - 1) (k - 1), ((j + 1 : ℕ) : ℝ) ^ (p - 1) :=
      Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          congr 1
          exact_mod_cast (by omega : i = i - 1 + 1))
    have hcomb :
        p * ∑ j ∈ Finset.Ico (M - 1) (k - 1), ((j + 1 : ℕ) : ℝ) ^ (p - 1) ≤ (k : ℝ) ^ p := by
      rw [Finset.mul_sum]
      calc
        ∑ j ∈ Finset.Ico (M - 1) (k - 1), p * ((j + 1 : ℕ) : ℝ) ^ (p - 1)
            ≤ ∑ j ∈ Finset.Ico (M - 1) (k - 1), (((j + 1 : ℕ) : ℝ) ^ p - (j : ℝ) ^ p) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((k - 1 : ℕ) : ℝ) ^ p - ((M - 1 : ℕ) : ℝ) ^ p :=
          Finset.sum_Ico_sub (fun j : ℕ ↦ (j : ℝ) ^ p) (Nat.sub_le_sub_right hMk 1)
        _ ≤ (k : ℝ) ^ p := by
          have h1 : ((k - 1 : ℕ) : ℝ) ^ p ≤ (k : ℝ) ^ p :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) hp.le
          have h2 : 0 ≤ ((M - 1 : ℕ) : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg _) p
          linarith
    calc
      ∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1)
          = p⁻¹ * (p * ∑ j ∈ Finset.Ico (M - 1) (k - 1), ((j + 1 : ℕ) : ℝ) ^ (p - 1)) := by
        rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      _ ≤ p⁻¹ * (k : ℝ) ^ p := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hp.le)
      _ ≤ max 1 p⁻¹ * (k : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (le_max_right 1 p⁻¹) (Real.rpow_nonneg (Nat.cast_nonneg k) p)

/-- **Power-weighted discrete Cesàro decay.** For `p > 0`, `K ≥ 1`, and a real sequence `h : ℕ → ℝ`
with `h i → 0` as `i → ∞`, the weighted sum
`(k : ℝ) ^ (-p) * ∑ i ∈ Finset.Ico K k, (i : ℝ) ^ (p - 1) * h i` converges to `0` as `k → ∞`. -/
theorem tendsto_rpow_neg_mul_sum_Ico_rpow_mul_zero {p : ℝ} {K : ℕ} {h : ℕ → ℝ}
    (hp : 0 < p) (hK : 1 ≤ K) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-p) * ∑ i ∈ Finset.Ico K k, (i : ℝ) ^ (p - 1) * h i)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := max 1 p⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 p⁻¹)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hh_lim) (ε / (2 * C)) (by positivity)
  set M : ℕ := max K M₀
  have hKM : K ≤ M := le_max_left K M₀
  have hM1 : 1 ≤ M := hK.trans hKM
  have hhead_lim : Tendsto
      (fun k : ℕ ↦ (k : ℝ) ^ (-p) * |∑ i ∈ Finset.Ico K M, (i : ℝ) ^ (p - 1) * h i|)
      atTop (𝓝 0) := by
    simpa [zero_mul] using ((tendsto_rpow_neg_atTop hp).comp
      tendsto_natCast_atTop_atTop).mul_const |∑ i ∈ Finset.Ico K M, (i : ℝ) ^ (p - 1) * h i|
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhead_lim) (ε / 2) (half_pos hε)
  refine ⟨max M N₀, fun k hk ↦ ?_⟩
  have hMk : M ≤ k := (le_max_left M N₀).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hM1.trans hMk)
  have htail_bound :
      |∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) * h i| ≤ (ε / 2) * (k : ℝ) ^ p := by
    calc
      |∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) * h i|
          ≤ ∑ i ∈ Finset.Ico M k, |(i : ℝ) ^ (p - 1) * h i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) * (ε / (2 * C)) :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) _)]
          have hdist := hM₀ i ((le_max_right K M₀).trans (Finset.mem_Ico.mp hi).1)
          rw [Real.dist_eq, sub_zero] at hdist
          exact mul_le_mul_of_nonneg_left hdist.le (Real.rpow_nonneg (Nat.cast_nonneg i) _)
      _ = (∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1)) * (ε / (2 * C)) := (Finset.sum_mul ..).symm
      _ ≤ (C * (k : ℝ) ^ p) * (ε / (2 * C)) :=
        mul_le_mul_of_nonneg_right (sum_Ico_rpow_sub_one_le hp hM1 hMk) (by positivity)
      _ = (ε / 2) * (k : ℝ) ^ p := by field_simp [hC_pos.ne']
  have hhead_lt :
      (k : ℝ) ^ (-p) * |∑ i ∈ Finset.Ico K M, (i : ℝ) ^ (p - 1) * h i| < ε / 2 := by
    have hdist := hN₀ k ((le_max_right M N₀).trans hk)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (abs_nonneg _))] at hdist
    exact hdist
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.rpow_nonneg hk_pos.le _),
    ← Finset.sum_Ico_consecutive _ hKM hMk]
  calc
    (k : ℝ) ^ (-p) * |(∑ i ∈ Finset.Ico K M, (i : ℝ) ^ (p - 1) * h i) +
        ∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) * h i|
        ≤ (k : ℝ) ^ (-p) * |∑ i ∈ Finset.Ico K M, (i : ℝ) ^ (p - 1) * h i| +
          (k : ℝ) ^ (-p) * |∑ i ∈ Finset.Ico M k, (i : ℝ) ^ (p - 1) * h i| := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg hk_pos.le _)
    _ ≤ (k : ℝ) ^ (-p) * |∑ i ∈ Finset.Ico K M, (i : ℝ) ^ (p - 1) * h i| +
        (k : ℝ) ^ (-p) * ((ε / 2) * (k : ℝ) ^ p) := by gcongr
    _ = (k : ℝ) ^ (-p) * |∑ i ∈ Finset.Ico K M, (i : ℝ) ^ (p - 1) * h i| + ε / 2 := by
      rw [mul_left_comm, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ < ε := by linarith

end Filter

/-! ### Differential integrating-factor decay and bounds -/

namespace ODE

/-- **Differential integrating-factor decay.** Let `w, w', c, h : ℝ → ℝ` on `[T, ∞)` satisfy
`0 ≤ w t`, `HasDerivAt w (w' t) t`, `c` continuous and nonnegative on `[T, ∞)` with
`∫ s in T..t, c s → +∞`, `h t → 0`, and `w' t + c t * w t ≤ c t * h t` for all `t ≥ T`.
Then `w t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_deriv_add_mul_le {T : ℝ} {w w' c h : ℝ → ℝ}
    (hw_nonneg : ∀ t ≥ T, 0 ≤ w t) (hw_deriv : ∀ t ≥ T, HasDerivAt w (w' t) t)
    (hc_cont : ContinuousOn c (Ici T)) (hc_nonneg : ∀ t ≥ T, 0 ≤ c t)
    (hc_int : Tendsto (fun t ↦ ∫ s in T..t, c s) atTop atTop)
    (hh_lim : Tendsto h atTop (𝓝 0))
    (hode : ∀ t ≥ T, w' t + c t * w t ≤ c t * h t) :
    Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hh_lim) (ε / 2) (half_pos hε)
  set M : ℝ := max (T + 1) M₀
  have hTM : T < M := lt_of_lt_of_le (lt_add_one T) (le_max_left (T + 1) M₀)
  have hc_int_on : ∀ a b : ℝ, T ≤ a → T ≤ b → IntervalIntegrable c volume a b := by
    intro a b ha hb
    refine (hc_cont.mono ?_).intervalIntegrable
    intro x hx
    exact (le_min ha hb).trans hx.1
  set A : ℝ → ℝ := fun t ↦ ∫ s in M..t, c s
  set g : ℝ → ℝ := fun t ↦ Real.exp (A t) * (w t - ε / 2)
  have hg_deriv : ∀ t ∈ Ici M,
      HasDerivAt g (Real.exp (A t) * (w' t + c t * w t - c t * (ε / 2))) t := fun t ht ↦ by
    have htT : T < t := lt_of_lt_of_le hTM ht
    have hA : HasDerivAt A (c t) t := intervalIntegral.integral_hasDerivAt_right
      (hc_int_on M t hTM.le htT.le)
      ((hc_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t htT)
      (hc_cont.continuousAt (Ici_mem_nhds htT))
    convert hA.exp.mul ((hw_deriv t htT.le).sub_const (ε / 2)) using 1; ring
  have hg_anti : AntitoneOn g (Ici M) := antitoneOn_of_deriv_nonpos (convex_Ici M)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have htM : M ≤ t := interior_subset ht
      have htT : T ≤ t := le_trans hTM.le htM
      rw [(hg_deriv t htM).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hdist := hM₀ t ((le_max_right (T + 1) M₀).trans htM)
      rw [Real.dist_eq, sub_zero] at hdist
      have hch := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdist.le) (hc_nonneg t htT)
      linarith [hode t htT]
  have hA_top : Tendsto A atTop atTop := by
    refine (by simpa [sub_eq_add_neg] using hc_int.atTop_add tendsto_const_nhds :
      Tendsto (fun t ↦ (∫ s in T..t, c s) - ∫ s in T..M, c s) atTop atTop).congr' ?_
    filter_upwards [eventually_ge_atTop M] with t ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc_int_on T M le_rfl hTM.le) (hc_int_on M t hTM.le (hTM.le.trans ht))
    dsimp only [A]; linarith
  have hexp_lim : Tendsto (fun t ↦ Real.exp (-A t) * (w M - ε / 2)) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hA_top)).mul_const (w M - ε / 2)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hexp_lim) (ε / 2) (half_pos hε)
  refine ⟨max M N₀, fun t ht ↦ ?_⟩
  have hMt : M ≤ t := (le_max_left M N₀).trans ht
  have hg_le : g t ≤ w M - ε / 2 := by simpa [g, A] using hg_anti Set.self_mem_Ici hMt hMt
  have hw_ub : w t - ε / 2 ≤ Real.exp (-A t) * (w M - ε / 2) := by
    simpa [g, ← mul_assoc, ← Real.exp_add, neg_add_cancel] using
      mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-A t)).le
  have hdist := hN₀ t ((le_max_right M N₀).trans ht)
  rw [Real.dist_eq, sub_zero] at hdist
  have htail_lt := (le_abs_self _).trans_lt hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw_nonneg t (le_trans hTM.le hMt))]
  linarith

/-- **Power-law differential integrating-factor bound.** Let `T > 0`, `c ≠ 0`, `C : ℝ`, and let
`E, E' : ℝ → ℝ` satisfy `HasDerivAt E (E' t) t` and `E' t + (c / t) * E t ≤ C / t` for all
`t ≥ T`. Then for all `t ≥ T`, `E t ≤ (T / t) ^ c * E T + (C / c) * (1 - (T / t) ^ c)`. -/
theorem le_of_deriv_add_div_le {T c C : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 < T) (hc : c ≠ 0) (hE_deriv : ∀ t ≥ T, HasDerivAt E (E' t) t)
    (hode : ∀ t ≥ T, E' t + (c / t) * E t ≤ C / t) :
    ∀ t ≥ T, E t ≤ (T / t) ^ c * E T + (C / c) * (1 - (T / t) ^ c) := by
  set g : ℝ → ℝ := fun t ↦ t ^ c * (E t - C / c)
  have hg_deriv : ∀ t ∈ Ici T,
      HasDerivAt g (t ^ c * (E' t + (c / t) * E t - C / t)) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hT ht
    convert (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).mul
      ((hE_deriv t ht).sub_const (C / c)) using 1
    rw [Real.rpow_sub ht_pos, Real.rpow_one]
    field_simp [ht_pos.ne', hc]; ring
  have hg_anti : AntitoneOn g (Ici T) := antitoneOn_of_deriv_nonpos (convex_Ici T)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have htT : T ≤ t := interior_subset ht
      rw [(hg_deriv t htT).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hT htT) c).le (by linarith [hode t htT])
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT ht
  have htc_pos : 0 < t ^ c := Real.rpow_pos_of_pos ht_pos c
  have hmul := mul_le_mul_of_nonneg_left
    (hg_anti Set.self_mem_Ici ht ht) (inv_nonneg.mpr htc_pos.le)
  have hlhs : (t ^ c)⁻¹ * g t = E t - C / c := by
    dsimp only [g]; rw [← mul_assoc, inv_mul_cancel₀ htc_pos.ne', one_mul]
  have hrhs : (t ^ c)⁻¹ * g T = (T / t) ^ c * (E T - C / c) := by
    dsimp only [g]; rw [Real.div_rpow hT.le ht_pos.le c]; ring
  linarith

/-- **Uniform differential integrating-factor bound.** Under the hypotheses of
`ODE.le_of_deriv_add_div_le` with `0 < c`, one has `E t ≤ max (E T) (C / c)` for all `t ≥ T`. -/
theorem le_max_of_deriv_add_div_le {T c C : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hE_deriv : ∀ t ≥ T, HasDerivAt E (E' t) t)
    (hode : ∀ t ≥ T, E' t + (c / t) * E t ≤ C / t) :
    ∀ t ≥ T, E t ≤ max (E T) (C / c) := fun t ht ↦ by
  have ht_pos : 0 < t := lt_of_lt_of_le hT ht
  have hratio_nonneg : 0 ≤ (T / t) ^ c := Real.rpow_nonneg (div_nonneg hT.le ht_pos.le) c
  have hratio_le : (T / t) ^ c ≤ 1 :=
    Real.rpow_le_one (div_nonneg hT.le ht_pos.le) ((div_le_one ht_pos).mpr ht) hc.le
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (E T) (C / c)) hratio_nonneg
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (E T) (C / c)) (sub_nonneg.mpr hratio_le)
  linarith [le_of_deriv_add_div_le hT hc.ne' hE_deriv hode t ht]

end ODE

/-! ### Discrete integrating-factor bounds -/

namespace Filter

/-- **Exact product bound for an implicit discrete damping inequality.** Let `K : ℕ`, `c > 0`,
`C : ℝ`, and `E : ℕ → ℝ` satisfy
`E (k + 1) - E k + (c / (k + 1)) * E (k + 1) ≤ C / (k + 1)` for all `k ≥ K`. Then for all `k ≥ K`,
`E k ≤ P_k * E K + (C / c) * (1 - P_k)`, where
`P_k = ∏ j ∈ Finset.Ico K k, (1 + c / ((j : ℝ) + 1))⁻¹`. -/
theorem le_prod_add_of_diff_add_div_succ_le {K : ℕ} {c C : ℝ} {E : ℕ → ℝ} (hc : 0 < c)
    (hrec : ∀ k ≥ K, E (k + 1) - E k + (c / ((k : ℝ) + 1)) * E (k + 1) ≤ C / ((k : ℝ) + 1)) :
    ∀ k ≥ K, E k ≤ (∏ j ∈ Finset.Ico K k, (1 + c / ((j : ℝ) + 1))⁻¹) * E K +
      (C / c) * (1 - ∏ j ∈ Finset.Ico K k, (1 + c / ((j : ℝ) + 1))⁻¹) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hshift : ∀ m : ℕ, E (K + m) - C / c ≤
      (∏ j ∈ Finset.Ico K (K + m), (1 + c / ((j : ℝ) + 1))⁻¹) * (E K - C / c) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hKm : K ≤ K + m := Nat.le_add_right K m
      have hden_pos : 0 < (1 : ℝ) + c / (((K + m : ℕ) : ℝ) + 1) := by positivity
      have hshifted :
          (1 + c / (((K + m : ℕ) : ℝ) + 1)) * (E (K + m + 1) - C / c) ≤ E (K + m) - C / c := by
        have hid : (1 + c / (((K + m : ℕ) : ℝ) + 1)) * (E (K + m + 1) - C / c) =
            (E (K + m + 1) - E (K + m) + (c / (((K + m : ℕ) : ℝ) + 1)) * E (K + m + 1) -
              C / (((K + m : ℕ) : ℝ) + 1)) + (E (K + m) - C / c) := by
          field_simp [hc.ne']; ring
        rw [hid]; linarith [hrec (K + m) hKm]
      have hmul := mul_le_mul_of_nonneg_left hshifted (inv_nonneg.mpr hden_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hmul
      have hprod_succ : ∏ j ∈ Finset.Ico K (K + (m + 1)), (1 + c / ((j : ℝ) + 1))⁻¹ =
          (∏ j ∈ Finset.Ico K (K + m), (1 + c / ((j : ℝ) + 1))⁻¹) *
            (1 + c / (((K + m : ℕ) : ℝ) + 1))⁻¹ := by
        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top hKm]
      have hcomb := hmul.trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hden_pos.le))
      rw [← mul_assoc, mul_comm (1 + c / (((K + m : ℕ) : ℝ) + 1))⁻¹, ← hprod_succ] at hcomb
      simpa [Nat.add_assoc] using hcomb
  linarith [hshift m]

/-- **Uniform bound for an implicit discrete damping inequality.** Let `K : ℕ`, `c > 0`, `C : ℝ`,
and `E : ℕ → ℝ` satisfy `E (k + 1) - E k + (c / (k + 1)) * E (k + 1) ≤ C / (k + 1)` for all
`k ≥ K`. Then `E k ≤ max (E K) (C / c)` for all `k ≥ K`. -/
theorem le_of_diff_add_div_succ_le {K : ℕ} {c C : ℝ} {E : ℕ → ℝ} (hc : 0 < c)
    (hrec : ∀ k ≥ K, E (k + 1) - E k + (c / ((k : ℝ) + 1)) * E (k + 1) ≤ C / ((k : ℝ) + 1)) :
    ∀ k ≥ K, E k ≤ max (E K) (C / c) := fun k hk ↦ by
  set P : ℝ := ∏ j ∈ Finset.Ico K k, (1 + c / ((j : ℝ) + 1))⁻¹
  have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hP_le_one : P ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j _ ↦
    inv_le_one_of_one_le₀ (by have hnn : (0 : ℝ) ≤ c / ((j : ℝ) + 1) := by positivity
                              linarith)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (E K) (C / c)) hP_nonneg
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (E K) (C / c)) (sub_nonneg.mpr hP_le_one)
  linarith [le_prod_add_of_diff_add_div_succ_le hc hrec k hk]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Active non-vacuity witness for `Filter.tendsto_inv_mul_integral_kronecker`: on `[1, ∞)`,
`φ(s) = s⁻²` and `ψ(t) = t` satisfy all hypotheses and yield
`t⁻¹ * ∫ s in (1 : ℝ)..t, s * s ^ (-2 : ℝ) → 0`. -/
theorem tendsto_inv_mul_integral_rpow_neg_two :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (1 : ℝ)..t, s * s ^ (-2 : ℝ)) atTop (𝓝 0) :=
  tendsto_inv_mul_integral_kronecker
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
    (fun _ hs ↦ lt_of_lt_of_le zero_lt_one hs) (fun _ _ _ _ h ↦ h) tendsto_id

/-- Sharpness witness for `Filter.tendsto_inv_mul_integral_kronecker`: when the divergence
hypothesis `Tendsto ψ atTop atTop` is dropped, taking the bounded weight `ψ ≡ 1` and
`φ(s) = s⁻²` on `[1, ∞)` yields the nonzero limit `1 ≠ 0`. -/
theorem not_tendsto_inv_mul_integral_kronecker_of_const :
    IntegrableOn (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Ioi 1) ∧
    (∀ s ∈ Ici (1 : ℝ), (0 : ℝ) < 1) ∧
    MonotoneOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) ∧
    ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop atTop ∧
    ¬ Tendsto (fun t : ℝ ↦ (1 : ℝ)⁻¹ * ∫ s in (1 : ℝ)..t, (1 : ℝ) * s ^ (-2 : ℝ)) atTop (𝓝 0) := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one,
    fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl, ?_, ?_⟩
  · intro htop
    obtain ⟨t, ht⟩ := (tendsto_atTop.mp htop 2).exists
    linarith
  · intro hzero
    have hlim_one :
        Tendsto (fun t : ℝ ↦ (1 : ℝ)⁻¹ * ∫ s in (1 : ℝ)..t, (1 : ℝ) * s ^ (-2 : ℝ))
          atTop (𝓝 1) := by
      refine (by simpa [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero :
          Tendsto (fun t : ℝ ↦ (1 : ℝ) - t⁻¹) atTop (𝓝 1)).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) t := by
        rw [Set.uIcc_of_le ht, Set.mem_Icc]; rintro ⟨h1, _⟩; linarith
      simp only [inv_one, one_mul]
      rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩), show (-2 : ℝ) + 1 = -1 by norm_num,
        Real.rpow_neg_one, Real.one_rpow]
      ring
    exact one_ne_zero (tendsto_nhds_unique hlim_one hzero)

end Filter

namespace ODE

/-- Sharpness witness for `ODE.tendsto_zero_of_deriv_add_mul_le`: when the divergence condition
`∫_T^t c → +∞` fails, taking `c(t) = t⁻²`, `w(t) = exp(t⁻¹)`, and `h(t) = 0` on `[1, ∞)` satisfies
`w' + c * w = 0 ≤ c * h` with `w ≥ 0`, yet `w(t) → 1 ≠ 0`. -/
theorem not_tendsto_zero_of_integrable_damping :
    (∀ t ≥ (1 : ℝ), 0 ≤ Real.exp t⁻¹) ∧
    (∀ t ≥ (1 : ℝ), HasDerivAt (fun s : ℝ ↦ Real.exp s⁻¹) (-t⁻¹ ^ 2 * Real.exp t⁻¹) t) ∧
    ContinuousOn (fun t : ℝ ↦ t⁻¹ ^ 2) (Ici 1) ∧
    (∀ t ≥ (1 : ℝ), 0 ≤ t⁻¹ ^ 2) ∧
    (∀ t ≥ (1 : ℝ), -t⁻¹ ^ 2 * Real.exp t⁻¹ + t⁻¹ ^ 2 * Real.exp t⁻¹ ≤ t⁻¹ ^ 2 * 0) ∧
    ¬ Tendsto (fun t : ℝ ↦ Real.exp t⁻¹) atTop (𝓝 0) := by
  refine ⟨fun _ _ ↦ (Real.exp_pos _).le, fun t ht ↦ ?_,
    (continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le zero_lt_one ht).ne').pow 2,
    fun _ _ ↦ sq_nonneg _, fun _ _ ↦ by ring_nf; rfl, fun hzero ↦ ?_⟩
  · convert (hasDerivAt_inv (lt_of_lt_of_le zero_lt_one ht).ne').exp using 1
    rw [inv_pow]; ring
  · have hcomp := (Real.continuous_exp.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    rw [Real.exp_zero] at hcomp
    exact one_ne_zero (tendsto_nhds_unique hcomp hzero)

end ODE
