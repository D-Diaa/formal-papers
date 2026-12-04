module

public import PaperLib.Statistics.TimeSeries.RandomSmoothing
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Central Limit Theorem for Random-Smoothing Kernel Mean Estimators

This module proves the Longla–Peligrad (2021) central limit theorem for the random-smoothing
kernel mean estimator `ProbabilityTheory.randomSmoothedMean` applied to a strictly stationary
ergodic sequence $(Z_i)_{i \in \mathbb{N}} \subset L^2(P)$ observed against an independent i.i.d.\
auxiliary sequence $(X_i)_{i \in \mathbb{N}}$ with density $f$ continuous and positive at $0$:

- `ProbabilityTheory.tendstoInDistribution_randomSmoothedMean_of_ergodic`: under the variance-rate
  condition $n h_n \mathrm{Var}(n^{-1} \sum_{i = 0}^{n - 1} Z_i) \to 0$,
  $\sqrt{n h_n} (\hat{\mu}_{n, h_n} - \mathbb{E}[Z_0])$ converges in distribution to the centered
  normal law with variance $\frac{\int K^2}{f(0)} \mathbb{E}[Z_0^2]$.
- `ProbabilityTheory.exists_nontrivial_randomSmoothedMean_clt_witness`: non-vacuity and
  non-degeneracy witness with i.i.d.\ Rademacher observations, rectangular smoothing kernel, and
  limiting variance $1 > 0$.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_randomSmoothedMean_of_ergodic`
- `ProbabilityTheory.exists_nontrivial_randomSmoothedMean_clt_witness`
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

public section

private lemma memLp_kernel_centered_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {K : ℝ → ℝ} (hK_meas : Measurable K) {M_K : ℝ} (hK_bdd : ∀ u, |K u| ≤ M_K)
    (h a : ℝ) : MemLp (fun ω ↦ K (X ω / h) - a) 2 P := by
  have hae : AEStronglyMeasurable (fun ω ↦ K (X ω / h) - a) P :=
    ((hK_meas.comp_aemeasurable (hX.div_const h)).sub_const a).aestronglyMeasurable
  exact MemLp.of_bound hae (M_K + |a|) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hK_bdd _) le_rfl))

private lemma tendsto_sigma_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℝ} {K f : ℝ → ℝ}
    (hX₀_law : HasLaw X₀ (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf0_pos : 0 < f 0)
    (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    let a : ℕ → ℝ := fun n ↦ ∫ ω, K (X₀ ω / h n) ∂P
    let b : ℕ → ℝ := fun n ↦ ∫ ω, K (X₀ ω / h n) ^ 2 ∂P
    Tendsto (fun n : ℕ ↦ ((h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) / ((h n)⁻¹ * a n) ^ 2)
      atTop (𝓝 (kernelMomentConst K 2 / f 0)) := by
  intro a b
  have ha_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * a n) atTop (𝓝 (f 0)) := by
    have h1 := tendsto_inv_bw_integral_kernel_pow hX₀_law hK hK_meas hK_bdd
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero le_rfl
    simpa [a, kernelMomentConst_one hK] using h1
  have hb_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * b n) atTop
      (𝓝 (f 0 * kernelMomentConst K 2)) :=
    tendsto_inv_bw_integral_kernel_pow hX₀_law hK hK_meas hK_bdd
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero (by decide : 1 ≤ 2)
  have hnum : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) atTop
      (𝓝 (f 0 * kernelMomentConst K 2 - 0 * f 0 ^ 2)) :=
    hb_lim.sub (hh_zero.mul (ha_lim.pow 2))
  have hdiv := hnum.div (ha_lim.pow 2) (pow_ne_zero 2 hf0_pos.ne')
  have hlim_val : (f 0 * kernelMomentConst K 2 - 0 * f 0 ^ 2) / f 0 ^ 2 =
      kernelMomentConst K 2 / f 0 := by
    field_simp [hf0_pos.ne']; ring
  rwa [hlim_val] at hdiv

private lemma tendsto_cond_lindeberg_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : ℕ → Ω → ℝ} {K f : ℝ → ℝ} {h : ℕ → ℝ}
    (hX_law : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K) {M_K : ℝ} (hK_bdd : ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf0_pos : 0 < f 0) (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hZ0 : MemLp (Z 0) 2 P)
    {ωZ : Ω}
    (hZ_tail : ∀ L : ℕ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0)
      atTop (𝓝 (∫ ω', (if (L : ℝ) < |Z 0 ω'| then Z 0 ω' ^ 2 else 0) ∂P))) :
    let a : ℕ → ℝ := fun n ↦ ∫ ω, K (X 0 ω / h n) ∂P
    let c : ℕ → ℝ := fun n ↦
      if a n = 0 ∨ n = 0 then 0 else √((n : ℝ) * h n) / ((n : ℝ) * a n)
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n,
        ∫ ωX in {ωX | ε < |c n * Z i ωZ * (K (X i ωX / h n) - a n)|},
          (c n * Z i ωZ * (K (X i ωX / h n) - a n)) ^ 2 ∂P) atTop (𝓝 0) := by
  intro a c ε hε
  let b : ℕ → ℝ := fun n ↦ ∫ ω, K (X 0 ω / h n) ^ 2 ∂P
  let σ_ratio : ℕ → ℝ := fun n ↦
    ((h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) / ((h n)⁻¹ * a n) ^ 2
  have hK_abs : ∀ u, |K u| ≤ M_K := fun u ↦ (abs_of_nonneg (hK.nonneg u)).trans_le (hK_bdd u)
  have hMK_nonneg : 0 ≤ M_K := (hK.nonneg 0).trans (hK_bdd 0)
  have hX_id : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_law i).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law i).map_eq.trans (hX_law 0).map_eq.symm⟩
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ integral_nonneg fun _ ↦ hK.nonneg _
  have ha_le : ∀ n, a n ≤ M_K := fun n ↦
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ hK.nonneg _) (integrable_const M_K)
      (ae_of_all _ fun _ ↦ hK_bdd _)).trans_eq (by simp)
  have hKsub_le : ∀ n u, |K u - a n| ≤ M_K := fun n u ↦
    abs_le.mpr ⟨by linarith [hK.nonneg u, ha_le n], by linarith [hK_bdd u, ha_nonneg n]⟩
  have ha_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * a n) atTop (𝓝 (f 0)) := by
    have h1 := tendsto_inv_bw_integral_kernel_pow (hX_law 0) hK hK_meas ⟨M_K, hK_bdd⟩
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero le_rfl
    simpa [a, kernelMomentConst_one hK] using h1
  have hσ_lim : Tendsto σ_ratio atTop (𝓝 (kernelMomentConst K 2 / f 0)) :=
    tendsto_sigma_ratio (hX_law 0) hK hK_meas ⟨M_K, hK_bdd⟩
      hf_nonneg hf_int hf_cont hf0_pos hf_bdd hh_pos hh_zero
  have ha_ev : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    filter_upwards [ha_lim.eventually (lt_mem_nhds hf0_pos)] with n hn
    have h1 : 0 < h n * ((h n)⁻¹ * a n) := mul_pos (hh_pos n) hn
    rwa [← mul_assoc, mul_inv_cancel₀ (hh_pos n).ne', one_mul] at h1
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have hsqrt_inv : Tendsto (fun n : ℕ ↦ (√((n : ℝ) * h n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnh_top)
    have hinv_a : Tendsto (fun n : ℕ ↦ ((h n)⁻¹ * a n)⁻¹) atTop (𝓝 (f 0)⁻¹) :=
      ha_lim.inv₀ hf0_pos.ne'
    have hprod : Tendsto (fun n : ℕ ↦ (√((n : ℝ) * h n))⁻¹ * ((h n)⁻¹ * a n)⁻¹)
        atTop (𝓝 (0 * (f 0)⁻¹)) := hsqrt_inv.mul hinv_a
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [ha_ev, eventually_gt_atTop (0 : ℕ)] with n hna hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hnh_pos : 0 < (n : ℝ) * h n := mul_pos hn_pos (hh_pos n)
    have hcond : ¬ (a n = 0 ∨ n = 0) := not_or.mpr ⟨hna.ne', hn0.ne'⟩
    dsimp only [c]
    rw [ite_eq_right_iff.mpr fun h_pos ↦ absurd h_pos hcond]
    have hsq : √((n : ℝ) * h n) ^ 2 = (n : ℝ) * h n := Real.sq_sqrt hnh_pos.le
    have hsqrt_ne : √((n : ℝ) * h n) ≠ 0 := (Real.sqrt_pos.mpr hnh_pos).ne'
    field_simp [hna.ne', (hh_pos n).ne', hn_pos.ne', hsqrt_ne]
    rw [sq] at hsq
    linarith [hsq]
  let tailFun : ℕ → ℝ → ℝ := fun L z ↦ if (L : ℝ) < |z| then z ^ 2 else 0
  have htailFun_meas : ∀ L, Measurable (tailFun L) := fun L ↦
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (continuous_pow 2).measurable measurable_const
  let tailInt : ℕ → ℝ := fun L ↦ ∫ ω', tailFun L (Z 0 ω') ∂P
  have htail_lim : Tendsto tailInt atTop (𝓝 0) := by
    have hZ2_int : Integrable (fun ω' ↦ Z 0 ω' ^ 2) P := hZ0.integrable_sq
    have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ω' ↦ Z 0 ω' ^ 2)
      (fun L ↦ ((htailFun_meas L).comp_aemeasurable hZ0.aemeasurable).aestronglyMeasurable)
      hZ2_int (fun L ↦ ae_of_all _ fun ω' ↦ ?_) (ae_of_all _ fun ω' ↦ ?_)
    · dsimp only [tailFun]
      rw [Real.norm_eq_abs]
      split_ifs
      · simp [abs_of_nonneg (sq_nonneg (Z 0 ω'))]
      · simp [sq_nonneg (Z 0 ω')]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨L₀, hL₀⟩ := exists_nat_gt |Z 0 ω'|
      filter_upwards [eventually_ge_atTop L₀] with L hL
      have hnot : ¬ ((L : ℝ) < |Z 0 ω'|) := not_lt.mpr (hL₀.le.trans (Nat.cast_le.mpr hL))
      simp [tailFun, hnot]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let C_v : ℝ := kernelMomentConst K 2 / f 0
  have hCv_nonneg : 0 ≤ C_v :=
    div_nonneg (kernelMomentConst_nonneg (fun u ↦ hK.nonneg u) 2) hf0_pos.le
  let C_top : ℝ := C_v + 1
  have hCtop_pos : 0 < C_top := by positivity
  obtain ⟨L, hL_tail⟩ := Metric.tendsto_atTop.mp htail_lim (δ / (4 * C_top)) (by positivity)
  have htailL_lt : tailInt L < δ / (4 * C_top) := by
    have hdist := hL_tail L le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω' ↦ by
      dsimp only [tailFun]; split_ifs <;> positivity)] at hdist
    exact hdist
  have hcL_lim : Tendsto (fun n ↦ |c n| * M_K * (L : ℝ)) atTop (𝓝 0) := by
    simpa using (hc_lim.abs.mul_const M_K).mul_const (L : ℝ)
  have hσ_le_ev : ∀ᶠ n : ℕ in atTop, σ_ratio n ≤ C_top :=
    ((tendsto_order.mp hσ_lim).2 C_top (by linarith)).mono fun _ h ↦ h.le
  have hcL_ev : ∀ᶠ n : ℕ in atTop, |c n| * M_K * (L : ℝ) ≤ ε :=
    (hcL_lim.eventually (Iio_mem_nhds hε)).mono fun _ hn ↦ le_of_lt hn
  have hZ_ev : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) -
        tailInt L| < δ / (4 * C_top) :=
    ((hZ_tail L).eventually (Metric.ball_mem_nhds (tailInt L)
      (by positivity : 0 < δ / (4 * C_top)))).mono fun n hn ↦ by
      simpa [Real.dist_eq, tailInt, tailFun] using hn
  have hev : ∀ᶠ n : ℕ in atTop, 0 < a n ∧ 0 < n ∧ σ_ratio n ≤ C_top ∧
      |c n| * M_K * (L : ℝ) ≤ ε ∧
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) -
        tailInt L| < δ / (4 * C_top) :=
    ha_ev.and ((eventually_gt_atTop 0).and (hσ_le_ev.and (hcL_ev.and hZ_ev)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hna, hn0, hσ_le, hcL_le, havg_lt⟩ := hN n hn
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n,
      ∫ ωX in {ωX | ε < |c n * Z i ωZ * (K (X i ωX / h n) - a n)|},
        (c n * Z i ωZ * (K (X i ωX / h n) - a n)) ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hterm_le : ∀ i ∈ Finset.range n,
      ∫ ωX in {ωX | ε < |c n * Z i ωZ * (K (X i ωX / h n) - a n)|},
        (c n * Z i ωZ * (K (X i ωX / h n) - a n)) ^ 2 ∂P ≤
      c n ^ 2 * (b n - a n ^ 2) * (if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) := by
    intro i _
    by_cases hZi : (L : ℝ) < |Z i ωZ|
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hZi hnot]
      have hKi_mem : MemLp (fun ωX ↦ K (X i ωX / h n) - a n) 2 P :=
        memLp_kernel_centered_coord (hX_law i).aemeasurable hK_meas hK_abs (h n) (a n)
      have hrew : (fun ωX ↦ (c n * Z i ωZ * (K (X i ωX / h n) - a n)) ^ 2) =
          fun ωX ↦ (c n * Z i ωZ) ^ 2 * (K (X i ωX / h n) - a n) ^ 2 :=
        funext fun ωX ↦ by ring
      have hsq_int : Integrable (fun ωX ↦ (c n * Z i ωZ * (K (X i ωX / h n) - a n)) ^ 2) P := by
        rw [hrew]
        exact hKi_mem.integrable_sq.const_mul _
      refine (setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq ?_
      rw [hrew, integral_const_mul]
      have hid : IdentDistrib (fun ωX ↦ (K (X i ωX / h n) - a n) ^ 2)
          (fun ωX ↦ (K (X 0 ωX / h n) - a n) ^ 2) P P := by
        simpa only [Function.comp_def, id_eq] using (hX_id i).comp
          ((continuous_pow 2).measurable.comp
            ((hK_meas.comp (measurable_id.div_const (h n))).sub_const (a n)))
      have hK0_mem : MemLp (fun ω ↦ K (X 0 ω / h n)) 2 P := by
        simpa only [sub_zero] using
          memLp_kernel_centered_coord (hX_law 0).aemeasurable hK_meas hK_abs (h n) 0
      have hint_eq : ∫ ωX, (K (X i ωX / h n) - a n) ^ 2 ∂P = b n - a n ^ 2 := by
        rw [hid.integral_eq]
        dsimp only [a, b]
        rw [← variance_eq_integral hK0_mem.aemeasurable, variance_eq_sub hK0_mem]
        rfl
      rw [hint_eq]
      ring
    · rw [ite_eq_right_iff.mpr fun h_pos ↦ absurd h_pos hZi, mul_zero]
      have hZi_le : |Z i ωZ| ≤ (L : ℝ) := not_lt.mp hZi
      have hempty : {ωX | ε < |c n * Z i ωZ * (K (X i ωX / h n) - a n)|} = ∅ := by
        ext ωX
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        calc |c n * Z i ωZ * (K (X i ωX / h n) - a n)|
            = |c n| * |Z i ωZ| * |K (X i ωX / h n) - a n| := by rw [abs_mul, abs_mul]
          _ ≤ |c n| * (L : ℝ) * M_K :=
              mul_le_mul (mul_le_mul_of_nonneg_left hZi_le (abs_nonneg _)) (hKsub_le n _)
                (abs_nonneg _) (by positivity)
          _ = |c n| * M_K * (L : ℝ) := by ring
          _ ≤ ε := hcL_le
      rw [hempty, setIntegral_empty]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hcond : ¬ (a n = 0 ∨ n = 0) := not_or.mpr ⟨hna.ne', hn0.ne'⟩
  have hnc_eq : (n : ℝ) * c n ^ 2 * (b n - a n ^ 2) = σ_ratio n := by
    dsimp only [c, σ_ratio]
    rw [ite_eq_right_iff.mpr fun h_pos ↦ absurd h_pos hcond]
    have hnh_pos : 0 < (n : ℝ) * h n := mul_pos hn_pos (hh_pos n)
    have hsq : √((n : ℝ) * h n) ^ 2 = (n : ℝ) * h n := Real.sq_sqrt hnh_pos.le
    rw [div_pow, hsq]
    field_simp [hn_pos.ne', hna.ne', (hh_pos n).ne']
  have hsum_le : ∑ i ∈ Finset.range n,
      ∫ ωX in {ωX | ε < |c n * Z i ωZ * (K (X i ωX / h n) - a n)|},
        (c n * Z i ωZ * (K (X i ωX / h n) - a n)) ^ 2 ∂P ≤
      σ_ratio n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) := by
    calc ∑ i ∈ Finset.range n,
          ∫ ωX in {ωX | ε < |c n * Z i ωZ * (K (X i ωX / h n) - a n)|},
            (c n * Z i ωZ * (K (X i ωX / h n) - a n)) ^ 2 ∂P
        ≤ ∑ i ∈ Finset.range n,
            c n ^ 2 * (b n - a n ^ 2) * (if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) :=
          Finset.sum_le_sum hterm_le
      _ = ((n : ℝ) * c n ^ 2 * (b n - a n ^ 2)) *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) := by
          rw [← Finset.mul_sum]; field_simp [hn_pos.ne']
      _ = σ_ratio n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) := by
          rw [hnc_eq]
  have havg_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)
  have havg_bound : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) < δ / (2 * C_top) := by
    have h1 := (abs_lt.mp havg_lt).2
    have h2 : δ / (4 * C_top) + δ / (4 * C_top) = δ / (2 * C_top) := by
      field_simp [hCtop_pos.ne']; ring
    linarith
  have hprod_lt : σ_ratio n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) < δ := by
    have h1 : σ_ratio n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) ≤
        C_top * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) :=
      mul_le_mul_of_nonneg_right hσ_le havg_nonneg
    have h2 : C_top * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0) < C_top * (δ / (2 * C_top)) :=
      mul_lt_mul_of_pos_left havg_bound hCtop_pos
    have h3 : C_top * (δ / (2 * C_top)) = δ / 2 := by field_simp [hCtop_pos.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nonneg]
  exact hsum_le.trans_lt hprod_lt

private lemma cond_sum_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z X : ℕ → Ω → ℝ} (hZ : ∀ i, AEMeasurable (Z i) P) (hX : ∀ i, AEMeasurable (X i) P)
    {K : ℝ → ℝ} (hK_meas : Measurable K) (h a c : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n)) P := by
  have heq : (fun ω ↦ ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n)) =
      ∑ i ∈ Finset.range n, fun ω ↦ c n * Z i ω * (K (X i ω / h n) - a n) := by
    ext ω; simp
  rw [heq]
  exact Finset.aemeasurable_sum (Finset.range n) fun i _ ↦
    ((hZ i).const_mul (c n)).mul
      ((hK_meas.comp_aemeasurable ((hX i).div_const (h n))).sub_const (a n))

private lemma cond_row_charFun_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : ℕ → Ω → ℝ} {K : ℝ → ℝ}
    (hZ_path : AEMeasurable (fun ω i ↦ Z i ω) P)
    (hX_path : AEMeasurable (fun ω i ↦ X i ω) P)
    (hX_aem : ∀ i, AEMeasurable (X i) P)
    (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (hK_meas : Measurable K) (h a c : ℕ → ℝ) (t : ℝ) (n : ℕ)
    (hS_aem : AEMeasurable
      (fun ω ↦ ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n)) P) :
    let P_X : Measure (ℕ → ℝ) := P.map (fun ω i ↦ X i ω)
    let g : (ℕ → ℝ) × (ℕ → ℝ) → ℂ := fun p ↦ Complex.exp
      ((t : ℂ) * ((∑ i ∈ Finset.range n, c n * p.1 i * (K (p.2 i / h n) - a n) : ℝ) : ℂ) *
        Complex.I)
    let φ : (ℕ → ℝ) → ℂ := fun z ↦ ∫ x, g (z, x) ∂P_X
    charFun (P.map (fun ω ↦ ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n))) t =
      ∫ ωZ, φ (fun i ↦ Z i ωZ) ∂P ∧
    Measurable φ ∧
    ∀ ωZ, φ (fun i ↦ Z i ωZ) =
      charFun (P.map (fun ωX ↦
        ∑ i ∈ Finset.range n, c n * Z i ωZ * (K (X i ωX / h n) - a n))) t := by
  intro P_X g φ
  let Z_path : Ω → (ℕ → ℝ) := fun ω i ↦ Z i ω
  let X_path : Ω → (ℕ → ℝ) := fun ω i ↦ X i ω
  let P_Z : Measure (ℕ → ℝ) := P.map Z_path
  have hP_Z : IsProbabilityMeasure P_Z :=
    (Measure.isProbabilityMeasure_map_iff hZ_path).mpr inferInstance
  have hP_X : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff hX_path).mpr inferInstance
  have hmap_prod : P.map (fun ω ↦ (Z_path ω, X_path ω)) = P_Z.prod P_X :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ_path hX_path).mp hind_ZX
  have hg_meas : Measurable g := by
    refine Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp ?_)).mul measurable_const)
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hz : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hx : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (measurable_const.mul hz).mul
      ((hK_meas.comp (hx.div_const (h n))).sub measurable_const)
  have hg_norm : ∀ p, ‖g p‖ ≤ 1 := fun p ↦ by
    dsimp only [g]
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hφ_sm : StronglyMeasurable φ := hg_meas.stronglyMeasurable.integral_prod_right'
  have hφ_meas : Measurable φ := hφ_sm.measurable
  have hchar_main : charFun (P.map (fun ω ↦
      ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n))) t =
      ∫ ωZ, φ (Z_path ωZ) ∂P := by
    rw [charFun_apply_real, integral_map hS_aem (by fun_prop)]
    have hg_rew : (fun ω ↦ Complex.exp ((t : ℂ) * ((∑ i ∈ Finset.range n,
        c n * Z i ω * (K (X i ω / h n) - a n) : ℝ) : ℂ) * Complex.I)) =
        fun ω ↦ g (Z_path ω, X_path ω) := rfl
    rw [hg_rew, ← integral_map (hZ_path.prodMk hX_path) hg_meas.aestronglyMeasurable, hmap_prod]
    have hg_int : Integrable g (P_Z.prod P_X) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_norm)
    rw [integral_prod g hg_int]
    exact integral_map hZ_path hφ_sm.aestronglyMeasurable
  have hφ_eval : ∀ ωZ, φ (Z_path ωZ) =
      charFun (P.map (fun ωX ↦
        ∑ i ∈ Finset.range n, c n * Z i ωZ * (K (X i ωX / h n) - a n))) t := fun ωZ ↦ by
    let Ysum : Ω → ℝ := fun ωX ↦ ∑ i ∈ Finset.range n, c n * Z i ωZ * (K (X i ωX / h n) - a n)
    have hYsum_eq : Ysum = ∑ i ∈ Finset.range n,
        fun ωX ↦ c n * Z i ωZ * (K (X i ωX / h n) - a n) := by
      ext ωX; simp [Ysum]
    have hYsum_aem : AEMeasurable Ysum P := by
      rw [hYsum_eq]
      exact Finset.aemeasurable_sum (Finset.range n) fun i _ ↦
        ((hK_meas.comp_aemeasurable ((hX_aem i).div_const (h n))).sub_const (a n)).const_mul
          (c n * Z i ωZ)
    have hgx_meas : Measurable (fun x : ℕ → ℝ ↦ g (Z_path ωZ, x)) :=
      hg_meas.comp (measurable_const.prodMk measurable_id)
    dsimp only [φ]
    rw [integral_map hX_path hgx_meas.aestronglyMeasurable, charFun_apply_real,
      integral_map hYsum_aem (by fun_prop)]
  exact ⟨hchar_main, hφ_meas, hφ_eval⟩

private lemma ae_tendsto_cesaro_tail_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ_erg : IsErgodicProcess Z P) (hZ0 : MemLp (Z 0) 2 P) :
    ∀ᵐ ωZ ∂P, ∀ L : ℕ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (L : ℝ) < |Z i ωZ| then Z i ωZ ^ 2 else 0)
      atTop (𝓝 (∫ ω', (if (L : ℝ) < |Z 0 ω'| then Z 0 ω' ^ 2 else 0) ∂P)) := by
  refine ae_all_iff.mpr fun L ↦ ?_
  let fL : ℝ → ℝ := fun z ↦ if (L : ℝ) < |z| then z ^ 2 else 0
  have hfL_meas : Measurable fL :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (continuous_pow 2).measurable measurable_const
  have hfL_int : Integrable (fun ω' ↦ fL (Z 0 ω')) P := by
    refine hZ0.integrable_sq.mono'
      ((hfL_meas.comp_aemeasurable hZ0.aemeasurable).aestronglyMeasurable)
      (ae_of_all _ fun ω' ↦ ?_)
    dsimp only [fL]
    rw [Real.norm_eq_abs]
    split_ifs
    · simp [abs_of_nonneg (sq_nonneg (Z 0 ω'))]
    · simp [sq_nonneg (Z 0 ω')]
  exact hZ_erg.ae_tendsto_cesaro_integral hfL_meas hfL_int

private lemma tendsto_cond_charFun_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : ℕ → Ω → ℝ} {K f : ℝ → ℝ} {h : ℕ → ℝ} {v : ℝ≥0}
    (hZ_erg : IsErgodicProcess Z P) (hZ0 : MemLp (Z 0) 2 P)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K)
    {M_K : ℝ} (hK_bdd : ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf0_pos : 0 < f 0) (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hv : (v : ℝ) = kernelMomentConst K 2 / f 0 * ∫ ω, Z 0 ω ^ 2 ∂P) (t : ℝ) :
    let a : ℕ → ℝ := fun n ↦ ∫ ω, K (X 0 ω / h n) ∂P
    let c : ℕ → ℝ := fun n ↦
      if a n = 0 ∨ n = 0 then 0 else √((n : ℝ) * h n) / ((n : ℝ) * a n)
    ∀ᵐ ωZ ∂P, Tendsto (fun n ↦ charFun (P.map (fun ωX ↦
      ∑ i ∈ Finset.range n, c n * Z i ωZ * (K (X i ωX / h n) - a n))) t)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  intro a c
  have hK_abs : ∀ u, |K u| ≤ M_K := fun u ↦ (abs_of_nonneg (hK.nonneg u)).trans_le (hK_bdd u)
  let b : ℕ → ℝ := fun n ↦ ∫ ω, K (X 0 ω / h n) ^ 2 ∂P
  let σ_ratio : ℕ → ℝ := fun n ↦
    ((h n)⁻¹ * b n - h n * ((h n)⁻¹ * a n) ^ 2) / ((h n)⁻¹ * a n) ^ 2
  have ha_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * a n) atTop (𝓝 (f 0)) := by
    have h1 := tendsto_inv_bw_integral_kernel_pow (hX_law 0) hK hK_meas ⟨M_K, hK_bdd⟩
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero le_rfl
    simpa [a, kernelMomentConst_one hK] using h1
  have hσ_lim : Tendsto σ_ratio atTop (𝓝 (kernelMomentConst K 2 / f 0)) :=
    tendsto_sigma_ratio (hX_law 0) hK hK_meas ⟨M_K, hK_bdd⟩
      hf_nonneg hf_int hf_cont hf0_pos hf_bdd hh_pos hh_zero
  have ha_ev : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    filter_upwards [ha_lim.eventually (lt_mem_nhds hf0_pos)] with n hn
    have h1 : 0 < h n * ((h n)⁻¹ * a n) := mul_pos (hh_pos n) hn
    rwa [← mul_assoc, mul_inv_cancel₀ (hh_pos n).ne', one_mul] at h1
  have hX_id : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_law i).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law i).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hcesaro_sq : ∀ᵐ ωZ ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ωZ ^ 2)
      atTop (𝓝 (∫ ω', Z 0 ω' ^ 2 ∂P)) :=
    hZ_erg.ae_tendsto_cesaro_integral (f := fun z : ℝ ↦ z ^ 2)
      (continuous_pow 2).measurable hZ0.integrable_sq
  have hcesaro_tail := ae_tendsto_cesaro_tail_sq hZ_erg hZ0
  filter_upwards [hcesaro_sq, hcesaro_tail] with ωZ hω_sq hω_tail
  let Y : ℕ → ℕ → Ω → ℝ := fun n i ωX ↦ c n * Z i ωZ * (K (X i ωX / h n) - a n)
  have hY_mem : ∀ n, ∀ i < n, MemLp (Y n i) 2 P := fun n i _ ↦
    (memLp_kernel_centered_coord (hX_law i).aemeasurable hK_meas hK_abs (h n) (a n)).const_mul
      (c n * Z i ωZ)
  have hY_lind : IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) := by
    refine isLindebergArray_iff.mpr ⟨hY_mem, fun ε hε ↦ ?_⟩
    exact tendsto_cond_lindeberg_sum hX_law hK hK_meas hK_bdd hf_nonneg hf_int hf_cont hf0_pos
      hf_bdd hh_pos hh_zero hnh_top hZ0 hω_tail ε hε
  have hY_indep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P := fun n ↦ by
    let ψ : (Finset.range n) → ℝ → ℝ := fun i x ↦ c n * Z i.1 ωZ * (K (x / h n) - a n)
    have hψ_meas : ∀ i : Finset.range n, Measurable (ψ i) := fun i ↦
      measurable_const.mul ((hK_meas.comp (measurable_id.div_const (h n))).sub measurable_const)
    exact (hX_indep.precomp Subtype.coe_injective).comp ψ hψ_meas
  have hY_mean : ∀ n, ∀ i < n, ∫ ωX, Y n i ωX ∂P = 0 := fun n i _ ↦ by
    dsimp only [Y]
    rw [integral_const_mul]
    have hid : IdentDistrib (fun ωX ↦ K (X i ωX / h n)) (fun ωX ↦ K (X 0 ωX / h n)) P P := by
      simpa only [Function.comp_def, id_eq] using (hX_id i).comp
        (hK_meas.comp (measurable_id.div_const (h n)))
    have hKi_mem : MemLp (fun ωX ↦ K (X i ωX / h n)) 2 P := by
      simpa only [sub_zero] using
        memLp_kernel_centered_coord (hX_law i).aemeasurable hK_meas hK_abs (h n) 0
    have hint_Ki : Integrable (fun ωX ↦ K (X i ωX / h n)) P := hKi_mem.integrable one_le_two
    rw [integral_sub hint_Ki (integrable_const (a n)), hid.integral_eq]
    simp [a]
  have hY_var : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ωX, Y n i ωX ^ 2 ∂P)
      atTop (𝓝 (v : ℝ)) := by
    have hprod : Tendsto (fun n ↦ σ_ratio n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ωZ ^ 2))
        atTop (𝓝 (kernelMomentConst K 2 / f 0 * ∫ ω', Z 0 ω' ^ 2 ∂P)) :=
      hσ_lim.mul hω_sq
    rw [← hv] at hprod
    refine hprod.congr' ?_
    filter_upwards [ha_ev, eventually_gt_atTop (0 : ℕ)] with n hna hn0
    have hK0_mem : MemLp (fun ω ↦ K (X 0 ω / h n)) 2 P := by
      simpa only [sub_zero] using
        memLp_kernel_centered_coord (hX_law 0).aemeasurable hK_meas hK_abs (h n) 0
    have hsum_eq : ∑ i ∈ Finset.range n, ∫ ωX, Y n i ωX ^ 2 ∂P =
        ((n : ℝ) * c n ^ 2 * (b n - a n ^ 2)) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ωZ ^ 2) := by
      have hterm : ∀ i ∈ Finset.range n, ∫ ωX, Y n i ωX ^ 2 ∂P =
          c n ^ 2 * (b n - a n ^ 2) * Z i ωZ ^ 2 := fun i _ ↦ by
        have hrew : (fun ωX ↦ Y n i ωX ^ 2) =
            fun ωX ↦ (c n * Z i ωZ) ^ 2 * (K (X i ωX / h n) - a n) ^ 2 :=
          funext fun ωX ↦ by dsimp only [Y]; ring
        rw [hrew, integral_const_mul]
        have hid : IdentDistrib (fun ωX ↦ (K (X i ωX / h n) - a n) ^ 2)
            (fun ωX ↦ (K (X 0 ωX / h n) - a n) ^ 2) P P := by
          simpa only [Function.comp_def, id_eq] using (hX_id i).comp
            ((continuous_pow 2).measurable.comp
              ((hK_meas.comp (measurable_id.div_const (h n))).sub_const (a n)))
        rw [hid.integral_eq]
        have hvar : ∫ ωX, (K (X 0 ωX / h n) - a n) ^ 2 ∂P = b n - a n ^ 2 := by
          dsimp only [a, b]
          rw [← variance_eq_integral hK0_mem.aemeasurable, variance_eq_sub hK0_mem]
          rfl
        rw [hvar]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      field_simp [hn_ne]
    rw [hsum_eq]
    congr 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hnh_pos : 0 < (n : ℝ) * h n := mul_pos hn_pos (hh_pos n)
    have hcond : ¬ (a n = 0 ∨ n = 0) := not_or.mpr ⟨hna.ne', hn0.ne'⟩
    dsimp only [c, σ_ratio]
    rw [ite_eq_right_iff.mpr fun h_pos ↦ absurd h_pos hcond, div_pow, Real.sq_sqrt hnh_pos.le]
    field_simp [hn_pos.ne', hna.ne', (hh_pos n).ne']
  exact hY_lind.tendsto_charFun_sum_exp hY_indep hY_mean hY_var t

private lemma tendsto_charFun_cond_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : ℕ → Ω → ℝ} {K f : ℝ → ℝ} {h : ℕ → ℝ} {v : ℝ≥0}
    (hZ_erg : IsErgodicProcess Z P) (hZ0 : MemLp (Z 0) 2 P)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf0_pos : 0 < f 0) (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hv : (v : ℝ) = kernelMomentConst K 2 / f 0 * ∫ ω, Z 0 ω ^ 2 ∂P) (t : ℝ) :
    let a : ℕ → ℝ := fun n ↦ ∫ ω, K (X 0 ω / h n) ∂P
    let c : ℕ → ℝ := fun n ↦
      if a n = 0 ∨ n = 0 then 0 else √((n : ℝ) * h n) / ((n : ℝ) * a n)
    Tendsto (fun n ↦ charFun (P.map (fun ω ↦
      ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n))) t)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  intro a c
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  have hZ_path : AEMeasurable (fun ω i ↦ Z i ω) P := hZ_erg.isStationaryProcess.aemeasurable_path
  have hX_path : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
  have hchar_eq := fun n ↦ cond_row_charFun_eq hZ_path hX_path
    (fun i ↦ (hX_law i).aemeasurable) hind_ZX hK_meas h a c t n
    (cond_sum_aemeasurable hZ_erg.aemeasurable (fun i ↦ (hX_law i).aemeasurable) hK_meas h a c n)
  have hlim_ae := tendsto_cond_charFun_ae hZ_erg hZ0 hX_indep hX_law hK hK_meas hM_K
    hf_nonneg hf_int hf_cont hf0_pos hf_bdd hh_pos hh_zero hnh_top hv t
  let ψ : ℕ → Ω → ℂ := fun n ωZ ↦ charFun (P.map (fun ωX ↦
    ∑ i ∈ Finset.range n, c n * Z i ωZ * (K (X i ωX / h n) - a n))) t
  have hψ_aem : ∀ n, AEStronglyMeasurable (ψ n) P := fun n ↦ by
    have hφ_meas : Measurable (fun z : ℕ → ℝ ↦
        ∫ x, Complex.exp ((t : ℂ) * ((∑ i ∈ Finset.range n,
          c n * z i * (K (x i / h n) - a n) : ℝ) : ℂ) * Complex.I)
          ∂(P.map fun ω i ↦ X i ω)) := (hchar_eq n).2.1
    have heq : ψ n = fun ωZ ↦
        (∫ x, Complex.exp ((t : ℂ) * ((∑ i ∈ Finset.range n,
          c n * Z i ωZ * (K (x i / h n) - a n) : ℝ) : ℂ) * Complex.I)
          ∂(P.map fun ω i ↦ X i ω)) :=
      funext fun ωZ ↦ ((hchar_eq n).2.2 ωZ).symm
    rw [heq]
    exact (hφ_meas.comp_aemeasurable hZ_path).aestronglyMeasurable
  have hmain_eq : ∀ n, charFun (P.map (fun ω ↦
      ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n))) t = ∫ ωZ, ψ n ωZ ∂P :=
    fun n ↦ (hchar_eq n).1.trans (integral_congr_ae (ae_of_all _ fun ωZ ↦ (hchar_eq n).2.2 ωZ))
  simp_rw [hmain_eq]
  have hconst : Complex.exp (-(v : ℝ) * t ^ 2 / 2) =
      ∫ _ : Ω, Complex.exp (-(v : ℝ) * t ^ 2 / 2) ∂P := by
    simp
  rw [hconst]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hψ_aem (integrable_const 1) (fun n ↦ ae_of_all _ fun ωZ ↦ norm_charFun_le_one t) hlim_ae

/-- **Longla–Peligrad (2021) Theorem 2 (CLT for random-smoothing kernel mean estimators).**
Let $(Z_i)_{i \in \mathbb{N}}$ be a strictly stationary ergodic sequence in $L^2(P)$ and let
$(X_i)_{i \in \mathbb{N}}$ be an i.i.d.\ sequence independent of $(Z_i)_{i \in \mathbb{N}}$
with bounded integrable density $f$ continuous and positive at $0$. If $K$ is a bounded
probability density kernel and $(h_n)$ satisfies $h_n > 0$, $h_n \to 0$, $n h_n \to \infty$, and
$n h_n \mathrm{Var}(n^{-1} \sum_{i = 0}^{n - 1} Z_i) \to 0$, then
$\sqrt{n h_n}(\hat{\mu}_{n, h_n} - \mathbb{E}[Z_0])$ converges in distribution to the centered
normal law with variance $\frac{c_2(K)}{f(0)} \mathbb{E}[Z_0^2]$. -/
theorem tendstoInDistribution_randomSmoothedMean_of_ergodic
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z X : ℕ → Ω → ℝ} {W : Ω' → ℝ} {K f : ℝ → ℝ} {h : ℕ → ℝ} {v : ℝ≥0}
    (hZ_erg : IsErgodicProcess Z P) (hZ0 : MemLp (Z 0) 2 P)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P)
    (hK : IsDensityKernel K) (hK_meas : Measurable K)
    (hK_bdd : ∃ M_K, ∀ u, K u ≤ M_K)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_cont : ContinuousAt f 0) (hf0_pos : 0 < f 0)
    (hf_bdd : ∃ M_f, ∀ x, f x ≤ M_f)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hZ_var : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n *
      Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P]) atTop (𝓝 0))
    (hv : (v : ℝ) = kernelMomentConst K 2 / f 0 * ∫ ω, Z 0 ω ^ 2 ∂P)
    (hW : HasLaw W (gaussianReal 0 v) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * h n) *
        (randomSmoothedMean Z X K (h n) P n ω - ∫ ω', Z 0 ω' ∂P))
      atTop W (fun _ ↦ P) P' := by
  obtain ⟨M_K, hM_K⟩ := hK_bdd
  let a : ℕ → ℝ := fun n ↦ ∫ ω, K (X 0 ω / h n) ∂P
  let c : ℕ → ℝ := fun n ↦
    if a n = 0 ∨ n = 0 then 0 else √((n : ℝ) * h n) / ((n : ℝ) * a n)
  let S : ℕ → Ω → ℝ := fun n ω ↦
    ∑ i ∈ Finset.range n, c n * Z i ω * (K (X i ω / h n) - a n)
  let Y : ℕ → Ω → ℝ := fun n ω ↦
    √((n : ℝ) * h n) * (randomSmoothedMean Z X K (h n) P n ω - ∫ ω', Z 0 ω' ∂P)
  have hS_aem : ∀ n, AEMeasurable (S n) P := fun n ↦
    cond_sum_aemeasurable hZ_erg.aemeasurable (fun i ↦ (hX_law i).aemeasurable) hK_meas h a c n
  have hY_aem : ∀ n, AEMeasurable (Y n) P := fun n ↦
    ((aemeasurable_randomSmoothedMean hZ_erg.isStationaryProcess.aemeasurable
      (fun i ↦ (hX_law i).aemeasurable) hK_meas (h n) n).sub_const _).const_mul _
  have hS_char : ∀ t : ℝ, Tendsto (fun n ↦ charFun (P.map (S n)) t)
      atTop (𝓝 (charFun (P'.map W) t)) := fun t ↦ by
    have hgauss : charFun (P'.map W) t = Complex.exp (-(v : ℝ) * t ^ 2 / 2) := by
      rw [hW.map_eq, charFun_gaussianReal]
      simp [neg_div]
    rw [hgauss]
    exact tendsto_charFun_cond_sum hZ_erg hZ0 hX_indep hX_law hind_ZX hK hK_meas ⟨M_K, hM_K⟩
      hf_nonneg hf_int hf_cont hf0_pos hf_bdd hh_pos hh_zero hnh_top hv t
  have hS_dist : TendstoInDistribution S atTop W (fun _ ↦ P) P' :=
    TendstoInDistribution.of_tendsto_charFun hS_aem hW.aemeasurable hS_char
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hS_dist hY_aem fun ε hε ↦ ?_
  have ha_lim : Tendsto (fun n : ℕ ↦ (h n)⁻¹ * a n) atTop (𝓝 (f 0)) := by
    have h1 := tendsto_inv_bw_integral_kernel_pow (hX_law 0) hK hK_meas ⟨M_K, hM_K⟩
      hf_nonneg hf_int hf_cont hf_bdd hh_pos hh_zero le_rfl
    simpa [a, kernelMomentConst_one hK] using h1
  have ha_ev : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    filter_upwards [ha_lim.eventually (lt_mem_nhds hf0_pos)] with n hn
    have h1 : 0 < h n * ((h n)⁻¹ * a n) := mul_pos (hh_pos n) hn
    rwa [← mul_assoc, mul_inv_cancel₀ (hh_pos n).ne', one_mul] at h1
  have hdiff_eq : ∀ᶠ n : ℕ in atTop, ∀ ω,
      Y n ω - S n ω = √((n : ℝ) * h n) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω - ∫ ω', Z 0 ω' ∂P) := by
    filter_upwards [ha_ev, eventually_gt_atTop (0 : ℕ)] with n hna hn0 ω
    have hcond : ¬ (a n = 0 ∨ n = 0) := not_or.mpr ⟨hna.ne', hn0.ne'⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    have hS_rew : S n ω = √((n : ℝ) * h n) *
        (((n : ℝ) * a n)⁻¹ * ∑ i ∈ Finset.range n, Z i ω * (K (X i ω / h n) - a n)) := by
      dsimp only [S, c]
      simp_rw [ite_eq_right_iff.mpr fun h_pos ↦ absurd h_pos hcond, div_eq_mul_inv, mul_assoc,
        ← Finset.mul_sum]
    dsimp only [Y]
    rw [randomSmoothedMean_apply, hS_rew]
    change √((n : ℝ) * h n) *
        (((n : ℝ) * a n)⁻¹ * ∑ i ∈ Finset.range n, Z i ω * K (X i ω / h n) -
          ∫ ω', Z 0 ω' ∂P) -
      √((n : ℝ) * h n) *
        (((n : ℝ) * a n)⁻¹ * ∑ i ∈ Finset.range n, Z i ω * (K (X i ω / h n) - a n)) = _
    have hsum_split : ∑ i ∈ Finset.range n, Z i ω * (K (X i ω / h n) - a n) =
        (∑ i ∈ Finset.range n, Z i ω * K (X i ω / h n)) -
          a n * ∑ i ∈ Finset.range n, Z i ω := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum_split]
    field_simp [hn_ne, hna.ne']
    ring
  have hcheb_lim : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * h n * Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P]) / ε ^ 2)
      atTop (𝓝 0) := by
    simpa using hZ_var.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb_lim
    (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hdiff_eq, eventually_gt_atTop (0 : ℕ)] with n hnd hn0
  let Zbar : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω
  have hZbar_mem : MemLp Zbar 2 P :=
    (memLp_finsetSum (Finset.range n) fun i _ ↦
      hZ_erg.isStationaryProcess.memLp_iff i 2 |>.mpr hZ0).const_mul (n : ℝ)⁻¹
  have hZbar_mean : ∫ ω, Zbar ω ∂P = ∫ ω', Z 0 ω' ∂P := by
    dsimp only [Zbar]
    rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i _ ↦
      (hZ_erg.isStationaryProcess.memLp_iff i 1 |>.mpr (hZ0.mono_exponent one_le_two)).integrable
        le_rfl]
    have heq : ∀ i ∈ Finset.range n, ∫ ω, Z i ω ∂P = ∫ ω', Z 0 ω' ∂P := fun i _ ↦
      hZ_erg.isStationaryProcess.integral_eq i
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0.ne'), one_mul]
  let W_n : Ω → ℝ := fun ω ↦ √((n : ℝ) * h n) * Zbar ω
  have hWn_mem : MemLp W_n 2 P := hZbar_mem.const_mul _
  have hWn_mean : ∫ ω, W_n ω ∂P = √((n : ℝ) * h n) * ∫ ω', Z 0 ω' ∂P := by
    dsimp only [W_n]; rw [integral_const_mul, hZbar_mean]
  have hWn_var : Var[W_n; P] =
      (n : ℝ) * h n * Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P] := by
    dsimp only [W_n, Zbar]
    rw [variance_const_mul, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (hh_pos n).le)]
  have hset_eq : {ω | ε ≤ dist (Y n ω) (S n ω)} = {ω | ε ≤ |W_n ω - P[W_n]|} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.dist_eq, hnd ω]
    have hdiff : W_n ω - P[W_n] = √((n : ℝ) * h n) * (Zbar ω - ∫ ω', Z 0 ω' ∂P) := by
      rw [show P[W_n] = ∫ ω', W_n ω' ∂P from rfl, hWn_mean]
      dsimp only [W_n]
      ring
    rw [hdiff]
  rw [hset_eq, measureReal_def]
  have hmeas := meas_ge_le_variance_div_sq hWn_mem hε
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), hWn_var] at htoReal
  exact htoReal

/-- **Non-vacuity and non-degeneracy witness** for
`ProbabilityTheory.tendstoInDistribution_randomSmoothedMean_of_ergodic`: i.i.d.\ Rademacher
observations smoothed against an i.i.d.\ `rectKernel` auxiliary sample with bandwidth
$h_n = (n + 1)^{-1/2}$ satisfy all hypotheses with limiting normal variance $1 > 0$. -/
theorem exists_nontrivial_randomSmoothedMean_clt_witness :
    Nontrivial ((ℕ → ℝ) × (ℕ → ℝ)) ∧ Nontrivial ℝ ∧
      ∃ (P : Measure ((ℕ → ℝ) × (ℕ → ℝ))) (_ : IsProbabilityMeasure P)
        (Z X : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ)
        (K f : ℝ → ℝ) (h : ℕ → ℝ) (v : ℝ≥0),
        IsErgodicProcess Z P ∧ MemLp (Z 0) 2 P ∧
          iIndepFun X P ∧
          (∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P) ∧
          IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P ∧
          IsDensityKernel K ∧ Measurable K ∧ (∃ M_K, ∀ u, K u ≤ M_K) ∧
          (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ContinuousAt f 0 ∧ 0 < f 0 ∧
          (∃ M_f, ∀ x, f x ≤ M_f) ∧
          (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) * h n *
            Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P]) atTop (𝓝 0) ∧
          (v : ℝ) = kernelMomentConst K 2 / f 0 * ∫ ω, Z 0 ω ^ 2 ∂P ∧
          0 < (v : ℝ) ∧
          TendstoInDistribution
            (fun (n : ℕ) ω ↦ √((n : ℝ) * h n) *
              (randomSmoothedMean Z X K (h n) P n ω - ∫ ω', Z 0 ω' ∂P))
            atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  let ν₁ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ν₂ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (rectKernel x)
  have : IsProbabilityMeasure ν₁ := inferInstance
  have : IsProbabilityMeasure ν₂ := isDensityKernel_rectKernel.isProbabilityMeasure_withDensity
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ ν₁
  let P₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ ν₂
  let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) := P₁.prod P₂
  let Z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun i ω ↦ ω.1 i
  let X : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun i ω ↦ ω.2 i
  let h : ℕ → ℝ := fun n ↦ (√((n : ℝ) + 1))⁻¹
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  have hP₂ : IsProbabilityMeasure P₂ := inferInstance
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨inferInstance, inferInstance, P, hP, Z, X, rectKernel, rectKernel, h, 1, ?_⟩
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hPfst : P.map Prod.fst = P₁ := by simp [P]
  have hPsnd : P.map Prod.snd = P₂ := by simp [P]
  have hZ₀_law : ∀ i, HasLaw (fun ω₁ : ℕ → ℝ ↦ ω₁ i) ν₁ P₁ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, by
      simpa [P₁] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν₁) i⟩
  have hZ_law : ∀ i, HasLaw (Z i) ν₁ P := fun i ↦
    ⟨(hZ_meas i).aemeasurable, by
      change P.map ((fun ω₁ : ℕ → ℝ ↦ ω₁ i) ∘ Prod.fst) = ν₁
      rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, hPfst, (hZ₀_law i).map_eq]⟩
  have hX₀_law : ∀ i, HasLaw (fun ω₂ : ℕ → ℝ ↦ ω₂ i) ν₂ P₂ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, by
      simpa [P₂] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν₂) i⟩
  have hX_law : ∀ i, HasLaw (X i) ν₂ P := fun i ↦
    ⟨(hX_meas i).aemeasurable, by
      change P.map ((fun ω₂ : ℕ → ℝ ↦ ω₂ i) ∘ Prod.snd) = ν₂
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, hPsnd, (hX₀_law i).map_eq]⟩
  have hZ_indep_P₁ : iIndepFun (fun i (ω₁ : ℕ → ℝ) ↦ ω₁ i) P₁ :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hZ_id_P₁ : ∀ i, IdentDistrib (fun ω₁ : ℕ → ℝ ↦ ω₁ i) (fun ω₁ ↦ ω₁ 0) P₁ P₁ := fun i ↦
    ⟨(hZ₀_law i).aemeasurable, (hZ₀_law 0).aemeasurable,
      (hZ₀_law i).map_eq.trans (hZ₀_law 0).map_eq.symm⟩
  have hZ_erg_P₁ : IsErgodicProcess (fun i (ω₁ : ℕ → ℝ) ↦ ω₁ i) P₁ :=
    isErgodicProcess_of_iIndepFun_identDistrib hZ_indep_P₁ hZ_id_P₁
  have hZ_erg : IsErgodicProcess Z P := by
    refine ⟨fun i ↦ (hZ_meas i).aemeasurable, ?_⟩
    have hpath : TauCeti.Probability.pathLaw P Z =
        TauCeti.Probability.pathLaw P₁ (fun i (ω₁ : ℕ → ℝ) ↦ ω₁ i) := by
      rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def]
      change P.map Prod.fst = P₁.map id
      rw [hPfst, Measure.map_id]
    rw [hpath]
    exact hZ_erg_P₁.ergodic_shift
  have hZ0_mem : MemLp (Z 0) 2 P := by
    refine MemLp.of_bound (hZ_meas 0).aestronglyMeasurable 1 ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hZ_law 0).map_eq] with ω hω
    rcases hω with h1 | h1 <;> simp [h1]
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas]
    change P.map Prod.snd = Measure.infinitePi (fun i ↦ P.map (X i))
    have hpi : (fun i ↦ P.map (X i)) = fun _ ↦ ν₂ := funext fun i ↦ (hX_law i).map_eq
    rw [hPsnd, hpi]
  have hind_ZX : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ X i ω) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    change P.map id = (P.map Prod.fst).prod (P.map Prod.snd)
    rw [Measure.map_id, hPfst, hPsnd]
  have hrect_le : ∀ u, rectKernel u ≤ 1 / 2 := fun u ↦ by
    rw [rectKernel_apply]; unfold Set.indicator; split_ifs <;> norm_num
  have hrect_cont : ContinuousAt rectKernel 0 := by
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), rectKernel u = 1 / 2 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)) fun u hu ↦ ?_
      rw [rectKernel_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hu.1.le, hu.2.le⟩)]
    exact (continuousAt_const (y := (1 / 2 : ℝ))).congr (hev.mono fun _ h ↦ h.symm)
  have hrect_zero : rectKernel 0 = 1 / 2 := by
    rw [rectKernel_apply, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)]
  have hh_pos : ∀ n, 0 < h n := fun n ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop := by
    have hhalf : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) * √((n : ℝ) + 1)) atTop atTop := by
      have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hrew : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = (1 : ℝ) - ((n : ℝ) + 1)⁻¹ := fun n ↦ by
          field_simp; ring
        simp_rw [hrew]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact hratio.pos_mul_atTop (by norm_num) (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine hhalf.congr fun n ↦ ?_
    dsimp only [h]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsq : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hp.le
    have hne : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [hp.ne', hne]
    rw [hsq]
  have hZ_indep : iIndepFun Z P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hZ_meas]
    change P.map Prod.fst = Measure.infinitePi (fun i ↦ P.map (Z i))
    have hpi : (fun i ↦ P.map (Z i)) = fun _ ↦ ν₁ := funext fun i ↦ (hZ_law i).map_eq
    rw [hPfst, hpi]
  have hZ_mem : ∀ i, MemLp (Z i) 2 P := fun i ↦
    hZ_erg.isStationaryProcess.memLp_iff i 2 |>.mpr hZ0_mem
  have hZ_mean0 : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
    have hid : IdentDistrib (Z i) id P ν₁ := ⟨(hZ_law i).aemeasurable, aemeasurable_id,
      by simpa [Measure.map_id] using (hZ_law i).map_eq⟩
    rw [hid.integral_eq]
    dsimp only [ν₁]
    simpa only [id_eq] using TauCeti.Probability.integral_id_rademacherMeasure
  have hZ_cov_ne : ∀ i j, i ≠ j → cov[Z i, Z j; P] = 0 := fun i j hij ↦ by
    rw [covariance_eq_sub (hZ_mem i) (hZ_mem j),
      (hZ_indep.indepFun hij).integral_mul_eq_mul_integral
        (hZ_mem i).aestronglyMeasurable (hZ_mem j).aestronglyMeasurable,
      hZ_mean0 i, hZ_mean0 j]
    ring
  have hZ_var_eq : ∀ n : ℕ, 0 < n →
      Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P] = (n : ℝ)⁻¹ := fun n hn0 ↦ by
    rw [variance_const_mul, variance_fun_sum' fun i _ ↦ hZ_mem i]
    have hrow : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[Z i, Z j; P] = 1 :=
      fun i hi ↦ by
        have hid : IdentDistrib (Z i) id P ν₁ := ⟨(hZ_law i).aemeasurable, aemeasurable_id,
          by simpa [Measure.map_id] using (hZ_law i).map_eq⟩
        have hself : cov[Z i, Z i; P] = 1 := by
          rw [covariance_self (hZ_mem i).aemeasurable, hid.variance_eq,
            TauCeti.Probability.variance_id_rademacherMeasure]
        rw [← Finset.add_sum_erase _ _ hi,
          Finset.sum_eq_zero fun j hj ↦ hZ_cov_ne i j (Finset.ne_of_mem_erase hj).symm,
          add_zero, hself]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_pow]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    field_simp [hn_ne]
  have hZ_var : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n *
      Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω; P]) atTop (𝓝 0) := by
    refine hh_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [hZ_var_eq n hn0, mul_assoc, mul_comm (h n), ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  have hZ0_sq : ∫ ω, Z 0 ω ^ 2 ∂P = 1 := by
    have hid : IdentDistrib (fun ω ↦ Z 0 ω ^ 2) (fun x : ℝ ↦ x ^ 2) P ν₁ :=
      ⟨((hZ_law 0).aemeasurable.pow_const 2), (continuous_pow 2).measurable.aemeasurable, by
        change P.map ((fun x : ℝ ↦ x ^ 2) ∘ Z 0) = ν₁.map (fun x : ℝ ↦ x ^ 2)
        rw [← Measure.map_map (continuous_pow 2).measurable (hZ_meas 0), (hZ_law 0).map_eq]⟩
    rw [hid.integral_eq]
    dsimp only [ν₁]
    simpa only [even_two, ↓reduceIte] using TauCeti.Probability.integral_pow_rademacherMeasure 2
  have hkmc2 : kernelMomentConst rectKernel 2 = 1 / 2 := by
    rw [kernelMomentConst_def]
    have heq : (fun u ↦ rectKernel u ^ 2) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) := by
      ext u; rw [rectKernel_apply]; unfold Set.indicator; split_ifs <;> norm_num
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
    norm_num
  have hv_eq : ((1 : ℝ≥0) : ℝ) = kernelMomentConst rectKernel 2 / rectKernel 0 *
      ∫ ω, Z 0 ω ^ 2 ∂P := by
    rw [hkmc2, hrect_zero, hZ0_sq]
    norm_num
  have hclt := tendstoInDistribution_randomSmoothedMean_of_ergodic hZ_erg hZ0_mem hX_indep hX_law
    hind_ZX isDensityKernel_rectKernel measurable_rectKernel ⟨1 / 2, hrect_le⟩
    (fun u ↦ isDensityKernel_rectKernel.nonneg u) isDensityKernel_rectKernel.integrable
    hrect_cont (by rw [hrect_zero]; norm_num) ⟨1 / 2, hrect_le⟩ hh_pos hh_zero hnh_top hZ_var
    hv_eq HasLaw.id
  refine ⟨hZ_erg, hZ0_mem, hX_indep, hX_law, hind_ZX, isDensityKernel_rectKernel,
    measurable_rectKernel, ⟨1 / 2, hrect_le⟩,
    fun u ↦ isDensityKernel_rectKernel.nonneg u, isDensityKernel_rectKernel.integrable,
    hrect_cont, by rw [hrect_zero]; norm_num, ⟨1 / 2, hrect_le⟩,
    hh_pos, hh_zero, hnh_top, hZ_var, hv_eq, by norm_num, hclt⟩

end

end ProbabilityTheory
