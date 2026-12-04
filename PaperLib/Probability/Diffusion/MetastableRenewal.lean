/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

/-!
# Metastable Markov Renewal Excursions, Uniform Integrability, Hierarchy Absorption, and Scaling

Reusable Layer 3 theory for geometric Markov renewal excursion series, $L^2$ uniform integrability
of geometrically stopped cycle sums, multi-scale hierarchy absorption, and renewal/periodic
homogenization scaling limits:

1. **Geometric excursion renewal series & exit ratio asymptotics**: exact window bounds for
   geometric excursion series and asymptotic ratio limits under multiplicative `(1 ± η)` envelopes.
2. **$L^2$ uniform integrability & geometric cycle moments**: $L^1$ uniform integrability from
   uniform $L^2$ bounds, the arithmetico-geometric sum `∑' k, (k + 1) * q ^ k = 1 / (1 - q) ^ 2`,
   first- and second-moment bounds for geometrically stopped cycle sums, and rescaled UI.
3. **Multi-scale hierarchy absorption**: Bernoulli escape bound `1 - (1 - δ) ^ n ≤ n * δ`,
   geometric block decay, and hierarchy occupation convergence under fast-entry / slow-exit scales.
4. **Renewal & periodic homogenization scaling bridge**: Slutsky scalar-product convergence in
   measure, random-time-scale LLNs (from a.s. LLN and Anscombe oscillation), homogenization drift
   transfer, and Lyapunov/Lindeberg–Feller CLTs for periodic cycle increments.
5. **Concrete `[Nontrivial]` witnesses & sharpness**: geometric coin-flip cycle witness on `ℕ` and
   heavy-tailed `p = 0` sharpness counterexample.

## Main declarations

* `ProbabilityTheory.excursionSeries_ratio_bounds`,
  `ProbabilityTheory.tendsto_excursionSeries_ratio`,
  `ProbabilityTheory.tendsto_excursionSeries_ratio_of_tendsto_zero`: geometric excursion series
  ratio bounds and asymptotic exit ratio limits.
* `ProbabilityTheory.uniformIntegrable_of_norm_sq_bdd`,
  `ProbabilityTheory.uniformIntegrable_of_secondMoment_bdd`,
  `ProbabilityTheory.tsum_nat_add_one_mul_rpow`,
  `ProbabilityTheory.integrable_natCast_of_tail_le_geometric`,
  `ProbabilityTheory.integrable_sq_natCast_of_tail_le_geometric`,
  `ProbabilityTheory.integral_cycleSum_le`, `ProbabilityTheory.le_integral_cycleSum`,
  `ProbabilityTheory.integral_cycleSum_sq_le`,
  `ProbabilityTheory.uniformIntegrable_scaled_cycleSum`,
  `ProbabilityTheory.uniformIntegrable_rpow_cycleSum`: $L^2$ uniform integrability and
  geometric-stopped cycle moment bounds.
* `ProbabilityTheory.one_sub_rpow_le_mul`, `ProbabilityTheory.tendsto_one_sub_pow_atTop_zero`,
  `ProbabilityTheory.tendsto_hierarchyAbsorption_of_scaleSeparation`: Bernoulli escape inequality
  and multi-scale hierarchy absorption theorem.
* `ProbabilityTheory.tendstoInMeasure_smul_const`,
  `ProbabilityTheory.tendstoInMeasure_comp_randomIndex_of_tendsto_ae`,
  `ProbabilityTheory.tendstoInMeasure_randomTime_div`,
  `ProbabilityTheory.tendstoInMeasure_randomTime_div_of_anscombe`,
  `ProbabilityTheory.tendstoInMeasure_homogenized_of_randomTime`,
  `ProbabilityTheory.isLindebergArray_periodicCycle_of_moment_bdd`,
  `ProbabilityTheory.tendstoInDistribution_periodicCycle_of_moment_bdd`,
  `ProbabilityTheory.tendstoInDistribution_periodicCycle_of_tendsto_var`: renewal scaling laws and
  periodic cycle CLT bridges.
* `ProbabilityTheory.geomCoinMeasure`, `ProbabilityTheory.heavyTailNatMeasure`,
  `ProbabilityTheory.exists_metastableRenewal_witness`,
  `ProbabilityTheory.exists_cycleSum_unbounded_secondMoment_of_zero_escape`: `[Nontrivial]`
  geometric witness and `p = 0` sharpness counterexample.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Geometric Excursion Renewal Series and Exit Ratio Theorem -/

section ExcursionSeries

private lemma tsum_mul_one_sub_eq_div {p b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∑' k : ℕ, p * (1 - b) ^ k = p / b := by
  have hgeom := tsum_geometric_of_lt_one (sub_nonneg.mpr hb1) (sub_lt_self 1 hb0)
  rw [tsum_mul_left, hgeom, sub_sub_cancel, div_eq_mul_inv]

/-- **Non-asymptotic geometric excursion series ratio bounds**: if `0 < b_min ≤ b_max ≤ 1` and
`∑' k, p_min * (1 - b_max) ^ k ≤ P ≤ ∑' k, p_max * (1 - b_min) ^ k`, then
`p_min / b_max ≤ P ∧ P ≤ p_max / b_min`. -/
theorem excursionSeries_ratio_bounds {p_min p_max b_min b_max P : ℝ}
    (hb_min : 0 < b_min) (hb_le : b_min ≤ b_max) (hb_max : b_max ≤ 1)
    (hlo : (∑' k : ℕ, p_min * (1 - b_max) ^ k) ≤ P)
    (hhi : P ≤ ∑' k : ℕ, p_max * (1 - b_min) ^ k) :
    p_min / b_max ≤ P ∧ P ≤ p_max / b_min := by
  rw [tsum_mul_one_sub_eq_div (hb_min.trans_le hb_le) hb_max] at hlo
  rw [tsum_mul_one_sub_eq_div hb_min (hb_le.trans hb_max)] at hhi
  exact ⟨hlo, hhi⟩

/-- **Asymptotic geometric excursion series exit ratio theorem**: along any filter `l`, if
`η → 0`, `q ≥ 0`, `r > 0`, and eventually `p_min, p_max` lie in `[(1 - η) α q, (1 + η) α q]`,
`b_min, b_max` lie in `[(1 - η) β r, (1 + η) β r]` with `0 < α`, `0 < β`, `b_min ≤ b_max ≤ 1`,
and `∑' k, p_min * (1 - b_max) ^ k ≤ P ≤ ∑' k, p_max * (1 - b_min) ^ k`, then
`(β / α) * P → q / r` along `l`. -/
theorem tendsto_excursionSeries_ratio {ι : Type*} {l : Filter ι}
    {α β η p_min p_max b_min b_max P : ι → ℝ} {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hη : Tendsto η l (𝓝 0))
    (hp_min : ∀ᶠ i in l, (1 - η i) * α i * q ≤ p_min i)
    (hp_max : ∀ᶠ i in l, p_max i ≤ (1 + η i) * α i * q)
    (hb_min : ∀ᶠ i in l, (1 - η i) * β i * r ≤ b_min i)
    (hb_max : ∀ᶠ i in l, b_max i ≤ (1 + η i) * β i * r)
    (hα_pos : ∀ᶠ i in l, 0 < α i) (hβ_pos : ∀ᶠ i in l, 0 < β i)
    (hb_le : ∀ᶠ i in l, b_min i ≤ b_max i) (hb_one : ∀ᶠ i in l, b_max i ≤ 1)
    (hlo : ∀ᶠ i in l, (∑' k : ℕ, p_min i * (1 - b_max i) ^ k) ≤ P i)
    (hhi : ∀ᶠ i in l, P i ≤ ∑' k : ℕ, p_max i * (1 - b_min i) ^ k) :
    Tendsto (fun i ↦ (β i / α i) * P i) l (𝓝 (q / r)) := by
  have hη_lt : ∀ᶠ i in l, |η i| < 1 / 2 := by
    simpa only [Real.dist_eq, sub_zero] using
      hη.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
  have hsub1 : Tendsto (fun i ↦ (1 : ℝ) - η i) l (𝓝 (1 - 0)) := tendsto_const_nhds.sub hη
  have hadd1 : Tendsto (fun i ↦ (1 : ℝ) + η i) l (𝓝 (1 + 0)) := tendsto_const_nhds.add hη
  have hlo_lim : Tendsto (fun i ↦ ((1 - η i) / (1 + η i)) * (q / r)) l (𝓝 (q / r)) := by
    simpa using (hsub1.div hadd1 (by norm_num)).mul_const (q / r)
  have hhi_lim : Tendsto (fun i ↦ ((1 + η i) / (1 - η i)) * (q / r)) l (𝓝 (q / r)) := by
    simpa using (hadd1.div hsub1 (by norm_num)).mul_const (q / r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hη_lt, hp_min, hb_min, hb_max, hα_pos, hβ_pos, hb_le, hb_one, hlo, hhi]
      with i hiη hpmin hbmin hbmax hα hβ hble hbone hloi hhii
    obtain ⟨hη_lo, hη_hi⟩ := abs_lt.mp hiη
    have h1sub : 0 < 1 - η i := by linarith
    have h1add : 0 < 1 + η i := by linarith
    have hbmin_pos : 0 < b_min i := lt_of_lt_of_le (by positivity) hbmin
    have hP_lo := (excursionSeries_ratio_bounds hbmin_pos hble hbone hloi hhii).1
    have hnum_nn : 0 ≤ (1 - η i) * α i * q := mul_nonneg (mul_nonneg h1sub.le hα.le) hq
    have hfrac : ((1 - η i) * α i * q) / ((1 + η i) * β i * r) ≤ p_min i / b_max i :=
      (div_le_div_of_nonneg_left hnum_nn (hbmin_pos.trans_le hble) hbmax).trans
        (div_le_div_of_nonneg_right hpmin (hbmin_pos.trans_le hble).le)
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (hfrac.trans hP_lo) (div_pos hβ hα).le)
    field_simp [hα.ne', hβ.ne', h1add.ne', hr.ne']
  · filter_upwards [hη_lt, hp_max, hb_min, hα_pos, hβ_pos, hb_le, hb_one, hlo, hhi]
      with i hiη hpmax hbmin hα hβ hble hbone hloi hhii
    obtain ⟨hη_lo, hη_hi⟩ := abs_lt.mp hiη
    have h1sub : 0 < 1 - η i := by linarith
    have hbmin_pos : 0 < b_min i := lt_of_lt_of_le (by positivity) hbmin
    have hP_hi := (excursionSeries_ratio_bounds hbmin_pos hble hbone hloi hhii).2
    have hden_pos : 0 < (1 - η i) * β i * r := mul_pos (mul_pos h1sub hβ) hr
    have hnum_nn : 0 ≤ (1 + η i) * α i * q := mul_nonneg (mul_nonneg (by linarith) hα.le) hq
    have hfrac : p_max i / b_min i ≤ ((1 + η i) * α i * q) / ((1 - η i) * β i * r) :=
      (div_le_div_of_nonneg_right hpmax hbmin_pos.le).trans
        (div_le_div_of_nonneg_left hnum_nn hden_pos hbmin)
    refine le_trans (mul_le_mul_of_nonneg_left (hP_hi.trans hfrac) (div_pos hβ hα).le)
      (le_of_eq ?_)
    field_simp [hα.ne', hβ.ne', h1sub.ne', hr.ne']

/-- **Asymptotic geometric excursion series exit ratio theorem** when `β → 0` along `l`, which
automatically supplies `b_max ≤ 1` eventually from `b_max ≤ (1 + η) * β * r`. -/
theorem tendsto_excursionSeries_ratio_of_tendsto_zero {ι : Type*} {l : Filter ι}
    {α β η p_min p_max b_min b_max P : ι → ℝ} {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hη : Tendsto η l (𝓝 0)) (hβ_zero : Tendsto β l (𝓝 0))
    (hp_min : ∀ᶠ i in l, (1 - η i) * α i * q ≤ p_min i)
    (hp_max : ∀ᶠ i in l, p_max i ≤ (1 + η i) * α i * q)
    (hb_min : ∀ᶠ i in l, (1 - η i) * β i * r ≤ b_min i)
    (hb_max : ∀ᶠ i in l, b_max i ≤ (1 + η i) * β i * r)
    (hα_pos : ∀ᶠ i in l, 0 < α i) (hβ_pos : ∀ᶠ i in l, 0 < β i)
    (hb_le : ∀ᶠ i in l, b_min i ≤ b_max i)
    (hlo : ∀ᶠ i in l, (∑' k : ℕ, p_min i * (1 - b_max i) ^ k) ≤ P i)
    (hhi : ∀ᶠ i in l, P i ≤ ∑' k : ℕ, p_max i * (1 - b_min i) ^ k) :
    Tendsto (fun i ↦ (β i / α i) * P i) l (𝓝 (q / r)) := by
  have hprod : Tendsto (fun i ↦ ((1 : ℝ) + η i) * β i * r) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds.add hη).mul hβ_zero).mul_const r)
  have hb_one : ∀ᶠ i in l, b_max i ≤ 1 := by
    filter_upwards [hb_max, hprod.eventually_le_const zero_lt_one] with i h1 h2
    exact h1.trans h2
  exact tendsto_excursionSeries_ratio hq hr hη hp_min hp_max hb_min hb_max hα_pos hβ_pos hb_le
    hb_one hlo hhi

end ExcursionSeries

/-! ### 2. $L^2$ Uniform Integrability and Geometric-Stopped Cycle Sums -/

section SecondMomentUniformIntegrability

/-- **$L^2$ uniform integrability criterion in normed spaces**: on a finite measure space, any
family `X : ι → Ω → E` of `P`-a.e. strongly measurable functions with uniformly bounded integrable
squared norm `∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ C` is `UniformIntegrable X 1 P`. -/
theorem uniformIntegrable_of_norm_sq_bdd {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] {X : ι → Ω → E}
    (hX_meas : ∀ i, AEStronglyMeasurable (X i) P)
    (hX_sq : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P)
    (hbdd : ∃ C : ℝ, ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ C) :
    UniformIntegrable X 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hX_meas fun ε hε ↦ ?_
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨0, fun _ ↦ le_top⟩
  obtain ⟨C, hC⟩ := hbdd
  let C₀ : ℝ := max C 1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let K : ℝ≥0 := ⟨C₀ / ε.toReal, by positivity⟩
  have hK_pos : (0 : ℝ) < K := div_pos hC₀ hε_pos
  refine ⟨K, fun i ↦ ?_⟩
  have hind_meas : AEStronglyMeasurable ({ω' | K ≤ ‖X i ω'‖₊}.indicator (X i)) P :=
    (hX_meas i).indicator₀
      (nullMeasurableSet_le (aemeasurable_const (b := K)) (hX_meas i).nnNorm.aemeasurable)
  rw [eLpNorm_one_eq_lintegral_eNorm hind_meas]
  have hpt : ∀ ω, ‖({ω' | K ≤ ‖X i ω'‖₊}.indicator (X i)) ω‖ₑ ≤
      ENNReal.ofReal (‖X i ω‖ ^ 2 / K) := fun ω ↦ by
    by_cases hω : K ≤ ‖X i ω‖₊
    · rw [Set.indicator_of_mem hω, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hK_pos, sq]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hω) (norm_nonneg (X i ω))
    · rw [Set.indicator_of_notMem hω, eNorm_zero]; exact bot_le
  have hint_div : Integrable (fun ω ↦ ‖X i ω‖ ^ 2 / (K : ℝ)) P :=
    (hX_sq i).div_const (K : ℝ)
  calc
    ∫⁻ ω, ‖({ω' | K ≤ ‖X i ω'‖₊}.indicator (X i)) ω‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2 / (K : ℝ)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ ω, ‖X i ω‖ ^ 2 / (K : ℝ) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hint_div (.of_forall fun _ ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal (C₀ / (K : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_div]
      exact div_le_div_of_nonneg_right ((hC i).trans (le_max_left C 1)) hK_pos.le
    _ = ε := by
      have hK_eq : C₀ / (K : ℝ) = ε.toReal := by
        change C₀ / (C₀ / ε.toReal) = ε.toReal
        field_simp [hC₀.ne', hε_pos.ne']
      rw [hK_eq, ENNReal.ofReal_toReal hε_top]

/-- **$L^2$ uniform integrability criterion**: on a finite measure space, any family
`X : ι → Ω → ℝ` of `P`-a.e. strongly measurable real random variables with integrable and uniformly
bounded second moments `∫ ω, X i ω ^ 2 ∂P ≤ C` is `UniformIntegrable X 1 P`. -/
theorem uniformIntegrable_of_secondMoment_bdd {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, AEStronglyMeasurable (X i) P)
    (hX_sq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P)
    (hbdd : ∃ C : ℝ, ∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ C) :
    UniformIntegrable X 1 P :=
  uniformIntegrable_of_norm_sq_bdd hX_meas (by simpa only [Real.norm_eq_abs, sq_abs] using hX_sq)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hbdd)

end SecondMomentUniformIntegrability

section CycleSums

private lemma sum_range_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma hasSum_nat_add_one_mul_rpow {q : ℝ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * q ^ k) (1 / (1 - q) ^ 2) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hq)
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hq).add (hasSum_geometric_of_norm_lt_one hq)
  convert hsum using 1
  · ext k; ring
  · field_simp [h1q]; ring

/-- Exact arithmetico-geometric series identity: for `0 ≤ q < 1`,
`∑' k : ℕ, ((k : ℝ) + 1) * q ^ k = 1 / (1 - q) ^ 2`. -/
theorem tsum_nat_add_one_mul_rpow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, ((k : ℝ) + 1) * q ^ k = 1 / (1 - q) ^ 2 :=
  (hasSum_nat_add_one_mul_rpow (by rwa [Real.norm_of_nonneg hq0])).tsum_eq

private lemma aemeasurable_cycleSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Δ : ℕ → Ω → ℝ} {N : Ω → ℕ} (hΔ : ∀ k, AEMeasurable (Δ k) P) (hN : AEMeasurable N P) :
    AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range (N ω), Δ k ω) P := by
  let Δ' : ℕ → Ω → ℝ := fun k ↦ (hΔ k).mk (Δ k)
  let N' : Ω → ℕ := hN.mk N
  refine ⟨fun ω ↦ ∑ k ∈ Finset.range (N' ω), Δ' k ω, ?_, ?_⟩
  · intro s hs
    have hpre : (fun ω ↦ ∑ k ∈ Finset.range (N' ω), Δ' k ω) ⁻¹' s =
        ⋃ m : ℕ, {ω | N' ω = m} ∩ {ω | (∑ k ∈ Finset.range m, Δ' k ω) ∈ s} := by
      ext ω; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun m ↦
      (hN.measurable_mk (measurableSet_singleton m)).inter ?_
    exact (Finset.measurable_fun_sum (Finset.range m) fun k _ ↦ (hΔ k).measurable_mk) hs
  · filter_upwards [hN.ae_eq_mk, ae_all_iff.mpr fun k ↦ (hΔ k).ae_eq_mk] with ω hNω hΔω
    rw [hNω]
    exact Finset.sum_congr rfl fun k _ ↦ hΔω k

private lemma lintegral_natCast_eq_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : Ω → ℕ} (hN : AEMeasurable N P) :
    ∫⁻ ω, ((N ω : ℕ) : ℝ≥0∞) ∂P = ∑' k : ℕ, P {ω | k < N ω} := by
  have hpt : (fun ω ↦ ((N ω : ℕ) : ℝ≥0∞)) =
      fun ω ↦ ∑' k : ℕ, ({ω' | k < N ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) ω := by
    ext ω
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
    have hfin : ∑' k : ℕ, (if k < N ω then (1 : ℝ≥0∞) else 0) =
        ∑ k ∈ Finset.range (N ω), (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range (N ω)) fun k hk ↦ by
        simp [Finset.mem_range.not.mp hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hpt, lintegral_tsum fun k ↦
    aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hN)]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator₀ (nullMeasurableSet_lt aemeasurable_const hN), setLIntegral_const,
    one_mul]

private lemma lintegral_natCast_sq_eq_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : Ω → ℕ} (hN : AEMeasurable N P) :
    ∫⁻ ω, ((N ω ^ 2 : ℕ) : ℝ≥0∞) ∂P =
      ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) * P {ω | k < N ω} := by
  have hpt : (fun ω ↦ ((N ω ^ 2 : ℕ) : ℝ≥0∞)) =
      fun ω ↦ ∑' k : ℕ, ({ω' | k < N ω'}.indicator (fun _ ↦ ((2 * k + 1 : ℕ) : ℝ≥0∞))) ω := by
    ext ω
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
    have hfin : ∑' k : ℕ, (if k < N ω then ((2 * k + 1 : ℕ) : ℝ≥0∞) else 0) =
        ∑ k ∈ Finset.range (N ω), ((2 * k + 1 : ℕ) : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range (N ω)) fun k hk ↦ by
        simp [Finset.mem_range.not.mp hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [hfin, ← Nat.cast_sum, sum_range_two_mul_add_one]
  rw [hpt, lintegral_tsum fun k ↦
    aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hN)]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator₀ (nullMeasurableSet_lt aemeasurable_const hN), setLIntegral_const]

/-- Integrability and first-moment upper bound `∫ ω, (N ω : ℝ) ∂P ≤ 1 / p` for any stopping
index `N : Ω → ℕ` with geometric tail `P.real {ω | k < N ω} ≤ (1 - p) ^ k` (`0 < p ≤ 1`). -/
theorem integrable_natCast_of_tail_le_geometric {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → ℕ} (hN : AEMeasurable N P) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (htail : ∀ k : ℕ, P.real {ω | k < N ω} ≤ (1 - p) ^ k) :
    Integrable (fun ω ↦ (N ω : ℝ)) P ∧ ∫ ω, (N ω : ℝ) ∂P ≤ 1 / p := by
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (N ω : ℝ) ∂P ≤ ENNReal.ofReal (1 / p) := by
    rw [show (fun ω ↦ ENNReal.ofReal (N ω : ℝ)) = fun ω ↦ ((N ω : ℕ) : ℝ≥0∞) from
        funext fun ω ↦ ENNReal.ofReal_natCast (N ω), lintegral_natCast_eq_tsum hN]
    have hsumm : Summable (fun k : ℕ ↦ (1 - p) ^ k) :=
      summable_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)
    have htsum : ∑' k : ℕ, ENNReal.ofReal ((1 - p) ^ k) = ENNReal.ofReal (1 / p) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (sub_nonneg.mpr hp1) k) hsumm,
        tsum_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0), sub_sub_cancel,
        one_div]
    refine (tsum_le_tsum fun k ↦ ?_).trans_eq htsum
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail k)
  have hint : Integrable (fun ω ↦ (N ω : ℝ)) P := by
    refine ⟨(measurable_from_top.comp_aemeasurable hN).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg zero_le_one hp0.le),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Nat.cast_nonneg _)]
  exact hlin_le

/-- Integrability and second-moment upper bound `∫ ω, (N ω : ℝ) ^ 2 ∂P ≤ 2 / p ^ 2` for any
stopping index `N : Ω → ℕ` with geometric tail `P.real {ω | k < N ω} ≤ (1 - p) ^ k`
(`0 < p ≤ 1`). -/
theorem integrable_sq_natCast_of_tail_le_geometric {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → ℕ} (hN : AEMeasurable N P) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (htail : ∀ k : ℕ, P.real {ω | k < N ω} ≤ (1 - p) ^ k) :
    Integrable (fun ω ↦ (N ω : ℝ) ^ 2) P ∧ ∫ ω, (N ω : ℝ) ^ 2 ∂P ≤ 2 / p ^ 2 := by
  have hlin_le : ∫⁻ ω, ENNReal.ofReal ((N ω : ℝ) ^ 2) ∂P ≤ ENNReal.ofReal (2 / p ^ 2) := by
    rw [show (fun ω ↦ ENNReal.ofReal ((N ω : ℝ) ^ 2)) = fun ω ↦ ((N ω ^ 2 : ℕ) : ℝ≥0∞) from
        funext fun ω ↦ by rw [← Nat.cast_pow, ENNReal.ofReal_natCast],
      lintegral_natCast_sq_eq_tsum hN]
    have hsumm : Summable (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) * (1 - p) ^ k) :=
      ((hasSum_nat_add_one_mul_rpow (by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hp1)]
        exact sub_lt_self 1 hp0)).mul_left 2).summable.congr fun k ↦ by ring
    have htsum : ∑' k : ℕ, ENNReal.ofReal (2 * ((k : ℝ) + 1) * (1 - p) ^ k) =
        ENNReal.ofReal (2 / p ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp1) k)) hsumm]
      simp_rw [mul_assoc, tsum_mul_left]
      rw [tsum_nat_add_one_mul_rpow (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0), sub_sub_cancel,
        mul_one_div]
    refine (tsum_le_tsum fun k ↦ ?_).trans_eq htsum
    rw [← ofReal_measureReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcoef : ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
    exact (mul_le_mul hcoef (htail k) measureReal_nonneg (by positivity)).trans_eq (by ring)
  have hint : Integrable (fun ω ↦ (N ω : ℝ) ^ 2) P := by
    refine ⟨((measurable_from_top.comp_aemeasurable hN).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg zero_le_two (sq_nonneg p)),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  exact hlin_le

/-- **First-moment upper bound for geometrically stopped cycle sums**: if `0 ≤ Δ k ω ≤ M` and
`P.real {ω | k < N ω} ≤ (1 - p) ^ k` (`0 < p ≤ 1`), then the stopped sum
`∑ k ∈ Finset.range (N ω), Δ k ω` is integrable with expectation `≤ M / p`. -/
theorem integral_cycleSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Δ : ℕ → Ω → ℝ} {N : Ω → ℕ} {M p : ℝ} (hM : 0 ≤ M)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hΔ_meas : ∀ k, AEMeasurable (Δ k) P)
    (hΔ_nonneg : ∀ k ω, 0 ≤ Δ k ω) (hΔ_le : ∀ k ω, Δ k ω ≤ M)
    (hN_meas : AEMeasurable N P) (htail : ∀ k : ℕ, P.real {ω | k < N ω} ≤ (1 - p) ^ k) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (N ω), Δ k ω) P ∧
      ∫ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ∂P ≤ M / p := by
  obtain ⟨hN_int, hN_le⟩ := integrable_natCast_of_tail_le_geometric hN_meas hp0 hp1 htail
  have hS_bd : ∀ ω, ∑ k ∈ Finset.range (N ω), Δ k ω ≤ M * (N ω : ℝ) := fun ω ↦
    (Finset.sum_le_sum fun k _ ↦ hΔ_le k ω).trans_eq (by simp [mul_comm])
  have hS_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (N ω), Δ k ω) P :=
    (hN_int.const_mul M).mono' (aemeasurable_cycleSum hΔ_meas hN_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hΔ_nonneg k ω)]
        exact hS_bd ω)
  refine ⟨hS_int, ?_⟩
  calc
    ∫ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ∂P
        ≤ ∫ ω, M * (N ω : ℝ) ∂P := integral_mono hS_int (hN_int.const_mul M) hS_bd
    _ = M * ∫ ω, (N ω : ℝ) ∂P := integral_const_mul M _
    _ ≤ M * (1 / p) := mul_le_mul_of_nonneg_left hN_le hM
    _ = M / p := mul_one_div M p

/-- **First-moment lower bound for geometrically stopped cycle sums**: if `0 ≤ m ≤ Δ k ω`,
`(1 - p_max) ^ k ≤ P.real {ω | k < N ω}` (`0 < p_max ≤ 1`), and `N` is integrable, then
`m / p_max ≤ ∫ ω, ∑ k ∈ Finset.range (N ω), Δ k ω ∂P`. -/
theorem le_integral_cycleSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Δ : ℕ → Ω → ℝ} {N : Ω → ℕ} {m p_max : ℝ} (hm : 0 ≤ m)
    (hp0 : 0 < p_max) (hp1 : p_max ≤ 1)
    (hΔ_le : ∀ k ω, m ≤ Δ k ω) (hN_meas : AEMeasurable N P)
    (hS_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (N ω), Δ k ω) P)
    (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (htail : ∀ k : ℕ, (1 - p_max) ^ k ≤ P.real {ω | k < N ω}) :
    m / p_max ≤ ∫ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ∂P := by
  have hsumm : Summable (fun k : ℕ ↦ (1 - p_max) ^ k) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)
  have htsum : ENNReal.ofReal (1 / p_max) = ∑' k : ℕ, ENNReal.ofReal ((1 - p_max) ^ k) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (sub_nonneg.mpr hp1) k) hsumm,
      tsum_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0), sub_sub_cancel,
      one_div]
  have hN_ge_lin : ENNReal.ofReal (1 / p_max) ≤ ∫⁻ ω, ENNReal.ofReal (N ω : ℝ) ∂P := by
    rw [htsum, show (fun ω ↦ ENNReal.ofReal (N ω : ℝ)) = fun ω ↦ ((N ω : ℕ) : ℝ≥0∞) from
        funext fun ω ↦ ENNReal.ofReal_natCast (N ω), lintegral_natCast_eq_tsum hN_meas]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail k)
  have hN_ge : 1 / p_max ≤ ∫ ω, (N ω : ℝ) ∂P := by
    rwa [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hN_int (.of_forall fun _ ↦ Nat.cast_nonneg _)]
  have hS_ge : ∀ ω, m * (N ω : ℝ) ≤ ∑ k ∈ Finset.range (N ω), Δ k ω := fun ω ↦
    (Finset.sum_le_sum fun k _ ↦ hΔ_le k ω).trans_eq' (by simp [mul_comm])
  calc
    m / p_max = m * (1 / p_max) := (mul_one_div m p_max).symm
    _ ≤ m * ∫ ω, (N ω : ℝ) ∂P := mul_le_mul_of_nonneg_left hN_ge hm
    _ = ∫ ω, m * (N ω : ℝ) ∂P := (integral_const_mul m _).symm
    _ ≤ ∫ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ∂P :=
      integral_mono (hN_int.const_mul m) hS_int hS_ge

/-- **Second-moment bound for geometrically stopped cycle sums**: if `0 ≤ Δ k ω ≤ M` and
`P.real {ω | k < N ω} ≤ (1 - p) ^ k` (`0 < p ≤ 1`), then `(∑ k ∈ Finset.range (N ω), Δ k ω) ^ 2`
is integrable with `∫ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ^ 2 ∂P ≤ 2 * M ^ 2 / p ^ 2`. -/
theorem integral_cycleSum_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Δ : ℕ → Ω → ℝ} {N : Ω → ℕ} {M p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hΔ_meas : ∀ k, AEMeasurable (Δ k) P)
    (hΔ_nonneg : ∀ k ω, 0 ≤ Δ k ω) (hΔ_le : ∀ k ω, Δ k ω ≤ M)
    (hN_meas : AEMeasurable N P) (htail : ∀ k : ℕ, P.real {ω | k < N ω} ≤ (1 - p) ^ k) :
    Integrable (fun ω ↦ (∑ k ∈ Finset.range (N ω), Δ k ω) ^ 2) P ∧
      ∫ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ^ 2 ∂P ≤ 2 * M ^ 2 / p ^ 2 := by
  obtain ⟨hN2_int, hN2_le⟩ := integrable_sq_natCast_of_tail_le_geometric hN_meas hp0 hp1 htail
  have hS2_bd : ∀ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ^ 2 ≤ M ^ 2 * (N ω : ℝ) ^ 2 := fun ω ↦ by
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range (N ω), Δ k ω :=
      Finset.sum_nonneg fun k _ ↦ hΔ_nonneg k ω
    have hlin : ∑ k ∈ Finset.range (N ω), Δ k ω ≤ M * (N ω : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ hΔ_le k ω).trans_eq (by simp [mul_comm])
    exact (pow_le_pow_left₀ hnonneg hlin 2).trans_eq (by ring)
  have hS2_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range (N ω), Δ k ω) ^ 2) P :=
    (hN2_int.const_mul (M ^ 2)).mono'
      ((aemeasurable_cycleSum hΔ_meas hN_meas).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS2_bd ω)
  refine ⟨hS2_int, ?_⟩
  calc
    ∫ ω, (∑ k ∈ Finset.range (N ω), Δ k ω) ^ 2 ∂P
        ≤ ∫ ω, M ^ 2 * (N ω : ℝ) ^ 2 ∂P := integral_mono hS2_int (hN2_int.const_mul (M ^ 2)) hS2_bd
    _ = M ^ 2 * ∫ ω, (N ω : ℝ) ^ 2 ∂P := integral_const_mul (M ^ 2) _
    _ ≤ M ^ 2 * (2 / p ^ 2) := mul_le_mul_of_nonneg_left hN2_le (sq_nonneg M)
    _ = 2 * M ^ 2 / p ^ 2 := by ring

/-- **$L^2$-boundedness and uniform integrability of rescaled geometric cycle sums**: if
`0 < a i`, `c * a i ≤ p i ≤ 1` (`c > 0`), `0 ≤ Δ i k ω ≤ M`, and `N i` has geometric tail
`(1 - p i) ^ k`, then `a i * ∑ k ∈ Finset.range (N i ω), Δ i k ω` has second moment uniformly
bounded by `2 * M ^ 2 / c ^ 2` and is `UniformIntegrable` in `L¹(P)`. -/
theorem uniformIntegrable_scaled_cycleSum {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Δ : ι → ℕ → Ω → ℝ} {N : ι → Ω → ℕ}
    {a p : ι → ℝ} {M c : ℝ} (hc : 0 < c) (ha : ∀ i, 0 < a i)
    (hp_le : ∀ i, p i ≤ 1) (hpa : ∀ i, c * a i ≤ p i)
    (hΔ_meas : ∀ i k, AEMeasurable (Δ i k) P)
    (hΔ_nonneg : ∀ i k ω, 0 ≤ Δ i k ω) (hΔ_le : ∀ i k ω, Δ i k ω ≤ M)
    (hN_meas : ∀ i, AEMeasurable (N i) P)
    (htail : ∀ i k, P.real {ω | k < N i ω} ≤ (1 - p i) ^ k) :
    (∀ i, ∫ ω, (a i * ∑ k ∈ Finset.range (N i ω), Δ i k ω) ^ 2 ∂P ≤ 2 * M ^ 2 / c ^ 2) ∧
      UniformIntegrable (fun i ω ↦ a i * ∑ k ∈ Finset.range (N i ω), Δ i k ω) 1 P := by
  have hp_pos : ∀ i, 0 < p i := fun i ↦ lt_of_lt_of_le (mul_pos hc (ha i)) (hpa i)
  have hsq_all : ∀ i,
      Integrable (fun ω ↦ (a i * ∑ k ∈ Finset.range (N i ω), Δ i k ω) ^ 2) P ∧
        ∫ ω, (a i * ∑ k ∈ Finset.range (N i ω), Δ i k ω) ^ 2 ∂P ≤ 2 * M ^ 2 / c ^ 2 := fun i ↦ by
    obtain ⟨hS2_int, hS2_le⟩ := integral_cycleSum_sq_le (hp_pos i) (hp_le i)
      (hΔ_meas i) (hΔ_nonneg i) (hΔ_le i) (hN_meas i) (htail i)
    have hrew : (fun ω ↦ (a i * ∑ k ∈ Finset.range (N i ω), Δ i k ω) ^ 2) =
        fun ω ↦ a i ^ 2 * (∑ k ∈ Finset.range (N i ω), Δ i k ω) ^ 2 := funext fun _ ↦ by ring
    refine ⟨hrew ▸ hS2_int.const_mul (a i ^ 2), ?_⟩
    rw [hrew, integral_const_mul]
    have hdiv : a i ^ 2 / p i ^ 2 ≤ 1 / c ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (hp_pos i)) (sq_pos_of_pos hc), one_mul]
      have hsq := pow_le_pow_left₀ (mul_pos hc (ha i)).le (hpa i) 2
      linarith [show (c * a i) ^ 2 = a i ^ 2 * c ^ 2 by ring]
    calc
      a i ^ 2 * ∫ ω, (∑ k ∈ Finset.range (N i ω), Δ i k ω) ^ 2 ∂P
          ≤ a i ^ 2 * (2 * M ^ 2 / p i ^ 2) := mul_le_mul_of_nonneg_left hS2_le (sq_nonneg _)
      _ = 2 * M ^ 2 * (a i ^ 2 / p i ^ 2) := by ring
      _ ≤ 2 * M ^ 2 * (1 / c ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * M ^ 2 / c ^ 2 := by ring
  refine ⟨fun i ↦ (hsq_all i).2, uniformIntegrable_of_secondMoment_bdd ?_ (fun i ↦ (hsq_all i).1)
    ⟨2 * M ^ 2 / c ^ 2, fun i ↦ (hsq_all i).2⟩⟩
  exact fun i ↦
    ((aemeasurable_cycleSum (hΔ_meas i) (hN_meas i)).const_mul (a i)).aestronglyMeasurable

/-- Power-law specialization of `ProbabilityTheory.uniformIntegrable_scaled_cycleSum` for
`ε ∈ Set.Ioc 0 ε₀` with scaling `(ε : ℝ) ^ γ` and exit probability `p (x, ε) ≥ c * ε ^ γ`. -/
theorem uniformIntegrable_rpow_cycleSum {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ε₀ γ M c : ℝ}
    {Δ : α × Set.Ioc (0 : ℝ) ε₀ → ℕ → Ω → ℝ} {N : α × Set.Ioc (0 : ℝ) ε₀ → Ω → ℕ}
    {p : α × Set.Ioc (0 : ℝ) ε₀ → ℝ} (hc : 0 < c)
    (hp_le : ∀ i, p i ≤ 1) (hpa : ∀ i, c * (i.2 : ℝ) ^ γ ≤ p i)
    (hΔ_meas : ∀ i k, AEMeasurable (Δ i k) P)
    (hΔ_nonneg : ∀ i k ω, 0 ≤ Δ i k ω) (hΔ_le : ∀ i k ω, Δ i k ω ≤ M)
    (hN_meas : ∀ i, AEMeasurable (N i) P)
    (htail : ∀ i k, P.real {ω | k < N i ω} ≤ (1 - p i) ^ k) :
    UniformIntegrable
      (fun i : α × Set.Ioc (0 : ℝ) ε₀ ↦
        fun ω ↦ (i.2 : ℝ) ^ γ * ∑ k ∈ Finset.range (N i ω), Δ i k ω)
      1 P :=
  (uniformIntegrable_scaled_cycleSum hc (fun i ↦ Real.rpow_pos_of_pos i.2.2.1 γ)
    hp_le hpa hΔ_meas hΔ_nonneg hΔ_le hN_meas htail).2

end CycleSums

/-! ### 3. Multi-Scale Perturbed Markov Chain Absorption and Hierarchy Convergence -/

section HierarchyAbsorption

/-- Elementary Bernoulli escape bound: `1 - (1 - δ) ^ n ≤ n * δ` for `δ ≤ 1` and `n : ℕ`. -/
theorem one_sub_rpow_le_mul {δ : ℝ} (hδ1 : δ ≤ 1) (n : ℕ) :
    1 - (1 - δ) ^ n ≤ (n : ℝ) * δ := by
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -δ) n
  rw [← sub_eq_add_neg] at hbern
  linarith

/-- Geometric-block capture decay: `(1 - δ₀) ^ m → 0` as `m → ∞` for `0 < δ₀ ≤ 1`. -/
theorem tendsto_one_sub_pow_atTop_zero {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1) :
    Tendsto (fun m : ℕ ↦ (1 - δ₀) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ₀_le) (sub_lt_self 1 hδ₀_pos)

/-- **Hierarchy scale-separation absorption theorem**: along any filter `F`, if probability weights
`μ t : Fin m → ℝ` satisfy a fast-entry / slow-exit leakage bound
`∑ k ≥ l, μ t k ≤ (n t : ℝ) * δ_out t + (1 - δ₀) ^ q t` with `n t * δ_out t → 0`, `δ₀ ∈ (0, 1]`,
`q t → ∞`, and conditional weights on `{k | k.val < l}` lie within `η t → 0` of `w k` (with
`w k ≥ 0`, `∑ k, w k = 1`), then `μ t k → w k` along `F` for every `k : Fin m`. -/
theorem tendsto_hierarchyAbsorption_of_scaleSeparation {ι : Type*} {F : Filter ι}
    {m l : ℕ} {μ : ι → Fin m → ℝ} {w : Fin m → ℝ} {n q : ι → ℕ} {δ_out η : ι → ℝ} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1)
    (hμ_nonneg : ∀ᶠ t in F, ∀ k : Fin m, 0 ≤ μ t k)
    (hμ_sum : ∀ᶠ t in F, ∑ k : Fin m, μ t k = 1)
    (hw_nonneg : ∀ k : Fin m, 0 ≤ w k) (hw_sum : ∑ k : Fin m, w k = 1)
    (hle_leak : ∀ᶠ t in F,
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ l ≤ k.val), μ t k ≤
        (n t : ℝ) * δ_out t + (1 - δ₀) ^ q t)
    (h_out : Tendsto (fun t ↦ (n t : ℝ) * δ_out t) F (𝓝 0))
    (hq : Tendsto q F atTop) (hη : Tendsto η F (𝓝 0))
    (hcond : ∀ᶠ t in F, ∀ k : Fin m, k.val < l →
      |μ t k / (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < l), μ t j) - w k| ≤ η t) :
    ∀ k : Fin m, Tendsto (fun t ↦ μ t k) F (𝓝 (w k)) := by
  rcases eq_or_neBot F with rfl | hne
  · intro _; simp
  let S_low : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ k.val < l)
  let S_high : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ l ≤ k.val)
  have hpart : ∀ f : Fin m → ℝ, ∑ k ∈ S_low, f k + ∑ k ∈ S_high, f k = ∑ k : Fin m, f k :=
    fun f ↦ by
      simpa [S_low, S_high, not_lt] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k.val < l) f)
  have hp_high_zero : Tendsto (fun t ↦ ∑ k ∈ S_high, μ t k) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hle_leak
    · simpa using h_out.add ((tendsto_one_sub_pow_atTop_zero hδ₀_pos hδ₀_le).comp hq)
    · filter_upwards [hμ_nonneg] with t ht; exact Finset.sum_nonneg fun k _ ↦ ht k
  have hp_low_one : Tendsto (fun t ↦ ∑ k ∈ S_low, μ t k) F (𝓝 1) := by
    have hlim : Tendsto (fun t ↦ 1 - ∑ k ∈ S_high, μ t k) F (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hp_high_zero
    refine hlim.congr' ?_
    filter_upwards [hμ_sum] with t ht
    linarith [hpart (μ t)]
  have ht_low : ∀ k : Fin m, k.val < l → Tendsto (fun t ↦ μ t k) F (𝓝 (w k)) := fun k hk ↦ by
    have hratio : Tendsto (fun t ↦ μ t k / ∑ j ∈ S_low, μ t j) F (𝓝 (w k)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hcond] with t ht
      simpa [Real.norm_eq_abs] using ht k hk
    have hmul : Tendsto (fun t ↦ (∑ j ∈ S_low, μ t j) * (μ t k / ∑ j ∈ S_low, μ t j)) F
        (𝓝 (w k)) := by simpa using hp_low_one.mul hratio
    refine hmul.congr' ?_
    filter_upwards [hp_low_one.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t
      (ht : 0 < ∑ k ∈ S_low, μ t k)
    exact mul_div_cancel₀ _ ht.ne'
  have hw_low_sum : ∑ k ∈ S_low, w k = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum S_low fun k hk ↦ ht_low k (Finset.mem_filter.mp hk).2)
      hp_low_one
  have hw_high_zero : ∀ k ∈ S_high, w k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw_nonneg k).mp (by linarith [hpart w])
  intro k
  by_cases hk : k.val < l
  · exact ht_low k hk
  · have hk_high : k ∈ S_high := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_of_not_gt hk⟩
    rw [hw_high_zero k hk_high]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp_high_zero ?_ ?_
    · filter_upwards [hμ_nonneg] with t ht; exact ht k
    · filter_upwards [hμ_nonneg] with t ht
      exact Finset.single_le_sum (fun j _ ↦ ht j) hk_high

end HierarchyAbsorption

/-! ### 4. Renewal Scaling LLN and Periodic Homogenization CLT Bridge -/

section ScalingBridge

/-- **Scalar-product Slutsky convergence in measure**: if `S i → c` in `P`-measure and `U i → a`
in `P`-measure in a real normed space `E`, then `S i ω • U i ω → c • a` in `P`-measure. -/
theorem tendstoInMeasure_smul_const {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {l : Filter ι} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ι → Ω → ℝ} {U : ι → Ω → E}
    {c : ℝ} {a : E} (hS : TendstoInMeasure P S l (fun _ ↦ c))
    (hU : TendstoInMeasure P U l (fun _ ↦ a)) :
    TendstoInMeasure P (fun i ω ↦ S i ω • U i ω) l (fun _ ↦ c • a) := by
  rw [tendstoInMeasure_iff_norm] at hS hU ⊢
  intro ε hε
  let δ₁ : ℝ := ε / (3 * (‖a‖ + 1))
  let δ₂ : ℝ := min 1 (ε / (3 * (|c| + 1)))
  have hsum : Tendsto (fun i ↦ P {ω | δ₁ ≤ ‖S i ω - c‖} + P {ω | δ₂ ≤ ‖U i ω - a‖}) l (𝓝 0) := by
    simpa using (hS δ₁ (by positivity)).add (hU δ₂ (lt_min zero_lt_one (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ bot_le) (.of_forall fun i ↦ ?_)
  refine (measure_mono (s := {ω | ε ≤ ‖S i ω • U i ω - c • a‖}) fun ω hω ↦ ?_).trans
    (measure_union_le _ _)
  rw [Set.mem_ofPred_eq] at hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have hsplit : S i ω • U i ω - c • a =
      (S i ω - c) • (U i ω - a) + (S i ω - c) • a + c • (U i ω - a) := by
    simp only [sub_smul, smul_sub]; abel
  have hbd : ‖S i ω • U i ω - c • a‖ ≤
      ‖S i ω - c‖ * ‖U i ω - a‖ + ‖S i ω - c‖ * ‖a‖ + |c| * ‖U i ω - a‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_smul _ _).le (norm_smul _ _).le)) ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖S i ω - c‖ * ‖U i ω - a‖ < δ₁ * 1 := by
    have hU1 : ‖U i ω - a‖ < 1 := hnot.2.trans_le (min_le_left _ _)
    nlinarith [norm_nonneg (S i ω - c), norm_nonneg (U i ω - a)]
  have h2 : ‖S i ω - c‖ * ‖a‖ ≤ δ₁ * ‖a‖ :=
    mul_le_mul_of_nonneg_right hnot.1.le (norm_nonneg a)
  have h3 : |c| * ‖U i ω - a‖ ≤ |c| * (ε / (3 * (|c| + 1))) :=
    mul_le_mul_of_nonneg_left (hnot.2.le.trans (min_le_right _ _)) (abs_nonneg c)
  have hlt1 : δ₁ * (1 + ‖a‖) ≤ ε / 3 := by
    dsimp [δ₁]
    rw [mul_comm, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg a]
  have hlt2 : |c| * (ε / (3 * (|c| + 1))) < ε / 3 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_three]
    nlinarith [abs_nonneg c]
  linarith

/-- **Random-index transfer from almost-sure convergence**: if `Z n ω → a` `P`-a.e. in a Borel
metric space (`Z n` a.e. measurable) and `N i → ∞` in `P`-measure along `l`, then `Z (N i ω) ω → a`
in `P`-measure along `l`. -/
theorem tendstoInMeasure_comp_randomIndex_of_tendsto_ae {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Z : ℕ → Ω → E} {N : ι → Ω → ℕ} {a : E} (hZ_meas : ∀ n, AEMeasurable (Z n) P)
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 a))
    (hN_top : ∀ M : ℕ, Tendsto (fun i ↦ P {ω | N i ω < M}) l (𝓝 0)) :
    TendstoInMeasure P (fun i ω ↦ Z (N i ω) ω) l (fun _ ↦ a) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  let B : ℕ → Set Ω := fun M ↦ ⋃ n ≥ M, {ω | ε ≤ dist (Z n ω) a}
  have hB_meas : ∀ M, NullMeasurableSet (B M) P := fun M ↦ .iUnion fun n ↦ .iUnion fun _ ↦
    nullMeasurableSet_le aemeasurable_const
      ((continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable.comp_aemeasurable
        (hZ_meas n))
  have hB_anti : Antitone B := fun m n hmn ω hω ↦ by
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk, hdist⟩ := hω
    exact ⟨k, hmn.trans hk, hdist⟩
  have hB_inter : P (⋂ M, B M) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hZ)
    intro hconv
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hconv ε hε
    obtain ⟨n, hn, hdist⟩ := by simpa [B] using Set.mem_iInter.mp hω M
    exact (hM n hn).not_ge hdist
  have hB_lim : Tendsto (fun M ↦ P (B M)) atTop (𝓝 0) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top P _⟩
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨M, hBM⟩ := ENNReal.tendsto_atTop_zero.mp hB_lim (η / 2) hη2
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hN_top M)) (η / 2) hη2] with i hi
  have hsub : {ω | ε ≤ dist (Z (N i ω) ω) a} ⊆ {ω | N i ω < M} ∪ B M := fun ω hω ↦ by
    by_cases hlt : N i ω < M
    · exact Or.inl hlt
    · refine Or.inr ?_
      simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨N i ω, le_of_not_gt hlt, hω⟩
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hi (hBM M le_rfl)).trans_eq (ENNReal.add_halves η))

/-- **Random-time-scale Slutsky Law of Large Numbers (from a.s. LLN)**: if `(n : ℝ)⁻¹ • Y n ω → a`
`P`-a.e., `r * t i → ∞` along `l`, and `(r * t i)⁻¹ * (N i ω : ℝ) → 1` in `P`-measure along `l`,
then `(r * t i)⁻¹ • Y (N i ω) ω → a` in `P`-measure along `l`. -/
theorem tendstoInMeasure_randomTime_div {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Y : ℕ → Ω → E} {N : ι → Ω → ℕ} {t : ι → ℝ} {r : ℝ}
    {a : E} (hY_meas : ∀ n, AEMeasurable (Y n) P)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • Y n ω) atTop (𝓝 a))
    (ht : Tendsto (fun i ↦ r * t i) l atTop)
    (hN : TendstoInMeasure P (fun i ω ↦ (r * t i)⁻¹ * (N i ω : ℝ)) l (fun _ ↦ 1)) :
    TendstoInMeasure P (fun i ω ↦ (r * t i)⁻¹ • Y (N i ω) ω) l (fun _ ↦ a) := by
  have hN_top : ∀ M : ℕ, Tendsto (fun i ↦ P {ω | N i ω < M}) l (𝓝 0) := fun M ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendstoInMeasure_iff_norm.mp hN) (1 / 2) (by norm_num)) (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [ht.eventually_ge_atTop (2 * (M : ℝ)), ht.eventually_gt_atTop 0] with
      i hiM hrt_pos
    refine measure_mono fun ω (hω : N i ω < M) ↦ ?_
    change (1 / 2 : ℝ) ≤ ‖(r * t i)⁻¹ * (N i ω : ℝ) - 1‖
    rw [Real.norm_eq_abs]
    have hlt : (r * t i)⁻¹ * (N i ω : ℝ) ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hrt_pos]
      have hNM : (N i ω : ℝ) ≤ M := Nat.cast_le.mpr hω.le
      linarith
    linarith [neg_le_abs ((r * t i)⁻¹ * (N i ω : ℝ) - 1)]
  have hcomp := tendstoInMeasure_comp_randomIndex_of_tendsto_ae
    (fun n ↦ (hY_meas n).const_smul ((n : ℝ)⁻¹)) hY hN_top
  have hprod := tendstoInMeasure_smul_const hN hcomp
  rw [one_smul, tendstoInMeasure_iff_norm] at hprod
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hsum : Tendsto (fun i ↦ P {ω | N i ω < 1} +
      P {ω | ε ≤ ‖((r * t i)⁻¹ * (N i ω : ℝ)) • ((N i ω : ℝ)⁻¹ • Y (N i ω) ω) - a‖}) l
      (𝓝 0) := by simpa using (hN_top 1).add (hprod ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ bot_le) (.of_forall fun i ↦ ?_)
  refine (measure_mono (s := {ω | ε ≤ ‖(r * t i)⁻¹ • Y (N i ω) ω - a‖}) fun ω hω ↦ ?_).trans
    (measure_union_le _ _)
  by_cases h0 : N i ω < 1
  · exact Or.inl h0
  · refine Or.inr ?_
    have hN_pos : (N i ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (r * t i)⁻¹ • Y (N i ω) ω =
        ((r * t i)⁻¹ * (N i ω : ℝ)) • ((N i ω : ℝ)⁻¹ • Y (N i ω) ω) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hN_pos, mul_one]
    rwa [Set.mem_ofPred_eq, ← heq]

/-- **Random-time-scale Slutsky LLN under Anscombe oscillation**: for `i`-dependent families
`Y : ι → ℕ → Ω → E` with deterministic index `k i` satisfying `(r * t i)⁻¹ * (k i : ℝ) → 1`,
`(r * t i)⁻¹ • Y i (k i) ω → a` in `P`-measure, `(r * t i)⁻¹ * (N i ω : ℝ) → 1` in `P`-measure,
and Anscombe local-oscillation control around `k i`, `(r * t i)⁻¹ • Y i (N i ω) ω → a` in
`P`-measure along `l`. -/
theorem tendstoInMeasure_randomTime_div_of_anscombe {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ι → ℕ → Ω → E} {k : ι → ℕ} {N : ι → Ω → ℕ} {t : ι → ℝ} {r : ℝ} {a : E}
    (hk_pos : ∀ᶠ i in l, 0 < k i)
    (hkr : Tendsto (fun i ↦ (r * t i)⁻¹ * (k i : ℝ)) l (𝓝 1))
    (hY : TendstoInMeasure P (fun i ω ↦ (r * t i)⁻¹ • Y i (k i) ω) l (fun _ ↦ a))
    (hN : TendstoInMeasure P (fun i ω ↦ (r * t i)⁻¹ * (N i ω : ℝ)) l (fun _ ↦ 1))
    (hosc : ∀ ε > 0, ∀ η > 0, ∃ δ > (0 : ℝ), ∀ᶠ i in l,
      P.real {ω | ∃ m : ℕ, |(m : ℝ) - (k i : ℝ)| ≤ δ * (k i : ℝ) ∧
        ε ≤ ‖(r * t i)⁻¹ • (Y i m ω - Y i (k i) ω)‖} ≤ η) :
    TendstoInMeasure P (fun i ω ↦ (r * t i)⁻¹ • Y i (N i ω) ω) l (fun _ ↦ a) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ_pos, hosc_ev⟩ := hosc (ε / 2) (half_pos hε) (η / 3) (by positivity)
  have hN_diff : Tendsto (fun i ↦ P.real {ω | (δ / 4) ≤ |(r * t i)⁻¹ * (N i ω : ℝ) - 1|})
      l (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp hN) (δ / 4) (by positivity)
  have hY_ev := (tendstoInMeasure_iff_measureReal_norm.mp hY) (ε / 2) (half_pos hε)
  filter_upwards [hk_pos,
    hkr.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < min (1 / 2) (δ / 4))),
    hosc_ev, hN_diff.eventually (gt_mem_nhds (by positivity : 0 < η / 3)),
    hY_ev.eventually (gt_mem_nhds (by positivity : 0 < η / 3))] with i hki hkr_i hosc_i hN_i hY_i
  have hkr_dist : |(r * t i)⁻¹ * (k i : ℝ) - 1| < min (1 / 2) (δ / 4) := by
    simpa [Real.dist_eq] using hkr_i
  have hkr_pos : (1 / 2 : ℝ) < (r * t i)⁻¹ * (k i : ℝ) := by
    linarith [(abs_lt.mp (hkr_dist.trans_le (min_le_left _ _))).1]
  have hrt_pos : 0 < r * t i := by
    by_contra hle
    have hnonpos : (r * t i)⁻¹ * (k i : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (not_lt.mp hle)) (Nat.cast_pos.mpr hki).le
    linarith
  have hsub : {ω | ε ≤ ‖(r * t i)⁻¹ • Y i (N i ω) ω - a‖} ⊆
      ({ω | (δ / 4) ≤ |(r * t i)⁻¹ * (N i ω : ℝ) - 1|} ∪
        {ω | ∃ m : ℕ, |(m : ℝ) - (k i : ℝ)| ≤ δ * (k i : ℝ) ∧
          ε / 2 ≤ ‖(r * t i)⁻¹ • (Y i m ω - Y i (k i) ω)‖}) ∪
      {ω | ε / 2 ≤ ‖(r * t i)⁻¹ • Y i (k i) ω - a‖} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω
    by_cases hN_far : (δ / 4) ≤ |(r * t i)⁻¹ * (N i ω : ℝ) - 1|
    · exact Or.inl (Or.inl hN_far)
    · by_cases hY_far : ε / 2 ≤ ‖(r * t i)⁻¹ • Y i (k i) ω - a‖
      · exact Or.inr hY_far
      · refine Or.inl (Or.inr ⟨N i ω, ?_, ?_⟩)
        · have h1 : |(r * t i)⁻¹ * (N i ω : ℝ) - (r * t i)⁻¹ * (k i : ℝ)| ≤ δ / 2 := by
            have h2 := lt_of_not_ge hN_far
            have h3 : |(r * t i)⁻¹ * (k i : ℝ) - 1| < δ / 4 :=
              hkr_dist.trans_le (min_le_right _ _)
            have h4 := abs_sub_le ((r * t i)⁻¹ * (N i ω : ℝ)) 1 ((r * t i)⁻¹ * (k i : ℝ))
            rw [abs_sub_comm 1 _] at h4; linarith
          have hdiv : (r * t i)⁻¹ * |(N i ω : ℝ) - (k i : ℝ)| ≤ δ / 2 := by
            rwa [← abs_of_pos (inv_pos.mpr hrt_pos), ← abs_mul, mul_sub]
          have hmul : |(N i ω : ℝ) - (k i : ℝ)| ≤ (r * t i) * (δ / 2) := by
            have := mul_le_mul_of_nonneg_left hdiv hrt_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hrt_pos.ne', one_mul] at this
          have hrt_k : r * t i ≤ 2 * (k i : ℝ) := by
            have hprod := mul_lt_mul_of_pos_right hkr_pos hrt_pos
            rw [mul_right_comm, inv_mul_cancel₀ hrt_pos.ne', one_mul] at hprod
            linarith
          nlinarith [mul_le_mul_of_nonneg_right hrt_k (by positivity : 0 ≤ δ / 2)]
        · have htri : ‖(r * t i)⁻¹ • Y i (N i ω) ω - a‖ ≤
              ‖(r * t i)⁻¹ • (Y i (N i ω) ω - Y i (k i) ω)‖ +
                ‖(r * t i)⁻¹ • Y i (k i) ω - a‖ := by
            rw [smul_sub]
            simpa only [sub_add_sub_cancel] using
              norm_add_le ((r * t i)⁻¹ • Y i (N i ω) ω - (r * t i)⁻¹ • Y i (k i) ω)
                ((r * t i)⁻¹ • Y i (k i) ω - a)
          linarith [lt_of_not_ge hY_far]
  have hmeas_le : P.real {ω | ε ≤ ‖(r * t i)⁻¹ • Y i (N i ω) ω - a‖} ≤
      P.real {ω | (δ / 4) ≤ |(r * t i)⁻¹ * (N i ω : ℝ) - 1|} +
        P.real {ω | ∃ m : ℕ, |(m : ℝ) - (k i : ℝ)| ≤ δ * (k i : ℝ) ∧
          ε / 2 ≤ ‖(r * t i)⁻¹ • (Y i m ω - Y i (k i) ω)‖} +
        P.real {ω | ε / 2 ≤ ‖(r * t i)⁻¹ • Y i (k i) ω - a‖} := by
    have h1 := measure_mono hsub (μ := P)
    have h2 := measure_union_le (μ := P)
      ({ω | (δ / 4) ≤ |(r * t i)⁻¹ * (N i ω : ℝ) - 1|} ∪
        {ω | ∃ m : ℕ, |(m : ℝ) - (k i : ℝ)| ≤ δ * (k i : ℝ) ∧
          ε / 2 ≤ ‖(r * t i)⁻¹ • (Y i m ω - Y i (k i) ω)‖})
      {ω | ε / 2 ≤ ‖(r * t i)⁻¹ • Y i (k i) ω - a‖}
    have h3 := measure_union_le (μ := P)
      {ω | (δ / 4) ≤ |(r * t i)⁻¹ * (N i ω : ℝ) - 1|}
      {ω | ∃ m : ℕ, |(m : ℝ) - (k i : ℝ)| ≤ δ * (k i : ℝ) ∧
        ε / 2 ≤ ‖(r * t i)⁻¹ • (Y i m ω - Y i (k i) ω)‖}
    have hm1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩,
        measure_ne_top P _⟩)
      (h1.trans (h2.trans (add_le_add h3 le_rfl)))
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      (measure_ne_top P _), ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hm1
    simpa only [measureReal_def] using hm1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **Homogenization drift transfer**: if `(r * t i)⁻¹ • (X i ω - Y i ω) → 0` and
`(r * t i)⁻¹ • Y i ω → a` in `P`-measure (`r ≠ 0`), then `(t i)⁻¹ • X i ω → r • a` in
`P`-measure. -/
theorem tendstoInMeasure_homogenized_of_randomTime {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {l : Filter ι} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : ι → Ω → E} {t : ι → ℝ} {r : ℝ} {a : E} (hr : r ≠ 0)
    (hclose : TendstoInMeasure P (fun i ω ↦ (r * t i)⁻¹ • (X i ω - Y i ω)) l 0)
    (hY : TendstoInMeasure P (fun i ω ↦ (r * t i)⁻¹ • Y i ω) l (fun _ ↦ a)) :
    TendstoInMeasure P (fun i ω ↦ (t i)⁻¹ • X i ω) l (fun _ ↦ r • a) := by
  rw [tendstoInMeasure_iff_norm] at hclose hY ⊢
  intro ε hε
  have hε2 : 0 < ε / (2 * |r|) := by positivity
  have hsum : Tendsto (fun i ↦ P {ω | ε / (2 * |r|) ≤ ‖(r * t i)⁻¹ • (X i ω - Y i ω) - 0‖} +
      P {ω | ε / (2 * |r|) ≤ ‖(r * t i)⁻¹ • Y i ω - a‖}) l (𝓝 0) := by
    simpa using (hclose (ε / (2 * |r|)) hε2).add (hY (ε / (2 * |r|)) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ bot_le) (.of_forall fun i ↦ ?_)
  refine (measure_mono (s := {ω | ε ≤ ‖(t i)⁻¹ • X i ω - r • a‖}) fun ω hω ↦ ?_).trans
    (measure_union_le _ _)
  rw [Set.mem_ofPred_eq] at hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, sub_zero] at hnot
  have hrew : (t i)⁻¹ • X i ω - r • a =
      r • (((r * t i)⁻¹ • (X i ω - Y i ω)) + ((r * t i)⁻¹ • Y i ω - a)) := by
    simp only [smul_add, smul_sub, smul_smul, mul_inv_rev]
    rw [show r * ((t i)⁻¹ * r⁻¹) = (t i)⁻¹ by field_simp [hr]]
    abel
  have hnorm : ‖(t i)⁻¹ • X i ω - r • a‖ ≤
      |r| * (‖(r * t i)⁻¹ • (X i ω - Y i ω)‖ + ‖(r * t i)⁻¹ • Y i ω - a‖) := by
    rw [hrew, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg r)
  have hlt : |r| * (‖(r * t i)⁻¹ • (X i ω - Y i ω)‖ + ‖(r * t i)⁻¹ • Y i ω - a‖) <
      |r| * (ε / (2 * |r|) + ε / (2 * |r|)) :=
    mul_lt_mul_of_pos_left (add_lt_add hnot.1 hnot.2) (abs_pos.mpr hr)
  have heq : |r| * (ε / (2 * |r|) + ε / (2 * |r|)) = ε := by
    field_simp [abs_ne_zero.mpr hr]; ring
  linarith

private lemma isLindebergArray_periodicCycle_aux {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ} {m : ℕ → ℕ}
    {μ s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hs : ∀ n, 0 < s n)
    (hident : ∀ n, ∀ j < m n, IdentDistrib (Y n j) (Y n 0) (P n) (P n))
    (hint : ∀ n, Integrable (fun ω ↦ |Y n 0 ω - μ n| ^ (2 + δ)) (P n))
    (hlyap : Tendsto (fun n ↦ (m n : ℝ) * s n ^ (2 + δ) *
      ∫ ω, |Y n 0 ω - μ n| ^ (2 + δ) ∂P n) atTop (𝓝 0)) :
    IsLindebergArray (fun n j ω ↦ s n * (Y n j ω - μ n)) m P := by
  have hid_pow : ∀ n, ∀ j < m n, IdentDistrib (fun ω ↦ |Y n j ω - μ n| ^ (2 + δ))
      (fun ω ↦ |Y n 0 ω - μ n| ^ (2 + δ)) (P n) (P n) := fun n j hj ↦
    (hident n j hj).comp (u := fun y : ℝ ↦ |y - μ n| ^ (2 + δ))
      ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by linarith)).measurable
  have hpow_eq : ∀ n j, (fun ω ↦ |s n * (Y n j ω - μ n)| ^ (2 + δ)) =
      fun ω ↦ s n ^ (2 + δ) * |Y n j ω - μ n| ^ (2 + δ) := fun n j ↦ funext fun _ ↦ by
    rw [abs_mul, abs_of_pos (hs n), Real.mul_rpow (hs n).le (abs_nonneg _)]
  refine isLindebergArray_of_lyapunov hδ
    (fun n j hj ↦ (((hident n j hj).aemeasurable_fst.aestronglyMeasurable).sub
      aestronglyMeasurable_const).const_mul _)
    (fun n j hj ↦ by rw [hpow_eq]; exact ((hid_pow n j hj).integrable_iff.mpr (hint n)).const_mul _)
    ?_
  refine hlyap.congr fun n ↦ ?_; symm
  have hterm : ∀ j ∈ Finset.range (m n),
      ∫ ω, |s n * (Y n j ω - μ n)| ^ (2 + δ) ∂P n =
        s n ^ (2 + δ) * ∫ ω, |Y n 0 ω - μ n| ^ (2 + δ) ∂P n := fun j hj ↦ by
    rw [hpow_eq, integral_const_mul, (hid_pow n j (Finset.mem_range.mp hj)).integral_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma tendsto_rpow_neg_half_mul_const {m : ℕ → ℕ} {δ C : ℝ}
    (hm_top : Tendsto m atTop atTop) (hδ : 0 < δ) :
    Tendsto (fun n ↦ (m n : ℝ) ^ (-δ / 2) * C) atTop (𝓝 0) := by
  have hm_rpow : Tendsto (fun n ↦ (m n : ℝ) ^ (-δ / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hm_top)
  simpa using hm_rpow.mul_const C

/-- **Periodic cycle Lindeberg condition from uniform `(2 + δ)`-moment and variance bounds**: if
cycle counts `m n → ∞` (`1 ≤ m n`), cycle increments `Y n j` (`j < m n`) are identically
distributed with mean `μ n`, variance `v n ≥ v₀ > 0`, and uniformly bounded `(2 + δ)`-th central
moment `≤ M₃` (`δ > 0`), then the standardized cycle increments satisfy `IsLindebergArray`. -/
theorem isLindebergArray_periodicCycle_of_moment_bdd {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ} {m : ℕ → ℕ}
    {μ v : ℕ → ℝ} {δ v₀ M₃ : ℝ} (hm : ∀ n, 1 ≤ m n) (hm_top : Tendsto m atTop atTop)
    (hδ : 0 < δ) (hv₀ : 0 < v₀)
    (hident : ∀ n, ∀ j < m n, IdentDistrib (Y n j) (Y n 0) (P n) (P n))
    (hv_ge : ∀ n, v₀ ≤ v n)
    (hint : ∀ n, Integrable (fun ω ↦ |Y n 0 ω - μ n| ^ (2 + δ)) (P n))
    (hM₃_bdd : ∀ n, ∫ ω, |Y n 0 ω - μ n| ^ (2 + δ) ∂P n ≤ M₃) :
    IsLindebergArray (fun n j ω ↦ (√((m n : ℝ) * v n))⁻¹ * (Y n j ω - μ n)) m P := by
  have hv_pos : ∀ n, 0 < v n := fun n ↦ hv₀.trans_le (hv_ge n)
  have hm_pos : ∀ n, (0 : ℝ) < m n := fun n ↦ Nat.cast_pos.mpr (hm n)
  refine isLindebergArray_periodicCycle_aux hδ
    (fun n ↦ inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (hm_pos n) (hv_pos n)))) hident hint ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_rpow_neg_half_mul_const hm_top hδ (C := v₀ ^ (-(2 + δ) / 2) * M₃))
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    fun n ↦ ?_
  have hs_rpow : ((√((m n : ℝ) * v n))⁻¹) ^ (2 + δ) =
      (m n : ℝ) ^ (-(2 + δ) / 2) * v n ^ (-(2 + δ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos (hm_pos n) (hv_pos n)).le,
      ← Real.rpow_mul (mul_pos (hm_pos n) (hv_pos n)).le,
      show (-(1 / 2 : ℝ)) * (2 + δ) = -(2 + δ) / 2 by ring,
      Real.mul_rpow (hm_pos n).le (hv_pos n).le]
  have hcoef : (m n : ℝ) * ((√((m n : ℝ) * v n))⁻¹) ^ (2 + δ) =
      (m n : ℝ) ^ (-δ / 2) * v n ^ (-(2 + δ) / 2) := by
    rw [hs_rpow, ← mul_assoc]; congr 1
    calc
      (m n : ℝ) * (m n : ℝ) ^ (-(2 + δ) / 2)
          = (m n : ℝ) ^ (1 : ℝ) * (m n : ℝ) ^ (-(2 + δ) / 2) := by rw [Real.rpow_one]
      _ = (m n : ℝ) ^ (-δ / 2) := by rw [← Real.rpow_add (hm_pos n)]; congr 1; ring
  rw [hcoef, mul_assoc]
  have hv_rpow : v n ^ (-(2 + δ) / 2) ≤ v₀ ^ (-(2 + δ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hv₀ (hv_ge n) (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hv_rpow (hM₃_bdd n)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hv₀.le _))
    (Real.rpow_nonneg (hm_pos n).le _)

/-- **Periodic cycle Lyapunov central limit theorem**: if `m n → ∞` (`1 ≤ m n`), row increments
`Y n j` (`j < m n`) are mutually independent and identically distributed with mean `μ n`, variance
`v n ≥ v₀ > 0`, and uniformly bounded `(2 + δ)`-th central moment `≤ M₃` (`δ > 0`), then
`(√((m n : ℝ) * v n))⁻¹ * ∑ j ∈ Finset.range (m n), (Y n j ω - μ n)` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_periodicCycle_of_moment_bdd {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    {Y : (n : ℕ) → ℕ → Ω n → ℝ} {m : ℕ → ℕ} {μ v : ℕ → ℝ} {δ v₀ M₃ : ℝ}
    (hm : ∀ n, 1 ≤ m n) (hm_top : Tendsto m atTop atTop) (hδ : 0 < δ)
    (hv₀ : 0 < v₀)
    (hindep : ∀ n, iIndepFun ((Finset.range (m n)).restrict (Y n)) (P n))
    (hident : ∀ n, ∀ j < m n, IdentDistrib (Y n j) (Y n 0) (P n) (P n))
    (hμ : ∀ n, ∫ ω, Y n 0 ω ∂P n = μ n)
    (hv : ∀ n, ∫ ω, (Y n 0 ω - μ n) ^ 2 ∂P n = v n) (hv_ge : ∀ n, v₀ ≤ v n)
    (hint : ∀ n, Integrable (fun ω ↦ |Y n 0 ω - μ n| ^ (2 + δ)) (P n))
    (hM₃_bdd : ∀ n, ∫ ω, |Y n 0 ω - μ n| ^ (2 + δ) ∂P n ≤ M₃)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (√((m n : ℝ) * v n))⁻¹ * ∑ j ∈ Finset.range (m n), (Y n j ω - μ n))
      atTop Z P P' := by
  have hv_pos : ∀ n, 0 < v n := fun n ↦ hv₀.trans_le (hv_ge n)
  have hm_pos : ∀ n, (0 : ℝ) < m n := fun n ↦ Nat.cast_pos.mpr (hm n)
  have hlyap : Tendsto (fun n ↦ (m n : ℝ) ^ (-δ / 2) * v n ^ (-(2 + δ) / 2) *
      ∫ ω, |Y n 0 ω - μ n| ^ (2 + δ) ∂P n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_rpow_neg_half_mul_const hm_top hδ (C := v₀ ^ (-(2 + δ) / 2) * M₃))
      (fun n ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hm_pos n).le _)
        (Real.rpow_nonneg (hv_pos n).le _))
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      fun n ↦ ?_
    rw [mul_assoc]
    have hv_rpow : v n ^ (-(2 + δ) / 2) ≤ v₀ ^ (-(2 + δ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hv₀ (hv_ge n) (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hv_rpow (hM₃_bdd n)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hv₀.le _))
      (Real.rpow_nonneg (hm_pos n).le _)
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov hm hδ hindep hident hμ hv hv_pos
    hint hlyap hZ

/-- **Periodic cycle central limit theorem with convergent cycle variance**: if `m n → ∞`
(`1 ≤ m n`), row increments `Y n j` (`j < m n`) are independent identically distributed with mean
`μ n`, variance `v n → v_lim`, and uniformly bounded `(2 + δ)`-th central moment `≤ M₃` (`δ > 0`),
then `(√(m n : ℝ))⁻¹ * ∑ j ∈ Finset.range (m n), (Y n j ω - μ n)` converges in distribution to
`gaussianReal 0 v_lim`. -/
theorem tendstoInDistribution_periodicCycle_of_tendsto_var {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    {Y : (n : ℕ) → ℕ → Ω n → ℝ} {m : ℕ → ℕ} {μ v : ℕ → ℝ} {δ M₃ : ℝ} {v_lim : ℝ≥0}
    (hm : ∀ n, 1 ≤ m n) (hm_top : Tendsto m atTop atTop) (hδ : 0 < δ)
    (hv_lim : Tendsto v atTop (𝓝 (v_lim : ℝ)))
    (hindep : ∀ n, iIndepFun ((Finset.range (m n)).restrict (Y n)) (P n))
    (hident : ∀ n, ∀ j < m n, IdentDistrib (Y n j) (Y n 0) (P n) (P n))
    (hμ : ∀ n, ∫ ω, Y n 0 ω ∂P n = μ n)
    (hv : ∀ n, ∫ ω, (Y n 0 ω - μ n) ^ 2 ∂P n = v n)
    (hint : ∀ n, Integrable (fun ω ↦ |Y n 0 ω - μ n| ^ (2 + δ)) (P n))
    (hM₃_bdd : ∀ n, ∫ ω, |Y n 0 ω - μ n| ^ (2 + δ) ∂P n ≤ M₃)
    (hZ : HasLaw Z (gaussianReal 0 v_lim) P') :
    TendstoInDistribution
      (fun n ω ↦ (√(m n : ℝ))⁻¹ * ∑ j ∈ Finset.range (m n), (Y n j ω - μ n))
      atTop Z P P' := by
  let s : ℕ → ℝ := fun n ↦ (√(m n : ℝ))⁻¹
  let X : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ s n * (Y n j ω - μ n)
  have hm_pos : ∀ n, (0 : ℝ) < m n := fun n ↦ Nat.cast_pos.mpr (hm n)
  have hs_pos : ∀ n, 0 < s n := fun n ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hm_pos n))
  have hlyap : Tendsto (fun n ↦ (m n : ℝ) * s n ^ (2 + δ) *
      ∫ ω, |Y n 0 ω - μ n| ^ (2 + δ) ∂P n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_rpow_neg_half_mul_const hm_top hδ (C := M₃))
      (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hs_pos n).le _))
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      fun n ↦ ?_
    have hs_rpow : s n ^ (2 + δ) = (m n : ℝ) ^ (-(2 + δ) / 2) := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hm_pos n).le, ← Real.rpow_mul (hm_pos n).le]
      congr 1; ring
    have hcoef : (m n : ℝ) * s n ^ (2 + δ) = (m n : ℝ) ^ (-δ / 2) := by
      rw [hs_rpow]
      calc
        (m n : ℝ) * (m n : ℝ) ^ (-(2 + δ) / 2)
            = (m n : ℝ) ^ (1 : ℝ) * (m n : ℝ) ^ (-(2 + δ) / 2) := by rw [Real.rpow_one]
        _ = (m n : ℝ) ^ (-δ / 2) := by rw [← Real.rpow_add (hm_pos n)]; congr 1; ring
    rw [hcoef]
    exact mul_le_mul_of_nonneg_left (hM₃_bdd n) (Real.rpow_nonneg (hm_pos n).le _)
  have hLind := isLindebergArray_periodicCycle_aux hδ hs_pos hident hint hlyap
  have hmean : ∀ n, ∀ j < m n, ∫ ω, X n j ω ∂P n = 0 := fun n j hj ↦ by
    have hX_int : Integrable (X n j) (P n) := (hLind.memLp n hj).integrable one_le_two
    have hsub_int : Integrable (fun ω ↦ Y n j ω - μ n) (P n) := by
      simpa [X, (hs_pos n).ne'] using hX_int.const_mul (s n)⁻¹
    have hYj_int : Integrable (Y n j) (P n) :=
      (hsub_int.add (integrable_const (μ n))).congr (.of_forall fun _ ↦ sub_add_cancel _ _)
    dsimp only [X]
    rw [integral_const_mul, integral_sub hYj_int (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, (hident n j hj).integral_eq, hμ n, sub_self, mul_zero]
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 (v_lim : ℝ)) := by
    refine hv_lim.congr fun n ↦ ?_; symm
    have hterm : ∀ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂P n = (m n : ℝ)⁻¹ * v n :=
      fun j hj ↦ by
        have hid_sq : IdentDistrib (fun ω ↦ (Y n j ω - μ n) ^ 2)
            (fun ω ↦ (Y n 0 ω - μ n) ^ 2) (P n) (P n) :=
          (hident n j (Finset.mem_range.mp hj)).comp (u := fun y : ℝ ↦ (y - μ n) ^ 2) (by fun_prop)
        have hrew : (fun ω ↦ X n j ω ^ 2) = fun ω ↦ s n ^ 2 * (Y n j ω - μ n) ^ 2 :=
          funext fun _ ↦ by dsimp only [X]; ring
        rw [hrew, integral_const_mul, hid_sq.integral_eq, hv n]
        dsimp only [s]; rw [inv_pow, Real.sq_sqrt (hm_pos n).le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (hm_pos n).ne', one_mul]
  have hsum_eq : (fun n ω ↦ s n * ∑ j ∈ Finset.range (m n), (Y n j ω - μ n)) =
      fun n ω ↦ ∑ j ∈ Finset.range (m n), X n j ω := funext₂ fun _ _ ↦ Finset.mul_sum _ _ _
  rw [show (fun n ω ↦ (√(m n : ℝ))⁻¹ * ∑ j ∈ Finset.range (m n), (Y n j ω - μ n)) =
      fun n ω ↦ ∑ j ∈ Finset.range (m n), X n j ω from hsum_eq]
  exact hLind.tendstoInDistribution_sum
    (fun n ↦ (hindep n).comp (fun j y ↦ s n * (y - μ n)) (fun _ ↦ by fun_prop))
    hmean hvar hZ

end ScalingBridge

/-! ### 5. Concrete `[Nontrivial]` Witnesses and `p = 0` Sharpness Counterexample -/

section Witnesses

/-- Fair-coin geometric probability measure on `ℕ` assigning mass `(1 / 2) ^ (n + 1)` to
`n + 1`. -/
@[expose]
noncomputable def geomCoinMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac (n + 1)

/-- Definitional unfolding of `geomCoinMeasure`. -/
theorem geomCoinMeasure_def :
    geomCoinMeasure =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac (n + 1) :=
  rfl

/-- Evaluation of `geomCoinMeasure` on a subset `s : Set ℕ`. -/
@[simp, grind =]
theorem geomCoinMeasure_apply (s : Set ℕ) :
    geomCoinMeasure s =
      ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * s.indicator 1 (n + 1) := by
  rw [geomCoinMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]

instance instIsProbabilityMeasureGeomCoinMeasure : IsProbabilityMeasure geomCoinMeasure := by
  refine ⟨?_⟩
  rw [geomCoinMeasure_apply]
  have hsum : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    simpa [pow_succ', mul_one_div] using hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have hrew : (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
        (Set.univ : Set ℕ).indicator 1 (n + 1)) =
      fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := funext fun n ↦ by simp
  rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-- Heavy-tailed probability measure on `ℕ` assigning mass `((n + 1) * (n + 2))⁻¹` to `n + 1`. -/
@[expose]
noncomputable def heavyTailNatMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ • Measure.dirac (n + 1)

/-- Definitional unfolding of `heavyTailNatMeasure`. -/
theorem heavyTailNatMeasure_def :
    heavyTailNatMeasure =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ • Measure.dirac (n + 1) :=
  rfl

/-- Evaluation of `heavyTailNatMeasure` on a subset `s : Set ℕ`. -/
@[simp, grind =]
theorem heavyTailNatMeasure_apply (s : Set ℕ) :
    heavyTailNatMeasure s =
      ∑' n : ℕ,
        ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ * s.indicator 1 (n + 1) := by
  rw [heavyTailNatMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]

private lemma hasSum_inv_succ_mul_add_two :
    HasSum (fun n : ℕ ↦ (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) 1).mpr ?_
  have htele : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ = 1 - ((N : ℝ) + 1)⁻¹ := fun N ↦ by
    have hsplit : ∀ n : ℕ, (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ =
        ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    simp_rw [hsplit]
    have hs := Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) N
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, inv_one, add_assoc,
      one_add_one_eq_two] using hs
  simp_rw [htele]
  simpa [one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

instance instIsProbabilityMeasureHeavyTailNatMeasure :
    IsProbabilityMeasure heavyTailNatMeasure := by
  refine ⟨?_⟩
  rw [heavyTailNatMeasure_apply]
  have hrew : (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ *
        (Set.univ : Set ℕ).indicator 1 (n + 1)) =
      fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := funext fun n ↦ by simp
  rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    hasSum_inv_succ_mul_add_two.summable, hasSum_inv_succ_mul_add_two.tsum_eq, ENNReal.ofReal_one]

/-- **Concrete `[Nontrivial]` geometric renewal witness on `ℕ`**: exhibits `geomCoinMeasure` on
`ℕ`, verifying `ProbabilityTheory.excursionSeries_ratio_bounds`, exact geometric tail
`geomCoinMeasure.real {n | k < n} = (1 - 1 / 2) ^ k`, second-moment cycle bound `≤ 8` via
`ProbabilityTheory.integral_cycleSum_sq_le`, and `ProbabilityTheory.one_sub_rpow_le_mul`. -/
theorem exists_metastableRenewal_witness :
    Nontrivial ℕ ∧
      (1 / 4 : ℝ) / (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) / (1 / 2 : ℝ) ∧
      (∀ k : ℕ, geomCoinMeasure.real {n : ℕ | k < n} = (1 - (1 / 2 : ℝ)) ^ k) ∧
      Integrable (fun n : ℕ ↦ (∑ _k ∈ Finset.range n, (1 : ℝ)) ^ 2) geomCoinMeasure ∧
      ∫ n : ℕ, (∑ _k ∈ Finset.range n, (1 : ℝ)) ^ 2 ∂geomCoinMeasure ≤ 8 ∧
      (1 - (1 - (1 / 2 : ℝ)) ^ 2 ≤ ((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
  have hex : (1 / 4 : ℝ) / (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
    refine excursionSeries_ratio_bounds (by norm_num) (le_refl _) (by norm_num) ?_ ?_
    · rw [tsum_mul_one_sub_eq_div (by norm_num) (by norm_num)]; norm_num
    · rw [tsum_mul_one_sub_eq_div (by norm_num) (by norm_num)]; norm_num
  have htail : ∀ k : ℕ, geomCoinMeasure.real {n : ℕ | k < n} = (1 - (1 / 2 : ℝ)) ^ k := by
    intro k
    rw [measureReal_def, geomCoinMeasure_apply]
    have hrew : (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
          ({m : ℕ | k < m}).indicator 1 (n + 1)) =
        ({n : ℕ | k ≤ n}).indicator (fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) := by
      ext n
      by_cases hkn : k ≤ n
      · have hmem : n + 1 ∈ {m : ℕ | k < m} := Nat.lt_succ_of_le hkn
        simp [hkn, hmem]
      · have hnot : n + 1 ∉ {m : ℕ | k < m} := fun h ↦ hkn (Nat.lt_succ_iff.mp h)
        simp [hkn, hnot]
    let e : ℕ ≃ {n : ℕ // k ≤ n} := ⟨fun m ↦ ⟨m + k, Nat.le_add_left k m⟩,
      fun n ↦ n.1 - k, fun m ↦ Nat.add_sub_cancel m k,
      fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.sub_add_cancel hn)⟩
    have htsub : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) *
          ({m : ℕ | k < m}).indicator 1 (n + 1) =
        ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k + 1)) := by
      rw [hrew]
      change ∑' n : ℕ, ({n : ℕ | k ≤ n}.indicator
          (fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)))) n =
        ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k + 1))
      rw [← tsum_subtype {n : ℕ | k ≤ n} (fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)))]
      exact (e.tsum_eq fun n : {n : ℕ // k ≤ n} ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n.1 + 1))).symm
    have hsum_k : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + k + 1)) ((1 - (1 / 2 : ℝ)) ^ k) := by
      have hg : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) 1 := by
        simpa [pow_succ', mul_one_div] using hasSum_geometric_two.mul_left (1 / 2 : ℝ)
      convert hg.mul_left ((1 / 2 : ℝ) ^ k) using 1
      · ext m; ring
      · norm_num
    rw [htsub, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_k.summable,
      hsum_k.tsum_eq, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hint, hle⟩ := integral_cycleSum_sq_le (P := geomCoinMeasure) (Δ := fun _ _ ↦ (1 : ℝ))
    (N := id) (M := 1) (p := 1 / 2) (by norm_num) (by norm_num) (fun _ ↦ aemeasurable_const)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) aemeasurable_id
    (fun k ↦ (htail k).le)
  exact ⟨inferInstance, hex.1, hex.2, htail, hint, hle.trans (by norm_num),
    one_sub_rpow_le_mul (by norm_num) 2⟩

/-- **Sharpness counterexample for `p = 0`**: on `[Nontrivial ℕ]` with `heavyTailNatMeasure`,
the `p = 0` tail condition `P.real {n | k < n} ≤ (1 - 0) ^ k` and `0 ≤ Δ k n ≤ 1`
(`Δ = 1`, `N = id`) both hold, yet `(∑ k ∈ Finset.range n, Δ k n) ^ 2` is not integrable. -/
theorem exists_cycleSum_unbounded_secondMoment_of_zero_escape :
    Nontrivial ℕ ∧
      (∀ k : ℕ, heavyTailNatMeasure.real {n : ℕ | k < n} ≤ (1 - (0 : ℝ)) ^ k) ∧
      ¬ Integrable (fun n : ℕ ↦ (∑ _k ∈ Finset.range n, (1 : ℝ)) ^ 2) heavyTailNatMeasure := by
  refine ⟨inferInstance, fun k ↦ by simp [measureReal_le_one], fun hint ↦ ?_⟩
  have hfin : ∫⁻ n : ℕ, ‖(∑ _k ∈ Finset.range n, (1 : ℝ)) ^ 2‖ₑ ∂heavyTailNatMeasure < ⊤ :=
    hint.hasFiniteIntegral
  have hsum_top : (∑' n : ℕ, (1 / 2 : ℝ≥0∞)) ≤
      ∫⁻ n : ℕ, ‖(∑ _k ∈ Finset.range n, (1 : ℝ)) ^ 2‖ₑ ∂heavyTailNatMeasure := by
    rw [heavyTailNatMeasure, lintegral_sum_measure]
    refine tsum_le_tsum fun n ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      hhalf]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [mul_inv, mul_comm (((n : ℝ) + 1)⁻¹), mul_assoc ((n : ℝ) + 2)⁻¹, sq,
      ← mul_assoc ((n : ℝ) + 1)⁻¹, inv_mul_cancel₀ h1.ne', one_mul, ← div_eq_inv_mul,
      le_div_iff₀ h2]
    linarith
  have htop : (∑' _ : ℕ, (1 / 2 : ℝ≥0∞)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  exact (hsum_top.trans_lt hfin).ne htop

end Witnesses

end ProbabilityTheory
