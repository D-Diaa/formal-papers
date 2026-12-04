module

public import PaperLib.Probability.SuperBrownianMotion.CumulantComparison
public import PaperLib.Probability.SuperBrownianMotion.QuadraticBarrier

/-!
# Nonlinear Feynman–Kac Formula, Strong Markov Exit Bounds, and Iscoe's Quadratic Barrier

This module links `ProbabilityTheory.cumulantSolution` with linear stopped Feynman–Kac
representations (`ProbabilityTheory.linearStoppedFeynmanKac`) and radial quadratic blow-up
barriers:

1. **Unstopped nonlinear Feynman–Kac formula
   (`cumulantSolution_eq_linearStoppedFeynmanKac_const`)**: with secant potential
   $k(r, y) := \mathrm{branchingMechanismSecant}\;\beta\;\alpha\;n\;(v(r, y))$,
   $$v(t, x) = \mathbb{E}_x\!\left[g(\omega_t)\,e^{-\int_0^t k(t - r, \omega_r)\,\mathrm{d}r}
     + \int_0^t \varphi(\omega_s)\,
       e^{-\int_0^s k(t - r, \omega_r)\,\mathrm{d}r}\,\mathrm{d}s\right].$$
2. **Stopped nonlinear Feynman–Kac formula
   (`cumulantSolution_eq_linearStoppedFeynmanKac_clampedStopTime`)**: under strong Markov
   disintegration at `clampedStopTime t τ`,
   $v(t, x) = \mathrm{linearStoppedFeynmanKac}\;P\;k\;(\lambda \_ y \mapsto \varphi(y))\;v\;t\;
     (\mathrm{clampedStopTime}\;t\;\tau)\;x$.
3. **Exterior-source stopped exit bounds (`cumulantSolution_binary_zero_le_stopped_exit`,
   `cumulantSolution_binary_zero_le_exp_mul_stopped_exit`)**: for any branching Lévy measure $n$,
   $g = 0$, $\beta \in \mathbb{R}$, $\alpha \ge 0$, and $\varphi(\omega_s) = 0$ for all
   $s < \sigma(\omega) := \mathrm{clampedStopTime}\;t\;\tau(\omega)$ $P_x$-almost surely,
   $$v_{\beta,\alpha,n;0,\varphi}(t, x) \le \int_{\{\tau \le t\}} e^{\beta\,\sigma(\omega)}\,
     v_{\beta,\alpha,n;0,\varphi}(t, \omega(\sigma(\omega)))\,\mathrm{d}P_x(\omega),$$
   and when $\beta \ge 0$ this is bounded by
   $e^{\beta t}\int_{\{\tau \le t\}}
     v_{\beta,\alpha,n;0,\varphi}(t, \omega(\sigma(\omega)))\,\mathrm{d}P_x(\omega)$.
4. **Iscoe's stationary quadratic barrier upper bound
   (`cumulantSolution_le_radial_quadratic_barrier`)**: on $\mathbb{R}^d$ under
   `euclideanWienerPathLaw d`, if $\beta \ge 0$, $\alpha > 0$, $R > 0$, and $\varphi$ vanishes
   on $B(x_0, R)$, then for all $t \ge 0$,
   $$v_{\beta,\alpha,0;0,\varphi}(t, x_0) \le \frac{2(d + 6)}{\alpha R^2} + \frac{\beta}{\alpha}.$$
-/

public section

open MeasureTheory Set Filter Laplacian ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section NonlinearFeynmanKac

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma cumulantSolution_secant_mild_data
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ) (T : ℝ≥0) :
    let v := cumulantSolution P β α n g φ
    let k : ℝ≥0 → S → ℝ := fun r y ↦ branchingMechanismSecant β α n (v r y)
    Measurable (Function.uncurry k) ∧
      Measurable (Function.uncurry (fun (_ : ℝ≥0) (y : S) ↦ φ y)) ∧
      Measurable (Function.uncurry v) ∧
      (∃ Mc Mf Mv : ℝ,
        (∀ s ≤ T, ∀ y, |k s y| ≤ Mc) ∧
        (∀ s ≤ T, ∀ y, |φ y| ≤ Mf) ∧
        (∀ s ≤ T, ∀ y, |v s y| ≤ Mv)) ∧
      (∀ t ≤ T, ∀ x, v t x = (∫ ω, v 0 (ω t) ∂P x) +
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, (φ (ω (Real.toNNReal s)) -
          k (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
            v (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) := by
  let v := cumulantSolution P β α n g φ
  let k : ℝ≥0 → S → ℝ := fun r y ↦ branchingMechanismSecant β α n (v r y)
  have hv := isMildCumulantSolution_cumulantSolution hP β hα hn hMg hMφ
    hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd
  obtain ⟨M, hM, hv_M⟩ := hv.bdd_on_Iic T
  let Mc : ℝ := |β| + α * M + max (M / 2) 1 * ∫ y in Ioi (0 : ℝ), min (y ^ 2) y ∂n
  refine ⟨(measurable_branchingMechanismSecant β α hn).comp hv.measurable,
    hφ_meas.comp measurable_snd, hv.measurable,
    ⟨Mc, Mφ, M, fun s hs y ↦ ?_, fun _ _ y ↦ ?_, fun s hs y ↦ ?_⟩,
    fun t ht x ↦ ?_⟩
  · exact abs_branchingMechanismSecant_le_of_mem_Icc β hα hn ⟨hv.nonneg s y, hv_M s hs y⟩
  · exact abs_le.mpr ⟨by linarith [hφ_nonneg y], hφ_bdd y⟩
  · exact abs_le.mpr ⟨by linarith [hv.nonneg s y], hv_M s hs y⟩
  · have hφ_abs : ∀ y, |φ y| ≤ Mφ := fun y ↦ abs_le.mpr ⟨by linarith [hφ_nonneg y], hφ_bdd y⟩
    have hv0 : (∫ ω, v 0 (ω t) ∂P x) = ∫ ω, g (ω t) ∂P x :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ hv.zero_apply hP (ω t))
    have hfix := hv.fixed_eq t x
    rw [cumulantDuhamelOp_eq_add_sub hP β α hn g hφ_meas hφ_abs hM hv.measurable
      (fun r hr y ↦ ⟨hv.nonneg r y, hv_M r hr y⟩) ht x] at hfix
    rw [hv0, hfix]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hsec := mul_branchingMechanismSecant_of_nonneg β α n
      (hv.nonneg (t - Real.toNNReal s) (ω (Real.toNNReal s)))
    dsimp only [v, k] at hsec ⊢
    rw [mul_comm (branchingMechanismSecant _ _ _ _), ← hsec]

/-- **Unstopped Nonlinear Feynman–Kac Formula**: the cumulant solution $v = v_{g,\varphi}$
satisfies the linear Feynman–Kac identity with state-dependent secant potential
$k(r, y) = \psi(v(r, y)) / v(r, y)$. -/
theorem cumulantSolution_eq_linearStoppedFeynmanKac_const
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g φ t x =
      linearStoppedFeynmanKac P
        (fun r y ↦ branchingMechanismSecant β α n (cumulantSolution P β α n g φ r y))
        (fun _ y ↦ φ y) (cumulantSolution P β α n g φ) t (fun _ ↦ t) x := by
  obtain ⟨hk_m, hf_m, hv_m, ⟨Mc, Mf, Mv, hk_b, hf_b, hv_b⟩, hmild⟩ :=
    cumulantSolution_secant_mild_data hP β hα hn hMg hMφ
      hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd t
  exact eq_linearStoppedFeynmanKac_const_of_mild hP hk_m hf_m hv_m hk_b hf_b hv_b hmild le_rfl x

/-- **Stopped Nonlinear Feynman–Kac Formula**: at any clamped horizon time `clampedStopTime t τ`
where `P` has the strong Markov disintegration property `HasStrongMarkovAt`, the cumulant
solution $v = v_{g,\varphi}$ satisfies the stopped Feynman–Kac representation. -/
theorem cumulantSolution_eq_linearStoppedFeynmanKac_clampedStopTime
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (t : ℝ≥0) {τ : C(ℝ≥0, S) → ℝ≥0∞}
    (hSM : HasStrongMarkovAt P (clampedStopTime t τ)) (x : S) :
    cumulantSolution P β α n g φ t x =
      linearStoppedFeynmanKac P
        (fun r y ↦ branchingMechanismSecant β α n (cumulantSolution P β α n g φ r y))
        (fun _ y ↦ φ y) (cumulantSolution P β α n g φ) t (clampedStopTime t τ) x := by
  obtain ⟨hk_m, hf_m, hv_m, ⟨Mc, Mf, Mv, hk_b, hf_b, hv_b⟩, hmild⟩ :=
    cumulantSolution_secant_mild_data hP β hα hn hMg hMφ
      hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd t
  exact eq_linearStoppedFeynmanKac_clampedStopTime_of_mild hP hk_m hf_m hv_m hk_b hf_b hv_b
    hmild le_rfl hSM x

end NonlinearFeynmanKac

/-! ### Exterior-source stopped exit bounds -/

section BinaryStoppedExit

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Exterior-Source Stopped Exit Bound**: for any branching Lévy measure $n$, $g = 0$,
$\beta \in \mathbb{R}$, $\alpha \ge 0$, and $\varphi(\omega_s) = 0$ for all
$s < \sigma(\omega) := \mathrm{clampedStopTime}\;t\;\tau(\omega)$ $P_x$-almost surely,
$$v_{\beta,\alpha,n;0,\varphi}(t, x) \le \int_{\{\tau \le t\}} e^{\beta\,\sigma(\omega)}\,
  v_{\beta,\alpha,n;0,\varphi}(t, \omega(\sigma(\omega)))\,\mathrm{d}P_x(\omega).$$ -/
theorem cumulantSolution_binary_zero_le_stopped_exit
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {φ : S → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_meas : Measurable φ) (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (t : ℝ≥0) {τ : C(ℝ≥0, S) → ℝ≥0∞} (hτ_meas : Measurable τ)
    (hSM : HasStrongMarkovAt P (clampedStopTime t τ)) (x : S)
    (hφ_zero : ∀ᵐ ω ∂P x, ∀ s < clampedStopTime t τ ω, φ (ω s) = 0) :
    cumulantSolution P β α n 0 φ t x ≤
      ∫ ω in {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)},
        Real.exp (β * (clampedStopTime t τ ω : ℝ)) *
          cumulantSolution P β α n 0 φ t (ω (clampedStopTime t τ ω)) ∂P x := by
  have := hP.isProbabilityMeasure x
  let σ := clampedStopTime t τ
  let v := cumulantSolution P β α n 0 φ
  let k : ℝ≥0 → S → ℝ := fun r y ↦ branchingMechanismSecant β α n (v r y)
  have hv := isMildCumulantSolution_cumulantSolution hP β hα hn
    le_rfl hMφ measurable_const hφ_meas (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd
  obtain ⟨hk_m, hf_m, hv_m, ⟨Mc, Mf, Mv, hk_b, hf_b, hv_b⟩, _⟩ :=
    cumulantSolution_secant_mild_data hP β hα hn le_rfl hMφ
      measurable_const hφ_meas (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd t
  have hfk := cumulantSolution_eq_linearStoppedFeynmanKac_clampedStopTime hP β hα
    hn le_rfl hMφ measurable_const hφ_meas
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd t hSM x
  change cumulantSolution P β α n (fun _ ↦ 0) φ t x ≤ _
  rw [hfk, linearStoppedFeynmanKac_apply]
  have hint_lhs := integrable_linearStoppedFeynmanKac_payoff P hk_m hf_m hv_m hk_b hf_b hv_b
    le_rfl hSM.measurable (clampedStopTime_le t τ) x
  let E : Set C(ℝ≥0, S) := {ω | τ ω ≤ (t : ℝ≥0∞)}
  have hE_meas : MeasurableSet E := measurableSet_le hτ_meas measurable_const
  let U : C(ℝ≥0, S) → ℝ := fun ω ↦
    Real.exp (β * (σ ω : ℝ)) * v t (ω (σ ω))
  have hU_meas : Measurable U :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp hSM.measurable))).mul
      (hv_m.comp (measurable_const.prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp
          (hSM.measurable.prodMk measurable_id))))
  have hU_bdd : ∀ ω, |U ω| ≤ Real.exp (|β| * (t : ℝ)) * Mv := fun ω ↦ by
    dsimp only [U]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (β * (σ ω : ℝ)) ≤ Real.exp (|β| * (t : ℝ)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self β) (NNReal.coe_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (clampedStopTime_le t τ ω))
          (abs_nonneg β)))
    exact mul_le_mul hexp (hv_b t le_rfl (ω (σ ω))) (abs_nonneg _) (Real.exp_nonneg _)
  have hU_int : Integrable (E.indicator U) (P x) :=
    ((integrable_const (Real.exp (|β| * (t : ℝ)) * Mv)).mono'
      (hU_meas.indicator hE_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        simp only [Set.indicator_apply]
        split_ifs
        · exact hU_bdd ω
        · simp only [abs_zero]
          exact (abs_nonneg (U ω)).trans (hU_bdd ω)))
  rw [← integral_indicator hE_meas]
  refine integral_mono_ae hint_lhs hU_int ?_
  filter_upwards [hφ_zero] with ω hω_zero
  have hsrc_zero : (∫ s in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
      φ (ω (Real.toNNReal s)) *
        Real.exp (-∫ r in (0 : ℝ)..s, branchingMechanismSecant β α n
          (cumulantSolution P β α n (fun _ ↦ 0) φ (t - Real.toNNReal r)
            (ω (Real.toNNReal r))))) = 0 := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg (clampedStopTime t τ ω)),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_lt : Real.toNNReal s < clampedStopTime t τ ω :=
      (Real.toNNReal_lt_iff_lt_coe hs.1.le).mpr hs.2
    rw [hω_zero (Real.toNNReal s) hs_lt, zero_mul]
  dsimp only [σ, v, k, E, U]
  rw [hsrc_zero, add_zero]
  by_cases hτ : τ ω ≤ (t : ℝ≥0∞)
  · rw [Set.indicator_of_mem hτ]
    have hpot_ge : -(β * (clampedStopTime t τ ω : ℝ)) ≤
        ∫ r in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
          branchingMechanismSecant β α n
            (cumulantSolution P β α n 0 φ (t - Real.toNNReal r) (ω (Real.toNNReal r))) := by
      have hconst : (∫ _ in (0 : ℝ)..(clampedStopTime t τ ω : ℝ), (-β)) =
          -(β * (clampedStopTime t τ ω : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      rw [← hconst]
      have hmeas_k : Measurable (fun r : ℝ ↦ branchingMechanismSecant β α n
          (cumulantSolution P β α n 0 φ (t - Real.toNNReal r) (ω (Real.toNNReal r)))) :=
        (measurable_branchingMechanismSecant β α hn).comp
          (hv_m.comp ((measurable_const.sub (ENNReal.measurable_toNNReal.comp
            ENNReal.measurable_ofReal)).prodMk
            ((continuous_eval.comp continuous_swap).measurable.comp
              ((ENNReal.measurable_toNNReal.comp ENNReal.measurable_ofReal).prodMk
                measurable_const))))
      have hint_k : IntervalIntegrable (fun r : ℝ ↦ branchingMechanismSecant β α n
          (cumulantSolution P β α n 0 φ (t - Real.toNNReal r) (ω (Real.toNNReal r)))) volume 0
          (clampedStopTime t τ ω : ℝ) :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg _) |>.mpr
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Mc)).mono'
            hmeas_k.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
              rw [Real.norm_eq_abs]; exact hk_b (t - Real.toNNReal r) tsub_le_self _))
      refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
        (intervalIntegrable_const (c := -β)) hint_k
        fun r _ ↦ neg_le_branchingMechanismSecant β hα hn _
    have hexp_le : Real.exp (-∫ r in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
          branchingMechanismSecant β α n
            (cumulantSolution P β α n 0 φ (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ≤
        Real.exp (β * (clampedStopTime t τ ω : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hv_mono := cumulantSolution_mono_time_of_zero_left hP β hα hn
      hMφ hφ_meas hφ_nonneg hφ_bdd (tsub_le_self : t - clampedStopTime t τ ω ≤ t)
      (ω (clampedStopTime t τ ω))
    calc cumulantSolution P β α n 0 φ (t - clampedStopTime t τ ω) (ω (clampedStopTime t τ ω)) *
          Real.exp (-∫ r in (0 : ℝ)..(clampedStopTime t τ ω : ℝ),
            branchingMechanismSecant β α n
              (cumulantSolution P β α n 0 φ (t - Real.toNNReal r) (ω (Real.toNNReal r))))
        ≤ cumulantSolution P β α n 0 φ t (ω (clampedStopTime t τ ω)) *
            Real.exp (β * (clampedStopTime t τ ω : ℝ)) :=
          mul_le_mul hv_mono hexp_le (Real.exp_nonneg _) (hv.nonneg t _)
      _ = Real.exp (β * (clampedStopTime t τ ω : ℝ)) *
            cumulantSolution P β α n 0 φ t (ω (clampedStopTime t τ ω)) := mul_comm _ _
  · rw [Set.indicator_of_notMem hτ]
    have hmin : min (t : ℝ≥0∞) (τ ω) = (t : ℝ≥0∞) := min_eq_left (not_le.mp hτ).le
    have hσt : clampedStopTime t τ ω = t := by
      rw [clampedStopTime_apply, hmin, ENNReal.toNNReal_coe]
    rw [hσt, tsub_self]
    have hv0 : cumulantSolution P β α n (fun _ ↦ 0) φ 0 (ω t) = 0 := hv.zero_apply hP (ω t)
    rw [hv0, zero_mul]

/-- **Exponential-prefactor corollary** of `cumulantSolution_binary_zero_le_stopped_exit` when
$\beta \ge 0$:
$$v_{\beta,\alpha,n;0,\varphi}(t, x) \le e^{\beta t}\int_{\{\tau \le t\}}
  v_{\beta,\alpha,n;0,\varphi}(t, \omega(\sigma(\omega)))\,\mathrm{d}P_x(\omega).$$ -/
theorem cumulantSolution_binary_zero_le_exp_mul_stopped_exit
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {φ : S → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_meas : Measurable φ) (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (t : ℝ≥0) {τ : C(ℝ≥0, S) → ℝ≥0∞} (hτ_meas : Measurable τ)
    (hSM : HasStrongMarkovAt P (clampedStopTime t τ)) (x : S)
    (hφ_zero : ∀ᵐ ω ∂P x, ∀ s < clampedStopTime t τ ω, φ (ω s) = 0) :
    cumulantSolution P β α n 0 φ t x ≤
      Real.exp (β * (t : ℝ)) *
        ∫ ω in {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)},
          cumulantSolution P β α n 0 φ t (ω (clampedStopTime t τ ω)) ∂P x := by
  have := hP.isProbabilityMeasure x
  let σ := clampedStopTime t τ
  let v := cumulantSolution P β α n 0 φ
  have hv := isMildCumulantSolution_cumulantSolution hP β hα hn
    le_rfl hMφ measurable_const hφ_meas (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd
  obtain ⟨Mv, hMv, hv_b⟩ := hv.bdd_on_Iic t
  have hE_meas : MeasurableSet {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)} :=
    measurableSet_le hτ_meas measurable_const
  have hv_eval_m : Measurable (fun ω : C(ℝ≥0, S) ↦ v t (ω (σ ω))) :=
    hv.measurable.comp (measurable_const.prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp
        (hSM.measurable.prodMk measurable_id)))
  have hv_eval_int : IntegrableOn (fun ω : C(ℝ≥0, S) ↦ v t (ω (σ ω)))
      {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)} (P x) :=
    ((integrable_const Mv).mono' hv_eval_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hv0 : 0 ≤ v t (ω (σ ω)) := hv.nonneg _ _
        rw [Real.norm_of_nonneg hv0]; exact hv_b t le_rfl _)).integrableOn
  have hexp_int : IntegrableOn
      (fun ω : C(ℝ≥0, S) ↦ Real.exp (β * (σ ω : ℝ)) * v t (ω (σ ω)))
      {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)} (P x) :=
    (hv_eval_int.const_mul (Real.exp (β * (t : ℝ)))).mono'
      (((Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp hSM.measurable))).mul
        hv_eval_m).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        have hv0 : 0 ≤ v t (ω (σ ω)) := hv.nonneg _ _
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hv0)]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (NNReal.coe_le_coe.mpr (clampedStopTime_le t τ ω)) hβ)) hv0)
  calc v t x
      ≤ ∫ ω in {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)},
          Real.exp (β * (σ ω : ℝ)) * v t (ω (σ ω)) ∂P x :=
        cumulantSolution_binary_zero_le_stopped_exit hP β hα hn hMφ hφ_meas hφ_nonneg hφ_bdd
          t hτ_meas hSM x hφ_zero
    _ ≤ ∫ ω in {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)},
          Real.exp (β * (t : ℝ)) * v t (ω (σ ω)) ∂P x :=
        setIntegral_mono_on hexp_int (hv_eval_int.const_mul _) hE_meas fun ω _ ↦
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (NNReal.coe_le_coe.mpr (clampedStopTime_le t τ ω)) hβ))
            (hv.nonneg t _)
    _ = Real.exp (β * (t : ℝ)) *
          ∫ ω in {ω : C(ℝ≥0, S) | τ ω ≤ (t : ℝ≥0∞)}, v t (ω (σ ω)) ∂P x :=
        integral_const_mul _ _

end BinaryStoppedExit

example :
    let n : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 2)
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := (Metric.ball x₀ 1)ᶜ.indicator (fun _ ↦ (1 : ℝ))
    let τ := pathFirstExitTime (Metric.ball x₀ 1)
    n ≠ 0 ∧ φ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))) ≠ 0 ∧
      cumulantSolution (euclideanWienerPathLaw 1) (-1) 1 n 0 φ 1 x₀ ≤
        ∫ ω in {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) | τ ω ≤ (1 : ℝ≥0∞)},
          Real.exp ((-1 : ℝ) * (clampedStopTime 1 τ ω : ℝ)) *
            cumulantSolution (euclideanWienerPathLaw 1) (-1) 1 n 0 φ 1
              (ω (clampedStopTime 1 τ ω)) ∂euclideanWienerPathLaw 1 x₀ ∧
      cumulantSolution (euclideanWienerPathLaw 1) 1 1 n 0 φ 1 x₀ ≤
        Real.exp ((1 : ℝ) * ((1 : ℝ≥0) : ℝ)) *
          ∫ ω in {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) | τ ω ≤ (1 : ℝ≥0∞)},
            cumulantSolution (euclideanWienerPathLaw 1) 1 1 n 0 φ 1
              (ω (clampedStopTime 1 τ ω)) ∂euclideanWienerPathLaw 1 x₀ := by
  intro n x₀ φ τ
  have hP := isMarkovPathLawFamily_euclideanWienerPathLaw 1
  have hn := isBranchingLevyMeasure_restrict_Ioo 2 zero_lt_two
  have hφ_m : Measurable φ := measurable_const.indicator Metric.isOpen_ball.measurableSet.compl
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hφ_b : ∀ y, φ y ≤ 1 := fun y ↦
    Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  have hτ_m : Measurable τ := measurable_pathFirstExitTime Metric.isOpen_ball
  have hSM := hasStrongMarkovAt_clampedStopTime_pathFirstExitTime_euclideanWienerPathLaw
    1 1 (Metric.isOpen_ball (x := x₀) (ε := (1 : ℝ)))
  have hφ_z : ∀ᵐ ω ∂euclideanWienerPathLaw 1 x₀,
      ∀ s < clampedStopTime 1 τ ω, φ (ω s) = 0 :=
    Eventually.of_forall fun ω s hs ↦ Set.indicator_of_notMem
      (notMem_compl_iff.mpr (mem_of_lt_clampedStopTime_pathFirstExitTime hs)) _
  refine ⟨restrict_Ioo_zero_two_ne_zero, ?_, ?_, ?_⟩
  · have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))‖ = 2 := by
      rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]
      norm_num [Real.norm_eq_abs]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ (Metric.ball x₀ 1)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, hnorm]
      norm_num
    rw [show φ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))) =
      (Metric.ball x₀ 1)ᶜ.indicator (fun _ ↦ (1 : ℝ)) _ from rfl, Set.indicator_of_mem h2]
    exact one_ne_zero
  · exact cumulantSolution_binary_zero_le_stopped_exit
      hP (-1) zero_le_one hn zero_le_one hφ_m hφ_nn hφ_b 1 hτ_m hSM x₀ hφ_z
  · exact cumulantSolution_binary_zero_le_exp_mul_stopped_exit
      hP zero_le_one zero_le_one hn zero_le_one hφ_m hφ_nn hφ_b 1 hτ_m hSM x₀ hφ_z

/-! ### Iscoe's stationary quadratic barrier upper bound on Euclidean space -/

section IscoeRadialBarrier

private lemma intervalIntegrable_pathLaw_eval_bdd
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {G : ℝ≥0 → S → ℝ} (hG_m : Measurable (Function.uncurry G))
    {T : ℝ≥0} {BG : ℝ} (hG_b : ∀ r ≤ T, ∀ y, |G r y| ≤ BG) {s : ℝ≥0} (hs : s ≤ T) (y : S) :
    IntervalIntegrable (fun r : ℝ ↦
      ∫ ω, G (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y) volume 0 (s : ℝ) := by
  have := hP.isProbabilityMeasure y
  have hm_toNN : Measurable Real.toNNReal :=
    ENNReal.measurable_toNNReal.comp ENNReal.measurable_ofReal
  have hm_prod : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦
      G (s - Real.toNNReal p.1) (p.2 (Real.toNNReal p.1))) :=
    hG_m.comp ((measurable_const.sub (hm_toNN.comp measurable_fst)).prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp
        ((hm_toNN.comp measurable_fst).prodMk measurable_snd)))
  have hm_int : Measurable (fun r : ℝ ↦
      ∫ ω, G (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y) :=
    (hm_prod.stronglyMeasurable.integral_prod_right' (ν := P y)).measurable
  exact intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg s) |>.mpr
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := BG)).mono'
      hm_int.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦
        (norm_integral_le_of_norm_le_const (C := BG)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hG_b (s - Real.toNNReal r) (tsub_le_self.trans hs) _))
          |>.trans_eq (by simp)))

/-- **Iscoe's Stationary Radial Quadratic Barrier Bound**: on $\mathbb{R}^d$ under
`euclideanWienerPathLaw d`, for supercritical/critical binary branching ($\beta \ge 0$,
$\alpha > 0$, $n = 0$), initial datum $g = 0$, center $x_0$, radius $R > 0$, and any bounded
measurable non-negative source $\varphi$ vanishing on the open ball $B(x_0, R)$,
$$v_{\beta, \alpha, 0; 0, \varphi}(t, x_0) \le \frac{2(d + 6)}{\alpha R^2} + \frac{\beta}{\alpha}
\qquad \forall t \ge 0.$$ -/
theorem cumulantSolution_le_radial_quadratic_barrier
    (d : ℕ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_meas : Measurable φ) (hφ_nonneg : ∀ y, 0 ≤ φ y) (hφ_bdd : ∀ y, φ y ≤ Mφ)
    (hφ_ball : ∀ y ∈ Metric.ball x₀ R, φ y = 0)
    (t : ℝ≥0) :
    cumulantSolution (euclideanWienerPathLaw d) β α 0 0 φ t x₀ ≤
      2 * ((d : ℝ) + 6) / (α * R ^ 2) + β / α := by
  let P := euclideanWienerPathLaw d
  have hP : IsMarkovPathLawFamily P := isMarkovPathLawFamily_euclideanWienerPathLaw d
  have := hP.isProbabilityMeasure x₀
  let v := cumulantSolution P β α 0 0 φ
  have hv := isMildCumulantSolution_cumulantSolution hP β hα.le isBranchingLevyMeasure_zero
    le_rfl hMφ measurable_const hφ_meas (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd
  let M_target : ℝ := Mφ * (t : ℝ) + β ^ 2 / (4 * α) * (t : ℝ) + 1
  have hM_nn : 0 ≤ M_target := by dsimp only [M_target]; positivity
  have hβ4 : 0 ≤ β ^ 2 / (4 * α) := by positivity
  have hv_le_target : ∀ s ≤ t, ∀ y, v s y ≤ M_target := fun s hs y ↦ by
    have hsq : cumulantSolution P β α 0 (fun _ ↦ 0) φ s y ≤
        Mφ * (s : ℝ) + β ^ 2 / (4 * α) * (s : ℝ) := by
      simpa [zero_add] using cumulantSolution_le_add_sq_div_four_mul hP β hα
        isBranchingLevyMeasure_zero le_rfl hMφ measurable_const hφ_meas
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd s y
    change cumulantSolution P β α 0 (fun _ ↦ 0) φ s y ≤ M_target
    dsimp only [M_target]
    nlinarith [NNReal.coe_le_coe.mpr hs, hβ4]
  obtain ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, W, hW_c2, hW_supp, hW_nn, hW_x₀, hW_bdry, hW_sub, hW_dyn⟩ :=
    exists_radial_quadratic_subsolution d hβ hα x₀ hR M_target
  have hW_cont : Continuous W := hW_c2.continuous
  obtain ⟨MW, hW_norm⟩ := hW_cont.bounded_above_of_compact_support hW_supp
  have hMW_nn : 0 ≤ MW := (norm_nonneg (W x₀)).trans (hW_norm x₀)
  have hW_bdd : ∀ y, W y ≤ MW := fun y ↦ (Real.le_norm_self (W y)).trans (hW_norm y)
  let δ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦ v r y - W y
  let c : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦ -β + α * (v r y + W y)
  let f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦
    φ y - branchingMechanism β α 0 (v r y) - (-(1 / 2 : ℝ) * Δ W y) + c r y * δ r y
  have hΔW_cont : Continuous (Δ W) := (hW_c2.laplacian (m := 0) le_rfl).continuous
  obtain ⟨MΔ, hΔW_norm⟩ := hΔW_cont.bounded_above_of_compact_support hW_supp.laplacian
  have hΔW_bdd : ∀ y, |Δ W y| ≤ MΔ := fun y ↦ Real.norm_eq_abs (Δ W y) ▸ hΔW_norm y
  have hδ_meas : Measurable (Function.uncurry δ) :=
    hv.measurable.sub (hW_cont.measurable.comp measurable_snd)
  have hc_meas : Measurable (Function.uncurry c) :=
    measurable_const.add (measurable_const.mul
      (hv.measurable.add (hW_cont.measurable.comp measurable_snd)))
  have hf_meas : Measurable (Function.uncurry f) :=
    (((hφ_meas.comp measurable_snd).sub
      ((measurable_branchingMechanism β α isBranchingLevyMeasure_zero).comp hv.measurable)).sub
      (measurable_const.mul (hΔW_cont.measurable.comp measurable_snd))).add
      (hc_meas.mul hδ_meas)
  let Mc : ℝ := |β| + α * (M_target + MW)
  let Mδ : ℝ := M_target + MW
  let Mf : ℝ := Mφ + (β * M_target + α * M_target ^ 2) + (1 / 2 : ℝ) * MΔ + Mc * Mδ
  have hc_bdd : ∀ s ≤ t, ∀ y, |c s y| ≤ Mc := fun s hs y ↦ by
    have hv_s := hv_le_target s hs y
    have hv0 : 0 ≤ v s y := hv.nonneg s y
    have hW0 := hW_nn y
    have hWy := hW_bdd y
    dsimp only [c, Mc]
    exact (abs_add_le _ _).trans (add_le_add (abs_neg β).le (by
      rw [abs_mul, abs_of_pos hα, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hα.le))
  have hδ_bdd : ∀ s ≤ t, ∀ y, |δ s y| ≤ Mδ := fun s hs y ↦ by
    have hv0 : 0 ≤ v s y := hv.nonneg s y
    have hv_s := hv_le_target s hs y
    have hW0 := hW_nn y
    have hWy := hW_bdd y
    dsimp only [δ, Mδ]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hf_bdd : ∀ s ≤ t, ∀ y, |f s y| ≤ Mf := fun s hs y ↦ by
    have hv_s := hv_le_target s hs y
    have hv0 : 0 ≤ v s y := hv.nonneg s y
    have hsq_le : v s y ^ 2 ≤ M_target ^ 2 := pow_le_pow_left₀ hv0 hv_s 2
    have hψ_eq : branchingMechanism β α 0 (v s y) = -β * v s y + α * (v s y) ^ 2 := by
      rw [branchingMechanism_of_nonneg β α 0 hv0, Measure.restrict_zero, integral_zero_measure,
        add_zero]
    have hψ_abs : |branchingMechanism β α 0 (v s y)| ≤ β * M_target + α * M_target ^ 2 := by
      rw [hψ_eq, abs_le]
      exact ⟨by nlinarith [sq_nonneg (v s y)], by nlinarith [sq_nonneg (v s y)]⟩
    have hMΔ_nn : 0 ≤ MΔ := (norm_nonneg (Δ W x₀)).trans (hΔW_norm x₀)
    have hMc_nn : 0 ≤ Mc := by dsimp only [Mc]; positivity
    have hMδ_nn : 0 ≤ Mδ := by dsimp only [Mδ]; positivity
    dsimp only [f, Mf]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add
        (abs_le.mpr ⟨by linarith [hφ_nonneg y], hφ_bdd y⟩) hψ_abs))
      (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left (hΔW_bdd y) (by norm_num)))) ?_)
    rw [abs_mul]
    exact mul_le_mul (hc_bdd s hs y) (hδ_bdd s hs y) (abs_nonneg _) hMc_nn
  have hδ_mild : ∀ s ≤ t, ∀ y, δ s y = (∫ ω, δ 0 (ω s) ∂P y) +
      ∫ r in (0 : ℝ)..(s : ℝ), ∫ ω, (f (s - Real.toNNReal r) (ω (Real.toNNReal r)) -
        c (s - Real.toNNReal r) (ω (Real.toNNReal r)) *
          δ (s - Real.toNNReal r) (ω (Real.toNNReal r))) ∂P y := by
    intro s hs y
    have := hP.isProbabilityMeasure y
    have h0_eq : (∫ ω, δ 0 (ω s) ∂P y) = -∫ ω, W (ω s) ∂P y := by
      have hpt : (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ δ 0 (ω s)) = fun ω ↦ -W (ω s) := by
        ext ω
        change cumulantSolution P β α 0 (fun _ ↦ 0) φ 0 (ω s) - W (ω s) = -W (ω s)
        rw [hv.zero_apply hP (ω s), zero_sub]
      rw [hpt, integral_neg]
    let G₁ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun r z ↦ φ z - branchingMechanism β α 0 (v r z)
    let G₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun _ z ↦ -(1 / 2 : ℝ) * Δ W z
    have hG₁_m : Measurable (Function.uncurry G₁) :=
      (hφ_meas.comp measurable_snd).sub
        ((measurable_branchingMechanism β α isBranchingLevyMeasure_zero).comp hv.measurable)
    have hG₂_m : Measurable (Function.uncurry G₂) :=
      measurable_const.mul (hΔW_cont.measurable.comp measurable_snd)
    have hG₁_b : ∀ r ≤ t, ∀ z, |G₁ r z| ≤ Mφ + (β * M_target + α * M_target ^ 2) := fun r hr z ↦ by
      have hv0 : 0 ≤ v r z := hv.nonneg r z; have hvs := hv_le_target r hr z
      have hsq_le : v r z ^ 2 ≤ M_target ^ 2 := pow_le_pow_left₀ hv0 hvs 2
      have hψ_eq : branchingMechanism β α 0 (v r z) = -β * v r z + α * (v r z) ^ 2 := by
        rw [branchingMechanism_of_nonneg β α 0 hv0, Measure.restrict_zero, integral_zero_measure,
          add_zero]
      refine (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨by linarith [hφ_nonneg z], hφ_bdd z⟩) ?_)
      rw [hψ_eq, abs_le]
      exact ⟨by nlinarith [sq_nonneg (v r z)], by nlinarith [sq_nonneg (v r z)]⟩
    have hG₂_b : ∀ r ≤ t, ∀ z, |G₂ r z| ≤ (1 / 2 : ℝ) * MΔ := fun _ _ z ↦ by
      dsimp only [G₂]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hΔW_bdd z) (by norm_num)
    have hi₁ := intervalIntegrable_pathLaw_eval_bdd hP hG₁_m hG₁_b hs y
    have hi₂ := intervalIntegrable_pathLaw_eval_bdd hP hG₂_m hG₂_b hs y
    have hφ_abs : ∀ z, |φ z| ≤ Mφ := fun z ↦ abs_le.mpr ⟨by linarith [hφ_nonneg z], hφ_bdd z⟩
    have hv_eq : v s y = ∫ r in (0 : ℝ)..(s : ℝ),
        ∫ ω, G₁ (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y := by
      have hfix := hv.fixed_eq s y
      rw [cumulantDuhamelOp_eq_add_sub hP β α isBranchingLevyMeasure_zero
        (fun _ ↦ 0) hφ_meas hφ_abs (by positivity : (0 : ℝ) ≤ M_target) hv.measurable
        (fun r hr z ↦ ⟨hv.nonneg r z, hv_le_target r hr z⟩) hs y] at hfix
      simp only [integral_zero, zero_add] at hfix
      exact hfix
    have hW_eq : W y = (∫ ω, W (ω s) ∂P y) + ∫ r in (0 : ℝ)..(s : ℝ),
        ∫ ω, G₂ (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y := hW_dyn s y
    rw [h0_eq, show δ s y = v s y - W y from rfl, hv_eq, hW_eq,
      show (∫ r in (0 : ℝ)..(s : ℝ), ∫ ω, G₁ (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y) -
        ((∫ ω, W (ω s) ∂P y) + ∫ r in (0 : ℝ)..(s : ℝ),
          ∫ ω, G₂ (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y) =
        (-∫ ω, W (ω s) ∂P y) +
          ((∫ r in (0 : ℝ)..(s : ℝ), ∫ ω, G₁ (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y) -
           ∫ r in (0 : ℝ)..(s : ℝ), ∫ ω, G₂ (s - Real.toNNReal r) (ω (Real.toNNReal r)) ∂P y) by
        ring, ← intervalIntegral.integral_sub hi₁ hi₂]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
    have hω₁ : Integrable (fun ω ↦ G₁ (s - Real.toNNReal r) (ω (Real.toNNReal r))) (P y) :=
      (integrable_const _).mono'
        ((hG₁_m.comp (measurable_prodMk_left (m := inferInstance))).comp
          (ContinuousMap.measurable_eval _)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hG₁_b _ (tsub_le_self.trans hs) _)
    have hω₂ : Integrable (fun ω ↦ G₂ (s - Real.toNNReal r) (ω (Real.toNNReal r))) (P y) :=
      (integrable_const _).mono'
        ((hG₂_m.comp (measurable_prodMk_left (x := s - Real.toNNReal r))).comp
          (ContinuousMap.measurable_eval _)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hG₂_b _ le_rfl _)
    rw [← integral_sub hω₁ hω₂]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [G₁, G₂, f]; ring
  let τ := pathFirstExitTime (Metric.ball x₀ r₁)
  let σ := clampedStopTime t τ
  have hSM : HasStrongMarkovAt P σ :=
    hasStrongMarkovAt_clampedStopTime_pathFirstExitTime_euclideanWienerPathLaw
      d t Metric.isOpen_ball
  have hfk := eq_linearStoppedFeynmanKac_clampedStopTime_of_mild hP hc_meas hf_meas hδ_meas
    hc_bdd hf_bdd hδ_bdd hδ_mild le_rfl hSM x₀
  have hδ_le_zero : δ t x₀ ≤ 0 := by
    rw [hfk, linearStoppedFeynmanKac_apply]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hP.ae_eval_zero_eq x₀] with ω hω0
    change _ ≤ (0 : ℝ)
    have hx₀_ball : ω 0 ∈ Metric.ball x₀ r₁ := by
      rw [hω0]; exact Metric.mem_ball_self hr₁_pos
    have hsrc_le : (∫ s in (0 : ℝ)..(σ ω : ℝ),
        f (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          Real.exp (-∫ r in (0 : ℝ)..s, c (t - Real.toNNReal r) (ω (Real.toNNReal r)))) ≤ 0 := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg (σ ω)),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
      have hs_lt : Real.toNNReal s < σ ω :=
        (Real.toNNReal_lt_iff_lt_coe hs.1.le).mpr hs.2
      have hmem_r₁ : ω (Real.toNNReal s) ∈ Metric.ball x₀ r₁ :=
        mem_of_lt_clampedStopTime_pathFirstExitTime hs_lt
      have hmem_R : ω (Real.toNNReal s) ∈ Metric.ball x₀ R :=
        Metric.ball_subset_ball hr₁_lt.le hmem_r₁
      have hf_nonpos : f (t - Real.toNNReal s) (ω (Real.toNNReal s)) ≤ 0 := by
        have hv0 : 0 ≤ v (t - Real.toNNReal s) (ω (Real.toNNReal s)) := hv.nonneg _ _
        have hψ_eq : branchingMechanism β α 0
            (v (t - Real.toNNReal s) (ω (Real.toNNReal s))) =
            -β * v (t - Real.toNNReal s) (ω (Real.toNNReal s)) +
              α * (v (t - Real.toNNReal s) (ω (Real.toNNReal s))) ^ 2 := by
          rw [branchingMechanism_of_nonneg β α 0 hv0, Measure.restrict_zero, integral_zero_measure,
            add_zero]
        have hsub := hW_sub (ω (Real.toNNReal s)) hmem_r₁
        have hφ0 := hφ_ball (ω (Real.toNNReal s)) hmem_R
        dsimp only [f, c, δ]
        rw [hφ0, hψ_eq]
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hf_nonpos (Real.exp_nonneg _)
    have hterm_le : δ (t - σ ω) (ω (σ ω)) *
        Real.exp (-∫ r in (0 : ℝ)..(σ ω : ℝ),
          c (t - Real.toNNReal r) (ω (Real.toNNReal r))) ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_nonneg _)
      by_cases hτ : τ ω ≤ (t : ℝ≥0∞)
      · have hfr := mem_frontier_of_pathFirstExitTime_le_coe Metric.isOpen_ball hx₀_ball hτ
        have hW_ge : M_target ≤ W (ω (σ ω)) := hW_bdry (ω (σ ω)) hfr
        have hv_le : v (t - σ ω) (ω (σ ω)) ≤ M_target :=
          hv_le_target (t - σ ω) tsub_le_self (ω (σ ω))
        dsimp only [δ]; linarith
      · have hmin : min (t : ℝ≥0∞) (τ ω) = (t : ℝ≥0∞) := min_eq_left (not_le.mp hτ).le
        have hσt : σ ω = t := by
          dsimp only [σ]; rw [clampedStopTime_apply, hmin, ENNReal.toNNReal_coe]
        rw [hσt, tsub_self]
        change cumulantSolution P β α 0 (fun _ ↦ 0) φ 0 (ω t) - W (ω t) ≤ 0
        rw [hv.zero_apply hP (ω t)]; linarith [hW_nn (ω t)]
    dsimp only [σ] at hsrc_le hterm_le ⊢
    linarith
  dsimp only [δ, v] at hδ_le_zero
  linarith [hW_x₀]

end IscoeRadialBarrier

end PaperLib.ProbabilityTheory
