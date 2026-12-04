module

public import PaperLib.Probability.SuperBrownianMotion.CumulantEquation

/-!
# Comparison, Semigroup Time-Shift, and Branching-Mechanism Bounds for Cumulant Equations

This module develops structural properties of `ProbabilityTheory.cumulantSolution` on a Borel
space `S` equipped with a Markov continuous-path law family `P`:

1. **Semigroup / Markov time-shift identity (`cumulantSolution_add_time`)**:
   $$v_{g,\varphi}(t + s, x) = v_{v_{g,\varphi}(t, \cdot),\,\varphi}(s, x).$$
2. **Time monotonicity under zero initial data (`cumulantSolution_mono_time_of_zero_left`)**:
   $t_1 \le t_2 \implies v_{0,\varphi}(t_1, x) \le v_{0,\varphi}(t_2, x)$.
3. **Branching-mechanism comparison (`cumulantSolution_le_of_branchingMechanism_le`)** and
   **zero-jump-measure domination (`cumulantSolution_le_zero_measure`)**:
   $v_{\beta,\alpha,n}(t, x) \le v_{\beta,\alpha,0}(t, x)$.
4. **Exact linear specialization (`cumulantSolution_linear_zero_source`)** and **first-moment
   upper bound (`cumulantSolution_zero_source_le_exp_mul_integral`)**:
   $v_{\beta,\alpha,n; g, 0}(t, x) \le e^{\beta t}\,\mathbb{E}_x[g(X_t)]$.
5. **Quadratic upper domination of branching mechanisms
   (`exists_quadratic_bound_branchingMechanism`)**: for every $\eta > 0$, there exists $A > 0$
   such that $\psi_{\beta,\alpha,n}(u) \le \psi_{\beta-\eta, A, 0}(u)$ for all $u \ge 0$,
   yielding the lower comparison bound
   $v_{\beta-\eta, A, 0; g, 0}(t, x) \le v_{\beta,\alpha,n; g, 0}(t, x)$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section TimeShiftAndMonotonicity

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma measurable_real_toNNReal' : Measurable Real.toNNReal :=
  ENNReal.measurable_toNNReal.comp ENNReal.measurable_ofReal

private lemma intervalIntegrable_pathLaw_timeEval {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {F : ℝ≥0 → S → ℝ} (hF_m : Measurable (Function.uncurry F))
    {T : ℝ≥0} {BF : ℝ} (hF_b : ∀ r ≤ T, ∀ y, |F r y| ≤ BF) (z : S) :
    IntervalIntegrable (fun σ : ℝ ↦
      ∫ ω, F (T - Real.toNNReal σ) (ω (Real.toNNReal σ)) ∂P z) volume 0 (T : ℝ) := by
  have hm_prod : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦
      F (T - Real.toNNReal p.1) (p.2 (Real.toNNReal p.1))) :=
    hF_m.comp ((measurable_const.sub (measurable_real_toNNReal'.comp measurable_fst)).prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_real_toNNReal'.comp measurable_fst).prodMk measurable_snd)))
  have := hP.isProbabilityMeasure z
  have hm_int : Measurable (fun σ : ℝ ↦
      ∫ ω, F (T - Real.toNNReal σ) (ω (Real.toNNReal σ)) ∂P z) :=
    (hm_prod.stronglyMeasurable.integral_prod_right' (ν := P z)).measurable
  have hint_on : IntegrableOn (fun σ : ℝ ↦
      ∫ ω, F (T - Real.toNNReal σ) (ω (Real.toNNReal σ)) ∂P z) (Ioc (0 : ℝ) (T : ℝ)) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := BF)).mono'
      hm_int.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun σ _ ↦ ?_
    exact (norm_integral_le_of_norm_le_const (C := BF)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hF_b (T - Real.toNNReal σ) tsub_le_self _)).trans_eq
      (by simp)
  exact intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T) |>.mpr hint_on

/-- **Semigroup / Markov time-shift property** of `ProbabilityTheory.cumulantSolution`:
evolving the cumulant mild equation for time $t + s$ from $(g, \varphi)$ coincides with evolving
for time $s$ from $(v_{g,\varphi}(t, \cdot), \varphi)$. -/
theorem cumulantSolution_add_time
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (t s : ℝ≥0) (x : S) :
    cumulantSolution P β α n g φ (t + s) x =
      cumulantSolution P β α n (cumulantSolution P β α n g φ t) φ s x := by
  let ψ := branchingMechanism β α n
  have hψ_m : Measurable ψ := measurable_branchingMechanism β α hn
  let v := cumulantSolution P β α n g φ
  have hv := isMildCumulantSolution_cumulantSolution hP β hα hn hMg hMφ
    hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd
  have hg_abs : ∀ z, |g z| ≤ Mg := fun z ↦ abs_le.mpr ⟨by linarith [hg_nonneg z], hg_bdd z⟩
  have hφ_abs : ∀ z, |φ z| ≤ Mφ := fun z ↦ abs_le.mpr ⟨by linarith [hφ_nonneg z], hφ_bdd z⟩
  have hshift : ∀ r₁ r₂ : ℝ≥0, ∀ y : S,
      v (r₁ + r₂) y = cumulantSolution P β α n (v r₁) φ r₂ y := by
    intro r₁ r₂ y
    let w : ℝ≥0 → S → ℝ := fun τ z ↦ v (r₁ + τ) z
    have hw_m : Measurable (Function.uncurry w) :=
      hv.measurable.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
    have hw_fix : ∀ τ : ℝ≥0, ∀ z : S,
        w τ z = cumulantDuhamelOp P ψ (v r₁) φ w τ z := by
      intro τ z
      let Ttot : ℝ≥0 := r₁ + τ
      let M : ℝ := (Mg + Mφ * (Ttot : ℝ)) * Real.exp (max β 0 * (Ttot : ℝ))
      have hM : 0 ≤ M := by positivity
      have hv_mem : ∀ u ≤ Ttot, ∀ z', v u z' ∈ Icc 0 M := fun u hu z' ↦ by
        refine ⟨hv.nonneg u z', (cumulantSolution_le_exp_mul hP β hα hn hMg hMφ
          hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd u z').trans ?_⟩
        exact mul_le_mul (by nlinarith [NNReal.coe_le_coe.mpr hu])
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (le_max_right β 0)))
          (Real.exp_nonneg _) (by positivity)
      let L : ℝ := |β| + 2 * |α| * M + max M 1 * ∫ y in Ioi (0 : ℝ), min (y ^ 2) y ∂n
      have hL_nn : 0 ≤ L := by
        have hint_nn : 0 ≤ ∫ y in Ioi (0 : ℝ), min (y ^ 2) y ∂n :=
          setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ le_min (sq_nonneg y) hy.le
        positivity
      let F : ℝ≥0 → S → ℝ := fun u z' ↦ φ z' - ψ (v u z')
      have hF_m : Measurable (Function.uncurry F) :=
        (hφ_meas.comp measurable_snd).sub (hψ_m.comp hv.measurable)
      let BF : ℝ := Mφ + L * M
      have hF_b : ∀ u ≤ Ttot, ∀ z', |F u z'| ≤ BF := fun u hu z' ↦ by
        have hψ0 := abs_branchingMechanism_sub_le_of_mem_Icc β α hn
          (hv_mem u hu z') ⟨le_rfl, hM⟩
        rw [branchingMechanism_zero, sub_zero, sub_zero, abs_of_nonneg (hv_mem u hu z').1] at hψ0
        exact (abs_sub _ _).trans (add_le_add (hφ_abs z')
          (hψ0.trans (mul_le_mul_of_nonneg_left (hv_mem u hu z').2 hL_nn)))
      let q : ℝ → ℝ := fun σ ↦
        ∫ ω, F (Ttot - Real.toNNReal σ) (ω (Real.toNNReal σ)) ∂P z
      have hi_q : IntervalIntegrable q volume 0 (Ttot : ℝ) :=
        intervalIntegrable_pathLaw_timeEval hP hF_m hF_b z
      have hτ_le : (τ : ℝ) ≤ (Ttot : ℝ) := NNReal.coe_le_coe.mpr le_add_self
      have hi_q1 : IntervalIntegrable q volume 0 (τ : ℝ) :=
        hi_q.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le (NNReal.coe_nonneg Ttot)]; exact ⟨NNReal.coe_nonneg τ, hτ_le⟩))
      have hi_q2 : IntervalIntegrable q volume (τ : ℝ) (Ttot : ℝ) :=
        hi_q.mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le (NNReal.coe_nonneg Ttot)]; exact ⟨NNReal.coe_nonneg τ, hτ_le⟩))
      have hsplit : (∫ σ in (0 : ℝ)..(Ttot : ℝ), q σ) =
          (∫ σ in (0 : ℝ)..(τ : ℝ), q σ) + (∫ σ in (τ : ℝ)..(Ttot : ℝ), q σ) :=
        (intervalIntegral.integral_add_adjacent_intervals hi_q1 hi_q2).symm
      have htail := integral_cumulantDuhamelOp_eval hP β α hn hg_meas hφ_meas hg_abs hφ_abs
        hM hv.measurable hv_mem τ (le_add_right le_rfl : r₁ ≤ Ttot) z
      have htail_v : (∫ ω, cumulantDuhamelOp P ψ g φ v r₁ (ω τ) ∂P z) =
          ∫ ω, v r₁ (ω τ) ∂P z :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ (hv.fixed_eq r₁ (ω τ)).symm)
      have hv_tot : w τ z =
          (∫ ω, g (ω Ttot) ∂P z) + ∫ σ in (0 : ℝ)..(Ttot : ℝ), q σ := by
        dsimp only [v, w, Ttot, q, F, ψ]
        rw [hv.fixed_eq (r₁ + τ) z]
        exact cumulantDuhamelOp_eq_add_sub hP β α hn g hφ_meas hφ_abs hM hv.measurable hv_mem
          le_rfl z
      have hhead : (∫ σ in (0 : ℝ)..(τ : ℝ), q σ) =
          ∫ σ in (0 : ℝ)..(τ : ℝ), ∫ ω, (φ (ω (Real.toNNReal σ)) -
            ψ (w (τ - Real.toNNReal σ) (ω (Real.toNNReal σ)))) ∂P z := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ ↦ ?_)
        rw [uIoc_of_le (NNReal.coe_nonneg τ), mem_Ioc] at hσ
        have hσ_le : Real.toNNReal σ ≤ τ := Real.toNNReal_le_iff_le_coe.mpr hσ.2
        dsimp only [q, F, w, Ttot]
        rw [add_tsub_assoc_of_le hσ_le]
      rw [cumulantDuhamelOp_eq_add_sub hP β α hn (v r₁) hφ_meas hφ_abs hM hw_m
        (fun u hu z' ↦ hv_mem (r₁ + u) (add_le_add le_rfl hu) z') le_rfl z]
      dsimp only [ψ, q, F] at hv_tot hsplit htail htail_v hhead ⊢
      linarith
    have hw_mild : IsMildCumulantSolution P ψ (v r₁) φ w :=
      IsMildCumulantSolution.mk hw_m (fun τ z ↦ hv.nonneg (r₁ + τ) z)
        (fun R ↦ by
          obtain ⟨MR, hMR, hbR⟩ := hv.bdd_on_Iic (r₁ + R)
          exact ⟨MR, hMR, fun τ hτ z ↦ hbR (r₁ + τ) (add_le_add le_rfl hτ) z⟩)
        hw_fix
    exact congr_fun (congr_fun (eq_cumulantSolution_of_isMildCumulantSolution hP hn hw_mild) r₂) y
  exact hshift t s x

/-- **Time monotonicity under zero initial data**: if $g = 0$ and $t_1 \le t_2$, then
`cumulantSolution P β α n 0 φ t₁ x ≤ cumulantSolution P β α n 0 φ t₂ x`. -/
theorem cumulantSolution_mono_time_of_zero_left
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {φ : S → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_meas : Measurable φ) (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) (x : S) :
    cumulantSolution P β α n 0 φ t₁ x ≤ cumulantSolution P β α n 0 φ t₂ x := by
  let s : ℝ≥0 := t₂ - t₁
  let v := cumulantSolution P β α n 0 φ
  have hv := isMildCumulantSolution_cumulantSolution hP β hα hn le_rfl hMφ
    measurable_const hφ_meas (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd
  obtain ⟨Ms, hMs, hbs⟩ := hv.bdd_on_Iic s
  have hvs_m : Measurable (v s) :=
    hv.measurable.comp (measurable_prodMk_left (m := inferInstance))
  calc cumulantSolution P β α n 0 φ t₁ x
      ≤ cumulantSolution P β α n (v s) φ t₁ x :=
        cumulantSolution_mono_data hP β hα hn hMs hMφ
          measurable_const hvs_m hφ_meas hφ_meas
          (fun _ ↦ le_rfl) (fun y ↦ hv.nonneg s y) (fun y ↦ hbs s le_rfl y)
          hφ_nonneg (fun _ ↦ le_rfl) hφ_bdd t₁ x
    _ = cumulantSolution P β α n 0 φ (s + t₁) x :=
        (cumulantSolution_add_time hP β hα hn le_rfl hMφ measurable_const hφ_meas
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hφ_nonneg hφ_bdd s t₁ x).symm
    _ = cumulantSolution P β α n 0 φ t₂ x := by
        dsimp only [s]; rw [tsub_add_cancel_of_le ht]

end TimeShiftAndMonotonicity

/-! ### Branching-mechanism comparison and linear specialization -/

section BranchingComparison

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Branching-mechanism comparison**: if $\psi_{\beta_2,\alpha_2,n_2} \le
\psi_{\beta_1,\alpha_1,n_1}$ on $[0, \infty)$, then
`cumulantSolution P β₁ α₁ n₁ g φ t x ≤ cumulantSolution P β₂ α₂ n₂ g φ t x`. -/
theorem cumulantSolution_le_of_branchingMechanism_le
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    {β₁ α₁ β₂ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {n₁ n₂ : Measure ℝ} (hn₁ : IsBranchingLevyMeasure n₁) (hn₂ : IsBranchingLevyMeasure n₂)
    (hψ : ∀ u ≥ 0, branchingMechanism β₂ α₂ n₂ u ≤ branchingMechanism β₁ α₁ n₁ u)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (t : ℝ≥0) (x : S) :
    cumulantSolution P β₁ α₁ n₁ g φ t x ≤ cumulantSolution P β₂ α₂ n₂ g φ t x :=
  cumulantSolution_le_of_branchingMechanism_and_data_le hP hα₁ hα₂ hn₁ hn₂ hψ hMg hMφ
    hg_meas hg_meas hφ_meas hφ_meas hg_nonneg (fun _ ↦ le_rfl) hg_bdd
    hφ_nonneg (fun _ ↦ le_rfl) hφ_bdd t x

/-- **Zero-jump-measure domination**: dropping the jump Lévy measure $n$ increases the cumulant
solution, $v_{\beta,\alpha,n;g,\varphi}(t, x) \le v_{\beta,\alpha,0;g,\varphi}(t, x)$. -/
theorem cumulantSolution_le_zero_measure
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g φ : S → ℝ} {Mg Mφ : ℝ} (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ)
    (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_bdd : ∀ x, φ x ≤ Mφ)
    (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g φ t x ≤ cumulantSolution P β α 0 g φ t x :=
  cumulantSolution_le_of_branchingMechanism_le hP hα hα hn isBranchingLevyMeasure_zero
    (fun u hu ↦ by
      rw [branchingMechanism_of_nonneg β α 0 hu, Measure.restrict_zero, integral_zero_measure,
        add_zero]
      exact quadratic_le_branchingMechanism β α hn hu)
    hMg hMφ hg_meas hφ_meas hg_nonneg hg_bdd hφ_nonneg hφ_bdd t x

private lemma integral_exp_mul_sub (β t : ℝ) :
    (∫ s in (0 : ℝ)..t, β * Real.exp (β * (t - s))) = Real.exp (β * t) - 1 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ -Real.exp (β * (t - r))) (β * Real.exp (β * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ β * (t - r)) (β * (-1)) s :=
      ((hasDerivAt_id s).const_sub t).const_mul β
    have h2 := ((Real.hasDerivAt_exp (β * (t - s))).comp s h1).neg
    convert h2 using 1
    · ext r; rfl
    · ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ β * Real.exp (β * (t - s))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_zero, sub_self, mul_zero, Real.exp_zero]; ring

/-- **Exact linear cumulant solution** when $\alpha = 0$, $n = 0$, and $\varphi = 0$:
$$v_{\beta, 0, 0; g, 0}(t, x) = e^{\beta t}\,\int g(\omega_t)\,\mathrm{d}P_x(\omega).$$ -/
theorem cumulantSolution_linear_zero_source
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {g : S → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (t : ℝ≥0) (x : S) :
    cumulantSolution P β 0 0 g 0 t x = Real.exp (β * (t : ℝ)) * ∫ ω, g (ω t) ∂P x := by
  have hg_abs : ∀ z, |g z| ≤ Mg := fun z ↦ abs_le.mpr ⟨by linarith [hg_nonneg z], hg_bdd z⟩
  let w : ℝ≥0 → S → ℝ := fun r y ↦ Real.exp (β * (r : ℝ)) * ∫ ω, g (ω r) ∂P y
  have hm_int : Measurable (Function.uncurry (fun r y ↦ ∫ ω, g (ω r) ∂P y)) :=
    measurable_integral_pathLaw hP
      (hg_meas.comp ((continuous_eval.comp continuous_swap).measurable.comp
        (measurable_fst.prodMk measurable_snd.snd)))
  have hw_m : Measurable (Function.uncurry w) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp measurable_fst))).mul hm_int
  have hw_nn : ∀ r y, 0 ≤ w r y := fun r y ↦
    mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun ω ↦ hg_nonneg (ω r))
  have hw_bdd : ∀ R : ℝ≥0, ∃ M ≥ 0, ∀ r ≤ R, ∀ y, w r y ≤ M := fun R ↦ by
    refine ⟨Mg * Real.exp (|β| * (R : ℝ)), by positivity, fun r hr y ↦ ?_⟩
    have := hP.isProbabilityMeasure y
    have hE : (∫ ω, g (ω r) ∂P y) ≤ Mg := by
      have hint_g : Integrable (fun ω : C(ℝ≥0, S) ↦ g (ω r)) (P y) :=
        (integrable_const Mg).mono'
          (hg_meas.comp (ContinuousMap.measurable_eval r)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_abs (ω r))
      have hle := integral_mono hint_g (integrable_const Mg) fun ω ↦ hg_bdd (ω r)
      rwa [integral_const, probReal_univ, one_smul] at hle
    have hexp : Real.exp (β * (r : ℝ)) ≤ Real.exp (|β| * (R : ℝ)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self β) (NNReal.coe_nonneg r)).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) (abs_nonneg β)))
    calc Real.exp (β * (r : ℝ)) * ∫ ω, g (ω r) ∂P y
        ≤ Real.exp (|β| * (R : ℝ)) * Mg :=
          mul_le_mul hexp hE (integral_nonneg fun ω ↦ hg_nonneg (ω r)) (Real.exp_nonneg _)
      _ = Mg * Real.exp (|β| * (R : ℝ)) := mul_comm _ _
  have hw_fix : ∀ r : ℝ≥0, ∀ y : S,
      w r y = cumulantDuhamelOp P (branchingMechanism β 0 0) g 0 w r y := by
    intro r y
    have := hP.isProbabilityMeasure y
    have hψ_lin : ∀ u ≥ 0, branchingMechanism β 0 0 u = -β * u := fun u hu ↦ by
      rw [branchingMechanism_of_nonneg β 0 0 hu, Measure.restrict_zero, integral_zero_measure]
      ring
    rw [cumulantDuhamelOp_apply]
    simp only [Pi.zero_apply, integral_zero, intervalIntegral.integral_zero, add_zero]
    have hcongr : (∫ s in (0 : ℝ)..(r : ℝ),
        ∫ ω, branchingMechanism β 0 0 (w (r - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y) =
        ∫ s in (0 : ℝ)..(r : ℝ),
          (-β * Real.exp (β * ((r : ℝ) - s))) * ∫ ω, g (ω r) ∂P y := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le (NNReal.coe_nonneg r), mem_Ioc] at hs
      have hs_le : Real.toNNReal s ≤ r := Real.toNNReal_le_iff_le_coe.mpr hs.2
      let r' : ℝ≥0 := r - Real.toNNReal s
      let s' : ℝ≥0 := Real.toNNReal s
      have hck : (∫ ω, (∫ ω', g (ω' r') ∂P (ω s')) ∂P y) = ∫ ω, g (ω r) ∂P y := by
        have hm := hP.markov_integral s' y (G := fun _ ↦ (1 : ℝ)) (H := fun ω ↦ g (ω r'))
          (M₁ := 1) (M₂ := Mg) measurable_const
          (hg_meas.comp (ContinuousMap.measurable_eval r'))
          (fun _ ↦ by norm_num) (fun ω ↦ hg_abs (ω r'))
        simp only [one_mul, pathShift_apply] at hm
        dsimp only [r', s'] at hm
        rw [tsub_add_cancel_of_le hs_le] at hm
        exact hm.symm
      have hpt : (fun ω : C(ℝ≥0, S) ↦
          branchingMechanism β 0 0 (w (r - Real.toNNReal s) (ω (Real.toNNReal s)))) =
          fun ω ↦ (-β * Real.exp (β * ((r : ℝ) - s))) *
            (∫ ω', g (ω' r') ∂P (ω s')) := by
        ext ω
        rw [hψ_lin _ (hw_nn _ _)]
        dsimp only [w, r', s']
        rw [NNReal.coe_sub hs_le, Real.coe_toNNReal s hs.1.le]
        ring
      rw [hpt, integral_const_mul, hck]
    rw [hcongr, intervalIntegral.integral_mul_const,
      show (fun s : ℝ ↦ -β * Real.exp (β * ((r : ℝ) - s))) =
        fun s ↦ -(β * Real.exp (β * ((r : ℝ) - s))) from funext fun s ↦ by ring,
      intervalIntegral.integral_neg, integral_exp_mul_sub β (r : ℝ)]
    dsimp only [w]; ring
  have hw_mild : IsMildCumulantSolution P (branchingMechanism β 0 0) g 0 w :=
    IsMildCumulantSolution.mk hw_m hw_nn hw_bdd hw_fix
  exact (congr_fun (congr_fun (eq_cumulantSolution_of_isMildCumulantSolution hP
    isBranchingLevyMeasure_zero hw_mild) t) x).symm

/-- **First-moment exponential upper bound** for zero source $\varphi = 0$:
$$v_{\beta, \alpha, n; g, 0}(t, x) \le e^{\beta t}\,\int g(\omega_t)\,\mathrm{d}P_x(\omega).$$ -/
theorem cumulantSolution_zero_source_le_exp_mul_integral
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {g : S → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ Mg)
    (t : ℝ≥0) (x : S) :
    cumulantSolution P β α n g 0 t x ≤ Real.exp (β * (t : ℝ)) * ∫ ω, g (ω t) ∂P x := by
  calc cumulantSolution P β α n g 0 t x
      ≤ cumulantSolution P β 0 0 g 0 t x :=
        cumulantSolution_le_of_branchingMechanism_le hP hα le_rfl hn isBranchingLevyMeasure_zero
          (fun u hu ↦ by
            rw [branchingMechanism_of_nonneg β 0 0 hu, Measure.restrict_zero, integral_zero_measure]
            linarith [neg_mul_le_branchingMechanism β hα hn hu])
          hMg le_rfl hg_meas measurable_const hg_nonneg hg_bdd
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) t x
    _ = Real.exp (β * (t : ℝ)) * ∫ ω, g (ω t) ∂P x :=
        cumulantSolution_linear_zero_source hP β hMg hg_meas hg_nonneg hg_bdd t x

end BranchingComparison

/-! ### Quadratic upper domination of branching mechanisms -/

section QuadraticDomination

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma branchingJumpIntegrand_le_half_sq_real {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    branchingJumpIntegrand u y ≤ (1 / 2) * u ^ 2 * y ^ 2 := by
  have h1 : 1 - u * y ≤ Real.exp (-u * y) := by
    linarith [Real.add_one_le_exp (-u * y)]
  have h2 : Real.exp (-u * y) ≤ 1 - u * y + (u * y) ^ 2 / 2 := by
    have h := Real.sum_le_exp_of_nonneg (mul_nonneg hu hy) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one] at h
    have hexp : Real.exp (-u * y) * Real.exp (u * y) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (u * y) := Real.exp_pos _
    have hprod : Real.exp (-u * y) * (1 + u * y + (u * y) ^ 2 / 2) ≤ 1 := by
      calc Real.exp (-u * y) * (1 + u * y + (u * y) ^ 2 / 2)
          ≤ Real.exp (-u * y) * Real.exp (u * y) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        _ = 1 := hexp
    have hnonneg : 0 ≤ u * y := mul_nonneg hu hy
    nlinarith [sq_nonneg (u * y)]
  rw [branchingJumpIntegrand_apply]
  linarith [show (u * y) ^ 2 / 2 = (1 / 2) * u ^ 2 * y ^ 2 by ring]

private lemma branchingJumpIntegrand_le_mul_real {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    branchingJumpIntegrand u y ≤ u * y := by
  have hexp : Real.exp (-u * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [branchingJumpIntegrand_apply]; linarith

/-- **Quadratic upper domination of a branching mechanism**: for every branching mechanism
$\psi_{\beta,\alpha,n}$ and every $\eta > 0$, there exists $A > 0$ such that
$$\psi_{\beta,\alpha,n}(u) \le -(\beta - \eta) u + A u^2 = \psi_{\beta - \eta, A, 0}(u)
\qquad \forall u \ge 0.$$ -/
theorem exists_quadratic_bound_branchingMechanism (β α : ℝ) {n : Measure ℝ}
    (hn : IsBranchingLevyMeasure n) {η : ℝ} (hη : 0 < η) :
    ∃ A > 0, ∀ u ≥ 0,
      branchingMechanism β α n u ≤ branchingMechanism (β - η) A 0 u := by
  have : SigmaFinite n := hn.sigmaFinite
  have htail_lim : Tendsto (fun k : ℕ ↦ ∫ y in Ioi ((k : ℝ) + 1), y ∂n) atTop (𝓝 0) := by
    have hrew : (fun k : ℕ ↦ ∫ y in Ioi ((k : ℝ) + 1), y ∂n) =
        fun k : ℕ ↦ ∫ y in Ioi (1 : ℝ), (Ioi ((k : ℝ) + 1)).indicator (fun z : ℝ ↦ z) y ∂n := by
      ext k
      calc ∫ y in Ioi ((k : ℝ) + 1), y ∂n
          = ∫ y, (Ioi ((k : ℝ) + 1)).indicator (fun z : ℝ ↦ z) y ∂n :=
            (integral_indicator measurableSet_Ioi).symm
        _ = ∫ y, (Ioi (1 : ℝ)).indicator
              ((Ioi ((k : ℝ) + 1)).indicator (fun z : ℝ ↦ z)) y ∂n := by
            rw [Set.indicator_indicator, Set.inter_eq_right.mpr (Ioi_subset_Ioi (by linarith))]
        _ = ∫ y in Ioi (1 : ℝ), (Ioi ((k : ℝ) + 1)).indicator (fun z : ℝ ↦ z) y ∂n :=
            integral_indicator measurableSet_Ioi
    rw [hrew]
    have hdom := tendsto_integral_filter_of_dominated_convergence (bound := fun y : ℝ ↦ y)
      (F := fun (k : ℕ) (y : ℝ) ↦ (Ioi ((k : ℝ) + 1)).indicator (fun z : ℝ ↦ z) y)
      (f := fun _ : ℝ ↦ (0 : ℝ))
      (Eventually.of_forall fun k ↦ aestronglyMeasurable_id.indicator measurableSet_Ioi)
      (Eventually.of_forall fun k ↦
        ae_restrict_of_forall_mem measurableSet_Ioi fun y (_ : 1 < y) ↦ by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          simp only [Set.indicator_apply, mem_Ioi, Real.norm_eq_abs]
          split_ifs with h
          · rw [abs_of_nonneg (by linarith)]
          · rw [abs_zero]; linarith)
      hn.integrableOn_id_Ioi_one
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (_ : 1 < y) ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt y
        refine (tendsto_const_nhds (f := atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hnot : y ∉ Ioi ((k : ℝ) + 1) := by
          simp only [mem_Ioi, not_lt]
          have hk' : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        simp [hnot])
    simpa only [integral_zero] using hdom
  obtain ⟨k, hk⟩ := (htail_lim.eventually (Metric.ball_mem_nhds 0 hη)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioi fun y hy ↦ by linarith [hy.out])] at hk
  let R : ℝ := (k : ℝ) + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR0 : 0 < R := by linarith
  have hsq_int : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Ioc 0 R) n := by
    refine (hn.integrableOn_min_sq_id.mono_set Ioc_subset_Ioi_self).const_mul R |>.mono'
      (aestronglyMeasurable_id.pow 2) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y ⟨hy0, hyR⟩ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg y)]
    rcases le_total y 1 with hy1 | hy1
    · rw [min_eq_left (by nlinarith)]; nlinarith [sq_nonneg y]
    · rw [min_eq_right (by nlinarith)]; nlinarith
  let I₂ : ℝ := ∫ y in Ioc 0 R, y ^ 2 ∂n
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioc fun y _ ↦ sq_nonneg y
  let A : ℝ := |α| + (1 / 2) * I₂ + 1
  refine ⟨A, by positivity, fun u hu ↦ ?_⟩
  rw [branchingMechanism_of_nonneg β α n hu,
    branchingMechanism_of_nonneg (β - η) A 0 hu, Measure.restrict_zero, integral_zero_measure,
    add_zero]
  have hint_tot : IntegrableOn (branchingJumpIntegrand u) (Ioi 0) n := by
    refine (hn.integrableOn_min_sq_id.const_mul (max ((1 / 2) * u ^ 2) u)).mono' ?_ ?_
    · refine ((Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).sub measurable_const |>.add
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have h0 : 0 ≤ branchingJumpIntegrand u y := by
        rw [branchingJumpIntegrand_apply]; linarith [Real.add_one_le_exp (-u * y)]
      rw [Real.norm_of_nonneg h0]
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_left (by nlinarith)]
        exact (branchingJumpIntegrand_le_half_sq_real hu hy.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y))
      · rw [min_eq_right (by nlinarith)]
        exact (branchingJumpIntegrand_le_mul_real hu hy.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le)
  have hunion : Ioc 0 R ∪ Ioi R = Ioi 0 := Ioc_union_Ioi_eq_Ioi hR0.le
  have hdisj : Disjoint (Ioc 0 R) (Ioi R) := Ioc_disjoint_Ioi_same
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint_tot.mono_set (hunion ▸ subset_union_left))
    (hint_tot.mono_set (hunion ▸ subset_union_right))]
  have hpart1 : (∫ y in Ioc 0 R, branchingJumpIntegrand u y ∂n) ≤ (1 / 2) * u ^ 2 * I₂ := by
    calc ∫ y in Ioc 0 R, branchingJumpIntegrand u y ∂n
        ≤ ∫ y in Ioc 0 R, ((1 / 2) * u ^ 2) * y ^ 2 ∂n :=
          setIntegral_mono_on (hint_tot.mono_set (hunion ▸ subset_union_left))
            (hsq_int.const_mul _) measurableSet_Ioc fun y hy ↦
              branchingJumpIntegrand_le_half_sq_real hu hy.1.le
      _ = (1 / 2) * u ^ 2 * I₂ := integral_const_mul _ _
  have hpart2 : (∫ y in Ioi R, branchingJumpIntegrand u y ∂n) ≤ u * η := by
    have htail_R : IntegrableOn (fun y : ℝ ↦ y) (Ioi R) n :=
      hn.integrableOn_id_Ioi_one.mono_set (Ioi_subset_Ioi hR1)
    calc ∫ y in Ioi R, branchingJumpIntegrand u y ∂n
        ≤ ∫ y in Ioi R, u * y ∂n :=
          setIntegral_mono_on (hint_tot.mono_set (hunion ▸ subset_union_right))
            (htail_R.const_mul u) measurableSet_Ioi fun y hy ↦
              branchingJumpIntegrand_le_mul_real hu (hR0.trans hy.out).le
      _ = u * ∫ y in Ioi R, y ∂n := integral_const_mul _ _
      _ ≤ u * η := mul_le_mul_of_nonneg_left hk.le hu
  have hα_le : α * u ^ 2 ≤ |α| * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (sq_nonneg u)
  dsimp only [A]
  nlinarith [sq_nonneg u]

/-- **Quadratic lower comparison bound**: for every branching mechanism $\psi_{\beta,\alpha,n}$
and every $\eta > 0$, there exists $A > 0$ such that the pure-quadratic cumulant solution with
parameters $(\beta - \eta, A, 0)$ bounds `cumulantSolution P β α n g 0 t x` from below. -/
theorem exists_quadratic_lower_comparison
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) {α : ℝ} (hα : 0 ≤ α) {n : Measure ℝ} (hn : IsBranchingLevyMeasure n)
    {η : ℝ} (hη : 0 < η) :
    ∃ A > 0, ∀ {g : S → ℝ} {Mg : ℝ} (_ : 0 ≤ Mg)
      (_ : Measurable g) (_ : ∀ x, 0 ≤ g x) (_ : ∀ x, g x ≤ Mg)
      (t : ℝ≥0) (x : S),
      cumulantSolution P (β - η) A 0 g 0 t x ≤ cumulantSolution P β α n g 0 t x := by
  obtain ⟨A, hA, hψ⟩ := exists_quadratic_bound_branchingMechanism β α hn hη
  refine ⟨A, hA, fun hMg hg_m hg_nn hg_b t x ↦ ?_⟩
  exact cumulantSolution_le_of_branchingMechanism_le hP hA.le hα
    isBranchingLevyMeasure_zero hn hψ hMg le_rfl hg_m measurable_const
    hg_nn hg_b (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) t x

end QuadraticDomination

end ProbabilityTheory
