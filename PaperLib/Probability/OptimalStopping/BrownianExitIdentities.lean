module

public import PaperLib.Probability.OptimalStopping.BrownianExitTimes

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.StoppedValue

/-!
# Exact Brownian Exit and Post-Exit Quadratic Cost Identities

Exact expected discounted payoff and quadratic running-cost identities for a continuous filtered
pre-Brownian motion `IsFilteredPreBrownianReal ℱ W P` at one-sided hitting times, two-sided
interval exit times, and two-stage post-exit lower-hitting times.

## Main declarations

All declarations live in `ProbabilityTheory` (zero proxy structs, zero stochastic integrals):

* **One-sided exit cost**:
  `expected_lowerHit_quadratic_cost`.
* **Two-sided interval exit identities**:
  `expected_twoSided_exit_harmonic`, `expected_twoSided_exit_cost`.
* **Two-stage post-exit stopping identities on exit events**:
  `setIntegral_exp_neg_mul_postUpperLowerHitTime`, `setIntegral_postUpperHit_quadratic_cost`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ExitCostIdentities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Reusable Private Integration and Convergence Helpers -/

private lemma quadraticRunningCostPotential_nonneg {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (z : ℝ) : 0 ≤ quadraticRunningCostPotential α lam z := by
  rw [quadraticRunningCostPotential_def]
  exact add_nonneg (div_nonneg hlam (sq_nonneg α))
    (mul_nonneg (div_nonneg hlam hα.le) (sq_nonneg z))

private lemma tendsto_exp_neg_mul_quadratic_bound {α : ℝ} (hα : 0 < α) (lam z : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.exp (-α * (k : ℝ)) * (lam / α ^ 2 + lam / α * (z ^ 2 + (k : ℝ))))
      atTop (𝓝 0) := by
  have h_exp : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h_exp0 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hαk : Tendsto (fun k : ℕ ↦ α * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hα
  have h1 : Tendsto (fun k : ℕ ↦
      (lam / α ^ 2 + lam / α * z ^ 2) * Real.exp (-(α * (k : ℝ)))) atTop (𝓝 0) := by
    simpa using (h_exp0.comp hαk).const_mul (lam / α ^ 2 + lam / α * z ^ 2)
  have h2 : Tendsto (fun k : ℕ ↦
      (lam / α ^ 2) * ((α * (k : ℝ)) * Real.exp (-(α * (k : ℝ))))) atTop (𝓝 0) := by
    simpa using (h_exp.comp hαk).const_mul (lam / α ^ 2)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  have hα_ne : α ≠ 0 := hα.ne'
  rw [show -(α * (k : ℝ)) = -α * (k : ℝ) by ring]
  field_simp [hα_ne]; ring

private lemma integral_exp_neg_mul_quadratic_eval (hW : IsFilteredPreBrownianReal ℱ W P)
    (α lam z : ℝ) (k : ℕ) :
    ∫ ω, Real.exp (-α * (k : ℝ)) * quadraticRunningCostPotential α lam (z + W (k : ℝ≥0) ω) ∂P =
      Real.exp (-α * (k : ℝ)) * (lam / α ^ 2 + lam / α * (z ^ 2 + (k : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  simp_rw [quadraticRunningCostPotential_def]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((integrable_add_sq_of_isFilteredPreBrownianReal hW z (k : ℝ≥0)).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  congr 2
  have hsq := setIntegral_add_sq_of_isFilteredPreBrownianReal hW z
    (zero_le : (0 : ℝ≥0) ≤ (k : ℝ≥0)) (@MeasurableSet.univ Ω (ℱ 0))
  simp only [Measure.restrict_univ, NNReal.coe_zero, sub_zero, NNReal.coe_natCast] at hsq
  rw [hsq]
  have hae : (fun ω ↦ (z + W 0 ω) ^ 2 + (k : ℝ)) =ᵐ[P] fun _ ↦ z ^ 2 + (k : ℝ) :=
    hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integrable_exp_neg_mul_const {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 < α) {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * c) μ := by
  refine (integrable_const |c|).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
  · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (NNReal.continuous_coe.measurable.comp (hτ.untopD 0))).mul_const c).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg ((τ ω).untopD 0)])
    nlinarith [abs_nonneg c]

private lemma integral_exp_neg_Ioc_zero {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * s) = (1 - Real.exp (-α * (t : ℝ))) / α := by
  have hd : ∀ s : ℝ, HasDerivAt (fun v ↦ -Real.exp (-α * v) / α) (Real.exp (-α * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (-α * v)) (-α * Real.exp (-α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-α)).exp
    convert h1.neg.div_const α using 1
    field_simp [hα.ne']
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le t.coe_nonneg] at h1
  rw [h1, mul_zero, Real.exp_zero]; ring

/-- Monotone convergence for nonnegative Bochner-integrable sequences with uniformly bounded
integrals: yields both integrability of the limit and convergence of the integrals. -/
private lemma integrable_and_tendsto_integral_of_monotone_nonneg {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {F : Ω → ℝ} {C : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hnn : ∀ n ω, 0 ≤ f n ω)
    (hmono : ∀ ω, Monotone (fun n ↦ f n ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (F ω)))
    (hbdd : ∀ n, ∫ ω, f n ω ∂μ ≤ C) :
    Integrable F μ ∧ Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
  have haesm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).aestronglyMeasurable) hlim
  have hF_nn : 0 ≤ᵐ[μ] F := hlim.mono fun ω hω ↦ ge_of_tendsto' hω (fun n ↦ hnn n ω)
  have hlint_lim : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hf n).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun ω _ _ h ↦ ENNReal.ofReal_le_ofReal (hmono ω h))
      (hlim.mono fun ω hω ↦ (ENNReal.continuous_ofReal.tendsto (F ω)).comp hω)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ ENNReal.ofReal C := by
    refine le_of_tendsto hlint_lim (Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (Eventually.of_forall (hnn n))]
    exact ENNReal.ofReal_le_ofReal (hbdd n)
  have hF_fin : HasFiniteIntegral F μ := by
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖F ω‖ₑ) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (F ω) :=
      hF_nn.mono fun ω hω ↦ by dsimp only; rw [Real.eNorm_eq_ofReal hω]
    rw [lintegral_congr_ae heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hF_int : Integrable F μ := ⟨haesm, hF_fin⟩
  exact ⟨hF_int,
    integral_tendsto_of_tendsto_of_monotone hf hF_int (Eventually.of_forall hmono) hlim⟩

/-- Convergence of the capped discounted quadratic potential terminal term on a measurable event
`A` for an a.s. finite stopping time `τ` hitting level `val` on `A`. -/
private lemma tendsto_setIntegral_capped_term (hW : IsFilteredPreBrownianReal ℱ W P)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (z val : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hfin : ∀ᵐ ω ∂(P.restrict A), τ ω < ⊤)
    (hhit : ∀ᵐ ω ∂(P.restrict A), z + W ((τ ω).untopD 0) ω = val) :
    (∀ k : ℕ, Integrable (fun ω ↦
      Real.exp (-α * ((min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) *
        quadraticRunningCostPotential α lam
          (z + W ((min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA) ω)) (P.restrict A)) ∧
      Tendsto (fun k : ℕ ↦ ∫ ω in A,
        Real.exp (-α * ((min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) *
          quadraticRunningCostPotential α lam
            (z + W ((min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA) ω) ∂P) atTop
        (𝓝 (∫ ω in A, Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          quadraticRunningCostPotential α lam val ∂P)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let u := quadraticRunningCostPotential α lam
  have hu_nn : ∀ y, 0 ≤ u y := quadraticRunningCostPotential_nonneg hα hlam
  have hτ_meas : Measurable τ := hτ.measurable'
  let cap : ℕ → Ω → ℝ≥0 := fun k ω ↦ (min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA
  let term : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-α * (cap k ω : ℝ)) * u (z + W (cap k ω) ω)
  let p1 : ℕ → Ω → ℝ := fun k ω ↦ {ω' | τ ω' ≤ ((k : ℝ≥0) : WithTop ℝ≥0)}.indicator
    (fun ω' ↦ Real.exp (-α * (((τ ω').untopD 0 : ℝ≥0) : ℝ)) * u val) ω
  let p2 : ℕ → Ω → ℝ := fun k ω ↦ {ω' | ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω'}.indicator
    (fun ω' ↦ Real.exp (-α * (k : ℝ)) * u (z + W (k : ℝ≥0) ω')) ω
  have hsplit_ae : ∀ k : ℕ, term k =ᵐ[P.restrict A] fun ω ↦ p1 k ω + p2 k ω := fun k ↦ by
    filter_upwards [hhit] with ω hω
    by_cases hle : τ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)
    · have hmem : ω ∈ {ω' | τ ω' ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} := hle
      have hnmem : ω ∉ {ω' | ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω'} := not_lt.mpr hle
      dsimp only [p1, p2]
      rw [indicator_of_mem hmem, indicator_of_notMem hnmem, add_zero]
      have hfin_ω : τ ω < ⊤ := hle.trans_lt (WithTop.coe_lt_top _)
      cases hval : τ ω with
      | top => exact absurd hval hfin_ω.ne
      | coe v =>
        have hcap_eq : cap k ω = v := by dsimp only [cap]; rw [min_eq_left hle, hval]; rfl
        have huntop : (τ ω).untopD 0 = v := by rw [hval]; rfl
        rw [huntop] at hω
        simp only [term, hcap_eq, hω, WithTop.untopD_coe]
    · have hlt : ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω := lt_of_not_ge hle
      have hnmem : ω ∉ {ω' | τ ω' ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} := hle
      have hmem : ω ∈ {ω' | ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω'} := hlt
      dsimp only [p1, p2]
      rw [indicator_of_notMem hnmem, indicator_of_mem hmem, zero_add]
      have hcap_eq : cap k ω = (k : ℝ≥0) := by dsimp only [cap]; rw [min_eq_right hlt.le]; rfl
      simp only [term, hcap_eq, NNReal.coe_natCast]
  have hp1_int : ∀ k : ℕ, Integrable (p1 k) (P.restrict A) := fun k ↦
    (integrable_exp_neg_mul_const hα hτ_meas (u val)).indicator (ℱ.le (k : ℝ≥0) _ (hτ (k : ℝ≥0)))
  have hp2_dom_int : ∀ k : ℕ,
      Integrable (fun ω ↦ Real.exp (-α * (k : ℝ)) * u (z + W (k : ℝ≥0) ω)) P := fun k ↦ by
    simp_rw [u, quadraticRunningCostPotential_def]
    exact ((integrable_const _).add
      ((integrable_add_sq_of_isFilteredPreBrownianReal hW z (k : ℝ≥0)).const_mul _)).const_mul _
  have hp2_int : ∀ k : ℕ, Integrable (p2 k) (P.restrict A) := fun k ↦
    (hp2_dom_int k).integrableOn.indicator (measurableSet_lt measurable_const hτ_meas)
  have hterm_int : ∀ k : ℕ, Integrable (term k) (P.restrict A) := fun k ↦
    ((hp1_int k).add (hp2_int k)).congr (hsplit_ae k).symm
  have hp1_lim : Tendsto (fun k : ℕ ↦ ∫ ω in A, p1 k ω ∂P) atTop
      (𝓝 (∫ ω in A, Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * u val ∂P)) := by
    have hdom1 : ∀ k : ℕ, ∀ᵐ ω ∂(P.restrict A), ‖p1 k ω‖ ≤ u val := fun k ↦
      Eventually.of_forall fun ω ↦ by
        dsimp only [p1]
        by_cases hω : ω ∈ {ω' | τ ω' ≤ ((k : ℝ≥0) : WithTop ℝ≥0)}
        · rw [indicator_of_mem hω, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu_nn val))]
          have : Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg ((τ ω).untopD 0)])
          nlinarith [hu_nn val]
        · rw [indicator_of_notMem hω, norm_zero]; exact hu_nn val
    have hpt1 : ∀ᵐ ω ∂(P.restrict A), Tendsto (fun k : ℕ ↦ p1 k ω) atTop
        (𝓝 (Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * u val)) :=
      hfin.mono fun ω hω ↦ by
        cases hval : τ ω with
        | top => exact absurd hval hω.ne
        | coe v =>
          refine tendsto_atTop_of_eventually_const (i₀ := ⌈(v : ℝ)⌉₊) fun k hk ↦ ?_
          have hvk : v ≤ (k : ℝ≥0) :=
            NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hk))
          have hmem : ω ∈ {ω' | τ ω' ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} := by
            rw [mem_ofPred_eq, hval]; exact WithTop.coe_le_coe.mpr hvk
          dsimp only [p1]
          rw [indicator_of_mem hmem, hval]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ u val)
      (fun k ↦ (hp1_int k).aestronglyMeasurable) (integrable_const _) hdom1 hpt1
  have hp2_lim : Tendsto (fun k : ℕ ↦ ∫ ω in A, p2 k ω ∂P) atTop (𝓝 0) := by
    have hnn : ∀ k : ℕ, 0 ≤ ∫ ω in A, p2 k ω ∂P := fun k ↦
      integral_nonneg fun ω ↦ by
        dsimp only [p2]
        by_cases hω : ω ∈ {ω' | ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω'}
        · rw [indicator_of_mem hω]; exact mul_nonneg (Real.exp_pos _).le (hu_nn _)
        · rw [indicator_of_notMem hω]; exact le_rfl
    have hup : ∀ k : ℕ, ∫ ω in A, p2 k ω ∂P ≤
        Real.exp (-α * (k : ℝ)) * (lam / α ^ 2 + lam / α * (z ^ 2 + (k : ℝ))) := fun k ↦ by
      have h1 : ∫ ω in A, p2 k ω ∂P ≤
          ∫ ω in A, Real.exp (-α * (k : ℝ)) * u (z + W (k : ℝ≥0) ω) ∂P :=
        integral_mono (hp2_int k) (hp2_dom_int k).integrableOn fun ω ↦ by
          dsimp only [p2]
          by_cases hω : ω ∈ {ω' | ((k : ℝ≥0) : WithTop ℝ≥0) < τ ω'}
          · rw [indicator_of_mem hω]
          · rw [indicator_of_notMem hω]; exact mul_nonneg (Real.exp_pos _).le (hu_nn _)
      have h2 : ∫ ω in A, Real.exp (-α * (k : ℝ)) * u (z + W (k : ℝ≥0) ω) ∂P ≤
          ∫ ω, Real.exp (-α * (k : ℝ)) * u (z + W (k : ℝ≥0) ω) ∂P :=
        setIntegral_le_integral (hp2_dom_int k)
          (Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hu_nn _))
      exact (h1.trans h2).trans_eq (integral_exp_neg_mul_quadratic_eval hW α lam z k)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_exp_neg_mul_quadratic_bound hα lam z) hnn hup
  refine ⟨hterm_int, ?_⟩
  have heq : ∀ k : ℕ, ∫ ω in A, term k ω ∂P = (∫ ω in A, p1 k ω ∂P) + ∫ ω in A, p2 k ω ∂P :=
    fun k ↦ (integral_congr_ae (hsplit_ae k)).trans (integral_add (hp1_int k) (hp2_int k))
  have hsum : Tendsto (fun k : ℕ ↦ (∫ ω in A, p1 k ω ∂P) + ∫ ω in A, p2 k ω ∂P) atTop
      (𝓝 (∫ ω in A, Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * u val ∂P)) := by
    simpa only [add_zero] using hp1_lim.add hp2_lim
  exact hsum.congr fun k ↦ (heq k).symm

private lemma ae_exitIntervalTime_pos_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, x + W ((exitIntervalTime W x a b ω).untopD 0) ω =
      if lowerHitTime W x a ω ≤ upperHitTime W x b ω then a else b :=
  (ae_exitIntervalTime_lt_top hW hcont h0 hax).mono fun ω hω ↦ by
    by_cases hle : lowerHitTime W x a ω ≤ upperHitTime W x b ω
    · simp only [hle, ↓reduceIte]
      have hteq : exitIntervalTime W x a b ω = lowerHitTime W x a ω := min_eq_left hle
      rw [hteq]
      exact (lowerHitTime_spec_of_lt_top (hcont ω) (h0 ω) hax (hteq ▸ hω)).1
    · simp only [hle, ↓reduceIte]
      have hteq : exitIntervalTime W x a b ω = upperHitTime W x b ω :=
        min_eq_right (le_of_not_ge hle)
      rw [hteq]
      exact (upperHitTime_spec_of_lt_top (hcont ω) (h0 ω) hxb (hteq ▸ hω)).1

/-! ### 2. One-Sided and Two-Sided Exact Exit Payoff Identities -/

/-- **One-sided lower quadratic running + terminal cost identity**:
for `a ≤ x`, `0 < α`, `0 ≤ lam`, and any terminal payoff `ga : ℝ` at `a`,
letting `τ = lowerHitTime W x a` and `u = quadraticRunningCostPotential α lam`,
both the running cost `∫_0^τ e^{-α s} λ (x + W_s)² ds` and the discounted terminal term
`e^{-α τ} ga` are integrable, and their expected sum equals
`u(x) + (ga - u(a)) * (φ_α(x) / φ_α(a))`. -/
theorem expected_lowerHit_quadratic_cost
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    {a x : ℝ} (hax : a ≤ x) (ga : ℝ) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (((lowerHitTime W x a ω).untopD 0 : ℝ≥0) : ℝ),
        Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2) P ∧
      ∫ ω, ((∫ s in Set.Ioc (0 : ℝ) (((lowerHitTime W x a ω).untopD 0 : ℝ≥0) : ℝ),
          Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2) +
          Real.exp (-α * (((lowerHitTime W x a ω).untopD 0 : ℝ≥0) : ℝ)) * ga) ∂P =
        quadraticRunningCostPotential α lam x +
          (ga - quadraticRunningCostPotential α lam a) *
            (brownianPhi α x / brownianPhi α a) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := lowerHitTime W x a
  let u := quadraticRunningCostPotential α lam
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_lowerHitTime hW.adapted hcont x a
  have hτ_meas : Measurable τ := hτ_st.measurable'
  have hfin : ∀ᵐ ω ∂P, τ ω < ⊤ := ae_lowerHitTime_lt_top hW hcont h0 hax
  let N := quadraticPotentialMartingale α lam x W
  have hN_mart : Martingale N ℱ P := martingale_quadraticPotentialMartingale hW hcont hα lam x
  have hN_cont : ∀ ω, Continuous (N · ω) := fun ω ↦
    continuous_quadraticPotentialMartingale α lam x (hcont ω)
  have hN_zero : ∫ ω, N 0 ω ∂P = u x := by
    have heq : (fun ω ↦ N 0 ω) = fun _ ↦ u x := by ext ω; simp [N, u, h0 ω]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  let cap : ℕ → Ω → ℝ≥0 := fun k ω ↦ (min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA
  let run : ℕ → Ω → ℝ := fun k ω ↦
    ∫ s in Set.Ioc (0 : ℝ) (cap k ω : ℝ), Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2
  let term : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-α * (cap k ω : ℝ)) * u (x + W (cap k ω) ω)
  have hopt : ∀ k : ℕ, Integrable (fun ω ↦ term k ω + run k ω) P ∧
      ∫ ω, (term k ω + run k ω) ∂P = u x := fun k ↦ by
    obtain ⟨Z, hZ_int, hZ_bd⟩ :=
      exists_integrable_bound_quadraticPotentialMartingale hW hcont hα lam x (k : ℝ≥0)
    have hs := integral_stoppedValue_min_eq_of_dominated hN_mart hN_cont hτ_st (k : ℝ≥0)
      hZ_int hZ_bd
    have hfun : stoppedValue N (fun ω ↦ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) =
        fun ω ↦ term k ω + run k ω := by
      ext ω; rfl
    exact ⟨hfun ▸ hs.1, (hfun ▸ hs.2).trans hN_zero⟩
  have hhit_ae : ∀ᵐ ω ∂(P.restrict univ), x + W ((τ ω).untopD 0) ω = a := by
    rw [Measure.restrict_univ]
    exact hfin.mono fun ω hω ↦ (lowerHitTime_spec_of_lt_top (hcont ω) (h0 ω) hax hω).1
  have hterm_all := tendsto_setIntegral_capped_term hW hα hlam x a hτ_st
    (by rwa [Measure.restrict_univ]) hhit_ae
  have hterm_int : ∀ k : ℕ, Integrable (term k) P := fun k ↦ by
    simpa only [Measure.restrict_univ] using hterm_all.1 k
  have hterm_lim : Tendsto (fun k : ℕ ↦ ∫ ω, term k ω ∂P) atTop
      (𝓝 (u a * (brownianPhi α x / brownianPhi α a))) := by
    have h := hterm_all.2
    rw [Measure.restrict_univ, integral_mul_const,
      integral_exp_neg_mul_lowerHitTime hW hcont h0 hα hax, mul_comm] at h
    exact h
  have hrun_int : ∀ k : ℕ, Integrable (run k) P := fun k ↦
    ((hopt k).1.sub (hterm_int k)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hrun_nn : ∀ k ω, 0 ≤ run k ω := fun k ω ↦
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le hlam) (sq_nonneg _)
  have hrun_mono : ∀ ω, Monotone (fun k ↦ run k ω) := fun ω j k hjk ↦ by
    have hcap_le : cap j ω ≤ cap k ω := by
      have hm : min (τ ω) ((j : ℝ≥0) : WithTop ℝ≥0) ≤ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0) :=
        min_le_min_left _ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hjk))
      exact WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)) hm
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun s ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hlam) (sq_nonneg _))
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hcap_le)))
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).mul
      ((continuous_const.add ((hcont ω).comp continuous_real_toNNReal)).pow 2)).integrableOn_Ioc
  let runLim : Ω → ℝ := fun ω ↦
    ∫ s in Set.Ioc (0 : ℝ) (((τ ω).untopD 0 : ℝ≥0) : ℝ),
      Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2
  have hrun_lim_int : Tendsto (fun k : ℕ ↦ ∫ ω, run k ω ∂P) atTop
      (𝓝 (u x - u a * (brownianPhi α x / brownianPhi α a))) := by
    have heq : ∀ k, ∫ ω, run k ω ∂P = u x - ∫ ω, term k ω ∂P := fun k ↦ by
      have h := (hopt k).2; rw [integral_add (hterm_int k) (hrun_int k)] at h; linarith
    simp_rw [heq]; exact tendsto_const_nhds.sub hterm_lim
  have hrun_bdd : ∀ k : ℕ, ∫ ω, run k ω ∂P ≤ u x := fun k ↦ by
    have h := (hopt k).2; rw [integral_add (hterm_int k) (hrun_int k)] at h
    have hnn : 0 ≤ ∫ ω, term k ω ∂P := integral_nonneg fun ω ↦
      mul_nonneg (Real.exp_pos _).le (quadraticRunningCostPotential_nonneg hα hlam _)
    linarith
  have hrun_pt : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ run k ω) atTop (𝓝 (runLim ω)) :=
    hfin.mono fun ω hω ↦ by
      cases hval : τ ω with
      | top => exact absurd hval hω.ne
      | coe v =>
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈(v : ℝ)⌉₊) fun k hk ↦ ?_
        have hvk : v ≤ (k : ℝ≥0) :=
          NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hk))
        have hcap_eq : cap k ω = v := by
          dsimp only [cap]; rw [hval, min_eq_left (WithTop.coe_le_coe.mpr hvk)]; rfl
        have huntop : (τ ω).untopD 0 = v := by rw [hval]; rfl
        simp only [run, runLim, hcap_eq, huntop]
  have hmct := integrable_and_tendsto_integral_of_monotone_nonneg hrun_int hrun_nn hrun_mono
    hrun_pt hrun_bdd
  have hrun_eq : ∫ ω, runLim ω ∂P = u x - u a * (brownianPhi α x / brownianPhi α a) :=
    tendsto_nhds_unique hmct.2 hrun_lim_int
  refine ⟨hmct.1, ?_⟩
  rw [integral_add hmct.1 (integrable_exp_neg_mul_const hα hτ_meas ga), hrun_eq,
    integral_mul_const, integral_exp_neg_mul_lowerHitTime hW hcont h0 hα hax]
  ring

/-- **Two-sided exit harmonic identity**:
for `a ≤ x ≤ b`, `0 < α`, let `τ = exitIntervalTime W x a b`, `A_lo = {lowerHit ≤ upperHit}`,
and `A_hi = A_loᶜ`. For any `A, B : ℝ`, we have
`E[e^{-α τ} ((A φ(a) + B ψ(a)) 1_{A_lo} + (A φ(b) + B ψ(b)) 1_{A_hi})] = A φ(x) + B ψ(x)`. -/
theorem expected_twoSided_exit_harmonic
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α : ℝ} (hα : 0 < α)
    {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (A B : ℝ) :
    ∫ ω, Real.exp (-α * (((exitIntervalTime W x a b ω).untopD 0 : ℝ≥0) : ℝ)) *
        (if lowerHitTime W x a ω ≤ upperHitTime W x b ω
          then A * brownianPhi α a + B * brownianPsi α a
          else A * brownianPhi α b + B * brownianPsi α b) ∂P =
      A * brownianPhi α x + B * brownianPsi α x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := exitIntervalTime W x a b
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_exitIntervalTime hW.adapted hcont x a b
  have hfin : ∀ᵐ ω ∂P, τ ω < ⊤ := ae_exitIntervalTime_lt_top hW hcont h0 hax
  have hphi_os : Integrable (stoppedValueReal
      (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) τ) P ∧
      ∫ ω, stoppedValueReal
        (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) τ ω ∂P =
        brownianPhi α x := by
    have hM := martingale_discountedBrownianPhi hW hα.le x
    have hMc : ∀ ω, Continuous (fun t : ℝ≥0 ↦
        Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) := fun ω ↦
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        ((continuous_brownianPhi α).comp (continuous_const.add (hcont ω)))
    have hloc : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, Integrable Z P ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
          |Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)| ≤ Z ω := fun T ↦ by
      obtain ⟨Z, hZ_int, hZ_bd⟩ :=
        exists_integrable_bound_exponentialMartingale hW hcont (-Real.sqrt (2 * α)) T
      refine ⟨fun ω ↦ brownianPhi α x * Z ω, hZ_int.const_mul _, hZ_bd.mono fun ω hω t ht ↦ ?_⟩
      rw [discountedBrownianPhi_eq_mul_exponentialMartingale hα.le x W t ω,
        abs_mul, abs_of_pos (brownianPhi_pos α x)]
      exact mul_le_mul_of_nonneg_left (hω t ht) (brownianPhi_pos α x).le
    have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        |Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)| ≤ brownianPhi α a :=
      Eventually.of_forall fun ω t ht ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (brownianPhi_pos α _)]
        have hlo : a ≤ x + W t ω := (exitIntervalTime_bounds_of_le (hcont ω) (h0 ω) hax hxb ht).1
        have hφ_le : brownianPhi α (x + W t ω) ≤ brownianPhi α a :=
          (strictAnti_brownianPhi hα).antitone hlo
        have hexp : Real.exp (-α * (t : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
        nlinarith [brownianPhi_pos α (x + W t ω), brownianPhi_pos α a]
    have h := integral_stoppedValueReal_eq_of_dominated hM hMc hτ_st hfin hloc
      (integrable_const (brownianPhi α a)) hdom
    refine ⟨h.1, h.2.trans ?_⟩
    have heq0 : (fun ω ↦ Real.exp (-α * ((0 : ℝ≥0) : ℝ)) * brownianPhi α (x + W 0 ω)) =
        fun _ ↦ brownianPhi α x := by ext ω; simp [h0 ω]
    rw [heq0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hpsi_os : Integrable (stoppedValueReal
      (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω)) τ) P ∧
      ∫ ω, stoppedValueReal
        (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω)) τ ω ∂P =
        brownianPsi α x := by
    have hM := martingale_discountedBrownianPsi hW hα.le x
    have hMc : ∀ ω, Continuous (fun t : ℝ≥0 ↦
        Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω)) := fun ω ↦
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        ((continuous_brownianPsi α).comp (continuous_const.add (hcont ω)))
    have hloc : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, Integrable Z P ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
          |Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω)| ≤ Z ω := fun T ↦ by
      obtain ⟨Z, hZ_int, hZ_bd⟩ :=
        exists_integrable_bound_exponentialMartingale hW hcont (Real.sqrt (2 * α)) T
      refine ⟨fun ω ↦ brownianPsi α x * Z ω, hZ_int.const_mul _, hZ_bd.mono fun ω hω t ht ↦ ?_⟩
      rw [discountedBrownianPsi_eq_mul_exponentialMartingale hα.le x W t ω,
        abs_mul, abs_of_pos (brownianPsi_pos α x)]
      exact mul_le_mul_of_nonneg_left (hω t ht) (brownianPsi_pos α x).le
    have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        |Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω)| ≤ brownianPsi α b :=
      Eventually.of_forall fun ω t ht ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (brownianPsi_pos α _)]
        have hhi : x + W t ω ≤ b := (exitIntervalTime_bounds_of_le (hcont ω) (h0 ω) hax hxb ht).2
        have hψ_le : brownianPsi α (x + W t ω) ≤ brownianPsi α b :=
          (strictMono_brownianPsi hα).monotone hhi
        have hexp : Real.exp (-α * (t : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
        nlinarith [brownianPsi_pos α (x + W t ω), brownianPsi_pos α b]
    have h := integral_stoppedValueReal_eq_of_dominated hM hMc hτ_st hfin hloc
      (integrable_const (brownianPsi α b)) hdom
    refine ⟨h.1, h.2.trans ?_⟩
    have heq0 : (fun ω ↦ Real.exp (-α * ((0 : ℝ≥0) : ℝ)) * brownianPsi α (x + W 0 ω)) =
        fun _ ↦ brownianPsi α x := by ext ω; simp [h0 ω]
    rw [heq0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hhit_val := ae_exitIntervalTime_pos_eq hW hcont h0 hax hxb
  have hae_eq : (fun ω ↦ Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
        (if lowerHitTime W x a ω ≤ upperHitTime W x b ω
          then A * brownianPhi α a + B * brownianPsi α a
          else A * brownianPhi α b + B * brownianPsi α b)) =ᵐ[P]
      fun ω ↦ A * stoppedValueReal
          (fun (t : ℝ≥0) ω' ↦ Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω')) τ ω +
        B * stoppedValueReal
          (fun (t : ℝ≥0) ω' ↦ Real.exp (-α * (t : ℝ)) * brownianPsi α (x + W t ω')) τ ω := by
    filter_upwards [hfin, hhit_val] with ω hω hv
    cases hval : τ ω with
    | top => exact absurd hval hω.ne
    | coe v =>
      have huntop : (τ ω).untopD 0 = v := by rw [hval]; rfl
      rw [show (exitIntervalTime W x a b ω).untopD 0 = v from huntop] at hv
      rw [stoppedValueReal_coe _ τ hval, stoppedValueReal_coe _ τ hval, WithTop.untopD_coe, hv]
      split_ifs <;> ring
  rw [integral_congr_ae hae_eq, integral_add (hphi_os.1.const_mul A) (hpsi_os.1.const_mul B),
    integral_const_mul, integral_const_mul, hphi_os.2, hpsi_os.2]

/-- **Two-sided exact quadratic running + terminal exit cost identity**:
for `a ≤ x ≤ b`, `0 < α`, `0 ≤ lam`, and endpoint payoffs `va, vb : ℝ`, if `A, B : ℝ` satisfy
`A * φ_α(a) + B * ψ_α(a) = va - u(a)` and `A * φ_α(b) + B * ψ_α(b) = vb - u(b)`
(where `u = quadraticRunningCostPotential α lam`), then for `τ = exitIntervalTime W x a b`,
`E[∫_0^τ e^{-α s} λ (x + W_s)² ds + e^{-α τ} (va 1_{hit a} + vb 1_{hit b})]` equals
`u(x) + A φ_α(x) + B ψ_α(x)`. -/
theorem expected_twoSided_exit_cost
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) {va vb A B : ℝ}
    (hmatch_a : A * brownianPhi α a + B * brownianPsi α a =
      va - quadraticRunningCostPotential α lam a)
    (hmatch_b : A * brownianPhi α b + B * brownianPsi α b =
      vb - quadraticRunningCostPotential α lam b) :
    ∫ ω, ((∫ s in Set.Ioc (0 : ℝ) (((exitIntervalTime W x a b ω).untopD 0 : ℝ≥0) : ℝ),
        Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2) +
        Real.exp (-α * (((exitIntervalTime W x a b ω).untopD 0 : ℝ≥0) : ℝ)) *
          (if lowerHitTime W x a ω ≤ upperHitTime W x b ω then va else vb)) ∂P =
      quadraticRunningCostPotential α lam x +
        A * brownianPhi α x + B * brownianPsi α x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := exitIntervalTime W x a b
  let u := quadraticRunningCostPotential α lam
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_exitIntervalTime hW.adapted hcont x a b
  have hfin : ∀ᵐ ω ∂P, τ ω < ⊤ := ae_exitIntervalTime_lt_top hW hcont h0 hax
  let M_bd : ℝ := max |a| |b|
  have hN_os : Integrable (stoppedValueReal (quadraticPotentialMartingale α lam x W) τ) P ∧
      ∫ ω, stoppedValueReal (quadraticPotentialMartingale α lam x W) τ ω ∂P = u x := by
    have hM := martingale_quadraticPotentialMartingale hW hcont hα lam x
    have hMc : ∀ ω, Continuous (quadraticPotentialMartingale α lam x W · ω) := fun ω ↦
      continuous_quadraticPotentialMartingale α lam x (hcont ω)
    let K : ℝ := (lam / α ^ 2 + lam / α * M_bd ^ 2) + lam * M_bd ^ 2 / α
    have hsq_bd : ∀ y, a ≤ y → y ≤ b → y ^ 2 ≤ M_bd ^ 2 := fun y h1 h2 ↦ by
      have habs : |y| ≤ M_bd := abs_le.mpr
        ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
         by linarith [le_abs_self b, le_max_right |a| |b|]⟩
      nlinarith [sq_abs y, abs_nonneg y]
    have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        |quadraticPotentialMartingale α lam x W t ω| ≤ K :=
      Eventually.of_forall fun ω t ht ↦ by
        rw [abs_of_nonneg (quadraticPotentialMartingale_nonneg hα hlam x W t ω),
          quadraticPotentialMartingale_def]
        have hbds := exitIntervalTime_bounds_of_le (hcont ω) (h0 ω) hax hxb ht
        have hsq_t := hsq_bd _ hbds.1 hbds.2
        have hterm : Real.exp (-α * (t : ℝ)) * u (x + W t ω) ≤
            lam / α ^ 2 + lam / α * M_bd ^ 2 := by
          have hexp : Real.exp (-α * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
          have hu_le : u (x + W t ω) ≤ lam / α ^ 2 + lam / α * M_bd ^ 2 := by
            rw [show u (x + W t ω) = lam / α ^ 2 + lam / α * (x + W t ω) ^ 2 from rfl]
            have : 0 ≤ lam / α := div_nonneg hlam hα.le
            nlinarith
          nlinarith [quadraticRunningCostPotential_nonneg hα hlam (x + W t ω)]
        have hrun : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
            Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2 ≤ lam * M_bd ^ 2 / α := by
          have hint_f : IntegrableOn
              (fun s : ℝ ↦ Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2)
              (Set.Ioc (0 : ℝ) (t : ℝ)) :=
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).mul ((continuous_const.add
              ((hcont ω).comp continuous_real_toNNReal)).pow 2)).integrableOn_Ioc
          have hint_g : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s) * (lam * M_bd ^ 2))
              (Set.Ioc (0 : ℝ) (t : ℝ)) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).integrableOn_Ioc
          have hle1 : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
              Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2 ≤
              ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * s) * (lam * M_bd ^ 2) := by
            refine setIntegral_mono_on hint_f hint_g measurableSet_Ioc fun s hs ↦ ?_
            have hs_le : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω :=
              (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans ht
            have hs_bds := exitIntervalTime_bounds_of_le (hcont ω) (h0 ω) hax hxb hs_le
            have hsq_s := hsq_bd _ hs_bds.1 hs_bds.2
            have : 0 ≤ Real.exp (-α * s) * lam := mul_nonneg (Real.exp_pos _).le hlam
            nlinarith
          calc ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
                  Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2
              ≤ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * s) * (lam * M_bd ^ 2) := hle1
            _ = ((1 - Real.exp (-α * (t : ℝ))) / α) * (lam * M_bd ^ 2) := by
                rw [integral_mul_const, integral_exp_neg_Ioc_zero hα t]
            _ ≤ (1 / α) * (lam * M_bd ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * (t : ℝ))]) hα.le)
                  (mul_nonneg hlam (sq_nonneg _))
            _ = lam * M_bd ^ 2 / α := by ring
        linarith
    have h := integral_stoppedValueReal_eq_of_dominated hM hMc hτ_st hfin
      (fun T ↦ exists_integrable_bound_quadraticPotentialMartingale hW hcont hα lam x T)
      (integrable_const K) hdom
    refine ⟨h.1, h.2.trans ?_⟩
    have heq0 : (fun ω ↦ quadraticPotentialMartingale α lam x W 0 ω) = fun _ ↦ u x := by
      ext ω; simp [u, h0 ω]
    rw [heq0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hharm := expected_twoSided_exit_harmonic hW hcont h0 hα hax hxb A B
  have hharm_int : Integrable (fun ω ↦
      Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
        (if lowerHitTime W x a ω ≤ upperHitTime W x b ω
          then A * brownianPhi α a + B * brownianPsi α a
          else A * brownianPhi α b + B * brownianPsi α b)) P := by
    let C : ℝ := max |A * brownianPhi α a + B * brownianPsi α a|
      |A * brownianPhi α b + B * brownianPsi α b|
    have hτ_meas : Measurable τ := hτ_st.measurable'
    have hlo_meas : Measurable (lowerHitTime W x a) :=
      (isStoppingTime_lowerHitTime hW.adapted hcont x a).measurable'
    have hhi_meas : Measurable (upperHitTime W x b) :=
      (isStoppingTime_upperHitTime hW.adapted hcont x b).measurable'
    refine (integrable_const C).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        (NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0))).mul
        (measurable_const.ite (measurableSet_le hlo_meas hhi_meas)
          measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg ((τ ω).untopD 0)])
      split_ifs
      · exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans (le_max_left _ _)
      · exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans (le_max_right _ _)
  have hhit_val := ae_exitIntervalTime_pos_eq hW hcont h0 hax hxb
  have hsum_ae : (fun ω ↦
      (∫ s in Set.Ioc (0 : ℝ) (((τ ω).untopD 0 : ℝ≥0) : ℝ),
        Real.exp (-α * s) * lam * (x + W s.toNNReal ω) ^ 2) +
        Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          (if lowerHitTime W x a ω ≤ upperHitTime W x b ω then va else vb)) =ᵐ[P]
      fun ω ↦ stoppedValueReal (quadraticPotentialMartingale α lam x W) τ ω +
        Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          (if lowerHitTime W x a ω ≤ upperHitTime W x b ω
            then A * brownianPhi α a + B * brownianPsi α a
            else A * brownianPhi α b + B * brownianPsi α b) := by
    filter_upwards [hfin, hhit_val] with ω hω hv
    cases hval : τ ω with
    | top => exact absurd hval hω.ne
    | coe v =>
      have huntop : (τ ω).untopD 0 = v := by rw [hval]; rfl
      rw [show (exitIntervalTime W x a b ω).untopD 0 = v from huntop] at hv
      rw [stoppedValueReal_coe _ τ hval, quadraticPotentialMartingale_def, WithTop.untopD_coe, hv]
      split_ifs
      · rw [hmatch_a]; ring
      · rw [hmatch_b]; ring
  rw [integral_congr_ae hsum_ae, integral_add hN_os.1 hharm_int, hN_os.2, hharm]
  ring

/-! ### 3. Two-Stage Post-Exit Strong-Markov Cost Identities on Exit Events -/

/-- **Post-exit Laplace-transform identity on the upper-exit event**:
on `E = {¬ (lowerHitTime W x a ≤ upperHitTime W x b)}` (for `a ≤ x ≤ b` and `a' ≤ b`),
letting `σ = upperHitTime W x b` and `τ_post = postUpperLowerHitTime W x b a'`, we have
`∫_E e^{-α τ_post} dP = (φ_α(b) / φ_α(a')) * ∫_E e^{-α σ} dP`. -/
theorem setIntegral_exp_neg_mul_postUpperLowerHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α : ℝ} (hα : 0 < α)
    {a x b a' : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (ha'b : a' ≤ b) :
    ∫ ω in {ω | ¬ (lowerHitTime W x a ω ≤ upperHitTime W x b ω)},
        Real.exp (-α * (((postUpperLowerHitTime W x b a' ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      (brownianPhi α b / brownianPhi α a') *
        ∫ ω in {ω | ¬ (lowerHitTime W x a ω ≤ upperHitTime W x b ω)},
          Real.exp (-α * (((upperHitTime W x b ω).untopD 0 : ℝ≥0) : ℝ)) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ₀ := exitIntervalTime W x a b
  let σ := upperHitTime W x b
  let τp := postUpperLowerHitTime W x b a'
  let τ := fun ω ↦ max (σ₀ ω) (τp ω)
  let E : Set Ω := {ω | ¬ (lowerHitTime W x a ω ≤ upperHitTime W x b ω)}
  have hlo_st := isStoppingTime_lowerHitTime hW.adapted hcont x a
  have hhi_st := isStoppingTime_upperHitTime hW.adapted hcont x b
  have hσ₀_st : IsStoppingTime ℱ σ₀ := hlo_st.min hhi_st
  have hτ_st : IsStoppingTime ℱ τ :=
    hσ₀_st.max (isStoppingTime_postUpperLowerHitTime hW.adapted hcont x b a')
  have hE_st : MeasurableSet[hσ₀_st.measurableSpace] E :=
    (hlo_st.measurableSet_stopping_time_le_min hhi_st).compl
  have hE_m : MeasurableSet E := hσ₀_st.measurableSpace_le E hE_st
  have hE_eq : ∀ ω ∈ E, σ₀ ω = σ ω ∧ τ ω = τp ω := fun ω hω ↦ by
    have hlt : σ ω < lowerHitTime W x a ω := lt_of_not_ge hω
    have h1 : σ₀ ω = σ ω := min_eq_right hlt.le
    refine ⟨h1, ?_⟩
    dsimp only [τ]
    rw [h1, max_eq_right (upperHitTime_le_postUpperLowerHitTime W x b a' ω)]
  have hM := martingale_discountedBrownianPhi hW hα.le x
  have hMc : ∀ ω, Continuous (fun t : ℝ≥0 ↦
      Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) := fun ω ↦
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((continuous_brownianPhi α).comp (continuous_const.add (hcont ω)))
  have hloc : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
        |Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)| ≤ Z ω := fun T ↦ by
    obtain ⟨Z, hZ_int, hZ_bd⟩ :=
      exists_integrable_bound_exponentialMartingale hW hcont (-Real.sqrt (2 * α)) T
    refine ⟨fun ω ↦ brownianPhi α x * Z ω, hZ_int.const_mul _, hZ_bd.mono fun ω hω t ht ↦ ?_⟩
    rw [discountedBrownianPhi_eq_mul_exponentialMartingale hα.le x W t ω,
      abs_mul, abs_of_pos (brownianPhi_pos α x)]
    exact mul_le_mul_of_nonneg_left (hω t ht) (brownianPhi_pos α x).le
  have hfin_τp : ∀ᵐ ω ∂P, τp ω < ⊤ := ae_postUpperLowerHitTime_lt_top hW hcont h0 hxb a'
  have hfin_E : ∀ᵐ ω ∂(P.restrict E), τ ω < ⊤ := by
    rw [ae_restrict_iff' hE_m]
    exact hfin_τp.mono fun ω hω hmem ↦ (hE_eq ω hmem).2.symm ▸ hω
  have hdom_E : ∀ᵐ ω ∂(P.restrict E), ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      |Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)| ≤ brownianPhi α (min a a') := by
    rw [ae_restrict_iff' hE_m]
    refine Eventually.of_forall fun ω hmem t ht ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (brownianPhi_pos α _)]
    have hge : min a a' ≤ x + W t ω := by
      by_cases hle : (t : WithTop ℝ≥0) ≤ σ₀ ω
      · exact (min_le_left a a').trans
          (exitIntervalTime_bounds_of_le (hcont ω) (h0 ω) hax hxb hle).1
      · have hgt : σ ω ≤ (t : WithTop ℝ≥0) := (hE_eq ω hmem).1 ▸ (le_of_not_ge hle)
        have hle' : (t : WithTop ℝ≥0) ≤ τp ω := (hE_eq ω hmem).2 ▸ ht
        exact (min_le_right a a').trans
          (le_add_of_le_postUpperLowerHitTime (hcont ω) (h0 ω) hxb ha'b hgt hle')
    have hφ_le : brownianPhi α (x + W t ω) ≤ brownianPhi α (min a a') :=
      (strictAnti_brownianPhi hα).antitone hge
    have hexp : Real.exp (-α * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    nlinarith [brownianPhi_pos α (x + W t ω), brownianPhi_pos α (min a a')]
  have hos := setIntegral_stoppedValueReal_eq_of_le_of_dominated hM hMc hσ₀_st hτ_st
    (fun _ ↦ le_max_left _ _) hE_st hfin_E hloc (integrable_const _) hdom_E
  have hLHS : stoppedValueReal
        (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) τ =ᵐ[P.restrict E]
      fun ω ↦ Real.exp (-α * (((τp ω).untopD 0 : ℝ≥0) : ℝ)) * brownianPhi α a' := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hE_m]
    refine hfin_τp.mono fun ω hω hmem ↦ ?_
    have hτeq : τ ω = τp ω := (hE_eq ω hmem).2
    cases hval : τp ω with
    | top => exact absurd hval hω.ne
    | coe v =>
      have hspec := (postUpperLowerHitTime_spec_of_lt_top (hcont ω) (h0 ω) hxb ha'b hω).1
      have huntop : (τp ω).untopD 0 = v := by rw [hval]; rfl
      rw [huntop] at hspec
      rw [stoppedValueReal_coe _ τ (hτeq.trans hval), WithTop.untopD_coe, hspec]
  have hRHS : stoppedValueReal
        (fun (t : ℝ≥0) ω ↦ Real.exp (-α * (t : ℝ)) * brownianPhi α (x + W t ω)) σ₀ =ᵐ[P.restrict E]
      fun ω ↦ Real.exp (-α * (((σ ω).untopD 0 : ℝ≥0) : ℝ)) * brownianPhi α b := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hE_m]
    refine (ae_upperHitTime_lt_top hW hcont h0 hxb).mono fun ω hω hmem ↦ ?_
    have hσeq : σ₀ ω = σ ω := (hE_eq ω hmem).1
    cases hval : σ ω with
    | top => exact absurd hval hω.ne
    | coe v =>
      have hspec := (upperHitTime_spec_of_lt_top (hcont ω) (h0 ω) hxb hω).1
      have huntop : (σ ω).untopD 0 = v := by rw [hval]; rfl
      rw [huntop] at hspec
      rw [stoppedValueReal_coe _ σ₀ (hσeq.trans hval), WithTop.untopD_coe, hspec]
  have heq := hos.2.2
  rw [integral_congr_ae hLHS, integral_congr_ae hRHS, integral_mul_const, integral_mul_const] at heq
  have hφ_ne : brownianPhi α a' ≠ 0 := (brownianPhi_pos α a').ne'
  rw [div_mul_eq_mul_div, eq_div_iff hφ_ne]
  exact heq.trans (mul_comm _ _)

/-- General set-integral identity for the discounted quadratic running cost between two ordered
stopping times `σ₀ ≤ τ` on an `hσ₀`-measurable event `E` where `z + W` hits deterministic levels
`v₁` at `σ₀` and `v₂` at `τ`. -/
private lemma setIntegral_quadratic_running_cost_between
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (z v₁ v₂ : ℝ)
    {σ₀ τ : Ω → WithTop ℝ≥0} (hσ₀_st : IsStoppingTime ℱ σ₀) (hτ_st : IsStoppingTime ℱ τ)
    (hστ : ∀ ω, σ₀ ω ≤ τ ω) {E : Set Ω} (hE_st : MeasurableSet[hσ₀_st.measurableSpace] E)
    (hfin_σ : ∀ᵐ ω ∂(P.restrict E), σ₀ ω < ⊤) (hfin_τ : ∀ᵐ ω ∂(P.restrict E), τ ω < ⊤)
    (hhit_σ : ∀ᵐ ω ∂(P.restrict E), z + W ((σ₀ ω).untopD 0) ω = v₁)
    (hhit_τ : ∀ᵐ ω ∂(P.restrict E), z + W ((τ ω).untopD 0) ω = v₂) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc (((σ₀ ω).untopD 0 : ℝ≥0) : ℝ) (((τ ω).untopD 0 : ℝ≥0) : ℝ),
        Real.exp (-α * s) * lam * (z + W s.toNNReal ω) ^ 2) (P.restrict E) ∧
    ∫ ω in E, (∫ s in Set.Ioc (((σ₀ ω).untopD 0 : ℝ≥0) : ℝ) (((τ ω).untopD 0 : ℝ≥0) : ℝ),
        Real.exp (-α * s) * lam * (z + W s.toNNReal ω) ^ 2) ∂P =
      (∫ ω in E, Real.exp (-α * (((σ₀ ω).untopD 0 : ℝ≥0) : ℝ)) *
          quadraticRunningCostPotential α lam v₁ ∂P) -
        ∫ ω in E, Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) *
          quadraticRunningCostPotential α lam v₂ ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let u := quadraticRunningCostPotential α lam
  let capσ : ℕ → Ω → ℝ≥0 := fun k ω ↦ (min (σ₀ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA
  let capτ : ℕ → Ω → ℝ≥0 := fun k ω ↦ (min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA
  let termσ : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-α * (capσ k ω : ℝ)) * u (z + W (capσ k ω) ω)
  let termτ : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-α * (capτ k ω : ℝ)) * u (z + W (capτ k ω) ω)
  let run0σ : ℕ → Ω → ℝ := fun k ω ↦
    ∫ s in Set.Ioc (0 : ℝ) (capσ k ω : ℝ), Real.exp (-α * s) * lam * (z + W s.toNNReal ω) ^ 2
  let runDiff : ℕ → Ω → ℝ := fun k ω ↦
    ∫ s in Set.Ioc (capσ k ω : ℝ) (capτ k ω : ℝ),
      Real.exp (-α * s) * lam * (z + W s.toNNReal ω) ^ 2
  have hcap_le : ∀ k ω, capσ k ω ≤ capτ k ω := fun k ω ↦
    WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
      (min_le_min_right _ (hστ ω))
  have hrun_split : ∀ k ω,
      (∫ s in Set.Ioc (0 : ℝ) (capτ k ω : ℝ),
        Real.exp (-α * s) * lam * (z + W s.toNNReal ω) ^ 2) = run0σ k ω + runDiff k ω := by
    intro k ω
    have hf_cont : Continuous (fun s : ℝ ↦ Real.exp (-α * s) * lam * (z + W s.toNNReal ω) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
        ((continuous_const.add ((hcont ω).comp continuous_real_toNNReal)).pow 2)
    have h1 := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (d := (capτ k ω : ℝ))
      (le_refl (capσ k ω : ℝ))) measurableSet_Ioc (hf_cont.integrableOn_Ioc (μ := volume))
      (hf_cont.integrableOn_Ioc (μ := volume))
    rw [Set.Ioc_union_Ioc_eq_Ioc (capσ k ω).coe_nonneg (NNReal.coe_le_coe.mpr (hcap_le k ω))] at h1
    exact h1
  have hopt : ∀ k : ℕ, Integrable (fun ω ↦ termτ k ω + (run0σ k ω + runDiff k ω)) (P.restrict E) ∧
      Integrable (fun ω ↦ termσ k ω + run0σ k ω) (P.restrict E) ∧
      ∫ ω in E, (termτ k ω + (run0σ k ω + runDiff k ω)) ∂P =
        ∫ ω in E, (termσ k ω + run0σ k ω) ∂P := fun k ↦ by
    obtain ⟨Z, hZ_int, hZ_bd⟩ :=
      exists_integrable_bound_quadraticPotentialMartingale hW hcont hα lam z (k : ℝ≥0)
    have hs := setIntegral_stoppedValue_min_eq_of_le_of_dominated
      (martingale_quadraticPotentialMartingale hW hcont hα lam z)
      (fun ω ↦ continuous_quadraticPotentialMartingale α lam z (hcont ω))
      hσ₀_st hτ_st hστ (k : ℝ≥0) hZ_int hZ_bd hE_st
    have heq_τ : stoppedValue (quadraticPotentialMartingale α lam z W)
          (fun ω ↦ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) =
        fun ω ↦ termτ k ω + (run0σ k ω + runDiff k ω) := by
      ext ω; simp only [stoppedValue, quadraticPotentialMartingale_def]; rw [hrun_split k ω]
    have heq_σ : stoppedValue (quadraticPotentialMartingale α lam z W)
          (fun ω ↦ min (σ₀ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) =
        fun ω ↦ termσ k ω + run0σ k ω := by
      ext ω; rfl
    rw [heq_τ, heq_σ] at hs
    exact hs
  have htermσ_all := tendsto_setIntegral_capped_term hW hα hlam z v₁ hσ₀_st hfin_σ hhit_σ
  have htermτ_all := tendsto_setIntegral_capped_term hW hα hlam z v₂ hτ_st hfin_τ hhit_τ
  have htermσ_int : ∀ k : ℕ, Integrable (termσ k) (P.restrict E) := htermσ_all.1
  have htermτ_int : ∀ k : ℕ, Integrable (termτ k) (P.restrict E) := htermτ_all.1
  have hrun0σ_int : ∀ k : ℕ, Integrable (run0σ k) (P.restrict E) := fun k ↦
    ((hopt k).2.1.sub (htermσ_int k)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hrunDiff_int : ∀ k : ℕ, Integrable (runDiff k) (P.restrict E) := fun k ↦
    (((hopt k).1.sub (htermτ_int k)).sub (hrun0σ_int k)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hrunDiff_nn : ∀ k ω, 0 ≤ runDiff k ω := fun k ω ↦
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le hlam) (sq_nonneg _)
  have hrunDiff_eq_k : ∀ k : ℕ, ∫ ω in E, runDiff k ω ∂P =
      (∫ ω in E, termσ k ω ∂P) - ∫ ω in E, termτ k ω ∂P := fun k ↦ by
    have h := (hopt k).2.2
    have hsum_int : Integrable (fun ω ↦ run0σ k ω + runDiff k ω) (P.restrict E) :=
      (hrun0σ_int k).add (hrunDiff_int k)
    rw [integral_add (htermτ_int k) hsum_int, integral_add (hrun0σ_int k) (hrunDiff_int k),
      integral_add (htermσ_int k) (hrun0σ_int k)] at h
    linarith
  let L : ℝ := (∫ ω in E, Real.exp (-α * (((σ₀ ω).untopD 0 : ℝ≥0) : ℝ)) * u v₁ ∂P) -
    ∫ ω in E, Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * u v₂ ∂P
  have hrunDiff_lim : Tendsto (fun k : ℕ ↦ ∫ ω in E, runDiff k ω ∂P) atTop (𝓝 L) := by
    simp_rw [hrunDiff_eq_k]; exact htermσ_all.2.sub htermτ_all.2
  have hrunDiff_mono : ∀ ω, Monotone (fun k ↦ runDiff k ω) := fun ω j k hjk ↦ by
    by_cases hle : σ₀ ω ≤ ((j : ℝ≥0) : WithTop ℝ≥0)
    · have hle_k : σ₀ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0) :=
        hle.trans (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hjk))
      have hcapσ_eq : capσ j ω = capσ k ω := by
        dsimp only [capσ]; rw [min_eq_left hle, min_eq_left hle_k]
      have hcapτ_le : capτ j ω ≤ capτ k ω :=
        WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
          (min_le_min_left _ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hjk)))
      dsimp only [runDiff]
      rw [hcapσ_eq]
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun s ↦
          mul_nonneg (mul_nonneg (Real.exp_pos _).le hlam) (sq_nonneg _))
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hcapτ_le)))
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).mul ((continuous_const.add
        ((hcont ω).comp continuous_real_toNNReal)).pow 2)).integrableOn_Ioc
    · have hlt_σ : ((j : ℝ≥0) : WithTop ℝ≥0) < σ₀ ω := lt_of_not_ge hle
      have hlt_τ : ((j : ℝ≥0) : WithTop ℝ≥0) < τ ω := hlt_σ.trans_le (hστ ω)
      have hcap_eq : capσ j ω = capτ j ω := by
        dsimp only [capσ, capτ]; rw [min_eq_right hlt_σ.le, min_eq_right hlt_τ.le]
      dsimp only [runDiff]; rw [hcap_eq, Set.Ioc_self, setIntegral_empty]; exact hrunDiff_nn k ω
  have hrunDiff_pt : ∀ᵐ ω ∂(P.restrict E), Tendsto (fun k : ℕ ↦ runDiff k ω) atTop
      (𝓝 (∫ s in Set.Ioc (((σ₀ ω).untopD 0 : ℝ≥0) : ℝ) (((τ ω).untopD 0 : ℝ≥0) : ℝ),
        Real.exp (-α * s) * lam * (z + W s.toNNReal ω) ^ 2)) := by
    filter_upwards [hfin_σ, hfin_τ] with ω hσ_lt hτ_lt
    cases h1 : σ₀ ω with
    | top => exact absurd h1 hσ_lt.ne
    | coe s =>
      cases h2 : τ ω with
      | top => exact absurd h2 hτ_lt.ne
      | coe t =>
        refine tendsto_atTop_of_eventually_const (i₀ := max ⌈(s : ℝ)⌉₊ ⌈(t : ℝ)⌉₊) fun k hk ↦ ?_
        have hsk : s ≤ (k : ℝ≥0) := NNReal.coe_le_coe.mp
          ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hk))
        have htk : t ≤ (k : ℝ≥0) := NNReal.coe_le_coe.mp
          ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk))
        have hcσ : capσ k ω = s := by
          dsimp only [capσ]; rw [h1, min_eq_left (WithTop.coe_le_coe.mpr hsk)]; rfl
        have hcτ : capτ k ω = t := by
          dsimp only [capτ]; rw [h2, min_eq_left (WithTop.coe_le_coe.mpr htk)]; rfl
        simp only [runDiff, hcσ, hcτ, WithTop.untopD_coe]
  have hrunDiff_bdd : ∀ k : ℕ, ∫ ω in E, runDiff k ω ∂P ≤ L := fun k ↦
    ge_of_tendsto hrunDiff_lim (eventually_atTop.mpr ⟨k, fun j hj ↦
      integral_mono (hrunDiff_int k) (hrunDiff_int j) (fun ω ↦ hrunDiff_mono ω hj)⟩)
  have hmct := integrable_and_tendsto_integral_of_monotone_nonneg hrunDiff_int hrunDiff_nn
    hrunDiff_mono hrunDiff_pt hrunDiff_bdd
  exact ⟨hmct.1, tendsto_nhds_unique hmct.2 hrunDiff_lim⟩

/-- **Two-stage post-exit quadratic running + terminal cost identity on the upper-exit event**:
for `0 < α`, `0 ≤ lam`, `a ≤ x ≤ b`, `a' ≤ b`, shift `c : ℝ`, and any terminal value `vTerm : ℝ`,
on `E = {¬ (lowerHitTime W x a ≤ upperHitTime W x b)}` with `σ = upperHitTime W x b` and
`τ_post = postUpperLowerHitTime W x b a'`, the post-exit running cost `∫_σ^{τ_post}` is integrable
on `P|_E` and
`∫_E (∫_σ^{τ_post} e^{-α s} λ (x - c + W_s)² ds + e^{-α τ_post} vTerm) dP =
 ∫_E e^{-α σ} (u(b - c) + (vTerm - u(a' - c)) / φ_α(a' - c) * φ_α(b - c)) dP`. -/
theorem setIntegral_postUpperHit_quadratic_cost
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    {a x b a' : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (ha'b : a' ≤ b) (c vTerm : ℝ) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc (((upperHitTime W x b ω).untopD 0 : ℝ≥0) : ℝ)
        (((postUpperLowerHitTime W x b a' ω).untopD 0 : ℝ≥0) : ℝ),
        Real.exp (-α * s) * lam * (x - c + W s.toNNReal ω) ^ 2)
      (P.restrict {ω | ¬ (lowerHitTime W x a ω ≤ upperHitTime W x b ω)}) ∧
    ∫ ω in {ω | ¬ (lowerHitTime W x a ω ≤ upperHitTime W x b ω)},
        ((∫ s in Set.Ioc (((upperHitTime W x b ω).untopD 0 : ℝ≥0) : ℝ)
            (((postUpperLowerHitTime W x b a' ω).untopD 0 : ℝ≥0) : ℝ),
            Real.exp (-α * s) * lam * (x - c + W s.toNNReal ω) ^ 2) +
          Real.exp (-α * (((postUpperLowerHitTime W x b a' ω).untopD 0 : ℝ≥0) : ℝ)) *
            vTerm) ∂P =
      ∫ ω in {ω | ¬ (lowerHitTime W x a ω ≤ upperHitTime W x b ω)},
        Real.exp (-α * (((upperHitTime W x b ω).untopD 0 : ℝ≥0) : ℝ)) *
          (quadraticRunningCostPotential α lam (b - c) +
            (vTerm - quadraticRunningCostPotential α lam (a' - c)) /
              brownianPhi α (a' - c) * brownianPhi α (b - c)) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ₀ := exitIntervalTime W x a b
  let σ := upperHitTime W x b
  let τp := postUpperLowerHitTime W x b a'
  let τ := fun ω ↦ max (σ₀ ω) (τp ω)
  let E : Set Ω := {ω | ¬ (lowerHitTime W x a ω ≤ upperHitTime W x b ω)}
  have hlo_st := isStoppingTime_lowerHitTime hW.adapted hcont x a
  have hhi_st := isStoppingTime_upperHitTime hW.adapted hcont x b
  have hσ₀_st : IsStoppingTime ℱ σ₀ := hlo_st.min hhi_st
  have hτp_st : IsStoppingTime ℱ τp := isStoppingTime_postUpperLowerHitTime hW.adapted hcont x b a'
  have hτ_st : IsStoppingTime ℱ τ := hσ₀_st.max hτp_st
  have hE_st : MeasurableSet[hσ₀_st.measurableSpace] E :=
    (hlo_st.measurableSet_stopping_time_le_min hhi_st).compl
  have hE_m : MeasurableSet E := hσ₀_st.measurableSpace_le E hE_st
  have hE_eq : ∀ ω ∈ E, σ₀ ω = σ ω ∧ τ ω = τp ω := fun ω hω ↦ by
    have h1 : σ₀ ω = σ ω := min_eq_right (lt_of_not_ge hω).le
    refine ⟨h1, ?_⟩
    dsimp only [τ]; rw [h1, max_eq_right (upperHitTime_le_postUpperLowerHitTime W x b a' ω)]
  have hfin_σ : ∀ᵐ ω ∂(P.restrict E), σ₀ ω < ⊤ := by
    rw [ae_restrict_iff' hE_m]
    exact (ae_upperHitTime_lt_top hW hcont h0 hxb).mono fun ω hω hmem ↦ (hE_eq ω hmem).1.symm ▸ hω
  have hfin_τ : ∀ᵐ ω ∂(P.restrict E), τ ω < ⊤ := by
    rw [ae_restrict_iff' hE_m]
    exact (ae_postUpperLowerHitTime_lt_top hW hcont h0 hxb a').mono fun ω hω hmem ↦
      (hE_eq ω hmem).2.symm ▸ hω
  have hhit_σ : ∀ᵐ ω ∂(P.restrict E), (x - c) + W ((σ₀ ω).untopD 0) ω = b - c := by
    rw [ae_restrict_iff' hE_m]
    exact (ae_upperHitTime_lt_top hW hcont h0 hxb).mono fun ω hω hmem ↦ by
      rw [(hE_eq ω hmem).1]; linarith [(upperHitTime_spec_of_lt_top (hcont ω) (h0 ω) hxb hω).1]
  have hhit_τ : ∀ᵐ ω ∂(P.restrict E), (x - c) + W ((τ ω).untopD 0) ω = a' - c := by
    rw [ae_restrict_iff' hE_m]
    exact (ae_postUpperLowerHitTime_lt_top hW hcont h0 hxb a').mono fun ω hω hmem ↦ by
      rw [(hE_eq ω hmem).2]
      linarith [(postUpperLowerHitTime_spec_of_lt_top (hcont ω) (h0 ω) hxb ha'b hω).1]
  have hrun := setIntegral_quadratic_running_cost_between hW hcont hα hlam (x - c) (b - c) (a' - c)
    hσ₀_st hτ_st (fun _ ↦ le_max_left _ _) hE_st hfin_σ hfin_τ hhit_σ hhit_τ
  have hrun_congr : (fun ω ↦ ∫ s in Set.Ioc (((σ₀ ω).untopD 0 : ℝ≥0) : ℝ)
        (((τ ω).untopD 0 : ℝ≥0) : ℝ), Real.exp (-α * s) * lam * (x - c + W s.toNNReal ω) ^ 2)
      =ᵐ[P.restrict E] (fun ω ↦ ∫ s in Set.Ioc (((σ ω).untopD 0 : ℝ≥0) : ℝ)
        (((τp ω).untopD 0 : ℝ≥0) : ℝ), Real.exp (-α * s) * lam * (x - c + W s.toNNReal ω) ^ 2) := by
    rw [EventuallyEq, ae_restrict_iff' hE_m]
    exact Eventually.of_forall fun ω hmem ↦ by rw [(hE_eq ω hmem).1, (hE_eq ω hmem).2]
  have hrun_int := hrun.1.congr hrun_congr
  have hrun_eq : ∫ ω in E, (∫ s in Set.Ioc (((σ ω).untopD 0 : ℝ≥0) : ℝ)
        (((τp ω).untopD 0 : ℝ≥0) : ℝ), Real.exp (-α * s) * lam * (x - c + W s.toNNReal ω) ^ 2) ∂P =
      (∫ ω in E, Real.exp (-α * (((σ ω).untopD 0 : ℝ≥0) : ℝ)) *
          quadraticRunningCostPotential α lam (b - c) ∂P) -
        ∫ ω in E, Real.exp (-α * (((τp ω).untopD 0 : ℝ≥0) : ℝ)) *
          quadraticRunningCostPotential α lam (a' - c) ∂P := by
    rw [← integral_congr_ae hrun_congr, hrun.2]
    congr 1
    · exact setIntegral_congr_fun hE_m fun ω hmem ↦ by rw [(hE_eq ω hmem).1]
    · exact setIntegral_congr_fun hE_m fun ω hmem ↦ by rw [(hE_eq ω hmem).2]
  have hphi_ratio : brownianPhi α b / brownianPhi α a' =
      brownianPhi α (b - c) / brownianPhi α (a' - c) := by
    rw [brownianPhi_def, brownianPhi_def, brownianPhi_def, brownianPhi_def,
      ← Real.exp_sub, ← Real.exp_sub]
    congr 1; ring
  have hlap := setIntegral_exp_neg_mul_postUpperLowerHitTime hW hcont h0 hα hax hxb ha'b
  rw [hphi_ratio] at hlap
  refine ⟨hrun_int, ?_⟩
  rw [integral_add hrun_int (integrable_exp_neg_mul_const hα hτp_st.measurable' vTerm), hrun_eq,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const, hlap]
  ring

end ExitCostIdentities

end ProbabilityTheory
