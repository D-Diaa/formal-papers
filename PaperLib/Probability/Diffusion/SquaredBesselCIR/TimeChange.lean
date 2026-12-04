module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.Defs

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Exponential Time-Change Isomorphism Between Squared Bessel and CIR Diffusions

This module proves that rescaling a $\delta$-dimensional squared Bessel process
($\mathrm{BESQ}^\delta$) with $\delta = 4a / c^2$ ($a \ge 0, b \ne 0, c > 0$) by $e^{bt}$ along the
deterministic exponential clock $C_{b,c}(t) = \frac{c^2}{4b}(1 - e^{-bt})$ produces a
Cox–Ingersoll–Ross ($\mathrm{CIR}$) diffusion driven by the Lévy-verified time-changed Brownian
motion, and constructs explicit `[Nontrivial]` Wiener-space witnesses (`Y_t = W_t^2` and
`X_t = e^{-t} Y_{C_{-1,1}(t)}`) showing that neither SDE predicate is vacuous or drift-insensitive.

## Main declarations

* `ProbabilityTheory.isCIRProcess_of_isSquaredBesselProcess`: space-time rescaling theorem sending
  $\mathrm{BESQ}^{4a/c^2}$ to $\mathrm{CIR}(a, b, c)$.
* `ProbabilityTheory.exists_nontrivial_squaredBessel_and_cir_witness`: constructive Wiener-space
  existence and non-degeneracy witness for `IsSquaredBesselProcess` and `IsCIRProcess`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stochastic-integral time-change substitution helpers -/

section SubstitutionHelpers

private lemma eLpNorm_mul_left_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f g : α → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (hfg : AEStronglyMeasurable (fun x ↦ f x * g x) μ) :
    eLpNorm (fun x ↦ f x * g x) 2 μ ≤ ENNReal.ofReal C * eLpNorm g 2 μ := by
  rw [show ENNReal.ofReal C * eLpNorm g 2 μ = eLpNorm (C • g) 2 μ by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC]]
  refine eLpNorm_mono_ae hfg (.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)

private lemma simpleHolding_max_left {Ω : Type*} (u₁ : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ)
    (b : ℕ → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    simpleHolding (fun j ↦ max u₁ (τ j)) n b s ω =
      if u₁ < s then simpleHolding τ n b s ω else 0 := by
  simp only [simpleHolding_def]
  by_cases hus : u₁ < s
  · rw [ite_eq_left hus]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmem :
        s ∈ Set.Ioc (max u₁ (τ j)) (max u₁ (τ (j + 1))) ↔ s ∈ Set.Ioc (τ j) (τ (j + 1)) := by
      simp only [Set.mem_Ioc, max_lt_iff, le_max_iff, hus, true_and, not_le_of_gt hus, false_or]
    by_cases h : s ∈ Set.Ioc (τ j) (τ (j + 1))
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (fun hc ↦ h (hmem.mp hc)), indicator_of_notMem h]
  · rw [ite_eq_right hus]
    exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
      (fun (hc : s ∈ Set.Ioc _ _) ↦ hus ((le_max_left u₁ (τ j)).trans_lt hc.1)) _

private lemma isStronglyPredictable_indicator_Ioi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (u₁ : ℝ≥0) {a : Ω → ℝ} (ha_sm : StronglyMeasurable[ℱ u₁] a) :
    IsStronglyPredictable ℱ (fun s ω ↦ if u₁ < s then a ω else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  change MeasurableSet ((fun p : ℝ≥0 × Ω ↦ if u₁ < p.1 then a p.2 else 0) ⁻¹' B)
  by_cases h0 : (0 : ℝ) ∈ B
  · have hpre : (fun p : ℝ≥0 × Ω ↦ if u₁ < p.1 then a p.2 else 0) ⁻¹' B =
        (Set.Ioi u₁ ×ˢ (a ⁻¹' B)ᶜ)ᶜ := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi, not_and,
        Classical.not_not]
      by_cases hus : u₁ < s <;> simp [hus, h0]
    rw [hpre]
    exact (MeasureTheory.measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := u₁)
      (ha_sm.measurable hB).compl).compl
  · have hpre : (fun p : ℝ≥0 × Ω ↦ if u₁ < p.1 then a p.2 else 0) ⁻¹' B =
        Set.Ioi u₁ ×ˢ (a ⁻¹' B) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi]
      by_cases hus : u₁ < s <;> simp [hus, h0]
    rw [hpre]
    exact MeasureTheory.measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := u₁) (ha_sm.measurable hB)

private lemma brownianIntegrable_indicator_Ioc_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {u₁ u₂ : ℝ≥0} {a : Ω → ℝ} (ha_sm : StronglyMeasurable[ℱ u₁] a)
    {C : ℝ} (ha_bdd : ∀ ω, |a ω| ≤ C) {K : ℝ≥0 → Ω → ℝ} (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Set.Ioc u₁ u₂ then a ω * K s ω else 0) := by
  let C' : ℝ := max C 0
  have hC0 : 0 ≤ C' := le_max_right C 0
  have ha_bdd' : ∀ ω, |a ω| ≤ C' := fun ω ↦ (ha_bdd ω).trans (le_max_left C 0)
  have ha_pred := isStronglyPredictable_indicator_Ioi u₁ ha_sm
  have hK_cut := hK.ite_le_const u₂
  have heq : (fun s ω ↦ if s ∈ Set.Ioc u₁ u₂ then a ω * K s ω else 0) =
      fun s ω ↦ (if u₁ < s then a ω else 0) * (if s ≤ u₂ then K s ω else 0) := by
    ext s ω
    by_cases h1 : u₁ < s <;> by_cases h2 : s ≤ u₂ <;> simp [Set.mem_Ioc, h1, h2]
  rw [heq]
  refine ⟨ha_pred.mul hK_cut.isStronglyPredictable, fun T ↦ ?_⟩
  refine ((hK_cut.memLp T).const_mul C').mono (((ha_pred.mul hK_cut.isStronglyPredictable).mono
    ℱ.predictable_le_prod).aestronglyMeasurable) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  by_cases h1 : u₁ < s
  · rw [ite_eq_left h1]; exact mul_le_mul_of_nonneg_right (ha_bdd' ω) (abs_nonneg _)
  · rw [ite_eq_right h1, abs_zero, zero_mul]; positivity

private lemma itoIntegral_mul_left_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {u₁ t : ℝ≥0} {a : Ω → ℝ} (ha_sm : StronglyMeasurable[ℱ u₁] a) {C : ℝ}
    (ha_bdd : ∀ ω, |a ω| ≤ C) {K : ℝ≥0 → Ω → ℝ} (hK : BrownianIntegrable ℱ P K)
    (hK_supp : ∀ s ω, s ≤ u₁ → K s ω = 0) :
    hW.itoIntegral (fun s ω ↦ a ω * K s ω) t =ᵐ[P] fun ω ↦ a ω * hW.itoIntegral K t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let C' : ℝ := max C 0
  have hC0 : 0 ≤ C' := le_max_right C 0
  have ha_bdd' : ∀ ω, |a ω| ≤ C' := fun ω ↦ (ha_bdd ω).trans (le_max_left C 0)
  have ha_pred := isStronglyPredictable_indicator_Ioi u₁ ha_sm
  have haK_eq : (fun s ω ↦ a ω * K s ω) = fun s ω ↦ (if u₁ < s then a ω else 0) * K s ω := by
    ext s ω
    by_cases hus : u₁ < s
    · rw [ite_eq_left hus]
    · rw [ite_eq_right hus, zero_mul, hK_supp s ω (not_lt.mp hus), mul_zero]
  have haK_pred : IsStronglyPredictable ℱ (fun s ω ↦ a ω * K s ω) := by
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦ a ω * K s ω)
    rw [haK_eq]
    exact ha_pred.mul hK.isStronglyPredictable
  have haK_bi : BrownianIntegrable ℱ P (fun s ω ↦ a ω * K s ω) := by
    refine ⟨haK_pred, fun T ↦ ?_⟩
    refine ((hK.memLp T).const_mul C').mono ((haK_pred.mono
      ℱ.predictable_le_prod).aestronglyMeasurable) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (ha_bdd' ω) (abs_nonneg _)
  obtain ⟨n, τ, b, K₀, _, hτ, hb_sm, hb_bdd, herr⟩ := hK.exists_seq_simpleHolding_tendsto_eLpNorm
  let τ' : ℕ → ℕ → ℝ≥0 := fun m j ↦ max u₁ (τ m j)
  have hτ' : ∀ m, MonotoneOn (τ' m) (Set.Iic (n m)) :=
    fun m _ hi _ hj hij ↦ max_le_max_left u₁ ((hτ m).monotoneOn hi hj hij)
  have hb'_sm : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ' m j)] (b m j) :=
    fun m j hj ↦ (hb_sm m j hj).mono (ℱ.mono (le_max_right u₁ (τ m j)))
  have hb'_lp : ∀ m j, j < n m → MemLp (b m j) 2 P := fun m j hj ↦
    MemLp.of_bound ((hb'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable (C' + |K₀ m| + 1)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hb_bdd m j hj ω).trans (by linarith [le_abs_self (K₀ m)]))
  have hab_sm : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ' m j)] (fun ω ↦ a ω * b m j ω) :=
    fun m j hj ↦ (ha_sm.mono (ℱ.mono (le_max_left u₁ (τ m j)))).mul (hb'_sm m j hj)
  have hab_lp : ∀ m j, j < n m → MemLp (fun ω ↦ a ω * b m j ω) 2 P := fun m j hj ↦
    MemLp.of_bound ((hab_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable
      (C' * (C' + |K₀ m| + 1)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ha_bdd' ω)
          ((hb_bdd m j hj ω).trans (by linarith [le_abs_self (K₀ m)])) (abs_nonneg _) hC0)
  have herr1 : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ' m) (n m) (b m) p.1 p.2 - K p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr t)
      (fun _ ↦ zero_le) fun m ↦ eLpNorm_mono_ae
        (((brownianIntegrable_simpleHolding (hb'_sm m) (hb'_lp m)).memLp_timeMeasure t).sub
          (hK.memLp_timeMeasure t)).aestronglyMeasurable
        (.of_forall fun p : ℝ≥0 × Ω ↦ ?_)
    rcases p with ⟨s, ω⟩
    dsimp only [Pi.sub_apply, Function.uncurry_apply_pair]
    rw [simpleHolding_max_left]
    by_cases hus : u₁ < s
    · rw [ite_eq_left hus]
    · rw [ite_eq_right hus, hK_supp s ω (not_lt.mp hus), sub_zero, Real.norm_eq_abs, abs_zero,
        Real.norm_eq_abs]
      exact abs_nonneg _
  have herr2 : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ' m) (n m) (fun j ω ↦ a ω * b m j ω) p.1 p.2 - a p.2 * K p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have herr1_mul : Tendsto (fun m ↦ ENNReal.ofReal C' * eLpNorm
        (fun p ↦ simpleHolding (τ' m) (n m) (b m) p.1 p.2 - K p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul herr1 (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr1_mul
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hmul_hold :
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (fun j ω ↦ a ω * b m j ω)
          p.1 p.2 - a p.2 * K p.1 p.2) =
        fun p : ℝ≥0 × Ω ↦ a p.2 * (simpleHolding (τ' m) (n m) (b m) p.1 p.2 - K p.1 p.2) := by
      ext ⟨s, ω⟩
      simp only [simpleHolding_def]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : s ∈ Set.Ioc (τ' m j) (τ' m (j + 1)) <;> simp [h]
    rw [hmul_hold]
    exact eLpNorm_mul_left_le (fun p : ℝ≥0 × Ω ↦ a p.2)
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (b m) p.1 p.2 - K p.1 p.2)
      hC0 (fun p ↦ ha_bdd' p.2)
      (hmul_hold ▸
        (((brownianIntegrable_simpleHolding (hab_sm m) (hab_lp m)).memLp_timeMeasure t).sub
          (haK_bi.memLp_timeMeasure t)).aestronglyMeasurable)
  have ht1 :=
    (hW.isBrownianItoIntegral_itoIntegral hc hK).tendsto_simpleGains
      t n τ' b hτ' hb'_sm hb'_lp herr1
  have ht2 := (hW.isBrownianItoIntegral_itoIntegral hc haK_bi).tendsto_simpleGains
    t n τ' (fun m j ω ↦ a ω * b m j ω) hτ' hab_sm hab_lp herr2
  have ha_ito_lp : MemLp (fun ω ↦ a ω * hW.itoIntegral K t ω) 2 P :=
    ((hW.memLp_itoIntegral hc hK t).const_mul C').mono
      (((ha_sm.mono (ℱ.le u₁)).mul
        (((hW.isStronglyPredictable_itoIntegral hc hK).stronglyAdapted t).mono
          (ℱ.le t))).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_right (ha_bdd' ω) (abs_nonneg _))
  have ht1_mul : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ' m) (n m) (fun j ω ↦ a ω * b m j ω) W t -
        fun ω ↦ a ω * hW.itoIntegral K t ω) 2 P)
      atTop (𝓝 0) := by
    have ht1_scaled : Tendsto (fun m ↦ ENNReal.ofReal C' * eLpNorm
        (simpleGains (τ' m) (n m) (b m) W t - hW.itoIntegral K t) 2 P) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1_scaled
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hg_mul : (simpleGains (τ' m) (n m) (fun j ω ↦ a ω * b m j ω) W t -
        fun ω ↦ a ω * hW.itoIntegral K t ω) =
        fun ω ↦ a ω * (simpleGains (τ' m) (n m) (b m) W t ω - hW.itoIntegral K t ω) := by
      ext ω
      simp only [Pi.sub_apply, simpleGains_def]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hg_mul]
    exact eLpNorm_mul_left_le a
      (fun ω ↦ simpleGains (τ' m) (n m) (b m) W t ω - hW.itoIntegral K t ω)
      hC0 ha_bdd' (hg_mul ▸ ((hW.memLp_simpleGains (hτ' m) (hab_sm m) (hab_lp m) t).sub
        ha_ito_lp).aestronglyMeasurable)
  exact ae_eq_of_tendsto_eLpNorm_two (fun m ↦ hW.memLp_simpleGains (hτ' m) (hab_sm m) (hab_lp m) t)
    (hW.memLp_itoIntegral hc haK_bi t) ha_ito_lp ht2 ht1_mul

private lemma itoIntegral_mul_indicator_Ioc_left_eq_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {u₁ u₂ t : ℝ≥0} (hu : u₁ ≤ u₂) (hut : u₂ ≤ t)
    {a : Ω → ℝ} (ha_sm : StronglyMeasurable[ℱ u₁] a) {C : ℝ} (ha_bdd : ∀ ω, |a ω| ≤ C)
    {K : ℝ≥0 → Ω → ℝ} (hK : BrownianIntegrable ℱ P K) :
    hW.itoIntegral (fun s ω ↦ if s ∈ Set.Ioc u₁ u₂ then a ω * K s ω else 0) t =ᵐ[P]
      fun ω ↦ a ω * (hW.itoIntegral K u₂ ω - hW.itoIntegral K u₁ ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let K' : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Set.Ioc u₁ u₂ then K s ω else 0
  have hK'_eq : K' = (fun s ω ↦ if s ≤ u₂ then K s ω else 0) -
      (fun s ω ↦ if s ≤ u₁ then K s ω else 0) := by
    ext s ω
    dsimp only [K', Pi.sub_apply]
    simp only [Set.mem_Ioc]
    by_cases h1 : u₁ < s <;> by_cases h2 : s ≤ u₂
    · simp [h1, h2, not_le_of_gt h1]
    · simp [h1, h2]
    · have hs1 : s ≤ u₁ := not_lt.mp h1; simp [h1, h2, hs1]
    · have hs1 : s ≤ u₁ := not_lt.mp h1; exact absurd (hs1.trans hu) h2
  have hK'_bi : BrownianIntegrable ℱ P K' := hK'_eq ▸ (hK.ite_le_const u₂).sub (hK.ite_le_const u₁)
  have haK_eq : (fun s ω ↦ if s ∈ Set.Ioc u₁ u₂ then a ω * K s ω else 0) =
      fun s ω ↦ a ω * K' s ω := by
    ext s ω
    dsimp only [K']
    by_cases h : s ∈ Set.Ioc u₁ u₂ <;> simp [h]
  rw [haK_eq]
  filter_upwards [itoIntegral_mul_left_measurable hW hc ha_sm ha_bdd hK'_bi
      (fun s ω hs ↦ ite_eq_right fun (hmem : s ∈ Set.Ioc _ _) ↦ hs.not_gt hmem.1),
    (hW.itoIntegral_sub_indist hc (hK.ite_le_const u₂) (hK.ite_le_const u₁)).ae_eq_eval t,
    (hW.itoIntegral_indicator_Iic_indist hc hK u₂).ae_eq_eval t,
    (hW.itoIntegral_indicator_Iic_indist hc hK u₁).ae_eq_eval t] with ω h1 h2 h3 h4
  have hK't : hW.itoIntegral K' t ω = hW.itoIntegral K u₂ ω - hW.itoIntegral K u₁ ω := by
    rw [hK'_eq, h2]
    simp only [Pi.sub_apply]
    rw [h3, h4, min_eq_right hut, min_eq_right (hu.trans hut)]
  rw [h1, hK't]

private lemma brownianIntegrable_finsetSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type*} (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩
  | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hH a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma itoIntegral_finsetSum_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ι : Type*} (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    hW.itoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.itoIntegral (H i) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := rfl
      simpa only [Finset.sum_empty, h0] using hW.itoIntegral_zero_indist hc
  | @insert a s has ih =>
      have hs : ∀ i ∈ s, BrownianIntegrable ℱ P (H i) :=
        fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
      have hadd := hW.itoIntegral_add_indist hc
        (hH a (Finset.mem_insert_self a s)) (brownianIntegrable_finsetSum s hs)
      filter_upwards [hadd, ih hs] with ω h1 h2 t
      simp only [Finset.sum_insert has]
      have h1t := h1 t
      simp only [Pi.add_apply] at h1t
      change hW.itoIntegral (H a + fun t ω ↦ ∑ i ∈ s, H i t ω) t ω = _
      rw [h1t, h2 t]

private lemma itoIntegral_sum_Ioc_mul_eq_simpleGains {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {K : ℝ≥0 → Ω → ℝ} (hK : BrownianIntegrable ℱ P K) (n : ℕ) (u : ℕ → ℝ≥0)
    (hu : MonotoneOn u (Set.Iic n)) {T t : ℝ≥0} (hT : ∀ j ≤ n, u j ≤ T)
    (ht : ∀ j ≤ n, u j ≤ t) (a : ℕ → Ω → ℝ)
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (u j)] (a j))
    {C : ℝ} (ha_bdd : ∀ j < n, ∀ ω, |a j ω| ≤ C) :
    hW.itoIntegral (fun s ω ↦ ∑ j ∈ Finset.range n,
        if s ∈ Set.Ioc (u j) (u (j + 1)) then a j ω * K s ω else 0) T =ᵐ[P]
      simpleGains u n a (hW.itoIntegral K) t := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let term : ℕ → ℝ≥0 → Ω → ℝ :=
    fun j s ω ↦ if s ∈ Set.Ioc (u j) (u (j + 1)) then a j ω * K s ω else 0
  have hsum := (itoIntegral_finsetSum_indist hW hc (Finset.range n) (H := term) fun j hj ↦
    have hjn := Finset.mem_range.mp hj
    brownianIntegrable_indicator_Ioc_mul (ha_sm j hjn) (ha_bdd j hjn) hK).ae_eq_eval T
  have hterms : ∀ j ∈ Finset.range n, hW.itoIntegral (term j) T =ᵐ[P]
      fun ω ↦ a j ω * (hW.itoIntegral K (u (j + 1)) ω - hW.itoIntegral K (u j) ω) := fun j hj ↦
    have hjn := Finset.mem_range.mp hj
    itoIntegral_mul_indicator_Ioc_left_eq_mul hW hc
      (hu hjn.le (Nat.succ_le_of_lt hjn) (Nat.le_succ j)) (hT (j + 1) (Nat.succ_le_of_lt hjn))
      (ha_sm j hjn) (ha_bdd j hjn) hK
  filter_upwards [hsum, (ae_ball_iff (Finset.range n).countable_toSet).mpr hterms] with ω hs ht_all
  rw [hs]
  simp only [simpleGains_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn := Finset.mem_range.mp hj
  rw [ht_all j hj, min_eq_left (ht (j + 1) (Nat.succ_le_of_lt hjn)), min_eq_left (ht j hjn.le)]

private lemma exists_seq_simpleHolding_le_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ) (K : ℕ → ℝ),
      (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) ∧ (∀ m j, τ m j ≤ t) ∧
      (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) ∧
      (∀ m j, j < n m → ∀ ω, |a m j ω| ≤ K m) ∧
      (∀ m j, j < n m → MemLp (a m j) 2 P) ∧
      Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
  obtain ⟨n, τ₀, a₀, K₀, _, hτ₀, ha₀_sm, ha₀_bdd, herr⟩ :=
    hH.exists_seq_simpleHolding_tendsto_eLpNorm
  let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ min (τ₀ m j) t
  let a : ℕ → ℕ → Ω → ℝ := fun m j ω ↦ if τ₀ m j ≤ t then a₀ m j ω else 0
  let K : ℕ → ℝ := fun m ↦ max (K₀ m) 0
  have hτ : ∀ m, MonotoneOn (τ m) (Set.Iic (n m)) :=
    fun m _ hi _ hj hij ↦ min_le_min_right t ((hτ₀ m).monotoneOn hi hj hij)
  have ha_sm : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j) := fun m j hj ↦ by
    by_cases hjt : τ₀ m j ≤ t
    · rw [show a m j = a₀ m j from funext fun ω ↦ ite_eq_left hjt,
        show τ m j = τ₀ m j from min_eq_left hjt]
      exact ha₀_sm m j hj
    · rw [show a m j = 0 from funext fun ω ↦ ite_eq_right hjt]
      exact stronglyMeasurable_zero
  have ha_bdd : ∀ m j, j < n m → ∀ ω, |a m j ω| ≤ K m := fun m j hj ω ↦ by
    dsimp only [a, K]
    split_ifs with hjt
    · exact (ha₀_bdd m j hj ω).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have ha_lp : ∀ m j, j < n m → MemLp (a m j) 2 P := fun m j hj ↦
    MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable (K m)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact ha_bdd m j hj ω)
  have hhold_eq : ∀ m s ω, s ≤ t →
      simpleHolding (τ m) (n m) (a m) s ω = simpleHolding (τ₀ m) (n m) (a₀ m) s ω := by
    intro m s ω hst
    simp only [simpleHolding_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjt : τ₀ m j ≤ t
    · have hmem :
          s ∈ Set.Ioc (τ m j) (τ m (j + 1)) ↔ s ∈ Set.Ioc (τ₀ m j) (τ₀ m (j + 1)) := by
        simp only [Set.mem_Ioc, τ, min_eq_left hjt, le_min_iff, hst, and_true]
      by_cases h : s ∈ Set.Ioc (τ₀ m j) (τ₀ m (j + 1))
      · have ha_eq : a m j = a₀ m j := funext fun ω ↦ ite_eq_left hjt
        rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h, ha_eq]
      · rw [indicator_of_notMem (fun hc ↦ h (hmem.mp hc)), indicator_of_notMem h]
    · have htlt : t < τ₀ m j := lt_of_not_ge hjt
      rw [indicator_of_notMem (fun (hc : s ∈ Set.Ioc _ _) ↦ (hst.trans_lt htlt).not_gt
          ((min_lt_iff.mp hc.1).resolve_right (not_lt.mpr hst))),
        indicator_of_notMem (fun (hc : s ∈ Set.Ioc _ _) ↦ (hst.trans_lt htlt).not_gt hc.1)]
  refine ⟨n, τ, a, K, hτ, fun _ _ ↦ min_le_right _ t, ha_sm, ha_bdd, ha_lp,
    (herr t).congr' (.of_forall fun m ↦ eLpNorm_congr_ae (ae_iff.mpr ?_))⟩
  refine measure_mono_null (t := Set.Ioi t ×ˢ Set.univ) (fun p hp ↦ ?_) ?_
  · rcases p with ⟨s, ω⟩
    refine ⟨?_, Set.mem_univ _⟩
    by_contra hst
    dsimp only at hp ⊢
    exact hp (by rw [hhold_eq m s ω (not_lt.mp hst)])
  have hemp : Set.Ioi t ∩ Set.Ioc 0 t = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun h1 _ h2 ↦ h1.not_ge h2
  rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioi,
    hemp, measure_empty, zero_mul]

private lemma isStronglyPredictable_comp_cirClock {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable 𝒢 H) :
    IsStronglyPredictable (cirTimeChangedFiltration 𝒢 b c hb hc)
      (fun t ω ↦ H (cirClock b c hb hc t) ω) := by
  let C := cirClock b c hb hc
  let ℱ := cirTimeChangedFiltration 𝒢 b c hb hc
  have hIoi : ∀ (u : ℝ≥0) {A : Set Ω}, MeasurableSet[𝒢 u] A →
      MeasurableSet[ℱ.predictable]
        ((fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' (Set.Ioi u ×ˢ A)) := by
    intro u A hA
    by_cases hub : ∀ t : ℝ≥0, C t ≤ u
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' (Set.Ioi u ×ˢ A) = ∅ := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun hlt _ ↦ (hub t).not_gt hlt
      rw [hpre]; exact @MeasurableSet.empty _ ℱ.predictable
    · push Not at hub
      obtain ⟨t₀, ht₀⟩ := hub
      obtain ⟨r, hr, hCr⟩ := intermediate_value_Icc t₀.coe_nonneg
        (continuous_cirTimeChange b c).continuousOn
        ⟨by simp [u.coe_nonneg], (NNReal.coe_lt_coe.mpr ht₀).le⟩
      let s₀ : ℝ≥0 := ⟨r, hr.1⟩
      have hCs₀ : C s₀ = u := by ext; exact hCr
      have hpre : (fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' (Set.Ioi u ×ˢ A) = Set.Ioi s₀ ×ˢ A := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi]
        rw [← hCs₀, (strictMono_cirClock hb hc).lt_iff_lt]
      rw [hpre]
      exact MeasureTheory.measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := s₀)
        (by
          have hsA : MeasurableSet[𝒢 (C s₀)] A := by rw [hCs₀]; exact hA
          exact hsA)
  have hΦ : Measurable[ℱ.predictable, 𝒢.predictable] (fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) := by
    rw [measurable_iff_comap_le, 𝒢.predictable_eq_generateFrom_elementarySets,
      MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.generateFrom_le_iff]
    intro E hE
    rw [𝒢.mem_elementarySets_iff] at hE
    rcases hE with ⟨A, hA, rfl⟩ | ⟨u, v, A, hA, rfl⟩
    · change MeasurableSet[ℱ.predictable]
        ((fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' ({⊥} ×ˢ A))
      have hpre :
          (fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' ({⊥} ×ˢ A) = {⊥} ×ˢ A := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, NNReal.bot_eq_zero]
        have hCt0 : C t = 0 ↔ t = 0 :=
          ⟨fun h ↦ (strictMono_cirClock hb hc).injective (h.trans (cirClock_zero b c hb hc).symm),
           fun h ↦ h ▸ cirClock_zero b c hb hc⟩
        rw [hCt0]
      rw [hpre]
      have hA_bot : MeasurableSet[ℱ ⊥] A := by
        change MeasurableSet[𝒢 (C 0)] A
        rw [show C 0 = ⊥ from cirClock_zero b c hb hc]
        exact hA
      exact MeasureTheory.measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) hA_bot
    · change MeasurableSet[ℱ.predictable]
        ((fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' (Set.Ioc u v ×ˢ A))
      obtain huv | huv := le_total v u
      · have hemp : Set.Ioc u v ×ˢ A = ∅ := by simp [huv]
        rw [hemp, Set.preimage_empty]; exact @MeasurableSet.empty _ ℱ.predictable
      · have hsdiff : (fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' (Set.Ioc u v ×ˢ A) =
            ((fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' (Set.Ioi u ×ˢ A)) \
              ((fun p : ℝ≥0 × Ω ↦ (C p.1, p.2)) ⁻¹' (Set.Ioi v ×ˢ A)) := by
          ext ⟨t, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Ioi,
            not_and]
          constructor
          · rintro ⟨⟨hut, htv⟩, hω⟩
            exact ⟨⟨hut, hω⟩, fun hvt _ ↦ hvt.not_ge htv⟩
          · rintro ⟨⟨hut, hω⟩, hnot⟩
            exact ⟨⟨hut, le_of_not_gt fun hvt ↦ hnot hvt hω⟩, hω⟩
        rw [hsdiff]
        exact @MeasurableSet.diff _ ℱ.predictable _ _ (hIoi u hA) (hIoi v (𝒢.mono huv _ hA))
  exact hH.comp_measurable hΦ

private noncomputable def cirScaledBack {Ω : Type*} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω ↦ (c * Real.exp (-b * (s : ℝ) / 2) / 2) * H (cirClock b c hb hc s) ω

private lemma isStronglyPredictable_cirScaledBack {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable 𝒢 H) :
    IsStronglyPredictable (cirTimeChangedFiltration 𝒢 b c hb hc) (cirScaledBack b c hb hc H) := by
  have hcoeff : Measurable fun s : ℝ≥0 ↦ c * Real.exp (-b * (s : ℝ) / 2) / 2 := by
    fun_prop
  exact ((hcoeff.comp
    (cirTimeChangedFiltration 𝒢 b c hb hc).measurable_fst_predictable).stronglyMeasurable).mul
    (isStronglyPredictable_comp_cirClock b c hb hc hH)

private lemma sq_cirScaledBack_eq {Ω : Type*} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : (fun s : ℝ≥0 ↦ (cirScaledBack b c hb hc H s ω) ^ 2) =
      fun s : ℝ≥0 ↦ (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) * (H (cirClock b c hb hc s) ω) ^ 2 := by
  ext s
  dsimp [cirScaledBack]
  rw [mul_pow, div_pow, mul_pow, ← Real.exp_nat_mul]
  ring_nf

private lemma brownianIntegrable_cirScaledBack {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable 𝒢 P H) :
    BrownianIntegrable (cirTimeChangedFiltration 𝒢 b c hb hc) P (cirScaledBack b c hb hc H) := by
  let ℱ := cirTimeChangedFiltration 𝒢 b c hb hc
  have hpred := isStronglyPredictable_cirScaledBack b c hb hc hH.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have haesm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Set.Ioc 0 T)).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod_symm _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
  simp_rw [Function.uncurry_apply_pair]
  have hm_CT := (hH.memLp (cirClock b c hb hc T)).integrable_sq
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm_CT
  have h_ae_int := hm_CT.prod_left_ae
  have h_eq : (fun ω ↦ ∫⁻ s in Set.Ioc 0 T,
      ENNReal.ofReal ((cirScaledBack b c hb hc H s ω) ^ 2) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (∫ u in Set.Ioc 0 (cirClock b c hb hc T), (H u ω) ^ 2 ∂nnvolume) := by
    filter_upwards [h_ae_int] with ω hω
    have hints : IntegrableOn (fun s ↦ (cirScaledBack b c hb hc H s ω) ^ 2)
        (Set.Ioc 0 T) nnvolume := by
      rw [sq_cirScaledBack_eq b c hb hc H ω]
      exact (integrableOn_Ioc_cirClock hb hc (fun u ↦ (H u ω) ^ 2) T).mpr hω
    rw [← ofReal_integral_eq_lintegral_ofReal hints (.of_forall fun _ ↦ sq_nonneg _),
      sq_cirScaledBack_eq b c hb hc H ω, integral_Ioc_cirClock hb hc (fun u ↦ (H u ω) ^ 2) T]
  rw [lintegral_congr_ae h_eq]
  have hfin := hm_CT.2
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod_symm _ (hm_CT.aestronglyMeasurable.aemeasurable).ennreal_ofReal]
    at hfin
  simp_rw [Function.uncurry_apply_pair] at hfin
  have h_eq2 : (fun ω ↦ ∫⁻ u in Set.Ioc 0 (cirClock b c hb hc T),
      ENNReal.ofReal ((H u ω) ^ 2) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (∫ u in Set.Ioc 0 (cirClock b c hb hc T), (H u ω) ^ 2 ∂nnvolume) :=
    h_ae_int.mono fun ω hω ↦
      (ofReal_integral_eq_lintegral_ofReal hω (.of_forall fun _ ↦ sq_nonneg _)).symm
  rwa [← lintegral_congr_ae h_eq2]

private lemma locallyBrownianIntegrable_cirScaledBack {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable 𝒢 P H) :
    LocallyBrownianIntegrable (cirTimeChangedFiltration 𝒢 b c hb hc) P
      (cirScaledBack b c hb hc H) := by
  let ℱ := cirTimeChangedFiltration 𝒢 b c hb hc
  have hpred := isStronglyPredictable_cirScaledBack b c hb hc hH.isStronglyPredictable
  refine ⟨hpred, hH.ae_memLp.mono fun ω hω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have haesm : AEStronglyMeasurable (fun s ↦ cirScaledBack b c hb hc H s ω)
      (nnvolume.restrict (Set.Ioc 0 T)) :=
    ((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
  have hCT := (hω (cirClock b c hb hc T)).integrable_sq
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hCT
  rw [sq_cirScaledBack_eq b c hb hc H ω]
  exact ((integrableOn_Ioc_cirClock hb hc (fun u ↦ (H u ω) ^ 2) T).mpr hCT).2

private lemma itoIntegral_cirScaledBack_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun u ↦ B u ω))
    (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable 𝒢 P H)
    (t : ℝ≥0) :
    (isFilteredPreBrownianReal_cirTimeChangedBrownian hB hcB b c hb hc).itoIntegral
        (cirScaledBack b c hb hc H) t =ᵐ[P] fun ω ↦ hB.itoIntegral H (cirClock b c hb hc t) ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let C := cirClock b c hb hc
  let ℱ := cirTimeChangedFiltration 𝒢 b c hb hc
  let W := cirTimeChangedBrownian hB b c hb hc
  let hW := isFilteredPreBrownianReal_cirTimeChangedBrownian hB hcB b c hb hc
  have hcW := ae_continuous_cirTimeChangedBrownian hB hcB b c hb hc
  let N : ℕ := Nat.floor (t : ℝ) + 1
  have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  let H_cut : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ C t then H u ω else 0
  have hH_cut_bi : BrownianIntegrable 𝒢 P H_cut := hH.ite_le_const (C t)
  have h_cut_eq : hB.itoIntegral H_cut (C N) =ᵐ[P] fun ω ↦ hB.itoIntegral H (C t) ω :=
    ((hB.itoIntegral_indicator_Iic_indist hcB hH (C t)).ae_eq_eval (C N)).mono fun ω hω ↦ by
      dsimp only [H_cut]; rw [hω, min_eq_right (monotone_cirClock hb hc htN)]
  let H_tilde : ℝ≥0 → Ω → ℝ := cirScaledBack b c hb hc H_cut
  have hH_tilde_bi : BrownianIntegrable ℱ P H_tilde :=
    brownianIntegrable_cirScaledBack b c hb hc hH_cut_bi
  have hH_tilde_ind :
      H_tilde = fun s ω ↦ if s ≤ t then cirScaledBack b c hb hc H s ω else 0 := by
    ext s ω
    simp only [H_tilde, cirScaledBack, H_cut, C, (strictMono_cirClock hb hc).le_iff_le]
    split_ifs <;> ring
  have h_tilde_eq :
      hW.itoIntegral H_tilde t =ᵐ[P] hW.itoIntegral (cirScaledBack b c hb hc H) t := by
    rw [hH_tilde_ind]
    exact ((hW.itoIntegral_indicator_Iic_indist hcW
      (brownianIntegrable_cirScaledBack b c hb hc hH) t).ae_eq_eval t).mono fun ω hω ↦ by
        simpa only [min_self] using hω
  obtain ⟨n, τ', a', _, hτ', hτ't, ha'_sm, ha'_bdd, ha'_lp, herr'⟩ :=
    exists_seq_simpleHolding_le_tendsto_eLpNorm hH_tilde_bi t
  have htW := (hW.isBrownianItoIntegral_itoIntegral hcW hH_tilde_bi).tendsto_simpleGains
    t n τ' a' hτ' ha'_sm ha'_lp herr'
  let G_term : ℕ → ℕ → ℝ≥0 → Ω → ℝ := fun m j u ω ↦
    if u ∈ Set.Ioc (C (τ' m j)) (C (τ' m (j + 1))) then
      a' m j ω * cirScaleIntegrand b c hb hc N u ω
    else 0
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun m u ω ↦ ∑ j ∈ Finset.range (n m), G_term m j u ω
  have hG_bi : ∀ m, BrownianIntegrable 𝒢 P (G m) := fun m ↦
    brownianIntegrable_finsetSum (Finset.range (n m)) fun j hj ↦
      have hjn := Finset.mem_range.mp hj
      brownianIntegrable_indicator_Ioc_mul
        (show StronglyMeasurable[𝒢 (C (τ' m j))] (a' m j) from ha'_sm m j hjn)
        (ha'_bdd m j hjn) (brownianIntegrable_cirScaleIntegrand b c hb hc N)
  have hG_gains : ∀ m, hB.itoIntegral (G m) (C N) =ᵐ[P] simpleGains (τ' m) (n m) (a' m) W t := by
    intro m
    have hsum := itoIntegral_sum_Ioc_mul_eq_simpleGains hB hcB
      (brownianIntegrable_cirScaleIntegrand b c hb hc N)
      (n m) (fun j ↦ C (τ' m j)) (fun _ hi _ hj hij ↦ monotone_cirClock hb hc (hτ' m hi hj hij))
      (fun j _ ↦ monotone_cirClock hb hc ((hτ't m j).trans htN))
      (fun j _ ↦ monotone_cirClock hb hc ((hτ't m j).trans htN))
      (a' m) (fun j hj ↦ show StronglyMeasurable[𝒢 (C (τ' m j))] (a' m j) from ha'_sm m j hj)
      (ha'_bdd m)
    have hw : ∀ j ∈ Finset.range (n m + 1),
        hB.itoIntegral (cirScaleIntegrand b c hb hc N) (C (τ' m j)) =ᵐ[P] W (τ' m j) :=
      fun j _ ↦ (cirTimeChangedBrownian_ae_eq_of_le hB hcB b c hb hc ((hτ't m j).trans htN)).symm
    filter_upwards [hsum, (ae_ball_iff (Finset.range (n m + 1)).countable_toSet).mpr hw]
      with ω hs hω_all
    rw [hs]
    simp only [simpleGains_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := Finset.mem_range.mp hj
    rw [min_eq_left (monotone_cirClock hb hc ((hτ't m (j + 1)).trans htN)),
      min_eq_left (monotone_cirClock hb hc ((hτ't m j).trans htN)),
      hω_all (j + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hjn)),
      hω_all j (Finset.mem_range.mpr (hjn.trans (Nat.lt_succ_self (n m)))),
      min_eq_left (hτ't m (j + 1)), min_eq_left (hτ't m j)]
  have hG_conv : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ G m p.1 p.2 - H_cut p.1 p.2) 2 ((timeMeasure (C N)).prod P)) atTop (𝓝 0) := by
    refine herr'.congr' (.of_forall fun m ↦ Eq.symm ?_)
    dsimp only
    have hL_mem := ((hG_bi m).sub hH_cut_bi).memLp_timeMeasure (C N)
    have hR_mem := ((brownianIntegrable_simpleHolding (ha'_sm m) (ha'_lp m)).sub
      hH_tilde_bi).memLp_timeMeasure t
    have hL_eq : (fun p ↦ G m p.1 p.2 - H_cut p.1 p.2) = Function.uncurry (G m - H_cut) := rfl
    have hR_eq : (fun p ↦ simpleHolding (τ' m) (n m) (a' m) p.1 p.2 - H_tilde p.1 p.2) =
        Function.uncurry (simpleHolding (τ' m) (n m) (a' m) - H_tilde) := rfl
    rw [hL_eq, hR_eq, eLpNorm_two_eq_iff_integral_sq_eq hL_mem hR_mem]
    have hL_sq := hL_mem.integrable_sq
    have hR_sq := hR_mem.integrable_sq
    rw [timeMeasure_def, ← nnvolume_def] at hL_sq hR_sq
    simp_rw [timeMeasure_def, ← nnvolume_def]
    rw [integral_prod_symm _ hL_sq, integral_prod_symm _ hR_sq]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, Pi.sub_apply]
    have hsub_set : (∫ u in Set.Ioc 0 (C N), (G m u ω - H_cut u ω) ^ 2 ∂nnvolume) =
        ∫ u in Set.Ioc 0 (C t), (G m u ω - H_cut u ω) ^ 2 ∂nnvolume := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext u
      by_cases hut : u ≤ C t
      · dsimp only [C] at hut ⊢
        simp only [Set.indicator_apply, Set.mem_Ioc, hut, hut.trans (monotone_cirClock hb hc htN)]
      · have hH0 : H_cut u ω = 0 := ite_eq_right hut
        have hG0 : G m u ω = 0 := Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun (hmem : u ∈ Set.Ioc _ _) ↦
            hut (hmem.2.trans (by dsimp only [C]; exact monotone_cirClock hb hc (hτ't m (j + 1))))
        by_cases huN : u ∈ Set.Ioc 0 (C N) <;> simp [huN, hut, hG0, hH0]
    rw [hsub_set, ← integral_Ioc_cirClock hb hc (fun u ↦ (G m u ω - H_cut u ω) ^ 2) t]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hscale :
        cirScaleIntegrand b c hb hc N (C s) ω = 2 * Real.sqrt (Real.exp (b * (s : ℝ))) / c := by
      rw [cirScaleIntegrand_apply,
        ite_eq_left (by dsimp only [C]; exact monotone_cirClock hb hc (hs.2.trans htN)),
        coe_cirClock, cirInvClock_cirTimeChange hb hc.ne' s]
    have hGCs : G m (C s) ω =
        simpleHolding (τ' m) (n m) (a' m) s ω * (2 * Real.sqrt (Real.exp (b * (s : ℝ))) / c) := by
      simp only [G, G_term, simpleHolding_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem :
          C s ∈ Set.Ioc (C (τ' m j)) (C (τ' m (j + 1))) ↔ s ∈ Set.Ioc (τ' m j) (τ' m (j + 1)) := by
        dsimp only [C]
        simp only [Set.mem_Ioc, (strictMono_cirClock hb hc).lt_iff_lt,
          (strictMono_cirClock hb hc).le_iff_le]
      by_cases h : s ∈ Set.Ioc (τ' m j) (τ' m (j + 1))
      · rw [ite_eq_left (hmem.mpr h), indicator_of_mem h, hscale]
      · rw [ite_eq_right (fun h1 ↦ h (hmem.mp h1)), indicator_of_notMem h, zero_mul]
    have hHCs : H_cut (C s) ω = H (C s) ω := by
      have hle : C s ≤ C t := monotone_cirClock hb hc hs.2
      change (if C s ≤ C t then H (C s) ω else 0) = H (C s) ω
      exact ite_eq_left hle
    have hHtilde_eq : H_tilde s ω = (c * Real.exp (-b * (s : ℝ) / 2) / 2) * H (C s) ω := by
      rw [hH_tilde_ind]
      dsimp only
      rw [ite_eq_left hs.2]
      rfl
    have hwt_sq :
        c ^ 2 / 4 * Real.exp (-b * (s : ℝ)) = (c * Real.exp (-b * (s : ℝ) / 2) / 2) ^ 2 := by
      rw [div_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hrt : (c * Real.exp (-b * (s : ℝ) / 2) / 2) *
        (2 * Real.sqrt (Real.exp (b * (s : ℝ))) / c) = 1 := by
      have h1 : Real.exp (-b * (s : ℝ) / 2) * Real.sqrt (Real.exp (b * (s : ℝ))) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; ring_nf; simp
      calc (c * Real.exp (-b * (s : ℝ) / 2) / 2) * (2 * Real.sqrt (Real.exp (b * (s : ℝ))) / c)
          = Real.exp (-b * (s : ℝ) / 2) * Real.sqrt (Real.exp (b * (s : ℝ))) := by field_simp
        _ = 1 := h1
    rw [hGCs, hHCs, hwt_sq, ← mul_pow, hHtilde_eq]
    congr 1
    calc (c * Real.exp (-b * (s : ℝ) / 2) / 2) *
          (simpleHolding (τ' m) (n m) (a' m) s ω *
            (2 * Real.sqrt (Real.exp (b * (s : ℝ))) / c) - H (C s) ω)
        = simpleHolding (τ' m) (n m) (a' m) s ω *
            ((c * Real.exp (-b * (s : ℝ) / 2) / 2) *
              (2 * Real.sqrt (Real.exp (b * (s : ℝ))) / c)) -
            (c * Real.exp (-b * (s : ℝ) / 2) / 2) * H (C s) ω := by ring
      _ = simpleHolding (τ' m) (n m) (a' m) s ω -
            (c * Real.exp (-b * (s : ℝ) / 2) / 2) * H (C s) ω := by rw [hrt, mul_one]
  have htB : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ' m) (n m) (a' m) W t - hB.itoIntegral H_cut (C N)) 2 P) atTop (𝓝 0) := by
    refine hG_conv.congr' (.of_forall fun m ↦ Eq.symm ?_)
    dsimp only
    have h1 : eLpNorm (simpleGains (τ' m) (n m) (a' m) W t - hB.itoIntegral H_cut (C N)) 2 P =
        eLpNorm (hB.itoIntegral (G m - H_cut) (C N)) 2 P :=
      eLpNorm_congr_ae (by
        filter_upwards [hG_gains m,
          (hB.itoIntegral_sub_indist hcB (hG_bi m) hH_cut_bi).ae_eq_eval (C N)] with ω e1 e2
        rw [e2]; simp only [Pi.sub_apply]; rw [e1])
    rw [h1, hB.eLpNorm_itoIntegral_eq hcB ((hG_bi m).sub hH_cut_bi) (C N)]
    rfl
  have h_mid := ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ' m) (ha'_sm m) (ha'_lp m) t)
    (hW.memLp_itoIntegral hcW hH_tilde_bi t) (hB.memLp_itoIntegral hcB hH_cut_bi (C N)) htW htB
  filter_upwards [h_tilde_eq, h_mid, h_cut_eq] with ω e1 e2 e3
  exact e1.symm.trans (e2.trans e3)

private lemma localItoIntegral_cirScaledBack_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun u ↦ B u ω))
    (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable 𝒢 P H) :
    (isFilteredPreBrownianReal_cirTimeChangedBrownian hB hcB b c hb hc).localItoIntegral
        (cirScaledBack b c hb hc H) ≡ᵐ[P]
      fun t ω ↦ hB.localItoIntegral H (cirClock b c hb hc t) ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let C := cirClock b c hb hc
  let hW := isFilteredPreBrownianReal_cirTimeChangedBrownian hB hcB b c hb hc
  have hcW := ae_continuous_cirTimeChangedBrownian hB hcB b c hb hc
  have hHtilde := locallyBrownianIntegrable_cirScaledBack b c hb hc hH
  rw [indist_iff_forall_ae_eq
    (X := hW.localItoIntegral (cirScaledBack b c hb hc H))
    (Y := fun t ω ↦ hB.localItoIntegral H (cirClock b c hb hc t) ω)
    (hW.ae_continuous_localItoIntegral hcW hHtilde)
    ((hB.ae_continuous_localItoIntegral hcB hH).mono fun _ hω ↦
      hω.comp (continuous_cirClock hb hc))]
  intro t
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ hB.localItoIntegral_eq_itoIntegral_on_event_ae hcB hH (hτ_bi n) (C t),
    ae_all_iff.mpr fun n ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae hcW hHtilde
      (brownianIntegrable_cirScaledBack b c hb hc (hτ_bi n)) t,
    ae_all_iff.mpr fun n ↦ itoIntegral_cirScaledBack_eq hB hcB b c hb hc (hτ_bi n) t]
    with ω htop hlocB hlocW hito
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top (C t)))).exists
  rw [hlocW n fun s hs ↦ by
      have hcs : (C s : WithTop ℝ≥0) ≤ τ n ω :=
        (WithTop.coe_le_coe.mpr (by dsimp only [C]; exact monotone_cirClock hb hc hs.2)).trans hn.le
      dsimp only [cirScaledBack]
      rw [ite_eq_left hcs],
    hlocB n fun u hu ↦ by
      have hu' : (u : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr hu.2).trans hn.le
      rw [ite_eq_left hu'],
    hito n]

end SubstitutionHelpers

/-! ### 2. CIR-to-Squared-Bessel exponential time-change theorem -/

/-- **CIR-to-Squared-Bessel time-change theorem**: given a $\delta$-dimensional squared Bessel
process $Y$ with $\delta = \frac{4a}{c^2}$ ($a \ge 0, b \neq 0, c > 0$) driven by
$(\mathcal{G}, B, P)$, the time-changed process $X_t = e^{bt} Y_{C_{b,c}(t)}$ is a CIR process
with parameters $(a, b, c)$ with respect to `cirTimeChangedFiltration` and
`cirTimeChangedBrownian`. -/
theorem isCIRProcess_of_isSquaredBesselProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a b c : ℝ}
    (_ha : 0 ≤ a) (hb : b ≠ 0) (hc : 0 < c) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsSquaredBesselProcess 𝒢 B P (4 * a / c ^ 2) Y) :
    IsCIRProcess (cirTimeChangedFiltration 𝒢 b c hb hc)
      (cirTimeChangedBrownian hY.isItoProcess.isFilteredPreBrownian b c hb hc)
      P a b c (fun t ω ↦ Real.exp (b * (t : ℝ)) * Y (cirClock b c hb hc t) ω) := by
  let C := cirClock b c hb hc
  let ℱ := cirTimeChangedFiltration 𝒢 b c hb hc
  let hB := hY.isItoProcess.isFilteredPreBrownian
  have hcB := hY.isItoProcess.ae_continuous_W
  let W := cirTimeChangedBrownian hB b c hb hc
  let hW := isFilteredPreBrownianReal_cirTimeChangedBrownian hB hcB b c hb hc
  have hcW := ae_continuous_cirTimeChangedBrownian hB hcB b c hb hc
  let Ytilde : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y (C t) ω
  have hscaled_eq : (fun (s : ℝ≥0) ω ↦ c * Real.exp (-b * (s : ℝ) / 2) * Real.sqrt (Ytilde s ω)) =
      cirScaledBack b c hb hc (fun u ω ↦ 2 * Real.sqrt (Y u ω)) := by
    ext s ω; dsimp [cirScaledBack, Ytilde]; ring
  have hYtilde : IsItoProcess ℱ W P Ytilde (fun s _ ↦ a * Real.exp (-b * (s : ℝ)))
      (fun s ω ↦ c * Real.exp (-b * (s : ℝ) / 2) * Real.sqrt (Ytilde s ω)) := by
    refine ⟨hW, hcW,
      isStronglyPredictable_comp_cirClock b c hb hc hY.isItoProcess.isStronglyPredictable_X,
      hY.isItoProcess.ae_continuous_X.mono fun _ hω ↦ hω.comp (continuous_cirClock hb hc),
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))),
      .of_forall fun _ T ↦ ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self,
      hscaled_eq ▸ locallyBrownianIntegrable_cirScaledBack b c hb hc
        hY.isItoProcess.locallyBrownianIntegrable_diff, ?_⟩
    filter_upwards [hY.isItoProcess.eq_indist,
      localItoIntegral_cirScaledBack_eq hB hcB b c hb hc
        hY.isItoProcess.locallyBrownianIntegrable_diff] with ω hYeq hIto t
    have hdrift : (∫ u in Set.Ioc 0 (C t), (4 * a / c ^ 2 : ℝ) ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, a * Real.exp (-b * (s : ℝ)) ∂nnvolume := by
      rw [← integral_Ioc_cirClock hb hc (fun _ ↦ 4 * a / c ^ 2) t]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      field_simp
    rw [hscaled_eq]
    dsimp only [Ytilde, C]
    rw [hYeq (C t), cirClock_zero, hdrift, hIto t]
  have hderiv_exp : ∀ t : ℝ, deriv (fun u : ℝ ↦ Real.exp (b * u)) t = b * Real.exp (b * t) :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).exp.deriv
  have hcd_exp : ContDiff ℝ 1 (fun u : ℝ ↦ Real.exp (b * u)) := by fun_prop
  have hprod := (IsItoProcess.of_contDiff_time hW hcW hcd_exp).mul hYtilde
  have hX_eq : (fun (t : ℝ≥0) ω ↦ Real.exp (b * (t : ℝ)) * Ytilde t ω) =
      fun (t : ℝ≥0) ω ↦ Real.exp (b * (t : ℝ)) * Y (C t) ω := rfl
  have hμ_eq : (fun (t : ℝ≥0) ω ↦ Real.exp (b * (t : ℝ)) * (a * Real.exp (-b * (t : ℝ))) +
      Ytilde t ω * deriv (fun u : ℝ ↦ Real.exp (b * u)) (t : ℝ) +
      (0 : ℝ≥0 → Ω → ℝ) t ω * (c * Real.exp (-b * (t : ℝ) / 2) * Real.sqrt (Ytilde t ω))) =
      fun (t : ℝ≥0) ω ↦ a + b * (Real.exp (b * (t : ℝ)) * Y (C t) ω) := by
    ext t ω
    rw [hderiv_exp (t : ℝ)]
    simp only [Pi.zero_apply, zero_mul, add_zero, Ytilde]
    have hexp_cancel : Real.exp (b * (t : ℝ)) * Real.exp (-b * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (b * (t : ℝ)) * (a * Real.exp (-b * (t : ℝ))) +
          Y (C t) ω * (b * Real.exp (b * (t : ℝ)))
        = a * (Real.exp (b * (t : ℝ)) * Real.exp (-b * (t : ℝ))) +
            b * (Real.exp (b * (t : ℝ)) * Y (C t) ω) := by ring
      _ = a + b * (Real.exp (b * (t : ℝ)) * Y (C t) ω) := by rw [hexp_cancel, mul_one]
  have hσ_eq : (fun (t : ℝ≥0) ω ↦ Real.exp (b * (t : ℝ)) *
      (c * Real.exp (-b * (t : ℝ) / 2) * Real.sqrt (Ytilde t ω)) +
      Ytilde t ω * (0 : ℝ≥0 → Ω → ℝ) t ω) =
      fun (t : ℝ≥0) ω ↦ c * Real.sqrt (Real.exp (b * (t : ℝ)) * Y (C t) ω) := by
    ext t ω
    simp only [Pi.zero_apply, mul_zero, add_zero, Ytilde]
    have hrt : Real.exp (b * (t : ℝ)) * Real.exp (-b * (t : ℝ) / 2) =
        Real.sqrt (Real.exp (b * (t : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    calc Real.exp (b * (t : ℝ)) * (c * Real.exp (-b * (t : ℝ) / 2) * Real.sqrt (Y (C t) ω))
        = c * ((Real.exp (b * (t : ℝ)) * Real.exp (-b * (t : ℝ) / 2)) *
            Real.sqrt (Y (C t) ω)) := by ring
      _ = c * (Real.sqrt (Real.exp (b * (t : ℝ))) * Real.sqrt (Y (C t) ω)) := by rw [hrt]
      _ = c * Real.sqrt (Real.exp (b * (t : ℝ)) * Y (C t) ω) := by
          rw [← Real.sqrt_mul (Real.exp_pos _).le]
  rw [hX_eq, hμ_eq, hσ_eq] at hprod
  exact ⟨hprod, hY.ae_nonneg.mono fun ω hω t ↦ mul_nonneg (Real.exp_pos _).le (hω (C t))⟩

/-! ### 3. Domain-authentic `[Nontrivial]` Wiener-space witnesses -/

section Witnesses

private noncomputable def tanakaSignProcess {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω ↦ if 0 ≤ W s ω then 1 else -1

private lemma brownianIntegrable_tanakaSignProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hWp : IsStronglyPredictable ℱ W) :
    BrownianIntegrable ℱ P (tanakaSignProcess W) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hpred : IsStronglyPredictable ℱ (tanakaSignProcess W) :=
    stronglyMeasurable_const.ite (measurableSet_Ici.preimage hWp.measurable)
      stronglyMeasurable_const
  refine ⟨hpred, fun _ ↦ MemLp.of_bound
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable 1 (.of_forall fun ⟨s, ω⟩ ↦ ?_)⟩
  change |tanakaSignProcess W s ω| ≤ 1
  dsimp only [tanakaSignProcess]
  split_ifs <;> norm_num

private lemma itoIntegral_tanakaSign_chain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W)
    (hB : IsFilteredPreBrownianReal ℱ (hW.itoIntegral (tanakaSignProcess W)) P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.itoIntegral (tanakaSignProcess W) t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    hB.itoIntegral H ≡ᵐ[P] hW.itoIntegral (fun s ω ↦ H s ω * tanakaSignProcess W s ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S := tanakaSignProcess W
  have hS := brownianIntegrable_tanakaSignProcess (P := P) hWp
  have hS1 : ∀ s ω, |S s ω| = 1 := fun s ω ↦ by
    dsimp [S, tanakaSignProcess]; split_ifs <;> norm_num
  have hHS : BrownianIntegrable ℱ P (fun s ω ↦ H s ω * S s ω) :=
    ⟨hH.isStronglyPredictable.mul hS.isStronglyPredictable, fun T ↦
      (hH.memLp T).mono (((hH.isStronglyPredictable.mul hS.isStronglyPredictable).mono
        ℱ.predictable_le_prod).aestronglyMeasurable) (.of_forall fun ⟨s, ω⟩ ↦ by
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, hS1 s ω, mul_one]; rfl)⟩
  rw [indist_iff_forall_ae_eq (hB.ae_continuous_itoIntegral hcB hH)
    (hW.ae_continuous_itoIntegral hcW hHS)]
  intro t
  obtain ⟨n, τ, a, _, hτ, hτt, ha_sm, ha_bdd, ha_lp, herr⟩ :=
    exists_seq_simpleHolding_le_tendsto_eLpNorm hH t
  have htB :=
    (hB.isBrownianItoIntegral_itoIntegral hcB hH).tendsto_simpleGains t n τ a hτ ha_sm ha_lp herr
  let G_term : ℕ → ℕ → ℝ≥0 → Ω → ℝ :=
    fun m j s ω ↦ if s ∈ Set.Ioc (τ m j) (τ m (j + 1)) then a m j ω * S s ω else 0
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun m s ω ↦ ∑ j ∈ Finset.range (n m), G_term m j s ω
  have hG_bi : ∀ m, BrownianIntegrable ℱ P (G m) := fun m ↦
    brownianIntegrable_finsetSum (Finset.range (n m)) fun j hj ↦
      have hjn := Finset.mem_range.mp hj
      brownianIntegrable_indicator_Ioc_mul (ha_sm m j hjn) (ha_bdd m j hjn) hS
  have hG_gains : ∀ m,
      hW.itoIntegral (G m) t =ᵐ[P] simpleGains (τ m) (n m) (a m) (hW.itoIntegral S) t :=
    fun m ↦ itoIntegral_sum_Ioc_mul_eq_simpleGains hW hcW hS (n m) (τ m) (hτ m) (fun j _ ↦ hτt m j)
      (fun j _ ↦ hτt m j) (a m) (ha_sm m) (ha_bdd m)
  have hG_conv : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ G m p.1 p.2 - H p.1 p.2 * S p.1 p.2) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr
      (fun _ ↦ zero_le) fun m ↦ eLpNorm_mono_ae
        (((hG_bi m).memLp_timeMeasure t).sub (hHS.memLp_timeMeasure t)).aestronglyMeasurable
        (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    have hGs : G m s ω = simpleHolding (τ m) (n m) (a m) s ω * S s ω := by
      simp only [G, G_term, simpleHolding_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : s ∈ Set.Ioc (τ m j) (τ m (j + 1))
      · rw [ite_eq_left h, indicator_of_mem h]
      · rw [ite_eq_right h, indicator_of_notMem h, zero_mul]
    rw [hGs, ← sub_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hS1 s ω, mul_one]
  have htW : Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (a m) (hW.itoIntegral S) t -
      hW.itoIntegral (fun s ω ↦ H s ω * S s ω) t) 2 P) atTop (𝓝 0) := by
    refine hG_conv.congr' (.of_forall fun m ↦ Eq.symm ?_)
    dsimp only
    have h1 : eLpNorm (simpleGains (τ m) (n m) (a m) (hW.itoIntegral S) t -
        hW.itoIntegral (fun s ω ↦ H s ω * S s ω) t) 2 P =
        eLpNorm (hW.itoIntegral (G m - fun s ω ↦ H s ω * S s ω) t) 2 P :=
      eLpNorm_congr_ae (by
        filter_upwards [hG_gains m,
          (hW.itoIntegral_sub_indist hcW (hG_bi m) hHS).ae_eq_eval t] with ω e1 e2
        rw [e2]; simp only [Pi.sub_apply]; rw [e1])
    rw [h1, hW.eLpNorm_itoIntegral_eq hcW ((hG_bi m).sub hHS) t]
    rfl
  exact ae_eq_of_tendsto_eLpNorm_two (fun m ↦ hB.memLp_simpleGains (hτ m) (ha_sm m) (ha_lp m) t)
    (hB.memLp_itoIntegral hcB hH t) (hW.memLp_itoIntegral hcW hHS t) htB htW

/-- **Domain-authentic `[Nontrivial]` Wiener-space witnesses**: on the infinite-product Wiener
probability space, the squared standard Brownian motion $Y_t = W_t^2$ is a 1-dimensional squared
Bessel process (`IsSquaredBesselProcess 𝒢 B P 1 Y`) driven by Tanaka's Brownian motion $B$, and
the time-changed process $X_t = e^{-t} Y_{C_{-1,1}(t)}$ is a mean-reverting CIR process
(`IsCIRProcess ℱ W' P (1 / 4) (-1) 1 X`), while neither satisfies the zero-drift predicate. -/
theorem exists_nontrivial_squaredBessel_and_cir_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (𝒢 ℱ : Filtration ℝ≥0 mΩ)
      (B W' Y X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal 𝒢 B P ∧ IsFilteredPreBrownianReal ℱ W' P ∧
      IsSquaredBesselProcess 𝒢 B P 1 Y ∧ IsCIRProcess ℱ W' P (1 / 4) (-1) 1 X ∧
      ¬ IsSquaredBesselProcess 𝒢 B P 0 Y ∧ ¬ IsCIRProcess ℱ W' P 0 (-1) 1 X := by
  obtain ⟨Ω, mΩ, P, hP, 𝒢, W, hW, hΩ, hWsq, _⟩ := exists_isItoProcess_brownian_sq
  have hcW := hWsq.ae_continuous_W
  have hWp : IsStronglyPredictable 𝒢 W := by
    rw [show W = fun t ω ↦ (1 / 2 : ℝ) * (2 * W t ω) by ext t ω; ring]
    exact stronglyMeasurable_const.mul hWsq.locallyBrownianIntegrable_diff.isStronglyPredictable
  let S := tanakaSignProcess W
  have hS := brownianIntegrable_tanakaSignProcess (P := P) hWp
  have hS1 : ∀ s ω, |S s ω| = 1 := fun s ω ↦ by
    dsimp [S, tanakaSignProcess]; split_ifs <;> norm_num
  let B : ℝ≥0 → Ω → ℝ := hW.itoIntegral S
  have hadpB : Adapted 𝒢 B :=
    fun t ↦ ((hW.isStronglyPredictable_itoIntegral hcW hS).stronglyAdapted t).measurable
  have hcB := hW.ae_continuous_itoIntegral hcW hS
  have hB0 : B 0 =ᵐ[P] 0 := hW.itoIntegral_zero_ae_eq hcW hS
  have hqvS : ∀ t ω, itoQuadVar S t ω = (t : ℝ) := fun t ω ↦ by
    rw [itoQuadVar_apply]
    have h1 : Set.EqOn (fun s ↦ (S s ω) ^ 2) (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 t) := fun s _ ↦ by
      dsimp [S, tanakaSignProcess]; split_ifs <;> norm_num
    rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_one]
  have hBsq_mart : Martingale (fun t ω ↦ B t ω ^ 2 - (t : ℝ)) 𝒢 P := by
    rw [show (fun t ω ↦ B t ω ^ 2 - (t : ℝ)) =
      fun t ω ↦ hW.itoIntegral S t ω ^ 2 - itoQuadVar S t ω from by ext t ω; simp only [B, hqvS]]
    exact hW.martingale_sq_itoIntegral_sub_itoQuadVar hcW hS
  have hB : IsFilteredPreBrownianReal 𝒢 B P :=
    (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadpB hcB hB0).mpr
      ⟨hW.martingale_itoIntegral hcW hS, fun t ↦ hW.memLp_itoIntegral hcW hS t, hBsq_mart⟩
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω ^ 2
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ 2 * Real.sqrt (Y t ω)
  have hY_eq : Function.uncurry Y = fun p ↦ Function.uncurry W p * Function.uncurry W p := by
    ext ⟨t, ω⟩; simp [Y, sq]
  have hY_pred : IsStronglyPredictable 𝒢 Y := by
    change StronglyMeasurable[𝒢.predictable] (Function.uncurry Y); rw [hY_eq]; exact hWp.mul hWp
  have hH_pred : IsStronglyPredictable 𝒢 H :=
    stronglyMeasurable_const.mul (Real.continuous_sqrt.comp_stronglyMeasurable hY_pred)
  have hH_bi : BrownianIntegrable 𝒢 P H := by
    refine ⟨hH_pred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have haesm := (hH_pred.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      (μ := (nnvolume.restrict (Set.Ioc 0 T)).prod P)
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
    simp_rw [Function.uncurry_apply_pair]
    have h_ae : ∀ s : ℝ≥0,
        (∫⁻ ω, ENNReal.ofReal ((H s ω) ^ 2) ∂P) = ENNReal.ofReal (4 * (s : ℝ)) := fun s ↦ by
      have hsq : ∀ ω, (H s ω) ^ 2 = 4 * W s ω ^ 2 := fun ω ↦ by
        dsimp [H, Y]; rw [mul_pow, Real.sq_sqrt (sq_nonneg _)]; ring
      simp_rw [hsq]
      have hWs_lp : MemLp (W s) 2 P :=
        (memLp_map_measure_iff (μ := P) (f := W s) (g := id) aestronglyMeasurable_id
          ((hW.adapted s).mono (𝒢.le s) le_rfl).aemeasurable).mp
          (by rw [(hW.hasLaw_eval s).map_eq]; exact memLp_id_gaussianReal 2)
      have hWs_sq : (∫ ω, W s ω ^ 2 ∂P) = (s : ℝ) := by
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := s)
        rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
          ← (hW.hasLaw_eval s).map_eq] at hv
        have him := integral_map (μ := P) (φ := W s) (f := fun x : ℝ ↦ (x - 0) ^ 2)
          ((hW.adapted s).mono (𝒢.le s) le_rfl).aemeasurable (by fun_prop)
        simpa using him.symm.trans hv
      rw [← ofReal_integral_eq_lintegral_ofReal (hWs_lp.integrable_sq.const_mul 4)
        (.of_forall fun _ ↦ by positivity), integral_const_mul, hWs_sq]
    simp_rw [h_ae]
    have hintT : IntegrableOn (fun s : ℝ≥0 ↦ 4 * (s : ℝ)) (Set.Ioc 0 T) nnvolume :=
      ((continuous_const.mul NNReal.continuous_coe).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hintT (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hHS_eq : (fun s ω ↦ H s ω * S s ω) = fun s ω ↦ 2 * W s ω := by
    ext s ω
    dsimp [H, Y, S, tanakaSignProcess]
    rw [Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hHS_bi : BrownianIntegrable 𝒢 P (fun s ω ↦ 2 * W s ω) := by
    rw [← hHS_eq]
    refine ⟨hH_pred.mul hS.isStronglyPredictable, fun T ↦
      (hH_bi.memLp T).mono (((hH_pred.mul hS.isStronglyPredictable).mono
        𝒢.predictable_le_prod).aestronglyMeasurable) (.of_forall fun ⟨s, ω⟩ ↦ by
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, hS1 s ω, mul_one]; rfl)⟩
  have hY : IsSquaredBesselProcess 𝒢 B P 1 Y := by
    refine ⟨⟨hB, hcB, hY_pred, hcW.mono fun _ h ↦ h.pow 2, stronglyMeasurable_const,
      .of_forall fun _ T ↦ integrableOn_const (by simp), hH_bi.locallyBrownianIntegrable, ?_⟩,
      .of_forall fun ω t ↦ sq_nonneg _⟩
    filter_upwards [hWsq.eq_indist, hB.localItoIntegral_eq_itoIntegral_indist hcB hH_bi,
      itoIntegral_tanakaSign_chain hW hcW hWp hB hcB hH_bi,
      hW.localItoIntegral_eq_itoIntegral_indist hcW hHS_bi] with ω h1 h2 h3 h4 t
    have h1t := h1 t; have h2t := h2 t; have h3t := h3 t; have h4t := h4 t
    have hHS_t : hW.itoIntegral (fun s ω' ↦ H s ω' * S s ω') t ω =
        hW.itoIntegral (fun s ω' ↦ 2 * W s ω') t ω := by rw [hHS_eq]
    linarith
  have hb0 : (-1 : ℝ) ≠ 0 := by norm_num
  have hc0 : (0 : ℝ) < 1 := zero_lt_one
  let ℱ := cirTimeChangedFiltration 𝒢 (-1) 1 hb0 hc0
  let W' := cirTimeChangedBrownian hB (-1) 1 hb0 hc0
  have hW' : IsFilteredPreBrownianReal ℱ W' P :=
    isFilteredPreBrownianReal_cirTimeChangedBrownian hB hcB (-1) 1 hb0 hc0
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp ((-1 : ℝ) * (t : ℝ)) * Y (cirClock (-1) 1 hb0 hc0 t) ω
  have hX : IsCIRProcess ℱ W' P (1 / 4) (-1) 1 X :=
    isCIRProcess_of_isSquaredBesselProcess (by norm_num) hb0 hc0
      (by simpa only [show (4 * (1 / 4 : ℝ) / (1 : ℝ) ^ 2) = 1 by norm_num] using hY)
  refine ⟨Ω, mΩ, P, hP, 𝒢, ℱ, B, W', Y, X, hΩ, hB, hW', hY, hX, ?_, ?_⟩
  · intro hY0
    have hne : (ae P).NeBot := ae_neBot.mpr hP.ne_zero
    obtain ⟨ω, h1, h0⟩ := (hY.isItoProcess.eq_indist.and hY0.isItoProcess.eq_indist).exists
    have h11 := h1 1; have h01 := h0 1
    simp only [setIntegral_const, smul_eq_mul, mul_one, mul_zero, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal, NNReal.coe_one] at h11 h01
    linarith
  · intro hX0
    have hne : (ae P).NeBot := ae_neBot.mpr hP.ne_zero
    obtain ⟨ω, h1, h0, hint⟩ := (hX.isItoProcess.eq_indist.and
      (hX0.isItoProcess.eq_indist.and hX.isItoProcess.ae_integrableOn_drift)).exists
    have h11 := h1 1; have h01 := h0 1
    have hint_c : IntegrableOn (fun _ : ℝ≥0 ↦ (1 / 4 : ℝ)) (Set.Ioc 0 1) nnvolume :=
      integrableOn_const (by simp)
    have hint_x : IntegrableOn (fun s : ℝ≥0 ↦ (-1 : ℝ) * X s ω) (Set.Ioc 0 1) nnvolume := by
      have heq : (fun s : ℝ≥0 ↦ (-1 : ℝ) * X s ω) =
          (fun s ↦ (1 / 4 : ℝ) + (-1) * X s ω) - fun _ ↦ (1 / 4 : ℝ) := by
        ext s; simp only [Pi.sub_apply]; ring
      rw [heq]; exact (hint 1).sub hint_c
    have h_add := integral_add hint_c hint_x
    have h_zero : (∫ s in Set.Ioc (0 : ℝ≥0) 1, (0 : ℝ) + (-1) * X s ω ∂nnvolume) =
        ∫ s in Set.Ioc (0 : ℝ≥0) 1, (-1) * X s ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    simp only [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, NNReal.coe_one] at h_add
    linarith

end Witnesses

end ProbabilityTheory
