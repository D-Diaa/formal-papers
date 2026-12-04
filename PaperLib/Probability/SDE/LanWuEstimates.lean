module

public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification
public import PaperLib.Probability.SDE.CaratheodoryApprox
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import PaperLib.Probability.StochasticDifferentialEquation.LocalConvergence
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import PaperLib.Probability.SDE.ConcavePrimitives
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Compact

/-!
# Uniform Lyapunov Non-Explosion and Osgood Cauchy Estimates for Carathéodory SDE Approximations

This module establishes the two uniform-in-truncation quantitative probability estimates underlying
the Lan–Wu multidimensional strong SDE existence theorem under standard Lean axioms:

1. **Uniform-in-truncation Lyapunov non-explosion bound** (`exists_lyapunov_exitBallTime_prob_le`):
   under `HasCoerciveLyapunovBound`, applying the vector $C^2$ Itô formula to the smooth concave
   composite potential `lyapunovComposite V γ` stopped at `exitBallTime X R` and controlling the
   delay error via `exists_nat_integral_stopped_delay_le` yields arbitrarily small exit
   probabilities uniformly in all sufficiently fine time grids $n \ge N$ and all larger truncation
   radii $R' \ge R$.
2. **Uniform-in-truncation Osgood Cauchy bound** (`exists_osgood_cauchy_prob_le`): under
   `HasLocalWeakMonotonicity`, applying the vector $C^2$ Itô formula to the radial Osgood potential
   `osgoodNormSqPotential` on differences $X^{(R_1, n_1)} - X^{(R_2, n_2)}$ stopped before exiting
   either ball of radius $R$ or reaching separation $\alpha \in (0, \varepsilon_0)$ yields
   arbitrarily small uniform-supremum discrepancy probabilities uniformly in $n_1, n_2 \ge N$ and
   $R_1, R_2 \ge R$.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_lyapunov_exitBallTime_prob_le`
* `PaperLib.ProbabilityTheory.exists_osgood_cauchy_prob_le`
-/

public section

open Filter MeasureTheory Set Topology TauCeti TauCeti.Probability ProbabilityTheory
open PaperLib.MeasureTheory.Filtration
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section CommonHelpers

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

private lemma abs_clm_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (v : E) : |L v| ≤ ‖L‖ * ‖v‖ := by
  simpa [Real.norm_eq_abs] using L.le_opNorm v

private lemma norm_le_of_le_exitBallTime {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {R : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ X t ω)) (h0 : ‖X 0 ω‖ ≤ R)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ exitBallTime X R ω) :
    ‖X s ω‖ ≤ R := by
  simpa [stoppedProcess_eq_of_le hs] using norm_stoppedProcess_exitBallTime_le hcont h0 s

private lemma norm_delay_le_of_le_exitBallTime
    (hB : IsFilteredIndepPreBrownian ℱ B P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ) {R R' : ℝ} (hR' : 0 ≤ R')
    (hball' : IntegrableOn (caratheodoryBallSup b σ R') (Set.Icc 0 T) nnvolume)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀R : ‖x₀‖ ≤ R) {n : ℕ} (hn : 0 < n) {s : ℝ≥0} {ω : Ω}
    (hs : (s : WithTop ℝ≥0) ≤ exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω) :
    ‖caratheodoryDelay hB T b σ x₀ R' n s ω‖ ≤ R := by
  rw [caratheodoryDelay_apply]
  exact norm_le_of_le_exitBallTime
    (continuous_caratheodoryApprox hB hreg hR' hball' x₀ hn ω)
    (by rw [caratheodoryApprox_zero]; exact hx₀R)
    ((WithTop.coe_le_coe.mpr (caratheodoryGridFloor_le T n s)).trans hs)

private lemma norm_stoppedProcess_exitBallTime_ge_of_le {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {R : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ X t ω)) {T : ℝ≥0}
    (hτ : exitBallTime X R ω ≤ (T : WithTop ℝ≥0)) :
    R ≤ ‖stoppedProcess X (exitBallTime X R) T ω‖ := by
  have hlt_top : exitBallTime X R ω < ⊤ := hτ.trans_lt (WithTop.coe_lt_top T)
  cases hval : exitBallTime X R ω with
  | top => exact absurd hval hlt_top.ne
  | coe t₀ =>
    have hstop : stoppedProcess X (exitBallTime X R) T ω = X t₀ ω := by
      rw [stoppedProcess_eq_of_ge hτ, hval]; rfl
    rw [hstop]
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hcont.norm.continuousAt (R - ‖X t₀ ω‖) (sub_pos.mpr hlt)
    let t₁ : ℝ≥0 := t₀ + (δ / 2).toNNReal
    have ht₀_lt_t₁ : t₀ < t₁ := lt_add_of_pos_right t₀ (Real.toNNReal_pos.mpr (half_pos hδ))
    have hno : ¬ ∃ u : ℝ≥0, u ≤ t₁ ∧ R ≤ ‖X u ω‖ := by
      rintro ⟨u, hut₁, huR⟩
      rcases lt_or_ge u t₀ with hut₀ | ht₀u
      · exact (norm_lt_of_lt_exitBallTime
          (by rw [hval]; exact WithTop.coe_lt_coe.mpr hut₀)).not_ge huR
      · have hdist : dist u t₀ < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀u))]
          have hle : (u : ℝ) - (t₀ : ℝ) ≤ ((δ / 2).toNNReal : ℝ) := by
            have : (u : ℝ) ≤ (t₁ : ℝ) := NNReal.coe_le_coe.mpr hut₁
            simp only [t₁, NNReal.coe_add] at this; linarith
          rw [Real.coe_toNNReal _ (half_pos hδ).le] at hle; linarith
        have hclose := hball hdist; rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2]
    exact hno ((exitBallTime_le_iff_of_continuous hcont t₁).mp
      (by rw [hval]; exact WithTop.coe_le_coe.mpr ht₀_lt_t₁.le))

private lemma markov_prob_le_of_integral_le [IsProbabilityMeasure P]
    {f : Ω → ℝ} {S : Set Ω} {K B η : ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) (hK : 0 < K)
    (hsub : S ⊆ {ω | K ≤ f ω}) (hint : ∫ ω, f ω ∂P ≤ B) (hBK : B / K ≤ η) :
    P S ≤ ENNReal.ofReal η := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall hf_nn) hf_int K
  have h1 : K * P.real S ≤ B :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hK.le).trans (hmarkov.trans hint)
  have hreal : P.real S ≤ η := ((le_div_iff₀' hK).mpr h1).trans hBK
  calc P S = ENNReal.ofReal (P.real S) := (ENNReal.ofReal_toReal (measure_ne_top P S)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hreal

private lemma brownianIntegrable_of_sq_le_Icc [IsProbabilityMeasure P]
    {T : ℝ≥0} {M : ℝ≥0 → ℝ} (hM : IntegrableOn M (Set.Icc 0 T) nnvolume)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_le : ∀ s ≤ T, ∀ ω, (H s ω) ^ 2 ≤ M s)
    (hH_zero : ∀ s, T < s → ∀ ω, H s ω = 0) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hsm : AEStronglyMeasurable (Function.uncurry H) ((nnvolume.restrict (Set.Ioc 0 S)).prod P) :=
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hsm]
  have hM_int : Integrable (fun s : ℝ≥0 ↦ if s ≤ T then M s else 0)
      (nnvolume.restrict (Set.Ioc 0 S)) := by
    have hfun : (fun s : ℝ≥0 ↦ if s ≤ T then M s else 0) = (Set.Iic T).indicator M := by
      ext s; simp [Set.indicator]
    rw [hfun, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    exact hM.mono_set fun s hs ↦ ⟨zero_le, hs.1⟩
  refine (hM_int.mul_prod (integrable_const (1 : ℝ))).mono' (hsm.pow 2)
    (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
  by_cases hs : s ≤ T
  · simpa [hs] using hH_le s hs ω
  · simp [hs, hH_zero s (lt_of_not_ge hs) ω]

private lemma brownianIntegrable_sub {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : BrownianIntegrable ℱ P H₁) (h₂ : BrownianIntegrable ℱ P H₂) :
    BrownianIntegrable ℱ P (H₁ - H₂) := by
  have heq : H₁ - H₂ = fun t ω ↦ H₁ t ω + (-1 : ℝ) * H₂ t ω := by
    ext t ω; simp [Pi.sub_apply, sub_eq_add_neg]
  rw [heq]; exact h₁.add (h₂.const_mul (-1))

private lemma fderiv_euclidean_sum {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ F x v = ∑ i : Fin d, fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) * v.ofLp i := by
  have hv : v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma isStronglyPredictable_fderiv_apply {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X)
    {σ_col : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hσ_pred : ∀ i : Fin d, IsStronglyPredictable ℱ (fun s ω ↦ (σ_col s ω).ofLp i)) :
    IsStronglyPredictable ℱ (fun s ω ↦ fderiv ℝ F (X s ω) (σ_col s ω)) := by
  have heq : (fun s ω ↦ fderiv ℝ F (X s ω) (σ_col s ω)) = fun s ω ↦ ∑ i : Fin d,
      fderiv ℝ F (X s ω) (EuclideanSpace.single i (1 : ℝ)) * (σ_col s ω).ofLp i := by
    ext s ω; exact fderiv_euclidean_sum (X s ω) (σ_col s ω)
  rw [heq]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
      (hF.fderiv_right (m := 1) (by norm_num)).continuous
  exact (hc.stronglyMeasurable.comp_measurable hX_pred.measurable).mul (hσ_pred i)

private lemma locallyBrownianIntegrable_fderiv_apply
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {σ_col : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hσ_lbi : ∀ i : Fin d, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ_col s ω).ofLp i)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ fderiv ℝ F (X s ω) (σ_col s ω)) := by
  have hpred := isStronglyPredictable_fderiv_apply hF hX_pred
    fun i ↦ (hσ_lbi i).isStronglyPredictable
  refine ⟨hpred, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hσ_lbi i).ae_memLp] with ω hω S
  have hsm : AEStronglyMeasurable (fun s ↦ fderiv ℝ F (X s ω) (σ_col s ω))
      ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
    ((hpred.mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
    ((hF.fderiv_right (m := 1) (by norm_num)).continuous.comp (hX_cont ω)).norm.continuousOn
  have hsq : Integrable (fun s ↦ (fderiv ℝ F (X s ω) (σ_col s ω)) ^ 2)
      ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    have hdom : Integrable (fun s ↦ C ^ 2 * ∑ i : Fin d, ((σ_col s ω).ofLp i) ^ 2)
        ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ (hω i S).integrable_sq).const_mul (C ^ 2)
    refine hdom.mono' (hsm.pow 2) ?_
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hdf : ‖fderiv ℝ F (X s ω)‖ ≤ C := by
      have h1 := hC s ⟨zero_le, hs.2⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    have hle1 : |fderiv ℝ F (X s ω) (σ_col s ω)| ≤ C * ‖σ_col s ω‖ :=
      (abs_clm_apply_le _ _).trans (mul_le_mul_of_nonneg_right hdf (norm_nonneg _))
    calc (fderiv ℝ F (X s ω) (σ_col s ω)) ^ 2
        = |fderiv ℝ F (X s ω) (σ_col s ω)| ^ 2 := (sq_abs _).symm
      _ ≤ (C * ‖σ_col s ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle1 2
      _ = C ^ 2 * ‖σ_col s ω‖ ^ 2 := mul_pow _ _ _
      _ = C ^ 2 * ∑ i : Fin d, ((σ_col s ω).ofLp i) ^ 2 := by
          congr 1; rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  exact (memLp_two_iff_integrable_sq hsm).mpr hsq

private lemma setIntegral_Iic_ite_le {g : ℝ≥0 → ℝ} {T : ℝ≥0} (τ : WithTop ℝ≥0) :
    ∫ s in Set.Icc (0 : ℝ≥0) T, (if (s : WithTop ℝ≥0) ≤ τ then g s else 0) ∂nnvolume =
      ∫ s in Set.Iic (min (T : WithTop ℝ≥0) τ).untopA, g s ∂nnvolume := by
  have hIcc : Set.Icc (0 : ℝ≥0) T = Set.Iic T := by ext s; simp
  rw [hIcc]
  cases τ with
  | top =>
    rw [min_eq_left le_top]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ite_eq_left le_top
  | coe t₀ =>
    have hmin : (min (T : WithTop ℝ≥0) (t₀ : WithTop ℝ≥0)).untopA = min T t₀ := by
      rw [← WithTop.coe_min]; rfl
    rw [hmin]
    have heq : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then g s else 0) =
        (Set.Iic t₀).indicator g := by
      ext s; simp only [Set.indicator, Set.mem_Iic]; exact if_congr WithTop.coe_le_coe rfl rfl
    rw [heq, setIntegral_indicator measurableSet_Iic]
    congr 1; ext s; simp

private lemma stopped_vector_ito_integral_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b_vec : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {σ_vec : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀_val : EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX0 : ∀ ω, X 0 ω = x₀_val)
    (hσ : ∀ k i, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ_vec k s ω).ofLp i))
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b_vec s ω).ofLp i) (Set.Iic T) nnvolume)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp i = (X 0 ω).ofLp i +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ_vec k s ω').ofLp i) t ω +
      ∫ s in Set.Iic t, (b_vec s ω).ofLp i ∂nnvolume)
    {τ : Ω → WithTop ℝ≥0} (hτ_st : IsStoppingTime ℱ τ)
    {R_bound : ℝ} (hstop_bd : ∀ ω, ‖stoppedProcess X τ T ω‖ ≤ R_bound)
    (hKτ_bi : ∀ k : Fin m, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then fderiv ℝ F (X s ω) (σ_vec k s ω) else 0)) :
    Integrable (fun ω ↦ F (stoppedProcess X τ T ω)) P ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc 0 T,
        (if (s : WithTop ℝ≥0) ≤ τ ω then
          fderiv ℝ F (X s ω) (b_vec s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
            fderiv ℝ (fderiv ℝ F) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
        else 0) ∂nnvolume) P ∧
      (∫ ω, F (stoppedProcess X τ T ω) ∂P) - F x₀_val =
        ∫ ω, (∫ s in Set.Icc 0 T,
          (if (s : WithTop ℝ≥0) ≤ τ ω then
            fderiv ℝ F (X s ω) (b_vec s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
              fderiv ℝ (fderiv ℝ F) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
          else 0) ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let K : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ fderiv ℝ F (X s ω) (σ_vec k s ω)
  let Kτ : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then K k s ω else 0
  let L : ℝ≥0 → Ω → ℝ := fun s ω ↦ fderiv ℝ F (X s ω) (b_vec s ω) +
    (1 / 2 : ℝ) * ∑ k : Fin m, fderiv ℝ (fderiv ℝ F) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
  let M_T : Ω → ℝ :=
    fun ω ↦ ∑ k : Fin m, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (Kτ k) T ω
  let D_T : Ω → ℝ :=
    fun ω ↦ ∫ s in Set.Icc 0 T, (if (s : WithTop ℝ≥0) ≤ τ ω then L s ω else 0) ∂nnvolume
  have hstop_mart : ∀ k : Fin m,
      stoppedProcess ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral (K k)) τ ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (Kτ k) := fun k ↦
    (hB.coord_isFilteredPreBrownianReal k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (hB_cont k) (locallyBrownianIntegrable_fderiv_apply hF hX_pred hX_cont (hσ k))
      hτ_st (hKτ_bi k)
  have hito := hB.ito_formula_contDiff_vector_predictable hB_cont hF hX_pred
    (.of_forall hX_cont) hσ hb hX
  have hae_id : (fun ω ↦ F (stoppedProcess X τ T ω) - F x₀_val) =ᵐ[P] fun ω ↦ M_T ω + D_T ω := by
    filter_upwards [hito, ae_all_iff.mpr hstop_mart] with ω hitoω hmartω
    let t_ω : ℝ≥0 := (min (T : WithTop ℝ≥0) (τ ω)).untopA
    have ht_le_T : t_ω ≤ T := by
      cases h : τ ω with
      | top =>
        have : t_ω = T := by dsimp only [t_ω]; rw [h, min_eq_left le_top]; rfl
        exact this.le
      | coe s =>
        have : t_ω = min T s := by dsimp only [t_ω]; rw [h, ← WithTop.coe_min]; rfl
        rw [this]; exact min_le_left _ _
    have hstopX : stoppedProcess X τ T ω = X t_ω ω := rfl
    have hstopM : multiLocalItoIntegral hB K t_ω ω = M_T ω := by
      rw [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hmartω k T
    rw [hstopX, ← hX0 ω, hitoω t_ω ht_le_T, hstopM]
    congr 1; exact (setIntegral_Iic_ite_le (τ ω)).symm
  have hFstop_int : Integrable (fun ω ↦ F (stoppedProcess X τ T ω)) P := by
    have hX_sa : StronglyAdapted ℱ X := hX_pred.stronglyAdapted
    have hsm : StronglyMeasurable (stoppedProcess X τ T) :=
      hX_sa.stronglyMeasurable_stoppedProcess hX_cont hτ_st T
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      R_bound).exists_bound_of_continuousOn hF.continuous.continuousOn
    refine Integrable.of_bound (hF.continuous.comp_stronglyMeasurable hsm).aestronglyMeasurable C
      (.of_forall fun ω ↦ hC _ (by simpa [Metric.mem_closedBall] using hstop_bd ω))
  have hMT_int : Integrable M_T P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k) (hKτ_bi k) T).integrable
        one_le_two
  have hMT_zero : ∫ ω, M_T ω ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hB_cont k) (hKτ_bi k) T).integrable
        one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦
      (hB.coord_isFilteredPreBrownianReal k).integral_itoIntegral_eq_zero (hB_cont k) (hKτ_bi k) T
  have hDT_int : Integrable D_T P := by
    refine ((hFstop_int.sub (integrable_const (F x₀_val))).sub hMT_int).congr ?_
    filter_upwards [hae_id] with ω hω; dsimp only [Pi.sub_apply]; linarith
  refine ⟨hFstop_int, hDT_int, ?_⟩
  have hsub_int : (∫ ω, F (stoppedProcess X τ T ω) ∂P) - F x₀_val =
      ∫ ω, (F (stoppedProcess X τ T ω) - F x₀_val) ∂P := by
    rw [integral_sub hFstop_int (integrable_const (F x₀_val)), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  rw [hsub_int, integral_congr_ae hae_id, integral_add hMT_int hDT_int, hMT_zero, zero_add]

private lemma integrableOn_mul_stopped_delay_path
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R > 0, IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {R R' : ℝ} (hR : 0 < R) (hx₀R : ‖x₀‖ ≤ R) (hRR' : R ≤ R') {n : ℕ} (hn : 0 < n)
    {M : ℝ≥0 → ℝ} (hM_int : IntegrableOn M (Set.Icc 0 T) nnvolume)
    (hM_nn : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ M s) (ω : Ω) :
    IntegrableOn (fun s : ℝ≥0 ↦ M s *
      (if (s : WithTop ℝ≥0) ≤ exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω then
        ‖caratheodoryApprox hB T b σ x₀ R' n s ω - caratheodoryDelay hB T b σ x₀ R' n s ω‖
      else 0)) (Set.Icc 0 T) nnvolume := by
  have hR' : 0 < R' := hR.trans_le hRR'
  have hball' := hball R' hR'
  have hXc := continuous_caratheodoryApprox hB hreg hR'.le hball' x₀ hn
  have hset : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ exitBallTime
      (caratheodoryApprox hB T b σ x₀ R' n) R ω} :=
    measurableSet_le WithTop.continuous_coe.measurable measurable_const
  have hlc : Measurable (fun s : ℝ≥0 ↦ caratheodoryDelay hB T b σ x₀ R' n s ω) :=
    ((isStronglyPredictable_caratheodoryDelay hℱ hB hB_cont hT hreg hR'.le hball' x₀ hn).mono
      ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
  have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦
      if (s : WithTop ℝ≥0) ≤ exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω then
        ‖caratheodoryApprox hB T b σ x₀ R' n s ω - caratheodoryDelay hB T b σ x₀ R' n s ω‖
      else 0) (nnvolume.restrict (Set.Icc 0 T)) :=
    (((hXc ω).measurable.sub hlc).norm.ite hset measurable_const).aestronglyMeasurable
  refine (hM_int.const_mul (2 * R)).mono' (hM_int.aestronglyMeasurable.mul hsm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hbd : (if (s : WithTop ℝ≥0) ≤ exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω then
      ‖caratheodoryApprox hB T b σ x₀ R' n s ω - caratheodoryDelay hB T b σ x₀ R' n s ω‖
      else 0) ≤ 2 * R := by
    split_ifs with hle
    · have h1 := norm_le_of_le_exitBallTime (hXc ω)
        (by rw [caratheodoryApprox_zero]; exact hx₀R) hle
      have h2 := norm_delay_le_of_le_exitBallTime hB hreg hR'.le hball' hx₀R hn hle
      linarith [norm_sub_le (caratheodoryApprox hB T b σ x₀ R' n s ω)
        (caratheodoryDelay hB T b σ x₀ R' n s ω)]
    · linarith
  have hnn : 0 ≤ (if (s : WithTop ℝ≥0) ≤ exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω
      then ‖caratheodoryApprox hB T b σ x₀ R' n s ω - caratheodoryDelay hB T b σ x₀ R' n s ω‖
      else 0) := by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hM_nn s hs) hnn)]
  nlinarith [hM_nn s hs]

private lemma integral_mul_stopped_delay_le
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R > 0, IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {R R' : ℝ} (hR : 0 < R) (hx₀R : ‖x₀‖ ≤ R) (hRR' : R ≤ R') {n : ℕ} (hn : 0 < n)
    {M : ℝ≥0 → ℝ} (hM_int : IntegrableOn M (Set.Icc 0 T) nnvolume)
    (hM_nn : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ M s) {δ : ℝ}
    (hdelay : ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
      let X := caratheodoryApprox hB T b σ x₀ R' n
      let Xd := caratheodoryDelay hB T b σ x₀ R' n
      ∫ ω, (if (s : WithTop ℝ≥0) ≤ exitBallTime X R ω then ‖X s ω - Xd s ω‖ else 0) ∂P ≤ δ) :
    Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, M s *
      (if (s : WithTop ℝ≥0) ≤ exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω then
        ‖caratheodoryApprox hB T b σ x₀ R' n s ω - caratheodoryDelay hB T b σ x₀ R' n s ω‖
      else 0) ∂nnvolume) P ∧
      ∫ ω, (∫ s in Set.Icc 0 T, M s *
        (if (s : WithTop ℝ≥0) ≤ exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω then
          ‖caratheodoryApprox hB T b σ x₀ R' n s ω - caratheodoryDelay hB T b σ x₀ R' n s ω‖
        else 0) ∂nnvolume) ∂P ≤
        (∫ s in Set.Icc 0 T, M s ∂nnvolume) * δ := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hR' : 0 < R' := hR.trans_le hRR'
  have hball' := hball R' hR'
  let X := caratheodoryApprox hB T b σ x₀ R' n
  let Xd := caratheodoryDelay hB T b σ x₀ R' n
  let τ := exitBallTime X R
  let e : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then ‖X s ω - Xd s ω‖ else 0
  have hX_cont := continuous_caratheodoryApprox hB hreg hR'.le hball' x₀ hn
  have hX_ad := adapted_caratheodoryApprox hℱ hB hB_cont hreg hR'.le hball' x₀ hn
  have hX_pred := isStronglyPredictable_caratheodoryApprox hℱ hB hB_cont hreg hR'.le hball' x₀ hn
  have hXd_pred := isStronglyPredictable_caratheodoryDelay hℱ hB hB_cont hT hreg hR'.le hball' x₀ hn
  have he_meas : Measurable (Function.uncurry e) := by
    have hset : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} :=
      measurableSet_le (WithTop.continuous_coe.measurable.comp measurable_fst)
        ((measurable_exitBallTime (fun t ↦ (hX_ad t).mono (ℱ.le t) le_rfl) hX_cont R).comp
          measurable_snd)
    exact (((hX_pred.mono ℱ.predictable_le_prod).measurable.sub
      (hXd_pred.mono ℱ.predictable_le_prod).measurable).norm).ite hset measurable_const
  have he_le : ∀ s ω, e s ω ≤ 2 * R := fun s ω ↦ by
    dsimp only [e]
    split_ifs with hs
    · have h1 := norm_le_of_le_exitBallTime (hX_cont ω)
        (by rw [caratheodoryApprox_zero]; exact hx₀R) hs
      have h2 := norm_delay_le_of_le_exitBallTime hB hreg hR'.le hball' hx₀R hn hs
      linarith [norm_sub_le (X s ω) (Xd s ω)]
    · linarith
  have he_nn : ∀ s ω, 0 ≤ e s ω := fun s ω ↦ by
    dsimp only [e]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Icc 0 T)
  have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ M p.1 * e p.1 p.2) (μT.prod P) := by
    have hM_sm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ M p.1) (μT.prod P) :=
      hM_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ (2 * R * M p.1) * (1 : ℝ)) (μT.prod P) :=
      (hM_int.const_mul (2 * R)).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' (hM_sm.mul he_meas.aestronglyMeasurable) ?_
    have hae_T : ∀ᵐ p : ℝ≥0 × Ω ∂(μT.prod P), p.1 ∈ Set.Icc (0 : ℝ≥0) T :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
        ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ .of_forall fun _ ↦ hs)
    filter_upwards [hae_T] with ⟨s, ω⟩ hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hM_nn s hs) (he_nn s ω)), mul_one]
    have hmul := mul_le_mul_of_nonneg_left (he_le s ω) (hM_nn s hs); linarith
  refine ⟨hprod_int.integral_prod_right, ?_⟩
  have hswap : ∫ ω, (∫ s in Set.Icc 0 T, M s * e s ω ∂nnvolume) ∂P =
      ∫ s in Set.Icc 0 T, (∫ ω, M s * e s ω ∂P) ∂nnvolume := by
    simpa [μT] using (integral_integral_swap hprod_int).symm
  change ∫ ω, (∫ s in Set.Icc 0 T, M s * e s ω ∂nnvolume) ∂P ≤ _
  rw [hswap]
  have hinner : IntegrableOn (fun s ↦ ∫ ω, M s * e s ω ∂P) (Set.Icc 0 T) nnvolume :=
    hprod_int.integral_prod_left
  calc ∫ s in Set.Icc 0 T, (∫ ω, M s * e s ω ∂P) ∂nnvolume
      = ∫ s in Set.Icc 0 T, M s * (∫ ω, e s ω ∂P) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Icc fun s _ ↦ integral_const_mul _ _
    _ ≤ ∫ s in Set.Icc 0 T, M s * δ ∂nnvolume := by
        refine setIntegral_mono_on ?_ (hM_int.mul_const δ) measurableSet_Icc fun s hs ↦
          mul_le_mul_of_nonneg_left (hdelay s hs) (hM_nn s hs)
        exact hinner.congr_fun (fun s _ ↦ integral_const_mul _ _) measurableSet_Icc
    _ = (∫ s in Set.Icc 0 T, M s ∂nnvolume) * δ := integral_mul_const _ _

private lemma integrableOn_stopped_ito_drift
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F)
    {T : ℝ≥0} (X b_vec : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (σ_vec : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (hX_cont : Continuous X)
    (hb : ∀ i : Fin d, IntegrableOn (fun s ↦ (b_vec s).ofLp i) (Set.Iic T) nnvolume)
    (hσ : ∀ k i, MemLp (fun s ↦ (σ_vec k s).ofLp i) 2 (nnvolume.restrict (Set.Ioc 0 T)))
    (τ : WithTop ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦
      if (s : WithTop ℝ≥0) ≤ τ then
        fderiv ℝ F (X s) (b_vec s) + (1 / 2 : ℝ) * ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ F) (X s) (σ_vec k s) (σ_vec k s)
      else 0) (Set.Icc 0 T) nnvolume := by
  have h1 := integrableOn_vector_ito_drift hF hX_cont hb hσ
  have hset : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} :=
    measurableSet_le WithTop.continuous_coe.measurable measurable_const
  have hind : (fun s : ℝ≥0 ↦
      if (s : WithTop ℝ≥0) ≤ τ then
        fderiv ℝ F (X s) (b_vec s) + (1 / 2 : ℝ) * ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ F) (X s) (σ_vec k s) (σ_vec k s)
      else 0) =
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ}.indicator (fun s ↦
        fderiv ℝ F (X s) (b_vec s) + (1 / 2 : ℝ) * ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ F) (X s) (σ_vec k s) (σ_vec k s)) := by
    ext s; simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [hind, show Set.Icc (0 : ℝ≥0) T = Set.Iic T by ext s; simp]
  exact h1.indicator hset

end CommonHelpers

section Stage1Lyapunov

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

private lemma lyapunov_compact_error_bound
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW : ContDiff ℝ 2 W)
    {R θ : ℝ} (hθ : 0 < θ) :
    ∃ C > 0, ∃ ρ > 0,
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ W x‖ ≤ C) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖fderiv ℝ W x - fderiv ℝ W y‖ +
            ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
            θ + (2 * C / ρ) * ‖x - y‖) := by
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  have hc1 : Continuous (fderiv ℝ W) := (hW.fderiv_right (m := 1) (by norm_num)).continuous
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ W)) :=
    ((hW.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let M₀ : ℝ := max 1 (max C₁ C₂)
  let C : ℝ := M₀ + M₀
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_pos : 0 < C := by positivity
  have hC1_le : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ W x‖ ≤ C := by
    intro x hx
    have h1 : ‖fderiv ℝ W x‖ ≤ M₀ := (hC₁ x hx).trans ((le_max_left C₁ C₂).trans (le_max_right 1 _))
    dsimp only [C]; linarith
  have hCsum_le : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖fderiv ℝ W x‖ + ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ C := fun x hx ↦ by
    have h1 : ‖fderiv ℝ W x‖ ≤ M₀ := (hC₁ x hx).trans ((le_max_left C₁ C₂).trans (le_max_right 1 _))
    have h2 : ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ M₀ :=
      (hC₂ x hx).trans ((le_max_right C₁ C₂).trans (le_max_right 1 _))
    dsimp only [C]; linarith
  obtain ⟨ρ₁, hρ₁, hd1⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hc1.continuousOn)
      (θ / 2) (half_pos hθ)
  obtain ⟨ρ₂, hρ₂, hd2⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hc2.continuousOn)
      (θ / 2) (half_pos hθ)
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  refine ⟨C, hC_pos, ρ, hρ, hC1_le, fun x hx y hy ↦ ?_⟩
  by_cases hxy : ‖x - y‖ < ρ
  · have h1 := hd1 x hx y hy (by rw [dist_eq_norm]; exact hxy.trans_le (min_le_left _ _))
    have h2 := hd2 x hx y hy (by rw [dist_eq_norm]; exact hxy.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h1 h2
    have hpos : 0 ≤ (2 * C / ρ) * ‖x - y‖ := by positivity
    linarith
  · push Not at hxy
    have h2C : ‖fderiv ℝ W x - fderiv ℝ W y‖ +
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ 2 * C := by
      linarith [norm_sub_le (fderiv ℝ W x) (fderiv ℝ W y),
        norm_sub_le (fderiv ℝ (fderiv ℝ W) x) (fderiv ℝ (fderiv ℝ W) y),
        hCsum_le x hx, hCsum_le y hy]
    have h1le : 1 ≤ ‖x - y‖ / ρ := (one_le_div hρ).mpr hxy
    have h2C_le : 2 * C ≤ (2 * C / ρ) * ‖x - y‖ := by
      calc 2 * C = (2 * C) * 1 := (mul_one _).symm
        _ ≤ (2 * C) * (‖x - y‖ / ρ) := mul_le_mul_of_nonneg_left h1le (by positivity)
        _ = (2 * C / ρ) * ‖x - y‖ := by ring
    linarith

private lemma lyapunov_ito_drift_diff_le
    {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {T : ℝ≥0} (hreg : IsCaratheodoryCoeff T b σ)
    {R : ℝ} {s : ℝ≥0} (hs : s ≤ T)
    {x y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ R) :
    (fderiv ℝ W x (b s y) + (1 / 2 : ℝ) * ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ W) x (matrixColVec (σ s y) k) (matrixColVec (σ s y) k)) -
      (fderiv ℝ W y (b s y) + (1 / 2 : ℝ) * ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ W) y (matrixColVec (σ s y) k) (matrixColVec (σ s y) k)) ≤
      (‖fderiv ℝ W x - fderiv ℝ W y‖ +
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖) *
        caratheodoryBallSup b σ R s := by
  have h1 : fderiv ℝ W x (b s y) - fderiv ℝ W y (b s y) ≤
      ‖fderiv ℝ W x - fderiv ℝ W y‖ * ‖b s y‖ :=
    (le_abs_self _).trans (abs_clm_apply_le (fderiv ℝ W x - fderiv ℝ W y) (b s y))
  have h2 : ∑ k : Fin m,
      (fderiv ℝ (fderiv ℝ W) x (matrixColVec (σ s y) k) (matrixColVec (σ s y) k) -
       fderiv ℝ (fderiv ℝ W) y (matrixColVec (σ s y) k) (matrixColVec (σ s y) k)) ≤
      ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ * sdeFrobeniusSq (σ s y) := by
    rw [sdeFrobeniusSq_def, ← sum_norm_matrixColVec_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have heq : fderiv ℝ (fderiv ℝ W) x (matrixColVec (σ s y) k) (matrixColVec (σ s y) k) -
        fderiv ℝ (fderiv ℝ W) y (matrixColVec (σ s y) k) (matrixColVec (σ s y) k) =
        ((fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) (matrixColVec (σ s y) k))
          (matrixColVec (σ s y) k) := rfl
    rw [heq, sq]
    calc ((fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) (matrixColVec (σ s y) k))
            (matrixColVec (σ s y) k)
        ≤ ‖((fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) (matrixColVec (σ s y) k))
            (matrixColVec (σ s y) k)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖(fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) (matrixColVec (σ s y) k)‖ *
            ‖matrixColVec (σ s y) k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ * ‖matrixColVec (σ s y) k‖) *
            ‖matrixColVec (σ s y) k‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ *
            (‖matrixColVec (σ s y) k‖ * ‖matrixColVec (σ s y) k‖) := mul_assoc _ _ _
  have hM := le_caratheodoryBallSup hreg hs hy
  have hbn : ‖b s y‖ ≤ caratheodoryBallSup b σ R s := by
    linarith [sdeFrobeniusSq_nonneg (σ s y)]
  have hsn : (1 / 2 : ℝ) * sdeFrobeniusSq (σ s y) ≤ caratheodoryBallSup b σ R s := by
    linarith [norm_nonneg (b s y), sdeFrobeniusSq_nonneg (σ s y)]
  have hsub_sum :
      (∑ k : Fin m, fderiv ℝ (fderiv ℝ W) x (matrixColVec (σ s y) k) (matrixColVec (σ s y) k)) -
      (∑ k : Fin m, fderiv ℝ (fderiv ℝ W) y (matrixColVec (σ s y) k) (matrixColVec (σ s y) k)) =
      ∑ k : Fin m,
        (fderiv ℝ (fderiv ℝ W) x (matrixColVec (σ s y) k) (matrixColVec (σ s y) k) -
         fderiv ℝ (fderiv ℝ W) y (matrixColVec (σ s y) k) (matrixColVec (σ s y) k)) :=
    (Finset.sum_sub_distrib _ _).symm
  have hterm1 := mul_le_mul_of_nonneg_left hbn (norm_nonneg (fderiv ℝ W x - fderiv ℝ W y))
  have hterm2 := mul_le_mul_of_nonneg_left hsn
    (norm_nonneg (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y))
  linarith

/-- **Uniform-in-truncation Lyapunov non-explosion bound**: under `HasCoerciveLyapunovBound`, for
any lower radius threshold `Rmin` and tolerance `η > 0`, there exist `R > max ‖x₀‖ Rmin` and
`N ≥ 1` such that for all `n ≥ N` and all truncation radii `R' ≥ R`, the probability that
`caratheodoryApprox ... R' n` exits the ball of radius `R` by time `T` is at most
`ENNReal.ofReal η`. -/
theorem exists_lyapunov_exitBallTime_prob_le
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {f : ℝ≥0 → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R > 0, IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (hlyap : HasCoerciveLyapunovBound T b σ f V γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Rmin : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, max ‖x₀‖ Rmin < R ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ R' : ℝ, R ≤ R' →
      P {ω | exitBallTime (caratheodoryApprox hB T b σ x₀ R' n) R ω ≤ (T : WithTop ℝ≥0)} ≤
        ENNReal.ofReal η := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let W := lyapunovComposite V γ
  have hW_c2 : ContDiff ℝ 2 W := contDiff_lyapunovComposite hlyap
  have hW_nn : ∀ x, 0 ≤ W x := lyapunovComposite_nonneg hlyap
  let I_f : ℝ := ∫ s in Set.Icc 0 T, f s ∂nnvolume
  have hI_f_nn : 0 ≤ I_f := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hlyap.f_nonneg s hs
  let B_L : ℝ := W x₀ + I_f + 1
  have hB_L_pos : 0 < B_L := by linarith [hW_nn x₀]
  let K : ℝ := B_L / η
  have hK_pos : 0 < K := div_pos hB_L_pos hη
  have hcoerc : {x : EuclideanSpace ℝ (Fin d) | K ≤ W x} ∈
      Bornology.cobounded (EuclideanSpace ℝ (Fin d)) :=
    (tendsto_lyapunovComposite_cobounded hlyap).eventually (eventually_ge_atTop K)
  obtain ⟨R₀, hR₀⟩ := (Bornology.isBounded_compl_iff.mpr hcoerc).subset_closedBall 0
  let R : ℝ := max (max ‖x₀‖ Rmin) R₀ + 1
  have hR_gt : max ‖x₀‖ Rmin < R := by dsimp only [R]; linarith [le_max_left (max ‖x₀‖ Rmin) R₀]
  have hx₀R : ‖x₀‖ < R := lt_of_le_of_lt (le_max_left _ _) hR_gt
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg x₀) hx₀R
  have hW_ge_K : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ → K ≤ W x := fun x hx ↦ by
    by_contra hlt
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ := hR₀ hlt
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    dsimp only [R] at hx; linarith [le_max_right (max ‖x₀‖ Rmin) R₀]
  let M : ℝ≥0 → ℝ := caratheodoryBallSup b σ R
  have hM_int : IntegrableOn M (Set.Icc 0 T) nnvolume := hball R hR_pos
  have hM_nn : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ M s := fun s hs ↦ by
    linarith [le_caratheodoryBallSup hreg (R := R) hs.2 (x := 0) (by simp [hR_pos.le]),
      norm_nonneg (b s 0), sdeFrobeniusSq_nonneg (σ s 0)]
  let I_M : ℝ := ∫ s in Set.Icc 0 T, M s ∂nnvolume
  have hI_M_nn : 0 ≤ I_M := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hM_nn s hs
  let θ : ℝ := (1 / 2 : ℝ) / (I_M + 1)
  have hθ_pos : 0 < θ := by positivity
  obtain ⟨C, hC_pos, ρ, hρ_pos, hC_df, hC_err⟩ := lyapunov_compact_error_bound (R := R) hW_c2 hθ_pos
  let δ_delay : ℝ := (1 / 2 : ℝ) / ((2 * C / ρ) * (I_M + 1))
  have hδ_pos : 0 < δ_delay := by positivity
  obtain ⟨N, hN1, hdelay⟩ := exists_nat_integral_stopped_delay_le hℱ hB hB_cont hT hreg hball
    x₀ hR_pos hδ_pos
  refine ⟨R, hR_gt, N, hN1, fun n hn R' hRR' ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hN1.trans hn)
  have hR'_pos : 0 < R' := hR_pos.trans_le hRR'
  have hball' := hball R' hR'_pos
  let X := caratheodoryApprox hB T b σ x₀ R' n
  let Xd := caratheodoryDelay hB T b σ x₀ R' n
  let τ := exitBallTime X R
  have hX_cont := continuous_caratheodoryApprox hB hreg hR'_pos.le hball' x₀ hn_pos
  have hX_ad := adapted_caratheodoryApprox hℱ hB hB_cont hreg hR'_pos.le hball' x₀ hn_pos
  have hX_pred := isStronglyPredictable_caratheodoryApprox hℱ hB hB_cont hreg hR'_pos.le hball'
    x₀ hn_pos
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_exitBallTime hX_ad hX_cont R
  let b_vec : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    caratheodoryTruncDrift R' b s (Xd s ω)
  let σ_vec : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun k s ω ↦
    if s ≤ T then matrixColVec (caratheodoryTruncSigma R' σ s (Xd s ω)) k else 0
  have hσ_coord : ∀ k i, (fun s ω ↦ (σ_vec k s ω).ofLp i) =
      fun s ω ↦ if s ≤ T then caratheodoryTruncSigma R' σ s (Xd s ω) i k else 0 := by
    intro k i; ext s ω; dsimp only [σ_vec]; split_ifs <;> simp [matrixColVec_apply]
  have hσ_bi : ∀ k i, BrownianIntegrable ℱ P (fun s ω ↦ (σ_vec k s ω).ofLp i) := fun k i ↦ by
    rw [hσ_coord k i]
    exact brownianIntegrable_sigma_caratheodoryDelay hℱ hB hB_cont hT hreg hR'_pos.le hball'
      x₀ hn_pos i k
  have hKτ_bi : ∀ k : Fin m, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤
        τ ω then fderiv ℝ W (X s ω) (σ_vec k s ω) else 0) := by
    intro k
    refine brownianIntegrable_of_sq_le_Icc (hM_int.const_mul (C ^ 2))
      (((locallyBrownianIntegrable_fderiv_apply hW_c2 hX_pred hX_cont
        (fun i ↦ (hσ_bi k i).locallyBrownianIntegrable)).ite_le hτ_st).isStronglyPredictable) ?_ ?_
    · intro s hs ω
      by_cases hst : (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left hst]
        have hXs : ‖X s ω‖ ≤ R := norm_le_of_le_exitBallTime (hX_cont ω)
          (by rw [caratheodoryApprox_zero]; exact hx₀R.le) hst
        have hXds := norm_delay_le_of_le_exitBallTime hB hreg hR'_pos.le hball' hx₀R.le hn_pos hst
        have hdf : ‖fderiv ℝ W (X s ω)‖ ≤ C :=
          hC_df _ (by simpa [Metric.mem_closedBall] using hXs)
        have hcol_eq : σ_vec k s ω = matrixColVec (σ s (Xd s ω)) k := by
          dsimp only [σ_vec]; rw [ite_eq_left hs,
            caratheodoryTruncSigma_eq_of_norm_le (hXds.trans hRR')]
        rw [hcol_eq]
        have hcol_sq : ‖matrixColVec (σ s (Xd s ω)) k‖ ^ 2 ≤ M s := by
          have h1 : ‖matrixColVec (σ s (Xd s ω)) k‖ ^ 2 ≤ sdeFrobeniusSq (σ s (Xd s ω)) := by
            rw [sdeFrobeniusSq_def, ← sum_norm_matrixColVec_sq]
            exact Finset.single_le_sum (f := fun j ↦ ‖matrixColVec (σ s (Xd s ω)) j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
          linarith [le_caratheodoryBallSup hreg hs hXds, norm_nonneg (b s (Xd s ω))]
        have hle : |fderiv ℝ W (X s ω) (matrixColVec (σ s (Xd s ω)) k)| ≤
            C * ‖matrixColVec (σ s (Xd s ω)) k‖ :=
          (abs_clm_apply_le _ _).trans (mul_le_mul_of_nonneg_right hdf (norm_nonneg _))
        calc (fderiv ℝ W (X s ω) (matrixColVec (σ s (Xd s ω)) k)) ^ 2
            = |fderiv ℝ W (X s ω) (matrixColVec (σ s (Xd s ω)) k)| ^ 2 := (sq_abs _).symm
          _ ≤ (C * ‖matrixColVec (σ s (Xd s ω)) k‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = C ^ 2 * ‖matrixColVec (σ s (Xd s ω)) k‖ ^ 2 := mul_pow _ _ _
          _ ≤ C ^ 2 * M s := mul_le_mul_of_nonneg_left hcol_sq (sq_nonneg C)
      · rw [ite_eq_right hst, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg C) (hM_nn s ⟨zero_le, hs⟩)
    · intro s hs ω
      have h0 : σ_vec k s ω = 0 := by simp [σ_vec, hs.not_ge]
      split_ifs <;> simp [h0]
  have hb_int : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b_vec s ω).ofLp i) (Set.Iic T) nnvolume :=
    fun i ↦ .of_forall fun ω ↦ by
      have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (ae_integrable_drift_caratheodoryDelay hB hT hreg hR'_pos.le hball' x₀ hn_pos ω)
      rwa [show Set.Iic T = Set.Icc (0 : ℝ≥0) T by ext s; simp]
  have hX_eq : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp i = (X 0 ω).ofLp i +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ_vec k s ω').ofLp i) t ω +
      ∫ s in Set.Iic t, (b_vec s ω).ofLp i ∂nnvolume := fun i ↦
    (caratheodoryApprox_localIto_ae_eq hℱ hB hB_cont hT hreg hR'_pos.le hball' x₀ hn_pos i).mono
      fun ω hω t ht ↦ by
        have hσeq : (fun k s ω' ↦ (σ_vec k s ω').ofLp i) = fun k s ω' ↦
            if s ≤ T then caratheodoryTruncSigma R' σ s (Xd s ω') i k else 0 := by
          funext k s ω'; exact congrFun (congrFun (hσ_coord k i) s) ω'
        rw [hσeq]; exact hω t ht
  obtain ⟨hWstop_int, hDT_int, hito_eq⟩ := stopped_vector_ito_integral_eq hB hB_cont hW_c2 hX_pred
    hX_cont (caratheodoryApprox_zero hB T b σ x₀ R' n)
    (fun k i ↦ (hσ_bi k i).locallyBrownianIntegrable) hb_int hX_eq hτ_st
    (fun ω ↦ norm_stoppedProcess_exitBallTime_le (hX_cont ω)
      (by rw [caratheodoryApprox_zero]; exact hx₀R.le) T)
    hKτ_bi
  let e : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then ‖X s ω - Xd s ω‖ else 0
  obtain ⟨he_int_raw, he_bound⟩ := integral_mul_stopped_delay_le hℱ hB hB_cont hT hreg hball x₀
    hR_pos hx₀R.le hRR' hn_pos hM_int hM_nn (hdelay n hn R' hRR')
  have he_int : Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, M s * e s ω ∂nnvolume) P := he_int_raw
  have hDT_le : ∫ ω, (∫ s in Set.Icc 0 T,
      (if (s : WithTop ℝ≥0) ≤ τ ω then
        fderiv ℝ W (X s ω) (b_vec s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ W) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
      else 0) ∂nnvolume) ∂P ≤ I_f + 1 := by
    let rhs : Ω → ℝ :=
      fun ω ↦ I_f + θ * I_M + (2 * C / ρ) * ∫ s in Set.Icc 0 T, M s * e s ω ∂nnvolume
    have hrhs_int : Integrable rhs P :=
      (integrable_const (I_f + θ * I_M)).add (he_int.const_mul (2 * C / ρ))
    have hpw : ∀ ω, (∫ s in Set.Icc 0 T,
        (if (s : WithTop ℝ≥0) ≤ τ ω then
          fderiv ℝ W (X s ω) (b_vec s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
            fderiv ℝ (fderiv ℝ W) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
        else 0) ∂nnvolume) ≤ rhs ω := fun ω ↦ by
      have hbound_s : ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
          (if (s : WithTop ℝ≥0) ≤ τ ω then
            fderiv ℝ W (X s ω) (b_vec s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
              fderiv ℝ (fderiv ℝ W) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
          else 0) ≤ f s + θ * M s + (2 * C / ρ) * (M s * e s ω) := fun s hs ↦ by
        by_cases hst : (s : WithTop ℝ≥0) ≤ τ ω
        · rw [ite_eq_left hst]
          have hXs : ‖X s ω‖ ≤ R := norm_le_of_le_exitBallTime (hX_cont ω)
            (by rw [caratheodoryApprox_zero]; exact hx₀R.le) hst
          have hXds := norm_delay_le_of_le_exitBallTime hB hreg hR'_pos.le hball' hx₀R.le hn_pos hst
          have hb_eq : b_vec s ω = b s (Xd s ω) :=
            caratheodoryTruncDrift_eq_of_norm_le (hXds.trans hRR')
          have hσ_eq : ∀ k : Fin m, σ_vec k s ω = matrixColVec (σ s (Xd s ω)) k := fun k ↦ by
            dsimp only [σ_vec]; rw [ite_eq_left hs.2,
              caratheodoryTruncSigma_eq_of_norm_le (hXds.trans hRR')]
          rw [hb_eq, Finset.sum_congr rfl fun k _ ↦ by rw [hσ_eq k]]
          have hgen := lyapunovComposite_ito_drift_le hlyap hs (Xd s ω)
          have hdiff := lyapunov_ito_drift_diff_le (W := W) hreg hs.2 hXds (x := X s ω)
          have herr := hC_err (X s ω) (by simpa [Metric.mem_closedBall] using hXs)
            (Xd s ω) (by simpa [Metric.mem_closedBall, Xd] using hXds)
          have herr_mul := mul_le_mul_of_nonneg_right herr (hM_nn s hs)
          have he_eq : e s ω = ‖X s ω - Xd s ω‖ := ite_eq_left hst
          rw [he_eq]; linarith
        · rw [ite_eq_right hst]
          have he_eq : e s ω = 0 := ite_eq_right hst
          rw [he_eq, mul_zero, mul_zero, add_zero]
          exact add_nonneg (hlyap.f_nonneg s hs) (mul_nonneg hθ_pos.le (hM_nn s hs))
      have hlhs_int := integrableOn_stopped_ito_drift hW_c2 (fun s ↦ X s ω) (fun s ↦ b_vec s ω)
        (fun k s ↦ σ_vec k s ω) (hX_cont ω)
        (fun i ↦ by
          have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
            (ae_integrable_drift_caratheodoryDelay hB hT hreg hR'_pos.le hball' x₀ hn_pos ω)
          rwa [show Set.Iic T = Set.Icc (0 : ℝ≥0) T by ext s; simp])
        (fun k i ↦ by
          have hsm_k : AEStronglyMeasurable (fun s ↦ (σ_vec k s ω).ofLp i)
              (nnvolume.restrict (Set.Ioc 0 T)) :=
            (((hσ_bi k i).isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
              (measurable_id.prodMk
                (measurable_const : Measurable fun _ : ℝ≥0 ↦ ω))).aestronglyMeasurable
          rw [memLp_two_iff_integrable_sq hsm_k]
          refine (IntegrableOn.mono_set hball'
            (fun s (hs : s ∈ Set.Ioc 0 T) ↦ ⟨zero_le, hs.2⟩)).mono' (hsm_k.pow 2) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), congrFun (congrFun (hσ_coord k i) s) ω,
            ite_eq_left hs.2]
          exact sq_caratheodoryTruncSigma_le hreg hR'_pos.le hs.2 _ i k) (τ ω)
      have he_s_int : IntegrableOn (fun s ↦ M s * e s ω) (Set.Icc 0 T) nnvolume :=
        integrableOn_mul_stopped_delay_path hℱ hB hB_cont hT hreg hball x₀ hR_pos
          hx₀R.le hRR' hn_pos hM_int hM_nn ω
      have hfθ_int : IntegrableOn (fun s ↦ f s + θ * M s) (Set.Icc 0 T) nnvolume :=
        hlyap.integrable_f.add (hM_int.const_mul θ)
      have hrhs_s_int : IntegrableOn (fun s ↦ f s + θ * M s + (2 * C / ρ) * (M s * e s ω))
          (Set.Icc 0 T) nnvolume :=
        hfθ_int.add (he_s_int.const_mul (2 * C / ρ))
      calc (∫ s in Set.Icc 0 T,
            (if (s : WithTop ℝ≥0) ≤ τ ω then
              fderiv ℝ W (X s ω) (b_vec s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
                fderiv ℝ (fderiv ℝ W) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
            else 0) ∂nnvolume)
          ≤ ∫ s in Set.Icc 0 T, (f s + θ * M s + (2 * C / ρ) * (M s * e s ω)) ∂nnvolume :=
            setIntegral_mono_on hlhs_int hrhs_s_int measurableSet_Icc hbound_s
        _ = rhs ω := by
            rw [integral_add hfθ_int (he_s_int.const_mul (2 * C / ρ)),
              integral_add hlyap.integrable_f (hM_int.const_mul θ),
              integral_const_mul, integral_const_mul]
    have hθ_le : θ * I_M ≤ 1 / 2 := by
      dsimp only [θ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    have hdel_le : (2 * C / ρ) * (I_M * δ_delay) ≤ 1 / 2 := by
      dsimp only [δ_delay]
      have h1 : (2 * C / ρ) * (I_M * ((1 / 2 : ℝ) / ((2 * C / ρ) * (I_M + 1)))) =
          (1 / 2 : ℝ) * (I_M / (I_M + 1)) := by field_simp
      have hfrac : I_M / (I_M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    calc ∫ ω, (∫ s in Set.Icc 0 T,
          (if (s : WithTop ℝ≥0) ≤ τ ω then
            fderiv ℝ W (X s ω) (b_vec s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
              fderiv ℝ (fderiv ℝ W) (X s ω) (σ_vec k s ω) (σ_vec k s ω)
          else 0) ∂nnvolume) ∂P
        ≤ ∫ ω, rhs ω ∂P := integral_mono hDT_int hrhs_int hpw
      _ = (I_f + θ * I_M) + (2 * C / ρ) * ∫ ω, (∫ s in Set.Icc 0 T, M s * e s ω ∂nnvolume) ∂P := by
          dsimp only [rhs]
          rw [integral_add (integrable_const (I_f + θ * I_M)) (he_int.const_mul (2 * C / ρ)),
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
      _ ≤ (I_f + θ * I_M) + (2 * C / ρ) * (I_M * δ_delay) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left he_bound (by positivity))
      _ ≤ I_f + 1 := by linarith
  exact markov_prob_le_of_integral_le (B := B_L) (fun ω ↦ hW_nn _) hWstop_int hK_pos
    (fun ω hω ↦ hW_ge_K _ (norm_stoppedProcess_exitBallTime_ge_of_le (hX_cont ω) hω))
    (by linarith) (by dsimp only [K]; rw [div_div_cancel₀ hB_L_pos.ne'])

end Stage1Lyapunov

section Stage2Osgood

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

private lemma sdeFrobeniusSq_sub_le (A B : Matrix (Fin d) (Fin m) ℝ) :
    sdeFrobeniusSq (A - B) ≤ 2 * sdeFrobeniusSq A + 2 * sdeFrobeniusSq B := by
  simp only [sdeFrobeniusSq_def, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (A i j + B i j)]

private lemma eta_compact_error_bound {η : ℝ → ℝ} {ε₀ θ : ℝ}
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (hη_cont : ContinuousOn η (Set.Ico 0 1))
    (hη_mono : MonotoneOn η (Set.Ico 0 1))
    (hη_nn : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) :
    ∃ ρ₁ > 0, ∀ u ∈ Set.Icc (0 : ℝ) (ε₀ ^ 2), ∀ v ∈ Set.Icc (0 : ℝ) (ε₀ ^ 2),
      η u - η v ≤ θ + (η (ε₀ ^ 2) / ρ₁) * |u - v| := by
  have hsub : Set.Icc (0 : ℝ) (ε₀ ^ 2) ⊆ Set.Ico 0 1 := fun x hx ↦
    ⟨hx.1, hx.2.trans_lt (by nlinarith [hε₀.1, hε₀.2])⟩
  obtain ⟨ρ₁, hρ₁, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hη_cont.mono hsub)) θ hθ
  have hB_nn : 0 ≤ η (ε₀ ^ 2) := hη_nn _ (hsub ⟨sq_nonneg ε₀, le_rfl⟩)
  refine ⟨ρ₁, hρ₁, fun u hu v hv ↦ ?_⟩
  by_cases huv : |u - v| < ρ₁
  · have hlt := hd u hu v hv (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at hlt
    have hnn : 0 ≤ (η (ε₀ ^ 2) / ρ₁) * |u - v| := by positivity
    linarith [(abs_lt.mp hlt).2]
  · push Not at huv
    have hu_le : η u ≤ η (ε₀ ^ 2) := hη_mono (hsub hu) (hsub ⟨sq_nonneg ε₀, le_rfl⟩) hu.2
    have hv_nn : 0 ≤ η v := hη_nn v (hsub hv)
    have h1le : 1 ≤ |u - v| / ρ₁ := (one_le_div hρ₁).mpr huv
    have hmul : η (ε₀ ^ 2) ≤ (η (ε₀ ^ 2) / ρ₁) * |u - v| := by
      calc η (ε₀ ^ 2) = η (ε₀ ^ 2) * 1 := (mul_one _).symm
        _ ≤ η (ε₀ ^ 2) * (|u - v| / ρ₁) := mul_le_mul_of_nonneg_left h1le hB_nn
        _ = (η (ε₀ ^ 2) / ρ₁) * |u - v| := by ring
    linarith

private lemma isStoppingTime_min {τ₁ τ₂ : Ω → WithTop ℝ≥0}
    (h₁ : IsStoppingTime ℱ τ₁) (h₂ : IsStoppingTime ℱ τ₂) :
    IsStoppingTime ℱ (fun ω ↦ min (τ₁ ω) (τ₂ ω)) := by
  intro t
  have heq : {ω | min (τ₁ ω) (τ₂ ω) ≤ (t : WithTop ℝ≥0)} =
      {ω | τ₁ ω ≤ (t : WithTop ℝ≥0)} ∪ {ω | τ₂ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω; exact min_le_iff (a := τ₁ ω) (b := τ₂ ω) (c := (t : WithTop ℝ≥0))
  rw [heq]; exact (h₁ t).union (h₂ t)

private lemma osgood_drift_pointwise_le
    {T : ℝ≥0} {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {g : ℝ≥0 → ℝ} {ε₀ : ℝ} {ηMod : ℝ → ℝ → ℝ}
    (hreg : IsCaratheodoryCoeff T b σ) (hmono : HasLocalWeakMonotonicity T b σ g ε₀ ηMod)
    {R α c δ ε θ ρ₁ : ℝ} (hR_pos : 0 < R) (hα : α ∈ Set.Ioo 0 ε₀)
    (hc0 : 0 < c) (hc1 : c < 1) (hαc : α ^ 2 ≤ c) (hδ : 0 < δ) (hε : 0 < ε)
    (hθ : 0 < θ) (hρ₁ : 0 < ρ₁)
    (hη_err : ∀ u ∈ Set.Icc (0 : ℝ) (ε₀ ^ 2), ∀ v ∈ Set.Icc (0 : ℝ) (ε₀ ^ 2),
      ηMod R u - ηMod R v ≤ θ + (ηMod R (ε₀ ^ 2) / ρ₁) * |u - v|)
    {s : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ≥0) T)
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)}
    (hz : ‖x₁ - x₂‖ ≤ α) (hy₁ : ‖y₁‖ ≤ R) (hy₂ : ‖y₂‖ ≤ R) :
    let F := osgoodNormSqPotential (ηMod R) c δ ε
    let r₀ := (ε₀ - α) / 2
    let W_wt := (4 * δ⁻¹ + 8 * δ⁻¹ / r₀) * caratheodoryBallSup b σ R s +
      (2 * δ⁻¹ * (ηMod R (ε₀ ^ 2) / ρ₁)) * g s
    fderiv ℝ F (x₁ - x₂) (b s y₁ - b s y₂) + (1 / 2 : ℝ) * ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ F) (x₁ - x₂) (matrixColVec (σ s y₁ - σ s y₂) k)
          (matrixColVec (σ s y₁ - σ s y₂) k) ≤
      g s + δ⁻¹ * θ * g s + W_wt * ‖x₁ - y₁‖ + W_wt * ‖x₂ - y₂‖ := by
  set z := x₁ - x₂; set Ψ := osgoodSteklovPrimitive (ηMod R) c δ ε
  set M_s := caratheodoryBallSup b σ R s; set r₀ := (ε₀ - α) / 2
  set B_η := ηMod R (ε₀ ^ 2); set C₁ := 4 * δ⁻¹ + 8 * δ⁻¹ / r₀; set C₂ := 2 * δ⁻¹ * (B_η / ρ₁)
  have hα_lt_one : α < 1 := hα.2.trans hmono.eps0_mem.2
  have hr₀_pos : 0 < r₀ := half_pos (sub_pos.mpr hα.2)
  have hB_η_nn : 0 ≤ B_η := hmono.eta_nonneg R hR_pos (ε₀ ^ 2)
    ⟨sq_nonneg _, by nlinarith [hmono.eps0_mem.1, hmono.eps0_mem.2]⟩
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hM_nn : 0 ≤ M_s := by
    linarith [le_caratheodoryBallSup hreg (R := R) hs.2 (x := 0) (by simp [hR_pos.le]),
      norm_nonneg (b s 0), sdeFrobeniusSq_nonneg (σ s 0)]
  have hg_nn : 0 ≤ g s := hmono.g_nonneg s hs
  have hrad := osgoodNormSqPotential_ito_drift_le hc0 hc1 hδ hε
    (hmono.continuousOn_eta R hR_pos) (hmono.monotoneOn_eta R hR_pos)
    (hmono.eta_nonneg R hR_pos) z (b s y₁ - b s y₂) (σ s y₁ - σ s y₂)
  have hψ'_pos : 0 < deriv Ψ (‖z‖ ^ 2) :=
    deriv_osgoodSteklovPrimitive_pos hc0 hc1 hδ hε (hmono.continuousOn_eta R hR_pos)
      (hmono.eta_nonneg R hR_pos) _
  have hψ'_le : deriv Ψ (‖z‖ ^ 2) ≤ δ⁻¹ :=
    deriv_osgoodSteklovPrimitive_le_inv_delta hc0 hc1 hδ hε
      (hmono.continuousOn_eta R hR_pos) (hmono.eta_nonneg R hR_pos) _
  have hbdiff : ‖b s y₁ - b s y₂‖ ≤ 2 * M_s := (norm_sub_le _ _).trans <| by
    linarith [le_caratheodoryBallSup hreg hs.2 hy₁, le_caratheodoryBallSup hreg hs.2 hy₂,
      sdeFrobeniusSq_nonneg (σ s y₁), sdeFrobeniusSq_nonneg (σ s y₂)]
  have hsdiff : sdeFrobeniusSq (σ s y₁ - σ s y₂) ≤ 4 * M_s :=
    (sdeFrobeniusSq_sub_le _ _).trans <| by
      linarith [le_caratheodoryBallSup hreg hs.2 hy₁, le_caratheodoryBallSup hreg hs.2 hy₂,
        norm_nonneg (b s y₁), norm_nonneg (b s y₂)]
  have he_nn : 0 ≤ ‖x₁ - y₁‖ + ‖x₂ - y₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hZ_diff : ‖z - (y₁ - y₂)‖ ≤ ‖x₁ - y₁‖ + ‖x₂ - y₂‖ := by
    rw [show z - (y₁ - y₂) = (x₁ - y₁) - (x₂ - y₂) by dsimp only [z]; abel]; exact norm_sub_le _ _
  by_cases hgood : ‖x₁ - y₁‖ ≤ r₀ ∧ ‖x₂ - y₂‖ ≤ r₀
  · have hYd : ‖y₁ - y₂‖ ≤ ε₀ := by
      rw [show y₁ - y₂ = z - (z - (y₁ - y₂)) by abel]
      have h1 := norm_sub_le z (z - (y₁ - y₂))
      dsimp only [r₀] at hgood; linarith
    have hwm := hmono.weak_monotone R hR_pos y₁ y₂ (max_le hy₁ hy₂) hYd s hs
    have hinner_diff : 2 * inner ℝ z (b s y₁ - b s y₂) -
        2 * inner ℝ (y₁ - y₂) (b s y₁ - b s y₂) ≤ 4 * M_s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) := by
      have heq : inner ℝ (z - (y₁ - y₂)) (b s y₁ - b s y₂) =
          inner ℝ z (b s y₁ - b s y₂) - inner ℝ (y₁ - y₂) (b s y₁ - b s y₂) :=
        inner_sub_left _ _ _
      have hcs := real_inner_le_norm (z - (y₁ - y₂)) (b s y₁ - b s y₂)
      have hprod := mul_le_mul hZ_diff hbdiff (norm_nonneg _) he_nn
      linarith
    have hbracket : 2 * inner ℝ z (b s y₁ - b s y₂) + sdeFrobeniusSq (σ s y₁ - σ s y₂) ≤
        g s * ηMod R (‖y₁ - y₂‖ ^ 2) + 4 * M_s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) := by linarith
    have hZsq_mem : ‖z‖ ^ 2 ∈ Set.Icc (0 : ℝ) c :=
      ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans hαc⟩
    have hZsq_eps : ‖z‖ ^ 2 ∈ Set.Icc (0 : ℝ) (ε₀ ^ 2) :=
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hz.trans hα.2.le) 2⟩
    have hYsq_eps : ‖y₁ - y₂‖ ^ 2 ∈ Set.Icc (0 : ℝ) (ε₀ ^ 2) :=
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hYd 2⟩
    have hsq_diff : |‖y₁ - y₂‖ ^ 2 - ‖z‖ ^ 2| ≤ 2 * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) := by
      rw [show ‖y₁ - y₂‖ ^ 2 - ‖z‖ ^ 2 = (‖y₁ - y₂‖ - ‖z‖) * (‖y₁ - y₂‖ + ‖z‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : |‖y₁ - y₂‖ - ‖z‖| ≤ ‖z - (y₁ - y₂)‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
      have h2 : ‖y₁ - y₂‖ + ‖z‖ ≤ 2 := by linarith [hmono.eps0_mem.2, hα_lt_one]
      have h3 := mul_le_mul (h1.trans hZ_diff) h2
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) he_nn
      nlinarith
    have heta_le : ηMod R (‖y₁ - y₂‖ ^ 2) ≤
        ηMod R (‖z‖ ^ 2) + θ + (B_η / ρ₁) * (2 * (‖x₁ - y₁‖ + ‖x₂ - y₂‖)) := by
      have hd := hη_err _ hYsq_eps _ hZsq_eps
      have hmul := mul_le_mul_of_nonneg_left hsq_diff (div_nonneg hB_η_nn hρ₁.le)
      linarith
    have habsorb := deriv_osgoodSteklovPrimitive_mul_le_one hc0 hc1 hδ hε
      (hmono.continuousOn_eta R hR_pos) (hmono.monotoneOn_eta R hR_pos)
      (hmono.eta_nonneg R hR_pos) hZsq_mem
    have hmain1 : deriv Ψ (‖z‖ ^ 2) * (g s * ηMod R (‖y₁ - y₂‖ ^ 2)) ≤
        g s + δ⁻¹ * θ * g s + C₂ * g s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heta_le hg_nn) hψ'_pos.le
      have h2 : deriv Ψ (‖z‖ ^ 2) * (g s * ηMod R (‖z‖ ^ 2)) ≤ g s := by
        nlinarith [mul_le_mul_of_nonneg_left habsorb hg_nn]
      have h3 : deriv Ψ (‖z‖ ^ 2) * (g s * θ) ≤ δ⁻¹ * θ * g s := by
        nlinarith [mul_le_mul_of_nonneg_right hψ'_le (mul_nonneg hg_nn hθ.le)]
      have h4 : deriv Ψ (‖z‖ ^ 2) * (g s * ((B_η / ρ₁) * (2 * (‖x₁ - y₁‖ + ‖x₂ - y₂‖)))) ≤
          C₂ * g s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) := by
        have hnn : 0 ≤ g s * ((B_η / ρ₁) * (2 * (‖x₁ - y₁‖ + ‖x₂ - y₂‖))) :=
          mul_nonneg hg_nn (mul_nonneg (div_nonneg hB_η_nn hρ₁.le) (mul_nonneg (by norm_num) he_nn))
        have := mul_le_mul_of_nonneg_right hψ'_le hnn
        dsimp only [C₂]; linarith
      linarith
    have hmain2 : deriv Ψ (‖z‖ ^ 2) * (4 * M_s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖)) ≤
        C₁ * M_s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) := by
      have h1 := mul_le_mul_of_nonneg_right hψ'_le
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM_nn) he_nn)
      have h4le : 4 * δ⁻¹ ≤ C₁ := by dsimp only [C₁]; linarith [show 0 ≤ 8 * δ⁻¹ / r₀ by positivity]
      have h2 := mul_le_mul_of_nonneg_right h4le (mul_nonneg hM_nn he_nn)
      linarith
    have hcomb := mul_le_mul_of_nonneg_left hbracket hψ'_pos.le
    dsimp only; linarith
  · have hbad : r₀ ≤ ‖x₁ - y₁‖ + ‖x₂ - y₂‖ := by
      by_contra hlt; push Not at hlt
      exact hgood ⟨by linarith [norm_nonneg (x₂ - y₂)], by linarith [norm_nonneg (x₁ - y₁)]⟩
    have h1le : 1 ≤ (‖x₁ - y₁‖ + ‖x₂ - y₂‖) / r₀ := (one_le_div hr₀_pos).mpr hbad
    have hbr : 2 * inner ℝ z (b s y₁ - b s y₂) + sdeFrobeniusSq (σ s y₁ - σ s y₂) ≤ 8 * M_s := by
      have hcs := real_inner_le_norm z (b s y₁ - b s y₂)
      have h1 := mul_le_mul (hz.trans hα_lt_one.le) hbdiff (norm_nonneg _) zero_le_one
      linarith
    have h8le : 8 * δ⁻¹ / r₀ ≤ C₁ := by dsimp only [C₁]; linarith [show 0 ≤ 4 * δ⁻¹ by positivity]
    have hstep : deriv Ψ (‖z‖ ^ 2) *
        (2 * inner ℝ z (b s y₁ - b s y₂) + sdeFrobeniusSq (σ s y₁ - σ s y₂)) ≤
        C₁ * M_s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) := by
      have h1 := mul_le_mul_of_nonneg_left hbr hψ'_pos.le
      have h2 := mul_le_mul_of_nonneg_right hψ'_le (by linarith : 0 ≤ 8 * M_s)
      have h3 := mul_le_mul_of_nonneg_left h1le (mul_nonneg (by positivity : 0 ≤ 8 * δ⁻¹) hM_nn)
      have h4 := mul_le_mul_of_nonneg_right h8le (mul_nonneg hM_nn he_nn)
      have h5 : (8 * δ⁻¹ * M_s) * ((‖x₁ - y₁‖ + ‖x₂ - y₂‖) / r₀) =
          (8 * δ⁻¹ / r₀) * (M_s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖)) := by ring
      linarith
    have hC2_term : 0 ≤ C₂ * g s * (‖x₁ - y₁‖ + ‖x₂ - y₂‖) :=
      mul_nonneg (mul_nonneg hC₂_nn hg_nn) he_nn
    have hθg : 0 ≤ δ⁻¹ * θ * g s := mul_nonneg (by positivity) hg_nn
    dsimp only; linarith

/-- **Uniform-in-truncation Osgood Cauchy bound**: under `HasLocalWeakMonotonicity`, for any
radius `R > ‖x₀‖`, separation threshold `α ∈ (0, ε₀)`, and tolerance `η > 0`, there exists `N ≥ 1`
such that for all `n₁, n₂ ≥ N` and all truncation radii `R₁, R₂ ≥ R`, the probability that
`caratheodoryApprox ... R₁ n₁` and `caratheodoryApprox ... R₂ n₂` both remain inside the open
ball of radius `R` on `[0, T]` while separating by at least `α` at some time `t ≤ T` is at most
`ENNReal.ofReal η`. -/
theorem exists_osgood_cauchy_prob_le
    (hℱ : SatisfiesUsualConditions ℱ P) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {g : ℝ≥0 → ℝ} {ε₀ : ℝ} {ηMod : ℝ → ℝ → ℝ}
    (hreg : IsCaratheodoryCoeff T b σ)
    (hball : ∀ R > 0, IntegrableOn (caratheodoryBallSup b σ R) (Set.Icc 0 T) nnvolume)
    (hmono : HasLocalWeakMonotonicity T b σ g ε₀ ηMod)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : ‖x₀‖ < R) {α : ℝ} (hα : α ∈ Set.Ioo 0 ε₀) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n₁ ≥ N, ∀ n₂ ≥ N, ∀ R₁ : ℝ, R ≤ R₁ → ∀ R₂ : ℝ, R ≤ R₂ →
      P {ω | (∃ t ≤ T, α ≤ ‖caratheodoryApprox hB T b σ x₀ R₁ n₁ t ω -
          caratheodoryApprox hB T b σ x₀ R₂ n₂ t ω‖) ∧
        (T : WithTop ℝ≥0) < exitBallTime (caratheodoryApprox hB T b σ x₀ R₁ n₁) R ω ∧
        (T : WithTop ℝ≥0) < exitBallTime (caratheodoryApprox hB T b σ x₀ R₂ n₂) R ω} ≤
        ENNReal.ofReal η := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg x₀) hR
  have ha_mem : α ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hα.1, by nlinarith [hα.1, hα.2.trans hmono.eps0_mem.2]⟩
  let I_g : ℝ := ∫ s in Set.Icc 0 T, g s ∂nnvolume
  have hI_g_nn : 0 ≤ I_g := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hmono.g_nonneg s hs
  let M_thr : ℝ := (I_g + 1) / η
  have hM_thr_pos : 0 < M_thr := div_pos (by linarith) hη
  obtain ⟨δ, hδ, ε, hε, hc1, hψ_ge⟩ := exists_osgoodSteklovPrimitive_ge
    (hmono.continuousOn_eta R hR_pos) (hmono.monotoneOn_eta R hR_pos)
    (hmono.eta_nonneg R hR_pos) (hmono.lintegral_inv_eta_top R hR_pos) ha_mem M_thr
  let c : ℝ := α ^ 2 + ε
  have hc0 : 0 < c := by linarith [ha_mem.1]
  let F : EuclideanSpace ℝ (Fin d) → ℝ := osgoodNormSqPotential (ηMod R) c δ ε
  have hF_c2 : ContDiff ℝ 2 F := contDiff_osgoodNormSqPotential hc0 hc1 hδ hε
    (hmono.continuousOn_eta R hR_pos) (hmono.eta_nonneg R hR_pos)
  have hF_nn : ∀ z, 0 ≤ F z := osgoodNormSqPotential_nonneg hc0 hc1 hδ hε
    (hmono.eta_nonneg R hR_pos)
  obtain ⟨C_F, hC_F⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) α).exists_bound_of_continuousOn
      (hF_c2.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn
  let C_df : ℝ := max C_F 1
  have hC_df_le : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ α → ‖fderiv ℝ F z‖ ≤ C_df := fun z hz ↦
    (hC_F z (by simpa [Metric.mem_closedBall] using hz)).trans (le_max_left _ _)
  let M : ℝ≥0 → ℝ := caratheodoryBallSup b σ R
  have hM_int : IntegrableOn M (Set.Icc 0 T) nnvolume := hball R hR_pos
  have hM_nn : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ M s := fun s hs ↦ by
    linarith [le_caratheodoryBallSup hreg (R := R) hs.2 (x := 0) (by simp [hR_pos.le]),
      norm_nonneg (b s 0), sdeFrobeniusSq_nonneg (σ s 0)]
  let I_M : ℝ := ∫ s in Set.Icc 0 T, M s ∂nnvolume
  have hI_M_nn : 0 ≤ I_M := setIntegral_nonneg measurableSet_Icc fun s hs ↦ hM_nn s hs
  let θ : ℝ := (1 / 2 : ℝ) / (δ⁻¹ * (I_g + 1))
  have hθ_pos : 0 < θ := by positivity
  obtain ⟨ρ₁, hρ₁_pos, hη_err⟩ := eta_compact_error_bound hmono.eps0_mem hθ_pos
    (hmono.continuousOn_eta R hR_pos) (hmono.monotoneOn_eta R hR_pos)
    (hmono.eta_nonneg R hR_pos)
  let r₀ : ℝ := (ε₀ - α) / 2
  have hr₀_pos : 0 < r₀ := half_pos (sub_pos.mpr hα.2)
  let B_η : ℝ := ηMod R (ε₀ ^ 2)
  have hB_η_nn : 0 ≤ B_η := hmono.eta_nonneg R hR_pos (ε₀ ^ 2)
    ⟨sq_nonneg _, by nlinarith [hmono.eps0_mem.1, hmono.eps0_mem.2]⟩
  let C₁ : ℝ := 4 * δ⁻¹ + 8 * δ⁻¹ / r₀; let C₂ : ℝ := 2 * δ⁻¹ * (B_η / ρ₁)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let K_tot : ℝ := C₁ * I_M + C₂ * I_g
  have hK_tot_nn : 0 ≤ K_tot := by positivity
  let δ_delay : ℝ := (1 / 4 : ℝ) / (K_tot + 1)
  have hδ_delay_pos : 0 < δ_delay := by positivity
  obtain ⟨N, hN1, hdelay⟩ := exists_nat_integral_stopped_delay_le hℱ hB hB_cont hT hreg hball
    x₀ hR_pos hδ_delay_pos
  refine ⟨N, hN1, fun n₁ hn₁ n₂ hn₂ R₁ hRR₁ R₂ hRR₂ ↦ ?_⟩
  have hn₁_pos : 0 < n₁ := lt_of_lt_of_le Nat.zero_lt_one (hN1.trans hn₁)
  have hn₂_pos : 0 < n₂ := lt_of_lt_of_le Nat.zero_lt_one (hN1.trans hn₂)
  have hR₁_pos : 0 < R₁ := hR_pos.trans_le hRR₁; have hR₂_pos : 0 < R₂ := hR_pos.trans_le hRR₂
  have hball₁ := hball R₁ hR₁_pos; have hball₂ := hball R₂ hR₂_pos
  let X₁ := caratheodoryApprox hB T b σ x₀ R₁ n₁; let X₂ := caratheodoryApprox hB T b σ x₀ R₂ n₂
  let Xd₁ := caratheodoryDelay hB T b σ x₀ R₁ n₁; let Xd₂ := caratheodoryDelay hB T b σ x₀ R₂ n₂
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ X₁ t ω - X₂ t ω
  let τ₁ := exitBallTime X₁ R; let τ₂ := exitBallTime X₂ R; let τZ := exitBallTime Z α
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ₁ ω) (min (τ₂ ω) (τZ ω))
  have hX₁_cont := continuous_caratheodoryApprox hB hreg hR₁_pos.le hball₁ x₀ hn₁_pos
  have hX₂_cont := continuous_caratheodoryApprox hB hreg hR₂_pos.le hball₂ x₀ hn₂_pos
  have hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦ (hX₁_cont ω).sub (hX₂_cont ω)
  have hX₁_ad := adapted_caratheodoryApprox hℱ hB hB_cont hreg hR₁_pos.le hball₁ x₀ hn₁_pos
  have hX₂_ad := adapted_caratheodoryApprox hℱ hB hB_cont hreg hR₂_pos.le hball₂ x₀ hn₂_pos
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    (isStronglyPredictable_caratheodoryApprox hℱ hB hB_cont hreg hR₁_pos.le hball₁ x₀ hn₁_pos).sub
      (isStronglyPredictable_caratheodoryApprox hℱ hB hB_cont hreg hR₂_pos.le hball₂ x₀ hn₂_pos)
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦ by
    dsimp only [Z, X₁, X₂]; rw [caratheodoryApprox_zero, caratheodoryApprox_zero, sub_self]
  have hτ_st : IsStoppingTime ℱ τ :=
    isStoppingTime_min (isStoppingTime_exitBallTime hX₁_ad hX₁_cont R)
    (isStoppingTime_min (isStoppingTime_exitBallTime hX₂_ad hX₂_cont R)
      (isStoppingTime_exitBallTime (fun t ↦ (hX₁_ad t).sub (hX₂_ad t)) hZ_cont α))
  let b_Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    caratheodoryTruncDrift R₁ b s (Xd₁ s ω) - caratheodoryTruncDrift R₂ b s (Xd₂ s ω)
  let σ_Z : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun k s ω ↦
    if s ≤ T then matrixColVec (caratheodoryTruncSigma R₁ σ s (Xd₁ s ω) -
      caratheodoryTruncSigma R₂ σ s (Xd₂ s ω)) k else 0
  let H₁ : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
    if s ≤ T then caratheodoryTruncSigma R₁ σ s (Xd₁ s ω) i k else 0
  let H₂ : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
    if s ≤ T then caratheodoryTruncSigma R₂ σ s (Xd₂ s ω) i k else 0
  have hH₁_bi : ∀ i k, BrownianIntegrable ℱ P (H₁ i k) := fun i k ↦
    brownianIntegrable_sigma_caratheodoryDelay hℱ hB hB_cont hT hreg hR₁_pos.le hball₁
      x₀ hn₁_pos i k
  have hH₂_bi : ∀ i k, BrownianIntegrable ℱ P (H₂ i k) := fun i k ↦
    brownianIntegrable_sigma_caratheodoryDelay hℱ hB hB_cont hT hreg hR₂_pos.le hball₂
      x₀ hn₂_pos i k
  have hσZ_coord : ∀ k i, (fun s ω ↦ (σ_Z k s ω).ofLp i) = H₁ i k - H₂ i k := by
    intro k i; ext s ω; dsimp only [σ_Z, H₁, H₂, Pi.sub_apply]
    split_ifs <;> simp [matrixColVec_apply]
  have hσZ_bi : ∀ k i, BrownianIntegrable ℱ P (fun s ω ↦ (σ_Z k s ω).ofLp i) := fun k i ↦ by
    rw [hσZ_coord k i]; exact brownianIntegrable_sub (hH₁_bi i k) (hH₂_bi i k)
  have hZ_stop_bd : ∀ ω, ‖stoppedProcess Z τ T ω‖ ≤ α := fun ω ↦ by
    have hτ_le_Z : τ ω ≤ τZ ω := (min_le_right _ _).trans (min_le_right _ _)
    cases h : τ ω with
    | top =>
      rw [stoppedProcess_eq_of_le (by rw [h]; exact le_top)]
      exact norm_le_of_le_exitBallTime (hZ_cont ω) (by rw [hZ0 ω, norm_zero]; exact hα.1.le)
        (le_top.trans (h ▸ hτ_le_Z))
    | coe s =>
      have hmin : ((min T s : ℝ≥0) : WithTop ℝ≥0) ≤ τZ ω := by
        rw [WithTop.coe_min]; exact (min_le_right _ _).trans (h ▸ hτ_le_Z)
      have heq : stoppedProcess Z τ T ω = Z (min T s) ω := by
        dsimp only [stoppedProcess]; rw [h, ← WithTop.coe_min]; rfl
      rw [heq]
      exact norm_le_of_le_exitBallTime (hZ_cont ω) (by rw [hZ0 ω, norm_zero]; exact hα.1.le) hmin
  have hKτ_bi : ∀ k : Fin m, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤
        τ ω then fderiv ℝ F (Z s ω) (σ_Z k s ω) else 0) := by
    intro k
    refine brownianIntegrable_of_sq_le_Icc (hM_int.const_mul (4 * C_df ^ 2))
      (((locallyBrownianIntegrable_fderiv_apply hF_c2 hZ_pred hZ_cont
        (fun i ↦ (hσZ_bi k i).locallyBrownianIntegrable)).ite_le hτ_st).isStronglyPredictable) ?_ ?_
    · intro s hs ω
      by_cases hst : (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left hst]
        have hst₁ := hst.trans (min_le_left _ _)
        have hst₂ := hst.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hstZ := hst.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hZs := norm_le_of_le_exitBallTime (hZ_cont ω)
          (by rw [hZ0 ω, norm_zero]; exact hα.1.le) hstZ
        have hXd₁ := norm_delay_le_of_le_exitBallTime hB hreg hR₁_pos.le hball₁ hR.le hn₁_pos hst₁
        have hXd₂ := norm_delay_le_of_le_exitBallTime hB hreg hR₂_pos.le hball₂ hR.le hn₂_pos hst₂
        have hcol_eq : σ_Z k s ω = matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k := by
          dsimp only [σ_Z]
          rw [ite_eq_left hs, caratheodoryTruncSigma_eq_of_norm_le (hXd₁.trans hRR₁),
            caratheodoryTruncSigma_eq_of_norm_le (hXd₂.trans hRR₂)]
        rw [hcol_eq]
        have hcol_sq : ‖matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k‖ ^ 2 ≤ 4 * M s := by
          have h1 : ‖matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k‖ ^ 2 ≤
              sdeFrobeniusSq (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) := by
            rw [sdeFrobeniusSq_def, ← sum_norm_matrixColVec_sq]
            exact Finset.single_le_sum
              (f := fun j ↦ ‖matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
          linarith [sdeFrobeniusSq_sub_le (σ s (Xd₁ s ω)) (σ s (Xd₂ s ω)),
            le_caratheodoryBallSup hreg hs hXd₁, le_caratheodoryBallSup hreg hs hXd₂,
            norm_nonneg (b s (Xd₁ s ω)), norm_nonneg (b s (Xd₂ s ω))]
        have hle : |fderiv ℝ F (Z s ω) (matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k)| ≤
            C_df * ‖matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k‖ :=
          (abs_clm_apply_le _ _).trans (mul_le_mul_of_nonneg_right (hC_df_le _ hZs) (norm_nonneg _))
        calc (fderiv ℝ F (Z s ω) (matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k)) ^ 2
            = |fderiv ℝ F (Z s ω) (matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k)| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (C_df * ‖matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = C_df ^ 2 * ‖matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k‖ ^ 2 := mul_pow _ _ _
          _ ≤ C_df ^ 2 * (4 * M s) := mul_le_mul_of_nonneg_left hcol_sq (sq_nonneg _)
          _ = 4 * C_df ^ 2 * M s := by ring
      · rw [ite_eq_right hst, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (hM_nn s ⟨zero_le, hs⟩)
    · intro s hs ω
      have h0 : σ_Z k s ω = 0 := by simp [σ_Z, hs.not_ge]
      split_ifs <;> simp [h0]
  have hb_Z_int : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b_Z s ω).ofLp i) (Set.Iic T) nnvolume :=
    fun i ↦ .of_forall fun ω ↦ by
      have hi1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (ae_integrable_drift_caratheodoryDelay hB hT hreg hR₁_pos.le hball₁ x₀ hn₁_pos ω)
      have hi2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (ae_integrable_drift_caratheodoryDelay hB hT hreg hR₂_pos.le hball₂ x₀ hn₂_pos ω)
      rw [show Set.Iic T = Set.Icc (0 : ℝ≥0) T by ext s; simp]
      exact hi1.sub hi2
  have hZ_eq : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, (Z t ω).ofLp i = (Z 0 ω).ofLp i +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ_Z k s ω').ofLp i) t ω +
      ∫ s in Set.Iic t, (b_Z s ω).ofLp i ∂nnvolume := fun i ↦ by
    have hsub_loc : ∀ k : Fin m,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H₁ i k - H₂ i k) ≡ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H₁ i k) -
            (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H₂ i k) := fun k ↦
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hB_cont k)
        (hH₁_bi i k).locallyBrownianIntegrable (hH₂_bi i k).locallyBrownianIntegrable
    filter_upwards [caratheodoryApprox_localIto_ae_eq hℱ hB hB_cont hT hreg hR₁_pos.le hball₁ x₀
        hn₁_pos i,
      caratheodoryApprox_localIto_ae_eq hℱ hB hB_cont hT hreg hR₂_pos.le hball₂ x₀ hn₂_pos i,
      ae_all_iff.mpr hsub_loc] with ω h1 h2 hsub t ht
    have hmi : multiLocalItoIntegral hB (fun k s ω' ↦ (σ_Z k s ω').ofLp i) t ω =
        multiLocalItoIntegral hB (fun k ↦ H₁ i k) t ω -
          multiLocalItoIntegral hB (fun k ↦ H₂ i k) t ω := by
      simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hσZ_coord k i]; exact hsub k t
    have hint1 : IntegrableOn (fun s ↦ caratheodoryTruncDrift R₁ b s (Xd₁ s ω) i) (Set.Iic t)
        nnvolume := IntegrableOn.mono_set ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          (ae_integrable_drift_caratheodoryDelay hB hT hreg hR₁_pos.le hball₁ x₀ hn₁_pos ω))
        fun s hs ↦ ⟨zero_le, hs.trans ht⟩
    have hint2 : IntegrableOn (fun s ↦ caratheodoryTruncDrift R₂ b s (Xd₂ s ω) i) (Set.Iic t)
        nnvolume := IntegrableOn.mono_set ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          (ae_integrable_drift_caratheodoryDelay hB hT hreg hR₂_pos.le hball₂ x₀ hn₂_pos ω))
        fun s hs ↦ ⟨zero_le, hs.trans ht⟩
    have hbi_eq : ∫ s in Set.Iic t, (b_Z s ω).ofLp i ∂nnvolume =
        (∫ s in Set.Iic t, caratheodoryTruncDrift R₁ b s (Xd₁ s ω) i ∂nnvolume) -
          (∫ s in Set.Iic t, caratheodoryTruncDrift R₂ b s (Xd₂ s ω) i ∂nnvolume) :=
      integral_sub hint1 hint2
    have hZ_ofLp : ∀ u, (Z u ω).ofLp i = (X₁ u ω).ofLp i - (X₂ u ω).ofLp i := fun _ ↦ rfl
    rw [hZ_ofLp t, hZ_ofLp 0, hmi, hbi_eq, h1 t ht, h2 t ht]; ring
  obtain ⟨hFstop_int, hDT_int, hito_eq⟩ := stopped_vector_ito_integral_eq hB hB_cont hF_c2 hZ_pred
    hZ_cont hZ0 (fun k i ↦ (hσZ_bi k i).locallyBrownianIntegrable) hb_Z_int hZ_eq hτ_st hZ_stop_bd
    hKτ_bi
  let e₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ₁ ω then ‖X₁ s ω - Xd₁ s ω‖ else 0
  let e₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ₂ ω then ‖X₂ s ω - Xd₂ s ω‖ else 0
  let W_wt : ℝ≥0 → ℝ := fun s ↦ C₁ * M s + C₂ * g s
  have hW_wt_int : IntegrableOn W_wt (Set.Icc 0 T) nnvolume :=
    (hM_int.const_mul C₁).add (hmono.integrable_g.const_mul C₂)
  have hW_wt_nn : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, 0 ≤ W_wt s := fun s hs ↦
    add_nonneg (mul_nonneg hC₁_nn (hM_nn s hs)) (mul_nonneg hC₂_nn (hmono.g_nonneg s hs))
  have hI_W_wt : ∫ s in Set.Icc 0 T, W_wt s ∂nnvolume = K_tot := by
    dsimp only [W_wt, K_tot, I_M, I_g]
    rw [integral_add (hM_int.const_mul C₁) (hmono.integrable_g.const_mul C₂),
      integral_const_mul, integral_const_mul]
  obtain ⟨he₁_int_raw, he₁_bd⟩ := integral_mul_stopped_delay_le hℱ hB hB_cont hT hreg hball x₀
    hR_pos hR.le hRR₁ hn₁_pos hW_wt_int hW_wt_nn (hdelay n₁ hn₁ R₁ hRR₁)
  obtain ⟨he₂_int_raw, he₂_bd⟩ := integral_mul_stopped_delay_le hℱ hB hB_cont hT hreg hball x₀
    hR_pos hR.le hRR₂ hn₂_pos hW_wt_int hW_wt_nn (hdelay n₂ hn₂ R₂ hRR₂)
  have he₁_int : Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, W_wt s * e₁ s ω ∂nnvolume) P := he₁_int_raw
  have he₂_int : Integrable (fun ω ↦ ∫ s in Set.Icc 0 T, W_wt s * e₂ s ω ∂nnvolume) P := he₂_int_raw
  have hDT_le : ∫ ω, (∫ s in Set.Icc 0 T,
      (if (s : WithTop ℝ≥0) ≤ τ ω then
        fderiv ℝ F (Z s ω) (b_Z s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ F) (Z s ω) (σ_Z k s ω) (σ_Z k s ω)
      else 0) ∂nnvolume) ∂P ≤ I_g + 1 := by
    let rhs : Ω → ℝ := fun ω ↦ (I_g + δ⁻¹ * θ * I_g) +
      (∫ s in Set.Icc 0 T, W_wt s * e₁ s ω ∂nnvolume) +
      (∫ s in Set.Icc 0 T, W_wt s * e₂ s ω ∂nnvolume)
    have hconst_e₁ : Integrable (fun ω ↦ (I_g + δ⁻¹ * θ * I_g) +
        ∫ s in Set.Icc 0 T, W_wt s * e₁ s ω ∂nnvolume) P :=
      (integrable_const (I_g + δ⁻¹ * θ * I_g)).add he₁_int
    have hrhs_int : Integrable rhs P := hconst_e₁.add he₂_int
    have hpw : ∀ ω, (∫ s in Set.Icc 0 T,
        (if (s : WithTop ℝ≥0) ≤ τ ω then
          fderiv ℝ F (Z s ω) (b_Z s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
            fderiv ℝ (fderiv ℝ F) (Z s ω) (σ_Z k s ω) (σ_Z k s ω)
        else 0) ∂nnvolume) ≤ rhs ω := fun ω ↦ by
      have hbound_s : ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
          (if (s : WithTop ℝ≥0) ≤ τ ω then
            fderiv ℝ F (Z s ω) (b_Z s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
              fderiv ℝ (fderiv ℝ F) (Z s ω) (σ_Z k s ω) (σ_Z k s ω)
          else 0) ≤ g s + δ⁻¹ * θ * g s + W_wt s * e₁ s ω + W_wt s * e₂ s ω := fun s hs ↦ by
        by_cases hst : (s : WithTop ℝ≥0) ≤ τ ω
        · rw [ite_eq_left hst]
          have hst₁ := hst.trans (min_le_left _ _)
          have hst₂ := hst.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hstZ := hst.trans ((min_le_right _ _).trans (min_le_right _ _))
          have hZs : ‖X₁ s ω - X₂ s ω‖ ≤ α := norm_le_of_le_exitBallTime (hZ_cont ω)
            (by rw [hZ0 ω, norm_zero]; exact hα.1.le) hstZ
          have hXd₁ := norm_delay_le_of_le_exitBallTime hB hreg hR₁_pos.le hball₁ hR.le hn₁_pos hst₁
          have hXd₂ := norm_delay_le_of_le_exitBallTime hB hreg hR₂_pos.le hball₂ hR.le hn₂_pos hst₂
          have hb_eq : b_Z s ω = b s (Xd₁ s ω) - b s (Xd₂ s ω) := by
            dsimp only [b_Z]
            rw [caratheodoryTruncDrift_eq_of_norm_le (hXd₁.trans hRR₁),
              caratheodoryTruncDrift_eq_of_norm_le (hXd₂.trans hRR₂)]
          have hσ_eq : ∀ k : Fin m, σ_Z k s ω =
              matrixColVec (σ s (Xd₁ s ω) - σ s (Xd₂ s ω)) k := fun k ↦ by
            dsimp only [σ_Z]
            rw [ite_eq_left hs.2, caratheodoryTruncSigma_eq_of_norm_le (hXd₁.trans hRR₁),
              caratheodoryTruncSigma_eq_of_norm_le (hXd₂.trans hRR₂)]
          rw [hb_eq, Finset.sum_congr rfl fun k _ ↦ by rw [hσ_eq k]]
          have he₁_eq : e₁ s ω = ‖X₁ s ω - Xd₁ s ω‖ := ite_eq_left hst₁
          have he₂_eq : e₂ s ω = ‖X₂ s ω - Xd₂ s ω‖ := ite_eq_left hst₂
          rw [he₁_eq, he₂_eq]
          exact osgood_drift_pointwise_le hreg hmono hR_pos hα hc0 hc1
            (by dsimp only [c]; linarith) hδ hε hθ_pos hρ₁_pos hη_err hs hZs hXd₁ hXd₂
        · rw [ite_eq_right hst]
          have hg_nn := hmono.g_nonneg s hs
          have he₁_nn : 0 ≤ e₁ s ω := by
            dsimp only [e₁]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
          have he₂_nn : 0 ≤ e₂ s ω := by
            dsimp only [e₂]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
          linarith [mul_nonneg (by positivity : 0 ≤ δ⁻¹ * θ) hg_nn,
            mul_nonneg (hW_wt_nn s hs) he₁_nn, mul_nonneg (hW_wt_nn s hs) he₂_nn]
      have hlhs_int := integrableOn_stopped_ito_drift hF_c2 (fun s ↦ Z s ω) (fun s ↦ b_Z s ω)
        (fun k s ↦ σ_Z k s ω) (hZ_cont ω)
        (fun i ↦ by
          have hi1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
            (ae_integrable_drift_caratheodoryDelay hB hT hreg hR₁_pos.le hball₁ x₀ hn₁_pos ω)
          have hi2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
            (ae_integrable_drift_caratheodoryDelay hB hT hreg hR₂_pos.le hball₂ x₀ hn₂_pos ω)
          rw [show Set.Iic T = Set.Icc (0 : ℝ≥0) T by ext s; simp]
          exact hi1.sub hi2)
        (fun k i ↦ by
          have hsm_k : AEStronglyMeasurable (fun s ↦ (σ_Z k s ω).ofLp i)
              (nnvolume.restrict (Set.Ioc 0 T)) :=
            (((hσZ_bi k i).isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
              (measurable_id.prodMk
                (measurable_const : Measurable fun _ : ℝ≥0 ↦ ω))).aestronglyMeasurable
          rw [memLp_two_iff_integrable_sq hsm_k]
          have hdom : IntegrableOn (fun s ↦ 2 * caratheodoryBallSup b σ R₁ s +
              2 * caratheodoryBallSup b σ R₂ s) (Set.Ioc 0 T) nnvolume :=
            IntegrableOn.mono_set ((hball₁.const_mul 2).add (hball₂.const_mul 2))
              fun s hs ↦ ⟨zero_le, hs.2⟩
          refine hdom.mono' (hsm_k.pow 2) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
            congrFun (congrFun (hσZ_coord k i) s) ω]
          dsimp only [Pi.sub_apply, H₁, H₂]
          rw [ite_eq_left hs.2, ite_eq_left hs.2]
          have hsq1 := sq_caratheodoryTruncSigma_le hreg hR₁_pos.le hs.2 (Xd₁ s ω) i k
          have hsq2 := sq_caratheodoryTruncSigma_le hreg hR₂_pos.le hs.2 (Xd₂ s ω) i k
          nlinarith [sq_nonneg (caratheodoryTruncSigma R₁ σ s (Xd₁ s ω) i k +
            caratheodoryTruncSigma R₂ σ s (Xd₂ s ω) i k)]) (τ ω)
      have he₁_s : IntegrableOn (fun s ↦ W_wt s * e₁ s ω) (Set.Icc 0 T) nnvolume :=
        integrableOn_mul_stopped_delay_path hℱ hB hB_cont hT hreg hball x₀ hR_pos
          hR.le hRR₁ hn₁_pos hW_wt_int hW_wt_nn ω
      have he₂_s : IntegrableOn (fun s ↦ W_wt s * e₂ s ω) (Set.Icc 0 T) nnvolume :=
        integrableOn_mul_stopped_delay_path hℱ hB hB_cont hT hreg hball x₀ hR_pos
          hR.le hRR₂ hn₂_pos hW_wt_int hW_wt_nn ω
      have hgm : IntegrableOn (fun s ↦ δ⁻¹ * θ * g s) (Set.Icc 0 T) nnvolume :=
        hmono.integrable_g.const_mul (δ⁻¹ * θ)
      have hg2 : IntegrableOn (fun s ↦ g s + δ⁻¹ * θ * g s) (Set.Icc 0 T) nnvolume :=
        hmono.integrable_g.add hgm
      have hg3 : IntegrableOn (fun s ↦ g s + δ⁻¹ * θ * g s + W_wt s * e₁ s ω)
          (Set.Icc 0 T) nnvolume := hg2.add he₁_s
      have hrhs_s : IntegrableOn (fun s ↦ g s + δ⁻¹ * θ * g s + W_wt s * e₁ s ω + W_wt s * e₂ s ω)
          (Set.Icc 0 T) nnvolume := hg3.add he₂_s
      calc (∫ s in Set.Icc 0 T,
            (if (s : WithTop ℝ≥0) ≤ τ ω then
              fderiv ℝ F (Z s ω) (b_Z s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
                fderiv ℝ (fderiv ℝ F) (Z s ω) (σ_Z k s ω) (σ_Z k s ω)
            else 0) ∂nnvolume)
          ≤ ∫ s in Set.Icc 0 T, (g s + δ⁻¹ * θ * g s + W_wt s * e₁ s ω + W_wt s * e₂ s ω)
              ∂nnvolume :=
            setIntegral_mono_on hlhs_int hrhs_s measurableSet_Icc hbound_s
        _ = rhs ω := by
            rw [integral_add hg3 he₂_s, integral_add hg2 he₁_s,
              integral_add hmono.integrable_g hgm, integral_const_mul]
    have hθ_le : δ⁻¹ * θ * I_g ≤ 1 / 2 := by
      dsimp only [θ]
      have h1 : δ⁻¹ * ((1 / 2 : ℝ) / (δ⁻¹ * (I_g + 1))) * I_g =
          (1 / 2 : ℝ) * (I_g / (I_g + 1)) := by field_simp
      have hfrac : I_g / (I_g + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hKdel_le : K_tot * δ_delay ≤ 1 / 4 := by
      dsimp only [δ_delay]
      have h1 : K_tot * ((1 / 4 : ℝ) / (K_tot + 1)) = (1 / 4 : ℝ) * (K_tot / (K_tot + 1)) := by
        ring
      have hfrac : K_tot / (K_tot + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    calc ∫ ω, (∫ s in Set.Icc 0 T,
          (if (s : WithTop ℝ≥0) ≤ τ ω then
            fderiv ℝ F (Z s ω) (b_Z s ω) + (1 / 2 : ℝ) * ∑ k : Fin m,
              fderiv ℝ (fderiv ℝ F) (Z s ω) (σ_Z k s ω) (σ_Z k s ω)
          else 0) ∂nnvolume) ∂P
        ≤ ∫ ω, rhs ω ∂P := integral_mono hDT_int hrhs_int hpw
      _ = (I_g + δ⁻¹ * θ * I_g) +
            (∫ ω, (∫ s in Set.Icc 0 T, W_wt s * e₁ s ω ∂nnvolume) ∂P) +
            (∫ ω, (∫ s in Set.Icc 0 T, W_wt s * e₂ s ω ∂nnvolume) ∂P) := by
          dsimp only [rhs]
          rw [integral_add hconst_e₁ he₂_int,
            integral_add (integrable_const (I_g + δ⁻¹ * θ * I_g)) he₁_int,
            integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ ≤ (I_g + δ⁻¹ * θ * I_g) + K_tot * δ_delay + K_tot * δ_delay := by
          rw [hI_W_wt] at he₁_bd he₂_bd; linarith
      _ ≤ I_g + 1 := by linarith
  have hsub : {ω | (∃ t ≤ T, α ≤ ‖Z t ω‖) ∧
        (T : WithTop ℝ≥0) < τ₁ ω ∧ (T : WithTop ℝ≥0) < τ₂ ω} ⊆
      {ω | M_thr ≤ F (stoppedProcess Z τ T ω)} := by
    rintro ω ⟨hsep, hT₁, hT₂⟩
    change M_thr ≤ F (stoppedProcess Z τ T ω)
    have hτZ_le : τZ ω ≤ (T : WithTop ℝ≥0) :=
      (exitBallTime_le_iff_of_continuous (hZ_cont ω) T).mpr hsep
    have hτ_eq : τ ω = τZ ω := by
      dsimp only [τ]
      rw [min_eq_right (hτZ_le.trans hT₂.le), min_eq_right (hτZ_le.trans hT₁.le)]
    have hstop_eq : stoppedProcess Z τ T ω = stoppedProcess Z τZ T ω := by
      simp [stoppedProcess, hτ_eq]
    rw [hstop_eq]
    dsimp only [F]; rw [osgoodNormSqPotential_apply]
    exact hψ_ge.trans (osgoodSteklovPrimitive_mono hc0 hc1 hδ hε
      (hmono.continuousOn_eta R hR_pos) (hmono.eta_nonneg R hR_pos)
      (pow_le_pow_left₀ hα.1.le (norm_stoppedProcess_exitBallTime_ge_of_le (hZ_cont ω) hτZ_le) 2))
  have hF0 : F 0 = 0 := osgoodNormSqPotential_zero _ _ _ _
  exact markov_prob_le_of_integral_le (B := I_g + 1) (fun ω ↦ hF_nn _) hFstop_int hM_thr_pos hsub
    (by linarith) (by dsimp only [M_thr]; rw [div_div_cancel₀ (by linarith : I_g + 1 ≠ 0)])

end Stage2Osgood

end PaperLib.ProbabilityTheory
