module

public import PaperLib.Probability.Decision.ImportanceSamplingCLT
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Importance-Sampling and Empirical Asymptotic Normality for CVaR

Extending `PaperLib.Probability.Decision.ImportanceSamplingCLT`, this module establishes
Sun and Hong's (2010) Corollary 2 (IS Conditional Value-at-Risk central limit theorem), its
naive Monte Carlo ($W \equiv 1$) specializations for $\mathrm{VaR}$ and $\mathrm{CVaR}$, and a
concrete infinite-product exponential witness with nontrivial importance weights:

1. **Sun–Hong IS $\mathrm{CVaR}$ Central Limit Theorem**
   (`ProbabilityTheory.tendstoInDistribution_isCVaR` and negated form
   `ProbabilityTheory.tendstoInDistribution_sub_isCVaR`): under the IS $\mathrm{VaR}$ CLT
   hypotheses together with $\mathrm{id} \in L^1(\nu)$ and $(Z_0 - v_\beta)^+ W_0 \in L^2(P)$,
   $\sqrt{n}(\hat{C}_{\beta,n}^{\mathrm{IS}} - C_\beta) \xrightarrow{\mathcal{D}}
   \mathcal{N}(0, \mathrm{Var}((Z_0 - v_\beta)^+ W_0) / \beta^2)$.
2. **Naive Monte Carlo $\mathrm{VaR}$ and $\mathrm{CVaR}$ CLTs**
   (`ProbabilityTheory.tendstoInDistribution_empiricalVaR`,
   `ProbabilityTheory.tendstoInDistribution_sub_empiricalVaR`,
   `ProbabilityTheory.tendstoInDistribution_empiricalCVaR`,
   `ProbabilityTheory.tendstoInDistribution_sub_empiricalCVaR`): specialization to unit weights
   $W \equiv 1$.
3. **Non-vacuity witness** (`ProbabilityTheory.exists_tendstoInDistribution_isVaR_isCVaR_witness`):
   jointly realizes both IS CLTs on the infinite-product standard exponential space with target
   measure $\mathrm{Exp}(1)$, nontrivial weights $W_i(\omega) = 2\mathrm{e}^{-\omega_i}
   \mathbf{1}_{\omega_i \ge 0}$, and scaled outputs $Z_i(\omega) = 2\omega_i$.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_isCVaR`,
  `ProbabilityTheory.tendstoInDistribution_sub_isCVaR`: Sun–Hong IS $\mathrm{CVaR}$ CLT.
- `ProbabilityTheory.tendstoInDistribution_empiricalVaR`,
  `ProbabilityTheory.tendstoInDistribution_sub_empiricalVaR`,
  `ProbabilityTheory.tendstoInDistribution_empiricalCVaR`,
  `ProbabilityTheory.tendstoInDistribution_sub_empiricalCVaR`: naive MC CLTs ($W \equiv 1$).
- `ProbabilityTheory.exists_tendstoInDistribution_isVaR_isCVaR_witness`: active non-vacuity
  witness on `Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sun–Hong (2010) Corollary 2: IS Conditional Value-at-Risk CLT -/

section SunHongCVaR

private lemma tendstoInDistribution_neg_gaussianReal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {G : Ω' → ℝ} {v : ℝ≥0}
    (hX : TendstoInDistribution X atTop G (fun _ ↦ P) P')
    (hG : HasLaw G (gaussianReal 0 v) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ -X n ω) atTop G (fun _ ↦ P) P' := by
  have hneg := hX.continuous_comp (continuous_neg (G := ℝ))
  have hnegG_law : HasLaw (fun ω' ↦ -G ω') (gaussianReal 0 v) P' := by
    have h := gaussianReal_const_mul hG (-1)
    have h1 : (fun ω' ↦ (-1 : ℝ) * G ω') = fun ω' ↦ -G ω' := funext fun ω' ↦ by ring
    have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * v = v := by ext; norm_num
    rwa [h1, mul_zero, hv] at h
  refine ⟨hneg.forall_aemeasurable, hG.aemeasurable, ?_⟩
  have hlim_eq : (⟨P'.map (fun ω' ↦ -G ω'), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map G, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hnegG_law.map_eq.trans hG.map_eq.symm)
  exact hlim_eq ▸ hneg.tendsto

private lemma tendstoInDistribution_const_mul_gaussianReal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    {c σsq : ℝ} (hσ : 0 ≤ σsq)
    (hS : TendstoInDistribution S atTop id (fun _ ↦ P) (gaussianReal 0 σsq.toNNReal))
    (hG : HasLaw G (gaussianReal 0 (σsq * c ^ 2).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ c * S n ω) atTop G (fun _ ↦ P) P' := by
  have hcomp := hS.continuous_comp (continuous_const_mul c)
  have hlaw : HasLaw (fun t : ℝ ↦ c * t)
      (gaussianReal 0 (σsq * c ^ 2).toNNReal) (gaussianReal 0 σsq.toNNReal) := by
    have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 σsq.toNNReal)) c
    have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * σsq.toNNReal = (σsq * c ^ 2).toNNReal := by
      ext
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hσ,
        Real.coe_toNNReal _ (mul_nonneg hσ (sq_nonneg c))]
      ring
    rwa [mul_zero, hv] at h
  refine ⟨hcomp.forall_aemeasurable, hG.aemeasurable, ?_⟩
  have hlim_eq : (⟨(gaussianReal 0 σsq.toNNReal).map (fun t : ℝ ↦ c * t), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨P'.map G, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw.map_eq.trans hG.map_eq.symm)
  exact hlim_eq ▸ hcomp.tendsto

private lemma tendstoInMeasure_mul_zero_of_bounded {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {A B : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hAG : TendstoInDistribution A atTop G (fun _ ↦ P) P')
    (hB_zero : TendstoInMeasure P B atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ A n ω * B n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hreal : Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (A n ω * B n ω) 0}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro γ hγ
    obtain ⟨M, hM_pos, hM_ev⟩ := hAG.eventually_measureReal_abs_gt_lt (half_pos hγ)
    have hB_lim : Tendsto (fun n : ℕ ↦ P.real {ω | ε / M ≤ |B n ω|}) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq,
        Pi.zero_apply, sub_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          ((tendstoInMeasure_iff_dist.mp hB_zero) (ε / M) (by positivity))
    filter_upwards [hM_ev, hB_lim.eventually (gt_mem_nhds (half_pos hγ))] with n hnM hnB
    have hsub : {ω | ε ≤ dist (A n ω * B n ω) 0} ⊆
        {ω | M < |A n ω|} ∪ {ω | ε / M ≤ |B n ω|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_mul] at hω
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_contra! hnot
      have h1 : |A n ω| * |B n ω| ≤ M * |B n ω| :=
        mul_le_mul_of_nonneg_right hnot.1 (abs_nonneg _)
      have h2 : M * |B n ω| < M * (ε / M) := mul_lt_mul_of_pos_left hnot.2 hM_pos
      rw [mul_div_cancel₀ _ hM_pos.ne'] at h2
      linarith
    have hle : P.real {ω | ε ≤ dist (A n ω * B n ω) 0} ≤
        P.real {ω | M < |A n ω|} + P.real {ω | ε / M ≤ |B n ω|} :=
      (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
      Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ dist (A n ω * B n ω) 0}))
        atTop (𝓝 0)).congr fun n ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]
  rfl

private lemma abs_cvar_linearization_residual_le {z v vhat η : ℝ} (hη : |vhat - v| ≤ η) :
    |(max (z - vhat) 0 - max (z - v) 0) + (vhat - v) * (Set.Ioi v).indicator 1 z| ≤
      |vhat - v| * (Set.Icc (v - η) (v + η)).indicator 1 z := by
  have hlo : v - η ≤ vhat := by linarith [(abs_le.mp hη).1]
  have hhi : vhat ≤ v + η := by linarith [(abs_le.mp hη).2]
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  by_cases hzv : v < z <;> by_cases hzvhat : vhat < z
  · simp only [hzv, Set.indicator_of_mem, Set.mem_Ioi, Pi.one_apply,
      max_eq_left (sub_nonneg.mpr hzvhat.le), max_eq_left (sub_nonneg.mpr hzv.le)]
    rw [show (z - vhat - (z - v)) + (vhat - v) * 1 = 0 by ring, abs_zero]
    exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  · have hz_mem : z ∈ Set.Icc (v - η) (v + η) :=
      ⟨by linarith [hη0, hzv], by linarith [not_lt.mp hzvhat, hhi]⟩
    have hmax1 : max (z - vhat) 0 = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hzvhat))
    have hmax2 : max (z - v) 0 = z - v := max_eq_left (sub_nonneg.mpr hzv.le)
    simp only [hzv, Set.indicator_of_mem, Set.mem_Ioi, Pi.one_apply, hmax1, hmax2,
      Set.indicator_of_mem hz_mem, mul_one]
    rw [show 0 - (z - v) + (vhat - v) = vhat - z by ring,
      abs_of_nonneg (by linarith [not_lt.mp hzvhat]),
      abs_of_nonneg (by linarith [not_lt.mp hzvhat])]
    linarith
  · have hz_mem : z ∈ Set.Icc (v - η) (v + η) :=
      ⟨by linarith [hlo, hzvhat], by linarith [hη0, not_lt.mp hzv]⟩
    have hmax1 : max (z - vhat) 0 = z - vhat := max_eq_left (sub_nonneg.mpr hzvhat.le)
    have hmax2 : max (z - v) 0 = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hzv))
    simp only [hzv, Set.indicator_of_notMem, Set.mem_Ioi, not_false_eq_true, mul_zero, add_zero,
      hmax1, hmax2, sub_zero, Set.indicator_of_mem hz_mem, Pi.one_apply, mul_one]
    rw [abs_of_nonneg (by linarith [hzvhat]), abs_sub_comm vhat v,
      abs_of_nonneg (by linarith [not_lt.mp hzv, hzvhat])]
    linarith [not_lt.mp hzv]
  · simp only [hzv, Set.indicator_of_notMem, Set.mem_Ioi, not_false_eq_true,
      max_eq_right (sub_nonpos.mpr (not_lt.mp hzvhat)),
      max_eq_right (sub_nonpos.mpr (not_lt.mp hzv)), sub_self, mul_zero, add_zero, abs_zero]
    exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private lemma exists_measureReal_Icc_lt_of_continuousAt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {v : ℝ} (hcont : ContinuousAt (cdf ν) v) {b : ℝ} (hb : 0 < b) :
    ∃ η > 0, ν.real (Set.Icc (v - η) (v + η)) < b := by
  have hlim_cdf : Tendsto (fun η : ℝ ↦ cdf ν (v + η) - cdf ν (v - 2 * η)) (𝓝 0) (𝓝 0) := by
    have hplus : Tendsto (fun η : ℝ ↦ v + η) (𝓝 0) (𝓝 v) := by
      simpa only [add_zero] using (continuous_const_add v).tendsto (0 : ℝ)
    have hminus : Tendsto (fun η : ℝ ↦ v - 2 * η) (𝓝 0) (𝓝 v) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id) :
          Tendsto (fun η : ℝ ↦ v - 2 * η) (𝓝 0) (𝓝 (v - 2 * 0)))
    have h1 := hcont.tendsto.comp hplus
    have h2 := hcont.tendsto.comp hminus
    simpa only [Function.comp_def, sub_self] using h1.sub h2
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim_cdf b hb)
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  have hη_dist : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  have hsub : Set.Icc (v - r / 2) (v + r / 2) ⊆ Set.Ioc (v - 2 * (r / 2)) (v + r / 2) :=
    fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩
  have hle := (measureReal_mono hsub (measure_ne_top ν _)).trans_eq
    (ν.measureReal_Ioc_eq_cdf_sub (by linarith))
  have hbd := hr hη_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (sub_nonneg.mpr ((monotone_cdf ν) (by linarith : v - 2 * (r / 2) ≤ v + r / 2)))] at hbd
  exact hle.trans_lt hbd

private lemma tendstoInMeasure_cvar_linearization_residual {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z W : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β)
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω)
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = ν)
    {v : ℝ} (hcont : ContinuousAt (cdf ν) v)
    (hVaR_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (isVaREst Z W β n ω - v))
      atTop G (fun _ ↦ P) P') :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ) * β)⁻¹ * ∑ i ∈ Finset.range n,
      ((max (Z i ω - isVaREst Z W β n ω) 0 - max (Z i ω - v) 0) +
        (isVaREst Z W β n ω - v) * (Set.Ioi v).indicator 1 (Z i ω)) * W i ω) atTop 0 := by
  have hZ_aem : AEMeasurable (Z 0) P :=
    continuous_fst.measurable.comp_aemeasurable (hident 0).aemeasurable_fst
  have hW_aem : AEMeasurable (W 0) P :=
    continuous_snd.measurable.comp_aemeasurable (hident 0).aemeasurable_fst
  let V : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) * (isVaREst Z W β n ω - v)
  let T3 : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ) * β)⁻¹ * ∑ i ∈ Finset.range n,
    ((max (Z i ω - isVaREst Z W β n ω) 0 - max (Z i ω - v) 0) +
      (isVaREst Z W β n ω - v) * (Set.Ioi v).indicator 1 (Z i ω)) * W i ω
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hreal : Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (T3 n ω) 0}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro γ hγ
    obtain ⟨M, hM_pos, hM_ev⟩ :=
      hVaR_clt.eventually_measureReal_abs_gt_lt (by positivity : 0 < γ / 4)
    have h_target : 0 < β * ε / (2 * (M + 1)) := by positivity
    obtain ⟨η, hη_pos, hν_Icc_lt⟩ := exists_measureReal_Icc_lt_of_continuousAt hcont h_target
    let χ : ℕ → Ω → ℝ := fun i ω ↦ W i ω * (Set.Icc (v - η) (v + η)).indicator 1 (Z i ω)
    have hχ_ind : iIndepFun χ P :=
      hind.comp (fun _ p ↦ p.2 * (Set.Icc (v - η) (v + η)).indicator 1 p.1)
        (fun _ ↦ measurable_snd.mul ((measurable_const.indicator measurableSet_Icc).comp
          measurable_fst))
    have hχ_ident (i : ℕ) : IdentDistrib (χ i) (χ 0) P P :=
      (hident i).comp (measurable_snd.mul ((measurable_const.indicator measurableSet_Icc).comp
        measurable_fst))
    obtain ⟨hχ0_int, hχ0_mean⟩ := integral_mul_indicator_of_map_withDensity_eq
      hZ_aem hW_aem (hW_nn 0) hν measurableSet_Icc
    have hχ_wlln : TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω)
        atTop (fun _ ↦ ν.real (Set.Icc (v - η) (v + η))) := by
      have hχ0_mean' : ∫ ω, χ 0 ω ∂P = ν.real (Set.Icc (v - η) (v + η)) := hχ0_mean
      rw [← hχ0_mean']
      exact tendstoInMeasure_inv_mul_sum hχ0_int hχ_ind hχ_ident
    have hχ_lim : Tendsto (fun (n : ℕ) ↦ P.real {ω |
        β * ε / (2 * (M + 1)) ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω -
          ν.real (Set.Icc (v - η) (v + η))|}) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          ((tendstoInMeasure_iff_dist.mp hχ_wlln) (β * ε / (2 * (M + 1))) h_target)
    have hsqrt_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ M ≤ η * √(n : ℝ) :=
      (eventually_ge_atTop (1 : ℕ)).and
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη_pos
          |>.eventually (eventually_ge_atTop M))
    filter_upwards [hM_ev, hχ_lim.eventually (gt_mem_nhds (by positivity : 0 < γ / 4)),
      hsqrt_ev] with n hnM hnχ ⟨hn1, hn_eta⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsub : {ω | ε ≤ dist (T3 n ω) 0} ⊆ {ω | M < |V n ω|} ∪
        {ω | β * ε / (2 * (M + 1)) ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω -
          ν.real (Set.Icc (v - η) (v + η))|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_contra! hnot
      have hV_le : |V n ω| ≤ M := hnot.1
      have h_vhat_le : |isVaREst Z W β n ω - v| ≤ η := by
        have hmul : √(n : ℝ) * |isVaREst Z W β n ω - v| ≤ η * √(n : ℝ) := by
          have hV_eq : |V n ω| = √(n : ℝ) * |isVaREst Z W β n ω - v| := by
            dsimp only [V]
            rw [abs_mul, abs_of_pos hsqrt_pos]
          linarith
        exact (mul_le_mul_iff_right₀ hsqrt_pos).mp (by linarith)
      have hχ_avg_lt : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω < β * ε / (M + 1) := by
        have hhalf : β * ε / (2 * (M + 1)) + β * ε / (2 * (M + 1)) = β * ε / (M + 1) := by
          field_simp
          ring
        linarith [(abs_le.mp hnot.2.le).2, hν_Icc_lt, hhalf]
      have hsum_le : |∑ i ∈ Finset.range n,
            ((max (Z i ω - isVaREst Z W β n ω) 0 - max (Z i ω - v) 0) +
              (isVaREst Z W β n ω - v) * (Set.Ioi v).indicator 1 (Z i ω)) * W i ω| ≤
          |isVaREst Z W β n ω - v| * ∑ i ∈ Finset.range n, χ i ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hW_nn i ω)]
        have hres := mul_le_mul_of_nonneg_right
          (abs_cvar_linearization_residual_le h_vhat_le (z := Z i ω)) (hW_nn i ω)
        dsimp only [χ]
        linarith [show |isVaREst Z W β n ω - v| *
            (Set.Icc (v - η) (v + η)).indicator 1 (Z i ω) * W i ω =
            |isVaREst Z W β n ω - v| * (W i ω *
              (Set.Icc (v - η) (v + η)).indicator 1 (Z i ω)) by ring]
      have hT3_le : |T3 n ω| ≤ β⁻¹ * |V n ω| * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω) := by
        have hfac : |T3 n ω| = (√(n : ℝ) * β)⁻¹ * |∑ i ∈ Finset.range n,
            ((max (Z i ω - isVaREst Z W β n ω) 0 - max (Z i ω - v) 0) +
              (isVaREst Z W β n ω - v) * (Set.Ioi v).indicator 1 (Z i ω)) * W i ω| := by
          dsimp only [T3]
          rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hsqrt_pos hβ))]
        have hle1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (mul_pos hsqrt_pos hβ).le)
        rw [← hfac] at hle1
        refine hle1.trans_eq ?_
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hV_eq : |V n ω| = √(n : ℝ) * |isVaREst Z W β n ω - v| := by
          dsimp only [V]
          rw [abs_mul, abs_of_pos hsqrt_pos]
        rw [hV_eq]
        field_simp [hsqrt_pos.ne', hn_pos.ne', hβ.ne']
        rw [hsq]
        ring
      have hprod_lt : β⁻¹ * |V n ω| * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω) < ε := by
        have hχ_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω :=
          mul_nonneg (inv_nonneg.mpr hn_pos.le)
            (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (hW_nn i ω) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        have h1 : β⁻¹ * |V n ω| * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω) ≤
            β⁻¹ * M * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hV_le (inv_nonneg.mpr hβ.le)) hχ_nn
        have h2 : β⁻¹ * M * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω) ≤
            β⁻¹ * M * (β * ε / (M + 1)) :=
          mul_le_mul_of_nonneg_left hχ_avg_lt.le (mul_nonneg (inv_nonneg.mpr hβ.le) hM_pos.le)
        have h3 : β⁻¹ * M * (β * ε / (M + 1)) = ε * (M / (M + 1)) := by field_simp [hβ.ne']
        have h4 : ε * (M / (M + 1)) < ε := by
          have hfrac : M / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
          nlinarith
        linarith
      linarith
    have hle : P.real {ω | ε ≤ dist (T3 n ω) 0} ≤ P.real {ω | M < |V n ω|} + P.real {ω |
        β * ε / (2 * (M + 1)) ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, χ i ω -
          ν.real (Set.Icc (v - η) (v + η))|} :=
      (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
      Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ dist (T3 n ω) 0}))
        atTop (𝓝 0)).congr fun n ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]
  rfl

/-- **Sun–Hong (2010) Corollary 2 (IS $\mathrm{CVaR}$ CLT)**: under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_isVaR`, together with $\mathrm{id} \in L^1(\nu)$ and
$(Z_0 - v_\beta)^+ W_0 \in L^2(P)$,
$\sqrt{n}(\hat{C}_{\beta,n}^{\mathrm{IS}} - C_\beta) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \mathrm{Var}((Z_0 - v_\beta)^+ W_0) / \beta^2)$. -/
theorem tendstoInDistribution_isCVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z W : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω)
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = ν)
    (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hL2 : ∃ δ > 0, MemLp (fun ω ↦ W 0 ω * (Set.Ioi (tailVaR ν β - δ)).indicator 1 (Z 0 ω)) 2 P)
    (hν_int : Integrable id ν)
    (hL2_cvar : MemLp (fun ω ↦ max (Z 0 ω - tailVaR ν β) 0 * W 0 ω) 2 P)
    (hG : HasLaw G (gaussianReal 0
      (Var[fun ω ↦ max (Z 0 ω - tailVaR ν β) 0 * W 0 ω; P] / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (isCVaREst Z W β n ω - tailCVaR ν β)) atTop G (fun _ ↦ P) P' := by
  let v := tailVaR ν β
  have hZ_aem : ∀ i, AEMeasurable (Z i) P := fun i ↦
    continuous_fst.measurable.comp_aemeasurable (hident i).aemeasurable_fst
  have hW_aem : ∀ i, AEMeasurable (W i) P := fun i ↦
    continuous_snd.measurable.comp_aemeasurable (hident i).aemeasurable_fst
  have hcont_v : ContinuousAt (cdf ν) v := hderiv.continuousAt
  have hcdf_v : cdf ν v = 1 - β := cdf_tailVaR_eq_of_continuousAt hβ hcont_v
  have htail_v : ν.real (Set.Ioi v) = β := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_v]; ring
  let ψ : ℕ → Ω → ℝ := fun i ω ↦ max (Z i ω - v) 0 * W i ω
  have hψ_ind : iIndepFun ψ P :=
    hind.comp (fun _ p ↦ max (p.1 - v) 0 * p.2)
      (fun _ ↦ ((measurable_fst.sub measurable_const).max measurable_const).mul measurable_snd)
  have hψ_ident (i : ℕ) : IdentDistrib (ψ i) (ψ 0) P P :=
    (hident i).comp
      (((measurable_fst.sub measurable_const).max measurable_const).mul measurable_snd)
  have hcall_int : Integrable (fun x : ℝ ↦ max (x - v) 0) ν := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hν_int v
  have hψ0_mean : P[ψ 0] = ∫ x, max (x - v) 0 ∂ν :=
    (integral_mul_comp_of_map_withDensity_eq (hZ_aem 0) (hW_aem 0) (hW_nn 0) hν
      ((measurable_id.sub measurable_const).max measurable_const)
      (fun _ ↦ le_max_right _ _) hcall_int).2
  have hC_eq : tailCVaR ν β = v + β⁻¹ * P[ψ 0] := by
    rw [hψ0_mean, ← tailRUObj_apply, tailRUObj_tailVaR_eq hν_int hβ]
  let S_ψ : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, ψ i ω - (n : ℝ) * P[ψ 0])
  let U : ℕ → Ω → ℝ := fun n ω ↦ β⁻¹ * S_ψ n ω
  have hS_clt : TendstoInDistribution S_ψ atTop id (fun _ ↦ P)
      (gaussianReal 0 Var[ψ 0; P].toNNReal) :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hL2_cvar hψ_ind hψ_ident
  have hU_clt : TendstoInDistribution U atTop G (fun _ ↦ P) P' := by
    have hdiv_eq : Var[ψ 0; P] / β ^ 2 = Var[ψ 0; P] * (β⁻¹) ^ 2 := by ring
    exact tendstoInDistribution_const_mul_gaussianReal (variance_nonneg (ψ 0) P) hS_clt
      (hdiv_eq ▸ hG)
  have hVaR_clt := tendstoInDistribution_isVaR hβ hf_v hind hident hW_nn hν hderiv hL2 HasLaw.id
  let V : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) * (isVaREst Z W β n ω - v)
  let ξ : ℕ → Ω → ℝ := fun i ω ↦ W i ω * (Set.Ioi v).indicator 1 (Z i ω)
  have hξ_ind : iIndepFun ξ P :=
    hind.comp (fun _ p ↦ p.2 * (Set.Ioi v).indicator 1 p.1)
      (fun _ ↦ measurable_snd.mul ((measurable_const.indicator measurableSet_Ioi).comp
        measurable_fst))
  have hξ_ident (i : ℕ) : IdentDistrib (ξ i) (ξ 0) P P :=
    (hident i).comp (measurable_snd.mul ((measurable_const.indicator measurableSet_Ioi).comp
      measurable_fst))
  obtain ⟨hξ0_int, hξ0_mean⟩ := integral_mul_indicator_of_map_withDensity_eq
    (hZ_aem 0) (hW_aem 0) (hW_nn 0) hν measurableSet_Ioi
  have hξ_wlln : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω) atTop (fun _ ↦ β) := by
    have hξ0_mean' : ∫ ω, ξ 0 ω ∂P = β := hξ0_mean.trans htail_v
    rw [← hξ0_mean']
    exact tendstoInMeasure_inv_mul_sum hξ0_int hξ_ind hξ_ident
  let D : ℕ → Ω → ℝ := fun n ω ↦ 1 - β⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω)
  have hD_zero : TendstoInMeasure P D atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp only [Pi.zero_apply]
    have heq : (fun (n : ℕ) ↦ P {ω | ε ≤ dist (D n ω) 0}) =
        fun (n : ℕ) ↦ P {ω | ε * β ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω - β|} := by
      ext n; congr 1; ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
      have hid : D n ω = -β⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω - β) := by
        dsimp only [D]; field_simp [hβ.1.ne']; ring
      rw [hid, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβ.1), mul_comm β⁻¹]
      exact le_mul_inv_iff₀ hβ.1
    rw [heq]
    simpa only [Real.dist_eq] using (tendstoInMeasure_iff_dist.mp hξ_wlln) (ε * β) (mul_pos hε hβ.1)
  have hT2_zero : TendstoInMeasure P (fun (n : ℕ) ω ↦ V n ω * D n ω) atTop 0 :=
    tendstoInMeasure_mul_zero_of_bounded hVaR_clt hD_zero
  let T3 : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ) * β)⁻¹ * ∑ i ∈ Finset.range n,
      ((max (Z i ω - isVaREst Z W β n ω) 0 - max (Z i ω - v) 0) +
        (isVaREst Z W β n ω - v) * (Set.Ioi v).indicator 1 (Z i ω)) * W i ω
  have hT3_zero : TendstoInMeasure P T3 atTop 0 :=
    tendstoInMeasure_cvar_linearization_residual hβ.1 hind hident hW_nn hν hcont_v hVaR_clt
  have hC_aem (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) * (isCVaREst Z W β n ω - tailCVaR ν β)) P :=
    ((aemeasurable_isCVaREst hZ_aem hW_aem hW_nn hβ.1.le n).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hU_clt hC_aem fun ε hε ↦ ?_
  have h2_lim : Tendsto (fun n : ℕ ↦ P.real {ω | ε / 2 ≤ |V n ω * D n ω|}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq,
      Pi.zero_apply, sub_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((tendstoInMeasure_iff_dist.mp hT2_zero) (ε / 2) (half_pos hε))
  have h3_lim : Tendsto (fun n : ℕ ↦ P.real {ω | ε / 2 ≤ |T3 n ω|}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq,
      Pi.zero_apply, sub_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((tendstoInMeasure_iff_dist.mp hT3_zero) (ε / 2) (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (by simpa only [add_zero] using h2_lim.add h3_lim)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiff_id (ω : Ω) :
      √(n : ℝ) * (isCVaREst Z W β n ω - tailCVaR ν β) - U n ω = V n ω * D n ω + T3 n ω := by
    let vhat := isVaREst Z W β n ω
    have hsum1 : ∑ i ∈ Finset.range n,
          ((max (Z i ω - vhat) 0 - max (Z i ω - v) 0) +
            (vhat - v) * (Set.Ioi v).indicator 1 (Z i ω)) * W i ω =
        (∑ i ∈ Finset.range n, max (Z i ω - vhat) 0 * W i ω) -
          (∑ i ∈ Finset.range n, ψ i ω) + (vhat - v) * (∑ i ∈ Finset.range n, ξ i ω) := by
      have h_eq : ∑ i ∈ Finset.range n,
            ((max (Z i ω - vhat) 0 - max (Z i ω - v) 0) +
              (vhat - v) * (Set.Ioi v).indicator 1 (Z i ω)) * W i ω =
          ∑ i ∈ Finset.range n,
            (max (Z i ω - vhat) 0 * W i ω - ψ i ω + (vhat - v) * ξ i ω) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [ψ, ξ]; ring
      rw [h_eq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    dsimp only [U, S_ψ, V, D, T3]
    rw [isCVaREst_apply, hC_eq, hsum1]
    change √(n : ℝ) * (vhat + ((n : ℝ) * β)⁻¹ * ∑ i ∈ Finset.range n, max (Z i ω - vhat) 0 * W i ω -
        (v + β⁻¹ * P[ψ 0])) -
        β⁻¹ * ((√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, ψ i ω - (n : ℝ) * P[ψ 0])) =
      √(n : ℝ) * (vhat - v) * (1 - β⁻¹ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω)) +
        (√(n : ℝ) * β)⁻¹ * ((∑ i ∈ Finset.range n, max (Z i ω - vhat) 0 * W i ω) -
          (∑ i ∈ Finset.range n, ψ i ω) + (vhat - v) * (∑ i ∈ Finset.range n, ξ i ω))
    field_simp [hsqrt_pos.ne', hn_pos.ne', hβ.1.ne']
    rw [hsq]
    ring
  have hsub : {ω | ε ≤ dist (√(n : ℝ) * (isCVaREst Z W β n ω - tailCVaR ν β)) (U n ω)} ⊆
      {ω | ε / 2 ≤ |V n ω * D n ω|} ∪ {ω | ε / 2 ≤ |T3 n ω|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.dist_eq, hdiff_id ω] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hnot
    linarith [abs_add_le (V n ω * D n ω) (T3 n ω)]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

/-- Negated form of `ProbabilityTheory.tendstoInDistribution_isCVaR`:
$\sqrt{n}(C_\beta - \hat{C}_{\beta,n}^{\mathrm{IS}}) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \mathrm{Var}((Z_0 - v_\beta)^+ W_0) / \beta^2)$. -/
theorem tendstoInDistribution_sub_isCVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z W : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω)
    (hν : (P.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = ν)
    (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hL2 : ∃ δ > 0, MemLp (fun ω ↦ W 0 ω * (Set.Ioi (tailVaR ν β - δ)).indicator 1 (Z 0 ω)) 2 P)
    (hν_int : Integrable id ν)
    (hL2_cvar : MemLp (fun ω ↦ max (Z 0 ω - tailVaR ν β) 0 * W 0 ω) 2 P)
    (hG : HasLaw G (gaussianReal 0
      (Var[fun ω ↦ max (Z 0 ω - tailVaR ν β) 0 * W 0 ω; P] / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (tailCVaR ν β - isCVaREst Z W β n ω))
      atTop G (fun _ ↦ P) P' := by
  have hpos := tendstoInDistribution_isCVaR hβ hf_v hind hident hW_nn hν hderiv hL2 hν_int
    hL2_cvar hG
  have hneg_eq : (fun (n : ℕ) ω ↦ -(√(n : ℝ) * (isCVaREst Z W β n ω - tailCVaR ν β))) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (tailCVaR ν β - isCVaREst Z W β n ω) := by
    ext n ω; ring
  simpa only [hneg_eq] using tendstoInDistribution_neg_gaussianReal hpos hG

end SunHongCVaR

/-! ### 2. Empirical Monte Carlo Specializations and Exponential Witness -/

section EmpiricalAndWitness

private lemma variance_indicator_Ioi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hZ : AEMeasurable Z P) (hν : P.map Z = ν) {v β : ℝ}
    (hcdf : cdf ν v = 1 - β) :
    Var[fun ω ↦ (1 : ℝ) * (Set.Ioi v).indicator 1 (Z ω); P] = β * (1 - β) := by
  let ξ : Ω → ℝ := fun ω ↦ (Set.Ioi v).indicator 1 (Z ω)
  have heq : (fun ω ↦ (1 : ℝ) * (Set.Ioi v).indicator 1 (Z ω)) = ξ := funext fun _ ↦ one_mul _
  have hξ_aem : AEMeasurable ξ P :=
    (measurable_const.indicator measurableSet_Ioi).comp_aemeasurable hZ
  have hξ_memLp : MemLp ξ 2 P :=
    MemLp.of_bound hξ_aem.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [ξ]
      by_cases h : v < Z ω <;> simp [h])
  have hξ_sq : ξ ^ 2 = ξ := by
    ext ω; dsimp only [Pi.pow_apply, ξ]
    by_cases h : v < Z ω <;> simp [h]
  have hW_ν : (P.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))).map Z = ν := by
    simpa only [ENNReal.ofReal_one, show (fun _ : Ω ↦ (1 : ℝ≥0∞)) = 1 from rfl,
      withDensity_one] using hν
  have hξ_mean : P[ξ] = β := by
    obtain ⟨_, h_eq⟩ := integral_mul_indicator_of_map_withDensity_eq hZ aemeasurable_const
      (fun _ ↦ zero_le_one) hW_ν (measurableSet_Ioi (a := v))
    have heq' : P[ξ] = ν.real (Set.Ioi v) := by
      simpa only [ξ, one_mul] using h_eq
    rw [heq', Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]
    ring
  rw [heq, variance_eq_sub hξ_memLp, hξ_sq, hξ_mean]
  ring

/-- Naive Monte Carlo specialization of `ProbabilityTheory.tendstoInDistribution_isVaR`
($W \equiv 1$): $\sqrt{n}(\hat{v}_{\beta,n} - v_\beta) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \beta(1 - \beta) / f_v^2)$. -/
theorem tendstoInDistribution_empiricalVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hν : P.map (Z 0) = ν) (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hG : HasLaw G (gaussianReal 0 (β * (1 - β) / f_v ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (isVaREst Z (fun _ _ ↦ 1) β n ω - tailVaR ν β))
      atTop G (fun _ ↦ P) P' := by
  have hind_pair : iIndepFun (fun i ω ↦ (Z i ω, (1 : ℝ))) P :=
    hind.comp (fun _ z ↦ (z, (1 : ℝ))) (fun _ ↦ measurable_id.prodMk measurable_const)
  have hident_pair (i : ℕ) : IdentDistrib (fun ω ↦ (Z i ω, (1 : ℝ)))
      (fun ω ↦ (Z 0 ω, (1 : ℝ))) P P :=
    (hident i).comp (measurable_id.prodMk measurable_const)
  have hν_w : (P.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))).map (Z 0) = ν := by
    simpa only [ENNReal.ofReal_one, show (fun _ : Ω ↦ (1 : ℝ≥0∞)) = 1 from rfl,
      withDensity_one] using hν
  have hL2 : ∃ δ > 0, MemLp
      (fun ω ↦ (1 : ℝ) * (Set.Ioi (tailVaR ν β - δ)).indicator 1 (Z 0 ω)) 2 P := by
    refine ⟨1, zero_lt_one, MemLp.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)⟩
    · exact ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
        (hident 0).aemeasurable_fst).const_mul _ |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, one_mul]
      simp only [Set.indicator_apply]
      split_ifs <;> norm_num
  have hvar : Var[fun ω ↦ (1 : ℝ) * (Set.Ioi (tailVaR ν β)).indicator 1 (Z 0 ω); P] =
      β * (1 - β) :=
    variance_indicator_Ioi_eq (hident 0).aemeasurable_fst hν
      (cdf_tailVaR_eq_of_continuousAt hβ hderiv.continuousAt)
  exact tendstoInDistribution_isVaR hβ hf_v hind_pair hident_pair (fun _ _ ↦ zero_le_one) hν_w
    hderiv hL2 (hvar ▸ hG)

/-- Negated naive Monte Carlo $\mathrm{VaR}$ CLT:
$\sqrt{n}(v_\beta - \hat{v}_{\beta,n}) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \beta(1 - \beta) / f_v^2)$. -/
theorem tendstoInDistribution_sub_empiricalVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hν : P.map (Z 0) = ν) (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hG : HasLaw G (gaussianReal 0 (β * (1 - β) / f_v ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (tailVaR ν β - isVaREst Z (fun _ _ ↦ 1) β n ω))
      atTop G (fun _ ↦ P) P' := by
  have hpos := tendstoInDistribution_empiricalVaR hβ hf_v hind hident hν hderiv hG
  have hneg_eq : (fun (n : ℕ) ω ↦ -(√(n : ℝ) * (isVaREst Z (fun _ _ ↦ 1) β n ω - tailVaR ν β))) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (tailVaR ν β - isVaREst Z (fun _ _ ↦ 1) β n ω) := by
    ext n ω; ring
  simpa only [hneg_eq] using tendstoInDistribution_neg_gaussianReal hpos hG

/-- Naive Monte Carlo specialization of `ProbabilityTheory.tendstoInDistribution_isCVaR`
($W \equiv 1$): $\sqrt{n}(\hat{C}_{\beta,n} - C_\beta) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \mathrm{Var}((Z_0 - v_\beta)^+) / \beta^2)$. -/
theorem tendstoInDistribution_empiricalCVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hν : P.map (Z 0) = ν) (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hZ_memLp : MemLp (Z 0) 2 P)
    (hG : HasLaw G (gaussianReal 0
      (Var[fun ω ↦ max (Z 0 ω - tailVaR ν β) 0; P] / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (isCVaREst Z (fun _ _ ↦ 1) β n ω - tailCVaR ν β))
      atTop G (fun _ ↦ P) P' := by
  have hind_pair : iIndepFun (fun i ω ↦ (Z i ω, (1 : ℝ))) P :=
    hind.comp (fun _ z ↦ (z, (1 : ℝ))) (fun _ ↦ measurable_id.prodMk measurable_const)
  have hident_pair (i : ℕ) : IdentDistrib (fun ω ↦ (Z i ω, (1 : ℝ)))
      (fun ω ↦ (Z 0 ω, (1 : ℝ))) P P :=
    (hident i).comp (measurable_id.prodMk measurable_const)
  have hν_w : (P.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))).map (Z 0) = ν := by
    simpa only [ENNReal.ofReal_one, show (fun _ : Ω ↦ (1 : ℝ≥0∞)) = 1 from rfl,
      withDensity_one] using hν
  have hL2 : ∃ δ > 0, MemLp
      (fun ω ↦ (1 : ℝ) * (Set.Ioi (tailVaR ν β - δ)).indicator 1 (Z 0 ω)) 2 P := by
    refine ⟨1, zero_lt_one, MemLp.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)⟩
    · exact ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
        (hident 0).aemeasurable_fst).const_mul _ |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, one_mul]
      simp only [Set.indicator_apply]
      split_ifs <;> norm_num
  have hν_int : Integrable id ν := by
    rw [← hν]
    exact (integrable_map_measure aestronglyMeasurable_id (hident 0).aemeasurable_fst).mpr
      (hZ_memLp.integrable one_le_two)
  have hL2_cvar : MemLp (fun ω ↦ max (Z 0 ω - tailVaR ν β) 0 * (1 : ℝ)) 2 P := by
    refine (hZ_memLp.sub (memLp_const (tailVaR ν β))).of_le ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (((hident 0).aemeasurable_fst.sub_const _).max aemeasurable_const).mul_const _
        |>.aestronglyMeasurable
    · rw [mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
  have hvar_eq : Var[fun ω ↦ max (Z 0 ω - tailVaR ν β) 0 * (1 : ℝ); P] =
      Var[fun ω ↦ max (Z 0 ω - tailVaR ν β) 0; P] := by
    simp only [mul_one]
  exact tendstoInDistribution_isCVaR hβ hf_v hind_pair hident_pair (fun _ _ ↦ zero_le_one) hν_w
    hderiv hL2 hν_int hL2_cvar (hvar_eq ▸ hG)

/-- Negated naive Monte Carlo $\mathrm{CVaR}$ CLT:
$\sqrt{n}(C_\beta - \hat{C}_{\beta,n}) \xrightarrow{\mathcal{D}}
\mathcal{N}(0, \mathrm{Var}((Z_0 - v_\beta)^+) / \beta^2)$. -/
theorem tendstoInDistribution_sub_empiricalCVaR
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {G : Ω' → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β f_v : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hf_v : 0 < f_v)
    (hind : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hν : P.map (Z 0) = ν) (hderiv : HasDerivAt (cdf ν) f_v (tailVaR ν β))
    (hZ_memLp : MemLp (Z 0) 2 P)
    (hG : HasLaw G (gaussianReal 0
      (Var[fun ω ↦ max (Z 0 ω - tailVaR ν β) 0; P] / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (tailCVaR ν β - isCVaREst Z (fun _ _ ↦ 1) β n ω))
      atTop G (fun _ ↦ P) P' := by
  have hpos := tendstoInDistribution_empiricalCVaR hβ hf_v hind hident hν hderiv hZ_memLp hG
  have hneg_eq : (fun (n : ℕ) ω ↦ -(√(n : ℝ) * (isCVaREst Z (fun _ _ ↦ 1) β n ω - tailCVaR ν β))) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (tailCVaR ν β - isCVaREst Z (fun _ _ ↦ 1) β n ω) := by
    ext n ω; ring
  simpa only [hneg_eq] using tendstoInDistribution_neg_gaussianReal hpos hG

/-- Active non-vacuity witness on the infinite-product standard exponential space
`Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)` with nontrivial importance weights
`W i ω = if 0 ≤ ω i then 2 * exp (-ω i) else 0` and scaled outputs `Z i ω = 2 * ω i`. -/
theorem exists_tendstoInDistribution_isVaR_isCVaR_witness :
    ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (Z W : ℕ → (ℕ → ℝ) → ℝ) (v f_v : ℝ),
      (P : Measure (ℕ → ℝ)) = Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) ∧
      0 < f_v ∧ (∃ ω, W 0 ω ≠ 1) ∧
      (∀ i ω, 0 ≤ W i ω) ∧
      ((P : Measure (ℕ → ℝ)).withDensity
        (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = expMeasure 1 ∧
      HasDerivAt (cdf (expMeasure 1)) f_v (tailVaR (expMeasure 1) (1 / 2)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * (isVaREst Z W (1 / 2) n ω - tailVaR (expMeasure 1) (1 / 2)))
        atTop (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ)))
        (gaussianReal 0
          (Var[fun ω ↦ W 0 ω * (Set.Ioi (tailVaR (expMeasure 1) (1 / 2))).indicator 1 (Z 0 ω);
            (P : Measure (ℕ → ℝ))] / f_v ^ 2).toNNReal) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          √(n : ℝ) * (isCVaREst Z W (1 / 2) n ω - tailCVaR (expMeasure 1) (1 / 2)))
        atTop (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ)))
        (gaussianReal 0
          (Var[fun ω ↦ max (Z 0 ω - tailVaR (expMeasure 1) (1 / 2)) 0 * W 0 ω;
            (P : Measure (ℕ → ℝ))] / (1 / 2 : ℝ) ^ 2).toNNReal) ∧
      v = tailVaR (expMeasure 1) (1 / 2) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let P : ProbabilityMeasure (ℕ → ℝ) := ⟨P₀, inferInstance⟩
  let W₀ : ℝ → ℝ := fun x ↦ if 0 ≤ x then 2 * Real.exp (-x) else 0
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ 2 * ω i
  let W : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ W₀ (ω i)
  let v := tailVaR (expMeasure 1) (1 / 2)
  let f_v := Real.exp (-v)
  have hf_v : 0 < f_v := Real.exp_pos _
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hW₀_nn : ∀ x, 0 ≤ W₀ x := fun x ↦ by
    dsimp only [W₀]; split_ifs <;> positivity
  have hW₀_le : ∀ x, W₀ x ≤ 2 := fun x ↦ by
    dsimp only [W₀]; split_ifs with hx
    · have hle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · norm_num
  have hW₀_meas : Measurable W₀ :=
    Measurable.ite measurableSet_Ici
      (measurable_const.mul (Real.measurable_exp.comp measurable_neg))
      measurable_const
  have hpair_meas : Measurable (fun x : ℝ ↦ (2 * x, W₀ x)) :=
    (measurable_id.const_mul 2).prodMk hW₀_meas
  have hind_eval : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ expMeasure 1
  have hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P₀ :=
    hind_eval.comp (fun _ x ↦ (2 * x, W₀ x)) (fun _ ↦ hpair_meas)
  have hident_eval (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) (fun ω ↦ ω 0) P₀ P₀ :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      dsimp only [P₀]
      rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) i,
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) 0]⟩
  have hident (i : ℕ) : IdentDistrib (fun ω ↦ (Z i ω, W i ω))
      (fun ω ↦ (Z 0 ω, W 0 ω)) P₀ P₀ :=
    (hident_eval i).comp hpair_meas
  have hν : (P₀.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) = expMeasure 1 := by
    have heval0 : P₀.map (fun ω : ℕ → ℝ ↦ ω 0) = expMeasure 1 := by
      dsimp only [P₀]
      exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) 0
    have hstep1 : (P₀.withDensity (fun ω ↦ ENNReal.ofReal (W₀ (ω 0)))).map (fun ω ↦ ω 0) =
        (expMeasure 1).withDensity (fun x ↦ ENNReal.ofReal (W₀ x)) := by
      ext s hs
      rw [Measure.map_apply (measurable_pi_apply 0) hs,
        withDensity_apply _ (measurable_pi_apply 0 hs),
        withDensity_apply _ hs, ← heval0]
      exact (setLIntegral_map hs (ENNReal.measurable_ofReal.comp hW₀_meas)
        (measurable_pi_apply 0)).symm
    have hstep2 : (expMeasure 1).withDensity (fun x ↦ ENNReal.ofReal (W₀ x)) = expMeasure 2 := by
      have hmeas_exp : Measurable (exponentialPDF 1) := by
        have heq : exponentialPDF 1 = fun x ↦ ENNReal.ofReal
            (if 0 ≤ x then 1 * Real.exp (-(1 * x)) else 0) :=
          funext (exponentialPDF_eq 1)
        rw [heq]
        exact ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ici
          ((Real.measurable_exp.comp (measurable_id.const_mul 1).neg).const_mul 1)
          measurable_const)
      have hW₀_enn : Measurable (fun x ↦ ENNReal.ofReal (W₀ x)) :=
        ENNReal.measurable_ofReal.comp hW₀_meas
      rw [TauCeti.Probability.expMeasure_eq_withDensity,
        TauCeti.Probability.expMeasure_eq_withDensity,
        ← MeasureTheory.withDensity_mul volume hmeas_exp hW₀_enn]
      congr 1; ext x
      rw [Pi.mul_apply, exponentialPDF_eq, exponentialPDF_eq]
      dsimp only [W₀]
      split_ifs with hx
      · rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_one (Real.exp_nonneg _))]
        congr 1; rw [one_mul, mul_left_comm, ← Real.exp_add]; ring_nf
      · simp
    have hstep3 : (P₀.withDensity (fun ω ↦ ENNReal.ofReal (W 0 ω))).map (Z 0) =
        ((P₀.withDensity (fun ω ↦ ENNReal.ofReal (W₀ (ω 0)))).map (fun ω ↦ ω 0)).map
          (fun x ↦ 2 * x) :=
      (Measure.map_map (measurable_id.const_mul 2) (measurable_pi_apply 0)).symm
    rw [hstep3, hstep1, hstep2]
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      TauCeti.Probability.expMeasure_map_const_mul (r := (2 : ℝ)) zero_lt_two
  have hcdf_eq : ∀ x, cdf (expMeasure 1) x = if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
    intro x
    have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf (expMeasure 1) x
    have h2 := TauCeti.Probability.measureReal_Ioi_expMeasure (r := (1 : ℝ)) zero_lt_one x
    rw [h2, one_mul] at h1
    split_ifs with hx
    · simp only [hx, ↓reduceIte] at h1; linarith
    · simp only [hx, ↓reduceIte] at h1; linarith
  have hv_pos : 0 < v := by
    have hle : (1 / 2 : ℝ) ≤ cdf (expMeasure 1) v := by
      have hv_q : v = (expMeasure 1).quantile (1 / 2) := by
        dsimp only [v]
        rw [tailVaR_apply, valueAtRisk_apply]
        norm_num
      rw [hv_q]
      exact Measure.le_cdf_quantile (expMeasure 1) (by norm_num)
    by_contra! hle0
    have h0 : cdf (expMeasure 1) v ≤ 0 := by
      rw [hcdf_eq]
      split_ifs with h0
      · have heq : v = 0 := le_antisymm hle0 h0
        simp [heq]
      · exact le_rfl
    linarith
  have hderiv : HasDerivAt (cdf (expMeasure 1)) f_v v := by
    have hd0 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (0 - Real.exp (-v) * -1) v :=
      (hasDerivAt_const v (1 : ℝ)).sub ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v))
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-v)) v := by
      convert hd0 using 1
      ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv_pos] with x (hx : 0 < x)
    rw [hcdf_eq x]
    split_ifs with h
    · rfl
    · exact absurd hx.le h
  have hL2 : ∃ δ > 0, MemLp
      (fun ω ↦ W 0 ω * (Set.Ioi (v - δ)).indicator 1 (Z 0 ω)) 2 P₀ := by
    refine ⟨1, zero_lt_one, MemLp.of_bound ?_ 2 (Eventually.of_forall fun ω ↦ ?_)⟩
    · exact ((hW₀_meas.comp (measurable_pi_apply 0)).mul
        ((measurable_const.indicator measurableSet_Ioi).comp
          ((measurable_pi_apply 0).const_mul 2))).aestronglyMeasurable
    · dsimp only [W]
      rw [Real.norm_of_nonneg (mul_nonneg (hW₀_nn (ω 0))
        (Set.indicator_nonneg (s := Set.Ioi (v - 1)) (f := (1 : ℝ → ℝ))
          (fun _ _ ↦ zero_le_one) (Z 0 ω)))]
      have hind_le : (Set.Ioi (v - 1)).indicator (1 : ℝ → ℝ) (Z 0 ω) ≤ 1 := by
        simp only [Set.indicator_apply]
        split_ifs <;> norm_num
      calc W₀ (ω 0) * (Set.Ioi (v - 1)).indicator 1 (Z 0 ω)
          ≤ W₀ (ω 0) * 1 := mul_le_mul_of_nonneg_left hind_le (hW₀_nn _)
        _ ≤ 2 := by rw [mul_one]; exact hW₀_le _
  have hν_int : Integrable id (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1).congr
      (Eventually.of_forall fun x ↦ by simp)
  have hL2_cvar : MemLp (fun ω ↦ max (Z 0 ω - v) 0 * W 0 ω) 2 P₀ := by
    have h_eval0 : MemLp (fun ω : ℕ → ℝ ↦ ω 0) 2 P₀ := by
      have hmp := measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ expMeasure 1) 0
      exact (TauCeti.Probability.memLp_id_expMeasure (r := (1 : ℝ))
        zero_lt_one).comp_measurePreserving hmp
    have h_lin : MemLp (fun ω : ℕ → ℝ ↦ (4 : ℝ) * ω 0 + 2 * |v|) 2 P₀ :=
      (h_eval0.const_mul 4).add (memLp_const _)
    have hf_meas : Measurable (fun ω : ℕ → ℝ ↦ max (Z 0 ω - v) 0 * W 0 ω) := by
      have hm1 : Measurable (fun ω : ℕ → ℝ ↦ max (2 * ω 0 - v) 0) :=
        (((measurable_pi_apply 0).const_mul 2).sub
          (measurable_const : Measurable fun _ : ℕ → ℝ ↦ v)).max
          (measurable_const : Measurable fun _ : ℕ → ℝ ↦ (0 : ℝ))
      have hm2 : Measurable (fun ω : ℕ → ℝ ↦ W₀ (ω 0)) := hW₀_meas.comp (measurable_pi_apply 0)
      exact hm1.mul hm2
    refine h_lin.of_le hf_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ max (Z 0 ω - v) 0 * W 0 ω := mul_nonneg (le_max_right _ _) (hW₀_nn _)
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    by_cases hx : 0 ≤ ω 0
    · have hmax_le : max (2 * ω 0 - v) 0 ≤ 2 * ω 0 + |v| :=
        max_le (by linarith [neg_le_abs v]) (by positivity [abs_nonneg v])
      calc max (Z 0 ω - v) 0 * W 0 ω
          ≤ (2 * ω 0 + |v|) * 2 := mul_le_mul hmax_le (hW₀_le _) (hW₀_nn _) (by positivity)
        _ = 4 * ω 0 + 2 * |v| := by ring
        _ ≤ abs (4 * ω 0 + 2 * |v|) := le_abs_self _
    · have hw0 : W 0 ω = 0 := by
        dsimp only [W, W₀]
        simp [hx]
      rw [hw0, mul_zero]
      exact abs_nonneg _
  refine ⟨P, Z, W, v, f_v, rfl, hf_v, ⟨fun _ ↦ 0, by simp [W, W₀]⟩, fun i ω ↦ hW₀_nn _,
    hν, hderiv,
    tendstoInDistribution_isVaR hβ hf_v hind hident (fun i ω ↦ hW₀_nn _) hν hderiv hL2 HasLaw.id,
    tendstoInDistribution_isCVaR hβ hf_v hind hident (fun i ω ↦ hW₀_nn _) hν hderiv hL2 hν_int
      hL2_cvar HasLaw.id, rfl⟩

end EmpiricalAndWitness

end ProbabilityTheory
