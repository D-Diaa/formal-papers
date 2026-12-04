module

public import PaperLib.Probability.LargeDeviations.Variational.ColeHopf
public import PaperLib.Probability.LargeDeviations.Variational.PicardODE
public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Single Sub-Step Expectation Bound for Cole–Hopf Feedback Controls

This module establishes the Gaussian increment moment identities, the Tonelli bound on continuous
Brownian modifications, and the single sub-step $O(h^{3/2})$ expectation-only Itô remainder bound
(`PaperLib.coleHopf_substep_expectation_bound`) used to telescope the expectation-only second-order
Itô identity in `PaperLib.Probability.LargeDeviations.Variational.OneStepIto`.

## Main results

* `PaperLib.intervalIntegral_eq_setIntegral_nnvolume`
* `PaperLib.coleHopf_substep_expectation_bound`

## References

* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
* A. Budhiraja and P. Dupuis, *A variational representation for positive functionals of infinite
  dimensional Brownian motion*, Probab. Math. Statist. **20** (2000), no. 1, 39–61.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib

/-! ### 1. Gaussian Increment Moments and Auxiliary Measurability -/

private lemma integral_sub_and_sq_of_isPreBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (W t ω - W s ω) ∂P = 0) ∧
      (∫ ω, (W t ω - W s ω) ^ 2 ∂P = (t : ℝ) - (s : ℝ)) ∧
      (∫ ω, |W t ω - W s ω| ∂P ≤ Real.sqrt ((t : ℝ) - (s : ℝ))) ∧
      (∀ p : ℕ, Integrable (fun ω ↦ |W t ω - W s ω| ^ p) P ∧
        ∫ ω, |W t ω - W s ω| ^ p ∂P =
          (Real.sqrt ((t : ℝ) - (s : ℝ))) ^ p *
            ∫ z : ℝ, |z| ^ p ∂(gaussianReal 0 1)) := by
  have hts_eq : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  have hnd : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)), hts_eq]
  have hlaw : HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (t - s)) P := by
    have h : HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P :=
      hW.hasLaw_sub t s
    rwa [hnd] at h
  have hmean : ∫ ω, (W t ω - W s ω) ∂P = 0 := by
    have h := hlaw.integral_comp (f := id) (by fun_prop)
    simpa only [Function.comp_def, id_eq, integral_id_gaussianReal] using h
  have hsq : ∫ ω, (W t ω - W s ω) ^ 2 ∂P = (t : ℝ) - (s : ℝ) := by
    have h := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (t - s)) = ((t - s : ℝ≥0) : ℝ) := by
      have hv : Var[id; gaussianReal 0 (t - s)] = ((t - s : ℝ≥0) : ℝ) :=
        variance_id_gaussianReal (μ := 0) (v := t - s)
      rw [variance_eq_integral measurable_id.aemeasurable] at hv
      simp only [id_eq] at hv
      rw [integral_id_gaussianReal] at hv
      simpa only [sub_zero] using hv
    rw [← hts_eq, ← hvar]
    simpa only [Function.comp_def] using h
  have hpow : ∀ p : ℕ, Integrable (fun ω ↦ |W t ω - W s ω| ^ p) P ∧
      ∫ ω, |W t ω - W s ω| ^ p ∂P =
        (Real.sqrt ((t : ℝ) - (s : ℝ))) ^ p * ∫ z : ℝ, |z| ^ p ∂(gaussianReal 0 1) := by
    intro p
    have hmem_g : MemLp id (p : ℝ≥0) (gaussianReal 0 (t - s)) := memLp_id_gaussianReal p
    have hint_g : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 (t - s)) := by
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      · simpa only [id_eq, Real.norm_eq_abs] using hmem_g.integrable_norm_pow hp
    have hint_P : Integrable (fun ω ↦ |W t ω - W s ω| ^ p) P := by
      change Integrable ((fun x : ℝ ↦ |x| ^ p) ∘ (fun ω ↦ W t ω - W s ω)) P
      exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp
        (hlaw.map_eq.symm ▸ hint_g)
    refine ⟨hint_P, ?_⟩
    have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ |x| ^ p) (by fun_prop)
    have hscale : gaussianReal 0 (t - s) =
        (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt ((t : ℝ) - (s : ℝ)) * z) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply NNReal.eq
        simp only [mul_one, NNReal.coe_mk, hts_eq]
        exact (Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hst))).symm
    have hmap : ∫ x : ℝ, |x| ^ p ∂(gaussianReal 0 (t - s)) =
        (Real.sqrt ((t : ℝ) - (s : ℝ))) ^ p * ∫ z : ℝ, |z| ^ p ∂(gaussianReal 0 1) := by
      rw [hscale, integral_map (by fun_prop) (by fun_prop)]
      have heq (z : ℝ) : |Real.sqrt ((t : ℝ) - (s : ℝ)) * z| ^ p =
          (Real.sqrt ((t : ℝ) - (s : ℝ))) ^ p * |z| ^ p := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
      simp_rw [heq]
      rw [integral_const_mul]
    simpa only [Function.comp_def, hmap] using hcomp
  have habs_le : ∫ ω, |W t ω - W s ω| ∂P ≤ Real.sqrt ((t : ℝ) - (s : ℝ)) := by
    let _ : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
    have h1 : Integrable (fun ω ↦ |W t ω - W s ω|) P := by
      simpa only [pow_one] using (hpow 1).1
    have h2 : Integrable ((fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ |W t ω - W s ω|) P := (hpow 2).1
    have hj : (∫ ω, |W t ω - W s ω| ∂P) ^ 2 ≤ ∫ ω, |W t ω - W s ω| ^ 2 ∂P := by
      simpa only [Function.comp_def] using
        ConvexOn.map_integral_le (convexOn_pow 2) (continuous_pow 2).continuousOn isClosed_Ici
          (.of_forall fun _ ↦ abs_nonneg _) h1 h2
    have hsq_abs : ∫ ω, |W t ω - W s ω| ^ 2 ∂P = (t : ℝ) - (s : ℝ) := by
      simp_rw [sq_abs]; exact hsq
    rw [hsq_abs] at hj
    exact Real.le_sqrt_of_sq_le hj
  exact ⟨hmean, hsq, habs_le, hpow⟩

private lemma integral_mul_eq_mul_integral_of_indep_incr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {s t : ℝ≥0} (hst : s ≤ t)
    {Z : Ω → ℝ} (hZ_m : Measurable[ℱ s] Z) {φ : (Fin m → ℝ) → ℝ} (hφ_m : Measurable φ) :
    ∫ ω, Z ω * φ (fun k ↦ B k t ω - B k s ω) ∂P =
      (∫ ω, Z ω ∂P) * ∫ ω, φ (fun k ↦ B k t ω - B k s ω) ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Δ : Ω → Fin m → ℝ := fun ω k ↦ B k t ω - B k s ω
  have hind_σ : Indep (MeasurableSpace.comap Δ inferInstance) (ℱ s) P := (hB.2.2.2 hst).2
  have hind_fun : IndepFun Z (φ ∘ Δ) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_σ.symm ?_) ?_
    · rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ_m.comap_le
    · exact hZ_m.comap_le
  have hZ_aem : AEStronglyMeasurable Z P := (hZ_m.mono (ℱ.le s) le_rfl).aestronglyMeasurable
  have hΔ_m : Measurable Δ :=
    measurable_pi_iff.mpr fun k ↦
      (((hB.coord_isFilteredPreBrownianReal k).adapted t).mono (ℱ.le t) le_rfl).sub
        (((hB.coord_isFilteredPreBrownianReal k).adapted s).mono (ℱ.le s) le_rfl)
  exact hind_fun.integral_fun_mul_eq_mul_integral hZ_aem (hφ_m.comp hΔ_m).aestronglyMeasurable

private lemma integral_incr_mul_incr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin m) :
    ∫ ω, (B i t ω - B i s ω) * (B j t ω - B j s ω) ∂P =
      if i = j then (t : ℝ) - (s : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq]
    exact (integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 i) hst).2.1
  · simp only [hij, ↓reduceIte]
    have hind : IndepFun (fun ω ↦ B i t ω - B i s ω) (fun ω ↦ B j t ω - B j s ω) P :=
      (hB.2.2.2 hst).1.indepFun hij
    have hm (k : Fin m) : AEStronglyMeasurable (fun ω ↦ B k t ω - B k s ω) P :=
      ((((hB.coord_isFilteredPreBrownianReal k).adapted t).mono (ℱ.le t) le_rfl).sub
        (((hB.coord_isFilteredPreBrownianReal k).adapted s).mono (ℱ.le s)
          le_rfl)).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral (hm i) (hm j),
      (integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 i) hst).1, zero_mul]

/-- Convert a real interval integral on `[a, b]` (`a ≤ b` in `ℝ≥0`) to a set integral over
`Set.Ioc a b` with respect to `TauCeti.nnvolume`. -/
lemma intervalIntegral_eq_setIntegral_nnvolume {a b : ℝ≥0} (hab : a ≤ b) (φ : ℝ≥0 → ℝ) :
    ∫ r in (a : ℝ)..(b : ℝ), φ r.toNNReal = ∫ r in Set.Ioc a b, φ r ∂nnvolume := by
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hab)]
  have himg : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have h1 := himg.setIntegral_map (μ := nnvolume) (s := Set.Ioc (a : ℝ) (b : ℝ))
    (g := fun x : ℝ ↦ φ x.toNNReal)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by
    ext x; simp
  rw [TauCeti.map_coe_nnvolume, hpre, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun x (hx : x ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
      a.coe_nonneg.trans hx.1.le)] at h1
  simpa only [Real.toNNReal_coe] using h1

private lemma measurable_coleHopfHess_eval {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : ℕ}
    {ψ : Ω → (Fin m → ℝ) → ℝ} (hψ_aesm : ∀ ω, AEStronglyMeasurable (ψ ω) volume)
    {α_lo α_hi : ℝ} (hα_lo : 0 < α_lo) (hψ_bdd : ∀ ω w, α_lo ≤ ψ ω w ∧ ψ ω w ≤ α_hi)
    {u : ℝ} (hu : 0 < u) {L : ℝ} (hL : 0 ≤ L)
    (hGrad_lip : ∀ ω x y k, |coleHopfGrad m (ψ ω) u x k - coleHopfGrad m (ψ ω) u y k| ≤
      L * ∑ i : Fin m, |x i - y i|)
    (hGrad_m : ∀ x k, Measurable[m₀] (fun ω ↦ coleHopfGrad m (ψ ω) u x k))
    {X : Ω → Fin m → ℝ} (hX : Measurable[m₀] X) (i j : Fin m) :
    Measurable[m₀] (fun ω ↦ coleHopfHess m (ψ ω) u (X ω) i j) := by
  let _ : MeasurableSpace Ω := m₀
  let ej : Fin m → ℝ := fun k ↦ if k = j then 1 else 0
  let diffQ (N : ℕ) (ω : Ω) : ℝ :=
    ((N + 1 : ℕ) : ℝ) *
      (coleHopfGrad m (ψ ω) u (X ω + (((N + 1 : ℕ) : ℝ)⁻¹) • ej) i -
        coleHopfGrad m (ψ ω) u (X ω) i)
  have hG_m (Y : Ω → Fin m → ℝ) (hY : Measurable Y) :
      Measurable (fun ω ↦ coleHopfGrad m (ψ ω) u (Y ω) i) :=
    measurable_caratheodory_of_lipschitz (m₀ := m₀) hL (fun x ↦ hGrad_m x i)
      (fun ω x y ↦ hGrad_lip ω x y i) hY
  have hdiffQ_m (N : ℕ) : Measurable (diffQ N) :=
    measurable_const.mul ((hG_m _ (hX.add measurable_const)).sub (hG_m X hX))
  refine measurable_of_tendsto_metrizable hdiffQ_m (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hd := hasDerivAt_coleHopfGrad_dir (hψ_aesm ω) hα_lo (hψ_bdd ω) hu (X ω) ej 0 i
  have hsum : ∑ k : Fin m, coleHopfHess m (ψ ω) u (X ω + (0 : ℝ) • ej) i k * ej k =
      coleHopfHess m (ψ ω) u (X ω) i j := by
    simp only [zero_smul, add_zero, ej, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hsum] at hd
  have hslope := hd.tendsto_slope_zero_right
  have hinv_t : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      (.of_forall fun N ↦ show (0 : ℝ) < (((N + 1 : ℕ) : ℝ)⁻¹) from
        inv_pos.mpr (by exact_mod_cast Nat.succ_pos N))
  refine (hslope.comp hinv_t).congr fun N ↦ ?_
  dsimp only [Function.comp_def, slope_def_field, diffQ]
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_inv]

/-! ### 2. Tonelli Bound and Single Sub-Step Expectation Bound -/

private lemma integral_interval_brownian_mod_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {B Bc : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hBc_cont : ∀ k ω, Continuous (fun t ↦ Bc k t ω))
    (hBc_meas : ∀ k t, Measurable[ℱ t] (Bc k t))
    (hBc_ae : ∀ᵐ ω ∂P, ∀ k t, Bc k t ω = B k t ω)
    {s₀ s₁ : ℝ≥0} (hs₀₁ : s₀ ≤ s₁) (i : Fin m) :
    Integrable (fun ω ↦ ∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω|) P ∧
      ∫ ω, (∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω|) ∂P ≤
        ((s₁ : ℝ) - (s₀ : ℝ)) * Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ)) := by
  set h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
  have hh_nn : 0 ≤ h := sub_nonneg.mpr (by exact_mod_cast hs₀₁)
  have hgm : Measurable
      (fun ω ↦ ∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω|) :=
    measurable_intervalIntegral_of_continuousOn (m₀ := mΩ) (by exact_mod_cast hs₀₁)
      (fun ω ↦ (((hBc_cont i ω).comp continuous_real_toNNReal).sub
        continuous_const).abs.continuousOn)
      (fun r _ ↦ continuous_abs.measurable.comp
        (((hBc_meas i r.toNNReal).mono (ℱ.le _) le_rfl).sub
          ((hBc_meas i s₀).mono (ℱ.le s₀) le_rfl)))
  have hjoint : Measurable (fun p : ℝ × Ω ↦ |Bc i p.1.toNNReal p.2 - Bc i s₀ p.2|) := by
    have h1 : IsStronglyPredictable ℱ (Bc i) :=
      MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (hBc_meas i t).stronglyMeasurable) (hBc_cont i)
    have h2 : Measurable (fun p : ℝ × Ω ↦ Bc i p.1.toNNReal p.2) :=
      (h1.mono ℱ.predictable_le_prod).measurable.comp
        (continuous_real_toNNReal.measurable.prodMap measurable_id)
    exact continuous_abs.measurable.comp
      (h2.sub (((hBc_meas i s₀).mono (ℱ.le s₀) le_rfl).comp measurable_snd))
  have hlin_eq (ω : Ω) :
      ENNReal.ofReal (∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω|) =
        ∫⁻ r in Set.Ioc (s₀ : ℝ) (s₁ : ℝ),
          ENNReal.ofReal |Bc i r.toNNReal ω - Bc i s₀ ω| := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hs₀₁)]
    exact ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioc (s₀ : ℝ) (s₁ : ℝ)))
      ((((hBc_cont i ω).comp continuous_real_toNNReal).sub
        continuous_const).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (.of_forall fun _ ↦ abs_nonneg _)
  have hlint_le :
      ∫⁻ ω, ENNReal.ofReal (∫ r in (s₀ : ℝ)..(s₁ : ℝ),
          |Bc i r.toNNReal ω - Bc i s₀ ω|) ∂P ≤
        ENNReal.ofReal (h * Real.sqrt h) := by
    simp_rw [hlin_eq]
    rw [← lintegral_prod_symm (μ := volume.restrict (Set.Ioc (s₀ : ℝ) (s₁ : ℝ))) (ν := P)
        (fun p ↦ ENNReal.ofReal |Bc i p.1.toNNReal p.2 - Bc i s₀ p.2|)
        (ENNReal.measurable_ofReal.comp hjoint).aemeasurable,
      lintegral_prod (μ := volume.restrict (Set.Ioc (s₀ : ℝ) (s₁ : ℝ))) (ν := P)
        (fun p ↦ ENNReal.ofReal |Bc i p.1.toNNReal p.2 - Bc i s₀ p.2|)
        (ENNReal.measurable_ofReal.comp hjoint).aemeasurable]
    have hinner (r : ℝ) (hr : r ∈ Set.Ioc (s₀ : ℝ) (s₁ : ℝ)) :
        ∫⁻ ω, ENNReal.ofReal |Bc i r.toNNReal ω - Bc i s₀ ω| ∂P ≤
          ENNReal.ofReal (Real.sqrt h) := by
      have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (s₀.coe_nonneg.trans hr.1.le)
      have hs₀_r' : s₀ ≤ r.toNNReal := by exact_mod_cast (hr_eq.symm ▸ hr.1.le)
      have hcongr : ∀ᵐ ω ∂P,
          ENNReal.ofReal |Bc i r.toNNReal ω - Bc i s₀ ω| =
            ENNReal.ofReal |B i r.toNNReal ω - B i s₀ ω| :=
        hBc_ae.mono fun ω hω ↦ by rw [hω i r.toNNReal, hω i s₀]
      rw [lintegral_congr_ae hcongr,
        ← ofReal_integral_eq_lintegral_ofReal
          (by simpa only [pow_one] using
            ((integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 i) hs₀_r').2.2.2 1).1)
          (.of_forall fun _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ ω, |B i r.toNNReal ω - B i s₀ ω| ∂P
          ≤ Real.sqrt ((r.toNNReal : ℝ) - (s₀ : ℝ)) :=
            (integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 i) hs₀_r').2.2.1
        _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by rw [hr_eq]; exact sub_le_sub_right hr.2 _)
    calc ∫⁻ r in Set.Ioc (s₀ : ℝ) (s₁ : ℝ),
          ∫⁻ ω, ENNReal.ofReal |Bc i r.toNNReal ω - Bc i s₀ ω| ∂P
        ≤ ∫⁻ _r in Set.Ioc (s₀ : ℝ) (s₁ : ℝ), ENNReal.ofReal (Real.sqrt h) :=
          setLIntegral_mono' measurableSet_Ioc hinner
      _ = ENNReal.ofReal (Real.sqrt h) * volume (Set.Ioc (s₀ : ℝ) (s₁ : ℝ)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (h * Real.sqrt h) := by
          rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]
  have hint_i : Integrable
      (fun ω ↦ ∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω|) P := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnn (ω : Ω) : 0 ≤ ∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω| :=
      intervalIntegral.integral_nonneg (by exact_mod_cast hs₀₁) fun _ _ ↦ abs_nonneg _
    have heq :
        (fun ω ↦ ‖∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω|‖ₑ) =
        fun ω ↦ ENNReal.ofReal
          (∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω|) :=
      funext fun ω ↦ Real.eNorm_eq_ofReal (hnn ω)
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_i (.of_forall fun ω ↦
    intervalIntegral.integral_nonneg (by exact_mod_cast hs₀₁) fun _ _ ↦ abs_nonneg _)]
    at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-- Single sub-step $O(h^{3/2})$ expectation-only Itô remainder bound for a Cole–Hopf feedback
control on `[s₀, s₁] ⊆ [a, b]`. -/
theorem coleHopf_substep_expectation_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {B Bc : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hBc_cont : ∀ k ω, Continuous (fun t ↦ Bc k t ω))
    (hBc_meas : ∀ k t, Measurable[ℱ t] (Bc k t))
    (hBc_ae : ∀ᵐ ω ∂P, ∀ k t, Bc k t ω = B k t ω)
    {a b : ℝ≥0} (hab : a < b) {δ α_lo α_hi K L C₃ : ℝ}
    (hδ : 0 < δ) (hα_lo : 0 < α_lo) (hK : 0 ≤ K) (hL : 0 ≤ L) (hC₃ : 0 ≤ C₃)
    {ψ : Ω → (Fin m → ℝ) → ℝ}
    (hψ_aesm : ∀ ω, AEStronglyMeasurable (ψ ω) volume)
    (hψ_bdd : ∀ ω w, α_lo ≤ ψ ω w ∧ ψ ω w ≤ α_hi)
    (hψ_meas : ∀ u ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ x : Fin m → ℝ,
      Measurable[ℱ a] (fun ω ↦ coleHopfPotential m (ψ ω) u x) ∧
      ∀ k : Fin m, Measurable[ℱ a] (fun ω ↦ coleHopfGrad m (ψ ω) u x k))
    (hreg : ∀ ω,
      (∀ s ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ x : Fin m → ℝ, ∀ k : Fin m,
        |coleHopfGrad m (ψ ω) s x k| ≤ K) ∧
      (∀ s ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ x y : Fin m → ℝ, ∀ k : Fin m,
        |coleHopfGrad m (ψ ω) s x k - coleHopfGrad m (ψ ω) s y k| ≤
          L * (∑ i : Fin m, |x i - y i|)) ∧
      (∀ s ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ s' ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ),
        ∀ x : Fin m → ℝ, ∀ k : Fin m,
        |coleHopfGrad m (ψ ω) s' x k - coleHopfGrad m (ψ ω) s x k| ≤ L * |s' - s|) ∧
      (∀ s ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ x : Fin m → ℝ, ∀ i j : Fin m,
        |coleHopfHess m (ψ ω) s x i j| ≤ L) ∧
      (∀ s ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ x : Fin m → ℝ,
        |coleHopfTimeDeriv m (ψ ω) s x| ≤ L) ∧
      (∀ s ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ), ∀ s' ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ),
        ∀ x Δx : Fin m → ℝ,
          |coleHopfPotential m (ψ ω) s' (x + Δx) - coleHopfPotential m (ψ ω) s x -
            coleHopfTimeDeriv m (ψ ω) s x * (s' - s) -
            (∑ k : Fin m, coleHopfGrad m (ψ ω) s x k * Δx k) -
            (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
              coleHopfHess m (ψ ω) s x i j * Δx i * Δx j)| ≤
          C₃ * (|s' - s| ^ 2 + |s' - s| * (∑ k : Fin m, |Δx k|) +
            (∑ k : Fin m, |Δx k|) ^ 3)))
    {v z : ℝ≥0 → Ω → Fin m → ℝ}
    (hv_eq : ∀ s ∈ Set.Icc a b, ∀ ω k,
      v s ω k = -coleHopfGrad m (ψ ω) ((b : ℝ) - (s : ℝ) + δ)
        (fun i ↦ z s ω i + (Bc i s ω - Bc i a ω)) k)
    (hv_bdd : ∀ s ∈ Set.Icc a b, ∀ ω k, |v s ω k| ≤ K)
    (hv_cont : ∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ v s ω) (Set.Icc a b))
    (hv_meas : ∀ s ∈ Set.Icc a b, ∀ k, Measurable[ℱ s] (fun ω ↦ v s ω k))
    (hz_meas : ∀ s ∈ Set.Icc a b, Measurable[ℱ s] (fun ω ↦ z s ω))
    (hz_lip : ∀ ω, ∀ s₁ ∈ Set.Icc a b, ∀ s₀ ∈ Set.Icc a b, ∀ k,
      |z s₁ ω k - z s₀ ω k| ≤ K * |(s₁ : ℝ) - (s₀ : ℝ)|)
    (hz_int : ∀ ω, ∀ s ∈ Set.Icc a b, ∀ k,
      z s ω k = ∫ r in (a : ℝ)..(s : ℝ), v r.toNNReal ω k)
    (hV_int : ∀ s ∈ Set.Icc a b,
      Integrable (fun ω ↦ coleHopfPotential m (ψ ω) ((b : ℝ) - (s : ℝ) + δ)
        (fun i ↦ z s ω i + (Bc i s ω - Bc i a ω))) P)
    {s₀ s₁ : ℝ≥0} (has₀ : a ≤ s₀) (hs₀₁ : s₀ ≤ s₁) (hs₁b : s₁ ≤ b) :
    let h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
    let Cg3 : ℝ := ∫ w : ℝ, |w| ^ 3 ∂(gaussianReal 0 1)
    let C_err : ℝ :=
      (m : ℝ) * K * L * ((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) +
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
        K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) +
      C₃ * (((b : ℝ) - (a : ℝ) + 1) + ((m : ℝ) * K * ((b : ℝ) - (a : ℝ) + 1) + (m : ℝ)) +
        4 * ((m : ℝ) * K) ^ 3 * ((b : ℝ) - (a : ℝ) + 1) ^ 2 +
        4 * (m : ℝ) ^ 3 * Cg3)
    |∫ ω, (coleHopfPotential m (ψ ω) ((b : ℝ) - (s₁ : ℝ) + δ)
            (fun i ↦ z s₁ ω i + (Bc i s₁ ω - Bc i a ω)) -
          coleHopfPotential m (ψ ω) ((b : ℝ) - (s₀ : ℝ) + δ)
            (fun i ↦ z s₀ ω i + (Bc i s₀ ω - Bc i a ω))) ∂P +
        (1 / 2 : ℝ) * h * ∫ ω, (∑ k : Fin m, (v s₀ ω k) ^ 2) ∂P| ≤
      C_err * h * Real.sqrt h := by
  dsimp only
  set h : ℝ := (s₁ : ℝ) - (s₀ : ℝ)
  set S : ℝ := (b : ℝ) - (a : ℝ) + δ
  set Cg3 : ℝ := ∫ w : ℝ, |w| ^ 3 ∂(gaussianReal 0 1)
  have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hh_nn : 0 ≤ h := sub_nonneg.mpr (by exact_mod_cast hs₀₁)
  have hh_le_ba : h ≤ (b : ℝ) - (a : ℝ) :=
    sub_le_sub (by exact_mod_cast hs₁b) (by exact_mod_cast has₀)
  have hs₀_I : s₀ ∈ Set.Icc a b := ⟨has₀, hs₀₁.trans hs₁b⟩
  have hs₁_I : s₁ ∈ Set.Icc a b := ⟨has₀.trans hs₀₁, hs₁b⟩
  have hs₀_r : (s₀ : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
    ⟨by exact_mod_cast hs₀_I.1, by exact_mod_cast hs₀_I.2⟩
  have hs₁_r : (s₁ : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
    ⟨by exact_mod_cast hs₁_I.1, by exact_mod_cast hs₁_I.2⟩
  let uTime (r : ℝ) : ℝ := (b : ℝ) - r + δ
  have huTime_mem (r : ℝ) (hr : r ∈ Set.Icc (a : ℝ) (b : ℝ)) : uTime r ∈ Set.Icc δ S := by
    dsimp only [uTime, S]; constructor <;> linarith [hr.1, hr.2]
  set u₀ : ℝ := uTime (s₀ : ℝ)
  set u₁ : ℝ := uTime (s₁ : ℝ)
  have hu₀ : u₀ ∈ Set.Icc δ S := huTime_mem (s₀ : ℝ) hs₀_r
  have hu₁ : u₁ ∈ Set.Icc δ S := huTime_mem (s₁ : ℝ) hs₁_r
  have hu_diff : u₁ - u₀ = -h := by dsimp only [u₁, u₀, uTime, h]; ring
  let X (s : ℝ≥0) (ω : Ω) (i : Fin m) : ℝ := z s ω i + (Bc i s ω - Bc i a ω)
  have hX_meas (s : ℝ≥0) (hs : s ∈ Set.Icc a b) : Measurable[ℱ s] (fun ω ↦ X s ω) := by
    let _ : MeasurableSpace Ω := ℱ s
    exact measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp (hz_meas s hs)).add
        ((hBc_meas i s).sub ((hBc_meas i a).mono (ℱ.mono hs.1) le_rfl))
  let ΔB (ω : Ω) (k : Fin m) : ℝ := B k s₁ ω - B k s₀ ω
  let Δz (ω : Ω) (k : Fin m) : ℝ := z s₁ ω k - z s₀ ω k
  let ΔX (ω : Ω) (k : Fin m) : ℝ := Δz ω k + ΔB ω k
  have hX_eq_ae : ∀ᵐ ω ∂P, X s₁ ω = X s₀ ω + ΔX ω := by
    filter_upwards [hBc_ae] with ω hω
    ext k
    simp only [Pi.add_apply, X, ΔX, Δz, ΔB, hω]
    ring
  let G0 (ω : Ω) (k : Fin m) : ℝ := coleHopfGrad m (ψ ω) u₀ (X s₀ ω) k
  let H0 (ω : Ω) (i j : Fin m) : ℝ := coleHopfHess m (ψ ω) u₀ (X s₀ ω) i j
  let T0 (ω : Ω) : ℝ := coleHopfTimeDeriv m (ψ ω) u₀ (X s₀ ω)
  have hv_eq_negG (ω : Ω) (k : Fin m) : v s₀ ω k = -G0 ω k := hv_eq s₀ hs₀_I ω k
  have hG0_m (k : Fin m) : Measurable[ℱ s₀] (fun ω ↦ G0 ω k) := by
    have heq : (fun ω ↦ G0 ω k) = fun ω ↦ -(v s₀ ω k) := by
      ext ω; rw [hv_eq_negG ω k, neg_neg]
    rw [heq]
    exact (hv_meas s₀ hs₀_I k).neg
  have hH0_m (i j : Fin m) : Measurable[ℱ s₀] (fun ω ↦ H0 ω i j) :=
    measurable_coleHopfHess_eval (m₀ := ℱ s₀) hψ_aesm hα_lo hψ_bdd
      (lt_of_lt_of_le hδ hu₀.1) hL (fun ω x y k ↦ (hreg ω).2.1 u₀ hu₀ x y k)
      (fun x k ↦ ((hψ_meas u₀ hu₀ x).2 k).mono (ℱ.mono has₀) le_rfl)
      (hX_meas s₀ hs₀_I) i j
  have hT0_eq (ω : Ω) :
      T0 ω = (1 / 2 : ℝ) * (∑ k : Fin m, H0 ω k k) -
        (1 / 2 : ℝ) * (∑ k : Fin m, (G0 ω k) ^ 2) :=
    coleHopf_hjb_pde (hψ_aesm ω) hα_lo (hψ_bdd ω) (lt_of_lt_of_le hδ hu₀.1) (X s₀ ω)
  have hT0_m : Measurable[ℱ s₀] T0 := by
    have heq : T0 = fun ω ↦ (1 / 2 : ℝ) * (∑ k : Fin m, H0 ω k k) -
        (1 / 2 : ℝ) * (∑ k : Fin m, (G0 ω k) ^ 2) := funext hT0_eq
    rw [heq]
    exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ hH0_m k k)).sub
      (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ (hG0_m k).pow_const 2))
  have hG0_bd (ω : Ω) (k : Fin m) : |G0 ω k| ≤ K := (hreg ω).1 u₀ hu₀ (X s₀ ω) k
  have hH0_bd (ω : Ω) (i j : Fin m) : |H0 ω i j| ≤ L := (hreg ω).2.2.2.1 u₀ hu₀ (X s₀ ω) i j
  have hT0_bd (ω : Ω) : |T0 ω| ≤ L := (hreg ω).2.2.2.2.1 u₀ hu₀ (X s₀ ω)
  have hΔz_bd (ω : Ω) (k : Fin m) : |Δz ω k| ≤ K * h := by
    have hlip := hz_lip ω s₁ hs₁_I s₀ hs₀_I k
    rwa [abs_of_nonneg hh_nn] at hlip
  have hΔz_m (k : Fin m) : Measurable (fun ω ↦ Δz ω k) :=
    ((measurable_pi_apply k).comp ((hz_meas s₁ hs₁_I).mono (ℱ.le s₁) le_rfl)).sub
      ((measurable_pi_apply k).comp ((hz_meas s₀ hs₀_I).mono (ℱ.le s₀) le_rfl))
  have hΔB_m (k : Fin m) : Measurable (fun ω ↦ ΔB ω k) :=
    (((hB.coord_isFilteredPreBrownianReal k).adapted s₁).mono (ℱ.le s₁) le_rfl).sub
      (((hB.coord_isFilteredPreBrownianReal k).adapted s₀).mono (ℱ.le s₀) le_rfl)
  have hΔB_int_pow (k : Fin m) (p : ℕ) : Integrable (fun ω ↦ |ΔB ω k| ^ p) P :=
    ((integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 k) hs₀₁).2.2.2 p).1
  have hΔB_abs_le (k : Fin m) : ∫ ω, |ΔB ω k| ∂P ≤ Real.sqrt h :=
    (integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 k) hs₀₁).2.2.1
  have hΔB_cube (k : Fin m) : ∫ ω, |ΔB ω k| ^ 3 ∂P = (Real.sqrt h) ^ 3 * Cg3 :=
    ((integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 k) hs₀₁).2.2.2 3).2
  have hsqrt_le : h ≤ ((b : ℝ) - (a : ℝ) + 1) * Real.sqrt h := by
    have h1 : Real.sqrt h ≤ (b : ℝ) - (a : ℝ) + 1 := by
      calc Real.sqrt h ≤ Real.sqrt ((b : ℝ) - (a : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ (b : ℝ) - (a : ℝ) + 1 := by
            have hge1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by linarith
            nlinarith [Real.sq_sqrt (show 0 ≤ (b : ℝ) - (a : ℝ) + 1 by linarith),
              Real.sqrt_nonneg ((b : ℝ) - (a : ℝ) + 1)]
    calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh_nn).symm
      _ ≤ ((b : ℝ) - (a : ℝ) + 1) * Real.sqrt h :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg h)
  have hh2_le : h ^ 2 ≤ ((b : ℝ) - (a : ℝ) + 1) * h * Real.sqrt h := by
    rw [sq]
    calc h * h ≤ h * (((b : ℝ) - (a : ℝ) + 1) * Real.sqrt h) :=
          mul_le_mul_of_nonneg_left hsqrt_le hh_nn
      _ = ((b : ℝ) - (a : ℝ) + 1) * h * Real.sqrt h := by ring
  have hdiff_int (k : Fin m) : Integrable (fun ω ↦ |Δz ω k - h * v s₀ ω k|) P :=
    Integrable.of_bound
      (continuous_abs.measurable.comp ((hΔz_m k).sub (measurable_const.mul
        ((hv_meas s₀ hs₀_I k).mono (ℱ.le s₀) le_rfl)))).aestronglyMeasurable
      (2 * K * h)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        calc |Δz ω k - h * v s₀ ω k| ≤ |Δz ω k| + |h * v s₀ ω k| := abs_sub _ _
          _ ≤ K * h + h * K := add_le_add (hΔz_bd ω k) (by
              rw [abs_mul, abs_of_nonneg hh_nn]
              exact mul_le_mul_of_nonneg_left (hv_bdd s₀ hs₀_I ω k) hh_nn)
          _ = 2 * K * h := by ring)
  -- 1. Key drift-error bound.
  have hdrift_err (k : Fin m) :
      ∫ ω, |Δz ω k - h * v s₀ ω k| ∂P ≤
        L * ((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) * h * Real.sqrt h := by
    have hpt (ω : Ω) : |Δz ω k - h * v s₀ ω k| ≤
        L * (h ^ 2 + (m : ℝ) * K * h ^ 2 +
          ∫ r in (s₀ : ℝ)..(s₁ : ℝ), (∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|)) := by
      have hc_v : ContinuousOn (fun r : ℝ ↦ v r.toNNReal ω k) (Set.Icc (a : ℝ) (b : ℝ)) :=
        (continuousOn_pi.mp (hv_cont ω) k).comp continuous_real_toNNReal.continuousOn
          fun r (hr : r ∈ Set.Icc (a : ℝ) (b : ℝ)) ↦ by
            have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (a.coe_nonneg.trans hr.1)
            exact ⟨by exact_mod_cast (hr_eq.symm ▸ hr.1),
              by exact_mod_cast (hr_eq.symm ▸ hr.2)⟩
      have h1 : Δz ω k = ∫ r in (s₀ : ℝ)..(s₁ : ℝ), v r.toNNReal ω k := by
        dsimp only [Δz]
        rw [hz_int ω s₁ hs₁_I k, hz_int ω s₀ hs₀_I k, sub_eq_add_neg,
          ← intervalIntegral.integral_symm (a : ℝ) (s₀ : ℝ), add_comm,
          intervalIntegral.integral_add_adjacent_intervals
            (hc_v.mono (Set.uIcc_subset_Icc hs₀_r ⟨le_rfl, hab_r.le⟩)).intervalIntegrable
            (hc_v.mono (Set.uIcc_subset_Icc ⟨le_rfl, hab_r.le⟩ hs₁_r)).intervalIntegrable]
      have hconst : h * v s₀ ω k = ∫ _r in (s₀ : ℝ)..(s₁ : ℝ), v s₀ ω k := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1, hconst, ← intervalIntegral.integral_sub
        (hc_v.mono (Set.uIcc_subset_Icc hs₀_r hs₁_r)).intervalIntegrable intervalIntegrable_const]
      have hc_dom : Continuous (fun r : ℝ ↦ L * (h + (m : ℝ) * K * h +
          ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|)) :=
        continuous_const.mul (continuous_const.add
          (continuous_finsetSum Finset.univ fun i _ ↦
            (((hBc_cont i ω).comp continuous_real_toNNReal).sub continuous_const).abs))
      have hle := intervalIntegral.norm_integral_le_of_norm_le (by exact_mod_cast hs₀₁)
        (f := fun r : ℝ ↦ v r.toNNReal ω k - v s₀ ω k)
        (g := fun r : ℝ ↦ L * (h + (m : ℝ) * K * h +
          ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|))
        (.of_forall fun r hr ↦ by
          have hr_I : r ∈ Set.Icc (a : ℝ) (b : ℝ) :=
            ⟨hs₀_r.1.trans hr.1.le, hr.2.trans hs₁_r.2⟩
          have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (a.coe_nonneg.trans hr_I.1)
          have hr_nn : r.toNNReal ∈ Set.Icc a b :=
            ⟨by exact_mod_cast (hr_eq.symm ▸ hr_I.1), by exact_mod_cast (hr_eq.symm ▸ hr_I.2)⟩
          rw [Real.norm_eq_abs, hv_eq r.toNNReal hr_nn ω k, hv_eq s₀ hs₀_I ω k, hr_eq]
          have hneg : -coleHopfGrad m (ψ ω) (uTime r) (X r.toNNReal ω) k -
              -coleHopfGrad m (ψ ω) u₀ (X s₀ ω) k =
              -(coleHopfGrad m (ψ ω) (uTime r) (X r.toNNReal ω) k -
                coleHopfGrad m (ψ ω) u₀ (X s₀ ω) k) := by ring
          rw [show (b : ℝ) - r + δ = uTime r from rfl,
            show (b : ℝ) - (s₀ : ℝ) + δ = u₀ from rfl, hneg, abs_neg]
          calc |coleHopfGrad m (ψ ω) (uTime r) (X r.toNNReal ω) k -
                  coleHopfGrad m (ψ ω) u₀ (X s₀ ω) k|
              ≤ |coleHopfGrad m (ψ ω) (uTime r) (X r.toNNReal ω) k -
                  coleHopfGrad m (ψ ω) (uTime r) (X s₀ ω) k| +
                |coleHopfGrad m (ψ ω) (uTime r) (X s₀ ω) k -
                  coleHopfGrad m (ψ ω) u₀ (X s₀ ω) k| := abs_sub_le _ _ _
            _ ≤ L * (∑ i : Fin m, |X r.toNNReal ω i - X s₀ ω i|) +
                  L * |uTime r - u₀| :=
                add_le_add
                  ((hreg ω).2.1 (uTime r) (huTime_mem r hr_I) (X r.toNNReal ω) (X s₀ ω) k)
                  ((hreg ω).2.2.1 u₀ hu₀ (uTime r) (huTime_mem r hr_I) (X s₀ ω) k)
            _ ≤ L * (∑ i : Fin m, (K * h + |Bc i r.toNNReal ω - Bc i s₀ ω|)) + L * h := by
                refine add_le_add
                  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hL)
                  (mul_le_mul_of_nonneg_left ?_ hL)
                · have hz_diff : |z r.toNNReal ω i - z s₀ ω i| ≤ K * h := by
                    have hl := hz_lip ω r.toNNReal hr_nn s₀ hs₀_I i
                    rw [hr_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)] at hl
                    exact hl.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 _) hK)
                  calc |X r.toNNReal ω i - X s₀ ω i|
                      = |(z r.toNNReal ω i - z s₀ ω i) +
                          (Bc i r.toNNReal ω - Bc i s₀ ω)| := by dsimp only [X]; ring_nf
                    _ ≤ |z r.toNNReal ω i - z s₀ ω i| + |Bc i r.toNNReal ω - Bc i s₀ ω| :=
                        abs_add_le _ _
                    _ ≤ K * h + |Bc i r.toNNReal ω - Bc i s₀ ω| :=
                        add_le_add hz_diff le_rfl
                · dsimp only [uTime, u₀]
                  rw [show (b : ℝ) - r + δ - ((b : ℝ) - (s₀ : ℝ) + δ) = -(r - (s₀ : ℝ)) by ring,
                    abs_neg, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
                  exact sub_le_sub_right hr.2 _
            _ = L * (h + (m : ℝ) * K * h +
                  ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]; ring)
        (hc_dom.intervalIntegrable (μ := volume) (s₀ : ℝ) (s₁ : ℝ))
      have hint_Bsum : IntervalIntegrable
          (fun r : ℝ ↦ ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|) volume (s₀ : ℝ) (s₁ : ℝ) :=
        (continuous_finsetSum Finset.univ fun i _ ↦
          (((hBc_cont i ω).comp continuous_real_toNNReal).sub
            continuous_const).abs).intervalIntegrable _ _
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hint_Bsum,
        intervalIntegral.integral_const, smul_eq_mul] at hle
      exact hle.trans_eq (by ring)
    have hton (i : Fin m) :=
      integral_interval_brownian_mod_bound hB hBc_cont hBc_meas hBc_ae hs₀₁ i
    have hsum_eq (ω : Ω) :
        (∫ r in (s₀ : ℝ)..(s₁ : ℝ), ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|) =
          ∑ i : Fin m, ∫ r in (s₀ : ℝ)..(s₁ : ℝ), |Bc i r.toNNReal ω - Bc i s₀ ω| :=
      intervalIntegral.integral_finsetSum fun i _ ↦
        (((hBc_cont i ω).comp continuous_real_toNNReal).sub
          continuous_const).abs.intervalIntegrable _ _
    have hsum_int : Integrable (fun ω ↦
        ∫ r in (s₀ : ℝ)..(s₁ : ℝ), ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|) P := by
      simp_rw [hsum_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hton i).1
    have hsum_le :
        ∫ ω, (∫ r in (s₀ : ℝ)..(s₁ : ℝ),
            ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|) ∂P ≤
          (m : ℝ) * (h * Real.sqrt h) := by
      simp_rw [hsum_eq]
      rw [integral_finsetSum Finset.univ fun i _ ↦ (hton i).1]
      calc ∑ i : Fin m, ∫ ω, (∫ r in (s₀ : ℝ)..(s₁ : ℝ),
              |Bc i r.toNNReal ω - Bc i s₀ ω|) ∂P
          ≤ ∑ _i : Fin m, (h * Real.sqrt h) := Finset.sum_le_sum fun i _ ↦ (hton i).2
        _ = (m : ℝ) * (h * Real.sqrt h) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hba1_ge1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by linarith
    calc ∫ ω, |Δz ω k - h * v s₀ ω k| ∂P
        ≤ ∫ ω, L * (h ^ 2 + (m : ℝ) * K * h ^ 2 +
            ∫ r in (s₀ : ℝ)..(s₁ : ℝ), ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|) ∂P :=
          integral_mono (hdiff_int k) ((integrable_const _).add hsum_int |>.const_mul L) hpt
      _ = L * (h ^ 2 + (m : ℝ) * K * h ^ 2 +
            ∫ ω, (∫ r in (s₀ : ℝ)..(s₁ : ℝ),
              ∑ i : Fin m, |Bc i r.toNNReal ω - Bc i s₀ ω|) ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) hsum_int, integral_const,
            probReal_univ, one_smul]
      _ ≤ L * (h ^ 2 + (m : ℝ) * K * h ^ 2 + (m : ℝ) * (h * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_le) hL
      _ ≤ L * (((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) * (h * Real.sqrt h)) := by
          refine mul_le_mul_of_nonneg_left ?_ hL
          have hm_le : (m : ℝ) * (h * Real.sqrt h) ≤
              ((b : ℝ) - (a : ℝ) + 1) * (m : ℝ) * (h * Real.sqrt h) := by
            calc (m : ℝ) * (h * Real.sqrt h) = 1 * (m : ℝ) * (h * Real.sqrt h) := by ring
              _ ≤ ((b : ℝ) - (a : ℝ) + 1) * (m : ℝ) * (h * Real.sqrt h) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hba1_ge1 (Nat.cast_nonneg m)) (by positivity)
          nlinarith [hh2_le, hm_le, show 0 ≤ (m : ℝ) * K by positivity]
      _ = L * ((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) * h * Real.sqrt h := by ring
  -- 2. Apply `coleHopf_uniform_regularity`'s 2nd-order space-time Taylor bound.
  let Main (ω : Ω) : ℝ :=
    -h * T0 ω + (∑ k : Fin m, G0 ω k * ΔX ω k) +
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, H0 ω i j * ΔX ω i * ΔX ω j)
  let Rem (ω : Ω) : ℝ :=
    coleHopfPotential m (ψ ω) u₁ (X s₁ ω) - coleHopfPotential m (ψ ω) u₀ (X s₀ ω) - Main ω
  have hRem_ae : ∀ᵐ ω ∂P,
      |Rem ω| ≤ C₃ * (h ^ 2 + h * (∑ k : Fin m, |ΔX ω k|) + (∑ k : Fin m, |ΔX ω k|) ^ 3) := by
    filter_upwards [hX_eq_ae] with ω hXeq
    have hregω := (hreg ω).2.2.2.2.2 u₀ hu₀ u₁ hu₁ (X s₀ ω) (ΔX ω)
    rw [← hXeq, hu_diff, abs_neg, abs_of_nonneg hh_nn] at hregω
    have hsub : Rem ω =
        coleHopfPotential m (ψ ω) u₁ (X s₁ ω) - coleHopfPotential m (ψ ω) u₀ (X s₀ ω) -
          coleHopfTimeDeriv m (ψ ω) u₀ (X s₀ ω) * -h -
          (∑ k : Fin m, coleHopfGrad m (ψ ω) u₀ (X s₀ ω) k * ΔX ω k) -
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
            coleHopfHess m (ψ ω) u₀ (X s₀ ω) i j * ΔX ω i * ΔX ω j) := by
      dsimp only [Rem, Main, T0, G0, H0]; ring
    rw [hsub]
    exact hregω
  have hT0_int : Integrable (fun ω ↦ -h * T0 ω) P :=
    Integrable.of_bound ((hT0_m.mono (ℱ.le s₀) le_rfl).const_mul (-h)).aestronglyMeasurable
      (h * L) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hh_nn]
        exact mul_le_mul_of_nonneg_left (hT0_bd ω) hh_nn)
  have hΔX_int_pow (k : Fin m) (p : ℕ) : Integrable (fun ω ↦ |ΔX ω k| ^ p) P := by
    have hmeas : Measurable (fun ω ↦ |ΔX ω k| ^ p) :=
      (continuous_abs.measurable.comp ((hΔz_m k).add (hΔB_m k))).pow_const p
    have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ p * ((K * h) ^ p + |ΔB ω k| ^ p)) P :=
      ((integrable_const _).add (hΔB_int_pow k p)).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    have h1 : |ΔX ω k| ≤ K * h + |ΔB ω k| :=
      (abs_add_le (Δz ω k) (ΔB ω k)).trans (add_le_add (hΔz_bd ω k) le_rfl)
    have h2 : |ΔX ω k| ^ p ≤ (2 * max (K * h) |ΔB ω k|) ^ p :=
      pow_le_pow_left₀ (abs_nonneg _) (h1.trans (by
        linarith [le_max_left (K * h) |ΔB ω k|, le_max_right (K * h) |ΔB ω k|])) p
    rw [mul_pow] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases max_cases (K * h) |ΔB ω k| with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; linarith [pow_nonneg (abs_nonneg (ΔB ω k)) p]
    · rw [hm]; linarith [pow_nonneg (mul_nonneg hK hh_nn) p]
  have hGΔX_int (k : Fin m) : Integrable (fun ω ↦ G0 ω k * ΔX ω k) P := by
    refine ((hΔX_int_pow k 1).const_mul K).mono'
      (((hG0_m k).mono (ℱ.le s₀) le_rfl).mul ((hΔz_m k).add (hΔB_m k))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    exact mul_le_mul_of_nonneg_right (hG0_bd ω k) (abs_nonneg _)
  have hHΔX_int (i j : Fin m) : Integrable (fun ω ↦ H0 ω i j * ΔX ω i * ΔX ω j) P := by
    have hdom : Integrable (fun ω ↦ L * (|ΔX ω i| ^ 2 + |ΔX ω j| ^ 2)) P :=
      ((hΔX_int_pow i 2).add (hΔX_int_pow j 2)).const_mul L
    refine hdom.mono'
      ((((hH0_m i j).mono (ℱ.le s₀) le_rfl).mul ((hΔz_m i).add (hΔB_m i))).mul
        ((hΔz_m j).add (hΔB_m j))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |H0 ω i j| * |ΔX ω i| * |ΔX ω j|
        ≤ L * (|ΔX ω i| * |ΔX ω j|) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hH0_bd ω i j) (by positivity)
      _ ≤ L * (|ΔX ω i| ^ 2 + |ΔX ω j| ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|ΔX ω i| - |ΔX ω j|)]) hL
  have hGsum_int : Integrable (fun ω ↦ ∑ k : Fin m, G0 ω k * ΔX ω k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hGΔX_int k
  have hHsum_int :
      Integrable (fun ω ↦ (1 / 2 : ℝ) *
        ∑ i : Fin m, ∑ j : Fin m, H0 ω i j * ΔX ω i * ΔX ω j) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hHΔX_int i j).const_mul (1 / 2 : ℝ)
  have hTG_int : Integrable (fun ω ↦ -h * T0 ω + ∑ k : Fin m, G0 ω k * ΔX ω k) P :=
    hT0_int.add hGsum_int
  have hMain_int : Integrable Main P := hTG_int.add hHsum_int
  have hRem_int : Integrable Rem P := ((hV_int s₁ hs₁_I).sub (hV_int s₀ hs₀_I)).sub hMain_int
  have hGsq_int (k : Fin m) : Integrable (fun ω ↦ (G0 ω k) ^ 2) P :=
    Integrable.of_bound (((hG0_m k).mono (ℱ.le s₀) le_rfl).pow_const 2).aestronglyMeasurable
      (K ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hG0_bd ω k) 2)
  -- 3. Evaluate `∫ Main` against HJB main term.
  have hG_split (k : Fin m) :
      |∫ ω, G0 ω k * ΔX ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P| ≤
        K * L * ((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) * h * Real.sqrt h := by
    have hGΔB_int : Integrable (fun ω ↦ G0 ω k * ΔB ω k) P :=
      ((hΔB_int_pow k 1).const_mul K).mono'
        (((hG0_m k).mono (ℱ.le s₀) le_rfl).mul (hΔB_m k)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, pow_one]
          exact mul_le_mul_of_nonneg_right (hG0_bd ω k) (abs_nonneg _))
    have hGΔz_int : Integrable (fun ω ↦ G0 ω k * Δz ω k) P :=
      Integrable.of_bound
        (((hG0_m k).mono (ℱ.le s₀) le_rfl).mul (hΔz_m k)).aestronglyMeasurable (K * (K * h))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hG0_bd ω k) (hΔz_bd ω k) (abs_nonneg _) hK)
    have hGΔB_zero : ∫ ω, G0 ω k * ΔB ω k ∂P = 0 := by
      have h1 := integral_mul_eq_mul_integral_of_indep_incr hB hs₀₁ (hG0_m k)
        (measurable_pi_apply k)
      simpa only [ΔB, (integral_sub_and_sq_of_isPreBrownianReal (hB.2.1 k) hs₀₁).1,
        mul_zero] using h1
    have hadd : ∫ ω, G0 ω k * ΔX ω k ∂P = ∫ ω, G0 ω k * Δz ω k ∂P := by
      have heq : (fun ω ↦ G0 ω k * ΔX ω k) =
          fun ω ↦ G0 ω k * Δz ω k + G0 ω k * ΔB ω k := by
        ext ω; dsimp only [ΔX]; ring
      rw [heq, integral_add hGΔz_int hGΔB_int, hGΔB_zero, add_zero]
    have hcomb : ∫ ω, G0 ω k * Δz ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P =
        ∫ ω, G0 ω k * (Δz ω k - h * v s₀ ω k) ∂P := by
      rw [← integral_const_mul, ← integral_add hGΔz_int ((hGsq_int k).const_mul h)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      have hvg := hv_eq_negG ω k
      rw [hvg]; ring
    rw [hadd, hcomb]
    have hint_prod : Integrable (fun ω ↦ G0 ω k * (Δz ω k - h * v s₀ ω k)) P :=
      (hGΔz_int.add ((hGsq_int k).const_mul h)).congr (.of_forall fun ω ↦ by
        change G0 ω k * Δz ω k + h * (G0 ω k) ^ 2 = G0 ω k * (Δz ω k - h * v s₀ ω k)
        have hvg := hv_eq_negG ω k; rw [hvg]; ring)
    calc |∫ ω, G0 ω k * (Δz ω k - h * v s₀ ω k) ∂P|
        ≤ ∫ ω, |G0 ω k * (Δz ω k - h * v s₀ ω k)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, K * |Δz ω k - h * v s₀ ω k| ∂P := by
          refine integral_mono hint_prod.abs ((hdiff_int k).const_mul K) fun ω ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hG0_bd ω k) (abs_nonneg _)
      _ = K * ∫ ω, |Δz ω k - h * v s₀ ω k| ∂P := integral_const_mul _ _
      _ ≤ K * (L * ((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) * h * Real.sqrt h) :=
          mul_le_mul_of_nonneg_left (hdrift_err k) hK
      _ = _ := by ring
  have hH_split (i j : Fin m) :
      |∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
          (if i = j then h * ∫ ω, H0 ω i i ∂P else 0)| ≤
        L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
          K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) * h * Real.sqrt h := by
    have hHBB_int : Integrable (fun ω ↦ H0 ω i j * (ΔB ω i * ΔB ω j)) P := by
      have hdom : Integrable (fun ω ↦ L * (|ΔB ω i| ^ 2 + |ΔB ω j| ^ 2)) P :=
        ((hΔB_int_pow i 2).add (hΔB_int_pow j 2)).const_mul L
      refine hdom.mono'
        (((hH0_m i j).mono (ℱ.le s₀) le_rfl).mul
          ((hΔB_m i).mul (hΔB_m j))).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hH0_bd ω i j) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|ΔB ω i| - |ΔB ω j|)]) hL)
    have hHBB_eq : ∫ ω, H0 ω i j * (ΔB ω i * ΔB ω j) ∂P =
        if i = j then h * ∫ ω, H0 ω i i ∂P else 0 := by
      have h1 := integral_mul_eq_mul_integral_of_indep_incr hB hs₀₁ (hH0_m i j)
        ((measurable_pi_apply i).mul (measurable_pi_apply j))
      simp only [Pi.mul_apply] at h1
      have h2 := integral_incr_mul_incr hB hs₀₁ i j
      change ∫ ω, H0 ω i j * ((B i s₁ ω - B i s₀ ω) * (B j s₁ ω - B j s₀ ω)) ∂P = _
      rw [h1, h2]
      by_cases hij : i = j
      · subst hij; simp [h, mul_comm]
      · simp [hij]
    have hcross1_int : Integrable (fun ω ↦ H0 ω i j * (Δz ω i * ΔB ω j)) P :=
      ((hΔB_int_pow j 1).const_mul (L * (K * h))).mono'
        (((hH0_m i j).mono (ℱ.le s₀) le_rfl).mul
          ((hΔz_m i).mul (hΔB_m j))).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one, mul_assoc L]
          exact mul_le_mul (hH0_bd ω i j)
            (mul_le_mul_of_nonneg_right (hΔz_bd ω i) (abs_nonneg _)) (by positivity) hL)
    have hcross2_int : Integrable (fun ω ↦ H0 ω i j * (ΔB ω i * Δz ω j)) P :=
      ((hΔB_int_pow i 1).const_mul (L * (K * h))).mono'
        (((hH0_m i j).mono (ℱ.le s₀) le_rfl).mul
          ((hΔB_m i).mul (hΔz_m j))).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one,
            mul_comm |ΔB ω i| |Δz ω j|, mul_assoc L]
          exact mul_le_mul (hH0_bd ω i j)
            (mul_le_mul_of_nonneg_right (hΔz_bd ω j) (abs_nonneg _)) (by positivity) hL)
    have hzz_int : Integrable (fun ω ↦ H0 ω i j * (Δz ω i * Δz ω j)) P :=
      Integrable.of_bound
        (((hH0_m i j).mono (ℱ.le s₀) le_rfl).mul
          ((hΔz_m i).mul (hΔz_m j))).aestronglyMeasurable
        (L * (K * h) * (K * h))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc L]
          exact mul_le_mul (hH0_bd ω i j)
            (mul_le_mul (hΔz_bd ω i) (hΔz_bd ω j) (abs_nonneg _) (by positivity))
            (by positivity) hL)
    have hc12_int : Integrable
        (fun ω ↦ H0 ω i j * (Δz ω i * ΔB ω j) + H0 ω i j * (ΔB ω i * Δz ω j)) P :=
      hcross1_int.add hcross2_int
    have htail_int : Integrable
        (fun ω ↦ H0 ω i j * (Δz ω i * ΔB ω j) + H0 ω i j * (ΔB ω i * Δz ω j) +
          H0 ω i j * (Δz ω i * Δz ω j)) P :=
      hc12_int.add hzz_int
    have hexp : (fun ω ↦ H0 ω i j * ΔX ω i * ΔX ω j) =
        fun ω ↦ H0 ω i j * (ΔB ω i * ΔB ω j) +
          (H0 ω i j * (Δz ω i * ΔB ω j) + H0 ω i j * (ΔB ω i * Δz ω j) +
            H0 ω i j * (Δz ω i * Δz ω j)) := by
      ext ω; dsimp only [ΔX]; ring
    rw [hexp, integral_add hHBB_int htail_int, hHBB_eq, add_sub_cancel_left]
    have h1 : |∫ ω, H0 ω i j * (Δz ω i * ΔB ω j) ∂P| ≤ L * K * h * Real.sqrt h := by
      calc |∫ ω, H0 ω i j * (Δz ω i * ΔB ω j) ∂P|
          ≤ ∫ ω, |H0 ω i j * (Δz ω i * ΔB ω j)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, L * (K * h) * |ΔB ω j| ∂P := by
            refine integral_mono hcross1_int.abs
              (((hΔB_int_pow j 1).congr (.of_forall fun _ ↦ pow_one _)).const_mul _) fun ω ↦ ?_
            rw [abs_mul, abs_mul, mul_assoc L]
            exact mul_le_mul (hH0_bd ω i j)
              (mul_le_mul_of_nonneg_right (hΔz_bd ω i) (abs_nonneg _)) (by positivity) hL
        _ = L * (K * h) * ∫ ω, |ΔB ω j| ∂P := integral_const_mul _ _
        _ ≤ L * (K * h) * Real.sqrt h :=
            mul_le_mul_of_nonneg_left (hΔB_abs_le j) (by positivity)
        _ = L * K * h * Real.sqrt h := by ring
    have h2 : |∫ ω, H0 ω i j * (ΔB ω i * Δz ω j) ∂P| ≤ L * K * h * Real.sqrt h := by
      calc |∫ ω, H0 ω i j * (ΔB ω i * Δz ω j) ∂P|
          ≤ ∫ ω, |H0 ω i j * (ΔB ω i * Δz ω j)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, L * (K * h) * |ΔB ω i| ∂P := by
            refine integral_mono hcross2_int.abs
              (((hΔB_int_pow i 1).congr (.of_forall fun _ ↦ pow_one _)).const_mul _) fun ω ↦ ?_
            rw [abs_mul, abs_mul, mul_comm |ΔB ω i| |Δz ω j|, mul_assoc L]
            exact mul_le_mul (hH0_bd ω i j)
              (mul_le_mul_of_nonneg_right (hΔz_bd ω j) (abs_nonneg _)) (by positivity) hL
        _ = L * (K * h) * ∫ ω, |ΔB ω i| ∂P := integral_const_mul _ _
        _ ≤ L * (K * h) * Real.sqrt h :=
            mul_le_mul_of_nonneg_left (hΔB_abs_le i) (by positivity)
        _ = L * K * h * Real.sqrt h := by ring
    have h3 : |∫ ω, H0 ω i j * (Δz ω i * Δz ω j) ∂P| ≤ L * K ^ 2 * h ^ 2 := by
      calc |∫ ω, H0 ω i j * (Δz ω i * Δz ω j) ∂P|
          ≤ ∫ ω, |H0 ω i j * (Δz ω i * Δz ω j)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, L * K ^ 2 * h ^ 2 ∂P := by
            refine integral_mono hzz_int.abs (integrable_const _) fun ω ↦ ?_
            rw [abs_mul, abs_mul]
            calc |H0 ω i j| * (|Δz ω i| * |Δz ω j|)
                ≤ L * ((K * h) * (K * h)) :=
                  mul_le_mul (hH0_bd ω i j)
                    (mul_le_mul (hΔz_bd ω i) (hΔz_bd ω j) (abs_nonneg _) (by positivity))
                    (by positivity) hL
              _ = L * K ^ 2 * h ^ 2 := by ring
        _ = L * K ^ 2 * h ^ 2 := by simp
    rw [integral_add hc12_int hzz_int, integral_add hcross1_int hcross2_int]
    have htri : |((∫ ω, H0 ω i j * (Δz ω i * ΔB ω j) ∂P) +
          ∫ ω, H0 ω i j * (ΔB ω i * Δz ω j) ∂P) +
          ∫ ω, H0 ω i j * (Δz ω i * Δz ω j) ∂P| ≤
        L * K * h * Real.sqrt h + L * K * h * Real.sqrt h + L * K ^ 2 * h ^ 2 := by
      calc _ ≤ |(∫ ω, H0 ω i j * (Δz ω i * ΔB ω j) ∂P) +
            ∫ ω, H0 ω i j * (ΔB ω i * Δz ω j) ∂P| +
            |∫ ω, H0 ω i j * (Δz ω i * Δz ω j) ∂P| := abs_add_le _ _
        _ ≤ |∫ ω, H0 ω i j * (Δz ω i * ΔB ω j) ∂P| +
            |∫ ω, H0 ω i j * (ΔB ω i * Δz ω j) ∂P| +
            |∫ ω, H0 ω i j * (Δz ω i * Δz ω j) ∂P| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((b : ℝ) - (a : ℝ)) + 1 := by
      linarith [Real.sqrt_nonneg ((b : ℝ) - (a : ℝ))]
    calc _ ≤ L * K * h * Real.sqrt h + L * K * h * Real.sqrt h + L * K ^ 2 * h ^ 2 := htri
      _ ≤ 2 * L * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) * h * Real.sqrt h +
            L * K ^ 2 * (((b : ℝ) - (a : ℝ) + 1) * h * Real.sqrt h) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hh2_le (by positivity))
          have hle_c : 2 * L * K * 1 * (h * Real.sqrt h) ≤
              2 * L * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) * (h * Real.sqrt h) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hge1 (by positivity)) (by positivity)
          linarith
      _ = _ := by ring
  -- 4. Bound `|∫ Rem|`.
  have hRem_bound : |∫ ω, Rem ω ∂P| ≤
      C₃ * (((b : ℝ) - (a : ℝ) + 1) + ((m : ℝ) * K * ((b : ℝ) - (a : ℝ) + 1) + (m : ℝ)) +
        4 * ((m : ℝ) * K) ^ 3 * ((b : ℝ) - (a : ℝ) + 1) ^ 2 +
        4 * (m : ℝ) ^ 3 * Cg3) * h * Real.sqrt h := by
    have hsum1_int : Integrable (fun ω ↦ ∑ k : Fin m, |ΔX ω k|) P :=
      integrable_finsetSum Finset.univ fun k _ ↦ by simpa only [pow_one] using hΔX_int_pow k 1
    have hsum3_le (ω : Ω) :
        (∑ k : Fin m, |ΔX ω k|) ^ 3 ≤
          4 * ((m : ℝ) * K * h) ^ 3 + 4 * (m : ℝ) ^ 2 * ∑ k : Fin m, |ΔB ω k| ^ 3 := by
      have h1 : ∑ k : Fin m, |ΔX ω k| ≤ (m : ℝ) * K * h + ∑ k : Fin m, |ΔB ω k| := by
        calc ∑ k : Fin m, |ΔX ω k|
            ≤ ∑ k : Fin m, (K * h + |ΔB ω k|) :=
              Finset.sum_le_sum fun k _ ↦
                (abs_add_le _ _).trans (add_le_add (hΔz_bd ω k) le_rfl)
          _ = (m : ℝ) * K * h + ∑ k : Fin m, |ΔB ω k| := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]; ring
      have hcube_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
          (x + y) ^ 3 ≤ 4 * x ^ 3 + 4 * y ^ 3 := by
        have : 0 ≤ 3 * (x + y) * (x - y) ^ 2 := by positivity
        nlinarith
      have hsum_cube : (∑ k : Fin m, |ΔB ω k|) ^ 3 ≤
          (m : ℝ) ^ 2 * ∑ k : Fin m, |ΔB ω k| ^ 3 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · have havg : ((∑ k : Fin m, |ΔB ω k|) / (m : ℝ)) ^ 3 ≤
              (∑ k : Fin m, |ΔB ω k| ^ 3) / (m : ℝ) := by
            have hcvx := ConvexOn.map_sum_le (convexOn_pow 3) (t := Finset.univ)
              (w := fun _ : Fin m ↦ (1 : ℝ) / (m : ℝ)) (p := fun k : Fin m ↦ |ΔB ω k|)
              (fun _ _ ↦ by positivity)
              (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp [show (m : ℝ) ≠ 0 by positivity])
              (fun _ _ ↦ abs_nonneg _)
            simp only [smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div] at hcvx
            exact hcvx
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at havg
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          nlinarith [show (m : ℝ) ^ 3 = (m : ℝ) ^ 2 * (m : ℝ) by ring]
      calc (∑ k : Fin m, |ΔX ω k|) ^ 3
          ≤ ((m : ℝ) * K * h + ∑ k : Fin m, |ΔB ω k|) ^ 3 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h1 3
        _ ≤ 4 * ((m : ℝ) * K * h) ^ 3 + 4 * (∑ k : Fin m, |ΔB ω k|) ^ 3 :=
            hcube_add _ _ (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ ≤ 4 * ((m : ℝ) * K * h) ^ 3 + 4 * ((m : ℝ) ^ 2 * ∑ k : Fin m, |ΔB ω k| ^ 3) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_cube (by norm_num))
        _ = _ := by ring
    have hdomA : Integrable (fun ω ↦ h ^ 2 + h * ∑ k : Fin m, |ΔX ω k|) P :=
      (integrable_const _).add (hsum1_int.const_mul h)
    have hB3_sum : Integrable (fun ω ↦ 4 * (m : ℝ) ^ 2 * ∑ k : Fin m, |ΔB ω k| ^ 3) P :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hΔB_int_pow k 3).const_mul _
    have hdomB : Integrable
        (fun ω ↦ 4 * ((m : ℝ) * K * h) ^ 3 + 4 * (m : ℝ) ^ 2 * ∑ k : Fin m, |ΔB ω k| ^ 3) P :=
      (integrable_const _).add hB3_sum
    have hdom_int : Integrable (fun ω ↦ C₃ * (h ^ 2 + h * (∑ k : Fin m, |ΔX ω k|) +
        (4 * ((m : ℝ) * K * h) ^ 3 + 4 * (m : ℝ) ^ 2 * ∑ k : Fin m, |ΔB ω k| ^ 3))) P :=
      (hdomA.add hdomB).const_mul C₃
    have hsum1_le : ∫ ω, (∑ k : Fin m, |ΔX ω k|) ∂P ≤
        (m : ℝ) * K * h + (m : ℝ) * Real.sqrt h := by
      rw [integral_finsetSum Finset.univ fun k _ ↦ by simpa only [pow_one] using hΔX_int_pow k 1]
      calc ∑ k : Fin m, ∫ ω, |ΔX ω k| ∂P
          ≤ ∑ k : Fin m, (K * h + ∫ ω, |ΔB ω k| ∂P) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            calc ∫ ω, |ΔX ω k| ∂P
                ≤ ∫ ω, (K * h + |ΔB ω k|) ∂P :=
                  integral_mono (by simpa only [pow_one] using hΔX_int_pow k 1)
                    ((integrable_const _).add (by simpa only [pow_one] using hΔB_int_pow k 1))
                    fun ω ↦ (abs_add_le _ _).trans (add_le_add (hΔz_bd ω k) le_rfl)
              _ = K * h + ∫ ω, |ΔB ω k| ∂P := by
                  rw [integral_add (integrable_const _)
                    (by simpa only [pow_one] using hΔB_int_pow k 1), integral_const,
                    probReal_univ, one_smul]
        _ ≤ ∑ _k : Fin m, (K * h + Real.sqrt h) :=
            Finset.sum_le_sum fun k _ ↦ add_le_add le_rfl (hΔB_abs_le k)
        _ = (m : ℝ) * K * h + (m : ℝ) * Real.sqrt h := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hh3_le : h ^ 3 ≤ ((b : ℝ) - (a : ℝ) + 1) ^ 2 * h * Real.sqrt h := by
      have hba : h ≤ (b : ℝ) - (a : ℝ) + 1 := by linarith
      calc h ^ 3 = h * h ^ 2 := by ring
        _ ≤ ((b : ℝ) - (a : ℝ) + 1) * (((b : ℝ) - (a : ℝ) + 1) * h * Real.sqrt h) :=
            mul_le_mul hba hh2_le (sq_nonneg h) (by linarith)
        _ = ((b : ℝ) - (a : ℝ) + 1) ^ 2 * h * Real.sqrt h := by ring
    have hsq3 : (Real.sqrt h) ^ 3 = h * Real.sqrt h := by
      rw [pow_succ, Real.sq_sqrt hh_nn]
    calc |∫ ω, Rem ω ∂P|
        ≤ ∫ ω, |Rem ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C₃ * (h ^ 2 + h * (∑ k : Fin m, |ΔX ω k|) +
            (4 * ((m : ℝ) * K * h) ^ 3 +
              4 * (m : ℝ) ^ 2 * ∑ k : Fin m, |ΔB ω k| ^ 3)) ∂P := by
          refine integral_mono_ae hRem_int.abs hdom_int ?_
          filter_upwards [hRem_ae] with ω hω
          exact hω.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsum3_le ω)) hC₃)
      _ = C₃ * (h ^ 2 + h * (∫ ω, (∑ k : Fin m, |ΔX ω k|) ∂P) +
            4 * ((m : ℝ) * K * h) ^ 3 +
            4 * (m : ℝ) ^ 2 * ∑ k : Fin m, ∫ ω, |ΔB ω k| ^ 3 ∂P) := by
          rw [integral_const_mul, integral_add hdomA hdomB,
            integral_add (integrable_const _) (hsum1_int.const_mul h),
            integral_add (integrable_const _) hB3_sum,
            integral_const, integral_const, probReal_univ, one_smul, one_smul,
            integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦ hΔB_int_pow k 3]
          ring
      _ ≤ C₃ * (h ^ 2 + h * ((m : ℝ) * K * h + (m : ℝ) * Real.sqrt h) +
            4 * ((m : ℝ) * K) ^ 3 * h ^ 3 +
            4 * (m : ℝ) ^ 3 * Cg3 * (h * Real.sqrt h)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₃
          have hcube_sum :
              4 * (m : ℝ) ^ 2 * ∑ k : Fin m, ∫ ω, |ΔB ω k| ^ 3 ∂P =
                4 * (m : ℝ) ^ 3 * Cg3 * (h * Real.sqrt h) := by
            simp_rw [hΔB_cube, hsq3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
          rw [hcube_sum, show ((m : ℝ) * K * h) ^ 3 = ((m : ℝ) * K) ^ 3 * h ^ 3 by ring]
          linarith [mul_le_mul_of_nonneg_left hsum1_le hh_nn]
      _ ≤ C₃ * (((b : ℝ) - (a : ℝ) + 1) + ((m : ℝ) * K * ((b : ℝ) - (a : ℝ) + 1) + (m : ℝ)) +
            4 * ((m : ℝ) * K) ^ 3 * ((b : ℝ) - (a : ℝ) + 1) ^ 2 +
            4 * (m : ℝ) ^ 3 * Cg3) * h * Real.sqrt h := by
          rw [mul_assoc C₃, mul_assoc C₃]
          refine mul_le_mul_of_nonneg_left ?_ hC₃
          have hmKh2 : h * ((m : ℝ) * K * h + (m : ℝ) * Real.sqrt h) ≤
              ((m : ℝ) * K * ((b : ℝ) - (a : ℝ) + 1) + (m : ℝ)) * (h * Real.sqrt h) := by
            have : h * ((m : ℝ) * K * h) = (m : ℝ) * K * h ^ 2 := by ring
            nlinarith [mul_le_mul_of_nonneg_left hh2_le (show 0 ≤ (m : ℝ) * K by positivity)]
          have hmK3 : 4 * ((m : ℝ) * K) ^ 3 * h ^ 3 ≤
              4 * ((m : ℝ) * K) ^ 3 * ((b : ℝ) - (a : ℝ) + 1) ^ 2 * (h * Real.sqrt h) := by
            have h1 := mul_le_mul_of_nonneg_left hh3_le
              (show 0 ≤ 4 * ((m : ℝ) * K) ^ 3 by positivity)
            linarith
          linarith [hh2_le, hmKh2, hmK3]
  -- 5. Combine using `coleHopf_hjb_pde`.
  have hH0_int (i j : Fin m) : Integrable (fun ω ↦ H0 ω i j) P :=
    Integrable.of_bound ((hH0_m i j).mono (ℱ.le s₀) le_rfl).aestronglyMeasurable L
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hH0_bd ω i j)
  have hT0_eval : ∫ ω, -h * T0 ω ∂P =
      -(1 / 2 : ℝ) * h * (∑ k : Fin m, ∫ ω, H0 ω k k ∂P) +
      (1 / 2 : ℝ) * h * (∑ k : Fin m, ∫ ω, (G0 ω k) ^ 2 ∂P) := by
    have heq : (fun ω ↦ -h * T0 ω) = fun ω ↦
        (-(1 / 2 : ℝ) * h) * (∑ k : Fin m, H0 ω k k) +
        ((1 / 2 : ℝ) * h) * (∑ k : Fin m, (G0 ω k) ^ 2) := by
      ext ω; rw [hT0_eq ω]; ring
    rw [heq, integral_add
      ((integrable_finsetSum Finset.univ fun k _ ↦ hH0_int k k).const_mul _)
      ((integrable_finsetSum Finset.univ fun k _ ↦ hGsq_int k).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun k _ ↦ hH0_int k k,
      integral_finsetSum Finset.univ fun k _ ↦ hGsq_int k]
  have hvsq_eq : ∫ ω, (∑ k : Fin m, (v s₀ ω k) ^ 2) ∂P =
      ∑ k : Fin m, ∫ ω, (G0 ω k) ^ 2 ∂P := by
    have heq : (fun ω ↦ ∑ k : Fin m, (v s₀ ω k) ^ 2) = fun ω ↦ ∑ k : Fin m, (G0 ω k) ^ 2 := by
      ext ω; refine Finset.sum_congr rfl fun k _ ↦ by rw [hv_eq_negG ω k, neg_sq]
    rw [heq, integral_finsetSum Finset.univ fun k _ ↦ hGsq_int k]
  have hdecomp :
      (∫ ω, (coleHopfPotential m (ψ ω) u₁ (X s₁ ω) -
          coleHopfPotential m (ψ ω) u₀ (X s₀ ω)) ∂P) +
        (1 / 2 : ℝ) * h * ∫ ω, (∑ k : Fin m, (v s₀ ω k) ^ 2) ∂P =
      (∑ k : Fin m, (∫ ω, G0 ω k * ΔX ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P)) +
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        (∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
          if i = j then h * ∫ ω, H0 ω i i ∂P else 0)) +
      ∫ ω, Rem ω ∂P := by
    have hVR : ∫ ω, (coleHopfPotential m (ψ ω) u₁ (X s₁ ω) -
          coleHopfPotential m (ψ ω) u₀ (X s₀ ω)) ∂P =
        (∫ ω, Main ω ∂P) + ∫ ω, Rem ω ∂P := by
      rw [← integral_add hMain_int hRem_int]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [Rem]; ring
    have hM_int : ∫ ω, Main ω ∂P =
        (∫ ω, -h * T0 ω ∂P) +
        (∑ k : Fin m, ∫ ω, G0 ω k * ΔX ω k ∂P) +
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, ∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P) := by
      dsimp only [Main]
      rw [integral_add hTG_int hHsum_int, integral_add hT0_int hGsum_int,
        integral_finsetSum Finset.univ fun k _ ↦ hGΔX_int k, integral_const_mul (1 / 2 : ℝ),
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hHΔX_int i j]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum Finset.univ fun j _ ↦ hHΔX_int i j
    have hdiag : ∑ i : Fin m, ∑ j : Fin m, (if i = j then h * ∫ ω, H0 ω i i ∂P else 0) =
        h * ∑ i : Fin m, ∫ ω, H0 ω i i ∂P := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    rw [hVR, hM_int, hT0_eval, hvsq_eq]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hdiag, ← Finset.mul_sum]
    ring
  rw [show ∫ ω, (coleHopfPotential m (ψ ω) ((b : ℝ) - (s₁ : ℝ) + δ)
            (fun i ↦ z s₁ ω i + (Bc i s₁ ω - Bc i a ω)) -
          coleHopfPotential m (ψ ω) ((b : ℝ) - (s₀ : ℝ) + δ)
            (fun i ↦ z s₀ ω i + (Bc i s₀ ω - Bc i a ω))) ∂P =
      ∫ ω, (coleHopfPotential m (ψ ω) u₁ (X s₁ ω) -
        coleHopfPotential m (ψ ω) u₀ (X s₀ ω)) ∂P from rfl, hdecomp]
  have hB1 : |∑ k : Fin m, (∫ ω, G0 ω k * ΔX ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P)| ≤
      (m : ℝ) * K * L * ((b : ℝ) - (a : ℝ) + 1) * (1 + (m : ℝ) * K + (m : ℝ)) *
        h * Real.sqrt h := by
    calc _ ≤ ∑ k : Fin m, |∫ ω, G0 ω k * ΔX ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, (K * L * ((b : ℝ) - (a : ℝ) + 1) *
            (1 + (m : ℝ) * K + (m : ℝ)) * h * Real.sqrt h) :=
          Finset.sum_le_sum fun k _ ↦ hG_split k
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hB2 : |(1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        (∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
          if i = j then h * ∫ ω, H0 ω i i ∂P else 0))| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
        K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) * h * Real.sqrt h := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hinner : |∑ i : Fin m, ∑ j : Fin m,
        (∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
          if i = j then h * ∫ ω, H0 ω i i ∂P else 0)| ≤
        (m : ℝ) ^ 2 * (L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
          K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) * h * Real.sqrt h) := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
              |∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
                if i = j then h * ∫ ω, H0 ω i i ∂P else 0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m,
              (L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
                K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) * h * Real.sqrt h) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hH_split i j
        _ = (m : ℝ) ^ 2 * (L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
              K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) * h * Real.sqrt h) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc (1 / 2 : ℝ) * _ ≤ (1 / 2 : ℝ) * ((m : ℝ) ^ 2 *
          (L * (2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) + 1) +
            K ^ 2 * ((b : ℝ) - (a : ℝ) + 1)) * h * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by ring
  calc |((∑ k : Fin m, (∫ ω, G0 ω k * ΔX ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P)) +
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
            (∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
              if i = j then h * ∫ ω, H0 ω i i ∂P else 0))) +
          ∫ ω, Rem ω ∂P|
      ≤ |(∑ k : Fin m, (∫ ω, G0 ω k * ΔX ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P)) +
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
            (∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
              if i = j then h * ∫ ω, H0 ω i i ∂P else 0))| +
          |∫ ω, Rem ω ∂P| := abs_add_le _ _
    _ ≤ |∑ k : Fin m, (∫ ω, G0 ω k * ΔX ω k ∂P + h * ∫ ω, (G0 ω k) ^ 2 ∂P)| +
        |(1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
          (∫ ω, H0 ω i j * ΔX ω i * ΔX ω j ∂P -
            if i = j then h * ∫ ω, H0 ω i i ∂P else 0))| +
        |∫ ω, Rem ω ∂P| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith [hB1, hB2, hRem_bound]

end PaperLib
