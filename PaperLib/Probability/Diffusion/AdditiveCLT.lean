module

public import PaperLib.Probability.Diffusion.ErgodicPathLaw

import PaperLib.Probability.CentralLimitTheorem.ContinuousMartingaleCLT
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Diffusion.PoissonBracket
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Central Limit Theorem for Additive Functionals of Ergodic 1D Diffusions

This module proves the central limit theorem for centered normalized additive time averages
`diffusionTimeAvg` of bounded measurable observables along stationary reversible one-dimensional
diffusions with ergodic coefficients from standard Lean axioms, together with its continuous-mapping
chi-square corollary and constant-observable and non-ergodic witnesses:

1. **Additive-functional central limit theorem**:
   `ProbabilityTheory.tendstoInDistribution_diffusionTimeAvg_gaussian` (van der Vaart–van Zanten
   2005 *Ann. Probab.* 33(4), 1422–1451) establishes that for any ergodic diffusion coefficients
   `(b, σ)`, any reversible diffusion path family `P`, and any bounded measurable observable `f`,
   the normalized centered time average `diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t` converges in
   distribution as `t → ∞` under `stationaryDiffusionPathLaw` to the centered Gaussian law
   `gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f))`.
2. **Continuous-mapping and Portmanteau corollaries**:
   `ProbabilityTheory.tendstoInDistribution_diffusionTimeAvg_sq_chiSq` (weak convergence of
   `Z_t(f)^2` to the squared Gaussian law via `TendstoInDistribution.continuous_comp`) and
   `ProbabilityTheory.tendsto_integral_boundedContinuous_diffusionTimeAvg` (convergence of bounded
   continuous test expectations).
3. **Constant-observable and non-ergodic separation checks**:
   `ProbabilityTheory.tendstoInDistribution_diffusionTimeAvg_const` (CLT to
   `gaussianReal 0 0 = Measure.dirac 0` for constant observables),
   `ProbabilityTheory.diffusionAsympVarSq_const_eq_zero`, and
   `ProbabilityTheory.not_ergodic_and_reversibleDiffusionPathFamily_zero_drift`.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_diffusionTimeAvg_gaussian`: additive-functional CLT for
  ergodic 1D diffusions.
* `ProbabilityTheory.tendstoInDistribution_diffusionTimeAvg_sq_chiSq`,
  `ProbabilityTheory.tendsto_integral_boundedContinuous_diffusionTimeAvg`: chi-square and bounded
  continuous expectation corollaries.
* `ProbabilityTheory.tendstoInDistribution_diffusionTimeAvg_const`,
  `ProbabilityTheory.diffusionAsympVarSq_const_eq_zero`,
  `ProbabilityTheory.not_ergodic_and_reversibleDiffusionPathFamily_zero_drift`: degenerate and
  separating witnesses.
-/

public section

open Filter MeasureTheory Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private $L^2(\pi)$ Approximation, Ergodic Variance, and Sequential CLT Helpers -/

section ErgodicVarianceHelpers

private lemma integral_le_add_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g₁ g₂ : α → ℝ} (hf : Integrable f μ) (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hle : ∀ x, f x ≤ g₁ x + g₂ x) :
    ∫ x, f x ∂μ ≤ (∫ x, g₁ x ∂μ) + ∫ x, g₂ x ∂μ :=
  (integral_mono hf (hg₁.add hg₂) hle).trans_eq (integral_add hg₁ hg₂)

private lemma measurable_eval_toNNReal {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦ w (ω s.toNNReal)) :=
  hw.comp (continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd))).measurable

private lemma pathIntervalIntegral_zero_props {Q : Measure C(ℝ≥0, ℝ)} [IsFiniteMeasure Q]
    {w : ℝ → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ x, |w x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ∧
      (∀ ω : C(ℝ≥0, ℝ), |∫ s in (0 : ℝ)..t, w (ω s.toNNReal)| ≤ M * t) ∧
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) Q ∧
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2) Q := by
  have hm : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) :=
    measurable_intervalIntegral_zero measurable_const (fun _ ↦ ht) (measurable_eval_toNNReal hw)
  have hb : ∀ ω : C(ℝ≥0, ℝ), |∫ s in (0 : ℝ)..t, w (ω s.toNNReal)| ≤ M * t := fun ω ↦ by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := M) (f := fun s ↦ w (ω s.toNNReal)) fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact hM (ω s.toNNReal)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h1
  refine ⟨hm, hb, Integrable.of_bound hm.aestronglyMeasurable (M * t)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω),
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((M * t) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)⟩

private lemma exists_meanZero_compactSupport_l2_approx {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {w : ℝ → ℝ} (hw : IsBoundedMeasurable w)
    (hw_mean : ∫ x, w x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) ∧
      ∫ x, (w x - g x) ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) ≤ ε := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let π : Measure ℝ := diffusionInvariantMeasure b a
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h
  let tent : ℝ → ℝ := fun x ↦ max 0 (1 - |x|)
  have htent_cont : Continuous tent := by fun_prop
  have htent_supp : HasCompactSupport tent :=
    HasCompactSupport.intro isCompact_Icc fun x hx ↦ by
      have hgt : 1 < |x| := lt_of_not_ge fun hle ↦ hx (abs_le.mp hle)
      exact max_eq_left (by linarith)
  have htent_nn : ∀ x, 0 ≤ tent x := fun x ↦ le_max_left 0 _
  have htent_le1 : ∀ x, tent x ≤ 1 := fun x ↦ max_le zero_le_one (by linarith [abs_nonneg x])
  have htent_pos : 0 < ∫ x, tent x ∂π := by
    rw [integral_diffusionInvariantMeasure_eq h]
    have hloc : 0 < ∫ x in (-1 / 2 : ℝ)..(1 / 2),
        tent x * diffusionInvariantDensity b a x :=
      intervalIntegral.integral_pos (by norm_num)
        (htent_cont.mul (continuous_diffusionInvariantDensity h)).continuousOn
        (fun x _ ↦ mul_nonneg (htent_nn x) (diffusionInvariantDensity_pos h x).le)
        ⟨0, ⟨by norm_num, by norm_num⟩, by
          dsimp only [tent, a]
          simpa using diffusionInvariantDensity_pos h 0⟩
    rw [intervalIntegral.integral_of_le (by norm_num)] at hloc
    have hint_tot : Integrable (fun x ↦ tent x * diffusionInvariantDensity b a x) volume :=
      (integrable_diffusionInvariantDensity h).mono'
        (htent_cont.mul (continuous_diffusionInvariantDensity h)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (htent_nn x),
            abs_of_pos (diffusionInvariantDensity_pos h x)]
          exact mul_le_of_le_one_left (diffusionInvariantDensity_pos h x).le (htent_le1 x))
    exact hloc.trans_le (setIntegral_le_integral hint_tot
      (.of_forall fun x ↦ mul_nonneg (htent_nn x) (diffusionInvariantDensity_pos h x).le))
  let I₀ : ℝ := ∫ x, tent x ∂π
  let ψ : ℝ → ℝ := fun x ↦ I₀⁻¹ * tent x
  have hψ_cont : Continuous ψ := continuous_const.mul htent_cont
  have hψ_supp : HasCompactSupport ψ := by
    change HasCompactSupport (I₀⁻¹ • tent); exact htent_supp.smul_left
  have hψ_mean : ∫ x, ψ x ∂π = 1 := by
    dsimp only [ψ]; rw [integral_const_mul, inv_mul_cancel₀ htent_pos.ne']
  have hψ_mem : MemLp ψ 2 π :=
    memLp_of_bounded (.of_forall fun x ↦ ⟨mul_nonneg (inv_nonneg.mpr htent_pos.le) (htent_nn x),
      mul_le_of_le_one_right (inv_nonneg.mpr htent_pos.le) (htent_le1 x)⟩)
      hψ_cont.aestronglyMeasurable 2
  have hψ2_nn : 0 ≤ ∫ x, ψ x ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨M_w, hM_w⟩ := hw.exists_abs_le
  have hw_mem2 : MemLp w (ENNReal.ofReal 2) π := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact memLp_of_bounded (.of_forall fun x ↦ Set.mem_Icc.mpr (abs_le.mp (hM_w x)))
      hw.measurable.aestronglyMeasurable 2
  let δ : ℝ := ε / (2 * (1 + ∫ x, ψ x ^ 2 ∂π))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨h₀, hh₀_supp, hh₀_err, hh₀_cont, hh₀_mem⟩ :=
    hw_mem2.exists_hasCompactSupport_integral_rpow_sub_le zero_lt_two hδ
  have hh₀_mem2 : MemLp h₀ 2 π := by
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hh₀_mem
  have hw_mem2' : MemLp w 2 π := by
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hw_mem2
  have hh₀_sq : ∫ x, (w x - h₀ x) ^ 2 ∂π ≤ δ := by
    refine (le_of_eq ?_).trans hh₀_err
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let c : ℝ := ∫ x, h₀ x ∂π
  let g : ℝ → ℝ := fun x ↦ h₀ x - c * ψ x
  have hg_cont : Continuous g := hh₀_cont.sub (continuous_const.mul hψ_cont)
  have hg_supp : HasCompactSupport g := by
    change HasCompactSupport (h₀ - c • ψ); exact hh₀_supp.sub hψ_supp.smul_left
  have hg_mean : ∫ x, g x ∂π = 0 := by
    dsimp only [g]
    rw [integral_sub (hh₀_mem2.integrable one_le_two)
      ((hψ_mem.integrable one_le_two).const_mul c), integral_const_mul, hψ_mean, mul_one, sub_self]
  have hc_sq : c ^ 2 ≤ δ := by
    have hdiff_mem : MemLp (w - h₀) 2 π := hw_mem2'.sub hh₀_mem2
    have hmean_diff : ∫ x, (w - h₀) x ∂π = -c := by
      rw [Pi.sub_def, integral_sub (hw_mem2'.integrable one_le_two)
        (hh₀_mem2.integrable one_le_two), hw_mean, zero_sub]
    have hvar := variance_nonneg (w - h₀) π
    rw [variance_eq_sub hdiff_mem, hmean_diff, neg_sq] at hvar
    have hint_eq : ∫ x, ((w - h₀) ^ 2) x ∂π = ∫ x, (w x - h₀ x) ^ 2 ∂π := rfl
    linarith [hh₀_sq]
  refine ⟨g, hg_cont, hg_supp, hg_mean, ?_⟩
  have hpt : ∀ x, (w x - g x) ^ 2 ≤ 2 * (w x - h₀ x) ^ 2 + 2 * c ^ 2 * ψ x ^ 2 := fun x ↦ by
    have halg : w x - g x = (w x - h₀ x) + c * ψ x := by dsimp only [g]; ring
    rw [halg]; nlinarith [sq_nonneg ((w x - h₀ x) - c * ψ x)]
  have hint_lhs : Integrable (fun x ↦ (w x - g x) ^ 2) π :=
    (hw_mem2'.sub (hh₀_mem2.sub (hψ_mem.const_smul c))).integrable_sq
  have hint_w0 : Integrable (fun x ↦ (w x - h₀ x) ^ 2) π := (hw_mem2'.sub hh₀_mem2).integrable_sq
  calc ∫ x, (w x - g x) ^ 2 ∂π
      ≤ (∫ x, 2 * (w x - h₀ x) ^ 2 ∂π) + ∫ x, 2 * c ^ 2 * ψ x ^ 2 ∂π :=
        integral_le_add_of_le hint_lhs (hint_w0.const_mul 2)
          (hψ_mem.integrable_sq.const_mul (2 * c ^ 2)) hpt
    _ = 2 * (∫ x, (w x - h₀ x) ^ 2 ∂π) + 2 * c ^ 2 * ∫ x, ψ x ^ 2 ∂π := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ 2 * δ + 2 * δ * ∫ x, ψ x ^ 2 ∂π :=
        add_le_add (mul_le_mul_of_nonneg_left hh₀_sq zero_le_two)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_sq zero_le_two) hψ2_nn)
    _ = ε := by
        dsimp only [δ]
        have hpos : (2 * (1 + ∫ x, ψ x ^ 2 ∂π)) ≠ 0 := by positivity
        field_simp [hpos]

private lemma sq_intervalIntegral_le {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 t) :
    (∫ s in (0 : ℝ)..t, f s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let c : ℝ := t⁻¹ * ∫ s in (0 : ℝ)..t, f s
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s - c) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (f s - c) ^ 2) = fun s ↦ (f s ^ 2 - 2 * c * f s) + c ^ 2 := by
      ext s; ring
    rw [hexp, intervalIntegral.integral_add (hf2.sub (hf.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hf2 (hf.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hnn
    have htc : ∫ s in (0 : ℝ)..t, f s = t * c := by dsimp only [c]; field_simp [ht_pos.ne']
    rw [htc] at hnn ⊢; nlinarith

private lemma integral_sq_timeIntegral_le_t_sq {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {w : ℝ → ℝ} (hw : IsBoundedMeasurable w) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2
        ∂(stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) ≤
      t ^ 2 * ∫ x, w x ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let π : Measure ℝ := diffusionInvariantMeasure b a
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h
  have : IsProbabilityMeasure Q := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  obtain ⟨M, hM⟩ := hw.exists_abs_le
  have hS_sq_int := (pathIntervalIntegral_zero_props (Q := Q) hw.measurable hM ht).2.2.2
  have hS2_int := (pathIntervalIntegral_zero_props (Q := Q) (hw.measurable.pow_const 2)
    (fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2) ht).2.2.1
  have hpt : ∀ ω : C(ℝ≥0, ℝ), (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2 ≤
      t * ∫ s in (0 : ℝ)..t, w (ω s.toNNReal) ^ 2 := fun ω ↦ by
    have : Fact (volume (uIoc (0 : ℝ) t) < ∞) :=
      ⟨by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hm1 : Measurable (fun s : ℝ ↦ w (ω s.toNNReal)) :=
      hw.measurable.comp (ω.continuous.comp continuous_real_toNNReal).measurable
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ w (ω s.toNNReal)) volume 0 t :=
      intervalIntegrable_iff.mpr (Integrable.of_bound hm1.aestronglyMeasurable.restrict M
        (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _))
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ w (ω s.toNNReal) ^ 2) volume 0 t :=
      intervalIntegrable_iff.mpr (Integrable.of_bound
        (hm1.pow_const 2).aestronglyMeasurable.restrict (M ^ 2)
        (.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2))
    exact sq_intervalIntegral_le ht hi1 hi2
  let μI : Measure ℝ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hprod_int : Integrable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
      w (ω s.toNNReal) ^ 2) (Q.prod μI) :=
    Integrable.of_bound (measurable_eval_toNNReal (hw.measurable.pow_const 2)).aestronglyMeasurable
      (M ^ 2) (.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2)
  have hinner : ∀ s : ℝ, ∫ ω, w (ω s.toNNReal) ^ 2 ∂Q = ∫ x, w x ^ 2 ∂π := fun s ↦ by
    have hmarg := hP.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure s.toNNReal
    rw [← integral_map (ContinuousMap.measurable_eval s.toNNReal).aemeasurable
      (hw.measurable.pow_const 2).aestronglyMeasurable, hmarg]
  calc ∫ ω, (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2 ∂Q
      ≤ ∫ ω, (t * ∫ s in (0 : ℝ)..t, w (ω s.toNNReal) ^ 2) ∂Q :=
        integral_mono hS_sq_int (hS2_int.const_mul t) hpt
    _ = t * ∫ s in Ioc 0 t, (∫ ω, w (ω s.toNNReal) ^ 2 ∂Q) := by
        rw [integral_const_mul]; congr 1
        simp_rw [intervalIntegral.integral_of_le ht]
        exact integral_integral_swap hprod_int
    _ = t * ∫ _ in Ioc 0 t, (∫ x, w x ^ 2 ∂π) := by simp_rw [hinner]
    _ = t ^ 2 * ∫ x, w x ^ 2 ∂π := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul]; ring

private lemma integral_sq_timeIntegral_poisson_le {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_mean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (∫ s in (0 : ℝ)..t, g (ω s.toNNReal)) ^ 2
        ∂(stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) ≤
      (8 * diffusionPoincareConst b (fun y ↦ σ y ^ 2) ^ 2 +
        4 * diffusionPoincareConst b (fun y ↦ σ y ^ 2) * t) *
        ∫ x, g x ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let C_P : ℝ := diffusionPoincareConst b a
  let π : Measure ℝ := diffusionInvariantMeasure b a
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h
  have : IsProbabilityMeasure Q := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  obtain ⟨hg_bm, hcent, hu_c2b, _, ⟨C_φ, _, hφ_bdd⟩, hgen, hV_eq, hpoinc⟩ :=
    diffusionPoissonSol_properties h hg_cont hg_supp hg_mean
  obtain ⟨C_g, hg_bdd⟩ := hg_bm.exists_abs_le
  let u : ℝ → ℝ := diffusionPoissonSol b a g
  obtain ⟨_, ⟨C_u, hu_bdd⟩, _, _⟩ := isContDiffTwoBounded_iff.mp hu_c2b
  let M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
    dynkinProcess (diffusionGenerator b a) (fun r ω ↦ ω r) u
  have hbr := isContinuousBracketMartingale_diffusionPoissonSol h hP hg_cont hg_supp hg_mean
  let τ : ℝ≥0 := t.toNNReal
  have hτ : (τ : ℝ) = t := Real.coe_toNNReal t ht
  have hdecomp : ∀ ω : C(ℝ≥0, ℝ),
      ∫ s in (0 : ℝ)..t, g (ω s.toNNReal) = (u (ω 0) - u (ω τ)) + M τ ω := fun ω ↦ by
    dsimp only [M]; rw [dynkinProcess_apply, funext hgen, hτ]
    simp only [intervalIntegral.integral_neg]; ring
  have hM2_eq : ∫ ω, M τ ω ^ 2 ∂Q = t * diffusionAsympVarSq b a g := by
    rw [hbr.integral_sq_eq_integral_bracket τ]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [τ]
    let φ : ℝ → ℝ := fun x ↦ a x * (deriv u x) ^ 2
    have hφ_cont : Continuous φ := h.continuous_a.mul (hu_c2b.continuous_deriv.pow 2)
    have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg (h.a_pos x).le (sq_nonneg _)
    let μI : Measure ℝ := volume.restrict (Ioc 0 t)
    have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
    have hprod_int : Integrable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
        φ (ω s.toNNReal)) (Q.prod μI) :=
      Integrable.of_bound (measurable_eval_toNNReal hφ_cont.measurable).aestronglyMeasurable C_φ
        (.of_forall fun _ ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_bdd _)
    have hinner : ∀ s : ℝ, ∫ ω, φ (ω s.toNNReal) ∂Q = diffusionAsympVarSq b a g := fun s ↦ by
      have hmarg := hP.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure s.toNNReal
      rw [← integral_map (ContinuousMap.measurable_eval s.toNNReal).aemeasurable
        hφ_cont.aestronglyMeasurable, hmarg, hV_eq]
    simp_rw [diffusionPoissonBracket_apply, hτ, intervalIntegral.integral_of_le ht]
    rw [integral_integral_swap hprod_int]
    simp_rw [hinner]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul]
  let m_u : ℝ := ∫ x, u x ∂π
  have hu_mem : MemLp u 2 π :=
    memLp_of_bounded (.of_forall fun x ↦ Set.mem_Icc.mpr (abs_le.mp (hu_bdd x)))
      hu_c2b.continuous.aestronglyMeasurable 2
  have hvar_u_eq : ∫ x, (u x - m_u) ^ 2 ∂π = Var[u; π] :=
    (variance_eq_integral hu_mem.aemeasurable).symm
  have hmarg_u : ∀ r : ℝ≥0,
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (u (ω r) - m_u) ^ 2) Q ∧
        ∫ ω, (u (ω r) - m_u) ^ 2 ∂Q = Var[u; π] := fun r ↦ by
    have hmarg := hP.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure r
    have hc : Continuous (fun x ↦ (u x - m_u) ^ 2) :=
      (hu_c2b.continuous.sub continuous_const).pow 2
    refine ⟨Integrable.of_bound
      (hc.comp (continuous_eval_const r)).aestronglyMeasurable ((C_u + |m_u|) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hu_bdd _) le_rfl)) 2), ?_⟩
    rw [← integral_map (ContinuousMap.measurable_eval r).aemeasurable hc.aestronglyMeasurable,
      hmarg, hvar_u_eq]
  have hint_bdry : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (u (ω 0) - u (ω τ)) ^ 2) Q :=
    Integrable.of_bound
      (((hu_c2b.continuous.comp (continuous_eval_const 0)).sub
        (hu_c2b.continuous.comp (continuous_eval_const τ))).pow 2).aestronglyMeasurable
      ((2 * C_u) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith [hu_bdd (ω 0), hu_bdd (ω τ)])) 2)
  have hbdry_le : ∫ ω, (u (ω 0) - u (ω τ)) ^ 2 ∂Q ≤ 4 * Var[u; π] := by
    have hpt : ∀ ω : C(ℝ≥0, ℝ),
        (u (ω 0) - u (ω τ)) ^ 2 ≤ 2 * (u (ω 0) - m_u) ^ 2 + 2 * (u (ω τ) - m_u) ^ 2 :=
      fun ω ↦ by nlinarith [sq_nonneg ((u (ω 0) - m_u) + (u (ω τ) - m_u))]
    calc ∫ ω, (u (ω 0) - u (ω τ)) ^ 2 ∂Q
        ≤ (∫ ω, 2 * (u (ω 0) - m_u) ^ 2 ∂Q) + ∫ ω, 2 * (u (ω τ) - m_u) ^ 2 ∂Q :=
          integral_le_add_of_le hint_bdry ((hmarg_u 0).1.const_mul 2)
            ((hmarg_u τ).1.const_mul 2) hpt
      _ = 4 * Var[u; π] := by
          rw [integral_const_mul, integral_const_mul, (hmarg_u 0).2, (hmarg_u τ).2]; ring
  have hV_le : diffusionAsympVarSq b a g ≤ 2 * C_P * ∫ x, g x ^ 2 ∂π := by
    have h1 := diffusionAsympVarSq_le_two_mul_poincare h hg_bm
    rwa [hcent] at h1
  have hCP_nn : 0 ≤ C_P := diffusionPoincareConst_nonneg b a
  have hint_S := (pathIntervalIntegral_zero_props (Q := Q) hg_cont.measurable hg_bdd ht).2.2.2
  have hpt_sum : ∀ ω : C(ℝ≥0, ℝ),
      (∫ s in (0 : ℝ)..t, g (ω s.toNNReal)) ^ 2 ≤
        2 * (u (ω 0) - u (ω τ)) ^ 2 + 2 * M τ ω ^ 2 := fun ω ↦ by
    rw [hdecomp ω]; nlinarith [sq_nonneg ((u (ω 0) - u (ω τ)) - M τ ω)]
  calc ∫ ω, (∫ s in (0 : ℝ)..t, g (ω s.toNNReal)) ^ 2 ∂Q
      ≤ (∫ ω, 2 * (u (ω 0) - u (ω τ)) ^ 2 ∂Q) + ∫ ω, 2 * M τ ω ^ 2 ∂Q :=
        integral_le_add_of_le hint_S (hint_bdry.const_mul 2)
          ((hbr.memLp_two τ).integrable_sq.const_mul 2) hpt_sum
    _ = 2 * (∫ ω, (u (ω 0) - u (ω τ)) ^ 2 ∂Q) + 2 * ∫ ω, M τ ω ^ 2 ∂Q := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ 2 * (4 * Var[u; π]) + 2 * (t * diffusionAsympVarSq b a g) := by
        linarith [hbdry_le, hM2_eq]
    _ ≤ 8 * ((C_P / 2) * diffusionAsympVarSq b a g) + 2 * (t * diffusionAsympVarSq b a g) := by
        linarith [hpoinc]
    _ = (4 * C_P + 2 * t) * diffusionAsympVarSq b a g := by ring
    _ ≤ (4 * C_P + 2 * t) * (2 * C_P * ∫ x, g x ^ 2 ∂π) :=
        mul_le_mul_of_nonneg_left hV_le (by positivity)
    _ = (8 * C_P ^ 2 + 4 * C_P * t) * ∫ x, g x ^ 2 ∂π := by ring

private lemma integral_sq_timeIntegral_meanZero_le {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {w : ℝ → ℝ} (hw : IsBoundedMeasurable w)
    (hw_mean : ∫ x, w x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2
        ∂(stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) ≤
      (8 * diffusionPoincareConst b (fun y ↦ σ y ^ 2) ^ 2 +
        4 * diffusionPoincareConst b (fun y ↦ σ y ^ 2) * t) *
        ∫ x, w x ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let C_P : ℝ := diffusionPoincareConst b a
  let π : Measure ℝ := diffusionInvariantMeasure b a
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h
  have : IsProbabilityMeasure Q := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have hCP_nn : 0 ≤ C_P := diffusionPoincareConst_nonneg b a
  let W₂ : ℝ := ∫ x, w x ^ 2 ∂π
  have hW₂_nn : 0 ≤ W₂ := integral_nonneg fun _ ↦ sq_nonneg _
  let K_t : ℝ := 8 * C_P ^ 2 + 4 * C_P * t
  have hKt_nn : 0 ≤ K_t := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let D : ℝ := 3 * K_t * W₂ + 4 * K_t + 2 * t ^ 2 + 1
  have hD_pos : 0 < D := by positivity
  let η : ℝ := min 1 (ε / D)
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε hD_pos)
  have hη_le1 : η ≤ 1 := min_le_left 1 _
  obtain ⟨g, hg_cont, hg_supp, hg_mean, hwg_sq⟩ :=
    exists_meanZero_compactSupport_l2_approx h hw hw_mean (sq_pos_of_pos hη)
  have hg_bm : IsBoundedMeasurable g :=
    (diffusionPoissonSol_properties h hg_cont hg_supp hg_mean).1
  obtain ⟨C_g, hg_bdd⟩ := hg_bm.exists_abs_le
  obtain ⟨M_w, hM_w⟩ := hw.exists_abs_le
  have hSw_sub : ∀ ω : C(ℝ≥0, ℝ),
      ∫ s in (0 : ℝ)..t, w (ω s.toNNReal) =
        (∫ s in (0 : ℝ)..t, (w - g) (ω s.toNNReal)) +
          ∫ s in (0 : ℝ)..t, g (ω s.toNNReal) := fun ω ↦ by
    have : Fact (volume (uIoc (0 : ℝ) t) < ∞) :=
      ⟨by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hi_wg : IntervalIntegrable (fun s : ℝ ↦ (w - g) (ω s.toNNReal)) volume 0 t :=
      intervalIntegrable_iff.mpr (Integrable.of_bound
        ((hw.sub hg_bm).measurable.comp
          (ω.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable.restrict
        (M_w + C_g) (.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, Pi.sub_apply]
          exact (abs_sub _ _).trans (add_le_add (hM_w _) (hg_bdd _))))
    have hi_g : IntervalIntegrable (fun s : ℝ ↦ g (ω s.toNNReal)) volume 0 t :=
      (hg_cont.comp (ω.continuous.comp continuous_real_toNNReal)).intervalIntegrable
        (μ := volume) 0 t
    rw [← intervalIntegral.integral_add hi_wg hi_g]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp
  have hyoung : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + η) * y ^ 2 + (1 + η⁻¹) * x ^ 2 := fun x y ↦ by
    have h1 : 0 ≤ (η * y - x) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
    have h2 : (1 + η) * y ^ 2 + (1 + η⁻¹) * x ^ 2 - (x + y) ^ 2 = (η * y - x) ^ 2 / η := by
      field_simp [hη.ne']; ring
    linarith
  have hη2 : η ^ 2 ≤ η := by nlinarith [hη, hη_le1]
  have hη_inv_sq : (1 + η⁻¹) * η ^ 2 ≤ 2 * η := by
    have heq : (1 + η⁻¹) * η ^ 2 = η ^ 2 + η := by field_simp [hη.ne']
    linarith
  have hg_l2_le : ∫ x, g x ^ 2 ∂π ≤ (1 + η) * W₂ + 2 * η := by
    have hpt : ∀ x, g x ^ 2 ≤ (1 + η) * w x ^ 2 + (1 + η⁻¹) * (w x - g x) ^ 2 := fun x ↦ by
      have h1 := hyoung (-(w x - g x)) (w x)
      rw [neg_sq] at h1
      have heq : -(w x - g x) + w x = g x := by ring
      rwa [heq] at h1
    have hint_g2 : Integrable (fun x ↦ g x ^ 2) π := (hg_bm.pow 2).integrable_finite
    have hint_w2 : Integrable (fun x ↦ w x ^ 2) π := (hw.pow 2).integrable_finite
    have hint_wg2 : Integrable (fun x ↦ (w x - g x) ^ 2) π :=
      ((hw.sub hg_bm).pow 2).integrable_finite
    calc ∫ x, g x ^ 2 ∂π
        ≤ (∫ x, (1 + η) * w x ^ 2 ∂π) + ∫ x, (1 + η⁻¹) * (w x - g x) ^ 2 ∂π :=
          integral_le_add_of_le hint_g2 (hint_w2.const_mul _) (hint_wg2.const_mul _) hpt
      _ = (1 + η) * W₂ + (1 + η⁻¹) * ∫ x, (w x - g x) ^ 2 ∂π := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ (1 + η) * W₂ + (1 + η⁻¹) * η ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hwg_sq (by positivity))
      _ ≤ (1 + η) * W₂ + 2 * η := by linarith
  have hSw_int := (pathIntervalIntegral_zero_props (Q := Q) hw.measurable hM_w ht).2.2.2
  have hSg_int := (pathIntervalIntegral_zero_props (Q := Q) hg_cont.measurable hg_bdd ht).2.2.2
  have hSwg_int := (pathIntervalIntegral_zero_props (Q := Q) (hw.sub hg_bm).measurable
    (fun x ↦ (abs_sub _ _).trans (add_le_add (hM_w x) (hg_bdd x))) ht).2.2.2
  have hSwg_le : ∫ ω, (∫ s in (0 : ℝ)..t, (w - g) (ω s.toNNReal)) ^ 2 ∂Q ≤ t ^ 2 * η ^ 2 :=
    (integral_sq_timeIntegral_le_t_sq h hP (hw.sub hg_bm) ht).trans
      (mul_le_mul_of_nonneg_left hwg_sq (sq_nonneg t))
  have hSg_le : ∫ ω, (∫ s in (0 : ℝ)..t, g (ω s.toNNReal)) ^ 2 ∂Q ≤
      K_t * ((1 + η) * W₂ + 2 * η) :=
    (integral_sq_timeIntegral_poisson_le h hP hg_cont hg_supp hg_mean ht).trans
      (mul_le_mul_of_nonneg_left hg_l2_le hKt_nn)
  have hSw_le : ∫ ω, (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2 ∂Q ≤
      (1 + η) * (∫ ω, (∫ s in (0 : ℝ)..t, g (ω s.toNNReal)) ^ 2 ∂Q) +
        (1 + η⁻¹) * ∫ ω, (∫ s in (0 : ℝ)..t, (w - g) (ω s.toNNReal)) ^ 2 ∂Q := by
    refine (integral_le_add_of_le hSw_int (hSg_int.const_mul _) (hSwg_int.const_mul _)
      fun ω ↦ ?_).trans_eq (by rw [integral_const_mul, integral_const_mul])
    rw [hSw_sub ω]; exact hyoung _ _
  have hstep1 : (1 + η) * (K_t * ((1 + η) * W₂ + 2 * η)) + (1 + η⁻¹) * (t ^ 2 * η ^ 2) ≤
      K_t * W₂ + η * (3 * K_t * W₂ + 4 * K_t + 2 * t ^ 2) := by
    have ht_part : (1 + η⁻¹) * (t ^ 2 * η ^ 2) ≤ 2 * t ^ 2 * η := by
      have heq : (1 + η⁻¹) * (t ^ 2 * η ^ 2) = t ^ 2 * ((1 + η⁻¹) * η ^ 2) := by ring
      rw [heq]; linarith [mul_le_mul_of_nonneg_left hη_inv_sq (sq_nonneg t)]
    have hk_part : (1 + η) * (K_t * ((1 + η) * W₂ + 2 * η)) ≤
        K_t * W₂ + η * (3 * K_t * W₂ + 4 * K_t) := by
      have hexp : (1 + η) * (K_t * ((1 + η) * W₂ + 2 * η)) =
          K_t * W₂ + K_t * W₂ * (2 * η + η ^ 2) + K_t * (2 * η + 2 * η ^ 2) := by ring
      rw [hexp]
      linarith [mul_le_mul_of_nonneg_left hη2 (mul_nonneg hKt_nn hW₂_nn),
        mul_le_mul_of_nonneg_left hη2 hKt_nn]
    linarith
  have hηD : η * (3 * K_t * W₂ + 4 * K_t + 2 * t ^ 2) ≤ ε := by
    calc η * (3 * K_t * W₂ + 4 * K_t + 2 * t ^ 2)
        ≤ η * D := mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) hη.le
      _ ≤ (ε / D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
      _ = ε := div_mul_cancel₀ ε hD_pos.ne'
  calc ∫ ω, (∫ s in (0 : ℝ)..t, w (ω s.toNNReal)) ^ 2 ∂Q
      ≤ (1 + η) * (K_t * ((1 + η) * W₂ + 2 * η)) + (1 + η⁻¹) * (t ^ 2 * η ^ 2) :=
        hSw_le.trans (add_le_add (mul_le_mul_of_nonneg_left hSg_le (by positivity))
          (mul_le_mul_of_nonneg_left hSwg_le (by positivity)))
    _ ≤ K_t * W₂ + ε := hstep1.trans (by linarith)

private lemma measureReal_abs_ge_le_sq_div {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) Q) {ε : ℝ} (hε : 0 < ε) :
    Q.real {ω | ε ≤ |Y ω|} ≤ (∫ ω, Y ω ^ 2 ∂Q) / ε ^ 2 := by
  let E : Set Ω := {ω | ε ≤ |Y ω|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hY_meas)
  have h1 : ε ^ 2 * Q.real E ≤ ∫ ω, Y ω ^ 2 ∂Q := by
    calc ε ^ 2 * Q.real E
        = ∫ _ in E, ε ^ 2 ∂Q := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, Y ω ^ 2 ∂Q :=
          setIntegral_mono_on integrableOn_const hY2.integrableOn hE_meas fun ω hω ↦ by
            rw [← sq_abs (Y ω)]; exact pow_le_pow_left₀ hε.le hω 2
      _ ≤ ∫ ω, Y ω ^ 2 ∂Q := setIntegral_le_integral hY2 (.of_forall fun _ ↦ sq_nonneg _)
  rwa [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]

private lemma tendsto_measureReal_timeAvg_sub_mean_zero {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {φ : ℝ → ℝ} (hφ : IsBoundedMeasurable φ)
    {τ : ℕ → ℝ≥0} (hτ : Tendsto (fun n ↦ (τ n : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P).real
      {ω : C(ℝ≥0, ℝ) | ε ≤ |(τ n : ℝ)⁻¹ * (∫ s in (0 : ℝ)..(τ n : ℝ), φ (ω s.toNNReal)) -
        ∫ x, φ x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))|}) atTop (𝓝 0) := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let π : Measure ℝ := diffusionInvariantMeasure b a
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  let C_P : ℝ := diffusionPoincareConst b a
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h
  have : IsProbabilityMeasure Q := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  let w : ℝ → ℝ := diffusionCenteredObs b a φ
  have hw_bm : IsBoundedMeasurable w := isBoundedMeasurable_diffusionCenteredObs b a hφ
  have hw_mean : ∫ x, w x ∂π = 0 := by
    rw [integral_diffusionInvariantMeasure_eq h]
    exact integral_diffusionCenteredObs_eq_zero h hφ
  obtain ⟨M_w, hM_w⟩ := hw_bm.exists_abs_le
  let W₂ : ℝ := ∫ x, w x ^ 2 ∂π
  let B : ℕ → ℝ := fun n ↦
    ((8 * C_P ^ 2 / (τ n : ℝ) ^ 2 + 4 * C_P / (τ n : ℝ)) * W₂) / ε ^ 2
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hτ2 : Tendsto (fun n ↦ (τ n : ℝ) ^ 2) atTop atTop := by
      simpa only [sq] using hτ.atTop_mul_atTop₀ hτ
    have h1 : Tendsto (fun n ↦ 8 * C_P ^ 2 / (τ n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hτ2
    have h2 : Tendsto (fun n ↦ 4 * C_P / (τ n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hτ
    have h3 := ((h1.add h2).mul_const W₂).div_const (ε ^ 2)
    simpa only [zero_add, zero_mul, zero_div] using h3
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hB_lim
  filter_upwards [hτ.eventually_ge_atTop 1] with n hn1
  have ht_pos : 0 < (τ n : ℝ) := zero_lt_one.trans_le hn1
  let Y : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
    (τ n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(τ n : ℝ), w (ω s.toNNReal)
  have hY_eq : ∀ ω : C(ℝ≥0, ℝ),
      (τ n : ℝ)⁻¹ * (∫ s in (0 : ℝ)..(τ n : ℝ), φ (ω s.toNNReal)) -
        ∫ x, φ x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = Y ω :=
    fun ω ↦ by
      have : Fact (volume (uIoc (0 : ℝ) (τ n : ℝ)) < ∞) :=
        ⟨by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨M_φ, hM_φ⟩ := hφ.exists_abs_le
      have hi_φ : IntervalIntegrable (fun s : ℝ ↦ φ (ω s.toNNReal)) volume 0 (τ n : ℝ) :=
        intervalIntegrable_iff.mpr (Integrable.of_bound
          (hφ.measurable.comp
            (ω.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable.restrict
          M_φ (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM_φ _))
      dsimp only [Y, w, a]
      simp_rw [diffusionCenteredObs_apply]
      rw [intervalIntegral.integral_sub hi_φ intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [ht_pos.ne']
  obtain ⟨hSw_meas, _, _, hSw2_int⟩ :=
    pathIntervalIntegral_zero_props (Q := Q) hw_bm.measurable hM_w (τ n).coe_nonneg
  have hY_meas : Measurable Y := measurable_const.mul hSw_meas
  have hsq_eq : (fun ω ↦ Y ω ^ 2) = fun ω ↦
      (τ n : ℝ)⁻¹ ^ 2 * (∫ s in (0 : ℝ)..(τ n : ℝ), w (ω s.toNNReal)) ^ 2 := by
    ext ω; dsimp only [Y]; ring
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) Q := hsq_eq ▸ hSw2_int.const_mul _
  have hset_eq : {ω : C(ℝ≥0, ℝ) |
      ε ≤ |(τ n : ℝ)⁻¹ * (∫ s in (0 : ℝ)..(τ n : ℝ), φ (ω s.toNNReal)) -
        ∫ x, φ x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))|} =
      {ω : C(ℝ≥0, ℝ) | ε ≤ |Y ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, hY_eq ω]
  rw [hset_eq]
  refine (measureReal_abs_ge_le_sq_div hY_meas hY2_int hε).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
  rw [hsq_eq, integral_const_mul]
  have hvar := integral_sq_timeIntegral_meanZero_le h hP hw_bm hw_mean (τ n).coe_nonneg
  calc (τ n : ℝ)⁻¹ ^ 2 * ∫ ω, (∫ s in (0 : ℝ)..(τ n : ℝ), w (ω s.toNNReal)) ^ 2 ∂Q
      ≤ (τ n : ℝ)⁻¹ ^ 2 * ((8 * C_P ^ 2 + 4 * C_P * (τ n : ℝ)) * W₂) :=
        mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
    _ = (8 * C_P ^ 2 / (τ n : ℝ) ^ 2 + 4 * C_P / (τ n : ℝ)) * W₂ := by
        field_simp [ht_pos.ne']

end ErgodicVarianceHelpers

section SequentialAndGeneralCLT

private lemma norm_cexp_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  let θ : ℝ := x - y
  have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; dsimp only [θ]; push_cast; ring_nf
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have heul : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring_nf
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [heul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I (Real.cos θ - 1) (Real.sin θ)]
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have hc1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hc_half : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (θ / 2)
      have hc2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        simpa only [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul' (θ / 2)
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]; linarith
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (abs_nonneg θ))

private lemma abs_exp_neg_sub_le {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    |Real.exp (-a₁) - Real.exp (-a₂)| ≤ |a₁ - a₂| := by
  have haux : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ v - u := by
    intro u v _ huv
    have hge : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hprod : Real.exp (-u) - Real.exp (-v) =
        Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 1; ring_nf
    rw [hprod]
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1_sub : 1 - Real.exp (-(v - u)) ≤ v - u := by
      linarith [Real.add_one_le_exp (-(v - u))]
    have h1_nn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (show -(v - u) ≤ 0 by linarith)]
    exact (mul_le_of_le_one_left h1_nn hexp_u).trans h1_sub
  rcases le_total a₁ a₂ with hle | hge
  · exact (haux ha₁ hle).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)])
  · rw [abs_sub_comm]
    exact (haux ha₂ hge).trans_eq (abs_of_nonneg (sub_nonneg.mpr hge)).symm

private lemma tendstoInDistribution_diffusionTimeAvg_compactSupport_seq {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_mean : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0)
    {u_seq : ℕ → ℝ} (hu_seq : Tendsto u_seq atTop atTop) :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ C(ℝ≥0, ℝ)) _ _ _ _ _
      (fun n ω ↦ diffusionTimeAvg b (fun y ↦ σ y ^ 2) g (u_seq n) ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P)
      (fun _ ↦ hP.isProbabilityMeasure_stationaryDiffusionPathLaw h)
      (gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) g)))
      inferInstance := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  have : IsProbabilityMeasure Q := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  obtain ⟨_, hcent, hu_c2b, _, ⟨C_φ, _, hφ_bdd⟩, hgen, hV_eq, _⟩ :=
    diffusionPoissonSol_properties h hg_cont hg_supp hg_mean
  let u : ℝ → ℝ := diffusionPoissonSol b a g
  obtain ⟨_, ⟨C_u, hu_bdd⟩, _, _⟩ := isContDiffTwoBounded_iff.mp hu_c2b
  let M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ :=
    dynkinProcess (diffusionGenerator b a) (fun r ω ↦ ω r) u
  let A : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := diffusionPoissonBracket a u
  have hbr := isContinuousBracketMartingale_diffusionPoissonSol h hP hg_cont hg_supp hg_mean
  let τ : ℕ → ℝ≥0 := fun n ↦ (max (u_seq n) 1).toNNReal
  have hτ_coe : ∀ n, (τ n : ℝ) = max (u_seq n) 1 := fun n ↦
    Real.coe_toNNReal _ (zero_le_one.trans (le_max_right _ _))
  have hτ_pos : ∀ n, 0 < (τ n : ℝ) := fun n ↦ by
    rw [hτ_coe]; exact zero_lt_one.trans_le (le_max_right _ _)
  have hτ_lim : Tendsto (fun n ↦ (τ n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by rw [hτ_coe]; exact le_max_left _ _) hu_seq
  let M_n : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun n r ω ↦ (Real.sqrt (τ n : ℝ))⁻¹ * M r ω
  let A_n : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun n r ω ↦ ((Real.sqrt (τ n : ℝ))⁻¹) ^ 2 * A r ω
  have hbr_n : ∀ n, IsContinuousBracketMartingale (pathFiltration ℝ) (M_n n) (A_n n) Q :=
    fun n ↦ hbr.smul (Real.sqrt (τ n : ℝ))⁻¹
  let V : ℝ := diffusionAsympVarSq b a g
  have hV_nn : 0 ≤ V := h.diffusionAsympVarSq_nonneg g
  let v : ℝ≥0 := Real.toNNReal V
  have hv_coe : (v : ℝ) = V := Real.coe_toNNReal V hV_nn
  let σ₀ : ℝ := Real.sqrt V
  have hσ₀_sq : σ₀ ^ 2 = V := Real.sq_sqrt hV_nn
  let η : C(ℝ≥0, ℝ) → ℝ := fun _ ↦ σ₀
  let φ : ℝ → ℝ := fun x ↦ σ x ^ 2 * (deriv u x) ^ 2
  have hφ_bm : IsBoundedMeasurable φ :=
    ⟨(h.continuous_a.mul (hu_c2b.continuous_deriv.pow 2)).measurable, C_φ, fun x ↦ by
      rw [abs_of_nonneg (mul_nonneg (h.a_pos x).le (sq_nonneg _))]; exact hφ_bdd x⟩
  have hA_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ Q.real {ω | ε ≤ |A_n n (τ n) ω - η ω ^ 2|}) atTop (𝓝 0) := by
    intro ε hε
    refine (tendsto_measureReal_timeAvg_sub_mean_zero h hP hφ_bm hτ_lim hε).congr fun n ↦ ?_
    congr 1; ext ω
    have hsq_inv : ((Real.sqrt (τ n : ℝ))⁻¹) ^ 2 = (τ n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (hτ_pos n).le]
    simp only [Set.mem_ofPred_eq, A_n, A, a, u, diffusionPoissonBracket_apply, η, hsq_inv,
      hσ₀_sq, V, φ]
    rw [hV_eq]
  have hjoint := tendstoInDistribution_martingale_and_bracket (P := Q)
    (ℱ := fun _ ↦ pathFiltration ℝ) hbr_n (fun _ ↦ measurable_const) hA_conv
  have hproj := hjoint.continuous_comp continuous_fst
  have hM_clt : TendstoInDistribution (fun n ω ↦ M_n n (τ n) ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ Q) (gaussianReal 0 v) := by
    refine ⟨hproj.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hmap_eq : ((gaussianReal 0 1).prod Q).map (fun p : ℝ × C(ℝ≥0, ℝ) ↦ σ₀ * p.1) =
        (gaussianReal 0 v).map id := by
      have hcomp : (fun p : ℝ × C(ℝ≥0, ℝ) ↦ σ₀ * p.1) = (σ₀ * ·) ∘ Prod.fst := rfl
      rw [Measure.map_id, hcomp, ← Measure.map_map (by fun_prop) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero]
      congr 1; ext; simp [hσ₀_sq, hv_coe]
    have hpm_eq : (⟨((gaussianReal 0 1).prod Q).map (fun p : ℝ × C(ℝ≥0, ℝ) ↦ σ₀ * p.1),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 v).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hmap_eq
    exact hpm_eq ▸ hproj.tendsto
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hM_clt
    (fun n ↦ aemeasurable_diffusionTimeAvg b a hg_cont.measurable (u_seq n) Q) fun ε hε ↦ ?_
  have hbdry_lim : Tendsto (fun n ↦ 2 * C_u / Real.sqrt (u_seq n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hu_seq)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu_seq.eventually_ge_atTop 1,
    hbdry_lim.eventually (gt_mem_nhds hε)] with n hn1 hn_lt
  have hτ_eq : (τ n : ℝ) = u_seq n := by rw [hτ_coe, max_eq_left hn1]
  have hempty : {ω : C(ℝ≥0, ℝ) |
      ε ≤ dist (diffusionTimeAvg b a g (u_seq n) ω) (M_n n (τ n) ω)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq]
    have hdiff : diffusionTimeAvg b a g (u_seq n) ω - M_n n (τ n) ω =
        (Real.sqrt (u_seq n))⁻¹ * (u (ω 0) - u (ω (τ n))) := by
      dsimp only [M_n, M, a, u]
      rw [diffusionTimeAvg_apply, hcent, hτ_eq, dynkinProcess_apply, funext hgen, hτ_eq]
      simp only [intervalIntegral.integral_neg]; ring
    rw [hdiff, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le hn1))]
    have hle : (Real.sqrt (u_seq n))⁻¹ * |u (ω 0) - u (ω (τ n))| ≤
        2 * C_u / Real.sqrt (u_seq n) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [hu_bdd (ω 0), hu_bdd (ω (τ n))])) (by positivity)
    exact hle.trans_lt hn_lt
  rw [hempty, measureReal_empty]

private lemma tendstoInDistribution_diffusionTimeAvg_seq {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f)
    {u_seq : ℕ → ℝ} (hu_seq : Tendsto u_seq atTop atTop) :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ C(ℝ≥0, ℝ)) _ _ _ _ _
      (fun n ω ↦ diffusionTimeAvg b (fun y ↦ σ y ^ 2) f (u_seq n) ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P)
      (fun _ ↦ hP.isProbabilityMeasure_stationaryDiffusionPathLaw h)
      (gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f)))
      inferInstance := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  let π : Measure ℝ := diffusionInvariantMeasure b a
  let C_P : ℝ := diffusionPoincareConst b a
  have : IsProbabilityMeasure Q := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  have : IsProbabilityMeasure π := isProbabilityMeasure_diffusionInvariantMeasure h
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  let fbar : ℝ → ℝ := diffusionCenteredObs b a f
  have hfbar_bm : IsBoundedMeasurable fbar := isBoundedMeasurable_diffusionCenteredObs b a hf
  have hfbar_mean : ∫ x, fbar x ∂π = 0 := by
    rw [integral_diffusionInvariantMeasure_eq h]
    exact integral_diffusionCenteredObs_eq_zero h hf
  let V_f : ℝ := diffusionAsympVarSq b a f
  have hVf_nn : 0 ≤ V_f := h.diffusionAsympVarSq_nonneg f
  let v_f : ℝ≥0 := Real.toNNReal V_f
  have hvf_coe : (v_f : ℝ) = V_f := Real.coe_toNNReal V_f hVf_nn
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_diffusionTimeAvg b a hf.measurable (u_seq n) Q)
    aemeasurable_id fun ξ ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K₁ : ℝ := |ξ| * Real.sqrt (8 * C_P ^ 2 + 4 * C_P) + 1
  let K₂ : ℝ := (ξ ^ 2 / 2 + 1) * (2 * Real.sqrt (2 * C_P) * (Real.sqrt V_f + 1)) +
    (ξ ^ 2 / 2 + 1) * (2 * C_P) + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  let r : ℝ := min 1 (min (ε / (3 * K₁)) (ε / (3 * K₂)))
  have hr_pos : 0 < r := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hr_le1 : r ≤ 1 := min_le_left 1 _
  obtain ⟨g, hg_cont, hg_supp, hg_mean, hfg_l2⟩ :=
    exists_meanZero_compactSupport_l2_approx h hfbar_bm hfbar_mean (sq_pos_of_pos hr_pos)
  have hg_bm : IsBoundedMeasurable g :=
    (diffusionPoissonSol_properties h hg_cont hg_supp hg_mean).1
  have hg_clt := tendstoInDistribution_diffusionTimeAvg_compactSupport_seq h hP
    hg_cont hg_supp hg_mean hu_seq
  have hg_cf := hg_clt.tendsto_charFun ξ
  rw [Metric.tendsto_nhds] at hg_cf
  let V_g : ℝ := diffusionAsympVarSq b a g
  have hVg_nn : 0 ≤ V_g := h.diffusionAsympVarSq_nonneg g
  let v_g : ℝ≥0 := Real.toNNReal V_g
  have hvg_coe : (v_g : ℝ) = V_g := Real.coe_toNNReal V_g hVg_nn
  have hcent_sub : diffusionCenteredObs b a (f - g) = fbar - g := by
    ext x
    simp only [fbar, diffusionCenteredObs_apply, Pi.sub_apply]
    rw [integral_sub hf.integrable_finite hg_bm.integrable_finite, hg_mean, sub_zero]
    ring
  have hV_diff : |V_g - V_f| ≤
      2 * Real.sqrt (2 * C_P) * (Real.sqrt V_f + 1) * r + 2 * C_P * r := by
    have hV_sub_sq : diffusionAsympVarSq b a (f - g) ≤ 2 * C_P * r ^ 2 := by
      have h1 := diffusionAsympVarSq_le_two_mul_poincare h (hf.sub hg_bm)
      rw [hcent_sub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hfg_l2 (by positivity))
    have hV_sub : diffusionAsympVar b a (f - g) ≤ Real.sqrt (2 * C_P) * r := by
      rw [diffusionAsympVar_def, ← Real.sqrt_sq hr_pos.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hV_sub_sq
    have htri1 : diffusionAsympVar b a f ≤
        diffusionAsympVar b a g + diffusionAsympVar b a (f - g) :=
      calc diffusionAsympVar b a f
          = diffusionAsympVar b a (g + (f - g)) := congrArg _ (by ext x; simp)
        _ ≤ diffusionAsympVar b a g + diffusionAsympVar b a (f - g) :=
            diffusionAsympVar_add_le h hg_bm (hf.sub hg_bm)
    have htri2 : diffusionAsympVar b a g ≤
        diffusionAsympVar b a f + diffusionAsympVar b a (f - g) :=
      calc diffusionAsympVar b a g
          = diffusionAsympVar b a (f + (g - f)) := congrArg _ (by ext x; simp)
        _ ≤ diffusionAsympVar b a f + diffusionAsympVar b a (g - f) :=
            diffusionAsympVar_add_le h hf (hg_bm.sub hf)
        _ = diffusionAsympVar b a f + diffusionAsympVar b a (f - g) := by
            rw [show g - f = (-1 : ℝ) • (f - g) by ext x; simp,
              diffusionAsympVar_smul, abs_neg, abs_one, one_mul]
    let sf := diffusionAsympVar b a f
    let sg := diffusionAsympVar b a g
    have hsf_eq : sf = Real.sqrt V_f := rfl
    have hsg_sq : sg ^ 2 = V_g := Real.sq_sqrt hVg_nn
    have hsf_sq : sf ^ 2 = V_f := Real.sq_sqrt hVf_nn
    have habs_s : |sg - sf| ≤ Real.sqrt (2 * C_P) * r :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hsg_le : sg ≤ sf + Real.sqrt (2 * C_P) * r := by linarith [(abs_le.mp habs_s).2]
    have hprod : |V_g - V_f| = |sg - sf| * (sg + sf) := by
      rw [← hsg_sq, ← hsf_sq, show sg ^ 2 - sf ^ 2 = (sg - sf) * (sg + sf) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (diffusionAsympVar_nonneg b a g)
          (diffusionAsympVar_nonneg b a f))]
    rw [hprod]
    have hsum_le : sg + sf ≤ 2 * Real.sqrt V_f + Real.sqrt (2 * C_P) * r := by
      rw [← hsf_eq]; linarith
    have hr2_le : r ^ 2 ≤ r := by nlinarith
    calc |sg - sf| * (sg + sf)
        ≤ (Real.sqrt (2 * C_P) * r) * (2 * Real.sqrt V_f + Real.sqrt (2 * C_P) * r) :=
          mul_le_mul habs_s hsum_le (add_nonneg (diffusionAsympVar_nonneg _ _ _)
            (diffusionAsympVar_nonneg _ _ _)) (by positivity)
      _ = 2 * Real.sqrt (2 * C_P) * Real.sqrt V_f * r +
            (Real.sqrt (2 * C_P)) ^ 2 * r ^ 2 := by ring
      _ = 2 * Real.sqrt (2 * C_P) * Real.sqrt V_f * r + 2 * C_P * r ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
      _ ≤ 2 * Real.sqrt (2 * C_P) * (Real.sqrt V_f + 1) * r + 2 * C_P * r := by
          nlinarith [Real.sqrt_nonneg (2 * C_P)]
  have hlim_dist : dist (charFun ((gaussianReal 0 v_g).map id) ξ)
      (charFun ((gaussianReal 0 v_f).map id) ξ) < ε / 3 := by
    rw [Measure.map_id, Measure.map_id, charFun_gaussianReal, charFun_gaussianReal,
      Complex.dist_eq]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hvg_coe, hvf_coe]
    have hreal : Complex.exp (-((V_g : ℂ) * (ξ : ℂ) ^ 2 / 2)) -
        Complex.exp (-((V_f : ℂ) * (ξ : ℂ) ^ 2 / 2)) =
        ((Real.exp (-(V_g * ξ ^ 2 / 2)) - Real.exp (-(V_f * ξ ^ 2 / 2)) : ℝ) : ℂ) := by
      push_cast; ring_nf
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hexp_lip := abs_exp_neg_sub_le (a₁ := V_g * ξ ^ 2 / 2) (a₂ := V_f * ξ ^ 2 / 2)
      (by positivity) (by positivity)
    have hsub_eq : |V_g * ξ ^ 2 / 2 - V_f * ξ ^ 2 / 2| = (ξ ^ 2 / 2) * |V_g - V_f| := by
      rw [show V_g * ξ ^ 2 / 2 - V_f * ξ ^ 2 / 2 = (ξ ^ 2 / 2) * (V_g - V_f) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |Real.exp (-(V_g * ξ ^ 2 / 2)) - Real.exp (-(V_f * ξ ^ 2 / 2))| < K₂ * r := by
      calc |Real.exp (-(V_g * ξ ^ 2 / 2)) - Real.exp (-(V_f * ξ ^ 2 / 2))|
          ≤ (ξ ^ 2 / 2) * |V_g - V_f| := hexp_lip.trans_eq hsub_eq
        _ ≤ (ξ ^ 2 / 2) *
              (2 * Real.sqrt (2 * C_P) * (Real.sqrt V_f + 1) * r + 2 * C_P * r) :=
            mul_le_mul_of_nonneg_left hV_diff (by positivity)
        _ < K₂ * r := by
            have hpos_AB : 0 ≤ (2 * Real.sqrt (2 * C_P) * (Real.sqrt V_f + 1) + 2 * C_P) * r := by
              positivity
            have hid : K₂ * r - (ξ ^ 2 / 2) *
                (2 * Real.sqrt (2 * C_P) * (Real.sqrt V_f + 1) * r + 2 * C_P * r) =
                (2 * Real.sqrt (2 * C_P) * (Real.sqrt V_f + 1) + 2 * C_P) * r + r := by
              dsimp only [K₂]; ring
            linarith
    have hr_K₂ : K₂ * r ≤ ε / 3 := by
      have hle : r ≤ ε / (3 * K₂) := (min_le_right _ _).trans (min_le_right _ _)
      calc K₂ * r ≤ K₂ * (ε / (3 * K₂)) := mul_le_mul_of_nonneg_left hle hK₂_pos.le
        _ = ε / 3 := by field_simp [hK₂_pos.ne']
    exact h1.trans_le hr_K₂
  filter_upwards [hu_seq.eventually_ge_atTop 1, hg_cf (ε / 3) (by positivity)] with n hn1 hng
  have ht_pos : 0 < u_seq n := zero_lt_one.trans_le hn1
  let Xf : C(ℝ≥0, ℝ) → ℝ := diffusionTimeAvg b a f (u_seq n)
  let Xg : C(ℝ≥0, ℝ) → ℝ := diffusionTimeAvg b a g (u_seq n)
  have hXf_meas : Measurable Xf := measurable_diffusionTimeAvg b a hf.measurable (u_seq n)
  have hXg_meas : Measurable Xg := measurable_diffusionTimeAvg b a hg_cont.measurable (u_seq n)
  have hcexp_int : ∀ {X₀ : C(ℝ≥0, ℝ) → ℝ}, Measurable X₀ →
      Integrable (fun ω ↦ Complex.exp ((ξ : ℂ) * (X₀ ω : ℂ) * Complex.I)) Q :=
    fun {X₀} hXm ↦ Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).measurable.comp hXm).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [show (ξ : ℂ) * (X₀ ω : ℂ) * Complex.I =
            ((ξ * X₀ ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have hcf_diff : dist (charFun (Q.map Xf) ξ) (charFun (Q.map Xg) ξ) < ε / 3 := by
    rw [Complex.dist_eq, charFun_apply_real, charFun_apply_real,
      integral_map hXf_meas.aemeasurable (by fun_prop),
      integral_map hXg_meas.aemeasurable (by fun_prop),
      ← integral_sub (hcexp_int hXf_meas) (hcexp_int hXg_meas)]
    have hdiff_mem : MemLp (Xf - Xg) 2 Q :=
      (memLp_diffusionTimeAvg hf (u_seq n) 2).sub (memLp_diffusionTimeAvg hg_bm (u_seq n) 2)
    have habs_mem : MemLp (fun ω ↦ |Xf ω - Xg ω|) 2 Q := hdiff_mem.abs
    have hnorm_le : ‖∫ ω, (Complex.exp ((ξ : ℂ) * (Xf ω : ℂ) * Complex.I) -
        Complex.exp ((ξ : ℂ) * (Xg ω : ℂ) * Complex.I)) ∂Q‖ ≤
        |ξ| * ∫ ω, |Xf ω - Xg ω| ∂Q := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono ((hcexp_int hXf_meas).sub (hcexp_int hXg_meas)).norm
        ((habs_mem.integrable one_le_two).const_mul |ξ|) fun ω ↦ ?_
      dsimp only
      rw [show (ξ : ℂ) * (Xf ω : ℂ) * Complex.I =
          ((ξ * Xf ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (ξ : ℂ) * (Xg ω : ℂ) * Complex.I =
          ((ξ * Xg ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact (norm_cexp_mul_I_sub_le (ξ * Xf ω) (ξ * Xg ω)).trans_eq
        (by rw [← mul_sub, abs_mul])
    have hZ_sub : ∀ ω : C(ℝ≥0, ℝ), Xf ω - Xg ω =
        (Real.sqrt (u_seq n))⁻¹ * ∫ s in (0 : ℝ)..(u_seq n), (fbar - g) (ω s.toNNReal) :=
      fun ω ↦ by
        change (diffusionTimeAvg b a f (u_seq n) - diffusionTimeAvg b a g (u_seq n)) ω = _
        rw [← diffusionTimeAvg_sub b a hf hg_bm (u_seq n), diffusionTimeAvg_apply, hcent_sub]
    have hL2_Z : ∫ ω, (Xf ω - Xg ω) ^ 2 ∂Q ≤ (8 * C_P ^ 2 + 4 * C_P) * r ^ 2 := by
      have hmean_sub : ∫ x, (fbar - g) x ∂π = 0 := by
        rw [Pi.sub_def, integral_sub hfbar_bm.integrable_finite hg_bm.integrable_finite,
          hfbar_mean, hg_mean, sub_self]
      have htime := integral_sq_timeIntegral_meanZero_le h hP
        (hfbar_bm.sub hg_bm) hmean_sub ht_pos.le
      have hpull : ∫ ω, (Xf ω - Xg ω) ^ 2 ∂Q =
          (u_seq n)⁻¹ * ∫ ω, (∫ s in (0 : ℝ)..(u_seq n), (fbar - g) (ω s.toNNReal)) ^ 2 ∂Q := by
        have heq : (fun ω ↦ (Xf ω - Xg ω) ^ 2) = fun ω ↦
            (u_seq n)⁻¹ * (∫ s in (0 : ℝ)..(u_seq n), (fbar - g) (ω s.toNNReal)) ^ 2 := by
          ext ω
          rw [hZ_sub ω, mul_pow, inv_pow, Real.sq_sqrt ht_pos.le]
        rw [heq, integral_const_mul]
      rw [hpull]
      have h1 : (u_seq n)⁻¹ * ((8 * C_P ^ 2 + 4 * C_P * u_seq n) *
          ∫ x, ((fbar - g) x) ^ 2 ∂π) ≤
          (8 * C_P ^ 2 + 4 * C_P) * ∫ x, ((fbar - g) x) ^ 2 ∂π := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_
          (integral_nonneg fun x ↦ sq_nonneg ((fbar - g) x))
        rw [inv_mul_le_iff₀ ht_pos]
        nlinarith [sq_nonneg C_P, hCP_pos.le]
      exact (mul_le_mul_of_nonneg_left htime (by positivity)).trans
        (h1.trans (mul_le_mul_of_nonneg_left hfg_l2 (by positivity)))
    have hL1_Z : ∫ ω, |Xf ω - Xg ω| ∂Q ≤ Real.sqrt (8 * C_P ^ 2 + 4 * C_P) * r := by
      have hvar := variance_nonneg (fun ω ↦ |Xf ω - Xg ω|) Q
      rw [variance_eq_sub habs_mem] at hvar
      have hsq_eq : ∫ ω, ((fun ω' ↦ |Xf ω' - Xg ω'|) ^ 2) ω ∂Q =
          ∫ ω, (Xf ω - Xg ω) ^ 2 ∂Q :=
        integral_congr_ae (.of_forall fun _ ↦ sq_abs _)
      rw [hsq_eq] at hvar
      have hsq_le : (∫ ω, |Xf ω - Xg ω| ∂Q) ^ 2 ≤ (8 * C_P ^ 2 + 4 * C_P) * r ^ 2 := by
        linarith
      have hnn_int : 0 ≤ ∫ ω, |Xf ω - Xg ω| ∂Q := integral_nonneg fun _ ↦ abs_nonneg _
      rw [← Real.sqrt_sq hnn_int, ← Real.sqrt_sq hr_pos.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hsq_le
    have hstep1 : |ξ| * ∫ ω, |Xf ω - Xg ω| ∂Q < K₁ * r := by
      calc |ξ| * ∫ ω, |Xf ω - Xg ω| ∂Q
          ≤ |ξ| * (Real.sqrt (8 * C_P ^ 2 + 4 * C_P) * r) :=
            mul_le_mul_of_nonneg_left hL1_Z (abs_nonneg ξ)
        _ < K₁ * r := by dsimp only [K₁]; nlinarith [hr_pos]
    have hr_K₁ : K₁ * r ≤ ε / 3 := by
      have hle : r ≤ ε / (3 * K₁) := (min_le_right _ _).trans (min_le_left _ _)
      calc K₁ * r ≤ K₁ * (ε / (3 * K₁)) := mul_le_mul_of_nonneg_left hle hK₁_pos.le
        _ = ε / 3 := by field_simp [hK₁_pos.ne']
    exact (hnorm_le.trans_lt hstep1).trans_le hr_K₁
  calc dist (charFun (Q.map Xf) ξ) (charFun ((gaussianReal 0 v_f).map id) ξ)
      ≤ dist (charFun (Q.map Xf) ξ) (charFun (Q.map Xg) ξ) +
          dist (charFun (Q.map Xg) ξ) (charFun ((gaussianReal 0 v_g).map id) ξ) +
          dist (charFun ((gaussianReal 0 v_g).map id) ξ)
            (charFun ((gaussianReal 0 v_f).map id) ξ) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hcf_diff hng) hlim_dist
    _ = ε := by ring

end SequentialAndGeneralCLT

/-! ### 1. Additive-functional CLT and corollaries -/

section AdditiveCLTMegatheorem

/-- **Additive-functional central limit theorem** (van der Vaart–van Zanten 2005 *Ann. Probab.*
33(4), 1422–1451): for ergodic one-dimensional diffusion coefficients `(b, σ)`, a reversible
diffusion path family `P`, and any bounded measurable observable `f : ℝ → ℝ`, the normalized
centered additive time average `diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t` converges in distribution
as `t → ∞` under `stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P` to the centered Gaussian law
`gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f))`. -/
theorem tendstoInDistribution_diffusionTimeAvg_gaussian
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) :
    @TendstoInDistribution ℝ ℝ ℝ (fun _ ↦ C(ℝ≥0, ℝ)) _ _ _ _ _
      (diffusionTimeAvg b (fun y ↦ σ y ^ 2) f) atTop id
      (fun _ ↦ stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P)
      (fun _ ↦ h.isProbabilityMeasure_stationaryDiffusionPathLaw hP.isMarkovPathLawFamily)
      (gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f)))
      inferInstance := by
  have : IsProbabilityMeasure (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) :=
    h.isProbabilityMeasure_stationaryDiffusionPathLaw hP.isMarkovPathLawFamily
  rw [tendstoInDistribution_iff_forall_seq_tendsto
    (fun t ↦ aemeasurable_diffusionTimeAvg b (fun y ↦ σ y ^ 2) hf.measurable t _)
    aemeasurable_id]
  exact fun _ hu ↦ tendstoInDistribution_diffusionTimeAvg_seq h hP hf hu

/-- **Scaled chi-square limit**: under the assumptions of
`ProbabilityTheory.tendstoInDistribution_diffusionTimeAvg_gaussian`, the squared normalized time
average `ω ↦ (diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t ω) ^ 2` converges in distribution as
`t → ∞` to `y ↦ y ^ 2` pushed forward from
`gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f))`. -/
theorem tendstoInDistribution_diffusionTimeAvg_sq_chiSq
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) :
    @TendstoInDistribution ℝ ℝ ℝ (fun _ ↦ C(ℝ≥0, ℝ)) _ _ _ _ _
      (fun t ω ↦ diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t ω ^ 2) atTop (fun y : ℝ ↦ y ^ 2)
      (fun _ ↦ stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P)
      (fun _ ↦ h.isProbabilityMeasure_stationaryDiffusionPathLaw hP.isMarkovPathLawFamily)
      (gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f)))
      inferInstance := by
  have : IsProbabilityMeasure (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) :=
    h.isProbabilityMeasure_stationaryDiffusionPathLaw hP.isMarkovPathLawFamily
  exact (tendstoInDistribution_diffusionTimeAvg_gaussian h hP hf).continuous_comp
    (g := fun y : ℝ ↦ y ^ 2) (continuous_pow 2)

/-- **Weak convergence on bounded continuous test functions**: for every bounded continuous function
`φ : ℝ →ᵇ ℝ`, the stationary expectation of `φ ∘ diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t`
converges as `t → ∞` to the corresponding centered Gaussian expectation. -/
theorem tendsto_integral_boundedContinuous_diffusionTimeAvg
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsReversibleDiffusionPathFamily b σ P)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) (φ : ℝ →ᵇ ℝ) :
    Tendsto
      (fun t : ℝ ↦ ∫ ω, φ (diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t ω)
        ∂(stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P))
      atTop
      (𝓝 (∫ y, φ y
        ∂(gaussianReal 0 (Real.toNNReal (diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f))))) := by
  have : IsProbabilityMeasure (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) :=
    h.isProbabilityMeasure_stationaryDiffusionPathLaw hP.isMarkovPathLawFamily
  have hclt := tendstoInDistribution_diffusionTimeAvg_gaussian h hP hf
  have hiff := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt φ
  simpa only [id_eq] using hiff

end AdditiveCLTMegatheorem

/-! ### 2. Constant-observable and non-ergodic separation checks -/

section StandardWitnesses

/-- **Constant-observable CLT (standard Lean axioms)**: for any coefficients `(b, a)` with
probability invariant measure, any path law family `P` whose `stationaryDiffusionPathLaw` is a
probability measure, and any constant observable `fun _ ↦ c`, `diffusionTimeAvg b a (fun _ ↦ c) t`
converges in distribution as `t → ∞` to the degenerate Gaussian `gaussianReal 0 0`. -/
theorem tendstoInDistribution_diffusionTimeAvg_const (b a : ℝ → ℝ)
    (P : ℝ → Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure (diffusionInvariantMeasure b a)]
    (hprob : IsProbabilityMeasure (stationaryDiffusionPathLaw b a P)) (c : ℝ) :
    @TendstoInDistribution ℝ ℝ ℝ (fun _ ↦ C(ℝ≥0, ℝ)) _ _ _ _ _
      (diffusionTimeAvg b a (fun _ ↦ c)) atTop id
      (fun _ ↦ stationaryDiffusionPathLaw b a P) (fun _ ↦ hprob)
      (gaussianReal 0 0) inferInstance := by
  have hzero : ∀ t : ℝ, diffusionTimeAvg b a (fun _ ↦ c) t = fun _ ↦ 0 :=
    fun t ↦ diffusionTimeAvg_const b a c t
  refine ⟨fun t ↦ aemeasurable_diffusionTimeAvg b a measurable_const t _,
    measurable_id.aemeasurable, ?_⟩
  have hmap : ∀ t : ℝ, (stationaryDiffusionPathLaw b a P).map
      (diffusionTimeAvg b a (fun _ ↦ c) t) = Measure.dirac 0 := fun t ↦ by
    rw [hzero t, Measure.map_const, hprob.measure_univ, one_smul]
  have hfun :
      (fun t : ℝ ↦ (⟨(stationaryDiffusionPathLaw b a P).map
          (diffusionTimeAvg b a (fun _ ↦ c) t), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun _ ↦ ⟨Measure.dirac 0, inferInstance⟩ := by
    ext t s
    simp [hmap t]
  have htarget :
      (⟨(gaussianReal 0 0).map (id : ℝ → ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨Measure.dirac 0, inferInstance⟩ := by
    ext s
    simp [gaussianReal_zero_var]
  rw [hfun, htarget]
  exact tendsto_const_nhds

/-- **Zero asymptotic variance for constant observables (standard Lean axioms)**: for any ergodic
diffusion coefficients `(b, σ)` and constant `c : ℝ`, `diffusionAsympVarSq` vanishes. -/
theorem diffusionAsympVarSq_const_eq_zero {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (c : ℝ) :
    diffusionAsympVarSq b (fun y ↦ σ y ^ 2) (fun _ ↦ c) = 0 := by
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  rw [diffusionAsympVarSq_def]
  have hcent : diffusionCenteredObs b (fun y ↦ σ y ^ 2) (fun _ ↦ c) = 0 :=
    diffusionCenteredObs_const b (fun y ↦ σ y ^ 2) c
  have htail : ∀ x, diffusionTailIntegral b (fun y ↦ σ y ^ 2) (fun _ ↦ c) x = 0 := fun x ↦ by
    rw [diffusionTailIntegral_apply, hcent]
    simp
  simp [htail]

/-- **Brownian non-ergodic separation (standard Lean axioms)**: zero-drift unit-volatility
Brownian coefficients `(0, 1)` cannot satisfy both `IsErgodicDiffusionCoeff` and
`IsReversibleDiffusionPathFamily` for any continuous-path law family `P`. -/
theorem not_ergodic_and_reversibleDiffusionPathFamily_zero_drift
    (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    ¬ (IsErgodicDiffusionCoeff (0 : ℝ → ℝ) (fun _ ↦ 1) ∧
      IsReversibleDiffusionPathFamily (0 : ℝ → ℝ) (fun _ ↦ 1) P) :=
  fun h ↦ not_isErgodicDiffusionCoeff_zero_drift h.1

end StandardWitnesses

end ProbabilityTheory
