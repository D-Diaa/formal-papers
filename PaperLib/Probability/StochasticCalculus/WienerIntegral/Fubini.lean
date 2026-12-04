module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Stochastic Fubini, Fractional Wiener Integrals, Time Delays, and $L^2$ Gaussian Closure

Extends `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2` under standard Lean axioms with
Bochner/kernel stochastic Fubini in `Lp ℝ 2 P`, Riemann–Liouville fractional stochastic Fubini and
time-reversal Gaussian laws, $L^2$-closure of mutual independence and orthogonality of Wiener
integrals, time-delayed pre-Brownian motions, and $L^2$-closure of Gaussian laws/processes/series.

## Main declarations

* `integrable_toLp_timeMeasure`, `memLp_integral_kernel_timeMeasure`,
  `integral_toLp_timeMeasure_eq`, `IsPreBrownianReal.integral_wienerIntegralL2_eq`,
  `IsPreBrownianReal.integral_wienerIntegralL2_kernel_eq`: Bochner and kernel stochastic Fubini.
* `memLp_riemannLiouvilleIntegral_kernel`, `riemannLiouvilleIntegral_wienerIntegralL2_eq`,
  `hasLaw_wienerIntegralL2_timeReversal`, `map_wienerIntegralL2_timeReversal`: fractional/reversal.
* `iIndepFun_of_tendsto_L2`, `iIndepFun.wienerIntegralL2`, `IndepFun.indepFun_wienerIntegralL2`,
  `IndepFun.inner_wienerIntegralL2_eq_zero`: independence and orthogonality of Wiener integrals.
* `timeDelayedProcess`, `isGaussianProcess_timeDelayedProcess`, `covariance_timeDelayedProcess`:
  time-delayed pre-Brownian motion.
* `hasGaussianLaw_of_tendsto_L2`, `isGaussianProcess_of_tendsto_L2`,
  `HasGaussianLaw.of_tendsto_tsum_L2`, `IsGaussianProcess.of_hasSum_L2`,
  `HasGaussianLaw.of_hasSum_L2`: $L^2$-closure of Gaussian laws, processes, and series.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Deterministic $L^2(\mathrm{timeMeasure}\,T)$ Bochner–kernel lemmas and stochastic Fubini -/

section StochasticFubini
variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  [MeasurableSpace S] {μ : Measure S}

private lemma norm_toLp_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])

private lemma norm_toLp_eq_rpow_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ = (∫ x, (f x) ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  rw [← norm_toLp_sq_eq_integral_sq hf, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

private lemma inner_indicatorConstLp_one (T : ℝ≥0) {A : Set ℝ≥0} (hA : MeasurableSet A)
    (f : Lp ℝ 2 (timeMeasure T)) :
    ⟪indicatorConstLp (μ := timeMeasure T) 2 hA (measure_ne_top _ _) (1 : ℝ), f⟫_ℝ =
      ∫ r in A, f r ∂timeMeasure T := by
  rw [L2.inner_def, ← integral_indicator hA]
  exact integral_congr_ae ((indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hA)
    (hμs := measure_ne_top _ _) (c := (1 : ℝ))).mono fun r hr ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hr]; by_cases hrA : r ∈ A <;> simp [hrA])

section KernelFubini
variable (T : ℝ≥0) {K : S → ℝ≥0 → ℝ}
  (hKm : AEStronglyMeasurable (Function.uncurry K) (μ.prod (timeMeasure T)))
  (hK : ∀ s, MemLp (K s) 2 (timeMeasure T))
  (hint : Integrable (fun s ↦ (∫ r, (K s r) ^ 2 ∂timeMeasure T) ^ (1 / 2 : ℝ)) μ)
include hKm hK hint

/-- A measurable kernel `K : S → ℝ≥0 → ℝ` with integrable slice $L^2$ norms defines a
Bochner-integrable map `s ↦ (hK s).toLp (K s)` into `Lp ℝ 2 (timeMeasure T)`. -/
theorem integrable_toLp_timeMeasure : Integrable (fun s ↦ (hK s).toLp (K s)) μ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 2 (timeMeasure T)) := inferInstance
  have hmeas : AEStronglyMeasurable (fun s ↦ (hK s).toLp (K s)) μ :=
    (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).mpr fun v ↦
      (hKm.mul (Lp.aestronglyMeasurable v).comp_snd).integral_prod_right'.congr
        (ae_of_all _ fun s ↦ by
          dsimp only; rw [L2.inner_def]
          exact integral_congr_ae ((hK s).coeFn_toLp.mono fun _ hr ↦ by
            dsimp only [Function.uncurry_apply_pair, Pi.mul_apply]
            rw [hr, RCLike.inner_apply, conj_trivial]))
  exact hint.mono' hmeas (ae_of_all _ fun s ↦ by rw [norm_toLp_eq_rpow_integral_sq (hK s)])

private lemma integrable_uncurry_timeMeasure :
    Integrable (Function.uncurry K) (μ.prod (timeMeasure T)) := by
  refine ⟨hKm, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [lintegral_prod _ hKm.eNorm]
  have hstep : ∀ s, ∫⁻ r, ‖K s r‖ₑ ∂timeMeasure T ≤
      ENNReal.ofReal ((∫ r, (K s r) ^ 2 ∂timeMeasure T) ^ (1 / 2 : ℝ)) *
        (T : ℝ≥0∞) ^ (1 / 2 : ℝ) := fun s ↦ by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      one_le_two (hK s).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm (hK s).aestronglyMeasurable, timeMeasure_univ,
      ← eLpNorm_congr_ae (hK s).coeFn_toLp, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      ← Lp.norm_def, norm_toLp_eq_rpow_integral_sq (hK s)] at h1
    simpa only [show (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
      using h1
  refine (lintegral_mono hstep).trans_lt ?_
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)]
  exact ENNReal.mul_lt_top (lt_of_le_of_lt (lintegral_mono fun s ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)])
      (hasFiniteIntegral_iff_eNorm.mp hint.hasFiniteIntegral))
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)

private lemma coeFn_integral_toLp_timeMeasure [SFinite μ] :
    ⇑(∫ s, (hK s).toLp (K s) ∂μ) =ᵐ[timeMeasure T] fun r ↦ ∫ s, K s r ∂μ := by
  set G : Lp ℝ 2 (timeMeasure T) := ∫ s, (hK s).toLp (K s) ∂μ
  have hprod := integrable_uncurry_timeMeasure T hKm hK hint
  refine ((Lp.memLp G).integrable one_le_two).ae_eq_of_forall_setIntegral_eq _ _
    hprod.integral_prod_right fun A hA _ ↦ ?_
  let v : Lp ℝ 2 (timeMeasure T) := indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℝ)
  have hinner_K (s : S) : ⟪v, (hK s).toLp (K s)⟫_ℝ = ∫ r in A, K s r ∂timeMeasure T :=
    (inner_indicatorConstLp_one T hA _).trans
      (setIntegral_congr_ae hA ((hK s).coeFn_toLp.mono fun _ hr _ ↦ hr))
  have hswap : ∫ s, (∫ r in A, K s r ∂timeMeasure T) ∂μ =
      ∫ r in A, (∫ s, K s r ∂μ) ∂timeMeasure T := by
    simp_rw [← integral_indicator hA]
    refine (integral_integral_swap ((show (Function.uncurry fun s r ↦ A.indicator (K s) r) =
      (Set.univ ×ˢ A).indicator (Function.uncurry K) from by
        ext ⟨s, r⟩; by_cases hrA : r ∈ A <;> simp [hrA]) ▸
      hprod.indicator (MeasurableSet.univ.prod hA))).trans ?_
    exact integral_congr_ae (ae_of_all _ fun r ↦ by by_cases hrA : r ∈ A <;> simp [hrA])
  rw [← inner_indicatorConstLp_one T hA G, ← hswap]
  simpa only [innerSL_apply_apply, hinner_K] using
    ((innerSL ℝ v).integral_comp_comm (integrable_toLp_timeMeasure T hKm hK hint)).symm

/-- Minkowski's integral inequality in `L²(timeMeasure T)`. -/
theorem memLp_integral_kernel_timeMeasure [SFinite μ] :
    MemLp (fun r ↦ ∫ s, K s r ∂μ) 2 (timeMeasure T) :=
  (Lp.memLp (∫ s, (hK s).toLp (K s) ∂μ)).ae_eq (coeFn_integral_toLp_timeMeasure T hKm hK hint)

/-- The Bochner integral of slice classes `(hK s).toLp (K s)` equals the `L²` class of the
pointwise integral `r ↦ ∫ s, K s r ∂μ`. -/
theorem integral_toLp_timeMeasure_eq [SFinite μ] :
    (∫ s, (hK s).toLp (K s) ∂μ) =
      (memLp_integral_kernel_timeMeasure T hKm hK hint).toLp (fun r ↦ ∫ s, K s r ∂μ) :=
  Lp.ext ((coeFn_integral_toLp_timeMeasure T hKm hK hint).trans
    (memLp_integral_kernel_timeMeasure T hKm hK hint).coeFn_toLp.symm)

omit hKm hK hint in
/-- **Abstract stochastic Fubini theorem**: Bochner integration commutes with
`hB.wienerIntegralL2 T`. -/
theorem IsPreBrownianReal.integral_wienerIntegralL2_eq (hB : IsPreBrownianReal B P)
    {F : S → Lp ℝ 2 (timeMeasure T)} (hF : Integrable F μ) :
    (∫ s, hB.wienerIntegralL2 T (F s) ∂μ) = hB.wienerIntegralL2 T (∫ s, F s ∂μ) := by
  simpa only [LinearIsometry.coe_toContinuousLinearMap] using
    (hB.wienerIntegralL2 T).toContinuousLinearMap.integral_comp_comm hF

/-- **Kernel stochastic Fubini theorem**: integrating
`s ↦ hB.wienerIntegralL2 T ((hK s).toLp (K s))` over `(S, μ)` in `Lp ℝ 2 P` equals the Wiener
integral of `r ↦ ∫ s, K s r ∂μ`. -/
theorem IsPreBrownianReal.integral_wienerIntegralL2_kernel_eq [SFinite μ]
    (hB : IsPreBrownianReal B P) :
    (∫ s, hB.wienerIntegralL2 T ((hK s).toLp (K s)) ∂μ) =
      hB.wienerIntegralL2 T
        ((memLp_integral_kernel_timeMeasure T hKm hK hint).toLp (fun r ↦ ∫ s, K s r ∂μ)) := by
  rw [hB.integral_wienerIntegralL2_eq T (integrable_toLp_timeMeasure T hKm hK hint),
    integral_toLp_timeMeasure_eq T hKm hK hint]

end KernelFubini
end StochasticFubini

/-! ### Riemann–Liouville fractional stochastic Fubini and time-reversal law equality -/

section RiemannLiouvilleAndTimeReversal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma measurePreserving_coe_timeMeasure_Ioo {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure t.toNNReal) (volume.restrict (Ioo 0 t)) := by
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  have hsub : Ioc (0 : ℝ) (t.toNNReal : ℝ) ⊆ Ici (0 : ℝ) := fun _ hu ↦ mem_Ici.mpr hu.1.le
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub,
    Real.coe_toNNReal t ht, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- Pulling back along `NNReal.toReal` preserves `MemLp · 2` on `(0, t)`. -/
theorem memLp_timeMeasure_iff_memLp_Ioo {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ} :
    MemLp (fun r : ℝ≥0 ↦ g (r : ℝ)) 2 (timeMeasure t.toNNReal) ↔
      MemLp g 2 (volume.restrict (Ioo 0 t)) := by
  rw [← (measurePreserving_coe_timeMeasure_Ioo ht).map_eq]
  exact NNReal.isClosedEmbedding_coe.measurableEmbedding.memLp_map_measure_iff.symm

/-- An `AEStronglyMeasurable` function with integrable square on `Ioo 0 s` (`0 ≤ s ≤ t`) yields a
Volterra slice `(Ioc 0 s).indicator g` in `MemLp · 2 (timeMeasure t.toNNReal)`. -/
theorem memLp_indicator_Ioc_timeMeasure_of_integrableOn_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g (volume.restrict (Ioo 0 s)))
    (hgsq : IntegrableOn (fun r ↦ (g r) ^ 2) (Ioo 0 s)) :
    MemLp (fun r : ℝ≥0 ↦ (Ioc (0 : ℝ) s).indicator g (r : ℝ)) 2 (timeMeasure t.toNNReal) := by
  rw [memLp_timeMeasure_iff_memLp_Ioo (hs.trans hst),
    memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioc,
    Measure.restrict_congr_set ((Ioo_ae_eq_Ioc.symm.inter .rfl).trans
      (by rw [inter_eq_left.mpr (Ioo_subset_Ioo_right hst)]))]
  exact (memLp_two_iff_integrable_sq hgm).mpr hgsq

private def rlKernel (α t : ℝ) (Υ : ℝ → ℝ → ℝ) (s : ℝ) (r : ℝ≥0) : ℝ :=
  if s ∈ Ioo 0 t then ((t - s) ^ (α - 1) / Real.Gamma α) * (Ioc (0 : ℝ) s).indicator (Υ s) (r : ℝ)
  else 0

private lemma ae_eq_riemannLiouvilleIntegral_kernel {α t : ℝ} (ht : 0 < t) {Υ : ℝ → ℝ → ℝ} :
    (fun r : ℝ≥0 ↦ ∫ s in Ioo 0 t, rlKernel α t Υ s r) =ᵐ[timeMeasure t.toNNReal]
      fun r : ℝ≥0 ↦ riemannLiouvilleIntegral α (r : ℝ) (fun s ↦ Υ s (r : ℝ)) t := by
  filter_upwards [(measurePreserving_coe_timeMeasure_Ioo ht.le).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioo)] with r hr
  rw [riemannLiouvilleIntegral_def, setIntegral_congr_fun (g := (Ici (r : ℝ)).indicator
      (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * Υ s (r : ℝ))) measurableSet_Ioo (fun s hs ↦ by
        by_cases hrs : (r : ℝ) ≤ s
        · simp [rlKernel, hs, hrs, hr.1]
        · simp [rlKernel, hs, hrs, show (r : ℝ) ∉ Ioc (0 : ℝ) s from fun h ↦ hrs h.2]),
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    show Ici (r : ℝ) ∩ Ioo 0 t = Ico (r : ℝ) t from by
      ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans_le h1, h2⟩⟩,
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]; simp only [smul_eq_mul]

section RLFubini
variable {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {Υ : ℝ → ℝ → ℝ}
  (hΥm : AEStronglyMeasurable (Function.uncurry Υ)
    ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))))
  (hΥ_slice : ∀ s ∈ Ioo 0 t,
    MemLp (fun r : ℝ≥0 ↦ (Ioc (0 : ℝ) s).indicator (Υ s) (r : ℝ)) 2 (timeMeasure t.toNNReal))
  (hΥ_int : IntegrableOn
    (fun s ↦ (t - s) ^ (α - 1) * (∫ r in Ioo 0 s, (Υ s r) ^ 2) ^ (1 / 2 : ℝ)) (Ioo 0 t))
include hα ht hΥm hΥ_slice hΥ_int

private lemma rlKernel_hypotheses :
    AEStronglyMeasurable (Function.uncurry (rlKernel α t Υ))
        ((volume.restrict (Ioo 0 t)).prod (timeMeasure t.toNNReal)) ∧
      (∀ s, MemLp (rlKernel α t Υ s) 2 (timeMeasure t.toNNReal)) ∧
      Integrable (fun s ↦ (∫ r, (rlKernel α t Υ s r) ^ 2 ∂timeMeasure t.toNNReal) ^ (1 / 2 : ℝ))
        (volume.restrict (Ioo 0 t)) := by
  have hmp_r := measurePreserving_coe_timeMeasure_Ioo ht.le
  refine ⟨?_, fun s ↦ ?_, ?_⟩
  · have hset : MeasurableSet {p : ℝ × ℝ≥0 | (p.2 : ℝ) ∈ Ioc (0 : ℝ) p.1} :=
      (measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp measurable_snd))
        |>.inter (measurableSet_le (NNReal.continuous_coe.measurable.comp measurable_snd)
          measurable_fst)
    have hind : AEStronglyMeasurable
        (fun p : ℝ × ℝ≥0 ↦ (Ioc (0 : ℝ) p.1).indicator (Υ p.1) (p.2 : ℝ))
        ((volume.restrict (Ioo 0 t)).prod (timeMeasure t.toNNReal)) :=
      (show (fun p : ℝ × ℝ≥0 ↦ (Ioc (0 : ℝ) p.1).indicator (Υ p.1) (p.2 : ℝ)) =
        {p : ℝ × ℝ≥0 | (p.2 : ℝ) ∈ Ioc (0 : ℝ) p.1}.indicator (fun p ↦ Υ p.1 (p.2 : ℝ)) from by
          ext ⟨s, r⟩; by_cases h : (r : ℝ) ∈ Ioc (0 : ℝ) s <;>
            simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte]) ▸
        (hΥm.comp_measurePreserving
          ((MeasurePreserving.id (volume.restrict (Ioo 0 t))).prod hmp_r)).indicator hset
    exact (show Function.uncurry (rlKernel α t Υ) = (Ioo 0 t ×ˢ Set.univ).indicator
        (fun p : ℝ × ℝ≥0 ↦ ((t - p.1) ^ (α - 1) / Real.Gamma α) *
          (Ioc (0 : ℝ) p.1).indicator (Υ p.1) (p.2 : ℝ)) from by
      ext ⟨s, r⟩; by_cases hs : s ∈ Ioo 0 t <;> simp [rlKernel, hs]) ▸
      ((show Measurable (fun p : ℝ × ℝ≥0 ↦ (t - p.1) ^ (α - 1) / Real.Gamma α) by fun_prop)
        |>.aestronglyMeasurable.mul hind).indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  · by_cases hs : s ∈ Ioo 0 t
    · exact (show rlKernel α t Υ s = ((t - s) ^ (α - 1) / Real.Gamma α) •
        fun r : ℝ≥0 ↦ (Ioc (0 : ℝ) s).indicator (Υ s) (r : ℝ) from by ext r; simp [rlKernel, hs]) ▸
        (hΥ_slice s hs).const_smul _
    · exact (show rlKernel α t Υ s = 0 from by ext r; simp [rlKernel, hs]) ▸ MemLp.zero
  · refine (hΥ_int.const_mul (Real.Gamma α)⁻¹).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hc_pos : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.Gamma_pos_of_pos hα).le
    have hsq_eq : (∫ r, (rlKernel α t Υ s r) ^ 2 ∂timeMeasure t.toNNReal) =
        ((t - s) ^ (α - 1) / Real.Gamma α) ^ 2 * ∫ r in Ioo 0 s, (Υ s r) ^ 2 := by
      rw [show (fun r : ℝ≥0 ↦ (rlKernel α t Υ s r) ^ 2) = fun r : ℝ≥0 ↦
          ((t - s) ^ (α - 1) / Real.Gamma α) ^ 2 * ((Ioc (0 : ℝ) s).indicator (Υ s) (r : ℝ)) ^ 2
        from by ext r; simp [rlKernel, hs, mul_pow], integral_const_mul,
        hmp_r.integral_comp NNReal.isClosedEmbedding_coe.measurableEmbedding
          (fun u : ℝ ↦ ((Ioc (0 : ℝ) s).indicator (Υ s) u) ^ 2),
        show (fun u : ℝ ↦ ((Ioc (0 : ℝ) s).indicator (Υ s) u) ^ 2) =
          (Ioc (0 : ℝ) s).indicator (fun u ↦ (Υ s u) ^ 2) from by
            ext u; by_cases hu : u ∈ Ioc (0 : ℝ) s <;> simp [hu],
        integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc 0 s ⊆ Ioo 0 t from fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hs.2⟩),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    dsimp only
    rw [hsq_eq, Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hc_pos]; norm_num; ring

/-- For a Volterra kernel `Υ` satisfying the Riemann–Liouville $L^2$ integrability condition on
`(0, t)`, `r ↦ riemannLiouvilleIntegral α r (fun s ↦ Υ s r) t` lies in
`MemLp · 2 (timeMeasure t.toNNReal)`. -/
theorem memLp_riemannLiouvilleIntegral_kernel :
    MemLp (fun r : ℝ≥0 ↦ riemannLiouvilleIntegral α (r : ℝ) (fun s ↦ Υ s (r : ℝ)) t) 2
      (timeMeasure t.toNNReal) := by
  obtain ⟨hKm, hK, hint⟩ := rlKernel_hypotheses hα ht hΥm hΥ_slice hΥ_int
  exact (memLp_integral_kernel_timeMeasure t.toNNReal hKm hK hint).ae_eq
    (ae_eq_riemannLiouvilleIntegral_kernel ht)

/-- **Riemann–Liouville fractional stochastic Fubini theorem**: applying `riemannLiouvilleIntegral`
of order `α > 0` on `(0, t)` to Volterra Wiener integrals equals the Wiener integral of
`r ↦ riemannLiouvilleIntegral α r (fun s ↦ Υ s r) t` in `Lp ℝ 2 P`. -/
theorem IsPreBrownianReal.riemannLiouvilleIntegral_wienerIntegralL2_eq
    (hB : IsPreBrownianReal B P) :
    riemannLiouvilleIntegral α 0
      (fun s ↦ if hs : s ∈ Ioo 0 t then
        hB.wienerIntegralL2 t.toNNReal
          ((hΥ_slice s hs).toLp (fun r : ℝ≥0 ↦ (Ioc (0 : ℝ) s).indicator (Υ s) (r : ℝ)))
        else 0) t =
      hB.wienerIntegralL2 t.toNNReal
        ((memLp_riemannLiouvilleIntegral_kernel hα ht hΥm hΥ_slice hΥ_int).toLp
          (fun r : ℝ≥0 ↦ riemannLiouvilleIntegral α (r : ℝ) (fun s ↦ Υ s (r : ℝ)) t)) := by
  obtain ⟨hKm, hK, hint⟩ := rlKernel_hypotheses hα ht hΥm hΥ_slice hΥ_int
  rw [riemannLiouvilleIntegral_def,
    setIntegral_congr_fun
      (g := fun s ↦ hB.wienerIntegralL2 t.toNNReal ((hK s).toLp (rlKernel α t Υ s)))
      measurableSet_Ioo (fun s hs ↦ by
        simp only [hs, ↓reduceDIte, ← map_smul]; congr 1; apply Lp.ext
        filter_upwards [Lp.coeFn_smul ((t - s) ^ (α - 1) / Real.Gamma α)
          ((hΥ_slice s hs).toLp (fun r : ℝ≥0 ↦ (Ioc (0 : ℝ) s).indicator (Υ s) (r : ℝ))),
          (hΥ_slice s hs).coeFn_toLp, (hK s).coeFn_toLp] with r h1 h2 h3
        simp [h1, h2, h3, rlKernel, hs]),
    hB.integral_wienerIntegralL2_kernel_eq t.toNNReal hKm hK hint]
  exact congrArg _ (Lp.ext (((memLp_integral_kernel_timeMeasure t.toNNReal hKm hK hint).coeFn_toLp
    |>.trans (ae_eq_riemannLiouvilleIntegral_kernel ht)).trans
    (memLp_riemannLiouvilleIntegral_kernel hα ht hΥm hΥ_slice hΥ_int).coeFn_toLp.symm))

/-- Distributional equality corollary of `riemannLiouvilleIntegral_wienerIntegralL2_eq`. -/
theorem IsPreBrownianReal.map_riemannLiouvilleIntegral_wienerIntegralL2_eq
    (hB : IsPreBrownianReal B P) :
    P.map (⇑(riemannLiouvilleIntegral α 0
      (fun s ↦ if hs : s ∈ Ioo 0 t then hB.wienerIntegralL2 t.toNNReal
        ((hΥ_slice s hs).toLp (fun r : ℝ≥0 ↦ (Ioc (0 : ℝ) s).indicator (Υ s) (r : ℝ)))
        else 0) t)) =
      P.map (⇑(hB.wienerIntegralL2 t.toNNReal
        ((memLp_riemannLiouvilleIntegral_kernel hα ht hΥm hΥ_slice hΥ_int).toLp
          (fun r : ℝ≥0 ↦ riemannLiouvilleIntegral α (r : ℝ) (fun s ↦ Υ s (r : ℝ)) t)))) := by
  rw [hB.riemannLiouvilleIntegral_wienerIntegralL2_eq hα ht hΥm hΥ_slice hΥ_int]
end RLFubini

private lemma measurePreserving_sub_left_Ioo (t : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ t - u) (volume.restrict (Ioo 0 t))
      (volume.restrict (Ioo 0 t)) := by
  have hmp := (Measure.measurePreserving_sub_left volume t).restrict_preimage_emb
    (Homeomorph.subLeft t).measurableEmbedding (Ioo 0 t)
  rwa [show (fun u : ℝ ↦ t - u) ⁻¹' Ioo 0 t = Ioo 0 t from by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩] at hmp

/-- Time reversal `r ↦ t - r` preserves `MemLp · 2 (timeMeasure t.toNNReal)`. -/
theorem memLp_timeMeasure_comp_sub_iff {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℝ} :
    MemLp (fun r : ℝ≥0 ↦ φ (t - (r : ℝ))) 2 (timeMeasure t.toNNReal) ↔
      MemLp (fun r : ℝ≥0 ↦ φ (r : ℝ)) 2 (timeMeasure t.toNNReal) := by
  rw [memLp_timeMeasure_iff_memLp_Ioo ht (g := fun u ↦ φ (t - u)),
    memLp_timeMeasure_iff_memLp_Ioo ht (g := φ)]
  have hmp := measurePreserving_sub_left_Ioo t
  exact ⟨fun h ↦ by simpa only [Function.comp_def, sub_sub_cancel] using
    h.comp_measurePreserving hmp, fun h ↦ h.comp_measurePreserving hmp⟩

private lemma nnnorm_toLp_sq_timeMeasure {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : MemLp (fun r : ℝ≥0 ↦ g (r : ℝ)) 2 (timeMeasure t.toNNReal)) :
    ‖hg.toLp (fun r : ℝ≥0 ↦ g (r : ℝ))‖₊ ^ 2 = (∫ r in Ioo 0 t, (g r) ^ 2).toNNReal := by
  ext
  rw [NNReal.coe_pow, coe_nnNorm, norm_toLp_sq_eq_integral_sq hg,
    Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _),
    (measurePreserving_coe_timeMeasure_Ioo ht).integral_comp
      NNReal.isClosedEmbedding_coe.measurableEmbedding (fun u ↦ (g u) ^ 2)]

/-- **Time-reversal Gaussian law for convolution Wiener integrals**: the Wiener integral of
`r ↦ φ (t - r)` on `(0, t]` has law `gaussianReal 0 (∫ r in Ioo 0 t, (φ r) ^ 2).toNNReal`. -/
theorem IsPreBrownianReal.hasLaw_wienerIntegralL2_timeReversal (hB : IsPreBrownianReal B P)
    {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℝ}
    (hrev : MemLp (fun r : ℝ≥0 ↦ φ (t - (r : ℝ))) 2 (timeMeasure t.toNNReal)) :
    HasLaw (hB.wienerIntegralL2 t.toNNReal (hrev.toLp (fun r : ℝ≥0 ↦ φ (t - (r : ℝ)))))
      (gaussianReal 0 (∫ r in Ioo 0 t, (φ r) ^ 2).toNNReal) P := by
  rw [← (measurePreserving_sub_left_Ioo t).integral_comp (Homeomorph.subLeft t).measurableEmbedding
      (fun u ↦ (φ u) ^ 2), ← nnnorm_toLp_sq_timeMeasure ht (g := fun u ↦ φ (t - u)) hrev]
  exact hB.hasLaw_wienerIntegralL2 t.toNNReal _

/-- **Time-reversal distributional invariance**: the Wiener integrals of `r ↦ φ (t - r)` and
`r ↦ φ r` on `(0, t]` have the same distribution under `P`. -/
theorem IsPreBrownianReal.map_wienerIntegralL2_timeReversal (hB : IsPreBrownianReal B P)
    {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℝ}
    (hrev : MemLp (fun r : ℝ≥0 ↦ φ (t - (r : ℝ))) 2 (timeMeasure t.toNNReal)) :
    P.map (⇑(hB.wienerIntegralL2 t.toNNReal (hrev.toLp (fun r : ℝ≥0 ↦ φ (t - (r : ℝ)))))) =
      P.map (⇑(hB.wienerIntegralL2 t.toNNReal
        (((memLp_timeMeasure_comp_sub_iff ht).mp hrev).toLp (fun r : ℝ≥0 ↦ φ (r : ℝ))))) := by
  have hfwd := (memLp_timeMeasure_comp_sub_iff ht).mp hrev
  rw [(hB.hasLaw_wienerIntegralL2_timeReversal ht hrev).map_eq,
    (hB.hasLaw_wienerIntegralL2 t.toNNReal (hfwd.toLp (fun r : ℝ≥0 ↦ φ (r : ℝ)))).map_eq,
    nnnorm_toLp_sq_timeMeasure ht hfwd]
end RiemannLiouvilleAndTimeReversal

/-! ### Independence and orthogonality of Wiener integrals of independent Brownian motions -/

section IndependenceAndOrthogonality
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma eLpNorm_le_sum_of_norm_le {ι β γ : Type*} [Fintype ι] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] {F : Ω → β} {Y : ι → Ω → γ} (hF : AEStronglyMeasurable F P)
    (hY : ∀ i, AEStronglyMeasurable (Y i) P) (hpt : ∀ ω, ‖F ω‖ ≤ ∑ i, ‖Y i ω‖) :
    eLpNorm F 2 P ≤ ∑ i, eLpNorm (Y i) 2 P := by
  refine (eLpNorm_mono hF fun ω ↦ ?_).trans ((eLpNorm_sum_le one_le_two).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm _ (hY i)))
  rw [Finset.sum_apply, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact hpt ω

private lemma tendsto_sum_ennreal_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_complex {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {l : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **$L^2$ closure of mutual independence**: if mutually independent real random variable families
`(Xₙ n i)_i` converge in `L²(P)` for every `i` to `X i`, then `(X i)_i` is mutually independent. -/
theorem iIndepFun_of_tendsto_L2 {ι : Type*} {Xₙ : ℕ → ι → Ω → ℝ} {X : ι → Ω → ℝ}
    (hind : ∀ n, iIndepFun (Xₙ n) P)
    (hmeasₙ : ∀ n i, AEMeasurable (Xₙ n i) P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (htend : ∀ i, Tendsto (fun n ↦ eLpNorm (Xₙ n i - X i) 2 P) atTop (𝓝 0)) :
    iIndepFun X P := by
  have : IsProbabilityMeasure P := (hind 0).isProbabilityMeasure
  rw [iIndepFun_iff_finset]; intro s
  change iIndepFun (fun i : s ↦ X i.1) P
  rw [iIndepFun_iff_charFun_pi (X := fun i : s ↦ X i.1) (fun i ↦ hmeas i.1)]; intro u
  have hjoint_eLp : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ WithLp.toLp 2 (fun i : s ↦ Xₙ n i.1 ω)) -
      (fun ω ↦ WithLp.toLp 2 (fun i : s ↦ X i.1 ω))) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_sum_ennreal_zero (Finset.univ : Finset s) fun i _ ↦ htend i.1) (fun _ ↦ bot_le)
      fun n ↦ eLpNorm_le_sum_of_norm_le (((WithLp.measurable_toLp 2 _).comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun (i : s) ↦ hmeasₙ n i.1)).aestronglyMeasurable.sub
        ((WithLp.measurable_toLp 2 _).comp_aemeasurable
          (aemeasurable_pi_iff.mpr fun (i : s) ↦ hmeas i.1)).aestronglyMeasurable)
        (fun i ↦ (hmeasₙ n i.1).aestronglyMeasurable.sub (hmeas i.1).aestronglyMeasurable)
        fun ω ↦ ?_
    change ‖WithLp.toLp 2 (fun i : s ↦ Xₙ n i.1 ω) - WithLp.toLp 2 (fun i : s ↦ X i.1 ω)‖ ≤ _
    rw [show WithLp.toLp 2 (fun i : s ↦ Xₙ n i.1 ω) - WithLp.toLp 2 (fun i : s ↦ X i.1 ω) =
        WithLp.toLp 2 (fun i : s ↦ (Xₙ n i.1 - X i.1) ω) from by ext i; simp, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [sq, WithLp.ofLp_toLp] using Finset.single_le_sum
        (f := fun j : s ↦ ‖(Xₙ n i.1 - X i.1) ω‖ * ‖(Xₙ n j.1 - X j.1) ω‖)
        (fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
  have hjoint_cf := ((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    hjoint_eLp).tendstoInDistribution fun n ↦ (WithLp.measurable_toLp 2 _).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun (i : s) ↦ hmeasₙ n i.1)).tendsto_charFun u
  have hprod_cf := tendsto_prod_complex Finset.univ fun (i : s) _ ↦
    ((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (htend i.1)).tendstoInDistribution
      fun n ↦ hmeasₙ n i.1).tendsto_charFun (u i)
  simp_rw [fun n ↦ (iIndepFun_iff_charFun_pi (X := fun i : s ↦ Xₙ n i.1)
    (fun i ↦ hmeasₙ n i.1)).mp ((hind n).restrict s) u] at hjoint_cf
  exact tendsto_nhds_unique hjoint_cf hprod_cf

private lemma dense_span_indicatorConstLp_Ioc_aux (T : ℝ≥0) :
    (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top (timeMeasure T) _) 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S :=
    le_antisymm (by
      rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      exact MeasurableSpace.generateFrom_le fun s ⟨a, b, _, hs⟩ ↦
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, hs.symm⟩))
      (MeasurableSpace.generateFrom_le fun s hs ↦ by
        rcases hs with rfl | ⟨_, _, rfl⟩; exacts [measurableSet_singleton 0, measurableSet_Ioc])
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨_, hx0, hx⟩ := hne; simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨_, hx, hx0⟩ := hne; simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S :=
    ⟨fun | 0 => {0} | m + 1 => Ioc 0 (m + 1),
      fun | 0 => Or.inl rfl | m + 1 => Or.inr ⟨0, m + 1, rfl⟩, by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hx : x = 0
        · exact ⟨0, hx⟩
        · obtain ⟨m, hm⟩ := exists_nat_ge x
          exact ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans (by exact_mod_cast Nat.le_succ m)⟩⟩
  refine top_unique ((TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem hgen hpi
    hcover (fun _ _ ↦ measure_ne_top (timeMeasure T) _)) ▸
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro g ⟨s, rfl | ⟨a, b, rfl⟩, rfl⟩
  · exact (show indicatorConstLp (μ := timeMeasure T) 2 (s := {0}) (measurableSet_singleton 0)
      (measure_ne_top (timeMeasure T) _) (1 : ℝ) = 0 from
        norm_eq_zero.mp (by simp [norm_indicatorConstLp, measureReal_def])) ▸ Submodule.zero_mem _
  · exact Submodule.subset_span ⟨a, b, rfl⟩

private lemma exists_measurable_step_approx (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ∃ (g : ℕ → Lp ℝ 2 (timeMeasure T)) (φ : ℕ → (ℝ≥0 → ℝ) → ℝ),
      Tendsto g atTop (𝓝 f) ∧ (∀ n, Measurable (φ n)) ∧
      (∀ {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ),
        ⇑(hB.wienerIntegralL2 T (g n)) =ᵐ[P] fun ω ↦ φ n (fun t ↦ B t ω)) := by
  let gen : Set (Lp ℝ 2 (timeMeasure T)) := {h | ∃ a b : ℝ≥0,
    h = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top (timeMeasure T) _) 1}
  obtain ⟨g, hg_mem, hg_tend⟩ := mem_closure_iff_seq_limit.mp (show f ∈ closure (Submodule.span ℝ
    gen : Set (Lp ℝ 2 (timeMeasure T))) from by
      rw [← Submodule.topologicalClosure_coe, dense_span_indicatorConstLp_Ioc_aux T]; trivial)
  have hstep : ∀ h ∈ Submodule.span ℝ gen, ∃ ψ : (ℝ≥0 → ℝ) → ℝ, Measurable ψ ∧
      ∀ {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P),
        ⇑(hB.wienerIntegralL2 T h) =ᵐ[P] fun ω ↦ ψ (fun t ↦ B t ω) := fun h hh ↦ by
    refine Submodule.span_induction ?_
      ⟨fun _ ↦ 0, measurable_const, fun hB ↦ by rw [map_zero]; exact Lp.coeFn_zero ℝ 2 P⟩
      (fun h₁ h₂ _ _ ⟨ψ₁, hm₁, hψ₁⟩ ⟨ψ₂, hm₂, hψ₂⟩ ↦ ⟨fun x ↦ ψ₁ x + ψ₂ x, hm₁.add hm₂, fun hB ↦ by
        rw [map_add]; filter_upwards [Lp.coeFn_add (hB.wienerIntegralL2 T h₁)
          (hB.wienerIntegralL2 T h₂), hψ₁ hB, hψ₂ hB] with ω hadd h1 h2
        rw [hadd, Pi.add_apply, h1, h2]⟩)
      (fun c h₁ _ ⟨ψ₁, hm₁, hψ₁⟩ ↦ ⟨fun x ↦ c * ψ₁ x, measurable_const.mul hm₁, fun hB ↦ by
        rw [map_smul]; filter_upwards [Lp.coeFn_smul c (hB.wienerIntegralL2 T h₁), hψ₁ hB]
          with ω hs h1; rw [hs, Pi.smul_apply, smul_eq_mul, h1]⟩) hh
    rintro _ ⟨a, b, rfl⟩
    refine ⟨fun x ↦ if a ≤ b then x (min b T) - x (min a T) else 0, ?_, fun hB ↦ ?_⟩
    · by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte]
        exact (measurable_pi_apply (min b T)).sub (measurable_pi_apply (min a T))
      · simp [hab]
    · rw [hB.wienerIntegralL2_indicatorConstLp_Ioc]
      by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte, one_smul]
        filter_upwards [Lp.coeFn_sub (hB.toL2 (min b T)) (hB.toL2 (min a T)),
          hB.coeFn_toL2 (min b T), hB.coeFn_toL2 (min a T)] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      · simp only [hab, ↓reduceIte]; exact Lp.coeFn_zero ℝ 2 P
  choose φ hφ_meas hφ_eq using fun n ↦ hstep (g n) (hg_mem n)
  exact ⟨g, φ, hg_tend, hφ_meas, fun hB n ↦ hφ_eq n hB⟩

/-- **Mutual independence of Wiener integrals driven by independent pre-Brownian motions**. -/
theorem iIndepFun.wienerIntegralL2 {ι : Type*} {B : ι → ℝ≥0 → Ω → ℝ}
    (hind : iIndepFun (fun i ω t ↦ B i t ω) P) (hB : ∀ i, IsPreBrownianReal (B i) P)
    (T : ℝ≥0) (f : ι → Lp ℝ 2 (timeMeasure T)) :
    iIndepFun (fun i ↦ ⇑((hB i).wienerIntegralL2 T (f i))) P := by
  choose g φ hg_tend hφ_meas hφ_eq using fun i ↦ exists_measurable_step_approx (P := P) T (f i)
  refine iIndepFun_of_tendsto_L2 (Xₙ := fun n i ↦ ⇑((hB i).wienerIntegralL2 T (g i n)))
    (X := fun i ↦ ⇑((hB i).wienerIntegralL2 T (f i)))
    (fun n ↦ (hind.comp (fun i ↦ φ i n) (fun i ↦ hφ_meas i n)).congr fun i ↦
      (hφ_eq i (hB i) n).symm)
    (fun _ _ ↦ (Lp.stronglyMeasurable _).aemeasurable)
    (fun _ ↦ (Lp.stronglyMeasurable _).aemeasurable) fun i ↦ ?_
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp
    (((hB i).wienerIntegralL2 T).continuous.tendsto (f i) |>.comp (hg_tend i))
  rw [show (fun n ↦ eLpNorm (⇑((hB i).wienerIntegralL2 T (g i n)) -
      ⇑((hB i).wienerIntegralL2 T (f i))) 2 P) = fun n ↦ ENNReal.ofReal
        ‖(hB i).wienerIntegralL2 T (g i n) - (hB i).wienerIntegralL2 T (f i)‖ from funext fun n ↦ by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub _ _)], ← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm

private lemma indepFun_to_iIndepFun_bool [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {X Y : Ω → β} (hind : IndepFun X Y P) : iIndepFun (fun b : Bool ↦ bif b then X else Y) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · rw [show S = {true, false} from by ext b; cases b <;> simp [ht, hf],
      Finset.prod_pair (by decide),
      show (⋂ i ∈ ({true, false} : Finset Bool), (bif i then X else Y) ⁻¹' sets i) =
        X ⁻¹' sets true ∩ Y ⁻¹' sets false from by ext ω; simp [and_comm]]
    exact hind.measure_inter_preimage_eq_mul _ _ (hsets true ht) (hsets false hf)
  · rw [show S = {true} from by ext b; cases b <;> simp [ht, hf]]; simp
  · rw [show S = {false} from by ext b; cases b <;> simp [ht, hf]]; simp
  · rw [show S = ∅ from by ext b; cases b <;> simp [ht, hf]]; simp

/-- **Independence of Wiener integrals of two independent pre-Brownian motions**. -/
theorem IndepFun.indepFun_wienerIntegralL2 {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) :
    IndepFun (hB₁.wienerIntegralL2 T f) (hB₂.wienerIntegralL2 T g) P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  let B : Bool → ℝ≥0 → Ω → ℝ := fun b ↦ bif b then B₁ else B₂
  let hB : ∀ b, IsPreBrownianReal (B b) P := fun b ↦ by cases b <;> assumption
  have hi : iIndepFun (fun b ω t ↦ B b t ω) P := by
    convert indepFun_to_iIndepFun_bool hind using 1; ext b ω t; cases b <;> rfl
  simpa [B, hB] using (hi.wienerIntegralL2 hB T (fun b ↦ bif b then f else g)).indepFun
    (show true ≠ false by decide)

/-- **$L^2$ orthogonality of Wiener integrals of independent pre-Brownian motions**. -/
theorem IndepFun.inner_wienerIntegralL2_eq_zero {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) :
    ⟪hB₁.wienerIntegralL2 T f, hB₂.wienerIntegralL2 T g⟫_ℝ = 0 := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hcov : cov[hB₁.wienerIntegralL2 T f, hB₂.wienerIntegralL2 T g; P] = 0 :=
    (hind.indepFun_wienerIntegralL2 hB₁ hB₂ T f g).covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hB₁.integral_wienerIntegralL2_eq_zero,
    hB₂.integral_wienerIntegralL2_eq_zero, mul_zero, sub_zero] at hcov
  rw [L2.inner_def]; convert hcov using 1
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [RCLike.inner_apply, mul_comm])

end IndependenceAndOrthogonality

/-! ### Time-delayed Brownian motion -/

section TimeDelayedProcess
variable {Ω E : Type*}

section DelayAPI
variable [Zero E] (τ : ℝ≥0) (B : ℝ≥0 → Ω → E)

/-- The time-delayed process `(B^{(τ)}_t)_{t ≥ 0}` vanishing for `t < τ` and equal to `B (t - τ)`
for `τ ≤ t`. -/
def timeDelayedProcess (t : ℝ≥0) (ω : Ω) : E := if τ ≤ t then B (t - τ) ω else 0

/-- Definitional unfolding of `ProbabilityTheory.timeDelayedProcess`. -/
theorem timeDelayedProcess_def :
    timeDelayedProcess τ B = fun t ω ↦ if τ ≤ t then B (t - τ) ω else 0 := by rfl

/-- Evaluation of `timeDelayedProcess` at times `t ≥ τ`. -/
@[grind =] theorem timeDelayedProcess_of_le {t : ℝ≥0} (h : τ ≤ t) (ω : Ω) :
    timeDelayedProcess τ B t ω = B (t - τ) ω :=
  by rw [timeDelayedProcess, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Evaluation of `timeDelayedProcess` at times `t < τ`. -/
@[grind =] theorem timeDelayedProcess_of_lt {t : ℝ≥0} (h : t < τ) (ω : Ω) :
    timeDelayedProcess τ B t ω = 0 :=
  by rw [timeDelayedProcess, ite_eq_right_iff.mpr fun h' ↦ absurd h' h.not_ge]

/-- Evaluation of `timeDelayedProcess` at the delay threshold `τ`. -/
@[simp, grind =] theorem timeDelayedProcess_self (ω : Ω) : timeDelayedProcess τ B τ ω = B 0 ω :=
  by rw [timeDelayedProcess_of_le τ B le_rfl, tsub_self]

/-- Evaluation of `timeDelayedProcess` at shifted time `τ + t`. -/
@[simp, grind =] theorem timeDelayedProcess_add (t : ℝ≥0) (ω : Ω) :
    timeDelayedProcess τ B (τ + t) ω = B t ω :=
  by rw [timeDelayedProcess_of_le τ B le_self_add, add_tsub_cancel_left]

/-- Zero delay leaves the process unchanged. -/
@[simp, grind =] theorem timeDelayedProcess_zero (B : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) :
    timeDelayedProcess 0 B t ω = B t ω := by rw [timeDelayedProcess_of_le 0 B bot_le, tsub_zero]

/-- Function-level evaluation of `timeDelayedProcess` at `τ + t`. -/
theorem timeDelayedProcess_add_eq (t : ℝ≥0) : timeDelayedProcess τ B (τ + t) = B t :=
  funext fun ω ↦ timeDelayedProcess_add τ B t ω
end DelayAPI

section PreBrownianDelay
variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
include hB

/-- At the delay threshold `τ`, the time-delayed pre-Brownian motion vanishes almost surely. -/
theorem IsPreBrownianReal.timeDelayedProcess_self_ae_eq_zero (τ : ℝ≥0) :
    timeDelayedProcess τ B τ =ᵐ[P] 0 :=
  hB.eval_zero_ae_eq_zero.mono fun _ hω ↦ by simpa [timeDelayedProcess_self] using hω

/-- Time-delaying a pre-Brownian motion produces a Gaussian process. -/
theorem IsPreBrownianReal.isGaussianProcess_timeDelayedProcess (τ : ℝ≥0) :
    IsGaussianProcess (timeDelayedProcess τ B) P :=
  hB.isGaussianProcess.of_isGaussianProcess fun t ↦ by
    by_cases h : τ ≤ t
    · exact ⟨{t - τ}, ContinuousLinearMap.proj ⟨t - τ, by simp⟩,
        fun _ ↦ by simp [timeDelayedProcess_of_le τ B h]⟩
    · exact ⟨{0}, 0, fun _ ↦ by simp [timeDelayedProcess_of_lt τ B (lt_of_not_ge h)]⟩

/-- Marginal law of a time-delayed pre-Brownian motion: `gaussianReal 0 (t - τ)`. -/
theorem IsPreBrownianReal.hasLaw_timeDelayedProcess_eval (τ t : ℝ≥0) :
    HasLaw (timeDelayedProcess τ B t) (gaussianReal 0 (t - τ)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  by_cases h : τ ≤ t
  · exact (funext (timeDelayedProcess_of_le τ B h)).symm ▸ hB.hasLaw_eval (t - τ)
  · have hlt : t < τ := lt_of_not_ge h
    rw [show timeDelayedProcess τ B t = fun _ ↦ (0 : ℝ) from
      funext (timeDelayedProcess_of_lt τ B hlt), tsub_eq_zero_of_le hlt.le, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩

/-- Increment law of a time-delayed pre-Brownian motion for `τ ≤ s ≤ t`. -/
theorem IsPreBrownianReal.hasLaw_timeDelayedProcess_sub {τ s t : ℝ≥0} (hτs : τ ≤ s) (hst : s ≤ t) :
    HasLaw (timeDelayedProcess τ B t - timeDelayedProcess τ B s) (gaussianReal 0 (t - s)) P := by
  rw [show timeDelayedProcess τ B t - timeDelayedProcess τ B s = B (t - τ) - B (s - τ) from by
    funext ω; simp [timeDelayedProcess_of_le τ B (hτs.trans hst), timeDelayedProcess_of_le τ B hτs]]
  convert hB.hasLaw_sub (t - τ) (s - τ) using 2; symm; ext
  rw [coe_nndist, Real.dist_eq, NNReal.val_eq_coe, NNReal.val_eq_coe,
    NNReal.coe_sub (hτs.trans hst), NNReal.coe_sub hτs, NNReal.coe_sub hst,
    sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))]

/-- Covariance of a time-delayed pre-Brownian motion equals `(min s t - τ : ℝ≥0)`. -/
theorem IsPreBrownianReal.covariance_timeDelayedProcess (τ s t : ℝ≥0) :
    cov[timeDelayedProcess τ B s, timeDelayedProcess τ B t; P] = ((min s t - τ : ℝ≥0) : ℝ) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  by_cases hs : τ ≤ s
  · by_cases ht : τ ≤ t
    · rw [show timeDelayedProcess τ B s = B (s - τ) from funext (timeDelayedProcess_of_le τ B hs),
        show timeDelayedProcess τ B t = B (t - τ) from funext (timeDelayedProcess_of_le τ B ht),
        hB.covariance_eval]
      congr 1; rcases le_total s t with hst | hts
      · rw [min_eq_left hst, min_eq_left (tsub_le_tsub_right hst τ)]
      · rw [min_eq_right hts, min_eq_right (tsub_le_tsub_right hts τ)]
    · rw [show timeDelayedProcess τ B t = fun _ ↦ (0 : ℝ) from
        funext (timeDelayedProcess_of_lt τ B (lt_of_not_ge ht)), covariance_const_right,
        tsub_eq_zero_of_le ((min_le_right s t).trans (le_of_not_ge ht)), NNReal.coe_zero]
  · rw [show timeDelayedProcess τ B s = fun _ ↦ (0 : ℝ) from
      funext (timeDelayedProcess_of_lt τ B (lt_of_not_ge hs)), covariance_const_left,
      tsub_eq_zero_of_le ((min_le_left s t).trans (le_of_not_ge hs)), NNReal.coe_zero]
end PreBrownianDelay
end TimeDelayedProcess

/-! ### $L^2$ closure of Gaussian laws, Gaussian processes, and independent Gaussian series -/

section L2GaussianClosure
variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]

private lemma eLpNorm_finsetSum_toLp_sub {ι : Type*} (s : Finset ι) {Z : ι → Ω → E}
    (hZ : ∀ i, MemLp (Z i) 2 P) {X : Ω → E} (hX : MemLp X 2 P) :
    ENNReal.ofReal ‖(∑ i ∈ s, (hZ i).toLp (Z i)) - hX.toLp X‖ =
      eLpNorm ((fun ω ↦ ∑ i ∈ s, Z i ω) - X) 2 P := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (by
    filter_upwards [Lp.coeFn_sub (∑ i ∈ s, (hZ i).toLp (Z i)) (hX.toLp X),
      Lp.coeFn_finsetSum (s := s) (fun i ↦ (hZ i).toLp (Z i)),
      (eventually_all_finset s).mpr fun i _ ↦ (hZ i).coeFn_toLp, hX.coeFn_toLp]
      with ω hsub hsumω hiω hxω
    rw [hsub, Pi.sub_apply, hsumω, Finset.sum_apply, Finset.sum_congr rfl hiω, hxω]; rfl)

variable [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_restrict_le_sum {T : Type*} [SecondCountableTopology E]
    (I : Finset T) {X : T → Ω → E} (hX : ∀ t : I, AEStronglyMeasurable (X t.1) P) :
    eLpNorm (fun ω ↦ I.restrict (X · ω)) 2 P ≤ ∑ t : I, eLpNorm (X t.1) 2 P :=
  eLpNorm_le_sum_of_norm_le
    (aemeasurable_pi_iff.mpr fun t ↦ (hX t).aemeasurable).aestronglyMeasurable hX fun ω ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun t ↦
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j.1 ω)) (Finset.mem_univ t)

private lemma memLp_restrict_pi {T : Type*} [SecondCountableTopology E]
    (I : Finset T) {X : T → Ω → E} (hX : ∀ t, MemLp (X t) 2 P) :
    MemLp (fun ω ↦ I.restrict (X · ω)) 2 P :=
  (eLpNorm_restrict_le_sum I fun t ↦ (hX t.1).aestronglyMeasurable).trans_lt
    (ENNReal.sum_lt_top.mpr fun t _ ↦ (hX t.1).eLpNorm_lt_top)

variable [NormedSpace ℝ E]

/-- **$L^2$ closure of Gaussian laws** in any real normed Borel space. -/
theorem hasGaussianLaw_of_tendsto_L2 {Xₙ : ℕ → Ω → E} {X : Ω → E}
    (hG : ∀ n, HasGaussianLaw (Xₙ n) P) (hX : MemLp X 2 P)
    (htend : Tendsto (fun n ↦ eLpNorm (Xₙ n - X) 2 P) atTop (𝓝 0)) :
    HasGaussianLaw X P := by
  have : IsProbabilityMeasure P := (hG 0).isProbabilityMeasure
  rw [hasGaussianLaw_iff_charFunDual_map_eq hX.aestronglyMeasurable.aemeasurable]; intro L
  let Yₙ : ℕ → Ω → ℝ := fun n ↦ L ∘ Xₙ n; let Y : Ω → ℝ := L ∘ X
  have hYnG : ∀ n, HasGaussianLaw (Yₙ n) P := fun n ↦ (hG n).map L
  have hYn2 : ∀ n, MemLp (Yₙ n) 2 P := fun n ↦ (hYnG n).memLp_two
  have hY2 : MemLp Y 2 P := hX.of_le_mul (c := ‖L‖)
    (L.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ L.le_opNorm _)
  have hY_eLp : Tendsto (fun n ↦ eLpNorm (Yₙ n - Y) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul htend (Or.inr (ENNReal.ofReal_ne_top (r := ‖L‖))))
      (fun _ ↦ bot_le) fun n ↦ (eLpNorm_mono ((hYn2 n).aestronglyMeasurable.sub
        hY2.aestronglyMeasurable) fun ω ↦ by
          change ‖L (Xₙ n ω) - L (X ω)‖ ≤ ‖‖L‖ • (Xₙ n ω - X ω)‖
          rw [← map_sub, norm_smul, norm_norm]; exact L.le_opNorm _).trans
        (eLpNorm_const_smul_le.trans_eq (by rw [Real.eNorm_eq_ofReal (norm_nonneg L)]; rfl))
  have hsqz {f : ℕ → ℝ} {a : ℝ} (h : ∀ n, ‖f n - a‖ ≤ (eLpNorm (Yₙ n - Y) 2 P).toReal) :
      Tendsto f atTop (𝓝 a) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hY_eLp)
      (fun _ ↦ norm_nonneg _) h)
  have hcf : Tendsto (fun n ↦ charFunDual (P.map (Xₙ n)) L) atTop
      (𝓝 (charFunDual (P.map X) L)) := by
    have hrw (Z : Ω → E) (hZ : AEMeasurable Z P) :
        charFunDual (P.map Z) L = charFun (P.map (L ∘ Z)) 1 := by
      rw [charFunDual_eq_charFun_map_one,
        AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hZ]
    rw [hrw X hX.aestronglyMeasurable.aemeasurable]
    exact (((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hY_eLp).tendstoInDistribution
      fun n ↦ (hYnG n).aemeasurable).tendsto_charFun 1).congr
        fun n ↦ (hrw _ (hG n).aemeasurable).symm
  have hmean : Tendsto (fun n ↦ P[Yₙ n]) atTop (𝓝 P[Y]) := hsqz fun n ↦ by
    have hsm := (hYn2 n).aestronglyMeasurable.sub hY2.aestronglyMeasurable
    rw [← integral_sub ((hYn2 n).integrable one_le_two) (hY2.integrable one_le_two)]
    refine (norm_integral_le_integral_norm _).trans ?_
    change ∫ a, ‖(Yₙ n - Y) a‖ ∂P ≤ _
    rw [integral_norm_eq_lintegral_eNorm hsm, ← eLpNorm_one_eq_lintegral_eNorm hsm]
    exact ENNReal.toReal_mono ((hYn2 n).sub hY2).eLpNorm_ne_top (by
      simpa only [measure_univ, ENNReal.one_rpow, mul_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hsm)
  have hL2norm : Tendsto (fun n ↦ (eLpNorm (Yₙ n) 2 P).toReal) atTop (𝓝 (eLpNorm Y 2 P).toReal) :=
    hsqz fun n ↦ by
      rw [Real.norm_eq_abs, ← eLpNorm_congr_ae (hYn2 n).coeFn_toLp, ← Lp.norm_def,
        ← eLpNorm_congr_ae hY2.coeFn_toLp, ← Lp.norm_def]
      refine (abs_norm_sub_norm_le _ _).trans_eq (by
        rw [Lp.norm_def]; congr 1; exact eLpNorm_congr_ae (by
          filter_upwards [Lp.coeFn_sub ((hYn2 n).toLp (Yₙ n)) (hY2.toLp Y),
            (hYn2 n).coeFn_toLp, hY2.coeFn_toLp] with ω hsub ha hb
          rw [hsub, Pi.sub_apply, ha, hb]; rfl))
  have hvar : Tendsto (fun n ↦ Var[Yₙ n; P]) atTop (𝓝 Var[Y; P]) := by
    have hvar_eq (f : Ω → ℝ) (hf : MemLp f 2 P) :
        Var[f; P] = (eLpNorm f 2 P).toReal ^ 2 - P[f] ^ 2 := by
      rw [variance_eq_sub hf]; congr 1; change ∫ x, (f x) ^ 2 ∂P = _
      rw [← norm_toLp_sq_eq_integral_sq hf, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
    simp_rw [fun n ↦ hvar_eq (Yₙ n) (hYn2 n), hvar_eq Y hY2]
    exact (hL2norm.pow 2).sub (hmean.pow 2)
  simp_rw [fun n ↦ (hG n).charFunDual_map_eq L] at hcf
  exact tendsto_nhds_unique hcf ((Complex.continuous_exp.tendsto _).comp
    ((((Complex.continuous_ofReal.tendsto _).comp hmean).mul_const Complex.I).sub
      (((Complex.continuous_ofReal.tendsto _).comp hvar).div_const 2)))

variable [SecondCountableTopology E]

/-- **$L^2$ closure of Gaussian processes**: a pointwise-in-time `L²(P)` limit of Gaussian
processes is a Gaussian process. -/
theorem isGaussianProcess_of_tendsto_L2 {T : Type*} {Xₙ : ℕ → T → Ω → E} {X : T → Ω → E}
    (hG : ∀ n, IsGaussianProcess (Xₙ n) P) (hX : ∀ t, MemLp (X t) 2 P)
    (htend : ∀ t, Tendsto (fun n ↦ eLpNorm (Xₙ n t - X t) 2 P) atTop (𝓝 0)) :
    IsGaussianProcess X P where
  hasGaussianLaw I :=
    hasGaussianLaw_of_tendsto_L2 (fun n ↦ (hG n).hasGaussianLaw I) (memLp_restrict_pi I hX)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_sum_ennreal_zero (Finset.univ : Finset I) fun i _ ↦ htend i.1) (fun _ ↦ bot_le)
        fun n ↦ (show ((fun ω ↦ I.restrict (Xₙ n · ω)) - (fun ω ↦ I.restrict (X · ω))) =
          fun ω ↦ I.restrict (fun t ↦ (Xₙ n t - X t) ω) from rfl) ▸
          eLpNorm_restrict_le_sum I fun i ↦
            ((hG n).aemeasurable i.1).aestronglyMeasurable.sub (hX i.1).aestronglyMeasurable)

variable [CompleteSpace E]

/-- The $L^2(P)$ limit of partial sums of independent Gaussian random variables is Gaussian. -/
theorem HasGaussianLaw.of_tendsto_tsum_L2 {Z : ℕ → Ω → E} {X : Ω → E}
    (hZ : ∀ k, HasGaussianLaw (Z k) P) (hind : iIndepFun Z P) (hX : MemLp X 2 P)
    (htend : Tendsto
      (fun n ↦ eLpNorm ((fun ω ↦ ∑ k ∈ Finset.range n, Z k ω) - X) 2 P) atTop (𝓝 0)) :
    HasGaussianLaw X P := by
  refine hasGaussianLaw_of_tendsto_L2 (Xₙ := fun n ω ↦ ∑ k ∈ Finset.range n, Z k ω)
    (fun n ↦ ?_) hX htend
  convert ((hind.restrict (Finset.range n)).hasGaussianLaw
    (fun (k : Finset.range n) ↦ hZ k.1)).fun_sum using 1
  ext ω; exact (Finset.sum_coe_sort (Finset.range n) (fun k ↦ Z k ω)).symm

/-- An arbitrary unconditionally $L^2(P)$-summable family of mutually independent Gaussian
processes sums to a Gaussian process. -/
theorem IsGaussianProcess.of_hasSum_L2 {ι T : Type*} {Z : ι → T → Ω → E} {X : T → Ω → E}
    (hZ : ∀ i, IsGaussianProcess (Z i) P) (hind : iIndepFun (fun i ω t ↦ Z i t ω) P)
    (hX : ∀ t, MemLp (X t) 2 P)
    (hsum : ∀ t, HasSum (fun i ↦ ((hZ i).hasGaussianLaw_eval t).memLp_two.toLp (Z i t))
      ((hX t).toLp (X t))) :
    IsGaussianProcess X P where
  hasGaussianLaw I := by
    classical
    choose s₀ hs₀ using fun (t : I) (n : ℕ) ↦ Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp (hsum t.1) ((n : ℝ) + 1)⁻¹ (by positivity))
    let S : ℕ → Finset ι := fun n ↦ Finset.univ.biUnion fun t : I ↦ s₀ t n
    have hind_I : iIndepFun (fun i ω ↦ I.restrict (Z i · ω)) P :=
      hind.comp (fun _ ↦ I.restrict) (fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply t.1)
    have htend_t (t : I) : Tendsto
        (fun n ↦ eLpNorm ((fun ω ↦ ∑ i ∈ S n, Z i t.1 ω) - X t.1) 2 P) atTop (𝓝 0) := by
      simp_rw [← eLpNorm_finsetSum_toLp_sub (S _)
        (fun i ↦ ((hZ i).hasGaussianLaw_eval t.1).memLp_two) (hX t.1)]
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _)
        fun n ↦ by simpa [one_div, dist_eq_norm] using
          (hs₀ t n (S n) (Finset.subset_biUnion_of_mem (fun t : I ↦ s₀ t n)
            (Finset.mem_univ t))).le)
    refine hasGaussianLaw_of_tendsto_L2 (Xₙ := fun n ω ↦ ∑ i ∈ S n, I.restrict (Z i · ω))
      (fun n ↦ ?_) (memLp_restrict_pi I hX) (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (tendsto_sum_ennreal_zero (Finset.univ : Finset I) fun t _ ↦ htend_t t)
        (fun _ ↦ bot_le) fun n ↦ (show ((fun ω ↦ ∑ i ∈ S n, I.restrict (Z i · ω)) -
          (fun ω ↦ I.restrict (X · ω))) = fun ω ↦ I.restrict (fun t ↦ (∑ i ∈ S n, Z i t ω) -
            X t ω) from by ext ω t; simp [Finset.sum_apply]) ▸ eLpNorm_restrict_le_sum I fun t ↦
          (Finset.aestronglyMeasurable_fun_sum (S n) fun i _ ↦
            ((hZ i).aemeasurable t.1).aestronglyMeasurable).sub (hX t.1).aestronglyMeasurable)
    convert ((hind_I.restrict (S n)).hasGaussianLaw
      (fun (i : S n) ↦ (hZ i.1).hasGaussianLaw I)).fun_sum using 1
    funext ω; exact (Finset.sum_coe_sort (S n) (fun i ↦ I.restrict (Z i · ω))).symm

/-- An unconditionally $L^2(P)$-summable family of independent Gaussian variables is Gaussian. -/
theorem HasGaussianLaw.of_hasSum_L2 {ι : Type*} {Z : ι → Ω → E} {X : Ω → E}
    (hZ : ∀ i, HasGaussianLaw (Z i) P) (hind : iIndepFun Z P) (hX : MemLp X 2 P)
    (hsum : HasSum (fun i ↦ (hZ i).memLp_two.toLp (Z i)) (hX.toLp X)) :
    HasGaussianLaw X P :=
  (IsGaussianProcess.of_hasSum_L2
    (fun i ↦ ⟨fun I ↦ (hZ i).map (ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id ℝ E)⟩)
    (hind.comp (fun _ x _ ↦ x) (fun _ ↦ Measurable.of_eval fun _ ↦ measurable_id))
    (fun (_ : Unit) ↦ hX) (fun _ ↦ hsum)).hasGaussianLaw_eval ()
end L2GaussianClosure
end ProbabilityTheory
