module

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticProcess.FractionalGirsanov.Volterra
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticProcess.FractionalGirsanov.GaussianEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Deterministic-Drift Cameron–Martin / Girsanov Theorem

For a pre-Brownian or Brownian motion `W` on `(Ω, P)` and any `g ∈ L²(timeMeasure T)`, the
exponential tilt `cameronMartinMeasure hW T hg` with density
`exp (∫_0^T g dW - ‖g‖² / 2)` makes `W t - cameronMartinDrift T g t` a pre-Brownian (and
Brownian) motion, yields the exact path-functional Cameron–Martin expectation identity, and implies
Hölder and $L^2$ perturbation estimates.

## Main declarations

* `ProbabilityTheory.cameronMartinDrift`, `ProbabilityTheory.wienerCameronMartinDensity`,
  `ProbabilityTheory.cameronMartinMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_cameronMartinMeasure`,
  `ProbabilityTheory.isPreBrownianReal_cameronMartin_sub`,
  `ProbabilityTheory.continuous_cameronMartinDrift`,
  `ProbabilityTheory.isBrownianReal_cameronMartin_sub`,
  `ProbabilityTheory.integral_comp_add_cameronMartinDrift`,
  `ProbabilityTheory.abs_integral_add_cameronMartinDrift_sub_le_holder`,
  `ProbabilityTheory.abs_integral_add_cameronMartinDrift_sub_le_L2`,
  `ProbabilityTheory.constShiftDensity_half_brownian_witness`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal Real InnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Deterministic Cameron–Martin primitive drift `G_t = ∫ u in Ioc 0 (min t T), g u ∂nnvolume`. -/
def cameronMartinDrift (T : ℝ≥0) (g : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in Ioc 0 (min t T), g u ∂nnvolume

/-- Definitional unfolding of `ProbabilityTheory.cameronMartinDrift`. -/
theorem cameronMartinDrift_def (T : ℝ≥0) (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cameronMartinDrift T g t = ∫ u in Ioc 0 (min t T), g u ∂nnvolume := by rfl

/-- At time `0`, `cameronMartinDrift T g 0 = 0`. -/
@[simp] theorem cameronMartinDrift_zero (T : ℝ≥0) (g : ℝ≥0 → ℝ) :
    cameronMartinDrift T g 0 = 0 := by simp [cameronMartinDrift]

/-- Exponential Radon–Nikodym density `exp (∫_0^T g dW - ‖g‖²_{L²(0, T]} / 2)`. -/
def wienerCameronMartinDensity (hW : IsPreBrownianReal W P) (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeMeasure T)) (ω : Ω) : ℝ :=
  Real.exp (hW.wienerIntegralL2 T (hg.toLp g) ω - ‖hg.toLp g‖ ^ 2 / 2)

/-- Cameron–Martin tilted measure `dQ = exp (∫_0^T g dW - ‖g‖² / 2) dP`. -/
def cameronMartinMeasure (hW : IsPreBrownianReal W P) (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeMeasure T)) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (wienerCameronMartinDensity hW T hg ω))

/-- Definitional unfolding of `ProbabilityTheory.wienerCameronMartinDensity`. -/
theorem wienerCameronMartinDensity_def (hW : IsPreBrownianReal W P) (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeMeasure T)) (ω : Ω) :
    wienerCameronMartinDensity hW T hg ω =
      Real.exp (hW.wienerIntegralL2 T (hg.toLp g) ω - ‖hg.toLp g‖ ^ 2 / 2) := by rfl

/-- Definitional unfolding of `ProbabilityTheory.cameronMartinMeasure`. -/
theorem cameronMartinMeasure_def (hW : IsPreBrownianReal W P) (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeMeasure T)) :
    cameronMartinMeasure hW T hg =
      P.withDensity (fun ω ↦ ENNReal.ofReal (wienerCameronMartinDensity hW T hg ω)) := by rfl

private lemma aemeasurable_ofReal_wienerCameronMartinDensity (hW : IsPreBrownianReal W P)
    (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (wienerCameronMartinDensity hW T hg ω)) P :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((Lp.stronglyMeasurable _).aemeasurable.sub aemeasurable_const))

private lemma integral_wienerCameronMartinDensity (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    ∫ ω, wienerCameronMartinDensity hW T hg ω ∂P = 1 := by
  have hmgf := mgf_gaussianReal (hW.hasLaw_wienerIntegralL2 T (hg.toLp g)) 1
  simp only [mgf, one_mul, zero_add, one_pow, mul_one, NNReal.coe_pow, coe_nnNorm] at hmgf
  rw [show wienerCameronMartinDensity hW T hg = fun ω ↦ Real.exp (-(‖hg.toLp g‖ ^ 2 / 2)) *
      Real.exp (hW.wienerIntegralL2 T (hg.toLp g) ω) by
    ext ω; rw [wienerCameronMartinDensity_def, ← Real.exp_add]; congr 1; ring,
    integral_const_mul, hmgf, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma integrable_wienerCameronMartinDensity (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    Integrable (wienerCameronMartinDensity hW T hg) P := by
  have hlaw := hW.hasLaw_wienerIntegralL2 T (hg.toLp g)
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := ‖hg.toLp g‖₊ ^ 2) 1
  rw [← hlaw.map_eq] at h1
  rw [show wienerCameronMartinDensity hW T hg = fun ω ↦ Real.exp (-(‖hg.toLp g‖ ^ 2 / 2)) *
      Real.exp (1 * hW.wienerIntegralL2 T (hg.toLp g) ω) by
    ext ω; rw [wienerCameronMartinDensity_def, one_mul, ← Real.exp_add]; congr 1; ring]
  exact ((integrable_map_measure h1.aestronglyMeasurable hlaw.aemeasurable).mp h1).const_mul _

/-- The Cameron–Martin tilted measure `cameronMartinMeasure hW T hg` is a probability measure. -/
theorem isProbabilityMeasure_cameronMartinMeasure (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    IsProbabilityMeasure (cameronMartinMeasure hW T hg) :=
  ⟨by
    rw [cameronMartinMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_wienerCameronMartinDensity hW T hg)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      integral_wienerCameronMartinDensity hW T hg, ENNReal.ofReal_one]⟩

private lemma extend_timeMeasure_memLp {T S : ℝ≥0} (hTS : T ≤ S) {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeMeasure T)) : MemLp (Set.indicator (Ioc 0 T) g) 2 (timeMeasure S) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    timeMeasure_restrict, min_eq_left hTS]
  exact hg

private lemma wienerIntegralL2_extend_horizon (hW : IsPreBrownianReal W P) {T S : ℝ≥0}
    (hTS : T ≤ S) {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    hW.wienerIntegralL2 S ((extend_timeMeasure_memLp hTS hg).toLp (Set.indicator (Ioc 0 T) g)) =
      hW.wienerIntegralL2 T (hg.toLp g) := by
  have hrest : (timeMeasure S).restrict (Ioc 0 T) = timeMeasure T := by
    rw [timeMeasure_restrict, min_eq_left hTS]
  let extLp (f : Lp ℝ 2 (timeMeasure T)) : Lp ℝ 2 (timeMeasure S) :=
    (extend_timeMeasure_memLp hTS (Lp.memLp f)).toLp (Set.indicator (Ioc 0 T) f)
  let ι : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure S) :=
    LinearMap.mkContinuous
      { toFun := extLp
        map_add' := fun f₁ f₂ ↦ by
          have hae : ∀ᵐ u ∂timeMeasure S, u ∈ Ioc 0 T → (f₁ + f₂ : Lp ℝ 2 _) u = f₁ u + f₂ u := by
            rw [← ae_restrict_iff' measurableSet_Ioc, hrest]
            exact (Lp.coeFn_add f₁ f₂).mono fun _ h ↦ h
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS (Lp.memLp (f₁ + f₂))),
            MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS (Lp.memLp f₁)),
            MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS (Lp.memLp f₂)),
            Lp.coeFn_add (extLp f₁) (extLp f₂), hae] with u h1 h2 h3 h4 h5
          dsimp only [extLp] at h4 ⊢; rw [h1, h4, Pi.add_apply, h2, h3]
          by_cases hu : u ∈ Ioc 0 T
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
            exact h5 hu
          · simp [hu]
        map_smul' := fun c f ↦ by
          have hae : ∀ᵐ u ∂timeMeasure S, u ∈ Ioc 0 T → (c • f : Lp ℝ 2 _) u = c * f u := by
            rw [← ae_restrict_iff' measurableSet_Ioc, hrest]
            exact (Lp.coeFn_smul c f).mono fun _ h ↦ by simpa using h
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS (Lp.memLp (c • f))),
            MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS (Lp.memLp f)),
            Lp.coeFn_smul c (extLp f), hae] with u h1 h2 h3 h4
          dsimp only [extLp] at h3 ⊢; rw [h1, RingHom.id_apply, h3, Pi.smul_apply, smul_eq_mul, h2]
          by_cases hu : u ∈ Ioc 0 T
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]; exact h4 hu
          · simp [hu] }
      1 fun f ↦ by
        rw [one_mul, Lp.norm_def, Lp.norm_def]; refine le_of_eq (congrArg ENNReal.toReal ?_)
        change eLpNorm (extLp f) 2 (timeMeasure S) = eLpNorm f 2 (timeMeasure T)
        dsimp only [extLp]
        rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _),
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet, hrest]
  have hL := hW.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T
    ((hW.wienerIntegralL2 S).toContinuousLinearMap.comp ι) fun a b hab ↦ by
      let indT := indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
      have hι_ind : ι indT = indicatorConstLp (μ := timeMeasure S) 2 (s := Ioc (min a T) (min b T))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
        have hae : ∀ᵐ u ∂timeMeasure S, u ∈ Ioc 0 T →
            indT u = (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u := by
          rw [← ae_restrict_iff' measurableSet_Ioc, hrest]; exact indicatorConstLp_coeFn
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS (Lp.memLp indT)),
          indicatorConstLp_coeFn (μ := timeMeasure S) (p := 2) (s := Ioc (min a T) (min b T))
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          hae] with u h1 h2 h3
        change (extLp indT) u = _; dsimp only [extLp]; rw [h1, h2]
        by_cases hu : u ∈ Ioc 0 T
        · rw [Set.indicator_of_mem hu, h3 hu]
          by_cases hm : u ∈ Ioc a b
          · have hm' : u ∈ Ioc (min a T) (min b T) :=
              ⟨lt_of_le_of_lt (min_le_left _ _) hm.1, le_min hm.2 hu.2⟩
            simp [hm, hm']
          · have hm' : u ∉ Ioc (min a T) (min b T) := fun h' ↦ by
              rcases le_total a T with haT | hTa
              · rw [min_eq_left haT] at h'; exact hm ⟨h'.1, h'.2.trans (min_le_left _ _)⟩
              · rw [min_eq_right hTa, min_eq_right (hTa.trans hab)] at h'; exact h'.1.not_ge h'.2
            simp [hm, hm']
        · rw [Set.indicator_of_notMem hu]
          have hm' : u ∉ Ioc (min a T) (min b T) := fun h' ↦ hu
            ⟨lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ _) h'.1, h'.2.trans (min_le_right _ _)⟩
          simp [hm']
      change hW.wienerIntegralL2 S (ι indT) = _
      rw [hι_ind, hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le S (min_le_min_right T hab),
        one_smul, min_eq_left ((min_le_right b T).trans hTS),
        min_eq_left ((min_le_right a T).trans hTS)]
  have hEq_f : ι (hg.toLp g) =
      (extend_timeMeasure_memLp hTS hg).toLp (Set.indicator (Ioc 0 T) g) := by
    have hae : ∀ᵐ u ∂timeMeasure S, u ∈ Ioc 0 T → (hg.toLp g) u = g u := by
      rw [← ae_restrict_iff' measurableSet_Ioc, hrest]; exact hg.coeFn_toLp
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS (Lp.memLp (hg.toLp g))),
      MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS hg), hae] with u h1 h2 h3
    change (extLp (hg.toLp g)) u = _; dsimp only [extLp]; rw [h1, h2]
    by_cases hu : u ∈ Ioc 0 T
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]; exact h3 hu
    · simp [hu]
  rw [← hEq_f]; exact congrArg (fun L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P ↦ L (hg.toLp g)) hL

private lemma inner_indicator_extend_eq_cameronMartinDrift {T S : ℝ≥0} (hTS : T ≤ S) (t : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    ⟪indicatorConstLp (μ := timeMeasure S) 2 (s := Ioc 0 t) measurableSet_Ioc
        (measure_ne_top _ _) (1 : ℝ),
      (extend_timeMeasure_memLp hTS hg).toLp (Set.indicator (Ioc 0 T) g)⟫_ℝ =
      cameronMartinDrift T g t := by
  rw [L2.inner_def]
  have hcongr : (fun u ↦ ⟪(indicatorConstLp (μ := timeMeasure S) 2 (s := Ioc 0 t)
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) u,
      ((extend_timeMeasure_memLp hTS hg).toLp (Set.indicator (Ioc 0 T) g)) u⟫_ℝ) =ᵐ[
        timeMeasure S] (Ioc 0 (min t T)).indicator g := by
    filter_upwards [indicatorConstLp_coeFn (μ := timeMeasure S) (p := 2) (s := Ioc 0 t)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      MemLp.coeFn_toLp (extend_timeMeasure_memLp hTS hg)] with u h1 h2
    rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]
    by_cases hu : u ∈ Ioc 0 (min t T)
    · have ht : u ∈ Ioc 0 t := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
      have hT : u ∈ Ioc 0 T := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩; simp [hu, ht, hT]
    · rw [Set.indicator_of_notMem hu]
      by_cases ht : u ∈ Ioc 0 t
      · have hT : u ∉ Ioc 0 T := fun hT ↦ hu ⟨ht.1, le_min ht.2 hT.2⟩; simp [ht, hT]
      · simp [ht]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc, timeMeasure_def,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
    min_eq_left ((min_le_right t T).trans hTS), ← nnvolume_def, cameronMartinDrift_def]

private lemma integral_cexp_I_mul_wienerIntegralL2 (hW : IsPreBrownianReal W P) (S : ℝ≥0)
    (h : Lp ℝ 2 (timeMeasure S)) :
    ∫ ω, Complex.exp (Complex.I * (hW.wienerIntegralL2 S h ω : ℂ)) ∂P =
      Complex.exp (-((‖h‖ ^ 2 : ℂ) / 2)) := by
  have hcm := complexMGF_gaussianReal (hW.hasLaw_wienerIntegralL2 S h) Complex.I
  simp only [complexMGF, Complex.ofReal_zero, mul_zero, zero_add, Complex.I_sq, mul_neg,
    mul_one, NNReal.coe_pow, coe_nnNorm] at hcm
  simpa [neg_div] using hcm

private lemma integral_cexp_wienerIntegralL2_add_I_mul (hW : IsPreBrownianReal W P) (S : ℝ≥0)
    (f h : Lp ℝ 2 (timeMeasure S)) :
    ∫ ω, Complex.exp ((hW.wienerIntegralL2 S f ω : ℂ) +
      (hW.wienerIntegralL2 S h ω : ℂ) * Complex.I) ∂P =
      Complex.exp (((‖f‖ ^ 2 - ‖h‖ ^ 2) / 2 : ℝ) + (⟪h, f⟫_ℝ : ℂ) * Complex.I) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  by_cases hf0 : ‖f‖ = 0
  · have hf_eq : f = 0 := norm_eq_zero.mp hf0; subst hf_eq
    have hae : (fun ω ↦ Complex.exp ((hW.wienerIntegralL2 S 0 ω : ℂ) +
        (hW.wienerIntegralL2 S h ω : ℂ) * Complex.I)) =ᵐ[P]
        fun ω ↦ Complex.exp (Complex.I * (hW.wienerIntegralL2 S h ω : ℂ)) := by
      rw [map_zero]; filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; rw [hω]; simp [mul_comm]
    rw [integral_congr_ae hae, integral_cexp_I_mul_wienerIntegralL2, norm_zero, inner_zero_right]
    congr 1; push_cast; ring
  · let α := ⟪h, f⟫_ℝ / ‖f‖ ^ 2; let hp : Lp ℝ 2 (timeMeasure S) := h - α • f
    have horth : ⟪hp, f⟫_ℝ = 0 := by
      dsimp [hp, α]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hf0), sub_self]
    have hpyth : ‖hp‖ ^ 2 = ‖h‖ ^ 2 - α ^ 2 * ‖f‖ ^ 2 := by
      have hsq : ‖h‖ ^ 2 = ‖hp‖ ^ 2 + 2 * ⟪hp, α • f⟫_ℝ + ‖α • f‖ ^ 2 := by
        conv_lhs => rw [show h = hp + α • f by simp [hp]]
        rw [norm_add_sq_real]
      rw [real_inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hsq; linarith
    have hae : (fun ω ↦ Complex.exp ((hW.wienerIntegralL2 S f ω : ℂ) +
        (hW.wienerIntegralL2 S h ω : ℂ) * Complex.I)) =ᵐ[P]
        fun ω ↦ Complex.exp (Complex.I * (hW.wienerIntegralL2 S hp ω : ℂ)) *
          Complex.exp ((1 + (α : ℂ) * Complex.I) * (hW.wienerIntegralL2 S f ω : ℂ)) := by
      rw [show hW.wienerIntegralL2 S h = hW.wienerIntegralL2 S hp + α • hW.wienerIntegralL2 S f by
        conv_lhs => rw [show h = hp + α • f by simp [hp]]
        rw [map_add, map_smul]]
      filter_upwards [Lp.coeFn_add (hW.wienerIntegralL2 S hp) (α • hW.wienerIntegralL2 S f),
        Lp.coeFn_smul α (hW.wienerIntegralL2 S f)] with ω hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [integral_congr_ae hae]
    have hmeas1 : Measurable (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) := by fun_prop
    have hmeas2 : Measurable (fun x : ℝ ↦
        Complex.exp ((1 + (α : ℂ) * Complex.I) * (x : ℂ))) := by fun_prop
    have hmul := (((hW.indepFun_wienerIntegralL2_iff S hp f).mpr horth).comp hmeas1 hmeas2
      ).integral_fun_mul_eq_mul_integral
      (hmeas1.comp_aemeasurable (Lp.stronglyMeasurable _).aemeasurable).aestronglyMeasurable
      (hmeas2.comp_aemeasurable (Lp.stronglyMeasurable _).aemeasurable).aestronglyMeasurable
    simp only [Function.comp_def] at hmul; rw [hmul, integral_cexp_I_mul_wienerIntegralL2]
    have hm2 := complexMGF_gaussianReal (hW.hasLaw_wienerIntegralL2 S f) (1 + (α : ℂ) * Complex.I)
    simp only [complexMGF, Complex.ofReal_zero, mul_zero, zero_add, NNReal.coe_pow,
      coe_nnNorm] at hm2
    rw [hm2, ← Complex.exp_add]; congr 1
    have hpythC : (‖hp‖ : ℂ) ^ 2 = (‖h‖ : ℂ) ^ 2 - (α : ℂ) ^ 2 * (‖f‖ : ℂ) ^ 2 := by
      exact_mod_cast hpyth
    have hα_mul : (α : ℂ) * (‖f‖ : ℂ) ^ 2 = (⟪h, f⟫_ℝ : ℂ) := by
      exact_mod_cast (div_mul_cancel₀ ⟪h, f⟫_ℝ (pow_ne_zero 2 hf0))
    rw [hpythC]; push_cast
    linear_combination (‖f‖ : ℂ) ^ 2 * (α : ℂ) ^ 2 / 2 * Complex.I_sq + (hα_mul * Complex.I)

private lemma cameronMartin_charFun_toLp_eq (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) (I : Finset ℝ≥0)
    (hmW' : AEMeasurable
      (fun ω ↦ WithLp.toLp 2 (I.restrict (fun t ↦ W t ω - cameronMartinDrift T g t)))
      (cameronMartinMeasure hW T hg)) (u : EuclideanSpace ℝ I) :
    charFun ((cameronMartinMeasure hW T hg).map
      (fun ω ↦ WithLp.toLp 2 (I.restrict (fun t ↦ W t ω - cameronMartinDrift T g t)))) u =
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (I.restrict (W · ω)))) u := by
  classical
  let c : I → ℝ := fun i ↦ u i
  have hinner_eq : ∀ x : I → ℝ, ⟪u, WithLp.toLp 2 x⟫_ℝ = ∑ i : I, c i * x i := fun x ↦ by
    simp [PiLp.inner_apply, c, mul_comm]
  let S := max T (I.sup id)
  have hTS : T ≤ S := le_max_left _ _
  have hiS : ∀ i : I, i.1 ≤ S := fun i ↦ (Finset.le_sup (f := id) i.2).trans (le_max_right _ _)
  let f := (extend_timeMeasure_memLp hTS hg).toLp (Set.indicator (Ioc 0 T) g)
  let h : Lp ℝ 2 (timeMeasure S) := ∑ i : I, c i • indicatorConstLp (μ := timeMeasure S) 2
    (s := Ioc 0 i.1) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
  have hnorm_f : ‖f‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
    have h2 : ‖hW.wienerIntegralL2 S f‖ = ‖hW.wienerIntegralL2 T (hg.toLp g)‖ :=
      congrArg norm (wienerIntegralL2_extend_horizon hW hTS hg)
    rw [hW.norm_wienerIntegralL2, hW.norm_wienerIntegralL2] at h2; rw [h2]
  have hinner_hf : ⟪h, f⟫_ℝ = ⟪u, WithLp.toLp 2 (I.restrict (cameronMartinDrift T g))⟫_ℝ := by
    rw [hinner_eq]; dsimp [h]; rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_indicator_extend_eq_cameronMartinDrift hTS i.1 hg]
  have hWh_ae : (hW.wienerIntegralL2 S h : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ⟪u, WithLp.toLp 2 (I.restrict (W · ω))⟫_ℝ := by
    rw [show hW.wienerIntegralL2 S h = ∑ i : I, c i • hW.toL2 i.1 by
      dsimp [h]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le S (zero_le : (0 : ℝ≥0) ≤ i.1) 1,
        one_smul, min_eq_left (hiS i), min_eq_left (zero_le : (0 : ℝ≥0) ≤ S),
        hW.toL2_zero, sub_zero]]
    have hcoe_terms : ∀ᵐ ω ∂P, ∀ i : I, (c i • hW.toL2 i.1 : Lp ℝ 2 P) ω = c i * W i.1 ω := by
      rw [ae_all_iff]; intro i
      filter_upwards [Lp.coeFn_smul (c i) (hW.toL2 i.1), hW.coeFn_toL2 i.1] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : I ↦ c i • hW.toL2 i.1),
      hcoe_terms] with ω hsum hterms
    rw [hsum, Finset.sum_apply, hinner_eq]; exact Finset.sum_congr rfl fun i _ ↦ hterms i
  have hmW : AEMeasurable (fun ω ↦ WithLp.toLp 2 (I.restrict (W · ω))) P :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp_aemeasurable (hW.hasLaw I).aemeasurable
  have hrhs : charFun (P.map (fun ω ↦ WithLp.toLp 2 (I.restrict (W · ω)))) u =
      Complex.exp (-((‖h‖ ^ 2 : ℂ) / 2)) := by
    rw [charFun_apply, integral_map hmW (by fun_prop)]
    have hcongr : (fun ω ↦ Complex.exp ((⟪WithLp.toLp 2 (I.restrict (W · ω)), u⟫_ℝ : ℂ) *
        Complex.I)) =ᵐ[P] fun ω ↦ Complex.exp (Complex.I * (hW.wienerIntegralL2 S h ω : ℂ)) :=
      hWh_ae.mono fun ω hω ↦ by dsimp only; rw [real_inner_comm, hω, mul_comm]
    rw [integral_congr_ae hcongr, integral_cexp_I_mul_wienerIntegralL2]
  rw [hrhs, charFun_apply, integral_map hmW' (by fun_prop), cameronMartinMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_ofReal_wienerCameronMartinDensity hW T hg)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun ω ↦ (ENNReal.ofReal (wienerCameronMartinDensity hW T hg ω)).toReal •
      Complex.exp ((⟪WithLp.toLp 2 (I.restrict (fun t ↦ W t ω - cameronMartinDrift T g t)), u⟫_ℝ
        : ℂ) * Complex.I))
      =ᵐ[P] fun ω ↦ Complex.exp (-(‖f‖ ^ 2 / 2 : ℝ) - (⟪h, f⟫_ℝ : ℂ) * Complex.I) *
        Complex.exp ((hW.wienerIntegralL2 S f ω : ℂ) +
          (hW.wienerIntegralL2 S h ω : ℂ) * Complex.I) := by
    have hf_eq := wienerIntegralL2_extend_horizon hW hTS hg
    filter_upwards [hWh_ae] with ω hω
    rw [wienerCameronMartinDensity_def, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Complex.real_smul, ← hf_eq, ← hnorm_f, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hsub : ⟪WithLp.toLp 2 (I.restrict (fun t ↦ W t ω - cameronMartinDrift T g t)), u⟫_ℝ =
        ⟪u, WithLp.toLp 2 (I.restrict (W · ω))⟫_ℝ -
          ⟪u, WithLp.toLp 2 (I.restrict (cameronMartinDrift T g))⟫_ℝ := by
      rw [real_inner_comm, ← inner_sub_right]; congr 1
    rw [hsub, ← hω, ← hinner_hf]; push_cast; ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_cexp_wienerIntegralL2_add_I_mul hW S f h, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma map_eq_of_map_toLp_eq {μ ν : Measure Ω} {I : Finset ℝ≥0}
    {X Y : Ω → I → ℝ} (hmX : AEMeasurable X μ) (hmY : AEMeasurable Y ν)
    (h : μ.map (fun ω ↦ WithLp.toLp 2 (X ω)) = ν.map (fun ω ↦ WithLp.toLp 2 (Y ω))) :
    μ.map X = ν.map Y := by
  let e : (I → ℝ) ≃ᵐ EuclideanSpace ℝ I := MeasurableEquiv.toLp 2 (I → ℝ)
  have h1 := AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable
    (e.measurable.comp_aemeasurable hmX)
  have h2 := AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable
    (e.measurable.comp_aemeasurable hmY)
  have hc1 : e.symm ∘ e ∘ X = X := funext fun ω ↦ e.symm_apply_apply _
  have hc2 : e.symm ∘ e ∘ Y = Y := funext fun ω ↦ e.symm_apply_apply _
  rw [hc1] at h1; rw [hc2] at h2; rw [← h1, ← h2]; exact congrArg (Measure.map e.symm) h

/-- **Deterministic-drift Cameron–Martin / Girsanov theorem (pre-Brownian)**: for any pre-Brownian
motion `W` under `P`, horizon `T : ℝ≥0`, and `g ∈ L²(timeMeasure T)`, the drift-shifted process
`fun t ω ↦ W t ω - cameronMartinDrift T g t` is a pre-Brownian motion under
`cameronMartinMeasure hW T hg`. -/
theorem isPreBrownianReal_cameronMartin_sub (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    IsPreBrownianReal (fun t ω ↦ W t ω - cameronMartinDrift T g t)
      (cameronMartinMeasure hW T hg) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have := isProbabilityMeasure_cameronMartinMeasure hW T hg
  have hQ_ac : cameronMartinMeasure hW T hg ≪ P := by
    rw [cameronMartinMeasure_def]; exact withDensity_absolutelyContinuous P _
  refine ⟨fun I ↦ ?_⟩
  have hmY : AEMeasurable (fun ω ↦ I.restrict (W · ω)) P := (hW.hasLaw I).aemeasurable
  have hmX : AEMeasurable (fun ω ↦ I.restrict (fun t ↦ W t ω - cameronMartinDrift T g t))
      (cameronMartinMeasure hW T hg) :=
    ((measurable_id.sub (measurable_const (a := I.restrict (cameronMartinDrift T g)))
      ).comp_aemeasurable hmY).mono_ac hQ_ac
  have he := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  have hm1 := he.comp_aemeasurable hmX; have hm2 := he.comp_aemeasurable hmY
  have := (Measure.isProbabilityMeasure_map_iff hm1).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hm2).mpr inferInstance
  refine ⟨hmX, ?_⟩
  rw [← (hW.hasLaw I).map_eq]
  exact map_eq_of_map_toLp_eq hmX hmY
    (Measure.ext_of_charFun (funext (cameronMartin_charFun_toLp_eq hW T hg I hm1)))

/-- Continuity of the deterministic Cameron–Martin drift `cameronMartinDrift T g`. -/
theorem continuous_cameronMartinDrift (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeMeasure T)) : Continuous (cameronMartinDrift T g) := by
  have hg1 : IntegrableOn g (Ioc 0 T) nnvolume := by
    have h1 := hg.integrable one_le_two; rwa [timeMeasure_def, ← nnvolume_def] at h1
  let g0 : ℝ≥0 → ℝ := (Ioc 0 T).indicator g
  have hcont := continuous_integral_Ioc_of_forall_integrable fun R : ℝ≥0 ↦
    ((integrable_indicator_iff measurableSet_Ioc).mpr hg1).integrableOn (s := Ioc 0 R)
  have hEq : cameronMartinDrift T g = fun t ↦ ∫ u in Ioc 0 (min t T), g0 u ∂nnvolume := by
    ext t; rw [cameronMartinDrift_def]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      have hm : u ∈ Ioc 0 T := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩; simp [g0, hm]
  rw [hEq]; exact hcont.comp (continuous_id.min continuous_const)

/-- **Deterministic-drift Cameron–Martin / Girsanov theorem (continuous Brownian motion)**:
for any Brownian motion `W` under `P`, `T : ℝ≥0`, and `g ∈ L²(timeMeasure T)`, the drift-shifted
process `W - cameronMartinDrift T g` is a Brownian motion under `cameronMartinMeasure`. -/
theorem isBrownianReal_cameronMartin_sub (hW : IsBrownianReal W P) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) :
    IsBrownianReal (fun t ω ↦ W t ω - cameronMartinDrift T g t)
      (cameronMartinMeasure hW.toIsPreBrownianReal T hg) where
  toIsPreBrownianReal := isPreBrownianReal_cameronMartin_sub hW.toIsPreBrownianReal T hg
  cont := by
    have hW_cont : ∀ᵐ ω ∂cameronMartinMeasure hW.toIsPreBrownianReal T hg,
        Continuous (fun t ↦ W t ω) := (withDensity_absolutelyContinuous _ _) hW.cont
    exact hW_cont.mono fun _ hω ↦ hω.sub (continuous_cameronMartinDrift T hg)

/-- **Cameron–Martin expectation change-of-variables formula**: for measurable pre-Brownian `W`,
`g ∈ L²(timeMeasure T)`, and measurable `F : (ℝ≥0 → ℝ) → ℝ`,
`∫ ω, F (W · ω + G ·) ∂P = ∫ ω, wienerCameronMartinDensity hW T hg ω * F (W · ω) ∂P`. -/
theorem integral_comp_add_cameronMartinDrift (hW : IsPreBrownianReal W P)
    (hW_meas : ∀ t, Measurable (W t)) (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T))
    {F : (ℝ≥0 → ℝ) → ℝ} (hF : Measurable F) :
    ∫ ω, F (fun t ↦ W t ω + cameronMartinDrift T g t) ∂P =
      ∫ ω, wienerCameronMartinDensity hW T hg ω * F (fun t ↦ W t ω) ∂P := by
  let Q := cameronMartinMeasure hW T hg; let G := cameronMartinDrift T g
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - G t
  have hW' := isPreBrownianReal_cameronMartin_sub hW T hg
  have hW'_meas : ∀ t, Measurable (W' t) := fun t ↦ (hW_meas t).sub measurable_const
  obtain ⟨_, hmap1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hW_meas
    hW.isGaussianProcess (fun t ↦ hW.integral_eval t) (fun s t ↦ hW.covariance_eval s t)
  obtain ⟨_, hmap2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hW'_meas
    hW'.isGaussianProcess (fun t ↦ hW'.integral_eval t) (fun s t ↦ hW'.covariance_eval s t)
  let Φ : (ℝ≥0 → ℝ) → ℝ := fun x ↦ F (fun t ↦ x t + G t)
  have hΦ : Measurable Φ :=
    hF.comp (measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t).add measurable_const)
  calc ∫ ω, F (fun t ↦ W t ω + G t) ∂P
      = ∫ x, Φ x ∂(P.map (fun ω t ↦ W t ω)) :=
        (integral_map (measurable_pi_iff.mpr hW_meas).aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ x, Φ x ∂(Q.map (fun ω t ↦ W' t ω)) := by rw [hmap1, hmap2]
    _ = ∫ ω, Φ (fun t ↦ W' t ω) ∂Q :=
        integral_map (measurable_pi_iff.mpr hW'_meas).aemeasurable hΦ.aestronglyMeasurable
    _ = ∫ ω, F (fun t ↦ W t ω) ∂Q := integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Φ, W'])
    _ = ∫ ω, wienerCameronMartinDensity hW T hg ω * F (fun t ↦ W t ω) ∂P := by
        dsimp only [Q]
        rw [cameronMartinMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
          (aemeasurable_ofReal_wienerCameronMartinDensity hW T hg)
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        have hnn : 0 ≤ wienerCameronMartinDensity hW T hg ω := (Real.exp_pos _).le
        dsimp only; rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]

private lemma toReal_eLpNorm_ofReal_eq {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f P) :
    (eLpNorm f (ENNReal.ofReal r) P).toReal = (∫ ω, |f ω| ^ r ∂P) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hr.le, ← ENNReal.toReal_rpow]
  congr 1
  have hm : AEStronglyMeasurable (fun ω ↦ |f ω| ^ r) P :=
    (hf.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hm]
  congr 1
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

private lemma memLp_wienerCameronMartinDensity (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T)) {q : ℝ} (hq : 1 ≤ q) :
    MemLp (wienerCameronMartinDensity hW T hg) (ENNReal.ofReal q) P := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hlaw := hW.hasLaw_wienerIntegralL2 T (hg.toLp g)
  have hae : AEStronglyMeasurable (wienerCameronMartinDensity hW T hg) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((Lp.stronglyMeasurable _).aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := ‖hg.toLp g‖₊ ^ 2) q
  rw [← hlaw.map_eq] at h1
  have hpow : Integrable (fun ω ↦ (wienerCameronMartinDensity hW T hg ω) ^ q) P := by
    rw [show (fun ω ↦ (wienerCameronMartinDensity hW T hg ω) ^ q) = fun ω ↦
        Real.exp (-(q * (‖hg.toLp g‖ ^ 2 / 2))) *
          Real.exp (q * hW.wienerIntegralL2 T (hg.toLp g) ω) by
      ext ω
      rw [wienerCameronMartinDensity_def, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring]
    exact ((integrable_map_measure h1.aestronglyMeasurable hlaw.aemeasurable).mp h1).const_mul _
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hae, ENNReal.toReal_ofReal hq0.le]
  have hlt : ∫⁻ ω, ‖wienerCameronMartinDensity hW T hg ω‖ₑ ^ q ∂P < ∞ := by
    rw [show (fun ω ↦ ‖wienerCameronMartinDensity hW T hg ω‖ₑ ^ q) =
        fun ω ↦ ‖(wienerCameronMartinDensity hW T hg ω) ^ q‖ₑ by
      ext ω; have hpos : 0 < wienerCameronMartinDensity hW T hg ω := Real.exp_pos _
      rw [Real.eNorm_eq_ofReal hpos.le, ENNReal.ofReal_rpow_of_pos hpos,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hpos.le _)]]
    exact hpow.hasFiniteIntegral
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

/-- **Hölder Cameron–Martin perturbation bound**: for conjugate exponents `p, q > 1`
(`p.HolderConjugate q`) and measurable `F : (ℝ≥0 → ℝ) → ℝ` with `F ∘ W ∈ L^p(P)`,
`|∫ F(W + G) dP - ∫ F(W) dP| ≤ ‖exp(ξ - ‖g‖²/2) - 1‖_{L^q(P)} · ‖F(W)‖_{L^p(P)}`. -/
theorem abs_integral_add_cameronMartinDrift_sub_le_holder (hW : IsPreBrownianReal W P)
    (hW_meas : ∀ t, Measurable (W t)) (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T))
    {p q : ℝ} (hpq : p.HolderConjugate q) {F : (ℝ≥0 → ℝ) → ℝ} (hF : Measurable F)
    (hFW : MemLp (fun ω ↦ F (fun t ↦ W t ω)) (ENNReal.ofReal p) P) :
    |(∫ ω, F (fun t ↦ W t ω + cameronMartinDrift T g t) ∂P) -
      ∫ ω, F (fun t ↦ W t ω) ∂P| ≤
      (eLpNorm (fun ω ↦ wienerCameronMartinDensity hW T hg ω - 1) (ENNReal.ofReal q) P).toReal *
        (eLpNorm (fun ω ↦ F (fun t ↦ W t ω)) (ENNReal.ofReal p) P).toReal := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let Z := wienerCameronMartinDensity hW T hg; let Y : Ω → ℝ := fun ω ↦ F (fun t ↦ W t ω)
  have hp1 : 1 < p := (inv_lt_one_iff₀.mp (by
    linarith [hpq.inv_add_inv_eq_one, inv_pos.mpr hpq.symm.pos])).resolve_left hpq.pos.not_ge
  have hq1 : 1 < q := (inv_lt_one_iff₀.mp (by
    linarith [hpq.inv_add_inv_eq_one, inv_pos.mpr hpq.pos])).resolve_left hpq.symm.pos.not_ge
  have hZ_q := memLp_wienerCameronMartinDensity hW T hg hq1.le
  have hZ1_q : MemLp (fun ω ↦ Z ω - 1) (ENNReal.ofReal q) P := hZ_q.sub (memLp_const 1)
  have hZY_int : Integrable (fun ω ↦ Z ω * Y ω) P := by
    refine ⟨hZ_q.aestronglyMeasurable.mul hFW.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun ω ↦ ‖Z ω * Y ω‖ₑ) = fun ω ↦ ‖Z ω‖ₑ * ‖Y ω‖ₑ by
      ext _; rw [eNorm_mul]]
    have hZq : (∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P) ^ (1 / q) < ∞ := by
      have h := hZ_q.eLpNorm_lt_top
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
        ENNReal.ofReal_ne_top hZ_q.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.symm.pos.le] at h
    have hYp : (∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P) ^ (1 / p) < ∞ := by
      have h := hFW.eLpNorm_lt_top
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
        ENNReal.ofReal_ne_top hFW.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.pos.le] at h
    exact (ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq.symm
      hZ_q.aestronglyMeasurable.eNorm hFW.aestronglyMeasurable.eNorm).trans_lt
      (ENNReal.mul_lt_top hZq hYp)
  rw [integral_comp_add_cameronMartinDrift hW hW_meas T hg hF,
    ← integral_sub hZY_int (hFW.integrable (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)),
    show (fun ω ↦ Z ω * Y ω - Y ω) = fun ω ↦ (Z ω - 1) * Y ω by ext _; ring]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (ae_of_all _ fun ω ↦ abs_nonneg (Z ω - 1)) (ae_of_all _ fun ω ↦ abs_nonneg (Y ω))
    hZ1_q.abs hFW.abs
  calc |∫ ω, (Z ω - 1) * Y ω ∂P|
      ≤ ∫ ω, |Z ω - 1| * |Y ω| ∂P := by
        simpa only [abs_mul] using abs_integral_le_integral_abs (f := fun ω ↦ (Z ω - 1) * Y ω)
    _ ≤ (∫ ω, |Z ω - 1| ^ q ∂P) ^ (1 / q) * (∫ ω, |Y ω| ^ p ∂P) ^ (1 / p) := hcs
    _ = (eLpNorm (fun ω ↦ Z ω - 1) (ENNReal.ofReal q) P).toReal *
          (eLpNorm Y (ENNReal.ofReal p) P).toReal := by
        rw [toReal_eLpNorm_ofReal_eq hpq.symm.pos hZ1_q.aestronglyMeasurable,
          toReal_eLpNorm_ofReal_eq hpq.pos hFW.aestronglyMeasurable]

/-- **$L^2$ Cameron–Martin perturbation bound**: for any measurable `F : (ℝ≥0 → ℝ) → ℝ` with
`F ∘ W ∈ L²(P)` and `σ = ‖hg.toLp g‖`,
`|∫ F(W + G) dP - ∫ F(W) dP| ≤ √(exp(σ²) - 1) (∫ F(W)² dP)^{1/2} ≤ σ exp(σ²/2) (∫ F(W)² dP)^{1/2}`.
-/
theorem abs_integral_add_cameronMartinDrift_sub_le_L2 (hW : IsPreBrownianReal W P)
    (hW_meas : ∀ t, Measurable (W t)) (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : MemLp g 2 (timeMeasure T))
    {F : (ℝ≥0 → ℝ) → ℝ} (hF : Measurable F)
    (hFW : MemLp (fun ω ↦ F (fun t ↦ W t ω)) 2 P) :
    |(∫ ω, F (fun t ↦ W t ω + cameronMartinDrift T g t) ∂P) -
      ∫ ω, F (fun t ↦ W t ω) ∂P| ≤
      Real.sqrt (Real.exp (‖hg.toLp g‖ ^ 2) - 1) *
        (∫ ω, (F (fun t ↦ W t ω)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ∧
    Real.sqrt (Real.exp (‖hg.toLp g‖ ^ 2) - 1) *
        (∫ ω, (F (fun t ↦ W t ω)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      ‖hg.toLp g‖ * Real.exp (‖hg.toLp g‖ ^ 2 / 2) *
        (∫ ω, (F (fun t ↦ W t ω)) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have := hW.isGaussianProcess.isProbabilityMeasure; let σ := ‖hg.toLp g‖
  have hH := abs_integral_add_cameronMartinDrift_sub_le_holder hW hW_meas T hg
    Real.HolderConjugate.two_two hF (by rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num])
  have hZ2_mem := memLp_wienerCameronMartinDensity hW T hg (q := 2) (by norm_num)
  have hZ2 : Integrable (fun ω ↦ (wienerCameronMartinDensity hW T hg ω) ^ 2) P := by
    have h2 : MemLp (wienerCameronMartinDensity hW T hg) 2 P := by
      rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hZ2_mem
    exact (memLp_two_iff_integrable_sq h2.aestronglyMeasurable).mp h2
  have hZ2_int : ∫ ω, (wienerCameronMartinDensity hW T hg ω) ^ 2 ∂P = Real.exp (σ ^ 2) := by
    have hmgf := mgf_gaussianReal (hW.hasLaw_wienerIntegralL2 T (hg.toLp g)) 2
    simp only [mgf, zero_mul, zero_add, NNReal.coe_pow, coe_nnNorm] at hmgf
    rw [show (fun ω ↦ (wienerCameronMartinDensity hW T hg ω) ^ 2) = fun ω ↦
        Real.exp (-(σ ^ 2)) * Real.exp (2 * hW.wienerIntegralL2 T (hg.toLp g) ω) by
      ext ω
      rw [wienerCameronMartinDensity_def, sq, ← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp [σ]; ring, integral_const_mul, hmgf, ← Real.exp_add]
    congr 1; dsimp [σ]; ring
  have hZ1_sq : ∫ ω, (wienerCameronMartinDensity hW T hg ω - 1) ^ 2 ∂P = Real.exp (σ ^ 2) - 1 := by
    have hsub := hZ2.sub ((integrable_wienerCameronMartinDensity hW T hg).const_mul 2)
    have h2 : ∫ ω, (wienerCameronMartinDensity hW T hg ω - 1) ^ 2 ∂P =
        ∫ ω, (wienerCameronMartinDensity hW T hg ω ^ 2 -
          2 * wienerCameronMartinDensity hW T hg ω) + 1 ∂P :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hadd : ∫ ω, (wienerCameronMartinDensity hW T hg ω ^ 2 -
          2 * wienerCameronMartinDensity hW T hg ω) + (1 : ℝ) ∂P =
        (∫ ω, wienerCameronMartinDensity hW T hg ω ^ 2 -
          2 * wienerCameronMartinDensity hW T hg ω ∂P) + ∫ _ : Ω, (1 : ℝ) ∂P := by
      simpa only [Pi.sub_apply] using integral_add hsub (integrable_const (1 : ℝ))
    rw [h2, hadd, integral_sub hZ2 ((integrable_wienerCameronMartinDensity hW T hg).const_mul 2),
      integral_const_mul, hZ2_int, integral_wienerCameronMartinDensity hW T hg, integral_const]
    simp; ring
  have hL := toReal_eLpNorm_ofReal_eq (by norm_num : (0 : ℝ) < 2)
    ((hZ2_mem.sub (memLp_const 1)).aestronglyMeasurable)
  have hR := toReal_eLpNorm_ofReal_eq (by norm_num : (0 : ℝ) < 2) hFW.aestronglyMeasurable
  simp only [Real.rpow_two, sq_abs] at hL hR
  change (eLpNorm (fun ω ↦ wienerCameronMartinDensity hW T hg ω - 1) (ENNReal.ofReal 2) P).toReal =
    (∫ ω, (wienerCameronMartinDensity hW T hg ω - 1) ^ 2 ∂P) ^ (1 / 2 : ℝ) at hL
  rw [hL, hR, hZ1_sq, ← Real.sqrt_eq_rpow] at hH
  refine ⟨hH, mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)⟩
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(σ ^ 2))) (Real.exp_pos (σ ^ 2)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have hsqrt := Real.sqrt_le_sqrt (show Real.exp (σ ^ 2) - 1 ≤ σ ^ 2 * Real.exp (σ ^ 2) by
    linarith)
  rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  refine hsqrt.trans_eq ?_; congr 1; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring

/-- **Nontrivial witness (`H = 1 / 2` constant shift matches standard Brownian Girsanov)**:
at `H = 1 / 2`, `lemKRhoConst (1 / 2) = 1 / 2`, `constShiftDensity (1 / 2) v s δ r` reduces to
the step drift `(δ / (s - v)) · 1_{(v, s]}(r)` on `(v, T]`, and tilting canonical pre-Brownian
motion on `[0, T]` (`0 ≤ v < s`) by this step drift yields a pre-Brownian motion with exact
shift `δ` on `[s, T]`. -/
theorem constShiftDensity_half_brownian_witness {v s T : ℝ≥0} (hvs : v < s) (δ : ℝ) :
    lemKRhoConst (1 / 2) = 1 / 2 ∧
    (∀ r ∈ Ioc (v : ℝ) T, constShiftDensity (1 / 2) v s δ r =
      if r ≤ s then δ / ((s : ℝ) - v) else 0) ∧
    ∃ (hg : MemLp ((Ioc v s).indicator (fun _ : ℝ≥0 ↦ δ / ((s : ℝ) - v))) 2 (timeMeasure T)),
      IsPreBrownianReal
        (fun t ω ↦ ω t - cameronMartinDrift T
          ((Ioc v s).indicator (fun _ : ℝ≥0 ↦ δ / ((s : ℝ) - v))) t)
        (cameronMartinMeasure BrownianReal.isPreBrownianReal_eval T hg) ∧
      ∀ r ∈ Icc s T, cameronMartinDrift T
        ((Ioc v s).indicator (fun _ : ℝ≥0 ↦ δ / ((s : ℝ) - v))) r = δ := by
  have hlemK : lemKRhoConst (1 / 2) = 1 / 2 := by rw [lemKRhoConst_def]; norm_num [Real.Gamma_one]
  have hdens : ∀ r ∈ Ioc (v : ℝ) T, constShiftDensity (1 / 2) v s δ r =
      if r ≤ s then δ / ((s : ℝ) - v) else 0 := fun r _ ↦ by
    rw [constShiftDensity_def]; norm_num [Real.Gamma_one]
    by_cases hsr : (s : ℝ) < r
    · simp [hsr, not_le.mpr hsr]
    · simp [hsr, not_lt.mp hsr]
  have hg : MemLp ((Ioc v s).indicator (fun _ : ℝ≥0 ↦ δ / ((s : ℝ) - v))) 2 (timeMeasure T) :=
    (memLp_const (δ / ((s : ℝ) - v))).indicator measurableSet_Ioc.nullMeasurableSet
  refine ⟨hlemK, hdens, hg,
    isPreBrownianReal_cameronMartin_sub BrownianReal.isPreBrownianReal_eval T hg, fun r hr ↦ ?_⟩
  rw [cameronMartinDrift_def, min_eq_left hr.2]
  have hsub : Ioc v s ⊆ Ioc 0 r := fun _ hu ↦
    ⟨lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ v) hu.1, hu.2.trans hr.1⟩
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub, setIntegral_const, smul_eq_mul, measureReal_def,
    nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hvs.le]
  have hsv : (s : ℝ) - v ≠ 0 := (sub_pos.mpr (by exact_mod_cast hvs)).ne'
  field_simp [hsv]

end ProbabilityTheory
