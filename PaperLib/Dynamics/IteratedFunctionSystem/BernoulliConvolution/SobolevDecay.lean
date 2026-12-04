module

public import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.Basic
public import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.LittlewoodPaleyKernel
public import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.Transversality

import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.OscillatoryIntegral
import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.ThinnedMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Supercritical Fractional Sobolev Decay across Periodic-Mask Transversality Windows

This module combines the digit-thinned domination (`ThinnedMeasure`), power-series
transversality (`Transversality`), difference-of-Gaussians Littlewood–Paley kernel
(`LittlewoodPaleyKernel`), and 1D Van der Corput integration-by-parts bound
(`OscillatoryIntegral`) to prove power-law dyadic decay and joint fractional Sobolev
integrability of infinite Bernoulli convolutions across $(1/2, 0.712]$. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Window dyadic decay** (`PaperLib.Dynamics.exists_window_sobolevFreqCutoff_decay`): for any
   periodic Boolean mask $p$ of period $P$ with $K$ active residues per period satisfying
   $2^{-K/P} \le \theta < a' < b' < 1$ and uniform transversality along $p$ on $[a', b']$,
   there exist $\beta_0 > 0$ and $C > 0$ such that for all $R \ge 1$,
   $$\int_{a'}^{b'} (r - a')(b' - r)\int_{\mathbb{R}} \Phi_{\mathrm{LP}}(R, \xi)\,
   |\widehat{\mu}_r(\xi)|^2\,d\xi\,dr \le C R^{-\beta_0}.$$
2. **Dyadic Littlewood–Paley to Sobolev lift**
   (`PaperLib.Dynamics.exists_integrable_sobolevWeight_of_freqCutoff_decay`): any power-law cutoff
   decay $O(R^{-\beta_0})$ on $[a', b']$ yields joint integrability of
   $|\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$ on $[a, b] \times \mathbb{R}$ for every
   compact $[a, b] \subset (a', b')$ with $\gamma = \min(\beta_0 / 4, 1 / 4) \in (0, 1 / 2)$.
3. **Covering $(1/2, 0.712]$** (`PaperLib.Dynamics.exists_integrable_sobolevWeight_Icc_le`): gluing
   the three periodic masks from `Transversality` proves joint fractional Sobolev integrability on
   every compact interval $[a, b] \subseteq (1/2, 712/1000]$.

## Main results

- `PaperLib.Dynamics.exists_window_sobolevFreqCutoff_decay`,
  `PaperLib.Dynamics.exists_integrable_sobolevWeight_of_freqCutoff_decay`,
  `PaperLib.Dynamics.exists_integrable_sobolevWeight_Icc_le`.

## References

- Y. Peres and W. Schlag, *Smoothness of projections, Bernoulli convolutions, and the dimension of
  exceptions*, Duke Math. J. **102** (2000), no. 2, 193–251, doi:10.1215/s0012-7094-00-10222-0.
- B. Solomyak, *On the random series $\sum \pm \lambda^n$ (an Erdős problem)*,
  Ann. of Math. **142** (1995), no. 3, 611–625, doi:10.2307/2118556.
-/

public section

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

open BernoulliConvolution

private lemma continuous_sobolevFreqCutoff (R : ℝ) : Continuous (sobolevFreqCutoff R) := by
  rw [show sobolevFreqCutoff R = fun ξ ↦
    Real.exp (-ξ ^ 2 / (2 * R ^ 2)) - Real.exp (-2 * ξ ^ 2 / R ^ 2) from
    funext (sobolevFreqCutoff_def R)]
  fun_prop

private lemma integrable_sobolevFreqCutoff_mul_charFun_sq (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R) :
    Integrable (fun ξ : ℝ ↦ sobolevFreqCutoff R ξ * ‖charFun μ ξ‖ ^ 2) volume := by
  refine (integrable_sobolevFreqCutoff hR).mono'
    ((continuous_sobolevFreqCutoff R).measurable.mul
      (measurable_charFun.norm.pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  have h1 : ‖charFun μ ξ‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (charFun μ ξ), norm_charFun_le_one (μ := μ) ξ]
  rw [Real.norm_of_nonneg (mul_nonneg (sobolevFreqCutoff_nonneg R ξ) (sq_nonneg _))]
  exact mul_le_of_le_one_right (sobolevFreqCutoff_nonneg R ξ) h1

private lemma integrableOn_sobolevFreqCutoff_window {a' b' R : ℝ} (hab' : a' < b') (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ (r - a') * (b' - r) *
      ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2)
      (Set.Ioc a' b') volume := by
  let f₁ : ℝ → ℝ := fun r ↦ (r - a') * (b' - r) *
    ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2
  have hm_ker : Measurable (Function.uncurry fun r ξ : ℝ ↦
      sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) :=
    ((continuous_sobolevFreqCutoff R).measurable.comp measurable_snd).mul
      (measurable_uncurry_charFun_bernoulliConvolution.norm.pow_const 2)
  have hm_f₁ : Measurable f₁ :=
    ((measurable_id.sub measurable_const).mul (measurable_const.sub measurable_id)).mul
      (hm_ker.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  let M_r : ℝ := (b' - a') ^ 2 * (Real.sqrt (2 * Real.pi) * R)
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_r)).mono'
    hm_f₁.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hw0 : 0 ≤ (r - a') * (b' - r) :=
    mul_nonneg (sub_nonneg.mpr hr.1.le) (sub_nonneg.mpr hr.2)
  have hw1 : (r - a') * (b' - r) ≤ (b' - a') ^ 2 := by
    nlinarith [show r - a' ≤ b' - a' by linarith [hr.2],
      show b' - r ≤ b' - a' by linarith [hr.1]]
  have hξ_nn : 0 ≤ ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 :=
    integral_nonneg fun ξ ↦ mul_nonneg (sobolevFreqCutoff_nonneg R ξ) (sq_nonneg _)
  have hξ_le : (∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) ≤
      Real.sqrt (2 * Real.pi) * R := by
    calc (∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2)
        ≤ ∫ ξ : ℝ, sobolevFreqCutoff R ξ := by
          refine integral_mono
            (integrable_sobolevFreqCutoff_mul_charFun_sq (bernoulliConvolution r) hR)
            (integrable_sobolevFreqCutoff hR) fun ξ ↦ ?_
          have h1 : ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (charFun (bernoulliConvolution r) ξ),
              norm_charFun_le_one (μ := bernoulliConvolution r) ξ]
          exact mul_le_of_le_one_right (sobolevFreqCutoff_nonneg R ξ) h1
      _ ≤ Real.sqrt (2 * Real.pi) * R := integral_sobolevFreqCutoff_le hR
  rw [Real.norm_of_nonneg (mul_nonneg hw0 hξ_nn)]
  exact mul_le_mul hw1 hξ_le hξ_nn (by positivity)

private lemma integral_sobolevFreqCutoff_mul_charFun_sq_thinned (p : ℕ → Bool) {R : ℝ}
    (hR : 0 < R) {r : ℝ} :
    ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2 =
      2 * Real.pi * R *
        ∫ q : (ℕ → Bool) × (ℕ → Bool),
          gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
            thinnedBernoulliCodingMap p r q.2))
          ∂(fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure) := by
  let μ0 := fairBernoulliSeqMeasure
  let μ2 := μ0.prod μ0
  let X := thinnedBernoulliCodingMap p r
  let Δ : (ℕ → Bool) × (ℕ → Bool) → ℝ := fun q ↦ X q.1 - X q.2
  have hX_meas : Measurable X := measurable_thinnedBernoulliCodingMap p r
  have hcf_sq : ∀ ξ : ℝ,
      ∫ q : (ℕ → Bool) × (ℕ → Bool),
          Complex.exp (((Δ q * ξ : ℝ) : ℂ) * Complex.I) ∂μ2 =
        ((‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
    have hsplit : (fun q : (ℕ → Bool) × (ℕ → Bool) ↦
          Complex.exp (((Δ q * ξ : ℝ) : ℂ) * Complex.I)) =
        fun q : (ℕ → Bool) × (ℕ → Bool) ↦
          Complex.exp (((X q.1 * ξ : ℝ) : ℂ) * Complex.I) *
            (starRingEnd ℂ) (Complex.exp (((X q.2 * ξ : ℝ) : ℂ) * Complex.I)) := by
      ext ⟨ω₁, ω₂⟩
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      dsimp [Δ]
      push_cast; ring
    have hcf : ∫ ω : ℕ → Bool, Complex.exp (((X ω * ξ : ℝ) : ℂ) * Complex.I) ∂μ0 =
        charFun (thinnedBernoulliConvolution p r) ξ := by
      rw [charFun_apply_real, integral_thinnedBernoulliConvolution p r (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ congrArg Complex.exp ?_)
      dsimp [X]; push_cast; ring
    rw [hsplit, integral_prod_mul
        (fun ω₁ : ℕ → Bool ↦ Complex.exp (((X ω₁ * ξ : ℝ) : ℂ) * Complex.I))
        (fun ω₂ : ℕ → Bool ↦
          (starRingEnd ℂ) (Complex.exp (((X ω₂ * ξ : ℝ) : ℂ) * Complex.I))),
      integral_conj, hcf, Complex.ofReal_pow]
    exact RCLike.mul_conj (charFun (thinnedBernoulliConvolution p r) ξ)
  let F : ℝ → (ℕ → Bool) × (ℕ → Bool) → ℂ := fun ξ q ↦
    (sobolevFreqCutoff R ξ : ℂ) * Complex.exp (((Δ q * ξ : ℝ) : ℂ) * Complex.I)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcut : Measurable (fun p' : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
        (sobolevFreqCutoff R p'.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_sobolevFreqCutoff R).measurable.comp measurable_fst)
    have hΔ_meas : Measurable (fun p' : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦ Δ p'.2) :=
      (hX_meas.comp (measurable_fst.comp measurable_snd)).sub
        (hX_meas.comp (measurable_snd.comp measurable_snd))
    have hexp : Measurable (fun p' : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
        Complex.exp (((Δ p'.2 * p'.1 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (hΔ_meas.mul measurable_fst)).mul
          measurable_const)
    exact hcut.mul hexp
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ2) := by
    have hmaj : Integrable (fun p' : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦ sobolevFreqCutoff R p'.1)
        (volume.prod μ2) :=
      (integrable_sobolevFreqCutoff hR).mul_prod (integrable_const (1 : ℝ) (μ := μ2)) |>.mono'
        ((continuous_sobolevFreqCutoff R).measurable.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun p' ↦ by
          rw [mul_one, Real.norm_of_nonneg (sobolevFreqCutoff_nonneg R p'.1)])
    refine hmaj.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨ξ, q⟩ ↦ ?_)
    dsimp [Function.uncurry, F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevFreqCutoff_nonneg R ξ),
      mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ ξ : ℝ, (∫ q : (ℕ → Bool) × (ℕ → Bool), F ξ q ∂μ2) ∂volume =
      ((∫ ξ : ℝ, sobolevFreqCutoff R ξ *
        ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ ξ : ℝ, ∫ q : (ℕ → Bool) × (ℕ → Bool), F ξ q ∂μ2 =
        ((sobolevFreqCutoff R ξ *
          ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
      dsimp [F]
      rw [integral_const_mul, hcf_sq ξ, Complex.ofReal_mul]
    simp_rw [hinner]
    exact integral_ofReal
  have hrhs : ∫ q : (ℕ → Bool) × (ℕ → Bool), (∫ ξ : ℝ, F ξ q ∂volume) ∂μ2 =
      ((2 * Real.pi * R *
        ∫ q : (ℕ → Bool) × (ℕ → Bool), gaussianDiffKernel (R * Δ q) ∂μ2 : ℝ) : ℂ) := by
    have hinner : ∀ q : (ℕ → Bool) × (ℕ → Bool), ∫ ξ : ℝ, F ξ q ∂volume =
        ((2 * Real.pi * R * gaussianDiffKernel (R * Δ q) : ℝ) : ℂ) := fun q ↦ by
      dsimp [F]
      exact integral_sobolevFreqCutoff_cexp hR (Δ q)
    simp_rw [hinner]
    exact (integral_ofReal (f := fun q : (ℕ → Bool) × (ℕ → Bool) ↦
      2 * Real.pi * R * gaussianDiffKernel (R * Δ q))).trans
      (congrArg Complex.ofReal (integral_const_mul _ _))
  rw [hlhs, hrhs] at hswap
  exact Complex.ofReal_injective hswap

private lemma intervalIntegral_sobolevFreqCutoff_le_disagree_sum
    {p : ℕ → Bool} (hinf : ∀ N : ℕ, ∃ j ≥ N, p j = true)
    {a' b' R : ℝ} (ha' : 0 < a') (hab' : a' < b') (hb' : b' < 1) (hR : 0 < R) :
    let μ2 := fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure
    let G : (ℕ → Bool) × (ℕ → Bool) → ℝ := fun q ↦
      ∫ r in a'..b', (r - a') * (b' - r) *
        gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
          thinnedBernoulliCodingMap p r q.2))
    Integrable G μ2 ∧
    (∫ r in a'..b', (r - a') * (b' - r) *
        ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) ≤
      2 * Real.pi * R * ∑' j : ℕ, ∫ q in thinnedDisagreeSet p j, G q ∂μ2 := by
  intro μ2 G
  let H : ℝ → (ℕ → Bool) × (ℕ → Bool) → ℝ := fun r q ↦
    (r - a') * (b' - r) *
      gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
        thinnedBernoulliCodingMap p r q.2))
  have hH_meas : Measurable (Function.uncurry H) := by
    have hw : Measurable (fun u : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦ (u.1 - a') * (b' - u.1)) :=
      (measurable_fst.sub measurable_const).mul (measurable_const.sub measurable_fst)
    have hX1 : Measurable (fun u : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
        thinnedBernoulliCodingMap p u.1 u.2.1) :=
      (measurable_uncurry_thinnedBernoulliCodingMap p).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hX2 : Measurable (fun u : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
        thinnedBernoulliCodingMap p u.1 u.2.2) :=
      (measurable_uncurry_thinnedBernoulliCodingMap p).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hk : Measurable (fun u : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
        gaussianDiffKernel (R * (thinnedBernoulliCodingMap p u.1 u.2.1 -
          thinnedBernoulliCodingMap p u.1 u.2.2))) :=
      continuous_gaussianDiffKernel.measurable.comp (measurable_const.mul (hX1.sub hX2))
    exact hw.mul hk
  have hH_bd : ∀ r ∈ Set.Icc a' b', ∀ q : (ℕ → Bool) × (ℕ → Bool), |H r q| ≤ 1 := fun r hr q ↦ by
    dsimp [H]
    have hw0 : 0 ≤ (r - a') * (b' - r) := mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)
    have hw1 : (r - a') * (b' - r) ≤ 1 := by
      nlinarith [show r - a' ≤ 1 by linarith [hr.2], show b' - r ≤ 1 by linarith [hr.1]]
    have hk1 : |gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
        thinnedBernoulliCodingMap p r q.2))| ≤ 1 :=
      (abs_gaussianDiffKernel_le _).trans
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    rw [abs_mul, abs_of_nonneg hw0]
    exact (mul_le_mul hw1 hk1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let μI : Measure ℝ := volume.restrict (Set.Ioc a' b')
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hH_int : Integrable (Function.uncurry H) (μI.prod μ2) := by
    refine (integrable_const (1 : ℝ)).mono' hH_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with ⟨r, q⟩ hr
    rw [Real.norm_eq_abs]
    exact hH_bd r ⟨hr.1.le, hr.2⟩ q
  have hG_eq : G = fun q ↦ ∫ r, H r q ∂μI := by
    ext q
    exact intervalIntegral.integral_of_le hab'.le
  have hG_int : Integrable G μ2 := by
    rw [hG_eq]
    exact hH_int.integral_prod_right
  have hswap := integral_integral_swap hH_int
  have hstep1 : (∫ r in a'..b', (r - a') * (b' - r) *
        ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) ≤
      ∫ r in a'..b', (r - a') * (b' - r) *
        ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2 := by
    let f₁ : ℝ → ℝ := fun r ↦ (r - a') * (b' - r) *
      ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2
    let f₂ : ℝ → ℝ := fun r ↦ (r - a') * (b' - r) *
      ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2
    have hpt : ∀ r ∈ Set.Icc a' b', f₁ r ≤ f₂ r := fun r hr ↦ by
      have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hb'⟩
      have hw0 : 0 ≤ (r - a') * (b' - r) :=
        mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)
      refine mul_le_mul_of_nonneg_left ?_ hw0
      refine integral_mono
        (integrable_sobolevFreqCutoff_mul_charFun_sq (bernoulliConvolution r) hR)
        (integrable_sobolevFreqCutoff_mul_charFun_sq (thinnedBernoulliConvolution p r) hR)
        fun ξ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (norm_charFun_bernoulliConvolution_sq_le_thinned p hr_abs ξ)
        (sobolevFreqCutoff_nonneg R ξ)
    have hf₁_int : IntervalIntegrable f₁ volume a' b' :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab'.le).mpr
        (integrableOn_sobolevFreqCutoff_window hab' hR)
    have hf₂_eq : Set.EqOn f₂ (fun r ↦ 2 * Real.pi * R * ∫ q, H r q ∂μ2) (Set.Icc a' b') :=
      fun r _ ↦ by
        dsimp [f₂, H]
        rw [integral_sobolevFreqCutoff_mul_charFun_sq_thinned p hR, integral_const_mul]
        ring
    have hf₂_int : IntervalIntegrable f₂ volume a' b' := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab'.le]
      have hH_left := hH_int.integral_prod_left.const_mul (2 * Real.pi * R)
      refine hH_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hf₂_eq ⟨hr.1.le, hr.2⟩).symm
    exact intervalIntegral.integral_mono_on hab'.le hf₁_int hf₂_int hpt
  have hstep2 : (∫ r in a'..b', (r - a') * (b' - r) *
        ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2) =
      2 * Real.pi * R * ∫ q : (ℕ → Bool) × (ℕ → Bool), G q ∂μ2 := by
    rw [intervalIntegral.integral_of_le hab'.le]
    have hcongr : ∫ r in Set.Ioc a' b', (r - a') * (b' - r) *
          ∫ ξ : ℝ, sobolevFreqCutoff R ξ *
            ‖charFun (thinnedBernoulliConvolution p r) ξ‖ ^ 2 =
        ∫ r in Set.Ioc a' b', 2 * Real.pi * R * ∫ q : (ℕ → Bool) × (ℕ → Bool), H r q ∂μ2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [integral_sobolevFreqCutoff_mul_charFun_sq_thinned p hR]
      dsimp [H]
      rw [integral_const_mul]
      ring
    rw [hcongr, integral_const_mul]
    change 2 * Real.pi * R * ∫ r, (∫ q, H r q ∂μ2) ∂μI = _
    rw [hswap, ← hG_eq]
  have hpart : ∫ q : (ℕ → Bool) × (ℕ → Bool), G q ∂μ2 =
      ∑' j : ℕ, ∫ q in thinnedDisagreeSet p j, G q ∂μ2 := by
    let U : Set ((ℕ → Bool) × (ℕ → Bool)) := ⋃ j : ℕ, thinnedDisagreeSet p j
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion (measurableSet_thinnedDisagreeSet p)
    have hcompl_zero : μ2 Uᶜ = 0 :=
      fairBernoulliSeqMeasure_prod_compl_iUnion_thinnedDisagreeSet_eq_zero hinf
    have hsplit_int : ∫ q, G q ∂μ2 = ∫ q in U, G q ∂μ2 := by
      rw [← integral_add_compl hU_meas hG_int, setIntegral_measure_zero hcompl_zero (f := G),
        add_zero]
    rw [hsplit_int, ← (hasSum_integral_iUnion (measurableSet_thinnedDisagreeSet p)
      (pairwise_disjoint_thinnedDisagreeSet p) hG_int.integrableOn).tsum_eq]
  refine ⟨hG_int, ?_⟩
  rw [← hpart, ← hstep2]
  exact hstep1

private lemma two_rpow_neg_div_mul_pow_le {P K : ℕ} (hP : 0 < P) (j : ℕ) :
    (2 : ℝ)⁻¹ ^ (K * (j / P)) ≤ (2 : ℝ) ^ K * ((2 : ℝ) ^ (-(K : ℝ) / (P : ℝ))) ^ j := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hnat : K * j ≤ (K * (j / P) + K) * P := by
    have hlt : j < (j / P + 1) * P := by
      rw [add_mul, one_mul, mul_comm (j / P) P]
      exact Nat.lt_mul_div_succ j hP
    nlinarith [Nat.le_of_lt hlt]
  have hreal : (K : ℝ) * (j : ℝ) / (P : ℝ) ≤ ((K * (j / P) : ℕ) : ℝ) + (K : ℝ) := by
    rw [div_le_iff₀ hP_pos]
    exact_mod_cast hnat
  have hdiv_eq : (K : ℝ) * (j : ℝ) / (P : ℝ) = -(-(K : ℝ) / (P : ℝ) * (j : ℝ)) := by ring
  have h1 : (2 : ℝ)⁻¹ ^ (K * (j / P)) = (2 : ℝ) ^ (-((K * (j / P) : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  have h2 : (2 : ℝ) ^ K * ((2 : ℝ) ^ (-(K : ℝ) / (P : ℝ))) ^ j =
      (2 : ℝ) ^ ((K : ℝ) + (-(K : ℝ) / (P : ℝ)) * (j : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_natCast _ j,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
  rw [h1, h2]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  linarith [hreal, hdiv_eq]

private lemma exp_neg_le_const_mul_rpow_neg_two {c₂ u_min δ : ℝ}
    (hc₂ : 0 < c₂) (hu_min : 0 < u_min) (hδ : 0 < δ) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ {R u : ℝ}, 1 ≤ R → u_min * R ^ (δ / 2) ≤ u →
      Real.exp (-c₂ * u ^ 2) ≤ C_g * R ^ (-2 : ℝ) := by
  let N_g : ℕ := Nat.ceil (2 / δ)
  have hNg : 2 ≤ (N_g : ℝ) * δ := by
    rw [← div_le_iff₀ hδ]
    exact Nat.le_ceil (2 / δ)
  let C_g : ℝ := (N_g.factorial : ℝ) / (c₂ * u_min ^ 2) ^ N_g
  refine ⟨C_g, by positivity, ?_⟩
  intro R u hR hu_ge
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hu_sq : u_min ^ 2 * R ^ δ ≤ u ^ 2 := by
    calc u_min ^ 2 * R ^ δ
        = (u_min * R ^ (δ / 2)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (R ^ (δ / 2)) 2, ← Real.rpow_mul hR_pos.le]
          ring_nf
      _ ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge 2
  have hx_ge : (c₂ * u_min ^ 2) * R ^ δ ≤ c₂ * u ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu_sq hc₂.le
  have hxN : ((c₂ * u_min ^ 2) ^ N_g) * R ^ (2 : ℝ) ≤ (c₂ * u ^ 2) ^ N_g := by
    have hpow_R : R ^ (2 : ℝ) ≤ (R ^ δ) ^ N_g := by
      rw [← Real.rpow_natCast (R ^ δ) N_g, ← Real.rpow_mul hR_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    calc (c₂ * u_min ^ 2) ^ N_g * R ^ (2 : ℝ)
        ≤ (c₂ * u_min ^ 2) ^ N_g * (R ^ δ) ^ N_g :=
          mul_le_mul_of_nonneg_left hpow_R (by positivity)
      _ = ((c₂ * u_min ^ 2) * R ^ δ) ^ N_g := (mul_pow _ _ _).symm
      _ ≤ (c₂ * u ^ 2) ^ N_g := pow_le_pow_left₀ (by positivity) hx_ge N_g
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hf := Real.pow_div_factorial_le_exp (x := c₂ * u ^ 2) (by positivity) N_g
  rw [show -c₂ * u ^ 2 = -(c₂ * u ^ 2) by ring, Real.exp_neg]
  calc (Real.exp (c₂ * u ^ 2))⁻¹
      ≤ ((c₂ * u ^ 2) ^ N_g / (N_g.factorial : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hf
    _ = (N_g.factorial : ℝ) / (c₂ * u ^ 2) ^ N_g := inv_div _ _
    _ ≤ (N_g.factorial : ℝ) / ((c₂ * u_min ^ 2) ^ N_g * R ^ (2 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hxN
    _ = C_g * R ^ (-2 : ℝ) := by
        dsimp [C_g]; rw [Real.rpow_neg hR_pos.le]; ring

private lemma abs_window_disagree_integral_le_one (p : ℕ → Bool) {a' b' R : ℝ}
    (ha' : 0 < a') (hab' : a' < b') (hb' : b' < 1) (q : (ℕ → Bool) × (ℕ → Bool)) :
    |∫ r in a'..b', (r - a') * (b' - r) *
      gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
        thinnedBernoulliCodingMap p r q.2))| ≤ 1 := by
  let f_q : ℝ → ℝ := fun r ↦ (r - a') * (b' - r) *
    gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
      thinnedBernoulliCodingMap p r q.2))
  have hf_meas : Measurable f_q := by
    have h1 : Measurable (fun r : ℝ ↦ (r - a') * (b' - r)) :=
      (measurable_id.sub measurable_const).mul (measurable_const.sub measurable_id)
    have hX1 : Measurable (fun r : ℝ ↦ thinnedBernoulliCodingMap p r q.1) :=
      (measurable_uncurry_thinnedBernoulliCodingMap p).comp
        (measurable_id.prodMk (measurable_const (a := q.1)))
    have hX2 : Measurable (fun r : ℝ ↦ thinnedBernoulliCodingMap p r q.2) :=
      (measurable_uncurry_thinnedBernoulliCodingMap p).comp
        (measurable_id.prodMk (measurable_const (a := q.2)))
    exact h1.mul (continuous_gaussianDiffKernel.measurable.comp
      (measurable_const.mul (hX1.sub hX2)))
  have h1 : ∀ r ∈ Set.Icc a' b', |f_q r| ≤ 1 := fun r hr ↦ by
    have hw0 : 0 ≤ (r - a') * (b' - r) :=
      mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)
    have hw1 : (r - a') * (b' - r) ≤ 1 := by
      nlinarith [show r - a' ≤ 1 by linarith [hr.2], show b' - r ≤ 1 by linarith [hr.1]]
    have hk1 : |gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
        thinnedBernoulliCodingMap p r q.2))| ≤ 1 :=
      (abs_gaussianDiffKernel_le _).trans
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    dsimp [f_q]
    rw [abs_mul, abs_of_nonneg hw0]
    exact (mul_le_mul hw1 hk1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hf_int : IntervalIntegrable f_q volume a' b' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab'.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    exact h1 r ⟨hr.1.le, hr.2⟩
  have hint_bd : |∫ r in a'..b', f_q r| ≤ ∫ r in a'..b', |f_q r| :=
    intervalIntegral.abs_integral_le_integral_abs hab'.le
  have hmono := intervalIntegral.integral_mono_on hab'.le hf_int.norm
    intervalIntegrable_const
    (fun r hr ↦ by simpa [Real.norm_eq_abs] using h1 r hr)
  calc |∫ r in a'..b', f_q r|
      ≤ ∫ r in a'..b', |f_q r| := hint_bd
    _ ≤ ∫ _r in a'..b', (1 : ℝ) := hmono
    _ = b' - a' := by simp
    _ ≤ 1 := by linarith

private lemma thinnedDisagreeCoeff_mem_ternary (p : ℕ → Bool) (ω₁ ω₂ : ℕ → Bool) (j k : ℕ) :
    thinnedDisagreeCoeff p ω₁ ω₂ j k = -1 ∨
      thinnedDisagreeCoeff p ω₁ ω₂ j k = 0 ∨
      thinnedDisagreeCoeff p ω₁ ω₂ j k = 1 := by
  rw [thinnedDisagreeCoeff_def, thinnedDisagreeSign_def]
  split_ifs
  · cases ω₁ j <;> cases ω₂ j <;> cases ω₁ (j + k) <;> cases ω₂ (j + k) <;> norm_num
  · exact Or.inr (Or.inl rfl)

private lemma abs_window_disagree_integral_le_transversality
    {p : ℕ → Bool} {a' b' δ₁ κ C₁ c₂ C₃ R : ℝ}
    (ha' : 0 < a') (hab' : a' < b') (hb' : b' < 1) (hR_pos : 0 < R)
    (hTr : ∀ (j : ℕ), p j = true → ∀ (c : ℕ → ℝ), (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) →
      (∀ k, p (j + k) = false → c k = 0) →
      ∀ r ∈ Set.Icc a' b',
        δ₁ ≤ |transversalitySeries c r| + κ * |transversalitySeriesDeriv1 c r|)
    (hosc : ∀ (j : ℕ) {T : ℝ}, 0 < T → ∀ (Φ Φ' Φ'' : ℝ → ℝ),
      (∀ r ∈ Set.Icc a' b', HasDerivAt Φ (Φ' r) r) →
      (∀ r ∈ Set.Icc a' b', HasDerivAt Φ' (Φ'' r) r) →
      (∀ r ∈ Set.Icc a' b', |Φ r| ≤ (1 - b')⁻¹) →
      (∀ r ∈ Set.Icc a' b', |Φ' r| ≤ (1 - b')⁻¹ ^ 2) →
      (∀ r ∈ Set.Icc a' b', |Φ'' r| ≤ 2 * (1 - b')⁻¹ ^ 3) →
      (∀ r ∈ Set.Icc a' b', δ₁ ≤ |Φ r| + κ * |Φ' r|) →
      |∫ r in a'..b', (r - a') * (b' - r) * gaussianDiffKernel (T * r ^ j * Φ r)| ≤
        C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (T * a' ^ j)) *
          Real.exp (-c₂ * (T * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2) +
        C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / (T ^ 2 * a' ^ (2 * j)))
    {j : ℕ} {q : (ℕ → Bool) × (ℕ → Bool)} (hq : q ∈ thinnedDisagreeSet p j) :
    |∫ r in a'..b', (r - a') * (b' - r) *
      gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
        thinnedBernoulliCodingMap p r q.2))| ≤
      C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (2 * R * a' ^ j)) *
        Real.exp (-c₂ * (2 * R * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2) +
      C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / ((2 * R) ^ 2 * a' ^ (2 * j)) := by
  let c : ℕ → ℝ := thinnedDisagreeCoeff p q.1 q.2 j
  have hc_tern : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 :=
    thinnedDisagreeCoeff_mem_ternary p q.1 q.2 j
  have hc : ∀ k, |c k| ≤ 1 := fun k ↦ by
    rcases hc_tern k with h | h | h <;> simp [h]
  have hcq : ∀ k, p (j + k) = false → c k = 0 := fun k hk ↦
    thinnedDisagreeCoeff_eq_zero_of_false hk
  let Φ : ℝ → ℝ := transversalitySeries c
  let Φ' : ℝ → ℝ := transversalitySeriesDeriv1 c
  let Φ'' : ℝ → ℝ := transversalitySeriesDeriv2 c
  have hΦ1 : ∀ r ∈ Set.Icc a' b', HasDerivAt Φ (Φ' r) r := fun r hr ↦
    hasDerivAt_transversalitySeries hc (abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hb'⟩)
  have hΦ2 : ∀ r ∈ Set.Icc a' b', HasDerivAt Φ' (Φ'' r) r := fun r hr ↦
    hasDerivAt_transversalitySeriesDeriv1 hc
      (abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hb'⟩)
  have hB0 : ∀ r ∈ Set.Icc a' b', |Φ r| ≤ (1 - b')⁻¹ := fun r hr ↦
    abs_transversalitySeries_le hc (abs_le.mpr ⟨by linarith [hr.1, ha'], hr.2⟩) hb'
  have hB1 : ∀ r ∈ Set.Icc a' b', |Φ' r| ≤ (1 - b')⁻¹ ^ 2 := fun r hr ↦
    abs_transversalitySeriesDeriv1_le hc (abs_le.mpr ⟨by linarith [hr.1, ha'], hr.2⟩) hb'
  have hB2 : ∀ r ∈ Set.Icc a' b', |Φ'' r| ≤ 2 * (1 - b')⁻¹ ^ 3 := fun r hr ↦
    abs_transversalitySeriesDeriv2_le hc (abs_le.mpr ⟨by linarith [hr.1, ha'], hr.2⟩) hb'
  have hTr_j : ∀ r ∈ Set.Icc a' b', δ₁ ≤ |Φ r| + κ * |Φ' r| :=
    hTr j (mem_thinnedDisagreeSet_iff.mp hq).1 c hc_tern hcq
  have hosc_q := hosc j (by positivity : 0 < 2 * R) Φ Φ' Φ'' hΦ1 hΦ2 hB0 hB1 hB2 hTr_j
  have hG_eq_q : (∫ r in a'..b', (r - a') * (b' - r) *
      gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
        thinnedBernoulliCodingMap p r q.2))) =
      ∫ r in a'..b', (r - a') * (b' - r) *
        gaussianDiffKernel ((2 * R) * r ^ j * Φ r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hab'.le] at hr
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hb'⟩
    rw [thinnedBernoulliCodingMap_sub_of_mem_thinnedDisagreeSet hq hr_abs]
    have hΦ_eq : 1 + ∑' n : ℕ, c (n + 1) * r ^ (n + 1) = Φ r :=
      (transversalitySeries_def c r).symm
    rw [hΦ_eq]
    rcases sq_eq_one_iff.mp (thinnedDisagreeSign_sq_eq_one hq) with hs1 | hs1
    · congr 2; rw [hs1]; ring
    · have harg_eq : R * (2 * thinnedDisagreeSign q.1 q.2 j * r ^ j * Φ r) =
          -((2 * R) * r ^ j * Φ r) := by rw [hs1]; ring
      rw [harg_eq, gaussianDiffKernel_neg]
  rw [hG_eq_q]
  exact hosc_q

private lemma window_sobolev_gauss_sum_le
    {θ a' R σ δ ε A_ε u_min C₁ c₂ C_g β₀ : ℝ} {K J : ℕ}
    (hθ_pos : 0 < θ) (hθ1 : θ < 1) (ha' : 0 < a')
    (hR : 1 ≤ R) (hR_pos : 0 < R)
    (hδ : 0 < δ) (hδ_eq : δ = 1 - σ) (hε_δ : ε ≤ δ / 2)
    (hA_pos : 0 < A_ε) (hu_min_eq : u_min = 2 / A_ε)
    (hC₁ : 0 < C₁) (hCg_pos : 0 < C_g)
    (hCg_spec : ∀ {R u : ℝ}, 1 ≤ R → u_min * R ^ (δ / 2) ≤ u →
      Real.exp (-c₂ * u ^ 2) ≤ C_g * R ^ (-2 : ℝ))
    (hβ_le : β₀ ≤ 1)
    (hj_head : ∀ j ∈ Finset.range (J + 1),
      R ^ (-σ) ≤ a' ^ j ∧ ((j + 1 : ℕ) : ℝ) ≤ A_ε * R ^ ε) :
    2 * Real.pi * R *
      (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j *
        (C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (2 * R * a' ^ j)) *
          Real.exp (-c₂ * (2 * R * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2))) ≤
      (2 * Real.pi * (2 : ℝ) ^ K * (1 - θ)⁻¹ * (C₁ * (1 + A_ε / 2) * C_g)) * R ^ (-β₀) := by
  let E₁ : ℕ → ℝ := fun j ↦
    C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (2 * R * a' ^ j)) *
      Real.exp (-c₂ * (2 * R * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2)
  have hu_min : 0 < u_min := by rw [hu_min_eq]; positivity
  have hE1_bd : ∀ j ∈ Finset.range (J + 1), E₁ j ≤ C₁ * (1 + A_ε / 2) * C_g * R ^ (-2 : ℝ) := by
    intro j hj
    obtain ⟨ha_j, hj1_le⟩ := hj_head j hj
    have hRa : R ^ δ ≤ R * a' ^ j := by
      calc R ^ δ = R ^ (1 : ℝ) * R ^ (-σ) := by
            rw [← Real.rpow_add hR_pos, hδ_eq]; ring_nf
        _ ≤ R * a' ^ j := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left ha_j hR_pos.le
    have h1_le_Rδ : 1 ≤ R ^ (δ / 2) := Real.one_le_rpow hR (by positivity)
    have hRδ2_le : R ^ (δ / 2) ≤ R ^ (δ - ε) :=
      Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    let u : ℝ := 2 * R * a' ^ j / ((j + 1 : ℕ) : ℝ)
    have hu_ge : u_min * R ^ (δ / 2) ≤ u := by
      have hRε_pos : 0 < R ^ ε := Real.rpow_pos_of_pos hR_pos ε
      calc u_min * R ^ (δ / 2)
          ≤ (2 / A_ε) * R ^ (δ - ε) := by
            rw [hu_min_eq]
            exact mul_le_mul_of_nonneg_left hRδ2_le (by positivity)
        _ = 2 * R ^ δ / (A_ε * R ^ ε) := by
            rw [show δ - ε = δ + (-ε) by ring, Real.rpow_add hR_pos, Real.rpow_neg hR_pos.le]
            field_simp [hRε_pos.ne']
        _ ≤ 2 * (R * a' ^ j) / ((j + 1 : ℕ) : ℝ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hRa zero_le_two)
              (by positivity) hj1_le
        _ = u := by dsimp [u]; ring
    have hu_inv : ((j + 1 : ℕ) : ℝ) / (2 * R * a' ^ j) ≤ A_ε / 2 := by
      have h1 : u_min ≤ u := (le_mul_of_one_le_right hu_min.le h1_le_Rδ).trans hu_ge
      rw [show ((j + 1 : ℕ) : ℝ) / (2 * R * a' ^ j) = u⁻¹ by dsimp [u]; rw [inv_div],
        show A_ε / 2 = u_min⁻¹ by rw [hu_min_eq, inv_div]]
      exact inv_anti₀ hu_min h1
    have hexp_le : Real.exp (-c₂ * u ^ 2) ≤ C_g * R ^ (-2 : ℝ) := hCg_spec hR hu_ge
    calc E₁ j
        ≤ (C₁ * (1 + A_ε / 2)) * (C_g * R ^ (-2 : ℝ)) := by
          dsimp [E₁, u]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC₁.le) hexp_le
            (Real.exp_pos _).le (mul_nonneg hC₁.le (by linarith))
      _ = C₁ * (1 + A_ε / 2) * C_g * R ^ (-2 : ℝ) := by ring
  have h1 : (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₁ j) ≤
      (2 : ℝ) ^ K * (C₁ * (1 + A_ε / 2) * C_g * R ^ (-2 : ℝ)) * (1 - θ)⁻¹ := by
    calc (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₁ j)
        ≤ ∑ j ∈ Finset.range (J + 1),
            (2 : ℝ) ^ K * (C₁ * (1 + A_ε / 2) * C_g * R ^ (-2 : ℝ)) * θ ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hle := hE1_bd j hj
          rw [mul_assoc ((2 : ℝ) ^ K) (θ ^ j) (E₁ j),
            mul_comm (θ ^ j) (E₁ j), ← mul_assoc ((2 : ℝ) ^ K)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (by positivity)) (pow_nonneg hθ_pos.le _)
      _ = (2 : ℝ) ^ K * (C₁ * (1 + A_ε / 2) * C_g * R ^ (-2 : ℝ)) *
            ∑ j ∈ Finset.range (J + 1), θ ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ K * (C₁ * (1 + A_ε / 2) * C_g * R ^ (-2 : ℝ)) * (1 - θ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (by linarith)) hCg_pos.le)
                (Real.rpow_nonneg hR_pos.le _)))
          exact ((summable_geometric_of_lt_one hθ_pos.le hθ1).sum_le_tsum (Finset.range (J + 1))
            fun _ _ ↦ pow_nonneg hθ_pos.le _).trans_eq
            (tsum_geometric_of_lt_one hθ_pos.le hθ1)
  have hR_pow : R * R ^ (-2 : ℝ) ≤ R ^ (-β₀) := by
    calc R * R ^ (-2 : ℝ)
        = R ^ (1 : ℝ) * R ^ (-2 : ℝ) := by rw [Real.rpow_one]
      _ = R ^ (-1 : ℝ) := by rw [← Real.rpow_add hR_pos]; norm_num
      _ ≤ R ^ (-β₀) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hCgauss_nn :
      0 ≤ 2 * Real.pi * (2 : ℝ) ^ K * (1 - θ)⁻¹ * (C₁ * (1 + A_ε / 2) * C_g) := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    positivity
  calc 2 * Real.pi * R * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₁ j
      ≤ 2 * Real.pi * R *
          ((2 : ℝ) ^ K * (C₁ * (1 + A_ε / 2) * C_g * R ^ (-2 : ℝ)) * (1 - θ)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * Real.pi * (2 : ℝ) ^ K * (1 - θ)⁻¹ * (C₁ * (1 + A_ε / 2) * C_g)) *
          (R * R ^ (-2 : ℝ)) := by ring
    _ ≤ (2 * Real.pi * (2 : ℝ) ^ K * (1 - θ)⁻¹ * (C₁ * (1 + A_ε / 2) * C_g)) * R ^ (-β₀) :=
        mul_le_mul_of_nonneg_left hR_pow hCgauss_nn

private lemma window_sobolev_ibp_sum_le
    {θ a' R s σ α₂ ε A_ε C₃ β₀ : ℝ} {K J : ℕ}
    (hθ_pos : 0 < θ) (ha' : 0 < a') (ha'1 : a' < 1) (hθ_s : θ = a' ^ s)
    (hα₂_eq : α₂ = max 0 (2 - s))
    (hR : 1 ≤ R) (hR_pos : 0 < R)
    (hC₃ : 0 < C₃) (hA_pos : 0 < A_ε)
    (hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ A_ε * R ^ ε)
    (hβ_ibp : -1 + 4 * ε + σ * α₂ ≤ -β₀)
    (hj_head : ∀ j ∈ Finset.range (J + 1),
      R ^ (-σ) ≤ a' ^ j ∧ ((j + 1 : ℕ) : ℝ) ≤ A_ε * R ^ ε) :
    2 * Real.pi * R *
      (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j *
        (C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / ((2 * R) ^ 2 * a' ^ (2 * j)))) ≤
      (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 4) * R ^ (-β₀) := by
  let E₂ : ℕ → ℝ := fun j ↦ C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / ((2 * R) ^ 2 * a' ^ (2 * j))
  have hE2_bd : ∀ j ∈ Finset.range (J + 1),
      2 * Real.pi * R * ((2 : ℝ) ^ K * θ ^ j * E₂ j) ≤
        (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 3) *
          R ^ (-1 + 3 * ε + σ * α₂) := fun j hj ↦ by
    obtain ⟨ha_j, hj1_le⟩ := hj_head j hj
    have hθ_ratio : θ ^ j / a' ^ (2 * j) ≤ R ^ (σ * α₂) := by
      rw [hα₂_eq]
      rcases le_or_gt 2 s with h2s | hs2
      · have hθ_le_a2 : θ ≤ a' ^ 2 := by
          calc θ = a' ^ s := hθ_s
            _ ≤ a' ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha' ha'1.le h2s
            _ = a' ^ 2 := Real.rpow_natCast a' 2
        have hpow_le : θ ^ j ≤ a' ^ (2 * j) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ hθ_pos.le hθ_le_a2 j
        rw [max_eq_left (sub_nonpos.mpr h2s), mul_zero, Real.rpow_zero]
        exact div_le_one_of_le₀ hpow_le (by positivity)
      · have h2s_pos : 0 < 2 - s := sub_pos.mpr hs2
        have ha_inv : (a' ^ j)⁻¹ ≤ R ^ σ := by
          have h1 := inv_anti₀ (Real.rpow_pos_of_pos hR_pos _) ha_j
          rwa [Real.rpow_neg hR_pos.le, inv_inv] at h1
        have hθ_eq : θ ^ j / a' ^ (2 * j) = ((a' ^ j)⁻¹) ^ (2 - s) := by
          rw [hθ_s, ← Real.rpow_natCast (a' ^ s) j, ← Real.rpow_mul ha'.le,
            ← Real.rpow_natCast a' (2 * j), ← Real.rpow_sub ha',
            ← Real.rpow_neg_one (a' ^ j), ← Real.rpow_natCast a' j,
            ← Real.rpow_mul ha'.le (j : ℝ) (-1), ← Real.rpow_mul ha'.le]
          congr 1; push_cast; ring
        rw [hθ_eq, max_eq_right h2s_pos.le]
        calc ((a' ^ j)⁻¹) ^ (2 - s) ≤ (R ^ σ) ^ (2 - s) :=
              Real.rpow_le_rpow (by positivity) ha_inv h2s_pos.le
          _ = R ^ (σ * (2 - s)) := by rw [← Real.rpow_mul hR_pos.le]
    have hj3 : ((j + 1 : ℕ) : ℝ) ^ 3 ≤ A_ε ^ 3 * R ^ (3 * ε) := by
      calc ((j + 1 : ℕ) : ℝ) ^ 3 ≤ (A_ε * R ^ ε) ^ 3 := pow_le_pow_left₀ (by positivity) hj1_le 3
        _ = A_ε ^ 3 * R ^ (3 * ε) := by
            rw [mul_pow, ← Real.rpow_natCast (R ^ ε) 3, ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat]
            ring_nf
    have hR_inv : R⁻¹ = R ^ (-1 : ℝ) := (Real.rpow_neg_one R).symm
    have hprod_R : R⁻¹ * R ^ (3 * ε) * R ^ (σ * α₂) = R ^ (-1 + 3 * ε + σ * α₂) := by
      rw [hR_inv, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
    have hcoeff_nn : 0 ≤ 2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) := by positivity
    calc 2 * Real.pi * R * ((2 : ℝ) ^ K * θ ^ j * E₂ j)
        = (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4)) * R⁻¹ *
            ((j + 1 : ℕ) : ℝ) ^ 3 * (θ ^ j / a' ^ (2 * j)) := by
          dsimp [E₂]; field_simp [hR_pos.ne']; ring
      _ ≤ (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4)) * R⁻¹ *
            (A_ε ^ 3 * R ^ (3 * ε)) * R ^ (σ * α₂) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hj3 (mul_nonneg hcoeff_nn (by positivity)))
            hθ_ratio (div_nonneg (pow_nonneg hθ_pos.le _) (pow_nonneg ha'.le _))
            (mul_nonneg (mul_nonneg hcoeff_nn (by positivity))
              (mul_nonneg (pow_nonneg hA_pos.le 3) (Real.rpow_nonneg hR_pos.le _)))
      _ = (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 3) * R ^ (-1 + 3 * ε + σ * α₂) := by
          rw [← hprod_R]; ring
  have hR_pow : R ^ ε * R ^ (-1 + 3 * ε + σ * α₂) ≤ R ^ (-β₀) := by
    rw [← Real.rpow_add hR_pos]
    refine Real.rpow_le_rpow_of_exponent_le hR ?_
    linarith
  have hfac_nn : 0 ≤ (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 3) *
      R ^ (-1 + 3 * ε + σ * α₂) := by positivity
  have hCibp_nn : 0 ≤ 2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 4 := by positivity
  calc 2 * Real.pi * R * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₂ j
      = ∑ j ∈ Finset.range (J + 1), 2 * Real.pi * R * ((2 : ℝ) ^ K * θ ^ j * E₂ j) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ Finset.range (J + 1),
          (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 3) * R ^ (-1 + 3 * ε + σ * α₂) :=
        Finset.sum_le_sum hE2_bd
    _ = ((J + 1 : ℕ) : ℝ) *
          ((2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 3) * R ^ (-1 + 3 * ε + σ * α₂)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (A_ε * R ^ ε) *
          ((2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 3) * R ^ (-1 + 3 * ε + σ * α₂)) :=
        mul_le_mul_of_nonneg_right hJ1_le hfac_nn
    _ = (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 4) *
          (R ^ ε * R ^ (-1 + 3 * ε + σ * α₂)) := by ring
    _ ≤ (2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 4) * R ^ (-β₀) :=
        mul_le_mul_of_nonneg_left hR_pow hCibp_nn

/-- Uniform power-law Littlewood–Paley decay across any periodic-mask transversality window. -/
theorem exists_window_sobolevFreqCutoff_decay
    {p : ℕ → Bool} {P K : ℕ} (hP : 0 < P)
    (hK : K = ((Finset.range P).filter (fun i ↦ p i)).card)
    (hper : ∀ n : ℕ, p (n + P) = p n)
    {θ a' b' δ₁ κ : ℝ}
    (hθ_lb : (2 : ℝ) ^ (-(K : ℝ) / (P : ℝ)) ≤ θ)
    (hθa : θ < a') (hab' : a' < b') (hb' : b' < 1)
    (hδ₁ : 0 < δ₁) (hκ : 0 < κ)
    (hTr : ∀ (j : ℕ), p j = true → ∀ (c : ℕ → ℝ), (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) →
      (∀ k, p (j + k) = false → c k = 0) →
      ∀ r ∈ Set.Icc a' b',
        δ₁ ≤ |transversalitySeries c r| + κ * |transversalitySeriesDeriv1 c r|) :
    ∃ β₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R →
      ∫ r in a'..b', (r - a') * (b' - r) *
        ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤
        C * R ^ (-β₀) := by
  have hθ_pos : 0 < θ := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hθ_lb
  have ha' : 0 < a' := hθ_pos.trans hθa
  have ha'1 : a' < 1 := hab'.trans hb'
  have hθ1 : θ < 1 := hθa.trans ha'1
  have hK_pos : 0 < K := by
    refine Nat.pos_of_ne_zero fun hK0 ↦ ?_
    rw [hK0, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero] at hθ_lb
    linarith
  have hinf : ∀ N : ℕ, ∃ j ≥ N, p j = true := by
    intro N
    have hcard_pos : 0 < ((Finset.range P).filter (fun i ↦ p i)).card := hK ▸ hK_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hper_mul : ∀ m : ℕ, p (i + m * P) = p i := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.add_mul, one_mul, ← add_assoc, hper, ih]
    refine ⟨i + N * P, ?_, ?_⟩
    · calc N = N * 1 := (mul_one N).symm
        _ ≤ N * P := Nat.mul_le_mul_left N hP
        _ ≤ i + N * P := Nat.le_add_left _ _
    · rw [hper_mul N]; exact hi.2
  let M₀ : ℝ := (1 - b')⁻¹
  let M₁ : ℝ := (1 - b')⁻¹ ^ 2
  let M₂ : ℝ := 2 * (1 - b')⁻¹ ^ 3
  have h1b : 0 < 1 - b' := sub_pos.mpr hb'
  have hM₀ : 0 ≤ M₀ := by positivity
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  obtain ⟨C₁, hC₁, c₂, hc₂, C₃, hC₃, hosc⟩ :=
    exists_oscillatoryIntegral_transversality_bound (a' := a') (b' := b') (δ₁ := δ₁) (κ := κ)
      (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) ha' hab' hb'.le hδ₁ hκ hM₀ hM₁ hM₂
  have hlog_a : Real.log a' < 0 := Real.log_neg ha' ha'1
  have hlog_θ : Real.log θ < Real.log a' := Real.log_lt_log hθ_pos hθa
  have hlog_θ_neg : Real.log θ < 0 := hlog_θ.trans hlog_a
  let s : ℝ := Real.log θ / Real.log a'
  have hs : 1 < s := (lt_div_iff_of_neg hlog_a).mpr (by linarith)
  have hs_pos : 0 < s := zero_lt_one.trans hs
  let σ : ℝ := (1 / s + 1) / 2
  have hσ_lo : 1 / s < σ := by
    have : 1 / s < 1 := (div_lt_one hs_pos).mpr hs
    dsimp [σ]; linarith
  have hσ_hi : σ < 1 := by
    have : 1 / s < 1 := (div_lt_one hs_pos).mpr hs
    dsimp [σ]; linarith
  have hσ_pos : 0 < σ := (div_pos zero_lt_one hs_pos).trans hσ_lo
  have hσs : 1 < σ * s := by
    calc (1 : ℝ) = (1 / s) * s := by field_simp [hs_pos.ne']
      _ < σ * s := mul_lt_mul_of_pos_right hσ_lo hs_pos
  let δ : ℝ := 1 - σ
  have hδ : 0 < δ := sub_pos.mpr hσ_hi
  let α₂ : ℝ := max 0 (2 - s)
  have hσα₂ : σ * α₂ < 1 := by
    dsimp [α₂]
    rcases le_or_gt 2 s with h2s | hs2
    · rw [max_eq_left (sub_nonpos.mpr h2s), mul_zero]; exact zero_lt_one
    · rw [max_eq_right (sub_pos.mpr hs2).le]
      have h2s_lt : 2 - s < 1 := by linarith
      exact (mul_lt_mul_of_pos_left h2s_lt hσ_pos).trans (by linarith)
  let γ_ibp : ℝ := 1 - σ * α₂
  have hγ_ibp : 0 < γ_ibp := sub_pos.mpr hσα₂
  let ε : ℝ := min (δ / 2) (γ_ibp / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_δ : ε ≤ δ / 2 := min_le_left _ _
  have hε_ibp : 4 * ε ≤ γ_ibp / 2 := by linarith [min_le_right (δ / 2) (γ_ibp / 8)]
  let A_ε : ℝ := σ / ((-Real.log a') * ε) + 1
  have hA_ε : 1 < A_ε := by
    have : 0 < σ / ((-Real.log a') * ε) := div_pos hσ_pos (mul_pos (neg_pos.mpr hlog_a) hε)
    dsimp [A_ε]; linarith
  have hA_pos : 0 < A_ε := zero_lt_one.trans hA_ε
  let u_min : ℝ := 2 / A_ε
  have hu_min : 0 < u_min := by positivity
  obtain ⟨C_g, hCg_pos, hCg_spec⟩ := exp_neg_le_const_mul_rpow_neg_two hc₂ hu_min hδ
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  let C_tail : ℝ := 2 * Real.pi * (2 : ℝ) ^ K * (1 - θ)⁻¹
  let C_gauss : ℝ := 2 * Real.pi * (2 : ℝ) ^ K * (1 - θ)⁻¹ * (C₁ * (1 + A_ε / 2) * C_g)
  let C_ibp : ℝ := 2 * Real.pi * (2 : ℝ) ^ K * (C₃ / 4) * A_ε ^ 4
  have hCtail_pos : 0 < C_tail := by
    dsimp [C_tail]
    exact mul_pos (mul_pos (by positivity) (pow_pos zero_lt_two K))
      (inv_pos.mpr h1θ_pos)
  have hCgauss_pos : 0 < C_gauss := by
    dsimp [C_gauss]
    exact mul_pos hCtail_pos (mul_pos (mul_pos hC₁ (by linarith)) hCg_pos)
  have hCibp_pos : 0 < C_ibp := by
    dsimp [C_ibp]
    exact mul_pos (mul_pos (mul_pos (by positivity) (pow_pos zero_lt_two K)) (by linarith))
      (pow_pos hA_pos 4)
  let C : ℝ := C_tail + C_gauss + C_ibp
  let β₀ : ℝ := min (σ * s - 1) (min 1 (γ_ibp / 2))
  have hβ₀ : 0 < β₀ := lt_min (sub_pos.mpr hσs) (lt_min zero_lt_one (by positivity))
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨β₀, hβ₀, C, hC, ?_⟩
  intro R hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let μ2 := fairBernoulliSeqMeasure.prod fairBernoulliSeqMeasure
  let G : (ℕ → Bool) × (ℕ → Bool) → ℝ := fun q ↦
    ∫ r in a'..b', (r - a') * (b' - r) *
      gaussianDiffKernel (R * (thinnedBernoulliCodingMap p r q.1 -
        thinnedBernoulliCodingMap p r q.2))
  obtain ⟨hG_int, hmain⟩ :=
    intervalIntegral_sobolevFreqCutoff_le_disagree_sum hinf ha' hab' hb' hR_pos
  let J : ℕ := Nat.floor (σ * Real.log R / (-Real.log a'))
  have harg_nn : 0 ≤ σ * Real.log R / (-Real.log a') :=
    div_nonneg (mul_nonneg hσ_pos.le (Real.log_nonneg hR)) (neg_nonneg.mpr hlog_a.le)
  have hlogR_le : Real.log R ≤ R ^ ε / ε := Real.log_le_rpow_div hR_pos.le hε
  have h1_le_Rε : 1 ≤ R ^ ε := Real.one_le_rpow hR hε.le
  have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ A_ε * R ^ ε := by
    have hfl : (J : ℝ) ≤ σ * Real.log R / (-Real.log a') := Nat.floor_le harg_nn
    have hdiv : σ * Real.log R / (-Real.log a') ≤ (σ / ((-Real.log a') * ε)) * R ^ ε := by
      calc σ * Real.log R / (-Real.log a')
          ≤ σ * (R ^ ε / ε) / (-Real.log a') := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogR_le hσ_pos.le) (neg_nonneg.mpr hlog_a.le)
        _ = (σ / ((-Real.log a') * ε)) * R ^ ε := by ring
    push_cast
    calc (J : ℝ) + 1 ≤ (σ / ((-Real.log a') * ε)) * R ^ ε + 1 := by linarith
      _ ≤ (σ / ((-Real.log a') * ε)) * R ^ ε + R ^ ε := by linarith
      _ = A_ε * R ^ ε := by dsimp [A_ε]; ring
  let E₁ : ℕ → ℝ := fun j ↦
    C₁ * (1 + ((j + 1 : ℕ) : ℝ) / (2 * R * a' ^ j)) *
      Real.exp (-c₂ * (2 * R * a' ^ j / ((j + 1 : ℕ) : ℝ)) ^ 2)
  let E₂ : ℕ → ℝ := fun j ↦
    C₃ * ((j + 1 : ℕ) : ℝ) ^ 3 / ((2 * R) ^ 2 * a' ^ (2 * j))
  let B : ℕ → ℝ := fun j ↦
    if j ≤ J then (2 : ℝ) ^ K * θ ^ j * (E₁ j + E₂ j) else (2 : ℝ) ^ K * θ ^ j
  have hμ2_le : ∀ j : ℕ, μ2.real (thinnedDisagreeSet p j) ≤ (2 : ℝ) ^ K * θ ^ j := fun j ↦ by
    have h1 := fairBernoulliSeqMeasure_prod_thinnedDisagreeSet_le p j
    have hcard : K * (j / P) ≤ ((Finset.range j).filter (fun k ↦ p k)).card := by
      rw [hK]; exact card_filter_periodic_ge hper j
    have hreal : μ2.real (thinnedDisagreeSet p j) ≤
        (2 : ℝ)⁻¹ ^ ((Finset.range j).filter (fun k ↦ p k)).card := by
      have hne : ((2 : ℝ≥0∞)⁻¹ ^ ((Finset.range j).filter (fun k ↦ p k)).card) ≠ ⊤ := by simp
      have ht := ENNReal.toReal_mono hne h1
      simpa [measureReal_def, μ2] using ht
    have hpow : (2 : ℝ)⁻¹ ^ ((Finset.range j).filter (fun k ↦ p k)).card ≤
        (2 : ℝ)⁻¹ ^ (K * (j / P)) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hcard
    have hθ_pow : ((2 : ℝ) ^ (-(K : ℝ) / (P : ℝ))) ^ j ≤ θ ^ j :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos zero_lt_two _).le hθ_lb j
    exact hreal.trans (hpow.trans ((two_rpow_neg_div_mul_pow_le hP j).trans
      (mul_le_mul_of_nonneg_left hθ_pow (by positivity))))
  have hGq_bd : ∀ j : ℕ, j ≤ J → ∀ q ∈ thinnedDisagreeSet p j, |G q| ≤ E₁ j + E₂ j := by
    intro j _ q hq
    dsimp [G, E₁, E₂]
    exact abs_window_disagree_integral_le_transversality ha' hab' hb' hR_pos hTr hosc hq
  have hG_int_bd : ∀ j : ℕ, ∫ q in thinnedDisagreeSet p j, G q ∂μ2 ≤ B j := by
    intro j
    have hle_abs : ∫ q in thinnedDisagreeSet p j, G q ∂μ2 ≤
        |∫ q in thinnedDisagreeSet p j, G q ∂μ2| := le_abs_self _
    have hDj_meas : MeasurableSet (thinnedDisagreeSet p j) := measurableSet_thinnedDisagreeSet p j
    by_cases hj : j ≤ J
    · have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
        (μ := μ2.restrict (thinnedDisagreeSet p j)) (C := E₁ j + E₂ j) (by
          filter_upwards [ae_restrict_mem hDj_meas] with q hq
          rw [Real.norm_eq_abs]
          exact hGq_bd j hj q hq)
      rw [Real.norm_eq_abs, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at hnorm
      have hE_nn : 0 ≤ E₁ j + E₂ j := by dsimp [E₁, E₂]; positivity
      have hprod_le : (E₁ j + E₂ j) * μ2.real (thinnedDisagreeSet p j) ≤ B j := by
        simp only [B, hj, ↓reduceIte]
        rw [mul_comm (E₁ j + E₂ j)]
        exact mul_le_mul_of_nonneg_right (hμ2_le j) hE_nn
      exact hle_abs.trans (hnorm.trans hprod_le)
    · have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
        (μ := μ2.restrict (thinnedDisagreeSet p j)) (f := G) (C := (1 : ℝ)) (by
          filter_upwards [ae_restrict_mem hDj_meas] with q _
          rw [Real.norm_eq_abs]
          exact abs_window_disagree_integral_le_one p (R := R) ha' hab' hb' q)
      rw [Real.norm_eq_abs, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        one_mul] at hnorm
      have hB_eq : B j = (2 : ℝ) ^ K * θ ^ j := by simp [B, hj]
      rw [hB_eq]
      exact hle_abs.trans (hnorm.trans (hμ2_le j))
  have hG_part_sum : Summable (fun j : ℕ ↦ ∫ q in thinnedDisagreeSet p j, G q ∂μ2) :=
    (hasSum_integral_iUnion (measurableSet_thinnedDisagreeSet p)
      (pairwise_disjoint_thinnedDisagreeSet p) hG_int.integrableOn).summable
  have hB_sum : Summable B := by
    rw [← summable_nat_add_iff (J + 1)]
    have htail_eq : (fun k : ℕ ↦ B (k + (J + 1))) =
        fun k : ℕ ↦ ((2 : ℝ) ^ K * θ ^ (J + 1)) * θ ^ k := by
      ext k
      have hnot : ¬ k + (J + 1) ≤ J := by omega
      simp [B, hnot, pow_add]; ring
    rw [htail_eq]
    exact (summable_geometric_of_lt_one hθ_pos.le hθ1).mul_left _
  have htsum_le : (∑' j : ℕ, ∫ q in thinnedDisagreeSet p j, G q ∂μ2) ≤ ∑' j : ℕ, B j :=
    Summable.tsum_le_tsum hG_int_bd hG_part_sum hB_sum
  have hsplit_B : (∑' j : ℕ, B j) =
      (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * (E₁ j + E₂ j)) +
      (2 : ℝ) ^ K * θ ^ (J + 1) * (1 - θ)⁻¹ := by
    rw [← hB_sum.sum_add_tsum_nat_add (J + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [B, hjJ]
    · have htail_eq : (fun k : ℕ ↦ B (k + (J + 1))) =
          fun k : ℕ ↦ ((2 : ℝ) ^ K * θ ^ (J + 1)) * θ ^ k := by
        ext k
        have hnot : ¬ k + (J + 1) ≤ J := by omega
        simp [B, hnot, pow_add]; ring
      rw [htail_eq, tsum_mul_left, tsum_geometric_of_lt_one hθ_pos.le hθ1]
  have htail_bd : 2 * Real.pi * R * ((2 : ℝ) ^ K * θ ^ (J + 1) * (1 - θ)⁻¹) ≤
      C_tail * R ^ (-β₀) := by
    have hJ1_gt : σ * Real.log R / (-Real.log a') < ((J + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one (σ * Real.log R / (-Real.log a'))
    have hexp_le : ((J + 1 : ℕ) : ℝ) * Real.log θ ≤ -(σ * s) * Real.log R := by
      have hmul := mul_le_mul_of_nonpos_right hJ1_gt.le hlog_θ_neg.le
      refine hmul.trans_eq ?_
      have hla : Real.log a' ≠ 0 := hlog_a.ne
      dsimp [s]
      field_simp [hla]
    have hθ_J : θ ^ (J + 1) ≤ R ^ (-(σ * s)) := by
      calc θ ^ (J + 1)
          = Real.exp (((J + 1 : ℕ) : ℝ) * Real.log θ) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos]; ring_nf
        _ ≤ Real.exp (-(σ * s) * Real.log R) := Real.exp_le_exp.mpr hexp_le
        _ = R ^ (-(σ * s)) := by rw [Real.rpow_def_of_pos hR_pos]; ring_nf
    have hR_pow : R * R ^ (-(σ * s)) ≤ R ^ (-β₀) := by
      calc R * R ^ (-(σ * s))
          = R ^ (1 : ℝ) * R ^ (-(σ * s)) := by rw [Real.rpow_one]
        _ = R ^ (-(σ * s - 1)) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
        _ ≤ R ^ (-β₀) :=
            Real.rpow_le_rpow_of_exponent_le hR
              (by linarith [min_le_left (σ * s - 1) (min 1 (γ_ibp / 2))])
    calc 2 * Real.pi * R * ((2 : ℝ) ^ K * θ ^ (J + 1) * (1 - θ)⁻¹)
        = C_tail * (R * θ ^ (J + 1)) := by dsimp [C_tail]; ring
      _ ≤ C_tail * (R * R ^ (-(σ * s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_J hR_pos.le) hCtail_pos.le
      _ ≤ C_tail * R ^ (-β₀) := mul_le_mul_of_nonneg_left hR_pow hCtail_pos.le
  have hj_head : ∀ j ∈ Finset.range (J + 1),
      R ^ (-σ) ≤ a' ^ j ∧ ((j + 1 : ℕ) : ℝ) ≤ A_ε * R ^ ε := fun j hj ↦ by
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_le : (j : ℝ) ≤ σ * Real.log R / (-Real.log a') :=
      (by exact_mod_cast hjJ : (j : ℝ) ≤ (J : ℝ)).trans (Nat.floor_le harg_nn)
    have hexp_a : -σ * Real.log R ≤ (j : ℝ) * Real.log a' := by
      have hmul := mul_le_mul_of_nonpos_right hj_le hlog_a.le
      refine (le_of_eq ?_).trans hmul
      have hla : Real.log a' ≠ 0 := hlog_a.ne
      field_simp [hla]
    have ha_j : R ^ (-σ) ≤ a' ^ j := by
      calc R ^ (-σ) = Real.exp (-σ * Real.log R) := by rw [Real.rpow_def_of_pos hR_pos]; ring_nf
        _ ≤ Real.exp ((j : ℝ) * Real.log a') := Real.exp_le_exp.mpr hexp_a
        _ = a' ^ j := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha']; ring_nf
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ A_ε * R ^ ε :=
      (by exact_mod_cast Nat.succ_le_succ hjJ : ((j + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ)).trans
        hJ1_le
    exact ⟨ha_j, hj1_le⟩
  have hgauss_sum : 2 * Real.pi * R *
        (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₁ j) ≤ C_gauss * R ^ (-β₀) := by
    have hβ_le : β₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [E₁, C_gauss]
    exact window_sobolev_gauss_sum_le hθ_pos hθ1 ha' hR hR_pos hδ rfl hε_δ hA_pos rfl hC₁
      hCg_pos hCg_spec hβ_le hj_head
  have hibp_sum : 2 * Real.pi * R *
        (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₂ j) ≤ C_ibp * R ^ (-β₀) := by
    have hθ_s : θ = a' ^ s := by
      rw [Real.rpow_def_of_pos ha']
      dsimp [s]
      rw [mul_div_cancel₀ _ hlog_a.ne, Real.exp_log hθ_pos]
    have hβ_ibp : -1 + 4 * ε + σ * α₂ ≤ -β₀ := by
      have hβ_le : β₀ ≤ γ_ibp / 2 := (min_le_right _ _).trans (min_le_right _ _)
      dsimp [γ_ibp] at hβ_le hε_ibp
      linarith
    dsimp [E₂, C_ibp]
    exact window_sobolev_ibp_sum_le hθ_pos ha' ha'1 hθ_s rfl hR hR_pos hC₃ hA_pos hJ1_le
      hβ_ibp hj_head
  calc (∫ r in a'..b', (r - a') * (b' - r) *
        ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2)
      ≤ 2 * Real.pi * R * ∑' j : ℕ, ∫ q in thinnedDisagreeSet p j, G q ∂μ2 := hmain
    _ ≤ 2 * Real.pi * R * ∑' j : ℕ, B j := mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = 2 * Real.pi * R * ((∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₁ j) +
          (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₂ j)) +
          2 * Real.pi * R * ((2 : ℝ) ^ K * θ ^ (J + 1) * (1 - θ)⁻¹) := by
        rw [hsplit_B, Finset.sum_congr rfl fun j _ ↦ mul_add ((2 : ℝ) ^ K * θ ^ j) (E₁ j) (E₂ j),
          Finset.sum_add_distrib, mul_add]
    _ = (2 * Real.pi * R * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₁ j) +
          (2 * Real.pi * R * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K * θ ^ j * E₂ j) +
          2 * Real.pi * R * ((2 : ℝ) ^ K * θ ^ (J + 1) * (1 - θ)⁻¹) := by ring
    _ ≤ C_gauss * R ^ (-β₀) + C_ibp * R ^ (-β₀) + C_tail * R ^ (-β₀) :=
        add_le_add (add_le_add hgauss_sum hibp_sum) htail_bd
    _ = C * R ^ (-β₀) := by dsimp [C]; ring

/-- Dyadic Littlewood–Paley decay implies joint fractional Sobolev integrability on every strictly
smaller compact subinterval $[a, b] \subset (a', b')$. -/
theorem exists_integrable_sobolevWeight_of_freqCutoff_decay
    {a' a b b' β₀ C : ℝ} (ha'a : a' < a) (hab : a ≤ b) (hbb' : b < b')
    (hβ₀ : 0 < β₀) (hC : 0 < C)
    (hdecay : ∀ {R : ℝ}, 1 ≤ R →
      ∫ r in a'..b', (r - a') * (b' - r) *
        ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤
        C * R ^ (-β₀)) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧
      Integrable (fun p : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2 * |p.2| ^ (2 * γ))
        ((volume.restrict (Set.Icc a b)).prod volume) := by
  let γ : ℝ := min (β₀ / 4) (1 / 4)
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ2 : γ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hγβ : 2 * γ - β₀ ≤ -(β₀ / 2) := by linarith [min_le_left (β₀ / 4) (1 / 4)]
  refine ⟨γ, hγ0, hγ2, ?_⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2 * |p.2| ^ (2 * γ)
  have hf_meas : Measurable f :=
    (measurable_uncurry_charFun_bernoulliConvolution.norm.pow_const 2).mul
      ((measurable_norm.comp measurable_snd).pow_const (2 * γ))
  have hf_nn : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
    (abs_nonneg _) _)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hprod_eq : (volume.restrict (Set.Icc a b)).prod (volume : Measure ℝ) =
      (volume.prod (volume : Measure ℝ)).restrict (Set.Icc a b ×ˢ (Set.univ : Set ℝ)) := by
    symm
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [HasFiniteIntegral, hprod_eq]
  have henorm_eq : (fun p : ℝ × ℝ ↦ ‖f p‖ₑ) = fun p ↦ ENNReal.ofReal (f p) := by
    ext p
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn p)]
  rw [henorm_eq]
  let S₀ : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1
  let A : ℕ → Set (ℝ × ℝ) := fun k ↦
    Set.Icc a b ×ˢ {ξ : ℝ | (2 : ℝ) ^ k ≤ |ξ| ∧ |ξ| ≤ (2 : ℝ) ^ (k + 1)}
  have hcov : Set.Icc a b ×ˢ Set.univ ⊆ S₀ ∪ ⋃ k : ℕ, A k := by
    rintro ⟨r, ξ⟩ ⟨hr, _⟩
    by_cases hξ : |ξ| ≤ 1
    · exact Or.inl ⟨hr, abs_le.mp hξ⟩
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have h1_lt : 1 < |ξ| := not_le.mp hξ
      have hex : ∃ n : ℕ, |ξ| < (2 : ℝ) ^ n := pow_unbounded_of_one_lt |ξ| one_lt_two
      classical
      let m : ℕ := Nat.find hex
      have hm_spec : |ξ| < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      refine ⟨k, hr, ?_, (hm_spec.trans_eq (by rw [hk])).le⟩
      by_contra hlt
      exact Nat.find_min hex (by omega : k < m) (not_le.mp hlt)
  have hS₀_lt : ∫⁻ p in S₀, ENNReal.ofReal (f p) ∂(volume.prod volume) < ⊤ := by
    have hle1 : ∫⁻ p in S₀, ENNReal.ofReal (f p) ∂(volume.prod volume) ≤
        (volume.prod volume) S₀ := by
      have hconst : (volume.prod volume) S₀ = ∫⁻ _ in S₀, (1 : ℝ≥0∞) ∂(volume.prod volume) := by
        simp
      rw [hconst]
      refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun p hp ↦ ?_)
      rw [ENNReal.ofReal_le_one]
      have hsq : ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (charFun (bernoulliConvolution p.1) p.2),
          norm_charFun_le_one (μ := bernoulliConvolution p.1) p.2]
      have hpow : |p.2| ^ (2 * γ) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (abs_le.mpr hp.2) (by positivity)
      exact (mul_le_mul hsq hpow (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one).trans_eq
        (one_mul 1)
    have hvol_lt : (volume.prod volume) S₀ < ⊤ := by
      dsimp [S₀]
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact hle1.trans_lt hvol_lt
  let c_χ : ℝ := (a - a') * (b' - b)
  have hc_χ : 0 < c_χ := mul_pos (sub_pos.mpr ha'a) (sub_pos.mpr hbb')
  let K₀ : ℝ := 16 * (2 : ℝ) ^ (2 * γ) / c_χ
  have hK₀ : 0 < K₀ := by positivity
  have hAk_le : ∀ k : ℕ, ∫⁻ p in A k, ENNReal.ofReal (f p) ∂(volume.prod volume) ≤
      ENNReal.ofReal ((K₀ * C) * ((2 : ℝ) ^ (2 * γ - β₀)) ^ k) := fun k ↦ by
    let R : ℝ := (2 : ℝ) ^ k
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    let g : ℝ × ℝ → ℝ := fun p ↦
      (p.1 - a') * (b' - p.1) *
        (sobolevFreqCutoff R p.2 * ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2)
    have hAk_sub : A k ⊆ Set.Ioc a' b' ×ˢ Set.univ := fun ⟨r, ξ⟩ ⟨hr, _⟩ ↦
      ⟨⟨ha'a.trans_le hr.1, (hr.2.trans_lt hbb').le⟩, trivial⟩
    have hpt : ∀ p ∈ A k, f p ≤ K₀ * ((2 : ℝ) ^ (2 * γ)) ^ k * g p := by
      rintro ⟨r, ξ⟩ ⟨hr, hlo, hhi⟩
      have hc_le : c_χ ≤ (r - a') * (b' - r) :=
        mul_le_mul (by linarith [hr.1]) (by linarith [hr.2]) (by positivity) (by linarith [hr.1])
      have hcut : (1 / 16 : ℝ) ≤ sobolevFreqCutoff R ξ :=
        sobolevFreqCutoff_ge_of_abs_mem_Icc hR_pos hlo (by linarith [pow_succ' (2 : ℝ) k])
      have hξ_pow : |ξ| ^ (2 * γ) ≤ (2 : ℝ) ^ (2 * γ) * ((2 : ℝ) ^ (2 * γ)) ^ k := by
        calc |ξ| ^ (2 * γ) ≤ (2 * R) ^ (2 * γ) :=
              Real.rpow_le_rpow (abs_nonneg _) (by linarith [pow_succ' (2 : ℝ) k]) (by positivity)
          _ = (2 : ℝ) ^ (2 * γ) * ((2 : ℝ) ^ k) ^ (2 * γ) :=
              Real.mul_rpow (by positivity) hR_pos.le
          _ = (2 : ℝ) ^ (2 * γ) * ((2 : ℝ) ^ (2 * γ)) ^ k := by
              congr 1
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ),
                Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have h1_le_cut : 1 ≤ 16 * sobolevFreqCutoff R ξ := by linarith
      have h1_le_wt : 1 ≤ ((r - a') * (b' - r)) / c_χ := (one_le_div hc_χ).mpr hc_le
      have hf_eq : f (r, ξ) = ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 * |ξ| ^ (2 * γ) := rfl
      rw [hf_eq]
      calc ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 * |ξ| ^ (2 * γ)
          ≤ ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 *
              ((2 : ℝ) ^ (2 * γ) * ((2 : ℝ) ^ (2 * γ)) ^ k) :=
            mul_le_mul_of_nonneg_left hξ_pow (sq_nonneg _)
        _ ≤ ((1 * (16 * sobolevFreqCutoff R ξ)) * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) *
              ((2 : ℝ) ^ (2 * γ) * ((2 : ℝ) ^ (2 * γ)) ^ k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
        _ ≤ (((r - a') * (b' - r) / c_χ) * (16 * sobolevFreqCutoff R ξ) *
              ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) *
              ((2 : ℝ) ^ (2 * γ) * ((2 : ℝ) ^ (2 * γ)) ^ k) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
              (by positivity)
            exact mul_le_mul_of_nonneg_right h1_le_wt (by linarith)
        _ = K₀ * ((2 : ℝ) ^ (2 * γ)) ^ k * g (r, ξ) := by dsimp [K₀, g]; ring
    have hg_meas : Measurable g := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ (p.1 - a') * (b' - p.1)) :=
        (measurable_fst.sub measurable_const).mul (measurable_const.sub measurable_fst)
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ sobolevFreqCutoff R p.2) :=
        (continuous_sobolevFreqCutoff R).measurable.comp measurable_snd
      have hm3 : Measurable (fun p : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2) :=
        measurable_uncurry_charFun_bernoulliConvolution.norm.pow_const 2
      exact hm1.mul (hm2.mul hm3)
    have hlin_mono : ∫⁻ p in A k, ENNReal.ofReal (f p) ∂(volume.prod volume) ≤
        ENNReal.ofReal (K₀ * ((2 : ℝ) ^ (2 * γ)) ^ k) *
          ∫⁻ p in Set.Ioc a' b' ×ˢ Set.univ, ENNReal.ofReal (g p) ∂(volume.prod volume) := by
      have h1 : ∫⁻ p in A k, ENNReal.ofReal (f p) ∂(volume.prod volume) ≤
          ∫⁻ p in A k, ENNReal.ofReal (K₀ * ((2 : ℝ) ^ (2 * γ)) ^ k) *
            ENNReal.ofReal (g p) ∂(volume.prod volume) := by
        refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun p hp ↦ ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt p hp)
      rw [lintegral_const_mul _ hg_meas.ennreal_ofReal] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (lintegral_mono_set hAk_sub) bot_le)
    have hg_prod : ∫⁻ p in Set.Ioc a' b' ×ˢ Set.univ, ENNReal.ofReal (g p) ∂(volume.prod volume) =
        ∫⁻ r in Set.Ioc a' b', ∫⁻ ξ : ℝ, ENNReal.ofReal (g (r, ξ)) ∂volume ∂volume := by
      have h_eq :
          (volume.prod (volume : Measure ℝ)).restrict (Set.Ioc a' b' ×ˢ (Set.univ : Set ℝ)) =
            (volume.restrict (Set.Ioc a' b')).prod (volume : Measure ℝ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [h_eq, MeasureTheory.lintegral_prod _ hg_meas.ennreal_ofReal.aemeasurable]
    have hinner_eq : ∀ r ∈ Set.Ioc a' b',
        (∫⁻ ξ : ℝ, ENNReal.ofReal (g (r, ξ)) ∂volume) =
          ENNReal.ofReal ((r - a') * (b' - r) *
            ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) := by
      intro r hr
      have hw0 : 0 ≤ (r - a') * (b' - r) :=
        mul_nonneg (sub_nonneg.mpr hr.1.le) (sub_nonneg.mpr hr.2)
      have hint_ξ : Integrable (fun ξ : ℝ ↦ g (r, ξ)) volume :=
        (integrable_sobolevFreqCutoff_mul_charFun_sq (bernoulliConvolution r) hR_pos).const_mul
          ((r - a') * (b' - r))
      have hnn_ξ : 0 ≤ᵐ[volume] fun ξ : ℝ ↦ g (r, ξ) := Eventually.of_forall fun ξ ↦ by
        dsimp [g]
        exact mul_nonneg hw0 (mul_nonneg (sobolevFreqCutoff_nonneg R ξ) (sq_nonneg _))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ξ hnn_ξ]
      congr 1
      exact integral_const_mul ((r - a') * (b' - r)) _
    have houter_eq : (∫⁻ r in Set.Ioc a' b', ∫⁻ ξ : ℝ, ENNReal.ofReal (g (r, ξ)) ∂volume ∂volume) =
        ENNReal.ofReal (∫ r in a'..b', (r - a') * (b' - r) *
          ∫ ξ : ℝ, sobolevFreqCutoff R ξ * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hinner_eq,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_sobolevFreqCutoff_window ((ha'a.trans_le hab).trans hbb') hR_pos)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.1.le) (sub_nonneg.mpr hr.2))
                (integral_nonneg fun ξ ↦ mul_nonneg (sobolevFreqCutoff_nonneg R ξ) (sq_nonneg _))),
        ← intervalIntegral.integral_of_le ((ha'a.trans_le hab).trans hbb').le]
    have hpow_eq : ((2 : ℝ) ^ (2 * γ)) ^ k * R ^ (-β₀) = ((2 : ℝ) ^ (2 * γ - β₀)) ^ k := by
      dsimp [R]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    calc ∫⁻ p in A k, ENNReal.ofReal (f p) ∂(volume.prod volume)
        ≤ ENNReal.ofReal (K₀ * ((2 : ℝ) ^ (2 * γ)) ^ k) * ENNReal.ofReal (C * R ^ (-β₀)) := by
          refine hlin_mono.trans ?_
          rw [hg_prod, houter_eq]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hdecay hR)) bot_le
      _ = ENNReal.ofReal ((K₀ * C) * ((2 : ℝ) ^ (2 * γ - β₀)) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← hpow_eq]
          ring
  have hsum_fin : (∑' k : ℕ, ∫⁻ p in A k, ENNReal.ofReal (f p) ∂(volume.prod volume)) < ⊤ := by
    have hbase_lt : (2 : ℝ) ^ (2 * γ - β₀) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hgeom : Summable (fun k : ℕ ↦ (K₀ * C) * ((2 : ℝ) ^ (2 * γ - β₀)) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) hbase_lt).mul_left _
    have htsum_eq : (∑' k : ℕ, ENNReal.ofReal ((K₀ * C) * ((2 : ℝ) ^ (2 * γ - β₀)) ^ k)) =
        ENNReal.ofReal (∑' k : ℕ, (K₀ * C) * ((2 : ℝ) ^ (2 * γ - β₀)) ^ k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom).symm
    refine (tsum_le_tsum hAk_le).trans_lt ?_
    rw [htsum_eq]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ p in Set.Icc a b ×ˢ Set.univ, ENNReal.ofReal (f p) ∂(volume.prod volume)
      ≤ ∫⁻ p in S₀ ∪ ⋃ k : ℕ, A k, ENNReal.ofReal (f p) ∂(volume.prod volume) :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ p in S₀, ENNReal.ofReal (f p) ∂(volume.prod volume)) +
          (∫⁻ p in ⋃ k : ℕ, A k, ENNReal.ofReal (f p) ∂(volume.prod volume)) :=
        lintegral_union_le _ _ _
    _ ≤ (∫⁻ p in S₀, ENNReal.ofReal (f p) ∂(volume.prod volume)) +
          ∑' k : ℕ, ∫⁻ p in A k, ENNReal.ofReal (f p) ∂(volume.prod volume) :=
        add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hS₀_lt, hsum_fin⟩

private lemma integrable_prod_sobolevWeight_mono {s : Set ℝ} (hs : volume s < ⊤)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hint : Integrable
      (fun p : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2 * |p.2| ^ (2 * γ₂))
      ((volume.restrict s).prod volume)) :
    Integrable
      (fun p : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2 * |p.2| ^ (2 * γ₁))
      ((volume.restrict s).prod volume) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hs]⟩
  have hind_ξ : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hind_prod : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) *
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2)
      ((volume.restrict s).prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hind_ξ
  have hm : Measurable (fun p : ℝ × ℝ ↦
      ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2 * |p.2| ^ (2 * γ₁)) :=
    (measurable_uncurry_charFun_bernoulliConvolution.norm.pow_const 2).mul
      ((measurable_norm.comp measurable_snd).pow_const (2 * γ₁))
  refine (hind_prod.add hint).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ⟨r, ξ⟩ ↦ ?_)
  simp only [Pi.add_apply, one_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hξ]
    have hsq : ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (charFun (bernoulliConvolution r) ξ),
        norm_charFun_le_one (μ := bernoulliConvolution r) ξ]
    have hpow : |ξ| ^ (2 * γ₁) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (abs_le.mpr hξ) (by positivity)
    have hle1 : ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 * |ξ| ^ (2 * γ₁) ≤ 1 :=
      (mul_le_mul hsq hpow (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one).trans_eq (one_mul 1)
    linarith [mul_nonneg (sq_nonneg ‖charFun (bernoulliConvolution r) ξ‖)
      (Real.rpow_nonneg (abs_nonneg ξ) (2 * γ₂))]
  · rw [Set.indicator_of_notMem hξ, zero_add]
    have h1 : 1 ≤ |ξ| := by
      rcases not_and_or.mp (Set.mem_Icc.not.mp hξ) with hlt | hgt
      · exact (le_of_lt (by linarith)).trans ((le_abs_self (-ξ)).trans_eq (abs_neg ξ))
      · exact (le_of_lt (not_le.mp hgt)).trans (le_abs_self ξ)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (sq_nonneg _)

/-- **Three-Window Covering of $(1/2, 712/1000]$**: on every compact subinterval
$[a, b] \subseteq (1/2, 712/1000]$, there exists $\gamma \in (0, 1/2)$ such that
$(r, \xi) \mapsto |\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$ is integrable on
$[a, b] \times \mathbb{R}$. -/
theorem exists_integrable_sobolevWeight_Icc_le {a b : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b)
    (hb : b ≤ 712 / 1000) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧
      Integrable (fun p : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2 * |p.2| ^ (2 * γ))
        ((volume.restrict (Set.Icc a b)).prod volume) := by
  obtain ⟨m, subA, subB, p, P, K, θ, a', b', δ₁, κ, hm0, hcov, hwin⟩ :=
    exists_periodicMask_transversality_cover_Icc ha hab (hb.trans_lt (by norm_num))
  have hsub_win : ∀ i : Fin m, ∃ γi : ℝ, 0 < γi ∧ γi < 1 / 2 ∧
      Integrable
        (fun q : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution q.1) q.2‖ ^ 2 * |q.2| ^ (2 * γi))
        ((volume.restrict (Set.Icc (subA i) (subB i))).prod volume) := fun i ↦ by
    obtain ⟨hPi, hKi, hperi, _hinfi, hθi, hθa', ha'sub, hsubAB, hsubb', hb'1, hδ₁i, hκi,
      hTri⟩ := hwin i
    have hab'i : a' i < b' i := ha'sub.trans (hsubAB.trans_lt hsubb')
    obtain ⟨β₀, hβ₀, C, hC, hdec⟩ :=
      exists_window_sobolevFreqCutoff_decay hPi hKi hperi hθi hθa' hab'i hb'1 hδ₁i hκi
        (fun j hj c hc hcz r hr ↦
          hTri j hj c (fun k ↦ by rcases hc k with h | h | h <;> simp [h]) hcz r hr)
    exact exists_integrable_sobolevWeight_of_freqCutoff_decay ha'sub hsubAB hsubb' hβ₀ hC hdec
  choose γ_win hγ_pos hγ_lt hint_win using hsub_win
  let i₀ : Fin m := ⟨0, hm0⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let γ : ℝ := Finset.univ.inf' hne γ_win
  have hγ0 : 0 < γ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hγ_pos i
  have hγ2 : γ < 1 / 2 := (Finset.inf'_le γ_win (Finset.mem_univ i₀)).trans_lt (hγ_lt i₀)
  have hint_γ : ∀ i : Fin m,
      Integrable
        (fun q : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution q.1) q.2‖ ^ 2 * |q.2| ^ (2 * γ))
        ((volume.restrict (Set.Icc (subA i) (subB i))).prod volume) := fun i ↦
    integrable_prod_sobolevWeight_mono (hs := measure_Icc_lt_top) hγ0.le
      (Finset.inf'_le γ_win (Finset.mem_univ i)) (hint_win i)
  have hint_biUnion : ∀ S : Finset (Fin m),
      Integrable
        (fun q : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution q.1) q.2‖ ^ 2 * |q.2| ^ (2 * γ))
        ((volume.restrict (⋃ i ∈ S, Set.Icc (subA i) (subB i))).prod volume) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Measure.restrict_empty, Measure.zero_prod]
      exact integrable_zero_measure
    | insert i S _ ih =>
      have hprod_eq : ∀ s : Set ℝ, (volume.restrict s).prod (volume : Measure ℝ) =
          (volume.prod (volume : Measure ℝ)).restrict (s ×ˢ (Set.univ : Set ℝ)) := fun s ↦ by
        symm
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have h1 := hint_γ i
      rw [hprod_eq] at h1 ih ⊢
      have h_sub : ((⋃ k ∈ insert i S, Set.Icc (subA k) (subB k)) ×ˢ (Set.univ : Set ℝ)) ⊆
          (Set.Icc (subA i) (subB i) ×ˢ (Set.univ : Set ℝ)) ∪
            ((⋃ k ∈ S, Set.Icc (subA k) (subB k)) ×ˢ (Set.univ : Set ℝ)) := by
        rintro ⟨r, ξ⟩ ⟨hr, _⟩
        rw [Finset.set_biUnion_insert, Set.mem_union] at hr
        rcases hr with hr | hr
        · exact Or.inl ⟨hr, trivial⟩
        · exact Or.inr ⟨hr, trivial⟩
      exact (h1.add_measure ih).mono_measure
        ((Measure.restrict_mono h_sub le_rfl).trans (Measure.restrict_union_le _ _))
  refine ⟨γ, hγ0, hγ2, ?_⟩
  have hprod_eq : ∀ s : Set ℝ, (volume.restrict s).prod (volume : Measure ℝ) =
      (volume.prod (volume : Measure ℝ)).restrict (s ×ˢ (Set.univ : Set ℝ)) := fun s ↦ by
    symm
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h_univ := hint_biUnion Finset.univ
  have h_sub_prod : (Set.Icc a b ×ˢ (Set.univ : Set ℝ)) ⊆
      ((⋃ i ∈ (Finset.univ : Finset (Fin m)), Set.Icc (subA i) (subB i)) ×ˢ
        (Set.univ : Set ℝ)) := by
    rintro ⟨r, ξ⟩ ⟨hr, _⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hr)
    exact ⟨Set.mem_biUnion (Finset.mem_univ i) hi, trivial⟩
  rw [hprod_eq] at h_univ ⊢
  exact h_univ.mono_measure (Measure.restrict_mono h_sub_prod le_rfl)

end PaperLib.Dynamics
