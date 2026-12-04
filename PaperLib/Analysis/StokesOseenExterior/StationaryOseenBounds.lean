module

public import PaperLib.Analysis.StokesOseenExterior.ShiftedHeatKernel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Stationary Oseen Potential Estimates on $\mathbb{R}^3$

This module derives the anisotropic stationary Oseen velocity ($1 < q < 2$) and gradient
($1 < q < 4$) estimates on $\mathbb{R}^3$ for Schwartz functions solving
$(-\Delta - \lambda \partial_{x_0}) v = g$:

1. **Unified Fourier heat-semigroup convolution representation**: Combining the shifted heat
   kernel Fourier transforms from `ShiftedHeatKernel` with Fubini, FTC on $[0, T]$, dominated
   convergence as $T \to \infty$, and `ENNReal` Tonelli yields pointwise convolution domination
   by `oseenWakeKernel0` and `oseenWakeKernel1`.
2. **Weak-Young convolution and $\lambda$-rescaling**: Combining with
   `exists_weakYoung_conv_bound`, `weakL2_oseenWakeKernel0`, `weakL43_oseenWakeKernel1`, and
   spatial dilation $y = \lambda x$, we export `exists_stationary_oseen_vel_potential_bound` and
   `exists_stationary_oseen_grad_potential_bound`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

section FourierHeatConvolution

private lemma continuous_stationaryOseenDisp3D_one :
    Continuous (stationaryOseenDisp3D 1) := by
  have heq : stationaryOseenDisp3D 1 = fun ξ : Euclid3 ↦
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((2 * Real.pi * 1 * ξ 0 : ℝ) : ℂ) :=
    funext fun ξ ↦ stationaryOseenDisp3D_def 1 ξ
  rw [heq]
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0))))

private lemma re_neg_mul_stationaryOseenDisp3D_one (t : ℝ) (ξ : Euclid3) :
    (-(t : ℂ) * stationaryOseenDisp3D 1 ξ).re = -(t * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
  rw [stationaryOseenDisp3D_def]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero]

private lemma norm_exp_neg_mul_stationaryOseenDisp3D_one_le
    {t : ℝ} (ht : 0 ≤ t) (ξ : Euclid3) :
    ‖Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ)‖ ≤ 1 := by
  rw [Complex.norm_exp, re_neg_mul_stationaryOseenDisp3D_one]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

private lemma measurable_conv_ennreal {K : Euclid3 → ℝ} (hK : Measurable K)
    {g : Euclid3 → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : Euclid3 ↦ ∫⁻ y : Euclid3, ENNReal.ofReal (K (x - y)) * g y) :=
  ((hK.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
    (hg.comp measurable_snd)).lintegral_prod_right

/-- Finite-time convolution identity on the Fourier side for a kernel `K t` whose Fourier
transform equals `m ξ * exp (-t * stationaryOseenDisp3D 1 ξ)`. -/
private lemma heat_conv_finite_time_eq {K : ℝ → Euclid3 → ℂ} {m : Euclid3 → ℂ}
    {v g : 𝓢(Euclid3, ℂ)}
    (hrel : ∀ ξ : Euclid3,
      𝓕 (g : Euclid3 → ℂ) ξ = stationaryOseenDisp3D 1 ξ * 𝓕 (v : Euclid3 → ℂ) ξ)
    (hK_int : ∀ t : ℝ, 0 < t → Integrable (K t) volume)
    (hK_four : ∀ t : ℝ, 0 < t → ∀ ξ : Euclid3,
      𝓕 (K t) ξ = m ξ * Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ))
    (hm_int : Integrable (fun ξ : Euclid3 ↦ m ξ * 𝓕 (g : Euclid3 → ℂ) ξ) volume)
    {T : ℝ} (hT : 0 < T) (x : Euclid3) :
    ∫ t in Set.Ioc (0 : ℝ) T, (∫ y : Euclid3, K t (x - y) * g y) =
      ∫ ξ : Euclid3,
        Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
          (1 - Complex.exp (-(T : ℂ) * stationaryOseenDisp3D 1 ξ)) *
          𝓕 (v : Euclid3 → ℂ) ξ := by
  have hslice : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      (∫ y : Euclid3, K t (x - y) * g y) =
        ∫ ξ : Euclid3,
          Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
            Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) *
            𝓕 (g : Euclid3 → ℂ) ξ := by
    intro t ht
    have hFg_int : Integrable (𝓕 (g : Euclid3 → ℂ)) volume := by
      simpa only [SchwartzMap.fourier_coe] using (𝓕 g).integrable
    have hginv : ∀ y : Euclid3, g y =
        ∫ ξ : Euclid3, Complex.exp ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) *
          𝓕 (g : Euclid3 → ℂ) ξ := by
      intro y
      have h1 := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f y)
        (SchwartzMap.instFourierPair.fourierInv_fourier_eq g)
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq'] at h1
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_eq_mul, real_inner_comm ξ y]
    have hprod_int : Integrable (Function.uncurry fun y ξ : Euclid3 ↦
        K t (x - y) * (Complex.exp ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) *
          𝓕 (g : Euclid3 → ℂ) ξ)) (volume.prod volume) := by
      have hK_sub : Integrable (fun y : Euclid3 ↦ K t (x - y)) volume :=
        (hK_int t ht.1).comp_sub_left x
      have hnorm : Integrable (fun p : Euclid3 × Euclid3 ↦
          ‖K t (x - p.1)‖ * ‖𝓕 (g : Euclid3 → ℂ) p.2‖) (volume.prod volume) :=
        hK_sub.norm.mul_prod hFg_int.norm
      have hm1 : AEStronglyMeasurable (fun p : Euclid3 × Euclid3 ↦ K t (x - p.1))
          (volume.prod volume) :=
        hK_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : AEStronglyMeasurable (fun p : Euclid3 × Euclid3 ↦
          Complex.exp ((2 * Real.pi * ⟪p.1, p.2⟫ : ℝ) * Complex.I)) (volume.prod volume) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_inner)).mul continuous_const)).aestronglyMeasurable
      have hm3 : AEStronglyMeasurable
          (fun p : Euclid3 × Euclid3 ↦ 𝓕 (g : Euclid3 → ℂ) p.2) (volume.prod volume) :=
        hFg_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine hnorm.mono' (hm1.mul (hm2.mul hm3)) (Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]
    calc ∫ y : Euclid3, K t (x - y) * g y
        = ∫ y : Euclid3, ∫ ξ : Euclid3,
            K t (x - y) * (Complex.exp ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) *
              𝓕 (g : Euclid3 → ℂ) ξ) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [hginv y, ← integral_const_mul]
      _ = ∫ ξ : Euclid3, ∫ y : Euclid3,
            K t (x - y) * (Complex.exp ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) *
              𝓕 (g : Euclid3 → ℂ) ξ) := integral_integral_swap hprod_int
      _ = ∫ ξ : Euclid3,
            Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
              Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) *
              𝓕 (g : Euclid3 → ℂ) ξ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          have hsub : (∫ y : Euclid3,
              K t (x - y) * (Complex.exp ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) * Complex.I) *
                𝓕 (g : Euclid3 → ℂ) ξ)) =
              (Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * 𝓕 (K t) ξ) *
                𝓕 (g : Euclid3 → ℂ) ξ := by
            have hKfour :
                Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * 𝓕 (K t) ξ *
                  𝓕 (g : Euclid3 → ℂ) ξ =
                ∫ z : Euclid3,
                  Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
                    (Complex.exp ((↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I)) • K t z) *
                    𝓕 (g : Euclid3 → ℂ) ξ := by
              rw [Real.fourier_eq' (K t) ξ, ← integral_const_mul, ← integral_mul_const]
            rw [hKfour]
            have hinv := MeasureTheory.integral_sub_left_eq_self
              (fun z : Euclid3 ↦ Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
                (Complex.exp ((↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I)) • K t z) *
                𝓕 (g : Euclid3 → ℂ) ξ) volume x
            rw [← hinv]
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only
            simp only [smul_eq_mul]
            rw [show Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
                (Complex.exp ((↑(-2 * Real.pi * ⟪x - y, ξ⟫) * Complex.I)) * K t (x - y)) *
                𝓕 (g : Euclid3 → ℂ) ξ =
                K t (x - y) *
                ((Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
                  Complex.exp ((↑(-2 * Real.pi * ⟪x - y, ξ⟫) * Complex.I))) *
                  𝓕 (g : Euclid3 → ℂ) ξ) by ring]
            rw [← Complex.exp_add]
            congr 3
            rw [inner_sub_left]
            push_cast
            ring
          rw [hsub, hK_four t ht.1 ξ]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioc hslice]
  have hprod_tξ : Integrable (Function.uncurry fun (t : ℝ) (ξ : Euclid3) ↦
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
        Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) *
        𝓕 (g : Euclid3 → ℂ) ξ) ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) := by
    have hconst_int :
        Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      integrable_const 1
    have hdom : Integrable
        (fun p : ℝ × Euclid3 ↦ (1 : ℝ) * ‖m p.2 * 𝓕 (g : Euclid3 → ℂ) p.2‖)
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) :=
      hconst_int.mul_prod hm_int.norm
    have hmeas1 : AEStronglyMeasurable (fun p : ℝ × Euclid3 ↦
        Complex.exp ((2 * Real.pi * ⟪x, p.2⟫ : ℝ) * Complex.I) *
          Complex.exp (-(p.1 : ℂ) * stationaryOseenDisp3D 1 p.2))
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_snd))).mul continuous_const)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
            (continuous_stationaryOseenDisp3D_one.comp continuous_snd)))).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable
        (fun p : ℝ × Euclid3 ↦ m p.2 * 𝓕 (g : Euclid3 → ℂ) p.2)
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) :=
      hm_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hmeas_all : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (ξ : Euclid3) ↦
        Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
          Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) *
          𝓕 (g : Euclid3 → ℂ) ξ) ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) := by
      refine (hmeas1.mul hmeas2).congr (Eventually.of_forall fun p ↦ ?_)
      simp only [Pi.mul_apply, Function.uncurry]; ring
    refine hdom.mono' hmeas_all ?_
    have hae : ∀ᵐ p : ℝ × Euclid3 ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume),
        0 ≤ p.1 := by
      have ht_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), 0 ≤ t :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ht.1.le
      exact Measure.quasiMeasurePreserving_fst.ae ht_ae
    filter_upwards [hae] with ⟨t, ξ⟩ ht0
    simp only [Function.uncurry, one_mul]
    rw [show Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
        Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) * 𝓕 (g : Euclid3 → ℂ) ξ =
        Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
        Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) *
        (m ξ * 𝓕 (g : Euclid3 → ℂ) ξ) by ring,
      norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_exp_neg_mul_stationaryOseenDisp3D_one_le ht0 ξ)
  rw [integral_integral_swap hprod_tξ]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hfact : (∫ t in Set.Ioc (0 : ℝ) T,
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
        Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) * 𝓕 (g : Euclid3 → ℂ) ξ) =
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
        (∫ t in (0 : ℝ)..T, Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) *
          (stationaryOseenDisp3D 1 ξ * 𝓕 (v : Euclid3 → ℂ) ξ)) := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [hrel ξ]; ring
  rw [hfact]
  set a : ℂ := stationaryOseenDisp3D 1 ξ
  have hftc : (∫ t in (0 : ℝ)..T,
      Complex.exp (-(t : ℂ) * a) * (a * 𝓕 (v : Euclid3 → ℂ) ξ)) =
      (1 - Complex.exp (-(T : ℂ) * a)) * 𝓕 (v : Euclid3 → ℂ) ξ := by
    let F : ℝ → ℂ := fun t ↦ -Complex.exp (-(t : ℂ) * a) * 𝓕 (v : Euclid3 → ℂ) ξ
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt F (Complex.exp (-(t : ℂ) * a) * (a * 𝓕 (v : Euclid3 → ℂ) ξ)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * a) (-a) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt.neg).mul_const a
      have h2 : HasDerivAt F
          (-(Complex.exp (-(t : ℂ) * a) * (-a)) * 𝓕 (v : Euclid3 → ℂ) ξ) t :=
        ((h1.cexp).neg).mul_const (𝓕 (v : Euclid3 → ℂ) ξ)
      convert h2 using 1; ring
    have hcont : Continuous (fun t : ℝ ↦
        Complex.exp (-(t : ℂ) * a) * (a * 𝓕 (v : Euclid3 → ℂ) ξ)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).mul continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
    dsimp only [F]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    ring
  rw [hftc]
  ring

private lemma tendsto_heat_tail_zero {m : Euclid3 → ℂ} {v : 𝓢(Euclid3, ℂ)}
    (hmv_int : Integrable (fun ξ : Euclid3 ↦ m ξ * 𝓕 (v : Euclid3 → ℂ) ξ) volume)
    (x : Euclid3) :
    Tendsto (fun n : ℕ ↦ ∫ ξ : Euclid3,
        Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
          Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
          𝓕 (v : Euclid3 → ℂ) ξ) atTop (𝓝 0) := by
  have h0 : ∫ ξ : Euclid3, (0 : ℂ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence
    (fun ξ ↦ ‖m ξ * 𝓕 (v : Euclid3 → ℂ) ξ‖) ?_ hmv_int.norm ?_ ?_
  · intro n
    have hcont : Continuous (fun ξ : Euclid3 ↦
        Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)).mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_stationaryOseenDisp3D_one))
    refine (hcont.aestronglyMeasurable.mul hmv_int.aestronglyMeasurable).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Pi.mul_apply]; ring
  · intro n
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [show Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
        Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
        𝓕 (v : Euclid3 → ℂ) ξ =
        Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
        Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
        (m ξ * 𝓕 (v : Euclid3 → ℂ) ξ) by ring,
      norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_exp_neg_mul_stationaryOseenDisp3D_one_le (by positivity) ξ)
  · have hae_ne : ∀ᵐ ξ : Euclid3 ∂volume, ξ ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hae_ne] with ξ hξ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : ∀ n : ℕ,
        ‖Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
          Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
          𝓕 (v : Euclid3 → ℂ) ξ‖ =
        Real.exp (-(((n : ℝ) + 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) *
          ‖m ξ * 𝓕 (v : Euclid3 → ℂ) ξ‖ := by
      intro n
      rw [show Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
          Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
          𝓕 (v : Euclid3 → ℂ) ξ =
          Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
          (m ξ * 𝓕 (v : Euclid3 → ℂ) ξ) by ring,
        norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp,
        re_neg_mul_stationaryOseenDisp3D_one]
    simp_rw [hnorm_eq]
    have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
      have : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      positivity
    have h1 :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hpos
    have hexp0 : Tendsto (fun n : ℕ ↦
        Real.exp (-(((n : ℝ) + 1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    simpa only [zero_mul] using hexp0.mul_const ‖m ξ * 𝓕 (v : Euclid3 → ℂ) ξ‖

/-- Unified pointwise `ENNReal` convolution domination from a real kernel `H t z` with Fourier
symbol `m ξ * exp(-t * a(ξ))` whose time integral is dominated by `C * W z`. -/
private lemma enorm_heat_conv_le
    {H : ℝ → Euclid3 → ℝ} {W : Euclid3 → ℝ} {m : Euclid3 → ℂ}
    {C : ℝ} {v g : 𝓢(Euclid3, ℂ)} {val : ℂ} (x : Euclid3)
    (hrel : ∀ ξ : Euclid3,
      𝓕 (g : Euclid3 → ℂ) ξ = stationaryOseenDisp3D 1 ξ * 𝓕 (v : Euclid3 → ℂ) ξ)
    (hH_int : ∀ t : ℝ, 0 < t → Integrable (fun z : Euclid3 ↦ (H t z : ℂ)) volume)
    (hH_four : ∀ t : ℝ, 0 < t → ∀ ξ : Euclid3,
      𝓕 (fun z : Euclid3 ↦ (H t z : ℂ)) ξ =
        m ξ * Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ))
    (hH_meas_sub : Measurable (fun p : ℝ × Euclid3 ↦ H p.1 (x - p.2)))
    (hH_meas_time : ∀ z : Euclid3, Measurable (fun t : ℝ ↦ H t z))
    (hW_meas : Measurable W)
    (hH_bound : ∀ z : Euclid3, z ≠ 0 →
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |H t z| ≤
        ENNReal.ofReal C * ENNReal.ofReal (W z))
    (hmv_int : Integrable (fun ξ : Euclid3 ↦ m ξ * 𝓕 (v : Euclid3 → ℂ) ξ) volume)
    (hmg_int : Integrable (fun ξ : Euclid3 ↦ m ξ * 𝓕 (g : Euclid3 → ℂ) ξ) volume)
    (hval : val = ∫ ξ : Euclid3,
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
        (m ξ * 𝓕 (v : Euclid3 → ℂ) ξ)) :
    ‖val‖ₑ ≤
      ENNReal.ofReal C * ∫⁻ y : Euclid3, ENNReal.ofReal (W (x - y)) * ‖g y‖ₑ := by
  have hconv_bound : ∀ n : ℕ,
      ‖∫ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
          ∫ y : Euclid3, (H t (x - y) : ℂ) * g y‖ₑ ≤
        ENNReal.ofReal C * ∫⁻ y : Euclid3, ENNReal.ofReal (W (x - y)) * ‖g y‖ₑ := by
    intro n
    have hmeas_ty : Measurable (fun p : ℝ × Euclid3 ↦
        ENNReal.ofReal |H p.1 (x - p.2)| * ‖g p.2‖ₑ) :=
      (continuous_abs.measurable.comp hH_meas_sub).ennreal_ofReal.mul
        (g.continuous.eNorm.measurable.comp measurable_snd)
    calc ‖∫ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
            ∫ y : Euclid3, (H t (x - y) : ℂ) * g y‖ₑ
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
            ‖∫ y : Euclid3, (H t (x - y) : ℂ) * g y‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
            ∫⁻ y : Euclid3, ENNReal.ofReal |H t (x - y)| * ‖g y‖ₑ := by
          refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t _ ↦ ?_)
          refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
          refine lintegral_mono fun y ↦ ?_
          rw [eNorm_mul, eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
            Real.eNorm_eq_ofReal_abs]
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ∫⁻ y : Euclid3, ENNReal.ofReal |H t (x - y)| * ‖g y‖ₑ :=
          lintegral_mono_set Set.Ioc_subset_Ioi_self
      _ = ∫⁻ y : Euclid3,
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |H t (x - y)| * ‖g y‖ₑ :=
          lintegral_lintegral_swap hmeas_ty.aemeasurable
      _ = ∫⁻ y : Euclid3,
            (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |H t (x - y)|) * ‖g y‖ₑ := by
          refine lintegral_congr fun y ↦ ?_
          exact lintegral_mul_const _
            (continuous_abs.measurable.comp (hH_meas_time (x - y))).ennreal_ofReal
      _ ≤ ∫⁻ y : Euclid3, (ENNReal.ofReal C * ENNReal.ofReal (W (x - y))) * ‖g y‖ₑ := by
          refine lintegral_mono_ae ?_
          have hae : ∀ᵐ y : Euclid3 ∂volume, y ≠ x := by
            rw [ae_iff]; simp [measure_singleton]
          filter_upwards [hae] with y hy
          exact mul_le_mul_left (hH_bound (x - y) (sub_ne_zero.2 hy.symm)) _
      _ = ENNReal.ofReal C * ∫⁻ y : Euclid3, ENNReal.ofReal (W (x - y)) * ‖g y‖ₑ := by
          simp_rw [mul_assoc]
          exact lintegral_const_mul _
            ((hW_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul
              g.continuous.eNorm.measurable)
  have htend : Tendsto (fun n : ℕ ↦
      ∫ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1), ∫ y : Euclid3, (H t (x - y) : ℂ) * g y)
      atTop (𝓝 val) := by
    have hrew : ∀ n : ℕ,
        (∫ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1), ∫ y : Euclid3, (H t (x - y) : ℂ) * g y) =
        val - ∫ ξ : Euclid3,
          Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
            Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
            𝓕 (v : Euclid3 → ℂ) ξ := by
      intro n
      rw [heat_conv_finite_time_eq (K := fun t z ↦ (H t z : ℂ)) (m := m) hrel hH_int hH_four
        hmg_int (by positivity : (0 : ℝ) < (n : ℝ) + 1) x]
      have hcexp_cont : Continuous (fun ξ : Euclid3 ↦
          Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)
      have hint1 : Integrable (fun ξ : Euclid3 ↦
          Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
            (m ξ * 𝓕 (v : Euclid3 → ℂ) ξ)) volume := by
        refine hmv_int.norm.mono'
          (hcexp_cont.aestronglyMeasurable.mul hmv_int.aestronglyMeasurable)
          (Eventually.of_forall fun ξ ↦ ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hint2 : Integrable (fun ξ : Euclid3 ↦
          Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
            Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
            𝓕 (v : Euclid3 → ℂ) ξ) volume := by
        have hcexp2 : Continuous (fun ξ : Euclid3 ↦
            Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
              Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ)) :=
          hcexp_cont.mul (Complex.continuous_exp.comp
            (continuous_const.mul continuous_stationaryOseenDisp3D_one))
        refine hmv_int.norm.mono'
          ((hcexp2.aestronglyMeasurable.mul hmv_int.aestronglyMeasurable).congr
            (Eventually.of_forall fun ξ ↦ by simp only [Pi.mul_apply]; ring))
          (Eventually.of_forall fun ξ ↦ ?_)
        rw [show Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) * m ξ *
            Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
            𝓕 (v : Euclid3 → ℂ) ξ =
            Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
            Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ) *
            (m ξ * 𝓕 (v : Euclid3 → ℂ) ξ) by ring,
          norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_exp_neg_mul_stationaryOseenDisp3D_one_le (by positivity) ξ)
      rw [hval, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
    simp_rw [hrew]
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_heat_tail_zero hmv_int x)
  exact le_of_tendsto (htend.eNorm) (Eventually.of_forall hconv_bound)

private lemma enorm_vel_le_conv_oseenWakeKernel0 {v g : 𝓢(Euclid3, ℂ)}
    (hrel : ∀ ξ : Euclid3,
      𝓕 (g : Euclid3 → ℂ) ξ = stationaryOseenDisp3D 1 ξ * 𝓕 (v : Euclid3 → ℂ) ξ)
    (x : Euclid3) :
    ‖v x‖ₑ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-3 / 2 : ℝ) * (4 * Real.sqrt Real.pi)) *
      ∫⁻ y : Euclid3, ENNReal.ofReal (oseenWakeKernel0 (x - y)) * ‖g y‖ₑ := by
  have hFv_int : Integrable (𝓕 (v : Euclid3 → ℂ)) volume := by
    simpa only [SchwartzMap.fourier_coe] using (𝓕 v).integrable
  have hFg_int : Integrable (𝓕 (g : Euclid3 → ℂ)) volume := by
    simpa only [SchwartzMap.fourier_coe] using (𝓕 g).integrable
  have hval : v x = ∫ ξ : Euclid3,
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
        ((1 : ℂ) * 𝓕 (v : Euclid3 → ℂ) ξ) := by
    have h1 := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f x)
      (SchwartzMap.instFourierPair.fourierInv_fourier_eq v)
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq'] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, real_inner_comm ξ x, one_mul]
  refine enorm_heat_conv_le (H := shiftedHeatKernel) (W := oseenWakeKernel0)
    (m := fun _ ↦ (1 : ℂ)) x hrel
    (fun t ht ↦ integrable_shiftedHeatKernel ht)
    (fun t ht ξ ↦ by rw [one_mul]; exact fourier_shiftedHeatKernel ht ξ)
    (measurable_shiftedHeatKernel_sub x) measurable_shiftedHeatKernel_time
    measurable_oseenWakeKernel0 (fun z hz ↦ ?_)
    (by simpa only [one_mul] using hFv_int) (by simpa only [one_mul] using hFg_int) hval
  have heq : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |shiftedHeatKernel t z|) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (shiftedHeatKernel t z) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [abs_of_nonneg (shiftedHeatKernel_nonneg ht z)]
  rw [heq]
  exact lintegral_shiftedHeatKernel_le hz

private lemma enorm_grad_le_conv_oseenWakeKernel1 {v g : 𝓢(Euclid3, ℂ)}
    (hrel : ∀ ξ : Euclid3,
      𝓕 (g : Euclid3 → ℂ) ξ = stationaryOseenDisp3D 1 ξ * 𝓕 (v : Euclid3 → ℂ) ξ)
    (j : Fin 3) (x : Euclid3) :
    ‖fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ))‖ₑ ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-3 / 2 : ℝ) * max 32 (8 * Real.sqrt Real.pi)) *
        ∫⁻ y : Euclid3, ENNReal.ofReal (oseenWakeKernel1 (x - y)) * ‖g y‖ₑ := by
  let m : Euclid3 → ℂ := fun ξ ↦ 2 * Real.pi * Complex.I * (ξ j : ℂ)
  have htemp :
      (fun ξ : Euclid3 ↦ ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single j (1 : ℝ))).hasTemperateGrowth
  have hmul_int : ∀ f : 𝓢(Euclid3, ℂ),
      Integrable (fun ξ : Euclid3 ↦ m ξ * 𝓕 (f : Euclid3 → ℂ) ξ) volume := by
    intro f
    have h1 := ((2 * Real.pi * Complex.I : ℂ) •
      SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclid3 ↦ ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫)
        (𝓕 f)).integrable (μ := volume)
    refine h1.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp]
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, Complex.real_smul,
      smul_eq_mul, SchwartzMap.fourier_coe, m]
    ring
  have hval : fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)) =
      ∫ ξ : Euclid3,
        Complex.exp ((2 * Real.pi * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          (m ξ * 𝓕 (v : Euclid3 → ℂ) ξ) := by
    let dv : 𝓢(Euclid3, ℂ) := LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) v
    have hdv_x :
        dv x = fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)) := rfl
    have h1 := congrArg (fun f : 𝓢(Euclid3, ℂ) ↦ f x)
      (SchwartzMap.instFourierPair.fourierInv_fourier_eq dv)
    rw [hdv_x, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_lineDerivOp_eq,
      Real.fourierInv_eq'] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp,
      real_inner_comm ξ x]
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, Complex.real_smul,
      smul_eq_mul, SchwartzMap.fourier_coe, m]
    ring
  exact enorm_heat_conv_le (H := shiftedHeatKernelDeriv j) (W := oseenWakeKernel1) (m := m) x
    hrel (fun t ht ↦ integrable_shiftedHeatKernelDeriv ht j)
    (fun t ht ξ ↦ fourier_shiftedHeatKernelDeriv ht j ξ)
    (measurable_shiftedHeatKernelDeriv_sub j x) (measurable_shiftedHeatKernelDeriv_time j)
    measurable_oseenWakeKernel1 (fun z hz ↦ lintegral_abs_shiftedHeatKernelDeriv_le j hz)
    (hmul_int v) (hmul_int g) hval

end FourierHeatConvolution

section StationaryOseenPotentialBounds

private def invSmulCLE {lam : ℝ} (hlam : 0 < lam) : Euclid3 ≃L[ℝ] Euclid3 where
  toFun := fun y ↦ lam⁻¹ • y
  invFun := fun y ↦ lam • y
  map_add' := fun x y ↦ smul_add _ _ _
  map_smul' := fun c x ↦ smul_comm _ _ _
  left_inv := fun y ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  right_inv := fun y ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  continuous_toFun := continuous_const_smul lam⁻¹
  continuous_invFun := continuous_const_smul lam

private lemma invSmulCLE_apply {lam : ℝ} (hlam : 0 < lam) (y : Euclid3) :
    invSmulCLE hlam y = lam⁻¹ • y := rfl

private lemma lpNorm_comp_inv_smul_memLp {E : Type*} [NormedAddCommGroup E]
    {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) {f : Euclid3 → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    lpNorm (fun y : Euclid3 ↦ f (lam⁻¹ • y)) (ENNReal.ofReal p) volume =
      lam ^ (3 / p) * lpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm_int : Integrable (fun x : Euclid3 ↦ ‖f x‖ ^ p) volume := by
    have h1 := hf.integrable_norm_rpow hp0 hp_top
    rwa [ENNReal.toReal_ofReal hp.le] at h1
  have hcomp_int : Integrable (fun y : Euclid3 ↦ ‖f (lam⁻¹ • y)‖ ^ p) volume :=
    hnorm_int.comp_smul (inv_ne_zero hlam.ne')
  have hcomp_meas : AEStronglyMeasurable (fun y : Euclid3 ↦ f (lam⁻¹ • y)) volume := by
    have hmap := Measure.map_addHaar_smul (volume : Measure Euclid3) (inv_ne_zero hlam.ne')
    have h1 : AEStronglyMeasurable f (Measure.map (fun y : Euclid3 ↦ lam⁻¹ • y) volume) := by
      rw [hmap]
      exact hf.aestronglyMeasurable.smul_measure _
    exact h1.comp_measurable (continuous_const_smul lam⁻¹).measurable
  have hnorm_eq : (∫ y : Euclid3, ‖f (lam⁻¹ • y)‖ ^ p) =
      lam ^ 3 * ∫ x : Euclid3, ‖f x‖ ^ p := by
    have hcomp := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Euclid3)
      (fun x : Euclid3 ↦ ‖f x‖ ^ p) hlam.le
    have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
    rw [hfin] at hcomp
    simpa only [smul_eq_mul] using hcomp
  have hlp_eq : ∀ {g : Euclid3 → E}, AEStronglyMeasurable g volume →
      Integrable (fun x : Euclid3 ↦ ‖g x‖ ^ p) volume →
      lpNorm g (ENNReal.ofReal p) volume = (∫ x : Euclid3, ‖g x‖ ^ p) ^ (1 / p) := by
    intro g hg hg_int
    unfold lpNorm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg, ENNReal.toReal_ofReal hp.le]
    have hlin : (∫⁻ x : Euclid3, ‖g x‖ₑ ^ p) =
        ENNReal.ofReal (∫ x : Euclid3, ‖g x‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    have hint_nn : 0 ≤ ∫ x : Euclid3, ‖g x‖ ^ p :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [hlin, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
  rw [hlp_eq hcomp_meas hcomp_int, hlp_eq hf.aestronglyMeasurable hnorm_int, hnorm_eq,
    Real.mul_rpow (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  rw [← Real.rpow_natCast lam 3, ← Real.rpow_mul hlam.le]
  congr 1; ring

private lemma dilate_schwartz_fourier {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(Euclid3, ℂ)) :
    let fD : 𝓢(Euclid3, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invSmulCLE hlam) f
    ∀ η : Euclid3,
      𝓕 (fD : Euclid3 → ℂ) η =
        (lam ^ 3 : ℂ) * 𝓕 (f : Euclid3 → ℂ) (lam • η) := by
  intro fD η
  rw [Real.fourier_eq', Real.fourier_eq']
  have heq : (fun y : Euclid3 ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪y, η⟫) * Complex.I)) • (fD : Euclid3 → ℂ) y) =
      fun y : Euclid3 ↦
        Complex.exp ((↑(-2 * Real.pi * ⟪lam⁻¹ • y, lam • η⟫) * Complex.I)) •
          f (lam⁻¹ • y) := by
    ext y
    have hfD : (fD : Euclid3 → ℂ) y = f (lam⁻¹ • y) := rfl
    rw [hfD, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    congr 3
    field_simp [hlam.ne']
  rw [heq]
  have hcomp := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Euclid3)
    (fun x : Euclid3 ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪x, lam • η⟫) * Complex.I)) • f x) hlam.le
  have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
  rw [hfin] at hcomp
  simpa only [Complex.real_smul, Complex.ofReal_pow] using hcomp

private lemma stationaryOseenDisp3D_smul {lam : ℝ} (ξ : Euclid3) :
    stationaryOseenDisp3D lam (lam • ξ) =
      ((lam ^ 2 : ℝ) : ℂ) * stationaryOseenDisp3D 1 ξ := by
  rw [stationaryOseenDisp3D_def, stationaryOseenDisp3D_def]
  have hnorm : ‖lam • ξ‖ ^ 2 = lam ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm]
  simp only [PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Anisotropic 3D stationary Oseen velocity potential estimate ($1 < q < 2$)**:
for every $\lambda > 0$ and Schwartz pair $(v, g)$ solving
$(-\Delta - \lambda \partial_{x_0}) v = g$,
$\lambda^{1/2} \|v\|_{L^{2q/(2 - q)}(\mathbb{R}^3)} \le C_q \|g\|_{L^q(\mathbb{R}^3)}$. -/
theorem exists_stationary_oseen_vel_potential_bound {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam : ℝ), 0 < lam →
        ∀ (v g : 𝓢(Euclid3, ℂ)),
          (∀ ξ : Euclid3,
            𝓕 (g : Euclid3 → ℂ) ξ =
              stationaryOseenDisp3D lam ξ * 𝓕 (v : Euclid3 → ℂ) ξ) →
          lam ^ (1 / 2 : ℝ) *
              lpNorm (v : Euclid3 → ℂ) (ENNReal.ofReal (2 * q / (2 - q))) volume ≤
            C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqr : 1 < q⁻¹ + (2 : ℝ)⁻¹ := by
    have : (2 : ℝ)⁻¹ < q⁻¹ := inv_strictAnti₀ hq0 hq2
    linarith
  obtain ⟨Cw, hCw_pos, hweak⟩ :=
    exists_weakYoung_conv_bound (r := 2) (q := q) (by norm_num) hq1 hqr
  let C0 : ℝ := (4 * Real.pi) ^ (-3 / 2 : ℝ) * (4 * Real.sqrt Real.pi)
  have hC0_pos : 0 < C0 := by positivity
  let C : ℝ := C0 * (Cw * (32 : ℝ) ^ (1 / 2 : ℝ))
  have hC_pos : 0 < C := by positivity
  have hs_eq : (q⁻¹ + (2 : ℝ)⁻¹ - 1)⁻¹ = 2 * q / (2 - q) := by
    have h2q : 2 - q ≠ 0 := by linarith
    have hden : q⁻¹ + (2 : ℝ)⁻¹ - 1 = (2 - q) / (2 * q) := by
      field_simp [hq0.ne']; ring
    rw [hden, inv_div]
  have hs_pos : 0 < 2 * q / (2 - q) := div_pos (by positivity) (by linarith)
  refine ⟨C, hC_pos, fun lam hlam v g hrel ↦ ?_⟩
  let vD : 𝓢(Euclid3, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invSmulCLE hlam) v
  let gD : 𝓢(Euclid3, ℂ) := ((lam ^ 2 : ℝ)⁻¹ : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invSmulCLE hlam) g
  have hrel1 : ∀ η : Euclid3,
      𝓕 (gD : Euclid3 → ℂ) η =
        stationaryOseenDisp3D 1 η * 𝓕 (vD : Euclid3 → ℂ) η := by
    intro η
    have hFg_smul : 𝓕 (gD : Euclid3 → ℂ) η =
        ((lam ^ 2 : ℝ)⁻¹ : ℂ) *
          𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invSmulCLE hlam) g :
            Euclid3 → ℂ) η := by
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [gD, smul_apply, smul_eq_mul]; ring
    rw [hFg_smul, dilate_schwartz_fourier hlam g η, dilate_schwartz_fourier hlam v η,
      hrel (lam • η), stationaryOseenDisp3D_smul η]
    have hlamC : ((lam ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hlam 2).ne'
    field_simp [hlamC]
  have hbound1 : lpNorm (vD : Euclid3 → ℂ) (ENNReal.ofReal (2 * q / (2 - q))) volume ≤
      C * lpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
    set s : ℝ := 2 * q / (2 - q)
    have hwy := hweak 32 (by norm_num) oseenWakeKernel0 measurable_oseenWakeKernel0
      oseenWakeKernel0_nonneg (fun α hα ↦ weakL2_oseenWakeKernel0 hα) (gD : Euclid3 → ℂ)
      gD.continuous.aestronglyMeasurable
    rw [hs_eq] at hwy
    have hpt : ∀ x : Euclid3,
        ‖vD x‖ₑ ^ s ≤ (ENNReal.ofReal C0) ^ s *
          (∫⁻ y : Euclid3, ENNReal.ofReal (oseenWakeKernel0 (x - y)) * ‖gD y‖ₑ) ^ s := by
      intro x
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]
      exact ENNReal.rpow_le_rpow (enorm_vel_le_conv_oseenWakeKernel0 hrel1 x) hs_pos.le
    have hlint_le : (∫⁻ x : Euclid3, ‖vD x‖ₑ ^ s) ^ (1 / s) ≤
        ENNReal.ofReal C * (∫⁻ x : Euclid3, ‖gD x‖ₑ ^ q) ^ (1 / q) := by
      calc (∫⁻ x : Euclid3, ‖vD x‖ₑ ^ s) ^ (1 / s)
          ≤ (∫⁻ x : Euclid3, (ENNReal.ofReal C0) ^ s *
              (∫⁻ y : Euclid3, ENNReal.ofReal (oseenWakeKernel0 (x - y)) * ‖gD y‖ₑ) ^ s) ^
                (1 / s) :=
            ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
        _ = ENNReal.ofReal C0 *
              (∫⁻ x : Euclid3,
                (∫⁻ y : Euclid3,
                  ENNReal.ofReal (oseenWakeKernel0 (x - y)) * ‖gD y‖ₑ) ^ s) ^ (1 / s) := by
            rw [lintegral_const_mul _ ((measurable_conv_ennreal
              measurable_oseenWakeKernel0 gD.continuous.eNorm.measurable).pow_const s),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal C0 *
              (ENNReal.ofReal (Cw * (32 : ℝ) ^ (1 / 2 : ℝ)) *
                (∫⁻ x : Euclid3, ‖gD x‖ₑ ^ q) ^ (1 / q)) :=
            mul_le_mul_right hwy _
        _ = ENNReal.ofReal C * (∫⁻ x : Euclid3, ‖gD x‖ₑ ^ q) ^ (1 / q) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC0_pos.le]
    have hmem_g : MemLp (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume :=
      gD.memLp (ENNReal.ofReal q) volume
    have heLp_le : eLpNorm (vD : Euclid3 → ℂ) (ENNReal.ofReal s) volume ≤
        ENNReal.ofReal C * eLpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hs_pos]) ENNReal.ofReal_ne_top
          vD.continuous.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top
          gD.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hs_pos.le, ENNReal.toReal_ofReal hq0.le]
      exact hlint_le
    have hfin : ENNReal.ofReal C * eLpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_g.eLpNorm_lt_top
    have htr := ENNReal.toReal_mono hfin.ne heLp_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htr
    exact htr
  have hv_scale : lpNorm (vD : Euclid3 → ℂ) (ENNReal.ofReal (2 * q / (2 - q))) volume =
      lam ^ (3 / (2 * q / (2 - q))) *
        lpNorm (v : Euclid3 → ℂ) (ENNReal.ofReal (2 * q / (2 - q))) volume :=
    lpNorm_comp_inv_smul_memLp hs_pos hlam (v.memLp _ volume)
  have hg_scale : lpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume =
      (lam ^ 2)⁻¹ *
        (lam ^ (3 / q) * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume) := by
    have hsmul : lpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume =
        (lam ^ 2)⁻¹ *
          lpNorm (fun y : Euclid3 ↦ g (lam⁻¹ • y)) (ENNReal.ofReal q) volume := by
      unfold lpNorm
      have h1 : (gD : Euclid3 → ℂ) =
          ((lam ^ 2 : ℝ)⁻¹ : ℂ) • (fun y : Euclid3 ↦ g (lam⁻¹ • y)) :=
        funext fun y ↦ by
          simp only [gD, smul_apply, Pi.smul_apply,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
            invSmulCLE_apply]
      rw [h1, eLpNorm_const_smul, ENNReal.toReal_mul]
      congr 1
      rw [← ofReal_norm, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [hsmul, lpNorm_comp_inv_smul_memLp hq0 hlam (g.memLp _ volume)]
  rw [hv_scale, hg_scale] at hbound1
  have hmul_pos : 0 < lam ^ (2 - 3 / q) := Real.rpow_pos_of_pos hlam _
  have hfinal := mul_le_mul_of_nonneg_left hbound1 hmul_pos.le
  have hlhs : lam ^ (2 - 3 / q) * (lam ^ (3 / (2 * q / (2 - q))) *
      lpNorm (v : Euclid3 → ℂ) (ENNReal.ofReal (2 * q / (2 - q))) volume) =
      lam ^ (1 / 2 : ℝ) *
        lpNorm (v : Euclid3 → ℂ) (ENNReal.ofReal (2 * q / (2 - q))) volume := by
    rw [← mul_assoc, ← Real.rpow_add hlam]
    congr 2
    field_simp [hq0.ne']; ring
  have hrhs : lam ^ (2 - 3 / q) *
      (C * ((lam ^ 2)⁻¹ * (lam ^ (3 / q) *
        lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume))) =
      C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
    have hpow2 : (lam ^ 2)⁻¹ = lam ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
        Real.rpow_natCast]
    rw [hpow2]
    have hcancel : lam ^ (2 - 3 / q) * lam ^ (-2 : ℝ) * lam ^ (3 / q) = 1 := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
      have : 2 - 3 / q + (-2 : ℝ) + 3 / q = 0 := by ring
      rw [this, Real.rpow_zero]
    calc lam ^ (2 - 3 / q) *
          (C * (lam ^ (-2 : ℝ) * (lam ^ (3 / q) *
            lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume)))
        = (lam ^ (2 - 3 / q) * lam ^ (-2 : ℝ) * lam ^ (3 / q)) *
            (C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume) := by ring
      _ = C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by rw [hcancel, one_mul]
  linarith

/-- **Anisotropic 3D stationary Oseen gradient potential estimate ($1 < q < 4$)**:
for every $\lambda > 0$, Schwartz pair $(v, g)$ solving
$(-\Delta - \lambda \partial_{x_0}) v = g$, and coordinate $j \in \mathrm{Fin}\,3$,
$\lambda^{1/4} \|\partial_{x_j} v\|_{L^{4q/(4 - q)}(\mathbb{R}^3)} \le
C_q \|g\|_{L^q(\mathbb{R}^3)}$. -/
theorem exists_stationary_oseen_grad_potential_bound {q : ℝ} (hq1 : 1 < q) (hq4 : q < 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam : ℝ), 0 < lam →
        ∀ (v g : 𝓢(Euclid3, ℂ)),
          (∀ ξ : Euclid3,
            𝓕 (g : Euclid3 → ℂ) ξ =
              stationaryOseenDisp3D lam ξ * 𝓕 (v : Euclid3 → ℂ) ξ) →
          ∀ j : Fin 3,
            lam ^ (1 / 4 : ℝ) *
                lpNorm
                  (fun x ↦ fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
                  (ENNReal.ofReal (4 * q / (4 - q))) volume ≤
              C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqr : 1 < q⁻¹ + (4 / 3 : ℝ)⁻¹ := by
    have : (4 : ℝ)⁻¹ < q⁻¹ := inv_strictAnti₀ hq0 hq4
    linarith
  obtain ⟨Cw, hCw_pos, hweak⟩ :=
    exists_weakYoung_conv_bound (r := 4 / 3) (q := q) (by norm_num) hq1 hqr
  let C1 : ℝ := (4 * Real.pi) ^ (-3 / 2 : ℝ) * max 32 (8 * Real.sqrt Real.pi)
  have hC1_pos : 0 < C1 := by
    have : (0 : ℝ) < max 32 (8 * Real.sqrt Real.pi) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    positivity
  let C : ℝ := C1 * (Cw * (2048 : ℝ) ^ (1 / (4 / 3 : ℝ)))
  have hC_pos : 0 < C := by positivity
  have hs_eq : (q⁻¹ + (4 / 3 : ℝ)⁻¹ - 1)⁻¹ = 4 * q / (4 - q) := by
    have h4q : 4 - q ≠ 0 := by linarith
    have hden : q⁻¹ + (4 / 3 : ℝ)⁻¹ - 1 = (4 - q) / (4 * q) := by
      field_simp [hq0.ne']; ring
    rw [hden, inv_div]
  have hs_pos : 0 < 4 * q / (4 - q) := div_pos (by positivity) (by linarith)
  refine ⟨C, hC_pos, fun lam hlam v g hrel j ↦ ?_⟩
  let vD : 𝓢(Euclid3, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invSmulCLE hlam) v
  let gD : 𝓢(Euclid3, ℂ) := ((lam ^ 2 : ℝ)⁻¹ : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invSmulCLE hlam) g
  have hrel1 : ∀ η : Euclid3,
      𝓕 (gD : Euclid3 → ℂ) η =
        stationaryOseenDisp3D 1 η * 𝓕 (vD : Euclid3 → ℂ) η := by
    intro η
    have hFg_smul : 𝓕 (gD : Euclid3 → ℂ) η =
        ((lam ^ 2 : ℝ)⁻¹ : ℂ) *
          𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invSmulCLE hlam) g :
            Euclid3 → ℂ) η := by
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [gD, smul_apply, smul_eq_mul]; ring
    rw [hFg_smul, dilate_schwartz_fourier hlam g η, dilate_schwartz_fourier hlam v η,
      hrel (lam • η), stationaryOseenDisp3D_smul η]
    have hlamC : ((lam ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hlam 2).ne'
    field_simp [hlamC]
  have hchain : ∀ y : Euclid3,
      fderiv ℝ (vD : Euclid3 → ℂ) y (EuclideanSpace.single j (1 : ℝ)) =
        ((lam⁻¹ : ℝ) : ℂ) *
          fderiv ℝ (v : Euclid3 → ℂ) (lam⁻¹ • y)
            (EuclideanSpace.single j (1 : ℝ)) := by
    intro y
    have hcomp : HasFDerivAt (fun z : Euclid3 ↦ (v : Euclid3 → ℂ) (invSmulCLE hlam z))
        ((fderiv ℝ (v : Euclid3 → ℂ) (invSmulCLE hlam y)).comp
          ((invSmulCLE hlam : Euclid3 →L[ℝ] Euclid3))) y :=
      (v.differentiableAt.hasFDerivAt).comp y (invSmulCLE hlam).toContinuousLinearMap.hasFDerivAt
    have heq : (vD : Euclid3 → ℂ) =
        fun z : Euclid3 ↦ (v : Euclid3 → ℂ) (invSmulCLE hlam z) := rfl
    rw [heq, hcomp.fderiv]
    have h1 : ((fderiv ℝ (v : Euclid3 → ℂ) (invSmulCLE hlam y)).comp
          ((invSmulCLE hlam : Euclid3 →L[ℝ] Euclid3))) (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (v : Euclid3 → ℂ) (lam⁻¹ • y)
          (lam⁻¹ • EuclideanSpace.single j (1 : ℝ)) := rfl
    rw [h1, map_smul, Complex.real_smul]
  let dv : 𝓢(Euclid3, ℂ) := LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) v
  let dvD : 𝓢(Euclid3, ℂ) := LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) vD
  have hdv_mem : MemLp (fun x : Euclid3 ↦
      fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
      (ENNReal.ofReal (4 * q / (4 - q))) volume := dv.memLp _ volume
  have hdvD_cont : Continuous (fun x : Euclid3 ↦
      fderiv ℝ (vD : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ))) := dvD.continuous
  have hbound1 :
      lpNorm (fun x ↦ fderiv ℝ (vD : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
        (ENNReal.ofReal (4 * q / (4 - q))) volume ≤
      C * lpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
    set s : ℝ := 4 * q / (4 - q)
    have hwy := hweak 2048 (by norm_num) oseenWakeKernel1 measurable_oseenWakeKernel1
      oseenWakeKernel1_nonneg (fun α hα ↦ by
        simpa only [neg_div] using weakL43_oseenWakeKernel1 hα) (gD : Euclid3 → ℂ)
      gD.continuous.aestronglyMeasurable
    rw [hs_eq] at hwy
    have hpt : ∀ x : Euclid3,
        ‖fderiv ℝ (vD : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ))‖ₑ ^ s ≤
          (ENNReal.ofReal C1) ^ s *
            (∫⁻ y : Euclid3,
              ENNReal.ofReal (oseenWakeKernel1 (x - y)) * ‖gD y‖ₑ) ^ s := by
      intro x
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]
      exact ENNReal.rpow_le_rpow (enorm_grad_le_conv_oseenWakeKernel1 hrel1 j x) hs_pos.le
    have hlint_le :
        (∫⁻ x : Euclid3,
            ‖fderiv ℝ (vD : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ))‖ₑ ^ s) ^
          (1 / s) ≤ ENNReal.ofReal C * (∫⁻ x : Euclid3, ‖gD x‖ₑ ^ q) ^ (1 / q) := by
      calc (∫⁻ x : Euclid3,
              ‖fderiv ℝ (vD : Euclid3 → ℂ) x
                (EuclideanSpace.single j (1 : ℝ))‖ₑ ^ s) ^ (1 / s)
          ≤ (∫⁻ x : Euclid3, (ENNReal.ofReal C1) ^ s *
              (∫⁻ y : Euclid3,
                ENNReal.ofReal (oseenWakeKernel1 (x - y)) * ‖gD y‖ₑ) ^ s) ^ (1 / s) :=
            ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
        _ = ENNReal.ofReal C1 *
              (∫⁻ x : Euclid3,
                (∫⁻ y : Euclid3,
                  ENNReal.ofReal (oseenWakeKernel1 (x - y)) * ‖gD y‖ₑ) ^ s) ^ (1 / s) := by
            rw [lintegral_const_mul _ ((measurable_conv_ennreal
              measurable_oseenWakeKernel1 gD.continuous.eNorm.measurable).pow_const s),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal C1 *
              (ENNReal.ofReal (Cw * (2048 : ℝ) ^ (1 / (4 / 3 : ℝ))) *
                (∫⁻ x : Euclid3, ‖gD x‖ₑ ^ q) ^ (1 / q)) :=
            mul_le_mul_right hwy _
        _ = ENNReal.ofReal C * (∫⁻ x : Euclid3, ‖gD x‖ₑ ^ q) ^ (1 / q) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC1_pos.le]
    have hmem_g : MemLp (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume :=
      gD.memLp (ENNReal.ofReal q) volume
    have heLp_le :
        eLpNorm (fun x ↦ fderiv ℝ (vD : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
          (ENNReal.ofReal s) volume ≤
        ENNReal.ofReal C * eLpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hs_pos]) ENNReal.ofReal_ne_top
          hdvD_cont.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top
          gD.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hs_pos.le, ENNReal.toReal_ofReal hq0.le]
      exact hlint_le
    have hfin : ENNReal.ofReal C * eLpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_g.eLpNorm_lt_top
    have htr := ENNReal.toReal_mono hfin.ne heLp_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htr
    exact htr
  have hdv_scale :
      lpNorm (fun y ↦ fderiv ℝ (vD : Euclid3 → ℂ) y (EuclideanSpace.single j (1 : ℝ)))
        (ENNReal.ofReal (4 * q / (4 - q))) volume =
      lam⁻¹ * (lam ^ (3 / (4 * q / (4 - q))) *
        lpNorm (fun x ↦ fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
          (ENNReal.ofReal (4 * q / (4 - q))) volume) := by
    have hfun : (fun y : Euclid3 ↦
          fderiv ℝ (vD : Euclid3 → ℂ) y (EuclideanSpace.single j (1 : ℝ))) =
        ((lam⁻¹ : ℝ) : ℂ) • (fun y : Euclid3 ↦
          fderiv ℝ (v : Euclid3 → ℂ) (lam⁻¹ • y) (EuclideanSpace.single j (1 : ℝ))) :=
      funext hchain
    have hsmul :
        lpNorm (fun y ↦ fderiv ℝ (vD : Euclid3 → ℂ) y (EuclideanSpace.single j (1 : ℝ)))
          (ENNReal.ofReal (4 * q / (4 - q))) volume =
        lam⁻¹ * lpNorm (fun y : Euclid3 ↦
          fderiv ℝ (v : Euclid3 → ℂ) (lam⁻¹ • y) (EuclideanSpace.single j (1 : ℝ)))
          (ENNReal.ofReal (4 * q / (4 - q))) volume := by
      unfold lpNorm
      rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul]
      congr 1
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [hsmul, lpNorm_comp_inv_smul_memLp hs_pos hlam hdv_mem]
  have hg_scale : lpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume =
      (lam ^ 2)⁻¹ *
        (lam ^ (3 / q) * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume) := by
    have hsmul : lpNorm (gD : Euclid3 → ℂ) (ENNReal.ofReal q) volume =
        (lam ^ 2)⁻¹ *
          lpNorm (fun y : Euclid3 ↦ g (lam⁻¹ • y)) (ENNReal.ofReal q) volume := by
      unfold lpNorm
      have h1 : (gD : Euclid3 → ℂ) =
          ((lam ^ 2 : ℝ)⁻¹ : ℂ) • (fun y : Euclid3 ↦ g (lam⁻¹ • y)) :=
        funext fun y ↦ by
          simp only [gD, smul_apply, Pi.smul_apply,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
            invSmulCLE_apply]
      rw [h1, eLpNorm_const_smul, ENNReal.toReal_mul]
      congr 1
      rw [← ofReal_norm, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [hsmul, lpNorm_comp_inv_smul_memLp hq0 hlam (g.memLp _ volume)]
  rw [hdv_scale, hg_scale] at hbound1
  have hmul_pos : 0 < lam ^ (2 - 3 / q) := Real.rpow_pos_of_pos hlam _
  have hfinal := mul_le_mul_of_nonneg_left hbound1 hmul_pos.le
  have hlhs : lam ^ (2 - 3 / q) * (lam⁻¹ * (lam ^ (3 / (4 * q / (4 - q))) *
      lpNorm (fun x ↦ fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
        (ENNReal.ofReal (4 * q / (4 - q))) volume)) =
      lam ^ (1 / 4 : ℝ) *
        lpNorm (fun x ↦ fderiv ℝ (v : Euclid3 → ℂ) x (EuclideanSpace.single j (1 : ℝ)))
          (ENNReal.ofReal (4 * q / (4 - q))) volume := by
    have hinv : lam⁻¹ = lam ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    rw [hinv, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 2
    field_simp [hq0.ne']; ring
  have hrhs : lam ^ (2 - 3 / q) *
      (C * ((lam ^ 2)⁻¹ * (lam ^ (3 / q) *
        lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume))) =
      C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by
    have hpow2 : (lam ^ 2)⁻¹ = lam ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
        Real.rpow_natCast]
    rw [hpow2]
    have hcancel : lam ^ (2 - 3 / q) * lam ^ (-2 : ℝ) * lam ^ (3 / q) = 1 := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
      have : 2 - 3 / q + (-2 : ℝ) + 3 / q = 0 := by ring
      rw [this, Real.rpow_zero]
    calc lam ^ (2 - 3 / q) *
          (C * (lam ^ (-2 : ℝ) * (lam ^ (3 / q) *
            lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume)))
        = (lam ^ (2 - 3 / q) * lam ^ (-2 : ℝ) * lam ^ (3 / q)) *
            (C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume) := by ring
      _ = C * lpNorm (g : Euclid3 → ℂ) (ENNReal.ofReal q) volume := by rw [hcancel, one_mul]
  linarith

end StationaryOseenPotentialBounds

end TauCeti.PDE
