module

public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import PaperLib.Analysis.Gabor.GaussianWindow

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Phase Retrieval for Bandlimited Signals via Gaussian Convolution and Wavelets

Uniqueness theorems for phase and sign retrieval of bandlimited (`PW²_B`) signals on `ℝ`:

1. The Gaussian-weighted Laplace extension `Gabor.gaussianLaplaceExt`, its holomorphy on `ℂ`,
   its exact identity with modulated Gaussian convolutions `φ ⋆ M_{-w} f`, and uniqueness from
   vanishing on a real-step arithmetic progression `ζ₀ + n P` (`P ≠ 0`) via Stone–Weierstrass
   and Fourier completeness on `[-B, B]`.
2. Wellershoff's two-bin Gaussian phase retrieval theorem on `(4B)⁻¹ ℤ` (`L²`, `↔`, a.e., and
   continuous pointwise forms) via twice-Nyquist sampling uniqueness and Schwarz reflection across
   two distinct vertical lines, together with its positive-scale dilated-window corollary.
3. Alaifari–Bartolucci–Wellershoff sign-retrieval theorems for real-valued bandlimited signals from
   sampled continuous wavelet transform magnitudes at scales `a_k → 0` and from discrete wavelet
   systems `D_{a^{-n}} T_{b m} ψ` (`a > 1`, `b > 0`), proved for arbitrary `ψ ∈ L¹(ℝ)`.
4. Non-vacuity and sharpness witnesses, including a counterexample for every single bin `w ∈ ℝ`.

## Main declarations

- Gaussian–Laplace extension (`Gabor`): `gaussianLaplaceExt`, `gaussianLaplaceExt_def`,
  `gaussianLaplaceExt_apply`, `gaussianLaplaceExt_zero`, `gaussianLaplaceExt_add`,
  `gaussianLaplaceExt_smul`, `gaussianLaplaceExt_sub`, `differentiable_gaussianLaplaceExt`,
  `mul_exp_conv_gaussianWindow_modulateFun_eq_gaussianLaplaceExt`,
  `continuous_mul_exp_conv_gaussianWindow_modulateFun`,
  `isPaleyWiener_mul_exp_conv_gaussianWindow_modulateFun`,
  `eq_zero_of_gaussianLaplaceExt_eq_zero_arithProg`.
- Two-bin Gaussian phase retrieval (`Gabor`): `lpPhaseEquiv_of_gaussianLaplaceExt_norm_eq`,
  `lpPhaseEquiv_of_gaussian_two_bin_samples`, `lpPhaseEquiv_iff_gaussian_two_bin_samples`,
  `ae_phaseEquiv_of_gaussian_two_bin_samples`, `phaseEquiv_of_gaussian_two_bin_samples`,
  `lpPhaseEquiv_of_scaled_gaussian_two_bin_samples`,
  `lpPhaseEquiv_iff_scaled_gaussian_two_bin_samples`.
- Real-valued bandlimited wavelet sign retrieval (`Gabor`):
  `waveletTransform_eq_fourier_integral_of_isPaleyWiener`,
  `continuous_waveletTransform_of_isPaleyWiener`,
  `isPaleyWiener_waveletTransform_of_isPaleyWiener`,
  `real_paleyWiener_sign_iff_wavelet_samples`, `real_bandlimited_sign_iff_wavelet_system`.
- Witnesses (`Gabor`): `exists_not_lpPhaseEquiv_same_gaussian_bin`,
  `exists_nonzero_lpPhaseEquiv_gaussian_two_bin`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Convolution

namespace Gabor

/-! ### Private analytic and Fourier helpers -/

private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_two_pi_I_real (a b : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
      ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrableOn_fourier_Icc (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) (Icc (-B) B) volume := by
  have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).restrict (Icc (-B) B)).integrable one_le_two

private lemma norm_exp_two_pi_mul_le {B ξ : ℝ} (hξ : ξ ∈ Icc (-B) B) (ζ : ℂ) :
    ‖Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ)‖ ≤ Real.exp (2 * Real.pi * B * |ζ.re|) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  have habs : |ξ| ≤ B := abs_le.mpr hξ
  rw [show (2 * (Real.pi : ℂ) * (ξ : ℂ) * ζ).re = 2 * Real.pi * ξ * ζ.re by simp [Complex.mul_re]]
  calc 2 * Real.pi * ξ * ζ.re ≤ |2 * Real.pi * ξ * ζ.re| := le_abs_self _
    _ = 2 * Real.pi * |ξ| * |ζ.re| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    _ ≤ 2 * Real.pi * B * |ζ.re| := by gcongr

private lemma norm_gaussian_fourier_mul_exp_le {B ξ : ℝ} (hξ : ξ ∈ Icc (-B) B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (ζ : ℂ) :
    ‖((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ)‖ ≤
      Real.exp (2 * Real.pi * B * |ζ.re|) * ‖Lp.fourierTransformₗᵢ ℝ ℂ f ξ‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hgauss : Real.exp (-(Real.pi * ξ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg ξ)))
  have hexp := norm_exp_two_pi_mul_le hξ ζ
  calc Real.exp (-(Real.pi * ξ ^ 2)) * ‖Lp.fourierTransformₗᵢ ℝ ℂ f ξ‖ *
        ‖Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ)‖
      ≤ 1 * ‖Lp.fourierTransformₗᵢ ℝ ℂ f ξ‖ * Real.exp (2 * Real.pi * B * |ζ.re|) := by gcongr
    _ = Real.exp (2 * Real.pi * B * |ζ.re|) * ‖Lp.fourierTransformₗᵢ ℝ ℂ f ξ‖ := by ring

private lemma integrableOn_gaussian_fourier_mul_exp (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (ζ : ℂ) :
    Integrable (fun ξ : ℝ ↦
      ((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ))
      (volume.restrict (Icc (-B) B)) := by
  have hf := integrableOn_fourier_Icc B f
  refine (hf.norm.const_mul (Real.exp (2 * Real.pi * B * |ζ.re|))).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  exact norm_gaussian_fourier_mul_exp_le hξ f ζ

private def fourierInvLp {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hφ.toLp φ)

private lemma coeFn_fourierTransform_fourierInvLp {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (fourierInvLp hφ) : ℝ → ℂ) =ᵐ[volume] φ := by
  dsimp only [fourierInvLp]; rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]; exact hφ.coeFn_toLp

private lemma paleyWiener_of_fourier_mul_Icc {B : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.IsPaleyWiener B f) {m : ℝ → ℂ} (hm_meas : AEStronglyMeasurable m volume)
    {C : ℝ} (hm_bd : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ C) :
    Continuous (fun x : ℝ ↦ ∫ ξ in Icc (-B) B,
      m ξ * (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) ∧
    MeasureTheory.IsPaleyWiener B (fun x : ℝ ↦ ∫ ξ in Icc (-B) B,
      m ξ * (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) := by
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  have hmem : MemLp (fun ξ : ℝ ↦ m ξ * fHat ξ) 2 volume :=
    ((Lp.memLp fHat).norm.const_mul C).mono' (hm_meas.mul (Lp.memLp fHat).aestronglyMeasurable)
      (hm_bd.mono fun ξ hξ ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
  let u := fourierInvLp hmem
  have huF := coeFn_fourierTransform_fourierInvLp hmem
  have hu : Lp.IsPaleyWiener B u := Lp.isPaleyWiener_iff.mpr <| by
    filter_upwards [huF, Lp.isPaleyWiener_iff.mp hf] with ξ h1 h2 hlt; rw [h1, h2 hlt, mul_zero]
  have heq : (fun x : ℝ ↦ ∫ ξ in Icc (-B) B,
      m ξ * fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =
      fun x : ℝ ↦ Lp.paleyWienerExt B u (x : ℂ) := by
    funext x; rw [Lp.paleyWienerExt_apply]
    refine integral_congr_ae ?_; filter_upwards [huF.restrict] with ξ hξ; rw [hξ]
  rw [heq]
  exact ⟨(Lp.differentiable_paleyWienerExt B u).continuous.comp Complex.continuous_ofReal,
    hu.isPaleyWiener_coeFn.of_ae_eq hu.coeFn_ae_eq_paleyWienerExt⟩

private def schwarzReflect (w : ℝ) (H : ℂ → ℂ) (ζ : ℂ) : ℂ := star (H (2 * (w : ℂ) - star ζ))

private lemma differentiable_schwarzReflect {w : ℝ} {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    Differentiable ℂ (schwarzReflect w H) := by
  intro ζ
  set z : ℂ := 2 * (w : ℂ) - star ζ
  have hcont : Continuous (fun t : ℂ ↦ -star t) := continuous_star.neg
  have hg_tend : Tendsto (fun t : ℂ ↦ -star t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ neg_ne_zero.mpr (star_ne_zero.mpr ht)⟩
  have hcomp : Tendsto (fun t : ℂ ↦ -star ((-star t)⁻¹ • (H (z + (-star t)) - H z)))
      (𝓝[≠] 0) (𝓝 (-star (deriv H z))) :=
    (hcont.tendsto (deriv H z)).comp
      ((hasDerivAt_iff_tendsto_slope_zero.mp (hH z).hasDerivAt).comp hg_tend)
  refine (hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr'
    (eventually_nhdsWithin_of_forall fun t _ ↦ ?_))).differentiableAt
  rw [show z + -star t = 2 * (w : ℂ) - star (ζ + t) by simp only [z, star_add]; ring]
  simp only [smul_eq_mul, schwarzReflect, z, star_mul', star_inv₀, star_neg, star_star, star_sub,
    inv_neg, neg_mul, neg_neg]

private lemma eq_zero_of_differentiable_of_line {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (a b : ℂ) (hb : b ≠ 0) (h0 : ∀ x : ℝ, H (a + b * (x : ℂ)) = 0) : H = 0 := by
  have hA : AnalyticOnNhd ℂ H univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hH
  have hfreq : ∃ᶠ ζ in 𝓝[≠] a, H ζ = 0 := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set t : ℝ := r / (2 * ‖b‖)
    have ht_pos : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hb))
    refine ⟨a + b * (t : ℂ), hball ⟨?_, ?_⟩, h0 t⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
      have heq : ‖b‖ * (r / (2 * ‖b‖)) = r / 2 := by field_simp [hnb]
      dsimp only [t]; linarith
    · exact fun heq ↦ mul_ne_zero hb (Complex.ofReal_ne_zero.mpr ht_pos.ne') (by simpa using heq)
  exact hA.eq_of_frequently_eq (analyticOnNhd_const (v := (0 : ℂ))) hfreq

private lemma countable_zeros_of_differentiable_ne_zero {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hne : H ≠ 0) : ({ζ : ℂ | H ζ = 0}).Countable := by
  have hA : AnalyticOnNhd ℂ H univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hH
  have hisol : ∀ z ∈ {ζ : ℂ | H ζ = 0}, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, H w = 0 → w = z := by
    intro z _
    rcases (hA z trivial).eventually_eq_zero_or_eventually_ne_zero with hzero | hne_loc
    · exact False.elim (hne (funext fun w ↦
        hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero
          (mem_univ w)))
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_loc
      obtain ⟨r, hr, hball⟩ := hne_loc
      refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun w hw hHw ↦ ?_⟩
      by_contra hne_wz; exact hball (Metric.mem_ball.mp hw) hne_wz hHw
  rw [show ({ζ : ℂ | H ζ = 0}) = ⋃ k : ℕ, ({ζ : ℂ | H ζ = 0} ∩ Metric.closedBall 0 k) by
    ext ζ; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right]
    exact ⟨fun h ↦ ⟨Nat.ceil ‖ζ‖, h, Nat.le_ceil ‖ζ‖⟩, fun ⟨_, h, _⟩ ↦ h⟩]
  refine Set.countable_iUnion fun k ↦ ?_
  have hK_comp : IsCompact ({ζ : ℂ | H ζ = 0} ∩ Metric.closedBall 0 k) :=
    (isCompact_closedBall (0 : ℂ) k).inter_left (isClosed_eq hH.continuous continuous_const)
  choose U hU_open hzU hU_uniq using hisol
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun z : {ζ : ℂ | H ζ = 0} ↦ U z.1 z.2)
    (fun z ↦ hU_open z.1 z.2) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz.1⟩, hzU z hz.1⟩)
  exact ((t.finite_toSet.image Subtype.val).subset fun w hw ↦ by
    obtain ⟨z, hz_mem, hwU⟩ := mem_iUnion₂.mp (ht hw)
    exact ⟨z, hz_mem, (hU_uniq z.1 z.2 w hwU hw.1).symm⟩).countable

private lemma conv_gaussian_modulate_smul (c : ℂ) (w x : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        modulateFun (-w) ((c • g : Lp ℂ 2 volume) : ℝ → ℂ)) x =
      c * (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        modulateFun (-w) (g : ℝ → ℂ)) x := by
  simp only [MeasureTheory.convolution_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hqmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
  filter_upwards [hqmp.ae (Lp.coeFn_smul c g)] with t ht
  simp only [modulateFun_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢; rw [ht]; ring

/-! ### 1. Gaussian–Laplace Entire Extension and Arithmetic-Progression Uniqueness -/

/-- Gaussian-weighted Laplace extension of `f ∈ L²(ℝ, ℂ)` truncated to bandwidth `B`:
`ζ ↦ ∫ ξ in [-B, B], exp (-π ξ²) * (𝓕 f)(ξ) * exp (2π ξ ζ)`. -/
def gaussianLaplaceExt (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (ζ : ℂ) : ℂ :=
  ∫ ξ in Icc (-B) B,
    ((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) *
      (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ)

theorem gaussianLaplaceExt_def (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaussianLaplaceExt B f = fun ζ : ℂ ↦ ∫ ξ in Icc (-B) B,
      ((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ) := by rfl

theorem gaussianLaplaceExt_apply (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (ζ : ℂ) :
    gaussianLaplaceExt B f ζ = ∫ ξ in Icc (-B) B,
      ((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ) := by rfl

theorem gaussianLaplaceExt_zero (B : ℝ) (ζ : ℂ) :
    gaussianLaplaceExt B (0 : Lp ℂ 2 (volume : Measure ℝ)) ζ = 0 := by
  rw [gaussianLaplaceExt_apply, map_zero]
  refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
  filter_upwards [(Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).restrict] with ξ hξ
  rw [hξ, Pi.zero_apply, mul_zero, zero_mul]

theorem gaussianLaplaceExt_add (B : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) (ζ : ℂ) :
    gaussianLaplaceExt B (f + g) ζ =
      gaussianLaplaceExt B f ζ + gaussianLaplaceExt B g ζ := by
  rw [gaussianLaplaceExt_apply, gaussianLaplaceExt_apply, gaussianLaplaceExt_apply,
    ← integral_add (integrableOn_gaussian_fourier_mul_exp B f ζ)
      (integrableOn_gaussian_fourier_mul_exp B g ζ), map_add]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ f)
    (Lp.fourierTransformₗᵢ ℝ ℂ g)).restrict] with ξ hξ
  rw [hξ, Pi.add_apply]; ring

theorem gaussianLaplaceExt_smul (B : ℝ) (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) (ζ : ℂ) :
    gaussianLaplaceExt B (c • f) ζ = c * gaussianLaplaceExt B f ζ := by
  rw [gaussianLaplaceExt_apply, gaussianLaplaceExt_apply, ← integral_const_mul, map_smul]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ f)).restrict] with ξ hξ
  rw [hξ, Pi.smul_apply, smul_eq_mul]; ring

theorem gaussianLaplaceExt_sub (B : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) (ζ : ℂ) :
    gaussianLaplaceExt B (f - g) ζ =
      gaussianLaplaceExt B f ζ - gaussianLaplaceExt B g ζ := by
  rw [sub_eq_add_neg, gaussianLaplaceExt_add, ← neg_one_smul ℂ g, gaussianLaplaceExt_smul]; ring

/-- For every `B : ℝ` and `f ∈ L²(ℝ, ℂ)`, `Gabor.gaussianLaplaceExt B f` is entire on `ℂ`. -/
theorem differentiable_gaussianLaplaceExt (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Differentiable ℂ (gaussianLaplaceExt B f) := by
  by_cases hB : 0 ≤ B
  · intro ζ₀
    set μ : Measure ℝ := volume.restrict (Icc (-B) B)
    set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ)
    set g : ℝ → ℂ := fun ξ ↦ ((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) * fHat ξ
    set F : ℂ → ℝ → ℂ := fun ζ ξ ↦ g ξ * Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ)
    set F' : ℂ → ℝ → ℂ := fun ζ ξ ↦
      g ξ * (Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ) * (2 * Real.pi * (ξ : ℂ)))
    have hfHat_int : Integrable fHat μ := integrableOn_fourier_Icc B f
    let C : ℝ := 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖ζ₀‖ + 1))
    have h_bound : ∀ᵐ ξ ∂μ, ∀ ζ ∈ Metric.ball ζ₀ 1, ‖F' ζ ξ‖ ≤ C * ‖fHat ξ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ ζ hζ
      have hξ_le : |ξ| ≤ B := abs_le.mpr hξ
      have hre : |ζ.re| ≤ ‖ζ₀‖ + 1 := by
        have hd : dist ζ ζ₀ < 1 := Metric.mem_ball.mp hζ
        calc |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
          _ ≤ dist ζ ζ₀ + ‖ζ₀‖ := by simpa [dist_zero_right] using dist_triangle ζ ζ₀ 0
          _ ≤ ‖ζ₀‖ + 1 := by linarith
      have hexp : ‖Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ)‖ ≤
          Real.exp (2 * Real.pi * B * (‖ζ₀‖ + 1)) :=
        (norm_exp_two_pi_mul_le hξ ζ).trans (Real.exp_le_exp.mpr (by gcongr))
      have hgauss : Real.exp (-(Real.pi * ξ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg ξ)))
      have hcoeff : ‖2 * (Real.pi : ℂ) * (ξ : ℂ)‖ ≤ 2 * Real.pi * B := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]; gcongr
      dsimp only [F', g, C]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-(Real.pi * ξ ^ 2)) * ‖fHat ξ‖ *
              (‖Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ)‖ * ‖2 * (Real.pi : ℂ) * (ξ : ℂ)‖)
          ≤ 1 * ‖fHat ξ‖ * (Real.exp (2 * Real.pi * B * (‖ζ₀‖ + 1)) * (2 * Real.pi * B)) := by
            gcongr
        _ = 2 * Real.pi * B * Real.exp (2 * Real.pi * B * (‖ζ₀‖ + 1)) * ‖fHat ξ‖ := by ring
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ zero_lt_one)
      (.of_forall fun ζ ↦ (integrableOn_gaussian_fourier_mul_exp B f ζ).aestronglyMeasurable)
      (integrableOn_gaussian_fourier_mul_exp B f ζ₀)
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul hfHat_int.aestronglyMeasurable).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      h_bound (hfHat_int.norm.const_mul C) (.of_forall fun ξ ζ _ ↦
        ((by simpa [mul_assoc, mul_comm, mul_left_comm] using
          (hasDerivAt_id ζ).const_mul (2 * (Real.pi : ℂ) * (ξ : ℂ)) :
          HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * (ξ : ℂ) * w) (2 * Real.pi * (ξ : ℂ)) ζ).cexp
          ).const_mul (g ξ))).2).differentiableAt
  · rw [show gaussianLaplaceExt B f = 0 from funext fun _ ↦ by
      simp [gaussianLaplaceExt_apply, Icc_eq_empty (show ¬ -B ≤ B by linarith)]]
    exact differentiable_const 0

private lemma mul_exp_conv_gaussianWindow_modulateFun_eq_integral {B : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (w x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * w * x) *
        (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w) (f : ℝ → ℂ)) x =
      ∫ ξ in Icc (-B) B,
        gaussianWindow (ξ - w) * (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  have hmod_ae : modulateFun (-w) (f : ℝ → ℂ) =ᵐ[volume] (modulateLp (-w) f : ℝ → ℂ) :=
    (coeFn_modulateLp (-w) f).symm
  have hmod_mem : MemLp (modulateFun (-w) (f : ℝ → ℂ)) 2 volume :=
    (Lp.memLp (modulateLp (-w) f)).ae_eq hmod_ae.symm
  rw [conv_comm, conv_eq_fourier_integral hmod_mem integrable_gaussianWindow
      memLp_two_gaussianWindow x,
    show hmod_mem.toLp _ = modulateLp (-w) f from Lp.ext (hmod_mem.coeFn_toLp.trans hmod_ae),
    fourierTransform_modulateLp (-w) f, ← integral_const_mul,
    show ∫ η : ℝ, Complex.exp (2 * Real.pi * Complex.I * w * x) *
        ((translateLp (-w) (Lp.fourierTransformₗᵢ ℝ ℂ f) η) * 𝓕 gaussianWindow η *
          Complex.exp (2 * Real.pi * Complex.I * x * η)) =
      ∫ η : ℝ, Complex.exp (2 * Real.pi * Complex.I * w * x) *
        ((Lp.fourierTransformₗᵢ ℝ ℂ f (η + w)) * gaussianWindow η *
          Complex.exp (2 * Real.pi * Complex.I * x * η)) from
      integral_congr_ae <| (coeFn_translateLp (-w) (Lp.fourierTransformₗᵢ ℝ ℂ f)).mono fun η hη ↦ by
        dsimp only; rw [hη, translateFun_apply, sub_neg_eq_add, fourier_gaussianWindow],
    ← integral_sub_right_eq_self _ w, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae <| (Lp.isPaleyWiener_iff.mp hf).mono fun ξ hξ ↦ ?_
  dsimp only; by_cases hmem : ξ ∈ Icc (-B) B
  · rw [Set.indicator_of_mem hmem, sub_add_cancel]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (w : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((ξ - w : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = gaussianWindow (ξ - w) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ *
          (Complex.exp (2 * Real.pi * Complex.I * (w : ℂ) * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((ξ - w : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hexp]
  · rw [Set.indicator_of_notMem hmem, sub_add_cancel]
    have hlt : B < |ξ| := by
      by_cases hB : 0 ≤ B
      · rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
      · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)
    rw [hξ hlt, zero_mul, zero_mul, mul_zero]

/-- Exact relation between modulated Gaussian convolution and `gaussianLaplaceExt`:
for `f ∈ PW²_B` and all `w, x ∈ ℝ`,
`exp (2π i w x) * (φ ⋆ M_{-w} f) x = 2^{1/4} * exp (-π w²) * gaussianLaplaceExt B f (w + i x)`. -/
theorem mul_exp_conv_gaussianWindow_modulateFun_eq_gaussianLaplaceExt {B : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (w x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * w * x) *
        (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w) (f : ℝ → ℂ)) x =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Real.exp (-(Real.pi * w ^ 2)) : ℝ) : ℂ) *
        gaussianLaplaceExt B f ((w : ℂ) + Complex.I * (x : ℂ)) := by
  rw [mul_exp_conv_gaussianWindow_modulateFun_eq_integral hf w x,
    gaussianLaplaceExt_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [gaussianWindow_apply]
  have hgauss : Complex.exp (-(Real.pi * (ξ - w) ^ 2 : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      ((Real.exp (-(Real.pi * w ^ 2)) : ℝ) : ℂ) * ((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * (ξ : ℂ) * ((w : ℂ) + Complex.I * (x : ℂ))) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  calc _ = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ *
          (Complex.exp (-(Real.pi * (ξ - w) ^ 2 : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) := by ring
    _ = _ := by rw [hgauss]; ring

/-- For `f ∈ PW²_B` and `w : ℝ`, the phase-adjusted Gaussian convolution
`x ↦ exp (2π i w x) * (φ ⋆ M_{-w} f) x` is continuous on `ℝ`. -/
theorem continuous_mul_exp_conv_gaussianWindow_modulateFun {B : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (w : ℝ) :
    Continuous fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * w * x) *
        (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w) (f : ℝ → ℂ)) x := by
  rw [show (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * w * x) *
        (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w) (f : ℝ → ℂ)) x) =
      fun x : ℝ ↦ (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Real.exp (-(Real.pi * w ^ 2)) : ℝ) : ℂ) *
        gaussianLaplaceExt B f ((w : ℂ) + Complex.I * (x : ℂ)) from
      funext (mul_exp_conv_gaussianWindow_modulateFun_eq_gaussianLaplaceExt hf w)]
  exact continuous_const.mul ((differentiable_gaussianLaplaceExt B f).continuous.comp (by fun_prop))

/-- For `f ∈ PW²_B` and `w : ℝ`, the phase-adjusted Gaussian convolution
`x ↦ exp (2π i w x) * (φ ⋆ M_{-w} f) x` belongs to `MeasureTheory.IsPaleyWiener B`. -/
theorem isPaleyWiener_mul_exp_conv_gaussianWindow_modulateFun {B : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (w : ℝ) :
    MeasureTheory.IsPaleyWiener B fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * w * x) *
        (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w) (f : ℝ → ℂ)) x := by
  rw [show (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * w * x) *
        (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w) (f : ℝ → ℂ)) x) =
      fun x : ℝ ↦ ∫ ξ in Icc (-B) B,
        gaussianWindow (ξ - w) * (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) from
      funext (mul_exp_conv_gaussianWindow_modulateFun_eq_integral hf w)]
  refine (paleyWiener_of_fourier_mul_Icc hf (m := fun ξ ↦ gaussianWindow (ξ - w))
    (continuous_gaussianWindow.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (C := (2 : ℝ) ^ (1 / 4 : ℝ)) (.of_forall fun ξ ↦ ?_)).2
  rw [gaussianWindow_apply, norm_mul, Complex.norm_real, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg _))))

/-- **Real-arithmetic-progression uniqueness**: if `h ∈ PW²_B` (`0 < B`) and
`gaussianLaplaceExt B h (ζ₀ + n * P) = 0` for some `ζ₀ ∈ ℂ`, `P ∈ ℝ \ {0}`, and all `n : ℕ`, then
`h = 0`. -/
theorem eq_zero_of_gaussianLaplaceExt_eq_zero_arithProg {B : ℝ} (hB : 0 < B)
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : Lp.IsPaleyWiener B h)
    (ζ₀ : ℂ) {P : ℝ} (hP : P ≠ 0)
    (h0 : ∀ n : ℕ, gaussianLaplaceExt B h (ζ₀ + (n : ℂ) * (P : ℂ)) = 0) : h = 0 := by
  set K : Set ℝ := Icc (-B) B
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ h
  set μ : ℝ → ℂ := fun ξ ↦
    ((Real.exp (-(Real.pi * ξ ^ 2)) : ℝ) : ℂ) * fHat ξ *
      Complex.exp (2 * Real.pi * (ξ : ℂ) * ζ₀)
  have hμ_int : Integrable μ (volume.restrict K) := integrableOn_gaussian_fourier_mul_exp B h ζ₀
  let ext0 : C(K, ℝ) → ℝ → ℂ := fun φ ξ ↦ if hξ : ξ ∈ K then (φ ⟨ξ, hξ⟩ : ℂ) else 0
  have hext_int : ∀ φ : C(K, ℝ), Integrable (fun ξ ↦ μ ξ * ext0 φ ξ) (volume.restrict K) := by
    intro φ
    have hcontOn : ContinuousOn (ext0 φ) K := by
      rw [continuousOn_iff_continuous_domRestrict,
        show K.domRestrict (ext0 φ) = fun x : K ↦ (φ x : ℂ) from funext fun x ↦ by simp [ext0]]
      exact Complex.continuous_ofReal.comp φ.continuous
    refine (hμ_int.norm.const_mul ‖φ‖).mono'
      (hμ_int.aestronglyMeasurable.mul (hcontOn.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [norm_mul, mul_comm ‖φ‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [ext0, hξ, ↓reduceDIte, Complex.norm_real]
    exact ContinuousMap.norm_coe_le_norm φ ⟨ξ, hξ⟩
  let L : C(K, ℝ) → ℂ := fun φ ↦ ∫ ξ in K, μ ξ * ext0 φ ξ
  have hL_add : ∀ φ ψ : C(K, ℝ), L (φ + ψ) = L φ + L ψ := fun φ ψ ↦ by
    dsimp only [L]; rw [← integral_add (hext_int φ) (hext_int ψ)]
    exact setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ by
      simp only [ext0, hξ, ↓reduceDIte, ContinuousMap.add_apply, Complex.ofReal_add]; ring
  have hL_smul : ∀ (r : ℝ) (φ : C(K, ℝ)), L (r • φ) = (r : ℂ) * L φ := fun r φ ↦ by
    dsimp only [L]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ by
      simp only [ext0, hξ, ↓reduceDIte, ContinuousMap.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]; ring
  have hL_cont : Continuous L := by
    let Llin : C(K, ℝ) →ₗ[ℝ] ℂ :=
      { toFun := L, map_add' := hL_add,
        map_smul' := fun r φ ↦ by simpa [Complex.real_smul] using hL_smul r φ }
    refine (Llin.mkContinuous (∫ ξ in K, ‖μ ξ‖) fun φ ↦ ?_).continuous
    change ‖∫ ξ in K, μ ξ * ext0 φ ξ‖ ≤ (∫ ξ in K, ‖μ ξ‖) * ‖φ‖
    rw [← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hext_int φ).norm
      (hμ_int.norm.mul_const ‖φ‖) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by
      simpa [ext0, hξ] using ContinuousMap.norm_coe_le_norm φ ⟨ξ, hξ⟩) (norm_nonneg _)
  let t : C(K, ℝ) := ⟨fun x : K ↦ Real.exp (2 * Real.pi * P * x.1), by fun_prop⟩
  have hL_pow : ∀ n : ℕ, L (t ^ n) = 0 := fun n ↦ by
    rw [← h0 n, gaussianLaplaceExt_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
    simp only [ext0, hξ, ↓reduceDIte, ContinuousMap.pow_apply, t, ContinuousMap.coe_mk, μ,
      Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  let A : Subalgebra ℝ C(K, ℝ) := (Polynomial.aeval t).range
  have hL_A : ∀ φ ∈ A, L φ = 0 := by
    rintro _ ⟨p, rfl⟩; change L (Polynomial.aeval t p) = 0
    refine Polynomial.induction_on' p (fun p q hp hq ↦ by rw [map_add, hL_add, hp, hq, add_zero])
      fun n a ↦ by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          hL_smul, hL_pow, mul_zero]
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨t, ⟨t, ⟨Polynomial.X, Polynomial.aeval_X t⟩, rfl⟩, fun heq ↦ hxy <| Subtype.ext <|
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hP)
        (Real.exp_injective heq)⟩
  have hL_all : ∀ φ : C(K, ℝ), L φ = 0 := fun φ ↦
    closure_minimal (fun ψ hψ ↦ hL_A ψ hψ) (isClosed_eq hL_cont continuous_const)
      (by simp [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep] :
        φ ∈ (A.topologicalClosure : Set C(K, ℝ)))
  have hnegB : -B < B := by linarith
  have hcoeff : ∀ n : ℤ, fourierCoeffOn hnegB μ n = 0 := fun n ↦ by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hnegB.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    let φc : C(K, ℝ) := ⟨fun x : K ↦ Real.cos (2 * Real.pi * (-n : ℝ) * x.1 / (2 * B)), by fun_prop⟩
    let φs : C(K, ℝ) := ⟨fun x : K ↦ Real.sin (2 * Real.pi * (-n : ℝ) * x.1 / (2 * B)), by fun_prop⟩
    have hint_eq : ∫ ξ in K, fourier (-n) (ξ : AddCircle (B - -B)) • μ ξ =
        L φc + Complex.I * L φs := by
      dsimp only [L]
      rw [← integral_const_mul, ← integral_add (hext_int φc) ((hext_int φs).const_mul Complex.I)]
      refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
      simp only [smul_eq_mul, fourier_coe_apply, show B - (-B) = 2 * B by ring, ext0, hξ,
        ↓reduceDIte, φc, φs, ContinuousMap.coe_mk]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ↑(-n : ℤ) * (ξ : ℂ) / ↑(2 * B) =
            (((2 * Real.pi * (-n : ℝ) * ξ / (2 * B) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [hint_eq, hL_all φc, hL_all φs, mul_zero, add_zero, smul_zero]
  have hμ_zero_Icc : μ =ᵐ[volume.restrict K] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero hnegB
      (IntegrableOn.mono_set hμ_int Ioc_subset_Icc_self) hcoeff
  have hfHat_zero_Icc : ∀ᵐ ξ ∂volume, ξ ∈ K → fHat ξ = 0 := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hμ_zero_Icc] with ξ hξ
    simp only [Pi.zero_apply, μ] at hξ
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hξ).resolve_right (Complex.exp_ne_zero _))).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective; rw [map_zero]; refine Lp.ext ?_
  filter_upwards [hfHat_zero_Icc, Lp.isPaleyWiener_iff.mp hh,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2 h0'
  rw [h0']
  by_cases hmem : ξ ∈ K
  · exact h1 hmem
  · rw [mem_Icc, ← abs_le] at hmem; exact h2 (lt_of_not_ge hmem)

/-! ### 2. Wellershoff's Two-Bin Gaussian Phase Retrieval Theorem -/

/-- **Two-vertical-line modulus uniqueness** for `gaussianLaplaceExt`: if `f, g ∈ PW²_B` (`0 < B`)
have equal moduli of `gaussianLaplaceExt B ·` along two distinct vertical lines `Re ζ = w₀` and
`Re ζ = w₁`, then `f` and `g` are globally phase-equivalent in `L²(ℝ, ℂ)`. -/
theorem lpPhaseEquiv_of_gaussianLaplaceExt_norm_eq {B w₀ w₁ : ℝ} (hB : 0 < B) (hw : w₀ ≠ w₁)
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g)
    (h0 : ∀ x : ℝ,
      ‖gaussianLaplaceExt B f ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ =
      ‖gaussianLaplaceExt B g ((w₀ : ℂ) + Complex.I * (x : ℂ))‖)
    (h1 : ∀ x : ℝ,
      ‖gaussianLaplaceExt B f ((w₁ : ℂ) + Complex.I * (x : ℂ))‖ =
      ‖gaussianLaplaceExt B g ((w₁ : ℂ) + Complex.I * (x : ℂ))‖) :
    LpPhaseEquiv f g := by
  set Hf : ℂ → ℂ := gaussianLaplaceExt B f
  set Hg : ℂ → ℂ := gaussianLaplaceExt B g
  have hHf : Differentiable ℂ Hf := differentiable_gaussianLaplaceExt B f
  have hHg : Differentiable ℂ Hg := differentiable_gaussianLaplaceExt B g
  have h_zero_imp : ∀ {h : Lp ℂ 2 (volume : Measure ℝ)}, Lp.IsPaleyWiener B h →
      gaussianLaplaceExt B h = 0 → h = 0 := fun hh hH0 ↦
    eq_zero_of_gaussianLaplaceExt_eq_zero_arithProg hB hh 0 one_ne_zero (fun n ↦ congrFun hH0 _)
  by_cases hg0 : g = 0
  · have hHf0 : Hf = 0 := eq_zero_of_differentiable_of_line hHf (w₀ : ℂ) Complex.I Complex.I_ne_zero
      fun x ↦ by
        have hx : ‖Hf ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ =
            ‖gaussianLaplaceExt B g ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ := h0 x
        rw [hg0, gaussianLaplaceExt_zero, norm_zero] at hx; exact norm_eq_zero.mp hx
    rw [h_zero_imp hf hHf0, hg0]; exact lpPhaseEquiv_refl 0
  by_cases hf0 : f = 0
  · have hHg0 : Hg = 0 := eq_zero_of_differentiable_of_line hHg (w₀ : ℂ) Complex.I Complex.I_ne_zero
      fun x ↦ by
        have hx : ‖Hg ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ =
            ‖gaussianLaplaceExt B f ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ := (h0 x).symm
        rw [hf0, gaussianLaplaceExt_zero, norm_zero] at hx; exact norm_eq_zero.mp hx
    rw [hf0, h_zero_imp hg hHg0]; exact lpPhaseEquiv_refl 0
  have hHf_ne : Hf ≠ 0 := fun hzero ↦ hf0 (h_zero_imp hf hzero)
  have hHg_ne : Hg ≠ 0 := fun hzero ↦ hg0 (h_zero_imp hg hzero)
  have hline : ∀ (w : ℝ),
      (∀ x : ℝ, ‖Hf ((w : ℂ) + Complex.I * (x : ℂ))‖ = ‖Hg ((w : ℂ) + Complex.I * (x : ℂ))‖) →
      ∀ ζ : ℂ, Hf ζ * schwarzReflect w Hf ζ = Hg ζ * schwarzReflect w Hg ζ := by
    intro w hw_eq
    have hsub := eq_zero_of_differentiable_of_line
      ((hHf.mul (differentiable_schwarzReflect hHf)).sub
        (hHg.mul (differentiable_schwarzReflect hHg))) (w : ℂ) Complex.I Complex.I_ne_zero
      fun x ↦ by
        have hfix : 2 * (w : ℂ) - star ((w : ℂ) + Complex.I * (x : ℂ)) =
            (w : ℂ) + Complex.I * (x : ℂ) := by
          simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          ring
        change Hf _ * star (Hf _) - Hg _ * star (Hg _) = 0
        rw [hfix, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hw_eq x, sub_self]
    exact fun ζ ↦ sub_eq_zero.mp (congrFun hsub ζ)
  have hR0 := hline w₀ h0; have hR1 := hline w₁ h1
  set P : ℝ := 2 * (w₀ - w₁)
  have hP : P ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hw)
  have hshift : ∀ ζ : ℂ,
      schwarzReflect w₁ Hf ζ * Hf (ζ + (P : ℂ)) =
        schwarzReflect w₁ Hg ζ * Hg (ζ + (P : ℂ)) := fun ζ ↦ by
    set ζ' : ℂ := 2 * (w₁ : ℂ) - star ζ
    have harg : 2 * (w₀ : ℂ) - star ζ' = ζ + (P : ℂ) := by
      simp only [ζ', P, star_sub, star_mul', Complex.star_def, map_ofNat, Complex.conj_ofReal,
        Complex.conj_conj]; push_cast; ring
    have hstar := congrArg star (hR0 ζ')
    simp only [schwarzReflect, star_mul', star_star, harg] at hstar
    simpa only [schwarzReflect, ζ', mul_comm] using hstar
  have hprod : ∀ ζ : ℂ,
      schwarzReflect w₁ Hf ζ * (Hg ζ * Hf (ζ + (P : ℂ)) - Hf ζ * Hg (ζ + (P : ℂ))) = 0 := fun ζ ↦ by
    calc schwarzReflect w₁ Hf ζ * (Hg ζ * Hf (ζ + (P : ℂ)) - Hf ζ * Hg (ζ + (P : ℂ)))
        = Hg ζ * (schwarzReflect w₁ Hf ζ * Hf (ζ + (P : ℂ))) -
            (Hf ζ * schwarzReflect w₁ Hf ζ) * Hg (ζ + (P : ℂ)) := by ring
      _ = Hg ζ * (schwarzReflect w₁ Hg ζ * Hg (ζ + (P : ℂ))) -
            (Hg ζ * schwarzReflect w₁ Hg ζ) * Hg (ζ + (P : ℂ)) := by rw [hshift ζ, hR1 ζ]
      _ = 0 := by ring
  have hcross : ∀ ζ : ℂ, Hg ζ * Hf (ζ + (P : ℂ)) = Hf ζ * Hg (ζ + (P : ℂ)) := by
    have hD1 := differentiable_schwarzReflect (w := w₁) hHf
    have hD2 : Differentiable ℂ
        (fun ζ : ℂ ↦ Hg ζ * Hf (ζ + (P : ℂ)) - Hf ζ * Hg (ζ + (P : ℂ))) :=
      (hHg.mul (hHf.comp (differentiable_id.add (differentiable_const _)))).sub
        (hHf.mul (hHg.comp (differentiable_id.add (differentiable_const _))))
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr hD1)
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr hD2)
        (fun ζ _ ↦ hprod ζ) isPreconnected_univ with hRzero | hCzero
    · exfalso; apply hHf_ne; funext ζ
      have hval := hRzero (2 * (w₁ : ℂ) - star ζ) (mem_univ _)
      have hinv : 2 * (w₁ : ℂ) - star (2 * (w₁ : ℂ) - star ζ) = ζ := by
        simp only [star_sub, star_mul', Complex.star_def, map_ofNat, Complex.conj_ofReal,
          Complex.conj_conj]; ring
      simp only [schwarzReflect, hinv] at hval; exact star_eq_zero.mp hval
    · exact fun ζ ↦ sub_eq_zero.mp (hCzero ζ (mem_univ _))
  set Z : Set ℂ := ⋃ n : ℕ, {ζ : ℂ | Hg (ζ + (n : ℂ) * (P : ℂ)) = 0}
  have hZ_count : Z.Countable := Set.countable_iUnion fun n ↦
    (countable_zeros_of_differentiable_ne_zero hHg hHg_ne).preimage
      (add_left_injective ((n : ℂ) * (P : ℂ)))
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀ : ℂ, ζ₀ ∉ Z := by
    by_contra hall; push Not at hall
    exact not_countable_complex ((Set.eq_univ_of_forall hall).symm ▸ hZ_count)
  have hHg_ne_prog : ∀ n : ℕ, Hg (ζ₀ + (n : ℂ) * (P : ℂ)) ≠ 0 := fun n hzero ↦
    hζ₀ (mem_iUnion.mpr ⟨n, hzero⟩)
  let c : ℂ := Hf ζ₀ / Hg ζ₀
  have hprog : ∀ n : ℕ, Hf (ζ₀ + (n : ℂ) * (P : ℂ)) = c * Hg (ζ₀ + (n : ℂ) * (P : ℂ)) := by
    intro n; induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, c]
      exact (div_mul_cancel₀ (Hf ζ₀) (by simpa using hHg_ne_prog 0)).symm
    | succ n ih =>
      have hstep := hcross (ζ₀ + (n : ℂ) * (P : ℂ))
      rw [show ζ₀ + (n : ℂ) * (P : ℂ) + (P : ℂ) = ζ₀ + ((n + 1 : ℕ) : ℂ) * (P : ℂ) by
        push_cast; ring, ih] at hstep
      exact mul_left_cancel₀ (hHg_ne_prog n) (by simpa [mul_assoc, mul_left_comm] using hstep)
  have hfg : f = c • g := sub_eq_zero.mp <|
    eq_zero_of_gaussianLaplaceExt_eq_zero_arithProg hB (hf.sub (hg.smul c)) ζ₀ hP fun n ↦ by
      rw [gaussianLaplaceExt_sub, gaussianLaplaceExt_smul]; exact sub_eq_zero.mpr (hprog n)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, Hg ((w₀ : ℂ) + Complex.I * (x : ℂ)) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hHg_ne (eq_zero_of_differentiable_of_line hHg (w₀ : ℂ) Complex.I Complex.I_ne_zero hall)
  have hnorm_c : ‖c‖ = 1 := by
    have hxeq : ‖c‖ * ‖Hg ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ =
        1 * ‖Hg ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ := by
      have h1' : ‖gaussianLaplaceExt B (c • g) ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ =
          ‖gaussianLaplaceExt B g ((w₀ : ℂ) + Complex.I * (x : ℂ))‖ := hfg ▸ h0 x
      rw [gaussianLaplaceExt_smul, norm_mul] at h1'
      simpa only [Hg, one_mul] using h1'
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) hxeq
  exact lpPhaseEquiv_of_const_smul_unit_norm hnorm_c hfg

/-- **Wellershoff's two-bin Gaussian phase retrieval theorem (`L²` form)**:
for `0 < B` and two distinct frequency bins `w₀ ≠ w₁`, any `f, g ∈ PW²_B` whose modulated Gaussian
convolutions `φ ⋆ M_{-w_j} f` and `φ ⋆ M_{-w_j} g` (`j = 0, 1`) have equal moduli on the
twice-Nyquist lattice `(4B)⁻¹ ℤ` are globally phase-equivalent (`LpPhaseEquiv f g`). -/
theorem lpPhaseEquiv_of_gaussian_two_bin_samples {B w₀ w₁ : ℝ} (hB : 0 < B) (hw : w₀ ≠ w₁)
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g)
    (h0 : ∀ k : ℤ,
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w₀) (f : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖ =
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w₀) (g : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖)
    (h1 : ∀ k : ℤ,
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w₁) (f : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖ =
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-w₁) (g : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖) :
    LpPhaseEquiv f g := by
  have hline : ∀ (w : ℝ),
      (∀ k : ℤ,
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) (f : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖ =
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) (g : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖) →
      ∀ x : ℝ,
        ‖gaussianLaplaceExt B f ((w : ℂ) + Complex.I * (x : ℂ))‖ =
        ‖gaussianLaplaceExt B g ((w : ℂ) + Complex.I * (x : ℂ))‖ := by
    intro w hwk x
    have hall := MeasureTheory.paleyWiener_norm_eq_of_samples_eq hB
      (continuous_mul_exp_conv_gaussianWindow_modulateFun hf w)
      (continuous_mul_exp_conv_gaussianWindow_modulateFun hg w)
      (isPaleyWiener_mul_exp_conv_gaussianWindow_modulateFun hf w)
      (isPaleyWiener_mul_exp_conv_gaussianWindow_modulateFun hg w)
      (fun k ↦ by rw [norm_mul, norm_mul, norm_exp_two_pi_I_real, one_mul, one_mul, hwk k]) x
    let c : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Real.exp (-(Real.pi * w ^ 2)) : ℝ) : ℂ)
    have hc_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr <| mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne')
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    rw [mul_exp_conv_gaussianWindow_modulateFun_eq_gaussianLaplaceExt hf w x,
      mul_exp_conv_gaussianWindow_modulateFun_eq_gaussianLaplaceExt hg w x] at hall
    have hall' : ‖c * gaussianLaplaceExt B f ((w : ℂ) + Complex.I * (x : ℂ))‖ =
        ‖c * gaussianLaplaceExt B g ((w : ℂ) + Complex.I * (x : ℂ))‖ := hall
    rw [norm_mul c, norm_mul c] at hall'
    exact mul_left_cancel₀ hc_ne hall'
  exact lpPhaseEquiv_of_gaussianLaplaceExt_norm_eq hB hw hf hg (hline w₀ h0) (hline w₁ h1)

/-- Equivalence form of Wellershoff's two-bin Gaussian phase retrieval theorem on `PW²_B`. -/
theorem lpPhaseEquiv_iff_gaussian_two_bin_samples {B w₀ w₁ : ℝ} (hB : 0 < B) (hw : w₀ ≠ w₁)
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g) :
    LpPhaseEquiv f g ↔
      (∀ k : ℤ,
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w₀) (f : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖ =
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w₀) (g : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖) ∧
      (∀ k : ℤ,
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w₁) (f : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖ =
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w₁) (g : ℝ → ℂ)) ((k : ℝ) / (4 * B))‖) := by
  constructor
  · intro hpe; obtain ⟨θ, rfl⟩ := lpPhaseEquiv_iff.mp hpe
    have hbin : ∀ (w x : ℝ),
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) ((Complex.exp (Complex.I * θ) • g : Lp ℂ 2 volume) : ℝ → ℂ)) x‖ =
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) (g : ℝ → ℂ)) x‖ := fun w x ↦ by
      rw [conv_gaussian_modulate_smul, norm_mul, norm_exp_I_mul_real, one_mul]
    exact ⟨fun k ↦ hbin w₀ _, fun k ↦ hbin w₁ _⟩
  · rintro ⟨h0, h1⟩; exact lpPhaseEquiv_of_gaussian_two_bin_samples hB hw hf hg h0 h1

/-- Almost-everywhere pointwise version of Wellershoff's two-bin Gaussian phase retrieval theorem
for `MeasureTheory.IsPaleyWiener B` functions. -/
theorem ae_phaseEquiv_of_gaussian_two_bin_samples {B w₀ w₁ : ℝ} (hB : 0 < B) (hw : w₀ ≠ w₁)
    {f g : ℝ → ℂ} (hf : MeasureTheory.IsPaleyWiener B f) (hg : MeasureTheory.IsPaleyWiener B g)
    (h0 : ∀ k : ℤ,
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₀) f)
          ((k : ℝ) / (4 * B))‖ =
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₀) g)
          ((k : ℝ) / (4 * B))‖)
    (h1 : ∀ k : ℤ,
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₁) f)
          ((k : ℝ) / (4 * B))‖ =
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₁) g)
          ((k : ℝ) / (4 * B))‖) :
    ∃ θ : ℝ, f =ᵐ[volume] fun x ↦ Complex.exp (Complex.I * θ) * g x := by
  have hconv_ae : ∀ {u v : ℝ → ℂ} (_ : u =ᵐ[volume] v) (w x : ℝ),
      (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w) u) x =
        (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w) v) x := by
    intro u v huv w x; simp only [MeasureTheory.convolution_mul]
    have hqmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
    refine integral_congr_ae ?_
    filter_upwards [hqmp.ae huv] with t ht; simp only [modulateFun_apply]; rw [ht]
  have hlp := lpPhaseEquiv_of_gaussian_two_bin_samples hB hw hf.lp_isPaleyWiener hg.lp_isPaleyWiener
    (fun k ↦ by
      rw [hconv_ae hf.memLp_two.coeFn_toLp w₀ _, hconv_ae hg.memLp_two.coeFn_toLp w₀ _, h0 k])
    (fun k ↦ by
      rw [hconv_ae hf.memLp_two.coeFn_toLp w₁ _, hconv_ae hg.memLp_two.coeFn_toLp w₁ _, h1 k])
  obtain ⟨θ, hθ⟩ := (lpPhaseEquiv_iff_ae_phaseEquiv _ _).mp hlp
  refine ⟨θ, ?_⟩
  filter_upwards [hf.memLp_two.coeFn_toLp, hg.memLp_two.coeFn_toLp, hθ] with x hfx hgx hθx
  rw [← hfx, hθx, hgx]

/-- Everywhere pointwise version of Wellershoff's two-bin Gaussian phase retrieval theorem for
continuous functions in `PW²_B`. -/
theorem phaseEquiv_of_gaussian_two_bin_samples {B w₀ w₁ : ℝ} (hB : 0 < B) (hw : w₀ ≠ w₁)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : MeasureTheory.IsPaleyWiener B f) (hg : MeasureTheory.IsPaleyWiener B g)
    (h0 : ∀ k : ℤ,
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₀) f)
          ((k : ℝ) / (4 * B))‖ =
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₀) g)
          ((k : ℝ) / (4 * B))‖)
    (h1 : ∀ k : ℤ,
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₁) f)
          ((k : ℝ) / (4 * B))‖ =
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun (-w₁) g)
          ((k : ℝ) / (4 * B))‖) :
    PhaseEquiv f g := by
  obtain ⟨θ, hθ⟩ := ae_phaseEquiv_of_gaussian_two_bin_samples hB hw hf hg h0 h1
  exact phaseEquiv_iff.mpr ⟨θ, fun x ↦
    congrFun (Measure.eq_of_ae_eq hθ hf_cont (continuous_const.mul hg_cont)) x⟩

/-- **Scaled-window two-bin Gaussian phase retrieval theorem**: for any scale `a > 0`, bandwidth
`B > 0`, and distinct modulation parameters `ξ₀ ≠ ξ₁`, signals `f, g ∈ PW²_B` satisfying
`‖(f ⋆ D_a (M_{ξ_i} φ)) (k / (4B))‖ = ‖(g ⋆ D_a (M_{ξ_i} φ)) (k / (4B))‖` for `i = 0, 1` and all
`k : ℤ` are globally phase-equivalent (`LpPhaseEquiv f g`). -/
theorem lpPhaseEquiv_of_scaled_gaussian_two_bin_samples {a B ξ₀ ξ₁ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hξ : ξ₀ ≠ ξ₁)
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g)
    (h0 : ∀ k : ℤ,
      ‖((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          dilateFun a (modulateFun ξ₀ gaussianWindow)) ((k : ℝ) / (4 * B))‖ =
      ‖((g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          dilateFun a (modulateFun ξ₀ gaussianWindow)) ((k : ℝ) / (4 * B))‖)
    (h1 : ∀ k : ℤ,
      ‖((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          dilateFun a (modulateFun ξ₁ gaussianWindow)) ((k : ℝ) / (4 * B))‖ =
      ‖((g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          dilateFun a (modulateFun ξ₁ gaussianWindow)) ((k : ℝ) / (4 * B))‖) :
    LpPhaseEquiv f g := by
  have hpw_dil : ∀ {u : Lp ℂ 2 (volume : Measure ℝ)}, Lp.IsPaleyWiener B u →
      Lp.IsPaleyWiener (a * B) (dilateLp a⁻¹ (inv_pos.mpr ha) u) := by
    intro u hu
    have hd := hu.dilate ha.ne'; rw [abs_of_pos ha] at hd
    rwa [show dilateLp a⁻¹ (inv_pos.mpr ha) u = Lp.dilateLinearIsometryEquiv ℝ ℂ a ha.ne' u by
      simp [dilateLp_def]]
  have hnorm_red : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) (k : ℤ),
      ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          modulateFun (-ξ) (dilateLp a⁻¹ (inv_pos.mpr ha) u : ℝ → ℂ))
          ((k : ℝ) / (4 * (a * B)))‖ =
      ‖((u : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          dilateFun a (modulateFun ξ gaussianWindow)) ((k : ℝ) / (4 * B))‖ := by
    intro u ξ k
    rw [show (k : ℝ) / (4 * (a * B)) = ((k : ℝ) / (4 * B)) / a by field_simp [ha.ne', hB.ne'],
      conv_dilateFun (u : ℝ → ℂ) (modulateFun ξ gaussianWindow) ha,
      conv_modulateFun (dilateFun a⁻¹ (u : ℝ → ℂ)) gaussianWindow ξ,
      modulateFun_apply, norm_mul, norm_exp_two_pi_I_real, one_mul,
      conv_comm (modulateFun (-ξ) (dilateFun a⁻¹ (u : ℝ → ℂ)))]
    congr 1; simp only [MeasureTheory.convolution_mul]
    have hqmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
      (((k : ℝ) / (4 * B)) / a)).quasiMeasurePreserving
    refine integral_congr_ae ?_
    filter_upwards [hqmp.ae (coeFn_dilateLp (inv_pos.mpr ha) u)] with t ht
    simp only [modulateFun_apply]; rw [ht]
  exact (lpPhaseEquiv_dilateLp_iff (inv_pos.mpr ha) f g).mp <|
    lpPhaseEquiv_of_gaussian_two_bin_samples (mul_pos ha hB) hξ (hpw_dil hf) (hpw_dil hg)
      (fun k ↦ by rw [hnorm_red f ξ₀ k, hnorm_red g ξ₀ k, h0 k])
      (fun k ↦ by rw [hnorm_red f ξ₁ k, hnorm_red g ξ₁ k, h1 k])

/-- Equivalence form of the scaled-window two-bin Gaussian phase retrieval theorem on `PW²_B`. -/
theorem lpPhaseEquiv_iff_scaled_gaussian_two_bin_samples {a B ξ₀ ξ₁ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hξ : ξ₀ ≠ ξ₁)
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g) :
    LpPhaseEquiv f g ↔
      (∀ k : ℤ,
        ‖((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            dilateFun a (modulateFun ξ₀ gaussianWindow)) ((k : ℝ) / (4 * B))‖ =
        ‖((g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            dilateFun a (modulateFun ξ₀ gaussianWindow)) ((k : ℝ) / (4 * B))‖) ∧
      (∀ k : ℤ,
        ‖((f : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            dilateFun a (modulateFun ξ₁ gaussianWindow)) ((k : ℝ) / (4 * B))‖ =
        ‖((g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            dilateFun a (modulateFun ξ₁ gaussianWindow)) ((k : ℝ) / (4 * B))‖) := by
  constructor
  · intro hpe; obtain ⟨θ, rfl⟩ := lpPhaseEquiv_iff.mp hpe
    have hbin : ∀ (ξ x : ℝ),
        ‖(((Complex.exp (Complex.I * θ) • g : Lp ℂ 2 volume) : ℝ → ℂ) ⋆[
            ContinuousLinearMap.mul ℂ ℂ, volume]
            dilateFun a (modulateFun ξ gaussianWindow)) x‖ =
        ‖((g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            dilateFun a (modulateFun ξ gaussianWindow)) x‖ := fun ξ x ↦ by
      have hcongr : (((Complex.exp (Complex.I * θ) • g : Lp ℂ 2 volume) : ℝ → ℂ) ⋆[
            ContinuousLinearMap.mul ℂ ℂ, volume]
            dilateFun a (modulateFun ξ gaussianWindow)) x =
          Complex.exp (Complex.I * θ) *
            ((g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              dilateFun a (modulateFun ξ gaussianWindow)) x := by
        simp only [MeasureTheory.convolution_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (Complex.exp (Complex.I * θ)) g] with t ht
        simp only [Pi.smul_apply, smul_eq_mul] at ht; rw [ht]; ring
      rw [hcongr, norm_mul, norm_exp_I_mul_real, one_mul]
    exact ⟨fun k ↦ hbin ξ₀ _, fun k ↦ hbin ξ₁ _⟩
  · rintro ⟨h0, h1⟩; exact lpPhaseEquiv_of_scaled_gaussian_two_bin_samples ha hB hξ hf hg h0 h1

/-! ### 3. Real-Valued Bandlimited Wavelet Sign-Retrieval Theorems -/

/-- Fubini–Fourier representation of the continuous wavelet transform for `ψ ∈ L¹(ℝ, ℂ)` and
`f ∈ PW²_B` (`a > 0`), without requiring `ψ ∈ L²(ℝ, ℂ)`:
`W_ψ f (b, a) = √a * ∫ ξ in [-B, B], (𝓕 f ξ) * star (𝓕 ψ (a * ξ)) * exp (2π i b ξ)`. -/
theorem waveletTransform_eq_fourier_integral_of_isPaleyWiener {B : ℝ}
    {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f)
    (b : ℝ) {a : ℝ} (ha : 0 < a) :
    waveletTransform ψ (f : ℝ → ℂ) b a =
      (Real.sqrt a : ℂ) * ∫ ξ in Icc (-B) B,
        (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) * star (𝓕 ψ (a * ξ)) *
          Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) := by
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ)
  set ψba : ℝ → ℂ := translateFun b (dilateFun a ψ)
  have hψba_int : Integrable ψba volume := by
    have hdil : Integrable (dilateFun a ψ) volume := by
      simpa only [dilateFun_def, inv_mul_eq_div] using
        (hψ.comp_mul_left' (inv_ne_zero ha.ne')).const_mul ((Real.sqrt a)⁻¹ : ℂ)
    simpa only [ψba, translateFun_def] using hdil.comp_sub_right b
  have h1 : waveletTransform ψ (f : ℝ → ℂ) b a =
      ∫ x : ℝ, (∫ ξ in Icc (-B) B,
        fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * star (ψba x)) := by
    rw [waveletTransform_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_ae_eq_paleyWienerExt] with x hx
    rw [hx, Lp.paleyWienerExt_apply, ← integral_mul_const]
  have hfHat_int : Integrable fHat (volume.restrict (Icc (-B) B)) := integrableOn_fourier_Icc B f
  have hprod_int : Integrable (Function.uncurry fun x ξ : ℝ ↦
      fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * star (ψba x))
      ((volume : Measure ℝ).prod (volume.restrict (Icc (-B) B))) := by
    refine (hψba_int.norm.mul_prod hfHat_int.norm).mono'
      ((hfHat_int.aestronglyMeasurable.comp_snd.mul
        (Continuous.aestronglyMeasurable (by fun_prop))).mul
        (continuous_star.comp_aestronglyMeasurable hψba_int.aestronglyMeasurable).comp_fst)
      (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_star, norm_exp_two_pi_I_real, mul_one, mul_comm]
  rw [h1, MeasureTheory.integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hinner : ∫ x : ℝ,
      fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * star (ψba x) =
      fHat ξ * star (𝓕 ψba ξ) := by
    have hfac : (fun x : ℝ ↦
        fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * star (ψba x)) =
        fun x : ℝ ↦ fHat ξ *
          Complex.conjCLE (Complex.exp (↑(-2 * Real.pi * (x * ξ)) * Complex.I) * ψba x) := by
      funext x
      rw [Complex.conjCLE_apply, map_mul, ← Complex.exp_conj, ← Complex.star_def, mul_assoc]
      congr 3; rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hfac, integral_const_mul, Complex.conjCLE.integral_comp_comm, Complex.star_def,
      ← Complex.conjCLE_apply]
    congr 2; rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
  rw [hinner, show 𝓕 ψba ξ = Complex.exp (-2 * Real.pi * Complex.I * b * ξ) *
      ((Real.sqrt a : ℂ) * 𝓕 ψ (a * ξ)) by
    simp only [ψba, fourier_translateFun, fourier_dilateFun ha]]
  have hst_exp : star (Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [star_mul', star_mul', hst_exp, Complex.star_def, Complex.conj_ofReal]; ring

private lemma continuous_and_isPaleyWiener_waveletTransform_of_isPaleyWiener {B : ℝ}
    {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) {a : ℝ} (ha : 0 < a) :
    Continuous (fun b : ℝ ↦ waveletTransform ψ (f : ℝ → ℂ) b a) ∧
      MeasureTheory.IsPaleyWiener B (fun b : ℝ ↦ waveletTransform ψ (f : ℝ → ℂ) b a) := by
  have hfun : (fun b : ℝ ↦ waveletTransform ψ (f : ℝ → ℂ) b a) =
      fun b : ℝ ↦ ∫ ξ in Icc (-B) B,
        ((Real.sqrt a : ℂ) * star (𝓕 ψ (a * ξ))) * (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
          Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) := by
    funext b
    rw [waveletTransform_eq_fourier_integral_of_isPaleyWiener hψ hf b ha, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hfun]
  have hcont_m : Continuous fun ξ : ℝ ↦ (Real.sqrt a : ℂ) * star (𝓕 ψ (a * ξ)) :=
    continuous_const.mul
      (continuous_star.comp (hψ.continuous_fourier.comp (continuous_const.mul continuous_id)))
  refine paleyWiener_of_fourier_mul_Icc hf hcont_m.aestronglyMeasurable
    (C := Real.sqrt a * ∫ x : ℝ, ‖ψ x‖) (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a), norm_star]
  exact mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
    (Real.sqrt_nonneg a)

/-- For `ψ ∈ L¹(ℝ, ℂ)`, `f ∈ PW²_B`, and `a > 0`, `b ↦ W_ψ f (b, a)` is continuous on `ℝ`. -/
theorem continuous_waveletTransform_of_isPaleyWiener {B : ℝ}
    {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) {a : ℝ} (ha : 0 < a) :
    Continuous fun b : ℝ ↦ waveletTransform ψ (f : ℝ → ℂ) b a :=
  (continuous_and_isPaleyWiener_waveletTransform_of_isPaleyWiener hψ hf ha).1

/-- For `ψ ∈ L¹(ℝ, ℂ)`, `f ∈ PW²_B`, and `a > 0`, `b ↦ W_ψ f (b, a)` belongs to
`MeasureTheory.IsPaleyWiener B`. -/
theorem isPaleyWiener_waveletTransform_of_isPaleyWiener {B : ℝ}
    {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IsPaleyWiener B fun b : ℝ ↦ waveletTransform ψ (f : ℝ → ℂ) b a :=
  (continuous_and_isPaleyWiener_waveletTransform_of_isPaleyWiener hψ hf ha).2

private lemma fourier_star_neg_of_real_isPaleyWiener {B : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f)
    (hf_real : ∀ᵐ x : ℝ ∂volume, (f x).im = 0) :
    ∀ᵐ ξ : ℝ ∂volume, star (Lp.fourierTransformₗᵢ ℝ ℂ f (-ξ)) =
      Lp.fourierTransformₗᵢ ℝ ℂ f ξ := by
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  have hreal_ext : ∀ x : ℝ, star (Lp.paleyWienerExt B f (x : ℂ)) =
      Lp.paleyWienerExt B f (x : ℂ) := by
    have hcont : Continuous fun x : ℝ ↦ Lp.paleyWienerExt B f (x : ℂ) :=
      (Lp.differentiable_paleyWienerExt B f).continuous.comp Complex.continuous_ofReal
    exact fun x ↦ congrFun (Measure.eq_of_ae_eq (by
      filter_upwards [hf.coeFn_ae_eq_paleyWienerExt, hf_real] with t ht him
      dsimp only [Function.comp_apply]
      rw [← ht, Complex.star_def, Complex.conj_eq_iff_im.mpr him])
      (continuous_star.comp hcont) hcont) x
  have hneg_mem : MemLp (fun ξ : ℝ ↦ star (fHat (-ξ))) 2 volume := by
    have h1 := (Lp.memLp fHat).comp_measurePreserving (Measure.measurePreserving_neg volume)
    exact h1.norm.mono' (continuous_star.comp_aestronglyMeasurable h1.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  let u := fourierInvLp hneg_mem
  have huF := coeFn_fourierTransform_fourierInvLp hneg_mem
  have hu : Lp.IsPaleyWiener B u := Lp.isPaleyWiener_iff.mpr <| by
    have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [huF, hqmp.ae (Lp.isPaleyWiener_iff.mp hf)] with ξ h1 h2 hlt
    rw [h1, h2 (by rwa [abs_neg]), star_zero]
  have huf : u = f := hu.eq_of_paleyWienerExt_eq hf fun x ↦ by
    rw [Lp.paleyWienerExt_apply, ← hreal_ext x, Lp.paleyWienerExt_apply,
      Complex.star_def, ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm,
      show ∫ ξ in Icc (-B) B, (Lp.fourierTransformₗᵢ ℝ ℂ u ξ) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
        ∫ ξ in Icc (-B) B, star (fHat (-ξ)) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) from
        integral_congr_ae (by filter_upwards [huF.restrict] with ξ hξ; rw [hξ]),
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    by_cases hmem : ξ ∈ Icc (-B) B
    · have hneg_mem' : -ξ ∈ Icc (-B) B := by rw [mem_Icc] at hmem ⊢; constructor <;> linarith
      rw [Set.indicator_of_mem hneg_mem', Set.indicator_of_mem hmem, neg_neg]
      simp only [Complex.conjCLE_apply, map_mul, Complex.star_def, ← Complex.exp_conj]
      congr 2; simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    · rw [Set.indicator_of_notMem (fun h ↦ hmem (by rw [mem_Icc] at h ⊢; constructor <;> linarith)),
        Set.indicator_of_notMem hmem]
  have hF_eq : Lp.fourierTransformₗᵢ ℝ ℂ u = fHat := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ) huf
  filter_upwards [huF] with ξ hξ; exact hξ.symm.trans (by rw [hF_eq])

private lemma tendsto_scaled_waveletTransform {B : ℝ} (hB : 0 < B)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ volume) {l : ℕ} {c : ℂ}
    (hlim : Tendsto (fun η : ℝ ↦ ((η : ℂ) ^ l)⁻¹ * 𝓕 ψ η) (𝓝[≠] 0) (𝓝 c))
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_lim : Tendsto a atTop (𝓝 0))
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWiener B f) (b : ℝ) :
    Tendsto (fun k : ℕ ↦
        (((a k) ^ (-(l : ℝ) - 1 / 2) : ℝ) : ℂ) * waveletTransform ψ (f : ℝ → ℂ) b (a k))
      atTop
      (𝓝 (star c * ∫ ξ in Icc (-B) B,
        (ξ : ℂ) ^ l * (Lp.fourierTransformₗᵢ ℝ ℂ f ξ) *
          Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)))) := by
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ)
  have hball : ∀ᶠ η : ℝ in 𝓝[≠] 0, ‖((η : ℂ) ^ l)⁻¹ * 𝓕 ψ η‖ ≤ ‖c‖ + 1 :=
    ((Metric.tendsto_nhds.mp hlim) 1 zero_lt_one).mono fun η hη ↦ by
      linarith [norm_sub_norm_le (((η : ℂ) ^ l)⁻¹ * 𝓕 ψ η) c,
        dist_eq_norm (((η : ℂ) ^ l)⁻¹ * 𝓕 ψ η) c ▸ hη]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  obtain ⟨δ, hδ, hδ_bd⟩ := hball
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp <|
    (by simpa only [zero_mul] using ha_lim.mul_const B :
      Tendsto (fun k : ℕ ↦ a k * B) atTop (𝓝 0)).eventually (gt_mem_nhds hδ)
  rw [← tendsto_add_atTop_iff_nat K]
  set F : ℕ → ℝ → ℂ := fun k ξ ↦
    (((a (k + K)) ^ l : ℝ) : ℂ)⁻¹ *
      (fHat ξ * star (𝓕 ψ (a (k + K) * ξ)) *
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)))
  have hFeq : ∀ k : ℕ,
      (((a (k + K)) ^ (-(l : ℝ) - 1 / 2) : ℝ) : ℂ) *
        waveletTransform ψ (f : ℝ → ℂ) b (a (k + K)) =
      ∫ ξ in Icc (-B) B, F k ξ := fun k ↦ by
    rw [waveletTransform_eq_fourier_integral_of_isPaleyWiener hψ hf b (ha_pos (k + K)),
      ← mul_assoc, ← integral_const_mul,
      show (((a (k + K)) ^ (-(l : ℝ) - 1 / 2) : ℝ) : ℂ) * (Real.sqrt (a (k + K)) : ℂ) =
        (((a (k + K)) ^ l : ℝ) : ℂ)⁻¹ by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, Real.sqrt_eq_rpow,
          ← Real.rpow_add (ha_pos (k + K)), show -(l : ℝ) - 1 / 2 + 1 / 2 = -(l : ℝ) by ring,
          Real.rpow_neg (ha_pos (k + K)).le, Real.rpow_natCast]]
  simp_rw [hFeq]
  have hzero_ae : ∀ᵐ ξ : ℝ ∂(volume.restrict (Icc (-B) B)), ξ ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  rw [show star c * ∫ ξ in Icc (-B) B,
      (ξ : ℂ) ^ l * fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) =
      ∫ ξ in Icc (-B) B, (ξ : ℂ) ^ l * fHat ξ * star c *
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)]
  have hfHat_int := integrableOn_fourier_Icc B f
  have hrewrite : ∀ (k : ℕ) {ξ : ℝ}, ξ ≠ 0 →
      F k ξ = (ξ : ℂ) ^ l * fHat ξ *
        star (((((a (k + K) * ξ : ℝ) : ℂ) ^ l)⁻¹ * 𝓕 ψ (a (k + K) * ξ))) *
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) := by
    intro k ξ hξ
    have hst : star ((((a (k + K) * ξ : ℝ) : ℂ) ^ l)⁻¹) =
        (((a (k + K) * ξ : ℝ) : ℂ) ^ l)⁻¹ := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    rw [star_mul', hst]; dsimp only [F]; push_cast; rw [mul_pow, mul_inv]
    have hξ0 : (ξ : ℂ) ^ l ≠ 0 := pow_ne_zero l (Complex.ofReal_ne_zero.mpr hξ)
    field_simp [hξ0]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun ξ : ℝ ↦ B ^ l * (‖c‖ + 1) * ‖fHat ξ‖) ?_
    (hfHat_int.norm.const_mul (B ^ l * (‖c‖ + 1))) ?_ ?_
  · intro k
    have hcont_ψ : Continuous fun ξ : ℝ ↦ star (𝓕 ψ (a (k + K) * ξ)) :=
      continuous_star.comp (hψ.continuous_fourier.comp (continuous_const.mul continuous_id))
    exact ((hfHat_int.aestronglyMeasurable.mul hcont_ψ.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))).const_mul _
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Icc, hzero_ae] with ξ hξ hξ0
    rw [hrewrite k hξ0, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, norm_star, norm_exp_two_pi_I_real, mul_one]
    have habs : |ξ| ≤ B := abs_le.mpr hξ
    have hη_lt : dist (a (k + K) * ξ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (ha_pos (k + K))]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left habs (ha_pos (k + K)).le)
        (hK (k + K) (Nat.le_add_left K k))
    have hbd := hδ_bd hη_lt (mul_ne_zero (ha_pos (k + K)).ne' hξ0)
    have hpow_le : |ξ| ^ l ≤ B ^ l := pow_le_pow_left₀ (abs_nonneg ξ) habs l
    calc |ξ| ^ l * ‖fHat ξ‖ * ‖(((a (k + K) * ξ : ℝ) : ℂ) ^ l)⁻¹ * 𝓕 ψ (a (k + K) * ξ)‖
        ≤ B ^ l * ‖fHat ξ‖ * (‖c‖ + 1) := by gcongr
      _ = B ^ l * (‖c‖ + 1) * ‖fHat ξ‖ := by ring
  · filter_upwards [hzero_ae] with ξ hξ0
    have h0 : Tendsto (fun k : ℕ ↦ a (k + K) * ξ) atTop (𝓝 (0 * ξ)) :=
      (ha_lim.comp (tendsto_add_atTop_nat K)).mul_const ξ
    have harg_tend : Tendsto (fun k : ℕ ↦ a (k + K) * ξ) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [zero_mul] using h0,
          .of_forall fun k ↦ mul_ne_zero (ha_pos (k + K)).ne' hξ0⟩
    exact (((continuous_star.tendsto c).comp (hlim.comp harg_tend)).const_mul
        ((ξ : ℂ) ^ l * fHat ξ)).mul_const
        (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ))) |>.congr
      fun k ↦ (hrewrite k hξ0).symm

/-- **Alaifari–Bartolucci–Wellershoff wavelet sign-retrieval theorem**:
let `0 < B`, `ψ ∈ L¹(ℝ, ℂ)`, `l : ℕ`, `c ≠ 0` with `lim_{ξ → 0} ξ⁻ˡ 𝓕 ψ ξ = c`, and let
`a : ℕ → ℝ` satisfy `a k > 0` and `a k → 0`. Then two real-valued signals `f, g ∈ PW²_B` have equal
wavelet transform moduli on `(4B)⁻¹ ℤ × {a_k}` if and only if `f = g ∨ f = -g`. -/
theorem real_paleyWiener_sign_iff_wavelet_samples {B : ℝ} (hB : 0 < B)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ volume) {l : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hlim : Tendsto (fun η : ℝ ↦ ((η : ℂ) ^ l)⁻¹ * 𝓕 ψ η) (𝓝[≠] 0) (𝓝 c))
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_lim : Tendsto a atTop (𝓝 0))
    {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.IsPaleyWiener B f) (hg : Lp.IsPaleyWiener B g)
    (hf_real : ∀ᵐ x : ℝ ∂volume, (f x).im = 0)
    (hg_real : ∀ᵐ x : ℝ ∂volume, (g x).im = 0) :
    (∀ (m : ℤ) (k : ℕ),
      ‖waveletTransform ψ (f : ℝ → ℂ) ((m : ℝ) / (4 * B)) (a k)‖ =
      ‖waveletTransform ψ (g : ℝ → ℂ) ((m : ℝ) / (4 * B)) (a k)‖) ↔
      f = g ∨ f = -g := by
  constructor
  · intro hmeas
    have hline_all : ∀ (k : ℕ) (b : ℝ),
        ‖waveletTransform ψ (f : ℝ → ℂ) b (a k)‖ =
        ‖waveletTransform ψ (g : ℝ → ℂ) b (a k)‖ := fun k ↦
      MeasureTheory.paleyWiener_norm_eq_of_samples_eq hB
        (continuous_waveletTransform_of_isPaleyWiener hψ hf (ha_pos k))
        (continuous_waveletTransform_of_isPaleyWiener hψ hg (ha_pos k))
        (isPaleyWiener_waveletTransform_of_isPaleyWiener hψ hf (ha_pos k))
        (isPaleyWiener_waveletTransform_of_isPaleyWiener hψ hg (ha_pos k)) (fun m ↦ hmeas m k)
    let mkMoment : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)), Lp.IsPaleyWiener B u →
        Lp ℂ 2 (volume : Measure ℝ) := fun u hu ↦ by
      have hmem : MemLp (fun ξ : ℝ ↦ (ξ : ℂ) ^ l * (Lp.fourierTransformₗᵢ ℝ ℂ u ξ)) 2 volume := by
        refine ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ u)).norm.const_mul (B ^ l)).mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ u)).aestronglyMeasurable) ?_
        filter_upwards [Lp.isPaleyWiener_iff.mp hu] with ξ hξ
        by_cases hle : |ξ| ≤ B
        · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg ξ) hle l) (norm_nonneg _)
        · rw [hξ (lt_of_not_ge hle), mul_zero, norm_zero]; positivity
      exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hmem.toLp _)
    have hmk_F : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)) (hu : Lp.IsPaleyWiener B u),
        (Lp.fourierTransformₗᵢ ℝ ℂ (mkMoment u hu) : ℝ → ℂ) =ᵐ[volume]
          fun ξ : ℝ ↦ (ξ : ℂ) ^ l * (Lp.fourierTransformₗᵢ ℝ ℂ u ξ) := fun u hu ↦ by
      dsimp only [mkMoment]; rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
      exact MemLp.coeFn_toLp _
    have hmk_ext : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)) (hu : Lp.IsPaleyWiener B u) (z : ℂ),
        Lp.paleyWienerExt B (mkMoment u hu) z =
          ∫ ξ in Icc (-B) B, (ξ : ℂ) ^ l * (Lp.fourierTransformₗᵢ ℝ ℂ u ξ) *
            Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := fun u hu z ↦ by
      rw [Lp.paleyWienerExt_apply]; refine integral_congr_ae ?_
      filter_upwards [(hmk_F u hu).restrict] with ξ hξ; rw [hξ]
    set uf : Lp ℂ 2 (volume : Measure ℝ) := mkMoment f hf
    set ug : Lp ℂ 2 (volume : Measure ℝ) := mkMoment g hg
    set F : ℂ → ℂ := Lp.paleyWienerExt B uf; set G : ℂ → ℂ := Lp.paleyWienerExt B ug
    have hnorm_FG : ∀ b : ℝ, ‖F (b : ℂ)‖ = ‖G (b : ℂ)‖ := fun b ↦ by
      have htF := (tendsto_scaled_waveletTransform hB hψ hlim ha_pos ha_lim hf b).norm
      have htG := (tendsto_scaled_waveletTransform hB hψ hlim ha_pos ha_lim hg b).norm
      rw [show (fun k : ℕ ↦ ‖(((a k) ^ (-(l : ℝ) - 1 / 2) : ℝ) : ℂ) *
              waveletTransform ψ (f : ℝ → ℂ) b (a k)‖) =
          fun k : ℕ ↦ ‖(((a k) ^ (-(l : ℝ) - 1 / 2) : ℝ) : ℂ) *
              waveletTransform ψ (g : ℝ → ℂ) b (a k)‖ from
        funext fun k ↦ by rw [norm_mul, norm_mul, hline_all k b]] at htF
      have hlim_eq := tendsto_nhds_unique htF htG
      rw [norm_mul, norm_mul, norm_star, ← hmk_ext f hf (b : ℂ), ← hmk_ext g hg (b : ℂ)]
        at hlim_eq
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) hlim_eq
    have hsymm : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)) (hu : Lp.IsPaleyWiener B u)
        (_ : ∀ᵐ x : ℝ ∂volume, (u x).im = 0) (b : ℝ),
        star (Lp.paleyWienerExt B (mkMoment u hu) (b : ℂ)) =
          (-1 : ℂ) ^ l * Lp.paleyWienerExt B (mkMoment u hu) (b : ℂ) := by
      intro u hu hu_real b
      rw [hmk_ext u hu (b : ℂ), ← integral_const_mul, Complex.star_def, ← Complex.conjCLE_apply,
        ← Complex.conjCLE.integral_comp_comm, ← integral_indicator measurableSet_Icc,
        ← integral_indicator measurableSet_Icc, ← integral_neg_eq_self]
      refine integral_congr_ae ?_
      filter_upwards [fourier_star_neg_of_real_isPaleyWiener hu hu_real] with ξ hξ
      by_cases hmem : ξ ∈ Icc (-B) B
      · have hneg_mem : -ξ ∈ Icc (-B) B := by rw [mem_Icc] at hmem ⊢; constructor <;> linarith
        rw [Set.indicator_of_mem hneg_mem, Set.indicator_of_mem hmem]
        have hst_exp : (starRingEnd ℂ)
            (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * ((-ξ : ℝ) : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ)) := by
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        have hst_u : (starRingEnd ℂ) (Lp.fourierTransformₗᵢ ℝ ℂ u (-ξ)) =
            Lp.fourierTransformₗᵢ ℝ ℂ u ξ := hξ
        simp only [Complex.conjCLE_apply, map_mul, map_pow, Complex.conj_ofReal, hst_u, hst_exp]
        rw [Complex.ofReal_neg, neg_eq_neg_one_mul (ξ : ℂ), mul_pow]; ring
      · have hneg_not : -ξ ∉ Icc (-B) B := fun h ↦ hmem (by
          rw [mem_Icc] at h ⊢; constructor <;> linarith)
        rw [Set.indicator_of_notMem hneg_not, Set.indicator_of_notMem hmem]
    have hprod_real : ∀ b : ℝ, (F (b : ℂ) - G (b : ℂ)) * (F (b : ℂ) + G (b : ℂ)) = 0 := fun b ↦ by
      have hsq : ∀ (z : ℂ), star z = (-1 : ℂ) ^ l * z →
          z ^ 2 = (-1 : ℂ) ^ l * ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z hz ↦ by
        have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hone : ((-1 : ℂ) ^ l) * ((-1 : ℂ) ^ l) = 1 := by rw [← mul_pow]; simp
        calc z ^ 2 = ((-1 : ℂ) ^ l * (-1 : ℂ) ^ l) * (z * z) := by rw [hone]; ring
          _ = (-1 : ℂ) ^ l * (z * ((-1 : ℂ) ^ l * z)) := by ring
          _ = (-1 : ℂ) ^ l * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [← hz, hmul]
      calc (F (b : ℂ) - G (b : ℂ)) * (F (b : ℂ) + G (b : ℂ)) = F (b : ℂ) ^ 2 - G (b : ℂ) ^ 2 := by
            ring
        _ = 0 := by
          rw [hsq _ (hsymm f hf hf_real b), hsq _ (hsymm g hg hg_real b), hnorm_FG b, sub_self]
    have hDF : Differentiable ℂ F := Lp.differentiable_paleyWienerExt B uf
    have hDG : Differentiable ℂ G := Lp.differentiable_paleyWienerExt B ug
    have hprod_all : ∀ z : ℂ, (F z - G z) * (F z + G z) = 0 := fun z ↦
      congrFun (eq_zero_of_differentiable_of_line ((hDF.sub hDG).mul (hDF.add hDG)) 0 1 one_ne_zero
        (fun x ↦ by simpa using hprod_real x)) z
    have huf_pw : Lp.IsPaleyWiener B uf := Lp.isPaleyWiener_iff.mpr <| by
      filter_upwards [hmk_F f hf, Lp.isPaleyWiener_iff.mp hf] with ξ h1 h2 hlt
      rw [h1, h2 hlt, mul_zero]
    have hug_pw : Lp.IsPaleyWiener B ug := Lp.isPaleyWiener_iff.mpr <| by
      filter_upwards [hmk_F g hg, Lp.isPaleyWiener_iff.mp hg] with ξ h1 h2 hlt
      rw [h1, h2 hlt, mul_zero]
    have hzero_ae : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hDF.sub hDG))
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hDF.add hDG))
        (fun z _ ↦ hprod_all z) isPreconnected_univ with hminus | hplus
    · left
      have hu_eq : uf = ug :=
        huf_pw.eq_of_paleyWienerExt_eq hug_pw fun x ↦ sub_eq_zero.mp (hminus (x : ℂ) (mem_univ _))
      apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective; refine Lp.ext ?_
      filter_upwards [hmk_F f hf, hmk_F g hg, hzero_ae] with ξ h1 h2 hξ0
      have heq : Lp.fourierTransformₗᵢ ℝ ℂ uf ξ = Lp.fourierTransformₗᵢ ℝ ℂ ug ξ := by rw [hu_eq]
      rw [h1, h2] at heq
      exact mul_left_cancel₀ (pow_ne_zero l (Complex.ofReal_ne_zero.mpr hξ0)) heq
    · right
      have hu_eq : uf = -ug := huf_pw.eq_of_paleyWienerExt_eq hug_pw.neg fun x ↦ by
        rw [show Lp.paleyWienerExt B (-ug) (x : ℂ) = -G (x : ℂ) by
          change Lp.paleyWienerExt B (-ug) (x : ℂ) = -Lp.paleyWienerExt B ug (x : ℂ)
          rw [Lp.paleyWienerExt_apply, Lp.paleyWienerExt_apply, map_neg, ← integral_neg]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.coeFn_neg (Lp.fourierTransformₗᵢ ℝ ℂ ug)).restrict] with ξ hξ
          rw [hξ, Pi.neg_apply]; ring]
        exact eq_neg_of_add_eq_zero_left (hplus (x : ℂ) (mem_univ _))
      apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective; rw [map_neg]; refine Lp.ext ?_
      filter_upwards [hmk_F f hf, hmk_F g hg, Lp.coeFn_neg (Lp.fourierTransformₗᵢ ℝ ℂ ug),
        Lp.coeFn_neg (Lp.fourierTransformₗᵢ ℝ ℂ g), hzero_ae] with ξ h1 h2 hneg_u hneg_g hξ0
      have heq : Lp.fourierTransformₗᵢ ℝ ℂ uf ξ =
          (-(Lp.fourierTransformₗᵢ ℝ ℂ ug) : Lp ℂ 2 _) ξ := by rw [hu_eq, map_neg]
      rw [h1, hneg_u, Pi.neg_apply, h2] at heq; rw [hneg_g, Pi.neg_apply]
      exact mul_left_cancel₀ (pow_ne_zero l (Complex.ofReal_ne_zero.mpr hξ0)) (by rw [heq]; ring)
  · rintro (rfl | rfl) m k
    · rfl
    · rw [show waveletTransform ψ ((-g : Lp ℂ 2 volume) : ℝ → ℂ) ((m : ℝ) / (4 * B)) (a k) =
          -waveletTransform ψ (g : ℝ → ℂ) ((m : ℝ) / (4 * B)) (a k) by
        rw [waveletTransform_def, waveletTransform_def, ← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg g] with x hx; rw [hx, Pi.neg_apply, neg_mul], norm_neg]

/-- **Alaifari–Bartolucci–Wellershoff discrete wavelet-system sign-retrieval theorem**:
let `1 < a`, `0 < b`, `ψ ∈ L¹(ℝ, ℂ)`, `l : ℕ`, and `c ≠ 0` satisfy
`lim_{ξ → 0} ξ⁻ˡ 𝓕 ψ ξ = c`. Then any two real-valued bandlimited signals `f, g ∈ L²(ℝ, ℂ)` have
equal phaseless wavelet-system coefficients `|∫ f(x) conj(D_{a^{-n}} T_{b m} ψ (x)) dx|` for all
`(m, n) ∈ ℤ × ℕ` if and only if `f = g ∨ f = -g`. -/
theorem real_bandlimited_sign_iff_wavelet_system {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ volume) {l : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hlim : Tendsto (fun η : ℝ ↦ ((η : ℂ) ^ l)⁻¹ * 𝓕 ψ η) (𝓝[≠] 0) (𝓝 c))
    {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : ∃ B₁ : ℝ, Lp.IsPaleyWiener B₁ f) (hg : ∃ B₂ : ℝ, Lp.IsPaleyWiener B₂ g)
    (hf_real : ∀ᵐ x : ℝ ∂volume, (f x).im = 0)
    (hg_real : ∀ᵐ x : ℝ ∂volume, (g x).im = 0) :
    (∀ (m : ℤ) (n : ℕ),
      ‖∫ x : ℝ, (f : ℝ → ℂ) x *
          star (dilateFun (a ^ (-(n : ℤ))) (translateFun (b * (m : ℝ)) ψ) x)‖ =
      ‖∫ x : ℝ, (g : ℝ → ℂ) x *
          star (dilateFun (a ^ (-(n : ℤ))) (translateFun (b * (m : ℝ)) ψ) x)‖) ↔
      f = g ∨ f = -g := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hcoeff_eq : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)) (m : ℤ) (n : ℕ),
      ∫ x : ℝ, (u : ℝ → ℂ) x *
          star (dilateFun (a ^ (-(n : ℤ))) (translateFun (b * (m : ℝ)) ψ) x) =
        waveletTransform ψ (u : ℝ → ℂ) (a ^ (-(n : ℤ)) * (b * (m : ℝ))) (a ^ (-(n : ℤ))) := by
    intro u m n; rw [waveletTransform_def]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; congr 2; simp only [dilateFun_apply, translateFun_apply]; congr 2
    field_simp [(zpow_pos ha_pos _).ne']
  constructor
  · intro hmeas
    obtain ⟨B₁, hfB₁⟩ := hf; obtain ⟨B₂, hgB₂⟩ := hg
    set B₀ : ℝ := max (max B₁ B₂) 1
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hf₀ : Lp.IsPaleyWiener B₀ f :=
      hfB₁.mono (le_trans (le_max_left B₁ B₂) (le_max_left _ 1))
    have hg₀ : Lp.IsPaleyWiener B₀ g :=
      hgB₂.mono (le_trans (le_max_right B₁ B₂) (le_max_left _ 1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually (Filter.eventually_ge_atTop (4 * b * B₀)))
    let seq : ℕ → ℝ := fun k ↦ a ^ (-((N + k : ℕ) : ℤ))
    have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ zpow_pos ha_pos _
    have hseq_lim : Tendsto seq atTop (𝓝 0) := by
      rw [show seq = (fun n : ℕ ↦ (a⁻¹) ^ n) ∘ (fun k : ℕ ↦ k + N) from funext fun k ↦ by
        simp only [seq, Function.comp_apply, zpow_neg, zpow_natCast, inv_pow, add_comm]]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha_pos.le)
        (inv_lt_one_of_one_lt₀ ha)).comp (tendsto_add_atTop_nat N)
    refine (real_paleyWiener_sign_iff_wavelet_samples hB₀_pos hψ hc hlim hseq_pos hseq_lim
      hf₀ hg₀ hf_real hg_real).mp fun m k ↦ ?_
    set Bn : ℝ := a ^ (N + k) / (4 * b)
    have hBn_ge : B₀ ≤ Bn := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * b)]
      linarith [hN (N + k) (Nat.le_add_right N k)]
    refine MeasureTheory.paleyWiener_norm_eq_of_samples_eq (lt_of_lt_of_le hB₀_pos hBn_ge)
      (continuous_waveletTransform_of_isPaleyWiener hψ (hf₀.mono hBn_ge) (hseq_pos k))
      (continuous_waveletTransform_of_isPaleyWiener hψ (hg₀.mono hBn_ge) (hseq_pos k))
      (isPaleyWiener_waveletTransform_of_isPaleyWiener hψ (hf₀.mono hBn_ge) (hseq_pos k))
      (isPaleyWiener_waveletTransform_of_isPaleyWiener hψ (hg₀.mono hBn_ge) (hseq_pos k))
      (fun j ↦ ?_) ((m : ℝ) / (4 * B₀))
    have hgrid : (j : ℝ) / (4 * Bn) = a ^ (-((N + k : ℕ) : ℤ)) * (b * (j : ℝ)) := by
      dsimp only [Bn]; rw [zpow_neg, zpow_natCast]
      have ha_pow_ne : a ^ (N + k) ≠ 0 := pow_ne_zero _ ha_pos.ne'
      field_simp [hb.ne', ha_pow_ne]
    rw [hgrid, ← hcoeff_eq f j (N + k), ← hcoeff_eq g j (N + k)]; exact hmeas j (N + k)
  · rintro (rfl | rfl) m n
    · rfl
    · rw [show ∫ x : ℝ, ((-g : Lp ℂ 2 volume) : ℝ → ℂ) x *
            star (dilateFun (a ^ (-(n : ℤ))) (translateFun (b * (m : ℝ)) ψ) x) =
          -∫ x : ℝ, (g : ℝ → ℂ) x *
            star (dilateFun (a ^ (-(n : ℤ))) (translateFun (b * (m : ℝ)) ψ) x) by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg g] with x hx; rw [hx, Pi.neg_apply, neg_mul], norm_neg]

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- **Sharpness of `w₀ ≠ w₁`**: for every single frequency bin `w ∈ ℝ`, there exist `B > 0` and
signals `f, g ∈ PW²_B` that are not globally phase-equivalent (`¬ LpPhaseEquiv f g`), yet satisfy
`‖(φ ⋆ M_{-w} f) x‖ = ‖(φ ⋆ M_{-w} g) x‖` for every `x ∈ ℝ`. -/
theorem exists_not_lpPhaseEquiv_same_gaussian_bin (w : ℝ) :
    ∃ (B : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)),
      0 < B ∧ Lp.IsPaleyWiener B f ∧ Lp.IsPaleyWiener B g ∧
      (∀ x : ℝ,
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) (f : ℝ → ℂ)) x‖ =
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) (g : ℝ → ℂ)) x‖) ∧
      ¬ LpPhaseEquiv f g := by
  let B : ℝ := |w| + 1
  have mk_ind : ∀ a b : ℝ, MemLp ((Icc a b).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 volume := by
    intro a b
    have hint : Integrable ((Icc a b).indicator (fun _ : ℝ ↦ (1 : ℂ))) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hsq : Integrable ((Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    exact (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr
      (hsq.congr (.of_forall fun ξ ↦ by by_cases hξ : ξ ∈ Icc a b <;> simp [hξ]))
  let mkSig : ∀ a b : ℝ, Lp ℂ 2 (volume : Measure ℝ) := fun a b ↦ fourierInvLp (mk_ind a b)
  have hmkHat : ∀ a b : ℝ, (Lp.fourierTransformₗᵢ ℝ ℂ (mkSig a b) : ℝ → ℂ) =ᵐ[volume]
      (Icc a b).indicator (fun _ : ℝ ↦ (1 : ℂ)) := fun a b ↦
    coeFn_fourierTransform_fourierInvLp (mk_ind a b)
  have hsub_f : Icc w (w + 1) ⊆ Icc (-B) B := fun _ ⟨h1, h2⟩ ↦
    ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
  have hsub_g : Icc (w - 1) w ⊆ Icc (-B) B := fun _ ⟨h1, h2⟩ ↦
    ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
  have mk_pw : ∀ {a b : ℝ}, Icc a b ⊆ Icc (-B) B → Lp.IsPaleyWiener B (mkSig a b) := fun hsub ↦
    Lp.isPaleyWiener_iff.mpr <| (hmkHat _ _).mono fun ξ hξ hlt ↦ by
      rw [hξ, Set.indicator_of_notMem]; exact fun hmem ↦ not_le_of_gt hlt (abs_le.mpr (hsub hmem))
  refine ⟨B, mkSig w (w + 1), mkSig (w - 1) w, by positivity, mk_pw hsub_f, mk_pw hsub_g,
    fun x ↦ ?_, fun hpe ↦ ?_⟩
  · have hconv_eval : ∀ {a b : ℝ} (hsub : Icc a b ⊆ Icc (-B) B),
        Complex.exp (2 * Real.pi * Complex.I * w * x) *
            (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              modulateFun (-w) (mkSig a b : ℝ → ℂ)) x =
          ∫ ξ in Icc a b, gaussianWindow (ξ - w) *
            Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
      intro a b hsub
      rw [mul_exp_conv_gaussianWindow_modulateFun_eq_integral (mk_pw hsub) w x,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ((hmkHat a b).mono fun ξ hξ ↦ ?_)
      by_cases hmem : ξ ∈ Icc a b
      · rw [Set.indicator_of_mem (hsub hmem), Set.indicator_of_mem hmem, hξ,
          Set.indicator_of_mem hmem, mul_one]
      · rw [Set.indicator_of_notMem hmem]
        by_cases hmemB : ξ ∈ Icc (-B) B
        · rw [Set.indicator_of_mem hmemB, hξ, Set.indicator_of_notMem hmem, mul_zero, zero_mul]
        · rw [Set.indicator_of_notMem hmemB]
    have hstar_eq :
        ∫ ξ in Icc (w - 1) w, gaussianWindow (ξ - w) *
            Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((2 * w : ℝ) : ℂ) * (x : ℂ)) *
            star (∫ ξ in Icc w (w + 1), gaussianWindow (ξ - w) *
              Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) := by
      rw [Complex.star_def, ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm,
        ← integral_const_mul, ← integral_indicator measurableSet_Icc,
        ← integral_indicator measurableSet_Icc,
        ← MeasureTheory.integral_sub_left_eq_self _ (volume : Measure ℝ) (2 * w)]
      refine integral_congr_ae (.of_forall fun η ↦ ?_); dsimp only
      by_cases hη : η ∈ Icc w (w + 1)
      · have h2w : 2 * w - η ∈ Icc (w - 1) w := by rw [mem_Icc] at hη ⊢; constructor <;> linarith
        rw [Set.indicator_of_mem h2w, Set.indicator_of_mem hη,
          show gaussianWindow (2 * w - η - w) = gaussianWindow (η - w) by
            rw [show 2 * w - η - w = -(η - w) by ring, gaussianWindow_neg]]
        simp only [Complex.conjCLE_apply, map_mul, ← Complex.star_def, star_gaussianWindow]
        rw [Complex.star_def, ← Complex.exp_conj, mul_left_comm, ← Complex.exp_add]
        congr 2; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      · rw [Set.indicator_of_notMem (fun h ↦ hη (by rw [mem_Icc] at h ⊢; constructor <;> linarith)),
          Set.indicator_of_notMem hη]
    have heq_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * w * x) *
            (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              modulateFun (-w) (mkSig w (w + 1) : ℝ → ℂ)) x‖ =
        ‖Complex.exp (2 * Real.pi * Complex.I * w * x) *
            (gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              modulateFun (-w) (mkSig (w - 1) w : ℝ → ℂ)) x‖ := by
      rw [hconv_eval hsub_f, hconv_eval hsub_g, hstar_eq, norm_mul, norm_star,
        norm_exp_two_pi_I_real, one_mul]
    simpa only [norm_mul, norm_exp_two_pi_I_real, one_mul] using heq_norm
  · obtain ⟨θ, hθ⟩ := (lpPhaseEquiv_iff_ae_phaseEquiv _ _).mp
      ((lpPhaseEquiv_fourierTransform_iff _ _).mpr hpe)
    have hae_eq : (Icc w (w + 1)).indicator (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume]
        fun ξ : ℝ ↦ Complex.exp (Complex.I * θ) *
          (Icc (w - 1) w).indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ := by
      filter_upwards [hmkHat w (w + 1), hmkHat (w - 1) w, hθ] with ξ h1 h2 h3; rw [← h1, h3, h2]
    have hnull : volume (Ioo w (w + 1)) = 0 :=
      measure_mono_null (fun ξ hξ ↦ by
        change (Icc w (w + 1)).indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ ≠
          Complex.exp (Complex.I * θ) * (Icc (w - 1) w).indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ
        have hnot : ξ ∉ Icc (w - 1) w := fun h ↦ not_le_of_gt hξ.1 h.2
        rw [Set.indicator_of_mem (Ioo_subset_Icc_self hξ), Set.indicator_of_notMem hnot, mul_zero]
        exact one_ne_zero) (ae_iff.mp hae_eq)
    exact (isOpen_Ioo.measure_pos (volume : Measure ℝ) ⟨w + 1 / 2, by constructor <;> linarith⟩).ne'
      hnull

/-- **Positive witness** for two-bin Gaussian phase retrieval: there exist distinct nonzero signals
`f, g ∈ PW²_1` with `LpPhaseEquiv f g` whose Gaussian convolution magnitudes coincide for every
frequency bin `w : ℝ` and every point `x : ℝ`. -/
theorem exists_nonzero_lpPhaseEquiv_gaussian_two_bin :
    ∃ f g : Lp ℂ 2 (volume : Measure ℝ),
      f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g ∧ Lp.IsPaleyWiener 1 f ∧ Lp.IsPaleyWiener 1 g ∧
      LpPhaseEquiv f g ∧
      ∀ (w x : ℝ),
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) (f : ℝ → ℂ)) x‖ =
        ‖(gaussianWindow ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            modulateFun (-w) (g : ℝ → ℂ)) x‖ := by
  obtain ⟨f, hf_ne, hf_pw⟩ := MeasureTheory.exists_nonzero_lp_isPaleyWiener zero_lt_one
  refine ⟨f, Complex.I • f, hf_ne, smul_ne_zero Complex.I_ne_zero hf_ne, ?_, hf_pw,
    hf_pw.smul Complex.I, lpPhaseEquiv_iff.mpr ⟨-(Real.pi / 2), ?_⟩, fun w x ↦ ?_⟩
  · intro heq
    have hsub : ((1 : ℂ) - Complex.I) • f = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hsub with hc | hf0
    · have him := congrArg Complex.im hc; simp at him
    · exact hf_ne hf0
  · rw [smul_smul,
      show Complex.I * ↑(-(Real.pi / 2) : ℝ) = -((Real.pi / 2 : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  · rw [conv_gaussian_modulate_smul, norm_mul, Complex.norm_I, one_mul]

end Gabor
