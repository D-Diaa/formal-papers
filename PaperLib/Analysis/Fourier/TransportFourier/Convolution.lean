module

public import PaperLib.Analysis.Fourier.TransportFourier.Transform

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Transport Convolution, Multiplier Realization, and Paley--Wiener Inversion

Building on `PaperLib.MeasureTheory.transportHaarMeasure`
(`PaperLib.Analysis.Fourier.TransportFourier.Basic`) and
`PaperLib.MeasureTheory.transportFourierₗᵢ`, `PaperLib.MeasureTheory.transportMeasureFourier`, and
`PaperLib.MeasureTheory.transportPaleyWiener`
(`PaperLib.Analysis.Fourier.TransportFourier.Transform`), this module develops the transport
convolution
$(P *_\rho f)(x) = \int_0^\infty f(x \odot_\rho z^{-1_\rho})\,(\rho^{-1})'(z)\,dP(z)$ on
$(0, \infty)$:

- Pointwise transport convolution `PaperLib.MeasureTheory.transportConv` with Dirac specialization,
  equal-mitosis dilation formula $(2 \cdot f(2x))$, and Haar-measure density representation.
- The log-domain kernel pushforward `PaperLib.MeasureTheory.transportKernelPushforward`,
  identifying the weighted pullback $\Pi_{\rho, s}(P *_\rho f)$ with Euclidean convolution against
  `transportKernelPushforward ρ s P` and $\mathcal{F}_{\rho, s}(P)$ with its Euclidean Fourier
  transform.
- Bounded $L^2(\mathbb{R})$ convolution by finite Borel measures
  (`PaperLib.MeasureTheory.convMeasureLp`) and conjugation by $\Pi_{\rho, s}$ to define the
  bounded linear operator `PaperLib.MeasureTheory.transportConvCLM` on $L^2_{\rho, s}$, proving its
  operator norm bound, almost-everywhere agreement with `transportConv`, and identification with
  the transport Fourier multiplier of symbol $\mathcal{F}_{\rho, s}(P)$.
- Bounded invertibility of $k \cdot C_{\rho, s}(P) - I$ on Paley--Wiener subspaces
  $PW_{\rho, s}(U)$ (`PaperLib.MeasureTheory.transportConvSubIdPWEquiv`) whenever
  $|k \mathcal{F}_{\rho, s}(P)(\xi) - 1| \ge M > 0$ almost everywhere on $U$, together with
  non-vacuity and critical sharpness witnesses for the equal-mitosis kernel at $s = 0$ and
  $s = 2 / \pi$.

## Main declarations

- `PaperLib.MeasureTheory.transportConv`: pointwise transport convolution of `f : ℝ → F` against a
  Borel measure `P` on `(0, ∞)`.
- `PaperLib.MeasureTheory.transportKernelPushforward`: pushforward of
  $w_{\rho, s}(z)\,dP(z)|_{(0, \infty)}$ along $\rho^{-1}$.
- `PaperLib.MeasureTheory.convMeasureLp`: bounded linear convolution operator on
  `Lp F 2 volume` for a finite Borel measure `ν`.
- `PaperLib.MeasureTheory.transportConvCLM`: bounded linear transport convolution operator on
  `Lp F 2 (transportWeightedMeasure ρ s)`.
- `PaperLib.MeasureTheory.transportConvSubIdCLM`, `PaperLib.MeasureTheory.transportConvSubIdPW`,
  `PaperLib.MeasureTheory.transportConvSubIdPWEquiv`: restriction and bounded inversion of
  $k \cdot C_{\rho, s}(P) - I$ on `transportPaleyWiener F ρ s U`.
- `PaperLib.MeasureTheory.equalMitosisZeroSubIdPWEquiv`,
  `PaperLib.MeasureTheory.not_lower_bound_equalMitosis_critical`: non-vacuity and critical
  sharpness witnesses under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set Real Complex
open scoped Topology FourierTransform ENNReal InnerProductSpace ComplexConjugate SchwartzMap

namespace PaperLib.MeasureTheory

/-! ### Pointwise transport convolution on `(0, ∞)` -/

section PointwiseConv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise transport convolution
$(P *_\rho f)(x) = \int_0^\infty f(x \odot_\rho z^{-1_\rho})\,(\rho^{-1})'(z)\,dP(z)$. -/
noncomputable def transportConv (ρ : TransportOrderIso) (P : Measure ℝ) (f : ℝ → F) (x : ℝ) : F :=
  ∫ z : ℝ in Set.Ioi 0, deriv ρ.invFun z • f (ρ.op x (ρ.invOp z)) ∂P

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportConv`. -/
theorem transportConv_def (ρ : TransportOrderIso) (P : Measure ℝ) (f : ℝ → F) (x : ℝ) :
    transportConv ρ P f x =
      ∫ z : ℝ in Set.Ioi 0, deriv ρ.invFun z • f (ρ.op x (ρ.invOp z)) ∂P :=
  by rfl

/-- Evaluation of `transportConv` against a Dirac measure `Measure.dirac a` with `0 < a`. -/
@[simp]
theorem transportConv_dirac (ρ : TransportOrderIso) [CompleteSpace F] {a : ℝ} (ha : 0 < a)
    (f : ℝ → F) (x : ℝ) :
    transportConv ρ (Measure.dirac a) f x = deriv ρ.invFun a • f (ρ.op x (ρ.invOp a)) := by
  rw [transportConv_def, restrict_dirac' measurableSet_Ioi,
    ite_eq_left_iff.2 fun h ↦ absurd (show a ∈ Set.Ioi 0 from ha) h, integral_dirac]

/-- Equal-mitosis specialization: for $\rho = \exp$, $P = \delta_{1/2}$, and $x > 0$,
$(P *_{\exp} f)(x) = 2 \cdot f(2x)$. -/
theorem transportConv_exp_dirac_half [CompleteSpace F] (f : ℝ → F) {x : ℝ} (hx : 0 < x) :
    transportConv TransportOrderIso.exp (Measure.dirac (1 / 2)) f x = (2 : ℝ) • f (2 * x) := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  rw [transportConv_dirac TransportOrderIso.exp ha, TransportOrderIso.exp_invOp ha,
    TransportOrderIso.exp_invFun_eq, Real.deriv_log, one_div, inv_inv,
    TransportOrderIso.exp_op hx (by norm_num : (0 : ℝ) < 2), mul_comm x 2]

/-- Density form of `transportConv` against `transportHaarMeasure ρ`: when
$dP(z) = p(z)\,dz|_{(0, \infty)}$ with $p \ge 0$ on $(0, \infty)$,
$(P *_\rho f)(x) = \int_0^\infty p(x \odot_\rho y^{-1_\rho})\,f(y)\,d\mu_\rho(y)$. -/
theorem transportConv_withDensity_Ioi (ρ : TransportOrderIso) {p : ℝ → ℝ}
    (hp_nonneg : ∀ z > 0, 0 ≤ p z) (hp_meas : AEMeasurable p (volume.restrict (Set.Ioi 0)))
    (f : ℝ → F) (x : ℝ) :
    transportConv ρ ((volume.restrict (Set.Ioi 0)).withDensity (fun z ↦ ENNReal.ofReal (p z)))
        f x =
      ∫ y : ℝ, p (ρ.op x (ρ.invOp y)) • f y ∂transportHaarMeasure ρ := by
  have hres :
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun z ↦ ENNReal.ofReal (p z))).restrict (Set.Ioi 0) =
        (volume.restrict (Set.Ioi 0)).withDensity (fun z ↦ ENNReal.ofReal (p z)) := by
    ext A hA
    rw [Measure.restrict_apply hA, withDensity_apply _ (hA.inter measurableSet_Ioi),
      withDensity_apply _ hA, Measure.restrict_restrict (hA.inter measurableSet_Ioi),
      Measure.restrict_restrict hA, Set.inter_assoc, Set.inter_self]
  rw [transportConv_def, hres,
    integral_withDensity_eq_integral_toReal_smul₀ hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (∫ z : ℝ in Set.Ioi 0,
          (ENNReal.ofReal (p z)).toReal • (deriv ρ.invFun z • f (ρ.op x (ρ.invOp z)))) =
        ∫ z : ℝ in Set.Ioi 0, deriv ρ.invFun z • (p z • f (ρ.op x (ρ.invOp z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [ENNReal.toReal_ofReal (hp_nonneg z hz), smul_comm]
  rw [hcongr, integral_Ioi_deriv_invFun_smul_eq ρ (fun z ↦ p z • f (ρ.op x (ρ.invOp z))),
    integral_transportHaar_eq_integral_toFun]
  have hsubst :
      (fun t : ℝ ↦ p (ρ.toFun t) • f (ρ.op x (ρ.invOp (ρ.toFun t)))) =
        fun t : ℝ ↦
          p (ρ.op x (ρ.invOp (ρ.toFun (ρ.invFun x - t)))) • f (ρ.toFun (ρ.invFun x - t)) := by
    ext t
    have h1 : ρ.op x (ρ.invOp (ρ.toFun t)) = ρ.toFun (ρ.invFun x - t) := by
      rw [TransportOrderIso.invOp_toFun, TransportOrderIso.op_def, ρ.left_inv, sub_eq_add_neg]
    have h2 : ρ.op x (ρ.invOp (ρ.toFun (ρ.invFun x - t))) = ρ.toFun t := by
      rw [TransportOrderIso.invOp_toFun, TransportOrderIso.op_def, ρ.left_inv]
      ring_nf
    rw [h1, h2]
  rw [hsubst]
  exact integral_sub_left_eq_self
    (fun u : ℝ ↦ p (ρ.op x (ρ.invOp (ρ.toFun u))) • f (ρ.toFun u)) volume (ρ.invFun x)

end PointwiseConv

/-! ### Log-domain kernel pushforward measure -/

section KernelPushforward

/-- Pushforward of the weighted measure $w_{\rho, s}(z)\,dP(z)|_{(0, \infty)}$ along $\rho^{-1}$
(extended by $0$ outside $(0, \infty)$ so measurability is unconditional). -/
noncomputable def transportKernelPushforward (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ) :
    Measure ℝ :=
  ((P.restrict (Set.Ioi 0)).withDensity
      (fun z : ℝ ↦ ENNReal.ofReal (transportKernelWeight ρ s z))).map
    ((Set.Ioi 0).indicator ρ.invFun)

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportKernelPushforward`. -/
theorem transportKernelPushforward_def (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ) :
    transportKernelPushforward ρ s P =
      ((P.restrict (Set.Ioi 0)).withDensity
          (fun z : ℝ ↦ ENNReal.ofReal (transportKernelWeight ρ s z))).map
        ((Set.Ioi 0).indicator ρ.invFun) :=
  by rfl

private lemma aemeasurable_transportKernelWeight (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ) :
    AEMeasurable (transportKernelWeight ρ s) (P.restrict (Set.Ioi 0)) := by
  have heq : transportKernelWeight ρ s =
      fun z : ℝ ↦ Real.exp (Real.pi * s * ρ.invFun z) * deriv ρ.invFun z :=
    funext (transportKernelWeight_def ρ s)
  have hcont : ContinuousOn
      (fun z : ℝ ↦ Real.exp (Real.pi * s * ρ.invFun z) * deriv ρ.invFun z) (Set.Ioi 0) :=
    (Real.continuous_exp.continuousOn.comp (continuousOn_const.mul ρ.continuousOn_invFun)
      (mapsTo_univ _ _)).mul ρ.continuousOn_deriv_invFun
  rw [heq]
  exact hcont.aemeasurable measurableSet_Ioi

private lemma ae_transportKernelWeight_nonneg (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ) :
    ∀ᵐ z ∂P.restrict (Set.Ioi 0), 0 ≤ transportKernelWeight ρ s z := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact transportKernelWeight_nonneg ρ s hz

/-- Under Condition `\eqref{conditionker}`, `transportKernelPushforward ρ s P` is a finite
Borel measure on `ℝ`. -/
theorem isFiniteMeasure_transportKernelPushforward {ρ : TransportOrderIso} {s : ℝ}
    {P : Measure ℝ} (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) :
    IsFiniteMeasure (transportKernelPushforward ρ s P) := by
  have hfin : IsFiniteMeasure
      ((P.restrict (Set.Ioi 0)).withDensity
        (fun z : ℝ ↦ ENNReal.ofReal (transportKernelWeight ρ s z))) :=
    isFiniteMeasure_withDensity_ofReal hP.hasFiniteIntegral
  rw [transportKernelPushforward_def]
  exact Measure.isFiniteMeasure_map _ _

/-- Total mass of `transportKernelPushforward ρ s P` equals
$\int_0^\infty w_{\rho, s}(z)\,dP(z)$. -/
theorem transportKernelPushforward_real_univ {ρ : TransportOrderIso} {s : ℝ} {P : Measure ℝ}
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) :
    (transportKernelPushforward ρ s P).real Set.univ =
      ∫ z : ℝ in Set.Ioi 0, transportKernelWeight ρ s z ∂P := by
  rw [Measure.real, transportKernelPushforward_def,
    Measure.map_apply ρ.measurable_indicator_invFun MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hP (ae_transportKernelWeight_nonneg ρ s P),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun z hz ↦
      transportKernelWeight_nonneg ρ s hz)]

/-- Identification of `transportMeasureFourier ρ s P` with the Euclidean Fourier transform of
`transportKernelPushforward ρ s P`. -/
theorem transportMeasureFourier_eq_integral_pushforward {ρ : TransportOrderIso} {s : ℝ}
    {P : Measure ℝ} (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (ξ : ℝ) :
    transportMeasureFourier ρ s P ξ =
      ∫ w : ℝ, Complex.exp (-2 * (ξ : ℂ) * Complex.I * Real.pi * (w : ℂ))
        ∂transportKernelPushforward ρ s P := by
  have hcont : Continuous
      (fun w : ℝ ↦ Complex.exp (-2 * (ξ : ℂ) * Complex.I * Real.pi * (w : ℂ))) := by
    fun_prop
  rw [transportKernelPushforward_def,
    integral_map ρ.measurable_indicator_invFun.aemeasurable hcont.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hP.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    transportMeasureFourier_def]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards with z hz
  have hz0 : (0 : ℝ) < z := hz
  rw [ENNReal.toReal_ofReal (transportKernelWeight_nonneg ρ s hz0),
    Set.indicator_of_mem hz0, transportKernelWeight_def, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  refine (Eq.symm ?_)
  calc
    (Complex.exp ((Real.pi * s * ρ.invFun z : ℝ) : ℂ) * ((deriv ρ.invFun z : ℝ) : ℂ)) *
        Complex.exp (-2 * (ξ : ℂ) * Complex.I * Real.pi * (ρ.invFun z : ℂ))
      = (Complex.exp (-2 * (ξ : ℂ) * Complex.I * Real.pi * (ρ.invFun z : ℂ)) *
          Complex.exp ((Real.pi * s * ρ.invFun z : ℝ) : ℂ)) * ((deriv ρ.invFun z : ℝ) : ℂ) := by
          ring
    _ = Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * (ρ.invFun z : ℂ)) *
          ((deriv ρ.invFun z : ℝ) : ℂ) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- Weighted pullback intertwines `transportConv ρ P` with Euclidean additive convolution by
`transportKernelPushforward ρ s P`. -/
theorem transportWeightedPullback_transportConv_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ) {f : ℝ → F}
    (hf : StronglyMeasurable f) (t : ℝ) :
    transportWeightedPullback ρ s (transportConv ρ P f) t =
      ∫ w : ℝ, transportWeightedPullback ρ s f (t - w) ∂transportKernelPushforward ρ s P := by
  have hmeas : StronglyMeasurable (fun w : ℝ ↦ transportWeightedPullback ρ s f (t - w)) := by
    have h1 : Continuous (fun w : ℝ ↦ Real.exp (Real.pi * s * (t - w))) := by fun_prop
    have h2 : Continuous (fun w : ℝ ↦ ρ.toFun (t - w)) :=
      ρ.continuous_toFun.comp (continuous_const.sub continuous_id)
    rw [transportWeightedPullback_def]
    exact h1.stronglyMeasurable.smul (hf.comp_measurable h2.measurable)
  rw [transportKernelPushforward_def,
    integral_map ρ.measurable_indicator_invFun.aemeasurable hmeas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_transportKernelWeight ρ s P).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    transportWeightedPullback_apply, transportConv_def, ← integral_smul]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards with z hz
  have hz0 : (0 : ℝ) < z := hz
  rw [ENNReal.toReal_ofReal (transportKernelWeight_nonneg ρ s hz0),
    Set.indicator_of_mem hz0, transportKernelWeight_def, transportWeightedPullback_apply,
    smul_smul, smul_smul]
  have hop : ρ.op (ρ.toFun t) (ρ.invOp z) = ρ.toFun (t - ρ.invFun z) := by
    rw [TransportOrderIso.op_def, ρ.left_inv, TransportOrderIso.invFun_invOp, sub_eq_add_neg]
  rw [hop]
  congr 1
  calc
    Real.exp (Real.pi * s * t) * deriv ρ.invFun z
      = (Real.exp (Real.pi * s * ρ.invFun z) * Real.exp (Real.pi * s * (t - ρ.invFun z))) *
          deriv ρ.invFun z := by
          rw [← Real.exp_add]
          congr 2
          ring
    _ = Real.exp (Real.pi * s * ρ.invFun z) * deriv ρ.invFun z *
          Real.exp (Real.pi * s * (t - ρ.invFun z)) := by ring

end KernelPushforward

/-! ### Bounded `L^2` measure convolution and transport convolution operator -/

section MeasureConvL2

private lemma ae_sub_ae_eq {F : Type*} [NormedAddCommGroup F] (ν : Measure ℝ) [IsFiniteMeasure ν]
    {u₁ u₂ : ℝ → F} (hu₁ : StronglyMeasurable u₁) (hu₂ : StronglyMeasurable u₂)
    (h_ae : u₁ =ᵐ[volume] u₂) :
    ∀ᵐ t ∂(volume : Measure ℝ), (fun w : ℝ ↦ u₁ (t - w)) =ᵐ[ν] fun w : ℝ ↦ u₂ (t - w) := by
  let S : Set ℝ := {x : ℝ | u₁ x ≠ u₂ x}
  have hS_meas : MeasurableSet S := (hu₁.measurableSet_eq_fun hu₂).compl
  have hS_zero : volume S = 0 := ae_iff.1 h_ae
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ S.indicator (1 : ℝ → ℝ≥0∞) (p.1 - p.2)) :=
    (measurable_const.indicator hS_meas).comp (measurable_fst.sub measurable_snd)
  have hprod_zero : (∫⁻ t : ℝ, ∫⁻ w : ℝ, S.indicator (1 : ℝ → ℝ≥0∞) (t - w) ∂ν) = 0 := by
    rw [← lintegral_prod _ hf_meas.aemeasurable, lintegral_prod_symm _ hf_meas.aemeasurable]
    have hinner : ∀ w : ℝ, (∫⁻ t : ℝ, S.indicator (1 : ℝ → ℝ≥0∞) (t - w) ∂volume) = 0 := by
      intro w
      rw [lintegral_sub_right_eq_self (S.indicator (1 : ℝ → ℝ≥0∞)) w,
        lintegral_indicator_one hS_meas, hS_zero]
    simp_rw [hinner]
    simp
  have hae_t : ∀ᵐ t ∂(volume : Measure ℝ),
      (∫⁻ w : ℝ, S.indicator (1 : ℝ → ℝ≥0∞) (t - w) ∂ν) = 0 :=
    (lintegral_eq_zero_iff (hf_meas.lintegral_prod_right')).1 hprod_zero
  filter_upwards [hae_t] with t ht
  have hf_t : Measurable (fun w : ℝ ↦ S.indicator (1 : ℝ → ℝ≥0∞) (t - w)) :=
    (measurable_const.indicator hS_meas).comp (measurable_const.sub measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hf_t).1 ht] with w hw
  by_contra hne
  have hmem : t - w ∈ S := hne
  rw [Set.indicator_of_mem hmem, Pi.one_apply] at hw
  exact one_ne_zero hw

private lemma lintegral_norm_sub_sq_prod {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : Lp F 2 (volume : Measure ℝ)) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖(g : ℝ → F) (p.1 - p.2)‖ ^ 2) ∂(volume.prod ν)) =
      ENNReal.ofReal (‖g‖ ^ 2) * ν Set.univ := by
  have hg_meas : StronglyMeasurable (g : ℝ → F) := Lp.stronglyMeasurable g
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖(g : ℝ → F) (p.1 - p.2)‖ ^ 2)) :=
    ((hg_meas.comp_measurable (measurable_fst.sub measurable_snd)).norm.pow
      2).measurable.ennreal_ofReal
  have hinner : ∀ w : ℝ,
      (∫⁻ t : ℝ, ENNReal.ofReal (‖(g : ℝ → F) (t - w)‖ ^ 2) ∂volume) =
        ENNReal.ofReal (‖g‖ ^ 2) := by
    intro w
    have hshift :
        (∫⁻ t : ℝ, ENNReal.ofReal (‖(g : ℝ → F) (t - w)‖ ^ 2) ∂volume) =
          ∫⁻ t : ℝ, ENNReal.ofReal (‖(g : ℝ → F) t‖ ^ 2) ∂volume :=
      lintegral_sub_right_eq_self (fun t : ℝ ↦ ENNReal.ofReal (‖(g : ℝ → F) t‖ ^ 2)) w
    have hg_sq : Integrable (fun t : ℝ ↦ ‖(g : ℝ → F) t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).1 (Lp.memLp g)
    have hnorm : (∫ t : ℝ, ‖(g : ℝ → F) t‖ ^ 2) = ‖g‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner g g)]
      exact integral_congr_ae (ae_of_all _ fun t ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (g t)).symm)
    rw [hshift,
      ← ofReal_integral_eq_lintegral_ofReal hg_sq (ae_of_all _ fun _ ↦ sq_nonneg _), hnorm]
  rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
  simp_rw [hinner]
  rw [lintegral_const]

private lemma integrable_norm_sub_sq_prod {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : Lp F 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦ ‖(g : ℝ → F) (p.1 - p.2)‖ ^ 2) (volume.prod ν) := by
  have hg_meas : StronglyMeasurable (g : ℝ → F) := Lp.stronglyMeasurable g
  refine ⟨((hg_meas.comp_measurable
    (measurable_fst.sub measurable_snd)).norm.pow 2).aestronglyMeasurable, ?_⟩
  have hnorm_eq :
      (∫⁻ p : ℝ × ℝ, ‖‖(g : ℝ → F) (p.1 - p.2)‖ ^ 2‖ₑ ∂(volume.prod ν)) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖(g : ℝ → F) (p.1 - p.2)‖ ^ 2) ∂(volume.prod ν) := by
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [HasFiniteIntegral, hnorm_eq, lintegral_norm_sub_sq_prod ν g]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)

private lemma cauchy_schwarz_finite_measure (ν : Measure ℝ) [IsFiniteMeasure ν] {u : ℝ → ℝ}
    (hu : Integrable (fun w : ℝ ↦ u w ^ 2) ν) (hu_meas : AEStronglyMeasurable u ν) :
    Integrable u ν ∧ (∫ w : ℝ, u w ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ w : ℝ, u w ^ 2 ∂ν := by
  have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const 1
  have hint_u : Integrable u ν := by
    refine (hint1.add hu).mono' hu_meas (ae_of_all _ fun w ↦ ?_)
    rw [Pi.add_apply]
    nlinarith [norm_nonneg (u w), Real.norm_eq_abs (u w), sq_abs (u w)]
  refine ⟨hint_u, ?_⟩
  by_cases hν : ν.real Set.univ = 0
  · have hν0 : ν = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hν
      rcases hν with h0 | htop
      · exact Measure.measure_univ_eq_zero.1 h0
      · exact absurd htop (measure_ne_top ν Set.univ)
    simp [hν0]
  · have hpos : 0 < ν.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hν)
    let c : ℝ := (∫ w : ℝ, u w ∂ν) / ν.real Set.univ
    have hnonneg : 0 ≤ ∫ w : ℝ, (u w - c) ^ 2 ∂ν :=
      integral_nonneg fun w ↦ sq_nonneg _
    have hlin : Integrable (fun w : ℝ ↦ 2 * c * u w) ν := hint_u.const_mul (2 * c)
    have hsub_int : Integrable (fun w : ℝ ↦ u w ^ 2 - 2 * c * u w) ν := hu.sub hlin
    have hconst : Integrable (fun _ : ℝ ↦ c ^ 2) ν := integrable_const (c ^ 2)
    have hexpand :
        (∫ w : ℝ, (u w - c) ^ 2 ∂ν) =
          (∫ w : ℝ, u w ^ 2 ∂ν) - 2 * c * (∫ w : ℝ, u w ∂ν) + c ^ 2 * ν.real Set.univ := by
      have h1 : (fun w : ℝ ↦ (u w - c) ^ 2) =
          fun w : ℝ ↦ u w ^ 2 - 2 * c * u w + c ^ 2 := by
        ext w; ring
      rw [h1, integral_add hsub_int hconst, integral_sub hu hlin, integral_const_mul,
        integral_const, smul_eq_mul, mul_comm (ν.real Set.univ)]
    have hc_mul : c * ν.real Set.univ = ∫ w : ℝ, u w ∂ν := div_mul_cancel₀ _ hν
    have hquad : 0 ≤ (∫ w : ℝ, u w ^ 2 ∂ν) - (∫ w : ℝ, u w ∂ν) * c := by
      have hc2 : c ^ 2 * ν.real Set.univ = (∫ w : ℝ, u w ∂ν) * c := by
        calc
          c ^ 2 * ν.real Set.univ = c * (c * ν.real Set.univ) := by ring
          _ = c * (∫ w : ℝ, u w ∂ν) := by rw [hc_mul]
          _ = (∫ w : ℝ, u w ∂ν) * c := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hquad hpos.le
    rw [sub_mul, mul_assoc, hc_mul, zero_mul] at hmul
    linarith

private lemma integrable_sub_of_integrable_norm_sq {F : Type*} [NormedAddCommGroup F]
    (ν : Measure ℝ) [IsFiniteMeasure ν] {u : ℝ → F} (hu_meas : StronglyMeasurable u) (t : ℝ)
    (ht : Integrable (fun w : ℝ ↦ ‖u (t - w)‖ ^ 2) ν) :
    Integrable (fun w : ℝ ↦ u (t - w)) ν := by
  have hm : StronglyMeasurable (fun w : ℝ ↦ u (t - w)) :=
    hu_meas.comp_measurable (measurable_const.sub measurable_id)
  have hcs := cauchy_schwarz_finite_measure ν ht hm.norm.aestronglyMeasurable
  exact (integrable_norm_iff hm.aestronglyMeasurable).1 hcs.1

private lemma memLp_convMeasure_aux {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (g : Lp F 2 (volume : Measure ℝ)) :
    ∃ hmem : MemLp (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν) 2 volume,
      ‖hmem.toLp (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν)‖ ≤ ν.real Set.univ * ‖g‖ := by
  have hg_meas : StronglyMeasurable (g : ℝ → F) := Lp.stronglyMeasurable g
  have hprod_meas : StronglyMeasurable (fun p : ℝ × ℝ ↦ (g : ℝ → F) (p.1 - p.2)) :=
    hg_meas.comp_measurable (measurable_fst.sub measurable_snd)
  have hconv_meas : StronglyMeasurable (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν) :=
    hprod_meas.integral_prod_right'
  have hprod_sq : Integrable (fun p : ℝ × ℝ ↦ ‖(g : ℝ → F) (p.1 - p.2)‖ ^ 2) (volume.prod ν) :=
    integrable_norm_sub_sq_prod ν g
  have hae_sq : ∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun w : ℝ ↦ ‖(g : ℝ → F) (t - w)‖ ^ 2) ν :=
    hprod_sq.prod_right_ae
  have hright_int : Integrable (fun t : ℝ ↦ ∫ w : ℝ, ‖(g : ℝ → F) (t - w)‖ ^ 2 ∂ν) volume :=
    hprod_sq.integral_prod_left
  have hright_eval :
      (∫ t : ℝ, ∫ w : ℝ, ‖(g : ℝ → F) (t - w)‖ ^ 2 ∂ν) = ν.real Set.univ * ‖g‖ ^ 2 := by
    rw [integral_integral_swap hprod_sq]
    have hinner : ∀ w : ℝ, (∫ t : ℝ, ‖(g : ℝ → F) (t - w)‖ ^ 2) = ‖g‖ ^ 2 := by
      intro w
      rw [integral_sub_right_eq_self (fun t : ℝ ↦ ‖(g : ℝ → F) t‖ ^ 2) w,
        ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner g g)]
      exact integral_congr_ae (ae_of_all _ fun t ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (g t)).symm)
    simp_rw [hinner]
    rw [integral_const, smul_eq_mul]
  have hpt_bound : ∀ᵐ t ∂(volume : Measure ℝ),
      ‖∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν‖ ^ 2 ≤
        ν.real Set.univ * ∫ w : ℝ, ‖(g : ℝ → F) (t - w)‖ ^ 2 ∂ν := by
    filter_upwards [hae_sq] with t ht
    have hcs := cauchy_schwarz_finite_measure ν ht
      ((hg_meas.comp_measurable (measurable_const.sub measurable_id)).norm.aestronglyMeasurable)
    have hnorm_le : ‖∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν‖ ≤ ∫ w : ℝ, ‖(g : ℝ → F) (t - w)‖ ∂ν :=
      norm_integral_le_integral_norm _
    calc
      ‖∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν‖ ^ 2
        ≤ (∫ w : ℝ, ‖(g : ℝ → F) (t - w)‖ ∂ν) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ ν.real Set.univ * ∫ w : ℝ, ‖(g : ℝ → F) (t - w)‖ ^ 2 ∂ν := hcs.2
  have hconv_sq : Integrable (fun t : ℝ ↦ ‖∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν‖ ^ 2) volume := by
    refine (hright_int.const_mul (ν.real Set.univ)).mono'
      (hconv_meas.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hpt_bound] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  have hmem : MemLp (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hconv_meas.aestronglyMeasurable).2 hconv_sq
  have hint_le :
      (∫ t : ℝ, ‖∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν‖ ^ 2) ≤ (ν.real Set.univ * ‖g‖) ^ 2 := by
    calc
      (∫ t : ℝ, ‖∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν‖ ^ 2)
        ≤ ∫ t : ℝ, ν.real Set.univ * ∫ w : ℝ, ‖(g : ℝ → F) (t - w)‖ ^ 2 ∂ν :=
            integral_mono_ae hconv_sq (hright_int.const_mul _) hpt_bound
      _ = ν.real Set.univ * (ν.real Set.univ * ‖g‖ ^ 2) := by
            rw [integral_const_mul, hright_eval]
      _ = (ν.real Set.univ * ‖g‖) ^ 2 := by ring
  refine ⟨hmem, ?_⟩
  have hsq_eq : ‖hmem.toLp (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν)‖ ^ 2 =
      ∫ t : ℝ, ‖∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hν_nonneg : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (hmem.toLp (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν)),
    mul_nonneg hν_nonneg (norm_nonneg g)]

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Bounded linear additive convolution operator $g \mapsto (t \mapsto \int g(t - w)\,d\nu(w))$
on `Lp F 2 (volume : Measure ℝ)` for a finite Borel measure `ν`. -/
noncomputable def convMeasureLp (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_convMeasure_aux ν g).choose.toLp
        (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν)
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        have hadd_ae := ae_sub_ae_eq ν (Lp.stronglyMeasurable (g₁ + g₂))
          ((Lp.stronglyMeasurable g₁).add (Lp.stronglyMeasurable g₂)) (Lp.coeFn_add g₁ g₂)
        filter_upwards [(memLp_convMeasure_aux ν (g₁ + g₂)).choose.coeFn_toLp,
          (memLp_convMeasure_aux ν g₁).choose.coeFn_toLp,
          (memLp_convMeasure_aux ν g₂).choose.coeFn_toLp,
          Lp.coeFn_add ((memLp_convMeasure_aux ν g₁).choose.toLp
              (fun t : ℝ ↦ ∫ w : ℝ, (g₁ : ℝ → F) (t - w) ∂ν))
            ((memLp_convMeasure_aux ν g₂).choose.toLp
              (fun t : ℝ ↦ ∫ w : ℝ, (g₂ : ℝ → F) (t - w) ∂ν)),
          (integrable_norm_sub_sq_prod ν g₁).prod_right_ae,
          (integrable_norm_sub_sq_prod ν g₂).prod_right_ae,
          hadd_ae] with t h12 h1 h2 hlp_add hsq₁ hsq₂ hsub
        have hsub' :
            (fun w : ℝ ↦ ((g₁ + g₂ : Lp F 2 volume) : ℝ → F) (t - w)) =ᵐ[ν]
              fun w : ℝ ↦ (g₁ : ℝ → F) (t - w) + (g₂ : ℝ → F) (t - w) := hsub
        rw [h12, hlp_add, Pi.add_apply, h1, h2, integral_congr_ae hsub',
          integral_add (integrable_sub_of_integrable_norm_sq ν (Lp.stronglyMeasurable g₁) t hsq₁)
            (integrable_sub_of_integrable_norm_sq ν (Lp.stronglyMeasurable g₂) t hsq₂)]
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        have hsmul_ae := ae_sub_ae_eq ν (Lp.stronglyMeasurable (c • g))
          ((Lp.stronglyMeasurable g).const_smul c) (Lp.coeFn_smul c g)
        filter_upwards [(memLp_convMeasure_aux ν (c • g)).choose.coeFn_toLp,
          (memLp_convMeasure_aux ν g).choose.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_convMeasure_aux ν g).choose.toLp
            (fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν)),
          hsmul_ae] with t hcg hg hlp_smul hsub
        have hsub' :
            (fun w : ℝ ↦ ((c • g : Lp F 2 volume) : ℝ → F) (t - w)) =ᵐ[ν]
              fun w : ℝ ↦ c • (g : ℝ → F) (t - w) := hsub
        dsimp only [RingHom.id_apply]
        rw [hcg, hlp_smul]
        rw [Pi.smul_apply, hg, integral_congr_ae hsub', integral_smul] }
    (ν.real Set.univ)
    (fun g ↦ (memLp_convMeasure_aux ν g).choose_spec)

variable {F}

omit [CompleteSpace F] in
/-- Operator norm bound `‖convMeasureLp F ν g‖ ≤ ν.real Set.univ * ‖g‖`. -/
theorem norm_convMeasureLp_apply_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : Lp F 2 (volume : Measure ℝ)) :
    ‖convMeasureLp F ν g‖ ≤ ν.real Set.univ * ‖g‖ :=
  (ContinuousLinearMap.le_opNorm (convMeasureLp F ν) g).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _) (norm_nonneg g))

omit [CompleteSpace F] in
/-- Almost-everywhere pointwise representation of `convMeasureLp F ν g`. -/
theorem coeFn_convMeasureLp (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : Lp F 2 (volume : Measure ℝ)) :
    (convMeasureLp F ν g : ℝ → F) =ᵐ[volume]
      fun t : ℝ ↦ ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν :=
  (memLp_convMeasure_aux ν g).choose.coeFn_toLp

private lemma norm_fourierChar_coe (x : ℝ) : ‖(Real.fourierChar x : ℂ)‖ = 1 := by
  rw [Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I]

private lemma fourierChar_neg_inner_eq (w ξ : ℝ) :
    (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ) =
      Complex.exp (((-2 * Real.pi * w * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [Real.fourierChar_apply, Real.inner_apply]
  congr 1
  push_cast
  ring

/-- On the Fourier side, `convMeasureLp F ν` acts by multiplication with the Fourier transform of
`ν`. -/
theorem fourierTransformₗᵢ_convMeasureLp (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : Lp F 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ F (convMeasureLp F ν g) : ℝ → F) =ᵐ[volume]
      fun ξ : ℝ ↦
        (∫ w : ℝ, (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ) ∂ν) •
          (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F) ξ := by
  let m : ℝ → ℂ := fun ξ ↦ ∫ w : ℝ, (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ) ∂ν
  have hm_eq :
      m = fun ξ : ℝ ↦ ∫ w : ℝ, Complex.exp (((-2 * Real.pi * w * ξ : ℝ) : ℂ) * I) ∂ν := by
    ext ξ
    exact integral_congr_ae (ae_of_all _ fun w ↦ fourierChar_neg_inner_eq w ξ)
  have hm_cont : Continuous m := by
    rw [hm_eq]
    refine continuous_of_dominated
      (F := fun ξ w : ℝ ↦ Complex.exp (((-2 * Real.pi * w * ξ : ℝ) : ℂ) * I))
      (fun ξ ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun _ ↦ Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const))
  have hm_bound : ∀ ξ : ℝ, ‖m ξ‖ ≤ ν.real Set.univ := fun ξ ↦ by
    calc
      ‖m ξ‖ ≤ ∫ w : ℝ, ‖(Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ)‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ = ∫ _ : ℝ, (1 : ℝ) ∂ν :=
          integral_congr_ae (ae_of_all _ fun _ ↦ norm_fourierChar_coe _)
      _ = ν.real Set.univ := by simp
  have hrhs_mem :
      MemLp (fun ξ : ℝ ↦ m ξ • (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F) ξ) 2 volume := by
    refine ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ F g)).norm.const_mul (ν.real Set.univ)).mono'
      (hm_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hm_bound ξ) (norm_nonneg _)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (Lp.fourierTransformₗᵢ ℝ F (convMeasureLp F ν g))
    (hrhs_mem.locallyIntegrable one_le_two) fun φ ↦ ?_
  have hLHS_td :
      ((Lp.fourierTransformₗᵢ ℝ F (convMeasureLp F ν g) : Lp F 2 volume) : 𝓢'(ℝ, F)) φ =
        ∫ t : ℝ, (𝓕 φ) t • ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν := by
    change ((𝓕 (convMeasureLp F ν g) : Lp F 2 volume) : 𝓢'(ℝ, F)) φ = _
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_convMeasureLp ν g] with t ht
    rw [ht]
  have hjoint₁ :
      Integrable (fun p : ℝ × ℝ ↦ (𝓕 φ) p.1 • (g : ℝ → F) (p.1 - p.2)) (volume.prod ν) := by
    have hFφ_sq_vol : Integrable (fun t : ℝ ↦ ‖(𝓕 φ) t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (𝓕 φ).continuous.aestronglyMeasurable).1
        ((𝓕 φ).memLp 2)
    have hFφ_sq : Integrable (fun p : ℝ × ℝ ↦ ‖(𝓕 φ) p.1‖ ^ 2) (volume.prod ν) :=
      hFφ_sq_vol.comp_fst ν
    have hg_sq : Integrable (fun p : ℝ × ℝ ↦ ‖(g : ℝ → F) (p.1 - p.2)‖ ^ 2) (volume.prod ν) :=
      integrable_norm_sub_sq_prod ν g
    have hm₁ : StronglyMeasurable (fun p : ℝ × ℝ ↦ (𝓕 φ) p.1 • (g : ℝ → F) (p.1 - p.2)) :=
      ((𝓕 φ).continuous.comp continuous_fst).stronglyMeasurable.smul
        ((Lp.stronglyMeasurable g).comp_measurable (measurable_fst.sub measurable_snd))
    refine (hFφ_sq.add hg_sq).mono' hm₁.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Pi.add_apply, norm_smul]
    nlinarith [norm_nonneg ((𝓕 φ) p.1), norm_nonneg ((g : ℝ → F) (p.1 - p.2)),
      sq_nonneg (‖(𝓕 φ) p.1‖ - ‖(g : ℝ → F) (p.1 - p.2)‖)]
  have hjoint₁' :
      Integrable (Function.uncurry fun t w : ℝ ↦ (𝓕 φ) t • (g : ℝ → F) (t - w))
        (volume.prod ν) := hjoint₁
  have hLHS_swap := integral_integral_swap hjoint₁'
  have h1 : (fun t : ℝ ↦ (𝓕 φ) t • ∫ w : ℝ, (g : ℝ → F) (t - w) ∂ν) =
      fun t : ℝ ↦ ∫ w : ℝ, (𝓕 φ) t • (g : ℝ → F) (t - w) ∂ν := by
    ext t
    exact (integral_smul ((𝓕 φ) t) (fun w : ℝ ↦ (g : ℝ → F) (t - w))).symm
  have hinner_w : ∀ w : ℝ,
      (∫ t : ℝ, (𝓕 φ) t • (g : ℝ → F) (t - w)) =
        ∫ ξ : ℝ, (Real.fourierChar (-⟪w, ξ⟫_ℝ) * φ ξ) •
          (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F) ξ := by
    intro w
    let L : ℝ →L[ℝ] ℝ := (-2 * Real.pi * w) • ContinuousLinearMap.id ℝ ℝ
    have hw_eq : (fun ξ : ℝ ↦ (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp ((L ξ : ℝ) * Complex.I) := by
      ext ξ
      rw [Real.fourierChar_apply, Real.inner_apply]
      congr 1
      simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      push_cast
      ring
    have hw_temp : (fun ξ : ℝ ↦ (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ)).HasTemperateGrowth := by
      rw [hw_eq]
      exact Complex.hasTemperateGrowth_exp_mul_I.comp L.hasTemperateGrowth
    let ψ : 𝓢(ℝ, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ)) φ
    have hFψ : ∀ u : ℝ, (𝓕 ψ) u = (𝓕 φ) (u + w) := fun u ↦ by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply hw_temp]
      change (Real.fourierChar (-⟪ξ, u⟫_ℝ) : ℂ) *
          ((Real.fourierChar (-⟪w, ξ⟫_ℝ) : ℂ) * φ ξ) =
        (Real.fourierChar (-⟪ξ, u + w⟫_ℝ) : ℂ) * φ ξ
      rw [fourierChar_neg_inner_eq, fourierChar_neg_inner_eq, fourierChar_neg_inner_eq,
        ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hshift :
        (∫ t : ℝ, (𝓕 φ) t • (g : ℝ → F) (t - w)) =
          ∫ u : ℝ, (𝓕 φ) (u + w) • (g : ℝ → F) u := by
      have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ ↦ (𝓕 φ) (u + w) • (g : ℝ → F) u) w
      simpa only [sub_add_cancel] using hsub
    rw [hshift]
    have hcongr_u :
        (∫ u : ℝ, (𝓕 φ) (u + w) • (g : ℝ → F) u) = ∫ u : ℝ, (𝓕 ψ) u • (g : ℝ → F) u := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [hFψ u]
    rw [hcongr_u, ← Lp.toTemperedDistribution_apply, ← TemperedDistribution.fourier_apply,
      Lp.fourier_toTemperedDistribution_eq]
    change ((Lp.fourierTransformₗᵢ ℝ F g : Lp F 2 volume) : 𝓢'(ℝ, F)) ψ = _
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hw_temp, smul_eq_mul]
  have hjoint₂ :
      Integrable (fun p : ℝ × ℝ ↦
        (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) * φ p.1) •
          (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F) p.1) (volume.prod ν) := by
    let G := (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F)
    have hφ_sq : Integrable (fun ξ : ℝ ↦ ‖φ ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).1 (φ.memLp 2)
    have hG_sq : Integrable (fun ξ : ℝ ↦ ‖G ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    have hprod_vol : Integrable (fun ξ : ℝ ↦ ‖φ ξ‖ * ‖G ξ‖) volume := by
      refine (hφ_sq.add hG_sq).mono'
        (φ.continuous.norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).norm)
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [norm_nonneg (φ ξ), norm_nonneg (G ξ), sq_nonneg (‖φ ξ‖ - ‖G ξ‖)]
    have hm₂ : StronglyMeasurable (fun p : ℝ × ℝ ↦
        (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) * φ p.1) • G p.1) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ) * φ p.1) := by
        simp_rw [fourierChar_neg_inner_eq]
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_snd).mul continuous_fst)).mul
            continuous_const)).mul (φ.continuous.comp continuous_fst)
      exact hc.stronglyMeasurable.smul ((Lp.stronglyMeasurable _).comp_measurable measurable_fst)
    refine (hprod_vol.comp_fst ν).mono' hm₂.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [norm_smul, norm_mul, norm_fourierChar_coe, one_mul]
  have hjoint₂' :
      Integrable (Function.uncurry fun ξ w : ℝ ↦
        (Real.fourierChar (-⟪w, ξ⟫_ℝ) * φ ξ) • (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F) ξ)
        (volume.prod ν) := hjoint₂
  have hRHS_swap := integral_integral_swap hjoint₂'
  have h2 :
      (fun ξ : ℝ ↦ φ ξ • (m ξ • (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F) ξ)) =
        fun ξ : ℝ ↦ ∫ w : ℝ,
          (Real.fourierChar (-⟪w, ξ⟫_ℝ) * φ ξ) •
            (Lp.fourierTransformₗᵢ ℝ F g : ℝ → F) ξ ∂ν := by
    ext ξ
    dsimp only [m]
    rw [← integral_smul_const, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [smul_smul, mul_comm (φ ξ)]
  rw [hLHS_td, h1, hLHS_swap, h2, hRHS_swap]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  exact hinner_w w

variable (F)

/-- Transport convolution operator $C_{\rho, s}(P)$ on `Lp F 2 (transportWeightedMeasure ρ s)`
obtained by conjugating `convMeasureLp F (transportKernelPushforward ρ s P)` by
`transportWeightedPullbackL2ₗᵢ F ρ s`. -/
noncomputable def transportConvCLM (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) :
    Lp F 2 (transportWeightedMeasure ρ s) →L[ℂ] Lp F 2 (transportWeightedMeasure ρ s) :=
  have : IsFiniteMeasure (transportKernelPushforward ρ s P) :=
    isFiniteMeasure_transportKernelPushforward hP
  (transportWeightedPullbackL2ₗᵢ F ρ s).symm.toLinearIsometry.toContinuousLinearMap ∘L
    convMeasureLp F (transportKernelPushforward ρ s P) ∘L
      (transportWeightedPullbackL2ₗᵢ F ρ s).toLinearIsometry.toContinuousLinearMap

variable {F}

omit [CompleteSpace F] in
/-- Definitional unfolding of `PaperLib.MeasureTheory.transportConvCLM`. -/
theorem transportConvCLM_def (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) :
    transportConvCLM F ρ s P hP =
      have : IsFiniteMeasure (transportKernelPushforward ρ s P) :=
        isFiniteMeasure_transportKernelPushforward hP
      (transportWeightedPullbackL2ₗᵢ F ρ s).symm.toLinearIsometry.toContinuousLinearMap ∘L
        convMeasureLp F (transportKernelPushforward ρ s P) ∘L
          (transportWeightedPullbackL2ₗᵢ F ρ s).toLinearIsometry.toContinuousLinearMap :=
  by rfl

omit [CompleteSpace F] in
/-- Operator norm bound
`‖transportConvCLM F ρ s P hP f‖ ≤ (∫ z in Set.Ioi 0, transportKernelWeight ρ s z ∂P) * ‖f‖`. -/
theorem norm_transportConvCLM_apply_le (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P)
    (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    ‖transportConvCLM F ρ s P hP f‖ ≤
      (∫ z : ℝ in Set.Ioi 0, transportKernelWeight ρ s z ∂P) * ‖f‖ := by
  have : IsFiniteMeasure (transportKernelPushforward ρ s P) :=
    isFiniteMeasure_transportKernelPushforward hP
  rw [transportConvCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map, ← transportKernelPushforward_real_univ hP,
    ← (transportWeightedPullbackL2ₗᵢ F ρ s).norm_map f]
  exact norm_convMeasureLp_apply_le (transportKernelPushforward ρ s P)
    (transportWeightedPullbackL2ₗᵢ F ρ s f)

/-- On the transport Fourier side, `transportConvCLM F ρ s P hP` acts by pointwise multiplication
with `transportMeasureFourier ρ s P`. -/
theorem transportFourierₗᵢ_transportConvCLM (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P)
    (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    (transportFourierₗᵢ F ρ s (transportConvCLM F ρ s P hP f) : ℝ → F) =ᵐ[volume]
      fun ξ : ℝ ↦
        transportMeasureFourier ρ s P ξ • (transportFourierₗᵢ F ρ s f : ℝ → F) ξ := by
  have : IsFiniteMeasure (transportKernelPushforward ρ s P) :=
    isFiniteMeasure_transportKernelPushforward hP
  have hconj :
      transportFourierₗᵢ F ρ s (transportConvCLM F ρ s P hP f) =
        Lp.fourierTransformₗᵢ ℝ F
          (convMeasureLp F (transportKernelPushforward ρ s P)
            (transportWeightedPullbackL2ₗᵢ F ρ s f)) := by
    rw [transportFourierₗᵢ_def, LinearIsometryEquiv.trans_apply, transportConvCLM_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hconj]
  filter_upwards [fourierTransformₗᵢ_convMeasureLp (transportKernelPushforward ρ s P)
    (transportWeightedPullbackL2ₗᵢ F ρ s f)] with ξ hξ
  rw [hξ, transportMeasureFourier_eq_integral_pushforward hP ξ, transportFourierₗᵢ_def,
    LinearIsometryEquiv.trans_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [fourierChar_neg_inner_eq]
  congr 1
  push_cast
  ring

/-- Exact operator identity identifying `transportConvCLM F ρ s P hP` with the transport Fourier
multiplier of symbol `transportMeasureFourier ρ s P`. -/
theorem transportConvCLM_eq_transportFourierMultiplierCLM (ρ : TransportOrderIso) (s : ℝ)
    (P : Measure ℝ) (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) :
    transportConvCLM F ρ s P hP =
      transportFourierMultiplierCLM F ρ s
        ((memLp_top_transportMeasureFourier hP).toLp (transportMeasureFourier ρ s P)) := by
  ext1 f
  apply (transportFourierₗᵢ F ρ s).injective
  apply Lp.ext
  filter_upwards [transportFourierₗᵢ_transportConvCLM ρ s P hP f,
    transportFourierₗᵢ_transportFourierMultiplierCLM ρ s
      ((memLp_top_transportMeasureFourier hP).toLp (transportMeasureFourier ρ s P)) f,
    (memLp_top_transportMeasureFourier hP).coeFn_toLp] with ξ h1 h2 hm
  rw [h1, h2, hm]

omit [CompleteSpace F] in
/-- Almost-everywhere pointwise representation of `transportConvCLM F ρ s P hP f` as
`transportConv ρ P (f : ℝ → F)`. -/
theorem coeFn_transportConvCLM (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P)
    (f : Lp F 2 (transportWeightedMeasure ρ s)) :
    (transportConvCLM F ρ s P hP f : ℝ → F) =ᵐ[transportWeightedMeasure ρ s]
      transportConv ρ P (f : ℝ → F) := by
  have : IsFiniteMeasure (transportKernelPushforward ρ s P) :=
    isFiniteMeasure_transportKernelPushforward hP
  let g := transportWeightedPullbackL2ₗᵢ F ρ s f
  have hpull_meas : StronglyMeasurable (transportWeightedPullback ρ s (f : ℝ → F)) := by
    have h1 : Continuous (fun t : ℝ ↦ Real.exp (Real.pi * s * t)) := by fun_prop
    rw [transportWeightedPullback_def]
    exact h1.stronglyMeasurable.smul
      ((Lp.stronglyMeasurable f).comp_measurable ρ.measurable_toFun)
  have hconv_vol :
      (convMeasureLp F (transportKernelPushforward ρ s P) g : ℝ → F) =ᵐ[volume]
        transportWeightedPullback ρ s (transportConv ρ P (f : ℝ → F)) := by
    have hae_sub := ae_sub_ae_eq (transportKernelPushforward ρ s P)
      (Lp.stronglyMeasurable g) hpull_meas (coeFn_transportWeightedPullbackL2ₗᵢ F ρ s f)
    filter_upwards [coeFn_convMeasureLp (transportKernelPushforward ρ s P) g, hae_sub]
      with t ht hsub
    rw [ht, integral_congr_ae hsub,
      ← transportWeightedPullback_transportConv_eq ρ s P (Lp.stronglyMeasurable f) t]
  have hcomp := (ae_transportWeightedMeasure_iff_haar ρ s).2
    ((measurePreserving_indicator_invFun ρ).quasiMeasurePreserving.ae_eq_comp hconv_vol)
  rw [transportConvCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry]
  filter_upwards [coeFn_transportWeightedPullbackL2ₗᵢ_symm F ρ s
    (convMeasureLp F (transportKernelPushforward ρ s P) g), hcomp,
    (ae_transportWeightedMeasure_iff ρ s).2 (ae_restrict_mem measurableSet_Ioi)]
    with x hx₁ hx₂ hx0
  have hxpos : (0 : ℝ) < x := hx0
  dsimp only [Function.comp_apply] at hx₂
  rw [Set.indicator_of_mem hx0] at hx₂
  rw [hx₁, hx₂, transportWeightedPullback_apply, ρ.right_inv hxpos, smul_smul, ← Real.exp_add,
    show -Real.pi * s * ρ.invFun x + Real.pi * s * ρ.invFun x = 0 by ring, Real.exp_zero,
    one_smul]

end MeasureConvL2

/-! ### Bounded invertibility of `k • transportConvCLM - id` on Paley--Wiener subspaces -/

section PaleyWienerInversion

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The operator $k \cdot C_{\rho, s}(P) - I$ on `Lp F 2 (transportWeightedMeasure ρ s)`. -/
noncomputable def transportConvSubIdCLM (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) :
    Lp F 2 (transportWeightedMeasure ρ s) →L[ℂ] Lp F 2 (transportWeightedMeasure ρ s) :=
  k • transportConvCLM F ρ s P hP -
    ContinuousLinearMap.id ℂ (Lp F 2 (transportWeightedMeasure ρ s))

variable {F}

omit [CompleteSpace F] in
/-- Definitional unfolding of `PaperLib.MeasureTheory.transportConvSubIdCLM`. -/
theorem transportConvSubIdCLM_def (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) :
    transportConvSubIdCLM F ρ s P hP k =
      k • transportConvCLM F ρ s P hP -
        ContinuousLinearMap.id ℂ (Lp F 2 (transportWeightedMeasure ρ s)) :=
  by rfl

/-- Under Condition `\eqref{conditionker}`, the shifted multiplier symbol
$\xi \mapsto k \mathcal{F}_{\rho, s}(P)(\xi) - 1$ lies in `MemLp · ∞ volume`. -/
theorem memLp_top_transportConvSubIdSymbol {ρ : TransportOrderIso} {s : ℝ} {P : Measure ℝ}
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) :
    MemLp (fun ξ : ℝ ↦ k * transportMeasureFourier ρ s P ξ - 1) ∞ volume :=
  ((memLp_top_transportMeasureFourier hP).const_smul k).sub (memLp_top_const (1 : ℂ))

/-- Multiplier realization of `transportConvSubIdCLM F ρ s P hP k` with symbol
$\xi \mapsto k \mathcal{F}_{\rho, s}(P)(\xi) - 1$. -/
theorem transportConvSubIdCLM_eq_transportFourierMultiplierCLM (ρ : TransportOrderIso) (s : ℝ)
    (P : Measure ℝ) (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) :
    transportConvSubIdCLM F ρ s P hP k =
      transportFourierMultiplierCLM F ρ s
        ((memLp_top_transportConvSubIdSymbol hP k).toLp
          (fun ξ : ℝ ↦ k * transportMeasureFourier ρ s P ξ - 1)) := by
  ext1 f
  apply (transportFourierₗᵢ F ρ s).injective
  apply Lp.ext
  rw [transportConvSubIdCLM_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub,
    map_smul]
  filter_upwards [Lp.coeFn_sub
      (k • transportFourierₗᵢ F ρ s (transportConvCLM F ρ s P hP f))
      (transportFourierₗᵢ F ρ s f),
    Lp.coeFn_smul k (transportFourierₗᵢ F ρ s (transportConvCLM F ρ s P hP f)),
    transportFourierₗᵢ_transportConvCLM ρ s P hP f,
    transportFourierₗᵢ_transportFourierMultiplierCLM ρ s
      ((memLp_top_transportConvSubIdSymbol hP k).toLp
        (fun ξ : ℝ ↦ k * transportMeasureFourier ρ s P ξ - 1)) f,
    (memLp_top_transportConvSubIdSymbol hP k).coeFn_toLp] with ξ hsub hsmul hconv hmult hm
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hconv, hmult, hm, sub_smul, one_smul, smul_smul]

/-- `transportConvSubIdCLM F ρ s P hP k` leaves every Paley--Wiener subspace
`transportPaleyWiener F ρ s U` invariant. -/
theorem transportConvSubIdCLM_mem_paleyWiener (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) (U : Set ℝ)
    {f : Lp F 2 (transportWeightedMeasure ρ s)} (hf : f ∈ transportPaleyWiener F ρ s U) :
    transportConvSubIdCLM F ρ s P hP k f ∈ transportPaleyWiener F ρ s U := by
  rw [transportConvSubIdCLM_eq_transportFourierMultiplierCLM]
  exact transportFourierMultiplierCLM_mem_paleyWiener ρ s U _ hf

variable (F)

/-- Restriction of `transportConvSubIdCLM F ρ s P hP k` to `transportPaleyWiener F ρ s U`. -/
noncomputable def transportConvSubIdPW (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) (U : Set ℝ) :
    transportPaleyWiener F ρ s U →L[ℂ] transportPaleyWiener F ρ s U :=
  ContinuousLinearMap.codRestrict
    ((transportConvSubIdCLM F ρ s P hP k).comp
      (transportPaleyWiener F ρ s U).toSubmodule.subtypeL)
    (transportPaleyWiener F ρ s U).toSubmodule
    fun f ↦ transportConvSubIdCLM_mem_paleyWiener ρ s P hP k U f.2

variable {F}

/-- Action of `transportConvSubIdPW` on a Paley--Wiener element. -/
@[simp]
theorem transportConvSubIdPW_apply (ρ : TransportOrderIso) (s : ℝ) (P : Measure ℝ)
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) (U : Set ℝ)
    (f : transportPaleyWiener F ρ s U) :
    ((transportConvSubIdPW F ρ s P hP k U f : transportPaleyWiener F ρ s U) :
        Lp F 2 (transportWeightedMeasure ρ s)) =
      transportConvSubIdCLM F ρ s P hP k (f : Lp F 2 (transportWeightedMeasure ρ s)) := by
  rw [transportConvSubIdPW]
  rfl

/-- Identification of `transportConvSubIdPW` with `transportFourierMultiplierPW`. -/
theorem transportConvSubIdPW_eq_transportFourierMultiplierPW (ρ : TransportOrderIso) (s : ℝ)
    (P : Measure ℝ) (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ)
    (U : Set ℝ) :
    transportConvSubIdPW F ρ s P hP k U =
      transportFourierMultiplierPW F ρ s U
        ((memLp_top_transportConvSubIdSymbol hP k).toLp
          (fun ξ : ℝ ↦ k * transportMeasureFourier ρ s P ξ - 1)) := by
  ext1 f
  apply Subtype.ext
  rw [transportConvSubIdPW_apply, transportFourierMultiplierPW_apply,
    transportConvSubIdCLM_eq_transportFourierMultiplierCLM]

private lemma ae_lower_bound_symbol_toLp {ρ : TransportOrderIso} {s : ℝ} {P : Measure ℝ}
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) {U : Set ℝ} {M : ℝ}
    (hm_lower : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U → M ≤ ‖k * transportMeasureFourier ρ s P ξ - 1‖) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U →
        M ≤ ‖((memLp_top_transportConvSubIdSymbol hP k).toLp
          (fun ξ : ℝ ↦ k * transportMeasureFourier ρ s P ξ - 1)) ξ‖ := by
  filter_upwards [hm_lower, (memLp_top_transportConvSubIdSymbol hP k).coeFn_toLp]
    with ξ hlow hcoe hU
  rw [hcoe]
  exact hlow hU

private lemma transportConvSubIdPW_comp_id {ρ : TransportOrderIso} {s : ℝ} {U : Set ℝ}
    {m₁ m₂ : Lp ℂ ∞ (volume : Measure ℝ)}
    (hmul : ∀ f : transportPaleyWiener F ρ s U, ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U → (m₁ ξ * m₂ ξ) • (transportFourierₗᵢ F ρ s f.1 : ℝ → F) ξ =
        (transportFourierₗᵢ F ρ s f.1 : ℝ → F) ξ)
    (f : transportPaleyWiener F ρ s U) :
    transportFourierMultiplierPW F ρ s U m₁ (transportFourierMultiplierPW F ρ s U m₂ f) = f := by
  apply Subtype.ext
  apply (transportFourierₗᵢ F ρ s).injective
  rw [transportFourierMultiplierPW_apply, transportFourierMultiplierPW_apply,
    ← ContinuousLinearMap.comp_apply, transportFourierMultiplierCLM_comp]
  apply Lp.ext
  have hfU : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∉ U → (transportFourierₗᵢ F ρ s f.1 : ℝ → F) ξ = 0 :=
    (mem_transportPaleyWiener_iff).1 f.2
  filter_upwards [transportFourierₗᵢ_transportFourierMultiplierCLM ρ s
      (m₁ • m₂ : Lp ℂ ∞ volume) f.1,
    Lp.coeFn_lpSMul (r := ∞) m₁ m₂, hmul f, hfU] with ξ hmult hprod hmem hnot
  rw [hmult, hprod, Pi.smul_apply']
  by_cases hU : ξ ∈ U
  · exact hmem hU
  · simp [hnot hU]

/-- **Bounded invertibility of `k • transportConvCLM - id` on Paley--Wiener subspaces**: if
`M ≤ ‖k * transportMeasureFourier ρ s P ξ - 1‖` for almost every `ξ ∈ U` with `0 < M`, then
`transportConvSubIdPW F ρ s P hP k U` is a topological linear isomorphism (`ContinuousLinearEquiv`)
of `transportPaleyWiener F ρ s U` onto itself with inverse norm bound `≤ M⁻¹`. -/
@[expose] noncomputable def transportConvSubIdPWEquiv {ρ : TransportOrderIso} {s : ℝ}
    {P : Measure ℝ} (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ)
    (U : Set ℝ) {M : ℝ} (hM : 0 < M)
    (hm_lower : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U → M ≤ ‖k * transportMeasureFourier ρ s P ξ - 1‖) :
    transportPaleyWiener F ρ s U ≃L[ℂ] transportPaleyWiener F ρ s U :=
  let mSub := (memLp_top_transportConvSubIdSymbol hP k).toLp
    (fun ξ : ℝ ↦ k * transportMeasureFourier ρ s P ξ - 1)
  have hm_low : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∈ U → M ≤ ‖mSub ξ‖ := by
    filter_upwards [hm_lower, (memLp_top_transportConvSubIdSymbol hP k).coeFn_toLp]
      with ξ hlow hcoe hU
    dsimp only [mSub]
    rw [hcoe]
    exact hlow hU
  let mInvFun : ℝ → ℂ := fun ξ ↦ if M ≤ ‖mSub ξ‖ then (mSub ξ)⁻¹ else 0
  have hmInv_meas : AEStronglyMeasurable mInvFun volume := by
    have hset : MeasurableSet {ξ : ℝ | M ≤ ‖mSub ξ‖} :=
      measurableSet_le measurable_const (Lp.stronglyMeasurable mSub).norm.measurable
    exact ((Lp.stronglyMeasurable mSub).measurable.inv.aestronglyMeasurable.indicator hset).congr
      (ae_of_all _ fun ξ ↦ by
        by_cases h : M ≤ ‖mSub ξ‖ <;> simp [mInvFun, Set.indicator, h])
  have hmInv_mem : MemLp mInvFun ∞ volume := by
    refine memLp_top_of_bound hmInv_meas M⁻¹ (ae_of_all _ fun ξ ↦ ?_)
    by_cases h : M ≤ ‖mSub ξ‖
    · simp only [mInvFun, h, ↓reduceIte, norm_inv]
      exact inv_anti₀ hM h
    · simp only [mInvFun, h, ↓reduceIte, norm_zero]
      exact inv_nonneg.2 hM.le
  let mInv : Lp ℂ ∞ volume := hmInv_mem.toLp mInvFun
  { toLinearMap := (transportConvSubIdPW F ρ s P hP k U).toLinearMap
    invFun := transportFourierMultiplierPW F ρ s U mInv
    left_inv := fun f ↦ by
      change transportFourierMultiplierPW F ρ s U mInv (transportConvSubIdPW F ρ s P hP k U f) = f
      rw [transportConvSubIdPW_eq_transportFourierMultiplierPW]
      refine transportConvSubIdPW_comp_id (fun g ↦ ?_) f
      filter_upwards [hmInv_mem.coeFn_toLp, hm_low] with ξ hcoe hlow hU
      have hle : M ≤ ‖mSub ξ‖ := hlow hU
      have hne : mSub ξ ≠ 0 := norm_pos_iff.1 (hM.trans_le hle)
      dsimp only [mInv]
      rw [hcoe]
      simp only [mInvFun, hle, ↓reduceIte]
      change ((mSub ξ)⁻¹ * mSub ξ) • (transportFourierₗᵢ F ρ s g.1 : ℝ → F) ξ = _
      rw [inv_mul_cancel₀ hne, one_smul]
    right_inv := fun f ↦ by
      change transportConvSubIdPW F ρ s P hP k U (transportFourierMultiplierPW F ρ s U mInv f) = f
      rw [transportConvSubIdPW_eq_transportFourierMultiplierPW]
      refine transportConvSubIdPW_comp_id (fun g ↦ ?_) f
      filter_upwards [hmInv_mem.coeFn_toLp, hm_low] with ξ hcoe hlow hU
      have hle : M ≤ ‖mSub ξ‖ := hlow hU
      have hne : mSub ξ ≠ 0 := norm_pos_iff.1 (hM.trans_le hle)
      dsimp only [mInv]
      rw [hcoe]
      simp only [mInvFun, hle, ↓reduceIte]
      change (mSub ξ * (mSub ξ)⁻¹) • (transportFourierₗᵢ F ρ s g.1 : ℝ → F) ξ = _
      rw [mul_inv_cancel₀ hne, one_smul]
    continuous_toFun := (transportConvSubIdPW F ρ s P hP k U).continuous
    continuous_invFun := (transportFourierMultiplierPW F ρ s U mInv).continuous }

/-- Forward evaluation of `transportConvSubIdPWEquiv`. -/
@[simp]
theorem transportConvSubIdPWEquiv_apply {ρ : TransportOrderIso} {s : ℝ} {P : Measure ℝ}
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) (U : Set ℝ) {M : ℝ}
    (hM : 0 < M)
    (hm_lower : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U → M ≤ ‖k * transportMeasureFourier ρ s P ξ - 1‖)
    (f : transportPaleyWiener F ρ s U) :
    transportConvSubIdPWEquiv hP k U hM hm_lower f = transportConvSubIdPW F ρ s P hP k U f := rfl

/-- Operator-norm bound `‖(transportConvSubIdPWEquiv hP k U hM hm_lower).symm f‖ ≤ M⁻¹ * ‖f‖`. -/
theorem norm_transportConvSubIdPWEquiv_symm_apply_le {ρ : TransportOrderIso} {s : ℝ} {P : Measure ℝ}
    (hP : IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) P) (k : ℂ) (U : Set ℝ) {M : ℝ}
    (hM : 0 < M)
    (hm_lower : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U → M ≤ ‖k * transportMeasureFourier ρ s P ξ - 1‖)
    (f : transportPaleyWiener F ρ s U) :
    ‖((transportConvSubIdPWEquiv hP k U hM hm_lower).symm f :
        Lp F 2 (transportWeightedMeasure ρ s))‖ ≤
      M⁻¹ * ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ := by
  let g := (transportConvSubIdPWEquiv hP k U hM hm_lower).symm f
  have happly : transportConvSubIdPW F ρ s P hP k U g = f := by
    rw [← transportConvSubIdPWEquiv_apply hP k U hM hm_lower g]
    exact (transportConvSubIdPWEquiv hP k U hM hm_lower).apply_symm_apply f
  have hnorm_sq : M ^ 2 * ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖ ^ 2 ≤
      ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ ^ 2 := by
    have hRHS : ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ ^ 2 =
        ∫ ξ : ℝ,
          ‖(transportFourierₗᵢ F ρ s
            (transportConvSubIdCLM F ρ s P hP k g.1) : ℝ → F) ξ‖ ^ 2 := by
      rw [← transportConvSubIdPW_apply ρ s P hP k U g, happly,
        ← norm_transportFourierₗᵢ F ρ s f.1, ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦
        inner_self_eq_norm_sq (𝕜 := ℂ) ((transportFourierₗᵢ F ρ s f.1 : ℝ → F) ξ))
    have hLHS : ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖ ^ 2 =
        ∫ ξ : ℝ, ‖(transportFourierₗᵢ F ρ s g.1 : ℝ → F) ξ‖ ^ 2 := by
      rw [← norm_transportFourierₗᵢ F ρ s g.1, ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦
        inner_self_eq_norm_sq (𝕜 := ℂ) ((transportFourierₗᵢ F ρ s g.1 : ℝ → F) ξ))
    have hgU : ∀ᵐ ξ ∂(volume : Measure ℝ),
        ξ ∉ U → (transportFourierₗᵢ F ρ s g.1 : ℝ → F) ξ = 0 :=
      (mem_transportPaleyWiener_iff).1 g.2
    have hmult_ae :
        (transportFourierₗᵢ F ρ s (transportConvSubIdCLM F ρ s P hP k g.1) : ℝ → F) =ᵐ[volume]
          fun ξ : ℝ ↦
            (k * transportMeasureFourier ρ s P ξ - 1) •
              (transportFourierₗᵢ F ρ s g.1 : ℝ → F) ξ := by
      rw [transportConvSubIdCLM_eq_transportFourierMultiplierCLM]
      filter_upwards [transportFourierₗᵢ_transportFourierMultiplierCLM ρ s
          ((memLp_top_transportConvSubIdSymbol hP k).toLp
            (fun ξ : ℝ ↦ k * transportMeasureFourier ρ s P ξ - 1)) g.1,
        (memLp_top_transportConvSubIdSymbol hP k).coeFn_toLp] with ξ h1 h2
      rw [h1, h2]
    rw [hLHS, ← integral_const_mul, hRHS]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) ?_ ?_
    · exact (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    · filter_upwards [hmult_ae, hm_lower, hgU] with ξ hmult hlow hgnot
      rw [hmult]
      by_cases hU : ξ ∈ U
      · rw [norm_smul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le (hlow hU) 2) (sq_nonneg _)
      · simp [hgnot hU]
  have hle : M * ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖ ≤
      ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ := by
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (g : Lp F 2 (transportWeightedMeasure ρ s)),
      norm_nonneg (f : Lp F 2 (transportWeightedMeasure ρ s))]
  calc
    ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖
      = M⁻¹ * (M * ‖(g : Lp F 2 (transportWeightedMeasure ρ s))‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    _ ≤ M⁻¹ * ‖(f : Lp F 2 (transportWeightedMeasure ρ s))‖ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hM.le)

end PaleyWienerInversion

/-! ### Non-vacuity and critical sharpness witnesses (equal-mitosis) -/

section EqualMitosisWitnesses

/-- Every Dirac measure satisfies the kernel integrability condition on `(0, ∞)`. -/
theorem integrableOn_transportKernelWeight_dirac (ρ : TransportOrderIso) (s a : ℝ) :
    IntegrableOn (transportKernelWeight ρ s) (Set.Ioi 0) (Measure.dirac a) := by
  rw [IntegrableOn, restrict_dirac' measurableSet_Ioi]
  split_ifs
  · exact integrable_dirac (by simp)
  · exact integrable_zero_measure

private lemma two_mul_transportMeasureFourier_exp_dirac_half (s ξ : ℝ) :
    (2 : ℂ) * transportMeasureFourier TransportOrderIso.exp s (Measure.dirac (1 / 2)) ξ =
      (4 : ℂ) * Complex.exp ((2 * (ξ : ℂ) * I - (s : ℂ)) * Real.pi * (Real.log 2 : ℂ)) := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  rw [transportMeasureFourier_dirac TransportOrderIso.exp s ha ξ, TransportOrderIso.exp_invFun_eq,
    Real.deriv_log, one_div, inv_inv, Real.log_inv]
  push_cast
  calc
    (2 : ℂ) * (Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * -(Real.log 2 : ℂ)) * 2)
      = (4 : ℂ) * Complex.exp ((-2 * (ξ : ℂ) * I + (s : ℂ)) * Real.pi * -(Real.log 2 : ℂ)) := by
          ring
    _ = (4 : ℂ) * Complex.exp ((2 * (ξ : ℂ) * I - (s : ℂ)) * Real.pi * (Real.log 2 : ℂ)) := by
          congr 2
          ring

/-- Uniform non-vanishing lower bound at $s = 0$ for the equal-mitosis symbol:
`3 ≤ ‖(2 : ℂ) * transportMeasureFourier TransportOrderIso.exp 0 (Measure.dirac (1 / 2)) ξ - 1‖`
for all `ξ : ℝ`. -/
theorem norm_two_mul_transportMeasureFourier_exp_dirac_half_sub_one_ge (ξ : ℝ) :
    (3 : ℝ) ≤
      ‖(2 : ℂ) *
        transportMeasureFourier TransportOrderIso.exp 0 (Measure.dirac (1 / 2)) ξ - 1‖ := by
  rw [two_mul_transportMeasureFourier_exp_dirac_half 0 ξ]
  have hexp_norm :
      ‖(4 : ℂ) *
          Complex.exp ((2 * (ξ : ℂ) * I - (0 : ℝ)) * Real.pi * (Real.log 2 : ℂ))‖ = 4 := by
    have harg :
        (2 * (ξ : ℂ) * I - (0 : ℝ)) * Real.pi * (Real.log 2 : ℂ) =
          ((2 * ξ * Real.pi * Real.log 2 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have htri :
      ‖(4 : ℂ) * Complex.exp ((2 * (ξ : ℂ) * I - (0 : ℝ)) * Real.pi * (Real.log 2 : ℂ))‖ -
          ‖(1 : ℂ)‖ ≤
        ‖(4 : ℂ) * Complex.exp ((2 * (ξ : ℂ) * I - (0 : ℝ)) * Real.pi * (Real.log 2 : ℂ)) - 1‖ :=
    norm_sub_norm_le _ _
  rw [hexp_norm, norm_one] at htri
  linarith

/-- Non-vacuity witness: at $s = 0$, the equal-mitosis operator $2 C_{\exp, 0}(\delta_{1/2}) - I$
is a topological linear automorphism of `transportPaleyWiener F TransportOrderIso.exp 0 U` for
every `U : Set ℝ`. -/
noncomputable def equalMitosisZeroSubIdPWEquiv (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (U : Set ℝ) :
    transportPaleyWiener F TransportOrderIso.exp 0 U ≃L[ℂ]
      transportPaleyWiener F TransportOrderIso.exp 0 U :=
  transportConvSubIdPWEquiv
    (integrableOn_transportKernelWeight_dirac TransportOrderIso.exp 0 (1 / 2))
    (2 : ℂ) U (by norm_num : (0 : ℝ) < 3)
    (ae_of_all _ fun ξ _ ↦ norm_two_mul_transportMeasureFourier_exp_dirac_half_sub_one_ge ξ)

/-- Critical Malthusian vanishing: at $s = 2 / \pi$ and $\xi = 0$, the equal-mitosis symbol
$2 \mathcal{F}_{\exp, 2/\pi}(\delta_{1/2})(0) - 1$ vanishes identically. -/
theorem two_mul_transportMeasureFourier_exp_dirac_half_critical_zero :
    (2 : ℂ) *
        transportMeasureFourier TransportOrderIso.exp (2 / Real.pi) (Measure.dirac (1 / 2)) 0 -
      1 = 0 := by
  rw [two_mul_transportMeasureFourier_exp_dirac_half (2 / Real.pi) 0]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg :
      (2 * ((0 : ℝ) : ℂ) * I - ((2 / Real.pi : ℝ) : ℂ)) * Real.pi * (Real.log 2 : ℂ) =
        ((-2 * Real.log 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [hpi]
    ring
  rw [harg, ← Complex.ofReal_exp,
    show (-2 * Real.log 2 : ℝ) = Real.log 2 * (-2 : ℝ) by ring,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Sharpness witness: at the critical parameter $s = 2 / \pi$, no positive lower bound $M > 0$
can hold almost everywhere on any subset $U \subseteq \mathbb{R}$ containing $0$ in its
interior. -/
theorem not_lower_bound_equalMitosis_critical {U : Set ℝ} (hU0 : (0 : ℝ) ∈ interior U) {M : ℝ}
    (hM : 0 < M) :
    ¬ ∀ᵐ ξ ∂(volume : Measure ℝ),
      ξ ∈ U →
        M ≤ ‖(2 : ℂ) *
          transportMeasureFourier TransportOrderIso.exp (2 / Real.pi) (Measure.dirac (1 / 2)) ξ -
            1‖ := by
  intro hall
  let g : ℝ → ℝ := fun ξ ↦
    ‖(2 : ℂ) *
      transportMeasureFourier TransportOrderIso.exp (2 / Real.pi) (Measure.dirac (1 / 2)) ξ - 1‖
  have hg_cont : Continuous g :=
    ((continuous_const.mul (continuous_transportMeasureFourier
      (integrableOn_transportKernelWeight_dirac TransportOrderIso.exp (2 / Real.pi) (1 / 2)))).sub
      continuous_const).norm
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [two_mul_transportMeasureFourier_exp_dirac_half_critical_zero, norm_zero]
  let W : Set ℝ := interior U ∩ {ξ : ℝ | g ξ < M}
  have hW_open : IsOpen W := isOpen_interior.inter (isOpen_lt hg_cont continuous_const)
  have h0_mem : (0 : ℝ) ∈ W := ⟨hU0, by simp [hg0, hM]⟩
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨0, h0_mem⟩
  have hnull : volume {ξ : ℝ | ¬ (ξ ∈ U → M ≤ g ξ)} = 0 := ae_iff.1 hall
  have hW_null : volume W = 0 := by
    refine measure_mono_null (fun ξ hξ ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, not_imp, not_le]
    exact ⟨interior_subset hξ.1, hξ.2⟩
  exact hW_pos.ne' hW_null

end EqualMitosisWitnesses

end PaperLib.MeasureTheory
