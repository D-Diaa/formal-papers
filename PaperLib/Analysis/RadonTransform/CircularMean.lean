module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Circular Mean Operators, Bessel Fourier Multipliers, and Two-Radius Pompeiu Injectivity

This module formalizes the planar circular mean operator on $L^2(\mathbb{C})$, its radial
Fourier--Bessel multiplier diagonalization, Zalcman's two-radius $L^2$ Pompeiu injectivity theorem,
and Graf's zero-order Bessel eigenmode formula with single- and two-radius counterexamples.

## Main declarations

- `MeasureTheory.circularTranslateLp`, `MeasureTheory.circularMeanLp`,
  `MeasureTheory.circularMeanFun`
- `MeasureTheory.circleAverage_fourierChar_eq_besselJ`, `MeasureTheory.besselMultiplierLp`,
  `MeasureTheory.fourier_circularMeanLp`, `MeasureTheory.circularMeanLp_eq_fourierMultiplierCLM`,
  `MeasureTheory.circularMeanLp_eq_zero_iff`, `MeasureTheory.fourier_circularMeanFun`,
  `MeasureTheory.circularMeanFun_eq_integral_fourier`
- `MeasureTheory.IsPompeiuIncommensurable`, `MeasureTheory.eq_zero_of_circularMeanLp_eq_zero`,
  `MeasureTheory.eq_zero_of_continuous_of_circularMeanFun_ae_eq_zero`,
  `MeasureTheory.exists_isPompeiuIncommensurable`
- `MeasureTheory.planarBesselMode`, `MeasureTheory.circularMeanFun_planarBesselMode`,
  `MeasureTheory.exists_continuous_bounded_circularMeanFun_eq_zero`,
  `MeasureTheory.exists_continuous_bounded_two_radius_circularMeanFun_eq_zero`
-/

public section

noncomputable section

open Filter Set ContinuousLinearMap FourierTransform
open Complex (I)
open scoped ENNReal FourierTransform Real ComplexConjugate SchwartzMap Topology

namespace MeasureTheory

/-! ### Circular translation and circular mean operators on $L^2(\mathbb{C})$ -/

section CircularMeanL2

/-- Unitary circular translation operator $\tau_{R, \theta} : L^2(\mathbb{C}) \to L^2(\mathbb{C})$
sending $f$ to $z \mapsto f(z + R e^{i\theta})$. -/
def circularTranslateLp (R θ : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun z : ℂ ↦ z + (R : ℂ) * Complex.exp (I * θ))
    (measurePreserving_add_right volume _)).toContinuousLinearMap

/-- Unfolds `MeasureTheory.circularTranslateLp` to `Lp.compMeasurePreservingₗᵢ`. -/
lemma circularTranslateLp_def (R θ : ℝ) :
    circularTranslateLp R θ = (Lp.compMeasurePreservingₗᵢ ℂ
      (fun z : ℂ ↦ z + (R : ℂ) * Complex.exp (I * θ))
      (measurePreserving_add_right volume _)).toContinuousLinearMap := by rw [circularTranslateLp]

/-- Almost-everywhere evaluation formula $(\tau_{R, \theta} f)(z) = f(z + R e^{i\theta})$. -/
theorem coeFn_circularTranslateLp (R θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (circularTranslateLp R θ f : ℂ → ℂ) =ᵐ[volume]
      fun z : ℂ ↦ f (z + (R : ℂ) * Complex.exp (I * θ)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume _)

/-- Norm preservation $\|\tau_{R, \theta} f\|_{L^2(\mathbb{C})} = \|f\|_{L^2(\mathbb{C})}$. -/
@[simp, grind =]
theorem norm_circularTranslateLp_apply (R θ : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖circularTranslateLp R θ f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume _)

/-- At radius $0$, `circularTranslateLp 0 θ` is the identity operator on $L^2(\mathbb{C})$. -/
@[simp, grind =] theorem circularTranslateLp_zero_left (θ : ℝ) :
    circularTranslateLp 0 θ = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℂ)) := by
  ext1 f; apply Lp.ext; filter_upwards [coeFn_circularTranslateLp 0 θ f] with z hz; simpa using hz

private lemma exp_I_mul_add_two_pi (θ : ℝ) :
    Complex.exp (I * ((θ + 2 * π : ℝ) : ℂ)) = Complex.exp (I * θ) := by
  rw [show I * ((θ + 2 * π : ℝ) : ℂ) = I * θ + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_I_mul_add_pi (θ : ℝ) :
    Complex.exp (I * ((θ + π : ℝ) : ℂ)) = -Complex.exp (I * θ) := by
  rw [show I * ((θ + π : ℝ) : ℂ) = I * θ + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- $2\pi$-periodicity of $\theta \mapsto \tau_{R, \theta}$ in the angle $\theta$. -/
theorem periodic_circularTranslateLp (R : ℝ) :
    Function.Periodic (circularTranslateLp R) (2 * π) := fun θ ↦ by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_circularTranslateLp R (θ + 2 * π) f,
    coeFn_circularTranslateLp R θ f] with z hz₁ hz₂
  rw [hz₁, hz₂, exp_I_mul_add_two_pi]

/-- Shifting the angle by $\pi$ negates the radius in `MeasureTheory.circularTranslateLp`. -/
theorem circularTranslateLp_add_pi (R θ : ℝ) :
    circularTranslateLp R (θ + π) = circularTranslateLp (-R) θ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_circularTranslateLp R (θ + π) f,
    coeFn_circularTranslateLp (-R) θ f] with z hz₁ hz₂
  rw [hz₁, hz₂, exp_I_mul_add_pi]; congr 1; push_cast; ring

/-- Strong continuity of $\theta \mapsto \tau_{R, \theta} f$ from $\mathbb{R}$ into
$L^2(\mathbb{C})$. -/
@[fun_prop]
theorem continuous_circularTranslateLp_apply (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    Continuous (fun θ : ℝ ↦ circularTranslateLp R θ f) := by
  let g : ℝ → C(ℂ, ℂ) := fun θ ↦ ⟨fun z ↦ z + (R : ℂ) * Complex.exp (I * θ), by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ℝ × ℂ ↦ p.2 + (R : ℂ) * Complex.exp (I * p.1); fun_prop)
  exact continuous_const.compMeasurePreservingLp hg
    (fun _ ↦ measurePreserving_add_right volume _) ENNReal.ofNat_ne_top

private lemma norm_circularMeanRaw_le (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖(2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hle : ‖∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f‖ ≤ ‖f‖ * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦
      (norm_circularTranslateLp_apply R θ f).le
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
  calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f‖
    _ ≤ (2 * π)⁻¹ * (‖f‖ * (2 * π)) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ‖f‖ := by field_simp [Real.pi_ne_zero]

/-- The circular mean operator $M_R : L^2(\mathbb{C}) \to L^2(\mathbb{C})$ defined by the Bochner
interval integral $M_R f := (2\pi)^{-1} \int_0^{2\pi} \tau_{R, \theta} f\,d\theta$. -/
def circularMeanLp (R : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f
      map_add' := fun f g ↦ by
        simp_rw [map_add]
        rw [intervalIntegral.integral_add
          ((continuous_circularTranslateLp_apply R f).intervalIntegrable _ _)
          ((continuous_circularTranslateLp_apply R g).intervalIntegrable _ _), smul_add]
      map_smul' := fun c f ↦ by
        dsimp only [RingHom.id_apply]; simp_rw [map_smul]
        rw [intervalIntegral.integral_smul, smul_comm] }
    1 (norm_circularMeanRaw_le R)

/-- Unfolds `MeasureTheory.circularMeanLp` on elements to its Bochner interval integral. -/
lemma circularMeanLp_def (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    circularMeanLp R f = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f := by
  rw [circularMeanLp]; rfl

/-- Evaluation of `MeasureTheory.circularMeanLp` on an element of $L^2(\mathbb{C})$. -/
theorem circularMeanLp_apply (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    circularMeanLp R f = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f :=
  circularMeanLp_def R f

/-- Integrating $\theta \mapsto \tau_{R, \theta} f$ over $n \in \mathbb{Z}$ full periods gives
$(2\pi n) M_R f$. -/
theorem integral_zsmul_two_pi_circularTranslateLp (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ))
    (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π * (n : ℝ)), circularTranslateLp R θ f =
      (2 * π * (n : ℝ)) • circularMeanLp R f := by
  have hper : Function.Periodic (fun θ ↦ circularTranslateLp R θ f) (2 * π) := fun θ ↦
    congrArg (· f) (periodic_circularTranslateLp R θ)
  have hz := hper.intervalIntegral_add_zsmul_eq n 0
    (fun a b ↦ (continuous_circularTranslateLp_apply R f).intervalIntegrable a b)
  rw [zero_add, zero_add] at hz
  have hmul : n • (2 * π) = 2 * π * (n : ℝ) := by rw [zsmul_eq_mul, mul_comm]
  rw [← hmul, hz, hmul, ← Int.cast_smul_eq_zsmul ℝ n, circularMeanLp_apply, smul_smul]
  congr 1; field_simp [Real.pi_ne_zero]

/-- Operator-norm contraction bound $\|M_R\|_{L^2 \to L^2} \le 1$. -/
theorem norm_circularMeanLp_le (R : ℝ) : ‖circularMeanLp R‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_circularMeanRaw_le R)

/-- Contraction bound $\|M_R f\|_{L^2(\mathbb{C})} \le \|f\|_{L^2(\mathbb{C})}$. -/
theorem norm_circularMeanLp_apply_le (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖circularMeanLp R f‖ ≤ ‖f‖ :=
  ((circularMeanLp R).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_circularMeanLp_le R))

/-- At zero radius, $M_0 = \mathrm{id}_{L^2(\mathbb{C})}$. -/
@[simp, grind =]
theorem circularMeanLp_zero :
    circularMeanLp 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℂ)) := by
  ext1 f
  simp only [circularMeanLp_apply, circularTranslateLp_zero_left, ContinuousLinearMap.id_apply,
    intervalIntegral.integral_const, sub_zero]
  rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

private lemma nontrivial_L2_complex : Nontrivial (Lp ℂ 2 (volume : Measure ℂ)) := by
  have hmeas : MeasurableSet (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.measurableSet
  have hfin : (volume : Measure ℂ) (Metric.ball (0 : ℂ) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hpos : (volume : Measure ℂ) (Metric.ball (0 : ℂ) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne'
  refine ⟨indicatorConstLp 2 hmeas hfin (1 : ℂ), 0, fun h ↦ hpos ?_⟩
  have hin := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) hmeas hmeas hfin hfin
  rwa [h, inner_zero_left, Set.inter_self, eq_comm, RCLike.ofReal_eq_zero,
    measureReal_eq_zero_iff hfin] at hin

/-- Exact operator norm $\|M_0\|_{L^2 \to L^2} = 1$. -/
@[grind =]
theorem norm_circularMeanLp_zero : ‖circularMeanLp 0‖ = 1 := by
  let _ : Nontrivial (Lp ℂ 2 (volume : Measure ℂ)) := nontrivial_L2_complex
  rw [circularMeanLp_zero, ContinuousLinearMap.norm_id]

/-- Radial reflection invariance $M_{-R} = M_R$. -/
@[simp, grind =]
theorem circularMeanLp_neg (R : ℝ) : circularMeanLp (-R) = circularMeanLp R := by
  ext1 f; rw [circularMeanLp_apply, circularMeanLp_apply]; congr 1
  have hper : Function.Periodic (fun θ ↦ circularTranslateLp R θ f) (2 * π) := fun θ ↦
    congrArg (· f) (periodic_circularTranslateLp R θ)
  have hshift := hper.intervalIntegral_add_eq π 0
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun θ ↦ circularTranslateLp R θ f) π (a := 0) (b := 2 * π)
  rw [zero_add] at hshift hcomp; rw [add_comm (2 * π) π] at hcomp
  rw [← hshift, ← hcomp]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [circularTranslateLp_add_pi]

/-! ### Pointwise circle average and self-adjointness -/

/-- Pointwise circle average $(M_R f_0)(z) := (2\pi)^{-1} \int_0^{2\pi} f_0(z + R e^{i\theta})
\,d\theta$ of a function $f_0 : \mathbb{C} \to \mathbb{C}$. -/
def circularMeanFun (R : ℝ) (f₀ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f₀ (z + (R : ℂ) * Complex.exp (I * θ))

/-- Function-level unfolding of `MeasureTheory.circularMeanFun`. -/
lemma circularMeanFun_def (R : ℝ) (f₀ : ℂ → ℂ) :
    circularMeanFun R f₀ =
      fun z : ℂ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f₀ (z + (R : ℂ) * Complex.exp (I * θ)) := by
  ext z; rw [circularMeanFun]

/-- Pointwise evaluation of `MeasureTheory.circularMeanFun`. -/
@[simp, grind =] theorem circularMeanFun_apply (R : ℝ) (f₀ : ℂ → ℂ) (z : ℂ) :
    circularMeanFun R f₀ z =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f₀ (z + (R : ℂ) * Complex.exp (I * θ)) := by
  rw [circularMeanFun]

/-- Continuity of the pointwise circle average `circularMeanFun R f₀` for continuous $f_0$. -/
@[fun_prop]
theorem continuous_circularMeanFun (R : ℝ) {f₀ : ℂ → ℂ} (hf₀ : Continuous f₀) :
    Continuous (circularMeanFun R f₀) := by
  rw [circularMeanFun_def]
  have hjoint : Continuous (fun p : ℂ × ℝ ↦ f₀ (p.1 + (R : ℂ) * Complex.exp (I * p.2))) := by
    fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * π))

private def circularShearMeasurableEquiv (R : ℝ) : ℝ × ℂ ≃ᵐ ℝ × ℂ where
  toFun p := (p.1, p.2 + (R : ℂ) * Complex.exp (I * p.1))
  invFun p := (p.1, p.2 - (R : ℂ) * Complex.exp (I * p.1))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (by fun_prop))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (by fun_prop))

private lemma measurePreserving_circularShear (R : ℝ) (μI : Measure ℝ) [SigmaFinite μI] :
    MeasurePreserving (circularShearMeasurableEquiv R)
      (μI.prod (volume : Measure ℂ)) (μI.prod (volume : Measure ℂ)) := by
  have hmeas := (circularShearMeasurableEquiv R).measurable
  refine ⟨hmeas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht))]
  have hslice : ∀ θ : ℝ,
      volume (Prod.mk θ ⁻¹' (circularShearMeasurableEquiv R ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ volume t) θ := fun θ ↦ by
    by_cases hθ : θ ∈ s
    · rw [Set.indicator_of_mem hθ, show Prod.mk θ ⁻¹' (circularShearMeasurableEquiv R ⁻¹'
        (s ×ˢ t)) = (fun z : ℂ ↦ z + (R : ℂ) * Complex.exp (I * θ)) ⁻¹' t by
          ext z; simp [circularShearMeasurableEquiv, hθ]]
      exact (measurePreserving_add_right volume _).measure_preimage ht.nullMeasurableSet
    · rw [Set.indicator_of_notMem hθ, show Prod.mk θ ⁻¹' (circularShearMeasurableEquiv R ⁻¹'
        (s ×ˢ t)) = ∅ by ext z; simp [circularShearMeasurableEquiv, hθ], measure_empty]
  simp_rw [hslice]; rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ,
    mul_comm]

private lemma integrable_circularShear_swap (R : ℝ) {f₀ : ℂ → ℂ} (hf₀ : Integrable f₀ volume) :
    Integrable (fun q : ℂ × ℝ ↦ f₀ (q.1 + (R : ℂ) * Complex.exp (I * q.2)))
      ((volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) := by
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hshear := ((measurePreserving_circularShear R μI).integrable_comp_emb
    (circularShearMeasurableEquiv R).measurableEmbedding).mpr (hf₀.comp_snd μI)
  exact ((Measure.measurePreserving_swap).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr hshear

/-- $L^1(\mathbb{C})$ preservation of the pointwise circle average: if $f_0 \in L^1(\mathbb{C})$,
then `circularMeanFun R f₀` belongs to $L^1(\mathbb{C})$. -/
theorem integrable_circularMeanFun (R : ℝ) {f₀ : ℂ → ℂ} (hf₀ : Integrable f₀ volume) :
    Integrable (circularMeanFun R f₀) volume :=
  ((integrable_circularShear_swap R hf₀).integral_prod_left.const_mul
    (((2 * π)⁻¹ : ℝ) : ℂ)).congr (.of_forall fun z ↦ by
      dsimp only; rw [circularMeanFun_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le])

/-- If $f_1 = f_2$ almost everywhere on $\mathbb{C}$, then their pointwise circle averages agree
almost everywhere on $\mathbb{C}$. -/
theorem circularMeanFun_congr_ae (R : ℝ) {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᵐ[volume] f₂) :
    circularMeanFun R f₁ =ᵐ[volume] circularMeanFun R f₂ := by
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hshear := (measurePreserving_circularShear R μI).quasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd.ae_eq_comp h)
  have hswap : ∀ᵐ q : ℂ × ℝ ∂((volume : Measure ℂ).prod μI),
      f₁ (q.1 + (R : ℂ) * Complex.exp (I * q.2)) = f₂ (q.1 + (R : ℂ) * Complex.exp (I * q.2)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hshear
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with z hz
  rw [circularMeanFun_apply, circularMeanFun_apply,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_congr_ae hz]

/-- For every $f \in L^2(\mathbb{C})$, the $L^2$ circular mean `circularMeanLp R f` agrees almost
everywhere on $\mathbb{C}$ with the pointwise circle average `circularMeanFun R f`. -/
theorem coeFn_circularMeanLp (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (circularMeanLp R f : ℂ → ℂ) =ᵐ[volume] circularMeanFun R f := by
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hswap₂ : MemLp (fun q : ℂ × ℝ ↦ (f : ℂ → ℂ) (q.1 + (R : ℂ) * Complex.exp (I * q.2))) 2
      ((volume : Measure ℂ).prod μI) :=
    (((Lp.memLp f).comp_snd μI).comp_measurePreserving
      (measurePreserving_circularShear R μI)).comp_measurePreserving Measure.measurePreserving_swap
  have hset_int : ∀ s : Set ℂ, MeasurableSet s → (volume : Measure ℂ) s < ∞ →
      Integrable (fun q : ℂ × ℝ ↦ (f : ℂ → ℂ) (q.1 + (R : ℂ) * Complex.exp (I * q.2)))
        (((volume : Measure ℂ).restrict s).prod μI) := fun s _ hs_lt ↦ by
    have : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hmem_res : MemLp (fun q : ℂ × ℝ ↦ (f : ℂ → ℂ) (q.1 + (R : ℂ) * Complex.exp (I * q.2))) 2
        (((volume : Measure ℂ).restrict s).prod μI) := by
      rw [Measure.restrict_prod_eq_prod_univ]; exact hswap₂.restrict (s ×ˢ univ)
    exact hmem_res.integrable one_le_two
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs_lt ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hs_lt.ne)
    (fun s hs hs_lt ↦ ((hset_int s hs hs_lt).integral_prod_left.const_mul
      (((2 * π)⁻¹ : ℝ) : ℂ)).congr (.of_forall fun z ↦ by
        dsimp only
        rw [circularMeanFun_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le]))
    fun s hs hs_lt ↦ ?_
  have hcomm_ind := ((innerSL ℂ (indicatorConstLp 2 hs hs_lt.ne (1 : ℂ))).intervalIntegral_comp_comm
    ((continuous_circularTranslateLp_apply R f).intervalIntegrable
      (μ := volume) 0 (2 * π))).symm
  have hL : ∫ z in s, (circularMeanLp R f : ℂ → ℂ) z =
      (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), ∫ z in s,
        (f : ℂ → ℂ) (z + (R : ℂ) * Complex.exp (I * θ)) := by
    rw [← L2.inner_indicatorConstLp_one hs hs_lt.ne (circularMeanLp R f), circularMeanLp_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, ← innerSL_apply_apply, hcomm_ind,
      Complex.real_smul]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [innerSL_apply_apply, L2.inner_indicatorConstLp_one hs hs_lt.ne]
    exact setIntegral_congr_ae hs ((coeFn_circularTranslateLp R θ f).mono fun _ hz _ ↦ hz)
  have hjoint := hset_int s hs hs_lt
  rw [hL, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_prod_symm _ hjoint, integral_prod _ hjoint, Complex.real_smul, ← integral_const_mul]
  exact setIntegral_congr_fun hs fun z _ ↦ by
    rw [circularMeanFun_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma inner_circularTranslateLp_left (R θ : ℝ) (f g : Lp ℂ 2 (volume : Measure ℂ)) :
    inner ℂ (circularTranslateLp R θ f) g = inner ℂ f (circularTranslateLp (-R) θ g) := by
  have h1 : ∫ z : ℂ, inner ℂ ((circularTranslateLp R θ f : ℂ → ℂ) z) ((g : ℂ → ℂ) z) =
      ∫ z : ℂ, inner ℂ ((f : ℂ → ℂ) (z + (R : ℂ) * Complex.exp (I * θ))) ((g : ℂ → ℂ) z) :=
    integral_congr_ae ((coeFn_circularTranslateLp R θ f).mono fun _ hz ↦ by
      dsimp only at hz ⊢; rw [hz])
  have h2 : ∫ z : ℂ, inner ℂ ((f : ℂ → ℂ) z) ((circularTranslateLp (-R) θ g : ℂ → ℂ) z) =
      ∫ z : ℂ, inner ℂ ((f : ℂ → ℂ) z)
        ((g : ℂ → ℂ) (z + ((-R : ℝ) : ℂ) * Complex.exp (I * θ))) :=
    integral_congr_ae ((coeFn_circularTranslateLp (-R) θ g).mono fun _ hz ↦ by
      dsimp only at hz ⊢; rw [hz])
  rw [L2.inner_def, L2.inner_def, h1, h2,
    ← integral_add_right_eq_self (μ := (volume : Measure ℂ))
      (fun w : ℂ ↦ inner ℂ ((f : ℂ → ℂ) w)
        ((g : ℂ → ℂ) (w + ((-R : ℝ) : ℂ) * Complex.exp (I * θ))))
      ((R : ℂ) * Complex.exp (I * θ))]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; congr 2; push_cast; ring)

/-- Inner-product symmetry $\langle M_R f, g \rangle_{L^2(\mathbb{C})} =
\langle f, M_R g \rangle_{L^2(\mathbb{C})}$. -/
theorem inner_circularMeanLp_left (R : ℝ) (f g : Lp ℂ 2 (volume : Measure ℂ)) :
    inner ℂ (circularMeanLp R f) g = inner ℂ f (circularMeanLp R g) := by
  have hintL := (continuous_circularTranslateLp_apply R f).intervalIntegrable
    (μ := volume) 0 (2 * π)
  have hintR := (continuous_circularTranslateLp_apply (-R) g).intervalIntegrable
    (μ := volume) 0 (2 * π)
  have hcommL : inner ℂ (∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f) g =
      ∫ θ in (0 : ℝ)..(2 * π), inner ℂ (circularTranslateLp R θ f) g := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_inner_left hintL.1 g]
  have hcommR : ∫ θ in (0 : ℝ)..(2 * π), inner ℂ f (circularTranslateLp (-R) θ g) =
      inner ℂ f (∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp (-R) θ g) :=
    (innerSL ℂ f).intervalIntegral_comp_comm hintR
  calc inner ℂ (circularMeanLp R f) g
    _ = (((2 * π)⁻¹ : ℝ) : ℂ) * inner ℂ (∫ θ in (0 : ℝ)..(2 * π), circularTranslateLp R θ f) g := by
      rw [circularMeanLp_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
      rw [RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal]
    _ = (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), inner ℂ f (circularTranslateLp (-R) θ g) :=
      by rw [hcommL]; congr 1
         exact intervalIntegral.integral_congr fun θ _ ↦ inner_circularTranslateLp_left R θ f g
    _ = inner ℂ f (circularMeanLp R g) := by
      rw [hcommR, ← circularMeanLp_neg R, circularMeanLp_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, RCLike.ofReal_eq_complex_ofReal]

/-- Self-adjointness of $M_R$ on $L^2(\mathbb{C})$. -/
theorem isSelfAdjoint_circularMeanLp (R : ℝ) : IsSelfAdjoint (circularMeanLp R) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ inner_circularMeanLp_left R f g

end CircularMeanL2

/-! ### Fourier--Bessel multiplier representation of $M_R$ -/

section FourierBesselMultiplier

/-- Circle average of a planar Fourier character:
$(2\pi)^{-1} \int_0^{2\pi} e^{2\pi i \langle R e^{i\theta}, \xi \rangle_{\mathbb{R}}}\,d\theta =
J_0(2\pi R |\xi|)$ for every $R \in \mathbb{R}$ and $\xi \in \mathbb{C}$. -/
theorem circleAverage_fourierChar_eq_besselJ (R : ℝ) (ξ : ℂ) :
    (2 * π)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (2 * π * I * (inner ℝ ((R : ℂ) * Complex.exp (I * θ)) ξ : ℂ))) =
      (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) := by
  have hinner : ∀ θ : ℝ,
      inner ℝ ((R : ℂ) * Complex.exp (I * θ)) ξ = R * ‖ξ‖ * Real.cos (θ - ξ.arg) := fun θ ↦ by
    rcases eq_or_ne ξ 0 with rfl | _
    · simp
    · have hexp : Complex.exp (I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
        rw [mul_comm I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have hre : ξ.re = ‖ξ‖ * Real.cos ξ.arg := (Complex.norm_mul_cos_arg ξ).symm
      have him : ξ.im = ‖ξ‖ * Real.sin ξ.arg := (Complex.norm_mul_sin_arg ξ).symm
      rw [hexp, Complex.inner, Real.cos_sub]
      simp only [map_mul, Complex.conj_ofReal, map_add, Complex.conj_I, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, hre, him]
      ring
  have hint : (∫ θ in (0 : ℝ)..(2 * π),
      Complex.exp (2 * π * I * (inner ℝ ((R : ℂ) * Complex.exp (I * θ)) ξ : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (I * ((2 * π * R * ‖ξ‖ : ℝ) : ℂ) * Real.cos (θ - ξ.arg)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hinner θ]; congr 1; push_cast; ring
  rw [hint, Real.integral_exp_I_mul_cos_sub]; push_cast; field_simp [Real.pi_ne_zero]

private lemma continuous_besselSymbol (R : ℝ) :
    Continuous (fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ)) := by
  have h0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  fun_prop

/-- Essential boundedness of $\xi \mapsto J_0(2\pi R |\xi|)$ in $L^\infty(\mathbb{C})$. -/
theorem memLp_top_besselSymbol (R : ℝ) :
    MemLp (fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ)) ∞ (volume : Measure ℂ) := by
  refine memLp_top_of_bound (continuous_besselSymbol R).aestronglyMeasurable 1
    (.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  simpa using Real.abs_besselJ_natCast_le_one 0 (2 * π * R * ‖ξ‖)

/-- The radial Bessel symbol $\xi \mapsto J_0(2\pi R |\xi|)$ in $L^\infty(\mathbb{C})$. -/
def besselMultiplierSymbolLp (R : ℝ) : Lp ℂ ∞ (volume : Measure ℂ) :=
  (memLp_top_besselSymbol R).toLp (fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ))

/-- Unfolds `MeasureTheory.besselMultiplierSymbolLp`. -/
lemma besselMultiplierSymbolLp_def (R : ℝ) :
    besselMultiplierSymbolLp R =
      (memLp_top_besselSymbol R).toLp (fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ)) := by
  rw [besselMultiplierSymbolLp]

/-- Almost-everywhere evaluation of `besselMultiplierSymbolLp R`. -/
theorem coeFn_besselMultiplierSymbolLp (R : ℝ) :
    (besselMultiplierSymbolLp R : ℂ → ℂ) =ᵐ[volume]
      fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) :=
  (memLp_top_besselSymbol R).coeFn_toLp

private lemma norm_besselMultiplierSymbolLp_le_one (R : ℝ) :
    ‖besselMultiplierSymbolLp R‖ ≤ 1 := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, eLpNorm_congr_ae (coeFn_besselMultiplierSymbolLp R),
    eLpNorm_exponent_top (continuous_besselSymbol R).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun ξ ↦ ?_)
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs]
  simpa using Real.abs_besselJ_natCast_le_one 0 (2 * π * R * ‖ξ‖)

/-- Bounded multiplication operator $T_R : L^2(\mathbb{C}) \to L^2(\mathbb{C})$ multiplying by the
radial Bessel symbol $\xi \mapsto J_0(2\pi R |\xi|)$. -/
def besselMultiplierLp (R : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 (besselMultiplierSymbolLp R)

/-- Unfolds `MeasureTheory.besselMultiplierLp`. -/
lemma besselMultiplierLp_def (R : ℝ) :
    besselMultiplierLp R = (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2
      (besselMultiplierSymbolLp R) := by rw [besselMultiplierLp]

/-- Almost-everywhere formula $(T_R g)(\xi) = J_0(2\pi R |\xi|)\,g(\xi)$. -/
theorem coeFn_besselMultiplierLp (R : ℝ) (g : Lp ℂ 2 (volume : Measure ℂ)) :
    (besselMultiplierLp R g : ℂ → ℂ) =ᵐ[volume]
      fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) * g ξ := by
  filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2)
    (besselMultiplierSymbolLp R) g, coeFn_besselMultiplierSymbolLp R] with ξ h₁ h₂
  simpa [besselMultiplierLp_def, h₂] using h₁

private lemma besselMultiplierLp_eq_lpSMul (R : ℝ) (g : Lp ℂ 2 (volume : Measure ℂ)) :
    besselMultiplierLp R g = (besselMultiplierSymbolLp R • g : Lp ℂ 2 (volume : Measure ℂ)) := by
  apply Lp.ext
  filter_upwards [coeFn_besselMultiplierLp R g,
    Lp.coeFn_lpSMul (r := 2) (besselMultiplierSymbolLp R) g,
    coeFn_besselMultiplierSymbolLp R] with ξ h₁ h₂ h₃
  simp [h₁, h₂, h₃]

/-- Contraction bound $\|T_R g\|_{L^2(\mathbb{C})} \le \|g\|_{L^2(\mathbb{C})}$. -/
theorem norm_besselMultiplierLp_apply_le (R : ℝ) (g : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖besselMultiplierLp R g‖ ≤ ‖g‖ := by
  rw [besselMultiplierLp_eq_lpSMul]
  exact (Lp.norm_smul_le (besselMultiplierSymbolLp R) g).trans
    (mul_le_of_le_one_left (norm_nonneg g) (norm_besselMultiplierSymbolLp_le_one R))

/-- Operator-norm bound $\|T_R\|_{L^2 \to L^2} \le 1$. -/
theorem norm_besselMultiplierLp_le (R : ℝ) : ‖besselMultiplierLp R‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun g ↦ by
    simpa only [one_mul] using norm_besselMultiplierLp_apply_le R g

/-- At $R = 0$, $T_0 = \mathrm{id}_{L^2(\mathbb{C})}$. -/
@[simp, grind =]
theorem besselMultiplierLp_zero :
    besselMultiplierLp 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℂ)) := by
  ext1 g; apply Lp.ext
  filter_upwards [coeFn_besselMultiplierLp 0 g] with ξ hξ; simp [hξ]

/-- Evenness $T_{-R} = T_R$ of the Bessel multiplication operator. -/
@[simp, grind =]
theorem besselMultiplierLp_neg (R : ℝ) : besselMultiplierLp (-R) = besselMultiplierLp R := by
  ext1 g; apply Lp.ext
  filter_upwards [coeFn_besselMultiplierLp (-R) g, coeFn_besselMultiplierLp R g] with ξ h₁ h₂
  rw [h₁, h₂, show 2 * π * (-R) * ‖ξ‖ = -(2 * π * R * ‖ξ‖) by ring, Real.even_besselJ_zero]

/-- Self-adjointness of $T_R$ on $L^2(\mathbb{C})$. -/
theorem isSelfAdjoint_besselMultiplierLp (R : ℝ) : IsSelfAdjoint (besselMultiplierLp R) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_besselMultiplierLp R f, coeFn_besselMultiplierLp R g] with ξ hf hg
  change inner ℂ ((besselMultiplierLp R f : ℂ → ℂ) ξ) ((g : ℂ → ℂ) ξ) =
    inner ℂ ((f : ℂ → ℂ) ξ) ((besselMultiplierLp R g : ℂ → ℂ) ξ)
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- Classical $L^1(\mathbb{C})$ Fourier transform of the pointwise circle average:
$\mathcal{F}(M_R f_0)(\xi) = J_0(2\pi R |\xi|)\,(\mathcal{F} f_0)(\xi)$ for every
$f_0 \in L^1(\mathbb{C})$ and $\xi \in \mathbb{C}$. -/
theorem fourier_circularMeanFun (R : ℝ) {f₀ : ℂ → ℂ} (hf₀ : Integrable f₀ volume) (ξ : ℂ) :
    𝓕 (circularMeanFun R f₀) ξ =
      (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) * 𝓕 f₀ ξ := by
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hswap := integrable_circularShear_swap R hf₀
  have hprod : Integrable (fun q : ℂ × ℝ ↦
      Complex.exp ((-2 * π * inner ℝ q.1 ξ : ℝ) * I) *
        f₀ (q.1 + (R : ℂ) * Complex.exp (I * q.2))) ((volume : Measure ℂ).prod μI) := by
    have hph : Continuous (fun q : ℂ × ℝ ↦ Complex.exp ((-2 * π * inner ℝ q.1 ξ : ℝ) * I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((innerSL ℝ).continuous₂.comp
          (continuous_fst.prodMk continuous_const)))).mul continuous_const)
    refine hswap.norm.mono' (hph.aestronglyMeasurable.mul hswap.aestronglyMeasurable)
      (.of_forall fun q ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hL : 𝓕 (circularMeanFun R f₀) ξ =
      (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ z : ℂ, ∫ θ, Complex.exp ((-2 * π * inner ℝ z ξ : ℝ) * I) *
        f₀ (z + (R : ℂ) * Complex.exp (I * θ)) ∂μI := by
    rw [Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rw [smul_eq_mul, circularMeanFun_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        mul_left_comm, ← integral_const_mul (Complex.exp ((-2 * π * inner ℝ z ξ : ℝ) * I))])
  rw [hL, ← integral_prod _ hprod, integral_prod_symm _ hprod]
  have hinner_eq : ∀ θ : ℝ,
      (∫ z : ℂ, Complex.exp ((-2 * π * inner ℝ z ξ : ℝ) * I) *
        f₀ (z + (R : ℂ) * Complex.exp (I * θ))) =
        Complex.exp (2 * π * I * (inner ℝ ((R : ℂ) * Complex.exp (I * θ)) ξ : ℂ)) * 𝓕 f₀ ξ :=
    fun θ ↦ by
      let c : ℂ := (R : ℂ) * Complex.exp (I * θ)
      have hshift := integral_add_right_eq_self (μ := (volume : Measure ℂ))
        (fun w : ℂ ↦ Complex.exp ((-2 * π * inner ℝ (w - c) ξ : ℝ) * I) * f₀ w) c
      rw [show (∫ z : ℂ, Complex.exp ((-2 * π * inner ℝ z ξ : ℝ) * I) * f₀ (z + c)) =
          ∫ w : ℂ, Complex.exp ((-2 * π * inner ℝ (w - c) ξ : ℝ) * I) * f₀ w by
        rw [← hshift]; congr 1 with z; simp, Real.fourier_eq']
      simp_rw [smul_eq_mul]; rw [← integral_const_mul]; congr 1 with w
      rw [inner_sub_left, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint_eq : (∫ θ, (∫ z : ℂ, Complex.exp ((-2 * π * inner ℝ z ξ : ℝ) * I) *
        f₀ (z + (R : ℂ) * Complex.exp (I * θ))) ∂μI) =
      (∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (2 * π * I * (inner ℝ ((R : ℂ) * Complex.exp (I * θ)) ξ : ℂ))) * 𝓕 f₀ ξ := by
    rw [integral_congr_ae (.of_forall hinner_eq), integral_mul_const,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hint_eq, ← mul_assoc, circleAverage_fourierChar_eq_besselJ]

private lemma fourier_circularMeanLp_toLp_schwartz (R : ℝ) (ψ : 𝓢(ℂ, ℂ)) :
    (𝓕 (circularMeanLp R (ψ.toLp 2 volume)) : Lp ℂ 2 (volume : Measure ℂ)) =
      besselMultiplierLp R (𝓕 (ψ.toLp 2 volume)) := by
  let Mψ : Lp ℂ 2 (volume : Measure ℂ) := circularMeanLp R (ψ.toLp 2 volume)
  have hψ_int : Integrable (ψ : ℂ → ℂ) volume := ψ.integrable
  have hM_ae : (Mψ : ℂ → ℂ) =ᵐ[volume] circularMeanFun R ψ :=
    (coeFn_circularMeanLp R (ψ.toLp 2 volume)).trans
      (circularMeanFun_congr_ae R (ψ.coeFn_toLp 2 volume))
  have hM_int_coe : Integrable (Mψ : ℂ → ℂ) volume :=
    (integrable_circularMeanFun R hψ_int).congr hM_ae.symm
  have hM_mem₂ : MemLp (Mψ : ℂ → ℂ) 2 volume := Lp.memLp Mψ
  have hF_lhs : ((𝓕 Mψ : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
      𝓕 (circularMeanFun R ψ) := by
    rw [← Lp.toLp_coeFn Mψ hM_mem₂]
    filter_upwards [hM_int_coe.coeFn_fourier_toLp hM_mem₂] with ξ hξ
    exact hξ.trans (Real.fourier_congr_ae hM_ae ξ)
  have hF_ψ : ((𝓕 (ψ.toLp 2 volume) : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
      𝓕 (ψ : ℂ → ℂ) := by rw [SchwartzMap.toLp_fourier_eq]; exact (𝓕 ψ).coeFn_toLp 2 volume
  apply Lp.ext
  filter_upwards [hF_lhs, coeFn_besselMultiplierLp R (𝓕 (ψ.toLp 2 volume)), hF_ψ] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, fourier_circularMeanFun R hψ_int ξ]

/-- **Fourier--Bessel Multiplier Theorem on $L^2(\mathbb{C})$**: the unitary $L^2$ Fourier
transform intertwines $M_R$ with multiplication by $\xi \mapsto J_0(2\pi R |\xi|)$,
i.e. $\mathcal{F}(M_R f) = T_R(\mathcal{F} f)$. -/
theorem fourier_circularMeanLp (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    𝓕 (circularMeanLp R f) = besselMultiplierLp R (𝓕 f) := by
  let L₁ : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℂ)) ∘L circularMeanLp R
  let L₂ : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    besselMultiplierLp R ∘L fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℂ))
  have hclm : L₁ = L₂ := by
    ext1 g; exact DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) g (isClosed_eq L₁.continuous L₂.continuous)
      (fourier_circularMeanLp_toLp_schwartz R)
  exact congrArg (· f) hclm

/-- Inverse-Fourier multiplier formula $M_R f = \mathcal{F}^{-1}(T_R(\mathcal{F} f))$ on
$L^2(\mathbb{C})$. -/
theorem circularMeanLp_eq_fourierInv_besselMultiplierLp (R : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℂ)) :
    circularMeanLp R f = 𝓕⁻ (besselMultiplierLp R (𝓕 f)) := by
  rw [← fourier_circularMeanLp, fourierInv_fourier_eq]

/-- Bridge identifying `circularMeanLp R` with `Lp.fourierMultiplierCLM` associated to
`besselMultiplierSymbolLp R`. -/
theorem circularMeanLp_eq_fourierMultiplierCLM (R : ℝ) :
    circularMeanLp R = Lp.fourierMultiplierCLM ℂ (besselMultiplierSymbolLp R) :=
  Lp.eq_fourierMultiplierCLM_iff.mpr fun f ↦
    (fourier_circularMeanLp R f).trans (besselMultiplierLp_eq_lpSMul R (𝓕 f))

/-- Almost-everywhere spectral multiplier formula $\mathcal{F}(M_R f)(\xi) =
J_0(2\pi R |\xi|)\,(\mathcal{F} f)(\xi)$ for $f \in L^2(\mathbb{C})$. -/
theorem coeFn_fourier_circularMeanLp (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ((𝓕 (circularMeanLp R f) : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
      fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) *
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ) ξ := by
  rw [fourier_circularMeanLp]; exact coeFn_besselMultiplierLp R (𝓕 f)

/-- Spectral kernel characterization of $M_R$ on $L^2(\mathbb{C})$: $M_R f = 0$ if and only if
$J_0(2\pi R |\xi|)\,(\mathcal{F} f)(\xi) = 0$ for almost every $\xi \in \mathbb{C}$. -/
theorem circularMeanLp_eq_zero_iff (R : ℝ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    circularMeanLp R f = 0 ↔
      ∀ᵐ ξ : ℂ ∂volume, (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) *
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ) ξ = 0 := by
  have hinj := (Lp.fourierTransformₗᵢ ℂ ℂ).injective
  have hf0 : circularMeanLp R f = 0 ↔ (𝓕 (circularMeanLp R f) : Lp ℂ 2 (volume : Measure ℂ)) = 0 :=
    ⟨fun h ↦ by rw [h]; exact (Lp.fourierTransformₗᵢ ℂ ℂ).map_zero,
      fun h ↦ hinj (h.trans (Lp.fourierTransformₗᵢ ℂ ℂ).map_zero.symm)⟩
  rw [hf0, Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    filter_upwards [coeFn_fourier_circularMeanLp R f, h, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)]
      with ξ h₁ h₂ h₃
  · exact h₁.symm.trans (h₂.trans h₃)
  · exact h₁.trans (h₂.trans h₃.symm)

/-- Pointwise Fourier inversion formula for the circle average of a continuous $L^1(\mathbb{C})$
function $f_0$ with $\mathcal{F} f_0 \in L^1(\mathbb{C})$. -/
theorem circularMeanFun_eq_integral_fourier (R : ℝ) {f₀ : ℂ → ℂ} (hf₀_cont : Continuous f₀)
    (hf₀_int : Integrable f₀ volume) (hF_int : Integrable (𝓕 f₀) volume) (z : ℂ) :
    circularMeanFun R f₀ z =
      ∫ ξ : ℂ, Complex.exp (2 * π * I * (inner ℝ ξ z : ℂ)) *
        (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) * 𝓕 f₀ ξ := by
  have hFM_eq : 𝓕 (circularMeanFun R f₀) =
      fun ξ : ℂ ↦ (Real.besselJ 0 (2 * π * R * ‖ξ‖) : ℂ) * 𝓕 f₀ ξ :=
    funext (fourier_circularMeanFun R hf₀_int)
  have hFM_int : Integrable (𝓕 (circularMeanFun R f₀)) volume := by
    rw [hFM_eq]
    refine hF_int.norm.mono'
      ((continuous_besselSymbol R).aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by simpa using Real.abs_besselJ_natCast_le_one 0 (2 * π * R * ‖ξ‖))
  rw [← congrFun ((continuous_circularMeanFun R hf₀_cont).fourierInv_fourier_eq
    (integrable_circularMeanFun R hf₀_int) hFM_int) z, Real.fourierInv_eq', hFM_eq]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only [smul_eq_mul]; rw [← mul_assoc]; congr 2; push_cast; ring_nf)

end FourierBesselMultiplier

/-! ### Zalcman's two-radius $L^2$ Pompeiu theorem -/

section ZalcmanTwoRadiusPompeiu

/-- Two positive radii $R_1, R_2 > 0$ are **Pompeiu-incommensurable** if their ratio avoids every
positive zero ratio $j_{0, k} / j_{0, m}$ ($k, m \ge 1$) of $J_0$. -/
def IsPompeiuIncommensurable (R₁ R₂ : ℝ) : Prop :=
  0 < R₁ ∧ 0 < R₂ ∧ ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → R₁ / R₂ ≠ Real.besselJZero k / Real.besselJZero m

/-- Unfolds `MeasureTheory.IsPompeiuIncommensurable`. -/
lemma isPompeiuIncommensurable_def (R₁ R₂ : ℝ) :
    IsPompeiuIncommensurable R₁ R₂ ↔ 0 < R₁ ∧ 0 < R₂ ∧
      ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → R₁ / R₂ ≠ Real.besselJZero k / Real.besselJZero m := by
  rw [IsPompeiuIncommensurable]

/-- Characterization of `MeasureTheory.IsPompeiuIncommensurable` in terms of positivity of $R_1,
R_2$ and non-commensurability of $R_1 / R_2$ with ratios of positive zeros of $J_0$. -/
theorem isPompeiuIncommensurable_iff (R₁ R₂ : ℝ) :
    IsPompeiuIncommensurable R₁ R₂ ↔
      0 < R₁ ∧ 0 < R₂ ∧
        ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → R₁ / R₂ ≠ Real.besselJZero k / Real.besselJZero m :=
  isPompeiuIncommensurable_def R₁ R₂

/-- Symmetry of `IsPompeiuIncommensurable`. -/
theorem IsPompeiuIncommensurable.symm {R₁ R₂ : ℝ} (h : IsPompeiuIncommensurable R₁ R₂) :
    IsPompeiuIncommensurable R₂ R₁ := by
  rw [isPompeiuIncommensurable_iff] at h ⊢
  rcases h with ⟨h₁, h₂, hne⟩
  exact ⟨h₂, h₁, fun k m hk hm heq ↦ hne m k hm hk (by simpa [inv_div] using congrArg Inv.inv heq)⟩

/-- Equal positive radii $(R, R)$ are not Pompeiu-incommensurable since
$R / R = 1 = j_{0, 1} / j_{0, 1}$. -/
theorem not_isPompeiuIncommensurable_self {R : ℝ} (hR : 0 < R) :
    ¬ IsPompeiuIncommensurable R R := by
  rw [isPompeiuIncommensurable_iff]; rintro ⟨_, _, hne⟩
  exact hne 1 1 le_rfl le_rfl (by
    rw [div_self hR.ne', div_self (Real.besselJZero_pos le_rfl).ne'])

/-- There exist positive radii $(R_1, R_2)$ failing `IsPompeiuIncommensurable`. -/
theorem exists_pos_not_isPompeiuIncommensurable :
    ∃ R₁ > 0, ∃ R₂ > 0, ¬ IsPompeiuIncommensurable R₁ R₂ :=
  ⟨1, zero_lt_one, 1, zero_lt_one, not_isPompeiuIncommensurable_self zero_lt_one⟩

/-- **Zalcman's Two-Radius $L^2$ Pompeiu Theorem ($L^2$ injectivity)**: if $R_1, R_2$ are
Pompeiu-incommensurable and $M_{R_1} f = M_{R_2} f = 0$ in $L^2(\mathbb{C})$, then $f = 0$. -/
theorem eq_zero_of_circularMeanLp_eq_zero {R₁ R₂ : ℝ} (hR : IsPompeiuIncommensurable R₁ R₂)
    {f : Lp ℂ 2 (volume : Measure ℂ)} (h₁ : circularMeanLp R₁ f = 0)
    (h₂ : circularMeanLp R₂ f = 0) : f = 0 := by
  rw [isPompeiuIncommensurable_iff] at hR
  rcases hR with ⟨hR₁, hR₂, hne⟩
  have hF_zero : (𝓕 f : Lp ℂ 2 (volume : Measure ℂ)) = 0 := by
    apply Lp.ext
    filter_upwards [(circularMeanLp_eq_zero_iff R₁ f).mp h₁,
      (circularMeanLp_eq_zero_iff R₂ f).mp h₂, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)]
      with ξ hξ₁ hξ₂ h0
    rw [h0, Pi.zero_apply]; by_contra hFξ
    have hJ₁ : Real.besselJ 0 (2 * π * R₁ * ‖ξ‖) = 0 := by
      simpa [Complex.ofReal_eq_zero] using (mul_eq_zero.mp hξ₁).resolve_right hFξ
    have hJ₂ : Real.besselJ 0 (2 * π * R₂ * ‖ξ‖) = 0 := by
      simpa [Complex.ofReal_eq_zero] using (mul_eq_zero.mp hξ₂).resolve_right hFξ
    rcases eq_or_ne ξ 0 with rfl | hξ_ne
    · simp at hJ₁
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
      obtain ⟨k, hk, hxk⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero
        (by positivity : 0 < 2 * π * R₁ * ‖ξ‖)).mp hJ₁
      obtain ⟨m, hm, hxm⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero
        (by positivity : 0 < 2 * π * R₂ * ‖ξ‖)).mp hJ₂
      refine hne k m hk hm ?_
      rw [← hxk, ← hxm]; field_simp [Real.two_pi_pos.ne', hξ_pos.ne']
  exact (Lp.fourierTransformₗᵢ ℂ ℂ).injective
    (hF_zero.trans (Lp.fourierTransformₗᵢ ℂ ℂ).map_zero.symm)

/-- **Zalcman's Two-Radius $L^2$ Pompeiu Theorem (continuous $L^2$ a.e. circle-average form)**:
if $R_1, R_2$ are Pompeiu-incommensurable, $f : \mathbb{C} \to \mathbb{C}$ is continuous and
belongs to $L^2(\mathbb{C})$, and its circle averages of radii $R_1$ and $R_2$ vanish almost
everywhere on $\mathbb{C}$, then $f(z) = 0$ for every $z \in \mathbb{C}$. -/
theorem eq_zero_of_continuous_of_circularMeanFun_ae_eq_zero {R₁ R₂ : ℝ}
    (hR : IsPompeiuIncommensurable R₁ R₂) {f : ℂ → ℂ} (hf_cont : Continuous f)
    (hf_mem : MemLp f 2 volume) (h₁ : circularMeanFun R₁ f =ᵐ[volume] 0)
    (h₂ : circularMeanFun R₂ f =ᵐ[volume] 0) (z : ℂ) : f z = 0 := by
  have hM (R : ℝ) (h : circularMeanFun R f =ᵐ[volume] 0) : circularMeanLp R (hf_mem.toLp f) = 0 :=
    Lp.ext ((coeFn_circularMeanLp R (hf_mem.toLp f)).trans
      ((circularMeanFun_congr_ae R hf_mem.coeFn_toLp).trans
        (h.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)).symm)))
  have hLp_zero := eq_zero_of_circularMeanLp_eq_zero hR (hM R₁ h₁) (hM R₂ h₂)
  have hf_ae : f =ᵐ[volume] 0 :=
    hf_mem.coeFn_toLp.symm.trans ((Lp.ext_iff.mp hLp_zero).trans (Lp.coeFn_zero ℂ 2 volume))
  by_contra hfz
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_ne_fun hf_cont continuous_const) z hfz
  exact (Metric.measure_ball_pos volume z hδ_pos).ne' (measure_mono_null hball (ae_iff.mp hf_ae))

/-- Pointwise everywhere-vanishing corollary for continuous $L^2(\mathbb{C})$ functions. -/
theorem eq_zero_of_continuous_of_circularMeanFun_eq_zero {R₁ R₂ : ℝ}
    (hR : IsPompeiuIncommensurable R₁ R₂) {f : ℂ → ℂ} (hf_cont : Continuous f)
    (hf_mem : MemLp f 2 volume) (h₁ : ∀ w, circularMeanFun R₁ f w = 0)
    (h₂ : ∀ w, circularMeanFun R₂ f w = 0) (z : ℂ) : f z = 0 :=
  eq_zero_of_continuous_of_circularMeanFun_ae_eq_zero hR hf_cont hf_mem
    (.of_forall h₁) (.of_forall h₂) z

/-- **Abundance of Pompeiu-incommensurable partner radii**: for every $R_1 > 0$, there exists
$R_2 > 0$ such that $(R_1, R_2)$ is Pompeiu-incommensurable. -/
theorem exists_isPompeiuIncommensurable {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∃ R₂ > 0, IsPompeiuIncommensurable R₁ R₂ := by
  let S : Set ℝ := Set.range (fun p : ℕ × ℕ ↦ R₁ * Real.besselJZero p.2 / Real.besselJZero p.1)
  have hS_null : (volume : Measure ℝ) S = 0 := (Set.countable_range _).measure_zero volume
  have hIoo_pos : 0 < (volume : Measure ℝ) (Ioo 0 1) := by rw [Real.volume_Ioo]; norm_num
  have hdiff_ne : (Ioo (0 : ℝ) 1 \ S).Nonempty := by
    by_contra hempty
    exact hIoo_pos.ne' (measure_mono_null (fun x hx ↦ by
      by_contra hxS; exact hempty ⟨x, hx, hxS⟩) hS_null)
  obtain ⟨R₂, hR₂_Ioo, hR₂_notS⟩ := hdiff_ne
  refine ⟨R₂, hR₂_Ioo.1, isPompeiuIncommensurable_iff _ _ |>.mpr
    ⟨hR₁, hR₂_Ioo.1, fun k m hk hm heq ↦ hR₂_notS ⟨(k, m), ?_⟩⟩⟩
  dsimp only
  rw [div_eq_div_iff hR₂_Ioo.1.ne' (Real.besselJZero_pos hm).ne'] at heq
  rw [div_eq_iff (Real.besselJZero_pos hk).ne', mul_comm R₂, ← heq]

/-- There exist Pompeiu-incommensurable radii $(R_1, R_2)$. -/
theorem exists_isPompeiuIncommensurable_pair : ∃ R₁ R₂ : ℝ, IsPompeiuIncommensurable R₁ R₂ :=
  let ⟨R₂, _, h⟩ := exists_isPompeiuIncommensurable zero_lt_one; ⟨1, R₂, h⟩

end ZalcmanTwoRadiusPompeiu

/-! ### Graf's zero-order Bessel eigenmode formula and single/two-radius counterexamples -/

section BesselEigenmode

/-- Planar radial zero-order Bessel eigenmode $\Phi_\mu(z) := J_0(\mu |z|)$ on $\mathbb{C}$. -/
def planarBesselMode (μ : ℝ) (z : ℂ) : ℂ := (Real.besselJ 0 (μ * ‖z‖) : ℂ)

/-- Function-level unfolding of `MeasureTheory.planarBesselMode`. -/
lemma planarBesselMode_def (μ : ℝ) :
    planarBesselMode μ = fun z : ℂ ↦ (Real.besselJ 0 (μ * ‖z‖) : ℂ) := by ext; rw [planarBesselMode]

/-- Pointwise evaluation of `MeasureTheory.planarBesselMode`. -/
@[simp, grind =] theorem planarBesselMode_apply (μ : ℝ) (z : ℂ) :
    planarBesselMode μ z = (Real.besselJ 0 (μ * ‖z‖) : ℂ) := by rw [planarBesselMode]

/-- Value $\Phi_\mu(0) = 1$ at the origin. -/
@[grind =] theorem planarBesselMode_zero_right (μ : ℝ) : planarBesselMode μ 0 = 1 := by simp

/-- At frequency $\mu = 0$, $\Phi_0(z) = 1$ for every $z \in \mathbb{C}$, and $\Phi_0 = 1$. -/
@[simp, grind =] theorem planarBesselMode_zero : planarBesselMode 0 = fun _ ↦ (1 : ℂ) := by
  ext z; simp

/-- Pointwise evaluation $\Phi_0(z) = 1$ at frequency $\mu = 0$. -/
@[grind =] theorem planarBesselMode_zero_left (z : ℂ) : planarBesselMode 0 z = 1 := by simp

/-- Continuity of $\Phi_\mu : \mathbb{C} \to \mathbb{C}$. -/
@[fun_prop]
theorem continuous_planarBesselMode (μ : ℝ) : Continuous (planarBesselMode μ) := by
  rw [planarBesselMode_def]
  have h0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  fun_prop

/-- Uniform bound $|\Phi_\mu(z)| \le 1$ on $\mathbb{C}$. -/
theorem norm_planarBesselMode_le_one (μ : ℝ) (z : ℂ) : ‖planarBesselMode μ z‖ ≤ 1 := by
  rw [planarBesselMode_apply, Complex.norm_real, Real.norm_eq_abs]
  simpa using Real.abs_besselJ_natCast_le_one 0 (μ * ‖z‖)

private lemma real_inner_ofReal_mul_right (x y : ℂ) (r : ℝ) :
    inner ℝ x ((r : ℂ) * y) = r * inner ℝ x y := by
  rw [Complex.inner, Complex.inner, mul_assoc, Complex.re_ofReal_mul]

/-- Plane-wave circle-average representation
$\Phi_\mu(z) = (2\pi)^{-1} \int_0^{2\pi} e^{i \mu \langle z, e^{i\psi} \rangle_{\mathbb{R}}}
\,d\psi$. -/
theorem planarBesselMode_eq_circleAverage (μ : ℝ) (z : ℂ) :
    planarBesselMode μ z =
      (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * π),
        Complex.exp (I * μ * (inner ℝ z (Complex.exp (I * ψ)) : ℂ)) := by
  have hchar := circleAverage_fourierChar_eq_besselJ 1 (((μ / (2 * π) : ℝ) : ℂ) * z)
  have hlhs : (∫ θ in (0 : ℝ)..(2 * π), Complex.exp (2 * π * I *
      (inner ℝ (((1 : ℝ) : ℂ) * Complex.exp (I * θ)) (((μ / (2 * π) : ℝ) : ℂ) * z) : ℂ))) =
      ∫ ψ in (0 : ℝ)..(2 * π), Complex.exp (I * μ * (inner ℝ z (Complex.exp (I * ψ)) : ℂ)) := by
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [Complex.ofReal_one, one_mul, real_inner_ofReal_mul_right, real_inner_comm]
    congr 1; push_cast; field_simp [Real.pi_ne_zero]
  have hrhs : Real.besselJ 0 (2 * π * 1 * ‖((μ / (2 * π) : ℝ) : ℂ) * z‖) =
      Real.besselJ 0 (μ * ‖z‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos,
      show 2 * π * 1 * (|μ| / (2 * π) * ‖z‖) = |μ| * ‖z‖ by field_simp [Real.pi_ne_zero]]
    rcases le_or_gt 0 μ with hμ | hμ
    · rw [abs_of_nonneg hμ]
    · rw [abs_of_neg hμ, neg_mul]; exact Real.even_besselJ_zero _
  rw [planarBesselMode_apply, ← hrhs, ← hchar, hlhs]

/-- **Graf's Zero-Order Circular Mean Identity**:
$(M_R \Phi_\mu)(z) = J_0(\mu R)\,\Phi_\mu(z)$ for all $\mu, R \in \mathbb{R}$ and
$z \in \mathbb{C}$. -/
theorem circularMeanFun_planarBesselMode (μ R : ℝ) (z : ℂ) :
    circularMeanFun R (planarBesselMode μ) z =
      (Real.besselJ 0 (μ * R) : ℂ) * planarBesselMode μ z := by
  let F : ℝ → ℝ → ℂ := fun θ ψ ↦
    Complex.exp (I * μ * (inner ℝ (z + (R : ℂ) * Complex.exp (I * θ)) (Complex.exp (I * ψ)) : ℂ))
  have hF_cont : Continuous F.uncurry := by
    have hin : Continuous (fun p : ℝ × ℝ ↦
        inner ℝ (z + (R : ℂ) * Complex.exp (I * p.1)) (Complex.exp (I * p.2))) :=
      (innerSL ℝ).continuous₂.comp ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        z + (R : ℂ) * Complex.exp (I * p.1)).prodMk (by fun_prop))
    change Continuous fun p : ℝ × ℝ ↦
      Complex.exp (I * μ * (inner ℝ (z + (R : ℂ) * Complex.exp (I * p.1))
        (Complex.exp (I * p.2)) : ℂ))
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hin))
  have hswap : (∫ θ in (0 : ℝ)..(2 * π), ∫ ψ in (0 : ℝ)..(2 * π), F θ ψ) =
      ∫ ψ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..(2 * π), F θ ψ :=
    intervalIntegral_intervalIntegral_swap
      ((hF_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hinner_θ : ∀ ψ : ℝ,
      (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), F θ ψ) =
        (Real.besselJ 0 (μ * R) : ℂ) *
          Complex.exp (I * μ * (inner ℝ z (Complex.exp (I * ψ)) : ℂ)) :=
    fun ψ ↦ by
      have hsplit : ∀ θ : ℝ, F θ ψ =
          Complex.exp (I * μ * (inner ℝ z (Complex.exp (I * ψ)) : ℂ)) *
          Complex.exp (2 * π * I *
            (inner ℝ ((R : ℂ) * Complex.exp (I * θ))
              (((μ / (2 * π) : ℝ) : ℂ) * Complex.exp (I * ψ)) : ℂ)) := fun θ ↦ by
        dsimp only [F]
        rw [inner_add_left, real_inner_ofReal_mul_right, ← Complex.exp_add]
        congr 1; push_cast; field_simp [Real.pi_ne_zero]
      simp_rw [hsplit, intervalIntegral.integral_const_mul]
      rw [← mul_left_comm (Complex.exp _), circleAverage_fourierChar_eq_besselJ, mul_comm]
      congr 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos,
        mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
        show 2 * π * R * (|μ| / (2 * π)) = |μ| * R by field_simp [Real.pi_ne_zero]]
      rcases le_or_gt 0 μ with hμ | hμ
      · rw [abs_of_nonneg hμ]
      · rw [abs_of_neg hμ, neg_mul]; exact Real.even_besselJ_zero _
  calc circularMeanFun R (planarBesselMode μ) z
    _ = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          ((2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * π), F θ ψ) := by
      rw [circularMeanFun_apply]; congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ planarBesselMode_eq_circleAverage μ _
    _ = (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * π),
          ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), F θ ψ) := by
      rw [intervalIntegral.integral_const_mul, hswap, ← intervalIntegral.integral_const_mul]
    _ = (Real.besselJ 0 (μ * R) : ℂ) * planarBesselMode μ z := by
      simp_rw [hinner_θ, intervalIntegral.integral_const_mul]
      rw [← mul_left_comm (Real.besselJ 0 (μ * R) : ℂ), ← planarBesselMode_eq_circleAverage]

/-- **Single-radius non-injectivity obstruction**: for every $R > 0$ and $k \ge 1$, the planar
Bessel mode $\Phi_{j_{0, k} / R}$ is continuous, uniformly bounded by $1$, takes value $1$ at $0$,
and has identically vanishing circle average of radius $R$ on $\mathbb{C}$. -/
theorem exists_continuous_bounded_circularMeanFun_eq_zero {R : ℝ} (hR : 0 < R) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, ‖f z‖ ≤ 1) ∧ f 0 = 1 ∧
      ∀ z, circularMeanFun R f z = 0 := by
  refine ⟨planarBesselMode (Real.besselJZero k / R), continuous_planarBesselMode _,
    norm_planarBesselMode_le_one _, planarBesselMode_zero_right _, fun z ↦ ?_⟩
  rw [circularMeanFun_planarBesselMode, div_mul_cancel₀ _ hR.ne', Real.besselJ_besselJZero hk,
    Complex.ofReal_zero, zero_mul]

/-- **Commensurable two-radius non-injectivity obstruction**: if $R_1, R_2 > 0$ satisfy
$R_1 / R_2 = j_{0, k} / j_{0, m}$ for some $k, m \ge 1$, then $\Phi_{j_{0, k} / R_1}$ is a nonzero
continuous bounded function whose circle averages of both radii $R_1$ and $R_2$ vanish identically
on $\mathbb{C}$. -/
theorem exists_continuous_bounded_two_radius_circularMeanFun_eq_zero {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hcomm : R₁ / R₂ = Real.besselJZero k / Real.besselJZero m) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ z, ‖f z‖ ≤ 1) ∧ f 0 = 1 ∧
      (∀ z, circularMeanFun R₁ f z = 0) ∧ (∀ z, circularMeanFun R₂ f z = 0) := by
  let μ := Real.besselJZero k / R₁
  have hμR₂ : μ * R₂ = Real.besselJZero m := by
    dsimp only [μ]
    rw [div_eq_div_iff hR₂.ne' (Real.besselJZero_pos hm).ne'] at hcomm
    rw [div_mul_eq_mul_div, div_eq_iff hR₁.ne', mul_comm (Real.besselJZero m), ← hcomm, mul_comm]
  refine ⟨planarBesselMode μ, continuous_planarBesselMode μ, norm_planarBesselMode_le_one μ,
    planarBesselMode_zero_right μ, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [circularMeanFun_planarBesselMode, show μ * R₁ = Real.besselJZero k from
      div_mul_cancel₀ _ hR₁.ne', Real.besselJ_besselJZero hk, Complex.ofReal_zero, zero_mul]
  · rw [circularMeanFun_planarBesselMode, hμR₂, Real.besselJ_besselJZero hm,
      Complex.ofReal_zero, zero_mul]

end BesselEigenmode

end MeasureTheory

end
