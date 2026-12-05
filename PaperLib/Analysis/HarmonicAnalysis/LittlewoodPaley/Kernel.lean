module

public import PaperLib.Analysis.SectorialCalculus.PosMulHaar
public import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonSemigroup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Littlewood–Paley Kernels and Continuous Square Operators

Euclidean Littlewood–Paley kernel theory on a finite-dimensional real inner product space `E`
under standard Lean axioms:

1. **Kernel classes and gradient criterion**: `IsLittlewoodPaleyKernelWith`,
   `IsLittlewoodPaleyKernel`, `IsLPGradientKernel`, `IsLPGradientKernel.isLittlewoodPaleyKernel`,
   Poisson derivative witnesses, and the `poissonKernel 1` non-cancellation witness.
2. **Dilation, convolution, Lusin cone measure, and square operators**: `lpDilate`, `lpConv`,
   `integrable_lpConv_of_tail`, `lusinConeMeasure`, `lpGFunction`, `lpLusinArea`,
   `lpSteinFunction`, `lpSteinDilateArea`, their `[0, r)` / `[r, ∞)` truncations, Minkowski
   subadditivity, and vanishing on constants.

## Main declarations

* `MeasureTheory.IsLittlewoodPaleyKernelWith`, `MeasureTheory.IsLittlewoodPaleyKernel`,
  `MeasureTheory.IsLPGradientKernel`, `MeasureTheory.IsLPGradientKernel.isLittlewoodPaleyKernel`
* `MeasureTheory.isLPGradientKernel_timeDeriv_poissonKernel`,
  `MeasureTheory.isLPGradientKernel_spatialDeriv_poissonKernel`,
  `MeasureTheory.not_isLittlewoodPaleyKernel_poissonKernel`
* `MeasureTheory.lpDilate`, `MeasureTheory.abs_lpDilate_le_div_add_rpow`,
  `MeasureTheory.abs_lpDilate_le_inv_rpow`, `MeasureTheory.abs_lpDilate_sub_le`,
  `MeasureTheory.lpConv`, `MeasureTheory.integrable_lpConv_of_tail`,
  `MeasureTheory.lusinConeMeasure`, `MeasureTheory.lpGFunction`, `MeasureTheory.lpLusinArea`,
  `MeasureTheory.lpSteinFunction`, `MeasureTheory.lpSteinDilateArea`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section Helpers

private lemma lintegral_rpow_half_union_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {s t : Set α} (ht : MeasurableSet t) (hd : Disjoint s t) (hu : s ∪ t = Set.univ)
    (f : α → ℝ≥0∞) : (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x in s, f x ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x in t, f x ∂μ) ^ (1 / 2 : ℝ) := by
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hle : ∫⁻ x, f x ∂μ ≤
      ((∫⁻ x in s, f x ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x in t, f x ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [← setLIntegral_univ, ← hu, lintegral_union ht hd, ENNReal.rpow_two, add_sq', hsq, hsq]
    exact le_add_of_nonneg_right zero_le
  exact (ENNReal.rpow_le_rpow hle (by positivity)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)

private lemma div_rpow_neg_eq {d c m : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    (d / c) ^ (-m) = c ^ m * d ^ (-m) := by
  rw [Real.div_rpow hd hc, div_eq_mul_inv, ← Real.rpow_neg hc, neg_neg, mul_comm]

private lemma one_add_norm_inv_smul_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (u : E) (m : ℝ) : (1 + ‖t⁻¹ • u‖) ^ (-m) = t ^ m * (t + ‖u‖) ^ (-m) := by
  rw [show 1 + ‖t⁻¹ • u‖ = (t + ‖u‖) / t by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le]; field_simp,
    div_rpow_neg_eq (by positivity) ht.le]

private lemma rpow_half_lintegral_ofReal_sq_mul_add_le {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {g₁ g₂ g w : α → ℝ} (hg₁ : AEMeasurable g₁ μ) (hg₂ : AEMeasurable g₂ μ)
    (hw : AEMeasurable w μ) (hw_nn : ∀ᵐ a ∂μ, 0 ≤ w a) (hadd : ∀ᵐ a ∂μ, g a = g₁ a + g₂ a) :
    (∫⁻ a, ENNReal.ofReal (g a ^ 2 * w a) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ a, ENNReal.ofReal (g₁ a ^ 2 * w a) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ a, ENNReal.ofReal (g₂ a ^ 2 * w a) ∂μ) ^ (1 / 2 : ℝ) := by
  let u (h : α → ℝ) : α → ℝ≥0∞ := fun a ↦ ‖h a‖ₑ * (ENNReal.ofReal (w a)) ^ (1 / 2 : ℝ)
  have hsq (h : α → ℝ) : ∀ᵐ a ∂μ, ENNReal.ofReal (h a ^ 2 * w a) = u h a ^ (2 : ℝ) :=
    hw_nn.mono fun a _ ↦ by
      dsimp only [u]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_two, sq_abs]
  have hlhs : ∫⁻ a, ENNReal.ofReal (g a ^ 2 * w a) ∂μ ≤ ∫⁻ a, (u g₁ + u g₂) a ^ (2 : ℝ) ∂μ := by
    refine lintegral_mono_ae ((hsq g).and hadd |>.mono fun a ⟨hga, ha⟩ ↦ ?_)
    rw [hga]; simp only [Pi.add_apply, u]; rw [← add_mul]; gcongr
    rw [ha]; exact eNorm_add_le (g₁ a) (g₂ a)
  calc (∫⁻ a, ENNReal.ofReal (g a ^ 2 * w a) ∂μ) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ a, (u g₁ + u g₂) a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlhs (by positivity)
    _ ≤ (∫⁻ a, u g₁ a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
          (∫⁻ a, u g₂ a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_Lp_add_le (hg₁.eNorm.mul ((hw.ennreal_ofReal).pow_const _))
          (hg₂.eNorm.mul ((hw.ennreal_ofReal).pow_const _)) (by norm_num)
    _ = _ := by rw [lintegral_congr_ae (hsq g₁), lintegral_congr_ae (hsq g₂)]

end Helpers

/-! ### 1. Littlewood–Paley Kernel Classes, Gradient Criterion, and Poisson Witnesses -/

section KernelClasses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_toLp_one (x : E) :
    HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, (1 : ℝ)))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  let jx := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E ℝ)
  have h1 := (jx.hasFDerivAt (x := x)).fun_add
    (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), (1 : ℝ))) x)
  rw [show (fun y : E ↦ jx y + WithLp.toLp 2 ((0 : E), (1 : ℝ))) =
      fun y ↦ WithLp.toLp 2 (y, (1 : ℝ)) from funext fun y ↦
    (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext (by simp [jx]) (by simp [jx]))] at h1
  simpa using h1

private lemma contDiffAt_poissonUHS (x : E) :
    ContDiffAt ℝ ⊤ (toUpperHalfSpace fun (y : E) (s : ℝ) ↦ poissonKernel s y)
      (WithLp.toLp 2 (x, (1 : ℝ))) :=
  contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
    (show (0 : ℝ) < (WithLp.toLp 2 (x, (1 : ℝ))).snd from zero_lt_one))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A function `ψ : E → ℝ` is a **Littlewood–Paley kernel with explicit parameters**
`(δ, γ, C₁, C₂)` if `δ, γ, C₁, C₂ > 0`, `ψ ∈ L¹(E)`, `∫ ψ = 0`,
`|ψ x| ≤ C₁ (1 + ‖x‖)^{-(n + δ)}`, and Hölder continuity holds away from zero. -/
def IsLittlewoodPaleyKernelWith (ψ : E → ℝ) (δ γ C₁ C₂ : ℝ) : Prop :=
  0 < δ ∧ 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧ Integrable ψ volume ∧ (∫ x : E, ψ x = 0) ∧
    (∀ x : E, |ψ x| ≤ C₁ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ))) ∧
    (∀ x h : E, 2 * ‖h‖ ≤ ‖x‖ →
      |ψ (x + h) - ψ x| ≤ C₂ * (‖h‖ ^ γ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ + γ))))

theorem isLittlewoodPaleyKernelWith_def (ψ : E → ℝ) (δ γ C₁ C₂ : ℝ) :
    IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂ =
      (0 < δ ∧ 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧ Integrable ψ volume ∧ (∫ x : E, ψ x = 0) ∧
        (∀ x : E, |ψ x| ≤ C₁ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ))) ∧
        (∀ x h : E, 2 * ‖h‖ ≤ ‖x‖ →
          |ψ (x + h) - ψ x| ≤
            C₂ * (‖h‖ ^ γ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ + γ))))) := by rfl

section LPAPI
variable {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}

@[simp, grind =] theorem isLittlewoodPaleyKernelWith_iff :
    IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂ ↔
      0 < δ ∧ 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧ Integrable ψ volume ∧ (∫ x : E, ψ x = 0) ∧
        (∀ x : E, |ψ x| ≤ C₁ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ))) ∧
        (∀ x h : E, 2 * ‖h‖ ≤ ‖x‖ →
          |ψ (x + h) - ψ x| ≤
            C₂ * (‖h‖ ^ γ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ + γ)))) := Iff.rfl

theorem IsLittlewoodPaleyKernelWith.delta_pos (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    0 < δ := h.1

theorem IsLittlewoodPaleyKernelWith.gamma_pos (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    0 < γ := h.2.1

theorem IsLittlewoodPaleyKernelWith.c1_pos (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    0 < C₁ := h.2.2.1

theorem IsLittlewoodPaleyKernelWith.c2_pos (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    0 < C₂ := h.2.2.2.1

theorem IsLittlewoodPaleyKernelWith.integrable (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    Integrable ψ volume := h.2.2.2.2.1

theorem IsLittlewoodPaleyKernelWith.integral_eq_zero
    (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) : ∫ x : E, ψ x = 0 := h.2.2.2.2.2.1

theorem IsLittlewoodPaleyKernelWith.abs_le (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) (x : E) :
    |ψ x| ≤ C₁ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ)) := h.2.2.2.2.2.2.1 x

theorem IsLittlewoodPaleyKernelWith.abs_sub_le (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂)
    {x h' : E} (h2 : 2 * ‖h'‖ ≤ ‖x‖) :
    |ψ (x + h') - ψ x| ≤ C₂ * (‖h'‖ ^ γ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ + γ))) :=
  h.2.2.2.2.2.2.2 x h' h2

end LPAPI

/-- A function `ψ : E → ℝ` is a **Littlewood–Paley kernel** of decay `δ > 0` and Hölder
exponent `γ > 0` if `IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂` holds for some `C₁, C₂ > 0`. -/
def IsLittlewoodPaleyKernel (ψ : E → ℝ) (δ γ : ℝ) : Prop :=
  ∃ C₁ C₂ : ℝ, IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂

theorem isLittlewoodPaleyKernel_def (ψ : E → ℝ) (δ γ : ℝ) :
    IsLittlewoodPaleyKernel ψ δ γ =
      (∃ C₁ C₂ : ℝ, IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) := by rfl

section LPPropAPI
variable {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}

@[simp, grind =] theorem isLittlewoodPaleyKernel_iff :
    IsLittlewoodPaleyKernel ψ δ γ ↔ ∃ C₁ C₂ : ℝ, IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂ :=
  Iff.rfl

theorem IsLittlewoodPaleyKernelWith.isLittlewoodPaleyKernel
    (h : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) : IsLittlewoodPaleyKernel ψ δ γ := ⟨C₁, C₂, h⟩

theorem IsLittlewoodPaleyKernel.delta_pos (h : IsLittlewoodPaleyKernel ψ δ γ) : 0 < δ :=
  h.choose_spec.choose_spec.delta_pos

theorem IsLittlewoodPaleyKernel.gamma_pos (h : IsLittlewoodPaleyKernel ψ δ γ) : 0 < γ :=
  h.choose_spec.choose_spec.gamma_pos

theorem IsLittlewoodPaleyKernel.integrable (h : IsLittlewoodPaleyKernel ψ δ γ) :
    Integrable ψ volume := h.choose_spec.choose_spec.integrable

theorem IsLittlewoodPaleyKernel.integral_eq_zero (h : IsLittlewoodPaleyKernel ψ δ γ) :
    ∫ x : E, ψ x = 0 := h.choose_spec.choose_spec.integral_eq_zero

/-- Every Littlewood–Paley kernel is continuous away from the origin. -/
theorem IsLittlewoodPaleyKernel.continuousOn_compl_zero (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    ContinuousOn ψ ({0} : Set E)ᶜ := by
  obtain ⟨_, C₂, hw⟩ := hψ
  intro x hx; have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [continuousWithinAt_iff_continuousAt (isOpen_compl_singleton.mem_nhds hx),
    Metric.continuousAt_iff]
  intro ε hε; set A : ℝ := C₂ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ + γ))
  have hA : 0 < A := mul_pos hw.c2_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨min (‖x‖ / 2) ((ε / (2 * A)) ^ γ⁻¹),
    lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy2 : ‖y - x‖ ^ γ ≤ ε / (2 * A) :=
    (Real.rpow_le_rpow (norm_nonneg _) (hy.trans_le (min_le_right _ _)).le
      hw.gamma_pos.le).trans_eq (Real.rpow_inv_rpow (by positivity) hw.gamma_pos.ne')
  have hsub := hw.abs_sub_le (x := x) (h' := y - x)
    (by linarith [hy.trans_le (min_le_left _ _)]); rw [add_sub_cancel] at hsub
  calc ‖ψ y - ψ x‖ = |ψ y - ψ x| := Real.norm_eq_abs _
    _ ≤ A * ‖y - x‖ ^ γ := by dsimp [A]; linarith
    _ ≤ A * (ε / (2 * A)) := mul_le_mul_of_nonneg_left hy2 hA.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Every Littlewood–Paley kernel is strongly measurable without an extra measurability binder. -/
theorem IsLittlewoodPaleyKernel.stronglyMeasurable (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    StronglyMeasurable ψ :=
  hψ.continuousOn_compl_zero.stronglyMeasurable_of_countable_compl (by simp)

/-- Every Littlewood–Paley kernel is Borel measurable. -/
theorem IsLittlewoodPaleyKernel.measurable (hψ : IsLittlewoodPaleyKernel ψ δ γ) : Measurable ψ :=
  hψ.stronglyMeasurable.measurable

end LPPropAPI

/-- The zero function is a Littlewood–Paley kernel for any `δ, γ > 0`. -/
theorem isLittlewoodPaleyKernel_zero {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    IsLittlewoodPaleyKernel (0 : E → ℝ) δ γ :=
  ⟨1, 1, hδ, hγ, zero_lt_one, zero_lt_one, integrable_zero _ _ _, by simp,
    fun _ ↦ by simp only [Pi.zero_apply, abs_zero, one_mul]; positivity,
    fun _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, abs_zero, one_mul]; positivity⟩

/-- Scaling a Littlewood–Paley kernel by a real constant preserves the kernel class. -/
theorem IsLittlewoodPaleyKernel.const_mul {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) (c : ℝ) :
    IsLittlewoodPaleyKernel (fun x ↦ c * ψ x) δ γ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isLittlewoodPaleyKernel_zero (E := E) hψ.delta_pos hψ.gamma_pos
  obtain ⟨C₁, C₂, hw⟩ := hψ
  refine ⟨|c| * C₁, |c| * C₂, hw.delta_pos, hw.gamma_pos, mul_pos (abs_pos.mpr hc) hw.c1_pos,
    mul_pos (abs_pos.mpr hc) hw.c2_pos, hw.integrable.const_mul c,
    by rw [integral_const_mul, hw.integral_eq_zero, mul_zero],
    fun x ↦ by
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hw.abs_le x) (abs_nonneg _),
    fun x h h2 ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw.abs_sub_le h2) (abs_nonneg _)⟩

/-- Negating a Littlewood–Paley kernel preserves the kernel class. -/
theorem IsLittlewoodPaleyKernel.neg {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) : IsLittlewoodPaleyKernel (-ψ) δ γ := by
  rw [show (-ψ : E → ℝ) = fun x ↦ (-1 : ℝ) * ψ x from funext fun _ ↦ neg_eq_neg_one_mul _]
  exact hψ.const_mul (-1)

/-- Gradient criterion for Littlewood–Paley kernels (`δ = γ = 1`). -/
def IsLPGradientKernel (ψ : E → ℝ) : Prop :=
  Integrable ψ volume ∧ (∫ x : E, ψ x = 0) ∧ Differentiable ℝ ψ ∧
    (∃ C₁ > 0, ∀ x : E, |ψ x| ≤ C₁ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 1))) ∧
    (∃ C₂ > 0, ∀ x : E, ‖fderiv ℝ ψ x‖ ≤ C₂ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 2)))

theorem isLPGradientKernel_def (ψ : E → ℝ) :
    IsLPGradientKernel ψ =
      (Integrable ψ volume ∧ (∫ x : E, ψ x = 0) ∧ Differentiable ℝ ψ ∧
        (∃ C₁ > 0, ∀ x : E, |ψ x| ≤ C₁ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 1))) ∧
        (∃ C₂ > 0, ∀ x : E, ‖fderiv ℝ ψ x‖ ≤ C₂ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 2)))) := by
  rfl

@[simp, grind =] theorem isLPGradientKernel_iff {ψ : E → ℝ} :
    IsLPGradientKernel ψ ↔
      Integrable ψ volume ∧ (∫ x : E, ψ x = 0) ∧ Differentiable ℝ ψ ∧
        (∃ C₁ > 0, ∀ x : E, |ψ x| ≤ C₁ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 1))) ∧
        (∃ C₂ > 0, ∀ x : E, ‖fderiv ℝ ψ x‖ ≤ C₂ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 2))) :=
  Iff.rfl

theorem IsLPGradientKernel.integrable {ψ : E → ℝ} (h : IsLPGradientKernel ψ) :
    Integrable ψ volume := h.1

theorem IsLPGradientKernel.integral_eq_zero {ψ : E → ℝ} (h : IsLPGradientKernel ψ) :
    ∫ x : E, ψ x = 0 := h.2.1

theorem IsLPGradientKernel.differentiable {ψ : E → ℝ} (h : IsLPGradientKernel ψ) :
    Differentiable ℝ ψ := h.2.2.1

/-- **Gradient criterion**: every `IsLPGradientKernel ψ` is a Littlewood–Paley kernel with
exponents `δ = 1` and `γ = 1`. -/
theorem IsLPGradientKernel.isLittlewoodPaleyKernel {ψ : E → ℝ} (h : IsLPGradientKernel ψ) :
    IsLittlewoodPaleyKernel ψ 1 1 := by
  rcases h with ⟨hint, hzero, hdiff, ⟨C₁, hC₁, hbd1⟩, ⟨C₂, hC₂, hbd2⟩⟩
  set n : ℝ := (finrank ℝ E : ℝ); have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨C₁, C₂ * (2 : ℝ) ^ (n + 2), zero_lt_one, zero_lt_one, hC₁, by positivity,
    hint, hzero, hbd1, fun x h' h2 ↦ ?_⟩
  set M : ℝ := C₂ * (2 : ℝ) ^ (n + 2) * (1 + ‖x‖) ^ (-(n + 2))
  have hm : ∀ z ∈ segment ℝ x (x + h'), ‖fderiv ℝ ψ z‖ ≤ M := by
    intro z hz; rcases (segment_eq_image ℝ x (x + h')).symm ▸ hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hzx : ‖x‖ / 2 ≤ ‖(1 - t) • x + t • (x + h')‖ := by
      rw [show (1 - t) • x + t • (x + h') = x + t • h' by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]]
      have htri := norm_le_norm_sub_add x (-(t • h'))
      have hth : ‖t • h'‖ ≤ ‖h'‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0]; exact mul_le_of_le_one_left (norm_nonneg h') ht1
      simp only [sub_neg_eq_add, norm_neg] at htri; linarith
    have hpow : (1 + ‖(1 - t) • x + t • (x + h')‖) ^ (-(n + 2)) ≤
        (2 : ℝ) ^ (n + 2) * (1 + ‖x‖) ^ (-(n + 2)) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_nonneg x])
        (by linarith)).trans_eq (div_rpow_neg_eq (by positivity) zero_le_two)
    exact (hbd2 _).trans ((mul_le_mul_of_nonneg_left hpow hC₂.le).trans_eq (by dsimp [M]; ring))
  have hmv := (convex_segment x (x + h')).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) hm (left_mem_segment ℝ x (x + h')) (right_mem_segment ℝ x (x + h'))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at hmv
  refine hmv.trans_eq ?_; rw [Real.rpow_one, show -(n + 1 + 1) = -(n + 2) by ring]; dsimp [M]; ring

private lemma isLPGradientKernel_poissonFDeriv (v : WithLp 2 (E × ℝ))
    (hint : Integrable (fun x : E ↦ fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦
      poissonKernel s y)) (WithLp.toLp 2 (x, (1 : ℝ))) v) volume)
    (hzero : ∫ x : E, fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦
      poissonKernel s y)) (WithLp.toLp 2 (x, (1 : ℝ))) v = 0) :
    IsLPGradientKernel (fun x : E ↦ fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦
      poissonKernel s y)) (WithLp.toLp 2 (x, (1 : ℝ))) v) := by
  let u := toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y)
  let jx := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E ℝ)
  let ι₁ : E → WithLp 2 (E × ℝ) := fun x ↦ WithLp.toLp 2 (x, (1 : ℝ))
  have hjx_norm : ‖jx‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [jx]
  have hdiff_du (x : E) : DifferentiableAt ℝ (fderiv ℝ u) (ι₁ x) :=
    ((contDiffAt_poissonUHS x).fderiv_right (m := ⊤) (by simp)).differentiableAt (by simp)
  have hdiff : Differentiable ℝ (fun x : E ↦ fderiv ℝ u (ι₁ x) v) := fun x ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hdiff_du x).hasFDerivAt.comp x (hasFDerivAt_toLp_one x))).differentiableAt
  have happ : ‖(ContinuousLinearMap.apply ℝ ℝ v : (WithLp 2 (E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L ↦ by
      simpa only [ContinuousLinearMap.apply_apply, mul_comm ‖v‖] using L.le_opNorm v
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  obtain ⟨C₂, hC₂, hbd2⟩ := exists_norm_fderiv_fderiv_poissonKernel_le (E := E)
  refine ⟨hint, hzero, hdiff, ⟨C₁ * (‖v‖ + 1), by positivity, fun x ↦ ?_⟩,
    ⟨C₂ * (‖v‖ + 1), by positivity, fun x ↦ ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ u (ι₁ x) v‖ ≤ ‖fderiv ℝ u (ι₁ x)‖ * ‖v‖ := (fderiv ℝ u (ι₁ x)).le_opNorm v
      _ ≤ (C₁ * (‖x‖ + 1) ^ (-((finrank ℝ E : ℝ) + 1))) * (‖v‖ + 1) := by
          gcongr; exacts [hbd1 x zero_lt_one, by linarith [norm_nonneg v]]
      _ = C₁ * (‖v‖ + 1) * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
          rw [add_comm 1 ‖x‖]; ring
  · have hcomp : fderiv ℝ (fun y : E ↦ fderiv ℝ u (ι₁ y) v) x =
        (ContinuousLinearMap.apply ℝ ℝ v).comp ((fderiv ℝ (fderiv ℝ u) (ι₁ x)).comp jx) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        ((hdiff_du x).hasFDerivAt.comp x (hasFDerivAt_toLp_one x))).fderiv
    change ‖fderiv ℝ (fun y : E ↦ fderiv ℝ u (ι₁ y) v) x‖ ≤ _
    rw [hcomp]
    calc ‖(ContinuousLinearMap.apply ℝ ℝ v).comp ((fderiv ℝ (fderiv ℝ u) (ι₁ x)).comp jx)‖
        ≤ ‖(ContinuousLinearMap.apply ℝ ℝ v : (WithLp 2 (E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ)‖ *
            (‖fderiv ℝ (fderiv ℝ u) (ι₁ x)‖ * ‖jx‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (‖v‖ + 1) * (C₂ * (‖x‖ + 1) ^ (-((finrank ℝ E : ℝ) + 2)) * 1) := by
          gcongr; exacts [happ.trans (by linarith [norm_nonneg v]), hbd2 x zero_lt_one]
      _ = C₂ * (‖v‖ + 1) * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 2)) := by
          rw [add_comm 1 ‖x‖]; ring

/-- The time derivative `x ↦ ∂_t P_t(x)|_{t=1}` of the Poisson kernel satisfies
`IsLPGradientKernel`. -/
theorem isLPGradientKernel_timeDeriv_poissonKernel :
    IsLPGradientKernel (fun x : E ↦ deriv (fun s : ℝ ↦ poissonKernel s x) 1) := by
  let u := toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y)
  let v₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  have heq : (fun x : E ↦ deriv (fun s : ℝ ↦ poissonKernel s x) 1) =
      fun x : E ↦ fderiv ℝ u (WithLp.toLp 2 (x, (1 : ℝ))) v₀ := by
    ext x
    let jt := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
    have hslice : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) v₀ 1 := by
      have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) 1).fun_add
        (jt.hasFDerivAt (x := 1))).hasDerivAt
      rw [show (fun s : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt s) = fun s ↦ WithLp.toLp 2 (x, s)
        from funext fun s ↦ (WithLp.equiv 2 (E × ℝ)).injective
          (Prod.ext (by simp [jt]) (by simp [jt]))] at h1
      simpa [jt, v₀] using h1
    exact (((contDiffAt_poissonUHS x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 1
      hslice).deriv
  rw [heq]
  exact isLPGradientKernel_poissonFDeriv v₀
    (heq ▸ integrable_timeDeriv_poissonKernel (E := E) zero_lt_one)
    (heq ▸ integral_timeDeriv_poissonKernel (E := E) zero_lt_one)

/-- The time derivative `x ↦ ∂_t P_t(x)|_{t=1}` is a Littlewood–Paley kernel (`δ = γ = 1`). -/
theorem isLittlewoodPaleyKernel_timeDeriv_poissonKernel :
    IsLittlewoodPaleyKernel (fun x : E ↦ deriv (fun s : ℝ ↦ poissonKernel s x) 1) 1 1 :=
  (isLPGradientKernel_timeDeriv_poissonKernel (E := E)).isLittlewoodPaleyKernel

/-- Every directional spatial derivative `x ↦ ∂_e P_1(x)` of the Poisson kernel satisfies
`IsLPGradientKernel`. -/
theorem isLPGradientKernel_spatialDeriv_poissonKernel (e : E) :
    IsLPGradientKernel (fun x : E ↦ fderiv ℝ (fun y : E ↦ poissonKernel 1 y) x e) := by
  let u := toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y)
  let jx := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E ℝ)
  have heq : (fun x : E ↦ fderiv ℝ (fun y : E ↦ poissonKernel 1 y) x e) =
      fun x : E ↦ fderiv ℝ u (WithLp.toLp 2 (x, (1 : ℝ))) (jx e) := by
    ext x; exact congrArg (fun L : E →L[ℝ] ℝ ↦ L e)
      (((contDiffAt_poissonUHS x).differentiableAt (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_toLp_one x)).fderiv
  rw [heq]
  have hint := (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp
    (integrable_spatialFDeriv_poissonKernel (E := E) zero_lt_one)
  have hzero : ∫ x : E, fderiv ℝ (fun y : E ↦ poissonKernel 1 y) x e = 0 := by
    rw [← ContinuousLinearMap.integral_apply
      (integrable_spatialFDeriv_poissonKernel (E := E) zero_lt_one) e,
      integral_spatialFDeriv_poissonKernel (E := E) zero_lt_one, zero_apply]
  exact isLPGradientKernel_poissonFDeriv (jx e) (heq ▸ hint) (heq ▸ hzero)

/-- Every directional spatial derivative `x ↦ ∂_e P_1(x)` is a Littlewood–Paley kernel
(`δ = γ = 1`). -/
theorem isLittlewoodPaleyKernel_spatialDeriv_poissonKernel (e : E) :
    IsLittlewoodPaleyKernel (fun x : E ↦ fderiv ℝ (fun y : E ↦ poissonKernel 1 y) x e) 1 1 :=
  (isLPGradientKernel_spatialDeriv_poissonKernel e).isLittlewoodPaleyKernel

/-- Negative witness: `poissonKernel 1` is not a Littlewood–Paley kernel since `∫ P_1 = 1 ≠ 0`. -/
theorem not_isLittlewoodPaleyKernel_poissonKernel (δ γ : ℝ) :
    ¬ IsLittlewoodPaleyKernel (poissonKernel 1 : E → ℝ) δ γ := fun h ↦
  one_ne_zero ((integral_poissonKernel (E := E) zero_lt_one).symm.trans h.integral_eq_zero)

end KernelClasses

/-! ### 2. Dilation, Convolution, Lusin Cone Measure, and Square Operators -/

section DilateBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `L¹`-normalized dilation `ψ_t(x) = t^{-n} ψ(t⁻¹ • x)` for `t > 0`, and `0` for `t ≤ 0`. -/
def lpDilate (ψ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  if 0 < t then t ^ (-(finrank ℝ E : ℝ)) * ψ (t⁻¹ • x) else 0

theorem lpDilate_def (ψ : E → ℝ) (t : ℝ) (x : E) :
    lpDilate ψ t x = if 0 < t then t ^ (-(finrank ℝ E : ℝ)) * ψ (t⁻¹ • x) else 0 := by rfl

theorem lpDilate_of_pos (ψ : E → ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    lpDilate ψ t x = t ^ (-(finrank ℝ E : ℝ)) * ψ (t⁻¹ • x) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem lpDilate_of_nonpos (ψ : E → ℝ) {t : ℝ} (ht : t ≤ 0) (x : E) : lpDilate ψ t x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le.mpr h)

@[simp] theorem lpDilate_zero_fun (t : ℝ) (x : E) : lpDilate (0 : E → ℝ) t x = 0 := by
  simp [lpDilate_def]

theorem lpDilate_const_mul (c : ℝ) (ψ : E → ℝ) (t : ℝ) (x : E) :
    lpDilate (fun y ↦ c * ψ y) t x = c * lpDilate ψ t x := by
  by_cases ht : 0 < t
  · rw [lpDilate_of_pos _ ht, lpDilate_of_pos _ ht]; ring
  · rw [lpDilate_of_nonpos _ (not_lt.mp ht), lpDilate_of_nonpos _ (not_lt.mp ht), mul_zero]

theorem lpDilate_neg (ψ : E → ℝ) (t : ℝ) (x : E) : lpDilate (-ψ) t x = -lpDilate ψ t x := by
  rw [show (-ψ : E → ℝ) = fun y ↦ (-1 : ℝ) * ψ y from funext fun _ ↦ neg_eq_neg_one_mul _,
    lpDilate_const_mul, neg_one_mul]

/-- Pointwise decay bound for `lpDilate`: `|ψ_t(x)| ≤ C₁ t^δ / (t + ‖x‖)^{n + δ}` for `t > 0`. -/
theorem abs_lpDilate_le_div_add_rpow {ψ : E → ℝ} {C₁ δ : ℝ}
    (hψ : ∀ u : E, |ψ u| ≤ C₁ * (1 + ‖u‖) ^ (-((finrank ℝ E : ℝ) + δ)))
    {t : ℝ} (ht : 0 < t) (x : E) :
    |lpDilate ψ t x| ≤ C₁ * t ^ δ / (t + ‖x‖) ^ ((finrank ℝ E : ℝ) + δ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  rw [lpDilate_of_pos _ ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  refine (mul_le_mul_of_nonneg_left (hψ _) (Real.rpow_pos_of_pos ht _).le).trans_eq ?_
  rw [one_add_norm_inv_smul_rpow ht x (n + δ), mul_left_comm (t ^ (-(finrank ℝ E : ℝ))) C₁,
    ← mul_assoc (t ^ (-(finrank ℝ E : ℝ))), ← Real.rpow_add ht,
    show -(finrank ℝ E : ℝ) + (n + δ) = δ by dsimp [n]; ring,
    ← mul_assoc C₁, Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- Uniform on-diagonal bound `|ψ_t(x)| ≤ C₁ t^{-n}` for `t > 0`. -/
theorem abs_lpDilate_le_inv_rpow {ψ : E → ℝ} {C₁ δ : ℝ} (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ)
    (hψ : ∀ u : E, |ψ u| ≤ C₁ * (1 + ‖u‖) ^ (-((finrank ℝ E : ℝ) + δ)))
    {t : ℝ} (ht : 0 < t) (x : E) : |lpDilate ψ t x| ≤ C₁ * t ^ (-(finrank ℝ E : ℝ)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  refine (abs_lpDilate_le_div_add_rpow hψ ht x).trans ?_
  have hden := Real.rpow_le_rpow_of_nonpos ht (by linarith [norm_nonneg x] : t ≤ t + ‖x‖)
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)] : -(n + δ) ≤ 0)
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  calc C₁ * t ^ δ * (t + ‖x‖) ^ (-(n + δ)) ≤ C₁ * t ^ δ * t ^ (-(n + δ)) := by gcongr
    _ = C₁ * t ^ (-n) := by rw [mul_assoc, ← Real.rpow_add ht]; congr 2; ring

/-- Pointwise Hölder regularity bound for `lpDilate`: when `t > 0` and `2 * ‖u - v‖ ≤ ‖v‖`,
`|ψ_t(u) - ψ_t(v)| ≤ C₂ ‖u - v‖^γ t^δ / (t + ‖v‖)^{n + δ + γ}`. -/
theorem abs_lpDilate_sub_le {ψ : E → ℝ} {δ γ C₂ : ℝ}
    (hsub_bd : ∀ x h' : E, 2 * ‖h'‖ ≤ ‖x‖ →
      |ψ (x + h') - ψ x| ≤ C₂ * (‖h'‖ ^ γ * (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + δ + γ))))
    {t : ℝ} (ht : 0 < t) {u v : E} (h2 : 2 * ‖u - v‖ ≤ ‖v‖) :
    |lpDilate ψ t u - lpDilate ψ t v| ≤
      C₂ * ‖u - v‖ ^ γ * t ^ δ / (t + ‖v‖) ^ ((finrank ℝ E : ℝ) + δ + γ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  rw [lpDilate_of_pos ψ ht, lpDilate_of_pos ψ ht, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht _)]
  have h2t : 2 * ‖t⁻¹ • (u - v)‖ ≤ ‖t⁻¹ • v‖ := by
    rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, ← mul_assoc,
      mul_comm 2 t⁻¹, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
  have hsub := hsub_bd (t⁻¹ • v) (t⁻¹ • (u - v)) h2t; rw [← smul_add, add_sub_cancel] at hsub
  have hnrm : ‖t⁻¹ • (u - v)‖ ^ γ = t ^ (-γ) * ‖u - v‖ ^ γ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  refine (mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos ht _).le).trans_eq ?_
  rw [hnrm, one_add_norm_inv_smul_rpow ht v (n + δ + γ)]
  calc t ^ (-n) * (C₂ * (t ^ (-γ) * ‖u - v‖ ^ γ * (t ^ (n + δ + γ) * (t + ‖v‖) ^ (-(n + δ + γ)))))
      = C₂ * ‖u - v‖ ^ γ * (t ^ (-n) * t ^ (-γ) * t ^ (n + δ + γ)) *
          (t + ‖v‖) ^ (-(n + δ + γ)) := by ring
    _ = C₂ * ‖u - v‖ ^ γ * t ^ δ / (t + ‖v‖) ^ (n + δ + γ) := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht, show -n + -γ + (n + δ + γ) = δ by ring,
          Real.rpow_neg (by positivity), div_eq_mul_inv]

end DilateBasic

section LusinCone

/-- The **Lusin cone measure** on `E × (0, ∞)` with density `t^{-(n + 1)} dx dt` restricted to
the cone `{(u, t) : ‖u‖ < t}`. -/
def lusinConeMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (E × ℝ) :=
  (((volume : Measure E).prod (volume.restrict (Set.Ioi (0 : ℝ)))).restrict
    {p : E × ℝ | ‖p.1‖ < p.2}).withDensity
      (fun p ↦ ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1))))

theorem lusinConeMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    lusinConeMeasure E =
      (((volume : Measure E).prod (volume.restrict (Set.Ioi (0 : ℝ)))).restrict
        {p : E × ℝ | ‖p.1‖ < p.2}).withDensity
          (fun p ↦ ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1)))) := by rfl

/-- The Lusin cone measure is σ-finite. -/
instance isSigmaFinite_lusinConeMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    SigmaFinite (lusinConeMeasure E) :=
  SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

theorem ae_mem_lusinConeMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∀ᵐ p ∂lusinConeMeasure E, ‖p.1‖ < p.2 ∧ 0 < p.2 := by
  rw [lusinConeMeasure_def]; refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have hs : MeasurableSet {p : E × ℝ | ‖p.1‖ < p.2} :=
    measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd
  exact (ae_restrict_mem hs).and (ae_mono Measure.restrict_le_self
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lintegral_lusinConeMeasure (f : E × ℝ → ℝ≥0∞) :
    ∫⁻ p, f p ∂lusinConeMeasure E =
      ∫⁻ p in {p : E × ℝ | ‖p.1‖ < p.2},
        f p * ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1)))
          ∂((volume : Measure E).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hw : Measurable fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1))) :=
    (measurable_snd.pow_const _).ennreal_ofReal
  rw [lusinConeMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]; simp_rw [Pi.mul_apply, mul_comm]

theorem lintegral_lusinConeMeasure_eq_prod {f : E × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f ((volume : Measure E).prod (volume.restrict (Set.Ioi (0 : ℝ))))) :
    ∫⁻ p, f p ∂lusinConeMeasure E = ∫⁻ t in Set.Ioi (0 : ℝ),
      (∫⁻ u in ball (0 : E) t, f (u, t) ∂volume) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume := by
  let cone : Set (E × ℝ) := {p : E × ℝ | ‖p.1‖ < p.2}
  have hcone : MeasurableSet cone :=
    measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd
  have hw : Measurable fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1))) :=
    (measurable_snd.pow_const _).ennreal_ofReal
  rw [lintegral_lusinConeMeasure, ← lintegral_indicator hcone,
    show (fun p : E × ℝ ↦ f p * ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1)))) =
      f * (fun p ↦ ENNReal.ofReal (p.2 ^ (-((finrank ℝ E : ℝ) + 1)))) from rfl,
    lintegral_prod_symm _ ((hf.mul hw.aemeasurable).indicator hcone)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ ball (0 : E) t
  · rw [Set.indicator_of_mem (by simpa [cone, mem_ball, dist_zero_right] using hu),
      Set.indicator_of_mem hu]; rfl
  · rw [Set.indicator_of_notMem (by simpa [cone, mem_ball, dist_zero_right] using hu),
      Set.indicator_of_notMem hu, zero_mul]

end LusinCone

section DilateAndConv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integrable_lpDilate {ψ : E → ℝ} (hψ : Integrable ψ volume) (t : ℝ) :
    Integrable (lpDilate ψ t) volume := by
  by_cases ht : 0 < t
  · rw [show lpDilate ψ t = fun x ↦ t ^ (-(finrank ℝ E : ℝ)) * ψ (t⁻¹ • x) from
      funext (lpDilate_of_pos ψ ht)]
    exact ((integrable_comp_smul_iff (volume : Measure E) ψ
      (inv_ne_zero ht.ne')).mpr hψ).const_mul _
  · rw [show lpDilate ψ t = 0 from funext (lpDilate_of_nonpos ψ (not_lt.mp ht))]
    exact integrable_zero _ _ _

theorem integral_lpDilate_eq_zero {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0) (t : ℝ) :
    ∫ x : E, lpDilate ψ t x = 0 := by
  by_cases ht : 0 < t
  · rw [show lpDilate ψ t = fun x ↦ t ^ (-(finrank ℝ E : ℝ)) * ψ (t⁻¹ • x) from
      funext (lpDilate_of_pos ψ ht), integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E)) ψ ht.le,
      hzero, smul_zero, mul_zero]
  · simp [lpDilate_of_nonpos ψ (not_lt.mp ht)]

/-- Continuous Littlewood–Paley convolution `(ψ_t * f)(x) = ∫_E ψ_t(x - y) f(y) dy`. -/
def lpConv (ψ f : E → ℝ) (t : ℝ) (x : E) : ℝ := ∫ y : E, lpDilate ψ t (x - y) * f y

theorem lpConv_def (ψ f : E → ℝ) (t : ℝ) (x : E) :
    lpConv ψ f t x = ∫ y : E, lpDilate ψ t (x - y) * f y := by rfl

@[simp] theorem lpConv_zero_left (f : E → ℝ) (t : ℝ) (x : E) : lpConv 0 f t x = 0 := by
  simp [lpConv_def]

@[simp] theorem lpConv_zero_right (ψ : E → ℝ) (t : ℝ) (x : E) : lpConv ψ 0 t x = 0 := by
  simp [lpConv_def]

theorem lpConv_of_nonpos (ψ f : E → ℝ) {t : ℝ} (ht : t ≤ 0) (x : E) :
    lpConv ψ f t x = 0 := by simp [lpConv_def, lpDilate_of_nonpos ψ ht]

theorem lpConv_const_mul_right (ψ f : E → ℝ) (c : ℝ) (t : ℝ) (x : E) :
    lpConv ψ (fun y ↦ c * f y) t x = c * lpConv ψ f t x := by
  simp only [lpConv_def, mul_left_comm _ c, integral_const_mul]

theorem lpConv_smul_right (ψ f : E → ℝ) (c : ℝ) (t : ℝ) (x : E) :
    lpConv ψ (c • f) t x = c * lpConv ψ f t x := lpConv_const_mul_right ψ f c t x

theorem lpConv_const {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0) (c : ℝ) (t : ℝ) (x : E) :
    lpConv ψ (fun _ : E ↦ c) t x = 0 := by
  rw [lpConv_def, integral_mul_const,
    integral_sub_left_eq_self (fun y : E ↦ lpDilate ψ t y) volume x,
    integral_lpDilate_eq_zero hzero t, zero_mul]

/-- Tail integrability criterion for `lpConv`: if `|ψ(u)| ≤ C₁ (1 + ‖u‖)^{-(n+δ)}` and
`(1 + ‖y‖)^{-(n+δ)} |f(y)| ∈ L¹(E)`, then `y ↦ ψ_t(x - y) f(y)` is integrable for `t > 0`. -/
theorem integrable_lpConv_of_tail {ψ f : E → ℝ} {C₁ δ : ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) (hf_meas : AEStronglyMeasurable f volume)
    (hC₁ : 0 ≤ C₁) (hψ : ∀ u : E, |ψ u| ≤ C₁ * (1 + ‖u‖) ^ (-((finrank ℝ E : ℝ) + δ)))
    (hf : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ)) * |f y|) volume)
    {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f y) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hT : QuasiMeasurePreserving (fun y : E ↦ t⁻¹ • (x - y)) volume volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero ht.ne')).comp
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hmeas : AEStronglyMeasurable (fun y : E ↦ lpDilate ψ t (x - y) * f y) volume := by
    simp_rw [lpDilate_of_pos ψ ht]
    exact ((hψ_meas.comp_quasiMeasurePreserving hT).const_mul _).mul hf_meas
  have hbd : ∃ Cx ≥ 0, ∀ y : E,
      (1 + ‖t⁻¹ • (x - y)‖) ^ (-(n + δ)) ≤ Cx * (1 + ‖y‖) ^ (-(n + δ)) := by
    rcases le_or_gt 0 (n + δ) with hnd | hnd
    · set M : ℝ := max ((1 + ‖x‖) / t) 1; have hM : 1 ≤ M := le_max_right _ _
      have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
      refine ⟨(M * t) ^ (n + δ), by positivity, fun y ↦ ?_⟩
      have hty : t * (1 + ‖t⁻¹ • (x - y)‖) = t + ‖x - y‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, mul_add, mul_one,
          mul_inv_cancel_left₀ ht.ne']
      have h1y : 1 + ‖y‖ ≤ M * (t * (1 + ‖t⁻¹ • (x - y)‖)) := by
        have h1x : 1 + ‖x‖ ≤ M * t := (div_le_iff₀ ht).mp (le_max_left _ _)
        have hxy : ‖x - y‖ ≤ M * ‖x - y‖ := le_mul_of_one_le_left (norm_nonneg _) hM
        have hnorm := norm_le_norm_sub_add y x; rw [norm_sub_rev] at hnorm; rw [hty]; linarith
      calc (1 + ‖t⁻¹ • (x - y)‖) ^ (-(n + δ))
          = t ^ (n + δ) * (t * (1 + ‖t⁻¹ • (x - y)‖)) ^ (-(n + δ)) := by
            rw [Real.mul_rpow ht.le (by positivity), ← mul_assoc, ← Real.rpow_add ht,
              add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ t ^ (n + δ) * ((1 + ‖y‖) / M) ^ (-(n + δ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
              ((div_le_iff₀' hM0).mpr h1y) (by linarith)) (Real.rpow_nonneg ht.le _)
        _ = (M * t) ^ (n + δ) * (1 + ‖y‖) ^ (-(n + δ)) := by
            rw [div_rpow_neg_eq (by positivity) hM0.le, Real.mul_rpow hM0.le ht.le]; ring
    · set M : ℝ := max (1 + t⁻¹ * ‖x‖) t⁻¹
      have hM0 : 0 < M := lt_of_lt_of_le (inv_pos.mpr ht) (le_max_right _ _)
      refine ⟨M ^ (-(n + δ)), by positivity, fun y ↦ ?_⟩
      have h1y : 1 + ‖t⁻¹ • (x - y)‖ ≤ M * (1 + ‖y‖) := by
        have h1 : 1 + t⁻¹ * ‖x‖ ≤ M := le_max_left _ _; have h2 : t⁻¹ ≤ M := le_max_right _ _
        have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
        nlinarith [norm_nonneg y, inv_pos.mpr ht]
      exact (Real.rpow_le_rpow (by positivity) h1y (by linarith)).trans_eq
        (Real.mul_rpow hM0.le (by positivity))
  obtain ⟨Cx, hCx, hpow⟩ := hbd
  refine (hf.const_mul (t ^ (-n) * C₁ * Cx)).mono' hmeas (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, lpDilate_of_pos ψ ht, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht _)]
  calc t ^ (-n) * |ψ (t⁻¹ • (x - y))| * |f y|
      ≤ t ^ (-n) * (C₁ * (1 + ‖t⁻¹ • (x - y)‖) ^ (-(n + δ))) * |f y| := by gcongr; exact hψ _
    _ ≤ t ^ (-n) * (C₁ * (Cx * (1 + ‖y‖) ^ (-(n + δ)))) * |f y| := by gcongr; exact hpow y
    _ = t ^ (-n) * C₁ * Cx * ((1 + ‖y‖) ^ (-(n + δ)) * |f y|) := by ring

theorem lpConv_add {ψ f₁ f₂ : E → ℝ} {t : ℝ} {x : E}
    (hf₁ : Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f₁ y) volume)
    (hf₂ : Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f₂ y) volume) :
    lpConv ψ (f₁ + f₂) t x = lpConv ψ f₁ t x + lpConv ψ f₂ t x := by
  simp only [lpConv_def, Pi.add_apply, mul_add]; exact integral_add hf₁ hf₂

theorem lpConv_sub {ψ f₁ f₂ : E → ℝ} {t : ℝ} {x : E}
    (hf₁ : Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f₁ y) volume)
    (hf₂ : Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f₂ y) volume) :
    lpConv ψ (f₁ - f₂) t x = lpConv ψ f₁ t x - lpConv ψ f₂ t x := by
  simp only [lpConv_def, Pi.sub_apply, mul_sub]; exact integral_sub hf₁ hf₂

theorem lpConv_add_const {ψ f : E → ℝ} (hψ : Integrable ψ volume) (hzero : ∫ x : E, ψ x = 0)
    {t : ℝ} {x : E} (hf : Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f y) volume) (c : ℝ) :
    lpConv ψ (fun y ↦ f y + c) t x = lpConv ψ f t x := by
  have hc : Integrable (fun y : E ↦ lpDilate ψ t (x - y) * c) volume :=
    ((integrable_lpDilate hψ t).comp_sub_left x).mul_const c
  change lpConv ψ (f + fun _ ↦ c) t x = lpConv ψ f t x
  rw [lpConv_add hf hc, lpConv_const hzero c t x, add_zero]

theorem stronglyMeasurable_lpConv {ψ f : E → ℝ}
    (hψ : AEStronglyMeasurable ψ volume) (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (Function.uncurry (lpConv ψ f)) := by
  let ψ₀ : E → ℝ := hψ.mk ψ; let f₀ : E → ℝ := hf.mk f
  have heq : Function.uncurry (lpConv ψ f) =
      fun p : ℝ × E ↦ ∫ y : E, lpDilate ψ₀ p.1 (p.2 - y) * f₀ y := by
    ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, lpConv_def]
    by_cases ht : 0 < t
    · refine integral_congr_ae ?_
      have hT : QuasiMeasurePreserving (fun y : E ↦ t⁻¹ • (x - y)) volume volume :=
        (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero ht.ne')).comp
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      filter_upwards [hT.ae_eq_comp hψ.ae_eq_mk, hf.ae_eq_mk] with y hy1 hy2
      dsimp only [Function.comp_apply] at hy1
      rw [lpDilate_of_pos ψ ht, lpDilate_of_pos ψ₀ ht, hy1, hy2]
    · simp [lpDilate_of_nonpos _ (not_lt.mp ht)]
  rw [heq]
  have hs : MeasurableSet {q : (ℝ × E) × E | 0 < q.1.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
  have hsm : Measurable fun q : (ℝ × E) × E ↦ q.1.1⁻¹ • (q.1.2 - q.2) :=
    ((measurable_fst.comp measurable_fst).inv).smul
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hdil : Measurable fun q : (ℝ × E) × E ↦ lpDilate ψ₀ q.1.1 (q.1.2 - q.2) :=
    Measurable.ite hs (((measurable_fst.comp measurable_fst).pow_const _).mul
      (hψ.stronglyMeasurable_mk.measurable.comp hsm)) measurable_const
  exact (hdil.mul (hf.stronglyMeasurable_mk.measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right

section ConeAndSquares

private lemma rpow_half_lintegral_Ioi_lpConv_add_le {ψ f₁ f₂ : E → ℝ}
    (hψ : AEStronglyMeasurable ψ volume) (hf₁ : AEStronglyMeasurable f₁ volume)
    (hf₂ : AEStronglyMeasurable f₂ volume)
    (hint : ∀ (t : ℝ) (y : E), 0 < t →
      Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₁ z) volume ∧
        Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₂ z) volume)
    {w : ℝ → E → ℝ} (hw : Measurable (Function.uncurry w))
    (hw_nn : ∀ (t : ℝ) (y : E), 0 < t → 0 ≤ w t y) :
    (∫⁻ t in Set.Ioi (0 : ℝ),
      (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ (f₁ + f₂) t y) ^ 2 * w t y) ∂volume) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f₁ t y) ^ 2 * w t y) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ) +
      (∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f₂ t y) ^ 2 * w t y) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  let wt : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (t ^ (-(n + 1)))) ^ (1 / 2 : ℝ)
  let I : (E → ℝ) → ℝ → ℝ≥0∞ := fun f t ↦
    (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 * w t y) ∂volume) ^ (1 / 2 : ℝ)
  have hmI (f : E → ℝ) (hf : AEStronglyMeasurable f volume) : Measurable (I f) :=
    (((((stronglyMeasurable_lpConv hψ hf).measurable.pow_const 2).mul
      hw).ennreal_ofReal).lintegral_prod_right).pow_const _
  have hwt_m : Measurable wt := ((measurable_id.pow_const _).ennreal_ofReal).pow_const _
  have hpt (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      I (f₁ + f₂) t * wt t ≤ I f₁ t * wt t + I f₂ t * wt t := by
    have hm (f : E → ℝ) (hf : AEStronglyMeasurable f volume) :
        AEMeasurable (fun y : E ↦ lpConv ψ f t y) volume :=
      ((stronglyMeasurable_lpConv hψ hf).measurable.comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    have hstep := rpow_half_lintegral_ofReal_sq_mul_add_le (μ := volume) (hm f₁ hf₁) (hm f₂ hf₂)
      (hw.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (.of_forall (hw_nn t · ht)) (.of_forall fun y ↦ lpConv_add (hint t y ht).1 (hint t y ht).2)
    exact (mul_le_mul_of_nonneg_right hstep zero_le).trans_eq (add_mul _ _ _)
  have hsq_eq (f : E → ℝ) (t : ℝ) : (I f t * wt t) ^ (2 : ℝ) =
      (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 * w t y) ∂volume) *
        ENNReal.ofReal (t ^ (-(n + 1))) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; dsimp [I, wt]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.rpow_one]
  simp_rw [← hsq_eq]
  calc (∫⁻ t in Set.Ioi (0 : ℝ), (I (f₁ + f₂) t * wt t) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ t in Set.Ioi (0 : ℝ),
          ((fun t ↦ I f₁ t * wt t) + fun t ↦ I f₂ t * wt t) t ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (setLIntegral_mono_ae' measurableSet_Ioi
          (.of_forall fun t ht ↦ ENNReal.rpow_le_rpow (hpt t ht) (by positivity))) (by positivity)
    _ ≤ _ := ENNReal.lintegral_Lp_add_le ((hmI f₁ hf₁).mul hwt_m).aemeasurable
        ((hmI f₂ hf₂).mul hwt_m).aemeasurable (by norm_num)

/-- Squared Littlewood–Paley `g`-function `∫₀^∞ |(ψ_t * f)(x)|² dt/t`. -/
def eLpGFunctionSq (ψ f : E → ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar

/-- Continuous Littlewood–Paley `g`-function `g(f)(x)`. -/
def lpGFunction (ψ f : E → ℝ) (x : E) : ℝ≥0∞ := (eLpGFunctionSq ψ f x) ^ (1 / 2 : ℝ)

/-- Small-scale truncated Littlewood–Paley `g`-function `g₀^r(f)(x)` over `(0, r)`. -/
def lpGFunctionZero (ψ f : E → ℝ) (r : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ t in Set.Iio r, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ)

/-- Large-scale truncated Littlewood–Paley `g`-function `g_∞^r(f)(x)` over `[r, ∞)`. -/
def lpGFunctionInfty (ψ f : E → ℝ) (r : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ici r, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ)

theorem eLpGFunctionSq_def (ψ f : E → ℝ) (x : E) :
    eLpGFunctionSq ψ f x = ∫⁻ t, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar := by rfl

theorem lpGFunction_def (ψ f : E → ℝ) (x : E) :
    lpGFunction ψ f x = (eLpGFunctionSq ψ f x) ^ (1 / 2 : ℝ) := by rfl

theorem lpGFunctionZero_def (ψ f : E → ℝ) (r : ℝ) (x : E) : lpGFunctionZero ψ f r x =
    (∫⁻ t in Set.Iio r, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ) := by
  rfl

theorem lpGFunctionInfty_def (ψ f : E → ℝ) (r : ℝ) (x : E) : lpGFunctionInfty ψ f r x =
    (∫⁻ t in Set.Ici r, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar) ^ (1 / 2 : ℝ) := by
  rfl

@[simp] theorem lpGFunction_zero_right (ψ : E → ℝ) (x : E) : lpGFunction ψ 0 x = 0 := by
  simp [lpGFunction_def, eLpGFunctionSq_def]

theorem lpGFunction_const {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0) (c : ℝ) (x : E) :
    lpGFunction ψ (fun _ : E ↦ c) x = 0 := by
  simp [lpGFunction_def, eLpGFunctionSq_def, lpConv_const hzero]

theorem lpGFunctionZero_le (ψ f : E → ℝ) (r : ℝ) (x : E) :
    lpGFunctionZero ψ f r x ≤ lpGFunction ψ f x :=
  ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)

theorem lpGFunctionInfty_le (ψ f : E → ℝ) (r : ℝ) (x : E) :
    lpGFunctionInfty ψ f r x ≤ lpGFunction ψ f x :=
  ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)

theorem lpGFunction_le_zero_add_infty (ψ f : E → ℝ) (r : ℝ) (x : E) :
    lpGFunction ψ f x ≤ lpGFunctionZero ψ f r x + lpGFunctionInfty ψ f r x :=
  lintegral_rpow_half_union_le measurableSet_Ici (Set.Iio_disjoint_Ici le_rfl) Set.Iio_union_Ici _

theorem lpGFunction_add_le {ψ f₁ f₂ : E → ℝ} (hψ : AEStronglyMeasurable ψ volume)
    (hf₁ : AEStronglyMeasurable f₁ volume) (hf₂ : AEStronglyMeasurable f₂ volume)
    (x : E) (hint : ∀ t : ℝ, 0 < t →
      Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f₁ y) volume ∧
        Integrable (fun y : E ↦ lpDilate ψ t (x - y) * f₂ y) volume) :
    lpGFunction ψ (f₁ + f₂) x ≤ lpGFunction ψ f₁ x + lpGFunction ψ f₂ x := by
  have hm (f : E → ℝ) (hf : AEStronglyMeasurable f volume) :
      AEMeasurable (fun t : ℝ ↦ lpConv ψ f t x) posMulHaar :=
    ((stronglyMeasurable_lpConv hψ hf).measurable.comp
      (measurable_id.prodMk measurable_const)).aemeasurable
  simpa [lpGFunction_def, eLpGFunctionSq_def] using rpow_half_lintegral_ofReal_sq_mul_add_le
    (w := fun _ ↦ (1 : ℝ)) (hm f₁ hf₁) (hm f₂ hf₂) aemeasurable_const
    (.of_forall fun _ ↦ zero_le_one)
    (ae_pos_posMulHaar.mono fun t ht ↦ lpConv_add (hint t ht).1 (hint t ht).2)

/-- Squared **Lusin area function** `∫_{Γ(x)} |(ψ_t * f)(y)|² t^{-(n + 1)} dy dt`. -/
def eLpLusinAreaSq (ψ f : E → ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ p : E × ℝ, ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E)

/-- Continuous **Lusin area function** `S(f)(x)`. -/
def lpLusinArea (ψ f : E → ℝ) (x : E) : ℝ≥0∞ := (eLpLusinAreaSq ψ f x) ^ (1 / 2 : ℝ)

/-- Small-scale truncated Lusin area function `S₀^r(f)(x)` over `{p : p.2 < r}`. -/
def lpLusinAreaZero (ψ f : E → ℝ) (r : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ p in {p : E × ℝ | p.2 < r},
    ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E)) ^ (1 / 2 : ℝ)

/-- Large-scale truncated Lusin area function `S_∞^r(f)(x)` over `{p : r ≤ p.2}`. -/
def lpLusinAreaInfty (ψ f : E → ℝ) (r : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ p in {p : E × ℝ | r ≤ p.2},
    ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E)) ^ (1 / 2 : ℝ)

theorem eLpLusinAreaSq_def (ψ f : E → ℝ) (x : E) : eLpLusinAreaSq ψ f x =
    ∫⁻ p : E × ℝ, ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E) := by
  rfl

theorem lpLusinArea_def (ψ f : E → ℝ) (x : E) :
    lpLusinArea ψ f x = (eLpLusinAreaSq ψ f x) ^ (1 / 2 : ℝ) := by rfl

theorem lpLusinAreaZero_def (ψ f : E → ℝ) (r : ℝ) (x : E) : lpLusinAreaZero ψ f r x =
    (∫⁻ p in {p : E × ℝ | p.2 < r},
      ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E)) ^ (1 / 2 : ℝ) := by
  rfl

theorem lpLusinAreaInfty_def (ψ f : E → ℝ) (r : ℝ) (x : E) : lpLusinAreaInfty ψ f r x =
    (∫⁻ p in {p : E × ℝ | r ≤ p.2},
      ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E)) ^ (1 / 2 : ℝ) := by
  rfl

theorem eLpLusinAreaSq_eq_lintegral_ball {ψ f : E → ℝ}
    (hψ : AEStronglyMeasurable ψ volume) (hf : AEStronglyMeasurable f volume) (x : E) :
    eLpLusinAreaSq ψ f x = ∫⁻ t in Set.Ioi (0 : ℝ),
      (∫⁻ y in ball x t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume := by
  have hm : Measurable fun p : E × ℝ ↦ ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) :=
    (((stronglyMeasurable_lpConv hψ hf).measurable.comp
      (measurable_snd.prodMk (measurable_const.add measurable_fst))).pow_const 2).ennreal_ofReal
  rw [eLpLusinAreaSq_def, lintegral_lusinConeMeasure_eq_prod hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (· * _) ?_
  conv_lhs => rw [← lintegral_indicator measurableSet_ball]
  conv_rhs => rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self
    (fun y : E ↦ (ball x t).indicator (fun z ↦ ENNReal.ofReal ((lpConv ψ f t z) ^ 2)) y) x]
  refine lintegral_congr fun u ↦ ?_; dsimp only
  by_cases hu : u ∈ ball (0 : E) t
  · rw [Set.indicator_of_mem hu,
      Set.indicator_of_mem (by simpa [mem_ball, dist_eq_norm] using hu)]
  · rw [Set.indicator_of_notMem hu,
      Set.indicator_of_notMem (by simpa [mem_ball, dist_eq_norm] using hu)]

@[simp] theorem lpLusinArea_zero_right (ψ : E → ℝ) (x : E) : lpLusinArea ψ 0 x = 0 := by
  simp [lpLusinArea_def, eLpLusinAreaSq_def]

theorem lpLusinArea_const {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0) (c : ℝ) (x : E) :
    lpLusinArea ψ (fun _ : E ↦ c) x = 0 := by
  simp [lpLusinArea_def, eLpLusinAreaSq_def, lpConv_const hzero]

theorem lpLusinAreaZero_le (ψ f : E → ℝ) (r : ℝ) (x : E) :
    lpLusinAreaZero ψ f r x ≤ lpLusinArea ψ f x :=
  ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)

theorem lpLusinAreaInfty_le (ψ f : E → ℝ) (r : ℝ) (x : E) :
    lpLusinAreaInfty ψ f r x ≤ lpLusinArea ψ f x :=
  ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)

theorem lpLusinArea_le_zero_add_infty (ψ f : E → ℝ) (r : ℝ) (x : E) :
    lpLusinArea ψ f x ≤ lpLusinAreaZero ψ f r x + lpLusinAreaInfty ψ f r x :=
  lintegral_rpow_half_union_le (measurableSet_le measurable_const measurable_snd)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (show r ≤ _ from h2) h1)
    (Set.ext fun p ↦ (lt_or_ge p.2 r).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])) _

theorem lpLusinArea_add_le {ψ f₁ f₂ : E → ℝ} (hψ : AEStronglyMeasurable ψ volume)
    (hf₁ : AEStronglyMeasurable f₁ volume) (hf₂ : AEStronglyMeasurable f₂ volume)
    (hint : ∀ (t : ℝ) (y : E), 0 < t →
      Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₁ z) volume ∧
        Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₂ z) volume) (x : E) :
    lpLusinArea ψ (f₁ + f₂) x ≤ lpLusinArea ψ f₁ x + lpLusinArea ψ f₂ x := by
  have hm (f : E → ℝ) (hf : AEStronglyMeasurable f volume) :
      AEMeasurable (fun p : E × ℝ ↦ lpConv ψ f p.2 (x + p.1)) (lusinConeMeasure E) :=
    ((stronglyMeasurable_lpConv hψ hf).measurable.comp
      (measurable_snd.prodMk (measurable_const.add measurable_fst))).aemeasurable
  simpa [lpLusinArea_def, eLpLusinAreaSq_def] using rpow_half_lintegral_ofReal_sq_mul_add_le
    (w := fun _ ↦ (1 : ℝ)) (hm f₁ hf₁) (hm f₂ hf₂) aemeasurable_const
    (.of_forall fun _ ↦ zero_le_one)
    ((ae_mem_lusinConeMeasure E).mono fun p hp ↦ lpConv_add (hint p.2 (x + p.1) hp.2).1
      (hint p.2 (x + p.1) hp.2).2)

/-- Squared **Stein `g_λ^*`-function**. -/
def eLpSteinFunctionSq (ψ f : E → ℝ) (lam : ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
    (t / (t + ‖x - y‖)) ^ (lam * (finrank ℝ E : ℝ)))) *
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume

/-- Continuous **Stein `g_λ^*`-function**. -/
def lpSteinFunction (ψ f : E → ℝ) (lam : ℝ) (x : E) : ℝ≥0∞ :=
  (eLpSteinFunctionSq ψ f lam x) ^ (1 / 2 : ℝ)

/-- Small-scale `g_λ^*` truncation on `(0, r)`. -/
def lpSteinFunctionZero (ψ f : E → ℝ) (lam r : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ) ∩ Set.Iio r, (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
    (t / (t + ‖x - y‖)) ^ (lam * (finrank ℝ E : ℝ)))) *
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ)

/-- Large-scale `g_λ^*` truncation on `[r, ∞)`. -/
def lpSteinFunctionInfty (ψ f : E → ℝ) (lam r : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ) ∩ Set.Ici r, (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
    (t / (t + ‖x - y‖)) ^ (lam * (finrank ℝ E : ℝ)))) *
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ)

theorem eLpSteinFunctionSq_def (ψ f : E → ℝ) (lam : ℝ) (x : E) : eLpSteinFunctionSq ψ f lam x =
    ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
      (t / (t + ‖x - y‖)) ^ (lam * (finrank ℝ E : ℝ)))) *
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume := by rfl

theorem lpSteinFunction_def (ψ f : E → ℝ) (lam : ℝ) (x : E) :
    lpSteinFunction ψ f lam x = (eLpSteinFunctionSq ψ f lam x) ^ (1 / 2 : ℝ) := by rfl

theorem lpSteinFunctionZero_def (ψ f : E → ℝ) (lam r : ℝ) (x : E) :
    lpSteinFunctionZero ψ f lam r x = (∫⁻ t in Set.Ioi (0 : ℝ) ∩ Set.Iio r,
      (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
        (t / (t + ‖x - y‖)) ^ (lam * (finrank ℝ E : ℝ)))) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ) := by rfl

theorem lpSteinFunctionInfty_def (ψ f : E → ℝ) (lam r : ℝ) (x : E) :
    lpSteinFunctionInfty ψ f lam r x = (∫⁻ t in Set.Ioi (0 : ℝ) ∩ Set.Ici r,
      (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 *
        (t / (t + ‖x - y‖)) ^ (lam * (finrank ℝ E : ℝ)))) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ) := by rfl

@[simp] theorem lpSteinFunction_zero_right (ψ : E → ℝ) (lam : ℝ) (x : E) :
    lpSteinFunction ψ 0 lam x = 0 := by simp [lpSteinFunction_def, eLpSteinFunctionSq_def]

theorem lpSteinFunction_const {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0) (lam c : ℝ) (x : E) :
    lpSteinFunction ψ (fun _ : E ↦ c) lam x = 0 := by
  simp [lpSteinFunction_def, eLpSteinFunctionSq_def, lpConv_const hzero]

theorem lpSteinFunctionZero_le (ψ f : E → ℝ) (lam r : ℝ) (x : E) :
    lpSteinFunctionZero ψ f lam r x ≤ lpSteinFunction ψ f lam x := ENNReal.rpow_le_rpow
  (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl) (by positivity)

theorem lpSteinFunctionInfty_le (ψ f : E → ℝ) (lam r : ℝ) (x : E) :
    lpSteinFunctionInfty ψ f lam r x ≤ lpSteinFunction ψ f lam x := ENNReal.rpow_le_rpow
  (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl) (by positivity)

theorem lpSteinFunction_le_zero_add_infty (ψ f : E → ℝ) (lam r : ℝ) (x : E) :
    lpSteinFunction ψ f lam x ≤
      lpSteinFunctionZero ψ f lam r x + lpSteinFunctionInfty ψ f lam r x := by
  simpa only [lpSteinFunction_def, eLpSteinFunctionSq_def, lpSteinFunctionZero_def,
    lpSteinFunctionInfty_def, Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Ici, Set.inter_comm _ (Set.Ioi (0 : ℝ))] using
    lintegral_rpow_half_union_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      measurableSet_Ici (Set.Iio_disjoint_Ici le_rfl) Set.Iio_union_Ici _

theorem lpSteinFunction_add_le {ψ f₁ f₂ : E → ℝ} (hψ : AEStronglyMeasurable ψ volume)
    (hf₁ : AEStronglyMeasurable f₁ volume) (hf₂ : AEStronglyMeasurable f₂ volume)
    (hint : ∀ (t : ℝ) (y : E), 0 < t →
      Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₁ z) volume ∧
        Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₂ z) volume) (lam : ℝ) (x : E) :
    lpSteinFunction ψ (f₁ + f₂) lam x ≤
      lpSteinFunction ψ f₁ lam x + lpSteinFunction ψ f₂ lam x :=
  rpow_half_lintegral_Ioi_lpConv_add_le hψ hf₁ hf₂ hint
    ((measurable_fst.div (measurable_fst.add
      (continuous_norm.measurable.comp (measurable_const.sub measurable_snd)))).pow_const _)
    fun t _ ht ↦ Real.rpow_nonneg (div_nonneg ht.le (by positivity)) _

/-- Dilated Lusin area operator `S_R(f)(x)` over the cone `{y : dist y x < R * t}`. -/
def lpSteinDilateArea (ψ f : E → ℝ) (R : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ),
    (∫⁻ y in ball x (R * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ)

theorem lpSteinDilateArea_def (ψ f : E → ℝ) (R : ℝ) (x : E) : lpSteinDilateArea ψ f R x =
    (∫⁻ t in Set.Ioi (0 : ℝ),
      (∫⁻ y in ball x (R * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
        ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) ^ (1 / 2 : ℝ) := by rfl

@[simp] theorem lpSteinDilateArea_zero_right (ψ : E → ℝ) (R : ℝ) (x : E) :
    lpSteinDilateArea ψ 0 R x = 0 := by simp [lpSteinDilateArea_def]

theorem lpSteinDilateArea_const {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0) (R c : ℝ) (x : E) :
    lpSteinDilateArea ψ (fun _ : E ↦ c) R x = 0 := by
  simp [lpSteinDilateArea_def, lpConv_const hzero]

theorem lpSteinDilateArea_one {ψ f : E → ℝ}
    (hψ : AEStronglyMeasurable ψ volume) (hf : AEStronglyMeasurable f volume) (x : E) :
    lpSteinDilateArea ψ f 1 x = lpLusinArea ψ f x := by
  rw [lpSteinDilateArea_def, lpLusinArea_def, eLpLusinAreaSq_eq_lintegral_ball hψ hf x]
  simp only [one_mul]

theorem lpSteinDilateArea_add_le {ψ f₁ f₂ : E → ℝ} (hψ : AEStronglyMeasurable ψ volume)
    (hf₁ : AEStronglyMeasurable f₁ volume) (hf₂ : AEStronglyMeasurable f₂ volume)
    (hint : ∀ (t : ℝ) (y : E), 0 < t →
      Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₁ z) volume ∧
        Integrable (fun z : E ↦ lpDilate ψ t (y - z) * f₂ z) volume) (R : ℝ) (x : E) :
    lpSteinDilateArea ψ (f₁ + f₂) R x ≤
      lpSteinDilateArea ψ f₁ R x + lpSteinDilateArea ψ f₂ R x := by
  let w : ℝ → E → ℝ := fun t y ↦ if dist y x < R * t then 1 else 0
  have hw : Measurable (Function.uncurry w) :=
    Measurable.ite (measurableSet_lt (continuous_snd.dist continuous_const).measurable
      (measurable_const.mul measurable_fst)) measurable_const measurable_const
  have heq (f : E → ℝ) :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y in ball x (R * t), ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2 * w t y) ∂volume) *
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1))) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (· * _) ?_
    rw [← lintegral_indicator measurableSet_ball]; refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ ball x (R * t)
    · rw [Set.indicator_of_mem hy]; simp [w, mem_ball.mp hy]
    · rw [Set.indicator_of_notMem hy]; simp [w, mem_ball.not.mp hy]
  simpa only [lpSteinDilateArea_def, heq] using rpow_half_lintegral_Ioi_lpConv_add_le
    hψ hf₁ hf₂ hint hw fun t y _ ↦ by dsimp [w]; split_ifs <;> norm_num

end ConeAndSquares

end DilateAndConv

end MeasureTheory

end
