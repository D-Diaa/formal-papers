module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Lasry–Lions Kernel Monotonicity and One-Dimensional Gaussian Couplings

Lasry–Lions monotonicity on `TauCeti.WassersteinSpace 1 X`, Fubini quadratic-form factorizations
for symmetric integral kernels, Kantorovich–Rubinstein `W₁`-Lipschitz bounds, and regularity and
monotonicity for 1D Gaussian mollifiers $\rho_\sigma$ and convolutions $\rho_\sigma \star \mu$.

## Main declarations

- `PaperLib.ProbabilityTheory.IsLasryLionsMonotone`, `isLasryLionsMonotone_iff`, closure under
  scaling, sums, and measure-independent shifts (`const_mul`, `add`, `add_indep`, `sub_indep`,
  `isLasryLionsMonotone_sum`, `isLasryLionsMonotone_const_measure`).
- `PaperLib.ProbabilityTheory.integralKernelCoupling`,
  `integral_sub_integralKernelCoupling_eq_integral_sq`,
  `isLasryLionsMonotone_integralKernelCoupling`: Fubini quadratic-form identity and monotonicity.
- `PaperLib.ProbabilityTheory.sum_mul_sum_kernel_eq_integral_sq`,
  `PaperLib.ProbabilityTheory.sum_mul_sum_kernel_sub_eq_integral_sq`,
  `PaperLib.ProbabilityTheory.sum_mul_sum_kernel_sub_nonneg`: discrete finite-support quadratic
  forms.
- `PaperLib.ProbabilityTheory.ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one`,
  `PaperLib.ProbabilityTheory.abs_integral_sub_integral_le_mul_dist`,
  `PaperLib.ProbabilityTheory.lipschitzWith_integral_wassersteinSpace`,
  `PaperLib.ProbabilityTheory.abs_integralKernelCoupling_sub_le_mul_dist`,
  `PaperLib.ProbabilityTheory.lipschitzWith_integralKernelCoupling`: `W₁`-Lipschitz continuity.
- `PaperLib.ProbabilityTheory.gaussianMollifier`,
  `PaperLib.ProbabilityTheory.gaussianMollifierLipConst`, `hasDerivAt_gaussianMollifier`,
  `lipschitzWith_gaussianMollifier`, `integral_gaussianMollifier_mul_self`,
  `gaussianMollifier_sub_eq_integral`.
- `PaperLib.ProbabilityTheory.gaussianConv`, `abs_gaussianConv_sub_le`,
  `abs_gaussianConv_sub_measure_le`, `integral_sub_gaussianConv_eq_integral_sq`,
  `isLasryLionsMonotone_gaussianConv`, `sum_mul_sum_gaussianMollifier_nonneg`,
  `isLasryLionsMonotone_const_mul_gaussianConv_iff`, `isLasryLionsMonotone_gaussianConv_one`,
  `not_isLasryLionsMonotone_neg_gaussianConv`.

## References

- J.-M. Lasry and P.-L. Lions, *Mean field games*, Jpn. J. Math. 2 (2007), no. 1, 229–260.
- P. Cardaliaguet and S. Hadikhanloo, *Learning in mean field games: the fictitious play*,
  ESAIM Control Optim. Calc. Var. 23 (2017), no. 2, 569–591 (published online 2016).
- J. A. Carrillo, R. J. McCann, and C. Villani, *Kinetic equilibration rates for granular media
  and related equations: entropy dissipation and mass transportation estimates*, Rev. Mat.
  Iberoam. 19 (2003), no. 3, 971–1018.
- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I–II*,
  Springer, 2018.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  338, Springer, 2008.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Lasry–Lions monotonicity and integral kernel couplings -/

section LasryLions

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
variable {F G : TauCeti.WassersteinSpace 1 X → X → ℝ}

/-- A coupling `F : TauCeti.WassersteinSpace 1 X → X → ℝ` is **Lasry–Lions monotone** if for all
`μ, ν`, `x ↦ F μ x - F ν x` is integrable against both `μ` and `ν` (guarding against the totalized
default `∫ = 0`) and `∫ (F μ - F ν) dμ - ∫ (F μ - F ν) dν ≥ 0`. -/
def IsLasryLionsMonotone (F : TauCeti.WassersteinSpace 1 X → X → ℝ) : Prop :=
  ∀ μ ν : TauCeti.WassersteinSpace 1 X,
    Integrable (fun x ↦ F μ x - F ν x) ((μ : ProbabilityMeasure X) : Measure X) ∧
    Integrable (fun x ↦ F μ x - F ν x) ((ν : ProbabilityMeasure X) : Measure X) ∧
    0 ≤ ∫ x, (F μ x - F ν x) ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, (F μ x - F ν x) ∂((ν : ProbabilityMeasure X) : Measure X)

@[grind =]
theorem isLasryLionsMonotone_iff :
    IsLasryLionsMonotone F ↔
      ∀ μ ν : TauCeti.WassersteinSpace 1 X,
        Integrable (fun x ↦ F μ x - F ν x) ((μ : ProbabilityMeasure X) : Measure X) ∧
        Integrable (fun x ↦ F μ x - F ν x) ((ν : ProbabilityMeasure X) : Measure X) ∧
        0 ≤ ∫ x, (F μ x - F ν x) ∂((μ : ProbabilityMeasure X) : Measure X) -
            ∫ x, (F μ x - F ν x) ∂((ν : ProbabilityMeasure X) : Measure X) := by rfl

/-- Integrability of `F μ - F ν` against `μ`. -/
theorem IsLasryLionsMonotone.integrable_left (hF : IsLasryLionsMonotone F)
    (μ ν : TauCeti.WassersteinSpace 1 X) :
    Integrable (fun x ↦ F μ x - F ν x) ((μ : ProbabilityMeasure X) : Measure X) := (hF μ ν).1

/-- Integrability of `F μ - F ν` against `ν`. -/
theorem IsLasryLionsMonotone.integrable_right (hF : IsLasryLionsMonotone F)
    (μ ν : TauCeti.WassersteinSpace 1 X) :
    Integrable (fun x ↦ F μ x - F ν x) ((ν : ProbabilityMeasure X) : Measure X) := (hF μ ν).2.1

/-- The integral inequality encoded by Lasry–Lions monotonicity. -/
theorem IsLasryLionsMonotone.sub_integral_nonneg (hF : IsLasryLionsMonotone F)
    (μ ν : TauCeti.WassersteinSpace 1 X) :
    0 ≤ ∫ x, (F μ x - F ν x) ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, (F μ x - F ν x) ∂((ν : ProbabilityMeasure X) : Measure X) := (hF μ ν).2.2

/-- Lasry–Lions monotonicity is invariant under pointwise equality of couplings. -/
theorem isLasryLionsMonotone_congr (h : ∀ μ x, F μ x = G μ x) :
    IsLasryLionsMonotone F ↔ IsLasryLionsMonotone G := by
  rw [show F = G from funext fun μ ↦ funext fun x ↦ h μ x]

/-- Any function independent of the measure argument is Lasry–Lions monotone. -/
theorem isLasryLionsMonotone_const_measure (g : X → ℝ) :
    IsLasryLionsMonotone (fun (_ : TauCeti.WassersteinSpace 1 X) x ↦ g x) := fun _ _ ↦
  ⟨by simp, by simp, by simp⟩

/-- The zero coupling is Lasry–Lions monotone. -/
theorem isLasryLionsMonotone_zero :
    IsLasryLionsMonotone (0 : TauCeti.WassersteinSpace 1 X → X → ℝ) :=
  isLasryLionsMonotone_const_measure (X := X) (fun _ ↦ 0)

/-- Non-negative scalar multiplication preserves Lasry–Lions monotonicity. -/
theorem IsLasryLionsMonotone.const_mul (hF : IsLasryLionsMonotone F) {c : ℝ} (hc : 0 ≤ c) :
    IsLasryLionsMonotone (fun μ x ↦ c * F μ x) := by
  intro μ ν; obtain ⟨hμ, hν, hle⟩ := hF μ ν
  rw [show (fun x ↦ c * F μ x - c * F ν x) = fun x ↦ c * (F μ x - F ν x) from
    funext fun x ↦ (mul_sub c (F μ x) (F ν x)).symm]
  refine ⟨hμ.const_mul c, hν.const_mul c, ?_⟩
  rw [integral_const_mul, integral_const_mul, ← mul_sub]; exact mul_nonneg hc hle

/-- Pointwise addition of two Lasry–Lions monotone couplings is Lasry–Lions monotone. -/
theorem IsLasryLionsMonotone.add (hF : IsLasryLionsMonotone F) (hG : IsLasryLionsMonotone G) :
    IsLasryLionsMonotone (fun μ x ↦ F μ x + G μ x) := by
  intro μ ν; obtain ⟨hFμ, hFν, hFle⟩ := hF μ ν; obtain ⟨hGμ, hGν, hGle⟩ := hG μ ν
  rw [show (fun x ↦ (F μ x + G μ x) - (F ν x + G ν x)) =
      fun x ↦ (F μ x - F ν x) + (G μ x - G ν x) from funext fun _ ↦ by ring]
  refine ⟨hFμ.add hGμ, hFν.add hGν, ?_⟩
  rw [integral_add hFμ hGμ, integral_add hFν hGν]; linarith

/-- Adding a shift independent of the measure preserves Lasry–Lions monotonicity. -/
theorem IsLasryLionsMonotone.add_indep (hF : IsLasryLionsMonotone F) (g : X → ℝ) :
    IsLasryLionsMonotone (fun μ x ↦ F μ x + g x) := hF.add (isLasryLionsMonotone_const_measure g)

/-- Subtracting a shift independent of the measure preserves Lasry–Lions monotonicity. -/
theorem IsLasryLionsMonotone.sub_indep (hF : IsLasryLionsMonotone F) (g : X → ℝ) :
    IsLasryLionsMonotone (fun μ x ↦ F μ x - g x) := by
  simpa [sub_eq_add_neg] using hF.add_indep (fun x ↦ -g x)

/-- Finite sums of Lasry–Lions monotone couplings are Lasry–Lions monotone. -/
theorem isLasryLionsMonotone_sum {ι : Type*} (s : Finset ι)
    (F : ι → TauCeti.WassersteinSpace 1 X → X → ℝ)
    (hF : ∀ i ∈ s, IsLasryLionsMonotone (F i)) :
    IsLasryLionsMonotone (fun μ x ↦ ∑ i ∈ s, F i μ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isLasryLionsMonotone_iff]
  | insert a t hat ih =>
    rw [show (fun μ x ↦ ∑ i ∈ insert a t, F i μ x) = fun μ x ↦ F a μ x + ∑ i ∈ t, F i μ x from
      funext fun μ ↦ funext fun x ↦ Finset.sum_insert hat]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

end LasryLions

section IntegralKernelCoupling

variable {X : Type*} [MeasurableSpace X]

/-- Nonlocal integral-kernel coupling `(K, μ, x) ↦ ∫ y, K x y ∂μ`. -/
noncomputable def integralKernelCoupling (K : X → X → ℝ) (μ : Measure X) (x : X) : ℝ :=
  ∫ y, K x y ∂μ

theorem integralKernelCoupling_def (K : X → X → ℝ) (μ : Measure X) :
    integralKernelCoupling K μ = fun x ↦ ∫ y, K x y ∂μ := by rfl

@[simp, grind =]
theorem integralKernelCoupling_apply (K : X → X → ℝ) (μ : Measure X) (x : X) :
    integralKernelCoupling K μ x = ∫ y, K x y ∂μ := by rfl

/-- Nonnegativity of an integral kernel coupling with pointwise nonnegative kernel. -/
theorem integralKernelCoupling_nonneg {K : X → X → ℝ} {μ : Measure X} {x : X}
    (hK : ∀ y, 0 ≤ K x y) : 0 ≤ integralKernelCoupling K μ x := integral_nonneg hK

/-- Constant upper bound for an integral kernel coupling against a probability measure. -/
theorem integralKernelCoupling_le_const {K : X → X → ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    {C : ℝ} {x : X} (hK_int : Integrable (K x) μ) (hK_le : ∀ y, K x y ≤ C) :
    integralKernelCoupling K μ x ≤ C :=
  (integral_mono hK_int (integrable_const C) hK_le).trans_eq (by simp)

/-- Evaluating an integral kernel coupling at a Dirac mass recovers the kernel. -/
theorem integralKernelCoupling_dirac [MeasurableSingletonClass X] (K : X → X → ℝ) (a x : X) :
    integralKernelCoupling K (Measure.dirac a) x = K x a := by
  rw [integralKernelCoupling_apply, integral_dirac]

/-- Scalar multiplication pulls out of an integral kernel coupling. -/
theorem integralKernelCoupling_const_mul (c : ℝ) (K : X → X → ℝ) (μ : Measure X) (x : X) :
    integralKernelCoupling (fun x y ↦ c * K x y) μ x = c * integralKernelCoupling K μ x := by
  rw [integralKernelCoupling_apply, integralKernelCoupling_apply, integral_const_mul]

end IntegralKernelCoupling

/-! ### Factored-kernel Fubini quadratic form and discrete positivity -/

section FactoredKernel

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {η : Measure Z} {K : X → X → ℝ} {φ : X → Z → ℝ}

/-- Product integrability from a uniform finite `L¹(η)` bound on the slices `z ↦ φ x z`. -/
theorem integrable_uncurry_of_lintegral_enorm_le {μ : Measure X} [IsFiniteMeasure μ] [SFinite η]
    (hφ_meas : StronglyMeasurable (Function.uncurry φ)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hφ_L1 : ∀ x, ∫⁻ z, ‖φ x z‖ₑ ∂η ≤ M) :
    Integrable (Function.uncurry φ) (μ.prod η) := by
  refine ⟨hφ_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hφ_meas.eNorm.aemeasurable]
  calc ∫⁻ x, ∫⁻ z, ‖φ x z‖ₑ ∂η ∂μ ≤ ∫⁻ _x, M ∂μ := lintegral_mono hφ_L1
    _ = M * μ univ := lintegral_const M
    _ < ∞ := ENNReal.mul_lt_top hM.lt_top (measure_lt_top μ univ)

/-- Swapping the order of integration writes a factored integral kernel coupling via `φ`. -/
theorem integralKernelCoupling_eq_integral_factor {μ : Measure X} [SFinite μ] [SFinite η] {x : X}
    (hK : ∀ y, K x y = ∫ z, φ x z * φ y z ∂η)
    (h_yz : Integrable (fun p : X × Z ↦ φ x p.2 * φ p.1 p.2) (μ.prod η)) :
    integralKernelCoupling K μ x = ∫ z, φ x z * (∫ y, φ y z ∂μ) ∂η := by
  rw [integralKernelCoupling_apply]; simp_rw [hK]
  rw [integral_integral_swap (f := fun y z ↦ φ x z * φ y z) h_yz]
  exact integral_congr_ae (ae_of_all _ fun z ↦ integral_const_mul (φ x z) (fun y ↦ φ y z))

/-- Bilinear Fubini identity for a factored integral kernel against two measures. -/
theorem integral_integralKernelCoupling_eq_integral_mul {μ₁ μ₂ : Measure X}
    [SFinite μ₁] [SFinite μ₂] [SFinite η] (hK : ∀ x y, K x y = ∫ z, φ x z * φ y z ∂η)
    (h_yz : ∀ x, Integrable (fun p : X × Z ↦ φ x p.2 * φ p.1 p.2) (μ₂.prod η))
    (h_xz : Integrable (fun p : X × Z ↦ φ p.1 p.2 * ∫ y, φ y p.2 ∂μ₂) (μ₁.prod η)) :
    ∫ x, integralKernelCoupling K μ₂ x ∂μ₁ =
      ∫ z, (∫ x, φ x z ∂μ₁) * (∫ y, φ y z ∂μ₂) ∂η := by
  rw [show (fun x ↦ integralKernelCoupling K μ₂ x) =
      fun x ↦ ∫ z, φ x z * (∫ y, φ y z ∂μ₂) ∂η from
    funext fun x ↦ integralKernelCoupling_eq_integral_factor (hK x) (h_yz x)]
  rw [integral_integral_swap (f := fun x z ↦ φ x z * ∫ y, φ y z ∂μ₂) h_xz]
  exact integral_congr_ae (ae_of_all _ fun z ↦ integral_mul_const (∫ y, φ y z ∂μ₂) (fun x ↦ φ x z))

private lemma factored_bilinear_aux {μ₁ μ₂ : Measure X}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [SFinite η] {C : ℝ}
    (hφ_meas : StronglyMeasurable (Function.uncurry φ)) (hφ_bdd : ∀ x z, |φ x z| ≤ C)
    (hφ_int₁ : Integrable (Function.uncurry φ) (μ₁.prod η))
    (hφ_int₂ : Integrable (Function.uncurry φ) (μ₂.prod η))
    (hK : ∀ x y, K x y = ∫ z, φ x z * φ y z ∂η) :
    Integrable (integralKernelCoupling K μ₂) μ₁ ∧
    Integrable (fun z ↦ (∫ x, φ x z ∂μ₁) * (∫ y, φ y z ∂μ₂)) η ∧
    ∫ x, integralKernelCoupling K μ₂ x ∂μ₁ =
      ∫ z, (∫ x, φ x z ∂μ₁) * (∫ y, φ y z ∂μ₂) ∂η := by
  have h_yz (x : X) : Integrable (fun p : X × Z ↦ φ x p.2 * φ p.1 p.2) (μ₂.prod η) := by
    have hm : StronglyMeasurable (fun p : X × Z ↦ φ x p.2) :=
      (hφ_meas.comp_measurable (measurable_const.prodMk measurable_id)).comp_measurable
        measurable_snd
    refine (hφ_int₂.norm.const_mul C).mono' (hm.mul hφ_meas).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bdd x p.2) (abs_nonneg _)
  have h_xz : Integrable (fun p : X × Z ↦ φ p.1 p.2 * ∫ y, φ y p.2 ∂μ₂) (μ₁.prod η) := by
    have hm_int : StronglyMeasurable (fun z : Z ↦ ∫ y, φ y z ∂μ₂) := hφ_meas.integral_prod_left
    have hm := hφ_meas.mul (hm_int.comp_measurable measurable_snd)
    refine (hφ_int₁.norm.const_mul (C * μ₂.real univ)).mono' hm.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hb : ‖∫ y, φ y p.2 ∂μ₂‖ ≤ C * μ₂.real univ :=
      norm_integral_le_of_norm_le_const (.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using hφ_bdd y p.2)
    rw [norm_mul, mul_comm (C * μ₂.real univ)]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have hstep : integralKernelCoupling K μ₂ = fun x ↦ ∫ z, φ x z * ∫ y, φ y z ∂μ₂ ∂η :=
    funext fun x ↦ integralKernelCoupling_eq_integral_factor (hK x) (h_yz x)
  refine ⟨hstep ▸ h_xz.integral_prod_left, ?_,
    integral_integralKernelCoupling_eq_integral_mul hK h_yz h_xz⟩
  simpa [integral_mul_const] using h_xz.integral_prod_right

/-- **Fubini quadratic-form identity for factored integral kernels.** For strongly measurable,
uniformly bounded `φ` that is product-integrable against `μ.prod η` and `ν.prod η` with
`K x y = ∫ z, φ x z * φ y z ∂η`,
`∫ (Kμ - Kν) dμ - ∫ (Kμ - Kν) dν = ∫ z, (∫ x, φ x z ∂μ - ∫ x, φ x z ∂ν) ^ 2 ∂η`. -/
theorem integral_sub_integralKernelCoupling_eq_integral_sq {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite η] {C : ℝ}
    (hφ_meas : StronglyMeasurable (Function.uncurry φ)) (hφ_bdd : ∀ x z, |φ x z| ≤ C)
    (hφ_int_μ : Integrable (Function.uncurry φ) (μ.prod η))
    (hφ_int_ν : Integrable (Function.uncurry φ) (ν.prod η))
    (hK : ∀ x y, K x y = ∫ z, φ x z * φ y z ∂η) :
    ∫ x, (integralKernelCoupling K μ x - integralKernelCoupling K ν x) ∂μ -
      ∫ x, (integralKernelCoupling K μ x - integralKernelCoupling K ν x) ∂ν =
      ∫ z, (∫ x, φ x z ∂μ - ∫ x, φ x z ∂ν) ^ 2 ∂η := by
  obtain ⟨hKμμ, hiμμ, heqμμ⟩ := factored_bilinear_aux hφ_meas hφ_bdd hφ_int_μ hφ_int_μ hK
  obtain ⟨hKμν, hiμν, heqμν⟩ := factored_bilinear_aux hφ_meas hφ_bdd hφ_int_μ hφ_int_ν hK
  obtain ⟨hKνμ, hiνμ, heqνμ⟩ := factored_bilinear_aux hφ_meas hφ_bdd hφ_int_ν hφ_int_μ hK
  obtain ⟨hKνν, hiνν, heqνν⟩ := factored_bilinear_aux hφ_meas hφ_bdd hφ_int_ν hφ_int_ν hK
  have hi1 : Integrable (fun z ↦ (∫ x, φ x z ∂μ) * ∫ y, φ y z ∂μ -
      (∫ x, φ x z ∂μ) * ∫ y, φ y z ∂ν) η := hiμμ.sub hiμν
  have hi2 : Integrable (fun z ↦ (∫ x, φ x z ∂ν) * ∫ y, φ y z ∂μ -
      (∫ x, φ x z ∂ν) * ∫ y, φ y z ∂ν) η := hiνμ.sub hiνν
  rw [integral_sub hKμμ hKμν, integral_sub hKνμ hKνν, heqμμ, heqμν, heqνμ, heqνν,
    ← integral_sub hiμμ hiμν, ← integral_sub hiνμ hiνν, ← integral_sub hi1 hi2]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Nonnegativity of the quadratic form for a factored integral kernel. -/
theorem integral_sub_integralKernelCoupling_nonneg {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite η] {C : ℝ}
    (hφ_meas : StronglyMeasurable (Function.uncurry φ)) (hφ_bdd : ∀ x z, |φ x z| ≤ C)
    (hφ_int_μ : Integrable (Function.uncurry φ) (μ.prod η))
    (hφ_int_ν : Integrable (Function.uncurry φ) (ν.prod η))
    (hK : ∀ x y, K x y = ∫ z, φ x z * φ y z ∂η) :
    0 ≤ ∫ x, (integralKernelCoupling K μ x - integralKernelCoupling K ν x) ∂μ -
        ∫ x, (integralKernelCoupling K μ x - integralKernelCoupling K ν x) ∂ν := by
  rw [integral_sub_integralKernelCoupling_eq_integral_sq hφ_meas hφ_bdd hφ_int_μ hφ_int_ν hK]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Any integral kernel admitting a strongly measurable, uniformly bounded factorization
`K x y = ∫ z, φ x z * φ y z ∂η` with uniformly bounded `L¹(η)` slices induces a Lasry–Lions
monotone coupling on `TauCeti.WassersteinSpace 1 X`. -/
theorem isLasryLionsMonotone_integralKernelCoupling [PseudoEMetricSpace X] [SFinite η]
    {C : ℝ} {M : ℝ≥0∞} (hM : M ≠ ∞) (hφ_meas : StronglyMeasurable (Function.uncurry φ))
    (hφ_bdd : ∀ x z, |φ x z| ≤ C) (hφ_L1 : ∀ x, ∫⁻ z, ‖φ x z‖ₑ ∂η ≤ M)
    (hK : ∀ x y, K x y = ∫ z, φ x z * φ y z ∂η) :
    IsLasryLionsMonotone (fun (μ : TauCeti.WassersteinSpace 1 X) ↦
      integralKernelCoupling K ((μ : ProbabilityMeasure X) : Measure X)) := by
  intro μ ν
  have hμ := integrable_uncurry_of_lintegral_enorm_le
    (μ := ((μ : ProbabilityMeasure X) : Measure X)) hφ_meas hM hφ_L1
  have hν := integrable_uncurry_of_lintegral_enorm_le
    (μ := ((ν : ProbabilityMeasure X) : Measure X)) hφ_meas hM hφ_L1
  exact ⟨(factored_bilinear_aux hφ_meas hφ_bdd hμ hμ hK).1.sub
      (factored_bilinear_aux hφ_meas hφ_bdd hμ hν hK).1,
    (factored_bilinear_aux hφ_meas hφ_bdd hν hμ hK).1.sub
      (factored_bilinear_aux hφ_meas hφ_bdd hν hν hK).1,
    integral_sub_integralKernelCoupling_nonneg hφ_meas hφ_bdd hμ hν hK⟩

end FactoredKernel

section DiscreteQuadraticForm

variable {ι X Z : Type*} [MeasurableSpace Z] {K : X → X → ℝ} {φ : X → Z → ℝ} {η : Measure Z}

/-- **Discrete finite-support quadratic-form identity.** For finite `s`, weights `c : ι → ℝ`,
points `p : ι → X`, and factored kernel `K (p i) (p j) = ∫ z, φ (p i) z * φ (p j) z ∂η`,
`∑ i ∈ s, c i * (∑ j ∈ s, K (p i) (p j) * c j) = ∫ z, (∑ i ∈ s, c i * φ (p i) z) ^ 2 ∂η`. -/
theorem sum_mul_sum_kernel_eq_integral_sq (s : Finset ι) (c : ι → ℝ) (p : ι → X)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K (p i) (p j) = ∫ z, φ (p i) z * φ (p j) z ∂η)
    (h_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun z ↦ φ (p i) z * φ (p j) z) η) :
    ∑ i ∈ s, c i * (∑ j ∈ s, K (p i) (p j) * c j) =
      ∫ z, (∑ i ∈ s, c i * φ (p i) z) ^ 2 ∂η := by
  have hinner (i : ι) (hi : i ∈ s) : c i * (∑ j ∈ s, K (p i) (p j) * c j) =
      ∫ z, ∑ j ∈ s, c i * (c j * (φ (p i) z * φ (p j) z)) ∂η := by
    rw [Finset.mul_sum]
    have hterm (j : ι) (hj : j ∈ s) :
        c i * (K (p i) (p j) * c j) = ∫ z, c i * (c j * (φ (p i) z * φ (p j) z)) ∂η := by
      rw [hK i hi j hj, mul_comm (∫ z, φ (p i) z * φ (p j) z ∂η) (c j),
        ← integral_const_mul, ← integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum s]
    exact fun j hj ↦ ((h_int i hi j hj).const_mul (c j)).const_mul (c i)
  rw [Finset.sum_congr rfl hinner, ← integral_finsetSum s]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact fun i hi ↦ integrable_finsetSum s fun j hj ↦
      ((h_int i hi j hj).const_mul (c j)).const_mul (c i)

/-- Discrete quadratic-form identity specialized to weight differences `w₁ - w₂`. -/
theorem sum_mul_sum_kernel_sub_eq_integral_sq (s : Finset ι) (w₁ w₂ : ι → ℝ) (p : ι → X)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K (p i) (p j) = ∫ z, φ (p i) z * φ (p j) z ∂η)
    (h_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun z ↦ φ (p i) z * φ (p j) z) η) :
    ∑ i ∈ s, (w₁ i - w₂ i) * (∑ j ∈ s, K (p i) (p j) * (w₁ j - w₂ j)) =
      ∫ z, (∑ i ∈ s, (w₁ i - w₂ i) * φ (p i) z) ^ 2 ∂η :=
  sum_mul_sum_kernel_eq_integral_sq s (fun i ↦ w₁ i - w₂ i) p hK h_int

/-- Discrete Lasry–Lions monotonicity (positive semidefiniteness) for factored kernels. -/
theorem sum_mul_sum_kernel_sub_nonneg (s : Finset ι) (w₁ w₂ : ι → ℝ) (p : ι → X)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K (p i) (p j) = ∫ z, φ (p i) z * φ (p j) z ∂η)
    (h_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun z ↦ φ (p i) z * φ (p j) z) η) :
    0 ≤ ∑ i ∈ s, (w₁ i - w₂ i) * (∑ j ∈ s, K (p i) (p j) * (w₁ j - w₂ j)) := by
  rw [sum_mul_sum_kernel_sub_eq_integral_sq s w₁ w₂ p hK h_int]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end DiscreteQuadraticForm

/-! ### `W₁`-Lipschitz continuity via Kantorovich–Rubinstein weak duality -/

section KantorovichLipschitz

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- **Kantorovich–Rubinstein bound for arbitrary Lipschitz constants.** For `L`-Lipschitz
`f : X → ℝ` and finite-first-moment probability laws `μ, ν`,
`ENNReal.ofReal |∫ f dμ - ∫ f dν| ≤ L * W₁(μ, ν)`. -/
theorem ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) :
    ENNReal.ofReal |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ (L : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν := by
  by_cases hL : L = 0
  · subst hL
    have ⟨x₀⟩ : Nonempty X := μ.nonempty_of_neZero
    set c : ℝ := f x₀
    have hconst : ∀ y, f y = c := fun y ↦
      dist_eq_zero.mp (le_antisymm (by simpa using hf.dist_le_mul y x₀) dist_nonneg)
    simp_rw [hconst]; simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)
    let g : X → ℝ := fun y ↦ (L : ℝ)⁻¹ * f y
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [g, NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hL_pos)]
      rw [inv_mul_le_iff₀ hL_pos]; simpa [Real.dist_eq] using hf.dist_le_mul x y
    have hgμ : Integrable g μ := (hμ.integrable_of_lipschitzWith hf).const_mul (L : ℝ)⁻¹
    have hgν : Integrable g ν := (hν.integrable_of_lipschitzWith hf).const_mul (L : ℝ)⁻¹
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip hgμ hgν
    have hneg : ENNReal.ofReal (-(∫ y, g y ∂μ - ∫ y, g y ∂ν)) ≤
        TauCeti.wassersteinEDist 1 μ ν := by
      have h := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (f := fun y ↦ -g y) (by simpa [LipschitzWith] using hg_lip.neg) hgμ.neg hgν.neg
      simp only [integral_neg] at h; simpa [sub_eq_add_neg, add_comm] using h
    have habs : ENNReal.ofReal |∫ y, g y ∂μ - ∫ y, g y ∂ν| ≤ TauCeti.wassersteinEDist 1 μ ν := by
      rcases le_total 0 (∫ y, g y ∂μ - ∫ y, g y ∂ν) with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rwa [abs_of_nonpos h0]
    have hscale : |∫ y, f y ∂μ - ∫ y, f y ∂ν| = (L : ℝ) * |∫ y, g y ∂μ - ∫ y, g y ∂ν| := by
      simp only [g, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hL_pos),
        ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    rw [hscale, ENNReal.ofReal_mul hL_pos.le, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right habs (L : ℝ≥0∞)

section StandardBorel

variable [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]

/-- **Real-valued Kantorovich–Rubinstein Lipschitz bound on `TauCeti.WassersteinSpace 1 X`.** -/
theorem abs_integral_sub_integral_le_mul_dist {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f)
    (μ ν : TauCeti.WassersteinSpace 1 X) :
    |∫ y, f y ∂((μ : ProbabilityMeasure X) : Measure X) -
      ∫ y, f y ∂((ν : ProbabilityMeasure X) : Measure X)| ≤ (L : ℝ) * dist μ ν := by
  have hW := ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one
    μ.hasFiniteMoment ν.hasFiniteMoment hf
  have hfin := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  rw [← ENNReal.toReal_ofReal (abs_nonneg _), TauCeti.WassersteinSpace.dist_def,
    ← ENNReal.coe_toReal (r := L), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hW

/-- Expectation of an `L`-Lipschitz function is `L`-Lipschitz on `TauCeti.WassersteinSpace 1 X`. -/
theorem lipschitzWith_integral_wassersteinSpace {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith L (fun μ : TauCeti.WassersteinSpace 1 X ↦
      ∫ y, f y ∂((μ : ProbabilityMeasure X) : Measure X)) :=
  LipschitzWith.of_dist_le_mul fun μ ν ↦ by
    simpa [Real.dist_eq] using abs_integral_sub_integral_le_mul_dist hf μ ν

/-- If `y ↦ K x y` is `L`-Lipschitz, then `μ ↦ integralKernelCoupling K μ x` is `L`-Lipschitz
in the `1`-Wasserstein metric `dist μ ν`. -/
theorem abs_integralKernelCoupling_sub_le_mul_dist {K : X → X → ℝ} {L : ℝ≥0} {x : X}
    (hK : LipschitzWith L (K x)) (μ ν : TauCeti.WassersteinSpace 1 X) :
    |integralKernelCoupling K ((μ : ProbabilityMeasure X) : Measure X) x -
      integralKernelCoupling K ((ν : ProbabilityMeasure X) : Measure X) x| ≤
      (L : ℝ) * dist μ ν := abs_integral_sub_integral_le_mul_dist hK μ ν

/-- Bundled `LipschitzWith` form of `abs_integralKernelCoupling_sub_le_mul_dist`. -/
theorem lipschitzWith_integralKernelCoupling {K : X → X → ℝ} {L : ℝ≥0} {x : X}
    (hK : LipschitzWith L (K x)) :
    LipschitzWith L (fun μ : TauCeti.WassersteinSpace 1 X ↦
      integralKernelCoupling K ((μ : ProbabilityMeasure X) : Measure X) x) :=
  lipschitzWith_integral_wassersteinSpace hK

end StandardBorel

end KantorovichLipschitz

/-! ### One-dimensional Gaussian mollifier and convolution coupling -/

section GaussianMollifier

/-- One-dimensional Gaussian mollifier of standard deviation `σ`:
$\rho_\sigma(x) = (\sqrt{2\pi}\,\sigma)^{-1} \exp(-x^2 / (2\sigma^2))$.
When `0 < σ`, this coincides with `ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, _⟩ x`. -/
noncomputable def gaussianMollifier (σ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2))

theorem gaussianMollifier_def (σ : ℝ) :
    gaussianMollifier σ =
      fun x ↦ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by rfl

theorem gaussianMollifier_apply (σ x : ℝ) :
    gaussianMollifier σ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Bridge to Mathlib's canonical Gaussian density `ProbabilityTheory.gaussianPDFReal`. -/
theorem gaussianMollifier_eq_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianMollifier σ x = gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  change gaussianMollifier σ x = gaussianPDFReal 0 v x
  simp only [gaussianMollifier_apply, gaussianPDFReal, sub_zero, hv, hsqrt]

/-- Positivity of `gaussianMollifier σ` for `0 < σ`. -/
theorem gaussianMollifier_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gaussianMollifier σ x := by
  rw [gaussianMollifier_apply]
  exact mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)) (Real.exp_pos _)

/-- Nonnegativity of `gaussianMollifier σ` for `0 ≤ σ`. -/
theorem gaussianMollifier_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) : 0 ≤ gaussianMollifier σ x := by
  rw [gaussianMollifier_apply]; positivity

@[simp]
theorem gaussianMollifier_neg (σ x : ℝ) : gaussianMollifier σ (-x) = gaussianMollifier σ x := by
  simp [gaussianMollifier_apply]

/-- `gaussianMollifier σ` is an even function. -/
theorem gaussianMollifier_even (σ : ℝ) : Function.Even (gaussianMollifier σ) :=
  gaussianMollifier_neg σ

/-- Commutativity of difference arguments in `gaussianMollifier`. -/
theorem gaussianMollifier_sub_comm (σ x y : ℝ) :
    gaussianMollifier σ (x - y) = gaussianMollifier σ (y - x) := by
  rw [← neg_sub x y, gaussianMollifier_neg]

/-- Value of `gaussianMollifier σ` at `0`. -/
theorem gaussianMollifier_zero (σ : ℝ) :
    gaussianMollifier σ 0 = (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by simp [gaussianMollifier_apply]

/-- Uniform pointwise upper bound for `gaussianMollifier σ` (`0 ≤ σ`). -/
theorem gaussianMollifier_le {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    gaussianMollifier σ x ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  rw [gaussianMollifier_apply]
  have hexp : Real.exp (-x ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) (by positivity))
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)

/-- Continuity of `gaussianMollifier σ`. -/
theorem continuous_gaussianMollifier (σ : ℝ) : Continuous (gaussianMollifier σ) := by
  rw [gaussianMollifier_def]; fun_prop

/-- Joint continuity of `(x, y) ↦ gaussianMollifier σ (x - y)`. -/
theorem continuous_gaussianMollifier_sub (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gaussianMollifier σ (p.1 - p.2)) :=
  (continuous_gaussianMollifier σ).comp (continuous_fst.sub continuous_snd)

/-- Measurability of `gaussianMollifier σ`. -/
theorem measurable_gaussianMollifier (σ : ℝ) : Measurable (gaussianMollifier σ) :=
  (continuous_gaussianMollifier σ).measurable

/-- Lebesgue integrability of `gaussianMollifier σ` for `0 < σ`. -/
theorem integrable_gaussianMollifier {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussianMollifier σ) := by
  rw [funext (gaussianMollifier_eq_gaussianPDFReal hσ)]
  exact integrable_gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Normalization of `gaussianMollifier σ`: for `0 < σ`, its Lebesgue integral is `1`. -/
theorem integral_gaussianMollifier_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, gaussianMollifier σ x = 1 := by
  rw [funext (gaussianMollifier_eq_gaussianPDFReal hσ)]
  exact integral_gaussianPDFReal_eq_one 0
    fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)

/-- `L¹` norm of `gaussianMollifier σ` with respect to Lebesgue measure equals `1` for `0 < σ`. -/
theorem lintegral_enorm_gaussianMollifier_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ x : ℝ, ‖gaussianMollifier σ x‖ₑ = 1 := by
  have hnn := gaussianMollifier_nonneg hσ.le
  rw [show (fun x : ℝ ↦ ‖gaussianMollifier σ x‖ₑ) = fun x ↦ ENNReal.ofReal (gaussianMollifier σ x)
    from funext fun x ↦ Real.eNorm_eq_ofReal (hnn x),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianMollifier hσ) (ae_of_all _ hnn),
    integral_gaussianMollifier_eq_one hσ, ENNReal.ofReal_one]

/-- Sharp Lipschitz constant of `gaussianMollifier σ`:
$L_\sigma = e^{-1/2} / (\sqrt{2\pi}\,\sigma^2)$, achieved at $x = \pm \sigma$. -/
noncomputable def gaussianMollifierLipConst (σ : ℝ) : ℝ≥0 :=
  ⟨Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * σ ^ 2), by positivity⟩

theorem coe_gaussianMollifierLipConst (σ : ℝ) :
    (gaussianMollifierLipConst σ : ℝ) =
      Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * σ ^ 2) := by rfl

/-- Derivative of the Gaussian mollifier: $\rho_\sigma'(x) = -(x / \sigma^2)\,\rho_\sigma(x)$. -/
theorem hasDerivAt_gaussianMollifier {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (gaussianMollifier σ) (-(x / σ ^ 2) * gaussianMollifier σ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-(x / σ ^ 2)) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (hsq.neg.div_const (2 * σ ^ 2)).congr_deriv (by field_simp [hσ.ne'])
  refine (h1.exp.const_mul (Real.sqrt (2 * Real.pi) * σ)⁻¹).congr_deriv ?_
  rw [gaussianMollifier_apply]; ring

private lemma mul_exp_neg_sq_div_two_le (t : ℝ) :
    t * Real.exp (-t ^ 2 / 2) ≤ Real.exp (-1 / 2) := by
  have hexp : t ^ 2 ≤ Real.exp (t ^ 2 - 1) := by linarith [Real.add_one_le_exp (t ^ 2 - 1)]
  have hsq : (t * Real.exp (-t ^ 2 / 2)) ^ 2 ≤ (Real.exp (-1 / 2)) ^ 2 := by
    calc (t * Real.exp (-t ^ 2 / 2)) ^ 2
        = t ^ 2 * Real.exp (2 * (-t ^ 2 / 2)) := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      _ = t ^ 2 * Real.exp (-t ^ 2) := by ring_nf
      _ ≤ Real.exp (t ^ 2 - 1) * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      _ = (Real.exp (-1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [sq_nonneg (t * Real.exp (-t ^ 2 / 2) - Real.exp (-1 / 2)), Real.exp_pos (-1 / 2)]

/-- Sharp uniform derivative bound for `gaussianMollifier σ`. -/
theorem abs_deriv_gaussianMollifier_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    |-(x / σ ^ 2) * gaussianMollifier σ x| ≤
      Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * σ ^ 2) := by
  set t : ℝ := |x| / σ
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrew : |-(x / σ ^ 2) * gaussianMollifier σ x| =
      (Real.sqrt (2 * Real.pi) * σ ^ 2)⁻¹ * (t * Real.exp (-t ^ 2 / 2)) := by
    rw [gaussianMollifier_apply, abs_mul, abs_neg, abs_div, abs_mul, abs_inv,
      abs_of_pos (mul_pos hpi hσ), abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hσ)]
    rw [show -x ^ 2 / (2 * σ ^ 2) = -t ^ 2 / 2 by
      simp only [t, div_pow, sq_abs]; field_simp [hσ.ne']]
    simp only [t]; field_simp [hσ.ne', hpi.ne']
  rw [hrew, div_eq_inv_mul (Real.exp (-1 / 2)) (Real.sqrt (2 * Real.pi) * σ ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_exp_neg_sq_div_two_le t) (by positivity)

/-- Exact attainment of the sharp derivative bound at `x = σ`. -/
theorem abs_deriv_gaussianMollifier_at_sigma {σ : ℝ} (hσ : 0 < σ) :
    |-(σ / σ ^ 2) * gaussianMollifier σ σ| =
      Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * σ ^ 2) := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianMollifier_apply, abs_mul, abs_neg, abs_div, abs_of_pos hσ,
    abs_of_pos (sq_pos_of_pos hσ), abs_mul, abs_inv, abs_of_pos (mul_pos hpi hσ),
    abs_of_pos (Real.exp_pos _), show -σ ^ 2 / (2 * σ ^ 2) = -1 / 2 by field_simp [hσ.ne']]
  field_simp [hσ.ne', hpi.ne']

/-- `gaussianMollifier σ` is globally Lipschitz with sharp constant
`gaussianMollifierLipConst σ`. -/
theorem lipschitzWith_gaussianMollifier {σ : ℝ} (hσ : 0 < σ) :
    LipschitzWith (gaussianMollifierLipConst σ) (gaussianMollifier σ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_gaussianMollifier hσ x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, coe_gaussianMollifierLipConst,
    (hasDerivAt_gaussianMollifier hσ x).deriv]
  exact abs_deriv_gaussianMollifier_le hσ x

/-- For fixed `x`, `y ↦ gaussianMollifier σ (x - y)` is Lipschitz with constant
`gaussianMollifierLipConst σ`. -/
theorem lipschitzWith_gaussianMollifier_sub_left {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    LipschitzWith (gaussianMollifierLipConst σ) (fun y ↦ gaussianMollifier σ (x - y)) :=
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    have h := (lipschitzWith_gaussianMollifier hσ).dist_le_mul (x - y) (x - z)
    rwa [show dist (x - y) (x - z) = dist y z by
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]] at h

/-- Explicit pointwise Lipschitz estimate for `gaussianMollifier σ`. -/
theorem abs_gaussianMollifier_sub_le {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    |gaussianMollifier σ x - gaussianMollifier σ y| ≤
      (Real.exp (-1 / 2) / (Real.sqrt (2 * Real.pi) * σ ^ 2)) * |x - y| := by
  simpa [Real.dist_eq, coe_gaussianMollifierLipConst] using
    (lipschitzWith_gaussianMollifier hσ).dist_le_mul x y

/-- **Gaussian semigroup self-convolution identity.** For `0 < σ` and `τ = σ / √2`,
`∫ z, gaussianMollifier τ (x - z) * gaussianMollifier τ z = gaussianMollifier σ x`. -/
theorem integral_gaussianMollifier_mul_self {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ z : ℝ, gaussianMollifier (σ / Real.sqrt 2) (x - z) *
      gaussianMollifier (σ / Real.sqrt 2) z = gaussianMollifier σ x := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrew : (fun z : ℝ ↦ gaussianMollifier (σ / Real.sqrt 2) (x - z) *
      gaussianMollifier (σ / Real.sqrt 2) z) =
      fun z ↦ (Real.pi * σ ^ 2)⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) *
        (fun u ↦ Real.exp (-(2 / σ ^ 2) * u ^ 2)) (z - x / 2) := by
    ext z; simp only [gaussianMollifier_apply]
    have hexp : -(x - z) ^ 2 / (2 * (σ / Real.sqrt 2) ^ 2) +
        -z ^ 2 / (2 * (σ / Real.sqrt 2) ^ 2) =
        -x ^ 2 / (2 * σ ^ 2) + -(2 / σ ^ 2) * (z - x / 2) ^ 2 := by
      rw [div_pow, h2]; field_simp [hσ.ne']; ring
    have hpre : (Real.sqrt (2 * Real.pi) * (σ / Real.sqrt 2))⁻¹ *
        (Real.sqrt (2 * Real.pi) * (σ / Real.sqrt 2))⁻¹ = (Real.pi * σ ^ 2)⁻¹ := by
      rw [Real.sqrt_mul zero_le_two, mul_right_comm (Real.sqrt 2),
        mul_div_cancel₀ _ hs2.ne', ← mul_inv, mul_mul_mul_comm, ← sq, ← sq,
        Real.sq_sqrt Real.pi_pos.le, mul_comm]
    rw [mul_mul_mul_comm, ← Real.exp_add, hexp, Real.exp_add, hpre, mul_assoc]
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(2 / σ ^ 2) * u ^ 2)) (x / 2),
    integral_gaussian (2 / σ ^ 2), gaussianMollifier_apply,
    show Real.pi / (2 / σ ^ 2) = (Real.pi * σ ^ 2) / 2 by field_simp [hσ.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le,
    Real.sqrt_mul zero_le_two]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hσ.ne', hpi.ne', hs2.ne', Real.pi_pos.ne']; rw [Real.sq_sqrt Real.pi_pos.le]

/-- **Symmetric Gaussian kernel factorization.** For `0 < σ` and `τ = σ / √2`,
`gaussianMollifier σ (x - y) = ∫ z, gaussianMollifier τ (x - z) * gaussianMollifier τ (y - z)`. -/
theorem gaussianMollifier_sub_eq_integral {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    gaussianMollifier σ (x - y) =
      ∫ z : ℝ, gaussianMollifier (σ / Real.sqrt 2) (x - z) *
        gaussianMollifier (σ / Real.sqrt 2) (y - z) := by
  symm
  let φ : ℝ → ℝ := fun u ↦ gaussianMollifier (σ / Real.sqrt 2) ((x - y) - u) *
    gaussianMollifier (σ / Real.sqrt 2) u
  have hsym : (fun z : ℝ ↦ gaussianMollifier (σ / Real.sqrt 2) (x - z) *
      gaussianMollifier (σ / Real.sqrt 2) (y - z)) = fun z ↦ φ (z - y) := by
    ext z; rw [gaussianMollifier_sub_comm (σ / Real.sqrt 2) y z]
    dsimp only [φ]; rw [show x - z = (x - y) - (z - y) by ring]
  rw [hsym, integral_sub_right_eq_self φ y, integral_gaussianMollifier_mul_self hσ (x - y)]

end GaussianMollifier

/-! ### Gaussian convolution coupling `ρ_σ ★ μ` -/

section GaussianConv

/-- Convolution of a real measure `μ` with the Gaussian mollifier `ρ_σ`:
$(\rho_\sigma \star \mu)(x) = \int_{\mathbb{R}} \rho_\sigma(x - y)\,\mathrm{d}\mu(y)$. -/
noncomputable def gaussianConv (σ : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y, gaussianMollifier σ (x - y) ∂μ

theorem gaussianConv_def (σ : ℝ) (μ : Measure ℝ) :
    gaussianConv σ μ = fun x ↦ ∫ y, gaussianMollifier σ (x - y) ∂μ := by rfl

@[simp, grind =]
theorem gaussianConv_apply (σ : ℝ) (μ : Measure ℝ) (x : ℝ) :
    gaussianConv σ μ x = ∫ y, gaussianMollifier σ (x - y) ∂μ := by rfl

/-- `gaussianConv` is the `integralKernelCoupling` associated to `(x, y) ↦ ρ_σ(x - y)`. -/
theorem gaussianConv_eq_integralKernelCoupling (σ : ℝ) (μ : Measure ℝ) (x : ℝ) :
    gaussianConv σ μ x =
      integralKernelCoupling (fun u v ↦ gaussianMollifier σ (u - v)) μ x := by rfl

/-- Convolving a Dirac mass `δ_a` with `ρ_σ` shifts the mollifier to `a`. -/
theorem gaussianConv_dirac (σ a x : ℝ) :
    gaussianConv σ (Measure.dirac a) x = gaussianMollifier σ (x - a) := by
  rw [gaussianConv_apply, integral_dirac]

/-- Integrability of `y ↦ gaussianMollifier σ (x - y)` against any finite measure (`0 ≤ σ`). -/
theorem integrable_gaussianMollifier_sub {σ : ℝ} (hσ : 0 ≤ σ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (x : ℝ) : Integrable (fun y ↦ gaussianMollifier σ (x - y)) μ := by
  have hm : AEStronglyMeasurable (fun y ↦ gaussianMollifier σ (x - y)) μ :=
    ((continuous_gaussianMollifier σ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine Integrable.of_bound hm (Real.sqrt (2 * Real.pi) * σ)⁻¹ (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianMollifier_nonneg hσ _)]; exact gaussianMollifier_le hσ _

/-- Nonnegativity of `gaussianConv σ μ x` for `0 ≤ σ`. -/
theorem gaussianConv_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (μ : Measure ℝ) (x : ℝ) :
    0 ≤ gaussianConv σ μ x := integral_nonneg fun y ↦ gaussianMollifier_nonneg hσ (x - y)

/-- Uniform upper bound `gaussianConv σ μ x ≤ (√(2π) σ)⁻¹` for a probability measure `μ`. -/
theorem gaussianConv_le {σ : ℝ} (hσ : 0 ≤ σ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    gaussianConv σ μ x ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ :=
  (integral_mono (integrable_gaussianMollifier_sub hσ μ x) (integrable_const _)
    fun y ↦ gaussianMollifier_le hσ (x - y)).trans_eq (by simp)

/-- Spatial Lipschitz continuity of `x ↦ gaussianConv σ μ x` for any probability measure `μ`. -/
theorem abs_gaussianConv_sub_le {σ : ℝ} (hσ : 0 < σ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x y : ℝ) :
    |gaussianConv σ μ x - gaussianConv σ μ y| ≤ (gaussianMollifierLipConst σ : ℝ) * |x - y| := by
  have hx := integrable_gaussianMollifier_sub hσ.le μ x
  have hy := integrable_gaussianMollifier_sub hσ.le μ y
  rw [gaussianConv_apply, gaussianConv_apply, ← integral_sub hx hy]
  calc |∫ z, (gaussianMollifier σ (x - z) - gaussianMollifier σ (y - z)) ∂μ|
      ≤ ∫ z, |gaussianMollifier σ (x - z) - gaussianMollifier σ (y - z)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _z, (gaussianMollifierLipConst σ : ℝ) * |x - y| ∂μ := by
        refine integral_mono (hx.sub hy).abs (integrable_const _) fun z ↦ ?_
        have h := (lipschitzWith_gaussianMollifier hσ).dist_le_mul (x - z) (y - z)
        simpa [Real.dist_eq, sub_sub_sub_cancel_right] using h
    _ = (gaussianMollifierLipConst σ : ℝ) * |x - y| := by simp

/-- Bundled spatial `LipschitzWith` estimate for `gaussianConv σ μ`. -/
theorem lipschitzWith_gaussianConv_space {σ : ℝ} (hσ : 0 < σ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : LipschitzWith (gaussianMollifierLipConst σ) (gaussianConv σ μ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_gaussianConv_sub_le hσ μ x y

/-- `W₁`-Lipschitz continuity of `μ ↦ gaussianConv σ μ x` on `TauCeti.WassersteinSpace 1 ℝ`. -/
theorem abs_gaussianConv_sub_measure_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ)
    (μ ν : TauCeti.WassersteinSpace 1 ℝ) :
    |gaussianConv σ ((μ : ProbabilityMeasure ℝ) : Measure ℝ) x -
      gaussianConv σ ((ν : ProbabilityMeasure ℝ) : Measure ℝ) x| ≤
      (gaussianMollifierLipConst σ : ℝ) * dist μ ν :=
  abs_integralKernelCoupling_sub_le_mul_dist
    (K := fun u v ↦ gaussianMollifier σ (u - v))
    (lipschitzWith_gaussianMollifier_sub_left hσ x) μ ν

/-- Bundled `W₁` `LipschitzWith` estimate for `μ ↦ gaussianConv σ μ x`. -/
theorem lipschitzWith_gaussianConv_measure {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    LipschitzWith (gaussianMollifierLipConst σ)
      (fun μ : TauCeti.WassersteinSpace 1 ℝ ↦
        gaussianConv σ ((μ : ProbabilityMeasure ℝ) : Measure ℝ) x) :=
  lipschitzWith_integralKernelCoupling
    (K := fun u v ↦ gaussianMollifier σ (u - v))
    (lipschitzWith_gaussianMollifier_sub_left hσ x)

private lemma lintegral_enorm_gaussianMollifier_sub_le {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∫⁻ z : ℝ, ‖gaussianMollifier τ (x - z)‖ₑ ≤ 1 := by
  rw [show (fun z : ℝ ↦ ‖gaussianMollifier τ (x - z)‖ₑ) = fun z ↦ ‖gaussianMollifier τ (z - x)‖ₑ
      from funext fun z ↦ by rw [gaussianMollifier_sub_comm],
    lintegral_sub_right_eq_self (fun u : ℝ ↦ ‖gaussianMollifier τ u‖ₑ) x,
    lintegral_enorm_gaussianMollifier_eq_one hτ]

private lemma gaussianMollifier_bdd_abs {τ : ℝ} (hτ : 0 < τ) (x z : ℝ) :
    |gaussianMollifier τ (x - z)| ≤ (Real.sqrt (2 * Real.pi) * τ)⁻¹ := by
  rw [abs_of_nonneg (gaussianMollifier_nonneg hτ.le _)]; exact gaussianMollifier_le hτ.le _

/-- Exact Fubini quadratic-form identity for `gaussianConv σ` on finite measures `μ, ν`. -/
theorem integral_sub_gaussianConv_eq_integral_sq {σ : ℝ} (hσ : 0 < σ)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫ x, (gaussianConv σ μ x - gaussianConv σ ν x) ∂μ -
      ∫ x, (gaussianConv σ μ x - gaussianConv σ ν x) ∂ν =
      ∫ z : ℝ, (∫ x, gaussianMollifier (σ / Real.sqrt 2) (x - z) ∂μ -
        ∫ x, gaussianMollifier (σ / Real.sqrt 2) (x - z) ∂ν) ^ 2 := by
  set τ : ℝ := σ / Real.sqrt 2
  have hτ : 0 < τ := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hmeas : StronglyMeasurable (Function.uncurry fun x z ↦ gaussianMollifier τ (x - z)) :=
    (continuous_gaussianMollifier_sub τ).stronglyMeasurable
  exact integral_sub_integralKernelCoupling_eq_integral_sq hmeas (gaussianMollifier_bdd_abs hτ)
    (integrable_uncurry_of_lintegral_enorm_le hmeas ENNReal.one_ne_top
      (lintegral_enorm_gaussianMollifier_sub_le hτ))
    (integrable_uncurry_of_lintegral_enorm_le hmeas ENNReal.one_ne_top
      (lintegral_enorm_gaussianMollifier_sub_le hτ))
    (gaussianMollifier_sub_eq_integral hσ)

/-- `gaussianConv σ` is Lasry–Lions monotone on `TauCeti.WassersteinSpace 1 ℝ` for `0 < σ`. -/
theorem isLasryLionsMonotone_gaussianConv {σ : ℝ} (hσ : 0 < σ) :
    IsLasryLionsMonotone (fun (μ : TauCeti.WassersteinSpace 1 ℝ) ↦
      gaussianConv σ ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  set τ : ℝ := σ / Real.sqrt 2
  have hτ : 0 < τ := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  exact isLasryLionsMonotone_integralKernelCoupling ENNReal.one_ne_top
    (continuous_gaussianMollifier_sub τ).stronglyMeasurable (gaussianMollifier_bdd_abs hτ)
    (lintegral_enorm_gaussianMollifier_sub_le hτ) (gaussianMollifier_sub_eq_integral hσ)

/-- Non-negative scaling of `gaussianConv σ` is Lasry–Lions monotone. -/
theorem isLasryLionsMonotone_const_mul_gaussianConv {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ) :
    IsLasryLionsMonotone (fun (μ : TauCeti.WassersteinSpace 1 ℝ) x ↦
      θ * gaussianConv σ ((μ : ProbabilityMeasure ℝ) : Measure ℝ) x) :=
  (isLasryLionsMonotone_gaussianConv hσ).const_mul hθ

/-- Discrete quadratic-form identity for the Gaussian mollifier kernel. -/
theorem sum_mul_sum_gaussianMollifier_eq_integral_sq {ι : Type*} (s : Finset ι)
    (w₁ w₂ : ι → ℝ) (p : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ i ∈ s, (w₁ i - w₂ i) * (∑ j ∈ s, gaussianMollifier σ (p i - p j) * (w₁ j - w₂ j)) =
      ∫ z : ℝ, (∑ i ∈ s, (w₁ i - w₂ i) *
        gaussianMollifier (σ / Real.sqrt 2) (p i - z)) ^ 2 := by
  set τ : ℝ := σ / Real.sqrt 2
  have hτ : 0 < τ := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  refine sum_mul_sum_kernel_sub_eq_integral_sq s w₁ w₂ p
    (K := fun u v ↦ gaussianMollifier σ (u - v)) (φ := fun u z ↦ gaussianMollifier τ (u - z))
    (fun i _ j _ ↦ gaussianMollifier_sub_eq_integral hσ (p i) (p j)) (fun i _ j _ ↦ ?_)
  have hint : Integrable (fun z : ℝ ↦ gaussianMollifier τ (p j - z)) := by
    rw [show (fun z : ℝ ↦ gaussianMollifier τ (p j - z)) = fun z ↦ gaussianMollifier τ (z - p j)
      from funext fun z ↦ gaussianMollifier_sub_comm τ (p j) z]
    exact (integrable_gaussianMollifier hτ).comp_sub_right (p j)
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ gaussianMollifier τ (p i - z)) volume :=
    ((continuous_gaussianMollifier τ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hint.bdd_mul (c := (Real.sqrt (2 * Real.pi) * τ)⁻¹) hm (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianMollifier_nonneg hτ.le _)]; exact gaussianMollifier_le hτ.le _

/-- Discrete Lasry–Lions monotonicity (positive semidefiniteness) of `gaussianMollifier σ`. -/
theorem sum_mul_sum_gaussianMollifier_nonneg {ι : Type*} (s : Finset ι)
    (w₁ w₂ : ι → ℝ) (p : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ ∑ i ∈ s, (w₁ i - w₂ i) *
      (∑ j ∈ s, gaussianMollifier σ (p i - p j) * (w₁ j - w₂ j)) := by
  rw [sum_mul_sum_gaussianMollifier_eq_integral_sq s w₁ w₂ p hσ]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-! ### Non-vacuity, negative witness, and sharp sign characterization -/

private noncomputable def diracWasserstein1 (a : ℝ) : TauCeti.WassersteinSpace 1 ℝ :=
  TauCeti.WassersteinSpace.mk (diracProba a)
    (by simpa [diracProba] using TauCeti.hasFiniteMoment_dirac (1 : ℝ≥0∞) a)

private theorem coe_diracWasserstein1 (a : ℝ) :
    ((diracWasserstein1 a : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac a :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Strictly negative scaling of `gaussianConv σ` fails Lasry–Lions monotonicity, witnessed by
Dirac masses `δ₀` and `δ₁`. -/
theorem not_isLasryLionsMonotone_const_mul_gaussianConv_of_neg {σ θ : ℝ}
    (hσ : 0 < σ) (hθ : θ < 0) :
    ¬ IsLasryLionsMonotone (fun (μ : TauCeti.WassersteinSpace 1 ℝ) x ↦
      θ * gaussianConv σ ((μ : ProbabilityMeasure ℝ) : Measure ℝ) x) := by
  intro hmono
  have hle := hmono.sub_integral_nonneg (diracWasserstein1 0) (diracWasserstein1 1)
  simp only [coe_diracWasserstein1, gaussianConv_dirac, integral_dirac, sub_zero,
    sub_self, zero_sub, gaussianMollifier_neg] at hle
  have hgap : gaussianMollifier σ 1 < gaussianMollifier σ 0 := by
    simp only [gaussianMollifier_apply, one_pow, zero_pow two_ne_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    have hexp : Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    have hcoeff : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹ :=
      inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)
    exact (mul_lt_mul_of_pos_left hexp hcoeff).trans_eq (mul_one _)
  rw [show θ * gaussianMollifier σ 0 - θ * gaussianMollifier σ 1 -
      (θ * gaussianMollifier σ 1 - θ * gaussianMollifier σ 0) =
      2 * θ * (gaussianMollifier σ 0 - gaussianMollifier σ 1) by ring] at hle
  linarith [mul_neg_of_neg_of_pos (by linarith : 2 * θ < 0) (sub_pos.mpr hgap)]

/-- Sharp sign characterization: `θ * (ρ_σ ★ μ)` is Lasry–Lions monotone iff `0 ≤ θ`. -/
theorem isLasryLionsMonotone_const_mul_gaussianConv_iff {σ θ : ℝ} (hσ : 0 < σ) :
    IsLasryLionsMonotone (fun (μ : TauCeti.WassersteinSpace 1 ℝ) x ↦
      θ * gaussianConv σ ((μ : ProbabilityMeasure ℝ) : Measure ℝ) x) ↔ 0 ≤ θ :=
  ⟨fun h ↦ by
    by_contra hlt
    exact not_isLasryLionsMonotone_const_mul_gaussianConv_of_neg hσ (lt_of_not_ge hlt) h,
   isLasryLionsMonotone_const_mul_gaussianConv hσ⟩

/-- Non-vacuity witness: `gaussianConv 1` is Lasry–Lions monotone on
`TauCeti.WassersteinSpace 1 ℝ`. -/
theorem isLasryLionsMonotone_gaussianConv_one :
    IsLasryLionsMonotone (fun (μ : TauCeti.WassersteinSpace 1 ℝ) ↦
      gaussianConv 1 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :=
  isLasryLionsMonotone_gaussianConv zero_lt_one

/-- Negative witness: `-(gaussianConv σ)` is NOT Lasry–Lions monotone for any `0 < σ` (in
particular for `σ = 1`), refuted by Dirac masses `δ₀` and `δ₁`. -/
theorem not_isLasryLionsMonotone_neg_gaussianConv {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsLasryLionsMonotone (fun (μ : TauCeti.WassersteinSpace 1 ℝ) x ↦
      -gaussianConv σ ((μ : ProbabilityMeasure ℝ) : Measure ℝ) x) := by
  simpa using not_isLasryLionsMonotone_const_mul_gaussianConv_of_neg hσ (by norm_num : (-1 : ℝ) < 0)

end GaussianConv

end PaperLib.ProbabilityTheory
