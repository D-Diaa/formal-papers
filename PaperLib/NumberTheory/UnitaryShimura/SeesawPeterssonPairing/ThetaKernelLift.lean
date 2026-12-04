module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Automorphic Theta Kernels, Unitary Theta Lifts, and Petersson Adjointness

This module develops the measure-theoretic and Hilbert-space foundations of unitary theta lifts,
Petersson inner pairings, Hecke/translation bi-equivariance, and doubled theta kernel pure-tensor
factorization underlying the Rallis inner product formula (following R. Howe (1979), J.-S. Li
(1992), *J. Reine Angew. Math.* **428**, 177–217, §2–§3, and E. Lapid and S. Rallis (2005),
*Ann. of Math.* (2) **161**, 895–947, §2):

1. **Petersson Pairing, Orthogonality, and Diagonal $L^2$ Positivity**:
   `peterssonPairing` (`⟨f₁, f₂⟩_μ = ∫ x, f₁ x * conj (f₂ x) ∂μ`) and `IsOrthogonalPetersson`,
   sesquilinearity, unconditional Hermitian conjugate-symmetry (`star_peterssonPairing`), diagonal
   $L^2$-norm evaluation (`peterssonPairing_self_re_eq_integral_norm_sq`), and Pythagorean
   additivity under Petersson orthogonality.
2. **Unitary Theta Lift, Dual Theta Lift, and Petersson Adjointness**:
   `thetaLift`, `dualThetaLift`, bilinearity in both kernel and automorphic input, and the Fubini
   Petersson adjointness theorem (`peterssonPairing_thetaLift_eq_dual`) on $s$-finite quotients.
3. **Bi-Equivariant Kernels and Doubled Theta Kernel Factorization**:
   `IsBiEquivariantKernel`, Hecke/translation intertwining (`thetaLift_intertwines_equivariant`),
   the doubled unitary kernel `doubledThetaKernel` for $V \oplus (-V)$, conjugate-swap symmetry,
   diagonal nonnegativity, pure-tensor factorization (`thetaLift_doubledThetaKernel_prod`), and
   the Rallis doubling integral (`integral_thetaLift_doubledThetaKernel_eq_peterssonPairing`).
4. **Continuous Rank-One Fourier Witness and Mode-Selection Sharpness**:
   Explicit instantiation on `unitIntervalMeasure = Measure.restrict volume (Set.Icc 0 1)` with
   Fourier modes `fourierMode` and rank-one theta kernels `fourierThetaKernel`, establishing
   strict $L^2$ positivity (`peterssonPairing_thetaLift_fourierMode_pos`) and orthogonal-mode
   vanishing (`thetaLift_orthogonal_mode_eq_zero`).
-/

@[expose] public section

open MeasureTheory Complex
open scoped ComplexConjugate

namespace UnitaryShimura.SeesawPetersson.ThetaKernelLift

/-! ### 1. Petersson Pairing, Orthogonality, and Diagonal $L^2$ Positivity -/

/-- The sesquilinear Petersson inner pairing `⟨f₁, f₂⟩_μ = ∫ x, f₁ x * conj (f₂ x) ∂μ` on a
measurable automorphic quotient `(X, μ)`, complex-linear in `f₁` and conjugate-linear in `f₂`
(`\label{def:us-tkl-petersson-pairing}`). -/
noncomputable def peterssonPairing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f₁ f₂ : X → ℂ) : ℂ :=
  ∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂μ

/-- Definitional unfolding of `peterssonPairing` (`\label{def:us-tkl-petersson-pairing}`). -/
theorem peterssonPairing_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonPairing μ f₁ f₂ = ∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂μ :=
  rfl

/-- Two complex-valued functions `f₁, f₂ : X → ℂ` are Petersson orthogonal with respect to `μ` if
their Petersson pairing vanishes (`\label{def:us-tkl-orthogonal-petersson}`). -/
def IsOrthogonalPetersson {X : Type*} [MeasurableSpace X] (μ : Measure X) (f₁ f₂ : X → ℂ) : Prop :=
  peterssonPairing μ f₁ f₂ = 0

/-- Definitional unfolding of `IsOrthogonalPetersson`
(`\label{def:us-tkl-orthogonal-petersson}`). -/
theorem isOrthogonalPetersson_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f₁ f₂ : X → ℂ) :
    IsOrthogonalPetersson μ f₁ f₂ ↔ peterssonPairing μ f₁ f₂ = 0 :=
  Iff.rfl

/-- Left zero law for `peterssonPairing` (`\label{prop:us-tkl-petersson-sesquilinear}`). -/
@[scoped simp]
theorem peterssonPairing_zero_left {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    peterssonPairing μ 0 f = 0 := by
  simp [peterssonPairing]

/-- Right zero law for `peterssonPairing` (`\label{prop:us-tkl-petersson-sesquilinear}`). -/
@[scoped simp]
theorem peterssonPairing_zero_right {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    peterssonPairing μ f 0 = 0 := by
  simp [peterssonPairing]

/-- Zero pairing on the zero measure (`\label{def:us-tkl-petersson-pairing}`). -/
@[scoped simp]
theorem peterssonPairing_zero_measure {X : Type*} [MeasurableSpace X] (f₁ f₂ : X → ℂ) :
    peterssonPairing (0 : Measure X) f₁ f₂ = 0 := by
  simp [peterssonPairing]

/-- Complex scalar linearity in the left argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
@[scoped simp]
theorem peterssonPairing_smul_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonPairing μ (c • f₁) f₂ = c * peterssonPairing μ f₁ f₂ := by
  unfold peterssonPairing
  have hfun : (fun x ↦ (c • f₁) x * starRingEnd ℂ (f₂ x)) =
      fun x ↦ c * (f₁ x * starRingEnd ℂ (f₂ x)) := by
    ext x
    simp [Pi.smul_apply, mul_assoc]
  rw [hfun, integral_const_mul]

/-- Pointwise constant multiplication in the left argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem peterssonPairing_const_mul_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonPairing μ (fun x ↦ c * f₁ x) f₂ = c * peterssonPairing μ f₁ f₂ :=
  peterssonPairing_smul_left μ c f₁ f₂

/-- Conjugate-linear scalar law in the right argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
@[scoped simp]
theorem peterssonPairing_smul_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonPairing μ f₁ (c • f₂) = starRingEnd ℂ c * peterssonPairing μ f₁ f₂ := by
  unfold peterssonPairing
  have hfun : (fun x ↦ f₁ x * starRingEnd ℂ ((c • f₂) x)) =
      fun x ↦ starRingEnd ℂ c * (f₁ x * starRingEnd ℂ (f₂ x)) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [hfun, integral_const_mul]

/-- Pointwise constant multiplication in the right argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem peterssonPairing_const_mul_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℂ) (f₁ f₂ : X → ℂ) :
    peterssonPairing μ f₁ (fun x ↦ c * f₂ x) = starRingEnd ℂ c * peterssonPairing μ f₁ f₂ :=
  peterssonPairing_smul_right μ c f₁ f₂

/-- Negation in the left argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
@[scoped simp]
theorem peterssonPairing_neg_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonPairing μ (-f₁) f₂ = -peterssonPairing μ f₁ f₂ := by
  have hneg : (-f₁) = (-1 : ℂ) • f₁ := by
    ext x
    simp
  rw [hneg, peterssonPairing_smul_left]
  ring

/-- Negation in the right argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
@[scoped simp]
theorem peterssonPairing_neg_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f₁ f₂ : X → ℂ) :
    peterssonPairing μ f₁ (-f₂) = -peterssonPairing μ f₁ f₂ := by
  have hneg : (-f₂) = (-1 : ℂ) • f₂ := by
    ext x
    simp
  rw [hneg, peterssonPairing_smul_right]
  simp

/-- Additivity in the left argument of `peterssonPairing` under $L^1(\mu)$ integrability
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem peterssonPairing_add_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f₁ f₂ g : X → ℂ}
    (hf₁ : Integrable (fun x ↦ f₁ x * starRingEnd ℂ (g x)) μ)
    (hf₂ : Integrable (fun x ↦ f₂ x * starRingEnd ℂ (g x)) μ) :
    peterssonPairing μ (f₁ + f₂) g = peterssonPairing μ f₁ g + peterssonPairing μ f₂ g := by
  unfold peterssonPairing
  have hfun : (fun x ↦ (f₁ + f₂) x * starRingEnd ℂ (g x)) =
      fun x ↦ f₁ x * starRingEnd ℂ (g x) + f₂ x * starRingEnd ℂ (g x) := by
    ext x
    simp [Pi.add_apply, add_mul]
  rw [hfun, integral_add hf₁ hf₂]

/-- Additivity in the right argument of `peterssonPairing` under $L^1(\mu)$ integrability
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem peterssonPairing_add_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g₁ g₂ : X → ℂ}
    (hg₁ : Integrable (fun x ↦ f x * starRingEnd ℂ (g₁ x)) μ)
    (hg₂ : Integrable (fun x ↦ f x * starRingEnd ℂ (g₂ x)) μ) :
    peterssonPairing μ f (g₁ + g₂) = peterssonPairing μ f g₁ + peterssonPairing μ f g₂ := by
  unfold peterssonPairing
  have hfun : (fun x ↦ f x * starRingEnd ℂ ((g₁ + g₂) x)) =
      fun x ↦ f x * starRingEnd ℂ (g₁ x) + f x * starRingEnd ℂ (g₂ x) := by
    ext x
    simp [Pi.add_apply, map_add, mul_add]
  rw [hfun, integral_add hg₁ hg₂]

/-- Subtraction in the left argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem peterssonPairing_sub_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f₁ f₂ g : X → ℂ}
    (hf₁ : Integrable (fun x ↦ f₁ x * starRingEnd ℂ (g x)) μ)
    (hf₂ : Integrable (fun x ↦ f₂ x * starRingEnd ℂ (g x)) μ) :
    peterssonPairing μ (f₁ - f₂) g = peterssonPairing μ f₁ g - peterssonPairing μ f₂ g := by
  rw [sub_eq_add_neg]
  have hf₂_neg : Integrable (fun x ↦ (-f₂) x * starRingEnd ℂ (g x)) μ := by
    simpa [Pi.neg_apply, neg_mul] using hf₂.neg
  rw [peterssonPairing_add_left μ hf₁ hf₂_neg, peterssonPairing_neg_left, sub_eq_add_neg]

/-- Subtraction in the right argument of `peterssonPairing`
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem peterssonPairing_sub_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g₁ g₂ : X → ℂ}
    (hg₁ : Integrable (fun x ↦ f x * starRingEnd ℂ (g₁ x)) μ)
    (hg₂ : Integrable (fun x ↦ f x * starRingEnd ℂ (g₂ x)) μ) :
    peterssonPairing μ f (g₁ - g₂) = peterssonPairing μ f g₁ - peterssonPairing μ f g₂ := by
  rw [sub_eq_add_neg]
  have hg₂_neg : Integrable (fun x ↦ f x * starRingEnd ℂ ((-g₂) x)) μ := by
    simpa [Pi.neg_apply, map_neg, mul_neg] using hg₂.neg
  rw [peterssonPairing_add_right μ hg₁ hg₂_neg, peterssonPairing_neg_right, sub_eq_add_neg]

/-- Unconditional Hermitian conjugate-symmetry of the Petersson pairing:
`conj ⟨f₁, f₂⟩_μ = ⟨f₂, f₁⟩_μ` (`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem star_peterssonPairing {X : Type*} [MeasurableSpace X] (μ : Measure X) (f₁ f₂ : X → ℂ) :
    starRingEnd ℂ (peterssonPairing μ f₁ f₂) = peterssonPairing μ f₂ f₁ := by
  unfold peterssonPairing
  rw [← integral_conj]
  congr 1
  ext x
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Pointwise algebraic identity `z * conj z = (‖z‖ ^ 2 : ℂ)`. -/
private lemma mul_conj_eq_ofReal_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Unconditional diagonal identity expressing `⟨f, f⟩_μ` as the complex coercion of the real
$L^2$-norm integral `∫ x, ‖f x‖ ^ 2 ∂μ` (`\label{prop:us-tkl-petersson-positivity}`). -/
theorem peterssonPairing_self_eq_ofReal_integral_norm_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) :
    peterssonPairing μ f f = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  unfold peterssonPairing
  have hfun : (fun x ↦ f x * starRingEnd ℂ (f x)) = fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    exact mul_conj_eq_ofReal_norm_sq (f x)
  rw [hfun, integral_complex_ofReal]

/-- The diagonal Petersson pairing `⟨f, f⟩_μ` has vanishing imaginary part unconditionally
(`\label{prop:us-tkl-petersson-positivity}`). -/
@[scoped simp]
theorem peterssonPairing_self_im_eq_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) :
    (peterssonPairing μ f f).im = 0 := by
  rw [peterssonPairing_self_eq_ofReal_integral_norm_sq, Complex.ofReal_im]

/-- Exact evaluation of the real part of the diagonal Petersson pairing as the $L^2$-norm square
integral `∫ x, ‖f x‖ ^ 2 ∂μ` (`\label{prop:us-tkl-petersson-positivity}`). -/
theorem peterssonPairing_self_re_eq_integral_norm_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) :
    (peterssonPairing μ f f).re = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [peterssonPairing_self_eq_ofReal_integral_norm_sq, Complex.ofReal_re]

/-- Unconditional real nonnegativity `0 ≤ Re ⟨f, f⟩_μ` of the diagonal Petersson pairing
(`\label{prop:us-tkl-petersson-positivity}`). -/
theorem peterssonPairing_self_re_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) :
    0 ≤ (peterssonPairing μ f f).re := by
  rw [peterssonPairing_self_re_eq_integral_norm_sq]
  exact integral_nonneg fun x ↦ sq_nonneg ‖f x‖

/-- Measure-preserving automorphisms preserve the Petersson pairing
(`\label{def:us-tkl-petersson-pairing}`). -/
theorem peterssonPairing_comp_measurePreserving {X X' : Type*}
    [MeasurableSpace X] [MeasurableSpace X'] {μ : Measure X} {μ' : Measure X'} (e : X ≃ᵐ X')
    (hmp : MeasurePreserving e μ μ') (f₁ f₂ : X' → ℂ) :
    peterssonPairing μ (fun x ↦ f₁ (e x)) (fun x ↦ f₂ (e x)) = peterssonPairing μ' f₁ f₂ := by
  unfold peterssonPairing
  exact hmp.integral_comp' (fun x' ↦ f₁ x' * starRingEnd ℂ (f₂ x'))

/-- Unconditional producer: the zero function on the left is Petersson orthogonal to every `f`
(`\label{def:us-tkl-orthogonal-petersson}`). -/
theorem isOrthogonalPetersson_zero_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) :
    IsOrthogonalPetersson μ 0 f := by
  rw [IsOrthogonalPetersson, peterssonPairing_zero_left]

/-- Unconditional producer: every `f` is Petersson orthogonal to the zero function on the right
(`\label{def:us-tkl-orthogonal-petersson}`). -/
theorem isOrthogonalPetersson_zero_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) :
    IsOrthogonalPetersson μ f 0 := by
  rw [IsOrthogonalPetersson, peterssonPairing_zero_right]

/-- Unconditional producer: pointwise disjoint support (`f₁ x * conj (f₂ x) = 0` everywhere)
implies Petersson orthogonality (`\label{def:us-tkl-orthogonal-petersson}`). -/
theorem isOrthogonalPetersson_of_pointwise_mul_eq_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f₁ f₂ : X → ℂ} (hdisj : ∀ x, f₁ x * starRingEnd ℂ (f₂ x) = 0) :
    IsOrthogonalPetersson μ f₁ f₂ := by
  rw [IsOrthogonalPetersson, peterssonPairing]
  simp [hdisj]

/-- Symmetry of Petersson orthogonality via Hermitian conjugate-symmetry
(`\label{prop:us-tkl-petersson-sesquilinear}`). -/
theorem IsOrthogonalPetersson.symm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f₁ f₂ : X → ℂ} (horth : IsOrthogonalPetersson μ f₁ f₂) :
    IsOrthogonalPetersson μ f₂ f₁ := by
  rw [IsOrthogonalPetersson, ← star_peterssonPairing, horth, map_zero]

/-- Left scalar closure of `IsOrthogonalPetersson` (`\label{def:us-tkl-orthogonal-petersson}`). -/
theorem IsOrthogonalPetersson.smul_left {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f₁ f₂ : X → ℂ} (horth : IsOrthogonalPetersson μ f₁ f₂) (c : ℂ) :
    IsOrthogonalPetersson μ (c • f₁) f₂ := by
  rw [IsOrthogonalPetersson, peterssonPairing_smul_left, horth, mul_zero]

/-- Right scalar closure of `IsOrthogonalPetersson` (`\label{def:us-tkl-orthogonal-petersson}`). -/
theorem IsOrthogonalPetersson.smul_right {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f₁ f₂ : X → ℂ} (horth : IsOrthogonalPetersson μ f₁ f₂) (c : ℂ) :
    IsOrthogonalPetersson μ f₁ (c • f₂) := by
  rw [IsOrthogonalPetersson, peterssonPairing_smul_right, horth, mul_zero]

/-- Pythagorean additivity of the diagonal Petersson pairing for orthogonal summands
(`\label{prop:us-tkl-petersson-positivity}`). -/
theorem peterssonPairing_add_self_of_orthogonal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f₁ f₂ : X → ℂ} (horth : IsOrthogonalPetersson μ f₁ f₂)
    (h₁₁ : Integrable (fun x ↦ f₁ x * starRingEnd ℂ (f₁ x)) μ)
    (h₁₂ : Integrable (fun x ↦ f₁ x * starRingEnd ℂ (f₂ x)) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * starRingEnd ℂ (f₁ x)) μ)
    (h₂₂ : Integrable (fun x ↦ f₂ x * starRingEnd ℂ (f₂ x)) μ) :
    peterssonPairing μ (f₁ + f₂) (f₁ + f₂) =
      peterssonPairing μ f₁ f₁ + peterssonPairing μ f₂ f₂ := by
  have hleft₁ : Integrable (fun x ↦ f₁ x * starRingEnd ℂ ((f₁ + f₂) x)) μ := by
    have hfun : (fun x ↦ f₁ x * starRingEnd ℂ ((f₁ + f₂) x)) =
        fun x ↦ f₁ x * starRingEnd ℂ (f₁ x) + f₁ x * starRingEnd ℂ (f₂ x) := by
      ext x
      simp [Pi.add_apply, map_add, mul_add]
    rw [hfun]
    exact h₁₁.add h₁₂
  have hleft₂ : Integrable (fun x ↦ f₂ x * starRingEnd ℂ ((f₁ + f₂) x)) μ := by
    have hfun : (fun x ↦ f₂ x * starRingEnd ℂ ((f₁ + f₂) x)) =
        fun x ↦ f₂ x * starRingEnd ℂ (f₁ x) + f₂ x * starRingEnd ℂ (f₂ x) := by
      ext x
      simp [Pi.add_apply, map_add, mul_add]
    rw [hfun]
    exact h₂₁.add h₂₂
  rw [peterssonPairing_add_left μ hleft₁ hleft₂]
  rw [peterssonPairing_add_right μ h₁₁ h₁₂]
  rw [peterssonPairing_add_right μ h₂₁ h₂₂]
  have horth_symm : peterssonPairing μ f₂ f₁ = 0 := horth.symm
  have horth_eq : peterssonPairing μ f₁ f₂ = 0 := horth
  rw [horth_eq, horth_symm]
  ring

/-! ### 2. Unitary Theta Lift, Dual Theta Lift, and Petersson Adjointness -/

/-- The unitary theta lift `Θ_θ(f)(y) = ∫ x, θ (x, y) * f x ∂μX`, complex-linear in both the
automorphic kernel `θ` and the input function `f` (`\label{def:us-tkl-theta-lift}`). -/
noncomputable def thetaLift {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) (f : X → ℂ) (y : Y) : ℂ :=
  ∫ x, θ (x, y) * f x ∂μX

/-- Definitional unfolding of `thetaLift` (`\label{def:us-tkl-theta-lift}`). -/
theorem thetaLift_apply {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) (f : X → ℂ) (y : Y) :
    thetaLift μX θ f y = ∫ x, θ (x, y) * f x ∂μX :=
  rfl

/-- The dual (adjoint) theta lift `Θ*_θ(F)(x) = ∫ y, conj (θ (x, y)) * F y ∂μY`, complex-linear
in `F` and conjugate-linear in `θ` (`\label{def:us-tkl-dual-theta-lift}`). -/
noncomputable def dualThetaLift {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (F : Y → ℂ) (x : X) : ℂ :=
  ∫ y, starRingEnd ℂ (θ (x, y)) * F y ∂μY

/-- Definitional unfolding of `dualThetaLift` (`\label{def:us-tkl-dual-theta-lift}`). -/
theorem dualThetaLift_apply {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (F : Y → ℂ) (x : X) :
    dualThetaLift μY θ F x = ∫ y, starRingEnd ℂ (θ (x, y)) * F y ∂μY :=
  rfl

/-- `thetaLift` maps `0` to `0` (`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem thetaLift_zero {X Y : Type*} [MeasurableSpace X] (μX : Measure X) (θ : X × Y → ℂ) :
    thetaLift μX θ 0 = 0 := by
  ext y
  simp [thetaLift]

/-- `thetaLift` against the zero kernel vanishes (`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem thetaLift_kernel_zero {X Y : Type*} [MeasurableSpace X] (μX : Measure X) (f : X → ℂ) :
    thetaLift μX (0 : X × Y → ℂ) f = 0 := by
  ext y
  simp [thetaLift]

/-- Scalar linearity of `thetaLift` in the function argument `f`
(`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem thetaLift_smul {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) (c : ℂ) (f : X → ℂ) :
    thetaLift μX θ (c • f) = c • thetaLift μX θ f := by
  ext y
  simp only [Pi.smul_apply, smul_eq_mul, thetaLift]
  have hfun : (fun x ↦ θ (x, y) * (c * f x)) = fun x ↦ c * (θ (x, y) * f x) := by
    ext x
    ring
  rw [hfun, integral_const_mul]

/-- Scalar linearity of `thetaLift` in the kernel argument `θ`
(`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem thetaLift_kernel_smul {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (c : ℂ) (θ : X × Y → ℂ) (f : X → ℂ) :
    thetaLift μX (c • θ) f = c • thetaLift μX θ f := by
  ext y
  simp only [Pi.smul_apply, smul_eq_mul, thetaLift]
  have hfun : (fun x ↦ c * θ (x, y) * f x) = fun x ↦ c * (θ (x, y) * f x) := by
    ext x
    ring
  rw [hfun, integral_const_mul]

/-- Negation in `f` for `thetaLift` (`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem thetaLift_neg {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) (f : X → ℂ) :
    thetaLift μX θ (-f) = -thetaLift μX θ f := by
  have hneg : (-f) = (-1 : ℂ) • f := by
    ext x
    simp
  rw [hneg, thetaLift_smul]
  ext y
  simp

/-- Pointwise additivity of `thetaLift` in `f` under $L^1(\mu_X)$ integrability
(`\label{lem:us-tkl-theta-lift-linearity}`). -/
theorem thetaLift_add {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) {f₁ f₂ : X → ℂ} (y : Y)
    (hf₁ : Integrable (fun x ↦ θ (x, y) * f₁ x) μX)
    (hf₂ : Integrable (fun x ↦ θ (x, y) * f₂ x) μX) :
    thetaLift μX θ (f₁ + f₂) y = thetaLift μX θ f₁ y + thetaLift μX θ f₂ y := by
  unfold thetaLift
  have hfun : (fun x ↦ θ (x, y) * (f₁ + f₂) x) =
      fun x ↦ θ (x, y) * f₁ x + θ (x, y) * f₂ x := by
    ext x
    simp [Pi.add_apply, mul_add]
  rw [hfun, integral_add hf₁ hf₂]

/-- Pointwise additivity of `thetaLift` in the kernel `θ` under $L^1(\mu_X)$ integrability
(`\label{lem:us-tkl-theta-lift-linearity}`). -/
theorem thetaLift_kernel_add {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) {θ₁ θ₂ : X × Y → ℂ} (f : X → ℂ) (y : Y)
    (hθ₁ : Integrable (fun x ↦ θ₁ (x, y) * f x) μX)
    (hθ₂ : Integrable (fun x ↦ θ₂ (x, y) * f x) μX) :
    thetaLift μX (θ₁ + θ₂) f y = thetaLift μX θ₁ f y + thetaLift μX θ₂ f y := by
  unfold thetaLift
  have hfun : (fun x ↦ (θ₁ + θ₂) (x, y) * f x) =
      fun x ↦ θ₁ (x, y) * f x + θ₂ (x, y) * f x := by
    ext x
    simp [Pi.add_apply, add_mul]
  rw [hfun, integral_add hθ₁ hθ₂]

/-- Evaluation of `thetaLift` on a separated rank-one kernel `θ(x, y) = α(x) * β(y)`
(`\label{def:us-tkl-theta-lift}`). -/
theorem thetaLift_separated_kernel {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (α : X → ℂ) (β : Y → ℂ) (f : X → ℂ) (y : Y) :
    thetaLift μX (fun p ↦ α p.1 * β p.2) f y = β y * ∫ x, α x * f x ∂μX := by
  unfold thetaLift
  have hfun : (fun x ↦ α x * β y * f x) = fun x ↦ β y * (α x * f x) := by
    ext x
    ring
  rw [hfun, integral_const_mul]

/-- `dualThetaLift` maps `0` to `0` (`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem dualThetaLift_zero {X Y : Type*} [MeasurableSpace Y] (μY : Measure Y) (θ : X × Y → ℂ) :
    dualThetaLift μY θ 0 = 0 := by
  ext x
  simp [dualThetaLift]

/-- `dualThetaLift` against the zero kernel vanishes (`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem dualThetaLift_kernel_zero {X Y : Type*} [MeasurableSpace Y] (μY : Measure Y) (F : Y → ℂ) :
    dualThetaLift μY (0 : X × Y → ℂ) F = 0 := by
  ext x
  simp [dualThetaLift]

/-- Scalar linearity of `dualThetaLift` in `F` (`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem dualThetaLift_smul {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (c : ℂ) (F : Y → ℂ) :
    dualThetaLift μY θ (c • F) = c • dualThetaLift μY θ F := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, dualThetaLift]
  have hfun : (fun y ↦ starRingEnd ℂ (θ (x, y)) * (c * F y)) =
      fun y ↦ c * (starRingEnd ℂ (θ (x, y)) * F y) := by
    ext y
    ring
  rw [hfun, integral_const_mul]

/-- Conjugate-linear scalar law of `dualThetaLift` in the kernel `θ`
(`\label{lem:us-tkl-theta-lift-linearity}`). -/
@[scoped simp]
theorem dualThetaLift_kernel_smul {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (c : ℂ) (θ : X × Y → ℂ) (F : Y → ℂ) :
    dualThetaLift μY (c • θ) F = starRingEnd ℂ c • dualThetaLift μY θ F := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, dualThetaLift]
  have hfun : (fun y ↦ starRingEnd ℂ (c * θ (x, y)) * F y) =
      fun y ↦ starRingEnd ℂ c * (starRingEnd ℂ (θ (x, y)) * F y) := by
    ext y
    rw [map_mul, mul_assoc]
  rw [hfun, integral_const_mul]

/-- Pointwise additivity of `dualThetaLift` in `F` under $L^1(\mu_Y)$ integrability
(`\label{lem:us-tkl-theta-lift-linearity}`). -/
theorem dualThetaLift_add {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) {F₁ F₂ : Y → ℂ} (x : X)
    (hF₁ : Integrable (fun y ↦ starRingEnd ℂ (θ (x, y)) * F₁ y) μY)
    (hF₂ : Integrable (fun y ↦ starRingEnd ℂ (θ (x, y)) * F₂ y) μY) :
    dualThetaLift μY θ (F₁ + F₂) x = dualThetaLift μY θ F₁ x + dualThetaLift μY θ F₂ x := by
  unfold dualThetaLift
  have hfun : (fun y ↦ starRingEnd ℂ (θ (x, y)) * (F₁ + F₂) y) =
      fun y ↦ starRingEnd ℂ (θ (x, y)) * F₁ y + starRingEnd ℂ (θ (x, y)) * F₂ y := by
    ext y
    simp [Pi.add_apply, mul_add]
  rw [hfun, integral_add hF₁ hF₂]

/-- Realization of `dualThetaLift` as a forward `thetaLift` with respect to the conjugate-swapped
kernel `(y, x) ↦ conj (θ (x, y))` (`\label{def:us-tkl-dual-theta-lift}`). -/
theorem dualThetaLift_eq_thetaLift_conjSwap {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (F : Y → ℂ) (x : X) :
    dualThetaLift μY θ F x = thetaLift μY (fun q : Y × X ↦ starRingEnd ℂ (θ (q.2, q.1))) F x :=
  rfl

/-- Complex conjugation of `dualThetaLift` moves inside the `μY`-integral
(`\label{thm:us-tkl-petersson-adjointness}`). -/
theorem star_dualThetaLift {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (F : Y → ℂ) (x : X) :
    starRingEnd ℂ (dualThetaLift μY θ F x) = ∫ y, θ (x, y) * starRingEnd ℂ (F y) ∂μY := by
  unfold dualThetaLift
  rw [← integral_conj]
  congr 1
  ext y
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- **Petersson Adjointness of Unitary Theta and Dual Theta Lifts**: on $s$-finite measure spaces
`(X, μX)` and `(Y, μY)`, whenever `p ↦ θ p * f p.1 * conj (F p.2)` is integrable on `μX.prod μY`,
one has `⟨Θ_θ(f), F⟩_{μY} = ⟨f, Θ*_θ(F)⟩_{μX}` (`\label{thm:us-tkl-petersson-adjointness}`). -/
theorem peterssonPairing_thetaLift_eq_dual
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ : X × Y → ℂ) (f : X → ℂ) (F : Y → ℂ)
    (hint : Integrable (fun p : X × Y ↦ θ p * f p.1 * starRingEnd ℂ (F p.2)) (μX.prod μY)) :
    peterssonPairing μY (thetaLift μX θ f) F = peterssonPairing μX f (dualThetaLift μY θ F) := by
  unfold peterssonPairing thetaLift
  have hlhs : (∫ y, (∫ x, θ (x, y) * f x ∂μX) * starRingEnd ℂ (F y) ∂μY) =
      ∫ y, ∫ x, θ (x, y) * f x * starRingEnd ℂ (F y) ∂μX ∂μY := by
    congr 1
    ext y
    rw [← integral_mul_const]
  rw [hlhs, ← integral_prod_symm _ hint, integral_prod _ hint]
  congr 1
  ext x
  rw [star_dualThetaLift, ← integral_const_mul]
  congr 1
  ext y
  ring

/-- Composite Rallis adjointness identity: pairing two theta lifts `Θ_{θ₁}(f₁)` and `Θ_{θ₂}(f₂)` in
`L^2(Y, μY)` equals pairing `f₁` against `Θ*_{θ₁}(Θ_{θ₂}(f₂))` in `L^2(X, μX)`
(`\label{thm:us-tkl-petersson-adjointness}`). -/
theorem peterssonPairing_thetaLift_thetaLift_eq_dual
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ)
    (hint : Integrable
      (fun p : X × Y ↦ θ₁ p * f₁ p.1 * starRingEnd ℂ (thetaLift μX θ₂ f₂ p.2)) (μX.prod μY)) :
    peterssonPairing μY (thetaLift μX θ₁ f₁) (thetaLift μX θ₂ f₂) =
      peterssonPairing μX f₁ (dualThetaLift μY θ₁ (thetaLift μX θ₂ f₂)) :=
  peterssonPairing_thetaLift_eq_dual μX μY θ₁ f₁ (thetaLift μX θ₂ f₂) hint

/-! ### 3. Hecke / Unitary Bi-Equivariance and Doubled Theta Kernel Factorization -/

/-- A kernel `θ : X × Y → ℂ` is bi-equivariant under `(actX, actY)` if simultaneous action by any
`h : H` leaves `θ` invariant: `θ (actX h x, actY h y) = θ (x, y)`
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
def IsBiEquivariantKernel {H X Y : Type*}
    (actX : H → X → X) (actY : H → Y → Y) (θ : X × Y → ℂ) : Prop :=
  ∀ (h : H) (x : X) (y : Y), θ (actX h x, actY h y) = θ (x, y)

/-- Definitional characterization of `IsBiEquivariantKernel`
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem isBiEquivariantKernel_iff {H X Y : Type*}
    (actX : H → X → X) (actY : H → Y → Y) (θ : X × Y → ℂ) :
    IsBiEquivariantKernel actX actY θ ↔
      ∀ (h : H) (x : X) (y : Y), θ (actX h x, actY h y) = θ (x, y) :=
  Iff.rfl

/-- Unconditional producer: every constant kernel is bi-equivariant for arbitrary actions
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem isBiEquivariantKernel_const {H X Y : Type*}
    (actX : H → X → X) (actY : H → Y → Y) (c : ℂ) :
    IsBiEquivariantKernel actX actY (fun _ ↦ c) := by
  intro _ _ _
  rfl

/-- Unconditional producer: the zero kernel is bi-equivariant for arbitrary actions
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem isBiEquivariantKernel_zero {H X Y : Type*} (actX : H → X → X) (actY : H → Y → Y) :
    IsBiEquivariantKernel actX actY 0 := by
  intro _ _ _
  rfl

/-- Unconditional producer: any difference-profile kernel `(x, y) ↦ φ (x - y)` on an additive
commutative group is bi-equivariant under simultaneous translation `(x + t, y + t)`
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem isBiEquivariantKernel_addCommGroup_sub {G : Type*} [AddCommGroup G] (φ : G → ℂ) :
    IsBiEquivariantKernel (fun t x : G ↦ x + t) (fun t y : G ↦ y + t)
      (fun p : G × G ↦ φ (p.1 - p.2)) := by
  intro t x y
  dsimp only
  rw [add_sub_add_right_eq_sub]

/-- Closure of `IsBiEquivariantKernel` under pointwise addition
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem IsBiEquivariantKernel.add {H X Y : Type*}
    {actX : H → X → X} {actY : H → Y → Y} {θ₁ θ₂ : X × Y → ℂ}
    (h₁ : IsBiEquivariantKernel actX actY θ₁) (h₂ : IsBiEquivariantKernel actX actY θ₂) :
    IsBiEquivariantKernel actX actY (θ₁ + θ₂) := by
  intro h x y
  simp [Pi.add_apply, h₁ h x y, h₂ h x y]

/-- Closure of `IsBiEquivariantKernel` under complex scalar multiplication
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem IsBiEquivariantKernel.smul {H X Y : Type*}
    {actX : H → X → X} {actY : H → Y → Y} {θ : X × Y → ℂ}
    (hθ : IsBiEquivariantKernel actX actY θ) (c : ℂ) :
    IsBiEquivariantKernel actX actY (c • θ) := by
  intro h x y
  simp [Pi.smul_apply, hθ h x y]

/-- Closure of `IsBiEquivariantKernel` under pointwise complex conjugation
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem IsBiEquivariantKernel.conj {H X Y : Type*}
    {actX : H → X → X} {actY : H → Y → Y} {θ : X × Y → ℂ}
    (hθ : IsBiEquivariantKernel actX actY θ) :
    IsBiEquivariantKernel actX actY (fun p ↦ starRingEnd ℂ (θ p)) := by
  intro h x y
  dsimp only
  rw [hθ h x y]

/-- Closure of `IsBiEquivariantKernel` under pointwise multiplication
(`\label{def:us-tkl-bi-equivariant-kernel}`). -/
theorem IsBiEquivariantKernel.mul {H X Y : Type*}
    {actX : H → X → X} {actY : H → Y → Y} {θ₁ θ₂ : X × Y → ℂ}
    (h₁ : IsBiEquivariantKernel actX actY θ₁) (h₂ : IsBiEquivariantKernel actX actY θ₂) :
    IsBiEquivariantKernel actX actY (θ₁ * θ₂) := by
  intro h x y
  simp [Pi.mul_apply, h₁ h x y, h₂ h x y]

/-- **Hecke / Translation Intertwining of the Theta Lift**: for any group `H` acting measurably on
`(X, μX)` via `actX` and acting on `Y` via `actY`, if `actX h` preserves `μX` and `θ` is
bi-equivariant, then `Θ_θ(x ↦ f (actX h⁻¹ x)) (actY h y) = Θ_θ(f)(y)`
(`\label{prop:us-tkl-theta-intertwining}`). -/
theorem thetaLift_intertwines_equivariant {H X Y : Type*} [Group H] [MeasurableSpace X]
    (μX : Measure X) (actX : H → X → X) (actY : H → Y → Y)
    (hone : ∀ x, actX 1 x = x)
    (hmul : ∀ g₁ g₂ x, actX (g₁ * g₂) x = actX g₁ (actX g₂ x))
    (hmeas : ∀ g, Measurable (actX g))
    {θ : X × Y → ℂ} (heq : IsBiEquivariantKernel actX actY θ)
    {h : H} (hmp : MeasurePreserving (actX h) μX μX) (f : X → ℂ) (y : Y) :
    thetaLift μX θ (fun x ↦ f (actX h⁻¹ x)) (actY h y) = thetaLift μX θ f y := by
  let e : X ≃ᵐ X :=
    { toFun := actX h
      invFun := actX h⁻¹
      left_inv := fun x ↦ by rw [← hmul, inv_mul_cancel, hone]
      right_inv := fun x ↦ by rw [← hmul, mul_inv_cancel, hone]
      measurable_toFun := hmeas h
      measurable_invFun := hmeas h⁻¹ }
  have hmp_e : MeasurePreserving e μX μX := hmp
  unfold thetaLift
  rw [← hmp_e.integral_comp' (fun x ↦ θ (x, actY h y) * f (actX h⁻¹ x))]
  congr 1
  ext x
  change θ (actX h x, actY h y) * f (actX h⁻¹ (actX h x)) = θ (x, y) * f x
  rw [heq h x y, ← hmul, inv_mul_cancel, hone]

/-- Specialization of `thetaLift_intertwines_equivariant` to a typeclass `MulAction H X` with
measurable scalar multiplication (`\label{prop:us-tkl-theta-intertwining}`). -/
theorem thetaLift_intertwines_smul
    {H X Y : Type*} [Group H] [MeasurableSpace X] [MulAction H X] [MeasurableConstSMul H X]
    (μX : Measure X) (actY : H → Y → Y) {θ : X × Y → ℂ}
    (heq : IsBiEquivariantKernel (· • ·) actY θ)
    {h : H} (hmp : MeasurePreserving (h • · : X → X) μX μX) (f : X → ℂ) (y : Y) :
    thetaLift μX θ (fun x ↦ f (h⁻¹ • x)) (actY h y) = thetaLift μX θ f y :=
  thetaLift_intertwines_equivariant μX (· • ·) actY (one_smul H) mul_smul
    (fun g ↦ measurable_const_smul g) heq hmp f y

/-- Dual Hecke / translation intertwining for `dualThetaLift`: if `actY h` preserves `μY` and `θ`
is `(actX, actY)`-bi-equivariant, then `Θ*_θ(y ↦ F (actY h⁻¹ y)) (actX h x) = Θ*_θ(F)(x)`
(`\label{prop:us-tkl-theta-intertwining}`). -/
theorem dualThetaLift_intertwines_equivariant {H X Y : Type*} [Group H] [MeasurableSpace Y]
    (μY : Measure Y) (actX : H → X → X) (actY : H → Y → Y)
    (hone : ∀ y, actY 1 y = y)
    (hmul : ∀ g₁ g₂ y, actY (g₁ * g₂) y = actY g₁ (actY g₂ y))
    (hmeas : ∀ g, Measurable (actY g))
    {θ : X × Y → ℂ} (heq : IsBiEquivariantKernel actX actY θ)
    {h : H} (hmp : MeasurePreserving (actY h) μY μY) (F : Y → ℂ) (x : X) :
    dualThetaLift μY θ (fun y ↦ F (actY h⁻¹ y)) (actX h x) = dualThetaLift μY θ F x := by
  have heq_swap : IsBiEquivariantKernel actY actX
      (fun q : Y × X ↦ starRingEnd ℂ (θ (q.2, q.1))) := by
    intro g y₀ x₀
    dsimp only
    rw [heq g x₀ y₀]
  exact thetaLift_intertwines_equivariant μY actY actX hone hmul hmeas heq_swap hmp F x

/-- The **Doubled Theta Kernel** `Θ^□_{θ₁, θ₂} ((x₁, x₂), y) = θ₁(x₁, y) * conj(θ₂(x₂, y))` on
`(X × X) × Y`, representing a split Schwartz–Bruhat tensor `ϕ₁ ⊗ conj(ϕ₂)` on `(V ⊕ (-V)) ⊗ W`
restricted to `U(V) × U(V)` (`\label{def:us-tkl-doubled-theta-kernel}`). -/
def doubledThetaKernel {X Y : Type*} (θ₁ θ₂ : X × Y → ℂ) (p : (X × X) × Y) : ℂ :=
  θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2))

/-- Definitional unfolding of `doubledThetaKernel` (`\label{def:us-tkl-doubled-theta-kernel}`). -/
theorem doubledThetaKernel_apply {X Y : Type*} (θ₁ θ₂ : X × Y → ℂ) (x₁ x₂ : X) (y : Y) :
    doubledThetaKernel θ₁ θ₂ ((x₁, x₂), y) = θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y)) :=
  rfl

/-- Left zero law for `doubledThetaKernel` (`\label{lem:us-tkl-doubled-kernel-props}`). -/
@[scoped simp]
theorem doubledThetaKernel_zero_left {X Y : Type*} (θ : X × Y → ℂ) :
    doubledThetaKernel 0 θ = 0 := by
  ext p
  simp [doubledThetaKernel]

/-- Right zero law for `doubledThetaKernel` (`\label{lem:us-tkl-doubled-kernel-props}`). -/
@[scoped simp]
theorem doubledThetaKernel_zero_right {X Y : Type*} (θ : X × Y → ℂ) :
    doubledThetaKernel θ 0 = 0 := by
  ext p
  simp [doubledThetaKernel]

/-- Left additivity of `doubledThetaKernel` (`\label{lem:us-tkl-doubled-kernel-props}`). -/
theorem doubledThetaKernel_add_left {X Y : Type*} (θ₁ θ₂ ψ : X × Y → ℂ) :
    doubledThetaKernel (θ₁ + θ₂) ψ = doubledThetaKernel θ₁ ψ + doubledThetaKernel θ₂ ψ := by
  ext p
  simp [doubledThetaKernel, Pi.add_apply, add_mul]

/-- Right additivity of `doubledThetaKernel` (`\label{lem:us-tkl-doubled-kernel-props}`). -/
theorem doubledThetaKernel_add_right {X Y : Type*} (θ ψ₁ ψ₂ : X × Y → ℂ) :
    doubledThetaKernel θ (ψ₁ + ψ₂) = doubledThetaKernel θ ψ₁ + doubledThetaKernel θ ψ₂ := by
  ext p
  simp [doubledThetaKernel, Pi.add_apply, map_add, mul_add]

/-- Complex scalar linearity in the first kernel argument of `doubledThetaKernel`
(`\label{lem:us-tkl-doubled-kernel-props}`). -/
@[scoped simp]
theorem doubledThetaKernel_smul_left {X Y : Type*} (c : ℂ) (θ₁ θ₂ : X × Y → ℂ) :
    doubledThetaKernel (c • θ₁) θ₂ = c • doubledThetaKernel θ₁ θ₂ := by
  ext p
  simp [doubledThetaKernel, Pi.smul_apply, mul_assoc]

/-- Conjugate-linear scalar law in the second kernel argument of `doubledThetaKernel`
(`\label{lem:us-tkl-doubled-kernel-props}`). -/
@[scoped simp]
theorem doubledThetaKernel_smul_right {X Y : Type*} (c : ℂ) (θ₁ θ₂ : X × Y → ℂ) :
    doubledThetaKernel θ₁ (c • θ₂) = starRingEnd ℂ c • doubledThetaKernel θ₁ θ₂ := by
  ext p
  simp only [doubledThetaKernel, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- Conjugate-swap symmetry of `doubledThetaKernel`: swapping `(θ₁, θ₂)` and `(x₁, x₂)` conjugates
the doubled kernel value (`\label{lem:us-tkl-doubled-kernel-props}`). -/
theorem doubledThetaKernel_swap_eq_star {X Y : Type*} (θ₁ θ₂ : X × Y → ℂ) (x₁ x₂ : X) (y : Y) :
    doubledThetaKernel θ₂ θ₁ ((x₂, x₁), y) =
      starRingEnd ℂ (doubledThetaKernel θ₁ θ₂ ((x₁, x₂), y)) := by
  simp only [doubledThetaKernel, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Diagonal evaluation of `doubledThetaKernel`: `Θ^□_{θ, θ}((x, x), y) = (‖θ(x, y)‖ ^ 2 : ℂ)`
(`\label{lem:us-tkl-doubled-kernel-props}`). -/
theorem doubledThetaKernel_diag {X Y : Type*} (θ : X × Y → ℂ) (x : X) (y : Y) :
    doubledThetaKernel θ θ ((x, x), y) = ((‖θ (x, y)‖ ^ 2 : ℝ) : ℂ) := by
  unfold doubledThetaKernel
  exact mul_conj_eq_ofReal_norm_sq (θ (x, y))

/-- Vanishing imaginary part of `doubledThetaKernel` along the diagonal `x₁ = x₂`
(`\label{lem:us-tkl-doubled-kernel-props}`). -/
@[scoped simp]
theorem doubledThetaKernel_diag_im_eq_zero {X Y : Type*} (θ : X × Y → ℂ) (x : X) (y : Y) :
    (doubledThetaKernel θ θ ((x, x), y)).im = 0 := by
  rw [doubledThetaKernel_diag, Complex.ofReal_im]

/-- Exact real part of `doubledThetaKernel` along the diagonal `x₁ = x₂`
(`\label{lem:us-tkl-doubled-kernel-props}`). -/
theorem doubledThetaKernel_diag_re_eq_norm_sq {X Y : Type*} (θ : X × Y → ℂ) (x : X) (y : Y) :
    (doubledThetaKernel θ θ ((x, x), y)).re = ‖θ (x, y)‖ ^ 2 := by
  rw [doubledThetaKernel_diag, Complex.ofReal_re]

/-- Nonnegativity of the real part of `doubledThetaKernel` along the diagonal `x₁ = x₂`
(`\label{lem:us-tkl-doubled-kernel-props}`). -/
theorem doubledThetaKernel_diag_re_nonneg {X Y : Type*} (θ : X × Y → ℂ) (x : X) (y : Y) :
    0 ≤ (doubledThetaKernel θ θ ((x, x), y)).re := by
  rw [doubledThetaKernel_diag_re_eq_norm_sq]
  exact sq_nonneg ‖θ (x, y)‖

/-- Bi-equivariance of `θ₁` and `θ₂` implies bi-equivariance of `doubledThetaKernel θ₁ θ₂` under
the diagonal action `h ↦ (actX h x₁, actX h x₂)` on `X × X`
(`\label{def:us-tkl-doubled-theta-kernel}`). -/
theorem IsBiEquivariantKernel.doubledThetaKernel {H X Y : Type*}
    {actX : H → X → X} {actY : H → Y → Y} {θ₁ θ₂ : X × Y → ℂ}
    (h₁ : IsBiEquivariantKernel actX actY θ₁) (h₂ : IsBiEquivariantKernel actX actY θ₂) :
    IsBiEquivariantKernel (fun h p ↦ (actX h p.1, actX h p.2)) actY (doubledThetaKernel θ₁ θ₂) := by
  intro h p y
  simp only [ThetaKernelLift.doubledThetaKernel]
  rw [h₁ h p.1 y, h₂ h p.2 y]

/-- Product $L^1(\mu_X \otimes \mu_X)$ integrability of the doubled theta integrand from factorwise
$L^1(\mu_X)$ integrability (`\label{thm:us-tkl-doubled-factorization}`). -/
theorem integrable_doubledThetaKernel_prod {X Y : Type*} [MeasurableSpace X] (μX : Measure X)
    {θ₁ θ₂ : X × Y → ℂ} {f₁ f₂ : X → ℂ} (y : Y)
    (hf₁ : Integrable (fun x ↦ θ₁ (x, y) * f₁ x) μX)
    (hf₂ : Integrable (fun x ↦ θ₂ (x, y) * f₂ x) μX) :
    Integrable
      (fun x : X × X ↦ doubledThetaKernel θ₁ θ₂ (x, y) * (f₁ x.1 * starRingEnd ℂ (f₂ x.2)))
      (μX.prod μX) := by
  have hfun :
      (fun x : X × X ↦ doubledThetaKernel θ₁ θ₂ (x, y) * (f₁ x.1 * starRingEnd ℂ (f₂ x.2))) =
        fun x : X × X ↦ (θ₁ (x.1, y) * f₁ x.1) * starRingEnd ℂ (θ₂ (x.2, y) * f₂ x.2) := by
    ext x
    simp only [doubledThetaKernel, map_mul]
    ring
  have hf₂_conj : Integrable (fun x ↦ starRingEnd ℂ (θ₂ (x, y) * f₂ x)) μX := by
    refine hf₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf₂.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x ↦ le_of_eq RingHomIsometric.norm_map
  rw [hfun]
  exact hf₁.mul_prod hf₂_conj

/-- **Doubled Theta Lift Pure-Tensor Factorization**: on `(X × X, μX.prod μX)` with `[SFinite μX]`,
the theta lift of a pure tensor `x ↦ f₁ x.1 * conj (f₂ x.2)` against `doubledThetaKernel θ₁ θ₂`
factors as `Θ_{θ₁}(f₁)(y) * conj (Θ_{θ₂}(f₂)(y))` (`\label{thm:us-tkl-doubled-factorization}`). -/
theorem thetaLift_doubledThetaKernel_prod {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ) (y : Y) :
    thetaLift (μX.prod μX) (doubledThetaKernel θ₁ θ₂)
      (fun x : X × X ↦ f₁ x.1 * starRingEnd ℂ (f₂ x.2)) y =
      thetaLift μX θ₁ f₁ y * starRingEnd ℂ (thetaLift μX θ₂ f₂ y) := by
  unfold thetaLift
  have hfun :
      (fun x : X × X ↦ doubledThetaKernel θ₁ θ₂ (x, y) * (f₁ x.1 * starRingEnd ℂ (f₂ x.2))) =
        fun x : X × X ↦ (θ₁ (x.1, y) * f₁ x.1) * starRingEnd ℂ (θ₂ (x.2, y) * f₂ x.2) := by
    ext x
    simp only [doubledThetaKernel, map_mul]
    ring
  have hprod := integral_prod_mul (μ := μX) (ν := μX)
    (fun x ↦ θ₁ (x, y) * f₁ x) (fun x ↦ starRingEnd ℂ (θ₂ (x, y) * f₂ x))
  rw [hfun, hprod, integral_conj]

/-- **Diagonal Norm-Square Identity for the Doubled Theta Lift**: for `θ₁ = θ₂ = θ` and
`f₁ = f₂ = f`, the doubled theta lift evaluates to `(‖Θ_θ(f)(y)‖ ^ 2 : ℂ)`
(`\label{cor:us-tkl-doubled-diagonal-norm}`). -/
theorem thetaLift_doubledThetaKernel_self {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] (θ : X × Y → ℂ) (f : X → ℂ) (y : Y) :
    thetaLift (μX.prod μX) (doubledThetaKernel θ θ)
      (fun x : X × X ↦ f x.1 * starRingEnd ℂ (f x.2)) y =
      ((‖thetaLift μX θ f y‖ ^ 2 : ℝ) : ℂ) := by
  rw [thetaLift_doubledThetaKernel_prod]
  exact mul_conj_eq_ofReal_norm_sq (thetaLift μX θ f y)

/-- Nonnegativity of the real part of the diagonal doubled theta lift
(`\label{cor:us-tkl-doubled-diagonal-norm}`). -/
theorem thetaLift_doubledThetaKernel_self_re_nonneg {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] (θ : X × Y → ℂ) (f : X → ℂ) (y : Y) :
    0 ≤ (thetaLift (μX.prod μX) (doubledThetaKernel θ θ)
      (fun x : X × X ↦ f x.1 * starRingEnd ℂ (f x.2)) y).re := by
  rw [thetaLift_doubledThetaKernel_self, Complex.ofReal_re]
  exact sq_nonneg ‖thetaLift μX θ f y‖

/-- **Rallis Doubling Inner Product Integral Identity**: integrating the doubled theta lift of
`f₁ ⊗ conj(f₂)` over `(Y, μY)` yields the Petersson pairing `⟨Θ_{θ₁}(f₁), Θ_{θ₂}(f₂)⟩_{μY}`
(`\label{cor:us-tkl-doubled-diagonal-norm}`). -/
theorem integral_thetaLift_doubledThetaKernel_eq_peterssonPairing
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ) :
    (∫ y, thetaLift (μX.prod μX) (doubledThetaKernel θ₁ θ₂)
      (fun x : X × X ↦ f₁ x.1 * starRingEnd ℂ (f₂ x.2)) y ∂μY) =
      peterssonPairing μY (thetaLift μX θ₁ f₁) (thetaLift μX θ₂ f₂) := by
  unfold peterssonPairing
  congr 1
  ext y
  exact thetaLift_doubledThetaKernel_prod μX θ₁ θ₂ f₁ f₂ y

/-! ### 4. Continuous Rank-One Fourier Witness and Mode-Selection Sharpness -/

/-- Lebesgue probability measure restricted to `[0, 1] ⊆ ℝ`, modeling the Haar quotient measure on
`[U(1)] ≃ ℝ/ℤ` (`\label{def:us-tkl-fourier-theta-kernel}`). -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  Measure.restrict volume (Set.Icc (0 : ℝ) 1)

/-- `unitIntervalMeasure` assigns total mass `1` to `ℝ`
(`\label{def:us-tkl-fourier-theta-kernel}`). -/
theorem unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  unfold unitIntervalMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- `unitIntervalMeasure` is a finite measure (and hence `SFinite`). -/
theorem isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure_univ]
  exact ENNReal.one_lt_top

/-- The `n`-th complex Fourier character mode `e_n(x) = exp(2π i n x)` on `ℝ`
(`\label{def:us-tkl-fourier-theta-kernel}`). -/
noncomputable def fourierMode (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))

/-- The rank-one unitary character theta kernel `θ_n(x, y) = exp(2π i n (x - y))` on `ℝ × ℝ`
(`\label{def:us-tkl-fourier-theta-kernel}`). -/
noncomputable def fourierThetaKernel (n : ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))

/-- Evaluation of `fourierMode` at `n = 0` (`\label{def:us-tkl-fourier-theta-kernel}`). -/
@[scoped simp]
theorem fourierMode_zero (x : ℝ) : fourierMode 0 x = 1 := by
  simp [fourierMode]

/-- Evaluation of `fourierMode` at `x = 0` (`\label{def:us-tkl-fourier-theta-kernel}`). -/
@[scoped simp]
theorem fourierMode_eval_zero (n : ℤ) : fourierMode n 0 = 1 := by
  simp [fourierMode]

/-- Every Fourier mode `fourierMode n` is nonzero as a function `ℝ → ℂ`
(`\label{prop:us-tkl-orthogonal-mode-vanishing}`). -/
theorem fourierMode_ne_zero (n : ℤ) : fourierMode n ≠ 0 := by
  intro hzero
  have h0 : fourierMode n 0 = 0 := congrFun hzero 0
  rw [fourierMode_eval_zero] at h0
  exact one_ne_zero h0

/-- Helper computing the zero real part of `2 * π * I * a * b` for real scalars. -/
private lemma re_two_pi_I_mul (a b : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)).re = 0 := by
  have hrew : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
      ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrew, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

/-- Pointwise unit norm `‖e_n(x)‖ = 1` of every Fourier character mode
(`\label{prop:us-tkl-fourier-witness}`). -/
@[scoped simp]
theorem norm_fourierMode (n : ℤ) (x : ℝ) : ‖fourierMode n x‖ = 1 := by
  unfold fourierMode
  rw [Complex.norm_exp]
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_intCast n).symm
  rw [hcast, re_two_pi_I_mul (n : ℝ) x, Real.exp_zero]

/-- Pointwise unit norm `‖θ_n(x, y)‖ = 1` of the rank-one Fourier theta kernel
(`\label{prop:us-tkl-fourier-witness}`). -/
@[scoped simp]
theorem norm_fourierThetaKernel (n : ℤ) (p : ℝ × ℝ) : ‖fourierThetaKernel n p‖ = 1 := by
  unfold fourierThetaKernel
  rw [Complex.norm_exp]
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_intCast n).symm
  rw [hcast, re_two_pi_I_mul (n : ℝ) (p.1 - p.2), Real.exp_zero]

/-- Pointwise nonvanishing `θ_n(p) ≠ 0` everywhere on `ℝ × ℝ`
(`\label{prop:us-tkl-orthogonal-mode-vanishing}`). -/
theorem fourierThetaKernel_ne_zero_at (n : ℤ) (p : ℝ × ℝ) : fourierThetaKernel n p ≠ 0 := by
  intro hp
  have hnorm := norm_fourierThetaKernel n p
  rw [hp, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Global nonvanishing `fourierThetaKernel n ≠ 0`
(`\label{prop:us-tkl-orthogonal-mode-vanishing}`). -/
theorem fourierThetaKernel_ne_zero (n : ℤ) : fourierThetaKernel n ≠ 0 := by
  intro hzero
  exact fourierThetaKernel_ne_zero_at n (0, 0) (congrFun hzero (0, 0))

/-- Complex conjugate of `fourierMode n x` equals `fourierMode (-n) x`
(`\label{def:us-tkl-fourier-theta-kernel}`). -/
theorem conj_fourierMode (n : ℤ) (x : ℝ) :
    starRingEnd ℂ (fourierMode n x) = fourierMode (-n) x := by
  unfold fourierMode
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

/-- Frequency-addition law `e_m(x) * e_n(x) = e_{m + n}(x)`
(`\label{def:us-tkl-fourier-theta-kernel}`). -/
theorem fourierMode_mul (m n : ℤ) (x : ℝ) :
    fourierMode m x * fourierMode n x = fourierMode (m + n) x := by
  unfold fourierMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Factorization `θ_n(x, y) = e_n(x) * conj(e_n(y)) = e_n(x) * e_{-n}(y)`
(`\label{def:us-tkl-fourier-theta-kernel}`). -/
theorem fourierThetaKernel_eq_mul_conj (n : ℤ) (x y : ℝ) :
    fourierThetaKernel n (x, y) = fourierMode n x * starRingEnd ℂ (fourierMode n y) := by
  rw [conj_fourierMode]
  unfold fourierThetaKernel fourierMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Doubling identity for `fourierThetaKernel`: on the diagonal `x₁ = x₂`, the doubled kernel is
identically `1` (`\label{lem:us-tkl-doubled-kernel-props}`). -/
theorem doubledThetaKernel_fourierThetaKernel_diag (n : ℤ) (x y : ℝ) :
    doubledThetaKernel (fourierThetaKernel n) (fourierThetaKernel n) ((x, x), y) = 1 := by
  rw [doubledThetaKernel_diag, norm_fourierThetaKernel, one_pow, Complex.ofReal_one]

/-- Unconditional producer: `fourierThetaKernel n` is bi-equivariant under simultaneous additive
translation `(x, y) ↦ (x + t, y + t)` (`\label{prop:us-tkl-fourier-witness}`). -/
theorem isBiEquivariantKernel_fourierThetaKernel (n : ℤ) :
    IsBiEquivariantKernel (fun t x : ℝ ↦ x + t) (fun t y : ℝ ↦ y + t) (fourierThetaKernel n) := by
  intro t x y
  unfold fourierThetaKernel
  dsimp only
  rw [add_sub_add_right_eq_sub]

/-- Continuity of `fourierMode n` (`\label{def:us-tkl-fourier-theta-kernel}`). -/
theorem continuous_fourierMode (n : ℤ) : Continuous (fourierMode n) := by
  unfold fourierMode
  fun_prop

/-- Continuity of `fourierThetaKernel n` (`\label{def:us-tkl-fourier-theta-kernel}`). -/
theorem continuous_fourierThetaKernel (n : ℤ) : Continuous (fourierThetaKernel n) := by
  unfold fourierThetaKernel
  fun_prop

/-- Exact integral of `fourierMode 0` over `unitIntervalMeasure` equals `1`. -/
private lemma integral_fourierMode_zero : ∫ x, fourierMode 0 x ∂unitIntervalMeasure = 1 := by
  unfold unitIntervalMeasure
  simp [fourierMode_zero, Real.volume_real_Icc_of_le zero_le_one]

/-- Exact vanishing of `∫ x, fourierMode k x ∂unitIntervalMeasure` for every nonzero `k : ℤ`. -/
private lemma integral_fourierMode_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x, fourierMode k x ∂unitIntervalMeasure = 0 := by
  unfold unitIntervalMeasure
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact mul_ne_zero h2pi (Int.cast_ne_zero.mpr hk)
  let F : ℝ → ℂ := fun x ↦ c⁻¹ * Complex.exp (c * (x : ℂ))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (fourierMode k x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp).const_mul c
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x :=
      (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hlin
    have hF : HasDerivAt F (c⁻¹ * (Complex.exp (c * (x : ℂ)) * c)) x := hexp.const_mul c⁻¹
    have hval : c⁻¹ * (Complex.exp (c * (x : ℂ)) * c) = fourierMode k x := by
      unfold fourierMode
      calc
        c⁻¹ * (Complex.exp (c * (x : ℂ)) * c) = (c⁻¹ * c) * Complex.exp (c * (x : ℂ)) := by ring
        _ = 1 * Complex.exp (c * (x : ℂ)) := by rw [inv_mul_cancel₀ hc]
        _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by rw [one_mul]
    rwa [hval] at hF
  have hint : IntervalIntegrable (fourierMode k) volume 0 1 :=
    (continuous_fourierMode k).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hc_exp : Complex.exp c = 1 := by
    have harg : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I k
  simp [F, hc_exp]

/-- Unit normalization `⟨e_n, e_n⟩_{μ_{[0,1]}} = 1` of Fourier modes in the Petersson pairing
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem peterssonPairing_fourierMode_self (n : ℤ) :
    peterssonPairing unitIntervalMeasure (fourierMode n) (fourierMode n) = 1 := by
  unfold peterssonPairing
  have hfun : (fun x ↦ fourierMode n x * starRingEnd ℂ (fourierMode n x)) = fourierMode 0 := by
    ext x
    rw [conj_fourierMode, fourierMode_mul, add_neg_cancel]
  rw [hfun]
  exact integral_fourierMode_zero

/-- Unconditional producer: distinct Fourier modes `e_m` and `e_n` (`m ≠ n`) are Petersson
orthogonal on `[0, 1]` (`\label{prop:us-tkl-fourier-witness}`). -/
theorem isOrthogonalPetersson_fourierMode_of_ne {m n : ℤ} (hmn : m ≠ n) :
    IsOrthogonalPetersson unitIntervalMeasure (fourierMode m) (fourierMode n) := by
  rw [IsOrthogonalPetersson, peterssonPairing]
  have hfun : (fun x ↦ fourierMode m x * starRingEnd ℂ (fourierMode n x)) =
      fourierMode (m - n) := by
    ext x
    rw [conj_fourierMode, fourierMode_mul, sub_eq_add_neg]
  rw [hfun]
  exact integral_fourierMode_of_ne_zero (sub_ne_zero.mpr hmn)

/-- Exact theta lift evaluation on the contragredient mode: `Θ_{θ_n}(e_{-n}) = e_{-n}`
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem thetaLift_fourierThetaKernel_neg_eq (n : ℤ) :
    thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode (-n)) =
      fourierMode (-n) := by
  ext y
  unfold thetaLift
  have hfun : (fun x ↦ fourierThetaKernel n (x, y) * fourierMode (-n) x) =
      fun x ↦ fourierMode (-n) y * fourierMode 0 x := by
    ext x
    rw [fourierThetaKernel_eq_mul_conj, conj_fourierMode]
    calc
      fourierMode n x * fourierMode (-n) y * fourierMode (-n) x =
          fourierMode (-n) y * (fourierMode n x * fourierMode (-n) x) := by ring
      _ = fourierMode (-n) y * fourierMode 0 x := by rw [fourierMode_mul, add_neg_cancel]
  rw [hfun, integral_const_mul, integral_fourierMode_zero, mul_one]

/-- Nonvanishing witness: `Θ_{θ_n}(e_{-n}) ≠ 0` (`\label{prop:us-tkl-fourier-witness}`). -/
theorem thetaLift_fourierThetaKernel_neg_ne_zero (n : ℤ) :
    thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode (-n)) ≠ 0 := by
  rw [thetaLift_fourierThetaKernel_neg_eq]
  exact fourierMode_ne_zero (-n)

/-- Exact Petersson norm `Re ⟨Θ_{θ_n}(e_{-n}), Θ_{θ_n}(e_{-n})⟩ = 1`
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem peterssonPairing_thetaLift_fourierMode_re_eq_one (n : ℤ) :
    (peterssonPairing unitIntervalMeasure
      (thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode (-n)))
      (thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode (-n)))).re = 1 := by
  rw [thetaLift_fourierThetaKernel_neg_eq, peterssonPairing_fourierMode_self, Complex.one_re]

/-- Strict Petersson positivity witness: `0 < Re ⟨Θ_{θ_n}(e_{-n}), Θ_{θ_n}(e_{-n})⟩` on the
continuous unit-interval quotient (`\label{prop:us-tkl-fourier-witness}`). -/
theorem peterssonPairing_thetaLift_fourierMode_pos (n : ℤ) :
    0 < (peterssonPairing unitIntervalMeasure
      (thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode (-n)))
      (thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode (-n)))).re := by
  rw [peterssonPairing_thetaLift_fourierMode_re_eq_one]
  exact zero_lt_one

/-- Dual theta lift evaluation on the matching contragredient mode: `Θ*_{θ_n}(e_{-n}) = e_{-n}`
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem dualThetaLift_fourierThetaKernel_neg_eq (n : ℤ) :
    dualThetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode (-n)) =
      fourierMode (-n) := by
  ext x
  unfold dualThetaLift
  have hfun : (fun y ↦ starRingEnd ℂ (fourierThetaKernel n (x, y)) * fourierMode (-n) y) =
      fun y ↦ fourierMode (-n) x * fourierMode 0 y := by
    ext y
    rw [fourierThetaKernel_eq_mul_conj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      conj_fourierMode]
    calc
      fourierMode (-n) x * fourierMode n y * fourierMode (-n) y =
          fourierMode (-n) x * (fourierMode n y * fourierMode (-n) y) := by ring
      _ = fourierMode (-n) x * fourierMode 0 y := by rw [fourierMode_mul, add_neg_cancel]
  rw [hfun, integral_const_mul, integral_fourierMode_zero, mul_one]

/-- Concrete verification of Petersson adjointness `⟨Θ_{θ_n}(e_m), e_k⟩ = ⟨e_m, Θ*_{θ_n}(e_k)⟩`
on `(ℝ, unitIntervalMeasure)` for all modes `n, m, k ∈ ℤ`
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem peterssonPairing_thetaLift_fourierMode_eq_dual (n m k : ℤ) :
    peterssonPairing unitIntervalMeasure
      (thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode m)) (fourierMode k) =
      peterssonPairing unitIntervalMeasure (fourierMode m)
        (dualThetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode k)) := by
  let _ : IsFiniteMeasure unitIntervalMeasure := isFiniteMeasure_unitIntervalMeasure
  apply peterssonPairing_thetaLift_eq_dual
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      fourierThetaKernel n p * fourierMode m p.1 * starRingEnd ℂ (fourierMode k p.2)) := by
    have hc1 : Continuous (fourierThetaKernel n) := continuous_fourierThetaKernel n
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ fourierMode m p.1) :=
      (continuous_fourierMode m).comp continuous_fst
    have hc3 : Continuous (fun p : ℝ × ℝ ↦ starRingEnd ℂ (fourierMode k p.2)) :=
      Complex.continuous_conj.comp ((continuous_fourierMode k).comp continuous_snd)
    exact (hc1.mul hc2).mul hc3
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [norm_mul, norm_mul, norm_fourierThetaKernel, norm_fourierMode, RingHomIsometric.norm_map,
    norm_fourierMode, mul_one, mul_one]

/-- Concrete Petersson orthogonality of `fourierMode 0` and `fourierMode 1` on `[0, 1]`
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem isOrthogonalPetersson_fourierMode_zero_one :
    IsOrthogonalPetersson unitIntervalMeasure (fourierMode 0) (fourierMode 1) :=
  isOrthogonalPetersson_fourierMode_of_ne (by decide)

/-- Concrete Petersson orthogonality of `fourierMode 1` and `fourierMode 2` on `[0, 1]`
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem isOrthogonalPetersson_fourierMode_one_two :
    IsOrthogonalPetersson unitIntervalMeasure (fourierMode 1) (fourierMode 2) :=
  isOrthogonalPetersson_fourierMode_of_ne (by decide)

/-- Concrete bi-equivariance of `fourierThetaKernel 1` under diagonal real translation
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem isBiEquivariantKernel_fourierThetaKernel_one :
    IsBiEquivariantKernel (fun t x : ℝ ↦ x + t) (fun t y : ℝ ↦ y + t) (fourierThetaKernel 1) :=
  isBiEquivariantKernel_fourierThetaKernel 1

/-- Concrete bi-equivariance of `fourierThetaKernel 2` under diagonal real translation
(`\label{prop:us-tkl-fourier-witness}`). -/
theorem isBiEquivariantKernel_fourierThetaKernel_two :
    IsBiEquivariantKernel (fun t x : ℝ ↦ x + t) (fun t y : ℝ ↦ y + t) (fourierThetaKernel 2) :=
  isBiEquivariantKernel_fourierThetaKernel 2

/-- **Orthogonal-Mode Vanishing (Spectral Selection Sharpness)**: whenever `n + m ≠ 0`, even
though `fourierMode m ≠ 0` and `‖fourierThetaKernel n p‖ = 1` everywhere, the unitary theta lift
`Θ_{θ_n}(e_m)` vanishes identically (`\label{prop:us-tkl-orthogonal-mode-vanishing}`). -/
theorem thetaLift_orthogonal_mode_eq_zero {n m : ℤ} (hnm : n + m ≠ 0) :
    fourierMode m ≠ 0 ∧
      (∀ p : ℝ × ℝ, ‖fourierThetaKernel n p‖ = 1) ∧
      thetaLift unitIntervalMeasure (fourierThetaKernel n) (fourierMode m) = 0 := by
  refine ⟨fourierMode_ne_zero m, norm_fourierThetaKernel n, ?_⟩
  ext y
  rw [Pi.zero_apply]
  unfold thetaLift
  have hfun : (fun x ↦ fourierThetaKernel n (x, y) * fourierMode m x) =
      fun x ↦ fourierMode (-n) y * fourierMode (n + m) x := by
    ext x
    rw [fourierThetaKernel_eq_mul_conj, conj_fourierMode]
    calc
      fourierMode n x * fourierMode (-n) y * fourierMode m x =
          fourierMode (-n) y * (fourierMode n x * fourierMode m x) := by ring
      _ = fourierMode (-n) y * fourierMode (n + m) x := by rw [fourierMode_mul]
  rw [hfun, integral_const_mul, integral_fourierMode_of_ne_zero hnm, mul_zero]

/-- Explicit mode-1 instance of `thetaLift_orthogonal_mode_eq_zero`: `Θ_{θ_1}(e_1) = 0` while
`e_1 ≠ 0` and `‖θ_1(p)‖ = 1` (`\label{prop:us-tkl-orthogonal-mode-vanishing}`). -/
theorem thetaLift_fourierThetaKernel_one_one_eq_zero :
    thetaLift unitIntervalMeasure (fourierThetaKernel 1) (fourierMode 1) = 0 :=
  (thetaLift_orthogonal_mode_eq_zero (by decide : (1 : ℤ) + 1 ≠ 0)).2.2

end UnitaryShimura.SeesawPetersson.ThetaKernelLift
