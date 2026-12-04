module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kudla–Rallis Seesaw Petersson Reciprocity and Convergent Siegel–Weil Pullback

This module develops the measure-theoretic and operator-theoretic core of the Piatetski-Shapiro and
Rallis doubling seesaw identity for unitary dual pairs `(U(V), U(W))`, following S. Kudla and
S. Rallis (*Ann. of Math.* **140** (1994), 1–80), J.-S. Li (*J. Reine Angew. Math.* **428** (1992),
177–217, §3), and E. Lapid and S. Rallis (*Ann. of Math.* **161** (2005), 895–947, §§2–3):

1. **Seesaw theta lifts, doubled theta kernels, and pullback operators**: Bochner-integral
   definitions of `seesawThetaLift`, `doubledThetaIntegral`, `pullbackIntegralOp`, and
   `doublePeterssonPairing` over measurable spaces `(X, μX)` and `(Y, μY)` modeling `[U(V)]` and
   `[U(W)]`, with linearity, Hermitian symmetry, diagonal positivity, and product unfolding.
2. **Factorized majorant criterion and Kudla–Rallis seesaw Petersson reciprocity**: J.-S. Li's
   factorized norm-majorant criterion (`integrable_seesaw_of_majorants`) for joint 3-fold Bochner
   integrability on `(μX.prod μX).prod μY`, and the 3-way Fubini–Tonelli reciprocity theorem
   (`seesaw_petersson_reciprocity`) equating the `U(W)`-Petersson inner product of theta lifts with
   the `U(V) × U(V)` double Petersson pairing against the doubled theta kernel.
3. **Convergent Siegel–Weil pullback substitution**: The almost-everywhere pullback identity
   `IsSiegelWeilPullback`, unconditional linear/tautological/rank-zero/factorized producers,
   and the convergent Rallis pullback substitution (`seesaw_siegelWeil_pullback_pairing`).
4. **Concrete continuous Lebesgue witness and discrete counting-measure sharpness**: An explicit
   non-constant continuous model on `[0, 1]` with strictly positive pairing `343 / 27`, paired with
   a telescoping kernel on `(ℕ, Measure.count)` whose 1D slice integrals all converge absolutely yet
   whose iterated seesaw integrals disagree (`1 ≠ 0`) because joint integrability fails.

## Main declarations

In `namespace UnitaryShimura.SeesawPetersson.SeesawReciprocity`:

- `seesawThetaLift`, `doubledThetaIntegral`, `pullbackIntegralOp`, `doublePeterssonPairing`
- `doubledThetaIntegral_conj_symm`, `doubledThetaIntegral_diag_re_nonneg`
- `doublePeterssonPairing_eq_prod_integral`, `integrable_seesaw_of_majorants`
- `seesaw_petersson_reciprocity`, `seesaw_diagonal_petersson_re_nonneg`
- `IsSiegelWeilPullback`, `isSiegelWeilPullback_factorized`
- `seesaw_siegelWeil_pullback_pairing`, `continuous_lebesgue_seesaw_witness`
- `exists_iterated_seesaw_mismatch_without_integrability`
-/

@[expose] public section

open MeasureTheory

namespace UnitaryShimura.SeesawPetersson.SeesawReciprocity

/-! ### 1. Seesaw Theta Lift, Doubled Theta Kernel, and Pullback Integral Operator -/

/-- The seesaw theta lift `Θ_θ(f)(y) = ∫ x, θ(x, y) f(x) ∂μX` from `(X, μX)` to `Y`
(`\label{def:us-sr-theta-lift}`). -/
noncomputable def seesawThetaLift {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) (f : X → ℂ) (y : Y) : ℂ :=
  ∫ x, θ (x, y) * f x ∂μX

/-- Unfolding equation for `seesawThetaLift` (`\label{def:us-sr-theta-lift}`). -/
theorem seesawThetaLift_def {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) (f : X → ℂ) (y : Y) :
    seesawThetaLift μX θ f y = ∫ x, θ (x, y) * f x ∂μX :=
  rfl

/-- Vanishing of `seesawThetaLift` for the zero theta kernel. -/
@[scoped simp]
theorem seesawThetaLift_zero_kernel {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (f : X → ℂ) (y : Y) :
    seesawThetaLift μX 0 f y = 0 := by
  simp [seesawThetaLift]

/-- Vanishing of `seesawThetaLift` applied to the zero test function. -/
@[scoped simp]
theorem seesawThetaLift_zero_form {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (θ : X × Y → ℂ) (y : Y) :
    seesawThetaLift μX θ 0 y = 0 := by
  simp [seesawThetaLift]

/-- The `U(W)`-averaged doubled theta integral kernel
`I_SW(θ₁, θ₂)(x₁, x₂) = ∫ y, θ₁(x₁, y) * conj(θ₂(x₂, y)) ∂μY`
(`\label{def:us-sr-doubled-theta}`). -/
noncomputable def doubledThetaIntegral {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ₁ θ₂ : X × Y → ℂ) (x₁ x₂ : X) : ℂ :=
  ∫ y, θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y)) ∂μY

/-- Unfolding equation for `doubledThetaIntegral` (`\label{def:us-sr-doubled-theta}`). -/
theorem doubledThetaIntegral_def {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ₁ θ₂ : X × Y → ℂ) (x₁ x₂ : X) :
    doubledThetaIntegral μY θ₁ θ₂ x₁ x₂ =
      ∫ y, θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y)) ∂μY :=
  rfl

/-- Vanishing of `doubledThetaIntegral` against the zero measure on `Y`. -/
@[scoped simp]
theorem doubledThetaIntegral_zero_measure {X Y : Type*} [MeasurableSpace Y]
    (θ₁ θ₂ : X × Y → ℂ) (x₁ x₂ : X) :
    doubledThetaIntegral (0 : Measure Y) θ₁ θ₂ x₁ x₂ = 0 := by
  simp [doubledThetaIntegral]

/-- Vanishing of `doubledThetaIntegral` when the first kernel is zero. -/
@[scoped simp]
theorem doubledThetaIntegral_zero_left {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ₂ : X × Y → ℂ) (x₁ x₂ : X) :
    doubledThetaIntegral μY 0 θ₂ x₁ x₂ = 0 := by
  simp [doubledThetaIntegral]

/-- Complex linearity of `doubledThetaIntegral` in the first theta kernel. -/
theorem doubledThetaIntegral_smul_left {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (c : ℂ) (θ₁ θ₂ : X × Y → ℂ) (x₁ x₂ : X) :
    doubledThetaIntegral μY (c • θ₁) θ₂ x₁ x₂ = c * doubledThetaIntegral μY θ₁ θ₂ x₁ x₂ := by
  unfold doubledThetaIntegral
  have hRewrite :
      (fun y : Y ↦ (c • θ₁) (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y))) =
        fun y : Y ↦ c * (θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y))) := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hRewrite, MeasureTheory.integral_const_mul]

/-- Additivity of `doubledThetaIntegral` in the first theta kernel under slice integrability. -/
theorem doubledThetaIntegral_add_left {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ₁ θ₁' θ₂ : X × Y → ℂ) (x₁ x₂ : X)
    (h₁ : Integrable (fun y ↦ θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y))) μY)
    (h₁' : Integrable (fun y ↦ θ₁' (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y))) μY) :
    doubledThetaIntegral μY (θ₁ + θ₁') θ₂ x₁ x₂ =
      doubledThetaIntegral μY θ₁ θ₂ x₁ x₂ + doubledThetaIntegral μY θ₁' θ₂ x₁ x₂ := by
  unfold doubledThetaIntegral
  have hAdd :
      (fun y : Y ↦ (θ₁ + θ₁') (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y))) =
        fun y : Y ↦
          θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y)) +
            θ₁' (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y)) := by
    ext y
    simp only [Pi.add_apply]
    ring
  rw [hAdd, integral_add h₁ h₁']

/-- The pullback integral operator `(I_op(K) f)(x₂) = ∫ x₁, K(x₁, x₂) * f(x₁) ∂μX`
(`\label{def:us-sr-pullback-op}`). -/
noncomputable def pullbackIntegralOp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (K : X → X → ℂ) (f : X → ℂ) (x₂ : X) : ℂ :=
  ∫ x₁, K x₁ x₂ * f x₁ ∂μX

/-- Vanishing of `pullbackIntegralOp` for the zero kernel. -/
@[scoped simp]
theorem pullbackIntegralOp_zero_kernel {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (f : X → ℂ) (x₂ : X) :
    pullbackIntegralOp μX 0 f x₂ = 0 := by
  simp [pullbackIntegralOp]

/-- The double Petersson pairing
`P_{μX}(K, f₁, f₂) = ∫ x₂, pullbackIntegralOp μX K f₁ x₂ * conj(f₂ x₂) ∂μX`
(`\label{def:us-sr-double-petersson}`). -/
noncomputable def doublePeterssonPairing {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (K : X → X → ℂ) (f₁ f₂ : X → ℂ) : ℂ :=
  ∫ x₂, pullbackIntegralOp μX K f₁ x₂ * starRingEnd ℂ (f₂ x₂) ∂μX

/-- Vanishing of `doublePeterssonPairing` for the zero kernel. -/
@[scoped simp]
theorem doublePeterssonPairing_zero_kernel {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (f₁ f₂ : X → ℂ) :
    doublePeterssonPairing μX 0 f₁ f₂ = 0 := by
  simp [doublePeterssonPairing]

/-! ### 2. Hermitian Symmetry, Diagonal Positivity, and Product-Measure Unfolding -/

/-- Hermitian conjugate symmetry of `doubledThetaIntegral` under swapping kernels and variables
(`\label{prop:us-sr-doubled-hermitian}`). -/
theorem doubledThetaIntegral_conj_symm {X Y : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (θ₁ θ₂ : X × Y → ℂ) (x₁ x₂ : X) :
    doubledThetaIntegral μY θ₂ θ₁ x₂ x₁ =
      starRingEnd ℂ (doubledThetaIntegral μY θ₁ θ₂ x₁ x₂) := by
  unfold doubledThetaIntegral
  rw [← integral_conj]
  congr 1
  ext y
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- On the diagonal `(x, x)` with `θ₁ = θ₂ = θ`, `doubledThetaIntegral` equals the coerced real
Bochner integral of `‖θ(x, y)‖ ^ 2` (`\label{cor:us-sr-doubled-diag-nonneg}`). -/
theorem doubledThetaIntegral_diag_eq_ofReal_norm_sq {X Y : Type*}
    [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (x : X) :
    doubledThetaIntegral μY θ θ x x = ((∫ y, ‖θ (x, y)‖ ^ 2 ∂μY : ℝ) : ℂ) := by
  unfold doubledThetaIntegral
  have hPointwise :
      (fun y : Y ↦ θ (x, y) * starRingEnd ℂ (θ (x, y))) =
        fun y : Y ↦ (((‖θ (x, y)‖ ^ 2 : ℝ) : ℂ)) := by
    ext y
    rw [Complex.mul_conj']
    norm_cast
  rw [hPointwise]
  exact integral_ofReal

/-- Diagonal imaginary-part vanishing `(I_SW(θ, θ)(x, x)).im = 0`
(`\label{cor:us-sr-doubled-diag-nonneg}`). -/
theorem doubledThetaIntegral_diag_im_eq_zero {X Y : Type*}
    [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (x : X) :
    (doubledThetaIntegral μY θ θ x x).im = 0 := by
  rw [doubledThetaIntegral_diag_eq_ofReal_norm_sq, Complex.ofReal_im]

/-- Diagonal real-part nonnegativity `0 ≤ (I_SW(θ, θ)(x, x)).re`
(`\label{cor:us-sr-doubled-diag-nonneg}`). -/
theorem doubledThetaIntegral_diag_re_nonneg {X Y : Type*}
    [MeasurableSpace Y]
    (μY : Measure Y) (θ : X × Y → ℂ) (x : X) :
    0 ≤ (doubledThetaIntegral μY θ θ x x).re := by
  rw [doubledThetaIntegral_diag_eq_ofReal_norm_sq, Complex.ofReal_re]
  exact integral_nonneg (fun y ↦ sq_nonneg ‖θ (x, y)‖)

/-- Product-measure unfolding of `doublePeterssonPairing` over `μX.prod μX` under joint Bochner
integrability (`\label{lem:us-sr-double-petersson-prod}`). -/
theorem doublePeterssonPairing_eq_prod_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] (K : X → X → ℂ) (f₁ f₂ : X → ℂ)
    (hInt : Integrable (fun p : X × X ↦ K p.1 p.2 * f₁ p.1 * starRingEnd ℂ (f₂ p.2))
      (μX.prod μX)) :
    doublePeterssonPairing μX K f₁ f₂ =
      ∫ p : X × X, K p.1 p.2 * f₁ p.1 * starRingEnd ℂ (f₂ p.2) ∂(μX.prod μX) := by
  rw [MeasureTheory.integral_prod_symm _ hInt]
  unfold doublePeterssonPairing pullbackIntegralOp
  congr 1
  ext x₂
  rw [← MeasureTheory.integral_mul_const]

/-! ### 3. Majorant Integrability and Kudla–Rallis Seesaw Petersson Reciprocity -/

/-- J.-S. Li's factorized majorant criterion for joint 3-fold Bochner integrability of the seesaw
integrand on `(μX.prod μX).prod μY` (`\label{prop:us-sr-majorant-integrability}`). -/
theorem integrable_seesaw_of_majorants {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y)
    (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ)
    (A₁ A₂ : X → ℝ) (B₁ B₂ : Y → ℝ)
    (hMeas : AEStronglyMeasurable
      (fun p : (X × X) × Y ↦
        θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
          f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2))
      ((μX.prod μX).prod μY))
    (hA₁_nonneg : ∀ x, 0 ≤ A₁ x) (hB₁_nonneg : ∀ y, 0 ≤ B₁ y)
    (hθ₁ : ∀ x y, ‖θ₁ (x, y)‖ ≤ A₁ x * B₁ y)
    (hθ₂ : ∀ x y, ‖θ₂ (x, y)‖ ≤ A₂ x * B₂ y)
    (hIntX₁ : Integrable (fun x ↦ A₁ x * ‖f₁ x‖) μX)
    (hIntX₂ : Integrable (fun x ↦ A₂ x * ‖f₂ x‖) μX)
    (hIntY : Integrable (fun y ↦ B₁ y * B₂ y) μY) :
    Integrable
      (fun p : (X × X) × Y ↦
        θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
          f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2))
      ((μX.prod μX).prod μY) := by
  have hProdX : Integrable (fun q : X × X ↦ (A₁ q.1 * ‖f₁ q.1‖) * (A₂ q.2 * ‖f₂ q.2‖))
      (μX.prod μX) :=
    hIntX₁.mul_prod hIntX₂
  have hMajorant : Integrable
      (fun p : (X × X) × Y ↦
        ((A₁ p.1.1 * ‖f₁ p.1.1‖) * (A₂ p.1.2 * ‖f₂ p.1.2‖)) * (B₁ p.2 * B₂ p.2))
      ((μX.prod μX).prod μY) :=
    hProdX.mul_prod hIntY
  refine hMajorant.mono' hMeas ?_
  filter_upwards with p
  rcases p with ⟨⟨x₁, x₂⟩, y⟩
  simp only [norm_mul, RingHomIsometric.norm_map]
  have hb₁ : ‖θ₁ (x₁, y)‖ ≤ A₁ x₁ * B₁ y := hθ₁ x₁ y
  have hb₂ : ‖θ₂ (x₂, y)‖ ≤ A₂ x₂ * B₂ y := hθ₂ x₂ y
  have h12 : ‖θ₁ (x₁, y)‖ * ‖θ₂ (x₂, y)‖ ≤ (A₁ x₁ * B₁ y) * (A₂ x₂ * B₂ y) :=
    mul_le_mul hb₁ hb₂ (norm_nonneg _) (mul_nonneg (hA₁_nonneg x₁) (hB₁_nonneg y))
  have hf_nonneg : 0 ≤ ‖f₁ x₁‖ * ‖f₂ x₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖θ₁ (x₁, y)‖ * ‖θ₂ (x₂, y)‖ * ‖f₁ x₁‖ * ‖f₂ x₂‖
        = (‖θ₁ (x₁, y)‖ * ‖θ₂ (x₂, y)‖) * (‖f₁ x₁‖ * ‖f₂ x₂‖) := by ring
    _ ≤ ((A₁ x₁ * B₁ y) * (A₂ x₂ * B₂ y)) * (‖f₁ x₁‖ * ‖f₂ x₂‖) :=
        mul_le_mul_of_nonneg_right h12 hf_nonneg
    _ = ((A₁ x₁ * ‖f₁ x₁‖) * (A₂ x₂ * ‖f₂ x₂‖)) * (B₁ y * B₂ y) := by ring

/-- Joint `(μX.prod μX)`-integrability of `doubledThetaIntegral μY θ₁ θ₂ * f₁ * conj(f₂)` induced
by 3-fold seesaw integrability (`\label{thm:us-sr-seesaw-reciprocity}`). -/
theorem integrable_doubledThetaIntegral_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μY]
    (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ)
    (hInt : Integrable
      (fun p : (X × X) × Y ↦
        θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
          f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2))
      ((μX.prod μX).prod μY)) :
    Integrable
      (fun q : X × X ↦
        doubledThetaIntegral μY θ₁ θ₂ q.1 q.2 * f₁ q.1 * starRingEnd ℂ (f₂ q.2))
      (μX.prod μX) := by
  have hInnerY : ∀ q : X × X,
      (∫ y, θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y)) *
          f₁ q.1 * starRingEnd ℂ (f₂ q.2) ∂μY) =
        doubledThetaIntegral μY θ₁ θ₂ q.1 q.2 * f₁ q.1 * starRingEnd ℂ (f₂ q.2) := by
    intro q
    have hRewrite :
        (fun y : Y ↦ θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y)) *
            f₁ q.1 * starRingEnd ℂ (f₂ q.2)) =
          fun y : Y ↦ (θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y))) *
            (f₁ q.1 * starRingEnd ℂ (f₂ q.2)) := by
      ext y
      ring
    rw [hRewrite, MeasureTheory.integral_mul_const]
    unfold doubledThetaIntegral
    ring
  have hLeft := hInt.integral_prod_left
  simpa only [hInnerY] using hLeft

/-- **Kudla–Rallis Seesaw Petersson Reciprocity**: under `[SFinite μX] [SFinite μY]` and joint
3-fold Bochner integrability on `(μX.prod μX).prod μY`, the `L²(μY)` inner product of the seesaw
theta lifts `Θ_{θ₁}(f₁)` and `Θ_{θ₂}(f₂)` equals the iterated `μX`-integral against the doubled
theta kernel `I_SW(θ₁, θ₂)` (`\label{thm:us-sr-seesaw-reciprocity}`). -/
theorem seesaw_petersson_reciprocity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ)
    (hInt : Integrable
      (fun p : (X × X) × Y ↦
        θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
          f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2))
      ((μX.prod μX).prod μY)) :
    (∫ y, seesawThetaLift μX θ₁ f₁ y * starRingEnd ℂ (seesawThetaLift μX θ₂ f₂ y) ∂μY) =
      ∫ x₂, (∫ x₁, doubledThetaIntegral μY θ₁ θ₂ x₁ x₂ * f₁ x₁ ∂μX) *
        starRingEnd ℂ (f₂ x₂) ∂μX := by
  have hFubiniY :
      (∫ p : (X × X) × Y,
          θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
            f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2) ∂((μX.prod μX).prod μY)) =
        ∫ y, ∫ q : X × X,
          θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y)) *
            f₁ q.1 * starRingEnd ℂ (f₂ q.2) ∂(μX.prod μX) ∂μY :=
    MeasureTheory.integral_prod_symm _ hInt
  have hFubiniXX :
      (∫ p : (X × X) × Y,
          θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
            f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2) ∂((μX.prod μX).prod μY)) =
        ∫ q : X × X, ∫ y,
          θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y)) *
            f₁ q.1 * starRingEnd ℂ (f₂ q.2) ∂μY ∂(μX.prod μX) :=
    MeasureTheory.integral_prod _ hInt
  have hSliceY : ∀ᵐ y ∂μY,
      (∫ q : X × X,
          θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y)) *
            f₁ q.1 * starRingEnd ℂ (f₂ q.2) ∂(μX.prod μX)) =
        seesawThetaLift μX θ₁ f₁ y * starRingEnd ℂ (seesawThetaLift μX θ₂ f₂ y) := by
    filter_upwards [hInt.prod_left_ae] with y hy
    rw [MeasureTheory.integral_prod _ hy]
    have hInner : ∀ x₁ : X,
        (∫ x₂, θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y)) *
            f₁ x₁ * starRingEnd ℂ (f₂ x₂) ∂μX) =
          (θ₁ (x₁, y) * f₁ x₁) * starRingEnd ℂ (seesawThetaLift μX θ₂ f₂ y) := by
      intro x₁
      have hRewrite :
          (fun x₂ : X ↦ θ₁ (x₁, y) * starRingEnd ℂ (θ₂ (x₂, y)) *
              f₁ x₁ * starRingEnd ℂ (f₂ x₂)) =
            fun x₂ : X ↦ (θ₁ (x₁, y) * f₁ x₁) * starRingEnd ℂ (θ₂ (x₂, y) * f₂ x₂) := by
        ext x₂
        simp only [map_mul]
        ring
      rw [hRewrite, MeasureTheory.integral_const_mul, integral_conj]
      rfl
    simp_rw [hInner]
    rw [MeasureTheory.integral_mul_const]
    rfl
  have hLHS :
      (∫ y, seesawThetaLift μX θ₁ f₁ y * starRingEnd ℂ (seesawThetaLift μX θ₂ f₂ y) ∂μY) =
        ∫ p : (X × X) × Y,
          θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
            f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2) ∂((μX.prod μX).prod μY) := by
    rw [hFubiniY]
    exact (integral_congr_ae hSliceY).symm
  have hInnerY : ∀ q : X × X,
      (∫ y, θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y)) *
          f₁ q.1 * starRingEnd ℂ (f₂ q.2) ∂μY) =
        doubledThetaIntegral μY θ₁ θ₂ q.1 q.2 * f₁ q.1 * starRingEnd ℂ (f₂ q.2) := by
    intro q
    have hRewrite :
        (fun y : Y ↦ θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y)) *
            f₁ q.1 * starRingEnd ℂ (f₂ q.2)) =
          fun y : Y ↦ (θ₁ (q.1, y) * starRingEnd ℂ (θ₂ (q.2, y))) *
            (f₁ q.1 * starRingEnd ℂ (f₂ q.2)) := by
      ext y
      ring
    rw [hRewrite, MeasureTheory.integral_mul_const]
    unfold doubledThetaIntegral
    ring
  have hProdInt : Integrable
      (fun q : X × X ↦
        doubledThetaIntegral μY θ₁ θ₂ q.1 q.2 * f₁ q.1 * starRingEnd ℂ (f₂ q.2))
      (μX.prod μX) :=
    integrable_doubledThetaIntegral_prod μX μY θ₁ θ₂ f₁ f₂ hInt
  have hRHS :
      (∫ x₂, (∫ x₁, doubledThetaIntegral μY θ₁ θ₂ x₁ x₂ * f₁ x₁ ∂μX) *
          starRingEnd ℂ (f₂ x₂) ∂μX) =
        ∫ p : (X × X) × Y,
          θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
            f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2) ∂((μX.prod μX).prod μY) := by
    change doublePeterssonPairing μX (doubledThetaIntegral μY θ₁ θ₂) f₁ f₂ = _
    rw [doublePeterssonPairing_eq_prod_integral μX _ f₁ f₂ hProdInt, hFubiniXX]
    simp_rw [hInnerY]
  exact hLHS.trans hRHS.symm

/-- Operator-form restatement of `seesaw_petersson_reciprocity` in terms of
`doublePeterssonPairing` (`\label{thm:us-sr-seesaw-reciprocity}`). -/
theorem seesaw_petersson_reciprocity_operator {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ)
    (hInt : Integrable
      (fun p : (X × X) × Y ↦
        θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
          f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2))
      ((μX.prod μX).prod μY)) :
    (∫ y, seesawThetaLift μX θ₁ f₁ y * starRingEnd ℂ (seesawThetaLift μX θ₂ f₂ y) ∂μY) =
      doublePeterssonPairing μX (doubledThetaIntegral μY θ₁ θ₂) f₁ f₂ :=
  seesaw_petersson_reciprocity μX μY θ₁ θ₂ f₁ f₂ hInt

/-- Vanishing imaginary part of the diagonal seesaw Petersson pairing
`P_{μX}(I_SW(θ, θ), f, f)` (`\label{cor:us-sr-diagonal-petersson-nonneg}`). -/
theorem seesaw_diagonal_petersson_im_eq_zero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ : X × Y → ℂ) (f : X → ℂ)
    (hInt : Integrable
      (fun p : (X × X) × Y ↦
        θ (p.1.1, p.2) * starRingEnd ℂ (θ (p.1.2, p.2)) *
          f p.1.1 * starRingEnd ℂ (f p.1.2))
      ((μX.prod μX).prod μY)) :
    (doublePeterssonPairing μX (doubledThetaIntegral μY θ θ) f f).im = 0 := by
  rw [← seesaw_petersson_reciprocity_operator μX μY θ θ f f hInt]
  have hPointwise :
      (fun y : Y ↦ seesawThetaLift μX θ f y * starRingEnd ℂ (seesawThetaLift μX θ f y)) =
        fun y : Y ↦ (((‖seesawThetaLift μX θ f y‖ ^ 2 : ℝ) : ℂ)) := by
    ext y
    rw [Complex.mul_conj']
    norm_cast
  have hOfReal :
      (∫ y : Y, (((‖seesawThetaLift μX θ f y‖ ^ 2 : ℝ) : ℂ)) ∂μY) =
        ((∫ y : Y, ‖seesawThetaLift μX θ f y‖ ^ 2 ∂μY : ℝ) : ℂ) :=
    integral_ofReal
  rw [hPointwise, hOfReal, Complex.ofReal_im]

/-- Nonnegativity of the real part of the diagonal seesaw Petersson pairing
`P_{μX}(I_SW(θ, θ), f, f)`, reflecting `L²(μY)`-norm positivity of `Θ_θ(f)`
(`\label{cor:us-sr-diagonal-petersson-nonneg}`). -/
theorem seesaw_diagonal_petersson_re_nonneg {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ : X × Y → ℂ) (f : X → ℂ)
    (hInt : Integrable
      (fun p : (X × X) × Y ↦
        θ (p.1.1, p.2) * starRingEnd ℂ (θ (p.1.2, p.2)) *
          f p.1.1 * starRingEnd ℂ (f p.1.2))
      ((μX.prod μX).prod μY)) :
    0 ≤ (doublePeterssonPairing μX (doubledThetaIntegral μY θ θ) f f).re := by
  rw [← seesaw_petersson_reciprocity_operator μX μY θ θ f f hInt]
  have hPointwise :
      (fun y : Y ↦ seesawThetaLift μX θ f y * starRingEnd ℂ (seesawThetaLift μX θ f y)) =
        fun y : Y ↦ (((‖seesawThetaLift μX θ f y‖ ^ 2 : ℝ) : ℂ)) := by
    ext y
    rw [Complex.mul_conj']
    norm_cast
  have hOfReal :
      (∫ y : Y, (((‖seesawThetaLift μX θ f y‖ ^ 2 : ℝ) : ℂ)) ∂μY) =
        ((∫ y : Y, ‖seesawThetaLift μX θ f y‖ ^ 2 ∂μY : ℝ) : ℂ) :=
    integral_ofReal
  rw [hPointwise, hOfReal, Complex.ofReal_re]
  exact integral_nonneg (fun y ↦ sq_nonneg ‖seesawThetaLift μX θ f y‖)

/-! ### 4. Convergent Siegel–Weil Pullback Identity and Rallis Seesaw Substitution -/

/-- Almost-everywhere convergent Siegel–Weil pullback identity equating `doubledThetaIntegral`
with `κ * E` on `(X × X, μX.prod μX)` (`\label{def:us-sr-siegel-weil-pred}`). -/
def IsSiegelWeilPullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) (θ₁ θ₂ : X × Y → ℂ) (κ : ℂ)
    (E : X → X → ℂ) : Prop :=
  ∀ᵐ p : X × X ∂(μX.prod μX), doubledThetaIntegral μY θ₁ θ₂ p.1 p.2 = κ * E p.1 p.2

/-- Unfolding characterization of `IsSiegelWeilPullback`
(`\label{def:us-sr-siegel-weil-pred}`). -/
theorem isSiegelWeilPullback_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) (θ₁ θ₂ : X × Y → ℂ) (κ : ℂ) (E : X → X → ℂ) :
    IsSiegelWeilPullback μX μY θ₁ θ₂ κ E ↔
      ∀ᵐ p : X × X ∂(μX.prod μX), doubledThetaIntegral μY θ₁ θ₂ p.1 p.2 = κ * E p.1 p.2 :=
  Iff.rfl

/-- Tautological producer for `IsSiegelWeilPullback` with `κ = 1` and
`E = doubledThetaIntegral μY θ₁ θ₂` (`\label{lem:us-sr-siegel-weil-closure}`). -/
theorem isSiegelWeilPullback_tautological {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) (θ₁ θ₂ : X × Y → ℂ) :
    IsSiegelWeilPullback μX μY θ₁ θ₂ 1 (doubledThetaIntegral μY θ₁ θ₂) := by
  unfold IsSiegelWeilPullback
  filter_upwards with p
  simp

/-- Rank-zero measure producer for `IsSiegelWeilPullback` when `μY = 0`
(`\label{lem:us-sr-siegel-weil-closure}`). -/
theorem isSiegelWeilPullback_rank_zero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (θ₁ θ₂ : X × Y → ℂ) (κ : ℂ) :
    IsSiegelWeilPullback μX (0 : Measure Y) θ₁ θ₂ κ 0 := by
  unfold IsSiegelWeilPullback
  filter_upwards with p
  simp

/-- Zero-kernel producer for `IsSiegelWeilPullback` when `θ₁ = 0`
(`\label{lem:us-sr-siegel-weil-closure}`). -/
theorem isSiegelWeilPullback_zero_left {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) (θ₂ : X × Y → ℂ) (κ : ℂ) :
    IsSiegelWeilPullback μX μY 0 θ₂ κ 0 := by
  unfold IsSiegelWeilPullback
  filter_upwards with p
  simp

/-- Scalar-multiplication closure of `IsSiegelWeilPullback` in the left kernel
(`\label{lem:us-sr-siegel-weil-closure}`). -/
theorem IsSiegelWeilPullback.smul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {θ₁ θ₂ : X × Y → ℂ} {κ : ℂ} {E : X → X → ℂ}
    (c : ℂ) (hSW : IsSiegelWeilPullback μX μY θ₁ θ₂ κ E) :
    IsSiegelWeilPullback μX μY (c • θ₁) θ₂ (c * κ) E := by
  unfold IsSiegelWeilPullback at hSW ⊢
  filter_upwards [hSW] with p hp
  rw [doubledThetaIntegral_smul_left, hp]
  ring

/-- Additive closure of `IsSiegelWeilPullback` in the left kernel under almost-everywhere
`μY`-slice integrability (`\label{lem:us-sr-siegel-weil-closure}`). -/
theorem IsSiegelWeilPullback.add {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {θ₁ θ₁' θ₂ : X × Y → ℂ} {κ : ℂ}
    {E₁ E₂ : X → X → ℂ}
    (hSW₁ : IsSiegelWeilPullback μX μY θ₁ θ₂ κ E₁)
    (hSW₂ : IsSiegelWeilPullback μX μY θ₁' θ₂ κ E₂)
    (hSlice₁ : ∀ᵐ p : X × X ∂(μX.prod μX),
      Integrable (fun y ↦ θ₁ (p.1, y) * starRingEnd ℂ (θ₂ (p.2, y))) μY)
    (hSlice₂ : ∀ᵐ p : X × X ∂(μX.prod μX),
      Integrable (fun y ↦ θ₁' (p.1, y) * starRingEnd ℂ (θ₂ (p.2, y))) μY) :
    IsSiegelWeilPullback μX μY (θ₁ + θ₁') θ₂ κ
      (fun x₁ x₂ ↦ E₁ x₁ x₂ + E₂ x₁ x₂) := by
  unfold IsSiegelWeilPullback at hSW₁ hSW₂ ⊢
  filter_upwards [hSW₁, hSW₂, hSlice₁, hSlice₂] with p hp₁ hp₂ hs₁ hs₂
  rw [doubledThetaIntegral_add_left μY θ₁ θ₁' θ₂ p.1 p.2 hs₁ hs₂, hp₁, hp₂]
  ring

/-- Factorized oscillator realization of `IsSiegelWeilPullback`: for pure-tensor kernels
`θ₁(x, y) = α₁(x) β₁(y)` and `θ₂(x, y) = α₂(x) β₂(y)`, the doubled theta integral factors with
Siegel–Weil constant `κ = ∫ y, β₁(y) conj(β₂(y)) ∂μY` and kernel `E(x₁, x₂) = α₁(x₁) conj(α₂(x₂))`
(`\label{lem:us-sr-siegel-weil-closure}`). -/
theorem isSiegelWeilPullback_factorized {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y)
    (α₁ α₂ : X → ℂ) (β₁ β₂ : Y → ℂ) :
    IsSiegelWeilPullback μX μY
      (fun p ↦ α₁ p.1 * β₁ p.2) (fun p ↦ α₂ p.1 * β₂ p.2)
      (∫ y, β₁ y * starRingEnd ℂ (β₂ y) ∂μY)
      (fun x₁ x₂ ↦ α₁ x₁ * starRingEnd ℂ (α₂ x₂)) := by
  unfold IsSiegelWeilPullback
  filter_upwards with p
  unfold doubledThetaIntegral
  have hFactor :
      (fun y : Y ↦ (α₁ p.1 * β₁ y) * starRingEnd ℂ (α₂ p.2 * β₂ y)) =
        fun y : Y ↦ (α₁ p.1 * starRingEnd ℂ (α₂ p.2)) * (β₁ y * starRingEnd ℂ (β₂ y)) := by
    ext y
    simp only [map_mul]
    ring
  rw [hFactor, MeasureTheory.integral_const_mul]
  ring

/-- **Convergent Siegel–Weil Seesaw Substitution**: under `[SFinite μX] [SFinite μY]`, joint
3-fold seesaw integrability, and `IsSiegelWeilPullback μX μY θ₁ θ₂ κ E`, the `L²(μY)`
Petersson inner product of theta lifts equals `κ` times the `μX.prod μX` integral against `E`
(`\label{thm:us-sr-siegel-weil-pairing}`). -/
theorem seesaw_siegelWeil_pullback_pairing {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ₁ θ₂ : X × Y → ℂ) (f₁ f₂ : X → ℂ) (κ : ℂ) (E : X → X → ℂ)
    (hInt : Integrable
      (fun p : (X × X) × Y ↦
        θ₁ (p.1.1, p.2) * starRingEnd ℂ (θ₂ (p.1.2, p.2)) *
          f₁ p.1.1 * starRingEnd ℂ (f₂ p.1.2))
      ((μX.prod μX).prod μY))
    (hSW : IsSiegelWeilPullback μX μY θ₁ θ₂ κ E) :
    (∫ y, seesawThetaLift μX θ₁ f₁ y * starRingEnd ℂ (seesawThetaLift μX θ₂ f₂ y) ∂μY) =
      κ * ∫ p : X × X, E p.1 p.2 * f₁ p.1 * starRingEnd ℂ (f₂ p.2) ∂(μX.prod μX) := by
  rw [seesaw_petersson_reciprocity_operator μX μY θ₁ θ₂ f₁ f₂ hInt]
  have hProdInt : Integrable
      (fun p : X × X ↦
        doubledThetaIntegral μY θ₁ θ₂ p.1 p.2 * f₁ p.1 * starRingEnd ℂ (f₂ p.2))
      (μX.prod μX) :=
    integrable_doubledThetaIntegral_prod μX μY θ₁ θ₂ f₁ f₂ hInt
  rw [doublePeterssonPairing_eq_prod_integral μX _ f₁ f₂ hProdInt]
  have hAE :
      (fun p : X × X ↦
          doubledThetaIntegral μY θ₁ θ₂ p.1 p.2 * f₁ p.1 * starRingEnd ℂ (f₂ p.2)) =ᵐ[μX.prod μX]
        fun p : X × X ↦ κ * (E p.1 p.2 * f₁ p.1 * starRingEnd ℂ (f₂ p.2)) := by
    filter_upwards [hSW] with p hp
    rw [hp]
    ring
  rw [integral_congr_ae hAE, MeasureTheory.integral_const_mul]

/-! ### 5. Explicit Continuous Lebesgue Witness on `[0, 1]` -/

/-- Restricted Lebesgue measure `Leb|_{[0, 1]}` on `ℝ` (`\label{ex:us-sr-continuous-witness}`). -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Continuous non-constant model theta kernel `θ(x, y) = (x + 1)(y + 1)` on `ℝ × ℝ`
(`\label{ex:us-sr-continuous-witness}`). -/
def unitIntervalTheta (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) + 1) * ((p.2 : ℂ) + 1)

/-- Continuous non-constant model test form `f(x) = x + 1` on `ℝ`
(`\label{ex:us-sr-continuous-witness}`). -/
def unitIntervalForm (x : ℝ) : ℂ :=
  (x : ℂ) + 1

/-- Continuity of `unitIntervalTheta` on `ℝ × ℝ` (`\label{ex:us-sr-continuous-witness}`). -/
theorem continuous_unitIntervalTheta : Continuous unitIntervalTheta := by
  unfold unitIntervalTheta
  exact ((Complex.continuous_ofReal.comp continuous_fst).add continuous_const).mul
    ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)

/-- Continuity of `unitIntervalForm` on `ℝ` (`\label{ex:us-sr-continuous-witness}`). -/
theorem continuous_unitIntervalForm : Continuous unitIntervalForm := by
  unfold unitIntervalForm
  exact Complex.continuous_ofReal.add continuous_const

/-- Non-constancy of `unitIntervalForm` on `[0, 1]` (`\label{ex:us-sr-continuous-witness}`). -/
theorem unitIntervalForm_zero_ne_one : unitIntervalForm 0 ≠ unitIntervalForm 1 := by
  unfold unitIntervalForm
  intro hEq
  have hRe := congrArg Complex.re hEq
  norm_num at hRe

private lemma integral_unitInterval_add_one_sq_real :
    (∫ t : ℝ, (t + 1) ^ 2 ∂unitIntervalMeasure) = (7 : ℝ) / 3 := by
  unfold unitIntervalMeasure
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3 * (1 / 3 : ℝ)) ((t + 1) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h3 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3) ((3 : ℕ) * (t + 1) ^ (3 - 1) * 1) t :=
      HasDerivAt.pow h1 3
    convert HasDerivAt.mul_const h3 (1 / 3 : ℝ) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t + 1) ^ 2) volume 0 1 :=
    ((continuous_id.add continuous_const).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma integral_unitInterval_form_mul_conj :
    (∫ t : ℝ, unitIntervalForm t * starRingEnd ℂ (unitIntervalForm t) ∂unitIntervalMeasure) =
      (7 : ℂ) / 3 := by
  have hPointwise :
      (fun t : ℝ ↦ unitIntervalForm t * starRingEnd ℂ (unitIntervalForm t)) =
        fun t : ℝ ↦ ((((t + 1) ^ 2 : ℝ) : ℂ)) := by
    ext t
    unfold unitIntervalForm
    have hConj : starRingEnd ℂ ((t : ℂ) + 1) = (t : ℂ) + 1 := by simp
    rw [hConj]
    push_cast
    ring
  have hOfReal :
      (∫ t : ℝ, ((((t + 1) ^ 2 : ℝ) : ℂ)) ∂unitIntervalMeasure) =
        ((∫ t : ℝ, (t + 1) ^ 2 ∂unitIntervalMeasure : ℝ) : ℂ) :=
    integral_ofReal
  rw [hPointwise, hOfReal, integral_unitInterval_add_one_sq_real]
  push_cast
  ring

private lemma integral_unitInterval_form_sq :
    (∫ t : ℝ, unitIntervalForm t * unitIntervalForm t ∂unitIntervalMeasure) = (7 : ℂ) / 3 := by
  have hEq :
      (fun t : ℝ ↦ unitIntervalForm t * unitIntervalForm t) =
        fun t : ℝ ↦ unitIntervalForm t * starRingEnd ℂ (unitIntervalForm t) := by
    ext t
    unfold unitIntervalForm
    simp
  rw [hEq, integral_unitInterval_form_mul_conj]

/-- Joint 3-fold seesaw integrability of `(unitIntervalTheta, unitIntervalForm)` on
`(unitIntervalMeasure.prod unitIntervalMeasure).prod unitIntervalMeasure`, established via
`integrable_seesaw_of_majorants` (`\label{ex:us-sr-continuous-witness}`). -/
theorem integrable_unitInterval_seesaw :
    Integrable
      (fun p : (ℝ × ℝ) × ℝ ↦
        unitIntervalTheta (p.1.1, p.2) * starRingEnd ℂ (unitIntervalTheta (p.1.2, p.2)) *
          unitIntervalForm p.1.1 * starRingEnd ℂ (unitIntervalForm p.1.2))
      ((unitIntervalMeasure.prod unitIntervalMeasure).prod unitIntervalMeasure) := by
  have hContJoint : Continuous
      (fun p : (ℝ × ℝ) × ℝ ↦
        unitIntervalTheta (p.1.1, p.2) * starRingEnd ℂ (unitIntervalTheta (p.1.2, p.2)) *
          unitIntervalForm p.1.1 * starRingEnd ℂ (unitIntervalForm p.1.2)) := by
    have hθ₁ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ unitIntervalTheta (p.1.1, p.2)) :=
      continuous_unitIntervalTheta.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hθ₂ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        starRingEnd ℂ (unitIntervalTheta (p.1.2, p.2))) :=
      Complex.continuous_conj.comp
        (continuous_unitIntervalTheta.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hf₁ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ unitIntervalForm p.1.1) :=
      continuous_unitIntervalForm.comp (continuous_fst.comp continuous_fst)
    have hf₂ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ starRingEnd ℂ (unitIntervalForm p.1.2)) :=
      Complex.continuous_conj.comp
        (continuous_unitIntervalForm.comp (continuous_snd.comp continuous_fst))
    exact ((hθ₁.mul hθ₂).mul hf₁).mul hf₂
  have hA_nonneg : ∀ x : ℝ, 0 ≤ ‖unitIntervalForm x‖ := fun x ↦ norm_nonneg _
  have hBound : ∀ x y : ℝ,
      ‖unitIntervalTheta (x, y)‖ ≤ ‖unitIntervalForm x‖ * ‖unitIntervalForm y‖ := by
    intro x y
    unfold unitIntervalTheta unitIntervalForm
    rw [norm_mul]
  have hNormSqCont : Continuous (fun x : ℝ ↦ ‖unitIntervalForm x‖ * ‖unitIntervalForm x‖) :=
    (continuous_unitIntervalForm.norm).mul (continuous_unitIntervalForm.norm)
  have hIntA : Integrable (fun x : ℝ ↦ ‖unitIntervalForm x‖ * ‖unitIntervalForm x‖)
      unitIntervalMeasure :=
    hNormSqCont.integrableOn_Icc
  exact integrable_seesaw_of_majorants
    unitIntervalMeasure unitIntervalMeasure
    unitIntervalTheta unitIntervalTheta
    unitIntervalForm unitIntervalForm
    (fun x ↦ ‖unitIntervalForm x‖) (fun x ↦ ‖unitIntervalForm x‖)
    (fun y ↦ ‖unitIntervalForm y‖) (fun y ↦ ‖unitIntervalForm y‖)
    hContJoint.aestronglyMeasurable
    hA_nonneg hA_nonneg
    hBound hBound
    hIntA hIntA hIntA

/-- Direct-head Siegel–Weil pullback realization for `(unitIntervalTheta, unitIntervalTheta)` on
`[0, 1]` with `κ = 7 / 3` (`\label{ex:us-sr-continuous-witness}`). -/
theorem isSiegelWeilPullback_unitInterval :
    IsSiegelWeilPullback unitIntervalMeasure unitIntervalMeasure
      unitIntervalTheta unitIntervalTheta ((7 : ℂ) / 3)
      (fun x₁ x₂ ↦ unitIntervalForm x₁ * starRingEnd ℂ (unitIntervalForm x₂)) := by
  have hFact := isSiegelWeilPullback_factorized
    unitIntervalMeasure unitIntervalMeasure
    unitIntervalForm unitIntervalForm unitIntervalForm unitIntervalForm
  have hTheta : (fun p : ℝ × ℝ ↦ unitIntervalForm p.1 * unitIntervalForm p.2) =
      unitIntervalTheta :=
    rfl
  rw [hTheta, integral_unitInterval_form_mul_conj] at hFact
  exact hFact

/-- Second concrete Siegel–Weil pullback producer on `[0, 1]`: the constant unit kernel `fun _ ↦ 1`
satisfies the pullback identity with `κ = 1` and `E = fun _ _ ↦ 1`
(`\label{ex:us-sr-continuous-witness}`). -/
theorem isSiegelWeilPullback_unitInterval_const :
    IsSiegelWeilPullback unitIntervalMeasure unitIntervalMeasure
      (fun _ ↦ 1) (fun _ ↦ 1) 1 (fun _ _ ↦ 1) := by
  have hFact := isSiegelWeilPullback_factorized
    unitIntervalMeasure unitIntervalMeasure
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
  have hInt : (∫ _ : ℝ, (1 : ℂ) ∂unitIntervalMeasure) = 1 := by
    unfold unitIntervalMeasure
    simp [Real.volume_real_Icc_of_le zero_le_one]
  simpa only [mul_one, map_one, hInt] using hFact

/-- Explicit evaluation of `seesawThetaLift` for `(unitIntervalTheta, unitIntervalForm)`
(`\label{ex:us-sr-continuous-witness}`). -/
theorem seesawThetaLift_unitInterval_eq (y : ℝ) :
    seesawThetaLift unitIntervalMeasure unitIntervalTheta unitIntervalForm y =
      ((7 : ℂ) / 3) * unitIntervalForm y := by
  unfold seesawThetaLift
  have hFactor :
      (fun x : ℝ ↦ unitIntervalTheta (x, y) * unitIntervalForm x) =
        fun x : ℝ ↦ unitIntervalForm y * (unitIntervalForm x * unitIntervalForm x) := by
    ext x
    unfold unitIntervalTheta unitIntervalForm
    ring
  rw [hFactor, MeasureTheory.integral_const_mul, integral_unitInterval_form_sq]
  ring

/-- **Concrete Continuous Lebesgue Seesaw and Siegel–Weil Witness**: on `[0, 1]` with Lebesgue
measure, `unitIntervalTheta` and `unitIntervalForm` are continuous, non-constant, jointly
integrable via `integrable_seesaw_of_majorants`, satisfy `IsSiegelWeilPullback` with
`κ = 7 / 3`, and evaluate on both sides of seesaw reciprocity to `343 / 27 > 0`
(`\label{ex:us-sr-continuous-witness}`). -/
theorem continuous_lebesgue_seesaw_witness :
    Continuous unitIntervalTheta ∧
      Continuous unitIntervalForm ∧
      unitIntervalForm 0 ≠ unitIntervalForm 1 ∧
      IsSiegelWeilPullback unitIntervalMeasure unitIntervalMeasure
        unitIntervalTheta unitIntervalTheta ((7 : ℂ) / 3)
        (fun x₁ x₂ ↦ unitIntervalForm x₁ * starRingEnd ℂ (unitIntervalForm x₂)) ∧
      (∫ y, seesawThetaLift unitIntervalMeasure unitIntervalTheta unitIntervalForm y *
          starRingEnd ℂ
            (seesawThetaLift unitIntervalMeasure unitIntervalTheta unitIntervalForm y)
          ∂unitIntervalMeasure) = (343 : ℂ) / 27 ∧
      doublePeterssonPairing unitIntervalMeasure
        (doubledThetaIntegral unitIntervalMeasure unitIntervalTheta unitIntervalTheta)
        unitIntervalForm unitIntervalForm = (343 : ℂ) / 27 ∧
      0 < (doublePeterssonPairing unitIntervalMeasure
        (doubledThetaIntegral unitIntervalMeasure unitIntervalTheta unitIntervalTheta)
        unitIntervalForm unitIntervalForm).re := by
  have hLHS :
      (∫ y, seesawThetaLift unitIntervalMeasure unitIntervalTheta unitIntervalForm y *
          starRingEnd ℂ
            (seesawThetaLift unitIntervalMeasure unitIntervalTheta unitIntervalForm y)
          ∂unitIntervalMeasure) = (343 : ℂ) / 27 := by
    have hPointwise :
        (fun y : ℝ ↦
            seesawThetaLift unitIntervalMeasure unitIntervalTheta unitIntervalForm y *
              starRingEnd ℂ
                (seesawThetaLift unitIntervalMeasure unitIntervalTheta unitIntervalForm y)) =
          fun y : ℝ ↦
            ((49 : ℂ) / 9) * (unitIntervalForm y * starRingEnd ℂ (unitIntervalForm y)) := by
      ext y
      rw [seesawThetaLift_unitInterval_eq y, map_mul]
      have hConj : starRingEnd ℂ ((7 : ℂ) / 3) = (7 : ℂ) / 3 := by
        have hReal : ((7 : ℂ) / 3) = (((7 / 3 : ℝ) : ℂ)) := by
          push_cast
          rfl
        rw [hReal, Complex.conj_ofReal]
      rw [hConj]
      ring
    rw [hPointwise, MeasureTheory.integral_const_mul, integral_unitInterval_form_mul_conj]
    norm_num
  have hRHS :
      doublePeterssonPairing unitIntervalMeasure
        (doubledThetaIntegral unitIntervalMeasure unitIntervalTheta unitIntervalTheta)
        unitIntervalForm unitIntervalForm = (343 : ℂ) / 27 := by
    rw [← seesaw_petersson_reciprocity_operator unitIntervalMeasure unitIntervalMeasure
      unitIntervalTheta unitIntervalTheta unitIntervalForm unitIntervalForm
      integrable_unitInterval_seesaw]
    exact hLHS
  refine ⟨continuous_unitIntervalTheta, continuous_unitIntervalForm,
    unitIntervalForm_zero_ne_one, isSiegelWeilPullback_unitInterval,
    hLHS, hRHS, ?_⟩
  rw [hRHS]
  norm_num

/-! ### 6. Discrete Counting-Measure Sharpness Theorem on `ℕ` -/

/-- Left telescoping difference kernel on `ℕ × ℕ`: `1` on `n₁ = m`, `-1` on `n₁ + 1 = m`, and `0`
elsewhere (`\label{thm:us-sr-sharpness-mismatch}`). -/
def telescopingThetaLeft (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then 1 else if p.1 + 1 = p.2 then -1 else 0

/-- Right indicator kernel on `ℕ × ℕ` supported on the slice `n₂ = 0`
(`\label{thm:us-sr-sharpness-mismatch}`). -/
def telescopingThetaRight (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 then 1 else 0

/-- Constant unit left test function `f₁(n₁) = 1` on `ℕ`
(`\label{thm:us-sr-sharpness-mismatch}`). -/
def telescopingFormLeft (_ : ℕ) : ℂ :=
  1

/-- Point-mass right test function `f₂(0) = 1`, `f₂(n₂ + 1) = 0` on `ℕ`
(`\label{thm:us-sr-sharpness-mismatch}`). -/
def telescopingFormRight (n : ℕ) : ℂ :=
  if n = 0 then 1 else 0

private lemma integrable_ite_eq_nat (k : ℕ) (c : ℂ) :
    Integrable (fun n : ℕ ↦ if n = k then c else 0) Measure.count := by
  have hEq : (fun n : ℕ ↦ if n = k then c else 0) = Set.indicator {k} (fun _ ↦ c) := by
    ext n
    by_cases h : n = k
    · simp [h]
    · simp [h]
  rw [hEq, integrable_indicator_iff (measurableSet_singleton k)]
  exact integrableOn_singleton (hfx := eNorm_ne_top) (hx := by simp)

private lemma integral_ite_eq_nat (k : ℕ) (c : ℂ) :
    (∫ n : ℕ, (if n = k then c else 0) ∂Measure.count) = c := by
  have hEq : (fun n : ℕ ↦ if n = k then c else 0) = Set.indicator {k} (fun _ ↦ c) := by
    ext n
    by_cases h : n = k
    · simp [h]
    · simp [h]
  rw [hEq, integral_indicator (measurableSet_singleton k)]
  simp

private lemma telescoping_left_slice_decomp (m : ℕ) :
    (fun n₁ : ℕ ↦ telescopingThetaLeft (n₁, m) * telescopingFormLeft n₁) =
      match m with
      | 0 => fun n₁ : ℕ ↦ if n₁ = 0 then (1 : ℂ) else 0
      | k + 1 =>
          fun n₁ : ℕ ↦
            (if n₁ = k + 1 then (1 : ℂ) else 0) + (if n₁ = k then (-1 : ℂ) else 0) := by
  cases m with
  | zero =>
    ext n₁
    unfold telescopingThetaLeft telescopingFormLeft
    simp only [mul_one]
    by_cases h0 : n₁ = 0
    · simp [h0]
    · simp [h0]
  | succ k =>
    ext n₁
    unfold telescopingThetaLeft telescopingFormLeft
    simp only [mul_one]
    by_cases h1 : n₁ = k + 1
    · simp [h1]
    · by_cases h2 : n₁ = k
      · simp [h2]
      · simp [h1, h2]

/-- Every `n₁`-slice of `telescopingThetaLeft * telescopingFormLeft` is Bochner integrable with
respect to `Measure.count` (`\label{thm:us-sr-sharpness-mismatch}`). -/
theorem integrable_telescoping_left_slice (m : ℕ) :
    Integrable (fun n₁ : ℕ ↦ telescopingThetaLeft (n₁, m) * telescopingFormLeft n₁)
      Measure.count := by
  rw [telescoping_left_slice_decomp m]
  cases m with
  | zero => exact integrable_ite_eq_nat 0 1
  | succ k => exact (integrable_ite_eq_nat (k + 1) 1).add (integrable_ite_eq_nat k (-1))

/-- Exact evaluation of `seesawThetaLift` for `(telescopingThetaLeft, telescopingFormLeft)`: `1` at
`m = 0` and `0` for `m ≥ 1` (`\label{thm:us-sr-sharpness-mismatch}`). -/
theorem seesawThetaLift_telescoping_left_eq (m : ℕ) :
    seesawThetaLift Measure.count telescopingThetaLeft telescopingFormLeft m =
      if m = 0 then 1 else 0 := by
  unfold seesawThetaLift
  rw [telescoping_left_slice_decomp m]
  cases m with
  | zero =>
    rw [integral_ite_eq_nat 0 1]
    simp
  | succ k =>
    rw [integral_add (integrable_ite_eq_nat (k + 1) 1) (integrable_ite_eq_nat k (-1))]
    rw [integral_ite_eq_nat (k + 1) 1, integral_ite_eq_nat k (-1)]
    simp

/-- Every `n₂`-slice of `telescopingThetaRight * telescopingFormRight` is Bochner integrable with
respect to `Measure.count` (`\label{thm:us-sr-sharpness-mismatch}`). -/
theorem integrable_telescoping_right_slice (m : ℕ) :
    Integrable (fun n₂ : ℕ ↦ telescopingThetaRight (n₂, m) * telescopingFormRight n₂)
      Measure.count := by
  have hEq :
      (fun n₂ : ℕ ↦ telescopingThetaRight (n₂, m) * telescopingFormRight n₂) =
        fun n₂ : ℕ ↦ if n₂ = 0 then (1 : ℂ) else 0 := by
    ext n₂
    unfold telescopingThetaRight telescopingFormRight
    by_cases h0 : n₂ = 0
    · simp [h0]
    · simp [h0]
  rw [hEq]
  exact integrable_ite_eq_nat 0 1

/-- Exact evaluation of `seesawThetaLift` for `(telescopingThetaRight, telescopingFormRight)`:
identically `1` for all `m : ℕ` (`\label{thm:us-sr-sharpness-mismatch}`). -/
theorem seesawThetaLift_telescoping_right_eq (m : ℕ) :
    seesawThetaLift Measure.count telescopingThetaRight telescopingFormRight m = 1 := by
  unfold seesawThetaLift
  have hEq :
      (fun n₂ : ℕ ↦ telescopingThetaRight (n₂, m) * telescopingFormRight n₂) =
        fun n₂ : ℕ ↦ if n₂ = 0 then (1 : ℂ) else 0 := by
    ext n₂
    unfold telescopingThetaRight telescopingFormRight
    by_cases h0 : n₂ = 0
    · simp [h0]
    · simp [h0]
  rw [hEq, integral_ite_eq_nat 0 1]

private lemma telescoping_doubled_slice_decomp (n₁ n₂ : ℕ) :
    (fun m : ℕ ↦ telescopingThetaLeft (n₁, m) * starRingEnd ℂ (telescopingThetaRight (n₂, m))) =
      if n₂ = 0 then
        fun m : ℕ ↦
          (if m = n₁ then (1 : ℂ) else 0) + (if m = n₁ + 1 then (-1 : ℂ) else 0)
      else 0 := by
  by_cases hn₂ : n₂ = 0
  · simp only [hn₂, ↓reduceIte]
    ext m
    unfold telescopingThetaLeft telescopingThetaRight
    simp only [↓reduceIte, map_one, mul_one]
    by_cases hm1 : n₁ = m
    · subst hm1
      simp
    · have hm1' : m ≠ n₁ := fun h ↦ hm1 h.symm
      by_cases hm2 : n₁ + 1 = m
      · subst hm2
        simp
      · have hm2' : m ≠ n₁ + 1 := fun h ↦ hm2 h.symm
        simp [hm1, hm1', hm2, hm2']
  · simp only [hn₂, ↓reduceIte]
    ext m
    unfold telescopingThetaRight
    simp [hn₂]

/-- Every `m`-slice inside `doubledThetaIntegral` for `(telescopingThetaLeft,
telescopingThetaRight)` is Bochner integrable with respect to `Measure.count`
(`\label{thm:us-sr-sharpness-mismatch}`). -/
theorem integrable_telescoping_doubled_slice (n₁ n₂ : ℕ) :
    Integrable
      (fun m : ℕ ↦
        telescopingThetaLeft (n₁, m) * starRingEnd ℂ (telescopingThetaRight (n₂, m)))
      Measure.count := by
  rw [telescoping_doubled_slice_decomp n₁ n₂]
  by_cases hn₂ : n₂ = 0
  · simp only [hn₂, ↓reduceIte]
    exact (integrable_ite_eq_nat n₁ 1).add (integrable_ite_eq_nat (n₁ + 1) (-1))
  · simp only [hn₂, ↓reduceIte]
    exact integrable_zero ℕ ℂ Measure.count

/-- Identical vanishing of `doubledThetaIntegral` for `(telescopingThetaLeft,
telescopingThetaRight)` on all of `ℕ × ℕ` (`\label{thm:us-sr-sharpness-mismatch}`). -/
@[scoped simp]
theorem doubledThetaIntegral_telescoping_eq_zero (n₁ n₂ : ℕ) :
    doubledThetaIntegral Measure.count telescopingThetaLeft telescopingThetaRight n₁ n₂ = 0 := by
  unfold doubledThetaIntegral
  rw [telescoping_doubled_slice_decomp n₁ n₂]
  by_cases hn₂ : n₂ = 0
  · simp only [hn₂, ↓reduceIte]
    rw [integral_add (integrable_ite_eq_nat n₁ 1) (integrable_ite_eq_nat (n₁ + 1) (-1))]
    rw [integral_ite_eq_nat n₁ 1, integral_ite_eq_nat (n₁ + 1) (-1)]
    ring
  · simp [hn₂]

/-- **Sharpness of Joint Integrability for Iterated Seesaw Interchange**: on `(ℕ, Measure.count)`,
all 1D slice integrals in both iterated seesaw orders converge absolutely (`Integrable`), yet joint
3-fold integrability on `(Measure.count.prod Measure.count).prod Measure.count` fails and the
theta-lift Petersson pairing evaluates to `1` whereas the doubled-theta pullback pairing evaluates
to `0` (`\label{thm:us-sr-sharpness-mismatch}`). -/
theorem exists_iterated_seesaw_mismatch_without_integrability :
    (∀ m : ℕ, Integrable
      (fun n₁ : ℕ ↦ telescopingThetaLeft (n₁, m) * telescopingFormLeft n₁) Measure.count) ∧
    (∀ m : ℕ, Integrable
      (fun n₂ : ℕ ↦ telescopingThetaRight (n₂, m) * telescopingFormRight n₂) Measure.count) ∧
    Integrable
      (fun m : ℕ ↦
        seesawThetaLift Measure.count telescopingThetaLeft telescopingFormLeft m *
          starRingEnd ℂ
            (seesawThetaLift Measure.count telescopingThetaRight telescopingFormRight m))
      Measure.count ∧
    (∀ n₁ n₂ : ℕ, Integrable
      (fun m : ℕ ↦
        telescopingThetaLeft (n₁, m) * starRingEnd ℂ (telescopingThetaRight (n₂, m)))
      Measure.count) ∧
    ¬ Integrable
      (fun p : (ℕ × ℕ) × ℕ ↦
        telescopingThetaLeft (p.1.1, p.2) *
          starRingEnd ℂ (telescopingThetaRight (p.1.2, p.2)) *
          telescopingFormLeft p.1.1 * starRingEnd ℂ (telescopingFormRight p.1.2))
      ((Measure.count.prod Measure.count).prod Measure.count) ∧
    (∫ m : ℕ,
        seesawThetaLift Measure.count telescopingThetaLeft telescopingFormLeft m *
          starRingEnd ℂ
            (seesawThetaLift Measure.count telescopingThetaRight telescopingFormRight m)
        ∂Measure.count) = 1 ∧
    doublePeterssonPairing Measure.count
      (doubledThetaIntegral Measure.count telescopingThetaLeft telescopingThetaRight)
      telescopingFormLeft telescopingFormRight = 0 := by
  have hOuterEq :
      (fun m : ℕ ↦
          seesawThetaLift Measure.count telescopingThetaLeft telescopingFormLeft m *
            starRingEnd ℂ
              (seesawThetaLift Measure.count telescopingThetaRight telescopingFormRight m)) =
        fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0 := by
    ext m
    rw [seesawThetaLift_telescoping_left_eq m, seesawThetaLift_telescoping_right_eq m]
    simp
  have hOuterInt : Integrable
      (fun m : ℕ ↦
        seesawThetaLift Measure.count telescopingThetaLeft telescopingFormLeft m *
          starRingEnd ℂ
            (seesawThetaLift Measure.count telescopingThetaRight telescopingFormRight m))
      Measure.count := by
    rw [hOuterEq]
    exact integrable_ite_eq_nat 0 1
  have hLHS :
      (∫ m : ℕ,
          seesawThetaLift Measure.count telescopingThetaLeft telescopingFormLeft m *
            starRingEnd ℂ
              (seesawThetaLift Measure.count telescopingThetaRight telescopingFormRight m)
          ∂Measure.count) = 1 := by
    rw [hOuterEq, integral_ite_eq_nat 0 1]
  have hKernelZero :
      doubledThetaIntegral Measure.count telescopingThetaLeft telescopingThetaRight = 0 := by
    ext n₁ n₂
    exact doubledThetaIntegral_telescoping_eq_zero n₁ n₂
  have hRHS :
      doublePeterssonPairing Measure.count
        (doubledThetaIntegral Measure.count telescopingThetaLeft telescopingThetaRight)
        telescopingFormLeft telescopingFormRight = 0 := by
    rw [hKernelZero, doublePeterssonPairing_zero_kernel]
  have hNotInt :
      ¬ Integrable
        (fun p : (ℕ × ℕ) × ℕ ↦
          telescopingThetaLeft (p.1.1, p.2) *
            starRingEnd ℂ (telescopingThetaRight (p.1.2, p.2)) *
            telescopingFormLeft p.1.1 * starRingEnd ℂ (telescopingFormRight p.1.2))
        ((Measure.count.prod Measure.count).prod Measure.count) := by
    intro hInt
    have hEq := seesaw_petersson_reciprocity_operator
      Measure.count Measure.count
      telescopingThetaLeft telescopingThetaRight
      telescopingFormLeft telescopingFormRight hInt
    rw [hLHS, hRHS] at hEq
    exact one_ne_zero hEq
  exact ⟨integrable_telescoping_left_slice, integrable_telescoping_right_slice,
    hOuterInt, integrable_telescoping_doubled_slice, hNotInt, hLHS, hRHS⟩

end UnitaryShimura.SeesawPetersson.SeesawReciprocity

end
