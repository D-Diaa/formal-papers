module

public import PaperLib.Analysis.PrimitiveEquations.WeakOperators
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Fourier.Monomial

/-!
# Periodic Box Fourier Analysis

Rescaled three-dimensional Fourier basis on `periodicBox L₁ L₂ h = (0, L₁) × (0, L₂) × (-h, h)`,
Parseval identities via `UnitAddTorus.mFourierBasis`, reality and vertical parity
characterizations, linearity, and finite trigonometric polynomials.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

/-! ### 1. Periodic box wavevectors, characters, and Fourier coefficients -/

/-- Three-dimensional integer Fourier mode index. -/
abbrev Mode3 := Fin 3 → ℤ

/-- Side lengths `(L₁, L₂, 2 h)` of `periodicBox L₁ L₂ h`. -/
def boxPeriod (L₁ L₂ h : ℝ) : Fin 3 → ℝ := ![L₁, L₂, 2 * h]

/-- Lebesgue volume `2 L₁ L₂ h` of `periodicBox L₁ L₂ h`. -/
def boxVolume (L₁ L₂ h : ℝ) : ℝ := 2 * L₁ * L₂ * h

/-- Wavevector `ξ(k) = (2π k₀ / L₁, 2π k₁ / L₂, π k₂ / h)` on `periodicBox L₁ L₂ h`. -/
def modeFreq (L₁ L₂ h : ℝ) (k : Mode3) : Fin 3 → ℝ :=
  fun j ↦ 2 * Real.pi * (k j : ℝ) / boxPeriod L₁ L₂ h j

/-- Squared Euclidean frequency `|ξ(k)|²`. -/
def modeFreqSq (L₁ L₂ h : ℝ) (k : Mode3) : ℝ :=
  ∑ j : Fin 3, modeFreq L₁ L₂ h k j ^ 2

/-- Sobolev Fourier weight `(1 + |ξ(k)|²) ^ s`. -/
def modeWeight (L₁ L₂ h : ℝ) (s : ℕ) (k : Mode3) : ℝ :=
  (1 + modeFreqSq L₁ L₂ h k) ^ s

/-- Vertical reflection `(k₀, k₁, -k₂)` on `Mode3`. -/
def modeVertReflect (k : Mode3) : Mode3 := ![k 0, k 1, -k 2]

/-- Integer period shift `(m₀ L₁, m₁ L₂, 2 m₂ h)` in `ℝ³`. -/
def boxShift (L₁ L₂ h : ℝ) (m : Mode3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(m 0 : ℝ) * L₁, (m 1 : ℝ) * L₂, (m 2 : ℝ) * (2 * h)]

/-- Complex exponential character `e_k(x) = exp(i ∑_j ξ_j(k) x_j)` on `ℝ³`. -/
def perMode (L₁ L₂ h : ℝ) (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((∑ j : Fin 3, modeFreq L₁ L₂ h k j * x j : ℝ) : ℂ))

/-- Normalized `k`-th Fourier coefficient of a real-valued function on `periodicBox L₁ L₂ h`. -/
def perFourierCoeff (L₁ L₂ h : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Mode3) : ℂ :=
  ((boxVolume L₁ L₂ h : ℝ) : ℂ)⁻¹ *
    ∫ x in periodicBox L₁ L₂ h, (f x : ℂ) * perMode L₁ L₂ h (-k) x

/-- Fourier `H^s` squared norm `V ∑' k, (1 + |ξ(k)|²)^s ‖a k‖²`. -/
def fourierHkSq (L₁ L₂ h : ℝ) (s : ℕ) (a : Mode3 → ℂ) : ℝ :=
  boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2

/-- Finite trigonometric polynomial `Re ∑_{k ∈ s} a_k e_k(x)`. -/
def fourierPoly (L₁ L₂ h : ℝ) (s : Finset Mode3) (a : Mode3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ k ∈ s, a k * perMode L₁ L₂ h k x).re

/-- Pointwise Fourier series synthesis `Re ∑' k, a_k e_k(x)`. -/
def fourierEval (L₁ L₂ h : ℝ) (a : Mode3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑' k : Mode3, a k * perMode L₁ L₂ h k x).re

theorem modeFreq_def (L₁ L₂ h : ℝ) (k : Mode3) (j : Fin 3) :
    modeFreq L₁ L₂ h k j = 2 * Real.pi * (k j : ℝ) / boxPeriod L₁ L₂ h j := rfl

theorem modeFreqSq_def (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreqSq L₁ L₂ h k = ∑ j : Fin 3, modeFreq L₁ L₂ h k j ^ 2 := rfl

theorem modeWeight_def (L₁ L₂ h : ℝ) (s : ℕ) (k : Mode3) :
    modeWeight L₁ L₂ h s k = (1 + modeFreqSq L₁ L₂ h k) ^ s := rfl

theorem perFourierCoeff_def (L₁ L₂ h : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Mode3) :
    perFourierCoeff L₁ L₂ h f k =
      ((boxVolume L₁ L₂ h : ℝ) : ℂ)⁻¹ *
        ∫ x in periodicBox L₁ L₂ h, (f x : ℂ) * perMode L₁ L₂ h (-k) x := rfl

theorem fourierHkSq_def (L₁ L₂ h : ℝ) (s : ℕ) (a : Mode3 → ℂ) :
    fourierHkSq L₁ L₂ h s a =
      boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 := rfl

theorem fourierPoly_def (L₁ L₂ h : ℝ) (s : Finset Mode3) (a : Mode3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourierPoly L₁ L₂ h s a x = (∑ k ∈ s, a k * perMode L₁ L₂ h k x).re := rfl

theorem fourierEval_def (L₁ L₂ h : ℝ) (a : Mode3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    fourierEval L₁ L₂ h a x = (∑' k : Mode3, a k * perMode L₁ L₂ h k x).re := rfl

section BasicModeProps

variable {L₁ L₂ h : ℝ}

@[simp] theorem boxPeriod_zero : boxPeriod L₁ L₂ h 0 = L₁ := rfl

@[simp] theorem boxPeriod_one : boxPeriod L₁ L₂ h 1 = L₂ := rfl

@[simp] theorem boxPeriod_two : boxPeriod L₁ L₂ h 2 = 2 * h := rfl

theorem boxPeriod_pos (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (j : Fin 3) :
    0 < boxPeriod L₁ L₂ h j := by
  fin_cases j <;> simp [boxPeriod] <;> linarith

theorem boxVolume_pos (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) : 0 < boxVolume L₁ L₂ h := by
  unfold boxVolume; positivity

theorem boxVolume_eq_prod : boxVolume L₁ L₂ h = ∏ j : Fin 3, boxPeriod L₁ L₂ h j := by
  simp [boxVolume, boxPeriod, Fin.prod_univ_three]; ring

@[simp] theorem modeFreq_zero (j : Fin 3) : modeFreq L₁ L₂ h 0 j = 0 := by
  simp [modeFreq]

@[simp] theorem modeFreq_neg (k : Mode3) (j : Fin 3) :
    modeFreq L₁ L₂ h (-k) j = -modeFreq L₁ L₂ h k j := by
  simp [modeFreq]; ring

@[simp] theorem modeFreq_add (k m : Mode3) (j : Fin 3) :
    modeFreq L₁ L₂ h (k + m) j = modeFreq L₁ L₂ h k j + modeFreq L₁ L₂ h m j := by
  simp [modeFreq]; ring

theorem modeFreq_two (k : Mode3) : modeFreq L₁ L₂ h k 2 = Real.pi * (k 2 : ℝ) / h := by
  simp only [modeFreq, boxPeriod_two]
  ring

theorem modeFreqSq_nonneg (k : Mode3) : 0 ≤ modeFreqSq L₁ L₂ h k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem modeWeight_pos (s : ℕ) (k : Mode3) : 0 < modeWeight L₁ L₂ h s k := by
  unfold modeWeight
  have h1 : 0 < 1 + modeFreqSq L₁ L₂ h k := by
    linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
  exact pow_pos h1 s

theorem modeWeight_ge_one (s : ℕ) (k : Mode3) : 1 ≤ modeWeight L₁ L₂ h s k := by
  unfold modeWeight
  exact one_le_pow₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])

@[simp] theorem modeFreqSq_neg (k : Mode3) : modeFreqSq L₁ L₂ h (-k) = modeFreqSq L₁ L₂ h k := by
  simp [modeFreqSq]

@[simp] theorem modeWeight_neg (s : ℕ) (k : Mode3) :
    modeWeight L₁ L₂ h s (-k) = modeWeight L₁ L₂ h s k := by
  simp [modeWeight]

@[simp] theorem modeVertReflect_zero (k : Mode3) : modeVertReflect k 0 = k 0 := rfl

@[simp] theorem modeVertReflect_one (k : Mode3) : modeVertReflect k 1 = k 1 := rfl

@[simp] theorem modeVertReflect_two (k : Mode3) : modeVertReflect k 2 = -k 2 := rfl

@[simp] theorem modeVertReflect_invol (k : Mode3) : modeVertReflect (modeVertReflect k) = k := by
  ext j; fin_cases j <;> simp [modeVertReflect]

@[simp] theorem modeVertReflect_neg (k : Mode3) : modeVertReflect (-k) = -modeVertReflect k := by
  ext j; fin_cases j <;> simp [modeVertReflect]

@[simp] theorem modeFreqSq_vertReflect (k : Mode3) :
    modeFreqSq L₁ L₂ h (modeVertReflect k) = modeFreqSq L₁ L₂ h k := by
  simp [modeFreqSq, Fin.sum_univ_three, modeFreq, modeVertReflect, neg_div]

@[simp] theorem boxShift_zero (m : Mode3) : boxShift L₁ L₂ h m 0 = (m 0 : ℝ) * L₁ := rfl

@[simp] theorem boxShift_one (m : Mode3) : boxShift L₁ L₂ h m 1 = (m 1 : ℝ) * L₂ := rfl

@[simp] theorem boxShift_two (m : Mode3) : boxShift L₁ L₂ h m 2 = (m 2 : ℝ) * (2 * h) := rfl

theorem boxShift_apply (m : Mode3) (j : Fin 3) :
    boxShift L₁ L₂ h m j = (m j : ℝ) * boxPeriod L₁ L₂ h j := by
  fin_cases j <;> rfl

@[simp] theorem perMode_zero (x : EuclideanSpace ℝ (Fin 3)) : perMode L₁ L₂ h 0 x = 1 := by
  simp [perMode]

theorem perMode_neg (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    perMode L₁ L₂ h (-k) x = starRingEnd ℂ (perMode L₁ L₂ h k x) := by
  unfold perMode
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, modeFreq_neg, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg]
  ring

theorem perMode_add (k m : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    perMode L₁ L₂ h (k + m) x = perMode L₁ L₂ h k x * perMode L₁ L₂ h m x := by
  unfold perMode
  rw [← Complex.exp_add]
  congr 1
  simp only [modeFreq_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem norm_perMode (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) : ‖perMode L₁ L₂ h k x‖ = 1 := by
  unfold perMode
  simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (∑ j : Fin 3, modeFreq L₁ L₂ h k j * x j)

theorem perMode_vertReflect (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    perMode L₁ L₂ h k (vertReflect x) = perMode L₁ L₂ h (modeVertReflect k) x := by
  unfold perMode
  congr 2
  simp [Fin.sum_univ_three, modeFreq, modeVertReflect]
  ring

theorem perMode_add_boxShift (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hh : h ≠ 0)
    (k m : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    perMode L₁ L₂ h k (x + boxShift L₁ L₂ h m) = perMode L₁ L₂ h k x := by
  unfold perMode
  have hsum : (∑ j : Fin 3, modeFreq L₁ L₂ h k j * (x + boxShift L₁ L₂ h m) j) =
      (∑ j : Fin 3, modeFreq L₁ L₂ h k j * x j) +
        2 * Real.pi * ((k 0 * m 0 + k 1 * m 1 + k 2 * m 2 : ℤ) : ℝ) := by
    simp only [Fin.sum_univ_three, PiLp.add_apply, boxShift_zero, boxShift_one, boxShift_two,
      modeFreq, boxPeriod_zero, boxPeriod_one, boxPeriod_two, Int.cast_add, Int.cast_mul]
    have h2h : (2 * h : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hh
    field_simp [hL₁, hL₂, h2h]
    ring
  rw [hsum, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp
      (Complex.I * ↑(2 * Real.pi * ((k 0 * m 0 + k 1 * m 1 + k 2 * m 2 : ℤ) : ℝ))) = 1 := by
    have heq : Complex.I * ↑(2 * Real.pi * ((k 0 * m 0 + k 1 * m 1 + k 2 * m 2 : ℤ) : ℝ)) =
        ((k 0 * m 0 + k 1 * m 1 + k 2 * m 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, mul_one]

theorem isBoxPeriodic_perMode (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hh : h ≠ 0) (k : Mode3) :
    IsBoxPeriodic L₁ L₂ h (perMode L₁ L₂ h k) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 := perMode_add_boxShift hL₁ hL₂ hh k ![1, 0, 0] x
    have hEq : x + boxShift L₁ L₂ h ![1, 0, 0] = x + EuclideanSpace.single 0 L₁ := by
      ext j; fin_cases j <;> simp
    rwa [hEq] at h1
  · have h1 := perMode_add_boxShift hL₁ hL₂ hh k ![0, 1, 0] x
    have hEq : x + boxShift L₁ L₂ h ![0, 1, 0] = x + EuclideanSpace.single 1 L₂ := by
      ext j; fin_cases j <;> simp
    rwa [hEq] at h1
  · have h1 := perMode_add_boxShift hL₁ hL₂ hh k ![0, 0, 1] x
    have hEq : x + boxShift L₁ L₂ h ![0, 0, 1] = x + EuclideanSpace.single 2 (2 * h) := by
      ext j; fin_cases j <;> simp
    rwa [hEq] at h1

theorem contDiff_perMode (k : Mode3) : ContDiff ℝ ∞ (perMode L₁ L₂ h k) := by
  unfold perMode
  have hlin : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ∑ j : Fin 3, modeFreq L₁ L₂ h k j * x j) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin))

theorem hasFDerivAt_perMode (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (perMode L₁ L₂ h k)
      (perMode L₁ L₂ h k x •
        (Complex.I • (Complex.ofRealCLM.comp
          (∑ j : Fin 3, modeFreq L₁ L₂ h k j • EuclideanSpace.proj (𝕜 := ℝ) j)))) x := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    ∑ j : Fin 3, modeFreq L₁ L₂ h k j • EuclideanSpace.proj (𝕜 := ℝ) j
  have hL : ∀ y, L y = ∑ j : Fin 3, modeFreq L₁ L₂ h k j * y j := fun y ↦ by
    simp [L, smul_eq_mul]
  let M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp L)
  have hM : ∀ y, M y = Complex.I * ((∑ j : Fin 3, modeFreq L₁ L₂ h k j * y j : ℝ) : ℂ) := fun y ↦ by
    simp [M, hL]
  have hf : perMode L₁ L₂ h k = Complex.exp ∘ ⇑M := by
    ext y; simp [perMode, hM]
  have hd : HasFDerivAt Complex.exp
      ((Complex.exp (M x)) • ContinuousLinearMap.id ℝ ℂ) (M x) := by
    have h1 := ((Complex.hasDerivAt_exp (M x)).hasFDerivAt).restrictScalars ℝ
    convert h1 using 1
    ext z
    simp [mul_comm]
  have hcomp := hd.comp x M.hasFDerivAt
  have hderiv : ((Complex.exp (M x)) • ContinuousLinearMap.id ℝ ℂ).comp M =
      perMode L₁ L₂ h k x • M := by
    ext y
    simp [perMode, hM]
  rw [hderiv] at hcomp
  simpa only [← hf] using hcomp

theorem lineDeriv_perMode (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    fderiv ℝ (perMode L₁ L₂ h k) x (EuclideanSpace.single j (1 : ℝ)) =
      (Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) * perMode L₁ L₂ h k x := by
  rw [(hasFDerivAt_perMode k x).fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  have hsum : (∑ i : Fin 3,
      modeFreq L₁ L₂ h k i * (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))) =
      modeFreq L₁ L₂ h k j := by
    simp [EuclideanSpace.proj, PiLp.single_apply]
  rw [hsum]
  ring

theorem perMode_eq_mFourier (k : Mode3) (x : EuclideanSpace ℝ (Fin 3)) :
    perMode L₁ L₂ h k x =
      UnitAddTorus.mFourier k (fun j ↦ ((x j / boxPeriod L₁ L₂ h j : ℝ) : UnitAddCircle)) := by
  unfold perMode
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  simp only [modeFreq, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  ring

end BasicModeProps

/-! ### 2. Scaling equivalence with `UnitAddTorus (Fin 3)` and Parseval identities -/

section Parseval

/-- Normalized Haar probability measure on `UnitAddCircle`, matching `AddCircleMulti`. -/
local instance instMeasureSpaceUnitAddCirclePer : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- Scaling linear equivalence `x ↦ (x₀ / L₁, x₁ / L₂, x₂ / (2 h))` from `ℝ³` to `Fin 3 → ℝ`. -/
private def boxScaleLinearEquiv {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x j := x j / boxPeriod L₁ L₂ h j
  invFun y := WithLp.toLp 2 fun j ↦ y j * boxPeriod L₁ L₂ h j
  map_add' x y := by ext j; simp [add_div]
  map_smul' c x := by ext j; simp [mul_div_assoc]
  left_inv x := by
    ext j
    exact div_mul_cancel₀ (x j) (boxPeriod_pos hL₁ hL₂ hh j).ne'
  right_inv y := by
    ext j
    exact mul_div_cancel_right₀ (y j) (boxPeriod_pos hL₁ hL₂ hh j).ne'

private def boxScaleAnchor : Fin 3 → ℝ := ![0, 0, -(1 / 2 : ℝ)]

private lemma boxScaleAnchor_zero : boxScaleAnchor 0 = 0 := rfl

private lemma boxScaleAnchor_one : boxScaleAnchor 1 = 0 := rfl

private lemma boxScaleAnchor_two : boxScaleAnchor 2 = -(1 / 2 : ℝ) := rfl

private def unitBoxIoc : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | ∀ j : Fin 3, y j ∈ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)}

private def unitBoxIoo : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | ∀ j : Fin 3, y j ∈ Ioo (boxScaleAnchor j) (boxScaleAnchor j + 1)}

private lemma unitBoxIoo_ae_eq_unitBoxIoc :
    (unitBoxIoo : Set (Fin 3 → ℝ)) =ᵐ[volume] unitBoxIoc := by
  have h1 : unitBoxIoo =
      Set.univ.pi (fun j : Fin 3 ↦ Ioo (boxScaleAnchor j) (boxScaleAnchor j + 1)) := by
    ext y; simp [unitBoxIoo]
  have h2 : unitBoxIoc =
      Set.univ.pi (fun j : Fin 3 ↦ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)) := by
    ext y; simp [unitBoxIoc]
  rw [h1, h2]
  have hdiff : Set.univ.pi (fun j : Fin 3 ↦ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)) \
      Set.univ.pi (fun j : Fin 3 ↦ Ioo (boxScaleAnchor j) (boxScaleAnchor j + 1)) ⊆
      ⋃ j : Fin 3, {y : Fin 3 → ℝ | y j = boxScaleAnchor j + 1} := by
    intro y ⟨hy_ioc, hy_not_ioo⟩
    simp only [Set.mem_univ_pi] at hy_ioc hy_not_ioo
    push Not at hy_not_ioo
    obtain ⟨j, hj⟩ := hy_not_ioo
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hlt := (hy_ioc j).1
    have hle := (hy_ioc j).2
    simp only [mem_Ioo, not_and_or, not_lt] at hj
    have hge := hj.resolve_left (not_le.mpr hlt)
    exact le_antisymm hle hge
  have hnull : volume (⋃ j : Fin 3, {y : Fin 3 → ℝ | y j = boxScaleAnchor j + 1}) = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    have hset : {y : Fin 3 → ℝ | y j = boxScaleAnchor j + 1} =
        Set.univ.pi (fun i : Fin 3 ↦ if i = j then {boxScaleAnchor j + 1} else Set.univ) := by
      ext y; simp
    rw [hset, volume_pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp
  have hsub : Set.univ.pi (fun j : Fin 3 ↦ Ioo (boxScaleAnchor j) (boxScaleAnchor j + 1)) ⊆
      Set.univ.pi (fun j : Fin 3 ↦ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)) :=
    Set.pi_mono fun _ _ ↦ Ioo_subset_Ioc_self
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp,
    measure_mono_null hdiff hnull⟩

private lemma preimage_boxScale_unitBoxIoo {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    (boxScaleLinearEquiv hL₁ hL₂ hh) ⁻¹' unitBoxIoo = periodicBox L₁ L₂ h := by
  ext x
  have h2h : 0 < 2 * h := by linarith
  simp only [Set.mem_preimage, unitBoxIoo, Set.mem_ofPred_eq, mem_periodicBox, mem_Ioo]
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [boxScaleLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      boxScaleAnchor_zero, boxScaleAnchor_one, boxScaleAnchor_two,
      boxPeriod_zero, boxPeriod_one, boxPeriod_two] at h0 h1 h2
    rw [lt_div_iff₀ hL₁, div_lt_iff₀ hL₁] at h0
    rw [lt_div_iff₀ hL₂, div_lt_iff₀ hL₂] at h1
    rw [lt_div_iff₀ h2h, div_lt_iff₀ h2h] at h2
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩ j
    fin_cases j
    · change boxScaleAnchor 0 < x 0 / boxPeriod L₁ L₂ h 0 ∧
        x 0 / boxPeriod L₁ L₂ h 0 < boxScaleAnchor 0 + 1
      rw [boxScaleAnchor_zero, boxPeriod_zero, lt_div_iff₀ hL₁, div_lt_iff₀ hL₁]
      exact ⟨by linarith, by linarith⟩
    · change boxScaleAnchor 1 < x 1 / boxPeriod L₁ L₂ h 1 ∧
        x 1 / boxPeriod L₁ L₂ h 1 < boxScaleAnchor 1 + 1
      rw [boxScaleAnchor_one, boxPeriod_one, lt_div_iff₀ hL₂, div_lt_iff₀ hL₂]
      exact ⟨by linarith, by linarith⟩
    · change boxScaleAnchor 2 < x 2 / boxPeriod L₁ L₂ h 2 ∧
        x 2 / boxPeriod L₁ L₂ h 2 < boxScaleAnchor 2 + 1
      rw [boxScaleAnchor_two, boxPeriod_two, lt_div_iff₀ h2h, div_lt_iff₀ h2h]
      exact ⟨by linarith, by linarith⟩

private lemma map_boxScale_symm_volume {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    Measure.map (boxScaleLinearEquiv hL₁ hL₂ hh).symm volume =
      ENNReal.ofReal (boxVolume L₁ L₂ h)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have h_mp : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  let D : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.piCongrRight fun j ↦ LinearEquiv.smulOfNeZero ℝ ℝ (boxPeriod L₁ L₂ h j)
      (boxPeriod_pos hL₁ hL₂ hh j).ne'
  have hcomp : ⇑(boxScaleLinearEquiv hL₁ hL₂ hh).symm = (WithLp.toLp 2) ∘ ⇑D := by
    ext y j
    simp [boxScaleLinearEquiv, D, smul_eq_mul, mul_comm]
  have hDm : Measurable (⇑D) := D.toContinuousLinearEquiv.continuous.measurable
  rw [hcomp, ← Measure.map_map h_mp.measurable hDm]
  have hDmap : Measure.map (⇑D) (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal (boxVolume L₁ L₂ h)⁻¹ • (volume : Measure (Fin 3 → ℝ)) := by
    have hdet : |(LinearMap.det (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))| = boxVolume L₁ L₂ h := by
      have hdiag : (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
          Matrix.toLin' (Matrix.diagonal (boxPeriod L₁ L₂ h)) := by
        ext y j
        simp [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal, smul_eq_mul]
      rw [hdiag, LinearMap.det_toLin', Matrix.det_diagonal, ← boxVolume_eq_prod,
        abs_of_pos (boxVolume_pos hL₁ hL₂ hh)]
    have hdet_ne : LinearMap.det (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≠ 0 := by
      intro h0
      have := hdet
      rw [h0, abs_zero] at this
      linarith [boxVolume_pos hL₁ hL₂ hh]
    ext s hs
    rw [Measure.map_apply hDm hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin 3 → ℝ))) hdet_ne s
    rw [abs_inv, hdet] at hpre
    exact hpre
  rw [hDmap, Measure.map_smul, h_mp.map_eq]
  exact h_mp.measurable.aemeasurable

private lemma setIntegral_periodicBox_eq_unitBoxIoc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (F : EuclideanSpace ℝ (Fin 3) → E) :
    ∫ x in periodicBox L₁ L₂ h, F x =
      boxVolume L₁ L₂ h •
        ∫ y in unitBoxIoc, F ((boxScaleLinearEquiv hL₁ hL₂ hh).symm y) := by
  let e := (boxScaleLinearEquiv hL₁ hL₂ hh).symm
  have he_me : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hVpos : 0 < boxVolume L₁ L₂ h := boxVolume_pos hL₁ hL₂ hh
  have hmap := map_boxScale_symm_volume hL₁ hL₂ hh
  have hpre : e ⁻¹' periodicBox L₁ L₂ h = unitBoxIoo := by
    rw [← preimage_boxScale_unitBoxIoo hL₁ hL₂ hh]
    ext y; simp [e]
  have h1 : ∫ x in periodicBox L₁ L₂ h, F x ∂(Measure.map e volume) =
      ∫ y in unitBoxIoo, F (e y) := by
    rw [he_me.setIntegral_map, hpre]
  rw [hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hVpos.le)] at h1
  rw [← setIntegral_congr_set unitBoxIoo_ae_eq_unitBoxIoc, ← h1, smul_smul,
    mul_inv_cancel₀ hVpos.ne', one_smul]

/-- Pullback of a function on `periodicBox L₁ L₂ h` to `UnitAddTorus (Fin 3)`. -/
private def toTorusFun {E : Type*} {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (F : EuclideanSpace ℝ (Fin 3) → E) (z : UnitAddTorus (Fin 3)) : E :=
  F ((boxScaleLinearEquiv hL₁ hL₂ hh).symm (UnitAddTorus.measurableEquivPiIoc boxScaleAnchor z).1)

private lemma toTorusFun_coe {E : Type*} {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (F : EuclideanSpace ℝ (Fin 3) → E) {y : Fin 3 → ℝ} (hy : y ∈ unitBoxIoc) :
    toTorusFun hL₁ hL₂ hh F (fun j ↦ (y j : UnitAddCircle)) =
      F ((boxScaleLinearEquiv hL₁ hL₂ hh).symm y) := by
  unfold toTorusFun
  congr 2
  have hmem :
      (⟨y, hy⟩ : {w : Fin 3 → ℝ // ∀ j, w j ∈ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)}) =
        UnitAddTorus.measurableEquivPiIoc boxScaleAnchor (fun j ↦ (y j : UnitAddCircle)) := by
    symm
    exact (UnitAddTorus.measurableEquivPiIoc boxScaleAnchor).apply_symm_apply ⟨y, hy⟩
  exact (congrArg Subtype.val hmem).symm

private lemma measurableSet_unitBoxIoc : MeasurableSet unitBoxIoc := by
  have h2 : unitBoxIoc =
      Set.univ.pi (fun j : Fin 3 ↦ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)) := by
    ext y; simp [unitBoxIoc]
  rw [h2]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private lemma integral_toTorusFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (F : EuclideanSpace ℝ (Fin 3) → E) :
    ∫ z : UnitAddTorus (Fin 3), toTorusFun hL₁ hL₂ hh F z =
      (boxVolume L₁ L₂ h)⁻¹ • ∫ x in periodicBox L₁ L₂ h, F x := by
  rw [UnitAddTorus.integral_preimage (toTorusFun hL₁ hL₂ hh F) boxScaleAnchor,
    setIntegral_periodicBox_eq_unitBoxIoc hL₁ hL₂ hh F, smul_smul,
    inv_mul_cancel₀ (boxVolume_pos hL₁ hL₂ hh).ne', one_smul]
  exact setIntegral_congr_fun measurableSet_unitBoxIoc fun y hy ↦ toTorusFun_coe hL₁ hL₂ hh F hy

private lemma memLp_toTorusFun_complex {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    MemLp (toTorusFun hL₁ hL₂ hh (fun x ↦ (f x : ℂ))) 2
      (volume : Measure (UnitAddTorus (Fin 3))) := by
  let e := (boxScaleLinearEquiv hL₁ hL₂ hh).symm
  have he_me : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hfc : MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    Complex.ofRealCLM.comp_memLp' hf
  have hpre : e ⁻¹' periodicBox L₁ L₂ h = unitBoxIoo := by
    rw [← preimage_boxScale_unitBoxIoo hL₁ hL₂ hh]; ext y; simp [e]
  have hsmul : MemLp (fun x ↦ (f x : ℂ)) 2
      ((Measure.map e volume).restrict (periodicBox L₁ L₂ h)) := by
    rw [map_boxScale_symm_volume hL₁ hL₂ hh, Measure.restrict_smul]
    exact hfc.smul_measure ENNReal.ofReal_ne_top
  have hmem_ioo : MemLp (fun y ↦ (f (e y) : ℂ)) 2 (volume.restrict unitBoxIoo) := by
    have hmap_res : Measure.map e (volume.restrict unitBoxIoo) =
        (Measure.map e volume).restrict (periodicBox L₁ L₂ h) := by
      ext s hs
      rw [Measure.map_apply he_me.measurable hs,
        Measure.restrict_apply (he_me.measurable hs),
        Measure.restrict_apply hs,
        Measure.map_apply he_me.measurable (hs.inter (isOpen_periodicBox L₁ L₂ h).measurableSet),
        Set.preimage_inter, hpre]
    rw [← hmap_res] at hsmul
    exact (he_me.memLp_map_measure_iff (g := fun x ↦ (f x : ℂ))).mp hsmul
  have hmem_ioc : MemLp (fun y ↦ (f (e y) : ℂ)) 2 (volume.restrict unitBoxIoc) := by
    rwa [Measure.restrict_congr_set unitBoxIoo_ae_eq_unitBoxIoc] at hmem_ioo
  let φ := UnitAddTorus.measurableEquivPiIoc boxScaleAnchor
  have hmp : MeasurePreserving φ volume (Measure.comap Subtype.val volume) :=
    UnitAddTorus.measurePreserving_equivPiIoc boxScaleAnchor
  have hsub : MemLp
      (fun y : {w : Fin 3 → ℝ // ∀ j, w j ∈ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)} ↦
        (f (e y.1) : ℂ)) 2 (Measure.comap Subtype.val volume) := by
    have hcoe_me : MeasurableEmbedding (Subtype.val :
        {w : Fin 3 → ℝ // ∀ j, w j ∈ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)} →
          (Fin 3 → ℝ)) :=
      MeasurableEmbedding.subtype_coe measurableSet_unitBoxIoc
    have hmap_sub : Measure.map (Subtype.val :
        {w : Fin 3 → ℝ // ∀ j, w j ∈ Ioc (boxScaleAnchor j) (boxScaleAnchor j + 1)} →
          (Fin 3 → ℝ)) (Measure.comap Subtype.val volume) = volume.restrict unitBoxIoc := by
      ext s hs
      rw [Measure.map_apply hcoe_me.measurable hs,
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ ht ↦ hcoe_me.measurableSet_image.mpr ht) _ (hcoe_me.measurable hs),
        Measure.restrict_apply hs]
      congr 1
      ext y
      simp [unitBoxIoc]
    refine (hcoe_me.memLp_map_measure_iff (p := 2) (μ := Measure.comap Subtype.val volume)
      (g := fun y ↦ (f (e y) : ℂ))).mp ?_
    rwa [hmap_sub]
  exact hsub.comp_measurePreserving hmp

private lemma mFourierCoeff_toTorusFun {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Mode3) :
    UnitAddTorus.mFourierCoeff (toTorusFun hL₁ hL₂ hh (fun x ↦ (f x : ℂ))) k =
      perFourierCoeff L₁ L₂ h f k := by
  have hVne : (boxVolume L₁ L₂ h : ℝ) ≠ 0 := (boxVolume_pos hL₁ hL₂ hh).ne'
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k boxScaleAnchor]
  have hcongr : ∫ y in unitBoxIoc,
        UnitAddTorus.mFourier (-k) (fun j ↦ (y j : UnitAddCircle)) •
          toTorusFun hL₁ hL₂ hh (fun x ↦ (f x : ℂ)) (fun j ↦ (y j : UnitAddCircle)) =
      ∫ y in unitBoxIoc,
        (f ((boxScaleLinearEquiv hL₁ hL₂ hh).symm y) : ℂ) *
          perMode L₁ L₂ h (-k) ((boxScaleLinearEquiv hL₁ hL₂ hh).symm y) := by
    refine setIntegral_congr_fun measurableSet_unitBoxIoc fun y hy ↦ ?_
    rw [toTorusFun_coe hL₁ hL₂ hh (fun x ↦ (f x : ℂ)) hy, smul_eq_mul, mul_comm]
    congr 1
    have hpm := perMode_eq_mFourier (L₁ := L₁) (L₂ := L₂) (h := h) (-k)
      ((boxScaleLinearEquiv hL₁ hL₂ hh).symm y)
    rw [hpm]
    congr 1
    ext j
    simp [boxScaleLinearEquiv, mul_div_cancel_right₀ _ (boxPeriod_pos hL₁ hL₂ hh j).ne']
  change ∫ y in unitBoxIoc, _ = _
  rw [hcongr]
  have hint := setIntegral_periodicBox_eq_unitBoxIoc hL₁ hL₂ hh
    (fun x ↦ (f x : ℂ) * perMode L₁ L₂ h (-k) x)
  rw [perFourierCoeff, hint, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hVne), one_mul]

/-- **Parseval's inner product identity** on `periodicBox L₁ L₂ h`. -/
theorem hasSum_prod_perFourierCoeff {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasSum (fun k : Mode3 ↦
        starRingEnd ℂ (perFourierCoeff L₁ L₂ h f k) * perFourierCoeff L₁ L₂ h g k)
      (((boxVolume L₁ L₂ h : ℝ) : ℂ)⁻¹ *
        ∫ x in periodicBox L₁ L₂ h, ((f x * g x : ℝ) : ℂ)) := by
  let F := (memLp_toTorusFun_complex hL₁ hL₂ hh hf).toLp
    (toTorusFun hL₁ hL₂ hh (fun x ↦ (f x : ℂ)))
  let G := (memLp_toTorusFun_complex hL₁ hL₂ hh hg).toLp
    (toTorusFun hL₁ hL₂ hh (fun x ↦ (g x : ℂ)))
  have hF_ae : (F : UnitAddTorus (Fin 3) → ℂ) =ᵐ[volume]
      toTorusFun hL₁ hL₂ hh (fun x ↦ (f x : ℂ)) :=
    (memLp_toTorusFun_complex hL₁ hL₂ hh hf).coeFn_toLp
  have hG_ae : (G : UnitAddTorus (Fin 3) → ℂ) =ᵐ[volume]
      toTorusFun hL₁ hL₂ hh (fun x ↦ (g x : ℂ)) :=
    (memLp_toTorusFun_complex hL₁ hL₂ hh hg).coeFn_toLp
  have hF_coeff : ∀ k, UnitAddTorus.mFourierCoeff F k = perFourierCoeff L₁ L₂ h f k := fun k ↦ by
    rw [← mFourierCoeff_toTorusFun hL₁ hL₂ hh f k]
    refine integral_congr_ae ?_
    filter_upwards [hF_ae] with z hz
    rw [hz]
  have hG_coeff : ∀ k, UnitAddTorus.mFourierCoeff G k = perFourierCoeff L₁ L₂ h g k := fun k ↦ by
    rw [← mFourierCoeff_toTorusFun hL₁ hL₂ hh g k]
    refine integral_congr_ae ?_
    filter_upwards [hG_ae] with z hz
    rw [hz]
  have hparseval := UnitAddTorus.hasSum_prod_mFourierCoeff F G
  simp_rw [hF_coeff, hG_coeff] at hparseval
  have hint : ∫ z : UnitAddTorus (Fin 3), starRingEnd ℂ (F z) * G z =
      ((boxVolume L₁ L₂ h : ℝ) : ℂ)⁻¹ *
        ∫ x in periodicBox L₁ L₂ h, ((f x * g x : ℝ) : ℂ) := by
    have h1 : ∫ z : UnitAddTorus (Fin 3), starRingEnd ℂ (F z) * G z =
        ∫ z : UnitAddTorus (Fin 3),
          toTorusFun hL₁ hL₂ hh (fun x ↦ ((f x * g x : ℝ) : ℂ)) z := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae, hG_ae] with z hzF hzG
      rw [hzF, hzG]
      simp [toTorusFun]
    rw [h1, integral_toTorusFun hL₁ hL₂ hh, Complex.real_smul]
    simp
  rwa [hint] at hparseval

/-- **Real Parseval inner product identity** on `periodicBox L₁ L₂ h`. -/
theorem hasSum_re_prod_perFourierCoeff {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasSum (fun k : Mode3 ↦
        (starRingEnd ℂ (perFourierCoeff L₁ L₂ h f k) * perFourierCoeff L₁ L₂ h g k).re)
      ((boxVolume L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x * g x) := by
  have h1 := Complex.reCLM.hasSum (hasSum_prod_perFourierCoeff hL₁ hL₂ hh hf hg)
  have hint_fg : Integrable (fun x ↦ f x * g x) (volume.restrict (periodicBox L₁ L₂ h)) :=
    hf.integrable_mul hg
  have hofReal : ∫ x in periodicBox L₁ L₂ h, ((f x * g x : ℝ) : ℂ) =
      ((∫ x in periodicBox L₁ L₂ h, f x * g x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_fg
  have hrhs : (((boxVolume L₁ L₂ h : ℝ) : ℂ)⁻¹ *
        ∫ x in periodicBox L₁ L₂ h, ((f x * g x : ℝ) : ℂ)).re =
      (boxVolume L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x * g x := by
    rw [hofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hrhs]
  exact h1

/-- **Parseval's norm identity** on `periodicBox L₁ L₂ h`. -/
theorem hasSum_sq_perFourierCoeff {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasSum (fun k : Mode3 ↦ ‖perFourierCoeff L₁ L₂ h f k‖ ^ 2)
      ((boxVolume L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x ^ 2) := by
  have h1 := hasSum_re_prod_perFourierCoeff hL₁ hL₂ hh hf hf
  have hfn : (fun k : Mode3 ↦
      (starRingEnd ℂ (perFourierCoeff L₁ L₂ h f k) * perFourierCoeff L₁ L₂ h f k).re) =
      fun k ↦ ‖perFourierCoeff L₁ L₂ h f k‖ ^ 2 := by
    ext k
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [hfn, sq] using h1

/-- Exact `L²` Parseval equality `∫_Ω f² = V ∑' k, ‖f̂ k‖²`. -/
theorem setIntegral_sq_eq_fourierHkSq_zero {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    ∫ x in periodicBox L₁ L₂ h, f x ^ 2 = fourierHkSq L₁ L₂ h 0 (perFourierCoeff L₁ L₂ h f) := by
  have hs := (hasSum_sq_perFourierCoeff hL₁ hL₂ hh hf).tsum_eq
  unfold fourierHkSq
  simp only [modeWeight, pow_zero, one_mul, hs]
  rw [← mul_assoc, mul_inv_cancel₀ (boxVolume_pos hL₁ hL₂ hh).ne', one_mul]

/-- Uniqueness in `L²(Ω)`: two functions with identical Fourier coefficients agree a.e. -/
theorem ae_eq_of_perFourierCoeff_eq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hcoeff : ∀ k : Mode3, perFourierCoeff L₁ L₂ h f k = perFourierCoeff L₁ L₂ h g k) :
    f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g := by
  have hsub_lp : MemLp (f - g) 2 (volume.restrict (periodicBox L₁ L₂ h)) := hf.sub hg
  have hsub_coeff : ∀ k : Mode3, perFourierCoeff L₁ L₂ h (f - g) k = 0 := fun k ↦ by
    unfold perFourierCoeff
    have hmul_int : ∀ {u : EuclideanSpace ℝ (Fin 3) → ℝ},
        MemLp u 2 (volume.restrict (periodicBox L₁ L₂ h)) →
        IntegrableOn (fun x ↦ (u x : ℂ) * perMode L₁ L₂ h (-k) x)
          (periodicBox L₁ L₂ h) volume := by
      intro u hu
      have hfi : IntegrableOn u (periodicBox L₁ L₂ h) volume := by
        have : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
          ⟨by simp [volume_periodicBox_lt_top]⟩
        exact hu.integrable one_le_two
      refine (hfi.norm).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
          (contDiff_perMode (-k)).continuous.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      simp [norm_perMode]
    have hfun : (fun x ↦ ((f - g) x : ℂ) * perMode L₁ L₂ h (-k) x) =
        fun x ↦ (f x : ℂ) * perMode L₁ L₂ h (-k) x - (g x : ℂ) * perMode L₁ L₂ h (-k) x := by
      ext x; simp [sub_mul]
    rw [hfun, integral_sub (hmul_int hf) (hmul_int hg), mul_sub]
    exact sub_eq_zero.mpr (hcoeff k)
  have hint0 : ∫ x in periodicBox L₁ L₂ h, (f - g) x ^ 2 = 0 := by
    rw [setIntegral_sq_eq_fourierHkSq_zero hL₁ hL₂ hh hsub_lp]
    simp [fourierHkSq, hsub_coeff]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hsub_lp.integrable_sq).mp hint0
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Conjugate symmetry of Fourier coefficients of real-valued functions. -/
theorem perFourierCoeff_neg {L₁ L₂ h : ℝ} (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Mode3) :
    perFourierCoeff L₁ L₂ h f (-k) = starRingEnd ℂ (perFourierCoeff L₁ L₂ h f k) := by
  unfold perFourierCoeff
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [perMode_neg]

private lemma measurableEmbedding_vertReflect : MeasurableEmbedding vertReflect := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := vertReflect
      invFun := vertReflect
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp
      left_inv := vertReflect_vertReflect
      right_inv := vertReflect_vertReflect }
  exact e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-- Vertical evenness implies `f̂(k₀, k₁, -k₂) = f̂(k₀, k₁, k₂)`. -/
theorem perFourierCoeff_vertReflect_of_even {L₁ L₂ h : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (heven : IsEvenInZ f) (k : Mode3) :
    perFourierCoeff L₁ L₂ h f (modeVertReflect k) = perFourierCoeff L₁ L₂ h f k := by
  unfold perFourierCoeff
  congr 1
  have hsub := measurePreserving_vertReflect.setIntegral_preimage_emb
    measurableEmbedding_vertReflect (fun x ↦ (f x : ℂ) * perMode L₁ L₂ h (-k) x)
    (periodicBox L₁ L₂ h)
  rw [preimage_vertReflect_periodicBox] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
  rw [heven x, perMode_vertReflect, modeVertReflect_neg]

/-- Vertical oddness implies `f̂(k₀, k₁, -k₂) = -f̂(k₀, k₁, k₂)`. -/
theorem perFourierCoeff_vertReflect_of_odd {L₁ L₂ h : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hodd : IsOddInZ f) (k : Mode3) :
    perFourierCoeff L₁ L₂ h f (modeVertReflect k) = -perFourierCoeff L₁ L₂ h f k := by
  unfold perFourierCoeff
  rw [← mul_neg]
  congr 1
  have hsub := measurePreserving_vertReflect.setIntegral_preimage_emb
    measurableEmbedding_vertReflect (fun x ↦ (f x : ℂ) * perMode L₁ L₂ h (-k) x)
    (periodicBox L₁ L₂ h)
  rw [preimage_vertReflect_periodicBox] at hsub
  rw [← hsub, ← integral_neg]
  refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
  rw [hodd x, Complex.ofReal_neg, perMode_vertReflect, modeVertReflect_neg]
  ring

/-- Vertical oddness forces zero vertical-average modes (`k 2 = 0`) to vanish. -/
theorem perFourierCoeff_eq_zero_of_odd_vert_zero {L₁ L₂ h : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hodd : IsOddInZ f) {k : Mode3} (hk : k 2 = 0) :
    perFourierCoeff L₁ L₂ h f k = 0 := by
  have href : modeVertReflect k = k := by
    ext j; fin_cases j <;> simp [modeVertReflect, hk]
  have h1 := perFourierCoeff_vertReflect_of_odd (L₁ := L₁) (L₂ := L₂) (h := h) hodd k
  rw [href] at h1
  exact CharZero.eq_neg_self_iff.mp h1

/-- Orthogonality of complex exponentials on `periodicBox L₁ L₂ h`. -/
theorem setIntegral_perMode_mul {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m k : Mode3) :
    ((boxVolume L₁ L₂ h : ℝ) : ℂ)⁻¹ *
        ∫ x in periodicBox L₁ L₂ h, perMode L₁ L₂ h m x * perMode L₁ L₂ h (-k) x =
      if k = m then 1 else 0 := by
  have h1 := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 3)) k m
  rw [L2.inner_def] at h1
  have h2 : ∫ z : UnitAddTorus (Fin 3),
        inner ℂ ((UnitAddTorus.mFourierLp 2 k : UnitAddTorus (Fin 3) → ℂ) z)
          ((UnitAddTorus.mFourierLp 2 m : UnitAddTorus (Fin 3) → ℂ) z) =
      ∫ z : UnitAddTorus (Fin 3),
        toTorusFun hL₁ hL₂ hh (fun x ↦ perMode L₁ L₂ h m x * perMode L₁ L₂ h (-k) x) z := by
    refine integral_congr_ae ?_
    filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 k, UnitAddTorus.coeFn_mFourierLp 2 m]
      with z hzk hzm
    rw [hzk, hzm, RCLike.inner_apply, ← UnitAddTorus.mFourier_neg]
    have hcoe : ∀ n : Mode3,
        perMode L₁ L₂ h n ((boxScaleLinearEquiv hL₁ hL₂ hh).symm
            (UnitAddTorus.measurableEquivPiIoc boxScaleAnchor z).1) =
          UnitAddTorus.mFourier n z := fun n ↦ by
      rw [perMode_eq_mFourier]
      congr 1
      have harg : ∀ j : Fin 3,
          (((boxScaleLinearEquiv hL₁ hL₂ hh).symm
            (UnitAddTorus.measurableEquivPiIoc boxScaleAnchor z).1) j /
            boxPeriod L₁ L₂ h j : ℝ) =
          (UnitAddTorus.measurableEquivPiIoc boxScaleAnchor z).1 j := fun j ↦ by
        simp [boxScaleLinearEquiv, mul_div_cancel_right₀ _ (boxPeriod_pos hL₁ hL₂ hh j).ne']
      simp_rw [harg]
      exact (UnitAddTorus.measurableEquivPiIoc boxScaleAnchor).symm_apply_apply z
    dsimp only [toTorusFun]
    rw [hcoe m, hcoe (-k)]
  rw [h2, integral_toTorusFun hL₁ hL₂ hh, Complex.real_smul, Complex.ofReal_inv] at h1
  exact h1

end Parseval

/-! ### 3. Linearity, Parseval inner product, and trigonometric polynomials -/

section FourierAlgebra

variable {L₁ L₂ h : ℝ}

/-- Almost-everywhere congruence of `perFourierCoeff` on `periodicBox L₁ L₂ h`. -/
theorem perFourierCoeff_congr_ae {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfg : f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g) (k : Mode3) :
    perFourierCoeff L₁ L₂ h f k = perFourierCoeff L₁ L₂ h g k := by
  unfold perFourierCoeff
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

theorem perFourierCoeff_zero (k : Mode3) :
    perFourierCoeff L₁ L₂ h (0 : EuclideanSpace ℝ (Fin 3) → ℝ) k = 0 := by
  simp [perFourierCoeff]

theorem integrableOn_ofReal_mul_perMode {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) (k : Mode3) :
    IntegrableOn (fun x ↦ (f x : ℂ) * perMode L₁ L₂ h k x) (periodicBox L₁ L₂ h) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by simp [volume_periodicBox_lt_top]⟩
  have hfi : IntegrableOn f (periodicBox L₁ L₂ h) volume := hf.integrable one_le_two
  refine hfi.norm.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (contDiff_perMode k).continuous.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  simp [norm_perMode]

theorem perFourierCoeff_add {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (f + g) k =
      perFourierCoeff L₁ L₂ h f k + perFourierCoeff L₁ L₂ h g k := by
  unfold perFourierCoeff
  have hfun : (fun x ↦ ((f + g) x : ℂ) * perMode L₁ L₂ h (-k) x) =
      fun x ↦ (f x : ℂ) * perMode L₁ L₂ h (-k) x + (g x : ℂ) * perMode L₁ L₂ h (-k) x := by
    ext x; simp [add_mul]
  rw [hfun, integral_add (integrableOn_ofReal_mul_perMode hf (-k))
    (integrableOn_ofReal_mul_perMode hg (-k)), mul_add]

theorem perFourierCoeff_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (c • f) k = (c : ℂ) * perFourierCoeff L₁ L₂ h f k := by
  unfold perFourierCoeff
  have hfun : (fun x ↦ ((c • f) x : ℂ) * perMode L₁ L₂ h (-k) x) =
      fun x ↦ (c : ℂ) * ((f x : ℂ) * perMode L₁ L₂ h (-k) x) := by
    ext x; simp [mul_assoc]
  rw [hfun, integral_const_mul]
  ring

theorem perFourierCoeff_neg_fun (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (-f) k = -perFourierCoeff L₁ L₂ h f k := by
  have h1 : -f = (-1 : ℝ) • f := by ext x; simp
  rw [h1, perFourierCoeff_smul]
  simp

theorem perFourierCoeff_sub {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (f - g) k =
      perFourierCoeff L₁ L₂ h f k - perFourierCoeff L₁ L₂ h g k := by
  rw [sub_eq_add_neg, perFourierCoeff_add hf hg.neg, perFourierCoeff_neg_fun, sub_eq_add_neg]

/-- Real `L²` inner product equals `V ∑' k, (star (f̂ k) * ĝ k).re`. -/
theorem setIntegral_mul_eq_tsum_perFourierCoeff (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    ∫ x in periodicBox L₁ L₂ h, f x * g x =
      boxVolume L₁ L₂ h *
        ∑' k : Mode3, (starRingEnd ℂ (perFourierCoeff L₁ L₂ h f k) *
          perFourierCoeff L₁ L₂ h g k).re := by
  have hs := (hasSum_re_prod_perFourierCoeff hL₁ hL₂ hh hf hg).tsum_eq
  rw [hs, ← mul_assoc, mul_inv_cancel₀ (boxVolume_pos hL₁ hL₂ hh).ne', one_mul]

/-- Smoothness of a finite trigonometric polynomial `fourierPoly`. -/
theorem contDiff_fourierPoly (s : Finset Mode3) (a : Mode3 → ℂ) :
    ContDiff ℝ ∞ (fourierPoly L₁ L₂ h s a) := by
  unfold fourierPoly
  exact Complex.reCLM.contDiff.comp (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_perMode k))

/-- Periodicity of a finite trigonometric polynomial `fourierPoly`. -/
theorem isBoxPeriodic_fourierPoly (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hh : h ≠ 0)
    (s : Finset Mode3) (a : Mode3 → ℂ) :
    IsBoxPeriodic L₁ L₂ h (fourierPoly L₁ L₂ h s a) := by
  have hmode : ∀ k, IsBoxPeriodic L₁ L₂ h (perMode L₁ L₂ h k) := isBoxPeriodic_perMode hL₁ hL₂ hh
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [fourierPoly, (hmode _).1 x]
  · simp [fourierPoly, (hmode _).2.1 x]
  · simp [fourierPoly, (hmode _).2.2 x]

/-- When `s` is negation-invariant and `a (-k) = star (a k)`, `fourierPoly s a x` is real-valued
directly (`((fourierPoly s a x : ℝ) : ℂ) = ∑ k ∈ s, a k * perMode k x`). -/
theorem ofReal_fourierPoly_eq_sum {s : Finset Mode3} (hs : ∀ k ∈ s, -k ∈ s)
    {a : Mode3 → ℂ} (ha : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ((fourierPoly L₁ L₂ h s a x : ℝ) : ℂ) = ∑ k ∈ s, a k * perMode L₁ L₂ h k x := by
  unfold fourierPoly
  have hconj : starRingEnd ℂ (∑ k ∈ s, a k * perMode L₁ L₂ h k x) =
      ∑ k ∈ s, a k * perMode L₁ L₂ h k x := by
    rw [map_sum]
    refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hs k hk) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, hs k hk, neg_neg k⟩) (fun k _ ↦ ?_)
    rw [map_mul, ← ha k, ← perMode_neg]
  exact Complex.conj_eq_iff_re.mp hconj

/-- Fourier coefficients of a Hermitian trigonometric polynomial recover its coefficients. -/
theorem perFourierCoeff_fourierPoly (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {s : Finset Mode3} (hs : ∀ k ∈ s, -k ∈ s)
    {a : Mode3 → ℂ} (ha : ∀ k, a (-k) = starRingEnd ℂ (a k)) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (fourierPoly L₁ L₂ h s a) k = if k ∈ s then a k else 0 := by
  unfold perFourierCoeff
  have hfn : (fun x ↦ ((fourierPoly L₁ L₂ h s a x : ℝ) : ℂ) * perMode L₁ L₂ h (-k) x) =
      fun x ↦ ∑ m ∈ s, a m * (perMode L₁ L₂ h m x * perMode L₁ L₂ h (-k) x) := by
    ext x
    rw [ofReal_fourierPoly_eq_sum hs ha x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _
  rw [hfn, integral_finsetSum s]
  · simp_rw [integral_const_mul, Finset.mul_sum]
    have hterm : ∀ m ∈ s,
        ((boxVolume L₁ L₂ h : ℝ) : ℂ)⁻¹ *
            (a m * ∫ x in periodicBox L₁ L₂ h, perMode L₁ L₂ h m x * perMode L₁ L₂ h (-k) x) =
          if k = m then a m else 0 := fun m _ ↦ by
      rw [mul_left_comm, setIntegral_perMode_mul hL₁ hL₂ hh m k]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k ∈ s
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro hnk; exact absurd hk hnk
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : k ≠ m := fun heq ↦ hk (heq ▸ hm)
      simp [hne]
  · intro m _
    have hcont : Continuous (fun x ↦ a m * (perMode L₁ L₂ h m x * perMode L₁ L₂ h (-k) x)) :=
      continuous_const.mul ((contDiff_perMode m).continuous.mul (contDiff_perMode (-k)).continuous)
    exact hcont.continuousOn.integrableOn_compact (isBounded_periodicBox L₁ L₂ h).isCompact_closure
      |>.mono_set subset_closure

/-- Directional derivative of a finite trigonometric polynomial multiplies each coefficient by
`i ξ_j(k)`. -/
theorem fderiv_fourierPoly_single (s : Finset Mode3) (a : Mode3 → ℂ)
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fourierPoly L₁ L₂ h s a) x (EuclideanSpace.single j (1 : ℝ)) =
      fourierPoly L₁ L₂ h s (fun k ↦ (Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) * a k) x := by
  let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ ∑ k ∈ s, a k * perMode L₁ L₂ h k y
  have hF_fd : HasFDerivAt F
      (∑ k ∈ s, (a k) • fderiv ℝ (perMode L₁ L₂ h k) x) x := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun k _ ↦ ?_
    exact (((contDiff_perMode k).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul
      (a k)
  have hre : HasFDerivAt (fourierPoly L₁ L₂ h s a)
      (Complex.reCLM.comp (∑ k ∈ s, (a k) • fderiv ℝ (perMode L₁ L₂ h k) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hF_fd
  rw [hre.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lineDeriv_perMode]
  unfold fourierPoly
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end FourierAlgebra

end TauCeti.PDE
