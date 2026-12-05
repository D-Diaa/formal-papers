module

public import PaperLib.Analysis.PrimitiveEquations.WeakOperators

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Periodic Box Fourier Analysis

Fourier analysis on symmetric periodic boxes $\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$:
frequencies, exponential characters, Parseval identities, Hermitian symmetry, vertical parity,
uniqueness, orthogonality, and Fourier convolution.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Box periods, frequencies, characters, and Parseval identities -/

section BoxFourier

/-- Period lengths $(L_1, L_2, 2h)$ of `periodicBox L₁ L₂ h`. -/
def perBoxPeriod (L₁ L₂ h : ℝ) : Fin 3 → ℝ := ![L₁, L₂, 2 * h]

/-- Lebesgue volume $L_1 L_2 (2h)$ of `periodicBox L₁ L₂ h`. -/
def boxVol (L₁ L₂ h : ℝ) : ℝ := L₁ * L₂ * (2 * h)

/-- Angular frequency vector $\omega_j(k) = 2\pi k_j / P_j$ on `periodicBox L₁ L₂ h`. -/
def freqVec (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) : ℝ :=
  2 * Real.pi * (k j : ℝ) / perBoxPeriod L₁ L₂ h j

/-- Squared Euclidean frequency norm $|\omega(k)|^2 = \sum_{j=0}^2 \omega_j(k)^2$. -/
def freqSq (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) : ℝ :=
  ∑ j : Fin 3, freqVec L₁ L₂ h k j ^ 2

/-- Periodic $H^m$ Fourier weight $w_m(k) = (1 + |\omega(k)|^2)^m$. -/
def sobolevWeight (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) : ℝ :=
  (1 + freqSq L₁ L₂ h k) ^ m

/-- Vertical frequency reflection $(k_0, k_1, k_2) \mapsto (k_0, k_1, -k_2)$. -/
def flipZ (k : Fin 3 → ℤ) : Fin 3 → ℤ := ![k 0, k 1, -k 2]

/-- Complex exponential character $e_k(x) = \exp(i \sum_j \omega_j(k) x_j)$ on $\mathbb{R}^3$. -/
def boxChar (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, (freqVec L₁ L₂ h k j * x j : ℝ))

/-- Complex Fourier coefficient $\hat f(k) = |\Omega|^{-1} \int_\Omega \overline{e_k(x)} f(x)\,dx$
for a complex-valued function $f$ on $\mathbb{R}^3$. -/
def boxFourierCoeffC (L₁ L₂ h : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (k : Fin 3 → ℤ) : ℂ :=
  (boxVol L₁ L₂ h : ℂ)⁻¹ *
    ∫ x in periodicBox L₁ L₂ h, starRingEnd ℂ (boxChar L₁ L₂ h k x) * f x

/-- Complex Fourier coefficient $\hat f(k)$ of a real-valued function $f$. -/
def boxFourierCoeff (L₁ L₂ h : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 3 → ℤ) : ℂ :=
  boxFourierCoeffC L₁ L₂ h (fun x ↦ (f x : ℂ)) k

@[simp] theorem perBoxPeriod_zero (L₁ L₂ h : ℝ) : perBoxPeriod L₁ L₂ h 0 = L₁ := rfl

@[simp] theorem perBoxPeriod_one (L₁ L₂ h : ℝ) : perBoxPeriod L₁ L₂ h 1 = L₂ := rfl

@[simp] theorem perBoxPeriod_two (L₁ L₂ h : ℝ) : perBoxPeriod L₁ L₂ h 2 = 2 * h := rfl

theorem boxVol_def (L₁ L₂ h : ℝ) : boxVol L₁ L₂ h = L₁ * L₂ * (2 * h) := rfl

theorem freqVec_def (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) :
    freqVec L₁ L₂ h k j = 2 * Real.pi * (k j : ℝ) / perBoxPeriod L₁ L₂ h j := rfl

theorem freqSq_def (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    freqSq L₁ L₂ h k = ∑ j : Fin 3, freqVec L₁ L₂ h k j ^ 2 := rfl

theorem sobolevWeight_def (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) :
    sobolevWeight L₁ L₂ h m k = (1 + freqSq L₁ L₂ h k) ^ m := rfl

theorem flipZ_def (k : Fin 3 → ℤ) : flipZ k = ![k 0, k 1, -k 2] := rfl

theorem boxChar_def (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h k x =
      Complex.exp (Complex.I * ∑ j : Fin 3, (freqVec L₁ L₂ h k j * x j : ℝ)) := rfl

theorem boxFourierCoeffC_def (L₁ L₂ h : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (k : Fin 3 → ℤ) :
    boxFourierCoeffC L₁ L₂ h f k =
      (boxVol L₁ L₂ h : ℂ)⁻¹ *
        ∫ x in periodicBox L₁ L₂ h, starRingEnd ℂ (boxChar L₁ L₂ h k x) * f x := rfl

theorem boxFourierCoeff_def (L₁ L₂ h : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h f k =
      boxFourierCoeffC L₁ L₂ h (fun x ↦ (f x : ℂ)) k := rfl

theorem perBoxPeriod_pos {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (j : Fin 3) :
    0 < perBoxPeriod L₁ L₂ h j := by
  fin_cases j <;> simp [perBoxPeriod] <;> linarith

theorem boxVol_pos {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    0 < boxVol L₁ L₂ h := by
  unfold boxVol; positivity

theorem boxVol_eq_prod_boxPeriod (L₁ L₂ h : ℝ) :
    boxVol L₁ L₂ h = ∏ j : Fin 3, perBoxPeriod L₁ L₂ h j := by
  simp [boxVol, perBoxPeriod, Fin.prod_univ_three, mul_assoc]

@[simp] theorem freqVec_zero (L₁ L₂ h : ℝ) (j : Fin 3) : freqVec L₁ L₂ h 0 j = 0 := by
  simp [freqVec]

@[simp] theorem freqVec_neg (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) :
    freqVec L₁ L₂ h (-k) j = -freqVec L₁ L₂ h k j := by
  simp [freqVec, neg_div]

theorem freqVec_add (L₁ L₂ h : ℝ) (k l : Fin 3 → ℤ) (j : Fin 3) :
    freqVec L₁ L₂ h (k + l) j = freqVec L₁ L₂ h k j + freqVec L₁ L₂ h l j := by
  simp only [freqVec, Pi.add_apply, Int.cast_add]; ring

theorem freqSq_nonneg (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) : 0 ≤ freqSq L₁ L₂ h k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem freqSq_zero (L₁ L₂ h : ℝ) : freqSq L₁ L₂ h 0 = 0 := by
  simp [freqSq]

@[simp] theorem freqSq_neg (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    freqSq L₁ L₂ h (-k) = freqSq L₁ L₂ h k := by
  simp [freqSq]

theorem one_le_sobolevWeight (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) :
    1 ≤ sobolevWeight L₁ L₂ h m k :=
  one_le_pow₀ (by linarith [freqSq_nonneg L₁ L₂ h k])

theorem sobolevWeight_pos (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) :
    0 < sobolevWeight L₁ L₂ h m k :=
  lt_of_lt_of_le zero_lt_one (one_le_sobolevWeight L₁ L₂ h m k)

@[simp] theorem sobolevWeight_zero (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    sobolevWeight L₁ L₂ h 0 k = 1 := by
  simp [sobolevWeight]

@[simp] theorem sobolevWeight_neg (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) :
    sobolevWeight L₁ L₂ h m (-k) = sobolevWeight L₁ L₂ h m k := by
  simp [sobolevWeight]

theorem sobolevWeight_mono {L₁ L₂ h : ℝ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (k : Fin 3 → ℤ) :
    sobolevWeight L₁ L₂ h m₁ k ≤ sobolevWeight L₁ L₂ h m₂ k :=
  pow_le_pow_right₀ (by linarith [freqSq_nonneg L₁ L₂ h k]) hm

theorem sobolevWeight_succ (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) :
    sobolevWeight L₁ L₂ h (m + 1) k =
      sobolevWeight L₁ L₂ h m k +
        ∑ j : Fin 3, freqVec L₁ L₂ h k j ^ 2 * sobolevWeight L₁ L₂ h m k := by
  simp only [sobolevWeight, pow_succ', freqSq, add_mul, one_mul, Finset.sum_mul]

theorem freqVec_sq_mul_sobolevWeight_le (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) (j : Fin 3) :
    freqVec L₁ L₂ h k j ^ 2 * sobolevWeight L₁ L₂ h m k ≤ sobolevWeight L₁ L₂ h (m + 1) k := by
  rw [sobolevWeight_succ]
  have h1 : 0 ≤ sobolevWeight L₁ L₂ h m k := (sobolevWeight_pos L₁ L₂ h m k).le
  have h2 : freqVec L₁ L₂ h k j ^ 2 * sobolevWeight L₁ L₂ h m k ≤
      ∑ i : Fin 3, freqVec L₁ L₂ h k i ^ 2 * sobolevWeight L₁ L₂ h m k :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg _) h1) (Finset.mem_univ j)
  linarith

@[simp] theorem flipZ_zero_apply (k : Fin 3 → ℤ) : flipZ k 0 = k 0 := rfl

@[simp] theorem flipZ_one_apply (k : Fin 3 → ℤ) : flipZ k 1 = k 1 := rfl

@[simp] theorem flipZ_two_apply (k : Fin 3 → ℤ) : flipZ k 2 = -k 2 := rfl

@[simp] theorem flipZ_flipZ (k : Fin 3 → ℤ) : flipZ (flipZ k) = k := by
  ext j; fin_cases j <;> simp [flipZ]

@[simp] theorem flipZ_neg (k : Fin 3 → ℤ) : flipZ (-k) = -flipZ k := by
  ext j; fin_cases j <;> simp [flipZ]

@[simp] theorem flipZ_add (k l : Fin 3 → ℤ) : flipZ (k + l) = flipZ k + flipZ l := by
  ext j; fin_cases j <;> simp [flipZ]; ring

@[simp] theorem flipZ_sub (k l : Fin 3 → ℤ) : flipZ (k - l) = flipZ k - flipZ l := by
  ext j; fin_cases j <;> simp [flipZ]; ring

theorem freqVec_flipZ (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) :
    freqVec L₁ L₂ h (flipZ k) j = if j = 2 then -freqVec L₁ L₂ h k 2 else freqVec L₁ L₂ h k j := by
  fin_cases j <;> simp [freqVec, flipZ, neg_div]

@[simp] theorem freqSq_flipZ (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    freqSq L₁ L₂ h (flipZ k) = freqSq L₁ L₂ h k := by
  simp only [freqSq, Fin.sum_univ_three, freqVec_flipZ]; simp

@[simp] theorem sobolevWeight_flipZ (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) :
    sobolevWeight L₁ L₂ h m (flipZ k) = sobolevWeight L₁ L₂ h m k := by
  simp [sobolevWeight]

@[simp] theorem boxChar_zero (L₁ L₂ h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h 0 x = 1 := by
  simp [boxChar]

theorem boxChar_neg (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h (-k) x = starRingEnd ℂ (boxChar L₁ L₂ h k x) := by
  simp only [boxChar, freqVec_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

theorem boxChar_add (L₁ L₂ h : ℝ) (k l : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h (k + l) x = boxChar L₁ L₂ h k x * boxChar L₁ L₂ h l x := by
  simp only [boxChar, freqVec_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_add, mul_add,
    Complex.exp_add]

theorem boxChar_apply_add (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (x y : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h k (x + y) = boxChar L₁ L₂ h k x * boxChar L₁ L₂ h k y := by
  simp only [boxChar, PiLp.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add,
    Complex.exp_add]

theorem boxChar_vertReflect (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h k (vertReflect x) = boxChar L₁ L₂ h (flipZ k) x := by
  simp only [boxChar, Fin.sum_univ_three, vertReflect_apply_zero, vertReflect_apply_one,
    vertReflect_apply_two, freqVec_flipZ]
  simp [mul_neg, neg_mul]

theorem norm_boxChar (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖boxChar L₁ L₂ h k x‖ = 1 := by
  rw [boxChar, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma boxChar_shift_eq_one {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (k : Fin 3 → ℤ) (j : Fin 3) :
    boxChar L₁ L₂ h k (EuclideanSpace.single j (perBoxPeriod L₁ L₂ h j)) = 1 := by
  simp only [boxChar]
  have hsum : (∑ i : Fin 3, freqVec L₁ L₂ h k i *
      (EuclideanSpace.single j (perBoxPeriod L₁ L₂ h j) : EuclideanSpace ℝ (Fin 3)) i) =
      2 * Real.pi * (k j : ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, freqVec]
      exact div_mul_cancel₀ _ (perBoxPeriod_pos hL₁ hL₂ hh j).ne'
    · intro i _ hij
      simp [EuclideanSpace.single, hij]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  rw [hsum]
  have hcast : Complex.I * ((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) =
      (k j : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hcast, Complex.exp_int_mul_two_pi_mul_I]

theorem isBoxPeriodic_boxChar {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (k : Fin 3 → ℤ) : IsBoxPeriodic L₁ L₂ h (boxChar L₁ L₂ h k) := by
  rw [isBoxPeriodic_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h0 := boxChar_shift_eq_one hL₁ hL₂ hh k 0
    simp only [perBoxPeriod_zero] at h0
    rw [boxChar_apply_add, h0, mul_one]
  · have h1 := boxChar_shift_eq_one hL₁ hL₂ hh k 1
    simp only [perBoxPeriod_one] at h1
    rw [boxChar_apply_add, h1, mul_one]
  · have h2 := boxChar_shift_eq_one hL₁ hL₂ hh k 2
    simp only [perBoxPeriod_two] at h2
    rw [boxChar_apply_add, h2, mul_one]

private def boxCharPhaseCLM (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp
    (∑ i : Fin 3, freqVec L₁ L₂ h k i • EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma boxChar_eq_exp_phase (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h k x = Complex.exp (boxCharPhaseCLM L₁ L₂ h k x) := by
  simp only [boxChar, boxCharPhaseCLM, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    Complex.ofRealCLM_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

theorem contDiff_boxChar (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (boxChar L₁ L₂ h k) := by
  have hfun : boxChar L₁ L₂ h k = fun x ↦ Complex.exp (boxCharPhaseCLM L₁ L₂ h k x) :=
    funext (boxChar_eq_exp_phase L₁ L₂ h k)
  rw [hfun]
  exact (Complex.contDiff_exp.restrict_scalars (𝕜' := ℂ) ℝ).comp
    (boxCharPhaseCLM L₁ L₂ h k).contDiff

theorem fderiv_boxChar (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    fderiv ℝ (boxChar L₁ L₂ h k) x (EuclideanSpace.single j (1 : ℝ)) =
      (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) * boxChar L₁ L₂ h k x := by
  have hfun : boxChar L₁ L₂ h k = Complex.exp ∘ ⇑(boxCharPhaseCLM L₁ L₂ h k) :=
    funext (boxChar_eq_exp_phase L₁ L₂ h k)
  rw [hfun]
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (boxCharPhaseCLM L₁ L₂ h k x)))
        |>.restrictScalars ℝ) (boxCharPhaseCLM L₁ L₂ h k x) :=
    (Complex.hasDerivAt_exp (boxCharPhaseCLM L₁ L₂ h k x)).hasFDerivAt.restrictScalars ℝ
  have hderiv := hexp.comp x (boxCharPhaseCLM L₁ L₂ h k).hasFDerivAt
  rw [hderiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hL : boxCharPhaseCLM L₁ L₂ h k (EuclideanSpace.single j (1 : ℝ)) =
      Complex.I * (freqVec L₁ L₂ h k j : ℂ) := by
    simp only [boxCharPhaseCLM, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
      Complex.ofRealCLM_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    have hsum : (∑ i : Fin 3, freqVec L₁ L₂ h k i *
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) i) =
        freqVec L₁ L₂ h k j := by
      rw [Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hij; simp [EuclideanSpace.single, hij]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    rw [hsum]
  rw [hL, Function.comp_apply, mul_comm]

private def unitOrigin : Fin 3 → ℝ := ![0, 0, -(1 / 2 : ℝ)]

private def boxFromTorus (L₁ L₂ h : ℝ) (t : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j ↦ perBoxPeriod L₁ L₂ h j * t j)

private def torusToBox (L₁ L₂ h : ℝ) (τ : UnitAddTorus (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  boxFromTorus L₁ L₂ h (UnitAddTorus.measurableEquivPiIoc unitOrigin τ).1

private def periodicBoxIoc (L₁ L₂ h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Ioc 0 L₁ ∧ x 1 ∈ Ioc 0 L₂ ∧ x 2 ∈ Ioc (-h) h}

private lemma boxChar_torusToBox {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (k : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)) :
    boxChar L₁ L₂ h k (torusToBox L₁ L₂ h τ) = UnitAddTorus.mFourier k τ := by
  set t := (UnitAddTorus.measurableEquivPiIoc unitOrigin τ).1 with ht_def
  have ht : (fun j : Fin 3 ↦ (t j : UnitAddCircle)) = τ := by
    change (UnitAddTorus.measurableEquivPiIoc unitOrigin).symm
      (UnitAddTorus.measurableEquivPiIoc unitOrigin τ) = τ
    exact (UnitAddTorus.measurableEquivPiIoc unitOrigin).symm_apply_apply τ
  conv_rhs => rw [← ht]
  simp only [torusToBox, ← ht_def, boxFromTorus, boxChar, UnitAddTorus.mFourier,
    ContinuousMap.coe_mk, WithLp.ofLp_toLp, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourier_coe_apply]
  have hp : (perBoxPeriod L₁ L₂ h j : ℂ) ≠ 0 := by
    exact_mod_cast (perBoxPeriod_pos hL₁ hL₂ hh j).ne'
  congr 1
  simp only [freqVec, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, Complex.ofReal_one, div_one]
  field_simp [hp]

private lemma measurePreserving_boxFromTorus {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) :
    MeasurePreserving (boxFromTorus L₁ L₂ h)
      (ENNReal.ofReal (boxVol L₁ L₂ h) • (volume : Measure (Fin 3 → ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have h1d (j : Fin 3) :
      MeasurePreserving (fun s : ℝ ↦ perBoxPeriod L₁ L₂ h j * s)
        ((perBoxPeriod L₁ L₂ h j).toNNReal • (volume : Measure ℝ))
        (volume : Measure ℝ) := by
    refine ⟨measurable_const_mul _, ?_⟩
    have hp := perBoxPeriod_pos hL₁ hL₂ hh j
    have hmap : Measure.map (fun s : ℝ ↦ perBoxPeriod L₁ L₂ h j * s) (volume : Measure ℝ) =
        ENNReal.ofReal |perBoxPeriod L₁ L₂ h j|⁻¹ • (volume : Measure ℝ) := by
      simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_inv] using
        Measure.map_addHaar_smul (volume : Measure ℝ) hp.ne'
    have hcoe : ((perBoxPeriod L₁ L₂ h j).toNNReal : ℝ≥0∞) =
        ENNReal.ofReal (perBoxPeriod L₁ L₂ h j) := rfl
    rw [ENNReal.smul_def, Measure.map_smul, hmap, smul_smul, abs_of_pos hp, hcoe,
      ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]
    exact (measurable_const_mul _).aemeasurable
  have hpi := measurePreserving_pi
    (fun j : Fin 3 ↦ (perBoxPeriod L₁ L₂ h j).toNNReal • (volume : Measure ℝ))
    (fun _ : Fin 3 ↦ (volume : Measure ℝ)) h1d
  have hprod : Measure.pi (fun j : Fin 3 ↦ (perBoxPeriod L₁ L₂ h j).toNNReal •
      (volume : Measure ℝ)) =
      ENNReal.ofReal (boxVol L₁ L₂ h) • (volume : Measure (Fin 3 → ℝ)) := by
    refine Measure.pi_eq
      (μ := fun j : Fin 3 ↦ (perBoxPeriod L₁ L₂ h j).toNNReal • (volume : Measure ℝ))
      fun s hs ↦ ?_
    change ENNReal.ofReal (boxVol L₁ L₂ h) *
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi s) = _
    rw [Measure.pi_pi, boxVol_eq_prod_boxPeriod,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (perBoxPeriod_pos hL₁ hL₂ hh j).le,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    rfl
  rw [hprod] at hpi
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp hpi

private lemma measurableEmbedding_boxFromTorus {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) : MeasurableEmbedding (boxFromTorus L₁ L₂ h) := by
  let e1 : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    Homeomorph.piCongrRight fun j ↦
      Homeomorph.mulLeft₀ (perBoxPeriod L₁ L₂ h j) (perBoxPeriod_pos hL₁ hL₂ hh j).ne'
  let e2 : (Fin 3 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := WithLp.toLp 2
      invFun := WithLp.ofLp
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)
      continuous_invFun := PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ) }
  exact (e1.trans e2).measurableEmbedding

private lemma periodicBoxIoc_ae_eq_periodicBox (L₁ L₂ h : ℝ) :
    (periodicBoxIoc L₁ L₂ h : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume] periodicBox L₁ L₂ h := by
  let S_ioc : Fin 3 → Set ℝ := ![Ioc 0 L₁, Ioc 0 L₂, Ioc (-h) h]
  let S_ioo : Fin 3 → Set ℝ := ![Ioo 0 L₁, Ioo 0 L₂, Ioo (-h) h]
  have hpre : periodicBoxIoc L₁ L₂ h = WithLp.ofLp ⁻¹' Set.univ.pi S_ioc := by
    ext x
    simp only [periodicBoxIoc, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ j; fin_cases j <;> assumption
    · intro hj; exact ⟨hj 0, hj 1, hj 2⟩
  have hpre2 : periodicBox L₁ L₂ h = WithLp.ofLp ⁻¹' Set.univ.pi S_ioo := by
    ext x
    simp only [mem_periodicBox, mem_preimage, mem_univ_pi]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ j; fin_cases j <;> assumption
    · intro hj; exact ⟨⟨hj 0, hj 1⟩, hj 2⟩
  rw [hpre, hpre2]
  have hpi : (Set.univ.pi S_ioc : Set (Fin 3 → ℝ)) =ᵐ[volume] Set.univ.pi S_ioo := by
    have hdiff : volume (Set.univ.pi S_ioc \ Set.univ.pi S_ioo) = 0 := by
      have hsub : Set.univ.pi S_ioc \ Set.univ.pi S_ioo ⊆
          ⋃ j : Fin 3, {t : Fin 3 → ℝ | t j = ![L₁, L₂, h] j} := by
        intro t ⟨ht1, ht2⟩
        simp only [mem_iUnion, mem_ofPred_eq]
        by_contra hne; push Not at hne
        apply ht2
        intro j _
        have hj := ht1 j (mem_univ j)
        have hnej := hne j
        fin_cases j
        · exact ⟨hj.1, lt_of_le_of_ne hj.2 hnej⟩
        · exact ⟨hj.1, lt_of_le_of_ne hj.2 hnej⟩
        · exact ⟨hj.1, lt_of_le_of_ne hj.2 hnej⟩
      refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
      have hcoord : {t : Fin 3 → ℝ | t j = ![L₁, L₂, h] j} =
          Set.univ.pi (fun i ↦ if i = j then {![L₁, L₂, h] j} else Set.univ) := by
        ext t; simp
      rw [hcoord]
      change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = 0
      rw [Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hsub2 : Set.univ.pi S_ioo ⊆ Set.univ.pi S_ioc :=
      Set.pi_mono fun j _ ↦ by fin_cases j <;> exact Ioo_subset_Ioc_self
    exact ae_eq_set.mpr ⟨hdiff, by rw [sdiff_eq_empty.mpr hsub2, measure_empty]⟩
  exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.preimage_ae_eq hpi

private lemma boxFromTorus_image_unitBox {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    boxFromTorus L₁ L₂ h '' {t : Fin 3 → ℝ | ∀ j, t j ∈ Ioc (unitOrigin j) (unitOrigin j + 1)} =
      periodicBoxIoc L₁ L₂ h := by
  ext x
  simp only [mem_image, mem_ofPred_eq, periodicBoxIoc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h0 : 0 < t 0 ∧ t 0 ≤ 1 := by simpa [unitOrigin] using ht 0
    have h1 : 0 < t 1 ∧ t 1 ≤ 1 := by simpa [unitOrigin] using ht 1
    have h2 : -(1 / 2 : ℝ) < t 2 ∧ t 2 ≤ -(1 / 2 : ℝ) + 1 := by simpa [unitOrigin] using ht 2
    have hx0 : boxFromTorus L₁ L₂ h t 0 = L₁ * t 0 := rfl
    have hx1 : boxFromTorus L₁ L₂ h t 1 = L₂ * t 1 := rfl
    have hx2 : boxFromTorus L₁ L₂ h t 2 = 2 * h * t 2 := rfl
    rw [hx0, hx1, hx2]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩⟩
    refine ⟨fun j ↦ x j / perBoxPeriod L₁ L₂ h j, fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change x 0 / L₁ ∈ Ioc (0 : ℝ) (0 + 1)
        rw [zero_add]
        exact ⟨div_pos hx0a hL₁, (div_le_one hL₁).mpr hx0b⟩
      · change x 1 / L₂ ∈ Ioc (0 : ℝ) (0 + 1)
        rw [zero_add]
        exact ⟨div_pos hx1a hL₂, (div_le_one hL₂).mpr hx1b⟩
      · change x 2 / (2 * h) ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
        have h2h : 0 < 2 * h := by positivity
        exact ⟨by rw [lt_div_iff₀ h2h]; linarith, by rw [div_le_iff₀ h2h]; linarith⟩
    · ext j
      simp only [boxFromTorus, WithLp.ofLp_toLp]
      exact mul_div_cancel₀ _ (perBoxPeriod_pos hL₁ hL₂ hh j).ne'

private local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private lemma measurableEmbedding_torusToBox {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) : MeasurableEmbedding (torusToBox L₁ L₂ h) := by
  have hU_meas : MeasurableSet
      {t : Fin 3 → ℝ | ∀ j, t j ∈ Ioc (unitOrigin j) (unitOrigin j + 1)} :=
    MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  exact ((measurableEmbedding_boxFromTorus hL₁ hL₂ hh).comp
    (MeasurableEmbedding.subtype_coe hU_meas)).comp
    (UnitAddTorus.measurableEquivPiIoc unitOrigin).measurableEmbedding

private lemma measurePreserving_torusToBox {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) :
    MeasurePreserving (torusToBox L₁ L₂ h)
      (ENNReal.ofReal (boxVol L₁ L₂ h) • (volume : Measure (UnitAddTorus (Fin 3))))
      (volume.restrict (periodicBox L₁ L₂ h)) := by
  have hmp1 := UnitAddTorus.measurePreserving_equivPiIoc unitOrigin
  have hmp1_smul : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc unitOrigin)
      (ENNReal.ofReal (boxVol L₁ L₂ h) • (volume : Measure (UnitAddTorus (Fin 3))))
      (ENNReal.ofReal (boxVol L₁ L₂ h) •
        Measure.comap Subtype.val (volume : Measure (Fin 3 → ℝ))) :=
    ⟨hmp1.measurable, by
      rw [Measure.map_smul, hmp1.map_eq]; exact hmp1.measurable.aemeasurable⟩
  set U : Set (Fin 3 → ℝ) := {t : Fin 3 → ℝ | ∀ j, t j ∈ Ioc (unitOrigin j) (unitOrigin j + 1)}
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hmp2 : MeasurePreserving (Subtype.val : U → Fin 3 → ℝ)
      (ENNReal.ofReal (boxVol L₁ L₂ h) •
        Measure.comap Subtype.val (volume : Measure (Fin 3 → ℝ)))
      (ENNReal.ofReal (boxVol L₁ L₂ h) • (volume : Measure (Fin 3 → ℝ)).restrict U) :=
    ⟨measurable_subtype_coe, by
      rw [Measure.map_smul, map_comap_subtype_coe hU_meas volume]
      exact measurable_subtype_coe.aemeasurable⟩
  have hmp3 := (measurePreserving_boxFromTorus hL₁ hL₂ hh).restrict_image_emb
    (measurableEmbedding_boxFromTorus hL₁ hL₂ hh) U
  rw [Measure.restrict_smul, boxFromTorus_image_unitBox hL₁ hL₂ hh,
    Measure.restrict_congr_set (periodicBoxIoc_ae_eq_periodicBox L₁ L₂ h)] at hmp3
  exact (hmp3.comp hmp2).comp hmp1_smul

private lemma setIntegral_periodicBox_eq_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (f : EuclideanSpace ℝ (Fin 3) → E) :
    ∫ x in periodicBox L₁ L₂ h, f x =
      boxVol L₁ L₂ h • ∫ τ : UnitAddTorus (Fin 3), f (torusToBox L₁ L₂ h τ) := by
  have hmp := measurePreserving_torusToBox hL₁ hL₂ hh
  have heq := (hmp.integral_comp (measurableEmbedding_torusToBox hL₁ hL₂ hh) f).symm
  rw [heq, integral_smul_measure, ENNReal.toReal_ofReal (boxVol_pos hL₁ hL₂ hh).le]

private lemma memLp_comp_torusToBox {E : Type*} [NormedAddCommGroup E]
    {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    MemLp (f ∘ torusToBox L₁ L₂ h) 2 (volume : Measure (UnitAddTorus (Fin 3))) := by
  have h1 := hf.comp_measurePreserving (measurePreserving_torusToBox hL₁ hL₂ hh)
  have hvol : ENNReal.ofReal (boxVol L₁ L₂ h) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (boxVol_pos hL₁ hL₂ hh)).ne'
  have hinv : (ENNReal.ofReal (boxVol L₁ L₂ h))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hvol
  simpa [smul_smul, ENNReal.inv_mul_cancel hvol ENNReal.ofReal_ne_top] using h1.smul_measure hinv

private lemma boxFourierCoeffC_eq_mFourierCoeff {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (k : Fin 3 → ℤ) :
    boxFourierCoeffC L₁ L₂ h f k = UnitAddTorus.mFourierCoeff (f ∘ torusToBox L₁ L₂ h) k := by
  unfold boxFourierCoeffC UnitAddTorus.mFourierCoeff
  rw [setIntegral_periodicBox_eq_torus hL₁ hL₂ hh, Complex.real_smul, ← mul_assoc]
  have hvol : (boxVol L₁ L₂ h : ℂ) ≠ 0 := by exact_mod_cast (boxVol_pos hL₁ hL₂ hh).ne'
  rw [inv_mul_cancel₀ hvol, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [Function.comp_apply, boxChar_torusToBox hL₁ hL₂ hh, UnitAddTorus.mFourier_neg,
    smul_eq_mul]

/-- Parseval identity for complex inner products on `periodicBox L₁ L₂ h`. -/
theorem hasSum_inner_boxFourierCoeffC {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasSum (fun k ↦ starRingEnd ℂ (boxFourierCoeffC L₁ L₂ h f k) * boxFourierCoeffC L₁ L₂ h g k)
      ((boxVol L₁ L₂ h : ℂ)⁻¹ *
        ∫ x in periodicBox L₁ L₂ h, starRingEnd ℂ (f x) * g x) := by
  have hfT := memLp_comp_torusToBox hL₁ hL₂ hh hf
  have hgT := memLp_comp_torusToBox hL₁ hL₂ hh hg
  have hparseval := UnitAddTorus.hasSum_prod_mFourierCoeff (hfT.toLp _) (hgT.toLp _)
  have hcoeff_f (k : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff (hfT.toLp _) k = boxFourierCoeffC L₁ L₂ h f k := by
    rw [boxFourierCoeffC_eq_mFourierCoeff hL₁ hL₂ hh]
    exact integral_congr_ae (hfT.coeFn_toLp.mono fun τ hτ ↦ by simp [hτ])
  have hcoeff_g (k : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff (hgT.toLp _) k = boxFourierCoeffC L₁ L₂ h g k := by
    rw [boxFourierCoeffC_eq_mFourierCoeff hL₁ hL₂ hh]
    exact integral_congr_ae (hgT.coeFn_toLp.mono fun τ hτ ↦ by simp [hτ])
  have hrhs : (∫ τ : UnitAddTorus (Fin 3),
      starRingEnd ℂ (hfT.toLp _ τ) * hgT.toLp _ τ) =
      (boxVol L₁ L₂ h : ℂ)⁻¹ * ∫ x in periodicBox L₁ L₂ h, starRingEnd ℂ (f x) * g x := by
    rw [setIntegral_periodicBox_eq_torus hL₁ hL₂ hh, Complex.real_smul, ← mul_assoc]
    have hvol : (boxVol L₁ L₂ h : ℂ) ≠ 0 := by exact_mod_cast (boxVol_pos hL₁ hL₂ hh).ne'
    rw [inv_mul_cancel₀ hvol, one_mul]
    exact integral_congr_ae ((hfT.coeFn_toLp.and hgT.coeFn_toLp).mono fun τ ⟨h1, h2⟩ ↦ by
      simp [h1, h2])
  simpa only [hcoeff_f, hcoeff_g, hrhs] using hparseval

/-- Parseval identity for $L^2(\Omega)$ norms of complex-valued functions. -/
theorem hasSum_sq_boxFourierCoeffC {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasSum (fun k ↦ ‖boxFourierCoeffC L₁ L₂ h f k‖ ^ 2)
      ((boxVol L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, ‖f x‖ ^ 2) := by
  have hfT := memLp_comp_torusToBox hL₁ hL₂ hh hf
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (hfT.toLp _)
  have hcoeff_f (k : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff (hfT.toLp _) k = boxFourierCoeffC L₁ L₂ h f k := by
    rw [boxFourierCoeffC_eq_mFourierCoeff hL₁ hL₂ hh]
    exact integral_congr_ae (hfT.coeFn_toLp.mono fun τ hτ ↦ by simp [hτ])
  have hrhs : (∫ τ : UnitAddTorus (Fin 3), ‖hfT.toLp _ τ‖ ^ 2) =
      (boxVol L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, ‖f x‖ ^ 2 := by
    rw [setIntegral_periodicBox_eq_torus hL₁ hL₂ hh, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (boxVol_pos hL₁ hL₂ hh).ne', one_mul]
    exact integral_congr_ae (hfT.coeFn_toLp.mono fun τ hτ ↦ by simp [hτ])
  simpa only [hcoeff_f, hrhs] using hparseval

private lemma memLp_ofReal {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
  hf.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Parseval identity for $L^2(\Omega)$ norms of real-valued functions. -/
theorem hasSum_sq_boxFourierCoeff {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasSum (fun k ↦ ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2)
      ((boxVol L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x ^ 2) := by
  simpa only [boxFourierCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    hasSum_sq_boxFourierCoeffC hL₁ hL₂ hh (memLp_ofReal hf)

/-- Parseval identity for real inner products on `periodicBox L₁ L₂ h`. -/
theorem hasSum_inner_boxFourierCoeff {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) :
    HasSum (fun k ↦ (starRingEnd ℂ (boxFourierCoeff L₁ L₂ h f k) *
        boxFourierCoeff L₁ L₂ h g k).re)
      ((boxVol L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x * g x) := by
  have hC := hasSum_inner_boxFourierCoeffC hL₁ hL₂ hh (memLp_ofReal hf) (memLp_ofReal hg)
  have hre := Complex.reCLM.hasSum hC
  have hrhs : Complex.reCLM ((boxVol L₁ L₂ h : ℂ)⁻¹ *
      ∫ x in periodicBox L₁ L₂ h, starRingEnd ℂ (f x : ℂ) * (g x : ℂ)) =
      (boxVol L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, f x * g x := by
    have hcast : (∫ x in periodicBox L₁ L₂ h, starRingEnd ℂ (f x : ℂ) * (g x : ℂ)) =
        ((∫ x in periodicBox L₁ L₂ h, f x * g x : ℝ) : ℂ) := by
      simp_rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact integral_ofReal
    rw [hcast]
    simp only [Complex.reCLM_apply, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [boxFourierCoeff, Complex.reCLM_apply, hrhs] using hre

theorem boxFourierCoeffC_congr_ae {L₁ L₂ h : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hfg : f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g) (k : Fin 3 → ℤ) :
    boxFourierCoeffC L₁ L₂ h f k = boxFourierCoeffC L₁ L₂ h g k := by
  unfold boxFourierCoeffC
  congr 1
  exact integral_congr_ae (hfg.mono fun x hx ↦ by dsimp only; rw [hx])

theorem boxFourierCoeff_congr_ae {L₁ L₂ h : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfg : f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h f k = boxFourierCoeff L₁ L₂ h g k :=
  boxFourierCoeffC_congr_ae (hfg.mono fun _ hx ↦ by rw [hx]) k

theorem boxFourierCoeff_add {L₁ L₂ h : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IntegrableOn f (periodicBox L₁ L₂ h) volume)
    (hg : IntegrableOn g (periodicBox L₁ L₂ h) volume) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h (f + g) k =
      boxFourierCoeff L₁ L₂ h f k + boxFourierCoeff L₁ L₂ h g k := by
  have hint (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      IntegrableOn (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) * (u x : ℂ))
        (periodicBox L₁ L₂ h) volume := by
    have hcont : Continuous fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) :=
      Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous
    refine ((Complex.ofRealCLM.integrable_comp hu).norm).mono'
      (hcont.aestronglyMeasurable.mul (Complex.ofRealCLM.integrable_comp hu).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [norm_boxChar]
  unfold boxFourierCoeff boxFourierCoeffC
  simp_rw [Pi.add_apply, Complex.ofReal_add, mul_add]
  rw [integral_add (hint f hf) (hint g hg), mul_add]

theorem boxFourierCoeff_smul {L₁ L₂ h : ℝ} (c : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h (c • f) k = (c : ℂ) * boxFourierCoeff L₁ L₂ h f k := by
  unfold boxFourierCoeff boxFourierCoeffC
  simp_rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hmul : (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) * ((c : ℂ) * (f x : ℂ))) =
      fun x ↦ (c : ℂ) * (starRingEnd ℂ (boxChar L₁ L₂ h k x) * (f x : ℂ)) :=
    funext fun _ ↦ by ring
  rw [hmul, integral_const_mul]; ring

theorem boxFourierCoeff_sub {L₁ L₂ h : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IntegrableOn f (periodicBox L₁ L₂ h) volume)
    (hg : IntegrableOn g (periodicBox L₁ L₂ h) volume) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h (f - g) k =
      boxFourierCoeff L₁ L₂ h f k - boxFourierCoeff L₁ L₂ h g k := by
  rw [sub_eq_add_neg, show -g = (-1 : ℝ) • g by ext x; simp,
    boxFourierCoeff_add hf (hg.smul (-1)), boxFourierCoeff_smul]
  push_cast; ring

theorem boxFourierCoeff_zero (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h 0 k = 0 := by
  simp [boxFourierCoeff, boxFourierCoeffC]

/-- Hermitian symmetry $\hat f(-k) = \overline{\hat f(k)}$ for real-valued $f$. -/
theorem boxFourierCoeff_neg (L₁ L₂ h : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h f (-k) = starRingEnd ℂ (boxFourierCoeff L₁ L₂ h f k) := by
  unfold boxFourierCoeff boxFourierCoeffC
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [boxChar_neg, map_mul, RingHomCompTriple.comp_apply, Complex.conj_ofReal]

private def vertReflectHomeomorph : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := vertReflect
  invFun := vertReflect
  left_inv := vertReflect_vertReflect
  right_inv := vertReflect_vertReflect
  continuous_toFun := by
    change Continuous fun x ↦ slabJoin (slabHoriz x) (-slabVert x)
    exact slabHomeomorph.continuous.comp
      (slabHomeomorph.symm.continuous.fst.prodMk slabHomeomorph.symm.continuous.snd.neg)
  continuous_invFun := by
    change Continuous fun x ↦ slabJoin (slabHoriz x) (-slabVert x)
    exact slabHomeomorph.continuous.comp
      (slabHomeomorph.symm.continuous.fst.prodMk slabHomeomorph.symm.continuous.snd.neg)

/-- Vertical parity: even-in-$z$ functions satisfy $\hat f(\mathrm{flipZ}(k)) = \hat f(k)$. -/
theorem boxFourierCoeff_flipZ_of_isEvenInZ {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (heven : IsEvenInZ f) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h f (flipZ k) = boxFourierCoeff L₁ L₂ h f k := by
  unfold boxFourierCoeff boxFourierCoeffC
  congr 1
  have hsub := measurePreserving_vertReflect.setIntegral_preimage_emb
    vertReflectHomeomorph.measurableEmbedding
    (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) * (f x : ℂ))
    (periodicBox L₁ L₂ h)
  change (∫ x in vertReflect ⁻¹' periodicBox L₁ L₂ h,
      starRingEnd ℂ (boxChar L₁ L₂ h k (vertReflect x)) * (f (vertReflect x) : ℂ)) = _ at hsub
  rw [preimage_vertReflect_periodicBox] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
  dsimp only
  rw [boxChar_vertReflect, heven x]

/-- Vertical parity: odd-in-$z$ functions satisfy $\hat f(\mathrm{flipZ}(k)) = -\hat f(k)$. -/
theorem boxFourierCoeff_flipZ_of_isOddInZ {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hodd : IsOddInZ f) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h f (flipZ k) = -boxFourierCoeff L₁ L₂ h f k := by
  unfold boxFourierCoeff boxFourierCoeffC
  rw [← mul_neg]
  congr 1
  have hsub := measurePreserving_vertReflect.setIntegral_preimage_emb
    vertReflectHomeomorph.measurableEmbedding
    (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) * (f x : ℂ))
    (periodicBox L₁ L₂ h)
  change (∫ x in vertReflect ⁻¹' periodicBox L₁ L₂ h,
      starRingEnd ℂ (boxChar L₁ L₂ h k (vertReflect x)) * (f (vertReflect x) : ℂ)) = _ at hsub
  rw [preimage_vertReflect_periodicBox] at hsub
  rw [← hsub, ← integral_neg]
  refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
  dsimp only
  rw [boxChar_vertReflect, hodd x, Complex.ofReal_neg, mul_neg, neg_neg]

/-- Uniqueness of Fourier coefficients on `periodicBox L₁ L₂ h` in $L^2$. -/
theorem ae_eq_of_boxFourierCoeff_eq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (heq : ∀ k, boxFourierCoeff L₁ L₂ h f k = boxFourierCoeff L₁ L₂ h g k) :
    f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g := by
  have hvol_fin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hf1 : IntegrableOn f (periodicBox L₁ L₂ h) volume := hf.integrable one_le_two
  have hg1 : IntegrableOn g (periodicBox L₁ L₂ h) volume := hg.integrable one_le_two
  have hparseval := hasSum_sq_boxFourierCoeff hL₁ hL₂ hh (hf.sub hg)
  have hzero : (fun k ↦ ‖boxFourierCoeff L₁ L₂ h (f - g) k‖ ^ 2) = 0 := by
    ext k
    rw [boxFourierCoeff_sub hf1 hg1, heq k, sub_self, norm_zero, zero_pow two_ne_zero,
      Pi.zero_apply]
  rw [hzero] at hparseval
  have h0 : (boxVol L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, (f - g) x ^ 2 = 0 :=
    hparseval.unique hasSum_zero
  have hint0 : ∫ x in periodicBox L₁ L₂ h, (f - g) x ^ 2 = 0 :=
    (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (boxVol_pos hL₁ hL₂ hh).ne')
  have hsq : IntegrableOn (fun x ↦ (f - g) x ^ 2) (periodicBox L₁ L₂ h) volume :=
    (hf.sub hg).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsq).mp hint0
  exact hae.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Orthogonality of `boxChar` characters on `periodicBox L₁ L₂ h`. -/
theorem boxFourierCoeffC_boxChar {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m k : Fin 3 → ℤ) :
    boxFourierCoeffC L₁ L₂ h (boxChar L₁ L₂ h m) k = if m = k then 1 else 0 := by
  rw [boxFourierCoeffC_eq_mFourierCoeff hL₁ hL₂ hh]
  have hcomp : boxChar L₁ L₂ h m ∘ torusToBox L₁ L₂ h = UnitAddTorus.mFourier m :=
    funext (boxChar_torusToBox hL₁ hL₂ hh m)
  rw [hcomp]
  have horth := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 3))) k m
  rw [UnitAddTorus.mFourierCoeff]
  have hinner : inner ℂ (UnitAddTorus.mFourierLp 2 k) (UnitAddTorus.mFourierLp 2 m) =
      ∫ τ : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-k) τ • UnitAddTorus.mFourier m τ := by
    rw [L2.inner_def]
    refine integral_congr_ae
      ((UnitAddTorus.coeFn_mFourierLp 2 k |>.and (UnitAddTorus.coeFn_mFourierLp 2 m)).mono
        fun τ ⟨h1, h2⟩ ↦ ?_)
    dsimp only
    rw [h1, h2, RCLike.inner_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
  rw [← hinner, horth]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [hmk, Ne.symm hmk]

/-- Fourier convolution theorem for $L^2(\Omega)$ products:
$\widehat{fg}(k) = \sum_{l \in \mathbb{Z}^3} \hat f(k - l) \hat g(l)$. -/
theorem hasSum_boxFourierCoeff_mul {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hg : MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h))) (k : Fin 3 → ℤ) :
    HasSum (fun l ↦ boxFourierCoeff L₁ L₂ h f (k - l) * boxFourierCoeff L₁ L₂ h g l)
      (boxFourierCoeff L₁ L₂ h (fun x ↦ f x * g x) k) := by
  let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ boxChar L₁ L₂ h k x * (f x : ℂ)
  have hfC := memLp_ofReal hf
  have hF : MemLp F 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
    have hcont : Continuous (boxChar L₁ L₂ h k) := (contDiff_boxChar L₁ L₂ h k).continuous
    refine hfC.mono (hcont.aestronglyMeasurable.mul hfC.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [F, norm_boxChar]
  have hparseval := hasSum_inner_boxFourierCoeffC hL₁ hL₂ hh hF (memLp_ofReal hg)
  have hFcoeff (l : Fin 3 → ℤ) :
      starRingEnd ℂ (boxFourierCoeffC L₁ L₂ h F l) = boxFourierCoeff L₁ L₂ h f (k - l) := by
    unfold boxFourierCoeff boxFourierCoeffC
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [F, map_mul, Complex.conj_ofReal]
    rw [← boxChar_neg, ← boxChar_neg, ← boxChar_neg, neg_neg, ← mul_assoc, ← boxChar_add,
      show l + (-k) = -(k - l) by ext j; simp; ring, boxChar_neg]
  have hrhs : (boxVol L₁ L₂ h : ℂ)⁻¹ *
      ∫ x in periodicBox L₁ L₂ h, starRingEnd ℂ (F x) * (g x : ℂ) =
      boxFourierCoeff L₁ L₂ h (fun x ↦ f x * g x) k := by
    unfold boxFourierCoeff boxFourierCoeffC
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [F, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, mul_assoc]
  simpa only [hFcoeff, hrhs, boxFourierCoeff] using hparseval

end BoxFourier

end TauCeti.PDE
