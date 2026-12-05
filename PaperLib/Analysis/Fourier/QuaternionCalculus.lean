module

public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.Fourier.QuaternionFourier
public import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Quaternionic Fourier Calculus, Rotation Symmetries, and Admissibility Integrals

This file extends `PaperLib.Analysis.Fourier.QuaternionFourier` with:

* The first-coordinate reflection isometry `Quaternion.reflectFst` and planar rotation
  isometries `Quaternion.rot2D θ` (identified with `Matrix.specialOrthogonalGroup (Fin 2) ℝ`).
* Multiplicative splitting formulas for `splitPlusCLM` and `splitMinusCLM`, left and right
  quaternionic scalar laws for `twoSidedQFT`, and the exact coordinate decomposition of the
  Plancherel inner product `quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)` showing
  unconditional agreement on `.re`/`.imI` and the `reflectFst` twist on `.imJ`/`.imK`.
* Derivative, iterated partial derivative, and Laplacian formulas for `twoSidedQFT` on Schwartz
  space `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`.
* The exact `SO(2)` transformation law `Quaternion.twoSidedQFT_comp_rot2D`, the
  rotation-averaged admissibility integral over `(0, ∞) × (0, 2π)` via polar coordinates,
  left `ℍ`-module closure of finite admissibility constants, and characterization of
  `quatJ`-commuting rotational transforms.

## Main declarations

* `Quaternion.reflectFst`, `Quaternion.rot2D`, `Quaternion.rot2D_matrix_mem_SO2`,
  `Quaternion.rot2D_polarVec2D`: reflection and rotation linear isometries in the plane.
* `Quaternion.twoSidedQFT_quat_left_mul`, `Quaternion.twoSidedQFT_quat_right_mul`,
  `Quaternion.quatL2Inner_twoSidedQFT_re`, `Quaternion.quatL2Inner_twoSidedQFT_imI`,
  `Quaternion.quatL2Inner_twoSidedQFT_imJ`, `Quaternion.quatL2Inner_twoSidedQFT_imK`,
  `Quaternion.quatL2Inner_twoSidedQFT_eq_of_even_fst`: left/right scalar laws and exact
  Plancherel inner-product formulas.
* `Quaternion.twoSidedQFT_lineDerivOp_fst`, `Quaternion.twoSidedQFT_lineDerivOp_snd`,
  `Quaternion.twoSidedQFT_iteratedLineDerivOp`, `Quaternion.twoSidedQFT_laplacian`:
  Schwartz differential calculus for `twoSidedQFT`.
* `Quaternion.twoSidedQFT_comp_rot2D`, `Quaternion.norm_twoSidedQFT_comp_rot2D_sq`,
  `Quaternion.intervalIntegral_norm_twoSidedQFT_comp_rot2D_sq`,
  `Quaternion.lintegral_rot_twoSidedQFT_eq`, `Quaternion.lintegral_twoSidedQFT_quat_mul_le`,
  `Quaternion.commutesJ_iff`, `Quaternion.twoSidedQFT_radial_of_rot_commutesJ`:
  `SO(2)` transformation, rotation-averaged admissibility, and `quatJ`-commutativity.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion FourierTransform RealInnerProductSpace SchwartzMap ENNReal LineDeriv
  Laplacian

namespace Quaternion

/-! ### 1. First-coordinate reflection and planar `SO(2)` rotations -/

private lemma eq_of_sq_eq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

/-- Reflection `(x₀, x₁) ↦ (-x₀, x₁)` as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin 2)`. -/
def reflectFst : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp; abel
  map_smul' r x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) <| by
    change ‖(WithLp.toLp 2 ![-x 0, x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖x‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

@[simp] theorem reflectFst_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    reflectFst x 0 = -x 0 := (rfl)

@[simp] theorem reflectFst_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    reflectFst x 1 = x 1 := (rfl)

@[simp] theorem reflectFst_symm : reflectFst.symm = reflectFst := (rfl)

@[simp] theorem reflectFst_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    reflectFst (reflectFst x) = x := reflectFst.left_inv x

/-- `reflectFst` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_reflectFst (x : EuclideanSpace ℝ (Fin 2)) : ‖reflectFst x‖ = ‖x‖ :=
  reflectFst.norm_map x

/-- `reflectFst` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_reflectFst :
    MeasurePreserving reflectFst (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  reflectFst.measurePreserving

/-- Composition of `reflectFst` and `reflectSnd` equals negation on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem reflectFst_reflectSnd (x : EuclideanSpace ℝ (Fin 2)) :
    reflectFst (reflectSnd x) = -x := by
  ext i; fin_cases i <;> simp

/-- Planar rotation by angle `θ` as a linear isometry equivalence on `EuclideanSpace ℝ (Fin 2)`:
`(x₀, x₁) ↦ (cos θ * x₀ - sin θ * x₁, sin θ * x₀ + cos θ * x₁)`. -/
def rot2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  invFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
    · linear_combination (x 1) * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
    · linear_combination (x 1) * Real.cos_sq_add_sin_sq θ
  norm_map' x := eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) <| by
    change ‖(WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
      Real.sin θ * x 0 + Real.cos θ * x 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖x‖ ^ 2
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

@[simp] theorem rot2D_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := (rfl)

@[simp] theorem rot2D_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := (rfl)

/-- `rot2D` at angle `0` is the identity. -/
@[simp] theorem rot2D_zero (x : EuclideanSpace ℝ (Fin 2)) : rot2D 0 x = x := by
  ext i; fin_cases i <;> simp

/-- Group homomorphism law for `rot2D`: `rot2D θ₁ (rot2D θ₂ x) = rot2D (θ₁ + θ₂) x`. -/
@[simp] theorem rot2D_add (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ₁ (rot2D θ₂ x) = rot2D (θ₁ + θ₂) x := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Inverse of `rot2D θ` equals `rot2D (-θ)`. -/
@[simp] theorem rot2D_symm (θ : ℝ) : (rot2D θ).symm = rot2D (-θ) :=
  LinearIsometryEquiv.ext fun x ↦ (rot2D θ).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, rot2D_add, add_neg_cancel, rot2D_zero]

/-- `rot2D` is `2π`-periodic in the angle parameter. -/
@[simp] theorem rot2D_add_two_pi (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D (θ + 2 * Real.pi) x = rot2D θ x := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `rot2D` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_rot2D (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖rot2D θ x‖ = ‖x‖ :=
  (rot2D θ).norm_map x

/-- `rot2D θ` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_rot2D (θ : ℝ) :
    MeasurePreserving (rot2D θ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  (rot2D θ).measurePreserving

/-- Conjugation of `rot2D θ` by `reflectSnd` inverts the rotation angle. -/
@[simp] theorem reflectSnd_rot2D (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSnd (rot2D θ x) = rot2D (-θ) (reflectSnd x) := by
  ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]; abel

/-- Joint continuity of `(θ, x) ↦ rot2D θ x`. -/
@[fun_prop] theorem continuous_rot2D :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ rot2D p.1 p.2) := by
  have hpi : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
        Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1]) :=
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

/-- `rot2D` acts on polar vectors by angle addition. -/
@[simp] theorem rot2D_polarVec2D (θ r φ : ℝ) :
    rot2D θ (polarVec2D r φ) = polarVec2D r (φ + θ) := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- The standard rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]` belongs to
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rot2D_matrix_mem_SO2 (θ : ℝ) :
    Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] ∈
      Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have heq : Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [heq, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, rfl, ?_⟩
  linear_combination Real.cos_sq_add_sin_sq θ

/-! ### 2. Complex splitting algebra and Plancherel inner-product formulas -/

/-- Intertwining of left multiplication by `quatI` under `splitPlusCLM`. -/
theorem splitPlusCLM_quatI_mul (q : ℍ) :
    splitPlusCLM (quatI * q) = Complex.I * splitPlusCLM q := by
  apply Complex.ext
  · simp; ring
  · simp

/-- Intertwining of left multiplication by `quatI` under `splitMinusCLM`. -/
theorem splitMinusCLM_quatI_mul (q : ℍ) :
    splitMinusCLM (quatI * q) = Complex.I * splitMinusCLM q := by
  apply Complex.ext <;> simp <;> ring

/-- Intertwining of right multiplication by `quatJ` under `splitPlusCLM`. -/
theorem splitPlusCLM_mul_quatJ (q : ℍ) :
    splitPlusCLM (q * quatJ) = -Complex.I * splitPlusCLM q := by
  apply Complex.ext <;> simp <;> ring

/-- Intertwining of right multiplication by `quatJ` under `splitMinusCLM`. -/
theorem splitMinusCLM_mul_quatJ (q : ℍ) :
    splitMinusCLM (q * quatJ) = Complex.I * splitMinusCLM q := by
  apply Complex.ext <;> simp <;> ring

/-- Characterization of quaternions commuting with `quatJ`: `q * quatJ = quatJ * q` if and only
if `q.imI = 0 ∧ q.imK = 0` (i.e. `q ∈ ℝ + ℝ • quatJ`). -/
theorem commutesJ_iff (q : ℍ) :
    q * quatJ = quatJ * q ↔ q.imI = 0 ∧ q.imK = 0 := by
  constructor
  · intro h
    have hi := congrArg QuaternionAlgebra.imI h
    have hk := congrArg QuaternionAlgebra.imK h
    simp [quatJ_def] at hi hk
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hi, hk⟩
    ext <;> simp [hi, hk]

/-- Reconstruction of a quaternion commuting with `quatJ` as `q.re + q.imJ • quatJ`. -/
theorem eq_re_add_imJ_of_commutesJ {q : ℍ} (hq : q * quatJ = quatJ * q) :
    q = (q.re : ℍ) + q.imJ • quatJ := by
  have h := (commutesJ_iff q).mp hq
  ext <;> simp [h.1, h.2]

private lemma mul_star_split_coords (q p : ℍ) :
    let w := splitPlusCLM q * star (splitPlusCLM p) + splitMinusCLM q * star (splitMinusCLM p)
    let c := splitPlusCLM q * splitMinusCLM p - splitMinusCLM q * splitPlusCLM p
    (q * star p).re = w.re ∧ (q * star p).imI = w.im ∧
      (q * star p).imJ = -c.im ∧ (q * star p).imK = c.re := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [Complex.mul_re, Complex.mul_im, div_eq_mul_inv]; ring_nf; simp only [hs]; ring)

private def reCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
    rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
      normSq_def']; simp only [QuaternionAlgebra.reₗ_apply]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])

private def imICLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
    rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
      normSq_def']; simp only [QuaternionAlgebra.imIₗ_apply]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK])

private def imJCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.imJₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
    rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
      normSq_def']; simp only [QuaternionAlgebra.imJₗ_apply]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK])

private def imKCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.imKₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
    rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
      normSq_def']; simp only [QuaternionAlgebra.imKₗ_apply]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ])

private lemma quatL2Inner_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℍ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * star (g x)) μ := by
  have h1 : MemLp (fun x ↦ ‖f x‖) 2 μ := hf.norm
  have h2 : MemLp (fun x ↦ ‖g x‖) 2 μ := hg.norm
  have hprod : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
    h1.integrable_mul h2
  refine hprod.mono' (hf.aestronglyMeasurable.mul
    (Continuous.comp_aestronglyMeasurable continuous_star hg.aestronglyMeasurable)) ?_
  filter_upwards with x
  simp [norm_mul]

private lemma integrable_qftIntegrand' {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (ω : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) * f x *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ)) volume := by
  have hcoord0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi * x 0 * ω 0) := by
    fun_prop
  have hcoord1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi * x 1 * ω 1) := by
    fun_prop
  have hC1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) := by
    simp only [exp_smul_quatI]
    exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp hcoord0)).add
      ((Real.continuous_sin.comp hcoord0).smul continuous_const)
  have hC2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ) := by
    simp only [exp_smul_quatJ]
    exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp hcoord1)).add
      ((Real.continuous_sin.comp hcoord1).smul continuous_const)
  refine hf.norm.mono' ((hC1.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
    hC2.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  simp [norm_mul]

/-- Left quaternion multiplication formula for `twoSidedQFT`: components in `ℝ + ℝ • quatI`
factor out directly, while components in `ℝ • quatJ + ℝ • quatK` reflect the first frequency
coordinate via `reflectFst`. -/
theorem twoSidedQFT_quat_left_mul (c : ℍ) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (fun x ↦ c * f x) ω =
      ((c.re : ℍ) + c.imI • quatI) * twoSidedQFT f ω +
        (c.imJ • quatJ + c.imK • quatK) * twoSidedQFT f (reflectFst ω) := by
  have hc : c = ((c.re : ℍ) + c.imI • quatI) + (c.imJ • quatJ + c.imK • quatK) := by
    ext <;> simp
  have hsplit : (fun x ↦ c * f x) =
      (fun x ↦ ((c.re : ℍ) + c.imI • quatI) * f x) +
        (fun x ↦ (c.imJ • quatJ + c.imK • quatK) * f x) := by
    funext x; dsimp only [Pi.add_apply]; rw [← add_mul, ← hc]
  rw [hsplit, twoSidedQFT_add (hf.const_mul _) (hf.const_mul _)]
  have hcommI (α : ℝ) : NormedSpace.exp (α • quatI) * ((c.re : ℍ) + c.imI • quatI) =
      ((c.re : ℍ) + c.imI • quatI) * NormedSpace.exp (α • quatI) := by
    rw [exp_smul_quatI]; ext <;> simp <;> ring
  have hantiI (α : ℝ) : NormedSpace.exp (α • quatI) * (c.imJ • quatJ + c.imK • quatK) =
      (c.imJ • quatJ + c.imK • quatK) * NormedSpace.exp ((-α) • quatI) := by
    rw [exp_smul_quatI, exp_smul_quatI, Real.cos_neg, Real.sin_neg]
    ext <;> simp <;> ring
  congr 1
  · rw [twoSidedQFT_def, twoSidedQFT_def]
    have hcomm_int :=
      ((ContinuousLinearMap.mul ℝ ℍ) ((c.re : ℍ) + c.imI • quatI)).integral_comp_comm
      (integrable_qftIntegrand' hf ω)
    dsimp only [ContinuousLinearMap.mul_apply'] at hcomm_int
    rw [← hcomm_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← mul_assoc, hcommI]
    simp only [mul_assoc]
  · rw [twoSidedQFT_def, twoSidedQFT_def]
    have hanti_int :=
      ((ContinuousLinearMap.mul ℝ ℍ) (c.imJ • quatJ + c.imK • quatK)).integral_comp_comm
      (integrable_qftIntegrand' hf (reflectFst ω))
    dsimp only [ContinuousLinearMap.mul_apply'] at hanti_int
    rw [← hanti_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc _ _ (f x), hantiI]
    simp only [mul_assoc]
    have h0 : -(-(2 * (Real.pi * (x 0 * ω 0)))) =
        -(2 * (Real.pi * (x 0 * (reflectFst ω) 0))) := by
      simp [reflectFst_apply_zero]
    rw [h0]
    simp [reflectFst_apply_one]

/-- Real scalar left multiplication commutes with `twoSidedQFT`. -/
theorem twoSidedQFT_real_mul (r : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (fun x ↦ (r : ℍ) * f x) ω = (r : ℍ) * twoSidedQFT f ω := by
  simp_rw [coe_mul_eq_smul]
  exact twoSidedQFT_smul r f ω

/-- Right quaternion multiplication formula for `twoSidedQFT`: components in `ℝ + ℝ • quatJ`
factor out on the right, while components in `ℝ • quatI + ℝ • quatK` reflect the second
frequency coordinate via `reflectSnd`. -/
theorem twoSidedQFT_quat_right_mul (c : ℍ) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (ω : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (fun x ↦ f x * c) ω =
      twoSidedQFT f ω * ((c.re : ℍ) + c.imJ • quatJ) +
        twoSidedQFT f (reflectSnd ω) * (c.imI • quatI + c.imK • quatK) := by
  have hc : c = ((c.re : ℍ) + c.imJ • quatJ) + (c.imI • quatI + c.imK • quatK) := by
    ext <;> simp
  have hsplit : (fun x ↦ f x * c) =
      (fun x ↦ f x * ((c.re : ℍ) + c.imJ • quatJ)) +
        (fun x ↦ f x * (c.imI • quatI + c.imK • quatK)) := by
    funext x; dsimp only [Pi.add_apply]; rw [← mul_add, ← hc]
  rw [hsplit, twoSidedQFT_add (hf.mul_const _) (hf.mul_const _)]
  have hcommJ (β : ℝ) : ((c.re : ℍ) + c.imJ • quatJ) * NormedSpace.exp (β • quatJ) =
      NormedSpace.exp (β • quatJ) * ((c.re : ℍ) + c.imJ • quatJ) := by
    rw [exp_smul_quatJ]; ext <;> simp <;> ring
  have hantiJ (β : ℝ) : (c.imI • quatI + c.imK • quatK) * NormedSpace.exp (β • quatJ) =
      NormedSpace.exp ((-β) • quatJ) * (c.imI • quatI + c.imK • quatK) := by
    rw [exp_smul_quatJ, exp_smul_quatJ, Real.cos_neg, Real.sin_neg]
    ext <;> simp <;> ring
  congr 1
  · rw [twoSidedQFT_def, twoSidedQFT_def]
    have hcomm_int :=
      ((ContinuousLinearMap.mul ℝ ℍ).flip ((c.re : ℍ) + c.imJ • quatJ)).integral_comp_comm
      (integrable_qftIntegrand' hf ω)
    dsimp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hcomm_int
    rw [← hcomm_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp only [mul_assoc]
    rw [hcommJ]
  · rw [twoSidedQFT_def, twoSidedQFT_def]
    have hanti_int :=
      ((ContinuousLinearMap.mul ℝ ℍ).flip (c.imI • quatI + c.imK • quatK)).integral_comp_comm
      (integrable_qftIntegrand' hf (reflectSnd ω))
    dsimp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hanti_int
    rw [← hanti_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp only [mul_assoc]
    rw [hantiJ]
    have h1 : -(-(2 * (Real.pi * (x 1 * ω 1)))) =
        -(2 * (Real.pi * (x 1 * (reflectSnd ω) 1))) := by
      simp [reflectSnd_apply_one]
    rw [h1]
    simp [reflectSnd_apply_zero]

private lemma integral_fourier_mul_star_eq {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), 𝓕 u ξ * star (𝓕 v ξ) =
      ∫ x : EuclideanSpace ℝ (Fin 2), u x * star (v x) := by
  have h := MeasureTheory.Lp.inner_fourier_eq (hu₂.toLp u) (hv₂.toLp v)
  have hlhs : inner ℂ (𝓕 (hu₂.toLp u)) (𝓕 (hv₂.toLp v)) =
      star (∫ ξ : EuclideanSpace ℝ (Fin 2), 𝓕 u ξ * star (𝓕 v ξ)) := by
    rw [MeasureTheory.L2.inner_def]
    symm
    rw [← starRingEnd_apply, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hu₁.coeFn_fourier_toLp hu₂, hv₁.coeFn_fourier_toLp hv₂] with ξ h1 h2
    rw [h1, h2]
    change starRingEnd ℂ (𝓕 u ξ * star (𝓕 v ξ)) = inner ℂ (𝓕 u ξ) (𝓕 v ξ)
    simp [inner, mul_comm]
  have hrhs : inner ℂ (hu₂.toLp u) (hv₂.toLp v) =
      star (∫ x : EuclideanSpace ℝ (Fin 2), u x * star (v x)) := by
    rw [MeasureTheory.L2.inner_def]
    symm
    rw [← starRingEnd_apply, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hu₂.coeFn_toLp, hv₂.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    change starRingEnd ℂ (u x * star (v x)) = inner ℂ (u x) (v x)
    simp [inner, mul_comm]
  rw [hlhs, hrhs] at h
  exact star_injective h

private lemma fourier_star_neg {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x ↦ star (v (-x))) ξ = star (𝓕 v ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  symm
  rw [← starRingEnd_apply, ← integral_conj,
    ← integral_neg_eq_self (fun x ↦
      starRingEnd ℂ (Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) • v x)) volume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, mul_comm]
  simp [inner_neg_left, mul_comm, map_ofNat]

private lemma integral_fourier_mul_fourier_eq {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), 𝓕 u ξ * 𝓕 v ξ =
      ∫ x : EuclideanSpace ℝ (Fin 2), u x * v (-x) := by
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ star (v (-x))
  have hw₁ : Integrable w volume :=
    Integrable.mono' hv₁.comp_neg.norm
      (Continuous.comp_aestronglyMeasurable continuous_star hv₁.comp_neg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [w])
  have hw₂ : MemLp w 2 volume :=
    (hv₂.comp_measurePreserving
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))).star
  have h := integral_fourier_mul_star_eq hu₁ hu₂ hw₁ hw₂
  have hl : (fun ξ ↦ 𝓕 u ξ * star (𝓕 w ξ)) = fun ξ ↦ 𝓕 u ξ * 𝓕 v ξ := by
    ext ξ; rw [fourier_star_neg ξ, star_star]
  have hr : (fun x ↦ u x * star (w x)) = fun x ↦ u x * v (-x) := by
    ext x; dsimp only [w]; rw [star_star]
  rwa [hl, hr] at h

private lemma quatL2Inner_twoSidedQFT_split_real_part (Lℍ : ℍ →L[ℝ] ℝ) (Lℂ : ℂ →L[ℝ] ℝ)
    (hcompat : ∀ q p : ℍ, Lℍ (q * star p) =
      Lℂ (splitPlusCLM q * star (splitPlusCLM p) + splitMinusCLM q * star (splitMinusCLM p)))
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    Lℍ (quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)) = Lℍ (quatL2Inner volume f g) := by
  have hF₂ := memLp_twoSidedQFT_two hf₁ hf₂
  have hG₂ := memLp_twoSidedQFT_two hg₁ hg₂
  rw [quatL2Inner_def, quatL2Inner_def,
    ← Lℍ.integral_comp_comm (quatL2Inner_integrable hF₂ hG₂),
    ← Lℍ.integral_comp_comm (quatL2Inner_integrable hf₂ hg₂)]
  let fP := splitPlusCLM ∘ f; let fM := splitMinusCLM ∘ f
  let gP := splitPlusCLM ∘ g; let gM := splitMinusCLM ∘ g
  have hfP₁ := splitPlusCLM.integrable_comp hf₁
  have hfP₂ := splitPlusCLM.comp_memLp' hf₂
  have hfM₁ := splitMinusCLM.integrable_comp hf₁
  have hfM₂ := splitMinusCLM.comp_memLp' hf₂
  have hgP₁ := splitPlusCLM.integrable_comp hg₁
  have hgP₂ := splitPlusCLM.comp_memLp' hg₂
  have hgM₁ := splitMinusCLM.integrable_comp hg₁
  have hgM₂ := splitMinusCLM.comp_memLp' hg₂
  have hP := integral_fourier_mul_star_eq hfP₁ hfP₂ hgP₁ hgP₂
  have hM : ∫ ξ, 𝓕 fM ξ * star (𝓕 gM ξ) = ∫ x, fM x * star (gM x) :=
    integral_fourier_mul_star_eq hfM₁ hfM₂ hgM₁ hgM₂
  have hcov := measurePreserving_reflectSnd.integral_comp
    reflectSnd.toHomeomorph.measurableEmbedding (fun ξ ↦ 𝓕 fP ξ * star (𝓕 gP ξ))
  have hP' : ∫ ξ, 𝓕 fP (reflectSnd ξ) * star (𝓕 gP (reflectSnd ξ)) =
      ∫ x, fP x * star (gP x) := hcov.trans hP
  have hiFG1 : Integrable (fun ξ ↦ 𝓕 fP (reflectSnd ξ) * star (𝓕 gP (reflectSnd ξ))) volume :=
    (hfP₁.memLp_fourier_two hfP₂ |>.comp_measurePreserving
      measurePreserving_reflectSnd).integrable_mul
      (hgP₁.memLp_fourier_two hgP₂ |>.comp_measurePreserving measurePreserving_reflectSnd).star
  have hiFG2 : Integrable (fun ξ ↦ 𝓕 fM ξ * star (𝓕 gM ξ)) volume :=
    (hfM₁.memLp_fourier_two hfM₂).integrable_mul (hgM₁.memLp_fourier_two hgM₂).star
  have hifg1 : Integrable (fun x ↦ fP x * star (gP x)) volume := hfP₂.integrable_mul hgP₂.star
  have hifg2 : Integrable (fun x ↦ fM x * star (gM x)) volume := hfM₂.integrable_mul hgM₂.star
  have hL : (fun ξ ↦ Lℍ (twoSidedQFT f ξ * star (twoSidedQFT g ξ))) =
      fun ξ ↦ Lℂ (𝓕 fP (reflectSnd ξ) * star (𝓕 gP (reflectSnd ξ))) +
        Lℂ (𝓕 fM ξ * star (𝓕 gM ξ)) := by
    ext ξ
    rw [hcompat, map_add, splitPlusCLM_twoSidedQFT hf₁, splitPlusCLM_twoSidedQFT hg₁,
      splitMinusCLM_twoSidedQFT hf₁, splitMinusCLM_twoSidedQFT hg₁]
    rfl
  have hR : (fun x ↦ Lℍ (f x * star (g x))) =
      fun x ↦ Lℂ (fP x * star (gP x)) + Lℂ (fM x * star (gM x)) := by
    ext x; exact (hcompat (f x) (g x)).trans (map_add Lℂ _ _)
  rw [hL, hR, integral_add (Lℂ.integrable_comp hiFG1) (Lℂ.integrable_comp hiFG2),
    integral_add (Lℂ.integrable_comp hifg1) (Lℂ.integrable_comp hifg2)]
  dsimp only [fP, fM, gP, gM] at hiFG1 hiFG2 hifg1 hifg2 hP' hM ⊢
  rw [Lℂ.integral_comp_comm hiFG1, Lℂ.integral_comp_comm hiFG2,
    Lℂ.integral_comp_comm hifg1, Lℂ.integral_comp_comm hifg2, hP', hM]

/-- **Quaternionic Plancherel inner product (real part)**: the real part of
`quatL2Inner volume f g` is always preserved by `twoSidedQFT` on `L¹ ∩ L²`. -/
theorem quatL2Inner_twoSidedQFT_re {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)).re = (quatL2Inner volume f g).re :=
  quatL2Inner_twoSidedQFT_split_real_part reCLM Complex.reCLM
    (fun q p ↦ (mul_star_split_coords q p).1) hf₁ hf₂ hg₁ hg₂

/-- **Quaternionic Plancherel inner product (`imI` part)**: the `quatI` component of
`quatL2Inner volume f g` is always preserved by `twoSidedQFT` on `L¹ ∩ L²`. -/
theorem quatL2Inner_twoSidedQFT_imI {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)).imI = (quatL2Inner volume f g).imI :=
  quatL2Inner_twoSidedQFT_split_real_part imICLM Complex.imCLM
    (fun q p ↦ (mul_star_split_coords q p).2.1) hf₁ hf₂ hg₁ hg₂

private lemma cross_fourier_reflectSnd_eq {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), 𝓕 u (reflectSnd ξ) * 𝓕 v ξ =
      ∫ x : EuclideanSpace ℝ (Fin 2), u (reflectFst x) * v x := by
  let ur := u ∘ reflectSnd
  have hur₁ : Integrable ur volume :=
    (measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mpr hu₁
  have hur₂ : MemLp ur 2 volume := hu₂.comp_measurePreserving measurePreserving_reflectSnd
  have hFour : (fun ξ ↦ 𝓕 u (reflectSnd ξ)) = 𝓕 ur := by
    ext ξ; exact (Real.fourier_comp_linearIsometry reflectSnd u ξ).symm
  simp_rw [congrFun hFour]
  rw [integral_fourier_mul_fourier_eq hur₁ hur₂ hv₁ hv₂,
    ← integral_neg_eq_self (fun x ↦ u (reflectFst x) * v x) volume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [ur, Function.comp_apply]
  rw [show reflectSnd x = reflectFst (-x) by ext i; fin_cases i <;> simp]

private lemma quatL2Inner_twoSidedQFT_cross {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        (splitPlusCLM (twoSidedQFT f ξ) * splitMinusCLM (twoSidedQFT g ξ) -
          splitMinusCLM (twoSidedQFT f ξ) * splitPlusCLM (twoSidedQFT g ξ)) =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        (splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x) -
          splitMinusCLM (f x) * splitPlusCLM (g (reflectFst x))) := by
  let fP := splitPlusCLM ∘ f; let fM := splitMinusCLM ∘ f
  let gP := splitPlusCLM ∘ g; let gM := splitMinusCLM ∘ g
  have hfP₁ := splitPlusCLM.integrable_comp hf₁
  have hfP₂ := splitPlusCLM.comp_memLp' hf₂
  have hfM₁ := splitMinusCLM.integrable_comp hf₁
  have hfM₂ := splitMinusCLM.comp_memLp' hf₂
  have hgP₁ := splitPlusCLM.integrable_comp hg₁
  have hgP₂ := splitPlusCLM.comp_memLp' hg₂
  have hgM₁ := splitMinusCLM.integrable_comp hg₁
  have hgM₂ := splitMinusCLM.comp_memLp' hg₂
  have h1 := cross_fourier_reflectSnd_eq hfP₁ hfP₂ hgM₁ hgM₂
  have h2 := cross_fourier_reflectSnd_eq hgP₁ hgP₂ hfM₁ hfM₂
  have hiF1 : Integrable (fun ξ ↦ 𝓕 fP (reflectSnd ξ) * 𝓕 gM ξ) volume :=
    (hfP₁.memLp_fourier_two hfP₂ |>.comp_measurePreserving
      measurePreserving_reflectSnd).integrable_mul (hgM₁.memLp_fourier_two hgM₂)
  have hiF2 : Integrable (fun ξ ↦ 𝓕 fM ξ * 𝓕 gP (reflectSnd ξ)) volume :=
    (hfM₁.memLp_fourier_two hfM₂).integrable_mul
      (hgP₁.memLp_fourier_two hgP₂ |>.comp_measurePreserving measurePreserving_reflectSnd)
  have hix1 : Integrable (fun x ↦ fP (reflectFst x) * gM x) volume :=
    (hfP₂.comp_measurePreserving measurePreserving_reflectFst).integrable_mul hgM₂
  have hix2 : Integrable (fun x ↦ fM x * gP (reflectFst x)) volume :=
    hfM₂.integrable_mul (hgP₂.comp_measurePreserving measurePreserving_reflectFst)
  have hL : (fun ξ ↦ splitPlusCLM (twoSidedQFT f ξ) * splitMinusCLM (twoSidedQFT g ξ) -
      splitMinusCLM (twoSidedQFT f ξ) * splitPlusCLM (twoSidedQFT g ξ)) =
      fun ξ ↦ 𝓕 fP (reflectSnd ξ) * 𝓕 gM ξ - 𝓕 fM ξ * 𝓕 gP (reflectSnd ξ) := by
    ext ξ
    rw [splitPlusCLM_twoSidedQFT hf₁, splitMinusCLM_twoSidedQFT hg₁,
      splitMinusCLM_twoSidedQFT hf₁, splitPlusCLM_twoSidedQFT hg₁]
    rfl
  rw [hL, integral_sub hiF1 hiF2]
  have hsub_rhs : (∫ x, splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x) -
      splitMinusCLM (f x) * splitPlusCLM (g (reflectFst x))) =
      (∫ x, fP (reflectFst x) * gM x) - ∫ x, fM x * gP (reflectFst x) :=
    integral_sub hix1 hix2
  rw [hsub_rhs]
  change (∫ ξ, 𝓕 (fun a ↦ splitPlusCLM (f a)) (reflectSnd ξ) * 𝓕 (fun a ↦ splitMinusCLM (g a)) ξ) -
      (∫ ξ, 𝓕 fM ξ * 𝓕 gP (reflectSnd ξ)) =
    (∫ x, splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x)) -
      ∫ x, fM x * gP (reflectFst x)
  rw [h1]
  congr 1
  calc ∫ ξ, 𝓕 fM ξ * 𝓕 gP (reflectSnd ξ)
      = ∫ ξ, 𝓕 (fun a ↦ splitPlusCLM (g a)) (reflectSnd ξ) * 𝓕 (fun a ↦ splitMinusCLM (f a)) ξ := by
          simp_rw [mul_comm]; rfl
    _ = ∫ x, splitPlusCLM (g (reflectFst x)) * splitMinusCLM (f x) := h2
    _ = ∫ x, fM x * gP (reflectFst x) := by
          simp_rw [mul_comm]; rfl

/-- **Quaternionic Plancherel inner product (`imK` part)**: exact `reflectFst`-twisted
formula for `(quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)).imK`. -/
theorem quatL2Inner_twoSidedQFT_imK {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)).imK =
      (∫ x : EuclideanSpace ℝ (Fin 2),
        (splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x) -
          splitMinusCLM (f x) * splitPlusCLM (g (reflectFst x)))).re := by
  have hF₂ := memLp_twoSidedQFT_two hf₁ hf₂
  have hG₂ := memLp_twoSidedQFT_two hg₁ hg₂
  have hint_FG := quatL2Inner_integrable hF₂ hG₂
  rw [quatL2Inner_def]
  change imKCLM (∫ ξ, twoSidedQFT f ξ * star (twoSidedQFT g ξ)) = _
  rw [← imKCLM.integral_comp_comm hint_FG]
  have hiFG : Integrable (fun ξ ↦
      splitPlusCLM (twoSidedQFT f ξ) * splitMinusCLM (twoSidedQFT g ξ) -
        splitMinusCLM (twoSidedQFT f ξ) * splitPlusCLM (twoSidedQFT g ξ)) volume :=
    ((splitPlusCLM.comp_memLp' hF₂).integrable_mul (splitMinusCLM.comp_memLp' hG₂)).sub
      ((splitMinusCLM.comp_memLp' hF₂).integrable_mul (splitPlusCLM.comp_memLp' hG₂))
  have hL : (fun ξ ↦ imKCLM (twoSidedQFT f ξ * star (twoSidedQFT g ξ))) =
      fun ξ ↦ (splitPlusCLM (twoSidedQFT f ξ) * splitMinusCLM (twoSidedQFT g ξ) -
        splitMinusCLM (twoSidedQFT f ξ) * splitPlusCLM (twoSidedQFT g ξ)).re := by
    ext ξ; exact (mul_star_split_coords (twoSidedQFT f ξ) (twoSidedQFT g ξ)).2.2.2
  rw [hL, ← Complex.reCLM_apply]
  have hcomm := Complex.reCLM.integral_comp_comm hiFG
  dsimp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, quatL2Inner_twoSidedQFT_cross hf₁ hf₂ hg₁ hg₂]; rfl

/-- **Quaternionic Plancherel inner product (`imJ` part)**: exact `reflectFst`-twisted
formula for `(quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)).imJ`. -/
theorem quatL2Inner_twoSidedQFT_imJ {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g)).imJ =
      -(∫ x : EuclideanSpace ℝ (Fin 2),
        (splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x) -
          splitMinusCLM (f x) * splitPlusCLM (g (reflectFst x)))).im := by
  have hF₂ := memLp_twoSidedQFT_two hf₁ hf₂
  have hG₂ := memLp_twoSidedQFT_two hg₁ hg₂
  have hint_FG := quatL2Inner_integrable hF₂ hG₂
  rw [quatL2Inner_def]
  change imJCLM (∫ ξ, twoSidedQFT f ξ * star (twoSidedQFT g ξ)) = _
  rw [← imJCLM.integral_comp_comm hint_FG]
  have hiFG : Integrable (fun ξ ↦
      splitPlusCLM (twoSidedQFT f ξ) * splitMinusCLM (twoSidedQFT g ξ) -
        splitMinusCLM (twoSidedQFT f ξ) * splitPlusCLM (twoSidedQFT g ξ)) volume :=
    ((splitPlusCLM.comp_memLp' hF₂).integrable_mul (splitMinusCLM.comp_memLp' hG₂)).sub
      ((splitMinusCLM.comp_memLp' hF₂).integrable_mul (splitPlusCLM.comp_memLp' hG₂))
  have hL : (fun ξ ↦ imJCLM (twoSidedQFT f ξ * star (twoSidedQFT g ξ))) =
      fun ξ ↦ -(splitPlusCLM (twoSidedQFT f ξ) * splitMinusCLM (twoSidedQFT g ξ) -
        splitMinusCLM (twoSidedQFT f ξ) * splitPlusCLM (twoSidedQFT g ξ)).im := by
    ext ξ; exact (mul_star_split_coords (twoSidedQFT f ξ) (twoSidedQFT g ξ)).2.2.1
  rw [hL, integral_neg, ← Complex.imCLM_apply]
  have hcomm := Complex.imCLM.integral_comp_comm hiFG
  dsimp only [Complex.imCLM_apply] at hcomm
  rw [hcomm, quatL2Inner_twoSidedQFT_cross hf₁ hf₂ hg₁ hg₂]; rfl

/-- **Conditional full Plancherel inner product**: when `f` (or `g`) is even under `reflectFst`,
`quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g) = quatL2Inner volume f g`. -/
theorem quatL2Inner_twoSidedQFT_eq_of_even_fst {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume)
    (heven : f ∘ reflectFst = f ∨ g ∘ reflectFst = g) :
    quatL2Inner volume (twoSidedQFT f) (twoSidedQFT g) = quatL2Inner volume f g := by
  have hint_fg := quatL2Inner_integrable hf₂ hg₂
  have hix : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      splitPlusCLM (f x) * splitMinusCLM (g x) -
        splitMinusCLM (f x) * splitPlusCLM (g x)) volume :=
    ((splitPlusCLM.comp_memLp' hf₂).integrable_mul (splitMinusCLM.comp_memLp' hg₂)).sub
      ((splitMinusCLM.comp_memLp' hf₂).integrable_mul (splitPlusCLM.comp_memLp' hg₂))
  have hcross_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
      splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x) -
        splitMinusCLM (f x) * splitPlusCLM (g (reflectFst x))) =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        splitPlusCLM (f x) * splitMinusCLM (g x) -
          splitMinusCLM (f x) * splitPlusCLM (g x) := by
    rcases heven with hfE | hgE
    · have hf_pt (x : EuclideanSpace ℝ (Fin 2)) : f (reflectFst x) = f x := congrFun hfE x
      have hfP_int : Integrable (fun x ↦ splitPlusCLM (f x) * splitMinusCLM (g x)) volume :=
        (splitPlusCLM.comp_memLp' hf₂).integrable_mul (splitMinusCLM.comp_memLp' hg₂)
      have hfM_int : Integrable (fun x ↦ splitMinusCLM (f x) * splitPlusCLM (g (reflectFst x)))
          volume :=
        (splitMinusCLM.comp_memLp' hf₂).integrable_mul
          ((splitPlusCLM.comp_memLp' hg₂).comp_measurePreserving measurePreserving_reflectFst)
      have hfM_int' : Integrable (fun x ↦ splitMinusCLM (f x) * splitPlusCLM (g x)) volume :=
        (splitMinusCLM.comp_memLp' hf₂).integrable_mul (splitPlusCLM.comp_memLp' hg₂)
      simp_rw [hf_pt]
      rw [integral_sub hfP_int hfM_int, integral_sub hfP_int hfM_int']
      congr 1
      have hcov := measurePreserving_reflectFst.integral_comp
        reflectFst.toHomeomorph.measurableEmbedding
        (fun x ↦ splitMinusCLM (f x) * splitPlusCLM (g (reflectFst x)))
      rw [← hcov]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [hf_pt x]
    · have hg_pt (x : EuclideanSpace ℝ (Fin 2)) : g (reflectFst x) = g x := congrFun hgE x
      have hgM_int : Integrable (fun x ↦ splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x))
          volume :=
        ((splitPlusCLM.comp_memLp' hf₂).comp_measurePreserving
          measurePreserving_reflectFst).integrable_mul (splitMinusCLM.comp_memLp' hg₂)
      have hgM_int' : Integrable (fun x ↦ splitPlusCLM (f x) * splitMinusCLM (g x)) volume :=
        (splitPlusCLM.comp_memLp' hf₂).integrable_mul (splitMinusCLM.comp_memLp' hg₂)
      have hgP_int : Integrable (fun x ↦ splitMinusCLM (f x) * splitPlusCLM (g x)) volume :=
        (splitMinusCLM.comp_memLp' hf₂).integrable_mul (splitPlusCLM.comp_memLp' hg₂)
      simp_rw [hg_pt]
      rw [integral_sub hgM_int hgP_int, integral_sub hgM_int' hgP_int]
      congr 1
      have hcov := measurePreserving_reflectFst.integral_comp
        reflectFst.toHomeomorph.measurableEmbedding
        (fun x ↦ splitPlusCLM (f (reflectFst x)) * splitMinusCLM (g x))
      rw [← hcov]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [hg_pt x]
  ext
  · exact quatL2Inner_twoSidedQFT_re hf₁ hf₂ hg₁ hg₂
  · exact quatL2Inner_twoSidedQFT_imI hf₁ hf₂ hg₁ hg₂
  · rw [quatL2Inner_twoSidedQFT_imJ hf₁ hf₂ hg₁ hg₂, hcross_eq, quatL2Inner_def]
    change _ = imJCLM (∫ x, f x * star (g x))
    rw [← imJCLM.integral_comp_comm hint_fg, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hix, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (mul_star_split_coords (f x) (g x)).2.2.1.symm
  · rw [quatL2Inner_twoSidedQFT_imK hf₁ hf₂ hg₁ hg₂, hcross_eq, quatL2Inner_def]
    change _ = imKCLM (∫ x, f x * star (g x))
    rw [← imKCLM.integral_comp_comm hint_fg, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hix]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (mul_star_split_coords (f x) (g x)).2.2.2.symm

/-! ### 3. Schwartz and `L²` differential calculus for `twoSidedQFT` -/

private noncomputable def coordVec (l : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single l (1 : ℝ)

private lemma inner_coordVec (ξ : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) :
    inner ℝ ξ (coordVec l) = ξ l := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases l <;> simp [coordVec]

private lemma splitPlusCLM_postcomp_lineDerivOp (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (v x : EuclideanSpace ℝ (Fin 2)) :
    (∂_{v} (f.postcompCLM splitPlusCLM)) x = splitPlusCLM (∂_{v} f x) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (splitPlusCLM ∘ ⇑f) x v = splitPlusCLM (fderiv ℝ ⇑f x v)
  have hf : DifferentiableAt ℝ (⇑f) x := (f.smooth 1).differentiable one_ne_zero x
  rw [splitPlusCLM.hasFDerivAt.comp x hf.hasFDerivAt |>.fderiv]; rfl

private lemma splitMinusCLM_postcomp_lineDerivOp (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (v x : EuclideanSpace ℝ (Fin 2)) :
    (∂_{v} (f.postcompCLM splitMinusCLM)) x = splitMinusCLM (∂_{v} f x) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (splitMinusCLM ∘ ⇑f) x v = splitMinusCLM (fderiv ℝ ⇑f x v)
  have hf : DifferentiableAt ℝ (⇑f) x := (f.smooth 1).differentiable one_ne_zero x
  rw [splitMinusCLM.hasFDerivAt.comp x hf.hasFDerivAt |>.fderiv]; rfl

private lemma eq_of_split_eq' {q₁ q₂ : ℍ}
    (hp : splitPlusCLM q₁ = splitPlusCLM q₂) (hm : splitMinusCLM q₁ = splitMinusCLM q₂) :
    q₁ = q₂ := by
  rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus q₁,
    eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus q₂, hp, hm]

/-- First partial derivative formula for `twoSidedQFT` along the first coordinate `x₀`:
`twoSidedQFT (∂_{e₀} f) ξ = ((2 * π * ξ 0) • quatI) * twoSidedQFT f ξ`. -/
theorem twoSidedQFT_lineDerivOp_fst (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} f :
        𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) ξ =
      ((2 * Real.pi * ξ 0 : ℝ) • quatI) * twoSidedQFT f ξ := by
  let df : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := ∂_{coordVec 0} f
  have hint_df := df.integrable (μ := volume)
  have hint_f := f.integrable (μ := volume)
  have heq_recomp : ((2 * Real.pi * ξ 0 : ℝ) • quatI) * twoSidedQFT f ξ =
      (2 * Real.pi * ξ 0) • (quatI * twoSidedQFT f ξ) := smul_mul_assoc _ _ _
  change twoSidedQFT df ξ = _
  rw [heq_recomp]
  refine eq_of_split_eq' ?_ ?_
  · rw [splitPlusCLM_twoSidedQFT hint_df ξ, splitPlusCLM.map_smul, splitPlusCLM_quatI_mul,
      splitPlusCLM_twoSidedQFT hint_f ξ]
    let dP : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := ∂_{coordVec 0} (f.postcompCLM splitPlusCLM)
    have hpost : (fun x ↦ splitPlusCLM (df x)) = ⇑dP :=
      funext fun x ↦ (splitPlusCLM_postcomp_lineDerivOp f (coordVec 0) x).symm
    rw [hpost, ← congrFun (SchwartzMap.fourier_coe dP) (reflectSnd ξ),
      SchwartzMap.fourier_lineDerivOp_apply, congrFun (SchwartzMap.fourier_coe _) (reflectSnd ξ),
      inner_coordVec, reflectSnd_apply_zero, Complex.real_smul, smul_eq_mul]
    push_cast; ring_nf; rfl
  · rw [splitMinusCLM_twoSidedQFT hint_df ξ, splitMinusCLM.map_smul, splitMinusCLM_quatI_mul,
      splitMinusCLM_twoSidedQFT hint_f ξ]
    let dM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := ∂_{coordVec 0} (f.postcompCLM splitMinusCLM)
    have hpost : (fun x ↦ splitMinusCLM (df x)) = ⇑dM :=
      funext fun x ↦ (splitMinusCLM_postcomp_lineDerivOp f (coordVec 0) x).symm
    rw [hpost, ← congrFun (SchwartzMap.fourier_coe dM) ξ, SchwartzMap.fourier_lineDerivOp_apply,
      congrFun (SchwartzMap.fourier_coe _) ξ, inner_coordVec, Complex.real_smul, smul_eq_mul]
    push_cast; ring_nf; rfl

/-- First partial derivative formula for `twoSidedQFT` along the second coordinate `x₁`:
`twoSidedQFT (∂_{e₁} f) ξ = twoSidedQFT f ξ * ((2 * π * ξ 1) • quatJ)`. -/
theorem twoSidedQFT_lineDerivOp_snd (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} f :
        𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) ξ =
      twoSidedQFT f ξ * ((2 * Real.pi * ξ 1 : ℝ) • quatJ) := by
  let df : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := ∂_{coordVec 1} f
  have hint_df := df.integrable (μ := volume)
  have hint_f := f.integrable (μ := volume)
  have heq_recomp : twoSidedQFT f ξ * ((2 * Real.pi * ξ 1 : ℝ) • quatJ) =
      (2 * Real.pi * ξ 1) • (twoSidedQFT f ξ * quatJ) := mul_smul_comm _ _ _
  change twoSidedQFT df ξ = _
  rw [heq_recomp]
  refine eq_of_split_eq' ?_ ?_
  · rw [splitPlusCLM_twoSidedQFT hint_df ξ, splitPlusCLM.map_smul, splitPlusCLM_mul_quatJ,
      splitPlusCLM_twoSidedQFT hint_f ξ]
    let dP : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := ∂_{coordVec 1} (f.postcompCLM splitPlusCLM)
    have hpost : (fun x ↦ splitPlusCLM (df x)) = ⇑dP :=
      funext fun x ↦ (splitPlusCLM_postcomp_lineDerivOp f (coordVec 1) x).symm
    rw [hpost, ← congrFun (SchwartzMap.fourier_coe dP) (reflectSnd ξ),
      SchwartzMap.fourier_lineDerivOp_apply, congrFun (SchwartzMap.fourier_coe _) (reflectSnd ξ),
      inner_coordVec, reflectSnd_apply_one, Complex.real_smul, smul_eq_mul]
    push_cast; ring_nf; rfl
  · rw [splitMinusCLM_twoSidedQFT hint_df ξ, splitMinusCLM.map_smul, splitMinusCLM_mul_quatJ,
      splitMinusCLM_twoSidedQFT hint_f ξ]
    let dM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := ∂_{coordVec 1} (f.postcompCLM splitMinusCLM)
    have hpost : (fun x ↦ splitMinusCLM (df x)) = ⇑dM :=
      funext fun x ↦ (splitMinusCLM_postcomp_lineDerivOp f (coordVec 1) x).symm
    rw [hpost, ← congrFun (SchwartzMap.fourier_coe dM) ξ, SchwartzMap.fourier_lineDerivOp_apply,
      congrFun (SchwartzMap.fourier_coe _) ξ, inner_coordVec, Complex.real_smul, smul_eq_mul]
    push_cast; ring_nf; rfl

/-- Iterated partial derivative theorem for `twoSidedQFT` on Schwartz functions:
`twoSidedQFT (∂_{e₀}^[m] (∂_{e₁}^[n] f)) ξ =
  (2π)^{m+n} (ξ₀ • i)^m * twoSidedQFT f ξ * (ξ₁ • j)^n`. -/
theorem twoSidedQFT_iteratedLineDerivOp (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (m n : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})^[m]
        ((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)})^[n] f) :
        𝓢(EuclideanSpace ℝ (Fin 2), ℍ))) ξ =
      ((2 * Real.pi) ^ (m + n)) •
        ((ξ 0 • quatI) ^ m * twoSidedQFT f ξ * (ξ 1 • quatJ) ^ n) := by
  induction m generalizing f with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add, pow_zero, one_mul]
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', twoSidedQFT_lineDerivOp_snd, ih]
      have hs : (2 * Real.pi * ξ 1 : ℝ) • quatJ = (2 * Real.pi) • (ξ 1 • quatJ) := by
        rw [smul_smul]
      rw [hs, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      congr 2
  | succ m ih =>
    rw [Function.iterate_succ_apply', twoSidedQFT_lineDerivOp_fst, ih]
    have hcomm : (ξ 0 • quatI) * (ξ 0 • quatI) ^ m = (ξ 0 • quatI) ^ (m + 1) := by
      rw [pow_succ']
    calc ((2 * Real.pi * ξ 0) • quatI) *
            (((2 * Real.pi) ^ (m + n)) •
              ((ξ 0 • quatI) ^ m * twoSidedQFT (⇑f) ξ * (ξ 1 • quatJ) ^ n))
        = ((2 * Real.pi) ^ (m + 1 + n)) •
            (((ξ 0 • quatI) * (ξ 0 • quatI) ^ m) * twoSidedQFT (⇑f) ξ * (ξ 1 • quatJ) ^ n) := by
          have hs : (2 * Real.pi * ξ 0 : ℝ) • quatI = (2 * Real.pi) • (ξ 0 • quatI) := by
            rw [smul_smul]
          rw [hs, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc, pow_add,
            pow_add, pow_succ]
          congr 1; ring
      _ = ((2 * Real.pi) ^ (m + 1 + n)) •
            ((ξ 0 • quatI) ^ (m + 1) * twoSidedQFT (⇑f) ξ * (ξ 1 • quatJ) ^ n) := by
          rw [hcomm]

/-- Laplacian formula for `twoSidedQFT` on quaternionic Schwartz space:
`twoSidedQFT (Δ f) ξ = -((2 * π)^2 * ‖ξ‖^2) • twoSidedQFT f ξ`. -/
theorem twoSidedQFT_laplacian (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT ((Δ f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))) ξ =
      -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) • twoSidedQFT f ξ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let d0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := ∂_{coordVec 0} (∂_{coordVec 0} f)
  let d1 : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := ∂_{coordVec 1} (∂_{coordVec 1} f)
  have hlap : (Δ f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) = d0 + d1 := by
    rw [SchwartzMap.laplacian_eq_sum b f, Fin.sum_univ_two]
    simp [b, coordVec, d0, d1]
  have hd0 : ⇑(d0 + d1) = ⇑d0 + ⇑d1 := rfl
  have hint0 := d0.integrable (μ := volume)
  have hint1 := d1.integrable (μ := volume)
  have h0 : twoSidedQFT (⇑d0) ξ = -((2 * Real.pi) ^ 2 * ξ 0 ^ 2) • twoSidedQFT f ξ := by
    dsimp only [d0, coordVec]
    rw [twoSidedQFT_lineDerivOp_fst, twoSidedQFT_lineDerivOp_fst, ← mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, quatI_mul_quatI, smul_neg, neg_mul, neg_smul, smul_mul_assoc,
      one_mul]
    congr 2; ring
  have h1 : twoSidedQFT (⇑d1) ξ = -((2 * Real.pi) ^ 2 * ξ 1 ^ 2) • twoSidedQFT f ξ := by
    dsimp only [d1, coordVec]
    rw [twoSidedQFT_lineDerivOp_snd, twoSidedQFT_lineDerivOp_snd, mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_smul, quatJ_mul_quatJ, smul_neg, mul_neg, neg_smul, mul_smul_comm,
      mul_one]
    congr 2; ring
  rw [hlap, hd0, twoSidedQFT_add hint0 hint1, h0, h1, ← add_smul,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-! ### 4. Planar `SO(2)` transformation law and rotation-averaged admissibility -/

/-- **`SO(2)` transformation formula for `twoSidedQFT`**: for `f ∈ L¹(ℝ², ℍ)` and planar
rotation `rot2D θ`,
`twoSidedQFT (f ∘ rot2D θ) ξ =
  (1/2) • (f̂(rot2D θ ξ) + f̂(rot2D (-θ) ξ) - i (f̂(rot2D θ ξ) - f̂(rot2D (-θ) ξ)) j)`. -/
theorem twoSidedQFT_comp_rot2D {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (fun x ↦ f (rot2D θ x)) ξ =
      (1 / 2 : ℝ) •
        (twoSidedQFT f (rot2D θ ξ) + twoSidedQFT f (rot2D (-θ) ξ) -
          quatI * (twoSidedQFT f (rot2D θ ξ) - twoSidedQFT f (rot2D (-θ) ξ)) * quatJ) := by
  have hfr : Integrable (fun x ↦ f (rot2D θ x)) volume :=
    (measurePreserving_rot2D θ).integrable_comp_of_integrable hf
  refine eq_of_split_eq' ?_ ?_
  · simp only [splitPlusCLM.map_smul, map_sub, map_add, splitPlusCLM_mul_quatJ,
      splitPlusCLM_quatI_mul, splitPlusCLM_twoSidedQFT hfr, splitPlusCLM_twoSidedQFT hf]
    have hP_rot : 𝓕 (fun x ↦ splitPlusCLM (f (rot2D θ x))) (reflectSnd ξ) =
        𝓕 (fun x ↦ splitPlusCLM (f x)) (rot2D θ (reflectSnd ξ)) :=
      Real.fourier_comp_linearIsometry (rot2D θ) (splitPlusCLM ∘ f) (reflectSnd ξ)
    have hswap : rot2D θ (reflectSnd ξ) = reflectSnd (rot2D (-θ) ξ) := by
      have h := reflectSnd_rot2D (-θ) ξ
      rw [neg_neg] at h
      exact h.symm
    rw [hP_rot, hswap, Complex.real_smul]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [splitMinusCLM.map_smul, map_sub, map_add, splitMinusCLM_mul_quatJ,
      splitMinusCLM_quatI_mul, splitMinusCLM_twoSidedQFT hfr, splitMinusCLM_twoSidedQFT hf]
    have hM_rot : 𝓕 (fun x ↦ splitMinusCLM (f (rot2D θ x))) ξ =
        𝓕 (fun x ↦ splitMinusCLM (f x)) (rot2D θ ξ) :=
      Real.fourier_comp_linearIsometry (rot2D θ) (splitMinusCLM ∘ f) ξ
    rw [hM_rot, Complex.real_smul]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Norm-squared decomposition of the rotated `twoSidedQFT` under `splitPlusCLM` and
`splitMinusCLM`. -/
theorem norm_twoSidedQFT_comp_rot2D_sq {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) ξ‖ ^ 2 =
      ‖splitPlusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2 +
        ‖splitMinusCLM (twoSidedQFT f (rot2D (-θ) ξ))‖ ^ 2 := by
  have hfr : Integrable (fun x ↦ f (rot2D (-θ) x)) volume :=
    (measurePreserving_rot2D (-θ)).integrable_comp_of_integrable hf
  rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]
  congr 1
  · congr 1
    rw [splitPlusCLM_twoSidedQFT hfr ξ, splitPlusCLM_twoSidedQFT hf (rot2D θ ξ)]
    have hP_rot : 𝓕 (fun x ↦ splitPlusCLM (f (rot2D (-θ) x))) (reflectSnd ξ) =
        𝓕 (fun x ↦ splitPlusCLM (f x)) (rot2D (-θ) (reflectSnd ξ)) :=
      Real.fourier_comp_linearIsometry (rot2D (-θ)) (splitPlusCLM ∘ f) (reflectSnd ξ)
    have hswap : rot2D (-θ) (reflectSnd ξ) = reflectSnd (rot2D θ ξ) := by
      have h := reflectSnd_rot2D θ ξ
      exact h.symm
    rw [hP_rot, hswap]
  · congr 1
    rw [splitMinusCLM_twoSidedQFT hfr ξ, splitMinusCLM_twoSidedQFT hf (rot2D (-θ) ξ)]
    have hM_rot : 𝓕 (fun x ↦ splitMinusCLM (f (rot2D (-θ) x))) ξ =
        𝓕 (fun x ↦ splitMinusCLM (f x)) (rot2D (-θ) ξ) :=
      Real.fourier_comp_linearIsometry (rot2D (-θ)) (splitMinusCLM ∘ f) ξ
    rw [hM_rot]

private lemma continuous_norm_splitPlusCLM_sq :
    Continuous (fun q : ℍ ↦ ‖splitPlusCLM q‖ ^ 2) :=
  Continuous.pow (Continuous.norm splitPlusCLM.continuous) 2

private lemma continuous_norm_splitMinusCLM_sq :
    Continuous (fun q : ℍ ↦ ‖splitMinusCLM q‖ ^ 2) :=
  Continuous.pow (Continuous.norm splitMinusCLM.continuous) 2

private lemma continuous_rot2D_right (ξ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : ℝ ↦ rot2D θ ξ) := by
  have hpi : Continuous (fun θ : ℝ ↦
      ![Real.cos θ * ξ 0 - Real.sin θ * ξ 1, Real.sin θ * ξ 0 + Real.cos θ * ξ 1]) :=
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

/-- Angular average over `(0, 2π)` of `‖twoSidedQFT (f ∘ rot2D (-θ)) ξ‖^2` equals the
angular average of `‖twoSidedQFT f (rot2D θ ξ)‖^2`. -/
theorem intervalIntegral_norm_twoSidedQFT_comp_rot2D_sq {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) ξ‖ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖twoSidedQFT f (rot2D θ ξ)‖ ^ 2 := by
  have hcontF : Continuous (twoSidedQFT f) := continuous_twoSidedQFT hf
  have hcontP : Continuous (fun θ : ℝ ↦ ‖splitPlusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2) :=
    continuous_norm_splitPlusCLM_sq.comp (hcontF.comp (continuous_rot2D_right ξ))
  have hcontM : Continuous (fun θ : ℝ ↦ ‖splitMinusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2) :=
    continuous_norm_splitMinusCLM_sq.comp (hcontF.comp (continuous_rot2D_right ξ))
  have hcontM_neg : Continuous (fun θ : ℝ ↦ ‖splitMinusCLM (twoSidedQFT f (rot2D (-θ) ξ))‖ ^ 2) :=
    hcontM.comp continuous_neg
  have hperM : Function.Periodic (fun θ : ℝ ↦ ‖splitMinusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2)
      (2 * Real.pi) := fun θ ↦ by dsimp only; rw [rot2D_add_two_pi]
  have hneg_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖splitMinusCLM (twoSidedQFT f (rot2D (-θ) ξ))‖ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖splitMinusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2 := by
    let g : ℝ → ℝ := fun θ ↦ ‖splitMinusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), g (-θ)) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), g (-θ)) = ∫ θ in (-(2 * Real.pi))..0, g θ := by
      have h := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 2 * Real.pi)
      rwa [neg_zero] at h
    have h2 : (∫ θ in (-(2 * Real.pi))..0, g θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      have hp := hperM.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      rwa [neg_add_cancel, zero_add] at hp
    exact h1.trans h2
  have h_eq_integrand :
      (fun θ : ℝ ↦ ‖twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) ξ‖ ^ 2) =
        fun θ : ℝ ↦ ‖splitPlusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2 +
          ‖splitMinusCLM (twoSidedQFT f (rot2D (-θ) ξ))‖ ^ 2 :=
    funext fun θ ↦ norm_twoSidedQFT_comp_rot2D_sq hf θ ξ
  have h_rhs_integrand :
      (fun θ : ℝ ↦ ‖twoSidedQFT f (rot2D θ ξ)‖ ^ 2) =
        fun θ : ℝ ↦ ‖splitPlusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2 +
          ‖splitMinusCLM (twoSidedQFT f (rot2D θ ξ))‖ ^ 2 :=
    funext fun θ ↦ norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFT f (rot2D θ ξ))
  rw [h_eq_integrand, h_rhs_integrand,
    intervalIntegral.integral_add
      (hcontP.intervalIntegrable _ _) (hcontM_neg.intervalIntegrable _ _),
    hneg_int,
    intervalIntegral.integral_add (hcontP.intervalIntegrable _ _) (hcontM.intervalIntegrable _ _)]

/-- Rotation-averaged admissibility integral over `(0, ∞) × (0, 2π)` equals the weighted
frequency-space `L²` integral `∫⁻ η, ENNReal.ofReal (‖twoSidedQFT f η‖^2 * ‖η‖⁻¹ ^ 2)`,
independently of the nonzero direction `ξ ≠ 0`. -/
theorem lintegral_rot_twoSidedQFT_eq {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹) *
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) (a • ξ)‖ ^ 2)) =
      ∫⁻ η : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2) := by
  let r₀ : ℝ := ‖ξ‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hξ
  let z : ℂ := (ξ 0 : ℂ) + (ξ 1 : ℂ) * Complex.I
  let α : ℝ := Complex.arg z
  have hξ_polar : ξ = polarVec2D r₀ α := by
    have hnorm_c : ‖z‖ = r₀ := by
      have hz_sq : Complex.normSq z = r₀ ^ 2 := by
        rw [Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [z, sq]
      rw [Complex.norm_def, hz_sq, Real.sqrt_sq hr₀.le]
    have hre_im := Complex.norm_mul_cos_arg z
    have him_im := Complex.norm_mul_sin_arg z
    have hz_re : z.re = ξ 0 := by simp [z]
    have hz_im : z.im = ξ 1 := by simp [z]
    rw [hnorm_c, hz_re] at hre_im
    rw [hnorm_c, hz_im] at him_im
    ext i; fin_cases i <;> simp [polarVec2D_def, α, hre_im, him_im]
  have hcontF : Continuous (twoSidedQFT f) := continuous_twoSidedQFT hf
  have htheta_eq (a : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) (a • ξ)‖ ^ 2) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ‖twoSidedQFT f (polarVec2D (a * r₀) ψ)‖ ^ 2 := by
    rw [intervalIntegral_norm_twoSidedQFT_comp_rot2D_sq hf (a • ξ)]
    have hpt (θ : ℝ) : rot2D θ (a • ξ) = polarVec2D (a * r₀) (α + θ) := by
      rw [map_smul, hξ_polar, rot2D_polarVec2D, smul_polarVec2D]
    simp_rw [hpt]
    have hper : Function.Periodic (fun ψ : ℝ ↦ ‖twoSidedQFT f (polarVec2D (a * r₀) ψ)‖ ^ 2)
        (2 * Real.pi) := fun ψ ↦ by dsimp only; rw [periodic_polarVec2D]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun ψ : ℝ ↦ ‖twoSidedQFT f (polarVec2D (a * r₀) ψ)‖ ^ 2) α (a := 0) (b := 2 * Real.pi)
    rw [add_zero] at hcomp
    have h2 := (hper.intervalIntegral_add_eq 0 α).symm
    rw [zero_add] at h2
    exact hcomp.trans h2
  have hlhs_rw : (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹) *
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) (a • ξ)‖ ^ 2)) =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ‖twoSidedQFT f (polarVec2D (a * r₀) ψ)‖ ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    have ha0 : 0 < a := ha
    rw [htheta_eq a, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha0.le)]
  rw [hlhs_rw]
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r *
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), ‖twoSidedQFT f (polarVec2D r ψ)‖ ^ 2 * r⁻¹ ^ 2)
  have hscale_r : (∫⁻ a in Ioi (0 : ℝ), g (r₀ * a) * ENNReal.ofReal (a ^ (0 : ℝ))) =
      ENNReal.ofReal (r₀ ^ (-((0 : ℝ) + 1))) *
        ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (0 : ℝ)) :=
    TauCeti.setLIntegral_comp_mul_left_mul_rpow g hr₀ measurableSet_Ioi
      (fun s ↦ ⟨fun hs ↦ mul_pos hr₀ hs, fun hs ↦ pos_of_mul_pos_right hs hr₀.le⟩)
      Ioi_subset_Ici_self 0
  simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add, Real.rpow_neg_one] at hscale_r
  have hgr_eq : (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ‖twoSidedQFT f (polarVec2D (a * r₀) ψ)‖ ^ 2)) =
      ENNReal.ofReal r₀ * ∫⁻ a in Ioi (0 : ℝ), g (r₀ * a) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal r₀) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    have ha0 : 0 < a := ha
    dsimp only [g]
    rw [mul_comm a r₀, ← ENNReal.ofReal_mul hr₀.le, intervalIntegral.integral_mul_const]
    congr 1
    field_simp [ha0.ne', hr₀.ne']
  have hpolar_rhs : (∫⁻ η : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2)) =
      ∫⁻ r in Ioi (0 : ℝ), g r := by
    have hmeas_int : Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((hcontF.norm.pow 2).measurable).mul (continuous_norm.measurable.inv.pow_const 2))
    rw [lintegral_eq_polar_euclideanFinTwo hmeas_int]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    let F : ℝ → ℝ≥0∞ := fun ψ ↦ ENNReal.ofReal (‖twoSidedQFT f (polarVec2D r ψ)‖ ^ 2 * r⁻¹ ^ 2)
    have hper_F : Function.Periodic F (2 * Real.pi) := fun ψ ↦ by
      dsimp only [F]; rw [periodic_polarVec2D]
    have hshift_pi : (∫⁻ ψ in Ioc (-Real.pi) Real.pi, F ψ) =
        ∫⁻ ψ in Ioc (0 : ℝ) (2 * Real.pi), F ψ := by
      have hsplit_lhs : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi :=
        (Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
      have hsplit_rhs : Ioc (0 : ℝ) (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
        (Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
      have hd1 : Disjoint (Ioc (-Real.pi) 0) (Ioc 0 Real.pi) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
      have hd2 : Disjoint (Ioc 0 Real.pi) (Ioc Real.pi (2 * Real.pi)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
      rw [hsplit_lhs, hsplit_rhs,
        lintegral_union measurableSet_Ioc hd1,
        lintegral_union measurableSet_Ioc hd2,
        add_comm]
      congr 1
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_add_right_eq_self _ (-(2 * Real.pi))]
      refine lintegral_congr fun ψ ↦ ?_
      by_cases hmem : ψ ∈ Ioc Real.pi (2 * Real.pi)
      · have hmem' : ψ + -(2 * Real.pi) ∈ Ioc (-Real.pi) 0 := by
          rcases hmem with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        rw [indicator_of_mem hmem', indicator_of_mem hmem]
        have hp : F (ψ + -(2 * Real.pi) + 2 * Real.pi) = F (ψ + -(2 * Real.pi)) :=
          hper_F (ψ + -(2 * Real.pi))
        rw [neg_add_cancel_right] at hp
        exact hp.symm
      · have hmem' : ψ + -(2 * Real.pi) ∉ Ioc (-Real.pi) 0 := by
          intro h; apply hmem; rcases h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        rw [indicator_of_notMem hmem', indicator_of_notMem hmem]
    have hcont_ψ : Continuous (fun ψ : ℝ ↦ ‖twoSidedQFT f (polarVec2D r ψ)‖ ^ 2 * r⁻¹ ^ 2) := by
      have h1 : Continuous (polarVec2D r) := continuous_polarVec2D_right r
      fun_prop
    have hio : IntegrableOn (fun ψ : ℝ ↦ ‖twoSidedQFT f (polarVec2D r ψ)‖ ^ 2 * r⁻¹ ^ 2)
        (Ioc 0 (2 * Real.pi)) volume := hcont_ψ.integrableOn_Ioc
    have hofReal_int :
        ENNReal.ofReal (∫ ψ in Ioc 0 (2 * Real.pi),
          ‖twoSidedQFT f (polarVec2D r ψ)‖ ^ 2 * r⁻¹ ^ 2) =
        ∫⁻ ψ in Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (‖twoSidedQFT f (polarVec2D r ψ)‖ ^ 2 * r⁻¹ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal hio
        (ae_of_all (volume.restrict (Ioc 0 (2 * Real.pi))) fun ψ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hofReal_int
    dsimp only [g]
    rw [ENNReal.ofReal_mul hr0.le, hofReal_int, ← hshift_pi]
    congr 1
    rw [MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun ψ _ ↦ ?_
    dsimp only [F]
    rw [norm_polarVec2D_of_nonneg hr0.le]
  rw [hgr_eq, hscale_r, ← mul_assoc, ← ENNReal.ofReal_mul hr₀.le,
    mul_inv_cancel₀ hr₀.ne', ENNReal.ofReal_one, one_mul, hpolar_rhs]

/-- Characterization of quaternions commuting with `quatJ` applied to rotational QFTs:
`twoSidedQFT (f ∘ rot2D (-θ)) ξ` commutes with `quatJ` if and only if its `imI` and `imK`
components vanish. -/
theorem twoSidedQFT_radial_of_rot_commutesJ {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) ξ * quatJ =
        quatJ * twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) ξ ↔
      (twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) ξ).imI = 0 ∧
        (twoSidedQFT (fun x ↦ f (rot2D (-θ) x)) ξ).imK = 0 :=
  commutesJ_iff _

/-- Left `ℍ`-module closure of finite admissibility constants: if `f` has finite weighted
frequency energy `∫⁻ η, ENNReal.ofReal (‖twoSidedQFT f η‖^2 * ‖η‖⁻¹ ^ 2) < ⊤`, then so does
`x ↦ c * f x` for every `c : ℍ`. -/
theorem lintegral_twoSidedQFT_quat_mul_le (c : ℍ) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) :
    (∫⁻ η : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖twoSidedQFT (fun x ↦ c * f x) η‖ ^ 2 * ‖η‖⁻¹ ^ 2)) ≤
      ENNReal.ofReal (4 * ‖c‖ ^ 2) *
        ∫⁻ η : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2) := by
  let c₁ : ℍ := (c.re : ℍ) + c.imI • quatI
  let c₂ : ℍ := c.imJ • quatJ + c.imK • quatK
  have hc₁_le : ‖c₁‖ ≤ ‖c‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_eq_sqrt_real_inner, inner_self,
      normSq_def', norm_eq_sqrt_real_inner, inner_self, normSq_def',
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp [c₁]
    nlinarith [sq_nonneg c.imJ, sq_nonneg c.imK]
  have hc₂_le : ‖c₂‖ ≤ ‖c‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_eq_sqrt_real_inner, inner_self,
      normSq_def', norm_eq_sqrt_real_inner, inner_self, normSq_def',
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp [c₂]
    nlinarith [sq_nonneg c.re, sq_nonneg c.imI]
  have hpt (η : EuclideanSpace ℝ (Fin 2)) :
      ‖twoSidedQFT (fun x ↦ c * f x) η‖ ^ 2 * ‖η‖⁻¹ ^ 2 ≤
        (2 * ‖c‖ ^ 2) * (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2) +
          (2 * ‖c‖ ^ 2) * (‖twoSidedQFT f (reflectFst η)‖ ^ 2 * ‖reflectFst η‖⁻¹ ^ 2) := by
    rw [twoSidedQFT_quat_left_mul c hf η, norm_reflectFst]
    have htri : ‖c₁ * twoSidedQFT f η + c₂ * twoSidedQFT f (reflectFst η)‖ ≤
        ‖c‖ * ‖twoSidedQFT f η‖ + ‖c‖ * ‖twoSidedQFT f (reflectFst η)‖ := by
      calc ‖c₁ * twoSidedQFT f η + c₂ * twoSidedQFT f (reflectFst η)‖
          ≤ ‖c₁ * twoSidedQFT f η‖ + ‖c₂ * twoSidedQFT f (reflectFst η)‖ := norm_add_le _ _
        _ = ‖c₁‖ * ‖twoSidedQFT f η‖ + ‖c₂‖ * ‖twoSidedQFT f (reflectFst η)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖c‖ * ‖twoSidedQFT f η‖ + ‖c‖ * ‖twoSidedQFT f (reflectFst η)‖ := by gcongr
    have hsq : ‖c₁ * twoSidedQFT f η + c₂ * twoSidedQFT f (reflectFst η)‖ ^ 2 ≤
        (2 * ‖c‖ ^ 2) * ‖twoSidedQFT f η‖ ^ 2 +
          (2 * ‖c‖ ^ 2) * ‖twoSidedQFT f (reflectFst η)‖ ^ 2 := by
      calc ‖c₁ * twoSidedQFT f η + c₂ * twoSidedQFT f (reflectFst η)‖ ^ 2
          ≤ (‖c‖ * ‖twoSidedQFT f η‖ + ‖c‖ * ‖twoSidedQFT f (reflectFst η)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (‖c‖ * ‖twoSidedQFT f η‖) ^ 2 + 2 * (‖c‖ * ‖twoSidedQFT f (reflectFst η)‖) ^ 2 := by
            nlinarith [sq_nonneg (‖c‖ * ‖twoSidedQFT f η‖ - ‖c‖ * ‖twoSidedQFT f (reflectFst η)‖)]
        _ = _ := by ring
    calc ‖c₁ * twoSidedQFT f η + c₂ * twoSidedQFT f (reflectFst η)‖ ^ 2 * ‖η‖⁻¹ ^ 2
        ≤ ((2 * ‖c‖ ^ 2) * ‖twoSidedQFT f η‖ ^ 2 +
            (2 * ‖c‖ ^ 2) * ‖twoSidedQFT f (reflectFst η)‖ ^ 2) * ‖η‖⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by ring
  have hcontF : Continuous (twoSidedQFT f) := continuous_twoSidedQFT hf
  have hmeas_base : Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((hcontF.norm.pow 2).measurable).mul (continuous_norm.measurable.inv.pow_const 2))
  have hmeas_refl : Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (‖twoSidedQFT f (reflectFst η)‖ ^ 2 * ‖reflectFst η‖⁻¹ ^ 2)) :=
    hmeas_base.comp reflectFst.continuous.measurable
  have hrefl_eq : (∫⁻ η : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖twoSidedQFT f (reflectFst η)‖ ^ 2 * ‖reflectFst η‖⁻¹ ^ 2)) =
      ∫⁻ η : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2) :=
    measurePreserving_reflectFst.lintegral_comp_emb reflectFst.toHomeomorph.measurableEmbedding
      (fun η ↦ ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2))
  calc (∫⁻ η : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (‖twoSidedQFT (fun x ↦ c * f x) η‖ ^ 2 * ‖η‖⁻¹ ^ 2))
      ≤ ∫⁻ η : EuclideanSpace ℝ (Fin 2),
          (ENNReal.ofReal (2 * ‖c‖ ^ 2) *
              ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2) +
            ENNReal.ofReal (2 * ‖c‖ ^ 2) *
              ENNReal.ofReal (‖twoSidedQFT f (reflectFst η)‖ ^ 2 * ‖reflectFst η‖⁻¹ ^ 2)) := by
        refine lintegral_mono fun η ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt η)
    _ = ENNReal.ofReal (2 * ‖c‖ ^ 2) *
          (∫⁻ η, ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2)) +
        ENNReal.ofReal (2 * ‖c‖ ^ 2) *
          (∫⁻ η, ENNReal.ofReal (‖twoSidedQFT f (reflectFst η)‖ ^ 2 * ‖reflectFst η‖⁻¹ ^ 2)) := by
        rw [lintegral_add_left (hmeas_base.const_mul _), lintegral_const_mul _ hmeas_base,
          lintegral_const_mul _ hmeas_refl]
    _ = ENNReal.ofReal (4 * ‖c‖ ^ 2) *
          ∫⁻ η, ENNReal.ofReal (‖twoSidedQFT f η‖ ^ 2 * ‖η‖⁻¹ ^ 2) := by
        rw [hrefl_eq, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

end Quaternion
