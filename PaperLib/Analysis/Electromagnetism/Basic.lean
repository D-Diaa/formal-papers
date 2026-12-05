module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Three-Dimensional Electromagnetic Vector Calculus and Time-Harmonic Maxwell Equations

This module develops real and complex three-dimensional vector algebra, cofactor cross-product
identities, classical Fr\'echet-derivative curl/divergence/gradient calculus, transverse plane
waves, regular electromagnetic media, the $H(\mathrm{curl}; \Omega)$ space, tangential boundary
traces, and time-harmonic Maxwell equations (for real dissipative and complex material tensors),
together with explicit `[Nontrivial]` positive and negative witnesses.

## Main declarations

* Carriers and geometry: `Electromagnetism.Vec3R`, `Electromagnetism.Vec3C`,
  `Electromagnetism.Mat3R`, `Electromagnetism.Mat3C`, `Electromagnetism.stdBasisR`,
  `Electromagnetism.realToComplexVec`, `Electromagnetism.realToComplexMat`,
  `Electromagnetism.normSqR`, `Electromagnetism.euclidNormR`, `Electromagnetism.unitRadialNormal`,
  `Electromagnetism.quadFormR`, `Electromagnetism.hermitianDot`,
  `Electromagnetism.complexVecNormSq`, `Electromagnetism.norm_hermitianDot_le`.
* Algebraic cofactor identities (over any `[CommRing R]`):
  `Electromagnetism.mulVec_crossProduct_transpose_mulVec`,
  `Electromagnetism.transpose_mulVec_crossProduct_mulVec`,
  `Electromagnetism.mulVec_crossProduct_of_mul_eq_one`,
  `Electromagnetism.crossProduct_transpose_mulVec_of_mul_eq_one`,
  `Electromagnetism.crossProduct_self_crossProduct_of_unit_of_ortho`.
* Complex 3D differential calculus: `Electromagnetism.partialDerivC`, `Electromagnetism.grad3DC`,
  `Electromagnetism.curl3DC`, `Electromagnetism.div3DC`, `Electromagnetism.curlCurl3DC`,
  `Electromagnetism.curl3DC_smul_field`, `Electromagnetism.curl3DC_grad3DC`,
  `Electromagnetism.div3DC_curl3DC`.
* Plane waves: `Electromagnetism.planeWavePhase`, `Electromagnetism.planeWaveField`,
  `Electromagnetism.planeWaveMagneticField`, `Electromagnetism.curl3DC_planeWaveField`,
  `Electromagnetism.curl3DC_planeWaveMagneticField`,
  `Electromagnetism.satisfiesFreeSpaceMaxwell_planeWave`.
* Media, $H(\mathrm{curl})$, and Maxwell equations: `Electromagnetism.IsRegularEMMedium`,
  `Electromagnetism.relPermittivity`, `Electromagnetism.MemHCurl`,
  `Electromagnetism.tangentialTrace`, `Electromagnetism.SatisfiesComplexMaxwellEquations`,
  `Electromagnetism.SatisfiesMaxwellEquations`, `Electromagnetism.SatisfiesFreeSpaceMaxwell`,
  and positive/negative witnesses for every predicate.
-/

@[expose] public section

namespace Electromagnetism

open Matrix MeasureTheory
open scoped Matrix

/-! ### Carriers, Standard Basis, and Real-to-Complex Embeddings -/

section CarriersAndGeometry

/-- Three-dimensional real coordinate vector space $\mathbb{R}^3$. -/
abbrev Vec3R : Type := Fin 3 → ℝ

/-- Three-dimensional complex coordinate vector space $\mathbb{C}^3$. -/
abbrev Vec3C : Type := Fin 3 → ℂ

/-- Space of $3 \times 3$ real matrices $\mathbb{R}^{3 \times 3}$. -/
abbrev Mat3R : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Space of $3 \times 3$ complex matrices $\mathbb{C}^{3 \times 3}$. -/
abbrev Mat3C : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- The $i$-th standard basis vector $e_i \in \mathbb{R}^3$. -/
def stdBasisR (i : Fin 3) : Vec3R := Pi.single i 1

lemma stdBasisR_def (i : Fin 3) : stdBasisR i = Pi.single i 1 := rfl

@[simp, grind =] lemma stdBasisR_apply (i j : Fin 3) : stdBasisR i j = if j = i then 1 else 0 := by
  simp [stdBasisR, Pi.single_apply]

/-- Coordinatewise embedding $\mathbb{R}^3 \hookrightarrow \mathbb{C}^3$. -/
def realToComplexVec (v : Vec3R) : Vec3C := fun i ↦ (v i : ℂ)

lemma realToComplexVec_def (v : Vec3R) : realToComplexVec v = fun i ↦ (v i : ℂ) := rfl

@[simp, grind =] lemma realToComplexVec_apply (v : Vec3R) (i : Fin 3) :
    realToComplexVec v i = (v i : ℂ) := rfl

@[simp] lemma realToComplexVec_zero : realToComplexVec 0 = 0 := by ext i; simp

lemma realToComplexVec_add (u v : Vec3R) :
    realToComplexVec (u + v) = realToComplexVec u + realToComplexVec v := by ext i; simp

lemma realToComplexVec_sub (u v : Vec3R) :
    realToComplexVec (u - v) = realToComplexVec u - realToComplexVec v := by ext i; simp

lemma realToComplexVec_neg (v : Vec3R) : realToComplexVec (-v) = -realToComplexVec v := by
  ext i; simp

lemma realToComplexVec_smul (c : ℝ) (v : Vec3R) :
    realToComplexVec (c • v) = (c : ℂ) • realToComplexVec v := by ext i; simp

/-- Compatibility of `realToComplexVec` with the three-dimensional cross product. -/
theorem realToComplexVec_crossProduct (u v : Vec3R) :
    realToComplexVec (u ⨯₃ v) = realToComplexVec u ⨯₃ realToComplexVec v := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Compatibility of `realToComplexVec` with the dot product. -/
theorem realToComplexVec_dotProduct (u v : Vec3R) :
    realToComplexVec u ⬝ᵥ realToComplexVec v = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Entrywise embedding $\mathbb{R}^{3 \times 3} \hookrightarrow \mathbb{C}^{3 \times 3}$. -/
def realToComplexMat (A : Mat3R) : Mat3C := Matrix.of fun i j ↦ (A i j : ℂ)

lemma realToComplexMat_def (A : Mat3R) :
    realToComplexMat A = Matrix.of fun i j ↦ (A i j : ℂ) := rfl

@[simp, grind =] lemma realToComplexMat_apply (A : Mat3R) (i j : Fin 3) :
    realToComplexMat A i j = (A i j : ℂ) := rfl

@[simp] lemma realToComplexMat_zero : realToComplexMat 0 = 0 := by ext i j; simp

@[simp] lemma realToComplexMat_one : realToComplexMat 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma realToComplexMat_add (A B : Mat3R) :
    realToComplexMat (A + B) = realToComplexMat A + realToComplexMat B := by ext i j; simp

lemma realToComplexMat_sub (A B : Mat3R) :
    realToComplexMat (A - B) = realToComplexMat A - realToComplexMat B := by ext i j; simp

lemma realToComplexMat_neg (A : Mat3R) : realToComplexMat (-A) = -realToComplexMat A := by
  ext i j; simp

/-- Multiplicativity of `realToComplexMat`. -/
theorem realToComplexMat_mul (A B : Mat3R) :
    realToComplexMat (A * B) = realToComplexMat A * realToComplexMat B := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Compatibility of `realToComplexMat` with matrix transposition. -/
theorem realToComplexMat_transpose (A : Mat3R) : realToComplexMat Aᵀ = (realToComplexMat A)ᵀ := by
  ext i j; simp

/-- Compatibility of `realToComplexMat` with real scalar multiplication. -/
theorem realToComplexMat_smul (c : ℝ) (A : Mat3R) :
    realToComplexMat (c • A) = (c : ℂ) • realToComplexMat A := by ext i j; simp

/-- Compatibility of `realToComplexMat` with matrix-vector multiplication. -/
theorem realToComplexMat_mulVec (A : Mat3R) (v : Vec3R) :
    realToComplexMat A *ᵥ realToComplexVec v = realToComplexVec (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Compatibility of `realToComplexMat` with the determinant. -/
theorem realToComplexMat_det (A : Mat3R) : (realToComplexMat A).det = (A.det : ℂ) := by
  simp [Matrix.det_fin_three]

/-- Squared Euclidean norm $\|x\|_2^2 = x \cdot x$ on $\mathbb{R}^3$. -/
def normSqR (x : Vec3R) : ℝ := x ⬝ᵥ x

lemma normSqR_def (x : Vec3R) : normSqR x = x ⬝ᵥ x := rfl

@[grind =] lemma normSqR_apply (x : Vec3R) : normSqR x = x ⬝ᵥ x := rfl

@[simp] lemma normSqR_zero : normSqR 0 = 0 := by simp [normSqR]

@[simp] lemma normSqR_neg (x : Vec3R) : normSqR (-x) = normSqR x := by simp [normSqR]

/-- Explicit coordinate sum formula $\|x\|_2^2 = x_0^2 + x_1^2 + x_2^2$. -/
theorem normSqR_eq_sum_sq (x : Vec3R) : normSqR x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [normSqR, dotProduct, Fin.sum_univ_three, sq]

@[simp] lemma normSqR_smul (c : ℝ) (x : Vec3R) : normSqR (c • x) = c ^ 2 * normSqR x := by
  simp only [normSqR_eq_sum_sq, Pi.smul_apply, smul_eq_mul]; ring

/-- Non-negativity of `normSqR`. -/
theorem normSqR_nonneg (x : Vec3R) : 0 ≤ normSqR x := by rw [normSqR_eq_sum_sq]; positivity

/-- Vanishing characterization of `normSqR`. -/
@[simp]
theorem normSqR_eq_zero_iff (x : Vec3R) : normSqR x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [normSqR_eq_sum_sq] at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    ext i; fin_cases i <;> assumption
  · rintro rfl; exact normSqR_zero

/-- Positivity of `normSqR` for nonzero vectors. -/
theorem normSqR_pos {x : Vec3R} (hx : x ≠ 0) : 0 < normSqR x :=
  lt_of_le_of_ne (normSqR_nonneg x) (Ne.symm (mt (normSqR_eq_zero_iff x).mp hx))

/-- Euclidean norm $\|x\|_2 = \sqrt{x \cdot x}$ on $\mathbb{R}^3$. -/
noncomputable def euclidNormR (x : Vec3R) : ℝ := Real.sqrt (normSqR x)

lemma euclidNormR_def (x : Vec3R) : euclidNormR x = Real.sqrt (normSqR x) := rfl

@[grind =] lemma euclidNormR_apply (x : Vec3R) : euclidNormR x = Real.sqrt (normSqR x) := rfl

@[simp] lemma euclidNormR_zero : euclidNormR 0 = 0 := by simp [euclidNormR]

@[simp] lemma euclidNormR_neg (x : Vec3R) : euclidNormR (-x) = euclidNormR x := by
  simp [euclidNormR]

/-- Non-negativity of `euclidNormR`. -/
theorem euclidNormR_nonneg (x : Vec3R) : 0 ≤ euclidNormR x := Real.sqrt_nonneg _

/-- Squaring `euclidNormR` recovers `normSqR`. -/
@[simp]
theorem euclidNormR_sq (x : Vec3R) : euclidNormR x ^ 2 = normSqR x :=
  Real.sq_sqrt (normSqR_nonneg x)

/-- Vanishing characterization of `euclidNormR`. -/
@[simp]
theorem euclidNormR_eq_zero_iff (x : Vec3R) : euclidNormR x = 0 ↔ x = 0 := by
  rw [euclidNormR, Real.sqrt_eq_zero (normSqR_nonneg x), normSqR_eq_zero_iff]

/-- Positivity of `euclidNormR` for nonzero vectors. -/
theorem euclidNormR_pos {x : Vec3R} (hx : x ≠ 0) : 0 < euclidNormR x :=
  Real.sqrt_pos.mpr (normSqR_pos hx)

/-- Positive Euclidean norm implies non-vanishing of the vector. -/
theorem ne_zero_of_euclidNormR_pos {x : Vec3R} (hx : 0 < euclidNormR x) : x ≠ 0 := by
  intro h0; rw [h0, euclidNormR_zero] at hx; exact lt_irrefl 0 hx

/-- Positive homogeneity $\|c x\|_2 = |c| \|x\|_2$ of `euclidNormR`. -/
theorem euclidNormR_smul (c : ℝ) (x : Vec3R) : euclidNormR (c • x) = |c| * euclidNormR x := by
  rw [euclidNormR, normSqR_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNormR]

/-- Homogeneity of `euclidNormR` for nonnegative scalars. -/
theorem euclidNormR_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : Vec3R) :
    euclidNormR (c • x) = c * euclidNormR x := by
  rw [euclidNormR_smul, abs_of_nonneg hc]

/-- Real Cauchy--Schwarz inequality $|x \cdot y| \le \|x\|_2 \|y\|_2$ on $\mathbb{R}^3$. -/
theorem abs_dotProduct_le_euclidNormR (x y : Vec3R) :
    |x ⬝ᵥ y| ≤ euclidNormR x * euclidNormR y := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclidNormR_nonneg x) (euclidNormR_nonneg y)),
    sq_abs, mul_pow, euclidNormR_sq, euclidNormR_sq, normSqR_eq_sum_sq, normSqR_eq_sum_sq]
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
    sq_nonneg (x 2 * y 0 - x 0 * y 2)]

/-- Unit radial normal $\hat{x} = x / \|x\|_2 \in \mathbb{R}^3$ (with $\hat{0} = 0$). -/
noncomputable def unitRadialNormal (x : Vec3R) : Vec3R := (euclidNormR x)⁻¹ • x

lemma unitRadialNormal_def (x : Vec3R) : unitRadialNormal x = (euclidNormR x)⁻¹ • x := rfl

@[grind =] lemma unitRadialNormal_apply (x : Vec3R) :
    unitRadialNormal x = (euclidNormR x)⁻¹ • x := rfl

@[simp] lemma unitRadialNormal_zero : unitRadialNormal 0 = 0 := by simp [unitRadialNormal]

/-- Scaling the unit radial vector by $\|x\|_2$ recovers $x$ unconditionally. -/
@[simp]
theorem euclidNormR_smul_unitRadialNormal (x : Vec3R) :
    euclidNormR x • unitRadialNormal x = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [unitRadialNormal, smul_smul, mul_inv_cancel₀ (euclidNormR_pos hx).ne', one_smul]

/-- For every nonzero $x \in \mathbb{R}^3$, $\|\hat{x}\|_2^2 = 1$. -/
theorem normSqR_unitRadialNormal {x : Vec3R} (hx : x ≠ 0) : normSqR (unitRadialNormal x) = 1 := by
  have hr : euclidNormR x ≠ 0 := (euclidNormR_pos hx).ne'
  rw [unitRadialNormal, normSqR_smul, ← euclidNormR_sq x]; field_simp [hr]

/-- For every nonzero $x \in \mathbb{R}^3$, $\|\hat{x}\|_2 = 1$. -/
theorem euclidNormR_unitRadialNormal {x : Vec3R} (hx : x ≠ 0) :
    euclidNormR (unitRadialNormal x) = 1 := by
  rw [euclidNormR, normSqR_unitRadialNormal hx, Real.sqrt_one]

/-- Positive scaling invariance $\widehat{c x} = \hat{x}$ for $c > 0$. -/
theorem unitRadialNormal_smul_pos {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    unitRadialNormal (c • x) = unitRadialNormal x := by
  rw [unitRadialNormal, euclidNormR_smul_nonneg hc.le, mul_inv, smul_smul, unitRadialNormal]
  congr 1; field_simp [hc.ne']

/-- Real quadratic form $\xi^T A \xi = \xi \cdot (A \xi)$ on $\mathbb{R}^3$. -/
def quadFormR (A : Mat3R) (ξ : Vec3R) : ℝ := ξ ⬝ᵥ (A *ᵥ ξ)

lemma quadFormR_def (A : Mat3R) (ξ : Vec3R) : quadFormR A ξ = ξ ⬝ᵥ (A *ᵥ ξ) := rfl

@[grind =] lemma quadFormR_apply (A : Mat3R) (ξ : Vec3R) : quadFormR A ξ = ξ ⬝ᵥ (A *ᵥ ξ) := rfl

@[simp] lemma quadFormR_zero (ξ : Vec3R) : quadFormR 0 ξ = 0 := by simp [quadFormR]

@[simp] lemma quadFormR_zero_vec (A : Mat3R) : quadFormR A 0 = 0 := by simp [quadFormR]

@[simp] lemma quadFormR_one (ξ : Vec3R) : quadFormR 1 ξ = normSqR ξ := by simp [quadFormR, normSqR]

@[simp] lemma quadFormR_smul (c : ℝ) (A : Mat3R) (ξ : Vec3R) :
    quadFormR (c • A) ξ = c * quadFormR A ξ := by
  simp [quadFormR, Matrix.smul_mulVec, dotProduct_smul]

lemma quadFormR_add (A B : Mat3R) (ξ : Vec3R) :
    quadFormR (A + B) ξ = quadFormR A ξ + quadFormR B ξ := by
  simp [quadFormR, Matrix.add_mulVec, dotProduct_add]

lemma quadFormR_sub (A B : Mat3R) (ξ : Vec3R) :
    quadFormR (A - B) ξ = quadFormR A ξ - quadFormR B ξ := by
  simp [quadFormR, Matrix.sub_mulVec, dotProduct_sub]

/-- Sesquilinear Hermitian inner product $\langle u, v \rangle = \sum_{i=0}^2 \overline{u_i} v_i$
on $\mathbb{C}^3$. -/
def hermitianDot (u v : Vec3C) : ℂ := ∑ i : Fin 3, star (u i) * v i

lemma hermitianDot_def (u v : Vec3C) : hermitianDot u v = ∑ i : Fin 3, star (u i) * v i := rfl

@[grind =] lemma hermitianDot_apply (u v : Vec3C) :
    hermitianDot u v = ∑ i : Fin 3, star (u i) * v i := rfl

@[simp] lemma hermitianDot_zero_left (v : Vec3C) : hermitianDot 0 v = 0 := by simp [hermitianDot]

@[simp] lemma hermitianDot_zero_right (u : Vec3C) : hermitianDot u 0 = 0 := by simp [hermitianDot]

lemma hermitianDot_add_left (u₁ u₂ v : Vec3C) :
    hermitianDot (u₁ + u₂) v = hermitianDot u₁ v + hermitianDot u₂ v := by
  simp [hermitianDot, add_mul, Finset.sum_add_distrib]

lemma hermitianDot_add_right (u v₁ v₂ : Vec3C) :
    hermitianDot u (v₁ + v₂) = hermitianDot u v₁ + hermitianDot u v₂ := by
  simp [hermitianDot, mul_add, Finset.sum_add_distrib]

lemma hermitianDot_smul_left (c : ℂ) (u v : Vec3C) :
    hermitianDot (c • u) v = star c * hermitianDot u v := by
  simp [hermitianDot, Finset.mul_sum, mul_assoc]

lemma hermitianDot_smul_right (c : ℂ) (u v : Vec3C) :
    hermitianDot u (c • v) = c * hermitianDot u v := by
  simp [hermitianDot, Finset.mul_sum, mul_left_comm]

/-- Conjugate symmetry $\overline{\langle u, v \rangle} = \langle v, u \rangle$. -/
theorem hermitianDot_conj_symm (u v : Vec3C) : star (hermitianDot u v) = hermitianDot v u := by
  simp [hermitianDot, mul_comm]

/-- Squared Euclidean $\ell^2$ norm $\sum_{i=0}^2 |u_i|^2$ on $\mathbb{C}^3$. -/
noncomputable def complexVecNormSq (u : Vec3C) : ℝ := ∑ i : Fin 3, ‖u i‖ ^ 2

lemma complexVecNormSq_def (u : Vec3C) : complexVecNormSq u = ∑ i : Fin 3, ‖u i‖ ^ 2 := rfl

@[grind =] lemma complexVecNormSq_apply (u : Vec3C) :
    complexVecNormSq u = ∑ i : Fin 3, ‖u i‖ ^ 2 := rfl

@[simp] lemma complexVecNormSq_zero : complexVecNormSq 0 = 0 := by simp [complexVecNormSq]

@[simp] lemma complexVecNormSq_smul (c : ℂ) (u : Vec3C) :
    complexVecNormSq (c • u) = ‖c‖ ^ 2 * complexVecNormSq u := by
  simp [complexVecNormSq, mul_pow, Finset.mul_sum]

/-- Non-negativity of `complexVecNormSq`. -/
theorem complexVecNormSq_nonneg (u : Vec3C) : 0 ≤ complexVecNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing characterization of `complexVecNormSq`. -/
@[simp]
theorem complexVecNormSq_eq_zero_iff (u : Vec3C) : complexVecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ‖u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖u i‖).mp h
    ext i
    have hi : ‖u i‖ = 0 := by nlinarith [hterm i (Finset.mem_univ i), norm_nonneg (u i)]
    exact norm_eq_zero.mp hi
  · rintro rfl; exact complexVecNormSq_zero

/-- Diagonal evaluation $\langle u, u \rangle = \|u\|_2^2$ of `hermitianDot`. -/
theorem hermitianDot_self (u : Vec3C) : hermitianDot u u = (complexVecNormSq u : ℂ) := by
  simp only [hermitianDot, complexVecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj']

/-- Complex Cauchy--Schwarz inequality $|\langle u, v \rangle| \le \|u\|_2 \|v\|_2$. -/
theorem norm_hermitianDot_le (u v : Vec3C) :
    ‖hermitianDot u v‖ ≤ Real.sqrt (complexVecNormSq u) * Real.sqrt (complexVecNormSq v) := by
  have htri : ‖hermitianDot u v‖ ≤ ∑ i : Fin 3, ‖u i‖ * ‖v i‖ := by
    calc ‖hermitianDot u v‖
        ≤ ∑ i : Fin 3, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, ‖u i‖ * ‖v i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star]
  have hcs : (∑ i : Fin 3, ‖u i‖ * ‖v i‖) ^ 2 ≤ complexVecNormSq u * complexVecNormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  refine htri.trans ?_
  rw [← Real.sqrt_mul (complexVecNormSq_nonneg u)]
  exact Real.le_sqrt_of_sq_le hcs

end CarriersAndGeometry

/-! ### Algebraic Cofactor Cross-Product Identities -/

section CofactorIdentities

variable {R : Type*} [CommRing R]

/-- Cofactor identity over any commutative ring:
$M ((M^T u) \times (M^T v)) = (\det M)(u \times v)$. -/
theorem mulVec_crossProduct_transpose_mulVec (M : Matrix (Fin 3) (Fin 3) R)
    (u v : Fin 3 → R) :
    M *ᵥ ((Mᵀ *ᵥ u) ⨯₃ (Mᵀ *ᵥ v)) = M.det • (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.transpose_apply,
      Matrix.det_fin_three, Pi.smul_apply, smul_eq_mul] <;>
    ring

/-- Transposed cofactor identity over any commutative ring:
$M^T ((M u) \times (M v)) = (\det M)(u \times v)$. -/
theorem transpose_mulVec_crossProduct_mulVec (M : Matrix (Fin 3) (Fin 3) R)
    (u v : Fin 3 → R) :
    Mᵀ *ᵥ ((M *ᵥ u) ⨯₃ (M *ᵥ v)) = M.det • (u ⨯₃ v) := by
  simpa [Matrix.det_transpose] using mulVec_crossProduct_transpose_mulVec Mᵀ u v

/-- Inverse-pair cofactor identity over any commutative ring: if $M_{\mathrm{inv}} M = I$, then
$M (u \times v) = (\det M)((M_{\mathrm{inv}}^T u) \times (M_{\mathrm{inv}}^T v))$. -/
theorem mulVec_crossProduct_of_mul_eq_one {M M_inv : Matrix (Fin 3) (Fin 3) R}
    (h : M_inv * M = 1) (u v : Fin 3 → R) :
    M *ᵥ (u ⨯₃ v) = M.det • ((M_invᵀ *ᵥ u) ⨯₃ (M_invᵀ *ᵥ v)) := by
  have hT : Mᵀ * M_invᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have h1 := mulVec_crossProduct_transpose_mulVec M (M_invᵀ *ᵥ u) (M_invᵀ *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

/-- Contravariant cross-product transformation under $M_{\mathrm{inv}} M = I$:
$(M_{\mathrm{inv}}^T u) \times (M_{\mathrm{inv}}^T v) = (\det M_{\mathrm{inv}}) M (u \times v)$. -/
theorem crossProduct_transpose_mulVec_of_mul_eq_one {M M_inv : Matrix (Fin 3) (Fin 3) R}
    (h : M_inv * M = 1) (u v : Fin 3 → R) :
    (M_invᵀ *ᵥ u) ⨯₃ (M_invᵀ *ᵥ v) = M_inv.det • (M *ᵥ (u ⨯₃ v)) := by
  have hdet : M_inv.det * M.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rw [mulVec_crossProduct_of_mul_eq_one h u v, smul_smul, hdet, one_smul]

/-- Double cross product of a unit vector with an orthogonal vector:
$\nu \cdot \nu = 1$ and $\nu \cdot u = 0$ imply $\nu \times (\nu \times u) = -u$. -/
theorem crossProduct_self_crossProduct_of_unit_of_ortho {ν u : Fin 3 → R}
    (hν : ν ⬝ᵥ ν = 1) (hortho : ν ⬝ᵥ u = 0) :
    ν ⨯₃ (ν ⨯₃ u) = -u := by
  rw [cross_cross_eq_smul_sub_smul', hortho, zero_smul, zero_sub, hν, one_smul]

end CofactorIdentities

/-! ### Complex Three-Dimensional Differential Calculus -/

section DifferentialCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate partial derivative $\partial_i f(x) = Df(x)(e_i)$ via `fderiv ℝ`. -/
noncomputable def partialDerivC (i : Fin 3) (f : Vec3R → E) (x : Vec3R) : E :=
  fderiv ℝ f x (stdBasisR i)

lemma partialDerivC_def (i : Fin 3) (f : Vec3R → E) (x : Vec3R) :
    partialDerivC i f x = fderiv ℝ f x (stdBasisR i) := rfl

@[grind =] lemma partialDerivC_apply (i : Fin 3) (f : Vec3R → E) (x : Vec3R) :
    partialDerivC i f x = fderiv ℝ f x (stdBasisR i) := rfl

@[simp] lemma partialDerivC_zero (i : Fin 3) (x : Vec3R) :
    partialDerivC i (0 : Vec3R → E) x = 0 := by simp [partialDerivC]

@[simp] lemma partialDerivC_const (i : Fin 3) (c : E) (x : Vec3R) :
    partialDerivC i (fun _ ↦ c) x = 0 := by simp [partialDerivC]

lemma partialDerivC_add {f g : Vec3R → E} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivC i (fun y ↦ f y + g y) x = partialDerivC i f x + partialDerivC i g x := by
  change fderiv ℝ (f + g) x (stdBasisR i) = _; rw [fderiv_add hf hg]; rfl

lemma partialDerivC_sub {f g : Vec3R → E} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivC i (fun y ↦ f y - g y) x = partialDerivC i f x - partialDerivC i g x := by
  change fderiv ℝ (f - g) x (stdBasisR i) = _; rw [fderiv_sub hf hg]; rfl

lemma partialDerivC_neg (f : Vec3R → E) (x : Vec3R) (i : Fin 3) :
    partialDerivC i (fun y ↦ -f y) x = -partialDerivC i f x := by
  change fderiv ℝ (-f) x (stdBasisR i) = _; rw [fderiv_neg]; rfl

lemma partialDerivC_smul_real (c : ℝ) (f : Vec3R → E) (x : Vec3R) (i : Fin 3) :
    partialDerivC i (fun y ↦ c • f y) x = c • partialDerivC i f x := by
  change fderiv ℝ (c • f) x (stdBasisR i) = _; rw [fderiv_const_smul_field]; rfl

lemma partialDerivC_smul_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℂ) {f : Vec3R → F} {x : Vec3R} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDerivC i (fun y ↦ c • f y) x = c • partialDerivC i f x := by
  let L : F →L[ℝ] F := (c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  have hfun : (fun y ↦ c • f y) = fun y ↦ L (f y) := rfl
  rw [partialDerivC, hfun, hcomp.fderiv]; rfl

/-- Product rule for `partialDerivC` on complex-valued scalar fields. -/
theorem partialDerivC_smul_field {φ u : Vec3R → ℂ} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    partialDerivC i (fun y ↦ φ y * u y) x =
      partialDerivC i φ x * u x + φ x * partialDerivC i u x := by
  have hmul : HasFDerivAt (fun y ↦ φ y * u y)
      (φ x • fderiv ℝ u x + u x • fderiv ℝ φ x) x := hφ.hasFDerivAt.mul hu.hasFDerivAt
  rw [partialDerivC, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDerivC]; ring

/-- Local agreement of `partialDerivC` on functions equal on a neighborhood. -/
theorem partialDerivC_congr_nhds {f g : Vec3R → E} {x : Vec3R}
    (hfg : f =ᶠ[nhds x] g) (i : Fin 3) :
    partialDerivC i f x = partialDerivC i g x := by
  rw [partialDerivC, hfg.fderiv_eq, partialDerivC]

/-- Coordinate projection commutes with `partialDerivC` for differentiable `Vec3C` fields. -/
theorem partialDerivC_pi_apply {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    partialDerivC i (fun y ↦ u y j) x = partialDerivC i u x j := by
  have hproj : HasFDerivAt (fun y ↦ u y j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).comp (fderiv ℝ u x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp x
      hu.hasFDerivAt
  rw [partialDerivC, hproj.fderiv]; rfl

/-- Schwarz symmetry $\partial_i \partial_j f(x) = \partial_j \partial_i f(x)$ for $C^2$ maps. -/
theorem partialDerivC_comm {f : Vec3R → E} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x)
    (i j : Fin 3) :
    partialDerivC i (partialDerivC j f) x = partialDerivC j (partialDerivC i f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : ∀ k l : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasisR k)) x (stdBasisR l) =
        fderiv ℝ (fderiv ℝ f) x (stdBasisR l) (stdBasisR k) := by
    intro k l
    have h : HasFDerivAt (fun y ↦ fderiv ℝ f y (stdBasisR k))
        ((ContinuousLinearMap.apply ℝ E (stdBasisR k)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ E (stdBasisR k)).hasFDerivAt.comp x hdf.hasFDerivAt
    rw [h.fderiv]; rfl
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasisR j)) x (stdBasisR i) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (stdBasisR i)) x (stdBasisR j)
  rw [hev j i, hev i j]
  exact hf.isSymmSndFDerivAt (by norm_num) (stdBasisR i) (stdBasisR j)

/-- Classical complex gradient $\nabla \varphi(x) = (\partial_0 \varphi(x), \partial_1 \varphi(x),
\partial_2 \varphi(x))$. -/
noncomputable def grad3DC (φ : Vec3R → ℂ) (x : Vec3R) : Vec3C := fun i ↦ partialDerivC i φ x

lemma grad3DC_def (φ : Vec3R → ℂ) (x : Vec3R) :
    grad3DC φ x = fun i ↦ partialDerivC i φ x := rfl

@[simp, grind =] lemma grad3DC_apply (φ : Vec3R → ℂ) (x : Vec3R) (i : Fin 3) :
    grad3DC φ x i = partialDerivC i φ x := rfl

@[simp] lemma grad3DC_zero (x : Vec3R) : grad3DC 0 x = 0 := by ext i; simp

@[simp] lemma grad3DC_const (c : ℂ) (x : Vec3R) : grad3DC (fun _ ↦ c) x = 0 := by ext i; simp

lemma grad3DC_add {φ ψ : Vec3R → ℂ} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    grad3DC (fun y ↦ φ y + ψ y) x = grad3DC φ x + grad3DC ψ x := by
  ext i; exact partialDerivC_add hφ hψ i

lemma grad3DC_smul (c : ℂ) {φ : Vec3R → ℂ} {x : Vec3R} (hφ : DifferentiableAt ℝ φ x) :
    grad3DC (fun y ↦ c * φ y) x = c • grad3DC φ x := by
  ext i; exact partialDerivC_smul_complex c hφ i

/-- Classical three-dimensional curl $\nabla \times u$ of a complex vector field. -/
noncomputable def curl3DC (u : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
    partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x,
    partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x]

lemma curl3DC_def (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x =
      ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
        partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x,
        partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x] := rfl

@[simp, grind =] lemma curl3DC_apply_zero (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x 0 = partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x := rfl

@[simp, grind =] lemma curl3DC_apply_one (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x 1 = partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x := rfl

@[simp, grind =] lemma curl3DC_apply_two (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x 2 = partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x := rfl

@[simp] lemma curl3DC_zero (x : Vec3R) : curl3DC 0 x = 0 := by ext i; fin_cases i <;> simp

@[simp] lemma curl3DC_const (c : Vec3C) (x : Vec3R) : curl3DC (fun _ ↦ c) x = 0 := by
  ext i; fin_cases i <;> simp

private lemma differentiableAt_vec3C_apply {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp x hu

/-- Complex scalar homogeneity of `curl3DC`. -/
theorem curl3DC_smul (c : ℂ) {u : Vec3R → Vec3C} {x : Vec3R} (hu : DifferentiableAt ℝ u x) :
    curl3DC (fun y ↦ c • u y) x = c • curl3DC u x := by
  have hsmul : ∀ i j : Fin 3,
      partialDerivC i (fun y ↦ c * u y j) x = c * partialDerivC i (fun y ↦ u y j) x :=
    fun i j ↦ partialDerivC_smul_complex c (differentiableAt_vec3C_apply hu j) i
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, Pi.smul_apply, smul_eq_mul, hsmul]; ring
  · simp only [Fin.mk_one, curl3DC_apply_one, Pi.smul_apply, smul_eq_mul, hsmul]; ring
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, Pi.smul_apply, smul_eq_mul, hsmul]; ring

/-- Additivity of `curl3DC`. -/
theorem curl3DC_add {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    curl3DC (fun y ↦ u y + v y) x = curl3DC u x + curl3DC v x := by
  have hu' := differentiableAt_vec3C_apply hu
  have hv' := differentiableAt_vec3C_apply hv
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, Pi.add_apply,
      partialDerivC_add (hu' _) (hv' _)]; ring
  · simp only [Fin.mk_one, curl3DC_apply_one, Pi.add_apply,
      partialDerivC_add (hu' _) (hv' _)]; ring
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, Pi.add_apply,
      partialDerivC_add (hu' _) (hv' _)]; ring

/-- Subtractivity of `curl3DC`. -/
theorem curl3DC_sub {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    curl3DC (fun y ↦ u y - v y) x = curl3DC u x - curl3DC v x := by
  have hu' := differentiableAt_vec3C_apply hu
  have hv' := differentiableAt_vec3C_apply hv
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, Pi.sub_apply,
      partialDerivC_sub (hu' _) (hv' _)]; ring
  · simp only [Fin.mk_one, curl3DC_apply_one, Pi.sub_apply,
      partialDerivC_sub (hu' _) (hv' _)]; ring
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, Pi.sub_apply,
      partialDerivC_sub (hu' _) (hv' _)]; ring

/-- Negation equivariance of `curl3DC`. -/
theorem curl3DC_neg (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC (fun y ↦ -u y) x = -curl3DC u x := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, Pi.neg_apply, partialDerivC_neg]; ring
  · simp only [Fin.mk_one, curl3DC_apply_one, Pi.neg_apply, partialDerivC_neg]; ring
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, Pi.neg_apply, partialDerivC_neg]; ring

/-- Local agreement of `curl3DC` on vector fields equal on a neighborhood. -/
theorem curl3DC_congr_nhds {u v : Vec3R → Vec3C} {x : Vec3R} (huv : u =ᶠ[nhds x] v) :
    curl3DC u x = curl3DC v x := by
  have hcomp : ∀ j : Fin 3, (fun y ↦ u y j) =ᶠ[nhds x] (fun y ↦ v y j) := fun j ↦
    huv.mono fun y hy ↦ congr_fun hy j
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, partialDerivC_congr_nhds (hcomp _)]
  · simp only [Fin.mk_one, curl3DC_apply_one, partialDerivC_congr_nhds (hcomp _)]
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, partialDerivC_congr_nhds (hcomp _)]

/-- Leibniz rule: $\nabla \times (\varphi u) = (\nabla \varphi) \times u + \varphi (\nabla \times
u)$. -/
theorem curl3DC_smul_field {φ : Vec3R → ℂ} {u : Vec3R → Vec3C} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    curl3DC (fun y ↦ φ y • u y) x = grad3DC φ x ⨯₃ u x + φ x • curl3DC u x := by
  have hu' := differentiableAt_vec3C_apply hu
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cross_apply, Matrix.cons_val_zero, grad3DC_apply,
      partialDerivC_smul_field hφ (hu' _)]; ring
  · simp only [Fin.mk_one, curl3DC_apply_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero, grad3DC_apply,
      partialDerivC_smul_field hφ (hu' _)]; ring
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, grad3DC_apply,
      partialDerivC_smul_field hφ (hu' _)]; ring

/-- Coordinate expansion $\nabla \times u = \sum_{m=0}^2 (\nabla u_m) \times e_m$. -/
theorem curl3DC_eq_sum_grad3DC_cross_stdBasis (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC u x = ∑ m : Fin 3, grad3DC (fun y ↦ u y m) x ⨯₃ realToComplexVec (stdBasisR m) := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, cross_apply, grad3DC_apply, stdBasisR_apply]

/-- The curl of a $C^2$ gradient vanishes: $\nabla \times (\nabla \varphi) = 0$. -/
theorem curl3DC_grad3DC {φ : Vec3R → ℂ} {x : Vec3R} (hφ : ContDiffAt ℝ 2 φ x) :
    curl3DC (grad3DC φ) x = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, grad3DC_apply, Pi.zero_apply, sub_eq_zero]
    exact partialDerivC_comm hφ 1 2
  · simp only [Fin.mk_one, curl3DC_apply_one, grad3DC_apply, Pi.zero_apply, sub_eq_zero]
    exact partialDerivC_comm hφ 2 0
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, grad3DC_apply, Pi.zero_apply, sub_eq_zero]
    exact partialDerivC_comm hφ 0 1

/-- Classical three-dimensional divergence $\nabla \cdot u = \sum_{i=0}^2 \partial_i u_i$. -/
noncomputable def div3DC (u : Vec3R → Vec3C) (x : Vec3R) : ℂ :=
  ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x

lemma div3DC_def (u : Vec3R → Vec3C) (x : Vec3R) :
    div3DC u x = ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x := rfl

@[grind =] lemma div3DC_apply (u : Vec3R → Vec3C) (x : Vec3R) :
    div3DC u x = ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x := rfl

@[simp] lemma div3DC_zero (x : Vec3R) : div3DC 0 x = 0 := by simp [div3DC]

@[simp] lemma div3DC_const (c : Vec3C) (x : Vec3R) : div3DC (fun _ ↦ c) x = 0 := by simp [div3DC]

lemma div3DC_add {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    div3DC (fun y ↦ u y + v y) x = div3DC u x + div3DC v x := by
  simp only [div3DC, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDerivC_add (differentiableAt_vec3C_apply hu i) (differentiableAt_vec3C_apply hv i) i

lemma div3DC_smul (c : ℂ) {u : Vec3R → Vec3C} {x : Vec3R} (hu : DifferentiableAt ℝ u x) :
    div3DC (fun y ↦ c • u y) x = c * div3DC u x := by
  simp only [div3DC, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDerivC_smul_complex c (differentiableAt_vec3C_apply hu i) i

/-- The divergence of the curl of a $C^2$ vector field vanishes: $\nabla \cdot (\nabla \times u)
= 0$. -/
theorem div3DC_curl3DC {u : Vec3R → Vec3C} {x : Vec3R} (hu : ContDiffAt ℝ 2 u x) :
    div3DC (curl3DC u) x = 0 := by
  have hcomp : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.contDiffAt.comp x hu
  have hd : ∀ i j : Fin 3, DifferentiableAt ℝ (partialDerivC i (fun y ↦ u y j)) x := fun i j ↦
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).differentiableAt.comp x
      (((hcomp j).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  rw [div3DC, Fin.sum_univ_three]
  simp only [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two,
    partialDerivC_sub (hd _ _) (hd _ _)]
  rw [partialDerivC_comm (hcomp 2) 0 1, partialDerivC_comm (hcomp 1) 0 2,
    partialDerivC_comm (hcomp 0) 1 2]
  ring

/-- Double curl operator $\nabla \times (\nabla \times u)$ on $\mathbb{C}^3$-valued fields. -/
noncomputable def curlCurl3DC (u : Vec3R → Vec3C) (x : Vec3R) : Vec3C := curl3DC (curl3DC u) x

lemma curlCurl3DC_def (u : Vec3R → Vec3C) (x : Vec3R) :
    curlCurl3DC u x = curl3DC (curl3DC u) x := rfl

@[grind =] lemma curlCurl3DC_apply (u : Vec3R → Vec3C) (x : Vec3R) :
    curlCurl3DC u x = curl3DC (curl3DC u) x := rfl

@[simp] lemma curlCurl3DC_zero (x : Vec3R) : curlCurl3DC 0 x = 0 := by
  simp [curlCurl3DC, funext curl3DC_zero]

@[simp] lemma curlCurl3DC_const (c : Vec3C) (x : Vec3R) : curlCurl3DC (fun _ ↦ c) x = 0 := by
  simp [curlCurl3DC, funext (curl3DC_const c)]

end DifferentialCalculus

/-! ### Electromagnetic Plane Waves -/

section PlaneWaves

/-- Scalar plane-wave phase $e^{i \omega (d \cdot x)}$. -/
noncomputable def planeWavePhase (ω : ℝ) (d x : Vec3R) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * ((d ⬝ᵥ x : ℝ) : ℂ))

lemma planeWavePhase_def (ω : ℝ) (d x : Vec3R) :
    planeWavePhase ω d x = Complex.exp (Complex.I * (ω : ℂ) * ((d ⬝ᵥ x : ℝ) : ℂ)) := rfl

@[grind =] lemma planeWavePhase_apply (ω : ℝ) (d x : Vec3R) :
    planeWavePhase ω d x = Complex.exp (Complex.I * (ω : ℂ) * ((d ⬝ᵥ x : ℝ) : ℂ)) := rfl

@[simp] lemma planeWavePhase_zero (ω : ℝ) (d : Vec3R) : planeWavePhase ω d 0 = 1 := by
  simp [planeWavePhase]

private lemma hasFDerivAt_planeWaveExponent (ω : ℝ) (d x : Vec3R) :
    HasFDerivAt (fun y : Vec3R ↦ Complex.I * (ω : ℂ) * ((d ⬝ᵥ y : ℝ) : ℂ))
      (∑ j : Fin 3,
        (Complex.I * (ω : ℂ) * (d j : ℂ)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)))
      x := by
  have hfun : (fun y : Vec3R ↦ Complex.I * (ω : ℂ) * ((d ⬝ᵥ y : ℝ) : ℂ)) =
      fun y ↦ ∑ j : Fin 3, (Complex.I * (ω : ℂ) * (d j : ℂ)) * (y j : ℂ) := by
    ext y
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      HasFDerivAt (fun y : Vec3R ↦ (Complex.I * (ω : ℂ) * (d j : ℂ)) * (y j : ℂ))
        ((Complex.I * (ω : ℂ) * (d j : ℂ)) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)))
        x := fun j _ ↦ by
    have hp : HasFDerivAt (fun y : Vec3R ↦ (y j : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    exact hp.const_smul (Complex.I * (ω : ℂ) * (d j : ℂ))
  simpa using HasFDerivAt.fun_sum hterm

/-- Differentiability of `planeWavePhase ω d` at every point $x \in \mathbb{R}^3$. -/
theorem differentiableAt_planeWavePhase (ω : ℝ) (d x : Vec3R) :
    DifferentiableAt ℝ (planeWavePhase ω d) x :=
  ((Complex.hasDerivAt_exp _).comp_hasFDerivAt x
    (hasFDerivAt_planeWaveExponent ω d x)).differentiableAt

/-- Gradient of a plane-wave phase: $\nabla (e^{i \omega d \cdot x}) = i \omega e^{i \omega d \cdot
x} d$. -/
theorem grad3DC_planeWavePhase (ω : ℝ) (d x : Vec3R) :
    grad3DC (planeWavePhase ω d) x =
      (Complex.I * (ω : ℂ) * planeWavePhase ω d x) • realToComplexVec d := by
  have hfd : HasFDerivAt (planeWavePhase ω d)
      (Complex.exp (Complex.I * (ω : ℂ) * ((d ⬝ᵥ x : ℝ) : ℂ)) •
        ∑ j : Fin 3,
          (Complex.I * (ω : ℂ) * (d j : ℂ)) •
            (Complex.ofRealCLM.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j))) x :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt x (hasFDerivAt_planeWaveExponent ω d x)
  ext i
  rw [grad3DC_apply, partialDerivC, hfd.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, stdBasisR_apply, smul_eq_mul,
    Pi.smul_apply, realToComplexVec_apply]
  have hsum : (∑ j : Fin 3,
      Complex.I * (ω : ℂ) * (d j : ℂ) * (((if j = i then (1 : ℝ) else 0) : ℝ) : ℂ)) =
      Complex.I * (ω : ℂ) * (d i : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, planeWavePhase]; ring

/-- Complex electric plane wave $E(x) = e^{i \omega d \cdot x} P$. -/
noncomputable def planeWaveField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) : Vec3C :=
  planeWavePhase ω d x • P

lemma planeWaveField_def (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveField ω d P x = planeWavePhase ω d x • P := rfl

@[grind =] lemma planeWaveField_apply (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveField ω d P x = planeWavePhase ω d x • P := rfl

/-- Associated magnetic plane wave $H(x) = e^{i \omega d \cdot x} (d \times P)$. -/
noncomputable def planeWaveMagneticField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) : Vec3C :=
  planeWavePhase ω d x • (realToComplexVec d ⨯₃ P)

lemma planeWaveMagneticField_def (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveMagneticField ω d P x = planeWavePhase ω d x • (realToComplexVec d ⨯₃ P) := rfl

@[grind =] lemma planeWaveMagneticField_apply (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    planeWaveMagneticField ω d P x = planeWavePhase ω d x • (realToComplexVec d ⨯₃ P) := rfl

/-- Curl of the electric plane wave: $\nabla \times E = i \omega H$. -/
theorem curl3DC_planeWaveField (ω : ℝ) (d : Vec3R) (P : Vec3C) (x : Vec3R) :
    curl3DC (planeWaveField ω d P) x =
      (Complex.I * (ω : ℂ)) • planeWaveMagneticField ω d P x := by
  have h := curl3DC_smul_field (differentiableAt_planeWavePhase ω d x)
    (differentiableAt_const (c := P))
  rw [curl3DC_const, smul_zero, add_zero, grad3DC_planeWavePhase] at h
  have heq : planeWaveField ω d P = fun y ↦ planeWavePhase ω d y • P := rfl
  rw [heq, h, LinearMap.map_smul, LinearMap.smul_apply, planeWaveMagneticField, smul_smul]

/-- Curl of the magnetic plane wave for $\|d\|_2 = 1$ and $d \cdot P = 0$:
$\nabla \times H = -i \omega E$. -/
theorem curl3DC_planeWaveMagneticField {ω : ℝ} {d : Vec3R} {P : Vec3C}
    (hd : normSqR d = 1) (hP : realToComplexVec d ⬝ᵥ P = 0) (x : Vec3R) :
    curl3DC (planeWaveMagneticField ω d P) x =
      (-Complex.I * (ω : ℂ)) • planeWaveField ω d P x := by
  have hdC : realToComplexVec d ⬝ᵥ realToComplexVec d = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, hd, Complex.ofReal_one]
  have h := curl3DC_smul_field (differentiableAt_planeWavePhase ω d x)
    (differentiableAt_const (c := realToComplexVec d ⨯₃ P))
  rw [curl3DC_const, smul_zero, add_zero, grad3DC_planeWavePhase] at h
  have heq : planeWaveMagneticField ω d P =
      fun y ↦ planeWavePhase ω d y • (realToComplexVec d ⨯₃ P) := rfl
  rw [heq, h, LinearMap.map_smul, LinearMap.smul_apply,
    crossProduct_self_crossProduct_of_unit_of_ortho hdC hP, smul_neg, planeWaveField, smul_smul]
  ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

end PlaneWaves

/-! ### Regular Electromagnetic Media, $H(\mathrm{curl})$, and Time-Harmonic Maxwell Equations -/

section MaxwellEquations

/-- Uniform ellipticity and boundedness of real electromagnetic material tensors
$(\varepsilon, \mu, \sigma)$ on $\Omega \subseteq \mathbb{R}^3$ with constants $c_m, c_M > 0$. -/
def IsRegularEMMedium (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ) : Prop :=
  0 < c_m ∧ 0 < c_M ∧
    ∀ x ∈ Ω, ∀ ξ : Vec3R,
      c_m * normSqR ξ ≤ quadFormR (ε x) ξ ∧ quadFormR (ε x) ξ ≤ c_M * normSqR ξ ∧
      c_m * normSqR ξ ≤ quadFormR (μ x) ξ ∧ quadFormR (μ x) ξ ≤ c_M * normSqR ξ ∧
      0 ≤ quadFormR (σ x) ξ ∧ quadFormR (σ x) ξ ≤ c_M * normSqR ξ

lemma isRegularEMMedium_def (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ) :
    IsRegularEMMedium Ω ε μ σ c_m c_M ↔
      0 < c_m ∧ 0 < c_M ∧
        ∀ x ∈ Ω, ∀ ξ : Vec3R,
          c_m * normSqR ξ ≤ quadFormR (ε x) ξ ∧ quadFormR (ε x) ξ ≤ c_M * normSqR ξ ∧
          c_m * normSqR ξ ≤ quadFormR (μ x) ξ ∧ quadFormR (μ x) ξ ≤ c_M * normSqR ξ ∧
          0 ≤ quadFormR (σ x) ξ ∧ quadFormR (σ x) ξ ≤ c_M * normSqR ξ := Iff.rfl

@[simp, grind =] lemma isRegularEMMedium_iff {Ω : Set Vec3R} {ε μ σ : Vec3R → Mat3R}
    {c_m c_M : ℝ} :
    IsRegularEMMedium Ω ε μ σ c_m c_M ↔
      0 < c_m ∧ 0 < c_M ∧
        ∀ x ∈ Ω, ∀ ξ : Vec3R,
          c_m * normSqR ξ ≤ quadFormR (ε x) ξ ∧ quadFormR (ε x) ξ ≤ c_M * normSqR ξ ∧
          c_m * normSqR ξ ≤ quadFormR (μ x) ξ ∧ quadFormR (μ x) ξ ≤ c_M * normSqR ξ ∧
          0 ≤ quadFormR (σ x) ξ ∧ quadFormR (σ x) ξ ≤ c_M * normSqR ξ := Iff.rfl

/-- Free space $(\varepsilon, \mu, \sigma) = (I, I, 0)$ is a regular electromagnetic medium on any
domain $\Omega \subseteq \mathbb{R}^3$ with constants $c_m = c_M = 1$. -/
theorem isRegularEMMedium_freeSpace (Ω : Set Vec3R) :
    IsRegularEMMedium Ω (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 :=
  ⟨one_pos, one_pos, fun _ _ ξ ↦ by simp [normSqR_nonneg ξ]⟩

/-- Non-vacuity witness for `IsRegularEMMedium`. -/
theorem exists_isRegularEMMedium :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ),
      Ω.Nonempty ∧ IsRegularEMMedium Ω ε μ σ c_m c_M :=
  ⟨Set.univ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 1, 1, Set.univ_nonempty,
    isRegularEMMedium_freeSpace Set.univ⟩

/-- Non-tautology witness for `IsRegularEMMedium`. -/
theorem exists_not_isRegularEMMedium :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (c_m c_M : ℝ),
      Ω.Nonempty ∧ ¬ IsRegularEMMedium Ω ε μ σ c_m c_M := by
  refine ⟨Set.univ, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, 1, 1, Set.univ_nonempty, ?_⟩
  rintro ⟨_, _, hbd⟩
  have h := (hbd 0 (Set.mem_univ 0) (stdBasisR 0)).1
  have hnorm : normSqR (stdBasisR 0) = 1 := by simp [normSqR_eq_sum_sq]
  rw [hnorm, mul_one, quadFormR_zero] at h
  linarith

/-- Complex relative permittivity $\varepsilon_r(x) = \varepsilon(x) + \frac{i}{\omega}
\sigma(x)$. -/
noncomputable def relPermittivity (ε σ : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) : Mat3C :=
  realToComplexMat (ε x) + (Complex.I / (ω : ℂ)) • realToComplexMat (σ x)

lemma relPermittivity_def (ε σ : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) :
    relPermittivity ε σ ω x =
      realToComplexMat (ε x) + (Complex.I / (ω : ℂ)) • realToComplexMat (σ x) := rfl

@[grind =] lemma relPermittivity_apply (ε σ : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) :
    relPermittivity ε σ ω x =
      realToComplexMat (ε x) + (Complex.I / (ω : ℂ)) • realToComplexMat (σ x) := rfl

@[simp] lemma relPermittivity_zero_conductivity (ε : Vec3R → Mat3R) (ω : ℝ) (x : Vec3R) :
    relPermittivity ε (fun _ ↦ 0) ω x = realToComplexMat (ε x) := by simp [relPermittivity]

/-- Cancellation of frequency denominator for $\omega \ne 0$:
$-i\omega \varepsilon_r(x) = -i\omega \varepsilon(x) + \sigma(x)$. -/
theorem neg_I_mul_omega_smul_relPermittivity (ε σ : Vec3R → Mat3R) {ω : ℝ} (hω : ω ≠ 0)
    (x : Vec3R) :
    (-Complex.I * (ω : ℂ)) • relPermittivity ε σ ω x =
      (-Complex.I * (ω : ℂ)) • realToComplexMat (ε x) + realToComplexMat (σ x) := by
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [relPermittivity, smul_add, smul_smul]
  have hcoeff : (-Complex.I * (ω : ℂ)) * (Complex.I / (ω : ℂ)) = 1 := by
    field_simp [hωC]; simp [Complex.I_sq]
  rw [hcoeff, one_smul]

/-- Membership in $H(\mathrm{curl}; \Omega) = \{u \in L^2(\Omega)^3 : \nabla \times u \in
L^2(\Omega)^3\}$. -/
def MemHCurl (Ω : Set Vec3R) (u : Vec3R → Vec3C) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp (curl3DC u) 2 (volume.restrict Ω)

lemma memHCurl_def (Ω : Set Vec3R) (u : Vec3R → Vec3C) :
    MemHCurl Ω u ↔
      MemLp u 2 (volume.restrict Ω) ∧ MemLp (curl3DC u) 2 (volume.restrict Ω) := Iff.rfl

@[simp, grind =] lemma memHCurl_iff {Ω : Set Vec3R} {u : Vec3R → Vec3C} :
    MemHCurl Ω u ↔
      MemLp u 2 (volume.restrict Ω) ∧ MemLp (curl3DC u) 2 (volume.restrict Ω) := Iff.rfl

/-- The zero field belongs to $H(\mathrm{curl}; \Omega)$ on every set $\Omega$. -/
theorem memHCurl_zero (Ω : Set Vec3R) : MemHCurl Ω 0 :=
  ⟨MemLp.zero, by rw [show curl3DC 0 = 0 from funext curl3DC_zero]; exact MemLp.zero⟩

/-- Every constant field belongs to $H(\mathrm{curl}; \Omega)$ on any finite-measure domain. -/
theorem memHCurl_const {Ω : Set Vec3R} [IsFiniteMeasure (volume.restrict Ω)] (c : Vec3C) :
    MemHCurl Ω (fun _ ↦ c) :=
  ⟨memLp_const c,
    by rw [show curl3DC (fun _ ↦ c) = 0 from funext (curl3DC_const c)]; exact MemLp.zero⟩

/-- Non-vacuity witness for `MemHCurl` on $[0, 1)^3$ with a non-a.e.-zero field. -/
theorem exists_memHCurl_not_ae_zero :
    ∃ (Ω : Set Vec3R) (u : Vec3R → Vec3C),
      0 < volume Ω ∧ ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ MemHCurl Ω u := by
  let Ω : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ico (0 : ℝ) 1
  let u : Vec3R → Vec3C := fun _ ↦ realToComplexVec (stdBasisR 0)
  have hvol : volume Ω = 1 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Ico (0 : ℝ) 1) = 1
    rw [Measure.pi_pi]; simp [Real.volume_Ico]
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol]⟩
  refine ⟨Ω, u, by simp [hvol], ?_, memHCurl_const _⟩
  intro hae
  have hne : volume.restrict Ω ≠ 0 := fun h0 ↦ by
    have happ := congr_arg (fun μ : Measure Vec3R ↦ μ Set.univ) h0; simp [hvol] at happ
  have hneBot : (ae (volume.restrict Ω)).NeBot := ae_neBot.mpr hne
  rcases hae.exists with ⟨x, hx⟩
  have h0 := congr_fun hx 0; simp [u] at h0

/-- Non-tautology witness for `MemHCurl`: a nonzero constant field fails to lie in
$H(\mathrm{curl}; \mathbb{R}^3)$. -/
theorem exists_not_memHCurl : ∃ (Ω : Set Vec3R) (u : Vec3R → Vec3C), ¬ MemHCurl Ω u := by
  let c : Vec3C := realToComplexVec (stdBasisR 0)
  have hc : c ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp [c] at this
  refine ⟨Set.univ, fun _ ↦ c, ?_⟩
  rintro ⟨hLp, _⟩
  have hlt := hLp.eLpNorm_lt_top
  have huniv_top : (volume (Set.univ : Set Vec3R)) = ⊤ := by
    have huniv : (Set.univ : Set Vec3R) = Set.univ.pi fun _ : Fin 3 ↦ (Set.univ : Set ℝ) := by
      ext x; simp
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ : Set Vec3R) = ⊤
    rw [huniv, Measure.pi_pi]; simp
  have huniv_ne : (volume : Measure Vec3R) ≠ 0 := fun h0 ↦ by
    have happ := congr_arg (fun μ : Measure Vec3R ↦ μ Set.univ) h0
    rw [huniv_top] at happ; exact ENNReal.top_ne_zero happ
  rw [Measure.restrict_univ, eLpNorm_const c (by norm_num) huniv_ne, huniv_top,
    ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by simp [hc])] at hlt
  exact lt_irrefl ⊤ hlt

/-- Tangential trace $(\nu \times E)(x) = \nu(x) \times E(x)$. -/
def tangentialTrace (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  realToComplexVec (ν x) ⨯₃ E x

lemma tangentialTrace_def (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν E x = realToComplexVec (ν x) ⨯₃ E x := rfl

@[simp, grind =] lemma tangentialTrace_apply (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν E x = realToComplexVec (ν x) ⨯₃ E x := rfl

lemma tangentialTrace_zero (ν : Vec3R → Vec3R) (x : Vec3R) : tangentialTrace ν 0 x = 0 := by
  simp [tangentialTrace]

lemma tangentialTrace_add (ν : Vec3R → Vec3R) (E₁ E₂ : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν (fun y ↦ E₁ y + E₂ y) x =
      tangentialTrace ν E₁ x + tangentialTrace ν E₂ x := by simp [tangentialTrace, map_add]

lemma tangentialTrace_smul (ν : Vec3R → Vec3R) (c : ℂ) (E : Vec3R → Vec3C) (x : Vec3R) :
    tangentialTrace ν (fun y ↦ c • E y) x = c • tangentialTrace ν E x := by
  simp [tangentialTrace, map_smul]

/-- Pointwise normal orthogonality $(\nu(x) \times E(x)) \cdot \nu(x) = 0$. -/
theorem dotProduct_tangentialTrace_normal_eq_zero (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C)
    (x : Vec3R) : tangentialTrace ν E x ⬝ᵥ realToComplexVec (ν x) = 0 := by
  rw [tangentialTrace, dotProduct_comm, dot_self_cross]

/-- Left-handed normal orthogonality $\nu(x) \cdot (\nu(x) \times E(x)) = 0$. -/
theorem dotProduct_normal_tangentialTrace_eq_zero (ν : Vec3R → Vec3R) (E : Vec3R → Vec3C)
    (x : Vec3R) : realToComplexVec (ν x) ⬝ᵥ tangentialTrace ν E x = 0 := by
  rw [tangentialTrace, dot_self_cross]

/-- Time-harmonic Maxwell equations for general complex material tensors $\varepsilon, \mu :
\mathbb{R}^3 \to \mathbb{C}^{3 \times 3}$ on $\Omega \subseteq \mathbb{R}^3$:
$\nabla \times E = i \omega \mu H$ and $\nabla \times H = -i \omega \varepsilon E + J$. -/
def SatisfiesComplexMaxwellEquations (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ Ω,
    curl3DC E x = (Complex.I * (ω : ℂ)) • (μ x *ᵥ H x) ∧
    curl3DC H x = (-Complex.I * (ω : ℂ)) • (ε x *ᵥ E x) + J x

lemma satisfiesComplexMaxwellEquations_def (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) :
    SatisfiesComplexMaxwellEquations Ω ε μ J ω E H ↔
      ∀ x ∈ Ω,
        curl3DC E x = (Complex.I * (ω : ℂ)) • (μ x *ᵥ H x) ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • (ε x *ᵥ E x) + J x := Iff.rfl

@[simp, grind =] lemma satisfiesComplexMaxwellEquations_iff {Ω : Set Vec3R} {ε μ : Vec3R → Mat3C}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesComplexMaxwellEquations Ω ε μ J ω E H ↔
      ∀ x ∈ Ω,
        curl3DC E x = (Complex.I * (ω : ℂ)) • (μ x *ᵥ H x) ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • (ε x *ᵥ E x) + J x := Iff.rfl

/-- Time-harmonic Maxwell equations for real permittivity $\varepsilon$, permeability $\mu$, and
conductivity $\sigma$ on $\Omega \subseteq \mathbb{R}^3$. -/
def SatisfiesMaxwellEquations (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) : Prop :=
  SatisfiesComplexMaxwellEquations Ω (relPermittivity ε σ ω) (fun x ↦ realToComplexMat (μ x))
    J ω E H

lemma satisfiesMaxwellEquations_def (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R)
    (J : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) :
    SatisfiesMaxwellEquations Ω ε μ σ J ω E H ↔
      SatisfiesComplexMaxwellEquations Ω (relPermittivity ε σ ω)
        (fun x ↦ realToComplexMat (μ x)) J ω E H := Iff.rfl

@[simp, grind =] lemma satisfiesMaxwellEquations_iff {Ω : Set Vec3R} {ε μ σ : Vec3R → Mat3R}
    {J : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesMaxwellEquations Ω ε μ σ J ω E H ↔
      ∀ x ∈ Ω,
        curl3DC E x = (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x) ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • (relPermittivity ε σ ω x *ᵥ E x) + J x := Iff.rfl

/-- Free-space time-harmonic Maxwell equations $\nabla \times E = i \omega H$,
$\nabla \times H = -i \omega E$ on $\Omega \subseteq \mathbb{R}^3$. -/
def SatisfiesFreeSpaceMaxwell (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ Ω,
    curl3DC E x = (Complex.I * (ω : ℂ)) • H x ∧
    curl3DC H x = (-Complex.I * (ω : ℂ)) • E x

lemma satisfiesFreeSpaceMaxwell_def (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C) :
    SatisfiesFreeSpaceMaxwell Ω ω E H ↔
      ∀ x ∈ Ω,
        curl3DC E x = (Complex.I * (ω : ℂ)) • H x ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • E x := Iff.rfl

@[simp, grind =] lemma satisfiesFreeSpaceMaxwell_iff {Ω : Set Vec3R} {ω : ℝ}
    {E H : Vec3R → Vec3C} :
    SatisfiesFreeSpaceMaxwell Ω ω E H ↔
      ∀ x ∈ Ω,
        curl3DC E x = (Complex.I * (ω : ℂ)) • H x ∧
        curl3DC H x = (-Complex.I * (ω : ℂ)) • E x := Iff.rfl

/-- Equivalence between `SatisfiesMaxwellEquations` for $(I, I, 0, 0)$ and
`SatisfiesFreeSpaceMaxwell`. -/
theorem satisfiesMaxwellEquations_freeSpace_iff {Ω : Set Vec3R} {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesMaxwellEquations Ω (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 ω E H ↔
      SatisfiesFreeSpaceMaxwell Ω ω E H := by
  simp [satisfiesMaxwellEquations_iff, satisfiesFreeSpaceMaxwell_iff]

/-- Every transverse plane wave with $\|d\|_2 = 1$ and $d \cdot P = 0$ solves the free-space
time-harmonic Maxwell equations on any domain $\Omega$. -/
theorem satisfiesFreeSpaceMaxwell_planeWave (Ω : Set Vec3R) {ω : ℝ} {d : Vec3R} {P : Vec3C}
    (hd : normSqR d = 1) (hP : realToComplexVec d ⬝ᵥ P = 0) :
    SatisfiesFreeSpaceMaxwell Ω ω (planeWaveField ω d P) (planeWaveMagneticField ω d P) :=
  fun x _ ↦ ⟨curl3DC_planeWaveField ω d P x, curl3DC_planeWaveMagneticField hd hP x⟩

/-- Non-vacuity witness for `SatisfiesFreeSpaceMaxwell` with nonzero frequency and fields. -/
theorem exists_satisfiesFreeSpaceMaxwell :
    ∃ (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ω ≠ 0 ∧ E ≠ 0 ∧ H ≠ 0 ∧ SatisfiesFreeSpaceMaxwell Ω ω E H := by
  let d : Vec3R := stdBasisR 0
  let P : Vec3C := realToComplexVec (stdBasisR 1)
  have hd : normSqR d = 1 := by simp [d, normSqR_eq_sum_sq]
  have hP : realToComplexVec d ⬝ᵥ P = 0 := by simp [d, P, dotProduct, Fin.sum_univ_three]
  refine ⟨Set.univ, 1, planeWaveField 1 d P, planeWaveMagneticField 1 d P,
    Set.univ_nonempty, one_ne_zero, ?_, ?_, satisfiesFreeSpaceMaxwell_planeWave Set.univ hd hP⟩
  · intro hE; have h1 := congr_fun (congr_fun hE 0) 1; simp [planeWaveField, P] at h1
  · intro hH; have h2 := congr_fun (congr_fun hH 0) 2
    simp [planeWaveMagneticField, d, P, cross_apply] at h2

/-- Non-tautology witness for `SatisfiesFreeSpaceMaxwell`. -/
theorem exists_not_satisfiesFreeSpaceMaxwell :
    ∃ (Ω : Set Vec3R) (ω : ℝ) (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ¬ SatisfiesFreeSpaceMaxwell Ω ω E H := by
  let c : Vec3C := realToComplexVec (stdBasisR 0)
  refine ⟨Set.univ, 1, fun _ ↦ c, fun _ ↦ c, Set.univ_nonempty, fun h ↦ ?_⟩
  have h0 := (h 0 (Set.mem_univ 0)).1
  rw [curl3DC_const] at h0
  have hc0 := congr_fun h0 0; simp [c] at hc0
  exact Complex.I_ne_zero hc0.symm

/-- Non-vacuity witness for `SatisfiesMaxwellEquations`. -/
theorem exists_satisfiesMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (J : Vec3R → Vec3C) (ω : ℝ)
      (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ω ≠ 0 ∧ E ≠ 0 ∧ H ≠ 0 ∧ SatisfiesMaxwellEquations Ω ε μ σ J ω E H := by
  rcases exists_satisfiesFreeSpaceMaxwell with ⟨Ω, ω, E, H, hΩ, hω, hE, hH, hFree⟩
  exact ⟨Ω, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 0, ω, E, H, hΩ, hω, hE, hH,
    satisfiesMaxwellEquations_freeSpace_iff.mpr hFree⟩

/-- Non-tautology witness for `SatisfiesMaxwellEquations`. -/
theorem exists_not_satisfiesMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ σ : Vec3R → Mat3R) (J : Vec3R → Vec3C) (ω : ℝ)
      (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ¬ SatisfiesMaxwellEquations Ω ε μ σ J ω E H := by
  rcases exists_not_satisfiesFreeSpaceMaxwell with ⟨Ω, ω, E, H, hΩ, hnot⟩
  exact ⟨Ω, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 0, ω, E, H, hΩ,
    fun h ↦ hnot (satisfiesMaxwellEquations_freeSpace_iff.mp h)⟩

/-- Non-vacuity witness for `SatisfiesComplexMaxwellEquations`. -/
theorem exists_satisfiesComplexMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C) (J : Vec3R → Vec3C) (ω : ℝ)
      (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ω ≠ 0 ∧ E ≠ 0 ∧ H ≠ 0 ∧ SatisfiesComplexMaxwellEquations Ω ε μ J ω E H := by
  rcases exists_satisfiesMaxwellEquations with ⟨Ω, ε, μ, σ, J, ω, E, H, hΩ, hω, hE, hH, hMax⟩
  exact ⟨Ω, relPermittivity ε σ ω, fun x ↦ realToComplexMat (μ x), J, ω, E, H, hΩ, hω, hE, hH,
    hMax⟩

/-- Non-tautology witness for `SatisfiesComplexMaxwellEquations`. -/
theorem exists_not_satisfiesComplexMaxwellEquations :
    ∃ (Ω : Set Vec3R) (ε μ : Vec3R → Mat3C) (J : Vec3R → Vec3C) (ω : ℝ)
      (E H : Vec3R → Vec3C),
      Ω.Nonempty ∧ ¬ SatisfiesComplexMaxwellEquations Ω ε μ J ω E H := by
  rcases exists_not_satisfiesMaxwellEquations with ⟨Ω, ε, μ, σ, J, ω, E, H, hΩ, hnot⟩
  exact ⟨Ω, relPermittivity ε σ ω, fun x ↦ realToComplexMat (μ x), J, ω, E, H, hΩ, hnot⟩

end MaxwellEquations

end Electromagnetism
