/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation

/-!
# Planar Symplectic Vector Calculus and Magnetic Covariant Operators

Develops planar (two-dimensional) symplectic algebra, coordinate partial derivatives, classical
vector calculus identities, and magnetic covariant differential operators on
`EuclideanSpace ℝ (Fin 2)`, together with the symmetric-gauge Landau vector potential. All
results are proved under standard Lean axioms.

## Main declarations

* `MagneticSchrodinger.symplecticJ`, `MagneticSchrodinger.symplecticJVec`,
  `MagneticSchrodinger.symplecticJComplex`, `MagneticSchrodinger.cross2D`,
  `MagneticSchrodinger.chiralVec`: standard planar symplectic matrix, quarter-turn action on
  vectors, two-dimensional cross product, chiral eigenvectors of `i J`, and algebraic identities
  (`symplecticJ_mul_symplecticJ`, `symplecticJ_transpose`, `symplecticJ_det`,
  `isHermitian_I_smul_symplecticJ`, `cross2D_eq_dot_symplecticJVec`,
  `I_smul_symplecticJVec_chiralVec`).
* `MagneticSchrodinger.partialDeriv`, `MagneticSchrodinger.grad2D`, `MagneticSchrodinger.div2D`,
  `MagneticSchrodinger.curl2D`, `MagneticSchrodinger.curlAdj2D`,
  `MagneticSchrodinger.laplacian2D`: coordinate partial derivatives and planar differential
  operators on `EuclideanSpace ℝ (Fin 2)`, with Schwarz symmetry (`partialDeriv_comm`) and the
  four second-order vector calculus identities (`curl2D_grad2D_eq_zero`,
  `div2D_curlAdj2D_eq_zero`, `curl2D_curlAdj2D_eq_neg_laplacian2D`,
  `curlAdj2D_curl2D_sub_grad2D_div2D`, `curlAdj2D_curl2D_eq_neg_laplacian2D_of_div_zero`).
* `MagneticSchrodinger.magDeriv`, `MagneticSchrodinger.magCurl`,
  `MagneticSchrodinger.magCurlAdj`, `MagneticSchrodinger.magDiv`,
  `MagneticSchrodinger.magLaplacian`, `MagneticSchrodinger.magDbar`,
  `MagneticSchrodinger.magDel`: magnetic covariant differential operators, commutator identity
  (`magDeriv_commutator`), Lichnerowicz/Landau factorization
  (`neg_magLaplacian_eq_magDel_magDbar`), chiral curl identity (`magCurl_chiral`), potential
  shift formula (`magCurl_add_potential`), and gauge covariance (`magDeriv_gauge_covariant`).
* `MagneticSchrodinger.landauPotential`: symmetric-gauge constant magnetic field potential
  `a^b(x) = (b / 2)(-x₁, x₀)`, with smoothness (`contDiff_landauPotential`), curl and divergence
  (`curl2D_landauPotential`, `div2D_landauPotential`), and Landau creation-annihilation identity
  (`neg_magLaplacian_landauPotential_sub`).
-/

public section

noncomputable section

open Matrix
open scoped Topology

namespace MagneticSchrodinger

/-! ### Section 1: Symplectic Matrix, 2D Cross Product, and Chiral Vectors -/

/-- The standard `2 × 2` real symplectic matrix `J = [[0, -1], [1, 0]]`. -/
def symplecticJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

theorem symplecticJ_def :
    symplecticJ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

@[simp]
theorem symplecticJ_apply (i j : Fin 2) :
    symplecticJ i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- The symplectic matrix squares to `-I`. -/
theorem symplecticJ_mul_symplecticJ : symplecticJ * symplecticJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symplecticJ_apply]

/-- The symplectic matrix is skew-symmetric: `Jᵀ = -J`. -/
theorem symplecticJ_transpose : symplecticJᵀ = -symplecticJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticJ_apply]

/-- The symplectic matrix has unit determinant. -/
theorem symplecticJ_det : symplecticJ.det = 1 := by
  rw [Matrix.det_fin_two]
  simp [symplecticJ_apply]

/-- Quarter-turn symplectic action `J v = (-v₁, v₀)` on two-component vectors over a ring. -/
def symplecticJVec {R : Type*} [Ring R] (v : Fin 2 → R) : Fin 2 → R :=
  ![-(v 1), v 0]

theorem symplecticJVec_def {R : Type*} [Ring R] :
    (symplecticJVec (R := R)) = fun v ↦ ![-(v 1), v 0] := by rfl

@[simp]
theorem symplecticJVec_zero {R : Type*} [Ring R] (v : Fin 2 → R) :
    symplecticJVec v 0 = -(v 1) := by rfl

@[simp]
theorem symplecticJVec_one {R : Type*} [Ring R] (v : Fin 2 → R) :
    symplecticJVec v 1 = v 0 := by rfl

/-- Applying `symplecticJVec` twice negates the vector. -/
theorem symplecticJVec_symplecticJVec {R : Type*} [Ring R] (v : Fin 2 → R) :
    symplecticJVec (symplecticJVec v) = -v := by
  ext i
  fin_cases i <;> simp

/-- `symplecticJVec` is additive. -/
theorem symplecticJVec_add {R : Type*} [Ring R] (u v : Fin 2 → R) :
    symplecticJVec (u + v) = symplecticJVec u + symplecticJVec v := by
  ext i
  fin_cases i
  · simp
    abel
  · simp

/-- `symplecticJVec` commutes with negation. -/
theorem symplecticJVec_neg {R : Type*} [Ring R] (v : Fin 2 → R) :
    symplecticJVec (-v) = -symplecticJVec v := by
  ext i
  fin_cases i <;> simp

/-- `symplecticJVec` commutes with scalar multiplication. -/
theorem symplecticJVec_smul {S R : Type*} [Monoid S] [Ring R] [DistribMulAction S R]
    (c : S) (v : Fin 2 → R) :
    symplecticJVec (c • v) = c • symplecticJVec v := by
  ext i
  fin_cases i <;> simp

/-- Matrix-vector multiplication by `symplecticJ` coincides with `symplecticJVec`. -/
theorem symplecticJ_mulVec (v : Fin 2 → ℝ) : symplecticJ.mulVec v = symplecticJVec v := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Complex symplectic action `w ↦ J w` on `Fin 2 → ℂ`, specializing `symplecticJVec`. -/
def symplecticJComplex (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  symplecticJVec w

theorem symplecticJComplex_def :
    symplecticJComplex = fun w : Fin 2 → ℂ ↦ symplecticJVec w := by rfl

@[simp]
theorem symplecticJComplex_apply (w : Fin 2 → ℂ) (j : Fin 2) :
    symplecticJComplex w j = symplecticJVec w j := by rfl

/-- The matrix `i J` on `ℂ²` is Hermitian. -/
theorem isHermitian_I_smul_symplecticJ :
    (Complex.I • symplecticJ.map Complex.ofReal).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, symplecticJ_apply]

/-- Planar scalar cross product `u × v = u₀ v₁ - u₁ v₀` over a commutative ring. -/
def cross2D {R : Type*} [CommRing R] (u v : Fin 2 → R) : R :=
  u 0 * v 1 - u 1 * v 0

theorem cross2D_def {R : Type*} [CommRing R] :
    (cross2D (R := R)) = fun u v ↦ u 0 * v 1 - u 1 * v 0 := by rfl

@[simp]
theorem cross2D_apply {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    cross2D u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- The planar cross product is antisymmetric. -/
theorem cross2D_antisymm {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    cross2D u v = -cross2D v u := by
  simp only [cross2D_apply]
  ring

/-- The planar cross product of a vector with itself vanishes. -/
theorem cross2D_self {R : Type*} [CommRing R] (u : Fin 2 → R) :
    cross2D u u = 0 := by
  simp only [cross2D_apply]
  ring

/-- The planar cross product equals the dot product with the rotated first vector:
`u × v = (J u) · v`. -/
theorem cross2D_eq_dot_symplecticJVec {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    cross2D u v = symplecticJVec u ⬝ᵥ v := by
  simp only [cross2D_apply, dotProduct, Fin.sum_univ_two, symplecticJVec_zero, symplecticJVec_one]
  ring

/-- `cross2D (star w) w` is purely imaginary for every `w : Fin 2 → ℂ`. -/
theorem star_cross2D_star_self (w : Fin 2 → ℂ) :
    star (cross2D (star w) w) = -cross2D (star w) w := by
  simp only [cross2D_apply, Pi.star_apply, star_sub, star_mul', star_star]
  ring

/-- `i (w* × w)` has vanishing imaginary part for every `w : Fin 2 → ℂ`. -/
theorem im_I_mul_cross2D_star_self (w : Fin 2 → ℂ) :
    (Complex.I * cross2D (star w) w).im = 0 := by
  have hre : (cross2D (star w) w).re = 0 := by
    have h' := congrArg Complex.re (star_cross2D_star_self w)
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h'
    linarith
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, hre]
  ring

/-- Chiral complex vector `(β, i β)` in `Fin 2 → ℂ`, spanning the `+1`-eigenspace of `i J`. -/
def chiralVec (β : ℂ) : Fin 2 → ℂ :=
  ![β, Complex.I * β]

theorem chiralVec_def : chiralVec = fun β : ℂ ↦ ![β, Complex.I * β] := by rfl

@[simp]
theorem chiralVec_zero (β : ℂ) : chiralVec β 0 = β := by rfl

@[simp]
theorem chiralVec_one (β : ℂ) : chiralVec β 1 = Complex.I * β := by rfl

/-- Cross product identity for a chiral vector with its conjugate:
`(chiralVec β)* × chiralVec β = 2 i ‖β‖²`. -/
theorem cross2D_star_chiralVec (β : ℂ) :
    cross2D (star (chiralVec β)) (chiralVec β) = Complex.I * (2 * (‖β‖ : ℂ) ^ 2) := by
  have hconj : star β * β = (‖β‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp only [cross2D_apply, Pi.star_apply, chiralVec_zero, chiralVec_one, star_mul',
    Complex.star_def, Complex.conj_I]
  calc
    (starRingEnd ℂ) β * (Complex.I * β) - -Complex.I * (starRingEnd ℂ) β * β
        = Complex.I * (2 * ((starRingEnd ℂ) β * β)) := by ring
    _ = Complex.I * (2 * (‖β‖ : ℂ) ^ 2) := by
      rw [← Complex.star_def, hconj]

/-- Cross product of a chiral vector with its conjugate expressed via component norms. -/
theorem cross2D_star_chiralVec_eq_norm_sq (β : ℂ) :
    cross2D (star (chiralVec β)) (chiralVec β) =
      Complex.I * ((‖chiralVec β 0‖ ^ 2 + ‖chiralVec β 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [cross2D_star_chiralVec]
  simp only [chiralVec_zero, chiralVec_one, norm_mul, Complex.norm_I, one_mul]
  push_cast
  ring

/-- Hermitian inner product of a chiral vector with `J (chiralVec β)`. -/
theorem dot_star_symplecticJVec_chiralVec (β : ℂ) :
    star (chiralVec β) ⬝ᵥ symplecticJVec (chiralVec β) =
      -Complex.I * ((‖chiralVec β 0‖ ^ 2 + ‖chiralVec β 1‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : (starRingEnd ℂ) β * β = (‖β‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, symplecticJVec_zero, symplecticJVec_one,
    chiralVec_zero, chiralVec_one, Complex.star_def, map_mul, Complex.conj_I, norm_mul,
    Complex.norm_I, one_mul]
  push_cast
  calc
    (starRingEnd ℂ) β * -(Complex.I * β) + -Complex.I * (starRingEnd ℂ) β * β
        = -Complex.I * (2 * ((starRingEnd ℂ) β * β)) := by ring
    _ = -Complex.I * ((‖β‖ : ℂ) ^ 2 + (‖β‖ : ℂ) ^ 2) := by
      rw [hconj]
      ring

/-- Every chiral vector is a `+1`-eigenvector of `i J`. -/
theorem I_smul_symplecticJVec_chiralVec (β : ℂ) :
    Complex.I • symplecticJVec (chiralVec β) = chiralVec β := by
  ext i
  fin_cases i
  · simp [← mul_assoc]
  · simp

/-! ### Section 2: Coordinate Partial Derivatives and 2D Vector Calculus -/

section PartialDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate partial derivative `∂_j f(x)` on `EuclideanSpace ℝ (Fin 2)` defined via the
Fréchet derivative along the `j`-th standard basis vector. -/
def partialDeriv (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → E)
    (x : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

theorem partialDeriv_def (j : Fin 2) :
    (partialDeriv (E := E) j) = fun f x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) := by rfl

@[simp]
theorem partialDeriv_apply (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → E)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by rfl

/-- Partial derivative of a sum. -/
theorem partialDeriv_add {f g : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    partialDeriv j (fun y ↦ f y + g y) x = partialDeriv j f x + partialDeriv j g x := by
  simp only [partialDeriv_apply]
  change fderiv ℝ (f + g) x (EuclideanSpace.single j 1) = _
  rw [fderiv_add hf hg]
  rfl

/-- Partial derivative of a difference. -/
theorem partialDeriv_sub {f g : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    partialDeriv j (fun y ↦ f y - g y) x = partialDeriv j f x - partialDeriv j g x := by
  simp only [partialDeriv_apply]
  change fderiv ℝ (f - g) x (EuclideanSpace.single j 1) = _
  rw [fderiv_sub hf hg]
  rfl

/-- Partial derivative of a negated function. -/
theorem partialDeriv_neg (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) :
    partialDeriv j (fun y ↦ -f y) x = -partialDeriv j f x := by
  simp only [partialDeriv_apply]
  change fderiv ℝ (-f) x (EuclideanSpace.single j 1) = _
  rw [fderiv_neg]
  rfl

/-- Partial derivative of a constant function vanishes. -/
theorem partialDeriv_const (c : E) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    partialDeriv j (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_apply]

/-- Partial derivative commutes with constant scalar multiplication. -/
theorem partialDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {f : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (c : 𝕜) (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    partialDeriv j (fun y ↦ c • f y) x = c • partialDeriv j f x := by
  simp only [partialDeriv_apply]
  change fderiv ℝ (c • f) x (EuclideanSpace.single j 1) = _
  rw [fderiv_const_smul hf]
  rfl

/-- Leibniz rule for a real scalar function times a vector-valued function. -/
theorem partialDeriv_smul {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    partialDeriv j (fun y ↦ c y • f y) x =
      partialDeriv j c x • f x + c x • partialDeriv j f x := by
  simp only [partialDeriv_apply]
  change fderiv ℝ (c • f) x (EuclideanSpace.single j 1) = _
  rw [fderiv_smul hc hf]
  simp [add_comm]

/-- Product rule for partial derivatives of functions valued in a normed commutative `ℝ`-algebra
(covering both `ℝ` and `ℂ`). -/
theorem partialDeriv_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : EuclideanSpace ℝ (Fin 2) → A} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    partialDeriv j (fun y ↦ f y * g y) x =
      partialDeriv j f x * g x + f x * partialDeriv j g x := by
  simp only [partialDeriv_apply]
  change fderiv ℝ (f * g) x (EuclideanSpace.single j 1) = _
  rw [fderiv_mul hf hg]
  simp [add_comm, mul_comm]

/-- Partial derivative commutes with the inclusion `ℝ → ℂ`. -/
theorem partialDeriv_ofReal_comp {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    partialDeriv j (fun y ↦ (g y : ℂ)) x = ((partialDeriv j g x : ℝ) : ℂ) := by
  have hcomp : HasFDerivAt (fun y ↦ Complex.ofRealCLM (g y))
      (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
  simp only [partialDeriv_apply]
  change fderiv ℝ (fun y ↦ Complex.ofRealCLM (g y)) x (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv]
  rfl

/-- A `C²` function at `x` has differentiable partial derivatives at `x`. -/
theorem differentiableAt_partialDeriv_of_contDiffAt {f : EuclideanSpace ℝ (Fin 2) → E}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) :
    DifferentiableAt ℝ (partialDeriv j f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hev : DifferentiableAt ℝ
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).differentiableAt
  exact hev.comp x hfd

/-- Schwarz symmetry of mixed second partial derivatives for `C²` functions on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem partialDeriv_comm {f : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hstep : ∀ a b : Fin 2,
      partialDeriv a (partialDeriv b f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hcomp : HasFDerivAt
        (fun y ↦ ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1) (fderiv ℝ f y))
        ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1)).comp
          (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1)).hasFDerivAt.comp x
        hfd.hasFDerivAt
    simp only [partialDeriv_apply]
    change fderiv ℝ
      (fun y ↦ ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1) (fderiv ℝ f y))
      x (EuclideanSpace.single a 1) = _
    rw [hcomp.fderiv]
    rfl
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by simp : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2))
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end PartialDeriv

/-- Planar gradient `∇f(x) = (∂₀ f(x), ∂₁ f(x))`. -/
def grad2D (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  fun j ↦ partialDeriv j f x

theorem grad2D_def :
    grad2D = fun f x j ↦ partialDeriv j f x := by rfl

@[simp]
theorem grad2D_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) :
    grad2D f x j = partialDeriv j f x := by rfl

/-- Planar divergence `div v(x) = ∂₀ v₀(x) + ∂₁ v₁(x)`. -/
def div2D (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialDeriv 0 (fun y ↦ v y 0) x + partialDeriv 1 (fun y ↦ v y 1) x

theorem div2D_def :
    div2D = fun v x ↦ partialDeriv 0 (fun y ↦ v y 0) x + partialDeriv 1 (fun y ↦ v y 1) x := by
  rfl

@[simp]
theorem div2D_apply (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    div2D v x = partialDeriv 0 (fun y ↦ v y 0) x + partialDeriv 1 (fun y ↦ v y 1) x := by rfl

/-- Planar scalar curl `curl v(x) = ∂₀ v₁(x) - ∂₁ v₀(x)`. -/
def curl2D (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialDeriv 0 (fun y ↦ v y 1) x - partialDeriv 1 (fun y ↦ v y 0) x

theorem curl2D_def :
    curl2D = fun v x ↦ partialDeriv 0 (fun y ↦ v y 1) x - partialDeriv 1 (fun y ↦ v y 0) x := by
  rfl

@[simp]
theorem curl2D_apply (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curl2D v x = partialDeriv 0 (fun y ↦ v y 1) x - partialDeriv 1 (fun y ↦ v y 0) x := by rfl

/-- Formal `L²`-adjoint of the planar scalar curl: `curl* f(x) = (∂₁ f(x), -∂₀ f(x))`. -/
def curlAdj2D (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![partialDeriv 1 f x, -partialDeriv 0 f x]

theorem curlAdj2D_def :
    curlAdj2D = fun f x ↦ ![partialDeriv 1 f x, -partialDeriv 0 f x] := by rfl

@[simp]
theorem curlAdj2D_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curlAdj2D f x 0 = partialDeriv 1 f x := by rfl

@[simp]
theorem curlAdj2D_one (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curlAdj2D f x 1 = -partialDeriv 0 f x := by rfl

/-- `curl* f = -J (∇f)`. -/
theorem curlAdj2D_eq_neg_symplecticJVec_grad2D (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curlAdj2D f x = -symplecticJVec (grad2D f x) := by
  ext i
  fin_cases i <;> simp

/-- Planar Laplacian `Δf(x) = ∂₀² f(x) + ∂₁² f(x)` for functions into a real normed space. -/
def laplacian2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  partialDeriv 0 (partialDeriv 0 f) x + partialDeriv 1 (partialDeriv 1 f) x

theorem laplacian2D_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (laplacian2D (E := E)) =
      fun f x ↦ partialDeriv 0 (partialDeriv 0 f) x + partialDeriv 1 (partialDeriv 1 f) x := by
  rfl

@[simp]
theorem laplacian2D_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D f x = partialDeriv 0 (partialDeriv 0 f) x + partialDeriv 1 (partialDeriv 1 f) x :=
  by rfl

/-- `curl (∇f) = 0` for `C²` scalar functions. -/
theorem curl2D_grad2D_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    curl2D (grad2D f) x = 0 := by
  simp only [curl2D_apply, grad2D_apply]
  rw [partialDeriv_comm hf 0 1, sub_self]

/-- `div (curl* f) = 0` for `C²` scalar functions. -/
theorem div2D_curlAdj2D_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    div2D (curlAdj2D f) x = 0 := by
  simp only [div2D_apply, curlAdj2D_zero, curlAdj2D_one]
  rw [partialDeriv_neg, partialDeriv_comm hf 0 1, add_neg_cancel]

/-- `curl (curl* f) = -Δf`. -/
theorem curl2D_curlAdj2D_eq_neg_laplacian2D (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curl2D (curlAdj2D f) x = -laplacian2D f x := by
  simp only [curl2D_apply, curlAdj2D_zero, curlAdj2D_one, laplacian2D_apply]
  rw [partialDeriv_neg]
  ring

private theorem contDiffAt_coord {v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v x) (j : Fin 2) :
    ContDiffAt ℝ 2 (fun y ↦ v y j) x := by
  let p : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact p.contDiff.contDiffAt.comp x hv

private theorem partialDeriv_eval_pi {v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : DifferentiableAt ℝ v x) (i j : Fin 2) :
    partialDeriv i v x j = partialDeriv i (fun y ↦ v y j) x := by
  let p : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hcomp : HasFDerivAt (fun y ↦ p (v y)) (p.comp (fderiv ℝ v x)) x :=
    p.hasFDerivAt.comp x hv.hasFDerivAt
  simp only [partialDeriv_apply]
  change (fderiv ℝ v x (EuclideanSpace.single i 1)) j =
    fderiv ℝ (fun y ↦ p (v y)) x (EuclideanSpace.single i 1)
  rw [hcomp.fderiv]
  rfl

private theorem laplacian2D_eval_pi {v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v x) (j : Fin 2) :
    laplacian2D v x j = laplacian2D (fun y ↦ v y j) x := by
  have hcomp_deriv : ∀ i : Fin 2,
      partialDeriv i (partialDeriv i v) x j =
        partialDeriv i (partialDeriv i (fun y ↦ v y j)) x := by
    intro i
    have hdiff_i : DifferentiableAt ℝ (partialDeriv i v) x :=
      differentiableAt_partialDeriv_of_contDiffAt hv i
    have heq : (fun y ↦ partialDeriv i v y j) =ᶠ[𝓝 x] partialDeriv i (fun y ↦ v y j) := by
      filter_upwards [(hv.eventually (by simp : (2 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))).mono fun y hy ↦
        hy.differentiableAt (by simp)] with y hy
      exact partialDeriv_eval_pi hy i j
    rw [partialDeriv_eval_pi hdiff_i i j, partialDeriv_apply, heq.fderiv_eq, ← partialDeriv_apply]
  simp only [laplacian2D_apply, Pi.add_apply, hcomp_deriv 0, hcomp_deriv 1]

/-- Vector Laplacian identity in 2D: `curl* (curl v) - ∇(div v) = -Δv` for `C²` vector fields. -/
theorem curlAdj2D_curl2D_sub_grad2D_div2D {v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v x) :
    curlAdj2D (curl2D v) x - grad2D (div2D v) x = -laplacian2D v x := by
  have hv0 : ContDiffAt ℝ 2 (fun y ↦ v y 0) x := contDiffAt_coord hv 0
  have hv1 : ContDiffAt ℝ 2 (fun y ↦ v y 1) x := contDiffAt_coord hv 1
  have hd00 := differentiableAt_partialDeriv_of_contDiffAt hv0 0
  have hd01 := differentiableAt_partialDeriv_of_contDiffAt hv0 1
  have hd10 := differentiableAt_partialDeriv_of_contDiffAt hv1 0
  have hd11 := differentiableAt_partialDeriv_of_contDiffAt hv1 1
  ext i
  match i with
  | 0 =>
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [laplacian2D_eval_pi hv 0]
    simp only [curlAdj2D_zero, grad2D_apply, curl2D_def, div2D_def, laplacian2D_apply]
    rw [partialDeriv_sub hd10 hd01 1, partialDeriv_add hd00 hd11 0, partialDeriv_comm hv1 0 1]
    ring
  | 1 =>
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [laplacian2D_eval_pi hv 1]
    simp only [curlAdj2D_one, grad2D_apply, curl2D_def, div2D_def, laplacian2D_apply]
    rw [partialDeriv_sub hd10 hd01 0, partialDeriv_add hd00 hd11 1, partialDeriv_comm hv0 0 1]
    ring

/-- For a divergence-free `C²` planar vector field, `curl* (curl v) = -Δv`. -/
theorem curlAdj2D_curl2D_eq_neg_laplacian2D_of_div_zero
    {v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffAt ℝ 2 v x) (hdiv : ∀ y, div2D v y = 0) :
    curlAdj2D (curl2D v) x = -laplacian2D v x := by
  have hgrad : grad2D (div2D v) x = 0 := by
    ext j
    have heq : div2D v = fun _ ↦ (0 : ℝ) := funext hdiv
    simp [grad2D_apply, heq]
  have h := curlAdj2D_curl2D_sub_grad2D_div2D hv
  rwa [hgrad, sub_zero] at h

/-! ### Section 3: Magnetic Covariant Differential Operators -/

/-- Magnetic covariant partial derivative `D_{q, j} f = ∂_j f - i q_j f`. -/
def magDeriv (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (j : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  partialDeriv j f x - Complex.I * (q x j : ℂ) * f x

theorem magDeriv_def (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (j : Fin 2) :
    magDeriv q j = fun f x ↦ partialDeriv j f x - Complex.I * (q x j : ℂ) * f x := by rfl

@[simp]
theorem magDeriv_apply (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (j : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magDeriv q j f x = partialDeriv j f x - Complex.I * (q x j : ℂ) * f x := by rfl

/-- `magDeriv` is additive in the function argument. -/
theorem magDeriv_add (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (j : Fin 2)
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    magDeriv q j (fun y ↦ f y + g y) x = magDeriv q j f x + magDeriv q j g x := by
  simp only [magDeriv_apply]
  rw [partialDeriv_add hf hg]
  ring

/-- `magDeriv` respects subtraction in the function argument. -/
theorem magDeriv_sub (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (j : Fin 2)
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    magDeriv q j (fun y ↦ f y - g y) x = magDeriv q j f x - magDeriv q j g x := by
  simp only [magDeriv_apply]
  rw [partialDeriv_sub hf hg]
  ring

/-- `magDeriv` commutes with negation. -/
theorem magDeriv_neg (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (j : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magDeriv q j (fun y ↦ -f y) x = -magDeriv q j f x := by
  simp only [magDeriv_apply]
  rw [partialDeriv_neg]
  ring

/-- `magDeriv` commutes with multiplication by a complex constant. -/
theorem magDeriv_const_mul (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (j : Fin 2)
    (c : ℂ) {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) :
    magDeriv q j (fun y ↦ c * f y) x = c * magDeriv q j f x := by
  simp only [magDeriv_apply]
  have hsmul := partialDeriv_const_smul (𝕜 := ℂ) c hf j
  simp only [smul_eq_mul] at hsmul
  rw [hsmul]
  ring

/-- Magnetic scalar curl `curl_q w = D_{q, 0} w₁ - D_{q, 1} w₀`. -/
def magCurl (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  magDeriv q 0 (fun y ↦ w y 1) x - magDeriv q 1 (fun y ↦ w y 0) x

theorem magCurl_def (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :
    magCurl q =
      fun w x ↦ magDeriv q 0 (fun y ↦ w y 1) x - magDeriv q 1 (fun y ↦ w y 0) x := by rfl

@[simp]
theorem magCurl_apply (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magCurl q w x = magDeriv q 0 (fun y ↦ w y 1) x - magDeriv q 1 (fun y ↦ w y 0) x := by rfl

/-- Formal `L²`-adjoint of the magnetic curl: `curl_q* f = (D_{q, 1} f, -D_{q, 0} f)`. -/
def magCurlAdj (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  ![magDeriv q 1 f x, -magDeriv q 0 f x]

theorem magCurlAdj_def (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :
    magCurlAdj q = fun f x ↦ ![magDeriv q 1 f x, -magDeriv q 0 f x] := by rfl

@[simp]
theorem magCurlAdj_zero (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magCurlAdj q f x 0 = magDeriv q 1 f x := by rfl

@[simp]
theorem magCurlAdj_one (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magCurlAdj q f x 1 = -magDeriv q 0 f x := by rfl

/-- Magnetic divergence `div_q w = D_{q, 0} w₀ + D_{q, 1} w₁`. -/
def magDiv (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  magDeriv q 0 (fun y ↦ w y 0) x + magDeriv q 1 (fun y ↦ w y 1) x

theorem magDiv_def (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :
    magDiv q =
      fun w x ↦ magDeriv q 0 (fun y ↦ w y 0) x + magDeriv q 1 (fun y ↦ w y 1) x := by rfl

@[simp]
theorem magDiv_apply (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magDiv q w x = magDeriv q 0 (fun y ↦ w y 0) x + magDeriv q 1 (fun y ↦ w y 1) x := by rfl

/-- Magnetic Laplacian `Δ_q f = D_{q, 0}² f + D_{q, 1}² f`. -/
def magLaplacian (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  magDeriv q 0 (magDeriv q 0 f) x + magDeriv q 1 (magDeriv q 1 f) x

theorem magLaplacian_def (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :
    magLaplacian q =
      fun f x ↦ magDeriv q 0 (magDeriv q 0 f) x + magDeriv q 1 (magDeriv q 1 f) x := by rfl

@[simp]
theorem magLaplacian_apply (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magLaplacian q f x = magDeriv q 0 (magDeriv q 0 f) x + magDeriv q 1 (magDeriv q 1 f) x := by
  rfl

/-- Magnetic Wirtinger annihilation operator `∂̄_q f = D_{q, 0} f + i D_{q, 1} f`. -/
def magDbar (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  magDeriv q 0 f x + Complex.I * magDeriv q 1 f x

theorem magDbar_def (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :
    magDbar q = fun f x ↦ magDeriv q 0 f x + Complex.I * magDeriv q 1 f x := by rfl

@[simp]
theorem magDbar_apply (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magDbar q f x = magDeriv q 0 f x + Complex.I * magDeriv q 1 f x := by rfl

/-- Magnetic Wirtinger creation operator `∂_q f = D_{q, 0} f - i D_{q, 1} f`. -/
def magDel (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  magDeriv q 0 f x - Complex.I * magDeriv q 1 f x

theorem magDel_def (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :
    magDel q = fun f x ↦ magDeriv q 0 f x - Complex.I * magDeriv q 1 f x := by rfl

@[simp]
theorem magDel_apply (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magDel q f x = magDeriv q 0 f x - Complex.I * magDeriv q 1 f x := by rfl

private theorem differentiableAt_coord {q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hq : DifferentiableAt ℝ q x) (j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ q y j) x := by
  let p : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact p.differentiableAt.comp x hq

private theorem differentiableAt_ofReal_coord {q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hq : DifferentiableAt ℝ q x) (j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ (q y j : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_coord hq j)

private theorem differentiableAt_magDeriv {q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hq : DifferentiableAt ℝ q x) (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) :
    DifferentiableAt ℝ (magDeriv q j f) x := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hpd : DifferentiableAt ℝ (partialDeriv j f) x :=
    differentiableAt_partialDeriv_of_contDiffAt hf j
  have hq' : DifferentiableAt ℝ (fun y ↦ (q y j : ℂ)) x := differentiableAt_ofReal_coord hq j
  change DifferentiableAt ℝ (fun y ↦ partialDeriv j f y - Complex.I * (q y j : ℂ) * f y) x
  exact hpd.sub (((differentiableAt_const Complex.I).mul hq').mul hf1)

/-- Commutator of magnetic covariant derivatives equals `-i (curl q) f`. -/
theorem magDeriv_commutator {q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hq : DifferentiableAt ℝ q x) (hf : ContDiffAt ℝ 2 f x) :
    magDeriv q 0 (magDeriv q 1 f) x - magDeriv q 1 (magDeriv q 0 f) x =
      -Complex.I * (curl2D q x : ℂ) * f x := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hpd0 : DifferentiableAt ℝ (partialDeriv 0 f) x :=
    differentiableAt_partialDeriv_of_contDiffAt hf 0
  have hpd1 : DifferentiableAt ℝ (partialDeriv 1 f) x :=
    differentiableAt_partialDeriv_of_contDiffAt hf 1
  have hq0 : DifferentiableAt ℝ (fun y ↦ q y 0) x := differentiableAt_coord hq 0
  have hq1 : DifferentiableAt ℝ (fun y ↦ q y 1) x := differentiableAt_coord hq 1
  have hq0C : DifferentiableAt ℝ (fun y ↦ (q y 0 : ℂ)) x := differentiableAt_ofReal_coord hq 0
  have hq1C : DifferentiableAt ℝ (fun y ↦ (q y 1 : ℂ)) x := differentiableAt_ofReal_coord hq 1
  have hIconst : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Complex.I) x :=
    differentiableAt_const Complex.I
  have hIq0 : DifferentiableAt ℝ (fun y ↦ Complex.I * (q y 0 : ℂ)) x := hIconst.mul hq0C
  have hIq1 : DifferentiableAt ℝ (fun y ↦ Complex.I * (q y 1 : ℂ)) x := hIconst.mul hq1C
  have hterm0 : DifferentiableAt ℝ (fun y ↦ Complex.I * (q y 0 : ℂ) * f y) x := hIq0.mul hf1
  have hterm1 : DifferentiableAt ℝ (fun y ↦ Complex.I * (q y 1 : ℂ) * f y) x := hIq1.mul hf1
  simp only [magDeriv_def, curl2D_apply]
  rw [partialDeriv_sub hpd1 hterm1 0, partialDeriv_sub hpd0 hterm0 1]
  rw [partialDeriv_mul hIq1 hf1 0, partialDeriv_mul hIq0 hf1 1]
  rw [partialDeriv_mul hIconst hq1C 0, partialDeriv_mul hIconst hq0C 1]
  rw [partialDeriv_const, partialDeriv_const]
  rw [partialDeriv_ofReal_comp hq1 0, partialDeriv_ofReal_comp hq0 1]
  rw [partialDeriv_comm hf 0 1]
  push_cast
  ring

/-- Magnetic Laplacian factorization via Wirtinger operators:
`-Δ_q f = -∂_q (∂̄_q f) + (curl q) f`. -/
theorem neg_magLaplacian_eq_magDel_magDbar {q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hq : DifferentiableAt ℝ q x) (hf : ContDiffAt ℝ 2 f x) :
    -magLaplacian q f x = -magDel q (magDbar q f) x + (curl2D q x : ℂ) * f x := by
  have hd0 : DifferentiableAt ℝ (magDeriv q 0 f) x := differentiableAt_magDeriv hq hf 0
  have hd1 : DifferentiableAt ℝ (magDeriv q 1 f) x := differentiableAt_magDeriv hq hf 1
  have hId1 : DifferentiableAt ℝ (fun y ↦ Complex.I * magDeriv q 1 f y) x :=
    (differentiableAt_const Complex.I).mul hd1
  have hcomm := magDeriv_commutator hq hf
  have hdel : magDel q (magDbar q f) x =
      magLaplacian q f x + (curl2D q x : ℂ) * f x := by
    simp only [magDel_apply, magDbar_def, magLaplacian_apply]
    rw [magDeriv_add q 0 hd0 hId1, magDeriv_add q 1 hd0 hId1]
    rw [magDeriv_const_mul q 0 Complex.I hd1, magDeriv_const_mul q 1 Complex.I hd1]
    have hsplit :
        magDeriv q 0 (magDeriv q 0 f) x + Complex.I * magDeriv q 0 (magDeriv q 1 f) x -
          Complex.I * (magDeriv q 1 (magDeriv q 0 f) x +
            Complex.I * magDeriv q 1 (magDeriv q 1 f) x) =
        magDeriv q 0 (magDeriv q 0 f) x + magDeriv q 1 (magDeriv q 1 f) x +
          Complex.I * (magDeriv q 0 (magDeriv q 1 f) x -
            magDeriv q 1 (magDeriv q 0 f) x) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(magDeriv q 1 (magDeriv q 1 f) x) * hI2
    rw [hsplit, hcomm]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((curl2D q x : ℂ) * f x) * hI2
  linear_combination hdel

/-- Magnetic curl of a chiral vector field equals `i ∂̄_q β`. -/
theorem magCurl_chiral (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    {β : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hβ : DifferentiableAt ℝ β x) :
    magCurl q (fun y ↦ chiralVec (β y)) x = Complex.I * magDbar q β x := by
  simp only [magCurl_apply, magDbar_apply, chiralVec_zero, chiralVec_one]
  rw [magDeriv_const_mul q 0 Complex.I hβ]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(magDeriv q 1 β x) * hI2

/-- Magnetic divergence of a chiral vector field equals `∂̄_q β`. -/
theorem magDiv_chiral (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    {β : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hβ : DifferentiableAt ℝ β x) :
    magDiv q (fun y ↦ chiralVec (β y)) x = magDbar q β x := by
  simp only [magDiv_apply, magDbar_apply, chiralVec_zero, chiralVec_one]
  rw [magDeriv_const_mul q 1 Complex.I hβ]

/-- Applying `symplecticJVec` to `magCurlAdj q f` recovers the magnetic gradient
`(D_{q,0}f, D_{q,1}f)`. -/
theorem symplecticJVec_magCurlAdj (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    symplecticJVec (magCurlAdj q f x) = fun j ↦ magDeriv q j f x := by
  ext j
  fin_cases j <;> simp

/-- `curl_q (curl_q* f) = -Δ_q f`. -/
theorem magCurl_magCurlAdj_eq_neg_magLaplacian (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magCurl q (magCurlAdj q f) x = -magLaplacian q f x := by
  simp only [magCurl_apply, magCurlAdj_zero, magCurlAdj_one, magLaplacian_apply]
  rw [magDeriv_neg]
  ring

/-- Potential-shift formula for the magnetic curl:
`curl_{q + p} w = curl_q w - i (p × w)`. -/
theorem magCurl_add_potential (q p : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magCurl (fun y ↦ q y + p y) w x =
      magCurl q w x - Complex.I * cross2D (fun j ↦ (p x j : ℂ)) (w x) := by
  simp only [magCurl_apply, magDeriv_apply, cross2D_apply, Pi.add_apply]
  push_cast
  ring

/-- Gauge covariance of magnetic covariant derivatives:
`D_{q + ∇γ, j} (e^{i γ} f) = e^{i γ} D_{q, j} f`. -/
theorem magDeriv_gauge_covariant (q : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    {γ : EuclideanSpace ℝ (Fin 2) → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ x)
    (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    magDeriv (fun y ↦ q y + grad2D γ y) j
      (fun y ↦ Complex.exp (Complex.I * (γ y : ℂ)) * f y) x =
      Complex.exp (Complex.I * (γ x : ℂ)) * magDeriv q j f x := by
  have hγC : DifferentiableAt ℝ (fun y ↦ (γ y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hγ
  have hIγ : DifferentiableAt ℝ (fun y ↦ Complex.I * (γ y : ℂ)) x :=
    (differentiableAt_const Complex.I).mul hγC
  have hexp_has : HasFDerivAt (fun y ↦ Complex.exp (Complex.I * (γ y : ℂ)))
      (Complex.exp (Complex.I * (γ x : ℂ)) • fderiv ℝ (fun y ↦ Complex.I * (γ y : ℂ)) x) x := by
    have h1 : HasDerivAt Complex.exp (Complex.exp (Complex.I * (γ x : ℂ)))
        (Complex.I * (γ x : ℂ)) := Complex.hasDerivAt_exp _
    have h2 : HasFDerivAt Complex.exp
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (Complex.exp (Complex.I * (γ x : ℂ)))) (Complex.I * (γ x : ℂ)) :=
      h1.hasFDerivAt
    have h3 := (h2.restrictScalars ℝ).comp x hIγ.hasFDerivAt
    have hderiv :
        (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (Complex.exp (Complex.I * (γ x : ℂ))))).comp
          (fderiv ℝ (fun y ↦ Complex.I * (γ y : ℂ)) x) =
        Complex.exp (Complex.I * (γ x : ℂ)) •
          fderiv ℝ (fun y ↦ Complex.I * (γ y : ℂ)) x := by
      ext v
      simp [mul_comm]
    rwa [hderiv] at h3
  have hexp_diff : DifferentiableAt ℝ (fun y ↦ Complex.exp (Complex.I * (γ y : ℂ))) x :=
    hexp_has.differentiableAt
  have hpd_exp : partialDeriv j (fun y ↦ Complex.exp (Complex.I * (γ y : ℂ))) x =
      Complex.exp (Complex.I * (γ x : ℂ)) * (Complex.I * ((partialDeriv j γ x : ℝ) : ℂ)) := by
    simp only [partialDeriv_apply]
    rw [hexp_has.fderiv]
    simp only [smul_apply, smul_eq_mul]
    congr 1
    have hI_pd : fderiv ℝ (fun y ↦ Complex.I * (γ y : ℂ)) x (EuclideanSpace.single j 1) =
        Complex.I * partialDeriv j (fun y ↦ (γ y : ℂ)) x := by
      have hsmul := partialDeriv_const_smul (𝕜 := ℂ) Complex.I hγC j
      simpa [partialDeriv_apply, smul_eq_mul] using hsmul
    rw [hI_pd, partialDeriv_ofReal_comp hγ j, partialDeriv_apply]
  simp only [magDeriv_apply, Pi.add_apply, grad2D_apply]
  rw [partialDeriv_mul hexp_diff hf j, hpd_exp]
  push_cast
  ring

/-! ### Section 4: Symmetric-Gauge Constant Magnetic Potential -/

/-- Symmetric-gauge vector potential `a^b(x) = (b / 2) J x = (b / 2) (-x₁, x₀)` generating the
constant planar magnetic field `b`. -/
def landauPotential (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  fun j ↦ (b / 2) * symplecticJVec (fun k ↦ x k) j

theorem landauPotential_def (b : ℝ) :
    landauPotential b = fun x j ↦ (b / 2) * symplecticJVec (fun k ↦ x k) j := by rfl

@[simp]
theorem landauPotential_zero (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    landauPotential b x 0 = -(b / 2) * x 1 := by
  simp only [landauPotential_def, symplecticJVec_zero]
  ring

@[simp]
theorem landauPotential_one (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    landauPotential b x 1 = (b / 2) * x 0 := by rfl

/-- Zero field gives the zero Landau potential. -/
theorem landauPotential_zero_field (x : EuclideanSpace ℝ (Fin 2)) :
    landauPotential 0 x = 0 := by
  ext j
  fin_cases j <;> simp

/-- Additivity of the Landau potential in the magnetic field strength. -/
theorem landauPotential_add (b₁ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    landauPotential (b₁ + b₂) x = landauPotential b₁ x + landauPotential b₂ x := by
  ext j
  fin_cases j <;> simp <;> ring

/-- Homogeneity of the Landau potential in the magnetic field strength. -/
theorem landauPotential_smul (c b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    landauPotential (c * b) x = c • landauPotential b x := by
  ext j
  fin_cases j <;> simp <;> ring

private def landauPotentialCLM (b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    match j with
    | 0 => -(b / 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    | 1 => (b / 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)

private theorem landauPotential_eq_clm (b : ℝ) :
    landauPotential b = landauPotentialCLM b := by
  ext x j
  fin_cases j <;> simp [landauPotentialCLM]

/-- The Landau potential is smooth (`C^n` for any `n`). -/
theorem contDiff_landauPotential (b : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (landauPotential b) := by
  rw [landauPotential_eq_clm]
  exact (landauPotentialCLM b).contDiff

/-- The Landau potential is differentiable at every point. -/
theorem differentiableAt_landauPotential (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (landauPotential b) x :=
  (contDiff_landauPotential b 1).differentiable (by simp) x

private theorem partialDeriv_coord_proj (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x = if j = i then 1 else 0 := by
  have hlin : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) = EuclideanSpace.proj (𝕜 := ℝ) j := rfl
  simp only [partialDeriv_apply, hlin, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.proj, EuclideanSpace.single, PiLp.single_apply]

/-- The symmetric-gauge Landau potential has constant magnetic field `curl a^b = b`. -/
theorem curl2D_landauPotential (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    curl2D (landauPotential b) x = b := by
  have hp0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  simp only [curl2D_apply, landauPotential_zero, landauPotential_one]
  have h1 := partialDeriv_const_smul (𝕜 := ℝ) (b / 2) hp0 0
  have h2 := partialDeriv_const_smul (𝕜 := ℝ) (-(b / 2)) hp1 1
  simp only [smul_eq_mul] at h1 h2
  rw [h1, h2, partialDeriv_coord_proj, partialDeriv_coord_proj]
  norm_num

/-- The symmetric-gauge Landau potential is divergence-free (`div a^b = 0`). -/
theorem div2D_landauPotential (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    div2D (landauPotential b) x = 0 := by
  have hp0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  simp only [div2D_apply, landauPotential_zero, landauPotential_one]
  have h1 := partialDeriv_const_smul (𝕜 := ℝ) (-(b / 2)) hp1 0
  have h2 := partialDeriv_const_smul (𝕜 := ℝ) (b / 2) hp0 1
  simp only [smul_eq_mul] at h1 h2
  rw [h1, h2, partialDeriv_coord_proj, partialDeriv_coord_proj]
  norm_num

/-- Landau creation-annihilation factorization for the symmetric-gauge potential:
`-Δ_{a^b} f - b f = -∂_{a^b} (∂̄_{a^b} f)`. -/
theorem neg_magLaplacian_landauPotential_sub (b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    -magLaplacian (landauPotential b) f x - (b : ℂ) * f x =
      -magDel (landauPotential b) (magDbar (landauPotential b) f) x := by
  have h := neg_magLaplacian_eq_magDel_magDbar (differentiableAt_landauPotential b x) hf
  rw [curl2D_landauPotential] at h
  linear_combination h

end MagneticSchrodinger

end
