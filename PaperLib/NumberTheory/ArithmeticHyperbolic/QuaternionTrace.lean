module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Algebra.Quaternion.NormForm

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Algebra.Quaternion.SymbolEquiv

/-!
# $\mathrm{SL}(2)$ Trace Identities and Quaternion Matrix Representations

This module develops the foundational trace-polynomial identities and matrix representations of
quaternion algebras used in the arithmetic theory of Kleinian groups
(Maclachlan--Reid, *The Arithmetic of Hyperbolic 3-Manifolds*, Chapters 2--3):

1. **Characteristic-free $\mathrm{SL}(2, R)$ trace and Fricke identities**: over any commutative
   ring $R$, we establish the quadratic Cayley--Hamilton identity for $\mathrm{SL}(2, R)$, trace
   invariance under inversion, the fundamental trace identity
   $\mathrm{tr}(XY) + \mathrm{tr}(XY^{-1}) = \mathrm{tr}(X)\mathrm{tr}(Y)$, the squared-product
   commutator identity $\mathrm{tr}(X^2 Y^2) = \mathrm{tr}(XY)^2 - \mathrm{tr}[X, Y]$, the Fricke
   commutator polynomial
   $\mathrm{tr}[X, Y] = \mathrm{tr}(X)^2 + \mathrm{tr}(Y)^2 + \mathrm{tr}(XY)^2 -
   \mathrm{tr}(X)\mathrm{tr}(Y)\mathrm{tr}(XY) - 2$, and $\det(X - I) = 2 - \mathrm{tr}(X)$.
2. **Faithful $2 \times 2$ adjugate representations of quaternion algebras**: given any extension
   $L/k$ containing a square root $\alpha$ of $a \in k$, we construct the canonical $k$-algebra
   homomorphism $\rho \colon (a, b)_k \to M_2(L)$ intertwining quaternion conjugation with the
   matrix adjugate ($\rho(\bar{x}) = \mathrm{adj}(\rho(x))$), matching reduced trace with matrix
   trace and reduced norm with matrix determinant, and proving injectivity whenever $a, b \ne 0$
   and $2 \ne 0$ in a field $k$. Over every number field $k$, we construct a quadratic extension
   $L/k$ containing a square root of $a$, yielding a faithful adjugate-intertwining representation
   of $(a, b)_k$ into $M_2(L)$.
3. **Real quaternion ramification criterion**: for nonzero $a, b \in \mathbb{R}$, we prove that
   $(a, b)_{\mathbb{R}} \cong_{\mathbb{R}} \mathbb{H}$ if and only if $a < 0$ and $b < 0$.

## Main declarations

* `Matrix.SpecialLinearGroup.cayley_hamilton`, `Matrix.SpecialLinearGroup.trace_inv`,
  `Matrix.SpecialLinearGroup.trace_mul_add_trace_mul_inv`,
  `Matrix.SpecialLinearGroup.trace_sq_mul_sq`, `Matrix.SpecialLinearGroup.trace_commutator_eq`,
  `Matrix.SpecialLinearGroup.det_sub_one_eq_two_sub_trace`: characteristic-free $\mathrm{SL}(2, R)$
  trace and Fricke identities.
* `QuaternionAlgebra.matrixRepOfSq`, `QuaternionAlgebra.matrixRepOfSq_star`,
  `QuaternionAlgebra.trace_matrixRepOfSq`, `QuaternionAlgebra.det_matrixRepOfSq`,
  `QuaternionAlgebra.matrixRepOfSq_injective`: canonical $2 \times 2$ adjugate representation of
  `ℍ[k,a,b]` over any extension containing a square root of `a`.
* `NumberField.exists_nonsquare`, `NumberField.exists_quadratic_extension_sqrt`,
  `QuaternionAlgebra.exists_faithful_matrixRep_adjugate`: existence of a quadratic extension $L/k$
  admitting a faithful adjugate-intertwining $2 \times 2$ representation of any quaternion algebra
  over a number field $k$.
* `QuaternionAlgebra.real_nonempty_algEquiv_hamilton_iff`: real Hilbert-symbol ramification
  criterion `Nonempty (ℍ[ℝ,a,b] ≃ₐ[ℝ] ℍ[ℝ]) ↔ a < 0 ∧ b < 0`.
* `QuaternionAlgebra.matrixRepOfSq_hamilton_rat_spec`: explicit faithful adjugate witness
  embedding `ℍ[ℚ,-1,-1]` into $M_2(\mathbb{C})$.
-/

public section

open scoped Matrix Quaternion commutatorElement
open NumberField

/-- Entrywise constructor for $2 \times 2$ matrices avoiding nested matrix literal syntax. -/
private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp]
private theorem mat2_zero_zero {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl

@[simp]
private theorem mat2_zero_one {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl

@[simp]
private theorem mat2_one_zero {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl

@[simp]
private theorem mat2_one_one {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

/-! ### 1. Characteristic-free $\mathrm{SL}(2, R)$ trace and Fricke identities -/

namespace Matrix.SpecialLinearGroup

section CommRing

variable {R : Type*} [CommRing R]

/-- Quadratic Cayley--Hamilton identity for $2 \times 2$ matrices of determinant $1$:
$X^2 - \mathrm{tr}(X) X + I = 0$. -/
theorem cayley_hamilton (X : SpecialLinearGroup (Fin 2) R) :
    (X : Matrix (Fin 2) (Fin 2) R) ^ 2 -
      Matrix.trace (X : Matrix (Fin 2) (Fin 2) R) • (X : Matrix (Fin 2) (Fin 2) R) + 1 = 0 := by
  have hdet := X.prop
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.trace_fin_two, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    first | linear_combination -hdet | ring

/-- In $\mathrm{SL}(2, R)$, the inverse matrix has the same trace as the original matrix. -/
@[grind =]
theorem trace_inv (X : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (↑X⁻¹ : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (X : Matrix (Fin 2) (Fin 2) R) := by
  simp only [coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  ring

/-- Fundamental trace identity in $\mathrm{SL}(2, R)$:
$\mathrm{tr}(XY) + \mathrm{tr}(XY^{-1}) = \mathrm{tr}(X)\,\mathrm{tr}(Y)$. -/
theorem trace_mul_add_trace_mul_inv (X Y : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (↑(X * Y) : Matrix (Fin 2) (Fin 2) R) +
      Matrix.trace (↑(X * Y⁻¹) : Matrix (Fin 2) (Fin 2) R) =
    Matrix.trace (X : Matrix (Fin 2) (Fin 2) R) *
      Matrix.trace (Y : Matrix (Fin 2) (Fin 2) R) := by
  simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  ring

/-- Squared-product commutator trace identity in $\mathrm{SL}(2, R)$:
$\mathrm{tr}(X^2 Y^2) = \mathrm{tr}(XY)^2 - \mathrm{tr}[X, Y]$. -/
theorem trace_sq_mul_sq (X Y : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (↑(X ^ 2 * Y ^ 2) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (↑(X * Y) : Matrix (Fin 2) (Fin 2) R) ^ 2 -
        Matrix.trace (↑⁅X, Y⁆ : Matrix (Fin 2) (Fin 2) R) := by
  rw [commutatorElement_def, sq, sq]
  simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  ring

/-- Fricke commutator trace identity in $\mathrm{SL}(2, R)$:
$\mathrm{tr}[X, Y] = \mathrm{tr}(X)^2 + \mathrm{tr}(Y)^2 + \mathrm{tr}(XY)^2 -
\mathrm{tr}(X)\mathrm{tr}(Y)\mathrm{tr}(XY) - 2$. -/
theorem trace_commutator_eq (X Y : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (↑⁅X, Y⁆ : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (X : Matrix (Fin 2) (Fin 2) R) ^ 2 +
        Matrix.trace (Y : Matrix (Fin 2) (Fin 2) R) ^ 2 +
        Matrix.trace (↑(X * Y) : Matrix (Fin 2) (Fin 2) R) ^ 2 -
        Matrix.trace (X : Matrix (Fin 2) (Fin 2) R) *
          Matrix.trace (Y : Matrix (Fin 2) (Fin 2) R) *
          Matrix.trace (↑(X * Y) : Matrix (Fin 2) (Fin 2) R) - 2 := by
  have hX := X.prop
  have hY := Y.prop
  rw [Matrix.det_fin_two] at hX hY
  rw [commutatorElement_def]
  simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  linear_combination
    (((Y : Matrix (Fin 2) (Fin 2) R) 0 0 + (Y : Matrix (Fin 2) (Fin 2) R) 1 1) ^ 2 - 2) * hX +
    (((X : Matrix (Fin 2) (Fin 2) R) 0 0 + (X : Matrix (Fin 2) (Fin 2) R) 1 1) ^ 2 -
      2 * ((X : Matrix (Fin 2) (Fin 2) R) 0 0 * (X : Matrix (Fin 2) (Fin 2) R) 1 1 -
        (X : Matrix (Fin 2) (Fin 2) R) 0 1 * (X : Matrix (Fin 2) (Fin 2) R) 1 0)) * hY

/-- Determinant of $X - I$ in $\mathrm{SL}(2, R)$: $\det(X - I) = 2 - \mathrm{tr}(X)$. -/
theorem det_sub_one_eq_two_sub_trace (X : SpecialLinearGroup (Fin 2) R) :
    Matrix.det ((X : Matrix (Fin 2) (Fin 2) R) - 1) =
      2 - Matrix.trace (X : Matrix (Fin 2) (Fin 2) R) := by
  have hdet := X.prop
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, sub_zero]
  linear_combination hdet

end CommRing

end Matrix.SpecialLinearGroup

/-! ### 2. Faithful $2 \times 2$ adjugate representations of quaternion algebras -/

namespace QuaternionAlgebra

section Representation

variable {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]

/-- Standard quaternion basis in $M_2(L)$ associated to a square root $\alpha \in L$ of
$a \in k$. -/
private def matrixBasisOfSq (a b : k) (α : L) (hα : α * α = algebraMap k L a) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) L) a 0 b where
  i := mat2 α 0 0 (-α)
  j := mat2 0 1 (algebraMap k L b) 0
  k := mat2 0 α (-(algebraMap k L b * α)) 0
  i_mul_i := by
    rw [zero_smul, add_zero]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, mat2_zero_zero, mat2_zero_one, mat2_one_zero,
        mat2_one_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, mul_neg, neg_mul,
        neg_neg, neg_zero, zero_add, add_zero, hα, Algebra.smul_def, mul_one]
  j_mul_j := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, mat2_zero_zero, mat2_zero_one, mat2_one_zero,
        mat2_one_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, one_mul, mul_one,
        add_zero, zero_add, Algebra.smul_def]
  i_mul_j := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, mul_zero, zero_mul, mul_one,
        add_zero, zero_add, neg_mul, mul_comm]
  j_mul_i := by
    rw [zero_smul, zero_sub]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, mul_zero,
        zero_mul, one_mul, mul_neg, neg_neg, add_zero, zero_add, neg_zero]

/-- Canonical $k$-algebra representation `ℍ[k,a,b] →ₐ[k] Matrix (Fin 2) (Fin 2) L` induced by
a square root `α : L` of `algebraMap k L a`, sending `x = x₀ + x₁ i + x₂ j + x₃ k` to
`[[x₀ + x₁ α, x₂ + x₃ α], [b (x₂ - x₃ α), x₀ - x₁ α]]`. -/
def matrixRepOfSq (a b : k) (α : L) (hα : α * α = algebraMap k L a) :
    ℍ[k,a,b] →ₐ[k] Matrix (Fin 2) (Fin 2) L :=
  (matrixBasisOfSq a b α hα).liftHom

/-- The `(0, 0)` entry of `QuaternionAlgebra.matrixRepOfSq`. -/
@[simp, grind =]
theorem matrixRepOfSq_apply_zero_zero (a b : k) (α : L) (hα : α * α = algebraMap k L a)
    (x : ℍ[k,a,b]) :
    matrixRepOfSq a b α hα x 0 0 = algebraMap k L x.re + algebraMap k L x.imI * α := by
  rw [matrixRepOfSq, QuaternionAlgebra.Basis.liftHom_apply]
  dsimp only [QuaternionAlgebra.Basis.lift, matrixBasisOfSq]
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, mat2_zero_zero, Fin.isValue,
    ↓reduceIte, smul_zero, add_zero]
  simp only [Algebra.smul_def, mul_one]

/-- The `(0, 1)` entry of `QuaternionAlgebra.matrixRepOfSq`. -/
@[simp, grind =]
theorem matrixRepOfSq_apply_zero_one (a b : k) (α : L) (hα : α * α = algebraMap k L a)
    (x : ℍ[k,a,b]) :
    matrixRepOfSq a b α hα x 0 1 = algebraMap k L x.imJ + algebraMap k L x.imK * α := by
  rw [matrixRepOfSq, QuaternionAlgebra.Basis.liftHom_apply]
  dsimp only [QuaternionAlgebra.Basis.lift, matrixBasisOfSq]
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, mat2_zero_one, Fin.isValue,
    zero_ne_one, ↓reduceIte, smul_zero, add_zero, zero_add]
  simp only [Algebra.smul_def, mul_one]

/-- The `(1, 0)` entry of `QuaternionAlgebra.matrixRepOfSq`. -/
@[simp, grind =]
theorem matrixRepOfSq_apply_one_zero (a b : k) (α : L) (hα : α * α = algebraMap k L a)
    (x : ℍ[k,a,b]) :
    matrixRepOfSq a b α hα x 1 0 =
      algebraMap k L b * (algebraMap k L x.imJ - algebraMap k L x.imK * α) := by
  rw [matrixRepOfSq, QuaternionAlgebra.Basis.liftHom_apply]
  dsimp only [QuaternionAlgebra.Basis.lift, matrixBasisOfSq]
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, mat2_one_zero, Fin.isValue,
    one_ne_zero, ↓reduceIte, smul_zero, add_zero, zero_add]
  simp only [Algebra.smul_def]
  ring

/-- The `(1, 1)` entry of `QuaternionAlgebra.matrixRepOfSq`. -/
@[simp, grind =]
theorem matrixRepOfSq_apply_one_one (a b : k) (α : L) (hα : α * α = algebraMap k L a)
    (x : ℍ[k,a,b]) :
    matrixRepOfSq a b α hα x 1 1 = algebraMap k L x.re - algebraMap k L x.imI * α := by
  rw [matrixRepOfSq, QuaternionAlgebra.Basis.liftHom_apply]
  dsimp only [QuaternionAlgebra.Basis.lift, matrixBasisOfSq]
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, mat2_one_one, Fin.isValue,
    ↓reduceIte, smul_zero, add_zero]
  simp only [Algebra.smul_def, mul_one, mul_neg, sub_eq_add_neg]

/-- `QuaternionAlgebra.matrixRepOfSq` intertwines quaternion conjugation with the $2 \times 2$
matrix adjugate: $\rho(\bar{x}) = \mathrm{adj}(\rho(x))$. -/
@[simp, grind =]
theorem matrixRepOfSq_star (a b : k) (α : L) (hα : α * α = algebraMap k L a) (x : ℍ[k,a,b]) :
    matrixRepOfSq a b α hα (star x) = (matrixRepOfSq a b α hα x).adjugate := by
  rw [Matrix.adjugate_fin_two]
  ext r s
  fin_cases r <;> fin_cases s <;> simp <;> ring

/-- The matrix trace of `QuaternionAlgebra.matrixRepOfSq` equals twice the scalar part
$2 x_{\mathrm{re}} = \mathrm{trd}(x)$. -/
@[simp, grind =]
theorem trace_matrixRepOfSq (a b : k) (α : L) (hα : α * α = algebraMap k L a) (x : ℍ[k,a,b]) :
    Matrix.trace (matrixRepOfSq a b α hα x) = algebraMap k L (2 * x.re) := by
  simp only [Matrix.trace_fin_two, matrixRepOfSq_apply_zero_zero, matrixRepOfSq_apply_one_one,
    map_mul, map_ofNat]
  ring

/-- The matrix determinant of `QuaternionAlgebra.matrixRepOfSq` agrees with the quaternion norm
form `QuaternionAlgebra.normForm`. -/
@[simp, grind =]
theorem det_matrixRepOfSq (a b : k) (α : L) (hα : α * α = algebraMap k L a) (x : ℍ[k,a,b]) :
    Matrix.det (matrixRepOfSq a b α hα x) = algebraMap k L (normForm a 0 b x) := by
  simp only [Matrix.det_fin_two, matrixRepOfSq_apply_zero_zero, matrixRepOfSq_apply_one_one,
    matrixRepOfSq_apply_zero_one, matrixRepOfSq_apply_one_zero, normForm_apply_coordinates,
    zero_mul, add_zero, sub_zero, map_sub, map_add, map_mul, map_pow]
  linear_combination
    (-(algebraMap k L x.imI ^ 2) + algebraMap k L b * algebraMap k L x.imK ^ 2) * hα

end Representation

section Faithful

/-- Over a field $k$ of characteristic $\ne 2$ with $a, b \ne 0$, the matrix representation
`QuaternionAlgebra.matrixRepOfSq` into $M_2(L)$ is injective for any field extension $L/k$
containing a square root $\alpha$ of $a$. -/
theorem matrixRepOfSq_injective {k L : Type*} [Field k] [Field L] [Algebra k L] [NeZero (2 : k)]
    {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) {α : L} (hα : α * α = algebraMap k L a) :
    Function.Injective (matrixRepOfSq a b α hα) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h00 : algebraMap k L x.re + algebraMap k L x.imI * α = 0 := by
    simpa using congr_fun (congr_fun hx 0) 0
  have h01 : algebraMap k L x.imJ + algebraMap k L x.imK * α = 0 := by
    simpa using congr_fun (congr_fun hx 0) 1
  have h10 : algebraMap k L b * (algebraMap k L x.imJ - algebraMap k L x.imK * α) = 0 := by
    simpa using congr_fun (congr_fun hx 1) 0
  have h11 : algebraMap k L x.re - algebraMap k L x.imI * α = 0 := by
    simpa using congr_fun (congr_fun hx 1) 1
  have hα0 : α ≠ 0 := by
    intro h
    exact ha ((algebraMap k L).injective (by rw [← hα, h, mul_zero, map_zero]))
  have hb0 : algebraMap k L b ≠ 0 :=
    fun h ↦ hb ((algebraMap k L).injective (h.trans (map_zero _).symm))
  have h2 : (2 : L) ≠ 0 := by
    intro h
    exact (NeZero.ne (2 : k))
      ((algebraMap k L).injective
        ((map_ofNat (algebraMap k L) 2).trans (h.trans (map_zero _).symm)))
  have h10' : algebraMap k L x.imJ - algebraMap k L x.imK * α = 0 :=
    (mul_eq_zero.mp h10).resolve_left hb0
  have hre : algebraMap k L x.re = 0 := by
    have hsum : (2 : L) * algebraMap k L x.re = 0 := by linear_combination h00 + h11
    exact (mul_eq_zero.mp hsum).resolve_left h2
  have himI : algebraMap k L x.imI = 0 := by
    have hdiff : (2 * α) * algebraMap k L x.imI = 0 := by linear_combination h00 - h11
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2 hα0)
  have himJ : algebraMap k L x.imJ = 0 := by
    have hsum : (2 : L) * algebraMap k L x.imJ = 0 := by linear_combination h01 + h10'
    exact (mul_eq_zero.mp hsum).resolve_left h2
  have himK : algebraMap k L x.imK = 0 := by
    have hdiff : (2 * α) * algebraMap k L x.imK = 0 := by linear_combination h01 - h10'
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2 hα0)
  ext
  · exact (algebraMap k L).injective (hre.trans (map_zero _).symm)
  · exact (algebraMap k L).injective (himI.trans (map_zero _).symm)
  · exact (algebraMap k L).injective (himJ.trans (map_zero _).symm)
  · exact (algebraMap k L).injective (himK.trans (map_zero _).symm)

end Faithful

end QuaternionAlgebra

namespace NumberField

universe u

/-- Every number field $k$ contains a non-square element (any irreducible element of $\mathcal{O}_k$
cannot be a square in $k$ by integral closure of $\mathcal{O}_k$). -/
theorem exists_nonsquare (k : Type u) [Field k] [NumberField k] :
    ∃ d : k, ¬ IsSquare d := by
  have hnf : ¬ IsField (𝓞 k) := RingOfIntegers.not_isField k
  obtain ⟨x, hx0, hxu⟩ : ∃ x : 𝓞 k, x ≠ 0 ∧ ¬ IsUnit x := by
    by_contra h
    push Not at h
    exact hnf ⟨exists_pair_ne (𝓞 k), mul_comm, fun {a} ha ↦ (h a ha).exists_right_inv⟩
  obtain ⟨p, hp_irr, _⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
  refine ⟨algebraMap (𝓞 k) k p, ?_⟩
  rintro ⟨r, hr⟩
  have hr_int : IsIntegral (𝓞 k) r := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C p, Polynomial.monic_X_pow_sub_C p two_ne_zero, ?_⟩
    simp [sq, hr.symm]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  have hy : y * y = p := RingOfIntegers.coe_injective (by simpa [map_mul] using hr.symm)
  rcases hp_irr.isUnit_or_isUnit hy.symm with hyu | hyu <;>
    exact hp_irr.not_isUnit (hy ▸ hyu.mul hyu)

/-- For every number field $k$ and every $a \in k$, there exists a quadratic field extension $L/k$
containing a square root $\alpha$ of $a$. -/
theorem exists_quadratic_extension_sqrt (k : Type u) [Field k] [NumberField k] (a : k) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.finrank k L = 2 ∧ ∃ α : L, α * α = algebraMap k L a := by
  by_cases hsq : IsSquare a
  · obtain ⟨r₀, hr₀⟩ := hsq
    obtain ⟨d, hd⟩ := exists_nonsquare k
    have : Fact (¬ IsSquare d) := ⟨hd⟩
    refine ⟨QuadraticAlgebra k d 0, inferInstance, inferInstance,
      QuadraticAlgebra.finrank_eq_two d 0, algebraMap k _ r₀, ?_⟩
    rw [← map_mul, hr₀]
  · have : Fact (¬ IsSquare a) := ⟨hsq⟩
    refine ⟨QuadraticAlgebra k a 0, inferInstance, inferInstance,
      QuadraticAlgebra.finrank_eq_two a 0, ⟨0, 1⟩, ?_⟩
    ext <;> simp

end NumberField

namespace QuaternionAlgebra

universe u

/-- **Faithful adjugate representation of a quaternion algebra over a number field**: for any
number field $k$ and nonzero $a, b \in k$, there exists a quadratic field extension $L/k$ and an
injective $k$-algebra homomorphism $\rho \colon (a, b)_k \to M_2(L)$ satisfying
$\rho(\bar{x}) = \mathrm{adj}(\rho(x))$, $\mathrm{tr}(\rho(x)) = \mathrm{trd}(x)$, and
$\det(\rho(x)) = \mathrm{nrd}(x)$ for all $x \in (a, b)_k$. -/
theorem exists_faithful_matrixRep_adjugate
    (k : Type u) [Field k] [NumberField k] (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.finrank k L = 2 ∧
      ∃ ρ : ℍ[k,a,b] →ₐ[k] Matrix (Fin 2) (Fin 2) L,
        Function.Injective ρ ∧
        (∀ x : ℍ[k,a,b], ρ (star x) = (ρ x).adjugate) ∧
        (∀ x : ℍ[k,a,b], Matrix.trace (ρ x) = algebraMap k L (2 * x.re)) ∧
        (∀ x : ℍ[k,a,b], Matrix.det (ρ x) = algebraMap k L (normForm a 0 b x)) := by
  obtain ⟨L, _, _, hfinrank, α, hα⟩ := NumberField.exists_quadratic_extension_sqrt k a
  exact ⟨L, inferInstance, inferInstance, hfinrank, matrixRepOfSq a b α hα,
    matrixRepOfSq_injective ha hb hα, matrixRepOfSq_star a b α hα,
    trace_matrixRepOfSq a b α hα, det_matrixRepOfSq a b α hα⟩

/-- **Real quaternion ramification criterion**: for nonzero $a, b \in \mathbb{R}$, the quaternion
algebra $(a, b)_{\mathbb{R}}$ is $\mathbb{R}$-isomorphic to Hamilton's quaternions $\mathbb{H}$
if and only if $a < 0$ and $b < 0$. -/
theorem real_nonempty_algEquiv_hamilton_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (ℍ[ℝ,a,b] ≃ₐ[ℝ] ℍ[ℝ]) ↔ a < 0 ∧ b < 0 := by
  constructor
  · rintro ⟨φ⟩
    constructor
    · by_contra ha_not_neg
      have ha_pos : 0 < a := lt_of_le_of_ne (not_lt.mp ha_not_neg) ha.symm
      set s := Real.sqrt a
      have hs_sq : s * s = a := Real.mul_self_sqrt ha_pos.le
      let x : ℍ[ℝ,a,b] := ⟨-s, 1, 0, 0⟩
      let y : ℍ[ℝ,a,b] := ⟨s, 1, 0, 0⟩
      have hxy : x * y = 0 := by ext <;> simp [x, y, hs_sq]
      have hx : x ≠ 0 := by intro h; simpa [x] using congr_arg QuaternionAlgebra.imI h
      have hy : y ≠ 0 := by intro h; simpa [y] using congr_arg QuaternionAlgebra.imI h
      have hφxy : φ x * φ y = 0 := by rw [← map_mul, hxy, map_zero]
      rcases mul_eq_zero.mp hφxy with h0 | h0
      · exact hx (φ.injective (h0.trans (map_zero φ).symm))
      · exact hy (φ.injective (h0.trans (map_zero φ).symm))
    · by_contra hb_not_neg
      have hb_pos : 0 < b := lt_of_le_of_ne (not_lt.mp hb_not_neg) hb.symm
      set t := Real.sqrt b
      have ht_sq : t * t = b := Real.mul_self_sqrt hb_pos.le
      let x : ℍ[ℝ,a,b] := ⟨-t, 0, 1, 0⟩
      let y : ℍ[ℝ,a,b] := ⟨t, 0, 1, 0⟩
      have hxy : x * y = 0 := by ext <;> simp [x, y, ht_sq]
      have hx : x ≠ 0 := by intro h; simpa [x] using congr_arg QuaternionAlgebra.imJ h
      have hy : y ≠ 0 := by intro h; simpa [y] using congr_arg QuaternionAlgebra.imJ h
      have hφxy : φ x * φ y = 0 := by rw [← map_mul, hxy, map_zero]
      rcases mul_eq_zero.mp hφxy with h0 | h0
      · exact hx (φ.injective (h0.trans (map_zero φ).symm))
      · exact hy (φ.injective (h0.trans (map_zero φ).symm))
  · rintro ⟨ha_neg, hb_neg⟩
    let u : ℝˣ := Units.mk0 (Real.sqrt (-a)) (Real.sqrt_pos.mpr (neg_pos.mpr ha_neg)).ne'
    let v : ℝˣ := Units.mk0 (Real.sqrt (-b)) (Real.sqrt_pos.mpr (neg_pos.mpr hb_neg)).ne'
    have ha_eq : a = (u : ℝ) ^ 2 * (-1) := by
      simp [u, sq, Real.mul_self_sqrt (neg_pos.mpr ha_neg).le]
    have hb_eq : b = (v : ℝ) ^ 2 * (-1) := by
      simp [v, sq, Real.mul_self_sqrt (neg_pos.mpr hb_neg).le]
    rw [ha_eq, hb_eq]
    exact ⟨(TauCeti.QuaternionAlgebra.rescaleIEquiv (-1) ((v : ℝ) ^ 2 * (-1)) u).trans
      (TauCeti.QuaternionAlgebra.rescaleJEquiv (-1) 0 (-1) v)⟩

/-- Explicit faithful adjugate witness over $\mathbb{Q}$: `matrixRepOfSq` embeds Hamilton's
rational quaternion algebra `ℍ[ℚ,-1,-1]` faithfully into $M_2(\mathbb{C})$ via $\alpha = i$. -/
theorem matrixRepOfSq_hamilton_rat_spec :
    let hI : Complex.I * Complex.I = algebraMap ℚ ℂ (-1) := by simp
    Function.Injective (matrixRepOfSq (-1 : ℚ) (-1 : ℚ) Complex.I hI) ∧
      ∀ x : ℍ[ℚ,-1,-1],
        matrixRepOfSq (-1 : ℚ) (-1 : ℚ) Complex.I hI (star x) =
          (matrixRepOfSq (-1 : ℚ) (-1 : ℚ) Complex.I hI x).adjugate :=
  ⟨matrixRepOfSq_injective (by norm_num) (by norm_num) (by simp),
    matrixRepOfSq_star (-1 : ℚ) (-1 : ℚ) Complex.I (by simp)⟩

end QuaternionAlgebra
