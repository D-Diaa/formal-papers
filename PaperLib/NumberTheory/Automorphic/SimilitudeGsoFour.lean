module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quaternion Similitude Orthogonal Groups and the Siegel Theta Lift Dual Pair

Formalizes quaternion reduced norms and pairings, proper similitudes in $\mathrm{GSO}(B)$,
the Siegel dual-pair fiber $\mathcal{R}$, Roberts central-character coupling, and Satake lifts.
-/

@[expose] public section

open Polynomial
open scoped Quaternion

namespace NumberTheory.Automorphic.SimilitudeGsoFour

variable {R : Type*} [CommRing R]

/-! ### 1. Quaternion reduced trace, conjugation, norm, and symmetric bilinear pairing -/

/-- Bundled `R`-linear reduced trace $\mathrm{trd}(x) = 2\,\mathrm{re}(x)$ on `ℍ[R,c₁,c₂]`. -/
def quatTrace (c₁ c₂ : R) : ℍ[R,c₁,c₂] →ₗ[R] R where
  toFun x := 2 * x.re
  map_add' x y := by
    simp only [QuaternionAlgebra.re_add]
    ring
  map_smul' r x := by
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Coordinate formula for the quaternion reduced trace `quatTrace`. -/
@[scoped simp]
theorem quatTrace_apply (c₁ c₂ : R) (x : ℍ[R,c₁,c₂]) : quatTrace c₁ c₂ x = 2 * x.re := rfl

/-- Scalar evaluation, conjugation invariance, and trace-conjugate sum for `quatTrace`. -/
theorem quatTrace_coe_and_star (c₁ c₂ r : R) (x : ℍ[R,c₁,c₂]) :
    quatTrace c₁ c₂ (r : ℍ[R,c₁,c₂]) = 2 * r ∧ quatTrace c₁ c₂ (star x) = quatTrace c₁ c₂ x ∧
      x + star x = (quatTrace c₁ c₂ x : ℍ[R,c₁,c₂]) := by
  refine ⟨by simp only [quatTrace_apply, QuaternionAlgebra.re_coe],
    by simp only [quatTrace_apply, QuaternionAlgebra.re_star, zero_mul, add_zero], ?_⟩
  ext
  · simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_star, zero_mul, add_zero,
      quatTrace_apply, QuaternionAlgebra.re_coe]
    ring
  · simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_star, add_neg_cancel,
      QuaternionAlgebra.imI_coe]
  · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_star, add_neg_cancel,
      QuaternionAlgebra.imJ_coe]
  · simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_star, add_neg_cancel,
      QuaternionAlgebra.imK_coe]

/-- Product symmetry and cyclic invariance of `quatTrace`. -/
theorem quatTrace_mul_comm (c₁ c₂ : R) (x y z : ℍ[R,c₁,c₂]) :
    quatTrace c₁ c₂ (x * y) = quatTrace c₁ c₂ (y * x) ∧
      quatTrace c₁ c₂ (x * y * z) = quatTrace c₁ c₂ (z * x * y) := by
  have hcomm : ∀ a b : ℍ[R,c₁,c₂], quatTrace c₁ c₂ (a * b) = quatTrace c₁ c₂ (b * a) :=
    fun a b ↦ by
      simp only [quatTrace_apply, QuaternionAlgebra.re_mul, zero_mul, add_zero]
      ring
  exact ⟨hcomm x y, by rw [mul_assoc z x y, hcomm (x * y) z]⟩

/-- Quaternion conjugation $x \mapsto \overline{x}$ bundled as an $R$-linear equivalence. -/
def quatConjLin (c₁ c₂ : R) : ℍ[R,c₁,c₂] ≃ₗ[R] ℍ[R,c₁,c₂] where
  toFun := star
  map_add' := star_add
  map_smul' r x := by
    rw [RingHom.id_apply]
    exact QuaternionAlgebra.star_smul' r x
  invFun := star
  left_inv := star_star
  right_inv := star_star

private theorem basis_coords (c₁ c₂ : R) (i : Fin 4) :
    QuaternionAlgebra.basisOneIJK c₁ 0 c₂ i =
      ⟨![1, 0, 0, 0] i, ![0, 1, 0, 0] i, ![0, 0, 1, 0] i, ![0, 0, 0, 1] i⟩ := by
  apply (QuaternionAlgebra.basisOneIJK c₁ 0 c₂).repr.injective
  ext j
  rw [(QuaternionAlgebra.basisOneIJK c₁ 0 c₂).repr_self_apply,
    QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases i
  all_goals fin_cases j
  all_goals simp

/-- Involution, anti-multiplicativity, and determinant $-1$ of `quatConjLin`. -/
theorem det_quatConjLin (c₁ c₂ : R) (x y : ℍ[R,c₁,c₂]) :
    (quatConjLin c₁ c₂).symm = quatConjLin c₁ c₂ ∧
      quatConjLin c₁ c₂ (x * y) = quatConjLin c₁ c₂ y * quatConjLin c₁ c₂ x ∧
      LinearMap.det (quatConjLin c₁ c₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) = -1 := by
  refine ⟨rfl, star_mul x y, ?_⟩
  rw [← LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK c₁ 0 c₂),
    show LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK c₁ 0 c₂)
        (QuaternionAlgebra.basisOneIJK c₁ 0 c₂) (quatConjLin c₁ c₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) =
      Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] by
      ext i j
      rw [LinearMap.toMatrix_apply, QuaternionAlgebra.coe_basisOneIJK_repr, basis_coords c₁ c₂ j]
      fin_cases i
      all_goals fin_cases j
      all_goals simp [quatConjLin]]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Multiplicative reduced norm $x_{\mathrm{re}}^2 - c_1 x_i^2 - c_2 x_j^2 + c_1 c_2 x_k^2$. -/
def quatNorm (c₁ c₂ : R) : ℍ[R,c₁,c₂] →*₀ R where
  toFun x := x.re ^ 2 - c₁ * x.imI ^ 2 - c₂ * x.imJ ^ 2 + c₁ * c₂ * x.imK ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, zero_mul, add_zero]
    ring

/-- Coordinate expression of `quatNorm`. -/
@[scoped simp]
theorem quatNorm_apply (c₁ c₂ : R) (x : ℍ[R,c₁,c₂]) :
    quatNorm c₁ c₂ x = x.re ^ 2 - c₁ * x.imI ^ 2 - c₂ * x.imJ ^ 2 + c₁ * c₂ * x.imK ^ 2 := rfl

/-- Multiplicativity, conjugation invariance, and scalar/quadratic scaling of `quatNorm`. -/
theorem quatNorm_mul_and_star (c₁ c₂ r : R) (x y : ℍ[R,c₁,c₂]) :
    quatNorm c₁ c₂ (x * y) = quatNorm c₁ c₂ x * quatNorm c₁ c₂ y ∧
      quatNorm c₁ c₂ (star x) = quatNorm c₁ c₂ x ∧ quatNorm c₁ c₂ (r : ℍ[R,c₁,c₂]) = r ^ 2 ∧
      quatNorm c₁ c₂ (r • x) = r ^ 2 * quatNorm c₁ c₂ x := by
  refine ⟨map_mul (quatNorm c₁ c₂) x y, ?_, ?_, ?_⟩
  · simp only [quatNorm_apply, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero]
    ring
  · simp only [quatNorm_apply, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe,
      QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe]
    ring
  · simp only [quatNorm_apply, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
    ring

/-- Product of a quaternion with its conjugate equals its reduced norm coerced to `ℍ[R,c₁,c₂]`. -/
theorem mul_star_and_star_mul_quatNorm (c₁ c₂ : R) (x : ℍ[R,c₁,c₂]) :
    x * star x = (quatNorm c₁ c₂ x : ℍ[R,c₁,c₂]) ∧
      star x * x = (quatNorm c₁ c₂ x : ℍ[R,c₁,c₂]) := by
  have h1 : x * star x = (quatNorm c₁ c₂ x : ℍ[R,c₁,c₂]) := by
    rw [QuaternionAlgebra.mul_star_eq_coe]
    apply congrArg QuaternionAlgebra.coe
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero, quatNorm_apply]
    ring
  exact ⟨h1, by rw [star_comm_self', h1]⟩

/-- Unit group homomorphism `quatNormUnit : Bˣ →* Rˣ` induced by `quatNorm`. -/
def quatNormUnit (c₁ c₂ : R) : ℍ[R,c₁,c₂]ˣ →* Rˣ := Units.map (quatNorm c₁ c₂).toMonoidHom

/-- Explicit quaternion unit constructed from `x` when `quatNorm c₁ c₂ x = u`. -/
def unitOfNorm {c₁ c₂ : R} (x : ℍ[R,c₁,c₂]) (u : Rˣ) (hu : quatNorm c₁ c₂ x = (u : R)) :
    ℍ[R,c₁,c₂]ˣ where
  val := x
  inv := ((u⁻¹ : Rˣ) : R) • star x
  val_inv := by
    rw [Algebra.mul_smul_comm, (mul_star_and_star_mul_quatNorm c₁ c₂ x).1, hu,
      QuaternionAlgebra.smul_coe, Units.inv_mul, QuaternionAlgebra.coe_one]
  inv_val := by
    rw [Algebra.smul_mul_assoc, (mul_star_and_star_mul_quatNorm c₁ c₂ x).2, hu,
      QuaternionAlgebra.smul_coe, Units.inv_mul, QuaternionAlgebra.coe_one]

/-- Invertibility criterion `IsUnit x ↔ IsUnit (quatNorm c₁ c₂ x)` and `unitOfNorm` value. -/
theorem isUnit_iff_isUnit_quatNorm {c₁ c₂ : R} (x : ℍ[R,c₁,c₂]) :
    (∀ (u : Rˣ) (hu : quatNorm c₁ c₂ x = (u : R)), (unitOfNorm x u hu).val = x) ∧
      (IsUnit x ↔ IsUnit (quatNorm c₁ c₂ x)) :=
  ⟨fun _ _ ↦ rfl, ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨quatNormUnit c₁ c₂ u, rfl⟩,
    fun ⟨u, hu⟩ ↦ ⟨unitOfNorm x u hu.symm, rfl⟩⟩⟩

/-- Symmetric $R$-bilinear pairing $\langle x, y\rangle_B = \mathrm{trd}(x\overline{y})$. -/
def quatPair (c₁ c₂ : R) : LinearMap.BilinForm R ℍ[R,c₁,c₂] :=
  LinearMap.mk₂ R (fun x y ↦ quatTrace c₁ c₂ (x * star y))
    (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
    (fun r x y ↦ by rw [Algebra.smul_mul_assoc, map_smul])
    (fun x y₁ y₂ ↦ by rw [star_add, mul_add, map_add])
    (fun r x y ↦ by rw [QuaternionAlgebra.star_smul', Algebra.mul_smul_comm, map_smul])

/-- Coordinate expansion, symmetry, and polarization $\langle x,x\rangle_B = 2\,\mathrm{nrd}(x)$. -/
theorem quatPair_coords_symm_polar (c₁ c₂ : R) (x y : ℍ[R,c₁,c₂]) :
    quatPair c₁ c₂ x y =
        2 * (x.re * y.re - c₁ * x.imI * y.imI - c₂ * x.imJ * y.imJ + c₁ * c₂ * x.imK * y.imK) ∧
      quatPair c₁ c₂ x y = quatPair c₁ c₂ y x ∧ quatPair c₁ c₂ x x = 2 * quatNorm c₁ c₂ x ∧
      quatNorm c₁ c₂ (x + y) = quatNorm c₁ c₂ x + quatNorm c₁ c₂ y + quatPair c₁ c₂ x y := by
  have hcoord : ∀ a b : ℍ[R,c₁,c₂], quatPair c₁ c₂ a b =
      2 * (a.re * b.re - c₁ * a.imI * b.imI - c₂ * a.imJ * b.imJ + c₁ * c₂ * a.imK * b.imK) :=
    fun a b ↦ by
      simp only [quatPair, LinearMap.mk₂_apply, quatTrace_apply, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
        QuaternionAlgebra.imK_star, zero_mul, add_zero]
      ring
  refine ⟨hcoord x y, ?_, ?_, ?_⟩
  · rw [hcoord x y, hcoord y x]
    ring
  · change quatTrace c₁ c₂ (x * star x) = 2 * quatNorm c₁ c₂ x
    rw [(mul_star_and_star_mul_quatNorm c₁ c₂ x).1, (quatTrace_coe_and_star c₁ c₂ _ 0).1]
  · simp only [quatNorm_apply, hcoord x y, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]
    ring

/-- Recovery of `quatNorm` from `quatPair` when `IsUnit (2 : R)`. -/
theorem quatNorm_eq_inv_two_quatPair {c₁ c₂ : R} (h2 : IsUnit (2 : R)) (x : ℍ[R,c₁,c₂]) :
    quatNorm c₁ c₂ x = ((h2.unit⁻¹ : Rˣ) : R) * quatPair c₁ c₂ x x := by
  rw [(quatPair_coords_symm_polar c₁ c₂ x 0).2.2.1, ← mul_assoc, h2.val_inv_mul, one_mul]

/-- Diagonal Gram matrix of `quatPair c₁ c₂` in the standard quaternion basis `(1, i, j, k)`. -/
noncomputable def quatGramMat (c₁ c₂ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r s ↦
    quatPair c₁ c₂ (QuaternionAlgebra.basisOneIJK c₁ 0 c₂ r)
      (QuaternionAlgebra.basisOneIJK c₁ 0 c₂ s)

/-- Diagonal form and discriminant $\det(\mathrm{Gram}) = 16\,c_1^2\,c_2^2$ of `quatGramMat`. -/
theorem det_quatGramMat (c₁ c₂ : R) :
    quatGramMat c₁ c₂ = Matrix.of ![![2, 0, 0, 0], ![0, -(2 * c₁), 0, 0],
        ![0, 0, -(2 * c₂), 0], ![0, 0, 0, 2 * c₁ * c₂]] ∧
      (quatGramMat c₁ c₂).det = 16 * c₁ ^ 2 * c₂ ^ 2 := by
  have hmat : quatGramMat c₁ c₂ = Matrix.of ![![2, 0, 0, 0], ![0, -(2 * c₁), 0, 0],
      ![0, 0, -(2 * c₂), 0], ![0, 0, 0, 2 * c₁ * c₂]] := by
    ext r s
    rw [quatGramMat, Matrix.of_apply, basis_coords c₁ c₂ r, basis_coords c₁ c₂ s,
      (quatPair_coords_symm_polar c₁ c₂ _ _).1]
    fin_cases r
    all_goals fin_cases s
    all_goals simp [mul_assoc]
  refine ⟨hmat, ?_⟩
  rw [hmat]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Nondegeneracy of `quatPair` under `IsUnit (2 : R)`, `IsUnit c₁`, and `IsUnit c₂`. -/
theorem quatPair_nondegenerate {c₁ c₂ : R} (h2 : IsUnit (2 : R)) (hc₁ : IsUnit c₁)
    (hc₂ : IsUnit c₂) (x : ℍ[R,c₁,c₂]) :
    IsUnit (quatGramMat c₁ c₂).det ∧ ((∀ y : ℍ[R,c₁,c₂], quatPair c₁ c₂ x y = 0) ↔ x = 0) := by
  refine ⟨?_, ⟨fun hx ↦ ?_, fun h0 y ↦ by rw [h0, map_zero, LinearMap.zero_apply]⟩⟩
  · rw [(det_quatGramMat c₁ c₂).2, show (16 : R) = (2 : R) ^ 4 by ring]
    exact ((h2.pow 4).mul (hc₁.pow 2)).mul (hc₂.pow 2)
  · have cu : ∀ {u a : R}, IsUnit u → u * a = 0 → a = 0 := fun {u a} hu h ↦ by
      calc a = ((hu.unit⁻¹ : Rˣ) : R) * (u * a) := by rw [← mul_assoc, hu.val_inv_mul, one_mul]
        _ = 0 := by rw [h, mul_zero]
    have h0 := (quatPair_coords_symm_polar c₁ c₂ x ⟨1, 0, 0, 0⟩).1.symm.trans (hx ⟨1, 0, 0, 0⟩)
    have h1 := (quatPair_coords_symm_polar c₁ c₂ x ⟨0, 1, 0, 0⟩).1.symm.trans (hx ⟨0, 1, 0, 0⟩)
    have h2' := (quatPair_coords_symm_polar c₁ c₂ x ⟨0, 0, 1, 0⟩).1.symm.trans (hx ⟨0, 0, 1, 0⟩)
    have h3 := (quatPair_coords_symm_polar c₁ c₂ x ⟨0, 0, 0, 1⟩).1.symm.trans (hx ⟨0, 0, 0, 1⟩)
    exact QuaternionAlgebra.ext (cu h2 (by linear_combination h0))
      (cu hc₁ (cu h2 (by linear_combination -h1))) (cu hc₂ (cu h2 (by linear_combination -h2')))
      (cu (hc₁.mul hc₂) (cu h2 (by linear_combination h3)))

/-- Over `[Field F] [CharZero F]`, $\mathrm{nrd}(x) = \langle x, x\rangle_B / 2$. -/
theorem quatNorm_eq_half_quatPair {F : Type*} [Field F] [CharZero F] (c₁ c₂ : F) (x : ℍ[F,c₁,c₂]) :
    quatNorm c₁ c₂ x = quatPair c₁ c₂ x x / 2 := by
  rw [(quatPair_coords_symm_polar c₁ c₂ x 0).2.2.1]
  exact (mul_div_cancel_left₀ (quatNorm c₁ c₂ x) (two_ne_zero : (2 : F) ≠ 0)).symm

/-! ### 2. Split matrix isomorphism and definite Hamilton / ramified division quaternions -/

/-- Characteristic-free $R$-algebra homomorphism from `ℍ[R,1,1]` to $M_2(R)$. -/
def splitQuatHom : ℍ[R,1,1] →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun q := Matrix.of ![![q.re + q.imI, q.imJ + q.imK], ![q.imJ - q.imK, q.re - q.imI]]
  map_one' := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_mul' x y := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  map_zero' := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_add' x y := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp
    all_goals ring
  commutes' r := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Algebra.algebraMap_eq_smul_one]

/-- Matrix determinant and trace under `splitQuatHom` equal `quatNorm 1 1` and `quatTrace 1 1`. -/
theorem splitQuatHom_det_and_trace (q : ℍ[R,1,1]) :
    (splitQuatHom q).det = quatNorm 1 1 q ∧ (splitQuatHom q).trace = quatTrace 1 1 q := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two, quatNorm_apply]
    simp only [splitQuatHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [Matrix.trace_fin_two, quatTrace_apply]
    simp only [splitQuatHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Explicit split $R$-algebra isomorphism `ℍ[R,1,1] ≃ₐ[R] M₂(R)` whenever `IsUnit (2 : R)`. -/
noncomputable def splitQuatEquiv (h2 : IsUnit (2 : R)) : ℍ[R,1,1] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  { splitQuatHom with
    invFun := fun M ↦
      let u := ((h2.unit⁻¹ : Rˣ) : R)
      ⟨u * (M 0 0 + M 1 1), u * (M 0 0 - M 1 1), u * (M 0 1 + M 1 0), u * (M 0 1 - M 1 0)⟩
    left_inv := fun q ↦ by
      have hu : ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := h2.val_inv_mul
      ext
      · change ((h2.unit⁻¹ : Rˣ) : R) * ((q.re + q.imI) + (q.re - q.imI)) = q.re
        linear_combination q.re * hu
      · change ((h2.unit⁻¹ : Rˣ) : R) * ((q.re + q.imI) - (q.re - q.imI)) = q.imI
        linear_combination q.imI * hu
      · change ((h2.unit⁻¹ : Rˣ) : R) * ((q.imJ + q.imK) + (q.imJ - q.imK)) = q.imJ
        linear_combination q.imJ * hu
      · change ((h2.unit⁻¹ : Rˣ) : R) * ((q.imJ + q.imK) - (q.imJ - q.imK)) = q.imK
        linear_combination q.imK * hu
    right_inv := fun M ↦ by
      have hu : ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := h2.val_inv_mul
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp only [splitQuatHom, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      · linear_combination M 0 0 * hu
      · linear_combination M 0 1 * hu
      · linear_combination M 1 0 * hu
      · linear_combination M 1 1 * hu }

/-- Compatibility of `splitQuatEquiv` with `splitQuatHom`, determinant, and trace. -/
theorem splitQuatEquiv_det_trace (h2 : IsUnit (2 : R)) (q : ℍ[R,1,1]) :
    splitQuatEquiv h2 q = splitQuatHom q ∧ (splitQuatEquiv h2 q).det = quatNorm 1 1 q ∧
      (splitQuatEquiv h2 q).trace = quatTrace 1 1 q :=
  ⟨rfl, (splitQuatHom_det_and_trace q).1, (splitQuatHom_det_and_trace q).2⟩

private theorem pos_quatNorm_neg_rat {c : ℚ} (hc : c ≤ -1) {x : ℍ[ℚ,-1,c]} (hx : x ≠ 0) :
    0 < quatNorm (-1) c x := by
  have heq : quatNorm (-1) c x = x.re ^ 2 + x.imI ^ 2 + (-c) * x.imJ ^ 2 + (-c) * x.imK ^ 2 := by
    rw [quatNorm_apply]
    ring
  have hnc : 1 ≤ -c := by linarith
  have hj_le : x.imJ ^ 2 ≤ (-c) * x.imJ ^ 2 := by nlinarith [sq_nonneg x.imJ]
  have hk_le : x.imK ^ 2 ≤ (-c) * x.imK ^ 2 := by nlinarith [sq_nonneg x.imK]
  have h00 : 0 ≤ x.re ^ 2 ∧ 0 ≤ x.imI ^ 2 ∧ 0 ≤ x.imJ ^ 2 ∧ 0 ≤ x.imK ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  rw [heq]
  refine lt_of_le_of_ne (by linarith [h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]) fun hz ↦ hx ?_
  exact QuaternionAlgebra.ext
    (sq_eq_zero_iff.mp (by linarith [h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]))
    (sq_eq_zero_iff.mp (by linarith [h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]))
    (sq_eq_zero_iff.mp (by linarith [h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]))
    (sq_eq_zero_iff.mp (by linarith [h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]))

/-- Definite positivity, division-ring invertibility, and non-splitting of `ℍ[ℚ,-1,-1]`. -/
theorem hamilton_rat_pos_and_division :
    (∀ x : ℍ[ℚ,-1,-1], x ≠ 0 → 0 < quatNorm (-1) (-1) x) ∧
      (∀ x : ℍ[ℚ,-1,-1], x ≠ 0 → IsUnit x) ∧
      IsEmpty (ℍ[ℚ,-1,-1] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  have hpos : ∀ x : ℍ[ℚ,-1,-1], x ≠ 0 → 0 < quatNorm (-1) (-1) x :=
    fun _ hx ↦ pos_quatNorm_neg_rat (by norm_num) hx
  have hunit : ∀ x : ℍ[ℚ,-1,-1], x ≠ 0 → IsUnit x := fun x hx ↦
    (isUnit_iff_isUnit_quatNorm x).2.mpr (ne_of_gt (hpos x hx)).isUnit
  refine ⟨hpos, hunit, ⟨fun e ↦ ?_⟩⟩
  let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 0]]
  have hE0 : E ≠ 0 := by decide
  have hE1 : E ≠ 1 := by decide
  have hmul : E * E = E := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [E, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨u, hu⟩ := hunit (e.symm E) fun h ↦ hE0 (by rw [← e.apply_symm_apply E, h, map_zero])
  have hidem : u.val * u.val = u.val := by rw [hu, ← map_mul e.symm, hmul]
  have hu1 : e.symm E = 1 := by
    rw [← hu, ← Units.inv_mul u, ← hidem, ← mul_assoc, Units.inv_mul, one_mul, hidem]
  exact hE1 (by rw [← e.apply_symm_apply E, hu1, map_one])

/-- Definite ramified rational quaternion algebra `ℍ[ℚ,-1,-3]` (ramified at $3$ and $\infty$). -/
theorem ramified_three_pos_and_disc :
    (∀ x : ℍ[ℚ,-1,-3], x ≠ 0 → 0 < quatNorm (-1) (-3) x) ∧
      (∀ x : ℍ[ℚ,-1,-3], x ≠ 0 → IsUnit x) ∧
      (quatGramMat (-1 : ZMod 3) (-3 : ZMod 3)).det = 0 ∧
      IsUnit (quatGramMat (-1 : ZMod 5) (-3 : ZMod 5)).det := by
  have hpos : ∀ x : ℍ[ℚ,-1,-3], x ≠ 0 → 0 < quatNorm (-1) (-3) x :=
    fun _ hx ↦ pos_quatNorm_neg_rat (by norm_num) hx
  refine ⟨hpos, fun x hx ↦ (isUnit_iff_isUnit_quatNorm x).2.mpr (ne_of_gt (hpos x hx)).isUnit,
    ?_, ?_⟩
  · rw [(det_quatGramMat (-1 : ZMod 3) (-3 : ZMod 3)).2]
    decide
  · rw [(det_quatGramMat (-1 : ZMod 5) (-3 : ZMod 5)).2]
    exact ⟨⟨4, 4, by decide, by decide⟩, by decide⟩

/-! ### 3. Similitude action $\rho(b_1, b_2)(x) = b_1 x b_2^{-1}$ and central kernel exactness -/

/-- Pair of quaternion units `(leftUnit, rightUnit)` acting via $x \mapsto b_1 x b_2^{-1}$. -/
structure QuatSimPair (A : Type*) [CommRing A] (c₁ c₂ : A) where
  /-- Left multiplying quaternion unit $b_1 \in B^\times$. -/
  leftUnit : ℍ[A,c₁,c₂]ˣ
  /-- Right dividing quaternion unit $b_2 \in B^\times$. -/
  rightUnit : ℍ[A,c₁,c₂]ˣ

/-- Concrete $R$-linear similitude $\rho(b_1, b_2)(x) = b_1 x b_2^{-1}$ (Roberts 2001, §2). -/
def simRho {c₁ c₂ : R} (b₁ b₂ : ℍ[R,c₁,c₂]ˣ) : ℍ[R,c₁,c₂] ≃ₗ[R] ℍ[R,c₁,c₂] where
  toFun x := b₁.val * x * b₂⁻¹.val
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by rw [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  invFun x := b₁⁻¹.val * x * b₂.val
  left_inv x := by
    calc b₁⁻¹.val * (b₁.val * x * b₂⁻¹.val) * b₂.val
        = (b₁⁻¹.val * b₁.val) * x * (b₂⁻¹.val * b₂.val) := by simp only [mul_assoc]
      _ = x := by rw [Units.inv_mul, one_mul, Units.inv_mul, mul_one]
  right_inv x := by
    calc b₁.val * (b₁⁻¹.val * x * b₂.val) * b₂⁻¹.val
        = (b₁.val * b₁⁻¹.val) * x * (b₂.val * b₂⁻¹.val) := by simp only [mul_assoc]
      _ = x := by rw [Units.mul_inv, one_mul, Units.mul_inv, mul_one]

/-- Pointwise action formula for `simRho`. -/
@[scoped simp]
theorem simRho_apply {c₁ c₂ : R} (b₁ b₂ : ℍ[R,c₁,c₂]ˣ) (x : ℍ[R,c₁,c₂]) :
    simRho b₁ b₂ x = b₁.val * x * b₂⁻¹.val := rfl

/-- Composition and identity laws for `simRho`. -/
theorem simRho_mul_and_one {c₁ c₂ : R} (b₁ b₁' b₂ b₂' : ℍ[R,c₁,c₂]ˣ) :
    (simRho (b₁ * b₁') (b₂ * b₂') : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) =
        (simRho b₁ b₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]).comp
          (simRho b₁' b₂' : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) ∧
      simRho (1 : ℍ[R,c₁,c₂]ˣ) (1 : ℍ[R,c₁,c₂]ˣ) = LinearEquiv.refl R ℍ[R,c₁,c₂] := by
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearEquiv.ext fun x ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, simRho_apply, Units.val_mul,
      mul_inv_rev, mul_assoc]
  · simp only [simRho_apply, Units.val_one, inv_one, one_mul, mul_one, LinearEquiv.refl_apply]

/-- Group homomorphism $B^\times \times B^\times \to \mathrm{GL}_R(B)$ via $\rho(b_1, b_2)$. -/
def simRhoHom (c₁ c₂ : R) :
    (ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ) →* LinearMap.GeneralLinearGroup R ℍ[R,c₁,c₂] where
  toFun g := LinearMap.GeneralLinearGroup.ofLinearEquiv (simRho g.1 g.2)
  map_one' := Units.ext (LinearMap.ext fun x ↦ by
    change simRho 1 1 x = x
    simp only [simRho_apply, Units.val_one, inv_one, one_mul, mul_one])
  map_mul' g h := Units.ext (LinearMap.ext fun x ↦ by
    change simRho (g.1 * h.1) (g.2 * h.2) x = simRho g.1 g.2 (simRho h.1 h.2 x)
    simp only [simRho_apply, Units.val_mul, mul_inv_rev, mul_assoc])

/-- Similitude multiplier $\mu(b_1, b_2) = \mathrm{nrd}(b_1)\mathrm{nrd}(b_2)^{-1} \in R^\times$. -/
def simMult {c₁ c₂ : R} (b₁ b₂ : ℍ[R,c₁,c₂]ˣ) : Rˣ :=
  quatNormUnit c₁ c₂ b₁ * (quatNormUnit c₁ c₂ b₂)⁻¹

/-- Similitude multiplier group homomorphism $\mu : B^\times \times B^\times \to R^\times$. -/
def simMultHom (c₁ c₂ : R) : (ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ) →* Rˣ where
  toFun g := simMult g.1 g.2
  map_one' := by simp only [simMult, Prod.fst_one, Prod.snd_one, map_one, inv_one, mul_one]
  map_mul' g h := by
    simp only [simMult, Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_inv, mul_assoc, mul_left_comm (quatNormUnit c₁ c₂ h.1)]
    simp only [mul_assoc]

/-- Multiplicativity $\mu(g h) = \mu(g)\,\mu(h)$ of `simMultHom`. -/
theorem simMultHom_apply_and_mul (c₁ c₂ : R) (g h : ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ) :
    simMultHom c₁ c₂ g = simMult g.1 g.2 ∧
      simMultHom c₁ c₂ (g * h) = simMultHom c₁ c₂ g * simMultHom c₁ c₂ h :=
  ⟨rfl, map_mul (simMultHom c₁ c₂) g h⟩

/-- Linear equivalence induced directly on `p : QuatSimPair R c₁ c₂`. -/
def pairSimRho {c₁ c₂ : R} (p : QuatSimPair R c₁ c₂) : ℍ[R,c₁,c₂] ≃ₗ[R] ℍ[R,c₁,c₂] :=
  simRho p.leftUnit p.rightUnit

/-- Similitude multiplier $\mu(p) \in R^\times$ of `p : QuatSimPair R c₁ c₂`. -/
def pairSimMult {c₁ c₂ : R} (p : QuatSimPair R c₁ c₂) : Rˣ := simMult p.leftUnit p.rightUnit

private theorem val_simMult_eq {c₁ c₂ : R} (b₁ b₂ : ℍ[R,c₁,c₂]ˣ) :
    ((simMult b₁ b₂ : Rˣ) : R) = quatNorm c₁ c₂ b₁.val * quatNorm c₁ c₂ b₂⁻¹.val := by
  simp only [simMult, Units.val_mul, ← map_inv]
  rfl

/-- Exact quadratic and bilinear similitude laws for $\rho(b_1, b_2)(x) = b_1 x b_2^{-1}$. -/
theorem simRho_norm_and_pair {c₁ c₂ : R} (b₁ b₂ : ℍ[R,c₁,c₂]ˣ) (x y : ℍ[R,c₁,c₂]) :
    quatNorm c₁ c₂ (simRho b₁ b₂ x) = (simMult b₁ b₂ : R) * quatNorm c₁ c₂ x ∧
      quatPair c₁ c₂ (simRho b₁ b₂ x) (simRho b₁ b₂ y) =
        (simMult b₁ b₂ : R) * quatPair c₁ c₂ x y := by
  refine ⟨?_, ?_⟩
  · rw [simRho_apply, (quatNorm_mul_and_star c₁ c₂ 0 _ _).1,
      (quatNorm_mul_and_star c₁ c₂ 0 _ _).1, val_simMult_eq]
    ring
  · change quatTrace c₁ c₂ (simRho b₁ b₂ x * star (simRho b₁ b₂ y)) =
        (simMult b₁ b₂ : R) * quatTrace c₁ c₂ (x * star y)
    rw [simRho_apply, simRho_apply, star_mul, star_mul]
    have hprod : b₁.val * x * b₂⁻¹.val * (star b₂⁻¹.val * (star y * star b₁.val)) =
        quatNorm c₁ c₂ b₂⁻¹.val • (b₁.val * (x * star y) * star b₁.val) := by
      calc b₁.val * x * b₂⁻¹.val * (star b₂⁻¹.val * (star y * star b₁.val))
          = b₁.val * x * (b₂⁻¹.val * star b₂⁻¹.val) * (star y * star b₁.val) := by
            simp only [mul_assoc]
        _ = quatNorm c₁ c₂ b₂⁻¹.val • (b₁.val * (x * star y) * star b₁.val) := by
            rw [(mul_star_and_star_mul_quatNorm c₁ c₂ _).1, QuaternionAlgebra.mul_coe_eq_smul,
              Algebra.smul_mul_assoc]
            simp only [mul_assoc]
    rw [hprod, map_smul, (quatTrace_mul_comm c₁ c₂ (b₁.val * (x * star y)) _ 0).1,
      ← mul_assoc (star b₁.val), (mul_star_and_star_mul_quatNorm c₁ c₂ _).2,
      QuaternionAlgebra.coe_mul_eq_smul, map_smul, smul_eq_mul, smul_eq_mul, val_simMult_eq]
    ring

/-- Predicate for a general orthogonal similitude of $(B, \mathrm{nrd})$ (`GO(B)`). -/
def IsQuatSim (c₁ c₂ : R) (f : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) (μ : R) : Prop :=
  (∀ x y : ℍ[R,c₁,c₂], quatPair c₁ c₂ (f x) (f y) = μ * quatPair c₁ c₂ x y) ∧
    ∀ x : ℍ[R,c₁,c₂], quatNorm c₁ c₂ (f x) = μ * quatNorm c₁ c₂ x

/-- Predicate for a proper orthogonal similitude in $\mathrm{GSO}(B)$ with $\det(f) = \mu^2$. -/
def IsProperSim (c₁ c₂ : R) (f : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) (μ : R) : Prop :=
  IsQuatSim c₁ c₂ f μ ∧ LinearMap.det f = μ ^ 2

private theorem det_left_mul_quat (c₁ c₂ : R) (a : ℍ[R,c₁,c₂]) :
    LinearMap.det (LinearMap.mulLeft R a) = quatNorm c₁ c₂ a ^ 2 := by
  rw [← LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK c₁ 0 c₂),
    show LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK c₁ 0 c₂)
        (QuaternionAlgebra.basisOneIJK c₁ 0 c₂) (LinearMap.mulLeft R a) =
      Matrix.of ![![a.re, c₁ * a.imI, c₂ * a.imJ, -(c₁ * c₂ * a.imK)],
        ![a.imI, a.re, c₂ * a.imK, -(c₂ * a.imJ)],
        ![a.imJ, -(c₁ * a.imK), a.re, c₁ * a.imI], ![a.imK, -a.imJ, a.imI, a.re]] by
      ext i j
      rw [LinearMap.toMatrix_apply, QuaternionAlgebra.coe_basisOneIJK_repr, basis_coords c₁ c₂ j]
      fin_cases i
      all_goals fin_cases j
      all_goals simp [LinearMap.mulLeft_apply, mul_assoc]]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, quatNorm_apply]
  ring

private theorem det_right_mul_quat (c₁ c₂ : R) (b : ℍ[R,c₁,c₂]) :
    LinearMap.det (LinearMap.mulRight R b) = quatNorm c₁ c₂ b ^ 2 := by
  have hconj : (quatConjLin c₁ c₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]).comp
        ((LinearMap.mulRight R b).comp ((quatConjLin c₁ c₂).symm : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂])) =
      LinearMap.mulLeft R (star b) :=
    LinearMap.ext fun y ↦ by
      change star (star y * b) = star b * y
      rw [star_mul, star_star]
  rw [← LinearMap.det_conj (LinearMap.mulRight R b) (quatConjLin c₁ c₂), hconj,
    det_left_mul_quat, (quatNorm_mul_and_star c₁ c₂ 0 b b).2.1]

/-- Orientation: $\det(\rho(b_1, b_2)) = \mu(b_1, b_2)^2$, placing $\rho$ in $\mathrm{GSO}(B)$. -/
theorem det_simRho_and_proper {c₁ c₂ : R} (b₁ b₂ : ℍ[R,c₁,c₂]ˣ) (p : QuatSimPair R c₁ c₂) :
    LinearMap.det (simRho b₁ b₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) = (simMult b₁ b₂ : R) ^ 2 ∧
      IsQuatSim c₁ c₂ (simRho b₁ b₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) (simMult b₁ b₂ : R) ∧
      IsProperSim c₁ c₂ (simRho b₁ b₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) (simMult b₁ b₂ : R) ∧
      IsProperSim c₁ c₂ (pairSimRho p : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) (pairSimMult p : R) := by
  have hdet_gen : ∀ u₁ u₂ : ℍ[R,c₁,c₂]ˣ,
      LinearMap.det (simRho u₁ u₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) = (simMult u₁ u₂ : R) ^ 2 :=
    fun u₁ u₂ ↦ by
      have hcomp : (simRho u₁ u₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) =
          (LinearMap.mulRight R u₂⁻¹.val).comp (LinearMap.mulLeft R u₁.val) :=
        LinearMap.ext fun _ ↦ rfl
      rw [hcomp, LinearMap.det_comp, det_right_mul_quat, det_left_mul_quat, val_simMult_eq]
      ring
  have hq : IsQuatSim c₁ c₂ (simRho b₁ b₂ : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) (simMult b₁ b₂ : R) :=
    ⟨fun x y ↦ (simRho_norm_and_pair b₁ b₂ x y).2, fun x ↦ (simRho_norm_and_pair b₁ b₂ x 0).1⟩
  refine ⟨hdet_gen b₁ b₂, hq, ⟨hq, hdet_gen b₁ b₂⟩,
    ⟨⟨fun x y ↦ (simRho_norm_and_pair p.leftUnit p.rightUnit x y).2,
      fun x ↦ (simRho_norm_and_pair p.leftUnit p.rightUnit x 0).1⟩,
      hdet_gen p.leftUnit p.rightUnit⟩⟩

/-- Norm-equality subgroup $(B^\times \times B^\times)^0 = \ker(\mu)$. -/
def normEqSubgroup (c₁ c₂ : R) : Subgroup (ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ) := (simMultHom c₁ c₂).ker

/-- Elements of `normEqSubgroup` have equal reduced norms and induce proper isometries. -/
theorem mem_normEqSubgroup_proper {c₁ c₂ : R} {g : ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ}
    (hg : g ∈ normEqSubgroup c₁ c₂) :
    quatNormUnit c₁ c₂ g.1 = quatNormUnit c₁ c₂ g.2 ∧
      IsProperSim c₁ c₂ (simRho g.1 g.2 : ℍ[R,c₁,c₂] →ₗ[R] ℍ[R,c₁,c₂]) 1 := by
  have hker : simMult g.1 g.2 = 1 := hg
  have hprop := (det_simRho_and_proper g.1 g.2 ⟨g.1, g.2⟩).2.2.1
  rw [hker, Units.val_one] at hprop
  exact ⟨mul_inv_eq_one.mp hker, hprop⟩

/-- Central scalar unit embedding $R^\times \to B^\times$ via `algebraMap`. -/
def centralUnit (c₁ c₂ : R) : Rˣ →* ℍ[R,c₁,c₂]ˣ := Units.map (algebraMap R ℍ[R,c₁,c₂]).toMonoidHom

/-- Diagonal central scalar torus embedding $\Delta : R^\times \to B^\times \times B^\times$. -/
def diagCentral (c₁ c₂ : R) : Rˣ →* ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ :=
  MonoidHom.prod (centralUnit c₁ c₂) (centralUnit c₁ c₂)

/-- Injectivity, kernel membership, and unit multiplier of `diagCentral`. -/
theorem diagCentral_ker_and_mult (c₁ c₂ : R) (z : Rˣ) :
    Function.Injective (diagCentral c₁ c₂) ∧ diagCentral c₁ c₂ z ∈ (simRhoHom c₁ c₂).ker ∧
      simMult (centralUnit c₁ c₂ z) (centralUnit c₁ c₂ z) = 1 := by
  have hval : ∀ u : Rˣ, (centralUnit c₁ c₂ u).val = ((u : R) : ℍ[R,c₁,c₂]) := fun _ ↦ rfl
  have hinv : (centralUnit c₁ c₂ z)⁻¹ = centralUnit c₁ c₂ z⁻¹ := (map_inv _ z).symm
  refine ⟨fun z₁ z₂ hz ↦ Units.ext (by
    simpa [diagCentral, centralUnit] using congrArg (fun p ↦ p.1.val.re) hz), ?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    refine Units.ext (LinearMap.ext fun x ↦ ?_)
    change simRho (centralUnit c₁ c₂ z) (centralUnit c₁ c₂ z) x = x
    rw [simRho_apply, hinv, hval, hval, QuaternionAlgebra.coe_commutes,
      mul_assoc, ← QuaternionAlgebra.coe_mul, Units.mul_inv, QuaternionAlgebra.coe_one, mul_one]
  · apply Units.ext
    rw [Units.val_one, val_simMult_eq, hinv, hval, hval,
      (quatNorm_mul_and_star c₁ c₂ _ 0 0).2.2.1, (quatNorm_mul_and_star c₁ c₂ _ 0 0).2.2.1,
      ← mul_pow, Units.mul_inv, one_pow]

/-- Centrality and normality of `(diagCentral c₁ c₂).range` inside $B^\times \times B^\times$. -/
scoped instance instNormalDiag (c₁ c₂ : R) : (diagCentral c₁ c₂).range.Normal where
  conj_mem := by
    rintro _ ⟨z, rfl⟩ g
    refine ⟨z, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · change ((z : R) : ℍ[R,c₁,c₂]) = g.1.val * ((z : R) : ℍ[R,c₁,c₂]) * g.1⁻¹.val
      rw [← QuaternionAlgebra.coe_commutes (z : R) g.1.val, mul_assoc, Units.mul_inv, mul_one]
    · change ((z : R) : ℍ[R,c₁,c₂]) = g.2.val * ((z : R) : ℍ[R,c₁,c₂]) * g.2⁻¹.val
      rw [← QuaternionAlgebra.coe_commutes (z : R) g.2.val, mul_assoc, Units.mul_inv, mul_one]

/-- Descended homomorphism $(B^\times \times B^\times) / \Delta(R^\times) \to \mathrm{GL}_R(B)$. -/
def gsoQuotLift (c₁ c₂ : R) :
    ((ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ) ⧸ (diagCentral c₁ c₂).range) →*
      LinearMap.GeneralLinearGroup R ℍ[R,c₁,c₂] :=
  QuotientGroup.lift (diagCentral c₁ c₂).range (simRhoHom c₁ c₂) (by
    rintro _ ⟨z, rfl⟩
    exact (diagCentral_ker_and_mult c₁ c₂ z).2.1)

/-- Exactness of $1 \to F^\times \to B^\times \times B^\times \to \mathrm{GSO}(B)$ at the kernel. -/
theorem simRho_eq_refl_iff_central {F : Type*} [Field F] [CharZero F] {c₁ c₂ : F}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (b₁ b₂ : ℍ[F,c₁,c₂]ˣ) :
    (simRho b₁ b₂ = LinearEquiv.refl F ℍ[F,c₁,c₂] ↔
        ∃ z : Fˣ, b₁ = centralUnit c₁ c₂ z ∧ b₂ = centralUnit c₁ c₂ z) ∧
      (simRhoHom c₁ c₂).ker = (diagCentral c₁ c₂).range ∧
      Function.Injective (gsoQuotLift c₁ c₂) := by
  have hiff : ∀ u₁ u₂ : ℍ[F,c₁,c₂]ˣ, simRho u₁ u₂ = LinearEquiv.refl F ℍ[F,c₁,c₂] ↔
      ∃ z : Fˣ, u₁ = centralUnit c₁ c₂ z ∧ u₂ = centralUnit c₁ c₂ z := fun u₁ u₂ ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 : u₁.val * u₂⁻¹.val = 1 := by
        simpa [simRho_apply] using congrArg (fun f : ℍ[F,c₁,c₂] ≃ₗ[F] ℍ[F,c₁,c₂] ↦ f 1) h
      obtain rfl : u₁ = u₂ := mul_inv_eq_one.mp (Units.ext h1)
      have hcomm : ∀ x : ℍ[F,c₁,c₂], u₁.val * x = x * u₁.val := fun x ↦ by
        have hx : u₁.val * x * u₁⁻¹.val = x :=
          congrArg (fun f : ℍ[F,c₁,c₂] ≃ₗ[F] ℍ[F,c₁,c₂] ↦ f x) h
        simpa [mul_assoc] using congrArg (· * u₁.val) hx
      have hiK := congrArg QuaternionAlgebra.imK (hcomm ⟨0, 1, 0, 0⟩)
      have hiJ := congrArg QuaternionAlgebra.imJ (hcomm ⟨0, 1, 0, 0⟩)
      have hjK := congrArg QuaternionAlgebra.imK (hcomm ⟨0, 0, 1, 0⟩)
      simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imJ_mul, mul_zero, zero_mul,
        mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub] at hiK hiJ hjK
      have hv : u₁.val.imJ = 0 := (mul_eq_zero.mp (show (2 : F) * c₂ * u₁.val.imJ = 0 by
        linear_combination -c₂ * hiK)).resolve_left (mul_ne_zero two_ne_zero hc₂)
      have ht : u₁.val.imK = 0 := (mul_eq_zero.mp (show (2 : F) * c₁ * u₁.val.imK = 0 by
        linear_combination -hiJ)).resolve_left (mul_ne_zero two_ne_zero hc₁)
      have hu : u₁.val.imI = 0 := (mul_eq_zero.mp
        (show (2 : F) * u₁.val.imI = 0 by linear_combination hjK)).resolve_left two_ne_zero
      have hs : u₁.val = (u₁.val.re : ℍ[F,c₁,c₂]) := QuaternionAlgebra.ext rfl hu hv ht
      have hre : u₁.val.re ≠ 0 := fun h0 ↦ u₁.ne_zero (by rw [hs, h0, QuaternionAlgebra.coe_zero])
      exact ⟨Units.mk0 u₁.val.re hre, Units.ext hs, Units.ext hs⟩
    · rintro ⟨z, rfl, rfl⟩
      have hker := (diagCentral_ker_and_mult c₁ c₂ z).2.1
      rw [MonoidHom.mem_ker] at hker
      exact LinearEquiv.ext fun x ↦ LinearMap.congr_fun (congrArg Units.val hker) x
  have hker_eq : (simRhoHom c₁ c₂).ker = (diagCentral c₁ c₂).range := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    refine ⟨fun hg ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ (diagCentral_ker_and_mult c₁ c₂ z).2.1⟩
    obtain ⟨z, hz1, hz2⟩ := (hiff g.1 g.2).mp
      (LinearEquiv.ext fun x ↦ LinearMap.congr_fun (congrArg Units.val hg) x)
    exact ⟨z, Prod.ext hz1.symm hz2.symm⟩
  refine ⟨hiff b₁ b₂, hker_eq, fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ hg ↦ ?_⟩
  change simRhoHom c₁ c₂ g₁ = simRhoHom c₁ c₂ g₂ at hg
  change QuotientGroup.mk g₁ = QuotientGroup.mk g₂
  rw [QuotientGroup.eq, ← hker_eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  exact hg

/-! ### 4. Standard $4 \times 4$ Siegel symplectic matrix and Siegel parabolic similitudes -/

/-- Block assembly of four $2 \times 2$ matrices into a $4 \times 4$ matrix on `Fin 4`. -/
def fourBlock {α : Type*} (A B C D : Matrix (Fin 2) (Fin 2) α) : Matrix (Fin 4) (Fin 4) α :=
  Matrix.of ![![A 0 0, A 0 1, B 0 0, B 0 1], ![A 1 0, A 1 1, B 1 0, B 1 1],
    ![C 0 0, C 0 1, D 0 0, D 0 1], ![C 1 0, C 1 1, D 1 0, D 1 1]]

/-- Transpose and block-multiplication identities for $4 \times 4$ `fourBlock` matrices. -/
theorem fourBlock_mul_and_transpose (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    (fourBlock A₁ B₁ C₁ D₁).transpose =
        fourBlock A₁.transpose C₁.transpose B₁.transpose D₁.transpose ∧
      fourBlock A₁ B₁ C₁ D₁ * fourBlock A₂ B₂ C₂ D₂ =
        fourBlock (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
          (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals rfl
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [fourBlock, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    all_goals ring

private theorem fourBlock_smul (r : R) (A B C D : Matrix (Fin 2) (Fin 2) R) :
    r • fourBlock A B C D = fourBlock (r • A) (r • B) (r • C) (r • D) := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals rfl

private theorem fourBlock_neg (A B C D : Matrix (Fin 2) (Fin 2) R) :
    -fourBlock A B C D = fourBlock (-A) (-B) (-C) (-D) := by
  rw [← neg_one_smul R, fourBlock_smul]
  simp only [neg_one_smul]

private theorem fourBlock_one :
    fourBlock (1 : Matrix (Fin 2) (Fin 2) R) 0 0 1 = (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [fourBlock]

/-- Standard $4 \times 4$ Siegel alternating symplectic matrix $J_4$. -/
def siegelJ : Matrix (Fin 4) (Fin 4) R := fourBlock 0 1 (-1) 0

/-- Fundamental identities of $J_4$: $J_4^{\mathsf{T}} = -J_4$, $J_4^2 = -I_4$, $\det(J_4) = 1$. -/
theorem siegelJ_props :
    (siegelJ (R := R)).transpose = -siegelJ ∧ (siegelJ (R := R)) ^ 2 = -1 ∧
      (siegelJ (R := R)).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [siegelJ, (fourBlock_mul_and_transpose (0 : Matrix (Fin 2) (Fin 2) R) 1 (-1) 0 0 0 0 0).1,
      fourBlock_neg]
    simp only [Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_one, neg_zero, neg_neg]
  · rw [sq, siegelJ, (fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2, ← fourBlock_one,
      fourBlock_neg]
    simp only [zero_mul, mul_zero, one_mul, neg_mul, add_zero, zero_add, neg_zero]
  · simp [siegelJ, fourBlock, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Symplectic similitude predicate $g^{\mathsf{T}} J_4 g = \nu J_4$ on $M_4(R)$. -/
def IsSympSim (g : Matrix (Fin 4) (Fin 4) R) (ν : R) : Prop :=
  g.transpose * siegelJ * g = ν • siegelJ

/-- Multiplier uniqueness, multiplicative closure, and scalar homothety law for `IsSympSim`. -/
theorem isSympSim_group_laws {g₁ g₂ : Matrix (Fin 4) (Fin 4) R} {ν₁ ν₂ : R}
    (hg₁ : IsSympSim g₁ ν₁) (hg₂ : IsSympSim g₂ ν₂) (r : R) :
    (∀ ν' : R, IsSympSim g₁ ν' → ν' = ν₁) ∧ IsSympSim (g₁ * g₂) (ν₁ * ν₂) ∧
      IsSympSim (r • (1 : Matrix (Fin 4) (Fin 4) R)) (r ^ 2) := by
  refine ⟨fun ν' hν' ↦ ?_, ?_, ?_⟩
  · have heq : ν' • (siegelJ (R := R)) = ν₁ • siegelJ := Eq.trans hν'.symm hg₁
    simpa [siegelJ, fourBlock] using congrFun (congrFun heq 0) 2
  · unfold IsSympSim at hg₁ hg₂ ⊢
    calc (g₁ * g₂).transpose * siegelJ * (g₁ * g₂)
        = g₂.transpose * (g₁.transpose * siegelJ * g₁) * g₂ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (ν₁ * ν₂) • siegelJ := by rw [hg₁, Matrix.mul_smul, Matrix.smul_mul, hg₂, smul_smul]
  · unfold IsSympSim
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]

/-- Inversion law for invertible symplectic similitudes `g : GL (Fin 4) R` with scale `ν : Rˣ`. -/
theorem isSympSim_inv_gl (g : Matrix.GeneralLinearGroup (Fin 4) R) (ν : Rˣ)
    (hg : IsSympSim g.val (ν : R)) : IsSympSim g⁻¹.val ((ν⁻¹ : Rˣ) : R) := by
  unfold IsSympSim at hg ⊢
  have hgt : g⁻¹.val.transpose * g.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  calc g⁻¹.val.transpose * siegelJ * g⁻¹.val
      = ((ν⁻¹ : Rˣ) : R) • (g⁻¹.val.transpose * ((ν : R) • siegelJ) * g⁻¹.val) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]
    _ = ((ν⁻¹ : Rˣ) : R) • ((g⁻¹.val.transpose * g.val.transpose) * siegelJ *
          (g.val * g⁻¹.val)) := by
        rw [← hg]
        simp only [Matrix.mul_assoc]
    _ = ((ν⁻¹ : Rˣ) : R) • siegelJ := by rw [hgt, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- Siegel parabolic Levi block $\mathrm{diag}(A, \nu (A^{\mathsf{T}})^{-1}) \in M_4(R)$. -/
def siegelLevi (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : R) : Matrix (Fin 4) (Fin 4) R :=
  fourBlock A.val 0 0 (ν • A⁻¹.val.transpose)

/-- Symmetric $2 \times 2$ matrix constructor $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$. -/
def symMatTwo (a b c : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a, b], ![b, c]]

/-- Siegel upper-block unipotent translation $\begin{pmatrix} I_2 & S \\ 0 & I_2 \end{pmatrix}$. -/
def siegelTrans (S : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R := fourBlock 1 S 0 1

/-- Similitude, symmetry, and determinant laws for `siegelLevi` and `siegelTrans`. -/
theorem siegelLevi_and_trans_props (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : R)
    (S : Matrix (Fin 2) (Fin 2) R) :
    IsSympSim (siegelLevi A ν) ν ∧ (siegelLevi A ν).det = ν ^ 2 ∧
      (IsSympSim (siegelTrans S) 1 ↔ S.transpose = S) ∧ (siegelTrans S).det = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsSympSim siegelLevi siegelJ
    rw [(fourBlock_mul_and_transpose A.val 0 0 (ν • A⁻¹.val.transpose) 0 0 0 0).1,
      Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_transpose,
      (fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2,
      (fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2, fourBlock_smul]
    have hA1 : A.val.transpose * A⁻¹.val.transpose = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hA1, Units.inv_mul,
      smul_zero, smul_neg, neg_zero]
  · have hdetA : (A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0) *
        (A⁻¹.val 0 0 * A⁻¹.val 1 1 - A⁻¹.val 0 1 * A⁻¹.val 1 0) = 1 := by
      rw [← Matrix.det_fin_two, ← Matrix.det_fin_two, ← Matrix.det_mul, Units.mul_inv,
        Matrix.det_one]
    rw [show (siegelLevi A ν).det = (A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0) *
        (ν ^ 2 * (A⁻¹.val 0 0 * A⁻¹.val 1 1 - A⁻¹.val 0 1 * A⁻¹.val 1 0)) by
      simp [siegelLevi, fourBlock, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring]
    linear_combination ν ^ 2 * hdetA
  · unfold IsSympSim siegelTrans siegelJ
    rw [(fourBlock_mul_and_transpose 1 S 0 1 0 0 0 0).1, Matrix.transpose_one,
      Matrix.transpose_zero, (fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2,
      (fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2, one_smul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.neg_mul]
    refine ⟨fun h ↦ ?_, fun hS ↦ by rw [hS, neg_add_cancel]⟩
    ext i j
    fin_cases i
    all_goals fin_cases j
    · rfl
    · have h01 : -S 0 1 + S 1 0 = 0 := congrFun (congrFun h 2) 3
      change S 1 0 = S 0 1
      linear_combination h01
    · have h10 : -S 1 0 + S 0 1 = 0 := congrFun (congrFun h 3) 2
      change S 0 1 = S 1 0
      linear_combination h10
    · rfl
  · simp [siegelTrans, fourBlock, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- Siegel parabolic multiplication and Levi conjugation on upper-block translations. -/
theorem siegelLevi_mul_and_conj (A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ)
    (S₁ S₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelTrans S₁ * siegelTrans S₂ = siegelTrans (S₁ + S₂) ∧
      siegelLevi (A₁ * A₂) ((ν : R) * (ν : R)) = siegelLevi A₁ (ν : R) * siegelLevi A₂ (ν : R) ∧
      siegelLevi A₁ (ν : R) * siegelTrans S₁ * siegelLevi A₁⁻¹ ((ν⁻¹ : Rˣ) : R) =
        siegelTrans (((ν⁻¹ : Rˣ) : R) • (A₁.val * S₁ * A₁.val.transpose)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold siegelTrans
    rw [(fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [add_comm S₂ S₁]
  · unfold siegelLevi
    rw [(fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2]
    simp only [Units.val_mul, mul_inv_rev, Matrix.transpose_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
  · unfold siegelLevi siegelTrans
    rw [(fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2,
      (fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2]
    have hA2 : A₁⁻¹.val.transpose * A₁.val.transpose = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    simp only [inv_inv, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.mul_inv, hA2, Matrix.mul_assoc]
    rw [Units.inv_mul, one_smul]

/-- Concrete Siegel parabolic element with `levi : GL₂(A)`, `scale : Aˣ`, `(symA, symB, symC)`. -/
structure SiegelBlock (A : Type*) [CommRing A] where
  /-- Levi factor $A \in \mathrm{GL}_2(A)$. -/
  levi : Matrix.GeneralLinearGroup (Fin 2) A
  /-- Symplectic similitude multiplier $\nu \in A^\times$. -/
  scale : Aˣ
  /-- Upper-left entry of the symmetric $2 \times 2$ translation matrix $S$. -/
  symA : A
  /-- Off-diagonal entry of the symmetric $2 \times 2$ translation matrix $S$. -/
  symB : A
  /-- Lower-right entry of the symmetric $2 \times 2$ translation matrix $S$. -/
  symC : A

/-- Realization of `b : SiegelBlock R` as a $4 \times 4$ matrix in $\mathrm{GSp}_4(R)$. -/
def siegelBlockMat (b : SiegelBlock R) : Matrix (Fin 4) (Fin 4) R :=
  siegelLevi b.levi (b.scale : R) * siegelTrans (symMatTwo b.symA b.symB b.symC)

/-- Every `SiegelBlock` yields a symplectic similitude of scale `b.scale` and $\det = \nu^2$. -/
theorem siegelBlockMat_isSympSim (b : SiegelBlock R) :
    (symMatTwo b.symA b.symB b.symC).transpose = symMatTwo b.symA b.symB b.symC ∧
      IsSympSim (siegelBlockMat b) (b.scale : R) ∧ (siegelBlockMat b).det = (b.scale : R) ^ 2 := by
  have hsym : (symMatTwo b.symA b.symB b.symC).transpose = symMatTwo b.symA b.symB b.symC := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals rfl
  have hprops := siegelLevi_and_trans_props b.levi (b.scale : R) (symMatTwo b.symA b.symB b.symC)
  refine ⟨hsym, ?_, ?_⟩
  · have hmul := (isSympSim_group_laws hprops.1 (hprops.2.2.1.mpr hsym) 0).2.1
    rwa [mul_one] at hmul
  · rw [siegelBlockMat, Matrix.det_mul, hprops.2.1, hprops.2.2.2, mul_one]

private theorem siegelLevi_mul_inv (A : Matrix.GeneralLinearGroup (Fin 2) R) (ν : Rˣ) :
    siegelLevi A (ν : R) * siegelLevi A⁻¹ ((ν⁻¹ : Rˣ) : R) = 1 := by
  unfold siegelLevi
  rw [(fourBlock_mul_and_transpose _ _ _ _ _ _ _ _).2, ← fourBlock_one]
  have hAt : A⁻¹.val.transpose * A.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  simp only [inv_inv, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.mul_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, hAt]
  rw [Units.inv_mul, one_smul]

/-- Invertibility of `siegelBlockMat b` bundled in `Matrix.GeneralLinearGroup (Fin 4) R`. -/
def siegelBlockUnit (b : SiegelBlock R) : Matrix.GeneralLinearGroup (Fin 4) R where
  val := siegelBlockMat b
  inv := siegelTrans (-symMatTwo b.symA b.symB b.symC) *
      siegelLevi b.levi⁻¹ ((b.scale⁻¹ : Rˣ) : R)
  val_inv := by
    rw [siegelBlockMat, Matrix.mul_assoc, ← Matrix.mul_assoc (siegelTrans _),
      (siegelLevi_mul_and_conj b.levi 1 1 _ _).1, add_neg_cancel,
      show siegelTrans (0 : Matrix (Fin 2) (Fin 2) R) = 1 from fourBlock_one,
      Matrix.one_mul, siegelLevi_mul_inv]
  inv_val := by
    have hinv := siegelLevi_mul_inv b.levi⁻¹ b.scale⁻¹
    rw [inv_inv, inv_inv] at hinv
    rw [siegelBlockMat, Matrix.mul_assoc, ← Matrix.mul_assoc (siegelLevi _ _), hinv,
      Matrix.one_mul, (siegelLevi_mul_and_conj b.levi 1 1 _ _).1, neg_add_cancel]
    exact fourBlock_one

/-! ### 5. Similitude dual-pair fiber $\mathcal{R}$ and Roberts central-character coupling -/

/-- Similitude dual-pair fiber predicate $\mu(h) = \nu(g)$ coupling `QuatSimPair` and `GSp₄`. -/
def IsDualMatch {c₁ c₂ : R} (h : QuatSimPair R c₁ c₂) (g : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ) :
    Prop := IsSympSim g (ν : R) ∧ pairSimMult h = ν

/-- Bundled similitude dual-pair matching subgroup $\mathcal{R}$ (Roberts 2001, Section 3). -/
def dualSimSubgroup (c₁ c₂ : R) :
    Subgroup ((ℍ[R,c₁,c₂]ˣ × ℍ[R,c₁,c₂]ˣ) × (Matrix.GeneralLinearGroup (Fin 4) R × Rˣ)) :=
  { carrier := { x | IsSympSim x.2.1.val (x.2.2 : R) ∧ simMult x.1.1 x.1.2 = x.2.2 }
    one_mem' := ⟨by simp [IsSympSim, one_smul], map_one (simMultHom c₁ c₂)⟩
    mul_mem' {x y} hx hy := by
      refine ⟨(isSympSim_group_laws hx.1 hy.1 0).2.1, ?_⟩
      change simMultHom c₁ c₂ (x.1 * y.1) = x.2.2 * y.2.2
      rw [map_mul (simMultHom c₁ c₂), show simMultHom c₁ c₂ x.1 = x.2.2 from hx.2,
        show simMultHom c₁ c₂ y.1 = y.2.2 from hy.2]
    inv_mem' {x} hx := by
      refine ⟨isSympSim_inv_gl x.2.1 x.2.2 hx.1, ?_⟩
      change simMultHom c₁ c₂ x.1⁻¹ = x.2.2⁻¹
      rw [map_inv (simMultHom c₁ c₂), show simMultHom c₁ c₂ x.1 = x.2.2 from hx.2] }

/-- Determinant-equality subgroup $(\mathrm{GL}_2(A) \times \mathrm{GL}_2(A))^0$. -/
def detEqSubgroup (A : Type*) [CommRing A] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) A × Matrix.GeneralLinearGroup (Fin 2) A) :=
  (Matrix.GeneralLinearGroup.det.comp (MonoidHom.fst _ _)).eqLocus
    (Matrix.GeneralLinearGroup.det.comp (MonoidHom.snd _ _))

/-- Membership characterization for `dualSimSubgroup` and `detEqSubgroup`. -/
theorem mem_dualSimSubgroup_and_detEq {c₁ c₂ : R} (p : QuatSimPair R c₁ c₂) (b : SiegelBlock R)
    (hmatch : pairSimMult p = b.scale) (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    ((p.leftUnit, p.rightUnit), (siegelBlockUnit b, b.scale)) ∈ dualSimSubgroup c₁ c₂ ∧
      (g, g) ∈ detEqSubgroup R :=
  ⟨show IsSympSim (siegelBlockMat b) (b.scale : R) ∧ pairSimMult p = b.scale from
    ⟨(siegelBlockMat_isSympSim b).2.1, hmatch⟩, rfl⟩

/-- Diagonal-central invariance predicate for $\Phi : V_1 \times V_2 \to W$. -/
def IsCentralInv {Z K V₁ V₂ W : Type*} [Group Z] [CommRing K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W] [Module K W]
    (π₁ : Z →* LinearMap.GeneralLinearGroup K V₁) (π₂ : Z →* LinearMap.GeneralLinearGroup K V₂)
    (Φ : V₁ →ₗ[K] V₂ →ₗ[K] W) : Prop :=
  ∀ z : Z, ∀ v₁ : V₁, ∀ v₂ : V₂, Φ ((π₁ z).val v₁) ((π₂ z⁻¹).val v₂) = Φ v₁ v₂

/-- **Roberts Central-Character Obstruction**: $\omega_1 \neq \omega_2$ forces $\Phi = 0$. -/
theorem roberts_central_char_obstruction {Z K V₁ V₂ W : Type*} [Group Z] [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup W] [Module K W]
    (π₁ : Z →* LinearMap.GeneralLinearGroup K V₁) (π₂ : Z →* LinearMap.GeneralLinearGroup K V₂)
    (ω₁ ω₂ : Z →* Kˣ) (hω₁ : ∀ z v₁, (π₁ z).val v₁ = (ω₁ z : K) • v₁)
    (hω₂ : ∀ z v₂, (π₂ z).val v₂ = (ω₂ z : K) • v₂) (Φ : V₁ →ₗ[K] V₂ →ₗ[K] W) :
    (∀ z v₁ v₂, Φ ((π₁ z).val v₁) ((π₂ z⁻¹).val v₂) = ((ω₁ z * (ω₂ z)⁻¹ : Kˣ) : K) • Φ v₁ v₂) ∧
      (ω₁ ≠ ω₂ → IsCentralInv π₁ π₂ Φ → Φ = 0) := by
  have hact : ∀ z v₁ v₂, Φ ((π₁ z).val v₁) ((π₂ z⁻¹).val v₂) =
      ((ω₁ z * (ω₂ z)⁻¹ : Kˣ) : K) • Φ v₁ v₂ := fun z v₁ v₂ ↦ by
    rw [hω₁ z v₁, hω₂ z⁻¹ v₂, map_inv ω₂ z, map_smul, map_smul, LinearMap.smul_apply,
      smul_smul, mul_comm (((ω₂ z)⁻¹ : Kˣ) : K), Units.val_mul]
  refine ⟨hact, fun hne hinv ↦ ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : Z, ω₁ z ≠ ω₂ z := by
    by_contra hall
    exact hne (MonoidHom.ext fun z ↦ not_ne_iff.mp fun hz ↦ hall ⟨z, hz⟩)
  have hdiff : ((ω₁ z * (ω₂ z)⁻¹ : Kˣ) : K) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h1 ↦ hz (mul_inv_eq_one.mp (Units.ext h1))
  ext v₁ v₂
  have hsub : (((ω₁ z * (ω₂ z)⁻¹ : Kˣ) : K) - 1) • Φ v₁ v₂ = 0 := by
    rw [sub_smul, one_smul, (hact z v₁ v₂).symm.trans (hinv z v₁ v₂), sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left hdiff

/-- **Roberts Central-Character Compatibility & Induced $\mathrm{GSp}_4$ Central Character**. -/
theorem roberts_central_char_descent {c₁ c₂ : R} {K V₁ V₂ W : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup W] [Module K W]
    (π₁ : ℍ[R,c₁,c₂]ˣ →* LinearMap.GeneralLinearGroup K V₁)
    (π₂ : ℍ[R,c₁,c₂]ˣ →* LinearMap.GeneralLinearGroup K V₂) (ω₁ ω₂ : Rˣ →* Kˣ)
    (hω₁ : ∀ z v₁, (π₁ (centralUnit c₁ c₂ z)).val v₁ = (ω₁ z : K) • v₁)
    (hω₂ : ∀ z v₂, (π₂ (centralUnit c₁ c₂ z)).val v₂ = (ω₂ z : K) • v₂)
    (hmatch : ω₁ = ω₂) (Φ : V₁ →ₗ[K] V₂ →ₗ[K] W) (z : Rˣ) (v₁ : V₁) (v₂ : V₂) :
    IsCentralInv (π₁.comp (centralUnit c₁ c₂)) (π₂.comp (centralUnit c₁ c₂)) Φ ∧
      simMult (centralUnit c₁ c₂ z) 1 = z ^ 2 ∧
      QuotientGroup.mk (s := (diagCentral c₁ c₂).range) (centralUnit c₁ c₂ z, 1) =
        QuotientGroup.mk (1, (centralUnit c₁ c₂ z)⁻¹) ∧
      Φ ((π₁ (centralUnit c₁ c₂ z)).val v₁) ((π₂ (1 : ℍ[R,c₁,c₂]ˣ)⁻¹).val v₂) =
        Φ ((π₁ 1).val v₁) ((π₂ ((centralUnit c₁ c₂ z)⁻¹)⁻¹).val v₂) := by
  refine ⟨fun u x₁ x₂ ↦ ?_, ?_, ?_, ?_⟩
  · simp only [MonoidHom.comp_apply]
    rw [hω₁ u x₁, hω₂ u⁻¹ x₂, hmatch, map_inv ω₂ u, map_smul, map_smul, LinearMap.smul_apply,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · apply Units.ext
    rw [val_simMult_eq, inv_one, Units.val_one, map_one, mul_one,
      show (centralUnit c₁ c₂ z).val = ((z : R) : ℍ[R,c₁,c₂]) from rfl,
      (quatNorm_mul_and_star c₁ c₂ _ 0 0).2.2.1, Units.val_pow_eq_pow_val]
  · rw [QuotientGroup.eq]
    refine ⟨z⁻¹, Prod.ext ?_ ?_⟩
    · simp only [diagCentral, MonoidHom.prod_apply, Prod.fst_mul, Prod.fst_inv, map_inv, mul_one]
    · simp only [diagCentral, MonoidHom.prod_apply, Prod.snd_mul, Prod.snd_inv, inv_one, one_mul]
      exact map_inv (centralUnit c₁ c₂) z
  · rw [inv_one, map_one, map_one, inv_inv, Units.val_one, Units.val_one,
      show (1 : Module.End K V₁) v₁ = v₁ from rfl, show (1 : Module.End K V₂) v₂ = v₂ from rfl,
      hω₁ z v₁, hω₂ z v₂, hmatch, map_smul, LinearMap.smul_apply, map_smul]

/-! ### 6. Local unramified Satake parameters and spin Euler-factor coupling -/

/-- Unramified Satake parameter pair $(\alpha, \beta) \in (A^\times)^2$ for $\mathrm{GL}_2$. -/
structure GlTwoSatake (A : Type*) [CommRing A] where
  /-- First Satake parameter $\alpha \in A^\times$. -/
  alpha : Aˣ
  /-- Second Satake parameter $\beta \in A^\times$. -/
  beta : Aˣ

/-- Central character uniformizer value $\omega_p = \alpha \beta \in R^\times$. -/
def satakeCentral (s : GlTwoSatake R) : Rˣ := s.alpha * s.beta

/-- Unramified Hecke eigenvalue $a_p = \alpha + \beta \in R$. -/
def satakeHecke (s : GlTwoSatake R) : R := (s.alpha : R) + (s.beta : R)

/-- Degree-2 inverse Euler factor $(1 - \alpha X)(1 - \beta X) \in R[X]$. -/
noncomputable def satakePoly (s : GlTwoSatake R) : R[X] :=
  (1 - C (s.alpha : R) * X) * (1 - C (s.beta : R) * X)

/-- Expansion of `satakePoly s` via `satakeHecke s` and `satakeCentral s`. -/
theorem satakePoly_expand (s : GlTwoSatake R) :
    satakePoly s = 1 - C (satakeHecke s) * X + C (satakeCentral s : R) * X ^ 2 := by
  rw [satakePoly, satakeHecke, satakeCentral, Units.val_mul, map_add, map_mul]
  ring

/-- Four-tuple of Satake roots $(\gamma_1, \gamma_2, \gamma_3, \gamma_4) \in (A^\times)^4$. -/
structure SpinSatake (A : Type*) [CommRing A] where
  /-- First degree-4 Satake root $\gamma_1 \in A^\times$. -/
  gammaOne : Aˣ
  /-- Second degree-4 Satake root $\gamma_2 \in A^\times$. -/
  gammaTwo : Aˣ
  /-- Third degree-4 Satake root $\gamma_3 \in A^\times$. -/
  gammaThree : Aˣ
  /-- Fourth degree-4 Satake root $\gamma_4 \in A^\times$. -/
  gammaFour : Aˣ

/-- Similitude-normalized spin Satake lift $(\alpha_1, \beta_1, \alpha_2, \beta_2)$. -/
def robertsSpinLift (s₁ s₂ : GlTwoSatake R) : SpinSatake R :=
  ⟨s₁.alpha, s₁.beta, s₂.alpha, s₂.beta⟩

/-- Tensor-ratio $\mathrm{GSO}_4$ Satake 4-tuple of $\pi_1 \boxtimes \pi_2^\vee$. -/
def gsoFourSatake (s₁ s₂ : GlTwoSatake R) : SpinSatake R :=
  ⟨s₁.alpha * s₂.alpha⁻¹, s₁.alpha * s₂.beta⁻¹, s₁.beta * s₂.alpha⁻¹, s₁.beta * s₂.beta⁻¹⟩

/-- Degree-4 inverse spin Euler polynomial $\prod_{i=1}^4 (1 - \gamma_i X) \in R[X]$. -/
noncomputable def spinPoly (w : SpinSatake R) : R[X] :=
  (1 - C (w.gammaOne : R) * X) * (1 - C (w.gammaTwo : R) * X) *
    (1 - C (w.gammaThree : R) * X) * (1 - C (w.gammaFour : R) * X)

/-- Product $\gamma_1 \gamma_2 \gamma_3 \gamma_4 \in R^\times$ of a `SpinSatake` 4-tuple. -/
def spinProd (w : SpinSatake R) : Rˣ := w.gammaOne * w.gammaTwo * w.gammaThree * w.gammaFour

/-- Trace $\gamma_1 + \gamma_2 + \gamma_3 + \gamma_4 \in R$ of a `SpinSatake` 4-tuple. -/
def spinTrace (w : SpinSatake R) : R :=
  (w.gammaOne : R) + (w.gammaTwo : R) + (w.gammaThree : R) + (w.gammaFour : R)

/-- Twist of `s : GlTwoSatake R` by a scalar unit $z \in R^\times$: $(z \alpha, z \beta)$. -/
def scaleSatake (z : Rˣ) (s : GlTwoSatake R) : GlTwoSatake R := ⟨z * s.alpha, z * s.beta⟩

/-- **Yoshida–Roberts Unramified Spin Euler Factorization & $\mathrm{GSO}_4$ Reciprocity**. -/
theorem satake_spin_and_reciprocity (z : Rˣ) (s₁ s₂ : GlTwoSatake R)
    (hω : satakeCentral s₁ = satakeCentral s₂) :
    spinPoly (robertsSpinLift s₁ s₂) = satakePoly s₁ * satakePoly s₂ ∧
      gsoFourSatake (scaleSatake z s₁) (scaleSatake z s₂) = gsoFourSatake s₁ s₂ ∧
      (gsoFourSatake s₁ s₂).gammaOne * (gsoFourSatake s₁ s₂).gammaFour = 1 ∧
      spinProd (gsoFourSatake s₁ s₂) = 1 := by
  have hpair : ∀ a b c d : Rˣ, a * c = b * d → (a * b⁻¹) * (c * d⁻¹) = 1 := fun a b c d heq ↦ by
    calc (a * b⁻¹) * (c * d⁻¹) = (a * c) * (b * d)⁻¹ := by
          rw [mul_inv]
          simp only [mul_assoc, mul_left_comm]
      _ = 1 := by rw [heq, mul_inv_cancel]
  have h14 : (gsoFourSatake s₁ s₂).gammaOne * (gsoFourSatake s₁ s₂).gammaFour = 1 :=
    hpair s₁.alpha s₂.alpha s₁.beta s₂.beta hω
  have h23 : (gsoFourSatake s₁ s₂).gammaTwo * (gsoFourSatake s₁ s₂).gammaThree = 1 :=
    hpair s₁.alpha s₂.beta s₁.beta s₂.alpha (by
      change satakeCentral s₁ = s₂.beta * s₂.alpha
      rw [hω, satakeCentral, mul_comm])
  refine ⟨?_, ?_, h14, ?_⟩
  · simp only [spinPoly, robertsSpinLift, satakePoly]
    ring
  · have hcancel : ∀ a b : Rˣ, (z * a) * (z * b)⁻¹ = a * b⁻¹ := fun a b ↦ by
      rw [mul_inv]
      calc z * a * (z⁻¹ * b⁻¹) = (z * z⁻¹) * (a * b⁻¹) := by simp only [mul_assoc, mul_left_comm]
        _ = a * b⁻¹ := by rw [mul_inv_cancel, one_mul]
    simp only [gsoFourSatake, scaleSatake, hcancel]
  · unfold spinProd
    calc (gsoFourSatake s₁ s₂).gammaOne * (gsoFourSatake s₁ s₂).gammaTwo *
          (gsoFourSatake s₁ s₂).gammaThree * (gsoFourSatake s₁ s₂).gammaFour
        = ((gsoFourSatake s₁ s₂).gammaOne * (gsoFourSatake s₁ s₂).gammaFour) *
            ((gsoFourSatake s₁ s₂).gammaTwo * (gsoFourSatake s₁ s₂).gammaThree) := by
          simp only [mul_left_comm, mul_comm]
      _ = 1 := by rw [h14, h23, mul_one]

/-- Rankin–Selberg Hecke trace formula for `gsoFourSatake s₁ s₂`. -/
theorem spinTrace_gsoFourSatake (s₁ s₂ : GlTwoSatake R) :
    spinTrace (gsoFourSatake s₁ s₂) =
      satakeHecke s₁ * satakeHecke s₂ * (((satakeCentral s₂)⁻¹ : Rˣ) : R) := by
  have ha : ((s₂.alpha⁻¹ : Rˣ) : R) = (s₂.beta : R) * (((satakeCentral s₂)⁻¹ : Rˣ) : R) := by
    rw [satakeCentral, mul_inv, Units.val_mul, ← mul_assoc ((s₂.beta : R)),
      mul_comm (s₂.beta : R) ((s₂.alpha⁻¹ : Rˣ) : R), mul_assoc, Units.mul_inv, mul_one]
  have hb : ((s₂.beta⁻¹ : Rˣ) : R) = (s₂.alpha : R) * (((satakeCentral s₂)⁻¹ : Rˣ) : R) := by
    rw [satakeCentral, mul_inv, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  unfold spinTrace gsoFourSatake satakeHecke
  simp only [Units.val_mul, ha, hb]
  ring

/-! ### 7. Multi-prime / split / ramified ground realizations and sharpness counterexamples -/

/-- Hamilton quaternion similitude pair over $\mathbb{Q}$ ($b_1=1+i+j+k$, $b_2=1+i$, $\mu=2$). -/
def hamiltonPair : QuatSimPair ℚ (-1) (-1) where
  leftUnit := unitOfNorm ⟨1, 1, 1, 1⟩ (Units.mk0 4 (by norm_num)) (by norm_num [quatNorm_apply])
  rightUnit := unitOfNorm ⟨1, 1, 0, 0⟩ (Units.mk0 2 (by norm_num)) (by norm_num [quatNorm_apply])

/-- Ramified quaternion similitude pair over `ℍ[ℚ,-1,-3]` ($b_1=j+k$, $b_2=1+i$, $\mu=3$). -/
def ramifiedPair : QuatSimPair ℚ (-1) (-3) where
  leftUnit := unitOfNorm ⟨0, 0, 1, 1⟩ (Units.mk0 6 (by norm_num)) (by norm_num [quatNorm_apply])
  rightUnit := unitOfNorm ⟨1, 1, 0, 0⟩ (Units.mk0 2 (by norm_num)) (by norm_num [quatNorm_apply])

/-- Split quaternion similitude pair over $\mathbb{Z}/5\mathbb{Z}$ ($b_1=2+i$, $b_2=1+2j$). -/
def modFivePair : QuatSimPair (ZMod 5) 1 1 where
  leftUnit := unitOfNorm ⟨2, 1, 0, 0⟩ ⟨3, 2, by decide, by decide⟩ (by decide)
  rightUnit := unitOfNorm ⟨1, 0, 2, 0⟩ ⟨2, 3, by decide, by decide⟩ (by decide)

/-- Split quaternion similitude pair over $\mathbb{Z}/7\mathbb{Z}$ ($b_1=2+i$, $b_2=3+j$). -/
def modSevenPair : QuatSimPair (ZMod 7) 1 1 where
  leftUnit := unitOfNorm ⟨2, 1, 0, 0⟩ ⟨3, 5, by decide, by decide⟩ (by decide)
  rightUnit := unitOfNorm ⟨3, 0, 1, 0⟩ 1 (by decide)

/-- Companion field and multiplier verification for `hamiltonPair` and `ramifiedPair`. -/
theorem quatSimPair_rat_ground_specs :
    hamiltonPair.leftUnit.val = ⟨1, 1, 1, 1⟩ ∧ hamiltonPair.rightUnit.val = ⟨1, 1, 0, 0⟩ ∧
      (pairSimMult hamiltonPair : ℚ) = 2 ∧ (pairSimMult ramifiedPair : ℚ) = 3 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · norm_num [pairSimMult, hamiltonPair, val_simMult_eq, unitOfNorm, quatNorm_apply]
  · norm_num [pairSimMult, ramifiedPair, val_simMult_eq, unitOfNorm, quatNorm_apply]

/-- Companion field and multiplier specs for `ramifiedPair`, `modFivePair`, `modSevenPair`. -/
theorem quatSimPair_mod_ground_specs :
    ramifiedPair.leftUnit.val = ⟨0, 0, 1, 1⟩ ∧ ramifiedPair.rightUnit.val = ⟨1, 1, 0, 0⟩ ∧
      (pairSimMult modFivePair : ZMod 5) = 4 ∧ (pairSimMult modSevenPair : ZMod 7) = 3 :=
  ⟨rfl, rfl, by decide, by decide⟩

/-- Non-diagonal rational Siegel parabolic element in $\mathrm{GSp}_4(\mathbb{Q})$ ($\nu = 2$). -/
def siegelTwoRat : SiegelBlock ℚ where
  levi := {
    val := Matrix.of ![![1, 1], ![0, 2]]
    inv := Matrix.of ![![1, -(1 / 2 : ℚ)], ![0, (1 / 2 : ℚ)]]
    val_inv := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    inv_val := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two] }
  scale := Units.mk0 2 (by norm_num)
  symA := 1
  symB := 2
  symC := 3

/-- Non-diagonal rational Siegel parabolic element in $\mathrm{GSp}_4(\mathbb{Q})$ ($\nu = 3$). -/
def siegelThreeRat : SiegelBlock ℚ where
  levi := {
    val := Matrix.of ![![2, 1], ![1, 1]]
    inv := Matrix.of ![![1, -1], ![-1, 2]]
    val_inv := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    inv_val := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two] }
  scale := Units.mk0 3 (by norm_num)
  symA := 0
  symB := 1
  symC := 2

/-- Non-diagonal Siegel parabolic element over $\mathbb{Z}/7\mathbb{Z}$ ($\nu = 3$). -/
def siegelModSeven : SiegelBlock (ZMod 7) :=
  ⟨{ val := Matrix.of ![![1, 2], ![0, 1]], inv := Matrix.of ![![1, 5], ![0, 1]],
     val_inv := by decide, inv_val := by decide }, ⟨3, 5, by decide, by decide⟩, 1, 4, 2⟩

/-- Companion field and non-diagonality verification for `siegelTwoRat`. -/
theorem siegelTwoRat_field_specs :
    siegelTwoRat.levi.val 0 1 = 1 ∧ (siegelTwoRat.scale : ℚ) = 2 ∧
      siegelTwoRat.symA + siegelTwoRat.symB + siegelTwoRat.symC = 6 ∧
      siegelBlockMat siegelTwoRat 0 1 ≠ 0 := by
  refine ⟨rfl, rfl, by norm_num [siegelTwoRat], ?_⟩
  simp [siegelBlockMat, siegelTwoRat, siegelLevi, siegelTrans, symMatTwo, fourBlock,
    Matrix.mul_apply, Fin.sum_univ_four]

/-- Dual-pair matching verification across `ℚ` (Hamilton & ramified) and `ZMod 7`. -/
theorem siegelBlock_dual_fiber_specs :
    IsDualMatch hamiltonPair (siegelBlockMat siegelTwoRat) siegelTwoRat.scale ∧
      IsDualMatch ramifiedPair (siegelBlockMat siegelThreeRat) siegelThreeRat.scale ∧
      ((modSevenPair.leftUnit, modSevenPair.rightUnit),
        (siegelBlockUnit siegelModSeven, siegelModSeven.scale)) ∈
        dualSimSubgroup (1 : ZMod 7) 1 := by
  have hm1 : pairSimMult hamiltonPair = siegelTwoRat.scale :=
    Units.ext quatSimPair_rat_ground_specs.2.2.1
  have hm2 : pairSimMult ramifiedPair = siegelThreeRat.scale :=
    Units.ext quatSimPair_rat_ground_specs.2.2.2
  have hm7 : pairSimMult modSevenPair = siegelModSeven.scale :=
    Units.ext quatSimPair_mod_ground_specs.2.2.2
  exact ⟨⟨(siegelBlockMat_isSympSim siegelTwoRat).2.1, hm1⟩,
    ⟨(siegelBlockMat_isSympSim siegelThreeRat).2.1, hm2⟩,
    (mem_dualSimSubgroup_and_detEq modSevenPair siegelModSeven hm7 siegelModSeven.levi).1⟩

/-- Ground `normEqSubgroup` and proper-similitude realization over Hamilton quaternions. -/
theorem hamilton_normEq_and_proper_ground :
    IsProperSim (-1 : ℚ) (-1 : ℚ) (pairSimRho hamiltonPair : ℍ[ℚ,-1,-1] →ₗ[ℚ] ℍ[ℚ,-1,-1]) 2 ∧
      (hamiltonPair.rightUnit, unitOfNorm (⟨1, 0, 1, 0⟩ : ℍ[ℚ,-1,-1]) (Units.mk0 2 (by norm_num))
        (by norm_num [quatNorm_apply])) ∈ normEqSubgroup (-1 : ℚ) (-1 : ℚ) := by
  refine ⟨?_, ?_⟩
  · have hp := (det_simRho_and_proper hamiltonPair.leftUnit hamiltonPair.rightUnit
      hamiltonPair).2.2.2
    rwa [quatSimPair_rat_ground_specs.2.2.1] at hp
  · rw [normEqSubgroup, MonoidHom.mem_ker]
    apply Units.ext
    norm_num [simMultHom, val_simMult_eq, hamiltonPair, unitOfNorm, quatNorm_apply]

/-- First rational `GlTwoSatake` producer $(\alpha_1, \beta_1) = (2, 3)$ ($\omega_p = 6$). -/
def satakeRatOne : GlTwoSatake ℚ := ⟨Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)⟩

/-- Second rational `GlTwoSatake` producer $(\alpha_2, \beta_2) = (4, 3/2)$ ($\omega_p = 6$). -/
def satakeRatTwo : GlTwoSatake ℚ := ⟨Units.mk0 4 (by norm_num), Units.mk0 (3 / 2) (by norm_num)⟩

/-- Ground degree-4 spin Satake producer `(2, 3, 4, 3/2)` over $\mathbb{Q}$. -/
def spinLiftRat : SpinSatake ℚ := robertsSpinLift satakeRatOne satakeRatTwo

/-- Ground $\mathrm{GSO}_4$ Satake producer `(1/2, 4/3, 3/4, 2)` over $\mathbb{Q}$. -/
def gsoLiftRat : SpinSatake ℚ := gsoFourSatake satakeRatOne satakeRatTwo

/-- Companion field, central-character, and Hecke specs for `satakeRatOne` and `satakeRatTwo`. -/
theorem satakeRat_field_and_hecke_specs :
    (satakeRatOne.alpha : ℚ) = 2 ∧ (satakeRatOne.beta : ℚ) = 3 ∧
      satakeCentral satakeRatOne = satakeCentral satakeRatTwo ∧
      satakeHecke satakeRatTwo = 11 / 2 := by
  refine ⟨rfl, rfl, Units.ext (by norm_num [satakeCentral, satakeRatOne, satakeRatTwo]),
    by norm_num [satakeHecke, satakeRatTwo]⟩

/-- Companion field and product verification for all four `SpinSatake` roots of `spinLiftRat`. -/
theorem spinSatake_rat_ground_specs :
    (spinLiftRat.gammaOne : ℚ) = 2 ∧
      (spinLiftRat.gammaTwo : ℚ) + (spinLiftRat.gammaThree : ℚ) = 7 ∧
      (spinLiftRat.gammaFour : ℚ) = 3 / 2 ∧ (spinProd spinLiftRat : ℚ) = 36 := by
  refine ⟨rfl, by norm_num [spinLiftRat, robertsSpinLift, satakeRatOne, satakeRatTwo], rfl, ?_⟩
  simp only [spinProd, spinLiftRat, robertsSpinLift, satakeRatOne, satakeRatTwo,
    Units.val_mul, Units.val_mk0]
  norm_num

/-- Companion product and Rankin–Selberg trace verification for `gsoLiftRat`. -/
theorem gsoSatake_rat_ground_specs :
    (gsoLiftRat.gammaOne : ℚ) = 1 / 2 ∧ (gsoLiftRat.gammaFour : ℚ) = 2 ∧
      spinProd gsoLiftRat = 1 ∧ spinTrace gsoLiftRat = 55 / 12 := by
  refine ⟨by norm_num [gsoLiftRat, gsoFourSatake, satakeRatOne, satakeRatTwo],
    by norm_num [gsoLiftRat, gsoFourSatake, satakeRatOne, satakeRatTwo],
    (satake_spin_and_reciprocity 1 satakeRatOne satakeRatTwo
      satakeRat_field_and_hecke_specs.2.2.1).2.2.2, ?_⟩
  rw [gsoLiftRat, spinTrace_gsoFourSatake]
  norm_num [satakeHecke, satakeCentral, satakeRatOne, satakeRatTwo]

/-- **Sharpness Counterexample 1 ($\omega_1(2) \neq \omega_2(2)$ mod $5$)**: mismatched central
characters on `ℍ[ZMod 5,1,1]` force $\Phi = 0$, while `quatPair 1 1` survives when matched. -/
theorem sharpness_central_char_mismatch_mod_five :
    let u₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    let π₁ := ((simRhoHom (1 : ZMod 5) 1).comp (MonoidHom.inl _ _)).comp (centralUnit 1 1)
    let π₂ := ((simRhoHom (1 : ZMod 5) 1).comp (MonoidHom.inr _ _)).comp (centralUnit 1 1)
    let ω₁ : (ZMod 5)ˣ →* (ZMod 5)ˣ := MonoidHom.id (ZMod 5)ˣ
    let ω₂ : (ZMod 5)ˣ →* (ZMod 5)ˣ :=
      { toFun := fun z ↦ z⁻¹
        map_one' := inv_one
        map_mul' := fun a b ↦ by rw [mul_inv_rev, mul_comm] }
    ω₁ u₂ ≠ ω₂ u₂ ∧
      (∀ Φ : ℍ[ZMod 5,1,1] →ₗ[ZMod 5] ℍ[ZMod 5,1,1] →ₗ[ZMod 5] ZMod 5,
        IsCentralInv π₁ π₂ Φ → Φ = 0) ∧
      (quatPair (1 : ZMod 5) 1 ≠ 0 ∧ IsCentralInv π₁ π₁ (quatPair (1 : ZMod 5) 1)) := by
  let instPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro u₂ π₁ π₂ ω₁ ω₂
  have hne_u2 : ω₁ u₂ ≠ ω₂ u₂ := by decide
  have hne : ω₁ ≠ ω₂ := fun h ↦ hne_u2 (congrFun (congrArg DFunLike.coe h) u₂)
  have hact₁ : ∀ z (v : ℍ[ZMod 5,1,1]), (π₁ z).val v = (ω₁ z : ZMod 5) • v := fun z v ↦ by
    change simRho (centralUnit 1 1 z) 1 v = (z : ZMod 5) • v
    rw [simRho_apply, inv_one, Units.val_one, mul_one]
    exact QuaternionAlgebra.coe_mul_eq_smul (z : ZMod 5) v
  have hact₂ : ∀ z (v : ℍ[ZMod 5,1,1]), (π₂ z).val v = (ω₂ z : ZMod 5) • v := fun z v ↦ by
    change simRho 1 (centralUnit 1 1 z) v = ((z⁻¹ : (ZMod 5)ˣ) : ZMod 5) • v
    rw [simRho_apply, Units.val_one, one_mul, ← map_inv (centralUnit (1 : ZMod 5) 1) z]
    change v * (((z⁻¹ : (ZMod 5)ˣ) : ZMod 5) : ℍ[ZMod 5,1,1]) = ((z⁻¹ : (ZMod 5)ˣ) : ZMod 5) • v
    rw [← QuaternionAlgebra.coe_commutes, QuaternionAlgebra.coe_mul_eq_smul]
  refine ⟨hne_u2, fun Φ hΦ ↦ (roberts_central_char_obstruction π₁ π₂ ω₁ ω₂ hact₁ hact₂ Φ).2
    hne hΦ, fun h0 ↦ ?_, fun z u v ↦ ?_⟩
  · have h11 : quatPair (1 : ZMod 5) 1 1 1 = 0 := LinearMap.congr_fun (LinearMap.congr_fun h0 1) 1
    rw [(quatPair_coords_symm_polar (1 : ZMod 5) 1 1 1).2.2.1, map_one, mul_one] at h11
    exact absurd h11 (by decide)
  · rw [(roberts_central_char_obstruction π₁ π₁ ω₁ ω₁ hact₁ hact₁ (quatPair 1 1)).1 z u v,
      mul_inv_cancel, Units.val_one, one_smul]

/-- **Sharpness Counterexample 2**: conjugation lies in $\mathrm{GO} \setminus \mathrm{GSO}$. -/
theorem sharpness_improper_conjugation_not_simRho :
    IsQuatSim (-1 : ℚ) (-1 : ℚ) (quatConjLin (-1 : ℚ) (-1 : ℚ) : ℍ[ℚ,-1,-1] →ₗ[ℚ] ℍ[ℚ,-1,-1]) 1 ∧
      ¬ IsProperSim (-1 : ℚ) (-1 : ℚ)
        (quatConjLin (-1 : ℚ) (-1 : ℚ) : ℍ[ℚ,-1,-1] →ₗ[ℚ] ℍ[ℚ,-1,-1]) 1 ∧
      ∀ b₁ b₂ : ℍ[ℚ,-1,-1]ˣ, quatConjLin (-1 : ℚ) (-1 : ℚ) ≠ simRho b₁ b₂ := by
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun hprop ↦ ?_, fun b₁ b₂ heq ↦ ?_⟩
  · change quatTrace (-1) (-1) (star x * star (star y)) = 1 * quatTrace (-1) (-1) (x * star y)
    rw [one_mul, star_star, ← star_star (star x * y), star_mul, star_star,
      (quatTrace_coe_and_star (-1) (-1) 0 _).2.1, (quatTrace_mul_comm (-1) (-1) (star y) x 0).1]
  · change quatNorm (-1) (-1) (star x) = 1 * quatNorm (-1) (-1) x
    rw [one_mul, (quatNorm_mul_and_star (-1) (-1) 0 x x).2.1]
  · have hdet := hprop.2
    rw [(det_quatConjLin (-1 : ℚ) (-1 : ℚ) 0 0).2.2] at hdet
    norm_num at hdet
  · have h1 : quatNorm (-1 : ℚ) (-1 : ℚ) (quatConjLin (-1 : ℚ) (-1 : ℚ) 1) =
        quatNorm (-1 : ℚ) (-1 : ℚ) (simRho b₁ b₂ 1) := by rw [heq]
    change quatNorm (-1 : ℚ) (-1 : ℚ) (star 1) = quatNorm (-1 : ℚ) (-1 : ℚ) (simRho b₁ b₂ 1) at h1
    rw [star_one, (simRho_norm_and_pair b₁ b₂ 1 0).1, map_one, mul_one] at h1
    have hdet1 : LinearMap.det (quatConjLin (-1 : ℚ) (-1 : ℚ) : ℍ[ℚ,-1,-1] →ₗ[ℚ] ℍ[ℚ,-1,-1]) =
        LinearMap.det (simRho b₁ b₂ : ℍ[ℚ,-1,-1] →ₗ[ℚ] ℍ[ℚ,-1,-1]) := by rw [heq]
    rw [(det_quatConjLin (-1 : ℚ) (-1 : ℚ) 0 0).2.2,
      (det_simRho_and_proper b₁ b₂ hamiltonPair).1, ← h1] at hdet1
    norm_num at hdet1

/-- **Sharpness Counterexample 3 (Similitude Fiber Mismatch $\mu(h) = 2 \neq 3 = \nu(g)$)**. -/
theorem sharpness_similitude_fiber_mismatch :
    IsProperSim (-1 : ℚ) (-1 : ℚ) (pairSimRho hamiltonPair : ℍ[ℚ,-1,-1] →ₗ[ℚ] ℍ[ℚ,-1,-1]) 2 ∧
      IsSympSim (siegelBlockMat siegelThreeRat) 3 ∧
      ¬ IsDualMatch hamiltonPair (siegelBlockMat siegelThreeRat) siegelThreeRat.scale ∧
      ((hamiltonPair.leftUnit, hamiltonPair.rightUnit),
        (siegelBlockUnit siegelThreeRat, siegelThreeRat.scale)) ∉
        dualSimSubgroup (-1 : ℚ) (-1) := by
  have hne : pairSimMult hamiltonPair ≠ siegelThreeRat.scale := fun h ↦ by
    have hv : (pairSimMult hamiltonPair : ℚ) = (siegelThreeRat.scale : ℚ) := congrArg Units.val h
    rw [quatSimPair_rat_ground_specs.2.2.1] at hv
    norm_num [siegelThreeRat] at hv
  exact ⟨hamilton_normEq_and_proper_ground.1, (siegelBlockMat_isSympSim siegelThreeRat).2.1,
    fun hm ↦ hne hm.2, fun hm ↦ hne hm.2⟩

/-- Nonzero nilpotent generator $i = \langle 0, 1, 0, 0\rangle \in \mathbb{H}[\mathbb{Q},0,-1]$. -/
def degRadQuat : ℍ[ℚ,0,-1] := ⟨0, 1, 0, 0⟩

/-- **Sharpness Counterexample 4 (Degenerate $c_1 = 0$ Radical Breaking Nondegeneracy)**. -/
theorem sharpness_degenerate_c1_zero_radical :
    degRadQuat ≠ 0 ∧ degRadQuat ^ 2 = 0 ∧
      (∀ y : ℍ[ℚ,0,-1], quatPair 0 (-1) degRadQuat y = 0) ∧
      (quatGramMat (0 : ℚ) (-1 : ℚ)).det = 0 := by
  refine ⟨fun h0 ↦ by simpa [degRadQuat] using congrArg QuaternionAlgebra.imI h0, ?_, fun y ↦ ?_,
    ?_⟩
  · ext
    all_goals simp [degRadQuat, sq]
  · rw [(quatPair_coords_symm_polar 0 (-1) degRadQuat y).1]
    simp [degRadQuat]
  · rw [(det_quatGramMat (0 : ℚ) (-1 : ℚ)).2]
    norm_num

end NumberTheory.Automorphic.SimilitudeGsoFour
