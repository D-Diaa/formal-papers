module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local-Global Weil-Deligne Compatibility for Cohomological GSp(4) Representations

Algebraic, representation-theoretic, and polynomial foundations of local-global compatibility at
finite primes $p \neq \ell$ for $4$-dimensional symplectic Galois representations attached to
globally generic cohomological cuspidal representations $\pi$ ($3 \le k_2 \le k_1$), after Mok
(2014), Sorensen (2010), Jorza (2012), Gan--Takeda (2011), and Roberts--Schmidt (2007).
-/

@[expose] public section

open Matrix Polynomial

namespace NumberTheory.Automorphic.UnramifCompatG4

/-! ### 1. Symplectic Form, General Symplectic Similitudes, and Contragredient Conjugation -/

/-- Four-coordinate vector constructor on `Fin 4` with definitional coordinate evaluation. -/
def vec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

/-- Coordinate projections of `vec4` at $0, 1, 2, 3$. -/
theorem vec4_coords {α : Type*} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 0 = a0 ∧
    vec4 a0 a1 a2 a3 1 = a1 ∧ vec4 a0 a1 a2 a3 2 = a2 ∧ vec4 a0 a1 a2 a3 3 = a3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem vec4_ext {α : Type*} {u v : Fin 4 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v :=
  funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
private theorem mat4_ext {α : Type*} {A B : Matrix (Fin 4) (Fin 4) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3)
    (h30 : A 3 0 = B 3 0) (h31 : A 3 1 = B 3 1) (h32 : A 3 2 = B 3 2) (h33 : A 3 3 = B 3 3) :
    A = B := Matrix.ext fun
  | ⟨0, _⟩ => fun | ⟨0, _⟩ => h00 | ⟨1, _⟩ => h01 | ⟨2, _⟩ => h02 | ⟨3, _⟩ => h03
  | ⟨1, _⟩ => fun | ⟨0, _⟩ => h10 | ⟨1, _⟩ => h11 | ⟨2, _⟩ => h12 | ⟨3, _⟩ => h13
  | ⟨2, _⟩ => fun | ⟨0, _⟩ => h20 | ⟨1, _⟩ => h21 | ⟨2, _⟩ => h22 | ⟨3, _⟩ => h23
  | ⟨3, _⟩ => fun | ⟨0, _⟩ => h30 | ⟨1, _⟩ => h31 | ⟨2, _⟩ => h32 | ⟨3, _⟩ => h33
private theorem mat4_of_ext {α : Type*}
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 : α}
    (h00 : a00 = b00) (h01 : a01 = b01) (h02 : a02 = b02) (h03 : a03 = b03) (h10 : a10 = b10)
    (h11 : a11 = b11) (h12 : a12 = b12) (h13 : a13 = b13) (h20 : a20 = b20) (h21 : a21 = b21)
    (h22 : a22 = b22) (h23 : a23 = b23) (h30 : a30 = b30) (h31 : a31 = b31) (h32 : a32 = b32)
    (h33 : a33 = b33) :
    Matrix.of (vec4 (vec4 a00 a01 a02 a03) (vec4 a10 a11 a12 a13)
      (vec4 a20 a21 a22 a23) (vec4 a30 a31 a32 a33)) = Matrix.of (vec4 (vec4 b00 b01 b02 b03)
      (vec4 b10 b11 b12 b13) (vec4 b20 b21 b22 b23) (vec4 b30 b31 b32 b33)) :=
  mat4_ext h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
private theorem mul4_apply {K : Type*} [CommRing K] (A B : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
private theorem mulVec4_apply {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → K) (i : Fin 4) :
    A.mulVec v i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
private theorem vec4_mat_transpose {α : Type*}
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : α) :
    (Matrix.of (vec4 (vec4 a00 a01 a02 a03) (vec4 a10 a11 a12 a13)
      (vec4 a20 a21 a22 a23) (vec4 a30 a31 a32 a33)))ᵀ = Matrix.of (vec4 (vec4 a00 a10 a20 a30)
      (vec4 a01 a11 a21 a31) (vec4 a02 a12 a22 a32) (vec4 a03 a13 a23 a33)) :=
  mat4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem diagonal_eq_vec4 {K : Type*} [Zero K] (d : Fin 4 → K) : Matrix.diagonal d =
    Matrix.of (vec4 (vec4 (d 0) 0 0 0) (vec4 0 (d 1) 0 0) (vec4 0 0 (d 2) 0) (vec4 0 0 0 (d 3))) :=
  mat4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem zero_eq_mat4 (K : Type*) [Zero K] : (0 : Matrix (Fin 4) (Fin 4) K) =
    Matrix.of (vec4 (vec4 0 0 0 0) (vec4 0 0 0 0) (vec4 0 0 0 0) (vec4 0 0 0 0)) :=
  mat4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem vec4_mat_add {K : Type*} [Add K]
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 : K) :
    Matrix.of (vec4 (vec4 a00 a01 a02 a03) (vec4 a10 a11 a12 a13)
        (vec4 a20 a21 a22 a23) (vec4 a30 a31 a32 a33)) + Matrix.of (vec4 (vec4 b00 b01 b02 b03)
        (vec4 b10 b11 b12 b13) (vec4 b20 b21 b22 b23) (vec4 b30 b31 b32 b33)) =
      Matrix.of (vec4 (vec4 (a00 + b00) (a01 + b01) (a02 + b02) (a03 + b03))
        (vec4 (a10 + b10) (a11 + b11) (a12 + b12) (a13 + b13))
        (vec4 (a20 + b20) (a21 + b21) (a22 + b22) (a23 + b23))
        (vec4 (a30 + b30) (a31 + b31) (a32 + b32) (a33 + b33))) :=
  mat4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem vec4_mat_smul {K : Type*} [CommRing K] (c : K)
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : K) :
    c • Matrix.of (vec4 (vec4 a00 a01 a02 a03) (vec4 a10 a11 a12 a13)
        (vec4 a20 a21 a22 a23) (vec4 a30 a31 a32 a33)) =
      Matrix.of (vec4 (vec4 (c * a00) (c * a01) (c * a02) (c * a03))
        (vec4 (c * a10) (c * a11) (c * a12) (c * a13))
        (vec4 (c * a20) (c * a21) (c * a22) (c * a23))
        (vec4 (c * a30) (c * a31) (c * a32) (c * a33))) :=
  mat4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem vec4_mat_mul {K : Type*} [CommRing K]
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33 : K) :
    Matrix.of (vec4 (vec4 a00 a01 a02 a03) (vec4 a10 a11 a12 a13)
        (vec4 a20 a21 a22 a23) (vec4 a30 a31 a32 a33)) * Matrix.of (vec4 (vec4 b00 b01 b02 b03)
        (vec4 b10 b11 b12 b13) (vec4 b20 b21 b22 b23) (vec4 b30 b31 b32 b33)) =
      Matrix.of (vec4
        (vec4 (a00 * b00 + a01 * b10 + a02 * b20 + a03 * b30)
          (a00 * b01 + a01 * b11 + a02 * b21 + a03 * b31)
          (a00 * b02 + a01 * b12 + a02 * b22 + a03 * b32)
          (a00 * b03 + a01 * b13 + a02 * b23 + a03 * b33))
        (vec4 (a10 * b00 + a11 * b10 + a12 * b20 + a13 * b30)
          (a10 * b01 + a11 * b11 + a12 * b21 + a13 * b31)
          (a10 * b02 + a11 * b12 + a12 * b22 + a13 * b32)
          (a10 * b03 + a11 * b13 + a12 * b23 + a13 * b33))
        (vec4 (a20 * b00 + a21 * b10 + a22 * b20 + a23 * b30)
          (a20 * b01 + a21 * b11 + a22 * b21 + a23 * b31)
          (a20 * b02 + a21 * b12 + a22 * b22 + a23 * b32)
          (a20 * b03 + a21 * b13 + a22 * b23 + a23 * b33))
        (vec4 (a30 * b00 + a31 * b10 + a32 * b20 + a33 * b30)
          (a30 * b01 + a31 * b11 + a32 * b21 + a33 * b31)
          (a30 * b02 + a31 * b12 + a32 * b22 + a33 * b32)
          (a30 * b03 + a31 * b13 + a32 * b23 + a33 * b33))) :=
  mat4_ext (mul4_apply _ _ 0 0) (mul4_apply _ _ 0 1) (mul4_apply _ _ 0 2) (mul4_apply _ _ 0 3)
    (mul4_apply _ _ 1 0) (mul4_apply _ _ 1 1) (mul4_apply _ _ 1 2) (mul4_apply _ _ 1 3)
    (mul4_apply _ _ 2 0) (mul4_apply _ _ 2 1) (mul4_apply _ _ 2 2) (mul4_apply _ _ 2 3)
    (mul4_apply _ _ 3 0) (mul4_apply _ _ 3 1) (mul4_apply _ _ 3 2) (mul4_apply _ _ 3 3)

/-- Standard $4 \times 4$ anti-diagonal skew-symmetric symplectic form $J_4$. -/
def sympForm4 (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of (vec4 (vec4 0 0 0 1) (vec4 0 0 1 0) (vec4 0 (-1) 0 0) (vec4 (-1) 0 0 0))

/-- Skew-symmetry $J_4^T = -J_4$ of the standard $4 \times 4$ symplectic form. -/
@[scoped simp] theorem sympForm4_transpose (K : Type*) [CommRing K] :
    (sympForm4 K)ᵀ = -sympForm4 K :=
  mat4_ext neg_zero.symm neg_zero.symm neg_zero.symm rfl neg_zero.symm neg_zero.symm rfl
    neg_zero.symm neg_zero.symm (neg_neg 1).symm neg_zero.symm neg_zero.symm
    (neg_neg 1).symm neg_zero.symm neg_zero.symm neg_zero.symm

/-- Complex-structure square identity $J_4^2 = -I_4$ of the $4 \times 4$ symplectic form. -/
@[scoped simp] theorem sympForm4_sq (K : Type*) [CommRing K] :
    sympForm4 K * sympForm4 K = -(1 : Matrix (Fin 4) (Fin 4) K) := by
  have hneg1 : -(1 : Matrix (Fin 4) (Fin 4) K) = Matrix.of
      (vec4 (vec4 (-1) 0 0 0) (vec4 0 (-1) 0 0) (vec4 0 0 (-1) 0) (vec4 0 0 0 (-1))) :=
    mat4_ext rfl neg_zero neg_zero neg_zero neg_zero rfl neg_zero neg_zero
      neg_zero neg_zero rfl neg_zero neg_zero neg_zero neg_zero rfl
  rw [hneg1, sympForm4, vec4_mat_mul]
  exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Exact unit determinant $\det(J_4) = 1$ over every commutative ring. -/
@[scoped simp] theorem det_sympForm4 (K : Type*) [CommRing K] : (sympForm4 K).det = 1 := by
  have hmap : (Int.castRingHom K).mapMatrix (sympForm4 ℤ) = sympForm4 K :=
    mat4_ext Int.cast_zero Int.cast_zero Int.cast_zero Int.cast_one Int.cast_zero Int.cast_zero
      Int.cast_one Int.cast_zero Int.cast_zero (by norm_num : ((-1 : ℤ) : K) = -1) Int.cast_zero
      Int.cast_zero (by norm_num : ((-1 : ℤ) : K) = -1) Int.cast_zero Int.cast_zero Int.cast_zero
  have hz : (sympForm4 ℤ).det = 1 := by decide
  rw [← hmap, ← RingHom.map_det, hz, map_one]

/-- Nonsingular matrix inverse $J_4^{-1} = -J_4$ over every commutative ring. -/
@[scoped simp] theorem sympForm4_inv (K : Type*) [CommRing K] : (sympForm4 K)⁻¹ = -sympForm4 K :=
  Matrix.inv_eq_right_inv (by rw [mul_neg, sympForm4_sq, neg_neg])

/-- General symplectic similitude relation $g^T J_4 g = \mu J_4$ defining $\mathrm{GSp}_4$. -/
def IsSymplecticSimil {K : Type*} [CommRing K]
    (g : Matrix (Fin 4) (Fin 4) K) (μ : K) : Prop := gᵀ * sympForm4 K * g = μ • sympForm4 K

/-- Closure of $\mathrm{GSp}_4$ similitudes under multiplication: $\mu(g h) = \mu(g)\mu(h)$. -/
theorem isSymplecticSimil_mul {K : Type*} [CommRing K] {g h : Matrix (Fin 4) (Fin 4) K} {μ ν : K}
    (hg : IsSymplecticSimil g μ) (hh : IsSymplecticSimil h ν) :
    IsSymplecticSimil (g * h) (μ * ν) := by
  unfold IsSymplecticSimil at hg hh ⊢
  rw [Matrix.transpose_mul, show hᵀ * gᵀ * sympForm4 K * (g * h) =
    hᵀ * (gᵀ * sympForm4 K * g) * h by simp only [Matrix.mul_assoc],
    hg, mul_smul_comm, smul_mul_assoc, hh, smul_smul]

/-- Universal determinant identity $\det(g)^2 = \mu^4$ and unit-determinant consequence. -/
theorem det_of_symplecticSimil {K : Type*} [CommRing K] {g : Matrix (Fin 4) (Fin 4) K} {μ : K}
    (hg : IsSymplecticSimil g μ) : g.det ^ 2 = μ ^ 4 ∧ (IsUnit μ → IsUnit g.det) := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_sympForm4, mul_one,
    Matrix.det_smul, Fintype.card_fin, det_sympForm4, mul_one, ← sq] at hdet
  exact ⟨hdet, fun hμ => isUnit_of_mul_isUnit_left (sq g.det ▸ hdet.symm ▸ hμ.pow 4)⟩

/-- Diagonal symplectic similitude criterion and $\det(\mathrm{diag}(d)) = \mu^2$. -/
theorem diag_symplecticSimil_iff_and_det {K : Type*} [CommRing K] (d : Fin 4 → K) (μ : K) :
    (IsSymplecticSimil (Matrix.diagonal d) μ ↔ d 0 * d 3 = μ ∧ d 1 * d 2 = μ) ∧
      (d 0 * d 3 = μ ∧ d 1 * d 2 = μ → (Matrix.diagonal d).det = μ ^ 2) := by
  have hprod : (Matrix.diagonal d)ᵀ * sympForm4 K * Matrix.diagonal d = Matrix.of
      (vec4 (vec4 0 0 0 (d 0 * d 3)) (vec4 0 0 (d 1 * d 2) 0)
        (vec4 0 (-(d 1 * d 2)) 0 0) (vec4 (-(d 0 * d 3)) 0 0 0)) := by
    rw [Matrix.diagonal_transpose, diagonal_eq_vec4, sympForm4, vec4_mat_mul, vec4_mat_mul]
    exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  refine ⟨⟨fun h => ⟨(congrArg (fun M => M 0 3) (hprod.symm.trans h)).trans (mul_one μ),
    (congrArg (fun M => M 1 2) (hprod.symm.trans h)).trans (mul_one μ)⟩, fun ⟨h03, h12⟩ => ?_⟩,
    fun ⟨h03, h12⟩ => ?_⟩
  · unfold IsSymplecticSimil
    rw [hprod, h03, h12, sympForm4, vec4_mat_smul]
    exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    linear_combination (d 1 * d 2) * h03 + μ * h12

/-- Contragredient-similitude conjugation $J_4^{-1} (g^T)^{-1} J_4 = \mu^{-1} g$ over a field. -/
theorem contragredient_conj_simil {K : Type*} [Field K] (g : Matrix (Fin 4) (Fin 4) K) (μ : K)
    (hsim : IsSymplecticSimil g μ) (hg : IsUnit g.det) (hμ : μ ≠ 0) :
    (sympForm4 K)⁻¹ * (gᵀ)⁻¹ * sympForm4 K = μ⁻¹ • g := by
  have hgT : IsUnit gᵀ.det := by rwa [Matrix.det_transpose]
  have hJ : IsUnit (sympForm4 K).det := (det_sympForm4 K).symm ▸ isUnit_one
  have h1 : sympForm4 K * g = (gᵀ)⁻¹ * (μ • sympForm4 K) := by
    rw [← hsim, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left gᵀ (sympForm4 K * g) hgT]
  have h2 : g = μ • ((sympForm4 K)⁻¹ * (gᵀ)⁻¹ * sympForm4 K) := by
    calc
      g = (sympForm4 K)⁻¹ * (sympForm4 K * g) :=
        (Matrix.nonsing_inv_mul_cancel_left (sympForm4 K) g hJ).symm
      _ = μ • ((sympForm4 K)⁻¹ * (gᵀ)⁻¹ * sympForm4 K) := by
        rw [h1, mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc]
  calc
    (sympForm4 K)⁻¹ * (gᵀ)⁻¹ * sympForm4 K
        = μ⁻¹ • (μ • ((sympForm4 K)⁻¹ * (gᵀ)⁻¹ * sympForm4 K)) := (inv_smul_smul₀ hμ _).symm
    _ = μ⁻¹ • g := by rw [← h2]

/-- Upper-right unipotent symplectic transvection $T(c) = I_4 + c E_{0, 3} \in \mathrm{Sp}_4(K)$. -/
def sympTransvec {K : Type*} [CommRing K] (c : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of (vec4 (vec4 1 0 0 c) (vec4 0 1 0 0) (vec4 0 0 1 0) (vec4 0 0 0 1))

/-- Additivity $T(c_1) T(c_2) = T(c_1 + c_2)$ of upper-right symplectic transvections. -/
@[scoped simp] theorem sympTransvec_mul {K : Type*} [CommRing K] (c₁ c₂ : K) :
    sympTransvec c₁ * sympTransvec c₂ = sympTransvec (c₁ + c₂) := by
  rw [sympTransvec, sympTransvec, sympTransvec, vec4_mat_mul]
  exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Identity evaluation $T(0) = I_4$ of the symplectic transvection family. -/
@[scoped simp] theorem sympTransvec_zero (K : Type*) [CommRing K] : sympTransvec (0 : K) = 1 :=
  mat4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Every symplectic transvection $T(c)$ lies in $\mathrm{Sp}_4(K)$ (multiplier $\mu = 1$). -/
theorem isSymplecticSimil_sympTransvec {K : Type*} [CommRing K] (c : K) :
    IsSymplecticSimil (sympTransvec c) 1 := by
  unfold IsSymplecticSimil
  rw [one_smul, sympTransvec, vec4_mat_transpose, sympForm4, vec4_mat_mul, vec4_mat_mul]
  exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
private def transvecUnit {K : Type*} [CommRing K] (c : K) : (Matrix (Fin 4) (Fin 4) K)ˣ :=
  ⟨sympTransvec c, sympTransvec (-c), by rw [sympTransvec_mul, add_neg_cancel, sympTransvec_zero],
    by rw [sympTransvec_mul, neg_add_cancel, sympTransvec_zero]⟩

/-- Infinitesimal symplectic Lie algebra relation $N^T J_4 + J_4 N = 0$ ($\mathfrak{sp}_4(K)$). -/
def IsInfinitesimalSymp {K : Type*} [CommRing K] (N : Matrix (Fin 4) (Fin 4) K) : Prop :=
  Nᵀ * sympForm4 K + sympForm4 K * N = 0

/-- The zero matrix lies in $\mathfrak{sp}_4(K)$. -/
@[scoped simp] theorem isInfinitesimalSymp_zero (K : Type*) [CommRing K] :
    IsInfinitesimalSymp (0 : Matrix (Fin 4) (Fin 4) K) := by simp [IsInfinitesimalSymp]

/-! ### 2. Spinor Satake Parameters and the Degree-4 Spinor Euler Factor -/

/-- Unramified spinor Satake parameter $(\alpha_0, \alpha_1, \alpha_2) \in (K^\times)^3$. -/
structure SpinorSatake (K : Type*) [CommRing K] where
  /-- Base spinor root $\alpha_0 \in K^\times$. -/
  alpha0 : Kˣ
  /-- First Siegel root $\alpha_1 \in K^\times$. -/
  alpha1 : Kˣ
  /-- Second Klingen root $\alpha_2 \in K^\times$. -/
  alpha2 : Kˣ

/-- Componentwise extensionality for `SpinorSatake`. -/
theorem spinorSatake_ext {K : Type*} [CommRing K] {s₁ s₂ : SpinorSatake K}
    (h0 : s₁.alpha0 = s₂.alpha0) (h1 : s₁.alpha1 = s₂.alpha1) (h2 : s₁.alpha2 = s₂.alpha2) :
    s₁ = s₂ := match s₁, s₂, h0, h1, h2 with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

/-- First spinor Satake reciprocal root $\beta_1 = \alpha_0$. -/
def beta1 {K : Type*} [CommRing K] (s : SpinorSatake K) : K := (s.alpha0 : K)

/-- Second spinor Satake reciprocal root $\beta_2 = \alpha_0 \alpha_1$. -/
def beta2 {K : Type*} [CommRing K] (s : SpinorSatake K) : K := ((s.alpha0 * s.alpha1 : Kˣ) : K)

/-- Third spinor Satake reciprocal root $\beta_3 = \alpha_0 \alpha_2$. -/
def beta3 {K : Type*} [CommRing K] (s : SpinorSatake K) : K := ((s.alpha0 * s.alpha2 : Kˣ) : K)

/-- Fourth spinor Satake reciprocal root $\beta_4 = \alpha_0 \alpha_1 \alpha_2$. -/
def beta4 {K : Type*} [CommRing K] (s : SpinorSatake K) : K :=
  ((s.alpha0 * s.alpha1 * s.alpha2 : Kˣ) : K)

/-- Spinor similitude unit $\nu(s) = \alpha_0^2 \alpha_1 \alpha_2 \in K^\times$. -/
def spinorSimil {K : Type*} [CommRing K] (s : SpinorSatake K) : Kˣ :=
  s.alpha0 ^ 2 * s.alpha1 * s.alpha2

/-- Symplectic spinor root pairing, four-root product, and factored Satake sum. -/
theorem spinor_roots_pairing_and_sum {K : Type*} [CommRing K] (s : SpinorSatake K) :
    beta1 s * beta4 s = (spinorSimil s : K) ∧ beta2 s * beta3 s = (spinorSimil s : K) ∧
      beta1 s * beta2 s * beta3 s * beta4 s = (spinorSimil s : K) ^ 2 ∧ beta1 s + beta2 s +
      beta3 s + beta4 s = (s.alpha0 : K) * (1 + (s.alpha1 : K) + (s.alpha2 : K) +
        (s.alpha1 : K) * (s.alpha2 : K)) := by
  simp only [beta1, beta2, beta3, beta4, spinorSimil, Units.val_mul, Units.val_pow_eq_pow_val]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Semisimple Satake Frobenius matrix $\mathrm{diag}(\beta_1, \beta_2, \beta_3, \beta_4)$. -/
def satakeDiag {K : Type*} [CommRing K] (s : SpinorSatake K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal (vec4 (beta1 s) (beta2 s) (beta3 s) (beta4 s))

/-- Similitude relation, determinant $\nu(s)^2$, and factored trace of `satakeDiag`. -/
theorem satakeDiag_simil_det_trace {K : Type*} [CommRing K] (s : SpinorSatake K) :
    IsSymplecticSimil (satakeDiag s) (spinorSimil s : K) ∧
      (satakeDiag s).det = (spinorSimil s : K) ^ 2 ∧ (satakeDiag s).trace = (s.alpha0 : K) *
        (1 + (s.alpha1 : K) + (s.alpha2 : K) + (s.alpha1 : K) * (s.alpha2 : K)) := by
  obtain ⟨h14, h23, _, hsum⟩ := spinor_roots_pairing_and_sum s
  have hdiag := diag_symplecticSimil_iff_and_det
    (vec4 (beta1 s) (beta2 s) (beta3 s) (beta4 s)) (spinorSimil s : K)
  refine ⟨hdiag.1.mpr ⟨h14, h23⟩, hdiag.2 ⟨h14, h23⟩, ?_⟩
  rwa [satakeDiag, Matrix.trace_diagonal, Fin.sum_univ_four]

/-- Degree-$4$ spinor Euler polynomial $Q_s(X) = \prod_{i=1}^4 (1 - \beta_i(s) X) \in K[X]$. -/
noncomputable def spinorEuler {K : Type*} [CommRing K] (s : SpinorSatake K) : K[X] :=
  (1 - C (beta1 s) * X) * (1 - C (beta2 s) * X) * (1 - C (beta3 s) * X) * (1 - C (beta4 s) * X)

/-- Constant-term normalization $Q_{\pi, p}(0) = 1$ of the spinor Euler factor. -/
@[scoped simp] theorem spinorEuler_eval_zero {K : Type*} [CommRing K] (s : SpinorSatake K) :
    (spinorEuler s).eval 0 = 1 := by simp [spinorEuler]

/-- Reverse characteristic polynomial identity $\det(I_4 - X\,\mathrm{satakeDiag}(s)) = Q_s(X)$. -/
theorem charpolyRev_satakeDiag {K : Type*} [CommRing K] (s : SpinorSatake K) :
    (satakeDiag s).charpolyRev = spinorEuler s ∧
      (1 - (X : K[X]) • (satakeDiag s).map C).det = spinorEuler s :=
  let hrev := (Matrix.charpolyRev_diagonal _).trans (Fin.prod_univ_four _)
  ⟨hrev, hrev⟩

/-! ### 3. Dihedral Weyl Group W(GSp(4)) and Regular Cohomological Weight Pairing -/

/-- Simple reflection $s_1 \in W(\mathrm{GSp}_4)$ swapping $\alpha_1 \leftrightarrow \alpha_2$. -/
def weylSwap {K : Type*} [CommRing K] (s : SpinorSatake K) : SpinorSatake K :=
  ⟨s.alpha0, s.alpha2, s.alpha1⟩

/-- Simple reflection $s_2 \in W(\mathrm{GSp}_4)$ inverting $\alpha_1$ against $\alpha_0$. -/
def weylInv1 {K : Type*} [CommRing K] (s : SpinorSatake K) : SpinorSatake K :=
  ⟨s.alpha0 * s.alpha1, s.alpha1⁻¹, s.alpha2⟩

/-- Longest element $w_0 = (s_1 s_2)^2 \in W(\mathrm{GSp}_4)$ reversing all four spinor roots. -/
def weylLongest {K : Type*} [CommRing K] (s : SpinorSatake K) : SpinorSatake K :=
  ⟨s.alpha0 * s.alpha1 * s.alpha2, s.alpha1⁻¹, s.alpha2⁻¹⟩

/-- Enumeration of all $8$ elements of $W(\mathrm{GSp}_4) \cong D_4$ acting on `SpinorSatake K`. -/
def weylAct {K : Type*} [CommRing K] (w : Fin 8) (s : SpinorSatake K) : SpinorSatake K :=
  match w with
  | ⟨0, _⟩ => s | ⟨1, _⟩ => weylSwap s | ⟨2, _⟩ => weylInv1 s | ⟨3, _⟩ => weylSwap (weylInv1 s)
  | ⟨4, _⟩ => weylInv1 (weylSwap s) | ⟨5, _⟩ => weylSwap (weylInv1 (weylSwap s))
  | ⟨6, _⟩ => weylLongest s | ⟨7, _⟩ => weylSwap (weylLongest s)

/-- Involution law $s_1^2 = \mathrm{id}$ on `SpinorSatake`. -/
@[scoped simp] theorem weylSwap_invol {K : Type*} [CommRing K] (s : SpinorSatake K) :
    weylSwap (weylSwap s) = s := match s with | ⟨_, _, _⟩ => rfl

/-- Involution law $s_2^2 = \mathrm{id}$ on `SpinorSatake`. -/
@[scoped simp] theorem weylInv1_invol {K : Type*} [CommRing K] (s : SpinorSatake K) :
    weylInv1 (weylInv1 s) = s := spinorSatake_ext (by simp [weylInv1]) (by simp [weylInv1]) rfl

/-- Coxeter braid relation $(s_1 s_2)^2 = w_0 = (s_2 s_1)^2$ and $w_0^2 = \mathrm{id}$. -/
theorem weyl_coxeter_braid {K : Type*} [CommRing K] (s : SpinorSatake K) :
    weylSwap (weylInv1 (weylSwap (weylInv1 s))) = weylLongest s ∧
      weylInv1 (weylSwap (weylInv1 (weylSwap s))) = weylLongest s ∧
      weylLongest (weylLongest s) = s := by
  refine ⟨spinorSatake_ext (by simp only [weylSwap, weylInv1, weylLongest, mul_assoc]) rfl rfl,
    spinorSatake_ext
      (by simp only [weylSwap, weylInv1, weylLongest, mul_assoc, mul_comm s.alpha2 s.alpha1])
      rfl rfl, spinorSatake_ext ?_ (by simp [weylLongest]) (by simp [weylLongest])⟩
  simp only [weylLongest]
  calc
    s.alpha0 * s.alpha1 * s.alpha2 * s.alpha1⁻¹ * s.alpha2⁻¹
        = s.alpha0 * (s.alpha1 * s.alpha1⁻¹) * (s.alpha2 * s.alpha2⁻¹) := by
          simp only [mul_assoc, mul_left_comm]
    _ = s.alpha0 := by simp

/-- Invariance of $Q_{\pi, p}(X)$ under the generating reflections $s_1$ and $s_2$. -/
theorem spinorEuler_simple_reflections {K : Type*} [CommRing K] (s : SpinorSatake K) :
    spinorEuler (weylSwap s) = spinorEuler s ∧ spinorEuler (weylInv1 s) = spinorEuler s := by
  refine ⟨?_, ?_⟩
  · have hb4 : beta4 (weylSwap s) = beta4 s := by
      simp only [beta4, weylSwap, Units.val_mul]
      ring
    unfold spinorEuler
    change (1 - C (beta1 s) * X) * (1 - C (beta3 s) * X) * (1 - C (beta2 s) * X) *
      (1 - C (beta4 (weylSwap s)) * X) = _
    rw [hb4]
    ring
  · have hb2 : beta2 (weylInv1 s) = beta1 s := by simp [beta2, beta1, weylInv1]
    have hb4 : beta4 (weylInv1 s) = beta3 s := by
      simp only [beta4, beta3, weylInv1, Units.val_mul]
      rw [show (s.alpha0 : K) * (s.alpha1 : K) * ((s.alpha1⁻¹ : Kˣ) : K) * (s.alpha2 : K) =
        (s.alpha0 : K) * ((s.alpha1 : K) * ((s.alpha1⁻¹ : Kˣ) : K)) * (s.alpha2 : K) by ring]
      simp
    unfold spinorEuler
    change (1 - C (beta2 s) * X) * (1 - C (beta2 (weylInv1 s)) * X) * (1 - C (beta4 s) * X) *
      (1 - C (beta4 (weylInv1 s)) * X) = _
    rw [hb2, hb4]
    ring

/-- Full $W(\mathrm{GSp}_4)$-invariance of $\nu(s)$ and $Q_{\pi, p}(X)$ across all $8$ elements. -/
theorem weylAct_invariance {K : Type*} [CommRing K] (w : Fin 8) (s : SpinorSatake K) :
    spinorSimil (weylAct w s) = spinorSimil s ∧ spinorEuler (weylAct w s) = spinorEuler s := by
  have ns1 : ∀ t : SpinorSatake K, spinorSimil (weylSwap t) = spinorSimil t := fun t => by
    ext
    simp only [spinorSimil, weylSwap, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have ns2 : ∀ t : SpinorSatake K, spinorSimil (weylInv1 t) = spinorSimil t := fun t => by
    ext
    simp only [spinorSimil, weylInv1, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [show ((t.alpha0 : K) * (t.alpha1 : K)) ^ 2 * ((t.alpha1⁻¹ : Kˣ) : K) * (t.alpha2 : K) =
      (t.alpha0 : K) ^ 2 * (t.alpha1 : K) * ((t.alpha1 : K) * ((t.alpha1⁻¹ : Kˣ) : K)) *
        (t.alpha2 : K) by ring]
    simp
  have nl : ∀ t : SpinorSatake K, spinorSimil (weylLongest t) = spinorSimil t := fun t => by
    rw [← (weyl_coxeter_braid t).1, ns1, ns2, ns1, ns2]
  have qs1 := fun t : SpinorSatake K => (spinorEuler_simple_reflections t).1
  have qs2 := fun t : SpinorSatake K => (spinorEuler_simple_reflections t).2
  have ql : ∀ t : SpinorSatake K, spinorEuler (weylLongest t) = spinorEuler t := fun t => by
    rw [← (weyl_coxeter_braid t).1, qs1, qs2, qs1, qs2]
  fin_cases w
  · exact ⟨rfl, rfl⟩
  · exact ⟨ns1 s, qs1 s⟩
  · exact ⟨ns2 s, qs2 s⟩
  · exact ⟨by rw [weylAct, ns1, ns2], by rw [weylAct, qs1, qs2]⟩
  · exact ⟨by rw [weylAct, ns2, ns1], by rw [weylAct, qs2, qs1]⟩
  · exact ⟨by rw [weylAct, ns1, ns2, ns1], by rw [weylAct, qs1, qs2, qs1]⟩
  · exact ⟨nl s, ql s⟩
  · exact ⟨by rw [weylAct, ns1, nl], by rw [weylAct, qs1, ql]⟩

/-- Cohomological Siegel modular weight pair $(k_1, k_2) \in \mathbb{N}^2$. -/
structure CohomWeight where
  /-- Dominant Siegel weight entry $k_1$. -/
  k1 : ℕ
  /-- Secondary Siegel weight entry $k_2$. -/
  k2 : ℕ

/-- Componentwise extensionality for `CohomWeight`. -/
theorem cohomWeight_ext {w₁ w₂ : CohomWeight} (h1 : w₁.k1 = w₂.k1) (h2 : w₁.k2 = w₂.k2) :
    w₁ = w₂ := match w₁, w₂, h1, h2 with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Regular cohomological weight range $3 \le k_2 \le k_1$ of Mok, Sorensen, and Jorza. -/
def IsRegularWeight (wt : CohomWeight) : Prop := 3 ≤ wt.k2 ∧ wt.k2 ≤ wt.k1

/-- Motivic spinor purity weight $m(k_1, k_2) = k_1 + k_2 - 3$. -/
def motivicWeight (wt : CohomWeight) : ℕ := wt.k1 + wt.k2 - 3

/-- Regular weights satisfy $3 \le m(k_1, k_2)$ and exact additive recovery $m + 3 = k_1 + k_2$. -/
theorem regularWeight_identities {wt : CohomWeight} (hwt : IsRegularWeight wt) :
    3 ≤ motivicWeight wt ∧ motivicWeight wt + 3 = wt.k1 + wt.k2 := by
  unfold IsRegularWeight motivicWeight at *
  omega

/-- Central-character pairing $\alpha_0^2 \alpha_1 \alpha_2 = p^{k_1 + k_2 - 3} \omega_\pi(p)$. -/
def HasCentralPairing {K : Type*} [CommRing K] (s : SpinorSatake K) (wt : CohomWeight)
    (p : ℕ) (omegaP : Kˣ) : Prop :=
  IsRegularWeight wt ∧ 2 ≤ p ∧ (spinorSimil s : K) = (p : K) ^ (wt.k1 + wt.k2 - 3) * (omegaP : K)

/-- Outer/inner spinor root pairing with $p^{k_1 + k_2 - 3}\omega_\pi(p)$ and Weyl invariance. -/
theorem central_pairing_roots_and_weyl {K : Type*} [CommRing K]
    {s : SpinorSatake K} {wt : CohomWeight} {p : ℕ} {omegaP : Kˣ}
    (hcp : HasCentralPairing s wt p omegaP) (w : Fin 8) :
    beta1 s * beta4 s = (p : K) ^ (wt.k1 + wt.k2 - 3) * (omegaP : K) ∧
      beta2 s * beta3 s = (p : K) ^ (wt.k1 + wt.k2 - 3) * (omegaP : K) ∧
      HasCentralPairing (weylAct w s) wt p omegaP :=
  let ⟨hwt, hp, hsim⟩ := hcp
  let ⟨h14, h23, _, _⟩ := spinor_roots_pairing_and_sum s
  ⟨h14.trans hsim, h23.trans hsim,
    ⟨hwt, hp, (congrArg Units.val (weylAct_invariance w s).1).trans hsim⟩⟩

/-! ### 4. Four-Dimensional Symplectic Weil-Deligne Representations and Intertwining -/

/-- Four-dimensional Weil-Deligne parameter $(\Phi_p, N_p, \nu_p, q_p)$ on $K^4$. -/
structure WeilDeligneG4 (K : Type*) where
  /-- Frobenius endomorphism $\Phi_p \in \mathrm{Mat}_{4 \times 4}(K)$. -/
  frob : Matrix (Fin 4) (Fin 4) K
  /-- Monodromy logarithm endomorphism $N_p \in \mathrm{Mat}_{4 \times 4}(K)$. -/
  monod : Matrix (Fin 4) (Fin 4) K
  /-- Symplectic similitude multiplier $\nu_p \in K$. -/
  simil : K
  /-- Residue cardinality $q_p \in \mathbb{N}$. -/
  qCard : ℕ

/-- Componentwise extensionality for `WeilDeligneG4`. -/
theorem weilDeligneG4_ext {K : Type*} {w₁ w₂ : WeilDeligneG4 K}
    (hf : w₁.frob = w₂.frob) (hm : w₁.monod = w₂.monod)
    (hs : w₁.simil = w₂.simil) (hq : w₁.qCard = w₂.qCard) : w₁ = w₂ :=
  match w₁, w₂, hf, hm, hs, hq with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

/-- Weil-Deligne axioms: $2 \le q_p$, $\Phi_p N_p = q_p N_p \Phi_p$, and $N_p^4 = 0$. -/
def IsWeilDeligne {K : Type*} [CommRing K] (w : WeilDeligneG4 K) : Prop :=
  2 ≤ w.qCard ∧ w.frob * w.monod = (w.qCard : K) • (w.monod * w.frob) ∧ w.monod ^ 4 = 0

/-- Self-dual $\mathrm{GSp}_4$ Weil-Deligne pair with $\Phi_p$ similitude and $N_p$ isotropic. -/
def IsSymplecticPair {K : Type*} [CommRing K] (w : WeilDeligneG4 K) : Prop :=
  IsWeilDeligne w ∧ IsSymplecticSimil w.frob w.simil ∧
    IsInfinitesimalSymp w.monod ∧ IsUnit w.simil

/-- Every spinor Satake parameter yields a symplectic Weil-Deligne pair at $q_p \ge 2$. -/
theorem isSymplecticPair_satake {K : Type*} [CommRing K] (s : SpinorSatake K) {qCard : ℕ}
    (hq : 2 ≤ qCard) : IsWeilDeligne ⟨satakeDiag s, 0, (spinorSimil s : K), qCard⟩ ∧
      IsSymplecticPair ⟨satakeDiag s, 0, (spinorSimil s : K), qCard⟩ :=
  let hwd : IsWeilDeligne ⟨satakeDiag s, 0, (spinorSimil s : K), qCard⟩ := ⟨hq, by simp, by simp⟩
  ⟨hwd, ⟨hwd, (satakeDiag_simil_det_trace s).1, isInfinitesimalSymp_zero K,
    (spinorSimil s).isUnit⟩⟩

/-- Iterated commutation $\Phi_p N_p^m = q_p^m N_p^m \Phi_p$ for all $m \ge 0$. -/
theorem frob_mul_monod_pow {K : Type*} [CommRing K] {w : WeilDeligneG4 K} (hw : IsWeilDeligne w)
    (m : ℕ) : w.frob * w.monod ^ m = ((w.qCard : K) ^ m) • (w.monod ^ m * w.frob) := by
  rcases hw with ⟨_, hcomm, _⟩
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      w.frob * w.monod ^ (m + 1) = ((w.qCard : K) ^ m) •
          (w.monod ^ m * ((w.qCard : K) • (w.monod * w.frob))) := by
        rw [pow_succ, ← Matrix.mul_assoc, ih, smul_mul_assoc, Matrix.mul_assoc, hcomm]
      _ = ((w.qCard : K) ^ (m + 1)) • (w.monod ^ (m + 1) * w.frob) := by
        rw [mul_smul_comm, smul_smul, pow_succ, pow_succ, ← Matrix.mul_assoc]

/-- Characteristic-zero trace vanishing $\mathrm{tr}(N_p \Phi_p) = \mathrm{tr}(\Phi_p N_p) = 0$. -/
theorem trace_monod_frob_eq_zero {K : Type*} [Field K] [CharZero K] {w : WeilDeligneG4 K}
    (hw : IsWeilDeligne w) : (w.monod * w.frob).trace = 0 ∧ (w.frob * w.monod).trace = 0 := by
  rcases hw with ⟨hq, hcomm, _⟩
  have htr : (w.monod * w.frob).trace = (w.qCard : K) * (w.monod * w.frob).trace :=
    (Matrix.trace_mul_comm w.monod w.frob).trans (by rw [hcomm, Matrix.trace_smul, smul_eq_mul])
  have hdiff : ((w.qCard : K) - 1) * (w.monod * w.frob).trace = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact htr.symm
  have hq_ne1 : (w.qCard : K) ≠ 1 := fun h1 => absurd (Nat.cast_eq_one.mp h1) (by omega)
  have hz : (w.monod * w.frob).trace = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hq_ne1)
  exact ⟨hz, by rw [Matrix.trace_mul_comm, hz]⟩

/-- Symplectic Weil-Deligne pairs have invertible Frobenius determinant with $\det^2 = \nu_p^4$. -/
theorem isUnit_det_frob_of_symplecticPair {K : Type*} [CommRing K] {w : WeilDeligneG4 K}
    (hw : IsSymplecticPair w) : IsUnit w.frob.det ∧ w.frob.det ^ 2 = w.simil ^ 4 :=
  ⟨(det_of_symplecticSimil hw.2.1).2 hw.2.2.2, (det_of_symplecticSimil hw.2.1).1⟩

/-- Intertwining isomorphism of $4$-dimensional Weil-Deligne pairs via $g \in \mathrm{GL}_4(K)$. -/
def AreDeligneIso {K : Type*} [CommRing K] (w₁ w₂ : WeilDeligneG4 K) : Prop :=
  w₁.qCard = w₂.qCard ∧ w₁.simil = w₂.simil ∧ ∃ g : (Matrix (Fin 4) (Fin 4) K)ˣ,
    (g : Matrix (Fin 4) (Fin 4) K) * w₁.frob = w₂.frob * (g : Matrix (Fin 4) (Fin 4) K) ∧
    (g : Matrix (Fin 4) (Fin 4) K) * w₁.monod = w₂.monod * (g : Matrix (Fin 4) (Fin 4) K)

/-- Reflexivity of `AreDeligneIso`. -/
theorem areDeligneIso_refl {K : Type*} [CommRing K] (w : WeilDeligneG4 K) : AreDeligneIso w w :=
  ⟨rfl, rfl, 1, by simp, by simp⟩

/-- Symmetry and transitivity of `AreDeligneIso`. -/
theorem areDeligneIso_symm_trans (K : Type*) [CommRing K] :
    (∀ {w₁ w₂ : WeilDeligneG4 K}, AreDeligneIso w₁ w₂ → AreDeligneIso w₂ w₁) ∧
      (∀ {w₁ w₂ w₃ : WeilDeligneG4 K},
        AreDeligneIso w₁ w₂ → AreDeligneIso w₂ w₃ → AreDeligneIso w₁ w₃) := by
  refine ⟨fun {w₁ w₂} ⟨hq, hs, g, hf, hm⟩ => ⟨hq.symm, hs.symm, g⁻¹, ?_, ?_⟩,
    fun ⟨hq1, hs1, g₁, hf1, hm1⟩ ⟨hq2, hs2, g₂, hf2, hm2⟩ =>
      ⟨hq1.trans hq2, hs1.trans hs2, g₂ * g₁, ?_, ?_⟩⟩
  · change g.inv * w₂.frob = w₁.frob * g.inv
    rw [← mul_one (g.inv * w₂.frob), ← g.val_inv, ← Matrix.mul_assoc,
      Matrix.mul_assoc g.inv w₂.frob g.val, ← hf, ← Matrix.mul_assoc g.inv g.val w₁.frob,
      g.inv_val, one_mul]
  · change g.inv * w₂.monod = w₁.monod * g.inv
    rw [← mul_one (g.inv * w₂.monod), ← g.val_inv, ← Matrix.mul_assoc,
      Matrix.mul_assoc g.inv w₂.monod g.val, ← hm, ← Matrix.mul_assoc g.inv g.val w₁.monod,
      g.inv_val, one_mul]
  · rw [Units.val_mul, Matrix.mul_assoc, hf1, ← Matrix.mul_assoc, hf2, Matrix.mul_assoc]
  · rw [Units.val_mul, Matrix.mul_assoc, hm1, ← Matrix.mul_assoc, hm2, Matrix.mul_assoc]

/-- Weil-Deligne isomorphism preserves `charpolyRev`, traces, determinants, and nilpotency. -/
theorem invariants_of_deligneIso {K : Type*} [CommRing K]
    {w₁ w₂ : WeilDeligneG4 K} (h : AreDeligneIso w₁ w₂) (m : ℕ) :
    w₁.frob.charpolyRev = w₂.frob.charpolyRev ∧ w₁.frob.trace = w₂.frob.trace ∧
      w₁.frob.det = w₂.frob.det ∧ (w₁.monod ^ m = 0 ↔ w₂.monod ^ m = 0) := by
  rcases h with ⟨_, _, g, hf, hm⟩
  have hconjF : w₂.frob = g.val * w₁.frob * g.inv := by
    rw [hf, Matrix.mul_assoc, g.val_inv, mul_one]
  have hm2 : w₂.monod = g.val * w₁.monod * g.inv := by
    rw [hm, Matrix.mul_assoc, g.val_inv, mul_one]
  have hconjM : ∀ k : ℕ, w₂.monod ^ k = g.val * w₁.monod ^ k * g.inv := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, g.val_inv]
    | succ k ih =>
      calc
        w₂.monod ^ (k + 1) = (g.val * w₁.monod ^ k * g.inv) * (g.val * w₁.monod * g.inv) := by
          rw [pow_succ, ih, hm2]
        _ = g.val * w₁.monod ^ (k + 1) * g.inv := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc g.inv, g.inv_val, one_mul, ← Matrix.mul_assoc (w₁.monod ^ k),
            ← pow_succ]
  refine ⟨by rw [hconjF, Matrix.charpolyRev_mul_comm, ← Matrix.mul_assoc, g.inv_val, one_mul],
    by rw [hconjF, Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_val, one_mul],
    by rw [hconjF, Matrix.det_mul, Matrix.det_mul, mul_comm g.val.det w₁.frob.det,
      mul_assoc, ← Matrix.det_mul, g.val_inv, Matrix.det_one, mul_one],
    fun h0 => by rw [hconjM m, h0, mul_zero, zero_mul], fun h0 => ?_⟩
  have hback : w₁.monod ^ m = g.inv * w₂.monod ^ m * g.val := by
    rw [hconjM m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.inv_val, one_mul,
      Matrix.mul_assoc, g.inv_val, mul_one]
  rw [hback, h0, mul_zero, zero_mul]

/-! ### 5. Gan-Takeda / Roberts-Schmidt Monodromy Regimes and Steinberg Progression -/

/-- Canonical $\mathfrak{sp}_4(K)$ subdiagonal nilpotent monodromy matrix $N(a, b)$. -/
def subdiagMonod {K : Type*} [CommRing K] (a b : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of (vec4 (vec4 0 0 0 0) (vec4 a 0 0 0) (vec4 0 b 0 0) (vec4 0 0 (-a) 0))

/-- Every subdiagonal monodromy matrix $N(a, b)$ lies in $\mathfrak{sp}_4(K)$. -/
theorem isInfinitesimalSymp_subdiagMonod {K : Type*} [CommRing K] (a b : K) :
    IsInfinitesimalSymp (subdiagMonod a b) := by
  unfold IsInfinitesimalSymp
  rw [zero_eq_mat4 K, subdiagMonod, vec4_mat_transpose, sympForm4, vec4_mat_mul, vec4_mat_mul,
    vec4_mat_add]
  exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
private theorem subdiagMonod_sq_eq {K : Type*} [CommRing K] (a b : K) :
    subdiagMonod a b ^ 2 = Matrix.of
      (vec4 (vec4 0 0 0 0) (vec4 0 0 0 0) (vec4 (a * b) 0 0 0) (vec4 0 (-(a * b)) 0 0)) := by
  rw [pow_two, subdiagMonod, vec4_mat_mul]
  exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Nilpotency $N(a, b)^4 = 0$ of every subdiagonal monodromy matrix. -/
@[scoped simp] theorem subdiagMonod_pow_four {K : Type*} [CommRing K] (a b : K) :
    subdiagMonod a b ^ 4 = 0 := by
  have h4 : subdiagMonod a b ^ 4 = subdiagMonod a b ^ 2 * subdiagMonod a b ^ 2 := by rw [← pow_add]
  rw [h4, subdiagMonod_sq_eq, zero_eq_mat4 K, vec4_mat_mul]
  exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Corner entry $(N(a, b)^3)_{3, 0} = -a^2 b$ and $N(a, b)^2 = 0 \iff a b = 0$. -/
theorem subdiagMonod_powers_iff {K : Type*} [CommRing K] (a b : K) :
    (subdiagMonod a b ^ 3) 3 0 = -(a ^ 2 * b) ∧ (subdiagMonod a b ^ 2 = 0 ↔ a * b = 0) := by
  refine ⟨?_, ⟨fun hz => ?_, fun hab => by rw [subdiagMonod_sq_eq, hab, neg_zero, ← zero_eq_mat4]⟩⟩
  · rw [pow_succ (subdiagMonod a b) 2, subdiagMonod_sq_eq, mul4_apply]
    dsimp only [subdiagMonod, Matrix.of_apply, vec4]
    ring
  · have he := congrArg (fun M => M 2 0) hz
    rwa [subdiagMonod_sq_eq] at he

/-- Choice-free rank-$1$ column-space predicate on $4 \times 4$ matrices. -/
def HasRankOne {K : Type*} [CommRing K] (N : Matrix (Fin 4) (Fin 4) K) : Prop :=
  ∃ u : Fin 4 → K, u ≠ 0 ∧ (∃ x : Fin 4 → K, N.mulVec x = u) ∧
    ∀ z : Fin 4 → K, ∃ c : K, N.mulVec z = c • u

/-- Choice-free rank-$2$ column-space predicate on $4 \times 4$ matrices. -/
def HasRankTwo {K : Type*} [CommRing K] (N : Matrix (Fin 4) (Fin 4) K) : Prop :=
  ∃ u v : Fin 4 → K, (∀ c d : K, c • u + d • v = 0 → c = 0 ∧ d = 0) ∧
    (∃ x : Fin 4 → K, N.mulVec x = u) ∧ (∃ y : Fin 4 → K, N.mulVec y = v) ∧
    ∀ z : Fin 4 → K, ∃ c d : K, N.mulVec z = c • u + d • v
private theorem subdiag_mulVec {K : Type*} [CommRing K] (a b : K) (z : Fin 4 → K) :
    (subdiagMonod a b).mulVec z = vec4 0 (a * z 0) (b * z 1) (-a * z 2) :=
  vec4_ext (by simp [mulVec4_apply, subdiagMonod, vec4])
    (by simp [mulVec4_apply, subdiagMonod, vec4]) (by simp [mulVec4_apply, subdiagMonod, vec4])
    (by simp [mulVec4_apply, subdiagMonod, vec4])

/-- Rank-$1$ and rank-$2$ realizability of `subdiagMonod` for invertible coordinates $a, b$. -/
theorem hasRank_subdiagMonod {K : Type*} [CommRing K] [Nontrivial K] (a b : Kˣ) :
    HasRankOne (subdiagMonod 0 (b : K)) ∧ HasRankTwo (subdiagMonod (a : K) 0) := by
  refine ⟨⟨vec4 0 0 (b : K) 0, fun h0 => b.ne_zero (congrFun h0 2), ⟨vec4 0 1 0 0, ?_⟩,
      fun z => ⟨z 1, ?_⟩⟩,
    ⟨vec4 0 (a : K) 0 0, vec4 0 0 0 (-(a : K)), ?_,
      ⟨vec4 1 0 0 0, ?_⟩, ⟨vec4 0 0 1 0, ?_⟩, fun z => ⟨z 0, z 2, ?_⟩⟩⟩
  · rw [subdiag_mulVec]
    exact vec4_ext rfl (zero_mul _) (mul_one _) (by simp [vec4])
  · rw [subdiag_mulVec]
    exact vec4_ext (by simp [vec4]) (by simp [vec4])
      (by simp [vec4, smul_eq_mul, mul_comm]) (by simp [vec4])
  · intro c d hcd
    have h1 : c * a.val + d * 0 = 0 := congrFun hcd 1
    have h3 : c * 0 + d * (-a.val) = 0 := congrFun hcd 3
    have hc0 : c = 0 := by
      calc
        c = c * (a.val * a.inv) := by rw [a.val_inv, mul_one]
        _ = (c * a.val + d * 0) * a.inv := by ring
        _ = 0 := by rw [h1, zero_mul]
    have hd0 : d = 0 := by
      calc
        d = d * (a.val * a.inv) := by rw [a.val_inv, mul_one]
        _ = -((c * 0 + d * (-a.val)) * a.inv) := by ring
        _ = 0 := by rw [h3, zero_mul, neg_zero]
    exact ⟨hc0, hd0⟩
  · rw [subdiag_mulVec]
    exact vec4_ext rfl (mul_one _) (zero_mul _) (mul_zero _)
  · rw [subdiag_mulVec]
    exact vec4_ext rfl (mul_zero _) (zero_mul _) (mul_one _)
  · rw [subdiag_mulVec]
    exact vec4_ext (by simp [vec4]) (by simp [vec4, smul_eq_mul, mul_comm])
      (by simp [vec4]) (by simp [vec4, smul_eq_mul, mul_comm])

/-- Rank-$1$ and rank-$2$ monodromy operators are mutually exclusive over any field. -/
theorem not_hasRankTwo_of_hasRankOne {K : Type*} [Field K]
    {N : Matrix (Fin 4) (Fin 4) K} (h1 : HasRankOne N) : ¬ HasRankTwo N := by
  rintro ⟨u₂, v₂, hli, ⟨x, hx⟩, ⟨y, hy⟩, _⟩
  rcases h1 with ⟨u₁, _, _, hspan1⟩
  obtain ⟨c, hc⟩ := hspan1 x
  obtain ⟨d, hd⟩ := hspan1 y
  rw [hx] at hc
  rw [hy] at hd
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul] at hc
    exact one_ne_zero (hli 1 0 (by simp [hc])).1
  · have hrel : d • u₂ + (-c) • v₂ = 0 := by
      rw [hc, hd, smul_smul, smul_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    exact hc0 (neg_eq_zero.mp (hli d (-c) hrel).2)

/-- Unramified Gan-Takeda local regime: symplectic Weil-Deligne pair with $N_p = 0$. -/
def IsUnramifRegime {K : Type*} [CommRing K] (w : WeilDeligneG4 K) : Prop :=
  IsSymplecticPair w ∧ w.monod = 0

/-- Klingen / paramodular rank-$1$ Gan-Takeda local regime: $N_p^2 = 0$ and `HasRankOne`. -/
def IsKlingenRegime {K : Type*} [CommRing K] (w : WeilDeligneG4 K) : Prop :=
  IsSymplecticPair w ∧ w.monod ^ 2 = 0 ∧ HasRankOne w.monod

/-- Siegel parabolic rank-$2$ Gan-Takeda local regime: $N_p^2 = 0$ and `HasRankTwo`. -/
def IsSiegelRegime {K : Type*} [CommRing K] (w : WeilDeligneG4 K) : Prop :=
  IsSymplecticPair w ∧ w.monod ^ 2 = 0 ∧ HasRankTwo w.monod

/-- Steinberg regular nilpotent rank-$3$ Gan-Takeda local regime: $N_p^3 \neq 0$. -/
def IsSteinbergRegime {K : Type*} [CommRing K] (w : WeilDeligneG4 K) : Prop :=
  IsSymplecticPair w ∧ w.monod ^ 3 ≠ 0

/-- Choice-free Artin-monodromy rank relation $r \in \{0, 1, 2, 3\}$ on $4 \times 4$ matrices. -/
def HasMonodRank {K : Type*} [CommRing K] (N : Matrix (Fin 4) (Fin 4) K) (r : ℕ) : Prop :=
  (r = 0 ∧ N = 0) ∨ (r = 1 ∧ N ^ 2 = 0 ∧ HasRankOne N) ∨
    (r = 2 ∧ N ^ 2 = 0 ∧ HasRankTwo N) ∨ (r = 3 ∧ N ^ 3 ≠ 0 ∧ N ^ 4 = 0)
private theorem hasRankOne_of_conj {K : Type*} [CommRing K]
    {N₁ N₂ : Matrix (Fin 4) (Fin 4) K} (g : (Matrix (Fin 4) (Fin 4) K)ˣ)
    (hm : g.val * N₁ = N₂ * g.val) (h1 : HasRankOne N₁) : HasRankOne N₂ := by
  rcases h1 with ⟨u, hu, ⟨x, hx⟩, hspan⟩
  refine ⟨g.val.mulVec u, fun hgu => hu ?_,
    ⟨g.val.mulVec x, by rw [Matrix.mulVec_mulVec, ← hm, ← Matrix.mulVec_mulVec, hx]⟩, fun z => ?_⟩
  · simpa [Matrix.mulVec_mulVec, g.inv_val] using congrArg g.inv.mulVec hgu
  · obtain ⟨c, hc⟩ := hspan (g.inv.mulVec z)
    refine ⟨c, ?_⟩
    calc
      N₂.mulVec z = (N₂ * (g.val * g.inv)).mulVec z := by rw [g.val_inv, mul_one]
      _ = g.val.mulVec (N₁.mulVec (g.inv.mulVec z)) := by
        rw [← Matrix.mul_assoc, ← hm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      _ = c • g.val.mulVec u := by rw [hc, Matrix.mulVec_smul]
private theorem hasRankTwo_of_conj {K : Type*} [CommRing K]
    {N₁ N₂ : Matrix (Fin 4) (Fin 4) K} (g : (Matrix (Fin 4) (Fin 4) K)ˣ)
    (hm : g.val * N₁ = N₂ * g.val) (h2 : HasRankTwo N₁) : HasRankTwo N₂ := by
  rcases h2 with ⟨u, v, hli, ⟨x, hx⟩, ⟨y, hy⟩, hspan⟩
  refine ⟨g.val.mulVec u, g.val.mulVec v, fun c d hcd => hli c d ?_,
    ⟨g.val.mulVec x, by rw [Matrix.mulVec_mulVec, ← hm, ← Matrix.mulVec_mulVec, hx]⟩,
    ⟨g.val.mulVec y, by rw [Matrix.mulVec_mulVec, ← hm, ← Matrix.mulVec_mulVec, hy]⟩, fun z => ?_⟩
  · simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, g.inv_val] using
      congrArg g.inv.mulVec hcd
  · obtain ⟨c, d, hcd⟩ := hspan (g.inv.mulVec z)
    refine ⟨c, d, ?_⟩
    calc
      N₂.mulVec z = (N₂ * (g.val * g.inv)).mulVec z := by rw [g.val_inv, mul_one]
      _ = g.val.mulVec (N₁.mulVec (g.inv.mulVec z)) := by
        rw [← Matrix.mul_assoc, ← hm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      _ = c • g.val.mulVec u + d • g.val.mulVec v := by
        rw [hcd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Preservation of `HasMonodRank` under Weil-Deligne isomorphism `AreDeligneIso`. -/
theorem hasMonodRank_of_deligneIso {K : Type*} [CommRing K] {w₁ w₂ : WeilDeligneG4 K}
    (hiso : AreDeligneIso w₁ w₂) (r : ℕ) : HasMonodRank w₁.monod r ↔ HasMonodRank w₂.monod r := by
  have forward : ∀ {u₁ u₂ : WeilDeligneG4 K}, AreDeligneIso u₁ u₂ →
      HasMonodRank u₁.monod r → HasMonodRank u₂.monod r := fun hu hmr => by
    have hp1 := (invariants_of_deligneIso hu 1).2.2.2
    have hp2 := (invariants_of_deligneIso hu 2).2.2.2
    have hp3 := (invariants_of_deligneIso hu 3).2.2.2
    have hp4 := (invariants_of_deligneIso hu 4).2.2.2
    rcases hu with ⟨_, _, g, _, hm⟩
    rcases hmr with ⟨hr, h0⟩ | ⟨hr, hsq, hr1⟩ | ⟨hr, hsq, hr2⟩ | ⟨hr, hc3, hc4⟩
    · exact Or.inl ⟨hr, by simpa using hp1.mp (by simpa using h0)⟩
    · exact Or.inr (Or.inl ⟨hr, hp2.mp hsq, hasRankOne_of_conj g hm hr1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr, hp2.mp hsq, hasRankTwo_of_conj g hm hr2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hr, fun h3 => hc3 (hp3.mpr h3), hp4.mp hc4⟩))
  exact ⟨forward hiso, forward ((areDeligneIso_symm_trans K).1 hiso)⟩

/-- Canonical unramified Weil-Deligne constructor from a Satake parameter $s$ and $q_p$. -/
def mkUnramifPair {K : Type*} [CommRing K] (s : SpinorSatake K) (qCard : ℕ) : WeilDeligneG4 K :=
  ⟨satakeDiag s, 0, (spinorSimil s : K), qCard⟩

/-- Canonical Klingen rank-$1$ Weil-Deligne constructor at cardinality $q_p$. -/
def mkKlingenPair {K : Type*} [CommRing K] (u0 u1 b : Kˣ) (qCard : ℕ) (qUnit : Kˣ) :
    WeilDeligneG4 K := ⟨satakeDiag ⟨u0, u1, qUnit * u1⟩, subdiagMonod 0 (b : K),
      (spinorSimil ⟨u0, u1, qUnit * u1⟩ : K), qCard⟩

/-- Canonical Siegel rank-$2$ Weil-Deligne constructor at cardinality $q_p$. -/
def mkSiegelPair {K : Type*} [CommRing K] (u0 u2 a : Kˣ) (qCard : ℕ) (qUnit : Kˣ) :
    WeilDeligneG4 K := ⟨satakeDiag ⟨u0, qUnit, u2⟩, subdiagMonod (a : K) 0,
      (spinorSimil ⟨u0, qUnit, u2⟩ : K), qCard⟩

/-- Canonical Steinberg rank-$3$ Weil-Deligne constructor at cardinality $q_p$. -/
def mkSteinbergPair {K : Type*} [CommRing K] (u a b : Kˣ) (qCard : ℕ) (qUnit : Kˣ) :
    WeilDeligneG4 K := ⟨satakeDiag ⟨u, qUnit, qUnit ^ 2⟩, subdiagMonod (a : K) (b : K),
      (spinorSimil ⟨u, qUnit, qUnit ^ 2⟩ : K), qCard⟩

/-- Validity of `mkUnramifPair` in the unramified regime whenever $2 \le q_p$. -/
theorem isUnramifRegime_mkUnramifPair {K : Type*} [CommRing K] (s : SpinorSatake K) {qCard : ℕ}
    (hq : 2 ≤ qCard) : IsUnramifRegime (mkUnramifPair s qCard) ∧
      HasMonodRank (mkUnramifPair s qCard).monod 0 :=
  ⟨⟨(isSymplecticPair_satake s hq).2, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
private theorem satakeDiag_comm_subdiag {K : Type*} [CommRing K]
    (s : SpinorSatake K) (a b qVal : K)
    (ha : a = 0 ∨ (s.alpha1 : K) = qVal) (hb : b = 0 ∨ (s.alpha2 : K) = qVal * (s.alpha1 : K)) :
    satakeDiag s * subdiagMonod a b = qVal • (subdiagMonod a b * satakeDiag s) := by
  have h10 : beta2 s * a = qVal * (a * beta1 s) := by
    rcases ha with rfl | ha1
    · ring
    · simp only [beta1, beta2, Units.val_mul, ha1]
      ring
  have h21 : beta3 s * b = qVal * (b * beta2 s) := by
    rcases hb with rfl | hb2
    · ring
    · simp only [beta2, beta3, Units.val_mul, hb2]
      ring
  have h32 : beta4 s * (-a) = qVal * (-a * beta3 s) := by
    rcases ha with rfl | ha1
    · ring
    · simp only [beta3, beta4, Units.val_mul, ha1]
      ring
  rw [satakeDiag, diagonal_eq_vec4, subdiagMonod, vec4_mat_mul, vec4_mat_mul, vec4_mat_smul]
  dsimp only [vec4]
  exact mat4_of_ext (by ring) (by ring) (by ring) (by ring) (by linear_combination h10)
    (by ring) (by ring) (by ring) (by ring) (by linear_combination h21) (by ring) (by ring)
    (by ring) (by ring) (by linear_combination h32) (by ring)
private theorem cube_ne_zero_subdiagMonod {K : Type*} [CommRing K] [Nontrivial K] (a b : Kˣ) :
    subdiagMonod (a : K) (b : K) ^ 3 ≠ 0 := fun h0 => by
  have hent := congrArg (fun M => M 3 0) h0
  rw [(subdiagMonod_powers_iff (a : K) (b : K)).1] at hent
  have hval : a.val ^ 2 * b.val = 0 := neg_eq_zero.mp hent
  refine one_ne_zero (α := K) ?_
  calc
    (1 : K) = (b.val * b.inv) * (a.val * a.inv) * (a.val * a.inv) := by
      rw [b.val_inv, a.val_inv, mul_one, mul_one]
    _ = (a.val ^ 2 * b.val) * b.inv * a.inv * a.inv := by ring
    _ = 0 := by rw [hval, zero_mul, zero_mul, zero_mul]

/-- Validity of `mkKlingenPair` in the Klingen rank-$1$ regime (`HasMonodRank _ 1`). -/
theorem isKlingenRegime_mkKlingenPair {K : Type*} [CommRing K] [Nontrivial K]
    (u0 u1 b : Kˣ) {qCard : ℕ} (hq : 2 ≤ qCard) (qUnit : Kˣ) (hqVal : (qUnit : K) = (qCard : K)) :
    IsKlingenRegime (mkKlingenPair u0 u1 b qCard qUnit) ∧
      HasMonodRank (mkKlingenPair u0 u1 b qCard qUnit).monod 1 := by
  have hcomm := satakeDiag_comm_subdiag ⟨u0, u1, qUnit * u1⟩ 0 (b : K) (qCard : K)
    (Or.inl rfl) (Or.inr (by simp [hqVal]))
  have hsq := (subdiagMonod_powers_iff (0 : K) (b : K)).2.mpr (zero_mul _)
  have hr1 := (hasRank_subdiagMonod b b).1
  exact ⟨⟨⟨⟨hq, hcomm, subdiagMonod_pow_four 0 (b : K)⟩, (satakeDiag_simil_det_trace _).1,
    isInfinitesimalSymp_subdiagMonod 0 (b : K), (spinorSimil _).isUnit⟩, hsq, hr1⟩,
    Or.inr (Or.inl ⟨rfl, hsq, hr1⟩)⟩

/-- Validity of `mkSiegelPair` in the Siegel rank-$2$ regime (`HasMonodRank _ 2`). -/
theorem isSiegelRegime_mkSiegelPair {K : Type*} [CommRing K] [Nontrivial K]
    (u0 u2 a : Kˣ) {qCard : ℕ} (hq : 2 ≤ qCard) (qUnit : Kˣ) (hqVal : (qUnit : K) = (qCard : K)) :
    IsSiegelRegime (mkSiegelPair u0 u2 a qCard qUnit) ∧
      HasMonodRank (mkSiegelPair u0 u2 a qCard qUnit).monod 2 := by
  have hcomm := satakeDiag_comm_subdiag ⟨u0, qUnit, u2⟩ (a : K) 0 (qCard : K)
    (Or.inr hqVal) (Or.inl rfl)
  have hsq := (subdiagMonod_powers_iff (a : K) 0).2.mpr (mul_zero _)
  have hr2 := (hasRank_subdiagMonod a a).2
  exact ⟨⟨⟨⟨hq, hcomm, subdiagMonod_pow_four (a : K) 0⟩, (satakeDiag_simil_det_trace _).1,
    isInfinitesimalSymp_subdiagMonod (a : K) 0, (spinorSimil _).isUnit⟩, hsq, hr2⟩,
    Or.inr (Or.inr (Or.inl ⟨rfl, hsq, hr2⟩))⟩

/-- Validity of `mkSteinbergPair` in the Steinberg rank-$3$ regime (`HasMonodRank _ 3`). -/
theorem isSteinbergRegime_mkSteinbergPair {K : Type*} [CommRing K] [Nontrivial K]
    (u a b : Kˣ) {qCard : ℕ} (hq : 2 ≤ qCard) (qUnit : Kˣ) (hqVal : (qUnit : K) = (qCard : K)) :
    IsSteinbergRegime (mkSteinbergPair u a b qCard qUnit) ∧
      HasMonodRank (mkSteinbergPair u a b qCard qUnit).monod 3 := by
  have hcomm := satakeDiag_comm_subdiag ⟨u, qUnit, qUnit ^ 2⟩ (a : K) (b : K) (qCard : K)
    (Or.inr hqVal) (Or.inr (by simp [hqVal, sq]))
  have hc3 := cube_ne_zero_subdiagMonod a b
  exact ⟨⟨⟨⟨hq, hcomm, subdiagMonod_pow_four (a : K) (b : K)⟩, (satakeDiag_simil_det_trace _).1,
    isInfinitesimalSymp_subdiagMonod (a : K) (b : K), (spinorSimil _).isUnit⟩, hc3⟩,
    Or.inr (Or.inr (Or.inr ⟨rfl, hc3, subdiagMonod_pow_four (a : K) (b : K)⟩))⟩

/-- **Steinberg Geometric Eigenvalue Progression and Krylov Rigidity** over characteristic zero. -/
theorem steinberg_krylov_progression {K : Type*} [Field K] [CharZero K]
    {w : WeilDeligneG4 K} (hst : IsSteinbergRegime w) {v0 : Fin 4 → K} {u : K}
    (heig : w.frob.mulVec v0 = u • v0) (hcyc : (w.monod ^ 3).mulVec v0 ≠ 0) :
    (∀ k : ℕ, w.frob.mulVec ((w.monod ^ k).mulVec v0) =
        ((w.qCard : K) ^ k * u) • ((w.monod ^ k).mulVec v0)) ∧ u ≠ 0 ∧
      Function.Injective (fun k : Fin 4 => (w.qCard : K) ^ (k : ℕ) * u) ∧
      (∀ c0 c1 c2 c3 : K, c0 • v0 + c1 • w.monod.mulVec v0 +
        c2 • (w.monod ^ 2).mulVec v0 + c3 • (w.monod ^ 3).mulVec v0 = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) := by
  rcases hst with ⟨hsp, _⟩
  have hwd := hsp.1
  have hv0_ne : v0 ≠ 0 := fun hv0 => hcyc (by rw [hv0, Matrix.mulVec_zero])
  have hu_ne : u ≠ 0 := fun hu0 => by
    rw [hu0, zero_smul] at heig
    have hv0_eq : v0 = (w.frob⁻¹ * w.frob).mulVec v0 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_det_frob_of_symplecticPair hsp).1, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_zero] at hv0_eq
    exact hv0_ne hv0_eq
  have heig_k : ∀ k : ℕ, w.frob.mulVec ((w.monod ^ k).mulVec v0) =
      ((w.qCard : K) ^ k * u) • ((w.monod ^ k).mulVec v0) := fun k => by
    rw [Matrix.mulVec_mulVec, frob_mul_monod_pow hwd k, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, smul_smul]
  have hinj : Function.Injective (fun k : Fin 4 => (w.qCard : K) ^ (k : ℕ) * u) := fun i j hij => by
    have hnat : w.qCard ^ (i : ℕ) = w.qCard ^ (j : ℕ) := by
      exact_mod_cast mul_right_cancel₀ hu_ne hij
    exact Fin.ext (Nat.pow_right_injective (Nat.lt_of_lt_of_le (by decide : 1 < 2) hwd.1) hnat)
  refine ⟨heig_k, hu_ne, hinj, fun c0 c1 c2 c3 hrel => ?_⟩
  have s1 : w.monod.mulVec (w.monod.mulVec v0) = (w.monod ^ 2).mulVec v0 := by
    rw [Matrix.mulVec_mulVec, ← pow_two]
  have s2 : w.monod.mulVec ((w.monod ^ 2).mulVec v0) = (w.monod ^ 3).mulVec v0 := by
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  have s3 : w.monod.mulVec ((w.monod ^ 3).mulVec v0) = 0 := by
    rw [Matrix.mulVec_mulVec, ← pow_succ', hwd.2.2, Matrix.zero_mulVec]
  have r1 := congrArg w.monod.mulVec hrel
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_zero,
    s1, s2, s3, smul_zero, add_zero] at r1
  have r2 := congrArg w.monod.mulVec r1
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_zero, s1, s2, s3, smul_zero, add_zero] at r2
  have r3 := congrArg w.monod.mulVec r2
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_zero, s2, s3, smul_zero, add_zero] at r3
  have hc0 : c0 = 0 := (smul_eq_zero.mp r3).resolve_right hcyc
  rw [hc0, zero_smul, zero_add] at r2 r1 hrel
  have hc1 : c1 = 0 := (smul_eq_zero.mp r2).resolve_right hcyc
  rw [hc1, zero_smul, zero_add] at r1 hrel
  have hc2 : c2 = 0 := (smul_eq_zero.mp r1).resolve_right hcyc
  rw [hc2, zero_smul, zero_add] at hrel
  exact ⟨hc0, hc1, hc2, (smul_eq_zero.mp hrel).resolve_right hcyc⟩

/-- **Steinberg Similitude Pairing Theorem**: nondegeneracy of $J_4$ forces $\nu_p = q_p^3 u^2$. -/
theorem steinberg_krylov_simil_eq {K : Type*} [Field K] [CharZero K]
    {w : WeilDeligneG4 K} (hst : IsSteinbergRegime w) {v0 : Fin 4 → K} {u : K}
    (heig : w.frob.mulVec v0 = u • v0) (hcyc : (w.monod ^ 3).mulVec v0 ≠ 0) :
    dotProduct v0 ((sympForm4 K).mulVec ((w.monod ^ 3).mulVec v0)) ≠ 0 ∧
      w.simil = (w.qCard : K) ^ 3 * u ^ 2 := by
  have hprog := steinberg_krylov_progression hst heig hcyc
  have hsp := hst.1
  have dleft : ∀ (A : Matrix (Fin 4) (Fin 4) K) (x y : Fin 4 → K),
      dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := fun A x y => by
    rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
  have hskew : ∀ x y : Fin 4 → K, dotProduct (w.monod.mulVec x) ((sympForm4 K).mulVec y) =
      -dotProduct x ((sympForm4 K).mulVec (w.monod.mulVec y)) := fun x y => by
    rw [dleft, Matrix.mulVec_mulVec, eq_neg_of_add_eq_zero_left hsp.2.2.1,
      Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]
  let v1 := w.monod.mulVec v0
  let v2 := (w.monod ^ 2).mulVec v0
  let v3 := (w.monod ^ 3).mulVec v0
  have hv3_step : w.monod.mulVec v3 = 0 := by
    dsimp only [v3]
    rw [Matrix.mulVec_mulVec, ← pow_succ', hsp.1.2.2, Matrix.zero_mulVec]
  have hd13 : dotProduct v1 ((sympForm4 K).mulVec v3) = 0 := by
    rw [show v1 = w.monod.mulVec v0 from rfl, hskew, hv3_step, Matrix.mulVec_zero,
      dotProduct_zero, neg_zero]
  have hd23 : dotProduct v2 ((sympForm4 K).mulVec v3) = 0 := by
    have hv2 : v2 = w.monod.mulVec v1 := by
      dsimp only [v2, v1]
      rw [Matrix.mulVec_mulVec, ← pow_two]
    rw [hv2, hskew, hv3_step, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
  have hd33 : dotProduct v3 ((sympForm4 K).mulVec v3) = 0 := by
    have hv3 : v3 = w.monod.mulVec v2 := by
      dsimp only [v3, v2]
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    nth_rw 1 [hv3]
    rw [hskew, hv3_step, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
  have hd03_ne : dotProduct v0 ((sympForm4 K).mulVec v3) ≠ 0 := fun hd03 => by
    let P : Matrix (Fin 4) (Fin 4) K := Matrix.of (vec4 v0 v1 v2 v3)
    have hPT_ne : Pᵀ.det ≠ 0 := fun hdet0 => by
      obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hlin : c 0 • v0 + c 1 • v1 + c 2 • v2 + c 3 • v3 = 0 := by
        ext i
        have hi := congrFun hc0 i
        rw [mulVec4_apply] at hi
        dsimp only [Matrix.transpose_apply, P, Matrix.of_apply, vec4, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      obtain ⟨z0, z1, z2, z3⟩ := hprog.2.2.2 (c 0) (c 1) (c 2) (c 3) hlin
      exact hc_ne (vec4_ext z0 z1 z2 z3)
    have hP_det : P.det ≠ 0 := by rwa [Matrix.det_transpose] at hPT_ne
    have hm := congrArg (sympForm4 K).mulVec
      (Matrix.eq_zero_of_mulVec_eq_zero hP_det (vec4_ext hd03 hd13 hd23 hd33))
    rw [Matrix.mulVec_mulVec, sympForm4_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, neg_eq_zero] at hm
    exact hcyc hm
  have hpair : w.simil * dotProduct v0 ((sympForm4 K).mulVec v3) =
      ((w.qCard : K) ^ 3 * u ^ 2) * dotProduct v0 ((sympForm4 K).mulVec v3) := by
    have lhs : dotProduct (w.frob.mulVec v0) ((sympForm4 K).mulVec (w.frob.mulVec v3)) =
        w.simil * dotProduct v0 ((sympForm4 K).mulVec v3) := by
      rw [dleft, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsp.2.1,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have rhs : dotProduct (w.frob.mulVec v0) ((sympForm4 K).mulVec (w.frob.mulVec v3)) =
        ((w.qCard : K) ^ 3 * u ^ 2) * dotProduct v0 ((sympForm4 K).mulVec v3) := by
      have he3 := hprog.1 3
      dsimp only [v3] at lhs ⊢
      rw [heig, he3, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    exact lhs.symm.trans rhs
  exact ⟨hd03_ne, mul_right_cancel₀ hd03_ne hpair⟩

/-! ### 6. Mok-Sorensen-Jorza Local-Global Compatibility and Weight-Monodromy Purity -/

/-- Local automorphic packet parameter at a finite prime $p \neq \ell$ for $\mathrm{GSp}_4$. -/
structure LocalRepG4 (K : Type*) [CommRing K] where
  /-- Finite rational prime $p$. -/
  primeP : ℕ
  /-- Auxiliary Galois prime $\ell \neq p$. -/
  ellPrime : ℕ
  /-- Global automorphic conductor level $N_\pi$. -/
  levelN : ℕ
  /-- Cohomological weight $(k_1, k_2)$. -/
  weight : CohomWeight
  /-- Semisimple spinor Satake parameter $(\alpha_0, \alpha_1, \alpha_2)$. -/
  satake : SpinorSatake K
  /-- Siegel-root monodromy coordinate $a \in K$. -/
  monodA : K
  /-- Klingen-root monodromy coordinate $b \in K$. -/
  monodB : K

/-- Componentwise extensionality for `LocalRepG4`. -/
theorem localRepG4_ext {K : Type*} [CommRing K] {pi1 pi2 : LocalRepG4 K}
    (hp : pi1.primeP = pi2.primeP) (hl : pi1.ellPrime = pi2.ellPrime)
    (hn : pi1.levelN = pi2.levelN) (hw : pi1.weight = pi2.weight)
    (hs : pi1.satake = pi2.satake) (ha : pi1.monodA = pi2.monodA)
    (hb : pi1.monodB = pi2.monodB) : pi1 = pi2 :=
  match pi1, pi2, hp, hl, hn, hw, hs, ha, hb with
  | ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

/-- Gan-Takeda local Langlands Weil-Deligne parameter $\mathrm{rec}_{\mathrm{GT}}(\pi_p)$. -/
def recGanTakeda {K : Type*} [CommRing K] (pi : LocalRepG4 K) : WeilDeligneG4 K :=
  ⟨satakeDiag pi.satake, subdiagMonod pi.monodA pi.monodB, (spinorSimil pi.satake : K), pi.primeP⟩

/-- Local Artin / paramodular unipotent conductor exponent $f(\pi_p) \in \{0, 1, 2, 3\}$. -/
def localConductor {K : Type*} [CommRing K] [DecidableEq K] (pi : LocalRepG4 K) : ℕ :=
  if pi.monodA = 0 then (if pi.monodB = 0 then 0 else 1) else (if pi.monodB = 0 then 2 else 3)

/-- Saito-Kurokawa-free non-CAP local condition at unramified primes ($a = b = 0$). -/
def AvoidsCapRatio {K : Type*} [CommRing K] (pi : LocalRepG4 K) : Prop :=
  pi.monodA = 0 ∧ pi.monodB = 0 → beta2 pi.satake ≠ (pi.primeP : K) * beta1 pi.satake ∧
    beta3 pi.satake ≠ (pi.primeP : K) * beta2 pi.satake

/-- Globally generic cohomological local packet admissibility at $p \neq \ell$. -/
def IsGloballyGeneric {K : Type*} [CommRing K] (pi : LocalRepG4 K) : Prop :=
  (Nat.Prime pi.primeP ∧ Nat.Prime pi.ellPrime ∧ pi.primeP ≠ pi.ellPrime ∧ 1 ≤ pi.levelN) ∧
    IsRegularWeight pi.weight ∧ (IsSymplecticPair (recGanTakeda pi) ∧ AvoidsCapRatio pi) ∧
    (¬ pi.primeP ∣ pi.levelN → pi.monodA = 0 ∧ pi.monodB = 0)

/-- Mok-Sorensen-Jorza local-global compatibility relation at $p \neq \ell$. -/
def IsLanglandsCompat {K : Type*} [CommRing K] (pi : LocalRepG4 K) (wGal : WeilDeligneG4 K) :
    Prop := IsGloballyGeneric pi ∧ IsSymplecticPair wGal ∧ AreDeligneIso wGal (recGanTakeda pi)
private theorem subdiagMonod_zero_zero (K : Type*) [CommRing K] : subdiagMonod (0 : K) 0 = 0 :=
  mat4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl neg_zero rfl

/-- **Unramified Characteristic-Polynomial & Spinor Euler Matching** at $p \nmid N_\pi$. -/
theorem compat_unramified_spinorEuler {K : Type*} [CommRing K] {pi : LocalRepG4 K}
    {wGal : WeilDeligneG4 K} (hcompat : IsLanglandsCompat pi wGal)
    (hunram : ¬ pi.primeP ∣ pi.levelN) : wGal.monod = 0 ∧
      wGal.frob.charpolyRev = spinorEuler pi.satake ∧
      (1 - (X : K[X]) • wGal.frob.map C).det = spinorEuler pi.satake := by
  rcases hcompat with ⟨hgen, _, hiso⟩
  obtain ⟨ha0, hb0⟩ := hgen.2.2.2 hunram
  have hrec0 : (recGanTakeda pi).monod = 0 := by
    rw [recGanTakeda, ha0, hb0, subdiagMonod_zero_zero]
  have hm0 : wGal.monod = 0 := by
    simpa using (invariants_of_deligneIso hiso 1).2.2.2.mpr (by simpa using hrec0)
  have hrev : wGal.frob.charpolyRev = spinorEuler pi.satake :=
    (invariants_of_deligneIso hiso 1).1.trans (charpolyRev_satakeDiag pi.satake).1
  exact ⟨hm0, hrev, hrev⟩

/-- **Trace, Determinant, and Similitude Matching** across all primes $p \neq \ell$. -/
theorem compat_trace_det_simil {K : Type*} [CommRing K] {pi : LocalRepG4 K}
    {wGal : WeilDeligneG4 K} (hcompat : IsLanglandsCompat pi wGal) :
    wGal.frob.trace = (pi.satake.alpha0 : K) * (1 + (pi.satake.alpha1 : K) +
      (pi.satake.alpha2 : K) + (pi.satake.alpha1 : K) * (pi.satake.alpha2 : K)) ∧
      wGal.frob.det = (spinorSimil pi.satake : K) ^ 2 ∧
      wGal.simil = (spinorSimil pi.satake : K) ∧ wGal.qCard = pi.primeP := by
  rcases hcompat with ⟨_, _, hiso⟩
  have hinv := invariants_of_deligneIso hiso 1
  obtain ⟨_, hdet, htr⟩ := satakeDiag_simil_det_trace pi.satake
  exact ⟨hinv.2.1.trans htr, hinv.2.2.1.trans hdet, hiso.2.1, hiso.1⟩

/-- **Ramified Conductor Exponent and Monodromy-Rank Preservation** over any field $K$. -/
theorem compat_conductor_monodRank {K : Type*} [Field K] [DecidableEq K]
    {pi : LocalRepG4 K} {wGal : WeilDeligneG4 K} (hcompat : IsLanglandsCompat pi wGal) :
    HasMonodRank (recGanTakeda pi).monod (localConductor pi) ∧
      HasMonodRank wGal.monod (localConductor pi) := by
  rcases hcompat with ⟨_, _, hiso⟩
  have hrec : HasMonodRank (recGanTakeda pi).monod (localConductor pi) := by
    unfold localConductor recGanTakeda
    by_cases ha : pi.monodA = 0
    · by_cases hb : pi.monodB = 0
      · simp only [ha, hb, ↓reduceIte]
        exact Or.inl ⟨rfl, subdiagMonod_zero_zero K⟩
      · simp only [ha, hb, ↓reduceIte]
        exact Or.inr (Or.inl ⟨rfl,
          (subdiagMonod_powers_iff (0 : K) pi.monodB).2.mpr (zero_mul _),
          (hasRank_subdiagMonod (Units.mk0 pi.monodB hb) (Units.mk0 pi.monodB hb)).1⟩)
    · by_cases hb : pi.monodB = 0
      · simp only [ha, hb, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inl ⟨rfl,
          (subdiagMonod_powers_iff pi.monodA (0 : K)).2.mpr (mul_zero _),
          (hasRank_subdiagMonod (Units.mk0 pi.monodA ha) (Units.mk0 pi.monodA ha)).2⟩))
      · simp only [ha, hb, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inr ⟨rfl,
          cube_ne_zero_subdiagMonod (Units.mk0 pi.monodA ha) (Units.mk0 pi.monodB hb),
          subdiagMonod_pow_four pi.monodA pi.monodB⟩))
  exact ⟨hrec, (hasMonodRank_of_deligneIso hiso (localConductor pi)).mpr hrec⟩

/-- Normalized weight-$0$ Ramanujan temperedness bound $\beta_i^2 \le 1$. -/
def IsRamanujanTempered {K : Type*} [CommRing K] [LinearOrder K] (s : SpinorSatake K) : Prop :=
  beta1 s ^ 2 ≤ 1 ∧ beta2 s ^ 2 ≤ 1 ∧ beta3 s ^ 2 ≤ 1 ∧ beta4 s ^ 2 ≤ 1

/-- Weight-monodromy squared-norm purity at $m = k_1 + k_2 - 3$ for ranks $r \in \{1, 3\}$. -/
def IsMonodPure {K : Type*} [CommRing K] (s : SpinorSatake K) (wt : CohomWeight) (p r : ℕ) :
    Prop := IsRegularWeight wt ∧ 2 ≤ p ∧
    ((r = 3 ∧ beta1 s ^ 2 = (p : K) ^ (motivicWeight wt - 3) ∧
        beta2 s ^ 2 = (p : K) ^ (motivicWeight wt - 1) ∧
        beta3 s ^ 2 = (p : K) ^ (motivicWeight wt + 1) ∧
        beta4 s ^ 2 = (p : K) ^ (motivicWeight wt + 3)) ∨
      (r = 1 ∧ beta1 s * beta4 s = (p : K) ^ motivicWeight wt ∧
        beta2 s ^ 2 = (p : K) ^ (motivicWeight wt - 1) ∧
        beta3 s ^ 2 = (p : K) ^ (motivicWeight wt + 1)))

/-- **Steinberg & Klingen Weight-Monodromy Symmetry** for regular weights $3 \le k_2 \le k_1$. -/
theorem weight_monodromy_purity_steinberg_klingen {K : Type*} [CommRing K]
    {wt : CohomWeight} (hwt : IsRegularWeight wt) {p : ℕ} (hp : 2 ≤ p)
    (pUnit u u0 u1 : Kˣ) (hpU : (pUnit : K) = (p : K))
    (hu : (u : K) ^ 2 = (p : K) ^ (motivicWeight wt - 3))
    (hklin : (u0 : K) ^ 2 * (u1 : K) ^ 2 = (p : K) ^ (motivicWeight wt - 1)) :
    IsMonodPure ⟨u, pUnit, pUnit ^ 2⟩ wt p 3 ∧ IsMonodPure ⟨u0, u1, pUnit * u1⟩ wt p 1 := by
  have hm3 : 3 ≤ motivicWeight wt := (regularWeight_identities hwt).1
  refine ⟨⟨hwt, hp, Or.inl ⟨rfl, hu, ?_, ?_, ?_⟩⟩, ⟨hwt, hp, Or.inr ⟨rfl, ?_, ?_, ?_⟩⟩⟩
  · simp only [beta2, Units.val_mul, hpU, mul_pow, hu, ← pow_add]
    exact congrArg ((p : K) ^ ·) (by omega)
  · simp only [beta3, Units.val_mul, Units.val_pow_eq_pow_val, hpU, mul_pow, ← pow_mul, hu,
      ← pow_add]
    exact congrArg ((p : K) ^ ·) (by omega)
  · simp only [beta4, Units.val_mul, Units.val_pow_eq_pow_val, hpU]
    rw [show ((u : K) * (p : K) * (p : K) ^ 2) ^ 2 = (u : K) ^ 2 * (p : K) ^ 6 by ring, hu,
      ← pow_add]
    exact congrArg ((p : K) ^ ·) (by omega)
  · simp only [beta1, beta4, Units.val_mul, hpU]
    rw [show (u0 : K) * ((u0 : K) * (u1 : K) * ((p : K) * (u1 : K))) =
      ((u0 : K) ^ 2 * (u1 : K) ^ 2) * (p : K) ^ 1 by ring, hklin, ← pow_add]
    exact congrArg ((p : K) ^ ·) (by omega)
  · simp only [beta2, Units.val_mul, mul_pow, hklin]
  · simp only [beta3, Units.val_mul, hpU]
    rw [show ((u0 : K) * ((p : K) * (u1 : K))) ^ 2 =
      ((u0 : K) ^ 2 * (u1 : K) ^ 2) * (p : K) ^ 2 by ring, hklin, ← pow_add]
    exact congrArg ((p : K) ^ ·) (by omega)

/-! ### 7. Ground Realizations over Q, ZMod 7, ZMod 11 and Sharpness Counterexamples -/

/-- Parallel scalar regular cohomological weight $(3, 3)$ ($m = 3$). -/
def siegelWeight33 : CohomWeight := ⟨3, 3⟩

/-- Non-parallel vector-valued regular cohomological weight $(5, 3)$ ($m = 5$). -/
def vectorWeight53 : CohomWeight := ⟨5, 3⟩

/-- Ground field-exercise theorem for `CohomWeight` over $(3, 3)$ and $(5, 3)$. -/
theorem ground_cohomWeight_props :
    (siegelWeight33.k1 = 3 ∧ siegelWeight33.k2 = 3 ∧ vectorWeight53.k1 = 5 ∧
        vectorWeight53.k2 = 3) ∧ siegelWeight33 ≠ vectorWeight53 ∧
      IsRegularWeight siegelWeight33 ∧ IsRegularWeight vectorWeight53 := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => ?_, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, by decide⟩⟩
  have := congrArg CohomWeight.k1 h
  norm_num [siegelWeight33, vectorWeight53] at this

/-- Regular rational Satake parameter $(2, 3, 5) \in (\mathbb{Q}^\times)^3$. -/
def regSatakeRat : SpinorSatake ℚ :=
  ⟨⟨2, 2⁻¹, by norm_num, by norm_num⟩, ⟨3, 3⁻¹, by norm_num, by norm_num⟩,
    ⟨5, 5⁻¹, by norm_num, by norm_num⟩⟩

/-- Steinberg rational Satake parameter $(1, 2, 4) \in (\mathbb{Q}^\times)^3$ at $p = 2$. -/
def steinbergSatakeRat : SpinorSatake ℚ :=
  ⟨1, ⟨2, 2⁻¹, by norm_num, by norm_num⟩, ⟨2, 2⁻¹, by norm_num, by norm_num⟩ ^ 2⟩

/-- Normalized tempered rational Satake parameter $(1, -1, 1) \in (\mathbb{Q}^\times)^3$. -/
def unitSatakeRat : SpinorSatake ℚ := ⟨1, -1, 1⟩

/-- Normalized Saito-Kurokawa CAP parameter $(2, 2^{-1}, 2^{-1}) \in (\mathbb{Q}^\times)^3$. -/
def capSatakeRat : SpinorSatake ℚ :=
  ⟨⟨2, 2⁻¹, by norm_num, by norm_num⟩, ⟨2⁻¹, 2, by norm_num, by norm_num⟩,
    ⟨2⁻¹, 2, by norm_num, by norm_num⟩⟩

/-- Concrete Satake parameter $(2, 3, 5)$ over $\mathbb{Z}/7\mathbb{Z}$. -/
def satakeMod7 : SpinorSatake (ZMod 7) :=
  ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩, ⟨5, 3, by decide, by decide⟩⟩

/-- Concrete Satake parameter $(2, 3, 5)$ over $\mathbb{Z}/11\mathbb{Z}$. -/
def satakeMod11 : SpinorSatake (ZMod 11) :=
  ⟨⟨2, 6, by decide, by decide⟩, ⟨3, 4, by decide, by decide⟩, ⟨5, 9, by decide, by decide⟩⟩

/-- Ground field-exercise, $|W(\mathrm{GSp}_4)| = 8$ orbit, and pairing on `SpinorSatake`. -/
theorem ground_spinorSatake_props :
    ((regSatakeRat.alpha0 : ℚ) = 2 ∧ (regSatakeRat.alpha1 : ℚ) = 3 ∧
        (regSatakeRat.alpha2 : ℚ) = 5 ∧ regSatakeRat ≠ steinbergSatakeRat) ∧
      Function.Injective (fun w : Fin 8 => weylAct w regSatakeRat) ∧
      (HasCentralPairing steinbergSatakeRat siegelWeight33 2 1 ∧
        HasCentralPairing capSatakeRat siegelWeight33 2 ⟨8⁻¹, 8, by norm_num, by norm_num⟩ ∧
        HasCentralPairing satakeMod7 siegelWeight33 2 ⟨4, 2, by decide, by decide⟩ ∧
        HasCentralPairing satakeMod11 siegelWeight33 2 ⟨2, 6, by decide, by decide⟩) ∧
      IsRamanujanTempered unitSatakeRat := by
  refine ⟨⟨rfl, rfl, rfl, fun h => ?_⟩, ?_,
    ⟨⟨⟨le_rfl, le_rfl⟩, le_rfl, by norm_num [spinorSimil, steinbergSatakeRat, siegelWeight33]⟩,
      ⟨⟨le_rfl, le_rfl⟩, le_rfl, by norm_num [spinorSimil, capSatakeRat, siegelWeight33]⟩,
      ⟨⟨le_rfl, le_rfl⟩, le_rfl, by decide⟩, ⟨⟨le_rfl, le_rfl⟩, le_rfl, by decide⟩⟩, ?_⟩
  · have := congrArg (fun s => (s.alpha0 : ℚ)) h
    norm_num [regSatakeRat, steinbergSatakeRat] at this
  · let key : SpinorSatake ℚ → ℚ := fun s =>
      1000 * (s.alpha0 : ℚ) + (11 - (s.alpha0 : ℚ)) * ((s.alpha1 : ℚ) - (s.alpha2 : ℚ))
    have hsm : StrictMono (key ∘ fun w : Fin 8 => weylAct w regSatakeRat) := by
      refine Fin.strictMono_iff_lt_succ.mpr (fun i => ?_)
      fin_cases i
      · norm_num [key, weylAct, weylSwap, regSatakeRat]
      · norm_num [key, weylAct, weylSwap, weylInv1, regSatakeRat]
      · norm_num [key, weylAct, weylSwap, weylInv1, regSatakeRat]
      · norm_num [key, weylAct, weylSwap, weylInv1, regSatakeRat]
      · norm_num [key, weylAct, weylSwap, weylInv1, regSatakeRat]
      · norm_num [key, weylAct, weylSwap, weylInv1, weylLongest, regSatakeRat]
      · norm_num [key, weylAct, weylSwap, weylLongest, regSatakeRat]
    exact Function.Injective.of_comp hsm.injective
  · unfold IsRamanujanTempered
    norm_num [beta1, beta2, beta3, beta4, unitSatakeRat]

/-- Ground unramified Weil-Deligne pair over $\mathbb{Q}$ at $q_p = 5$. -/
def unramifPairRat : WeilDeligneG4 ℚ := mkUnramifPair regSatakeRat 5

/-- Ground Klingen rank-$1$ Weil-Deligne pair over $\mathbb{Q}$ at $q_p = 3$. -/
def klingenPairRat : WeilDeligneG4 ℚ :=
  mkKlingenPair ⟨2, 2⁻¹, by norm_num, by norm_num⟩ 1 1 3 ⟨3, 3⁻¹, by norm_num, by norm_num⟩

/-- Ground Siegel rank-$2$ Weil-Deligne pair over $\mathbb{Q}$ at $q_p = 3$. -/
def siegelPairRat : WeilDeligneG4 ℚ :=
  mkSiegelPair 1 ⟨2, 2⁻¹, by norm_num, by norm_num⟩ 1 3 ⟨3, 3⁻¹, by norm_num, by norm_num⟩

/-- Ground Steinberg rank-$3$ Weil-Deligne pair over $\mathbb{Q}$ at $q_p = 2$. -/
def steinbergPairRat : WeilDeligneG4 ℚ :=
  mkSteinbergPair 1 1 1 2 ⟨2, 2⁻¹, by norm_num, by norm_num⟩

/-- Ground unramified Weil-Deligne pair over $\mathbb{Z}/7\mathbb{Z}$ at $q_p = 5$. -/
def unramifPairMod7 : WeilDeligneG4 (ZMod 7) := mkUnramifPair satakeMod7 5

/-- Ground Steinberg Weil-Deligne pair over $\mathbb{Z}/11\mathbb{Z}$ at $q_p = 2$. -/
def steinbergPairMod11 : WeilDeligneG4 (ZMod 11) :=
  mkSteinbergPair 1 1 1 2 ⟨2, 6, by decide, by decide⟩

/-- Ground exercise of all four `WeilDeligneG4` fields and all four Gan-Takeda regimes. -/
theorem ground_weilDeligneG4_regimes :
    (unramifPairRat.qCard = 5 ∧ unramifPairRat.simil = 60 ∧
        unramifPairRat.monod = 0 ∧ unramifPairRat.frob 0 0 = 2) ∧
      (IsUnramifRegime unramifPairRat ∧ IsKlingenRegime klingenPairRat ∧
        IsSiegelRegime siegelPairRat ∧ IsSteinbergRegime steinbergPairRat) ∧
      (IsUnramifRegime unramifPairMod7 ∧ IsSteinbergRegime steinbergPairMod11) ∧
      unramifPairRat ≠ steinbergPairRat := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨⟨rfl, by norm_num [unramifPairRat, mkUnramifPair, spinorSimil, regSatakeRat], rfl, rfl⟩,
    ⟨(isUnramifRegime_mkUnramifPair regSatakeRat (by decide)).1,
      (isKlingenRegime_mkKlingenPair ⟨2, 2⁻¹, by norm_num, by norm_num⟩ 1 1
        (by decide) ⟨3, 3⁻¹, by norm_num, by norm_num⟩ rfl).1,
      (isSiegelRegime_mkSiegelPair 1 ⟨2, 2⁻¹, by norm_num, by norm_num⟩ 1
        (by decide) ⟨3, 3⁻¹, by norm_num, by norm_num⟩ rfl).1,
      (isSteinbergRegime_mkSteinbergPair 1 1 1
        (by decide) ⟨2, 2⁻¹, by norm_num, by norm_num⟩ rfl).1⟩,
    ⟨(isUnramifRegime_mkUnramifPair satakeMod7 (by decide)).1,
      (isSteinbergRegime_mkSteinbergPair 1 1 1
        (by decide) ⟨2, 6, by decide, by decide⟩ rfl).1⟩, fun h => ?_⟩
  have := congrArg WeilDeligneG4.qCard h
  norm_num [unramifPairRat, steinbergPairRat, mkUnramifPair, mkSteinbergPair] at this

/-- Ground unramified local automorphic representation over $\mathbb{Q}$ at $p = 5 \nmid 6$. -/
def unramifRepRat : LocalRepG4 ℚ := ⟨5, 7, 6, vectorWeight53, regSatakeRat, 0, 0⟩

/-- Ground Steinberg ramified local representation over $\mathbb{Q}$ at $p = 2 \mid 8$. -/
def steinbergRepRat : LocalRepG4 ℚ := ⟨2, 7, 8, siegelWeight33, steinbergSatakeRat, 1, 1⟩

/-- Ground unramified local automorphic representation over $\mathbb{Z}/11\mathbb{Z}$ at $p = 5$. -/
def unramifRepMod11 : LocalRepG4 (ZMod 11) := ⟨5, 7, 6, siegelWeight33, satakeMod11, 0, 0⟩

/-- Non-diagonal symplectic Galois Weil-Deligne pair over $\mathbb{Q}$ via $T(1)$. -/
def conjPairRat : WeilDeligneG4 ℚ :=
  ⟨sympTransvec (1 : ℚ) * (recGanTakeda unramifRepRat).frob * sympTransvec (-1 : ℚ),
    0, (recGanTakeda unramifRepRat).simil, 5⟩

/-- Ground `LocalRepG4` field checks, non-diagonal compatibility, and Steinberg purity. -/
theorem ground_localRepG4_compat :
    (unramifRepRat.primeP = 5 ∧ unramifRepRat.ellPrime = 7 ∧
        unramifRepRat.levelN = 6 ∧ unramifRepRat.weight = vectorWeight53) ∧
      (unramifRepRat.satake = regSatakeRat ∧ unramifRepRat.monodA = 0 ∧
        unramifRepRat.monodB = 0 ∧ unramifRepRat ≠ steinbergRepRat) ∧
      (conjPairRat.frob ≠ (recGanTakeda unramifRepRat).frob ∧ AvoidsCapRatio unramifRepRat ∧
        IsLanglandsCompat unramifRepRat conjPairRat ∧
        IsLanglandsCompat steinbergRepRat (recGanTakeda steinbergRepRat)) ∧
      (IsGloballyGeneric unramifRepMod11 ∧
        IsMonodPure steinbergSatakeRat siegelWeight33 2 3) := by
  have hrecU : recGanTakeda unramifRepRat = mkUnramifPair regSatakeRat 5 :=
    weilDeligneG4_ext rfl (subdiagMonod_zero_zero ℚ) rfl rfl
  have hcapU : AvoidsCapRatio unramifRepRat := fun _ =>
    ⟨by norm_num [unramifRepRat, regSatakeRat, beta1, beta2],
      by norm_num [unramifRepRat, regSatakeRat, beta2, beta3]⟩
  have hgenU : IsGloballyGeneric unramifRepRat :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨le_rfl, by decide⟩,
      ⟨hrecU ▸ (isUnramifRegime_mkUnramifPair regSatakeRat (by decide)).1.1, hcapU⟩,
      fun _ => ⟨rfl, rfl⟩⟩
  have hspConj : IsSymplecticPair conjPairRat := by
    have hprod := isSymplecticSimil_mul (isSymplecticSimil_mul
      (isSymplecticSimil_sympTransvec (1 : ℚ)) (satakeDiag_simil_det_trace regSatakeRat).1)
      (isSymplecticSimil_sympTransvec (-1 : ℚ))
    rw [one_mul, mul_one] at hprod
    exact ⟨⟨by decide, by simp [conjPairRat], by simp [conjPairRat]⟩,
      hprod, isInfinitesimalSymp_zero ℚ, (spinorSimil regSatakeRat).isUnit⟩
  have hisoConj : AreDeligneIso conjPairRat (recGanTakeda unramifRepRat) := by
    refine ⟨rfl, rfl, transvecUnit (-1 : ℚ), ?_, by simp [hrecU, conjPairRat, mkUnramifPair]⟩
    change sympTransvec (-1 : ℚ) *
      (sympTransvec (1 : ℚ) * (recGanTakeda unramifRepRat).frob * sympTransvec (-1 : ℚ)) =
      (recGanTakeda unramifRepRat).frob * sympTransvec (-1 : ℚ)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sympTransvec_mul, neg_add_cancel,
      sympTransvec_zero, one_mul]
  have hgenSt : IsGloballyGeneric steinbergRepRat := by
    have hst := (isSteinbergRegime_mkSteinbergPair (K := ℚ) 1 1 1 (qCard := 2)
      (by decide) ⟨2, 2⁻¹, by norm_num, by norm_num⟩ rfl).1.1
    exact ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨le_rfl, le_rfl⟩,
      ⟨hst, fun ⟨ha0, _⟩ => by norm_num [steinbergRepRat] at ha0⟩,
      fun hdvd => (hdvd ⟨4, rfl⟩).elim⟩
  have hrecM : recGanTakeda unramifRepMod11 = mkUnramifPair satakeMod11 5 :=
    weilDeligneG4_ext rfl (subdiagMonod_zero_zero (ZMod 11)) rfl rfl
  have hgenMod11 : IsGloballyGeneric unramifRepMod11 :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨le_rfl, le_rfl⟩,
      ⟨hrecM ▸ (isUnramifRegime_mkUnramifPair satakeMod11 (by decide)).1.1,
        fun _ => ⟨by decide, by decide⟩⟩, fun _ => ⟨rfl, rfl⟩⟩
  have hpure := (weight_monodromy_purity_steinberg_klingen (K := ℚ) (wt := siegelWeight33)
    ⟨le_rfl, le_rfl⟩ (by decide : 2 ≤ 2) ⟨2, 2⁻¹, by norm_num, by norm_num⟩ 1
    ⟨2, 2⁻¹, by norm_num, by norm_num⟩ 1 rfl
    (by norm_num [motivicWeight, siegelWeight33])
    (by norm_num [motivicWeight, siegelWeight33])).1
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, fun h => ?_⟩,
    ⟨fun hfeq => ?_, hcapU, ⟨hgenU, hspConj, hisoConj⟩,
      ⟨hgenSt, hgenSt.2.2.1.1, areDeligneIso_refl _⟩⟩, ⟨hgenMod11, hpure⟩⟩
  · have := congrArg LocalRepG4.primeP h
    norm_num [unramifRepRat, steinbergRepRat] at this
  · have h03 := congrArg (fun M => M 0 3) hfeq
    dsimp only [conjPairRat] at h03
    rw [mul4_apply, mul4_apply, mul4_apply, mul4_apply, mul4_apply] at h03
    dsimp only [sympTransvec, recGanTakeda, unramifRepRat, satakeDiag, Matrix.diagonal_apply,
      Matrix.of_apply, vec4, beta1, beta4, regSatakeRat] at h03
    norm_num at h03

/-- **Sharpness 1**: $\mathrm{diag}(1, 2, 3, 5)$ admits no symplectic similitude multiplier. -/
theorem sharpness_nonsymplectic_diag :
    IsUnit (Matrix.diagonal (vec4 (1 : ℚ) 2 3 5)).det ∧
      ¬ ∃ μ : ℚ, IsSymplecticSimil (Matrix.diagonal (vec4 (1 : ℚ) 2 3 5)) μ := by
  refine ⟨?_, fun ⟨μ, hμ⟩ => ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    exact isUnit_iff_ne_zero.mpr (by norm_num [vec4])
  · obtain ⟨h03, h12⟩ := (diag_symplecticSimil_iff_and_det (vec4 (1 : ℚ) 2 3 5) μ).1.mp hμ
    dsimp only [vec4] at h03 h12
    linarith

/-- **Sharpness 2**: at $q_p = 1$, $(I_4, I_4)$ commutes yet $I_4^4 \neq 0$ and trace is $4$. -/
theorem sharpness_qCard_one_nonnilpotent :
    (1 : Matrix (Fin 4) (Fin 4) ℚ) * (1 : Matrix (Fin 4) (Fin 4) ℚ) =
        ((1 : ℕ) : ℚ) • ((1 : Matrix (Fin 4) (Fin 4) ℚ) * (1 : Matrix (Fin 4) (Fin 4) ℚ)) ∧
      ((1 : Matrix (Fin 4) (Fin 4) ℚ) ^ 4 ≠ 0) ∧
      ((1 : Matrix (Fin 4) (Fin 4) ℚ) * (1 : Matrix (Fin 4) (Fin 4) ℚ)).trace = 4 := by
  refine ⟨by simp, fun h0 => ?_, ?_⟩
  · have h00 := congrArg (fun M => M 0 0) h0
    norm_num at h00
  · rw [mul_one, Matrix.trace_one, Fintype.card_fin]
    norm_num

/-- **Sharpness 3**: Saito-Kurokawa `capSatakeRat` obeys $s_1(s) = s$ yet fails Ramanujan. -/
theorem sharpness_saitoKurokawa_untempered :
    weylSwap capSatakeRat = capSatakeRat ∧ IsSymplecticSimil (satakeDiag capSatakeRat) 1 ∧
      beta1 capSatakeRat * beta4 capSatakeRat = 1 ∧ ¬ IsRamanujanTempered capSatakeRat := by
  have hsim1 : (spinorSimil capSatakeRat : ℚ) = 1 := by norm_num [spinorSimil, capSatakeRat]
  have hsp := (satakeDiag_simil_det_trace capSatakeRat).1
  have h14 := (spinor_roots_pairing_and_sum capSatakeRat).1
  rw [hsim1] at hsp h14
  refine ⟨rfl, hsp, h14, fun htemp => ?_⟩
  have hb1 := htemp.1
  norm_num [beta1, capSatakeRat] at hb1

/-- **Sharpness 4**: non-isotropic subdiagonal Jordan block fails `IsInfinitesimalSymp`. -/
theorem sharpness_nonisotropic_monodromy :
    let nBad : Matrix (Fin 4) (Fin 4) ℚ :=
      Matrix.of (vec4 (vec4 0 0 0 0) (vec4 1 0 0 0) (vec4 0 1 0 0) (vec4 0 0 1 0))
    satakeDiag steinbergSatakeRat * nBad = (2 : ℚ) • (nBad * satakeDiag steinbergSatakeRat) ∧
      nBad ^ 3 ≠ 0 ∧ nBad ^ 4 = 0 ∧ ¬ IsInfinitesimalSymp nBad := by
  intro nBad
  have hn2 : nBad ^ 2 = Matrix.of
      (vec4 (vec4 0 0 0 0) (vec4 0 0 0 0) (vec4 1 0 0 0) (vec4 0 1 0 0)) := by
    dsimp only [nBad]
    rw [pow_two, vec4_mat_mul]
    exact mat4_of_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, fun h0 => ?_, ?_, fun hiso => ?_⟩
  · dsimp only [nBad]
    rw [satakeDiag, diagonal_eq_vec4, vec4_mat_mul, vec4_mat_mul, vec4_mat_smul]
    exact mat4_of_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [beta1, beta2, steinbergSatakeRat, vec4]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [beta2, beta3, steinbergSatakeRat, vec4])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [beta3, beta4, steinbergSatakeRat, vec4]) (by norm_num)
  · have h30 := congrArg (fun M => M 3 0) h0
    rw [pow_succ nBad 2, hn2, mul4_apply] at h30
    dsimp only [nBad, Matrix.of_apply, vec4, Matrix.zero_apply] at h30
    norm_num at h30
  · rw [show nBad ^ 4 = nBad ^ 2 * nBad ^ 2 by rw [← pow_add], hn2, zero_eq_mat4 ℚ, vec4_mat_mul]
    exact mat4_of_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h02 := congrArg (fun M => M 0 2) hiso
    unfold IsInfinitesimalSymp at hiso
    rw [Matrix.add_apply, mul4_apply, mul4_apply] at h02
    dsimp only [nBad, sympForm4, Matrix.transpose_apply, Matrix.of_apply, vec4,
      Matrix.zero_apply] at h02
    norm_num at h02

/-- **Sharpness 5**: in $\mathbb{Z}/7\mathbb{Z}$ at $q_p = 2$, Steinberg has $\beta_1 = \beta_4$. -/
theorem sharpness_char_seven_steinberg :
    let w7 : WeilDeligneG4 (ZMod 7) := mkSteinbergPair 1 1 1 2 ⟨2, 4, by decide, by decide⟩
    IsSteinbergRegime w7 ∧ w7.frob 0 0 = w7.frob 3 3 := by
  intro w7
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨(isSteinbergRegime_mkSteinbergPair 1 1 1 (by decide)
    ⟨2, 4, by decide, by decide⟩ rfl).1, by decide⟩

end NumberTheory.Automorphic.UnramifCompatG4
