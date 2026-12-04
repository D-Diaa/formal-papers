module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Ribet Lattices, Rescaled Generalized Matrix Algebras, and Non-Split Extensions

This module formalizes Eric Urban's `(2 + 2)`-block symplectic lattice filtration and residual
non-splitting theory on `GSp_4` (E. Urban, *Compos. Math.* **118** (1999), Proposition 2.2 and
Theorem 1.1; *Duke Math. J.* **106** (2001), Section 5.2 and Theorem A; T. Berger and K. Klosin,
*Amer. J. Math.* **135** (2013), Section 3 and Theorem 1.1):

1. **Alternating `2 × 2` form, symplectic adjugate, and `(2 + 2)` rescaled forms**: `matTwo`,
   `stdAlt`, `sympAdj`, `orthSymp`, `rescaledSymp`, `dualSymp`, and `fromBlocks_orthSymp_iff`.
2. **Urban's `(2 + 2)` adapted generalized matrix algebra and congruence reduction**: `AdaptedMat`,
   `toUpperMat`, `toLowerMat`, `adaptedAlg`, `adaptedTrace`, `diagLeftHom`, `diagRightHom`,
   `IsUrbanSymp`, `isUrbanSymp_mul`, and `mod_duality_of_isUrbanSymp`.
3. **Extension cocycles, coboundaries, and Urban's symplectic non-splitting theorems**:
   `IsIntertwiner`, `HasScalarComm`, `IsExtCocycle`, `extCobound`, `IsExtCobound`, `SympLattice`,
   `IsSympRep`, `conjSympLat`, `isExtCobound_upperCocycle_iff_lower`,
   `urban_nonsplit_of_minimal_lattice`, and `urban_nonsplit_of_torus_sep`.
4. **Closed ground realizations and sharpness**: `mod25Lattice` over `ZMod 25` (`w = 5`),
   `mod49Lattice` over `ZMod 49` (`w = 7`), and three `sharpness_*` counterexamples.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory.GaloisDeformation.SymplecticLatExt

/-! ### 1. Alternating `2 × 2` form, symplectic adjugate, and `(2 + 2)` rescaled forms -/

/-- Entrywise extensionality on `2 × 2` matrices from the four `(0/1, 0/1)` entries. -/
theorem ext_fin_two {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01]
  · fin_cases j
    exacts [h10, h11]

section MatTwoBasic

variable {R : Type*}

/-- Explicit `2 × 2` matrix constructor from four entries `(a, b, c, d)`. -/
def matTwo (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

/-- Upper-left `(0, 0)`-entry of `matTwo a b c d`. -/
@[scoped simp] theorem matTwo_zero_zero (a b c d : R) : matTwo a b c d 0 0 = a := rfl

/-- Upper-right `(0, 1)`-entry of `matTwo a b c d`. -/
@[scoped simp] theorem matTwo_zero_one (a b c d : R) : matTwo a b c d 0 1 = b := rfl

/-- Lower-left `(1, 0)`-entry of `matTwo a b c d`. -/
@[scoped simp] theorem matTwo_one_zero (a b c d : R) : matTwo a b c d 1 0 = c := rfl

/-- Lower-right `(1, 1)`-entry of `matTwo a b c d`. -/
@[scoped simp] theorem matTwo_one_one (a b c d : R) : matTwo a b c d 1 1 = d := rfl

/-- Transpose of `matTwo a b c d`. -/
@[scoped simp] theorem transpose_matTwo (a b c d : R) : (matTwo a b c d)ᵀ = matTwo a c b d :=
  ext_fin_two rfl rfl rfl rfl

end MatTwoBasic

section AlternatingForms

variable {R : Type*} [CommRing R]

/-- The all-zero `2 × 2` matrix via `matTwo`. -/
@[scoped simp] theorem matTwo_zero : matTwo (0 : R) 0 0 0 = 0 := ext_fin_two rfl rfl rfl rfl

/-- Identity `2 × 2` matrix via `matTwo`. -/
@[scoped simp] theorem matTwo_one : matTwo (1 : R) 0 0 1 = 1 := ext_fin_two rfl rfl rfl rfl

/-- Entrywise addition of two `matTwo` matrices. -/
@[scoped simp] theorem matTwo_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matTwo a₁ b₁ c₁ d₁ + matTwo a₂ b₂ c₂ d₂ =
      matTwo (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) :=
  ext_fin_two rfl rfl rfl rfl

/-- Scalar multiplication on `matTwo a b c d`. -/
@[scoped simp] theorem smul_matTwo (s a b c d : R) :
    s • matTwo a b c d = matTwo (s * a) (s * b) (s * c) (s * d) :=
  ext_fin_two rfl rfl rfl rfl

/-- Explicit `2 × 2` multiplication formula for `matTwo`. -/
@[scoped simp] theorem matTwo_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matTwo a₁ b₁ c₁ d₁ * matTwo a₂ b₂ c₂ d₂ =
      matTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) :=
  ext_fin_two (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Trace formula `a + d` for `matTwo a b c d`. -/
@[scoped simp] theorem trace_matTwo (a b c d : R) : (matTwo a b c d).trace = a + d := by
  rw [Matrix.trace_fin_two]
  rfl

/-- Ring-homomorphism naturality of `matTwo`. -/
@[scoped simp] theorem map_matTwo {S : Type*} [CommRing S] (f : R →+* S) (a b c d : R) :
    (matTwo a b c d).map f = matTwo (f a) (f b) (f c) (f d) :=
  ext_fin_two rfl rfl rfl rfl

variable (R) in
/-- Standard `2 × 2` alternating symplectic matrix `J_2 = matTwo 0 1 (-1) 0`. -/
def stdAlt : Matrix (Fin 2) (Fin 2) R :=
  matTwo 0 1 (-1) 0

/-- Skew-symmetry `J_2^T = -J_2` of `stdAlt R`. -/
@[scoped simp] theorem transpose_stdAlt : (stdAlt R)ᵀ = -stdAlt R :=
  ext_fin_two (by simp [stdAlt]) (by simp [stdAlt]) (by simp [stdAlt]) (by simp [stdAlt])

/-- Square identity `J_2 * J_2 = -I_2` for `stdAlt R`. -/
@[scoped simp] theorem stdAlt_mul_stdAlt : stdAlt R * stdAlt R = -1 :=
  ext_fin_two (by simp [stdAlt]) (by simp [stdAlt]) (by simp [stdAlt]) (by simp [stdAlt])

/-- The determinant of `stdAlt R` equals `1`. -/
@[scoped simp] theorem det_stdAlt : (stdAlt R).det = 1 := by simp [stdAlt, Matrix.det_fin_two]

/-- Ring-homomorphism naturality of `stdAlt`. -/
@[scoped simp] theorem map_stdAlt {S : Type*} [CommRing S] (f : R →+* S) :
    (stdAlt R).map f = stdAlt S := by simp [stdAlt]

/-- Universal `GL_2 = GSp_2` identity `X^T J_2 X = det(X) J_2` over any commutative ring. -/
theorem transpose_mul_stdAlt_mul (X : Matrix (Fin 2) (Fin 2) R) :
    Xᵀ * stdAlt R * X = X.det • stdAlt R := by
  refine ext_fin_two ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, stdAlt]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, stdAlt]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, stdAlt]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, stdAlt]
    ring

/-- Dual `GL_2 = GSp_2` identity `X J_2 X^T = det(X) J_2` over any commutative ring. -/
theorem mul_stdAlt_mul_transpose (X : Matrix (Fin 2) (Fin 2) R) :
    X * stdAlt R * Xᵀ = X.det • stdAlt R := by
  have h := transpose_mul_stdAlt_mul Xᵀ
  rwa [Matrix.transpose_transpose, Matrix.det_transpose] at h

/-- Symplectic adjugate involution `X^* = -J_2 X^T J_2` on `2 × 2` matrices. -/
def sympAdj (X : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  -stdAlt R * Xᵀ * stdAlt R

/-- Negation linearity `sympAdj (-X) = -sympAdj X`. -/
@[scoped simp] theorem sympAdj_neg (X : Matrix (Fin 2) (Fin 2) R) : sympAdj (-X) = -sympAdj X := by
  simp [sympAdj]

/-- Involutive law `(X^*)^* = X` for `sympAdj`. -/
@[scoped simp] theorem sympAdj_sympAdj (X : Matrix (Fin 2) (Fin 2) R) : sympAdj (sympAdj X) = X :=
  ext_fin_two (by simp [sympAdj, Matrix.mul_apply, Fin.sum_univ_two, stdAlt])
    (by simp [sympAdj, Matrix.mul_apply, Fin.sum_univ_two, stdAlt])
    (by simp [sympAdj, Matrix.mul_apply, Fin.sum_univ_two, stdAlt])
    (by simp [sympAdj, Matrix.mul_apply, Fin.sum_univ_two, stdAlt])

/-- Left adjugate identity `X^* * X = det(X) • 1` for `sympAdj`. -/
theorem sympAdj_mul_self (X : Matrix (Fin 2) (Fin 2) R) : sympAdj X * X = X.det • 1 := by
  trans -stdAlt R * (Xᵀ * stdAlt R * X)
  · simp [sympAdj, Matrix.mul_assoc]
  · rw [transpose_mul_stdAlt_mul, Matrix.mul_smul, Matrix.neg_mul, stdAlt_mul_stdAlt, neg_neg]

/-- Right adjugate identity `X * X^* = det(X) • 1` for `sympAdj`. -/
theorem self_mul_sympAdj (X : Matrix (Fin 2) (Fin 2) R) : X * sympAdj X = X.det • 1 := by
  trans -(X * stdAlt R * Xᵀ) * stdAlt R
  · simp [sympAdj, Matrix.mul_assoc]
  · rw [mul_stdAlt_mul_transpose, Matrix.neg_mul, Matrix.smul_mul, stdAlt_mul_stdAlt, smul_neg,
      neg_neg]

/-- Intertwining identity `(X^*)^T J_2 = J_2 X` linking `sympAdj` and `stdAlt`. -/
theorem transpose_sympAdj_mul_stdAlt (X : Matrix (Fin 2) (Fin 2) R) :
    (sympAdj X)ᵀ * stdAlt R = stdAlt R * X := by
  trans (-stdAlt R) * X * (stdAlt R * stdAlt R)
  · simp [sympAdj, Matrix.mul_assoc]
  · rw [stdAlt_mul_stdAlt, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, neg_neg]

/-- Left cancellation of `A^T J_2` whenever `det(A)` is a unit in `R`. -/
theorem eq_zero_of_transpose_stdAlt_mul {A B : Matrix (Fin 2) (Fin 2) R}
    (hA : IsUnit A.det) (hAB : Aᵀ * stdAlt R * B = 0) : B = 0 := by
  rcases hA with ⟨u, hu⟩
  have hprod : (sympAdj A)ᵀ * Aᵀ = (↑u : R) • 1 := by
    rw [← Matrix.transpose_mul, self_mul_sympAdj, ← hu, Matrix.transpose_smul, Matrix.transpose_one]
  have hJB : stdAlt R * B = 0 := by
    have h1 : (sympAdj A)ᵀ * (Aᵀ * stdAlt R * B) = 0 := by rw [hAB, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hprod, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul] at h1
    have hsm := congrArg (fun M ↦ (↑u⁻¹ : R) • M) h1
    rwa [smul_smul, Units.inv_mul, one_smul, smul_zero] at hsm
  simpa [Matrix.neg_mul, ← Matrix.mul_assoc, stdAlt_mul_stdAlt] using
    congrArg (fun M ↦ -stdAlt R * M) hJB

variable (R) in
/-- Orthogonal-symplectic `(2 ⊕ 2)` alternating matrix `J_4 = J_2 ⊕ J_2`. -/
def orthSymp : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (stdAlt R) 0 0 (stdAlt R)

/-- Skew-symmetry `J_4^T = -J_4` of `orthSymp R`. -/
@[scoped simp] theorem transpose_orthSymp : (orthSymp R)ᵀ = -orthSymp R := by
  simp [orthSymp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Square identity `J_4 * J_4 = -I_4` of `orthSymp R`. -/
@[scoped simp] theorem orthSymp_mul_orthSymp : orthSymp R * orthSymp R = -1 := by
  rw [orthSymp, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
  simp

/-- The determinant of `orthSymp R` equals `1`. -/
@[scoped simp] theorem det_orthSymp : (orthSymp R).det = 1 := by
  rw [orthSymp, Matrix.det_fromBlocks_zero₁₂, det_stdAlt, mul_one]

/-- Urban's upper-rescaled degenerating `(2 ⊕ 2)` alternating form `J^{(w)} = w J_2 ⊕ J_2`. -/
def rescaledSymp (w : R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (w • stdAlt R) 0 0 (stdAlt R)

/-- Urban's dual lower-rescaled `(2 ⊕ 2)` alternating form `J_{(w)} = J_2 ⊕ w J_2`. -/
def dualSymp (w : R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (stdAlt R) 0 0 (w • stdAlt R)

/-- At scale `w = 1`, `dualSymp` specializes to `orthSymp R`. -/
@[scoped simp] theorem dualSymp_one : dualSymp (1 : R) = orthSymp R := by
  simp [dualSymp, orthSymp]

/-- Skew-symmetry of `rescaledSymp w`. -/
@[scoped simp] theorem transpose_rescaledSymp (w : R) : (rescaledSymp w)ᵀ = -rescaledSymp w := by
  simp [rescaledSymp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Determinant `(rescaledSymp w).det = w ^ 2` showing degeneracy modulo `(w)`. -/
@[scoped simp] theorem det_rescaledSymp (w : R) : (rescaledSymp w).det = w ^ 2 := by
  rw [rescaledSymp, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, det_stdAlt]
  ring

/-- Four-block characterization of `M^T J_4 M = ν • J_4` for `M = fromBlocks A B C D`. -/
theorem fromBlocks_orthSymp_iff (A B C D : Matrix (Fin 2) (Fin 2) R) (ν : R) :
    (Matrix.fromBlocks A B C D)ᵀ * orthSymp R * Matrix.fromBlocks A B C D = ν • orthSymp R ↔
      Aᵀ * stdAlt R * A + Cᵀ * stdAlt R * C = ν • stdAlt R ∧
        Aᵀ * stdAlt R * B + Cᵀ * stdAlt R * D = 0 ∧
        Dᵀ * stdAlt R * D + Bᵀ * stdAlt R * B = ν • stdAlt R := by
  rw [orthSymp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, add_zero, zero_add, smul_zero]
  constructor
  · rintro ⟨h11, h12, _, h22⟩
    exact ⟨h11, h12, add_comm (Bᵀ * stdAlt R * B) (Dᵀ * stdAlt R * D) ▸ h22⟩
  · rintro ⟨h11, h12, h22⟩
    refine ⟨h11, h12, ?_, add_comm (Dᵀ * stdAlt R * D) (Bᵀ * stdAlt R * B) ▸ h22⟩
    have htr := congrArg Matrix.transpose h12
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_stdAlt, Matrix.transpose_zero, Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.mul_assoc, ← neg_add, neg_eq_zero] at htr
    exact htr

end AlternatingForms

/-! ### 2. Urban's `(2 + 2)` adapted generalized matrix algebra and congruence reduction -/

section AdaptedAlgebra

/-- Element of Urban's `(2 + 2)` adapted generalized matrix algebra at scale `w ∈ R`. -/
structure AdaptedMat {R : Type*} (w : R) where
  /-- Upper-left `2 × 2` diagonal block `A`. -/
  upperLeft : Matrix (Fin 2) (Fin 2) R
  /-- Upper-right `2 × 2` extension block `B`. -/
  upperRight : Matrix (Fin 2) (Fin 2) R
  /-- Rescaled lower-left `2 × 2` dual extension block `C`. -/
  lowerLeft : Matrix (Fin 2) (Fin 2) R
  /-- Lower-right `2 × 2` diagonal block `D`. -/
  lowerRight : Matrix (Fin 2) (Fin 2) R

/-- Extensionality for `AdaptedMat w`. -/
@[scoped ext] theorem adaptedMat_ext {R : Type*} {w : R} {x y : AdaptedMat w}
    (hUL : x.upperLeft = y.upperLeft) (hUR : x.upperRight = y.upperRight)
    (hLL : x.lowerLeft = y.lowerLeft) (hLR : x.lowerRight = y.lowerRight) : x = y := by
  cases x
  cases y
  congr

/-- Ring structure on `AdaptedMat w` encoding `(2 + 2)` generalized matrix multiplication. -/
scoped instance instAdaptedRing {R : Type*} [CommRing R] (w : R) : Ring (AdaptedMat w) where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add x y := ⟨x.1 + y.1, x.2 + y.2, x.3 + y.3, x.4 + y.4⟩
  neg x := ⟨-x.1, -x.2, -x.3, -x.4⟩
  sub x y := ⟨x.1 - y.1, x.2 - y.2, x.3 - y.3, x.4 - y.4⟩
  mul x y := ⟨x.1 * y.1 + w • (x.2 * y.3), x.1 * y.2 + x.2 * y.4,
    x.3 * y.1 + x.4 * y.3, w • (x.3 * y.2) + x.4 * y.4⟩
  nsmul n x := ⟨n • x.1, n • x.2, n • x.3, n • x.4⟩
  zsmul n x := ⟨n • x.1, n • x.2, n • x.3, n • x.4⟩
  natCast n := ⟨n, 0, 0, n⟩
  intCast n := ⟨n, 0, 0, n⟩
  add_assoc _ _ _ := adaptedMat_ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := adaptedMat_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := adaptedMat_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := adaptedMat_ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := adaptedMat_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := adaptedMat_ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero _ := adaptedMat_ext (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n _ := adaptedMat_ext (succ_nsmul _ n) (succ_nsmul _ n)
    (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := adaptedMat_ext (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n _ := adaptedMat_ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := adaptedMat_ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  natCast_zero := adaptedMat_ext Nat.cast_zero rfl rfl Nat.cast_zero
  natCast_succ n := adaptedMat_ext (Nat.cast_succ n) (add_zero 0).symm
    (add_zero 0).symm (Nat.cast_succ n)
  intCast_ofNat n := adaptedMat_ext (Int.cast_natCast n) rfl rfl (Int.cast_natCast n)
  intCast_negSucc n := adaptedMat_ext (Int.cast_negSucc n) neg_zero.symm
    neg_zero.symm (Int.cast_negSucc n)
  zero_mul x := adaptedMat_ext (show 0 * x.1 + w • (0 * x.3) = 0 by simp)
    (show 0 * x.2 + 0 * x.4 = 0 by simp) (show 0 * x.1 + 0 * x.3 = 0 by simp)
    (show w • (0 * x.2) + 0 * x.4 = 0 by simp)
  mul_zero x := adaptedMat_ext (show x.1 * 0 + w • (x.2 * 0) = 0 by simp)
    (show x.1 * 0 + x.2 * 0 = 0 by simp) (show x.3 * 0 + x.4 * 0 = 0 by simp)
    (show w • (x.3 * 0) + x.4 * 0 = 0 by simp)
  one_mul x := adaptedMat_ext (show 1 * x.1 + w • (0 * x.3) = x.1 by simp)
    (show 1 * x.2 + 0 * x.4 = x.2 by simp) (show 0 * x.1 + 1 * x.3 = x.3 by simp)
    (show w • (0 * x.2) + 1 * x.4 = x.4 by simp)
  mul_one x := adaptedMat_ext (show x.1 * 1 + w • (x.2 * 0) = x.1 by simp)
    (show x.1 * 0 + x.2 * 1 = x.2 by simp) (show x.3 * 1 + x.4 * 0 = x.3 by simp)
    (show w • (x.3 * 0) + x.4 * 1 = x.4 by simp)
  left_distrib x y z := adaptedMat_ext
    (show x.1 * (y.1 + z.1) + w • (x.2 * (y.3 + z.3)) =
        (x.1 * y.1 + w • (x.2 * y.3)) + (x.1 * z.1 + w • (x.2 * z.3)) by
      simp only [mul_add, smul_add]
      abel)
    (show x.1 * (y.2 + z.2) + x.2 * (y.4 + z.4) =
        (x.1 * y.2 + x.2 * y.4) + (x.1 * z.2 + x.2 * z.4) by
      simp only [mul_add]
      abel)
    (show x.3 * (y.1 + z.1) + x.4 * (y.3 + z.3) =
        (x.3 * y.1 + x.4 * y.3) + (x.3 * z.1 + x.4 * z.3) by
      simp only [mul_add]
      abel)
    (show w • (x.3 * (y.2 + z.2)) + x.4 * (y.4 + z.4) =
        (w • (x.3 * y.2) + x.4 * y.4) + (w • (x.3 * z.2) + x.4 * z.4) by
      simp only [mul_add, smul_add]
      abel)
  right_distrib x y z := adaptedMat_ext
    (show (x.1 + y.1) * z.1 + w • ((x.2 + y.2) * z.3) =
        (x.1 * z.1 + w • (x.2 * z.3)) + (y.1 * z.1 + w • (y.2 * z.3)) by
      simp only [add_mul, smul_add]
      abel)
    (show (x.1 + y.1) * z.2 + (x.2 + y.2) * z.4 =
        (x.1 * z.2 + x.2 * z.4) + (y.1 * z.2 + y.2 * z.4) by
      simp only [add_mul]
      abel)
    (show (x.3 + y.3) * z.1 + (x.4 + y.4) * z.3 =
        (x.3 * z.1 + x.4 * z.3) + (y.3 * z.1 + y.4 * z.3) by
      simp only [add_mul]
      abel)
    (show w • ((x.3 + y.3) * z.2) + (x.4 + y.4) * z.4 =
        (w • (x.3 * z.2) + x.4 * z.4) + (w • (y.3 * z.2) + y.4 * z.4) by
      simp only [add_mul, smul_add]
      abel)
  mul_assoc x y z := adaptedMat_ext
    (show (x.1 * y.1 + w • (x.2 * y.3)) * z.1 + w • ((x.1 * y.2 + x.2 * y.4) * z.3) =
        x.1 * (y.1 * z.1 + w • (y.2 * z.3)) + w • (x.2 * (y.3 * z.1 + y.4 * z.3)) by
      simp only [add_mul, mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      abel)
    (show (x.1 * y.1 + w • (x.2 * y.3)) * z.2 + (x.1 * y.2 + x.2 * y.4) * z.4 =
        x.1 * (y.1 * z.2 + y.2 * z.4) + x.2 * (w • (y.3 * z.2) + y.4 * z.4) by
      simp only [add_mul, mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
      abel)
    (show (x.3 * y.1 + x.4 * y.3) * z.1 + (w • (x.3 * y.2) + x.4 * y.4) * z.3 =
        x.3 * (y.1 * z.1 + w • (y.2 * z.3)) + x.4 * (y.3 * z.1 + y.4 * z.3) by
      simp only [add_mul, mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
      abel)
    (show w • ((x.3 * y.1 + x.4 * y.3) * z.2) + (w • (x.3 * y.2) + x.4 * y.4) * z.4 =
        w • (x.3 * (y.1 * z.2 + y.2 * z.4)) + x.4 * (w • (y.3 * z.2) + y.4 * z.4) by
      simp only [add_mul, mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      abel)

section AdaptedOps

variable {R : Type*} [CommRing R] {w : R}

/-- Blocks of `1 : AdaptedMat w`. -/
@[scoped simp] theorem one_blocks :
    (1 : AdaptedMat w).upperLeft = 1 ∧ (1 : AdaptedMat w).upperRight = 0 ∧
      (1 : AdaptedMat w).lowerLeft = 0 ∧ (1 : AdaptedMat w).lowerRight = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Upper-left block of a product in `AdaptedMat w`. -/
@[scoped simp] theorem mul_upperLeft (x y : AdaptedMat w) :
    (x * y).upperLeft = x.upperLeft * y.upperLeft + w • (x.upperRight * y.lowerLeft) := rfl

/-- Upper-right block of a product in `AdaptedMat w`. -/
@[scoped simp] theorem mul_upperRight (x y : AdaptedMat w) :
    (x * y).upperRight = x.upperLeft * y.upperRight + x.upperRight * y.lowerRight := rfl

/-- Lower-left block of a product in `AdaptedMat w`. -/
@[scoped simp] theorem mul_lowerLeft (x y : AdaptedMat w) :
    (x * y).lowerLeft = x.lowerLeft * y.upperLeft + x.lowerRight * y.lowerLeft := rfl

/-- Lower-right block of a product in `AdaptedMat w`. -/
@[scoped simp] theorem mul_lowerRight (x y : AdaptedMat w) :
    (x * y).lowerRight = w • (x.lowerLeft * y.upperRight) + x.lowerRight * y.lowerRight := rfl

/-- Upper-adapted `4 × 4` block realization `fromBlocks A B (w • C) D` on `R^2 ⊕ R^2`. -/
def toUpperMat (x : AdaptedMat w) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks x.upperLeft x.upperRight (w • x.lowerLeft) x.lowerRight

/-- Dual lower-adapted `4 × 4` block realization `fromBlocks A (w • B) C D`. -/
def toLowerMat (x : AdaptedMat w) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks x.upperLeft (w • x.upperRight) x.lowerLeft x.lowerRight

/-- `toUpperMat` preserves multiplication. -/
@[scoped simp] theorem toUpperMat_mul (x y : AdaptedMat w) :
    toUpperMat (x * y) = toUpperMat x * toUpperMat y := by
  simp [toUpperMat, Matrix.fromBlocks_multiply, smul_add]

/-- `toLowerMat` preserves multiplication. -/
@[scoped simp] theorem toLowerMat_mul (x y : AdaptedMat w) :
    toLowerMat (x * y) = toLowerMat x * toLowerMat y := by
  simp [toLowerMat, Matrix.fromBlocks_multiply, smul_add]

/-- Urban's basis-rescaling identity intertwining a scale-`s` matrix with `toUpperMat` at `s^2`. -/
theorem toUpperMat_sq_intertwine (s : R) (x : AdaptedMat (s ^ 2)) :
    toUpperMat x * Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 (s • 1) =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 (s • 1) *
        Matrix.fromBlocks x.upperLeft (s • x.upperRight) (s • x.lowerLeft) x.lowerRight := by
  simp [toUpperMat, Matrix.fromBlocks_multiply, sq, mul_smul]

variable (w) in
/-- `R`-subalgebra of `4 × 4` block matrices whose lower-left block has entries in `(w)`. -/
def adaptedAlg : Subalgebra R (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) where
  carrier := {M | ∀ i j : Fin 2, M (Sum.inr i) (Sum.inl j) ∈ Ideal.span ({w} : Set R)}
  mul_mem' {M N} hM hN i j := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    exact Ideal.add_mem _
      (Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (hM i k))
      (Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hN k j))
  one_mem' _ _ := by simp [Matrix.one_apply_ne]
  add_mem' hM hN i j := Ideal.add_mem _ (hM i j) (hN i j)
  zero_mem' _ _ := Ideal.zero_mem _
  algebraMap_mem' _ _ _ := by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne]

/-- Every upper-adapted matrix `toUpperMat x` belongs to `adaptedAlg w`. -/
theorem toUpperMat_mem_adaptedAlg (x : AdaptedMat w) : toUpperMat x ∈ adaptedAlg w :=
  fun i j ↦ Ideal.mem_span_singleton.mpr ⟨x.lowerLeft i j, rfl⟩

/-- Trace `tr(A) + tr(D)` on `AdaptedMat w`. -/
def adaptedTrace (x : AdaptedMat w) : R :=
  x.upperLeft.trace + x.lowerRight.trace

/-- Matrix trace of `toUpperMat x` equals `adaptedTrace x`. -/
@[scoped simp] theorem trace_toUpperMat (x : AdaptedMat w) :
    (toUpperMat x).trace = adaptedTrace x := by
  simp [toUpperMat, adaptedTrace, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- Upper-left modulo-`I` ring homomorphism `AdaptedMat w →+* M_2(R ⧸ I)` when `w ∈ I`. -/
def diagLeftHom (I : Ideal R) (hw : w ∈ I) :
    AdaptedMat w →+* Matrix (Fin 2) (Fin 2) (R ⧸ I) where
  toFun x := x.upperLeft.map (Ideal.Quotient.mk I)
  map_one' := ext_fin_two (by simp) (by simp) (by simp) (by simp)
  map_zero' := ext_fin_two rfl rfl rfl rfl
  map_add' _ _ := Matrix.ext fun _ _ ↦ map_add (Ideal.Quotient.mk I) _ _
  map_mul' _ _ := Matrix.ext fun _ _ ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Ideal.Quotient.eq_zero_iff_mem.mpr hw]

/-- Lower-right modulo-`I` ring homomorphism `AdaptedMat w →+* M_2(R ⧸ I)` when `w ∈ I`. -/
def diagRightHom (I : Ideal R) (hw : w ∈ I) :
    AdaptedMat w →+* Matrix (Fin 2) (Fin 2) (R ⧸ I) where
  toFun x := x.lowerRight.map (Ideal.Quotient.mk I)
  map_one' := ext_fin_two (by simp) (by simp) (by simp) (by simp)
  map_zero' := ext_fin_two rfl rfl rfl rfl
  map_add' _ _ := Matrix.ext fun _ _ ↦ map_add (Ideal.Quotient.mk I) _ _
  map_mul' _ _ := Matrix.ext fun _ _ ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Ideal.Quotient.eq_zero_iff_mem.mpr hw]

/-- Modulo `I` (`w ∈ I`), `toUpperMat x` reduces to an upper-block-triangular matrix. -/
theorem map_toUpperMat_mod (I : Ideal R) (hw : w ∈ I) (x : AdaptedMat w) :
    (toUpperMat x).map (Ideal.Quotient.mk I) =
      Matrix.fromBlocks (diagLeftHom I hw x) (x.upperRight.map (Ideal.Quotient.mk I))
        0 (diagRightHom I hw x) := by
  rw [toUpperMat, Matrix.fromBlocks_map, Matrix.fromBlocks_inj]
  exact ⟨rfl, rfl, Matrix.ext fun _ _ ↦ by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hw], rfl⟩

/-- Modulo `I` (`w ∈ I`), `toLowerMat x` reduces to a lower-block-triangular matrix. -/
theorem map_toLowerMat_mod (I : Ideal R) (hw : w ∈ I) (x : AdaptedMat w) :
    (toLowerMat x).map (Ideal.Quotient.mk I) =
      Matrix.fromBlocks (diagLeftHom I hw x) 0
        (x.lowerLeft.map (Ideal.Quotient.mk I)) (diagRightHom I hw x) := by
  rw [toLowerMat, Matrix.fromBlocks_map, Matrix.fromBlocks_inj]
  exact ⟨rfl, Matrix.ext fun _ _ ↦ by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hw], rfl, rfl⟩

/-- Residual trace decomposition modulo `I` (`w ∈ I`). -/
theorem trace_diagLeftHom_add_diagRightHom (I : Ideal R) (hw : w ∈ I) (x : AdaptedMat w) :
    (diagLeftHom I hw x).trace + (diagRightHom I hw x).trace =
      Ideal.Quotient.mk I (adaptedTrace x) := by
  simp [diagLeftHom, diagRightHom, adaptedTrace, Matrix.trace_fin_two, map_add]

/-- Urban's three-block rescaled symplectic similitude condition with multiplier `ν ∈ R`. -/
def IsUrbanSymp (ν : R) (x : AdaptedMat w) : Prop :=
  x.upperLeftᵀ * stdAlt R * x.upperLeft + w • (x.lowerLeftᵀ * stdAlt R * x.lowerLeft) =
      ν • stdAlt R ∧
    x.upperLeftᵀ * stdAlt R * x.upperRight + x.lowerLeftᵀ * stdAlt R * x.lowerRight = 0 ∧
    x.lowerRightᵀ * stdAlt R * x.lowerRight + w • (x.upperRightᵀ * stdAlt R * x.upperRight) =
      ν • stdAlt R

/-- The identity `1 : AdaptedMat w` satisfies `IsUrbanSymp 1 1`. -/
theorem isUrbanSymp_one (w : R) : IsUrbanSymp (1 : R) (1 : AdaptedMat w) :=
  ⟨by simp [stdAlt], by simp, by simp [stdAlt]⟩

/-- Transposed off-diagonal relation `B^T J_2 A + D^T J_2 C = 0` from `IsUrbanSymp ν x`. -/
theorem urbanSymp_transpose_offDiag {ν : R} {x : AdaptedMat w} (hx : IsUrbanSymp ν x) :
    x.upperRightᵀ * stdAlt R * x.upperLeft + x.lowerRightᵀ * stdAlt R * x.lowerLeft = 0 := by
  have htr := congrArg Matrix.transpose hx.2.1
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_stdAlt, Matrix.transpose_zero, Matrix.mul_neg, Matrix.neg_mul,
    ← Matrix.mul_assoc, ← neg_add, neg_eq_zero] at htr
  exact htr

/-- Multiplicative closure of Urban's rescaled symplectic equations in `AdaptedMat w`. -/
theorem isUrbanSymp_mul {ν₁ ν₂ : R} {x y : AdaptedMat w}
    (hx : IsUrbanSymp ν₁ x) (hy : IsUrbanSymp ν₂ y) :
    IsUrbanSymp (ν₁ * ν₂) (x * y) := by
  have hx2T := urbanSymp_transpose_offDiag hx
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  let E1 := x.upperLeftᵀ * stdAlt R * x.upperLeft + w • (x.lowerLeftᵀ * stdAlt R * x.lowerLeft)
  let E2 := x.upperLeftᵀ * stdAlt R * x.upperRight + x.lowerLeftᵀ * stdAlt R * x.lowerRight
  let E2T := x.upperRightᵀ * stdAlt R * x.upperLeft + x.lowerRightᵀ * stdAlt R * x.lowerLeft
  let E3 := x.lowerRightᵀ * stdAlt R * x.lowerRight + w • (x.upperRightᵀ * stdAlt R * x.upperRight)
  refine ⟨?_, ?_, ?_⟩
  · trans y.upperLeftᵀ * E1 * y.upperLeft + w • (y.upperLeftᵀ * E2 * y.lowerLeft) +
        w • (y.lowerLeftᵀ * E2T * y.upperLeft) + w • (y.lowerLeftᵀ * E3 * y.lowerLeft)
    · simp only [E1, E2, E2T, E3, mul_upperLeft, mul_lowerLeft, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_smul, add_mul, mul_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, Matrix.mul_assoc]
      abel
    · simp only [E1, E2, E2T, E3, hx1, hx2, hx2T, hx3, Matrix.mul_zero, Matrix.zero_mul,
        smul_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_comm w ν₁, ← smul_add, hy1, smul_smul]
  · trans y.upperLeftᵀ * E1 * y.upperRight + y.upperLeftᵀ * E2 * y.lowerRight +
        w • (y.lowerLeftᵀ * E2T * y.upperRight) + y.lowerLeftᵀ * E3 * y.lowerRight
    · simp only [E1, E2, E2T, E3, mul_upperLeft, mul_upperRight, mul_lowerLeft, mul_lowerRight,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul, add_mul, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, Matrix.mul_assoc]
      abel
    · simp only [E1, E2, E2T, E3, hx1, hx2, hx2T, hx3, Matrix.mul_zero, Matrix.zero_mul,
        smul_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hy2]
  · trans y.lowerRightᵀ * E3 * y.lowerRight + w • (y.lowerRightᵀ * E2T * y.upperRight) +
        w • (y.upperRightᵀ * E2 * y.lowerRight) + w • (y.upperRightᵀ * E1 * y.upperRight)
    · simp only [E1, E2, E2T, E3, mul_upperRight, mul_lowerRight, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_smul, add_mul, mul_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, Matrix.mul_assoc]
      abel
    · simp only [E1, E2, E2T, E3, hx1, hx2, hx2T, hx3, Matrix.mul_zero, Matrix.zero_mul,
        smul_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_comm w ν₁, ← smul_add, hy3, smul_smul]

/-- Every `x : AdaptedMat w` satisfying `IsUrbanSymp ν x` preserves `rescaledSymp w`. -/
theorem toUpperMat_rescaledSymp {ν : R} {x : AdaptedMat w} (hx : IsUrbanSymp ν x) :
    (toUpperMat x)ᵀ * rescaledSymp w * toUpperMat x = ν • rescaledSymp w := by
  have hx2T := urbanSymp_transpose_offDiag hx
  rcases hx with ⟨hx1, hx2, hx3⟩
  rw [toUpperMat, rescaledSymp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
  simp only [Matrix.transpose_smul, Matrix.mul_zero, add_zero, zero_add, smul_zero,
    Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨?_, ?_, ?_, add_comm (w • (x.upperRightᵀ * stdAlt R * x.upperRight)) _ ▸ hx3⟩
  · rw [← smul_add, hx1, smul_comm]
  · rw [← smul_add, hx2, smul_zero]
  · rw [← smul_add, hx2T, smul_zero]

/-- Every `x : AdaptedMat w` satisfying `IsUrbanSymp ν x` preserves `dualSymp w`. -/
theorem toLowerMat_dualSymp {ν : R} {x : AdaptedMat w} (hx : IsUrbanSymp ν x) :
    (toLowerMat x)ᵀ * dualSymp w * toLowerMat x = ν • dualSymp w := by
  have hx2T := urbanSymp_transpose_offDiag hx
  rcases hx with ⟨hx1, hx2, hx3⟩
  rw [toLowerMat, dualSymp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
  simp only [Matrix.transpose_smul, Matrix.mul_zero, add_zero, zero_add, smul_zero,
    Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨hx1, ?_, ?_, ?_⟩
  · rw [← smul_add, hx2, smul_zero]
  · rw [← smul_add, hx2T, smul_zero]
  · rw [add_comm, ← smul_add, hx3, smul_comm]

/-- When `w` is regular in `R`, `IsUrbanSymp ν x` is equivalent to the `4 × 4` rescaled
symplectic similitude equation on `toUpperMat x`. -/
theorem isUrbanSymp_iff_rescaledSymp {ν : R} (hw : ∀ r : R, w * r = 0 → r = 0)
    (x : AdaptedMat w) :
    IsUrbanSymp ν x ↔ (toUpperMat x)ᵀ * rescaledSymp w * toUpperMat x = ν • rescaledSymp w := by
  refine ⟨toUpperMat_rescaledSymp, fun h ↦ ?_⟩
  rw [toUpperMat, rescaledSymp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at h
  rcases h with ⟨h11, h12, _, h22⟩
  simp only [Matrix.transpose_smul, Matrix.mul_zero, add_zero, zero_add, smul_zero,
    Matrix.smul_mul, Matrix.mul_smul] at h11 h12 h22
  refine ⟨?_, ?_, add_comm (w • (x.upperRightᵀ * stdAlt R * x.upperRight)) _ ▸ h22⟩
  · ext i j
    have hij := congrFun (congrFun h11 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    exact sub_eq_zero.mp (hw _ (by linear_combination hij))
  · ext i j
    have hij := congrFun (congrFun h12 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    exact hw _ (by linear_combination hij)

/-- Scalar determinant identities `det(A) + w det(C) = ν` and `det(D) + w det(B) = ν`. -/
theorem det_eq_of_isUrbanSymp {ν : R} {x : AdaptedMat w} (hx : IsUrbanSymp ν x) :
    x.upperLeft.det + w * x.lowerLeft.det = ν ∧
      x.lowerRight.det + w * x.upperRight.det = ν := by
  rcases hx with ⟨hx1, _, hx3⟩
  rw [transpose_mul_stdAlt_mul, transpose_mul_stdAlt_mul] at hx1 hx3
  have h1 := congrFun (congrFun hx1 0) 1
  have h3 := congrFun (congrFun hx3 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, stdAlt, matTwo_zero_one, smul_eq_mul,
    mul_one] at h1 h3
  exact ⟨h1, h3⟩

/-- Residual symplectic identities modulo `I` (`w ∈ I`): both diagonal blocks have determinant
`ν mod I`, and the off-diagonal blocks satisfy Urban's duality `C^T J_2 D = -A^T J_2 B`. -/
theorem mod_duality_of_isUrbanSymp (I : Ideal R) (hw : w ∈ I) {ν : R} {x : AdaptedMat w}
    (hx : IsUrbanSymp ν x) :
    (diagLeftHom I hw x).det = Ideal.Quotient.mk I ν ∧
      (diagRightHom I hw x).det = Ideal.Quotient.mk I ν ∧
      (x.lowerLeft.map (Ideal.Quotient.mk I))ᵀ * stdAlt (R ⧸ I) * diagRightHom I hw x =
        -(diagLeftHom I hw x)ᵀ * stdAlt (R ⧸ I) * x.upperRight.map (Ideal.Quotient.mk I) := by
  have hw0 : Ideal.Quotient.mk I w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hw
  obtain ⟨hd1, hd2⟩ := det_eq_of_isUrbanSymp hx
  refine ⟨?_, ?_, ?_⟩
  · simpa [diagLeftHom, RingHom.map_det, hw0] using congrArg (Ideal.Quotient.mk I) hd1
  · simpa [diagRightHom, RingHom.map_det, hw0] using congrArg (Ideal.Quotient.mk I) hd2
  · ext i j
    have hij := congrArg (Ideal.Quotient.mk I) (congrFun (congrFun hx.2.1 i) j)
    simp only [diagLeftHom, diagRightHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.map_apply, Matrix.zero_apply, Fin.sum_univ_two, stdAlt, matTwo_zero_zero,
      matTwo_zero_one, matTwo_one_zero, matTwo_one_one, map_add, map_mul, map_neg,
      map_zero, map_one] at hij ⊢
    linear_combination hij

end AdaptedOps

end AdaptedAlgebra

/-! ### 3. Extension cocycles, coboundaries, and Urban's symplectic non-splitting theorems -/

section LatticeExtensions

/-- Matrix intertwiner condition `ρ₁(g) X = X ρ₂(g)` for all `g : G`. -/
def IsIntertwiner {G S : Type*} [CommRing S]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (X : Matrix (Fin 2) (Fin 2) S) : Prop :=
  ∀ g : G, ρ₁ g * X = X * ρ₂ g

/-- The zero `2 × 2` matrix is always an intertwiner between `ρ₁` and `ρ₂`. -/
theorem isIntertwiner_zero {G S : Type*} [CommRing S]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S) : IsIntertwiner ρ₁ ρ₂ 0 := fun _ ↦ by simp

/-- Scalar-commutant condition `End_G(ρ) = S • I_2` on a `2 × 2` representation `ρ`. -/
def HasScalarComm {G S : Type*} [CommRing S] (ρ : G → Matrix (Fin 2) (Fin 2) S) : Prop :=
  ∀ X : Matrix (Fin 2) (Fin 2) S, IsIntertwiner ρ ρ X → ∃ c : S, X = c • 1

/-- Any `2 × 2` representation containing a regular torus matrix and `matTwo 0 (-1) 1 d` has
scalar commutant `S • I_2`. -/
theorem hasScalarComm_of_torus_and_rot {G S : Type*} [CommRing S]
    (ρ : G → Matrix (Fin 2) (Fin 2) S) (g₀ g₁ : G) {a₁ a₂ d : S}
    (hg₀ : ρ g₀ = matTwo a₁ 0 0 a₂) (ha : IsUnit (a₁ - a₂))
    (hg₁ : ρ g₁ = matTwo 0 (-1) 1 d) :
    HasScalarComm ρ := by
  intro X hX
  have h0 := hX g₀
  rw [hg₀] at h0
  have h01 := congrFun (congrFun h0 0) 1
  have h10 := congrFun (congrFun h0 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matTwo_zero_zero, matTwo_zero_one,
    matTwo_one_zero, matTwo_one_one, zero_mul, mul_zero, add_zero, zero_add] at h01 h10
  rcases ha with ⟨u, hu⟩
  have hx01 : X 0 1 = 0 := by
    have hsub : (a₁ - a₂) * X 0 1 = 0 := by linear_combination h01
    simpa [← mul_assoc, ← hu] using congrArg ((↑u⁻¹ : S) * ·) hsub
  have hx10 : X 1 0 = 0 := by
    have hsub : (a₁ - a₂) * X 1 0 = 0 := by linear_combination -h10
    simpa [← mul_assoc, ← hu] using congrArg ((↑u⁻¹ : S) * ·) hsub
  have h1 := congrFun (congrFun (hX g₁) 0) 1
  rw [hg₁] at h1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matTwo_zero_zero, matTwo_zero_one,
    matTwo_one_one, hx01, mul_zero, zero_mul, add_zero, zero_add] at h1
  have hdiag : X 1 1 = X 0 0 := by linear_combination -h1
  exact ⟨X 0 0, ext_fin_two (by simp) (by simp [hx01]) (by simp [hx10]) (by simp [hdiag])⟩

/-- Homogeneous matrix extension `1`-cocycle condition `B(g h) = ρ₁(g) B(h) + B(g) ρ₂(h)`. -/
def IsExtCocycle {G S : Type*} [Mul G] [CommRing S]
    (ρ₁ ρ₂ B : G → Matrix (Fin 2) (Fin 2) S) : Prop :=
  ∀ g h : G, B (g * h) = ρ₁ g * B h + B g * ρ₂ h

/-- Matrix extension `1`-coboundary `(g ↦ ρ₁(g) X - X ρ₂(g))` attached to `X ∈ M_2(S)`. -/
def extCobound {G S : Type*} [CommRing S]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (X : Matrix (Fin 2) (Fin 2) S) (g : G) :
    Matrix (Fin 2) (Fin 2) S :=
  ρ₁ g * X - X * ρ₂ g

/-- Evaluation simp rule for `extCobound`. -/
@[scoped simp] theorem extCobound_apply {G S : Type*} [CommRing S]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (X : Matrix (Fin 2) (Fin 2) S) (g : G) :
    extCobound ρ₁ ρ₂ X g = ρ₁ g * X - X * ρ₂ g := rfl

/-- Predicate asserting that `B` is an extension `1`-coboundary `g ↦ ρ₁(g) X - X ρ₂(g)`. -/
def IsExtCobound {G S : Type*} [CommRing S] (ρ₁ ρ₂ B : G → Matrix (Fin 2) (Fin 2) S) : Prop :=
  ∃ X : Matrix (Fin 2) (Fin 2) S, B = extCobound ρ₁ ρ₂ X

/-- Every principal `1`-coboundary between multiplicative maps satisfies `IsExtCocycle`. -/
theorem isExtCocycle_extCobound {G S : Type*} [Mul G] [CommRing S]
    {ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S}
    (h₁ : ∀ g h : G, ρ₁ (g * h) = ρ₁ g * ρ₁ h) (h₂ : ∀ g h : G, ρ₂ (g * h) = ρ₂ g * ρ₂ h)
    (X : Matrix (Fin 2) (Fin 2) S) :
    IsExtCocycle ρ₁ ρ₂ (extCobound ρ₁ ρ₂ X) := by
  intro g h
  simp only [extCobound_apply, h₁, h₂, mul_sub, sub_mul, Matrix.mul_assoc]
  abel

/-- The `S`-submodule of homogeneous extension `1`-cocycles in `G → Matrix (Fin 2) (Fin 2) S`. -/
def extCocycleMod {G S : Type*} [Mul G] [CommRing S]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S) : Submodule S (G → Matrix (Fin 2) (Fin 2) S) where
  carrier := {B | IsExtCocycle ρ₁ ρ₂ B}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ g h := by
    simp only [Pi.add_apply, h₁ g h, h₂ g h, mul_add, add_mul]
    abel
  smul_mem' _ _ hB g h := by
    simp only [Pi.smul_apply, hB g h, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- The `S`-submodule of extension `1`-coboundaries inside `G → Matrix (Fin 2) (Fin 2) S`. -/
def extCoboundMod {G S : Type*} [CommRing S]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S) : Submodule S (G → Matrix (Fin 2) (Fin 2) S) where
  carrier := {B | IsExtCobound ρ₁ ρ₂ B}
  zero_mem' := ⟨0, funext fun _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    refine ⟨X + Y, funext fun _ ↦ ?_⟩
    simp only [Pi.add_apply, extCobound_apply, mul_add, add_mul]
    abel
  smul_mem' := by
    rintro c _ ⟨X, rfl⟩
    refine ⟨c • X, funext fun _ ↦ ?_⟩
    simp only [Pi.smul_apply, extCobound_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Coboundary submodule inclusion `extCoboundMod ρ₁ ρ₂ ≤ extCocycleMod ρ₁ ρ₂`. -/
theorem extCoboundMod_le_extCocycleMod {G S : Type*} [Mul G] [CommRing S]
    {ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S}
    (h₁ : ∀ g h : G, ρ₁ (g * h) = ρ₁ g * ρ₁ h) (h₂ : ∀ g h : G, ρ₂ (g * h) = ρ₂ g * ρ₂ h) :
    extCoboundMod ρ₁ ρ₂ ≤ extCocycleMod ρ₁ ρ₂ := by
  rintro _ ⟨X, rfl⟩
  exact isExtCocycle_extCobound h₁ h₂ X

/-- Upper-block-unipotent `4 × 4` matrix `fromBlocks 1 X 0 1` parametrizing extension splittings. -/
def unipUpper {S : Type*} [CommRing S] (X : Matrix (Fin 2) (Fin 2) S) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) S :=
  Matrix.fromBlocks 1 X 0 1

/-- Multiplicative group law `unipUpper X * unipUpper Y = unipUpper (X + Y)`. -/
@[scoped simp] theorem unipUpper_mul {S : Type*} [CommRing S] (X Y : Matrix (Fin 2) (Fin 2) S) :
    unipUpper X * unipUpper Y = unipUpper (X + Y) := by
  simp [unipUpper, Matrix.fromBlocks_multiply, add_comm X Y]

/-- Unipotent conjugation splits `fromBlocks (ρ₁ g) (B g) 0 (ρ₂ g)` iff `B = extCobound ρ₁ ρ₂ X`. -/
theorem unipUpper_conj_diag_iff {G S : Type*} [CommRing S]
    (ρ₁ ρ₂ B : G → Matrix (Fin 2) (Fin 2) S) (X : Matrix (Fin 2) (Fin 2) S) :
    (∀ g : G,
      unipUpper X * Matrix.fromBlocks (ρ₁ g) (B g) 0 (ρ₂ g) * unipUpper (-X) =
        Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g)) ↔ B = extCobound ρ₁ ρ₂ X := by
  constructor
  · intro h
    ext g i j
    have hg := h g
    rw [unipUpper, unipUpper, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_inj] at hg
    have h12 := hg.2.1
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_one, add_mul,
      Matrix.mul_neg] at h12
    have hij := congrFun (congrFun h12 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij
    rw [extCobound_apply, Matrix.sub_apply]
    linear_combination hij
  · rintro rfl g
    rw [unipUpper, unipUpper, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_inj]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_one,
      add_mul, Matrix.mul_neg, extCobound_apply, Matrix.zero_mul, neg_zero]
    exact ⟨trivial, by abel, trivial, by simp⟩

/-- Symplectic lattice carrier pairing `rep : G → AdaptedMat w` and `mult : G → R`. -/
structure SympLattice (G R : Type*) (w : R) where
  /-- Adapted `(2 + 2)` matrix map `g ↦ (A(g), B(g), C(g), D(g))`. -/
  rep : G → AdaptedMat w
  /-- Symplectic similitude multiplier `g ↦ ν(g)`. -/
  mult : G → R

/-- Extensionality for `SympLattice G R w`. -/
@[scoped ext] theorem sympLattice_ext {G R : Type*} {w : R} {L₁ L₂ : SympLattice G R w}
    (hrep : L₁.rep = L₂.rep) (hmult : L₁.mult = L₂.mult) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr

section SympLatticeReductions

variable {G R : Type*} [CommRing R] {w : R}

/-- Residual upper-left `2 × 2` representation `g ↦ A(g) mod I`. -/
def resLeft (L : SympLattice G R w) (I : Ideal R) (g : G) : Matrix (Fin 2) (Fin 2) (R ⧸ I) :=
  (L.rep g).upperLeft.map (Ideal.Quotient.mk I)

/-- Residual lower-right `2 × 2` representation `g ↦ D(g) mod I`. -/
def resRight (L : SympLattice G R w) (I : Ideal R) (g : G) : Matrix (Fin 2) (Fin 2) (R ⧸ I) :=
  (L.rep g).lowerRight.map (Ideal.Quotient.mk I)

/-- Residual upper-right extension cochain `g ↦ B(g) mod I`. -/
def upperCocycle (L : SympLattice G R w) (I : Ideal R) (g : G) : Matrix (Fin 2) (Fin 2) (R ⧸ I) :=
  (L.rep g).upperRight.map (Ideal.Quotient.mk I)

/-- Residual lower-left dual extension cochain `g ↦ C(g) mod I`. -/
def lowerCocycle (L : SympLattice G R w) (I : Ideal R) (g : G) : Matrix (Fin 2) (Fin 2) (R ⧸ I) :=
  (L.rep g).lowerLeft.map (Ideal.Quotient.mk I)

/-- Integral upper-unipotent element `(1, X, 0, 1)` inside `AdaptedMat w`. -/
def adaptedUnip (w : R) (X : Matrix (Fin 2) (Fin 2) R) : AdaptedMat w :=
  ⟨1, X, 0, 1⟩

/-- Group law `adaptedUnip w X * adaptedUnip w Y = adaptedUnip w (X + Y)` in `AdaptedMat w`. -/
@[scoped simp] theorem adaptedUnip_mul (w : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    adaptedUnip w X * adaptedUnip w Y = adaptedUnip w (X + Y) :=
  adaptedMat_ext (by simp [adaptedUnip]) (by simp [adaptedUnip, add_comm X Y])
    (by simp [adaptedUnip]) (by simp [adaptedUnip])

/-- Adapted unipotent conjugation `g ↦ (1, X, 0, 1) * L.rep(g) * (1, -X, 0, 1)`. -/
def conjSympLat (L : SympLattice G R w) (X : Matrix (Fin 2) (Fin 2) R) : SympLattice G R w where
  rep g := adaptedUnip w X * L.rep g * adaptedUnip w (-X)
  mult := L.mult

/-- Modulo `I` (`w ∈ I`), `conjSympLat L X` subtracts `extCobound` from `upperCocycle L I`. -/
theorem upperCocycle_conjSympLat (L : SympLattice G R w) (I : Ideal R) (hw : w ∈ I)
    (X : Matrix (Fin 2) (Fin 2) R) (g : G) :
    upperCocycle (conjSympLat L X) I g =
      upperCocycle L I g -
        extCobound (resLeft L I) (resRight L I) (X.map (Ideal.Quotient.mk I)) g := by
  have hw0 : Ideal.Quotient.mk I w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hw
  have hUR : ((conjSympLat L X).rep g).upperRight =
      (L.rep g).upperRight - ((L.rep g).upperLeft * X - X * (L.rep g).lowerRight) -
        w • (X * (L.rep g).lowerLeft * X) := by
    dsimp only [conjSympLat, adaptedUnip]
    simp only [mul_upperLeft, mul_upperRight, Matrix.one_mul, Matrix.mul_one, add_mul,
      Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  have hq := congrArg (Matrix.map · (Ideal.Quotient.mk I)) hUR
  ext i j
  simpa [upperCocycle, resLeft, resRight, extCobound_apply, Matrix.mul_apply, Fin.sum_univ_two,
    hw0] using congrFun (congrFun hq i) j

/-- **Ribet–Urban lattice coboundary criterion**: when `w ∈ I`, `upperCocycle L I` is a coboundary
iff some integral conjugation `conjSympLat L X` pushes every `upperRight` entry into `I`. -/
theorem isExtCobound_upperCocycle_iff_exists_conj (L : SympLattice G R w) (I : Ideal R)
    (hw : w ∈ I) :
    IsExtCobound (resLeft L I) (resRight L I) (upperCocycle L I) ↔
      ∃ X : Matrix (Fin 2) (Fin 2) R,
        ∀ (g : G) (i j : Fin 2), (((conjSympLat L X).rep g).upperRight i j) ∈ I := by
  constructor
  · rintro ⟨Xbar, hXbar⟩
    let X : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ Quot.out (Xbar i j)
    have hXmap : X.map (Ideal.Quotient.mk I) = Xbar := Matrix.ext fun i j ↦ Quot.out_eq (Xbar i j)
    refine ⟨X, fun g i j ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    have hg : upperCocycle (conjSympLat L X) I g = 0 := by
      rw [upperCocycle_conjSympLat L I hw X g, hXmap, hXbar, sub_self]
    exact congrFun (congrFun hg i) j
  · rintro ⟨X, hX⟩
    refine ⟨X.map (Ideal.Quotient.mk I), funext fun g ↦ sub_eq_zero.mp ?_⟩
    rw [← upperCocycle_conjSympLat L I hw X g]
    exact Matrix.ext fun i j ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hX g i j)

end SympLatticeReductions

section SympLatticeTheory

variable {G R : Type*} [Monoid G] [CommRing R] {w : R}

/-- Multiplicative representation predicate into `AdaptedMat w` satisfying `IsUrbanSymp`. -/
def IsSympRep (L : SympLattice G R w) : Prop :=
  L.rep 1 = 1 ∧ (∀ g h : G, L.rep (g * h) = L.rep g * L.rep h) ∧
    ∀ g : G, IsUrbanSymp (L.mult g) (L.rep g)

/-- Under `IsSympRep L` and `w ∈ I`, `resLeft` and `resRight` preserve multiplication and trace. -/
theorem resLeft_resRight_mul_and_trace {L : SympLattice G R w} (hL : IsSympRep L)
    (I : Ideal R) (hw : w ∈ I) (g h : G) :
    resLeft L I (g * h) = resLeft L I g * resLeft L I h ∧
      resRight L I (g * h) = resRight L I g * resRight L I h ∧
      Ideal.Quotient.mk I (adaptedTrace (L.rep g)) =
        (resLeft L I g).trace + (resRight L I g).trace := by
  refine ⟨?_, ?_, (trace_diagLeftHom_add_diagRightHom I hw (L.rep g)).symm⟩
  · change diagLeftHom I hw (L.rep (g * h)) =
        diagLeftHom I hw (L.rep g) * diagLeftHom I hw (L.rep h)
    rw [hL.2.1 g h, map_mul]
  · change diagRightHom I hw (L.rep (g * h)) =
        diagRightHom I hw (L.rep g) * diagRightHom I hw (L.rep h)
    rw [hL.2.1 g h, map_mul]

/-- Under `IsSympRep L`, `upperCocycle L I` is a homogeneous `1`-cocycle for every `I ◁ R`. -/
theorem isExtCocycle_upperCocycle {L : SympLattice G R w} (hL : IsSympRep L) (I : Ideal R) :
    IsExtCocycle (resLeft L I) (resRight L I) (upperCocycle L I) := by
  intro g h
  have hq :=
    congrArg (Matrix.map · (Ideal.Quotient.mk I)) (congrArg AdaptedMat.upperRight (hL.2.1 g h))
  simpa [upperCocycle, resLeft, resRight, Matrix.map_add, Matrix.map_mul] using hq

/-- Under `IsSympRep L`, `lowerCocycle L I` is a dual `1`-cocycle for every `I ◁ R`. -/
theorem isExtCocycle_lowerCocycle {L : SympLattice G R w} (hL : IsSympRep L) (I : Ideal R) :
    IsExtCocycle (resRight L I) (resLeft L I) (lowerCocycle L I) := by
  intro g h
  have hq :=
    congrArg (Matrix.map · (Ideal.Quotient.mk I)) (congrArg AdaptedMat.lowerLeft (hL.2.1 g h))
  simpa [lowerCocycle, resLeft, resRight, Matrix.map_add, Matrix.map_mul, add_comm] using hq

/-- **Urban's symplectic coboundary duality**: under `IsSympRep L`, `w ∈ I`, and unit residual
similitude, `upperCocycle L I = extCobound ... X` iff `lowerCocycle L I = extCobound ... (-X^*)`. -/
theorem upperCocycle_eq_extCobound_iff_lower {L : SympLattice G R w} (hL : IsSympRep L)
    (I : Ideal R) (hw : w ∈ I) (hmult : ∀ g : G, IsUnit (Ideal.Quotient.mk I (L.mult g)))
    (X : Matrix (Fin 2) (Fin 2) (R ⧸ I)) :
    upperCocycle L I = extCobound (resLeft L I) (resRight L I) X ↔
      lowerCocycle L I = extCobound (resRight L I) (resLeft L I) (-sympAdj X) := by
  let J := stdAlt (R ⧸ I)
  have hkey (g : G) :
      (resLeft L I g)ᵀ * J * (upperCocycle L I g - extCobound (resLeft L I) (resRight L I) X g) +
        (lowerCocycle L I g - extCobound (resRight L I) (resLeft L I) (-sympAdj X) g)ᵀ * J *
          resRight L I g = 0 := by
    let A := resLeft L I g
    let D := resRight L I g
    obtain ⟨hd1, hd2, hdual⟩ := mod_duality_of_isUrbanSymp I hw (hL.2.2 g)
    have hsumBC : Aᵀ * J * upperCocycle L I g + (lowerCocycle L I g)ᵀ * J * D = 0 := by
      change (diagLeftHom I hw (L.rep g))ᵀ * J * (L.rep g).upperRight.map (Ideal.Quotient.mk I) +
        ((L.rep g).lowerLeft.map (Ideal.Quotient.mk I))ᵀ * J * diagRightHom I hw (L.rep g) = 0
      rw [hdual, Matrix.neg_mul, Matrix.neg_mul, add_neg_cancel]
    have h1 : Aᵀ * J * (A * X - X * D) = A.det • (J * X) - Aᵀ * J * X * D := by
      rw [mul_sub, ← Matrix.mul_assoc _ _ X, transpose_mul_stdAlt_mul, Matrix.smul_mul]
      simp only [J, Matrix.mul_assoc]
    have h2 : (D * (-sympAdj X) - (-sympAdj X) * A)ᵀ * J * D =
        Aᵀ * J * X * D - D.det • (J * X) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.transpose_add,
        Matrix.transpose_neg, Matrix.transpose_mul]
      trans Aᵀ * ((sympAdj X)ᵀ * J) * D - (sympAdj X)ᵀ * (Dᵀ * J * D)
      · simp only [add_mul, Matrix.neg_mul, Matrix.mul_assoc]
        abel
      · rw [transpose_sympAdj_mul_stdAlt, transpose_mul_stdAlt_mul, Matrix.mul_smul,
          transpose_sympAdj_mul_stdAlt]
        simp only [J, Matrix.mul_assoc]
    trans (Aᵀ * J * upperCocycle L I g + (lowerCocycle L I g)ᵀ * J * D) -
        (Aᵀ * J * (A * X - X * D) + (D * (-sympAdj X) - (-sympAdj X) * A)ᵀ * J * D)
    · simp only [A, D, extCobound_apply, mul_sub, Matrix.transpose_sub, sub_mul]
      abel
    · rw [hsumBC, h1, h2]
      change 0 - (((diagLeftHom I hw (L.rep g)).det • (J * X) - Aᵀ * J * X * D) +
        (Aᵀ * J * X * D - (diagRightHom I hw (L.rep g)).det • (J * X))) = 0
      rw [hd1, hd2]
      abel
  constructor
  · intro hU
    ext g i j
    have hg := hkey g
    rw [hU, sub_self, Matrix.mul_zero, zero_add] at hg
    obtain ⟨_, hd2, _⟩ := mod_duality_of_isUrbanSymp I hw (hL.2.2 g)
    have hdetD : IsUnit (resRight L I g).det := hd2.symm ▸ hmult g
    have hgT : (resRight L I g)ᵀ * stdAlt (R ⧸ I) *
        (lowerCocycle L I g - extCobound (resRight L I) (resLeft L I) (-sympAdj X) g) = 0 := by
      simpa [J, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul] using congrArg (fun M ↦ -Mᵀ) hg
    exact sub_eq_zero.mp (congrFun (congrFun (eq_zero_of_transpose_stdAlt_mul hdetD hgT) i) j)
  · intro hLlow
    ext g i j
    have hg := hkey g
    rw [hLlow, sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hg
    obtain ⟨hd1, _, _⟩ := mod_duality_of_isUrbanSymp I hw (hL.2.2 g)
    have hdetA : IsUnit (resLeft L I g).det := hd1.symm ▸ hmult g
    exact sub_eq_zero.mp (congrFun (congrFun (eq_zero_of_transpose_stdAlt_mul hdetA hg) i) j)

/-- **Equivalence of upper and lower residual splitting**: `upperCocycle L I` is a coboundary iff
`lowerCocycle L I` is a coboundary in the opposite direction. -/
theorem isExtCobound_upperCocycle_iff_lower {L : SympLattice G R w} (hL : IsSympRep L)
    (I : Ideal R) (hw : w ∈ I) (hmult : ∀ g : G, IsUnit (Ideal.Quotient.mk I (L.mult g))) :
    IsExtCobound (resLeft L I) (resRight L I) (upperCocycle L I) ↔
      IsExtCobound (resRight L I) (resLeft L I) (lowerCocycle L I) := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨-sympAdj X, (upperCocycle_eq_extCobound_iff_lower hL I hw hmult X).mp hX⟩
  · rintro ⟨Y, hY⟩
    refine ⟨-sympAdj Y,
      (upperCocycle_eq_extCobound_iff_lower hL I hw hmult (-sympAdj Y)).mpr ?_⟩
    simpa using hY

/-- **Urban's Symplectic Ribet-Lattice Non-Splitting Theorem (minimal off-diagonal lattice form)**:
under minimal off-diagonal valuation at `I`, both residual cocycles are strictly non-split. -/
theorem urban_nonsplit_of_minimal_lattice {L : SympLattice G R w} (hL : IsSympRep L)
    (I : Ideal R) (hw : w ∈ I) (hmult : ∀ g : G, IsUnit (Ideal.Quotient.mk I (L.mult g)))
    (hmin : ∀ X : Matrix (Fin 2) (Fin 2) R,
      ∃ (g : G) (i j : Fin 2), (((conjSympLat L X).rep g).upperRight i j) ∉ I) :
    IsExtCocycle (resLeft L I) (resRight L I) (upperCocycle L I) ∧
      ¬ IsExtCobound (resLeft L I) (resRight L I) (upperCocycle L I) ∧
      ¬ IsExtCobound (resRight L I) (resLeft L I) (lowerCocycle L I) := by
  have hncob : ¬ IsExtCobound (resLeft L I) (resRight L I) (upperCocycle L I) := by
    rw [isExtCobound_upperCocycle_iff_exists_conj L I hw]
    rintro ⟨X, hX⟩
    obtain ⟨g, i, j, hgij⟩ := hmin X
    exact hgij (hX g i j)
  exact ⟨isExtCocycle_upperCocycle hL I, hncob,
    fun hlow ↦ hncob ((isExtCobound_upperCocycle_iff_lower hL I hw hmult).mpr hlow)⟩

/-- **Urban's Symplectic Non-Splitting Theorem under regular torus eigenvalue separation**:
unit pairwise torus eigenvalue differences at `g₀` with `upperCocycle L I g₁ ≠ 0` force `H^0 = 0`
and strict non-splitting of both `upperCocycle L I` and `lowerCocycle L I`. -/
theorem urban_nonsplit_of_torus_sep {L : SympLattice G R w} (hL : IsSympRep L)
    (I : Ideal R) (hw : w ∈ I) (hmult : ∀ g : G, IsUnit (Ideal.Quotient.mk I (L.mult g)))
    (g₀ g₁ : G) {a₁ a₂ d₁ d₂ : R ⧸ I}
    (hL0 : resLeft L I g₀ = matTwo a₁ 0 0 a₂) (hR0 : resRight L I g₀ = matTwo d₁ 0 0 d₂)
    (hB0 : upperCocycle L I g₀ = 0)
    (hu00 : IsUnit (a₁ - d₁)) (hu01 : IsUnit (a₁ - d₂))
    (hu10 : IsUnit (a₂ - d₁)) (hu11 : IsUnit (a₂ - d₂)) (hB1 : upperCocycle L I g₁ ≠ 0) :
    (∀ X : Matrix (Fin 2) (Fin 2) (R ⧸ I),
        IsIntertwiner (resLeft L I) (resRight L I) X → X = 0) ∧
      ¬ IsExtCobound (resLeft L I) (resRight L I) (upperCocycle L I) ∧
      ¬ IsExtCobound (resRight L I) (resLeft L I) (lowerCocycle L I) := by
  have cancel_u : ∀ {c v : R ⧸ I}, IsUnit c → c * v = 0 → v = 0 := by
    rintro c v ⟨u, rfl⟩ hcv
    simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R ⧸ I) * ·) hcv
  have hvanish : ∀ X : Matrix (Fin 2) (Fin 2) (R ⧸ I),
      resLeft L I g₀ * X - X * resRight L I g₀ = 0 → X = 0 := by
    intro X h0
    rw [hL0, hR0] at h0
    have e00 := congrFun (congrFun h0 0) 0
    have e01 := congrFun (congrFun h0 0) 1
    have e10 := congrFun (congrFun h0 1) 0
    have e11 := congrFun (congrFun h0 1) 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, matTwo_zero_zero,
      matTwo_zero_one, matTwo_one_zero, matTwo_one_one, Matrix.zero_apply, zero_mul, mul_zero,
      add_zero, zero_add] at e00 e01 e10 e11
    exact ext_fin_two (cancel_u hu00 (by linear_combination e00))
      (cancel_u hu01 (by linear_combination e01)) (cancel_u hu10 (by linear_combination e10))
      (cancel_u hu11 (by linear_combination e11))
  have hncob : ¬ IsExtCobound (resLeft L I) (resRight L I) (upperCocycle L I) := by
    rintro ⟨X, hX⟩
    have hX0 : X = 0 := hvanish X (by simpa [hB0, eq_comm] using congrFun hX g₀)
    exact hB1 (by simpa [hX0] using congrFun hX g₁)
  exact ⟨fun X hX ↦ hvanish X (sub_eq_zero.mpr (hX g₀)), hncob,
    fun hlow ↦ hncob ((isExtCobound_upperCocycle_iff_lower hL I hw hmult).mpr hlow)⟩

end SympLatticeTheory

end LatticeExtensions

/-! ### 4. Closed ground realizations over `ZMod 25` and `ZMod 49` and sharpness theorems -/

section GroundRealizationsAndSharpness

/-- Universal criterion verifying `IsUrbanSymp ν ⟨matTwo a₁ 0 0 a₂, 0, 0, matTwo d₁ 0 0 d₂⟩`. -/
theorem isUrbanSymp_torus {R : Type*} [CommRing R] (w : R) {a₁ a₂ d₁ d₂ ν : R}
    (ha : a₁ * a₂ = ν) (hd : d₁ * d₂ = ν) :
    IsUrbanSymp ν (⟨matTwo a₁ 0 0 a₂, 0, 0, matTwo d₁ 0 0 d₂⟩ : AdaptedMat w) := by
  refine ⟨?_, by simp, ?_⟩
  · rw [transpose_mul_stdAlt_mul]
    simp [ha, Matrix.det_fin_two]
  · rw [transpose_mul_stdAlt_mul]
    simp [hd, Matrix.det_fin_two]

/-- Product identity multiplying two diagonal torus elements in `AdaptedMat w` to `1`. -/
theorem torusAdapted_mul {R : Type*} [CommRing R] (w : R) {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ : R}
    (ha₁ : a₁ * b₁ = 1) (ha₂ : a₂ * b₂ = 1) (hd₁ : d₁ * e₁ = 1) (hd₂ : d₂ * e₂ = 1) :
    (⟨matTwo a₁ 0 0 a₂, 0, 0, matTwo d₁ 0 0 d₂⟩ : AdaptedMat w) *
        ⟨matTwo b₁ 0 0 b₂, 0, 0, matTwo e₁ 0 0 e₂⟩ = 1 :=
  adaptedMat_ext (by simp [ha₁, ha₂]) (by simp) (by simp) (by simp [hd₁, hd₂])

/-- Non-membership criterion in `Ideal.span {w}` when `w * w = 0` and `w * x ≠ 0`. -/
theorem not_mem_span_of_sq_zero {R : Type*} [CommRing R] {w x : R}
    (hw2 : w * w = 0) (hwx : w * x ≠ 0) (hmem : x ∈ Ideal.span ({w} : Set R)) : False := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  apply hwx
  rw [hq, ← mul_assoc, hw2, zero_mul]

/-- Universal two-generator `FreeGroup (Fin 2)` symplectic Ribet-lattice representation. -/
def freeSympLat {R : Type*} [CommRing R] (w : R)
    (u₀ : (AdaptedMat w)ˣ) (ν₀ : Rˣ) : SympLattice (FreeGroup (Fin 2)) R w :=
  let u₁ : (AdaptedMat w)ˣ :=
    ⟨⟨matTwo 0 (-1) 1 0, matTwo 1 0 0 0, matTwo 1 0 (-1) 0, matTwo 0 (-1) 1 1⟩,
      ⟨matTwo 0 1 (-1) 0, matTwo 0 0 1 1, matTwo 0 0 0 1, matTwo 1 1 (-1) 0⟩,
      adaptedMat_ext (by simp) (by simp) (by simp) (by simp),
      adaptedMat_ext (by simp) (by simp) (by simp) (by simp)⟩
  { rep := fun g ↦ (FreeGroup.lift ![u₀, u₁] g).val
    mult := fun g ↦ (FreeGroup.lift ![ν₀, 1] g).val }

/-- Whenever `u₀` and `u₀⁻¹` satisfy `IsUrbanSymp`, `freeSympLat w u₀ ν₀` satisfies `IsSympRep`
and has `(g₁ * g₁).upperLeft 0 0 = -1 + w`. -/
theorem isSympRep_freeSympLat {R : Type*} [CommRing R] (w : R)
    {u₀ : (AdaptedMat w)ˣ} {ν₀ : Rˣ} (hu₀ : IsUrbanSymp ν₀.val u₀.val)
    (hu₀i : IsUrbanSymp (↑ν₀⁻¹ : R) (↑u₀⁻¹ : AdaptedMat w)) :
    IsSympRep (freeSympLat w u₀ ν₀) ∧
      (freeSympLat w u₀ ν₀).mult (FreeGroup.of 0) = ν₀.val ∧
      ((freeSympLat w u₀ ν₀).rep (FreeGroup.of 1 * FreeGroup.of 1)).upperLeft 0 0 = -1 + w := by
  refine ⟨⟨rfl, fun g h ↦ by simp [freeSympLat], ?_⟩, by simp [freeSympLat], ?_⟩
  · intro z
    refine FreeGroup.induction_on z (isUrbanSymp_one w) (fun i ↦ ?_) (fun i _ ↦ ?_)
      (fun x y hx hy ↦ by simpa [freeSympLat, map_mul] using isUrbanSymp_mul hx hy)
    · fin_cases i
      · simpa [freeSympLat] using hu₀
      · dsimp [freeSympLat]
        exact ⟨by simp [stdAlt], by simp [stdAlt], by simp [stdAlt]⟩
    · fin_cases i
      · simpa [freeSympLat] using hu₀i
      · simp only [freeSympLat, map_inv, FreeGroup.lift_apply_of]
        dsimp
        exact ⟨by simp [stdAlt], by simp [stdAlt], by simp [stdAlt]⟩
  · simp only [freeSympLat, map_mul, FreeGroup.lift_apply_of, Units.val_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_upperLeft, matTwo_mul,
      smul_matTwo, matTwo_add, matTwo_zero_zero]
    ring

/-- General non-splitting theorem for `freeSympLat w u₀ ν₀` modulo `I = (w)`. -/
theorem freeSympLat_nonsplit {R : Type*} [CommRing R] {w a₁ a₂ d₁ d₂ : R}
    {u₀ : (AdaptedMat w)ˣ} {ν₀ : Rˣ}
    (hu₀ : u₀.val = ⟨matTwo a₁ 0 0 a₂, 0, 0, matTwo d₁ 0 0 d₂⟩)
    (hSymp : IsSympRep (freeSympLat w u₀ ν₀)) (hw2 : w * w = 0) (hw0 : w ≠ 0)
    (htr : w * (a₁ + a₂ - (d₁ + d₂)) ≠ 0) (ha : IsUnit (a₁ - a₂))
    (hu00 : IsUnit (a₁ - d₁)) (hu01 : IsUnit (a₁ - d₂))
    (hu10 : IsUnit (a₂ - d₁)) (hu11 : IsUnit (a₂ - d₂)) :
    let I := Ideal.span ({w} : Set R)
    HasScalarComm (resLeft (freeSympLat w u₀ ν₀) I) ∧
      (resLeft (freeSympLat w u₀ ν₀) I (FreeGroup.of 0)).trace ≠
        (resRight (freeSympLat w u₀ ν₀) I (FreeGroup.of 0)).trace ∧
      ¬ IsExtCobound (resLeft (freeSympLat w u₀ ν₀) I) (resRight (freeSympLat w u₀ ν₀) I)
        (upperCocycle (freeSympLat w u₀ ν₀) I) ∧
      ¬ IsExtCobound (resRight (freeSympLat w u₀ ν₀) I) (resLeft (freeSympLat w u₀ ν₀) I)
        (lowerCocycle (freeSympLat w u₀ ν₀) I) := by
  intro I
  have hsc : HasScalarComm (resLeft (freeSympLat w u₀ ν₀) I) :=
    hasScalarComm_of_torus_and_rot (resLeft (freeSympLat w u₀ ν₀) I) (FreeGroup.of 0)
      (FreeGroup.of 1) (a₁ := Ideal.Quotient.mk I a₁) (a₂ := Ideal.Quotient.mk I a₂) (d := 0)
      (by simp [resLeft, freeSympLat, hu₀])
      (by simpa [map_sub] using ha.map (Ideal.Quotient.mk I))
      (by simp [resLeft, freeSympLat])
  have htrNe : (resLeft (freeSympLat w u₀ ν₀) I (FreeGroup.of 0)).trace ≠
      (resRight (freeSympLat w u₀ ν₀) I (FreeGroup.of 0)).trace := by
    intro heq
    have htrL : (resLeft (freeSympLat w u₀ ν₀) I (FreeGroup.of 0)).trace =
        Ideal.Quotient.mk I (a₁ + a₂) := by simp [resLeft, freeSympLat, hu₀, map_add]
    have htrR : (resRight (freeSympLat w u₀ ν₀) I (FreeGroup.of 0)).trace =
        Ideal.Quotient.mk I (d₁ + d₂) := by simp [resRight, freeSympLat, hu₀, map_add]
    rw [htrL, htrR] at heq
    exact not_mem_span_of_sq_zero hw2 htr (Ideal.Quotient.eq.mp heq)
  have hB1 : upperCocycle (freeSympLat w u₀ ν₀) I (FreeGroup.of 1) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [upperCocycle, freeSympLat, FreeGroup.lift_apply_of, Matrix.cons_val_one,
      Matrix.cons_val_zero, map_matTwo, matTwo_zero_zero, Matrix.zero_apply] at h00
    exact not_mem_span_of_sq_zero hw2 (by simpa using hw0) (Ideal.Quotient.eq_zero_iff_mem.mp h00)
  have hmain := urban_nonsplit_of_torus_sep hSymp I (Ideal.subset_span (Set.mem_singleton _))
    (fun g ↦ (Units.isUnit (FreeGroup.lift _ g)).map (Ideal.Quotient.mk I))
    (FreeGroup.of 0) (FreeGroup.of 1)
    (a₁ := Ideal.Quotient.mk I a₁) (a₂ := Ideal.Quotient.mk I a₂)
    (d₁ := Ideal.Quotient.mk I d₁) (d₂ := Ideal.Quotient.mk I d₂)
    (by simp [resLeft, freeSympLat, hu₀]) (by simp [resRight, freeSympLat, hu₀])
    (Matrix.ext fun i j ↦ by simp [upperCocycle, freeSympLat, hu₀])
    (by simpa [map_sub] using hu00.map (Ideal.Quotient.mk I))
    (by simpa [map_sub] using hu01.map (Ideal.Quotient.mk I))
    (by simpa [map_sub] using hu10.map (Ideal.Quotient.mk I))
    (by simpa [map_sub] using hu11.map (Ideal.Quotient.mk I)) hB1
  exact ⟨hsc, htrNe, hmain.2.1, hmain.2.2⟩

/-- Closed `0`-binder torus generator in `AdaptedMat (5 : ZMod 25)`. -/
def mod25Torus : AdaptedMat (5 : ZMod 25) :=
  ⟨matTwo 1 0 0 2, 0, 0, matTwo 3 0 0 9⟩

/-- Closed `0`-binder non-diagonal symplectic generator in `AdaptedMat (5 : ZMod 25)`. -/
def mod25Gen : AdaptedMat (5 : ZMod 25) :=
  ⟨matTwo 0 (-1) 1 0, matTwo 1 0 0 0, matTwo 1 0 (-1) 0, matTwo 0 (-1) 1 1⟩

/-- Explicit field verification and Urban symplectic similitude (`ν = 2`) for `mod25Torus`. -/
theorem isUrbanSymp_mod25Torus :
    mod25Torus.upperLeft = matTwo 1 0 0 2 ∧ mod25Torus.lowerRight = matTwo 3 0 0 9 ∧
      IsUrbanSymp (2 : ZMod 25) mod25Torus :=
  ⟨rfl, rfl, isUrbanSymp_torus 5 rfl rfl⟩

/-- Explicit field verification and unimodular Urban symplectic similitude for `mod25Gen`. -/
theorem isUrbanSymp_mod25Gen :
    mod25Gen.upperRight 0 0 = 1 ∧ mod25Gen.lowerLeft 1 0 = -1 ∧
      IsUrbanSymp (1 : ZMod 25) mod25Gen :=
  ⟨rfl, rfl, by simp [mod25Gen, stdAlt], by simp [mod25Gen, stdAlt], by simp [mod25Gen, stdAlt]⟩

/-- Closed `0`-binder symplectic Ribet-lattice representation over `ZMod 25` at scale `w = 5`. -/
def mod25Lattice : SympLattice (FreeGroup (Fin 2)) (ZMod 25) 5 :=
  freeSympLat 5
    ⟨mod25Torus, ⟨matTwo 1 0 0 13, 0, 0, matTwo 17 0 0 14⟩,
      torusAdapted_mul 5 rfl rfl rfl rfl, torusAdapted_mul 5 rfl rfl rfl rfl⟩
    ⟨2, 13, rfl, rfl⟩

/-- `mod25Lattice` is a symplectic lattice representation over `ZMod 25` at scale `w = 5`. -/
theorem isSympRep_mod25Lattice : IsSympRep mod25Lattice := by
  have h : IsSympRep mod25Lattice ∧ _ :=
    isSympRep_freeSympLat (R := ZMod 25) 5 isUrbanSymp_mod25Torus.2.2
      (isUrbanSymp_torus 5 rfl rfl)
  exact h.1

/-- Ground `.mult` value and non-vanishing `5 • B C` coupling at `g₁^2` on `mod25Lattice`. -/
theorem mod25Lattice_eval :
    mod25Lattice.mult (FreeGroup.of 0) = 2 ∧
      (mod25Lattice.rep (FreeGroup.of 1 * FreeGroup.of 1)).upperLeft 0 0 = 4 := by
  have h : _ ∧ mod25Lattice.mult (FreeGroup.of 0) = 2 ∧
      (mod25Lattice.rep (FreeGroup.of 1 * FreeGroup.of 1)).upperLeft 0 0 = 4 :=
    isSympRep_freeSympLat (R := ZMod 25) 5 isUrbanSymp_mod25Torus.2.2
      (isUrbanSymp_torus 5 rfl rfl)
  exact h.2

/-- Modulo `(5) ◁ ZMod 25`, `mod25Lattice` has scalar commutant, distinct residual traces, and
strictly non-split upper and lower symplectic extension cocycles. -/
theorem mod25Lattice_nonsplit :
    let I := Ideal.span ({(5 : ZMod 25)} : Set (ZMod 25))
    HasScalarComm (resLeft mod25Lattice I) ∧
      (resLeft mod25Lattice I (FreeGroup.of 0)).trace ≠
        (resRight mod25Lattice I (FreeGroup.of 0)).trace ∧
      ¬ IsExtCobound (resLeft mod25Lattice I) (resRight mod25Lattice I)
        (upperCocycle mod25Lattice I) ∧
      ¬ IsExtCobound (resRight mod25Lattice I) (resLeft mod25Lattice I)
        (lowerCocycle mod25Lattice I) :=
  freeSympLat_nonsplit rfl isSympRep_mod25Lattice rfl (by decide) (by decide)
    (isUnit_iff_exists_inv.mpr ⟨24, rfl⟩) (isUnit_iff_exists_inv.mpr ⟨12, rfl⟩)
    (isUnit_iff_exists_inv.mpr ⟨3, rfl⟩) (isUnit_iff_exists_inv.mpr ⟨24, rfl⟩)
    (isUnit_iff_exists_inv.mpr ⟨7, rfl⟩)

/-- Closed `0`-binder torus generator in `AdaptedMat (7 : ZMod 49)`. -/
def mod49Torus : AdaptedMat (7 : ZMod 49) :=
  ⟨matTwo 1 0 0 48, 0, 0, matTwo 2 0 0 24⟩

/-- Closed `0`-binder non-diagonal symplectic generator in `AdaptedMat (7 : ZMod 49)`. -/
def mod49Gen : AdaptedMat (7 : ZMod 49) :=
  ⟨matTwo 0 (-1) 1 0, matTwo 1 0 0 0, matTwo 1 0 (-1) 0, matTwo 0 (-1) 1 1⟩

/-- Explicit field verification and Urban symplectic similitude (`ν = 48`) for `mod49Torus`. -/
theorem isUrbanSymp_mod49Torus :
    mod49Torus.upperLeft = matTwo 1 0 0 48 ∧ mod49Torus.lowerRight = matTwo 2 0 0 24 ∧
      IsUrbanSymp (48 : ZMod 49) mod49Torus :=
  ⟨rfl, rfl, isUrbanSymp_torus 7 rfl rfl⟩

/-- Explicit field verification and unimodular Urban symplectic similitude for `mod49Gen`. -/
theorem isUrbanSymp_mod49Gen :
    mod49Gen.upperRight 0 0 = 1 ∧ mod49Gen.lowerLeft 1 0 = -1 ∧
      IsUrbanSymp (1 : ZMod 49) mod49Gen :=
  ⟨rfl, rfl, by simp [mod49Gen, stdAlt], by simp [mod49Gen, stdAlt], by simp [mod49Gen, stdAlt]⟩

/-- Closed `0`-binder symplectic Ribet-lattice representation over `ZMod 49` at scale `w = 7`. -/
def mod49Lattice : SympLattice (FreeGroup (Fin 2)) (ZMod 49) 7 :=
  freeSympLat 7
    ⟨mod49Torus, ⟨matTwo 1 0 0 48, 0, 0, matTwo 25 0 0 47⟩,
      torusAdapted_mul 7 rfl rfl rfl rfl, torusAdapted_mul 7 rfl rfl rfl rfl⟩
    ⟨48, 48, rfl, rfl⟩

/-- `mod49Lattice` is a symplectic lattice representation over `ZMod 49` at scale `w = 7`. -/
theorem isSympRep_mod49Lattice : IsSympRep mod49Lattice := by
  have h : IsSympRep mod49Lattice ∧ _ :=
    isSympRep_freeSympLat (R := ZMod 49) 7 isUrbanSymp_mod49Torus.2.2
      (isUrbanSymp_torus 7 rfl rfl)
  exact h.1

/-- Ground `.mult` value and non-vanishing `7 • B C` coupling at `g₁^2` on `mod49Lattice`. -/
theorem mod49Lattice_eval :
    mod49Lattice.mult (FreeGroup.of 0) = 48 ∧
      (mod49Lattice.rep (FreeGroup.of 1 * FreeGroup.of 1)).upperLeft 0 0 = 6 := by
  have h : _ ∧ mod49Lattice.mult (FreeGroup.of 0) = 48 ∧
      (mod49Lattice.rep (FreeGroup.of 1 * FreeGroup.of 1)).upperLeft 0 0 = 6 :=
    isSympRep_freeSympLat (R := ZMod 49) 7 isUrbanSymp_mod49Torus.2.2
      (isUrbanSymp_torus 7 rfl rfl)
  exact h.2

/-- Modulo `(7) ◁ ZMod 49`, `mod49Lattice` has scalar commutant, distinct residual traces, and
strictly non-split upper and lower symplectic extension cocycles. -/
theorem mod49Lattice_nonsplit :
    let I := Ideal.span ({(7 : ZMod 49)} : Set (ZMod 49))
    HasScalarComm (resLeft mod49Lattice I) ∧
      (resLeft mod49Lattice I (FreeGroup.of 0)).trace ≠
        (resRight mod49Lattice I (FreeGroup.of 0)).trace ∧
      ¬ IsExtCobound (resLeft mod49Lattice I) (resRight mod49Lattice I)
        (upperCocycle mod49Lattice I) ∧
      ¬ IsExtCobound (resRight mod49Lattice I) (resLeft mod49Lattice I)
        (lowerCocycle mod49Lattice I) :=
  freeSympLat_nonsplit rfl isSympRep_mod49Lattice rfl (by decide) (by decide)
    (isUnit_iff_exists_inv.mpr ⟨25, rfl⟩) (isUnit_iff_exists_inv.mpr ⟨48, rfl⟩)
    (isUnit_iff_exists_inv.mpr ⟨17, rfl⟩) (isUnit_iff_exists_inv.mpr ⟨16, rfl⟩)
    (isUnit_iff_exists_inv.mpr ⟨47, rfl⟩)

/-- **Sharpness 1 (necessity of Urban's degenerating `w`-rescaling)**: any upper-block-triangular
matrix `fromBlocks A B 0 D` preserving `orthSymp R` with `IsUnit A.det` satisfies `B = 0`. -/
theorem sharpness_unrescaled_block_orth_forces_split {R : Type*} [CommRing R]
    {A B D : Matrix (Fin 2) (Fin 2) R} {ν : R} (hA : IsUnit A.det)
    (hSymp : (Matrix.fromBlocks A B 0 D)ᵀ * orthSymp R * Matrix.fromBlocks A B 0 D =
      ν • orthSymp R) :
    B = 0 := by
  obtain ⟨_, h12, _⟩ := (fromBlocks_orthSymp_iff A B 0 D ν).mp hSymp
  simp only [Matrix.transpose_zero, Matrix.zero_mul, add_zero] at h12
  exact eq_zero_of_transpose_stdAlt_mul hA h12

/-- **Sharpness 2 (necessity of generic non-triangularizability)**: conjugating `ρ₁(g) ⊕ ρ₂(g)` by
`unipUpper (-X)` yields a split coboundary `IsExtCobound ρ₁ ρ₂ B`. -/
theorem sharpness_reducible_generic_gives_coboundary {G S : Type*} [CommRing S]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) S) (X : Matrix (Fin 2) (Fin 2) S) :
    IsExtCobound ρ₁ ρ₂ (fun g ↦
      (unipUpper (-X) * Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g) * unipUpper X).toBlocks₁₂) := by
  refine ⟨X, funext fun g ↦ ?_⟩
  simp only [unipUpper, Matrix.fromBlocks_multiply, Matrix.toBlocks₁₂, extCobound_apply,
    Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.neg_mul]
  ext i j
  simp [sub_eq_add_neg, add_comm]

/-- **Sharpness 3 (necessity of distinct residual pieces `ρ₁ ≠ ρ₂`)**: when `ρ₁ = ρ₂ = ρ` over
`ZMod 5`, `1 • 1` is a non-zero intertwiner with `extCobound ρ ρ (1 • 1) = extCobound ρ ρ 0`. -/
theorem sharpness_equal_residual_pieces_nontrivial_h0
    (ρ : FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    IsIntertwiner ρ ρ ((1 : ZMod 5) • 1) ∧
      ((1 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) ≠ 0 ∧
      extCobound ρ ρ ((1 : ZMod 5) • 1) = extCobound ρ ρ 0 := by
  refine ⟨fun _ ↦ by simp, ?_, ?_⟩
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [one_smul, Matrix.one_apply_eq, Matrix.zero_apply] at h00
    exact nomatch h00
  · ext _ _ _
    simp [extCobound_apply]

end GroundRealizationsAndSharpness

end NumberTheory.GaloisDeformation.SymplecticLatExt
