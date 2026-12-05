module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating Symplectic Similitude Pairings for Spinor Galois Representations

This module develops the concrete matrix-theoretic, exterior-square Plucker, and real-involution
foundations of the alternating $\mathrm{GSp}_4$ similitude pairing
$\bigwedge^2 \rho_{\pi, \ell} \to \varepsilon_\ell^{3 - k_1 - k_2}$ for four-dimensional spinor
Galois representations (R. Weissauer, *Asterisque* 302, 2005, 67-150, Sections 3-4,
R. Bellaiche-G. Chenevier, *Asterisque* 324, 2009, and C. M. Sorensen, *Ann. of Math.* 172, 2010,
1387-1427, Section 4):

1. **Standard $4 \times 4$ Alternating Symplectic Form and Lagrangian $2$-Planes**:
   Over any commutative ring `R`, we define `sympForm4 R`, prove skew-symmetry, $J_4^2 = -I_4$,
   $\det(J_4) = 1$, universal nondegeneracy of `sympPair4`, and equivariant transport of split
   Lagrangian $2$-planes (`LagPlane4`, `IsLagPlane4`).
2. **$\mathrm{GSp}_4$ Similitudes, Exact Pfaffian Law, and Palindromic `charpoly`**:
   For `IsSympSimil A μ` ($A^{\mathsf{T}} J_4 A = \mu J_4$), we define `pfaffian4`, prove
   $\mathrm{pf}(A^{\mathsf{T}} J_4 A) = -\det(A)$ and hence $\det(A) = \mu^2$ and
   $\det(A)^2 = \mu^4$, establish guarded inverse and transpose similitudes, and prove the
   palindromic identity $x^4 P_A(\mu x^{-1}) = \mu^2 P_A(x)$.
3. **Six-Dimensional Exterior-Square Plucker Representation and Twisted Pole Criterion**:
   Via the six ordered $2 \times 2$ minors (`pluckerMap`), we prove $\Lambda^2(A B) =
   \Lambda^2(A)\Lambda^2(B)$, $2\,\mathrm{tr}(\Lambda^2 A) = \mathrm{tr}(A)^2 - \mathrm{tr}(A^2)$,
   equivariance of `pluckerToSkew`, and `IsSympSimil A μ` $\iff \Lambda^2(A)^{\mathsf{T}} v_{J_4}
   = \mu v_{J_4}$, yielding $\det(I_6 - \mu^{-1} \Lambda^2(A)^{\mathsf{T}}) = 0$ with exponent
   $3 - k_1 - k_2$.
4. **Odd Complex Conjugation Signature and Schur Pairing Dichotomy**:
   Over characteristic-zero fields, any involution $M$ with $M^2 = I_4$ and
   $M^{\mathsf{T}} J_4 M = -J_4$ has $\mathrm{tr}(M) = 0$, $\det(M) = 1$,
   $\mathrm{tr}(\Lambda^2 M) = -2$, characteristic polynomial $(X^2 - 1)^2$, and Lagrangian
   $\pm 1$-eigenspace projectors of trace $2$, alongside Schur's bilinear pairing dichotomy.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.SymplecticPairg4

open Matrix Polynomial

/-! ### Internal `Fin 4` and `Fin 6` indexing / determinant helpers -/

private theorem v4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl

private theorem v4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl

private theorem v4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl

private theorem v4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem v6_0 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 0 = a := rfl

private theorem v6_1 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 1 = b := rfl

private theorem v6_2 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 2 = c := rfl

private theorem v6_3 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 3 = d := rfl

private theorem v6_4 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 4 = e := rfl

private theorem v6_5 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

private theorem vec4_eq {α : Type*} {u v : Fin 4 → α}
    (h : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3) : u = v := by
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem mat4_eq {α : Type*} {A B : Matrix (Fin 4) (Fin 4) α}
    (h0 : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3)
    (h1 : A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3)
    (h2 : A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3)
    (h3 : A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3) : A = B := by
  ext i j
  fin_cases i
  · exact congrFun (vec4_eq h0) j
  · exact congrFun (vec4_eq h1) j
  · exact congrFun (vec4_eq h2) j
  · exact congrFun (vec4_eq h3) j

private theorem det_fin4_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
        M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
        M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
        M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
        M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.val_one, pow_one,
    neg_mul, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hs1 : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 := ⟨rfl, rfl, rfl⟩
  have hs2 : Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧
      Fin.succAbove (2 : Fin 4) 2 = 3 := ⟨rfl, rfl, rfl⟩
  have hs3 : Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := ⟨rfl, rfl, rfl⟩
  have hf2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [h3, hs1.1, hs1.2.1, hs1.2.2, hs2.1, hs2.2.1, hs2.2.2, hs3.1, hs3.2.1, hs3.2.2, hf2]
  ring

private theorem sum_fin6_eq {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ p : Fin 6, f p) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
  abel

private theorem scalar_fin4_smul {R : Type*} [CommRing R] (c : R) :
    Matrix.scalar (Fin 4) c = c • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private theorem det_scalar_sub_transpose {R : Type*} [CommRing R] (x : R)
    (A : Matrix (Fin 4) (Fin 4) R) :
    (Matrix.scalar (Fin 4) x - A.transpose).det = (Matrix.scalar (Fin 4) x - A).det := by
  have ht : (Matrix.scalar (Fin 4) x - A).transpose = Matrix.scalar (Fin 4) x - A.transpose := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  rw [← ht, Matrix.det_transpose]

/-! ### 1. Standard $4 \times 4$ Alternating Symplectic Form and Lagrangian $2$-Planes -/

section SympForm

/-- Standard $4 \times 4$ alternating symplectic matrix $J_4$ over `R`. -/
def sympForm4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Skew-symmetry `J₄ᵀ = -J₄` of `sympForm4 R`. -/
@[scoped simp]
theorem transpose_sympForm4 (R : Type*) [CommRing R] :
    (sympForm4 R).transpose = -sympForm4 R := by
  apply mat4_eq
  · simp [sympForm4, v4_2, v4_3]
  · simp [sympForm4, v4_2, v4_3]
  · simp [sympForm4, v4_2, v4_3]
  · simp [sympForm4, v4_2, v4_3]

/-- Complex-structure identity `J₄ * J₄ = -I₄` of `sympForm4 R`. -/
@[scoped simp]
theorem sq_sympForm4 (R : Type*) [CommRing R] :
    sympForm4 R * sympForm4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  apply mat4_eq
  · simp [Matrix.mul_apply, Fin.sum_univ_four, sympForm4, v4_2, v4_3]
  · simp [Matrix.mul_apply, Fin.sum_univ_four, sympForm4, v4_2, v4_3]
  · simp [Matrix.mul_apply, Fin.sum_univ_four, sympForm4, v4_2, v4_3]
  · simp [Matrix.mul_apply, Fin.sum_univ_four, sympForm4, v4_2, v4_3]

/-- Determinant of `sympForm4 R` equals `1`. -/
@[scoped simp]
theorem det_sympForm4 (R : Type*) [CommRing R] :
    (sympForm4 R).det = 1 := by
  rw [det_fin4_expand]
  simp only [sympForm4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
  ring

/-- `sympForm4 R` has unit determinant over every commutative ring `R`. -/
theorem isUnit_det_sympForm4 (R : Type*) [CommRing R] :
    IsUnit (sympForm4 R).det := by
  rw [det_sympForm4]
  exact isUnit_one

/-- Explicit nonsingular inverse `(sympForm4 R)⁻¹ = -sympForm4 R`. -/
theorem inv_sympForm4 (R : Type*) [CommRing R] :
    (sympForm4 R)⁻¹ = -sympForm4 R := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_neg, sq_sympForm4, neg_neg]

/-- Alternating symplectic bilinear pairing `⟨u, v⟩ = u ⬝ᵥ (J₄ *ᵥ v)` on `Fin 4 → R`. -/
def sympPair4 {R : Type*} [CommRing R] (u v : Fin 4 → R) : R :=
  dotProduct u ((sympForm4 R).mulVec v)

/-- Coordinate formula `u₀ v₂ + u₁ v₃ - u₂ v₀ - u₃ v₁` for `sympPair4`. -/
@[scoped simp]
theorem sympPair4_apply {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    sympPair4 u v = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 := by
  unfold sympPair4
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, sympForm4, Matrix.of_apply,
    v4_0, v4_1, v4_2, v4_3]
  ring

/-- `sympPair4` is alternating (`⟨u, u⟩_{J₄} = 0`) and skew-symmetric (`⟨u, v⟩ = -⟨v, u⟩`). -/
theorem sympPair4_alt_and_skew {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    sympPair4 u u = 0 ∧ sympPair4 u v = -sympPair4 v u := by
  simp only [sympPair4_apply]
  exact ⟨by ring, by ring⟩

/-- Left `R`-linearity of `sympPair4`. -/
theorem sympPair4_linear_left {R : Type*} [CommRing R] (c : R) (u₁ u₂ v : Fin 4 → R) :
    sympPair4 (u₁ + u₂) v = sympPair4 u₁ v + sympPair4 u₂ v ∧
      sympPair4 (c • u₁) v = c * sympPair4 u₁ v := by
  simp only [sympPair4_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring⟩

/-- Universal nondegeneracy of `sympPair4` over any commutative ring `R`. -/
theorem eq_zero_of_forall_sympPair4 {R : Type*} [CommRing R] {u : Fin 4 → R}
    (hu : ∀ v : Fin 4 → R, sympPair4 u v = 0) : u = 0 := by
  have h0 : u 0 = 0 := by simpa [sympPair4_apply, v4_2, v4_3] using hu ![0, 0, 1, 0]
  have h1 : u 1 = 0 := by simpa [sympPair4_apply, v4_2, v4_3] using hu ![0, 0, 0, 1]
  have h2 : u 2 = 0 :=
    neg_eq_zero.mp (by simpa [sympPair4_apply, v4_2, v4_3] using hu ![1, 0, 0, 0])
  have h3 : u 3 = 0 :=
    neg_eq_zero.mp (by simpa [sympPair4_apply, v4_2, v4_3] using hu ![0, 1, 0, 0])
  exact vec4_eq ⟨h0, h1, h2, h3⟩

/-- Split $2$-plane frame `(frame, retract)` in `R ^ 4` for modeling Lagrangian $2$-planes. -/
structure LagPlane4 (R : Type*) where
  /-- Spanning $4 \times 2$ column frame matrix. -/
  frame : Matrix (Fin 4) (Fin 2) R
  /-- Splitting $2 \times 4$ left-inverse retraction matrix. -/
  retract : Matrix (Fin 2) (Fin 4) R

/-- Extensionality for `LagPlane4`. -/
@[scoped ext]
theorem LagPlane4.ext {R : Type*} {L₁ L₂ : LagPlane4 R}
    (hf : L₁.frame = L₂.frame) (hr : L₁.retract = L₂.retract) : L₁ = L₂ := by
  cases L₁
  cases L₂
  simp only [mk.injEq]
  exact ⟨hf, hr⟩

/-- Split isotropic Lagrangian $2$-plane predicate: `retract * frame = I₂` and
`frameᵀ * J₄ * frame = 0`. -/
def IsLagPlane4 {R : Type*} [CommRing R] (L : LagPlane4 R) : Prop :=
  L.retract * L.frame = 1 ∧ L.frame.transpose * sympForm4 R * L.frame = 0

/-- Columns of any `LagPlane4` satisfying `IsLagPlane4` are mutually `sympPair4`-orthogonal. -/
theorem sympPair4_lagPlane4_cols {R : Type*} [CommRing R] {L : LagPlane4 R}
    (hL : IsLagPlane4 L) (a b : Fin 2) :
    sympPair4 (fun i => L.frame i a) (fun i => L.frame i b) = 0 := by
  have hzero : (L.frame.transpose * sympForm4 R * L.frame) a b = 0 := by
    rw [hL.2]
    rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, sympForm4,
    Matrix.of_apply, v4_0, v4_1, v4_2, v4_3] at hzero
  rw [sympPair4_apply]
  linear_combination hzero

/-- Closed ground `LagPlane4` producer over `ZMod 5` attached to `[[2, 3], [3, 1]]`. -/
def lagEx5 : LagPlane4 (ZMod 5) :=
  ⟨Matrix.of ![![1, 0], ![0, 1], ![2, 3], ![3, 1]],
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]⟩

/-- Closed ground `LagPlane4` producer over `ZMod 7` attached to `[[3, 2], [2, 5]]`. -/
def lagEx7 : LagPlane4 (ZMod 7) :=
  ⟨Matrix.of ![![1, 0], ![0, 1], ![3, 2], ![2, 5]],
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]⟩

/-- Ground verification of `IsLagPlane4` and non-coordinate entries for `lagEx5`. -/
theorem lagEx5_valid :
    lagEx5.frame 2 1 = 3 ∧ lagEx5.retract 1 1 = 1 ∧ IsLagPlane4 lagEx5 :=
  ⟨rfl, rfl, ⟨by decide, by decide⟩⟩

/-- Ground verification of `IsLagPlane4` and non-coordinate entries for `lagEx7`. -/
theorem lagEx7_valid :
    lagEx7.frame 3 1 = 5 ∧ lagEx7.retract 0 0 = 1 ∧ IsLagPlane4 lagEx7 :=
  ⟨rfl, rfl, ⟨by decide, by decide⟩⟩

/-! ### 2. $\mathrm{GSp}_4$ Similitude, Exact Pfaffian Identity, and Palindromic `charpoly` -/

/-- General symplectic similitude relation `Aᵀ * J₄ * A = μ • J₄` on `Matrix (Fin 4) (Fin 4) R`. -/
def IsSympSimil {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  A.transpose * sympForm4 R * A = μ • sympForm4 R

/-- Transport a `LagPlane4` by a matrix `A` and its left inverse `Ainv`. -/
def mapLagPlane4 {R : Type*} [CommRing R] (A Ainv : Matrix (Fin 4) (Fin 4) R)
    (L : LagPlane4 R) : LagPlane4 R :=
  ⟨A * L.frame, L.retract * Ainv⟩

/-- Any `IsSympSimil A μ` with left inverse `Ainv * A = 1` preserves `IsLagPlane4`. -/
theorem isLagPlane4_mapLagPlane4 {R : Type*} [CommRing R]
    {A Ainv : Matrix (Fin 4) (Fin 4) R} {μ : R} {L : LagPlane4 R}
    (hA : IsSympSimil A μ) (hinv : Ainv * A = 1) (hL : IsLagPlane4 L) :
    IsLagPlane4 (mapLagPlane4 A Ainv L) ∧ (mapLagPlane4 A Ainv L).frame = A * L.frame := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · change (L.retract * Ainv) * (A * L.frame) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ainv, hinv, Matrix.one_mul, hL.1]
  · change (A * L.frame).transpose * sympForm4 R * (A * L.frame) = 0
    have hassoc : (A * L.frame).transpose * sympForm4 R * (A * L.frame) =
        L.frame.transpose * (A.transpose * sympForm4 R * A) * L.frame := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hA, Matrix.mul_smul, Matrix.smul_mul, hL.2, smul_zero]

/-- Identity matrix satisfies `IsSympSimil 1 1`. -/
theorem isSympSimil_one (R : Type*) [CommRing R] :
    IsSympSimil (1 : Matrix (Fin 4) (Fin 4) R) 1 := by
  simp [IsSympSimil]

/-- Multiplicativity of symplectic similitudes: `μ(A * B) = μ(A) * μ(B)`. -/
theorem isSympSimil_mul {R : Type*} [CommRing R]
    {A B : Matrix (Fin 4) (Fin 4) R} {μ₁ μ₂ : R}
    (hA : IsSympSimil A μ₁) (hB : IsSympSimil B μ₂) :
    IsSympSimil (A * B) (μ₁ * μ₂) := by
  unfold IsSympSimil at hA hB ⊢
  calc
    (A * B).transpose * sympForm4 R * (A * B)
      = B.transpose * (A.transpose * sympForm4 R * A) * B := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = B.transpose * (μ₁ • sympForm4 R) * B := by rw [hA]
    _ = μ₁ • (B.transpose * sympForm4 R * B) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = μ₁ • (μ₂ • sympForm4 R) := by rw [hB]
    _ = (μ₁ * μ₂) • sympForm4 R := smul_smul μ₁ μ₂ (sympForm4 R)

/-- Uniqueness of the similitude multiplier `μ` for `IsSympSimil A μ`. -/
theorem simil_unique {R : Type*} [CommRing R] {A : Matrix (Fin 4) (Fin 4) R} {μ₁ μ₂ : R}
    (h1 : IsSympSimil A μ₁) (h2 : IsSympSimil A μ₂) : μ₁ = μ₂ := by
  have heq : μ₁ • sympForm4 R = μ₂ • sympForm4 R := h1.symm.trans h2
  have h02 := congrFun (congrFun heq 0) 2
  have hj : sympForm4 R 0 2 = 1 := rfl
  simpa [hj] using h02

/-- `sympPair4` equivariance under `IsSympSimil A μ`: `⟨A u, A v⟩_{J₄} = μ * ⟨u, v⟩_{J₄}`. -/
theorem sympPair4_mulVec_of_simil {R : Type*} [CommRing R]
    {A : Matrix (Fin 4) (Fin 4) R} {μ : R} (hA : IsSympSimil A μ) (u v : Fin 4 → R) :
    sympPair4 (A.mulVec u) (A.mulVec v) = μ * sympPair4 u v := by
  unfold sympPair4
  calc
    dotProduct (A.mulVec u) ((sympForm4 R).mulVec (A.mulVec v))
      = dotProduct (vecMul (A.mulVec u) (sympForm4 R)) (A.mulVec v) :=
        Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (vecMul (vecMul (A.mulVec u) (sympForm4 R)) A) v :=
        Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (vecMul (vecMul (vecMul u A.transpose) (sympForm4 R)) A) v := by
        rw [← Matrix.vecMul_transpose]
    _ = dotProduct (vecMul u (A.transpose * sympForm4 R * A)) v := by
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
    _ = dotProduct (vecMul u (μ • sympForm4 R)) v := by rw [hA]
    _ = dotProduct u ((μ • sympForm4 R).mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = μ * dotProduct u ((sympForm4 R).mulVec v) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Diagonal Siegel torus matrix `diag(a, b, c, d)` in `Matrix (Fin 4) (Fin 4) R`. -/
def diagSiegel4 {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![a, b, c, d]

/-- Upper Siegel shear `[[I₂, S], [0, I₂]]` for symmetric `S = [[s₁₁, s₁₂], [s₁₂, s₂₂]]`. -/
def siegelShear4 {R : Type*} [CommRing R] (s₁₁ s₁₂ s₂₂ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 0, s₁₁, s₁₂], ![0, 1, s₁₂, s₂₂], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private theorem cong_sympForm4_apply {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (A.transpose * sympForm4 R * A) i j =
      A 0 i * A 2 j + A 1 i * A 3 j - A 2 i * A 0 j - A 3 i * A 1 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, sympForm4,
    Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
  ring

/-- `diagSiegel4 a b c d` satisfies `IsSympSimil _ μ` whenever `a * c = μ` and `b * d = μ`, while
`siegelShear4 s₁₁ s₁₂ s₂₂` satisfies `IsSympSimil _ 1`. -/
theorem isSympSimil_diag_and_shear {R : Type*} [CommRing R]
    {a b c d μ : R} (hac : a * c = μ) (hbd : b * d = μ) (s₁₁ s₁₂ s₂₂ : R) :
    IsSympSimil (diagSiegel4 a b c d) μ ∧
      IsSympSimil (siegelShear4 s₁₁ s₁₂ s₂₂) 1 := by
  refine ⟨?_, ?_⟩
  · unfold IsSympSimil diagSiegel4
    have entry (i j : Fin 4) :
        ((Matrix.diagonal ![a, b, c, d]).transpose * sympForm4 R *
            Matrix.diagonal ![a, b, c, d]) i j =
          ![a, b, c, d] i * sympForm4 R i j * ![a, b, c, d] j := by
      rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have z (i j : Fin 4) (h : sympForm4 R i j = 0) :
        ((Matrix.diagonal ![a, b, c, d]).transpose * sympForm4 R *
            Matrix.diagonal ![a, b, c, d]) i j = (μ • sympForm4 R) i j := by
      rw [entry, Matrix.smul_apply, h, smul_zero, mul_zero, zero_mul]
    refine mat4_eq ⟨z 0 0 rfl, z 0 1 rfl, ?_, z 0 3 rfl⟩
      ⟨z 1 0 rfl, z 1 1 rfl, z 1 2 rfl, ?_⟩
      ⟨?_, z 2 1 rfl, z 2 2 rfl, z 2 3 rfl⟩
      ⟨z 3 0 rfl, ?_, z 3 2 rfl, z 3 3 rfl⟩
    · rw [entry]
      simp only [Matrix.smul_apply, smul_eq_mul, sympForm4, Matrix.of_apply, v4_0, v4_2]
      linear_combination hac
    · rw [entry]
      simp only [Matrix.smul_apply, smul_eq_mul, sympForm4, Matrix.of_apply, v4_1, v4_3]
      linear_combination hbd
    · rw [entry]
      simp only [Matrix.smul_apply, smul_eq_mul, sympForm4, Matrix.of_apply, v4_0, v4_2]
      linear_combination -hac
    · rw [entry]
      simp only [Matrix.smul_apply, smul_eq_mul, sympForm4, Matrix.of_apply, v4_1, v4_3]
      linear_combination -hbd
  · unfold IsSympSimil
    rw [one_smul]
    have sh (i j : Fin 4) :
        ((siegelShear4 s₁₁ s₁₂ s₂₂).transpose * sympForm4 R * siegelShear4 s₁₁ s₁₂ s₂₂) i j =
          (siegelShear4 s₁₁ s₁₂ s₂₂) 0 i * (siegelShear4 s₁₁ s₁₂ s₂₂) 2 j +
            (siegelShear4 s₁₁ s₁₂ s₂₂) 1 i * (siegelShear4 s₁₁ s₁₂ s₂₂) 3 j -
            (siegelShear4 s₁₁ s₁₂ s₂₂) 2 i * (siegelShear4 s₁₁ s₁₂ s₂₂) 0 j -
            (siegelShear4 s₁₁ s₁₂ s₂₂) 3 i * (siegelShear4 s₁₁ s₁₂ s₂₂) 1 j :=
      cong_sympForm4_apply _ i j
    apply mat4_eq
    · rw [sh, sh, sh, sh]
      simp only [siegelShear4, sympForm4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rw [sh, sh, sh, sh]
      simp only [siegelShear4, sympForm4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rw [sh, sh, sh, sh]
      simp only [siegelShear4, sympForm4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rw [sh, sh, sh, sh]
      simp only [siegelShear4, sympForm4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
      exact ⟨by ring, by ring, by ring, by ring⟩

/-- Canonical $4 \times 4$ Pfaffian polynomial `M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2`. -/
def pfaffian4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

/-- `pfaffian4 (sympForm4 R) = -1` and `pfaffian4 (μ • sympForm4 R) = -μ ^ 2`. -/
@[scoped simp]
theorem pfaffian4_sympForm4 {R : Type*} [CommRing R] (μ : R) :
    pfaffian4 (sympForm4 R) = -1 ∧ pfaffian4 (μ • sympForm4 R) = -μ ^ 2 := by
  refine ⟨?_, ?_⟩
  · unfold pfaffian4
    simp only [sympForm4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
    ring
  · unfold pfaffian4
    simp only [Matrix.smul_apply, smul_eq_mul, sympForm4, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
    ring

/-- For every skew-symmetric $4 \times 4$ matrix `Mᵀ = -M` with vanishing diagonal,
`pfaffian4 M ^ 2 = M.det`. -/
theorem pfaffian4_sq_of_alt {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hskew : M.transpose = -M) (hdiag : ∀ i : Fin 4, M i i = 0) :
    pfaffian4 M ^ 2 = M.det := by
  have h10 : M 1 0 = -M 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hskew 0) 1
  have h20 : M 2 0 = -M 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hskew 0) 2
  have h30 : M 3 0 = -M 0 3 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hskew 0) 3
  have h21 : M 2 1 = -M 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hskew 1) 2
  have h31 : M 3 1 = -M 1 3 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hskew 1) 3
  have h32 : M 3 2 = -M 2 3 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hskew 2) 3
  rw [det_fin4_expand, hdiag 0, hdiag 1, hdiag 2, hdiag 3, h10, h20, h30, h21, h31, h32]
  unfold pfaffian4
  ring

/-- Universal Pfaffian congruence identity: `pfaffian4 (Aᵀ * sympForm4 R * A) = -A.det`. -/
theorem pfaffian4_cong_sympForm4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    pfaffian4 (A.transpose * sympForm4 R * A) = -A.det := by
  unfold pfaffian4
  rw [cong_sympForm4_apply, cong_sympForm4_apply, cong_sympForm4_apply, cong_sympForm4_apply,
    cong_sympForm4_apply, cong_sympForm4_apply, det_fin4_expand]
  ring

/-- Exact Pfaffian determinant law for `GSp_4`: `A.det = μ ^ 2` and `A.det ^ 2 = μ ^ 4`. -/
theorem det_eq_sq_of_isSympSimil {R : Type*} [CommRing R]
    {A : Matrix (Fin 4) (Fin 4) R} {μ : R} (hA : IsSympSimil A μ) :
    A.det = μ ^ 2 ∧ A.det ^ 2 = μ ^ 4 := by
  have hpf := congrArg pfaffian4 hA
  rw [pfaffian4_cong_sympForm4, (pfaffian4_sympForm4 μ).2] at hpf
  have hdet : A.det = μ ^ 2 := neg_injective hpf
  refine ⟨hdet, ?_⟩
  rw [hdet]
  ring

/-- Guarded inverse and transpose similitude laws over a field `K` (`IsUnit A.det`, `μ ≠ 0`). -/
theorem isSympSimil_inv_and_transpose {K : Type*} [Field K]
    {A : Matrix (Fin 4) (Fin 4) K} {μ : K}
    (hA : IsSympSimil A μ) (hdet : IsUnit A.det) (hμ : μ ≠ 0) :
    IsSympSimil A⁻¹ μ⁻¹ ∧ IsSympSimil A.transpose μ ∧
      sympForm4 K * A * (sympForm4 K)⁻¹ = μ • (A⁻¹).transpose := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hATdet : IsUnit A.transpose.det := (Matrix.det_transpose A).symm ▸ hdet
  have hATAinv : A.transpose⁻¹ * A.transpose = 1 := Matrix.nonsing_inv_mul A.transpose hATdet
  have hinv_tr : A.transpose⁻¹ = (A⁻¹).transpose := (Matrix.transpose_nonsing_inv A).symm
  have step1 : sympForm4 K * A = μ • ((A⁻¹).transpose * sympForm4 K) := by
    calc
      sympForm4 K * A = A.transpose⁻¹ * (A.transpose * sympForm4 K * A) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hATAinv, Matrix.one_mul]
      _ = μ • ((A⁻¹).transpose * sympForm4 K) := by rw [hA, hinv_tr, Matrix.mul_smul]
  have hconj : sympForm4 K * A * (sympForm4 K)⁻¹ = μ • (A⁻¹).transpose := by
    rw [step1, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_sympForm4 K), Matrix.mul_one]
  have hinv : IsSympSimil A⁻¹ μ⁻¹ := by
    unfold IsSympSimil
    calc
      (A⁻¹).transpose * sympForm4 K * A⁻¹
        = μ⁻¹ • ((μ • ((A⁻¹).transpose * sympForm4 K)) * A⁻¹) := by
          rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • sympForm4 K := by rw [← step1, Matrix.mul_assoc, hAAinv, Matrix.mul_one]
  have htr : IsSympSimil A.transpose μ := by
    unfold IsSympSimil
    rw [Matrix.transpose_transpose]
    let X : Matrix (Fin 4) (Fin 4) K := μ⁻¹ • (A.transpose * sympForm4 K)
    let Y : Matrix (Fin 4) (Fin 4) K := A * (-sympForm4 K)
    have huX : IsUnit X.det := by
      change IsUnit (μ⁻¹ • (A.transpose * sympForm4 K)).det
      rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, det_sympForm4, mul_one,
        Fintype.card_fin]
      exact (IsUnit.mk0 (μ⁻¹ ^ 4) (pow_ne_zero 4 (inv_ne_zero hμ))).mul hdet
    have hXY : X * Y = 1 := by
      change (μ⁻¹ • (A.transpose * sympForm4 K)) * (A * (-sympForm4 K)) = 1
      calc
        (μ⁻¹ • (A.transpose * sympForm4 K)) * (A * (-sympForm4 K))
          = μ⁻¹ • ((A.transpose * sympForm4 K * A) * (-sympForm4 K)) := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = (μ⁻¹ * μ) • (sympForm4 K * (-sympForm4 K)) := by rw [hA, Matrix.smul_mul, smul_smul]
        _ = 1 := by rw [inv_mul_cancel₀ hμ, Matrix.mul_neg, sq_sympForm4, neg_neg, one_smul]
    have hXinv : X⁻¹ = Y := by
      rw [← Matrix.mul_one X⁻¹, ← hXY, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul X huX,
        Matrix.one_mul]
    have hYX : (A * (-sympForm4 K)) * (μ⁻¹ • (A.transpose * sympForm4 K)) = 1 := by
      change Y * X = 1
      rw [← hXinv]
      exact Matrix.nonsing_inv_mul X huX
    calc
      A * sympForm4 K * A.transpose
        = A * sympForm4 K * A.transpose * (-(sympForm4 K * sympForm4 K)) := by
          rw [sq_sympForm4, neg_neg, Matrix.mul_one]
      _ = μ • (((A * (-sympForm4 K)) * (μ⁻¹ • (A.transpose * sympForm4 K))) * sympForm4 K) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
            smul_neg, Matrix.mul_assoc, smul_smul, mul_inv_cancel₀ hμ, one_smul]
      _ = μ • sympForm4 K := by rw [hYX, Matrix.one_mul]
  exact ⟨hinv, htr, hconj⟩

/-- Palindromic characteristic polynomial functional equation for `GSp_4(K)`. -/
theorem charpoly_symp_palindromic {K : Type*} [Field K]
    {A : Matrix (Fin 4) (Fin 4) K} {μ x : K}
    (hA : IsSympSimil A μ) (hdet : IsUnit A.det) (hμ : μ ≠ 0) (hx : x ≠ 0) :
    x ^ 4 * A.charpoly.eval (μ * x⁻¹) = μ ^ 2 * A.charpoly.eval x := by
  have _ := hdet
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat :
      (x • A.transpose * sympForm4 K) * (Matrix.scalar (Fin 4) (μ * x⁻¹) - A) =
        (-μ) • ((Matrix.scalar (Fin 4) x - A.transpose) * sympForm4 K) := by
    rw [scalar_fin4_smul (μ * x⁻¹), scalar_fin4_smul x, mul_sub, sub_mul]
    have hleft :
        (x • A.transpose * sympForm4 K) * ((μ * x⁻¹) • (1 : Matrix (Fin 4) (Fin 4) K)) =
          μ • (A.transpose * sympForm4 K) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        inv_mul_cancel_right₀ hx μ]
    have hright :
        (x • A.transpose * sympForm4 K) * A = (x * μ) • sympForm4 K := by
      calc
        (x • A.transpose * sympForm4 K) * A
          = x • (A.transpose * sympForm4 K * A) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = x • (μ • sympForm4 K) := by rw [hA]
        _ = (x * μ) • sympForm4 K := smul_smul x μ (sympForm4 K)
    rw [hleft, hright]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.one_mul, smul_eq_mul]
    ring
  have hdet_eq := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin, det_sympForm4,
    mul_one, mul_one, det_scalar_sub_transpose, (det_eq_sq_of_isSympSimil hA).1] at hdet_eq
  apply mul_left_cancel₀ (pow_ne_zero 2 hμ)
  linear_combination hdet_eq

/-! ### 3. Exterior-Square Plucker Representation $\Lambda^2$ and Cyclotomic Pole Criterion -/

/-- First row/column index of each of the 6 ordered pairs `(01, 02, 03, 12, 13, 23)` in `Fin 4`. -/
def pluckerFst : Fin 6 → Fin 4 :=
  ![0, 0, 0, 1, 1, 2]

/-- Second row/column index of each of the 6 ordered pairs `(01, 02, 03, 12, 13, 23)` in `Fin 4`. -/
def pluckerSnd : Fin 6 → Fin 4 :=
  ![1, 2, 3, 2, 3, 3]

/-- Strict ordering `pluckerFst p < pluckerSnd p` for every `p : Fin 6`. -/
theorem pluckerFst_lt_pluckerSnd (p : Fin 6) : pluckerFst p < pluckerSnd p := by
  fin_cases p
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem plucker_pair_inj :
    ∀ p q : Fin 6, pluckerFst p = pluckerFst q → pluckerSnd p = pluckerSnd q → p = q := by
  decide

/-- Explicit $6 \times 6$ exterior-square Plucker matrix $\Lambda^2(A)$ of $2 \times 2$ minors. -/
def pluckerMap {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun p q =>
    A (pluckerFst p) (pluckerFst q) * A (pluckerSnd p) (pluckerSnd q) -
      A (pluckerFst p) (pluckerSnd q) * A (pluckerSnd p) (pluckerFst q)

/-- Entry formula for `pluckerMap A`. -/
@[scoped simp]
theorem pluckerMap_apply {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) (p q : Fin 6) :
    pluckerMap A p q =
      A (pluckerFst p) (pluckerFst q) * A (pluckerSnd p) (pluckerSnd q) -
        A (pluckerFst p) (pluckerSnd q) * A (pluckerSnd p) (pluckerFst q) :=
  rfl

/-- `pluckerMap` preserves the identity matrix: `Λ²(I₄) = I₆`. -/
@[scoped simp]
theorem pluckerMap_one (R : Type*) [CommRing R] :
    pluckerMap (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  ext p q
  rw [pluckerMap_apply]
  have hcross :
      (1 : Matrix (Fin 4) (Fin 4) R) (pluckerFst p) (pluckerSnd q) *
        (1 : Matrix (Fin 4) (Fin 4) R) (pluckerSnd p) (pluckerFst q) = 0 := by
    by_cases hfs : pluckerFst p = pluckerSnd q
    · have hsf : pluckerSnd p ≠ pluckerFst q := by
        intro heq
        have hlt1 := pluckerFst_lt_pluckerSnd p
        have hlt2 := pluckerFst_lt_pluckerSnd q
        rw [hfs, heq] at hlt1
        exact lt_asymm hlt1 hlt2
      rw [Matrix.one_apply_ne hsf, mul_zero]
    · rw [Matrix.one_apply_ne hfs, zero_mul]
  rw [hcross, sub_zero]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [Matrix.one_apply_ne hpq]
    by_cases hf : pluckerFst p = pluckerFst q
    · have hs : pluckerSnd p ≠ pluckerSnd q := fun hs => hpq (plucker_pair_inj p q hf hs)
      rw [Matrix.one_apply_ne hs, mul_zero]
    · rw [Matrix.one_apply_ne hf, zero_mul]

/-- `pluckerMap` commutes with transpose and scales quadratically under scalars. -/
theorem pluckerMap_transpose_and_smul {R : Type*} [CommRing R]
    (c : R) (A : Matrix (Fin 4) (Fin 4) R) :
    pluckerMap A.transpose = (pluckerMap A).transpose ∧
      pluckerMap (c • A) = (c ^ 2) • pluckerMap A := by
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [pluckerMap_apply, Matrix.transpose_apply]
    ring
  · ext p q
    simp only [pluckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem minor2_cauchy_binet {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) R) (i₁ i₂ j₁ j₂ : Fin 4) :
    (A * B) i₁ j₁ * (A * B) i₂ j₂ - (A * B) i₁ j₂ * (A * B) i₂ j₁ =
      ∑ r : Fin 6,
        (A i₁ (pluckerFst r) * A i₂ (pluckerSnd r) -
          A i₁ (pluckerSnd r) * A i₂ (pluckerFst r)) *
        (B (pluckerFst r) j₁ * B (pluckerSnd r) j₂ -
          B (pluckerFst r) j₂ * B (pluckerSnd r) j₁) := by
  rw [sum_fin6_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, pluckerFst, pluckerSnd,
    v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
  ring

/-- Cauchy-Binet functoriality: `pluckerMap (A * B) = pluckerMap A * pluckerMap B`. -/
theorem pluckerMap_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R) :
    pluckerMap (A * B) = pluckerMap A * pluckerMap B := by
  ext p q
  have hrhs : (pluckerMap A * pluckerMap B) p q =
      ∑ r : Fin 6, pluckerMap A p r * pluckerMap B r q := Matrix.mul_apply
  simp only [hrhs, pluckerMap_apply]
  exact minor2_cauchy_binet A B (pluckerFst p) (pluckerSnd p) (pluckerFst q) (pluckerSnd q)

/-- Universal ring-level exterior-square trace identity
`2 * (pluckerMap A).trace = A.trace ^ 2 - (A * A).trace`. -/
theorem two_mul_trace_pluckerMap {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    2 * (pluckerMap A).trace = A.trace ^ 2 - (A * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_fin6_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [pluckerMap_apply, Matrix.mul_apply, Fin.sum_univ_four, pluckerFst, pluckerSnd,
    v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
  ring

/-- Characteristic-zero field exterior-square trace formula
`(pluckerMap A).trace = (A.trace ^ 2 - (A * A).trace) / 2`. -/
theorem trace_pluckerMap_div_two {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 4) (Fin 4) K) :
    (pluckerMap A).trace = (A.trace ^ 2 - (A * A).trace) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm]
  exact two_mul_trace_pluckerMap A

/-- Plucker coordinate vector `![0, 1, 0, 0, 1, 0]` of `sympForm4 R = e₀ ∧ e₂ + e₁ ∧ e₃`. -/
def sympPluckerVec (R : Type*) [CommRing R] : Fin 6 → R :=
  ![0, 1, 0, 0, 1, 0]

/-- Bijection from `Fin 6 → R` onto alternating $4 \times 4$ matrices. -/
def pluckerToSkew {R : Type*} [CommRing R] (v : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, v 0, v 1, v 2], ![-v 0, 0, v 3, v 4],
    ![-v 1, -v 3, 0, v 5], ![-v 2, -v 4, -v 5, 0]]

/-- `pluckerToSkew` sends `sympPluckerVec R` to `sympForm4 R` and produces a skew-symmetric
matrix with Pfaffian `v₀ v₅ - v₁ v₄ + v₂ v₃`. -/
@[scoped simp]
theorem pluckerToSkew_basic {R : Type*} [CommRing R] (v : Fin 6 → R) :
    pluckerToSkew (sympPluckerVec R) = sympForm4 R ∧
      (pluckerToSkew v).transpose = -pluckerToSkew v ∧
      pfaffian4 (pluckerToSkew v) = v 0 * v 5 - v 1 * v 4 + v 2 * v 3 := by
  refine ⟨?_, ?_, ?_⟩
  · apply mat4_eq
    · simp [pluckerToSkew, sympPluckerVec, sympForm4, v4_2, v4_3, v6_2]
    · simp [pluckerToSkew, sympPluckerVec, sympForm4, v4_2, v4_3, v6_3, v6_4]
    · simp [pluckerToSkew, sympPluckerVec, sympForm4, v4_2, v4_3, v6_3, v6_5]
    · simp [pluckerToSkew, sympPluckerVec, sympForm4, v4_2, v4_3, v6_2, v6_4, v6_5]
  · apply mat4_eq
    · simp [pluckerToSkew, v4_2, v4_3]
    · simp [pluckerToSkew, v4_2, v4_3]
    · simp [pluckerToSkew, v4_2, v4_3]
    · simp [pluckerToSkew, v4_2, v4_3]
  · unfold pfaffian4
    simp only [pluckerToSkew, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]

/-- Injectivity and `R`-linearity of `pluckerToSkew`. -/
theorem pluckerToSkew_injective {R : Type*} [CommRing R] {v₁ v₂ : Fin 6 → R}
    (h : pluckerToSkew v₁ = pluckerToSkew v₂) (c : R) :
    v₁ = v₂ ∧ pluckerToSkew (c • v₁) = c • pluckerToSkew v₁ := by
  refine ⟨?_, ?_⟩
  · ext p
    fin_cases p
    · simpa [pluckerToSkew] using congrFun (congrFun h 0) 1
    · simpa [pluckerToSkew, v4_2] using congrFun (congrFun h 0) 2
    · simpa [pluckerToSkew, v4_3] using congrFun (congrFun h 0) 3
    · simpa [pluckerToSkew, v4_2] using congrFun (congrFun h 1) 2
    · simpa [pluckerToSkew, v4_3] using congrFun (congrFun h 1) 3
    · simpa [pluckerToSkew, v4_2, v4_3] using congrFun (congrFun h 2) 3
  · apply mat4_eq
    · simp [pluckerToSkew, v4_2, v4_3]
    · simp [pluckerToSkew, v4_2, v4_3, mul_neg]
    · simp [pluckerToSkew, v4_2, v4_3, mul_neg]
    · simp [pluckerToSkew, v4_2, v4_3, mul_neg]

/-- Universal intertwining identity `Aᵀ * pluckerToSkew v * A = pluckerToSkew ((Λ² A)ᵀ *ᵥ v)`. -/
theorem cong_pluckerToSkew {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (v : Fin 6 → R) :
    A.transpose * pluckerToSkew v * A =
      pluckerToSkew ((pluckerMap A).transpose.mulVec v) := by
  have hmulVec (q : Fin 6) :
      ((pluckerMap A).transpose.mulVec v) q =
        v 0 * (A 0 (pluckerFst q) * A 1 (pluckerSnd q) - A 0 (pluckerSnd q) * A 1 (pluckerFst q)) +
        v 1 * (A 0 (pluckerFst q) * A 2 (pluckerSnd q) - A 0 (pluckerSnd q) * A 2 (pluckerFst q)) +
        v 2 * (A 0 (pluckerFst q) * A 3 (pluckerSnd q) - A 0 (pluckerSnd q) * A 3 (pluckerFst q)) +
        v 3 * (A 1 (pluckerFst q) * A 2 (pluckerSnd q) - A 1 (pluckerSnd q) * A 2 (pluckerFst q)) +
        v 4 * (A 1 (pluckerFst q) * A 3 (pluckerSnd q) - A 1 (pluckerSnd q) * A 3 (pluckerFst q)) +
        v 5 * (A 2 (pluckerFst q) * A 3 (pluckerSnd q) -
          A 2 (pluckerSnd q) * A 3 (pluckerFst q)) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin6_eq]
    simp only [Matrix.transpose_apply, pluckerMap_apply, pluckerFst, pluckerSnd,
      v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
    ring
  have hentry (i j : Fin 4) :
      (A.transpose * pluckerToSkew v * A) i j =
        v 0 * (A 0 i * A 1 j - A 1 i * A 0 j) + v 1 * (A 0 i * A 2 j - A 2 i * A 0 j) +
          v 2 * (A 0 i * A 3 j - A 3 i * A 0 j) + v 3 * (A 1 i * A 2 j - A 2 i * A 1 j) +
          v 4 * (A 1 i * A 3 j - A 3 i * A 1 j) + v 5 * (A 2 i * A 3 j - A 3 i * A 2 j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, pluckerToSkew,
      Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
    ring
  have diag_eq (i : Fin 4) : (A.transpose * pluckerToSkew v * A) i i = 0 := by
    rw [hentry]
    ring
  have upper_eq (q : Fin 6) :
      (A.transpose * pluckerToSkew v * A) (pluckerFst q) (pluckerSnd q) =
        ((pluckerMap A).transpose.mulVec v) q := by
    rw [hentry, hmulVec]
    ring
  have lower_eq (q : Fin 6) :
      (A.transpose * pluckerToSkew v * A) (pluckerSnd q) (pluckerFst q) =
        -((pluckerMap A).transpose.mulVec v) q := by
    rw [hentry, hmulVec]
    ring
  apply mat4_eq
  · simp only [pluckerToSkew, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
    exact ⟨diag_eq 0, upper_eq 0, upper_eq 1, upper_eq 2⟩
  · simp only [pluckerToSkew, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
    exact ⟨lower_eq 0, diag_eq 1, upper_eq 3, upper_eq 4⟩
  · simp only [pluckerToSkew, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
    exact ⟨lower_eq 1, lower_eq 3, diag_eq 2, upper_eq 5⟩
  · simp only [pluckerToSkew, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
    exact ⟨lower_eq 2, lower_eq 4, lower_eq 5, diag_eq 3⟩

/-- **Weissauer-Bellaiche-Chenevier-Sorensen Exterior-Square Equivalence**: over **any**
commutative ring `R`, `IsSympSimil A μ` holds iff `(Λ² A)ᵀ` fixes `sympPluckerVec R` with
eigenvalue `μ`. -/
theorem isSympSimil_iff_plucker_eigenvec {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (μ : R) :
    IsSympSimil A μ ↔
      (pluckerMap A).transpose.mulVec (sympPluckerVec R) = μ • sympPluckerVec R := by
  unfold IsSympSimil
  rw [← (pluckerToSkew_basic (sympPluckerVec R)).1, cong_pluckerToSkew]
  have hsmul := (pluckerToSkew_injective (R := R) (v₁ := sympPluckerVec R)
    (v₂ := sympPluckerVec R) rfl μ).2
  exact ⟨fun h => (pluckerToSkew_injective (h.trans hsmul.symm) 0).1,
    fun h => (congrArg pluckerToSkew h).trans hsmul⟩

/-- Canonical `R`-linear symplectic contraction `w ↦ v_{J₄} ⬝ᵥ w` on `Fin 6 → R` realizing
the exterior-square pairing `⋀²(R⁴) →ₗ[R] R`. -/
def sympWedgeLin (R : Type*) [CommRing R] : (Fin 6 → R) →ₗ[R] R where
  toFun w := dotProduct (sympPluckerVec R) w
  map_add' x y := dotProduct_add (sympPluckerVec R) x y
  map_smul' c x := by simp [dotProduct_smul]

/-- Coordinate evaluation `sympWedgeLin R w = w 1 + w 4` of the `⋀²(R⁴)` symplectic pairing. -/
@[scoped simp]
theorem sympWedgeLin_apply (R : Type*) [CommRing R] (w : Fin 6 → R) :
    sympWedgeLin R w = w 1 + w 4 := by
  change dotProduct (sympPluckerVec R) w = w 1 + w 4
  unfold dotProduct
  rw [sum_fin6_eq]
  simp only [sympPluckerVec, v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]
  ring

/-- `LinearMap` exterior-square pairing characterization: `IsSympSimil A μ` holds iff
`sympWedgeLin R` intertwines `pluckerMap A` with multiplication by `μ`. -/
theorem isSympSimil_equiv_sympWedgeLin {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (μ : R) :
    IsSympSimil A μ ↔
      ∀ w : Fin 6 → R, sympWedgeLin R ((pluckerMap A).mulVec w) = μ * sympWedgeLin R w := by
  rw [isSympSimil_iff_plucker_eigenvec]
  have rhs_eq (w : Fin 6 → R) : sympWedgeLin R w = dotProduct (sympPluckerVec R) w := rfl
  have lhs_eq (w : Fin 6 → R) :
      sympWedgeLin R ((pluckerMap A).mulVec w) =
        dotProduct ((pluckerMap A).transpose.mulVec (sympPluckerVec R)) w := by
    rw [rhs_eq, Matrix.dotProduct_mulVec]
    exact congrArg (fun u => dotProduct u w)
      (Matrix.vecMul_transpose (pluckerMap A).transpose (sympPluckerVec R))
  constructor
  · intro heig w
    rw [lhs_eq w, rhs_eq w, heig, smul_dotProduct, smul_eq_mul]
  · intro hall
    have eval_coord (u : Fin 6 → R) (p : Fin 6) :
        dotProduct u (fun q => if q = p then (1 : R) else 0) = u p := by
      simp [dotProduct]
    ext p
    have hp := hall (fun q => if q = p then 1 else 0)
    rw [lhs_eq, rhs_eq, eval_coord, eval_coord] at hp
    simpa using hp

/-- Cohomological Siegel weight pair `(k₁, k₂)` governing `3 - k₁ - k₂`. -/
structure SpinorWeight where
  /-- Major Siegel weight `k₁`. -/
  k₁ : ℕ
  /-- Minor Siegel weight `k₂`. -/
  k₂ : ℕ

/-- Extensionality for `SpinorWeight`. -/
@[scoped ext]
theorem SpinorWeight.ext {w₁ w₂ : SpinorWeight}
    (h1 : w₁.k₁ = w₂.k₁) (h2 : w₁.k₂ = w₂.k₂) : w₁ = w₂ := by
  cases w₁
  cases w₂
  simp only [mk.injEq]
  exact ⟨h1, h2⟩

/-- Cyclotomic similitude exponent `3 - k₁ - k₂ : ℤ` of a cohomological Siegel weight `w`. -/
def cycloExp (w : SpinorWeight) : ℤ :=
  3 - (w.k₁ : ℤ) - (w.k₂ : ℤ)

/-- Cyclotomic similitude character `ε(g) ^ (3 - k₁ - k₂) ∈ Rˣ` evaluated via `Units` `zpow`. -/
def spinorMult {G R : Type*} [Group G] [CommRing R]
    (eps : G →* Rˣ) (w : SpinorWeight) (g : G) : Rˣ :=
  eps g ^ cycloExp w

/-- Multiplicativity of `spinorMult eps w` in `Rˣ`. -/
theorem spinorMult_mul {G R : Type*} [Group G] [CommRing R]
    (eps : G →* Rˣ) (w : SpinorWeight) (g h : G) :
    spinorMult eps w (g * h) = spinorMult eps w g * spinorMult eps w h ∧
      spinorMult eps w 1 = 1 := by
  refine ⟨?_, ?_⟩
  · unfold spinorMult
    rw [map_mul, mul_zpow]
  · unfold spinorMult
    rw [map_one, one_zpow]

/-- Closed ground `SpinorWeight` producer `(4, 2)` (`cycloExp = -3`). -/
def weightEx42 : SpinorWeight :=
  ⟨4, 2⟩

/-- Closed ground `SpinorWeight` producer `(5, 3)` (`cycloExp = -5`). -/
def weightEx53 : SpinorWeight :=
  ⟨5, 3⟩

/-- Ground verification of `cycloExp` and weight distinctness on `weightEx42` and `weightEx53`. -/
theorem weightEx_props :
    cycloExp weightEx42 = -3 ∧ cycloExp weightEx53 = -5 ∧
      weightEx42.k₁ ≠ weightEx42.k₂ ∧ weightEx53.k₁ ≠ weightEx53.k₂ :=
  ⟨rfl, rfl, by decide, by decide⟩

/-- Twisted exterior-square Euler factor pole at `s = 1`: `1 - μ(g)⁻¹ • (Λ² A)ᵀ` is singular. -/
theorem twisted_plucker_pole_at_one {G K : Type*} [Group G] [Field K]
    (eps : G →* Kˣ) (w : SpinorWeight) (g : G) {A : Matrix (Fin 4) (Fin 4) K}
    (hA : IsSympSimil A (spinorMult eps w g : K)) :
    (((spinorMult eps w g)⁻¹ : Kˣ) : K) •
        (pluckerMap A).transpose.mulVec (sympPluckerVec K) = sympPluckerVec K ∧
      sympPluckerVec K ≠ 0 ∧
      (1 - (((spinorMult eps w g)⁻¹ : Kˣ) : K) • (pluckerMap A).transpose).det = 0 := by
  have heig := (isSympSimil_iff_plucker_eigenvec A (spinorMult eps w g : K)).mp hA
  have hfix :
      (((spinorMult eps w g)⁻¹ : Kˣ) : K) •
          (pluckerMap A).transpose.mulVec (sympPluckerVec K) = sympPluckerVec K := by
    rw [heig, smul_smul, Units.inv_mul, one_smul]
  have hne : sympPluckerVec K ≠ 0 := by
    intro h0
    have h1 : sympPluckerVec K 1 = 0 := congrFun h0 1
    simp [sympPluckerVec] at h1
  refine ⟨hfix, hne, ?_⟩
  by_contra hdet_ne
  let Q : Matrix (Fin 6) (Fin 6) K :=
    1 - (((spinorMult eps w g)⁻¹ : Kˣ) : K) • (pluckerMap A).transpose
  have hu : IsUnit Q.det := IsUnit.mk0 Q.det hdet_ne
  have hker : Q.mulVec (sympPluckerVec K) = 0 := by
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hfix, sub_self]
  have hv0 : sympPluckerVec K = 0 := by
    calc
      sympPluckerVec K = (Q⁻¹ * Q).mulVec (sympPluckerVec K) := by
        rw [Matrix.nonsing_inv_mul Q hu, Matrix.one_mulVec]
      _ = Q⁻¹.mulVec (Q.mulVec (sympPluckerVec K)) := by rw [← Matrix.mulVec_mulVec]
      _ = Q⁻¹.mulVec 0 := by rw [hker]
      _ = 0 := Matrix.mulVec_zero Q⁻¹
  exact hne hv0

/-! ### 4. Symplectic Group Representations, Odd Complex Conjugation, and Schur Dichotomy -/

/-- Four-dimensional matrix representation paired with its similitude character on a group `G`. -/
structure SympRep4 (G R : Type*) where
  /-- Underlying `4 × 4` matrix map on `G`. -/
  rep : G → Matrix (Fin 4) (Fin 4) R
  /-- Similitude multiplier map on `G`. -/
  mult : G → R

/-- Extensionality for `SympRep4`. -/
@[scoped ext]
theorem SympRep4.ext {G R : Type*} {S₁ S₂ : SympRep4 G R}
    (hr : S₁.rep = S₂.rep) (hm : S₁.mult = S₂.mult) : S₁ = S₂ := by
  cases S₁
  cases S₂
  simp only [mk.injEq]
  exact ⟨hr, hm⟩

/-- Group homomorphism and `GSp_4` similitude axioms for `SympRep4 G R`. -/
def IsSympRep4 {G R : Type*} [Group G] [CommRing R] (S : SympRep4 G R) : Prop :=
  S.rep 1 = 1 ∧ (∀ g h : G, S.rep (g * h) = S.rep g * S.rep h) ∧
    ∀ g : G, IsSympSimil (S.rep g) (S.mult g)

/-- Closed ground `SympRep4` producer on `(ZMod 5)ˣ` over `ZMod 5`. -/
def sympRepEx5 : SympRep4 (ZMod 5)ˣ (ZMod 5) :=
  ⟨fun u => diagSiegel4 (u : ZMod 5) ((u : ZMod 5) ^ 2) 1 ((u⁻¹ : (ZMod 5)ˣ) : ZMod 5),
    fun u => (u : ZMod 5)⟩

/-- Closed ground `SympRep4` producer on `(ZMod 7)ˣ` over `ZMod 7`. -/
def sympRepEx7 : SympRep4 (ZMod 7)ˣ (ZMod 7) :=
  ⟨fun u => diagSiegel4 (u : ZMod 7) ((u : ZMod 7) ^ 2) 1 ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7),
    fun u => (u : ZMod 7)⟩

private theorem diag_torus_rep_valid {R : Type*} [CommRing R] :
    IsSympRep4 (⟨fun u : Rˣ => diagSiegel4 (u : R) ((u : R) ^ 2) 1 ((u⁻¹ : Rˣ) : R),
      fun u => (u : R)⟩ : SympRep4 Rˣ R) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold diagSiegel4
    rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (vec4_eq ⟨by simp, by simp, by simp, by simp⟩)
  · intro g h
    unfold diagSiegel4
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (vec4_eq ⟨Units.val_mul g h, ?_, (mul_one 1).symm, ?_⟩)
    · change ((g * h : Rˣ) : R) ^ 2 = (g : R) ^ 2 * (h : R) ^ 2
      rw [Units.val_mul]
      ring
    · change (((g * h)⁻¹ : Rˣ) : R) = ((g⁻¹ : Rˣ) : R) * ((h⁻¹ : Rˣ) : R)
      rw [_root_.mul_inv_rev, Units.val_mul, mul_comm]
  · intro u
    refine (isSympSimil_diag_and_shear (mul_one (u : R)) ?_ 0 0 0).1
    calc
      (u : R) ^ 2 * ((u⁻¹ : Rˣ) : R) = (u : R) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by ring
      _ = (u : R) := by rw [Units.mul_inv, mul_one]

/-- Ground verification of `IsSympRep4` and non-constant multiplier for `sympRepEx5`. -/
theorem sympRepEx5_valid :
    sympRepEx5.mult 1 = 1 ∧ IsSympRep4 sympRepEx5 ∧
      (∃ u : (ZMod 5)ˣ, sympRepEx5.mult u ≠ 1 ∧ sympRepEx5.rep u 1 1 = 4) :=
  ⟨rfl, diag_torus_rep_valid, ⟨Units.mkOfMulEqOne 2 3 (by decide), by decide, by decide⟩⟩

/-- Ground verification of `IsSympRep4` and non-constant multiplier for `sympRepEx7`. -/
theorem sympRepEx7_valid :
    sympRepEx7.mult 1 = 1 ∧ IsSympRep4 sympRepEx7 ∧
      (∃ u : (ZMod 7)ˣ, sympRepEx7.mult u ≠ 1 ∧ sympRepEx7.rep u 1 1 = 2) :=
  ⟨rfl, diag_torus_rep_valid, ⟨Units.mkOfMulEqOne 3 5 (by decide), by decide, by decide⟩⟩

/-- Odd cyclotomic parity on complex conjugation over `[Field K] [CharZero K]`. -/
theorem spinorMult_complexConj_neg_one {G K : Type*} [Group G] [Field K] [CharZero K]
    (eps : G →* Kˣ) (w : SpinorWeight) {c : G}
    (hc : eps c = -1) (heven : Even (w.k₁ + w.k₂)) :
    Odd (cycloExp w) ∧ (spinorMult eps w c : K) = -1 ∧
      (spinorMult eps w c : K) ≠ 1 := by
  rcases heven with ⟨m, hm⟩
  have hodd : Odd (cycloExp w) := by
    refine ⟨1 - (m : ℤ), ?_⟩
    unfold cycloExp
    omega
  have hval : (spinorMult eps w c : K) = -1 := by
    obtain ⟨r, hr⟩ := hodd
    unfold spinorMult
    rw [hc, hr]
    have hz : ((-1 : Kˣ) ^ (2 * r + 1) : Kˣ) = -1 := by
      rw [zpow_add, zpow_one, zpow_mul]
      have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by
        ext
        simp
      rw [hsq, one_zpow, one_mul]
    rw [hz]
    simp
  have hne : (-1 : K) ≠ 1 := by norm_num
  exact ⟨hodd, hval, hval ▸ hne⟩

/-- `+1`-eigenspace projector `2⁻¹ • (1 + M)` over `[Field K] [CharZero K]`. -/
def projPlus {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  (((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ) : K) • (1 + M)

/-- `-1`-eigenspace projector `2⁻¹ • (1 - M)` over `[Field K] [CharZero K]`. -/
def projMinus {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  (((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ) : K) • (1 - M)

private theorem odd_invol_skew_conj {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hM2 : M * M = 1) (hsim : IsSympSimil M (-1)) :
    M.transpose * sympForm4 R = -(sympForm4 R * M) ∧
      (-sympForm4 R) * M.transpose * sympForm4 R = -M := by
  have step1 : M.transpose * sympForm4 R = -(sympForm4 R * M) := by
    calc
      M.transpose * sympForm4 R
        = (M.transpose * sympForm4 R * M) * M := by rw [Matrix.mul_assoc, hM2, Matrix.mul_one]
      _ = ((-1 : R) • sympForm4 R) * M := by rw [hsim]
      _ = -(sympForm4 R * M) := by simp
  refine ⟨step1, ?_⟩
  calc
    (-sympForm4 R) * M.transpose * sympForm4 R
      = (-sympForm4 R) * (-(sympForm4 R * M)) := by rw [Matrix.mul_assoc, step1]
    _ = (sympForm4 R * sympForm4 R) * M := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = -M := by rw [sq_sympForm4, Matrix.neg_mul, Matrix.one_mul]

/-- Over `[Field K] [CharZero K]`, any odd symplectic involution (`M * M = 1` and
`IsSympSimil M (-1)`) satisfies `M.trace = 0`, `M.det = 1`, and `(pluckerMap M).trace = -2`. -/
theorem odd_invol_trace_det {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin 4) (Fin 4) K} (hM2 : M * M = 1) (hsim : IsSympSimil M (-1)) :
    M.trace = 0 ∧ M.det = 1 ∧ (pluckerMap M).trace = -2 := by
  have hdet : M.det = 1 := by
    rw [(det_eq_sq_of_isSympSimil hsim).1]
    ring
  have hconj := (odd_invol_skew_conj hM2 hsim).2
  have htr_eq : M.trace = -M.trace := by
    calc
      M.trace = M.transpose.trace := (Matrix.trace_transpose M).symm
      _ = ((M.transpose * sympForm4 K) * (-sympForm4 K)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_neg, sq_sympForm4, neg_neg, Matrix.mul_one]
      _ = ((-sympForm4 K) * (M.transpose * sympForm4 K)).trace := Matrix.trace_mul_comm _ _
      _ = ((-sympForm4 K) * M.transpose * sympForm4 K).trace := by rw [Matrix.mul_assoc]
      _ = -M.trace := by rw [hconj, Matrix.trace_neg]
  have htr0 : M.trace = 0 :=
    (mul_eq_zero.mp (show (2 : K) * M.trace = 0 by linear_combination htr_eq)).resolve_left
      two_ne_zero
  have hpl : (pluckerMap M).trace = -2 := by
    rw [trace_pluckerMap_div_two, htr0, hM2]
    have htr1 : (1 : Matrix (Fin 4) (Fin 4) K).trace = 4 := by simp [Matrix.trace]
    rw [htr1]
    norm_num
  exact ⟨htr0, hdet, hpl⟩

/-- Orthogonal idempotent decomposition of `projPlus M` and `projMinus M` for `M * M = 1`. -/
theorem odd_invol_projectors {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin 4) (Fin 4) K} (hM2 : M * M = 1) :
    projPlus M + projMinus M = 1 ∧ projPlus M * projPlus M = projPlus M ∧
      projMinus M * projMinus M = projMinus M ∧ projPlus M * projMinus M = 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hc : (2 : K)⁻¹ * (2 : K)⁻¹ * 2 = (2 : K)⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hp : projPlus M = (2 : K)⁻¹ • (1 + M) := by simp [projPlus]
  have hm : projMinus M = (2 : K)⁻¹ • (1 - M) := by simp [projMinus]
  rw [hp, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [h2]
    ring
  · have hsq : (1 + M) * (1 + M) = (2 : K) • (1 + M) := by
      rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hM2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, hc]
  · have hsq : (1 - M) * (1 - M) = (2 : K) • (1 - M) := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hM2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, hc]
  · have h0 : (1 + M) * (1 - M) = 0 := by
      rw [mul_sub, add_mul, add_mul, one_mul, mul_one, hM2]
      ext i j
      simp [add_comm]
    rw [Matrix.smul_mul, Matrix.mul_smul, h0, smul_zero, smul_zero]

/-- Balanced `(2, 2)` signature and total `sympForm4`-isotropy of both `±1` eigenspace projectors
for an odd symplectic involution (`M * M = 1`, `IsSympSimil M (-1)`). -/
theorem odd_invol_signature_and_isotropic {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin 4) (Fin 4) K} (hM2 : M * M = 1) (hsim : IsSympSimil M (-1)) :
    (projPlus M).trace = 2 ∧ (projMinus M).trace = 2 ∧
      (projPlus M).transpose * sympForm4 K * projPlus M = 0 ∧
      (projMinus M).transpose * sympForm4 K * projMinus M = 0 := by
  obtain ⟨htr0, _, _⟩ := odd_invol_trace_det hM2 hsim
  have htr1 : (1 : Matrix (Fin 4) (Fin 4) K).trace = 4 := by simp [Matrix.trace]
  have hM_skew := (odd_invol_skew_conj hM2 hsim).1
  have hp : projPlus M = (2 : K)⁻¹ • (1 + M) := by simp [projPlus]
  have hm : projMinus M = (2 : K)⁻¹ • (1 - M) := by simp [projMinus]
  rw [hp, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_add, htr1, htr0, add_zero, smul_eq_mul]
    norm_num
  · rw [Matrix.trace_smul, Matrix.trace_sub, htr1, htr0, sub_zero, smul_eq_mul]
    norm_num
  · have hquad : (1 + M).transpose * sympForm4 K * (1 + M) = 0 := by
      rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, mul_add, mul_one,
        add_mul, hsim, hM_skew]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hquad,
      smul_zero, smul_zero]
  · have hquad : (1 - M).transpose * sympForm4 K * (1 - M) = 0 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul, mul_sub, mul_one,
        sub_mul, hsim, hM_skew]
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hquad,
      smul_zero, smul_zero]

private theorem poly_eq_zero_of_forall_eval {K : Type*} [Field K] [CharZero K]
    {R : Polynomial K} (h : ∀ x : K, R.eval x = 0) : R = 0 := by
  by_contra hR
  let S : Finset K := (Finset.range (R.natDegree + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hle_val : S.val ≤ R.roots :=
    (Multiset.le_iff_subset S.nodup).mpr fun x hx => by
      rcases Finset.mem_map.mp (Finset.mem_def.mpr hx) with ⟨n, _, rfl⟩
      exact (Polynomial.mem_roots hR).mpr (h n)
  have hcardS : S.card = R.natDegree + 1 := by simp [S]
  have hle : S.card ≤ R.natDegree :=
    (Multiset.card_le_card hle_val).trans (Polynomial.card_roots' R)
  omega

/-- **Odd Complex Conjugation Characteristic Polynomial Theorem**: over `[Field K] [CharZero K]`,
every involution `M` (`M * M = 1`) satisfying `IsSympSimil M (-1)` has exact characteristic
polynomial `(X ^ 2 - 1) ^ 2`. -/
theorem odd_invol_charpoly {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin 4) (Fin 4) K} (hM2 : M * M = 1) (hsim : IsSympSimil M (-1)) :
    M.charpoly = (X ^ 2 - 1) ^ 2 := by
  obtain ⟨_, hdet1, _⟩ := odd_invol_trace_det hM2 hsim
  have hprod (x : K) : M.charpoly.eval x * M.charpoly.eval (-x) = (x ^ 2 - 1) ^ 4 := by
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, ← Matrix.det_mul]
    have hm : (Matrix.scalar (Fin 4) x - M) * (Matrix.scalar (Fin 4) (-x) - M) =
        (1 - x ^ 2) • (1 : Matrix (Fin 4) (Fin 4) K) := by
      rw [scalar_fin4_smul x, scalar_fin4_smul (-x), mul_sub, sub_mul, sub_mul, hM2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
      ring
    rw [hm, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    ring
  have hconj := (odd_invol_skew_conj hM2 hsim).2
  have heven (x : K) : M.charpoly.eval (-x) = M.charpoly.eval x := by
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hneg : Matrix.scalar (Fin 4) (-x) - M =
        (-1 : K) • ((-sympForm4 K) * (Matrix.scalar (Fin 4) x - M.transpose) * sympForm4 K) := by
      rw [mul_sub, sub_mul, hconj]
      have hsc : (-sympForm4 K) * Matrix.scalar (Fin 4) x * sympForm4 K =
          Matrix.scalar (Fin 4) x := by
        rw [scalar_fin4_smul x, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.neg_mul,
          sq_sympForm4, neg_neg]
      rw [hsc, scalar_fin4_smul (-x), scalar_fin4_smul x]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    rw [hneg, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_neg,
      Fintype.card_fin, det_sympForm4, det_scalar_sub_transpose]
    ring
  let P : Polynomial K := M.charpoly
  let Q : Polynomial K := (X ^ 2 - 1) ^ 2
  have hzero : (P - Q) * (P + Q) = 0 := by
    apply poly_eq_zero_of_forall_eval
    intro x
    simp only [P, Q, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one]
    have hsq : (M.charpoly.eval x) ^ 2 = ((x ^ 2 - 1) ^ 2) ^ 2 := by
      calc
        (M.charpoly.eval x) ^ 2 = M.charpoly.eval x * M.charpoly.eval (-x) := by
          rw [heven x, sq]
        _ = (x ^ 2 - 1) ^ 4 := hprod x
        _ = ((x ^ 2 - 1) ^ 2) ^ 2 := by ring
    linear_combination hsq
  rcases mul_eq_zero.mp hzero with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have he0 := congrArg (fun p : Polynomial K => p.eval 0) hadd
    simp only [P, Q, eval_add, eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
      Matrix.det_neg, Fintype.card_fin, hdet1, eval_pow, eval_sub, eval_X, eval_one] at he0
    norm_num at he0

/-- Schur scalar-centralizer condition for a matrix family `ρ : G → Matrix (Fin 4) (Fin 4) R`. -/
def HasScalarCent {G R : Type*} [CommRing R] (ρ : G → Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∀ X : Matrix (Fin 4) (Fin 4) R, (∀ g : G, ρ g * X = X * ρ g) → ∃ c : R, X = c • 1

/-- Ground producer for `HasScalarCent`: the canonical unit inclusion on `(Matrix (Fin 4) (Fin 4)
R)ˣ` has strictly scalar centralizer over every commutative ring `R`. -/
theorem hasScalarCent_units (R : Type*) [CommRing R] :
    HasScalarCent (fun u : (Matrix (Fin 4) (Fin 4) R)ˣ => u.val) := by
  intro X hX
  have sq0 {i j : Fin 4} (hij : i ≠ j) :
      Matrix.single i j (1 : R) * Matrix.single i j 1 = 0 := by
    simp [Matrix.single_mul_single_of_ne, hij.symm]
  let transv : ∀ (i j : Fin 4), i ≠ j → (Matrix (Fin 4) (Fin 4) R)ˣ := fun i j hij =>
    { val := 1 + Matrix.single i j 1
      inv := 1 - Matrix.single i j 1
      val_inv := by simp [mul_sub, add_mul, sq0 hij]
      inv_val := by simp [mul_add, sub_mul, sq0 hij] }
  have comm_single (i j : Fin 4) (hij : i ≠ j) :
      Matrix.single i j (1 : R) * X = X * Matrix.single i j 1 := by
    have hu := hX (transv i j hij)
    dsimp [transv] at hu
    rw [add_mul, one_mul, mul_add, mul_one] at hu
    exact add_left_cancel hu
  have hoff (i j : Fin 4) (hij : i ≠ j) : X j i = 0 := by
    have h := congrFun (congrFun (comm_single i j hij) i) i
    have hl : (Matrix.single i j (1 : R) * X) i i = X j i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [Matrix.single]
      · exact fun k _ hkj => by simp [Matrix.single, hkj.symm]
      · exact fun hj => absurd (Finset.mem_univ j) hj
    have hr : (X * Matrix.single i j (1 : R)) i i = 0 :=
      (Matrix.mul_apply).trans
        (Finset.sum_eq_zero fun k _ => by simp [Matrix.single, hij.symm])
    exact hl ▸ hr ▸ h
  have hdiag (j : Fin 4) (hj : (0 : Fin 4) ≠ j) : X j j = X 0 0 := by
    have h := congrFun (congrFun (comm_single 0 j hj) 0) j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.single] at h
    fin_cases j
    · exact absurd rfl hj
    · simpa using h
    · simpa using h
    · simpa using h
  refine ⟨X 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = 0
    · subst h0
      simp
    · rw [hdiag i (Ne.symm h0)]
      simp
  · rw [hoff j i (Ne.symm hij)]
    simp [hij]

/-- **Schur Bilinear Pairing Sign Dichotomy**: over `[Field K] [CharZero K]`, if `HasScalarCent ρ`
with `IsUnit (ρ g).det` for all `g`, then any nondegenerate (`IsUnit B.det`) equivariant similitude
pairing `(ρ g)ᵀ * B * ρ g = μ g • B` satisfies exclusively `Bᵀ = B` or `Bᵀ = -B`. -/
theorem schur_pairing_dichotomy {G K : Type*} [Field K] [CharZero K]
    {ρ : G → Matrix (Fin 4) (Fin 4) K} {μ : G → K} {B : Matrix (Fin 4) (Fin 4) K}
    (hcent : HasScalarCent ρ) (hB : IsUnit B.det)
    (hρdet : ∀ g : G, IsUnit (ρ g).det)
    (heq : ∀ g : G, (ρ g).transpose * B * ρ g = μ g • B) :
    (B.transpose = B ∨ B.transpose = -B) ∧ ¬ (B.transpose = B ∧ B.transpose = -B) := by
  have heqT (g : G) : (ρ g).transpose * B.transpose * ρ g = μ g • B.transpose := by
    have ht := congrArg Matrix.transpose (heq g)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul] at ht
    simpa only [Matrix.mul_assoc] using ht
  let X : Matrix (Fin 4) (Fin 4) K := B⁻¹ * B.transpose
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hcomm (g : G) : ρ g * X = X * ρ g := by
    have hprod_unit : IsUnit ((ρ g).transpose * B).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact (hρdet g).mul hB
    have hmul : ((ρ g).transpose * B) * (ρ g * X) = ((ρ g).transpose * B) * (X * ρ g) := by
      calc
        ((ρ g).transpose * B) * (ρ g * X)
          = ((ρ g).transpose * B * ρ g) * (B⁻¹ * B.transpose) := by simp only [X, Matrix.mul_assoc]
        _ = μ g • B.transpose := by rw [heq g, Matrix.smul_mul, ← Matrix.mul_assoc, hBBinv, one_mul]
        _ = (ρ g).transpose * ((B * B⁻¹) * B.transpose) * ρ g := by
            rw [hBBinv, Matrix.one_mul, heqT g]
        _ = ((ρ g).transpose * B) * (X * ρ g) := by simp only [X, Matrix.mul_assoc]
    rw [← Matrix.one_mul (ρ g * X), ← Matrix.nonsing_inv_mul _ hprod_unit, Matrix.mul_assoc,
      hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hprod_unit, Matrix.one_mul]
  obtain ⟨c, hc⟩ := hcent X hcomm
  have hBT : B.transpose = c • B := by
    rw [← Matrix.one_mul B.transpose, ← hBBinv, Matrix.mul_assoc, show B⁻¹ * B.transpose = X from
      rfl, hc, Matrix.mul_smul, Matrix.mul_one]
  have hB_sq : B = (c ^ 2) • B := by
    calc
      B = (c • B).transpose := by rw [← hBT, Matrix.transpose_transpose]
      _ = (c ^ 2) • B := by rw [Matrix.transpose_smul, hBT, smul_smul, sq]
  have hB_ne : B ≠ 0 := fun h0 => not_isUnit_zero (by rwa [h0, Matrix.det_zero] at hB)
  have hc2 : c ^ 2 = 1 := by
    by_contra hne
    have hdiff : ((1 - c ^ 2) : K) • B = 0 := by rw [sub_smul, one_smul, ← hB_sq, sub_self]
    exact hB_ne ((smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
  have hcases : B.transpose = B ∨ B.transpose = -B := by
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · exact Or.inl (by simpa using hBT)
    · exact Or.inr (by simpa using hBT)
  refine ⟨hcases, fun ⟨hsym, halt⟩ => hB_ne ?_⟩
  have h2B : (2 : K) • B = 0 := by
    ext i j
    have hij : B i j = -B i j := congrFun (congrFun (hsym.symm.trans halt) i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination hij
  exact (smul_eq_zero.mp h2B).resolve_left two_ne_zero

/-! ### 5. Sharpness Counterexamples -/

/-- Closed sharpness matrix `diag(4, 1, 1, 1)` over `ℚ` with determinant `2 ^ 2 = 4`. -/
def nonSympDetEx : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.diagonal ![4, 1, 1, 1]

/-- Ground evaluation of `nonSympDetEx.det = 2 ^ 2` and entry `(0, 2)` of its congruence. -/
theorem nonSympDetEx_det :
    nonSympDetEx.det = (2 : ℚ) ^ 2 ∧
      (nonSympDetEx.transpose * sympForm4 ℚ * nonSympDetEx) 0 2 = 4 := by
  refine ⟨?_, ?_⟩
  · rw [nonSympDetEx, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [v4_0, v4_1, v4_2, v4_3]
    norm_num
  · rw [cong_sympForm4_apply]
    simp only [nonSympDetEx, Matrix.diagonal_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false, v4_0, v4_2]
    norm_num

/-- Sharpness counterexample 1: despite `nonSympDetEx.det = 2 ^ 2`, `nonSympDetEx` fails both
`IsSympSimil _ 2` and Plucker eigenvector preservation. -/
theorem nonSympDetEx_sharp :
    ¬ IsSympSimil nonSympDetEx 2 ∧
      (pluckerMap nonSympDetEx).transpose.mulVec (sympPluckerVec ℚ) ≠
        (2 : ℚ) • sympPluckerVec ℚ := by
  have hnot : ¬ IsSympSimil nonSympDetEx 2 := by
    intro h
    have h02 := congrFun (congrFun h 0) 2
    have rhs : ((2 : ℚ) • sympForm4 ℚ) 0 2 = 2 := by simp [sympForm4, v4_2]
    rw [nonSympDetEx_det.2, rhs] at h02
    norm_num at h02
  exact ⟨hnot, fun hp => hnot ((isSympSimil_iff_plucker_eigenvec _ _).mpr hp)⟩

/-- Closed scalar even involution `-I₄` over `ℚ`. -/
def evenInvolEx : Matrix (Fin 4) (Fin 4) ℚ :=
  -(1 : Matrix (Fin 4) (Fin 4) ℚ)

/-- Closed traceless even symplectic involution `diag(1, -1, 1, -1)` over `ℚ` (`μ = +1`). -/
def splitEvenInvolEx : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.diagonal ![1, -1, 1, -1]

/-- Ground verification that `evenInvolEx` and `splitEvenInvolEx` are even `+1`-similitude
involutions with `splitEvenInvolEx.trace = 0`. -/
theorem evenInvol_props :
    evenInvolEx * evenInvolEx = 1 ∧ IsSympSimil evenInvolEx 1 ∧
      splitEvenInvolEx.trace = 0 ∧ IsSympSimil splitEvenInvolEx 1 := by
  refine ⟨by simp [evenInvolEx], ?_, ?_, ?_⟩
  · unfold IsSympSimil evenInvolEx
    simp
  · simp only [splitEvenInvolEx, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Fin.sum_univ_four, v4_0, v4_1, v4_2, v4_3]
    norm_num
  · exact (isSympSimil_diag_and_shear (a := (1 : ℚ)) (b := -1) (c := 1) (d := -1) (μ := 1)
      (by norm_num) (by norm_num) 0 0 0).1

/-- Sharpness counterexample 2: `evenInvolEx` has `trace = -4 ≠ 0` and neither `evenInvolEx` nor
`splitEvenInvolEx` can realize an odd complex conjugation (`¬ IsSympSimil _ (-1)`). -/
theorem evenInvol_sharp :
    evenInvolEx.trace = -4 ∧
      ¬ IsSympSimil evenInvolEx (-1) ∧
      ¬ IsSympSimil splitEvenInvolEx (-1) := by
  refine ⟨by simp [evenInvolEx, Matrix.trace], ?_, ?_⟩
  · intro hneg
    have heq : (1 : ℚ) = -1 := simil_unique evenInvol_props.2.1 hneg
    norm_num at heq
  · intro hneg
    have heq : (1 : ℚ) = -1 := simil_unique evenInvol_props.2.2.2 hneg
    norm_num at heq

end SympForm

end NumberTheory.GaloisDeformation.SymplecticPairg4
