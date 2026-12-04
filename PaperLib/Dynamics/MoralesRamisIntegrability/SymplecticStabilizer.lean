module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Dynamics.MoralesRamisIntegrability.AlgebraicDerivations
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nullstellensatz

/-!
# Symplectic Rational Stabilizer and Virtual Abelianity

Algebraic-group proof that the symplectic stabilizer of $n$ Poisson-commuting rational
functions on $\mathbb{C}^{2n}$ whose differentials are linearly independent at some point
is virtually abelian (contains an abelian subgroup of finite index).

## Main declarations

- `Dynamics.symplecticJ`, `Dynamics.IsSymplecticMatrix`, `Dynamics.polyPoissonBracket`,
  `Dynamics.polyRationalBracket`, `Dynamics.polyRationalGrad`,
  `Dynamics.symplecticRationalStabilizer`: symplectic form, rational Poisson brackets and
  gradients, and the symplectic stabilizer subgroup in $\mathrm{GL}_{2n}(\mathbb{C})$.
- `Dynamics.virtuallyAbelian_symplecticRationalStabilizer`,
  `Dynamics.virtuallyAbelian_of_le_symplecticRationalStabilizer`: virtual abelianity of the
  symplectic stabilizer and of every subgroup contained in it.
-/

@[expose] public section

namespace Dynamics

open Matrix

section SymplecticMatricesAndStabilizer

/-- The canonical $2n \times 2n$ symplectic matrix $J$ indexed by `Fin n ⊕ Fin n`, where
`Sum.inl j` indexes momentum $p_j$ and `Sum.inr j` indexes position $q_j$, so that
$(\nabla F)^T J (\nabla G) = \sum_j (\partial_{q_j} F \partial_{p_j} G -
\partial_{p_j} F \partial_{q_j} G) = \{F, G\}$. -/
def symplecticJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl a, Sum.inr b => if a = b then -1 else 0
    | Sum.inr a, Sum.inl b => if a = b then 1 else 0
    | _, _ => 0

@[simp]
lemma symplecticJ_inl_inl (n : ℕ) (a b : Fin n) :
    symplecticJ n (Sum.inl a) (Sum.inl b) = 0 := rfl

@[simp]
lemma symplecticJ_inr_inr (n : ℕ) (a b : Fin n) :
    symplecticJ n (Sum.inr a) (Sum.inr b) = 0 := rfl

@[simp]
lemma symplecticJ_inl_inr (n : ℕ) (a b : Fin n) :
    symplecticJ n (Sum.inl a) (Sum.inr b) = if a = b then -1 else 0 := rfl

@[simp]
lemma symplecticJ_inr_inl (n : ℕ) (a b : Fin n) :
    symplecticJ n (Sum.inr a) (Sum.inl b) = if a = b then 1 else 0 := rfl

/-- Skew-symmetry of the symplectic matrix: $J^T = -J$. -/
@[simp]
lemma symplecticJ_transpose (n : ℕ) : (symplecticJ n)ᵀ = -symplecticJ n := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply, symplecticJ_inl_inl, symplecticJ_inr_inr,
      symplecticJ_inl_inr, symplecticJ_inr_inl, neg_zero] <;>
    (split_ifs <;> simp_all)

/-- Square of the symplectic matrix: $J^2 = -I$. -/
@[simp]
lemma symplecticJ_mul_self (n : ℕ) : symplecticJ n * symplecticJ n = -1 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, symplecticJ_inl_inl, symplecticJ_inr_inr,
      symplecticJ_inl_inr, symplecticJ_inr_inl, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.neg_apply, Matrix.one_apply] <;>
    (split_ifs <;> simp_all)

lemma neg_symplecticJ_mul_self (n : ℕ) : -symplecticJ n * symplecticJ n = 1 := by
  rw [neg_mul, symplecticJ_mul_self, neg_neg]

lemma symplecticJ_mul_neg_self (n : ℕ) : symplecticJ n * (-symplecticJ n) = 1 := by
  rw [mul_neg, symplecticJ_mul_self, neg_neg]

/-- Predicate asserting that a $2n \times 2n$ complex matrix preserves the canonical
symplectic form: $A^T J A = J$. -/
def IsSymplecticMatrix {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  Aᵀ * symplecticJ n * A = symplecticJ n

@[simp]
lemma isSymplecticMatrix_iff {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    IsSymplecticMatrix A ↔ Aᵀ * symplecticJ n * A = symplecticJ n := Iff.rfl

lemma isSymplecticMatrix_one (n : ℕ) :
    IsSymplecticMatrix (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
  simp [IsSymplecticMatrix]

lemma IsSymplecticMatrix.mul {n : ℕ} {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : IsSymplecticMatrix A) (hB : IsSymplecticMatrix B) :
    IsSymplecticMatrix (A * B) := by
  unfold IsSymplecticMatrix at hA hB ⊢
  calc
    (A * B)ᵀ * symplecticJ n * (A * B)
        = Bᵀ * (Aᵀ * symplecticJ n * A) * B := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Bᵀ * symplecticJ n * B := by rw [hA]
    _ = symplecticJ n := hB

lemma IsSymplecticMatrix.left_inv {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : IsSymplecticMatrix A) :
    (-symplecticJ n * Aᵀ * symplecticJ n) * A = 1 := by
  calc
    (-symplecticJ n * Aᵀ * symplecticJ n) * A
        = -symplecticJ n * (Aᵀ * symplecticJ n * A) := by simp [Matrix.mul_assoc]
    _ = -symplecticJ n * symplecticJ n := by rw [hA]
    _ = 1 := neg_symplecticJ_mul_self n

lemma IsSymplecticMatrix.right_inv {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : IsSymplecticMatrix A) :
    A * (-symplecticJ n * Aᵀ * symplecticJ n) = 1 :=
  mul_eq_one_comm.mp hA.left_inv

/-- Any symplectic matrix automatically defines an element of $\mathrm{GL}_{2n}(\mathbb{C})$. -/
def IsSymplecticMatrix.toGL {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : IsSymplecticMatrix A) : GL (Fin n ⊕ Fin n) ℂ :=
  ⟨A, -symplecticJ n * Aᵀ * symplecticJ n, hA.right_inv, hA.left_inv⟩

@[simp]
lemma IsSymplecticMatrix.toGL_val {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : IsSymplecticMatrix A) : hA.toGL.val = A := rfl

lemma IsSymplecticMatrix.inv_eq {n : ℕ} {A : GL (Fin n ⊕ Fin n) ℂ}
    (hA : IsSymplecticMatrix A.val) :
    (A⁻¹).val = -symplecticJ n * A.valᵀ * symplecticJ n := by
  have h1 : (A⁻¹).val * A.val = 1 := by simp
  calc
    (A⁻¹).val = (A⁻¹).val * (A.val * (-symplecticJ n * A.valᵀ * symplecticJ n)) := by
      rw [hA.right_inv, mul_one]
    _ = ((A⁻¹).val * A.val) * (-symplecticJ n * A.valᵀ * symplecticJ n) := by
      rw [← Matrix.mul_assoc]
    _ = -symplecticJ n * A.valᵀ * symplecticJ n := by rw [h1, one_mul]

lemma IsSymplecticMatrix.symp_inv {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : IsSymplecticMatrix A) :
    IsSymplecticMatrix (-symplecticJ n * Aᵀ * symplecticJ n) := by
  set B := -symplecticJ n * Aᵀ * symplecticJ n
  have hAB : A * B = 1 := hA.right_inv
  have hBA : Bᵀ * Aᵀ = (A * B)ᵀ := (Matrix.transpose_mul A B).symm
  unfold IsSymplecticMatrix
  calc
    Bᵀ * symplecticJ n * B = Bᵀ * (Aᵀ * symplecticJ n * A) * B := by rw [hA]
    _ = (Bᵀ * Aᵀ) * symplecticJ n * (A * B) := by simp only [Matrix.mul_assoc]
    _ = (A * B)ᵀ * symplecticJ n * (A * B) := by rw [hBA]
    _ = symplecticJ n := by rw [hAB, Matrix.transpose_one, one_mul, mul_one]

/-- The polynomial canonical Poisson bracket $\{p, q\}$ on $\mathbb{C}[p_0,\dots,p_{n-1},
q_0,\dots,q_{n-1}]$. -/
noncomputable def polyPoissonBracket {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ j : Fin n,
    (MvPolynomial.pderiv (Sum.inr j) p * MvPolynomial.pderiv (Sum.inl j) q -
      MvPolynomial.pderiv (Sum.inl j) p * MvPolynomial.pderiv (Sum.inr j) q)

@[simp]
lemma polyPoissonBracket_def {n : ℕ} (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyPoissonBracket p q =
      ∑ j : Fin n,
        (MvPolynomial.pderiv (Sum.inr j) p * MvPolynomial.pderiv (Sum.inl j) q -
          MvPolynomial.pderiv (Sum.inl j) p * MvPolynomial.pderiv (Sum.inr j) q) := rfl

/-- The cleared-denominator polynomial numerator of the Poisson bracket $\{p_1/q_1, p_2/q_2\}$,
namely $q_1^2 q_2^2 \{p_1/q_1, p_2/q_2\}$. -/
noncomputable def polyRationalBracket {n : ℕ}
    (p₁ q₁ p₂ q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  polyPoissonBracket p₁ p₂ * (q₁ * q₂) - polyPoissonBracket p₁ q₂ * (q₁ * p₂) -
    polyPoissonBracket q₁ p₂ * (p₁ * q₂) + polyPoissonBracket q₁ q₂ * (p₁ * p₂)

@[simp]
lemma polyRationalBracket_def {n : ℕ} (p₁ q₁ p₂ q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyRationalBracket p₁ q₁ p₂ q₂ =
      polyPoissonBracket p₁ p₂ * (q₁ * q₂) - polyPoissonBracket p₁ q₂ * (q₁ * p₂) -
        polyPoissonBracket q₁ p₂ * (p₁ * q₂) + polyPoissonBracket q₁ q₂ * (p₁ * p₂) := rfl

/-- The cleared-denominator gradient $q(y) \nabla p(y) - p(y) \nabla q(y)$ of a rational
function $p/q$ at $y \in \mathbb{C}^{2n}$. -/
noncomputable def polyRationalGrad {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : Fin n ⊕ Fin n → ℂ) : Fin n ⊕ Fin n → ℂ :=
  fun k ↦ MvPolynomial.aeval y q * MvPolynomial.aeval y (MvPolynomial.pderiv k p) -
    MvPolynomial.aeval y p * MvPolynomial.aeval y (MvPolynomial.pderiv k q)

@[simp]
lemma polyRationalGrad_apply {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : Fin n ⊕ Fin n → ℂ) (k : Fin n ⊕ Fin n) :
    polyRationalGrad p q y k =
      MvPolynomial.aeval y q * MvPolynomial.aeval y (MvPolynomial.pderiv k p) -
        MvPolynomial.aeval y p * MvPolynomial.aeval y (MvPolynomial.pderiv k q) := rfl

private lemma dotProduct_symplecticJ_mulVec {n : ℕ} (u v : Fin n ⊕ Fin n → ℂ) :
    dotProduct u ((symplecticJ n).mulVec v) =
      ∑ j : Fin n, (u (Sum.inr j) * v (Sum.inl j) - u (Sum.inl j) * v (Sum.inr j)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, symplecticJ_inl_inl,
    symplecticJ_inr_inr, symplecticJ_inl_inr, symplecticJ_inr_inl, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_polyRationalGrad_symplecticJ {n : ℕ}
    (p₁ q₁ p₂ q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : Fin n ⊕ Fin n → ℂ) :
    dotProduct (polyRationalGrad p₁ q₁ y) ((symplecticJ n).mulVec (polyRationalGrad p₂ q₂ y)) =
      MvPolynomial.aeval y (polyRationalBracket p₁ q₁ p₂ q₂) := by
  rw [dotProduct_symplecticJ_mulVec]
  simp only [polyRationalBracket_def, polyPoissonBracket_def, polyRationalGrad_apply,
    map_add, map_sub, map_mul, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mvPoly_eq_zero_of_aeval_eq_zero {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℂ} (hp : ∀ y : σ → ℂ, MvPolynomial.aeval y p = 0) : p = 0 := by
  have hmem : p ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) := by
    intro y _
    exact hp y
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)
    (⊥ : Ideal (MvPolynomial σ ℂ))] at hmem
  exact Ideal.mem_bot.mp hmem

private noncomputable def linSubst {σ : Type*} [Fintype σ] (A : Matrix σ σ ℂ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval fun i ↦ ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j

private lemma aeval_linSubst {σ : Type*} [Fintype σ] (A : Matrix σ σ ℂ)
    (y : σ → ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.aeval y (linSubst A p) = MvPolynomial.aeval (A.mulVec y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [linSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [linSubst, Matrix.mulVec, dotProduct]

private lemma linSubst_eq_zero_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : GL σ ℂ) (p : MvPolynomial σ ℂ) :
    linSubst A.val p = 0 ↔ p = 0 := by
  constructor
  · intro h
    refine mvPoly_eq_zero_of_aeval_eq_zero fun y ↦ ?_
    have h0 := congrArg (MvPolynomial.aeval ((A⁻¹).val.mulVec y)) h
    rw [aeval_linSubst, map_zero, Matrix.mulVec_mulVec] at h0
    have h1 : A.val * (A⁻¹).val = 1 := by simp
    rwa [h1, Matrix.one_mulVec] at h0
  · rintro rfl; exact map_zero _

/-- The symplectic stabilizer subgroup in $\mathrm{GL}_{2n}(\mathbb{C})$ of a family of $n$
rational functions $P_i / Q_i$ ($Q_i \ne 0$): those symplectic matrices $A$ such that
$P_i(Ay) Q_i(y) = P_i(y) Q_i(Ay)$ for all $i$ and all $y \in \mathbb{C}^{2n}$. -/
def symplecticRationalStabilizer {n : ℕ}
    (P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) (hQ : ∀ i, Q i ≠ 0) :
    Subgroup (GL (Fin n ⊕ Fin n) ℂ) where
  carrier := {A | IsSymplecticMatrix A.val ∧
    ∀ i : Fin n, ∀ y : Fin n ⊕ Fin n → ℂ,
      MvPolynomial.aeval (A.val.mulVec y) (P i) * MvPolynomial.aeval y (Q i) =
        MvPolynomial.aeval y (P i) * MvPolynomial.aeval (A.val.mulVec y) (Q i)}
  one_mem' := ⟨isSymplecticMatrix_one n, fun _ _ ↦ by simp⟩
  mul_mem' := by
    rintro A B ⟨hAs, hAi⟩ ⟨hBs, hBi⟩
    refine ⟨hAs.mul hBs, fun i y ↦ ?_⟩
    have hprod : linSubst B.val (Q i) *
        (linSubst (A * B).val (P i) * Q i - P i * linSubst (A * B).val (Q i)) = 0 := by
      refine mvPoly_eq_zero_of_aeval_eq_zero fun z ↦ ?_
      simp only [map_mul, map_sub, aeval_linSubst]
      have h1 := hAi i (B.val.mulVec z)
      have h2 := hBi i z
      have hABz : (A * B).val.mulVec z = A.val.mulVec (B.val.mulVec z) := by
        change (A.val * B.val).mulVec z = _
        rw [← Matrix.mulVec_mulVec]
      rw [hABz]
      linear_combination
        MvPolynomial.aeval z (Q i) * h1 +
          MvPolynomial.aeval (A.val.mulVec (B.val.mulVec z)) (Q i) * h2
    have hQB_ne : linSubst B.val (Q i) ≠ 0 := by
      rw [ne_eq, linSubst_eq_zero_iff]
      exact hQ i
    have hzero : linSubst (A * B).val (P i) * Q i - P i * linSubst (A * B).val (Q i) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hQB_ne
    have hy := congrArg (MvPolynomial.aeval y) hzero
    simp only [map_sub, map_mul, aeval_linSubst, map_zero, sub_eq_zero] at hy
    exact hy
  inv_mem' := by
    rintro A ⟨hAs, hAi⟩
    have hinv_symp : IsSymplecticMatrix (A⁻¹).val := by
      rw [hAs.inv_eq]
      exact hAs.symp_inv
    refine ⟨hinv_symp, fun i y ↦ ?_⟩
    have h := hAi i ((A⁻¹).val.mulVec y)
    have hAA : A.val.mulVec ((A⁻¹).val.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec]
      have h1 : A.val * (A⁻¹).val = 1 := by simp
      rw [h1, Matrix.one_mulVec]
    rw [hAA] at h
    exact h.symm

@[simp]
lemma mem_symplecticRationalStabilizer {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} {hQ : ∀ i, Q i ≠ 0}
    {A : GL (Fin n ⊕ Fin n) ℂ} :
    A ∈ symplecticRationalStabilizer P Q hQ ↔
      IsSymplecticMatrix A.val ∧
        ∀ i : Fin n, ∀ y : Fin n ⊕ Fin n → ℂ,
          MvPolynomial.aeval (A.val.mulVec y) (P i) * MvPolynomial.aeval y (Q i) =
            MvPolynomial.aeval y (P i) * MvPolynomial.aeval (A.val.mulVec y) (Q i) := Iff.rfl

end SymplecticMatricesAndStabilizer

section IrreducibleComponent

private abbrev MatIdx (n : ℕ) := (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)

private def matToVec {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : MatIdx n → ℂ :=
  fun p ↦ A p.1 p.2

private def vecToMat {n : ℕ} (a : MatIdx n → ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.of fun i j ↦ a (i, j)

@[simp]
private lemma vecToMat_matToVec {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    vecToMat (matToVec A) = A := rfl

@[simp]
private lemma matToVec_vecToMat {n : ℕ} (a : MatIdx n → ℂ) :
    matToVec (vecToMat a) = a := rfl

private noncomputable def leftMulHom {n : ℕ}
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial (MatIdx n) ℂ →ₐ[ℂ] MvPolynomial (MatIdx n) ℂ :=
  MvPolynomial.aeval fun p ↦ ∑ k : Fin n ⊕ Fin n, MvPolynomial.C (g p.1 k) * MvPolynomial.X (k, p.2)

private noncomputable def rightMulHom {n : ℕ}
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial (MatIdx n) ℂ →ₐ[ℂ] MvPolynomial (MatIdx n) ℂ :=
  MvPolynomial.aeval fun p ↦ ∑ k : Fin n ⊕ Fin n, MvPolynomial.X (p.1, k) * MvPolynomial.C (g k p.2)

private noncomputable def sympInvHom (n : ℕ) :
    MvPolynomial (MatIdx n) ℂ →ₐ[ℂ] MvPolynomial (MatIdx n) ℂ :=
  MvPolynomial.aeval fun p ↦
    -(∑ k : Fin n ⊕ Fin n, ∑ l : Fin n ⊕ Fin n,
      MvPolynomial.C (symplecticJ n p.1 k) * MvPolynomial.X (l, k) *
        MvPolynomial.C (symplecticJ n l p.2))

private lemma aeval_leftMulHom {n : ℕ}
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (a : MatIdx n → ℂ)
    (f : MvPolynomial (MatIdx n) ℂ) :
    MvPolynomial.aeval a (leftMulHom g f) =
      MvPolynomial.aeval (matToVec (g * vecToMat a)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [leftMulHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [leftMulHom, matToVec, vecToMat, Matrix.mul_apply]

private lemma aeval_rightMulHom {n : ℕ}
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (a : MatIdx n → ℂ)
    (f : MvPolynomial (MatIdx n) ℂ) :
    MvPolynomial.aeval a (rightMulHom g f) =
      MvPolynomial.aeval (matToVec (vecToMat a * g)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [rightMulHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [rightMulHom, matToVec, vecToMat, Matrix.mul_apply]

private lemma aeval_sympInvHom {n : ℕ} (a : MatIdx n → ℂ) (f : MvPolynomial (MatIdx n) ℂ) :
    MvPolynomial.aeval a (sympInvHom n f) =
      MvPolynomial.aeval (matToVec (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [sympInvHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [sympInvHom, MvPolynomial.aeval_X, map_neg, map_sum, map_mul, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, matToVec, vecToMat, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, neg_mul, Finset.sum_mul]
    rw [Finset.sum_comm]

private lemma leftMulHom_comp {n : ℕ}
    (g₁ g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (f : MvPolynomial (MatIdx n) ℂ) :
    leftMulHom g₂ (leftMulHom g₁ f) = leftMulHom (g₁ * g₂) f := by
  refine sub_eq_zero.mp (mvPoly_eq_zero_of_aeval_eq_zero fun a ↦ ?_)
  rw [map_sub, aeval_leftMulHom, aeval_leftMulHom, aeval_leftMulHom, vecToMat_matToVec,
    Matrix.mul_assoc, sub_self]

private lemma leftMulHom_one {n : ℕ} (f : MvPolynomial (MatIdx n) ℂ) :
    leftMulHom (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) f = f := by
  refine sub_eq_zero.mp (mvPoly_eq_zero_of_aeval_eq_zero fun a ↦ ?_)
  rw [map_sub, aeval_leftMulHom, one_mul, matToVec_vecToMat, sub_self]

private lemma sympInvHom_invol {n : ℕ} (f : MvPolynomial (MatIdx n) ℂ) :
    sympInvHom n (sympInvHom n f) = f := by
  refine sub_eq_zero.mp (mvPoly_eq_zero_of_aeval_eq_zero fun a ↦ ?_)
  rw [map_sub, aeval_sympInvHom, aeval_sympInvHom, vecToMat_matToVec]
  have hinv : -symplecticJ n * (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n)ᵀ *
      symplecticJ n = vecToMat a := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, symplecticJ_transpose]
    simp only [neg_neg, neg_mul, mul_neg, Matrix.mul_assoc, symplecticJ_mul_self,
      mul_one, one_mul, ← Matrix.mul_assoc (symplecticJ n) (symplecticJ n)]
  rw [hinv, matToVec_vecToMat, sub_self]

private lemma isPrime_comap_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {P : Ideal S} (hP : P.IsPrime) : (Ideal.comap f P).IsPrime :=
  hP.comap f

private lemma vanishingIdeal_zeroLocus_prime {σ : Type*} [Finite σ]
    {P : Ideal (MvPolynomial σ ℂ)} (hP : P.IsPrime) :
    MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ P) = P :=
  @MvPolynomial.IsPrime.vanishingIdeal_zeroLocus ℂ ℂ _ _ _ σ _ _ P hP

private def prodMatSet {n : ℕ} (S₁ S₂ : Set (MatIdx n → ℂ)) : Set (MatIdx n → ℂ) :=
  {c | ∃ a ∈ S₁, ∃ b ∈ S₂, c = matToVec (vecToMat a * vecToMat b)}

private lemma isPrime_vanishingIdeal_prodMatSet {n : ℕ}
    {P₁ P₂ : Ideal (MvPolynomial (MatIdx n) ℂ)} (hP₁ : P₁.IsPrime) (hP₂ : P₂.IsPrime) :
    (MvPolynomial.vanishingIdeal ℂ
      (prodMatSet (MvPolynomial.zeroLocus ℂ P₁) (MvPolynomial.zeroLocus ℂ P₂))).IsPrime := by
  have hne₁ : (MvPolynomial.zeroLocus ℂ P₁).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : P₁ = ⊤ := by
      rw [← vanishingIdeal_zeroLocus_prime hP₁, hemp, MvPolynomial.vanishingIdeal_empty]
    exact hP₁.ne_top htop
  have hne₂ : (MvPolynomial.zeroLocus ℂ P₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : P₂ = ⊤ := by
      rw [← vanishingIdeal_zeroLocus_prime hP₂, hemp, MvPolynomial.vanishingIdeal_empty]
    exact hP₂.ne_top htop
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    rcases hne₁ with ⟨a₀, ha₀⟩
    rcases hne₂ with ⟨b₀, hb₀⟩
    have h1 : (1 : MvPolynomial (MatIdx n) ℂ) ∈ MvPolynomial.vanishingIdeal ℂ
        (prodMatSet (MvPolynomial.zeroLocus ℂ P₁) (MvPolynomial.zeroLocus ℂ P₂)) :=
      htop ▸ Submodule.mem_top
    have h0 := h1 (matToVec (vecToMat a₀ * vecToMat b₀)) ⟨a₀, ha₀, b₀, hb₀, rfl⟩
    simp at h0
  · intro f g hfg
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hf, hg⟩
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hf hg
    push Not at hf hg
    rcases hf with ⟨_, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, hf₁⟩
    rcases hg with ⟨_, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, hg₂⟩
    have hprod_van : rightMulHom (vecToMat b₁) f * rightMulHom (vecToMat b₂) g ∈ P₁ := by
      rw [← vanishingIdeal_zeroLocus_prime hP₁, MvPolynomial.mem_vanishingIdeal_iff]
      intro a ha
      have hfg_a : leftMulHom (vecToMat a) f * leftMulHom (vecToMat a) g ∈ P₂ := by
        rw [← vanishingIdeal_zeroLocus_prime hP₂, MvPolynomial.mem_vanishingIdeal_iff]
        intro b hb
        rw [map_mul, aeval_leftMulHom, aeval_leftMulHom]
        have := hfg (matToVec (vecToMat a * vecToMat b)) ⟨a, ha, b, hb, rfl⟩
        simpa only [map_mul] using this
      rw [map_mul, aeval_rightMulHom, aeval_rightMulHom]
      rcases hP₂.mem_or_mem hfg_a with hfa | hga
      · have h0 := hb₁ _ hfa
        rw [aeval_leftMulHom] at h0
        rw [h0, zero_mul]
      · have h0 := hb₂ _ hga
        rw [aeval_leftMulHom] at h0
        rw [h0, mul_zero]
    rcases hP₁.mem_or_mem hprod_van with hfb₁ | hgb₂
    · have h0 := ha₁ _ hfb₁
      rw [aeval_rightMulHom] at h0
      exact hf₁ h0
    · have h0 := ha₂ _ hgb₂
      rw [aeval_rightMulHom] at h0
      exact hg₂ h0

private noncomputable def sympPoly (n : ℕ) (i j : Fin n ⊕ Fin n) : MvPolynomial (MatIdx n) ℂ :=
  (∑ k : Fin n ⊕ Fin n, ∑ l : Fin n ⊕ Fin n,
    MvPolynomial.X (k, i) * MvPolynomial.C (symplecticJ n k l) * MvPolynomial.X (l, j)) -
    MvPolynomial.C (symplecticJ n i j)

private lemma aeval_sympPoly {n : ℕ} (a : MatIdx n → ℂ) (i j : Fin n ⊕ Fin n) :
    MvPolynomial.aeval a (sympPoly n i j) =
      ((vecToMat a)ᵀ * symplecticJ n * vecToMat a) i j - symplecticJ n i j := by
  simp only [sympPoly, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecToMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private noncomputable def evalAtVec {n : ℕ} (y : Fin n ⊕ Fin n → ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (MatIdx n) ℂ :=
  MvPolynomial.aeval fun r ↦ ∑ c : Fin n ⊕ Fin n, MvPolynomial.X (r, c) * MvPolynomial.C (y c)

private lemma aeval_evalAtVec {n : ℕ} (y : Fin n ⊕ Fin n → ℂ)
    (a : MatIdx n → ℂ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial.aeval a (evalAtVec y p) = MvPolynomial.aeval ((vecToMat a).mulVec y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalAtVec]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p r hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [evalAtVec, Matrix.mulVec, dotProduct, vecToMat]

private noncomputable def invPoly {n : ℕ}
    (P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) (i : Fin n) (y : Fin n ⊕ Fin n → ℂ) :
    MvPolynomial (MatIdx n) ℂ :=
  evalAtVec y (P i) * MvPolynomial.C (MvPolynomial.aeval y (Q i)) -
    MvPolynomial.C (MvPolynomial.aeval y (P i)) * evalAtVec y (Q i)

private lemma aeval_invPoly {n : ℕ}
    (P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) (i : Fin n) (y : Fin n ⊕ Fin n → ℂ)
    (a : MatIdx n → ℂ) :
    MvPolynomial.aeval a (invPoly P Q i y) =
      MvPolynomial.aeval ((vecToMat a).mulVec y) (P i) * MvPolynomial.aeval y (Q i) -
        MvPolynomial.aeval y (P i) * MvPolynomial.aeval ((vecToMat a).mulVec y) (Q i) := by
  simp only [invPoly, map_sub, map_mul, aeval_evalAtVec, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]

private def stabMatSet {n : ℕ} (P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    Set (MatIdx n → ℂ) :=
  {a | IsSymplecticMatrix (vecToMat a) ∧
    ∀ i : Fin n, ∀ y : Fin n ⊕ Fin n → ℂ,
      MvPolynomial.aeval ((vecToMat a).mulVec y) (P i) * MvPolynomial.aeval y (Q i) =
        MvPolynomial.aeval y (P i) * MvPolynomial.aeval ((vecToMat a).mulVec y) (Q i)}

private lemma mem_stabMatSet_iff_exists_mem {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0) (a : MatIdx n → ℂ) :
    a ∈ stabMatSet P Q ↔
      ∃ g ∈ symplecticRationalStabilizer P Q hQ, matToVec g.val = a := by
  constructor
  · rintro ⟨hsymp, hinv⟩
    exact ⟨hsymp.toGL, ⟨hsymp, hinv⟩, rfl⟩
  · rintro ⟨g, ⟨hsymp, hinv⟩, rfl⟩
    exact ⟨hsymp, hinv⟩

private lemma zeroLocus_vanishingIdeal_stabMatSet {n : ℕ}
    (P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)) = stabMatSet P Q := by
  refine le_antisymm ?_ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  intro a ha
  refine ⟨?_, ?_⟩
  · ext i j
    have hmem : sympPoly n i j ∈ MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q) := by
      intro b hb
      rw [aeval_sympPoly, hb.1, sub_self]
    have h0 := ha _ hmem
    rw [aeval_sympPoly, sub_eq_zero] at h0
    exact h0
  · intro i y
    have hmem : invPoly P Q i y ∈ MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q) := by
      intro b hb
      rw [aeval_invPoly, hb.2 i y, sub_self]
    have h0 := ha _ hmem
    rw [aeval_invPoly, sub_eq_zero] at h0
    exact h0

private lemma stabMatSet_mul_mem {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    {a b : MatIdx n → ℂ} (ha : a ∈ stabMatSet P Q) (hb : b ∈ stabMatSet P Q) :
    matToVec (vecToMat a * vecToMat b) ∈ stabMatSet P Q := by
  obtain ⟨ga, hga, rfl⟩ := (mem_stabMatSet_iff_exists_mem hQ a).mp ha
  obtain ⟨gb, hgb, rfl⟩ := (mem_stabMatSet_iff_exists_mem hQ b).mp hb
  exact (mem_stabMatSet_iff_exists_mem hQ _).mpr
    ⟨ga * gb, (symplecticRationalStabilizer P Q hQ).mul_mem hga hgb, rfl⟩

private lemma stabMatSet_inv_mem {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    {a : MatIdx n → ℂ} (ha : a ∈ stabMatSet P Q) :
    matToVec (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n) ∈ stabMatSet P Q := by
  obtain ⟨ga, hga, rfl⟩ := (mem_stabMatSet_iff_exists_mem hQ a).mp ha
  have hinv_eq : -symplecticJ n * ga.valᵀ * symplecticJ n = (ga⁻¹).val := hga.1.inv_eq.symm
  rw [vecToMat_matToVec, hinv_eq]
  exact (mem_stabMatSet_iff_exists_mem hQ _).mpr
    ⟨ga⁻¹, (symplecticRationalStabilizer P Q hQ).inv_mem hga, rfl⟩

private lemma minimalPrime_one_unique {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    {P₀ P₁ : Ideal (MvPolynomial (MatIdx n) ℂ)}
    (hP₀ : P₀ ∈ (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)).minimalPrimes)
    (hP₁ : P₁ ∈ (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)).minimalPrimes)
    (h1₀ : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ MvPolynomial.zeroLocus ℂ P₀)
    (h1₁ : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ MvPolynomial.zeroLocus ℂ P₁) :
    P₁ = P₀ := by
  have hV₀ : MvPolynomial.zeroLocus ℂ P₀ ⊆ stabMatSet P Q := by
    rw [← zeroLocus_vanishingIdeal_stabMatSet P Q]
    exact MvPolynomial.zeroLocus_anti_mono hP₀.le
  have hV₁ : MvPolynomial.zeroLocus ℂ P₁ ⊆ stabMatSet P Q := by
    rw [← zeroLocus_vanishingIdeal_stabMatSet P Q]
    exact MvPolynomial.zeroLocus_anti_mono hP₁.le
  let Qprod := MvPolynomial.vanishingIdeal ℂ
    (prodMatSet (MvPolynomial.zeroLocus ℂ P₁) (MvPolynomial.zeroLocus ℂ P₀))
  have hQ_prime : Qprod.IsPrime := isPrime_vanishingIdeal_prodMatSet hP₁.isPrime hP₀.isPrime
  have hI_le_Q : MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q) ≤ Qprod := by
    refine MvPolynomial.vanishingIdeal_anti_mono ?_
    rintro c ⟨a, ha, b, hb, rfl⟩
    exact stabMatSet_mul_mem hQ (hV₁ ha) (hV₀ hb)
  have hQ_le_P₁ : Qprod ≤ P₁ := by
    rw [← vanishingIdeal_zeroLocus_prime hP₁.isPrime]
    refine MvPolynomial.vanishingIdeal_anti_mono fun a ha ↦ ?_
    exact ⟨a, ha, matToVec 1, h1₀, by simp⟩
  have hQ_le_P₀ : Qprod ≤ P₀ := by
    rw [← vanishingIdeal_zeroLocus_prime hP₀.isPrime]
    refine MvPolynomial.vanishingIdeal_anti_mono fun b hb ↦ ?_
    exact ⟨matToVec 1, h1₁, b, hb, by simp⟩
  have hP₁_eq : P₁ = Qprod := le_antisymm (hP₁.2 ⟨hQ_prime, hI_le_Q⟩ hQ_le_P₁) hQ_le_P₁
  have hP₀_eq : P₀ = Qprod := le_antisymm (hP₀.2 ⟨hQ_prime, hI_le_Q⟩ hQ_le_P₀) hQ_le_P₀
  exact hP₁_eq.trans hP₀_eq.symm

private lemma zeroLocus_minimalPrime_mul_mem {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    {P₀ : Ideal (MvPolynomial (MatIdx n) ℂ)}
    (hP₀ : P₀ ∈ (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)).minimalPrimes)
    (h1₀ : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ MvPolynomial.zeroLocus ℂ P₀)
    {a b : MatIdx n → ℂ} (ha : a ∈ MvPolynomial.zeroLocus ℂ P₀)
    (hb : b ∈ MvPolynomial.zeroLocus ℂ P₀) :
    matToVec (vecToMat a * vecToMat b) ∈ MvPolynomial.zeroLocus ℂ P₀ := by
  have hV₀ : MvPolynomial.zeroLocus ℂ P₀ ⊆ stabMatSet P Q := by
    rw [← zeroLocus_vanishingIdeal_stabMatSet P Q]
    exact MvPolynomial.zeroLocus_anti_mono hP₀.le
  let Qprod := MvPolynomial.vanishingIdeal ℂ
    (prodMatSet (MvPolynomial.zeroLocus ℂ P₀) (MvPolynomial.zeroLocus ℂ P₀))
  have hQ_prime : Qprod.IsPrime := isPrime_vanishingIdeal_prodMatSet hP₀.isPrime hP₀.isPrime
  have hI_le_Q : MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q) ≤ Qprod := by
    refine MvPolynomial.vanishingIdeal_anti_mono ?_
    rintro c ⟨x, hx, y, hy, rfl⟩
    exact stabMatSet_mul_mem hQ (hV₀ hx) (hV₀ hy)
  have hQ_le_P₀ : Qprod ≤ P₀ := by
    rw [← vanishingIdeal_zeroLocus_prime hP₀.isPrime]
    refine MvPolynomial.vanishingIdeal_anti_mono fun x hx ↦ ?_
    exact ⟨x, hx, matToVec 1, h1₀, by simp⟩
  have hQ_eq : Qprod = P₀ := le_antisymm hQ_le_P₀ (hP₀.2 ⟨hQ_prime, hI_le_Q⟩ hQ_le_P₀)
  intro f hf
  rw [← hQ_eq] at hf
  exact hf (matToVec (vecToMat a * vecToMat b)) ⟨a, ha, b, hb, rfl⟩

private lemma zeroLocus_minimalPrime_inv_mem {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    {P₀ : Ideal (MvPolynomial (MatIdx n) ℂ)}
    (hP₀ : P₀ ∈ (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)).minimalPrimes)
    (h1₀ : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ MvPolynomial.zeroLocus ℂ P₀)
    {a : MatIdx n → ℂ} (ha : a ∈ MvPolynomial.zeroLocus ℂ P₀) :
    matToVec (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n) ∈ MvPolynomial.zeroLocus ℂ P₀ := by
  let I := MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)
  let Qinv := Ideal.comap (sympInvHom n).toRingHom P₀
  have hI_inv : ∀ f ∈ I, sympInvHom n f ∈ I := fun f hf x hx ↦ by
    rw [aeval_sympInvHom]
    exact hf _ (stabMatSet_inv_mem hQ hx)
  have hQinv_min : Qinv ∈ I.minimalPrimes := by
    refine ⟨⟨isPrime_comap_ringHom _ hP₀.isPrime, fun f hf ↦ hP₀.le (hI_inv f hf)⟩,
      fun J ⟨hJ_prime, hIJ⟩ hJQ ↦ ?_⟩
    let J' := Ideal.comap (sympInvHom n).toRingHom J
    have hJ'_le_P₀ : J' ≤ P₀ := fun f hf ↦ by
      have hmem : sympInvHom n (sympInvHom n f) ∈ P₀ := hJQ hf
      rwa [sympInvHom_invol] at hmem
    have hP₀_le_J' : P₀ ≤ J' :=
      hP₀.2 ⟨isPrime_comap_ringHom _ hJ_prime, fun f hf ↦ hIJ (hI_inv f hf)⟩ hJ'_le_P₀
    intro f hf
    have hmem : sympInvHom n (sympInvHom n f) ∈ J := hP₀_le_J' hf
    rwa [sympInvHom_invol] at hmem
  have h1_Qinv : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈
      MvPolynomial.zeroLocus ℂ Qinv := by
    intro f hf
    have h0 := h1₀ (sympInvHom n f) hf
    rw [aeval_sympInvHom] at h0
    have h1_inv : -symplecticJ n * (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᵀ *
        symplecticJ n = 1 := by
      rw [Matrix.transpose_one, mul_one, neg_symplecticJ_mul_self]
    simpa only [vecToMat_matToVec, h1_inv] using h0
  have hQinv_eq : Qinv = P₀ := minimalPrime_one_unique hQ hP₀ hQinv_min h1₀ h1_Qinv
  intro f hf
  rw [← hQinv_eq] at hf
  have h0 := ha (sympInvHom n f) hf
  rwa [aeval_sympInvHom] at h0

private lemma leftMulHom_mem_vanishingIdeal_stabMatSet {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    (g : symplecticRationalStabilizer P Q hQ) {f : MvPolynomial (MatIdx n) ℂ}
    (hf : f ∈ MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)) :
    leftMulHom g.1.val f ∈ MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q) := by
  intro a ha
  rw [aeval_leftMulHom]
  have hg : matToVec g.1.val ∈ stabMatSet P Q :=
    (mem_stabMatSet_iff_exists_mem hQ (matToVec g.1.val)).mpr ⟨g.1, g.2, rfl⟩
  have hmul := stabMatSet_mul_mem hQ hg ha
  rw [vecToMat_matToVec] at hmul
  exact hf _ hmul

private lemma leftTranslate_minimalPrime_mem {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    {P₀ : Ideal (MvPolynomial (MatIdx n) ℂ)}
    (hP₀ : P₀ ∈ (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)).minimalPrimes)
    (g : symplecticRationalStabilizer P Q hQ) :
    Ideal.comap (leftMulHom g.1.val).toRingHom P₀ ∈
      (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)).minimalPrimes := by
  refine ⟨⟨hP₀.isPrime.comap _, fun f hf ↦
    hP₀.le (leftMulHom_mem_vanishingIdeal_stabMatSet hQ g hf)⟩, fun J ⟨hJ_prime, hIJ⟩ hJφ ↦ ?_⟩
  let J' := Ideal.comap (leftMulHom (g⁻¹.1).val).toRingHom J
  have hgg : g.1.val * (g⁻¹.1).val = 1 := Units.mul_inv g.1
  have hg'g : (g⁻¹.1).val * g.1.val = 1 := Units.inv_mul g.1
  have hJ'_le_P₀ : J' ≤ P₀ := fun f hf ↦ by
    have hmem : leftMulHom g.1.val (leftMulHom (g⁻¹.1).val f) ∈ P₀ := hJφ hf
    rwa [leftMulHom_comp, hg'g, leftMulHom_one] at hmem
  have hP₀_le_J' : P₀ ≤ J' :=
    hP₀.2 ⟨hJ_prime.comap _, fun f hf ↦
      hIJ (leftMulHom_mem_vanishingIdeal_stabMatSet hQ g⁻¹ hf)⟩ hJ'_le_P₀
  intro f hf
  have hmem : leftMulHom (g⁻¹.1).val (leftMulHom g.1.val f) ∈ J := hP₀_le_J' hf
  rwa [leftMulHom_comp, hgg, leftMulHom_one] at hmem

private lemma leftTranslate_minimalPrime_eq_iff {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    {P₀ : Ideal (MvPolynomial (MatIdx n) ℂ)}
    (hP₀ : P₀ ∈ (MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)).minimalPrimes)
    (h1₀ : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ MvPolynomial.zeroLocus ℂ P₀)
    (g₁ g₂ : symplecticRationalStabilizer P Q hQ) :
    Ideal.comap (leftMulHom g₁.1.val).toRingHom P₀ =
        Ideal.comap (leftMulHom g₂.1.val).toRingHom P₀ ↔
      matToVec (g₂⁻¹ * g₁ : symplecticRationalStabilizer P Q hQ).1.val ∈
        MvPolynomial.zeroLocus ℂ P₀ := by
  have hg₂'g₂ : (g₂⁻¹.1).val * g₂.1.val = 1 := Units.inv_mul g₂.1
  constructor
  · intro heq f hf
    have hmem : leftMulHom (g₂⁻¹.1).val f ∈ Ideal.comap (leftMulHom g₂.1.val).toRingHom P₀ := by
      change leftMulHom g₂.1.val (leftMulHom (g₂⁻¹.1).val f) ∈ P₀
      rwa [leftMulHom_comp, hg₂'g₂, leftMulHom_one]
    rw [← heq] at hmem
    have h0 : MvPolynomial.aeval (matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))
        (leftMulHom g₁.1.val (leftMulHom (g₂⁻¹.1).val f)) = 0 := h1₀ _ hmem
    rw [aeval_leftMulHom, aeval_leftMulHom] at h0
    simp only [vecToMat_matToVec, mul_one] at h0
    exact h0
  · intro hmem
    ext f
    change leftMulHom g₁.1.val f ∈ P₀ ↔ leftMulHom g₂.1.val f ∈ P₀
    have htrans : ∀ (u v : symplecticRationalStabilizer P Q hQ),
        matToVec (v⁻¹ * u : symplecticRationalStabilizer P Q hQ).1.val ∈
          MvPolynomial.zeroLocus ℂ P₀ →
        leftMulHom v.1.val f ∈ P₀ → leftMulHom u.1.val f ∈ P₀ := by
      intro u v huv hvf
      rw [← vanishingIdeal_zeroLocus_prime hP₀.isPrime]
      intro a ha
      rw [aeval_leftMulHom]
      have hva := zeroLocus_minimalPrime_mul_mem hQ hP₀ h1₀ huv ha
      rw [vecToMat_matToVec] at hva
      have h0 := hva _ hvf
      rw [aeval_leftMulHom] at h0
      have hvv : v.1.val * (v⁻¹.1).val = 1 := Units.mul_inv v.1
      have hu : v.1.val * ((v⁻¹ * u : symplecticRationalStabilizer P Q hQ).1.val * vecToMat a) =
          u.1.val * vecToMat a := by
        change v.1.val * ((v⁻¹.1).val * u.1.val * vecToMat a) = _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hvv, one_mul]
      simpa only [vecToMat_matToVec, hu] using h0
    have hmem_inv : matToVec (g₁⁻¹ * g₂ : symplecticRationalStabilizer P Q hQ).1.val ∈
        MvPolynomial.zeroLocus ℂ P₀ := by
      have hinv_eq : (g₁⁻¹ * g₂ : symplecticRationalStabilizer P Q hQ).1.val =
          -symplecticJ n * (g₂⁻¹ * g₁ : symplecticRationalStabilizer P Q hQ).1.valᵀ *
            symplecticJ n := by
        have h1 : (g₂⁻¹ * g₁ : symplecticRationalStabilizer P Q hQ)⁻¹ = g₁⁻¹ * g₂ := by
          simp [_root_.mul_inv_rev]
        rw [← h1]
        exact (g₂⁻¹ * g₁ : symplecticRationalStabilizer P Q hQ).2.1.inv_eq
      have hinv_mem := zeroLocus_minimalPrime_inv_mem hQ hP₀ h1₀ hmem
      rw [vecToMat_matToVec] at hinv_mem
      rwa [hinv_eq]
    exact ⟨htrans g₂ g₁ hmem_inv, htrans g₁ g₂ hmem⟩

private lemma exists_irreducible_identity_component {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0) :
    ∃ P₀ : Ideal (MvPolynomial (MatIdx n) ℂ),
      P₀.IsPrime ∧
      MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q) ≤ P₀ ∧
      matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ MvPolynomial.zeroLocus ℂ P₀ ∧
      (∃ G₀ : Subgroup (symplecticRationalStabilizer P Q hQ),
        (∀ g : symplecticRationalStabilizer P Q hQ,
          g ∈ G₀ ↔ matToVec g.1.val ∈ MvPolynomial.zeroLocus ℂ P₀) ∧
        Finite ((symplecticRationalStabilizer P Q hQ) ⧸ G₀)) := by
  let I := MvPolynomial.vanishingIdeal ℂ (stabMatSet P Q)
  have h1S : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ stabMatSet P Q :=
    ⟨isSymplecticMatrix_one n, fun _ _ ↦ by simp⟩
  have hI_le_one : I ≤ MvPolynomial.vanishingIdeal ℂ
      {matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)} :=
    MvPolynomial.vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr h1S)
  obtain ⟨P₀, hP₀_min, hP₀_le⟩ := Ideal.exists_minimalPrimes_le hI_le_one
  have h1_P₀ : matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈
      MvPolynomial.zeroLocus ℂ P₀ := fun f hf ↦
    (MvPolynomial.mem_vanishingIdeal_singleton_iff _ f).mp (hP₀_le hf)
  let G₀ : Subgroup (symplecticRationalStabilizer P Q hQ) :=
    { carrier := {g | matToVec g.1.val ∈ MvPolynomial.zeroLocus ℂ P₀}
      one_mem' := h1_P₀
      mul_mem' := fun {a b} ha hb ↦ by
        have h := zeroLocus_minimalPrime_mul_mem hQ hP₀_min h1_P₀ ha hb
        rw [vecToMat_matToVec, vecToMat_matToVec] at h
        exact h
      inv_mem' := fun {a} ha ↦ by
        have h := zeroLocus_minimalPrime_inv_mem hQ hP₀_min h1_P₀ ha
        rw [vecToMat_matToVec] at h
        have hinv : (a⁻¹.1).val = -symplecticJ n * a.1.valᵀ * symplecticJ n := a.2.1.inv_eq
        change matToVec (a⁻¹.1).val ∈ MvPolynomial.zeroLocus ℂ P₀
        rwa [hinv] }
  let φ : symplecticRationalStabilizer P Q hQ → Ideal (MvPolynomial (MatIdx n) ℂ) :=
    fun g ↦ Ideal.comap (leftMulHom g.1.val).toRingHom P₀
  let ψ : (symplecticRationalStabilizer P Q hQ) ⧸ G₀ → I.minimalPrimes :=
    Quotient.lift (fun g ↦ (⟨φ g, leftTranslate_minimalPrime_mem hQ hP₀_min g⟩ : I.minimalPrimes))
      fun g₁ g₂ hrel ↦ by
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ G₀ := (QuotientGroup.leftRel_apply).mp hrel
        have hmem' : g₂⁻¹ * g₁ ∈ G₀ := by simpa [_root_.mul_inv_rev] using G₀.inv_mem hmem
        exact (leftTranslate_minimalPrime_eq_iff hQ hP₀_min h1_P₀ g₁ g₂).mpr hmem'
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h g₁ =>
      induction y using Quotient.inductionOn with
      | h g₂ =>
        have hfeq : φ g₁ = φ g₂ := congrArg Subtype.val hxy
        have hmem : g₂⁻¹ * g₁ ∈ G₀ :=
          (leftTranslate_minimalPrime_eq_iff hQ hP₀_min h1_P₀ g₁ g₂).mp hfeq
        have hmem' : g₁⁻¹ * g₂ ∈ G₀ := by simpa [_root_.mul_inv_rev] using G₀.inv_mem hmem
        exact Quotient.sound ((QuotientGroup.leftRel_apply).mpr hmem')
  have hfin_min : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (MatIdx n) ℂ) I
  have hfin_sub : Finite I.minimalPrimes := hfin_min.to_subtype
  exact ⟨P₀, hP₀_min.isPrime, hP₀_min.le, h1_P₀, G₀, fun _ ↦ Iff.rfl,
    @Finite.of_injective _ _ hfin_sub ψ hψ_inj⟩

end IrreducibleComponent

section AbelianIdentityComponent

private noncomputable def dirDeriv {σ : Type*} [Fintype σ]
    (a v : σ → ℂ) (f : MvPolynomial σ ℂ) : ℂ :=
  ∑ k : σ, MvPolynomial.aeval a (MvPolynomial.pderiv k f) * v k

private lemma dirDeriv_C {σ : Type*} [Fintype σ] (a v : σ → ℂ) (c : ℂ) :
    dirDeriv a v (MvPolynomial.C c) = 0 := by
  simp [dirDeriv]

private lemma dirDeriv_add {σ : Type*} [Fintype σ] (a v : σ → ℂ) (f g : MvPolynomial σ ℂ) :
    dirDeriv a v (f + g) = dirDeriv a v f + dirDeriv a v g := by
  simp [dirDeriv, add_mul, Finset.sum_add_distrib]

private lemma dirDeriv_sub {σ : Type*} [Fintype σ] (a v : σ → ℂ) (f g : MvPolynomial σ ℂ) :
    dirDeriv a v (f - g) = dirDeriv a v f - dirDeriv a v g := by
  simp [dirDeriv, sub_mul, Finset.sum_sub_distrib]

private lemma dirDeriv_mul {σ : Type*} [Fintype σ] (a v : σ → ℂ) (f g : MvPolynomial σ ℂ) :
    dirDeriv a v (f * g) =
      dirDeriv a v f * MvPolynomial.aeval a g + MvPolynomial.aeval a f * dirDeriv a v g := by
  simp only [dirDeriv, MvPolynomial.pderiv_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma dirDeriv_sum {σ ι : Type*} [Fintype σ] (a v : σ → ℂ) (s : Finset ι)
    (f : ι → MvPolynomial σ ℂ) :
    dirDeriv a v (∑ i ∈ s, f i) = ∑ i ∈ s, dirDeriv a v (f i) := by
  simp only [dirDeriv, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma dirDeriv_X {σ : Type*} [Fintype σ] (a v : σ → ℂ) (i : σ) :
    dirDeriv a v (MvPolynomial.X i) = v i := by
  classical
  simp only [dirDeriv]
  rw [Finset.sum_eq_single i]
  · simp [MvPolynomial.pderiv_X]
  · intro k _ hki
    simp [MvPolynomial.pderiv_X, Ne.symm hki]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma dirDeriv_leftMulHom {n : ℕ}
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (a : MatIdx n → ℂ) (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (f : MvPolynomial (MatIdx n) ℂ) :
    dirDeriv a (matToVec W) (leftMulHom g f) =
      dirDeriv (matToVec (g * vecToMat a)) (matToVec (g * W)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [leftMulHom, dirDeriv_C]
  | add p q hp hq => simp only [map_add, dirDeriv_add, hp, hq]
  | mul_X p ij hp =>
    have hX_der : dirDeriv a (matToVec W) (leftMulHom g (MvPolynomial.X ij)) =
        dirDeriv (matToVec (g * vecToMat a)) (matToVec (g * W)) (MvPolynomial.X ij) := by
      simp only [leftMulHom, MvPolynomial.aeval_X, dirDeriv_sum, dirDeriv_mul, dirDeriv_C,
        zero_mul, zero_add, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        dirDeriv_X, matToVec, Matrix.mul_apply]
    rw [map_mul, dirDeriv_mul, dirDeriv_mul, hp, aeval_leftMulHom, aeval_leftMulHom, hX_der]

private lemma dirDeriv_evalAtVec {n : ℕ} (y : Fin n ⊕ Fin n → ℂ)
    (a : MatIdx n → ℂ) (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    dirDeriv a (matToVec W) (evalAtVec y p) =
      dirDeriv ((vecToMat a).mulVec y) (W.mulVec y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalAtVec, dirDeriv_C]
  | add p q hp hq => simp only [map_add, dirDeriv_add, hp, hq]
  | mul_X p r hp =>
    have hX_der : dirDeriv a (matToVec W) (evalAtVec y (MvPolynomial.X r)) =
        dirDeriv ((vecToMat a).mulVec y) (W.mulVec y) (MvPolynomial.X r) := by
      simp only [evalAtVec, MvPolynomial.aeval_X, dirDeriv_sum, dirDeriv_mul, dirDeriv_C,
        mul_zero, add_zero, dirDeriv_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply, matToVec, Matrix.mulVec, dotProduct]
    rw [map_mul, dirDeriv_mul, dirDeriv_mul, hp, aeval_evalAtVec, aeval_evalAtVec, hX_der]

private lemma dirDeriv_sympPoly_one {n : ℕ}
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n ⊕ Fin n) :
    dirDeriv (matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) (matToVec X)
      (sympPoly n i j) = (Xᵀ * symplecticJ n + symplecticJ n * X) i j := by
  simp only [sympPoly, dirDeriv_sub, dirDeriv_C, sub_zero, dirDeriv_sum, dirDeriv_mul,
    dirDeriv_X, mul_zero, add_zero, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, matToVec, Matrix.one_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hsum : ∀ k : Fin n ⊕ Fin n,
      (∑ l : Fin n ⊕ Fin n,
        (X k i * symplecticJ n k l * (if l = j then (1 : ℂ) else 0) +
          (if k = i then (1 : ℂ) else 0) * symplecticJ n k l * X l j)) =
      X k i * symplecticJ n k j +
        (if k = i then ∑ l : Fin n ⊕ Fin n, symplecticJ n k l * X l j else 0) := by
    intro k
    rw [Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ l : Fin n ⊕ Fin n,
          X k i * symplecticJ n k l * (if l = j then (1 : ℂ) else 0) =
            if l = j then X k i * symplecticJ n k l else 0 := fun l ↦ by split_ifs <;> simp
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · split_ifs with hk
      · simp
      · simp
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma dirDeriv_invPoly_one {n : ℕ}
    (P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) (i : Fin n) (y : Fin n ⊕ Fin n → ℂ)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    dirDeriv (matToVec (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) (matToVec X)
      (invPoly P Q i y) =
      dotProduct (polyRationalGrad (P i) (Q i) y) (X.mulVec y) := by
  rw [invPoly, dirDeriv_sub, dirDeriv_mul, dirDeriv_mul, dirDeriv_C, dirDeriv_C,
    mul_zero, zero_mul, add_zero, zero_add, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, dirDeriv_evalAtVec,
    dirDeriv_evalAtVec, vecToMat_matToVec, Matrix.one_mulVec]
  simp only [dirDeriv, dotProduct, polyRationalGrad_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma exists_submatrix_det_ne_zero_of_linearIndependent_rows {n : ℕ}
    (M : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ)
    (hli : LinearIndependent ℂ (fun i : Fin n ↦ fun k : Fin n ⊕ Fin n ↦ M i k)) :
    ∃ e : Fin n → Fin n ⊕ Fin n, (M.submatrix id e).det ≠ 0 := by
  have hker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsum : ∑ i : Fin n, c i • (fun k : Fin n ⊕ Fin n ↦ M i k) = 0 := by
      ext k
      have hk := congrFun hc k
      simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hk
    have hfin := Fintype.linearIndependent_iff.mp hli c hsum
    ext i
    exact hfin i
  have hrankT : Mᵀ.rank = n := by
    have h := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    simpa [Matrix.rank] using h
  have hrank : M.rank = n := by
    rw [← Matrix.rank_transpose, hrankT]
  have hrange : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrank)
  let cols : Fin n ⊕ Fin n → (Fin n → ℂ) := fun k i ↦ M i k
  have hspan_cols : Submodule.span ℂ (Set.range cols) = ⊤ := by
    rw [← hrange]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, cols]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · rintro _ ⟨v, rfl⟩
      have hv : M.mulVec v = ∑ k : Fin n ⊕ Fin n, v k • cols k := by
        ext i; simp [cols, Matrix.mulVec, dotProduct, mul_comm]
      rw [Matrix.mulVecLin_apply, hv]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℂ cols
  rw [hspan_cols] at hspan_a
  have hfin_κ : Finite κ := Finite.of_injective a ha_inj
  let b := Module.Basis.mk hli_a (le_of_eq hspan_a.symm)
  have hcard : Nat.card κ = n := by
    have h1 := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  have heq_fin : Nonempty (Fin n ≃ κ) := by
    have h2 : Nat.card (Fin n) = Nat.card κ := by rw [Nat.card_fin, hcard]
    exact (@Finite.card_eq (Fin n) κ _ hfin_κ).mp h2
  obtain ⟨eqv⟩ := heq_fin
  let e : Fin n → Fin n ⊕ Fin n := a ∘ eqv
  refine ⟨e, ?_⟩
  have hli_e : LinearIndependent ℂ (cols ∘ e) := hli_a.comp eqv eqv.injective
  intro hdet0
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hsum : ∑ j : Fin n, c j • (cols ∘ e) j = 0 := by
    ext i
    have hi := congrFun hc_mul i
    simpa [cols, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_comm] using hi
  have hfin := Fintype.linearIndependent_iff.mp hli_e c hsum
  exact hc_ne (funext hfin)

private lemma linearIndependent_rows_of_submatrix_det_ne_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ) (e : Fin n → Fin n ⊕ Fin n)
    (hdet : (M.submatrix id e).det ≠ 0) :
    LinearIndependent ℂ (fun i : Fin n ↦ fun k : Fin n ⊕ Fin n ↦ M i k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsub : (M.submatrix id e)ᵀ.mulVec c = 0 := by
    ext j
    have hj := congrFun hc (e j)
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      mul_comm] using hj
  have hdetT : (M.submatrix id e)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hc0 : c = 0 := by
    by_contra hne
    exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hsub⟩)
  intro i
  exact congrFun hc0 i

private lemma dotProduct_symplecticJ_mul_eq_zero_of_linearIndependent {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hcomm : ∀ i j, polyRationalBracket (P i) (Q i) (P j) (Q j) = 0)
    {X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hXs : Xᵀ * symplecticJ n + symplecticJ n * X = 0)
    (hXi : ∀ i y, dotProduct (polyRationalGrad (P i) (Q i) y) (X.mulVec y) = 0)
    (hYi : ∀ i y, dotProduct (polyRationalGrad (P i) (Q i) y) (Y.mulVec y) = 0)
    {y : Fin n ⊕ Fin n → ℂ}
    (hli : LinearIndependent ℂ (fun i : Fin n ↦ polyRationalGrad (P i) (Q i) y)) :
    dotProduct y ((symplecticJ n * X * Y).mulVec y) = 0 := by
  let g : Fin n → (Fin n ⊕ Fin n → ℂ) := fun i ↦ polyRationalGrad (P i) (Q i) y
  let M : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.of fun i k ↦ g i k
  let S : Submodule ℂ (Fin n ⊕ Fin n → ℂ) :=
    Submodule.span ℂ (Set.range fun i : Fin n ↦ (symplecticJ n).mulVec (g i))
  have hS_le : S ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext i
    change dotProduct (g i) ((symplecticJ n).mulVec (g j)) = 0
    rw [dotProduct_polyRationalGrad_symplecticJ, hcomm i j, map_zero]
  have hli_Jg : LinearIndependent ℂ (fun i : Fin n ↦ (symplecticJ n).mulVec (g i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ i : Fin n, c i • g i = 0 := by
      have hmul := congrArg (-symplecticJ n).mulVec hc
      rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hmul
      have hterm : ∀ i : Fin n,
          (-symplecticJ n).mulVec (c i • (symplecticJ n).mulVec (g i)) = c i • g i := by
        intro i
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, neg_symplecticJ_mul_self, Matrix.one_mulVec]
      simpa only [hterm] using hmul
    exact Fintype.linearIndependent_iff.mp hli c hsum
  have hfin_S : Module.finrank ℂ S = n := by
    rw [finrank_span_eq_card hli_Jg, Fintype.card_fin]
  have hkerT : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsum : ∑ i : Fin n, c i • g i = 0 := by
      ext k
      have hk := congrFun hc k
      simpa [M, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hk
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum)
  have hrank : M.rank = n := by
    rw [← Matrix.rank_transpose]
    have h := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hkerT, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    simpa [Matrix.rank] using h
  have hfin_ker : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdim : Module.finrank ℂ (Fin n ⊕ Fin n → ℂ) = 2 * n := by
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, two_mul]
    rw [hdim] at h
    change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 2 * n at h
    omega
  have hS_eq : S = LinearMap.ker M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hS_le (hfin_S.trans hfin_ker.symm)
  have hX_mem : X.mulVec y ∈ S := by
    rw [hS_eq, LinearMap.mem_ker]
    ext i
    exact hXi i y
  have hY_mem : Y.mulVec y ∈ S := by
    rw [hS_eq, LinearMap.mem_ker]
    ext i
    exact hYi i y
  have hiso : ∀ u ∈ S, ∀ v ∈ S, dotProduct u ((symplecticJ n).mulVec v) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      intro v hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨j, rfl⟩
        rw [Matrix.mulVec_mulVec, symplecticJ_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
          dotProduct_neg]
        dsimp only
        rw [dotProduct_comm, dotProduct_polyRationalGrad_symplecticJ, hcomm j i, map_zero,
          neg_zero]
      | zero => simp
      | add z₁ z₂ _ _ hz₁ hz₂ => rw [Matrix.mulVec_add, dotProduct_add, hz₁, hz₂, add_zero]
      | smul c z _ hz => rw [Matrix.mulVec_smul, dotProduct_smul, hz, smul_zero]
    | zero => intro _ _; simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      intro v hv; rw [add_dotProduct, hx₁ v hv, hx₂ v hv, add_zero]
    | smul c x _ hx =>
      intro v hv; rw [smul_dotProduct, hx v hv, smul_zero]
  have hXY0 : dotProduct (X.mulVec y) ((symplecticJ n).mulVec (Y.mulVec y)) = 0 :=
    hiso _ hX_mem _ hY_mem
  have hXJs : Xᵀ * symplecticJ n = -(symplecticJ n * X) := eq_neg_of_add_eq_zero_left hXs
  have hcalc : dotProduct (X.mulVec y) ((symplecticJ n).mulVec (Y.mulVec y)) =
      -dotProduct y ((symplecticJ n * X * Y).mulVec y) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXJs, neg_mul,
      Matrix.neg_mulVec, dotProduct_neg]
  rw [hcalc, neg_eq_zero] at hXY0
  exact hXY0

private lemma tangent_commute {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hcomm : ∀ i j, polyRationalBracket (P i) (Q i) (P j) (Q j) = 0)
    (hindep : ∃ y₀ : Fin n ⊕ Fin n → ℂ,
      LinearIndependent ℂ (fun i : Fin n ↦ polyRationalGrad (P i) (Q i) y₀))
    {X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hXs : Xᵀ * symplecticJ n + symplecticJ n * X = 0)
    (hYs : Yᵀ * symplecticJ n + symplecticJ n * Y = 0)
    (hXi : ∀ i y, dotProduct (polyRationalGrad (P i) (Q i) y) (X.mulVec y) = 0)
    (hYi : ∀ i y, dotProduct (polyRationalGrad (P i) (Q i) y) (Y.mulVec y) = 0) :
    X * Y = Y * X := by
  rcases hindep with ⟨y₀, hy₀⟩
  obtain ⟨e, he_det⟩ := exists_submatrix_det_ne_zero_of_linearIndependent_rows
    (Matrix.of fun i k ↦ polyRationalGrad (P i) (Q i) y₀ k) hy₀
  let minorPoly : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    Matrix.det (Matrix.of fun i j : Fin n ↦
      Q i * MvPolynomial.pderiv (e j) (P i) - P i * MvPolynomial.pderiv (e j) (Q i))
  have haev_minor : ∀ y : Fin n ⊕ Fin n → ℂ, MvPolynomial.aeval y minorPoly =
      ((Matrix.of fun i k ↦ polyRationalGrad (P i) (Q i) y k).submatrix id e).det := by
    intro y
    change (MvPolynomial.aeval y).toRingHom (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.of_apply, map_sub, map_mul, Matrix.submatrix_apply, id_eq,
      polyRationalGrad_apply]
  have hminor_ne : minorPoly ≠ 0 := by
    intro h0
    have hy0 := congrArg (MvPolynomial.aeval y₀) h0
    rw [haev_minor y₀, map_zero] at hy0
    exact he_det hy0
  set M := symplecticJ n * X * Y
  let qPoly : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    ∑ r : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n,
      MvPolynomial.C (M r c) * MvPolynomial.X r * MvPolynomial.X c
  have haev_q : ∀ y : Fin n ⊕ Fin n → ℂ,
      MvPolynomial.aeval y qPoly = dotProduct y (M.mulVec y) := by
    intro y
    simp only [qPoly, map_sum, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, MvPolynomial.aeval_X, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hprod_zero : minorPoly * qPoly = 0 := by
    refine mvPoly_eq_zero_of_aeval_eq_zero fun y ↦ ?_
    rw [map_mul, haev_minor y, haev_q y]
    by_cases hdet : ((Matrix.of fun i k ↦ polyRationalGrad (P i) (Q i) y k).submatrix id e).det = 0
    · rw [hdet, zero_mul]
    · have hli_y := linearIndependent_rows_of_submatrix_det_ne_zero
        (Matrix.of fun i k ↦ polyRationalGrad (P i) (Q i) y k) e hdet
      rw [dotProduct_symplecticJ_mul_eq_zero_of_linearIndependent hcomm hXs hXi hYi hli_y, mul_zero]
  have hq_zero : qPoly = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hminor_ne
  have hquad : ∀ y : Fin n ⊕ Fin n → ℂ, dotProduct y (M.mulVec y) = 0 := by
    intro y
    rw [← haev_q y, hq_zero, map_zero]
  have hM_skew : Mᵀ = -M := by
    ext r c
    have hrc := hquad (Pi.single r 1 + Pi.single c 1)
    have hr := hquad (Pi.single r 1)
    have hc := hquad (Pi.single c 1)
    have hcross : ∀ u v : Fin n ⊕ Fin n,
        dotProduct (Pi.single u 1) (M.mulVec (Pi.single v 1)) = M u v := by
      intro u v
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hpair : dotProduct (Pi.single r 1 + Pi.single c 1)
        (M.mulVec (Pi.single r 1 + Pi.single c 1)) = M r r + M r c + M c r + M c c := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross]
      ring
    rw [hcross r r] at hr
    rw [hcross c c] at hc
    rw [hpair, hr, hc] at hrc
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linear_combination hrc
  have hXJs : Xᵀ * symplecticJ n = -(symplecticJ n * X) := eq_neg_of_add_eq_zero_left hXs
  have hYJs : Yᵀ * symplecticJ n = -(symplecticJ n * Y) := eq_neg_of_add_eq_zero_left hYs
  have hMT : Mᵀ = -(symplecticJ n * Y * X) := by
    simp only [M, Matrix.transpose_mul, symplecticJ_transpose, mul_neg, Matrix.mul_assoc]
    rw [hXJs, mul_neg, neg_neg, ← Matrix.mul_assoc Yᵀ, hYJs, neg_mul, Matrix.mul_assoc]
  have hJXY : symplecticJ n * X * Y = symplecticJ n * Y * X := by
    have h1 : -(symplecticJ n * Y * X) = -(symplecticJ n * X * Y) := hMT.symm.trans hM_skew
    exact (neg_inj.mp h1).symm
  have hfinal := congrArg (fun Z ↦ -symplecticJ n * Z) hJXY
  simpa only [← Matrix.mul_assoc, neg_symplecticJ_mul_self, one_mul] using hfinal

private noncomputable def conjPoly (n : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n ⊕ Fin n) :
    MvPolynomial (MatIdx n) ℂ :=
  ∑ l : Fin n ⊕ Fin n, ∑ q : Fin n ⊕ Fin n, ∑ p : Fin n ⊕ Fin n, ∑ k : Fin n ⊕ Fin n,
    MvPolynomial.X (i, k) * MvPolynomial.C (M k l) *
      (MvPolynomial.C (-(symplecticJ n l p)) * MvPolynomial.X (q, p) *
        MvPolynomial.C (symplecticJ n q j))

private lemma aeval_conjPoly {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n ⊕ Fin n)
    (a : MatIdx n → ℂ) :
    MvPolynomial.aeval a (conjPoly n M i j) =
      (vecToMat a * M * (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n)) i j := by
  simp only [conjPoly, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply, Matrix.neg_apply,
    Matrix.transpose_apply, vecToMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]

private lemma dirDeriv_conjPoly {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n ⊕ Fin n)
    (a : MatIdx n → ℂ) (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    dirDeriv a (matToVec W) (conjPoly n M i j) =
      (W * M * (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n) +
        vecToMat a * M * (-symplecticJ n * Wᵀ * symplecticJ n)) i j := by
  simp only [conjPoly, dirDeriv_sum, dirDeriv_mul, dirDeriv_C, dirDeriv_X,
    mul_zero, zero_mul, add_zero, zero_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, matToVec, Matrix.add_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.transpose_apply, vecToMat, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib]

/-- The symplectic stabilizer of $n$ Poisson-commuting rational functions on $\mathbb{C}^{2n}$
whose differentials are linearly independent at some point is virtually abelian: it contains
an abelian subgroup of finite index. -/
theorem virtuallyAbelian_symplecticRationalStabilizer {n : ℕ}
    (P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) (hQ : ∀ i, Q i ≠ 0)
    (hcomm : ∀ i j, polyRationalBracket (P i) (Q i) (P j) (Q j) = 0)
    (hindep : ∃ y₀ : Fin n ⊕ Fin n → ℂ,
      LinearIndependent ℂ (fun i : Fin n ↦ polyRationalGrad (P i) (Q i) y₀)) :
    ∃ A : Subgroup (symplecticRationalStabilizer P Q hQ),
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      Finite ((symplecticRationalStabilizer P Q hQ) ⧸ A) := by
  let G := symplecticRationalStabilizer P Q hQ
  obtain ⟨P₀, hP₀_prime, hI_le_P₀, h1_P₀, G₀, hG₀_mem, hG₀_fin⟩ :=
    exists_irreducible_identity_component (P := P) (Q := Q) hQ
  have hV₀_sub : MvPolynomial.zeroLocus ℂ P₀ ⊆ stabMatSet P Q := by
    rw [← zeroLocus_vanishingIdeal_stabMatSet P Q]
    exact MvPolynomial.zeroLocus_anti_mono hI_le_P₀
  let T₁ : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
    {X | ∀ f ∈ P₀, dirDeriv (matToVec (1 : Matrix _ _ ℂ)) (matToVec X) f = 0}
  have hT₁_symp : ∀ X ∈ T₁, Xᵀ * symplecticJ n + symplecticJ n * X = 0 := by
    intro X hX
    ext i j
    have hmem : sympPoly n i j ∈ P₀ := hI_le_P₀ fun b hb ↦ by
      rw [aeval_sympPoly, hb.1, sub_self]
    have h0 := hX _ hmem
    rwa [dirDeriv_sympPoly_one] at h0
  have hT₁_inv : ∀ X ∈ T₁, ∀ i y,
      dotProduct (polyRationalGrad (P i) (Q i) y) (X.mulVec y) = 0 := by
    intro X hX i y
    have hmem : invPoly P Q i y ∈ P₀ := hI_le_P₀ fun b hb ↦ by
      rw [aeval_invPoly, hb.2 i y, sub_self]
    have h0 := hX _ hmem
    rwa [dirDeriv_invPoly_one] at h0
  have hT₁_comm : ∀ X ∈ T₁, ∀ Y ∈ T₁, X * Y = Y * X :=
    fun X hX Y hY ↦ tangent_commute hcomm hindep (hT₁_symp X hX) (hT₁_symp Y hY)
      (hT₁_inv X hX) (hT₁_inv Y hY)
  have hleft_trans : ∀ a ∈ MvPolynomial.zeroLocus ℂ P₀,
      ∀ W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
      (∀ f ∈ P₀, dirDeriv a (matToVec W) f = 0) →
      (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n) * W ∈ T₁ := by
    intro a ha W hW p hp
    obtain ⟨g, hg, hga⟩ := (mem_stabMatSet_iff_exists_mem hQ a).mp (hV₀_sub ha)
    have hg₀ : (⟨g, hg⟩ : G) ∈ G₀ := (hG₀_mem ⟨g, hg⟩).mpr (by rwa [hga])
    have hginv₀ : (⟨g, hg⟩ : G)⁻¹ ∈ G₀ := G₀.inv_mem hg₀
    have hginv_eq : (g⁻¹).val = -symplecticJ n * (vecToMat a)ᵀ * symplecticJ n := by
      rw [← hga, vecToMat_matToVec]
      exact hg.1.inv_eq
    have hpull : leftMulHom (g⁻¹).val p ∈ P₀ := by
      rw [← vanishingIdeal_zeroLocus_prime hP₀_prime]
      intro b hb
      rw [aeval_leftMulHom]
      obtain ⟨h, hh, hhb⟩ := (mem_stabMatSet_iff_exists_mem hQ b).mp (hV₀_sub hb)
      have hh₀ : (⟨h, hh⟩ : G) ∈ G₀ := (hG₀_mem ⟨h, hh⟩).mpr (by rwa [hhb])
      have hprod₀ : (⟨g, hg⟩ : G)⁻¹ * ⟨h, hh⟩ ∈ G₀ := G₀.mul_mem hginv₀ hh₀
      have hmemV := (hG₀_mem _).mp hprod₀
      have hprod_eq : matToVec ((g⁻¹).val * vecToMat b) =
          matToVec ((⟨g, hg⟩ : G)⁻¹ * ⟨h, hh⟩).1.val := by
        rw [← hhb, vecToMat_matToVec]; rfl
      rw [hprod_eq]
      exact hmemV p hp
    have h0 := hW _ hpull
    rw [dirDeriv_leftMulHom, ← hga, vecToMat_matToVec] at h0
    have hgg : (g⁻¹).val * g.val = 1 := by simp
    rwa [hgg, hginv_eq] at h0
  have hconj_const : ∀ M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
      (∀ Y ∈ T₁, Y * M = M * Y) →
      ∀ g ∈ G₀, g.1.val * M = M * g.1.val := by
    intro M hM g hg
    have hconj_eq : ∀ i j : Fin n ⊕ Fin n,
        MvPolynomial.aeval (matToVec g.1.val) (conjPoly n M i j) =
          MvPolynomial.aeval (matToVec (1 : Matrix _ _ ℂ)) (conjPoly n M i j) := by
      intro i j
      refine @aeval_eq_const_of_pderiv_vanish (MatIdx n) _ P₀ hP₀_prime (conjPoly n M i j)
        ?_ (matToVec g.1.val) ((hG₀_mem g).mp hg) (matToVec 1) h1_P₀
      intro a ha v hv
      set W := vecToMat v
      have hY_mem : (-symplecticJ n * (vecToMat a)ᵀ * symplecticJ n) * W ∈ T₁ :=
        hleft_trans a ha W hv
      set A := vecToMat a
      have hAsymp : IsSymplecticMatrix A := (hV₀_sub ha).1
      set Ainv := -symplecticJ n * Aᵀ * symplecticJ n
      set Y := Ainv * W
      have hAW : A * Y = W := by
        simp only [Y, ← Matrix.mul_assoc, Ainv, hAsymp.right_inv, one_mul]
      have hYs : Yᵀ * symplecticJ n + symplecticJ n * Y = 0 := hT₁_symp Y hY_mem
      have hYT : Yᵀ = symplecticJ n * Y * symplecticJ n := by
        have h1 : Yᵀ * symplecticJ n = -(symplecticJ n * Y) := eq_neg_of_add_eq_zero_left hYs
        calc
          Yᵀ = (Yᵀ * symplecticJ n) * (-symplecticJ n) := by
            rw [Matrix.mul_assoc, symplecticJ_mul_neg_self, mul_one]
          _ = -(symplecticJ n * Y) * (-symplecticJ n) := by rw [h1]
          _ = symplecticJ n * Y * symplecticJ n := by simp
      have hWinv : -symplecticJ n * Wᵀ * symplecticJ n = -(Y * Ainv) := by
        rw [← hAW, Matrix.transpose_mul, hYT]
        calc
          -symplecticJ n * (symplecticJ n * Y * symplecticJ n * Aᵀ) * symplecticJ n
              = (-symplecticJ n * symplecticJ n) * Y * (symplecticJ n * Aᵀ * symplecticJ n) := by
                simp only [Matrix.mul_assoc]
          _ = Y * (symplecticJ n * Aᵀ * symplecticJ n) := by
                rw [neg_symplecticJ_mul_self, one_mul]
          _ = -(Y * Ainv) := by simp [Ainv]
      change dirDeriv a (matToVec W) (conjPoly n M i j) = 0
      rw [dirDeriv_conjPoly, hWinv, ← hAW]
      have hYM : Y * M = M * Y := hM Y hY_mem
      have hzero : A * Y * M * Ainv + A * M * -(Y * Ainv) = 0 := by
        rw [mul_neg, Matrix.mul_assoc A Y, hYM, ← Matrix.mul_assoc A M, Matrix.mul_assoc (A * M),
          add_neg_cancel]
      have hij : (A * Y * M * Ainv + A * M * -(Y * Ainv)) i j = 0 := by
        rw [hzero]
        rfl
      exact hij
    have hmat : g.1.val * M * (-symplecticJ n * g.1.valᵀ * symplecticJ n) = M := by
      ext i j
      have hij := hconj_eq i j
      rw [aeval_conjPoly, aeval_conjPoly, vecToMat_matToVec, vecToMat_matToVec] at hij
      have h1 : (1 : Matrix _ _ ℂ) * M *
          (-symplecticJ n * (1 : Matrix _ _ ℂ)ᵀ * symplecticJ n) = M := by
        rw [one_mul, Matrix.transpose_one, mul_one, neg_symplecticJ_mul_self, mul_one]
      rwa [h1] at hij
    calc
      g.1.val * M = g.1.val * M * 1 := (mul_one _).symm
      _ = g.1.val * M * ((-symplecticJ n * g.1.valᵀ * symplecticJ n) * g.1.val) := by
            rw [g.2.1.left_inv]
      _ = (g.1.val * M * (-symplecticJ n * g.1.valᵀ * symplecticJ n)) * g.1.val := by
            simp only [Matrix.mul_assoc]
      _ = M * g.1.val := by rw [hmat]
  have hG₀_comm_T₁ : ∀ g ∈ G₀, ∀ Y ∈ T₁, Y * g.1.val = g.1.val * Y :=
    fun g hg Y hY ↦ (hconj_const Y (fun Z hZ ↦ hT₁_comm Z hZ Y hY) g hg).symm
  refine ⟨G₀, ?_, hG₀_fin⟩
  intro g hg h hh
  have hmat := hconj_const h.1.val (fun Y hY ↦ hG₀_comm_T₁ h hh Y hY) g hg
  exact Subtype.ext (Units.ext hmat)

/-- Any subgroup of $\mathrm{GL}_{2n}(\mathbb{C})$ contained in the symplectic stabilizer of
$n$ Poisson-commuting rational functions with independent differentials is virtually abelian. -/
theorem virtuallyAbelian_of_le_symplecticRationalStabilizer {n : ℕ}
    {P Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hQ : ∀ i, Q i ≠ 0)
    (hcomm : ∀ i j, polyRationalBracket (P i) (Q i) (P j) (Q j) = 0)
    (hindep : ∃ y₀ : Fin n ⊕ Fin n → ℂ,
      LinearIndependent ℂ (fun i : Fin n ↦ polyRationalGrad (P i) (Q i) y₀))
    {H : Subgroup (GL (Fin n ⊕ Fin n) ℂ)}
    (hH : H ≤ symplecticRationalStabilizer P Q hQ) :
    ∃ A : Subgroup H, (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ Finite (H ⧸ A) := by
  obtain ⟨G₀, hG₀_ab, hG₀_fin⟩ :=
    virtuallyAbelian_symplecticRationalStabilizer P Q hQ hcomm hindep
  let inc : H →* symplecticRationalStabilizer P Q hQ :=
    { toFun := fun x ↦ ⟨x.1, hH x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let A : Subgroup H := G₀.comap inc
  refine ⟨A, ?_, ?_⟩
  · intro x hx y hy
    have hxy := hG₀_ab (inc x) hx (inc y) hy
    exact Subtype.ext (congrArg (fun z : symplecticRationalStabilizer P Q hQ ↦ z.1) hxy)
  · let q : H ⧸ A → (symplecticRationalStabilizer P Q hQ) ⧸ G₀ :=
      Quotient.lift (fun x : H ↦ QuotientGroup.mk (s := G₀) (inc x)) fun x y hrel ↦ by
        apply Quotient.sound
        change QuotientGroup.leftRel A x y at hrel
        change QuotientGroup.leftRel G₀ (inc x) (inc y)
        rw [QuotientGroup.leftRel_apply] at hrel ⊢
        have hmem : inc (x⁻¹ * y) ∈ G₀ := hrel
        rwa [map_mul, map_inv] at hmem
    have hq_inj : Function.Injective q := by
      intro x y hxy
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          have hrel : (inc a)⁻¹ * inc b ∈ G₀ :=
            QuotientGroup.leftRel_apply.mp (Quotient.exact hxy)
          apply Quotient.sound
          change QuotientGroup.leftRel A a b
          rw [QuotientGroup.leftRel_apply]
          change inc (a⁻¹ * b) ∈ G₀
          rwa [map_mul, map_inv]
    exact @Finite.of_injective _ _ hG₀_fin q hq_inj

end AbelianIdentityComponent

end Dynamics
