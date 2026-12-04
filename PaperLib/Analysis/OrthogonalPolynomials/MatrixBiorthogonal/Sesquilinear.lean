module

public import PaperLib.Analysis.OrthogonalPolynomials.MatrixBiorthogonal.GaussBorel
public import PaperLib.Analysis.OrthogonalPolynomials.MatrixBiorthogonal.MatrixPolynomials
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Matrix Sesquilinear Forms, Gram Matrices, and Generalized Kernels

Theory of matrix sesquilinear forms on `Polynomial (Matrix ι ι K)`: canonical bijection with
semi-infinite block Gram matrices, `AddCommGroup` and `Module` structure, quasidefiniteness,
Hankel shift symmetry, canonical bijection with matrices of bivariate generalized kernels
`Matrix ι ι (MvPolynomial (Fin 2) K →ₗ[K] K)`, and the induced right-transpose-linear operator.

All results are proved under standard Lean axioms.

## Main declarations

* `MatrixBiorthogonal.MatrixSesquilinearForm`, `MatrixBiorthogonal.MatrixSesquilinearForm.gram`,
  `MatrixBiorthogonal.MatrixSesquilinearForm.ofGram`,
  `MatrixBiorthogonal.MatrixSesquilinearForm.IsQuasidefinite`,
  `MatrixBiorthogonal.MatrixSesquilinearForm.IsHankel`,
  `MatrixBiorthogonal.MatrixSesquilinearForm.isHankel_iff_mul_X`: matrix sesquilinear forms,
  Gram matrices, quasidefiniteness, and Hankel shift symmetry.
* `MatrixBiorthogonal.GeneralizedKernel`, `MatrixBiorthogonal.ofGeneralizedKernel`,
  `MatrixBiorthogonal.toGeneralizedKernel`, `MatrixBiorthogonal.inducedOp`: bijection with
  matrices of bivariate scalar functionals and induced right-transpose-linear operators.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace MatrixBiorthogonal

/-! ### Matrix sesquilinear forms, Gram matrices, and Hankel forms -/

/-- A matrix sesquilinear form on `Polynomial (Matrix ι ι K)`: left `Matrix ι ι K`-linear in the
first variable and right-transpose `Matrix ι ι K`-linear in the second variable. -/
structure MatrixSesquilinearForm (ι K : Type*) [Fintype ι] [DecidableEq ι] [CommRing K] where
  /-- Underlying pairing `⟨P, Q⟩`. -/
  toFun : Polynomial (Matrix ι ι K) → Polynomial (Matrix ι ι K) → Matrix ι ι K
  /-- Additivity in the first argument. -/
  map_add_left' : ∀ P₁ P₂ Q, toFun (P₁ + P₂) Q = toFun P₁ Q + toFun P₂ Q
  /-- Left `Matrix ι ι K`-linearity in the first argument. -/
  map_C_mul_left' : ∀ A P Q, toFun (Polynomial.C A * P) Q = A * toFun P Q
  /-- Additivity in the second argument. -/
  map_add_right' : ∀ P Q₁ Q₂, toFun P (Q₁ + Q₂) = toFun P Q₁ + toFun P Q₂
  /-- Right-transpose `Matrix ι ι K`-linearity in the second argument. -/
  map_C_mul_right' : ∀ P A Q, toFun P (Polynomial.C A * Q) = toFun P Q * Aᵀ

namespace MatrixSesquilinearForm

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

instance instCoeFun :
    CoeFun (MatrixSesquilinearForm ι K)
      (fun _ ↦ Polynomial (Matrix ι ι K) → Polynomial (Matrix ι ι K) → Matrix ι ι K) where
  coe u := u.toFun

@[simp]
theorem map_add_left (u : MatrixSesquilinearForm ι K) (P₁ P₂ Q : Polynomial (Matrix ι ι K)) :
    u (P₁ + P₂) Q = u P₁ Q + u P₂ Q :=
  u.map_add_left' P₁ P₂ Q

@[simp]
theorem map_C_mul_left (u : MatrixSesquilinearForm ι K) (A : Matrix ι ι K)
    (P Q : Polynomial (Matrix ι ι K)) :
    u (Polynomial.C A * P) Q = A * u P Q :=
  u.map_C_mul_left' A P Q

@[simp]
theorem map_add_right (u : MatrixSesquilinearForm ι K) (P Q₁ Q₂ : Polynomial (Matrix ι ι K)) :
    u P (Q₁ + Q₂) = u P Q₁ + u P Q₂ :=
  u.map_add_right' P Q₁ Q₂

@[simp]
theorem map_C_mul_right (u : MatrixSesquilinearForm ι K) (P : Polynomial (Matrix ι ι K))
    (A : Matrix ι ι K) (Q : Polynomial (Matrix ι ι K)) :
    u P (Polynomial.C A * Q) = u P Q * Aᵀ :=
  u.map_C_mul_right' P A Q

@[simp]
theorem map_zero_left (u : MatrixSesquilinearForm ι K) (Q : Polynomial (Matrix ι ι K)) :
    u 0 Q = 0 := by
  have h := u.map_C_mul_left 0 0 Q
  simpa using h

@[simp]
theorem map_zero_right (u : MatrixSesquilinearForm ι K) (P : Polynomial (Matrix ι ι K)) :
    u P 0 = 0 := by
  have h := u.map_C_mul_right P 0 0
  simpa using h

@[simp]
theorem map_neg_left (u : MatrixSesquilinearForm ι K) (P Q : Polynomial (Matrix ι ι K)) :
    u (-P) Q = -u P Q := by
  have h : -P = Polynomial.C (-1 : Matrix ι ι K) * P := by
    rw [map_neg, map_one, neg_mul, one_mul]
  rw [h, map_C_mul_left, neg_mul, one_mul]

@[simp]
theorem map_neg_right (u : MatrixSesquilinearForm ι K) (P Q : Polynomial (Matrix ι ι K)) :
    u P (-Q) = -u P Q := by
  have h : -Q = Polynomial.C (-1 : Matrix ι ι K) * Q := by
    rw [map_neg, map_one, neg_mul, one_mul]
  rw [h, map_C_mul_right, Matrix.transpose_neg, Matrix.transpose_one, mul_neg, mul_one]

@[simp]
theorem map_sub_left (u : MatrixSesquilinearForm ι K) (P₁ P₂ Q : Polynomial (Matrix ι ι K)) :
    u (P₁ - P₂) Q = u P₁ Q - u P₂ Q := by
  rw [sub_eq_add_neg, map_add_left, map_neg_left, sub_eq_add_neg]

@[simp]
theorem map_sub_right (u : MatrixSesquilinearForm ι K) (P Q₁ Q₂ : Polynomial (Matrix ι ι K)) :
    u P (Q₁ - Q₂) = u P Q₁ - u P Q₂ := by
  rw [sub_eq_add_neg, map_add_right, map_neg_right, sub_eq_add_neg]

@[simp]
theorem map_smul_left (u : MatrixSesquilinearForm ι K) (c : K)
    (P Q : Polynomial (Matrix ι ι K)) :
    u (c • P) Q = c • u P Q := by
  have h : c • P = Polynomial.C (Matrix.scalar ι c) * P := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
    ext i j
    simp [Matrix.scalar_apply]
  rw [h, map_C_mul_left, Matrix.scalar_apply]
  ext i j
  simp [Matrix.diagonal_mul]

@[simp]
theorem map_smul_right (u : MatrixSesquilinearForm ι K) (c : K)
    (P Q : Polynomial (Matrix ι ι K)) :
    u P (c • Q) = c • u P Q := by
  have h : c • Q = Polynomial.C (Matrix.scalar ι c) * Q := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
    ext i j
    simp [Matrix.scalar_apply]
  rw [h, map_C_mul_right, Matrix.scalar_apply, Matrix.diagonal_transpose]
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

theorem map_sum_left (u : MatrixSesquilinearForm ι K) {α : Type*} (s : Finset α)
    (f : α → Polynomial (Matrix ι ι K)) (Q : Polynomial (Matrix ι ι K)) :
    u (∑ x ∈ s, f x) Q = ∑ x ∈ s, u (f x) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, map_add_left, ih]

theorem map_sum_right (u : MatrixSesquilinearForm ι K) {α : Type*} (s : Finset α)
    (P : Polynomial (Matrix ι ι K)) (f : α → Polynomial (Matrix ι ι K)) :
    u P (∑ x ∈ s, f x) = ∑ x ∈ s, u P (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, map_add_right, ih]

theorem map_monomial_left (u : MatrixSesquilinearForm ι K) (k : ℕ) (A : Matrix ι ι K)
    (Q : Polynomial (Matrix ι ι K)) :
    u (Polynomial.monomial k A) Q = A * u (Polynomial.monomial k 1) Q := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_C_mul_left,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]

theorem map_monomial_right (u : MatrixSesquilinearForm ι K) (P : Polynomial (Matrix ι ι K))
    (l : ℕ) (B : Matrix ι ι K) :
    u P (Polynomial.monomial l B) = u P (Polynomial.monomial l 1) * Bᵀ := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_C_mul_right,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]

/-- The semi-infinite `ι × ι` block Gram matrix of a matrix sesquilinear form. -/
def gram (u : MatrixSesquilinearForm ι K) (k l : ℕ) : Matrix ι ι K :=
  u (Polynomial.monomial k 1) (Polynomial.monomial l 1)

/-- Defining formula for `gram`. -/
theorem gram_def (u : MatrixSesquilinearForm ι K) (k l : ℕ) :
    u.gram k l = u (Polynomial.monomial k 1) (Polynomial.monomial l 1) := by
  rfl

/-- Finite bilinear Gram-matrix expansion of a matrix sesquilinear form. -/
theorem pair_eq_sum_gram (u : MatrixSesquilinearForm ι K)
    (P Q : Polynomial (Matrix ι ι K)) :
    u P Q = ∑ k ∈ P.support, ∑ l ∈ Q.support, P.coeff k * u.gram k l * (Q.coeff l)ᵀ := by
  conv_lhs => rw [P.as_sum_support, Q.as_sum_support]
  rw [u.map_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [u.map_sum_right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [u.map_monomial_left, u.map_monomial_right, ← mul_assoc, gram_def]

/-- Two matrix sesquilinear forms with identical Gram matrices are equal. -/
@[ext]
theorem ext_gram {u v : MatrixSesquilinearForm ι K} (h : ∀ k l, u.gram k l = v.gram k l) :
    u = v := by
  have hfun : ∀ P Q, u P Q = v P Q := by
    intro P Q
    rw [pair_eq_sum_gram, pair_eq_sum_gram]
    exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [h k l]
  cases u
  cases v
  congr
  funext P Q
  exact hfun P Q

/-- Two matrix sesquilinear forms with identical pairings on all polynomials are equal. -/
theorem ext_pair {u v : MatrixSesquilinearForm ι K} (h : ∀ P Q, u P Q = v P Q) : u = v :=
  ext_gram fun _ _ ↦ h _ _

/-- Construct a matrix sesquilinear form from a semi-infinite block Gram matrix `G`. -/
def ofGram (G : ℕ → ℕ → Matrix ι ι K) : MatrixSesquilinearForm ι K where
  toFun P Q := ∑ k ∈ P.support, ∑ l ∈ Q.support, P.coeff k * G k l * (Q.coeff l)ᵀ
  map_add_left' P₁ P₂ Q := by
    classical
    have h1 : P₁.support ⊆ P₁.support ∪ P₂.support := Finset.subset_union_left
    have h2 : P₂.support ⊆ P₁.support ∪ P₂.support := Finset.subset_union_right
    have h3 : (P₁ + P₂).support ⊆ P₁.support ∪ P₂.support := Polynomial.support_add
    rw [Finset.sum_subset h3 (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk]; simp),
      Finset.sum_subset h1 (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk]; simp),
      Finset.sum_subset h2 (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk]; simp),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.coeff_add, add_mul, add_mul]
  map_C_mul_left' A P Q := by
    classical
    have hsub : (Polynomial.C A * P).support ⊆ P.support := by
      intro k hk
      rw [Polynomial.mem_support_iff] at hk ⊢
      intro h0
      apply hk
      simp [h0]
    rw [Finset.sum_subset hsub (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk]; simp),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Polynomial.coeff_C_mul, mul_assoc]
  map_add_right' P Q₁ Q₂ := by
    classical
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : Q₁.support ⊆ Q₁.support ∪ Q₂.support := Finset.subset_union_left
    have h2 : Q₂.support ⊆ Q₁.support ∪ Q₂.support := Finset.subset_union_right
    have h3 : (Q₁ + Q₂).support ⊆ Q₁.support ∪ Q₂.support := Polynomial.support_add
    rw [Finset.sum_subset h3 (fun l _ hl ↦ by
          rw [Polynomial.notMem_support_iff.mp hl]; simp),
      Finset.sum_subset h1 (fun l _ hl ↦ by
          rw [Polynomial.notMem_support_iff.mp hl]; simp),
      Finset.sum_subset h2 (fun l _ hl ↦ by
          rw [Polynomial.notMem_support_iff.mp hl]; simp),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.coeff_add, Matrix.transpose_add, mul_add]
  map_C_mul_right' P A Q := by
    classical
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : (Polynomial.C A * Q).support ⊆ Q.support := by
      intro l hl
      rw [Polynomial.mem_support_iff] at hl ⊢
      intro h0
      apply hl
      simp [h0]
    rw [Finset.sum_subset hsub (fun l _ hl ↦ by
          rw [Polynomial.notMem_support_iff.mp hl]; simp),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Polynomial.coeff_C_mul, Matrix.transpose_mul, mul_assoc]

@[simp]
theorem ofGram_apply (G : ℕ → ℕ → Matrix ι ι K) (P Q : Polynomial (Matrix ι ι K)) :
    ofGram G P Q = ∑ k ∈ P.support, ∑ l ∈ Q.support, P.coeff k * G k l * (Q.coeff l)ᵀ := by
  rfl

@[simp]
theorem gram_ofGram (G : ℕ → ℕ → Matrix ι ι K) (k l : ℕ) : (ofGram G).gram k l = G k l := by
  classical
  rw [gram_def, ofGram_apply]
  by_cases h1 : (1 : Matrix ι ι K) = 0
  · have : Subsingleton (Matrix ι ι K) := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · rw [Polynomial.support_monomial k h1, Polynomial.support_monomial l h1,
      Finset.sum_singleton, Finset.sum_singleton, Polynomial.coeff_monomial_same,
      Polynomial.coeff_monomial_same, one_mul, Matrix.transpose_one, mul_one]

@[simp]
theorem ofGram_gram (u : MatrixSesquilinearForm ι K) : ofGram u.gram = u := by
  ext k l
  simp

instance instZero : Zero (MatrixSesquilinearForm ι K) where
  zero :=
    { toFun := fun _ _ ↦ 0
      map_add_left' := fun _ _ _ ↦ by simp
      map_C_mul_left' := fun _ _ _ ↦ by simp
      map_add_right' := fun _ _ _ ↦ by simp
      map_C_mul_right' := fun _ _ _ ↦ by simp }

instance instAdd : Add (MatrixSesquilinearForm ι K) where
  add u v :=
    { toFun := fun P Q ↦ u P Q + v P Q
      map_add_left' := fun P₁ P₂ Q ↦ by simp [add_add_add_comm]
      map_C_mul_left' := fun A P Q ↦ by simp [mul_add]
      map_add_right' := fun P Q₁ Q₂ ↦ by simp [add_add_add_comm]
      map_C_mul_right' := fun P A Q ↦ by simp [add_mul] }

instance instNeg : Neg (MatrixSesquilinearForm ι K) where
  neg u :=
    { toFun := fun P Q ↦ -u P Q
      map_add_left' := fun P₁ P₂ Q ↦ by simp [add_comm]
      map_C_mul_left' := fun A P Q ↦ by simp
      map_add_right' := fun P Q₁ Q₂ ↦ by simp [add_comm]
      map_C_mul_right' := fun P A Q ↦ by simp }

instance instSub : Sub (MatrixSesquilinearForm ι K) where
  sub u v :=
    { toFun := fun P Q ↦ u P Q - v P Q
      map_add_left' := fun P₁ P₂ Q ↦ by simp [add_sub_add_comm]
      map_C_mul_left' := fun A P Q ↦ by simp [mul_sub]
      map_add_right' := fun P Q₁ Q₂ ↦ by simp [add_sub_add_comm]
      map_C_mul_right' := fun P A Q ↦ by simp [sub_mul] }

instance instSMul : SMul K (MatrixSesquilinearForm ι K) where
  smul c u :=
    { toFun := fun P Q ↦ c • u P Q
      map_add_left' := fun P₁ P₂ Q ↦ by simp [smul_add]
      map_C_mul_left' := fun A P Q ↦ by simp
      map_add_right' := fun P Q₁ Q₂ ↦ by simp [smul_add]
      map_C_mul_right' := fun P A Q ↦ by simp }

@[simp]
theorem zero_apply (P Q : Polynomial (Matrix ι ι K)) :
    (0 : MatrixSesquilinearForm ι K) P Q = 0 := by
  rfl

@[simp]
theorem add_apply (u v : MatrixSesquilinearForm ι K) (P Q : Polynomial (Matrix ι ι K)) :
    (u + v) P Q = u P Q + v P Q := by
  rfl

@[simp]
theorem neg_apply (u : MatrixSesquilinearForm ι K) (P Q : Polynomial (Matrix ι ι K)) :
    (-u) P Q = -u P Q := by
  rfl

@[simp]
theorem sub_apply (u v : MatrixSesquilinearForm ι K) (P Q : Polynomial (Matrix ι ι K)) :
    (u - v) P Q = u P Q - v P Q := by
  rfl

@[simp]
theorem smul_apply (c : K) (u : MatrixSesquilinearForm ι K) (P Q : Polynomial (Matrix ι ι K)) :
    (c • u) P Q = c • u P Q := by
  rfl

instance instAddCommGroup : AddCommGroup (MatrixSesquilinearForm ι K) where
  add_assoc _ _ _ := ext_pair fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext_pair fun _ _ ↦ zero_add _
  add_zero _ := ext_pair fun _ _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := ext_pair fun _ _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext_pair fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext_pair fun _ _ ↦ add_comm _ _

instance instModule : Module K (MatrixSesquilinearForm ι K) where
  one_smul _ := ext_pair fun _ _ ↦ one_smul _ _
  mul_smul _ _ _ := ext_pair fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext_pair fun _ _ ↦ smul_zero _
  smul_add _ _ _ := ext_pair fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext_pair fun _ _ ↦ add_smul _ _ _
  zero_smul _ := ext_pair fun _ _ ↦ zero_smul _ _

@[simp]
theorem gram_zero (k l : ℕ) : (0 : MatrixSesquilinearForm ι K).gram k l = 0 := by
  rfl

@[simp]
theorem gram_add (u v : MatrixSesquilinearForm ι K) (k l : ℕ) :
    (u + v).gram k l = u.gram k l + v.gram k l := by
  rfl

@[simp]
theorem gram_neg (u : MatrixSesquilinearForm ι K) (k l : ℕ) :
    (-u).gram k l = -u.gram k l := by
  rfl

@[simp]
theorem gram_sub (u v : MatrixSesquilinearForm ι K) (k l : ℕ) :
    (u - v).gram k l = u.gram k l - v.gram k l := by
  rfl

@[simp]
theorem gram_smul (c : K) (u : MatrixSesquilinearForm ι K) (k l : ℕ) :
    (c • u).gram k l = c • u.gram k l := by
  rfl

/-- A matrix sesquilinear form is quasidefinite if its Gram matrix is quasidefinite. -/
def IsQuasidefinite (u : MatrixSesquilinearForm ι K) : Prop :=
  Matrix.IsQuasidefinite u.gram

/-- Defining formula for `IsQuasidefinite`. -/
theorem isQuasidefinite_def (u : MatrixSesquilinearForm ι K) :
    u.IsQuasidefinite = Matrix.IsQuasidefinite u.gram := by
  rfl

@[simp]
theorem isQuasidefinite_iff {u : MatrixSesquilinearForm ι K} :
    u.IsQuasidefinite ↔ Matrix.IsQuasidefinite u.gram := by
  rfl

/-- Extract quasidefiniteness of the underlying Gram matrix. -/
theorem IsQuasidefinite.gram {u : MatrixSesquilinearForm ι K} (hu : u.IsQuasidefinite) :
    Matrix.IsQuasidefinite u.gram :=
  isQuasidefinite_iff.mp hu

/-- A matrix sesquilinear form is Hankel if its Gram matrix satisfies the shift symmetry
`G (k + 1) l = G k (l + 1)`. -/
def IsHankel (u : MatrixSesquilinearForm ι K) : Prop :=
  ∀ k l, u.gram (k + 1) l = u.gram k (l + 1)

/-- Defining formula for `IsHankel`. -/
theorem isHankel_def (u : MatrixSesquilinearForm ι K) :
    u.IsHankel = ∀ k l, u.gram (k + 1) l = u.gram k (l + 1) := by
  rfl

@[simp]
theorem isHankel_iff {u : MatrixSesquilinearForm ι K} :
    u.IsHankel ↔ ∀ k l, u.gram (k + 1) l = u.gram k (l + 1) := by
  rfl

/-- A matrix sesquilinear form is Hankel if and only if multiplication by `X` is symmetric with
respect to the pairing. -/
theorem isHankel_iff_mul_X (u : MatrixSesquilinearForm ι K) :
    u.IsHankel ↔ ∀ P Q, u (P * Polynomial.X) Q = u P (Q * Polynomial.X) := by
  constructor
  · intro h P Q
    refine Polynomial.induction_on' P ?_ ?_
    · intro P₁ P₂ h₁ h₂
      rw [add_mul, map_add_left, map_add_left, h₁, h₂]
    · intro k A
      refine Polynomial.induction_on' Q ?_ ?_
      · intro Q₁ Q₂ h₁ h₂
        rw [add_mul, map_add_right, map_add_right, h₁, h₂]
      · intro l B
        rw [Polynomial.monomial_mul_X, Polynomial.monomial_mul_X]
        conv_lhs => rw [map_monomial_left, map_monomial_right]
        conv_rhs => rw [map_monomial_left, map_monomial_right]
        rw [← mul_assoc, ← mul_assoc]
        exact congrArg (fun M ↦ A * M * Bᵀ) (h k l)
  · intro h k l
    have hkl := h (Polynomial.monomial k 1) (Polynomial.monomial l 1)
    simpa [gram_def, Polynomial.monomial_mul_X] using hkl

/-- Shift symmetry for powers of `X` under a Hankel sesquilinear form. -/
theorem IsHankel.pair_mul_X_pow {u : MatrixSesquilinearForm ι K} (hu : u.IsHankel)
    (n : ℕ) (P Q : Polynomial (Matrix ι ι K)) :
    u (P * Polynomial.X ^ n) Q = u P (Q * Polynomial.X ^ n) := by
  induction n generalizing P Q with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ]
    rw [← mul_assoc, (isHankel_iff_mul_X u).mp hu, ih, mul_assoc, ← pow_succ']

/-- Shift symmetry for scalar polynomials under a Hankel sesquilinear form. -/
theorem IsHankel.pair_mul_scalarPoly {u : MatrixSesquilinearForm ι K} (hu : u.IsHankel)
    (f : Polynomial K) (P Q : Polynomial (Matrix ι ι K)) :
    u (P * f.map (Matrix.scalar ι)) Q = u P (Q * f.map (Matrix.scalar ι)) := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro f₁ f₂ h₁ h₂
    rw [Polynomial.map_add, mul_add, mul_add, map_add_left, map_add_right, h₁, h₂]
  · intro n c
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hcomm : ∀ R : Polynomial (Matrix ι ι K),
        R * (Polynomial.C (Matrix.scalar ι c) * Polynomial.X ^ n) =
          c • (R * Polynomial.X ^ n) := by
      intro R
      refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
      have hCX : Polynomial.C (Matrix.scalar ι c) * Polynomial.X ^ n =
          Polynomial.X ^ n * Polynomial.C (Matrix.scalar ι c) := by
        refine AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ ?_
        ext r s
        simp [Polynomial.coeff_C_mul, Matrix.scalar_apply, Matrix.diagonal_mul]
      rw [hCX, ← mul_assoc, Polynomial.coeff_mul_C, AddMonoidAlgebra.coeff_smul_apply,
        Matrix.scalar_apply]
      ext i j
      simp [Matrix.mul_diagonal, mul_comm]
    rw [hcomm P, hcomm Q, map_smul_left, map_smul_right, hu.pair_mul_X_pow]

end MatrixSesquilinearForm

/-! ### Matrices of generalized kernels and induced operators -/

section GeneralizedKernels

/-- A matrix of bivariate scalar linear functionals on `K[x, y]` (a generalized kernel). -/
abbrev GeneralizedKernel (ι K : Type*) [CommRing K] :=
  Matrix ι ι (MvPolynomial (Fin 2) K →ₗ[K] K)

variable {ι K : Type*} [CommRing K]

/-- Canonical `K`-algebra embedding `K[x] → K[x, y]` sending `x` to the first variable. -/
def embedX : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2))

/-- Canonical `K`-algebra embedding `K[y] → K[x, y]` sending `y` to the second variable. -/
def embedY : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
  Polynomial.aeval (MvPolynomial.X (1 : Fin 2))

/-- Defining formula for `embedX`. -/
theorem embedX_def : (embedX (K := K)) = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) := by
  rfl

/-- Defining formula for `embedY`. -/
theorem embedY_def : (embedY (K := K)) = Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) := by
  rfl

@[simp]
theorem embedX_monomial (k : ℕ) (c : K) :
    embedX (Polynomial.monomial k c) = MvPolynomial.C c * MvPolynomial.X 0 ^ k := by
  rw [embedX_def, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

@[simp]
theorem embedY_monomial (l : ℕ) (c : K) :
    embedY (Polynomial.monomial l c) = MvPolynomial.C c * MvPolynomial.X 1 ^ l := by
  rw [embedY_def, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

variable [Fintype ι] [DecidableEq ι]

/-- Matrix sesquilinear form induced by a matrix of bivariate generalized kernels. -/
def ofGeneralizedKernel (u : GeneralizedKernel ι K) : MatrixSesquilinearForm ι K where
  toFun P Q := Matrix.of fun i j ↦
    ∑ a : ι, ∑ b : ι, u a b (embedX (polyEntry P i a) * embedY (polyEntry Q j b))
  map_add_left' P₁ P₂ Q := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, polyEntry_add, map_add, add_mul,
      Finset.sum_add_distrib]
  map_C_mul_left' A P Q := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, polyEntry_mul, polyEntry_C]
    calc
      ∑ a : ι, ∑ b : ι,
          u a b (embedX (∑ r : ι, Polynomial.C (A i r) * polyEntry P r a) *
            embedY (polyEntry Q j b))
        = ∑ a : ι, ∑ b : ι, ∑ r : ι,
            A i r * u a b (embedX (polyEntry P r a) * embedY (polyEntry Q j b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_sum, Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_mul embedX, embedX_def, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
            ← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
      _ = ∑ r : ι, A i r *
            ∑ a : ι, ∑ b : ι,
              u a b (embedX (polyEntry P r a) * embedY (polyEntry Q j b)) := by
          conv_lhs =>
            arg 2
            ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
  map_add_right' P Q₁ Q₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, polyEntry_add, map_add, mul_add,
      Finset.sum_add_distrib]
  map_C_mul_right' P A Q := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, polyEntry_mul,
      polyEntry_C]
    calc
      ∑ a : ι, ∑ b : ι,
          u a b (embedX (polyEntry P i a) *
            embedY (∑ r : ι, Polynomial.C (A j r) * polyEntry Q r b))
        = ∑ a : ι, ∑ b : ι, ∑ r : ι,
            u a b (embedX (polyEntry P i a) * embedY (polyEntry Q r b)) * A j r := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_mul embedY, embedY_def, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
            ← MvPolynomial.smul_eq_C_mul, mul_smul_comm, LinearMap.map_smul, smul_eq_mul,
            mul_comm]
      _ = ∑ r : ι,
            (∑ a : ι, ∑ b : ι,
              u a b (embedX (polyEntry P i a) * embedY (polyEntry Q r b))) * A j r := by
          conv_lhs =>
            arg 2
            ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]

/-- Entrywise evaluation formula for `ofGeneralizedKernel`. -/
theorem ofGeneralizedKernel_apply (u : GeneralizedKernel ι K)
    (P Q : Polynomial (Matrix ι ι K)) (i j : ι) :
    ofGeneralizedKernel u P Q i j =
      ∑ a : ι, ∑ b : ι, u a b (embedX (polyEntry P i a) * embedY (polyEntry Q j b)) := by
  rfl

/-- Gram matrix of the sesquilinear form induced by a generalized kernel. -/
@[simp]
theorem gram_ofGeneralizedKernel (u : GeneralizedKernel ι K) (k l : ℕ) (i j : ι) :
    (ofGeneralizedKernel u).gram k l i j =
      u i j (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ l) := by
  rw [MatrixSesquilinearForm.gram_def, ofGeneralizedKernel_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Ne.symm hbj]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hai]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

/-- Matrix of bivariate generalized kernels extracted from a matrix sesquilinear form. -/
def toGeneralizedKernel (u : MatrixSesquilinearForm ι K) : GeneralizedKernel ι K :=
  Matrix.of fun a b ↦
    { toFun := fun f ↦ ∑ d ∈ f.support, f.coeff d * u.gram (d 0) (d 1) a b
      map_add' := fun f g ↦ by
        classical
        have h1 : f.support ⊆ f.support ∪ g.support := Finset.subset_union_left
        have h2 : g.support ⊆ f.support ∪ g.support := Finset.subset_union_right
        have h3 : (f + g).support ⊆ f.support ∪ g.support := Finsupp.support_add
        rw [Finset.sum_subset h3 (fun d _ hd ↦ by
              have h0 : (f + g).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
              rw [h0, zero_mul]),
          Finset.sum_subset h1 (fun d _ hd ↦ by
              have h0 : f.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
              rw [h0, zero_mul]),
          Finset.sum_subset h2 (fun d _ hd ↦ by
              have h0 : g.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
              rw [h0, zero_mul]),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        classical
        have hsub : (c • f).support ⊆ f.support := by
          intro d hd
          rw [MvPolynomial.mem_support_iff] at hd ⊢
          intro h0
          apply hd
          simp [h0]
        rw [Finset.sum_subset hsub (fun d _ hd ↦ by
              have h0 : (c • f).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
              rw [h0, zero_mul]),
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc] }

/-- Evaluation formula for `toGeneralizedKernel`. -/
theorem toGeneralizedKernel_apply (u : MatrixSesquilinearForm ι K) (a b : ι)
    (f : MvPolynomial (Fin 2) K) :
    toGeneralizedKernel u a b f = ∑ d ∈ f.support, f.coeff d * u.gram (d 0) (d 1) a b := by
  rfl

private theorem mvMonomial_eq_X_pow (d : Fin 2 →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) =
      MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two]

@[simp]
theorem toGeneralizedKernel_monomial (u : MatrixSesquilinearForm ι K) (a b : ι) (k l : ℕ) :
    toGeneralizedKernel u a b
      (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ l) = u.gram k l a b := by
  classical
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 l
  have hd0 : d 0 = k := by simp [d]
  have hd1 : d 1 = l := by simp [d]
  have hm : MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ l =
      MvPolynomial.monomial d (1 : K) := by
    rw [mvMonomial_eq_X_pow, hd0, hd1]
  rw [hm, toGeneralizedKernel_apply]
  by_cases h1 : (1 : K) = 0
  · have : Subsingleton K := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul, hd0, hd1]

/-- Passing to a generalized kernel and back recovers the original matrix sesquilinear form. -/
@[simp]
theorem ofGeneralizedKernel_toGeneralizedKernel (u : MatrixSesquilinearForm ι K) :
    ofGeneralizedKernel (toGeneralizedKernel u) = u := by
  ext k l i j
  simp

/-- Passing to a matrix sesquilinear form and back recovers the original generalized kernel. -/
@[simp]
theorem toGeneralizedKernel_ofGeneralizedKernel (u : GeneralizedKernel ι K) :
    toGeneralizedKernel (ofGeneralizedKernel u) = u := by
  refine Matrix.ext fun a b ↦ LinearMap.ext fun f ↦ ?_
  rw [toGeneralizedKernel_apply]
  conv_rhs => rw [f.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [gram_ofGeneralizedKernel, ← mvMonomial_eq_X_pow]
  have hsmul : MvPolynomial.monomial d (f.coeff d) =
      f.coeff d • MvPolynomial.monomial d (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, LinearMap.map_smul, smul_eq_mul]

/-- The right-transpose `Matrix ι ι K`-linear operator `Q ↦ (P ↦ u P Q)` induced by a matrix
sesquilinear form. -/
def inducedOp (u : MatrixSesquilinearForm ι K) (Q : Polynomial (Matrix ι ι K)) :
    Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K where
  toFun P := u P Q
  map_add' P₁ P₂ := u.map_add_left P₁ P₂ Q
  map_smul' A P := by
    rw [Polynomial.smul_eq_C_mul, u.map_C_mul_left, RingHom.id_apply, smul_eq_mul]

@[simp]
theorem inducedOp_apply (u : MatrixSesquilinearForm ι K) (P Q : Polynomial (Matrix ι ι K)) :
    inducedOp u Q P = u P Q := by
  rfl

@[simp]
theorem inducedOp_zero (u : MatrixSesquilinearForm ι K) :
    inducedOp u 0 = 0 := by
  refine LinearMap.ext fun P ↦ ?_
  simp

@[simp]
theorem inducedOp_add (u : MatrixSesquilinearForm ι K) (Q₁ Q₂ : Polynomial (Matrix ι ι K)) :
    inducedOp u (Q₁ + Q₂) = inducedOp u Q₁ + inducedOp u Q₂ := by
  refine LinearMap.ext fun P ↦ ?_
  simp

@[simp]
theorem inducedOp_sub (u : MatrixSesquilinearForm ι K) (Q₁ Q₂ : Polynomial (Matrix ι ι K)) :
    inducedOp u (Q₁ - Q₂) = inducedOp u Q₁ - inducedOp u Q₂ := by
  refine LinearMap.ext fun P ↦ ?_
  simp

@[simp]
theorem inducedOp_neg (u : MatrixSesquilinearForm ι K) (Q : Polynomial (Matrix ι ι K)) :
    inducedOp u (-Q) = -inducedOp u Q := by
  refine LinearMap.ext fun P ↦ ?_
  simp

@[simp]
theorem inducedOp_C_mul (u : MatrixSesquilinearForm ι K) (A : Matrix ι ι K)
    (Q : Polynomial (Matrix ι ι K)) :
    inducedOp u (Polynomial.C A * Q) = rightMulFunctional (inducedOp u Q) Aᵀ := by
  refine LinearMap.ext fun P ↦ ?_
  simp

end GeneralizedKernels

end MatrixBiorthogonal
