module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import PaperLib.LinearAlgebra.DirectSum.Basis
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic

import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Positive Self-Dual Hopf Algebras

Zelevinsky's positive self-dual Hopf algebras (PSH algebras) over `ℤ`, their canonical
orthonormal bilinear form, self-duality adjointness between multiplication and comultiplication,
degree-zero unit characterization, and concrete positive and negative witnesses.

Every declaration in this module is proved under standard Lean axioms.

## Main definitions

- `HopfAlgebra.pshInner`: the canonical positive-definite symmetric `ℤ`-bilinear form making a
  basis `σ` orthonormal.
- `HopfAlgebra.pshTensorInner`: the induced tensor-square bilinear form on `A ⊗[ℤ] A`.
- `HopfAlgebra.IsPositiveSelfDual`: Zelevinsky's positive self-dual Hopf algebra predicate
  structure on a connected `ℕ`-graded `ℤ`-Hopf algebra equipped with a homogeneous `ℤ`-basis `σ`.
  (Abstract `[Ring A] [HopfAlgebra ℤ A]` callers can bind `let _ : Module ℤ A := Algebra.toModule`
  to avoid `ℤ`-module diamonds, matching `Bialgebra.IsConnectedGraded ℤ 𝒜`; concrete carriers such
  as `TauCeti.SymmetricFunction ℤ` and `Polynomial ℤ` need no extra binding.)
- `HopfAlgebra.pshStructConst`: the multiplication structure constants `c_{i, j}^k` in the basis
  `σ`.
- `HopfAlgebra.symmetricFunctionGrade`, `HopfAlgebra.symmetricFunctionSchurBasis`: the standard
  grading and Schur basis on `TauCeti.SymmetricFunction ℤ`.

## Main results

- `HopfAlgebra.pshInner_self_nonneg`, `HopfAlgebra.pshInner_self_eq_zero_iff`,
  `HopfAlgebra.eq_zero_of_forall_pshInner_eq_zero`: positive definiteness and nondegeneracy of
  `pshInner`.
- `HopfAlgebra.pshTensorInner_tmul`: factorization of `pshTensorInner` on pure tensors.
- `HopfAlgebra.pshStructConst_eq_zero_of_deg_ne`, `HopfAlgebra.pshInner_eq_zero_of_deg_ne`:
  degree homogeneity of structure constants and orthogonality of distinct graded pieces.
- `HopfAlgebra.pshInner_mul_eq_tensor_comul`: self-duality adjointness
  `⟪x * y, z⟫ = ⟪x ⊗ y, Δ(z)⟫`.
- `HopfAlgebra.exists_unique_deg_zero_basis`, `HopfAlgebra.exists_basis_eq_one`,
  `HopfAlgebra.pshInner_one_eq_counit`: uniqueness of the degree-`0` basis element, its equality
  with `1`, and the counit identity `⟪1, x⟫ = ε(x)`.
- `HopfAlgebra.symmetricFunction_int_isPositiveSelfDual`: concrete non-degenerate positive
  witness on `TauCeti.SymmetricFunction ℤ` with the Schur basis.
- `HopfAlgebra.not_isPositiveSelfDual_polynomial_int`: concrete negative witness showing that
  `Polynomial ℤ` with its monomial basis fails self-duality at degree `2`.
-/

public section

open scoped DirectSum TensorProduct

namespace HopfAlgebra

/-! ### Canonical Basis Inner Product and Tensor Inner Product -/

section BasisInner

variable {A ι : Type*} [AddCommMonoid A] [Module ℤ A] (σ : Module.Basis ι ℤ A)

/-- The canonical symmetric `ℤ`-bilinear form on a free `ℤ`-module `A` for which the basis `σ`
is orthonormal. -/
noncomputable def pshInner : LinearMap.BilinForm ℤ A :=
  @Module.Basis.toDual ℤ A ι _ _ _ (Classical.decEq ι) σ

/-- Definitional expansion of `HopfAlgebra.pshInner` as `Module.Basis.toDual`. -/
theorem pshInner_def :
    pshInner σ = @Module.Basis.toDual ℤ A ι _ _ _ (Classical.decEq ι) σ := by rfl

/-- Evaluation of `HopfAlgebra.pshInner` against a basis vector on the right. -/
theorem pshInner_apply_basis_right (x : A) (j : ι) :
    pshInner σ x (σ j) = σ.repr x j := by
  let _ := Classical.decEq ι
  rw [pshInner_def]
  exact σ.toDual_apply_left x j

/-- Evaluation of `HopfAlgebra.pshInner` against a basis vector on the left. -/
theorem pshInner_apply_basis_left (i : ι) (y : A) :
    pshInner σ (σ i) y = σ.repr y i := by
  let _ := Classical.decEq ι
  rw [pshInner_def]
  exact σ.toDual_apply_right i y

/-- Orthonormality of the basis `σ` with respect to `HopfAlgebra.pshInner`. -/
@[simp]
theorem pshInner_basis [DecidableEq ι] (i j : ι) :
    pshInner σ (σ i) (σ j) = if i = j then 1 else 0 := by
  rw [pshInner_apply_basis_right, σ.repr_self, Finsupp.single_apply]

/-- Coordinate sum formula for `HopfAlgebra.pshInner`. -/
theorem pshInner_apply (x y : A) :
    pshInner σ x y = (σ.repr x).sum fun i c ↦ c * σ.repr y i := by
  conv_lhs => rw [← σ.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, pshInner_apply_basis_left, smul_eq_mul]

/-- Symmetry of `HopfAlgebra.pshInner`. -/
theorem pshInner_comm (x y : A) : pshInner σ x y = pshInner σ y x := by
  have h : pshInner σ = (pshInner σ).flip :=
    σ.ext fun i ↦ σ.ext fun j ↦ by
      classical
      simp [pshInner_basis, eq_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Positive semi-definiteness of `HopfAlgebra.pshInner`. -/
theorem pshInner_self_nonneg (x : A) : 0 ≤ pshInner σ x x := by
  rw [pshInner_apply]
  exact Finsupp.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Positive definiteness of `HopfAlgebra.pshInner`: `⟪x, x⟫ = 0` iff `x = 0`. -/
theorem pshInner_self_eq_zero_iff (x : A) : pshInner σ x x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rw [pshInner_apply, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at h
  refine σ.ext_elem fun i ↦ ?_
  rw [map_zero, Finsupp.zero_apply]
  by_cases hi : i ∈ (σ.repr x).support
  · exact mul_self_eq_zero.mp (h i hi)
  · exact Finsupp.notMem_support_iff.mp hi

/-- Nondegeneracy of `HopfAlgebra.pshInner`. -/
theorem eq_zero_of_forall_pshInner_eq_zero {x : A} (h : ∀ y, pshInner σ x y = 0) : x = 0 :=
  (pshInner_self_eq_zero_iff σ x).mp (h x)

/-- The canonical tensor-square `ℤ`-bilinear form on `A ⊗[ℤ] A` making the product basis
`σ.tensorProduct σ` orthonormal. -/
noncomputable def pshTensorInner : LinearMap.BilinForm ℤ (A ⊗[ℤ] A) :=
  pshInner (σ.tensorProduct σ)

/-- Definitional expansion of `HopfAlgebra.pshTensorInner`. -/
theorem pshTensorInner_def :
    pshTensorInner σ = pshInner (σ.tensorProduct σ) := by rfl

private lemma pshTensorInner_basis_tmul (i j : ι) (x₂ y₂ : A) :
    pshTensorInner σ (σ i ⊗ₜ[ℤ] σ j) (x₂ ⊗ₜ[ℤ] y₂) =
      pshInner σ (σ i) x₂ * pshInner σ (σ j) y₂ := by
  rw [pshTensorInner_def, ← Module.Basis.tensorProduct_apply, pshInner_apply_basis_left,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm,
    pshInner_apply_basis_left, pshInner_apply_basis_left]

/-- Factorization of `HopfAlgebra.pshTensorInner` on pure tensors. -/
theorem pshTensorInner_tmul (x₁ x₂ y₁ y₂ : A) :
    pshTensorInner σ (x₁ ⊗ₜ[ℤ] y₁) (x₂ ⊗ₜ[ℤ] y₂) =
      pshInner σ x₁ x₂ * pshInner σ y₁ y₂ := by
  conv_lhs => rw [← σ.linearCombination_repr x₁, ← σ.linearCombination_repr y₁]
  conv_rhs => rw [← σ.linearCombination_repr x₁, ← σ.linearCombination_repr y₁]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pshTensorInner_basis_tmul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end BasisInner

/-! ### Positive Self-Dual Hopf Algebras and Structure Constants -/

section PositiveSelfDual

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- Zelevinsky's positive self-dual Hopf algebra (PSH algebra) predicate structure on a connected
`ℕ`-graded `ℤ`-Hopf algebra `(A, 𝒜)` equipped with a homogeneous `ℤ`-basis `σ` of degree function
`deg`. -/
structure IsPositiveSelfDual {A : Type*} [Ring A] [HopfAlgebra ℤ A]
    (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {ι : Type*} (σ : Module.Basis ι ℤ A) (deg : ι → ℕ) : Prop where
  /-- Every basis vector `σ i` lies in the homogeneous piece `𝒜 (deg i)`. -/
  mem_grade : ∀ i : ι, σ i ∈ 𝒜 (deg i)
  /-- Self-duality: comultiplication and multiplication share the same structure constants. -/
  selfDual : ∀ i j k : ι,
    (σ.tensorProduct σ).repr (Coalgebra.comul (R := ℤ) (σ k)) (i, j) = σ.repr (σ i * σ j) k
  /-- Positivity: every multiplication structure constant is nonnegative. -/
  nonneg : ∀ i j k : ι, 0 ≤ σ.repr (σ i * σ j) k

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- Three-condition characterization of `HopfAlgebra.IsPositiveSelfDual`. -/
@[grind =]
theorem isPositiveSelfDual_iff {A : Type*} [Ring A] [HopfAlgebra ℤ A]
    (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {ι : Type*} (σ : Module.Basis ι ℤ A) (deg : ι → ℕ) :
    IsPositiveSelfDual 𝒜 σ deg ↔
      (∀ i : ι, σ i ∈ 𝒜 (deg i)) ∧
      (∀ i j k : ι,
        (σ.tensorProduct σ).repr (Coalgebra.comul (R := ℤ) (σ k)) (i, j) =
          σ.repr (σ i * σ j) k) ∧
      (∀ i j k : ι, 0 ≤ σ.repr (σ i * σ j) k) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Multiplication structure constant `c_{i, j}^k` of an algebra in the `ℤ`-basis `σ`. -/
noncomputable def pshStructConst {A ι : Type*} [Semiring A] [Algebra ℤ A]
    (σ : Module.Basis ι ℤ A) (i j k : ι) : ℤ :=
  σ.repr (σ i * σ j) k

/-- Definitional expansion of `HopfAlgebra.pshStructConst`. -/
theorem pshStructConst_def {A ι : Type*} [Semiring A] [Algebra ℤ A]
    (σ : Module.Basis ι ℤ A) (i j k : ι) :
    pshStructConst σ i j k = σ.repr (σ i * σ j) k := by rfl

/-- Expression of `HopfAlgebra.pshStructConst` via `HopfAlgebra.pshInner`. -/
theorem pshStructConst_eq_pshInner {A ι : Type*} [Semiring A] [Algebra ℤ A]
    (σ : Module.Basis ι ℤ A) (i j k : ι) :
    pshStructConst σ i j k = pshInner σ (σ i * σ j) (σ k) := by
  rw [pshStructConst_def, pshInner_apply_basis_right]

private lemma one_ne_zero_of_bialgebra {A : Type*} [Semiring A] [Bialgebra ℤ A] :
    (1 : A) ≠ 0 := fun h ↦ by
  have hc := congrArg (Coalgebra.counit (R := ℤ)) h
  simp at hc

section API

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- Nonnegativity of structure constants in a PSH algebra. -/
theorem pshStructConst_nonneg {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    (i j k : ι) : 0 ≤ pshStructConst σ i j k :=
  hpsh.nonneg i j k

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- In a PSH algebra, the multiplication structure constants coincide with the comultiplication
structure constants. -/
theorem pshStructConst_eq_comul_repr {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    (i j k : ι) :
    pshStructConst σ i j k =
      (σ.tensorProduct σ).repr (Coalgebra.comul (R := ℤ) (σ k)) (i, j) :=
  (hpsh.selfDual i j k).symm

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
private lemma repr_eq_zero_of_mem_grade_of_ne {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    {m : ℕ} {x : A} (hx : x ∈ 𝒜 m) {i : ι} (hdeg : deg i ≠ m) : σ.repr x i = 0 := by
  classical
  let proj : A →ₗ[ℤ] A :=
    (𝒜 (deg i)).subtype ∘ₗ DirectSum.component ℤ ℕ (fun n ↦ 𝒜 n) (deg i) ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hproj_x : proj x = 0 := by
    change ((DirectSum.decompose 𝒜 x (deg i) : 𝒜 (deg i)) : A) = 0
    rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.of_eq_of_ne _ _ _ hdeg]
    rfl
  have hproj_basis : ∀ j : ι, proj (σ j) = if deg j = deg i then σ j else 0 := fun j ↦ by
    change ((DirectSum.decompose 𝒜 (σ j) (deg i) : 𝒜 (deg i)) : A) = _
    rw [DirectSum.decompose_of_mem 𝒜 (hpsh.mem_grade j)]
    by_cases hji : deg j = deg i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      have heq : ∀ (a b : ℕ) (hab : a = b) (v : 𝒜 a),
          ((DirectSum.of (fun n ↦ 𝒜 n) a v b : 𝒜 b) : A) = (v : A) := by
        rintro a _ rfl v; simp
      exact heq (deg j) (deg i) hji ⟨σ j, hpsh.mem_grade j⟩
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji), ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      rfl
  have hcoe : (0 : A) = ∑ j ∈ (σ.repr x).support,
      (σ.repr x j) • (if deg j = deg i then σ j else 0) := by
    conv_lhs => rw [← hproj_x, ← σ.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hproj_basis]
  have hrepr := congrArg (σ.coord i) hcoe
  simp only [map_zero, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] at hrepr
  have hterm : ∀ j ∈ (σ.repr x).support,
      σ.repr x j * σ.repr (if deg j = deg i then σ j else 0) i =
        if j = i then σ.repr x i else 0 := fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · split_ifs with hd
      · simp [σ.repr_self, hji]
      · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hrepr
  split_ifs at hrepr with hi
  · exact hrepr.symm
  · exact Finsupp.notMem_support_iff.mp hi

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- Structure constants vanish whenever `deg i + deg j ≠ deg k`. -/
theorem pshStructConst_eq_zero_of_deg_ne {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    {i j k : ι} (h : deg i + deg j ≠ deg k) :
    pshStructConst σ i j k = 0 := by
  have hmem : σ i * σ j ∈ 𝒜 (deg i + deg j) :=
    SetLike.mul_mem_graded (hpsh.mem_grade i) (hpsh.mem_grade j)
  exact repr_eq_zero_of_mem_grade_of_ne hpsh hmem (Ne.symm h)

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- Homogeneous pieces of distinct degrees are orthogonal under `HopfAlgebra.pshInner`. -/
theorem pshInner_eq_zero_of_deg_ne {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    {m n : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 n)
    (hmn : m ≠ n) : pshInner σ x y = 0 := by
  rw [pshInner_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases him : deg i = m
  · have hyn : σ.repr y i = 0 :=
      repr_eq_zero_of_mem_grade_of_ne hpsh hy (him.symm ▸ hmn)
    rw [hyn, mul_zero]
  · have hxm : σ.repr x i = 0 :=
      repr_eq_zero_of_mem_grade_of_ne hpsh hx him
    rw [hxm, zero_mul]

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- **Self-duality adjointness**: multiplication and comultiplication are adjoint with respect to
`HopfAlgebra.pshInner` and `HopfAlgebra.pshTensorInner`. -/
theorem pshInner_mul_eq_tensor_comul {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    (x y z : A) :
    pshInner σ (x * y) z =
      pshTensorInner σ (x ⊗ₜ[ℤ] y) (Coalgebra.comul (R := ℤ) z) := by
  have hbasis : ∀ i j k : ι,
      pshInner σ (σ i * σ j) (σ k) =
        pshTensorInner σ (σ i ⊗ₜ[ℤ] σ j) (Coalgebra.comul (R := ℤ) (σ k)) := fun i j k ↦ by
    rw [pshInner_apply_basis_right, pshTensorInner_def, ← Module.Basis.tensorProduct_apply,
      pshInner_apply_basis_left, hpsh.selfDual]
  conv_lhs =>
    rw [← σ.linearCombination_repr x, ← σ.linearCombination_repr y, ← σ.linearCombination_repr z]
  conv_rhs =>
    rw [← σ.linearCombination_repr x, ← σ.linearCombination_repr y, ← σ.linearCombination_repr z]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis]

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
private lemma deg_zero_eq_of_deg_zero {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    {i j : ι} (hi : deg i = 0) (hj : deg j = 0) : i = j := by
  obtain ⟨ci, hci⟩ := Bialgebra.IsConnectedGraded.grade_zero_le_range (R := ℤ) (ℬ := 𝒜)
    (hi ▸ hpsh.mem_grade i)
  obtain ⟨cj, hcj⟩ := Bialgebra.IsConnectedGraded.grade_zero_le_range (R := ℤ) (ℬ := 𝒜)
    (hj ▸ hpsh.mem_grade j)
  have hlin : cj • σ i = ci • σ j := by
    rw [← hci, ← hcj, Algebra.linearMap_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul,
      mul_comm cj ci]
  have hrepr := congrArg (fun a : A ↦ σ.repr a j) hlin
  have hci0 : ci ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hci
    exact σ.ne_zero i hci.symm
  by_contra hij
  classical
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, σ.repr_self, Finsupp.single_apply,
    hij, ↓reduceIte, smul_eq_mul, mul_zero, mul_one] at hrepr
  exact hci0 hrepr.symm

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- In a PSH algebra, there is a unique basis element of degree `0`. -/
theorem exists_unique_deg_zero_basis {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg) :
    ∃! i₀ : ι, deg i₀ = 0 := by
  have h1mem : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  have hsupp : (σ.repr (1 : A)).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact one_ne_zero_of_bialgebra (A := A) (σ.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := hsupp
  have hdeg0 : deg i₀ = 0 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hi₀
      (repr_eq_zero_of_mem_grade_of_ne hpsh h1mem hne)
  exact ⟨i₀, hdeg0, fun j hj ↦ deg_zero_eq_of_deg_zero hpsh hj hdeg0⟩

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- In a PSH algebra, the unit `1` is the unique basis element of degree `0`. -/
theorem exists_basis_eq_one {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg) :
    ∃ i₀ : ι, deg i₀ = 0 ∧ σ i₀ = 1 := by
  obtain ⟨i₀, hdeg0, huniq⟩ := exists_unique_deg_zero_basis hpsh
  have h1mem : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  have h1eq : (1 : A) = (σ.repr 1 i₀) • σ i₀ := by
    conv_lhs => rw [← σ.linearCombination_repr (1 : A)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : (σ.repr (1 : A)).support ⊆ {i₀} := fun j hj ↦ by
      rw [Finset.mem_singleton]
      refine huniq j ?_
      by_contra hne
      exact Finsupp.mem_support_iff.mp hj
        (repr_eq_zero_of_mem_grade_of_ne hpsh h1mem hne)
    rw [Finset.sum_subset hsub (fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, Algebra.smul_def, map_zero, zero_mul]),
      Finset.sum_singleton]
  obtain ⟨c, hc⟩ := Bialgebra.IsConnectedGraded.grade_zero_le_range (R := ℤ) (ℬ := 𝒜)
    (hdeg0 ▸ hpsh.mem_grade i₀)
  have hσeq : σ i₀ = c • (1 : A) := by
    rw [← hc, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  have hcd : c * σ.repr 1 i₀ = 1 := by
    have hmul : σ i₀ = (c * σ.repr 1 i₀) • σ i₀ := by
      conv_lhs => rw [hσeq, h1eq, smul_smul]
    have hrepr := congrArg (fun a : A ↦ σ.repr a i₀) hmul
    simp only [σ.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_one] at hrepr
    exact hrepr.symm
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hcd with ⟨rfl, _⟩ | ⟨rfl, hd⟩
  · exact ⟨i₀, hdeg0, by simpa using hσeq⟩
  · exfalso
    have hsq : σ i₀ * σ i₀ = (-1 : ℤ) • σ i₀ := by
      rw [hσeq, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_one]
    have hnn := hpsh.nonneg i₀ i₀ i₀
    rw [hsq, map_smul, Finsupp.coe_smul, Pi.smul_apply, σ.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hnn
    omega

attribute [-instance] AddCommGroup.toIntModule in
attribute [-instance] instMulActionIntOfSubtractionMonoid ZSMul.toSMul in
/-- In a PSH algebra, pairing against `1` under `HopfAlgebra.pshInner` recovers the counit. -/
theorem pshInner_one_eq_counit {A ι : Type*} [Ring A] [HopfAlgebra ℤ A]
    {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜] [Bialgebra.IsConnectedGraded ℤ 𝒜]
    {σ : Module.Basis ι ℤ A} {deg : ι → ℕ} (hpsh : IsPositiveSelfDual 𝒜 σ deg)
    (x : A) :
    pshInner σ 1 x = Coalgebra.counit (R := ℤ) x := by
  obtain ⟨i₀, hdeg0, hσ1⟩ := exists_basis_eq_one hpsh
  have hlin : pshInner σ 1 = Coalgebra.counit (R := ℤ) := σ.ext fun i ↦ by
    classical
    by_cases hi : i = i₀
    · subst hi
      rw [← hσ1, pshInner_basis, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hσ1, Bialgebra.counit_one]
    · have hpos : 1 ≤ deg i := by
        have hne0 : deg i ≠ 0 := fun h0 ↦ hi (deg_zero_eq_of_deg_zero hpsh h0 hdeg0)
        omega
      rw [← hσ1, pshInner_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hi),
        Bialgebra.IsConnectedGraded.counit_eq_zero_of_mem_pos (R := ℤ) (ℬ := 𝒜) hpos
          (hpsh.mem_grade i)]
  exact LinearMap.congr_fun hlin x

end API

end PositiveSelfDual

/-! ### Concrete Positive Witness: Symmetric Functions with the Schur Basis -/

section SymmetricFunctionWitness

/-- The degree-`n` homogeneous submodule of `TauCeti.SymmetricFunction ℤ`. -/
noncomputable def symmetricFunctionGrade (n : ℕ) :
    Submodule ℤ (TauCeti.SymmetricFunction ℤ) :=
  LinearMap.range (DirectSum.lof ℤ ℕ (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k) n)

/-- Definitional expansion of `HopfAlgebra.symmetricFunctionGrade`. -/
theorem symmetricFunctionGrade_def (n : ℕ) :
    symmetricFunctionGrade n =
      LinearMap.range (DirectSum.lof ℤ ℕ (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k) n) := by
  rfl

/-- The Schur `ℤ`-basis on `TauCeti.SymmetricFunction ℤ`, indexed by `Σ n : ℕ, n.Partition`. -/
noncomputable def symmetricFunctionSchurBasis :
    Module.Basis (Σ n : ℕ, n.Partition) ℤ (TauCeti.SymmetricFunction ℤ) :=
  DirectSum.basis fun n ↦ TauCeti.stableSchurBasis ℤ n

/-- Definitional expansion of `HopfAlgebra.symmetricFunctionSchurBasis`. -/
theorem symmetricFunctionSchurBasis_def :
    symmetricFunctionSchurBasis = DirectSum.basis fun n ↦ TauCeti.stableSchurBasis ℤ n := by
  rfl

/-- Evaluation of `HopfAlgebra.symmetricFunctionSchurBasis` at a degree-partition pair. -/
@[simp]
theorem symmetricFunctionSchurBasis_apply (p : Σ n : ℕ, n.Partition) :
    symmetricFunctionSchurBasis p =
      DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k) p.1
        (TauCeti.stableSchur ℤ p.2) := by
  rw [symmetricFunctionSchurBasis_def, DirectSum.basis_apply, DirectSum.lof_eq_of,
    TauCeti.stableSchurBasis_apply]

/-- Membership characterization for `HopfAlgebra.symmetricFunctionGrade`. -/
theorem mem_symmetricFunctionGrade_iff (n : ℕ) (x : TauCeti.SymmetricFunction ℤ) :
    x ∈ symmetricFunctionGrade n ↔
      ∃ f : TauCeti.stableSymmetricSubmodule ℤ n,
        DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k) n f = x := by
  rw [symmetricFunctionGrade_def, LinearMap.mem_range]
  simp only [DirectSum.lof_eq_of]

/-- Internal direct-sum decomposition of `TauCeti.SymmetricFunction ℤ` by degree. -/
theorem symmetricFunctionGrade_isInternal :
    DirectSum.IsInternal symmetricFunctionGrade := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxne
    rcases (mem_symmetricFunctionGrade_iff i x).mp hxi with ⟨f, rfl⟩
    have hle : (⨆ j ≠ i, symmetricFunctionGrade j) ≤
        LinearMap.ker (DirectSum.component ℤ ℕ
          (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k) i) := by
      refine iSup₂_le fun j hji y hy ↦ ?_
      rcases (mem_symmetricFunctionGrade_iff j y).mp hy with ⟨g, rfl⟩
      rw [LinearMap.mem_ker, ← DirectSum.lof_eq_of (R := ℤ), DirectSum.component.of]
      simp [hji]
    have h0 := LinearMap.mem_ker.mp (hle hxne)
    rw [← DirectSum.lof_eq_of (R := ℤ), DirectSum.component.of] at h0
    simp only [↓reduceDIte] at h0
    rw [h0, map_zero]
  · rw [eq_top_iff]
    intro x _
    clear ‹_›
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of n f =>
      exact Submodule.mem_iSup_of_mem n ((mem_symmetricFunctionGrade_iff n _).mpr ⟨f, rfl⟩)
    | add x y hx hy => exact add_mem hx hy

/-- The canonical `ℕ`-grading makes `TauCeti.SymmetricFunction ℤ` a graded `ℤ`-algebra. -/
noncomputable scoped instance instGradedAlgebraSymmetricFunctionGrade :
    GradedAlgebra symmetricFunctionGrade :=
  let _ : SetLike.GradedMonoid symmetricFunctionGrade :=
    { one_mem := (mem_symmetricFunctionGrade_iff 0 1).mpr
        ⟨TauCeti.stableSymmetricOne ℤ, TauCeti.SymmetricFunction.of_stableSymmetricOne⟩
      mul_mem := fun i j x y hx hy ↦ by
        rcases (mem_symmetricFunctionGrade_iff i x).mp hx with ⟨f, rfl⟩
        rcases (mem_symmetricFunctionGrade_iff j y).mp hy with ⟨g, rfl⟩
        refine (mem_symmetricFunctionGrade_iff (i + j) _).mpr
          ⟨TauCeti.stableSymmetricMul ℤ i j f g, ?_⟩
        rw [DirectSum.of_mul_of (A := fun k ↦ ↥(TauCeti.stableSymmetricSubmodule ℤ k)) f g,
          TauCeti.gMul_mul_stableSymmetricSubmodule] }
  symmetricFunctionGrade_isInternal.gradedAlgebra

/-- `TauCeti.SymmetricFunction ℤ` is a connected `ℕ`-graded `ℤ`-bialgebra with respect to
`HopfAlgebra.symmetricFunctionGrade`. -/
scoped instance instIsConnectedGradedSymmetricFunctionGrade :
    Bialgebra.IsConnectedGraded ℤ symmetricFunctionGrade where
  grade_zero_le_range := by
    rintro x hx
    rcases (mem_symmetricFunctionGrade_iff 0 x).mp hx with ⟨f, rfl⟩
    let p0 : (0 : ℕ).Partition := Nat.Partition.indiscrete 0
    have hf : f = (TauCeti.stableSchurBasis ℤ 0).repr f p0 • TauCeti.stableSymmetricOne ℤ := by
      conv_lhs => rw [← (TauCeti.stableSchurBasis ℤ 0).sum_repr f]
      rw [Fintype.sum_eq_single p0 (fun q hq ↦ absurd (Subsingleton.elim q p0) hq),
        TauCeti.stableSchurBasis_apply, TauCeti.stableSchur_partition_zero]
    refine ⟨(TauCeti.stableSchurBasis ℤ 0).repr f p0, ?_⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      ← TauCeti.SymmetricFunction.of_stableSymmetricOne, ← DirectSum.of_smul, ← hf]
  counit_eq_zero_of_mem_pos := by
    rintro n hn x hx
    rcases (mem_symmetricFunctionGrade_iff n x).mp hx with ⟨f, rfl⟩
    exact TauCeti.SymmetricFunction.counit_of_ne_zero (R := ℤ) (n := n) (by omega) f
  comul_mem_antidiagonal := by
    rintro n x hx
    rcases (mem_symmetricFunctionGrade_iff n x).mp hx with ⟨f, rfl⟩
    have hrepr : DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k) n f =
        ∑ lam : n.Partition, (TauCeti.stableSchurBasis ℤ n).repr f lam •
          DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k) n
            (TauCeti.stableSchur ℤ lam) := by
      conv_lhs => rw [← (TauCeti.stableSchurBasis ℤ n).sum_repr f]
      simp only [map_sum, DirectSum.of_smul, TauCeti.stableSchurBasis_apply]
    rw [hrepr, map_sum]
    refine sum_mem fun lam _ ↦ ?_
    rw [map_smul, TauCeti.SymmetricFunction.comul_of_stableSchur]
    refine Submodule.smul_mem _ _ (sum_mem fun mu hmu ↦ ?_)
    have hle : mu ≤ YoungDiagram.ofPartition lam := YoungDiagram.mem_subdiagrams.mp hmu
    have hcard : (YoungDiagram.ofPartition lam).card = n := YoungDiagram.card_ofPartition lam
    have hmule : mu.card ≤ n :=
      hcard ▸ Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
    have hmem_anti : (mu.card, n - mu.card) ∈ Finset.antidiagonal n := by
      rw [Finset.mem_antidiagonal]; omega
    refine IsConcreteLE.le_iff.mp (Finset.single_le_sum
      (f := fun ij : ℕ × ℕ ↦ LinearMap.range
        (TensorProduct.map (symmetricFunctionGrade ij.1).subtype
          (symmetricFunctionGrade ij.2).subtype))
      (fun _ _ ↦ zero_le) hmem_anti) ?_
    have hsub_eq : (YoungDiagram.ofPartition lam).card - mu.card = n - mu.card :=
      congrArg (· - mu.card) hcard
    have hmem_skew : DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule ℤ k)
        ((YoungDiagram.ofPartition lam).card - mu.card)
        (TauCeti.stableSkewSchur ℤ mu (YoungDiagram.ofPartition lam)) ∈
        symmetricFunctionGrade (n - mu.card) := by
      rw [← hsub_eq]
      exact (mem_symmetricFunctionGrade_iff _ _).mpr ⟨_, rfl⟩
    refine ⟨⟨DirectSum.of _ mu.card (TauCeti.stableSchur ℤ (TauCeti.shapePartition mu)),
        (mem_symmetricFunctionGrade_iff _ _).mpr ⟨_, rfl⟩⟩ ⊗ₜ[ℤ]
      ⟨DirectSum.of _ ((YoungDiagram.ofPartition lam).card - mu.card)
          (TauCeti.stableSkewSchur ℤ mu (YoungDiagram.ofPartition lam)),
        hmem_skew⟩, rfl⟩

private lemma stableSymmetricMul_stableSchur {m n : ℕ} (lam : m.Partition) (mu : n.Partition) :
    TauCeti.stableSymmetricMul ℤ m n (TauCeti.stableSchur ℤ lam) (TauCeti.stableSchur ℤ mu) =
      ∑ nu : (m + n).Partition,
        (Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition lam)
          (YoungDiagram.ofPartition nu) (YoungDiagram.ofPartition mu)) : ℤ) •
          TauCeti.stableSchur ℤ nu := by
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  simp only [TauCeti.coe_stableSymmetricProj_stableSymmetricMul,
    TauCeti.coe_stableSymmetricProj_stableSchur, map_sum, Submodule.coe_sum,
    Nat.cast_smul_eq_nsmul]
  have hschur : ∀ {k : ℕ} (p : k.Partition),
      TauCeti.schurPoly (Fin d) ℤ p = TauCeti.diagramSchurPoly d ℤ (YoungDiagram.ofPartition p) :=
    fun p ↦ (TauCeti.schurPoly_eq_rename (σ := Fin d) (R := ℤ) p).trans
      (TauCeti.rename_diagramSchurPoly _ _)
  rw [hschur lam, hschur mu, TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau]
  have hcard : (YoungDiagram.ofPartition lam).card + (YoungDiagram.ofPartition mu).card = m + n :=
    congrArg₂ (· + ·) (YoungDiagram.card_ofPartition lam) (YoungDiagram.card_ofPartition mu)
  have hcast : ∀ {a b : ℕ} (hab : a = b) (F : YoungDiagram → MvPolynomial (Fin d) ℤ),
      (∑ ν : a.Partition, F (YoungDiagram.ofPartition ν)) =
        ∑ ν : b.Partition, F (YoungDiagram.ofPartition ν) := by
    rintro a _ rfl _; rfl
  rw [hcast hcard fun D ↦
    Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition lam) D (YoungDiagram.ofPartition mu)) •
      TauCeti.diagramSchurPoly d ℤ D]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  simp [TauCeti.coe_stableSymmetricProj_stableSchur, hschur nu]

private lemma repr_mul_schurBasis (i j k : Σ n : ℕ, n.Partition) :
    symmetricFunctionSchurBasis.repr
        (symmetricFunctionSchurBasis i * symmetricFunctionSchurBasis j) k =
      if i.1 + j.1 = k.1 then
        (Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition i.2)
          (YoungDiagram.ofPartition k.2) (YoungDiagram.ofPartition j.2)) : ℤ)
      else 0 := by
  rcases i with ⟨m, lam⟩
  rcases j with ⟨n, mu⟩
  rcases k with ⟨r, nu⟩
  rw [symmetricFunctionSchurBasis_apply, symmetricFunctionSchurBasis_apply,
    DirectSum.of_mul_of (A := fun k ↦ ↥(TauCeti.stableSymmetricSubmodule ℤ k)),
    TauCeti.gMul_mul_stableSymmetricSubmodule, ← DirectSum.lof_eq_of (R := ℤ)]
  by_cases hmn : m + n = r
  · subst hmn
    simp only [↓reduceIte, symmetricFunctionSchurBasis_def, DirectSum.basis_repr_lof_same]
    rw [stableSymmetricMul_stableSchur, ← Module.Basis.coord_apply, map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← TauCeti.stableSchurBasis_apply,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hmn, ↓reduceIte, symmetricFunctionSchurBasis_def]
    exact DirectSum.basis_repr_lof_of_ne _ hmn _ _

private lemma repr_comul_schurBasis (i j k : Σ n : ℕ, n.Partition) :
    (symmetricFunctionSchurBasis.tensorProduct symmetricFunctionSchurBasis).repr
        (Coalgebra.comul (R := ℤ) (symmetricFunctionSchurBasis k)) (i, j) =
      if i.1 + j.1 = k.1 then
        (Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition i.2)
          (YoungDiagram.ofPartition k.2) (YoungDiagram.ofPartition j.2)) : ℤ)
      else 0 := by
  classical
  rcases i with ⟨m, lam⟩
  rcases j with ⟨n, mu⟩
  rcases k with ⟨r, nu⟩
  rw [symmetricFunctionSchurBasis_apply, TauCeti.SymmetricFunction.comul_of_stableSchur,
    ← Module.Basis.coord_apply, map_sum]
  simp_rw [Module.Basis.coord_apply]
  have hterm : ∀ α ∈ (YoungDiagram.ofPartition nu).subdiagrams,
      (symmetricFunctionSchurBasis.tensorProduct symmetricFunctionSchurBasis).repr
        ((DirectSum.of _ α.card (TauCeti.stableSchur ℤ (TauCeti.shapePartition α)) :
            TauCeti.SymmetricFunction ℤ) ⊗ₜ[ℤ]
          DirectSum.of _ ((YoungDiagram.ofPartition nu).card - α.card)
            (TauCeti.stableSkewSchur ℤ α (YoungDiagram.ofPartition nu)))
        (⟨m, lam⟩, ⟨n, mu⟩) =
      if α = YoungDiagram.ofPartition lam then
        symmetricFunctionSchurBasis.repr
          (DirectSum.of _ ((YoungDiagram.ofPartition nu).card - α.card)
            (TauCeti.stableSkewSchur ℤ α (YoungDiagram.ofPartition nu))) ⟨n, mu⟩
      else 0 := fun α _ ↦ by
    rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
    have hfst : (DirectSum.of _ α.card (TauCeti.stableSchur ℤ (TauCeti.shapePartition α)) :
          TauCeti.SymmetricFunction ℤ) =
        symmetricFunctionSchurBasis ⟨α.card, TauCeti.shapePartition α⟩ :=
      (symmetricFunctionSchurBasis_apply ⟨α.card, TauCeti.shapePartition α⟩).symm
    rw [hfst, Module.Basis.repr_self, Finsupp.single_apply]
    have heq : (⟨α.card, TauCeti.shapePartition α⟩ : Σ d : ℕ, d.Partition) = ⟨m, lam⟩ ↔
        α = YoungDiagram.ofPartition lam := by
      constructor
      · intro h
        have h1 : α.card = m := congrArg Sigma.fst h
        subst h1
        have h2 : TauCeti.shapePartition α = lam := eq_of_heq (Sigma.mk.inj h).2
        rw [← h2, TauCeti.ofPartition_shapePartition]
      · rintro rfl
        have hheq : ∀ {a b : ℕ} (p : a.Partition) (q : b.Partition) (_ : a = b),
            YoungDiagram.ofPartition p = YoungDiagram.ofPartition q → HEq p q := by
          rintro a _ p q rfl h; exact heq_of_eq (YoungDiagram.ofPartition_injective h)
        exact Sigma.ext (YoungDiagram.card_ofPartition lam)
          (hheq _ _ (YoungDiagram.card_ofPartition lam) (TauCeti.ofPartition_shapePartition _))
    rw [if_congr heq rfl rfl, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : YoungDiagram.ofPartition lam ∈ (YoungDiagram.ofPartition nu).subdiagrams
  · simp only [hmem, ↓reduceIte]
    have hle : YoungDiagram.ofPartition lam ≤ YoungDiagram.ofPartition nu :=
      YoungDiagram.mem_subdiagrams.mp hmem
    have hcard_lam : (YoungDiagram.ofPartition lam).card = m := YoungDiagram.card_ofPartition lam
    have hcard_nu : (YoungDiagram.ofPartition nu).card = r := YoungDiagram.card_ofPartition nu
    have hmle : m ≤ r := hcard_lam ▸ hcard_nu ▸
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
    rw [← DirectSum.lof_eq_of (R := ℤ), symmetricFunctionSchurBasis_def]
    by_cases hsub : (YoungDiagram.ofPartition nu).card - (YoungDiagram.ofPartition lam).card = n
    · have hmn : m + n = r := by omega
      simp only [hmn, ↓reduceIte]
      subst hsub
      rw [DirectSum.basis_repr_lof_same, TauCeti.stableSchurBasis_repr_stableSkewSchur hle]
    · have hmn : m + n ≠ r := by omega
      simp only [hmn, ↓reduceIte]
      exact DirectSum.basis_repr_lof_of_ne _ hsub _ _
  · simp only [hmem, ↓reduceIte]
    have hnotle : ¬ YoungDiagram.ofPartition lam ≤ YoungDiagram.ofPartition nu :=
      fun h ↦ hmem (YoungDiagram.mem_subdiagrams.mpr h)
    have _ : IsEmpty (TauCeti.LRTableau (YoungDiagram.ofPartition lam)
        (YoungDiagram.ofPartition nu) (YoungDiagram.ofPartition mu)) :=
      TauCeti.isEmpty_lrTableau_of_not_le hnotle
    split_ifs <;> simp

/-- **Concrete positive witness**: the Hopf algebra of symmetric functions
`TauCeti.SymmetricFunction ℤ` equipped with its standard grading and Schur basis is a positive
self-dual Hopf algebra. -/
theorem symmetricFunction_int_isPositiveSelfDual :
    IsPositiveSelfDual symmetricFunctionGrade symmetricFunctionSchurBasis Sigma.fst := by
  refine ⟨fun p ↦ ?_, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · rw [symmetricFunctionSchurBasis_apply]
    exact (mem_symmetricFunctionGrade_iff p.1 _).mpr ⟨_, rfl⟩
  · rw [repr_comul_schurBasis, repr_mul_schurBasis]
  · rw [repr_mul_schurBasis]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

end SymmetricFunctionWitness

/-! ### Concrete Negative Witness: Univariate Polynomials with the Monomial Basis -/

section PolynomialCounterexample

/-- **Concrete negative witness**: `Polynomial ℤ` with its standard monomial grading, connected
graded Hopf algebra structure, and monomial basis `(X^n)_{n ∈ ℕ}` fails `IsPositiveSelfDual`
at degree `2` because `Δ(X^2)` has `X ⊗ X` coefficient `2` while `X * X = X^2` has coefficient
`1`. -/
theorem not_isPositiveSelfDual_polynomial_int :
    let _ : HopfAlgebra ℤ (Polynomial ℤ) :=
      Bialgebra.hopfAlgebraOfConnectedGraded (R := ℤ) (Polynomial.monomialSubmodule ℤ)
    ¬ IsPositiveSelfDual (Polynomial.monomialSubmodule ℤ) (Polynomial.basisMonomials ℤ) id := by
  intro _ hpsh
  have hsd := hpsh.selfDual 1 1 2
  have hmul : (Polynomial.basisMonomials ℤ).repr
      (Polynomial.basisMonomials ℤ 1 * Polynomial.basisMonomials ℤ 1) 2 = 1 := by
    have h1 : (Polynomial.basisMonomials ℤ 1 : Polynomial ℤ) * Polynomial.basisMonomials ℤ 1 =
        Polynomial.basisMonomials ℤ 2 := by
      simp [Polynomial.coe_basisMonomials, Polynomial.monomial_mul_monomial]
    rw [h1, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hcomul : ((Polynomial.basisMonomials ℤ).tensorProduct (Polynomial.basisMonomials ℤ)).repr
      (Coalgebra.comul (R := ℤ) (Polynomial.basisMonomials ℤ 2)) (1, 1) = 2 := by
    have hX2 : (Polynomial.basisMonomials ℤ 2 : Polynomial ℤ) = Polynomial.X ^ 2 := by
      simp [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
    rw [hX2, Polynomial.comul_X_pow 2, ← Module.Basis.coord_apply, map_sum]
    simp_rw [Module.Basis.coord_apply]
    have hterm : ∀ ij ∈ Finset.antidiagonal 2,
        ((Polynomial.basisMonomials ℤ).tensorProduct (Polynomial.basisMonomials ℤ)).repr
          (Nat.choose 2 ij.1 • (((Polynomial.X : Polynomial ℤ) ^ ij.1) ⊗ₜ[ℤ]
            ((Polynomial.X : Polynomial ℤ) ^ ij.2))) (1, 1) =
        if ij = (1, 1) then 2 else 0 := fun ⟨a, b⟩ _ ↦ by
      have hbi : (Polynomial.X : Polynomial ℤ) ^ a = Polynomial.basisMonomials ℤ a := by
        simp [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
      have hbj : (Polynomial.X : Polynomial ℤ) ^ b = Polynomial.basisMonomials ℤ b := by
        simp [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
      rw [hbi, hbj, ← Module.Basis.tensorProduct_apply, map_nsmul, Finsupp.coe_smul,
        Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, nsmul_eq_mul]
      split_ifs with hij
      · cases hij; decide
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : (1, 1) ∈ Finset.antidiagonal 2 := by decide
    simp [hmem]
  omega

end PolynomialCounterexample

end HopfAlgebra
