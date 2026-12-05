module

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.DerivationConnection.StarHermitian

/-!
# Canonical Right Matrix Module on Row Vectors

Defines `Matrix.RowSpace N R`, a type wrapper around `N → R` carrying the canonical right
`Matrix N N R`-module structure (`Module (Matrix N N R)ᵐᵒᵖ (RowSpace N R)`) via
`MulOpposite.op A • v = ofVec (v.toVec ᵥ* A)`. Wrapping `N → R` avoids any scalar-action diamond
with Mathlib's left action `A *ᵥ v` while preserving definitionally compatible `ℕ`, `ℤ`, `ℝ`, and
`ℂ` actions and scalar towers.

1. **Core carrier & scalar actions**: `RowSpace`, `ofVec`, `AddCommGroup`/`Module` instances with
   explicit `nsmul`/`zsmul`, `toVecEquiv`, coordinate vectors `single`, and `finrank_rowSpace`.
2. **Right matrix module & structure**: `instModuleMatrixOp`, `IsScalarTower`/`SMulCommClass`,
   split maps `rowEmbed`/`rowProj`, `Module.Projective` and `Module.Finite` (including empty `N`),
   `not_free_of_one_lt_card`, `IsSimpleModule`, and Schur's lemma (`rightLinearEnd_eq_smul`,
   `endEquiv`).
3. **Inner/outer products & Hermitian forms**: `innerRow`, `normSq`, `rowOuter`,
   `rowHermitianForm N R` over any `*`-ring `R`, `isInvertible_rowHermitianForm` (including empty
   `N`), entrywise classification, and `hermitianFormEquivReal` over `ℂ`.
4. **Real collinearity & unitary bridge**: `exists_real_smul_of_rowOuter_star_eq` and
   `forall_isSelfAdjoint_rowOuter_iff` (for arbitrary `N`), finite-index `normSq` variants, purely
   imaginary eigenvalues of `LieAlgebra.Unitary.u N`, and `isSelfAdjoint_rowOuter_op_smul_iff`.
5. **Concrete `[Nontrivial]` witnesses on `Fin 2`**: projective, simple, non-free
   `RowSpace (Fin 2) ℂ`, invertible `rowHermitianForm (Fin 2) ℂ` vs zero multiple, and
   self-adjointness witnesses for `rowOuter`.

## Main declarations

- `Matrix.RowSpace`, `ofVec`, `ext`, `toVecEquiv`, `single`, `finrank_rowSpace`
- `instModuleMatrixOp`, `rowEmbed`, `rowProj`, `instModuleProjective`, `instModuleFinite`,
  `not_free_of_one_lt_card`, `span_singleton_eq_top`, `instIsSimpleModule`,
  `rightLinearEnd_eq_smul`, `endEquiv`
- `innerRow`, `normSq`, `rowOuter`, `rowHermitianForm`, `isInvertible_rowHermitianForm`,
  `hermitianFormEquivReal`, `hermitianForm_eq_smul_rowHermitianForm`,
  `isInvertible_iff_real_ne_zero`
- `exists_real_smul_of_rowOuter_star_eq`, `forall_isSelfAdjoint_rowOuter_iff`,
  `forall_isSelfAdjoint_rowOuter_unit_iff`, `op_smul_eq_smul_iff`,
  `exists_imag_of_op_smul_eq_smul`, `isSelfAdjoint_rowOuter_op_smul_iff`
- `not_free_rowSpace_fin_two`, `isInvertible_rowHermitianForm_fin_two`,
  `not_isInvertible_zero_smul_rowHermitianForm_fin_two`
-/

public section

namespace Matrix

open MulOpposite
open scoped Matrix

universe u v

/-- The space of `N`-indexed row vectors with entries in `R`, carrying the canonical right
`Matrix N N R`-module structure (`Module (Matrix N N R)ᵐᵒᵖ (RowSpace N R)`) via `v ᵥ* A` without
creating a scalar-action diamond against Mathlib's left action `A *ᵥ v` on `N → R`. -/
structure RowSpace (N : Type u) (R : Type v) where
  /-- The underlying entry function `N → R` of a row vector. -/
  toVec : N → R

namespace RowSpace

/-! ### Core carrier, extensionality, and algebraic instances -/

section Core
variable {N : Type u} {R : Type v}

/-- Construct a row vector in `RowSpace N R` from a function `N → R`. -/
def ofVec (v : N → R) : RowSpace N R := ⟨v⟩

/-- Definitional expansion of `ofVec`. -/
theorem ofVec_def (v : N → R) : ofVec v = ⟨v⟩ := by rfl

/-- Two row vectors are equal if their entries agree at every index. -/
@[ext] theorem ext {u v : RowSpace N R} (h : ∀ i, u.toVec i = v.toVec i) : u = v := by
  cases u; cases v; congr; funext i; exact h i

/-- Extracting the underlying vector of `ofVec v` recovers `v`. -/
@[simp, grind =] theorem toVec_ofVec (v : N → R) : (ofVec v).toVec = v := by rfl

/-- Wrapping `v.toVec` via `ofVec` recovers `v`. -/
@[simp, grind =] theorem ofVec_toVec (v : RowSpace N R) : ofVec v.toVec = v := by rfl

/-- `toVec` is injective. -/
theorem toVec_injective : Function.Injective (toVec (N := N) (R := R)) :=
  fun _ _ h ↦ ext fun i ↦ congrFun h i

/-- `ofVec` is injective. -/
theorem ofVec_injective : Function.Injective (ofVec (N := N) (R := R)) := fun _ _ ↦ congrArg toVec

/-- `RowSpace N R` is subsingleton when the index type `N` is empty. -/
instance instSubsingletonOfIsEmpty [IsEmpty N] : Subsingleton (RowSpace N R) :=
  ⟨fun _ _ ↦ ext fun i ↦ isEmptyElim i⟩

/-- `RowSpace N R` is subsingleton when the coefficient type `R` is subsingleton. -/
instance instSubsingletonOfSubsingleton [Subsingleton R] : Subsingleton (RowSpace N R) :=
  ⟨fun _ _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩

/-- `RowSpace N R` is nontrivial whenever `N` is nonempty and `R` is nontrivial. -/
instance instNontrivial [Nonempty N] [Nontrivial R] : Nontrivial (RowSpace N R) := by
  obtain ⟨i₀⟩ := ‹Nonempty N›; obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨ofVec fun _ ↦ a, ofVec fun _ ↦ b, fun h ↦ hab (congrFun (congrArg toVec h) i₀)⟩⟩

/-- Zero row vector. -/
instance instZero [Zero R] : Zero (RowSpace N R) := ⟨⟨0⟩⟩

/-- Entrywise addition of row vectors. -/
instance instAdd [Add R] : Add (RowSpace N R) := ⟨fun u v ↦ ⟨u.toVec + v.toVec⟩⟩

/-- Entrywise negation of a row vector. -/
instance instNeg [Neg R] : Neg (RowSpace N R) := ⟨fun u ↦ ⟨-u.toVec⟩⟩

/-- Entrywise subtraction of row vectors. -/
instance instSub [Sub R] : Sub (RowSpace N R) := ⟨fun u v ↦ ⟨u.toVec - v.toVec⟩⟩

/-- Entrywise scalar multiplication on `RowSpace N R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (RowSpace N R) :=
  ⟨fun s v ↦ ⟨fun i ↦ s • v.toVec i⟩⟩
section Ops
variable (u v : RowSpace N R)
/-- Underlying vector of `0`. -/
@[simp, grind =] theorem toVec_zero [Zero R] : (0 : RowSpace N R).toVec = 0 := by rfl

/-- Underlying vector of `u + v`. -/
@[simp, grind =] theorem toVec_add [Add R] : (u + v).toVec = u.toVec + v.toVec := by rfl

/-- Underlying vector of `-u`. -/
@[simp, grind =] theorem toVec_neg [Neg R] : (-u).toVec = -u.toVec := by rfl

/-- Underlying vector of `u - v`. -/
@[simp, grind =] theorem toVec_sub [Sub R] : (u - v).toVec = u.toVec - v.toVec := by rfl

/-- Equality with zero in terms of underlying vectors. -/
theorem eq_zero_iff_toVec [Zero R] : v = 0 ↔ v.toVec = 0 :=
  ⟨fun h ↦ by rw [h, toVec_zero], fun h ↦ ext fun i ↦ congrFun h i⟩

/-- Nonvanishing in terms of the underlying vector. -/
theorem ne_zero_iff_toVec [Zero R] : v ≠ 0 ↔ v.toVec ≠ 0 := (eq_zero_iff_toVec v).not

/-- Nonvanishing in terms of existence of a nonzero coordinate. -/
theorem ne_zero_iff_exists [Zero R] : v ≠ 0 ↔ ∃ i : N, v.toVec i ≠ 0 := by
  rw [ne_zero_iff_toVec, Function.ne_iff]; rfl
end Ops
/-- Underlying vector of `s • v`. -/
@[simp, grind =] theorem toVec_smul {S : Type*} [SMul S R] (s : S) (v : RowSpace N R) :
    (s • v).toVec = s • v.toVec := by rfl

/-- Additive commutative monoid on `RowSpace N R` with `nsmul` defeq to `instSMul`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (RowSpace N R) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  nsmul n v := ⟨fun i ↦ n • v.toVec i⟩
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _

/-- Additive commutative group on `RowSpace N R` with `nsmul`/`zsmul` defeq to `instSMul`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (RowSpace N R) where
  __ := instAddCommMonoid
  zsmul n v := ⟨fun i ↦ n • v.toVec i⟩
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n v := ext fun i ↦ by
    change ((n.succ : ℕ) : ℤ) • v.toVec i = (n : ℤ) • v.toVec i + v.toVec i
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n v := ext fun i ↦ by
    change Int.negSucc n • v.toVec i = -(((n + 1 : ℕ) : ℤ) • v.toVec i)
    rw [negSucc_zsmul, natCast_zsmul]
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _

/-- Underlying vector of a finite sum of row vectors. -/
@[simp] theorem toVec_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι) (f : ι → RowSpace N R) :
    (∑ i ∈ s, f i).toVec = ∑ i ∈ s, (f i).toVec := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Entrywise evaluation of a finite sum of row vectors. -/
theorem toVec_sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι) (f : ι → RowSpace N R)
    (j : N) : (∑ i ∈ s, f i).toVec j = ∑ i ∈ s, (f i).toVec j := by
  rw [toVec_sum, Finset.sum_apply]

/-- Commuting scalar actions on `R` induce commuting scalar actions on `RowSpace N R`. -/
instance instSMulCommClass {S T : Type*} [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (RowSpace N R) := ⟨fun s t v ↦ ext fun i ↦ smul_comm s t (v.toVec i)⟩

/-- Scalar towers on `R` induce scalar towers on `RowSpace N R`. -/
instance instIsScalarTower {S T : Type*} [SMul S T] [SMul S R] [SMul T R]
    [IsScalarTower S T R] : IsScalarTower S T (RowSpace N R) :=
  ⟨fun s t v ↦ ext fun i ↦ smul_assoc s t (v.toVec i)⟩

/-- `S`-module structure on `RowSpace N R` induced entrywise from `[Module S R]`. -/
instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (RowSpace N R) where
  one_smul _ := ext fun _ ↦ one_smul S _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul S _

section ToVecEquiv
variable (S : Type*) [Semiring S] [AddCommMonoid R] [Module S R]
/-- `S`-linear equivalence `RowSpace N R ≃ₗ[S] (N → R)`. -/
def toVecEquiv : RowSpace N R ≃ₗ[S] (N → R) where
  toFun := toVec; invFun := ofVec; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

/-- Definitional expansion of `toVecEquiv`. -/
theorem toVecEquiv_def :
    (toVecEquiv S (N := N) (R := R) : RowSpace N R → (N → R)) = toVec := by rfl

/-- Forward application of `toVecEquiv`. -/
@[simp, grind =] theorem toVecEquiv_apply (v : RowSpace N R) : toVecEquiv S v = v.toVec := by rfl

/-- Inverse application of `toVecEquiv`. -/
@[simp, grind =] theorem toVecEquiv_symm_apply (v : N → R) :
    (toVecEquiv S (N := N) (R := R)).symm v = ofVec v := by rfl
end ToVecEquiv

/-- Real scalar multiplication on `RowSpace N ℂ` equals complex multiplication by `(r : ℂ)`. -/
theorem real_smul_eq_complex_smul (r : ℝ) (v : RowSpace N ℂ) : r • v = (r : ℂ) • v :=
  ext fun i ↦ by simp [Complex.real_smul]

section Single
variable [DecidableEq N]
section ZeroR
variable [Zero R]
/-- Standard coordinate row vector with entry `r` at index `i` and `0` elsewhere. -/
def single (i : N) (r : R) : RowSpace N R := ofVec (Pi.single i r)

/-- Definitional expansion of `single`. -/
theorem single_def (i : N) (r : R) : single i r = ofVec (Pi.single i r) := by rfl

/-- Underlying vector of `single i r`. -/
@[simp, grind =] theorem toVec_single (i : N) (r : R) :
    (single i r).toVec = Pi.single i r := by rfl

/-- Diagonal entry of `single i r`. -/
theorem toVec_single_eq (i : N) (r : R) : (single i r).toVec i = r := by simp [toVec_single]

/-- Off-diagonal entry of `single i r`. -/
theorem toVec_single_ne {i j : N} (h : j ≠ i) (r : R) : (single i r).toVec j = 0 := by
  simp [toVec_single, h]

/-- `single i 0 = 0`. -/
@[simp] theorem single_zero (i : N) : single i (0 : R) = 0 := ext fun _ ↦ by simp [Pi.single_zero]

/-- Scalar linearity of `single i`. -/
@[simp] theorem smul_single {S : Type*} [SMulZeroClass S R] (s : S) (i : N) (r : R) :
    s • single i r = single i (s • r) := ext fun j ↦ by by_cases h : j = i <;> simp [h]

/-- `single i r` vanishes iff `r = 0`. -/
@[simp] theorem single_eq_zero_iff (i : N) (r : R) : single i r = 0 ↔ r = 0 :=
  ⟨fun h ↦ by simpa [toVec_single_eq] using congrFun (congrArg toVec h) i, fun h ↦ by simp [h]⟩
end ZeroR
/-- Additivity of `single i`. -/
@[simp] theorem single_add [AddMonoid R] (i : N) (r s : R) :
    single i (r + s) = single i r + single i s := ext fun j ↦ by by_cases h : j = i <;> simp [h]

/-- Decomposition of a row vector over a finite index type into `single` basis vectors. -/
theorem sum_single_toVec [Fintype N] [AddCommMonoid R] (v : RowSpace N R) :
    ∑ i : N, single i (v.toVec i) = v := by ext j; rw [toVec_sum_apply]; simp [Pi.single_apply]
end Single

/-- `RowSpace N R` is a finite `R`-module when `N` is finite. -/
instance instModuleFiniteCoeff [Semiring R] [Finite N] : Module.Finite R (RowSpace N R) :=
  Module.Finite.equiv (toVecEquiv R (N := N) (R := R)).symm

/-- `RowSpace N K` is finite-dimensional over `K` when `N` is finite. -/
instance instFiniteDimensional {K : Type*} [DivisionRing K] [Finite N] :
    FiniteDimensional K (RowSpace N K) :=
  Module.Finite.equiv (toVecEquiv K (N := N) (R := K)).symm

/-- The `K`-dimension of `RowSpace N K` equals `Fintype.card N`. -/
theorem finrank_rowSpace {K : Type*} [DivisionRing K] [Fintype N] :
    Module.finrank K (RowSpace N K) = Fintype.card N := by
  rw [(toVecEquiv K (N := N) (R := K)).finrank_eq, Module.finrank_fintype_fun_eq_card]
end Core

/-! ### Right matrix action and scalar-tower compatibility -/

section RightAction
variable {N : Type u} {R : Type v} [Fintype N]

section NonUnital
variable [NonUnitalNonAssocSemiring R]
/-- Right action of `Matrix N N R` on `RowSpace N R` via `op A • v = ofVec (v.toVec ᵥ* A)`. -/
instance instSMulMatrixOp : SMul (Matrix N N R)ᵐᵒᵖ (RowSpace N R) := ⟨fun A v ↦ ⟨v.toVec ᵥ* A.unop⟩⟩

/-- Action of a general opposite matrix on `RowSpace N R`. -/
theorem toVec_smul_op (A : (Matrix N N R)ᵐᵒᵖ) (v : RowSpace N R) :
    (A • v).toVec = v.toVec ᵥ* A.unop := by rfl

/-- Underlying vector of `op A • v` is `v.toVec ᵥ* A`. -/
@[simp, grind =] theorem toVec_op_smul (A : Matrix N N R) (v : RowSpace N R) :
    (op A • v).toVec = v.toVec ᵥ* A := by rfl

/-- Entrywise expansion of `op A • v`. -/
theorem toVec_op_smul_apply (A : Matrix N N R) (v : RowSpace N R) (j : N) :
    (op A • v).toVec j = ∑ i : N, v.toVec i * A i j := by rfl

/-- Left `S`-scalars commute with the right `Matrix N N R` action. -/
instance instSMulCommClassMatrixOp {S : Type*} [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] : SMulCommClass S (Matrix N N R)ᵐᵒᵖ (RowSpace N R) :=
  ⟨fun s A v ↦ ext fun j ↦ by
    change s • ∑ i : N, v.toVec i * A.unop i j = ∑ i : N, (s • v.toVec i) * A.unop i j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_mul_assoc s (v.toVec i) (A.unop i j)).symm⟩

/-- Symmetric `SMulCommClass` between `(Matrix N N R)ᵐᵒᵖ` and `S` on `RowSpace N R`. -/
instance instSMulCommClassMatrixOpSymm {S : Type*} [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] : SMulCommClass (Matrix N N R)ᵐᵒᵖ S (RowSpace N R) :=
  SMulCommClass.symm S (Matrix N N R)ᵐᵒᵖ (RowSpace N R)
end NonUnital

/-- Central `S`-scalars on an `S`-algebra `R` form a scalar tower with `(Matrix N N R)ᵐᵒᵖ`. -/
instance instIsScalarTowerMatrixOp {S : Type*} [CommSemiring S] [Semiring R] [Algebra S R] :
    IsScalarTower S (Matrix N N R)ᵐᵒᵖ (RowSpace N R) :=
  ⟨fun s A v ↦ ext fun j ↦ by
    change ∑ i : N, v.toVec i * (s • A.unop i j) = s • ∑ i : N, v.toVec i * A.unop i j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm s (v.toVec i) (A.unop i j)⟩

section SemiringAction
variable [DecidableEq N] [Semiring R]
/-- Right `Matrix N N R`-module structure (`Module (Matrix N N R)ᵐᵒᵖ (RowSpace N R)`). -/
instance instModuleMatrixOp : Module (Matrix N N R)ᵐᵒᵖ (RowSpace N R) where
  one_smul v := ext fun j ↦ congrFun (vecMul_one v.toVec) j
  mul_smul A B v := ext fun j ↦ by
    change (v.toVec ᵥ* (B.unop * A.unop)) j = (v.toVec ᵥ* B.unop ᵥ* A.unop) j; rw [vecMul_vecMul]
  smul_zero A := ext fun j ↦ congrFun (zero_vecMul A.unop) j
  smul_add A u v := ext fun j ↦ by
    change ((u.toVec + v.toVec) ᵥ* A.unop) j = (u.toVec ᵥ* A.unop + v.toVec ᵥ* A.unop) j
    rw [add_vecMul]
  add_smul A B v := ext fun j ↦ by
    change (v.toVec ᵥ* (A.unop + B.unop)) j = (v.toVec ᵥ* A.unop + v.toVec ᵥ* B.unop) j
    rw [vecMul_add]
  zero_smul v := ext fun j ↦ congrFun (vecMul_zero v.toVec) j

/-- Explicit right multiplication of a coordinate vector `single i r` by `A`. -/
theorem op_smul_single (A : Matrix N N R) (i : N) (r : R) :
    op A • single i r = ofVec (fun j ↦ r * A i j) := by
  ext j; rw [toVec_op_smul_apply, toVec_ofVec]; simp [Pi.single_apply]

/-- Explicit right multiplication by the matrix unit `Matrix.single i j r`. -/
theorem op_single_smul (i j : N) (r : R) (v : RowSpace N R) :
    op (Matrix.single i j r) • v = single j (v.toVec i * r) := by
  ext k; rw [toVec_op_smul_apply, toVec_single]
  by_cases hk : k = j
  · subst hk; simp [Matrix.single]
  · simp [Matrix.single, hk, Ne.symm hk]
end SemiringAction
end RightAction

/-! ### Verification of diamond-free scalar actions -/

section DiamondChecks
variable {N : Type*} [Fintype N] [DecidableEq N]
example : (AddCommMonoid.toNatModule (M := RowSpace N ℂ)) =
    (RowSpace.instModule (S := ℕ) (N := N) (R := ℂ)) := rfl

example : (AddCommGroup.toIntModule (M := RowSpace N ℂ)) =
    (RowSpace.instModule (S := ℤ) (N := N) (R := ℂ)) := rfl

example : IsScalarTower ℝ ℂ (RowSpace N ℂ) := inferInstance

example : IsScalarTower ℝ (Matrix N N ℂ)ᵐᵒᵖ (RowSpace N ℂ) := inferInstance

example : IsScalarTower ℂ (Matrix N N ℂ)ᵐᵒᵖ (RowSpace N ℂ) := inferInstance

example : SMulCommClass ℝ (Matrix N N ℂ)ᵐᵒᵖ (RowSpace N ℂ) := inferInstance

example : SMulCommClass ℂ (Matrix N N ℂ)ᵐᵒᵖ (RowSpace N ℂ) := inferInstance
end DiamondChecks

/-! ### Row embedding, projectivity, finiteness, non-freeness, simplicity, and Schur's lemma -/

section SemiringStructure
variable {N : Type u} {R : Type v} [Fintype N] [DecidableEq N] [Semiring R]

/-- Right-linear embedding of `RowSpace N R` into `Matrix N N R` placing a vector in row `i₀`. -/
def rowEmbed (i₀ : N) : RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] Matrix N N R where
  toFun v := Matrix.of fun i j ↦ if i = i₀ then v.toVec j else 0
  map_add' _ _ := by ext i j; by_cases h : i = i₀ <;> simp [h]
  map_smul' A v := by
    ext i j
    simp only [RingHom.id_apply, MulOpposite.smul_eq_mul_unop, Matrix.mul_apply, Matrix.of_apply]
    by_cases h : i = i₀
    · subst h; simp [toVec_smul_op, vecMul, dotProduct]
    · simp [h]

/-- Definitional formula for `rowEmbed`. -/
theorem rowEmbed_def (i₀ : N) (v : RowSpace N R) :
    rowEmbed i₀ v = Matrix.of fun i j ↦ if i = i₀ then v.toVec j else 0 := by rfl

/-- Entrywise evaluation of `rowEmbed`. -/
@[simp, grind =] theorem rowEmbed_apply (i₀ : N) (v : RowSpace N R) (i j : N) :
    rowEmbed i₀ v i j = if i = i₀ then v.toVec j else 0 := by rfl

/-- Acting by `rowEmbed i₀ v` on the right of the `i₀`-th basis vector yields `v`. -/
@[simp] theorem op_rowEmbed_smul_single (i₀ : N) (v : RowSpace N R) :
    op (rowEmbed i₀ v) • single i₀ (1 : R) = v := by
  ext j; rw [op_smul_single, toVec_ofVec, rowEmbed_apply]; simp

/-- Right-linear projection `Matrix N N R →ₗ RowSpace N R` extracting row `i₀`. -/
def rowProj (i₀ : N) : Matrix N N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R where
  toFun M := ofVec (M i₀)
  map_add' _ _ := by ext j; rfl
  map_smul' A M := by ext j; change (M * A.unop) i₀ j = (M i₀ ᵥ* A.unop) j; rfl

/-- Definitional formula for `rowProj`. -/
theorem rowProj_def (i₀ : N) (M : Matrix N N R) : rowProj i₀ M = ofVec (M i₀) := by rfl

/-- Entrywise evaluation of `rowProj`. -/
@[simp, grind =] theorem rowProj_apply (i₀ : N) (M : Matrix N N R) :
    (rowProj i₀ M).toVec = M i₀ := by rfl

/-- `rowProj i₀` is a left inverse to `rowEmbed i₀`. -/
@[simp] theorem rowProj_rowEmbed (i₀ : N) (v : RowSpace N R) :
    rowProj i₀ (rowEmbed i₀ v) = v := by ext j; simp

/-- Composition `rowProj i₀ ∘ₗ rowEmbed i₀` is the identity linear map. -/
theorem rowProj_comp_rowEmbed (i₀ : N) :
    (rowProj i₀).comp (rowEmbed (R := R) i₀) = LinearMap.id :=
  LinearMap.ext fun v ↦ rowProj_rowEmbed i₀ v

private def matOpLinearEquiv : Matrix N N R ≃ₗ[(Matrix N N R)ᵐᵒᵖ] (Matrix N N R)ᵐᵒᵖ where
  toFun := op; invFun := unop; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

/-- `RowSpace N R` is a projective right `Matrix N N R`-module (including empty `N`). -/
instance instModuleProjective : Module.Projective (Matrix N N R)ᵐᵒᵖ (RowSpace N R) := by
  by_cases hN : IsEmpty N
  · exact Module.Projective.of_lifting_property'' fun _ _ ↦
      ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hN
    let e := matOpLinearEquiv (N := N) (R := R)
    exact Module.Projective.of_split (e.toLinearMap.comp (rowEmbed i₀))
      ((rowProj i₀).comp e.symm.toLinearMap) (LinearMap.ext fun v ↦ rowProj_rowEmbed i₀ v)

/-- `RowSpace N R` is a finitely generated right `Matrix N N R`-module (including empty `N`). -/
instance instModuleFinite : Module.Finite (Matrix N N R)ᵐᵒᵖ (RowSpace N R) := by
  by_cases hN : IsEmpty N
  · exact ⟨∅, eq_top_iff.mpr fun v _ ↦ by rw [Subsingleton.elim v 0]; exact zero_mem _⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hN
    refine ⟨{single i₀ (1 : R)}, eq_top_iff.mpr fun v _ ↦ ?_⟩
    rw [← op_rowEmbed_smul_single i₀ v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

variable (f : RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R)
/-- The diagonal entry `(f (single i 1)).toVec i` is independent of `i : N`. -/
theorem rightLinearEnd_diag_eq (i j : N) :
    (f (single i (1 : R))).toVec i = (f (single j (1 : R))).toVec j := by
  have hij : op (Matrix.single i j (1 : R)) • single i (1 : R) = single j (1 : R) := by
    rw [op_single_smul, toVec_single_eq, one_mul]
  have hf : f (single j (1 : R)) = op (Matrix.single i j (1 : R)) • f (single i (1 : R)) := by
    rw [← hij, f.map_smul]
  rw [hf, op_single_smul, toVec_single_eq, mul_one]

/-- Schur's lemma over any semiring `R`: every right `Matrix N N R`-linear endomorphism is left
scalar multiplication by a unique `c : R`. -/
theorem existsUnique_smul_of_rightLinear [Nonempty N] :
    ∃! c : R, ∀ v : RowSpace N R, f v = c • v := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  refine ⟨(f (single i₀ (1 : R))).toVec i₀, fun v ↦ ?_, fun c hc ↦ ?_⟩
  · have hv : f v = op (rowEmbed i₀ v) • f (single i₀ (1 : R)) := by
      conv_lhs => rw [← op_rowEmbed_smul_single i₀ v]
      exact f.map_smul (op (rowEmbed i₀ v)) (single i₀ (1 : R))
    rw [hv]; ext j; rw [toVec_op_smul_apply, toVec_smul]; simp [rowEmbed_apply]
  · have h := congrFun (congrArg toVec (hc (single i₀ (1 : R)))) i₀
    simp [toVec_single_eq] at h; exact h.symm

/-- Every right `Matrix N N R`-linear endomorphism of `RowSpace N R` equals `c • LinearMap.id`
for a unique `c : R` (Schur's lemma without algebraic closedness or field assumptions). -/
theorem rightLinearEnd_eq_smul [Nonempty N] :
    ∃! c : R, f = c • (LinearMap.id : RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R) := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_smul_of_rightLinear f
  exact ⟨c, LinearMap.ext hc, fun c' hc' ↦ huniq c' fun v ↦ DFunLike.congr_fun hc' v⟩
end SemiringStructure

section EndEquiv
variable (N : Type u) (R : Type v) [Fintype N] [DecidableEq N] [Nonempty N] [CommSemiring R]
/-- Over a commutative semiring `R` and nonempty finite `N`, the `R`-linear equivalence between
right `Matrix N N R`-linear endomorphisms of `RowSpace N R` and `R`. -/
noncomputable def endEquiv : (RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R) ≃ₗ[R] R where
  toFun f := (f (single (Classical.arbitrary N) (1 : R))).toVec (Classical.arbitrary N)
  invFun c := c • (LinearMap.id : RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv f := by
    obtain ⟨c, hc, _⟩ := rightLinearEnd_eq_smul f
    have hc' : (f (single (Classical.arbitrary N) (1 : R))).toVec (Classical.arbitrary N) = c := by
      rw [hc]; simp [toVec_single_eq]
    dsimp only; rw [hc', ← hc]
  right_inv c := by simp [toVec_single_eq]

/-- Definitional formula for `endEquiv`. -/
theorem endEquiv_def (f : RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R) :
    endEquiv N R f =
      (f (single (Classical.arbitrary N) (1 : R))).toVec (Classical.arbitrary N) := by rfl

/-- Evaluation of `endEquiv` at any index `i : N`. -/
theorem endEquiv_apply_at (f : RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R) (i : N) :
    endEquiv N R f = (f (single i (1 : R))).toVec i :=
  rightLinearEnd_diag_eq f (Classical.arbitrary N) i

/-- Inverse evaluation of `endEquiv`. -/
@[simp, grind =] theorem endEquiv_symm_apply (c : R) :
    (endEquiv N R).symm c =
      c • (LinearMap.id : RowSpace N R →ₗ[(Matrix N N R)ᵐᵒᵖ] RowSpace N R) := by rfl

/-- `endEquiv` sends the identity endomorphism to `1`. -/
@[simp] theorem endEquiv_id : endEquiv N R LinearMap.id = 1 := toVec_single_eq _ _
end EndEquiv

section NonFreeAndSimple
variable {N : Type u} [Fintype N]

/-- When `1 < Fintype.card N`, `RowSpace N K` is not free as a right `Matrix N N K`-module over
any field `K` (by comparing `K`-vector-space dimensions). -/
theorem not_free_of_one_lt_card {K : Type v} [Field K] [DecidableEq N]
    (hN : 1 < Fintype.card N) : ¬ Module.Free (Matrix N N K)ᵐᵒᵖ (RowSpace N K) := by
  intro hFree
  have : Nonempty N := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hN)
  let b := Module.Free.chooseBasis (Matrix N N K)ᵐᵒᵖ (RowSpace N K)
  let ι := Module.Free.ChooseBasisIndex (Matrix N N K)ᵐᵒᵖ (RowSpace N K)
  have hι : Nonempty ι := by
    by_contra hEmpty
    have : IsEmpty ι := not_nonempty_iff.mp hEmpty
    have : Subsingleton (RowSpace N K) := b.repr.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton (RowSpace N K)
  obtain ⟨i₀⟩ := hι
  let f : (Matrix N N K)ᵐᵒᵖ →ₗ[K] RowSpace N K :=
    { toFun := fun A ↦ A • b i₀, map_add' := fun A B ↦ add_smul A B (b i₀),
      map_smul' := fun c A ↦ by simp [smul_assoc] }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro A hA
    have hker : Finsupp.single i₀ A = 0 := b.linearIndependent (by simpa [f] using hA)
    simpa using congrArg (fun g : ι →₀ (Matrix N N K)ᵐᵒᵖ ↦ g i₀) hker
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hdim : Module.finrank K (Matrix N N K)ᵐᵒᵖ = Fintype.card N * Fintype.card N := by
    let e1 : (Matrix N N K)ᵐᵒᵖ ≃ₗ[K] (N → N → K) :=
      (MulOpposite.opLinearEquiv K : Matrix N N K ≃ₗ[K] (Matrix N N K)ᵐᵒᵖ).symm
    rw [e1.finrank_eq, Module.finrank_pi_fintype]; simp [Module.finrank_fintype_fun_eq_card]
  rw [hdim, finrank_rowSpace] at hle; nlinarith

/-- Over a division ring `K`, any nonzero row vector maps to any other via right multiplication. -/
theorem exists_op_smul_eq {K : Type v} [DivisionRing K]
    {v : RowSpace N K} (hv : v ≠ 0) (w : RowSpace N K) :
    ∃ A : Matrix N N K, op A • v = w := by
  classical
  obtain ⟨i, hi⟩ := (ne_zero_iff_exists v).mp hv
  refine ⟨rowEmbed i ((v.toVec i)⁻¹ • w), ext fun j ↦ ?_⟩
  rw [toVec_op_smul_apply]
  simp only [rowEmbed_apply, toVec_smul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hi, one_mul]

/-- Over a division ring `K`, every nonzero row vector generates `RowSpace N K`. -/
theorem span_singleton_eq_top {K : Type v} [DivisionRing K] [DecidableEq N]
    {v : RowSpace N K} (hv : v ≠ 0) :
    Submodule.span (Matrix N N K)ᵐᵒᵖ ({v} : Set (RowSpace N K)) = ⊤ := by
  rw [eq_top_iff]; intro w _
  obtain ⟨A, rfl⟩ := exists_op_smul_eq hv w
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))

/-- Over a division ring `K` and nonempty finite `N`, `RowSpace N K` is a simple right module. -/
instance instIsSimpleModule {K : Type v} [DivisionRing K] [DecidableEq N] [Nonempty N] :
    IsSimpleModule (Matrix N N K)ᵐᵒᵖ (RowSpace N K) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨inferInstance, fun v hv w ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_op_smul_eq hv w; exact ⟨op A, hA⟩
end NonFreeAndSimple

/-! ### Inner product, squared norm, and outer product -/

section OuterProduct
variable {N : Type u} {R : Type v}
section InnerRow
variable [Fintype N]
section BasicInner
variable [AddCommMonoid R] [Mul R] [Star R] (u v : RowSpace N R)
/-- Hermitian-style scalar inner product `∑ i, star (u.toVec i) * v.toVec i` on `RowSpace N R`. -/
def innerRow : R := dotProduct (star u.toVec) v.toVec

/-- Definitional expansion of `innerRow`. -/
theorem innerRow_def : innerRow u v = dotProduct (star u.toVec) v.toVec := by rfl

/-- Sum expansion of `innerRow`. -/
theorem innerRow_eq_sum : innerRow u v = ∑ i : N, star (u.toVec i) * v.toVec i := by rfl
end BasicInner
section InnerSemi
variable [NonUnitalNonAssocSemiring R] (u v w : RowSpace N R)
/-- Conjugate symmetry of `innerRow`. -/
@[simp] theorem star_innerRow [StarRing R] : star (innerRow u v) = innerRow v u := by
  simp only [innerRow_eq_sum, star_sum, star_mul, star_star]

/-- `innerRow` vanishes when the left argument is zero. -/
@[simp] theorem innerRow_zero_left [StarAddMonoid R] : innerRow 0 v = 0 := by simp [innerRow_eq_sum]

/-- `innerRow` vanishes when the right argument is zero. -/
@[simp] theorem innerRow_zero_right [Star R] : innerRow u 0 = 0 := by simp [innerRow_eq_sum]

/-- Additivity of `innerRow` in the right argument. -/
@[simp] theorem innerRow_add_right [Star R] : innerRow u (v + w) = innerRow u v + innerRow u w := by
  simp only [innerRow_eq_sum, toVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `innerRow` in the left argument. -/
@[simp] theorem innerRow_add_left [StarAddMonoid R] :
    innerRow (u + v) w = innerRow u w + innerRow v w := by
  simp only [innerRow_eq_sum, toVec_add, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
end InnerSemi
/-- Right scalar linearity of `innerRow` for commuting scalars. -/
@[simp] theorem innerRow_smul_right {S : Type*} [Monoid S] [Semiring R] [Star R]
    [DistribMulAction S R] [SMulCommClass S R R] (s : S) (u v : RowSpace N R) :
    innerRow u (s • v) = s • innerRow u v := by
  simp only [innerRow_eq_sum, toVec_smul, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm s (star (u.toVec i)) (v.toVec i)

/-- Left conjugate-linearity of `innerRow` for central `StarModule` scalars. -/
@[simp] theorem innerRow_smul_left {S : Type*} [Monoid S] [Star S] [Semiring R] [StarRing R]
    [DistribMulAction S R] [IsScalarTower S R R] [StarModule S R] (s : S) (u v : RowSpace N R) :
    innerRow (s • u) v = star s • innerRow u v := by
  simp only [innerRow_eq_sum, toVec_smul, Pi.smul_apply, star_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc (star s) (star (u.toVec i)) (v.toVec i)

/-- Squared Euclidean norm `∑ i, Complex.normSq (u.toVec i)` of a complex row vector. -/
def normSq (u : RowSpace N ℂ) : ℝ := ∑ i : N, Complex.normSq (u.toVec i)

/-- Definitional expansion of `normSq`. -/
theorem normSq_def (u : RowSpace N ℂ) : normSq u = ∑ i : N, Complex.normSq (u.toVec i) := by rfl

/-- `normSq u` is always nonnegative. -/
theorem normSq_nonneg (u : RowSpace N ℂ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (u.toVec i)

/-- `normSq 0 = 0`. -/
@[simp, grind =] theorem normSq_zero : normSq (0 : RowSpace N ℂ) = 0 := by simp [normSq_def]

/-- `normSq u = 0` iff `u = 0`. -/
@[simp] theorem normSq_eq_zero_iff (u : RowSpace N ℂ) : normSq u = 0 ↔ u = 0 := by
  rw [normSq_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (u.toVec i)]
  exact ⟨fun h ↦ ext fun i ↦ Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- `0 < normSq u` iff `u ≠ 0`. -/
theorem normSq_pos_iff (u : RowSpace N ℂ) : 0 < normSq u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ hu ↦ hne (by simp [hu]),
    fun hu ↦ ⟨normSq_nonneg u, fun h ↦ hu ((normSq_eq_zero_iff u).mp h.symm)⟩⟩

/-- Complex self-inner product equals the real squared norm coerced to `ℂ`. -/
theorem innerRow_self_eq_ofReal_normSq (u : RowSpace N ℂ) : innerRow u u = (normSq u : ℂ) := by
  rw [innerRow_eq_sum, normSq_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ext
    (by simp [Complex.normSq_apply]) (by simp [mul_comm])

/-- `normSq u = 1` iff `innerRow u u = 1` (i.e. `dotProduct (star u.toVec) u.toVec = 1`). -/
theorem normSq_eq_one_iff_innerRow (u : RowSpace N ℂ) : normSq u = 1 ↔ innerRow u u = 1 := by
  rw [innerRow_self_eq_ofReal_normSq, ← Complex.ofReal_one, Complex.ofReal_inj]

/-- Scaling `normSq` by a complex scalar multiplies by `Complex.normSq c`. -/
theorem normSq_smul_complex (c : ℂ) (u : RowSpace N ℂ) :
    normSq (c • u) = Complex.normSq c * normSq u := by
  simp only [normSq_def, toVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

/-- Scaling `normSq` by a real scalar multiplies by `r ^ 2`. -/
theorem normSq_smul_real (r : ℝ) (u : RowSpace N ℂ) : normSq (r • u) = r ^ 2 * normSq u := by
  rw [real_smul_eq_complex_smul, normSq_smul_complex, Complex.normSq_ofReal, sq]
end InnerRow

section BasicOuter
variable [Mul R] [Star R]
/-- Standard outer product matrix `(rowOuter u v) i j = star (u.toVec i) * v.toVec j`. -/
def rowOuter (u v : RowSpace N R) : Matrix N N R := Matrix.vecMulVec (star u.toVec) v.toVec

/-- Definitional expansion of `rowOuter`. -/
theorem rowOuter_def (u v : RowSpace N R) :
    rowOuter u v = Matrix.vecMulVec (star u.toVec) v.toVec := by rfl

/-- Entrywise evaluation of `rowOuter u v`. -/
@[simp, grind =] theorem rowOuter_apply (u v : RowSpace N R) (i j : N) :
    rowOuter u v i j = star (u.toVec i) * v.toVec j := by rfl

/-- Scalar multiplication in the right argument of `rowOuter`. -/
@[simp] theorem rowOuter_smul_right {S : Type*} [SMul S R] [SMulCommClass S R R]
    (s : S) (u v : RowSpace N R) : rowOuter u (s • v) = s • rowOuter u v := by
  ext i j; simp [mul_smul_comm]

/-- Scalar multiplication in the left argument of `rowOuter`. -/
@[simp] theorem rowOuter_smul_left {S : Type*} [Star S] [SMul S R] [IsScalarTower S R R]
    [StarModule S R] (s : S) (u v : RowSpace N R) : rowOuter (s • u) v = star s • rowOuter u v := by
  ext i j; simp [star_smul, smul_mul_assoc]
end BasicOuter

section OuterAdd
variable [NonUnitalNonAssocSemiring R] (u u₁ u₂ v v₁ v₂ : RowSpace N R)
/-- `rowOuter 0 v = 0`. -/
@[simp] theorem rowOuter_zero_left [StarAddMonoid R] : rowOuter 0 v = 0 := by ext i j; simp

/-- `rowOuter u 0 = 0`. -/
@[simp] theorem rowOuter_zero_right [Star R] : rowOuter u 0 = 0 := by ext i j; simp

/-- Additivity of `rowOuter` in the left argument. -/
@[simp] theorem rowOuter_add_left [StarAddMonoid R] :
    rowOuter (u₁ + u₂) v = rowOuter u₁ v + rowOuter u₂ v := by ext i j; simp [add_mul]

/-- Additivity of `rowOuter` in the right argument. -/
@[simp] theorem rowOuter_add_right [Star R] :
    rowOuter u (v₁ + v₂) = rowOuter u v₁ + rowOuter u v₂ := by ext i j; simp [mul_add]
end OuterAdd

/-- Conjugate transpose (`star`) reverses the arguments of `rowOuter`. -/
@[simp] theorem star_rowOuter [Mul R] [StarMul R] (u v : RowSpace N R) :
    star (rowOuter u v) = rowOuter v u := by ext i j; simp [Matrix.star_apply, star_mul]

/-- Every diagonal outer product `rowOuter u u` is self-adjoint. -/
theorem isSelfAdjoint_rowOuter_self [Mul R] [StarMul R] (u : RowSpace N R) :
    IsSelfAdjoint (rowOuter u u) := star_rowOuter u u

/-- Right matrix action pulls out on the right of `rowOuter`. -/
@[simp] theorem rowOuter_op_smul_right [Fintype N] [NonUnitalSemiring R] [Star R]
    (u v : RowSpace N R) (A : Matrix N N R) : rowOuter u (op A • v) = rowOuter u v * A := by
  rw [rowOuter_def, toVec_op_smul, ← Matrix.vecMulVec_mul]; rfl

/-- Right matrix action pulls out on the left of `rowOuter` as `star A * ...`. -/
@[simp] theorem rowOuter_op_smul_left [Fintype N] [NonUnitalSemiring R] [StarRing R]
    (u v : RowSpace N R) (A : Matrix N N R) : rowOuter (op A • u) v = star A * rowOuter u v := by
  rw [← star_rowOuter, rowOuter_op_smul_right, star_mul, star_rowOuter]

/-- Right action of the rank-one matrix `rowOuter u v` on `w` over a commutative semiring. -/
theorem op_smul_rowOuter [Fintype N] [CommSemiring R] [Star R] (u v w : RowSpace N R) :
    op (rowOuter u v) • w = innerRow u w • v := by
  ext j; rw [toVec_op_smul, rowOuter_def, Matrix.vecMul_vecMulVec, Pi.smul_apply, toVec_smul,
    Pi.smul_apply, dotProduct_comm, innerRow_def]

/-- Product of two rank-one outer products over a commutative semiring. -/
theorem rowOuter_mul_rowOuter [Fintype N] [CommSemiring R] [Star R] (u v w x : RowSpace N R) :
    rowOuter u v * rowOuter w x = innerRow w v • rowOuter u x := by
  ext i j; simp only [Matrix.mul_apply, rowOuter_apply, Matrix.smul_apply, smul_eq_mul,
    innerRow_eq_sum]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The trace of `rowOuter u v` equals `innerRow u v`. -/
@[simp] theorem trace_rowOuter [Fintype N] [AddCommMonoid R] [Mul R] [Star R]
    (u v : RowSpace N R) : Matrix.trace (rowOuter u v) = innerRow u v := by rfl

/-- Over a `*`-ring without zero divisors, `rowOuter u v = 0` iff `u = 0` or `v = 0`. -/
theorem rowOuter_eq_zero_iff [NonUnitalNonAssocRing R] [NoZeroDivisors R] [StarRing R]
    (u v : RowSpace N R) : rowOuter u v = 0 ↔ u = 0 ∨ v = 0 := by
  rw [rowOuter_def, Matrix.vecMulVec_eq_zero]
  exact ⟨fun h ↦ h.elim (fun hu ↦ Or.inl ((eq_zero_iff_toVec u).mpr
      (by simpa using congrArg star hu))) (fun hv ↦ Or.inr ((eq_zero_iff_toVec v).mpr hv)),
    fun h ↦ h.elim (fun hu ↦ Or.inl (by simp [hu])) (fun hv ↦ Or.inr (by simp [hv]))⟩

/-- Over a `*`-ring without zero divisors, `rowOuter u u = 0` iff `u = 0`. -/
@[simp] theorem rowOuter_self_eq_zero_iff [NonUnitalNonAssocRing R] [NoZeroDivisors R]
    [StarRing R] (u : RowSpace N R) : rowOuter u u = 0 ↔ u = 0 := by
  rw [rowOuter_eq_zero_iff, or_self]
end OuterProduct

/-! ### Standard Hermitian form and classification -/

section GeneralStarRing
variable (N : Type u) (R : Type v) [Fintype N] [DecidableEq N] [Ring R] [StarRing R]
/-- Standard `Matrix N N R`-valued `*`-Hermitian form `h u v = rowOuter u v` on `RowSpace N R`. -/
def rowHermitianForm : TauCeti.StarHermitianForm (Matrix N N R) (RowSpace N R) where
  toFun u v := rowOuter u v
  map_add_right' u v₁ v₂ := rowOuter_add_right u v₁ v₂
  map_op_smul_right' u v A := rowOuter_op_smul_right u v A
  star_apply' u v := star_rowOuter u v

/-- Definitional formula for `rowHermitianForm`. -/
theorem rowHermitianForm_def :
    (rowHermitianForm N R : RowSpace N R → RowSpace N R → Matrix N N R) = rowOuter := by rfl

/-- The standard Hermitian form `rowHermitianForm N R` is invertible (including empty `N`). -/
theorem isInvertible_rowHermitianForm : (rowHermitianForm N R).IsInvertible := by
  rw [TauCeti.StarHermitianForm.isInvertible_def]
  by_cases hN : IsEmpty N
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      fun _ ↦ ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hN
    refine ⟨fun u₁ u₂ h ↦ ext fun i ↦ ?_, fun f ↦ ?_⟩
    · have hv := congrFun (congrFun (DFunLike.congr_fun h (single i₀ (1 : R))) i) i₀
      simp only [TauCeti.StarHermitianForm.toDual_apply, rowHermitianForm, rowOuter_apply,
        toVec_single_eq, mul_one] at hv
      simpa using congrArg star hv
    · refine ⟨ofVec fun i ↦ star ((f (single i₀ (1 : R))) i i₀), LinearMap.ext fun v ↦ ?_⟩
      ext i j
      have hfv : f v = f (single i₀ (1 : R)) * rowEmbed i₀ v := by
        conv_lhs => rw [← op_rowEmbed_smul_single i₀ v]
        simpa [MulOpposite.smul_eq_mul_unop] using
          f.map_smul (op (rowEmbed i₀ v)) (single i₀ (1 : R))
      rw [TauCeti.StarHermitianForm.toDual_apply, hfv, Matrix.mul_apply]
      simp [rowHermitianForm, rowEmbed_apply]
end GeneralStarRing

private lemma mul_mul_apply_single {N : Type u} {R : Type v} [Fintype N] [Ring R]
    (A M B : Matrix N N R) {p q i j : N}
    (hA : ∀ k, k ≠ p → A i k = 0) (hB : ∀ k, k ≠ q → B k j = 0) :
    (A * M * B) i j = A i p * M p q * B q j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q (fun k _ hk ↦ by simp [hB k hk])
    (fun h ↦ (h (Finset.mem_univ q)).elim)]
  rw [Matrix.mul_apply, Finset.sum_eq_single p (fun k _ hk ↦ by simp [hA k hk])
    (fun h ↦ (h (Finset.mem_univ p)).elim)]

section HermitianFormLemmas
variable {N : Type u} {R : Type v} [Fintype N] [DecidableEq N] [Ring R] [StarRing R]
/-- Evaluation of `rowHermitianForm N R`. -/
@[simp, grind =] theorem rowHermitianForm_apply (u v : RowSpace N R) :
    rowHermitianForm N R u v = rowOuter u v := by rfl

/-- Over a `*`-ring without zero divisors, `rowHermitianForm N R u u = 0 ↔ u = 0`. -/
theorem rowHermitianForm_self_eq_zero_iff [NoZeroDivisors R] (u : RowSpace N R) :
    rowHermitianForm N R u u = 0 ↔ u = 0 := rowOuter_self_eq_zero_iff u

variable (h : TauCeti.StarHermitianForm (Matrix N N R) (RowSpace N R))
/-- For any `*`-Hermitian form `h`, `(h (single i 1) (single i 1)) i i` is independent of `i`. -/
theorem hermitianForm_diag_single_eq (i j : N) :
    h (single i (1 : R)) (single i (1 : R)) i i = h (single j (1 : R)) (single j (1 : R)) j j := by
  have hij : op (Matrix.single i j (1 : R)) • single i (1 : R) = single j (1 : R) := by
    rw [op_single_smul, toVec_single_eq, one_mul]
  rw [← hij, h.op_smul_right, h.op_smul_left, mul_mul_apply_single _ _ _ (p := i) (q := i)
    (fun k hk ↦ by simp [Matrix.star_apply, Matrix.single, hk.symm])
    (fun k hk ↦ by simp [Matrix.single, hk.symm])]
  simp [Matrix.star_apply, Matrix.single]

/-- General entrywise classification over any `*`-ring `R`: every `*`-Hermitian form `h` on
`RowSpace N R` satisfies `(h u v) i j = star (u.toVec i) * c * v.toVec j`. -/
theorem hermitianForm_apply_entry (i₀ : N) (u v : RowSpace N R) (i j : N) :
    h u v i j =
      star (u.toVec i) * h (single i₀ (1 : R)) (single i₀ (1 : R)) i₀ i₀ * v.toVec j := by
  conv_lhs => rw [← op_rowEmbed_smul_single i₀ u, ← op_rowEmbed_smul_single i₀ v]
  rw [h.op_smul_right, h.op_smul_left, mul_mul_apply_single _ _ _ (p := i₀) (q := i₀)
    (fun k hk ↦ by simp [Matrix.star_apply, rowEmbed_apply, hk])
    (fun k hk ↦ by simp [rowEmbed_apply, hk])]
  simp [Matrix.star_apply, rowEmbed_apply]

/-- The diagonal scalar `h (single i₀ 1) (single i₀ 1) i₀ i₀` is self-adjoint in `R`. -/
theorem isSelfAdjoint_hermitianForm_diag (i₀ : N) :
    IsSelfAdjoint (h (single i₀ (1 : R)) (single i₀ (1 : R)) i₀ i₀) := by
  have hdiag := congrFun (congrFun (h.isSelfAdjoint_diag (single i₀ (1 : R))) i₀) i₀
  simpa [IsSelfAdjoint, Matrix.star_apply] using hdiag
end HermitianFormLemmas

private lemma complex_eq_ofReal_re_of_isSelfAdjoint {c : ℂ} (hc : IsSelfAdjoint c) :
    c = (c.re : ℂ) := by
  have him := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext rfl (by simp; linarith)

section ComplexClassification
variable (N : Type u) [Fintype N] [DecidableEq N] [Nonempty N]
/-- Real-linear equivalence classifying every `Matrix N N ℂ`-valued `*`-Hermitian form on
`RowSpace N ℂ` as a unique real scalar multiple of `rowHermitianForm N ℂ`. -/
noncomputable def hermitianFormEquivReal :
    TauCeti.StarHermitianForm (Matrix N N ℂ) (RowSpace N ℂ) ≃ₗ[ℝ] ℝ where
  toFun h := (h (single (Classical.arbitrary N) (1 : ℂ)) (single (Classical.arbitrary N) (1 : ℂ))
    (Classical.arbitrary N) (Classical.arbitrary N)).re
  invFun x := x • rowHermitianForm N ℂ
  map_add' _ _ := by simp
  map_smul' r h := by
    simp only [TauCeti.StarHermitianForm.smul_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply,
      smul_eq_mul]
  left_inv h := by
    let i₀ := Classical.arbitrary N; ext u v i j
    rw [TauCeti.StarHermitianForm.smul_apply, Matrix.smul_apply, rowHermitianForm_apply,
      rowOuter_apply, Complex.real_smul, hermitianForm_apply_entry h i₀ u v i j]
    have hc := complex_eq_ofReal_re_of_isSelfAdjoint (isSelfAdjoint_hermitianForm_diag h i₀)
    conv_rhs => rw [hc]
    ring
  right_inv x := by simp [Complex.real_smul, toVec_single_eq]
end ComplexClassification

section ComplexClassificationLemmas
variable {N : Type u} [Fintype N] [DecidableEq N] [Nonempty N]
variable (h : TauCeti.StarHermitianForm (Matrix N N ℂ) (RowSpace N ℂ))
/-- Definitional formula for `hermitianFormEquivReal`. -/
theorem hermitianFormEquivReal_def : hermitianFormEquivReal N h =
    (h (single (Classical.arbitrary N) (1 : ℂ)) (single (Classical.arbitrary N) (1 : ℂ))
      (Classical.arbitrary N) (Classical.arbitrary N)).re := by rfl

/-- Evaluation of `hermitianFormEquivReal` using any index `i : N`. -/
theorem hermitianFormEquivReal_apply_at (i : N) :
    hermitianFormEquivReal N h = (h (single i (1 : ℂ)) (single i (1 : ℂ)) i i).re := by
  rw [hermitianFormEquivReal_def, hermitianForm_diag_single_eq h (Classical.arbitrary N) i]

/-- Every complex `*`-Hermitian form equals a real multiple of `rowHermitianForm N ℂ`. -/
theorem hermitianForm_eq_smul_rowHermitianForm :
    h = hermitianFormEquivReal N h • rowHermitianForm N ℂ :=
  ((hermitianFormEquivReal N).symm_apply_apply h).symm

/-- Inverse evaluation of `hermitianFormEquivReal`. -/
@[simp, grind =] theorem hermitianFormEquivReal_symm_apply (x : ℝ) :
    (hermitianFormEquivReal N).symm x = x • rowHermitianForm N ℂ := by rfl

/-- `hermitianFormEquivReal` maps the standard form `rowHermitianForm N ℂ` to `1`. -/
@[simp] theorem hermitianFormEquivReal_rowHermitianForm :
    hermitianFormEquivReal N (rowHermitianForm N ℂ) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty N›; rw [hermitianFormEquivReal_apply_at _ i]; simp [toVec_single_eq]

/-- Existence and uniqueness of the real multiple classifying a complex `*`-Hermitian form. -/
theorem existsUnique_real_smul_rowHermitianForm : ∃! x : ℝ, h = x • rowHermitianForm N ℂ := by
  refine ⟨hermitianFormEquivReal N h, hermitianForm_eq_smul_rowHermitianForm h, fun x hx ↦ ?_⟩
  rw [hx, map_smul, hermitianFormEquivReal_rowHermitianForm, smul_eq_mul, mul_one]

/-- A real scalar multiple `x • rowHermitianForm N ℂ` is invertible iff `x ≠ 0`. -/
theorem isInvertible_iff_real_ne_zero (x : ℝ) :
    (x • rowHermitianForm N ℂ).IsInvertible ↔ x ≠ 0 := by
  rw [TauCeti.StarHermitianForm.isInvertible_smul_iff]
  exact ⟨fun h' ↦ h'.1, fun hx ↦ ⟨hx, isInvertible_rowHermitianForm N ℂ⟩⟩

/-- Invertibility of `h` is equivalent to `hermitianFormEquivReal N h ≠ 0`. -/
theorem isInvertible_hermitianForm_iff : h.IsInvertible ↔ hermitianFormEquivReal N h ≠ 0 := by
  conv_lhs => rw [hermitianForm_eq_smul_rowHermitianForm h]
  exact isInvertible_iff_real_ne_zero (hermitianFormEquivReal N h)
end ComplexClassificationLemmas

/-! ### Real collinearity and unitary Lie algebra eigenvector bridge -/

section RealCollinearityAndUnitary
variable {N : Type u}

/-- Real collinearity characterization for arbitrary `N` (without finiteness): for `u ≠ 0`,
`rowOuter u v` is self-adjoint iff `v` is a real scalar multiple of `u`. -/
theorem exists_real_smul_of_rowOuter_star_eq {u v : RowSpace N ℂ} (hu : u ≠ 0) :
    star (rowOuter u v) = rowOuter u v ↔ ∃ r : ℝ, v = r • u := by
  refine ⟨fun hstar ↦ ?_, fun ⟨r, hr⟩ ↦ by
    rw [hr, real_smul_eq_complex_smul, rowOuter_smul_right, star_smul, Complex.star_def,
      Complex.conj_ofReal, star_rowOuter]⟩
  have heq : rowOuter v u = rowOuter u v := by simpa [star_rowOuter] using hstar
  obtain ⟨i₀, hi₀⟩ := (ne_zero_iff_exists u).mp hu
  let c : ℂ := v.toVec i₀ / u.toVec i₀
  have hsu : star (u.toVec i₀) ≠ 0 := fun h ↦ hi₀ (by simpa using congrArg star h)
  have hc_star : star c = c := by
    rw [show star c = star (v.toVec i₀) / star (u.toVec i₀) by simp [c, star_div₀],
      div_eq_div_iff hsu hi₀]
    exact (congrFun (congrFun heq i₀) i₀).trans (mul_comm _ _)
  have hc_real := complex_eq_ofReal_re_of_isSelfAdjoint hc_star
  refine ⟨c.re, ext fun j ↦ ?_⟩
  have hj : star (v.toVec i₀) * u.toVec j = star (u.toVec i₀) * v.toVec j :=
    congrFun (congrFun heq i₀) j
  have hmul : star (u.toVec i₀) * v.toVec j = star (u.toVec i₀) * ((c.re : ℂ) * u.toVec j) := by
    rw [← hc_real, ← hc_star, ← hj]; simp only [c, star_div₀]; field_simp [hsu]
  simpa [Complex.real_smul] using mul_left_cancel₀ hsu hmul

/-- `IsSelfAdjoint` formulation of `exists_real_smul_of_rowOuter_star_eq`. -/
theorem rowOuter_isSelfAdjoint_iff {u v : RowSpace N ℂ} (hu : u ≠ 0) :
    IsSelfAdjoint (rowOuter u v) ↔ ∃ r : ℝ, v = r • u := exists_real_smul_of_rowOuter_star_eq hu

/-- Anchor-map collinearity theorem (without finiteness on `N`): for nonzero
`φ : L →ₗ[ℝ] RowSpace N ℂ`, all pairwise outer products `rowOuter (φ x) (φ y)` are self-adjoint
iff `φ x = μ x • v₀` for some nonzero `v₀ : RowSpace N ℂ` and nonzero `μ : L →ₗ[ℝ] ℝ`. -/
theorem forall_isSelfAdjoint_rowOuter_iff {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L →ₗ[ℝ] RowSpace N ℂ} (hφ : φ ≠ 0) :
    (∀ x y : L, IsSelfAdjoint (rowOuter (φ x) (φ y))) ↔
      ∃ (v₀ : RowSpace N ℂ) (μ : L →ₗ[ℝ] ℝ), v₀ ≠ 0 ∧ μ ≠ 0 ∧ ∀ x : L, φ x = μ x • v₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨v₀, μ, _, _, hfac⟩ x y ↦ by
    rw [hfac x, hfac y, real_smul_eq_complex_smul, real_smul_eq_complex_smul, rowOuter_smul_left,
      rowOuter_smul_right]; change star _ = _; simp [star_smul, star_rowOuter]⟩
  have hex : ∃ x₀ : L, φ x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex; obtain ⟨i₀, hi₀⟩ := (ne_zero_iff_exists (φ x₀)).mp hx₀
  let v₀ : RowSpace N ℂ := φ x₀
  let μ : L →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ((φ x).toVec i₀ / v₀.toVec i₀).re
      map_add' := fun x y ↦ by simp [map_add, add_div]
      map_smul' := fun r x ↦ by
        simp only [map_smul, real_smul_eq_complex_smul, toVec_smul, Pi.smul_apply, smul_eq_mul,
          mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, RingHom.id_apply] }
  have hfac : ∀ x : L, φ x = μ x • v₀ := fun x ↦ by
    obtain ⟨r, hr⟩ := (exists_real_smul_of_rowOuter_star_eq hx₀).mp (h x₀ x)
    have hμr : μ x = r := by
      change ((φ x).toVec i₀ / v₀.toVec i₀).re = r
      rw [hr, real_smul_eq_complex_smul, toVec_smul, Pi.smul_apply, smul_eq_mul,
        mul_div_cancel_right₀ _ hi₀, Complex.ofReal_re]
    rw [hμr, hr]
  exact ⟨v₀, μ, hx₀, fun hμ0 ↦ hx₀ (by rw [hfac x₀, hμ0, LinearMap.zero_apply, zero_smul]), hfac⟩

section FiniteCollinearity
variable [Fintype N]
/-- Explicit finite-index formula: if `u ≠ 0` and `star (rowOuter u v) = rowOuter u v`, then `v`
equals `((innerRow u v).re / normSq u) • u`. -/
theorem eq_real_smul_of_rowOuter_star_eq {u v : RowSpace N ℂ} (hu : u ≠ 0)
    (hstar : star (rowOuter u v) = rowOuter u v) : v = ((innerRow u v).re / normSq u) • u := by
  obtain ⟨r, hr⟩ := (exists_real_smul_of_rowOuter_star_eq hu).mp hstar
  have hnorm_pos : 0 < normSq u := (normSq_pos_iff u).mpr hu
  have hr_eq : (innerRow u v).re / normSq u = r := by
    rw [hr, real_smul_eq_complex_smul, innerRow_smul_right, innerRow_self_eq_ofReal_normSq,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_cancel_right₀ _ hnorm_pos.ne']
  rw [hr_eq, hr]

/-- Normalized anchor-map collinearity theorem: pairwise outer products are self-adjoint iff `φ`
factors through a unit vector `v₀` (`normSq v₀ = 1`) via a nonzero `μ : L →ₗ[ℝ] ℝ`. -/
theorem forall_isSelfAdjoint_rowOuter_unit_iff {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : L →ₗ[ℝ] RowSpace N ℂ} (hφ : φ ≠ 0) :
    (∀ x y : L, IsSelfAdjoint (rowOuter (φ x) (φ y))) ↔
      ∃ (v₀ : RowSpace N ℂ) (μ : L →ₗ[ℝ] ℝ), normSq v₀ = 1 ∧ μ ≠ 0 ∧ ∀ x : L, φ x = μ x • v₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨v₀, μ, hnorm, hμ, hfac⟩ ↦ (forall_isSelfAdjoint_rowOuter_iff hφ).mpr
    ⟨v₀, μ, (normSq_pos_iff v₀).mp (by rw [hnorm]; exact zero_lt_one), hμ, hfac⟩⟩
  obtain ⟨w, ν, hw, hν, hfac⟩ := (forall_isSelfAdjoint_rowOuter_iff hφ).mp h
  have hpos : 0 < normSq w := (normSq_pos_iff w).mpr hw
  let s : ℝ := Real.sqrt (normSq w); have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  refine ⟨s⁻¹ • w, s • ν, ?_, fun hsν ↦ hν ((smul_eq_zero.mp hsν).resolve_left hs_pos.ne'),
    fun x ↦ ?_⟩
  · simp only [normSq_smul_real, inv_pow, s, Real.sq_sqrt hpos.le]; exact inv_mul_cancel₀ hpos.ne'
  · rw [hfac x, LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_comm s (ν x), mul_assoc,
      mul_inv_cancel₀ hs_pos.ne', mul_one]

/-- Eigenvector equation equivalence between `op X • v = μ • v` and `v.toVec ᵥ* X = μ • v.toVec`. -/
theorem op_smul_eq_smul_iff {S R : Type*} [NonUnitalNonAssocSemiring R] [SMul S R]
    (X : Matrix N N R) (v : RowSpace N R) (μ : S) :
    op X • v = μ • v ↔ v.toVec ᵥ* X = μ • v.toVec :=
  ⟨fun h ↦ congrArg toVec h, fun h ↦ ext fun j ↦ congrFun h j⟩

section UnitaryBridge
variable [DecidableEq N]
/-- Every eigenvalue of `X ∈ LieAlgebra.Unitary.u N` acting on `RowSpace N ℂ` has real part `0`. -/
theorem eigenvalue_re_eq_zero_of_op_smul_eq_smul {X : Matrix N N ℂ}
    (hX : X ∈ LieAlgebra.Unitary.u N) {v : RowSpace N ℂ} (hv : v ≠ 0) {μ : ℂ}
    (hμ : op X • v = μ • v) : μ.re = 0 :=
  LieAlgebra.Unitary.eigenvalue_re_eq_zero_of_vecMul_eq_smul hX
    ((ne_zero_iff_toVec v).mp hv) ((op_smul_eq_smul_iff X v μ).mp hμ)

/-- Every eigenvalue `μ` of `X ∈ LieAlgebra.Unitary.u N` on `RowSpace N ℂ` equals `μ.im * I`. -/
theorem eq_im_mul_I_of_op_smul_eq_smul {X : Matrix N N ℂ}
    (hX : X ∈ LieAlgebra.Unitary.u N) {v : RowSpace N ℂ} (hv : v ≠ 0) {μ : ℂ}
    (hμ : op X • v = μ • v) : μ = (μ.im : ℂ) * Complex.I :=
  LieAlgebra.Unitary.eq_im_mul_I_of_vecMul_eq_smul hX
    ((ne_zero_iff_toVec v).mp hv) ((op_smul_eq_smul_iff X v μ).mp hμ)

/-- Every eigenvalue of `X ∈ LieAlgebra.Unitary.u N` on `RowSpace N ℂ` is purely imaginary. -/
theorem exists_imag_of_op_smul_eq_smul {X : Matrix N N ℂ}
    (hX : X ∈ LieAlgebra.Unitary.u N) {v : RowSpace N ℂ} (hv : v ≠ 0) {μ : ℂ}
    (hμ : op X • v = μ • v) : ∃ r : ℝ, μ = (r : ℂ) * Complex.I :=
  LieAlgebra.Unitary.exists_imag_of_vecMul_eq_smul hX
    ((ne_zero_iff_toVec v).mp hv) ((op_smul_eq_smul_iff X v μ).mp hμ)

/-- For `X ∈ LieAlgebra.Unitary.u N` and `v : RowSpace N ℂ`, `rowOuter (op X • v) v` is
self-adjoint iff `op X • v = 0`. -/
theorem isSelfAdjoint_rowOuter_op_smul_iff {X : Matrix N N ℂ}
    (hX : X ∈ LieAlgebra.Unitary.u N) (v : RowSpace N ℂ) :
    IsSelfAdjoint (rowOuter (op X • v) v) ↔ op X • v = 0 := by
  refine ⟨fun hsa ↦ ?_, fun h0 ↦ by rw [h0, rowOuter_zero_left]; exact star_zero _⟩
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · have hsa' : star (rowOuter v (op X • v)) = rowOuter v (op X • v) := by
      rw [star_rowOuter]; exact hsa.symm.trans (star_rowOuter (op X • v) v)
    obtain ⟨r, hr⟩ := (exists_real_smul_of_rowOuter_star_eq hv).mp hsa'
    rw [real_smul_eq_complex_smul] at hr
    have hre := eigenvalue_re_eq_zero_of_op_smul_eq_smul hX hv hr
    simp only [Complex.ofReal_re] at hre
    rw [hr, hre, Complex.ofReal_zero, zero_smul]
end UnitaryBridge
end FiniteCollinearity
end RealCollinearityAndUnitary

/-! ### Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section FinTwoWitnesses
/-- Concrete witness: `RowSpace (Fin 2) ℂ` is projective over `(Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ`. -/
theorem projective_rowSpace_fin_two :
    Module.Projective (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ (RowSpace (Fin 2) ℂ) := instModuleProjective

/-- Concrete witness: `RowSpace (Fin 2) ℂ` is simple over `(Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ`. -/
theorem isSimpleModule_rowSpace_fin_two :
    IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ (RowSpace (Fin 2) ℂ) := instIsSimpleModule

/-- Concrete witness: `RowSpace (Fin 2) ℂ` is not free over `(Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ`. -/
theorem not_free_rowSpace_fin_two :
    ¬ Module.Free (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ (RowSpace (Fin 2) ℂ) :=
  not_free_of_one_lt_card (by decide)

/-- Concrete positive witness: `rowHermitianForm (Fin 2) ℂ` is invertible. -/
theorem isInvertible_rowHermitianForm_fin_two : (rowHermitianForm (Fin 2) ℂ).IsInvertible :=
  isInvertible_rowHermitianForm (Fin 2) ℂ

/-- Concrete negative witness: `(0 : ℝ) • rowHermitianForm (Fin 2) ℂ` is not invertible. -/
theorem not_isInvertible_zero_smul_rowHermitianForm_fin_two :
    ¬ ((0 : ℝ) • rowHermitianForm (Fin 2) ℂ).IsInvertible := by
  rw [isInvertible_iff_real_ne_zero]; exact not_not.mpr rfl

/-- Concrete positive witness: collinear real multiples yield a self-adjoint outer product. -/
theorem isSelfAdjoint_rowOuter_collinear_fin_two :
    IsSelfAdjoint
      (rowOuter (single (0 : Fin 2) (1 : ℂ)) ((2 : ℝ) • single (0 : Fin 2) (1 : ℂ))) := by
  have h0 : single (0 : Fin 2) (1 : ℂ) ≠ 0 := by simp
  exact (rowOuter_isSelfAdjoint_iff h0).mpr ⟨2, rfl⟩

/-- Concrete negative witness: `single 0 1` and `single 1 1` have non-self-adjoint `rowOuter`. -/
theorem not_isSelfAdjoint_rowOuter_basis_fin_two :
    ¬ IsSelfAdjoint (rowOuter (single (0 : Fin 2) (1 : ℂ)) (single (1 : Fin 2) (1 : ℂ))) := by
  intro hsa; have h01 := congrFun (congrFun hsa 0) 1; simp [Matrix.star_apply, toVec_single] at h01
end FinTwoWitnesses

end RowSpace

end Matrix
