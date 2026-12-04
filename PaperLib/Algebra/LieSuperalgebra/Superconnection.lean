module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Berezinian
public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct

import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Parity-Graded Block Supermatrices, Koszul Tensor Actions, and Superconnections

This module develops three foundational algebraic structures in supergeometry over a commutative
ring `R`:

1. **Parity-graded block supermatrices (`matrixParitySubmodule`)**: for `p : ι → ZMod 2` and
   internally `ZMod 2`-graded `R`-algebra `(A, 𝒜)`, `matrixParitySubmodule p 𝒜 γ` consists of
   matrices `M` with `M i j ∈ 𝒜 (p i + p j + γ)`, yielding `DirectSum.Decomposition`,
   `GradedAlgebra`, and `LieSuperalgebra` (`gl(p; 𝒜)`). The parity-graded supertrace
   `matrixParitySupertrace p γ M = ∑ i, koszulSign (p i) (γ + 1) • M i i` vanishes on
   homogeneous supercommutators when `𝒜` is supercommutative, and its kernel `slParitySubmodule p 𝒜`
   forms a graded Lie subsuperalgebra `sl(p; 𝒜)`.
2. **Koszul tensor multiplication (`koszulEndAction`)**: on
   `(ℱ ⊗[R] Module.End R V) ⊗ (ℱ ⊗[R] V)` with total-parity grading `tensorGrading ℱ_gr 𝒱`,
   `koszulEndAction ℱ_gr 𝒱 (f ⊗ₜ M) (g ⊗ₜ v) = koszulSign d_M d_g • ((f * g) ⊗ₜ (M v))`
   satisfies Koszul composition, supercommutator, and derivation-supercommutator laws.
3. **Reduced superconnections and superconnections (`ReducedSuperconnection`, `Superconnection`)**:
   covariant derivatives along a `ZMod 2`-graded family `𝒟 : ZMod 2 → Submodule R (ℱ →ₗ[R] ℱ)`
   (not necessarily closed under supercommutators), curvature
   `R(D₁, D₂) = [conn_{D₁}, conn_{D₂}]_s - conn_{[D₁, D₂]_s}` whenever `[D₁, D₂]_s ∈ 𝒟 (d₁ + d₂)`,
   `ℱ`-tensoriality, graded skew-symmetry, construction from connection 1-forms, and witnesses.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace Superalgebra
open PaperLib.Superalgebra

private lemma zmod2_self_add (x : ZMod 2) : x + x = 0 := by
  rcases eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma zmod2_one_add_add_one (j : ZMod 2) : (1 : ZMod 2) + j + 1 = j := by
  rw [add_right_comm, zmod2_self_add, zero_add]

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]

private lemma units_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) ∧ a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]

private lemma units_smul_tmul {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (u : ℤˣ) (x : M) (y : N) :
    (u • x) ⊗ₜ[R] y = u • (x ⊗ₜ[R] y) ∧ x ⊗ₜ[R] (u • y) = u • (x ⊗ₜ[R] y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [Units.neg_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

private lemma units_smul_module_smul {A E : Type*} [Ring A] [AddCommGroup E] [Module A E]
    (u : ℤˣ) (a : A) (m : E) : (u • a) • m = u • (a • m) ∧ a • (u • m) = u • (a • m) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]

private lemma units_smul_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul, hx]

/-! ### Part 1: Parity-graded block supermatrices and parity-graded supertrace -/

section ParitySupermatrices

section SubmoduleAndDecomp
variable {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- The `R`-submodule of parity-`γ` block supermatrices in `Matrix ι ι A` with respect to an
index parity assignment `p : ι → ZMod 2`, consisting of matrices `M` satisfying
`M i j ∈ 𝒜 (p i + p j + γ)` for all `i, j : ι`. -/
def matrixParitySubmodule (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A) (γ : ZMod 2) :
    Submodule R (Matrix ι ι A) where
  carrier := {M | ∀ i j, M i j ∈ 𝒜 (p i + p j + γ)}
  zero_mem' _ _ := zero_mem _
  add_mem' h₁ h₂ i j := add_mem (h₁ i j) (h₂ i j)
  smul_mem' r _ h i j := Submodule.smul_mem _ r (h i j)

/-- Definitional unfolding of `matrixParitySubmodule p 𝒜 γ`. -/
theorem matrixParitySubmodule_def (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A) (γ : ZMod 2) :
    (matrixParitySubmodule p 𝒜 γ : Set (Matrix ι ι A)) =
      {M | ∀ i j, M i j ∈ 𝒜 (p i + p j + γ)} := rfl

/-- Membership in `matrixParitySubmodule p 𝒜 γ` is entrywise membership in `𝒜 (p i + p j + γ)`. -/
@[simp, grind =]
theorem mem_matrixParitySubmodule_iff {p : ι → ZMod 2} {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2}
    {M : Matrix ι ι A} :
    M ∈ matrixParitySubmodule p 𝒜 γ ↔ ∀ i j, M i j ∈ 𝒜 (p i + p j + γ) := Iff.rfl

/-- The parity-`γ` homogeneous component of `M : Matrix ι ι A`, projecting each `(i, j)` entry
onto `𝒜 (p i + p j + γ)`. -/
def matrixParityPart (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (γ : ZMod 2) (M : Matrix ι ι A) : Matrix ι ι A :=
  Matrix.of fun i j ↦ proj 𝒜 (p i + p j + γ) (M i j)

/-- Definitional unfolding of `matrixParityPart p 𝒜 γ M`. -/
theorem matrixParityPart_def (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (γ : ZMod 2) (M : Matrix ι ι A) :
    matrixParityPart p 𝒜 γ M = Matrix.of fun i j ↦ proj 𝒜 (p i + p j + γ) (M i j) := rfl

/-- Entrywise evaluation of `matrixParityPart p 𝒜 γ M`. -/
@[simp, grind =]
theorem matrixParityPart_apply (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (γ : ZMod 2) (M : Matrix ι ι A) (i j : ι) :
    matrixParityPart p 𝒜 γ M i j = proj 𝒜 (p i + p j + γ) (M i j) := rfl

/-- `matrixParityPart p 𝒜 γ M` lies in `matrixParitySubmodule p 𝒜 γ`. -/
theorem matrixParityPart_mem (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (γ : ZMod 2) (M : Matrix ι ι A) :
    matrixParityPart p 𝒜 γ M ∈ matrixParitySubmodule p 𝒜 γ :=
  fun _ _ ↦ proj_mem 𝒜 _ _

/-- Every matrix decomposes as the sum of its even and odd `matrixParityPart` components. -/
@[simp, grind =]
theorem matrixParityPart_zero_add_one (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (M : Matrix ι ι A) :
    matrixParityPart p 𝒜 0 M + matrixParityPart p 𝒜 1 M = M := by
  ext i j; rw [Matrix.add_apply, matrixParityPart_apply, matrixParityPart_apply]
  rcases eq_zero_or_eq_one (p i + p j) with h | h
  · rw [h, zero_add, zero_add, proj_zero_add_proj_one]
  · rw [h, add_zero, zmod2_self_add, add_comm, proj_zero_add_proj_one]

/-- `matrixParityPart p 𝒜 γ` fixes matrices already in `matrixParitySubmodule p 𝒜 γ`. -/
theorem matrixParityPart_of_mem (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {γ : ZMod 2} {M : Matrix ι ι A}
    (hM : M ∈ matrixParitySubmodule p 𝒜 γ) : matrixParityPart p 𝒜 γ M = M := by
  ext i j; exact proj_of_mem_same 𝒜 (hM i j)

/-- `matrixParityPart p 𝒜 γ₂` vanishes on matrices in `matrixParitySubmodule p 𝒜 γ₁` when
`γ₁ ≠ γ₂`. -/
theorem matrixParityPart_eq_zero_of_ne (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {γ₁ γ₂ : ZMod 2} {M : Matrix ι ι A}
    (hM : M ∈ matrixParitySubmodule p 𝒜 γ₁) (hne : γ₁ ≠ γ₂) :
    matrixParityPart p 𝒜 γ₂ M = 0 := by
  ext i j; exact proj_of_mem_ne 𝒜 (hM i j) fun h ↦ hne (add_left_cancel h)

/-- Computable internal `ZMod 2`-decomposition of `Matrix ι ι A` with respect to index parities
`p : ι → ZMod 2`. -/
instance instDecompositionMatrixParitySubmodule (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] : DirectSum.Decomposition (matrixParitySubmodule p 𝒜) :=
  let mkPart (γ : ZMod 2) : Matrix ι ι A →ₗ[R] ↥(matrixParitySubmodule p 𝒜 γ) :=
    ({ toFun := matrixParityPart p 𝒜 γ, map_add' := fun _ _ ↦ by ext; simp,
       map_smul' := fun _ _ ↦ by ext; simp } : Matrix ι ι A →ₗ[R] Matrix ι ι A).codRestrict
      (matrixParitySubmodule p 𝒜 γ) (matrixParityPart_mem p 𝒜 γ)
  DirectSum.Decomposition.ofLinearMap (matrixParitySubmodule p 𝒜)
    ((DirectSum.lof R (ZMod 2) (fun γ ↦ ↥(matrixParitySubmodule p 𝒜 γ)) 0).comp (mkPart 0) +
      (DirectSum.lof R (ZMod 2) (fun γ ↦ ↥(matrixParitySubmodule p 𝒜 γ)) 1).comp (mkPart 1))
    (LinearMap.ext fun M ↦ by
      simp only [mkPart, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
      exact matrixParityPart_zero_add_one p 𝒜 M)
    (DirectSum.linearMap_ext R fun γ ↦ LinearMap.ext fun M ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one γ with rfl | rfl
      · rw [show mkPart 0 M.1 = M from Subtype.ext (matrixParityPart_of_mem p 𝒜 M.2),
          show mkPart 1 M.1 = 0 from Subtype.ext (matrixParityPart_eq_zero_of_ne p 𝒜 M.2
            (by decide)), map_zero, add_zero]
      · rw [show mkPart 0 M.1 = 0 from Subtype.ext (matrixParityPart_eq_zero_of_ne p 𝒜 M.2
            (by decide)), show mkPart 1 M.1 = M from Subtype.ext (matrixParityPart_of_mem p 𝒜 M.2),
          map_zero, zero_add])

/-- Homogeneous projection on `matrixParitySubmodule p 𝒜` coincides with `matrixParityPart`. -/
@[simp, grind =]
theorem proj_matrixParitySubmodule_apply (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (γ : ZMod 2) (M : Matrix ι ι A) :
    proj (matrixParitySubmodule p 𝒜) γ M = matrixParityPart p 𝒜 γ M := by
  have h0 := matrixParityPart_mem p 𝒜 0 M; have h1 := matrixParityPart_mem p 𝒜 1 M
  conv_lhs => rw [← matrixParityPart_zero_add_one p 𝒜 M]
  rcases eq_zero_or_eq_one γ with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

end SubmoduleAndDecomp

private lemma zmod2_matrix_mul_deg (a b c γ₁ γ₂ : ZMod 2) :
    (a + b + γ₁) + (b + c + γ₂) = a + c + (γ₁ + γ₂) := by revert a b c γ₁ γ₂; decide

/-- Computable `R`-superalgebra structure on `Matrix ι ι A` induced by an index parity
assignment `p : ι → ZMod 2` and an internally `ZMod 2`-graded `R`-algebra `(A, 𝒜)`. -/
instance instGradedAlgebraMatrixParitySubmodule {R A ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (p : ι → ZMod 2)
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    GradedAlgebra (matrixParitySubmodule p 𝒜) :=
  { instDecompositionMatrixParitySubmodule p 𝒜 with
    one_mem := fun i j ↦ by
      rw [Matrix.one_apply]; split_ifs with hij
      · subst hij; rw [add_zero, zmod2_self_add]; exact SetLike.one_mem_graded 𝒜
      · exact zero_mem _
    mul_mem := fun {γ₁ γ₂ M N} hM hN i j ↦ by
      rw [Matrix.mul_apply]; exact sum_mem fun k _ ↦ by
        rw [← zmod2_matrix_mul_deg (p i) (p k) (p j) γ₁ γ₂]
        exact SetLike.mul_mem_graded (hM i k) (hN k j) }

/-- The general linear Lie superalgebra `gl(p; 𝒜)` on `Matrix ι ι A` induced by
`LieSuperalgebra.ofGradedAlgebra`. -/
instance instLieSuperalgebraMatrixParitySubmodule {R A ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (p : ι → ZMod 2)
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    LieSuperalgebra R (matrixParitySubmodule p 𝒜) :=
  LieSuperalgebra.ofGradedAlgebra (matrixParitySubmodule p 𝒜)

/-- On homogeneous parity-graded matrices `M ∈ matrixParitySubmodule p 𝒜 γ₁` and
`N ∈ matrixParitySubmodule p 𝒜 γ₂`, the Lie superalgebra bracket equals
`supercommutator γ₁ γ₂ M N`. -/
theorem bracket_matrixParitySubmodule_apply_of_mem {R A ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [GradedAlgebra 𝒜] {γ₁ γ₂ : ZMod 2} {M N : Matrix ι ι A}
    (hM : M ∈ matrixParitySubmodule p 𝒜 γ₁) (hN : N ∈ matrixParitySubmodule p 𝒜 γ₂) :
    (LieSuperalgebra.ofGradedAlgebra (matrixParitySubmodule p 𝒜)).bracket M N =
      supercommutator γ₁ γ₂ M N :=
  LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (matrixParitySubmodule p 𝒜) hM hN

/-- For `(m ⊕ n) × (m ⊕ n)` block matrices with standard parity
`Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)`, membership in `matrixParitySubmodule _ 𝒜 0` coincides with
`IsEvenSupermatrix 𝒜`. -/
theorem mem_matrixParitySubmodule_sumElim_zero_iff {R A m n : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] (𝒜 : ZMod 2 → Submodule R A)
    (M : Matrix (m ⊕ n) (m ⊕ n) A) :
    M ∈ matrixParitySubmodule (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ 1)) 𝒜 0 ↔
      IsEvenSupermatrix 𝒜 M := by
  rw [mem_matrixParitySubmodule_iff, isEvenSupermatrix_iff]
  refine ⟨fun h ↦ ⟨fun i j ↦ by simpa using h (Sum.inl i) (Sum.inl j),
      fun i j ↦ by simpa using h (Sum.inl i) (Sum.inr j),
      fun i j ↦ by simpa using h (Sum.inr i) (Sum.inl j),
      fun i j ↦ by simpa [zmod2_self_add] using h (Sum.inr i) (Sum.inr j)⟩, fun h i j ↦ ?_⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [zmod2_self_add, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- For `(m ⊕ n) × (m ⊕ n)` block matrices with standard parity
`Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)`, membership in `matrixParitySubmodule _ 𝒜 1` coincides with
`IsOddSupermatrix 𝒜`. -/
theorem mem_matrixParitySubmodule_sumElim_one_iff {R A m n : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] (𝒜 : ZMod 2 → Submodule R A)
    (M : Matrix (m ⊕ n) (m ⊕ n) A) :
    M ∈ matrixParitySubmodule (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ 1)) 𝒜 1 ↔
      IsOddSupermatrix 𝒜 M := by
  rw [mem_matrixParitySubmodule_iff, isOddSupermatrix_iff]
  refine ⟨fun h ↦ ⟨fun i j ↦ by simpa using h (Sum.inl i) (Sum.inl j),
      fun i j ↦ by simpa [zmod2_self_add] using h (Sum.inl i) (Sum.inr j),
      fun i j ↦ by simpa [zmod2_self_add] using h (Sum.inr i) (Sum.inl j),
      fun i j ↦ by simpa [zmod2_self_add] using h (Sum.inr i) (Sum.inr j)⟩, fun h i j ↦ ?_⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [zmod2_self_add, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-! ### Parity-graded supertrace and the special linear Lie superalgebra `sl(p; 𝒜)` -/

section ParitySupertrace

section SupertraceOps
variable {A ι : Type*} [AddCommGroup A] [Fintype ι] (p : ι → ZMod 2)

/-- The parity-graded supertrace `∑ i, koszulSign (p i) (γ + 1) • M i i` of a matrix
`M : Matrix ι ι A` assigned parity `γ : ZMod 2` with respect to index parities `p : ι → ZMod 2`. -/
def matrixParitySupertrace (γ : ZMod 2) (M : Matrix ι ι A) : A :=
  ∑ i : ι, koszulSign (p i) (γ + 1) • M i i

/-- Definitional unfolding of `matrixParitySupertrace p γ M`. -/
theorem matrixParitySupertrace_def (γ : ZMod 2) (M : Matrix ι ι A) :
    matrixParitySupertrace p γ M = ∑ i : ι, koszulSign (p i) (γ + 1) • M i i := rfl

/-- On even matrices (`γ = 0`), `matrixParitySupertrace p 0 M = ∑ i, koszulSign (p i) 1 • M i i`. -/
@[simp, grind =]
theorem matrixParitySupertrace_zero (M : Matrix ι ι A) :
    matrixParitySupertrace p 0 M = ∑ i : ι, koszulSign (p i) 1 • M i i := by
  simp [matrixParitySupertrace_def]

/-- On odd matrices (`γ = 1`), `matrixParitySupertrace p 1 M = ∑ i, M i i`. -/
@[simp, grind =]
theorem matrixParitySupertrace_one (M : Matrix ι ι A) :
    matrixParitySupertrace p 1 M = ∑ i : ι, M i i := by
  simp [matrixParitySupertrace_def, zmod2_self_add]

/-- Additivity of `matrixParitySupertrace p γ`. -/
theorem matrixParitySupertrace_add (γ : ZMod 2) (M N : Matrix ι ι A) :
    matrixParitySupertrace p γ (M + N) =
      matrixParitySupertrace p γ M + matrixParitySupertrace p γ N := by
  simp only [matrixParitySupertrace_def, Matrix.add_apply, smul_add, Finset.sum_add_distrib]

/-- Negation law for `matrixParitySupertrace p γ`. -/
theorem matrixParitySupertrace_neg (γ : ZMod 2) (M : Matrix ι ι A) :
    matrixParitySupertrace p γ (-M) = -matrixParitySupertrace p γ M := by
  simp only [matrixParitySupertrace_def, Matrix.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- Subtraction law for `matrixParitySupertrace p γ`. -/
theorem matrixParitySupertrace_sub (γ : ZMod 2) (M N : Matrix ι ι A) :
    matrixParitySupertrace p γ (M - N) =
      matrixParitySupertrace p γ M - matrixParitySupertrace p γ N := by
  rw [sub_eq_add_neg, matrixParitySupertrace_add, matrixParitySupertrace_neg, ← sub_eq_add_neg]

/-- `ℤˣ`-scalar linearity of `matrixParitySupertrace p γ`. -/
theorem matrixParitySupertrace_units_smul (γ : ZMod 2) (u : ℤˣ) (M : Matrix ι ι A) :
    matrixParitySupertrace p γ (u • M) = u • matrixParitySupertrace p γ M := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul, matrixParitySupertrace_neg]

end SupertraceOps

/-- On `(m ⊕ n) × (m ⊕ n)` block matrices with standard index parities,
`matrixParitySupertrace _ 0 M` coincides with `matrixSupertrace M`. -/
theorem matrixParitySupertrace_sumElim_zero {A m n : Type*} [AddCommGroup A] [Fintype m] [Fintype n]
    (M : Matrix (m ⊕ n) (m ⊕ n) A) :
    matrixParitySupertrace (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ 1)) 0 M =
      matrixSupertrace M := by
  rw [matrixParitySupertrace_zero, Fintype.sum_sum_type, matrixSupertrace_def, Matrix.trace,
    Matrix.trace]
  simp only [Sum.elim_inl, koszulSign_zero_left, one_smul, Sum.elim_inr, koszulSign_one_one,
    Units.neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]; rfl

/-- `R`-scalar linearity of `matrixParitySupertrace p γ`. -/
theorem matrixParitySupertrace_smul {R A ι : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    [Fintype ι] (p : ι → ZMod 2) (γ : ZMod 2) (r : R) (M : Matrix ι ι A) :
    matrixParitySupertrace p γ (r • M) = r • matrixParitySupertrace p γ M := by
  simp only [matrixParitySupertrace_def, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Int.units_eq_one_or (koszulSign (p i) (γ + 1)) with h | h <;> simp [h, Units.neg_smul]

/-- For `M ∈ matrixParitySubmodule p 𝒜 γ`, `matrixParitySupertrace p γ M` lies in `𝒜 γ`. -/
theorem matrixParitySupertrace_mem {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Fintype ι] {p : ι → ZMod 2} {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2} {M : Matrix ι ι A}
    (hM : M ∈ matrixParitySubmodule p 𝒜 γ) : matrixParitySupertrace p γ M ∈ 𝒜 γ :=
  sum_mem fun i _ ↦
    units_smul_mem (koszulSign (p i) (γ + 1)) (by simpa [zmod2_self_add] using hM i i)

private lemma koszulSign_supertrace_comm (a b c d : ZMod 2) :
    koszulSign a (c + d + 1) * koszulSign (a + b + c) (b + a + d) =
      koszulSign c d * koszulSign b (c + d + 1) := by
  simp only [koszulSign_def, ← uzpow_add]; congr 1; revert a b c d; decide

/-- **Supertrace vanishing on supercommutators**: over a supercommutative graded algebra `(A, 𝒜)`,
for any `M ∈ matrixParitySubmodule p 𝒜 γ₁` and `N ∈ matrixParitySubmodule p 𝒜 γ₂`, the parity-graded
supertrace of `supercommutator γ₁ γ₂ M N` in degree `γ₁ + γ₂` vanishes. -/
theorem matrixParitySupertrace_supercommutator_eq_zero {R A ι : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] {p : ι → ZMod 2} {𝒜 : ZMod 2 → Submodule R A}
    [IsSuperCommutative 𝒜] {γ₁ γ₂ : ZMod 2} {M N : Matrix ι ι A}
    (hM : M ∈ matrixParitySubmodule p 𝒜 γ₁) (hN : N ∈ matrixParitySubmodule p 𝒜 γ₂) :
    matrixParitySupertrace p (γ₁ + γ₂) (supercommutator γ₁ γ₂ M N) = 0 := by
  rw [supercommutator_def, matrixParitySupertrace_sub, matrixParitySupertrace_units_smul,
    sub_eq_zero]
  simp only [matrixParitySupertrace_def, Matrix.mul_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [IsSuperCommutative.mul_comm_koszul (hM j i) (hN i j), smul_smul, smul_smul,
    koszulSign_supertrace_comm]

section SLSubmodule
variable {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Fintype ι]

/-- Total parity-graded supertrace `Matrix ι ι A →ₗ[R] A`, sending `M` to
`str₀(M₀) + str₁(M₁)` where `M = M₀ + M₁` is the parity decomposition of `M`. -/
def totalMatrixParitySupertrace (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] : Matrix ι ι A →ₗ[R] A where
  toFun M := matrixParitySupertrace p 0 (matrixParityPart p 𝒜 0 M) +
    matrixParitySupertrace p 1 (matrixParityPart p 𝒜 1 M)
  map_add' M N := by
    have h : ∀ γ, matrixParityPart p 𝒜 γ (M + N) =
        matrixParityPart p 𝒜 γ M + matrixParityPart p 𝒜 γ N := fun _ ↦ by ext; simp
    rw [h 0, h 1, matrixParitySupertrace_add, matrixParitySupertrace_add]; abel
  map_smul' r M := by
    have h : ∀ γ, matrixParityPart p 𝒜 γ (r • M) = r • matrixParityPart p 𝒜 γ M :=
      fun _ ↦ by ext; simp
    rw [h 0, h 1, matrixParitySupertrace_smul, matrixParitySupertrace_smul, smul_add,
      RingHom.id_apply]

/-- Definitional unfolding of `totalMatrixParitySupertrace p 𝒜 M`. -/
theorem totalMatrixParitySupertrace_def (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (M : Matrix ι ι A) :
    totalMatrixParitySupertrace p 𝒜 M =
      matrixParitySupertrace p 0 (matrixParityPart p 𝒜 0 M) +
        matrixParitySupertrace p 1 (matrixParityPart p 𝒜 1 M) := rfl

/-- On a homogeneous matrix `M ∈ matrixParitySubmodule p 𝒜 γ`, `totalMatrixParitySupertrace p 𝒜 M`
coincides with `matrixParitySupertrace p γ M`. -/
theorem totalMatrixParitySupertrace_apply_of_mem (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] {γ : ZMod 2} {M : Matrix ι ι A}
    (hM : M ∈ matrixParitySubmodule p 𝒜 γ) :
    totalMatrixParitySupertrace p 𝒜 M = matrixParitySupertrace p γ M := by
  rw [totalMatrixParitySupertrace_def]; rcases eq_zero_or_eq_one γ with rfl | rfl
  · rw [matrixParityPart_of_mem p 𝒜 hM, matrixParityPart_eq_zero_of_ne p 𝒜 hM (by decide)]
    simp [matrixParitySupertrace_def]
  · rw [matrixParityPart_eq_zero_of_ne p 𝒜 hM (by decide), matrixParityPart_of_mem p 𝒜 hM]
    simp [matrixParitySupertrace_def]

/-- The special linear Lie superalgebra submodule `sl(p; 𝒜)` of matrices in `Matrix ι ι A`
with vanishing parity-graded supertrace. -/
def slParitySubmodule (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] : Submodule R (Matrix ι ι A) :=
  LinearMap.ker (totalMatrixParitySupertrace p 𝒜)

/-- Definitional unfolding of `slParitySubmodule p 𝒜`. -/
theorem slParitySubmodule_def (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] :
    slParitySubmodule p 𝒜 = LinearMap.ker (totalMatrixParitySupertrace p 𝒜) := rfl

/-- Membership in `slParitySubmodule p 𝒜` is vanishing of `totalMatrixParitySupertrace p 𝒜`. -/
@[simp, grind =]
theorem mem_slParitySubmodule_iff {p : ι → ZMod 2} {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {M : Matrix ι ι A} :
    M ∈ slParitySubmodule p 𝒜 ↔ totalMatrixParitySupertrace p 𝒜 M = 0 := Iff.rfl

/-- A matrix belongs to `slParitySubmodule p 𝒜` iff both its even and odd components have
vanishing parity-graded supertrace. -/
theorem mem_slParitySubmodule_iff_parts {p : ι → ZMod 2} {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {M : Matrix ι ι A} :
    M ∈ slParitySubmodule p 𝒜 ↔
      matrixParitySupertrace p 0 (matrixParityPart p 𝒜 0 M) = 0 ∧
        matrixParitySupertrace p 1 (matrixParityPart p 𝒜 1 M) = 0 := by
  rw [mem_slParitySubmodule_iff, totalMatrixParitySupertrace_def]
  refine ⟨fun hsum ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [h0, h1, add_zero]⟩
  have hm0 := matrixParitySupertrace_mem (matrixParityPart_mem p 𝒜 0 M)
  have hm1 := matrixParitySupertrace_mem (matrixParityPart_mem p 𝒜 1 M)
  have hzero0 := eq_zero_of_mem_of_mem_add_one 𝒜 hm0
    (by simpa only [zero_add, eq_neg_of_add_eq_zero_left hsum] using neg_mem hm1)
  exact ⟨hzero0, by simpa [hzero0] using hsum⟩

/-- For a homogeneous matrix `M ∈ matrixParitySubmodule p 𝒜 γ`, membership in
`slParitySubmodule p 𝒜` is equivalent to `matrixParitySupertrace p γ M = 0`. -/
theorem mem_slParitySubmodule_of_mem {p : ι → ZMod 2} {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] {γ : ZMod 2} {M : Matrix ι ι A}
    (hM : M ∈ matrixParitySubmodule p 𝒜 γ) :
    M ∈ slParitySubmodule p 𝒜 ↔ matrixParitySupertrace p γ M = 0 := by
  rw [mem_slParitySubmodule_iff, totalMatrixParitySupertrace_apply_of_mem p 𝒜 hM]

/-- `slParitySubmodule p 𝒜` is a `ZMod 2`-graded submodule of `matrixParitySubmodule p 𝒜`. -/
theorem isGradedSubmodule_slParitySubmodule (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] :
    IsGradedSubmodule (matrixParitySubmodule p 𝒜) (slParitySubmodule p 𝒜) := by
  intro γ M hM
  rw [proj_matrixParitySubmodule_apply,
    mem_slParitySubmodule_of_mem (matrixParityPart_mem p 𝒜 γ M)]
  rcases eq_zero_or_eq_one γ with rfl | rfl
  · exact (mem_slParitySubmodule_iff_parts.mp hM).1
  · exact (mem_slParitySubmodule_iff_parts.mp hM).2

/-- Computable internal `ZMod 2`-decomposition on `slParitySubmodule p 𝒜`. -/
instance instDecompositionSlParitySubmodule (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition
      (subGrading (matrixParitySubmodule p 𝒜) (slParitySubmodule p 𝒜)) :=
  decompositionSubGrading (matrixParitySubmodule p 𝒜) (isGradedSubmodule_slParitySubmodule p 𝒜)

end SLSubmodule

/-- Every Lie superalgebra bracket in `matrixParitySubmodule p 𝒜` lands in
`slParitySubmodule p 𝒜`. -/
theorem bracket_mem_slParitySubmodule {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] (M N : Matrix ι ι A) :
    (LieSuperalgebra.ofGradedAlgebra (matrixParitySubmodule p 𝒜)).bracket M N ∈
      slParitySubmodule p 𝒜 := by
  rw [mem_slParitySubmodule_iff]
  let L := LieSuperalgebra.ofGradedAlgebra (matrixParitySubmodule p 𝒜)
  change totalMatrixParitySupertrace p 𝒜 (L.bracket M N) = 0
  have hhom : ∀ {γ₁ γ₂ : ZMod 2} {X Y : Matrix ι ι A},
      X ∈ matrixParitySubmodule p 𝒜 γ₁ → Y ∈ matrixParitySubmodule p 𝒜 γ₂ →
      totalMatrixParitySupertrace p 𝒜 (L.bracket X Y) = 0 := fun hX hY ↦ by
    rw [bracket_matrixParitySubmodule_apply_of_mem p 𝒜 hX hY,
      totalMatrixParitySupertrace_apply_of_mem p 𝒜 (supercommutator_mem hX hY),
      matrixParitySupertrace_supercommutator_eq_zero hX hY]
  rw [← proj_zero_add_proj_one (matrixParitySubmodule p 𝒜) M,
    ← proj_zero_add_proj_one (matrixParitySubmodule p 𝒜) N]
  simp only [map_add, LinearMap.add_apply, hhom (proj_mem _ 0 M) (proj_mem _ 0 N),
    hhom (proj_mem _ 0 M) (proj_mem _ 1 N), hhom (proj_mem _ 1 M) (proj_mem _ 0 N),
    hhom (proj_mem _ 1 M) (proj_mem _ 1 N), add_zero]

/-- The special linear Lie superalgebra `sl(p; 𝒜)` on `subGrading (matrixParitySubmodule p 𝒜)
(slParitySubmodule p 𝒜)`. -/
instance instLieSuperalgebraSlParitySubmodule {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (p : ι → ZMod 2) (𝒜 : ZMod 2 → Submodule R A)
    [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] :
    LieSuperalgebra R (subGrading (matrixParitySubmodule p 𝒜) (slParitySubmodule p 𝒜)) :=
  LieSuperalgebra.subalgebra (matrixParitySubmodule p 𝒜)
    (isGradedSubmodule_slParitySubmodule p 𝒜)
    (fun M _ N _ ↦ bracket_mem_slParitySubmodule p 𝒜 M N)

end ParitySupertrace

end ParitySupermatrices

/-! ### Part 2: Total-parity tensor grading and Koszul endomorphism action -/

section TensorGrading
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Total-parity `R`-linear projection onto degree `k : ZMod 2` on `M ⊗[R] N`. -/
def tensorProj (k : ZMod 2) : (M ⊗[R] N) →ₗ[R] (M ⊗[R] N) :=
  TensorProduct.map (proj ℳ 0) (proj 𝒩 k) + TensorProduct.map (proj ℳ 1) (proj 𝒩 (k + 1))

/-- Canonical total-parity `ZMod 2`-grading on `M ⊗[R] N`. -/
def tensorGrading (k : ZMod 2) : Submodule R (M ⊗[R] N) :=
  LinearMap.range (tensorProj ℳ 𝒩 k)

/-- Definitional unfolding of `tensorProj ℳ 𝒩 k`. -/
theorem tensorProj_def (k : ZMod 2) :
    tensorProj ℳ 𝒩 k =
      TensorProduct.map (proj ℳ 0) (proj 𝒩 k) + TensorProduct.map (proj ℳ 1) (proj 𝒩 (k + 1)) :=
  rfl

/-- Definitional unfolding of `tensorGrading ℳ 𝒩 k`. -/
theorem tensorGrading_def (k : ZMod 2) :
    tensorGrading ℳ 𝒩 k = LinearMap.range (tensorProj ℳ 𝒩 k) := rfl

/-- Pure-tensor evaluation of `tensorProj ℳ 𝒩 k`. -/
@[simp, grind =]
theorem tensorProj_tmul (k : ZMod 2) (x : M) (y : N) :
    tensorProj ℳ 𝒩 k (x ⊗ₜ[R] y) =
      proj ℳ 0 x ⊗ₜ[R] proj 𝒩 k y + proj ℳ 1 x ⊗ₜ[R] proj 𝒩 (k + 1) y := rfl

/-- `tensorProj ℳ 𝒩 (i + j)` fixes homogeneous pure tensors `x ⊗ₜ y` with `x ∈ ℳ i`, `y ∈ 𝒩 j`. -/
theorem tensorProj_tmul_of_mem {i j : ZMod 2} {x : M} {y : N} (hx : x ∈ ℳ i) (hy : y ∈ 𝒩 j) :
    tensorProj ℳ 𝒩 (i + j) (x ⊗ₜ[R] y) = x ⊗ₜ[R] y := by
  rw [tensorProj_tmul]; rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℳ hx, proj_of_mem_ne ℳ hx (by decide), zero_add,
      proj_of_mem_same 𝒩 hy, TensorProduct.zero_tmul, add_zero]
  · rw [proj_of_mem_ne ℳ hx (by decide), proj_of_mem_same ℳ hx, zmod2_one_add_add_one j,
      proj_of_mem_same 𝒩 hy, TensorProduct.zero_tmul, zero_add]

/-- A pure tensor `x ⊗ₜ[R] y` of homogeneous elements `x ∈ ℳ i` and `y ∈ 𝒩 j` belongs to
`tensorGrading ℳ 𝒩 (i + j)`. -/
theorem tmul_mem_tensorGrading {i j : ZMod 2} {x : M} {y : N} (hx : x ∈ ℳ i) (hy : y ∈ 𝒩 j) :
    x ⊗ₜ[R] y ∈ tensorGrading ℳ 𝒩 (i + j) :=
  ⟨x ⊗ₜ[R] y, tensorProj_tmul_of_mem ℳ 𝒩 hx hy⟩

/-- The even and odd `tensorProj` projections sum to the identity on `M ⊗[R] N`. -/
@[simp, grind =]
theorem tensorProj_zero_add_one (z : M ⊗[R] N) :
    tensorProj ℳ 𝒩 0 z + tensorProj ℳ 𝒩 1 z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tensorProj_tmul, tensorProj_tmul, zero_add, zmod2_self_add]
    have h : (proj ℳ 0 x ⊗ₜ[R] proj 𝒩 0 y + proj ℳ 1 x ⊗ₜ[R] proj 𝒩 1 y) +
        (proj ℳ 0 x ⊗ₜ[R] proj 𝒩 1 y + proj ℳ 1 x ⊗ₜ[R] proj 𝒩 0 y) =
        (proj ℳ 0 x ⊗ₜ[R] proj 𝒩 0 y + proj ℳ 0 x ⊗ₜ[R] proj 𝒩 1 y) +
        (proj ℳ 1 x ⊗ₜ[R] proj 𝒩 0 y + proj ℳ 1 x ⊗ₜ[R] proj 𝒩 1 y) := by abel
    rw [h, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, proj_zero_add_proj_one,
      ← TensorProduct.add_tmul, proj_zero_add_proj_one]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, add_add_add_comm, hz₁, hz₂]

private theorem tensorProj_comp_self (k : ZMod 2) :
    (tensorProj ℳ 𝒩 k).comp (tensorProj ℳ 𝒩 k) = tensorProj ℳ 𝒩 k :=
  TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.comp_apply, tensorProj_tmul, map_add, proj_proj_self,
      proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
      proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0), TensorProduct.zero_tmul, add_zero, zero_add]

private theorem tensorProj_comp_of_ne {k₁ k₂ : ZMod 2} (hne : k₁ ≠ k₂) :
    (tensorProj ℳ 𝒩 k₁).comp (tensorProj ℳ 𝒩 k₂) = 0 :=
  TensorProduct.ext' fun x y ↦ by
    have hne' : k₁ + 1 ≠ k₂ + 1 := fun h ↦ hne (add_right_cancel h)
    simp only [LinearMap.comp_apply, tensorProj_tmul, map_add,
      proj_proj_of_ne ℳ (by decide : (0 : ZMod 2) ≠ 1),
      proj_proj_of_ne ℳ (by decide : (1 : ZMod 2) ≠ 0), proj_proj_of_ne 𝒩 hne,
      proj_proj_of_ne 𝒩 hne', TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
      LinearMap.zero_apply]

/-- Computable internal `ZMod 2`-decomposition of `M ⊗[R] N` along `tensorGrading ℳ 𝒩`. -/
instance instDecompositionTensorGrading : DirectSum.Decomposition (tensorGrading ℳ 𝒩) :=
  let p (k : ZMod 2) : (M ⊗[R] N) →ₗ[R] ↥(tensorGrading ℳ 𝒩 k) :=
    (tensorProj ℳ 𝒩 k).codRestrict (tensorGrading ℳ 𝒩 k) fun z ↦ ⟨z, rfl⟩
  DirectSum.Decomposition.ofLinearMap (tensorGrading ℳ 𝒩)
    ((DirectSum.lof R (ZMod 2) (fun k ↦ ↥(tensorGrading ℳ 𝒩 k)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun k ↦ ↥(tensorGrading ℳ 𝒩 k)) 1).comp (p 1))
    (LinearMap.ext fun z ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact tensorProj_zero_add_one ℳ 𝒩 z)
    (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun ⟨_, ⟨w, rfl⟩⟩ ↦ by
      simp only [p, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [show p 0 (tensorProj ℳ 𝒩 0 w) = ⟨tensorProj ℳ 𝒩 0 w, ⟨w, rfl⟩⟩ from Subtype.ext
            (LinearMap.congr_fun (tensorProj_comp_self ℳ 𝒩 0) w), show p 1 (tensorProj ℳ 𝒩 0 w) =
            0 from Subtype.ext (LinearMap.congr_fun (tensorProj_comp_of_ne ℳ 𝒩 (by decide)) w),
          map_zero, add_zero]
      · rw [show p 0 (tensorProj ℳ 𝒩 1 w) = 0 from Subtype.ext (LinearMap.congr_fun
            (tensorProj_comp_of_ne ℳ 𝒩 (by decide)) w), show p 1 (tensorProj ℳ 𝒩 1 w) =
            ⟨tensorProj ℳ 𝒩 1 w, ⟨w, rfl⟩⟩ from Subtype.ext
            (LinearMap.congr_fun (tensorProj_comp_self ℳ 𝒩 1) w), map_zero, zero_add])

/-- Homogeneous projection on `tensorGrading ℳ 𝒩` coincides with `tensorProj ℳ 𝒩`. -/
@[simp, grind =]
theorem proj_tensorGrading_apply (k : ZMod 2) (z : M ⊗[R] N) :
    proj (tensorGrading ℳ 𝒩) k z = tensorProj ℳ 𝒩 k z := by
  have h0 : tensorProj ℳ 𝒩 0 z ∈ tensorGrading ℳ 𝒩 0 := ⟨z, rfl⟩
  have h1 : tensorProj ℳ 𝒩 1 z ∈ tensorGrading ℳ 𝒩 1 := ⟨z, rfl⟩
  conv_lhs => rw [← tensorProj_zero_add_one ℳ 𝒩 z]
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

/-- Induction principle for elements `z ∈ tensorGrading ℳ 𝒩 k`, reducing to sums of pure tensors
`x ⊗ₜ[R] y` with `x ∈ ℳ i`, `y ∈ 𝒩 j`, and `i + j = k`. -/
theorem tensorGrading_induction {k : ZMod 2} {motive : (M ⊗[R] N) → Prop}
    (tmul : ∀ (i j : ZMod 2) (x : M) (y : N), x ∈ ℳ i → y ∈ 𝒩 j → i + j = k → motive (x ⊗ₜ[R] y))
    (add : ∀ z₁ z₂, motive z₁ → motive z₂ → motive (z₁ + z₂))
    {z : M ⊗[R] N} (hz : z ∈ tensorGrading ℳ 𝒩 k) : motive z := by
  rw [← show tensorProj ℳ 𝒩 k z = z by
      simpa only [proj_tensorGrading_apply] using proj_of_mem_same (tensorGrading ℳ 𝒩) hz]
  clear hz; induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tensorProj_tmul]
    exact add _ _
      (tmul 0 k (proj ℳ 0 x) (proj 𝒩 k y) (proj_mem ℳ 0 x) (proj_mem 𝒩 k y) (zero_add k))
      (tmul 1 (k + 1) (proj ℳ 1 x) (proj 𝒩 (k + 1) y) (proj_mem ℳ 1 x) (proj_mem 𝒩 (k + 1) y)
        (by rw [← add_assoc]; exact zmod2_one_add_add_one k))
  | add z₁ z₂ hz₁ hz₂ => rw [map_add]; exact add _ _ hz₁ hz₂

end TensorGrading

/-- Left multiplication by `f ∈ ℱ_gr i` on `ℱ ⊗[R] V` shifts `tensorGrading ℱ_gr 𝒱 j` into
`tensorGrading ℱ_gr 𝒱 (i + j)`. -/
theorem smul_mem_tensorGrading {R ℱ V : Type*} [CommSemiring R] [Semiring ℱ] [Algebra R ℱ]
    (ℱ_gr : ZMod 2 → Submodule R ℱ) [GradedAlgebra ℱ_gr] [AddCommMonoid V] [Module R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] {i j : ZMod 2} {f : ℱ}
    (hf : f ∈ ℱ_gr i) {m : ℱ ⊗[R] V} (hm : m ∈ tensorGrading ℱ_gr 𝒱 j) :
    f • m ∈ tensorGrading ℱ_gr 𝒱 (i + j) := by
  refine tensorGrading_induction ℱ_gr 𝒱 (motive := fun m ↦ f • m ∈ tensorGrading ℱ_gr 𝒱 (i + j))
    (fun a b g v hg hv hab ↦ ?_)
    (fun m₁ m₂ hm₁ hm₂ ↦ by rw [TensorProduct.smul_add]; exact add_mem hm₁ hm₂) hm
  rw [TensorProduct.smul_tmul', smul_eq_mul, ← hab, ← add_assoc]
  exact tmul_mem_tensorGrading ℱ_gr 𝒱 (SetLike.mul_mem_graded hf hg) hv

section KoszulEndAction
variable {R ℱ V : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
  (ℱ_gr : ZMod 2 → Submodule R ℱ) [DirectSum.Decomposition ℱ_gr]
  [AddCommGroup V] [Module R V] (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]

private lemma homogeneousPart_add (j : ZMod 2) (M₁ M₂ : Module.End R V) :
    homogeneousPart 𝒱 𝒱 j (M₁ + M₂) = homogeneousPart 𝒱 𝒱 j M₁ + homogeneousPart 𝒱 𝒱 j M₂ := by
  ext x; simp [homogeneousPart_def]; abel

private lemma homogeneousPart_smul (j : ZMod 2) (r : R) (M : Module.End R V) :
    homogeneousPart 𝒱 𝒱 j (r • M) = r • homogeneousPart 𝒱 𝒱 j M := by
  ext x; simp [homogeneousPart_def, smul_add]

/-- Koszul tensor multiplication `(ℱ ⊗[R] Module.End R V) →ₗ[R] (ℱ ⊗[R] V) →ₗ[R] (ℱ ⊗[R] V)`,
sending `(f ⊗ₜ M)` and `(g ⊗ₜ v)` (for `M` homogeneous of parity `d_M` and `g ∈ ℱ_gr d_g`) to
`koszulSign d_M d_g • ((f * g) ⊗ₜ[R] (M v))`. -/
def koszulEndAction : (ℱ ⊗[R] Module.End R V) →ₗ[R] (ℱ ⊗[R] V) →ₗ[R] (ℱ ⊗[R] V) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun (f : ℱ) (M : Module.End R V) ↦ TensorProduct.lift (LinearMap.mk₂ R
      (fun g v ↦ (f * proj ℱ_gr 0 g) ⊗ₜ[R] (M v) +
        (f * proj ℱ_gr 1 g) ⊗ₜ[R] ((homogeneousPart 𝒱 𝒱 0 M - homogeneousPart 𝒱 𝒱 1 M) v))
      (fun _ _ _ ↦ by simp only [map_add, mul_add, TensorProduct.add_tmul]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm, TensorProduct.smul_tmul', smul_add])
      (fun _ _ _ ↦ by simp only [map_add, TensorProduct.tmul_add]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, TensorProduct.tmul_smul, smul_add])))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_mul,
        TensorProduct.add_tmul]; abel)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        smul_mul_assoc, TensorProduct.smul_tmul', smul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        homogeneousPart_add, sub_eq_add_neg, LinearMap.neg_apply, TensorProduct.tmul_add,
        TensorProduct.tmul_neg]; abel)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        homogeneousPart_smul, LinearMap.sub_apply, ← smul_sub, TensorProduct.tmul_smul,
        smul_add]))

/-- Definitional unfolding of `koszulEndAction ℱ_gr 𝒱` on pure tensors `(f ⊗ₜ M)` and `(g ⊗ₜ v)`. -/
theorem koszulEndAction_def (f : ℱ) (M : Module.End R V) (g : ℱ) (v : V) :
    koszulEndAction ℱ_gr 𝒱 (f ⊗ₜ[R] M) (g ⊗ₜ[R] v) = (f * proj ℱ_gr 0 g) ⊗ₜ[R] (M v) +
      (f * proj ℱ_gr 1 g) ⊗ₜ[R] ((homogeneousPart 𝒱 𝒱 0 M - homogeneousPart 𝒱 𝒱 1 M) v) := rfl

/-- Evaluation of `koszulEndAction ℱ_gr 𝒱 (f ⊗ₜ[R] M) (g ⊗ₜ[R] v)` for a homogeneous endomorphism
`M` of parity `d_M` and a homogeneous element `g ∈ ℱ_gr d_g`. -/
theorem koszulEndAction_tmul_of_mem {d_M d_g : ZMod 2} (f : ℱ) {M : Module.End R V}
    (hM : TauCeti.LinearMap.IsHomogeneous M 𝒱 𝒱 d_M) {g : ℱ} (hg : g ∈ ℱ_gr d_g) (v : V) :
    koszulEndAction ℱ_gr 𝒱 (f ⊗ₜ[R] M) (g ⊗ₜ[R] v) =
      koszulSign d_M d_g • ((f * g) ⊗ₜ[R] (M v)) := by
  rw [koszulEndAction_def]; rcases eq_zero_or_eq_one d_g with rfl | rfl
  · rw [proj_of_mem_same ℱ_gr hg, proj_of_mem_ne ℱ_gr hg (by decide), mul_zero,
      TensorProduct.zero_tmul, add_zero, koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne ℱ_gr hg (by decide), proj_of_mem_same ℱ_gr hg, mul_zero,
      TensorProduct.zero_tmul, zero_add]
    rcases eq_zero_or_eq_one d_M with rfl | rfl
    · rw [homogeneousPart_of_isHomogeneous 𝒱 𝒱 hM, homogeneousPart_eq_zero_of_isHomogeneous_ne
        𝒱 𝒱 hM (by decide), sub_zero, koszulSign_zero_left, one_smul]
    · rw [homogeneousPart_eq_zero_of_isHomogeneous_ne 𝒱 𝒱 hM (by decide),
        homogeneousPart_of_isHomogeneous 𝒱 𝒱 hM, zero_sub, LinearMap.neg_apply,
        TensorProduct.tmul_neg, koszulSign_one_one, Units.neg_smul, one_smul]

/-- Acting by `f ⊗ₜ LinearMap.id` via `koszulEndAction` coincides with left `ℱ`-scalar
multiplication `f • ·`. -/
@[simp, grind =]
theorem koszulEndAction_tmul_id (f : ℱ) (z : ℱ ⊗[R] V) :
    koszulEndAction ℱ_gr 𝒱 (f ⊗ₜ[R] (LinearMap.id : Module.End R V)) z = f • z := by
  induction z using TensorProduct.inductionOn with
  | tmul g v =>
    induction g using DirectSum.Decomposition.inductionOn ℱ_gr with
    | zero => simp
    | @homogeneous d_g g =>
      rw [koszulEndAction_tmul_of_mem ℱ_gr 𝒱 f (TauCeti.LinearMap.isHomogeneous_id 𝒱) g.2 v,
        koszulSign_zero_left, one_smul, LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul]
    | add g₁ g₂ hg₁ hg₂ => rw [TensorProduct.add_tmul, map_add, hg₁, hg₂, TensorProduct.smul_add]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, hz₁, hz₂, TensorProduct.smul_add]

/-- Left `ℱ`-linearity of `koszulEndAction ℱ_gr 𝒱` in its first argument. -/
theorem koszulEndAction_smul_left (f : ℱ) (α : ℱ ⊗[R] Module.End R V) (m : ℱ ⊗[R] V) :
    koszulEndAction ℱ_gr 𝒱 (f • α) m = f • koszulEndAction ℱ_gr 𝒱 α m := by
  induction α using TensorProduct.inductionOn with
  | tmul h M =>
    induction m using TensorProduct.inductionOn with
    | tmul g v =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, koszulEndAction_def, koszulEndAction_def,
        TensorProduct.smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
    | add m₁ m₂ hm₁ hm₂ =>
      rw [(koszulEndAction ℱ_gr 𝒱 (f • (h ⊗ₜ[R] M))).map_add m₁ m₂,
        (koszulEndAction ℱ_gr 𝒱 (h ⊗ₜ[R] M)).map_add m₁ m₂, hm₁, hm₂, smul_add]
  | add α₁ α₂ hα₁ hα₂ =>
    have hadd : ∀ β₁ β₂ x, koszulEndAction ℱ_gr 𝒱 (β₁ + β₂) x =
        koszulEndAction ℱ_gr 𝒱 β₁ x + koszulEndAction ℱ_gr 𝒱 β₂ x :=
      fun β₁ β₂ x ↦ by rw [map_add, LinearMap.add_apply]
    rw [TensorProduct.smul_add, hadd (f • α₁) (f • α₂), hadd α₁ α₂, smul_add, hα₁, hα₂]

private lemma koszulSign_deriv_comm (d_D d_f d_M d_g : ZMod 2) :
    koszulSign d_D (d_f + d_M) * koszulSign d_M (d_g + d_D) =
      koszulSign d_M d_g * koszulSign d_D d_f := by
  simp only [koszulSign_def, ← uzpow_add]; congr 1; revert d_D d_f d_M d_g; decide

/-- **Derivation–Endomorphism Supercommutator Law**: for any superderivation `D` of parity `d_D`
and homogeneous `f ∈ ℱ_gr d_f`, `M` of parity `d_M`,
`[D ⊗ id, koszulEndAction (f ⊗ₜ M)]_s = koszulEndAction ((D f) ⊗ₜ M)`. -/
theorem supercommutator_derivL_koszulEndAction {d_D d_f d_M : ZMod 2} {D : ℱ →ₗ[R] ℱ}
    (hD : IsSuperderivation ℱ_gr d_D D) {f : ℱ} (hf : f ∈ ℱ_gr d_f)
    {M : Module.End R V} (hM : TauCeti.LinearMap.IsHomogeneous M 𝒱 𝒱 d_M) :
    supercommutator d_D (d_f + d_M) (LinearMap.rTensor V D) (koszulEndAction ℱ_gr 𝒱 (f ⊗ₜ[R] M)) =
      koszulEndAction ℱ_gr 𝒱 ((D f) ⊗ₜ[R] M) := TensorProduct.ext' fun g v ↦ by
  induction g using DirectSum.Decomposition.inductionOn ℱ_gr with
  | zero => simp
  | @homogeneous d_g g =>
    rw [supercommutator_linearMap_apply, koszulEndAction_tmul_of_mem ℱ_gr 𝒱 f hM g.2 v,
      map_units_smul, LinearMap.rTensor_tmul, hD.leibniz hf g.1, TensorProduct.add_tmul,
      (units_smul_tmul (koszulSign d_D d_f) (f * D g.1) (M v)).1, smul_add, smul_smul,
      LinearMap.rTensor_tmul, koszulEndAction_tmul_of_mem ℱ_gr 𝒱 f hM (hD.map_mem g.2) v,
      smul_smul, koszulEndAction_tmul_of_mem ℱ_gr 𝒱 (D f) hM g.2 v, koszulSign_deriv_comm,
      add_sub_cancel_right]
  | add g₁ g₂ hg₁ hg₂ => rw [TensorProduct.add_tmul, map_add, map_add, hg₁, hg₂]

/-- General derivation–endomorphism supercommutator identity on homogeneous `α`. -/
theorem supercommutator_rTensor_koszulEndAction {d_D d_α : ZMod 2} {D : ℱ →ₗ[R] ℱ}
    (hD : IsSuperderivation ℱ_gr d_D D) {α : ℱ ⊗[R] Module.End R V}
    (hα : α ∈ tensorGrading ℱ_gr
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱) d_α) :
    supercommutator d_D d_α (LinearMap.rTensor V D) (koszulEndAction ℱ_gr 𝒱 α) =
      koszulEndAction ℱ_gr 𝒱 (LinearMap.rTensor (Module.End R V) D α) :=
  tensorGrading_induction ℱ_gr (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱)
    (motive := fun α ↦
      supercommutator d_D d_α (LinearMap.rTensor V D) (koszulEndAction ℱ_gr 𝒱 α) =
        koszulEndAction ℱ_gr 𝒱 (LinearMap.rTensor (Module.End R V) D α))
    (fun _ _ _ _ hf hM hdeg ↦ by
      rw [← hdeg, LinearMap.rTensor_tmul]
      exact supercommutator_derivL_koszulEndAction ℱ_gr 𝒱 hD hf
        (TauCeti.LinearMap.mem_homogeneousSubmodule.mp hM))
    (fun _ _ h₁ h₂ ↦ by rw [map_add, supercommutator_add_right, map_add, map_add, h₁, h₂]) hα

end KoszulEndAction

section KoszulEndActionAlgebra
variable {R ℱ V : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
  (ℱ_gr : ZMod 2 → Submodule R ℱ) [GradedAlgebra ℱ_gr]
  [AddCommGroup V] [Module R V] (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]

/-- **Koszul Tensor Composition Law**: composing `koszulEndAction` on homogeneous pure tensors
`f₁ ⊗ₜ M₁` and `f₂ ⊗ₜ M₂` multiplies by `koszulSign d_M₁ d_f₂`. -/
theorem koszulEndAction_comp_tmul_of_mem {d_M₁ d_f₂ d_M₂ : ZMod 2} (f₁ : ℱ) {M₁ : Module.End R V}
    (hM₁ : TauCeti.LinearMap.IsHomogeneous M₁ 𝒱 𝒱 d_M₁) {f₂ : ℱ} (hf₂ : f₂ ∈ ℱ_gr d_f₂)
    {M₂ : Module.End R V} (hM₂ : TauCeti.LinearMap.IsHomogeneous M₂ 𝒱 𝒱 d_M₂) :
    (koszulEndAction ℱ_gr 𝒱 (f₁ ⊗ₜ[R] M₁)).comp (koszulEndAction ℱ_gr 𝒱 (f₂ ⊗ₜ[R] M₂)) =
      koszulSign d_M₁ d_f₂ • koszulEndAction ℱ_gr 𝒱 ((f₁ * f₂) ⊗ₜ[R] (M₁ * M₂)) :=
  TensorProduct.ext' fun g v ↦ by
    induction g using DirectSum.Decomposition.inductionOn ℱ_gr with
    | zero => simp
    | @homogeneous d_g g =>
      have hM₁₂ : TauCeti.LinearMap.IsHomogeneous (M₁ * M₂) 𝒱 𝒱 (d_M₁ + d_M₂) := by
        rw [add_comm]; exact hM₁.comp hM₂
      rw [LinearMap.comp_apply, units_smul_linearMap_apply,
        koszulEndAction_tmul_of_mem ℱ_gr 𝒱 f₂ hM₂ g.2 v, map_units_smul,
        koszulEndAction_tmul_of_mem ℱ_gr 𝒱 f₁ hM₁ (SetLike.mul_mem_graded hf₂ g.2) (M₂ v),
        koszulEndAction_tmul_of_mem ℱ_gr 𝒱 (f₁ * f₂) hM₁₂ g.2 v, smul_smul, smul_smul, mul_assoc]
      have hsign : koszulSign d_M₂ d_g * koszulSign d_M₁ (d_f₂ + d_g) =
          koszulSign d_M₁ d_f₂ * koszulSign (d_M₁ + d_M₂) d_g := by
        rw [koszulSign_add_right, koszulSign_add_left]; ac_rfl
      rw [hsign]; rfl
    | add g₁ g₂ hg₁ hg₂ => rw [TensorProduct.add_tmul, map_add, map_add, hg₁, hg₂]

private lemma koszulSign_supercomm_assoc (a b c d : ZMod 2) :
    koszulSign (a + b) (c + d) * koszulSign d a * koszulSign c a =
      koszulSign b c * koszulSign b d := by
  simp only [koszulSign_def, ← uzpow_add]; congr 1; revert a b c d; decide

/-- **Koszul Supercommutator Formula**: over a supercommutative algebra `(ℱ, ℱ_gr)`, the
endomorphism supercommutator of `koszulEndAction` on homogeneous pure tensors satisfies
`[f₁ ⊗ M₁, f₂ ⊗ M₂]_s = koszulSign d_M₁ d_f₂ • ((f₁ * f₂) ⊗ [M₁, M₂]_s)`. -/
theorem supercommutator_koszulEndAction_tmul_of_mem [IsSuperCommutative ℱ_gr]
    {d_f₁ d_M₁ d_f₂ d_M₂ : ZMod 2} {f₁ f₂ : ℱ} {M₁ M₂ : Module.End R V}
    (hf₁ : f₁ ∈ ℱ_gr d_f₁) (hM₁ : TauCeti.LinearMap.IsHomogeneous M₁ 𝒱 𝒱 d_M₁)
    (hf₂ : f₂ ∈ ℱ_gr d_f₂) (hM₂ : TauCeti.LinearMap.IsHomogeneous M₂ 𝒱 𝒱 d_M₂) :
    supercommutator (d_f₁ + d_M₁) (d_f₂ + d_M₂) (koszulEndAction ℱ_gr 𝒱 (f₁ ⊗ₜ[R] M₁))
        (koszulEndAction ℱ_gr 𝒱 (f₂ ⊗ₜ[R] M₂)) = koszulSign d_M₁ d_f₂ •
      koszulEndAction ℱ_gr 𝒱 ((f₁ * f₂) ⊗ₜ[R] supercommutator d_M₁ d_M₂ M₁ M₂) := by
  rw [supercommutator_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    koszulEndAction_comp_tmul_of_mem ℱ_gr 𝒱 f₁ hM₁ hf₂ hM₂,
    koszulEndAction_comp_tmul_of_mem ℱ_gr 𝒱 f₂ hM₂ hf₁ hM₁,
    IsSuperCommutative.mul_comm_koszul hf₂ hf₁,
    (units_smul_tmul (koszulSign d_f₂ d_f₁) (f₁ * f₂) (M₂ * M₁)).1, map_units_smul, smul_smul,
    smul_smul, koszulSign_supercomm_assoc d_f₁ d_M₁ d_f₂ d_M₂, supercommutator_def,
    TensorProduct.tmul_sub, map_sub, (units_smul_tmul (koszulSign d_M₁ d_M₂) (f₁ * f₂)
      (M₂ * M₁)).2, map_units_smul, ← smul_smul, ← smul_sub]

/-- For `α ∈ tensorGrading ℱ_gr (homogeneousSubmodule 𝒱 𝒱) d`, `koszulEndAction ℱ_gr 𝒱 α` is
homogeneous of degree `d` on `(ℱ ⊗[R] V, tensorGrading ℱ_gr 𝒱)`. -/
theorem isHomogeneous_koszulEndAction {d : ZMod 2} {α : ℱ ⊗[R] Module.End R V}
    (hα : α ∈ tensorGrading ℱ_gr
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱) d) :
    TauCeti.LinearMap.IsHomogeneous (koszulEndAction ℱ_gr 𝒱 α)
      (tensorGrading ℱ_gr 𝒱) (tensorGrading ℱ_gr 𝒱) d := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro j m hm
  refine tensorGrading_induction ℱ_gr
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱)
      (motive := fun α ↦ koszulEndAction ℱ_gr 𝒱 α m ∈ tensorGrading ℱ_gr 𝒱 (j + d))
      (fun d_f d_M f M hf hM hdeg ↦ ?_)
    (fun α₁ α₂ hα₁ hα₂ ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem hα₁ hα₂) hα
  have hM' := TauCeti.LinearMap.mem_homogeneousSubmodule.mp hM
  refine tensorGrading_induction ℱ_gr 𝒱
      (motive := fun m ↦ koszulEndAction ℱ_gr 𝒱 (f ⊗ₜ[R] M) m ∈ tensorGrading ℱ_gr 𝒱 (j + d))
      (fun a b g v hg hv hab ↦ ?_)
    (fun m₁ m₂ hm₁ hm₂ ↦ by rw [map_add]; exact add_mem hm₁ hm₂) hm
  rw [koszulEndAction_tmul_of_mem ℱ_gr 𝒱 f hM' hg v]; refine units_smul_mem (koszulSign d_M a) ?_
  rw [← show (d_f + a) + (b + d_M) = j + d by rw [← hab, ← hdeg]; abel]
  exact tmul_mem_tensorGrading ℱ_gr 𝒱 (SetLike.mul_mem_graded hf hg) (hM'.map_mem hv)

/-- Super-`ℱ`-linearity in `m`: for `α ∈ tensorGrading ℱ_gr (homogeneousSubmodule 𝒱 𝒱) d` and
`f ∈ ℱ_gr i`,
`koszulEndAction ℱ_gr 𝒱 α (f • m) = koszulSign d i • (f • koszulEndAction ℱ_gr 𝒱 α m)`. -/
theorem koszulEndAction_smul_right [IsSuperCommutative ℱ_gr] {d i : ZMod 2}
    {α : ℱ ⊗[R] Module.End R V}
    (hα : α ∈ tensorGrading ℱ_gr
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱) d)
    {f : ℱ} (hf : f ∈ ℱ_gr i) (m : ℱ ⊗[R] V) :
    koszulEndAction ℱ_gr 𝒱 α (f • m) = koszulSign d i • (f • koszulEndAction ℱ_gr 𝒱 α m) := by
  refine tensorGrading_induction ℱ_gr
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱)
      (motive := fun α ↦
        koszulEndAction ℱ_gr 𝒱 α (f • m) = koszulSign d i • (f • koszulEndAction ℱ_gr 𝒱 α m))
      (fun a b h M hh hM hab ↦ ?_) (fun α₁ α₂ hα₁ hα₂ ↦ by
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, TensorProduct.smul_add, smul_add,
      hα₁, hα₂]) hα
  have hM' := TauCeti.LinearMap.mem_homogeneousSubmodule.mp hM
  induction m using TensorProduct.inductionOn with
  | tmul g v =>
    induction g using DirectSum.Decomposition.inductionOn ℱ_gr with
    | zero => simp
    | @homogeneous j g =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, koszulEndAction_tmul_of_mem ℱ_gr 𝒱 h hM'
          (SetLike.mul_mem_graded hf g.2) v, koszulEndAction_tmul_of_mem ℱ_gr 𝒱 h hM' g.2 v,
        (units_smul_module_smul (koszulSign b j) f ((h * g.1) ⊗ₜ[R] (M v))).2,
        TensorProduct.smul_tmul', smul_eq_mul, smul_smul, ← mul_assoc h f g.1,
        IsSuperCommutative.mul_comm_koszul hh hf, (units_smul_mul (koszulSign a i) (f * h) g.1).1,
        (units_smul_tmul (koszulSign a i) ((f * h) * g.1) (M v)).1, smul_smul, mul_assoc f h g.1,
        koszulSign_add_right, ← hab, koszulSign_add_left,
        show koszulSign b i * koszulSign b j * koszulSign a i =
          (koszulSign a i * koszulSign b i) * koszulSign b j by ac_rfl]
    | add g₁ g₂ hg₁ hg₂ => rw [TensorProduct.add_tmul, TensorProduct.smul_add, map_add, map_add,
        smul_add, smul_add, hg₁, hg₂]
  | add m₁ m₂ hm₁ hm₂ => rw [TensorProduct.smul_add, map_add, map_add, smul_add, smul_add, hm₁, hm₂]

end KoszulEndActionAlgebra

/-! ### Part 3: Reduced superconnections, superconnections, and curvature -/

section ReducedSuperconnection

/-- A reduced superconnection on a graded left `ℱ`-module `(E, ℰ)` along a `ZMod 2`-graded family
of superderivations `𝒟 : ZMod 2 → Submodule R (ℱ →ₗ[R] ℱ)` (not necessarily closed under
supercommutators). -/
structure ReducedSuperconnection {R ℱ E : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
    (ℱ_gr : ZMod 2 → Submodule R ℱ) (𝒟 : ZMod 2 → Submodule R (ℱ →ₗ[R] ℱ))
    [AddCommGroup E] [Module R E] [Module ℱ E]
    (ℰ : ZMod 2 → Submodule R E) where
  /-- The covariant derivative operator `conn_D : E →ₗ[R] E` along a parity-`d` superderivation
  `D ∈ 𝒟 d`. -/
  covDeriv : ∀ (d : ZMod 2), ↥(𝒟 d) → (E →ₗ[R] E)
  /-- Parity shift: for `D ∈ 𝒟 d`, `covDeriv d D` maps `ℰ j` into `ℰ (d + j)`. -/
  map_mem : ∀ (d : ZMod 2) (D : ↥(𝒟 d)) ⦃j : ZMod 2⦄ ⦃m : E⦄,
    m ∈ ℰ j → covDeriv d D m ∈ ℰ (d + j)
  /-- Additivity of `covDeriv d D` in `D ∈ 𝒟 d`. -/
  add_deriv : ∀ (d : ZMod 2) (D₁ D₂ : ↥(𝒟 d)) (m : E),
    covDeriv d (D₁ + D₂) m = covDeriv d D₁ m + covDeriv d D₂ m
  /-- Left `ℱ`-linearity of `covDeriv` in `D` whenever `f • D` lies in `𝒟 (k + d)`. -/
  smul_deriv : ∀ ⦃k d : ZMod 2⦄ ⦃f : ℱ⦄, f ∈ ℱ_gr k → ∀ (D : ↥(𝒟 d))
    (hfD : f • (D : ℱ →ₗ[R] ℱ) ∈ 𝒟 (k + d)) (m : E),
    covDeriv (k + d) ⟨f • (D : ℱ →ₗ[R] ℱ), hfD⟩ m = f • covDeriv d D m
  /-- Graded Leibniz rule: for `D ∈ 𝒟 d` and `f ∈ ℱ_gr i`,
  `conn_D(f • m) = D(f) • m + koszulSign d i • (f • conn_D(m))`. -/
  leibniz : ∀ (d : ZMod 2) (D : ↥(𝒟 d)) ⦃i : ZMod 2⦄ ⦃f : ℱ⦄, f ∈ ℱ_gr i → ∀ (m : E),
    covDeriv d D (f • m) = (D : ℱ →ₗ[R] ℱ) f • m + koszulSign d i • (f • covDeriv d D m)

/-- A full superconnection on `(E, ℰ)` over `(ℱ, ℱ_gr)` is a reduced superconnection along the
full superderivation family `superderivationSubmodule ℱ_gr`. -/
abbrev Superconnection {R ℱ E : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
    (ℱ_gr : ZMod 2 → Submodule R ℱ) [AddCommGroup E] [Module R E] [Module ℱ E]
    (ℰ : ZMod 2 → Submodule R E) : Type _ :=
  ReducedSuperconnection ℱ_gr (superderivationSubmodule ℱ_gr) ℰ

namespace ReducedSuperconnection

section ConnAPI
variable {R ℱ E : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
  {ℱ_gr : ZMod 2 → Submodule R ℱ} {𝒟 : ZMod 2 → Submodule R (ℱ →ₗ[R] ℱ)}
  [AddCommGroup E] [Module R E] [Module ℱ E] {ℰ : ZMod 2 → Submodule R E}
  (conn : ReducedSuperconnection ℱ_gr 𝒟 ℰ)

private lemma covDeriv_subtype_ext {d : ZMod 2} {D₁ D₂ : ℱ →ₗ[R] ℱ}
    (h₁ : D₁ ∈ 𝒟 d) (h₂ : D₂ ∈ 𝒟 d) (h : D₁ = D₂) :
    conn.covDeriv d ⟨D₁, h₁⟩ = conn.covDeriv d ⟨D₂, h₂⟩ := by
  subst h; rfl

/-- For `D ∈ 𝒟 d`, `conn.covDeriv d D` is homogeneous of degree `d` on `(E, ℰ)`. -/
theorem isHomogeneous (d : ZMod 2) (D : ↥(𝒟 d)) :
    TauCeti.LinearMap.IsHomogeneous (conn.covDeriv d D) ℰ ℰ d :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun j m hm ↦ by
    rw [add_comm j d]; exact conn.map_mem d D hm

/-- Transporting `covDeriv` across a parity equality `d₁ = d₂`. -/
theorem covDeriv_cast {d₁ d₂ : ZMod 2} (h : d₁ = d₂) (D : ↥(𝒟 d₁)) :
    conn.covDeriv d₂ ⟨(D : ℱ →ₗ[R] ℱ), h ▸ D.2⟩ = conn.covDeriv d₁ D := by
  subst h; rfl

/-- `conn.covDeriv d 0 = 0`. -/
@[simp, grind =]
theorem covDeriv_zero (d : ZMod 2) : conn.covDeriv d 0 = 0 := by
  ext m; simpa using congrArg (· - conn.covDeriv d 0 m)
    (by rw [← conn.add_deriv d 0 0 m, add_zero] :
      conn.covDeriv d 0 m + conn.covDeriv d 0 m = conn.covDeriv d 0 m)

/-- `conn.covDeriv d (-D) = -conn.covDeriv d D`. -/
theorem covDeriv_neg (d : ZMod 2) (D : ↥(𝒟 d)) : conn.covDeriv d (-D) = -conn.covDeriv d D := by
  ext m; rw [LinearMap.neg_apply, eq_neg_iff_add_eq_zero, ← conn.add_deriv, neg_add_cancel,
    covDeriv_zero, LinearMap.zero_apply]

/-- `conn.covDeriv d (D₁ - D₂) = conn.covDeriv d D₁ - conn.covDeriv d D₂`. -/
theorem covDeriv_sub (d : ZMod 2) (D₁ D₂ : ↥(𝒟 d)) :
    conn.covDeriv d (D₁ - D₂) = conn.covDeriv d D₁ - conn.covDeriv d D₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; ext m; rw [LinearMap.add_apply, LinearMap.neg_apply,
    conn.add_deriv, conn.covDeriv_neg, LinearMap.neg_apply]

/-- `ℤˣ`-scalar linearity of `conn.covDeriv d`. -/
theorem covDeriv_units_smul (d : ZMod 2) (u : ℤˣ) (D : ↥(𝒟 d)) :
    conn.covDeriv d (u • D) = u • conn.covDeriv d D := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul, covDeriv_neg]

/-- Even `ℱ`-scalar linearity of `conn.covDeriv d` for `f ∈ ℱ_gr 0`. -/
theorem covDeriv_smul_zero {d : ZMod 2} {f : ℱ} (hf : f ∈ ℱ_gr 0) (D : ↥(𝒟 d))
    (hfD : f • (D : ℱ →ₗ[R] ℱ) ∈ 𝒟 d) (m : E) :
    conn.covDeriv d ⟨f • (D : ℱ →ₗ[R] ℱ), hfD⟩ m = f • conn.covDeriv d D m :=
  (LinearMap.congr_fun (conn.covDeriv_cast (zero_add d).symm ⟨f • (D : ℱ →ₗ[R] ℱ), hfD⟩)
    m).symm.trans (conn.smul_deriv hf D _ m)

/-- `R`-scalar linearity of `conn.covDeriv d` in `D ∈ 𝒟 d`. -/
theorem covDeriv_smul [GradedAlgebra ℱ_gr] [IsScalarTower R ℱ E]
    (d : ZMod 2) (r : R) (D : ↥(𝒟 d)) : conn.covDeriv d (r • D) = r • conn.covDeriv d D := by
  ext m
  have heq : algebraMap R ℱ r • (D : ℱ →ₗ[R] ℱ) = ((r • D : ↥(𝒟 d)) : ℱ →ₗ[R] ℱ) := by
    ext g; simp [Algebra.smul_def]
  have hfD : algebraMap R ℱ r • (D : ℱ →ₗ[R] ℱ) ∈ 𝒟 d := heq ▸ (r • D).2
  rw [LinearMap.smul_apply, ← show (⟨algebraMap R ℱ r • (D : ℱ →ₗ[R] ℱ), hfD⟩ : ↥(𝒟 d)) =
      r • D from Subtype.ext heq,
    conn.covDeriv_smul_zero (SetLike.algebraMap_mem_graded ℱ_gr r) D hfD m, algebraMap_smul]

/-- Bundled `R`-linear covariant derivative map `↥(𝒟 d) →ₗ[R] (E →ₗ[R] E)`. -/
def covDerivLinearMap [GradedAlgebra ℱ_gr] [IsScalarTower R ℱ E] (d : ZMod 2) :
    ↥(𝒟 d) →ₗ[R] (E →ₗ[R] E) where
  toFun := conn.covDeriv d
  map_add' D₁ D₂ := LinearMap.ext (conn.add_deriv d D₁ D₂)
  map_smul' := conn.covDeriv_smul d

/-- The curvature operator `R(D₁, D₂) = [conn_{D₁}, conn_{D₂}]_s - conn_{[D₁, D₂]_s}` of a
reduced superconnection for a pair `D₁ ∈ 𝒟 d₁`, `D₂ ∈ 𝒟 d₂` whose supercommutator lies in
`𝒟 (d₁ + d₂)`. -/
def curvature {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hbr : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₁ + d₂)) : E →ₗ[R] E :=
  supercommutator d₁ d₂ (conn.covDeriv d₁ D₁) (conn.covDeriv d₂ D₂) -
    conn.covDeriv (d₁ + d₂) ⟨supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ), hbr⟩

/-- Definitional unfolding of `conn.curvature D₁ D₂ hbr`. -/
theorem curvature_def {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hbr : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₁ + d₂)) :
    conn.curvature D₁ D₂ hbr = supercommutator d₁ d₂ (conn.covDeriv d₁ D₁) (conn.covDeriv d₂ D₂) -
      conn.covDeriv (d₁ + d₂) ⟨supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ), hbr⟩ :=
  rfl

/-- Pointwise evaluation of `conn.curvature D₁ D₂ hbr`. -/
theorem curvature_apply {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hbr : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₁ + d₂)) (m : E) :
    conn.curvature D₁ D₂ hbr m = conn.covDeriv d₁ D₁ (conn.covDeriv d₂ D₂ m) -
      koszulSign d₁ d₂ • conn.covDeriv d₂ D₂ (conn.covDeriv d₁ D₁ m) -
      conn.covDeriv (d₁ + d₂) ⟨supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ), hbr⟩ m :=
  rfl

/-- When `supercommutator d₁ d₂ D₁ D₂ = 0`, the reduced curvature simplifies to
`supercommutator d₁ d₂ (conn.covDeriv d₁ D₁) (conn.covDeriv d₂ D₂)`. -/
theorem reducedCurvature_zero_bracket {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hzero : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) = 0) :
    conn.curvature D₁ D₂ (hzero.symm ▸ (𝒟 (d₁ + d₂)).zero_mem) =
      supercommutator d₁ d₂ (conn.covDeriv d₁ D₁) (conn.covDeriv d₂ D₂) := by
  rw [curvature_def, show (⟨supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ),
      hzero.symm ▸ (𝒟 (d₁ + d₂)).zero_mem⟩ : ↥(𝒟 (d₁ + d₂))) = 0 from Subtype.ext hzero,
    conn.covDeriv_zero, sub_zero]

/-- `conn.curvature D₁ D₂ hbr` is homogeneous of degree `d₁ + d₂` on `(E, ℰ)`. -/
theorem isHomogeneous_curvature {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hbr : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₁ + d₂)) :
    TauCeti.LinearMap.IsHomogeneous (conn.curvature D₁ D₂ hbr) ℰ ℰ (d₁ + d₂) :=
  (isHomogeneous_supercommutator (conn.isHomogeneous d₁ D₁) (conn.isHomogeneous d₂ D₂)).sub
    (conn.isHomogeneous (d₁ + d₂) ⟨_, hbr⟩)

/-- **`ℱ`-tensoriality of curvature**: for `D₁ ∈ 𝒟 d₁`, `D₂ ∈ 𝒟 d₂` with
`[D₁, D₂]_s ∈ 𝒟 (d₁ + d₂)` and homogeneous `f ∈ ℱ_gr i`,
`R(D₁, D₂)(f • m) = koszulSign (d₁ + d₂) i • (f • R(D₁, D₂)(m))`. -/
theorem curvature_smul_right (h𝒟 : ∀ d, 𝒟 d ≤ superderivationSubmodule ℱ_gr d)
    {d₁ d₂ i : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hbr : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₁ + d₂))
    {f : ℱ} (hf : f ∈ ℱ_gr i) (m : E) :
    conn.curvature D₁ D₂ hbr (f • m) =
      koszulSign (d₁ + d₂) i • (f • conn.curvature D₁ D₂ hbr m) := by
  have hD₁ := h𝒟 d₁ D₁.2; have hD₂ := h𝒟 d₂ D₂.2
  have hs1 : koszulSign d₁ d₂ * koszulSign d₂ (i + d₁) = koszulSign d₂ i := by
    rw [koszulSign_add_right, koszulSign_comm d₂ d₁, mul_left_comm, koszulSign_mul_self, mul_one]
  have hs2 : koszulSign d₁ d₂ * koszulSign d₁ i = koszulSign d₁ (i + d₂) := by
    rw [← koszulSign_add_right, add_comm]
  have hs3 : (koszulSign d₁ d₂ * (koszulSign d₁ i * koszulSign d₂ i)) •
      (f • conn.covDeriv d₂ D₂ (conn.covDeriv d₁ D₁ m)) = koszulSign (d₁ + d₂) i •
        (f • (koszulSign d₁ d₂ • conn.covDeriv d₂ D₂ (conn.covDeriv d₁ D₁ m))) := by
    rw [← koszulSign_add_left, mul_comm (koszulSign d₁ d₂), ← smul_smul,
      (units_smul_module_smul (koszulSign d₁ d₂) f _).2]
  rw [curvature_apply, curvature_apply, conn.leibniz d₂ D₂ hf m, map_add, map_units_smul,
    conn.leibniz d₁ D₁ (hD₂.map_mem hf) m, conn.leibniz d₁ D₁ hf (conn.covDeriv d₂ D₂ m),
    conn.leibniz d₁ D₁ hf m, map_add, map_units_smul,
    conn.leibniz d₂ D₂ (hD₁.map_mem hf) m, conn.leibniz d₂ D₂ hf (conn.covDeriv d₁ D₁ m),
    conn.leibniz (d₁ + d₂) ⟨_, hbr⟩ hf m, supercommutator_linearMap_apply]
  simp only [smul_add, smul_sub, sub_smul, smul_smul]
  rw [← koszulSign_add_left, add_comm d₂ d₁, hs1, hs2, hs3,
    (units_smul_module_smul (koszulSign d₁ d₂) f _).2,
    (units_smul_module_smul (koszulSign d₁ d₂) ((D₂ : ℱ →ₗ[R] ℱ) ((D₁ : ℱ →ₗ[R] ℱ) f)) m).1]
  simp only [smul_smul, add_comm d₁ d₂]; abel

/-- Graded skew-symmetry of curvature: `R(D₁, D₂) = -(koszulSign d₁ d₂ • R(D₂, D₁))`. -/
theorem curvature_skew {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (h₁₂ : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₁ + d₂))
    (h₂₁ : supercommutator d₂ d₁ (D₂ : ℱ →ₗ[R] ℱ) (D₁ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₂ + d₁)) :
    conn.curvature D₁ D₂ h₁₂ = -(koszulSign d₁ d₂ • conn.curvature D₂ D₁ h₂₁) := by
  have hcov_br : conn.covDeriv (d₁ + d₂)
      ⟨supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ), h₁₂⟩ =
        -(koszulSign d₁ d₂ • conn.covDeriv (d₂ + d₁)
          ⟨supercommutator d₂ d₁ (D₂ : ℱ →ₗ[R] ℱ) (D₁ : ℱ →ₗ[R] ℱ), h₂₁⟩) := by
    rw [covDeriv_subtype_ext conn h₁₂
        ((add_comm d₂ d₁) ▸ neg_mem (units_smul_mem (koszulSign d₁ d₂) h₂₁))
        (supercommutator_skew d₁ d₂ D₁.1 D₂.1),
      conn.covDeriv_cast (add_comm d₂ d₁) ⟨-(koszulSign d₁ d₂ • supercommutator d₂ d₁ D₂.1 D₁.1),
        neg_mem (units_smul_mem (koszulSign d₁ d₂) h₂₁)⟩]
    exact (conn.covDeriv_neg (d₂ + d₁) ⟨koszulSign d₁ d₂ • supercommutator d₂ d₁ D₂.1 D₁.1,
      units_smul_mem (koszulSign d₁ d₂) h₂₁⟩).trans
      (congrArg (-·) (conn.covDeriv_units_smul (d₂ + d₁) (koszulSign d₁ d₂) ⟨_, h₂₁⟩))
  rw [curvature_def, curvature_def,
    supercommutator_skew d₁ d₂ (conn.covDeriv d₁ D₁) (conn.covDeriv d₂ D₂), hcov_br, smul_sub,
    neg_sub_neg, neg_sub]

end ConnAPI

section OfConnectionForm

private theorem rTensor_superderivation_leibniz {R ℱ V : Type*} [CommRing R] [Ring ℱ]
    [Algebra R ℱ] (ℱ_gr : ZMod 2 → Submodule R ℱ) [AddCommGroup V] [Module R V]
    {d : ZMod 2} {D : ℱ →ₗ[R] ℱ} (hD : IsSuperderivation ℱ_gr d D)
    {i : ZMod 2} {f : ℱ} (hf : f ∈ ℱ_gr i) (m : ℱ ⊗[R] V) :
    LinearMap.rTensor V D (f • m) = D f • m + koszulSign d i • (f • LinearMap.rTensor V D m) :=
  TensorProduct.inductionOn m (fun g v ↦ by
    rw [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, hD.leibniz hf g,
      TensorProduct.add_tmul, (units_smul_tmul (koszulSign d i) (f * D g) v).1,
      LinearMap.rTensor_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul]) (fun m₁ m₂ hm₁ hm₂ ↦ by
    rw [TensorProduct.smul_add, (LinearMap.rTensor V D).map_add (f • m₁) (f • m₂),
      (LinearMap.rTensor V D).map_add m₁ m₂, hm₁, hm₂, smul_add, smul_add, smul_add]; abel)

variable {R ℱ V : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
  (ℱ_gr : ZMod 2 → Submodule R ℱ) [GradedAlgebra ℱ_gr] [IsSuperCommutative ℱ_gr]
  {𝒟 : ZMod 2 → Submodule R (ℱ →ₗ[R] ℱ)} (h𝒟 : ∀ d, 𝒟 d ≤ superderivationSubmodule ℱ_gr d)
  [AddCommGroup V] [Module R V] (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
  (ω : ∀ {d : ZMod 2}, ↥(𝒟 d) → ℱ ⊗[R] Module.End R V)
  (hω_mem : ∀ {d : ZMod 2} (D : ↥(𝒟 d)),
    ω D ∈ tensorGrading ℱ_gr (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱) d)
  (hω_add : ∀ {d : ZMod 2} (D₁ D₂ : ↥(𝒟 d)), ω (D₁ + D₂) = ω D₁ + ω D₂)
  (hω_smul : ∀ ⦃k d : ZMod 2⦄ ⦃f : ℱ⦄, f ∈ ℱ_gr k → ∀ (D : ↥(𝒟 d))
    (hfD : f • (D : ℱ →ₗ[R] ℱ) ∈ 𝒟 (k + d)), ω ⟨f • (D : ℱ →ₗ[R] ℱ), hfD⟩ = f • ω D)

/-- Construct a `ReducedSuperconnection` on `ℱ ⊗[R] V` (graded by `tensorGrading ℱ_gr 𝒱`) from
an `ℱ`-linear parity-preserving connection form `ω` via `D ⊗ id + koszulEndAction ℱ_gr 𝒱 (ω D)`. -/
def ofConnectionForm : ReducedSuperconnection ℱ_gr 𝒟 (tensorGrading ℱ_gr 𝒱) where
  covDeriv d D := LinearMap.rTensor V (D : ℱ →ₗ[R] ℱ) + koszulEndAction ℱ_gr 𝒱 (ω D)
  map_mem d D j m hm := by
    rw [LinearMap.add_apply, add_comm d j]
    refine add_mem ?_ ((isHomogeneous_koszulEndAction ℱ_gr 𝒱 (hω_mem D)).map_mem hm)
    exact tensorGrading_induction ℱ_gr 𝒱
      (motive := fun m ↦ LinearMap.rTensor V (D : ℱ →ₗ[R] ℱ) m ∈ tensorGrading ℱ_gr 𝒱 (j + d))
      (fun a b g v hg hv hab ↦ by
      rw [LinearMap.rTensor_tmul, ← hab, show a + b + d = (a + d) + b by abel]
      exact tmul_mem_tensorGrading ℱ_gr 𝒱 ((h𝒟 d D.2).map_mem hg) hv)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂) hm
  add_deriv d D₁ D₂ m := by
    have hr : LinearMap.rTensor V ((D₁ + D₂ : ↥(𝒟 d)) : ℱ →ₗ[R] ℱ) m =
        LinearMap.rTensor V D₁.1 m + LinearMap.rTensor V D₂.1 m :=
      TensorProduct.inductionOn m (fun _ _ ↦ by simp)
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; abel)
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hr, hω_add, map_add,
      LinearMap.add_apply]; abel
  smul_deriv k d f hf D hfD m := by
    have hr : LinearMap.rTensor V (f • (D : ℱ →ₗ[R] ℱ)) m = f • LinearMap.rTensor V D.1 m :=
      TensorProduct.inductionOn m (fun _ _ ↦ by
        rw [LinearMap.rTensor_tmul, LinearMap.smul_apply, smul_eq_mul, LinearMap.rTensor_tmul,
          TensorProduct.smul_tmul', smul_eq_mul])
        (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, map_add, smul_add])
    rw [LinearMap.add_apply, LinearMap.add_apply, hr, hω_smul hf D hfD,
      koszulEndAction_smul_left, smul_add]
  leibniz d D i f hf m := by
    rw [LinearMap.add_apply, LinearMap.add_apply, rTensor_superderivation_leibniz ℱ_gr
      (h𝒟 d D.2) hf m, koszulEndAction_smul_right ℱ_gr 𝒱 (hω_mem D) hf m, smul_add, smul_add]
    abel

/-- Definitional evaluation of `ofConnectionForm` covariant derivatives. -/
@[simp, grind =]
theorem ofConnectionForm_covDeriv (d : ZMod 2) (D : ↥(𝒟 d)) :
    (ofConnectionForm ℱ_gr h𝒟 𝒱 ω hω_mem hω_add hω_smul).covDeriv d D =
      LinearMap.rTensor V (D : ℱ →ₗ[R] ℱ) + koszulEndAction ℱ_gr 𝒱 (ω D) := rfl

/-- **Cartan Structure Equation** for `ofConnectionForm`:
`R(D₁, D₂) = K((D₁ ⊗ id)(ω D₂) - koszulSign d₁ d₂ • (D₂ ⊗ id)(ω D₁) - ω([D₁, D₂]_s)) +
[K(ω D₁), K(ω D₂)]_s`. -/
theorem curvature_ofConnectionForm {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hbr : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) ∈ 𝒟 (d₁ + d₂)) :
    ReducedSuperconnection.curvature
        (ofConnectionForm ℱ_gr h𝒟 𝒱 ω hω_mem hω_add hω_smul) D₁ D₂ hbr =
      koszulEndAction ℱ_gr 𝒱 (LinearMap.rTensor (Module.End R V) (D₁ : ℱ →ₗ[R] ℱ) (ω D₂) -
        koszulSign d₁ d₂ • LinearMap.rTensor (Module.End R V) (D₂ : ℱ →ₗ[R] ℱ) (ω D₁) -
        ω ⟨supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ), hbr⟩) +
      supercommutator d₁ d₂ (koszulEndAction ℱ_gr 𝒱 (ω D₁)) (koszulEndAction ℱ_gr 𝒱 (ω D₂)) := by
  have hr_sub : LinearMap.rTensor V (D₁.1 * D₂.1 - koszulSign d₁ d₂ • (D₂.1 * D₁.1)) =
      LinearMap.rTensor V (D₁.1 * D₂.1) - koszulSign d₁ d₂ • LinearMap.rTensor V (D₂.1 * D₁.1) :=
    TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.sub_apply, units_smul_linearMap_apply, LinearMap.rTensor_tmul,
        TensorProduct.sub_tmul, (units_smul_tmul (koszulSign d₁ d₂) _ _).1]
  have hr_br : supercommutator d₁ d₂ (LinearMap.rTensor V (D₁ : ℱ →ₗ[R] ℱ))
      (LinearMap.rTensor V (D₂ : ℱ →ₗ[R] ℱ)) =
      LinearMap.rTensor V (supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ)) :=
    TensorProduct.ext' fun _ _ ↦ by
      rw [supercommutator_linearMap_apply, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        supercommutator_def, hr_sub, LinearMap.sub_apply, units_smul_linearMap_apply,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]; rfl
  have h12 := supercommutator_rTensor_koszulEndAction ℱ_gr 𝒱 (h𝒟 d₁ D₁.2) (hω_mem D₂)
  have h21 : supercommutator d₁ d₂ (koszulEndAction ℱ_gr 𝒱 (ω D₁))
      (LinearMap.rTensor V (D₂ : ℱ →ₗ[R] ℱ)) = -(koszulSign d₁ d₂ • koszulEndAction ℱ_gr 𝒱
        (LinearMap.rTensor (Module.End R V) (D₂ : ℱ →ₗ[R] ℱ) (ω D₁))) := by
    rw [supercommutator_skew d₁ d₂,
      supercommutator_rTensor_koszulEndAction ℱ_gr 𝒱 (h𝒟 d₂ D₂.2) (hω_mem D₁)]
  rw [curvature_def, ofConnectionForm_covDeriv, ofConnectionForm_covDeriv,
    ofConnectionForm_covDeriv, supercommutator_add_left, supercommutator_add_right,
    supercommutator_add_right, hr_br, h12, h21, map_sub, map_sub, map_units_smul]; abel

end OfConnectionForm

end ReducedSuperconnection

namespace Superconnection

/-- Left multiplication of a parity-`d` superderivation by `f ∈ ℱ_gr k` yields a parity-`(k + d)`
superderivation when `(ℱ, ℱ_gr)` is supercommutative. -/
theorem smul_mem_superderivationSubmodule {R ℱ : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
    {ℱ_gr : ZMod 2 → Submodule R ℱ} [SetLike.GradedMul ℱ_gr] [IsSuperCommutative ℱ_gr]
    {k d : ZMod 2} {f : ℱ} (hf : f ∈ ℱ_gr k) {D : ℱ →ₗ[R] ℱ}
    (hD : D ∈ superderivationSubmodule ℱ_gr d) :
    f • D ∈ superderivationSubmodule ℱ_gr (k + d) := by
  rw [mem_superderivationSubmodule_iff] at hD ⊢
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun j g hg ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, add_left_comm j k d]
    exact SetLike.mul_mem_graded hf (hD.isHomogeneous.map_mem hg), fun i a ha b ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hD.leibniz ha b, mul_add, mul_assoc,
      (units_smul_mul (koszulSign d i) f (a * D b)).2, ← mul_assoc f a (D b),
      IsSuperCommutative.mul_comm_koszul hf ha, (units_smul_mul (koszulSign k i) (a * f) (D b)).1,
      smul_smul, mul_assoc a f (D b), mul_comm (koszulSign d i) (koszulSign k i),
      ← koszulSign_add_left]⟩

section FullAPI
variable {R ℱ E : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
  {ℱ_gr : ZMod 2 → Submodule R ℱ} [AddCommGroup E] [Module R E] [Module ℱ E]
  {ℰ : ZMod 2 → Submodule R E} (conn : Superconnection ℱ_gr ℰ)

/-- Full `ℱ`-linearity in `D` for a `Superconnection`. -/
theorem covDeriv_smul [SetLike.GradedMul ℱ_gr] [IsSuperCommutative ℱ_gr] {k d : ZMod 2} {f : ℱ}
    (hf : f ∈ ℱ_gr k) (D : ↥(superderivationSubmodule ℱ_gr d)) (m : E) :
    conn.covDeriv (k + d) ⟨f • (D : ℱ →ₗ[R] ℱ), smul_mem_superderivationSubmodule hf D.2⟩ m =
      f • conn.covDeriv d D m := conn.smul_deriv hf D (smul_mem_superderivationSubmodule hf D.2) m

/-- Unconditional curvature operator `R(D₁, D₂)` of a full `Superconnection`. -/
def curvature {d₁ d₂ : ZMod 2} (D₁ : ↥(superderivationSubmodule ℱ_gr d₁))
    (D₂ : ↥(superderivationSubmodule ℱ_gr d₂)) : E →ₗ[R] E :=
  ReducedSuperconnection.curvature conn D₁ D₂ (D₁.2.supercommutator D₂.2)

/-- `ℱ`-tensoriality of curvature for a full `Superconnection`. -/
theorem curvature_smul_right {d₁ d₂ i : ZMod 2} (D₁ : ↥(superderivationSubmodule ℱ_gr d₁))
    (D₂ : ↥(superderivationSubmodule ℱ_gr d₂)) {f : ℱ} (hf : f ∈ ℱ_gr i) (m : E) :
    conn.curvature D₁ D₂ (f • m) = koszulSign (d₁ + d₂) i • (f • conn.curvature D₁ D₂ m) :=
  ReducedSuperconnection.curvature_smul_right conn (fun _ _ h ↦ h) D₁ D₂ _ hf m

/-- Graded skew-symmetry of curvature for a full `Superconnection`. -/
theorem curvature_skew {d₁ d₂ : ZMod 2} (D₁ : ↥(superderivationSubmodule ℱ_gr d₁))
    (D₂ : ↥(superderivationSubmodule ℱ_gr d₂)) :
    conn.curvature D₁ D₂ = -(koszulSign d₁ d₂ • conn.curvature D₂ D₁) :=
  ReducedSuperconnection.curvature_skew conn D₁ D₂ _ _

end FullAPI

/-- Construct a `Superconnection` on `ℱ ⊗[R] V` from an `ℱ`-linear connection form `ω`. -/
def ofConnectionForm {R ℱ V : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
    (ℱ_gr : ZMod 2 → Submodule R ℱ) [GradedAlgebra ℱ_gr] [IsSuperCommutative ℱ_gr]
    [AddCommGroup V] [Module R V] (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (ω : ∀ {d : ZMod 2}, ↥(superderivationSubmodule ℱ_gr d) → ℱ ⊗[R] Module.End R V)
    (hω_mem : ∀ {d : ZMod 2} (D : ↥(superderivationSubmodule ℱ_gr d)),
      ω D ∈ tensorGrading ℱ_gr (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱) d)
    (hω_add : ∀ {d : ZMod 2} (D₁ D₂ : ↥(superderivationSubmodule ℱ_gr d)),
      ω (D₁ + D₂) = ω D₁ + ω D₂)
    (hω_smul : ∀ ⦃k d : ZMod 2⦄ ⦃f : ℱ⦄, f ∈ ℱ_gr k → ∀ (D : ↥(superderivationSubmodule ℱ_gr d))
      (hfD : f • (D : ℱ →ₗ[R] ℱ) ∈ superderivationSubmodule ℱ_gr (k + d)),
      ω ⟨f • (D : ℱ →ₗ[R] ℱ), hfD⟩ = f • ω D) :
    Superconnection ℱ_gr (tensorGrading ℱ_gr 𝒱) :=
  ReducedSuperconnection.ofConnectionForm ℱ_gr (fun _ _ h ↦ h) 𝒱 ω hω_mem hω_add hω_smul

end Superconnection

/-- Zero-bracket curvature identity for `ReducedSuperconnection`. -/
theorem reducedCurvature_zero_bracket {R ℱ E : Type*} [CommRing R] [Ring ℱ] [Algebra R ℱ]
    {ℱ_gr : ZMod 2 → Submodule R ℱ} {𝒟 : ZMod 2 → Submodule R (ℱ →ₗ[R] ℱ)}
    [AddCommGroup E] [Module R E] [Module ℱ E] {ℰ : ZMod 2 → Submodule R E}
    (conn : ReducedSuperconnection ℱ_gr 𝒟 ℰ) {d₁ d₂ : ZMod 2} (D₁ : ↥(𝒟 d₁)) (D₂ : ↥(𝒟 d₂))
    (hzero : supercommutator d₁ d₂ (D₁ : ℱ →ₗ[R] ℱ) (D₂ : ℱ →ₗ[R] ℱ) = 0) :
    conn.curvature D₁ D₂ (hzero.symm ▸ (𝒟 (d₁ + d₂)).zero_mem) =
      supercommutator d₁ d₂ (conn.covDeriv d₁ D₁) (conn.covDeriv d₂ D₂) :=
  conn.reducedCurvature_zero_bracket D₁ D₂ hzero

end ReducedSuperconnection

/-! ### Part 4: Concrete `(1 | 1)` supermatrix, non-flat, and non-involutive witnesses -/

section Witnesses

/-- Standard `(1 | 1)` index parity assignment `0 ↦ 0`, `1 ↦ 1` on `Fin 2`. -/
def grassmannMatrixParity : Fin 2 → ZMod 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

/-- Even `(1 | 1)` supermatrix `[[1, θ₀], [θ₁, 1]]` over `ExteriorAlgebra R (R × R)`, lying in
`sl(1|1)`. -/
def grassmannEvenSLMatrix (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra R (R × R)) :=
  Matrix.of ![![1, grassmannTheta0 R], ![grassmannTheta1 R, 1]]

/-- Odd `(1 | 1)` supermatrix `[[0, 0], [1, 0]]` over `ExteriorAlgebra R (R × R)`, lying in
`sl(1|1)`. -/
def grassmannOddLowerMatrix (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra R (R × R)) :=
  Matrix.of ![![0, 0], ![1, 0]]

/-- Concrete `(1 | 1)` supermatrix witness over `ExteriorAlgebra ℝ (ℝ × ℝ)`:
1. `grassmannEvenSLMatrix ℝ` is an even supermatrix in `sl(1|1)`, while `diag(1, 0)` is not.
2. The supercommutator of `[[0, θ₀], [0, 0]]` (even) and `grassmannOddLowerMatrix ℝ` (odd) is
   `diag(θ₀, -θ₀)`, which lies in `sl(1|1)` (`str₁ = 0`) while its even-formula supertrace
   `str₀ = 2 • θ₀` is nonzero. -/
theorem grassmannSupertrace_witness :
    let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))
    grassmannEvenSLMatrix ℝ ∈ matrixParitySubmodule grassmannMatrixParity 𝒜 0 ∧
      grassmannEvenSLMatrix ℝ ∈ slParitySubmodule grassmannMatrixParity 𝒜 ∧
      Matrix.of ![![(1 : ExteriorAlgebra ℝ (ℝ × ℝ)), 0], ![0, 0]] ∉
        slParitySubmodule grassmannMatrixParity 𝒜 ∧
      matrixParitySupertrace grassmannMatrixParity 1
        (supercommutator 0 1
          (Matrix.of ![![(0 : ExteriorAlgebra ℝ (ℝ × ℝ)), grassmannTheta0 ℝ], ![0, 0]])
          (grassmannOddLowerMatrix ℝ)) = 0 ∧
      matrixParitySupertrace grassmannMatrixParity 0
        (supercommutator 0 1
          (Matrix.of ![![(0 : ExteriorAlgebra ℝ (ℝ × ℝ)), grassmannTheta0 ℝ], ![0, 0]])
          (grassmannOddLowerMatrix ℝ)) ≠ 0 := by
  let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))
  have heven : grassmannEvenSLMatrix ℝ ∈ matrixParitySubmodule grassmannMatrixParity 𝒜 0 := by
    intro i j; dsimp only [𝒜]; fin_cases i <;> fin_cases j <;>
      simp [grassmannEvenSLMatrix, grassmannMatrixParity, zmod2_self_add,
        SetLike.one_mem_graded, grassmannTheta0_mem_one ℝ, grassmannTheta1_mem_one ℝ]
  have hsl_even : grassmannEvenSLMatrix ℝ ∈ slParitySubmodule grassmannMatrixParity 𝒜 := by
    rw [mem_slParitySubmodule_of_mem heven, matrixParitySupertrace_zero, Fin.sum_univ_two]
    simp [grassmannEvenSLMatrix, grassmannMatrixParity]
  have hnot_sl : Matrix.of ![![(1 : ExteriorAlgebra ℝ (ℝ × ℝ)), 0], ![0, 0]] ∉
      slParitySubmodule grassmannMatrixParity 𝒜 := by
    have hmem : Matrix.of ![![(1 : ExteriorAlgebra ℝ (ℝ × ℝ)), 0], ![0, 0]] ∈
        matrixParitySubmodule grassmannMatrixParity 𝒜 0 := fun i j ↦ by
      dsimp only [𝒜]; fin_cases i <;> fin_cases j <;>
        simp [grassmannMatrixParity, SetLike.one_mem_graded]
    rw [mem_slParitySubmodule_of_mem hmem, matrixParitySupertrace_zero, Fin.sum_univ_two]
    simp [grassmannMatrixParity]
  let M₁ : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℝ (ℝ × ℝ)) :=
    Matrix.of ![![0, grassmannTheta0 ℝ], ![0, 0]]
  have hM₁ : M₁ ∈ matrixParitySubmodule grassmannMatrixParity 𝒜 0 := fun i j ↦ by
    dsimp only [𝒜]; fin_cases i <;> fin_cases j <;>
      simp [M₁, grassmannMatrixParity, zmod2_self_add, grassmannTheta0_mem_one ℝ]
  have hN₁ : grassmannOddLowerMatrix ℝ ∈ matrixParitySubmodule grassmannMatrixParity 𝒜 1 :=
    fun i j ↦ by
      dsimp only [𝒜]; fin_cases i <;> fin_cases j <;> simp [grassmannOddLowerMatrix,
        grassmannMatrixParity, zmod2_self_add, SetLike.one_mem_graded]
  have hstr1 : matrixParitySupertrace grassmannMatrixParity 1
      (supercommutator 0 1 M₁ (grassmannOddLowerMatrix ℝ)) = 0 := by
    simpa [show (0 : ZMod 2) + 1 = 1 by decide] using
      matrixParitySupertrace_supercommutator_eq_zero hM₁ hN₁
  have hstr0 : matrixParitySupertrace grassmannMatrixParity 0
      (supercommutator 0 1 M₁ (grassmannOddLowerMatrix ℝ)) ≠ 0 := by
    rw [supercommutator_zero_left, matrixParitySupertrace_sub, matrixParitySupertrace_zero,
      matrixParitySupertrace_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [grassmannMatrixParity, koszulSign_zero_left, one_smul, koszulSign_one_one,
      Units.neg_smul, Matrix.mul_apply, Fin.sum_univ_two, M₁, grassmannOddLowerMatrix,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, add_zero, mul_zero, zero_add, sub_neg_eq_add]
    intro h2; have hθ : grassmannTheta0 ℝ = 0 := by
      simpa [← two_smul ℝ (grassmannTheta0 ℝ), smul_smul] using
        congrArg (fun x : ExteriorAlgebra ℝ (ℝ × ℝ) ↦ ((2⁻¹ : ℝ) • x)) h2
    have h1 := congrArg (CliffordAlgebra.contractLeft
      (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.fst ℝ ℝ ℝ)) hθ
    rw [grassmannTheta0_def, CliffordAlgebra.contractLeft_ι, LinearMap.fst_apply, map_one,
      map_zero] at h1; exact one_ne_zero h1
  exact ⟨heven, hsl_even, hnot_sl, hstr1, hstr0⟩

/-- Connection form `ω(D) = D(θ) ⊗ₜ swap` on `ExteriorAlgebra ℝ ℝ ⊗[ℝ] (ℝ × ℝ)`. -/
def realGrassmannConnForm {d : ZMod 2}
    (D : ↥(superderivationSubmodule (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ)) d)) :
    ExteriorAlgebra ℝ ℝ ⊗[ℝ] Module.End ℝ (ℝ × ℝ) :=
  (D : ExteriorAlgebra ℝ ℝ →ₗ[ℝ] ExteriorAlgebra ℝ ℝ) (ExteriorAlgebra.ι ℝ (1 : ℝ)) ⊗ₜ[ℝ]
    (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap

/-- `realGrassmannConnForm D` has total parity `d`. -/
theorem realGrassmannConnForm_mem {d : ZMod 2}
    (D : ↥(superderivationSubmodule (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ)) d)) :
    realGrassmannConnForm D ∈ tensorGrading (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ))
      (TauCeti.LinearMap.homogeneousSubmodule (R := ℝ) (S := ℝ)
        (prodGrading ℝ ℝ ℝ) (prodGrading ℝ ℝ ℝ)) d := by
  convert tmul_mem_tensorGrading _ _
    (D.2.map_mem (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℝ ℝ) (1 : ℝ)))
    (TauCeti.LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_one_prodComm ℝ)) using 2
  · exact (zmod2_one_add_add_one d).symm
  · rfl

/-- Concrete non-flat `Superconnection` on `ExteriorAlgebra ℝ ℝ ⊗[ℝ] (ℝ × ℝ)` constructed via
`Superconnection.ofConnectionForm`. -/
noncomputable def realGrassmannSuperconnection :
    Superconnection (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ))
      (tensorGrading (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ)) (prodGrading ℝ ℝ ℝ)) :=
  Superconnection.ofConnectionForm (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ))
    (prodGrading ℝ ℝ ℝ) realGrassmannConnForm realGrassmannConnForm_mem
    (fun _ _ ↦ by simp [realGrassmannConnForm, TensorProduct.add_tmul]) (fun _ _ _ _ _ _ ↦ by
      simp only [realGrassmannConnForm, LinearMap.smul_apply, smul_eq_mul,
        TensorProduct.smul_tmul'])

/-- Canonical odd interior contraction `∂_θ = contractLeft id` on `ExteriorAlgebra ℝ ℝ`. -/
noncomputable def realGrassmannOddDeriv :
    ↥(superderivationSubmodule (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ)) 1) :=
  ⟨CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ ℝ)) (LinearMap.id : ℝ →ₗ[ℝ] ℝ),
    mem_superderivationSubmodule_iff.mpr (isSuperderivation_contractLeft _)⟩

/-- The curvature of `realGrassmannSuperconnection` along `realGrassmannOddDeriv` evaluates on
`1 ⊗ₜ (1, 0)` to `2 • (1 ⊗ₜ (1, 0)) ≠ 0`, witnessing a genuine non-flat superconnection. -/
theorem realGrassmannSuperconnection_curvature_ne_zero :
    realGrassmannSuperconnection.curvature realGrassmannOddDeriv realGrassmannOddDeriv ≠ 0 := by
  let ℱ_gr := CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ ℝ)
  have h1_mem : (1 : ExteriorAlgebra ℝ ℝ) ∈ ℱ_gr 0 := SetLike.one_mem_graded ℱ_gr
  have hcov : ∀ v : ℝ × ℝ, realGrassmannSuperconnection.covDeriv 1 realGrassmannOddDeriv
      ((1 : ExteriorAlgebra ℝ ℝ) ⊗ₜ[ℝ] v) =
        (1 : ExteriorAlgebra ℝ ℝ) ⊗ₜ[ℝ] (LinearEquiv.prodComm ℝ ℝ ℝ v) := fun v ↦ by
    dsimp only [realGrassmannSuperconnection, Superconnection.ofConnectionForm,
      ReducedSuperconnection.ofConnectionForm, LinearMap.add_apply]
    rw [LinearMap.rTensor_tmul, realGrassmannOddDeriv.2.map_one, TensorProduct.zero_tmul,
      zero_add, realGrassmannConnForm,
      show realGrassmannOddDeriv.1 (ExteriorAlgebra.ι ℝ 1) = 1 by simp [realGrassmannOddDeriv],
      koszulEndAction_tmul_of_mem ℱ_gr (prodGrading ℝ ℝ ℝ) 1 (isHomogeneous_one_prodComm ℝ)
        h1_mem v, koszulSign_zero_right 1, one_smul, one_mul, LinearEquiv.coe_coe]
  have hcurv : realGrassmannSuperconnection.curvature realGrassmannOddDeriv realGrassmannOddDeriv
      ((1 : ExteriorAlgebra ℝ ℝ) ⊗ₜ[ℝ] ((1 : ℝ), 0)) =
        (2 : ℝ) • ((1 : ExteriorAlgebra ℝ ℝ) ⊗ₜ[ℝ] ((1 : ℝ), 0)) := by
    have h0' : (⟨supercommutator 1 1 realGrassmannOddDeriv.1 realGrassmannOddDeriv.1,
        realGrassmannOddDeriv.2.supercommutator realGrassmannOddDeriv.2⟩ :
        ↥(superderivationSubmodule ℱ_gr (1 + 1))) = 0 :=
      Subtype.ext (supercommutator_contractLeft_self (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    dsimp only [Superconnection.curvature, ReducedSuperconnection.curvature, LinearMap.sub_apply]
    rw [h0', realGrassmannSuperconnection.covDeriv_zero, LinearMap.zero_apply, sub_zero,
      supercommutator_linearMap_apply, hcov (1, 0), LinearEquiv.prodComm_apply,
      Prod.swap_prod_mk, hcov (0, 1), LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
      koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, two_smul]
  intro h
  have heval := congrArg ((TensorProduct.lid ℝ (ℝ × ℝ)).toLinearMap.comp
    (LinearMap.rTensor (ℝ × ℝ) (exteriorAugmentation ℝ ℝ).toLinearMap))
    (LinearMap.congr_fun h ((1 : ExteriorAlgebra ℝ ℝ) ⊗ₜ[ℝ] ((1 : ℝ), 0)))
  rw [hcurv, LinearMap.zero_apply, map_smul, map_zero, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one (exteriorAugmentation ℝ ℝ),
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul, Prod.smul_mk, smul_eq_mul, mul_one,
    Prod.mk_eq_zero] at heval
  exact two_ne_zero heval.1

/-- Non-involutive `ZMod 2`-graded family of superderivations on `ExteriorAlgebra ℝ (ℝ × ℝ)`
generated by `θ₀ ∂₁` in parity `0` and `∂₀` in parity `1`. -/
def nonInvolutiveDerivFamily :
    ZMod 2 → Submodule ℝ (ExteriorAlgebra ℝ (ℝ × ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (ℝ × ℝ))
  | 0 => Submodule.span ℝ
      {grassmannTheta0 ℝ • CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.snd ℝ ℝ ℝ)}
  | 1 => Submodule.span ℝ
      {CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.fst ℝ ℝ ℝ)}

/-- `nonInvolutiveDerivFamily` consists of superderivations, is NOT closed under supercommutators
(`[θ₀ ∂₁, ∂₀]_s = ∂₁` escapes `nonInvolutiveDerivFamily 1`), and yet admits a flat
`ReducedSuperconnection`. -/
theorem nonInvolutive_reducedSuperconnection_witness :
    (∀ d, nonInvolutiveDerivFamily d ≤
      superderivationSubmodule (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))) d) ∧
      (∃ X ∈ nonInvolutiveDerivFamily 0, ∃ Y ∈ nonInvolutiveDerivFamily 1,
        supercommutator 0 1 X Y ∉ nonInvolutiveDerivFamily (0 + 1)) ∧
      Nonempty (ReducedSuperconnection
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))) nonInvolutiveDerivFamily
        (tensorGrading (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ)))
          (prodGrading ℝ ℝ ℝ))) := by
  let d0 := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.fst ℝ ℝ ℝ)
  let d1 := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (ℝ × ℝ))) (LinearMap.snd ℝ ℝ ℝ)
  let D0 : ExteriorAlgebra ℝ (ℝ × ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (ℝ × ℝ) := grassmannTheta0 ℝ • d1
  have hD0 : D0 ∈ superderivationSubmodule
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))) 0 := by
    simpa only [zmod2_self_add] using Superconnection.smul_mem_superderivationSubmodule
      (grassmannTheta0_mem_one ℝ) (mem_superderivationSubmodule_iff.mpr
        (isSuperderivation_contractLeft (LinearMap.snd ℝ ℝ ℝ)))
  have hd0 : d0 ∈ superderivationSubmodule
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))) 1 :=
    mem_superderivationSubmodule_iff.mpr (isSuperderivation_contractLeft (LinearMap.fst ℝ ℝ ℝ))
  have h𝒟 : ∀ d, nonInvolutiveDerivFamily d ≤
      superderivationSubmodule (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))) d := by
    intro d; rcases eq_zero_or_eq_one d with rfl | rfl
    · change Submodule.span ℝ {D0} ≤ _; rw [Submodule.span_le, Set.singleton_subset_iff]; exact hD0
    · change Submodule.span ℝ {d0} ≤ _; rw [Submodule.span_le, Set.singleton_subset_iff]; exact hd0
  have hnot_closed : ∃ X ∈ nonInvolutiveDerivFamily 0, ∃ Y ∈ nonInvolutiveDerivFamily 1,
      supercommutator 0 1 X Y ∉ nonInvolutiveDerivFamily (0 + 1) := by
    refine ⟨D0, Submodule.subset_span rfl, d0, Submodule.subset_span rfl, fun hmem ↦ ?_⟩
    rw [zero_add] at hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have heval := LinearMap.congr_fun hc (grassmannTheta1 ℝ)
    rw [supercommutator_zero_left] at heval
    change c • d0 (grassmannTheta1 ℝ) = D0 (d0 (grassmannTheta1 ℝ)) - d0 (D0 (grassmannTheta1 ℝ))
      at heval
    dsimp only [D0] at heval
    rw [show d0 (grassmannTheta1 ℝ) = 0 by simp [d0, grassmannTheta1_def], smul_zero, map_zero,
      zero_sub, LinearMap.smul_apply, smul_eq_mul, contractLeft_snd_grassmannTheta1 ℝ, mul_one,
      show d0 (grassmannTheta0 ℝ) = 1 by simp [d0, grassmannTheta0_def]] at heval
    exact one_ne_zero (neg_eq_zero.mp heval.symm)
  exact ⟨h𝒟, hnot_closed, ⟨ReducedSuperconnection.ofConnectionForm
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × ℝ))) h𝒟 (prodGrading ℝ ℝ ℝ)
    (fun _ ↦ 0) (fun _ ↦ zero_mem _) (fun _ _ ↦ (add_zero 0).symm)
    (fun _ _ _ _ _ _ ↦ by simp)⟩⟩

end Witnesses
end Superalgebra
