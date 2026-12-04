/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Invariant.ChevalleyShephardTodd
public import PaperLib.RingTheory.Invariant.MooreDeterminant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RepresentationTheory.Pseudoreflection
import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd

/-!
# General Chevalley–Shephard–Todd Theorem for Finite Matrix Groups

Let $K$ be a field of characteristic zero and let $G \le \mathrm{GL}_n(K)$ be a finite subgroup
acting on the polynomial algebra $K[X_0, \dots, X_{n-1}]$ (`MvPolynomial (Fin n) K`) by linear
column substitution (`MvPolynomial.instMulSemiringActionGeneralLinearGroup`).

This module bridges the abstract coordinate-free Chevalley–Shephard–Todd theorem on symmetric
algebras (`TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd`) to concrete matrix
subgroups $G \le \mathrm{GL}_n(K)$ and polynomial rings `MvPolynomial (Fin n) K`:
1. The contragredient automorphism $\sigma \mapsto (\sigma^{-1})^{\mathsf{T}}$ of
   $\mathrm{GL}_n(R)$ (`Matrix.GeneralLinearGroup.contragredientGLHom`) and the exact
   correspondence between column substitution (`MvPolynomial.generalLinearAlgHom`) and row
   substitution $h \mapsto h(A \cdot \mathbf{x})$ (`MvPolynomial.generalLinearRowAlgHom`,
   `MvPolynomial.eval_generalLinearGroup_smul`,
   `MvPolynomial.generalLinearRowAlgHom_eq_iff_smul_eq`).
2. Preservation of pseudo-reflections and pseudo-reflection groups under the contragredient
   automorphism (`Matrix.GeneralLinearGroup.isPseudoReflection_contragredientGLHom_iff`,
   `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_map_contragredientGLHom_iff`).
3. The full **Chevalley–Shephard–Todd theorem** in characteristic zero for arbitrary finite
   subgroups $G \le \mathrm{GL}_n(K)$ (`Matrix.GeneralLinearGroup.chevalley_shephard_todd`,
   `Matrix.GeneralLinearGroup.exists_basicInvariants_of_isPseudoReflectionGroup`,
   `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_of_exists_basicInvariants`), together with
   its row-substitution formulation (`Matrix.GeneralLinearGroup.chevalley_shephard_todd_row`).

## Main declarations

* `MvPolynomial.eval_generalLinearGroup_smul`: evaluation identity
  $\mathrm{eval}_x(\sigma \cdot P) = \mathrm{eval}_{\sigma^{\mathsf{T}} x}(P)$ for the linear
  column-substitution action of $\mathrm{GL}_n(R)$.
* `MvPolynomial.generalLinearRowAlgHom`, `MvPolynomial.generalLinearRowAlgHom_def`,
  `MvPolynomial.generalLinearRowAlgHom_X`, `MvPolynomial.eval_generalLinearRowAlgHom`: linear
  row-substitution endomorphism $h(\mathbf{x}) \mapsto h(A \cdot \mathbf{x})$.
* `Matrix.GeneralLinearGroup.contragredientGLHom`,
  `Matrix.GeneralLinearGroup.coe_contragredientGLHom`,
  `Matrix.GeneralLinearGroup.coe_inv_contragredientGLHom`,
  `Matrix.GeneralLinearGroup.contragredientGLHom_involutive`: the contragredient group
  automorphism $\sigma \mapsto (\sigma^{-1})^{\mathsf{T}}$ on $\mathrm{GL}_n(R)$.
* `MvPolynomial.generalLinearRowAlgHom_eq_iff_smul_eq`: equivalence between row-substitution
  invariance under $G$ and column-substitution invariance under $G$ mapped via the contragredient
  automorphism.
* `Matrix.GeneralLinearGroup.isPseudoReflection_contragredientGLHom_iff`,
  `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_map_contragredientGLHom_iff`: invariance of
  pseudo-reflections and pseudo-reflection groups under the contragredient automorphism.
* `Matrix.GeneralLinearGroup.exists_basicInvariants_of_isPseudoReflectionGroup`,
  `Matrix.GeneralLinearGroup.isPseudoReflectionGroup_of_exists_basicInvariants`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd`,
  `Matrix.GeneralLinearGroup.chevalley_shephard_todd_row`: full characteristic-zero
  Chevalley–Shephard–Todd theorem for finite subgroups $G \le \mathrm{GL}_n(K)$.
-/

public section

/-! ### 1. Contragredient Automorphism and Row-vs-Column Linear Substitution -/

namespace Matrix.GeneralLinearGroup

section Contragredient

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The contragredient group homomorphism $\sigma \mapsto (\sigma^{-1})^{\mathsf{T}}$ on
$\mathrm{GL}_n(R)$ over a commutative ring $R$. -/
def contragredientGLHom :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun σ :=
    Units.mk ((σ⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ
      ((σ : Matrix (Fin n) (Fin n) R)ᵀ)
      (by
        rw [← Matrix.transpose_mul]
        change ((σ * σ⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ = 1
        rw [mul_inv_cancel, Units.val_one, Matrix.transpose_one])
      (by
        rw [← Matrix.transpose_mul]
        change ((σ⁻¹ * σ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ = 1
        rw [inv_mul_cancel, Units.val_one, Matrix.transpose_one])
  map_one' := by
    apply Units.ext
    change ((1 : Matrix (Fin n) (Fin n) R)ᵀ) = (1 : Matrix (Fin n) (Fin n) R)
    rw [Matrix.transpose_one]
  map_mul' σ τ := by
    apply Units.ext
    change (((σ * τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ =
      ((σ⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ *
        ((τ⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ
    have hinv : (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹ := _root_.mul_inv_rev σ τ
    rw [hinv, Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul]

/-- Explicit matrix formula for `contragredientGLHom`. -/
@[simp, grind =]
theorem coe_contragredientGLHom (σ : Matrix.GeneralLinearGroup (Fin n) R) :
    (contragredientGLHom σ : Matrix (Fin n) (Fin n) R) =
      ((σ⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ := by rfl

/-- Explicit matrix formula for the inverse of `contragredientGLHom`. -/
theorem coe_inv_contragredientGLHom (σ : Matrix.GeneralLinearGroup (Fin n) R) :
    (((contragredientGLHom σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) =
      (σ : Matrix (Fin n) (Fin n) R)ᵀ := by rfl

/-- The contragredient homomorphism on $\mathrm{GL}_n(R)$ is an involution. -/
theorem contragredientGLHom_involutive :
    Function.Involutive (contragredientGLHom (n := n) (R := R)) := by
  intro σ
  apply Units.ext
  rw [coe_contragredientGLHom, coe_inv_contragredientGLHom, Matrix.transpose_transpose]

/-- `contragredientGLHom` is bijective on $\mathrm{GL}_n(R)$. -/
theorem contragredientGLHom_bijective :
    Function.Bijective (contragredientGLHom (n := n) (R := R)) :=
  contragredientGLHom_involutive.bijective

/-- `contragredientGLHom` is injective on $\mathrm{GL}_n(R)$. -/
theorem contragredientGLHom_injective :
    Function.Injective (contragredientGLHom (n := n) (R := R)) :=
  contragredientGLHom_involutive.injective

/-- `contragredientGLHom` is surjective on $\mathrm{GL}_n(R)$. -/
theorem contragredientGLHom_surjective :
    Function.Surjective (contragredientGLHom (n := n) (R := R)) :=
  contragredientGLHom_involutive.surjective

end Contragredient

end Matrix.GeneralLinearGroup

namespace MvPolynomial

section RowAndColumnAction

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Evaluating the column-substitution action $\sigma \cdot P$ at a point $x \in R^n$ equals
evaluating $P$ at $\sigma^{\mathsf{T}} x$. -/
theorem eval_generalLinearGroup_smul (σ : Matrix.GeneralLinearGroup (Fin n) R)
    (P : MvPolynomial (Fin n) R) (x : Fin n → R) :
    eval x (σ • P) = eval ((σ : Matrix (Fin n) (Fin n) R).transpose.mulVec x) P := by
  rw [generalLinearGroup_smul_def, generalLinearAlgHom_def]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X, map_sum]
    congr 1
    simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, eval_X,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- The $R$-algebra endomorphism of `MvPolynomial (Fin n) R` induced by linear row substitution
$h(\mathbf{x}) \mapsto h(A \cdot \mathbf{x})$, sending $X_i \mapsto \sum_j A_{i, j} X_j$. -/
noncomputable def generalLinearRowAlgHom (A : Matrix.GeneralLinearGroup (Fin n) R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i : Fin n ↦ ∑ j : Fin n, (A : Matrix (Fin n) (Fin n) R) i j • X j

/-- Definitional unfolding of `MvPolynomial.generalLinearRowAlgHom`. -/
theorem generalLinearRowAlgHom_def (A : Matrix.GeneralLinearGroup (Fin n) R) :
    generalLinearRowAlgHom A =
      aeval fun i : Fin n ↦ ∑ j : Fin n, (A : Matrix (Fin n) (Fin n) R) i j • X j := by rfl

/-- Evaluation of `MvPolynomial.generalLinearRowAlgHom` on a coordinate variable `X i`. -/
@[simp, grind =]
theorem generalLinearRowAlgHom_X (A : Matrix.GeneralLinearGroup (Fin n) R) (i : Fin n) :
    generalLinearRowAlgHom A (X i) =
      ∑ j : Fin n, (A : Matrix (Fin n) (Fin n) R) i j • X j := by
  simp [generalLinearRowAlgHom]

/-- Evaluating `generalLinearRowAlgHom A P` at $x \in R^n$ equals evaluating $P$ at $A x$. -/
theorem eval_generalLinearRowAlgHom (A : Matrix.GeneralLinearGroup (Fin n) R)
    (P : MvPolynomial (Fin n) R) (x : Fin n → R) :
    eval x (generalLinearRowAlgHom A P) = eval ((A : Matrix (Fin n) (Fin n) R).mulVec x) P := by
  rw [generalLinearRowAlgHom_def]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X, map_sum]
    congr 1
    simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, eval_X,
      Matrix.mulVec, dotProduct]

/-- Row substitution by $A \in \mathrm{GL}_n(R)$ coincides with column substitution by
$(A^{-1})^{\mathsf{T}} = \mathrm{contragredientGLHom}(A^{-1})$. -/
theorem generalLinearRowAlgHom_eq_smul_contragredient_inv
    (A : Matrix.GeneralLinearGroup (Fin n) R) (P : MvPolynomial (Fin n) R) :
    generalLinearRowAlgHom A P = Matrix.GeneralLinearGroup.contragredientGLHom A⁻¹ • P := by
  change generalLinearRowAlgHom A P =
    generalLinearAlgHom (Matrix.GeneralLinearGroup.contragredientGLHom A⁻¹) P
  refine AlgHom.congr_fun ?_ P
  apply algHom_ext
  intro i
  rw [generalLinearRowAlgHom_X, generalLinearAlgHom_X,
    Matrix.GeneralLinearGroup.coe_contragredientGLHom, inv_inv]
  simp [Matrix.transpose_apply]

/-- A polynomial $P \in R[X_0, \dots, X_{n-1}]$ is fixed under row substitution by all $A \in G$
if and only if $P$ belongs to the column-substitution invariant subalgebra
`FixedPoints.subalgebra R (MvPolynomial (Fin n) R) (G.map contragredientGLHom)`. -/
theorem generalLinearRowAlgHom_eq_iff_smul_eq
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)) (P : MvPolynomial (Fin n) R) :
    (∀ A ∈ G, generalLinearRowAlgHom A P = P) ↔
      P ∈ FixedPoints.subalgebra R (MvPolynomial (Fin n) R)
        (G.map Matrix.GeneralLinearGroup.contragredientGLHom) := by
  rw [FixedPoints.mem_subalgebra]
  refine ⟨fun h ⟨B, hB⟩ ↦ ?_, fun h A hA ↦ ?_⟩
  · rcases hB with ⟨A, hA, rfl⟩
    change Matrix.GeneralLinearGroup.contragredientGLHom A • P = P
    have hinv : A⁻¹ ∈ G := G.inv_mem hA
    have hrow := h A⁻¹ hinv
    rwa [generalLinearRowAlgHom_eq_smul_contragredient_inv, inv_inv] at hrow
  · rw [generalLinearRowAlgHom_eq_smul_contragredient_inv]
    exact h ⟨Matrix.GeneralLinearGroup.contragredientGLHom A⁻¹,
      ⟨A⁻¹, G.inv_mem hA, rfl⟩⟩

end RowAndColumnAction

end MvPolynomial

/-! ### 2. Contragredient Invariance of Pseudo-Reflections and Matrix Rank -/

namespace Matrix.GeneralLinearGroup

section PseudoReflectionContragredient

variable {n : ℕ} {K : Type*} [Field K]

/-- For any $A \in \mathrm{GL}_n(K)$, $\mathrm{rk}((A^{-1})^{\mathsf{T}} - I_n) =
\mathrm{rk}(A - I_n)$. -/
theorem rank_contragredientGLHom_sub_one (A : Matrix.GeneralLinearGroup (Fin n) K) :
    ((contragredientGLHom A : Matrix (Fin n) (Fin n) K) - 1).rank =
      ((A : Matrix (Fin n) (Fin n) K) - 1).rank := by
  have htr :
      (contragredientGLHom A : Matrix (Fin n) (Fin n) K) - 1 =
        (((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1)ᵀ := by
    rw [coe_contragredientGLHom, Matrix.transpose_sub, Matrix.transpose_one]
  rw [htr, Matrix.rank_transpose]
  have hfact :
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1 =
        (-((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) *
          ((A : Matrix (Fin n) (Fin n) K) - 1) := by
    rw [neg_mul, mul_sub, mul_one]
    have hmul :
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (A : Matrix (Fin n) (Fin n) K) = 1 := by
      change ((A⁻¹ * A : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
      rw [inv_mul_cancel, Units.val_one]
    rw [hmul, neg_sub]
  have hunit :
      IsUnit (-((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) :=
    IsUnit.neg (Units.isUnit A⁻¹)
  rw [hfact, Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- An element $A \in \mathrm{GL}_n(K)$ is a pseudo-reflection if and only if its contragredient
image $(A^{-1})^{\mathsf{T}}$ is a pseudo-reflection. -/
theorem isPseudoReflection_contragredientGLHom_iff (A : Matrix.GeneralLinearGroup (Fin n) K) :
    IsPseudoReflection (contragredientGLHom A) ↔ IsPseudoReflection A := by
  rw [isPseudoReflection_iff, isPseudoReflection_iff, rank_contragredientGLHom_sub_one]

/-- A subgroup $G \le \mathrm{GL}_n(K)$ is a pseudo-reflection group if and only if its
contragredient image `G.map contragredientGLHom` is a pseudo-reflection group. -/
theorem isPseudoReflectionGroup_map_contragredientGLHom_iff
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    IsPseudoReflectionGroup (G.map contragredientGLHom) ↔ IsPseudoReflectionGroup G := by
  have hset :
      {B : Matrix.GeneralLinearGroup (Fin n) K |
          B ∈ G.map contragredientGLHom ∧ IsPseudoReflection B} =
        contragredientGLHom '' {A : Matrix.GeneralLinearGroup (Fin n) K |
          A ∈ G ∧ IsPseudoReflection A} := by
    ext B
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hpr⟩
      exact ⟨A, ⟨hA, (isPseudoReflection_contragredientGLHom_iff A).mp hpr⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hpr⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, (isPseudoReflection_contragredientGLHom_iff A).mpr hpr⟩
  rw [isPseudoReflectionGroup_iff, isPseudoReflectionGroup_iff, hset,
    ← MonoidHom.map_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact Subgroup.map_injective contragredientGLHom_injective h

end PseudoReflectionContragredient

/-! ### 3. Bridge from `TauCeti` Symmetric-Algebra Invariants to `MvPolynomial` -/

section Bridge

variable {n : ℕ} {K : Type*} [Field K]

/-- The faithful contragredient linear representation $\rho : G \to \mathrm{GL}(K^n)$ sending
$g \in G$ to the linear map with matrix $(g^{-1})^{\mathsf{T}}$. Its dual representation
$\rho^*$ acts on the dual basis $(e_j^*)$ by column substitution $e_j^* \mapsto \sum_k g_{k,j}
e_k^*$, matching `MvPolynomial.instMulSemiringActionGeneralLinearGroup`. -/
private noncomputable def contragredientRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Representation K G (Fin n → K) where
  toFun g := Matrix.toLin' (contragredientGLHom g.1 : Matrix (Fin n) (Fin n) K)
  map_one' := by
    change Matrix.toLin' (contragredientGLHom (1 : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1
    rw [map_one, Units.val_one, Matrix.toLin'_one]
    rfl
  map_mul' g₁ g₂ := by
    change Matrix.toLin' (contragredientGLHom (g₁.1 * g₂.1) : Matrix (Fin n) (Fin n) K) =
      Matrix.toLin' (contragredientGLHom g₁.1 : Matrix (Fin n) (Fin n) K) ∘ₗ
        Matrix.toLin' (contragredientGLHom g₂.1 : Matrix (Fin n) (Fin n) K)
    rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.toLin'_mul]

private theorem contragredientRep_injective
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Function.Injective (contragredientRep G) := by
  intro g₁ g₂ h
  have hmat :
      (contragredientGLHom g₁.1 : Matrix (Fin n) (Fin n) K) =
        (contragredientGLHom g₂.1 : Matrix (Fin n) (Fin n) K) :=
    Matrix.toLin'.injective h
  exact Subtype.ext (contragredientGLHom_injective (Units.ext hmat))

private theorem finrank_quotient_fixedSubmodule_contragredientRep
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (g : G) :
    Module.finrank K ((Fin n → K) ⧸ (contragredientRep G g).fixedSubmodule) =
      ((g.1 : Matrix (Fin n) (Fin n) K) - 1).rank := by
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := contragredientRep G g - LinearMap.id
  have hker : (contragredientRep G g).fixedSubmodule = LinearMap.ker f := by
    ext v
    simp [f, LinearMap.mem_fixedSubmodule_iff, sub_eq_zero]
  rw [hker, LinearEquiv.finrank_eq (f.quotKerEquivRange)]
  have hf_eq :
      f = Matrix.mulVecLin ((contragredientGLHom g.1 : Matrix (Fin n) (Fin n) K) - 1) := by
    ext v i
    simp [f, contragredientRep, Matrix.toLin'_apply]
  rw [hf_eq]
  exact rank_contragredientGLHom_sub_one g.1

private theorem pseudoreflectionSubgroup_contragredientRep_eq_top_iff
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (contragredientRep G).pseudoreflectionSubgroup = ⊤ ↔ IsPseudoReflectionGroup G := by
  rw [Representation.pseudoreflectionSubgroup_def, isPseudoReflectionGroup_iff]
  have hset :
      {g : G | Module.finrank K ((Fin n → K) ⧸ (contragredientRep G g).fixedSubmodule) = 1} =
        {g : G | IsPseudoReflection g.1} := by
    ext g
    simp [finrank_quotient_fixedSubmodule_contragredientRep, isPseudoReflection_iff]
  rw [hset]
  have himg :
      G.subtype '' {g : G | IsPseudoReflection g.1} =
        {A : Matrix.GeneralLinearGroup (Fin n) K | A ∈ G ∧ IsPseudoReflection A} := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, hg⟩
    · rintro ⟨hA, hpr⟩
      exact ⟨⟨A, hA⟩, hpr, rfl⟩
  have hmap :
      (Subgroup.closure {g : G | IsPseudoReflection g.1}).map G.subtype =
        Subgroup.closure
          {A : Matrix.GeneralLinearGroup (Fin n) K | A ∈ G ∧ IsPseudoReflection A} := by
    rw [MonoidHom.map_closure, himg]
  have htop : (⊤ : Subgroup G).map G.subtype = G := by
    ext A
    simp
  constructor
  · intro h
    rw [← hmap, h, htop]
  · intro h
    exact Subgroup.map_injective G.subtype_injective (by rw [hmap, h, htop])

private theorem contragredientRep_dual_dualBasis
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (g : G) (j : Fin n) :
    (contragredientRep G).dual g ((Pi.basisFun K (Fin n)).dualBasis j) =
      ∑ k : Fin n, (g.1 : Matrix (Fin n) (Fin n) K) k j •
        (Pi.basisFun K (Fin n)).dualBasis k := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hcoord : ∀ (i : Fin n) (w : Fin n → K),
      (Pi.basisFun K (Fin n)).dualBasis i w = w i := by
    intro i w
    rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
  simp_rw [hcoord]
  change (Matrix.toLin' (contragredientGLHom (g⁻¹).1 : Matrix (Fin n) (Fin n) K) v) j =
    ∑ k : Fin n, (g.1 : Matrix (Fin n) (Fin n) K) k j * v k
  have hmat :
      (contragredientGLHom (g⁻¹).1 : Matrix (Fin n) (Fin n) K) =
        (g.1 : Matrix (Fin n) (Fin n) K)ᵀ := by
    change (contragredientGLHom g.1⁻¹ : Matrix (Fin n) (Fin n) K) = _
    rw [coe_contragredientGLHom, inv_inv]
  rw [hmat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply]

private theorem equivMvPolynomial_symmetricAlgebra_contragredientRep_dual
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (g : G)
    (p : SymmetricAlgebra K (Module.Dual K (Fin n → K))) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin n)).dualBasis
        ((contragredientRep G).dual.symmetricAlgebra g p) =
      g.1 • SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin n)).dualBasis p := by
  rw [Representation.symmetricAlgebra_apply, MvPolynomial.generalLinearGroup_smul_def]
  let b := (Pi.basisFun K (Fin n)).dualBasis
  let e := SymmetricAlgebra.equivMvPolynomial b
  change (e.toAlgHom.comp (SymmetricAlgebra.map K ((contragredientRep G).dual g))) p =
    ((MvPolynomial.generalLinearAlgHom g.1).comp e.toAlgHom) p
  refine AlgHom.congr_fun ?_ p
  apply SymmetricAlgebra.algHom_ext
  apply b.ext
  intro j
  change e (SymmetricAlgebra.map K ((contragredientRep G).dual g)
      (SymmetricAlgebra.ι K _ (b j))) =
    MvPolynomial.generalLinearAlgHom g.1 (e (SymmetricAlgebra.ι K _ (b j)))
  rw [← Representation.symmetricAlgebra_apply, Representation.symmetricAlgebra_ι,
    contragredientRep_dual_dualBasis]
  simp only [e, b, map_sum, map_smul, SymmetricAlgebra.equivMvPolynomial_ι,
    Module.Basis.constr_basis, MvPolynomial.generalLinearAlgHom_X]

/-- Canonical $K$-algebra equivalence identifying the symmetric-algebra invariants of the dual
contragredient representation with `FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G`. -/
private noncomputable def symmetricAlgebraInvariantsEquivFixedPoints
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (contragredientRep G).dual.symmetricAlgebraInvariants ≃ₐ[K]
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin n)).dualBasis
  { toFun := fun p ↦ ⟨e p.1, by
      rw [FixedPoints.mem_subalgebra]
      intro g
      change g.1 • e p.1 = e p.1
      rw [← equivMvPolynomial_symmetricAlgebra_contragredientRep_dual G g p.1]
      exact congrArg e ((Representation.mem_symmetricAlgebraInvariants _ p.1).mp p.2 g)⟩
    invFun := fun q ↦ ⟨e.symm q.1, by
      rw [Representation.mem_symmetricAlgebraInvariants]
      intro g
      apply e.injective
      rw [equivMvPolynomial_symmetricAlgebra_contragredientRep_dual G g (e.symm q.1),
        AlgEquiv.apply_symm_apply]
      exact FixedPoints.mem_subalgebra.mp q.2 g⟩
    left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.1)
    right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.1)
    map_mul' := fun p₁ p₂ ↦ Subtype.ext (map_mul e p₁.1 p₂.1)
    map_add' := fun p₁ p₂ ↦ Subtype.ext (map_add e p₁.1 p₂.1)
    commutes' := fun c ↦ Subtype.ext (e.commutes c) }

end Bridge

/-! ### 4. Full Chevalley–Shephard–Todd Theorem in Characteristic Zero -/

section ChevalleyShephardToddGeneral

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- **Chevalley–Shephard–Todd theorem (forward direction)**: if $G \le \mathrm{GL}_n(K)$ is a
finite pseudo-reflection group over a field $K$ of characteristic zero, then there exist $n$
algebraically independent homogeneous polynomials $g_0, \dots, g_{n-1} \in K[X_0, \dots, X_{n-1}]$
of strictly positive total degree generating the invariant subalgebra
$K[X_0, \dots, X_{n-1}]^G$. -/
theorem exists_basicInvariants_of_isPseudoReflectionGroup
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (hG : IsPseudoReflectionGroup G) :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, 0 < (g i).totalDegree ∧ (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g) := by
  have htop : (contragredientRep G).pseudoreflectionSubgroup = ⊤ :=
    (pseudoreflectionSubgroup_contragredientRep_eq_top_iff G).mpr hG
  have hfin : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  open Representation in
  have hiff :=
    pseudoreflectionSubgroup_eq_top_iff_exists_bijective_aeval_symmetricAlgebraInvariants_dual
      (contragredientRep G) (contragredientRep_injective G)
  obtain ⟨f, hf_hom, hf_bij⟩ := hiff.mp htop
  let eInv := symmetricAlgebraInvariantsEquivFixedPoints G
  let castFin : Fin n ≃ Fin (Module.finrank K (Fin n → K)) := finCongr hfin.symm
  let gSub : Fin n → FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
    fun i ↦ eInv (f (castFin i))
  let g : Fin n → MvPolynomial (Fin n) K := fun i ↦ (gSub i).1
  have haeval_sub_eq :
      MvPolynomial.aeval gSub =
        eInv.toAlgHom.comp ((MvPolynomial.aeval f).comp (MvPolynomial.rename castFin)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [gSub]
  have hgSub_bij : Function.Bijective (MvPolynomial.aeval (R := K) gSub) := by
    rw [haeval_sub_eq]
    exact eInv.bijective.comp (hf_bij.comp (MvPolynomial.renameEquiv K castFin).bijective)
  have haeval_eq :
      MvPolynomial.aeval (R := K) g =
        (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G).val.comp
          (MvPolynomial.aeval (R := K) gSub) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [g]
  have hg_ind : AlgebraicIndependent K g := by
    rw [algebraicIndependent_iff_injective_aeval, haeval_eq]
    exact Subtype.val_injective.comp hgSub_bij.1
  refine ⟨g, hg_ind, fun i ↦ ?_, ?_⟩
  · obtain ⟨d, hd_pos, hfd⟩ := hf_hom (castFin i)
    have hgi_hom_d : (g i).IsHomogeneous d :=
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Module.Dual K (Fin n → K))
        (Pi.basisFun K (Fin n)).dualBasis d (f (castFin i)).1).mpr hfd
    have hgi_ne : g i ≠ 0 := by
      intro h0
      have hinj := algebraicIndependent_iff_injective_aeval.mp hg_ind
      have hX0 :
          MvPolynomial.aeval (R := K) g (MvPolynomial.X i) = MvPolynomial.aeval (R := K) g 0 := by
        simp [h0]
      exact MvPolynomial.X_ne_zero (R := K) i (hinj hX0)
    have hdeg : (g i).totalDegree = d := hgi_hom_d.totalDegree hgi_ne
    exact ⟨hdeg ▸ hd_pos, hdeg ▸ hgi_hom_d⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨p, hp⟩ := hgSub_bij.2 ⟨q, hq⟩
      have hqp : MvPolynomial.aeval g p = q := by
        rw [haeval_eq]
        exact congrArg Subtype.val hp
      rw [← MvPolynomial.aeval_range (R := K) g]
      exact ⟨p, hqp⟩
    · intro hq
      have hle : Algebra.adjoin K (Set.range g) ≤
          FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
        Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (gSub i).2)
      exact hle hq

/-- **Chevalley–Shephard–Todd theorem (converse direction)**: if the invariant subalgebra
$K[X_0, \dots, X_{n-1}]^G$ of a finite subgroup $G \le \mathrm{GL}_n(K)$ over a field $K$ of
characteristic zero is generated by $n$ algebraically independent homogeneous polynomials, then
$G$ is a pseudo-reflection group. -/
theorem isPseudoReflectionGroup_of_exists_basicInvariants
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (h : ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g)) :
    IsPseudoReflectionGroup G := by
  obtain ⟨g, hg_ind, hg_hom, hG_eq⟩ := h
  let eInv := symmetricAlgebraInvariantsEquivFixedPoints G
  have hg_mem : ∀ i : Fin n, g i ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G := by
    intro i
    rw [hG_eq]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  let gSub : Fin n → FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G :=
    fun i ↦ ⟨g i, hg_mem i⟩
  let f : Fin n → (contragredientRep G).dual.symmetricAlgebraInvariants :=
    fun i ↦ eInv.symm (gSub i)
  have hf_hom : ∀ i : Fin n,
      (f i : SymmetricAlgebra K (Module.Dual K (Fin n → K))) ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule K
          (Module.Dual K (Fin n → K)) (g i).totalDegree := by
    intro i
    rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Module.Dual K (Fin n → K))
      (Pi.basisFun K (Fin n)).dualBasis (g i).totalDegree]
    have hcoe :
        SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin n)).dualBasis (f i).1 = g i :=
      congrArg Subtype.val (eInv.apply_symm_apply (gSub i))
    rw [hcoe]
    exact hg_hom i
  have haeval_f :
      MvPolynomial.aeval (R := K) f =
        eInv.symm.toAlgHom.comp (MvPolynomial.aeval (R := K) gSub) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f]
  have haeval_g :
      MvPolynomial.aeval (R := K) g =
        (FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G).val.comp
          (MvPolynomial.aeval (R := K) gSub) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [gSub]
  have hgSub_inj : Function.Injective (MvPolynomial.aeval (R := K) gSub) := by
    intro p₁ p₂ hp
    apply algebraicIndependent_iff_injective_aeval.mp hg_ind
    rw [haeval_g]
    exact congrArg Subtype.val hp
  have hgSub_surj : Function.Surjective (MvPolynomial.aeval (R := K) gSub) := by
    rintro ⟨q, hq⟩
    rw [hG_eq, ← MvPolynomial.aeval_range (R := K) g] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, Subtype.ext ?_⟩
    change ((MvPolynomial.aeval (R := K) gSub) p).1 = q
    rw [← hp]
    exact (AlgHom.congr_fun haeval_g p).symm
  have hf_bij : Function.Bijective (MvPolynomial.aeval (R := K) f) := by
    rw [haeval_f]
    exact eInv.symm.bijective.comp ⟨hgSub_inj, hgSub_surj⟩
  open Representation in
  have htop : (contragredientRep G).pseudoreflectionSubgroup = ⊤ :=
    pseudoreflectionSubgroup_eq_top_of_bijective_aeval_symmetricAlgebraInvariants_dual
      (contragredientRep G) (contragredientRep_injective G) hf_hom hf_bij
  exact (pseudoreflectionSubgroup_contragredientRep_eq_top_iff G).mp htop

/-- **Chevalley–Shephard–Todd theorem in characteristic zero**: for any finite subgroup
$G \le \mathrm{GL}_n(K)$ over a field $K$ of characteristic zero, the invariant subalgebra
$K[X_0, \dots, X_{n-1}]^G$ is generated by $n$ algebraically independent homogeneous polynomials
if and only if $G$ is a pseudo-reflection group. -/
theorem chevalley_shephard_todd
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G =
        Algebra.adjoin K (Set.range g)) ↔
      IsPseudoReflectionGroup G := by
  refine ⟨isPseudoReflectionGroup_of_exists_basicInvariants G, fun hG ↦ ?_⟩
  obtain ⟨g, hg_ind, hg_hom, hG_eq⟩ := exists_basicInvariants_of_isPseudoReflectionGroup G hG
  exact ⟨g, hg_ind, fun i ↦ (hg_hom i).2, hG_eq⟩

/-- **Row-substitution Chevalley–Shephard–Todd theorem in characteristic zero**: for any finite
subgroup $G \le \mathrm{GL}_n(K)$ over a field $K$ of characteristic zero, the subalgebra of
polynomials invariant under linear row substitution $h(\mathbf{x}) = h(A \cdot \mathbf{x})$ for
all $A \in G$ is generated by $n$ algebraically independent homogeneous polynomials if and only if
$G$ is a pseudo-reflection group. -/
theorem chevalley_shephard_todd_row
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      ∀ h : MvPolynomial (Fin n) K,
        (∀ A ∈ G, MvPolynomial.generalLinearRowAlgHom A h = h) ↔
          h ∈ Algebra.adjoin K (Set.range g)) ↔
      IsPseudoReflectionGroup G := by
  have : Finite (G.map contragredientGLHom) :=
    Finite.of_surjective
      (fun g : G ↦ (⟨contragredientGLHom g.1, ⟨g.1, g.2, rfl⟩⟩ : G.map contragredientGLHom))
      (by rintro ⟨_, ⟨a, ha, rfl⟩⟩; exact ⟨⟨a, ha⟩, rfl⟩)
  rw [← isPseudoReflectionGroup_map_contragredientGLHom_iff G,
    ← chevalley_shephard_todd (G.map contragredientGLHom)]
  refine ⟨fun ⟨g, hg_ind, hg_hom, hmem⟩ ↦ ⟨g, hg_ind, hg_hom, ?_⟩,
    fun ⟨g, hg_ind, hg_hom, heq⟩ ↦ ⟨g, hg_ind, hg_hom, ?_⟩⟩
  · ext h
    rw [← MvPolynomial.generalLinearRowAlgHom_eq_iff_smul_eq G h]
    exact hmem h
  · intro h
    rw [MvPolynomial.generalLinearRowAlgHom_eq_iff_smul_eq G h, heq]

end ChevalleyShephardToddGeneral

end Matrix.GeneralLinearGroup
