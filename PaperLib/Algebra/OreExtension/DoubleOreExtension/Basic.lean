/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Double Ore Extensions and Matrix Skew Derivations

Formalizes Zhang–Zhang right and two-sided double Ore extensions (`IsRightDoubleExtension`,
`IsDoubleExtension`, `IsTrimmedRightDoubleExtension`, `IsTrimmedDoubleExtension`) together with
the unique extraction of the `2 × 2` matrix twisting homomorphism
`σ : R →ₐ[k] Matrix (Fin 2) (Fin 2) R` and column-vector `σ`-derivation `δ : R →ₗ[k] (Fin 2 → R)`,
proved under standard Lean axioms.

## Main definitions

* `PaperLib.DoubleOreExtension.leftMonomial`, `PaperLib.DoubleOreExtension.rightMonomial`,
  `PaperLib.DoubleOreExtension.leftCoeffMap`, `PaperLib.DoubleOreExtension.rightCoeffMap`,
  `PaperLib.DoubleOreExtension.rightGenSpan`, `PaperLib.DoubleOreExtension.leftGenSpan`.
* `PaperLib.DoubleOreExtension.IsRightDoubleExtension`,
  `PaperLib.DoubleOreExtension.IsDoubleExtension`,
  `PaperLib.DoubleOreExtension.IsTrimmedRightDoubleExtension`,
  `PaperLib.DoubleOreExtension.IsTrimmedDoubleExtension`.
* `PaperLib.DoubleOreExtension.IsRightDoubleExtension.leftCoeffEquiv`,
  `PaperLib.DoubleOreExtension.IsRightDoubleExtension.leftBasis`,
  `PaperLib.DoubleOreExtension.IsDoubleExtension.rightCoeffEquiv`.
* `PaperLib.DoubleOreExtension.sigmaAlgHom`, `PaperLib.DoubleOreExtension.deltaLinearMap`.

## Main results

* `PaperLib.DoubleOreExtension.bijective_leftCoeffMap_iff_exists_basis`,
  `PaperLib.DoubleOreExtension.y₁_mul_coe`, `PaperLib.DoubleOreExtension.y₂_mul_coe`,
  `PaperLib.DoubleOreExtension.eq_sigmaAlgHom_and_deltaLinearMap_iff`,
  `PaperLib.DoubleOreExtension.deltaLinearMap_one`,
  `PaperLib.DoubleOreExtension.deltaLinearMap_mul`.

## References

* J. J. Zhang and J. Zhang, *Double Ore extensions*, J. Pure Appl. Algebra **212** (2008),
  2668–2690, doi:10.1016/j.jpaa.2008.05.008.
* J. J. Zhang and J. Zhang, *Double extension regular algebras of type (14641)*, J. Algebra **322**
  (2009), 373–409, doi:10.1016/j.jalgebra.2009.03.041.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, GSM 30, American
  Mathematical Society, 2001, doi:10.1090/gsm/030.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace PaperLib.DoubleOreExtension

/-! ### 1. Monomials, coefficient maps, generator spans, and double extensions -/

section Definitions

variable {k B : Type*} [Field k] [Ring B] [Algebra k B]

/-- Left-ordered monomial `y₁ ^ ij.1 * y₂ ^ ij.2` in an associative ring `B`. -/
def leftMonomial (y₁ y₂ : B) (ij : ℕ × ℕ) : B := y₁ ^ ij.1 * y₂ ^ ij.2

@[simp] theorem leftMonomial_apply (y₁ y₂ : B) (i j : ℕ) :
    leftMonomial y₁ y₂ (i, j) = y₁ ^ i * y₂ ^ j := by rfl

theorem leftMonomial_zero (y₁ y₂ : B) : leftMonomial y₁ y₂ (0, 0) = 1 := by
  simp [leftMonomial]

/-- Right-ordered monomial `y₂ ^ ij.1 * y₁ ^ ij.2` in an associative ring `B`. -/
def rightMonomial (y₁ y₂ : B) (ij : ℕ × ℕ) : B := y₂ ^ ij.1 * y₁ ^ ij.2

@[simp] theorem rightMonomial_apply (y₁ y₂ : B) (i j : ℕ) :
    rightMonomial y₁ y₂ (i, j) = y₂ ^ i * y₁ ^ j := by rfl

theorem rightMonomial_zero (y₁ y₂ : B) : rightMonomial y₁ y₂ (0, 0) = 1 := by
  simp [rightMonomial]

/-- Left `R`-coefficient evaluation map `((ℕ × ℕ) →₀ R) →ₗ[k] B` sending `f` to
`∑_{(i,j)} (f (i, j) : B) * (y₁ ^ i * y₂ ^ j)`. -/
def leftCoeffMap (R : Subalgebra k B) (y₁ y₂ : B) : ((ℕ × ℕ) →₀ R) →ₗ[k] B :=
  (Finsupp.linearCombination R (leftMonomial y₁ y₂)).restrictScalars k

@[simp] theorem leftCoeffMap_single (R : Subalgebra k B) (y₁ y₂ : B) (ij : ℕ × ℕ) (r : R) :
    leftCoeffMap R y₁ y₂ (Finsupp.single ij r) = (r : B) * leftMonomial y₁ y₂ ij := by
  simp [leftCoeffMap, Subalgebra.smul_def]

/-- Explicit finite-sum formula for `leftCoeffMap`. -/
theorem leftCoeffMap_apply (R : Subalgebra k B) (y₁ y₂ : B) (f : (ℕ × ℕ) →₀ R) :
    leftCoeffMap R y₁ y₂ f = f.sum fun ij r ↦ (r : B) * leftMonomial y₁ y₂ ij := by
  simp [leftCoeffMap, Finsupp.linearCombination_apply, Subalgebra.smul_def]

/-- Bijectivity of `leftCoeffMap R y₁ y₂` is equivalent to the existence of a free left `R`-module
basis of `B` given by `{y₁ ^ i * y₂ ^ j}`. -/
theorem bijective_leftCoeffMap_iff_exists_basis (R : Subalgebra k B) (y₁ y₂ : B) :
    Function.Bijective (leftCoeffMap R y₁ y₂) ↔
      ∃ b : Module.Basis (ℕ × ℕ) R B, ∀ ij, b ij = leftMonomial y₁ y₂ ij := by
  constructor
  · intro hbij
    let e : ((ℕ × ℕ) →₀ R) ≃ₗ[R] B :=
      LinearEquiv.ofBijective (Finsupp.linearCombination R (leftMonomial y₁ y₂)) hbij
    refine ⟨Module.Basis.ofRepr e.symm, fun ij ↦ ?_⟩
    rw [Module.Basis.apply_eq_iff, LinearEquiv.symm_apply_eq]
    change _ = Finsupp.linearCombination R (leftMonomial y₁ y₂) (Finsupp.single ij 1)
    simp
  · rintro ⟨b, hb⟩
    have hcomb : Finsupp.linearCombination R (leftMonomial y₁ y₂) = b.repr.symm.toLinearMap := by
      ext ij; simp [hb]
    change Function.Bijective (Finsupp.linearCombination R (leftMonomial y₁ y₂))
    rw [hcomb]; exact b.repr.symm.bijective

/-- Right `R`-coefficient evaluation map `((ℕ × ℕ) →₀ R) →ₗ[k] B` sending `f` to
`∑_{(i,j)} (y₂ ^ i * y₁ ^ j) * (f (i, j) : B)`. -/
def rightCoeffMap (R : Subalgebra k B) (y₁ y₂ : B) : ((ℕ × ℕ) →₀ R) →ₗ[k] B :=
  Finsupp.lsum k fun ij ↦ (LinearMap.mulLeft k (rightMonomial y₁ y₂ ij)).comp R.val.toLinearMap

@[simp] theorem rightCoeffMap_single (R : Subalgebra k B) (y₁ y₂ : B) (ij : ℕ × ℕ) (r : R) :
    rightCoeffMap R y₁ y₂ (Finsupp.single ij r) = rightMonomial y₁ y₂ ij * (r : B) := by
  simp [rightCoeffMap]

/-- Explicit finite-sum formula for `rightCoeffMap`. -/
theorem rightCoeffMap_apply (R : Subalgebra k B) (y₁ y₂ : B) (f : (ℕ × ℕ) →₀ R) :
    rightCoeffMap R y₁ y₂ f = f.sum fun ij r ↦ rightMonomial y₁ y₂ ij * (r : B) := by
  simp [rightCoeffMap, Finsupp.lsum_apply, Function.comp_def]

@[simp] theorem rightCoeffMap_op_smul (R : Subalgebra k B) (y₁ y₂ : B) (r : R)
    (f : (ℕ × ℕ) →₀ R) :
    rightCoeffMap R y₁ y₂ (MulOpposite.op r • f) = rightCoeffMap R y₁ y₂ f * (r : B) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂, add_mul]
  | single ij s => simp [mul_assoc]

/-- The `k`-subspace `y₁ R + y₂ R + R` of `B`. -/
def rightGenSpan (R : Subalgebra k B) (y₁ y₂ : B) : Submodule k B where
  carrier := {b | ∃ r₁ r₂ r₀ : R, b = y₁ * (r₁ : B) + y₂ * (r₂ : B) + (r₀ : B)}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r₁, r₂, r₀, rfl⟩ ⟨s₁, s₂, s₀, rfl⟩
    exact ⟨r₁ + s₁, r₂ + s₂, r₀ + s₀, by push_cast; noncomm_ring⟩
  smul_mem' c := by
    rintro _ ⟨r₁, r₂, r₀, rfl⟩
    exact ⟨c • r₁, c • r₂, c • r₀, by simp only [SetLike.val_smul, mul_smul_comm, smul_add]⟩

theorem mem_rightGenSpan_iff {R : Subalgebra k B} {y₁ y₂ b : B} :
    b ∈ rightGenSpan R y₁ y₂ ↔
      ∃ r₁ r₂ r₀ : R, b = y₁ * (r₁ : B) + y₂ * (r₂ : B) + (r₀ : B) := by rfl

/-- Symmetry of `rightGenSpan` in `(y₁, y₂)`. -/
theorem rightGenSpan_comm (R : Subalgebra k B) (y₁ y₂ : B) :
    rightGenSpan R y₂ y₁ = rightGenSpan R y₁ y₂ := by
  ext b; simp only [mem_rightGenSpan_iff]
  exact ⟨fun ⟨r₂, r₁, r₀, h⟩ ↦ ⟨r₁, r₂, r₀, by rw [h, add_comm (y₂ * _)]⟩,
    fun ⟨r₁, r₂, r₀, h⟩ ↦ ⟨r₂, r₁, r₀, by rw [h, add_comm (y₁ * _)]⟩⟩

/-- The `k`-subspace `R y₁ + R y₂ + R` of `B`. -/
def leftGenSpan (R : Subalgebra k B) (y₁ y₂ : B) : Submodule k B where
  carrier := {b | ∃ s₁ s₂ s₀ : R, b = (s₁ : B) * y₁ + (s₂ : B) * y₂ + (s₀ : B)}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r₁, r₂, r₀, rfl⟩ ⟨s₁, s₂, s₀, rfl⟩
    exact ⟨r₁ + s₁, r₂ + s₂, r₀ + s₀, by push_cast; noncomm_ring⟩
  smul_mem' c := by
    rintro _ ⟨r₁, r₂, r₀, rfl⟩
    exact ⟨c • r₁, c • r₂, c • r₀, by simp only [SetLike.val_smul, smul_mul_assoc, smul_add]⟩

theorem mem_leftGenSpan_iff {R : Subalgebra k B} {y₁ y₂ b : B} :
    b ∈ leftGenSpan R y₁ y₂ ↔
      ∃ s₁ s₂ s₀ : R, b = (s₁ : B) * y₁ + (s₂ : B) * y₂ + (s₀ : B) := by rfl

/-- Symmetry of `leftGenSpan` in `(y₁, y₂)`. -/
theorem leftGenSpan_comm (R : Subalgebra k B) (y₁ y₂ : B) :
    leftGenSpan R y₂ y₁ = leftGenSpan R y₁ y₂ := by
  ext b; simp only [mem_leftGenSpan_iff]
  exact ⟨fun ⟨s₂, s₁, s₀, h⟩ ↦ ⟨s₁, s₂, s₀, by rw [h, add_comm ((s₂ : B) * _)]⟩,
    fun ⟨s₁, s₂, s₀, h⟩ ↦ ⟨s₂, s₁, s₀, by rw [h, add_comm ((s₁ : B) * _)]⟩⟩

/-- Zhang–Zhang right double extension predicate (Zhang–Zhang 2008, Def. 1.3(a);
Carvalho–Lopes–Matczuk 2011, Def. 1.1(a)). -/
def IsRightDoubleExtension (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) (τ₀ τ₁ τ₂ : R) : Prop :=
  Algebra.adjoin k ((R : Set B) ∪ {y₁, y₂}) = ⊤ ∧
    y₂ * y₁ = p₁₂ • (y₁ * y₂) + p₁₁ • y₁ ^ 2 + (τ₁ : B) * y₁ + (τ₂ : B) * y₂ + (τ₀ : B) ∧
    Function.Bijective (leftCoeffMap R y₁ y₂) ∧
    rightGenSpan R y₁ y₂ ≤ leftGenSpan R y₁ y₂

/-- Definitional unfolding of `IsRightDoubleExtension`. -/
theorem isRightDoubleExtension_def (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) (τ₀ τ₁ τ₂ : R) :
    IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ =
      (Algebra.adjoin k ((R : Set B) ∪ {y₁, y₂}) = ⊤ ∧
        y₂ * y₁ = p₁₂ • (y₁ * y₂) + p₁₁ • y₁ ^ 2 + (τ₁ : B) * y₁ + (τ₂ : B) * y₂ + (τ₀ : B) ∧
        Function.Bijective (leftCoeffMap R y₁ y₂) ∧
        rightGenSpan R y₁ y₂ ≤ leftGenSpan R y₁ y₂) := by rfl

/-- Characterization of `IsRightDoubleExtension`. -/
theorem isRightDoubleExtension_iff (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k)
    (τ₀ τ₁ τ₂ : R) :
    IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ ↔
      Algebra.adjoin k ((R : Set B) ∪ {y₁, y₂}) = ⊤ ∧
        y₂ * y₁ = p₁₂ • (y₁ * y₂) + p₁₁ • y₁ ^ 2 + (τ₁ : B) * y₁ + (τ₂ : B) * y₂ + (τ₀ : B) ∧
        Function.Bijective (leftCoeffMap R y₁ y₂) ∧
        rightGenSpan R y₁ y₂ ≤ leftGenSpan R y₁ y₂ := Iff.rfl

/-- Zhang–Zhang two-sided double extension predicate (Zhang–Zhang 2008, Def. 1.3(b);
Carvalho–Lopes–Matczuk 2011, Def. 1.1(b)). -/
def IsDoubleExtension (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) (τ₀ τ₁ τ₂ : R) : Prop :=
  IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ ∧ p₁₂ ≠ 0 ∧
    Function.Bijective (rightCoeffMap R y₁ y₂) ∧ rightGenSpan R y₁ y₂ = leftGenSpan R y₁ y₂

/-- Definitional unfolding of `IsDoubleExtension`. -/
theorem isDoubleExtension_def (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) (τ₀ τ₁ τ₂ : R) :
    IsDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ =
      (IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ ∧ p₁₂ ≠ 0 ∧
        Function.Bijective (rightCoeffMap R y₁ y₂) ∧
        rightGenSpan R y₁ y₂ = leftGenSpan R y₁ y₂) := by rfl

/-- Characterization of `IsDoubleExtension`. -/
theorem isDoubleExtension_iff (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k)
    (τ₀ τ₁ τ₂ : R) :
    IsDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ ↔
      IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂ ∧ p₁₂ ≠ 0 ∧
        Function.Bijective (rightCoeffMap R y₁ y₂) ∧
        rightGenSpan R y₁ y₂ = leftGenSpan R y₁ y₂ := Iff.rfl

namespace IsRightDoubleExtension

variable {R : Subalgebra k B} {y₁ y₂ : B} {p₁₂ p₁₁ : k} {τ₀ τ₁ τ₂ : R}

/-- Left-coefficient `k`-linear equivalence `B ≃ₗ[k] ((ℕ × ℕ) →₀ R)`. -/
def leftCoeffEquiv (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    B ≃ₗ[k] ((ℕ × ℕ) →₀ R) :=
  (LinearEquiv.ofBijective (leftCoeffMap R y₁ y₂) h.2.2.1).symm

/-- Free left `R`-module basis `{y₁ ^ i * y₂ ^ j}` of `B`. -/
def leftBasis (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    Module.Basis (ℕ × ℕ) R B :=
  Module.Basis.ofRepr
    (LinearEquiv.ofBijective (Finsupp.linearCombination R (leftMonomial y₁ y₂)) h.2.2.1).symm

@[simp] theorem leftBasis_apply (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (ij : ℕ × ℕ) : h.leftBasis ij = leftMonomial y₁ y₂ ij := by
  rw [leftBasis, Module.Basis.apply_eq_iff, LinearEquiv.symm_apply_eq]
  change _ = Finsupp.linearCombination R (leftMonomial y₁ y₂) (Finsupp.single ij 1)
  simp

@[simp] theorem leftBasis_repr_coe_mul_leftMonomial
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (r : R) (ij : ℕ × ℕ) :
    h.leftBasis.repr ((r : B) * leftMonomial y₁ y₂ ij) = Finsupp.single ij r := by
  have hsmul : (r : B) * leftMonomial y₁ y₂ ij = r • h.leftBasis ij := by rw [leftBasis_apply]; rfl
  rw [hsmul, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

@[simp] theorem leftBasis_repr_coe (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (r : R) :
    h.leftBasis.repr (r : B) = Finsupp.single (0, 0) r := by
  simpa using h.leftBasis_repr_coe_mul_leftMonomial r (0, 0)

end IsRightDoubleExtension

namespace IsDoubleExtension

variable {R : Subalgebra k B} {y₁ y₂ : B} {p₁₂ p₁₁ : k} {τ₀ τ₁ τ₂ : R}

/-- Right-coefficient `k`-linear equivalence `B ≃ₗ[k] ((ℕ × ℕ) →₀ R)`. -/
def rightCoeffEquiv (h : IsDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    B ≃ₗ[k] ((ℕ × ℕ) →₀ R) :=
  (LinearEquiv.ofBijective (rightCoeffMap R y₁ y₂) h.2.2.1).symm

end IsDoubleExtension

end Definitions

/-! ### 2. Unique `(σ, δ)` extraction, matrix `σ`-derivation law, and trimmed extensions -/

section SigmaDelta

variable {k B : Type*} [Field k] [Ring B] [Algebra k B]
  {R : Subalgebra k B} {y₁ y₂ : B} {p₁₂ p₁₁ : k} {τ₀ τ₁ τ₂ : R}

private def genElem (y₁ y₂ : B) : Fin 2 → B := ![y₁, y₂]

private def genIdx : Fin 2 → ℕ × ℕ := ![(1, 0), (0, 1)]

private theorem repr_leftGenSpan_eq
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (s₁ s₂ s₀ : R) :
    h.leftBasis.repr ((s₁ : B) * y₁ + (s₂ : B) * y₂ + (s₀ : B)) =
      Finsupp.single (1, 0) s₁ + Finsupp.single (0, 1) s₂ + Finsupp.single (0, 0) s₀ := by
  have hy1 : h.leftBasis.repr ((s₁ : B) * y₁) = Finsupp.single (1, 0) s₁ := by
    simpa [leftMonomial] using h.leftBasis_repr_coe_mul_leftMonomial s₁ (1, 0)
  have hy2 : h.leftBasis.repr ((s₂ : B) * y₂) = Finsupp.single (0, 1) s₂ := by
    simpa [leftMonomial] using h.leftBasis_repr_coe_mul_leftMonomial s₂ (0, 1)
  rw [map_add, map_add, hy1, hy2, h.leftBasis_repr_coe]

private theorem exists_leftGen_of_genElem_mul
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (i : Fin 2) (r : R) :
    ∃ s₁ s₂ s₀ : R, genElem y₁ y₂ i * (r : B) = (s₁ : B) * y₁ + (s₂ : B) * y₂ + (s₀ : B) := by
  refine h.2.2.2 ?_
  fin_cases i
  · exact ⟨r, 0, 0, by simp [genElem]⟩
  · exact ⟨0, r, 0, by simp [genElem]⟩

private theorem repr_smul_k (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (c : k) (b : B) (ij : ℕ × ℕ) :
    h.leftBasis.repr (c • b) ij = c • h.leftBasis.repr b ij := by
  have h1 : c • b = (algebraMap k R c) • b := (IsScalarTower.algebraMap_smul R c b).symm
  rw [h1, map_smul, Finsupp.smul_apply, IsScalarTower.algebraMap_smul]

private def sigmaLinearMap (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    R →ₗ[k] Matrix (Fin 2) (Fin 2) R where
  toFun r := Matrix.of fun i j ↦ h.leftBasis.repr (genElem y₁ y₂ i * (r : B)) (genIdx j)
  map_add' r s := by ext i j; simp [mul_add]
  map_smul' c r := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, SetLike.val_smul,
      mul_smul_comm, repr_smul_k]

/-- The column-vector skew derivation `δ : R →ₗ[k] (Fin 2 → R)` extracted uniquely from
`h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂`. -/
def deltaLinearMap (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    R →ₗ[k] (Fin 2 → R) where
  toFun r i := h.leftBasis.repr (genElem y₁ y₂ i * (r : B)) (0, 0)
  map_add' r s := by ext i; simp [mul_add]
  map_smul' c r := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul, mul_smul_comm, repr_smul_k]

private theorem genElem_mul_coe_aux (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (i : Fin 2) (r : R) :
    genElem y₁ y₂ i * (r : B) =
      (sigmaLinearMap h r i 0 : B) * y₁ + (sigmaLinearMap h r i 1 : B) * y₂ +
        (deltaLinearMap h r i : B) := by
  obtain ⟨s₁, s₂, s₀, hs⟩ := exists_leftGen_of_genElem_mul h i r
  have hrepr := congrArg h.leftBasis.repr hs
  rw [repr_leftGenSpan_eq] at hrepr
  have hs₁ : sigmaLinearMap h r i 0 = s₁ := by
    simpa [sigmaLinearMap, genIdx] using congrArg (fun f ↦ f (1, 0)) hrepr
  have hs₂ : sigmaLinearMap h r i 1 = s₂ := by
    simpa [sigmaLinearMap, genIdx] using congrArg (fun f ↦ f (0, 1)) hrepr
  have hs₀ : deltaLinearMap h r i = s₀ := by
    simpa [deltaLinearMap] using congrArg (fun f ↦ f (0, 0)) hrepr
  rw [hs₁, hs₂, hs₀, hs]

private theorem leftGen_unique (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    {a₁ a₂ a₀ b₁ b₂ b₀ : R}
    (heq : (a₁ : B) * y₁ + (a₂ : B) * y₂ + (a₀ : B) =
      (b₁ : B) * y₁ + (b₂ : B) * y₂ + (b₀ : B)) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₀ = b₀ := by
  have hrepr := congrArg h.leftBasis.repr heq
  rw [repr_leftGenSpan_eq, repr_leftGenSpan_eq] at hrepr
  exact ⟨by simpa using congrArg (fun f ↦ f (1, 0)) hrepr,
    by simpa using congrArg (fun f ↦ f (0, 1)) hrepr,
    by simpa using congrArg (fun f ↦ f (0, 0)) hrepr⟩

private theorem sigmaDelta_one_aux (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    sigmaLinearMap h 1 = 1 ∧ deltaLinearMap h 1 = 0 := by
  have h0 := leftGen_unique h (a₁ := sigmaLinearMap h 1 0 0) (a₂ := sigmaLinearMap h 1 0 1)
    (a₀ := deltaLinearMap h 1 0) (b₁ := 1) (b₂ := 0) (b₀ := 0)
    (by simpa [genElem] using (genElem_mul_coe_aux h 0 1).symm)
  have h1 := leftGen_unique h (a₁ := sigmaLinearMap h 1 1 0) (a₂ := sigmaLinearMap h 1 1 1)
    (a₀ := deltaLinearMap h 1 1) (b₁ := 0) (b₂ := 1) (b₀ := 0)
    (by simpa [genElem] using (genElem_mul_coe_aux h 1 1).symm)
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2.1, h1.1, h1.2.1],
    by ext i; fin_cases i <;> simp [h0.2.2, h1.2.2]⟩

private theorem sigmaDelta_mul_aux (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (r s : R) (i : Fin 2) :
    (∀ j : Fin 2, sigmaLinearMap h (r * s) i j = (sigmaLinearMap h r * sigmaLinearMap h s) i j) ∧
      deltaLinearMap h (r * s) i =
        ∑ j : Fin 2, sigmaLinearMap h r i j * deltaLinearMap h s j + deltaLinearMap h r i * s := by
  have hexp : genElem y₁ y₂ i * ((r * s : R) : B) =
      ((sigmaLinearMap h r i 0 * sigmaLinearMap h s 0 0 +
          sigmaLinearMap h r i 1 * sigmaLinearMap h s 1 0 : R) : B) * y₁ +
      ((sigmaLinearMap h r i 0 * sigmaLinearMap h s 0 1 +
          sigmaLinearMap h r i 1 * sigmaLinearMap h s 1 1 : R) : B) * y₂ +
      ((sigmaLinearMap h r i 0 * deltaLinearMap h s 0 +
          sigmaLinearMap h r i 1 * deltaLinearMap h s 1 +
          deltaLinearMap h r i * s : R) : B) := by
    calc genElem y₁ y₂ i * ((r : B) * (s : B))
        = (genElem y₁ y₂ i * (r : B)) * (s : B) := (mul_assoc _ _ _).symm
      _ = ((sigmaLinearMap h r i 0 : B) * y₁ + (sigmaLinearMap h r i 1 : B) * y₂ +
            (deltaLinearMap h r i : B)) * (s : B) := by rw [genElem_mul_coe_aux h i r]
      _ = (sigmaLinearMap h r i 0 : B) * (genElem y₁ y₂ 0 * (s : B)) +
            (sigmaLinearMap h r i 1 : B) * (genElem y₁ y₂ 1 * (s : B)) +
            (deltaLinearMap h r i : B) * (s : B) := by simp [genElem, add_mul, mul_assoc]
      _ = _ := by
        rw [genElem_mul_coe_aux h 0 s, genElem_mul_coe_aux h 1 s]; push_cast; noncomm_ring
  have hu := leftGen_unique h ((genElem_mul_coe_aux h i (r * s)).symm.trans hexp)
  refine ⟨fun j ↦ ?_, by simpa [Fin.sum_univ_two] using hu.2.2⟩
  fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hu.1
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hu.2.1

/-- Unique `k`-algebra homomorphism `σ : R →ₐ[k] Matrix (Fin 2) (Fin 2) R` extracted from
`h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂` (Zhang–Zhang 2008, Lemma 1.7). -/
def sigmaAlgHom (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    R →ₐ[k] Matrix (Fin 2) (Fin 2) R :=
  AlgHom.ofLinearMap (sigmaLinearMap h) (sigmaDelta_one_aux h).1
    (fun r s ↦ Matrix.ext fun i j ↦ (sigmaDelta_mul_aux h r s i).1 j)

private theorem coe_sigmaAlgHom (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (r : R) :
    sigmaAlgHom h r = sigmaLinearMap h r := rfl

/-- Action of `y₁` on `(r : B)` via `(sigmaAlgHom h, deltaLinearMap h)`. -/
theorem y₁_mul_coe (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (r : R) :
    y₁ * (r : B) = (sigmaAlgHom h r 0 0 : B) * y₁ + (sigmaAlgHom h r 0 1 : B) * y₂ +
      (deltaLinearMap h r 0 : B) := by
  simpa [genElem, coe_sigmaAlgHom] using genElem_mul_coe_aux h 0 r

/-- Action of `y₂` on `(r : B)` via `(sigmaAlgHom h, deltaLinearMap h)`. -/
theorem y₂_mul_coe (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) (r : R) :
    y₂ * (r : B) = (sigmaAlgHom h r 1 0 : B) * y₁ + (sigmaAlgHom h r 1 1 : B) * y₂ +
      (deltaLinearMap h r 1 : B) := by
  simpa [genElem, coe_sigmaAlgHom] using genElem_mul_coe_aux h 1 r

/-- Uniqueness characterization of `(sigmaAlgHom h r, deltaLinearMap h r)`. -/
theorem eq_sigmaAlgHom_and_deltaLinearMap_iff
    (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (r : R) (M : Matrix (Fin 2) (Fin 2) R) (d : Fin 2 → R) :
    (M = sigmaAlgHom h r ∧ d = deltaLinearMap h r) ↔
      y₁ * (r : B) = (M 0 0 : B) * y₁ + (M 0 1 : B) * y₂ + (d 0 : B) ∧
        y₂ * (r : B) = (M 1 0 : B) * y₁ + (M 1 1 : B) * y₂ + (d 1 : B) := by
  refine ⟨fun ⟨hM, hd⟩ ↦ ⟨hM ▸ hd ▸ y₁_mul_coe h r, hM ▸ hd ▸ y₂_mul_coe h r⟩, fun ⟨hy₁, hy₂⟩ ↦ ?_⟩
  have h0 := leftGen_unique h (hy₁.symm.trans (y₁_mul_coe h r))
  have h1 := leftGen_unique h (hy₂.symm.trans (y₂_mul_coe h r))
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2.1, h1.1, h1.2.1],
    by ext i; fin_cases i <;> simp [h0.2.2, h1.2.2]⟩

@[simp] theorem deltaLinearMap_one (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂) :
    deltaLinearMap h 1 = 0 := (sigmaDelta_one_aux h).2

/-- Matrix `σ`-derivation Leibniz law for `deltaLinearMap h` (Zhang–Zhang 2008, Lemma 1.7). -/
theorem deltaLinearMap_mul (h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ τ₀ τ₁ τ₂)
    (r s : R) (i : Fin 2) :
    deltaLinearMap h (r * s) i =
      ∑ j : Fin 2, sigmaAlgHom h r i j * deltaLinearMap h s j + deltaLinearMap h r i * s := by
  simpa [coe_sigmaAlgHom] using (sigmaDelta_mul_aux h r s i).2

/-- A right double extension is *trimmed* when `τ = (0, 0, 0)` and `δ = 0`. -/
def IsTrimmedRightDoubleExtension (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) : Prop :=
  ∃ h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ 0 0 0, deltaLinearMap h = 0

/-- Definitional unfolding of `IsTrimmedRightDoubleExtension`. -/
theorem isTrimmedRightDoubleExtension_def (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) :
    IsTrimmedRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ =
      (∃ h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ 0 0 0, deltaLinearMap h = 0) := by rfl

/-- Characterization of `IsTrimmedRightDoubleExtension`. -/
theorem isTrimmedRightDoubleExtension_iff (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) :
    IsTrimmedRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ ↔
      ∃ h : IsRightDoubleExtension R y₁ y₂ p₁₂ p₁₁ 0 0 0, deltaLinearMap h = 0 := Iff.rfl

/-- A two-sided double extension is *trimmed* when `τ = (0, 0, 0)` and `δ = 0`. -/
def IsTrimmedDoubleExtension (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) : Prop :=
  ∃ h : IsDoubleExtension R y₁ y₂ p₁₂ p₁₁ 0 0 0,
    deltaLinearMap ((isDoubleExtension_iff R y₁ y₂ p₁₂ p₁₁ 0 0 0).mp h).1 = 0

/-- Definitional unfolding of `IsTrimmedDoubleExtension`. -/
theorem isTrimmedDoubleExtension_def (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) :
    IsTrimmedDoubleExtension R y₁ y₂ p₁₂ p₁₁ =
      (∃ h : IsDoubleExtension R y₁ y₂ p₁₂ p₁₁ 0 0 0,
        deltaLinearMap ((isDoubleExtension_iff R y₁ y₂ p₁₂ p₁₁ 0 0 0).mp h).1 = 0) := by rfl

/-- Characterization of `IsTrimmedDoubleExtension`. -/
theorem isTrimmedDoubleExtension_iff (R : Subalgebra k B) (y₁ y₂ : B) (p₁₂ p₁₁ : k) :
    IsTrimmedDoubleExtension R y₁ y₂ p₁₂ p₁₁ ↔
      ∃ h : IsDoubleExtension R y₁ y₂ p₁₂ p₁₁ 0 0 0,
        deltaLinearMap ((isDoubleExtension_iff R y₁ y₂ p₁₂ p₁₁ 0 0 0).mp h).1 = 0 := Iff.rfl

end SigmaDelta

end PaperLib.DoubleOreExtension
