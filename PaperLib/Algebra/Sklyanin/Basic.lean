/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Four-Dimensional Sklyanin Algebras, Casimir Elements, and Unitary Obstructions

Defines the four-generator Sklyanin algebra `Sklyanin.Algebra R α β γ` over an arbitrary
commutative ring `R` matching Sklyanin (1982), together with its parameter locus
`Sklyanin.IsSklyaninTriple`, universal property, nontriviality and noncommutativity witnesses,
integral quadratic Casimir elements, the associated commutative quadric intersection locus (Jacobi
quartic in `ℙ³`), and the sharp characteristic-`2` obstruction to unitary specializations.

## Main declarations

* `Sklyanin.IsSklyaninTriple`: cubic constraint `α + β + γ + α * β * γ = 0`, symmetries,
  line `(α, 1, -1)`, factorizations, and witnesses over `ℚ` and `ZMod 2`.
* `Sklyanin.Rel`, `Sklyanin.Algebra`, `Sklyanin.mkAlgHom`, `Sklyanin.gen`, `Sklyanin.x₁`..`x₄`:
  quotient of `FreeAlgebra R (Fin 4)` by the six quadratic Sklyanin relations (`comm_x₁_x₂`,
  `anticomm_x₁_x₂`, `comm_x₁_x₃`, `anticomm_x₁_x₃`, `comm_x₁_x₄`, `anticomm_x₁_x₄`).
* `Sklyanin.SatisfiesRelations`, `Sklyanin.liftAlgHom`, `Sklyanin.algHom_ext`,
  `Sklyanin.existsUnique_algHom`, `Sklyanin.liftEquiv`, `Sklyanin.adjoin_range_gen`,
  `Sklyanin.induction`, `Sklyanin.mem_center_iff_commute_gen`.
* `Sklyanin.aug`, `Sklyanin.instNontrivial`, `Sklyanin.coordEval`, `Sklyanin.cyclicEquiv`,
  `Sklyanin.parityAut`, `Sklyanin.quaternionRep`, `Sklyanin.not_commute_x₂_x₃`.
* `Sklyanin.casimir₀`, `Sklyanin.casimir₁`: integral quadratic Casimir elements, exact defect
  `x₁_mul_casimir₁_sub_casimir₁_mul_x₁`, and centrality over every `CommRing R`.
* `Sklyanin.quadricForm₀`, `Sklyanin.quadricForm₁`, `Sklyanin.quadricForm₀_def`,
  `Sklyanin.quadricForm₁_def`, `Sklyanin.IsQuadricIntersectionPoint`,
  `Sklyanin.pointModuleQuadric`, `Sklyanin.isQuadricIntersectionPoint_iff_div`,
  `Sklyanin.isQuadricIntersectionPoint_iff_pointModule`, `Sklyanin.eq_zero_of_quadricForm₀_eq_zero`.
* `Sklyanin.two_mul_eq_zero_of_anticomm_scaled`, `Sklyanin.smul_two_mul_eq_zero_of_comm_scaled`,
  `Sklyanin.no_algHom_scaled_of_two_mul_ne_zero`, `Sklyanin.no_algHom_unitary_of_two_ne_zero`,
  `Sklyanin.no_algHom_unitary_of_charZero`, `Sklyanin.no_algHom_unitary_of_complexAlgebra`,
  `Sklyanin.charTwoEval`, `Sklyanin.exists_algHom_unitary_of_two_eq_zero`.
-/

@[expose] public section

namespace Sklyanin

/-! ### 1. Sklyanin parameter triples -/

section ParameterTriple

variable {R : Type*} [CommRing R]

/-- The Sklyanin parameter constraint `α + β + γ + α * β * γ = 0` in a commutative ring `R`. -/
def IsSklyaninTriple (α β γ : R) : Prop :=
  α + β + γ + α * β * γ = 0

theorem isSklyaninTriple_def (α β γ : R) :
    IsSklyaninTriple α β γ = (α + β + γ + α * β * γ = 0) := rfl

@[simp, grind =]
theorem isSklyaninTriple_iff (α β γ : R) :
    IsSklyaninTriple α β γ ↔ α + β + γ + α * β * γ = 0 := Iff.rfl

/-- Cyclic permutation symmetry of `Sklyanin.IsSklyaninTriple`. -/
theorem IsSklyaninTriple.cyclic {α β γ : R} (h : IsSklyaninTriple α β γ) :
    IsSklyaninTriple β γ α := by rw [isSklyaninTriple_iff] at h ⊢; linear_combination h

theorem isSklyaninTriple_cyclic_iff (α β γ : R) :
    IsSklyaninTriple α β γ ↔ IsSklyaninTriple β γ α := ⟨fun h ↦ h.cyclic, fun h ↦ h.cyclic.cyclic⟩

/-- Transposition symmetry swapping the first two parameters. -/
theorem IsSklyaninTriple.swap_left {α β γ : R} (h : IsSklyaninTriple α β γ) :
    IsSklyaninTriple β α γ := by rw [isSklyaninTriple_iff] at h ⊢; linear_combination h

theorem isSklyaninTriple_swap_left_iff (α β γ : R) :
    IsSklyaninTriple α β γ ↔ IsSklyaninTriple β α γ := ⟨fun h ↦ h.swap_left, fun h ↦ h.swap_left⟩

/-- Transposition symmetry swapping the last two parameters. -/
theorem IsSklyaninTriple.swap_right {α β γ : R} (h : IsSklyaninTriple α β γ) :
    IsSklyaninTriple α γ β := by rw [isSklyaninTriple_iff] at h ⊢; linear_combination h

theorem isSklyaninTriple_swap_right_iff (α β γ : R) :
    IsSklyaninTriple α β γ ↔ IsSklyaninTriple α γ β := ⟨fun h ↦ h.swap_right, fun h ↦ h.swap_right⟩

/-- Simultaneous negation symmetry of `Sklyanin.IsSklyaninTriple`. -/
theorem IsSklyaninTriple.neg {α β γ : R} (h : IsSklyaninTriple α β γ) :
    IsSklyaninTriple (-α) (-β) (-γ) := by rw [isSklyaninTriple_iff] at h ⊢; linear_combination -h

theorem isSklyaninTriple_neg_iff (α β γ : R) :
    IsSklyaninTriple (-α) (-β) (-γ) ↔ IsSklyaninTriple α β γ :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Any ring homomorphism preserves `Sklyanin.IsSklyaninTriple`. -/
theorem IsSklyaninTriple.map {S : Type*} [CommRing S] (f : R →+* S) {α β γ : R}
    (h : IsSklyaninTriple α β γ) : IsSklyaninTriple (f α) (f β) (f γ) := by
  rw [isSklyaninTriple_iff] at h ⊢
  calc f α + f β + f γ + f α * f β * f γ = f (α + β + γ + α * β * γ) := by simp
    _ = 0 := by rw [h, map_zero]

/-- The one-parameter line `(α, 1, -1)` satisfies `Sklyanin.IsSklyaninTriple` for every `α`. -/
theorem isSklyaninTriple_line (α : R) : IsSklyaninTriple α 1 (-1) := by
  rw [isSklyaninTriple_iff]; ring

/-- The zero triple `(0, 0, 0)` satisfies `Sklyanin.IsSklyaninTriple`. -/
theorem isSklyaninTriple_zero : IsSklyaninTriple (0 : R) 0 0 := by
  rw [isSklyaninTriple_iff]; ring

/-- Factorization `(1 - γ) * (1 + α * β) = (1 + α) * (1 + β)` for any Sklyanin triple. -/
theorem IsSklyaninTriple.one_sub_mul_one_add_mul {α β γ : R} (h : IsSklyaninTriple α β γ) :
    (1 - γ) * (1 + α * β) = (1 + α) * (1 + β) := by
  rw [isSklyaninTriple_iff] at h; linear_combination -h

/-- Factorization `(1 + γ) * (1 + α * β) = (1 - α) * (1 - β)` for any Sklyanin triple. -/
theorem IsSklyaninTriple.one_add_mul_one_add_mul {α β γ : R} (h : IsSklyaninTriple α β γ) :
    (1 + γ) * (1 + α * β) = (1 - α) * (1 - β) := by
  rw [isSklyaninTriple_iff] at h; linear_combination h

/-- Over a field, `(1 + α) / (1 - γ) = (1 + α * β) / (1 + β)` when `1 + β ≠ 0`, `1 - γ ≠ 0`. -/
theorem IsSklyaninTriple.ratio_eq_of_ne_zero {K : Type*} [Field K] {α β γ : K}
    (h : IsSklyaninTriple α β γ) (hβ : 1 + β ≠ 0) (hγ : 1 - γ ≠ 0) :
    (1 + α) / (1 - γ) = (1 + α * β) / (1 + β) := by
  rw [div_eq_div_iff hγ hβ]; exact h.one_sub_mul_one_add_mul.symm.trans (mul_comm _ _)

/-- Nontrivial generic rational witness: `(2, 3, -5 / 7)` is a Sklyanin triple in `ℚ`. -/
theorem isSklyaninTriple_two_three : IsSklyaninTriple (2 : ℚ) 3 (-5 / 7) := by
  rw [isSklyaninTriple_iff]; norm_num

/-- In characteristic `2`, `(1, 1, 1)` is a Sklyanin triple since `1 + 1 + 1 + 1 = 0`. -/
theorem isSklyaninTriple_one_one_one_zmod2 : IsSklyaninTriple (1 : ZMod 2) 1 1 := by
  rw [isSklyaninTriple_iff]; decide

/-- Negative witness in characteristic `0`: `(1, 1, 1)` is not a Sklyanin triple in `ℚ`. -/
theorem not_isSklyaninTriple_one_one_one : ¬ IsSklyaninTriple (1 : ℚ) 1 1 := by
  rw [isSklyaninTriple_iff]; norm_num

end ParameterTriple

/-! ### 2. The canonical four-generator Sklyanin algebra -/

section Definition

variable (R : Type*) [CommRing R] (α β γ : R)

/-- The six quadratic defining relations of the four-generator Sklyanin algebra on
`FreeAlgebra R (Fin 4)`, matching Sklyanin (1982). -/
inductive Rel : FreeAlgebra R (Fin 4) → FreeAlgebra R (Fin 4) → Prop
  | comm_zero_one :
      Rel (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0)
          (α • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 3 + FreeAlgebra.ι R 3 * FreeAlgebra.ι R 2))
  | anticomm_zero_one :
      Rel (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 + FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0)
          (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 3 - FreeAlgebra.ι R 3 * FreeAlgebra.ι R 2)
  | comm_zero_two :
      Rel (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 - FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0)
          (β • (FreeAlgebra.ι R 3 * FreeAlgebra.ι R 1 + FreeAlgebra.ι R 1 * FreeAlgebra.ι R 3))
  | anticomm_zero_two :
      Rel (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 + FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0)
          (FreeAlgebra.ι R 3 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 3)
  | comm_zero_three :
      Rel (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 3 - FreeAlgebra.ι R 3 * FreeAlgebra.ι R 0)
          (γ • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 + FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1))
  | anticomm_zero_three :
      Rel (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 3 + FreeAlgebra.ι R 3 * FreeAlgebra.ι R 0)
          (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 - FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1)

/-- The four-generator Sklyanin algebra `S_{α, β, γ}(R)` over a commutative ring `R`. -/
def Algebra : Type _ := RingQuot (Rel R α β γ)

/-- Ring structure on `Sklyanin.Algebra R α β γ` inherited from `RingQuot`. -/
instance instRing : Ring (Algebra R α β γ) := inferInstanceAs (Ring (RingQuot (Rel R α β γ)))

/-- `R`-algebra structure on `Sklyanin.Algebra R α β γ` inherited from `RingQuot`. -/
instance instAlgebra : _root_.Algebra R (Algebra R α β γ) :=
  inferInstanceAs (_root_.Algebra R (RingQuot (Rel R α β γ)))

/-- `Inhabited` instance on `Sklyanin.Algebra R α β γ` inherited from `RingQuot`. -/
instance instInhabited : Inhabited (Algebra R α β γ) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R α β γ)))

/-- Canonical quotient map `FreeAlgebra R (Fin 4) →ₐ[R] Sklyanin.Algebra R α β γ`. -/
def mkAlgHom : FreeAlgebra R (Fin 4) →ₐ[R] Algebra R α β γ := RingQuot.mkAlgHom R (Rel R α β γ)

/-- Surjectivity of `Sklyanin.mkAlgHom`. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R α β γ) :=
  RingQuot.mkAlgHom_surjective R (Rel R α β γ)

/-- Related elements of `FreeAlgebra R (Fin 4)` map to equal elements of `Sklyanin.Algebra`. -/
theorem mkAlgHom_rel {a b : FreeAlgebra R (Fin 4)} (h : Rel R α β γ a b) :
    mkAlgHom R α β γ a = mkAlgHom R α β γ b := RingQuot.mkAlgHom_rel R h

variable {R α β γ}

/-- Canonical generators `gen 0, gen 1, gen 2, gen 3` of `Sklyanin.Algebra R α β γ`. -/
def gen (i : Fin 4) : Algebra R α β γ := mkAlgHom R α β γ (FreeAlgebra.ι R i)

/-- First generator `x₁ = gen 0`. -/
def x₁ : Algebra R α β γ := gen 0

/-- Second generator `x₂ = gen 1`. -/
def x₂ : Algebra R α β γ := gen 1

/-- Third generator `x₃ = gen 2`. -/
def x₃ : Algebra R α β γ := gen 2

/-- Fourth generator `x₄ = gen 3`. -/
def x₄ : Algebra R α β γ := gen 3

theorem x₁_def : (x₁ : Algebra R α β γ) = gen 0 := rfl

theorem x₂_def : (x₂ : Algebra R α β γ) = gen 1 := rfl

theorem x₃_def : (x₃ : Algebra R α β γ) = gen 2 := rfl

theorem x₄_def : (x₄ : Algebra R α β γ) = gen 3 := rfl

@[simp] theorem mkAlgHom_ι (i : Fin 4) :
    mkAlgHom R α β γ (FreeAlgebra.ι R i) = gen (R := R) (α := α) (β := β) (γ := γ) i := rfl

/-- First Sklyanin relation: `x₁ * x₂ - x₂ * x₁ = α • (x₃ * x₄ + x₄ * x₃)`. -/
theorem comm_x₁_x₂ : (x₁ : Algebra R α β γ) * x₂ - x₂ * x₁ = α • (x₃ * x₄ + x₄ * x₃) := by
  simpa only [x₁_def, x₂_def, x₃_def, x₄_def, map_sub, map_add, map_mul, map_smul, mkAlgHom_ι]
    using mkAlgHom_rel R α β γ (Rel.comm_zero_one (R := R) (α := α) (β := β) (γ := γ))

/-- Second Sklyanin relation: `x₁ * x₂ + x₂ * x₁ = x₃ * x₄ - x₄ * x₃`. -/
theorem anticomm_x₁_x₂ : (x₁ : Algebra R α β γ) * x₂ + x₂ * x₁ = x₃ * x₄ - x₄ * x₃ := by
  simpa only [x₁_def, x₂_def, x₃_def, x₄_def, map_sub, map_add, map_mul, mkAlgHom_ι]
    using mkAlgHom_rel R α β γ (Rel.anticomm_zero_one (R := R) (α := α) (β := β) (γ := γ))

/-- Third Sklyanin relation: `x₁ * x₃ - x₃ * x₁ = β • (x₄ * x₂ + x₂ * x₄)`. -/
theorem comm_x₁_x₃ : (x₁ : Algebra R α β γ) * x₃ - x₃ * x₁ = β • (x₄ * x₂ + x₂ * x₄) := by
  simpa only [x₁_def, x₂_def, x₃_def, x₄_def, map_sub, map_add, map_mul, map_smul, mkAlgHom_ι]
    using mkAlgHom_rel R α β γ (Rel.comm_zero_two (R := R) (α := α) (β := β) (γ := γ))

/-- Fourth Sklyanin relation: `x₁ * x₃ + x₃ * x₁ = x₄ * x₂ - x₂ * x₄`. -/
theorem anticomm_x₁_x₃ : (x₁ : Algebra R α β γ) * x₃ + x₃ * x₁ = x₄ * x₂ - x₂ * x₄ := by
  simpa only [x₁_def, x₂_def, x₃_def, x₄_def, map_sub, map_add, map_mul, mkAlgHom_ι]
    using mkAlgHom_rel R α β γ (Rel.anticomm_zero_two (R := R) (α := α) (β := β) (γ := γ))

/-- Fifth Sklyanin relation: `x₁ * x₄ - x₄ * x₁ = γ • (x₂ * x₃ + x₃ * x₂)`. -/
theorem comm_x₁_x₄ : (x₁ : Algebra R α β γ) * x₄ - x₄ * x₁ = γ • (x₂ * x₃ + x₃ * x₂) := by
  simpa only [x₁_def, x₂_def, x₃_def, x₄_def, map_sub, map_add, map_mul, map_smul, mkAlgHom_ι]
    using mkAlgHom_rel R α β γ (Rel.comm_zero_three (R := R) (α := α) (β := β) (γ := γ))

/-- Sixth Sklyanin relation: `x₁ * x₄ + x₄ * x₁ = x₂ * x₃ - x₃ * x₂`. -/
theorem anticomm_x₁_x₄ : (x₁ : Algebra R α β γ) * x₄ + x₄ * x₁ = x₂ * x₃ - x₃ * x₂ := by
  simpa only [x₁_def, x₂_def, x₃_def, x₄_def, map_sub, map_add, map_mul, mkAlgHom_ι]
    using mkAlgHom_rel R α β γ (Rel.anticomm_zero_three (R := R) (α := α) (β := β) (γ := γ))

end Definition

/-! ### 3. Universal property, generation, representations, and symmetries -/

section UniversalProperty

variable {R : Type*} [CommRing R] {α β γ : R}

/-- Predicate stating that `a : Fin 4 → A` satisfies all six quadratic Sklyanin relations for
parameters `(α, β, γ)` in an `R`-algebra `A`. -/
def SatisfiesRelations {A : Type*} [Ring A] [_root_.Algebra R A]
    (α β γ : R) (a : Fin 4 → A) : Prop :=
  (a 0 * a 1 - a 1 * a 0 = α • (a 2 * a 3 + a 3 * a 2)) ∧
  (a 0 * a 1 + a 1 * a 0 = a 2 * a 3 - a 3 * a 2) ∧
  (a 0 * a 2 - a 2 * a 0 = β • (a 3 * a 1 + a 1 * a 3)) ∧
  (a 0 * a 2 + a 2 * a 0 = a 3 * a 1 - a 1 * a 3) ∧
  (a 0 * a 3 - a 3 * a 0 = γ • (a 1 * a 2 + a 2 * a 1)) ∧
  (a 0 * a 3 + a 3 * a 0 = a 1 * a 2 - a 2 * a 1)

theorem satisfiesRelations_def {A : Type*} [Ring A] [_root_.Algebra R A]
    (α β γ : R) (a : Fin 4 → A) :
    SatisfiesRelations α β γ a =
      ((a 0 * a 1 - a 1 * a 0 = α • (a 2 * a 3 + a 3 * a 2)) ∧
       (a 0 * a 1 + a 1 * a 0 = a 2 * a 3 - a 3 * a 2) ∧
       (a 0 * a 2 - a 2 * a 0 = β • (a 3 * a 1 + a 1 * a 3)) ∧
       (a 0 * a 2 + a 2 * a 0 = a 3 * a 1 - a 1 * a 3) ∧
       (a 0 * a 3 - a 3 * a 0 = γ • (a 1 * a 2 + a 2 * a 1)) ∧
       (a 0 * a 3 + a 3 * a 0 = a 1 * a 2 - a 2 * a 1)) := rfl

@[simp] theorem satisfiesRelations_iff {A : Type*} [Ring A] [_root_.Algebra R A]
    (α β γ : R) (a : Fin 4 → A) :
    SatisfiesRelations α β γ a ↔
      (a 0 * a 1 - a 1 * a 0 = α • (a 2 * a 3 + a 3 * a 2)) ∧
      (a 0 * a 1 + a 1 * a 0 = a 2 * a 3 - a 3 * a 2) ∧
      (a 0 * a 2 - a 2 * a 0 = β • (a 3 * a 1 + a 1 * a 3)) ∧
      (a 0 * a 2 + a 2 * a 0 = a 3 * a 1 - a 1 * a 3) ∧
      (a 0 * a 3 - a 3 * a 0 = γ • (a 1 * a 2 + a 2 * a 1)) ∧
      (a 0 * a 3 + a 3 * a 0 = a 1 * a 2 - a 2 * a 1) := Iff.rfl

/-- The canonical generators `Sklyanin.gen` satisfy `Sklyanin.SatisfiesRelations`. -/
theorem satisfiesRelations_gen :
    SatisfiesRelations α β γ (gen (R := R) (α := α) (β := β) (γ := γ)) :=
  ⟨comm_x₁_x₂, anticomm_x₁_x₂, comm_x₁_x₃, anticomm_x₁_x₃, comm_x₁_x₄, anticomm_x₁_x₄⟩

/-- Images of `Sklyanin.gen` under any `R`-algebra homomorphism satisfy the six relations. -/
theorem satisfiesRelations_comp_gen {A : Type*} [Ring A] [_root_.Algebra R A]
    (f : Algebra R α β γ →ₐ[R] A) : SatisfiesRelations α β γ (fun i ↦ f (gen i)) := by
  have h := satisfiesRelations_gen (R := R) (α := α) (β := β) (γ := γ)
  exact ⟨by simpa only [map_sub, map_add, map_mul, map_smul] using congrArg f h.1,
    by simpa only [map_sub, map_add, map_mul] using congrArg f h.2.1,
    by simpa only [map_sub, map_add, map_mul, map_smul] using congrArg f h.2.2.1,
    by simpa only [map_sub, map_add, map_mul] using congrArg f h.2.2.2.1,
    by simpa only [map_sub, map_add, map_mul, map_smul] using congrArg f h.2.2.2.2.1,
    by simpa only [map_sub, map_add, map_mul] using congrArg f h.2.2.2.2.2⟩

variable {A : Type*} [Ring A] [_root_.Algebra R A]

/-- Universal property of `Sklyanin.Algebra`: lift any `a : Fin 4 → A` satisfying
`Sklyanin.SatisfiesRelations α β γ a` to an `R`-algebra homomorphism. -/
def liftAlgHom (a : Fin 4 → A) (h : SatisfiesRelations α β γ a) : Algebra R α β γ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R a, by
    rintro x y r
    rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    cases r with
    | comm_zero_one => simpa only [map_sub, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    | anticomm_zero_one => simpa only [map_sub, map_add, map_mul, FreeAlgebra.lift_ι_apply]
    | comm_zero_two => simpa only [map_sub, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    | anticomm_zero_two => simpa only [map_sub, map_add, map_mul, FreeAlgebra.lift_ι_apply]
    | comm_zero_three => simpa only [map_sub, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    | anticomm_zero_three => simpa only [map_sub, map_add, map_mul, FreeAlgebra.lift_ι_apply]⟩

@[simp] theorem liftAlgHom_gen (a : Fin 4 → A) (h : SatisfiesRelations α β γ a) (i : Fin 4) :
    liftAlgHom a h (gen i) = a i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem liftAlgHom_x₁ (a : Fin 4 → A) (h : SatisfiesRelations α β γ a) :
    liftAlgHom a h x₁ = a 0 := liftAlgHom_gen a h 0

@[simp] theorem liftAlgHom_x₂ (a : Fin 4 → A) (h : SatisfiesRelations α β γ a) :
    liftAlgHom a h x₂ = a 1 := liftAlgHom_gen a h 1

@[simp] theorem liftAlgHom_x₃ (a : Fin 4 → A) (h : SatisfiesRelations α β γ a) :
    liftAlgHom a h x₃ = a 2 := liftAlgHom_gen a h 2

@[simp] theorem liftAlgHom_x₄ (a : Fin 4 → A) (h : SatisfiesRelations α β γ a) :
    liftAlgHom a h x₄ = a 3 := liftAlgHom_gen a h 3

/-- Two `R`-algebra homomorphisms out of `Sklyanin.Algebra` agreeing on all `gen i` are equal. -/
@[ext] theorem algHom_ext {f g : Algebra R α β γ →ₐ[R] A}
    (h : ∀ i : Fin 4, f (gen i) = g (gen i)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))

/-- Existence and uniqueness half of the universal property of `Sklyanin.Algebra R α β γ`. -/
theorem existsUnique_algHom (a : Fin 4 → A) (h : SatisfiesRelations α β γ a) :
    ∃! f : Algebra R α β γ →ₐ[R] A, ∀ i : Fin 4, f (gen i) = a i :=
  ⟨liftAlgHom a h, fun i ↦ liftAlgHom_gen a h i,
    fun g hg ↦ algHom_ext (f := g) fun i ↦ (hg i).trans (liftAlgHom_gen a h i).symm⟩

/-- Universal equivalence between families satisfying the six Sklyanin relations and
`R`-algebra homomorphisms `Sklyanin.Algebra R α β γ →ₐ[R] A`. -/
def liftEquiv : { a : Fin 4 → A // SatisfiesRelations α β γ a } ≃ (Algebra R α β γ →ₐ[R] A) where
  toFun a := liftAlgHom a.1 a.2
  invFun f := ⟨fun i ↦ f (gen i), satisfiesRelations_comp_gen f⟩
  left_inv a := by ext i; exact liftAlgHom_gen a.1 a.2 i
  right_inv f := algHom_ext fun i ↦ liftAlgHom_gen (fun j ↦ f (gen j)) _ i

@[simp] theorem liftEquiv_apply (a : { a : Fin 4 → A // SatisfiesRelations α β γ a }) :
    liftEquiv a = liftAlgHom a.1 a.2 := rfl

@[simp] theorem liftEquiv_symm_apply (f : Algebra R α β γ →ₐ[R] A) (i : Fin 4) :
    (liftEquiv.symm f).1 i = f (gen i) := rfl

/-- The four canonical generators generate `Sklyanin.Algebra R α β γ` as an `R`-algebra. -/
theorem adjoin_range_gen :
    _root_.Algebra.adjoin R (Set.range (gen (R := R) (α := α) (β := β) (γ := γ))) = ⊤ := by
  rw [eq_top_iff]; rintro y -
  rcases mkAlgHom_surjective R α β γ y with ⟨w, rfl⟩
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using Subalgebra.algebraMap_mem _ r
  | grade1 i => exact _root_.Algebra.subset_adjoin ⟨i, rfl⟩
  | mul a b ha hb => simpa only [map_mul] using Subalgebra.mul_mem _ ha hb
  | add a b ha hb => simpa only [map_add] using Subalgebra.add_mem _ ha hb

/-- Induction principle on `Sklyanin.Algebra R α β γ`. -/
theorem induction {P : Algebra R α β γ → Prop}
    (h_scalar : ∀ r : R, P (algebraMap R (Algebra R α β γ) r))
    (h_gen : ∀ i : Fin 4, P (gen i))
    (h_add : ∀ a b, P a → P b → P (a + b)) (h_mul : ∀ a b, P a → P b → P (a * b))
    (y : Algebra R α β γ) : P y := by
  rcases mkAlgHom_surjective R α β γ y with ⟨w, rfl⟩
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using h_scalar r
  | grade1 i => exact h_gen i
  | mul a b ha hb => simpa only [map_mul] using h_mul _ _ ha hb
  | add a b ha hb => simpa only [map_add] using h_add _ _ ha hb

/-- An element of `Sklyanin.Algebra R α β γ` lies in `Subalgebra.center` if and only if it
commutes with all four canonical generators `gen i`. -/
theorem mem_center_iff_commute_gen (z : Algebra R α β γ) :
    z ∈ Subalgebra.center R (Algebra R α β γ) ↔ ∀ i : Fin 4, Commute z (gen i) := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun h i ↦ (h (gen i)).symm, fun h y ↦ ?_⟩
  induction y using induction with
  | h_scalar r => exact _root_.Algebra.commutes r z
  | h_gen i => exact (h i).symm.eq
  | h_add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | h_mul a b ha hb =>
      calc a * b * z = a * (b * z) := mul_assoc a b z
        _ = a * (z * b) := by rw [hb]
        _ = a * z * b := (mul_assoc a z b).symm
        _ = z * a * b := by rw [ha]
        _ = z * (a * b) := mul_assoc z a b

/-- Canonical augmentation `Sklyanin.Algebra R α β γ →ₐ[R] R` sending every generator to `0`. -/
def aug : Algebra R α β γ →ₐ[R] R := liftAlgHom (fun _ ↦ (0 : R)) (by simp [SatisfiesRelations])

@[simp] theorem aug_gen (i : Fin 4) :
    aug (R := R) (α := α) (β := β) (γ := γ) (gen i) = 0 := liftAlgHom_gen _ _ i

@[simp] theorem aug_x₁ : aug (R := R) (α := α) (β := β) (γ := γ) x₁ = 0 := aug_gen 0

@[simp] theorem aug_x₂ : aug (R := R) (α := α) (β := β) (γ := γ) x₂ = 0 := aug_gen 1

@[simp] theorem aug_x₃ : aug (R := R) (α := α) (β := β) (γ := γ) x₃ = 0 := aug_gen 2

@[simp] theorem aug_x₄ : aug (R := R) (α := α) (β := β) (γ := γ) x₄ = 0 := aug_gen 3

/-- The augmentation is a left inverse to `algebraMap R (Sklyanin.Algebra R α β γ)`. -/
theorem aug_comp_algebraMap : Function.LeftInverse (aug (R := R) (α := α) (β := β) (γ := γ))
    (algebraMap R (Algebra R α β γ)) := fun r ↦ by simp

/-- The base ring `R` embeds injectively into `Sklyanin.Algebra R α β γ`. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (Algebra R α β γ)) :=
  aug_comp_algebraMap.injective

/-- `Sklyanin.Algebra R α β γ` is nontrivial whenever the base ring `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (Algebra R α β γ) :=
  algebraMap_injective.nontrivial

/-- Single-coordinate evaluation sending `gen i ↦ 1` and `gen j ↦ 0` for `j ≠ i`. -/
def coordEval (i : Fin 4) : Algebra R α β γ →ₐ[R] R :=
  liftAlgHom (fun j ↦ if j = i then (1 : R) else 0) (by fin_cases i <;> simp [SatisfiesRelations])

@[simp] theorem coordEval_gen_self (i : Fin 4) :
    coordEval (R := R) (α := α) (β := β) (γ := γ) i (gen i) = 1 := by simp [coordEval]

@[simp] theorem coordEval_gen_of_ne {i j : Fin 4} (h : j ≠ i) :
    coordEval (R := R) (α := α) (β := β) (γ := γ) i (gen j) = 0 := by simp [coordEval, h]

/-- Each generator `gen i` is nonzero whenever `R` is nontrivial. -/
theorem gen_ne_zero [Nontrivial R] (i : Fin 4) : (gen i : Algebra R α β γ) ≠ 0 := by
  intro h
  have h1 := congrArg (coordEval (R := R) (α := α) (β := β) (γ := γ) i) h
  simp at h1

/-- The four generators are pairwise distinct whenever `R` is nontrivial. -/
theorem gen_injective [Nontrivial R] :
    Function.Injective (gen (R := R) (α := α) (β := β) (γ := γ)) := by
  intro i j hij; by_contra hne
  have h1 : coordEval (R := R) (α := α) (β := β) (γ := γ) j (gen i) = 1 := by
    rw [hij, coordEval_gen_self]
  rw [coordEval_gen_of_ne hne] at h1; exact zero_ne_one h1

/-- Cyclic permutation isomorphism `S_{α, β, γ}(R) ≃ₐ[R] S_{β, γ, α}(R)` mapping
`(x₁, x₂, x₃, x₄) ↦ (x₁, x₄, x₂, x₃)`. -/
def cyclicEquiv : Algebra R α β γ ≃ₐ[R] Algebra R β γ α :=
  AlgEquiv.ofAlgHom
    (liftAlgHom ![x₁, x₄, x₂, x₃]
      ⟨comm_x₁_x₄, anticomm_x₁_x₄, comm_x₁_x₂, anticomm_x₁_x₂, comm_x₁_x₃, anticomm_x₁_x₃⟩)
    (liftAlgHom ![x₁, x₃, x₄, x₂]
      ⟨comm_x₁_x₃, anticomm_x₁_x₃, comm_x₁_x₄, anticomm_x₁_x₄, comm_x₁_x₂, anticomm_x₁_x₂⟩)
    (algHom_ext fun i ↦ by fin_cases i <;> simp [x₁_def, x₂_def, x₃_def, x₄_def])
    (algHom_ext fun i ↦ by fin_cases i <;> simp [x₁_def, x₂_def, x₃_def, x₄_def])

@[simp] theorem cyclicEquiv_x₁ :
    cyclicEquiv (R := R) (α := α) (β := β) (γ := γ) x₁ = x₁ := liftAlgHom_x₁ _ _

@[simp] theorem cyclicEquiv_x₂ :
    cyclicEquiv (R := R) (α := α) (β := β) (γ := γ) x₂ = x₄ := liftAlgHom_x₂ _ _

@[simp] theorem cyclicEquiv_x₃ :
    cyclicEquiv (R := R) (α := α) (β := β) (γ := γ) x₃ = x₂ := liftAlgHom_x₃ _ _

@[simp] theorem cyclicEquiv_x₄ :
    cyclicEquiv (R := R) (α := α) (β := β) (γ := γ) x₄ = x₃ := liftAlgHom_x₄ _ _

/-- The involutive parity automorphism `gen i ↦ -gen i` of `Sklyanin.Algebra R α β γ`. -/
def parityAut : Algebra R α β γ ≃ₐ[R] Algebra R α β γ :=
  let φ : Algebra R α β γ →ₐ[R] Algebra R α β γ :=
    liftAlgHom (fun i ↦ -gen i) (by
      have h := satisfiesRelations_gen (R := R) (α := α) (β := β) (γ := γ)
      simpa only [satisfiesRelations_iff, neg_mul_neg] using h)
  AlgEquiv.ofAlgHom φ φ (algHom_ext fun i ↦ by simp [φ]) (algHom_ext fun i ↦ by simp [φ])

@[simp] theorem parityAut_gen (i : Fin 4) :
    parityAut (R := R) (α := α) (β := β) (γ := γ) (gen i) = -gen i := liftAlgHom_gen _ _ i

/-- Canonical quaternion representation `Sklyanin.Algebra R α β γ →ₐ[R] Quaternion R` sending
`(x₁, x₂, x₃, x₄) ↦ (1, i, j, k)`, valid for all `(α, β, γ)` over every commutative ring `R`. -/
def quaternionRep : Algebra R α β γ →ₐ[R] Quaternion R :=
  liftAlgHom ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] (by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp)

@[simp] theorem quaternionRep_x₁ :
    quaternionRep (R := R) (α := α) (β := β) (γ := γ) x₁ = 1 := liftAlgHom_x₁ _ _

@[simp] theorem quaternionRep_x₂ :
    quaternionRep (R := R) (α := α) (β := β) (γ := γ) x₂ = ⟨0, 1, 0, 0⟩ := liftAlgHom_x₂ _ _

@[simp] theorem quaternionRep_x₃ :
    quaternionRep (R := R) (α := α) (β := β) (γ := γ) x₃ = ⟨0, 0, 1, 0⟩ := liftAlgHom_x₃ _ _

@[simp] theorem quaternionRep_x₄ :
    quaternionRep (R := R) (α := α) (β := β) (γ := γ) x₄ = ⟨0, 0, 0, 1⟩ := liftAlgHom_x₄ _ _

/-- `Sklyanin.Algebra R α β γ` is noncommutative whenever `(2 : R) ≠ 0`: `x₂` and `x₃` do not
commute. -/
theorem not_commute_x₂_x₃ (h2 : (2 : R) ≠ 0) : ¬ Commute (x₂ : Algebra R α β γ) x₃ := by
  intro hc
  have hq := congrArg (fun z ↦ (quaternionRep (R := R) (α := α) (β := β) (γ := γ) z).imK) hc.eq
  simp only [map_mul, quaternionRep_x₂, quaternionRep_x₃] at hq
  have h1 : (1 : R) = -1 := by simpa using hq
  apply h2; rw [← one_add_one_eq_two]; linear_combination h1

end UniversalProperty

/-! ### 4. Quadratic central (Casimir) elements -/

section Casimir

variable {R : Type*} [CommRing R] {α β γ : R}

/-- The first quadratic Casimir element `Ω₀ = x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2`. -/
def casimir₀ : Algebra R α β γ := x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2

/-- The second quadratic Casimir element
`Ω₁ = (1 - β) • x₂ ^ 2 + (1 + α) • x₃ ^ 2 + (1 + α * β) • x₄ ^ 2`. -/
def casimir₁ : Algebra R α β γ :=
  (1 - β) • x₂ ^ 2 + (1 + α) • x₃ ^ 2 + (1 + α * β) • x₄ ^ 2

theorem casimir₀_def : (casimir₀ : Algebra R α β γ) = x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2 := rfl

theorem casimir₁_def : (casimir₁ : Algebra R α β γ) =
    (1 - β) • x₂ ^ 2 + (1 + α) • x₃ ^ 2 + (1 + α * β) • x₄ ^ 2 := rfl

@[simp] theorem aug_casimir₀ :
    aug (R := R) (α := α) (β := β) (γ := γ) casimir₀ = 0 := by simp [casimir₀_def]

@[simp] theorem aug_casimir₁ :
    aug (R := R) (α := α) (β := β) (γ := γ) casimir₁ = 0 := by simp [casimir₁_def]

/-- Under `quaternionRep`, `casimir₀` evaluates to the scalar quaternion `4`. -/
@[simp] theorem quaternionRep_casimir₀ :
    quaternionRep (R := R) (α := α) (β := β) (γ := γ) casimir₀ = 4 := by
  have hi : (⟨0, 1, 0, 0⟩ : Quaternion R) ^ 2 = -1 := by ext <;> simp [sq]
  have hj : (⟨0, 0, 1, 0⟩ : Quaternion R) ^ 2 = -1 := by ext <;> simp [sq]
  have hk : (⟨0, 0, 0, 1⟩ : Quaternion R) ^ 2 = -1 := by ext <;> simp [sq]
  rw [casimir₀_def, map_sub, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow,
    quaternionRep_x₁, quaternionRep_x₂, quaternionRep_x₃, quaternionRep_x₄,
    one_pow, hi, hj, hk, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add]
  norm_num

/-- `casimir₀` is nonzero whenever `R` is nontrivial. -/
theorem casimir₀_ne_zero [Nontrivial R] : (casimir₀ : Algebra R α β γ) ≠ 0 := by
  intro h
  have h1 : coordEval (R := R) (α := α) (β := β) (γ := γ) 0 casimir₀ = 1 := by
    rw [casimir₀_def, map_sub, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow,
      x₁_def, x₂_def, x₃_def, x₄_def, coordEval_gen_self,
      coordEval_gen_of_ne (by decide : (1 : Fin 4) ≠ 0),
      coordEval_gen_of_ne (by decide : (2 : Fin 4) ≠ 0),
      coordEval_gen_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    ring
  rw [h, map_zero] at h1; exact zero_ne_one h1

private theorem coordEval_casimir₁ (i : Fin 4) (hi : i ≠ 0) :
    coordEval (R := R) (α := α) (β := β) (γ := γ) i casimir₁ =
      if i = 1 then 1 - β else if i = 2 then 1 + α else 1 + α * β := by
  fin_cases i
  · exact absurd rfl hi
  all_goals
    rw [casimir₁_def, map_add, map_add, map_smul, map_smul, map_smul, map_pow, map_pow, map_pow,
      x₂_def, x₃_def, x₄_def]
    simp

/-- `casimir₁` is nonzero whenever at least one of `1 - β`, `1 + α`, `1 + α * β` is nonzero. -/
theorem casimir₁_ne_zero (h : 1 - β ≠ 0 ∨ 1 + α ≠ 0 ∨ 1 + α * β ≠ 0) :
    (casimir₁ : Algebra R α β γ) ≠ 0 := by
  intro h0
  rcases h with hβ | hα | hαβ
  · have := coordEval_casimir₁ (R := R) (α := α) (β := β) (γ := γ) 1 (by decide)
    rw [h0, map_zero] at this; exact hβ (by simpa using this.symm)
  · have := coordEval_casimir₁ (R := R) (α := α) (β := β) (γ := γ) 2 (by decide)
    rw [h0, map_zero] at this; exact hα (by simpa using this.symm)
  · have := coordEval_casimir₁ (R := R) (α := α) (β := β) (γ := γ) 3 (by decide)
    rw [h0, map_zero] at this; exact hαβ (by simpa using this.symm)

private def rel₁ : Algebra R α β γ := x₁ * x₂ - x₂ * x₁ - α • (x₃ * x₄ + x₄ * x₃)

private def rel₂ : Algebra R α β γ := x₁ * x₂ + x₂ * x₁ - (x₃ * x₄ - x₄ * x₃)

private def rel₃ : Algebra R α β γ := x₁ * x₃ - x₃ * x₁ - β • (x₄ * x₂ + x₂ * x₄)

private def rel₄ : Algebra R α β γ := x₁ * x₃ + x₃ * x₁ - (x₄ * x₂ - x₂ * x₄)

private def rel₅ : Algebra R α β γ := x₁ * x₄ - x₄ * x₁ - γ • (x₂ * x₃ + x₃ * x₂)

private def rel₆ : Algebra R α β γ := x₁ * x₄ + x₄ * x₁ - (x₂ * x₃ - x₃ * x₂)

private theorem rel₁_eq_zero : (rel₁ : Algebra R α β γ) = 0 := sub_eq_zero.mpr comm_x₁_x₂

private theorem rel₂_eq_zero : (rel₂ : Algebra R α β γ) = 0 := sub_eq_zero.mpr anticomm_x₁_x₂

private theorem rel₃_eq_zero : (rel₃ : Algebra R α β γ) = 0 := sub_eq_zero.mpr comm_x₁_x₃

private theorem rel₄_eq_zero : (rel₄ : Algebra R α β γ) = 0 := sub_eq_zero.mpr anticomm_x₁_x₃

private theorem rel₅_eq_zero : (rel₅ : Algebra R α β γ) = 0 := sub_eq_zero.mpr comm_x₁_x₄

private theorem rel₆_eq_zero : (rel₆ : Algebra R α β γ) = 0 := sub_eq_zero.mpr anticomm_x₁_x₄

private theorem commute_of_rev_sub_eq_zero {a b : Algebra R α β γ} (h : b * a - a * b = 0) :
    Commute a b := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, ← neg_eq_zero, neg_sub]; exact h

/-- `casimir₀` commutes with every generator `gen i` unconditionally over every commutative
ring `R` and for all parameters `(α, β, γ)`. -/
theorem commute_casimir₀_gen (i : Fin 4) : Commute (casimir₀ : Algebra R α β γ) (gen i) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, casimir₀_def]
  fin_cases i
  · change (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) * (x₁ : Algebra R α β γ) -
        x₁ * (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) = 0
    have hz : (rel₂ : Algebra R α β γ) * x₂ - x₂ * rel₂ + (rel₄ * x₃ - x₃ * rel₄) +
        (rel₆ * x₄ - x₄ * rel₆) = 0 := by
      rw [rel₂_eq_zero, rel₄_eq_zero, rel₆_eq_zero]; noncomm_ring
    rw [← hz]; dsimp only [rel₂, rel₄, rel₆]; noncomm_ring
  · change (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) * (x₂ : Algebra R α β γ) -
        x₂ * (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) = 0
    have hz : -((rel₂ : Algebra R α β γ) * x₁ - x₁ * rel₂) - (rel₆ * x₃ + x₃ * rel₆) +
        (rel₄ * x₄ + x₄ * rel₄) = 0 := by
      rw [rel₂_eq_zero, rel₄_eq_zero, rel₆_eq_zero]; noncomm_ring
    rw [← hz]; dsimp only [rel₂, rel₄, rel₆]; noncomm_ring
  · change (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) * (x₃ : Algebra R α β γ) -
        x₃ * (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) = 0
    have hz : -((rel₄ : Algebra R α β γ) * x₁ - x₁ * rel₄) - (rel₂ * x₄ + x₄ * rel₂) +
        (rel₆ * x₂ + x₂ * rel₆) = 0 := by
      rw [rel₂_eq_zero, rel₄_eq_zero, rel₆_eq_zero]; noncomm_ring
    rw [← hz]; dsimp only [rel₂, rel₄, rel₆]; noncomm_ring
  · change (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) * (x₄ : Algebra R α β γ) -
        x₄ * (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) = 0
    have hz : -((rel₆ : Algebra R α β γ) * x₁ - x₁ * rel₆) - (rel₄ * x₂ + x₂ * rel₄) +
        (rel₂ * x₃ + x₃ * rel₂) = 0 := by
      rw [rel₂_eq_zero, rel₄_eq_zero, rel₆_eq_zero]; noncomm_ring
    rw [← hz]; dsimp only [rel₂, rel₄, rel₆]; noncomm_ring

/-- `casimir₀` belongs to `Subalgebra.center R (Sklyanin.Algebra R α β γ)` unconditionally over
every commutative ring `R` and for all parameters `(α, β, γ)`. -/
theorem casimir₀_mem_center :
    (casimir₀ : Algebra R α β γ) ∈ Subalgebra.center R (Algebra R α β γ) :=
  (mem_center_iff_commute_gen casimir₀).mpr commute_casimir₀_gen

/-- Exact integral commutator defect of `casimir₁` with `x₁`, holding over every commutative
ring `R` without assuming `IsSklyaninTriple α β γ` or inverting `2`. -/
theorem x₁_mul_casimir₁_sub_casimir₁_mul_x₁ :
    (x₁ : Algebra R α β γ) * casimir₁ - casimir₁ * x₁ =
      (α + β + γ + α * β * γ) • ((x₂ * x₃ + x₃ * x₂) * x₄ + x₄ * (x₂ * x₃ + x₃ * x₂)) := by
  have hz : (rel₁ : Algebra R α β γ) * x₂ + x₂ * rel₁ - β • (rel₂ * x₂ - x₂ * rel₂) +
      (rel₃ * x₃ + x₃ * rel₃) + α • (rel₄ * x₃ - x₃ * rel₄) +
      (1 + α * β) • (rel₅ * x₄ + x₄ * rel₅) = 0 := by
    rw [rel₁_eq_zero, rel₂_eq_zero, rel₃_eq_zero, rel₄_eq_zero, rel₅_eq_zero]; simp
  apply sub_eq_zero.mp; rw [← hz, casimir₁_def]
  dsimp only [rel₁, rel₂, rel₃, rel₄, rel₅]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_sub, mul_assoc]; module

/-- `casimir₁` commutes with `x₂` unconditionally (without `IsSklyaninTriple`). -/
theorem commute_casimir₁_x₂ : Commute (casimir₁ : Algebra R α β γ) x₂ := by
  apply commute_of_rev_sub_eq_zero
  have hz : -(α • ((rel₃ : Algebra R α β γ) * x₄ - x₄ * rel₃)) + (rel₄ * x₄ + x₄ * rel₄) -
      (1 + α) • (rel₆ * x₃ + x₃ * rel₆) - (rel₁ * x₁ + x₁ * rel₁) -
      (rel₂ * x₁ - x₁ * rel₂) = 0 := by
    rw [rel₁_eq_zero, rel₂_eq_zero, rel₃_eq_zero, rel₄_eq_zero, rel₆_eq_zero]; simp
  rw [← hz, casimir₁_def]; dsimp only [rel₁, rel₂, rel₃, rel₄, rel₆]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_sub, mul_assoc]; module

/-- `casimir₁` commutes with `x₃` unconditionally (without `IsSklyaninTriple`). -/
theorem commute_casimir₁_x₃ : Commute (casimir₁ : Algebra R α β γ) x₃ := by
  apply commute_of_rev_sub_eq_zero
  have hz : (1 - β) • ((rel₆ : Algebra R α β γ) * x₂ + x₂ * rel₆) -
      β • (rel₁ * x₄ - x₄ * rel₁) - (rel₂ * x₄ + x₄ * rel₂) - (rel₃ * x₁ + x₁ * rel₃) -
      (rel₄ * x₁ - x₁ * rel₄) = 0 := by
    rw [rel₁_eq_zero, rel₂_eq_zero, rel₃_eq_zero, rel₄_eq_zero, rel₆_eq_zero]; simp
  rw [← hz, casimir₁_def]; dsimp only [rel₁, rel₂, rel₃, rel₄, rel₆]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_sub, mul_assoc]; module

/-- `casimir₁` commutes with `x₄` unconditionally (without `IsSklyaninTriple`). -/
theorem commute_casimir₁_x₄ : Commute (casimir₁ : Algebra R α β γ) x₄ := by
  apply commute_of_rev_sub_eq_zero
  have hz : -((rel₁ : Algebra R α β γ) * x₃ - x₃ * rel₁) + (rel₂ * x₃ + x₃ * rel₂) +
      (rel₃ * x₂ - x₂ * rel₃) - (rel₄ * x₂ + x₂ * rel₄) = 0 := by
    rw [rel₁_eq_zero, rel₂_eq_zero, rel₃_eq_zero, rel₄_eq_zero]; simp
  rw [← hz, casimir₁_def]; dsimp only [rel₁, rel₂, rel₃, rel₄]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    smul_add, mul_assoc]; module

/-- Under `IsSklyaninTriple α β γ`, `casimir₁` commutes with every generator `gen i`. -/
theorem commute_casimir₁_gen (h : IsSklyaninTriple α β γ) (i : Fin 4) :
    Commute (casimir₁ : Algebra R α β γ) (gen i) := by
  fin_cases i
  · exact commute_of_rev_sub_eq_zero (by
      change (x₁ : Algebra R α β γ) * casimir₁ - casimir₁ * x₁ = 0
      rw [x₁_mul_casimir₁_sub_casimir₁_mul_x₁, (isSklyaninTriple_iff α β γ).mp h, zero_smul])
  · exact commute_casimir₁_x₂
  · exact commute_casimir₁_x₃
  · exact commute_casimir₁_x₄

/-- Under `IsSklyaninTriple α β γ`, `casimir₁` lies in `Subalgebra.center R` over every
commutative ring `R` (without inverting `2`). -/
theorem casimir₁_mem_center (h : IsSklyaninTriple α β γ) :
    (casimir₁ : Algebra R α β γ) ∈ Subalgebra.center R (Algebra R α β γ) :=
  (mem_center_iff_commute_gen casimir₁).mpr (commute_casimir₁_gen h)

/-- Proportionality between `casimir₁` and its cyclic partner under `IsSklyaninTriple α β γ`. -/
theorem cyclic_casimir₁_smul (h : IsSklyaninTriple α β γ) :
    (1 + α * β) • ((1 + β * γ) • (x₂ : Algebra R α β γ) ^ 2 +
      (1 - γ) • x₃ ^ 2 + (1 + β) • x₄ ^ 2) = (1 + β) • casimir₁ := by
  rw [casimir₁_def]
  have h1 : (1 + α * β) * (1 - γ) = (1 + α) * (1 + β) := by
    rw [mul_comm]; exact h.one_sub_mul_one_add_mul
  have h2 : (1 + α * β) * (1 + β * γ) = (1 + β) * (1 - β) := by
    rw [isSklyaninTriple_iff] at h; linear_combination β * h
  simp only [smul_add, smul_smul, h1, h2]; module

end Casimir

/-! ### 5. Commutative quadric intersection locus (Jacobi quartic in `ℙ³`) -/

section QuadricIntersection

variable {R : Type*} [CommRing R]

/-- First quadric form `u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2`. -/
def quadricForm₀ (p : Fin 4 → R) : R := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

/-- Second quadric form in cleared-denominator polynomial form:
`(1 - α) * (1 - γ) * v ^ 2 + (1 + α) * (1 + β) * w ^ 2 + (1 + β) * (1 - γ) * z ^ 2`. -/
def quadricForm₁ (α β γ : R) (p : Fin 4 → R) : R :=
  (1 - α) * (1 - γ) * p 1 ^ 2 + (1 + α) * (1 + β) * p 2 ^ 2 + (1 + β) * (1 - γ) * p 3 ^ 2

/-- The quadric intersection locus `E_{α, β, γ}` in affine cone coordinates `Fin 4 → R`. -/
def IsQuadricIntersectionPoint (α β γ : R) (p : Fin 4 → R) : Prop :=
  quadricForm₀ p = 0 ∧ quadricForm₁ α β γ p = 0

theorem quadricForm₀_def (p : Fin 4 → R) :
    quadricForm₀ p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := rfl

theorem quadricForm₁_def (α β γ : R) (p : Fin 4 → R) :
    quadricForm₁ α β γ p =
      (1 - α) * (1 - γ) * p 1 ^ 2 + (1 + α) * (1 + β) * p 2 ^ 2 +
        (1 + β) * (1 - γ) * p 3 ^ 2 := rfl

theorem isQuadricIntersectionPoint_def (α β γ : R) (p : Fin 4 → R) :
    IsQuadricIntersectionPoint α β γ p = (quadricForm₀ p = 0 ∧ quadricForm₁ α β γ p = 0) := rfl

@[simp, grind =] theorem isQuadricIntersectionPoint_iff (α β γ : R) (p : Fin 4 → R) :
    IsQuadricIntersectionPoint α β γ p ↔ quadricForm₀ p = 0 ∧ quadricForm₁ α β γ p = 0 := Iff.rfl

@[simp] theorem quadricForm₀_smul (c : R) (p : Fin 4 → R) :
    quadricForm₀ (c • p) = c ^ 2 * quadricForm₀ p := by
  simp only [quadricForm₀_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem quadricForm₁_smul (α β γ c : R) (p : Fin 4 → R) :
    quadricForm₁ α β γ (c • p) = c ^ 2 * quadricForm₁ α β γ p := by
  simp only [quadricForm₁_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Homogeneity of `IsQuadricIntersectionPoint` under arbitrary scalar multiplication. -/
theorem IsQuadricIntersectionPoint.smul {α β γ : R} {p : Fin 4 → R}
    (hp : IsQuadricIntersectionPoint α β γ p) (c : R) :
    IsQuadricIntersectionPoint α β γ (c • p) := by
  rw [isQuadricIntersectionPoint_iff] at hp ⊢; simp [hp.1, hp.2]

/-- Over an integral domain, nonzero scalar multiplication preserves and reflects membership. -/
theorem isQuadricIntersectionPoint_smul_iff [IsDomain R] {α β γ c : R} (hc : c ≠ 0)
    (p : Fin 4 → R) :
    IsQuadricIntersectionPoint α β γ (c • p) ↔ IsQuadricIntersectionPoint α β γ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  rw [isQuadricIntersectionPoint_iff, quadricForm₀_smul, quadricForm₁_smul] at h
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  exact ⟨(mul_eq_zero.mp h.1).resolve_left hc2, (mul_eq_zero.mp h.2).resolve_left hc2⟩

theorem isQuadricIntersectionPoint_neg_iff (α β γ : R) (p : Fin 4 → R) :
    IsQuadricIntersectionPoint α β γ (-p) ↔ IsQuadricIntersectionPoint α β γ p := by
  simp [IsQuadricIntersectionPoint, quadricForm₀, quadricForm₁]

/-- Under `IsSklyaninTriple α β γ`, `quadricForm₁` factors out `(1 - γ)`. -/
theorem quadricForm₁_eq_mul_sklyanin {α β γ : R} (h : IsSklyaninTriple α β γ) (p : Fin 4 → R) :
    quadricForm₁ α β γ p =
      (1 - γ) * ((1 - α) * p 1 ^ 2 + (1 + α * β) * p 2 ^ 2 + (1 + β) * p 3 ^ 2) := by
  rw [quadricForm₁_def]; have hf := h.one_sub_mul_one_add_mul; linear_combination -(p 2 ^ 2) * hf

/-- The point-module second quadric `(1 + β) * v ^ 2 + (1 - α) * w ^ 2 + (1 + α * β) * z ^ 2`
arising directly from the rank-`≤ 3` locus of the bilinearized six Sklyanin relations. -/
def pointModuleQuadric (α β : R) (q : Fin 4 → R) : R :=
  (1 + β) * q 1 ^ 2 + (1 - α) * q 2 ^ 2 + (1 + α * β) * q 3 ^ 2

/-- Under `IsSklyaninTriple α β γ` with `1 - γ ≠ 0` in an integral domain, the cyclic
permutation `(u, v, w, z) ↦ (u, z, v, w)` identifies `IsQuadricIntersectionPoint` with the
common zero locus of `quadricForm₀` and `pointModuleQuadric`. -/
theorem isQuadricIntersectionPoint_iff_pointModule [IsDomain R] {α β γ : R}
    (h : IsSklyaninTriple α β γ) (hγ : 1 - γ ≠ 0) (p : Fin 4 → R) :
    IsQuadricIntersectionPoint α β γ p ↔
      quadricForm₀ ![p 0, p 3, p 1, p 2] = 0 ∧
        pointModuleQuadric α β ![p 0, p 3, p 1, p 2] = 0 := by
  rw [isQuadricIntersectionPoint_iff, quadricForm₁_eq_mul_sklyanin h]
  have hq0 : quadricForm₀ ![p 0, p 3, p 1, p 2] = p 0 ^ 2 + p 3 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := rfl
  have hqp : pointModuleQuadric α β ![p 0, p 3, p 1, p 2] =
      (1 + β) * p 3 ^ 2 + (1 - α) * p 1 ^ 2 + (1 + α * β) * p 2 ^ 2 := rfl
  rw [hq0, hqp, quadricForm₀_def, mul_eq_zero, or_iff_right hγ]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- Over a field with explicit denominator guards `1 + β ≠ 0` and `1 - γ ≠ 0`, the polynomial
definition `IsQuadricIntersectionPoint` agrees verbatim with the rational quadric equations. -/
theorem isQuadricIntersectionPoint_iff_div {K : Type*} [Field K] {α β γ : K}
    (hβ : 1 + β ≠ 0) (hγ : 1 - γ ≠ 0) (p : Fin 4 → K) :
    IsQuadricIntersectionPoint α β γ p ↔
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 0 ∧
        (1 - α) / (1 + β) * p 1 ^ 2 + (1 + α) / (1 - γ) * p 2 ^ 2 + p 3 ^ 2 = 0 := by
  rw [isQuadricIntersectionPoint_iff, quadricForm₀_def, quadricForm₁_def]
  have hprod : (1 + β) * (1 - γ) ≠ 0 := mul_ne_zero hβ hγ
  refine and_congr Iff.rfl ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · have hq' : (1 + β) * (1 - γ) *
        ((1 - α) / (1 + β) * p 1 ^ 2 + (1 + α) / (1 - γ) * p 2 ^ 2 + p 3 ^ 2) = 0 := by
      field_simp [hβ, hγ]; linear_combination hq
    exact (mul_eq_zero.mp hq').resolve_left hprod
  · have hq' := congrArg (fun t ↦ (1 + β) * (1 - γ) * t) hq
    rw [mul_zero] at hq'; field_simp [hβ, hγ] at hq'; linear_combination hq'

/-- Over any linearly ordered commutative ring (`ℚ`, `ℝ`), `quadricForm₀ p = 0` forces `p = 0`. -/
theorem eq_zero_of_quadricForm₀_eq_zero {S : Type*} [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] {p : Fin 4 → S} (h : quadricForm₀ p = 0) : p = 0 := by
  rw [quadricForm₀_def] at h
  have hs : ∀ i : Fin 4, 0 ≤ p i ^ 2 := fun i ↦ sq_nonneg (p i)
  have h012 := (add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg (hs 0) (hs 1)) (hs 2))
    (hs 3)).mp h
  have h01 := (add_eq_zero_iff_of_nonneg (add_nonneg (hs 0) (hs 1)) (hs 2)).mp h012.1
  have h0_1 := (add_eq_zero_iff_of_nonneg (hs 0) (hs 1)).mp h01.1
  ext i; fin_cases i
  · exact sq_eq_zero_iff.mp h0_1.1
  · exact sq_eq_zero_iff.mp h0_1.2
  · exact sq_eq_zero_iff.mp h01.2
  · exact sq_eq_zero_iff.mp h012.2

/-- Nontrivial positive witness over `ℂ` at the generic Sklyanin triple `(17, 8, -25 / 137)`. -/
theorem isQuadricIntersectionPoint_complex_generic :
    IsSklyaninTriple (17 : ℂ) 8 (-25 / 137) ∧
      (![5 * Complex.I, 3, 0, 4] : Fin 4 → ℂ) ≠ 0 ∧
      IsQuadricIntersectionPoint (17 : ℂ) 8 (-25 / 137) ![5 * Complex.I, 3, 0, 4] := by
  refine ⟨by rw [isSklyaninTriple_iff]; norm_num, ?_, ?_, ?_⟩
  · intro h; have h1 : (3 : ℂ) = 0 := by simpa using congrFun h 1
    norm_num at h1
  · change (5 * Complex.I) ^ 2 + 3 ^ 2 + 0 ^ 2 + (4 : ℂ) ^ 2 = 0
    rw [mul_pow, Complex.I_sq]; norm_num
  · change (1 - 17) * (1 - (-25 / 137)) * (3 : ℂ) ^ 2 + (1 + 17) * (1 + 8) * 0 ^ 2 +
      (1 + 8) * (1 - (-25 / 137)) * 4 ^ 2 = 0
    norm_num

/-- Nontrivial positive witness over `ℂ` at `(0, 0, 0)`: `![0, 1, Complex.I, 0] ≠ 0`. -/
theorem isQuadricIntersectionPoint_complex_zero :
    (![0, 1, Complex.I, 0] : Fin 4 → ℂ) ≠ 0 ∧
      IsQuadricIntersectionPoint (0 : ℂ) 0 0 ![0, 1, Complex.I, 0] :=
  ⟨fun h ↦ one_ne_zero (by simpa using congrFun h 1 : (1 : ℂ) = 0),
    by simp [quadricForm₀_def, Complex.I_sq], by simp [quadricForm₁_def, Complex.I_sq]⟩

/-- Nontrivial positive witness over `ZMod 5` at `(0, 0, 0)`: `![0, 1, 2, 0] ≠ 0`. -/
theorem isQuadricIntersectionPoint_zmod5 :
    (![0, 1, 2, 0] : Fin 4 → ZMod 5) ≠ 0 ∧
      IsQuadricIntersectionPoint (0 : ZMod 5) 0 0 ![0, 1, 2, 0] := by
  refine ⟨by decide, ?_, ?_⟩
  · change (0 : ZMod 5) ^ 2 + 1 ^ 2 + 2 ^ 2 + 0 ^ 2 = 0; decide
  · change (1 - 0) * (1 - 0) * (1 : ZMod 5) ^ 2 + (1 + 0) * (1 + 0) * 2 ^ 2 +
      (1 + 0) * (1 - 0) * 0 ^ 2 = 0; decide

/-- Negative witness over `ℚ`: `![1, 0, 0, 0]` fails `quadricForm₀` for all `(α, β, γ)`. -/
theorem not_isQuadricIntersectionPoint_unit_zero (α β γ : ℚ) :
    ¬ IsQuadricIntersectionPoint α β γ ![1, 0, 0, 0] :=
  fun ⟨h0, _⟩ ↦ by simp [quadricForm₀_def] at h0

/-- Negative witness over `ℂ` separating the two quadrics: `![Complex.I, 1, 0, 0]` lies on
`quadricForm₀ = 0` but outside `quadricForm₁ 0 0 0 = 0`. -/
theorem not_isQuadricIntersectionPoint_complex_sep :
    quadricForm₀ (![Complex.I, 1, 0, 0] : Fin 4 → ℂ) = 0 ∧
      ¬ IsQuadricIntersectionPoint (0 : ℂ) 0 0 ![Complex.I, 1, 0, 0] :=
  ⟨by simp [quadricForm₀_def, Complex.I_sq], fun ⟨_, h1⟩ ↦ by simp [quadricForm₁_def] at h1⟩

end QuadricIntersection

/-! ### 6. Sharp unitary-specialization obstruction theorem -/

section UnitaryObstruction

/-- Core algebraic obstruction (second Sklyanin relation): if `u * u' = c`, `u' * u = c`, and
`v, v'` commute, then `u * u' + u' * u = v * v' - v' * v` forces `(2 : A) * c = 0`. -/
theorem two_mul_eq_zero_of_anticomm_commute {A : Type*} [Ring A] {u u' v v' c : A}
    (hu : u * u' = c) (hu' : u' * u = c) (hv : v * v' = v' * v)
    (hrel : u * u' + u' * u = v * v' - v' * v) : (2 : A) * c = 0 := by
  rw [hu, hu', hv, sub_self] at hrel; rwa [two_mul]

/-- Scaled mutual-inverse obstruction (second Sklyanin relation): `u * u' = u' * u = v * v' =
v' * v = c` and `u * u' + u' * u = v * v' - v' * v` force `(2 : A) * c = 0`. -/
theorem two_mul_eq_zero_of_anticomm_scaled {A : Type*} [Ring A] {u u' v v' c : A}
    (hu : u * u' = c) (hu' : u' * u = c) (hv : v * v' = c) (hv' : v' * v = c)
    (hrel : u * u' + u' * u = v * v' - v' * v) : (2 : A) * c = 0 :=
  two_mul_eq_zero_of_anticomm_commute hu hu' (hv.trans hv'.symm) hrel

/-- Scaled mutual-inverse obstruction (first Sklyanin relation): `u * u' = u' * u`,
`v * v' = v' * v = c`, and `u * u' - u' * u = α • (v * v' + v' * v)` force
`α • ((2 : A) * c) = 0`. -/
theorem smul_two_mul_eq_zero_of_comm_scaled {R A : Type*} [CommRing R] [Ring A]
    [_root_.Algebra R A] {α : R} {u u' v v' c : A}
    (hu : u * u' = u' * u) (hv : v * v' = c) (hv' : v' * v = c)
    (hrel : u * u' - u' * u = α • (v * v' + v' * v)) : α • ((2 : A) * c) = 0 := by
  rw [hu, sub_self, hv, hv', ← two_mul] at hrel; exact hrel.symm

/-- Unitary obstruction (second Sklyanin relation) in any star-ring `A`. -/
theorem two_eq_zero_of_anticomm_unitary {A : Type*} [Ring A] [StarRing A] {u v : A}
    (hu : u * star u = 1) (hu' : star u * u = 1)
    (hv : v * star v = 1) (hv' : star v * v = 1)
    (hrel : u * star u + star u * u = v * star v - star v * v) : (2 : A) = 0 := by
  simpa only [mul_one] using two_mul_eq_zero_of_anticomm_scaled hu hu' hv hv' hrel

/-- Unitary obstruction stated via Mathlib's `unitary A` submonoid. -/
theorem two_eq_zero_of_mem_unitary {A : Type*} [Ring A] [StarRing A] {u v : A}
    (hu : u ∈ unitary A) (hv : v ∈ unitary A)
    (hrel : u * star u + star u * u = v * star v - star v * v) : (2 : A) = 0 := by
  rw [Unitary.mem_iff] at hu hv
  exact two_eq_zero_of_anticomm_unitary hu.2 hu.1 hv.2 hv.1 hrel

/-- Unitary obstruction from the first Sklyanin relation: `α • (2 : A) = 0`. -/
theorem smul_two_eq_zero_of_comm_unitary {R A : Type*} [CommRing R] [Ring A] [StarRing A]
    [_root_.Algebra R A] {α : R} {u v : A} (hu : u ∈ unitary A) (hv : v ∈ unitary A)
    (hrel : u * star u - star u * u = α • (v * star v + star v * v)) : α • (2 : A) = 0 := by
  rw [Unitary.mem_iff] at hu hv
  simpa only [mul_one] using
    smul_two_mul_eq_zero_of_comm_scaled (hu.2.trans hu.1.symm) hv.2 hv.1 hrel

/-- Any `R`-algebra homomorphism `φ : Sklyanin.Algebra R α β γ →ₐ[R] A` mapping `(gen 0..3)`
to scaled mutual inverses `(u, u', v, v')` with scale `c` forces `(2 : A) * c = 0` and
`α • ((2 : A) * c) = 0`. -/
theorem two_mul_eq_zero_of_algHom_scaled {R A : Type*} [CommRing R] [Ring A]
    [_root_.Algebra R A] {α β γ : R} {u u' v v' c : A}
    (hu : u * u' = c) (hu' : u' * u = c) (hv : v * v' = c) (hv' : v' * v = c)
    (φ : Algebra R α β γ →ₐ[R] A)
    (h0 : φ (gen 0) = u) (h1 : φ (gen 1) = u') (h2 : φ (gen 2) = v) (h3 : φ (gen 3) = v') :
    (2 : A) * c = 0 ∧ α • ((2 : A) * c) = 0 := by
  rcases (satisfiesRelations_iff α β γ _).mp (satisfiesRelations_comp_gen φ) with ⟨hr1, hr2, -⟩
  rw [h0, h1, h2, h3] at hr1 hr2
  exact ⟨two_mul_eq_zero_of_anticomm_scaled hu hu' hv hv' hr2,
    smul_two_mul_eq_zero_of_comm_scaled (hu.trans hu'.symm) hv hv' hr1⟩

/-- Nonexistence of any `R`-algebra homomorphism sending `(gen 0..3)` to scaled mutual inverses
`(u, u', v, v')` whenever `(2 : A) * c ≠ 0`. -/
theorem no_algHom_scaled_of_two_mul_ne_zero {R A : Type*} [CommRing R] [Ring A]
    [_root_.Algebra R A] {α β γ : R} {u u' v v' c : A}
    (hu : u * u' = c) (hu' : u' * u = c) (hv : v * v' = c) (hv' : v' * v = c)
    (h2c : (2 : A) * c ≠ 0) :
    ¬ ∃ φ : Algebra R α β γ →ₐ[R] A,
        φ (gen 0) = u ∧ φ (gen 1) = u' ∧ φ (gen 2) = v ∧ φ (gen 3) = v' :=
  fun ⟨φ, h0, h1, h2, h3⟩ ↦ h2c (two_mul_eq_zero_of_algHom_scaled hu hu' hv hv' φ h0 h1 h2 h3).1

/-- Nonexistence of any `R`-algebra homomorphism sending `(gen 0..3)` to
`(u, star u, v, star v)` for unitary elements `u, v ∈ unitary A` whenever `(2 : A) ≠ 0`. -/
theorem no_algHom_unitary_of_two_ne_zero {R A : Type*} [CommRing R] [Ring A] [StarRing A]
    [_root_.Algebra R A] {α β γ : R} {u v : A}
    (hu : u ∈ unitary A) (hv : v ∈ unitary A) (h2 : (2 : A) ≠ 0) :
    ¬ ∃ φ : Algebra R α β γ →ₐ[R] A,
        φ (gen 0) = u ∧ φ (gen 1) = star u ∧ φ (gen 2) = v ∧ φ (gen 3) = star v := by
  rw [Unitary.mem_iff] at hu hv
  exact no_algHom_scaled_of_two_mul_ne_zero hu.2 hu.1 hv.2 hv.1 (by simpa using h2)

/-- Unitary-specialization obstruction when `[NeZero (2 : A)]`. -/
theorem no_algHom_unitary_of_neZero_two {R A : Type*} [CommRing R] [Ring A] [StarRing A]
    [_root_.Algebra R A] [NeZero (2 : A)] {α β γ : R} {u v : A}
    (hu : u ∈ unitary A) (hv : v ∈ unitary A) :
    ¬ ∃ φ : Algebra R α β γ →ₐ[R] A,
        φ (gen 0) = u ∧ φ (gen 1) = star u ∧ φ (gen 2) = v ∧ φ (gen 3) = star v :=
  no_algHom_unitary_of_two_ne_zero hu hv (NeZero.ne (2 : A))

/-- Unitary-specialization obstruction over any characteristic-zero star-algebra `A`. -/
theorem no_algHom_unitary_of_charZero {R A : Type*} [CommRing R] [Ring A] [StarRing A]
    [_root_.Algebra R A] [CharZero A] {α β γ : R} {u v : A}
    (hu : u ∈ unitary A) (hv : v ∈ unitary A) :
    ¬ ∃ φ : Algebra R α β γ →ₐ[R] A,
        φ (gen 0) = u ∧ φ (gen 1) = star u ∧ φ (gen 2) = v ∧ φ (gen 3) = star v :=
  no_algHom_unitary_of_two_ne_zero hu hv (by norm_num)

/-- Unitary-specialization obstruction when `A` is nontrivial and `2` is invertible in `A`. -/
theorem no_algHom_unitary_of_invertible_two {R A : Type*} [CommRing R] [Ring A] [StarRing A]
    [_root_.Algebra R A] [Nontrivial A] [Invertible (2 : A)] {α β γ : R} {u v : A}
    (hu : u ∈ unitary A) (hv : v ∈ unitary A) :
    ¬ ∃ φ : Algebra R α β γ →ₐ[R] A,
        φ (gen 0) = u ∧ φ (gen 1) = star u ∧ φ (gen 2) = v ∧ φ (gen 3) = star v :=
  no_algHom_unitary_of_two_ne_zero hu hv (Invertible.ne_zero (2 : A))

/-- Unitary-specialization obstruction over any nontrivial complex star-algebra `A` (including
`ℂ` and every nontrivial complex `C*`-algebra). -/
theorem no_algHom_unitary_of_complexAlgebra {A : Type*} [Ring A] [StarRing A]
    [_root_.Algebra ℂ A] [Nontrivial A] {α β γ : ℂ} {u v : A}
    (hu : u ∈ unitary A) (hv : v ∈ unitary A) :
    ¬ ∃ φ : Algebra ℂ α β γ →ₐ[ℂ] A,
        φ (gen 0) = u ∧ φ (gen 1) = star u ∧ φ (gen 2) = v ∧ φ (gen 3) = star v := by
  refine no_algHom_unitary_of_two_ne_zero hu hv fun h ↦ ?_
  have hmap : algebraMap ℂ A (2 : ℂ) = algebraMap ℂ A 0 := by rw [map_ofNat, map_zero]; exact h
  have h0 : (2 : ℂ) = 0 := (algebraMap ℂ A).injective hmap
  norm_num at h0

/-- Characteristic-`2` evaluation homomorphism sending every `gen i ↦ 1`, when `(2 : A) = 0`. -/
def charTwoEval {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
    {α β γ : R} (h2 : (2 : A) = 0) : Algebra R α β γ →ₐ[R] A :=
  liftAlgHom (fun _ ↦ (1 : A)) (by
    have h11 : (1 : A) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h11])

@[simp] theorem charTwoEval_gen {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
    {α β γ : R} (h2 : (2 : A) = 0) (i : Fin 4) :
    charTwoEval (α := α) (β := β) (γ := γ) h2 (gen i) = 1 := liftAlgHom_gen _ _ i

/-- Sharpness of characteristic `2`: whenever `(2 : A) = 0` in a star-algebra `A`, the unitary
specialization `(gen 0..3) ↦ (1, star 1, 1, star 1)` exists for every `(α, β, γ)`. -/
theorem exists_algHom_unitary_of_two_eq_zero {R A : Type*} [CommRing R] [Ring A] [StarRing A]
    [_root_.Algebra R A] {α β γ : R} (h2 : (2 : A) = 0) :
    (1 : A) ∈ unitary A ∧
      ∃ φ : Algebra R α β γ →ₐ[R] A,
        φ (gen 0) = 1 ∧ φ (gen 1) = star 1 ∧ φ (gen 2) = 1 ∧ φ (gen 3) = star 1 := by
  refine ⟨OneMemClass.one_mem (unitary A), charTwoEval h2, ?_, ?_, ?_, ?_⟩ <;>
    simp [charTwoEval_gen]

/-- Concrete sharpness witness over `ZMod 2` at `(α, β, γ) = (0, 0, 0)`. -/
theorem exists_algHom_scaled_zmod2_zero :
    IsSklyaninTriple (0 : ZMod 2) 0 0 ∧
      ∃ φ : Algebra (ZMod 2) 0 0 0 →ₐ[ZMod 2] ZMod 2,
        φ (gen 0) = 1 ∧ φ (gen 1) = 1 ∧ φ (gen 2) = 1 ∧ φ (gen 3) = 1 :=
  ⟨isSklyaninTriple_zero, charTwoEval (by decide : (2 : ZMod 2) = 0),
    charTwoEval_gen _ 0, charTwoEval_gen _ 1, charTwoEval_gen _ 2, charTwoEval_gen _ 3⟩

/-- Concrete sharpness witness over `ZMod 2` at `(α, β, γ) = (1, 1, 1)`. -/
theorem exists_algHom_scaled_zmod2_one :
    IsSklyaninTriple (1 : ZMod 2) 1 1 ∧
      ∃ φ : Algebra (ZMod 2) 1 1 1 →ₐ[ZMod 2] ZMod 2,
        φ (gen 0) = 1 ∧ φ (gen 1) = 1 ∧ φ (gen 2) = 1 ∧ φ (gen 3) = 1 :=
  ⟨isSklyaninTriple_one_one_one_zmod2, charTwoEval (by decide : (2 : ZMod 2) = 0),
    charTwoEval_gen _ 0, charTwoEval_gen _ 1, charTwoEval_gen _ 2, charTwoEval_gen _ 3⟩

/-- Concrete `StarRing` unitary sharpness witness in `Quaternion (ZMod 2)` for every
`(α, β, γ) : ZMod 2`. -/
theorem exists_algHom_unitary_quaternion_zmod2 (α β γ : ZMod 2) :
    (1 : Quaternion (ZMod 2)) ∈ unitary (Quaternion (ZMod 2)) ∧
      ∃ φ : Algebra (ZMod 2) α β γ →ₐ[ZMod 2] Quaternion (ZMod 2),
        φ (gen 0) = 1 ∧ φ (gen 1) = star 1 ∧ φ (gen 2) = 1 ∧ φ (gen 3) = star 1 :=
  exists_algHom_unitary_of_two_eq_zero (by ext <;> decide)

end UnitaryObstruction

end Sklyanin
