module

public import PaperLib.GroupTheory.Factorization.Basic

import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Normal-Subgroup Factorizers, Core-Closure Reductions, and Subfactor Laws

Given subgroups `A, B, N ≤ G`, Wielandt's *factorizer*
`Subgroup.factorizer A B N = (A ⊔ N) ⊓ (B ⊔ N)` is the smallest overgroup of `N` cut out by the
joins of `N` with the two factors, accompanied by the canonical factor projections
`Subgroup.leftFactorizerFactor A B N = A ⊓ (B ⊔ N)` ($A^*$) and
`Subgroup.rightFactorizerFactor A B N = B ⊓ (A ⊔ N)` ($B^*$).

This module develops:
1. Unconditional lattice, symmetry, monotonicity, join-absorption, idempotence, and intersection
   identities (`A^* ⊓ B^* = A ⊓ B` and `X(X(N)) = X(N)`) for `factorizer`, `leftFactorizerFactor`,
   and `rightFactorizerFactor` in both multiplicative and additive groups.
2. Modular local factorizations `X(N) = A^* N = B^* N` for every normal subgroup `N ◁ G` (without
   assuming `G = A B`), together with Wielandt's triple factorization
   `X(N) = A^* B^* = A^* N = B^* N` when `G = A B` and its exact local-complement specialization
   when `A.IsComplement' B`.
3. The sharp characterization of factorized normal subgroups: when `G = A B` and `N ◁ G`,
   `factorizer A B N = N` holds if and only if `(A ⊓ N).IsLocalFactorization (B ⊓ N) N` and
   `A ⊓ B ≤ N` (reducing to `(A ⊓ N).IsLocalFactorization (B ⊓ N) N` when `A.IsComplement' B`).
4. Normal-core, normal-closure, commutator-join, and Kegel subfactor reductions in factorized
   groups `G = A B`.
5. Domain-authentic `[Nontrivial]` witnesses on `ℤ` and `DihedralGroup 4` demonstrating both strict
   enlargement of `⊥` when `A ⊓ B ≠ ⊥` and fixed-point stabilization on `A ⊓ B`.

## Main declarations

- **Factorizer and canonical factor projections**:
  `Subgroup.factorizer`, `AddSubgroup.factorizer`, `Subgroup.factorizer_def`,
  `Subgroup.leftFactorizerFactor`, `AddSubgroup.leftFactorizerFactor`,
  `Subgroup.leftFactorizerFactor_def`, `Subgroup.rightFactorizerFactor`,
  `AddSubgroup.rightFactorizerFactor`, `Subgroup.rightFactorizerFactor_def`,
  `Subgroup.mem_factorizer_iff`, `Subgroup.mem_leftFactorizerFactor_iff`,
  `Subgroup.mem_rightFactorizerFactor_iff`, `Subgroup.le_factorizer`,
  `Subgroup.inf_le_factorizer`, `Subgroup.leftFactorizerFactor_le_left`,
  `Subgroup.rightFactorizerFactor_le_right`, `Subgroup.leftFactorizerFactor_le_factorizer`,
  `Subgroup.rightFactorizerFactor_le_factorizer`, `Subgroup.factorizer_comm`,
  `Subgroup.leftFactorizerFactor_swap`, `Subgroup.rightFactorizerFactor_swap`,
  `Subgroup.factorizer_mono`, `Subgroup.leftFactorizerFactor_mono`,
  `Subgroup.rightFactorizerFactor_mono`, `Subgroup.leftFactorizerFactor_inf_rightFactorizerFactor`,
  `Subgroup.sup_factorizer_left`, `Subgroup.sup_factorizer_right`, `Subgroup.factorizer_idem`,
  `Subgroup.coe_factorizer_of_normal`, `Subgroup.coe_leftFactorizerFactor_of_normal`,
  `Subgroup.coe_rightFactorizerFactor_of_normal`.
- **Wielandt triple factorization**:
  `Subgroup.factorizer_eq_leftFactorizerFactor_sup`,
  `Subgroup.factorizer_eq_rightFactorizerFactor_sup`,
  `Subgroup.isLocalFactorization_leftFactorizerFactor_normal`,
  `Subgroup.isLocalFactorization_rightFactorizerFactor_normal`,
  `Subgroup.IsFactorization.coe_le_mul_factorizerFactors`,
  `Subgroup.IsFactorization.isLocalFactorization_factorizer`,
  `Subgroup.IsFactorization.coe_factorizer_eq_mul_factorizerFactors`,
  `Subgroup.IsFactorization.factorizer_eq_sup_factorizerFactors`,
  `Subgroup.IsComplement'.isLocalFactorization_factorizer`,
  `Subgroup.IsComplement'.isLocalComplement_factorizer`.
- **Characterization of factorized normal subgroups**:
  `Subgroup.IsFactorization.factorizer_eq_self_iff`,
  `Subgroup.IsComplement'.factorizer_eq_self_iff`,
  `Subgroup.IsComplement'.isLocalComplement_inf_of_factorizer_eq_self`,
  `Subgroup.IsComplement'.factorizer_eq_self_iff_isLocalComplement_and_commute`.
- **Normal core, normal closure, and subfactor reductions**:
  `Subgroup.IsFactorization.mem_normalCore_left_iff`,
  `Subgroup.IsFactorization.mem_normalCore_right_iff`,
  `Subgroup.IsFactorization.normalCore_left_eq_iInf_conj`,
  `Subgroup.IsFactorization.normalCore_right_eq_iInf_conj`,
  `Subgroup.IsFactorization.normalClosure_left_eq_iSup_conj`,
  `Subgroup.IsFactorization.normalClosure_right_eq_iSup_conj`,
  `Subgroup.IsFactorization.normalClosure_left_eq_sup_commutator`,
  `Subgroup.IsFactorization.normalClosure_right_eq_sup_commutator`,
  `Subgroup.IsFactorization.isLocalFactorization_of_le_left`,
  `Subgroup.IsFactorization.isLocalFactorization_of_le_right`.
- **Domain-authentic witnesses**:
  `AddSubgroup.int_zmultiples_two_three_factorizer_witness`,
  `Subgroup.dihedralGroup_four_factorizer_witness`.
-/

public section

open scoped Pointwise commutatorElement

namespace Subgroup

/-! ### 1. Factorizer and Canonical Factor Projections -/

section DefsAndLattice

variable {G : Type*} [Group G]

/-- Wielandt's *factorizer* `(A ⊔ N) ⊓ (B ⊔ N)` of a subgroup `N` with respect to `(A, B)`. -/
@[to_additive
  /-- Wielandt's *factorizer* `(A ⊔ N) ⊓ (B ⊔ N)` of an additive subgroup `N` with respect to
  `(A, B)`. -/]
def factorizer (A B N : Subgroup G) : Subgroup G :=
  (A ⊔ N) ⊓ (B ⊔ N)

/-- Canonical left factorizer projection `A ⊓ (B ⊔ N)` ($A^*$) associated to `(A, B, N)`. -/
@[to_additive
  /-- Canonical left factorizer projection `A ⊓ (B ⊔ N)` ($A^*$) associated to additive subgroups
  `(A, B, N)`. -/]
def leftFactorizerFactor (A B N : Subgroup G) : Subgroup G :=
  A ⊓ (B ⊔ N)

/-- Canonical right factorizer projection `B ⊓ (A ⊔ N)` ($B^*$) associated to `(A, B, N)`. -/
@[to_additive
  /-- Canonical right factorizer projection `B ⊓ (A ⊔ N)` ($B^*$) associated to additive subgroups
  `(A, B, N)`. -/]
def rightFactorizerFactor (A B N : Subgroup G) : Subgroup G :=
  B ⊓ (A ⊔ N)

/-- Defining lattice formula `(A ⊔ N) ⊓ (B ⊔ N)` for `Subgroup.factorizer`. -/
@[to_additive /-- Defining lattice formula `(A ⊔ N) ⊓ (B ⊔ N)` for `AddSubgroup.factorizer`. -/]
theorem factorizer_def (A B N : Subgroup G) :
    factorizer A B N = (A ⊔ N) ⊓ (B ⊔ N) := by
  rw [factorizer]

/-- Defining lattice formula `A ⊓ (B ⊔ N)` for `Subgroup.leftFactorizerFactor`. -/
@[to_additive
  /-- Defining lattice formula `A ⊓ (B ⊔ N)` for `AddSubgroup.leftFactorizerFactor`. -/]
theorem leftFactorizerFactor_def (A B N : Subgroup G) :
    leftFactorizerFactor A B N = A ⊓ (B ⊔ N) := by
  rw [leftFactorizerFactor]

/-- Defining lattice formula `B ⊓ (A ⊔ N)` for `Subgroup.rightFactorizerFactor`. -/
@[to_additive
  /-- Defining lattice formula `B ⊓ (A ⊔ N)` for `AddSubgroup.rightFactorizerFactor`. -/]
theorem rightFactorizerFactor_def (A B N : Subgroup G) :
    rightFactorizerFactor A B N = B ⊓ (A ⊔ N) := by
  rw [rightFactorizerFactor]

@[to_additive (attr := simp, grind =)]
theorem mem_factorizer_iff {A B N : Subgroup G} {x : G} :
    x ∈ factorizer A B N ↔ x ∈ A ⊔ N ∧ x ∈ B ⊔ N := by
  rw [factorizer_def, mem_inf]

@[to_additive (attr := simp, grind =)]
theorem mem_leftFactorizerFactor_iff {A B N : Subgroup G} {x : G} :
    x ∈ leftFactorizerFactor A B N ↔ x ∈ A ∧ x ∈ B ⊔ N := by
  rw [leftFactorizerFactor_def, mem_inf]

@[to_additive (attr := simp, grind =)]
theorem mem_rightFactorizerFactor_iff {A B N : Subgroup G} {x : G} :
    x ∈ rightFactorizerFactor A B N ↔ x ∈ B ∧ x ∈ A ⊔ N := by
  rw [rightFactorizerFactor_def, mem_inf]

/-- Every subgroup `N` is contained in its factorizer `factorizer A B N`. -/
@[to_additive /-- Every additive subgroup `N` is contained in `factorizer A B N`. -/]
theorem le_factorizer (A B N : Subgroup G) : N ≤ factorizer A B N := by
  rw [factorizer_def]
  exact le_inf le_sup_right le_sup_right

/-- The intersection `A ⊓ B` is unconditionally contained in `factorizer A B N`. -/
@[to_additive /-- The intersection `A ⊓ B` is unconditionally contained in `factorizer A B N`. -/]
theorem inf_le_factorizer (A B N : Subgroup G) : A ⊓ B ≤ factorizer A B N := by
  rw [factorizer_def]
  exact le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)

/-- `factorizer A B N` is contained in `A ⊔ N`. -/
@[to_additive /-- `factorizer A B N` is contained in `A ⊔ N`. -/]
theorem factorizer_le_sup_left (A B N : Subgroup G) : factorizer A B N ≤ A ⊔ N := by
  rw [factorizer_def]
  exact inf_le_left

/-- `factorizer A B N` is contained in `B ⊔ N`. -/
@[to_additive /-- `factorizer A B N` is contained in `B ⊔ N`. -/]
theorem factorizer_le_sup_right (A B N : Subgroup G) : factorizer A B N ≤ B ⊔ N := by
  rw [factorizer_def]
  exact inf_le_right

/-- The left factorizer projection `leftFactorizerFactor A B N` lies in `A`. -/
@[to_additive /-- The left factorizer projection `leftFactorizerFactor A B N` lies in `A`. -/]
theorem leftFactorizerFactor_le_left (A B N : Subgroup G) : leftFactorizerFactor A B N ≤ A := by
  rw [leftFactorizerFactor_def]
  exact inf_le_left

/-- The left factorizer projection `leftFactorizerFactor A B N` lies in `B ⊔ N`. -/
@[to_additive /-- The left factorizer projection `leftFactorizerFactor A B N` lies in `B ⊔ N`. -/]
theorem leftFactorizerFactor_le_sup_right (A B N : Subgroup G) :
    leftFactorizerFactor A B N ≤ B ⊔ N := by
  rw [leftFactorizerFactor_def]
  exact inf_le_right

/-- The right factorizer projection `rightFactorizerFactor A B N` lies in `B`. -/
@[to_additive /-- The right factorizer projection `rightFactorizerFactor A B N` lies in `B`. -/]
theorem rightFactorizerFactor_le_right (A B N : Subgroup G) : rightFactorizerFactor A B N ≤ B := by
  rw [rightFactorizerFactor_def]
  exact inf_le_left

/-- The right factorizer projection `rightFactorizerFactor A B N` lies in `A ⊔ N`. -/
@[to_additive /-- The right factorizer projection `rightFactorizerFactor A B N` lies in `A ⊔ N`. -/]
theorem rightFactorizerFactor_le_sup_left (A B N : Subgroup G) :
    rightFactorizerFactor A B N ≤ A ⊔ N := by
  rw [rightFactorizerFactor_def]
  exact inf_le_right

/-- The left factorizer projection lies inside `factorizer A B N`. -/
@[to_additive /-- The left factorizer projection lies inside `factorizer A B N`. -/]
theorem leftFactorizerFactor_le_factorizer (A B N : Subgroup G) :
    leftFactorizerFactor A B N ≤ factorizer A B N := by
  rw [factorizer_def]
  exact le_inf ((leftFactorizerFactor_le_left A B N).trans le_sup_left)
    (leftFactorizerFactor_le_sup_right A B N)

/-- The right factorizer projection lies inside `factorizer A B N`. -/
@[to_additive /-- The right factorizer projection lies inside `factorizer A B N`. -/]
theorem rightFactorizerFactor_le_factorizer (A B N : Subgroup G) :
    rightFactorizerFactor A B N ≤ factorizer A B N := by
  rw [factorizer_def]
  exact le_inf (rightFactorizerFactor_le_sup_left A B N)
    ((rightFactorizerFactor_le_right A B N).trans le_sup_left)

/-- `A ⊓ B` is contained in `leftFactorizerFactor A B N`. -/
@[to_additive /-- `A ⊓ B` is contained in `leftFactorizerFactor A B N`. -/]
theorem inf_le_leftFactorizerFactor (A B N : Subgroup G) : A ⊓ B ≤ leftFactorizerFactor A B N := by
  rw [leftFactorizerFactor_def]
  exact le_inf inf_le_left (inf_le_right.trans le_sup_left)

/-- `A ⊓ B` is contained in `rightFactorizerFactor A B N`. -/
@[to_additive /-- `A ⊓ B` is contained in `rightFactorizerFactor A B N`. -/]
theorem inf_le_rightFactorizerFactor (A B N : Subgroup G) :
    A ⊓ B ≤ rightFactorizerFactor A B N := by
  rw [rightFactorizerFactor_def]
  exact le_inf inf_le_right (inf_le_left.trans le_sup_left)

/-- Intersecting `A` with `factorizer A B N` recovers `leftFactorizerFactor A B N`. -/
@[to_additive
  /-- Intersecting `A` with `factorizer A B N` recovers `leftFactorizerFactor A B N`. -/]
theorem inf_factorizer_left (A B N : Subgroup G) :
    A ⊓ factorizer A B N = leftFactorizerFactor A B N := by
  rw [factorizer_def, leftFactorizerFactor_def, ← inf_assoc,
    inf_eq_left.mpr (le_sup_left : A ≤ A ⊔ N)]

/-- Intersecting `B` with `factorizer A B N` recovers `rightFactorizerFactor A B N`. -/
@[to_additive
  /-- Intersecting `B` with `factorizer A B N` recovers `rightFactorizerFactor A B N`. -/]
theorem inf_factorizer_right (A B N : Subgroup G) :
    B ⊓ factorizer A B N = rightFactorizerFactor A B N := by
  rw [factorizer_def, rightFactorizerFactor_def, inf_comm (A ⊔ N), ← inf_assoc,
    inf_eq_left.mpr (le_sup_left : B ≤ B ⊔ N)]

/-- Symmetry of the factorizer in the two factor subgroups: $X_{A, B}(N) = X_{B, A}(N)$. -/
@[to_additive /-- Symmetry of the additive factorizer in the two factor subgroups. -/]
theorem factorizer_comm (A B N : Subgroup G) : factorizer A B N = factorizer B A N := by
  rw [factorizer_def, factorizer_def, inf_comm]

/-- Swapping `A` and `B` exchanges `leftFactorizerFactor` with `rightFactorizerFactor`. -/
@[to_additive
  /-- Swapping `A` and `B` exchanges `leftFactorizerFactor` with `rightFactorizerFactor`. -/]
theorem leftFactorizerFactor_swap (A B N : Subgroup G) :
    leftFactorizerFactor B A N = rightFactorizerFactor A B N := by
  rw [leftFactorizerFactor_def, rightFactorizerFactor_def]

/-- Swapping `A` and `B` exchanges `rightFactorizerFactor` with `leftFactorizerFactor`. -/
@[to_additive
  /-- Swapping `A` and `B` exchanges `rightFactorizerFactor` with `leftFactorizerFactor`. -/]
theorem rightFactorizerFactor_swap (A B N : Subgroup G) :
    rightFactorizerFactor B A N = leftFactorizerFactor A B N := by
  rw [rightFactorizerFactor_def, leftFactorizerFactor_def]

/-- Joint monotonicity of `factorizer` in all three subgroup arguments. -/
@[to_additive (attr := gcongr)
  /-- Joint monotonicity of `AddSubgroup.factorizer` in all three subgroup arguments. -/]
theorem factorizer_mono {A₁ A₂ B₁ B₂ N₁ N₂ : Subgroup G}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) :
    factorizer A₁ B₁ N₁ ≤ factorizer A₂ B₂ N₂ := by
  rw [factorizer_def, factorizer_def]
  exact inf_le_inf (sup_le_sup hA hN) (sup_le_sup hB hN)

/-- Monotonicity of `factorizer A B` in the target subgroup `N`. -/
@[to_additive /-- Monotonicity of `AddSubgroup.factorizer A B` in the target subgroup `N`. -/]
theorem factorizer_mono_right {A B N₁ N₂ : Subgroup G} (hN : N₁ ≤ N₂) :
    factorizer A B N₁ ≤ factorizer A B N₂ :=
  factorizer_mono le_rfl le_rfl hN

/-- Joint monotonicity of `leftFactorizerFactor` in all three subgroup arguments. -/
@[to_additive (attr := gcongr)
  /-- Joint monotonicity of `AddSubgroup.leftFactorizerFactor` in all three subgroup arguments. -/]
theorem leftFactorizerFactor_mono {A₁ A₂ B₁ B₂ N₁ N₂ : Subgroup G}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) :
    leftFactorizerFactor A₁ B₁ N₁ ≤ leftFactorizerFactor A₂ B₂ N₂ := by
  rw [leftFactorizerFactor_def, leftFactorizerFactor_def]
  exact inf_le_inf hA (sup_le_sup hB hN)

/-- Joint monotonicity of `rightFactorizerFactor` in all three subgroup arguments. -/
@[to_additive (attr := gcongr)
  /-- Joint monotonicity of `AddSubgroup.rightFactorizerFactor` in all three subgroup arguments. -/]
theorem rightFactorizerFactor_mono {A₁ A₂ B₁ B₂ N₁ N₂ : Subgroup G}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) :
    rightFactorizerFactor A₁ B₁ N₁ ≤ rightFactorizerFactor A₂ B₂ N₂ := by
  rw [rightFactorizerFactor_def, rightFactorizerFactor_def]
  exact inf_le_inf hB (sup_le_sup hA hN)

@[to_additive (attr := simp)]
theorem factorizer_top_right (A B : Subgroup G) : factorizer A B ⊤ = ⊤ := by
  simp [factorizer_def]

@[to_additive (attr := simp)]
theorem factorizer_bot_right (A B : Subgroup G) : factorizer A B ⊥ = A ⊓ B := by
  simp [factorizer_def]

@[to_additive (attr := simp)]
theorem factorizer_top_left (B N : Subgroup G) : factorizer ⊤ B N = B ⊔ N := by
  simp [factorizer_def]

@[to_additive (attr := simp)]
theorem factorizer_right_top (A N : Subgroup G) : factorizer A ⊤ N = A ⊔ N := by
  simp [factorizer_def]

@[to_additive (attr := simp)]
theorem factorizer_left_self (A B : Subgroup G) : factorizer A B A = A := by
  rw [factorizer_def, sup_idem, inf_eq_left]
  exact le_sup_right

@[to_additive (attr := simp)]
theorem factorizer_right_self (A B : Subgroup G) : factorizer A B B = B := by
  rw [factorizer_def, sup_idem, inf_eq_right]
  exact le_sup_right

@[to_additive (attr := simp)]
theorem factorizer_self (A N : Subgroup G) : factorizer A A N = A ⊔ N := by
  rw [factorizer_def, inf_idem]

@[to_additive (attr := simp)]
theorem leftFactorizerFactor_top_right (A B : Subgroup G) : leftFactorizerFactor A B ⊤ = A := by
  simp [leftFactorizerFactor_def]

@[to_additive (attr := simp)]
theorem rightFactorizerFactor_top_right (A B : Subgroup G) : rightFactorizerFactor A B ⊤ = B := by
  simp [rightFactorizerFactor_def]

@[to_additive (attr := simp)]
theorem leftFactorizerFactor_bot_right (A B : Subgroup G) :
    leftFactorizerFactor A B ⊥ = A ⊓ B := by
  simp [leftFactorizerFactor_def]

@[to_additive (attr := simp)]
theorem rightFactorizerFactor_bot_right (A B : Subgroup G) :
    rightFactorizerFactor A B ⊥ = B ⊓ A := by
  simp [rightFactorizerFactor_def]

/-- Unconditional intersection identity for canonical factorizer projections:
$A^* \cap B^* = A \cap B$. -/
@[to_additive (attr := simp, grind =)
  /-- Unconditional intersection identity for additive canonical factorizer projections:
  $A^* \cap B^* = A \cap B$. -/]
theorem leftFactorizerFactor_inf_rightFactorizerFactor (A B N : Subgroup G) :
    leftFactorizerFactor A B N ⊓ rightFactorizerFactor A B N = A ⊓ B :=
  le_antisymm
    (inf_le_inf (leftFactorizerFactor_le_left A B N) (rightFactorizerFactor_le_right A B N))
    (le_inf (inf_le_leftFactorizerFactor A B N) (inf_le_rightFactorizerFactor A B N))

/-- Joining `A` with `factorizer A B N` recovers `A ⊔ N` unconditionally. -/
@[to_additive (attr := simp)
  /-- Joining `A` with `factorizer A B N` recovers `A ⊔ N` unconditionally. -/]
theorem sup_factorizer_left (A B N : Subgroup G) :
    A ⊔ factorizer A B N = A ⊔ N :=
  le_antisymm (sup_le le_sup_left (factorizer_le_sup_left A B N))
    (sup_le_sup_left (le_factorizer A B N) A)

/-- Joining `B` with `factorizer A B N` recovers `B ⊔ N` unconditionally. -/
@[to_additive (attr := simp)
  /-- Joining `B` with `factorizer A B N` recovers `B ⊔ N` unconditionally. -/]
theorem sup_factorizer_right (A B N : Subgroup G) :
    B ⊔ factorizer A B N = B ⊔ N :=
  le_antisymm (sup_le le_sup_left (factorizer_le_sup_right A B N))
    (sup_le_sup_left (le_factorizer A B N) B)

/-- Unconditional idempotence of the factorizer operator: $X_{A, B}(X_{A, B}(N)) = X_{A, B}(N)$. -/
@[to_additive (attr := simp)
  /-- Unconditional idempotence of the additive factorizer operator:
  $X_{A, B}(X_{A, B}(N)) = X_{A, B}(N)$. -/]
theorem factorizer_idem (A B N : Subgroup G) :
    factorizer A B (factorizer A B N) = factorizer A B N := by
  rw [factorizer_def, sup_factorizer_left, sup_factorizer_right, ← factorizer_def]

/-- When `N ◁ G`, the carrier of `factorizer A B N` is `(A * N) ∩ (B * N)`. -/
@[to_additive
  /-- When `N` is normal in `G`, the carrier of `factorizer A B N` is `(A + N) ∩ (B + N)`. -/]
theorem coe_factorizer_of_normal (A B N : Subgroup G) [N.Normal] :
    (factorizer A B N : Set G) = ((A : Set G) * (N : Set G)) ∩ ((B : Set G) * (N : Set G)) := by
  rw [factorizer_def, coe_inf, mul_normal, mul_normal]

/-- When `N ◁ G`, the carrier of `leftFactorizerFactor A B N` is `A ∩ (B * N)`. -/
@[to_additive
  /-- When `N` is normal in `G`, the carrier of `leftFactorizerFactor A B N` is `A ∩ (B + N)`. -/]
theorem coe_leftFactorizerFactor_of_normal (A B N : Subgroup G) [N.Normal] :
    (leftFactorizerFactor A B N : Set G) = (A : Set G) ∩ ((B : Set G) * (N : Set G)) := by
  rw [leftFactorizerFactor_def, coe_inf, mul_normal]

/-- When `N ◁ G`, the carrier of `rightFactorizerFactor A B N` is `B ∩ (A * N)`. -/
@[to_additive
  /-- When `N` is normal in `G`, the carrier of `rightFactorizerFactor A B N` is `B ∩ (A + N)`. -/]
theorem coe_rightFactorizerFactor_of_normal (A B N : Subgroup G) [N.Normal] :
    (rightFactorizerFactor A B N : Set G) = (B : Set G) ∩ ((A : Set G) * (N : Set G)) := by
  rw [rightFactorizerFactor_def, coe_inf, mul_normal]

end DefsAndLattice

/-! ### 2. Wielandt Triple Factorization -/

section WielandtTriple

variable {G : Type*} [Group G]

/-- Modular join decomposition (left): for any normal subgroup `N ◁ G` (without assuming `G = A B`),
`factorizer A B N = leftFactorizerFactor A B N ⊔ N`. -/
@[to_additive
  /-- Modular join decomposition (left): for any normal additive subgroup `N`,
  `factorizer A B N = leftFactorizerFactor A B N ⊔ N`. -/]
theorem factorizer_eq_leftFactorizerFactor_sup (A B N : Subgroup G) [N.Normal] :
    factorizer A B N = leftFactorizerFactor A B N ⊔ N := by
  have hmod := inf_sup_assoc_of_le (H := A) (K := B ⊔ N) (N := N)
    (mul_normal A N) le_sup_right
  rw [factorizer_def, leftFactorizerFactor_def, inf_comm (A ⊔ N), ← hmod, inf_comm (B ⊔ N)]

/-- Modular join decomposition (right): for any normal subgroup `N ◁ G` (without assuming
`G = A B`), `factorizer A B N = rightFactorizerFactor A B N ⊔ N`. -/
@[to_additive
  /-- Modular join decomposition (right): for any normal additive subgroup `N`,
  `factorizer A B N = rightFactorizerFactor A B N ⊔ N`. -/]
theorem factorizer_eq_rightFactorizerFactor_sup (A B N : Subgroup G) [N.Normal] :
    factorizer A B N = rightFactorizerFactor A B N ⊔ N := by
  rw [factorizer_comm, factorizer_eq_leftFactorizerFactor_sup, leftFactorizerFactor_swap]

/-- Modular local factorization (left): for every normal subgroup `N ◁ G`, `(A^*, N)` locally
factorizes `factorizer A B N` ($X_{A, B}(N) = A^* N$). -/
@[to_additive
  /-- Modular local factorization (left): for every normal additive subgroup `N`, `(A^*, N)` locally
  factorizes `factorizer A B N` ($X_{A, B}(N) = A^* + N$). -/]
theorem isLocalFactorization_leftFactorizerFactor_normal (A B N : Subgroup G) [N.Normal] :
    (leftFactorizerFactor A B N).IsLocalFactorization N (factorizer A B N) :=
  isLocalFactorization_iff.mpr
    ⟨leftFactorizerFactor_le_factorizer A B N, le_factorizer A B N, by
      rw [← mul_normal, ← factorizer_eq_leftFactorizerFactor_sup]⟩

/-- Modular local factorization (right): for every normal subgroup `N ◁ G`, `(B^*, N)` locally
factorizes `factorizer A B N` ($X_{A, B}(N) = B^* N$). -/
@[to_additive
  /-- Modular local factorization (right): for every normal additive subgroup `N`, `(B^*, N)`
  locally factorizes `factorizer A B N` ($X_{A, B}(N) = B^* + N$). -/]
theorem isLocalFactorization_rightFactorizerFactor_normal (A B N : Subgroup G) [N.Normal] :
    (rightFactorizerFactor A B N).IsLocalFactorization N (factorizer A B N) := by
  rw [factorizer_comm, ← leftFactorizerFactor_swap]
  exact isLocalFactorization_leftFactorizerFactor_normal B A N

/-- In any factorized group `G = A B`, every subgroup `N ≤ G` satisfies $N \subseteq A^* B^*$. -/
@[to_additive
  /-- In any factorized additive group `G = A + B`, every additive subgroup `N ≤ G` satisfies
  $N \subseteq A^* + B^*$. -/]
theorem IsFactorization.coe_le_mul_factorizerFactors {A B N : Subgroup G}
    (h : A.IsFactorization B) :
    (N : Set G) ⊆
      (leftFactorizerFactor A B N : Set G) * (rightFactorizerFactor A B N : Set G) := by
  intro n hn
  obtain ⟨a, ha, b, hb, hab⟩ := h.exists_mul_eq n
  have ha' : a ∈ leftFactorizerFactor A B N := by
    rw [mem_leftFactorizerFactor_iff]
    refine ⟨ha, ?_⟩
    rw [eq_mul_inv_of_mul_eq hab]
    exact (B ⊔ N).mul_mem (mem_sup_right hn) (mem_sup_left (B.inv_mem hb))
  have hb' : b ∈ rightFactorizerFactor A B N := by
    rw [mem_rightFactorizerFactor_iff]
    refine ⟨hb, ?_⟩
    rw [eq_inv_mul_of_mul_eq hab]
    exact (A ⊔ N).mul_mem (mem_sup_left (A.inv_mem ha)) (mem_sup_right hn)
  exact ⟨a, ha', b, hb', hab⟩

/-- **Wielandt's triple factorization**: if `G = A B` and `N ◁ G`, then the canonical factor
projections `A^* = leftFactorizerFactor A B N` and `B^* = rightFactorizerFactor A B N` locally
factorize `factorizer A B N`, so $X_{A, B}(N) = A^* B^* = A^* N = B^* N$. -/
@[to_additive
  /-- **Wielandt's triple factorization (additive)**: if `G = A + B` and `N` is normal in `G`, then
  `leftFactorizerFactor A B N` and `rightFactorizerFactor A B N` locally factorize
  `factorizer A B N`, so $X_{A, B}(N) = A^* + B^* = A^* + N = B^* + N$. -/]
theorem IsFactorization.isLocalFactorization_factorizer {A B N : Subgroup G} [N.Normal]
    (h : A.IsFactorization B) :
    (leftFactorizerFactor A B N).IsLocalFactorization
      (rightFactorizerFactor A B N) (factorizer A B N) := by
  refine isLocalFactorization_iff.mpr
    ⟨leftFactorizerFactor_le_factorizer A B N, rightFactorizerFactor_le_factorizer A B N,
      Set.Subset.antisymm
        (mul_subset (leftFactorizerFactor_le_factorizer A B N)
          (rightFactorizerFactor_le_factorizer A B N)) ?_⟩
  calc (factorizer A B N : Set G)
      = (leftFactorizerFactor A B N : Set G) * (N : Set G) :=
          (isLocalFactorization_leftFactorizerFactor_normal A B N).mul_eq_coe.symm
    _ ⊆ (leftFactorizerFactor A B N : Set G) *
          ((leftFactorizerFactor A B N : Set G) * (rightFactorizerFactor A B N : Set G)) :=
          Set.mul_subset_mul_left h.coe_le_mul_factorizerFactors
    _ = ((leftFactorizerFactor A B N : Set G) * (leftFactorizerFactor A B N : Set G)) *
          (rightFactorizerFactor A B N : Set G) :=
          (mul_assoc _ _ _).symm
    _ = (leftFactorizerFactor A B N : Set G) * (rightFactorizerFactor A B N : Set G) := by
          rw [coe_mul_coe]

/-- Pointwise carrier equality $X_{A, B}(N) = A^* B^*$ from Wielandt's triple factorization. -/
@[to_additive
  /-- Pointwise carrier equality $X_{A, B}(N) = A^* + B^*$ from Wielandt's triple factorization. -/]
theorem IsFactorization.coe_factorizer_eq_mul_factorizerFactors {A B N : Subgroup G} [N.Normal]
    (h : A.IsFactorization B) :
    (factorizer A B N : Set G) =
      (leftFactorizerFactor A B N : Set G) * (rightFactorizerFactor A B N : Set G) :=
  h.isLocalFactorization_factorizer.mul_eq_coe.symm

/-- Subgroup join identity $X_{A, B}(N) = A^* \sqcup B^*$ from Wielandt's triple factorization. -/
@[to_additive
  /-- Subgroup join identity $X_{A, B}(N) = A^* \sqcup B^*$ from Wielandt's triple
  factorization. -/]
theorem IsFactorization.factorizer_eq_sup_factorizerFactors {A B N : Subgroup G} [N.Normal]
    (h : A.IsFactorization B) :
    factorizer A B N = leftFactorizerFactor A B N ⊔ rightFactorizerFactor A B N :=
  h.isLocalFactorization_factorizer.sup_eq.symm

/-- For an exact global complement pair `A.IsComplement' B` and `N ◁ G`, `(A^*, B^*)` locally
factorizes `factorizer A B N`. -/
@[to_additive
  /-- For an exact additive complement pair `A.IsComplement' B` and normal `N`, `(A^*, B^*)` locally
  factorizes `factorizer A B N`. -/]
theorem IsComplement'.isLocalFactorization_factorizer {A B N : Subgroup G} [N.Normal]
    (h : A.IsComplement' B) :
    (leftFactorizerFactor A B N).IsLocalFactorization
      (rightFactorizerFactor A B N) (factorizer A B N) :=
  h.isFactorization.isLocalFactorization_factorizer

/-- **Exact Wielandt decomposition**: when `A.IsComplement' B` and `N ◁ G`, the canonical factor
projections `A^*` and `B^*` form an exact local complement pair in `factorizer A B N`. -/
theorem IsComplement'.isLocalComplement_factorizer {A B N : Subgroup G} [N.Normal]
    (h : A.IsComplement' B) :
    (leftFactorizerFactor A B N).IsLocalComplement
      (rightFactorizerFactor A B N) (factorizer A B N) :=
  isLocalComplement_iff.mpr
    ⟨by rw [leftFactorizerFactor_inf_rightFactorizerFactor]; exact disjoint_iff.mp h.disjoint,
      h.isFactorization.isLocalFactorization_factorizer.sup_eq⟩

end WielandtTriple

/-! ### 3. Sharp Characterization of Factorized Normal Subgroups -/

section FactorizerEqSelf

variable {G : Type*} [Group G]

/-- **Characterization of factorized normal subgroups**: when `G = A B` and `N ◁ G`, the factorizer
stabilizes `N` (`factorizer A B N = N`) if and only if `(A ⊓ N, B ⊓ N)` locally factorizes `N` and
`A ⊓ B ≤ N`. -/
@[to_additive
  /-- **Characterization of factorized normal additive subgroups**: when `G = A + B` and `N` is
  normal in `G`, `factorizer A B N = N` holds if and only if `(A ⊓ N, B ⊓ N)` locally factorizes `N`
  and `A ⊓ B ≤ N`. -/]
theorem IsFactorization.factorizer_eq_self_iff {A B N : Subgroup G} [N.Normal]
    (h : A.IsFactorization B) :
    factorizer A B N = N ↔ (A ⊓ N).IsLocalFactorization (B ⊓ N) N ∧ A ⊓ B ≤ N := by
  refine ⟨fun hX ↦ ?_, fun ⟨hN, hAB⟩ ↦ ?_⟩
  · have hA : leftFactorizerFactor A B N = A ⊓ N := by
      rw [← inf_factorizer_left, hX]
    have hB : rightFactorizerFactor A B N = B ⊓ N := by
      rw [← inf_factorizer_right, hX]
    have hloc := h.isLocalFactorization_factorizer (N := N)
    rw [hA, hB, hX] at hloc
    exact ⟨hloc, hX ▸ inf_le_factorizer A B N⟩
  · refine le_antisymm ?_ (le_factorizer A B N)
    rw [factorizer_eq_leftFactorizerFactor_sup]
    refine sup_le (fun x hx ↦ ?_) le_rfl
    obtain ⟨hxA, hxBN⟩ := mem_leftFactorizerFactor_iff.mp hx
    have hxmul : x ∈ (B : Set G) * (N : Set G) := by rwa [← mul_normal]
    obtain ⟨b, hb, n, hn, rfl⟩ := Set.mem_mul.mp hxmul
    obtain ⟨nB, hnB, nA, hnA, rfl⟩ := hN.symm.exists_mul_eq hn
    have hmemAB : (b * (nB * nA)) * nA⁻¹ ∈ A ⊓ B := by
      refine ⟨A.mul_mem hxA (A.inv_mem hnA.1), ?_⟩
      have heq : (b * (nB * nA)) * nA⁻¹ = b * nB := by simp [mul_assoc]
      exact heq ▸ B.mul_mem hb hnB.1
    simpa [mul_assoc] using N.mul_mem (hAB hmemAB) hnA.2

/-- **Exact-factorization fixed-point criterion**: when `A.IsComplement' B` (`G = A B` with
`A ⊓ B = ⊥`) and `N ◁ G`, `factorizer A B N = N` holds if and only if `(A ⊓ N, B ⊓ N)` locally
factorizes `N`. -/
@[to_additive
  /-- **Exact-factorization fixed-point criterion (additive)**: when `A.IsComplement' B` and `N` is
  normal in `G`, `factorizer A B N = N` holds if and only if `(A ⊓ N, B ⊓ N)` locally factorizes
  `N`. -/]
theorem IsComplement'.factorizer_eq_self_iff {A B N : Subgroup G} [N.Normal]
    (h : A.IsComplement' B) :
    factorizer A B N = N ↔ (A ⊓ N).IsLocalFactorization (B ⊓ N) N := by
  obtain ⟨hf, hd⟩ := isComplement'_iff_isFactorization_and_disjoint.mp h
  rw [hf.factorizer_eq_self_iff, and_iff_left]
  exact (disjoint_iff.mp hd).trans_le bot_le

/-- When `A.IsComplement' B`, `N ◁ G`, and `factorizer A B N = N`, the traces `A ⊓ N` and `B ⊓ N`
form a local complement pair inside `N`. -/
theorem IsComplement'.isLocalComplement_inf_of_factorizer_eq_self {A B N : Subgroup G}
    [N.Normal] (h : A.IsComplement' B) (hN : factorizer A B N = N) :
    (A ⊓ N).IsLocalComplement (B ⊓ N) N := by
  have hloc := (h.factorizer_eq_self_iff (N := N)).mp hN
  exact isLocalComplement_iff.mpr
    ⟨disjoint_iff.mp (h.disjoint.mono inf_le_left inf_le_left), hloc.sup_eq⟩

/-- When `A.IsComplement' B` and `N ◁ G`, `factorizer A B N = N` holds if and only if
`(A ⊓ N).IsLocalComplement (B ⊓ N) N` and `A ⊓ N` commutes setwise with `B ⊓ N`. -/
theorem IsComplement'.factorizer_eq_self_iff_isLocalComplement_and_commute {A B N : Subgroup G}
    [N.Normal] (h : A.IsComplement' B) :
    factorizer A B N = N ↔
      (A ⊓ N).IsLocalComplement (B ⊓ N) N ∧
        Commute ((A ⊓ N : Subgroup G) : Set G) ((B ⊓ N : Subgroup G) : Set G) := by
  rw [h.factorizer_eq_self_iff]
  exact ⟨fun hf ↦ ⟨(isLocalComplement_iff_isLocalFactorization_and_disjoint_of_commute
      hf.commute_coe).mpr ⟨hf, h.disjoint.mono inf_le_left inf_le_left⟩, hf.commute_coe⟩,
    fun ⟨hc, hcomm⟩ ↦ hc.isLocalFactorization_of_commute hcomm⟩

end FactorizerEqSelf

/-! ### 4. Normal Core, Normal Closure, and Subfactor Reductions -/

section CoreClosureAndSubfactor

variable {G : Type*} [Group G]

/-- Elementwise normal-core reduction (left): when `G = A B`, an element `x` belongs to
`A.normalCore` if and only if `b * x * b⁻¹ ∈ A` for every `b ∈ B`. -/
@[to_additive
  /-- Elementwise normal-core reduction (left): when `G = A + B`, an element `x` belongs to
  `A.normalCore` if and only if `b + x + -b ∈ A` for every `b ∈ B`. -/]
theorem IsFactorization.mem_normalCore_left_iff {A B : Subgroup G}
    (h : A.IsFactorization B) {x : G} :
    x ∈ A.normalCore ↔ ∀ b ∈ B, b * x * b⁻¹ ∈ A := by
  have hmem : ∀ y : G, y ∈ A.normalCore ↔ ∀ g : G, g * y * g⁻¹ ∈ A := fun y ↦ by
    rw [normalCore_eq_iInf_comap_conj, mem_iInf]
    rfl
  rw [hmem]
  refine ⟨fun hx b _ ↦ hx b, fun hx g ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h.exists_mul_eq g
  have hcalc : (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by simp [mul_assoc]
  rw [hcalc]
  exact A.mul_mem (A.mul_mem ha (hx b hb)) (A.inv_mem ha)

/-- Elementwise normal-core reduction (right): when `G = A B`, an element `x` belongs to
`B.normalCore` if and only if `a * x * a⁻¹ ∈ B` for every `a ∈ A`. -/
@[to_additive
  /-- Elementwise normal-core reduction (right): when `G = A + B`, an element `x` belongs to
  `B.normalCore` if and only if `a + x + -a ∈ B` for every `a ∈ A`. -/]
theorem IsFactorization.mem_normalCore_right_iff {A B : Subgroup G}
    (h : A.IsFactorization B) {x : G} :
    x ∈ B.normalCore ↔ ∀ a ∈ A, a * x * a⁻¹ ∈ B :=
  h.symm.mem_normalCore_left_iff

/-- **Normal core reduction (left)**: if `G = A B`, then the normal core of `A` in `G` is the
intersection of the `B`-conjugates of `A`: $\mathrm{core}_G(A) = \bigcap_{b \in B} b A b^{-1}$. -/
theorem IsFactorization.normalCore_left_eq_iInf_conj {A B : Subgroup G}
    (h : A.IsFactorization B) :
    A.normalCore = ⨅ b : B, MulAut.conj (b : G) • A := by
  ext x
  rw [h.mem_normalCore_left_iff, mem_iInf]
  refine ⟨fun hx b ↦ ?_, fun hx b hb ↦ ?_⟩
  · rw [TauCeti.mem_conj_smul]
    simpa only [inv_inv] using hx (b : G)⁻¹ (B.inv_mem b.2)
  · have hmem := hx ⟨b⁻¹, B.inv_mem hb⟩
    rwa [TauCeti.mem_conj_smul, inv_inv] at hmem

/-- **Normal core reduction (right)**: if `G = A B`, then the normal core of `B` in `G` is the
intersection of the `A`-conjugates of `B`: $\mathrm{core}_G(B) = \bigcap_{a \in A} a B a^{-1}$. -/
theorem IsFactorization.normalCore_right_eq_iInf_conj {A B : Subgroup G}
    (h : A.IsFactorization B) :
    B.normalCore = ⨅ a : A, MulAut.conj (a : G) • B :=
  h.symm.normalCore_left_eq_iInf_conj

private lemma iSup_conj_eq_sup_commutator (A B : Subgroup G) :
    (⨆ b : B, MulAut.conj (b : G) • A) = A ⊔ ⁅A, B⁆ := by
  refine le_antisymm (iSup_le fun b ↦ ?_) (sup_le ?_ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    change MulAut.conj (b : G) a ∈ A ⊔ ⁅A, B⁆
    rw [conj_eq_commutatorElement_mul, ← commutatorElement_inv]
    exact (A ⊔ ⁅A, B⁆).mul_mem
      (mem_sup_right (⁅A, B⁆.inv_mem (commutator_mem_commutator ha b.2)))
      (mem_sup_left ha)
  · calc A = MulAut.conj ((1 : B) : G) • A := by simp
      _ ≤ ⨆ b : B, MulAut.conj (b : G) • A :=
          le_iSup (fun b : B ↦ MulAut.conj (b : G) • A) 1
  · refine commutator_le.mpr fun a ha b hb ↦ ?_
    have haM : a ∈ ⨆ b' : B, MulAut.conj (b' : G) • A :=
      le_iSup (fun b' : B ↦ MulAut.conj (b' : G) • A) 1 (by simpa using ha)
    have hconjM : b * a⁻¹ * b⁻¹ ∈ ⨆ b' : B, MulAut.conj (b' : G) • A :=
      le_iSup (fun b' : B ↦ MulAut.conj (b' : G) • A) ⟨b, hb⟩
        (smul_mem_pointwise_smul a⁻¹ (MulAut.conj b) A (A.inv_mem ha))
    have heq : ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹) := by simp [commutatorElement_def, mul_assoc]
    exact heq ▸ mul_mem haM hconjM

/-- **Normal closure reduction via conjugates (left)**: if `G = A B`, then the normal closure of
`A` in `G` is generated by the `B`-conjugates of `A`:
$A^G = \bigsqcup_{b \in B} b A b^{-1}$. -/
theorem IsFactorization.normalClosure_left_eq_iSup_conj {A B : Subgroup G}
    (h : A.IsFactorization B) :
    normalClosure (A : Set G) = ⨆ b : B, MulAut.conj (b : G) • A := by
  let M : Subgroup G := ⨆ b : B, MulAut.conj (b : G) • A
  have hle_M : ∀ g : G, MulAut.conj g • M ≤ M := fun g ↦ by
    rw [pointwise_smul_subset_iff]
    refine iSup_le fun b ↦ ?_
    rw [← pointwise_smul_subset_iff, ← mul_smul, ← map_mul]
    obtain ⟨b', hb', a', ha', hba⟩ := h.symm.exists_mul_eq (g * b)
    rw [← hba, map_mul, mul_smul, conj_smul_eq_self_of_mem ha']
    exact le_iSup (fun b₀ : B ↦ MulAut.conj (b₀ : G) • A) ⟨b', hb'⟩
  have hM_norm : M.Normal := Normal.of_conjugate_fixed fun g ↦ by
    refine le_antisymm (hle_M g) (subset_pointwise_smul_iff.mpr ?_)
    rw [← map_inv]
    exact hle_M g⁻¹
  refine le_antisymm (@normalClosure_le_normal _ _ (A : Set G) M hM_norm ?_)
    (iSup_le fun b ↦ ?_)
  · intro a ha
    exact le_iSup (fun b : B ↦ MulAut.conj (b : G) • A) 1 (by simpa using ha)
  · calc MulAut.conj (b : G) • A
        ≤ MulAut.conj (b : G) • normalClosure (A : Set G) :=
          pointwise_smul_le_pointwise_smul_iff.mpr le_normalClosure
      _ = normalClosure (A : Set G) := Normal.conj_smul_eq_self (b : G) (normalClosure (A : Set G))

/-- **Normal closure reduction via conjugates (right)**: if `G = A B`, then the normal closure of
`B` in `G` is generated by the `A`-conjugates of `B`:
$B^G = \bigsqcup_{a \in A} a B a^{-1}$. -/
theorem IsFactorization.normalClosure_right_eq_iSup_conj {A B : Subgroup G}
    (h : A.IsFactorization B) :
    normalClosure (B : Set G) = ⨆ a : A, MulAut.conj (a : G) • B :=
  h.symm.normalClosure_left_eq_iSup_conj

/-- **Normal closure commutator formula (left)**: if `G = A B`, then $A^G = A \sqcup [A, B]$. -/
theorem IsFactorization.normalClosure_left_eq_sup_commutator {A B : Subgroup G}
    (h : A.IsFactorization B) :
    normalClosure (A : Set G) = A ⊔ ⁅A, B⁆ :=
  h.normalClosure_left_eq_iSup_conj.trans (iSup_conj_eq_sup_commutator A B)

/-- **Normal closure commutator formula (right)**: if `G = A B`, then $B^G = B \sqcup [A, B]$. -/
theorem IsFactorization.normalClosure_right_eq_sup_commutator {A B : Subgroup G}
    (h : A.IsFactorization B) :
    normalClosure (B : Set G) = B ⊔ ⁅A, B⁆ := by
  rw [h.symm.normalClosure_left_eq_sup_commutator, commutator_comm]

/-- **Subfactor reduction (left)**: if `A₀ ≤ A` satisfies `G = A₀ B`, then `(A₀, A ⊓ B)` locally
factorizes `A` ($A = A_0 (A \cap B)$). -/
@[to_additive
  /-- **Subfactor reduction (left)**: if `A₀ ≤ A` satisfies `G = A₀ + B`, then `(A₀, A ⊓ B)` locally
  factorizes `A` ($A = A_0 + (A \cap B)$). -/]
theorem IsFactorization.isLocalFactorization_of_le_left {A₀ A B : Subgroup G}
    (hA₀ : A₀ ≤ A) (h : A₀.IsFactorization B) :
    A₀.IsLocalFactorization (A ⊓ B) A :=
  h.isLocalFactorization_inf_right hA₀

/-- **Subfactor reduction (right)**: if `B₀ ≤ B` satisfies `G = A B₀`, then `(A ⊓ B, B₀)` locally
factorizes `B` ($B = (A \cap B) B_0$). -/
@[to_additive
  /-- **Subfactor reduction (right)**: if `B₀ ≤ B` satisfies `G = A + B₀`, then `(A ⊓ B, B₀)`
  locally factorizes `B` ($B = (A \cap B) + B_0$). -/]
theorem IsFactorization.isLocalFactorization_of_le_right {A B₀ B : Subgroup G}
    (hB₀ : B₀ ≤ B) (h : A.IsFactorization B₀) :
    (A ⊓ B).IsLocalFactorization B₀ B :=
  inf_comm B A ▸ h.isLocalFactorization_inf_left hB₀

end CoreClosureAndSubfactor

end Subgroup

/-! ### 5. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

namespace AddSubgroup

private lemma zmultiples_two_inf_zmultiples_three :
    zmultiples (2 : ℤ) ⊓ zmultiples (3 : ℤ) = zmultiples (6 : ℤ) := by
  ext n
  simp only [mem_inf, Int.mem_zmultiples_iff]
  omega

/-- Domain-authentic infinite additive witness on `ℤ` (`A = 2ℤ`, `B = 3ℤ`): `G = A + B` holds and
`(A ⊓ ⊥, B ⊓ ⊥)` locally factorizes `⊥`, yet `factorizer A B ⊥ = 6ℤ ≠ ⊥` (witnessing the necessity
of `A ⊓ B ≤ N` in `AddSubgroup.IsFactorization.factorizer_eq_self_iff`), whereas
`factorizer A B (6ℤ) = 6ℤ`. -/
theorem int_zmultiples_two_three_factorizer_witness :
    Nontrivial ℤ ∧
      (zmultiples (2 : ℤ)).IsFactorization (zmultiples (3 : ℤ)) ∧
      (zmultiples (2 : ℤ) ⊓ ⊥).IsLocalFactorization (zmultiples (3 : ℤ) ⊓ ⊥) ⊥ ∧
      factorizer (zmultiples (2 : ℤ)) (zmultiples (3 : ℤ)) ⊥ = zmultiples (6 : ℤ) ∧
      factorizer (zmultiples (2 : ℤ)) (zmultiples (3 : ℤ)) ⊥ ≠ ⊥ ∧
      factorizer (zmultiples (2 : ℤ)) (zmultiples (3 : ℤ)) (zmultiples (6 : ℤ)) =
        zmultiples (6 : ℤ) := by
  have hbot : factorizer (zmultiples (2 : ℤ)) (zmultiples (3 : ℤ)) ⊥ = zmultiples (6 : ℤ) := by
    rw [factorizer_bot_right]
    exact zmultiples_two_inf_zmultiples_three
  have hne : zmultiples (6 : ℤ) ≠ ⊥ := fun heq ↦ by
    have h6 : (6 : ℤ) ∈ (⊥ : AddSubgroup ℤ) := heq ▸ mem_zmultiples (6 : ℤ)
    have h0 : (6 : ℤ) = 0 := mem_bot.mp h6
    omega
  refine ⟨inferInstance, int_zmultiples_two_three_isFactorization_witness.2.1, by simp, hbot,
    hbot.symm ▸ hne, ?_⟩
  rw [← hbot, factorizer_idem]

end AddSubgroup

namespace Subgroup

private def dihedralFourRotations : Subgroup (DihedralGroup 4) where
  carrier := {g | ∃ i : ZMod 4, g = DihedralGroup.r i}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

private def dihedralFourKlein : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by
    rintro _ (rfl | rfl | rfl | rfl) <;> decide

private lemma dihedralFour_inf_eq_zpowers_r_two :
    zpowers (DihedralGroup.r 1 : DihedralGroup 4) ⊓
        closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) =
      zpowers (DihedralGroup.r 2 : DihedralGroup 4) := by
  refine le_antisymm ?_ ?_
  · have hA : zpowers (DihedralGroup.r 1 : DihedralGroup 4) ≤ dihedralFourRotations :=
      zpowers_le.mpr ⟨1, rfl⟩
    have hB : closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) ≤
        dihedralFourKlein := by
      rw [closure_le]
      rintro g (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    intro g ⟨hgA, hgB⟩
    rcases hB hgB with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
    · rcases hA hgA with ⟨i, hi⟩; cases hi
    · rcases hA hgA with ⟨i, hi⟩; cases hi
  · refine le_inf (zpowers_le.mpr ?_) (zpowers_le.mpr (subset_closure (Or.inl rfl)))
    have hsq : (DihedralGroup.r 1 : DihedralGroup 4) ^ (2 : ℕ) = DihedralGroup.r 2 := by decide
    exact hsq ▸ npow_mem_zpowers (DihedralGroup.r 1) 2

/-- Domain-authentic non-abelian multiplicative witness on `DihedralGroup 4` (`A = ⟨r₁⟩`,
`B = ⟨r₂, sr₀⟩`): `G = A B` holds and `(A ⊓ ⊥, B ⊓ ⊥)` locally factorizes `⊥`, yet
`factorizer A B ⊥ = ⟨r₂⟩ ≠ ⊥`, whereas `factorizer A B ⟨r₂⟩ = ⟨r₂⟩`. -/
theorem dihedralGroup_four_factorizer_witness :
    Nontrivial (DihedralGroup 4) ∧
      (zpowers (DihedralGroup.r 1 : DihedralGroup 4)).IsFactorization
        (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))) ∧
      (zpowers (DihedralGroup.r 1 : DihedralGroup 4) ⊓ ⊥).IsLocalFactorization
        (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)) ⊓ ⊥) ⊥ ∧
      factorizer (zpowers (DihedralGroup.r 1 : DihedralGroup 4))
          (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))) ⊥ =
        zpowers (DihedralGroup.r 2 : DihedralGroup 4) ∧
      factorizer (zpowers (DihedralGroup.r 1 : DihedralGroup 4))
          (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))) ⊥ ≠ ⊥ ∧
      factorizer (zpowers (DihedralGroup.r 1 : DihedralGroup 4))
          (closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4)))
          (zpowers (DihedralGroup.r 2 : DihedralGroup 4)) =
        zpowers (DihedralGroup.r 2 : DihedralGroup 4) := by
  let A : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
  let B : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
  have hbot : factorizer A B ⊥ = zpowers (DihedralGroup.r 2) := by
    rw [factorizer_bot_right]
    exact dihedralFour_inf_eq_zpowers_r_two
  have hne : zpowers (DihedralGroup.r 2 : DihedralGroup 4) ≠ ⊥ := fun heq ↦ by
    have hr2 : (DihedralGroup.r 2 : DihedralGroup 4) = 1 :=
      mem_bot.mp (heq ▸ mem_zpowers (DihedralGroup.r 2))
    revert hr2
    decide
  refine ⟨inferInstance, dihedralGroup_four_isFactorization_not_disjoint_witness.2.1, by simp,
    hbot, hbot.symm ▸ hne, ?_⟩
  rw [← hbot, factorizer_idem]

end Subgroup
