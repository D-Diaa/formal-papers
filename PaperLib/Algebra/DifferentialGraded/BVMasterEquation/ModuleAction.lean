/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.LInfinity
public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin

/-!
# BV Master Actions for $L_\infty$-Modules over Lie Algebras

Constructs the Batalin--Vilkovisky action `bvActionLInfinityModule` (`S_{M_\infty}`) for an
`N`-truncated alternating $L_\infty$-module bracket family `T` acting on a finite free
$\mathbb{Z}$-graded cochain complex `M = ⨁_{q ∈ ℤ} ℳ q` over a finite free Lie algebra `L`,
decomposes it into its differential, module-coupling, and Lie-algebra summands (`bvModQ`,
`bvModT`, `bvModL`), proves even parity (`bvActionLInfinityModule_mem_zero`), and establishes all
coordinate and antifield partial-derivative formulas needed for the Classical Master Equation.

## Main declarations

- `DifferentialGraded.matterCoord`, `DifferentialGraded.ghostCoord`,
  `DifferentialGraded.bvGradedField`, `DifferentialGraded.bvGradedAnti`:
  $\mathbb{Z}$-graded Darboux coordinates `φ^i`, `φ_i^*`, `c^a`, `c_a^*` in
  `BVAlgebra R ν₀ (ι₁ ⊕ ν₁)`.
- `DifferentialGraded.bvModQ`, `DifferentialGraded.bvModT`, `DifferentialGraded.bvModL`,
  `DifferentialGraded.bvActionLInfinityModule`, `DifferentialGraded.bvActionDGLieModule`,
  `DifferentialGraded.truncateBrackets`:
  BV master action `S_{M_\infty} = S_Q + S_{T,≤N} + S_L`, its `N = 1` DG Lie-module specialization,
  and bracket truncation.
- `DifferentialGraded.bvModQ_mem_zero`, `DifferentialGraded.bvModT_mem_zero`,
  `DifferentialGraded.bvModL_mem_zero`, `DifferentialGraded.bvActionLInfinityModule_mem_zero`:
  even parity of `S_Q`, `S_{T,≤N}`, `S_L`, and `S_{M_\infty}`.
- `DifferentialGraded.bvDerivCoord_matter_bvModQ`, `DifferentialGraded.bvDerivAnti_matter_bvModQ`,
  `DifferentialGraded.bvDerivCoord_ghost_bvModT`, `DifferentialGraded.bvDerivAnti_matter_bvModT`,
  `DifferentialGraded.bvDerivCoord_matter_bvModT`, `DifferentialGraded.bvDerivAnti_ghost_bvModL`:
  explicit Darboux partial derivatives of each summand.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace DifferentialGraded

open TauCeti Superalgebra

section LInfinityModuleAction

variable {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-! ### 1. Graded Darboux coordinate embeddings -/

/-- Coordinate index embedding of matter degrees `ν₀ ⊕ ν₁` into `ν₀ ⊕ (ι₁ ⊕ ν₁)`. -/
def matterCoord {ν₀ ν₁ ι₁ : Type*} : ν₀ ⊕ ν₁ → ν₀ ⊕ (ι₁ ⊕ ν₁)
  | .inl i₀ => .inl i₀
  | .inr i₁ => .inr (.inr i₁)

/-- Coordinate index embedding of ghost degrees `ι₁` into `ν₀ ⊕ (ι₁ ⊕ ν₁)`. -/
def ghostCoord {ν₀ ν₁ ι₁ : Type*} (a : ι₁) : ν₀ ⊕ (ι₁ ⊕ ν₁) := .inr (.inl a)

@[simp, grind =] theorem matterCoord_inl {ν₀ ν₁ ι₁ : Type*} (i₀ : ν₀) :
    matterCoord (ν₁ := ν₁) (ι₁ := ι₁) (.inl i₀) = .inl i₀ := rfl

@[simp, grind =] theorem matterCoord_inr {ν₀ ν₁ ι₁ : Type*} (i₁ : ν₁) :
    matterCoord (ν₀ := ν₀) (ι₁ := ι₁) (.inr i₁) = .inr (.inr i₁) := rfl

@[simp, grind =] theorem ghostCoord_def {ν₀ ν₁ ι₁ : Type*} (a : ι₁) :
    ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a = .inr (.inl a) := rfl

theorem matterCoord_injective {ν₀ ν₁ ι₁ : Type*} :
    Function.Injective (matterCoord (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁)) := by
  rintro (a | a) (b | b) h <;> cases h <;> rfl

theorem ghostCoord_injective {ν₀ ν₁ ι₁ : Type*} :
    Function.Injective (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁)) := by
  intro a b h; cases h; rfl

theorem matterCoord_ne_ghostCoord {ν₀ ν₁ ι₁ : Type*} (i : ν₀ ⊕ ν₁) (a : ι₁) :
    matterCoord i ≠ ghostCoord a := by
  cases i <;> intro h <;> cases h

/-- Graded matter field coordinate `φ^i` in `BVAlgebra R ν₀ (ι₁ ⊕ ν₁)`. -/
noncomputable def bvGradedField {ν₀ ν₁ ι₁ : Type*} (i : ν₀ ⊕ ν₁) :
    BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  bvCoord (matterCoord i)

/-- Graded matter antifield coordinate `φ_i^*` in `BVAlgebra R ν₀ (ι₁ ⊕ ν₁)` dual to
`bvGradedField i`. -/
noncomputable def bvGradedAnti {ν₀ ν₁ ι₁ : Type*} (i : ν₀ ⊕ ν₁) :
    BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  bvAnti (matterCoord i)

theorem bvGradedField_def {ν₀ ν₁ ι₁ : Type*} (i : ν₀ ⊕ ν₁) :
    bvGradedField (R := R) (ι₁ := ι₁) i = bvCoord (matterCoord i) := rfl

theorem bvGradedAnti_def {ν₀ ν₁ ι₁ : Type*} (i : ν₀ ⊕ ν₁) :
    bvGradedAnti (R := R) (ι₁ := ι₁) i = bvAnti (matterCoord i) := rfl

@[simp, grind =] theorem bvGradedField_inl {ν₀ ν₁ ι₁ : Type*} (i₀ : ν₀) :
    bvGradedField (R := R) (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁) (.inl i₀) =
      bvEvenField (ι₁ := ι₁ ⊕ ν₁) i₀ := rfl

@[simp, grind =] theorem bvGradedField_inr {ν₀ ν₁ ι₁ : Type*} (i₁ : ν₁) :
    bvGradedField (R := R) (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁) (.inr i₁) =
      bvOddField (.inr i₁) := rfl

@[simp, grind =] theorem bvGradedAnti_inl {ν₀ ν₁ ι₁ : Type*} (i₀ : ν₀) :
    bvGradedAnti (R := R) (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁) (.inl i₀) =
      bvEvenAntifield (ι₁ := ι₁ ⊕ ν₁) i₀ := rfl

@[simp, grind =] theorem bvGradedAnti_inr {ν₀ ν₁ ι₁ : Type*} (i₁ : ν₁) :
    bvGradedAnti (R := R) (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁) (.inr i₁) =
      bvOddAntifield (.inr i₁) := rfl

/-! ### 2. Action summands `bvModQ`, `bvModT`, `bvModL` and total action -/

/-- Differential quadratic term `S_Q = ∑_{i,j} Q^i_j φ_i^* φ^j` of the $L_\infty$-module BV
action. -/
noncomputable def bvModQ {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (d : Module.End R M) : BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
    bM.repr (d (bM j)) i • (bvGradedAnti i * bvGradedField j)

theorem bvModQ_def {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (d : Module.End R M) :
    bvModQ (ι₁ := ι₁) bM d =
      ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        bM.repr (d (bM j)) i • (bvGradedAnti i * bvGradedField j) := rfl

@[simp, grind =] theorem bvModQ_zero {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) :
    bvModQ (ι₁ := ι₁) bM (0 : Module.End R M) = 0 := by
  simp [bvModQ_def]

/-- Matter-ghost coupling term `S_{T,≤N}` of the $L_\infty$-module BV action:
`∑_{p < N} ((p + 1)!)⁻¹ (-1)^{\binom{p}{2}} ∑_{a,i,j} (T_p(bL ∘ a))^i_j c^a φ_i^* φ^j`. -/
noncomputable def bvModT {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  ∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
    ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
      bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i •
        (bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j)

theorem bvModT_def {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    bvModT bL bM N T =
      ∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
        ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i •
            (bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j) := rfl

@[simp, grind =] theorem bvModT_zero_nat {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    bvModT bL bM 0 T = 0 := by
  simp [bvModT_def]

@[simp, grind =] theorem bvModT_zero {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (N : ℕ) :
    bvModT bL bM N (fun _ ↦ 0) = 0 := by
  simp [bvModT_def]

/-- Ghost Lie-algebra cubic term `S_L = (1/2) ∑_{a,b,e} f_{ab}^e c^a c^b c_e^*` embedded in
`BVAlgebra R ν₀ (ι₁ ⊕ ν₁)`. -/
noncomputable def bvModL {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) : BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  (2 : R)⁻¹ • bvActionLieUnscaled (R := R) (ι₀ := ν₀)
    (fun (a b e : ι₁ ⊕ ν₁) ↦ match a, b, e with
      | Sum.inl a', Sum.inl b', Sum.inl e' => lieStructConst bL a' b' e'
      | _, _, _ => 0)

theorem bvModL_def {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) :
    bvModL (R := R) (ν₀ := ν₀) (ν₁ := ν₁) bL =
      (2 : R)⁻¹ • bvActionLieUnscaled (R := R) (ι₀ := ν₀)
        (fun (a b e : ι₁ ⊕ ν₁) ↦ match a, b, e with
          | Sum.inl a', Sum.inl b', Sum.inl e' => lieStructConst bL a' b' e'
          | _, _, _ => 0) := rfl

/-- Explicit triple-sum expansion of `bvModL bL` over ghost coordinates `ι₁`. -/
theorem bvModL_eq_sum {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) :
    bvModL (R := R) (ν₀ := ν₀) (ν₁ := ν₁) bL =
      (2 : R)⁻¹ • ∑ a : ι₁, ∑ b : ι₁, ∑ e : ι₁,
        lieStructConst bL a b e •
          (bvOddField (.inl a) * bvOddField (.inl b) * bvOddAntifield (.inl e)) := by
  rw [bvModL_def, bvActionLieUnscaled_def]
  congr 1
  simp_rw [Fintype.sum_sum_type]
  simp

/-- Total BV action `S_{M_\infty}` for an `N`-truncated alternating bracket family `T` acting on a
finite free $\mathbb{Z}$-graded module `M` over a finite free Lie algebra `L`:
`S_{M_\infty} = S_Q + S_{T,≤N} + S_L`. -/
noncomputable def bvActionLInfinityModule {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  bvModQ bM d + bvModT bL bM N T + bvModL bL

/-- Decomposition of `bvActionLInfinityModule` into its three summands `S_Q + S_{T,≤N} + S_L`. -/
theorem bvActionLInfinityModule_eq_add {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    bvActionLInfinityModule bL bM d N T =
      bvModQ bM d + bvModT bL bM N T + bvModL bL := rfl

/-- Expanded definitional formula for `bvActionLInfinityModule`. -/
theorem bvActionLInfinityModule_def {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    bvActionLInfinityModule bL bM d N T =
      (∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr (d (bM j)) i • (bvGradedAnti i * bvGradedField j)) +
        (∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
          ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
            bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i •
              (bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j)) +
        (2 : R)⁻¹ • bvActionLieUnscaled (R := R) (ι₀ := ν₀)
          (fun (a b e : ι₁ ⊕ ν₁) ↦ match a, b, e with
            | Sum.inl a', Sum.inl b', Sum.inl e' => lieStructConst bL a' b' e'
            | _, _, _ => 0) := rfl

@[simp, grind =] theorem bvActionLInfinityModule_zero_nat {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    bvActionLInfinityModule bL bM d 0 T = bvModQ bM d + bvModL bL := by
  simp [bvActionLInfinityModule_eq_add]

/-- `N = 1` specialization `S_M^{DG}` of `bvActionLInfinityModule` for a DG Lie module
`(L, M, d, T₀)`: `⟨φ^*, d φ⟩ + ⟨φ^*, T_c φ⟩ + (1/2) f_{ab}^d c^a c^b c_d^*`. -/
noncomputable def bvActionDGLieModule {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (T₀ : L →ₗ[R] Module.End R M) :
    BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  bvActionLInfinityModule bL bM d 1 fun p ↦
    match p with
    | 0 => AlternatingMap.ofSubsingleton R L (Module.End R M) (0 : Fin 1) T₀
    | _ + 1 => 0

theorem bvActionDGLieModule_def {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) (T₀ : L →ₗ[R] Module.End R M) :
    bvActionDGLieModule bL bM d T₀ =
      bvActionLInfinityModule bL bM d 1 fun p ↦
        match p with
        | 0 => AlternatingMap.ofSubsingleton R L (Module.End R M) (0 : Fin 1) T₀
        | _ + 1 => 0 := rfl

@[simp, grind =] theorem bvActionDGLieModule_zero_action {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M)
    (d : Module.End R M) :
    bvActionDGLieModule bL bM d 0 = bvModQ bM d + bvModL bL := by
  rw [bvActionDGLieModule_def, bvActionLInfinityModule_eq_add]
  have hz : bvModT bL bM 1 (fun p ↦ match p with
      | 0 => AlternatingMap.ofSubsingleton R L (Module.End R M) (0 : Fin 1) (0 : L →ₗ[R] _)
      | _ + 1 => 0) = 0 := by
    simp [bvModT_def]
  rw [hz, add_zero]

/-- Truncated alternating bracket family: keeps `T p` for `p < N` and sets higher brackets to
`0`. -/
def truncateBrackets (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) :
    ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))
  | p => if p < N then T p else 0

@[simp, grind =]
theorem truncateBrackets_of_lt {N p : ℕ} (hp : p < N)
    (T : ∀ k : ℕ, AlternatingMap R L (Module.End R M) (Fin (k + 1))) :
    truncateBrackets N T p = T p := by
  simp [truncateBrackets, hp]

@[simp, grind =]
theorem truncateBrackets_of_le {N p : ℕ} (hp : N ≤ p)
    (T : ∀ k : ℕ, AlternatingMap R L (Module.End R M) (Fin (k + 1))) :
    truncateBrackets N T p = 0 := by
  simp [truncateBrackets, Nat.not_lt_of_ge hp]

/-! ### 3. Grading compatibility and even parity of the action summands -/

private lemma zmod2_eq_iff_even_odd (k : ℤ) :
    ((k : ZMod 2) = 0 ↔ Even k) ∧ ((k : ZMod 2) = 1 ↔ Odd k) := by
  have hev : (k : ZMod 2) = 0 ↔ Even k := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_cast
    exact even_iff_two_dvd.symm
  refine ⟨hev, ?_⟩
  rw [← Int.not_even_iff_odd, ← hev]
  rcases eq_zero_or_eq_one (k : ZMod 2) with h | h <;> simp [h]

/-- Under parity-compatible `ℤ`-degree assignment `deg : ν₀ ⊕ ν₁ → ℤ`, the BV coordinate parity
of `matterCoord i` equals `(deg i : ZMod 2)`. -/
theorem bvCoordParity_matterCoord_eq {ν₀ ν₁ ι₁ : Type*} {deg : ν₀ ⊕ ν₁ → ℤ}
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    (i : ν₀ ⊕ ν₁) :
    bvCoordParity (matterCoord (ι₁ := ι₁) i) = (deg i : ZMod 2) := by
  cases i with
  | inl i₀ =>
    have hev : Even (deg (.inl i₀)) := (hdeg (.inl i₀)).1.mpr ⟨i₀, rfl⟩
    have hz : (deg (.inl i₀) : ZMod 2) = 0 := (zmod2_eq_iff_even_odd _).1.mpr hev
    rw [hz]; rfl
  | inr i₁ =>
    have hod : Odd (deg (.inr i₁)) := (hdeg (.inr i₁)).2.mpr ⟨i₁, rfl⟩
    have ho : (deg (.inr i₁) : ZMod 2) = 1 := (zmod2_eq_iff_even_odd _).2.mpr hod
    rw [ho]; rfl

/-- If `bM` is a homogeneous basis of `M = ⨁_q ℳ q` with `bM i ∈ ℳ (deg i)` and `m ∈ ℳ k` with
`k ≠ deg i`, then the `i`-th basis coordinate of `m` vanishes. -/
theorem repr_eq_zero_of_mem_ne {ι : Type*} [Finite ι]
    {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis ι R M) (deg : ι → ℤ) (hbM : ∀ i, bM i ∈ ℳ (deg i))
    {k : ℤ} {m : M} (hm : m ∈ ℳ k) {i : ι} (hki : k ≠ deg i) :
    bM.repr m i = 0 := by
  classical
  cases nonempty_fintype ι
  have hsum : (∑ j : ι, bM.repr m j • bM j) = m := bM.sum_repr m
  have hdec : ((DirectSum.decompose ℳ m (deg i) : ℳ (deg i)) : M) = 0 :=
    DirectSum.decompose_of_mem_ne ℳ hm hki
  have hcoe : ((DirectSum.decompose ℳ (∑ j : ι, bM.repr m j • bM j)
      (deg i) : ℳ (deg i)) : M) = 0 := by
    rw [hsum]; exact hdec
  have hdecomp_add : ∀ s : Finset ι, ∀ f : ι → M,
      ((DirectSum.decompose ℳ (∑ j ∈ s, f j) (deg i) : ℳ (deg i)) : M) =
      ∑ j ∈ s, ((DirectSum.decompose ℳ (f j) (deg i) : ℳ (deg i)) : M) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih]
  rw [hdecomp_add] at hcoe
  have hterm : ∀ j : ι, ((DirectSum.decompose ℳ (bM.repr m j • bM j) (deg i) : ℳ (deg i)) : M) =
      (if deg j = deg i then bM.repr m j else 0) • bM j := fun j ↦ by
    have hmem : bM.repr m j • bM j ∈ ℳ (deg j) := Submodule.smul_mem _ _ (hbM j)
    by_cases hdegj : deg j = deg i
    · simp only [hdegj, ↓reduceIte]
      rw [hdegj] at hmem
      exact DirectSum.decompose_of_mem_same ℳ hmem
    · simp only [hdegj, ↓reduceIte, zero_smul]
      exact DirectSum.decompose_of_mem_ne ℳ hmem hdegj
  simp_rw [hterm] at hcoe
  have hl := linearIndependent_iff'.mp bM.linearIndependent Finset.univ
    (fun j ↦ if deg j = deg i then bM.repr m j else 0) hcoe i (Finset.mem_univ i)
  simpa only [↓reduceIte] using hl

/-- The ghost Lie-algebra summand `bvModL bL` has even parity (`bvGrading 0`). -/
theorem bvModL_mem_zero {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) :
    bvModL (R := R) (ν₀ := ν₀) (ν₁ := ν₁) bL ∈ bvGrading R ν₀ (ι₁ ⊕ ν₁) 0 :=
  Submodule.smul_mem _ _ (bvActionLieUnscaled_mem_zero _)

/-- When `d` has degree `+1` with respect to `ℳ`, the differential term `bvModQ bM d` has even
parity (`bvGrading 0`). -/
theorem bvModQ_mem_zero {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1)) :
    bvModQ (ι₁ := ι₁) bM d ∈ bvGrading R ν₀ (ι₁ ⊕ ν₁) 0 := by
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hq : deg j + 1 = deg i
  · refine Submodule.smul_mem _ _ ?_
    have hm := SetLike.mul_mem_graded
      (bvAnti_mem (R := R) (matterCoord (ι₁ := ι₁) i))
      (bvCoord_mem (R := R) (matterCoord (ι₁ := ι₁) j))
    have hp : (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1) +
        bvCoordParity (matterCoord (ι₁ := ι₁) j) = 0 := by
      rw [bvCoordParity_matterCoord_eq hdeg i, bvCoordParity_matterCoord_eq hdeg j, ← hq]
      push_cast
      rcases eq_zero_or_eq_one (deg j : ZMod 2) with h | h <;> · rw [h]; decide
    rwa [hp] at hm
  · rw [repr_eq_zero_of_mem_ne bM deg hbM (hd_mem (hbM j)) hq, zero_smul]
    exact zero_mem _

/-- A product of `m` ghost coordinate generators has parity `(m : ZMod 2)`. -/
theorem bvGhostMonomial_mem {ι₁ ν₀ ν₁ : Type*} {m : ℕ} (a : Fin m → ι₁) :
    bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) ∈
      bvGrading R ν₀ (ι₁ ⊕ ν₁) (m : ZMod 2) := by
  have hm := bvCoordMonomial_mem (R := R)
    (fun k : Fin m ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k))
  have hpar : bvTupleParity (fun k : Fin m ↦
      ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) = (m : ZMod 2) := by
    rw [bvTupleParity_def]; simp [ghostCoord_def]
  rwa [hpar] at hm

/-- When each `T p` (`p < N`) has degree `-(p : ℤ)` with respect to `ℳ`, the matter-ghost
coupling term `bvModT bL bM N T` has even parity (`bvGrading 0`). -/
theorem bvModT_mem_zero {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    bvModT bL bM N T ∈ bvGrading R ν₀ (ι₁ ⊕ ν₁) 0 := by
  refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ <| zsmul_mem
    (Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.sum_mem _ fun j _ ↦ ?_) _
  have hpN : p < N := Finset.mem_range.mp hp
  by_cases hq : deg j - (p : ℤ) = deg i
  · refine Submodule.smul_mem _ _ ?_
    have hghost := bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a
    have hm := SetLike.mul_mem_graded
      (SetLike.mul_mem_graded hghost (bvAnti_mem (R := R) (matterCoord (ι₁ := ι₁) i)))
      (bvCoord_mem (R := R) (matterCoord (ι₁ := ι₁) j))
    have htot : (((p + 1 : ℕ) : ZMod 2) + (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1)) +
        bvCoordParity (matterCoord (ι₁ := ι₁) j) = 0 := by
      rw [bvCoordParity_matterCoord_eq hdeg i, bvCoordParity_matterCoord_eq hdeg j, ← hq]
      push_cast
      rcases eq_zero_or_eq_one (p : ZMod 2) with h1 | h1 <;>
        rcases eq_zero_or_eq_one (deg j : ZMod 2) with h2 | h2 <;>
        · rw [h1, h2]; decide
    rwa [htot] at hm
  · rw [repr_eq_zero_of_mem_ne bM deg hbM (hT_mem p hpN _ (hbM j)) hq, zero_smul]
    exact zero_mem _

/-- When `d` has degree `+1` and each `T p` has degree `-(p : ℤ)` with respect to `ℳ`,
`bvActionLInfinityModule bL bM d N T` has even parity (`bvGrading 0`). -/
theorem bvActionLInfinityModule_mem_zero {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    bvActionLInfinityModule bL bM d N T ∈ bvGrading R ν₀ (ι₁ ⊕ ν₁) 0 := by
  rw [bvActionLInfinityModule_eq_add]
  exact add_mem (add_mem (bvModQ_mem_zero bM deg hbM hdeg hd_mem)
    (bvModT_mem_zero bL bM deg hbM hdeg hT_mem)) (bvModL_mem_zero bL)

/-! ### 4. Darboux partial derivatives of `bvModQ`, `bvModT`, and `bvModL` -/

/-- Ghost field derivative of `bvModQ` vanishes. -/
theorem bvDerivCoord_ghost_bvModQ {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (d : Module.End R M) (a : ι₁) :
    bvDerivCoord (R := R) (ghostCoord a) (bvModQ bM d) = 0 := by
  simp only [bvModQ_def, map_sum, map_smul, bvGradedField_def, bvGradedAnti_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(isSuperderivation_bvDerivCoord (R := R) (ghostCoord a)).leibniz
      (bvAnti_mem (matterCoord i)),
    bvDerivCoord_bvAnti, zero_mul, zero_add,
    bvDerivCoord_bvCoord_of_ne (matterCoord_ne_ghostCoord j a), mul_zero, smul_zero, smul_zero]

/-- Ghost antifield derivative of `bvModQ` vanishes. -/
theorem bvDerivAnti_ghost_bvModQ {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (d : Module.End R M) (a : ι₁) :
    bvDerivAnti (R := R) (ghostCoord a) (bvModQ bM d) = 0 := by
  simp only [bvModQ_def, map_sum, map_smul, bvGradedField_def, bvGradedAnti_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(isSuperderivation_bvDerivAnti (R := R) (ghostCoord a)).leibniz
      (bvAnti_mem (matterCoord i)),
    bvDerivAnti_bvAnti_of_ne (matterCoord_ne_ghostCoord i a), zero_mul, zero_add,
    bvDerivAnti_bvCoord, mul_zero, smul_zero, smul_zero]

/-- Matter antifield derivative of `bvModQ`: `∂_{φ_k^*} S_Q = ∑_j Q^k_j φ^j`. -/
theorem bvDerivAnti_matter_bvModQ {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (d : Module.End R M) (k : ν₀ ⊕ ν₁) :
    bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k) (bvModQ bM d) =
      ∑ j : ν₀ ⊕ ν₁, bM.repr (d (bM j)) k • bvGradedField (ι₁ := ι₁) j := by
  classical
  simp only [bvModQ_def, map_sum, map_smul, bvGradedField_def, bvGradedAnti_def]
  refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(isSuperderivation_bvDerivAnti (R := R) (matterCoord k)).leibniz
        (bvAnti_mem (matterCoord i)),
      bvDerivAnti_bvAnti_of_ne (mt (fun h ↦ matterCoord_injective h) hik), zero_mul, zero_add,
      bvDerivAnti_bvCoord, mul_zero, smul_zero, smul_zero]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(isSuperderivation_bvDerivAnti (R := R) (matterCoord k)).leibniz
        (bvAnti_mem (matterCoord k)),
      bvDerivAnti_bvAnti_self, one_mul, bvDerivAnti_bvCoord, mul_zero, smul_zero, add_zero]

/-- Matter field derivative of `bvModQ`: `∂_{φ^k} S_Q = (-1)^{|φ^k|} ∑_i Q^i_k φ_i^*`. -/
theorem bvDerivCoord_matter_bvModQ {ι₁ ν₀ ν₁ : Type*} [Fintype ν₀] [Fintype ν₁]
    {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    (k : ν₀ ⊕ ν₁) :
    bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k) (bvModQ bM d) =
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
        ∑ i : ν₀ ⊕ ν₁, bM.repr (d (bM k)) i • bvGradedAnti (ι₁ := ι₁) i := by
  classical
  simp only [bvModQ_def, map_sum, map_smul, bvGradedField_def, bvGradedAnti_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · rw [(isSuperderivation_bvDerivCoord (R := R) (matterCoord k)).leibniz
        (bvAnti_mem (matterCoord i)),
      bvDerivCoord_bvAnti, zero_mul, zero_add,
      bvDerivCoord_bvCoord_of_ne (mt (fun h ↦ matterCoord_injective h) hjk), mul_zero, smul_zero,
      smul_zero]
  · by_cases hq : deg k + 1 = deg i
    · have hpi : bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1 =
          bvCoordParity (matterCoord (ι₁ := ι₁) k) := by
        rw [bvCoordParity_matterCoord_eq hdeg i, bvCoordParity_matterCoord_eq hdeg k, ← hq]
        push_cast
        rcases eq_zero_or_eq_one (deg k : ZMod 2) with h | h <;> · rw [h]; decide
      rw [(isSuperderivation_bvDerivCoord (R := R) (matterCoord k)).leibniz
          (bvAnti_mem (matterCoord i)),
        bvDerivCoord_bvAnti, zero_mul, zero_add, bvDerivCoord_bvCoord_self, mul_one, hpi,
        smul_comm]
    · rw [repr_eq_zero_of_mem_ne bM deg hbM (hd_mem (hbM k)) hq, zero_smul, zero_smul, smul_zero]

/-- Ghost antifield derivative of `bvModT` vanishes. -/
theorem bvDerivAnti_ghost_bvModT {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) (a₀ : ι₁) :
    bvDerivAnti (R := R) (ghostCoord a₀) (bvModT bL bM N T) = 0 := by
  simp only [bvModT_def, map_sum, map_smul, map_zsmul, bvGradedField_def, bvGradedAnti_def]
  refine Finset.sum_eq_zero fun p _ ↦ smul_eq_zero_of_right _ <|
    smul_eq_zero_of_right _ <|
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hsd := isSuperderivation_bvDerivAnti (R := R) (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a₀)
  have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a)
    (bvAnti_mem (matterCoord i))
  rw [hsd.leibniz hm1, bvDerivAnti_bvCoord, mul_zero, smul_zero, add_zero,
    hsd.leibniz (bvGhostMonomial_mem a), bvDerivAnti_bvCoordMonomial, zero_mul, zero_add,
    bvDerivAnti_bvAnti_of_ne (matterCoord_ne_ghostCoord i a₀), mul_zero, smul_zero, zero_mul,
    smul_zero]

/-- Ghost field derivative of `bvModT`: differentiates the alternating ghost monomial and lowers
degree by `1` with factor `(p + 1)`. -/
theorem bvDerivCoord_ghost_bvModT {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) (a₀ : ι₁) :
    bvDerivCoord (R := R) (ghostCoord a₀) (bvModT bL bM N T) =
      ∑ p ∈ Finset.range N, ((p + 1 : ℕ) : R) • ((p + 1).factorial : R)⁻¹ •
        (-1 : ℤ) ^ (p.choose 2) •
        ∑ a' : Fin p → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr (T p (Fin.cons (bL a₀) (fun k ↦ bL (a' k))) (bM j)) i •
            (bvCoordMonomial (fun k ↦ ghostCoord (a' k)) * bvGradedAnti i * bvGradedField j) := by
  classical
  rw [bvModT_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_zsmul, smul_comm (((p + 1 : ℕ) : R)), smul_comm (((p + 1 : ℕ) : R))]
  congr 2
  have hswap : bvDerivCoord (R := R) (ghostCoord a₀)
      (∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i •
          (bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j)) =
      ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (bvDerivCoord (R := R) (ghostCoord a₀)
          (∑ a : Fin (p + 1) → ι₁,
            bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i •
              bvCoordMonomial (fun k ↦ ghostCoord (a k)))) *
          (bvGradedAnti i * bvGradedField j) := by
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsd := isSuperderivation_bvDerivCoord (R := R) (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a₀)
    have hkill : bvDerivCoord (R := R) (ghostCoord a₀)
        (bvGradedAnti (ι₁ := ι₁) i * bvGradedField j) = 0 := by
      rw [bvGradedAnti_def, bvGradedField_def, hsd.leibniz (bvAnti_mem (matterCoord i)),
        bvDerivCoord_bvAnti, zero_mul, zero_add,
        bvDerivCoord_bvCoord_of_ne (matterCoord_ne_ghostCoord j a₀), mul_zero, smul_zero]
    rw [map_smul, map_smul, mul_assoc (bvCoordMonomial _),
      hsd.leibniz (bvGhostMonomial_mem a), hkill, mul_zero, smul_zero, add_zero, smul_mul_assoc]
  rw [hswap]
  have hinner : ∀ (i j : ν₀ ⊕ ν₁),
      bvDerivCoord (R := R) (ghostCoord a₀)
        (∑ a : Fin (p + 1) → ι₁,
          bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i •
            bvCoordMonomial (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k))) =
      ((p + 1 : ℕ) : R) • ∑ a' : Fin p → ι₁,
        bM.repr (T p (Fin.cons (bL a₀) (fun k ↦ bL (a' k))) (bM j)) i •
          bvCoordMonomial (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a' k)) := fun i j ↦ by
    let C : (Fin (p + 1) → ν₀ ⊕ (ι₁ ⊕ ν₁)) → R := fun x ↦
      if hx : ∀ k : Fin (p + 1), ∃ a : ι₁, x k = ghostCoord a then
        bM.repr (T p (fun k ↦ bL (Classical.choose (hx k))) (bM j)) i
      else 0
    have hC_ghost : ∀ a : Fin (p + 1) → ι₁,
        C (fun k ↦ ghostCoord (a k)) = bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i := fun a ↦ by
      have hx : ∀ k : Fin (p + 1), ∃ b : ι₁, ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k) =
          ghostCoord b := fun k ↦ ⟨a k, rfl⟩
      dsimp only [C]
      rw [dite_eq_left hx]
      have hch : (fun k ↦ bL (Classical.choose (hx k))) = fun k ↦ bL (a k) :=
        funext fun k ↦ congrArg bL (ghostCoord_injective (Classical.choose_spec (hx k)).symm)
      rw [hch]
    have hsum_eq : (∑ x : Fin (p + 1) → ν₀ ⊕ (ι₁ ⊕ ν₁), C x • bvCoordMonomial (R := R) x) =
        ∑ a : Fin (p + 1) → ι₁,
          bM.repr (T p (fun k ↦ bL (a k)) (bM j)) i •
            bvCoordMonomial (fun k ↦ ghostCoord (a k)) := by
      let S := Finset.univ.filter fun x : Fin (p + 1) → ν₀ ⊕ (ι₁ ⊕ ν₁) ↦
        ∀ k, ∃ b : ι₁, x k = ghostCoord b
      rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        dsimp only [C]; rw [dite_eq_right hx, zero_smul]]
      refine Finset.sum_bij (fun a (_ : a ∈ Finset.univ) ↦ fun k ↦ ghostCoord (a k))
        (fun a _ ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun k ↦ ⟨a k, rfl⟩)
        (fun a₁ _ a₂ _ h ↦ funext fun k ↦ ghostCoord_injective (congrFun h k))
        (fun x hx ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨fun k ↦ Classical.choose (hx k), Finset.mem_univ _,
            funext fun k ↦ (Classical.choose_spec (hx k)).symm⟩)
        (fun a _ ↦ by rw [hC_ghost]) |>.symm
    have hsymm : IsGradedSymmCoeff C := by
      intro x m hm
      let s : Equiv.Perm (Fin (p + 1)) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩
      by_cases hx : ∀ k : Fin (p + 1), ∃ b : ι₁, x k = ghostCoord b
      · have hxs : ∀ k : Fin (p + 1), ∃ b : ι₁, (x ∘ s) k = ghostCoord b :=
          fun k ↦ hx (s k)
        obtain ⟨b1, hb1⟩ := hx ⟨m, by omega⟩
        obtain ⟨b2, hb2⟩ := hx ⟨m + 1, hm⟩
        have hp1 : bvCoordParity (x ⟨m, by omega⟩) = 1 := by rw [hb1]; rfl
        have hp2 : bvCoordParity (x ⟨m + 1, hm⟩) = 1 := by rw [hb2]; rfl
        rw [hp1, hp2, koszulSign_one_one, Units.neg_smul, one_smul]
        dsimp only [C]
        rw [dite_eq_left hxs, dite_eq_left hx]
        have hcomp : (fun k ↦ bL (Classical.choose (hxs k))) =
            (fun k ↦ bL (Classical.choose (hx k))) ∘ s := funext fun k ↦
          congrArg bL (ghostCoord_injective
            ((Classical.choose_spec (hxs k)).symm.trans (Classical.choose_spec (hx (s k)))))
        have hne : (⟨m, by omega⟩ : Fin (p + 1)) ≠ ⟨m + 1, hm⟩ := by simp [Fin.ext_iff]
        rw [hcomp, AlternatingMap.map_perm, Equiv.Perm.sign_swap hne, Units.neg_smul, one_smul,
          LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
      · have hxs : ¬ ∀ k : Fin (p + 1), ∃ b : ι₁, (x ∘ s) k = ghostCoord b := fun h ↦
          hx fun k ↦ by simpa [s] using h (s k)
        dsimp only [C]
        rw [dite_eq_right hxs, dite_eq_right hx, smul_zero]
    rw [← hsum_eq, bvDerivCoord_sum_gradedSymm (ghostCoord a₀) hsymm]
    congr 1
    let S' := Finset.univ.filter fun x' : Fin p → ν₀ ⊕ (ι₁ ⊕ ν₁) ↦
      ∀ k, ∃ b : ι₁, x' k = ghostCoord b
    rw [← Finset.sum_subset (Finset.subset_univ S') fun x' _ hx' ↦ by
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      have hnot : ¬ ∀ k : Fin (p + 1), ∃ b : ι₁,
          Fin.cons (α := fun _ ↦ ν₀ ⊕ (ι₁ ⊕ ν₁))
            (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a₀) x' k = ghostCoord b :=
        fun hall ↦ hx' fun k ↦ hall k.succ
      dsimp only [C]; rw [dite_eq_right hnot, zero_smul]]
    refine (Finset.sum_bij (fun a' (_ : a' ∈ Finset.univ) ↦ fun k ↦ ghostCoord (a' k))
      (fun a' _ ↦ by
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun k ↦ ⟨a' k, rfl⟩)
      (fun a₁ _ a₂ _ h ↦ funext fun k ↦ ghostCoord_injective (congrFun h k))
      (fun x' hx' ↦ by
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        exact ⟨fun k ↦ Classical.choose (hx' k), Finset.mem_univ _,
          funext fun k ↦ (Classical.choose_spec (hx' k)).symm⟩)
      (fun a' _ ↦ ?_)).symm
    have hcons : Fin.cons (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a₀)
        (fun k : Fin p ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a' k)) =
        fun k : Fin (p + 1) ↦
          ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (Fin.cons (α := fun _ ↦ ι₁) a₀ a' k) := by
      ext k; cases k using Fin.cases <;> rfl
    have hbL_cons : (fun k : Fin (p + 1) ↦ bL (Fin.cons (α := fun _ ↦ ι₁) a₀ a' k)) =
        Fin.cons (α := fun _ ↦ L) (bL a₀) (fun k ↦ bL (a' k)) := by
      ext k; cases k using Fin.cases <;> rfl
    rw [hcons, hC_ghost, hbL_cons]
  simp_rw [hinner, smul_mul_assoc, Finset.sum_mul, smul_mul_assoc, ← Finset.smul_sum]
  congr 1
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]

/-- Matter antifield derivative of `bvModT`: passes `c^a` with Koszul sign
`(-1)^{(|φ^k| + 1)(p + 1)}` and selects `i = k`. -/
theorem bvDerivAnti_matter_bvModT {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (N : ℕ)
    (T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))) (k : ν₀ ⊕ ν₁) :
    bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k) (bvModT bL bM N T) =
      ∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
        koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1) ((p + 1 : ℕ) : ZMod 2) •
          ∑ a : Fin (p + 1) → ι₁, ∑ j : ν₀ ⊕ ν₁,
            bM.repr (T p (fun r ↦ bL (a r)) (bM j)) k •
              (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedField j) := by
  classical
  simp only [bvModT_def, map_sum, map_smul, map_zsmul, bvGradedField_def, bvGradedAnti_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsd := isSuperderivation_bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k)
    have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a)
      (bvAnti_mem (matterCoord i))
    rw [hsd.leibniz hm1, bvDerivAnti_bvCoord, mul_zero, smul_zero, add_zero,
      hsd.leibniz (bvGhostMonomial_mem a), bvDerivAnti_bvCoordMonomial, zero_mul, zero_add,
      bvDerivAnti_bvAnti_of_ne (mt (fun h ↦ matterCoord_injective h) hik), mul_zero, smul_zero,
      zero_mul, smul_zero, smul_zero, smul_zero]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsd := isSuperderivation_bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k)
    have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a)
      (bvAnti_mem (matterCoord k))
    rw [hsd.leibniz hm1, bvDerivAnti_bvCoord, mul_zero, smul_zero, add_zero,
      hsd.leibniz (bvGhostMonomial_mem a), bvDerivAnti_bvCoordMonomial, zero_mul, zero_add,
      bvDerivAnti_bvAnti_self, mul_one, Units.smul_def, smul_mul_assoc,
      smul_comm (bM.repr _ _), ← Units.smul_def]

/-- Matter field derivative of `bvModT`: passes `c^a φ_i^*` with Koszul sign `(-1)^{|φ^k|}`
(using `deg i = deg k - p`) and selects `j = k`. -/
theorem bvDerivCoord_matter_bvModT {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ)))
    (k : ν₀ ⊕ ν₁) :
    bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k) (bvModT bL bM N T) =
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
        ∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
          ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁,
            bM.repr (T p (fun r ↦ bL (a r)) (bM k)) i •
              (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedAnti i) := by
  classical
  simp only [bvModT_def, map_sum, map_smul, map_zsmul, bvGradedField_def, bvGradedAnti_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  have hpN : p < N := Finset.mem_range.mp hp
  have hkill : bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k)
      (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvAnti (matterCoord i)) = 0 := by
    have hsd := isSuperderivation_bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k)
    rw [hsd.leibniz (bvGhostMonomial_mem a), bvDerivCoord_bvAnti, mul_zero, smul_zero, add_zero,
      bvDerivCoord_bvCoordMonomial]
    have hz : (∑ r : Fin (p + 1),
        (koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (∑ m : Fin r.val,
            bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a ⟨m.val, by omega⟩))) : ℤ) •
          (bvDerivCoord (R := R) (matterCoord k) (bvCoord (ghostCoord (a r))) *
            bvCoordMonomial (r.removeNth (fun s ↦ ghostCoord (a s))))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [bvDerivCoord_bvCoord_of_ne (matterCoord_ne_ghostCoord k (a r)).symm, zero_mul,
          smul_zero]
    rw [hz, zero_mul]
  refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · have hsd := isSuperderivation_bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k)
    have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a)
      (bvAnti_mem (matterCoord i))
    rw [hsd.leibniz hm1, hkill, zero_mul, zero_add,
      bvDerivCoord_bvCoord_of_ne (mt (fun h ↦ matterCoord_injective h) hjk), mul_zero, smul_zero,
      smul_zero, smul_zero, smul_zero]
  · by_cases hq : deg k - (p : ℤ) = deg i
    · have hpar : ((p + 1 : ℕ) : ZMod 2) + (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1) =
          bvCoordParity (matterCoord (ι₁ := ι₁) k) := by
        rw [bvCoordParity_matterCoord_eq hdeg i, bvCoordParity_matterCoord_eq hdeg k, ← hq]
        push_cast
        rcases eq_zero_or_eq_one (p : ZMod 2) with h1 | h1 <;>
          rcases eq_zero_or_eq_one (deg k : ZMod 2) with h2 | h2 <;>
          · rw [h1, h2]; decide
      have hsd := isSuperderivation_bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k)
      have hm1 := SetLike.mul_mem_graded (bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a)
        (bvAnti_mem (matterCoord i))
      rw [hsd.leibniz hm1, hkill, zero_mul, zero_add, bvDerivCoord_bvCoord_self, mul_one, hpar,
        smul_comm (bM.repr _ _), smul_comm ((-1 : ℤ) ^ (p.choose 2)),
        smul_comm (((p + 1).factorial : R)⁻¹)]
    · rw [repr_eq_zero_of_mem_ne bM deg hbM (hT_mem p hpN _ (hbM k)) hq, zero_smul, smul_zero,
        zero_smul, smul_zero, smul_zero, smul_zero, smul_zero]

/-- Matter field derivative of `bvModL` vanishes. -/
theorem bvDerivCoord_matter_bvModL {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (k : ν₀ ⊕ ν₁) :
    bvDerivCoord (R := R) (matterCoord k) (bvModL (ν₀ := ν₀) (ν₁ := ν₁) bL) = 0 := by
  rw [bvModL_eq_sum, map_smul, map_sum]
  refine smul_eq_zero_of_right _ <| Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [map_sum]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [map_smul]
  have hsd := isSuperderivation_bvDerivCoord (R := R)
    (matterCoord (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁) k)
  have hm := odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl a : ι₁ ⊕ ν₁))
    (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl b : ι₁ ⊕ ν₁))
  have ha : bvDerivCoord (R := R) (matterCoord k)
      (bvOddField (ι₀ := ν₀) (Sum.inl a : ι₁ ⊕ ν₁)) = 0 := by
    rw [← bvCoord_inr, ← ghostCoord_def]
    exact bvDerivCoord_bvCoord_of_ne (matterCoord_ne_ghostCoord k a).symm
  have hb : bvDerivCoord (R := R) (matterCoord k)
      (bvOddField (ι₀ := ν₀) (Sum.inl b : ι₁ ⊕ ν₁)) = 0 := by
    rw [← bvCoord_inr, ← ghostCoord_def]
    exact bvDerivCoord_bvCoord_of_ne (matterCoord_ne_ghostCoord k b).symm
  have he : bvDerivCoord (R := R) (matterCoord k)
      (bvOddAntifield (ι₀ := ν₀) (Sum.inl e : ι₁ ⊕ ν₁)) = 0 := by
    rw [← bvAnti_inr]; exact bvDerivCoord_bvAnti _ _
  rw [hsd.leibniz hm, hsd.leibniz (bvOddField_mem_one _), ha, hb, he]
  simp

/-- Matter antifield derivative of `bvModL` vanishes. -/
theorem bvDerivAnti_matter_bvModL {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (k : ν₀ ⊕ ν₁) :
    bvDerivAnti (R := R) (matterCoord k) (bvModL (ν₀ := ν₀) (ν₁ := ν₁) bL) = 0 := by
  rw [bvModL_eq_sum, map_smul, map_sum]
  refine smul_eq_zero_of_right _ <| Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [map_sum]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [map_smul]
  have hsd := isSuperderivation_bvDerivAnti (R := R)
    (matterCoord (ν₀ := ν₀) (ν₁ := ν₁) (ι₁ := ι₁) k)
  have hm := odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl a : ι₁ ⊕ ν₁))
    (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl b : ι₁ ⊕ ν₁))
  have ha : bvDerivAnti (R := R) (matterCoord k)
      (bvOddField (ι₀ := ν₀) (Sum.inl a : ι₁ ⊕ ν₁)) = 0 := by
    rw [← bvCoord_inr]; exact bvDerivAnti_bvCoord _ _
  have hb : bvDerivAnti (R := R) (matterCoord k)
      (bvOddField (ι₀ := ν₀) (Sum.inl b : ι₁ ⊕ ν₁)) = 0 := by
    rw [← bvCoord_inr]; exact bvDerivAnti_bvCoord _ _
  have he : bvDerivAnti (R := R) (matterCoord k)
      (bvOddAntifield (ι₀ := ν₀) (Sum.inl e : ι₁ ⊕ ν₁)) = 0 := by
    rw [← bvAnti_inr, ← ghostCoord_def]
    exact bvDerivAnti_bvAnti_of_ne (matterCoord_ne_ghostCoord k e).symm
  rw [hsd.leibniz hm, hsd.leibniz (bvOddField_mem_one _), ha, hb, he]
  simp

/-- Ghost antifield derivative of `bvModL`:
`∂_{c_{d₀}^*} S_L = (1/2) ∑_{b,c} f_{bc}^{d₀} c^b c^c`. -/
theorem bvDerivAnti_ghost_bvModL {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (d₀ : ι₁) :
    bvDerivAnti (R := R) (ghostCoord d₀) (bvModL (ν₀ := ν₀) (ν₁ := ν₁) bL) =
      (2 : R)⁻¹ • ∑ b : ι₁, ∑ c : ι₁,
        lieStructConst bL b c d₀ •
          (bvCoord (ghostCoord b) * bvCoord (ghostCoord c)) := by
  classical
  rw [bvModL_eq_sum, map_smul]
  congr 1
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  refine (Finset.sum_eq_single d₀ (fun e _ hed ↦ ?_)
    (fun hd ↦ absurd (Finset.mem_univ d₀) hd)).trans ?_
  · have hsd := isSuperderivation_bvDerivAnti (R := R) (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) d₀)
    have hm := odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl b : ι₁ ⊕ ν₁))
      (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl c : ι₁ ⊕ ν₁))
    rw [hsd.leibniz hm, hsd.leibniz (bvOddField_mem_one _),
      ← bvCoord_inr, ← bvCoord_inr, ← bvAnti_inr, ← ghostCoord_def e,
      bvDerivAnti_bvCoord, bvDerivAnti_bvCoord,
      bvDerivAnti_bvAnti_of_ne (mt (fun h ↦ ghostCoord_injective h) hed)]
    simp
  · have hsd := isSuperderivation_bvDerivAnti (R := R) (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) d₀)
    have hm := odd_mul_odd_mem_zero (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl b : ι₁ ⊕ ν₁))
      (bvOddField_mem_one (R := R) (ι₀ := ν₀) (Sum.inl c : ι₁ ⊕ ν₁))
    rw [hsd.leibniz hm, hsd.leibniz (bvOddField_mem_one _),
      ← bvCoord_inr, ← bvCoord_inr, ← bvAnti_inr, ← ghostCoord_def d₀,
      bvDerivAnti_bvCoord, bvDerivAnti_bvCoord, bvDerivAnti_bvAnti_self]
    simp [ghostCoord_def]

end LInfinityModuleAction

end DifferentialGraded
