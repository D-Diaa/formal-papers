module

public import PaperLib.Algebra.AntiDendriform.Basic
public import PaperLib.Algebra.AntiDendriform.AssocMatchedPair

import Mathlib.Tactic.Abel

/-!
# Representations, Semi-Direct Products, Duals, and O-Operators of Anti-Dendriform Algebras

This module develops the coordinate-free representation theory of anti-dendriform algebras over an
arbitrary commutative ring `R`, including semi-direct products, dual and regular representations,
induced associative bimodules over the total associative algebra `AntiDendriformTotal A`, and
anti-dendriform O-operators.

## Main declarations

- `AntiDendriformModule.IsRepresentation`: representations `(lSucc, rSucc, lPrec, rPrec)` of an
  anti-dendriform `R`-algebra `A` on an `R`-module `V` via identities `(R1)`–`(R6)`, together with
  component and pointwise projections and the derived `(R7)` commutativity identity
  `IsRepresentation.rDot_comp_lDot`.
- `AntiDendriformModule.semidirectSucc`, `AntiDendriformModule.semidirectPrec`,
  `AntiDendriformModule.semidirectDot`, `AntiDendriformModule.isRepresentation_iff_semidirect`,
  `AntiDendriform.Semidirect`: bilinear semi-direct product operations on `A × V`, the `iff`
  characterization of representations by the anti-dendriform axioms on `A × V`, and the bundled
  semi-direct product carrier `Semidirect lSucc rSucc lPrec rPrec` equipped with
  `AntiDendriformRing` and `AntiDendriformModule R` instances under
  `[Fact (IsRepresentation lSucc rSucc lPrec rPrec)]`.
- `AntiDendriformModule.dualAction`, `AntiDendriformTotal.ofTotalLinearEquiv`,
  `AntiDendriformTotal.liftAction`: dual operator action `f ↦ f*` on `Module.Dual R V` and linear
  transfer of actions along `A ≃ₗ[R] AntiDendriformTotal A`.
- `AntiDendriformModule.IsRepresentation.isAssocBimodule_neg`,
  `AntiDendriformModule.IsRepresentation.isAssocBimodule_dot`,
  `AntiDendriformModule.IsRepresentation.dual`,
  `AntiDendriformModule.IsRepresentation.isAssocBimodule_dual_neg`,
  `AntiDendriformModule.IsRepresentation.isAssocBimodule_dual_dot`: all five parts of the induced
  associative bimodule and dual representation correspondence.
- `AntiDendriformModule.isRepresentation_regular`,
  `AntiDendriformModule.isRepresentation_coadjoint`,
  `AntiDendriformModule.isAssocBimodule_regular_neg`,
  `AntiDendriformModule.isAssocBimodule_regular_dot`,
  `AntiDendriformModule.isAssocBimodule_coadjoint_neg`,
  `AntiDendriformModule.isAssocBimodule_coadjoint_dot`: the regular and coadjoint representations of
  an anti-dendriform algebra and their induced associative bimodules.
- `AntiDendriformModule.IsOOperator`, `AntiDendriformModule.oOperatorSucc`,
  `AntiDendriformModule.oOperatorPrec`, `AntiDendriform.OOperatorAlgebra`: anti-dendriform
  O-operators, reduction to associative O-operators on `AntiDendriformTotal A`, induced
  anti-dendriform algebra structure on `V`, and homomorphism property of `T`.
- `AntiDendriform.exists_nonzero_isRepresentation`, `AntiDendriform.exists_not_isRepresentation`,
  `AntiDendriform.exists_nonzero_isOOperator`, `AntiDendriform.exists_not_isOOperator`:
  `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

namespace AntiDendriformTotal

section EquivIdentities

/-- Left inverse identity for `AntiDendriformTotal.ofTotal`. -/
@[grind =] theorem ofTotal_symm_ofTotal {A : Type*} (x : A) :
    ofTotal.symm (ofTotal x) = x := ofTotal.left_inv x

/-- Right inverse identity for `AntiDendriformTotal.ofTotal`. -/
@[grind =] theorem ofTotal_ofTotal_symm {A : Type*} (x : AntiDendriformTotal A) :
    ofTotal (ofTotal.symm x) = x := ofTotal.right_inv x

end EquivIdentities

section LinearTransfer
variable (R A : Type*) [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- Canonical `R`-linear equivalence between an anti-dendriform `R`-algebra `A` and its associated
total associative `R`-algebra `AntiDendriformTotal A`. -/
def ofTotalLinearEquiv : A ≃ₗ[R] AntiDendriformTotal A where
  toFun := ofTotal
  invFun := ofTotal.symm
  left_inv := ofTotal.left_inv
  right_inv := ofTotal.right_inv
  map_add' x y := ofTotal.symm.injective <| by simp only [ofTotal_symm_ofTotal, symm_add]
  map_smul' r x := ofTotal.symm.injective <| by
    simp only [RingHom.id_apply, ofTotal_symm_ofTotal, symm_smul]

/-- Definitional formula for `AntiDendriformTotal.ofTotalLinearEquiv`. -/
theorem ofTotalLinearEquiv_def :
    (ofTotalLinearEquiv R A : A → AntiDendriformTotal A) = ofTotal := rfl

@[simp, grind =] theorem ofTotalLinearEquiv_apply (x : A) :
    ofTotalLinearEquiv R A x = ofTotal x := rfl
@[simp, grind =] theorem ofTotalLinearEquiv_symm_apply (x : AntiDendriformTotal A) :
    (ofTotalLinearEquiv R A).symm x = ofTotal.symm x := rfl

variable {R A}
variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Transport an `R`-linear operator family `A →ₗ[R] Module.End R V` across `ofTotal.symm` to an
`R`-linear operator family `AntiDendriformTotal A →ₗ[R] Module.End R V`. -/
def liftAction (f : A →ₗ[R] Module.End R V) : AntiDendriformTotal A →ₗ[R] Module.End R V :=
  f ∘ₗ (ofTotalLinearEquiv R A).symm.toLinearMap

/-- Definitional formula for `AntiDendriformTotal.liftAction`. -/
theorem liftAction_def (f : A →ₗ[R] Module.End R V) :
    liftAction f = f ∘ₗ (ofTotalLinearEquiv R A).symm.toLinearMap := rfl

@[simp, grind =] theorem liftAction_apply (f : A →ₗ[R] Module.End R V) (x : AntiDendriformTotal A) :
    liftAction f x = f (ofTotal.symm x) := rfl
/-- Evaluating `liftAction f` at `ofTotal x` recovers `f x`. -/
@[grind =] theorem liftAction_ofTotal (f : A →ₗ[R] Module.End R V) (x : A) :
    liftAction f (ofTotal x) = f x := by simp only [liftAction_apply, ofTotal_symm_ofTotal]
@[simp, grind =] theorem liftAction_zero : liftAction (0 : A →ₗ[R] Module.End R V) = 0 := by
  ext x v; simp
@[simp, grind =] theorem liftAction_add (f g : A →ₗ[R] Module.End R V) :
    liftAction (f + g) = liftAction f + liftAction g := by ext x v; simp
@[simp, grind =] theorem liftAction_neg (f : A →ₗ[R] Module.End R V) :
    liftAction (-f) = -liftAction f := by ext x v; simp

end LinearTransfer

end AntiDendriformTotal

namespace AntiDendriformModule

open AntiDendriformRing

/-! ### 1. Representations of Anti-Dendriform Algebras -/

section Representation
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]

/-- A quadruple of `R`-linear maps `lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V` is a
*representation* (or *bimodule*) of the anti-dendriform `R`-algebra `A` on `V` if it satisfies the
identities `(R1)`–`(R6)` for all `x, y : A`. -/
def IsRepresentation (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) : Prop :=
  (∀ x y : A, lSucc x ∘ₗ lSucc y = -lSucc (dot x y) ∧
    -lSucc (dot x y) = -lPrec x ∘ₗ (lSucc y + lPrec y) ∧
    -lPrec x ∘ₗ (lSucc y + lPrec y) = lPrec (prec x y)) ∧
  (∀ x y : A, rSucc (succ x y) = -rSucc y ∘ₗ (rSucc x + rPrec x) ∧
    -rSucc y ∘ₗ (rSucc x + rPrec x) = -rPrec (dot x y) ∧
    -rPrec (dot x y) = rPrec y ∘ₗ rPrec x) ∧
  (∀ x y : A, lSucc x ∘ₗ rSucc y = -rSucc y ∘ₗ (lSucc x + lPrec x) ∧
    -rSucc y ∘ₗ (lSucc x + lPrec x) = -lPrec x ∘ₗ (rSucc y + rPrec y) ∧
    -lPrec x ∘ₗ (rSucc y + rPrec y) = rPrec y ∘ₗ lPrec x) ∧
  (∀ x y : A, lPrec (succ x y) = lSucc x ∘ₗ lPrec y) ∧
  (∀ x y : A, rPrec y ∘ₗ rSucc x = rSucc (prec x y)) ∧
  (∀ x y : A, rPrec y ∘ₗ lSucc x = lSucc x ∘ₗ rPrec y)

/-- Definitional formula for `AntiDendriformModule.IsRepresentation`. -/
theorem isRepresentation_def (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) :
    IsRepresentation lSucc rSucc lPrec rPrec =
      ((∀ x y : A, lSucc x ∘ₗ lSucc y = -lSucc (dot x y) ∧
        -lSucc (dot x y) = -lPrec x ∘ₗ (lSucc y + lPrec y) ∧
        -lPrec x ∘ₗ (lSucc y + lPrec y) = lPrec (prec x y)) ∧
      (∀ x y : A, rSucc (succ x y) = -rSucc y ∘ₗ (rSucc x + rPrec x) ∧
        -rSucc y ∘ₗ (rSucc x + rPrec x) = -rPrec (dot x y) ∧
        -rPrec (dot x y) = rPrec y ∘ₗ rPrec x) ∧
      (∀ x y : A, lSucc x ∘ₗ rSucc y = -rSucc y ∘ₗ (lSucc x + lPrec x) ∧
        -rSucc y ∘ₗ (lSucc x + lPrec x) = -lPrec x ∘ₗ (rSucc y + rPrec y) ∧
        -lPrec x ∘ₗ (rSucc y + rPrec y) = rPrec y ∘ₗ lPrec x) ∧
      (∀ x y : A, lPrec (succ x y) = lSucc x ∘ₗ lPrec y) ∧
      (∀ x y : A, rPrec y ∘ₗ rSucc x = rSucc (prec x y)) ∧
      (∀ x y : A, rPrec y ∘ₗ lSucc x = lSucc x ∘ₗ rPrec y)) := rfl

@[simp, grind =] theorem isRepresentation_iff {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V} :
    IsRepresentation lSucc rSucc lPrec rPrec ↔
      (∀ x y : A, lSucc x ∘ₗ lSucc y = -lSucc (dot x y) ∧
        -lSucc (dot x y) = -lPrec x ∘ₗ (lSucc y + lPrec y) ∧
        -lPrec x ∘ₗ (lSucc y + lPrec y) = lPrec (prec x y)) ∧
      (∀ x y : A, rSucc (succ x y) = -rSucc y ∘ₗ (rSucc x + rPrec x) ∧
        -rSucc y ∘ₗ (rSucc x + rPrec x) = -rPrec (dot x y) ∧
        -rPrec (dot x y) = rPrec y ∘ₗ rPrec x) ∧
      (∀ x y : A, lSucc x ∘ₗ rSucc y = -rSucc y ∘ₗ (lSucc x + lPrec x) ∧
        -rSucc y ∘ₗ (lSucc x + lPrec x) = -lPrec x ∘ₗ (rSucc y + rPrec y) ∧
        -lPrec x ∘ₗ (rSucc y + rPrec y) = rPrec y ∘ₗ lPrec x) ∧
      (∀ x y : A, lPrec (succ x y) = lSucc x ∘ₗ lPrec y) ∧
      (∀ x y : A, rPrec y ∘ₗ rSucc x = rSucc (prec x y)) ∧
      (∀ x y : A, rPrec y ∘ₗ lSucc x = lSucc x ∘ₗ rPrec y) := Iff.rfl

/-- The trivial zero action `(0, 0, 0, 0)` is a representation of `A` on `V`. -/
theorem isRepresentation_zero : IsRepresentation (0 : A →ₗ[R] Module.End R V) 0 0 0 :=
  ⟨fun _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ ↦ ⟨by simp, by simp, by simp⟩,
   fun _ _ ↦ ⟨by simp, by simp, by simp⟩, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

namespace IsRepresentation
variable {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}

/-- Chain `(R1)` of a representation. -/
theorem r1 (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lSucc x ∘ₗ lSucc y = -lSucc (dot x y) ∧ -lSucc (dot x y) = -lPrec x ∘ₗ (lSucc y + lPrec y) ∧
    -lPrec x ∘ₗ (lSucc y + lPrec y) = lPrec (prec x y) := h.1 x y

/-- Chain `(R2)` of a representation. -/
theorem r2 (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rSucc (succ x y) = -rSucc y ∘ₗ (rSucc x + rPrec x) ∧
    -rSucc y ∘ₗ (rSucc x + rPrec x) = -rPrec (dot x y) ∧
    -rPrec (dot x y) = rPrec y ∘ₗ rPrec x := h.2.1 x y

/-- Chain `(R3)` of a representation. -/
theorem r3 (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lSucc x ∘ₗ rSucc y = -rSucc y ∘ₗ (lSucc x + lPrec x) ∧
    -rSucc y ∘ₗ (lSucc x + lPrec x) = -lPrec x ∘ₗ (rSucc y + rPrec y) ∧
    -lPrec x ∘ₗ (rSucc y + rPrec y) = rPrec y ∘ₗ lPrec x := h.2.2.1 x y

/-- Identity `(R4)`: `lPrec (succ x y) = lSucc x ∘ₗ lPrec y`. -/
theorem lPrec_succ (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lPrec (succ x y) = lSucc x ∘ₗ lPrec y := h.2.2.2.1 x y

/-- Identity `(R5)`: `rPrec y ∘ₗ rSucc x = rSucc (prec x y)`. -/
theorem rPrec_comp_rSucc (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rPrec y ∘ₗ rSucc x = rSucc (prec x y) := h.2.2.2.2.1 x y

/-- Identity `(R6)`: `rPrec y ∘ₗ lSucc x = lSucc x ∘ₗ rPrec y`. -/
theorem rPrec_comp_lSucc (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rPrec y ∘ₗ lSucc x = lSucc x ∘ₗ rPrec y := h.2.2.2.2.2 x y

/-- `(R1)`: `lSucc x ∘ₗ lSucc y = -lSucc (dot x y)`. -/
theorem lSucc_comp_lSucc (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lSucc x ∘ₗ lSucc y = -lSucc (dot x y) := (h.r1 x y).1

/-- `(R1)`: `lSucc (dot x y) = -(lSucc x ∘ₗ lSucc y)`. -/
theorem lSucc_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lSucc (dot x y) = -(lSucc x ∘ₗ lSucc y) := by rw [h.lSucc_comp_lSucc, neg_neg]

/-- `(R1)`: `lPrec x ∘ₗ (lSucc y + lPrec y) = lSucc (dot x y)`. -/
theorem lPrec_comp_lDot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lPrec x ∘ₗ (lSucc y + lPrec y) = lSucc (dot x y) := neg_injective (h.r1 x y).2.1.symm

/-- `(R1)`: `lSucc x ∘ₗ lSucc y = lPrec (prec x y)`. -/
theorem lSucc_comp_lSucc_eq_lPrec_prec (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lSucc x ∘ₗ lSucc y = lPrec (prec x y) :=
  ((h.r1 x y).1.trans (h.r1 x y).2.1).trans (h.r1 x y).2.2

/-- `(R1)`: `lPrec (prec x y) = -lSucc (dot x y)`. -/
theorem lPrec_prec_eq_neg_lSucc_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lPrec (prec x y) = -lSucc (dot x y) := ((h.r1 x y).2.1.trans (h.r1 x y).2.2).symm

/-- `(R2)`: `rSucc (succ x y) = -(rSucc y ∘ₗ (rSucc x + rPrec x))`. -/
theorem rSucc_succ (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rSucc (succ x y) = -(rSucc y ∘ₗ (rSucc x + rPrec x)) := (h.r2 x y).1

/-- `(R2)`: `rSucc (succ x y) = -rPrec (dot x y)`. -/
theorem rSucc_succ_eq_neg_rPrec_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rSucc (succ x y) = -rPrec (dot x y) := (h.r2 x y).1.trans (h.r2 x y).2.1

/-- `(R2)`: `rSucc (succ x y) = rPrec y ∘ₗ rPrec x`. -/
theorem rSucc_succ_eq_rPrec_comp_rPrec (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rSucc (succ x y) = rPrec y ∘ₗ rPrec x :=
  ((h.r2 x y).1.trans (h.r2 x y).2.1).trans (h.r2 x y).2.2

/-- `(R2)`: `rPrec y ∘ₗ rPrec x = -rPrec (dot x y)`. -/
theorem rPrec_comp_rPrec (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rPrec y ∘ₗ rPrec x = -rPrec (dot x y) := (h.r2 x y).2.2.symm

/-- `(R2)`: `rPrec (dot x y) = -(rPrec y ∘ₗ rPrec x)`. -/
theorem rPrec_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rPrec (dot x y) = -(rPrec y ∘ₗ rPrec x) := by rw [h.rPrec_comp_rPrec, neg_neg]

/-- `(R2)`: `rSucc y ∘ₗ (rSucc x + rPrec x) = rPrec (dot x y)`. -/
theorem rSucc_comp_rDot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rSucc y ∘ₗ (rSucc x + rPrec x) = rPrec (dot x y) := neg_injective (h.r2 x y).2.1

/-- `(R3)`: `lSucc x ∘ₗ rSucc y = -(rSucc y ∘ₗ (lSucc x + lPrec x))`. -/
theorem lSucc_comp_rSucc (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lSucc x ∘ₗ rSucc y = -(rSucc y ∘ₗ (lSucc x + lPrec x)) := (h.r3 x y).1

/-- `(R3)`: `lSucc x ∘ₗ rSucc y = -(lPrec x ∘ₗ (rSucc y + rPrec y))`. -/
theorem lSucc_comp_rSucc_eq_neg_lPrec_comp_rDot (h : IsRepresentation lSucc rSucc lPrec rPrec)
    (x y : A) : lSucc x ∘ₗ rSucc y = -(lPrec x ∘ₗ (rSucc y + rPrec y)) :=
  (h.r3 x y).1.trans (h.r3 x y).2.1

/-- `(R3)`: `lSucc x ∘ₗ rSucc y = rPrec y ∘ₗ lPrec x`. -/
theorem lSucc_comp_rSucc_eq_rPrec_comp_lPrec (h : IsRepresentation lSucc rSucc lPrec rPrec)
    (x y : A) : lSucc x ∘ₗ rSucc y = rPrec y ∘ₗ lPrec x :=
  ((h.r3 x y).1.trans (h.r3 x y).2.1).trans (h.r3 x y).2.2

/-- `(R3)`: `rSucc y ∘ₗ (lSucc x + lPrec x) = lPrec x ∘ₗ (rSucc y + rPrec y)`. -/
theorem rSucc_comp_lDot_eq_lPrec_comp_rDot (h : IsRepresentation lSucc rSucc lPrec rPrec)
    (x y : A) : rSucc y ∘ₗ (lSucc x + lPrec x) = lPrec x ∘ₗ (rSucc y + rPrec y) :=
  neg_injective (h.r3 x y).2.1

/-- `(R3)`: `lPrec x ∘ₗ (rSucc y + rPrec y) = -(rPrec y ∘ₗ lPrec x)`. -/
theorem lPrec_comp_rDot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    lPrec x ∘ₗ (rSucc y + rPrec y) = -(rPrec y ∘ₗ lPrec x) := neg_eq_iff_eq_neg.mp (h.r3 x y).2.2

/-- `(R3)`: `rSucc y ∘ₗ (lSucc x + lPrec x) = -(rPrec y ∘ₗ lPrec x)`. -/
theorem rSucc_comp_lDot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    rSucc y ∘ₗ (lSucc x + lPrec x) = -(rPrec y ∘ₗ lPrec x) := by
  rw [h.rSucc_comp_lDot_eq_lPrec_comp_rDot, h.lPrec_comp_rDot]

/-- Pointwise `(R1)`: `lSucc x (lSucc y v) = -lSucc (dot x y) v`. -/
theorem lSucc_lSucc_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    lSucc x (lSucc y v) = -lSucc (dot x y) v := DFunLike.congr_fun (h.lSucc_comp_lSucc x y) v
/-- Pointwise `(R1)`: `lPrec x (lSucc y v + lPrec y v) = lSucc (dot x y) v`. -/
theorem lPrec_lDot_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    lPrec x (lSucc y v + lPrec y v) = lSucc (dot x y) v :=
  DFunLike.congr_fun (h.lPrec_comp_lDot x y) v
/-- Pointwise `(R1)`: `lSucc x (lSucc y v) = lPrec (prec x y) v`. -/
theorem lSucc_lSucc_eq_lPrec_prec_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A)
    (v : V) : lSucc x (lSucc y v) = lPrec (prec x y) v :=
  DFunLike.congr_fun (h.lSucc_comp_lSucc_eq_lPrec_prec x y) v
/-- Pointwise `(R2)`: `rSucc (succ x y) v = -rSucc y (rSucc x v + rPrec x v)`. -/
theorem rSucc_succ_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    rSucc (succ x y) v = -rSucc y (rSucc x v + rPrec x v) :=
  DFunLike.congr_fun (h.rSucc_succ x y) v
/-- Pointwise `(R2)`: `rSucc (succ x y) v = -rPrec (dot x y) v`. -/
theorem rSucc_succ_eq_neg_rPrec_dot_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A)
    (v : V) : rSucc (succ x y) v = -rPrec (dot x y) v :=
  DFunLike.congr_fun (h.rSucc_succ_eq_neg_rPrec_dot x y) v
/-- Pointwise `(R2)`: `rSucc (succ x y) v = rPrec y (rPrec x v)`. -/
theorem rSucc_succ_eq_rPrec_rPrec_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A)
    (v : V) : rSucc (succ x y) v = rPrec y (rPrec x v) :=
  DFunLike.congr_fun (h.rSucc_succ_eq_rPrec_comp_rPrec x y) v
/-- Pointwise `(R3)`: `lSucc x (rSucc y v) = -rSucc y (lSucc x v + lPrec x v)`. -/
theorem lSucc_rSucc_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    lSucc x (rSucc y v) = -rSucc y (lSucc x v + lPrec x v) :=
  DFunLike.congr_fun (h.lSucc_comp_rSucc x y) v
/-- Pointwise `(R3)`: `lSucc x (rSucc y v) = -lPrec x (rSucc y v + rPrec y v)`. -/
theorem lSucc_rSucc_eq_neg_lPrec_rDot_apply (h : IsRepresentation lSucc rSucc lPrec rPrec)
    (x y : A) (v : V) : lSucc x (rSucc y v) = -lPrec x (rSucc y v + rPrec y v) :=
  DFunLike.congr_fun (h.lSucc_comp_rSucc_eq_neg_lPrec_comp_rDot x y) v
/-- Pointwise `(R3)`: `lSucc x (rSucc y v) = rPrec y (lPrec x v)`. -/
theorem lSucc_rSucc_eq_rPrec_lPrec_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A)
    (v : V) : lSucc x (rSucc y v) = rPrec y (lPrec x v) :=
  DFunLike.congr_fun (h.lSucc_comp_rSucc_eq_rPrec_comp_lPrec x y) v
/-- Pointwise `(R4)`: `lPrec (succ x y) v = lSucc x (lPrec y v)`. -/
theorem lPrec_succ_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    lPrec (succ x y) v = lSucc x (lPrec y v) := DFunLike.congr_fun (h.lPrec_succ x y) v
/-- Pointwise `(R5)`: `rPrec y (rSucc x v) = rSucc (prec x y) v`. -/
theorem rPrec_rSucc_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    rPrec y (rSucc x v) = rSucc (prec x y) v := DFunLike.congr_fun (h.rPrec_comp_rSucc x y) v
/-- Pointwise `(R6)`: `rPrec y (lSucc x v) = lSucc x (rPrec y v)`. -/
theorem rPrec_lSucc_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    rPrec y (lSucc x v) = lSucc x (rPrec y v) := DFunLike.congr_fun (h.rPrec_comp_lSucc x y) v

/-- Total left action formula: `(lSucc + lPrec) (dot x y) = lSucc x ∘ₗ lPrec y`. -/
theorem lDot_dot_eq_lSucc_comp_lPrec (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    (lSucc + lPrec) (dot x y) = lSucc x ∘ₗ lPrec y := by
  rw [LinearMap.add_apply, dot_def x y, map_add lPrec, h.lPrec_succ x y, ← dot_def x y,
    h.lPrec_prec_eq_neg_lSucc_dot x y]; abel

/-- Total left action composition:
`(lSucc x + lPrec x) ∘ₗ (lSucc y + lPrec y) = lSucc x ∘ₗ lPrec y`. -/
theorem lDot_comp_lDot_eq_lSucc_comp_lPrec (h : IsRepresentation lSucc rSucc lPrec rPrec)
    (x y : A) : (lSucc x + lPrec x) ∘ₗ (lSucc y + lPrec y) = lSucc x ∘ₗ lPrec y := by
  rw [LinearMap.add_comp, h.lPrec_comp_lDot x y, LinearMap.comp_add, h.lSucc_dot x y]; abel

/-- Total left action multiplicativity:
`(lSucc + lPrec) (dot x y) = (lSucc x + lPrec x) ∘ₗ (lSucc y + lPrec y)`. -/
theorem lDot_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    (lSucc + lPrec) (dot x y) = (lSucc x + lPrec x) ∘ₗ (lSucc y + lPrec y) := by
  rw [h.lDot_dot_eq_lSucc_comp_lPrec, h.lDot_comp_lDot_eq_lSucc_comp_lPrec]

/-- Total right action formula: `(rSucc + rPrec) (dot x y) = rPrec y ∘ₗ rSucc x`. -/
theorem rDot_dot_eq_rPrec_comp_rSucc (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    (rSucc + rPrec) (dot x y) = rPrec y ∘ₗ rSucc x := by
  rw [LinearMap.add_apply, dot_def x y, map_add rSucc, ← dot_def x y,
    h.rSucc_succ_eq_neg_rPrec_dot x y, ← h.rPrec_comp_rSucc x y]; abel

/-- Total right action composition:
`(rSucc y + rPrec y) ∘ₗ (rSucc x + rPrec x) = rPrec y ∘ₗ rSucc x`. -/
theorem rDot_comp_rDot_eq_rPrec_comp_rSucc (h : IsRepresentation lSucc rSucc lPrec rPrec)
    (x y : A) : (rSucc y + rPrec y) ∘ₗ (rSucc x + rPrec x) = rPrec y ∘ₗ rSucc x := by
  rw [LinearMap.add_comp, h.rSucc_comp_rDot x y, LinearMap.comp_add, h.rPrec_dot x y]; abel

/-- Total right action anti-multiplicativity:
`(rSucc + rPrec) (dot x y) = (rSucc y + rPrec y) ∘ₗ (rSucc x + rPrec x)`. -/
theorem rDot_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    (rSucc + rPrec) (dot x y) = (rSucc y + rPrec y) ∘ₗ (rSucc x + rPrec x) := by
  rw [h.rDot_dot_eq_rPrec_comp_rSucc, h.rDot_comp_rDot_eq_rPrec_comp_rSucc]

/-- Derived identity `(R7)`: the total right action `rSucc y + rPrec y` commutes with the total
left action `lSucc x + lPrec x`, both equalling `lSucc x ∘ₗ rPrec y`. -/
theorem rDot_comp_lDot (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) :
    (rSucc y + rPrec y) ∘ₗ (lSucc x + lPrec x) =
      (lSucc x + lPrec x) ∘ₗ (rSucc y + rPrec y) := by
  have hlhs : (rSucc y + rPrec y) ∘ₗ (lSucc x + lPrec x) = lSucc x ∘ₗ rPrec y := by
    rw [LinearMap.add_comp, h.rSucc_comp_lDot x y, LinearMap.comp_add, h.rPrec_comp_lSucc x y]; abel
  have hrhs : (lSucc x + lPrec x) ∘ₗ (rSucc y + rPrec y) = lSucc x ∘ₗ rPrec y := by
    rw [LinearMap.add_comp, h.lPrec_comp_rDot x y, LinearMap.comp_add,
      h.lSucc_comp_rSucc_eq_rPrec_comp_lPrec x y]; abel
  rw [hlhs, hrhs]

/-- Pointwise `(R7)` commutativity of the total left and right actions. -/
theorem rDot_lDot_apply (h : IsRepresentation lSucc rSucc lPrec rPrec) (x y : A) (v : V) :
    (rSucc y + rPrec y) ((lSucc x + lPrec x) v) =
      (lSucc x + lPrec x) ((rSucc y + rPrec y) v) :=
  DFunLike.congr_fun (h.rDot_comp_lDot x y) v

end IsRepresentation

/-! ### 2. Semi-Direct Product Characterization -/

/-- The semi-direct `R`-bilinear `succ` operation `⪰` on `A × V`:
`(x, a) ⪰ (y, b) = (x ≻ y, lSucc x b + rSucc y a)`. -/
def semidirectSucc (lSucc rSucc : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  LinearMap.mk₂ R (fun u v : A × V ↦ (succ u.1 v.1, lSucc u.1 v.2 + rSucc v.1 u.2))
    (fun _ _ _ ↦ by ext <;> simp [add_succ]; abel)
    (fun _ _ _ ↦ by ext <;> simp [smul_succ, smul_add])
    (fun _ _ _ ↦ by ext <;> simp [succ_add]; abel)
    (fun _ _ _ ↦ by ext <;> simp [succ_smul, smul_add])

/-- Definitional formula for `AntiDendriformModule.semidirectSucc`. -/
theorem semidirectSucc_def (lSucc rSucc : A →ₗ[R] Module.End R V) (x y : A) (a b : V) :
    semidirectSucc lSucc rSucc (x, a) (y, b) = (succ x y, lSucc x b + rSucc y a) := rfl

@[simp, grind =] theorem semidirectSucc_apply (lSucc rSucc : A →ₗ[R] Module.End R V) (u v : A × V) :
    semidirectSucc lSucc rSucc u v = (succ u.1 v.1, lSucc u.1 v.2 + rSucc v.1 u.2) := rfl

/-- The semi-direct `R`-bilinear `prec` operation `⪯` on `A × V`:
`(x, a) ⪯ (y, b) = (x ≺ y, lPrec x b + rPrec y a)`. -/
def semidirectPrec (lPrec rPrec : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  LinearMap.mk₂ R (fun u v : A × V ↦ (prec u.1 v.1, lPrec u.1 v.2 + rPrec v.1 u.2))
    (fun _ _ _ ↦ by ext <;> simp [add_prec]; abel)
    (fun _ _ _ ↦ by ext <;> simp [smul_prec, smul_add])
    (fun _ _ _ ↦ by ext <;> simp [prec_add]; abel)
    (fun _ _ _ ↦ by ext <;> simp [prec_smul, smul_add])

/-- Definitional formula for `AntiDendriformModule.semidirectPrec`. -/
theorem semidirectPrec_def (lPrec rPrec : A →ₗ[R] Module.End R V) (x y : A) (a b : V) :
    semidirectPrec lPrec rPrec (x, a) (y, b) = (prec x y, lPrec x b + rPrec y a) := rfl

@[simp, grind =] theorem semidirectPrec_apply (lPrec rPrec : A →ₗ[R] Module.End R V) (u v : A × V) :
    semidirectPrec lPrec rPrec u v = (prec u.1 v.1, lPrec u.1 v.2 + rPrec v.1 u.2) := rfl

/-- Total semi-direct multiplication `semidirectSucc + semidirectPrec` on `A × V`. -/
def semidirectDot (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) :=
  semidirectSucc lSucc rSucc + semidirectPrec lPrec rPrec

/-- Definitional formula for `AntiDendriformModule.semidirectDot`. -/
theorem semidirectDot_def (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) :
    semidirectDot lSucc rSucc lPrec rPrec =
      semidirectSucc lSucc rSucc + semidirectPrec lPrec rPrec := rfl

@[simp, grind =]
theorem semidirectDot_apply (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) (u v : A × V) :
    semidirectDot lSucc rSucc lPrec rPrec u v =
      (dot u.1 v.1, (lSucc u.1 v.2 + lPrec u.1 v.2) + (rSucc v.1 u.2 + rPrec v.1 u.2)) := by
  ext
  · simp [semidirectDot_def, dot_def]
  · simp only [semidirectDot_def, LinearMap.add_apply, Prod.snd_add, semidirectSucc_apply,
      semidirectPrec_apply]
    abel

/-- **Semi-direct product characterization**: `(A × V, semidirectSucc, semidirectPrec)` satisfies
the anti-dendriform identities `(A1)` and `(A2)` if and only if `(lSucc, rSucc, lPrec, rPrec)` is
a representation of `A` on `V`. -/
theorem isRepresentation_iff_semidirect {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V} :
    IsRepresentation lSucc rSucc lPrec rPrec ↔
      (∀ u v w : A × V, semidirectSucc lSucc rSucc u (semidirectSucc lSucc rSucc v w) =
        -semidirectSucc lSucc rSucc
          (semidirectPrec lPrec rPrec u v + semidirectSucc lSucc rSucc u v) w) ∧
      (∀ u v w : A × V, semidirectSucc lSucc rSucc u (semidirectSucc lSucc rSucc v w) =
        -semidirectPrec lPrec rPrec u
          (semidirectPrec lPrec rPrec v w + semidirectSucc lSucc rSucc v w)) ∧
      (∀ u v w : A × V, semidirectSucc lSucc rSucc u (semidirectSucc lSucc rSucc v w) =
        semidirectPrec lPrec rPrec (semidirectPrec lPrec rPrec u v) w) ∧
      (∀ u v w : A × V, semidirectPrec lPrec rPrec (semidirectSucc lSucc rSucc u v) w =
        semidirectSucc lSucc rSucc u (semidirectPrec lPrec rPrec v w)) := by
  constructor
  · intro h
    refine ⟨fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_,
      fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩
    · ext
      · exact succ_succ x y z
      · change lSucc x (lSucc y c + rSucc z b) + rSucc (succ y z) a =
            -(lSucc (prec x y + succ x y) c +
              rSucc z ((lPrec x b + rPrec y a) + (lSucc x b + rSucc y a)))
        have hxy : prec x y + succ x y = dot x y := by rw [dot_def, add_comm]
        have hrhs : rSucc z ((lPrec x b + rPrec y a) + (lSucc x b + rSucc y a)) =
            rSucc z (lSucc x b + lPrec x b) + rSucc z (rSucc y a + rPrec y a) := by
          simp only [map_add]; abel
        rw [map_add (lSucc x), hxy, hrhs, h.lSucc_lSucc_apply x y c,
          h.lSucc_rSucc_apply x z b, h.rSucc_succ_apply y z a]; abel
    · ext
      · exact succ_eq_neg_prec_dot x y z
      · change lSucc x (lSucc y c + rSucc z b) + rSucc (succ y z) a =
            -(lPrec x ((lPrec y c + rPrec z b) + (lSucc y c + rSucc z b)) +
              rPrec (prec y z + succ y z) a)
        have hyz : prec y z + succ y z = dot y z := by rw [dot_def, add_comm]
        have hrhs : lPrec x ((lPrec y c + rPrec z b) + (lSucc y c + rSucc z b)) =
            lPrec x (lSucc y c + lPrec y c) + lPrec x (rSucc z b + rPrec z b) := by
          simp only [map_add]; abel
        rw [map_add (lSucc x), hyz, hrhs, h.lPrec_lDot_apply x y c, h.lSucc_lSucc_apply x y c,
          h.lSucc_rSucc_eq_neg_lPrec_rDot_apply x z b,
          h.rSucc_succ_eq_neg_rPrec_dot_apply y z a]; abel
    · ext
      · exact prec_prec x y z
      · simp only [semidirectSucc_apply, semidirectPrec_apply, map_add]
        rw [h.lSucc_lSucc_eq_lPrec_prec_apply x y c, h.lSucc_rSucc_eq_rPrec_lPrec_apply x z b,
          h.rSucc_succ_eq_rPrec_rPrec_apply y z a]; abel
    · ext
      · exact succ_prec x y z
      · simp only [semidirectSucc_apply, semidirectPrec_apply, map_add]
        rw [h.lPrec_succ_apply x y c, h.rPrec_lSucc_apply x z b, h.rPrec_rSucc_apply y z a]; abel
  · rintro ⟨ha1_1, ha1_2, ha1_3, ha2⟩
    have hs1 := fun x y z : A ↦ fun a b c : V ↦ congrArg Prod.snd (ha1_1 (x, a) (y, b) (z, c))
    have hs2 := fun x y z : A ↦ fun a b c : V ↦ congrArg Prod.snd (ha1_2 (x, a) (y, b) (z, c))
    have hs3 := fun x y z : A ↦ fun a b c : V ↦ congrArg Prod.snd (ha1_3 (x, a) (y, b) (z, c))
    have hs4 := fun x y z : A ↦ fun a b c : V ↦ congrArg Prod.snd (ha2 (x, a) (y, b) (z, c))
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
      fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have e1 : lSucc x ∘ₗ lSucc y = -lSucc (dot x y) := by
        ext v; have h0 : lSucc x (lSucc y v) = -lSucc (prec x y + succ x y) v := by
          simpa using hs1 x y 0 0 0 v
        rw [add_comm (prec x y) (succ x y), ← dot_def] at h0; exact h0
      have e2 : lSucc x ∘ₗ lSucc y = -lPrec x ∘ₗ (lSucc y + lPrec y) := by
        ext v; have h0 : lSucc x (lSucc y v) = -lPrec x (lPrec y v + lSucc y v) := by
          simpa using hs2 x y 0 0 0 v
        rw [add_comm (lPrec y v) (lSucc y v)] at h0; exact h0
      have e3 : lSucc x ∘ₗ lSucc y = lPrec (prec x y) := by ext v; simpa using hs3 x y 0 0 0 v
      exact ⟨e1, e1.symm.trans e2, e2.symm.trans e3⟩
    · have e1 : rSucc (succ x y) = -rSucc y ∘ₗ (rSucc x + rPrec x) := by
        ext v; have h0 : rSucc (succ x y) v = -rSucc y (rPrec x v + rSucc x v) := by
          simpa using hs1 0 x y v 0 0
        rw [add_comm (rPrec x v) (rSucc x v)] at h0; exact h0
      have e2 : rSucc (succ x y) = -rPrec (dot x y) := by
        ext v; have h0 : rSucc (succ x y) v = -rPrec (prec x y + succ x y) v := by
          simpa using hs2 0 x y v 0 0
        rw [add_comm (prec x y) (succ x y), ← dot_def] at h0; exact h0
      have e3 : rSucc (succ x y) = rPrec y ∘ₗ rPrec x := by ext v; simpa using hs3 0 x y v 0 0
      exact ⟨e1, e1.symm.trans e2, e2.symm.trans e3⟩
    · have e1 : lSucc x ∘ₗ rSucc y = -rSucc y ∘ₗ (lSucc x + lPrec x) := by
        ext v; have h0 : lSucc x (rSucc y v) = -rSucc y (lPrec x v + lSucc x v) := by
          simpa using hs1 x 0 y 0 v 0
        rw [add_comm (lPrec x v) (lSucc x v)] at h0; exact h0
      have e2 : lSucc x ∘ₗ rSucc y = -lPrec x ∘ₗ (rSucc y + rPrec y) := by
        ext v; have h0 : lSucc x (rSucc y v) = -lPrec x (rPrec y v + rSucc y v) := by
          simpa using hs2 x 0 y 0 v 0
        rw [add_comm (rPrec y v) (rSucc y v)] at h0; exact h0
      have e3 : lSucc x ∘ₗ rSucc y = rPrec y ∘ₗ lPrec x := by ext v; simpa using hs3 x 0 y 0 v 0
      exact ⟨e1, e1.symm.trans e2, e2.symm.trans e3⟩
    · ext v; simpa using hs4 x y 0 0 0 v
    · ext v; simpa using hs4 0 x y v 0 0
    · ext v; simpa using hs4 x 0 y 0 v 0

end Representation
end AntiDendriformModule

namespace AntiDendriform

section SemidirectCarrier
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]

/-- Bundled semi-direct product carrier `A ⋉ V` associated to four `R`-linear maps
`lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V`. -/
@[ext]
structure Semidirect (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) where
  /-- First component in `A`. -/
  fst : A
  /-- Second component in `V`. -/
  snd : V

namespace Semidirect
variable {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}

instance instZero : Zero (Semidirect lSucc rSucc lPrec rPrec) := ⟨⟨0, 0⟩⟩
instance instInhabited : Inhabited (Semidirect lSucc rSucc lPrec rPrec) := ⟨0⟩
instance instAdd : Add (Semidirect lSucc rSucc lPrec rPrec) :=
  ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
instance instNeg : Neg (Semidirect lSucc rSucc lPrec rPrec) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩
instance instSub : Sub (Semidirect lSucc rSucc lPrec rPrec) :=
  ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
instance instSMulNat : SMul ℕ (Semidirect lSucc rSucc lPrec rPrec) :=
  ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩
instance instSMulInt : SMul ℤ (Semidirect lSucc rSucc lPrec rPrec) :=
  ⟨fun z u ↦ ⟨z • u.fst, z • u.snd⟩⟩
instance instSMul : SMul R (Semidirect lSucc rSucc lPrec rPrec) :=
  ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : Semidirect lSucc rSucc lPrec rPrec).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : Semidirect lSucc rSucc lPrec rPrec).snd = 0 := rfl
@[simp, grind =] theorem add_fst (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (u + v).fst = u.fst + v.fst := rfl
@[simp, grind =] theorem add_snd (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (u + v).snd = u.snd + v.snd := rfl
@[simp, grind =] theorem neg_fst (u : Semidirect lSucc rSucc lPrec rPrec) :
    (-u).fst = -u.fst := rfl
@[simp, grind =] theorem neg_snd (u : Semidirect lSucc rSucc lPrec rPrec) :
    (-u).snd = -u.snd := rfl
@[simp, grind =] theorem sub_fst (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (u - v).fst = u.fst - v.fst := rfl
@[simp, grind =] theorem sub_snd (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (u - v).snd = u.snd - v.snd := rfl
@[simp] theorem nsmul_fst (n : ℕ) (u : Semidirect lSucc rSucc lPrec rPrec) :
    (n • u).fst = n • u.fst := rfl
@[simp] theorem nsmul_snd (n : ℕ) (u : Semidirect lSucc rSucc lPrec rPrec) :
    (n • u).snd = n • u.snd := rfl
@[simp] theorem zsmul_fst (z : ℤ) (u : Semidirect lSucc rSucc lPrec rPrec) :
    (z • u).fst = z • u.fst := rfl
@[simp] theorem zsmul_snd (z : ℤ) (u : Semidirect lSucc rSucc lPrec rPrec) :
    (z • u).snd = z • u.snd := rfl
@[simp, grind =] theorem smul_fst (c : R) (u : Semidirect lSucc rSucc lPrec rPrec) :
    (c • u).fst = c • u.fst := rfl
@[simp, grind =] theorem smul_snd (c : R) (u : Semidirect lSucc rSucc lPrec rPrec) :
    (c • u).snd = c • u.snd := rfl

/-- Equality in `Semidirect` from equality of underlying pairs in `A × V`. -/
theorem ext_of_prod {u v : Semidirect lSucc rSucc lPrec rPrec}
    (h : (u.fst, u.snd) = (v.fst, v.snd)) : u = v :=
  Semidirect.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Additive abelian group structure on `Semidirect lSucc rSucc lPrec rPrec`. -/
instance instAddCommGroup : AddCommGroup (Semidirect lSucc rSucc lPrec rPrec) :=
  Function.Injective.addCommGroup (fun u ↦ (u.fst, u.snd)) (fun _ _ ↦ ext_of_prod)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Semidirect lSucc rSucc lPrec rPrec`. -/
instance instModule : Module R (Semidirect lSucc rSucc lPrec rPrec) :=
  Function.Injective.module R
    { toFun := fun u ↦ (u.fst, u.snd), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ext_of_prod) (fun _ _ ↦ rfl)

variable (lSucc rSucc lPrec rPrec) in
/-- Canonical `R`-linear equivalence `Semidirect lSucc rSucc lPrec rPrec ≃ₗ[R] A × V`. -/
def toProdEquiv : Semidirect lSucc rSucc lPrec rPrec ≃ₗ[R] A × V :=
  { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem toProdEquiv_apply (u : Semidirect lSucc rSucc lPrec rPrec) :
    toProdEquiv lSucc rSucc lPrec rPrec u = (u.fst, u.snd) := rfl
@[simp, grind =] theorem toProdEquiv_symm_fst (p : A × V) :
    ((toProdEquiv lSucc rSucc lPrec rPrec).symm p).fst = p.1 := rfl
@[simp, grind =] theorem toProdEquiv_symm_snd (p : A × V) :
    ((toProdEquiv lSucc rSucc lPrec rPrec).symm p).snd = p.2 := rfl

variable (lSucc rSucc lPrec rPrec) in
/-- First projection `Semidirect lSucc rSucc lPrec rPrec →ₗ[R] A`. -/
def fstLinearMap : Semidirect lSucc rSucc lPrec rPrec →ₗ[R] A :=
  { toFun := fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem fstLinearMap_apply (u : Semidirect lSucc rSucc lPrec rPrec) :
    fstLinearMap lSucc rSucc lPrec rPrec u = u.fst := rfl

variable (lSucc rSucc lPrec rPrec) in
/-- Second projection `Semidirect lSucc rSucc lPrec rPrec →ₗ[R] V`. -/
def sndLinearMap : Semidirect lSucc rSucc lPrec rPrec →ₗ[R] V :=
  { toFun := snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem sndLinearMap_apply (u : Semidirect lSucc rSucc lPrec rPrec) :
    sndLinearMap lSucc rSucc lPrec rPrec u = u.snd := rfl

variable (lSucc rSucc lPrec rPrec) in
/-- Canonical left `R`-linear inclusion `x ↦ (x, 0)` of `A` into `Semidirect`. -/
def inl : A →ₗ[R] Semidirect lSucc rSucc lPrec rPrec :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inl_fst (x : A) : (inl lSucc rSucc lPrec rPrec x).fst = x := rfl
@[simp, grind =] theorem inl_snd (x : A) : (inl lSucc rSucc lPrec rPrec x).snd = 0 := rfl

variable (lSucc rSucc lPrec rPrec) in
/-- Canonical right `R`-linear inclusion `v ↦ (0, v)` of `V` into `Semidirect`. -/
def inr : V →ₗ[R] Semidirect lSucc rSucc lPrec rPrec :=
  { toFun := fun v ↦ ⟨0, v⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

@[simp, grind =] theorem inr_fst (v : V) : (inr lSucc rSucc lPrec rPrec v).fst = 0 := rfl
@[simp, grind =] theorem inr_snd (v : V) : (inr lSucc rSucc lPrec rPrec v).snd = v := rfl

/-- Decomposition `u = inl u.fst + inr u.snd` in `Semidirect`. -/
theorem inl_fst_add_inr_snd (u : Semidirect lSucc rSucc lPrec rPrec) :
    inl lSucc rSucc lPrec rPrec u.fst + inr lSucc rSucc lPrec rPrec u.snd = u := by ext <;> simp

end Semidirect
end SemidirectCarrier
end AntiDendriform

namespace AntiDendriformModule

section SemidirectAlgebra
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]
  {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}

/-- Explicit `AntiDendriformRing` constructor on `AntiDendriform.Semidirect lSucc rSucc lPrec rPrec`
from a representation `h : IsRepresentation lSucc rSucc lPrec rPrec`. -/
@[instance_reducible]
def IsRepresentation.semidirectAntiDendriformRing
    (h : IsRepresentation lSucc rSucc lPrec rPrec) :
    AntiDendriformRing (AntiDendriform.Semidirect lSucc rSucc lPrec rPrec) where
  prec u v := ⟨AntiDendriformRing.prec u.fst v.fst, lPrec u.fst v.snd + rPrec v.fst u.snd⟩
  succ u v := ⟨AntiDendriformRing.succ u.fst v.fst, lSucc u.fst v.snd + rSucc v.fst u.snd⟩
  add_prec u v w := AntiDendriform.Semidirect.ext_of_prod <| congrArg (fun f ↦ f (w.fst, w.snd))
    (map_add (semidirectPrec lPrec rPrec) (u.fst, u.snd) (v.fst, v.snd))
  prec_add u v w := AntiDendriform.Semidirect.ext_of_prod <|
    map_add (semidirectPrec lPrec rPrec (u.fst, u.snd)) (v.fst, v.snd) (w.fst, w.snd)
  add_succ u v w := AntiDendriform.Semidirect.ext_of_prod <| congrArg (fun f ↦ f (w.fst, w.snd))
    (map_add (semidirectSucc lSucc rSucc) (u.fst, u.snd) (v.fst, v.snd))
  succ_add u v w := AntiDendriform.Semidirect.ext_of_prod <|
    map_add (semidirectSucc lSucc rSucc (u.fst, u.snd)) (v.fst, v.snd) (w.fst, w.snd)
  succ_succ u v w := AntiDendriform.Semidirect.ext_of_prod <|
    (isRepresentation_iff_semidirect.mp h).1 (u.fst, u.snd) (v.fst, v.snd) (w.fst, w.snd)
  succ_eq_neg_prec_dot u v w := AntiDendriform.Semidirect.ext_of_prod <|
    (isRepresentation_iff_semidirect.mp h).2.1 (u.fst, u.snd) (v.fst, v.snd) (w.fst, w.snd)
  prec_prec u v w := AntiDendriform.Semidirect.ext_of_prod <|
    (isRepresentation_iff_semidirect.mp h).2.2.1 (u.fst, u.snd) (v.fst, v.snd) (w.fst, w.snd)
  succ_prec u v w := AntiDendriform.Semidirect.ext_of_prod <|
    (isRepresentation_iff_semidirect.mp h).2.2.2 (u.fst, u.snd) (v.fst, v.snd) (w.fst, w.snd)

/-- Explicit `AntiDendriformModule R` constructor on
`AntiDendriform.Semidirect lSucc rSucc lPrec rPrec` from a representation `h`. -/
@[instance_reducible]
def IsRepresentation.semidirectAntiDendriformModule
    (h : IsRepresentation lSucc rSucc lPrec rPrec) :
    @AntiDendriformModule R (AntiDendriform.Semidirect lSucc rSucc lPrec rPrec) _
      h.semidirectAntiDendriformRing :=
  let _ := h.semidirectAntiDendriformRing
  { toModule := inferInstance
    smul_prec := fun r u v ↦ AntiDendriform.Semidirect.ext_of_prod <|
      congrArg (fun f ↦ f (v.fst, v.snd)) (map_smul (semidirectPrec lPrec rPrec) r (u.fst, u.snd))
    prec_smul := fun r u v ↦ AntiDendriform.Semidirect.ext_of_prod <|
      map_smul (semidirectPrec lPrec rPrec (u.fst, u.snd)) r (v.fst, v.snd)
    smul_succ := fun r u v ↦ AntiDendriform.Semidirect.ext_of_prod <|
      congrArg (fun f ↦ f (v.fst, v.snd)) (map_smul (semidirectSucc lSucc rSucc) r (u.fst, u.snd))
    succ_smul := fun r u v ↦ AntiDendriform.Semidirect.ext_of_prod <|
      map_smul (semidirectSucc lSucc rSucc (u.fst, u.snd)) r (v.fst, v.snd) }

end SemidirectAlgebra

end AntiDendriformModule

namespace AntiDendriform.Semidirect

section Instances
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]
  {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}
  [hRep : Fact (AntiDendriformModule.IsRepresentation lSucc rSucc lPrec rPrec)]

/-- Automatic `AntiDendriformRing` instance on `Semidirect lSucc rSucc lPrec rPrec` when
`[Fact (IsRepresentation lSucc rSucc lPrec rPrec)]` is available. -/
instance instAntiDendriformRing : AntiDendriformRing (Semidirect lSucc rSucc lPrec rPrec) :=
  hRep.out.semidirectAntiDendriformRing

/-- Automatic `AntiDendriformModule R` instance on `Semidirect lSucc rSucc lPrec rPrec` when
`[Fact (IsRepresentation lSucc rSucc lPrec rPrec)]` is available. -/
instance instAntiDendriformModule : AntiDendriformModule R (Semidirect lSucc rSucc lPrec rPrec) :=
  hRep.out.semidirectAntiDendriformModule

@[simp, grind =] theorem succ_fst (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (AntiDendriformRing.succ u v).fst = AntiDendriformRing.succ u.fst v.fst := rfl
@[simp, grind =] theorem succ_snd (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (AntiDendriformRing.succ u v).snd = lSucc u.fst v.snd + rSucc v.fst u.snd := rfl
@[simp, grind =] theorem prec_fst (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (AntiDendriformRing.prec u v).fst = AntiDendriformRing.prec u.fst v.fst := rfl
@[simp, grind =] theorem prec_snd (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (AntiDendriformRing.prec u v).snd = lPrec u.fst v.snd + rPrec v.fst u.snd := rfl
@[simp, grind =] theorem dot_fst (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (AntiDendriformRing.dot u v).fst = AntiDendriformRing.dot u.fst v.fst := rfl
@[simp, grind =] theorem dot_snd (u v : Semidirect lSucc rSucc lPrec rPrec) :
    (AntiDendriformRing.dot u v).snd =
      (lSucc u.fst v.snd + lPrec u.fst v.snd) + (rSucc v.fst u.snd + rPrec v.fst u.snd) := by
  simp only [AntiDendriformRing.dot_def, add_snd, succ_snd, prec_snd]; abel

/-- The left inclusion `inl` is an anti-dendriform algebra homomorphism `A →ₗ[R] A ⋉ V`. -/
theorem inl_isAntiDendriformHom : (inl lSucc rSucc lPrec rPrec).IsAntiDendriformHom :=
  ⟨fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩

/-- The first projection `fstLinearMap` is an anti-dendriform algebra homomorphism
`A ⋉ V →ₗ[R] A`. -/
theorem fstLinearMap_isAntiDendriformHom :
    (fstLinearMap lSucc rSucc lPrec rPrec).IsAntiDendriformHom := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem inl_succ_inr (x : A) (v : V) :
    AntiDendriformRing.succ (inl lSucc rSucc lPrec rPrec x) (inr lSucc rSucc lPrec rPrec v) =
      inr lSucc rSucc lPrec rPrec (lSucc x v) := by ext <;> simp
@[simp, grind =] theorem inr_succ_inl (v : V) (y : A) :
    AntiDendriformRing.succ (inr lSucc rSucc lPrec rPrec v) (inl lSucc rSucc lPrec rPrec y) =
      inr lSucc rSucc lPrec rPrec (rSucc y v) := by ext <;> simp
@[simp, grind =] theorem inl_prec_inr (x : A) (v : V) :
    AntiDendriformRing.prec (inl lSucc rSucc lPrec rPrec x) (inr lSucc rSucc lPrec rPrec v) =
      inr lSucc rSucc lPrec rPrec (lPrec x v) := by ext <;> simp
@[simp, grind =] theorem inr_prec_inl (v : V) (y : A) :
    AntiDendriformRing.prec (inr lSucc rSucc lPrec rPrec v) (inl lSucc rSucc lPrec rPrec y) =
      inr lSucc rSucc lPrec rPrec (rPrec y v) := by ext <;> simp
@[simp, grind =] theorem inr_succ_inr (v w : V) :
    AntiDendriformRing.succ (inr lSucc rSucc lPrec rPrec v) (inr lSucc rSucc lPrec rPrec w) = 0 :=
  by ext <;> simp
@[simp, grind =] theorem inr_prec_inr (v w : V) :
    AntiDendriformRing.prec (inr lSucc rSucc lPrec rPrec v) (inr lSucc rSucc lPrec rPrec w) = 0 :=
  by ext <;> simp

/-- The embedded fiber `LinearMap.range inr` is a two-sided anti-dendriform ideal of `A ⋉ V`. -/
theorem range_inr_isAntiDendriformIdeal :
    (LinearMap.range (inr lSucc rSucc lPrec rPrec)).IsAntiDendriformIdeal := by
  rw [Submodule.isAntiDendriformIdeal_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ u ⟨v, rfl⟩; exact ⟨rSucc u.fst v, by ext <;> simp⟩
  · rintro u _ ⟨v, rfl⟩; exact ⟨lSucc u.fst v, by ext <;> simp⟩
  · rintro _ u ⟨v, rfl⟩; exact ⟨rPrec u.fst v, by ext <;> simp⟩
  · rintro u _ ⟨v, rfl⟩; exact ⟨lPrec u.fst v, by ext <;> simp⟩

end Instances

end AntiDendriform.Semidirect

namespace AntiDendriformModule

open AntiDendriformRing

/-! ### 3. Dual Operator Helper and Induced Associative / Dual Representations -/

section DualAction
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Dual operator family `f* : A →ₗ[R] Module.End R (Module.Dual R V)` defined by
`(dualAction f x ξ) v = ξ (f x v)` (that is, `Module.Dual.transpose ∘ₗ f`). -/
def dualAction (f : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  Module.Dual.transpose ∘ₗ f

/-- Definitional formula for `AntiDendriformModule.dualAction`. -/
theorem dualAction_def (f : A →ₗ[R] Module.End R V) :
    dualAction f = Module.Dual.transpose ∘ₗ f := rfl

@[simp, grind =]
theorem dualAction_apply (f : A →ₗ[R] Module.End R V) (x : A) (ξ : Module.Dual R V) (v : V) :
    dualAction f x ξ v = ξ (f x v) := rfl

/-- Pointwise identity `dualAction f x = (f x).dualMap`. -/
theorem dualAction_eq_dualMap (f : A →ₗ[R] Module.End R V) (x : A) :
    dualAction f x = (f x).dualMap := rfl

@[simp, grind =] theorem dualAction_zero : dualAction (0 : A →ₗ[R] Module.End R V) = 0 := by
  ext x ξ v; simp
@[simp, grind =] theorem dualAction_add (f g : A →ₗ[R] Module.End R V) :
    dualAction (f + g) = dualAction f + dualAction g := by ext x ξ v; simp
@[simp, grind =] theorem dualAction_neg (f : A →ₗ[R] Module.End R V) :
    dualAction (-f) = -dualAction f := by ext x ξ v; simp
@[simp, grind =] theorem dualAction_sub (f g : A →ₗ[R] Module.End R V) :
    dualAction (f - g) = dualAction f - dualAction g := by ext x ξ v; simp

/-- Contravariance of `dualAction` under operator composition:
`(dualAction f x) ∘ₗ (dualAction g y) = ((g y) ∘ₗ (f x)).dualMap`. -/
theorem dualAction_comp (f g : A →ₗ[R] Module.End R V) (x y : A) :
    dualAction f x ∘ₗ dualAction g y = ((g y) ∘ₗ (f x)).dualMap := rfl

end DualAction

section InducedAndDual
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]

/-- Compatibility between `Module.Dual.transpose` and `AntiDendriformTotal.liftAction`. -/
theorem transpose_comp_liftAction (f : A →ₗ[R] Module.End R V) :
    Module.Dual.transpose ∘ₗ AntiDendriformTotal.liftAction f =
      AntiDendriformTotal.liftAction (dualAction f) := by ext x ξ v; rfl

namespace IsRepresentation
variable {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}

/-- Part (1): if `(lSucc, rSucc, lPrec, rPrec)` is a representation of `A` on `V`, then
`(-lSucc, -rPrec)` induces an associative bimodule on `AntiDendriformTotal A`. -/
theorem isAssocBimodule_neg (h : IsRepresentation lSucc rSucc lPrec rPrec) :
    NonUnitalAlgebra.IsAssocBimodule
      (AntiDendriformTotal.liftAction (-lSucc))
      (AntiDendriformTotal.liftAction (-rPrec)) := by
  rw [NonUnitalAlgebra.isAssocBimodule_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [AntiDendriformTotal.liftAction_apply, LinearMap.neg_apply,
      AntiDendriformTotal.symm_mul, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
    exact (h.lSucc_comp_lSucc (AntiDendriformTotal.ofTotal.symm x)
      (AntiDendriformTotal.ofTotal.symm y)).symm
  · simp only [AntiDendriformTotal.liftAction_apply, LinearMap.neg_apply,
      AntiDendriformTotal.symm_mul, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
    exact (h.rPrec_comp_rPrec (AntiDendriformTotal.ofTotal.symm x)
      (AntiDendriformTotal.ofTotal.symm y)).symm
  · simp only [AntiDendriformTotal.liftAction_apply, LinearMap.neg_apply,
      LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
    exact (h.rPrec_comp_lSucc (AntiDendriformTotal.ofTotal.symm x)
      (AntiDendriformTotal.ofTotal.symm y)).symm

/-- Part (2): if `(lSucc, rSucc, lPrec, rPrec)` is a representation of `A` on `V`, then
`(lSucc + lPrec, rSucc + rPrec)` induces an associative bimodule on `AntiDendriformTotal A`. -/
theorem isAssocBimodule_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) :
    NonUnitalAlgebra.IsAssocBimodule (AntiDendriformTotal.liftAction (lSucc + lPrec))
      (AntiDendriformTotal.liftAction (rSucc + rPrec)) := by
  rw [NonUnitalAlgebra.isAssocBimodule_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [AntiDendriformTotal.liftAction_apply, AntiDendriformTotal.symm_mul]
    exact h.lDot_dot (AntiDendriformTotal.ofTotal.symm x) (AntiDendriformTotal.ofTotal.symm y)
  · simp only [AntiDendriformTotal.liftAction_apply, AntiDendriformTotal.symm_mul]
    exact h.rDot_dot (AntiDendriformTotal.ofTotal.symm x) (AntiDendriformTotal.ofTotal.symm y)
  · exact (h.rDot_comp_lDot (AntiDendriformTotal.ofTotal.symm x)
      (AntiDendriformTotal.ofTotal.symm y)).symm

private lemma dualMap_congr_apply {f g : Module.End R V} (hfg : f = g)
    (ξ : Module.Dual R V) (v : V) : ξ (f v) = ξ (g v) := by rw [hfg]

/-- Part (3) (**Dual representation**): if `(lSucc, rSucc, lPrec, rPrec)` is a representation of
`A` on `V`, then `(-(dualAction rPrec + dualAction rSucc), dualAction lPrec, dualAction rSucc,
-(dualAction lPrec + dualAction lSucc))` is a representation of `A` on `Module.Dual R V`. -/
theorem dual (h : IsRepresentation lSucc rSucc lPrec rPrec) :
    IsRepresentation (-(dualAction rPrec + dualAction rSucc)) (dualAction lPrec)
      (dualAction rSucc) (-(dualAction lPrec + dualAction lSucc)) := by
  have hswapR : rPrec + rSucc = rSucc + rPrec := add_comm _ _
  have hswapL : lPrec + lSucc = lSucc + lPrec := add_comm _ _
  refine ⟨fun x y ↦ ⟨?_, ?_, ?_⟩, fun x y ↦ ⟨?_, ?_, ?_⟩, fun x y ↦ ⟨?_, ?_, ?_⟩,
    fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext ξ v; have hd := dualMap_congr_apply (h.rDot_dot x y) ξ v
    simp only [hswapR, ← dualAction_add, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, dualAction_apply, map_neg, map_add, neg_neg] at hd ⊢; exact hd.symm
  · ext ξ v; have hd := dualMap_congr_apply (h.rDot_dot_eq_rPrec_comp_rSucc x y) ξ v
    simp only [hswapR, ← dualAction_add, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, dualAction_apply, map_neg, map_add] at hd ⊢; rw [← hd]; abel
  · ext ξ v; have hd := dualMap_congr_apply (h.rPrec_comp_rSucc x y) ξ v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, dualAction_apply,
      map_neg, map_add] at hd ⊢; rw [← hd]; abel
  · ext ξ v; have hd := dualMap_congr_apply (h.lPrec_succ x y) ξ v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, dualAction_apply,
      map_neg, map_add] at hd ⊢; rw [hd]; abel
  · ext ξ v; have hd := dualMap_congr_apply (h.lDot_dot_eq_lSucc_comp_lPrec x y) ξ v
    simp only [hswapL, ← dualAction_add, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, dualAction_apply, map_neg, map_add] at hd ⊢; rw [← hd]; abel
  · ext ξ v; have hd := dualMap_congr_apply (h.lDot_dot x y) ξ v
    simp only [hswapL, ← dualAction_add, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, dualAction_apply, map_neg, map_add, neg_neg] at hd ⊢; exact hd
  · ext ξ v; have hd := dualMap_congr_apply (h.lPrec_comp_rDot y x) ξ v
    simp only [hswapR, ← dualAction_add, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, dualAction_apply, map_neg, map_add] at hd ⊢
    have hneg : -(ξ (lPrec y (rSucc x v)) + ξ (lPrec y (rPrec x v))) =
        ξ (rPrec x (lPrec y v)) := by rw [hd, neg_neg]
    rw [hneg]; abel
  · ext ξ v; have hd := dualMap_congr_apply (h.lSucc_comp_rSucc_eq_rPrec_comp_lPrec y x) ξ v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, dualAction_apply,
      map_neg, map_add] at hd ⊢; rw [hd]; abel
  · ext ξ v
    have hd := dualMap_congr_apply (h.rSucc_comp_lDot y x) ξ v
    have hd2 := dualMap_congr_apply (h.lSucc_comp_rSucc_eq_rPrec_comp_lPrec y x) ξ v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, dualAction_apply,
      map_neg, map_add] at hd hd2 ⊢
    have hsum : ξ (rSucc x (lPrec y v)) + ξ (rSucc x (lSucc y v)) =
        -ξ (rPrec x (lPrec y v)) := by rw [← hd]; abel
    rw [hd2, hsum]; abel
  · ext ξ v
    have hd1 := dualMap_congr_apply (h.rSucc_succ_eq_neg_rPrec_dot x y) ξ v
    have hd2 := dualMap_congr_apply (h.rSucc_comp_rDot x y) ξ v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, dualAction_apply,
      map_neg, map_add] at hd1 hd2 ⊢; rw [hd1, ← hd2]; abel
  · ext ξ v
    have hd1 := dualMap_congr_apply (h.lPrec_comp_lDot x y) ξ v
    have hd2 := dualMap_congr_apply (h.lPrec_prec_eq_neg_lSucc_dot x y) ξ v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, dualAction_apply,
      map_neg, map_add] at hd1 hd2 ⊢; rw [hd2, ← hd1]; abel
  · ext ξ v; have hd := dualMap_congr_apply (h.rDot_comp_lDot y x) ξ v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, dualAction_apply,
      map_neg, map_add] at hd ⊢
    have hl : -(-(ξ (rPrec x (lPrec y v)) + ξ (rPrec x (lSucc y v))) +
        -(ξ (rSucc x (lPrec y v)) + ξ (rSucc x (lSucc y v)))) =
        (ξ (rSucc x (lSucc y v)) + ξ (rPrec x (lSucc y v))) +
          (ξ (rSucc x (lPrec y v)) + ξ (rPrec x (lPrec y v))) := by abel
    have hr : -(-(ξ (lPrec y (rPrec x v)) + ξ (lPrec y (rSucc x v))) +
        -(ξ (lSucc y (rPrec x v)) + ξ (lSucc y (rSucc x v)))) =
        (ξ (lSucc y (rSucc x v)) + ξ (lPrec y (rSucc x v))) +
          (ξ (lSucc y (rPrec x v)) + ξ (lPrec y (rPrec x v))) := by abel
    rw [hl, hr, hd]

/-- Part (4): for any representation `(lSucc, rSucc, lPrec, rPrec)` of `A` on `V`, the pair
`(-dualAction rPrec, -dualAction lSucc)` induces an associative bimodule on
`AntiDendriformTotal A`. -/
theorem isAssocBimodule_dual_neg (h : IsRepresentation lSucc rSucc lPrec rPrec) :
    NonUnitalAlgebra.IsAssocBimodule (AntiDendriformTotal.liftAction (-dualAction rPrec))
      (AntiDendriformTotal.liftAction (-dualAction lSucc)) := by
  simpa only [dualAction_neg, transpose_comp_liftAction] using h.isAssocBimodule_neg.dual

/-- Part (5): for any representation `(lSucc, rSucc, lPrec, rPrec)` of `A` on `V`, the pair
`(dualAction rPrec + dualAction rSucc, dualAction lPrec + dualAction lSucc)` induces an associative
bimodule on `AntiDendriformTotal A`. -/
theorem isAssocBimodule_dual_dot (h : IsRepresentation lSucc rSucc lPrec rPrec) :
    NonUnitalAlgebra.IsAssocBimodule
      (AntiDendriformTotal.liftAction (dualAction rPrec + dualAction rSucc))
      (AntiDendriformTotal.liftAction (dualAction lPrec + dualAction lSucc)) := by
  have hd := h.isAssocBimodule_dot.dual
  rw [transpose_comp_liftAction, transpose_comp_liftAction, dualAction_add, dualAction_add,
    add_comm (dualAction rSucc) (dualAction rPrec),
    add_comm (dualAction lSucc) (dualAction lPrec)] at hd
  exact hd

end IsRepresentation
end InducedAndDual

/-! ### 4. Regular and Coadjoint Representations -/

section RegularRepresentation
variable (R A : Type*) [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- The **regular representation** `(lSucc R, rSucc R, lPrec R, rPrec R)` of an anti-dendriform
`R`-algebra `A` on itself. -/
theorem isRepresentation_regular :
    IsRepresentation (lSucc R (A := A)) (rSucc R) (lPrec R) (rPrec R) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y ↦ lPrec_succ R x y, fun x y ↦ rPrec_comp_rSucc R x y, fun x y ↦ rPrec_comp_lSucc R x y⟩
  · have hldot : lSucc R y + lPrec R y = lDot R y :=
      (DFunLike.congr_fun (lDot_eq_lSucc_add_lPrec R) y).symm
    refine ⟨lSucc_comp_lSucc R x y, ?_, ?_⟩
    · rw [hldot]; change -(lSucc R (dot x y)) = -((lPrec R x).comp (lDot R y))
      rw [lPrec_comp_lDot R x y]
    · rw [hldot]; ext z; simp [AntiDendriformRing.prec_dot_eq_neg_prec_prec]
  · have hrdot : rSucc R x + rPrec R x = rDot R x :=
      (DFunLike.congr_fun (rDot_eq_rSucc_add_rPrec R) x).symm
    refine ⟨?_, ?_, (rPrec_comp_rPrec R x y).symm⟩
    · rw [hrdot]; exact rSucc_succ R x y
    · rw [hrdot]; ext z; simp [AntiDendriformRing.succ_dot_eq_prec_dot]
  · have hldot : lSucc R x + lPrec R x = lDot R x :=
      (DFunLike.congr_fun (lDot_eq_lSucc_add_lPrec R) x).symm
    have hrdot : rSucc R y + rPrec R y = rDot R y :=
      (DFunLike.congr_fun (rDot_eq_rSucc_add_rPrec R) y).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hldot]; exact lSucc_comp_rSucc R x y
    · rw [hldot, hrdot]; ext z; simp [AntiDendriformRing.succ_dot_eq_prec_dot]
    · rw [hrdot]; ext z; simp [AntiDendriformRing.prec_dot_eq_neg_prec_prec]

/-- The **coadjoint (dual regular) representation** of an anti-dendriform `R`-algebra `A` on
`Module.Dual R A`. -/
theorem isRepresentation_coadjoint :
    IsRepresentation (-(dualAction (rPrec R (A := A)) + dualAction (rSucc R)))
      (dualAction (lPrec R)) (dualAction (rSucc R))
      (-(dualAction (lPrec R) + dualAction (lSucc R))) :=
  (isRepresentation_regular R A).dual

/-- Associative bimodule `(-lSucc R, -rPrec R)` of `AntiDendriformTotal A` on `A`. -/
theorem isAssocBimodule_regular_neg :
    NonUnitalAlgebra.IsAssocBimodule (AntiDendriformTotal.liftAction (-lSucc R (A := A)))
      (AntiDendriformTotal.liftAction (-rPrec R (A := A))) :=
  (isRepresentation_regular R A).isAssocBimodule_neg

/-- Associative bimodule `(lDot R, rDot R)` of `AntiDendriformTotal A` on `A`. -/
theorem isAssocBimodule_regular_dot :
    NonUnitalAlgebra.IsAssocBimodule (AntiDendriformTotal.liftAction (lDot R (A := A)))
      (AntiDendriformTotal.liftAction (rDot R (A := A))) := by
  rw [lDot_eq_lSucc_add_lPrec R, rDot_eq_rSucc_add_rPrec R]
  exact (isRepresentation_regular R A).isAssocBimodule_dot

/-- Dual associative bimodule `(-rPrec*, -lSucc*)` of `AntiDendriformTotal A` on
`Module.Dual R A` (governing the operator form of the AD-YBE). -/
theorem isAssocBimodule_coadjoint_neg :
    NonUnitalAlgebra.IsAssocBimodule
      (AntiDendriformTotal.liftAction (-dualAction (rPrec R (A := A))))
      (AntiDendriformTotal.liftAction (-dualAction (lSucc R (A := A)))) :=
  (isRepresentation_regular R A).isAssocBimodule_dual_neg

/-- Dual associative bimodule `(rPrec* + rSucc*, lPrec* + lSucc*)` of `AntiDendriformTotal A` on
`Module.Dual R A`. -/
theorem isAssocBimodule_coadjoint_dot :
    NonUnitalAlgebra.IsAssocBimodule
      (AntiDendriformTotal.liftAction (dualAction (rPrec R (A := A)) + dualAction (rSucc R)))
      (AntiDendriformTotal.liftAction (dualAction (lPrec R (A := A)) + dualAction (lSucc R))) :=
  (isRepresentation_regular R A).isAssocBimodule_dual_dot

end RegularRepresentation

/-! ### 5. Anti-Dendriform O-Operators -/

section OOperator
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]

/-- An `R`-linear map `T : V →ₗ[R] A` is an *anti-dendriform O-operator* associated to
`lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V` if for all `u, v : V`,
`succ (T u) (T v) = T (lSucc (T u) v + rSucc (T v) u)` and
`prec (T u) (T v) = T (lPrec (T u) v + rPrec (T v) u)`. -/
def IsOOperator (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) : Prop :=
  (∀ u v : V, succ (T u) (T v) = T (lSucc (T u) v + rSucc (T v) u)) ∧
  (∀ u v : V, prec (T u) (T v) = T (lPrec (T u) v + rPrec (T v) u))

/-- Definitional formula for `AntiDendriformModule.IsOOperator`. -/
theorem isOOperator_def (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    IsOOperator lSucc rSucc lPrec rPrec T =
      ((∀ u v : V, succ (T u) (T v) = T (lSucc (T u) v + rSucc (T v) u)) ∧
      (∀ u v : V, prec (T u) (T v) = T (lPrec (T u) v + rPrec (T v) u))) := rfl

@[simp, grind =]
theorem isOOperator_iff {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A} :
    IsOOperator lSucc rSucc lPrec rPrec T ↔
      (∀ u v : V, succ (T u) (T v) = T (lSucc (T u) v + rSucc (T v) u)) ∧
      (∀ u v : V, prec (T u) (T v) = T (lPrec (T u) v + rPrec (T v) u)) := Iff.rfl

/-- The zero `R`-linear map `0 : V →ₗ[R] A` is an anti-dendriform O-operator for any operator
quadruple. -/
theorem isOOperator_zero (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) :
    IsOOperator lSucc rSucc lPrec rPrec (0 : V →ₗ[R] A) := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Induced `R`-bilinear `succ` operation `u ≻_T v = lSucc (T u) v + rSucc (T v) u` on `V`. -/
def oOperatorSucc (lSucc rSucc : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) : V →ₗ[R] V →ₗ[R] V :=
  NonUnitalAlgebra.oOperatorMul (AntiDendriformTotal.liftAction lSucc)
    (AntiDendriformTotal.liftAction rSucc)
    ((AntiDendriformTotal.ofTotalLinearEquiv R A).toLinearMap ∘ₗ T)

/-- Definitional formula for `AntiDendriformModule.oOperatorSucc`. -/
theorem oOperatorSucc_def (lSucc rSucc : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    oOperatorSucc lSucc rSucc T u v = lSucc (T u) v + rSucc (T v) u := by simp [oOperatorSucc]

@[simp, grind =]
theorem oOperatorSucc_apply (lSucc rSucc : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    oOperatorSucc lSucc rSucc T u v = lSucc (T u) v + rSucc (T v) u :=
  oOperatorSucc_def lSucc rSucc T u v

/-- Induced `R`-bilinear `prec` operation `u ≺_T v = lPrec (T u) v + rPrec (T v) u` on `V`. -/
def oOperatorPrec (lPrec rPrec : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) : V →ₗ[R] V →ₗ[R] V :=
  NonUnitalAlgebra.oOperatorMul (AntiDendriformTotal.liftAction lPrec)
    (AntiDendriformTotal.liftAction rPrec)
    ((AntiDendriformTotal.ofTotalLinearEquiv R A).toLinearMap ∘ₗ T)

/-- Definitional formula for `AntiDendriformModule.oOperatorPrec`. -/
theorem oOperatorPrec_def (lPrec rPrec : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    oOperatorPrec lPrec rPrec T u v = lPrec (T u) v + rPrec (T v) u := by simp [oOperatorPrec]

@[simp, grind =]
theorem oOperatorPrec_apply (lPrec rPrec : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    oOperatorPrec lPrec rPrec T u v = lPrec (T u) v + rPrec (T v) u :=
  oOperatorPrec_def lPrec rPrec T u v

namespace IsOOperator
variable {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}

/-- First O-operator identity: `succ (T u) (T v) = T (lSucc (T u) v + rSucc (T v) u)`. -/
theorem succ_apply (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v : V) :
    succ (T u) (T v) = T (lSucc (T u) v + rSucc (T v) u) := hT.1 u v

/-- Second O-operator identity: `prec (T u) (T v) = T (lPrec (T u) v + rPrec (T v) u)`. -/
theorem prec_apply (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v : V) :
    prec (T u) (T v) = T (lPrec (T u) v + rPrec (T v) u) := hT.2 u v

/-- Intertwining of `oOperatorSucc` with `succ` by `T`. -/
theorem map_oOperatorSucc (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v : V) :
    T (oOperatorSucc lSucc rSucc T u v) = succ (T u) (T v) := by
  rw [oOperatorSucc_apply, ← hT.succ_apply]
/-- Intertwining of `oOperatorPrec` with `prec` by `T`. -/
theorem map_oOperatorPrec (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v : V) :
    T (oOperatorPrec lPrec rPrec T u v) = prec (T u) (T v) := by
  rw [oOperatorPrec_apply, ← hT.prec_apply]

/-- Total product O-operator identity:
`dot (T u) (T v) = T ((lSucc + lPrec) (T u) v + (rSucc + rPrec) (T v) u)`. -/
theorem dot_apply (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v : V) :
    dot (T u) (T v) = T ((lSucc + lPrec) (T u) v + (rSucc + rPrec) (T v) u) := by
  rw [dot_def, hT.succ_apply, hT.prec_apply, ← map_add]
  congr 1; simp only [LinearMap.add_apply]; abel

/-- Every anti-dendriform O-operator `T : V →ₗ[R] A` associated to `(lSucc, rSucc, lPrec, rPrec)`
is an associative O-operator (`NonUnitalAlgebra.IsAssocOOperator`) for the total action
`(lSucc + lPrec, rSucc + rPrec)` on `AntiDendriformTotal A`. -/
theorem isAssocOOperator_dot (hT : IsOOperator lSucc rSucc lPrec rPrec T) :
    NonUnitalAlgebra.IsAssocOOperator
      (AntiDendriformTotal.liftAction (lSucc + lPrec))
      (AntiDendriformTotal.liftAction (rSucc + rPrec))
      ((AntiDendriformTotal.ofTotalLinearEquiv R A).toLinearMap ∘ₗ T) := by
  rw [NonUnitalAlgebra.isAssocOOperator_iff]; intro u v
  apply AntiDendriformTotal.ofTotal.symm.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    AntiDendriformTotal.ofTotalLinearEquiv_apply, AntiDendriformTotal.symm_mul,
    AntiDendriformTotal.ofTotal_symm_ofTotal, AntiDendriformTotal.liftAction_ofTotal]
  exact hT.dot_apply u v

end IsOOperator

namespace IsRepresentation
variable {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}

private lemma semidirectSucc_graph (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v : V) :
    semidirectSucc lSucc rSucc (T u, u) (T v, v) =
      (T (oOperatorSucc lSucc rSucc T u v), oOperatorSucc lSucc rSucc T u v) :=
  Prod.ext (hT.map_oOperatorSucc u v).symm (oOperatorSucc_apply lSucc rSucc T u v).symm

private lemma semidirectPrec_graph (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v : V) :
    semidirectPrec lPrec rPrec (T u, u) (T v, v) =
      (T (oOperatorPrec lPrec rPrec T u v), oOperatorPrec lPrec rPrec T u v) :=
  Prod.ext (hT.map_oOperatorPrec u v).symm (oOperatorPrec_apply lPrec rPrec T u v).symm

/-- First `(A1)` identity `u ≻ (v ≻ w) = -(u · v) ≻ w` for the O-operator product on `V`. -/
theorem oOperator_succ_succ (hRep : IsRepresentation lSucc rSucc lPrec rPrec)
    (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v w : V) :
    oOperatorSucc lSucc rSucc T u (oOperatorSucc lSucc rSucc T v w) =
      -oOperatorSucc lSucc rSucc T
        (oOperatorPrec lPrec rPrec T u v + oOperatorSucc lSucc rSucc T u v) w := by
  have h := congrArg Prod.snd
    ((isRepresentation_iff_semidirect.mp hRep).1 (T u, u) (T v, v) (T w, w))
  rw [semidirectSucc_graph hT, semidirectSucc_graph hT, semidirectPrec_graph hT,
    semidirectSucc_graph hT, Prod.mk_add_mk, ← map_add T, semidirectSucc_graph hT] at h
  exact h

/-- Second `(A1)` identity `u ≻ (v ≻ w) = -u ≺ (v · w)` for the O-operator product on `V`. -/
theorem oOperator_succ_eq_neg_prec_dot (hRep : IsRepresentation lSucc rSucc lPrec rPrec)
    (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v w : V) :
    oOperatorSucc lSucc rSucc T u (oOperatorSucc lSucc rSucc T v w) =
      -oOperatorPrec lPrec rPrec T u
        (oOperatorPrec lPrec rPrec T v w + oOperatorSucc lSucc rSucc T v w) := by
  have h := congrArg Prod.snd
    ((isRepresentation_iff_semidirect.mp hRep).2.1 (T u, u) (T v, v) (T w, w))
  rw [semidirectSucc_graph hT, semidirectSucc_graph hT, semidirectPrec_graph hT,
    Prod.mk_add_mk, ← map_add T, semidirectPrec_graph hT] at h
  exact h

/-- Third `(A1)` identity `u ≻ (v ≻ w) = (u ≺ v) ≺ w` for the O-operator product on `V`. -/
theorem oOperator_prec_prec (hRep : IsRepresentation lSucc rSucc lPrec rPrec)
    (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v w : V) :
    oOperatorSucc lSucc rSucc T u (oOperatorSucc lSucc rSucc T v w) =
      oOperatorPrec lPrec rPrec T (oOperatorPrec lPrec rPrec T u v) w := by
  have h := congrArg Prod.snd
    ((isRepresentation_iff_semidirect.mp hRep).2.2.1 (T u, u) (T v, v) (T w, w))
  rw [semidirectSucc_graph hT, semidirectSucc_graph hT, semidirectPrec_graph hT,
    semidirectPrec_graph hT] at h
  exact h

/-- Anti-dendriform identity `(A2)` `(u ≻ v) ≺ w = u ≻ (v ≺ w)` for the O-operator product. -/
theorem oOperator_succ_prec (hRep : IsRepresentation lSucc rSucc lPrec rPrec)
    (hT : IsOOperator lSucc rSucc lPrec rPrec T) (u v w : V) :
    oOperatorPrec lPrec rPrec T (oOperatorSucc lSucc rSucc T u v) w =
      oOperatorSucc lSucc rSucc T u (oOperatorPrec lPrec rPrec T v w) := by
  have h := congrArg Prod.snd
    ((isRepresentation_iff_semidirect.mp hRep).2.2.2 (T u, u) (T v, v) (T w, w))
  rw [semidirectSucc_graph hT, semidirectPrec_graph hT, semidirectPrec_graph hT,
    semidirectSucc_graph hT] at h
  exact h

/-- When `(lSucc, rSucc, lPrec, rPrec)` is a representation of `A` on `V` and `T : V →ₗ[R] A` is
an anti-dendriform O-operator, `V` inherits an `AntiDendriformRing` structure via
`u ≻_T v = lSucc (T u) v + rSucc (T v) u` and `u ≺_T v = lPrec (T u) v + rPrec (T v) u`. -/
@[instance_reducible]
def oOperatorAntiDendriformRing (hRep : IsRepresentation lSucc rSucc lPrec rPrec)
    (hT : IsOOperator lSucc rSucc lPrec rPrec T) : AntiDendriformRing V where
  prec u v := oOperatorPrec lPrec rPrec T u v
  succ u v := oOperatorSucc lSucc rSucc T u v
  add_prec u v w := congrArg (fun f ↦ f w) (map_add (oOperatorPrec lPrec rPrec T) u v)
  prec_add u v w := map_add (oOperatorPrec lPrec rPrec T u) v w
  add_succ u v w := congrArg (fun f ↦ f w) (map_add (oOperatorSucc lSucc rSucc T) u v)
  succ_add u v w := map_add (oOperatorSucc lSucc rSucc T u) v w
  succ_succ := hRep.oOperator_succ_succ hT
  succ_eq_neg_prec_dot := hRep.oOperator_succ_eq_neg_prec_dot hT
  prec_prec := hRep.oOperator_prec_prec hT
  succ_prec := hRep.oOperator_succ_prec hT

/-- Induced `AntiDendriformModule R V` structure from a representation `hRep` and an
anti-dendriform O-operator `hT`. -/
@[instance_reducible]
def oOperatorAntiDendriformModule (hRep : IsRepresentation lSucc rSucc lPrec rPrec)
    (hT : IsOOperator lSucc rSucc lPrec rPrec T) :
    @AntiDendriformModule R V _ (hRep.oOperatorAntiDendriformRing hT) :=
  let _ := hRep.oOperatorAntiDendriformRing hT
  { toModule := inferInstance
    smul_prec := fun r u v ↦ congrArg (fun f ↦ f v) (map_smul (oOperatorPrec lPrec rPrec T) r u)
    prec_smul := fun r u v ↦ map_smul (oOperatorPrec lPrec rPrec T u) r v
    smul_succ := fun r u v ↦ congrArg (fun f ↦ f v) (map_smul (oOperatorSucc lSucc rSucc T) r u)
    succ_smul := fun r u v ↦ map_smul (oOperatorSucc lSucc rSucc T u) r v }

end IsRepresentation
end OOperator

end AntiDendriformModule

namespace AntiDendriform

section OOperatorCarrier
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]

/-- Type wrapper equipping an `R`-module `V` with the sub-adjacent anti-dendriform algebra
structure induced by `(lSucc, rSucc, lPrec, rPrec)` and an anti-dendriform O-operator
`T : V →ₗ[R] A`. -/
@[ext]
structure OOperatorAlgebra (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) where
  /-- Underlying vector in `V`. -/
  val : V

namespace OOperatorAlgebra
variable {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}

instance instZero : Zero (OOperatorAlgebra lSucc rSucc lPrec rPrec T) := ⟨⟨0⟩⟩
instance instInhabited : Inhabited (OOperatorAlgebra lSucc rSucc lPrec rPrec T) := ⟨0⟩
instance instAdd : Add (OOperatorAlgebra lSucc rSucc lPrec rPrec T) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
instance instNeg : Neg (OOperatorAlgebra lSucc rSucc lPrec rPrec T) := ⟨fun u ↦ ⟨-u.val⟩⟩
instance instSub : Sub (OOperatorAlgebra lSucc rSucc lPrec rPrec T) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
instance instSMulNat : SMul ℕ (OOperatorAlgebra lSucc rSucc lPrec rPrec T) :=
  ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance instSMulInt : SMul ℤ (OOperatorAlgebra lSucc rSucc lPrec rPrec T) :=
  ⟨fun z u ↦ ⟨z • u.val⟩⟩
instance instSMul : SMul R (OOperatorAlgebra lSucc rSucc lPrec rPrec T) :=
  ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : OOperatorAlgebra lSucc rSucc lPrec rPrec T).val = 0 := rfl
@[simp, grind =] theorem add_val (u v : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (u + v).val = u.val + v.val := rfl
@[simp, grind =] theorem neg_val (u : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (-u).val = -u.val := rfl
@[simp, grind =] theorem sub_val (u v : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (u - v).val = u.val - v.val := rfl
@[simp] theorem nsmul_val (n : ℕ) (u : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (n • u).val = n • u.val := rfl
@[simp] theorem zsmul_val (z : ℤ) (u : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (z • u).val = z • u.val := rfl
@[simp, grind =] theorem smul_val (c : R) (u : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (c • u).val = c • u.val := rfl

/-- Additive abelian group structure on `OOperatorAlgebra lSucc rSucc lPrec rPrec T`. -/
instance instAddCommGroup : AddCommGroup (OOperatorAlgebra lSucc rSucc lPrec rPrec T) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ OOperatorAlgebra.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `OOperatorAlgebra lSucc rSucc lPrec rPrec T`. -/
instance instModule : Module R (OOperatorAlgebra lSucc rSucc lPrec rPrec T) :=
  Function.Injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ OOperatorAlgebra.ext) (fun _ _ ↦ rfl)

variable (lSucc rSucc lPrec rPrec T) in
/-- Canonical `R`-linear map `u ↦ T u.val` from `OOperatorAlgebra lSucc rSucc lPrec rPrec T`
to `A`. -/
def toTargetLinearMap : OOperatorAlgebra lSucc rSucc lPrec rPrec T →ₗ[R] A :=
  { toFun := fun u ↦ T u.val, map_add' := fun u v ↦ map_add T u.val v.val,
    map_smul' := fun c u ↦ map_smul T c u.val }

@[simp, grind =] theorem toTargetLinearMap_apply (u : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    toTargetLinearMap lSucc rSucc lPrec rPrec T u = T u.val := rfl

section AlgebraInstances
variable [hRep : Fact (AntiDendriformModule.IsRepresentation lSucc rSucc lPrec rPrec)]
  [hOp : Fact (AntiDendriformModule.IsOOperator lSucc rSucc lPrec rPrec T)]

/-- Automatic `AntiDendriformRing` instance on `OOperatorAlgebra lSucc rSucc lPrec rPrec T` when
`[Fact (IsRepresentation ...)]` and `[Fact (IsOOperator ...)]` are present. -/
instance instAntiDendriformRing :
    AntiDendriformRing (OOperatorAlgebra lSucc rSucc lPrec rPrec T) where
  prec u v := ⟨AntiDendriformModule.oOperatorPrec lPrec rPrec T u.val v.val⟩
  succ u v := ⟨AntiDendriformModule.oOperatorSucc lSucc rSucc T u.val v.val⟩
  add_prec u v w := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformRing hOp.out).add_prec u.val v.val w.val)
  prec_add u v w := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformRing hOp.out).prec_add u.val v.val w.val)
  add_succ u v w := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformRing hOp.out).add_succ u.val v.val w.val)
  succ_add u v w := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformRing hOp.out).succ_add u.val v.val w.val)
  succ_succ u v w := OOperatorAlgebra.ext
    (hRep.out.oOperator_succ_succ hOp.out u.val v.val w.val)
  succ_eq_neg_prec_dot u v w := OOperatorAlgebra.ext
    (hRep.out.oOperator_succ_eq_neg_prec_dot hOp.out u.val v.val w.val)
  prec_prec u v w := OOperatorAlgebra.ext
    (hRep.out.oOperator_prec_prec hOp.out u.val v.val w.val)
  succ_prec u v w := OOperatorAlgebra.ext
    (hRep.out.oOperator_succ_prec hOp.out u.val v.val w.val)

/-- Automatic `AntiDendriformModule R` instance on `OOperatorAlgebra lSucc rSucc lPrec rPrec T`. -/
instance instAntiDendriformModule :
    AntiDendriformModule R (OOperatorAlgebra lSucc rSucc lPrec rPrec T) where
  smul_prec r u v := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformModule hOp.out).smul_prec r u.val v.val)
  prec_smul r u v := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformModule hOp.out).prec_smul r u.val v.val)
  smul_succ r u v := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformModule hOp.out).smul_succ r u.val v.val)
  succ_smul r u v := OOperatorAlgebra.ext
    ((hRep.out.oOperatorAntiDendriformModule hOp.out).succ_smul r u.val v.val)

@[simp, grind =] theorem succ_val (u v : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (AntiDendriformRing.succ u v).val = lSucc (T u.val) v.val + rSucc (T v.val) u.val := rfl
@[simp, grind =] theorem prec_val (u v : OOperatorAlgebra lSucc rSucc lPrec rPrec T) :
    (AntiDendriformRing.prec u v).val = lPrec (T u.val) v.val + rPrec (T v.val) u.val := rfl

/-- The O-operator `T` defines an anti-dendriform algebra homomorphism from the sub-adjacent
anti-dendriform algebra `OOperatorAlgebra lSucc rSucc lPrec rPrec T` to `A`. -/
theorem toTargetLinearMap_isAntiDendriformHom :
    (toTargetLinearMap lSucc rSucc lPrec rPrec T).IsAntiDendriformHom :=
  ⟨fun u v ↦ (hOp.out.succ_apply u.val v.val).symm,
   fun u v ↦ (hOp.out.prec_apply u.val v.val).symm⟩

end AlgebraInstances

end OOperatorAlgebra
end OOperatorCarrier

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `AntiDendriformModule.IsRepresentation`: the regular
representation of `TruncatedCubic` over `ℚ` has all four action maps nonzero. -/
theorem exists_nonzero_isRepresentation :
    ∃ lSucc rSucc lPrec rPrec :
        TruncatedCubic →ₗ[ℚ] Module.End ℚ TruncatedCubic,
      lSucc ≠ 0 ∧ rSucc ≠ 0 ∧ lPrec ≠ 0 ∧ rPrec ≠ 0 ∧
      AntiDendriformModule.IsRepresentation lSucc rSucc lPrec rPrec := by
  have hdot := TruncatedCubic.dot_e₀_e₀_ne_zero
  have hsucc_ne : AntiDendriformRing.succ TruncatedCubic.e₀ TruncatedCubic.e₀ ≠ 0 := fun hs ↦ by
    have hp : AntiDendriformRing.prec TruncatedCubic.e₀ TruncatedCubic.e₀ = 0 := by
      rw [← TruncatedCubic.isAntiZinbiel, hs]
    have hd : AntiDendriformRing.dot TruncatedCubic.e₀ TruncatedCubic.e₀ = 0 := by
      rw [AntiDendriformRing.dot_def, hs, hp, add_zero]
    exact hdot.2.2.1 (hdot.1 ▸ hd)
  have hprec_ne : AntiDendriformRing.prec TruncatedCubic.e₀ TruncatedCubic.e₀ ≠ 0 := fun hp ↦
    hsucc_ne (by rw [TruncatedCubic.isAntiZinbiel, hp])
  refine ⟨AntiDendriformModule.lSucc ℚ, AntiDendriformModule.rSucc ℚ,
    AntiDendriformModule.lPrec ℚ, AntiDendriformModule.rPrec ℚ,
    fun h ↦ hsucc_ne (by rw [← AntiDendriformModule.lSucc_apply ℚ, h]; rfl),
    fun h ↦ hsucc_ne (by rw [← AntiDendriformModule.rSucc_apply ℚ, h]; rfl),
    fun h ↦ hprec_ne (by rw [← AntiDendriformModule.lPrec_apply ℚ, h]; rfl),
    fun h ↦ hprec_ne (by rw [← AntiDendriformModule.rPrec_apply ℚ, h]; rfl),
    AntiDendriformModule.isRepresentation_regular ℚ TruncatedCubic⟩

/-- Negative `[Nontrivial]` witness for `AntiDendriformModule.IsRepresentation`: setting
`lSucc x = (x 0) • id` and `rSucc = lPrec = rPrec = 0` on `QuadraticNilpotent` violates `(R1)`. -/
theorem exists_not_isRepresentation :
    ∃ lSucc rSucc lPrec rPrec :
        QuadraticNilpotent →ₗ[ℚ] Module.End ℚ QuadraticNilpotent,
      ¬ AntiDendriformModule.IsRepresentation lSucc rSucc lPrec rPrec := by
  let eval₀ : QuadraticNilpotent →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let l : QuadraticNilpotent →ₗ[ℚ] Module.End ℚ QuadraticNilpotent := eval₀.smulRight LinearMap.id
  refine ⟨l, 0, 0, 0, fun h ↦ ?_⟩
  have hr1 := h.lSucc_lSucc_eq_lPrec_prec_apply QuadraticNilpotent.e₀
    QuadraticNilpotent.e₀ QuadraticNilpotent.e₀
  have h1 : (l QuadraticNilpotent.e₀ (l QuadraticNilpotent.e₀ QuadraticNilpotent.e₀)) 0 = 0 := by
    rw [hr1]; rfl
  change (1 * (1 * (1 : ℚ))) = 0 at h1
  simp at h1

/-- Positive `[Nontrivial]` witness for `AntiDendriformModule.IsOOperator`: on `QuadraticNilpotent`,
`LinearMap.id` is a nonzero O-operator for `(lSucc ℚ, 0, lPrec ℚ, 0)`. -/
theorem exists_nonzero_isOOperator :
    ∃ (lSucc rSucc lPrec rPrec :
        QuadraticNilpotent →ₗ[ℚ] Module.End ℚ QuadraticNilpotent)
      (T : QuadraticNilpotent →ₗ[ℚ] QuadraticNilpotent),
      T ≠ 0 ∧ AntiDendriformModule.IsOOperator lSucc rSucc lPrec rPrec T := by
  refine ⟨AntiDendriformModule.lSucc ℚ, 0, AntiDendriformModule.lPrec ℚ, 0, LinearMap.id,
    fun h ↦ ?_, ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  have h0 : (LinearMap.id : QuadraticNilpotent →ₗ[ℚ] QuadraticNilpotent)
      QuadraticNilpotent.e₀ 0 = 0 := by rw [h]; rfl
  simp at h0

/-- Negative `[Nontrivial]` witness for `AntiDendriformModule.IsOOperator`: on `QuadraticNilpotent`,
`LinearMap.id` fails to be an O-operator for the regular representation
`(lSucc ℚ, rSucc ℚ, lPrec ℚ, rPrec ℚ)`. -/
theorem exists_not_isOOperator :
    ¬ AntiDendriformModule.IsOOperator
      (AntiDendriformModule.lSucc ℚ (A := QuadraticNilpotent))
      (AntiDendriformModule.rSucc ℚ)
      (AntiDendriformModule.lPrec ℚ)
      (AntiDendriformModule.rPrec ℚ)
      (LinearMap.id : QuadraticNilpotent →ₗ[ℚ] QuadraticNilpotent) := by
  intro hT
  have hd := hT.dot_apply QuadraticNilpotent.e₀ QuadraticNilpotent.e₀
  simp only [LinearMap.id_apply, LinearMap.add_apply, AntiDendriformModule.lSucc_apply,
    AntiDendriformModule.lPrec_apply, AntiDendriformModule.rSucc_apply,
    AntiDendriformModule.rPrec_apply, ← AntiDendriformRing.dot_def] at hd
  have hzero : AntiDendriformRing.dot QuadraticNilpotent.e₀ QuadraticNilpotent.e₀ = 0 := by
    have hsub : AntiDendriformRing.dot QuadraticNilpotent.e₀ QuadraticNilpotent.e₀ =
        (AntiDendriformRing.dot QuadraticNilpotent.e₀ QuadraticNilpotent.e₀ +
          AntiDendriformRing.dot QuadraticNilpotent.e₀ QuadraticNilpotent.e₀) -
        AntiDendriformRing.dot QuadraticNilpotent.e₀ QuadraticNilpotent.e₀ := by abel
    rw [hsub, ← hd, sub_self]
  exact QuadraticNilpotent.not_isAntiZinbiel.1 hzero

end Witnesses

end AntiDendriform
