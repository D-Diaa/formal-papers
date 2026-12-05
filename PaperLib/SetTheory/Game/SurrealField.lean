module

public import PaperLib.SetTheory.Game.SurrealSignExpansion
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Conway Multiplication and the Ordered Field of Surreal Numbers

This module constructs Conway's recursive multiplication on combinatorial pre-games
`SetTheory.PGame.{u}`, establishes its algebraic laws up to Conway equivalence, proves closure of
numeric pre-games, monotonicity, and equivalence congruence via Gonshor sign-expansions and Conway's
Simplicity Theorem, constructs Conway's reciprocal on positive surreal numbers, and equips
`SetTheory.Surreal.{u}` with its canonical `CommRing`, `IsStrictOrderedRing`, `IsDomain`, and
`Field` structures under standard Lean axioms.
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace SetTheory

namespace PGame

/-! ### 1. Conway Multiplication on `PGame` -/

private noncomputable def mulStep (p : PGame.{u} × PGame.{u})
    (ih : ∀ q : PGame.{u} × PGame.{u}, Prod.Lex IsOption IsOption q p → PGame.{u}) : PGame.{u} :=
  let x := p.1; let y := p.2
  let fL (i : x.LeftMoves) := ih (x.moveLeft i, y) (Prod.Lex.left y y (isOption_moveLeft x i))
  let fR (j : x.RightMoves) :=
    ih (x.moveRight j, y) (Prod.Lex.left y y (isOption_moveRight x j))
  let gL (i' : y.LeftMoves) := ih (x, y.moveLeft i') (Prod.Lex.right x (isOption_moveLeft y i'))
  let gR (j' : y.RightMoves) :=
    ih (x, y.moveRight j') (Prod.Lex.right x (isOption_moveRight y j'))
  mk ((x.LeftMoves × y.LeftMoves) ⊕ (x.RightMoves × y.RightMoves))
    ((x.LeftMoves × y.RightMoves) ⊕ (x.RightMoves × y.LeftMoves))
    (Sum.elim (fun z : x.LeftMoves × y.LeftMoves ↦
        fL z.1 + gL z.2 - ih (x.moveLeft z.1, y.moveLeft z.2)
          (Prod.Lex.left (y.moveLeft z.2) y (isOption_moveLeft x z.1)))
      (fun z : x.RightMoves × y.RightMoves ↦
        fR z.1 + gR z.2 - ih (x.moveRight z.1, y.moveRight z.2)
          (Prod.Lex.left (y.moveRight z.2) y (isOption_moveRight x z.1))))
    (Sum.elim (fun z : x.LeftMoves × y.RightMoves ↦
        fL z.1 + gR z.2 - ih (x.moveLeft z.1, y.moveRight z.2)
          (Prod.Lex.left (y.moveRight z.2) y (isOption_moveLeft x z.1)))
      (fun z : x.RightMoves × y.LeftMoves ↦
        fR z.1 + gL z.2 - ih (x.moveRight z.1, y.moveLeft z.2)
          (Prod.Lex.left (y.moveLeft z.2) y (isOption_moveRight x z.1))))

/-- Conway's recursive product of two pre-games `x` and `y`. -/
noncomputable def mul (x y : PGame.{u}) : PGame.{u} :=
  (WellFounded.prod_lex isOption_wf isOption_wf).fix mulStep (x, y)

/-- Multiplication instance `x * y` on `PGame.{u}` given by Conway's product `PGame.mul`. -/
noncomputable instance instMul : Mul PGame.{u} := ⟨mul⟩

/-- Definitional unfolding of `x * y` on `PGame.{u}` as `PGame.mul x y`. -/
theorem mul_def (x y : PGame.{u}) : x * y = mul x y := rfl

private theorem mul_eq_mk (x y : PGame.{u}) :
    x * y = mk ((x.LeftMoves × y.LeftMoves) ⊕ (x.RightMoves × y.RightMoves))
        ((x.LeftMoves × y.RightMoves) ⊕ (x.RightMoves × y.LeftMoves))
        (Sum.elim
          (fun ⟨i, i'⟩ ↦ x.moveLeft i * y + x * y.moveLeft i' - x.moveLeft i * y.moveLeft i')
          (fun ⟨j, j'⟩ ↦ x.moveRight j * y + x * y.moveRight j' - x.moveRight j * y.moveRight j'))
        (Sum.elim
          (fun ⟨i, j'⟩ ↦ x.moveLeft i * y + x * y.moveRight j' - x.moveLeft i * y.moveRight j')
          (fun ⟨j, i'⟩ ↦ x.moveRight j * y + x * y.moveLeft i' - x.moveRight j * y.moveLeft i')) :=
  WellFounded.fix_eq (WellFounded.prod_lex isOption_wf isOption_wf) mulStep (x, y)

/-- Left move index type of a Conway product `x * y`. -/
@[simp, grind =]
theorem leftMoves_mul (x y : PGame.{u}) :
    (x * y).LeftMoves = ((x.LeftMoves × y.LeftMoves) ⊕ (x.RightMoves × y.RightMoves)) :=
  mul_eq_mk x y ▸ leftMoves_mk _ _ _ _

/-- Right move index type of a Conway product `x * y`. -/
@[simp, grind =]
theorem rightMoves_mul (x y : PGame.{u}) :
    (x * y).RightMoves = ((x.LeftMoves × y.RightMoves) ⊕ (x.RightMoves × y.LeftMoves)) :=
  mul_eq_mk x y ▸ rightMoves_mk _ _ _ _

/-- Canonical equivalence identifying `(x * y).LeftMoves` with
`(x.LeftMoves × y.LeftMoves) ⊕ (x.RightMoves × y.RightMoves)`. -/
noncomputable def toLeftMovesMul {x y : PGame.{u}} :
    (x * y).LeftMoves ≃ (x.LeftMoves × y.LeftMoves) ⊕ (x.RightMoves × y.RightMoves) :=
  Equiv.cast (leftMoves_mul x y)

/-- Canonical equivalence identifying `(x * y).RightMoves` with
`(x.LeftMoves × y.RightMoves) ⊕ (x.RightMoves × y.LeftMoves)`. -/
noncomputable def toRightMovesMul {x y : PGame.{u}} :
    (x * y).RightMoves ≃ (x.LeftMoves × y.RightMoves) ⊕ (x.RightMoves × y.LeftMoves) :=
  Equiv.cast (rightMoves_mul x y)

@[simp, grind =]
theorem mul_moveLeft_inl {x y : PGame.{u}} (i : x.LeftMoves) (i' : y.LeftMoves) :
    (x * y).moveLeft (toLeftMovesMul.symm (Sum.inl (i, i'))) =
      x.moveLeft i * y + x * y.moveLeft i' - x.moveLeft i * y.moveLeft i' := by
  simpa only [toLeftMovesMul, Equiv.apply_symm_apply, Sum.elim_inl] using
    moveLeft_of_eq_mk (mul_eq_mk x y) (leftMoves_mul x y) (toLeftMovesMul.symm (Sum.inl (i, i')))

@[simp, grind =]
theorem mul_moveLeft_inr {x y : PGame.{u}} (j : x.RightMoves) (j' : y.RightMoves) :
    (x * y).moveLeft (toLeftMovesMul.symm (Sum.inr (j, j'))) =
      x.moveRight j * y + x * y.moveRight j' - x.moveRight j * y.moveRight j' := by
  simpa only [toLeftMovesMul, Equiv.apply_symm_apply, Sum.elim_inr] using
    moveLeft_of_eq_mk (mul_eq_mk x y) (leftMoves_mul x y) (toLeftMovesMul.symm (Sum.inr (j, j')))

@[simp, grind =]
theorem mul_moveRight_inl {x y : PGame.{u}} (i : x.LeftMoves) (j' : y.RightMoves) :
    (x * y).moveRight (toRightMovesMul.symm (Sum.inl (i, j'))) =
      x.moveLeft i * y + x * y.moveRight j' - x.moveLeft i * y.moveRight j' := by
  simpa only [toRightMovesMul, Equiv.apply_symm_apply, Sum.elim_inl] using
    moveRight_of_eq_mk (mul_eq_mk x y) (rightMoves_mul x y) (toRightMovesMul.symm (Sum.inl (i, j')))

@[simp, grind =]
theorem mul_moveRight_inr {x y : PGame.{u}} (j : x.RightMoves) (i' : y.LeftMoves) :
    (x * y).moveRight (toRightMovesMul.symm (Sum.inr (j, i'))) =
      x.moveRight j * y + x * y.moveLeft i' - x.moveRight j * y.moveLeft i' := by
  simpa only [toRightMovesMul, Equiv.apply_symm_apply, Sum.elim_inr] using
    moveRight_of_eq_mk (mul_eq_mk x y) (rightMoves_mul x y) (toRightMovesMul.symm (Sum.inr (j, i')))

@[simp]
theorem forall_leftMoves_mul {x y : PGame.{u}} {P : (x * y).LeftMoves → Prop} :
    (∀ k : (x * y).LeftMoves, P k) ↔
      (∀ i i', P (toLeftMovesMul.symm (Sum.inl (i, i')))) ∧
      (∀ j j', P (toLeftMovesMul.symm (Sum.inr (j, j')))) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h _, fun _ _ ↦ h _⟩, fun ⟨h₁, h₂⟩ k ↦ by
    obtain ⟨⟨i, i'⟩ | ⟨j, j'⟩, rfl⟩ := toLeftMovesMul.symm.surjective k; exacts [h₁ i i', h₂ j j']⟩

@[simp]
theorem forall_rightMoves_mul {x y : PGame.{u}} {P : (x * y).RightMoves → Prop} :
    (∀ k : (x * y).RightMoves, P k) ↔
      (∀ i j', P (toRightMovesMul.symm (Sum.inl (i, j')))) ∧
      (∀ j i', P (toRightMovesMul.symm (Sum.inr (j, i')))) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h _, fun _ _ ↦ h _⟩, fun ⟨h₁, h₂⟩ k ↦ by
    obtain ⟨⟨i, j'⟩ | ⟨j, i'⟩, rfl⟩ := toRightMovesMul.symm.surjective k
    exacts [h₁ i j', h₂ j i']⟩

@[simp]
theorem exists_leftMoves_mul {x y : PGame.{u}} {P : (x * y).LeftMoves → Prop} :
    (∃ k : (x * y).LeftMoves, P k) ↔
      (∃ i i', P (toLeftMovesMul.symm (Sum.inl (i, i')))) ∨
      (∃ j j', P (toLeftMovesMul.symm (Sum.inr (j, j')))) :=
  ⟨fun ⟨k, hk⟩ ↦ by
    obtain ⟨⟨i, i'⟩ | ⟨j, j'⟩, rfl⟩ := toLeftMovesMul.symm.surjective k
    exacts [Or.inl ⟨i, i', hk⟩, Or.inr ⟨j, j', hk⟩], by rintro (⟨_,_,h⟩|⟨_,_,h⟩) <;> exact ⟨_, h⟩⟩

@[simp]
theorem exists_rightMoves_mul {x y : PGame.{u}} {P : (x * y).RightMoves → Prop} :
    (∃ k : (x * y).RightMoves, P k) ↔
      (∃ i j', P (toRightMovesMul.symm (Sum.inl (i, j')))) ∨
      (∃ j i', P (toRightMovesMul.symm (Sum.inr (j, i')))) :=
  ⟨fun ⟨k, hk⟩ ↦ by
    obtain ⟨⟨i, j'⟩ | ⟨j, i'⟩, rfl⟩ := toRightMovesMul.symm.surjective k
    exacts [Or.inl ⟨i, j', hk⟩, Or.inr ⟨j, i', hk⟩], by rintro (⟨_,_,h⟩|⟨_,_,h⟩) <;> exact ⟨_, h⟩⟩

/-! ### 2. Algebraic Ring Laws on `PGame` up to Equivalence and Relabelling -/

private theorem equiv_of_move_equiv {x y : PGame.{u}} (L : x.LeftMoves ≃ y.LeftMoves)
    (R : x.RightMoves ≃ y.RightMoves) (hL : ∀ i, (x.moveLeft i).Equiv (y.moveLeft (L i)))
    (hR : ∀ j, (x.moveRight j).Equiv (y.moveRight (R j))) : x.Equiv y :=
  equiv_iff_le_and_ge.mpr
    ⟨le_of_forall_lf (fun i ↦ lf_of_le_moveLeft (hL i).le)
       (fun j ↦ lf_of_moveRight_le (by simpa using (hR (R.symm j)).le)),
     le_of_forall_lf (fun i ↦ lf_of_le_moveLeft (by simpa using (hL (L.symm i)).ge))
       (fun j ↦ lf_of_moveRight_le (hR j).ge)⟩

/-- Left zero identity for Conway multiplication on pre-games: `(0 * y).Equiv 0`. -/
theorem zero_mul_equiv (y : PGame.{u}) : (0 * y : PGame.{u}).Equiv 0 :=
  equiv_zero_iff.mpr ⟨forall_leftMoves_mul.mpr ⟨isEmptyElim, isEmptyElim⟩,
    forall_rightMoves_mul.mpr ⟨isEmptyElim, isEmptyElim⟩⟩

/-- Right zero identity for Conway multiplication on pre-games: `(x * 0).Equiv 0`. -/
theorem mul_zero_equiv (x : PGame.{u}) : (x * 0 : PGame.{u}).Equiv 0 :=
  equiv_zero_iff.mpr ⟨forall_leftMoves_mul.mpr ⟨fun _ ↦ isEmptyElim, fun _ ↦ isEmptyElim⟩,
    forall_rightMoves_mul.mpr ⟨fun _ ↦ isEmptyElim, fun _ ↦ isEmptyElim⟩⟩

/-- Left unit identity for Conway multiplication on pre-games: `(1 * y).Equiv y`. -/
theorem one_mul_equiv (y : PGame.{u}) : (1 * y : PGame.{u}).Equiv y := by
  refine Subsequent.induction y fun y ih ↦ ?_
  let L : ((1 : PGame.{u}) * y).LeftMoves ≃ y.LeftMoves :=
    toLeftMovesMul.trans ((_root_.Equiv.sumEmpty _ _).trans (_root_.Equiv.uniqueProd _ _))
  let R : ((1 : PGame.{u}) * y).RightMoves ≃ y.RightMoves :=
    toRightMovesMul.trans ((_root_.Equiv.sumEmpty _ _).trans (_root_.Equiv.uniqueProd _ _))
  have step (z z' : PGame.{u}) (hz : z'.Equiv z) : (0 * y + z' - 0 * z).Equiv z := by
    refine (Equiv.sub_congr ((zero_mul_equiv y).add_congr hz) (zero_mul_equiv _)).trans ?_
    rw [sub_eq_add_neg, neg_zero]; exact (add_zero_equiv _).trans (zero_add_equiv _)
  refine equiv_of_move_equiv L R (fun k ↦ ?_) (fun k ↦ ?_)
  · obtain ⟨⟨i, i'⟩ | ⟨j, _⟩, rfl⟩ := toLeftMovesMul.symm.surjective k
    · rw [show L _ = i' by simp [L, Unique.eq_default i], mul_moveLeft_inl, one_moveLeft]
      exact step _ _ (ih _ (Subsequent.moveLeft y i'))
    · exact isEmptyElim j
  · obtain ⟨⟨i, j'⟩ | ⟨j, _⟩, rfl⟩ := toRightMovesMul.symm.surjective k
    · rw [show R _ = j' by simp [R, Unique.eq_default i], mul_moveRight_inl, one_moveLeft]
      exact step _ _ (ih _ (Subsequent.moveRight y j'))
    · exact isEmptyElim j

private noncomputable def negMul_step {a₁ a₂ b c d e : PGame.{u}} (h1 : Relabelling a₁ (-c))
    (h2 : Relabelling a₂ (-d)) (h3 : Relabelling b (-e)) :
    Relabelling (a₁ + a₂ - b) (-(c + d - e)) := by
  have h3' := h3.negCongr; rw [neg_neg] at h3'
  simp only [sub_eq_add_neg, neg_add, neg_neg]; exact (h1.addCongr h2).addCongr h3'

/-- Structural relabelling identifying `(-x) * y` with `-(x * y)` for all pre-games. -/
noncomputable def Relabelling.negMul (x y : PGame.{u}) : Relabelling ((-x) * y) (-(x * y)) := by
  refine (WellFounded.prod_lex isOption_wf isOption_wf).fix
    (C := fun p ↦ Relabelling ((-p.1) * p.2) (-(p.1 * p.2))) (fun ⟨x, y⟩ ih ↦ ?_) (x, y)
  let eL := _root_.Equiv.sumCongr ((@toLeftMovesNeg x).prodCongr (_root_.Equiv.refl y.LeftMoves))
    ((@toRightMovesNeg x).prodCongr (_root_.Equiv.refl y.RightMoves))
  let eR := _root_.Equiv.sumCongr ((@toLeftMovesNeg x).prodCongr (_root_.Equiv.refl y.RightMoves))
    ((@toRightMovesNeg x).prodCongr (_root_.Equiv.refl y.LeftMoves))
  let L := toLeftMovesMul.trans (eL.trans ((_root_.Equiv.sumComm _ _).trans
    (toRightMovesMul.symm.trans toLeftMovesNeg.symm)))
  let R := toRightMovesMul.trans (eR.trans ((_root_.Equiv.sumComm _ _).trans
    (toLeftMovesMul.symm.trans toRightMovesNeg.symm)))
  let step {x' y' : PGame.{u}} (hx : x'.IsOption x) (hy : y'.IsOption y) :=
    negMul_step (ih (x', y) (Prod.Lex.left y y hx))
      (ih (x, y') (Prod.Lex.right x hy)) (ih (x', y') (Prod.Lex.left y' y hx))
  refine Relabelling.mk L R (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [← toLeftMovesMul.symm_apply_apply k]; rcases toLeftMovesMul k with ⟨j, i'⟩ | ⟨i, j'⟩
    · have hj : (-x).moveLeft j = -x.moveRight (toLeftMovesNeg j) := by
        have h := @moveLeft_neg x (toLeftMovesNeg j); rwa [Equiv.symm_apply_apply] at h
      simpa [L, eL, hj] using step (isOption_moveRight x _) (isOption_moveLeft y i')
    · have hi : (-x).moveRight i = -x.moveLeft (toRightMovesNeg i) := by
        have h := @moveRight_neg x (toRightMovesNeg i); rwa [Equiv.symm_apply_apply] at h
      simpa [L, eL, hi] using step (isOption_moveLeft x _) (isOption_moveRight y j')
  · rw [← toRightMovesNeg.symm_apply_apply k, ← toLeftMovesMul.symm_apply_apply (toRightMovesNeg k)]
    rcases toLeftMovesMul (toRightMovesNeg k) with ⟨i, i'⟩ | ⟨j, j'⟩
    · rw [show R.symm _ = toRightMovesMul.symm (Sum.inr (toRightMovesNeg.symm i, i')) from
        R.injective (by simp [R, eR])]
      simpa [moveRight_neg] using step (isOption_moveLeft x i) (isOption_moveLeft y i')
    · rw [show R.symm _ = toRightMovesMul.symm (Sum.inl (toLeftMovesNeg.symm j, j')) from
        R.injective (by simp [R, eR])]
      simpa [moveLeft_neg] using step (isOption_moveRight x j) (isOption_moveRight y j')

/-- Conway equivalence `((-x) * y).Equiv (-(x * y))`. -/
theorem neg_mul_equiv (x y : PGame.{u}) : ((-x) * y).Equiv (-(x * y)) :=
  (Relabelling.negMul x y).equiv

/-- Structural relabelling identifying `x * y` with `y * x` for all pre-games. -/
noncomputable def Relabelling.mulComm (x y : PGame.{u}) : Relabelling (x * y) (y * x) := by
  refine (WellFounded.prod_lex isOption_wf isOption_wf).fix
    (C := fun p ↦ Relabelling (p.1 * p.2) (p.2 * p.1)) (fun ⟨x, y⟩ ih ↦ ?_) (x, y)
  let L : (x * y).LeftMoves ≃ (y * x).LeftMoves :=
    toLeftMovesMul.trans ((_root_.Equiv.sumCongr (_root_.Equiv.prodComm _ _)
      (_root_.Equiv.prodComm _ _)).trans toLeftMovesMul.symm)
  let R : (x * y).RightMoves ≃ (y * x).RightMoves :=
    toRightMovesMul.trans ((_root_.Equiv.sumComm _ _).trans ((_root_.Equiv.sumCongr
      (_root_.Equiv.prodComm _ _) (_root_.Equiv.prodComm _ _)).trans toRightMovesMul.symm))
  let step {x' y' : PGame.{u}} (hx : x'.IsOption x) (hy : y'.IsOption y) :=
    (((ih (x', y) (Prod.Lex.left y y hx)).addCongr (ih (x, y') (Prod.Lex.right x hy))).trans
      (Relabelling.addComm _ _)).subCongr (ih (x', y') (Prod.Lex.left y' y hx))
  refine Relabelling.mk L R (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [← toLeftMovesMul.symm_apply_apply k]; rcases toLeftMovesMul k with ⟨i, i'⟩ | ⟨j, j'⟩
    · simpa [L] using step (isOption_moveLeft x i) (isOption_moveLeft y i')
    · simpa [L] using step (isOption_moveRight x j) (isOption_moveRight y j')
  · rw [← toRightMovesMul.symm_apply_apply k]; rcases toRightMovesMul k with ⟨i', j⟩ | ⟨j', i⟩
    · have hR : R.symm (toRightMovesMul.symm (Sum.inl (i', j))) =
          toRightMovesMul.symm (Sum.inr (j, i')) := by apply R.injective; simp [R]
      rw [hR]; simpa using step (isOption_moveRight x j) (isOption_moveLeft y i')
    · have hR : R.symm (toRightMovesMul.symm (Sum.inr (j', i))) =
          toRightMovesMul.symm (Sum.inl (i, j')) := by apply R.injective; simp [R]
      rw [hR]; simpa using step (isOption_moveLeft x i) (isOption_moveRight y j')

/-- Commutativity of Conway multiplication on pre-games up to Conway equivalence. -/
theorem mul_comm_equiv (x y : PGame.{u}) : (x * y).Equiv (y * x) :=
  (Relabelling.mulComm x y).equiv

/-- Right unit identity for Conway multiplication on pre-games: `(x * 1).Equiv x`. -/
theorem mul_one_equiv (x : PGame.{u}) : (x * 1 : PGame.{u}).Equiv x :=
  (mul_comm_equiv x 1).trans (one_mul_equiv x)

/-- Structural relabelling identifying `x * (-y)` with `-(x * y)` for all pre-games. -/
noncomputable def Relabelling.mulNeg (x y : PGame.{u}) : Relabelling (x * (-y)) (-(x * y)) :=
  (Relabelling.mulComm x (-y)).trans ((Relabelling.negMul y x).trans
    (Relabelling.mulComm y x).negCongr)

/-- Conway equivalence `(x * (-y)).Equiv (-(x * y))`. -/
theorem mul_neg_equiv (x y : PGame.{u}) : (x * (-y)).Equiv (-(x * y)) :=
  (Relabelling.mulNeg x y).equiv

private theorem tripleOptionRel_wf :
    WellFounded (Prod.Lex (IsOption : PGame.{u} → _ → Prop) (Prod.Lex IsOption IsOption)) :=
  WellFounded.prod_lex isOption_wf (WellFounded.prod_lex isOption_wf isOption_wf)

private def prodSumLeftEquiv (α β γ : Type u) : α × (β ⊕ γ) ≃ (α × β) ⊕ (α × γ) where
  toFun | (a, .inl b) => .inl (a, b) | (a, .inr c) => .inr (a, c)
  invFun | .inl (a, b) => (a, .inl b) | .inr (a, c) => (a, .inr c)
  left_inv := by rintro ⟨_, _ | _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

private def sumFourSwapEquiv (α β γ δ : Type u) : (α ⊕ β) ⊕ (γ ⊕ δ) ≃ (α ⊕ γ) ⊕ (β ⊕ δ) where
  toFun
    | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c) | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a) | .inl (.inr c) => .inr (.inl c)
    | .inr (.inl b) => .inl (.inr b) | .inr (.inr d) => .inr (.inr d)
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

private def prodSumRightEquiv (α β γ : Type u) : (α ⊕ β) × γ ≃ (α × γ) ⊕ (β × γ) where
  toFun | (.inl a, c) => .inl (a, c) | (.inr b, c) => .inr (b, c)
  invFun | .inl (a, c) => (.inl a, c) | .inr (b, c) => (.inr b, c)
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

private theorem distrib_game_cancel {a b d a' b' c₁ c₂ d' : PGame.{u}}
    (ha : a.Equiv (a' + c₁)) (hb : b.Equiv (b' + c₂)) (hd : d.Equiv (d' + c₁)) :
    (a + b - d).Equiv ((a' + b' - d') + c₂) := by
  rw [← Game.mk_eq_mk] at ha hb hd ⊢; simp only [Game.mk_add, Game.mk_sub] at ha hb hd ⊢
  rw [ha, hb, hd]; abel

private theorem distrib_game_cancel_left {a b d a' b' c₁ c₂ d' : PGame.{u}}
    (ha : a.Equiv (c₁ + a')) (hb : b.Equiv (c₂ + b')) (hd : d.Equiv (c₁ + d')) :
    (a + b - d).Equiv (c₂ + (a' + b' - d')) := by
  rw [← Game.mk_eq_mk] at ha hb hd ⊢; simp only [Game.mk_add, Game.mk_sub] at ha hb hd ⊢
  rw [ha, hb, hd]; abel

/-- Left distributivity of Conway multiplication over disjunctive sum up to Conway equivalence. -/
theorem left_distrib_equiv (x y z : PGame.{u}) : (x * (y + z)).Equiv (x * y + x * z) := by
  suffices ∀ p : PGame.{u} × PGame.{u} × PGame.{u},
      (p.1 * (p.2.1 + p.2.2)).Equiv (p.1 * p.2.1 + p.1 * p.2.2) from this (x, y, z)
  intro p; refine tripleOptionRel_wf.induction
    (C := fun p ↦ (p.1 * (p.2.1 + p.2.2)).Equiv (p.1 * p.2.1 + p.1 * p.2.2)) p
    fun ⟨x, y, z⟩ ih ↦ ?_
  let ih1 {x'} (h : x'.IsOption x) (y' z') := ih (x', y', z') (Prod.Lex.left (y', z') (y, z) h)
  let ih2 {y'} (h : y'.IsOption y) := ih (x, y', z) (Prod.Lex.right x (Prod.Lex.left z z h))
  let ih3 {z'} (h : z'.IsOption z) := ih (x, y, z') (Prod.Lex.right x (Prod.Lex.right y h))
  let stepL {x' y' : PGame.{u}} (hx : IsOption x' x) (hy : IsOption y' y) :=
    distrib_game_cancel (ih1 hx y z) (ih2 hy) (ih1 hx y' z)
  let stepR {x' z' : PGame.{u}} (hx : IsOption x' x) (hz : IsOption z' z) :=
    distrib_game_cancel_left (ih1 hx y z) (ih3 hz) (ih1 hx y z')
  let eL := (_root_.Equiv.sumCongr
    ((_root_.Equiv.refl x.LeftMoves).prodCongr (@toLeftMovesAdd y z))
    ((_root_.Equiv.refl x.RightMoves).prodCongr (@toRightMovesAdd y z))).trans
    ((_root_.Equiv.sumCongr (prodSumLeftEquiv _ _ _) (prodSumLeftEquiv _ _ _)).trans
      (sumFourSwapEquiv _ _ _ _))
  let eR := (_root_.Equiv.sumCongr
    ((_root_.Equiv.refl x.LeftMoves).prodCongr (@toRightMovesAdd y z))
    ((_root_.Equiv.refl x.RightMoves).prodCongr (@toLeftMovesAdd y z))).trans
    ((_root_.Equiv.sumCongr (prodSumLeftEquiv _ _ _) (prodSumLeftEquiv _ _ _)).trans
      (sumFourSwapEquiv _ _ _ _))
  let L : (x * (y + z)).LeftMoves ≃ (x * y + x * z).LeftMoves := toLeftMovesMul.trans
    (eL.trans ((toLeftMovesMul.symm.sumCongr toLeftMovesMul.symm).trans toLeftMovesAdd.symm))
  let R : (x * (y + z)).RightMoves ≃ (x * y + x * z).RightMoves := toRightMovesMul.trans
    (eR.trans ((toRightMovesMul.symm.sumCongr toRightMovesMul.symm).trans toRightMovesAdd.symm))
  refine equiv_of_move_equiv L R (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [← toLeftMovesMul.symm_apply_apply k]; rcases toLeftMovesMul k with ⟨i, i'⟩ | ⟨j, j'⟩
    · rw [← toLeftMovesAdd.symm_apply_apply i']; rcases toLeftMovesAdd i' with iy | iz
      · simpa [L, eL, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepL (isOption_moveLeft x i) (isOption_moveLeft y iy)
      · simpa [L, eL, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepR (isOption_moveLeft x i) (isOption_moveLeft z iz)
    · rw [← toRightMovesAdd.symm_apply_apply j']; rcases toRightMovesAdd j' with jy | jz
      · simpa [L, eL, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepL (isOption_moveRight x j) (isOption_moveRight y jy)
      · simpa [L, eL, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepR (isOption_moveRight x j) (isOption_moveRight z jz)
  · rw [← toRightMovesMul.symm_apply_apply k]; rcases toRightMovesMul k with ⟨i, j'⟩ | ⟨j, i'⟩
    · rw [← toRightMovesAdd.symm_apply_apply j']; rcases toRightMovesAdd j' with jy | jz
      · simpa [R, eR, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepL (isOption_moveLeft x i) (isOption_moveRight y jy)
      · simpa [R, eR, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepR (isOption_moveLeft x i) (isOption_moveRight z jz)
    · rw [← toLeftMovesAdd.symm_apply_apply i']; rcases toLeftMovesAdd i' with iy | iz
      · simpa [R, eR, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepL (isOption_moveRight x j) (isOption_moveLeft y iy)
      · simpa [R, eR, prodSumLeftEquiv, sumFourSwapEquiv] using
          stepR (isOption_moveRight x j) (isOption_moveLeft z iz)

/-- Right distributivity of Conway multiplication over disjunctive sum up to Conway equivalence. -/
theorem right_distrib_equiv (x y z : PGame.{u}) : ((x + y) * z).Equiv (x * z + y * z) :=
  (mul_comm_equiv (x + y) z).trans
    ((left_distrib_equiv z x y).trans ((mul_comm_equiv z x).add_congr (mul_comm_equiv z y)))

private theorem assoc_move_step {x₁ x₂ y₁ y₂ z₁ z₂ : PGame.{u}}
    (h₁ : ((x₁ * y₂) * z₂).Equiv (x₁ * (y₂ * z₂))) (h₂ : ((x₂ * y₁) * z₂).Equiv (x₂ * (y₁ * z₂)))
    (h₃ : ((x₁ * y₁) * z₂).Equiv (x₁ * (y₁ * z₂))) (h₄ : ((x₂ * y₂) * z₁).Equiv (x₂ * (y₂ * z₁)))
    (h₅ : ((x₁ * y₂) * z₁).Equiv (x₁ * (y₂ * z₁))) (h₆ : ((x₂ * y₁) * z₁).Equiv (x₂ * (y₁ * z₁)))
    (h₇ : ((x₁ * y₁) * z₁).Equiv (x₁ * (y₁ * z₁))) :
    ((x₁ * y₂ + x₂ * y₁ - x₁ * y₁) * z₂ + (x₂ * y₂) * z₁ -
      (x₁ * y₂ + x₂ * y₁ - x₁ * y₁) * z₁).Equiv (x₁ * (y₂ * z₂) +
      x₂ * (y₁ * z₂ + y₂ * z₁ - y₁ * z₁) - x₁ * (y₁ * z₂ + y₂ * z₁ - y₁ * z₁)) := by
  have hL (a b c z : PGame.{u}) : ((a + b - c) * z).Equiv (a * z + b * z - c * z) := by
    simp only [sub_eq_add_neg]; exact (right_distrib_equiv (a + b) (-c) z).trans
      ((right_distrib_equiv a b z).add_congr (neg_mul_equiv c z))
  have hR (x a b c : PGame.{u}) : (x * (a + b - c)).Equiv (x * a + x * b - x * c) := by
    simp only [sub_eq_add_neg]; exact (left_distrib_equiv x (a + b) (-c)).trans
      ((left_distrib_equiv x a b).add_congr (mul_neg_equiv x c))
  have eL := (((hL _ _ _ z₂).trans ((h₁.add_congr h₂).sub_congr h₃)).add_congr h₄).sub_congr
    ((hL _ _ _ z₁).trans ((h₅.add_congr h₆).sub_congr h₇))
  have eR1 := hR x₁ (y₁ * z₂) (y₂ * z₁) (y₁ * z₁); have eR2 := hR x₂ (y₁ * z₂) (y₂ * z₁) (y₁ * z₁)
  rw [← Game.mk_eq_mk] at eL eR1 eR2 ⊢; simp only [Game.mk_add, Game.mk_sub] at eL eR1 eR2 ⊢
  rw [eL, eR1, eR2]; abel

private noncomputable def assocCoreEquiv (A B C D E F : Type u) :
    ((A × C ⊕ B × D) × E) ⊕ ((A × D ⊕ B × C) × F) ≃
      (A × (C × E ⊕ D × F)) ⊕ (B × (C × F ⊕ D × E)) :=
  ((_root_.Equiv.sumCongr (prodSumRightEquiv _ _ E) (prodSumRightEquiv _ _ F)).trans
    (_root_.Equiv.sumCongr
      (_root_.Equiv.sumCongr (_root_.Equiv.prodAssoc A C E) (_root_.Equiv.prodAssoc B D E))
      (_root_.Equiv.sumCongr (_root_.Equiv.prodAssoc A D F) (_root_.Equiv.prodAssoc B C F)))).trans
    ((sumFourSwapEquiv (A × (C × E)) (B × (D × E)) (A × (D × F)) (B × (C × F))).trans
      (_root_.Equiv.sumCongr (prodSumLeftEquiv A (C × E) (D × F)).symm
        ((prodSumLeftEquiv B (D × E) (C × F)).symm.trans
          ((_root_.Equiv.refl B).prodCongr (_root_.Equiv.sumComm (D × E) (C × F))))))

private noncomputable def assocLeftEquiv (x y z : PGame.{u}) :
    ((x * y) * z).LeftMoves ≃ (x * (y * z)).LeftMoves :=
  toLeftMovesMul.trans ((_root_.Equiv.sumCongr
    ((@toLeftMovesMul x y).prodCongr (_root_.Equiv.refl z.LeftMoves))
    ((@toRightMovesMul x y).prodCongr (_root_.Equiv.refl z.RightMoves))).trans
    ((assocCoreEquiv x.LeftMoves x.RightMoves y.LeftMoves y.RightMoves
      z.LeftMoves z.RightMoves).trans ((_root_.Equiv.sumCongr
      ((_root_.Equiv.refl x.LeftMoves).prodCongr (@toLeftMovesMul y z).symm)
      ((_root_.Equiv.refl x.RightMoves).prodCongr (@toRightMovesMul y z).symm)).trans
      toLeftMovesMul.symm)))

private noncomputable def assocRightEquiv (x y z : PGame.{u}) :
    ((x * y) * z).RightMoves ≃ (x * (y * z)).RightMoves :=
  toRightMovesMul.trans ((_root_.Equiv.sumCongr
    ((@toLeftMovesMul x y).prodCongr (_root_.Equiv.refl z.RightMoves))
    ((@toRightMovesMul x y).prodCongr (_root_.Equiv.refl z.LeftMoves))).trans
    ((assocCoreEquiv x.LeftMoves x.RightMoves y.LeftMoves y.RightMoves
      z.RightMoves z.LeftMoves).trans ((_root_.Equiv.sumCongr
      ((_root_.Equiv.refl x.LeftMoves).prodCongr (@toRightMovesMul y z).symm)
      ((_root_.Equiv.refl x.RightMoves).prodCongr (@toLeftMovesMul y z).symm)).trans
      toRightMovesMul.symm)))

/-- Associativity of Conway multiplication on pre-games up to Conway equivalence. -/
theorem mul_assoc_equiv (x y z : PGame.{u}) : ((x * y) * z).Equiv (x * (y * z)) := by
  suffices ∀ p : PGame.{u} × PGame.{u} × PGame.{u},
      ((p.1 * p.2.1) * p.2.2).Equiv (p.1 * (p.2.1 * p.2.2)) from this (x, y, z)
  intro p; refine tripleOptionRel_wf.induction
    (C := fun p ↦ ((p.1 * p.2.1) * p.2.2).Equiv (p.1 * (p.2.1 * p.2.2))) p
    fun ⟨x, y, z⟩ ih ↦ ?_
  have ih1 : ∀ {x'} (y' z' : PGame.{u}), x'.IsOption x →
      ((x' * y') * z').Equiv (x' * (y' * z')) :=
    fun y' z' h ↦ ih (_, y', z') (Prod.Lex.left (y', z') (y, z) h)
  have ih2 : ∀ {y'} (z' : PGame.{u}), y'.IsOption y → ((x * y') * z').Equiv (x * (y' * z')) :=
    fun z' h ↦ ih (x, _, z') (Prod.Lex.right x (Prod.Lex.left z' z h))
  have ih3 : ∀ {z' : PGame.{u}}, z'.IsOption z → ((x * y) * z').Equiv (x * (y * z')) :=
    fun h ↦ ih (x, y, _) (Prod.Lex.right x (Prod.Lex.right y h))
  let step {x' y' z' : PGame.{u}} (hx : x'.IsOption x) (hy : y'.IsOption y) (hz : z'.IsOption z) :=
    assoc_move_step (ih1 y z hx) (ih2 z hy) (ih1 y' z hx) (ih3 hz) (ih1 y z' hx) (ih2 z' hy)
      (ih1 y' z' hx)
  refine equiv_of_move_equiv (assocLeftEquiv x y z) (assocRightEquiv x y z) (fun k ↦ ?_)
    (fun k ↦ ?_)
  · rw [← toLeftMovesMul.symm_apply_apply k]; rcases toLeftMovesMul k with ⟨kxy, iz⟩ | ⟨kxy, jz⟩
    · rw [← toLeftMovesMul.symm_apply_apply kxy]; rcases toLeftMovesMul kxy with ⟨ix, iy⟩ | ⟨jx, jy⟩
      · simpa [assocLeftEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveLeft x ix) (isOption_moveLeft y iy) (isOption_moveLeft z iz)
      · simpa [assocLeftEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveRight x jx) (isOption_moveRight y jy) (isOption_moveLeft z iz)
    · rw [← toRightMovesMul.symm_apply_apply kxy]
      rcases toRightMovesMul kxy with ⟨ix, jy⟩ | ⟨jx, iy⟩
      · simpa [assocLeftEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveLeft x ix) (isOption_moveRight y jy) (isOption_moveRight z jz)
      · simpa [assocLeftEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveRight x jx) (isOption_moveLeft y iy) (isOption_moveRight z jz)
  · rw [← toRightMovesMul.symm_apply_apply k]; rcases toRightMovesMul k with ⟨kxy, jz⟩ | ⟨kxy, iz⟩
    · rw [← toLeftMovesMul.symm_apply_apply kxy]; rcases toLeftMovesMul kxy with ⟨ix, iy⟩ | ⟨jx, jy⟩
      · simpa [assocRightEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveLeft x ix) (isOption_moveLeft y iy) (isOption_moveRight z jz)
      · simpa [assocRightEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveRight x jx) (isOption_moveRight y jy) (isOption_moveRight z jz)
    · rw [← toRightMovesMul.symm_apply_apply kxy]
      rcases toRightMovesMul kxy with ⟨ix, jy⟩ | ⟨jx, iy⟩
      · simpa [assocRightEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveLeft x ix) (isOption_moveRight y jy) (isOption_moveLeft z iz)
      · simpa [assocRightEquiv, assocCoreEquiv, prodSumRightEquiv, prodSumLeftEquiv,
          sumFourSwapEquiv] using
          step (isOption_moveRight x jx) (isOption_moveLeft y iy) (isOption_moveLeft z iz)

/-! ### 3. Numericity, Strict Monotonicity, and Equivalence Congruence -/

private theorem toType_mk_toOrd {o : Ordinal.{u}} (x : o.ToType) :
    Ordinal.ToType.mk ⟨x.toOrd.1, x.toOrd.2⟩ = x := by
  obtain ⟨⟨α₀, _⟩, hEq⟩ := Ordinal.ToType.mk.surjective x
  have hα : x.toOrd.1 = α₀ := by rw [← hEq]; simp
  subst hα; exact hEq

private theorem signSeq_moveLeft_eq {s : SignSeq.{u}} (i : s.toPGame.LeftMoves) :
    ∃ (α : Ordinal.{u}) (h : α < s.len),
      s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .plus ∧ s.toPGame.moveLeft i = (s.prefix α).toPGame :=
  let i' := _root_.Equiv.cast (SignSeq.leftMoves_toPGame s) i
  ⟨i'.1.toOrd.1, i'.1.toOrd.2, (toType_mk_toOrd i'.1).symm ▸ i'.2,
    moveLeft_of_eq_mk (SignSeq.toPGame_def s) (SignSeq.leftMoves_toPGame s) i⟩

private theorem signSeq_moveRight_eq {s : SignSeq.{u}} (j : s.toPGame.RightMoves) :
    ∃ (α : Ordinal.{u}) (h : α < s.len),
      s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .minus ∧ s.toPGame.moveRight j = (s.prefix α).toPGame :=
  let j' := _root_.Equiv.cast (SignSeq.rightMoves_toPGame s) j
  ⟨j'.1.toOrd.1, j'.1.toOrd.2, (toType_mk_toOrd j'.1).symm ▸ j'.2,
    moveRight_of_eq_mk (SignSeq.toPGame_def s) (SignSeq.rightMoves_toPGame s) j⟩

private theorem add_lt_add_of_pgame {a b c d : PGame.{u}} (hab : a < b) (hcd : c < d) :
    a + c < b + d :=
  ((add_lt_add_iff_right c).mpr hab).trans ((add_lt_add_iff_left b).mpr hcd)

private theorem pgame_lt_of_cross {a b a' b' : PGame.{u}} (h : a' < b')
    (hab : Game.mk (a + b') = Game.mk (b + a')) : a < b :=
  (add_lt_add_iff_right a').mp (((Equiv.refl (a + a')).lt_congr (Game.mk_eq_mk.mp hab).symm).mpr
    ((add_lt_add_iff_left a).mpr h))

private theorem pgame_le_of_cross {a b a' b' : PGame.{u}} (h : a' ≤ b')
    (hab : Game.mk (a + b') = Game.mk (b + a')) : a ≤ b :=
  (add_le_add_iff_right a').mp (((Equiv.refl (a + a')).le_congr (Game.mk_eq_mk.mp hab).symm).mpr
    ((add_le_add_iff_left a).mpr h))

private def MulAddMulLt (x₁ x₂ y₁ y₂ : PGame.{u}) : Prop := x₁ * y₂ + x₂ * y₁ < x₁ * y₁ + x₂ * y₂

private theorem mulAddMulLt_swap {x₁ x₂ y₁ y₂ : PGame.{u}} (h : MulAddMulLt x₁ x₂ y₁ y₂) :
    MulAddMulLt x₂ x₁ y₂ y₁ :=
  ((add_comm_equiv (x₂ * y₁) (x₁ * y₂)).lt_congr (add_comm_equiv (x₂ * y₂) (x₁ * y₁))).mpr h

private theorem option_lt_first {x₁ x₂ y₁ y₂ y : PGame.{u}} (h : MulAddMulLt x₁ x₂ y₁ y₂) :
    x₁ * y₂ + y * y₁ - x₁ * y₁ < x₂ * y₂ + y * y₁ - x₂ * y₁ :=
  pgame_lt_of_cross h (by simp only [Game.mk_add, Game.mk_sub]; abel)

private theorem option_lt_second {x₁ x y₁ y₂ y : PGame.{u}} (h : MulAddMulLt x₁ x y₁ y₂) :
    x₁ * y + x * y₁ - x₁ * y₁ < x₁ * y + x * y₂ - x₁ * y₂ :=
  pgame_lt_of_cross h (by simp only [Game.mk_add, Game.mk_sub]; abel)

private theorem pgame_lt_iff_of_cross {a b a' b' : PGame.{u}}
    (hab : Game.mk (a + b') = Game.mk (b + a')) : a < b ↔ a' < b' :=
  ⟨fun h ↦ pgame_lt_of_cross h (by
    simp only [Game.mk_add] at hab ⊢; rw [add_comm (Game.mk a'), ← hab, add_comm (Game.mk a)]),
   fun h ↦ pgame_lt_of_cross h hab⟩

private theorem sub_lt_ll_iff {a₁ a₂ b₁ b₂ : PGame.{u}} :
    MulAddMulLt a₁ a₂ b₁ b₂ ↔ a₁ * b₂ + a₂ * b₁ - a₁ * b₁ < a₂ * b₂ :=
  pgame_lt_iff_of_cross (by simp only [Game.mk_add, Game.mk_sub]; abel)

private theorem sub_lt_rr_iff {a₁ a₂ b₁ b₂ : PGame.{u}} :
    MulAddMulLt a₁ a₂ b₁ b₂ ↔ a₂ * b₁ + a₁ * b₂ - a₂ * b₂ < a₁ * b₁ :=
  pgame_lt_iff_of_cross (by simp only [Game.mk_add, Game.mk_sub]; abel)

private theorem sub_gt_lr_iff {a₁ a₂ b₁ b₂ : PGame.{u}} :
    MulAddMulLt a₁ a₂ b₁ b₂ ↔ a₂ * b₁ < a₁ * b₁ + a₂ * b₂ - a₁ * b₂ :=
  pgame_lt_iff_of_cross (by simp only [Game.mk_add, Game.mk_sub]; abel)

private theorem sub_gt_rl_iff {a₁ a₂ b₁ b₂ : PGame.{u}} :
    MulAddMulLt a₁ a₂ b₁ b₂ ↔ a₁ * b₂ < a₂ * b₂ + a₁ * b₁ - a₂ * b₁ :=
  pgame_lt_iff_of_cross (by simp only [Game.mk_add, Game.mk_sub]; abel)

private theorem opt_tri_first_lt {α : Type*} [LinearOrder α] {f : α → PGame.{u}}
    {i₁ i₂ : α} {x y b₁ b₂ : PGame.{u}} (hm₂ : MulAddMulLt (f i₂) x b₁ b₂)
    (hm₁ : MulAddMulLt (f i₁) x b₁ b₂) (h12 : i₁ < i₂ → MulAddMulLt (f i₁) (f i₂) b₁ y)
    (h21 : i₂ < i₁ → MulAddMulLt (f i₂) (f i₁) y b₂) :
    f i₁ * y + x * b₁ - f i₁ * b₁ < f i₂ * y + x * b₂ - f i₂ * b₂ := by
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · exact (option_lt_first (h12 h)).trans (option_lt_second (y := y) hm₂)
  · exact option_lt_second (y := y) hm₂
  · exact (option_lt_second (y := y) hm₁).trans (option_lt_first (mulAddMulLt_swap (h21 h)))

private theorem opt_tri_second_lt {α : Type*} [LinearOrder α] {g : α → PGame.{u}}
    {j₁ j₂ : α} {a₁ a₂ x y : PGame.{u}} (hm₁ : MulAddMulLt a₁ a₂ (g j₁) y)
    (hm₂ : MulAddMulLt a₁ a₂ (g j₂) y) (h12 : j₁ < j₂ → MulAddMulLt a₁ x (g j₁) (g j₂))
    (h21 : j₂ < j₁ → MulAddMulLt x a₂ (g j₂) (g j₁)) :
    a₁ * y + x * g j₁ - a₁ * g j₁ < a₂ * y + x * g j₂ - a₂ * g j₂ := by
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · exact (option_lt_second (h12 h)).trans (option_lt_first hm₂)
  · exact option_lt_first hm₂
  · exact (option_lt_first hm₁).trans (option_lt_second (mulAddMulLt_swap (h21 h)))

private theorem signSeq_prefixLT_lt_cases {s₁ s₂ : SignSeq.{u}} (h : s₁ < s₂) :
    (s₁.PrefixLT s₂) ∨ (s₂.PrefixLT s₁) ∨
      ∃ u : SignSeq.{u}, u.PrefixLT s₁ ∧ u.PrefixLT s₂ ∧ s₁ < u ∧ u < s₂ := by
  obtain ⟨α, hpre, hdiff⟩ := SignSeq.lt_iff.mp h
  have lt_len {s : SignSeq.{u}} {a : Sign} (ha : s.at α = some a) : α < s.len :=
    lt_of_not_ge fun hle ↦ by rw [SignSeq.at_of_le hle] at ha; cases ha
  rcases SignSeq.optLt_iff.mp hdiff with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
  · have hα₂ := SignSeq.at_eq_none_iff.mp hs₂
    have hs₂_eq : s₁.prefix s₂.len = s₂ := SignSeq.ext_iff_at.mpr fun β ↦ by
      rw [SignSeq.at_prefix]; split_ifs with hβ
      exacts [hpre β (hβ.trans_le hα₂), (SignSeq.at_of_le (le_of_not_gt hβ)).symm]
    exact Or.inr (Or.inl (SignSeq.prefixLT_iff_exists_prefix.mpr
      ⟨s₂.len, hα₂.trans_lt (lt_len hs₁), hs₂_eq.symm⟩))
  · have hα₁ := SignSeq.at_eq_none_iff.mp hs₁
    have hs₁_eq : s₂.prefix s₁.len = s₁ := SignSeq.ext_iff_at.mpr fun β ↦ by
      rw [SignSeq.at_prefix]; split_ifs with hβ
      exacts [(hpre β (hβ.trans_le hα₁)).symm, (SignSeq.at_of_le (le_of_not_gt hβ)).symm]
    exact Or.inl (SignSeq.prefixLT_iff_exists_prefix.mpr
      ⟨s₁.len, hα₁.trans_lt (lt_len hs₂), hs₁_eq.symm⟩)
  · have hα₁ := lt_len hs₁; have hα₂ := lt_len hs₂
    have hu_eq : s₂.prefix α = s₁.prefix α := SignSeq.ext_iff_at.mpr fun β ↦ by
      rw [SignSeq.at_prefix, SignSeq.at_prefix]; split_ifs with hβ <;> [exact (hpre β hβ).symm; rfl]
    exact Or.inr (Or.inr ⟨s₁.prefix α, SignSeq.prefixLT_iff_exists_prefix.mpr ⟨α, hα₁, rfl⟩,
      SignSeq.prefixLT_iff_exists_prefix.mpr ⟨α, hα₂, hu_eq.symm⟩,
      SignSeq.lt_prefix_of_eq_minus hα₁ (Option.some.inj (SignSeq.at_of_lt hα₁ ▸ hs₁)),
      hu_eq ▸ SignSeq.prefix_lt_of_eq_plus hα₂ (Option.some.inj (SignSeq.at_of_lt hα₂ ▸ hs₂))⟩)

private theorem signSeq_prefixLT_plus {s₁ s₂ : SignSeq.{u}} (hp : s₁.PrefixLT s₂) (hlt : s₁ < s₂) :
    ∃ i : s₂.toPGame.LeftMoves, s₂.toPGame.moveLeft i = s₁.toPGame := by
  obtain ⟨α, hα, rfl⟩ := SignSeq.prefixLT_iff_exists_prefix.mp hp
  cases hc : s₂.seq (Ordinal.ToType.mk ⟨α, hα⟩) with
  | plus =>
    let e := _root_.Equiv.cast (SignSeq.leftMoves_toPGame s₂)
    let x : {i : s₂.len.ToType // s₂.seq i = .plus} := ⟨Ordinal.ToType.mk ⟨α, hα⟩, hc⟩
    refine ⟨e.symm x, ?_⟩
    have hm := moveLeft_of_eq_mk (SignSeq.toPGame_def s₂) (SignSeq.leftMoves_toPGame s₂) (e.symm x)
    rw [show e (e.symm x) = x from e.apply_symm_apply x] at hm; simpa [x] using hm
  | minus => exact absurd (SignSeq.lt_prefix_of_eq_minus hα hc) (lt_asymm hlt)

private theorem signSeq_prefixLT_minus {s₁ s₂ : SignSeq.{u}} (hp : s₁.PrefixLT s₂) (hlt : s₂ < s₁) :
    ∃ j : s₂.toPGame.RightMoves, s₂.toPGame.moveRight j = s₁.toPGame := by
  obtain ⟨α, hα, rfl⟩ := SignSeq.prefixLT_iff_exists_prefix.mp hp
  cases hc : s₂.seq (Ordinal.ToType.mk ⟨α, hα⟩) with
  | minus =>
    let e := _root_.Equiv.cast (SignSeq.rightMoves_toPGame s₂)
    let x : {j : s₂.len.ToType // s₂.seq j = .minus} := ⟨Ordinal.ToType.mk ⟨α, hα⟩, hc⟩
    refine ⟨e.symm x, ?_⟩
    have hm := moveRight_of_eq_mk (SignSeq.toPGame_def s₂)
      (SignSeq.rightMoves_toPGame s₂) (e.symm x)
    rw [show e (e.symm x) = x from e.apply_symm_apply x] at hm; simpa [x] using hm
  | plus => exact absurd (SignSeq.prefix_lt_of_eq_plus hα hc) (lt_asymm hlt)

private theorem seq_at_prefix_lt {s : SignSeq.{u}} {α₁ α₂ : Ordinal.{u}}
    (h12 : α₁ < α₂) (h₂ : α₂ < s.len) :
    (s.prefix α₂).seq (Ordinal.ToType.mk ⟨α₁, by rw [SignSeq.len_prefix_of_le h₂.le]; exact h12⟩) =
      s.seq (Ordinal.ToType.mk ⟨α₁, h12.trans h₂⟩) := by
  have ha := SignSeq.at_prefix s α₂ α₁
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h,
    SignSeq.at_of_lt (by rw [SignSeq.len_prefix_of_le h₂.le]; exact h12),
    SignSeq.at_of_lt (h12.trans h₂)] at ha
  exact Option.some.inj ha

private theorem prefix_lt_prefix_of_plus {s : SignSeq.{u}} {α₁ α₂ : Ordinal.{u}}
    (h12 : α₁ < α₂) (h₂ : α₂ < s.len)
    (hp : s.seq (Ordinal.ToType.mk ⟨α₁, h12.trans h₂⟩) = .plus) : s.prefix α₁ < s.prefix α₂ := by
  have hlt := SignSeq.prefix_lt_of_eq_plus (by rw [SignSeq.len_prefix_of_le h₂.le]; exact h12)
    ((seq_at_prefix_lt h12 h₂).trans hp)
  rwa [SignSeq.prefix_prefix, min_eq_right h12.le] at hlt

private theorem prefix_lt_prefix_of_minus {s : SignSeq.{u}} {α₁ α₂ : Ordinal.{u}}
    (h12 : α₁ < α₂) (h₂ : α₂ < s.len)
    (hm : s.seq (Ordinal.ToType.mk ⟨α₁, h12.trans h₂⟩) = .minus) : s.prefix α₂ < s.prefix α₁ := by
  have hlt := SignSeq.lt_prefix_of_eq_minus (by rw [SignSeq.len_prefix_of_le h₂.le]; exact h12)
    ((seq_at_prefix_lt h12 h₂).trans hm)
  rwa [SignSeq.prefix_prefix, min_eq_right h12.le] at hlt

private theorem signSeq_mul_pair_aux (p : Ordinal.{u} × Ordinal.{u}) :
    (∀ s t : SignSeq.{u}, s.len ≤ p.1 → t.len ≤ p.2 → IsNumeric (s.toPGame * t.toPGame)) ∧
      (∀ s₁ s₂ t₁ t₂ : SignSeq.{u}, s₁.len ≤ p.1 → s₂.len ≤ p.1 → t₁.len ≤ p.2 →
        t₂.len ≤ p.2 → s₁ < s₂ → t₁ < t₂ →
          MulAddMulLt s₁.toPGame s₂.toPGame t₁.toPGame t₂.toPGame) := by
  refine (WellFounded.prod_lex wellFounded_lt wellFounded_lt).induction
    (C := fun p ↦ (∀ s t : SignSeq.{u}, s.len ≤ p.1 → t.len ≤ p.2 →
      IsNumeric (s.toPGame * t.toPGame)) ∧
      (∀ s₁ s₂ t₁ t₂ : SignSeq.{u}, s₁.len ≤ p.1 → s₂.len ≤ p.1 → t₁.len ≤ p.2 →
        t₂.len ≤ p.2 → s₁ < s₂ → t₁ < t₂ → MulAddMulLt s₁.toPGame s₂.toPGame t₁.toPGame t₂.toPGame))
    p fun ⟨a, b⟩ ih ↦ ?_
  have hnum : ∀ s t : SignSeq.{u}, s.len ≤ a → t.len ≤ b → IsNumeric (s.toPGame * t.toPGame) := by
    intro s t hs ht
    have hnum_sub {α β : Ordinal.{u}} (hα : α < s.len) (hβ : β < t.len) :
        IsNumeric ((s.prefix α).toPGame * t.toPGame + s.toPGame * (t.prefix β).toPGame -
          (s.prefix α).toPGame * (t.prefix β).toPGame) := by
      have la : (s.prefix α).len = α := SignSeq.len_prefix_of_le hα.le
      have lb : (t.prefix β).len = β := SignSeq.len_prefix_of_le hβ.le
      have hlt1 : (s.prefix α).len < a := by rw [la]; exact hα.trans_le hs
      have hlt2 : (t.prefix β).len < b := by rw [lb]; exact hβ.trans_le ht
      have _ := (ih ((s.prefix α).len, t.len) (Prod.Lex.left t.len b hlt1)).1 _ _ le_rfl le_rfl
      have _ := (ih (s.len, (t.prefix β).len) (by
        rcases lt_or_eq_of_le hs with h | rfl
        exacts [Prod.Lex.left (t.prefix β).len b h, Prod.Lex.right s.len hlt2])).1 _ _ le_rfl le_rfl
      have _ := (ih ((s.prefix α).len, (t.prefix β).len)
        (Prod.Lex.left (t.prefix β).len b hlt1)).1 _ _ le_rfl le_rfl
      infer_instance
    let ltL {α₁ α₂ : Ordinal.{u}} {t₁ t₂ : SignSeq.{u}} (h₁ : α₁ < s.len) (h₂ : α₂ < s.len)
        (ht₁ : t₁.len ≤ b) (ht₂ : t₂.len ≤ b) :=
      (ih (max (s.prefix α₁).len (s.prefix α₂).len, b) (Prod.Lex.left b b (by
        rw [SignSeq.len_prefix_of_le h₁.le, SignSeq.len_prefix_of_le h₂.le]
        exact max_lt (h₁.trans_le hs) (h₂.trans_le hs)))).2
        (s.prefix α₁) (s.prefix α₂) t₁ t₂ (le_max_left _ _) (le_max_right _ _) ht₁ ht₂
    let ltR {s₁ s₂ : SignSeq.{u}} {β₁ β₂ : Ordinal.{u}} (hs₁ : s₁.len ≤ a) (hs₂ : s₂.len ≤ a)
        (g₁ : β₁ < t.len) (g₂ : β₂ < t.len) :=
      (ih (max s₁.len s₂.len, max (t.prefix β₁).len (t.prefix β₂).len) (by
        rcases lt_or_eq_of_le (max_le hs₁ hs₂) with hlt | heq
        · exact Prod.Lex.left _ b hlt
        · rw [heq]; exact Prod.Lex.right a (by
            rw [SignSeq.len_prefix_of_le g₁.le, SignSeq.len_prefix_of_le g₂.le]
            exact max_lt (g₁.trans_le ht) (g₂.trans_le ht)))).2
        s₁ s₂ (t.prefix β₁) (t.prefix β₂) (le_max_left _ _) (le_max_right _ _)
        (le_max_left _ _) (le_max_right _ _)
    have len_s {α : Ordinal.{u}} (hα : α < s.len) : (s.prefix α).len ≤ a :=
      (SignSeq.len_prefix_of_le hα.le).trans_le (hα.le.trans hs)
    have len_t {β : Ordinal.{u}} (hβ : β < t.len) : (t.prefix β).len ≤ b :=
      (SignSeq.len_prefix_of_le hβ.le).trans_le (hβ.le.trans ht)
    refine IsNumeric.mk ?_ ?_ ?_
    · rw [forall_leftMoves_mul]
      refine ⟨fun i i' ↦ forall_rightMoves_mul.mpr ⟨fun i₂ j' ↦ ?_, fun j i'₂ ↦ ?_⟩,
        fun j j' ↦ forall_rightMoves_mul.mpr ⟨fun i j'₂ ↦ ?_, fun j₂ i' ↦ ?_⟩⟩
      · obtain ⟨_, hα₁, hp₁, hi₁⟩ := signSeq_moveLeft_eq i
        obtain ⟨_, hβ₁, hq₁, hi'₁⟩ := signSeq_moveLeft_eq i'
        obtain ⟨_, hα₂, hp₂, hi₂⟩ := signSeq_moveLeft_eq i₂
        obtain ⟨_, hβ₂, hq₂, hj'⟩ := signSeq_moveRight_eq j'
        rw [mul_moveLeft_inl, mul_moveRight_inl, hi₁, hi'₁, hi₂, hj']
        have ht1 := SignSeq.prefix_lt_of_eq_plus hβ₁ hq₁
        have ht2 := SignSeq.lt_prefix_of_eq_minus hβ₂ hq₂
        exact opt_tri_first_lt (f := fun α ↦ (s.prefix α).toPGame)
          (ltR (len_s hα₂) hs hβ₁ hβ₂ (SignSeq.prefix_lt_of_eq_plus hα₂ hp₂) (ht1.trans ht2))
          (ltR (len_s hα₁) hs hβ₁ hβ₂ (SignSeq.prefix_lt_of_eq_plus hα₁ hp₁) (ht1.trans ht2))
          (fun h ↦ ltL hα₁ hα₂ (len_t hβ₁) ht (prefix_lt_prefix_of_plus h hα₂ hp₁) ht1)
          (fun h ↦ ltL hα₂ hα₁ ht (len_t hβ₂) (prefix_lt_prefix_of_plus h hα₁ hp₂) ht2)
      · obtain ⟨_, hα₁, hp₁, hi₁⟩ := signSeq_moveLeft_eq i
        obtain ⟨_, hβ₁, hq₁, hi'₁⟩ := signSeq_moveLeft_eq i'
        obtain ⟨_, hα₂, hm₂, hj⟩ := signSeq_moveRight_eq j
        obtain ⟨_, hβ₂, hp₂, hi'₂⟩ := signSeq_moveLeft_eq i'₂
        rw [mul_moveLeft_inl, mul_moveRight_inr, hi₁, hi'₁, hj, hi'₂]
        have hs1 := SignSeq.prefix_lt_of_eq_plus hα₁ hp₁
        have hs2 := SignSeq.lt_prefix_of_eq_minus hα₂ hm₂
        exact opt_tri_second_lt (g := fun β ↦ (t.prefix β).toPGame)
          (ltL hα₁ hα₂ (len_t hβ₁) ht (hs1.trans hs2) (SignSeq.prefix_lt_of_eq_plus hβ₁ hq₁))
          (ltL hα₁ hα₂ (len_t hβ₂) ht (hs1.trans hs2) (SignSeq.prefix_lt_of_eq_plus hβ₂ hp₂))
          (fun h ↦ ltR (len_s hα₁) hs hβ₁ hβ₂ hs1 (prefix_lt_prefix_of_plus h hβ₂ hq₁))
          (fun h ↦ ltR hs (len_s hα₂) hβ₂ hβ₁ hs2 (prefix_lt_prefix_of_plus h hβ₁ hp₂))
      · obtain ⟨_, hα₁, hm₁, hj⟩ := signSeq_moveRight_eq j
        obtain ⟨_, hβ₁, hm'₁, hj'⟩ := signSeq_moveRight_eq j'
        obtain ⟨_, hα₂, hp₂, hi⟩ := signSeq_moveLeft_eq i
        obtain ⟨_, hβ₂, hm₂, hj'₂⟩ := signSeq_moveRight_eq j'₂
        rw [mul_moveLeft_inr, mul_moveRight_inl, hj, hj', hi, hj'₂]
        have hs1 := SignSeq.lt_prefix_of_eq_minus hα₁ hm₁
        have hs2 := SignSeq.prefix_lt_of_eq_plus hα₂ hp₂
        let sw := @mulAddMulLt_swap; let lm := @SignSeq.lt_prefix_of_eq_minus
        exact opt_tri_second_lt (g := fun β ↦ (t.prefix β).toPGame)
          (sw (ltL hα₂ hα₁ ht (len_t hβ₁) (hs2.trans hs1) (lm hβ₁ hm'₁)))
          (sw (ltL hα₂ hα₁ ht (len_t hβ₂) (hs2.trans hs1) (lm hβ₂ hm₂)))
          (fun h ↦ sw (ltR hs (len_s hα₁) hβ₂ hβ₁ hs1 (prefix_lt_prefix_of_minus h hβ₂ hm'₁)))
          (fun h ↦ sw (ltR (len_s hα₂) hs hβ₁ hβ₂ hs2 (prefix_lt_prefix_of_minus h hβ₁ hm₂)))
      · obtain ⟨_, hα₁, hm₁, hj₁⟩ := signSeq_moveRight_eq j
        obtain ⟨_, hβ₁, hm'₁, hj'⟩ := signSeq_moveRight_eq j'
        obtain ⟨_, hα₂, hm₂, hj₂⟩ := signSeq_moveRight_eq j₂
        obtain ⟨_, hβ₂, hp₂, hi'⟩ := signSeq_moveLeft_eq i'
        rw [mul_moveLeft_inr, mul_moveRight_inr, hj₁, hj', hj₂, hi']
        have ht1 := SignSeq.lt_prefix_of_eq_minus hβ₁ hm'₁
        have ht2 := SignSeq.prefix_lt_of_eq_plus hβ₂ hp₂
        let sw := @mulAddMulLt_swap; let lm := @SignSeq.lt_prefix_of_eq_minus
        exact opt_tri_first_lt (f := fun α ↦ (s.prefix α).toPGame)
          (sw (ltR hs (len_s hα₂) hβ₂ hβ₁ (lm hα₂ hm₂) (ht2.trans ht1)))
          (sw (ltR hs (len_s hα₁) hβ₂ hβ₁ (lm hα₁ hm₁) (ht2.trans ht1)))
          (fun h ↦ sw (ltL hα₂ hα₁ ht (len_t hβ₁) (prefix_lt_prefix_of_minus h hα₂ hm₁) ht1))
          (fun h ↦ sw (ltL hα₁ hα₂ (len_t hβ₂) ht (prefix_lt_prefix_of_minus h hα₁ hm₂) ht2))
    · rw [forall_leftMoves_mul]; refine ⟨fun i i' ↦ ?_, fun j j' ↦ ?_⟩
      · obtain ⟨_, hα, _, hi⟩ := signSeq_moveLeft_eq i
        obtain ⟨_, hβ, _, hi'⟩ := signSeq_moveLeft_eq i'; rw [mul_moveLeft_inl, hi, hi']
        exact hnum_sub hα hβ
      · obtain ⟨_, hα, _, hj⟩ := signSeq_moveRight_eq j
        obtain ⟨_, hβ, _, hj'⟩ := signSeq_moveRight_eq j'; rw [mul_moveLeft_inr, hj, hj']
        exact hnum_sub hα hβ
    · rw [forall_rightMoves_mul]; refine ⟨fun i j' ↦ ?_, fun j i' ↦ ?_⟩
      · obtain ⟨_, hα, _, hi⟩ := signSeq_moveLeft_eq i
        obtain ⟨_, hβ, _, hj'⟩ := signSeq_moveRight_eq j'; rw [mul_moveRight_inl, hi, hj']
        exact hnum_sub hα hβ
      · obtain ⟨_, hα, _, hj⟩ := signSeq_moveRight_eq j
        obtain ⟨_, hβ, _, hi'⟩ := signSeq_moveLeft_eq i'; rw [mul_moveRight_inr, hj, hi']
        exact hnum_sub hα hβ
  refine ⟨hnum, ?_⟩
  have hprefix_all {s₁ s₂ t₁ t₂ : SignSeq.{u}} (hs₁ : s₁.len ≤ a) (hs₂ : s₂.len ≤ a)
      (ht₁ : t₁.len ≤ b) (ht₂ : t₂.len ≤ b) (hps : s₁.PrefixLT s₂ ∨ s₂.PrefixLT s₁)
      (hpt : t₁.PrefixLT t₂ ∨ t₂.PrefixLT t₁) (hs₁₂ : s₁ < s₂) (ht₁₂ : t₁ < t₂) :
      MulAddMulLt s₁.toPGame s₂.toPGame t₁.toPGame t₂.toPGame := by
    rcases hps with hps | hps <;> rcases hpt with hpt | hpt
    · obtain ⟨i, hi⟩ := signSeq_prefixLT_plus hps hs₁₂
      obtain ⟨i', hi'⟩ := signSeq_prefixLT_plus hpt ht₁₂; have _ := hnum s₂ t₂ hs₂ ht₂
      have hlt := IsNumeric.moveLeft_lt _ (toLeftMovesMul.symm (Sum.inl (i, i')))
      rw [mul_moveLeft_inl, hi, hi'] at hlt; exact sub_lt_ll_iff.mpr hlt
    · obtain ⟨i, hi⟩ := signSeq_prefixLT_plus hps hs₁₂
      obtain ⟨j', hj'⟩ := signSeq_prefixLT_minus hpt ht₁₂; have _ := hnum s₂ t₁ hs₂ ht₁
      have hlt := IsNumeric.lt_moveRight _ (toRightMovesMul.symm (Sum.inl (i, j')))
      rw [mul_moveRight_inl, hi, hj'] at hlt; exact sub_gt_lr_iff.mpr hlt
    · obtain ⟨j, hj⟩ := signSeq_prefixLT_minus hps hs₁₂
      obtain ⟨i', hi'⟩ := signSeq_prefixLT_plus hpt ht₁₂; have _ := hnum s₁ t₂ hs₁ ht₂
      have hlt := IsNumeric.lt_moveRight _ (toRightMovesMul.symm (Sum.inr (j, i')))
      rw [mul_moveRight_inr, hj, hi'] at hlt; exact sub_gt_rl_iff.mpr hlt
    · obtain ⟨j, hj⟩ := signSeq_prefixLT_minus hps hs₁₂
      obtain ⟨j', hj'⟩ := signSeq_prefixLT_minus hpt ht₁₂; have _ := hnum s₁ t₁ hs₁ ht₁
      have hlt := IsNumeric.moveLeft_lt _ (toLeftMovesMul.symm (Sum.inr (j, j')))
      rw [mul_moveLeft_inr, hj, hj'] at hlt; exact sub_lt_rr_iff.mpr hlt
  have hprefix_left {s₁ s₂ t₁ t₂ : SignSeq.{u}} (hs₁ : s₁.len ≤ a) (hs₂ : s₂.len ≤ a)
      (ht₁ : t₁.len ≤ b) (ht₂ : t₂.len ≤ b) (hps : s₁.PrefixLT s₂ ∨ s₂.PrefixLT s₁)
      (hs₁₂ : s₁ < s₂) (ht₁₂ : t₁ < t₂) :
      MulAddMulLt s₁.toPGame s₂.toPGame t₁.toPGame t₂.toPGame := by
    rcases signSeq_prefixLT_lt_cases ht₁₂ with hpt | hpt | ⟨v, hv₁, hv₂, htv₁, htv₂⟩
    exacts [hprefix_all hs₁ hs₂ ht₁ ht₂ hps (Or.inl hpt) hs₁₂ ht₁₂,
      hprefix_all hs₁ hs₂ ht₁ ht₂ hps (Or.inr hpt) hs₁₂ ht₁₂, by
      obtain ⟨β, hβ, rfl⟩ := SignSeq.prefixLT_iff_exists_prefix.mp hv₁
      have hv_len : (t₁.prefix β).len ≤ b :=
        (SignSeq.len_prefix_of_le hβ.le).trans_le (hβ.le.trans ht₁)
      exact pgame_lt_of_cross (add_lt_add_of_pgame
        (hprefix_all hs₁ hs₂ ht₁ hv_len hps (Or.inr hv₁) hs₁₂ htv₁)
        (hprefix_all hs₁ hs₂ hv_len ht₂ hps (Or.inl hv₂) hs₁₂ htv₂))
        (by simp only [Game.mk_add]; abel)]
  intro s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hs₁₂ ht₁₂
  rcases signSeq_prefixLT_lt_cases hs₁₂ with hps | hps | ⟨u, hu₁, hu₂, hsu₁, hsu₂⟩
  exacts [hprefix_left hs₁ hs₂ ht₁ ht₂ (Or.inl hps) hs₁₂ ht₁₂,
    hprefix_left hs₁ hs₂ ht₁ ht₂ (Or.inr hps) hs₁₂ ht₁₂, by
    obtain ⟨α, hα, rfl⟩ := SignSeq.prefixLT_iff_exists_prefix.mp hu₁
    have hu_len : (s₁.prefix α).len ≤ a :=
      (SignSeq.len_prefix_of_le hα.le).trans_le (hα.le.trans hs₁)
    exact pgame_lt_of_cross (add_lt_add_of_pgame
      (hprefix_left hs₁ hu_len ht₁ ht₂ (Or.inr hu₁) hsu₁ ht₁₂)
      (hprefix_left hu_len hs₂ ht₁ ht₂ (Or.inl hu₂) hsu₂ ht₁₂))
      (by simp only [Game.mk_add]; abel)]

private theorem signSeq_isNumeric_mul (s t : SignSeq.{u}) : IsNumeric (s.toPGame * t.toPGame) :=
  (signSeq_mul_pair_aux (s.len, t.len)).1 s t le_rfl le_rfl

private theorem signSeq_mulAddMulLt {s₁ s₂ t₁ t₂ : SignSeq.{u}} (hs : s₁ < s₂) (ht : t₁ < t₂) :
    MulAddMulLt s₁.toPGame s₂.toPGame t₁.toPGame t₂.toPGame :=
  (signSeq_mul_pair_aux (max s₁.len s₂.len, max t₁.len t₂.len)).2 s₁ s₂ t₁ t₂
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) hs ht

private theorem signSeq_mulAddMulLe {s₁ s₂ t₁ t₂ : SignSeq.{u}} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    s₁.toPGame * t₂.toPGame + s₂.toPGame * t₁.toPGame ≤
      s₁.toPGame * t₁.toPGame + s₂.toPGame * t₂.toPGame := by
  rcases lt_or_eq_of_le hs with hs_lt | rfl
  · rcases lt_or_eq_of_le ht with ht_lt | rfl
    exacts [(signSeq_mulAddMulLt hs_lt ht_lt).le, (Equiv.refl _).le]
  · exact (add_comm_equiv _ _).le

private noncomputable def canon (x : PGame.{u}) [IsNumeric x] : SignSeq.{u} :=
  SignSeq.toSurrealOrderIso.symm (Surreal.mk x)

private theorem canon_equiv (x : PGame.{u}) [IsNumeric x] : x.Equiv (canon x).toPGame := by
  refine Surreal.mk_eq_mk.mp ?_
  rw [← SignSeq.toSurreal_def, canon, ← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]

private theorem canon_lt_iff {x y : PGame.{u}} [IsNumeric x] [IsNumeric y] :
    canon x < canon y ↔ x < y := by simp only [canon, OrderIso.lt_iff_lt, Surreal.mk_lt_mk]

private theorem canon_le_iff {x y : PGame.{u}} [IsNumeric x] [IsNumeric y] :
    canon x ≤ canon y ↔ x ≤ y := by simp only [canon, OrderIso.le_iff_le, Surreal.mk_le_mk]

private theorem canon_len_le_birthday (x : PGame.{u}) [IsNumeric x] :
    (canon x).len ≤ x.birthday := by
  suffices ∀ (a : PGame.{u}) [IsNumeric a], (canon a).len ≤ a.birthday from this x
  intro a
  refine Subsequent.induction (C := fun a ↦ ∀ [IsNumeric a], (canon a).len ≤ a.birthday) a
    fun x ih hx ↦ ?_
  by_contra hlt; rw [_root_.not_le] at hlt
  let s := canon x; let u := s.prefix x.birthday
  have hne : u.toSurreal ≠ Surreal.mk x := fun h ↦
    (by rw [SignSeq.len_prefix_of_le hlt.le]; exact hlt : u.len < s.len).ne
      (congrArg SignSeq.len (SignSeq.strictMono_toSurreal.injective (h.trans (by
        dsimp [s, canon]; rw [← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]))))
  have hpre_lt_aux (y : SignSeq.{u}) (α : Ordinal.{u}) (hpre : ∀ β < α, y.at β = s.at β)
      (hdiff : y.at α ≠ s.at α) (h2 : y.len < x.birthday) :
      α < x.birthday ∧ (∀ β < α, y.at β = u.at β) := by
    have hαx : α < x.birthday := by
      by_contra hge; rw [_root_.not_lt] at hge
      have hpre' := hpre y.len (h2.trans_le hge); rw [SignSeq.at_of_le le_rfl] at hpre'
      exact hdiff ((SignSeq.at_of_le (h2.le.trans hge)).trans (SignSeq.at_of_le
        ((SignSeq.at_eq_none_iff.mp hpre'.symm).trans (h2.le.trans hge))).symm)
    exact ⟨hαx, fun β hβ ↦ (SignSeq.at_prefix s x.birthday β).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd (hβ.trans hαx) h) ▸ hpre β hβ⟩
  have hne_of_optLt {a b : Option Sign} (h : SignSeq.OptLt a b) : a ≠ b := fun heq ↦ by
    rw [heq] at h
    rcases SignSeq.optLt_iff.mp h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> cases p.symm.trans q
  have ha_eq {α : Ordinal.{u}} (hα : α < u.len) :
      α < x.birthday ∧ u.prefix α = s.prefix α ∧ u.at α = s.at α := by
    have hαx : α < x.birthday := by dsimp [u] at hα; rwa [SignSeq.len_prefix_of_le hlt.le] at hα
    exact ⟨hαx, by rw [SignSeq.prefix_prefix, min_eq_right hαx.le],
      by rw [SignSeq.at_prefix, ite_eq_left_iff.mpr fun h ↦ absurd hαx h]⟩
  rcases IsNumeric.le_total u.toPGame x with hux | hxu
  · have hnot : ¬ x ≤ u.toPGame := fun hxu' ↦
      hne (SignSeq.toSurreal_def u ▸ Surreal.mk_eq_mk.mpr ⟨hux, hxu'⟩)
    rw [IsNumeric.le_iff_forall_lt, not_and_or] at hnot; rcases hnot with h1 | h2
    · refine h1 fun i ↦ ?_
      obtain ⟨α, hpre, hdiff⟩ := SignSeq.lt_iff.mp (canon_lt_iff.mpr (IsNumeric.moveLeft_lt x i))
      obtain ⟨hαx, hpre'⟩ := hpre_lt_aux _ α hpre (hne_of_optLt hdiff)
        ((ih _ (Subsequent.moveLeft x i)).trans_lt (birthday_moveLeft_lt x i))
      exact ((canon_equiv _).lt_congr (Equiv.refl _)).mpr (SignSeq.toPGame_lt_of_lt
        (SignSeq.lt_iff.mpr ⟨α, hpre', by
          rwa [SignSeq.at_prefix, ite_eq_left_iff.mpr fun h ↦ absurd hαx h]⟩))
    · push Not at h2; obtain ⟨j₀, hj₀⟩ := h2; obtain ⟨α, hα, hm, hj₀eq⟩ := signSeq_moveRight_eq j₀
      obtain ⟨hαx, hup, hua⟩ := ha_eq hα
      rw [SignSeq.at_of_lt hα, SignSeq.at_of_lt (hαx.trans hlt)] at hua; rw [hj₀eq, hup] at hj₀
      exact hj₀ (((canon_equiv x).lt_congr (Equiv.refl _)).mpr (SignSeq.toPGame_lt_of_lt
        (SignSeq.lt_prefix_of_eq_minus (hαx.trans hlt) ((Option.some.inj hua) ▸ hm))))
  · have hnot : ¬ u.toPGame ≤ x := fun hux' ↦
      hne (SignSeq.toSurreal_def u ▸ Surreal.mk_eq_mk.mpr ⟨hux', hxu⟩)
    rw [IsNumeric.le_iff_forall_lt, not_and_or] at hnot; rcases hnot with h1 | h2
    · push Not at h1; obtain ⟨i₀, hi₀⟩ := h1; obtain ⟨α, hα, hp, hi₀eq⟩ := signSeq_moveLeft_eq i₀
      obtain ⟨hαx, hup, hua⟩ := ha_eq hα
      rw [SignSeq.at_of_lt hα, SignSeq.at_of_lt (hαx.trans hlt)] at hua; rw [hi₀eq, hup] at hi₀
      exact hi₀ (((Equiv.refl _).lt_congr (canon_equiv x).symm).mp (SignSeq.toPGame_lt_of_lt
        (SignSeq.prefix_lt_of_eq_plus (hαx.trans hlt) ((Option.some.inj hua) ▸ hp))))
    · refine h2 fun j ↦ ?_
      obtain ⟨α, hpre, hdiff⟩ := SignSeq.lt_iff.mp (canon_lt_iff.mpr (IsNumeric.lt_moveRight x j))
      obtain ⟨hαx, hpre'⟩ := hpre_lt_aux _ α (fun β hβ ↦ (hpre β hβ).symm)
        (hne_of_optLt hdiff).symm ((ih _ (Subsequent.moveRight x j)).trans_lt
          (birthday_moveRight_lt x j))
      exact ((Equiv.refl _).lt_congr (canon_equiv _)).mpr (SignSeq.toPGame_lt_of_lt
        (SignSeq.lt_iff.mpr ⟨α, fun β hβ ↦ (hpre' β hβ).symm, by
          rwa [SignSeq.at_prefix, ite_eq_left_iff.mpr fun h ↦ absurd hαx h]⟩))

private theorem not_fits_canon_option {x opt : PGame.{u}} [IsNumeric x] [IsNumeric opt]
    (hb : opt.birthday < (canon x).len) : ¬ opt.Fits x := fun hfits ↦ by
  obtain ⟨w, _, _, hw_min, hw_eq⟩ := IsNumeric.exists_minimal_birthday_fits x
  have hlen : (canon x).len ≤ w.birthday := by
    change (SignSeq.toSurrealOrderIso.symm (Surreal.mk x)).len ≤ w.birthday
    rw [← Surreal.mk_eq_mk.mpr hw_eq]; exact canon_len_le_birthday w
  exact hb.not_ge (hlen.trans (hw_min _ hfits))

private theorem exists_le_moveLeft_of_canon (x : PGame.{u}) [IsNumeric x]
    (i : (canon x).toPGame.LeftMoves) :
    ∃ i₀ : x.LeftMoves, (canon x).toPGame.moveLeft i ≤ x.moveLeft i₀ := by
  classical
  obtain ⟨α, hα, _, hi⟩ := signSeq_moveLeft_eq i
  have hnot := not_fits_canon_option (x := x) (opt := (canon x).toPGame.moveLeft i)
    (by rw [hi, SignSeq.birthday_toPGame, SignSeq.len_prefix_of_le hα.le]; exact hα)
  rw [fits_iff, not_and_or] at hnot; rcases hnot with hL | hR
  · push Not at hL; obtain ⟨i₀, hi₀⟩ := hL
    exact ⟨i₀, by by_contra h; exact hi₀ (IsNumeric.not_le_iff_lt.mp h)⟩
  · exact absurd (fun j ↦ (IsNumeric.moveLeft_lt _ i).trans
      (((canon_equiv x).symm.lt_congr (Equiv.refl _)).mpr (IsNumeric.lt_moveRight x j))) hR

private theorem exists_moveRight_le_of_canon (x : PGame.{u}) [IsNumeric x]
    (j : (canon x).toPGame.RightMoves) :
    ∃ j₀ : x.RightMoves, x.moveRight j₀ ≤ (canon x).toPGame.moveRight j := by
  classical
  obtain ⟨α, hα, _, hj⟩ := signSeq_moveRight_eq j
  have hnot := not_fits_canon_option (x := x) (opt := (canon x).toPGame.moveRight j)
    (by rw [hj, SignSeq.birthday_toPGame, SignSeq.len_prefix_of_le hα.le]; exact hα)
  rw [fits_iff, not_and_or] at hnot; rcases hnot with hL | hR
  · exact absurd (fun i ↦ (((Equiv.refl _).lt_congr (canon_equiv x)).mp
      (IsNumeric.moveLeft_lt x i)).trans (IsNumeric.lt_moveRight _ j)) hL
  · push Not at hR; obtain ⟨j₀, hj₀⟩ := hR
    exact ⟨j₀, by by_contra h; exact hj₀ (IsNumeric.not_le_iff_lt.mp h)⟩

private theorem canon_prefix_toPGame {s : SignSeq.{u}} {α : Ordinal.{u}} {z : PGame.{u}}
    [IsNumeric z] (hz : z = (s.prefix α).toPGame) : (canon z).toPGame = z := by
  have h : canon z = s.prefix α := SignSeq.strictMono_toSurreal.injective (by
    rw [canon, ← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply, SignSeq.toSurreal_def]
    exact Surreal.mk_eq_mk.mpr (hz ▸ Equiv.refl _))
  rw [h, hz]

private theorem mulAddMulLe_swap {a₁ a₂ b₁ b₂ : PGame.{u}}
    (h : a₁ * b₂ + a₂ * b₁ ≤ a₁ * b₁ + a₂ * b₂) : a₂ * b₁ + a₁ * b₂ ≤ a₂ * b₂ + a₁ * b₁ :=
  ((add_comm_equiv _ _).le_congr (add_comm_equiv _ _)).mpr h

private theorem step_le_of_mulAddMulLe {A₁ A₂ A₀ B₁ B₂ B₀ : PGame.{u}}
    (h1 : A₁ * B₀ + A₂ * B₁ ≤ A₁ * B₁ + A₂ * B₀) (h2 : A₂ * B₂ + A₀ * B₁ ≤ A₂ * B₁ + A₀ * B₂) :
    A₁ * B₀ + A₀ * B₁ - A₁ * B₁ ≤ A₂ * B₀ + A₀ * B₂ - A₂ * B₂ :=
  pgame_le_of_cross (add_le_add h1 h2) (by simp only [Game.mk_add, Game.mk_sub]; abel)

private theorem isNumeric_and_equiv_canon_mul (x y : PGame.{u}) [IsNumeric x] [IsNumeric y] :
    IsNumeric (x * y) ∧ (x * y).Equiv ((canon x).toPGame * (canon y).toPGame) := by
  suffices ∀ p : Ordinal.{u} × Ordinal.{u}, ∀ (x y : PGame.{u}) [IsNumeric x] [IsNumeric y],
      x.birthday ≤ p.1 → y.birthday ≤ p.2 →
        IsNumeric (x * y) ∧ (x * y).Equiv ((canon x).toPGame * (canon y).toPGame) from
    this (x.birthday, y.birthday) x y le_rfl le_rfl
  intro p
  refine (WellFounded.prod_lex wellFounded_lt wellFounded_lt).induction (C := fun p ↦
      ∀ (x y : PGame.{u}) [IsNumeric x] [IsNumeric y], x.birthday ≤ p.1 → y.birthday ≤ p.2 →
        IsNumeric (x * y) ∧ (x * y).Equiv ((canon x).toPGame * (canon y).toPGame))
    p fun ⟨a, b⟩ ih x y hx hy hxa hyb ↦ ?_
  have ihL (i) := ih ((x.moveLeft i).birthday, y.birthday)
    (Prod.Lex.left y.birthday b ((birthday_moveLeft_lt x i).trans_le hxa))
    (x.moveLeft i) y le_rfl le_rfl
  have ihR (j) := ih ((x.moveRight j).birthday, y.birthday)
    (Prod.Lex.left y.birthday b ((birthday_moveRight_lt x j).trans_le hxa))
    (x.moveRight j) y le_rfl le_rfl
  have ihL' (i') := ih (x.birthday, (y.moveLeft i').birthday) (by
    rcases lt_or_eq_of_le hxa with h | rfl
    exacts [Prod.Lex.left _ b h, Prod.Lex.right _ ((birthday_moveLeft_lt y i').trans_le hyb)])
    x (y.moveLeft i') le_rfl le_rfl
  have ihR' (j') := ih (x.birthday, (y.moveRight j').birthday) (by
    rcases lt_or_eq_of_le hxa with h | rfl
    exacts [Prod.Lex.left _ b h, Prod.Lex.right _ ((birthday_moveRight_lt y j').trans_le hyb)])
    x (y.moveRight j') le_rfl le_rfl
  have ihLL (i i') := ih ((x.moveLeft i).birthday, (y.moveLeft i').birthday)
    (Prod.Lex.left _ b ((birthday_moveLeft_lt x i).trans_le hxa)) _ _ le_rfl le_rfl
  have ihLR (i j') := ih ((x.moveLeft i).birthday, (y.moveRight j').birthday)
    (Prod.Lex.left _ b ((birthday_moveLeft_lt x i).trans_le hxa)) _ _ le_rfl le_rfl
  have ihRL (j i') := ih ((x.moveRight j).birthday, (y.moveLeft i').birthday)
    (Prod.Lex.left _ b ((birthday_moveRight_lt x j).trans_le hxa)) _ _ le_rfl le_rfl
  have ihRR (j j') := ih ((x.moveRight j).birthday, (y.moveRight j').birthday)
    (Prod.Lex.left _ b ((birthday_moveRight_lt x j).trans_le hxa)) _ _ le_rfl le_rfl
  have hLL (i i') :=
    mul_moveLeft_inl i i' ▸ (((ihL i).2.add_congr (ihL' i').2).sub_congr (ihLL i i').2)
  have hRR (j j') :=
    mul_moveLeft_inr j j' ▸ (((ihR j).2.add_congr (ihR' j').2).sub_congr (ihRR j j').2)
  have hLR (i j') :=
    mul_moveRight_inl i j' ▸ (((ihL i).2.add_congr (ihR' j').2).sub_congr (ihLR i j').2)
  have hRL (j i') :=
    mul_moveRight_inr j i' ▸ (((ihR j).2.add_congr (ihL' i').2).sub_congr (ihRL j i').2)
  have cL i := canon_lt_iff.mpr (IsNumeric.moveLeft_lt x i)
  have cR j := canon_lt_iff.mpr (IsNumeric.lt_moveRight x j)
  have cL' i' := canon_lt_iff.mpr (IsNumeric.moveLeft_lt y i')
  have cR' j' := canon_lt_iff.mpr (IsNumeric.lt_moveRight y j')
  have hnum : IsNumeric (x * y) := by
    refine IsNumeric.mk ?_ ?_ ?_
    · rw [forall_leftMoves_mul]
      refine ⟨fun i i' ↦ forall_rightMoves_mul.mpr ⟨fun i₂ j' ↦ ?_, fun j i'₂ ↦ ?_⟩,
        fun j j' ↦ forall_rightMoves_mul.mpr ⟨fun i j'₂ ↦ ?_, fun j₂ i' ↦ ?_⟩⟩
      · exact ((hLL i i').lt_congr (hLR i₂ j')).mpr (opt_tri_first_lt (f := SignSeq.toPGame)
          (signSeq_mulAddMulLt (cL i₂) ((cL' i').trans (cR' j')))
          (signSeq_mulAddMulLt (cL i) ((cL' i').trans (cR' j')))
          (fun h ↦ signSeq_mulAddMulLt h (cL' i')) (fun h ↦ signSeq_mulAddMulLt h (cR' j')))
      · exact ((hLL i i').lt_congr (hRL j i'₂)).mpr (opt_tri_second_lt (g := SignSeq.toPGame)
          (signSeq_mulAddMulLt ((cL i).trans (cR j)) (cL' i'))
          (signSeq_mulAddMulLt ((cL i).trans (cR j)) (cL' i'₂))
          (fun h ↦ signSeq_mulAddMulLt (cL i) h) (fun h ↦ signSeq_mulAddMulLt (cR j) h))
      · let sw := @mulAddMulLt_swap
        exact ((hRR j j').lt_congr (hLR i j'₂)).mpr
          (opt_tri_second_lt (α := (SignSeq.{u})ᵒᵈ) (g := fun s : (SignSeq.{u})ᵒᵈ ↦ s.toPGame)
            (sw (signSeq_mulAddMulLt ((cL i).trans (cR j)) (cR' j')))
            (sw (signSeq_mulAddMulLt ((cL i).trans (cR j)) (cR' j'₂)))
            (fun h ↦ sw (signSeq_mulAddMulLt (cR j) h)) (fun h ↦ sw (signSeq_mulAddMulLt (cL i) h)))
      · let sw := @mulAddMulLt_swap
        exact ((hRR j j').lt_congr (hRL j₂ i')).mpr
          (opt_tri_first_lt (α := (SignSeq.{u})ᵒᵈ) (f := fun s : (SignSeq.{u})ᵒᵈ ↦ s.toPGame)
            (sw (signSeq_mulAddMulLt (cR j₂) ((cL' i').trans (cR' j'))))
            (sw (signSeq_mulAddMulLt (cR j) ((cL' i').trans (cR' j'))))
            (fun h ↦ sw (signSeq_mulAddMulLt h (cR' j')))
            (fun h ↦ sw (signSeq_mulAddMulLt h (cL' i'))))
    · rw [forall_leftMoves_mul]; refine ⟨fun i i' ↦ ?_, fun j j' ↦ ?_⟩
      · rw [mul_moveLeft_inl]; have _ := (ihL i).1; have _ := (ihL' i').1
        have _ := (ihLL i i').1; infer_instance
      · rw [mul_moveLeft_inr]; have _ := (ihR j).1; have _ := (ihR' j').1
        have _ := (ihRR j j').1; infer_instance
    · rw [forall_rightMoves_mul]; refine ⟨fun i j' ↦ ?_, fun j i' ↦ ?_⟩
      · rw [mul_moveRight_inl]; have _ := (ihL i).1; have _ := (ihR' j').1
        have _ := (ihLR i j').1; infer_instance
      · rw [mul_moveRight_inr]; have _ := (ihR j).1; have _ := (ihL' i').1
        have _ := (ihRL j i').1; infer_instance
  have canon_self (s : SignSeq.{u}) : canon s.toPGame = s := SignSeq.strictMono_toSurreal.injective
    (by rw [canon, ← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply,
      SignSeq.toSurreal_def])
  have hcxL (i) : canon ((canon x).toPGame.moveLeft i) < canon x :=
    (canon_lt_iff.mpr (IsNumeric.moveLeft_lt _ i)).trans_eq (canon_self (canon x))
  have hcxR (j) : canon x < canon ((canon x).toPGame.moveRight j) :=
    (canon_self (canon x)).symm.trans_lt (canon_lt_iff.mpr (IsNumeric.lt_moveRight _ j))
  have hcyL (i') : canon ((canon y).toPGame.moveLeft i') < canon y :=
    (canon_lt_iff.mpr (IsNumeric.moveLeft_lt _ i')).trans_eq (canon_self (canon y))
  have hcyR (j') : canon y < canon ((canon y).toPGame.moveRight j') :=
    (canon_self (canon y)).symm.trans_lt (canon_lt_iff.mpr (IsNumeric.lt_moveRight _ j'))
  refine ⟨hnum, ?_⟩; have _ := signSeq_isNumeric_mul (canon x) (canon y)
  refine equiv_iff_le_and_ge.mpr ⟨IsNumeric.le_iff_forall_lt.mpr ⟨?_, ?_⟩,
    IsNumeric.le_iff_forall_lt.mpr ⟨?_, ?_⟩⟩
  · rw [forall_leftMoves_mul]; refine ⟨fun i i' ↦ ?_, fun j j' ↦ ?_⟩
    · exact ((hLL i i').lt_congr (Equiv.refl _)).mpr
        (sub_lt_ll_iff.mp (signSeq_mulAddMulLt (cL i) (cL' i')))
    · exact ((hRR j j').lt_congr (Equiv.refl _)).mpr
        (sub_lt_rr_iff.mp (signSeq_mulAddMulLt (cR j) (cR' j')))
  · rw [forall_rightMoves_mul]
    refine ⟨fun i j' ↦ IsNumeric.lf_iff_lt.mp ?_, fun j i' ↦ IsNumeric.lf_iff_lt.mp ?_⟩
    · obtain ⟨i₀, hi₀⟩ := exists_le_moveLeft_of_canon x i
      obtain ⟨j'₀, hj'₀⟩ := exists_moveRight_le_of_canon y j'
      obtain ⟨_, _, _, hi⟩ := signSeq_moveLeft_eq i; obtain ⟨_, _, _, hj'⟩ :=
        signSeq_moveRight_eq j'
      refine lf_of_moveRight_le (j := toRightMovesMul.symm (Sum.inl (i₀, j'₀))) ?_
      rw [mul_moveRight_inl, mul_moveRight_inl]
      have h1 := mulAddMulLe_swap (signSeq_mulAddMulLe (canon_le_iff.mpr hi₀) (cR' j'₀).le)
      have h2 := signSeq_mulAddMulLe (hcxL i).le (canon_le_iff.mpr hj'₀)
      rw [canon_prefix_toPGame hi] at h1; rw [canon_prefix_toPGame hi,
        canon_prefix_toPGame hj'] at h2
      exact le_trans (by simpa only [mul_moveRight_inl] using (hLR i₀ j'₀).le)
        (step_le_of_mulAddMulLe h1 h2)
    · obtain ⟨j₀, hj₀⟩ := exists_moveRight_le_of_canon x j
      obtain ⟨i'₀, hi'₀⟩ := exists_le_moveLeft_of_canon y i'
      obtain ⟨_, _, _, hj⟩ := signSeq_moveRight_eq j; obtain ⟨_, _, _, hi'⟩ :=
        signSeq_moveLeft_eq i'
      refine lf_of_moveRight_le (j := toRightMovesMul.symm (Sum.inr (j₀, i'₀))) ?_
      rw [mul_moveRight_inr, mul_moveRight_inr]
      have h1 := signSeq_mulAddMulLe (canon_le_iff.mpr hj₀) (cL' i'₀).le
      have h2 := mulAddMulLe_swap (signSeq_mulAddMulLe (hcxR j).le (canon_le_iff.mpr hi'₀))
      rw [canon_prefix_toPGame hj] at h1; rw [canon_prefix_toPGame hj,
        canon_prefix_toPGame hi'] at h2
      exact le_trans (by simpa only [mul_moveRight_inr] using (hRL j₀ i'₀).le)
        (step_le_of_mulAddMulLe h1 h2)
  · rw [forall_leftMoves_mul]
    refine ⟨fun i i' ↦ IsNumeric.lf_iff_lt.mp ?_, fun j j' ↦ IsNumeric.lf_iff_lt.mp ?_⟩
    · obtain ⟨i₀, hi₀⟩ := exists_le_moveLeft_of_canon x i
      obtain ⟨i'₀, hi'₀⟩ := exists_le_moveLeft_of_canon y i'
      obtain ⟨_, _, _, hi⟩ := signSeq_moveLeft_eq i; obtain ⟨_, _, _, hi'⟩ := signSeq_moveLeft_eq i'
      refine lf_of_le_moveLeft (i :=
        toLeftMovesMul.symm (Sum.inl (i₀, i'₀))) ?_; rw [mul_moveLeft_inl]
      have h1 := signSeq_mulAddMulLe (canon_le_iff.mpr hi₀) (hcyL i').le
      have h2 := signSeq_mulAddMulLe (cL i₀).le (canon_le_iff.mpr hi'₀)
      rw [canon_prefix_toPGame hi,
        canon_prefix_toPGame hi'] at h1; rw [canon_prefix_toPGame hi'] at h2
      exact le_trans (step_le_of_mulAddMulLe h1 h2) (hLL i₀ i'₀).symm.le
    · obtain ⟨j₀, hj₀⟩ := exists_moveRight_le_of_canon x j
      obtain ⟨j'₀, hj'₀⟩ := exists_moveRight_le_of_canon y j'
      obtain ⟨_, _, _, hj⟩ := signSeq_moveRight_eq j
      obtain ⟨_, _, _, hj'⟩ := signSeq_moveRight_eq j'
      refine lf_of_le_moveLeft (i :=
        toLeftMovesMul.symm (Sum.inr (j₀, j'₀))) ?_; rw [mul_moveLeft_inr]
      have h1 := mulAddMulLe_swap (signSeq_mulAddMulLe (canon_le_iff.mpr hj₀) (hcyR j').le)
      have h2 := mulAddMulLe_swap (signSeq_mulAddMulLe (cR j₀).le (canon_le_iff.mpr hj'₀))
      rw [canon_prefix_toPGame hj,
        canon_prefix_toPGame hj'] at h1; rw [canon_prefix_toPGame hj'] at h2
      exact le_trans (step_le_of_mulAddMulLe h1 h2) (hRR j₀ j'₀).symm.le
  · rw [forall_rightMoves_mul]; refine ⟨fun i j' ↦ ?_, fun j i' ↦ ?_⟩
    · exact ((Equiv.refl _).lt_congr (hLR i j')).mpr
        (sub_gt_lr_iff.mp (signSeq_mulAddMulLt (cL i) (cR' j')))
    · exact ((Equiv.refl _).lt_congr (hRL j i')).mpr
        (sub_gt_rl_iff.mp (signSeq_mulAddMulLt (cR j) (cL' i')))

/-- Conway multiplication preserves numericity of pre-games. -/
instance IsNumeric.mul (x y : PGame.{u}) [IsNumeric x] [IsNumeric y] : IsNumeric (x * y) :=
  (isNumeric_and_equiv_canon_mul x y).1

/-- Conway multiplication respects Conway equivalence on numeric pre-games. -/
theorem Equiv.mul_congr {x₁ x₂ y₁ y₂ : PGame.{u}} [IsNumeric x₁] [IsNumeric x₂]
    [IsNumeric y₁] [IsNumeric y₂] (hx : x₁.Equiv x₂) (hy : y₁.Equiv y₂) :
    (x₁ * y₁).Equiv (x₂ * y₂) := by
  have h1 : canon x₁ = canon x₂ :=
    congrArg (SignSeq.toSurrealOrderIso.symm) (Surreal.mk_eq_mk.mpr hx)
  have h2 : canon y₁ = canon y₂ :=
    congrArg (SignSeq.toSurrealOrderIso.symm) (Surreal.mk_eq_mk.mpr hy)
  have e1 := (isNumeric_and_equiv_canon_mul x₁ y₁).2
  rw [h1, h2] at e1; exact e1.trans (isNumeric_and_equiv_canon_mul x₂ y₂).2.symm

/-- Fundamental strict bilinear inequality on numeric pre-games: for `x₁ < x₂` and `y₁ < y₂`,
`x₁ * y₂ + x₂ * y₁ < x₁ * y₁ + x₂ * y₂`. -/
theorem mul_add_mul_lt {x₁ x₂ y₁ y₂ : PGame.{u}} [IsNumeric x₁] [IsNumeric x₂]
    [IsNumeric y₁] [IsNumeric y₂] (hx : x₁ < x₂) (hy : y₁ < y₂) :
    x₁ * y₂ + x₂ * y₁ < x₁ * y₁ + x₂ * y₂ :=
  (((isNumeric_and_equiv_canon_mul x₁ y₂).2.add_congr
    (isNumeric_and_equiv_canon_mul x₂ y₁).2).lt_congr
    ((isNumeric_and_equiv_canon_mul x₁ y₁).2.add_congr
      (isNumeric_and_equiv_canon_mul x₂ y₂).2)).mpr
    (signSeq_mulAddMulLt (canon_lt_iff.mpr hx) (canon_lt_iff.mpr hy))

/-- The product of two strictly positive numeric pre-games is strictly positive. -/
theorem IsNumeric.mul_pos {x y : PGame.{u}} [IsNumeric x] [IsNumeric y]
    (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  ((((zero_mul_equiv y).add_congr (mul_zero_equiv x)).trans (add_zero_equiv 0)).lt_congr
    (((zero_mul_equiv 0).add_congr (Equiv.refl _)).trans (zero_add_equiv _))).mp
    (mul_add_mul_lt hx hy)

/-- Strict left-multiplication monotonicity by a positive numeric pre-game. -/
theorem mul_lt_mul_of_pos_left {a b c : PGame.{u}} [IsNumeric a] [IsNumeric b] [IsNumeric c]
    (hbc : b < c) (ha : 0 < a) : a * b < a * c :=
  ((((zero_mul_equiv c).add_congr (Equiv.refl _)).trans (zero_add_equiv _)).lt_congr
    (((zero_mul_equiv b).add_congr (Equiv.refl _)).trans (zero_add_equiv _))).mp
    (mul_add_mul_lt ha hbc)

/-- Strict right-multiplication monotonicity by a positive numeric pre-game. -/
theorem mul_lt_mul_of_pos_right {a b c : PGame.{u}} [IsNumeric a] [IsNumeric b] [IsNumeric c]
    (hab : a < b) (hc : 0 < c) : a * c < b * c :=
  ((mul_comm_equiv a c).lt_congr (mul_comm_equiv b c)).mpr (mul_lt_mul_of_pos_left hab hc)

end PGame

/-! ### 4. Ordered Commutative Ring Structure on `SetTheory.Surreal` -/

namespace Surreal

/-- Multiplication on `SetTheory.Surreal.{u}` descended from Conway multiplication on numeric
pre-games. -/
noncomputable instance instMul : Mul Surreal.{u} :=
  ⟨Quotient.lift₂ (fun a b ↦
      have _ := a.2; have _ := b.2
      @mk (a.1 * b.1) (@PGame.IsNumeric.mul a.1 b.1 a.2 b.2))
    fun a₁ b₁ a₂ b₂ hx hy ↦ Quotient.sound (PGame.numericSetoid_r.mpr
      (@PGame.Equiv.mul_congr _ _ _ _ a₁.2 a₂.2 b₁.2 b₂.2 hx hy))⟩

/-- `Surreal.mk` commutes with multiplication on numeric pre-games. -/
@[simp, grind =]
theorem mk_mul (x y : PGame.{u}) [PGame.IsNumeric x] [PGame.IsNumeric y] :
    mk (x * y) = mk x * mk y := rfl

/-- `SetTheory.Surreal.{u}` forms a commutative ring under descended Conway addition and
multiplication. -/
noncomputable instance instCommRing : CommRing Surreal.{u} where
  __ := Surreal.instAddCommGroupWithOne
  mul := (· * ·)
  mul_assoc a b c := by
    induction a using ind with | h x => induction b using ind with | h y =>
    induction c using ind with | h z => exact mk_eq_mk.mpr (PGame.mul_assoc_equiv x y z)
  one_mul a := by induction a using ind with | h x => exact mk_eq_mk.mpr (PGame.one_mul_equiv x)
  mul_one a := by induction a using ind with | h x => exact mk_eq_mk.mpr (PGame.mul_one_equiv x)
  zero_mul a := by induction a using ind with | h x => exact mk_eq_mk.mpr (PGame.zero_mul_equiv x)
  mul_zero a := by induction a using ind with | h x => exact mk_eq_mk.mpr (PGame.mul_zero_equiv x)
  left_distrib a b c := by
    induction a using ind with | h x => induction b using ind with | h y =>
    induction c using ind with | h z => exact mk_eq_mk.mpr (PGame.left_distrib_equiv x y z)
  right_distrib a b c := by
    induction a using ind with | h x => induction b using ind with | h y =>
    induction c using ind with | h z => exact mk_eq_mk.mpr (PGame.right_distrib_equiv x y z)
  mul_comm a b := by
    induction a using ind with | h x => induction b using ind with | h y =>
    exact mk_eq_mk.mpr (PGame.mul_comm_equiv x y)

/-- `SetTheory.Surreal.{u}` is a strictly ordered commutative ring. -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing Surreal.{u} :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    induction a using ind with | h x => induction b using ind with | h y =>
    rw [← mk_zero, mk_lt_mk] at ha hb; rw [← mk_zero, ← mk_mul, mk_lt_mk]
    exact PGame.IsNumeric.mul_pos ha hb

/-- `SetTheory.Surreal.{u}` is an integral domain (`IsDomain`). -/
noncomputable instance instIsDomain : IsDomain Surreal.{u} :=
  NoZeroDivisors.to_isDomain _

/-! ### 5. Conway's Reciprocal and Field Structure on `SetTheory.Surreal` -/

private inductive InvIdx (LPos R : Type u) : Bool → Type u
  | zero : InvIdx LPos R false | rl : R → InvIdx LPos R false → InvIdx LPos R false
  | lr : LPos → InvIdx LPos R true → InvIdx LPos R false
  | ll : LPos → InvIdx LPos R false → InvIdx LPos R true
  | rr : R → InvIdx LPos R true → InvIdx LPos R true

private def InvIdx.size {LPos R : Type u} : {b : Bool} → InvIdx LPos R b → ℕ
  | _, .zero => 0 | _, .rl _ k => k.size + 1 | _, .lr _ k => k.size + 1
  | _, .ll _ k => k.size + 1 | _, .rr _ k => k.size + 1

private theorem surreal_inv_opt_eq {x₀ sx v w y : Surreal.{u}} (h : x₀ * v = 1) :
    x₀ * y + sx * w - x₀ * w = 1 + x₀ * (y - (1 + (x₀ - sx) * w) * v) := by
  rw [← sub_eq_zero]
  calc x₀ * y + sx * w - x₀ * w - (1 + x₀ * (y - (1 + (x₀ - sx) * w) * v))
      = (x₀ * v - 1) * (1 + (x₀ - sx) * w) := by ring
    _ = 0 := by rw [h, sub_self, zero_mul]

private theorem surreal_inv_step_signs {x x₀ v y : Surreal.{u}} (h : x₀ * v = 1) (hv : 0 < v) :
    (x₀ < x → 1 < x * y → x * ((1 + (x₀ - x) * y) * v) < 1) ∧
    (x < x₀ → x * y < 1 → x * ((1 + (x₀ - x) * y) * v) < 1) ∧
    (x₀ < x → x * y < 1 → 1 < x * ((1 + (x₀ - x) * y) * v)) ∧
    (x < x₀ → 1 < x * y → 1 < x * ((1 + (x₀ - x) * y) * v)) := by
  have hstep : 1 - x * ((1 + (x₀ - x) * y) * v) = (1 - x * y) * (1 - x * v) := by
    calc 1 - x * ((1 + (x₀ - x) * y) * v)
        = 1 - x * v - x * (x₀ * v) * y + x * x * v * y := by ring
      _ = (1 - x * y) * (1 - x * v) := by rw [h, mul_one]; ring
  have hL {a b : Surreal.{u}} (hab : a < b) : a * v < b * v := by
    rw [← sub_pos, ← sub_mul]; exact mul_pos (sub_pos.mpr hab) hv
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩
  · rw [← sub_pos, hstep]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hy) (sub_neg.mpr (h ▸ hL hx))
  · rw [← sub_pos, hstep]; exact mul_pos (sub_pos.mpr hy) (sub_pos.mpr (h ▸ hL hx))
  · rw [← sub_neg, hstep]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hy) (sub_neg.mpr (h ▸ hL hx))
  · rw [← sub_neg, hstep]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hy) (sub_pos.mpr (h ▸ hL hx))

private noncomputable def invStep {LPos R : Type u} (sx : Surreal.{u})
    (xL : LPos → Surreal.{u}) (xR : R → Surreal.{u})
    (invL : LPos → Surreal.{u}) (invR : R → Surreal.{u}) :
    {b : Bool} → InvIdx LPos R b → Surreal.{u}
  | _, .zero => 0
  | _, .rl j yL => (1 + (xR j - sx) * invStep sx xL xR invL invR yL) * invR j
  | _, .lr i yR => (1 + (xL i - sx) * invStep sx xL xR invL invR yR) * invL i
  | _, .ll i yL => (1 + (xL i - sx) * invStep sx xL xR invL invR yL) * invL i
  | _, .rr j yR => (1 + (xR j - sx) * invStep sx xL xR invL invR yR) * invR j

private noncomputable def posInvAux :
    ∀ s : SignSeq.{u}, 0 < s.toSurreal → {y : Surreal.{u} // 0 < y ∧ s.toSurreal * y = 1} :=
  (InvImage.wf SignSeq.len wellFounded_lt).fix fun s ih hs ↦ by
    let x := s.toPGame; let sx := Surreal.mk x
    have hsx : sx = s.toSurreal := (SignSeq.toSurreal_def s).symm
    have hs_mk : 0 < sx := hsx ▸ hs
    have hs' : (0 : PGame.{u}) < x := by rwa [← Surreal.mk_lt_mk, Surreal.mk_zero]
    let LPos := {i : x.LeftMoves // (0 : PGame.{u}) < x.moveLeft i}; let R := x.RightMoves
    have hopt (z : PGame.{u}) [PGame.IsNumeric z] (α : Ordinal.{u}) (hα : α < s.len)
        (hz : z = (s.prefix α).toPGame) (hpos : (0 : PGame.{u}) < z) :
        {v : Surreal.{u} // 0 < v ∧ Surreal.mk z * v = 1} := by
      have hlen : InvImage (· < ·) SignSeq.len (s.prefix α) s := by
        change (s.prefix α).len < s.len; rw [SignSeq.len_prefix_of_le hα.le]; exact hα
      have hmk : (s.prefix α).toSurreal = Surreal.mk z :=
        (SignSeq.toSurreal_def _).trans (Surreal.mk_eq_mk.mpr (hz ▸ PGame.Equiv.refl _))
      have res := ih (s.prefix α) hlen (by rwa [hmk, ← Surreal.mk_zero, Surreal.mk_lt_mk])
      exact ⟨res.1, res.2.1, hmk ▸ res.2.2⟩
    have hL (i : LPos) :=
      let i' := _root_.Equiv.cast (SignSeq.leftMoves_toPGame s) i.1
      hopt _ i'.1.toOrd.1 i'.1.toOrd.2
        (PGame.moveLeft_of_eq_mk (SignSeq.toPGame_def s) (SignSeq.leftMoves_toPGame s) i.1) i.2
    have hR (j : R) :=
      let j' := _root_.Equiv.cast (SignSeq.rightMoves_toPGame s) j
      hopt _ j'.1.toOrd.1 j'.1.toOrd.2
        (PGame.moveRight_of_eq_mk (SignSeq.toPGame_def s) (SignSeq.rightMoves_toPGame s) j)
        (hs'.trans (PGame.IsNumeric.lt_moveRight x j))
    let stepS {b : Bool} (k : InvIdx LPos R b) : Surreal.{u} :=
      invStep sx (fun i : LPos ↦ Surreal.mk (x.moveLeft i.1))
        (fun j : R ↦ Surreal.mk (x.moveRight j)) (fun i ↦ (hL i).1) (fun j ↦ (hR j).1) k
    have hbound : ∀ n : ℕ, ∀ b : Bool, ∀ k : InvIdx LPos R b, k.size = n →
        (b = false → sx * stepS k < 1) ∧ (b = true → 1 < sx * stepS k) := fun n ↦
      Nat.strong_induction_on n fun n ih_n b k hk ↦ by
        cases k with
        | zero => refine ⟨fun _ ↦ ?_, Bool.noConfusion⟩; simp [stepS, invStep]
        | rl j yL => exact ⟨fun _ ↦ (surreal_inv_step_signs (hR j).2.2 (hR j).2.1).2.1
            (Surreal.mk_lt_mk.mpr (PGame.IsNumeric.lt_moveRight x j))
            ((ih_n _ (hk ▸ Nat.lt_succ_self _) false yL rfl).1 rfl), Bool.noConfusion⟩
        | lr i yR => exact ⟨fun _ ↦ (surreal_inv_step_signs (hL i).2.2 (hL i).2.1).1
            (Surreal.mk_lt_mk.mpr (PGame.IsNumeric.moveLeft_lt x i.1))
            ((ih_n _ (hk ▸ Nat.lt_succ_self _) true yR rfl).2 rfl), Bool.noConfusion⟩
        | ll i yL => exact ⟨Bool.noConfusion, fun _ ↦ (surreal_inv_step_signs (hL i).2.2
            (hL i).2.1).2.2.1 (Surreal.mk_lt_mk.mpr (PGame.IsNumeric.moveLeft_lt x i.1))
            ((ih_n _ (hk ▸ Nat.lt_succ_self _) false yL rfl).1 rfl)⟩
        | rr j yR => exact ⟨Bool.noConfusion, fun _ ↦ (surreal_inv_step_signs (hR j).2.2
            (hR j).2.1).2.2.2 (Surreal.mk_lt_mk.mpr (PGame.IsNumeric.lt_moveRight x j))
            ((ih_n _ (hk ▸ Nat.lt_succ_self _) true yR rfl).2 rfl)⟩
    let optP (b : Bool) (k : InvIdx LPos R b) : PGame.{u} := (Quotient.out (stepS k)).1
    have optP_num (b : Bool) (k : InvIdx LPos R b) : PGame.IsNumeric (optP b k) :=
      (Quotient.out (stepS k)).2
    have mk_optP (b : Bool) (k : InvIdx LPos R b) : Surreal.mk (optP b k) = stepS k :=
      Quotient.out_eq (stepS k)
    let yP := PGame.mk (InvIdx LPos R false) (InvIdx LPos R true) (optP false) (optP true)
    have hyP_num : PGame.IsNumeric yP := by
      refine PGame.isNumeric_mk_iff.mpr ⟨fun k₁ k₂ ↦ ?_, optP_num false, optP_num true⟩
      have _ := optP_num false k₁; have _ := optP_num true k₂
      rw [← Surreal.mk_lt_mk, mk_optP, mk_optP]
      exact lt_of_not_ge fun hle ↦
        (((hbound _ false k₁ rfl).1 rfl).trans ((hbound _ true k₂ rfl).2 rfl)).not_ge
          (by rw [← sub_nonneg, ← mul_sub]; exact mul_nonneg hs_mk.le (sub_nonneg.mpr hle))
    let y := Surreal.mk yP
    have hyL_lt (k : InvIdx LPos R false) : stepS k < y := by
      have _ := optP_num false k; rw [← mk_optP false k, Surreal.mk_lt_mk]
      exact PGame.IsNumeric.moveLeft_lt yP k
    have hyR_lt (k : InvIdx LPos R true) : y < stepS k := by
      have _ := optP_num true k; rw [← mk_optP true k, Surreal.mk_lt_mk]
      exact PGame.IsNumeric.lt_moveRight yP k
    have hy_pos : 0 < y :=
      (by simp [stepS, invStep] : (0 : Surreal.{u}) ≤ stepS InvIdx.zero).trans_lt
        (hyL_lt InvIdx.zero)
    refine ⟨y, hy_pos, ?_⟩
    have hnonpos_lf {z yopt : PGame.{u}} [PGame.IsNumeric z] [PGame.IsNumeric yopt]
        {w : Surreal.{u}} (hz : z ≤ 0) (hw : Surreal.mk yopt = w) :
        (w ≤ y → sx * w < 1 → PGame.LF (z * yP + x * yopt - z * yopt) 1) ∧
        (y ≤ w → 1 < sx * w → PGame.LF 1 (z * yP + x * yopt - z * yopt)) := by
      have hmk : Surreal.mk (z * yP + x * yopt - z * yopt) = Surreal.mk z * (y - w) + sx * w := by
        simp only [Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, hw]; ring
      have ha : Surreal.mk z ≤ 0 := by rwa [← Surreal.mk_zero, Surreal.mk_le_mk]
      refine ⟨fun hwy hsw ↦ ?_, fun hyw hsw ↦ ?_⟩ <;>
        rw [PGame.IsNumeric.lf_iff_lt, ← Surreal.mk_lt_mk, Surreal.mk_one, hmk]
      · simpa only [zero_add] using add_lt_add_of_le_of_lt
          (mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hwy)) hsw
      · simpa only [zero_add] using add_lt_add_of_le_of_lt
          (mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr hyw)) hsw
    have hpos_lf {z yopt : PGame.{u}} [PGame.IsNumeric z] [PGame.IsNumeric yopt]
        {v w : Surreal.{u}} (hz : (0 : PGame.{u}) < z) (hv : Surreal.mk z * v = 1)
        (hw : Surreal.mk yopt = w) :
        (y < (1 + (Surreal.mk z - sx) * w) * v → PGame.LF (z * yP + x * yopt - z * yopt) 1) ∧
        ((1 + (Surreal.mk z - sx) * w) * v < y → PGame.LF 1 (z * yP + x * yopt - z * yopt)) := by
      have hz' : 0 < Surreal.mk z := by rwa [← Surreal.mk_zero, Surreal.mk_lt_mk]
      have hmk : Surreal.mk (z * yP + x * yopt - z * yopt) =
          1 + Surreal.mk z * (y - (1 + (Surreal.mk z - sx) * w) * v) := by
        have h1 : Surreal.mk (z * yP + x * yopt - z * yopt) =
            Surreal.mk z * y + sx * w - Surreal.mk z * w := by
          simp only [Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, hw]; rfl
        rw [h1, surreal_inv_opt_eq hv]
      refine ⟨fun hwy ↦ ?_, fun hwy ↦ ?_⟩ <;>
        rw [PGame.IsNumeric.lf_iff_lt, ← Surreal.mk_lt_mk, Surreal.mk_one, hmk]
      · rw [add_lt_iff_neg_left]; exact mul_neg_of_pos_of_neg hz' (sub_neg.mpr hwy)
      · rw [lt_add_iff_pos_right]; exact mul_pos hz' (sub_pos.mpr hwy)
    have hle1 : sx * y ≤ 1 := by
      rw [← Surreal.mk_mul, ← Surreal.mk_one, Surreal.mk_le_mk]
      refine PGame.le_of_forall_lf (PGame.forall_leftMoves_mul.mpr ⟨fun i k ↦ ?_, fun j k ↦ ?_⟩)
        isEmptyElim
      · have _ := optP_num false k; rw [PGame.mul_moveLeft_inl]
        by_cases heq : x.moveLeft i ≤ 0
        · exact (hnonpos_lf heq (mk_optP false k)).1 (hyL_lt k).le ((hbound _ false k rfl).1 rfl)
        · let i' : LPos := ⟨i, PGame.IsNumeric.not_le_iff_lt.mp heq⟩
          exact (hpos_lf i'.2 (hL i').2.2 (mk_optP false k)).1 (hyR_lt (InvIdx.ll i' k))
      · have _ := optP_num true k; rw [PGame.mul_moveLeft_inr]
        exact (hpos_lf (hs'.trans (PGame.IsNumeric.lt_moveRight x j)) (hR j).2.2
          (mk_optP true k)).1 (hyR_lt (InvIdx.rr j k))
    have hge1 : 1 ≤ sx * y := by
      rw [← Surreal.mk_mul, ← Surreal.mk_one, Surreal.mk_le_mk]
      refine PGame.le_of_forall_lf (fun i ↦ ?_)
        (PGame.forall_rightMoves_mul.mpr ⟨fun i k ↦ ?_, fun j k ↦ ?_⟩)
      · obtain rfl : i = default := Unique.eq_default i; rw [PGame.one_moveLeft]
        exact PGame.IsNumeric.lf_iff_lt.mpr
          (PGame.IsNumeric.mul_pos hs' (Surreal.mk_lt_mk.mp hy_pos))
      · have _ := optP_num true k; rw [PGame.mul_moveRight_inl]
        by_cases heq : x.moveLeft i ≤ 0
        · exact (hnonpos_lf heq (mk_optP true k)).2 (hyR_lt k).le ((hbound _ true k rfl).2 rfl)
        · let i' : LPos := ⟨i, PGame.IsNumeric.not_le_iff_lt.mp heq⟩
          exact (hpos_lf i'.2 (hL i').2.2 (mk_optP true k)).2 (hyL_lt (InvIdx.lr i' k))
      · have _ := optP_num false k; rw [PGame.mul_moveRight_inr]
        exact (hpos_lf (hs'.trans (PGame.IsNumeric.lt_moveRight x j)) (hR j).2.2
          (mk_optP false k)).2 (hyL_lt (InvIdx.rl j k))
    exact hsx ▸ le_antisymm hle1 hge1

private theorem symm_toSurreal_eq (a : Surreal.{u}) :
    (SignSeq.toSurrealOrderIso.symm a).toSurreal = a :=
  (SignSeq.toSurrealOrderIso_apply _).symm.trans (SignSeq.toSurrealOrderIso.apply_symm_apply a)

private noncomputable def posInv (a : Surreal.{u}) (ha : 0 < a) : Surreal.{u} :=
  (posInvAux (SignSeq.toSurrealOrderIso.symm a) (by rwa [symm_toSurreal_eq])).1

private theorem mul_posInv {a : Surreal.{u}} (ha : 0 < a) : a * posInv a ha = 1 := by
  have ha' : 0 < (SignSeq.toSurrealOrderIso.symm a).toSurreal := by rwa [symm_toSurreal_eq]
  exact (congrArg (· * posInv a ha) (symm_toSurreal_eq a)).symm.trans (posInvAux _ ha').2.2

/-- Conway's multiplicative reciprocal `a⁻¹` on `SetTheory.Surreal.{u}`, sending `0 ↦ 0` and
`(-a) ↦ -(a⁻¹)`. -/
noncomputable def inv (a : Surreal.{u}) : Surreal.{u} :=
  if ha : 0 < a then posInv a ha
  else if ha' : a < 0 then -posInv (-a) (neg_pos.mpr ha') else 0

/-- Multiplicative inverse instance `a⁻¹` on `SetTheory.Surreal.{u}`. -/
noncomputable instance instInv : Inv Surreal.{u} := ⟨inv⟩

/-- Definitional unfolding of `a⁻¹` on `SetTheory.Surreal.{u}` as `Surreal.inv a`. -/
theorem inv_def (a : Surreal.{u}) : a⁻¹ = inv a := rfl

/-- Multiplicative reciprocal of `0` in `SetTheory.Surreal.{u}` is `0`. -/
theorem inv_zero : (0 : Surreal.{u})⁻¹ = 0 := by simp [inv_def, inv]

theorem mul_inv_cancel {a : Surreal.{u}} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [inv_def, inv]
  split_ifs with h1 h2
  · exact mul_posInv h1
  · have hneg : (0 : Surreal.{u}) < -a := neg_pos.mpr h2
    have hmul : a * (-posInv (-a) hneg) = (-a) * posInv (-a) hneg := by ring
    rw [hmul]; exact mul_posInv hneg
  · exact absurd (lt_or_gt_of_ne ha) (not_or.mpr ⟨h2, h1⟩)

/-- `SetTheory.Surreal.{u}` forms a field under Conway addition, multiplication, and reciprocal. -/
noncomputable instance instField : Field Surreal.{u} where
  __ := Surreal.instCommRing; __ := Surreal.instNontrivial; inv := (·⁻¹)
  mul_inv_cancel _ ha := Surreal.mul_inv_cancel ha; inv_zero := Surreal.inv_zero
  nnqsmul := _; nnqsmul_def _ _ := rfl; qsmul := _; qsmul_def _ _ := rfl

/-! ### 6. Non-Degenerate Arithmetic Witnesses -/

/-- The surreal number `half` satisfies `half * 2 = 1`. -/
theorem half_mul_two : (half : Surreal.{u}) * 2 = 1 := by rw [mul_two]; exact half_add_half

/-- In the surreal field `SetTheory.Surreal.{u}`, `half = 2⁻¹`. -/
theorem half_eq_two_inv : (half : Surreal.{u}) = (2 : Surreal.{u})⁻¹ := by
  have h2 : (2 : Surreal.{u}) ≠ 0 := by
    have hlt : (0 : Surreal.{u}) < 2 := by
      rw [← one_add_one_eq_two]
      exact zero_lt_one.trans (lt_add_of_pos_right (1 : Surreal.{u}) zero_lt_one)
    exact hlt.ne'
  rw [← mul_one (half : Surreal.{u}), ← Surreal.mul_inv_cancel h2, ← mul_assoc, half_mul_two,
    one_mul]

/-- The infinite ordinal `Ordinal.omega0` embeds as a strictly positive surreal number. -/
theorem zero_lt_omega0 : (0 : Surreal.{u}) < (Ordinal.omega0 : Ordinal.{u}).toSurreal := by
  calc
    (0 : Surreal.{u}) < 1 := zero_lt_one
    _ = (1 : Ordinal.{u}).toSurreal := Ordinal.toSurreal_one.symm
    _ < (Ordinal.omega0 : Ordinal.{u}).toSurreal :=
      Ordinal.toSurreal_lt_iff.mpr Ordinal.one_lt_omega0

/-- The surreal number `Ordinal.omega0.toSurreal` is invertible with `ω * ω⁻¹ = 1`. -/
theorem omega0_mul_inv_omega0 :
    (Ordinal.omega0 : Ordinal.{u}).toSurreal * ((Ordinal.omega0 : Ordinal.{u}).toSurreal)⁻¹ = 1 :=
  Surreal.mul_inv_cancel zero_lt_omega0.ne'

end Surreal

end SetTheory

