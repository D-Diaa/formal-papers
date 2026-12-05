/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Alexander.FoxFreeCalculusBurde.FoxAlexanderModule
public import PaperLib.KnotTheory.PDCode.Adequate
public import PaperLib.KnotTheory.Braid.Wada.ElementaryIdeal
public import TauCeti.KnotTheory.Markov.Conway

import PaperLib.KnotTheory.PDCode.Alternating
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.BraidWord.Alexander.Ideal
import TauCeti.KnotTheory.BraidWord.PDCode
import TauCeti.KnotTheory.Markov.Alexander
import TauCeti.KnotTheory.Markov.Components
import TauCeti.KnotTheory.Markov.Skein
import TauCeti.KnotTheory.PDCode.Alexander.Trefoil

/-!
# Fox Free Differential Calculus, Wirtinger Jacobians, and Alexander–Conway Symmetry

This module develops Fox free differential calculus results over the canonical
`KnotTheory.ZeckendorfTaitFox.foxGroupDeriv` and
`KnotTheory.ZeckendorfTaitFox.foxFreeDerivative` operators from
`PaperLib.KnotTheory.Alexander.FoxFreeCalculusBurde.FoxAlexanderModule`, meridional
abelianization on free groups and group rings, Wirtinger relator Fox Jacobians and their
elementary ideals via `PaperLib.Matrix.elementaryIdeal`, palindromic reciprocity, normalization at
$T = 1$, and block connected-sum multiplicativity of the Alexander--Conway polynomial, together
with a unified trefoil and figure-eight span and determinant witness under standard Lean axioms.

## Main declarations

* `foxGroupDeriv_of_inv`, `foxGroupDeriv_conj`: inverse-generator and conjugation rules for
  `KnotTheory.ZeckendorfTaitFox.foxGroupDeriv`.
* `foxFreeDerivative_fundamentalIdentity_simp`, `foxGroupDerivative_fundamentalIdentity_simp`:
  simp-normal Fox fundamental identities on $\mathbb{Z}[\mathrm{FreeGroup}\,\alpha]$ and
  $\mathrm{FreeGroup}\,\alpha$.
* `meridionalAbelianizeGroup`, `meridionalAbelianize`, `evalOne_meridionalAbelianize`: meridional
  abelianization compatible with `MonoidAlgebra.augmentation` at $T = 1$.
* `wirtingerRelator`, `abelianizedFoxJacobian`: Wirtinger Fox derivatives, row-sum/determinant
  vanishing, cofactor invariance, principal `PaperLib.Matrix.elementaryIdeal M 1`, and $3_1$/$4_1$
  Jacobians.
* `evenHalfPoly`, `knotAlexanderLaurent`, `alexanderPolynomial_palindromic_evalOne_one`,
  `seifertAlexander_palindromic_evalOne_pm_one`, `seifertAlexander_connectedSum_fromBlocks`:
  palindromic reciprocity, $T = 1$ normalization, and block Seifert connected-sum multiplicativity.
* `figureEightTrefoil_spanDet_witness`: unified $3_1$/$4_1$ witness across Kauffman spread, writhe,
  Alexander polynomials, spans, Fox determinants, Seifert matrices, braids, PD codes, and Fox
  Jacobians.

## Source correspondence

* Literature references: R. H. Fox, *Free differential calculus I: Derivation in the free group
  ring*, Ann. of Math. (1953); R. H. Crowell and R. H. Fox, *Introduction to Knot Theory* (1963);
  W. B. R. Lickorish, *An Introduction to Knot Theory*, GTM 175, Springer (1997).

## Formalization notes

`FoxAlexanderModule` compiles on `v4.36.0` and is reused directly; upstream
`AlexanderConwayBridge`, `BurauRepresentationClosure`, and `PDCode.Benchmarks` transitively fail
to compile via `PaperLib.KnotTheory.JonesPolynomial.Basic`, so their definitions are built
directly on `TauCeti`.
-/

open LaurentPolynomial
open scoped Matrix Polynomial

namespace KnotTheory.AlternatingKauffmanAlex

public section

/-! ### 1. Fox Free Differential Calculus and Meridional Abelianization -/

/-- Inverse-generator evaluation for `KnotTheory.ZeckendorfTaitFox.foxGroupDeriv`. -/
theorem foxGroupDeriv_of_inv {α : Type*} [DecidableEq α] (i j : α) :
    KnotTheory.ZeckendorfTaitFox.foxGroupDeriv i (FreeGroup.of j)⁻¹ =
      if j = i then -MonoidAlgebra.single (FreeGroup.of j)⁻¹ (1 : ℤ) else 0 := by
  rw [KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_inv,
    KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_of]
  split_ifs <;> simp

/-- Conjugation rule for `KnotTheory.ZeckendorfTaitFox.foxGroupDeriv`. -/
theorem foxGroupDeriv_conj {α : Type*} (i : α) (w r : FreeGroup α) :
    KnotTheory.ZeckendorfTaitFox.foxGroupDeriv i (w * r * w⁻¹) =
      (1 - MonoidAlgebra.single (w * r * w⁻¹) (1 : ℤ)) *
          KnotTheory.ZeckendorfTaitFox.foxGroupDeriv i w +
        MonoidAlgebra.single w (1 : ℤ) * KnotTheory.ZeckendorfTaitFox.foxGroupDeriv i r := by
  rw [KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_mul,
    KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_mul,
    KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_inv]
  have hmul : MonoidAlgebra.single (w * r) (1 : ℤ) *
      (-(MonoidAlgebra.single w⁻¹ (1 : ℤ) *
        KnotTheory.ZeckendorfTaitFox.foxGroupDeriv i w)) =
      -(MonoidAlgebra.single (w * r * w⁻¹) (1 : ℤ) *
        KnotTheory.ZeckendorfTaitFox.foxGroupDeriv i w) := by
    rw [mul_neg, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
  rw [hmul, sub_mul, one_mul]; abel

/-- **Fox's fundamental identity (group-ring form)**:
$\sum_{i \in \alpha} \frac{\partial u}{\partial x_i}(x_i - 1) = u - \varepsilon(u) \cdot 1$. -/
@[simp] theorem foxFreeDerivative_fundamentalIdentity_simp {α : Type*} [Fintype α]
    (u : MonoidAlgebra ℤ (FreeGroup α)) :
    (∑ i : α, KnotTheory.ZeckendorfTaitFox.foxFreeDerivative i u *
        (MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1)) =
      u - MonoidAlgebra.augmentation ℤ (FreeGroup α) u • 1 :=
  (KnotTheory.ZeckendorfTaitFox.fundamentalFormula u).symm

/-- **Fox's fundamental identity (group-word form)**:
$\sum_{i \in \alpha} \frac{\partial w}{\partial x_i}(x_i - 1) = w - 1$. -/
@[simp] theorem foxGroupDerivative_fundamentalIdentity_simp {α : Type*} [Fintype α]
    (w : FreeGroup α) :
    (∑ i : α, KnotTheory.ZeckendorfTaitFox.foxGroupDeriv i w *
        (MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1)) =
      MonoidAlgebra.single w (1 : ℤ) - 1 := by
  have h := foxFreeDerivative_fundamentalIdentity_simp (MonoidAlgebra.single w (1 : ℤ))
  simp only [KnotTheory.ZeckendorfTaitFox.foxFreeDerivative_single, one_smul,
    MonoidAlgebra.augmentation_single] at h
  exact h

/-- Meridional abelianization group homomorphism sending every generator of `FreeGroup α` to the
unit $T \in \mathbb{Z}[T; T^{-1}]^\times$. -/
noncomputable def meridionalAbelianizeGroup (α : Type*) : FreeGroup α →* ℤ[T;T⁻¹]ˣ :=
  FreeGroup.lift fun _ ↦ (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

/-- Definitional equation for `meridionalAbelianizeGroup`. -/
theorem meridionalAbelianizeGroup_def (α : Type*) :
    meridionalAbelianizeGroup α =
      FreeGroup.lift fun _ ↦ (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit := (rfl)

/-- Generator evaluation for `meridionalAbelianizeGroup`. -/
@[simp] theorem coe_meridionalAbelianizeGroup_of {α : Type*} (i : α) :
    (meridionalAbelianizeGroup α (FreeGroup.of i) : ℤ[T;T⁻¹]) = T 1 := by
  simp [meridionalAbelianizeGroup]

/-- Inverse-of-generator coercion for `meridionalAbelianizeGroup`. -/
@[simp] theorem coe_inv_meridionalAbelianizeGroup_of {α : Type*} (i : α) :
    (((meridionalAbelianizeGroup α (FreeGroup.of i))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  have hmul :
      (((meridionalAbelianizeGroup α (FreeGroup.of i))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (T 1 : ℤ[T;T⁻¹]) = 1 := by
    rw [← coe_meridionalAbelianizeGroup_of i, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (((meridionalAbelianizeGroup α (FreeGroup.of i))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])
        = (((meridionalAbelianizeGroup α (FreeGroup.of i))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
            (T 1 * T (-1)) := by rw [← T_add]; simp
    _ = T (-1) := by rw [← mul_assoc, hmul, one_mul]

/-- Image of an inverse generator under `meridionalAbelianizeGroup`. -/
theorem coe_meridionalAbelianizeGroup_of_inv {α : Type*} (i : α) :
    (meridionalAbelianizeGroup α (FreeGroup.of i)⁻¹ : ℤ[T;T⁻¹]) = T (-1) := by
  rw [map_inv, coe_inv_meridionalAbelianizeGroup_of]

/-- Meridional abelianization ring homomorphism
$\phi : \mathbb{Z}[\mathrm{FreeGroup}\,\alpha] \to \mathbb{Z}[T; T^{-1}]$ sending every free
generator $x_i$ to $T$. -/
noncomputable def meridionalAbelianize (α : Type*) :
    MonoidAlgebra ℤ (FreeGroup α) →+* ℤ[T;T⁻¹] :=
  (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] (FreeGroup α)
    ((Units.coeHom ℤ[T;T⁻¹]).comp (meridionalAbelianizeGroup α))).toRingHom

/-- Definitional equation for `meridionalAbelianize`. -/
theorem meridionalAbelianize_def (α : Type*) :
    meridionalAbelianize α =
      (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] (FreeGroup α)
        ((Units.coeHom ℤ[T;T⁻¹]).comp (meridionalAbelianizeGroup α))).toRingHom := (rfl)

/-- Evaluation of `meridionalAbelianize` on `MonoidAlgebra.of`. -/
theorem meridionalAbelianize_of {α : Type*} (w : FreeGroup α) :
    meridionalAbelianize α (MonoidAlgebra.of ℤ (FreeGroup α) w) =
      (meridionalAbelianizeGroup α w : ℤ[T;T⁻¹]) := by simp [meridionalAbelianize]

/-- Evaluation of `meridionalAbelianize` on a free generator. -/
theorem meridionalAbelianize_of_generator {α : Type*} (i : α) :
    meridionalAbelianize α (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of i)) = T 1 := by
  rw [meridionalAbelianize_of, coe_meridionalAbelianizeGroup_of]

/-- Evaluation of `meridionalAbelianize` on an inverse free generator. -/
theorem meridionalAbelianize_of_inv_generator {α : Type*} (i : α) :
    meridionalAbelianize α (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of i)⁻¹) = T (-1) := by
  rw [meridionalAbelianize_of, coe_meridionalAbelianizeGroup_of_inv]

/-- Evaluation of `meridionalAbelianize` on a single monomial `MonoidAlgebra.single w c`. -/
@[simp] theorem meridionalAbelianize_single {α : Type*} (w : FreeGroup α) (c : ℤ) :
    meridionalAbelianize α (MonoidAlgebra.single w c) =
      C c * (meridionalAbelianizeGroup α w : ℤ[T;T⁻¹]) := by
  have h : MonoidAlgebra.single w c = c • MonoidAlgebra.of ℤ (FreeGroup α) w := by
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
  rw [h, map_zsmul, meridionalAbelianize_of, zsmul_eq_mul,
    ← map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) c]; simp

private theorem meridionalAbelianize_single_one {α : Type*} (w : FreeGroup α) :
    meridionalAbelianize α (MonoidAlgebra.single w (1 : ℤ)) =
      (meridionalAbelianizeGroup α w : ℤ[T;T⁻¹]) := by
  rw [meridionalAbelianize_single, map_one, one_mul]

private theorem evalOne_meridionalAbelianizeGroup {α : Type*} (w : FreeGroup α) :
    TauCeti.laurentEval (1 : ℤˣ) (meridionalAbelianizeGroup α w : ℤ[T;T⁻¹]) = 1 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp [TauCeti.laurentEval_T]
  | inv_of i _ => rw [coe_meridionalAbelianizeGroup_of_inv]; simp [TauCeti.laurentEval_T]
  | mul w₁ w₂ ih₁ ih₂ => rw [map_mul, Units.val_mul, map_mul, ih₁, ih₂, one_mul]

private theorem augmentation_zsmul {α : Type*} (c : ℤ) (v : MonoidAlgebra ℤ (FreeGroup α)) :
    MonoidAlgebra.augmentation ℤ (FreeGroup α) (c • v) =
      c * MonoidAlgebra.augmentation ℤ (FreeGroup α) v := by
  rw [← MonoidAlgebra.augmentationLinearMap_apply, map_zsmul,
    MonoidAlgebra.augmentationLinearMap_apply, zsmul_eq_mul]; simp

/-- Evaluating `meridionalAbelianize` at $T = 1$ via `TauCeti.laurentEval (1 : ℤˣ)` recovers
`MonoidAlgebra.augmentation`. -/
@[simp] theorem evalOne_meridionalAbelianize {α : Type*} (u : MonoidAlgebra ℤ (FreeGroup α)) :
    TauCeti.laurentEval (1 : ℤˣ) (meridionalAbelianize α u) =
      MonoidAlgebra.augmentation ℤ (FreeGroup α) u := by
  induction u using MonoidAlgebra.induction_on with
  | of w =>
    rw [meridionalAbelianize_of, evalOne_meridionalAbelianizeGroup]
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.augmentation_single]
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | smul c u ih => rw [map_zsmul, map_zsmul, augmentation_zsmul, zsmul_eq_mul, ih]; simp

/-! ### 2. Wirtinger Relators, Abelianized Fox Jacobians, and Elementary Ideals -/

/-- The Wirtinger relator at a crossing of sign `pos` (`true` for positive, `false` for negative),
over-arc `over`, incoming under-arc `inc`, and outgoing under-arc `out`. -/
def wirtingerRelator {α : Type*} (pos : Bool) (over inc out : α) : FreeGroup α :=
  if pos then
    FreeGroup.of over * FreeGroup.of inc * (FreeGroup.of over)⁻¹ * (FreeGroup.of out)⁻¹
  else
    (FreeGroup.of over)⁻¹ * FreeGroup.of inc * FreeGroup.of over * (FreeGroup.of out)⁻¹

/-- Definitional equation for `wirtingerRelator`. -/
theorem wirtingerRelator_def {α : Type*} (pos : Bool) (over inc out : α) :
    wirtingerRelator pos over inc out =
      if pos then
        FreeGroup.of over * FreeGroup.of inc * (FreeGroup.of over)⁻¹ * (FreeGroup.of out)⁻¹
      else
        (FreeGroup.of over)⁻¹ * FreeGroup.of inc * FreeGroup.of over * (FreeGroup.of out)⁻¹ :=
  (rfl)

/-- Positive-crossing case of `wirtingerRelator`. -/
theorem wirtingerRelator_true {α : Type*} (over inc out : α) :
    wirtingerRelator true over inc out =
      FreeGroup.of over * FreeGroup.of inc * (FreeGroup.of over)⁻¹ * (FreeGroup.of out)⁻¹ := (rfl)

/-- Negative-crossing case of `wirtingerRelator`. -/
theorem wirtingerRelator_false {α : Type*} (over inc out : α) :
    wirtingerRelator false over inc out =
      (FreeGroup.of over)⁻¹ * FreeGroup.of inc * FreeGroup.of over * (FreeGroup.of out)⁻¹ := (rfl)

private theorem T_one_mul_T_neg_one : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp

private theorem T_neg_one_mul_T_one : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp

/-- Every Wirtinger relator maps to $1$ under meridional abelianization. -/
theorem meridionalAbelianize_wirtingerRelator {α : Type*} (pos : Bool) (over inc out : α) :
    meridionalAbelianize α (MonoidAlgebra.of ℤ (FreeGroup α) (wirtingerRelator pos over inc out)) =
      1 := by
  cases pos
  · simp only [wirtingerRelator_false, meridionalAbelianize_of, map_mul, map_inv,
      coe_meridionalAbelianizeGroup_of, coe_inv_meridionalAbelianizeGroup_of]
    rw [T_neg_one_mul_T_one, one_mul, T_one_mul_T_neg_one]
  · simp only [wirtingerRelator_true, meridionalAbelianize_of, map_mul, map_inv,
      coe_meridionalAbelianizeGroup_of, coe_inv_meridionalAbelianizeGroup_of]
    rw [mul_assoc (T 1) (T 1) (T (-1)), T_one_mul_T_neg_one, mul_one, T_one_mul_T_neg_one]

/-- Exact closed-form abelianized Fox derivative of a positive Wirtinger relator:
$\phi(\partial r / \partial x_m) = (1 - T)\delta_{m, k} + T \delta_{m, i} - \delta_{m, j}$. -/
@[simp] theorem meridionalAbelianize_foxGroupDeriv_wirtingerRelator_true {α : Type*}
    [DecidableEq α] (m k i j : α) :
    meridionalAbelianize α
        (KnotTheory.ZeckendorfTaitFox.foxGroupDeriv m (wirtingerRelator true k i j)) =
      (if m = k then 1 - T 1 else 0) + (if m = i then T 1 else 0) -
        (if m = j then 1 else 0) := by
  simp only [wirtingerRelator_true, KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_mul,
    KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_of, foxGroupDeriv_of_inv,
    map_add, map_mul, meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of,
    coe_inv_meridionalAbelianizeGroup_of, map_inv, Units.val_mul]
  simp only [eq_comm (a := k) (b := m), eq_comm (a := i) (b := m), eq_comm (a := j) (b := m),
    apply_ite (meridionalAbelianize α), map_one, map_zero, map_neg,
    meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of_inv]
  split_ifs <;> first
    | linear_combination -(T 1 + T 1 * T (-1) + 1) * T_one_mul_T_neg_one
    | linear_combination -(T 1 * T (-1) + 1) * T_one_mul_T_neg_one
    | linear_combination -T 1 * T_one_mul_T_neg_one | ring

/-- Exact closed-form abelianized Fox derivative of a negative Wirtinger relator:
$\phi(\partial r / \partial x_m) =
  (1 - T^{-1})\delta_{m, k} + T^{-1} \delta_{m, i} - \delta_{m, j}$. -/
@[simp] theorem meridionalAbelianize_foxGroupDeriv_wirtingerRelator_false {α : Type*}
    [DecidableEq α] (m k i j : α) :
    meridionalAbelianize α
        (KnotTheory.ZeckendorfTaitFox.foxGroupDeriv m (wirtingerRelator false k i j)) =
      (if m = k then 1 - T (-1) else 0) + (if m = i then T (-1) else 0) -
        (if m = j then 1 else 0) := by
  simp only [wirtingerRelator_false, KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_mul,
    KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_of, foxGroupDeriv_of_inv,
    map_add, map_mul, meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of,
    coe_inv_meridionalAbelianizeGroup_of, map_inv, Units.val_mul]
  simp only [eq_comm (a := k) (b := m), eq_comm (a := i) (b := m), eq_comm (a := j) (b := m),
    apply_ite (meridionalAbelianize α), map_one, map_zero, map_neg,
    meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of_inv]
  split_ifs <;> first
    | linear_combination (1 - T 1 * T (-1)) * T_neg_one_mul_T_one
    | linear_combination -(T (-1) * T 1 + 1) * T_neg_one_mul_T_one
    | linear_combination -T (-1) * T 1 * T_neg_one_mul_T_one
    | linear_combination T_neg_one_mul_T_one | ring

/-- Abelianized Fox Jacobian matrix
$J_{r, c} = \phi(\partial (\mathrm{rel}\,r) / \partial x_c)$ of a relator family. -/
noncomputable def abelianizedFoxJacobian {m n : ℕ} (rel : Fin m → FreeGroup (Fin n)) :
    Matrix (Fin m) (Fin n) ℤ[T;T⁻¹] :=
  Matrix.of fun r c ↦
    meridionalAbelianize (Fin n) (KnotTheory.ZeckendorfTaitFox.foxGroupDeriv c (rel r))

/-- Definitional equation for `abelianizedFoxJacobian`. -/
theorem abelianizedFoxJacobian_def {m n : ℕ} (rel : Fin m → FreeGroup (Fin n)) :
    abelianizedFoxJacobian rel =
      Matrix.of fun r c ↦
        meridionalAbelianize (Fin n) (KnotTheory.ZeckendorfTaitFox.foxGroupDeriv c (rel r)) :=
  (rfl)

/-- Entrywise evaluation of `abelianizedFoxJacobian`. -/
@[simp] theorem abelianizedFoxJacobian_apply {m n : ℕ} (rel : Fin m → FreeGroup (Fin n))
    (r : Fin m) (c : Fin n) :
    abelianizedFoxJacobian rel r c =
      meridionalAbelianize (Fin n) (KnotTheory.ZeckendorfTaitFox.foxGroupDeriv c (rel r)) :=
  (rfl)

private theorem T_one_sub_one_ne_zero : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h; have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h; simp at hc

/-- **Row-sum vanishing theorem** from Fox's fundamental identity: whenever `rel r` maps to $1$
under `meridionalAbelianize`, the sum of entries in row `r` of `abelianizedFoxJacobian rel` is $0$.
-/
theorem sum_abelianizedFoxJacobian_row_eq_zero {m n : ℕ} (rel : Fin m → FreeGroup (Fin n))
    (r : Fin m)
    (hr : meridionalAbelianize (Fin n) (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (rel r)) = 1) :
    ∑ c : Fin n, abelianizedFoxJacobian rel r c = 0 := by
  have hr' : (meridionalAbelianizeGroup (Fin n) (rel r) : ℤ[T;T⁻¹]) = 1 := by
    rw [← meridionalAbelianize_of]; exact hr
  have hfund := congrArg (meridionalAbelianize (Fin n))
    (foxGroupDerivative_fundamentalIdentity_simp (rel r))
  simp only [map_sum, map_mul, map_sub, map_one, meridionalAbelianize_single_one,
    coe_meridionalAbelianizeGroup_of, hr', sub_self] at hfund
  have hmul : (∑ c : Fin n, abelianizedFoxJacobian rel r c) * (T 1 - 1 : ℤ[T;T⁻¹]) = 0 := by
    rw [Finset.sum_mul]; exact hfund
  exact (mul_eq_zero.mp hmul).resolve_right T_one_sub_one_ne_zero

/-- Row sums vanish identically for every Wirtinger relator family. -/
theorem sum_abelianizedFoxJacobian_wirtinger_row_eq_zero {m n : ℕ}
    (pos : Fin m → Bool) (over inc out : Fin m → Fin n) (r : Fin m) :
    ∑ c : Fin n,
        abelianizedFoxJacobian (fun k ↦ wirtingerRelator (pos k) (over k) (inc k) (out k)) r c =
      0 :=
  sum_abelianizedFoxJacobian_row_eq_zero _ r
    (meridionalAbelianize_wirtingerRelator (pos r) (over r) (inc r) (out r))

/-- Any nonempty square matrix over a commutative ring whose row sums all vanish has determinant
$0$. -/
theorem det_eq_zero_of_row_sum_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) R) (hrow : ∀ r : Fin n, ∑ c : Fin n, M r c = 0) :
    M.det = 0 := by
  let c₀ : Fin n := ⟨0, hn⟩
  have h0 : (M.updateCol c₀ (fun r ↦ ∑ c : Fin n, (1 : R) • M r c)).det = 0 := by
    have hz : (fun r ↦ ∑ c : Fin n, (1 : R) • M r c) = 0 := by ext r; simp [hrow r]
    rw [hz]; exact Matrix.det_eq_zero_of_column_eq_zero c₀ fun r ↦ by simp
  rw [Matrix.det_updateCol_sum] at h0; simpa using h0

/-- Every nonempty square abelianized Fox Jacobian of relators mapping to $1$ has determinant $0$.
-/
theorem det_abelianizedFoxJacobian_eq_zero {n : ℕ} (hn : 0 < n)
    (rel : Fin n → FreeGroup (Fin n))
    (hrel : ∀ r : Fin n,
      meridionalAbelianize (Fin n) (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (rel r)) = 1) :
    (abelianizedFoxJacobian rel).det = 0 :=
  det_eq_zero_of_row_sum_eq_zero hn _ fun r ↦ sum_abelianizedFoxJacobian_row_eq_zero rel r (hrel r)

/-- Consequently, the $0$-th elementary ideal of a nonempty square abelianized Fox Jacobian
vanishes. -/
theorem elementaryIdeal_zero_abelianizedFoxJacobian_eq_bot {n : ℕ} (hn : 0 < n)
    (rel : Fin n → FreeGroup (Fin n))
    (hrel : ∀ r : Fin n,
      meridionalAbelianize (Fin n) (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (rel r)) = 1) :
    PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian rel) 0 = ⊥ := by
  rw [PaperLib.Matrix.elementaryIdeal_zero_eq_span_det,
    det_abelianizedFoxJacobian_eq_zero hn rel hrel]; simp

private theorem succAbove_castSucc_eq_succAbove_succ_of_ne {n : ℕ} {j k : Fin n} (hk : k ≠ j) :
    j.castSucc.succAbove k = j.succ.succAbove k := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have h1 : k.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ h1,
      Fin.succAbove_of_castSucc_lt _ _ (lt_trans h1 Fin.castSucc_lt_succ)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hgt)),
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]

private theorem det_submatrix_succAbove_succ_eq_neg {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ r : Fin (n + 1), ∑ c : Fin (n + 1), M r c = 0)
    (i : Fin (n + 1)) (j : Fin n) :
    (M.submatrix i.succAbove j.succ.succAbove).det =
      -(M.submatrix i.succAbove j.castSucc.succAbove).det := by
  set A : Matrix (Fin n) (Fin n) R := M.submatrix i.succAbove j.castSucc.succAbove
  have hcol : M.submatrix i.succAbove j.succ.succAbove =
      A.updateCol j (fun r ↦ ∑ k : Fin n, (-1 : R) • A r k) := by
    ext r k; by_cases hk : k = j
    · rw [hk]
      simp only [Matrix.submatrix_apply, Matrix.updateCol_self, neg_smul, one_smul,
        Finset.sum_neg_distrib, A]
      have hsum := Fin.sum_univ_succAbove (fun c ↦ M (i.succAbove r) c) j.castSucc
      rw [hrow (i.succAbove r)] at hsum
      rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      exact eq_neg_of_add_eq_zero_left hsum.symm
    · simp only [Matrix.submatrix_apply, Matrix.updateCol_ne hk, A]
      rw [succAbove_castSucc_eq_succAbove_succ_of_ne hk]
  rw [hcol, Matrix.det_updateCol_sum]; simp

private theorem neg_one_pow_mul_det_submatrix_col {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ r : Fin (n + 1), ∑ c : Fin (n + 1), M r c = 0)
    (i j : Fin (n + 1)) :
    (-1 : R) ^ (j : ℕ) * (M.submatrix i.succAbove j.succAbove).det =
      (M.submatrix i.succAbove (0 : Fin (n + 1)).succAbove).det := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_succ, pow_succ, det_submatrix_succAbove_succ_eq_neg M hrow i j]
    calc (-1 : R) ^ (j : ℕ) * (-1) * -(M.submatrix i.succAbove j.castSucc.succAbove).det
          = (-1 : R) ^ (j : ℕ) * (M.submatrix i.succAbove j.castSucc.succAbove).det := by ring
      _ = (M.submatrix i.succAbove (0 : Fin (n + 1)).succAbove).det := ih

/-- **Cofactor sign-invariance**: if an $(n+1) \times (n+1)$ matrix over a commutative ring has
all row sums and all column sums equal to $0$, then every signed $n \times n$ cofactor equals the
$(0, 0)$ minor. -/
theorem cofactor_eq_zero_zero_of_row_col_sum_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ r : Fin (n + 1), ∑ c : Fin (n + 1), M r c = 0)
    (hcol : ∀ c : Fin (n + 1), ∑ r : Fin (n + 1), M r c = 0)
    (i j : Fin (n + 1)) :
    (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (M.submatrix i.succAbove j.succAbove).det =
      (M.submatrix (0 : Fin (n + 1)).succAbove (0 : Fin (n + 1)).succAbove).det := by
  have h1 := neg_one_pow_mul_det_submatrix_col M hrow i j
  have h2 := neg_one_pow_mul_det_submatrix_col Mᵀ hcol (0 : Fin (n + 1)) i
  have ht (a b : Fin (n + 1)) : (Mᵀ.submatrix a.succAbove b.succAbove).det =
      (M.submatrix b.succAbove a.succAbove).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
  rw [ht, ht] at h2; rw [pow_add, mul_assoc, h1, h2]

/-- Any two signed $n \times n$ cofactors of a row- and column-sum-zero matrix coincide. -/
theorem cofactor_eq_of_row_col_sum_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ r : Fin (n + 1), ∑ c : Fin (n + 1), M r c = 0)
    (hcol : ∀ c : Fin (n + 1), ∑ r : Fin (n + 1), M r c = 0)
    (i j i' j' : Fin (n + 1)) :
    (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (M.submatrix i.succAbove j.succAbove).det =
      (-1 : R) ^ ((i' : ℕ) + (j' : ℕ)) * (M.submatrix i'.succAbove j'.succAbove).det := by
  rw [cofactor_eq_zero_zero_of_row_col_sum_zero M hrow hcol i j,
    cofactor_eq_zero_zero_of_row_col_sum_zero M hrow hcol i' j']

private theorem exists_succAbove_comp_perm_of_injective {n : ℕ}
    (f : Fin n → Fin (n + 1)) (hf : Function.Injective f) :
    ∃ (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)), f = i.succAbove ∘ σ := by
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hne : (Finset.univ \ Finset.univ.image f).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub
    have := Finset.card_le_card hsub; rw [Finset.card_fin, hcard] at this; omega
  obtain ⟨i, hi⟩ := hne
  have hi_not : ∀ k : Fin n, f k ≠ i := fun k hk ↦
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  choose g hg using fun k : Fin n ↦ Fin.exists_succAbove_eq (hi_not k)
  have hg_inj : Function.Injective g := fun a b hab ↦ hf (by rw [← hg a, ← hg b, hab])
  exact ⟨i, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
    funext fun k ↦ (hg k).symm⟩

/-- **First elementary ideal reduction**: for any $(n+1) \times (n+1)$ matrix over a commutative
ring with vanishing row sums and vanishing column sums, `PaperLib.Matrix.elementaryIdeal M 1` is
principal and generated by any single $n \times n$ cofactor. -/
theorem elementaryIdeal_one_eq_span_cofactor_of_row_col_sum_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ r : Fin (n + 1), ∑ c : Fin (n + 1), M r c = 0)
    (hcol : ∀ c : Fin (n + 1), ∑ r : Fin (n + 1), M r c = 0)
    (i j : Fin (n + 1)) :
    PaperLib.Matrix.elementaryIdeal M 1 =
      Ideal.span {(M.submatrix i.succAbove j.succAbove).det} := by
  set d₀ : R := (M.submatrix (0 : Fin (n + 1)).succAbove (0 : Fin (n + 1)).succAbove).det
  have hd_span : Ideal.span {(M.submatrix i.succAbove j.succAbove).det} = Ideal.span {d₀} := by
    have hcof : (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (M.submatrix i.succAbove j.succAbove).det = d₀ :=
      cofactor_eq_zero_zero_of_row_col_sum_zero M hrow hcol i j
    rw [← hcof]; exact (Ideal.span_singleton_mul_left_unit ((isUnit_one.neg).pow _) _).symm
  rw [hd_span]
  have h1 : PaperLib.Matrix.elementaryIdeal M 1 =
      Ideal.span (Set.range fun rc : (Fin n → Fin (n + 1)) × (Fin n → Fin (n + 1)) ↦
        (M.submatrix rc.1 rc.2).det) := by
    simpa using PaperLib.Matrix.elementaryIdeal_eq_span_det_submatrix M 1
  rw [h1]; apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨⟨f, g⟩, rfl⟩; dsimp only
    by_cases hf : Function.Injective f
    · by_cases hg : Function.Injective g
      · obtain ⟨i₀, σ, rfl⟩ := exists_succAbove_comp_perm_of_injective f hf
        obtain ⟨j₀, τ, rfl⟩ := exists_succAbove_comp_perm_of_injective g hg
        have hsub : M.submatrix (i₀.succAbove ∘ σ) (j₀.succAbove ∘ τ) =
            ((M.submatrix i₀.succAbove j₀.succAbove).submatrix σ id).submatrix id τ := rfl
        rw [hsub, Matrix.det_permute', Matrix.det_permute]
        have hcof : (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) *
            (M.submatrix i₀.succAbove j₀.succAbove).det = d₀ :=
          cofactor_eq_zero_zero_of_row_col_sum_zero M hrow hcol i₀ j₀
        have hsq : (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) = 1 := by
          rw [← mul_pow]; norm_num
        have hdet : (M.submatrix i₀.succAbove j₀.succAbove).det =
            (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * d₀ := by
          linear_combination (M.submatrix i₀.succAbove j₀.succAbove).det * (-hsq) +
            (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * hcof
        rw [hdet]
        exact Ideal.mem_span_singleton.mpr ⟨(Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) *
          (-1 : R) ^ ((i₀ : ℕ) + (j₀ : ℕ)), by ring⟩
      · rw [Function.Injective] at hg; push Not at hg; obtain ⟨a, b, hab, hne⟩ := hg
        rw [Matrix.det_zero_of_column_eq hne fun r ↦ by simp [hab]]; exact Ideal.zero_mem _
    · rw [Function.Injective] at hf; push Not at hf; obtain ⟨a, b, hab, hne⟩ := hf
      rw [Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hab])]; exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨((0 : Fin (n + 1)).succAbove, (0 : Fin (n + 1)).succAbove), rfl⟩

/-! #### Explicit Wirtinger Presentations of the Trefoil ($3_1$) and Figure-Eight Knot ($4_1$) -/

/-- Two-generator two-relator presentation of the trefoil knot group:
$r_0 = x_0 x_1 x_0 x_1^{-1} x_0^{-1} x_1^{-1}$ and $r_1 = 1$. -/
def trefoilTwoGenRel : Fin 2 → FreeGroup (Fin 2)
  | 0 => FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
  | 1 => 1

/-- Definitional equation for `trefoilTwoGenRel`. -/
theorem trefoilTwoGenRel_def :
    trefoilTwoGenRel = fun r : Fin 2 ↦ match r with
      | 0 => FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
          (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
      | 1 => 1 := by
  funext r; fin_cases r <;> rfl

/-- Explicit abelianized Fox Jacobian of the two-generator trefoil presentation. -/
theorem abelianizedFoxJacobian_trefoilTwoGenRel :
    abelianizedFoxJacobian trefoilTwoGenRel =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then
          if c = 0 then T 1 * (T 1 - 1 + T (-1)) else -(T 1 * (T 1 - 1 + T (-1)))
        else 0 := by
  refine Matrix.ext fun r c ↦ ?_
  have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := T_one_mul_T_neg_one
  rcases hr with rfl | rfl <;> rcases hc with rfl | rfl
  · simp only [abelianizedFoxJacobian_apply, trefoilTwoGenRel,
      KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_mul,
      KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_of, foxGroupDeriv_of_inv,
      map_add, map_mul, meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of,
      coe_inv_meridionalAbelianizeGroup_of, map_inv, Units.val_mul, Matrix.of_apply]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, map_one, map_zero, mul_zero,
      add_zero, map_neg, meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of_inv]
    set x : ℤ[T;T⁻¹] := T 1; set y : ℤ[T;T⁻¹] := T (-1)
    apply sub_eq_zero.mp
    calc _ = -(1 + x + x ^ 2 * y) * (x * y - 1) := by ring
      _ = 0 := by rw [hT, sub_self, mul_zero]
  · simp only [abelianizedFoxJacobian_apply, trefoilTwoGenRel,
      KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_mul,
      KnotTheory.ZeckendorfTaitFox.foxGroupDeriv_of, foxGroupDeriv_of_inv,
      map_add, map_mul, meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of,
      coe_inv_meridionalAbelianizeGroup_of, map_inv, Units.val_mul, Matrix.of_apply]
    simp only [↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      map_one, map_zero, mul_zero, add_zero, zero_add, map_neg,
      meridionalAbelianize_single_one, coe_meridionalAbelianizeGroup_of_inv]
    set x : ℤ[T;T⁻¹] := T 1; set y : ℤ[T;T⁻¹] := T (-1)
    apply sub_eq_zero.mp
    calc _ = -(x ^ 2 * y ^ 2 + x * y + x ^ 2) * (x * y - 1) := by ring
      _ = 0 := by rw [hT, sub_self, mul_zero]
  · simp [abelianizedFoxJacobian_apply, trefoilTwoGenRel]
  · simp [abelianizedFoxJacobian_apply, trefoilTwoGenRel]

/-- First elementary ideal of the two-generator trefoil Fox Jacobian. -/
theorem elementaryIdeal_one_trefoilTwoGenRel :
    PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian trefoilTwoGenRel) 1 =
      Ideal.span {(T 1 - 1 + T (-1) : ℤ[T;T⁻¹])} := by
  have h1 : PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian trefoilTwoGenRel) 1 =
      Ideal.span (Set.range fun rc : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦
        ((abelianizedFoxJacobian trefoilTwoGenRel).submatrix rc.1 rc.2).det) := by
    simpa using PaperLib.Matrix.elementaryIdeal_eq_span_det_submatrix
      (abelianizedFoxJacobian trefoilTwoGenRel) 1
  set Δ : ℤ[T;T⁻¹] := T 1 - 1 + T (-1)
  rw [h1, ← Ideal.span_singleton_mul_left_unit (LaurentPolynomial.isUnit_T 1) Δ]
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨⟨f, g⟩, rfl⟩; dsimp only
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, abelianizedFoxJacobian_trefoilTwoGenRel]
    rcases Fin.eq_zero_or_eq_succ (f 0) with hf0 | ⟨a, ha⟩
    · rcases Fin.eq_zero_or_eq_succ (g 0) with hg0 | ⟨b, hb⟩
      · rw [hf0, hg0]; exact Ideal.subset_span (Set.mem_singleton _)
      · rw [hf0, hb, Subsingleton.elim b 0]; exact neg_mem (Ideal.subset_span (Set.mem_singleton _))
    · rw [ha, Subsingleton.elim a 0]; simp
  · rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.subset_span ⟨(fun _ ↦ 0, fun _ ↦ 0), ?_⟩; dsimp only
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, abelianizedFoxJacobian_trefoilTwoGenRel]; rfl

/-- Three-crossing, three-arc Wirtinger presentation of the trefoil knot $3_1$. -/
def trefoilWirtingerRel : Fin 3 → FreeGroup (Fin 3)
  | 0 => wirtingerRelator true 0 1 2
  | 1 => wirtingerRelator true 1 2 0
  | 2 => wirtingerRelator true 2 0 1

/-- Definitional equation for `trefoilWirtingerRel`. -/
theorem trefoilWirtingerRel_def :
    trefoilWirtingerRel = fun r : Fin 3 ↦ match r with
      | 0 => wirtingerRelator true 0 1 2
      | 1 => wirtingerRelator true 1 2 0
      | 2 => wirtingerRelator true 2 0 1 := by
  funext r; fin_cases r <;> rfl

/-- Explicit $3 \times 3$ abelianized Fox Jacobian of the trefoil Wirtinger presentation. -/
theorem abelianizedFoxJacobian_trefoilWirtingerRel :
    abelianizedFoxJacobian trefoilWirtingerRel =
      Matrix.of fun r c : Fin 3 ↦
        match r, c with
        | 0, 0 | 1, 1 | 2, 2 => 1 - T 1
        | 0, 1 | 1, 2 | 2, 0 => T 1
        | 0, 2 | 1, 0 | 2, 1 => -1 := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [abelianizedFoxJacobian_apply, trefoilWirtingerRel]

/-- All row sums of the trefoil Wirtinger Fox Jacobian vanish. -/
theorem row_sum_abelianizedFoxJacobian_trefoilWirtingerRel (r : Fin 3) :
    ∑ c : Fin 3, abelianizedFoxJacobian trefoilWirtingerRel r c = 0 := by
  rw [abelianizedFoxJacobian_trefoilWirtingerRel]
  fin_cases r <;> simp [Fin.sum_univ_three] <;> ring

/-- All column sums of the trefoil Wirtinger Fox Jacobian vanish. -/
theorem col_sum_abelianizedFoxJacobian_trefoilWirtingerRel (c : Fin 3) :
    ∑ r : Fin 3, abelianizedFoxJacobian trefoilWirtingerRel r c = 0 := by
  rw [abelianizedFoxJacobian_trefoilWirtingerRel]
  fin_cases c <;> simp [Fin.sum_univ_three]; ring

/-- The $(0, 0)$ minor of the trefoil Wirtinger Fox Jacobian equals $T (T - 1 + T^{-1})$. -/
theorem cofactor_zero_zero_trefoilWirtingerRel :
    ((abelianizedFoxJacobian trefoilWirtingerRel).submatrix
        (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
      T 1 * (T 1 - 1 + T (-1)) := by
  rw [abelianizedFoxJacobian_trefoilWirtingerRel, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.of_apply]
  linear_combination -T_one_mul_T_neg_one

/-- The $0$-th and $1$-st elementary ideals of the $3 \times 3$ trefoil Wirtinger Fox Jacobian
are $\bot$ and $\langle T - 1 + T^{-1} \rangle$. -/
theorem elementaryIdeals_trefoilWirtingerRel :
    PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian trefoilWirtingerRel) 0 = ⊥ ∧
      PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian trefoilWirtingerRel) 1 =
        Ideal.span {(T 1 - 1 + T (-1) : ℤ[T;T⁻¹])} := by
  refine ⟨elementaryIdeal_zero_abelianizedFoxJacobian_eq_bot (by omega) _ fun r ↦ ?_, ?_⟩
  · fin_cases r <;> exact meridionalAbelianize_wirtingerRelator true _ _ _
  · rw [elementaryIdeal_one_eq_span_cofactor_of_row_col_sum_zero _
      row_sum_abelianizedFoxJacobian_trefoilWirtingerRel
      col_sum_abelianizedFoxJacobian_trefoilWirtingerRel 0 0,
      cofactor_zero_zero_trefoilWirtingerRel]
    exact Ideal.span_singleton_mul_left_unit (LaurentPolynomial.isUnit_T 1) _

/-- Four-crossing, four-arc Wirtinger presentation of the figure-eight knot $4_1$ (two positive
crossings and two negative crossings). -/
def figureEightWirtingerRel : Fin 4 → FreeGroup (Fin 4)
  | 0 => wirtingerRelator true 2 0 1
  | 1 => wirtingerRelator false 3 1 2
  | 2 => wirtingerRelator true 0 2 3
  | 3 => wirtingerRelator false 1 3 0

/-- Definitional equation for `figureEightWirtingerRel`. -/
theorem figureEightWirtingerRel_def :
    figureEightWirtingerRel = fun r : Fin 4 ↦ match r with
      | 0 => wirtingerRelator true 2 0 1
      | 1 => wirtingerRelator false 3 1 2
      | 2 => wirtingerRelator true 0 2 3
      | 3 => wirtingerRelator false 1 3 0 := by
  funext r; fin_cases r <;> rfl

/-- Explicit $4 \times 4$ abelianized Fox Jacobian of the figure-eight Wirtinger presentation. -/
theorem abelianizedFoxJacobian_figureEightWirtingerRel :
    abelianizedFoxJacobian figureEightWirtingerRel =
      Matrix.of fun r c : Fin 4 ↦
        match r, c with
        | 0, 0 | 2, 2 => T 1
        | 1, 1 | 3, 3 => T (-1)
        | 0, 1 | 1, 2 | 2, 3 | 3, 0 => -1
        | 0, 2 | 2, 0 => 1 - T 1
        | 1, 3 | 3, 1 => 1 - T (-1)
        | _, _ => 0 := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [abelianizedFoxJacobian_apply, figureEightWirtingerRel]

/-- All row sums of the figure-eight Wirtinger Fox Jacobian vanish. -/
theorem row_sum_abelianizedFoxJacobian_figureEightWirtingerRel (r : Fin 4) :
    ∑ c : Fin 4, abelianizedFoxJacobian figureEightWirtingerRel r c = 0 := by
  rw [abelianizedFoxJacobian_figureEightWirtingerRel]
  fin_cases r <;> simp [Fin.sum_univ_four] <;> ring

/-- All column sums of the figure-eight Wirtinger Fox Jacobian vanish. -/
theorem col_sum_abelianizedFoxJacobian_figureEightWirtingerRel (c : Fin 4) :
    ∑ r : Fin 4, abelianizedFoxJacobian figureEightWirtingerRel r c = 0 := by
  rw [abelianizedFoxJacobian_figureEightWirtingerRel]
  fin_cases c <;> simp [Fin.sum_univ_four] <;> ring

/-- The $(0, 0)$ minor of the figure-eight Wirtinger Fox Jacobian equals $-T + 3 - T^{-1}$. -/
theorem cofactor_zero_zero_figureEightWirtingerRel :
    ((abelianizedFoxJacobian figureEightWirtingerRel).submatrix
        (0 : Fin 4).succAbove (0 : Fin 4).succAbove).det =
      -T 1 + 3 - T (-1) := by
  rw [abelianizedFoxJacobian_figureEightWirtingerRel, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [h2]; simp only [Matrix.of_apply]; linear_combination 2 * T_one_mul_T_neg_one

/-- The $0$-th and $1$-st elementary ideals of the $4 \times 4$ figure-eight Wirtinger Fox Jacobian
are $\bot$ and $\langle -T + 3 - T^{-1} \rangle$. -/
theorem elementaryIdeals_figureEightWirtingerRel :
    PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian figureEightWirtingerRel) 0 = ⊥ ∧
      PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian figureEightWirtingerRel) 1 =
        Ideal.span {(-T 1 + 3 - T (-1) : ℤ[T;T⁻¹])} := by
  refine ⟨elementaryIdeal_zero_abelianizedFoxJacobian_eq_bot (by omega) _ fun r ↦ ?_, ?_⟩
  · fin_cases r <;> exact meridionalAbelianize_wirtingerRelator _ _ _ _
  · rw [elementaryIdeal_one_eq_span_cofactor_of_row_col_sum_zero _
      row_sum_abelianizedFoxJacobian_figureEightWirtingerRel
      col_sum_abelianizedFoxJacobian_figureEightWirtingerRel 0 0,
      cofactor_zero_zero_figureEightWirtingerRel]

/-! ### 3. Alexander–Conway Palindromic Reciprocity, `T = 1` Normalization, and Connected Sums -/

/-- Compressed even-degree polynomial $q(X)$ extracting the even coefficients of
$p \in \mathbb{Z}[X]$, satisfying $q(X^2) = p(X)$ whenever all odd coefficients of $p$ vanish. -/
noncomputable def evenHalfPoly (p : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial i (p.coeff (2 * i))

/-- Definitional equation for `evenHalfPoly`. -/
theorem evenHalfPoly_def (p : ℤ[X]) :
    evenHalfPoly p =
      ∑ i ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial i (p.coeff (2 * i)) := (rfl)

/-- Coefficient extraction for `evenHalfPoly`. -/
@[simp] theorem coeff_evenHalfPoly (p : ℤ[X]) (i : ℕ) : (evenHalfPoly p).coeff i =
  p.coeff (2 * i) := by
  rw [evenHalfPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']; split_ifs with hi
  · rfl
  · rw [Finset.mem_range] at hi; symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem coeff_comp_X_sq_two_mul (f : ℤ[X]) (n : ℕ) :
    (f.comp (Polynomial.X ^ 2)).coeff (2 * n) = f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, show 2 * n ≠ 2 * k by omega]

private theorem coeff_comp_X_sq_odd (f : ℤ[X]) (n : ℕ) :
    (f.comp (Polynomial.X ^ 2)).coeff (2 * n + 1) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show 2 * n + 1 ≠ 2 * k by omega]

/-- `evenHalfPoly` is a left inverse to polynomial substitution $f(X) \mapsto f(X^2)$. -/
theorem evenHalfPoly_comp_X_sq_left (f : ℤ[X]) :
    evenHalfPoly (f.comp (Polynomial.X ^ 2)) = f := by
  ext n; rw [coeff_evenHalfPoly, coeff_comp_X_sq_two_mul]

/-- For an even polynomial $p$, `(evenHalfPoly p).comp (X ^ 2) = p`. -/
theorem evenHalfPoly_comp_X_sq {p : ℤ[X]} (h : ∀ k : ℕ, Odd k → p.coeff k = 0) :
    (evenHalfPoly p).comp (Polynomial.X ^ 2) = p := by
  ext n; rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, coeff_comp_X_sq_two_mul, coeff_evenHalfPoly]
  · rw [coeff_comp_X_sq_odd, h (2 * k + 1) ⟨k, rfl⟩]

/-- Multiplicativity of `evenHalfPoly` on even polynomials. -/
theorem evenHalfPoly_mul {p q : ℤ[X]}
    (hp : ∀ k : ℕ, Odd k → p.coeff k = 0) (hq : ∀ k : ℕ, Odd k → q.coeff k = 0) :
    evenHalfPoly (p * q) = evenHalfPoly p * evenHalfPoly q := by
  have hmul : p * q = (evenHalfPoly p * evenHalfPoly q).comp (Polynomial.X ^ 2) := by
    rw [Polynomial.mul_comp, evenHalfPoly_comp_X_sq hp, evenHalfPoly_comp_X_sq hq]
  rw [hmul, evenHalfPoly_comp_X_sq_left]

/-- Integer-variable Alexander Laurent polynomial of a closed Markov braid, obtained by evaluating
`evenHalfPoly β.conwayPolynomial` at $T - 2 + T^{-1} = (T^{1/2} - T^{-1/2})^2$. -/
noncomputable def knotAlexanderLaurent (β : TauCeti.MarkovBraid) : ℤ[T;T⁻¹] :=
  Polynomial.eval₂ LaurentPolynomial.C (T 1 - 2 + T (-1)) (evenHalfPoly β.conwayPolynomial)

/-- Definitional equation for `knotAlexanderLaurent`. -/
theorem knotAlexanderLaurent_def (β : TauCeti.MarkovBraid) : knotAlexanderLaurent β =
    Polynomial.eval₂ LaurentPolynomial.C (T 1 - 2 + T (-1)) (evenHalfPoly β.conwayPolynomial) :=
  (rfl)

/-- `knotAlexanderLaurent` is a Markov invariant. -/
theorem knotAlexanderLaurent_markovEquiv {β γ : TauCeti.MarkovBraid} (h : TauCeti.MarkovEquiv β γ) :
    knotAlexanderLaurent β = knotAlexanderLaurent γ := by
  rw [knotAlexanderLaurent_def, knotAlexanderLaurent_def, h.conwayPolynomial_eq]

/-- `knotAlexanderLaurent` is palindromic: $\Delta_\beta(T^{-1}) = \Delta_\beta(T)$. -/
theorem invert_knotAlexanderLaurent (β : TauCeti.MarkovBraid) :
    LaurentPolynomial.invert (knotAlexanderLaurent β) = knotAlexanderLaurent β := by
  rw [knotAlexanderLaurent_def]
  have hhom : (LaurentPolynomial.invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingHom.comp
      LaurentPolynomial.C = LaurentPolynomial.C := by ext r; simp
  have hval : LaurentPolynomial.invert (T 1 - 2 + T (-1) : ℤ[T;T⁻¹]) = T 1 - 2 + T (-1) := by
    simp only [map_add, map_sub, invert_T, map_ofNat]; ring
  change (LaurentPolynomial.invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingHom
    (Polynomial.eval₂ LaurentPolynomial.C (T 1 - 2 + T (-1)) (evenHalfPoly β.conwayPolynomial)) = _
  rw [Polynomial.hom_eval₂, hhom]
  exact congrArg (fun x ↦ Polynomial.eval₂ LaurentPolynomial.C x _) hval

private theorem natCard_components_eq_orbitCount (β : TauCeti.MarkovBraid) :
    Nat.card β.Components =
      TauCeti.orbitCount (TauCeti.BraidGroup.permHom (β.predStrands + 1) β.braid) :=
  (TauCeti.orbitCount_def _).symm

private theorem natCard_components_markovEquiv {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ) : Nat.card β.Components = Nat.card γ.Components := by
  refine h.induction (motive := fun x y ↦ Nat.card x.Components = Nat.card y.Components)
    (fun hm ↦ ?_) (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
  cases hm with
  | conj _ _ => exact (Nat.card_congr (TauCeti.MarkovBraid.conjComponentsEquiv _ _)).symm
  | stabilize _ => exact (Nat.card_congr (TauCeti.MarkovBraid.stabilizeComponentsEquiv _)).symm
  | stabilizeInv _ =>
    exact (Nat.card_congr (TauCeti.MarkovBraid.stabilizeInvComponentsEquiv _)).symm

private theorem natCard_components_mul_sigma_eq_mul_sigma_inv {n : ℕ}
    (c : TauCeti.BraidGroup (n + 1)) (i : Fin n) :
    Nat.card (TauCeti.MarkovBraid.mk n (TauCeti.BraidGroup.sigma (n := n + 1) i * c)).Components =
      Nat.card (TauCeti.MarkovBraid.mk n
        ((TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹ * c)).Components := by
  rw [natCard_components_eq_orbitCount, natCard_components_eq_orbitCount]
  have hinv : TauCeti.BraidGroup.permHom (n + 1) (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹ =
      TauCeti.BraidGroup.permHom (n + 1) (TauCeti.BraidGroup.sigma (n := n + 1) i) := by
    rw [map_inv, TauCeti.BraidGroup.permHom_sigma, TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.swap_inv]
  simp only [map_mul, hinv]

private theorem one_lt_natCard_components_strandIncl {n : ℕ} (b : TauCeti.BraidGroup (n + 1)) :
    1 < Nat.card (TauCeti.MarkovBraid.mk (n + 1) (TauCeti.BraidGroup.strandIncl b)).Components := by
  rw [natCard_components_eq_orbitCount]
  have hextend := TauCeti.orbitCount_add_one_eq_of_semiconj
    (f := (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) (p := Fin.last (n + 1))
    (σ := TauCeti.BraidGroup.permHom (n + 1) b)
    (τ := TauCeti.BraidGroup.permHom (n + 2) (TauCeti.BraidGroup.strandIncl b))
    (Fin.castSucc_injective _) (fun i ↦ (Fin.castSucc_lt_last i).ne)
    (fun _ hy ↦ Fin.eq_castSucc_of_ne_last hy)
    fun i ↦ (TauCeti.BraidGroup.permHom_strandIncl_castSucc b i).symm
  have hpos := Equiv.Perm.orbitCount_pos (TauCeti.BraidGroup.permHom (n + 1) b)
  change 1 < TauCeti.orbitCount (TauCeti.BraidGroup.permHom (n + 2)
    (TauCeti.BraidGroup.strandIncl b))
  omega

/-- Evaluating the Conway polynomial of any closed Markov braid at $z = 0$ returns $1$ for knots
(`Nat.card β.Components = 1`) and $0$ for multi-component links. -/
theorem conwayPolynomial_eval_zero (β : TauCeti.MarkovBraid) :
    β.conwayPolynomial.eval 0 = if Nat.card β.Components = 1 then 1 else 0 := by
  let F : TauCeti.MarkovBraid → ℤ := fun γ ↦ γ.conwayPolynomial.eval 0
  let G : TauCeti.MarkovBraid → ℤ := fun γ ↦ if Nat.card γ.Components = 1 then 1 else 0
  have hFG : F = G := by
    refine TauCeti.MarkovBraid.eq_of_skein (R := ℤ) (M := ℤ) (1 : ℤˣ) 0 0
      (fun _ _ h ↦ by simp [F, h.conwayPolynomial_eq])
      (fun _ _ h ↦ by simp [G, natCard_components_markovEquiv h]) ?_ ?_ ?_ ?_ ?_
    · intro n c i
      have hev := congrArg (Polynomial.eval 0)
        (TauCeti.MarkovBraid.conwayPolynomial_skein (1 : TauCeti.BraidGroup (n + 1)) c i)
      simp only [one_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
        at hev
      simpa [F] using hev
    · intro n c i; simp [G, natCard_components_mul_sigma_eq_mul_sigma_inv c i]
    · intro n b; simp [F, TauCeti.MarkovBraid.conwayPolynomial_strandIncl]
    · intro n b
      have hgt := one_lt_natCard_components_strandIncl b
      simp [G, show Nat.card (TauCeti.MarkovBraid.mk (n + 1)
        (TauCeti.BraidGroup.strandIncl b)).Components ≠ 1 by omega]
    · have h1 : Nat.card (TauCeti.MarkovBraid.mk 0 1).Components = 1 := by
        rw [natCard_components_eq_orbitCount, map_one, TauCeti.orbitCount_one, Nat.card_fin]
      simp [F, G, TauCeti.MarkovBraid.conwayPolynomial_one, h1]
  exact congrFun hFG β

/-- Evaluation of `knotAlexanderLaurent β` at $T = 1$ via `TauCeti.laurentEval (1 : ℤˣ)` returns
$1$ for knots and $0$ for multi-component links. -/
theorem evalOne_knotAlexanderLaurent (β : TauCeti.MarkovBraid) :
    TauCeti.laurentEval (1 : ℤˣ) (knotAlexanderLaurent β) =
      if Nat.card β.Components = 1 then 1 else 0 := by
  rw [knotAlexanderLaurent_def]
  have hhom : (TauCeti.laurentEval (R := ℤ) (1 : ℤˣ)).toRingHom.comp
      (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) = RingHom.id ℤ := by ext r; simp
  have hval : (TauCeti.laurentEval (R := ℤ) (1 : ℤˣ)).toRingHom (T 1 - 2 + T (-1) : ℤ[T;T⁻¹]) =
      0 := by simp [TauCeti.laurentEval_T, map_ofNat]
  change (TauCeti.laurentEval (R := ℤ) (1 : ℤˣ)).toRingHom
    (Polynomial.eval₂ LaurentPolynomial.C (T 1 - 2 + T (-1)) (evenHalfPoly β.conwayPolynomial)) = _
  rw [Polynomial.hom_eval₂, hhom, hval, Polynomial.eval₂_id, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_evenHalfPoly, mul_zero, Polynomial.coeff_zero_eq_eval_zero, conwayPolynomial_eval_zero]

/-- **Palindromic reciprocity and normalization at $T = 1$** for the Alexander polynomial of any
knot represented as a closed Markov braid:
$\Delta_K(T^{-1}) = \Delta_K(T)$ and $\Delta_K(1) = 1$. -/
theorem alexanderPolynomial_palindromic_evalOne_one (β : TauCeti.MarkovBraid)
    (hβ : Nat.card β.Components = 1) :
    LaurentPolynomial.invert (knotAlexanderLaurent β) = knotAlexanderLaurent β ∧
      TauCeti.laurentEval (1 : ℤˣ) (knotAlexanderLaurent β) = 1 :=
  ⟨invert_knotAlexanderLaurent β, by rw [evalOne_knotAlexanderLaurent]; simp [hβ]⟩

private theorem laurentEval_one_eq_eval₂ (p : ℤ[T;T⁻¹]) :
    TauCeti.laurentEval (1 : ℤˣ) p = LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) p := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T r n => simp [TauCeti.laurentEval_T]
  | add p q hp hq => simp [hp, hq]

/-- Seifert-matrix version of palindromic reciprocity and normalization at $T = 1$: for any
$2g \times 2g$ integral Seifert matrix $V$ with $\det(V - V^\top) = \pm 1$,
$\Delta_V(T^{-1}) = \Delta_V(T)$ and $\Delta_V(1) \in \{1, -1\}$. -/
theorem seifertAlexander_palindromic_evalOne_pm_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ} (V : Matrix ι ι ℤ) (hcard : Fintype.card ι = 2 * g)
    (hdet : (V - Vᵀ).det = 1 ∨ (V - Vᵀ).det = -1) :
    LaurentPolynomial.invert (TauCeti.KnotTheory.alexander V) = TauCeti.KnotTheory.alexander V ∧
      (TauCeti.laurentEval (1 : ℤˣ) (TauCeti.KnotTheory.alexander V) = 1 ∨
        TauCeti.laurentEval (1 : ℤˣ) (TauCeti.KnotTheory.alexander V) = -1) := by
  refine ⟨TauCeti.KnotTheory.invert_alexander V hcard, ?_⟩
  rw [laurentEval_one_eq_eval₂, TauCeti.KnotTheory.eval₂_one_alexander]; exact hdet

/-- Block-diagonal connected-sum multiplicativity, palindromic reciprocity, and determinant
multiplicativity of the Seifert-matrix Alexander polynomial. -/
theorem seifertAlexander_connectedSum_fromBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {g₁ g₂ : ℕ} (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ)
    (hV : Fintype.card ι = 2 * g₁) (hW : Fintype.card κ = 2 * g₂) :
    TauCeti.KnotTheory.alexander (Matrix.fromBlocks V 0 0 W) =
        TauCeti.KnotTheory.alexander V * TauCeti.KnotTheory.alexander W ∧
      LaurentPolynomial.invert (TauCeti.KnotTheory.alexander (Matrix.fromBlocks V 0 0 W)) =
        TauCeti.KnotTheory.alexander (Matrix.fromBlocks V 0 0 W) ∧
      (TauCeti.laurentEval (-1 : ℤˣ)
          (TauCeti.KnotTheory.alexander (Matrix.fromBlocks V 0 0 W))).natAbs =
        (TauCeti.laurentEval (-1 : ℤˣ) (TauCeti.KnotTheory.alexander V)).natAbs *
          (TauCeti.laurentEval (-1 : ℤˣ) (TauCeti.KnotTheory.alexander W)).natAbs := by
  have hmul := TauCeti.KnotTheory.alexander_fromBlocks_zero V W hV
  exact ⟨hmul, by rw [hmul, map_mul, TauCeti.KnotTheory.invert_alexander V hV,
    TauCeti.KnotTheory.invert_alexander W hW], by rw [hmul, map_mul, Int.natAbs_mul]⟩

/-! ### 4. Trefoil and Figure-Eight Computations and Combined Witness -/

/-- Canonical 2-strand closed braid for the right-handed trefoil $3_1$. -/
def trefoilBraid : TauCeti.MarkovBraid := ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 ^ 3⟩

/-- Definitional equation for `trefoilBraid`. -/
theorem trefoilBraid_def :
    trefoilBraid = ⟨1, TauCeti.BraidGroup.sigma (n := 2) 0 ^ 3⟩ := (rfl)

/-- Canonical 3-strand closed braid for the figure-eight knot $4_1$. -/
def figureEightBraid : TauCeti.MarkovBraid :=
  ⟨2, TauCeti.BraidGroup.sigma (n := 3) 0 * (TauCeti.BraidGroup.sigma (n := 3) 1)⁻¹ *
    TauCeti.BraidGroup.sigma (n := 3) 0 * (TauCeti.BraidGroup.sigma (n := 3) 1)⁻¹⟩

/-- Definitional equation for `figureEightBraid`. -/
theorem figureEightBraid_def :
    figureEightBraid =
      ⟨2, TauCeti.BraidGroup.sigma (n := 3) 0 * (TauCeti.BraidGroup.sigma (n := 3) 1)⁻¹ *
        TauCeti.BraidGroup.sigma (n := 3) 0 * (TauCeti.BraidGroup.sigma (n := 3) 1)⁻¹⟩ :=
  (rfl)

private abbrev figureEightWord : TauCeti.BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- Canonical 4-crossing oriented PD-code of the figure-eight knot $4_1$ via braid closure. -/
def figureEightBraidPDCode : TauCeti.OrientedPDCode 4 := figureEightWord.closure

/-- Definitional equation for `figureEightBraidPDCode`. -/
theorem figureEightBraidPDCode_def :
    figureEightBraidPDCode =
      TauCeti.BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)] := (rfl)

/-- Conway polynomial of `trefoilBraid`: $\nabla_{3_1}(z) = 1 + z^2$. -/
theorem conwayPolynomial_trefoilBraid :
    trefoilBraid.conwayPolynomial = 1 + Polynomial.X ^ 2 :=
  TauCeti.MarkovBraid.conwayPolynomial_sigma_pow_three

/-- Conway polynomial of `figureEightBraid`: $\nabla_{4_1}(z) = 1 - z^2$. -/
theorem conwayPolynomial_figureEightBraid :
    figureEightBraid.conwayPolynomial = 1 - Polynomial.X ^ 2 := by
  let s₀ := TauCeti.BraidGroup.sigma (n := 3) 0; let s₁ := TauCeti.BraidGroup.sigma (n := 3) 1
  let τ₀ := TauCeti.BraidGroup.sigma (n := 2) 0
  have h1s : TauCeti.MarkovBraid.conwayPolynomial ⟨1, τ₀⟩ = 1 := by
    have hm : TauCeti.MarkovEquiv ⟨1, τ₀⟩ ⟨0, (1 : TauCeti.BraidGroup 1)⟩ :=
      TauCeti.markovEquiv_sigma_last_one_one
    rw [hm.conwayPolynomial_eq, TauCeti.MarkovBraid.conwayPolynomial_one]; simp
  have hhopf : TauCeti.MarkovBraid.conwayPolynomial ⟨1, τ₀ * τ₀⟩ = Polynomial.X := by
    have hs := TauCeti.MarkovBraid.conwayPolynomial_skein (1 : TauCeti.BraidGroup 2) τ₀ (0 : Fin 1)
    rw [one_mul, one_mul, inv_mul_cancel, TauCeti.MarkovBraid.conwayPolynomial_one,
      h1s, mul_one] at hs
    simpa using hs
  have hunk : TauCeti.MarkovBraid.conwayPolynomial ⟨2, s₀ * s₁ * s₀ * s₁⁻¹⟩ = 1 := by
    have hmul : s₀ * s₁ * s₀ * s₁⁻¹ = s₁ * s₀ := by
      rw [TauCeti.BraidGroup.sigma_braid (n := 3) (i := 0) (j := 1) (Or.inl rfl),
        mul_assoc, mul_inv_cancel, mul_one]
    have hconj : TauCeti.IsMarkovMove ⟨2, s₀ * s₁⟩ ⟨2, s₁ * s₀⟩ := by
      rw [show s₀ * s₁ = s₁⁻¹ * (s₁ * s₀) * (s₁⁻¹)⁻¹ by group]
      exact TauCeti.IsMarkovMove.conj (s₁ * s₀) s₁⁻¹
    have hstab : TauCeti.IsMarkovMove ⟨2, s₀ * s₁⟩ ⟨1, τ₀⟩ := by
      rw [show s₀ = TauCeti.BraidGroup.strandIncl τ₀ by simp [s₀, τ₀,
        TauCeti.BraidGroup.strandIncl_sigma]]
      exact TauCeti.IsMarkovMove.stabilize τ₀
    rw [hmul, ← hconj.conwayPolynomial_eq, hstab.conwayPolynomial_eq, h1s]
  have hs00 : TauCeti.MarkovBraid.conwayPolynomial ⟨2, s₀ * s₀ * s₁⁻¹⟩ = Polynomial.X := by
    have hstab : TauCeti.IsMarkovMove ⟨2, s₀ * s₀ * s₁⁻¹⟩ ⟨1, τ₀ * τ₀⟩ := by
      rw [show s₀ * s₀ = TauCeti.BraidGroup.strandIncl (τ₀ * τ₀) by
        simp [s₀, τ₀, map_mul, TauCeti.BraidGroup.strandIncl_sigma]]
      exact TauCeti.IsMarkovMove.stabilizeInv _
    rw [hstab.conwayPolynomial_eq, hhopf]
  have hskein := TauCeti.MarkovBraid.conwayPolynomial_skein s₀ (s₀ * s₁⁻¹) (1 : Fin 2)
  change TauCeti.MarkovBraid.conwayPolynomial ⟨2, s₀ * s₁⁻¹ * s₀ * s₁⁻¹⟩ = 1 - Polynomial.X ^ 2
  rw [show s₀ * s₁ * (s₀ * s₁⁻¹) = s₀ * s₁ * s₀ * s₁⁻¹ by group,
    show s₀ * s₁⁻¹ * (s₀ * s₁⁻¹) = s₀ * s₁⁻¹ * s₀ * s₁⁻¹ by group,
    show s₀ * (s₀ * s₁⁻¹) = s₀ * s₀ * s₁⁻¹ by group, hunk, hs00] at hskein
  have hsub : (1 : ℤ[X]) - TauCeti.MarkovBraid.conwayPolynomial ⟨2, s₀ * s₁⁻¹ * s₀ * s₁⁻¹⟩ =
      Polynomial.X ^ 2 := by simpa [pow_two] using hskein
  linear_combination -hsub

/-- Integer-variable Alexander polynomial of `trefoilBraid`: $T - 1 + T^{-1}$. -/
theorem knotAlexanderLaurent_trefoilBraid :
    knotAlexanderLaurent trefoilBraid = T 1 - 1 + T (-1) := by
  rw [knotAlexanderLaurent_def, conwayPolynomial_trefoilBraid,
    show (1 + Polynomial.X ^ 2 : ℤ[X]) = (1 + Polynomial.X : ℤ[X]).comp (Polynomial.X ^ 2) by simp,
    evenHalfPoly_comp_X_sq_left]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]; ring

/-- Integer-variable Alexander polynomial of `figureEightBraid`: $-T + 3 - T^{-1}$. -/
theorem knotAlexanderLaurent_figureEightBraid :
    knotAlexanderLaurent figureEightBraid = -T 1 + 3 - T (-1) := by
  rw [knotAlexanderLaurent_def, conwayPolynomial_figureEightBraid,
    show (1 - Polynomial.X ^ 2 : ℤ[X]) = (1 - Polynomial.X : ℤ[X]).comp (Polynomial.X ^ 2) by simp,
    evenHalfPoly_comp_X_sq_left]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]; ring

private theorem coeff_T_apply (a k : ℤ) :
    (T a : ℤ[T;T⁻¹]).coeff k = if a = k then 1 else 0 := Finsupp.single_apply

private theorem coeff_one_apply (k : ℤ) :
    (1 : ℤ[T;T⁻¹]).coeff k = if (0 : ℤ) = k then 1 else 0 := by
  rw [← T_zero]; exact coeff_T_apply 0 k

private theorem expSpan_eq_two_of_pm_one {p : ℤ[T;T⁻¹]} (hp1 : p.coeff 1 ≠ 0)
    (hpm1 : p.coeff (-1) ≠ 0) (h0 : ∀ m : ℤ, m ≠ 1 → m ≠ 0 → m ≠ -1 → p.coeff m = 0) :
    PaperLib.LaurentPolynomial.expSpan p = 2 := by
  have hne : p ≠ 0 := fun h ↦ hp1 (by simp [h])
  rw [PaperLib.LaurentPolynomial.expSpan_def,
    (PaperLib.LaurentPolynomial.maxExp_eq_iff hne 1).mpr ⟨hp1,
      fun m hm ↦ h0 m (by omega) (by omega) (by omega)⟩,
    (PaperLib.LaurentPolynomial.minExp_eq_iff hne (-1)).mpr ⟨hpm1,
      fun m hm ↦ h0 m (by omega) (by omega) (by omega)⟩]
  decide

/-- Exponent span of the trefoil Alexander polynomial $T - 1 + T^{-1}$ is $2$. -/
theorem expSpan_trefoilAlex :
    PaperLib.LaurentPolynomial.expSpan (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = 2 := by
  have hc (k : ℤ) : (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]).coeff k =
      (if (1 : ℤ) = k then 1 else 0) - (if (0 : ℤ) = k then 1 else 0) +
        (if (-1 : ℤ) = k then 1 else 0) := by
    change (T 1 : ℤ[T;T⁻¹]).coeff k - (1 : ℤ[T;T⁻¹]).coeff k + (T (-1) : ℤ[T;T⁻¹]).coeff k = _
    rw [coeff_T_apply, coeff_one_apply, coeff_T_apply]
  refine expSpan_eq_two_of_pm_one (by rw [hc]; decide) (by rw [hc]; decide)
    fun m h1 h0 hm1 ↦ by rw [hc]; simp [h1.symm, h0.symm, hm1.symm]

/-- Exponent span of the figure-eight Alexander polynomial $-T + 3 - T^{-1}$ is $2$. -/
theorem expSpan_figureEightAlex :
    PaperLib.LaurentPolynomial.expSpan (-T 1 + 3 - T (-1) : ℤ[T;T⁻¹]) = 2 := by
  have h3 (k : ℤ) : (3 : ℤ[T;T⁻¹]).coeff k = if (0 : ℤ) = k then 3 else 0 := by
    have : (3 : ℤ[T;T⁻¹]) = 1 + 1 + 1 := by ring
    rw [this, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    change (1 : ℤ[T;T⁻¹]).coeff k + (1 : ℤ[T;T⁻¹]).coeff k + (1 : ℤ[T;T⁻¹]).coeff k = _
    rw [coeff_one_apply]; split_ifs <;> ring
  have hc (k : ℤ) : (-T 1 + 3 - T (-1) : ℤ[T;T⁻¹]).coeff k =
      -(if (1 : ℤ) = k then 1 else 0) + (if (0 : ℤ) = k then 3 else 0) -
        (if (-1 : ℤ) = k then 1 else 0) := by
    change -(T 1 : ℤ[T;T⁻¹]).coeff k + (3 : ℤ[T;T⁻¹]).coeff k - (T (-1) : ℤ[T;T⁻¹]).coeff k = _
    rw [coeff_T_apply, h3, coeff_T_apply]
  refine expSpan_eq_two_of_pm_one (by rw [hc]; decide) (by rw [hc]; decide)
    fun m h1 h0 hm1 ↦ by rw [hc]; simp [h1.symm, h0.symm, hm1.symm]

private theorem toBraid_figureEightWord : figureEightWord.toBraid = figureEightBraid.braid := by
  simp only [figureEightBraid, TauCeti.BraidWord.toBraid_cons, TauCeti.BraidWord.toBraid_nil,
    Units.val_one, zpow_one, Units.val_neg, zpow_neg_one, mul_one, mul_assoc]

private theorem exponentSum_figureEightBraid :
    Multiplicative.toAdd
      (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) figureEightBraid.braid) = 0 := by
  change Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1))
    (TauCeti.BraidGroup.sigma (n := 3) 0 * (TauCeti.BraidGroup.sigma (n := 3) 1)⁻¹ *
      TauCeti.BraidGroup.sigma (n := 3) 0 * (TauCeti.BraidGroup.sigma (n := 3) 1)⁻¹)) = 0
  simp only [map_mul, map_inv, TauCeti.BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_inv,
    toAdd_ofAdd]; ring

/-- The figure-eight braid closure `figureEightBraidPDCode` has writhe $0$. -/
theorem writhe_figureEightBraidPDCode : figureEightBraidPDCode.writhe = 0 := by
  rw [figureEightBraidPDCode, TauCeti.BraidWord.writhe_closure, toBraid_figureEightWord]
  exact exponentSum_figureEightBraid

private theorem crossingsAt_figureEightWord :
    figureEightWord.crossingsAt 0 = [0, 2] ∧ figureEightWord.crossingsAt 1 = [0, 1, 2, 3] ∧
      figureEightWord.crossingsAt 2 = [1, 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [TauCeti.BraidWord.crossingsAt_cons, TauCeti.BraidWord.crossingsAt_cons,
      TauCeti.BraidWord.crossingsAt_cons, TauCeti.BraidWord.crossingsAt_cons,
      TauCeti.BraidWord.crossingsAt_nil]; simp [Fin.ext_iff])

private def figureEightMatchingMap : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (3, 2) | (0, 1) => (1, 3) | (0, 2) => (2, 3) | (0, 3) => (2, 2)
  | (1, 0) => (3, 1) | (1, 1) => (3, 0) | (1, 2) => (2, 0) | (1, 3) => (0, 1)
  | (2, 0) => (1, 2) | (2, 1) => (3, 3) | (2, 2) => (0, 3) | (2, 3) => (0, 2)
  | (3, 0) => (1, 1) | (3, 1) => (1, 0) | (3, 2) => (0, 0) | (3, 3) => (2, 1)

private def figureEightMatchingPerm : Equiv.Perm (Fin 4 × Fin 4) :=
  ⟨figureEightMatchingMap, figureEightMatchingMap, by decide, by decide⟩

private theorem edgePair_figureEightBraidPDCode :
    figureEightBraidPDCode.edgePair =
      TauCeti.PerfectMatching.congr (TauCeti.PDCode.crossingSlotEquiv 4)
        (TauCeti.PerfectMatching.mk figureEightMatchingPerm (by decide) (by decide)) := by
  obtain ⟨hcr0, hcr1, hcr2⟩ := crossingsAt_figureEightWord
  refine figureEightWord.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
  have hlhs := figureEightWord.edgePair_closure_outgoingSlot hj
  simp only [TauCeti.BraidWord.crossing_closure] at hlhs; rw [hlhs]
  change (TauCeti.PDCode.crossingSlotEquiv 4)
      ((figureEightWord.nextCrossing p) j,
        figureEightWord.incomingSlot ((figureEightWord.nextCrossing p) j) p) =
    (TauCeti.PerfectMatching.congr (TauCeti.PDCode.crossingSlotEquiv 4)
      (TauCeti.PerfectMatching.mk figureEightMatchingPerm (by decide) (by decide))).val
      ((TauCeti.PDCode.crossingSlotEquiv 4) (j, figureEightWord.outgoingSlot j p))
  rw [TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
    TauCeti.PerfectMatching.val_mk]
  have hs (k : Fin 4) (a : Fin 3) (hk : (figureEightWord[k.1].1 : ℕ) = a) :
      TauCeti.BraidGroup.strand figureEightWord[k.1].1 = a := Fin.ext (by simp [hk])
  have hss (k : Fin 4) (a : Fin 3) (hk : (figureEightWord[k.1].1 : ℕ) + 1 = a) :
      TauCeti.BraidGroup.strandSucc figureEightWord[k.1].1 = a := Fin.ext (by simp [hk])
  have hnc (p : Fin 3) (j j' : Fin 4) (h : figureEightWord.nextCrossing p j = j') :
      figureEightWord.nextCrossing p j = j' := h
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases figureEightWord.mem_crossingsAt.mp hj with rfl | rfl
  · rw [figureEightWord.outgoingSlot_strand]; rcases hj_cases with rfl | rfl | rfl | rfl
    · rw [hs 0 0 rfl, hnc 0 0 2 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr0]; decide),
        ← hs 2 0 rfl, figureEightWord.incomingSlot_strand]; rfl
    · rw [hs 1 1 rfl, hnc 1 1 2 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr1]; decide),
        ← hss 2 1 rfl, figureEightWord.incomingSlot_strandSucc]; rfl
    · rw [hs 2 0 rfl, hnc 0 2 0 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr0]; decide),
        ← hs 0 0 rfl, figureEightWord.incomingSlot_strand]; rfl
    · rw [hs 3 1 rfl, hnc 1 3 0 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr1]; decide),
        ← hss 0 1 rfl, figureEightWord.incomingSlot_strandSucc]; rfl
  · rw [figureEightWord.outgoingSlot_strandSucc]; rcases hj_cases with rfl | rfl | rfl | rfl
    · rw [hss 0 1 rfl, hnc 1 0 1 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr1]; decide),
        ← hs 1 1 rfl, figureEightWord.incomingSlot_strand]; rfl
    · rw [hss 1 2 rfl, hnc 2 1 3 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr2]; decide),
        ← hss 3 2 rfl, figureEightWord.incomingSlot_strandSucc]; rfl
    · rw [hss 2 1 rfl, hnc 1 2 3 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr1]; decide),
        ← hs 3 1 rfl, figureEightWord.incomingSlot_strand]; rfl
    · rw [hss 3 2 rfl, hnc 2 3 1 (by rw [TauCeti.BraidWord.nextCrossing_def, hcr2]; decide),
        ← hss 1 2 rfl, figureEightWord.incomingSlot_strandSucc]; rfl

private theorem edgePair_figureEightBraidPDCode_apply (c s : Fin 4) :
    figureEightBraidPDCode.edgePair.val (TauCeti.PDCode.crossingSlotEquiv 4 (c, s)) =
      TauCeti.PDCode.crossingSlotEquiv 4 (figureEightMatchingPerm (c, s)) := by
  rw [edgePair_figureEightBraidPDCode, TauCeti.PerfectMatching.congr_val_apply,
    Equiv.symm_apply_apply, TauCeti.PerfectMatching.val_mk]

private theorem crossing_figureEightBraidPDCode (c s : Fin 4) :
    figureEightBraidPDCode.crossing c s = TauCeti.PDCode.crossingSlotEquiv 4 (c, s) :=
  figureEightWord.crossing_closure c s

private theorem overPair_figureEightBraidPDCode (c : Fin 4) :
    figureEightBraidPDCode.overPair c = decide (c.val % 2 = 0) := by
  rw [figureEightBraidPDCode, TauCeti.BraidWord.overPair_closure]; fin_cases c <;> decide

private theorem facePerm_figureEightBraidPDCode_eq :
    figureEightBraidPDCode.toPDCode.facePerm = (TauCeti.PDCode.crossingSlotEquiv 4).permCongr
      (figureEightMatchingPerm * Equiv.prodCongrRight fun _ : Fin 4 ↦ finRotate 4) := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (TauCeti.PDCode.crossingSlotEquiv 4).surjective h
  have hr : figureEightBraidPDCode.toPDCode.crossingRotation
      (TauCeti.PDCode.crossingSlotEquiv 4 (c, s)) =
      TauCeti.PDCode.crossingSlotEquiv 4 (c, s + 1) := by
    simpa [figureEightBraidPDCode, TauCeti.BraidWord.halfEdge_closure,
      crossing_figureEightBraidPDCode]
      using figureEightBraidPDCode.toPDCode.crossingRotation_crossing c s
  rw [TauCeti.PDCode.facePerm_apply, hr, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply, finRotate_apply]
  exact edgePair_figureEightBraidPDCode_apply c (s + 1)

private def figureEightFaceForest : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [((1, 3), (3, 1)), ((0, 0), (1, 3)), ((2, 3), (1, 2)), ((0, 1), (2, 3)), ((0, 2), (2, 2)),
   ((3, 2), (2, 1)), ((0, 3), (3, 2)), ((1, 0), (3, 0)), ((2, 0), (3, 3)), ((1, 1), (2, 0))]

private theorem faceCount_figureEightBraidPDCode :
    figureEightBraidPDCode.toPDCode.faceCount = 6 := by
  have hfor : figureEightFaceForest.IsSwapForest := by
    simp [figureEightFaceForest, Equiv.swap_apply_def]
  have hprod : figureEightMatchingPerm * Equiv.prodCongrRight (fun _ : Fin 4 ↦ finRotate 4) =
      (figureEightFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
    refine Equiv.ext fun ⟨c, s⟩ ↦ ?_
    fin_cases c <;> fin_cases s <;>
      simp [figureEightFaceForest, figureEightMatchingPerm, figureEightMatchingMap,
        finRotate_apply, Equiv.swap_apply_def]
  have hcount := hfor.orbitCount_add_length
  have hlen : figureEightFaceForest.length = 10 := rfl
  have hcard : Nat.card (Fin 4 × Fin 4) = 16 := by simp
  rw [TauCeti.PDCode.faceCount_def, facePerm_figureEightBraidPDCode_eq, hprod,
    Equiv.orbitCount_permCongr]; omega

private theorem isConnected_figureEightBraidPDCode :
    figureEightBraidPDCode.toPDCode.toPermutationTriple.IsConnected := by
  let D := figureEightBraidPDCode.toPDCode
  let r : D.toPermutationTriple.monodromyGroup :=
    ⟨D.crossingRotation, D.crossingRotation_mem_monodromyGroup⟩
  let e : D.toPermutationTriple.monodromyGroup := ⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩
  have hrot_apply (j t : Fin 4) :
      D.crossingRotation (TauCeti.PDCode.crossingSlotEquiv 4 (j, t)) =
        TauCeti.PDCode.crossingSlotEquiv 4 (j, t + 1) := by
    simpa [D, figureEightBraidPDCode, TauCeti.BraidWord.halfEdge_closure,
      crossing_figureEightBraidPDCode] using D.crossingRotation_crossing j t
  have hep_apply (j t : Fin 4) :
      D.edgePair.val (TauCeti.PDCode.crossingSlotEquiv 4 (j, t)) =
        TauCeti.PDCode.crossingSlotEquiv 4 (figureEightMatchingPerm (j, t)) :=
    edgePair_figureEightBraidPDCode_apply j t
  have hreach (p : Fin 4 × Fin 4) :
      TauCeti.PDCode.crossingSlotEquiv 4 p ∈
        MulAction.orbit D.toPermutationTriple.monodromyGroup
          (TauCeti.PDCode.crossingSlotEquiv 4 (0, 0)) := by
    rcases p with ⟨i, s⟩
    let g : D.toPermutationTriple.monodromyGroup :=
      if i = 0 then r ^ s.val else if i = 1 then r ^ (s.val + 1) * e * r
      else if i = 2 then r ^ (s.val + 1) * e * r ^ 2 else r ^ (s.val + 2) * e
    refine ⟨g, ?_⟩
    fin_cases i <;> fin_cases s <;>
      simp [g, r, e, Subgroup.mk_smul, Equiv.Perm.smul_def, pow_succ, Equiv.Perm.mul_apply,
        hrot_apply, hep_apply, figureEightMatchingPerm, figureEightMatchingMap]
  refine TauCeti.PermutationTriple.isConnected_iff.mpr ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := (TauCeti.PDCode.crossingSlotEquiv 4).surjective x
  obtain ⟨q, rfl⟩ := (TauCeti.PDCode.crossingSlotEquiv 4).surjective y
  exact MulAction.mem_orbit_trans (hreach q) (MulAction.mem_orbit_symm.mp (hreach p))

/-- The Kauffman bracket spread of `figureEightBraidPDCode` equals $16 = 4 \cdot 4$. -/
theorem kauffmanSpread_figureEightBraidPDCode :
    figureEightBraidPDCode.toPDCode.kauffmanSpread = 16 := by
  have hAlt : figureEightBraidPDCode.toPDCode.IsAlternating := by
    rw [TauCeti.PDCode.isAlternating_iff]; intro h
    obtain ⟨⟨c, s⟩, rfl⟩ := (TauCeti.PDCode.crossingSlotEquiv 4).surjective h
    rw [edgePair_figureEightBraidPDCode_apply, ← crossing_figureEightBraidPDCode,
      ← crossing_figureEightBraidPDCode, TauCeti.PDCode.halfEdgeIsOver_crossing,
      TauCeti.PDCode.halfEdgeIsOver_crossing, TauCeti.PDCode.isOver_def, TauCeti.PDCode.isOver_def,
      overPair_figureEightBraidPDCode, overPair_figureEightBraidPDCode]
    fin_cases c <;> fin_cases s <;> decide
  have hRed : figureEightBraidPDCode.toPDCode.IsReduced := by
    rw [TauCeti.PDCode.isReduced_iff]; intro c
    rw [TauCeti.PDCode.isNugatoryCrossing_iff, TauCeti.PDCode.face_eq_face_iff,
      TauCeti.PDCode.face_eq_face_iff, crossing_figureEightBraidPDCode,
      crossing_figureEightBraidPDCode, crossing_figureEightBraidPDCode,
      crossing_figureEightBraidPDCode, facePerm_figureEightBraidPDCode_eq,
      Equiv.Perm.sameCycle_permCongr, Equiv.Perm.sameCycle_permCongr]
    revert c; decide
  have hPlan : figureEightBraidPDCode.toPDCode.IsPlanar := by
    rw [TauCeti.PDCode.isPlanar_iff_faceCount_eq_of_isConnected isConnected_figureEightBraidPDCode,
      faceCount_figureEightBraidPDCode]
  have hc0 : figureEightBraidPDCode.crossinglessComponentCount = 0 := by
    obtain ⟨h0, h1, h2⟩ := crossingsAt_figureEightWord
    rw [figureEightBraidPDCode, TauCeti.BraidWord.crossinglessComponentCount_closure,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; fin_cases p <;> simp [h0, h1, h2]
  exact hAlt.kauffmanSpread_eq_four_mul_of_isConnected hRed hPlan hc0
    (fun _ ↦ isConnected_figureEightBraidPDCode)

private theorem map_burau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (t : Rˣ) (b : TauCeti.BraidGroup n) :
    ((TauCeti.KnotTheory.burau n t b : Matrix (Fin n) (Fin n) R)).map f =
      (TauCeti.KnotTheory.burau n (Units.map (f : R →* S) t) b : Matrix (Fin n) (Fin n) S) := by
  have key : (Matrix.GeneralLinearGroup.map (n := Fin n) f).comp (TauCeti.KnotTheory.burau n t) =
      TauCeti.KnotTheory.burau n (Units.map (f : R →* S) t) := by
    refine TauCeti.BraidGroup.hom_ext fun i ↦ Units.ext ?_; ext a c
    change f ((TauCeti.KnotTheory.burau n t (TauCeti.BraidGroup.sigma i) :
      Matrix (Fin n) (Fin n) R) a c) = _
    simp only [TauCeti.KnotTheory.burau_sigma, TauCeti.KnotTheory.coe_burauGL,
      TauCeti.KnotTheory.burauMatrix_apply, TauCeti.KnotTheory.burauCol_apply,
      TauCeti.KnotTheory.burauRow_apply, Units.coe_map, MonoidHom.coe_ofClass, map_sub, map_mul,
      apply_ite f, map_one, map_zero]
  exact congrArg (fun g : TauCeti.BraidGroup n →* GL (Fin n) S ↦ (g b : Matrix (Fin n) (Fin n) S))
    key

private theorem map_burauAlexander {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (β : TauCeti.MarkovBraid) (t : Rˣ) :
    f (β.burauAlexander t) = β.burauAlexander (Units.map (f : R →* S) t) := by
  rw [TauCeti.MarkovBraid.burauAlexander_def, TauCeti.MarkovBraid.burauAlexander_def,
    RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
  congr 1; ext a b
  simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    map_sub, apply_ite f, map_one, map_zero]
  rw [← Matrix.map_apply (f := f), map_burau]

/-- First elementary ideal of `figureEightBraidPDCode` equals $\langle -T + 3 - T^{-1} \rangle$. -/
theorem elementaryIdeal_figureEightBraidPDCode_one :
    figureEightBraidPDCode.elementaryIdeal 1 = Ideal.span {(-T 1 + 3 - T (-1) : ℤ[T;T⁻¹])} := by
  rw [figureEightBraidPDCode, TauCeti.BraidWord.elementaryIdeal_closure_one_eq_span_burauAlexander]
  set u : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  rw [show (TauCeti.MarkovBraid.mk 2 figureEightWord.toBraid).burauAlexander u =
      figureEightBraid.burauAlexander u by rw [toBraid_figureEightWord]; rfl]
  have hnorm := TauCeti.MarkovBraid.normalizedBurauAlexander_eq_eval₂_conwayPolynomial
    figureEightBraid (genericUnit ℤ)
  rw [conwayPolynomial_figureEightBraid, TauCeti.MarkovBraid.normalizedBurauAlexander_def] at hnorm
  have hnorm2 : figureEightBraid.burauAlexander (genericUnit ℤ ^ 2) =
      T 2 * (-T 2 + 3 - T (-2)) := by
    have hrhs : Polynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        ((((genericUnit ℤ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - (genericUnit ℤ : ℤ[T;T⁻¹]))
        (1 - Polynomial.X ^ 2) = -T 2 + 3 - T (-2) := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, genericUnit_val, genericUnit_inv]
      have hT2 : (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; norm_num
      have hTm2 : (T (-1) : ℤ[T;T⁻¹]) ^ 2 = T (-2) := by rw [T_pow]; norm_num
      linear_combination -hT2 - hTm2 + 2 * T_one_mul_T_neg_one
    change (-1 : ℤ[T;T⁻¹]) ^ 2 *
      (((genericUnit ℤ) ^ (-(Multiplicative.toAdd
        (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) figureEightBraid.braid) + (2 : ℤ))) :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * figureEightBraid.burauAlexander (genericUnit ℤ ^ 2) = _ at hnorm
    rw [exponentSum_figureEightBraid,
      LaurentPolynomial.genericUnit_zpow_val (A := ℤ) (-(0 + 2)), hrhs] at hnorm
    have hnorm' : T (-2) * figureEightBraid.burauAlexander (genericUnit ℤ ^ 2) =
        -T 2 + 3 - T (-2) := by simpa using hnorm
    calc figureEightBraid.burauAlexander (genericUnit ℤ ^ 2)
          = (T 2 * T (-2)) * figureEightBraid.burauAlexander (genericUnit ℤ ^ 2) := by
            rw [← T_add]; simp
      _ = T 2 * (-T 2 + 3 - T (-2)) := by rw [mul_assoc, hnorm']
  have hsq : figureEightBraid.burauAlexander u = T 1 * (-T 1 + 3 - T (-1)) := by
    have hinj : Function.Injective (LaurentPolynomial.eval₂ C (genericUnit ℤ ^ 2)) :=
      TauCeti.eval₂_C_injective_of_val_eq_T (k := 2) (by simp [genericUnit_val, T_pow]) (by decide)
    apply hinj
    have hev : Units.map (LaurentPolynomial.eval₂ C (genericUnit ℤ ^ 2) :
        ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) u = genericUnit ℤ ^ 2 := by
      apply Units.ext; change LaurentPolynomial.eval₂ C (genericUnit ℤ ^ 2) (u : ℤ[T;T⁻¹]) = _
      rw [show (u : ℤ[T;T⁻¹]) = T 1 from IsUnit.unit_spec _, eval₂_T]; simp
    rw [map_burauAlexander, hev, hnorm2]
    simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, eval₂_T]
    have h2 : ((genericUnit ℤ ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 := by simp [genericUnit_val, T_pow]
    have hm2 : (((genericUnit ℤ ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
      have h := LaurentPolynomial.genericUnit_zpow_val (A := ℤ) (-2)
      simp only [zpow_neg] at h; exact h
    simp [h2, hm2]
  rw [hsq]; exact Ideal.span_singleton_mul_left_unit (LaurentPolynomial.isUnit_T 1) _

/-- **Combined trefoil and figure-eight witness** unifying Kauffman bracket spreads, writhes,
Alexander polynomial exponent spans, Fox determinants $|\Delta(-1)|$, Seifert-matrix Alexander
polynomials, connected-sum block multiplicativity, Markov-braid Conway/Alexander polynomials,
PD-code first elementary ideals, and Wirtinger Fox Jacobian elementary ideals. -/
theorem figureEightTrefoil_spanDet_witness :
    TauCeti.rightHandedTrefoilPDCode.toPDCode.kauffmanSpread = 12 ∧
      figureEightBraidPDCode.toPDCode.kauffmanSpread = 16 ∧
      TauCeti.rightHandedTrefoilPDCode.writhe = 3 ∧
      figureEightBraidPDCode.writhe = 0 ∧
      TauCeti.rightHandedTrefoilPDCode.elementaryIdeal 1 =
        Ideal.span {(T 1 - 1 + T (-1) : ℤ[T;T⁻¹])} ∧
      figureEightBraidPDCode.elementaryIdeal 1 = Ideal.span {(-T 1 + 3 - T (-1) : ℤ[T;T⁻¹])} ∧
      PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian trefoilWirtingerRel) 1 =
        Ideal.span {(T 1 - 1 + T (-1) : ℤ[T;T⁻¹])} ∧
      PaperLib.Matrix.elementaryIdeal (abelianizedFoxJacobian figureEightWirtingerRel) 1 =
        Ideal.span {(-T 1 + 3 - T (-1) : ℤ[T;T⁻¹])} ∧
      knotAlexanderLaurent trefoilBraid = T 1 - 1 + T (-1) ∧
      knotAlexanderLaurent figureEightBraid = -T 1 + 3 - T (-1) ∧
      TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix =
        T 1 - 1 + T (-1) ∧
      TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix =
        -T 1 + 3 - T (-1) ∧
      TauCeti.KnotTheory.alexander
          (Matrix.fromBlocks TauCeti.KnotTheory.trefoilSeifertMatrix 0 0
            TauCeti.KnotTheory.figureEightSeifertMatrix) =
        (T 1 - 1 + T (-1)) * (-T 1 + 3 - T (-1)) ∧
      PaperLib.LaurentPolynomial.expSpan (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = 2 ∧
      PaperLib.LaurentPolynomial.expSpan (-T 1 + 3 - T (-1) : ℤ[T;T⁻¹]) = 2 ∧
      (TauCeti.laurentEval (-1 : ℤˣ) (T 1 - 1 + T (-1) : ℤ[T;T⁻¹])).natAbs = 3 ∧
      (TauCeti.laurentEval (-1 : ℤˣ) (-T 1 + 3 - T (-1) : ℤ[T;T⁻¹])).natAbs = 5 := by
  refine ⟨TauCeti.PDCode.kauffmanSpread_rightHandedTrefoilPDCode,
    kauffmanSpread_figureEightBraidPDCode, TauCeti.rightHandedTrefoilPDCode_writhe,
    writhe_figureEightBraidPDCode,
    TauCeti.OrientedPDCode.elementaryIdeal_rightHandedTrefoilPDCode_one,
    elementaryIdeal_figureEightBraidPDCode_one, elementaryIdeals_trefoilWirtingerRel.2,
    elementaryIdeals_figureEightWirtingerRel.2, knotAlexanderLaurent_trefoilBraid,
    knotAlexanderLaurent_figureEightBraid, TauCeti.KnotTheory.alexander_trefoilSeifertMatrix,
    TauCeti.KnotTheory.alexander_figureEightSeifertMatrix, ?_,
    expSpan_trefoilAlex, expSpan_figureEightAlex, ?_, ?_⟩
  · rw [(seifertAlexander_connectedSum_fromBlocks (g₁ := 1) (g₂ := 1) _ _ (by simp) (by simp)).1,
      TauCeti.KnotTheory.alexander_trefoilSeifertMatrix,
      TauCeti.KnotTheory.alexander_figureEightSeifertMatrix]
  · rw [show TauCeti.laurentEval (-1 : ℤˣ) (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = -3 by
      simp [TauCeti.laurentEval_T]]; rfl
  · rw [show TauCeti.laurentEval (-1 : ℤˣ) (-T 1 + 3 - T (-1) : ℤ[T;T⁻¹]) = 5 by
      simp [TauCeti.laurentEval_T, map_ofNat]]; rfl

end

end KnotTheory.AlternatingKauffmanAlex
