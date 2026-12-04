/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantizedCartan
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.FreeSkewFrac

import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nakajima Quantum Torus, Bar Anti-Involution, and Specialization

This module develops the Nakajima/Hernandez--Leclerc quantum torus `QuantizedCartan.QuantumX A ε`
over `LaurentPolynomial ℤ` attached to a symmetrizable Cartan datum `A` and bipartite parity
`ε : I → ZMod 2`:

1. **Bipartite parity and even-shifted Dynkin lattice**:
   `QuantizedCartan.IsBipartiteParity`, `QuantizedCartan.hDynkin0Set`, `QuantizedCartan.hDynkin0`,
   and `QuantizedCartan.hDynkin0.mk`.
2. **Skew-symmetric kernel and Nakajima quantum torus**:
   `QuantizedCartan.ucalN`, `QuantizedCartan.negUcalNForm`, `QuantizedCartan.QuantumX`,
   generators `QuantizedCartan.tX` and `QuantizedCartan.tXUnit`, and commutation relation
   `QuantizedCartan.tX_mul_tX_comm`.
3. **Twisted bar anti-involution and bar-invariant monomials**:
   `QuantizedCartan.barTwistMap`, `QuantizedCartan.barAntiEquiv`, `QuantizedCartan.barAnti_tX`,
   `QuantizedCartan.barInvMonomial`, `QuantizedCartan.barInvMonomialUnit`, and
   `QuantizedCartan.barAnti_barInvMonomial`.
4. **Classical specialization, quantum positivity, skew fractions, and `B_2` witnesses**:
   `QuantizedCartan.ClassicalX`, `QuantizedCartan.evalOneXHom`,
   `QuantizedCartan.IsQuantumPositive`, `QuantizedCartan.QuantumXSkewFrac`,
   `QuantizedCartan.ofQuantumX`, and rank-2 (`B_2`) noncommutativity and positivity witnesses.

## Main declarations

* `QuantizedCartan.IsBipartiteParity`, `QuantizedCartan.hDynkin0Set`, `QuantizedCartan.hDynkin0`
* `QuantizedCartan.ucalN`, `QuantizedCartan.negUcalNForm`, `QuantizedCartan.QuantumX`,
  `QuantizedCartan.tX`, `QuantizedCartan.tXUnit`, `QuantizedCartan.tX_mul_tX_comm`
* `QuantizedCartan.barTwistMap`, `QuantizedCartan.barAntiEquiv`,
  `QuantizedCartan.barInvMonomial`, `QuantizedCartan.barInvMonomialUnit`
* `QuantizedCartan.ClassicalX`, `QuantizedCartan.evalOneXHom`,
  `QuantizedCartan.IsQuantumPositive`, `QuantizedCartan.QuantumXSkewFrac`,
  `QuantizedCartan.ofQuantumX`
* `QuantizedCartan.ucalN_b2_zero_two_one_one`, `QuantizedCartan.tX_b2_noncomm`,
  `QuantizedCartan.isQuantumPositive_tX_b2`, `QuantizedCartan.not_isQuantumPositive_neg_tX_b2`
-/

public section

namespace QuantizedCartan

open QuantumTorus QuantumTorus.LatticeTorus LaurentPolynomial MulOpposite

/-! ### 1. Bipartite Parity and Nakajima Quantum Torus `QuantumX` -/

section QuantumXSetup

variable {I : Type*}

/-- A parity function `ε : I → ZMod 2` is bipartite for `A` when adjacent vertices (`i ≠ j` and
`A.cartan i j < 0`) receive distinct parities. -/
def IsBipartiteParity (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) : Prop :=
  ∀ i j, i ≠ j → A.cartan i j < 0 → ε i ≠ ε j

/-- Definitional unfolding of `IsBipartiteParity`. -/
theorem isBipartiteParity_def (A : TauCeti.SymmetrizableDatum I) :
    IsBipartiteParity A = fun ε ↦ ∀ i j, i ≠ j → A.cartan i j < 0 → ε i ≠ ε j := by
  with_unfolding_all rfl

/-- Characterization of `IsBipartiteParity A ε`. -/
@[simp] theorem isBipartiteParity_iff (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    IsBipartiteParity A ε ↔ ∀ i j, i ≠ j → A.cartan i j < 0 → ε i ≠ ε j := by
  with_unfolding_all exact Iff.rfl

/-- A bipartite parity `ε` assigns distinct values to endpoints of every edge in
`TauCeti.diagramGraph A.cartan`. -/
theorem IsBipartiteParity.adj_ne {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2}
    (hε : IsBipartiteParity A ε) {i j : I} (hadj : (TauCeti.diagramGraph A.cartan).Adj i j) :
    ε i ≠ ε j := by
  rw [TauCeti.diagramGraph_adj] at hadj
  have hle : A.cartan i j ≤ 0 := A.offDiag_nonpos i j hadj.1
  have hlt : A.cartan i j < 0 := lt_of_le_of_ne hle hadj.2.1
  exact hε i j hadj.1 hlt

/-- The underlying set `{ (i, p) : I × ℤ | (p : ZMod 2) = ε i }` of even-shifted vertices. -/
def hDynkin0Set (I : Type*) (ε : I → ZMod 2) : Set (I × ℤ) :=
  { x | (x.2 : ZMod 2) = ε x.1 }

/-- Unapplied definitional unfolding of `hDynkin0Set`. -/
theorem hDynkin0Set_def (I : Type*) (ε : I → ZMod 2) :
    hDynkin0Set I ε = { x : I × ℤ | (x.2 : ZMod 2) = ε x.1 } := by
  with_unfolding_all rfl

/-- Membership characterization for `hDynkin0Set`. -/
@[simp] theorem mem_hDynkin0_iff {ε : I → ZMod 2} (x : I × ℤ) :
    x ∈ hDynkin0Set I ε ↔ (x.2 : ZMod 2) = ε x.1 := by
  with_unfolding_all exact Iff.rfl

/-- Shifting the spectral parameter by `2` preserves parity in `ZMod 2`. -/
theorem hDynkin0_add_two_iff (ε : I → ZMod 2) (i : I) (p : ℤ) :
    ((p + 2 : ℤ) : ZMod 2) = ε i ↔ (p : ZMod 2) = ε i := by
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [Int.cast_add, h2, add_zero]

/-- The parity-restricted Dynkin lattice index type `{ x : I × ℤ // (x.2 : ZMod 2) = ε x.1 }`. -/
abbrev hDynkin0 (I : Type*) (ε : I → ZMod 2) : Type _ :=
  { x : I × ℤ // (x.2 : ZMod 2) = ε x.1 }

/-- Definitional unfolding of `hDynkin0`. -/
theorem hDynkin0_def (I : Type*) (ε : I → ZMod 2) :
    hDynkin0 I ε = { x : I × ℤ // (x.2 : ZMod 2) = ε x.1 } := rfl

/-- Constructor for elements of `hDynkin0 I ε`. -/
def hDynkin0.mk {ε : I → ZMod 2} (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    hDynkin0 I ε :=
  ⟨(i, p), hp⟩

/-- Definitional unfolding of `hDynkin0.mk`. -/
theorem hDynkin0.mk_def {ε : I → ZMod 2} (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    hDynkin0.mk i p hp = ⟨(i, p), hp⟩ := by with_unfolding_all rfl

/-- First projection of `hDynkin0.mk i p hp`. -/
@[simp, grind =] theorem hDynkin0.mk_fst {ε : I → ZMod 2} (i : I) (p : ℤ)
    (hp : (p : ZMod 2) = ε i) :
    (hDynkin0.mk i p hp).1 = (i, p) := by with_unfolding_all rfl

section SkewForm

variable [Fintype I] [DecidableEq I]

/-- The skew-symmetric bilinear kernel `N(i, p; j, s)` governing commutation in `QuantumX A ε`. -/
def ucalN (A : TauCeti.SymmetrizableDatum I) (i : I) (p : ℤ) (j : I) (s : ℤ) : ℤ :=
  tusfb A i j (p - s - 1) - tusfb A i j (s - p - 1) -
    tusfb A i j (p - s + 1) + tusfb A i j (s - p + 1)

/-- Definitional unfolding of `ucalN`. -/
theorem ucalN_def (A : TauCeti.SymmetrizableDatum I) (i : I) (p : ℤ) (j : I) (s : ℤ) :
    ucalN A i p j s =
      tusfb A i j (p - s - 1) - tusfb A i j (s - p - 1) -
        tusfb A i j (p - s + 1) + tusfb A i j (s - p + 1) := by
  with_unfolding_all rfl

/-- Skew-symmetry of `ucalN`: `ucalN A j s i p = -ucalN A i p j s`. -/
theorem ucalN_skew (A : TauCeti.SymmetrizableDatum I) (i : I) (p : ℤ) (j : I) (s : ℤ) :
    ucalN A j s i p = -ucalN A i p j s := by
  rw [ucalN_def, ucalN_def, tusfb_symm A j i (s - p - 1), tusfb_symm A j i (p - s - 1),
    tusfb_symm A j i (s - p + 1), tusfb_symm A j i (p - s + 1)]
  ring

/-- `ucalN` vanishes on identical pairs `(i, p)`. -/
@[simp] theorem ucalN_self (A : TauCeti.SymmetrizableDatum I) (i : I) (p : ℤ) :
    ucalN A i p i p = 0 := by
  rw [ucalN_def]; ring

/-- The alternating `ℤ`-bilinear form `-∑ ucalN` on `hDynkin0 I ε →₀ ℤ`. -/
noncomputable def negUcalNForm (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    (hDynkin0 I ε →₀ ℤ) →ₗ[ℤ] (hDynkin0 I ε →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun x ↦
    Finsupp.linearCombination ℤ fun y ↦ -ucalN A x.1.1 x.1.2 y.1.1 y.1.2

/-- Unapplied definitional unfolding of `negUcalNForm`. -/
theorem negUcalNForm_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    negUcalNForm A ε = Finsupp.linearCombination ℤ fun x ↦
      Finsupp.linearCombination ℤ fun y ↦ -ucalN A x.1.1 x.1.2 y.1.1 y.1.2 := by
  with_unfolding_all rfl

/-- Explicit finite-sum formula for `negUcalNForm A ε u v`. -/
theorem negUcalNForm_apply (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u v : hDynkin0 I ε →₀ ℤ) :
    negUcalNForm A ε u v =
      u.sum fun x a ↦ v.sum fun y b ↦ -(a * b * ucalN A x.1.1 x.1.2 y.1.1 y.1.2) := by
  have h1 : negUcalNForm A ε u v =
      ∑ x ∈ u.support, u x * ∑ y ∈ v.support, v y * (-ucalN A x.1.1 x.1.2 y.1.1 y.1.2) := by
    with_unfolding_all
      simp only [negUcalNForm, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h1]
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Evaluation of `negUcalNForm A ε` on basis elements `Finsupp.single`. -/
@[simp, grind =] theorem negUcalNForm_single (A : TauCeti.SymmetrizableDatum I)
    (ε : I → ZMod 2) (x y : hDynkin0 I ε) (a b : ℤ) :
    negUcalNForm A ε (Finsupp.single x a) (Finsupp.single y b) =
      -(a * b * ucalN A x.1.1 x.1.2 y.1.1 y.1.2) := by
  rw [negUcalNForm_apply, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

/-- `negUcalNForm A ε` is an alternating `ℤ`-bilinear form. -/
theorem isAlternatingForm_negUcalNForm (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    IsAlternatingForm (negUcalNForm A ε) := by
  intro u
  have h2 : negUcalNForm A ε u u + negUcalNForm A ε u u = 0 := by
    rw [negUcalNForm_apply]
    simp only [Finsupp.sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [ucalN_skew A x.1.1 x.1.2 y.1.1 y.1.2]
    ring
  omega

/-- The Nakajima/Hernandez--Leclerc quantum torus `QuantumX A ε` over `LaurentPolynomial ℤ`
associated to `negUcalNForm A ε` and unit `T 1`. -/
abbrev QuantumX (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) : Type _ :=
  LatticeTorus (negUcalNForm A ε) laurentTUnit

/-- Definitional unfolding of `QuantumX`. -/
theorem quantumX_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    QuantumX A ε = LatticeTorus (negUcalNForm A ε) laurentTUnit := rfl

/-- The Weyl-ordered generator `tX A ε x` corresponding to `x : hDynkin0 I ε`. -/
noncomputable def tX (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (x : hDynkin0 I ε) :
    QuantumX A ε :=
  LatticeTorus.monomial (Finsupp.single x 1)

/-- Definitional unfolding of `tX`. -/
theorem tX_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (x : hDynkin0 I ε) :
    tX A ε x = LatticeTorus.monomial (Finsupp.single x 1) := by with_unfolding_all rfl

/-- Unit wrapper for `tX A ε x` in `(QuantumX A ε)ˣ`. -/
noncomputable def tXUnit (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (x : hDynkin0 I ε) : (QuantumX A ε)ˣ :=
  LatticeTorus.monomialUnit (isAlternatingForm_negUcalNForm A ε) (Finsupp.single x 1)

/-- Definitional unfolding of `tXUnit`. -/
theorem tXUnit_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (x : hDynkin0 I ε) :
    tXUnit A ε x =
      LatticeTorus.monomialUnit (isAlternatingForm_negUcalNForm A ε) (Finsupp.single x 1) := by
  with_unfolding_all rfl

/-- Coercion of `tXUnit A ε x` to `QuantumX A ε` equals `tX A ε x`. -/
@[simp] theorem val_tXUnit (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (x : hDynkin0 I ε) :
    ((tXUnit A ε x : (QuantumX A ε)ˣ) : QuantumX A ε) = tX A ε x := by
  rw [tXUnit_def, LatticeTorus.val_monomialUnit, tX_def]

private theorem laurentTUnit_zpow_val (k : ℤ) :
    ((laurentTUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T 1 = LaurentPolynomial.T (m + 1)
    rw [← LaurentPolynomial.T_add]
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-m : ℤ) * LaurentPolynomial.T (-1) = LaurentPolynomial.T (-m - 1)
    rw [← LaurentPolynomial.T_add, sub_eq_add_neg]

/-- Fundamental `q`-commutation relation in `QuantumX A ε` (with `q = T 2`):
`tX x * tX y = T (2 * ucalN x y) • (tX y * tX x)`. -/
theorem tX_mul_tX_comm (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (x y : hDynkin0 I ε) :
    tX A ε x * tX A ε y =
      ((LaurentPolynomial.T (2 * ucalN A x.1.1 x.1.2 y.1.1 y.1.2) : LaurentPolynomial ℤ) •
        (tX A ε y * tX A ε x)) := by
  rw [tX_def, tX_def, LatticeTorus.monomial_comm (isAlternatingForm_negUcalNForm A ε),
    negUcalNForm_single, one_mul, one_mul,
    show (-2 : ℤ) * -ucalN A x.1.1 x.1.2 y.1.1 y.1.2 =
      2 * ucalN A x.1.1 x.1.2 y.1.1 y.1.2 from by ring,
    laurentTUnit_zpow_val]

end SkewForm

/-! ### 2. Twisted Bar Anti-Involution and Classical Specialization -/

section BarAndEval

/-- Additive bar-twist functional `u ↦ ∑ a, 2 * d_{a.1} * u a` on `hDynkin0 I ε →₀ ℤ`. -/
noncomputable def barTwistMap (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    (hDynkin0 I ε →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun a ↦
    AddMonoidHom.mulLeft (2 * (A.symmetrizer a.1.1 : ℤ))

/-- Unapplied definitional unfolding of `barTwistMap`. -/
theorem barTwistMap_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    barTwistMap A ε = Finsupp.liftAddHom fun a ↦
      AddMonoidHom.mulLeft (2 * (A.symmetrizer a.1.1 : ℤ)) := by
  with_unfolding_all rfl

/-- Explicit `Finsupp.sum` formula for `barTwistMap`. -/
theorem barTwistMap_apply (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u : hDynkin0 I ε →₀ ℤ) :
    barTwistMap A ε u = u.sum fun a n ↦ (2 * (A.symmetrizer a.1.1 : ℤ)) * n := by
  rw [barTwistMap_def, Finsupp.liftAddHom_apply]
  rfl

/-- Evaluation of `barTwistMap` on `Finsupp.single x k`. -/
@[simp, grind =] theorem barTwistMap_single (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (x : hDynkin0 I ε) (k : ℤ) :
    barTwistMap A ε (Finsupp.single x k) = (2 * (A.symmetrizer x.1.1 : ℤ)) * k := by
  rw [barTwistMap_apply, Finsupp.sum_single_index (by simp)]

section WithFintype

variable [Fintype I] [DecidableEq I]

/-- The twisted bar anti-involution `QuantumX A ε ≃+* (QuantumX A ε)ᵐᵒᵖ` sending
`T n ↦ T (-n)` on scalars and `tX x ↦ op (T (2 * d_i) • tX x)`. -/
noncomputable def barAntiEquiv (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    QuantumX A ε ≃+* (QuantumX A ε)ᵐᵒᵖ :=
  LatticeTorus.laurentBarTwist (isAlternatingForm_negUcalNForm A ε) (barTwistMap A ε)

/-- Definitional unfolding of `barAntiEquiv`. -/
theorem barAntiEquiv_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    barAntiEquiv A ε =
      LatticeTorus.laurentBarTwist (isAlternatingForm_negUcalNForm A ε) (barTwistMap A ε) := by
  with_unfolding_all rfl

/-- Action of `barAntiEquiv A ε` on `tX A ε x`. -/
@[simp, grind =] theorem barAnti_tX (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (x : hDynkin0 I ε) :
    unop (barAntiEquiv A ε (tX A ε x)) =
      ((LaurentPolynomial.T (2 * (A.symmetrizer x.1.1 : ℤ)) : LaurentPolynomial ℤ) •
        tX A ε x) := by
  rw [barAntiEquiv_def, tX_def, LatticeTorus.laurentBarTwist_monomial, unop_op,
    barTwistMap_single, mul_one, laurentTUnit_zpow_val]

/-- Semilinearity of `barAntiEquiv A ε` under scalar multiplication by `LaurentPolynomial ℤ`. -/
theorem barAnti_smul (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (c : LaurentPolynomial ℤ) (f : QuantumX A ε) :
    unop (barAntiEquiv A ε (c • f)) =
      LaurentPolynomial.barEquiv ℤ c • unop (barAntiEquiv A ε f) := by
  rw [barAntiEquiv_def, LatticeTorus.laurentBarTwist_apply, LatticeTorus.laurentBarTwist_apply,
    unop_op, unop_op, LatticeTorus.barTwist_smul]
  rfl

/-- Action of `barAntiEquiv A ε` on `LatticeTorus.monomial u`. -/
theorem barAnti_monomial (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u : hDynkin0 I ε →₀ ℤ) :
    unop (barAntiEquiv A ε (LatticeTorus.monomial u : QuantumX A ε)) =
      ((LaurentPolynomial.T (barTwistMap A ε u) : LaurentPolynomial ℤ) •
        (LatticeTorus.monomial u : QuantumX A ε)) := by
  rw [barAntiEquiv_def, LatticeTorus.laurentBarTwist_monomial, unop_op, laurentTUnit_zpow_val]

/-- The bar-invariant quantum monomial associated to exponent `u : hDynkin0 I ε →₀ ℤ`,
normalized by `T (∑ a, d_{a.1} * u a)`. -/
noncomputable def barInvMonomial (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u : hDynkin0 I ε →₀ ℤ) : QuantumX A ε :=
  (LaurentPolynomial.T (u.sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n) :
    LaurentPolynomial ℤ) • LatticeTorus.monomial u

/-- Definitional unfolding of `barInvMonomial`. -/
theorem barInvMonomial_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u : hDynkin0 I ε →₀ ℤ) :
    barInvMonomial A ε u =
      (LaurentPolynomial.T (u.sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n) :
        LaurentPolynomial ℤ) • LatticeTorus.monomial u := by
  with_unfolding_all rfl

/-- Unit wrapper for `barInvMonomial A ε u` in `(QuantumX A ε)ˣ`. -/
noncomputable def barInvMonomialUnit (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u : hDynkin0 I ε →₀ ℤ) : (QuantumX A ε)ˣ :=
  let k : ℤ := u.sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n
  { val := (LaurentPolynomial.T k : LaurentPolynomial ℤ) • LatticeTorus.monomial u
    inv := (LaurentPolynomial.T (-k) : LaurentPolynomial ℤ) • LatticeTorus.monomial (-u)
    val_inv := by
      rw [smul_mul_assoc, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul, smul_smul,
        map_neg, isAlternatingForm_negUcalNForm A ε u, neg_zero, neg_zero, zpow_zero,
        Units.val_one, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero, one_smul, add_neg_cancel, LatticeTorus.one_def]
    inv_val := by
      rw [smul_mul_assoc, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul, smul_smul,
        map_neg, LinearMap.neg_apply, isAlternatingForm_negUcalNForm A ε u, neg_zero, neg_zero,
        zpow_zero, Units.val_one, mul_one, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, one_smul, neg_add_cancel, LatticeTorus.one_def] }

/-- Definitional unfolding of `barInvMonomialUnit`. -/
theorem barInvMonomialUnit_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u : hDynkin0 I ε →₀ ℤ) :
    (barInvMonomialUnit A ε u : QuantumX A ε) = barInvMonomial A ε u := by
  with_unfolding_all rfl

/-- Coercion of `barInvMonomialUnit A ε u` equals `barInvMonomial A ε u`. -/
@[simp] theorem val_barInvMonomialUnit (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (u : hDynkin0 I ε →₀ ℤ) :
    ((barInvMonomialUnit A ε u : (QuantumX A ε)ˣ) : QuantumX A ε) = barInvMonomial A ε u :=
  barInvMonomialUnit_def A ε u

/-- Every `barInvMonomial A ε u` is fixed by `barAntiEquiv A ε`. -/
@[simp, grind =] theorem barAnti_barInvMonomial (A : TauCeti.SymmetrizableDatum I)
    (ε : I → ZMod 2) (u : hDynkin0 I ε →₀ ℤ) :
    unop (barAntiEquiv A ε (barInvMonomial A ε u)) = barInvMonomial A ε u := by
  rw [barInvMonomial_def, barAnti_smul, LaurentPolynomial.barEquiv_T, barAnti_monomial, smul_smul]
  set s : ℤ := u.sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n
  have h2s : barTwistMap A ε u = 2 * s := by
    rw [barTwistMap_apply]
    simp only [s, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [h2s, ← LaurentPolynomial.T_add]
  have heq : -s + 2 * s = s := by ring
  rw [heq]

end WithFintype

/-- The classical commutative Laurent polynomial ring `ClassicalX I ε` over `ℤ` on
`hDynkin0 I ε`. -/
abbrev ClassicalX (I : Type*) (ε : I → ZMod 2) : Type _ :=
  LatticeTorus (0 : (hDynkin0 I ε →₀ ℤ) →ₗ[ℤ] (hDynkin0 I ε →₀ ℤ) →ₗ[ℤ] ℤ) (1 : ℤˣ)

/-- Definitional unfolding of `ClassicalX`. -/
theorem classicalX_def (I : Type*) (ε : I → ZMod 2) :
    ClassicalX I ε =
      LatticeTorus (0 : (hDynkin0 I ε →₀ ℤ) →ₗ[ℤ] (hDynkin0 I ε →₀ ℤ) →ₗ[ℤ] ℤ) (1 : ℤˣ) := rfl

section EvalOneSection

variable [Fintype I] [DecidableEq I]

private theorem evalOneFinsupp_add {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2}
    (f₁ f₂ : QuantumX A ε) :
    (f₁ + f₂).toFinsupp.mapRange (LaurentPolynomial.evalOneHom ℤ) (map_zero _) =
      f₁.toFinsupp.mapRange (LaurentPolynomial.evalOneHom ℤ) (map_zero _) +
      f₂.toFinsupp.mapRange (LaurentPolynomial.evalOneHom ℤ) (map_zero _) := by
  ext u
  simp [LatticeTorus.toFinsupp_add]

/-- Specialization homomorphism `evalOneXHom A ε : QuantumX A ε →+* ClassicalX I ε` evaluating
scalars at `T = 1` via `LaurentPolynomial.evalOneHom ℤ`. -/
noncomputable def evalOneXHom (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    QuantumX A ε →+* ClassicalX I ε where
  toFun f := LatticeTorus.ofFinsupp
    (f.toFinsupp.mapRange (LaurentPolynomial.evalOneHom ℤ) (map_zero _))
  map_one' := by
    ext u
    simp [LatticeTorus.one_def, LatticeTorus.monomial_def, Finsupp.single_apply]
  map_mul' f g := by
    let φ : QuantumX A ε → ClassicalX I ε := fun x ↦
      LatticeTorus.ofFinsupp (x.toFinsupp.mapRange (LaurentPolynomial.evalOneHom ℤ) (map_zero _))
    change φ (f * g) = φ f * φ g
    have hφ_add : ∀ x y : QuantumX A ε, φ (x + y) = φ x + φ y := fun x y ↦ by
      apply LatticeTorus.ext
      dsimp only [φ]
      rw [LatticeTorus.toFinsupp_ofFinsupp, evalOneFinsupp_add, LatticeTorus.toFinsupp_add,
        LatticeTorus.toFinsupp_ofFinsupp, LatticeTorus.toFinsupp_ofFinsupp]
    have hφ_zero : φ 0 = 0 := by
      apply LatticeTorus.ext
      dsimp only [φ]
      rw [LatticeTorus.toFinsupp_ofFinsupp, LatticeTorus.toFinsupp_zero, Finsupp.mapRange_zero,
        LatticeTorus.toFinsupp_zero]
    induction f using LatticeTorus.induction_on with
    | zero =>
      rw [zero_mul, hφ_zero, zero_mul]
    | add f₁ f₂ hf₁ hf₂ =>
      rw [add_mul, hφ_add, hf₁, hf₂, hφ_add, add_mul]
    | monomial_smul a r₁ =>
      induction g using LatticeTorus.induction_on with
      | zero =>
        rw [mul_zero, hφ_zero, mul_zero]
      | add g₁ g₂ hg₁ hg₂ =>
        rw [mul_add, hφ_add, hg₁, hg₂, hφ_add, mul_add]
      | monomial_smul b r₂ =>
        have hm (x : hDynkin0 I ε →₀ ℤ) (c : LaurentPolynomial ℤ) :
            (c • (LatticeTorus.monomial x : QuantumX A ε)).toFinsupp = Finsupp.single x c := by
          ext u
          simp [LatticeTorus.toFinsupp_smul, LatticeTorus.monomial_def]
        have hcm (x : hDynkin0 I ε →₀ ℤ) (c : ℤ) :
            LatticeTorus.ofFinsupp (Finsupp.single x c) =
              c • (LatticeTorus.monomial x : ClassicalX I ε) := by
          apply LatticeTorus.ext
          rw [LatticeTorus.toFinsupp_ofFinsupp, LatticeTorus.toFinsupp_smul,
            LatticeTorus.monomial_def]
          simp
        dsimp only [φ]
        rw [smul_mul_assoc, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul,
          smul_smul, hm, hm, hm, Finsupp.mapRange_single, Finsupp.mapRange_single,
          Finsupp.mapRange_single, hcm, hcm, hcm, smul_mul_assoc, mul_smul_comm,
          LatticeTorus.monomial_mul_monomial]
        simp only [LinearMap.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul, smul_smul,
          map_mul, laurentTUnit_zpow_val, LaurentPolynomial.evalOneHom_T, mul_one]
  map_zero' := by
    ext u
    simp [LatticeTorus.toFinsupp_zero]
  map_add' f g := by
    ext u
    simp [LatticeTorus.toFinsupp_add]

/-- Applied definitional unfolding of `evalOneXHom`. -/
theorem evalOneXHom_apply (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (f : QuantumX A ε) :
    evalOneXHom A ε f = LatticeTorus.ofFinsupp
      (f.toFinsupp.mapRange (LaurentPolynomial.evalOneHom ℤ) (map_zero _)) := by
  with_unfolding_all rfl

/-- Unapplied definitional unfolding of `evalOneXHom`. -/
theorem evalOneXHom_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    (evalOneXHom A ε : QuantumX A ε → ClassicalX I ε) = fun f ↦ LatticeTorus.ofFinsupp
      (f.toFinsupp.mapRange (LaurentPolynomial.evalOneHom ℤ) (map_zero _)) := by
  with_unfolding_all rfl

/-- `evalOneXHom A ε` is semilinear over `LaurentPolynomial.evalOneHom ℤ`. -/
@[simp, grind =] theorem evalOneXHom_smul (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (c : LaurentPolynomial ℤ) (f : QuantumX A ε) :
    evalOneXHom A ε (c • f) = (LaurentPolynomial.evalOneHom ℤ c) • evalOneXHom A ε f := by
  apply LatticeTorus.ext_coeff
  intro u
  rw [evalOneXHom_apply, LatticeTorus.coeff_ofFinsupp, map_smul, evalOneXHom_apply,
    LatticeTorus.coeff_ofFinsupp, LatticeTorus.toFinsupp_smul, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

/-- `evalOneXHom A ε` maps `monomial u` in `QuantumX A ε` to `monomial u` in `ClassicalX I ε`. -/
@[simp, grind =] theorem evalOneXHom_monomial (A : TauCeti.SymmetrizableDatum I)
    (ε : I → ZMod 2) (u : hDynkin0 I ε →₀ ℤ) :
    evalOneXHom A ε (LatticeTorus.monomial u) = LatticeTorus.monomial u := by
  ext v
  simp [evalOneXHom_apply, LatticeTorus.monomial_def, Finsupp.single_apply]

/-- `evalOneXHom A ε` maps `barInvMonomial A ε u` to `monomial u` in `ClassicalX I ε`. -/
@[simp, grind =] theorem evalOneXHom_barInvMonomial (A : TauCeti.SymmetrizableDatum I)
    (ε : I → ZMod 2) (u : hDynkin0 I ε →₀ ℤ) :
    evalOneXHom A ε (barInvMonomial A ε u) = LatticeTorus.monomial u := by
  rw [barInvMonomial_def, evalOneXHom_smul, LaurentPolynomial.evalOneHom_T, one_smul,
    evalOneXHom_monomial]

/-- `evalOneXHom A ε` maps `tX A ε x` to `monomial (Finsupp.single x 1)` in `ClassicalX I ε`. -/
@[simp, grind =] theorem evalOneXHom_tX (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (x : hDynkin0 I ε) :
    evalOneXHom A ε (tX A ε x) = LatticeTorus.monomial (Finsupp.single x 1) := by
  rw [tX_def, evalOneXHom_monomial]

/-- Evaluating `barAntiEquiv A ε f` at `T = 1` agrees with evaluating `f` at `T = 1`. -/
@[simp] theorem evalOneXHom_barAnti (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (f : QuantumX A ε) :
    evalOneXHom A ε (unop (barAntiEquiv A ε f)) = evalOneXHom A ε f := by
  induction f using LatticeTorus.induction_on with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [hf₁, hf₂]
  | monomial_smul u c =>
    rw [barAnti_smul, barAnti_monomial, smul_smul, evalOneXHom_smul, evalOneXHom_smul,
      evalOneXHom_monomial, map_mul, LaurentPolynomial.evalOneHom_barEquiv,
      LaurentPolynomial.evalOneHom_T, mul_one]

end EvalOneSection

end BarAndEval

/-! ### 3. Quantum Positivity and Skew Fraction Division Ring -/

section PositivityAndSkewFrac

variable [Fintype I] [DecidableEq I]

/-- An element `f : QuantumX A ε` is *quantum positive* if every Laurent polynomial coefficient
`LatticeTorus.coeff u f` lies in `ℤ_{\ge 0}[T^{\pm 1}]`. -/
def IsQuantumPositive (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (f : QuantumX A ε) : Prop :=
  ∀ u : hDynkin0 I ε →₀ ℤ, (LatticeTorus.coeff u f).IsPositive

/-- Unapplied definitional unfolding of `IsQuantumPositive`. -/
theorem isQuantumPositive_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    IsQuantumPositive A ε =
      fun f : QuantumX A ε ↦ ∀ u : hDynkin0 I ε →₀ ℤ, (LatticeTorus.coeff u f).IsPositive := by
  with_unfolding_all rfl

/-- Characterization of `IsQuantumPositive`. -/
@[simp] theorem isQuantumPositive_iff (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (f : QuantumX A ε) :
    IsQuantumPositive A ε f ↔
      ∀ u : hDynkin0 I ε →₀ ℤ, (LatticeTorus.coeff u f).IsPositive :=
  Iff.rfl

theorem IsQuantumPositive.zero (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    IsQuantumPositive A ε 0 := fun u ↦ by
  simp

theorem IsQuantumPositive.one (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    IsQuantumPositive A ε 1 := fun u ↦ by
  rw [LatticeTorus.coeff_one]
  split_ifs
  · exact LaurentPolynomial.IsPositive.one
  · exact LaurentPolynomial.IsPositive.zero

theorem IsQuantumPositive.monomial (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (a : hDynkin0 I ε →₀ ℤ) :
    IsQuantumPositive A ε (LatticeTorus.monomial a) := fun u ↦ by
  rw [LatticeTorus.coeff_monomial]
  split_ifs
  · exact LaurentPolynomial.IsPositive.one
  · exact LaurentPolynomial.IsPositive.zero

theorem IsQuantumPositive.tX (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (x : hDynkin0 I ε) :
    IsQuantumPositive A ε (tX A ε x) := by
  rw [tX_def]
  exact IsQuantumPositive.monomial A ε _

theorem IsQuantumPositive.barInvMonomial (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (a : hDynkin0 I ε →₀ ℤ) :
    IsQuantumPositive A ε (barInvMonomial A ε a) := fun u ↦ by
  rw [barInvMonomial_def, map_smul, LatticeTorus.coeff_monomial, smul_eq_mul]
  split_ifs
  · rw [mul_one]; exact LaurentPolynomial.IsPositive.T _
  · rw [mul_zero]; exact LaurentPolynomial.IsPositive.zero

theorem IsQuantumPositive.add {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2}
    {f g : QuantumX A ε} (hf : IsQuantumPositive A ε f) (hg : IsQuantumPositive A ε g) :
    IsQuantumPositive A ε (f + g) := fun u ↦ by
  rw [map_add]
  exact (hf u).add (hg u)

theorem IsQuantumPositive.smul {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2}
    {c : LaurentPolynomial ℤ} (hc : c.IsPositive) {f : QuantumX A ε}
    (hf : IsQuantumPositive A ε f) :
    IsQuantumPositive A ε (c • f) := fun u ↦ by
  rw [map_smul, smul_eq_mul]
  exact hc.mul (hf u)

private theorem isQuantumPositive_sum {ι : Type*}
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2}
    (s : Finset ι) (F : ι → QuantumX A ε)
    (hF : ∀ i ∈ s, IsQuantumPositive A ε (F i)) :
    IsQuantumPositive A ε (∑ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hF a (Finset.mem_cons_self _ _)).add
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

/-- Product of two quantum-positive elements in `QuantumX A ε` is quantum positive. -/
theorem IsQuantumPositive.mul
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2}
    {f g : QuantumX A ε} (hf : IsQuantumPositive A ε f) (hg : IsQuantumPositive A ε g) :
    IsQuantumPositive A ε (f * g) := by
  rw [LatticeTorus.eq_sum_toFinsupp f, LatticeTorus.eq_sum_toFinsupp g, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  refine isQuantumPositive_sum f.toFinsupp.support _ fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine isQuantumPositive_sum g.toFinsupp.support _ fun b _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, LatticeTorus.monomial_mul_monomial, smul_smul, smul_smul,
    laurentTUnit_zpow_val]
  have ha : (f.toFinsupp a).IsPositive := hf a
  have hb : (g.toFinsupp b).IsPositive := hg b
  exact IsQuantumPositive.smul ((ha.mul hb).mul (LaurentPolynomial.IsPositive.T _))
    (IsQuantumPositive.monomial A ε (a + b))

/-- `LaurentPolynomial ℤ` is a Noetherian ring (localization of `Polynomial ℤ` at powers of `X`). -/
theorem isNoetherianRing_laurentPolynomial_int : IsNoetherianRing (LaurentPolynomial ℤ) := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  have : IsNoetherianRing (Polynomial ℤ) := Polynomial.isNoetherianRing
  exact (IsLocalization.orderEmbedding (Submonoid.powers (Polynomial.X : Polynomial ℤ))
    (LaurentPolynomial ℤ)).wellFoundedGT

/-- Goldie skew fraction division ring `𝔽(𝒳_q(𝔤))` of `QuantumX A ε`. -/
abbrev QuantumXSkewFrac (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) : Type _ :=
  let _ : IsNoetherianRing (LaurentPolynomial ℤ) := isNoetherianRing_laurentPolynomial_int
  LatticeTorus.FreeSkewFrac (isAlternatingForm_negUcalNForm A ε) laurentTUnit

/-- Canonical embedding `QuantumX A ε →ₐ[LaurentPolynomial ℤ] QuantumXSkewFrac A ε`. -/
noncomputable abbrev ofQuantumX (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    QuantumX A ε →ₐ[LaurentPolynomial ℤ] QuantumXSkewFrac A ε :=
  let _ : IsNoetherianRing (LaurentPolynomial ℤ) := isNoetherianRing_laurentPolynomial_int
  LatticeTorus.ofFreeTorus (isAlternatingForm_negUcalNForm A ε) laurentTUnit

/-- Injectivity of `ofQuantumX A ε`. -/
theorem ofQuantumX_injective (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    Function.Injective (ofQuantumX A ε) :=
  let _ : IsNoetherianRing (LaurentPolynomial ℤ) := isNoetherianRing_laurentPolynomial_int
  LatticeTorus.ofFreeTorus_injective (isAlternatingForm_negUcalNForm A ε) laurentTUnit

end PositivityAndSkewFrac

/-! ### 4. Type `B_2` Non-Commutativity and Positivity Witnesses -/

section Witnesses

/-- Explicit nonzero `ucalN` value on `B_2`: `ucalN b2Datum 0 2 1 1 = -2`. -/
theorem ucalN_b2_zero_two_one_one : ucalN b2Datum 0 2 1 1 = -2 := by
  rw [ucalN_def]
  have h1 : (2 : ℤ) - 1 - 1 = 0 := rfl
  have h2 : (1 : ℤ) - 2 - 1 = -2 := rfl
  have h3 : (2 : ℤ) - 1 + 1 = 2 := rfl
  have h4 : (1 : ℤ) - 2 + 1 = 0 := rfl
  rw [h1, h2, h3, h4,
    tusfb_zero_of_le_zero b2Datum 0 1 (by omega),
    tusfb_zero_of_le_zero b2Datum 0 1 (by omega),
    tusfb_pos b2Datum 0 1 (by omega)]
  have h2n : (2 : ℤ).toNat = 2 := rfl
  rw [h2n, cInvMatrix_two]
  simp

/-- Non-commutativity witness in `QuantumX b2Datum ![0, 1]`: `tX (0, 2)` and `tX (1, 1)` do not
commute. -/
theorem tX_b2_noncomm :
    tX b2Datum ![0, 1] (hDynkin0.mk 0 2 (by decide)) *
      tX b2Datum ![0, 1] (hDynkin0.mk 1 1 (by decide)) ≠
    tX b2Datum ![0, 1] (hDynkin0.mk 1 1 (by decide)) *
      tX b2Datum ![0, 1] (hDynkin0.mk 0 2 (by decide)) := by
  intro heq
  set x := hDynkin0.mk (ε := ![0, 1]) 0 2 (by decide)
  set y := hDynkin0.mk (ε := ![0, 1]) 1 1 (by decide)
  have hcomm := tX_mul_tX_comm b2Datum ![0, 1] x y
  dsimp only [x, y] at hcomm
  simp only [hDynkin0.mk_fst] at hcomm
  rw [ucalN_b2_zero_two_one_one] at hcomm
  rw [heq] at hcomm
  have hxy : tX b2Datum ![0, 1] y * tX b2Datum ![0, 1] x =
      (LaurentPolynomial.T (-negUcalNForm b2Datum ![0, 1]
        (Finsupp.single y 1) (Finsupp.single x 1)) : LaurentPolynomial ℤ) •
      LatticeTorus.monomial (Finsupp.single y 1 + Finsupp.single x 1) := by
    rw [tX_def, tX_def, LatticeTorus.monomial_mul_monomial, laurentTUnit_zpow_val]
  rw [hxy] at hcomm
  have hcoeff := congrArg (LatticeTorus.coeff (Finsupp.single y 1 + Finsupp.single x 1)) hcomm
  simp only [map_smul, LatticeTorus.coeff_monomial_self, smul_eq_mul, mul_one] at hcoeff
  have hneg : -negUcalNForm b2Datum ![0, 1] (Finsupp.single y 1) (Finsupp.single x 1) = 2 := by
    dsimp only [x, y]
    rw [negUcalNForm_single, one_mul, one_mul, neg_neg]
    simp only [hDynkin0.mk_fst]
    rw [ucalN_skew, ucalN_b2_zero_two_one_one]
    decide
  rw [hneg] at hcoeff
  have hT := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 2) hcoeff
  simp only [← LaurentPolynomial.T_add] at hT
  have hT1 : (LaurentPolynomial.T 2 : LaurentPolynomial ℤ).coeff 2 = 1 := by simp
  have hT2 : (LaurentPolynomial.T (2 * (-2 : ℤ) + 2) : LaurentPolynomial ℤ).coeff 2 = 0 := by
    rw [LaurentPolynomial.T_apply, ite_eq_right_iff]
    omega
  rw [hT1, hT2] at hT
  exact one_ne_zero hT

/-- Positive witness for `IsQuantumPositive` on `B_2`: `tX (0, 2)` is quantum positive. -/
theorem isQuantumPositive_tX_b2 :
    IsQuantumPositive b2Datum ![0, 1] (tX b2Datum ![0, 1] (hDynkin0.mk 0 2 (by decide))) :=
  IsQuantumPositive.tX b2Datum ![0, 1] _

/-- Negative witness for `IsQuantumPositive` on `B_2`: `-tX (0, 2)` is not quantum positive. -/
theorem not_isQuantumPositive_neg_tX_b2 :
    ¬IsQuantumPositive b2Datum ![0, 1] (-tX b2Datum ![0, 1] (hDynkin0.mk 0 2 (by decide))) := by
  intro hpos
  set x : hDynkin0 (Fin 2) ![0, 1] := hDynkin0.mk 0 2 (by decide)
  have h0 := hpos (Finsupp.single x 1)
  rw [map_neg, tX_def, LatticeTorus.coeff_monomial_self,
    ← map_one LaurentPolynomial.C, ← map_neg LaurentPolynomial.C,
    LaurentPolynomial.isPositive_C_iff] at h0
  omega

end Witnesses

end QuantumXSetup

end QuantizedCartan
