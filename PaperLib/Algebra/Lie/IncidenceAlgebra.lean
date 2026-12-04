/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.Splitting
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.LinearCombination

/-!
# Lie Structure, Subposet Decompositions, and $\frac{1}{2}$-Derivations of Incidence Algebras

Reusable Lie-theoretic and $\frac{1}{2}$-derivation infrastructure built on top of
`IncidenceAlgebra R X`, `IncidenceAlgebra.diagUnit`, `IncidenceAlgebra.matrixUnit`,
`IncidenceAlgebra.diagIdem`, `IncidenceAlgebra.diagSubalgebra`,
`IncidenceAlgebra.strictNonUnitalSubalgebra`, `IncidenceAlgebra.diagPart`,
`IncidenceAlgebra.strictPart`, and `IncidenceAlgebra.mapOrderIso` from
`PaperLib.Order.MobiusInversion.Radical` and
`PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.Splitting`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.IncidenceAlgebra.diagPartLinear`, `PaperLib.IncidenceAlgebra.strictPartLinear`:
  linear diagonal and strictly upper-triangular projections on `IncidenceAlgebra R X`.
* `PaperLib.IncidenceAlgebra.projSubposet`, `PaperLib.IncidenceAlgebra.complSubposet`,
  `PaperLib.IncidenceAlgebra.subposetSubmodule`, `PaperLib.IncidenceAlgebra.subposetComplSubmodule`,
  `PaperLib.IncidenceAlgebra.embedSubposet`, `PaperLib.IncidenceAlgebra.restrictSubposet`,
  `PaperLib.IncidenceAlgebra.restrictEndSubposet`: subposet projections, submodules, zero-extension
  embedding, and endomorphism restriction.
* `PaperLib.OrderIso.incidenceLieEquiv`: Lie `R`-algebra equivalence induced by an order
  isomorphism.

## Main results

* `PaperLib.IncidenceAlgebra.matrixUnit_eq_stdBasis`,
  `PaperLib.IncidenceAlgebra.matrixUnit_mul_matrixUnit`,
  `PaperLib.IncidenceAlgebra.matrixUnit_mul_matrixUnit_of_le_of_le`,
  `PaperLib.IncidenceAlgebra.diagUnit_mul_matrixUnit`,
  `PaperLib.IncidenceAlgebra.matrixUnit_mul_diagUnit`,
  `PaperLib.IncidenceAlgebra.diagIdem_eq_sum_diagUnit`,
  `PaperLib.IncidenceAlgebra.diagIdem_mul_mul_diagIdem`,
  `PaperLib.IncidenceAlgebra.eq_sum_smul_matrixUnit`,
  `PaperLib.IncidenceAlgebra.linearMap_ext_matrixUnit`,
  `PaperLib.IncidenceAlgebra.bilinearMap_ext_matrixUnit`,
  `PaperLib.IncidenceAlgebra.lie_matrixUnit_matrixUnit`,
  `PaperLib.IncidenceAlgebra.lie_diagUnit_matrixUnit`,
  `PaperLib.IncidenceAlgebra.lie_matrixUnit_diagUnit`,
  `PaperLib.IncidenceAlgebra.lie_diagUnit_diagUnit`: matrix-unit and subset-idempotent product,
  basis-expansion, and Lie bracket identities.
* `PaperLib.IncidenceAlgebra.diagPart_eq_sum_diagUnit`,
  `PaperLib.IncidenceAlgebra.lie_eq_zero_of_mem_diagSubalgebra`: diagonal unit expansion and
  commutativity of the diagonal subalgebra.
* `PaperLib.IncidenceAlgebra.derivedSeries_one_eq_strictNonUnitalSubalgebra`,
  `PaperLib.IncidenceAlgebra.mem_derivedSeries_one_iff`,
  `PaperLib.IncidenceAlgebra.derivedSeries_one_eq_span_strictMatrixUnit`,
  `PaperLib.IncidenceAlgebra.center_eq_span_one_of_connected`,
  `PaperLib.IncidenceAlgebra.mem_center_iff_exists_smul_one`,
  `PaperLib.IncidenceAlgebra.mem_center_iff_diag_const_of_connected`,
  `PaperLib.IncidenceAlgebra.mem_center_derivedSeries_one_iff`,
  `PaperLib.IncidenceAlgebra.center_derivedSeries_one_eq_span`,
  `PaperLib.IncidenceAlgebra.not_isMin_and_isMax_of_connected`: derived ideal, Lie center for
  Hasse-connected posets, and center of the derived ideal.
* `PaperLib.IncidenceAlgebra.isCompl_subposet_subposetCompl`,
  `PaperLib.IncidenceAlgebra.IsDeltaDerivation.restrictEndSubposet`: subposet direct-sum
  splitting and restriction of Lie `δ`-derivations.
* `PaperLib.IncidenceAlgebra.halfDeriv_linearOrder_diag_apply_lt_eq_zero`,
  `PaperLib.IncidenceAlgebra.halfDeriv_linearOrder_diag_min_max_neg`,
  `PaperLib.IncidenceAlgebra.halfDeriv_linearOrder_matrixUnit_apply_eq_zero_of_ne`,
  `PaperLib.IncidenceAlgebra.halfDeriv_linearOrder_matrixUnit_eq_smul_left`,
  `PaperLib.IncidenceAlgebra.halfDeriv_linearOrder_matrixUnit_eq_smul_right`,
  `PaperLib.IncidenceAlgebra.halfDeriv_linearOrder_const_on_lt`,
  `PaperLib.IncidenceAlgebra.halfDeriv_linearOrder_const_on_lt_field`: structural constraints on
  $\frac{1}{2}$-derivations of incidence algebras of locally finite linear orders.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York, 1999, doi:10.1007/978-1-4612-0525-8.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Elements of Mathematics,
  Springer-Verlag, Berlin, 1998, ISBN 3-540-64242-0.
* G. F. Leger and E. M. Luks, "Generalized Derivations of Lie Algebras", *Journal of Algebra*
  **228** (2000), no. 1, 165–203, doi:10.1006/jabr.1999.8250.
* P. Zusmanovich, "On $\delta$-derivations of Lie algebras and superalgebras", *Journal of
  Algebra* **324** (2010), no. 12, 3470–3486, doi:10.1016/j.jalgebra.2010.09.032.
-/

public section

open Finset

namespace PaperLib

namespace IncidenceAlgebra

open _root_.IncidenceAlgebra

private lemma finset_sum_apply {R X ι : Type*} [AddCommMonoid R] [LE X]
    (s : Finset ι) (g : ι → IncidenceAlgebra R X) (a b : X) :
    (∑ i ∈ s, g i) a b = ∑ i ∈ s, g i a b := by
  induction s using Finset.cons_induction with
  | empty => simp [IncidenceAlgebra.zero_apply]
  | cons _ _ _ ih => simp [IncidenceAlgebra.add_apply, ih]

/-! ### 1. Matrix-unit, subset-idempotent, and Lie bracket extensions -/

/-- Identification of `IncidenceAlgebra.matrixUnit` with `IncidenceAlgebra.stdBasis`. -/
theorem matrixUnit_eq_stdBasis (R : Type*) {X : Type*} [Zero R] [One R] [Preorder X]
    [DecidableEq X] [DecidableLE X] (x y : X) :
    (matrixUnit R x y : IncidenceAlgebra R X) = stdBasis x y := by
  ext a b _; simp [matrixUnit_apply, stdBasis_apply]

section MatrixUnitsSemiring
variable {R X : Type*} [Semiring R] [PartialOrder X] [DecidableEq X]

/-- Expansion of `diagIdem s` as a sum of `diagUnit R y` without `[DecidableLE X]`. -/
theorem diagIdem_eq_sum_diagUnit (s : Finset X) :
    (diagIdem s : IncidenceAlgebra R X) = ∑ y ∈ s, diagUnit R y := by
  classical
  rw [diagIdem_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← matrixUnit_eq_stdBasis R, matrixUnit_self]

section LocallyFiniteMul
variable [LocallyFiniteOrder X]

/-- General multiplication rule for `matrixUnit R x y * matrixUnit R u v` in `IncidenceAlgebra R X`.
-/
theorem matrixUnit_mul_matrixUnit [DecidableLE X] (x y u v : X) :
    (matrixUnit R x y : IncidenceAlgebra R X) * matrixUnit R u v =
      if y = u ∧ x ≤ y ∧ u ≤ v then matrixUnit R x v else 0 := by
  ext a b _; rw [IncidenceAlgebra.mul_apply]; split_ifs with h
  · rcases h with ⟨rfl, hxy, hyv⟩; rw [matrixUnit_apply]
    obtain rfl | hax := eq_or_ne a x
    · obtain rfl | hbv := eq_or_ne b v
      · rw [Finset.sum_eq_single y
          (fun _ _ hty ↦ by simp [matrixUnit_apply, hty])
          (fun hy ↦ (hy (Finset.mem_Icc.mpr ⟨hxy, hyv⟩)).elim)]
        simp [matrixUnit_apply, hxy, hyv, hxy.trans hyv]
      · simp only [hbv, false_and, ↓reduceIte, and_false]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [matrixUnit_apply, hbv]
    · simp only [hax, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [matrixUnit_apply, hax]
  · rw [IncidenceAlgebra.zero_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [matrixUnit_apply, matrixUnit_apply]; split_ifs with h1 h2
    · exact (h ⟨h1.2.1.symm.trans h2.1, h1.2.2, h2.2.2⟩).elim
    all_goals simp

/-- Multiplication table `matrixUnit R x y * matrixUnit R u v` when `x ≤ y` and `u ≤ v`. -/
theorem matrixUnit_mul_matrixUnit_of_le_of_le [DecidableLE X] {x y u v : X} (hxy : x ≤ y)
    (huv : u ≤ v) :
    (matrixUnit R x y : IncidenceAlgebra R X) * matrixUnit R u v =
      if y = u then matrixUnit R x v else 0 := by
  rw [matrixUnit_mul_matrixUnit]; simp only [hxy, huv, and_true]

/-- Left multiplication of `matrixUnit R u v` by `diagUnit R x`. -/
@[simp] theorem diagUnit_mul_matrixUnit [DecidableLE X] (x u v : X) :
    (diagUnit R x : IncidenceAlgebra R X) * matrixUnit R u v =
      if x = u then matrixUnit R u v else 0 := by
  by_cases huv : u ≤ v
  · rw [← matrixUnit_self, matrixUnit_mul_matrixUnit_of_le_of_le le_rfl huv]
    split_ifs with h <;> simp [h]
  · rw [matrixUnit_eq_zero_of_not_le R huv, mul_zero]; split_ifs <;> rfl

/-- Right multiplication of `matrixUnit R u v` by `diagUnit R x`. -/
@[simp] theorem matrixUnit_mul_diagUnit [DecidableLE X] (u v x : X) :
    (matrixUnit R u v : IncidenceAlgebra R X) * diagUnit R x =
      if v = x then matrixUnit R u v else 0 := by
  by_cases huv : u ≤ v
  · rw [← matrixUnit_self, matrixUnit_mul_matrixUnit_of_le_of_le huv le_rfl]
    split_ifs with h <;> simp [h]
  · rw [matrixUnit_eq_zero_of_not_le R huv, zero_mul]; split_ifs <;> rfl

/-- Two-sided sandwiching by diagonal idempotents restricts entries to `s × t`. -/
@[grind =] theorem diagIdem_mul_mul_diagIdem (s t : Finset X) (f : IncidenceAlgebra R X)
    (a b : X) :
    (((diagIdem s : IncidenceAlgebra R X) * f * diagIdem t : IncidenceAlgebra R X) a b) =
      if a ∈ s ∧ b ∈ t then f a b else 0 := by
  rw [mul_diagIdem_apply, diagIdem_mul_apply]
  by_cases hs : a ∈ s <;> by_cases ht : b ∈ t <;> simp [hs, ht]
end LocallyFiniteMul

section BasisExpansion
variable [Fintype X] [DecidableLE X]

/-- Expansion of `f : IncidenceAlgebra R X` in the basis `{matrixUnit R p.1.1 p.1.2}` indexed by
`{p : X × X // p.1 ≤ p.2}`. -/
theorem eq_sum_smul_matrixUnit (f : IncidenceAlgebra R X) :
    f = ∑ p : {p : X × X // p.1 ≤ p.2}, f p.1.1 p.1.2 • matrixUnit R p.1.1 p.1.2 := by
  ext a b hab; rw [finset_sum_apply]; simp_rw [constSMul_apply, matrixUnit_apply, smul_eq_mul]
  let p₀ : {p : X × X // p.1 ≤ p.2} := ⟨(a, b), hab⟩
  rw [Finset.sum_eq_single p₀]
  · simp [p₀, hab]
  · intro p _ hp; split_ifs with h
    · exact (hp (Subtype.ext (Prod.ext h.1.symm h.2.1.symm))).elim
    · simp
  · intro h; exact (h (Finset.mem_univ p₀)).elim
end BasisExpansion

section LinearExt
variable [Finite X] [DecidableLE X]

/-- Two `R`-linear maps out of `IncidenceAlgebra R X` agree if they agree on all
`matrixUnit R x y` with `x ≤ y`. -/
theorem linearMap_ext_matrixUnit {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : IncidenceAlgebra R X →ₗ[R] M}
    (h : ∀ x y : X, x ≤ y → φ (matrixUnit R x y) = ψ (matrixUnit R x y)) : φ = ψ := by
  cases nonempty_fintype X
  ext f; rw [eq_sum_smul_matrixUnit f]; simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h p.1.1 p.1.2 p.2]
end LinearExt
end MatrixUnitsSemiring

section BilinearExt
variable {R X M : Type*} [CommSemiring R] [PartialOrder X] [Finite X] [DecidableEq X]
  [DecidableLE X] [AddCommMonoid M] [Module R M]

/-- Two `R`-bilinear maps on `IncidenceAlgebra R X` agree if they agree on all pairs of units
`(matrixUnit R x y, matrixUnit R u v)` with `x ≤ y` and `u ≤ v`. -/
theorem bilinearMap_ext_matrixUnit
    {B₁ B₂ : IncidenceAlgebra R X →ₗ[R] IncidenceAlgebra R X →ₗ[R] M}
    (h : ∀ x y u v : X, x ≤ y → u ≤ v →
      B₁ (matrixUnit R x y) (matrixUnit R u v) = B₂ (matrixUnit R x y) (matrixUnit R u v)) :
    B₁ = B₂ :=
  linearMap_ext_matrixUnit fun x y hxy ↦ linearMap_ext_matrixUnit fun u v huv ↦ h x y u v hxy huv
end BilinearExt

section MatrixUnitsLie
variable {R X : Type*} [Ring R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie bracket formula for standard matrix units `⁅matrixUnit R x y, matrixUnit R u v⁆`. -/
theorem lie_matrixUnit_matrixUnit [DecidableLE X] {x y u v : X} (hxy : x ≤ y) (huv : u ≤ v) :
    ⁅(matrixUnit R x y : IncidenceAlgebra R X), (matrixUnit R u v : IncidenceAlgebra R X)⁆ =
      (if y = u then matrixUnit R x v else 0) - (if v = x then matrixUnit R u y else 0) := by
  rw [LieRing.of_associative_ring_bracket, matrixUnit_mul_matrixUnit_of_le_of_le hxy huv,
    matrixUnit_mul_matrixUnit_of_le_of_le huv hxy]

/-- Lie bracket of a diagonal unit with a matrix unit. -/
@[simp] theorem lie_diagUnit_matrixUnit [DecidableLE X] (x u v : X) :
    ⁅(diagUnit R x : IncidenceAlgebra R X), (matrixUnit R u v : IncidenceAlgebra R X)⁆ =
      (if x = u then matrixUnit R u v else 0) - (if v = x then matrixUnit R u v else 0) := by
  rw [LieRing.of_associative_ring_bracket, diagUnit_mul_matrixUnit, matrixUnit_mul_diagUnit]

/-- Lie bracket of a matrix unit with a diagonal unit. -/
@[simp] theorem lie_matrixUnit_diagUnit [DecidableLE X] (u v x : X) :
    ⁅(matrixUnit R u v : IncidenceAlgebra R X), (diagUnit R x : IncidenceAlgebra R X)⁆ =
      (if v = x then matrixUnit R u v else 0) - (if x = u then matrixUnit R u v else 0) := by
  rw [LieRing.of_associative_ring_bracket, matrixUnit_mul_diagUnit, diagUnit_mul_matrixUnit]

/-- Diagonal units pairwise commute in the Lie bracket. -/
@[simp] theorem lie_diagUnit_diagUnit (x y : X) :
    ⁅(diagUnit R x : IncidenceAlgebra R X), (diagUnit R y : IncidenceAlgebra R X)⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, diagUnit_mul_diagUnit, diagUnit_mul_diagUnit]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]
end MatrixUnitsLie

/-! ### 2. Diagonal and strict upper-triangular linear projections -/

section DiagonalAndStrictUpper
variable {R X : Type*} [PartialOrder X] [DecidableEq X]

variable (R X) in
/-- Diagonal projection `diagPart` packaged as an `R`-linear endomorphism. -/
@[expose] def diagPartLinear [Semiring R] : IncidenceAlgebra R X →ₗ[R] IncidenceAlgebra R X where
  toFun := diagPart
  map_add' := diagPart_add
  map_smul' r f := by ext a b _; by_cases h : a = b <;> simp [diagPart_apply, constSMul_apply, h]

/-- Evaluation of `diagPartLinear` recovers `diagPart`. -/
@[simp, grind =] theorem diagPartLinear_apply [Semiring R] (f : IncidenceAlgebra R X) :
    diagPartLinear R X f = diagPart f := rfl

variable (R X) in
/-- Strictly upper-triangular projection `strictPart` packaged as an `R`-linear endomorphism. -/
@[expose] def strictPartLinear [CommRing R] : IncidenceAlgebra R X →ₗ[R] IncidenceAlgebra R X where
  toFun := strictPart
  map_add' f g := by
    ext a b _; by_cases h : a = b <;> simp [strictPart_apply, IncidenceAlgebra.add_apply, h]
  map_smul' r f := by ext a b _; by_cases h : a = b <;> simp [strictPart_apply, constSMul_apply, h]

/-- Evaluation of `strictPartLinear` recovers `strictPart`. -/
@[simp, grind =] theorem strictPartLinear_apply [CommRing R] (f : IncidenceAlgebra R X) :
    strictPartLinear R X f = strictPart f := rfl

/-- Expansion of `diagPart f` in terms of `diagUnit R x` (requiring no `[DecidableLE X]`). -/
theorem diagPart_eq_sum_diagUnit [Semiring R] [Fintype X] (f : IncidenceAlgebra R X) :
    diagPart f = ∑ x : X, f x x • diagUnit R x := by
  classical
  rw [diagPart_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← matrixUnit_eq_stdBasis R, matrixUnit_self]

section DiagonalLie
variable [CommRing R] [LocallyFiniteOrder X]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Any two elements of `diagSubalgebra R X` have zero Lie bracket. -/
theorem lie_eq_zero_of_mem_diagSubalgebra {f g : IncidenceAlgebra R X}
    (hf : f ∈ diagSubalgebra R X) (hg : g ∈ diagSubalgebra R X) :
    ⁅f, g⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, sub_eq_zero]; ext a b _
  rw [IsDiag.mul_apply_left hf g a b, IsDiag.mul_apply_left hg f a b]
  by_cases h : a = b
  · subst h; exact mul_comm _ _
  · rw [hf a b h, hg a b h, mul_zero, mul_zero]
end DiagonalLie
end DiagonalAndStrictUpper

/-! ### 3. Lie structure of `IncidenceAlgebra R X` -/

section ConnectedOrder
variable {X : Type*} [PartialOrder X] [Fintype X]

/-- In a Hasse-connected finite poset `X` with at least two elements, no element is simultaneously
minimal and maximal. -/
theorem not_isMin_and_isMax_of_connected (hconn : (SimpleGraph.hasse X).Connected)
    (hcard : 2 ≤ Fintype.card X) (x : X) : ¬ (IsMin x ∧ IsMax x) := by
  rintro ⟨hmin, hmax⟩
  have hne : ∃ y : X, y ≠ x := by
    by_contra hall; push Not at hall
    have hle : Fintype.card X ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    omega
  obtain ⟨y, hyx⟩ := hne; obtain ⟨w⟩ := hconn.preconnected x y
  cases w with
  | nil => exact hyx rfl
  | @cons _ z _ hadj _ =>
    rcases (SimpleGraph.hasse_adj).mp hadj with hlt | hlt
    · exact hlt.ne (le_antisymm hlt.le (hmax hlt.le))
    · exact hlt.ne (le_antisymm hlt.le (hmin hlt.le))
end ConnectedOrder

section LieStructure
variable {R X : Type*} [CommRing R] [PartialOrder X] [Finite X] [LocallyFiniteOrder X]
  [DecidableEq X]
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lie_diagUnit_apply_entry {S Y : Type*} [Ring S] [PartialOrder Y]
    [LocallyFiniteOrder Y] [DecidableEq Y] (x : Y) (f : IncidenceAlgebra S Y) (a b : Y) :
    ⁅(diagUnit S x : IncidenceAlgebra S Y), f⁆ a b =
      (if a = x then f a b else 0) - (if b = x then f a b else 0) := by
  have hdiag : IsDiag (diagUnit S x : IncidenceAlgebra S Y) := fun u v huv ↦ by
    rw [diagUnit_apply, ite_eq_right]; rintro ⟨rfl, rfl⟩; exact huv rfl
  rw [LieRing.of_associative_ring_bracket, IncidenceAlgebra.sub_apply, hdiag.mul_apply_left f a b,
    hdiag.mul_apply_right f a b, diagUnit_apply, diagUnit_apply]
  by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb]

private lemma lie_matrixUnit_apply_entry {S Y : Type*} [Ring S] [PartialOrder Y]
    [LocallyFiniteOrder Y] [DecidableEq Y] [DecidableLE Y] {u v : Y} (huv : u ≤ v)
    (f : IncidenceAlgebra S Y) (a b : Y) :
    ⁅(matrixUnit S u v : IncidenceAlgebra S Y), f⁆ a b =
      (if a = u ∧ u ≤ v ∧ v ≤ b then f v b else 0) -
        (if b = v ∧ a ≤ u ∧ u ≤ v then f a u else 0) := by
  rw [LieRing.of_associative_ring_bracket, IncidenceAlgebra.sub_apply]
  have h1 : ((matrixUnit S u v : IncidenceAlgebra S Y) * f) a b =
      if a = u ∧ u ≤ v ∧ v ≤ b then f v b else 0 := by
    rw [IncidenceAlgebra.mul_apply]; split_ifs with h
    · rcases h with ⟨rfl, -, hvb⟩
      rw [Finset.sum_eq_single v
        (fun t _ htv ↦ by rw [matrixUnit_apply, ite_eq_right (fun h ↦ htv h.2.1), zero_mul])
        (fun hv ↦ (hv (Finset.mem_Icc.mpr ⟨huv, hvb⟩)).elim)]
      simp [matrixUnit_apply, huv]
    · refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [matrixUnit_apply]
      split_ifs with ht'
      · exact (h ⟨ht'.1, huv, ht'.2.1 ▸ (Finset.mem_Icc.mp ht).2⟩).elim
      · simp
  have h2 : (f * (matrixUnit S u v : IncidenceAlgebra S Y)) a b =
      if b = v ∧ a ≤ u ∧ u ≤ v then f a u else 0 := by
    rw [IncidenceAlgebra.mul_apply]; split_ifs with h
    · rcases h with ⟨rfl, hau, -⟩
      rw [Finset.sum_eq_single u
        (fun t _ htu ↦ by rw [matrixUnit_apply, ite_eq_right (fun h ↦ htu h.1), mul_zero])
        (fun hu ↦ (hu (Finset.mem_Icc.mpr ⟨hau, huv⟩)).elim)]
      simp [matrixUnit_apply, huv]
    · refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [matrixUnit_apply]
      split_ifs with ht'
      · exact (h ⟨ht'.2.1, ht'.1 ▸ (Finset.mem_Icc.mp ht).1, huv⟩).elim
      · simp
  rw [h1, h2]

private lemma strictNonUnitalSubalgebra_le_span_strictMatrixUnit [DecidableLE X] :
    (strictNonUnitalSubalgebra R X).toSubmodule ≤
      Submodule.span R {g : IncidenceAlgebra R X | ∃ x y : X, x < y ∧ g = matrixUnit R x y} := by
  cases nonempty_fintype X
  intro f hf
  rw [eq_sum_smul_matrixUnit f]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rcases eq_or_lt_of_le p.2 with heq | hlt
  · have hz : f p.1.1 p.1.2 = 0 := by
      rw [← heq]
      exact (mem_strictNonUnitalSubalgebra R X).mp hf p.1.1
    rw [hz, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1.1, p.1.2, hlt, rfl⟩)

/-- On a finite partial order `X`, the derived ideal `[I(X, R), I(X, R)]` equals
`(strictNonUnitalSubalgebra R X).toSubmodule`. -/
theorem derivedSeries_one_eq_strictNonUnitalSubalgebra :
    (LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1).toSubmodule =
      (strictNonUnitalSubalgebra R X).toSubmodule := by
  cases nonempty_fintype X
  classical
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  refine le_antisymm ?_ (strictNonUnitalSubalgebra_le_span_strictMatrixUnit.trans ?_)
  · rw [Submodule.span_le]; rintro _ ⟨f, g, rfl⟩
    change ⁅f, g⁆ ∈ strictNonUnitalSubalgebra R X; rw [mem_strictNonUnitalSubalgebra]; intro x
    rw [LieRing.of_associative_ring_bracket, IncidenceAlgebra.sub_apply, mul_apply_self,
      mul_apply_self, mul_comm, sub_self]
  · rw [Submodule.span_le]; rintro _ ⟨x, y, hxy, rfl⟩
    refine Submodule.subset_span ⟨diagUnit R x, matrixUnit R x y, ?_⟩
    rw [lie_diagUnit_matrixUnit]; simp [hxy.ne']

/-- Membership characterization for the derived ideal `[I(X, R), I(X, R)]`: an element belongs
to it if and only if all of its diagonal entries vanish. -/
theorem mem_derivedSeries_one_iff {f : IncidenceAlgebra R X} :
    f ∈ LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1 ↔ ∀ x : X, f x x = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, derivedSeries_one_eq_strictNonUnitalSubalgebra,
    NonUnitalSubalgebra.mem_toSubmodule, mem_strictNonUnitalSubalgebra]

/-- The derived ideal `LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1` is spanned over `R`
by the strictly upper-triangular matrix units `matrixUnit R x y` with `x < y`. -/
theorem derivedSeries_one_eq_span_strictMatrixUnit [DecidableLE X] :
    (LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1).toSubmodule =
      Submodule.span R {g : IncidenceAlgebra R X | ∃ x y : X, x < y ∧ g = matrixUnit R x y} := by
  cases nonempty_fintype X
  rw [derivedSeries_one_eq_strictNonUnitalSubalgebra]
  refine le_antisymm strictNonUnitalSubalgebra_le_span_strictMatrixUnit ?_
  rw [Submodule.span_le]; rintro _ ⟨x, y, hxy, rfl⟩
  exact matrixUnit_mem_strictNonUnitalSubalgebra R X hxy
end LieStructure

section CenterConnected
variable {R X : Type*} [CommRing R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma mem_center_off_diag_eq_zero {f : IncidenceAlgebra R X}
    (hf : f ∈ LieAlgebra.center R (IncidenceAlgebra R X)) {a b : X} (hab : a ≠ b) :
    f a b = 0 := by
  have hcomm : ⁅(diagUnit R a : IncidenceAlgebra R X), f⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule R _ _ f).mp hf (diagUnit R a)
  have h0 := congr_arg (fun g : IncidenceAlgebra R X ↦ g a b) hcomm
  rw [lie_diagUnit_apply_entry, IncidenceAlgebra.zero_apply] at h0; simpa [hab.symm] using h0

private lemma mem_center_diag_eq_of_le {f : IncidenceAlgebra R X}
    (hf : f ∈ LieAlgebra.center R (IncidenceAlgebra R X)) {a b : X} (hab : a ≤ b) :
    f a a = f b b := by
  classical
  have hcomm : ⁅f, (matrixUnit R a b : IncidenceAlgebra R X)⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R _ _ f).mp hf (matrixUnit R a b), neg_zero]
  have hval := congr_arg (fun g : IncidenceAlgebra R X ↦ g a b) hcomm
  have hdiag : IsDiag f := fun x y hxy ↦ mem_center_off_diag_eq_zero hf hxy
  rw [LieRing.of_associative_ring_bracket, IncidenceAlgebra.sub_apply, IncidenceAlgebra.zero_apply,
    hdiag.mul_apply_left (matrixUnit R a b) a b,
    hdiag.mul_apply_right (matrixUnit R a b) a b] at hval
  simpa [matrixUnit_apply, hab, sub_eq_zero] using hval

/-- Characterization of `LieAlgebra.center R (IncidenceAlgebra R X)` for a Hasse-connected locally
finite poset: an element is central iff it is diagonal with constant diagonal entries. -/
theorem mem_center_iff_diag_const_of_connected (hconn : (SimpleGraph.hasse X).Connected)
    {f : IncidenceAlgebra R X} :
    f ∈ LieAlgebra.center R (IncidenceAlgebra R X) ↔
      (∀ x y : X, x ≠ y → f x y = 0) ∧ ∀ x y : X, f x x = f y y := by
  refine ⟨fun hf ↦ ⟨fun x y hxy ↦ mem_center_off_diag_eq_zero hf hxy, fun x y ↦ ?_⟩, ?_⟩
  · obtain ⟨w⟩ := hconn.preconnected x y
    induction w with
    | nil => rfl
    | @cons u v w hadj _ ih =>
      rw [← ih]; rcases (SimpleGraph.hasse_adj).mp hadj with hlt | hlt
      · exact mem_center_diag_eq_of_le hf hlt.le
      · exact (mem_center_diag_eq_of_le hf hlt.le).symm
  · rintro ⟨hoff, hconst⟩; rw [LieModule.mem_maxTrivSubmodule]; intro g
    rw [LieRing.of_associative_ring_bracket, sub_eq_zero]; ext a b _
    rw [IsDiag.mul_apply_right g hoff a b, IsDiag.mul_apply_left hoff g a b, hconst a b, mul_comm]

/-- For a Hasse-connected locally finite poset `X`, `f` belongs to the center of
`IncidenceAlgebra R X` if and only if `f = c • 1` for some `c : R`. -/
theorem mem_center_iff_exists_smul_one (hconn : (SimpleGraph.hasse X).Connected)
    {f : IncidenceAlgebra R X} :
    f ∈ LieAlgebra.center R (IncidenceAlgebra R X) ↔
      ∃ c : R, f = c • (1 : IncidenceAlgebra R X) := by
  rw [mem_center_iff_diag_const_of_connected hconn]
  refine ⟨fun ⟨hoff, hconst⟩ ↦ ?_, ?_⟩
  · obtain ⟨x₀⟩ := hconn.nonempty; refine ⟨f x₀ x₀, ?_⟩; ext a b _
    rw [constSMul_apply, IncidenceAlgebra.one_apply, smul_eq_mul]; split_ifs with h
    · subst h; rw [mul_one, hconst a x₀]
    · rw [mul_zero, hoff a b h]
  · rintro ⟨c, rfl⟩
    exact ⟨fun x y hxy ↦ by simp [constSMul_apply, IncidenceAlgebra.one_apply, hxy],
      fun x y ↦ by simp [constSMul_apply, IncidenceAlgebra.one_apply]⟩

/-- For a Hasse-connected locally finite poset `X`, the center of `IncidenceAlgebra R X` equals the
`R`-span of `1`. -/
theorem center_eq_span_one_of_connected (hconn : (SimpleGraph.hasse X).Connected) :
    (LieAlgebra.center R (IncidenceAlgebra R X)).toSubmodule =
      Submodule.span R {(1 : IncidenceAlgebra R X)} := by
  ext f; rw [LieSubmodule.mem_toSubmodule, mem_center_iff_exists_smul_one hconn,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
end CenterConnected

section LieStructureDerivedCenter
variable {R X : Type*} [CommRing R] [PartialOrder X] [Finite X] [LocallyFiniteOrder X]
  [DecidableEq X]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Elementwise characterization of the center of the derived ideal `[I(X, R), I(X, R)]`:
a strictly upper-triangular element `f` commutes with all of `[I(X, R), I(X, R)]` if and only if
every nonzero entry `f x y` satisfies `IsMin x`, `IsMax y`, and `x < y`. -/
theorem mem_center_derivedSeries_one_iff {f : IncidenceAlgebra R X}
    (hf : f ∈ LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1) :
    (∀ g ∈ LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1, ⁅f, g⁆ = 0) ↔
      ∀ x y : X, f x y ≠ 0 → IsMin x ∧ IsMax y ∧ x < y := by
  classical
  have hf_diag : ∀ a : X, f a a = 0 := mem_derivedSeries_one_iff.mp hf
  refine ⟨fun hcomm x y hne ↦ ?_, fun hsupp g hg ↦ ?_⟩
  · have hlt : x < y := lt_of_le_of_ne (f.le_of_ne_zero hne) fun heq ↦ hne (heq ▸ hf_diag x)
    refine ⟨?_, ?_, hlt⟩
    · intro z hzx; by_contra hnot
      have hzlt : z < x := lt_of_le_of_ne hzx fun heq ↦ hnot (le_of_eq heq.symm)
      have hgu : (matrixUnit R z x : IncidenceAlgebra R X) ∈
          LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1 := by
        rw [mem_derivedSeries_one_iff]; intro a; rw [matrixUnit_apply, ite_eq_right]
        rintro ⟨rfl, rfl, -⟩; exact hzlt.ne rfl
      have h0 := congr_arg (fun h : IncidenceAlgebra R X ↦ h z y)
        (by rw [← lie_skew, hcomm (matrixUnit R z x) hgu, neg_zero] :
          ⁅(matrixUnit R z x : IncidenceAlgebra R X), f⁆ = 0)
      rw [lie_matrixUnit_apply_entry hzlt.le, IncidenceAlgebra.zero_apply] at h0
      exact hne (by simpa [hzlt.le, hlt.le, hlt.ne'] using h0)
    · intro z hyz; by_contra hnot
      have hzlt : y < z := lt_of_le_of_ne hyz fun heq ↦ hnot (le_of_eq heq.symm)
      have hgu : (matrixUnit R y z : IncidenceAlgebra R X) ∈
          LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1 := by
        rw [mem_derivedSeries_one_iff]; intro a; rw [matrixUnit_apply, ite_eq_right]
        rintro ⟨rfl, rfl, -⟩; exact hzlt.ne rfl
      have h0 := congr_arg (fun h : IncidenceAlgebra R X ↦ h x z)
        (by rw [← lie_skew, hcomm (matrixUnit R y z) hgu, neg_zero] :
          ⁅(matrixUnit R y z : IncidenceAlgebra R X), f⁆ = 0)
      rw [lie_matrixUnit_apply_entry hzlt.le, IncidenceAlgebra.zero_apply] at h0
      exact hne (by simpa [hzlt.le, hlt.le, hlt.ne] using h0)
  · have hg_diag : ∀ a : X, g a a = 0 := mem_derivedSeries_one_iff.mp hg
    rw [LieRing.of_associative_ring_bracket, sub_eq_zero]; ext a b _
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
    have hfg : ∑ t ∈ Finset.Icc a b, f a t * g t b = 0 := Finset.sum_eq_zero fun t ht ↦ by
      by_cases hfat : f a t = 0
      · rw [hfat, zero_mul]
      · have htb : t = b := le_antisymm (Finset.mem_Icc.mp ht).2
          ((hsupp a t hfat).2.1 (Finset.mem_Icc.mp ht).2)
        subst htb; rw [hg_diag t, mul_zero]
    have hgf : ∑ t ∈ Finset.Icc a b, g a t * f t b = 0 := Finset.sum_eq_zero fun t ht ↦ by
      by_cases hftb : f t b = 0
      · rw [hftb, mul_zero]
      · have hat : a = t := le_antisymm (Finset.mem_Icc.mp ht).1
          ((hsupp t b hftb).1 (Finset.mem_Icc.mp ht).1)
        subst hat; rw [hg_diag a, zero_mul]
    rw [hfg, hgf]

/-- Span characterization of the center of the derived ideal `[I(X, R), I(X, R)]`: it is spanned
over `R` by `matrixUnit R x y` for minimal `x`, maximal `y` with `x < y`. -/
theorem center_derivedSeries_one_eq_span [DecidableLE X] :
    (LieAlgebra.center R (LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1)).toSubmodule.map
        (LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1).incl.toLinearMap =
      Submodule.span R
        {g : IncidenceAlgebra R X | ∃ x y : X, IsMin x ∧ IsMax y ∧ x < y ∧ g = matrixUnit R x y}
    := by
  ext f
  simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule,
    LieHom.coe_toLinearMap]
  constructor
  · rintro ⟨⟨g, hg⟩, hcent, rfl⟩
    cases nonempty_fintype X
    have hsupp := (mem_center_derivedSeries_one_iff hg).mp fun h hh ↦ by
      have h0 : ⁅h, g⁆ = 0 := congr_arg Subtype.val (hcent ⟨h, hh⟩)
      rw [← lie_skew, h0, neg_zero]
    change g ∈ Submodule.span R _
    rw [eq_sum_smul_matrixUnit g]; refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hgp : g p.1.1 p.1.2 = 0
    · rw [hgp, zero_smul]; exact Submodule.zero_mem _
    · obtain ⟨hmin, hmax, hlt⟩ := hsupp p.1.1 p.1.2 hgp
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1.1, p.1.2, hmin, hmax, hlt, rfl⟩)
  · intro hf
    have hmem_supp : ∀ g ∈ Submodule.span R
        {g : IncidenceAlgebra R X |
          ∃ x y : X, IsMin x ∧ IsMax y ∧ x < y ∧ g = matrixUnit R x y},
        g ∈ LieAlgebra.derivedSeries R (IncidenceAlgebra R X) 1 ∧
        ∀ x y : X, g x y ≠ 0 → IsMin x ∧ IsMax y ∧ x < y := by
      intro g hg; induction hg using Submodule.span_induction with
      | mem h hh =>
        rcases hh with ⟨x, y, hmin, hmax, hlt, rfl⟩; refine ⟨?_, fun a b hab ↦ ?_⟩
        · rw [mem_derivedSeries_one_iff]; intro a; rw [matrixUnit_apply, ite_eq_right]
          rintro ⟨rfl, rfl, -⟩; exact hlt.ne rfl
        · rw [matrixUnit_apply] at hab; split_ifs at hab with h1
          · rcases h1 with ⟨rfl, rfl, -⟩; exact ⟨hmin, hmax, hlt⟩
          · exact (hab rfl).elim
      | zero => exact ⟨Submodule.zero_mem _, fun _ _ h ↦ (h rfl).elim⟩
      | add u v _ _ ihu ihv =>
        refine ⟨Submodule.add_mem _ ihu.1 ihv.1, fun x y hxy ↦ ?_⟩
        by_cases hu : u x y = 0
        · rw [IncidenceAlgebra.add_apply, hu, zero_add] at hxy; exact ihv.2 x y hxy
        · exact ihu.2 x y hu
      | smul c u _ ihu =>
        exact ⟨Submodule.smul_mem _ c ihu.1, fun x y hxy ↦
          ihu.2 x y fun hu ↦ hxy (by rw [constSMul_apply, hu, smul_zero])⟩
    obtain ⟨hf_der, hf_supp⟩ := hmem_supp f hf
    refine ⟨⟨f, hf_der⟩, fun ⟨h, hh⟩ ↦ Subtype.ext ?_, rfl⟩
    change ⁅h, f⁆ = 0; rw [← lie_skew, neg_eq_zero]
    exact (mem_center_derivedSeries_one_iff hf_der).mpr hf_supp h hh
end LieStructureDerivedCenter

/-! ### 4. Subposet decompositions and order-isomorphism Lie transport -/

section SubposetDecomposition
variable {R X : Type*} [PartialOrder X]

/-- Projection `f ↦ f_Y` keeping entries with both endpoints in `Y : Set X`. -/
@[expose] def projSubposet [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)] :
    IncidenceAlgebra R X →ₗ[R] IncidenceAlgebra R X where
  toFun f :=
    { toFun := fun a b ↦ if a ∈ Y ∧ b ∈ Y then f a b else 0
      eq_zero_of_not_le' := fun a b hab ↦ by
        split_ifs <;> [exact f.apply_eq_zero_of_not_le hab; rfl] }
  map_add' f g := by
    ext a b _
    by_cases h : a ∈ Y ∧ b ∈ Y <;> simp [IncidenceAlgebra.add_apply, h]
  map_smul' r f := by
    ext a b _
    by_cases h : a ∈ Y ∧ b ∈ Y <;> simp [constSMul_apply, h]

/-- Entrywise evaluation of `projSubposet`. -/
@[simp, grind =] theorem projSubposet_apply [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f : IncidenceAlgebra R X) (a b : X) :
    projSubposet Y f a b = if a ∈ Y ∧ b ∈ Y then f a b else 0 := rfl

/-- Complementary projection `f ↦ f - f_Y` zeroing entries with both endpoints in `Y : Set X`. -/
@[expose] def complSubposet [Ring R] (Y : Set X) [DecidablePred (· ∈ Y)] :
    IncidenceAlgebra R X →ₗ[R] IncidenceAlgebra R X := LinearMap.id - projSubposet Y

/-- Entrywise evaluation of `complSubposet`. -/
@[simp, grind =] theorem complSubposet_apply [Ring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f : IncidenceAlgebra R X) (a b : X) :
    complSubposet Y f a b = if a ∈ Y ∧ b ∈ Y then 0 else f a b := by
  change f a b - projSubposet Y f a b = _; rw [projSubposet_apply]; split_ifs <;> simp

/-- Direct sum splitting `projSubposet Y f + complSubposet Y f = f`. -/
theorem projSubposet_add_complSubposet [Ring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f : IncidenceAlgebra R X) : projSubposet Y f + complSubposet Y f = f := by
  ext a b _; rw [IncidenceAlgebra.add_apply, projSubposet_apply, complSubposet_apply]
  split_ifs <;> simp

variable (R) in
/-- Submodule of elements of `IncidenceAlgebra R X` supported inside `Y × Y`. -/
@[expose] def subposetSubmodule [Semiring R] (Y : Set X) :
    Submodule R (IncidenceAlgebra R X) where
  carrier := {f | ∀ x y : X, f x y ≠ 0 → x ∈ Y ∧ y ∈ Y}
  zero_mem' _ _ h := (h rfl).elim
  add_mem' {f g} hf hg x y hxy := by
    by_cases hfx : f x y = 0
    · rw [IncidenceAlgebra.add_apply, hfx, zero_add] at hxy; exact hg x y hxy
    · exact hf x y hfx
  smul_mem' r f hf x y hxy := hf x y fun h0 ↦ hxy (by rw [constSMul_apply, h0, smul_zero])

/-- Membership characterization for `subposetSubmodule R Y`. -/
theorem mem_subposetSubmodule_iff [Semiring R] {Y : Set X}
    {f : IncidenceAlgebra R X} :
    f ∈ subposetSubmodule R Y ↔ ∀ x y : X, f x y ≠ 0 → x ∈ Y ∧ y ∈ Y := Iff.rfl

variable (R) in
/-- Complementary submodule of elements of `IncidenceAlgebra R X` vanishing on `Y × Y`. -/
@[expose] def subposetComplSubmodule [Semiring R] (Y : Set X) :
    Submodule R (IncidenceAlgebra R X) where
  carrier := {f | ∀ x ∈ Y, ∀ y ∈ Y, f x y = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' hf hg x hx y hy := by
    rw [IncidenceAlgebra.add_apply, hf x hx y hy, hg x hx y hy, add_zero]
  smul_mem' r f hf x hx y hy := by rw [constSMul_apply, hf x hx y hy, smul_zero]

/-- Membership characterization for `subposetComplSubmodule R Y`. -/
theorem mem_subposetComplSubmodule_iff [Semiring R] {Y : Set X}
    {f : IncidenceAlgebra R X} :
    f ∈ subposetComplSubmodule R Y ↔ ∀ x ∈ Y, ∀ y ∈ Y, f x y = 0 := Iff.rfl

/-- Every projected element `projSubposet Y f` belongs to `subposetSubmodule R Y`. -/
theorem projSubposet_mem_subposetSubmodule [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f : IncidenceAlgebra R X) : projSubposet Y f ∈ subposetSubmodule R Y := by
  intro x y hxy; rw [projSubposet_apply] at hxy
  split_ifs at hxy with h <;> [exact h; exact (hxy rfl).elim]

/-- Every complementary projection `complSubposet Y f` belongs to `subposetComplSubmodule R Y`. -/
theorem complSubposet_mem_subposetComplSubmodule [Ring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f : IncidenceAlgebra R X) : complSubposet Y f ∈ subposetComplSubmodule R Y := by
  intro x hx y hy; rw [complSubposet_apply, ite_eq_left ⟨hx, hy⟩]

/-- `subposetSubmodule R Y` and `subposetComplSubmodule R Y` are complementary submodules. -/
theorem isCompl_subposet_subposetCompl [Ring R] (Y : Set X) :
    IsCompl (subposetSubmodule R Y) (subposetComplSubmodule R Y) := by
  classical
  let _ : DecidablePred (· ∈ Y) := Classical.decPred _
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; constructor
  · rw [eq_bot_iff]; intro f ⟨hY, hYc⟩; rw [Submodule.mem_bot]; ext a b _; by_contra hne
    obtain ⟨ha, hb⟩ := mem_subposetSubmodule_iff.mp hY a b hne
    exact hne (mem_subposetComplSubmodule_iff.mp hYc a ha b hb)
  · rw [eq_top_iff]; intro f _; rw [Submodule.mem_sup]
    exact ⟨projSubposet Y f, projSubposet_mem_subposetSubmodule Y f, complSubposet Y f,
      complSubposet_mem_subposetComplSubmodule Y f, projSubposet_add_complSubposet Y f⟩

section SubposetProducts
variable [LocallyFiniteOrder X]

/-- `subposetSubmodule R Y` is closed under multiplication. -/
theorem mul_mem_subposetSubmodule [Semiring R] {Y : Set X} {f g : IncidenceAlgebra R X}
    (hf : f ∈ subposetSubmodule R Y) (hg : g ∈ subposetSubmodule R Y) :
    f * g ∈ subposetSubmodule R Y := by
  intro a b hab; rw [IncidenceAlgebra.mul_apply] at hab
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
  exact ⟨(hf a c fun h ↦ hc (by rw [h, zero_mul])).1, (hg c b fun h ↦ hc (by rw [h, mul_zero])).2⟩

/-- `I(Y) * I(Y)^c ⊆ I(Y)^c`. -/
theorem mul_mem_subposetCompl_of_mem_left [Semiring R] {Y : Set X} {f g : IncidenceAlgebra R X}
    (hf : f ∈ subposetSubmodule R Y) (hg : g ∈ subposetComplSubmodule R Y) :
    f * g ∈ subposetComplSubmodule R Y := by
  intro a _ b hb; rw [IncidenceAlgebra.mul_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hfac : f a c = 0 <;> [rw [hfac, zero_mul]; rw [hg c (hf a c hfac).2 b hb, mul_zero]]

/-- `I(Y)^c * I(Y) ⊆ I(Y)^c`. -/
theorem mul_mem_subposetCompl_of_mem_right [Semiring R] {Y : Set X} {f g : IncidenceAlgebra R X}
    (hf : f ∈ subposetComplSubmodule R Y) (hg : g ∈ subposetSubmodule R Y) :
    f * g ∈ subposetComplSubmodule R Y := by
  intro a ha b _; rw [IncidenceAlgebra.mul_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hgcb : g c b = 0 <;> [rw [hgcb, mul_zero]; rw [hf a ha c (hg c b hgcb).1, zero_mul]]

section SubposetLie
variable [Ring R] [DecidableEq X]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- `[I(Y), I(Y)^c] ⊆ I(Y)^c`. -/
theorem lie_mem_subposetCompl_of_mem_left {Y : Set X} {f g : IncidenceAlgebra R X}
    (hf : f ∈ subposetSubmodule R Y) (hg : g ∈ subposetComplSubmodule R Y) :
    ⁅f, g⁆ ∈ subposetComplSubmodule R Y := by
  rw [LieRing.of_associative_ring_bracket]
  exact Submodule.sub_mem _ (mul_mem_subposetCompl_of_mem_left hf hg)
    (mul_mem_subposetCompl_of_mem_right hg hf)
end SubposetLie
end SubposetProducts

/-- Zero-extension linear embedding `IncidenceAlgebra R Y →ₗ[R] IncidenceAlgebra R X`. -/
@[expose] def embedSubposet [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)] :
    IncidenceAlgebra R Y →ₗ[R] IncidenceAlgebra R X where
  toFun f :=
    { toFun := fun a b ↦ if h : a ∈ Y ∧ b ∈ Y then f ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
      eq_zero_of_not_le' := fun a b hab ↦ by
        split_ifs with h
        · exact f.apply_eq_zero_of_not_le (a := ⟨a, h.1⟩) (b := ⟨b, h.2⟩) hab
        · rfl }
  map_add' f g := by
    ext a b _
    by_cases h : a ∈ Y ∧ b ∈ Y <;> simp [IncidenceAlgebra.add_apply, h]
  map_smul' r f := by
    ext a b _
    by_cases h : a ∈ Y ∧ b ∈ Y <;> simp [constSMul_apply, h]

/-- Entrywise evaluation of `embedSubposet`. -/
@[simp, grind =] theorem embedSubposet_apply [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f : IncidenceAlgebra R Y) (a b : X) :
    embedSubposet Y f a b = if h : a ∈ Y ∧ b ∈ Y then f ⟨a, h.1⟩ ⟨b, h.2⟩ else 0 := rfl

/-- The image of `embedSubposet Y` lies in `subposetSubmodule R Y`. -/
theorem embedSubposet_mem_subposetSubmodule [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f : IncidenceAlgebra R Y) : embedSubposet Y f ∈ subposetSubmodule R Y := by
  intro a b hab; rw [embedSubposet_apply] at hab
  split_ifs at hab with h <;> [exact h; exact (hab rfl).elim]

/-- Coordinatewise restriction `IncidenceAlgebra R X →ₗ[R] IncidenceAlgebra R Y`. -/
@[expose] def restrictSubposet [Semiring R] (Y : Set X) :
    IncidenceAlgebra R X →ₗ[R] IncidenceAlgebra R Y where
  toFun f :=
    { toFun := fun a b ↦ f a.1 b.1
      eq_zero_of_not_le' := fun a b hab ↦ f.apply_eq_zero_of_not_le (a := a.1) (b := b.1) hab }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entrywise evaluation of `restrictSubposet`. -/
@[simp, grind =] theorem restrictSubposet_apply [Semiring R] (Y : Set X)
    (f : IncidenceAlgebra R X) (a b : Y) : restrictSubposet Y f a b = f a.1 b.1 := rfl

/-- Restricting a zero-extended subposet element recovers the original element. -/
@[simp] theorem restrictSubposet_comp_embedSubposet [Semiring R] (Y : Set X)
    [DecidablePred (· ∈ Y)] :
    (restrictSubposet (R := R) Y).comp (embedSubposet Y) = LinearMap.id := by
  ext f a b _; simp [restrictSubposet_apply, embedSubposet_apply, a.2, b.2]

/-- `projSubposet Y` factors as `embedSubposet Y` composed with `restrictSubposet Y`. -/
theorem projSubposet_eq_embedSubposet_restrictSubposet [Semiring R] (Y : Set X)
    [DecidablePred (· ∈ Y)] (f : IncidenceAlgebra R X) :
    projSubposet Y f = embedSubposet Y (restrictSubposet Y f) := by
  ext a b _; rw [projSubposet_apply, embedSubposet_apply]; split_ifs <;> rfl

/-- Elements of `subposetComplSubmodule R Y` lie in the kernel of `restrictSubposet Y`. -/
theorem restrictSubposet_eq_zero_of_mem_compl [Semiring R] {Y : Set X} {f : IncidenceAlgebra R X}
    (hf : f ∈ subposetComplSubmodule R Y) : restrictSubposet Y f = 0 := by
  ext a b _; exact hf a.1 a.2 b.1 b.2

/-- Restriction of a linear endomorphism `φ` of `IncidenceAlgebra R X` to a subposet `Y : Set X`. -/
@[expose] def restrictEndSubposet [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (φ : Module.End R (IncidenceAlgebra R X)) : Module.End R (IncidenceAlgebra R Y) :=
  (restrictSubposet Y).comp (φ.comp (embedSubposet Y))

/-- Entrywise evaluation of `restrictEndSubposet`. -/
@[simp, grind =] theorem restrictEndSubposet_apply [Semiring R] (Y : Set X)
    [DecidablePred (· ∈ Y)] (φ : Module.End R (IncidenceAlgebra R X))
    (f : IncidenceAlgebra R Y) (a b : Y) :
    restrictEndSubposet Y φ f a b = φ (embedSubposet Y f) a.1 b.1 := rfl

section SubposetEmbedMul
variable [LocallyFiniteOrder X]

/-- `embedSubposet Y` preserves multiplication. -/
theorem embedSubposet_mul [Semiring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f g : IncidenceAlgebra R Y) :
    embedSubposet Y (f * g) = embedSubposet Y f * embedSubposet Y g := by
  ext a b _; rw [embedSubposet_apply, IncidenceAlgebra.mul_apply]; split_ifs with h
  · rw [IncidenceAlgebra.mul_apply]
    let e : Y ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : (Finset.Icc (⟨a, h.1⟩ : Y) ⟨b, h.2⟩).map e = (Finset.Icc a b).filter (· ∈ Y) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, Finset.mem_filter, e]
      exact ⟨fun ⟨⟨_, hw⟩, ⟨h1, h2⟩, rfl⟩ ↦ ⟨⟨h1, h2⟩, hw⟩,
        fun ⟨⟨h1, h2⟩, hz⟩ ↦ ⟨⟨z, hz⟩, ⟨h1, h2⟩, rfl⟩⟩
    calc ∑ c ∈ Finset.Icc (⟨a, h.1⟩ : Y) ⟨b, h.2⟩, f ⟨a, h.1⟩ c * g c ⟨b, h.2⟩
        = ∑ c ∈ Finset.Icc (⟨a, h.1⟩ : Y) ⟨b, h.2⟩,
            embedSubposet Y f a (e c) * embedSubposet Y g (e c) b :=
          Finset.sum_congr rfl fun c _ ↦ by simp [embedSubposet_apply, h.1, h.2, c.2, e]
      _ = ∑ c ∈ (Finset.Icc (⟨a, h.1⟩ : Y) ⟨b, h.2⟩).map e,
            embedSubposet Y f a c * embedSubposet Y g c b :=
          (Finset.sum_map (Finset.Icc (⟨a, h.1⟩ : Y) ⟨b, h.2⟩) e
            (fun c ↦ embedSubposet Y f a c * embedSubposet Y g c b)).symm
      _ = ∑ c ∈ (Finset.Icc a b).filter (· ∈ Y),
            embedSubposet Y f a c * embedSubposet Y g c b := by rw [hsub]
      _ = ∑ c ∈ Finset.Icc a b, embedSubposet Y f a c * embedSubposet Y g c b :=
          Finset.sum_subset (Finset.filter_subset _ _) fun c hc hcf ↦ by
            have hcY : c ∉ Y := fun hcY ↦ hcf (Finset.mem_filter.mpr ⟨hc, hcY⟩)
            simp [embedSubposet_apply, hcY]
  · symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [embedSubposet_apply, embedSubposet_apply]
    rcases not_and_or.mp h with ha | hb
    · simp [ha]
    · simp [hb]

section SubposetEmbedLie
variable [DecidableEq X]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- `embedSubposet Y` preserves Lie brackets. -/
theorem embedSubposet_lie [Ring R] (Y : Set X) [DecidablePred (· ∈ Y)]
    (f g : IncidenceAlgebra R Y) :
    embedSubposet Y ⁅f, g⁆ = ⁅embedSubposet Y f, embedSubposet Y g⁆ := by
  rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
    map_sub, embedSubposet_mul, embedSubposet_mul]

/-- Restricting a Lie `δ`-derivation of `IncidenceAlgebra R X` to any subposet `Y : Set X` yields
a Lie `δ`-derivation of `IncidenceAlgebra R Y`. -/
theorem IsDeltaDerivation.restrictEndSubposet [CommRing R]
    (Y : Set X) [DecidablePred (· ∈ Y)] {δ : R} {φ : Module.End R (IncidenceAlgebra R X)}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    LieAlgebra.IsDeltaDerivation δ (restrictEndSubposet Y φ) := by
  intro f g
  have hterm : ∀ (u : IncidenceAlgebra R Y) (v : IncidenceAlgebra R X),
      restrictSubposet Y ⁅v, embedSubposet Y u⁆ = ⁅restrictSubposet Y v, u⁆ := by
    intro u v
    have hsplit : v = embedSubposet Y (restrictSubposet Y v) + complSubposet Y v := by
      rw [← projSubposet_eq_embedSubposet_restrictSubposet, projSubposet_add_complSubposet]
    have hlie_compl : ⁅complSubposet Y v, embedSubposet Y u⁆ ∈ subposetComplSubmodule R Y := by
      rw [← lie_skew]
      exact Submodule.neg_mem _ (lie_mem_subposetCompl_of_mem_left
        (embedSubposet_mem_subposetSubmodule Y u) (complSubposet_mem_subposetComplSubmodule Y v))
    conv_lhs => rw [hsplit, add_lie, map_add]
    rw [restrictSubposet_eq_zero_of_mem_compl hlie_compl, add_zero, ← embedSubposet_lie]
    exact DFunLike.congr_fun (restrictSubposet_comp_embedSubposet Y) _
  have hterm_r : ∀ (u : IncidenceAlgebra R Y) (v : IncidenceAlgebra R X),
      restrictSubposet Y ⁅embedSubposet Y u, v⁆ = ⁅u, restrictSubposet Y v⁆ :=
    fun u v ↦ by rw [← lie_skew, map_neg, hterm, lie_skew]
  change restrictSubposet Y (φ (embedSubposet Y ⁅f, g⁆)) =
    δ • (⁅restrictSubposet Y (φ (embedSubposet Y f)), g⁆ +
      ⁅f, restrictSubposet Y (φ (embedSubposet Y g))⁆)
  rw [embedSubposet_lie, hφ (embedSubposet Y f) (embedSubposet Y g), map_smul, map_add,
    hterm g (φ (embedSubposet Y f)), hterm_r f (φ (embedSubposet Y g))]
end SubposetEmbedLie
end SubposetEmbedMul
end SubposetDecomposition
end IncidenceAlgebra

namespace OrderIso
section IncidenceLieTransport
variable {R X Y : Type*} [CommRing R]
  [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
  [PartialOrder Y] [LocallyFiniteOrder Y] [DecidableEq Y]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- An order isomorphism `e : X ≃o Y` induces a Lie `R`-algebra equivalence
`IncidenceAlgebra R X ≃ₗ⁅R⁆ IncidenceAlgebra R Y`. -/
@[expose] def incidenceLieEquiv (e : X ≃o Y) :
    IncidenceAlgebra R X ≃ₗ⁅R⁆ IncidenceAlgebra R Y :=
  (_root_.IncidenceAlgebra.mapOrderIso e).toLieEquiv

/-- Forward evaluation of `OrderIso.incidenceLieEquiv`. -/
@[simp, grind =] theorem incidenceLieEquiv_apply (e : X ≃o Y) (f : IncidenceAlgebra R X)
    (a b : Y) : incidenceLieEquiv e f a b = f (e.symm a) (e.symm b) := rfl

/-- Inverse evaluation of `OrderIso.incidenceLieEquiv`. -/
@[simp, grind =] theorem incidenceLieEquiv_symm_apply (e : X ≃o Y) (g : IncidenceAlgebra R Y)
    (a b : X) : (incidenceLieEquiv (R := R) e).symm g a b = g (e a) (e b) := rfl
end IncidenceLieTransport
end OrderIso

/-! ### 5. $\frac{1}{2}$-derivations on finite linear orders (chains) -/

namespace IncidenceAlgebra

open _root_.IncidenceAlgebra

section HalfDerivLinearOrder
variable {R : Type*} [CommRing R]
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma two_mul_eq_zero_imp [Invertible (2 : R)] {r : R} (h : 2 * r = 0) : r = 0 := by
  simpa [← mul_assoc] using congr_arg (⅟(2 : R) * ·) h

private lemma halfDeriv_eq_add [Invertible (2 : R)] {X : Type*}
    [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    (f g : IncidenceAlgebra R X) (a b : X) :
    2 * φ ⁅f, g⁆ a b = ⁅φ f, g⁆ a b + ⁅f, φ g⁆ a b := by
  have h := congr_arg (fun h : IncidenceAlgebra R X ↦ 2 * h a b) (hφ f g)
  simp only [constSMul_apply, smul_eq_mul, IncidenceAlgebra.add_apply] at h
  rw [← mul_assoc, mul_invOf_self, one_mul] at h; exact h

private lemma lie_apply_diagUnit_entry {X : Type*} [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] (f : IncidenceAlgebra R X) (x a b : X) :
    ⁅f, (diagUnit R x : IncidenceAlgebra R X)⁆ a b =
      (if b = x then f a b else 0) - (if a = x then f a b else 0) := by
  rw [← lie_skew, IncidenceAlgebra.neg_apply, lie_diagUnit_apply_entry]; ring

private lemma lie_apply_matrixUnit_entry {X : Type*} [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] [DecidableLE X] (f : IncidenceAlgebra R X) {u v : X} (huv : u ≤ v) (a b : X) :
    ⁅f, (matrixUnit R u v : IncidenceAlgebra R X)⁆ a b =
      (if b = v ∧ a ≤ u ∧ u ≤ v then f a u else 0) -
        (if a = u ∧ u ≤ v ∧ v ≤ b then f v b else 0) := by
  rw [← lie_skew, IncidenceAlgebra.neg_apply, lie_matrixUnit_apply_entry huv]; ring

private lemma halfDeriv_diag_diag_off [Invertible (2 : R)] {X : Type*}
    [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {x y : X} (a b : X) :
    (if b = y then φ (diagUnit R x) a b else 0) - (if a = y then φ (diagUnit R x) a b else 0) +
      ((if a = x then φ (diagUnit R y) a b else 0) -
        (if b = x then φ (diagUnit R y) a b else 0)) = 0 := by
  have h := halfDeriv_eq_add hφ (diagUnit R x) (diagUnit R y) a b
  rw [lie_diagUnit_diagUnit, map_zero, IncidenceAlgebra.zero_apply, mul_zero,
    lie_apply_diagUnit_entry, lie_diagUnit_apply_entry] at h; exact h.symm

private lemma halfDeriv_diag_diag_lt [Invertible (2 : R)] {X : Type*}
    [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {u v : X} (huv : u < v) : φ (diagUnit R u) u v = -φ (diagUnit R v) u v := by
  have h := halfDeriv_diag_diag_off hφ (x := u) (y := v) u v
  simp [huv.ne, huv.ne'] at h; linear_combination h

private lemma halfDeriv_diag_off_of_ne [Invertible (2 : R)] {X : Type*}
    [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {x u v : X} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u < v) : φ (diagUnit R x) u v = 0 := by
  simpa [hxu.symm, hxv.symm, huv.ne'] using halfDeriv_diag_diag_off hφ (x := x) (y := u) u v

private lemma halfDeriv_matrixUnit_eq_of_lt [Invertible (2 : R)] {X : Type*}
    [LinearOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {u v : X} (huv : u < v) :
    φ (matrixUnit R u v) u v = φ (diagUnit R u) u u - φ (diagUnit R u) v v ∧
    φ (matrixUnit R u v) u v = φ (diagUnit R v) v v - φ (diagUnit R v) u u := by
  have hlu : ⁅(diagUnit R u : IncidenceAlgebra R X), (matrixUnit R u v : IncidenceAlgebra R X)⁆ =
      matrixUnit R u v := by rw [lie_diagUnit_matrixUnit]; simp [huv.ne']
  have hlv : ⁅(diagUnit R v : IncidenceAlgebra R X), (matrixUnit R u v : IncidenceAlgebra R X)⁆ =
      -matrixUnit R u v := by rw [lie_diagUnit_matrixUnit]; simp [huv.ne']
  have hu : 2 * φ (matrixUnit R u v) u v =
      (φ (diagUnit R u) u u - φ (diagUnit R u) v v) + φ (matrixUnit R u v) u v := by
    have h := halfDeriv_eq_add hφ (diagUnit R u) (matrixUnit R u v) u v
    rw [hlu, lie_apply_matrixUnit_entry _ huv.le, lie_diagUnit_apply_entry] at h
    simpa [huv.le, huv.ne'] using h
  have hv : -(2 * φ (matrixUnit R u v) u v) =
      (φ (diagUnit R v) u u - φ (diagUnit R v) v v) + -φ (matrixUnit R u v) u v := by
    have h := halfDeriv_eq_add hφ (diagUnit R v) (matrixUnit R u v) u v
    rw [hlv, map_neg, IncidenceAlgebra.neg_apply, lie_apply_matrixUnit_entry _ huv.le,
      lie_diagUnit_apply_entry] at h
    simpa [huv.le, huv.ne] using h
  exact ⟨by linear_combination hu, by linear_combination -hv⟩

private lemma halfDeriv_diag_matrixUnit_zero [Invertible (2 : R)] {X : Type*}
    [LinearOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {x u v : X} (huv : u < v) (hxu : x ≠ u) (hxv : x ≠ v) (p q : X) :
    (if q = v ∧ p ≤ u ∧ u ≤ v then φ (diagUnit R x) p u else 0) -
      (if p = u ∧ u ≤ v ∧ v ≤ q then φ (diagUnit R x) v q else 0) +
      ((if p = x then φ (matrixUnit R u v) p q else 0) -
        (if q = x then φ (matrixUnit R u v) p q else 0)) = 0 := by
  have h0 : ⁅(diagUnit R x : IncidenceAlgebra R X), (matrixUnit R u v : IncidenceAlgebra R X)⁆ =
      0 := by
    rw [lie_diagUnit_matrixUnit]; simp [hxu, hxv.symm]
  have h := halfDeriv_eq_add hφ (diagUnit R x) (matrixUnit R u v) p q
  rw [h0, map_zero, IncidenceAlgebra.zero_apply, mul_zero, lie_apply_matrixUnit_entry _ huv.le,
    lie_diagUnit_apply_entry] at h
  exact h.symm

private structure HalfDerivChain3 {X : Type*} [LinearOrder X] [DecidableEq X]
    (φ : Module.End R (IncidenceAlgebra R X)) (a b c : X) : Prop where
  diag_a_ab : φ (diagUnit R a) a b = 0
  diag_b_ab : φ (diagUnit R b) a b = 0
  diag_b_bc : φ (diagUnit R b) b c = 0
  diag_c_bc : φ (diagUnit R c) b c = 0
  mat_ab_ac : φ (matrixUnit R a b) a c = 0
  mat_ab_bc : φ (matrixUnit R a b) b c = 0
  mat_bc_ab : φ (matrixUnit R b c) a b = 0
  mat_bc_ac : φ (matrixUnit R b c) a c = 0
  mat_ac_ab : φ (matrixUnit R a c) a b = 0
  mat_ac_bc : φ (matrixUnit R a c) b c = 0
  eig_ab_bc : φ (matrixUnit R a b) a b = φ (matrixUnit R b c) b c
  eig_ab_ac : φ (matrixUnit R a b) a b = φ (matrixUnit R a c) a c

private lemma halfDeriv_chain3 [Invertible (2 : R)] {X : Type*}
    [LinearOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {a b c : X} (hab : a < b) (hbc : b < c) : HalfDerivChain3 φ a b c := by
  have hac : a < c := hab.trans hbc
  have hc_bc : φ (matrixUnit R a b) b c = 0 := by
    simpa [hab.le, hbc.le, hab.ne', hbc.ne, hab.not_ge] using
      halfDeriv_diag_matrixUnit_zero hφ hab hac.ne' hbc.ne' b c
  have ha_ab : φ (matrixUnit R b c) a b = 0 := by
    simpa [hbc.le, hab.le, hab.ne, hab.ne', hbc.ne, hbc.not_ge] using
      halfDeriv_diag_matrixUnit_zero hφ hbc hab.ne hac.ne a b
  have hb_ab : φ (matrixUnit R a c) a b = 0 := by
    simpa [hac.le, hab.ne, hbc.ne, hbc.not_ge] using
      halfDeriv_diag_matrixUnit_zero hφ hac hab.ne' hbc.ne a b
  have hb_bc : φ (matrixUnit R a c) b c = 0 := by
    simpa [hac.le, hab.ne', hbc.ne', hab.not_ge] using
      halfDeriv_diag_matrixUnit_zero hφ hac hab.ne' hbc.ne b c
  have hc_ab : φ (diagUnit R c) a a - φ (diagUnit R c) b b = 0 := by
    simpa [hab.le, hac.ne, hbc.ne] using
      halfDeriv_diag_matrixUnit_zero hφ hab hac.ne' hbc.ne' a b
  have ha_bc : φ (diagUnit R a) b b - φ (diagUnit R a) c c = 0 := by
    simpa [hbc.le, hab.ne', hac.ne'] using
      halfDeriv_diag_matrixUnit_zero hφ hbc hab.ne hac.ne b c
  obtain ⟨hab_u, _⟩ := halfDeriv_matrixUnit_eq_of_lt hφ hab
  obtain ⟨_, hbc_v⟩ := halfDeriv_matrixUnit_eq_of_lt hφ hbc
  obtain ⟨hac_u, hac_v⟩ := halfDeriv_matrixUnit_eq_of_lt hφ hac
  have h_eq_ab_ac : φ (matrixUnit R a b) a b = φ (matrixUnit R a c) a c := by
    linear_combination hab_u - hac_u - ha_bc
  have h_eq_bc_ac : φ (matrixUnit R b c) b c = φ (matrixUnit R a c) a c := by
    linear_combination hbc_v - hac_v + hc_ab
  have ha_ac : φ (diagUnit R a) a b + φ (matrixUnit R b c) a c = 0 := by
    simpa [hbc.le, hab.le, hab.ne, hac.ne'] using
      halfDeriv_diag_matrixUnit_zero hφ hbc hab.ne hac.ne a c
  have h_da_db_ab := halfDeriv_diag_diag_lt hφ hab
  have hb_12_ac : 2 * φ (matrixUnit R b c) a c = φ (diagUnit R b) a b := by
    have h := halfDeriv_eq_add hφ (diagUnit R b) (matrixUnit R b c) a c
    rw [show ⁅(diagUnit R b : IncidenceAlgebra R X), (matrixUnit R b c : IncidenceAlgebra R X)⁆ =
        matrixUnit R b c by rw [lie_diagUnit_matrixUnit]; simp [hbc.ne'],
      lie_apply_matrixUnit_entry _ hbc.le, lie_diagUnit_apply_entry] at h
    simpa [hbc.le, hab.le, hab.ne, hbc.ne'] using h
  have h_ubc_ac : φ (matrixUnit R b c) a c = 0 := by
    linear_combination -ha_ac + h_da_db_ab + hb_12_ac
  have h_db_ab : φ (diagUnit R b) a b = 0 := by linear_combination 2 * h_ubc_ac - hb_12_ac
  have h_da_ab : φ (diagUnit R a) a b = 0 := by linear_combination h_da_db_ab - h_db_ab
  have hc_ac : -φ (diagUnit R c) b c + -φ (matrixUnit R a b) a c = 0 := by
    simpa [hab.le, hbc.le, hac.ne, hbc.ne'] using
      halfDeriv_diag_matrixUnit_zero hφ hab hac.ne' hbc.ne' a c
  have h_db_dc_bc := halfDeriv_diag_diag_lt hφ hbc
  have hb_01_ac : 2 * φ (matrixUnit R a b) a c = φ (diagUnit R b) b c := by
    have h := halfDeriv_eq_add hφ (diagUnit R b) (matrixUnit R a b) a c
    rw [show ⁅(diagUnit R b : IncidenceAlgebra R X), (matrixUnit R a b : IncidenceAlgebra R X)⁆ =
        -matrixUnit R a b by rw [lie_diagUnit_matrixUnit]; simp [hab.ne'],
      map_neg, IncidenceAlgebra.neg_apply, lie_apply_matrixUnit_entry _ hab.le,
      lie_diagUnit_apply_entry] at h
    simpa [hab.le, hbc.le, hab.ne, hbc.ne'] using h
  have h_uab_ac : φ (matrixUnit R a b) a c = 0 := by
    linear_combination hc_ac + h_db_dc_bc + hb_01_ac
  have h_db_bc : φ (diagUnit R b) b c = 0 := by linear_combination 2 * h_uab_ac - hb_01_ac
  have h_dc_bc : φ (diagUnit R c) b c = 0 := by linear_combination h_db_dc_bc - h_db_bc
  exact ⟨h_da_ab, h_db_ab, h_db_bc, h_dc_bc, h_uab_ac, hc_bc, ha_ab, h_ubc_ac,
    hb_ab, hb_bc, h_eq_ab_ac.trans h_eq_bc_ac.symm, h_eq_ab_ac⟩

private lemma halfDeriv_matrixUnit_apply_diag [Invertible (2 : R)] {X : Type*}
    [LinearOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {u v : X} (huv : u < v) (a : X) : φ (matrixUnit R u v) a a = 0 := by
  have heq := halfDeriv_eq_add hφ (diagUnit R u) (matrixUnit R u v) a a
  rw [show ⁅(diagUnit R u : IncidenceAlgebra R X), (matrixUnit R u v : IncidenceAlgebra R X)⁆ =
      matrixUnit R u v by rw [lie_diagUnit_matrixUnit]; simp [huv.ne'],
    lie_apply_matrixUnit_entry _ huv.le, lie_diagUnit_apply_entry] at heq
  have h1 : ¬ (a = v ∧ a ≤ u ∧ u ≤ v) := fun ⟨h1, h2, _⟩ ↦ huv.not_ge (h1 ▸ h2)
  have h2 : ¬ (a = u ∧ u ≤ v ∧ v ≤ a) := fun ⟨h1, _, h2⟩ ↦ huv.not_ge (h1 ▸ h2)
  simp only [h1, h2, ↓reduceIte, sub_self, zero_add] at heq
  exact two_mul_eq_zero_imp heq

section LinearOrderChain
variable {X : Type*} [LinearOrder X] [LocallyFiniteOrder X] [DecidableEq X]
variable [Invertible (2 : R)]

/-- For any `⅟2`-derivation `φ` of `IncidenceAlgebra R X` on a locally finite linear order `X`,
`φ (diagUnit R x) u v = 0` for all `u < v` unless `u` is minimal, `v` is maximal, and
`x = u ∨ x = v`. -/
theorem halfDeriv_linearOrder_diag_apply_lt_eq_zero {φ : Module.End R (IncidenceAlgebra R X)}
    (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ) {x u v : X} (huv : u < v)
    (hnot : ¬ (IsMin u ∧ IsMax v ∧ (x = u ∨ x = v))) : φ (diagUnit R x) u v = 0 := by
  by_cases hxu : x = u
  · subst hxu; by_cases hmin : IsMin x
    · have hnm : ¬ IsMax v := fun hmax ↦ hnot ⟨hmin, hmax, Or.inl rfl⟩
      rw [isMax_iff_forall_not_lt] at hnm; push Not at hnm
      obtain ⟨w, hvw⟩ := hnm; exact (halfDeriv_chain3 hφ huv hvw).diag_a_ab
    · rw [isMin_iff_forall_not_lt] at hmin; push Not at hmin
      obtain ⟨t, htx⟩ := hmin; exact (halfDeriv_chain3 hφ htx huv).diag_b_bc
  · by_cases hxv : x = v
    · subst hxv; by_cases hmin : IsMin u
      · have hnm : ¬ IsMax x := fun hmax ↦ hnot ⟨hmin, hmax, Or.inr rfl⟩
        rw [isMax_iff_forall_not_lt] at hnm; push Not at hnm
        obtain ⟨w, hxw⟩ := hnm; exact (halfDeriv_chain3 hφ huv hxw).diag_b_ab
      · rw [isMin_iff_forall_not_lt] at hmin; push Not at hmin
        obtain ⟨t, htu⟩ := hmin; exact (halfDeriv_chain3 hφ htu huv).diag_c_bc
    · exact halfDeriv_diag_off_of_ne hφ hxu hxv huv

/-- On a locally finite linear order `X`, for any `x < y` (in particular, when `x` is minimal and
`y` is maximal), `φ (diagUnit R x) x y = -φ (diagUnit R y) x y`. -/
theorem halfDeriv_linearOrder_diag_min_max_neg {φ : Module.End R (IncidenceAlgebra R X)}
    (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ) {x y : X} (hxy : x < y) :
    φ (diagUnit R x) x y = -φ (diagUnit R y) x y := halfDeriv_diag_diag_lt hφ hxy

/-- For any `⅟2`-derivation `φ` of `IncidenceAlgebra R X` on a locally finite linear order `X`,
`φ (matrixUnit R u v)` vanishes at every entry `(a, b) ≠ (u, v)` whenever `u < v`. -/
theorem halfDeriv_linearOrder_matrixUnit_apply_eq_zero_of_ne
    {φ : Module.End R (IncidenceAlgebra R X)} (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {u v a b : X} (huv : u < v) (hne : (a, b) ≠ (u, v)) : φ (matrixUnit R u v) a b = 0 := by
  by_cases hab : a ≤ b
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact halfDeriv_matrixUnit_apply_diag hφ huv a
    · by_cases ha_u : a = u
      · subst ha_u; rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext rfl h)) with hlt' | hgt'
        · exact (halfDeriv_chain3 hφ hlt hlt').mat_ac_ab
        · exact (halfDeriv_chain3 hφ huv hgt').mat_ab_ac
      · by_cases hb_v : b = v
        · subst hb_v; rcases lt_or_gt_of_ne ha_u with hlt' | hgt'
          · exact (halfDeriv_chain3 hφ hlt' huv).mat_bc_ac
          · exact (halfDeriv_chain3 hφ hgt' hlt).mat_ac_bc
        · by_cases ha_v : a = v
          · subst ha_v; exact (halfDeriv_chain3 hφ huv hlt).mat_ab_bc
          · by_cases hb_u : b = u
            · subst hb_u; exact (halfDeriv_chain3 hφ hlt huv).mat_bc_ab
            · have heq := halfDeriv_eq_add hφ (diagUnit R u) (matrixUnit R u v) a b
              rw [show ⁅(diagUnit R u : IncidenceAlgebra R X),
                  (matrixUnit R u v : IncidenceAlgebra R X)⁆ =
                  matrixUnit R u v by rw [lie_diagUnit_matrixUnit]; simp [huv.ne'],
                lie_apply_matrixUnit_entry _ huv.le, lie_diagUnit_apply_entry] at heq
              simp only [hb_v, ha_u, hb_u, false_and, ↓reduceIte, sub_self, add_zero] at heq
              exact two_mul_eq_zero_imp heq
  · exact (φ (matrixUnit R u v)).apply_eq_zero_of_not_le hab

/-- On a locally finite linear order `X`, for every `u < v`,
`φ (matrixUnit R u v) = (φ (diagUnit R u) u u - φ (diagUnit R u) v v) • matrixUnit R u v`. -/
theorem halfDeriv_linearOrder_matrixUnit_eq_smul_left {φ : Module.End R (IncidenceAlgebra R X)}
    (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ) {u v : X} (huv : u < v) :
    φ (matrixUnit R u v) =
      (φ (diagUnit R u) u u - φ (diagUnit R u) v v) • matrixUnit R u v := by
  ext a b _; rw [constSMul_apply, matrixUnit_apply, smul_eq_mul]
  by_cases h : a = u ∧ b = v
  · rcases h with ⟨rfl, rfl⟩; simp [huv.le, (halfDeriv_matrixUnit_eq_of_lt hφ huv).1]
  · rw [halfDeriv_linearOrder_matrixUnit_apply_eq_zero_of_ne hφ huv
      (fun heq ↦ h ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩)]
    split_ifs with h1 <;> [exact (h ⟨h1.1, h1.2.1⟩).elim; simp]

/-- On a locally finite linear order `X`, for every `u < v`,
`φ (matrixUnit R u v) = (φ (diagUnit R v) v v - φ (diagUnit R v) u u) • matrixUnit R u v`. -/
theorem halfDeriv_linearOrder_matrixUnit_eq_smul_right {φ : Module.End R (IncidenceAlgebra R X)}
    (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ) {u v : X} (huv : u < v) :
    φ (matrixUnit R u v) =
      (φ (diagUnit R v) v v - φ (diagUnit R v) u u) • matrixUnit R u v := by
  ext a b _; rw [constSMul_apply, matrixUnit_apply, smul_eq_mul]
  by_cases h : a = u ∧ b = v
  · rcases h with ⟨rfl, rfl⟩; simp [huv.le, (halfDeriv_matrixUnit_eq_of_lt hφ huv).2]
  · rw [halfDeriv_linearOrder_matrixUnit_apply_eq_zero_of_ne hφ huv
      (fun heq ↦ h ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩)]
    split_ifs with h1 <;> [exact (h ⟨h1.1, h1.2.1⟩).elim; simp]

/-- On a locally finite linear order `X`, the eigenvalue `φ (matrixUnit R x y) x y` is independent
of the pair `x < y`. -/
theorem halfDeriv_linearOrder_const_on_lt {φ : Module.End R (IncidenceAlgebra R X)}
    (hφ : LieAlgebra.IsDeltaDerivation (⅟(2 : R)) φ)
    {x y u v : X} (hxy : x < y) (huv : u < v) :
    φ (matrixUnit R x y) x y = φ (matrixUnit R u v) u v := by
  have hsame_left : ∀ {a b c : X}, a < b → a < c →
      φ (matrixUnit R a b) a b = φ (matrixUnit R a c) a c := by
    intro a b c hab hac; rcases lt_trichotomy b c with hbc | rfl | hcb
    · exact (halfDeriv_chain3 hφ hab hbc).eig_ab_ac
    · rfl
    · exact (halfDeriv_chain3 hφ hac hcb).eig_ab_ac.symm
  have hsame_right : ∀ {a b c : X}, a < c → b < c →
      φ (matrixUnit R a c) a c = φ (matrixUnit R b c) b c := by
    intro a b c hac hbc; rcases lt_trichotomy a b with hab | rfl | hba
    · have hc := halfDeriv_chain3 hφ hab hbc
      exact hc.eig_ab_ac.symm.trans hc.eig_ab_bc
    · rfl
    · have hc := halfDeriv_chain3 hφ hba hac
      exact (hc.eig_ab_ac.symm.trans hc.eig_ab_bc).symm
  rcases lt_trichotomy x u with hxu | rfl | hux
  · exact (hsame_left hxy (hxu.trans huv)).trans (hsame_right (hxu.trans huv) huv)
  · exact hsame_left hxy huv
  · exact (hsame_right hxy (hux.trans hxy)).trans (hsame_left (hux.trans hxy) huv)
end LinearOrderChain
end HalfDerivLinearOrder

section FieldHalfDeriv
variable {K X : Type*} [Field K] [CharZero K]
  [LinearOrder X] [LocallyFiniteOrder X] [DecidableEq X]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Field specialization of `halfDeriv_linearOrder_const_on_lt` for `2⁻¹ : K` in characteristic
zero. -/
theorem halfDeriv_linearOrder_const_on_lt_field {φ : Module.End K (IncidenceAlgebra K X)}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ)
    {x y u v : X} (hxy : x < y) (huv : u < v) :
    φ (matrixUnit K x y) x y = φ (matrixUnit K u v) u v := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  have hinv : (⅟(2 : K)) = (2 : K)⁻¹ := invOf_eq_inv (2 : K)
  exact halfDeriv_linearOrder_const_on_lt (hinv.symm ▸ hφ) hxy huv
end FieldHalfDeriv

/-! ### 6. Concrete nontrivial example on `Fin 3` over `ℚ` -/

section ConcreteExample
attribute [local instance 100] LieRing.ofAssociativeRing

/- Concrete nontrivial example on `IncidenceAlgebra ℚ (Fin 3)` verifying the derived ideal,
center, and center of the derived ideal. -/
example :
    ((matrixUnit ℚ (0 : Fin 3) 1 : IncidenceAlgebra ℚ (Fin 3)) ∈
        LieAlgebra.derivedSeries ℚ (IncidenceAlgebra ℚ (Fin 3)) 1 ∧
      (matrixUnit ℚ (0 : Fin 3) 1 : IncidenceAlgebra ℚ (Fin 3)) ≠ 0) ∧
    (LieAlgebra.center ℚ (IncidenceAlgebra ℚ (Fin 3))).toSubmodule =
      Submodule.span ℚ {(1 : IncidenceAlgebra ℚ (Fin 3))} ∧
    ((∀ g ∈ LieAlgebra.derivedSeries ℚ (IncidenceAlgebra ℚ (Fin 3)) 1,
        ⁅(matrixUnit ℚ (0 : Fin 3) 2 : IncidenceAlgebra ℚ (Fin 3)), g⁆ = 0) ∧
      ¬ ∀ g ∈ LieAlgebra.derivedSeries ℚ (IncidenceAlgebra ℚ (Fin 3)) 1,
        ⁅(matrixUnit ℚ (0 : Fin 3) 1 : IncidenceAlgebra ℚ (Fin 3)), g⁆ = 0) := by
  have h01_mem : (matrixUnit ℚ (0 : Fin 3) 1 : IncidenceAlgebra ℚ (Fin 3)) ∈
      LieAlgebra.derivedSeries ℚ (IncidenceAlgebra ℚ (Fin 3)) 1 := by
    rw [mem_derivedSeries_one_iff]; intro x; fin_cases x <;> simp [matrixUnit_apply]
  have h01_ne : (matrixUnit ℚ (0 : Fin 3) 1 : IncidenceAlgebra ℚ (Fin 3)) ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun f : IncidenceAlgebra ℚ (Fin 3) ↦ f 0 1) h
    simp [matrixUnit_apply] at hval
  have hconn : (SimpleGraph.hasse (Fin 3)).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by decide)
  have h02_mem : (matrixUnit ℚ (0 : Fin 3) 2 : IncidenceAlgebra ℚ (Fin 3)) ∈
      LieAlgebra.derivedSeries ℚ (IncidenceAlgebra ℚ (Fin 3)) 1 := by
    rw [mem_derivedSeries_one_iff]; intro x; fin_cases x <;> simp [matrixUnit_apply]
  have h02_cent : ∀ g ∈ LieAlgebra.derivedSeries ℚ (IncidenceAlgebra ℚ (Fin 3)) 1,
      ⁅(matrixUnit ℚ (0 : Fin 3) 2 : IncidenceAlgebra ℚ (Fin 3)), g⁆ = 0 := by
    rw [mem_center_derivedSeries_one_iff h02_mem]; intro x y hxy; rw [matrixUnit_apply] at hxy
    split_ifs at hxy with h
    · rcases h with ⟨rfl, rfl, -⟩
      exact ⟨fun z _ ↦ Fin.zero_le z, fun z _ ↦ Fin.le_last z, by decide⟩
    · exact (hxy rfl).elim
  have h01_not_cent : ¬ ∀ g ∈ LieAlgebra.derivedSeries ℚ (IncidenceAlgebra ℚ (Fin 3)) 1,
      ⁅(matrixUnit ℚ (0 : Fin 3) 1 : IncidenceAlgebra ℚ (Fin 3)), g⁆ = 0 := by
    rw [mem_center_derivedSeries_one_iff h01_mem]; intro h
    exact absurd ((h 0 1 (by simp [matrixUnit_apply])).2.1 (by decide : (1 : Fin 3) ≤ 2))
      (by decide)
  exact ⟨⟨h01_mem, h01_ne⟩, center_eq_span_one_of_connected hconn, ⟨h02_cent, h01_not_cent⟩⟩
end ConcreteExample

end IncidenceAlgebra

end PaperLib
