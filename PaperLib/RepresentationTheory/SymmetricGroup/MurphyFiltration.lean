/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.BitableauOrder
public import PaperLib.LinearAlgebra.BilinearForm.GramBasis
public import PaperLib.RepresentationTheory.SymmetricGroup.MurphyBasis
public import PaperLib.RepresentationTheory.SymmetricGroup.MurphyElements
public import PaperLib.RepresentationTheory.SymmetricGroup.SpechtLeftIdeal
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.JordanHolder
public import Mathlib.RingTheory.SimpleModule.Basic

import PaperLib.RepresentationTheory.SymmetricGroup.IntegralSpecht
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Murphy Span Filtrations and Specht Subquotients

This module develops the row and column Murphy span filtrations of the symmetric group algebra
`MonoidAlgebra R (Equiv.Perm (Fin n))` over an arbitrary commutative ring `R`, establishes their
triangular orthogonal duality and left-ideal invariance, constructs explicit left `R[S_n]`-module
isomorphisms identifying the column-Murphy subquotients with Specht modules, and packages the
column-Murphy filtration as a composition series over any field of characteristic zero.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdRowGe`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdRowGt`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdColLe`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdColLt`:
  standard row and column Murphy spans over `R`.
* `PaperLib.RepresentationTheory.SymmetricGroup.murphyAllRowGe`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyAllRowGt`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyAllColLe`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyAllColLt`:
  half-standard row and column Murphy spans over `R`.
* `PaperLib.RepresentationTheory.SymmetricGroup.murphyRowGeIdeal`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyRowGtIdeal`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyColLeIdeal`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyColLtIdeal`:
  the four Murphy spans packaged as left ideals of `R[Perm (Fin n)]`.
* `PaperLib.RepresentationTheory.SymmetricGroup.stdTableauEnum`:
  the unique order isomorphism enumerating all standard `n`-tableaux.
* `PaperLib.RepresentationTheory.SymmetricGroup.murphyRowFilt`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyColFilt`:
  the antitone row-Murphy and monotone column-Murphy filtrations by left ideals.
* `PaperLib.RepresentationTheory.SymmetricGroup.murphyColSubquotEquivLeftIdeal`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyColSubquotEquivSpecht`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyColFiltSubquotEquivSpecht`:
  left `R[S_n]`-module isomorphisms from column-Murphy subquotients to Specht modules.
* `PaperLib.RepresentationTheory.SymmetricGroup.murphyColCompositionSeries`:
  the column-Murphy filtration packaged as a `CompositionSeries` over any characteristic-zero
  field `K`.

## Main results

* `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdRowGe_eq_groupDotOrth_murphyStdColLt`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdRowGt_eq_groupDotOrth_murphyStdColLe`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdColLt_eq_groupDotOrth_murphyStdRowGe`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyStdColLe_eq_groupDotOrth_murphyStdRowGt`:
  triangular orthogonal duality between standard row and column Murphy spans.
* `PaperLib.RepresentationTheory.SymmetricGroup.murphyRowFilt_antitone`,
  `PaperLib.RepresentationTheory.SymmetricGroup.murphyColFilt_monotone`:
  antitonicity and monotonicity of the enumerated Murphy filtrations.
* `PaperLib.RepresentationTheory.SymmetricGroup.isSimpleModule_murphyColFilt_subquot`,
  `PaperLib.RepresentationTheory.SymmetricGroup.covBy_murphyColFilt`:
  simplicity of subquotients and covering steps over any field of characteristic zero.

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra **152** (1992), 492–513, `doi:10.1016/0021-8693(92)90045-n`.
* G. E. Murphy, *The representations of Hecke algebras of type $A_n$*, J. Algebra **173** (1995),
  97–121, `doi:10.1006/jabr.1995.1079`.
* A. Mathas, *Iwahori-Hecke Algebras and Schur Algebras of the Symmetric Group*, University
  Lecture Series **15**, Amer. Math. Soc., Providence, RI, 1999, `doi:10.1090/ulect/015`.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Math. **682**,
  Springer-Verlag, Berlin, 1978, `doi:10.1007/bfb0067708`.

## Tags

symmetric group, Murphy basis, Murphy filtration, Specht module, composition series
-/

public section

open Equiv TauCeti
open RepresentationTheory.SymmetricGroup
open scoped MonoidAlgebra

namespace PaperLib.RepresentationTheory.SymmetricGroup

noncomputable section

section MurphySpans

variable (R : Type*) [CommRing R] {n : ℕ}

/-! ### 1. The Eight Murphy Span `R`-Submodules -/

/-- The standard row-Murphy span `≥ T` over `R`. -/
def murphyStdRowGe (T : StdTableau n) : Submodule R R[Perm (Fin n)] :=
  Submodule.span R {x | ∃ B : StdBitableau n, T ≤ B.leftStd ∧ x = murphyRowElem R B.toBitableau}

/-- Definitional unfolding of `murphyStdRowGe`. -/
theorem murphyStdRowGe_def (T : StdTableau n) :
    murphyStdRowGe R T = Submodule.span R
      {x | ∃ B : StdBitableau n, T ≤ B.leftStd ∧ x = murphyRowElem R B.toBitableau} := by rfl

/-- The standard row-Murphy span `> T` over `R`. -/
def murphyStdRowGt (T : StdTableau n) : Submodule R R[Perm (Fin n)] :=
  Submodule.span R {x | ∃ B : StdBitableau n, T < B.leftStd ∧ x = murphyRowElem R B.toBitableau}

/-- Definitional unfolding of `murphyStdRowGt`. -/
theorem murphyStdRowGt_def (T : StdTableau n) :
    murphyStdRowGt R T = Submodule.span R
      {x | ∃ B : StdBitableau n, T < B.leftStd ∧ x = murphyRowElem R B.toBitableau} := by rfl

/-- The standard column-Murphy span `≤ T` over `R`. -/
def murphyStdColLe (T : StdTableau n) : Submodule R R[Perm (Fin n)] :=
  Submodule.span R {x | ∃ B : StdBitableau n, B.leftStd ≤ T ∧ x = murphyColElem R B.toBitableau}

/-- Definitional unfolding of `murphyStdColLe`. -/
theorem murphyStdColLe_def (T : StdTableau n) :
    murphyStdColLe R T = Submodule.span R
      {x | ∃ B : StdBitableau n, B.leftStd ≤ T ∧ x = murphyColElem R B.toBitableau} := by rfl

/-- The standard column-Murphy span `< T` over `R`. -/
def murphyStdColLt (T : StdTableau n) : Submodule R R[Perm (Fin n)] :=
  Submodule.span R {x | ∃ B : StdBitableau n, B.leftStd < T ∧ x = murphyColElem R B.toBitableau}

/-- Definitional unfolding of `murphyStdColLt`. -/
theorem murphyStdColLt_def (T : StdTableau n) :
    murphyStdColLt R T = Submodule.span R
      {x | ∃ B : StdBitableau n, B.leftStd < T ∧ x = murphyColElem R B.toBitableau} := by rfl

/-- The half-standard row-Murphy span `≥ T` over `R`. -/
def murphyAllRowGe (T : StdTableau n) : Submodule R R[Perm (Fin n)] := Submodule.span R
  {x | ∃ B : HalfStdBitableau n, T ≤ B.leftStd ∧ x = murphyRowElem R B.toBitableau}

/-- Definitional unfolding of `murphyAllRowGe`. -/
theorem murphyAllRowGe_def (T : StdTableau n) :
    murphyAllRowGe R T = Submodule.span R
      {x | ∃ B : HalfStdBitableau n, T ≤ B.leftStd ∧ x = murphyRowElem R B.toBitableau} := by rfl

/-- The half-standard row-Murphy span `> T` over `R`. -/
def murphyAllRowGt (T : StdTableau n) : Submodule R R[Perm (Fin n)] := Submodule.span R
  {x | ∃ B : HalfStdBitableau n, T < B.leftStd ∧ x = murphyRowElem R B.toBitableau}

/-- Definitional unfolding of `murphyAllRowGt`. -/
theorem murphyAllRowGt_def (T : StdTableau n) :
    murphyAllRowGt R T = Submodule.span R
      {x | ∃ B : HalfStdBitableau n, T < B.leftStd ∧ x = murphyRowElem R B.toBitableau} := by rfl

/-- The half-standard column-Murphy span `≤ T` over `R`. -/
def murphyAllColLe (T : StdTableau n) : Submodule R R[Perm (Fin n)] := Submodule.span R
  {x | ∃ B : HalfStdBitableau n, B.leftStd ≤ T ∧ x = murphyColElem R B.toBitableau}

/-- Definitional unfolding of `murphyAllColLe`. -/
theorem murphyAllColLe_def (T : StdTableau n) :
    murphyAllColLe R T = Submodule.span R
      {x | ∃ B : HalfStdBitableau n, B.leftStd ≤ T ∧ x = murphyColElem R B.toBitableau} := by rfl

/-- The half-standard column-Murphy span `< T` over `R`. -/
def murphyAllColLt (T : StdTableau n) : Submodule R R[Perm (Fin n)] := Submodule.span R
  {x | ∃ B : HalfStdBitableau n, B.leftStd < T ∧ x = murphyColElem R B.toBitableau}

/-- Definitional unfolding of `murphyAllColLt`. -/
theorem murphyAllColLt_def (T : StdTableau n) :
    murphyAllColLt R T = Submodule.span R
      {x | ∃ B : HalfStdBitableau n, B.leftStd < T ∧ x = murphyColElem R B.toBitableau} := by rfl

/-! ### 2. Basic Inclusions and Left-Ideal Closure of Half-Standard Spans -/

private theorem span_std_le_span_halfStd (P : StdTableau n → Prop)
    (f : Bitableau n → R[Perm (Fin n)]) :
    Submodule.span R {x | ∃ B : StdBitableau n, P B.leftStd ∧ x = f B.toBitableau} ≤
      Submodule.span R {x | ∃ B : HalfStdBitableau n, P B.leftStd ∧ x = f B.toBitableau} :=
  Submodule.span_mono fun _ ⟨B, hB, hx⟩ ↦ ⟨B.toHalfStd,
    by simpa only [StdBitableau.toHalfStd_def, HalfStdBitableau.leftStd_def,
      StdBitableau.leftStd_def] using hB,
    by simpa only [StdBitableau.toHalfStd_def, HalfStdBitableau.toBitableau_def,
      StdBitableau.toBitableau_def] using hx⟩

/-- Inclusion `murphyStdRowGt R T ≤ murphyStdRowGe R T`. -/
theorem murphyStdRowGt_le_murphyStdRowGe (T : StdTableau n) :
    murphyStdRowGt R T ≤ murphyStdRowGe R T :=
  Submodule.span_mono fun _ ⟨B, hB, hx⟩ ↦ ⟨B, hB.le, hx⟩

/-- Inclusion `murphyStdColLt R T ≤ murphyStdColLe R T`. -/
theorem murphyStdColLt_le_murphyStdColLe (T : StdTableau n) :
    murphyStdColLt R T ≤ murphyStdColLe R T :=
  Submodule.span_mono fun _ ⟨B, hB, hx⟩ ↦ ⟨B, hB.le, hx⟩

/-- Inclusion `murphyStdRowGe R T ≤ murphyAllRowGe R T`. -/
theorem murphyStdRowGe_le_murphyAllRowGe (T : StdTableau n) :
    murphyStdRowGe R T ≤ murphyAllRowGe R T := span_std_le_span_halfStd R (T ≤ ·) (murphyRowElem R)

/-- Inclusion `murphyStdRowGt R T ≤ murphyAllRowGt R T`. -/
theorem murphyStdRowGt_le_murphyAllRowGt (T : StdTableau n) :
    murphyStdRowGt R T ≤ murphyAllRowGt R T := span_std_le_span_halfStd R (T < ·) (murphyRowElem R)

/-- Inclusion `murphyStdColLe R T ≤ murphyAllColLe R T`. -/
theorem murphyStdColLe_le_murphyAllColLe (T : StdTableau n) :
    murphyStdColLe R T ≤ murphyAllColLe R T := span_std_le_span_halfStd R (· ≤ T) (murphyColElem R)

/-- Inclusion `murphyStdColLt R T ≤ murphyAllColLt R T`. -/
theorem murphyStdColLt_le_murphyAllColLt (T : StdTableau n) :
    murphyStdColLt R T ≤ murphyAllColLt R T := span_std_le_span_halfStd R (· < T) (murphyColElem R)

private theorem mul_mem_span_of_single_mul {S : Set R[Perm (Fin n)]}
    (hsingle : ∀ g : Perm (Fin n), ∀ y ∈ S, MonoidAlgebra.single g (1 : R) * y ∈ Submodule.span R S)
    (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]} (hx : x ∈ Submodule.span R S) :
    a * x ∈ Submodule.span R S := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | single g r =>
    have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, smul_mul_assoc]; refine Submodule.smul_mem _ r ?_
    induction hx using Submodule.span_induction with
    | mem y hy => exact hsingle g y hy
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

private theorem mul_mem_span_halfStd_row (P : StdTableau n → Prop) (a : R[Perm (Fin n)])
    {x : R[Perm (Fin n)]}
    (hx : x ∈ Submodule.span R
      {y | ∃ B : HalfStdBitableau n, P B.leftStd ∧ y = murphyRowElem R B.toBitableau}) :
    a * x ∈ Submodule.span R
      {y | ∃ B : HalfStdBitableau n, P B.leftStd ∧ y = murphyRowElem R B.toBitableau} := by
  refine mul_mem_span_of_single_mul R ?_ a hx
  rintro g _ ⟨B, hPB, rfl⟩
  rw [murphyRowElem_def, HalfStdBitableau.toBitableau_def, single_mul_murphyRow]
  refine Submodule.subset_span ⟨⟨B.shape, B.left, YoungTableau.relabel
    ((finCongr (YoungDiagram.card_ofPartition B.shape).symm).permCongr g) B.right⟩, ?_, ?_⟩
  · simpa only [HalfStdBitableau.leftStd_def] using hPB
  · simp only [murphyRowElem_def, HalfStdBitableau.toBitableau_def]

private theorem mul_mem_span_halfStd_col (P : StdTableau n → Prop) (a : R[Perm (Fin n)])
    {x : R[Perm (Fin n)]}
    (hx : x ∈ Submodule.span R
      {y | ∃ B : HalfStdBitableau n, P B.leftStd ∧ y = murphyColElem R B.toBitableau}) :
    a * x ∈ Submodule.span R
      {y | ∃ B : HalfStdBitableau n, P B.leftStd ∧ y = murphyColElem R B.toBitableau} := by
  refine mul_mem_span_of_single_mul R ?_ a hx
  rintro g _ ⟨B, hPB, rfl⟩
  rw [murphyColElem_def, HalfStdBitableau.toBitableau_def, single_mul_murphyCol]
  refine Submodule.smul_mem _ ((Perm.sign g : ℤ) : R) (Submodule.subset_span ⟨⟨B.shape, B.left,
    YoungTableau.relabel ((finCongr (YoungDiagram.card_ofPartition B.shape).symm).permCongr g)
      B.right⟩, ?_, ?_⟩)
  · simpa only [HalfStdBitableau.leftStd_def] using hPB
  · simp only [murphyColElem_def, HalfStdBitableau.toBitableau_def]

/-- Left multiplication closure of `murphyAllRowGe R T`. -/
theorem mul_mem_murphyAllRowGe (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyAllRowGe R T) : a * x ∈ murphyAllRowGe R T :=
  mul_mem_span_halfStd_row R (T ≤ ·) a hx

/-- Left multiplication closure of `murphyAllRowGt R T`. -/
theorem mul_mem_murphyAllRowGt (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyAllRowGt R T) : a * x ∈ murphyAllRowGt R T :=
  mul_mem_span_halfStd_row R (T < ·) a hx

/-- Left multiplication closure of `murphyAllColLe R T`. -/
theorem mul_mem_murphyAllColLe (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyAllColLe R T) : a * x ∈ murphyAllColLe R T :=
  mul_mem_span_halfStd_col R (· ≤ T) a hx

/-- Left multiplication closure of `murphyAllColLt R T`. -/
theorem mul_mem_murphyAllColLt (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyAllColLt R T) : a * x ∈ murphyAllColLt R T :=
  mul_mem_span_halfStd_col R (· < T) a hx

/-! ### 3. Orthogonality, Triangular Duality, and Left Ideals -/

private theorem groupDotBilin_eq_zero_of_span_halfStd (P Q : StdTableau n → Prop)
    (hPQ : ∀ U V : StdTableau n, P U → Q V → U < V) {a b : R[Perm (Fin n)]}
    (ha : a ∈ Submodule.span R
      {x | ∃ B : HalfStdBitableau n, P B.leftStd ∧ x = murphyColElem R B.toBitableau})
    (hb : b ∈ Submodule.span R
      {x | ∃ B : HalfStdBitableau n, Q B.leftStd ∧ x = murphyRowElem R B.toBitableau}) :
    MonoidAlgebra.groupDotBilin R (Perm (Fin n)) a b = 0 := by
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨X, hPX, rfl⟩
    induction hb using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨Y, hQY, rfl⟩
      exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_leftStd_lt
        (hPQ X.leftStd Y.leftStd hPX hQY)
    | zero => rw [map_zero]
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul _ _ _ ih => rw [map_smul, ih, smul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]

/-- Elements of `murphyAllColLt R T` and `murphyAllRowGe R T` are orthogonal under `groupDotBilin`.
-/
theorem groupDotBilin_eq_zero_of_mem_murphyAllColLt_of_mem_murphyAllRowGe (T : StdTableau n)
    {a b : R[Perm (Fin n)]} (ha : a ∈ murphyAllColLt R T) (hb : b ∈ murphyAllRowGe R T) :
    MonoidAlgebra.groupDotBilin R (Perm (Fin n)) a b = 0 :=
  groupDotBilin_eq_zero_of_span_halfStd R (· < T) (T ≤ ·) (fun _ _ ↦ lt_of_lt_of_le) ha hb

/-- Elements of `murphyAllColLe R T` and `murphyAllRowGt R T` are orthogonal under `groupDotBilin`.
-/
theorem groupDotBilin_eq_zero_of_mem_murphyAllColLe_of_mem_murphyAllRowGt (T : StdTableau n)
    {a b : R[Perm (Fin n)]} (ha : a ∈ murphyAllColLe R T) (hb : b ∈ murphyAllRowGt R T) :
    MonoidAlgebra.groupDotBilin R (Perm (Fin n)) a b = 0 :=
  groupDotBilin_eq_zero_of_span_halfStd R (· ≤ T) (T < ·) (fun _ _ ↦ lt_of_le_of_lt) ha hb

/-- Inclusion of `murphyAllRowGe R T` in the orthogonal complement of `murphyStdColLt R T`. -/
theorem murphyAllRowGe_le_groupDotOrth_murphyStdColLt (T : StdTableau n) :
    murphyAllRowGe R T ≤ MonoidAlgebra.groupDotOrth R (murphyStdColLt R T : Set R[Perm (Fin n)]) :=
  fun _ hb ↦ (MonoidAlgebra.mem_groupDotOrth_iff _ _ _).mpr fun _ ha ↦ by
    rw [MonoidAlgebra.groupDotBilin_symm]
    exact groupDotBilin_eq_zero_of_mem_murphyAllColLt_of_mem_murphyAllRowGe R T
      (murphyStdColLt_le_murphyAllColLt R T ha) hb

/-- Inclusion of `murphyAllRowGt R T` in the orthogonal complement of `murphyStdColLe R T`. -/
theorem murphyAllRowGt_le_groupDotOrth_murphyStdColLe (T : StdTableau n) :
    murphyAllRowGt R T ≤ MonoidAlgebra.groupDotOrth R (murphyStdColLe R T : Set R[Perm (Fin n)]) :=
  fun _ hb ↦ (MonoidAlgebra.mem_groupDotOrth_iff _ _ _).mpr fun _ ha ↦ by
    rw [MonoidAlgebra.groupDotBilin_symm]
    exact groupDotBilin_eq_zero_of_mem_murphyAllColLe_of_mem_murphyAllRowGt R T
      (murphyStdColLe_le_murphyAllColLe R T ha) hb

/-- Inclusion of `murphyAllColLt R T` in the orthogonal complement of `murphyStdRowGe R T`. -/
theorem murphyAllColLt_le_groupDotOrth_murphyStdRowGe (T : StdTableau n) :
    murphyAllColLt R T ≤ MonoidAlgebra.groupDotOrth R (murphyStdRowGe R T : Set R[Perm (Fin n)]) :=
  fun _ ha ↦ (MonoidAlgebra.mem_groupDotOrth_iff _ _ _).mpr fun _ hb ↦
    groupDotBilin_eq_zero_of_mem_murphyAllColLt_of_mem_murphyAllRowGe R T ha
      (murphyStdRowGe_le_murphyAllRowGe R T hb)

/-- Inclusion of `murphyAllColLe R T` in the orthogonal complement of `murphyStdRowGt R T`. -/
theorem murphyAllColLe_le_groupDotOrth_murphyStdRowGt (T : StdTableau n) :
    murphyAllColLe R T ≤ MonoidAlgebra.groupDotOrth R (murphyStdRowGt R T : Set R[Perm (Fin n)]) :=
  fun _ ha ↦ (MonoidAlgebra.mem_groupDotOrth_iff _ _ _).mpr fun _ hb ↦
    groupDotBilin_eq_zero_of_mem_murphyAllColLe_of_mem_murphyAllRowGt R T ha
      (murphyStdRowGt_le_murphyAllRowGt R T hb)

private theorem cross_lt_absurd (T : StdTableau n) {X Y : StdBitableau n} (hX : X.leftStd < T)
    (hY : ¬ Y.leftStd < T) (hlt : Y < X) : False :=
  not_lt_of_ge (stdBitableau_leftStd_le_of_lt hlt) (lt_of_lt_of_le hX (not_lt.mp hY))

private theorem cross_le_absurd (T : StdTableau n) {X Y : StdBitableau n} (hX : X.leftStd ≤ T)
    (hY : ¬ Y.leftStd ≤ T) (hlt : Y < X) : False :=
  not_lt_of_ge (stdBitableau_leftStd_le_of_lt hlt) (lt_of_le_of_lt hX (not_le.mp hY))

/-- The orthogonal complement of `murphyStdColLt R T` is contained in `murphyStdRowGe R T`. -/
theorem groupDotOrth_murphyStdColLt_le_murphyStdRowGe (T : StdTableau n) :
    MonoidAlgebra.groupDotOrth R (murphyStdColLt R T : Set R[Perm (Fin n)]) ≤
      murphyStdRowGe R T := by
  simpa only [not_lt, murphyStdColLt_def, murphyStdRowGe_def] using
    groupDotOrth_span_murphyCol_le_span_murphyRow (R := R) (fun B : StdBitableau n ↦ B.leftStd < T)
      fun _ _ hX hY hlt ↦ (cross_lt_absurd T hX hY hlt).elim

/-- The orthogonal complement of `murphyStdColLe R T` is contained in `murphyStdRowGt R T`. -/
theorem groupDotOrth_murphyStdColLe_le_murphyStdRowGt (T : StdTableau n) :
    MonoidAlgebra.groupDotOrth R (murphyStdColLe R T : Set R[Perm (Fin n)]) ≤
      murphyStdRowGt R T := by
  simpa only [not_le, murphyStdColLe_def, murphyStdRowGt_def] using
    groupDotOrth_span_murphyCol_le_span_murphyRow (R := R) (fun B : StdBitableau n ↦ B.leftStd ≤ T)
      fun _ _ hX hY hlt ↦ (cross_le_absurd T hX hY hlt).elim

/-- The orthogonal complement of `murphyStdRowGe R T` is contained in `murphyStdColLt R T`. -/
theorem groupDotOrth_murphyStdRowGe_le_murphyStdColLt (T : StdTableau n) :
    MonoidAlgebra.groupDotOrth R (murphyStdRowGe R T : Set R[Perm (Fin n)]) ≤
      murphyStdColLt R T := by
  simpa only [not_lt, murphyStdRowGe_def, murphyStdColLt_def] using
    groupDotOrth_span_murphyRow_le_span_murphyCol (R := R) (fun B : StdBitableau n ↦ B.leftStd < T)
      fun _ _ hX hY hlt ↦ (cross_lt_absurd T hX hY hlt).elim

/-- The orthogonal complement of `murphyStdRowGt R T` is contained in `murphyStdColLe R T`. -/
theorem groupDotOrth_murphyStdRowGt_le_murphyStdColLe (T : StdTableau n) :
    MonoidAlgebra.groupDotOrth R (murphyStdRowGt R T : Set R[Perm (Fin n)]) ≤
      murphyStdColLe R T := by
  simpa only [not_le, murphyStdRowGt_def, murphyStdColLe_def] using
    groupDotOrth_span_murphyRow_le_span_murphyCol (R := R) (fun B : StdBitableau n ↦ B.leftStd ≤ T)
      fun _ _ hX hY hlt ↦ (cross_le_absurd T hX hY hlt).elim

private theorem eq_of_le_chain_left {α : Type*} [PartialOrder α] {a b c : α}
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ a) : a = b := le_antisymm h₁ (h₂.trans h₃)

private theorem eq_of_le_chain_right {α : Type*} [PartialOrder α] {a b c : α}
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ a) : a = c := le_antisymm (h₁.trans h₂) h₃

/-- The standard and half-standard row-Murphy spans `≥ T` coincide. -/
theorem murphyStdRowGe_eq_murphyAllRowGe (T : StdTableau n) :
    murphyStdRowGe R T = murphyAllRowGe R T :=
  eq_of_le_chain_left (murphyStdRowGe_le_murphyAllRowGe R T)
    (murphyAllRowGe_le_groupDotOrth_murphyStdColLt R T)
    (groupDotOrth_murphyStdColLt_le_murphyStdRowGe R T)

/-- `murphyStdRowGe R T` equals the orthogonal complement of `murphyStdColLt R T`. -/
theorem murphyStdRowGe_eq_groupDotOrth_murphyStdColLt (T : StdTableau n) :
    murphyStdRowGe R T = MonoidAlgebra.groupDotOrth R (murphyStdColLt R T : Set R[Perm (Fin n)]) :=
  eq_of_le_chain_right (murphyStdRowGe_le_murphyAllRowGe R T)
    (murphyAllRowGe_le_groupDotOrth_murphyStdColLt R T)
    (groupDotOrth_murphyStdColLt_le_murphyStdRowGe R T)

/-- Left multiplication closure of `murphyStdRowGe R T`. -/
theorem mul_mem_murphyStdRowGe (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyStdRowGe R T) : a * x ∈ murphyStdRowGe R T := by
  rw [murphyStdRowGe_eq_murphyAllRowGe] at hx ⊢; exact mul_mem_murphyAllRowGe R T a hx

/-- The standard and half-standard row-Murphy spans `> T` coincide. -/
theorem murphyStdRowGt_eq_murphyAllRowGt (T : StdTableau n) :
    murphyStdRowGt R T = murphyAllRowGt R T :=
  eq_of_le_chain_left (murphyStdRowGt_le_murphyAllRowGt R T)
    (murphyAllRowGt_le_groupDotOrth_murphyStdColLe R T)
    (groupDotOrth_murphyStdColLe_le_murphyStdRowGt R T)

/-- `murphyStdRowGt R T` equals the orthogonal complement of `murphyStdColLe R T`. -/
theorem murphyStdRowGt_eq_groupDotOrth_murphyStdColLe (T : StdTableau n) :
    murphyStdRowGt R T = MonoidAlgebra.groupDotOrth R (murphyStdColLe R T : Set R[Perm (Fin n)]) :=
  eq_of_le_chain_right (murphyStdRowGt_le_murphyAllRowGt R T)
    (murphyAllRowGt_le_groupDotOrth_murphyStdColLe R T)
    (groupDotOrth_murphyStdColLe_le_murphyStdRowGt R T)

/-- Left multiplication closure of `murphyStdRowGt R T`. -/
theorem mul_mem_murphyStdRowGt (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyStdRowGt R T) : a * x ∈ murphyStdRowGt R T := by
  rw [murphyStdRowGt_eq_murphyAllRowGt] at hx ⊢; exact mul_mem_murphyAllRowGt R T a hx

/-- The standard and half-standard column-Murphy spans `< T` coincide. -/
theorem murphyStdColLt_eq_murphyAllColLt (T : StdTableau n) :
    murphyStdColLt R T = murphyAllColLt R T :=
  eq_of_le_chain_left (murphyStdColLt_le_murphyAllColLt R T)
    (murphyAllColLt_le_groupDotOrth_murphyStdRowGe R T)
    (groupDotOrth_murphyStdRowGe_le_murphyStdColLt R T)

/-- `murphyStdColLt R T` equals the orthogonal complement of `murphyStdRowGe R T`. -/
theorem murphyStdColLt_eq_groupDotOrth_murphyStdRowGe (T : StdTableau n) :
    murphyStdColLt R T = MonoidAlgebra.groupDotOrth R (murphyStdRowGe R T : Set R[Perm (Fin n)]) :=
  eq_of_le_chain_right (murphyStdColLt_le_murphyAllColLt R T)
    (murphyAllColLt_le_groupDotOrth_murphyStdRowGe R T)
    (groupDotOrth_murphyStdRowGe_le_murphyStdColLt R T)

/-- Left multiplication closure of `murphyStdColLt R T`. -/
theorem mul_mem_murphyStdColLt (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyStdColLt R T) : a * x ∈ murphyStdColLt R T := by
  rw [murphyStdColLt_eq_murphyAllColLt] at hx ⊢; exact mul_mem_murphyAllColLt R T a hx

/-- The standard and half-standard column-Murphy spans `≤ T` coincide. -/
theorem murphyStdColLe_eq_murphyAllColLe (T : StdTableau n) :
    murphyStdColLe R T = murphyAllColLe R T :=
  eq_of_le_chain_left (murphyStdColLe_le_murphyAllColLe R T)
    (murphyAllColLe_le_groupDotOrth_murphyStdRowGt R T)
    (groupDotOrth_murphyStdRowGt_le_murphyStdColLe R T)

/-- `murphyStdColLe R T` equals the orthogonal complement of `murphyStdRowGt R T`. -/
theorem murphyStdColLe_eq_groupDotOrth_murphyStdRowGt (T : StdTableau n) :
    murphyStdColLe R T = MonoidAlgebra.groupDotOrth R (murphyStdRowGt R T : Set R[Perm (Fin n)]) :=
  eq_of_le_chain_right (murphyStdColLe_le_murphyAllColLe R T)
    (murphyAllColLe_le_groupDotOrth_murphyStdRowGt R T)
    (groupDotOrth_murphyStdRowGt_le_murphyStdColLe R T)

/-- Left multiplication closure of `murphyStdColLe R T`. -/
theorem mul_mem_murphyStdColLe (T : StdTableau n) (a : R[Perm (Fin n)]) {x : R[Perm (Fin n)]}
    (hx : x ∈ murphyStdColLe R T) : a * x ∈ murphyStdColLe R T := by
  rw [murphyStdColLe_eq_murphyAllColLe] at hx ⊢; exact mul_mem_murphyAllColLe R T a hx

private def mkLeftIdeal (W : Submodule R R[Perm (Fin n)])
    (hmul : ∀ a : R[Perm (Fin n)], ∀ {x}, x ∈ W → a * x ∈ W) :
    Submodule R[Perm (Fin n)] R[Perm (Fin n)] where
  carrier := W
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' a _ hx := hmul a hx

/-- The row-Murphy span `≥ T` packaged as a left ideal of `R[Perm (Fin n)]`. -/
def murphyRowGeIdeal (T : StdTableau n) : Submodule R[Perm (Fin n)] R[Perm (Fin n)] :=
  mkLeftIdeal R (murphyStdRowGe R T) (mul_mem_murphyStdRowGe R T)

/-- Membership in `murphyRowGeIdeal R T` reduces to `murphyStdRowGe R T`. -/
@[simp] theorem mem_murphyRowGeIdeal_iff (T : StdTableau n) (x : R[Perm (Fin n)]) :
    x ∈ murphyRowGeIdeal R T ↔ x ∈ murphyStdRowGe R T := by rfl

/-- Restricting scalars of `murphyRowGeIdeal R T` to `R` recovers `murphyStdRowGe R T`. -/
theorem murphyRowGeIdeal_restrictScalars (T : StdTableau n) :
    (murphyRowGeIdeal R T).restrictScalars R = murphyStdRowGe R T := by rfl

/-- The row-Murphy span `> T` packaged as a left ideal of `R[Perm (Fin n)]`. -/
def murphyRowGtIdeal (T : StdTableau n) : Submodule R[Perm (Fin n)] R[Perm (Fin n)] :=
  mkLeftIdeal R (murphyStdRowGt R T) (mul_mem_murphyStdRowGt R T)

/-- Membership in `murphyRowGtIdeal R T` reduces to `murphyStdRowGt R T`. -/
@[simp] theorem mem_murphyRowGtIdeal_iff (T : StdTableau n) (x : R[Perm (Fin n)]) :
    x ∈ murphyRowGtIdeal R T ↔ x ∈ murphyStdRowGt R T := by rfl

/-- Restricting scalars of `murphyRowGtIdeal R T` to `R` recovers `murphyStdRowGt R T`. -/
theorem murphyRowGtIdeal_restrictScalars (T : StdTableau n) :
    (murphyRowGtIdeal R T).restrictScalars R = murphyStdRowGt R T := by rfl

/-- The column-Murphy span `≤ T` packaged as a left ideal of `R[Perm (Fin n)]`. -/
def murphyColLeIdeal (T : StdTableau n) : Submodule R[Perm (Fin n)] R[Perm (Fin n)] :=
  mkLeftIdeal R (murphyStdColLe R T) (mul_mem_murphyStdColLe R T)

/-- Membership in `murphyColLeIdeal R T` reduces to `murphyStdColLe R T`. -/
@[simp] theorem mem_murphyColLeIdeal_iff (T : StdTableau n) (x : R[Perm (Fin n)]) :
    x ∈ murphyColLeIdeal R T ↔ x ∈ murphyStdColLe R T := by rfl

/-- Restricting scalars of `murphyColLeIdeal R T` to `R` recovers `murphyStdColLe R T`. -/
theorem murphyColLeIdeal_restrictScalars (T : StdTableau n) :
    (murphyColLeIdeal R T).restrictScalars R = murphyStdColLe R T := by rfl

/-- The column-Murphy span `< T` packaged as a left ideal of `R[Perm (Fin n)]`. -/
def murphyColLtIdeal (T : StdTableau n) : Submodule R[Perm (Fin n)] R[Perm (Fin n)] :=
  mkLeftIdeal R (murphyStdColLt R T) (mul_mem_murphyStdColLt R T)

/-- Membership in `murphyColLtIdeal R T` reduces to `murphyStdColLt R T`. -/
@[simp] theorem mem_murphyColLtIdeal_iff (T : StdTableau n) (x : R[Perm (Fin n)]) :
    x ∈ murphyColLtIdeal R T ↔ x ∈ murphyStdColLt R T := by rfl

/-- Restricting scalars of `murphyColLtIdeal R T` to `R` recovers `murphyStdColLt R T`. -/
theorem murphyColLtIdeal_restrictScalars (T : StdTableau n) :
    (murphyColLtIdeal R T).restrictScalars R = murphyStdColLt R T := by rfl

/-- Left-ideal inclusion `murphyRowGtIdeal R T ≤ murphyRowGeIdeal R T`. -/
theorem murphyRowGtIdeal_le_murphyRowGeIdeal (T : StdTableau n) :
    murphyRowGtIdeal R T ≤ murphyRowGeIdeal R T :=
  fun _ hx ↦ murphyStdRowGt_le_murphyStdRowGe R T hx

/-- Left-ideal inclusion `murphyColLtIdeal R T ≤ murphyColLeIdeal R T`. -/
theorem murphyColLtIdeal_le_murphyColLeIdeal (T : StdTableau n) :
    murphyColLtIdeal R T ≤ murphyColLeIdeal R T :=
  fun _ hx ↦ murphyStdColLt_le_murphyStdColLe R T hx

/-! ### 4. Enumerated Murphy Filtrations -/

/-- The unique order isomorphism enumerating all standard `n`-tableaux in increasing order. -/
def stdTableauEnum (n : ℕ) : Fin (Fintype.card (StdTableau n)) ≃o StdTableau n :=
  Fintype.orderIsoFinOfCardEq (StdTableau n) rfl

/-- Definitional unfolding of `stdTableauEnum`. -/
theorem stdTableauEnum_def (n : ℕ) :
    stdTableauEnum n = Fintype.orderIsoFinOfCardEq (StdTableau n) rfl := by rfl

private theorem stdTableauEnum_first_le (U : StdTableau n) :
    stdTableauEnum n ⟨0, Fintype.card_pos⟩ ≤ U := by
  simpa only [OrderIso.apply_symm_apply] using (stdTableauEnum n).monotone
    (show (⟨0, Fintype.card_pos⟩ : Fin _) ≤ (stdTableauEnum n).symm U from Nat.zero_le _)

private theorem le_stdTableauEnum_last (U : StdTableau n) :
    U ≤ stdTableauEnum n
      ⟨Fintype.card (StdTableau n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  simpa only [OrderIso.apply_symm_apply] using (stdTableauEnum n).monotone
    (show (stdTableauEnum n).symm U ≤ ⟨Fintype.card (StdTableau n) - 1, _⟩ from
      Nat.le_sub_one_of_lt ((stdTableauEnum n).symm U).isLt)

private theorem stdTableauEnum_ge_succ_iff_gt {i : Fin (Fintype.card (StdTableau n))}
    (hi : i.1 + 1 < Fintype.card (StdTableau n)) (U : StdTableau n) :
    stdTableauEnum n ⟨i.1 + 1, hi⟩ ≤ U ↔ stdTableauEnum n i < U :=
  ⟨fun h ↦ lt_of_lt_of_le ((stdTableauEnum n).strictMono (Nat.lt_succ_self i.1)) h, fun h ↦ by
    have hlt : i < (stdTableauEnum n).symm U := by
      rw [← (stdTableauEnum n).lt_iff_lt, OrderIso.apply_symm_apply]; exact h
    simpa only [OrderIso.apply_symm_apply] using
      (stdTableauEnum n).monotone (show (⟨i.1 + 1, hi⟩ : Fin _) ≤ _ from Nat.succ_le_of_lt hlt)⟩

private theorem stdTableauEnum_le_iff_lt_succ {i : Fin (Fintype.card (StdTableau n))}
    (hi : i.1 + 1 < Fintype.card (StdTableau n)) (U : StdTableau n) :
    U ≤ stdTableauEnum n i ↔ U < stdTableauEnum n ⟨i.1 + 1, hi⟩ := by
  rw [← not_lt (a := stdTableauEnum n i), ← not_le (a := stdTableauEnum n ⟨i.1 + 1, hi⟩)]
  exact (stdTableauEnum_ge_succ_iff_gt hi U).symm.not

/-- The first standard row-Murphy span `≥ T_0` equals `⊤`. -/
theorem murphyStdRowGe_first_eq_top (n : ℕ) :
    murphyStdRowGe R (stdTableauEnum n ⟨0, Fintype.card_pos⟩) = ⊤ := by
  rw [murphyStdRowGe_def, ← span_murphyRowElem_eq_top R n]; congr 1; ext x
  exact ⟨fun ⟨B, _, hx⟩ ↦ ⟨B, hx.symm⟩, fun ⟨B, hx⟩ ↦ ⟨B, stdTableauEnum_first_le _, hx.symm⟩⟩

/-- The last standard column-Murphy span `≤ T_{m-1}` equals `⊤`. -/
theorem murphyStdColLe_last_eq_top (n : ℕ) : murphyStdColLe R
    (stdTableauEnum n ⟨Fintype.card (StdTableau n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) =
    ⊤ := by
  rw [murphyStdColLe_def, ← span_murphyColElem_eq_top R n]; congr 1; ext x
  exact ⟨fun ⟨B, _, hx⟩ ↦ ⟨B, hx.symm⟩, fun ⟨B, hx⟩ ↦ ⟨B, le_stdTableauEnum_last _, hx.symm⟩⟩

/-- The strict upper standard row-Murphy span `> T_{m-1}` equals `⊥`. -/
theorem murphyStdRowGt_last_eq_bot (n : ℕ) : murphyStdRowGt R
    (stdTableauEnum n ⟨Fintype.card (StdTableau n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) =
    ⊥ := by
  rw [murphyStdRowGt_def, ← le_bot_iff, Submodule.span_le]
  rintro _ ⟨B, hlt, rfl⟩; exact absurd hlt (not_lt_of_ge (le_stdTableauEnum_last B.leftStd))

/-- The strict lower standard column-Murphy span `< T_0` equals `⊥`. -/
theorem murphyStdColLt_first_eq_bot (n : ℕ) :
    murphyStdColLt R (stdTableauEnum n ⟨0, Fintype.card_pos⟩) = ⊥ := by
  rw [murphyStdColLt_def, ← le_bot_iff, Submodule.span_le]
  rintro _ ⟨B, hlt, rfl⟩; exact absurd hlt (not_lt_of_ge (stdTableauEnum_first_le B.leftStd))

/-- Consecutive equality `murphyStdRowGe R T_{i+1} = murphyStdRowGt R T_i`. -/
theorem murphyStdRowGe_succ_eq_murphyStdRowGt {i : Fin (Fintype.card (StdTableau n))}
    (hi : i.1 + 1 < Fintype.card (StdTableau n)) :
    murphyStdRowGe R (stdTableauEnum n ⟨i.1 + 1, hi⟩) = murphyStdRowGt R (stdTableauEnum n i) := by
  simp only [murphyStdRowGe_def, murphyStdRowGt_def, stdTableauEnum_ge_succ_iff_gt hi]

/-- Consecutive equality `murphyStdColLe R T_i = murphyStdColLt R T_{i+1}`. -/
theorem murphyStdColLe_eq_murphyStdColLt_succ {i : Fin (Fintype.card (StdTableau n))}
    (hi : i.1 + 1 < Fintype.card (StdTableau n)) :
    murphyStdColLe R (stdTableauEnum n i) = murphyStdColLt R (stdTableauEnum n ⟨i.1 + 1, hi⟩) := by
  simp only [murphyStdColLe_def, murphyStdColLt_def, stdTableauEnum_le_iff_lt_succ hi]

/-- Consecutive equality `murphyAllRowGe R T_{i+1} = murphyAllRowGt R T_i`. -/
theorem murphyAllRowGe_succ_eq_murphyAllRowGt {i : Fin (Fintype.card (StdTableau n))}
    (hi : i.1 + 1 < Fintype.card (StdTableau n)) :
    murphyAllRowGe R (stdTableauEnum n ⟨i.1 + 1, hi⟩) = murphyAllRowGt R (stdTableauEnum n i) := by
  simp only [murphyAllRowGe_def, murphyAllRowGt_def, stdTableauEnum_ge_succ_iff_gt hi]

/-- Consecutive equality `murphyAllColLe R T_i = murphyAllColLt R T_{i+1}`. -/
theorem murphyAllColLe_eq_murphyAllColLt_succ {i : Fin (Fintype.card (StdTableau n))}
    (hi : i.1 + 1 < Fintype.card (StdTableau n)) :
    murphyAllColLe R (stdTableauEnum n i) = murphyAllColLt R (stdTableauEnum n ⟨i.1 + 1, hi⟩) := by
  simp only [murphyAllColLe_def, murphyAllColLt_def, stdTableauEnum_le_iff_lt_succ hi]

/-- The antitone row-Murphy filtration of `R[Perm (Fin n)]` by left ideals. -/
def murphyRowFilt (n : ℕ) (i : Fin (Fintype.card (StdTableau n) + 1)) :
    Submodule R[Perm (Fin n)] R[Perm (Fin n)] :=
  if h : i.1 < Fintype.card (StdTableau n) then murphyRowGeIdeal R (stdTableauEnum n ⟨i.1, h⟩)
  else ⊥

/-- Definitional unfolding of `murphyRowFilt`. -/
theorem murphyRowFilt_def (n : ℕ) (i : Fin (Fintype.card (StdTableau n) + 1)) :
    murphyRowFilt R n i =
      if h : i.1 < Fintype.card (StdTableau n) then murphyRowGeIdeal R (stdTableauEnum n ⟨i.1, h⟩)
      else ⊥ := by rfl

/-- The monotone column-Murphy filtration of `R[Perm (Fin n)]` by left ideals. -/
def murphyColFilt (n : ℕ) (i : Fin (Fintype.card (StdTableau n) + 1)) :
    Submodule R[Perm (Fin n)] R[Perm (Fin n)] :=
  if h : 0 < i.1 then murphyColLeIdeal R (stdTableauEnum n ⟨i.1 - 1, by omega⟩) else ⊥

/-- Definitional unfolding of `murphyColFilt`. -/
theorem murphyColFilt_def (n : ℕ) (i : Fin (Fintype.card (StdTableau n) + 1)) :
    murphyColFilt R n i =
      if h : 0 < i.1 then murphyColLeIdeal R (stdTableauEnum n ⟨i.1 - 1, by omega⟩) else ⊥ := by
  rfl

/-- Evaluation of `murphyRowFilt` at `i.castSucc`. -/
@[simp] theorem murphyRowFilt_castSucc (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    murphyRowFilt R n i.castSucc = murphyRowGeIdeal R (stdTableauEnum n i) := by
  rw [murphyRowFilt_def]; split_ifs with h
  · rfl
  · exact absurd i.isLt h

/-- Evaluation of `murphyRowFilt` at `i.succ`. -/
@[simp] theorem murphyRowFilt_succ (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    murphyRowFilt R n i.succ = murphyRowGtIdeal R (stdTableauEnum n i) := by
  rw [murphyRowFilt_def]; simp only [Fin.val_succ]; split_ifs with h
  · ext x; simp only [mem_murphyRowGeIdeal_iff, mem_murphyRowGtIdeal_iff,
      murphyStdRowGe_succ_eq_murphyStdRowGt R h]
  · have hi : i = ⟨Fintype.card (StdTableau n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
      Fin.ext (by dsimp; have := i.isLt; omega)
    subst hi; ext x
    simp only [Submodule.mem_bot, mem_murphyRowGtIdeal_iff, murphyStdRowGt_last_eq_bot]

/-- The initial term `murphyRowFilt R n 0` equals `⊤`. -/
@[simp] theorem murphyRowFilt_zero (n : ℕ) : murphyRowFilt R n 0 = ⊤ := by
  rw [murphyRowFilt_def]; split_ifs with h
  · ext x; simp only [mem_murphyRowGeIdeal_iff, Submodule.mem_top, iff_true]
    change x ∈ murphyStdRowGe R (stdTableauEnum n ⟨0, Fintype.card_pos⟩)
    rw [murphyStdRowGe_first_eq_top]; trivial
  · exact absurd Fintype.card_pos h

/-- The terminal term `murphyRowFilt R n (Fin.last _)` equals `⊥`. -/
@[simp] theorem murphyRowFilt_last (n : ℕ) :
    murphyRowFilt R n (Fin.last (Fintype.card (StdTableau n))) = ⊥ := by
  rw [murphyRowFilt_def]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- Expression of `murphyRowFilt` in terms of strict-greater row-Murphy ideals. -/
theorem murphyRowFilt_eq_gt (n : ℕ) (i : Fin (Fintype.card (StdTableau n) + 1)) :
    murphyRowFilt R n i =
      if h : 0 < i.1 then murphyRowGtIdeal R (stdTableauEnum n ⟨i.1 - 1, by omega⟩) else ⊤ := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp
  · simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, murphyRowFilt_succ]

/-- Evaluation of `murphyColFilt` at `i.succ`. -/
@[simp] theorem murphyColFilt_succ (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    murphyColFilt R n i.succ = murphyColLeIdeal R (stdTableauEnum n i) := by
  rw [murphyColFilt_def]; simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]

/-- Evaluation of `murphyColFilt` at `i.castSucc`. -/
@[simp] theorem murphyColFilt_castSucc (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    murphyColFilt R n i.castSucc = murphyColLtIdeal R (stdTableauEnum n i) := by
  rw [murphyColFilt_def]; simp only [Fin.val_castSucc]; split_ifs with h
  · let j : Fin (Fintype.card (StdTableau n)) := ⟨i.1 - 1, by have := i.isLt; omega⟩
    have hj : j.1 + 1 < Fintype.card (StdTableau n) := by have := i.isLt; dsimp [j]; omega
    have heq : (⟨j.1 + 1, hj⟩ : Fin (Fintype.card (StdTableau n))) = i :=
      Fin.ext (by dsimp [j]; omega)
    ext x; simp only [mem_murphyColLeIdeal_iff, mem_murphyColLtIdeal_iff]
    change x ∈ murphyStdColLe R (stdTableauEnum n j) ↔ x ∈ murphyStdColLt R (stdTableauEnum n i)
    rw [murphyStdColLe_eq_murphyStdColLt_succ R hj, heq]
  · have hi : i = ⟨0, Fintype.card_pos⟩ := Fin.ext (by dsimp; omega)
    subst hi; ext x
    simp only [Submodule.mem_bot, mem_murphyColLtIdeal_iff, murphyStdColLt_first_eq_bot]

/-- The initial term `murphyColFilt R n 0` equals `⊥`. -/
@[simp] theorem murphyColFilt_zero (n : ℕ) : murphyColFilt R n 0 = ⊥ := by
  rw [murphyColFilt_def]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]

/-- The terminal term `murphyColFilt R n (Fin.last _)` equals `⊤`. -/
@[simp] theorem murphyColFilt_last (n : ℕ) :
    murphyColFilt R n (Fin.last (Fintype.card (StdTableau n))) = ⊤ := by
  rw [murphyColFilt_def]; split_ifs with h
  · ext x; simp only [mem_murphyColLeIdeal_iff, Submodule.mem_top, iff_true]
    change x ∈ murphyStdColLe R
      (stdTableauEnum n ⟨Fintype.card (StdTableau n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
    rw [murphyStdColLe_last_eq_top]; trivial
  · exact absurd Fintype.card_pos h

/-- Expression of `murphyColFilt` in terms of strict-less column-Murphy ideals. -/
theorem murphyColFilt_eq_lt (n : ℕ) (i : Fin (Fintype.card (StdTableau n) + 1)) :
    murphyColFilt R n i =
      if h : i.1 < Fintype.card (StdTableau n) then murphyColLtIdeal R (stdTableauEnum n ⟨i.1, h⟩)
      else ⊤ := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, murphyColFilt_castSucc]
  · simp

/-- The row-Murphy filtration `murphyRowFilt R n` is antitone. -/
theorem murphyRowFilt_antitone (n : ℕ) : Antitone (murphyRowFilt R n) :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by
    rw [murphyRowFilt_succ, murphyRowFilt_castSucc]
    exact murphyRowGtIdeal_le_murphyRowGeIdeal R (stdTableauEnum n i)

/-- The column-Murphy filtration `murphyColFilt R n` is monotone. -/
theorem murphyColFilt_monotone (n : ℕ) : Monotone (murphyColFilt R n) :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ by
    rw [murphyColFilt_castSucc, murphyColFilt_succ]
    exact murphyColLtIdeal_le_murphyColLeIdeal R (stdTableauEnum n i)

/-! ### 5. Subquotient Specht Isomorphism -/

private theorem murphyColSymm_mul_murphyRowSymm_eq_partitionYoungSymmetrizerE {lam : n.Partition}
    (t : YoungTableau (YoungDiagram.ofPartition lam)) :
    murphyColSymm R t * murphyRowSymm R t = partitionYoungSymmetrizerE R t := by
  rw [murphyColSymm_def, murphyRowSymm_def, ← map_mul, permAlgCongr_def,
    partitionYoungSymmetrizerE_def, youngSymmetrizerE_def]

private theorem single_relabelPerm_mul_partitionYoungSymmetrizerE {lam : n.Partition}
    (T V : YoungTableau (YoungDiagram.ofPartition lam)) :
    MonoidAlgebra.single
        ((finCongr (YoungDiagram.card_ofPartition lam)).permCongr (YoungTableau.relabelPerm T V))
        (1 : R) * partitionYoungSymmetrizerE R T = partitionYoungElementE R V T := by
  rw [partitionYoungSymmetrizerE_def, partitionYoungElementE_def,
    youngElementE_eq_single_mul_youngSymmetrizerE, map_mul, ← permAlgCongr_def, permAlgCongr_single]

private theorem exists_right_of_leftStd_eq {B : StdBitableau n} {T : StdTableau n}
    (h : B.leftStd = T) :
    ∃ V : StandardYoungTableau (YoungDiagram.ofPartition T.shape),
      murphyColElem R B.toBitableau = murphyCol R V.toTableau T.tab.toTableau := by
  rcases B with ⟨_, _, right⟩; rw [StdBitableau.leftStd_def] at h; rcases T with ⟨_, _⟩; cases h
  exact ⟨right, by rw [murphyColElem_def, StdBitableau.toBitableau_def]⟩

/-- Annihilation of `murphyColElem R B.toBitableau * murphyRowSymm R T.tab.toTableau` when
`B.leftStd < T`. -/
theorem murphyColElem_mul_murphyRowSymm_eq_zero_of_lt {T : StdTableau n} {B : StdBitableau n}
    (h : B.leftStd < T) :
    murphyColElem R B.toBitableau * murphyRowSymm R T.tab.toTableau = 0 := by
  rw [murphyColElem_def, StdBitableau.toBitableau_def]
  have hrel : B.right.toTableau = YoungTableau.relabel
      (YoungTableau.relabelPerm B.left.toTableau B.right.toTableau) B.left.toTableau :=
    (YoungTableau.relabel_relabelPerm B.left.toTableau B.right.toTableau).symm
  rw [murphyCol_eq_mul_symm R hrel, smul_mul_assoc, mul_assoc]
  have hlt : (⟨B.shape, B.left⟩ : StdTableau n) < T := by rwa [← StdBitableau.leftStd_def]
  rw [murphyColSymm_mul_murphyRowSymm_eq_zero_of_lt (R := R) hlt, mul_zero, smul_zero]

/-- Product identity expressing `murphyCol R V T.tab.toTableau * murphyRowSymm R T.tab.toTableau`
as a sign multiple of `partitionYoungElementE R V T.tab.toTableau`. -/
theorem murphyCol_mul_murphyRowSymm_eq_sign_smul_partitionYoungElementE (T : StdTableau n)
    (V : YoungTableau (YoungDiagram.ofPartition T.shape)) :
    murphyCol R V T.tab.toTableau * murphyRowSymm R T.tab.toTableau =
      ((Perm.sign (YoungTableau.relabelPerm T.tab.toTableau V) : ℤ) : R) •
        partitionYoungElementE R V T.tab.toTableau := by
  have hrel : V = YoungTableau.relabel (YoungTableau.relabelPerm T.tab.toTableau V)
      T.tab.toTableau := (YoungTableau.relabel_relabelPerm T.tab.toTableau V).symm
  rw [murphyCol_eq_mul_symm R hrel, smul_mul_assoc, mul_assoc,
    murphyColSymm_mul_murphyRowSymm_eq_partitionYoungSymmetrizerE,
    single_relabelPerm_mul_partitionYoungSymmetrizerE]

/-- Right multiplication by `murphyRowSymm R T.tab.toTableau` annihilates `murphyColLtIdeal R T`. -/
theorem mul_murphyRowSymm_eq_zero_of_mem_murphyColLtIdeal (T : StdTableau n)
    {a : R[Perm (Fin n)]} (ha : a ∈ murphyColLtIdeal R T) :
    a * murphyRowSymm R T.tab.toTableau = 0 := by
  rw [mem_murphyColLtIdeal_iff, murphyStdColLt_def] at ha
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨B, hB, rfl⟩
    exact murphyColElem_mul_murphyRowSymm_eq_zero_of_lt R hB
  | zero => rw [zero_mul]
  | add _ _ _ _ ihx ihy => rw [add_mul, ihx, ihy, add_zero]
  | smul _ _ _ ih => rw [smul_mul_assoc, ih, smul_zero]

/-- Right multiplication by `murphyRowSymm R T.tab.toTableau` maps `murphyColLeIdeal R T` into
the Specht left ideal generated by `partitionYoungSymmetrizerE R T.tab.toTableau`. -/
theorem mul_murphyRowSymm_mem_leftIdealGenerated_of_mem_murphyColLeIdeal (T : StdTableau n)
    {a : R[Perm (Fin n)]} (ha : a ∈ murphyColLeIdeal R T) :
    a * murphyRowSymm R T.tab.toTableau ∈
      leftIdealGenerated R (partitionYoungSymmetrizerE R T.tab.toTableau) := by
  rw [mem_murphyColLeIdeal_iff, murphyStdColLe_def] at ha
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨B, hB, rfl⟩
    rcases lt_or_eq_of_le hB with hlt | heq
    · rw [murphyColElem_mul_murphyRowSymm_eq_zero_of_lt R hlt]; exact Submodule.zero_mem _
    · rcases exists_right_of_leftStd_eq R heq with ⟨V, hV⟩
      rw [hV, murphyCol_mul_murphyRowSymm_eq_sign_smul_partitionYoungElementE, Algebra.smul_def]
      exact (leftIdealGenerated R _).smul_mem _
        ((mem_leftIdealGenerated_iff).mpr
          ⟨_, single_relabelPerm_mul_partitionYoungSymmetrizerE R T.tab.toTableau V.toTableau⟩)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
  | smul _ _ _ ih =>
    rw [smul_mul_assoc, Algebra.smul_def]; exact (leftIdealGenerated R _).smul_mem _ ih

/-- Decomposition of `murphyStdColLe R T` as `murphyStdColLt R T` plus the `R`-span of
`murphyCol R V.toTableau T.tab.toTableau` over standard tableaux `V` of shape `T.shape`. -/
theorem murphyStdColLe_eq_sup_span_murphyCol (T : StdTableau n) :
    murphyStdColLe R T = murphyStdColLt R T ⊔ Submodule.span R
      {x | ∃ V : StandardYoungTableau (YoungDiagram.ofPartition T.shape),
        x = murphyCol R V.toTableau T.tab.toTableau} := by
  apply le_antisymm
  · rw [murphyStdColLe_def, Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    rcases lt_or_eq_of_le hB with hlt | heq
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨B, hlt, rfl⟩)
    · rcases exists_right_of_leftStd_eq R heq with ⟨V, hV⟩
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨V, hV⟩)
  · refine sup_le (murphyStdColLt_le_murphyStdColLe R T) (Submodule.span_le.mpr ?_)
    rintro _ ⟨V, rfl⟩
    refine Submodule.subset_span ⟨⟨T.shape, T.tab, V⟩, by rw [StdBitableau.leftStd_def], ?_⟩
    simp only [murphyColElem_def, StdBitableau.toBitableau_def]

private def murphyColLeToLeftIdeal (T : StdTableau n) :
    murphyColLeIdeal R T →ₗ[R[Perm (Fin n)]]
      leftIdealGenerated R (partitionYoungSymmetrizerE R T.tab.toTableau) where
  toFun a := ⟨a.1 * murphyRowSymm R T.tab.toTableau,
    mul_murphyRowSymm_mem_leftIdealGenerated_of_mem_murphyColLeIdeal R T a.2⟩
  map_add' a b := Subtype.ext (add_mul a.1 b.1 _)
  map_smul' c a := Subtype.ext (mul_assoc c a.1 _)

private def murphyColSubquotToLeftIdeal (T : StdTableau n) :
    (murphyColLeIdeal R T ⧸
        (murphyColLtIdeal R T).comap (murphyColLeIdeal R T).subtype) →ₗ[R[Perm (Fin n)]]
      leftIdealGenerated R (partitionYoungSymmetrizerE R T.tab.toTableau) :=
  ((murphyColLtIdeal R T).comap (murphyColLeIdeal R T).subtype).liftQ
    (murphyColLeToLeftIdeal R T) fun _ ha ↦
      LinearMap.mem_ker.mpr (Subtype.ext (mul_murphyRowSymm_eq_zero_of_mem_murphyColLtIdeal R T ha))

private theorem murphyColSubquotToLeftIdeal_injective (T : StdTableau n) :
    Function.Injective (murphyColSubquotToLeftIdeal R T) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ c =>
    -- Step 1: Decompose `c` modulo `murphyColLtIdeal R T` into the span of `murphyCol R V T`.
    have hc : c.1 ∈ murphyStdColLe R T := c.2
    rw [murphyStdColLe_eq_sup_span_murphyCol, Submodule.mem_sup] at hc
    rcases hc with ⟨a, ha, b, hb, hcab⟩
    have hbLe : b ∈ murphyColLeIdeal R T := by
      rw [mem_murphyColLeIdeal_iff, murphyStdColLe_eq_sup_span_murphyCol]
      exact Submodule.mem_sup_right hb
    have hmk_eq : (Submodule.Quotient.mk c : murphyColLeIdeal R T ⧸
          (murphyColLtIdeal R T).comap (murphyColLeIdeal R T).subtype) =
        Submodule.Quotient.mk ⟨b, hbLe⟩ := by
      rw [Submodule.Quotient.eq]; change (c.1 - b) ∈ murphyColLtIdeal R T
      rw [← hcab, add_sub_cancel_right]; exact ha
    -- Step 2: Expand `b` as a linear combination of `murphyCol R V T` and multiply by `a_T`.
    have hspan_range :
        {y : R[Perm (Fin n)] | ∃ V : StandardYoungTableau (YoungDiagram.ofPartition T.shape),
            y = murphyCol R V.toTableau T.tab.toTableau} =
          Set.range (fun V : StandardYoungTableau (YoungDiagram.ofPartition T.shape) ↦
            murphyCol R V.toTableau T.tab.toTableau) := by ext y; simp [eq_comm]
    rw [hspan_range, Submodule.mem_span_range_iff_exists_fun] at hb
    rcases hb with ⟨ω, hω⟩
    have hkerb : murphyColSubquotToLeftIdeal R T (Submodule.Quotient.mk ⟨b, hbLe⟩) = 0 := by
      rw [← hmk_eq]; exact LinearMap.mem_ker.mp hx
    have hbmul : b * murphyRowSymm R T.tab.toTableau = 0 := congrArg Subtype.val hkerb
    have hsum : ∑ V : StandardYoungTableau (YoungDiagram.ofPartition T.shape),
        (ω V * ((Perm.sign (YoungTableau.relabelPerm T.tab.toTableau V.toTableau) : ℤ) : R)) •
          standardPartitionYoungElementEBasis R T.tab.toTableau V = 0 := by
      apply Subtype.ext; push_cast
      simp only [standardPartitionYoungElementEBasis_apply, mul_smul,
        ← murphyCol_mul_murphyRowSymm_eq_sign_smul_partitionYoungElementE,
        ← smul_mul_assoc, ← Finset.sum_mul, hω, hbmul]
    -- Step 3: Conclude `ω = 0` from linear independence of `standardPartitionYoungElementEBasis`.
    have hlin := (standardPartitionYoungElementEBasis R T.tab.toTableau).linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    have hωzero : ∀ V, ω V = 0 := fun V ↦ by
      have hu : IsUnit
          ((Perm.sign (YoungTableau.relabelPerm T.tab.toTableau V.toTableau) : ℤ) : R) :=
        (Units.map (Int.castRingHom R).toMonoidHom
          (Perm.sign (YoungTableau.relabelPerm T.tab.toTableau V.toTableau))).isUnit
      exact hu.mul_left_eq_zero.mp (hlin _ hsum V)
    have hbzero : b = 0 := by rw [← hω]; simp [hωzero]
    have hb0 : (⟨b, hbLe⟩ : murphyColLeIdeal R T) = 0 := Subtype.ext hbzero
    rw [hmk_eq, hb0, Submodule.Quotient.mk_zero]

private theorem murphyColSubquotToLeftIdeal_surjective (T : StdTableau n) :
    Function.Surjective (murphyColSubquotToLeftIdeal R T) := by
  rintro ⟨_, hy⟩
  rcases (mem_leftIdealGenerated_iff).mp hy with ⟨b, rfl⟩
  have hself : murphyColSymm R T.tab.toTableau ∈ murphyColLeIdeal R T := by
    rw [mem_murphyColLeIdeal_iff, murphyStdColLe_def]
    refine Submodule.subset_span ⟨⟨T.shape, T.tab, T.tab⟩, by rw [StdBitableau.leftStd_def], ?_⟩
    simp only [murphyColElem_def, StdBitableau.toBitableau_def, murphyCol_self]
  refine ⟨Submodule.Quotient.mk ⟨b * murphyColSymm R T.tab.toTableau,
    (murphyColLeIdeal R T).smul_mem b hself⟩, Subtype.ext ?_⟩
  change (b * murphyColSymm R T.tab.toTableau) * murphyRowSymm R T.tab.toTableau =
    b * partitionYoungSymmetrizerE R T.tab.toTableau
  rw [mul_assoc, murphyColSymm_mul_murphyRowSymm_eq_partitionYoungSymmetrizerE]

private theorem murphyColSubquotToLeftIdeal_bijective (T : StdTableau n) :
    Function.Bijective (murphyColSubquotToLeftIdeal R T) :=
  ⟨murphyColSubquotToLeftIdeal_injective R T, murphyColSubquotToLeftIdeal_surjective R T⟩

/-- Explicit left `R[S_n]`-module isomorphism from the column-Murphy subquotient at `T` onto the
Specht left ideal `R[S_n] · E_T`, given by right multiplication by the row symmetrizer of `T`. -/
def murphyColSubquotEquivLeftIdeal (T : StdTableau n) :
    (murphyColLeIdeal R T ⧸
        (murphyColLtIdeal R T).comap (murphyColLeIdeal R T).subtype) ≃ₗ[R[Perm (Fin n)]]
      leftIdealGenerated R (partitionYoungSymmetrizerE R T.tab.toTableau) :=
  LinearEquiv.ofBijective (murphyColSubquotToLeftIdeal R T)
    (murphyColSubquotToLeftIdeal_bijective R T)

/-- Action of `murphyColSubquotEquivLeftIdeal R T` on a quotient class in `R[Perm (Fin n)]`. -/
@[simp] theorem murphyColSubquotEquivLeftIdeal_apply_mk (T : StdTableau n)
    (a : murphyColLeIdeal R T) :
    ((murphyColSubquotEquivLeftIdeal R T (Submodule.Quotient.mk a) :
        leftIdealGenerated R (partitionYoungSymmetrizerE R T.tab.toTableau)) : R[Perm (Fin n)]) =
      (a : R[Perm (Fin n)]) * murphyRowSymm R T.tab.toTableau := by rfl

/-- Left `R[S_n]`-module isomorphism from the column-Murphy subquotient at `T` to the Specht
module of shape `T.shape`. -/
def murphyColSubquotEquivSpecht (T : StdTableau n) :
    (murphyColLeIdeal R T ⧸
        (murphyColLtIdeal R T).comap (murphyColLeIdeal R T).subtype) ≃ₗ[R[Perm (Fin n)]]
      _root_.Representation.asModule (spechtModule (R := R) T.shape).ρ :=
  (murphyColSubquotEquivLeftIdeal R T).trans (spechtModuleLeftIdealEquiv R T.tab.toTableau).symm

/-- Definitional unfolding of `murphyColSubquotEquivSpecht`. -/
theorem murphyColSubquotEquivSpecht_def (T : StdTableau n) :
    murphyColSubquotEquivSpecht R T =
      (murphyColSubquotEquivLeftIdeal R T).trans
        (spechtModuleLeftIdealEquiv R T.tab.toTableau).symm := by rfl

/-- Transport a subquotient `P ⧸ Q.comap P.subtype` along equalities of submodules `P₁ = P₂` and
`Q₁ = Q₂`. -/
def subquotEquivOfEq {A : Type*} [Ring A] {M : Type*} [AddCommGroup M] [Module A M]
    {P₁ P₂ Q₁ Q₂ : Submodule A M} (hP : P₁ = P₂) (hQ : Q₁ = Q₂) :
    (P₁ ⧸ Q₁.comap P₁.subtype) ≃ₗ[A] (P₂ ⧸ Q₂.comap P₂.subtype) := by
  subst hP; subst hQ; exact LinearEquiv.refl A _

/-- Definitional unfolding of `subquotEquivOfEq`. -/
theorem subquotEquivOfEq_def {A : Type*} [Ring A] {M : Type*} [AddCommGroup M] [Module A M]
    {P₁ P₂ Q₁ Q₂ : Submodule A M} (hP : P₁ = P₂) (hQ : Q₁ = Q₂) :
    subquotEquivOfEq (A := A) (M := M) hP hQ = by
      subst hP; subst hQ; exact LinearEquiv.refl A _ := by
  rw [subquotEquivOfEq]

/-- Action of `subquotEquivOfEq` on a quotient representative. -/
@[simp] theorem subquotEquivOfEq_apply_mk {A : Type*} [Ring A] {M : Type*} [AddCommGroup M]
    [Module A M] {P₁ P₂ Q₁ Q₂ : Submodule A M} (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (x : P₁) :
    subquotEquivOfEq (A := A) (M := M) hP hQ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1, hP ▸ x.2⟩ := by
  subst hP; subst hQ; rfl

/-- Left `R[S_n]`-module isomorphism identifying the `i`-th subquotient of the column-Murphy
filtration with the Specht module of shape `(stdTableauEnum n i).shape`. -/
def murphyColFiltSubquotEquivSpecht (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    (murphyColFilt R n i.succ ⧸
        (murphyColFilt R n i.castSucc).comap (murphyColFilt R n i.succ).subtype) ≃ₗ[
      R[Perm (Fin n)]]
      _root_.Representation.asModule (spechtModule (R := R) (stdTableauEnum n i).shape).ρ :=
  (subquotEquivOfEq (murphyColFilt_succ R n i) (murphyColFilt_castSucc R n i)).trans
    (murphyColSubquotEquivSpecht R (stdTableauEnum n i))

/-- Definitional unfolding of `murphyColFiltSubquotEquivSpecht`. -/
theorem murphyColFiltSubquotEquivSpecht_def (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    murphyColFiltSubquotEquivSpecht R n i =
      (subquotEquivOfEq (murphyColFilt_succ R n i) (murphyColFilt_castSucc R n i)).trans
        (murphyColSubquotEquivSpecht R (stdTableauEnum n i)) := by
  rw [murphyColFiltSubquotEquivSpecht]

/-- Explicit elementwise action of `spechtModuleLeftIdealEquiv` composed with
`murphyColFiltSubquotEquivSpecht`. -/
theorem coe_spechtModuleLeftIdealEquiv_murphyColFiltSubquotEquivSpecht_mk (n : ℕ)
    (i : Fin (Fintype.card (StdTableau n))) (a : murphyColFilt R n i.succ) :
    (spechtModuleLeftIdealEquiv R (stdTableauEnum n i).tab.toTableau
        (murphyColFiltSubquotEquivSpecht R n i (Submodule.Quotient.mk a)) : R[Perm (Fin n)]) =
      (a : R[Perm (Fin n)]) * murphyRowSymm R (stdTableauEnum n i).tab.toTableau := by
  rw [murphyColFiltSubquotEquivSpecht, LinearEquiv.trans_apply, subquotEquivOfEq_apply_mk,
    murphyColSubquotEquivSpecht_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    murphyColSubquotEquivLeftIdeal_apply_mk]

end MurphySpans

/-! ### 6. Characteristic-Zero Composition Series -/

section CompositionSeries

variable (K : Type*) [Field K] [CharZero K]

/-- Over any characteristic-zero field `K`, each subquotient of the column-Murphy filtration is a
simple left `K[S_n]`-module. -/
theorem isSimpleModule_murphyColFilt_subquot (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    IsSimpleModule K[Perm (Fin n)]
      (murphyColFilt K n i.succ ⧸
        (murphyColFilt K n i.castSucc).comap (murphyColFilt K n i.succ).subtype) :=
  (murphyColFiltSubquotEquivSpecht K n i).isSimpleModule_iff.mpr
    (isSimpleModule_spechtModule_of_charZero K (stdTableauEnum n i).shape)

private theorem covBy_of_le_of_isSimpleModule_quot {A : Type*} [Ring A] {M : Type*}
    [AddCommGroup M] [Module A M] {N P : Submodule A M} (hle : N ≤ P)
    (hsimple : IsSimpleModule A (P ⧸ N.comap P.subtype)) : CovBy N P := by
  have hcoatom : IsCoatom (N.comap P.subtype) := isSimpleModule_iff_isCoatom.mp hsimple
  refine ⟨lt_of_le_of_ne hle fun hEq ↦
      hcoatom.1 (by rw [hEq]; exact Submodule.comap_subtype_self P), fun Q hNQ hQP ↦ ?_⟩
  have hlt : N.comap P.subtype < Q.comap P.subtype :=
    lt_of_le_of_ne (Submodule.comap_mono hNQ.le) fun hEq ↦ hNQ.ne (le_antisymm hNQ.le fun x hxQ ↦
      by have hmem : (⟨x, hQP.le hxQ⟩ : P) ∈ Q.comap P.subtype := hxQ; rwa [← hEq] at hmem)
  exact hQP.ne (le_antisymm hQP.le fun x hxP ↦ by
    have : (⟨x, hxP⟩ : P) ∈ Q.comap P.subtype := by rw [hcoatom.2 _ hlt]; trivial
    exact this)

/-- Over any characteristic-zero field `K`, each step of the column-Murphy filtration is a covering
relation in the lattice of left ideals of `K[S_n]`. -/
theorem covBy_murphyColFilt (n : ℕ) (i : Fin (Fintype.card (StdTableau n))) :
    CovBy (murphyColFilt K n i.castSucc) (murphyColFilt K n i.succ) :=
  covBy_of_le_of_isSimpleModule_quot (murphyColFilt_monotone K n i.castSucc_le_succ)
    (isSimpleModule_murphyColFilt_subquot K n i)

/-- Over any characteristic-zero field `K`, the column-Murphy filtration is a composition series of
the regular left `K[S_n]`-module. -/
def murphyColCompositionSeries (n : ℕ) :
    CompositionSeries (Submodule K[Perm (Fin n)] K[Perm (Fin n)]) where
  length := Fintype.card (StdTableau n)
  toFun := murphyColFilt K n
  step := covBy_murphyColFilt K n

/-- Length of `murphyColCompositionSeries K n`. -/
@[simp] theorem murphyColCompositionSeries_length (n : ℕ) :
    (murphyColCompositionSeries K n).length = Fintype.card (StdTableau n) := by rfl

/-- Evaluation of `murphyColCompositionSeries K n` at index `i`. -/
@[simp] theorem murphyColCompositionSeries_apply (n : ℕ)
    (i : Fin ((murphyColCompositionSeries K n).length + 1)) :
    murphyColCompositionSeries K n i =
      murphyColFilt K n (i.cast (by rw [murphyColCompositionSeries_length])) := by rfl

/-- The head of `murphyColCompositionSeries K n` is `⊥`. -/
@[simp] theorem murphyColCompositionSeries_head (n : ℕ) :
    (murphyColCompositionSeries K n).head = ⊥ := by
  change murphyColFilt K n 0 = ⊥; exact murphyColFilt_zero K n

/-- The last term of `murphyColCompositionSeries K n` is `⊤`. -/
@[simp] theorem murphyColCompositionSeries_last (n : ℕ) :
    (murphyColCompositionSeries K n).last = ⊤ := by
  change murphyColFilt K n (Fin.last _) = ⊤; exact murphyColFilt_last K n

end CompositionSeries

end

end PaperLib.RepresentationTheory.SymmetricGroup
