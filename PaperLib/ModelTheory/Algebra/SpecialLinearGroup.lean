/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import TauCeti.GroupTheory.CSA
public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.ModelTheory.Algebra.Group.Basic

import Mathlib.GroupTheory.CoprodI
import PaperLib.FieldTheory.IsAlgClosed.AxGrothendieck

/-!
# Model Theory and Structural Properties of `SL₂`

This module develops the first-order interpretation of `SL₂(R)` inside a commutative ring `R`,
together with structural group-theoretic properties of `SL₂` in characteristic `2` and over
algebraic extensions of finite fields. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `FirstOrder.Ring.entryOffset`: row-major offset `2 * i + j` of a `2 × 2` matrix entry `(i, j)`.
* `FirstOrder.Ring.sl2VarMap`: variable relabeling mapping free and bound group variables to their
  four matrix-entry ring variables.
* `FirstOrder.Ring.sl2TupleExpand`: row-major expansion of an `n`-tuple in `SL(2, R)` to a
  `(4 * n)`-tuple in `R`.
* `FirstOrder.Ring.sl2TranslateTerm`: entrywise translation of a `Language.group` term into four
  `Language.ring` terms.
* `FirstOrder.Ring.sl2TranslateBoundedFormula`: four-coordinate translation of a `Language.group`
  bounded formula into a `Language.ring` bounded formula with determinant-`1` guards on quantifiers.
* `FirstOrder.Ring.sl2TranslateSentence`: translation of a `Language.group` sentence into an
  equivalent `Language.ring` sentence.

## Main results

* `FirstOrder.Ring.realize_sl2TranslateTerm`,
  `FirstOrder.Ring.realize_sl2TranslateBoundedFormula_iff`,
  `FirstOrder.Ring.realize_sl2TranslateSentence_iff`: semantic reduction from `SL(2, R)` in
  `Language.group` to `R` in `Language.ring`.
* `FirstOrder.Ring.elementarilyEquivalent_specialLinearGroup_two`: elementary equivalence of
  commutative rings transfers to elementary equivalence of their `SL₂` groups.
* `FirstOrder.Field.elementarilyEquivalent_specialLinearGroup_two_of_charP`: any two algebraically
  closed fields of the same characteristic `p` have elementarily equivalent `SL₂` groups.
* `Matrix.SpecialLinearGroup.exists_conj_diag_or_transvection_of_charTwo`: every nonidentity
  element of `SL(2, F)` over an algebraically closed field `F` of characteristic `2` is conjugate
  either to a nontrivial diagonal matrix or to the standard transvection.
* `Matrix.SpecialLinearGroup.isCommTransitive_of_charTwo`: `SL(2, F)` is commutative transitive for
  every field `F` of characteristic `2`.
* `Matrix.SpecialLinearGroup.not_isCommTransitive_rat`: sharpness counterexample showing `SL(2, ℚ)`
  is not commutative transitive.
* `Matrix.SpecialLinearGroup.isICC_of_isAlgClosed_charTwo`: `SL(2, F)` has the
  infinite-conjugacy-class (ICC) property for every algebraically closed field `F` of
  characteristic `2`.
* `Matrix.SpecialLinearGroup.isLocallyFinite_of_isAlgebraic`: `SL(n, K)` is locally finite for
  every algebraic extension `K` of a finite field `k`.
* `Matrix.SpecialLinearGroup.exists_injective_freeGroup_of_transcendental_charTwo`: any
  commutative `ZMod 2`-algebra containing an element transcendental over `ZMod 2` admits an
  injective group homomorphism `FreeGroup (Fin 2) →* SL(2, L)`.

## References

* W. Hodges, *Model Theory* (1993), Encyclopedia of Mathematics and its Applications 42, Ch. 5,
  §5.3 (Theorem 5.3.2) & Appendix A.5, doi:10.1017/cbo9780511551574, ISBN 978-0-521-30442-9.
* A. Borovik and A. Nesin, *Groups of Finite Morley Rank* (1994), Oxford University Press,
  doi:10.1093/oso/9780198534457.001.0001.
* B. Poizat, *Stable Groups* (2001), Mathematical Surveys and Monographs 87, American Mathematical
  Society, doi:10.1090/surv/087.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Ch. 1, §1.3 & Ch. 3, §3.2, doi:10.1017/cbo9781139015417.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. V, Sections 1--2 &
  Ch. XIII, Section 9, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag, Ch. III,
  Section 12 (Proposition 12.2) & Ch. IV, ISBN 3-540-07642-5.

## Tags

model theory, special linear group, elementary equivalence, commutative transitivity, ICC group,
locally finite group, free subgroup, ping-pong lemma
-/

public section

open FirstOrder FirstOrder.Language Matrix
open scoped Cardinal MatrixGroups

/-! ### 1. First-Order Interpretation and Elementary Equivalence of `SL₂(R)` -/

namespace FirstOrder.Ring

section SL2Translation

/-- Row-major offset `2 * i + j ∈ {0, 1, 2, 3}` of a `2 × 2` matrix entry `(i, j)`. -/
def entryOffset (i j : Fin 2) : ℕ := 2 * i.val + j.val

/-- Definitional equation for `entryOffset`. -/
theorem entryOffset_def (i j : Fin 2) : entryOffset i j = 2 * i.val + j.val := by rfl

/-- Variable relabeling sending free group variable entries `(a, i, j)` to free ring variables
and bound group variable entries `(k, i, j)` to bound ring variables `4 * k + 2 * i + j`. -/
def sl2VarMap (α : Type*) (n : ℕ) :
    (α ⊕ Fin n) × Fin 2 × Fin 2 → (α × Fin 2 × Fin 2) ⊕ Fin (4 * n)
  | (.inl a, i, j) => .inl (a, i, j)
  | (.inr k, i, j) => .inr ⟨4 * k.val + entryOffset i j, by
      have := k.isLt; have := i.isLt; have := j.isLt; simp only [entryOffset]; omega⟩

@[simp]
theorem sl2VarMap_inl (α : Type*) (n : ℕ) (a : α) (i j : Fin 2) :
    sl2VarMap α n (.inl a, i, j) = .inl (a, i, j) := by rfl

@[simp]
theorem sl2VarMap_inr (α : Type*) (n : ℕ) (k : Fin n) (i j : Fin 2) :
    sl2VarMap α n (.inr k, i, j) =
      .inr ⟨4 * k.val + entryOffset i j, by
        have := k.isLt; have := i.isLt; have := j.isLt; simp only [entryOffset]; omega⟩ := by rfl

/-- Expand a tuple of `n` matrices in `SL(2, R)` into a `4 * n`-tuple of ring entries in row-major
order `(g 0 0, g 0 1, g 1 0, g 1 1)` for each matrix `g`. -/
def sl2TupleExpand {R : Type*} [CommRing R] {n : ℕ} (xs : Fin n → SL(2, R)) :
    Fin (4 * n) → R := fun k ↦
  let g := xs ⟨k.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
  match k.val % 4 with | 0 => g 0 0 | 1 => g 0 1 | 2 => g 1 0 | _ => g 1 1

/-- Definitional equation for `sl2TupleExpand`. -/
theorem sl2TupleExpand_def {R : Type*} [CommRing R] {n : ℕ} (xs : Fin n → SL(2, R))
    (k : Fin (4 * n)) :
    sl2TupleExpand xs k =
      let g := xs ⟨k.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
      match k.val % 4 with | 0 => g 0 0 | 1 => g 0 1 | 2 => g 1 0 | _ => g 1 1 := by rfl

/-- Translate a `Language.group` term into its four matrix-entry terms in `Language.ring`,
representing each group variable `x` by its four coordinate variables `(x, i, j)`. -/
def sl2TranslateTerm {β : Type*} :
    Language.group.Term β → Fin 2 → Fin 2 → Language.ring.Term (β × Fin 2 × Fin 2)
  | .var x => fun i j ↦ Term.var (x, i, j)
  | .func .one _ => fun i j ↦ if i = j then 1 else 0
  | .func .inv ts =>
    let M := sl2TranslateTerm (ts 0)
    fun i j ↦ match i, j with
      | 0, 0 => M 1 1 | 0, 1 => -(M 0 1) | 1, 0 => -(M 1 0) | 1, 1 => M 0 0
  | .func .mul ts =>
    let M := sl2TranslateTerm (ts 0); let N := sl2TranslateTerm (ts 1)
    fun i j ↦ M i 0 * N 0 j + M i 1 * N 1 j

@[simp]
theorem sl2TranslateTerm_var {β : Type*} (x : β) (i j : Fin 2) :
    sl2TranslateTerm (Term.var x) i j = Term.var (x, i, j) := by rfl

@[simp]
theorem sl2TranslateTerm_one {β : Type*} (i j : Fin 2) :
    sl2TranslateTerm (1 : Language.group.Term β) i j = if i = j then 1 else 0 := by rfl

@[simp]
theorem sl2TranslateTerm_mul {β : Type*} (t₁ t₂ : Language.group.Term β) (i j : Fin 2) :
    sl2TranslateTerm (t₁ * t₂) i j =
      sl2TranslateTerm t₁ i 0 * sl2TranslateTerm t₂ 0 j +
        sl2TranslateTerm t₁ i 1 * sl2TranslateTerm t₂ 1 j := by rfl

@[simp]
theorem sl2TranslateTerm_inv {β : Type*} (t : Language.group.Term β) (i j : Fin 2) :
    sl2TranslateTerm (t⁻¹) i j =
      match i, j with
      | 0, 0 => sl2TranslateTerm t 1 1
      | 0, 1 => -(sl2TranslateTerm t 0 1)
      | 1, 0 => -(sl2TranslateTerm t 1 0)
      | 1, 1 => sl2TranslateTerm t 0 0 := by rfl

/-- Translate a bounded formula in `Language.group` with `n` bound variables into a bounded formula
in `Language.ring` with `4 * n` bound variables, restricting each quantified quadruple to have
determinant `1`. -/
def sl2TranslateBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, Language.group.BoundedFormula α n →
      Language.ring.BoundedFormula (α × Fin 2 × Fin 2) (4 * n)
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    let T₁ (i j : Fin 2) := (sl2TranslateTerm t₁ i j).relabel (sl2VarMap α n)
    let T₂ (i j : Fin 2) := (sl2TranslateTerm t₂ i j).relabel (sl2VarMap α n)
    ((T₁ 0 0 =' T₂ 0 0) ⊓ (T₁ 0 1 =' T₂ 0 1)) ⊓ ((T₁ 1 0 =' T₂ 1 0) ⊓ (T₁ 1 1 =' T₂ 1 1))
  | _, .rel r _ => Empty.elim r
  | _, .imp φ₁ φ₂ => (sl2TranslateBoundedFormula φ₁).imp (sl2TranslateBoundedFormula φ₂)
  | n, .all φ =>
    let detEq : Language.ring.BoundedFormula (α × Fin 2 × Fin 2) (4 * (n + 1)) :=
      (Term.var (.inr ⟨4 * n, by omega⟩) * Term.var (.inr ⟨4 * n + 3, by omega⟩) +
        -(Term.var (.inr ⟨4 * n + 1, by omega⟩) * Term.var (.inr ⟨4 * n + 2, by omega⟩))) =' 1
    ∀' ∀' ∀' ∀' (detEq.imp (sl2TranslateBoundedFormula φ))

@[simp]
theorem sl2TranslateBoundedFormula_falsum {α : Type*} {n : ℕ} :
    sl2TranslateBoundedFormula (BoundedFormula.falsum : Language.group.BoundedFormula α n) =
      BoundedFormula.falsum := by rfl

@[simp]
theorem sl2TranslateBoundedFormula_equal {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.group.Term (α ⊕ Fin n)) :
    sl2TranslateBoundedFormula (BoundedFormula.equal t₁ t₂) =
      let T₁ (i j : Fin 2) := (sl2TranslateTerm t₁ i j).relabel (sl2VarMap α n)
      let T₂ (i j : Fin 2) := (sl2TranslateTerm t₂ i j).relabel (sl2VarMap α n)
      ((T₁ 0 0 =' T₂ 0 0) ⊓ (T₁ 0 1 =' T₂ 0 1)) ⊓
        ((T₁ 1 0 =' T₂ 1 0) ⊓ (T₁ 1 1 =' T₂ 1 1)) := by rfl

@[simp]
theorem sl2TranslateBoundedFormula_rel {α : Type*} {n l : ℕ}
    (r : Language.group.Relations l) (ts : Fin l → Language.group.Term (α ⊕ Fin n)) :
    sl2TranslateBoundedFormula (BoundedFormula.rel r ts) = Empty.elim r := by rfl

@[simp]
theorem sl2TranslateBoundedFormula_imp {α : Type*} {n : ℕ}
    (φ₁ φ₂ : Language.group.BoundedFormula α n) :
    sl2TranslateBoundedFormula (φ₁.imp φ₂) =
      (sl2TranslateBoundedFormula φ₁).imp (sl2TranslateBoundedFormula φ₂) := by rfl

@[simp]
theorem sl2TranslateBoundedFormula_all {α : Type*} {n : ℕ}
    (φ : Language.group.BoundedFormula α (n + 1)) :
    sl2TranslateBoundedFormula (BoundedFormula.all φ) =
      let detEq : Language.ring.BoundedFormula (α × Fin 2 × Fin 2) (4 * (n + 1)) :=
        (Term.var (.inr ⟨4 * n, by omega⟩) * Term.var (.inr ⟨4 * n + 3, by omega⟩) +
          -(Term.var (.inr ⟨4 * n + 1, by omega⟩) * Term.var (.inr ⟨4 * n + 2, by omega⟩))) =' 1
      ∀' ∀' ∀' ∀' (detEq.imp (sl2TranslateBoundedFormula φ)) := by rfl

/-- Translate a `Language.group` sentence into an equivalent `Language.ring` sentence describing
the same first-order statement in `SL₂`. -/
def sl2TranslateSentence (φ : Language.group.Sentence) : Language.ring.Sentence :=
  Formula.relabel (fun p ↦ Empty.elim p.1) (sl2TranslateBoundedFormula φ)

/-- Definitional equation for `sl2TranslateSentence`. -/
theorem sl2TranslateSentence_def (φ : Language.group.Sentence) :
    sl2TranslateSentence φ =
      Formula.relabel (fun p ↦ Empty.elim p.1) (sl2TranslateBoundedFormula φ) := by rfl

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Evaluating the four translated ring terms of a `Language.group` term recovers the four matrix
entries of its group realization in `SL(2, R)`. -/
theorem realize_sl2TranslateTerm {R β : Type*} [CommRing R] [CompatibleRing R]
    (v : β → SL(2, R)) (t : Language.group.Term β) (i j : Fin 2) :
    (sl2TranslateTerm t i j).realize (fun p ↦ (v p.1) p.2.1 p.2.2) = (t.realize v) i j := by
  induction t generalizing i j with
  | var x => rfl
  | func f ts ih =>
    rw [Term.realize_func]
    cases f with
    | one =>
      rw [TauCeti.Group.funMap_one]
      change (if i = j then (1 : Language.ring.Term _) else 0).realize _ =
        ((1 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) i j
      split_ifs with hij <;> simp [hij]
    | inv =>
      rw [TauCeti.Group.funMap_inv, SpecialLinearGroup.SL2_inv_expl ((ts 0).realize v)]
      fin_cases i <;> fin_cases j <;> simp [sl2TranslateTerm, ih]
    | mul =>
      rw [TauCeti.Group.funMap_mul]
      simp only [sl2TranslateTerm, realize_add, realize_mul, ih,
        SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Coordinate evaluation of `sl2TupleExpand` recovers the `(i, j)`-entry of the `k`-th matrix. -/
theorem sl2TupleExpand_eval {R : Type*} [CommRing R] {n : ℕ}
    (xs : Fin n → SL(2, R)) (k : Fin n) (i j : Fin 2) :
    sl2TupleExpand xs ⟨4 * k.val + entryOffset i j, by
      have := k.isLt; have := i.isLt; have := j.isLt; simp only [entryOffset]; omega⟩ =
      (xs k) i j := by
  fin_cases i <;> fin_cases j <;> simp [sl2TupleExpand, entryOffset, Nat.mul_add_div]

private abbrev snoc4 {R : Type*} {m : ℕ} (ys : Fin m → R) (a b c d : R) :
    Fin (m + 1 + 1 + 1 + 1) → R :=
  Fin.snoc (α := fun _ ↦ R)
    (Fin.snoc (α := fun _ ↦ R) (Fin.snoc (α := fun _ ↦ R) (Fin.snoc (α := fun _ ↦ R) ys a) b) c) d

private lemma snoc4_apply_lt {R : Type*} {m : ℕ} (ys : Fin m → R) (a b c d : R) {k : ℕ}
    (hk : k < m) : snoc4 ys a b c d ⟨k, by omega⟩ = ys ⟨k, hk⟩ := by
  rw [show (⟨k, by omega⟩ : Fin (m + 1 + 1 + 1 + 1)) =
      (((⟨k, hk⟩ : Fin m).castSucc).castSucc).castSucc.castSucc from rfl,
    snoc4, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private lemma snoc4_apply_0 {R : Type*} {m : ℕ} (ys : Fin m → R) (a b c d : R) :
    snoc4 ys a b c d ⟨m, by omega⟩ = a := by
  rw [show (⟨m, _⟩ : Fin _) = (((Fin.last m).castSucc).castSucc).castSucc from rfl,
    snoc4, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma snoc4_apply_1 {R : Type*} {m : ℕ} (ys : Fin m → R) (a b c d : R) :
    snoc4 ys a b c d ⟨m + 1, by omega⟩ = b := by
  rw [show (⟨m + 1, _⟩ : Fin _) = ((Fin.last (m + 1)).castSucc).castSucc from rfl,
    snoc4, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma snoc4_apply_2 {R : Type*} {m : ℕ} (ys : Fin m → R) (a b c d : R) :
    snoc4 ys a b c d ⟨m + 2, by omega⟩ = c := by
  rw [show (⟨m + 2, _⟩ : Fin _) = (Fin.last (m + 2)).castSucc from rfl,
    snoc4, Fin.snoc_castSucc, Fin.snoc_last]

private lemma snoc4_apply_3 {R : Type*} {m : ℕ} (ys : Fin m → R) (a b c d : R) :
    snoc4 ys a b c d ⟨m + 3, by omega⟩ = d := by
  rw [show (⟨m + 3, _⟩ : Fin _) = Fin.last (m + 3) from rfl, snoc4, Fin.snoc_last]

private lemma snoc4_det {R : Type*} [CommRing R] {m : ℕ} (ys : Fin (4 * m) → R) (a b c d : R) :
    (snoc4 ys a b c d ⟨4 * m, by omega⟩ * snoc4 ys a b c d ⟨4 * m + 3, by omega⟩ +
      -(snoc4 ys a b c d ⟨4 * m + 1, by omega⟩ * snoc4 ys a b c d ⟨4 * m + 2, by omega⟩) = 1) ↔
      a * d + -(b * c) = 1 := by
  rw [snoc4_apply_0, snoc4_apply_1, snoc4_apply_2, snoc4_apply_3]

private lemma sl2TupleExpand_snoc {R : Type*} [CommRing R] {n : ℕ}
    (xs : Fin n → SL(2, R)) (g : SL(2, R)) :
    snoc4 (sl2TupleExpand xs) ((g : Matrix (Fin 2) (Fin 2) R) 0 0)
      ((g : Matrix (Fin 2) (Fin 2) R) 0 1) ((g : Matrix (Fin 2) (Fin 2) R) 1 0)
      ((g : Matrix (Fin 2) (Fin 2) R) 1 1) = sl2TupleExpand (Fin.snoc xs g) := by
  funext ⟨k, hk⟩
  have hk4 : k < 4 * n + 4 := by change k < 4 * (n + 1) at hk; omega
  by_cases hlt : k < 4 * n
  · rw [show (⟨k, hk⟩ : Fin (4 * n + 1 + 1 + 1 + 1)) = ⟨k, by omega⟩ from rfl,
      snoc4_apply_lt (sl2TupleExpand xs) _ _ _ _ hlt]
    simp only [sl2TupleExpand]
    have hq : k / 4 < n := Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by omega)
    rw [show (⟨k / 4, _⟩ : Fin (n + 1)) = (⟨k / 4, hq⟩ : Fin n).castSucc from rfl,
      Fin.snoc_castSucc]
  · rcases (by omega : k = 4 * n ∨ k = 4 * n + 1 ∨ k = 4 * n + 2 ∨ k = 4 * n + 3) with
      rfl | rfl | rfl | rfl
    · rw [show (⟨4 * n, hk⟩ : Fin _) = ⟨4 * n, by omega⟩ from rfl, snoc4_apply_0]
      simp only [sl2TupleExpand, show (4 * n) / 4 = n by omega, show (4 * n) % 4 = 0 by omega]
      rw [show (⟨n, _⟩ : Fin (n + 1)) = Fin.last n from rfl, Fin.snoc_last]
    · rw [show (⟨4 * n + 1, hk⟩ : Fin _) = ⟨4 * n + 1, by omega⟩ from rfl, snoc4_apply_1]
      simp only [sl2TupleExpand, show (4 * n + 1) / 4 = n by omega,
        show (4 * n + 1) % 4 = 1 by omega]
      rw [show (⟨n, _⟩ : Fin (n + 1)) = Fin.last n from rfl, Fin.snoc_last]
    · rw [show (⟨4 * n + 2, hk⟩ : Fin _) = ⟨4 * n + 2, by omega⟩ from rfl, snoc4_apply_2]
      simp only [sl2TupleExpand, show (4 * n + 2) / 4 = n by omega,
        show (4 * n + 2) % 4 = 2 by omega]
      rw [show (⟨n, _⟩ : Fin (n + 1)) = Fin.last n from rfl, Fin.snoc_last]
    · rw [show (⟨4 * n + 3, hk⟩ : Fin _) = ⟨4 * n + 3, by omega⟩ from rfl, snoc4_apply_3]
      simp only [sl2TupleExpand, show (4 * n + 3) / 4 = n by omega,
        show (4 * n + 3) % 4 = 3 by omega]
      rw [show (⟨n, _⟩ : Fin (n + 1)) = Fin.last n from rfl, Fin.snoc_last]

/-- Semantic reduction for bounded formulas: a `Language.group` bounded formula holds in `SL(2, R)`
if and only if its four-coordinate translation holds in `R`. -/
theorem realize_sl2TranslateBoundedFormula_iff {R α : Type*} [CommRing R] [CompatibleRing R]
    {n : ℕ} (φ : Language.group.BoundedFormula α n) (v : α → SL(2, R)) (xs : Fin n → SL(2, R)) :
    (sl2TranslateBoundedFormula φ).Realize
      (fun p ↦ ((v p.1 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) p.2.1 p.2.2)
      (sl2TupleExpand xs) ↔ φ.Realize v xs := by
  revert xs
  induction φ with
  | falsum => intro xs; simp [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    rename_i m; intro xs
    have hcomp :
        Sum.elim (fun p : α × Fin 2 × Fin 2 ↦
            ((v p.1 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) p.2.1 p.2.2)
          (sl2TupleExpand xs) ∘ sl2VarMap α m =
        fun p ↦ ((Sum.elim v xs p.1 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) p.2.1 p.2.2 := by
      funext ⟨x, i, j⟩; cases x with | inl a => rfl | inr k => exact sl2TupleExpand_eval xs k i j
    simp only [sl2TranslateBoundedFormula, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, hcomp, realize_sl2TranslateTerm,
      BoundedFormula.Realize]
    rw [SpecialLinearGroup.ext_iff]
    refine ⟨fun ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ i j ↦ by fin_cases i <;> fin_cases j <;> assumption,
      fun h ↦ ⟨⟨h 0 0, h 0 1⟩, ⟨h 1 0, h 1 1⟩⟩⟩
  | rel r _ => exact Empty.elim r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs; simp only [sl2TranslateBoundedFormula, BoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
  | all φ ih =>
    rename_i m; intro xs
    simp only [sl2TranslateBoundedFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_neg, realize_one,
      Term.realize_var, Sum.elim_inr]
    constructor
    · intro h g
      have hdet : (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 +
          -((g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0) = 1 := by
        have hg := g.det_coe; rw [Matrix.det_fin_two] at hg; simpa [sub_eq_add_neg] using hg
      have hreal := h ((g : Matrix (Fin 2) (Fin 2) R) 0 0) ((g : Matrix (Fin 2) (Fin 2) R) 0 1)
        ((g : Matrix (Fin 2) (Fin 2) R) 1 0) ((g : Matrix (Fin 2) (Fin 2) R) 1 1)
        ((snoc4_det (sl2TupleExpand xs) _ _ _ _).mpr hdet)
      exact (ih (Fin.snoc xs g)).mp
        (Eq.mp (congrArg _ (sl2TupleExpand_snoc xs g)) hreal)
    · intro h a b c d hdet
      have hdet' := (snoc4_det (sl2TupleExpand xs) a b c d).mp hdet
      let g : SL(2, R) := ⟨Matrix.of ![![a, b], ![c, d] ], by
        rw [Matrix.det_fin_two]; simpa [sub_eq_add_neg] using hdet'⟩
      exact Eq.mpr (congrArg _ (sl2TupleExpand_snoc xs g)) ((ih (Fin.snoc xs g)).mpr (h g))

/-- Semantic reduction for sentences: a `Language.group` sentence holds in `SL(2, R)` if and only
if its four-coordinate ring translation holds in `R`. -/
theorem realize_sl2TranslateSentence_iff {R : Type*} [CommRing R] [CompatibleRing R]
    (φ : Language.group.Sentence) :
    R ⊨ sl2TranslateSentence φ ↔ SL(2, R) ⊨ φ := by
  rw [Sentence.Realize, Sentence.Realize, sl2TranslateSentence_def, Formula.realize_relabel,
    Formula.Realize, Formula.Realize]
  exact Eq.mpr (congrArg₂ Iff
    (congrArg₂ (BoundedFormula.Realize (sl2TranslateBoundedFormula φ))
      (funext fun p ↦ Empty.elim p.1) (funext fun i ↦ i.elim0))
    (congrArg₂ (BoundedFormula.Realize φ)
      (funext fun e ↦ Empty.elim e) (funext fun i ↦ i.elim0)))
    (realize_sl2TranslateBoundedFormula_iff (R := R) φ Empty.elim Fin.elim0)

/-- **Elementary Equivalence of `SL₂(R)`**: if two commutative rings with compatible
`Language.ring`-structures are elementarily equivalent, then their special linear groups `SL(2, R₁)`
and `SL(2, R₂)` are elementarily equivalent in `Language.group`. -/
theorem elementarilyEquivalent_specialLinearGroup_two
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [CompatibleRing R₁] [CompatibleRing R₂]
    (h : R₁ ≅[Language.ring] R₂) :
    SL(2, R₁) ≅[Language.group] SL(2, R₂) := by
  rw [elementarilyEquivalent_iff]
  intro φ
  rw [← realize_sl2TranslateSentence_iff (R := R₁) φ,
    ← realize_sl2TranslateSentence_iff (R := R₂) φ]
  exact h.realize_sentence (sl2TranslateSentence φ)

end SL2Translation

end FirstOrder.Ring

namespace FirstOrder.Field

section AlgClosedSL2

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Any two algebraically closed fields of the same characteristic `p` (in arbitrary universes)
have elementarily equivalent `SL₂` groups in `Language.group`. -/
theorem elementarilyEquivalent_specialLinearGroup_two_of_charP
    (p : ℕ) {K L : Type*} [Field K] [Field L]
    [CharP K p] [CharP L p] [IsAlgClosed K] [IsAlgClosed L] :
    SL(2, K) ≅[Language.group] SL(2, L) := by
  let _ : Ring.CompatibleRing K := Ring.compatibleRingOfRing K
  let _ : Ring.CompatibleRing L := Ring.compatibleRingOfRing L
  exact Ring.elementarilyEquivalent_specialLinearGroup_two
    (elementarilyEquivalent_of_charP p (K := K) (L := L))

end AlgClosedSL2

end FirstOrder.Field

/-! ### 2. Normal Form, Commutative Transitivity, and ICC Property in Characteristic `2` -/

namespace Matrix.SpecialLinearGroup

section CharTwoStructure

private def mkSL2 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) : SL(2, R) :=
  ⟨Matrix.of ![![a, b], ![c, d] ], by rw [Matrix.det_fin_two]; exact h⟩

private lemma mkSL2_00 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 0 = a := rfl

private lemma mkSL2_01 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 1 = b := rfl

private lemma mkSL2_10 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 1 0 = c := rfl

private lemma mkSL2_11 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 1 1 = d := rfl

private lemma sl2_mul_val {R : Type*} [CommRing R] (A B : SL(2, R)) (i j : Fin 2) :
    ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) i j =
      (A : Matrix (Fin 2) (Fin 2) R) i 0 * (B : Matrix (Fin 2) (Fin 2) R) 0 j +
        (A : Matrix (Fin 2) (Fin 2) R) i 1 * (B : Matrix (Fin 2) (Fin 2) R) 1 j := by
  rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_inv_00 {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 0 = (A : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  rw [SL2_inv_expl A]; rfl

private lemma sl2_inv_01 {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 1 = -(A : Matrix (Fin 2) (Fin 2) R) 0 1 := by
  rw [SL2_inv_expl A]; rfl

private lemma sl2_inv_10 {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 1 0 = -(A : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  rw [SL2_inv_expl A]; rfl

private lemma sl2_inv_11 {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 1 1 = (A : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  rw [SL2_inv_expl A]; rfl

private lemma sl2_entries_of_eq {R : Type*} [CommRing R] {M : SL(2, R)} {a b c d : R}
    (h : (M : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![a, b], ![c, d] ]) :
    (M : Matrix (Fin 2) (Fin 2) R) 0 0 = a ∧ (M : Matrix (Fin 2) (Fin 2) R) 0 1 = b ∧
    (M : Matrix (Fin 2) (Fin 2) R) 1 0 = c ∧ (M : Matrix (Fin 2) (Fin 2) R) 1 1 = d :=
  ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
   congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩

private lemma charTwo_sq_eq_iff {F : Type*} [Field F] [CharP F 2] (a b : F) :
    a ^ 2 = b ^ 2 ↔ a = b := by
  refine ⟨fun hab ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ?_), fun h ↦ by rw [h]⟩
  rw [CharTwo.sub_eq_add, CharTwo.add_sq, hab, CharTwo.add_self_eq_zero]

private lemma charTwo_inv_eq_self_iff {F : Type*} [Field F] [CharP F 2] {a : F} (ha : a ≠ 0) :
    a⁻¹ = a ↔ a = 1 := by
  rw [← charTwo_sq_eq_iff a 1, one_pow]
  exact ⟨fun h ↦ calc a ^ 2 = a⁻¹ * a := by rw [sq, h]
      _ = 1 := inv_mul_cancel₀ ha,
    fun h ↦ inv_eq_of_mul_eq_one_left (by rwa [← sq])⟩

private lemma conj_commute_of_mem_centralizer {G : Type*} [Group G] {g x h : G}
    (hx : x ∈ Subgroup.centralizer ({g} : Set G)) :
    Commute (h * x * h⁻¹) (h * g * h⁻¹) := by
  have hgx := Subgroup.mem_centralizer_singleton_iff.mp hx
  rw [commute_iff_eq]
  calc (h * x * h⁻¹) * (h * g * h⁻¹) = h * (x * g) * h⁻¹ := by group
    _ = h * (g * x) * h⁻¹ := by rw [hgx]
    _ = (h * g * h⁻¹) * (h * x * h⁻¹) := by group

private lemma sl2_commute_of_diag {F : Type*} [Field F] {A B : SL(2, F)}
    (hA01 : (A : Matrix (Fin 2) (Fin 2) F) 0 1 = 0)
    (hA10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hB01 : (B : Matrix (Fin 2) (Fin 2) F) 0 1 = 0)
    (hB10 : (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) : A * B = B * A := by
  apply SpecialLinearGroup.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_val, hA01, hA10, hB01, hB10,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

private lemma sl2_commute_of_upper_eq {F : Type*} [Field F] {A B : SL(2, F)}
    (hA10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hA00 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (hB10 : (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hB00 : (B : Matrix (Fin 2) (Fin 2) F) 0 0 = (B : Matrix (Fin 2) (Fin 2) F) 1 1) :
    A * B = B * A := by
  apply SpecialLinearGroup.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_val, hA10, hB10, hA00, hB00,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

private lemma degree_quadratic_ne_zero {F : Type*} [Field F] (u v : F) :
    (Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X + Polynomial.C v).degree ≠ 0 := by
  have hlt : (Polynomial.C u * Polynomial.X + Polynomial.C v).degree <
      (Polynomial.X ^ 2 : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    calc (Polynomial.C u).degree + Polynomial.X.degree
        ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
      _ < 2 := by decide
  rw [add_assoc, Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  decide

private lemma exists_conj_upperTriangular {F : Type*} [Field F] [IsAlgClosed F] (g : SL(2, F)) :
    ∃ (h : SL(2, F)) (a b : F), a ≠ 0 ∧
      ((h * g * h⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![a, b], ![0, a⁻¹] ] := by
  let p := (g : Matrix (Fin 2) (Fin 2) F) 0 0; let q := (g : Matrix (Fin 2) (Fin 2) F) 0 1
  let r := (g : Matrix (Fin 2) (Fin 2) F) 1 0; let s := (g : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet : p * s - q * r = 1 := by
    have hg := g.det_coe; rw [Matrix.det_fin_two] at hg; exact hg
  by_cases hq : q = 0
  · -- Step 1: When `q = 0`, conjugation by the Weyl element swaps rows and columns.
    have hps : p * s = 1 := by simpa [hq] using hdet
    let h := mkSL2 (0 : F) 1 (-1) 0 (by ring)
    refine ⟨h, s, -r, right_ne_zero_of_mul_eq_one hps, ?_⟩
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_val, sl2_inv_00, sl2_inv_01, sl2_inv_10, sl2_inv_11, h, mkSL2_00, mkSL2_01,
        mkSL2_10, mkSL2_11, p, q, r, s, hq, eq_inv_of_mul_eq_one_left hps]
  · -- Step 2: When `q ≠ 0`, pick an eigenvalue `a` of `g` and conjugate by an eigenvector basis.
    let poly : Polynomial F :=
      Polynomial.X ^ 2 + Polynomial.C (-(p + s)) * Polynomial.X + Polynomial.C 1
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root poly (degree_quadratic_ne_zero (-(p + s)) 1)
    have hroot : a ^ 2 - (p + s) * a + 1 = 0 := by
      simp [poly, Polynomial.IsRoot] at ha; linear_combination ha
    have ha0 : a ≠ 0 := by rintro rfl; simp at hroot
    have hsa : p + s - a = a⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination -hroot)
    let h := mkSL2 q⁻¹ 0 (p - a) q (by simp [inv_mul_cancel₀ hq])
    refine ⟨h, a, q⁻¹, ha0, ?_⟩
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_val, sl2_inv_00, sl2_inv_01, sl2_inv_10,
        sl2_inv_11, h, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_zero, zero_mul, mul_zero, add_zero, zero_add]
    · change q⁻¹ * p * q + q⁻¹ * q * -(p - a) = a; field_simp [hq]; ring
    · change q⁻¹ * q * q⁻¹ = q⁻¹; field_simp [hq]
    · change ((p - a) * p + q * r) * q + ((p - a) * q + q * s) * -(p - a) = 0
      linear_combination -q * hdet - q * hroot
    · change ((p - a) * q + q * s) * q⁻¹ = a⁻¹; rw [← hsa]; field_simp [hq]; ring

/-- **Conjugacy Normal Form in `SL₂(F)` over Algebraically Closed Fields of Characteristic `2`**:
every nonidentity element `g ∈ SL(2, F)` is conjugate in `SL(2, F)` to either a nontrivial diagonal
matrix `diag(a, a⁻¹)` (`a ≠ 0`, `a ≠ 1`) or the standard transvection `[[1, 1], [0, 1]]`. -/
theorem exists_conj_diag_or_transvection_of_charTwo
    {F : Type*} [Field F] [IsAlgClosed F] [CharP F 2] {g : SL(2, F)} (hg : g ≠ 1) :
    ∃ h : SL(2, F),
      (∃ a : F, a ≠ 0 ∧ a ≠ 1 ∧
        ((h * g * h⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
          Matrix.of ![![a, 0], ![0, a⁻¹] ]) ∨
      ((h * g * h⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        Matrix.of ![![1, 1], ![0, 1] ] := by
  -- Step 1: Conjugate `g` into upper-triangular form `[[a, b], [0, a⁻¹]]`.
  obtain ⟨h₁, a, b, ha0, hh₁⟩ := exists_conj_upperTriangular g
  obtain ⟨h1_00, h1_01, h1_10, h1_11⟩ := sl2_entries_of_eq hh₁
  by_cases ha1 : a = 1
  · -- Step 2a: If `a = 1`, rescale the nonzero superdiagonal entry `b` to `1` via a square root.
    subst ha1
    have hb0 : b ≠ 0 := fun hb ↦ hg <| by
      have h1 : h₁ * g * h₁⁻¹ = 1 := by
        apply SpecialLinearGroup.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [h1_00, h1_01, h1_10, h1_11, hb]
      calc g = h₁⁻¹ * (h₁ * g * h₁⁻¹) * h₁ := by group
        _ = 1 := by rw [h1]; group
    let sqPoly : Polynomial F :=
      Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (-b)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root sqPoly (degree_quadratic_ne_zero 0 (-b))
    have hc2 : c ^ 2 = b :=
      sub_eq_zero.mp (by simpa [sqPoly, Polynomial.IsRoot, sub_eq_add_neg] using hc)
    have hc0 : c ≠ 0 := by rintro rfl; exact hb0 (by simpa using hc2.symm)
    let d := mkSL2 c⁻¹ 0 0 c (by simp [inv_mul_cancel₀ hc0])
    refine ⟨d * h₁, Or.inr ?_⟩
    rw [show d * h₁ * g * (d * h₁)⁻¹ = d * (h₁ * g * h₁⁻¹) * d⁻¹ by group]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_val, sl2_inv_00, sl2_inv_01, sl2_inv_10,
        sl2_inv_11, h1_00, h1_01, h1_10, h1_11, d, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        inv_one, neg_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one]
    · field_simp [hc0]
    · rw [← hc2]; field_simp [hc0]
    · field_simp [hc0]
  · -- Step 2b: If `a ≠ 1`, then `a ≠ a⁻¹` in char 2, so an upper unipotent clears `b`.
    have hdiff : a - a⁻¹ ≠ 0 :=
      fun h ↦ ha1 ((charTwo_inv_eq_self_iff ha0).mp (sub_eq_zero.mp h).symm)
    let t := b / (a - a⁻¹); have ht : t * (a - a⁻¹) = b := div_mul_cancel₀ b hdiff
    let u := mkSL2 1 t 0 1 (by ring)
    refine ⟨u * h₁, Or.inl ⟨a, ha0, ha1, ?_⟩⟩
    rw [show u * h₁ * g * (u * h₁)⁻¹ = u * (h₁ * g * h₁⁻¹) * u⁻¹ by group]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_val, sl2_inv_00, sl2_inv_01, sl2_inv_10,
        sl2_inv_11, h1_00, h1_01, h1_10, h1_11, u, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
    linear_combination -ht

private lemma isCommTransitive_of_isAlgClosed_charTwo
    {F : Type*} [Field F] [IsAlgClosed F] [CharP F 2] :
    Group.IsCommTransitive SL(2, F) := by
  rw [Group.isCommTransitive_iff_centralizer_isMulCommutative]; intro g hg
  obtain ⟨h, ⟨a, ha0, ha1, hdiag⟩ | htrans⟩ := exists_conj_diag_or_transvection_of_charTwo hg
  · -- Step 1: Diagonal normal form has abelian centralizer consisting of diagonal matrices.
    obtain ⟨hd00, hd01, hd10, hd11⟩ := sl2_entries_of_eq hdiag
    apply IsMulCommutative.of_setLike_mul_comm; intro x hx y hy
    have hdiff : a - a⁻¹ ≠ 0 :=
      fun h0 ↦ ha1 ((charTwo_inv_eq_self_iff ha0).mp (sub_eq_zero.mp h0).symm)
    have isDiag : ∀ z : SL(2, F), Commute z (h * g * h⁻¹) →
        (z : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (z : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      intro z hz
      have h01 := congrArg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) hz.eq
      have h10 := congrArg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 1 0) hz.eq
      simp only [sl2_mul_val, hd00, hd01, hd10, hd11, mul_zero, zero_mul, add_zero, zero_add]
        at h01 h10
      exact ⟨(mul_eq_zero.mp (by linear_combination -h01)).resolve_left hdiff,
        (mul_eq_zero.mp (by linear_combination h10)).resolve_left hdiff⟩
    obtain ⟨hx01, hx10⟩ := isDiag _ (conj_commute_of_mem_centralizer hx)
    obtain ⟨hy01, hy10⟩ := isDiag _ (conj_commute_of_mem_centralizer hy)
    calc x * y = h⁻¹ * ((h * x * h⁻¹) * (h * y * h⁻¹)) * h := by group
      _ = h⁻¹ * ((h * y * h⁻¹) * (h * x * h⁻¹)) * h := by
        rw [sl2_commute_of_diag hx01 hx10 hy01 hy10]
      _ = y * x := by group
  · -- Step 2: Transvection normal form has abelian centralizer of upper equal-diagonal matrices.
    obtain ⟨ht00, ht01, ht10, ht11⟩ := sl2_entries_of_eq htrans
    apply IsMulCommutative.of_setLike_mul_comm; intro x hx y hy
    have isUpperEq : ∀ z : SL(2, F), Commute z (h * g * h⁻¹) →
        (z : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
        (z : Matrix (Fin 2) (Fin 2) F) 0 0 = (z : Matrix (Fin 2) (Fin 2) F) 1 1 := by
      intro z hz
      have h00 := congrArg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) hz.eq
      have h01 := congrArg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) hz.eq
      simp only [sl2_mul_val, ht00, ht01, ht10, ht11, mul_zero, add_zero, mul_one, one_mul]
        at h00 h01
      exact ⟨by linear_combination -h00, by linear_combination h01⟩
    obtain ⟨hx10, hx00⟩ := isUpperEq _ (conj_commute_of_mem_centralizer hx)
    obtain ⟨hy10, hy00⟩ := isUpperEq _ (conj_commute_of_mem_centralizer hy)
    calc x * y = h⁻¹ * ((h * x * h⁻¹) * (h * y * h⁻¹)) * h := by group
      _ = h⁻¹ * ((h * y * h⁻¹) * (h * x * h⁻¹)) * h := by
        rw [sl2_commute_of_upper_eq hx10 hx00 hy10 hy00]
      _ = y * x := by group

/-- **Commutative Transitivity of `SL₂(F)` in Characteristic `2`**: for every field `F` of
characteristic `2`, commutation is transitive through nonidentity elements in `SL(2, F)`. -/
theorem isCommTransitive_of_charTwo {F : Type*} [Field F] [CharP F 2] :
    Group.IsCommTransitive SL(2, F) := by
  rw [Group.isCommTransitive_iff]
  let f : SL(2, F) →* SL(2, AlgebraicClosure F) :=
    SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))
  have hf : Function.Injective f := fun A B hAB ↦ by
    apply SpecialLinearGroup.ext; intro i j
    exact (algebraMap F (AlgebraicClosure F)).injective
      (congrArg (fun M : SL(2, AlgebraicClosure F) ↦ M i j) hAB)
  intro x y z hy hxy hyz
  have hfy : f y ≠ 1 := fun h ↦ hy (hf (h.trans (map_one f).symm))
  have hfxz : Commute (f x) (f z) :=
    ((Group.isCommTransitive_iff _).mp isCommTransitive_of_isAlgClosed_charTwo)
      (f x) (f y) (f z) hfy (hxy.map f) (hyz.map f)
  exact (commute_iff_eq x z).mpr (hf (by simpa [map_mul] using hfxz.eq))

/-- **Characteristic-`2` Sharpness Witness**: `SL(2, ℚ)` is not commutative transitive, because
`-1 ≠ 1` is central and commutes with two noncommuting transvections. -/
theorem not_isCommTransitive_rat : ¬ Group.IsCommTransitive SL(2, ℚ) := by
  intro hCT
  let x : SL(2, ℚ) := mkSL2 1 1 0 1 (by norm_num)
  let y : SL(2, ℚ) := mkSL2 (-1) 0 0 (-1) (by norm_num)
  let z : SL(2, ℚ) := mkSL2 1 0 1 1 (by norm_num)
  have hy : y ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : SL(2, ℚ) ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
    norm_num [y, mkSL2_00] at h00
  have hxy : Commute x y := by
    rw [commute_iff_eq]; apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_val, x, y, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
  have hyz : Commute y z := by
    rw [commute_iff_eq]; apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_val, y, z, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11]
  have h00 := congrArg (fun M : SL(2, ℚ) ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0)
    ((Group.isCommTransitive_iff _).mp hCT x y z hy hxy hyz).eq
  norm_num [sl2_mul_val, x, z, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11] at h00

/-- **ICC Property of `SL₂(F)` over Algebraically Closed Fields of Characteristic `2`**:
`SL(2, F)` is nontrivial and every nonidentity element has an infinite conjugacy class. -/
theorem isICC_of_isAlgClosed_charTwo
    {F : Type*} [Field F] [IsAlgClosed F] [CharP F 2] :
    Group.IsICC SL(2, F) := by
  rw [Group.isICC_iff]
  refine ⟨⟨1, mkSL2 1 1 0 1 (by ring), fun h ↦ ?_⟩, fun g hg ↦ ?_⟩
  · have h01 := congrArg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) h
    simp [mkSL2_01] at h01
  · obtain ⟨h, ⟨a, ha0, ha1, hdiag⟩ | htrans⟩ := exists_conj_diag_or_transvection_of_charTwo hg
    · -- Step 1: For diagonal normal form, unipotent conjugates inject `F` into `conjugatesOf g`.
      obtain ⟨hd00, hd01, hd10, hd11⟩ := sl2_entries_of_eq hdiag
      have hdiff : a⁻¹ - a ≠ 0 :=
        fun h0 ↦ ha1 ((charTwo_inv_eq_self_iff ha0).mp (sub_eq_zero.mp h0))
      let φ : F → SL(2, F) := fun t ↦
        let u := mkSL2 1 t 0 1 (by ring); u * (h * g * h⁻¹) * u⁻¹
      have hφ_mem : ∀ t : F, φ t ∈ conjugatesOf g := fun t ↦ isConj_iff.mpr
        ⟨mkSL2 1 t 0 1 (by ring) * h, by dsimp only [φ]; group⟩
      have hφ_entry : ∀ t : F, (φ t : Matrix (Fin 2) (Fin 2) F) 0 1 = (a⁻¹ - a) * t := fun t ↦ by
        dsimp only [φ]; simp only [sl2_mul_val, sl2_inv_01, sl2_inv_11, hd00, hd01, hd10, hd11,
          mkSL2_00, mkSL2_01, mul_zero, add_zero, zero_add, one_mul]; ring
      refine Set.infinite_of_injective_forall_mem (fun t₁ t₂ ht ↦ mul_left_cancel₀ hdiff ?_) hφ_mem
      simpa [hφ_entry] using congrArg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) ht
    · -- Step 2: For transvection normal form, diagonal conjugates inject `Fˣ` via `c ↦ c ^ 2`.
      obtain ⟨ht00, ht01, ht10, ht11⟩ := sl2_entries_of_eq htrans
      have hc : ({c : F | c ≠ 0})ᶜ = ({0} : Set F) := by ext x; simp
      have _ : Infinite {c : F // c ≠ 0} :=
        (Set.infinite_of_finite_compl (hc ▸ Set.finite_singleton 0)).to_subtype
      let ψ : {c : F // c ≠ 0} → SL(2, F) := fun c ↦
        let d := mkSL2 c.1 0 0 c.1⁻¹ (by simp [mul_inv_cancel₀ c.2]); d * (h * g * h⁻¹) * d⁻¹
      have hψ_mem : ∀ c : {c : F // c ≠ 0}, ψ c ∈ conjugatesOf g := fun c ↦ isConj_iff.mpr
        ⟨mkSL2 c.1 0 0 c.1⁻¹ (by simp [mul_inv_cancel₀ c.2]) * h, by dsimp only [ψ]; group⟩
      have hψ_entry : ∀ c : {c : F // c ≠ 0}, (ψ c : Matrix (Fin 2) (Fin 2) F) 0 1 = c.1 ^ 2 :=
        fun c ↦ by
          dsimp only [ψ]; simp only [sl2_mul_val, sl2_inv_01, sl2_inv_11, ht00, ht01, ht10, ht11,
            mkSL2_00, mkSL2_01, neg_zero, mul_zero, add_zero, zero_add, mul_one]; ring
      refine Set.infinite_of_injective_forall_mem (fun c₁ c₂ hc ↦ Subtype.ext <|
        (charTwo_sq_eq_iff c₁.1 c₂.1).mp ?_) hψ_mem
      simpa [hψ_entry] using congrArg (fun M : SL(2, F) ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) hc

end CharTwoStructure

/-! ### 3. Local Finiteness over Algebraic Extensions of Finite Fields -/

section LocallyFinite

/-- **Local Finiteness of `SLₙ(K)` over Algebraic Extensions of Finite Fields**: for every finite
field `k`, algebraic field extension `K` over `k`, and dimension `n : ℕ`, every finitely generated
subgroup of `SL(n, K)` is finite. -/
theorem isLocallyFinite_of_isAlgebraic
    (k : Type*) [Field k] [Finite k]
    {K : Type*} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    {n : ℕ} :
    TauCeti.Group.IsLocallyFinite SL(n, K) := by
  refine ⟨fun s hs ↦ ?_⟩
  let E : Set K := ⋃ g ∈ s, Set.range (fun p : Fin n × Fin n ↦ g p.1 p.2)
  have hE_fin : E.Finite := hs.biUnion fun _ _ ↦ Set.finite_range _
  let A : Subalgebra k K := Algebra.adjoin k E
  have hA_modFin : Module.Finite k A :=
    Algebra.finite_adjoin_of_finite_of_isIntegral hE_fin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  have _ : Finite A := Module.finite_of_finite k
  let φ : SL(n, A) →* SL(n, K) := SpecialLinearGroup.map A.val.toRingHom
  have hle : Subgroup.closure s ≤ φ.range := by
    rw [Subgroup.closure_le]
    intro g hg
    let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦
      ⟨g i j, Algebra.subset_adjoin (Set.mem_biUnion hg ⟨(i, j), rfl⟩)⟩
    have hM_map : A.val.toRingHom.mapMatrix M = (g : Matrix (Fin n) (Fin n) K) := by ext i j; rfl
    have hM_det : M.det = 1 := by
      apply Subtype.ext
      change A.val.toRingHom M.det = A.val.toRingHom 1
      rw [RingHom.map_det, hM_map, g.det_coe, map_one]
    exact ⟨⟨M, hM_det⟩, Subtype.ext hM_map⟩
  exact ((Set.finite_range φ).subset hle).to_subtype

end LocallyFinite

/-! ### 4. Embedding `FreeGroup (Fin 2)` in `SL₂(L)` from a Transcendental Element -/

section FreeSubgroupCharTwo

private def c23 : Bool → Type | false => Multiplicative (ZMod 2) | true => Multiplicative (ZMod 3)

private instance instGroupC23 : ∀ b, Group (c23 b)
  | false => inferInstanceAs (Group (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (Group (Multiplicative (ZMod 3)))

private instance instDecidableEqC23 : ∀ b, DecidableEq (c23 b)
  | false => inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (DecidableEq (Multiplicative (ZMod 3)))

private def c2Gen : c23 false := Multiplicative.ofAdd (1 : ZMod 2)

private def c3Gen : c23 true := Multiplicative.ofAdd (1 : ZMod 3)

private lemma c2_cases (x : c23 false) : x = 1 ∨ x = c2Gen := by
  have h : ∀ y : ZMod 2, Multiplicative.ofAdd y = (1 : c23 false) ∨
      Multiplicative.ofAdd y = c2Gen := fun y ↦ by
    fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl]
  exact h (Multiplicative.toAdd (x : Multiplicative (ZMod 2)))

private lemma c3_cases (x : c23 true) : x = 1 ∨ x = c3Gen ∨ x = c3Gen⁻¹ := by
  have h : ∀ y : ZMod 3, Multiplicative.ofAdd y = (1 : c23 true) ∨
      Multiplicative.ofAdd y = c3Gen ∨ Multiplicative.ofAdd y = c3Gen⁻¹ := fun y ↦ by
    fin_cases y
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (by
      change Multiplicative.ofAdd (2 : ZMod 3) = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹; decide))]
  exact h (Multiplicative.toAdd (x : Multiplicative (ZMod 3)))

private lemma c2Gen_ne_one : c2Gen ≠ 1 := by decide

private lemma c2Gen_mul_self : c2Gen * c2Gen = 1 := by decide

private lemma c2Gen_inv : c2Gen⁻¹ = c2Gen := by decide

private lemma c3Gen_ne_one : c3Gen ≠ 1 := by decide

private lemma c3Gen_inv_ne_one : c3Gen⁻¹ ≠ 1 := by decide

private lemma c3Gen_ne_inv : c3Gen ≠ c3Gen⁻¹ := by decide

private lemma c3Gen_mul_self : c3Gen * c3Gen = c3Gen⁻¹ := by decide

private lemma c3Gen_inv_mul_self : c3Gen⁻¹ * c3Gen⁻¹ = c3Gen := by decide

private lemma c3_inv_ne_one {u : c23 true} (hu : u ≠ 1) : u⁻¹ ≠ 1 := by
  rcases c3_cases u with rfl | rfl | rfl
  exacts [(hu rfl).elim, c3Gen_inv_ne_one, (inv_inv c3Gen).symm ▸ c3Gen_ne_one]

private lemma c3_inv_mul_inv {u : c23 true} (hu : u ≠ 1) : u⁻¹ * u⁻¹ = u := by
  rcases c3_cases u with rfl | rfl | rfl
  exacts [(hu rfl).elim, c3Gen_inv_mul_self, by rw [inv_inv]; exact c3Gen_mul_self]

private lemma c3_eq_or_eq_inv {u d : c23 true} (hu : u ≠ 1) (hd : d ≠ 1) : d = u ∨ d = u⁻¹ := by
  rcases c3_cases u with rfl | rfl | rfl
  · exact (hu rfl).elim
  · rcases c3_cases d with rfl | rfl | rfl; exacts [(hd rfl).elim, Or.inl rfl, Or.inr rfl]
  · rcases c3_cases d with rfl | rfl | rfl
    exacts [(hd rfl).elim, Or.inr (inv_inv c3Gen).symm, Or.inl rfl]

private lemma c23_smul_cons_same {b : Bool} {m m' : c23 b} {tail : Monoid.CoprodI.Word c23}
    {h1 : tail.fstIdx ≠ some b} {h2 : m' ≠ 1} :
    Monoid.CoprodI.of m • Monoid.CoprodI.Word.cons m' tail h1 h2 =
      Monoid.CoprodI.of (m * m') • tail := by
  rw [Monoid.CoprodI.Word.cons_eq_smul, ← mul_smul, ← map_mul]

private lemma c23_ping_pong_fwd {u : c23 true} (hu : u ≠ 1) (w : Monoid.CoprodI.Word c23)
    (hw : ¬ ∃ rest, w.toList = ⟨true, u⟩ :: ⟨false, c2Gen⟩ :: rest) :
    ∃ rest, ((Monoid.CoprodI.of c2Gen * Monoid.CoprodI.of u * Monoid.CoprodI.of c2Gen *
        Monoid.CoprodI.of u⁻¹) • w).toList = ⟨false, c2Gen⟩ :: ⟨true, u⟩ :: rest := by
  have hu' := c3_inv_ne_one hu
  have hstep : (Monoid.CoprodI.of u⁻¹ • w).fstIdx ≠ some false := by
    induction w using Monoid.CoprodI.Word.consRecOn with
    | empty =>
      rw [← Monoid.CoprodI.Word.cons_eq_smul (h1 := by simp [Monoid.CoprodI.Word.fstIdx])
        (h2 := hu')]; simp
    | cons b m tail h1 h2 _ =>
      cases b with
      | false => rw [← Monoid.CoprodI.Word.cons_eq_smul (h1 := by simp) (h2 := hu')]; simp
      | true =>
        rw [c23_smul_cons_same]; rcases c3_eq_or_eq_inv hu h2 with rfl | rfl
        · rw [inv_mul_cancel, map_one, one_smul]
          induction tail using Monoid.CoprodI.Word.consRecOn with
          | empty => simp [Monoid.CoprodI.Word.fstIdx]
          | cons b' m' tail' _ h2' _ =>
            cases b' with
            | false =>
              rcases c2_cases m' with rfl | rfl
              exacts [(h2' rfl).elim, (hw ⟨tail'.toList, rfl⟩).elim]
            | true => simp at h1
        · rw [c3_inv_mul_inv hu, ← Monoid.CoprodI.Word.cons_eq_smul (h1 := h1) (h2 := hu)]; simp
  let w₁ := Monoid.CoprodI.Word.cons c2Gen (Monoid.CoprodI.of u⁻¹ • w) hstep c2Gen_ne_one
  let w₂ := Monoid.CoprodI.Word.cons u w₁ (by simp [w₁]) hu
  refine ⟨w₁.toList, ?_⟩
  rw [show (Monoid.CoprodI.of c2Gen * Monoid.CoprodI.of u * Monoid.CoprodI.of c2Gen *
      Monoid.CoprodI.of u⁻¹) • w = Monoid.CoprodI.Word.cons c2Gen w₂ (by simp [w₂]) c2Gen_ne_one by
    simp only [w₂, w₁, Monoid.CoprodI.Word.cons_eq_smul, mul_smul] ]
  rfl

private lemma c23_ping_pong_bwd {u : c23 true} (hu : u ≠ 1) (w : Monoid.CoprodI.Word c23)
    (hw : ¬ ∃ rest, w.toList = ⟨false, c2Gen⟩ :: ⟨true, u⟩ :: rest) :
    ∃ rest, ((Monoid.CoprodI.of c2Gen * Monoid.CoprodI.of u * Monoid.CoprodI.of c2Gen *
        Monoid.CoprodI.of u⁻¹)⁻¹ • w).toList = ⟨true, u⟩ :: ⟨false, c2Gen⟩ :: rest := by
  have hu' := c3_inv_ne_one hu
  rw [show (Monoid.CoprodI.of c2Gen * Monoid.CoprodI.of u * Monoid.CoprodI.of c2Gen *
      Monoid.CoprodI.of u⁻¹)⁻¹ = Monoid.CoprodI.of u * Monoid.CoprodI.of c2Gen *
        Monoid.CoprodI.of u⁻¹ * Monoid.CoprodI.of c2Gen by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, ← map_inv, ← map_inv,
      inv_inv, c2Gen_inv, ← mul_assoc, ← mul_assoc] ]
  have hstep : (Monoid.CoprodI.of u⁻¹ • (Monoid.CoprodI.of c2Gen • w)).fstIdx ≠ some false := by
    induction w using Monoid.CoprodI.Word.consRecOn with
    | empty =>
      rw [← Monoid.CoprodI.Word.cons_eq_smul (h1 := by simp [Monoid.CoprodI.Word.fstIdx])
        (h2 := c2Gen_ne_one), ← Monoid.CoprodI.Word.cons_eq_smul (h1 := by simp) (h2 := hu')]; simp
    | cons b m tail h1 h2 _ =>
      cases b with
      | true =>
        rw [← Monoid.CoprodI.Word.cons_eq_smul (h1 := by simp) (h2 := c2Gen_ne_one),
          ← Monoid.CoprodI.Word.cons_eq_smul (h1 := by simp) (h2 := hu')]; simp
      | false =>
        rcases c2_cases m with rfl | rfl
        · exact (h2 rfl).elim
        · rw [c23_smul_cons_same, c2Gen_mul_self, map_one, one_smul]
          induction tail using Monoid.CoprodI.Word.consRecOn with
          | empty =>
            rw [← Monoid.CoprodI.Word.cons_eq_smul (h1 := by simp [Monoid.CoprodI.Word.fstIdx])
              (h2 := hu')]; simp
          | cons b' m' tail' h1' h2' _ =>
            cases b' with
            | false => simp at h1
            | true =>
              rw [c23_smul_cons_same]; rcases c3_eq_or_eq_inv hu h2' with rfl | rfl
              · exact (hw ⟨tail'.toList, rfl⟩).elim
              · rw [c3_inv_mul_inv hu,
                  ← Monoid.CoprodI.Word.cons_eq_smul (h1 := h1') (h2 := hu)]; simp
  let w' := Monoid.CoprodI.of u⁻¹ • (Monoid.CoprodI.of c2Gen • w)
  let w₁ := Monoid.CoprodI.Word.cons c2Gen w' hstep c2Gen_ne_one
  refine ⟨w'.toList, ?_⟩
  rw [show (Monoid.CoprodI.of u * Monoid.CoprodI.of c2Gen * Monoid.CoprodI.of u⁻¹ *
      Monoid.CoprodI.of c2Gen) • w = Monoid.CoprodI.Word.cons u w₁ (by simp [w₁]) hu by
    simp only [w₁, w', Monoid.CoprodI.Word.cons_eq_smul, mul_smul] ]
  rfl

private lemma exists_injective_freeGroup_c23 :
    ∃ ψ : FreeGroup (Fin 2) →* Monoid.CoprodI c23, Function.Injective ψ := by
  let uOf : Fin 2 → c23 true := fun i ↦ if i = 0 then c3Gen else c3Gen⁻¹
  let g : Fin 2 → Monoid.CoprodI c23 := fun i ↦
    Monoid.CoprodI.of c2Gen * Monoid.CoprodI.of (uOf i) * Monoid.CoprodI.of c2Gen *
      Monoid.CoprodI.of (uOf i)⁻¹
  let X : Fin 2 → Set (Monoid.CoprodI.Word c23) := fun i ↦
    {w | ∃ rest, w.toList = ⟨false, c2Gen⟩ :: ⟨true, uOf i⟩ :: rest}
  let Y : Fin 2 → Set (Monoid.CoprodI.Word c23) := fun i ↦
    {w | ∃ rest, w.toList = ⟨true, uOf i⟩ :: ⟨false, c2Gen⟩ :: rest}
  have hu_ne : ∀ i, uOf i ≠ 1 := fun i ↦ by fin_cases i; exacts [c3Gen_ne_one, c3Gen_inv_ne_one]
  have hu_inj : Function.Injective uOf := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [rfl, (c3Gen_ne_inv hij).elim, (c3Gen_ne_inv hij.symm).elim, rfl]
  refine ⟨FreeGroup.lift g, FreeGroup.injective_lift_of_ping_pong g X Y ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    let w₁ := Monoid.CoprodI.Word.cons (uOf i) Monoid.CoprodI.Word.empty
      (by simp [Monoid.CoprodI.Word.fstIdx]) (hu_ne i)
    exact ⟨Monoid.CoprodI.Word.cons c2Gen w₁ (by simp [w₁]) c2Gen_ne_one, ⟨[], rfl⟩⟩
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; rintro w ⟨_, h₁⟩ ⟨_, h₂⟩
    rw [h₁] at h₂; simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h₂
    exact hij (hu_inj h₂.1)
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; rintro w ⟨_, h₁⟩ ⟨_, h₂⟩
    rw [h₁] at h₂; simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h₂
    exact hij (hu_inj h₂.1)
  · intro i j; rw [Set.disjoint_left]; rintro w ⟨_, h₁⟩ ⟨_, h₂⟩; rw [h₁] at h₂; simp at h₂
  · rintro i _ ⟨v, hv, rfl⟩; exact c23_ping_pong_fwd (hu_ne i) v hv
  · rintro i _ ⟨v, hv, rfl⟩; exact c23_ping_pong_bwd (hu_ne i) v hv

private lemma mkSL2_smul_0 {R : Type*} [CommRing R] (p q r s : R) (h : p * s - q * r = 1)
    (v : Fin 2 → R) : (mkSL2 p q r s h • v) 0 = p * v 0 + q * v 1 := by
  change ((mkSL2 p q r s h).1 *ᵥ v) 0 = _; simp [mkSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mkSL2_smul_1 {R : Type*} [CommRing R] (p q r s : R) (h : p * s - q * r = 1)
    (v : Fin 2 → R) : (mkSL2 p q r s h • v) 1 = r * v 0 + s * v 1 := by
  change ((mkSL2 p q r s h).1 *ᵥ v) 1 = _; simp [mkSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma exists_injective_c23_sl2_poly :
    ∃ ι : Monoid.CoprodI c23 →* SL(2, Polynomial (ZMod 2)), Function.Injective ι := by
  -- Step 1: Define order-2 and order-3 generators in `SL(2, (ZMod 2)[X])`.
  let R := Polynomial (ZMod 2); have hneg1 : (-1 : R) = 1 := CharTwo.neg_eq (1 : R)
  let a : SL(2, R) := mkSL2 1 (Polynomial.X ^ 2) 0 1 (by ring)
  let b : SL(2, R) := mkSL2 0 1 1 1 (by simp [hneg1])
  let b2 : SL(2, R) := mkSL2 1 1 1 0 (by simp [hneg1])
  have ha2 : a * a = 1 := by
    apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_val, a, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, CharTwo.add_self_eq_zero]
  have hb2 : b * b = b2 := by
    apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_val, b, b2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, CharTwo.add_self_eq_zero]
  have hb3 : b * b * b = 1 := by
    rw [hb2]; apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_val, b, b2, mkSL2_00, mkSL2_01, mkSL2_10, mkSL2_11, CharTwo.add_self_eq_zero]
  -- Step 2: Assemble the factor homomorphisms `C₂ → SL₂(R)` and `C₃ → SL₂(R)`.
  let f₀ : c23 false →* SL(2, R) :=
    { toFun := fun x ↦ if x = 1 then 1 else a, map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases c2_cases x with rfl | rfl <;> rcases c2_cases y with rfl | rfl <;>
          simp only [one_mul, mul_one, c2Gen_mul_self, c2Gen_ne_one, ↓reduceIte, ha2] }
  let f₁ : c23 true →* SL(2, R) :=
    { toFun := fun x ↦ if x = 1 then 1 else if x = c3Gen then b else b2, map_one' := by simp
      map_mul' := fun x y ↦ by
        have hb2b : b2 * b = 1 := by rw [← hb2]; exact hb3
        have hbb2 : b * b2 = 1 := by rw [← hb2, ← mul_assoc]; exact hb3
        have hb22 : b2 * b2 = b := by rw [← one_mul b, ← hb2b, mul_assoc, hb2]
        rcases c3_cases x with rfl | rfl | rfl <;> rcases c3_cases y with rfl | rfl | rfl <;>
          simp only [one_mul, mul_one, c3Gen_ne_one, c3Gen_inv_ne_one, c3Gen_ne_inv.symm,
            c3Gen_mul_self, c3Gen_inv_mul_self, mul_inv_cancel, inv_mul_cancel, ↓reduceIte,
            hb2, hb2b, hbb2, hb22] }
  let f : ∀ i : Bool, c23 i →* SL(2, R) | false => f₀ | true => f₁
  -- Step 3: Verify the ping-pong conditions on degree regions `U` and `W` in `R²`.
  let U : Set (Fin 2 → R) := {v | (v 1).degree < (v 0).degree}
  let W : Set (Fin 2 → R) := {v | v 1 ≠ 0 ∧ (v 0).degree ≤ (v 1).degree}
  let X : Bool → Set (Fin 2 → R) | false => U | true => W
  refine ⟨Monoid.CoprodI.lift f, Monoid.CoprodI.lift_injective_of_ping_pong f ?_ X ?_ ?_ ?_⟩
  · right; refine ⟨true, ?_⟩; change 3 ≤ #(Multiplicative (ZMod 3)); rw [Cardinal.mk_fintype]; simp
  · rintro (_ | _); exacts [⟨![1, 0], by simp [X, U]⟩, ⟨![0, 1], by simp [X, W]⟩]
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; cases i <;> cases j
    exacts [(hij rfl).elim, fun v hvU ⟨_, hvW⟩ ↦ not_lt_of_ge hvW hvU,
      fun v ⟨_, hvW⟩ hvU ↦ not_lt_of_ge hvW hvU, (hij rfl).elim]
  · intro i j hij h hh; cases i <;> cases j
    · exact (hij rfl).elim
    · rintro _ ⟨v, ⟨hv1, hvle⟩, rfl⟩
      rw [show f false h = a by
        simp only [f, f₀, MonoidHom.coe_mk, OneHom.coe_mk, hh, ↓reduceIte] ]
      change ((a • v) 1).degree < ((a • v) 0).degree
      simp only [a, mkSL2_smul_0, mkSL2_smul_1, one_mul, zero_mul, zero_add]
      have hX2 : (v 1).degree < (Polynomial.X ^ 2 * v 1).degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_X_pow]
        rcases WithBot.ne_bot_iff_exists.mp (Polynomial.degree_ne_bot.mpr hv1) with ⟨d, hd⟩
        rw [← hd]
        exact (WithBot.coe_lt_coe (a := d) (b := 2 + d)).mpr (Nat.lt_add_of_pos_left (by decide))
      rwa [Polynomial.degree_add_eq_right_of_degree_lt (lt_of_le_of_lt hvle hX2)]
    · rintro _ ⟨v, hvU, rfl⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ by simp [X, U, h0] at hvU
      have hadd : (v 0 + v 1).degree = (v 0).degree :=
        Polynomial.degree_add_eq_left_of_degree_lt hvU
      rcases c3_cases h with rfl | rfl | rfl
      · exact (hh rfl).elim
      · rw [show f true c3Gen = b by
          simp only [f, f₁, MonoidHom.coe_mk, OneHom.coe_mk, c3Gen_ne_one, ↓reduceIte] ]
        change (b • v) 1 ≠ 0 ∧ ((b • v) 0).degree ≤ ((b • v) 1).degree
        simp only [b, mkSL2_smul_0, mkSL2_smul_1, zero_mul, one_mul, zero_add, hadd]
        exact ⟨fun h0' ↦ hv0 (Polynomial.degree_eq_bot.mp (by rw [← hadd, h0',
          Polynomial.degree_zero])), le_of_lt hvU⟩
      · rw [show f true c3Gen⁻¹ = b2 by simp only [f, f₁, MonoidHom.coe_mk, OneHom.coe_mk,
          c3Gen_inv_ne_one, c3Gen_ne_inv.symm, ↓reduceIte] ]
        change (b2 • v) 1 ≠ 0 ∧ ((b2 • v) 0).degree ≤ ((b2 • v) 1).degree
        simp only [b2, mkSL2_smul_0, mkSL2_smul_1, zero_mul, one_mul, add_zero, hadd]
        exact ⟨hv0, le_rfl⟩
    · exact (hij rfl).elim

/-- **Free Subgroup of `SL₂(L)` from a Transcendental Element in Characteristic `2`**:
for any commutative `ZMod 2`-algebra `L` and any element `t : L` transcendental over `ZMod 2`,
there exists an injective group homomorphism `FreeGroup (Fin 2) →* SL(2, L)`. -/
theorem exists_injective_freeGroup_of_transcendental_charTwo
    {L : Type*} [CommRing L] [Algebra (ZMod 2) L] {t : L} (ht : Transcendental (ZMod 2) t) :
    ∃ φ : FreeGroup (Fin 2) →* SL(2, L), Function.Injective φ := by
  obtain ⟨ψ, hψ⟩ := exists_injective_freeGroup_c23
  obtain ⟨ι, hι⟩ := exists_injective_c23_sl2_poly
  let ev : Polynomial (ZMod 2) →+* L := (Polynomial.aeval t).toRingHom
  have hev : Function.Injective ev :=
    (injective_iff_map_eq_zero ev).mpr fun p hp ↦ (transcendental_iff.mp ht) p hp
  let m : SL(2, Polynomial (ZMod 2)) →* SL(2, L) := SpecialLinearGroup.map ev
  have hm : Function.Injective m := fun A B hAB ↦ by
    apply SpecialLinearGroup.ext; intro i j
    exact hev (congrArg (fun M : SL(2, L) ↦ M i j) hAB)
  exact ⟨m.comp (ι.comp ψ), hm.comp (hι.comp hψ)⟩

end FreeSubgroupCharTwo

end Matrix.SpecialLinearGroup
