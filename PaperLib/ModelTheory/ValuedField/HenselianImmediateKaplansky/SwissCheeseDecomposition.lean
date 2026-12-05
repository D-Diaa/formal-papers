/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import PaperLib.ModelTheory.Algebra.IsAlgClosed

import PaperLib.RingTheory.Henselian.Valuation

/-!
# One-Sorted ACVF Language, Valuative Balls, and Holly's Swiss-Cheese Decomposition

This module develops Robinson's one-sorted valued-field language `acvfLang`, the first-order theory
`ACVF` (`acvfTheory`) and its fixed-characteristic completions `ACVF_{p,q}` (`acvfTheoryChar`),
bidirectional model/valuation-subring extraction, and Holly's Swiss-cheese Boolean algebra, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **One-sorted Robinson language (`AcvfDivRel`, `acvfLang`, `acvfStructure`, `acvfTheory`,
   `acvfTheoryChar`)**: ring language extended by the binary divisibility predicate
   `div(x, y) ↔ v(x) ≤ v(y)`, structure and algebraic-closure extraction from models of `ACVF`,
   and term-to-polynomial translation helpers (`acvfSubTerm`, `acvfTermToPoly`).
2. **Valuative balls and Swiss cheeses (`ValBall`, `SwissCheese`,
   `IsFiniteUnionOfSwissCheeses`)**: ultrametric trichotomy of balls (`valBall_trichotomy`),
   Boolean-algebra closure of finite unions of Swiss cheeses (`acvf_swissCheese_booleanAlgebra`),
   Swiss-cheese decomposition of polynomial valuation inequalities and equalities over
   algebraically closed valued fields (`acvf_atomic_div_isFiniteUnionOfSwissCheeses`,
   `acvf_atomic_eq_isFiniteUnionOfSwissCheeses`), and a concrete non-vacuity witness
   (`swissCheese_nonempty_witness`).

## Main definitions

* `ModelTheory.MorleyKPTValued.AcvfDivRel`, `ModelTheory.MorleyKPTValued.acvfDivLang`,
  `ModelTheory.MorleyKPTValued.acvfLang`, `ModelTheory.MorleyKPTValued.acvfDivRelSym`,
  `ModelTheory.MorleyKPTValued.acvfLHomRing`: one-sorted Robinson language of valued fields.
* `ModelTheory.MorleyKPTValued.acvfStructure`, `ModelTheory.MorleyKPTValued.acvfTheory`,
  `ModelTheory.MorleyKPTValued.acvfTheoryChar`: canonical `acvfLang`-structure and first-order
  theories `ACVF` and `ACVF_{p,q}`.
* `ModelTheory.MorleyKPTValued.acvfRingStruct`, `ModelTheory.MorleyKPTValued.acvfField`,
  `ModelTheory.MorleyKPTValued.acvfCompatRing`: ring reduct and algebraically closed field
  structure extracted from a model of `ACVF`.
* `ModelTheory.MorleyKPTValued.ValBall`, `ModelTheory.MorleyKPTValued.SwissCheese`,
  `ModelTheory.MorleyKPTValued.IsFiniteUnionOfSwissCheeses`: valuative balls, Swiss cheeses, and
  finite unions of Swiss cheeses.

## Main results

* `ModelTheory.MorleyKPTValued.acvf_models_of_valSubring`,
  `ModelTheory.MorleyKPTValued.acvf_isAlgClosed`,
  `ModelTheory.MorleyKPTValued.acvf_extract_valSubring`: bidirectional correspondence between
  nontrivial valuation subrings of algebraically closed fields and models of `ACVF`.
* `ModelTheory.MorleyKPTValued.valBall_trichotomy`: ultrametric trichotomy for valuative balls.
* `ModelTheory.MorleyKPTValued.acvf_swissCheese_booleanAlgebra`: Boolean-algebra closure of finite
  unions of Swiss cheeses.
* `ModelTheory.MorleyKPTValued.acvf_atomic_div_isFiniteUnionOfSwissCheeses`,
  `ModelTheory.MorleyKPTValued.acvf_atomic_eq_isFiniteUnionOfSwissCheeses`: Holly's atomic
  Swiss-cheese decomposition for polynomial valuation inequalities and equalities.
* `ModelTheory.MorleyKPTValued.swissCheese_nonempty_witness`: concrete witness over
  `(ℚ, ℤ_{(5)})` and `AlgebraicClosure ℚ`.

## References

* A. Robinson, *Complete Theories*, North-Holland Publishing Company, 1956,
  `doi:10.1016/s0049-237x(08)x7071-5`.
* J. E. Holly, *Canonical forms for definable subsets of algebraically closed and real closed
  valued fields*, The Journal of Symbolic Logic 60 (1995), no. 3, 843–860,
  `doi:10.2307/2275760`.
* D. Macpherson and C. Steinhorn, *On variants of o-minimality*, Annals of Pure and Applied Logic
  79 (1996), no. 2, 165–209, `doi:10.1016/0168-0072(95)00037-2`.
* D. Marker, *Model Theory*, Springer, 2002, `doi:10.1007/b98860`.
* D. Haskell, E. Hrushovski, and D. Macpherson, *Stable Domination and Independence in
  Algebraically Closed Valued Fields*, Cambridge University Press, 2007,
  `doi:10.1017/cbo9780511546471`.
-/

public section

namespace ModelTheory.MorleyKPTValued

open Polynomial FirstOrder
open FirstOrder.Language FirstOrder.Language.Structure

section ACVF

/-- Binary valuation-divisibility relation symbol (`div(x, y) ↔ v(x) ≤ v(y)`). -/
inductive AcvfDivRel : ℕ → Type | div : AcvfDivRel 2

/-- Pure relation language with the single binary divisibility relation `AcvfDivRel.div`. -/
@[expose] def acvfDivLang : Language.{0, 0} := ⟨fun _ ↦ Empty, AcvfDivRel⟩

/-- Robinson's one-sorted language of valued fields (`Language.ring` plus `div`). -/
@[expose] def acvfLang : Language.{0, 0} := Language.ring.sum acvfDivLang

/-- The binary divisibility relation symbol inside `acvfLang`. -/
@[expose] def acvfDivRelSym : acvfLang.Relations 2 := Sum.inr AcvfDivRel.div

/-- Canonical language inclusion `Language.ring →ᴸ acvfLang`. -/
abbrev acvfLHomRing : Language.ring →ᴸ acvfLang := LHom.sumInl

/-- Embed a ring-language term into `acvfLang`. -/
@[expose] def acvfRingTerm {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    acvfLang.Term (α ⊕ Fin n) := acvfLHomRing.onTerm t

/-- Defining identity for `acvfRingTerm`. -/
theorem acvfRingTerm_def {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    acvfRingTerm t = acvfLHomRing.onTerm t := rfl

/-- Ring-language term representing a natural number constant `k : ℕ`. -/
@[expose] def acvfNatRingTerm {α : Type*} {n : ℕ} : ℕ → Language.ring.Term (α ⊕ Fin n)
  | 0 => 0
  | k + 1 => acvfNatRingTerm k + 1

/-- Base case of `acvfNatRingTerm`. -/
@[simp] theorem acvfNatRingTerm_zero {α : Type*} {n : ℕ} :
    (acvfNatRingTerm 0 : Language.ring.Term (α ⊕ Fin n)) = 0 := rfl

/-- Recursive step of `acvfNatRingTerm`. -/
@[simp] theorem acvfNatRingTerm_succ {α : Type*} {n : ℕ} (k : ℕ) :
    (acvfNatRingTerm (k + 1) : Language.ring.Term (α ⊕ Fin n)) = acvfNatRingTerm k + 1 := rfl

/-- Divisibility bounded formula `div(t₁, t₂)` in `acvfLang`. -/
@[expose] def acvfDivF {α : Type*} {n : ℕ} (t₁ t₂ : acvfLang.Term (α ⊕ Fin n)) :
    acvfLang.BoundedFormula α n := Relations.boundedFormula₂ acvfDivRelSym t₁ t₂

/-- Defining identity for `acvfDivF`. -/
theorem acvfDivF_def {α : Type*} {n : ℕ} (t₁ t₂ : acvfLang.Term (α ⊕ Fin n)) :
    acvfDivF t₁ t₂ = Relations.boundedFormula₂ acvfDivRelSym t₁ t₂ := rfl

/-- Realization of `acvfNatRingTerm k` in any compatible commutative ring equals `(k : R)`. -/
theorem acvf_realize_natRingTerm {R : Type*} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    {α : Type*} {n : ℕ} (v : α ⊕ Fin n → R) (k : ℕ) :
    (acvfNatRingTerm k).realize v = (k : R) := by
  induction k with
  | zero => simp [FirstOrder.Ring.realize_zero]
  | succ k ih => simp [FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_one, ih]

/-- Difference term `x - a` in `acvfLang`. -/
@[expose] def acvfSubTerm {α : Type*} (x a : α) : acvfLang.Term α :=
  Term.func (Sum.inl FirstOrder.Ring.addFunc)
    ![Term.var x, Term.func (Sum.inl FirstOrder.Ring.negFunc) ![Term.var a] ]

/-- Realization of `acvfSubTerm x a` equals `v x - v a`. -/
theorem acvfSubTerm_realize {L α : Type*} [Field L]
    [FirstOrder.Ring.CompatibleRing L] [acvfLang.Structure L]
    (hfL : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → L),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (v : α → L) (x a : α) : (acvfSubTerm x a).realize v = v x - v a := by
  dsimp only [acvfSubTerm, Term.realize]
  have h0 : (fun i ↦ (![Term.var a] i : acvfLang.Term α).realize v) = ![v a] := by
    ext i; fin_cases i; rfl
  have hn : funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.negFunc) (fun i ↦
      (![Term.var a] i : acvfLang.Term α).realize v) = -v a := by
    rw [hfL, h0]; exact FirstOrder.Ring.CompatibleRing.funMap_neg (R := L) ![v a]
  have h1 : (fun i ↦ (![Term.var x, Term.func (Sum.inl FirstOrder.Ring.negFunc)
      ![Term.var a] ] i : acvfLang.Term α).realize v) = ![v x, -v a] := by
    ext i; fin_cases i <;> [rfl; exact hn]
  rw [hfL, h1]
  exact (FirstOrder.Ring.CompatibleRing.funMap_add (R := L) ![v x, -v a]).trans
    (sub_eq_add_neg _ _).symm

/-- Translate a one-variable `acvfLang`-term over parameters `v : I → F` to a polynomial in
`F[X]`. -/
@[expose] noncomputable def acvfTermToPoly {F : Type*} [CommRing F] {I : Type*} (v : I → F) :
    acvfLang.Term (I ⊕ Unit) → F[X]
  | .var (.inl i) => Polynomial.C (v i)
  | .var (.inr _) => Polynomial.X
  | .func (.inr f) _ => f.elim
  | .func (.inl f) ts => match f with
    | .zero => 0 | .one => 1 | .neg => -(acvfTermToPoly v (ts 0))
    | .add => acvfTermToPoly v (ts 0) + acvfTermToPoly v (ts 1)
    | .mul => acvfTermToPoly v (ts 0) * acvfTermToPoly v (ts 1)

/-- Realization of a one-variable `acvfLang`-term matches evaluation of `acvfTermToPoly`. -/
theorem acvfTermToPoly_realize {F L : Type*} [CommRing F] [Field L]
    [FirstOrder.Ring.CompatibleRing L] [acvfLang.Structure L]
    (hf : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → L),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    {I : Type*} (φ : F →+* L) (v : I → F) (x : L) (t : acvfLang.Term (I ⊕ Unit)) :
    t.realize (Sum.elim (φ ∘ v) (fun _ ↦ x)) = ((acvfTermToPoly v t).map φ).eval x := by
  induction t with
  | var a => cases a <;> simp [acvfTermToPoly]
  | func f ts ih =>
    rcases f with f | f; swap; · exact f.elim
    cases f <;> simp [Term.realize, hf, FirstOrder.Ring.CompatibleRing.funMap_zero,
      FirstOrder.Ring.CompatibleRing.funMap_one, FirstOrder.Ring.CompatibleRing.funMap_neg,
      FirstOrder.Ring.CompatibleRing.funMap_add, FirstOrder.Ring.CompatibleRing.funMap_mul,
      acvfTermToPoly, ih]

/-- Canonical `acvfLang`-structure on a valued field `(K, O)`. -/
@[expose, instance_reducible]
noncomputable def acvfStructure {K : Type*} [Field K] (O : ValuationSubring K) :
    acvfLang.Structure K :=
  @Language.sumStructure Language.ring acvfDivLang K
    (FirstOrder.Ring.compatibleRingOfRing K).toStructure
    ⟨fun f _ ↦ f.elim, fun r x ↦ match r with | .div => O.valuation (x 0) ≤ O.valuation (x 1)⟩

private def acvfAxTotal : acvfLang.Sentence := ∀' ∀' (acvfDivF &0 &1 ⊔ acvfDivF &1 &0)

private def acvfAxTrans : acvfLang.Sentence :=
  ∀' ∀' ∀' (acvfDivF &0 &1 ⟹ (acvfDivF &1 &2 ⟹ acvfDivF &0 &2))

private def acvfAxMul : acvfLang.Sentence :=
  ∀' ∀' ∀' (acvfDivF &0 &1 ⟹
    acvfDivF (acvfRingTerm (&0 * &2 : Language.ring.Term (Empty ⊕ Fin 3)))
      (acvfRingTerm (&1 * &2 : Language.ring.Term (Empty ⊕ Fin 3))))

private def acvfAxAdd : acvfLang.Sentence :=
  ∀' ∀' ∀' (acvfDivF &0 &2 ⟹ (acvfDivF &1 &2 ⟹
    acvfDivF (acvfRingTerm (&0 + &1 : Language.ring.Term (Empty ⊕ Fin 3))) &2))

private def acvfAxZero : acvfLang.Sentence :=
  ∀' (acvfDivF &0 (acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 1))) ⇔
    (&0 =' acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 1))))

private def acvfAxNontriv : acvfLang.Sentence :=
  ∃' ((∼(&0 =' acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 1)))) ⊓
    (∼(acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 1))) &0)))

/-- First-order theory `ACVF` of algebraically closed nontrivially valued fields. -/
noncomputable def acvfTheory : acvfLang.Theory :=
  acvfLHomRing.onTheory Theory.algClosed ∪
    {acvfAxTotal, acvfAxTrans, acvfAxMul, acvfAxAdd, acvfAxZero, acvfAxNontriv}

/-- First-order theory `ACVF_{p,q}` fixing field characteristic `p` and residue characteristic
`q`. -/
noncomputable def acvfTheoryChar (p q : ℕ) : acvfLang.Theory :=
  acvfTheory ∪
    (if p = 0 then Set.range fun n : ℕ ↦
        ∼(acvfRingTerm (acvfNatRingTerm (n + 1)) ='
          acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 0)))
    else {acvfRingTerm (acvfNatRingTerm p) ='
          acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 0))}) ∪
    (if q = 0 then Set.range fun n : ℕ ↦
        acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
          (acvfRingTerm (acvfNatRingTerm (n + 1)))
    else {∼(acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
          (acvfRingTerm (acvfNatRingTerm q)))})

/-- Defining identity for `acvfTheoryChar`. -/
theorem acvfTheoryChar_def (p q : ℕ) :
    acvfTheoryChar p q =
      acvfTheory ∪
        (if p = 0 then Set.range fun n : ℕ ↦
            ∼(acvfRingTerm (acvfNatRingTerm (n + 1)) ='
              acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 0)))
        else {acvfRingTerm (acvfNatRingTerm p) ='
              acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 0))}) ∪
        (if q = 0 then Set.range fun n : ℕ ↦
            acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
              (acvfRingTerm (acvfNatRingTerm (n + 1)))
        else {∼(acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
              (acvfRingTerm (acvfNatRingTerm q)))}) := by
  unfold acvfTheoryChar; rfl

/-- `ACVF` is contained in `ACVF_{p,q}`. -/
theorem acvfTheory_subset_char (p q : ℕ) : acvfTheory ⊆ acvfTheoryChar p q := by
  rw [acvfTheoryChar_def]; exact Set.subset_union_left.trans Set.subset_union_left

/-- Any algebraically closed field with a nontrivial valuation subring `O ≠ ⊤` models `ACVF`. -/
theorem acvf_models_of_valSubring {K : Type*} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) (hO : O ≠ ⊤) :
    @Theory.Model acvfLang K (acvfStructure O) acvfTheory := by
  let _ := acvfStructure O
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  have hexp : acvfLHomRing.IsExpansionOn K := ⟨fun _ _ ↦ rfl, fun r _ ↦ r.elim⟩
  unfold acvfTheory; rw [Theory.model_union_iff]
  refine ⟨(LHom.onTheory_model acvfLHomRing Theory.algClosed).mpr inferInstance, ?_⟩
  rw [Theory.model_iff]; intro φ hφ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Sentence.Realize, Formula.Realize, acvfAxTotal, acvfDivF,
      BoundedFormula.realize_all, BoundedFormula.realize_sup, BoundedFormula.realize_rel₂]
    exact fun x y ↦ le_total (O.valuation x) (O.valuation y)
  · simp only [Sentence.Realize, Formula.Realize, acvfAxTrans, acvfDivF,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂]
    intro x y z
    change O.valuation x ≤ O.valuation y → O.valuation y ≤ O.valuation z →
      O.valuation x ≤ O.valuation z
    exact le_trans
  · simp only [Sentence.Realize, Formula.Realize, acvfAxMul, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
      LHom.realize_onTerm, FirstOrder.Ring.realize_mul]
    intro x y z hxy; change O.valuation x ≤ O.valuation y at hxy
    change O.valuation (x * z) ≤ O.valuation (y * z)
    rw [map_mul, map_mul]; exact mul_le_mul_of_nonneg_right hxy zero_le
  · simp only [Sentence.Realize, Formula.Realize, acvfAxAdd, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
      LHom.realize_onTerm, FirstOrder.Ring.realize_add]
    intro x y z hxz hyz
    change O.valuation x ≤ O.valuation z at hxz; change O.valuation y ≤ O.valuation z at hyz
    change O.valuation (x + y) ≤ O.valuation z
    exact (O.valuation.map_add x y).trans (max_le hxz hyz)
  · simp only [Sentence.Realize, Formula.Realize, acvfAxZero, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel₂, LHom.realize_onTerm, FirstOrder.Ring.realize_zero]
    intro x; change O.valuation x ≤ O.valuation 0 ↔ x = 0; simp
  · simp only [Sentence.Realize, Formula.Realize, acvfAxNontriv, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, LHom.realize_onTerm,
      FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one]
    obtain ⟨y, hy⟩ : ∃ y : K, y ∉ O := by
      by_contra h; push Not at h; exact hO (top_unique fun x _ ↦ h x)
    have hy0 : y ≠ 0 := fun h0 ↦ hy (h0 ▸ O.zero_mem)
    refine ⟨y⁻¹, inv_ne_zero hy0, ?_⟩
    change ¬ O.valuation (1 : K) ≤ O.valuation y⁻¹
    rw [map_one, map_inv₀, one_le_inv₀ (zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr hy0))]
    exact fun hle ↦ hy ((ValuationSubring.valuation_le_one_iff O y).mp hle)

/-- Ring-language reduct of an `acvfLang`-structure `M`. -/
@[expose, instance_reducible]
def acvfRingStruct (M : Type*) [acvfLang.Structure M] : Language.ring.Structure M :=
  acvfLHomRing.reduct M

/-- Every `acvfLang`-structure is an expansion of its `acvfRingStruct` reduct. -/
theorem acvf_lhom_ring_exp (M : Type*) [acvfLang.Structure M] :
    @LHom.IsExpansionOn Language.ring acvfLang acvfLHomRing M (acvfRingStruct M) _ :=
  LHom.isExpansionOn_reduct acvfLHomRing M

/-- Any model of `ACVF` satisfies `Theory.algClosed` on its ring reduct. -/
theorem acvf_model_algClosed (M : Type*) [acvfLang.Structure M] [h : M ⊨ acvfTheory] :
    @Theory.Model Language.ring M (acvfRingStruct M) Theory.algClosed := by
  have h1 : M ⊨ acvfLHomRing.onTheory Theory.algClosed :=
    (Theory.model_union_iff.mp (by unfold acvfTheory at h; exact h)).1
  exact (@LHom.onTheory_model Language.ring acvfLang M (acvfRingStruct M) _ acvfLHomRing
    (acvf_lhom_ring_exp M) Theory.algClosed).mp h1

/-- Field instance extracted from any model of `ACVF`. -/
@[expose, instance_reducible]
noncomputable def acvfField (M : Type*) [acvfLang.Structure M] [M ⊨ acvfTheory] : Field M :=
  @FirstOrder.Field.fieldOfModelAlgClosed M (acvfRingStruct M) (acvf_model_algClosed M)

/-- Compatible-ring instance extracted from any model of `ACVF`. -/
@[expose, instance_reducible]
noncomputable def acvfCompatRing (M : Type*) [acvfLang.Structure M] [M ⊨ acvfTheory] :
    @FirstOrder.Ring.CompatibleRing M (acvfField M).toAdd (acvfField M).toMul (acvfField M).toNeg
      (acvfField M).toOne (acvfField M).toZero :=
  @FirstOrder.Field.compatibleRingOfModelAlgClosed M (acvfRingStruct M) (acvf_model_algClosed M)

/-- Every model of `ACVF` is algebraically closed. -/
theorem acvf_isAlgClosed (M : Type*) [acvfLang.Structure M] [M ⊨ acvfTheory] :
    @IsAlgClosed M (acvfField M) :=
  @FirstOrder.Field.isAlgClosed_of_model_algClosed M (acvfField M) (acvfCompatRing M)
    (acvf_model_algClosed M)

/-- Extract a nontrivial valuation subring `O ≠ ⊤` from any model `M ⊨ acvfTheory`. -/
theorem acvf_extract_valSubring (M : Type*) [acvfLang.Structure M] [h : M ⊨ acvfTheory] :
    let _ : Field M := acvfField M
    ∃ O : ValuationSubring M, O ≠ ⊤ ∧
      ∀ x y : M, RelMap acvfDivRelSym ![x, y] ↔ O.valuation x ≤ O.valuation y := by
  let _ : Field M := acvfField M; let _ : Language.ring.Structure M := acvfRingStruct M
  let _ : FirstOrder.Ring.CompatibleRing M := acvfCompatRing M
  have hexp : acvfLHomRing.IsExpansionOn M := acvf_lhom_ring_exp M
  have hax := (Theory.model_union_iff.mp (by unfold acvfTheory at h; exact h)).2
  have hmem : ∀ φ, φ ∈ ({acvfAxTotal, acvfAxTrans, acvfAxMul, acvfAxAdd, acvfAxZero,
      acvfAxNontriv} : acvfLang.Theory) → M ⊨ φ := fun φ hφ ↦ Theory.realize_sentence_of_mem _ hφ
  have htot : ∀ x y : M, RelMap acvfDivRelSym ![x, y] ∨ RelMap acvfDivRelSym ![y, x] := fun x y ↦ by
    have hs := hmem acvfAxTotal (by simp)
    simp only [Sentence.Realize, Formula.Realize, acvfAxTotal, acvfDivF,
      BoundedFormula.realize_all, BoundedFormula.realize_sup, BoundedFormula.realize_rel₂] at hs
    simpa [Fin.snoc] using hs x y
  have htr : ∀ x y z : M, RelMap acvfDivRelSym ![x, y] → RelMap acvfDivRelSym ![y, z] →
      RelMap acvfDivRelSym ![x, z] := fun x y z ↦ by
    have hs := hmem acvfAxTrans (by simp)
    simp only [Sentence.Realize, Formula.Realize, acvfAxTrans, acvfDivF,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂] at hs
    simpa [Fin.snoc] using hs x y z
  have hmul : ∀ x y z : M, RelMap acvfDivRelSym ![x, y] →
      RelMap acvfDivRelSym ![x * z, y * z] := fun x y z ↦ by
    have hs := hmem acvfAxMul (by simp)
    simp only [Sentence.Realize, Formula.Realize, acvfAxMul, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
      LHom.realize_onTerm, FirstOrder.Ring.realize_mul] at hs
    simpa [Fin.snoc] using hs x y z
  have hadd : ∀ x y z : M, RelMap acvfDivRelSym ![x, z] → RelMap acvfDivRelSym ![y, z] →
      RelMap acvfDivRelSym ![x + y, z] := fun x y z ↦ by
    have hs := hmem acvfAxAdd (by simp)
    simp only [Sentence.Realize, Formula.Realize, acvfAxAdd, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
      LHom.realize_onTerm, FirstOrder.Ring.realize_add] at hs
    simpa [Fin.snoc] using hs x y z
  have hzero : ∀ x : M, RelMap acvfDivRelSym ![x, 0] ↔ x = 0 := fun x ↦ by
    have hs := hmem acvfAxZero (by simp)
    simp only [Sentence.Realize, Formula.Realize, acvfAxZero, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel₂, LHom.realize_onTerm, FirstOrder.Ring.realize_zero] at hs
    simpa [Fin.snoc] using hs x
  have hnt : ∃ x : M, x ≠ 0 ∧ ¬ RelMap acvfDivRelSym ![1, x] := by
    have hs := hmem acvfAxNontriv (by simp)
    simp only [Sentence.Realize, Formula.Realize, acvfAxNontriv, acvfDivF, acvfRingTerm,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, LHom.realize_onTerm,
      FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one] at hs
    simpa [Fin.snoc] using hs
  have h11 : RelMap acvfDivRelSym ![(1 : M), 1] := (htot 1 1).elim id id
  have h01 : RelMap acvfDivRelSym ![(0 : M), 1] :=
    (htot 0 1).resolve_right fun h10 ↦ one_ne_zero ((hzero 1).mp h10)
  have hneg1 : RelMap acvfDivRelSym ![(-1 : M), 1] := by
    by_contra h1
    have h3 := hmul 1 (-1) (-1) ((htot (-1) 1).resolve_left h1)
    exact h1 (by simpa only [one_mul, neg_mul, neg_neg] using h3)
  let O : ValuationSubring M :=
    { carrier := {x | RelMap acvfDivRelSym ![x, 1]}
      one_mem' := h11, zero_mem' := h01, add_mem' := fun hx hy ↦ hadd _ _ 1 hx hy
      mul_mem' := fun hx hy ↦ htr _ _ _ (by simpa using hmul _ 1 _ hx) hy
      neg_mem' := fun hx ↦ htr _ _ _ (by simpa using hmul _ 1 (-1) hx) hneg1
      mem_or_inv_mem' := fun x ↦ by
        by_cases hx0 : x = 0; · exact Or.inl (hx0 ▸ h01)
        exact (htot x 1).imp id fun hge ↦ by simpa [hx0] using hmul 1 x x⁻¹ hge }
  refine ⟨O, fun htop ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨x, hx0, hnx⟩ := hnt
    have hxinv : x⁻¹ ∈ O := htop.symm ▸ trivial
    have h1 := hmul x⁻¹ 1 x hxinv
    exact hnx (by simpa only [inv_mul_cancel₀ hx0, one_mul] using h1)
  · by_cases hy0 : y = 0
    · subst hy0; simp [hzero]
    have hval_div : O.valuation x ≤ O.valuation y ↔ x / y ∈ O := by
      rw [← ValuationSubring.valuation_le_one_iff O, map_div₀,
        div_le_iff₀ (zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr hy0)), one_mul]
    rw [hval_div]
    change RelMap acvfDivRelSym ![x, y] ↔ RelMap acvfDivRelSym ![x / y, 1]
    exact ⟨fun hxy ↦ by simpa [div_eq_mul_inv, hy0] using hmul x y y⁻¹ hxy,
      fun hdiv ↦ by simpa [div_mul_cancel₀ _ hy0] using hmul (x / y) 1 y hdiv⟩

/-- Valuative balls in a valued field `(K, O)`: closed balls, open balls, and the whole field. -/
inductive ValBall {K : Type*} [Field K] (O : ValuationSubring K) : Type _
  | closed (a : K) (γ : O.ValueGroup)
  | openB (a : K) (γ : O.ValueGroup)
  | univ

/-- Underlying subset of `K` represented by a `ValBall O`. -/
def ValBall.carrier {K : Type*} [Field K] {O : ValuationSubring K} : ValBall O → Set K
  | .closed a γ => {x | O.valuation (x - a) ≤ γ}
  | .openB a γ => {x | O.valuation (x - a) < γ}
  | .univ => Set.univ

/-- Carrier of a closed valuative ball. -/
@[simp] theorem valBall_carrier_closed {K : Type*} [Field K] {O : ValuationSubring K}
    (a : K) (γ : O.ValueGroup) :
    (ValBall.closed a γ).carrier = {x | O.valuation (x - a) ≤ γ} := by
  unfold ValBall.carrier; rfl

/-- Carrier of an open valuative ball. -/
@[simp] theorem valBall_carrier_openB {K : Type*} [Field K] {O : ValuationSubring K}
    (a : K) (γ : O.ValueGroup) :
    (ValBall.openB a γ).carrier = {x | O.valuation (x - a) < γ} := by
  unfold ValBall.carrier; rfl

/-- Carrier of the universal valuative ball. -/
@[simp] theorem valBall_carrier_univ {K : Type*} [Field K] {O : ValuationSubring K} :
    (ValBall.univ (O := O)).carrier = Set.univ := by
  unfold ValBall.carrier; rfl

private theorem valBall_recenter_closed {K : Type*} [Field K] {O : ValuationSubring K}
    {a x : K} {γ : O.ValueGroup} (hx : x ∈ (ValBall.closed a γ).carrier) :
    (ValBall.closed a γ).carrier = (ValBall.closed x γ).carrier := by
  ext y; simp only [valBall_carrier_closed, Set.mem_ofPred_eq] at hx ⊢
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [show y - x = (y - a) + -(x - a) by ring]
    exact (O.valuation.map_add _ _).trans (by rw [O.valuation.map_neg]; exact max_le hy hx)
  · rw [show y - a = (y - x) + (x - a) by ring]
    exact (O.valuation.map_add _ _).trans (max_le hy hx)

private theorem valBall_recenter_open {K : Type*} [Field K] {O : ValuationSubring K}
    {a x : K} {γ : O.ValueGroup} (hx : x ∈ (ValBall.openB a γ).carrier) :
    (ValBall.openB a γ).carrier = (ValBall.openB x γ).carrier := by
  ext y; simp only [valBall_carrier_openB, Set.mem_ofPred_eq] at hx ⊢
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [show y - x = (y - a) - (x - a) by ring]
    exact O.valuation.map_sub_lt hy hx
  · rw [show y - a = (y - x) + (x - a) by ring]
    exact O.valuation.map_add_lt hy hx

/-- Ultrametric trichotomy for valuative balls. -/
theorem valBall_trichotomy {K : Type*} [Field K] {O : ValuationSubring K} (B₁ B₂ : ValBall O) :
    Disjoint B₁.carrier B₂.carrier ∨ B₁.carrier ⊆ B₂.carrier ∨ B₂.carrier ⊆ B₁.carrier := by
  by_cases hne : (B₁.carrier ∩ B₂.carrier).Nonempty
  · right; obtain ⟨x, hx₁, hx₂⟩ := hne
    cases B₁ with
    | univ => exact Or.inr (Set.subset_univ _)
    | closed a₁ γ₁ =>
      rw [valBall_recenter_closed hx₁]
      cases B₂ with
      | univ => exact Or.inl (Set.subset_univ _)
      | closed a₂ γ₂ =>
        rw [valBall_recenter_closed hx₂]; rcases le_total γ₁ γ₂ with h | h
        · exact Or.inl fun y (hy : O.valuation (y - x) ≤ γ₁) ↦ le_trans hy h
        · exact Or.inr fun y (hy : O.valuation (y - x) ≤ γ₂) ↦ le_trans hy h
      | openB a₂ γ₂ =>
        rw [valBall_recenter_open hx₂]; rcases lt_or_ge γ₁ γ₂ with h | h
        · exact Or.inl fun y (hy : O.valuation (y - x) ≤ γ₁) ↦ lt_of_le_of_lt hy h
        · exact Or.inr fun y (hy : O.valuation (y - x) < γ₂) ↦ le_trans hy.le h
    | openB a₁ γ₁ =>
      rw [valBall_recenter_open hx₁]
      cases B₂ with
      | univ => exact Or.inl (Set.subset_univ _)
      | closed a₂ γ₂ =>
        rw [valBall_recenter_closed hx₂]; rcases le_or_gt γ₁ γ₂ with h | h
        · exact Or.inl fun y (hy : O.valuation (y - x) < γ₁) ↦ le_trans hy.le h
        · exact Or.inr fun y (hy : O.valuation (y - x) ≤ γ₂) ↦ lt_of_le_of_lt hy h
      | openB a₂ γ₂ =>
        rw [valBall_recenter_open hx₂]; rcases le_total γ₁ γ₂ with h | h
        · exact Or.inl fun y (hy : O.valuation (y - x) < γ₁) ↦ lt_of_lt_of_le hy h
        · exact Or.inr fun y (hy : O.valuation (y - x) < γ₂) ↦ lt_of_lt_of_le hy h
  · left; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- A Swiss cheese in `(K, O)`: an outer ball minus finitely many pairwise disjoint proper
subballs. -/
@[ext]
structure SwissCheese {K : Type*} [Field K] (O : ValuationSubring K) where
  /-- Outer ball containing the Swiss cheese. -/
  outer : ValBall O
  /-- Finite collection of pairwise disjoint proper subballs removed from `outer`. -/
  holes : Finset (ValBall O)
  /-- Each hole is a strict subset of `outer`. -/
  holes_ssub : ∀ H ∈ holes, H.carrier ⊂ outer.carrier
  /-- Any two distinct holes are disjoint. -/
  holes_disj : (holes : Set (ValBall O)).Pairwise fun H₁ H₂ ↦ Disjoint H₁.carrier H₂.carrier

/-- The subset of `K` cut out by a `SwissCheese O`. -/
def SwissCheese.carrier {K : Type*} [Field K] {O : ValuationSubring K} (S : SwissCheese O)
    : Set K :=
  S.outer.carrier \ ⋃ H ∈ S.holes, H.carrier

/-- Defining equality for `SwissCheese.carrier`. -/
theorem swissCheese_carrier_def {K : Type*} [Field K] {O : ValuationSubring K}
    (S : SwissCheese O) :
    S.carrier = S.outer.carrier \ ⋃ H ∈ S.holes, H.carrier := by
  unfold SwissCheese.carrier; rfl

/-- Predicate that `A : Set K` is a finite union of Swiss cheeses in `(K, O)`. -/
def IsFiniteUnionOfSwissCheeses {K : Type*} [Field K] (O : ValuationSubring K) (A : Set K) : Prop :=
  ∃ s : Finset (SwissCheese O), A = ⋃ S ∈ s, S.carrier

/-- Defining equality for `IsFiniteUnionOfSwissCheeses`. -/
theorem isFiniteUnionOfSwissCheeses_def {K : Type*} [Field K] (O : ValuationSubring K)
    (A : Set K) :
    IsFiniteUnionOfSwissCheeses O A = (∃ s : Finset (SwissCheese O), A = ⋃ S ∈ s, S.carrier) := by
  unfold IsFiniteUnionOfSwissCheeses; rfl

/-- Characterization of `IsFiniteUnionOfSwissCheeses`. -/
theorem isFiniteUnionOfSwissCheeses_iff {K : Type*} [Field K] (O : ValuationSubring K)
    (A : Set K) :
    IsFiniteUnionOfSwissCheeses O A ↔ ∃ s : Finset (SwissCheese O), A = ⋃ S ∈ s, S.carrier := by
  rw [isFiniteUnionOfSwissCheeses_def]

/-- The empty set is a finite union of Swiss cheeses. -/
theorem swissCheese_empty {K : Type*} [Field K] (O : ValuationSubring K) :
    IsFiniteUnionOfSwissCheeses O ∅ := ⟨∅, by simp⟩

/-- A single Swiss cheese is a finite union of Swiss cheeses. -/
theorem swissCheese_single {K : Type*} [Field K] {O : ValuationSubring K}
    (S : SwissCheese O) : IsFiniteUnionOfSwissCheeses O S.carrier := ⟨{S}, by simp⟩

/-- Every valuative ball is a finite union of Swiss cheeses. -/
theorem swissCheese_ball {K : Type*} [Field K] {O : ValuationSubring K} (B : ValBall O) :
    IsFiniteUnionOfSwissCheeses O B.carrier :=
  ⟨{⟨B, ∅, by simp, by simp⟩}, by simp [swissCheese_carrier_def]⟩

/-- The whole field `Set.univ` is a finite union of Swiss cheeses. -/
theorem swissCheese_univ {K : Type*} [Field K] (O : ValuationSubring K) :
    IsFiniteUnionOfSwissCheeses O Set.univ := swissCheese_ball (O := O) .univ

/-- Finite unions of Swiss cheeses are closed under binary union. -/
theorem swissCheese_union {K : Type*} [Field K] {O : ValuationSubring K} {A B : Set K}
    (hA : IsFiniteUnionOfSwissCheeses O A) (hB : IsFiniteUnionOfSwissCheeses O B) :
    IsFiniteUnionOfSwissCheeses O (A ∪ B) := by
  classical
  obtain ⟨s₁, rfl⟩ := hA; obtain ⟨s₂, rfl⟩ := hB
  refine ⟨s₁ ∪ s₂, ?_⟩; ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]
  exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inl hi, hx⟩)
      (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inr hi, hx⟩),
    fun ⟨i, hi, hx⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hx⟩) (fun h ↦ Or.inr ⟨i, h, hx⟩)⟩

/-- Finite unions of Swiss cheeses are closed under finite indexed unions. -/
theorem swissCheese_biUnion {K ι : Type*} [Field K] {O : ValuationSubring K}
    (s : Finset ι) (f : ι → Set K) (hf : ∀ i ∈ s, IsFiniteUnionOfSwissCheeses O (f i)) :
    IsFiniteUnionOfSwissCheeses O (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using swissCheese_empty O
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact swissCheese_union (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem swissCheese_sdiff_ball {K : Type*} [Field K] {O : ValuationSubring K}
    (S : SwissCheese O) (H : ValBall O) : IsFiniteUnionOfSwissCheeses O (S.carrier \ H.carrier)
      := by
  classical
  rcases valBall_trichotomy H S.outer with hdisj | hsub | hsup
  · have hEq : S.carrier \ H.carrier = S.carrier := by
      ext x; exact ⟨And.left, fun hx ↦ ⟨hx, fun hxH ↦ Set.disjoint_left.mp hdisj hxH hx.1⟩⟩
    rw [hEq]; exact swissCheese_single S
  · by_cases heq : H.carrier = S.outer.carrier
    · have hEq : S.carrier \ H.carrier = ∅ := by
        ext x; simp [swissCheese_carrier_def, heq]
      rw [hEq]; exact swissCheese_empty O
    have hssub : H.carrier ⊂ S.outer.carrier := ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
    by_cases hcov : ∃ K' ∈ S.holes, H.carrier ⊆ K'.carrier
    · obtain ⟨K', hK', hHK⟩ := hcov
      have hEq : S.carrier \ H.carrier = S.carrier := by
        ext x; simp only [Set.mem_sdiff, swissCheese_carrier_def, Set.mem_iUnion, not_exists]
        exact ⟨And.left, fun h ↦ ⟨h, fun hxH ↦ h.2 K' hK' (hHK hxH)⟩⟩
      rw [hEq]; exact swissCheese_single S
    · push Not at hcov
      let holes' := insert H (S.holes.filter fun K' ↦ ¬ K'.carrier ⊆ H.carrier)
      have hdisj_H : ∀ K' ∈ S.holes, ¬ K'.carrier ⊆ H.carrier →
          Disjoint H.carrier K'.carrier := fun K' hK' hnot ↦
        (valBall_trichotomy H K').resolve_right (by push Not; exact ⟨hcov K' hK', hnot⟩)
      refine ⟨{⟨S.outer, holes', fun B hB ↦ (Finset.mem_insert.mp hB).elim (· ▸ hssub)
        fun hB' ↦ S.holes_ssub B (Finset.mem_filter.mp hB').1,
        fun B₁ hB₁ B₂ hB₂ hne ↦ by
          rcases Finset.mem_insert.mp hB₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.mp hB₂ with rfl | h₂
          · exact absurd rfl hne
          · exact hdisj_H B₂ (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₂).2
          · exact (hdisj_H B₁ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₁).2).symm
          · exact S.holes_disj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne⟩}, ?_⟩
      ext x; simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, swissCheese_carrier_def,
        holes', Set.mem_sdiff, Set.mem_iUnion, Finset.mem_insert, Finset.mem_filter, not_exists]
      refine ⟨fun ⟨⟨hxo, hxh⟩, hxH⟩ ↦ ⟨hxo, fun B hB ↦ hB.elim (· ▸ hxH) fun h ↦ hxh B h.1⟩,
        fun ⟨hxo, hx'⟩ ↦ ⟨⟨hxo, fun B hBS hxB ↦ ?_⟩, hx' H (Or.inl rfl)⟩⟩
      by_cases hsubB : B.carrier ⊆ H.carrier
      · exact hx' H (Or.inl rfl) (hsubB hxB)
      · exact hx' B (Or.inr ⟨hBS, hsubB⟩) hxB
  · have hEq : S.carrier \ H.carrier = ∅ := by
      ext x; simp only [Set.mem_sdiff, swissCheese_carrier_def, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hxo, _⟩, hxH⟩; exact hxH (hsup hxo)
    rw [hEq]; exact swissCheese_empty O

private theorem swissCheese_sdiff_finset_balls {K : Type*} [Field K] {O : ValuationSubring K}
    {A : Set K} (hA : IsFiniteUnionOfSwissCheeses O A) (ℋ : Finset (ValBall O)) :
    IsFiniteUnionOfSwissCheeses O (A \ ⋃ H ∈ ℋ, H.carrier) := by
  classical
  induction ℋ using Finset.induction with
  | empty => simpa using hA
  | @insert H ℋ _ ih =>
    have hEq1 : A \ ⋃ B ∈ insert H ℋ, B.carrier = (A \ ⋃ B ∈ ℋ, B.carrier) \ H.carrier := by
      ext x; simp [not_or, and_comm, and_left_comm]
    rw [hEq1]; obtain ⟨s, hs⟩ := ih
    have hEq2 : (⋃ S ∈ s, S.carrier) \ H.carrier = ⋃ S ∈ s, (S.carrier \ H.carrier) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_iUnion]; tauto
    rw [hs, hEq2]; exact swissCheese_biUnion s _ fun S _ ↦ swissCheese_sdiff_ball S H

/-- Finite unions of Swiss cheeses are closed under binary intersection. -/
theorem swissCheese_inter {K : Type*} [Field K] {O : ValuationSubring K} {A B : Set K}
    (hA : IsFiniteUnionOfSwissCheeses O A) (hB : IsFiniteUnionOfSwissCheeses O B) :
    IsFiniteUnionOfSwissCheeses O (A ∩ B) := by
  classical
  obtain ⟨s₁, rfl⟩ := hA; obtain ⟨s₂, rfl⟩ := hB
  rw [Set.iUnion₂_inter]; refine swissCheese_biUnion s₁ _ fun S₁ _ ↦ ?_
  rw [Set.inter_iUnion₂]; refine swissCheese_biUnion s₂ _ fun S₂ _ ↦ ?_
  rcases valBall_trichotomy S₁.outer S₂.outer with hdisj | hsub | hsup
  · have hEq : S₁.carrier ∩ S₂.carrier = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono Set.sdiff_subset Set.sdiff_subset)
    rw [hEq]; exact swissCheese_empty O
  · have hEq : S₁.carrier ∩ S₂.carrier = S₁.carrier \ ⋃ H ∈ S₂.holes, H.carrier := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, swissCheese_carrier_def]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsub h1.1, h2⟩⟩
    rw [hEq]; exact swissCheese_sdiff_finset_balls (swissCheese_single S₁) S₂.holes
  · have hEq : S₁.carrier ∩ S₂.carrier = S₂.carrier \ ⋃ H ∈ S₁.holes, H.carrier := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, swissCheese_carrier_def]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨hsup h2.1, h1⟩, h2⟩⟩
    rw [hEq]; exact swissCheese_sdiff_finset_balls (swissCheese_single S₂) S₁.holes

/-- Finite unions of Swiss cheeses are closed under complement. -/
theorem swissCheese_compl {K : Type*} [Field K] {O : ValuationSubring K} {A : Set K}
    (hA : IsFiniteUnionOfSwissCheeses O A) : IsFiniteUnionOfSwissCheeses O Aᶜ := by
  classical
  obtain ⟨s, rfl⟩ := hA
  induction s using Finset.induction with
  | empty => simpa using swissCheese_univ O
  | @insert S s _ ih =>
    rw [Finset.set_biUnion_insert, Set.compl_union]; refine swissCheese_inter ?_ ih
    have hEq : S.carrierᶜ = (Set.univ \ S.outer.carrier) ∪ ⋃ H ∈ S.holes, H.carrier := by
      ext x; simp only [Set.mem_compl_iff, swissCheese_carrier_def, Set.mem_sdiff, Set.mem_union,
        Set.mem_univ, true_and, not_and, not_not]; tauto
    rw [hEq]
    exact swissCheese_union
      (by simpa [swissCheese_carrier_def] using
        swissCheese_sdiff_ball (⟨.univ, ∅, by simp, by simp⟩ : SwissCheese O) S.outer)
      (swissCheese_biUnion S.holes _ fun H _ ↦ swissCheese_ball H)

/-- Boolean-algebra closure of finite unions of Swiss cheeses in any valued field `(K, O)`. -/
theorem acvf_swissCheese_booleanAlgebra {K : Type*} [Field K] (O : ValuationSubring K) :
    IsFiniteUnionOfSwissCheeses O ∅ ∧ IsFiniteUnionOfSwissCheeses O Set.univ ∧
      (∀ A B, IsFiniteUnionOfSwissCheeses O A → IsFiniteUnionOfSwissCheeses O B →
        IsFiniteUnionOfSwissCheeses O (A ∪ B)) ∧
      (∀ A B, IsFiniteUnionOfSwissCheeses O A → IsFiniteUnionOfSwissCheeses O B →
        IsFiniteUnionOfSwissCheeses O (A ∩ B)) ∧
      (∀ A, IsFiniteUnionOfSwissCheeses O A → IsFiniteUnionOfSwissCheeses O Aᶜ) :=
  ⟨swissCheese_empty O, swissCheese_univ O, fun _ _ ↦ swissCheese_union,
    fun _ _ ↦ swissCheese_inter, fun _ ↦ swissCheese_compl⟩

/-- Every element of an algebraically closed field has a `d`-th root for `0 < d`. -/
theorem isAlgClosed_exists_pow_eq {K : Type*} [Field K] [IsAlgClosed K]
    (c : K) {d : ℕ} (hd : 0 < d) : ∃ r : K, r ^ d = c := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ d - Polynomial.C c)
    (by rw [Polynomial.degree_X_pow_sub_C hd]; exact Nat.cast_ne_zero.mpr hd.ne')
  exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩

/-- Product over a multiset of a constant function equals `c ^ s.card`. -/
theorem multiset_prod_const {α β : Type*} [CommMonoid β] (s : Multiset α) (f : α → β)
    (c : β) (h : ∀ r ∈ s, f r = c) : (s.map f).prod = c ^ s.card := by
  rw [Multiset.map_congr rfl h, Multiset.map_const', Multiset.prod_replicate]

/-- Ultrametric dominance `v(z - y) < v(x - y)` implies `v(x - z) = v(x - y)`. -/
theorem val_sub_eq_left_of_lt_sub {L : Type*} [Field L] (O : ValuationSubring L)
    {x y z : L} (h : O.valuation (z - y) < O.valuation (x - y)) :
    O.valuation (x - z) = O.valuation (x - y) := by
  rw [show x - z = (x - y) + -(z - y) by ring,
    O.valuation.map_add_of_distinct_val (by rw [O.valuation.map_neg]; exact ne_of_gt h),
    O.valuation.map_neg, max_eq_left h.le]

/-- Ultrametric dominance `v(x - y) < v(z - y)` implies `v(x - z) = v(z - y)`. -/
theorem val_sub_eq_right_of_lt_sub {L : Type*} [Field L] (O : ValuationSubring L)
    {x y z : L} (h : O.valuation (x - y) < O.valuation (z - y)) :
    O.valuation (x - z) = O.valuation (z - y) := by
  rw [show x - z = (x - y) + -(z - y) by ring,
    O.valuation.map_add_of_distinct_val (by rw [O.valuation.map_neg]; exact ne_of_lt h),
    O.valuation.map_neg, max_eq_right h.le]

private theorem val_pow_le_iff {K : Type*} [Field K] [IsAlgClosed K] (O : ValuationSubring K)
    (a c₁ c₂ : K) (m n : ℕ) :
    IsFiniteUnionOfSwissCheeses O
      {x : K | O.valuation c₁ * O.valuation (x - a) ^ m ≤
        O.valuation c₂ * O.valuation (x - a) ^ n} := by
  classical
  set S : Set K :=
    {x | O.valuation c₁ * O.valuation (x - a) ^ m ≤ O.valuation c₂ * O.valuation (x - a) ^ n}
  have hpt : IsFiniteUnionOfSwissCheeses O ({a} : Set K) := by
    have hEq : ({a} : Set K) = (ValBall.closed (O := O) a 0).carrier := by
      ext x; simp [sub_eq_zero]
    rw [hEq]; exact swissCheese_ball _
  have hsp : S = (S ∩ {a}) ∪ (S ∩ ({a} : Set K)ᶜ) := by ext x; simp
  rw [hsp]; refine swissCheese_union ?_ ?_
  · by_cases ha : a ∈ S
    · have hEq : S ∩ {a} = {a} := by ext x; exact ⟨And.right, fun h ↦ ⟨h ▸ ha, h⟩⟩
      rwa [hEq]
    · have hEq : S ∩ {a} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro hx rfl; exact ha hx
      rw [hEq]; exact swissCheese_empty O
  by_cases hc1 : c₁ = 0
  · have hEq : S ∩ ({a} : Set K)ᶜ = ({a} : Set K)ᶜ := by ext x; simp [S, hc1]
    rw [hEq]; exact swissCheese_compl hpt
  by_cases hc2 : c₂ = 0
  · have hEq : S ∩ ({a} : Set K)ᶜ = ∅ := by
      ext x; simp only [S, hc2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff, map_zero, zero_mul, nonpos_iff_eq_zero, mul_eq_zero,
        pow_eq_zero_iff', Valuation.zero_iff, sub_eq_zero, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, hne⟩; exact h.elim hc1 fun ⟨h', _⟩ ↦ hne h'
    rw [hEq]; exact swissCheese_empty O
  have hv1 : 0 < O.valuation c₁ := zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr hc1)
  have hv2 : 0 < O.valuation c₂ := zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr hc2)
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨r, hr⟩ := isAlgClosed_exists_pow_eq (c₁ / c₂) (Nat.sub_pos_of_lt hlt)
    have hEq : S ∩ ({a} : Set K)ᶜ = (ValBall.openB (O := O) a (O.valuation r)).carrierᶜ ∩
        ({a} : Set K)ᶜ := by
      ext x; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff, valBall_carrier_openB, not_lt]
      refine and_congr_left fun hne ↦ ?_
      have hvx := zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      rw [show n = (n - m) + m by omega, pow_add, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos hvx m),
        ← div_le_iff₀' hv2, ← map_div₀, ← hr, map_pow,
        pow_le_pow_iff_left₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hlt)]
    rw [hEq]; exact swissCheese_inter (swissCheese_compl (swissCheese_ball _))
      (swissCheese_compl hpt)
  · by_cases hle : O.valuation c₁ ≤ O.valuation c₂
    · have hEq : S ∩ ({a} : Set K)ᶜ = ({a} : Set K)ᶜ := by
        ext x; exact ⟨And.right, fun h ↦ ⟨mul_le_mul_of_nonneg_right hle zero_le, h⟩⟩
      rw [hEq]; exact swissCheese_compl hpt
    · have hEq : S ∩ ({a} : Set K)ᶜ = ∅ := by
        ext x; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h hne; exact hle ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.mpr
          (O.valuation.ne_zero_iff.mpr (sub_ne_zero.mpr hne))) m)).mp h)
      rw [hEq]; exact swissCheese_empty O
  · obtain ⟨r, hr⟩ := isAlgClosed_exists_pow_eq (c₂ / c₁) (Nat.sub_pos_of_lt hgt)
    have hEq : S ∩ ({a} : Set K)ᶜ = (ValBall.closed (O := O) a (O.valuation r)).carrier ∩
        ({a} : Set K)ᶜ := by
      ext x; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff, valBall_carrier_closed]
      refine and_congr_left fun hne ↦ ?_
      have hvx := zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      rw [show m = (m - n) + n by omega, pow_add, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos hvx n),
        ← le_div_iff₀' hv1, ← map_div₀, ← hr, map_pow,
        pow_le_pow_iff_left₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hgt)]
    rw [hEq]; exact swissCheese_inter (swissCheese_ball _) (swissCheese_compl hpt)

private theorem acvf_multiset_prod_swissCheese {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (O : ValuationSubring K) (n : ℕ) :
    ∀ (c₁ c₂ : K) (s₁ s₂ : Multiset K), (s₁.toFinset ∪ s₂.toFinset).card ≤ n →
      IsFiniteUnionOfSwissCheeses O
        {x : K | O.valuation c₁ * (s₁.map fun r ↦ O.valuation (x - r)).prod ≤
          O.valuation c₂ * (s₂.map fun r ↦ O.valuation (x - r)).prod} := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro c₁ c₂ s₁ s₂ hcard
  let R : Finset K := s₁.toFinset ∪ s₂.toFinset
  -- Step 1: Base cases with at most one distinct root.
  by_cases hR0 : R.card = 0
  · have hs1 : s₁ = 0 :=
      Multiset.toFinset_eq_empty.mp (Finset.union_eq_empty.mp (Finset.card_eq_zero.mp hR0)).1
    have hs2 : s₂ = 0 :=
      Multiset.toFinset_eq_empty.mp (Finset.union_eq_empty.mp (Finset.card_eq_zero.mp hR0)).2
    subst hs1 hs2; simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    by_cases h : O.valuation c₁ ≤ O.valuation c₂ <;> simp [h, swissCheese_univ, swissCheese_empty]
  by_cases hR1 : R.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hR1
    have hrep : ∀ s : Multiset K, s.toFinset ⊆ R →
        ∀ x : K, (s.map fun r ↦ O.valuation (x - r)).prod = O.valuation (x - a) ^ s.card :=
      fun s hs x ↦ multiset_prod_const s _ _ fun r hr ↦ by
        have hrm := hs (Multiset.mem_toFinset.mpr hr); rw [ha] at hrm
        rw [Finset.mem_singleton.mp hrm]
    have hEq : {x : K | O.valuation c₁ * (s₁.map fun r ↦ O.valuation (x - r)).prod ≤
        O.valuation c₂ * (s₂.map fun r ↦ O.valuation (x - r)).prod} =
        {x : K | O.valuation c₁ * O.valuation (x - a) ^ s₁.card ≤
          O.valuation c₂ * O.valuation (x - a) ^ s₂.card} := by
      ext x; simp [hrep s₁ Finset.subset_union_left, hrep s₂ Finset.subset_union_right]
    rw [hEq]; exact val_pow_le_iff O a c₁ c₂ s₁.card s₂.card
  -- Step 2: Partition K by maximum root separation δ = max_{r₁, r₂ ∈ R} v(r₁ - r₂).
  obtain ⟨r₀, hr₀⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  have hRR : (R ×ˢ R).Nonempty := ⟨(r₀, r₀), Finset.mem_product.mpr ⟨hr₀, hr₀⟩⟩
  let δ : O.ValueGroup := (R ×ˢ R).sup' hRR fun p ↦ O.valuation (p.1 - p.2)
  have hδ_le : ∀ r₁ ∈ R, ∀ r₂ ∈ R, O.valuation (r₁ - r₂) ≤ δ := fun r₁ h₁ r₂ h₂ ↦
    Finset.le_sup' (f := fun p : K × K ↦ O.valuation (p.1 - p.2)) (b := (r₁, r₂))
      (Finset.mem_product.mpr ⟨h₁, h₂⟩)
  obtain ⟨⟨p₁, p₂⟩, hp_mem, hp_eq⟩ :=
    Finset.exists_mem_eq_sup' hRR fun p : K × K ↦ O.valuation (p.1 - p.2)
  set A := {x : K | O.valuation c₁ * (s₁.map fun r ↦ O.valuation (x - r)).prod ≤
    O.valuation c₂ * (s₂.map fun r ↦ O.valuation (x - r)).prod}
  let B_out := (ValBall.closed (O := O) r₀ δ).carrierᶜ
  let B_rem :=
    (ValBall.closed (O := O) r₀ δ).carrier \ ⋃ r ∈ R, (ValBall.openB (O := O) r δ).carrier
  have hcov : A = (A ∩ B_out) ∪ (A ∩ B_rem) ∪
      ⋃ r ∈ R, (A ∩ (ValBall.openB (O := O) r δ).carrier) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
      Set.mem_iUnion, B_out, B_rem]; tauto
  rw [hcov]
  refine swissCheese_union (swissCheese_union ?_ ?_) (swissCheese_biUnion R _ fun r _ ↦ ?_)
  · -- Step 3a: Outer region v(x - r₀) > δ collapses all roots to r₀.
    have hEq : A ∩ B_out = {x : K | O.valuation c₁ * O.valuation (x - r₀) ^ s₁.card ≤
        O.valuation c₂ * O.valuation (x - r₀) ^ s₂.card} ∩ B_out := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B_out, Set.mem_compl_iff,
        valBall_carrier_closed, not_le, A]
      refine and_congr_left fun hx ↦ ?_
      have hprod : ∀ s : Multiset K, s.toFinset ⊆ R →
          (s.map fun r ↦ O.valuation (x - r)).prod = O.valuation (x - r₀) ^ s.card :=
        fun s hs ↦ multiset_prod_const s _ _ fun r hr ↦ by
          have hlt := lt_of_le_of_lt (hδ_le r₀ hr₀ r (hs (Multiset.mem_toFinset.mpr hr))) hx
          rw [show x - r = (x - r₀) + (r₀ - r) by ring,
            O.valuation.map_add_of_distinct_val (ne_of_gt hlt), max_eq_left hlt.le]
      rw [hprod s₁ Finset.subset_union_left, hprod s₂ Finset.subset_union_right]
    rw [hEq]
    exact swissCheese_inter (val_pow_le_iff O r₀ c₁ c₂ s₁.card s₂.card)
      (swissCheese_compl (swissCheese_ball _))
  · -- Step 3b: Remainder shell B_rem has constant valuation δ to every root.
    have hrem_sc : IsFiniteUnionOfSwissCheeses O B_rem := by
      classical
      have hEq : B_rem = (ValBall.closed (O := O) r₀ δ).carrier \
          ⋃ H ∈ R.image (fun r ↦ ValBall.openB (O := O) r δ), H.carrier := by simp [B_rem]
      rw [hEq]; exact swissCheese_sdiff_finset_balls (swissCheese_ball _) _
    have hconst : ∀ x ∈ B_rem,
        (x ∈ A ↔ O.valuation c₁ * δ ^ s₁.card ≤ O.valuation c₂ * δ ^ s₂.card) := by
      intro x ⟨hx_le, hx_not⟩
      simp only [Set.mem_iUnion, valBall_carrier_closed, valBall_carrier_openB, Set.mem_ofPred_eq,
        not_exists, not_lt] at hx_le hx_not
      have hprod : ∀ s : Multiset K, s.toFinset ⊆ R →
          (s.map fun r ↦ O.valuation (x - r)).prod = δ ^ s.card :=
        fun s hs ↦ multiset_prod_const s _ _ fun r hr ↦ by
          have hrR := hs (Multiset.mem_toFinset.mpr hr)
          apply le_antisymm _ (hx_not r hrR); rw [show x - r = (x - r₀) + (r₀ - r) by ring]
          exact (O.valuation.map_add _ _).trans (max_le hx_le (hδ_le r₀ hr₀ r hrR))
      simp only [A, Set.mem_ofPred_eq, hprod s₁ Finset.subset_union_left,
        hprod s₂ Finset.subset_union_right]
    by_cases hδc : O.valuation c₁ * δ ^ s₁.card ≤ O.valuation c₂ * δ ^ s₂.card
    · have hEq : A ∩ B_rem = B_rem := by
        ext x; exact ⟨And.right, fun hx ↦ ⟨(hconst x hx).mpr hδc, hx⟩⟩
      rwa [hEq]
    · have hEq : A ∩ B_rem = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hA hx ↦ hδc ((hconst x hx).mp hA)
      rw [hEq]; exact swissCheese_empty O
  · -- Step 4: Each open ball B_{<δ}(r) misses at least one diametral root, closing by induction.
    let P : K → Prop := fun u ↦ O.valuation (u - r) < δ
    let s₁_in := s₁.filter P; let s₁_out := s₁.filter (fun u ↦ ¬ P u)
    let s₂_in := s₂.filter P; let s₂_out := s₂.filter (fun u ↦ ¬ P u)
    let c₁' := c₁ * (s₁_out.map fun u ↦ r - u).prod
    let c₂' := c₂ * (s₂_out.map fun u ↦ r - u).prod
    have hlt_card : (s₁_in.toFinset ∪ s₂_in.toFinset).card < R.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
      · intro u hu; simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filter,
          s₁_in, s₂_in] at hu
        exact Finset.mem_union.mpr (hu.imp (fun h ↦ Multiset.mem_toFinset.mpr h.1)
          (fun h ↦ Multiset.mem_toFinset.mpr h.1))
      · have hpP : ∀ p ∈ R, p ∈ s₁_in.toFinset ∪ s₂_in.toFinset → P p := fun p _ hp ↦ by
          simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filter, s₁_in,
            s₂_in] at hp
          exact hp.elim And.right And.right
        exact ne_of_lt (by
          rw [show p₁ - p₂ = (p₁ - r) - (p₂ - r) by ring]
          exact O.valuation.map_sub_lt
            (hpP _ (Finset.mem_product.mp hp_mem).1 (heq ▸ (Finset.mem_product.mp hp_mem).1))
            (hpP _ (Finset.mem_product.mp hp_mem).2 (heq ▸ (Finset.mem_product.mp hp_mem).2)))
          hp_eq.symm
    have hEq : A ∩ (ValBall.openB (O := O) r δ).carrier =
        {x : K | O.valuation c₁' * (s₁_in.map fun u ↦ O.valuation (x - u)).prod ≤
          O.valuation c₂' * (s₂_in.map fun u ↦ O.valuation (x - u)).prod} ∩
        (ValBall.openB (O := O) r δ).carrier := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, valBall_carrier_openB, A]
      refine and_congr_left fun hx ↦ ?_
      have hfac : ∀ s : Multiset K, (s.map fun u ↦ O.valuation (x - u)).prod =
          O.valuation ((s.filter fun u ↦ ¬ P u).map fun u ↦ r - u).prod *
            ((s.filter P).map fun u ↦ O.valuation (x - u)).prod := fun s ↦ by
        conv_lhs => rw [← Multiset.filter_add_not P s, Multiset.map_add, Multiset.prod_add,
          mul_comm]
        rw [map_multiset_prod, Multiset.map_map]; congr 1; apply congrArg Multiset.prod
        apply Multiset.map_congr rfl; intro u hu
        have hlt : O.valuation (x - r) < O.valuation (r - u) := by
          rw [show r - u = -(u - r) by ring, O.valuation.map_neg]
          exact lt_of_lt_of_le hx (not_lt.mp (Multiset.mem_filter.mp hu).2)
        rw [show x - u = (x - r) + (r - u) by ring,
          O.valuation.map_add_of_distinct_val (ne_of_lt hlt), max_eq_right hlt.le,
          Function.comp_apply]
      simp only [c₁', c₂', map_mul, mul_assoc, s₁_in, s₁_out, s₂_in, s₂_out]; rw [hfac s₁, hfac s₂]
    rw [hEq]
    exact swissCheese_inter (ih _ (lt_of_lt_of_le hlt_card hcard) c₁' c₂' s₁_in s₂_in le_rfl)
      (swissCheese_ball _)

/-- Valuation of a split polynomial evaluated after base change `ψ : F →+* L`. -/
theorem acvf_val_eval_roots {F L : Type*} [Field F] [Field L] [IsAlgClosed F]
    (ψ : F →+* L) (O : ValuationSubring L) (b : L) (f : F[X]) :
    O.valuation ((f.map ψ).eval b) =
      O.valuation (ψ f.leadingCoeff) * (f.roots.map fun r : F ↦ O.valuation (b - ψ r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, map_mul, map_multiset_prod,
    Multiset.map_map, Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.eval_sub, Polynomial.eval_X]

/-- Every polynomial valuation-inequality set `{x | v(f x) ≤ v(g x)}` over an algebraically closed
valued field is a finite union of Swiss cheeses. -/
theorem acvf_atomic_div_isFiniteUnionOfSwissCheeses {K : Type*} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) (f g : K[X]) :
    IsFiniteUnionOfSwissCheeses O {x : K | O.valuation (f.eval x) ≤ O.valuation (g.eval x)} := by
  classical
  have hprod : ∀ (p : K[X]) (x : K),
      O.valuation (p.eval x) =
        O.valuation p.leadingCoeff * (p.roots.map fun r ↦ O.valuation (x - r)).prod :=
    fun p x ↦ by simpa using acvf_val_eval_roots (RingHom.id K) O x p
  have hEq : {x : K | O.valuation (f.eval x) ≤ O.valuation (g.eval x)} =
      {x : K | O.valuation f.leadingCoeff * (f.roots.map fun r ↦ O.valuation (x - r)).prod ≤
        O.valuation g.leadingCoeff * (g.roots.map fun r ↦ O.valuation (x - r)).prod} := by
    ext x; simp [hprod]
  rw [hEq]
  exact acvf_multiset_prod_swissCheese O _ f.leadingCoeff g.leadingCoeff f.roots g.roots le_rfl

/-- Every polynomial equality set `{x | f x = g x}` over an algebraically closed valued field is a
finite union of Swiss cheeses. -/
theorem acvf_atomic_eq_isFiniteUnionOfSwissCheeses {K : Type*} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) (f g : K[X]) :
    IsFiniteUnionOfSwissCheeses O {x : K | f.eval x = g.eval x} := by
  rw [show {x : K | f.eval x = g.eval x} =
      {x : K | O.valuation ((f - g).eval x) ≤ O.valuation ((0 : K[X]).eval x)} by
    ext x; simp [sub_eq_zero] ]
  exact acvf_atomic_div_isFiniteUnionOfSwissCheeses O (f - g) 0

/-- Concrete non-vacuity witness for nontrivial Swiss cheeses on `ℚ` and `ACVF` models on
`AlgebraicClosure ℚ`. -/
theorem swissCheese_nonempty_witness :
    (∃ (O : ValuationSubring ℚ) (S : SwissCheese O),
      S.carrier.Nonempty ∧ S.carrier ≠ Set.univ ∧ IsFiniteUnionOfSwissCheeses O S.carrier) ∧
      (∃ (O' : ValuationSubring (AlgebraicClosure ℚ)), O' ≠ ⊤ ∧
        @Theory.Model acvfLang (AlgebraicClosure ℚ) (acvfStructure O') acvfTheory ∧
        IsFiniteUnionOfSwissCheeses O'
          {x : AlgebraicClosure ℚ | O'.valuation (x ^ 2 - 1) ≤ O'.valuation (x - 5)}) := by
  let O := ValuationSubring.ratFiveValuationSubring
  have h5_nmem : (5⁻¹ : ℚ) ∉ O := by
    rw [ValuationSubring.mem_ratFiveValuationSubring_iff]; norm_num
  have hsub : (ValBall.openB (O := O) (0 : ℚ) 1).carrier ⊂
      (ValBall.closed (O := O) (0 : ℚ) 1).carrier := by
    refine ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · simp only [valBall_carrier_openB, Set.mem_ofPred_eq] at hx
      simp only [valBall_carrier_closed, Set.mem_ofPred_eq]; exact hx.le
    · have h1 : (1 : ℚ) ∈ (ValBall.closed (O := O) 0 1).carrier := by simp
      rw [← heq] at h1; simp at h1
  let S : SwissCheese O := ⟨.closed 0 1, {.openB 0 1}, fun H hH ↦ by
    rw [Finset.mem_singleton.mp hH]; exact hsub, by simp⟩
  have h1S : (1 : ℚ) ∈ S.carrier := by simp [S, swissCheese_carrier_def]
  have h5invS : (5⁻¹ : ℚ) ∉ S.carrier := fun h ↦ by
    simp only [S, swissCheese_carrier_def, Set.mem_sdiff, valBall_carrier_closed, sub_zero,
      Set.mem_ofPred_eq, ValuationSubring.valuation_le_one_iff] at h
    exact h5_nmem h.1
  refine ⟨⟨O, S, ⟨1, h1S⟩, fun hU ↦ h5invS (hU ▸ trivial), swissCheese_single S⟩, ?_⟩
  obtain ⟨O', hO'_comap⟩ := ValuationSubring.exists_comap_eq (L := AlgebraicClosure ℚ) O
  have hO'_nt : O' ≠ ⊤ := fun ht ↦ h5_nmem (by
    rw [← hO'_comap, ValuationSubring.mem_comap, ht]; trivial)
  refine ⟨O', hO'_nt, acvf_models_of_valSubring O' hO'_nt, ?_⟩
  let f : (AlgebraicClosure ℚ)[X] := Polynomial.X ^ 2 - 1
  let g : (AlgebraicClosure ℚ)[X] := Polynomial.X - Polynomial.C 5
  rw [show {x : AlgebraicClosure ℚ | O'.valuation (x ^ 2 - 1) ≤ O'.valuation (x - 5)} =
      {x : AlgebraicClosure ℚ | O'.valuation (f.eval x) ≤ O'.valuation (g.eval x)} by
    ext x
    simp only [f, g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C] ]
  exact acvf_atomic_div_isFiniteUnionOfSwissCheeses O' f g

end ACVF

end ModelTheory.MorleyKPTValued
