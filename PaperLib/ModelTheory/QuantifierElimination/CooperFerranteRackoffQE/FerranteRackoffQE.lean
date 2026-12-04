module

public import PaperLib.ModelTheory.LinearOrder.DenseOrder
public import PaperLib.ModelTheory.Saturation.TupleEquivalence

import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ferrante–Rackoff Midpoint Test-Set Quantifier Elimination over `ℚ`

This module formalizes the Ferrante–Rackoff midpoint test-set quantifier elimination procedure for
the ordered rational additive theory `Th(ℚ, 0, 1, +, <)` and arbitrary linearly ordered
`ℚ`-vector spaces with a positive unit `0 < e`, proved unconditionally under standard Lean axioms:

1. **Ordered Rational Additive Syntax and Affine Normal Form**:
   The first-order language `(0, 1, +, <)` (`orderedRationalAddLang`), its canonical structure on
   types with `0`, `1`, `+`, and `<` (`orderedRationalAddStructure`), the complete theory
   `Th(ℚ, 0, 1, +, <)` (`orderedRationalAddTheory`), rational affine linear forms (`RatAffExpr`),
   and quantifier-free affine formulas (`RatAffQF`) with denominator-cleared compilation back into
   quantifier-free first-order formulas (`RatAffQF.toSplitFormula`).
2. **Ferrante–Rackoff Midpoint Test-Set Theorem and Quadratic Bound**:
   In any linearly ordered `ℚ`-vector space `M` with positive unit `0 < e`,
   `RatAffQF.ferranteRackoff_midpoint_testSet` shows that single existential quantification over
   `M` is equivalent to disjunction over the explicit finite midpoint test set
   `RatAffQF.ferranteRackoffTestPoints`, whose length satisfies the exact identity
   `1 + 3 * k + k * k ≤ 1 + 3 * atomCount + atomCount * atomCount`
   (`RatAffQF.ferranteRackoffTestPoints_length`).
3. **Effective Quantifier Elimination, Completeness, `(ℚ, ℝ)` Equivalence, and `ℤ` Separation**:
   We construct a sound `EffectiveQE` procedure (`orderedRationalAddEffectiveQE`) and a computable
   Boolean sentence decider (`decideOrderedRatAdd`), deducing `HasQuantifierElimination`,
   completeness, elementary equivalence `ℚ ≅[orderedRationalAddLang] ℝ`, strict-order elementary
   embedding `ℚ ↪ₑ[Language.strictOrder] ℝ`, and a decidable separating sentence holding in `ℚ`
   but failing in `(ℤ, 0, 1, +, <)` (`ferranteRackoff_orderedRationalAdd_testPoints`).

## Main definitions

* `PaperLib.ModelTheory.QuantifierElimination.OrderedRatAddFunc`,
  `PaperLib.ModelTheory.QuantifierElimination.OrderedRatAddRel`,
  `PaperLib.ModelTheory.QuantifierElimination.orderedRationalAddLang`,
  `PaperLib.ModelTheory.QuantifierElimination.orderedRationalAddStructure`,
  `PaperLib.ModelTheory.QuantifierElimination.orderedRationalAddTheory`: the language
  `(0, 1, +, <)`, canonical structure, and complete theory `Th(ℚ, 0, 1, +, <)`.
* `PaperLib.ModelTheory.QuantifierElimination.RatAffExpr`,
  `PaperLib.ModelTheory.QuantifierElimination.RatAffQF`: rational affine linear forms and
  quantifier-free affine formulas with evaluation, substitution, and denominator-cleared formula
  compilation.
* `PaperLib.ModelTheory.QuantifierElimination.RatAffQF.ferranteRackoffBoundaryTerms`,
  `PaperLib.ModelTheory.QuantifierElimination.RatAffQF.ferranteRackoffTestPoints`,
  `PaperLib.ModelTheory.QuantifierElimination.RatAffQF.ferranteRackoffElimExQF`: boundary points,
  the midpoint test set `{0} ∪ T ∪ (T - 1) ∪ (T + 1) ∪ (T + T) / 2`, and quantifier-free
  existential elimination.
* `PaperLib.ModelTheory.QuantifierElimination.orderedRatAddToAff`,
  `PaperLib.ModelTheory.QuantifierElimination.ferranteRackoffElimEx`,
  `PaperLib.ModelTheory.QuantifierElimination.decideOrderedRatAdd`,
  `PaperLib.ModelTheory.QuantifierElimination.orderedRationalAddEffectiveQE`: recursive affine
  compilation, single-variable existential elimination, computable sentence decider, and effective
  quantifier elimination bundle.

## Main results

* `PaperLib.ModelTheory.QuantifierElimination.RatAffQF.ferranteRackoffTestPoints_length`: exact
  length formula `1 + 3 * k + k * k` and quadratic upper bound in `atomCount`.
* `PaperLib.ModelTheory.QuantifierElimination.RatAffQF.ferranteRackoff_midpoint_testSet`:
  Ferrante–Rackoff midpoint test-set equivalence in any linearly ordered `ℚ`-vector space with
  positive unit `0 < e`.
* `PaperLib.ModelTheory.QuantifierElimination.decideOrderedRatAdd_iff`: soundness and completeness
  of the computable Boolean sentence decider over `ℚ`.
* `PaperLib.ModelTheory.QuantifierElimination.isSound_orderedRationalAddEffectiveQE`: soundness of
  `orderedRationalAddEffectiveQE` on every model of `Th(ℚ, 0, 1, +, <)`.
* `PaperLib.ModelTheory.QuantifierElimination.ferranteRackoff_orderedRationalAdd_testPoints`:
  quantifier elimination, completeness, effective QE, quadratic test-set bound, elementary
  equivalence `(ℚ, 0, 1, +, <) ≡ (ℝ, 0, 1, +, <)`, and separation from `(ℤ, 0, 1, +, <)`.

## References

* J. Ferrante and C. Rackoff, *A Decision Procedure for the First Order Theory of Real Addition with
  Order* (1975), SIAM Journal on Computing 4(1), 69-76, Theorem 1 & Section 2, doi:10.1137/0204006.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 2 & Ch. 7,
  ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, Ch. 3 (Quantifier Elimination), doi:10.1017/cbo9781139015417.

## Tags

model theory, quantifier elimination, Ferrante–Rackoff, ordered divisible abelian group, linear
rational arithmetic
-/

public section

namespace PaperLib.ModelTheory.QuantifierElimination

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure BoundedFormula

private lemma append_snoc_eq {α : Type*} {k n : ℕ} (w : Fin k → α) (xs : Fin n → α) (z : α) :
    Fin.append w (Fin.snoc xs z) = Fin.snoc (Fin.append w xs) z := by
  ext i
  refine Fin.lastCases ?_ (Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)) i
  · change Fin.append w (Fin.snoc xs z) (Fin.natAdd k (Fin.last n)) = _
    rw [Fin.append_right, Fin.snoc_last, Fin.snoc_last]
  · change Fin.append w (Fin.snoc xs z) (Fin.castAdd (n + 1) a) = _
    rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
  · change Fin.append w (Fin.snoc xs z) (Fin.natAdd k b.castSucc) = _
    rw [Fin.snoc_castSucc, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma completeTheory_sentence_iff {L : Language.{0, 0}} (M₀ : Type) [L.Structure M₀]
    (M : (L.completeTheory M₀).ModelType.{0, 0, 0}) (σ : L.Sentence) : (M : Type) ⊨ σ ↔ M₀ ⊨ σ := by
  by_cases h : M₀ ⊨ σ
  · exact iff_of_true (Theory.realize_sentence_of_mem (L.completeTheory M₀) h) h
  · exact iff_of_false ((Sentence.realize_not (M : Type)).mp
      (Theory.realize_sentence_of_mem (L.completeTheory M₀) ((Sentence.realize_not M₀).mpr h))) h

private lemma realize_alls_relabel_inr {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    {k n : ℕ} (θ : L.BoundedFormula (Fin k) n) :
    M ⊨ (θ.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls ↔
      ∀ (w : Fin k → M) (xs : Fin n → M), θ.Realize w xs := by
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_relabel,
    Sum.elim_comp_inr]
  refine ⟨fun h w xs ↦ ?_, fun h tup ↦ h (tup ∘ Fin.castAdd n) (tup ∘ Fin.natAdd k)⟩
  have hwx := h (Fin.append w xs)
  rwa [show Fin.append w xs ∘ Fin.castAdd n = w from funext (Fin.append_left w xs),
    show Fin.append w xs ∘ Fin.natAdd k = xs from funext (Fin.append_right w xs)] at hwx

/-- Function symbols `(0, 1, +)` for ordered additive rational arithmetic. -/
inductive OrderedRatAddFunc : ℕ → Type
  | zero : OrderedRatAddFunc 0
  | one : OrderedRatAddFunc 0
  | add : OrderedRatAddFunc 2
  deriving DecidableEq

/-- Strict order relation symbol `<` for ordered additive rational arithmetic. -/
inductive OrderedRatAddRel : ℕ → Type
  | lt : OrderedRatAddRel 2
  deriving DecidableEq

/-- The ordered additive arithmetic language `(0, 1, +, <)`. -/
@[expose] def orderedRationalAddLang : Language.{0, 0} :=
  ⟨OrderedRatAddFunc, OrderedRatAddRel⟩

/-- Definitional unfolding of `orderedRationalAddLang`. -/
theorem orderedRationalAddLang_def :
    orderedRationalAddLang = ⟨OrderedRatAddFunc, OrderedRatAddRel⟩ := rfl

/-- Canonical `orderedRationalAddLang`-structure on `[Zero M] [One M] [Add M] [LT M]`. -/
@[instance_reducible, expose] def orderedRationalAddStructure (M : Type*) [Zero M] [One M]
    [Add M] [LT M] : orderedRationalAddLang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
  RelMap
    | .lt, x => x 0 < x 1

/-- Scoped `orderedRationalAddLang`-structure on types with `0`, `1`, `+`, and `<`. -/
scoped instance instOrderedRatAddStruct (M : Type*) [Zero M] [One M] [Add M] [LT M] :
    orderedRationalAddLang.Structure M := orderedRationalAddStructure M

/-- Complete theory `Th(ℚ, 0, 1, +, <)`. -/
def orderedRationalAddTheory : orderedRationalAddLang.Theory :=
  orderedRationalAddLang.completeTheory ℚ

/-- Definitional unfolding of `orderedRationalAddTheory`. -/
theorem orderedRationalAddTheory_def :
    orderedRationalAddTheory = orderedRationalAddLang.completeTheory ℚ := by
  unfold orderedRationalAddTheory; rfl

/-- Constant term `0` in `orderedRationalAddLang`. -/
@[expose] def oratZero {β : Type*} : orderedRationalAddLang.Term β :=
  Constants.term (OrderedRatAddFunc.zero : orderedRationalAddLang.Functions 0)

/-- Constant term `1` in `orderedRationalAddLang`. -/
@[expose] def oratOne {β : Type*} : orderedRationalAddLang.Term β :=
  Constants.term (OrderedRatAddFunc.one : orderedRationalAddLang.Functions 0)

/-- Addition term `s + t` in `orderedRationalAddLang`. -/
@[expose] def oratAdd {β : Type*} (s t : orderedRationalAddLang.Term β) :
    orderedRationalAddLang.Term β :=
  Functions.apply₂ (L := orderedRationalAddLang) OrderedRatAddFunc.add s t

/-- Strict inequality formula `s < t` in `orderedRationalAddLang`. -/
@[expose] def oratLt {α : Type*} {n : ℕ} (s t : orderedRationalAddLang.Term (α ⊕ Fin n)) :
    orderedRationalAddLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := orderedRationalAddLang) OrderedRatAddRel.lt s t

@[simp, grind =] theorem realize_oratZero {M β : Type*} [Zero M] [One M] [Add M] [LT M]
    (v : β → M) : (oratZero : orderedRationalAddLang.Term β).realize v = 0 := rfl

@[simp, grind =] theorem realize_oratOne {M β : Type*} [Zero M] [One M] [Add M] [LT M]
    (v : β → M) : (oratOne : orderedRationalAddLang.Term β).realize v = 1 := rfl

@[simp, grind =] theorem realize_oratAdd {M β : Type*} [Zero M] [One M] [Add M] [LT M]
    (s t : orderedRationalAddLang.Term β) (v : β → M) :
    (oratAdd s t).realize v = s.realize v + t.realize v := rfl

@[simp, grind =] theorem realize_oratLt {M α : Type*} {n : ℕ} [Zero M] [One M] [Add M] [LT M]
    (s t : orderedRationalAddLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (oratLt s t).Realize v xs ↔ s.realize (Sum.elim v xs) < t.realize (Sum.elim v xs) := Iff.rfl

private def oratNsmulTerm {β : Type*} :
    ℕ → orderedRationalAddLang.Term β → orderedRationalAddLang.Term β
  | 0, _ => oratZero
  | k + 1, t => oratAdd (oratNsmulTerm k t) t

private lemma realize_oratNsmulTerm {M β : Type*} [AddCommMonoid M] [One M] [LT M]
    (k : ℕ) (t : orderedRationalAddLang.Term β) (v : β → M) :
    (oratNsmulTerm k t).realize v = k • t.realize v := by
  induction k with
  | zero => simp [oratNsmulTerm]
  | succ _ ih => simp [oratNsmulTerm, ih, succ_nsmul]

/-- Rational affine linear form `const • e + ∑ i, coeff i • x_i`. -/
@[ext] structure RatAffExpr (n : ℕ) : Type where
  /-- Rational constant coefficient on the base unit `e`. -/
  const : ℚ
  /-- Rational coefficients on the `n` variables. -/
  coeff : Fin n → ℚ

namespace RatAffExpr
variable {n : ℕ}

/-- Evaluates a rational affine form at base unit `e` and variable tuple `xs`. -/
def eval {M : Type*} [AddCommMonoid M] [SMul ℚ M] (t : RatAffExpr n) (e : M)
    (xs : Fin n → M) : M :=
  t.const • e + ∑ i : Fin n, t.coeff i • xs i

/-- Computable evaluation of a rational affine form over `ℚ` at unit `1`. -/
def evalRat (t : RatAffExpr n) (xs : Fin n → ℚ) : ℚ :=
  t.const + ((List.finRange n).map fun i ↦ t.coeff i * xs i).sum

/-- Zero rational affine form. -/
def zero : RatAffExpr n := ⟨0, fun _ ↦ 0⟩

/-- Constant rational affine form `c • e`. -/
def constTerm (c : ℚ) : RatAffExpr n := ⟨c, fun _ ↦ 0⟩

/-- Coordinate variable `x_i`. -/
def var (i : Fin n) : RatAffExpr n := ⟨0, fun j ↦ if j = i then 1 else 0⟩

/-- Sum of two rational affine forms. -/
def add (s t : RatAffExpr n) : RatAffExpr n := ⟨s.const + t.const, fun i ↦ s.coeff i + t.coeff i⟩

/-- Negation of a rational affine form. -/
def neg (t : RatAffExpr n) : RatAffExpr n := ⟨-t.const, fun i ↦ -t.coeff i⟩

/-- Difference of two rational affine forms. -/
def sub (s t : RatAffExpr n) : RatAffExpr n := s.add t.neg

/-- Scalar multiple `k • t` of a rational affine form. -/
def smul (k : ℚ) (t : RatAffExpr n) : RatAffExpr n := ⟨k * t.const, fun i ↦ k * t.coeff i⟩

/-- Shifts the constant coefficient of `t` by `c`. -/
def addConst (c : ℚ) (t : RatAffExpr n) : RatAffExpr n := ⟨t.const + c, t.coeff⟩

/-- Midpoint `(1 / 2) • (s + t)` of two rational affine forms. -/
def halfAdd (s t : RatAffExpr n) : RatAffExpr n := (s.add t).smul (1 / 2 : ℚ)

/-- Coefficient of the innermost bound variable `x_n`. -/
def lastCoeff (t : RatAffExpr (n + 1)) : ℚ := t.coeff (Fin.last n)

/-- Restriction of an `(n + 1)`-ary rational affine form to the first `n` variables. -/
def init (t : RatAffExpr (n + 1)) : RatAffExpr n := ⟨t.const, fun i ↦ t.coeff i.castSucc⟩

/-- Substitutes `s` for the innermost variable `x_n`. -/
def substLast (t : RatAffExpr (n + 1)) (s : RatAffExpr n) : RatAffExpr n :=
  t.init.add (s.smul t.lastCoeff)

private lemma evalRat_eq_eval (t : RatAffExpr n) (xs : Fin n → ℚ) :
    t.evalRat xs = t.eval (1 : ℚ) xs := by
  simp [evalRat, eval, Fin.sum_univ_def]

section Eval
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

@[simp, grind =] theorem eval_zero (e : M) (xs : Fin n → M) :
    (zero : RatAffExpr n).eval e xs = 0 := by simp [eval, zero]

@[simp, grind =] theorem eval_constTerm (c : ℚ) (e : M) (xs : Fin n → M) :
    (constTerm c : RatAffExpr n).eval e xs = c • e := by simp [eval, constTerm]

@[simp, grind =] theorem eval_var (i : Fin n) (e : M) (xs : Fin n → M) :
    (var i : RatAffExpr n).eval e xs = xs i := by simp [eval, var]

@[simp, grind =] theorem eval_add (s t : RatAffExpr n) (e : M) (xs : Fin n → M) :
    (s.add t).eval e xs = s.eval e xs + t.eval e xs := by
  simp only [eval, add, add_smul, Finset.sum_add_distrib]; abel

@[simp, grind =] theorem eval_neg (t : RatAffExpr n) (e : M) (xs : Fin n → M) :
    t.neg.eval e xs = -t.eval e xs := by
  simp only [eval, neg, neg_smul, Finset.sum_neg_distrib]; abel

@[simp, grind =] theorem eval_sub (s t : RatAffExpr n) (e : M) (xs : Fin n → M) :
    (s.sub t).eval e xs = s.eval e xs - t.eval e xs := by simp [sub, sub_eq_add_neg]

@[simp, grind =] theorem eval_smul (k : ℚ) (t : RatAffExpr n) (e : M) (xs : Fin n → M) :
    (t.smul k).eval e xs = k • t.eval e xs := by
  simp only [eval, smul, mul_smul, smul_add]
  congr 1; exact (map_sum (DistribSMul.toAddMonoidHom M k) (fun i ↦ t.coeff i • xs i) _).symm

@[simp, grind =] theorem eval_addConst (c : ℚ) (t : RatAffExpr n) (e : M) (xs : Fin n → M) :
    (t.addConst c).eval e xs = t.eval e xs + c • e := by
  simp only [eval, addConst, add_smul]; abel

@[simp, grind =] theorem eval_halfAdd (s t : RatAffExpr n) (e : M) (xs : Fin n → M) :
    (s.halfAdd t).eval e xs = (1 / 2 : ℚ) • (s.eval e xs + t.eval e xs) := by simp [halfAdd]

@[simp, grind =] theorem eval_snoc (t : RatAffExpr (n + 1)) (e : M) (xs : Fin n → M) (z : M) :
    t.eval e (Fin.snoc xs z) = t.init.eval e xs + t.lastCoeff • z := by
  simp only [eval, init, lastCoeff, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; abel

@[simp, grind =] theorem eval_substLast (t : RatAffExpr (n + 1)) (s : RatAffExpr n) (e : M)
    (xs : Fin n → M) : (t.substLast s).eval e xs = t.eval e (Fin.snoc xs (s.eval e xs)) := by
  simp [substLast]

end Eval

private lemma list_foldr_lcm_pos : ∀ l : List ℕ, (∀ d ∈ l, 0 < d) → 0 < l.foldr Nat.lcm 1
  | [], _ => Nat.one_pos
  | d :: ds, hd =>
    Nat.lcm_pos (hd d List.mem_cons_self) (list_foldr_lcm_pos ds fun x hx ↦ hd x (.tail _ hx))

private lemma mem_dvd_foldr_lcm : ∀ (a : ℕ) (l : List ℕ), a ∈ l → a ∣ l.foldr Nat.lcm 1
  | _, [], h => by simp at h
  | a, b :: l, h => by
    rcases List.mem_cons.mp h with rfl | hl
    · exact Nat.dvd_lcm_left _ _
    · exact (mem_dvd_foldr_lcm a l hl).trans (Nat.dvd_lcm_right _ _)

private def commonDenom (t : RatAffExpr n) : ℕ :=
  (t.const.den :: (List.finRange n).map (fun i ↦ (t.coeff i).den)).foldr Nat.lcm 1

private lemma commonDenom_pos (t : RatAffExpr n) : 0 < t.commonDenom := by
  refine list_foldr_lcm_pos _ fun d hd ↦ ?_
  rcases List.mem_cons.mp hd with rfl | hd'
  · exact t.const.den_pos
  · rcases List.mem_map.mp hd' with ⟨i, _, rfl⟩; exact (t.coeff i).den_pos

private def signedTerm {k n : ℕ} (pos : Bool) (t : RatAffExpr (k + n)) :
    orderedRationalAddLang.Term (Fin k ⊕ Fin n) :=
  let D := t.commonDenom
  let c₀ : ℤ := t.const.num * (D / t.const.den : ℕ)
  let b' := if pos then (if 0 ≤ c₀ then oratNsmulTerm c₀.toNat oratOne else oratZero)
    else (if 0 ≤ c₀ then oratZero else oratNsmulTerm (-c₀).toNat oratOne)
  (List.finRange (k + n)).foldr (fun i acc ↦
    let ci : ℤ := (t.coeff i).num * (D / (t.coeff i).den : ℕ)
    if (pos && decide (0 ≤ ci)) || (!pos && decide (ci < 0)) then
      oratAdd (oratNsmulTerm ci.natAbs (Term.var (Fin.addCases Sum.inl Sum.inr i))) acc
    else acc) b'

private lemma realize_pos_sub_neg {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {k n : ℕ} (t : RatAffExpr (k + n)) (w : Fin k → F) (xs : Fin n → F) :
    let := orderedRationalAddStructure F
    (t.signedTerm true).realize (Sum.elim w xs) - (t.signedTerm false).realize (Sum.elim w xs) =
      (t.commonDenom : F) * t.eval (1 : F) (Fin.append w xs) := by
  let := orderedRationalAddStructure F
  let D := t.commonDenom
  have hq : ∀ (q : ℚ), q.den ∣ D → ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : F) = (D : F) * (q : F) :=
    fun q hqd ↦ by
      have hmulq : (q : F) * (q.den : F) = (q.num : F) := by exact_mod_cast Rat.mul_den_eq_num q
      calc ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : F)
          = (q.num : F) * ((D / q.den : ℕ) : F) := by rw [Int.cast_mul, Int.cast_natCast]
        _ = (q : F) * (q.den : F) * ((D / q.den : ℕ) : F) := by rw [← hmulq]
        _ = (q : F) * ((q.den * (D / q.den) : ℕ) : F) := by rw [mul_assoc, ← Nat.cast_mul]
        _ = (D : F) * (q : F) := by rw [Nat.mul_div_cancel' hqd, mul_comm]
  have hfold : ∀ l : List (Fin (k + n)), ∀ b₁ b₂ : orderedRationalAddLang.Term (Fin k ⊕ Fin n),
      (l.foldr (fun i acc ↦
        let ci : ℤ := (t.coeff i).num * (D / (t.coeff i).den : ℕ)
        if (true && decide (0 ≤ ci)) || (!true && decide (ci < 0)) then
          oratAdd (oratNsmulTerm ci.natAbs (Term.var (Fin.addCases Sum.inl Sum.inr i))) acc
        else acc) b₁).realize (Sum.elim w xs) -
      (l.foldr (fun i acc ↦
        let ci : ℤ := (t.coeff i).num * (D / (t.coeff i).den : ℕ)
        if (false && decide (0 ≤ ci)) || (!false && decide (ci < 0)) then
          oratAdd (oratNsmulTerm ci.natAbs (Term.var (Fin.addCases Sum.inl Sum.inr i))) acc
        else acc) b₂).realize (Sum.elim w xs) =
        (b₁.realize (Sum.elim w xs) - b₂.realize (Sum.elim w xs)) +
          (l.map fun i ↦ (D : F) * (t.coeff i : F) * Fin.append w xs i).sum := by
    intro l b₁ b₂; induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hvar : (Sum.elim w xs) (Fin.addCases Sum.inl Sum.inr i) = Fin.append w xs i :=
        Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
      set ci : ℤ := (t.coeff i).num * (D / (t.coeff i).den : ℕ)
      have hci : (ci : F) = (D : F) * (t.coeff i : F) := hq (t.coeff i)
        ((mem_dvd_foldr_lcm _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).trans
          (Nat.dvd_lcm_right _ _))
      by_cases hnon : 0 ≤ ci
      · have h1 : ((true && decide (0 ≤ ci)) || (!true && decide (ci < 0))) = true := by
          simp [hnon]
        have h2 : ¬ (((false && decide (0 ≤ ci)) || (!false && decide (ci < 0))) = true) := by
          simp [hnon]
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim,
          ite_eq_right_iff.mpr fun hp ↦ (h2 hp).elim]
        simp only [realize_oratAdd, realize_oratNsmulTerm, Term.realize_var, hvar, nsmul_eq_mul]
        have hcast : (ci.natAbs : F) = (ci : F) := by
          rw [← Int.cast_natCast ci.natAbs, Int.natAbs_of_nonneg hnon]
        rw [hcast, hci]; linarith [ih]
      · have h1 : ¬ (((true && decide (0 ≤ ci)) || (!true && decide (ci < 0))) = true) := by
          simp [hnon]
        have h2 : ((false && decide (0 ≤ ci)) || (!false && decide (ci < 0))) = true := by
          simp [not_le.mp hnon]
        rw [ite_eq_right_iff.mpr fun hp ↦ (h1 hp).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim]
        simp only [realize_oratAdd, realize_oratNsmulTerm, Term.realize_var, hvar, nsmul_eq_mul]
        have hcast : (ci.natAbs : F) = -(ci : F) := by
          rw [← Int.cast_natCast ci.natAbs,
            Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnon), Int.cast_neg]
        rw [hcast, hci]; linarith [ih]
  dsimp only [signedTerm]; rw [hfold]
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim,
    ite_eq_right_iff.mpr fun hp ↦ (Bool.false_ne_true hp).elim]
  set c₀ : ℤ := t.const.num * (D / t.const.den : ℕ)
  have hc₀ : (c₀ : F) = (D : F) * (t.const : F) := hq t.const (Nat.dvd_lcm_left _ _)
  have hbase :
      (if 0 ≤ c₀ then oratNsmulTerm c₀.toNat oratOne else oratZero).realize (Sum.elim w xs) -
      (if 0 ≤ c₀ then oratZero else oratNsmulTerm (-c₀).toNat oratOne).realize (Sum.elim w xs) =
      (D : F) * (t.const : F) := by
    by_cases h0 : 0 ≤ c₀ <;> simp only [h0, ↓reduceIte, realize_oratNsmulTerm, realize_oratOne,
      realize_oratZero, nsmul_eq_mul, mul_one, sub_zero, zero_sub] <;> rw [← hc₀]
    · exact_mod_cast Int.toNat_of_nonneg h0
    · rw [show (((-c₀).toNat : ℕ) : F) = -(c₀ : F) by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -c₀ by omega), neg_neg]
  rw [hbase]
  simp only [eval, Rat.smul_def, mul_one, Fin.sum_univ_def, mul_add]
  congr 1; rw [← List.sum_map_mul_left]; congr 1; ext i; dsimp only [D]; ring

/-- Parses an `orderedRationalAddLang.Term (Fin k ⊕ Fin n)` into a `RatAffExpr (k + n)`. -/
def ofSplitTerm (k n : ℕ) : orderedRationalAddLang.Term (Fin k ⊕ Fin n) → RatAffExpr (k + n)
  | .var (.inl i) => var (Fin.castAdd n i)
  | .var (.inr j) => var (Fin.natAdd k j)
  | .func .zero _ => zero
  | .func .one _ => constTerm 1
  | .func .add ts => (ofSplitTerm k n (ts 0)).add (ofSplitTerm k n (ts 1))

@[simp] theorem eval_ofSplitTerm {M : Type*} [AddCommGroup M] [One M] [LT M] [Module ℚ M]
    {k n : ℕ} (t : orderedRationalAddLang.Term (Fin k ⊕ Fin n)) (w : Fin k → M) (xs : Fin n → M) :
    let := orderedRationalAddStructure M
    t.realize (Sum.elim w xs) = (ofSplitTerm k n t).eval (1 : M) (Fin.append w xs) := by
  let := orderedRationalAddStructure M
  induction t with
  | var x => cases x <;> simp [ofSplitTerm]
  | func fn _ ih =>
    cases fn with
    | zero => exact (eval_zero _ _).symm
    | one => rw [ofSplitTerm, eval_constTerm, one_smul]; rfl
    | add => rw [ofSplitTerm, eval_add, ← ih 0, ← ih 1]; rfl

end RatAffExpr

/-- Quantifier-free rational affine formula over an ordered `ℚ`-vector space. -/
inductive RatAffQF (n : ℕ) : Type
  | tt | ff | lt (t : RatAffExpr n) | eq (t : RatAffExpr n)
  | and (φ ψ : RatAffQF n) | or (φ ψ : RatAffQF n) | not (φ : RatAffQF n)

namespace RatAffQF
variable {n : ℕ}

/-- Satisfaction of a `RatAffQF n` formula in a `ℚ`-module at base unit `e` and tuple `xs`. -/
def eval {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] : RatAffQF n → M → (Fin n → M) → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .lt t, e, xs => t.eval e xs < 0
  | .eq t, e, xs => t.eval e xs = 0
  | .and φ ψ, e, xs => φ.eval e xs ∧ ψ.eval e xs
  | .or φ ψ, e, xs => φ.eval e xs ∨ ψ.eval e xs
  | .not φ, e, xs => ¬ φ.eval e xs

/-- Computable rational satisfaction of a `RatAffQF n` formula over `ℚ` at unit `1`. -/
def evalRat : RatAffQF n → (Fin n → ℚ) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .lt t, xs => t.evalRat xs < 0
  | .eq t, xs => t.evalRat xs = 0
  | .and φ ψ, xs => φ.evalRat xs ∧ ψ.evalRat xs
  | .or φ ψ, xs => φ.evalRat xs ∨ ψ.evalRat xs
  | .not φ, xs => ¬ φ.evalRat xs

private lemma evalRat_eq_eval (φ : RatAffQF n) (xs : Fin n → ℚ) :
    φ.evalRat xs ↔ φ.eval (1 : ℚ) xs := by
  induction φ with
  | tt | ff => rfl
  | lt _ | eq _ => simp [evalRat, eval, RatAffExpr.evalRat_eq_eval]
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | not _ ih => exact not_congr ih

@[simp] theorem eval_tt {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (e : M) (xs : Fin n → M) :
    (tt : RatAffQF n).eval e xs ↔ True := Iff.rfl

@[simp] theorem eval_ff {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (e : M) (xs : Fin n → M) :
    (ff : RatAffQF n).eval e xs ↔ False := Iff.rfl

@[simp] theorem eval_lt {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (t : RatAffExpr n)
    (e : M) (xs : Fin n → M) : (lt t).eval e xs ↔ t.eval e xs < 0 := Iff.rfl

@[simp] theorem eval_eq {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (t : RatAffExpr n)
    (e : M) (xs : Fin n → M) : (eq t).eval e xs ↔ t.eval e xs = 0 := Iff.rfl

@[simp] theorem eval_and {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (φ ψ : RatAffQF n)
    (e : M) (xs : Fin n → M) : (and φ ψ).eval e xs ↔ φ.eval e xs ∧ ψ.eval e xs := Iff.rfl

@[simp] theorem eval_or {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (φ ψ : RatAffQF n)
    (e : M) (xs : Fin n → M) : (or φ ψ).eval e xs ↔ φ.eval e xs ∨ ψ.eval e xs := Iff.rfl

@[simp] theorem eval_not {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (φ : RatAffQF n)
    (e : M) (xs : Fin n → M) : (not φ).eval e xs ↔ ¬ φ.eval e xs := Iff.rfl

/-- Finite disjunction of a list of `RatAffQF n` formulas. -/
def disjList (ls : List (RatAffQF n)) : RatAffQF n := ls.foldr or ff

@[simp] theorem eval_disjList {M : Type*} [AddCommMonoid M] [LT M] [SMul ℚ M] (e : M)
    (xs : Fin n → M) : ∀ ls : List (RatAffQF n),
      (disjList ls).eval e xs ↔ ∃ φ ∈ ls, φ.eval e xs
  | [] => by simp [disjList]
  | φ :: ls => by
    simp only [disjList, List.foldr_cons, eval_or, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right (eval_disjList e xs ls)

/-- Computable Boolean evaluator for closed `RatAffQF 0` formulas. -/
def evalClosed : RatAffQF 0 → Bool
  | .tt => true
  | .ff => false
  | .lt t => decide (t.const < 0)
  | .eq t => decide (t.const = 0)
  | .and φ ψ => φ.evalClosed && ψ.evalClosed
  | .or φ ψ => φ.evalClosed || ψ.evalClosed
  | .not φ => !φ.evalClosed

@[simp] theorem evalClosed_eq_true_iff : ∀ φ : RatAffQF 0,
    φ.evalClosed = true ↔ φ.evalRat Fin.elim0
  | .tt | .ff => by simp [evalClosed, evalRat]
  | .lt _ | .eq _ => by simp [evalClosed, evalRat, RatAffExpr.evalRat]
  | .and φ ψ => by simp [evalClosed, evalRat, evalClosed_eq_true_iff φ, evalClosed_eq_true_iff ψ]
  | .or φ ψ => by simp [evalClosed, evalRat, evalClosed_eq_true_iff φ, evalClosed_eq_true_iff ψ]
  | .not φ => by simp [evalClosed, evalRat, Bool.eq_false_iff, evalClosed_eq_true_iff φ]

/-- Substitutes `s` for the innermost bound variable `x_n` in a `RatAffQF (n + 1)` formula. -/
def substLast (s : RatAffExpr n) : RatAffQF (n + 1) → RatAffQF n
  | .tt => .tt
  | .ff => .ff
  | .lt t => .lt (t.substLast s)
  | .eq t => .eq (t.substLast s)
  | .and φ ψ => .and (substLast s φ) (substLast s ψ)
  | .or φ ψ => .or (substLast s φ) (substLast s ψ)
  | .not φ => .not (substLast s φ)

@[simp] theorem eval_substLast {M : Type*} [AddCommGroup M] [LT M] [Module ℚ M]
    (s : RatAffExpr n) (φ : RatAffQF (n + 1)) (e : M) (xs : Fin n → M) :
    (φ.substLast s).eval e xs ↔ φ.eval e (Fin.snoc xs (s.eval e xs)) := by
  induction φ with
  | tt | ff => rfl
  | lt _ | eq _ => simp [substLast]
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | not _ ih => exact not_congr ih

/-- Denominator-cleared translation from `RatAffQF (k + n)` to quantifier-free
`orderedRationalAddLang` formulas. -/
def toSplitFormula (k n : ℕ) : RatAffQF (k + n) → orderedRationalAddLang.BoundedFormula (Fin k) n
  | .tt => ⊤
  | .ff => ⊥
  | .lt t => oratLt (t.signedTerm true) (t.signedTerm false)
  | .eq t => (t.signedTerm true).bdEqual (t.signedTerm false)
  | .and φ ψ => φ.toSplitFormula k n ⊓ ψ.toSplitFormula k n
  | .or φ ψ => φ.toSplitFormula k n ⊔ ψ.toSplitFormula k n
  | .not φ => ∼(φ.toSplitFormula k n)

/-- Quantifier-freeness of the denominator-cleared translation `toSplitFormula`. -/
theorem isQF_toSplitFormula (k n : ℕ) (φ : RatAffQF (k + n)) : (φ.toSplitFormula k n).IsQF := by
  induction φ with
  | tt => exact IsQF.top
  | ff => exact isQF_bot
  | lt _ => simp only [toSplitFormula, oratLt]; exact (IsAtomic.rel _ _).isQF
  | eq _ => exact (IsAtomic.equal _ _).isQF
  | and _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | not _ ih => exact ih.not

private lemma realize_toSplitFormula_field {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (k n : ℕ) (φ : RatAffQF (k + n)) (w : Fin k → F) (xs : Fin n → F) :
    let := orderedRationalAddStructure F
    (φ.toSplitFormula k n).Realize w xs ↔ φ.eval (1 : F) (Fin.append w xs) := by
  let := orderedRationalAddStructure F
  induction φ with
  | tt | ff => simp [toSplitFormula]
  | lt t =>
    have hD : (0 : F) < t.commonDenom := Nat.cast_pos.mpr t.commonDenom_pos
    have hd := RatAffExpr.realize_pos_sub_neg t w xs
    simp only [toSplitFormula, realize_oratLt, eval_lt]
    rw [← sub_lt_zero, hd]; exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hD h⟩
  | eq t =>
    have hD : (t.commonDenom : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.commonDenom_pos)
    have hd := RatAffExpr.realize_pos_sub_neg t w xs
    simp only [toSplitFormula, BoundedFormula.realize_bdEqual, eval_eq]
    rw [← sub_eq_zero, hd, mul_eq_zero]; simp [hD]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [toSplitFormula, ih₁, ih₂]
  | not _ ih => simp [toSplitFormula, ih]

/-- Realization of `toSplitFormula` in `ℚ` coincides with `RatAffQF.evalRat`. -/
@[simp, grind =] theorem realize_toSplitFormula (k n : ℕ) (φ : RatAffQF (k + n))
    (w : Fin k → ℚ) (xs : Fin n → ℚ) :
    (φ.toSplitFormula k n).Realize w xs ↔ φ.evalRat (Fin.append w xs) :=
  (realize_toSplitFormula_field k n φ w xs).trans (evalRat_eq_eval _ _).symm

/-- Number of atomic inequalities and equalities in a `RatAffQF n` formula. -/
def atomCount : RatAffQF n → ℕ
  | .tt | .ff => 0
  | .lt _ | .eq _ => 1
  | .and φ ψ | .or φ ψ => φ.atomCount + ψ.atomCount
  | .not φ => φ.atomCount

/-- List of solved boundary terms `-t.lastCoeff⁻¹ • t.init` for atoms with `t.lastCoeff ≠ 0`. -/
def ferranteRackoffBoundaryTerms : RatAffQF (n + 1) → List (RatAffExpr n)
  | .lt t | .eq t => if t.lastCoeff = 0 then [] else [t.init.smul (-(t.lastCoeff)⁻¹)]
  | .and φ ψ | .or φ ψ => ferranteRackoffBoundaryTerms φ ++ ferranteRackoffBoundaryTerms ψ
  | .not φ => ferranteRackoffBoundaryTerms φ
  | _ => []

/-- The boundary term list has length at most `ψ.atomCount`. -/
theorem ferranteRackoffBoundaryTerms_length_le (ψ : RatAffQF (n + 1)) :
    (ferranteRackoffBoundaryTerms ψ).length ≤ ψ.atomCount := by
  induction ψ with
  | tt | ff => simp [ferranteRackoffBoundaryTerms, atomCount]
  | lt t | eq t => by_cases h : t.lastCoeff =
    0 <;> simp [ferranteRackoffBoundaryTerms, atomCount, h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ferranteRackoffBoundaryTerms, atomCount]; omega
  | not _ ih => exact ih

/-- Ferrante–Rackoff midpoint test set `{0} ∪ T ∪ (T - 1) ∪ (T + 1) ∪ (T + T)/2`. -/
def ferranteRackoffTestPoints (ψ : RatAffQF (n + 1)) : List (RatAffExpr n) :=
  let T := ferranteRackoffBoundaryTerms ψ
  [RatAffExpr.zero] ++ T ++ T.map (RatAffExpr.addConst (-1)) ++ T.map (RatAffExpr.addConst 1) ++
    T.flatMap fun t₁ ↦ T.map fun t₂ ↦ RatAffExpr.halfAdd t₁ t₂

/-- Exact quadratic length formula and `atomCount` upper bound for `ferranteRackoffTestPoints`. -/
theorem ferranteRackoffTestPoints_length (ψ : RatAffQF (n + 1)) :
    let k := (ferranteRackoffBoundaryTerms ψ).length
    (ferranteRackoffTestPoints ψ).length = 1 + 3 * k + k * k ∧
      (ferranteRackoffTestPoints ψ).length ≤ 1 + 3 * ψ.atomCount + ψ.atomCount * ψ.atomCount := by
  dsimp only [ferranteRackoffTestPoints]; set T := ferranteRackoffBoundaryTerms ψ
  have hflat : ∀ l : List (RatAffExpr n),
      (l.flatMap fun t₁ ↦ T.map fun t₂ ↦ RatAffExpr.halfAdd t₁ t₂).length =
        l.length * T.length := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul]; ring
  have hlen : ([RatAffExpr.zero] ++ T ++ T.map (RatAffExpr.addConst (-1)) ++
      T.map (RatAffExpr.addConst 1) ++
      T.flatMap fun t₁ ↦ T.map fun t₂ ↦ RatAffExpr.halfAdd t₁ t₂).length =
      1 + 3 * T.length + T.length * T.length := by
    simp only [List.length_append, List.length_singleton, List.length_map, hflat]; ring
  exact ⟨hlen, hlen ▸ by have := ψ.ferranteRackoffBoundaryTerms_length_le; nlinarith⟩

/-- Disjunction over `ferranteRackoffTestPoints ψ` eliminating `x_n` from `ψ`. -/
def ferranteRackoffElimExQF (ψ : RatAffQF (n + 1)) : RatAffQF n :=
  disjList ((ferranteRackoffTestPoints ψ).map fun s ↦ ψ.substLast s)

private lemma pos_smul_pos_iff {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] [Module ℚ M]
    (hpos : ∀ a : ℚ, ∀ x : M, 0 < a → 0 < x → 0 < a • x) {a : ℚ} (ha : 0 < a) (x : M) :
    (0 < a • x ↔ 0 < x) ∧ (a • x < 0 ↔ x < 0) ∧ (a • x = 0 ↔ x = 0) := by
  have hgt : 0 < a • x ↔ 0 < x := by
    refine ⟨fun hax ↦ ?_, hpos a x ha⟩
    by_contra hnx; rcases lt_or_eq_of_le (not_lt.mp hnx) with hx | rfl
    · have h1 := hpos a (-x) ha (neg_pos.mpr hx)
      rw [smul_neg, neg_pos] at h1; exact (lt_asymm hax h1).elim
    · rw [smul_zero] at hax; exact lt_irrefl 0 hax
  have hlt : a • x < 0 ↔ x < 0 := by
    have := hpos a (-x) ha
    refine ⟨fun hax ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hnx; rcases lt_or_eq_of_le (not_lt.mp hnx) with hx | rfl
      · exact (lt_asymm hax (hpos a x ha hx)).elim
      · rw [smul_zero] at hax; exact lt_irrefl 0 hax
    · simpa [smul_neg] using neg_lt_zero.mpr (this (neg_pos.mpr hx))
  refine ⟨hgt, hlt, ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact ((hlt.mpr hx).ne h).elim
  · rfl
  · exact (ne_of_gt (hgt.mpr hx) h).elim

private lemma smul_half_between {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
    [Module ℚ M] (hpos : ∀ a : ℚ, ∀ x : M, 0 < a → 0 < x → 0 < a • x)
    {x y : M} (hxy : x < y) : x < (1 / 2 : ℚ) • (x + y) ∧ (1 / 2 : ℚ) • (x + y) < y := by
  have h2 : ∀ u : M, (1 / 2 : ℚ) • u + (1 / 2 : ℚ) • u = u := fun u ↦ by
    rw [← add_smul, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, one_smul]
  have heq1 : (1 / 2 : ℚ) • (x + y) - x = (1 / 2 : ℚ) • (y - x) := by
    rw [smul_add, smul_sub]; nth_rw 2 [← h2 x]; abel
  have heq2 : y - (1 / 2 : ℚ) • (x + y) = (1 / 2 : ℚ) • (y - x) := by
    rw [smul_add, smul_sub]; nth_rw 1 [← h2 y]; abel
  have hp : 0 < (1 / 2 : ℚ) • (y - x) := hpos _ _ (by norm_num) (sub_pos.mpr hxy)
  exact ⟨sub_pos.mp (heq1 ▸ hp), sub_pos.mp (heq2 ▸ hp)⟩

private lemma aff_rep {M : Type*} [AddCommGroup M] [Module ℚ M] (e : M)
    (xs : Fin n → M) (t : RatAffExpr (n + 1)) (ha : t.lastCoeff ≠ 0) (y : M) :
    t.eval e (Fin.snoc xs y) = t.lastCoeff • (y - (t.init.smul (-(t.lastCoeff)⁻¹)).eval e xs) := by
  rw [RatAffExpr.eval_snoc, smul_sub, RatAffExpr.eval_smul, ← mul_smul,
    mul_neg, mul_inv_cancel₀ ha, neg_smul, one_smul]; abel

private lemma eval_eq_of_same_boundary_order {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] [Module ℚ M]
    (hpos : ∀ a : ℚ, ∀ x : M, 0 < a → 0 < x → 0 < a • x) (e : M) (xs : Fin n → M) (z z' : M) :
    ∀ ψ : RatAffQF (n + 1),
      (∀ t ∈ ferranteRackoffBoundaryTerms ψ,
        (z < t.eval e xs ↔ z' < t.eval e xs) ∧ (z = t.eval e xs ↔ z' = t.eval e xs)) →
      (ψ.eval e (Fin.snoc xs z) ↔ ψ.eval e (Fin.snoc xs z'))
  | .tt, _ | .ff, _ => Iff.rfl
  | .lt t, h => by
    by_cases ha : t.lastCoeff = 0
    · simp [eval_lt, ha]
    · set b := t.init.smul (-(t.lastCoeff)⁻¹)
      have hord := h b (by simp [ferranteRackoffBoundaryTerms, ha, b])
      simp only [eval_lt, aff_rep e xs t ha]
      rcases lt_or_gt_of_ne ha with haneg | hapos
      · have hneg : ∀ y : M, t.lastCoeff • (y - b.eval e xs) < 0 ↔ b.eval e xs < y := fun y ↦ by
          rw [show t.lastCoeff = -(-t.lastCoeff) from (neg_neg _).symm, neg_smul, neg_lt_zero,
            (pos_smul_pos_iff hpos (neg_pos.mpr haneg) _).1, sub_pos]
        rw [hneg z, hneg z']; constructor
        · intro hbz
          rcases lt_trichotomy z' (b.eval e xs) with h1 | h1 | h1
          · exact (lt_asymm hbz (hord.1.mpr h1)).elim
          · exact (hbz.ne' (hord.2.mpr h1)).elim
          · exact h1
        · intro hbz'
          rcases lt_trichotomy z (b.eval e xs) with h1 | h1 | h1
          · exact (lt_asymm hbz' (hord.1.mp h1)).elim
          · exact (hbz'.ne' (hord.2.mp h1)).elim
          · exact h1
      · simp only [(pos_smul_pos_iff hpos hapos _).2.1, sub_lt_zero]; exact hord.1
  | .eq t, h => by
    by_cases ha : t.lastCoeff = 0
    · simp [eval_eq, ha]
    · set b := t.init.smul (-(t.lastCoeff)⁻¹)
      have hord := h b (by simp [ferranteRackoffBoundaryTerms, ha, b])
      simp only [eval_eq, aff_rep e xs t ha]
      rcases lt_or_gt_of_ne ha with haneg | hapos
      · have hzero : ∀ y : M, t.lastCoeff • (y - b.eval e xs) = 0 ↔ y = b.eval e xs := fun y ↦ by
          rw [show t.lastCoeff = -(-t.lastCoeff) from (neg_neg _).symm, neg_smul, neg_eq_zero,
            (pos_smul_pos_iff hpos (neg_pos.mpr haneg) _).2.2, sub_eq_zero]
        rw [hzero z, hzero z']; exact hord.2
      · simp only [(pos_smul_pos_iff hpos hapos _).2.2, sub_eq_zero]; exact hord.2
  | .and φ ψ, h => and_congr
    (eval_eq_of_same_boundary_order hpos e xs z z' φ fun t ht ↦
      h t (by simp [ferranteRackoffBoundaryTerms, ht]))
    (eval_eq_of_same_boundary_order hpos e xs z z' ψ fun t ht ↦
      h t (by simp [ferranteRackoffBoundaryTerms, ht]))
  | .or φ ψ, h => or_congr
    (eval_eq_of_same_boundary_order hpos e xs z z' φ fun t ht ↦
      h t (by simp [ferranteRackoffBoundaryTerms, ht]))
    (eval_eq_of_same_boundary_order hpos e xs z z' ψ fun t ht ↦
      h t (by simp [ferranteRackoffBoundaryTerms, ht]))
  | .not φ, h => not_congr (eval_eq_of_same_boundary_order hpos e xs z z' φ fun t ht ↦
      h t (by simp [ferranteRackoffBoundaryTerms, ht]))

private lemma exists_opt_eval {M : Type*} [AddCommGroup M] [LinearOrder M] [SMul ℚ M]
    (isMax : Bool) (e : M) (xs : Fin n → M) : ∀ l : List (RatAffExpr n), l ≠ [] →
      ∃ t ∈ l, ∀ t' ∈ l, if isMax then t'.eval e xs ≤ t.eval e xs else t.eval e xs ≤ t'.eval e xs
  | [], h => (h rfl).elim
  | [t], _ => ⟨t, by simp, by cases isMax <;> simp⟩
  | t :: u :: ts, _ => by
    obtain ⟨m, hm, hmOpt⟩ := exists_opt_eval isMax e xs (u :: ts) (List.cons_ne_nil _ _)
    cases isMax
    · rcases le_total (m.eval e xs) (t.eval e xs) with hmt | htm
      · refine ⟨m, .tail _ hm, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmt
        · exact hmOpt x hx'
      · refine ⟨t, List.mem_cons_self, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact htm.trans (hmOpt x hx')
    · rcases le_total (t.eval e xs) (m.eval e xs) with htm | hmt
      · refine ⟨m, .tail _ hm, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact htm
        · exact hmOpt x hx'
      · refine ⟨t, List.mem_cons_self, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact (hmOpt x hx').trans hmt

/-- **Ferrante–Rackoff Midpoint Test-Set Theorem** in ordered `ℚ`-vector spaces (`0 < e`). -/
theorem ferranteRackoff_midpoint_testSet {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] [Module ℚ M]
    (hpos : ∀ a : ℚ, ∀ x : M, 0 < a → 0 < x → 0 < a • x) (e : M) (he : 0 < e)
    (ψ : RatAffQF (n + 1)) (xs : Fin n → M) :
    (ferranteRackoffElimExQF ψ).eval e xs ↔ ∃ z : M, ψ.eval e (Fin.snoc xs z) := by
  classical
  simp only [ferranteRackoffElimExQF, eval_disjList, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, _, rfl⟩, hs⟩
    exact ⟨s.eval e xs, (eval_substLast s ψ e xs).mp hs⟩
  · rintro ⟨z, hz⟩
    set T := ferranteRackoffBoundaryTerms ψ
    -- Step 1: If `z` hits a boundary value `t ∈ T`, substitute `t` directly.
    by_cases hhit : ∃ t ∈ T, z = t.eval e xs
    · obtain ⟨t, ht, rfl⟩ := hhit
      exact ⟨_, ⟨t, by simp [ferranteRackoffTestPoints, T, ht], rfl⟩,
        (eval_substLast t ψ e xs).mpr hz⟩
    · -- Step 2: Partition boundary terms strictly below (`L`) and strictly above (`U`) `z`.
      push Not at hhit
      let L := T.filter (fun t ↦ decide (t.eval e xs < z))
      let U := T.filter (fun t ↦ decide (z < t.eval e xs))
      have hpart : ∀ t ∈ T, t ∈ L ∨ t ∈ U := fun t ht ↦ by
        rcases lt_trichotomy (t.eval e xs) z with hlt | heq | hgt
        · exact Or.inl (List.mem_filter.mpr ⟨ht, decide_eq_true hlt⟩)
        · exact (hhit t ht heq.symm).elim
        · exact Or.inr (List.mem_filter.mpr ⟨ht, decide_eq_true hgt⟩)
      by_cases hL : L = []
      · by_cases hU : U = []
        · -- Step 3a: No boundary terms (`L = U = []`); `0` has the same boundary order.
          refine ⟨_, ⟨RatAffExpr.zero, by simp [ferranteRackoffTestPoints], rfl⟩,
            (eval_substLast _ ψ e xs).mpr ((eval_eq_of_same_boundary_order hpos e xs z
              (RatAffExpr.zero.eval e xs) ψ fun t ht ↦ ?_).mp hz)⟩
          rcases hpart t ht with hl | hu <;> [rw [hL] at hl; rw [hU] at hu] <;> simp at *
        · -- Step 3b: `z` lies below all boundaries (`L = []`, `U ≠ []`); take `min U - 1`.
          obtain ⟨t₂, ht₂, hmin⟩ := exists_opt_eval false e xs U hU
          let s := t₂.addConst (-1)
          have hsmem : s ∈ ferranteRackoffTestPoints ψ := by
            simp only [ferranteRackoffTestPoints, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl (Or.inr ⟨t₂, (List.mem_filter.mp ht₂).1, rfl⟩))
          refine ⟨_, ⟨s, hsmem, rfl⟩, (eval_substLast s ψ e xs).mpr
            ((eval_eq_of_same_boundary_order hpos e xs z (s.eval e xs) ψ fun t ht ↦ ?_).mp hz)⟩
          have htU := (hpart t ht).resolve_left (fun hl ↦ by rw [hL] at hl; simp at hl)
          have hzt : z < t.eval e xs := of_decide_eq_true (List.mem_filter.mp htU).2
          have hs_lt : s.eval e xs < t.eval e xs := by
            rw [RatAffExpr.eval_addConst, neg_smul, one_smul, ← sub_eq_add_neg]
            exact lt_of_lt_of_le (sub_lt_self _ he) (hmin t htU)
          exact ⟨iff_of_true hzt hs_lt, iff_of_false hzt.ne hs_lt.ne⟩
      · obtain ⟨t₁, ht₁, hmax⟩ := exists_opt_eval true e xs L hL
        have ht₁z : t₁.eval e xs < z := of_decide_eq_true (List.mem_filter.mp ht₁).2
        by_cases hU : U = []
        · -- Step 3c: `z` lies above all boundaries (`L ≠ []`, `U = []`); take `max L + 1`.
          let s := t₁.addConst 1
          have hsmem : s ∈ ferranteRackoffTestPoints ψ := by
            simp only [ferranteRackoffTestPoints, List.mem_append, List.mem_map]
            exact Or.inl (Or.inr ⟨t₁, (List.mem_filter.mp ht₁).1, rfl⟩)
          refine ⟨_, ⟨s, hsmem, rfl⟩, (eval_substLast s ψ e xs).mpr
            ((eval_eq_of_same_boundary_order hpos e xs z (s.eval e xs) ψ fun t ht ↦ ?_).mp hz)⟩
          have htL := (hpart t ht).resolve_right (fun hu ↦ by rw [hU] at hu; simp at hu)
          have htz : t.eval e xs < z := of_decide_eq_true (List.mem_filter.mp htL).2
          have hts : t.eval e xs < s.eval e xs := by
            rw [RatAffExpr.eval_addConst, one_smul]
            exact lt_of_le_of_lt (hmax t htL) (lt_add_of_pos_right _ he)
          exact ⟨iff_of_false (not_lt.mpr htz.le) (not_lt.mpr hts.le),
            iff_of_false htz.ne' hts.ne'⟩
        · -- Step 3d: `z` lies strictly between `max L` and `min U`; take midpoint `(t₁ + t₂) / 2`.
          obtain ⟨t₂, ht₂, hmin⟩ := exists_opt_eval false e xs U hU
          have hzt₂ : z < t₂.eval e xs := of_decide_eq_true (List.mem_filter.mp ht₂).2
          let s := t₁.halfAdd t₂
          have hsmem : s ∈ ferranteRackoffTestPoints ψ := by
            simp only [ferranteRackoffTestPoints, List.mem_append, List.mem_flatMap, List.mem_map]
            exact Or.inr ⟨t₁, (List.mem_filter.mp ht₁).1, t₂, (List.mem_filter.mp ht₂).1, rfl⟩
          refine ⟨_, ⟨s, hsmem, rfl⟩, (eval_substLast s ψ e xs).mpr
            ((eval_eq_of_same_boundary_order hpos e xs z (s.eval e xs) ψ fun t ht ↦ ?_).mp hz)⟩
          obtain ⟨h1, h2⟩ := smul_half_between hpos (ht₁z.trans hzt₂)
          rw [← RatAffExpr.eval_halfAdd] at h1 h2
          rcases hpart t ht with htL | htU
          · have htz : t.eval e xs < z := of_decide_eq_true (List.mem_filter.mp htL).2
            have hts : t.eval e xs < s.eval e xs := lt_of_le_of_lt (hmax t htL) h1
            exact ⟨iff_of_false (not_lt.mpr htz.le) (not_lt.mpr hts.le),
              iff_of_false htz.ne' hts.ne'⟩
          · have hzt : z < t.eval e xs := of_decide_eq_true (List.mem_filter.mp htU).2
            have hst : s.eval e xs < t.eval e xs := lt_of_lt_of_le h2 (hmin t htU)
            exact ⟨iff_of_true hzt hst, iff_of_false hzt.ne hst.ne⟩

end RatAffQF

/-- Compiles an `orderedRationalAddLang` formula into a `RatAffQF` using midpoint QE. -/
def orderedRatAddToAff (k : ℕ) :
    ∀ {n : ℕ}, orderedRationalAddLang.BoundedFormula (Fin k) n → RatAffQF (k + n)
  | _, .falsum => .ff
  | _, .equal t₁ t₂ =>
    .eq ((RatAffExpr.ofSplitTerm k _ t₁).sub (RatAffExpr.ofSplitTerm k _ t₂))
  | _, @BoundedFormula.rel _ _ _ l R ts => match l, R with
    | 2, .lt =>
      .lt ((RatAffExpr.ofSplitTerm k _ (ts 0)).sub (RatAffExpr.ofSplitTerm k _ (ts 1)))
  | _, .imp φ₁ φ₂ => .or (.not (orderedRatAddToAff k φ₁)) (orderedRatAddToAff k φ₂)
  | _, .all φ => .not (RatAffQF.ferranteRackoffElimExQF (.not (orderedRatAddToAff k φ)))

private lemma eval_orderedRatAddToAff_field {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (k : ℕ) :
    ∀ {n : ℕ} (φ : orderedRationalAddLang.BoundedFormula (Fin k) n)
      (w : Fin k → F) (xs : Fin n → F),
      let := orderedRationalAddStructure F
      (orderedRatAddToAff k φ).eval (1 : F) (Fin.append w xs) ↔ φ.Realize w xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, w, xs => by
    simp only [orderedRatAddToAff, RatAffQF.eval_eq, RatAffExpr.eval_sub,
      RatAffExpr.eval_ofSplitTerm, BoundedFormula.Realize]
    exact sub_eq_zero
  | _, @BoundedFormula.rel _ _ _ l R ts, w, xs => by
    match l, R with
    | 2, .lt =>
      simp only [orderedRatAddToAff, RatAffQF.eval_lt, RatAffExpr.eval_sub,
        RatAffExpr.eval_ofSplitTerm, BoundedFormula.Realize]
      exact sub_lt_zero
  | _, .imp φ₁ φ₂, w, xs => by
    simp only [orderedRatAddToAff, RatAffQF.eval_or, RatAffQF.eval_not,
      eval_orderedRatAddToAff_field k φ₁, eval_orderedRatAddToAff_field k φ₂,
      BoundedFormula.realize_imp, imp_iff_not_or]
  | _, .all φ, w, xs => by
    have hpos : ∀ (a : ℚ) (x : F), 0 < a → 0 < x → 0 < a • x := fun a x ha hx ↦ by
      rw [Rat.smul_def]; exact mul_pos (Rat.cast_pos.mpr ha) hx
    simp only [orderedRatAddToAff, RatAffQF.eval_not,
      RatAffQF.ferranteRackoff_midpoint_testSet hpos 1 zero_lt_one, BoundedFormula.realize_all,
      not_exists, not_not]
    exact forall_congr' fun z ↦ by
      rw [← append_snoc_eq]; exact eval_orderedRatAddToAff_field k φ w (Fin.snoc xs z)

@[simp, grind =] theorem eval_orderedRatAddToAff (k : ℕ) :
    ∀ {n : ℕ} (φ : orderedRationalAddLang.BoundedFormula (Fin k) n)
      (w : Fin k → ℚ) (xs : Fin n → ℚ),
      (orderedRatAddToAff k φ).evalRat (Fin.append w xs) ↔ φ.Realize w xs
  | _, φ, w, xs =>
    (RatAffQF.evalRat_eq_eval _ _).trans (eval_orderedRatAddToAff_field k φ w xs)

private lemma evalClosed_iff_eval_field {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ ψ : RatAffQF 0, ψ.eval (1 : F) Fin.elim0 ↔ ψ.evalClosed = true
  | .tt | .ff => by simp [RatAffQF.evalClosed]
  | .lt _ => by simp [RatAffQF.evalClosed, RatAffExpr.eval, Rat.smul_def, Rat.cast_lt_zero]
  | .eq _ => by simp [RatAffQF.evalClosed, RatAffExpr.eval, Rat.smul_def, Rat.cast_eq_zero]
  | .and φ ψ => by
    simp [RatAffQF.evalClosed, evalClosed_iff_eval_field φ, evalClosed_iff_eval_field ψ]
  | .or φ ψ => by
    simp [RatAffQF.evalClosed, evalClosed_iff_eval_field φ, evalClosed_iff_eval_field ψ]
  | .not φ => by
    simp [RatAffQF.evalClosed, Bool.eq_false_iff, evalClosed_iff_eval_field φ]

/-- Single existential quantifier elimination for `orderedRationalAddLang` bounded formulas. -/
noncomputable def ferranteRackoffElimEx {α : Type*} {n : ℕ}
    (ψ : orderedRationalAddLang.BoundedFormula α (n + 1)) :
    orderedRationalAddLang.BoundedFormula α n := by
  classical
  let s := ψ.freeVarFinset; let e : ↥s ≃ Fin s.card := s.equivFin
  exact BoundedFormula.mapFreeVar (fun k ↦ (e.symm k).1) ((RatAffQF.ferranteRackoffElimExQF
    (@orderedRatAddToAff s.card (n + 1) (ψ.restrictFreeVar e))).toSplitFormula s.card n)

/-- Quantifier-freeness of `ferranteRackoffElimEx ψ`. -/
theorem isQF_ferranteRackoffElimEx {α : Type*} {n : ℕ}
    (ψ : orderedRationalAddLang.BoundedFormula α (n + 1)) : (ferranteRackoffElimEx ψ).IsQF :=
  BoundedFormula.IsQF.mapFreeVar _ (RatAffQF.isQF_toSplitFormula _ _ _)

private def oratClosedTermVal (t : orderedRationalAddLang.Term Empty) : ℚ :=
  (RatAffExpr.ofSplitTerm 0 0 (t.relabel Empty.elim)).const

private lemma realize_oratClosedTermVal (t : orderedRationalAddLang.Term Empty) (v : Empty → ℚ) :
    t.realize v = oratClosedTermVal t := by
  have he := RatAffExpr.eval_ofSplitTerm (M := ℚ) (k := 0) (n := 0)
    (t.relabel Empty.elim) Fin.elim0 Fin.elim0
  dsimp only at he
  have hv : Sum.elim (Fin.elim0 : Fin 0 → ℚ) Fin.elim0 ∘ Empty.elim = v :=
    funext fun e ↦ Empty.elim e
  rw [Term.realize_relabel, hv] at he
  simpa [oratClosedTermVal, RatAffExpr.eval] using he

/-- Computable Boolean decision procedure for `orderedRationalAddLang` sentences over `ℚ`. -/
def decideOrderedRatAdd (φ : orderedRationalAddLang.Sentence) : Bool :=
  (orderedRatAddToAff 0 (BoundedFormula.mapFreeVar Empty.elim φ)).evalClosed

/-- Definitional unfolding of `decideOrderedRatAdd`. -/
theorem decideOrderedRatAdd_def (φ : orderedRationalAddLang.Sentence) :
    decideOrderedRatAdd φ =
      (orderedRatAddToAff 0 (BoundedFormula.mapFreeVar Empty.elim φ)).evalClosed := by
  unfold decideOrderedRatAdd; rfl

private lemma decideOrderedRatAdd_iff_field {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (φ : orderedRationalAddLang.Sentence) :
    decideOrderedRatAdd φ = true ↔ F ⊨ φ := by
  have h1 := (evalClosed_iff_eval_field (F := F)
    (orderedRatAddToAff 0 (BoundedFormula.mapFreeVar Empty.elim φ))).symm
  have hev := eval_orderedRatAddToAff_field (F := F) 0
    (BoundedFormula.mapFreeVar Empty.elim φ) Fin.elim0 Fin.elim0
  rw [show Fin.append (Fin.elim0 : Fin 0 → F) (Fin.elim0 : Fin 0 → F) = Fin.elim0 from
    funext fun i ↦ Fin.elim0 i] at hev
  refine h1.trans (hev.trans ?_)
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_mapFreeVar]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize (M := F) φ)
    (funext fun e ↦ Empty.elim e) (funext fun i ↦ Fin.elim0 i))

/-- Soundness and completeness of the computable Boolean decider `decideOrderedRatAdd` over `ℚ`. -/
@[simp, grind =] theorem decideOrderedRatAdd_iff (φ : orderedRationalAddLang.Sentence) :
    decideOrderedRatAdd φ = true ↔ ℚ ⊨ φ :=
  decideOrderedRatAdd_iff_field φ

/-- Effective quantifier elimination bundle for `orderedRationalAddTheory`. -/
noncomputable def orderedRationalAddEffectiveQE : orderedRationalAddTheory.EffectiveQE :=
  Theory.EffectiveQE.ofElimEx ferranteRackoffElimEx
    (fun t₁ t₂ ↦ decide (oratClosedTermVal t₁ = oratClosedTermVal t₂))
    (fun {_} R ts ↦ match R with
      | .lt => decide (oratClosedTermVal (ts 0) < oratClosedTermVal (ts 1)))

/-- Soundness of `orderedRationalAddEffectiveQE` on every model of `orderedRationalAddTheory`. -/
theorem isSound_orderedRationalAddEffectiveQE : orderedRationalAddEffectiveQE.IsSound := by
  refine Theory.EffectiveQE.IsSound.ofElimEx _ (fun _ _ ↦ isQF_ferranteRackoffElimEx _)
    ?_ _ _ ?_ ?_
  · intro α n ψ _ M v xs; classical
    let s := ψ.freeVarFinset; let e : ↥s ≃ Fin s.card := s.equivFin
    let ψ₀ := ψ.restrictFreeVar e; let g : Fin s.card → α := fun k ↦ (e.symm k).1
    let χ₀ := (RatAffQF.ferranteRackoffElimExQF
      (@orderedRatAddToAff s.card (n + 1) ψ₀)).toSplitFormula s.card n
    have hpos : ∀ a x : ℚ, 0 < a → 0 < x → 0 < a • x := fun _ _ ha hx ↦ mul_pos ha hx
    have hQ : ℚ ⊨ ((ψ₀.ex.iff χ₀).relabel (Sum.inr : Fin s.card → Empty ⊕ Fin s.card)).alls := by
      rw [realize_alls_relabel_inr]; intro w zs
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_ex, χ₀,
        RatAffQF.realize_toSplitFormula, RatAffQF.evalRat_eq_eval,
        RatAffQF.ferranteRackoff_midpoint_testSet hpos 1 zero_lt_one]
      exact exists_congr fun z ↦ by
        rw [← append_snoc_eq, ← RatAffQF.evalRat_eq_eval, eval_orderedRatAddToAff]
    have hM := (completeTheory_sentence_iff ℚ M _).mpr hQ
    rw [realize_alls_relabel_inr] at hM; have hMvg := hM (v ∘ g) xs
    have hrest : ψ₀.ex.Realize (v ∘ g) xs ↔ ψ.ex.Realize v xs := by
      simp only [BoundedFormula.realize_ex]
      exact exists_congr fun z ↦ BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [g])
    have helim : χ₀.Realize (v ∘ g) xs ↔ (ferranteRackoffElimEx ψ).Realize v xs := by
      dsimp only [ferranteRackoffElimEx, χ₀, s, e, g]
      exact (BoundedFormula.realize_mapFreeVar g χ₀ v xs).symm
    rw [BoundedFormula.realize_iff] at hMvg ⊢; exact hrest.symm.trans (hMvg.trans helim)
  · intro t₁ t₂ M
    have hσ := completeTheory_sentence_iff ℚ M (t₁.equal t₂)
    simp only [Sentence.Realize, Formula.realize_equal, realize_oratClosedTermVal] at hσ
    rw [decide_eq_true_eq]; exact hσ
  · intro l R ts M
    have hσ := completeTheory_sentence_iff ℚ M (R.boundedFormula fun i ↦ (ts i).relabel Sum.inl)
    have hd : ∀ {N : Type} (d : Empty → N) (z : Fin 0 → N), Sum.elim d z ∘ Sum.inl = d :=
      fun _ _ ↦ funext fun e ↦ Empty.elim e
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel, Term.realize_relabel,
      hd, realize_oratClosedTermVal] at hσ
    cases R; rw [decide_eq_true_eq]; exact hσ

/-- **Ferrante–Rackoff Quantifier Elimination for `Th(ℚ, 0, 1, +, <)`**: quantifier elimination,
completeness, effective QE, quadratic midpoint test-set size bound, elementary equivalence with
`(ℝ, 0, 1, +, <)`, and separation from `(ℤ, 0, 1, +, <)`. -/
theorem ferranteRackoff_orderedRationalAdd_testPoints :
    orderedRationalAddTheory.HasQuantifierElimination ∧
    orderedRationalAddTheory.IsComplete ∧
    Structure.HasQuantifierElimination orderedRationalAddLang ℚ ∧
    Nonempty orderedRationalAddTheory.EffectiveQE ∧
    (∀ (n : ℕ) (ψ : RatAffQF (n + 1)),
      (RatAffQF.ferranteRackoffTestPoints ψ).length ≤
        1 + 3 * ψ.atomCount + ψ.atomCount * ψ.atomCount ∧
      ∀ xs : Fin n → ℚ, (RatAffQF.ferranteRackoffElimExQF ψ).evalRat xs ↔
        ∃ z : ℚ, ψ.evalRat (Fin.snoc xs z)) ∧
    ((ℚ ≅[orderedRationalAddLang] ℝ) ∧
      (let := Language.strictOrderStructure ℚ; let := Language.strictOrderStructure ℝ;
        Nonempty (ℚ ↪ₑ[Language.strictOrder] ℝ)) ∧
      @Language.completeTheory Language.strictOrder ℚ (Language.strictOrderStructure ℚ) =
        @Language.completeTheory Language.strictOrder ℝ (Language.strictOrderStructure ℝ)) ∧
    (∃ sep : orderedRationalAddLang.Sentence, decideOrderedRatAdd sep = true ∧
      (ℚ ⊨ sep) ∧ ¬ (let := orderedRationalAddStructure ℤ; ℤ ⊨ sep)) := by
  have : ℚ ⊨ orderedRationalAddTheory := ⟨fun _ h ↦ h⟩
  have hQE := orderedRationalAddEffectiveQE.hasQuantifierElimination
    isSound_orderedRationalAddEffectiveQE
  have hpos : ∀ a x : ℚ, 0 < a → 0 < x → 0 < a • x := fun _ _ ha hx ↦ mul_pos ha hx
  have heqv : ℚ ≅[orderedRationalAddLang] ℝ := by
    rw [FirstOrder.Language.elementarilyEquivalent_iff]
    intro φ
    exact (decideOrderedRatAdd_iff φ).symm.trans (decideOrderedRatAdd_iff_field (F := ℝ) φ)
  refine ⟨hQE, orderedRationalAddEffectiveQE.isComplete isSound_orderedRationalAddEffectiveQE
    (Theory.Model.isSatisfiable ℚ), hQE.structure_of_model ℚ, ⟨orderedRationalAddEffectiveQE⟩,
    fun _ ψ ↦ ⟨(RatAffQF.ferranteRackoffTestPoints_length ψ).2, fun xs ↦ by
      simp only [RatAffQF.evalRat_eq_eval]
      exact RatAffQF.ferranteRackoff_midpoint_testSet hpos 1 zero_lt_one ψ xs⟩,
    ⟨heqv, ⟨Rat.elementaryEmbeddingRealStrictOrder⟩, Rat.completeTheory_strictOrder_eq_real⟩, ?_⟩
  let sep : orderedRationalAddLang.Sentence :=
    ∃' (oratLt oratZero (Term.var (Sum.inr 0)) ⊓ oratLt (Term.var (Sum.inr 0)) oratOne)
  have hQ : ℚ ⊨ sep := by
    simp only [sep, Sentence.Realize, Formula.Realize, realize_ex, realize_inf, realize_oratLt,
      realize_oratZero, realize_oratOne, Term.realize_var, Sum.elim_inr,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hZ : ¬ (let := orderedRationalAddStructure ℤ; ℤ ⊨ sep) := by
    let := orderedRationalAddStructure ℤ
    simp only [sep, Sentence.Realize, Formula.Realize, realize_ex, realize_inf, realize_oratLt,
      realize_oratZero, realize_oratOne, Term.realize_var, Sum.elim_inr,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rintro ⟨x, hx0, hx1⟩; omega
  exact ⟨sep, (decideOrderedRatAdd_iff sep).mpr hQ, hQ, hZ⟩

end PaperLib.ModelTheory.QuantifierElimination
