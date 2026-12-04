module

public import PaperLib.Computability.Complexity.CookLevin.MicroMachine
public import PaperLib.Logic.SecondOrder.FaginExistentialSOHurwicz.FaginEncoding

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fagin Computation Tableau Formulas and First-Order Order Combinators

Develops first-order vector quantifiers (`fAllVec`, `fExVec`), lexicographic order and successor
formulas over `D`-tuples (`fMinVec`, `fMaxVec`, `fLtVec`, `fSuccVec`), small-domain `ESO`
classification (`esoSmallClass`), micro-machine halting uniqueness (`microCompiled_halt_unique`),
and the existential second-order computation tableau sentence (`FaginTableauCtx.esoSentence`) for
a compiled polynomial-time verifier under standard Lean axioms.
-/

public section

namespace Logic.LindstromFaginJankov

open FirstOrder FirstOrder.Language RelModelTheory Computability PaperLib.Logic.SecondOrder
  PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

/-! ### 1. First-Order Vector Quantifiers and Tuple Order Combinators -/

universe u

/-- Shorthand for bounded formulas over `relLanguageWithConst (sig.extend ar) Empty`. -/
abbrev FBF (sig : RelSignature.{u}) {k : ℕ} (ar : Fin k → ℕ) (n : ℕ) :=
  (relLanguageWithConst (sig.extend ar) Empty).BoundedFormula Empty n

/-- Tautology `⊥ ⟹ ⊥` in `FBF sig ar n`. -/
abbrev fTop {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} {n : ℕ} : FBF sig ar n :=
  BoundedFormula.falsum.imp BoundedFormula.falsum

/-- Base predicate atom `P(vs)` in `FBF sig ar n`. -/
abbrev fPred {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (P : sig.Pred) {n : ℕ}
    (vs : Fin (sig.arity P) → Fin n) : FBF sig ar n :=
  BoundedFormula.rel (Sum.inl (RelSym.pred (Sum.inl P))) (fun i ↦ Term.var (.inr (vs i)))

/-- Fresh existential predicate atom `R_p(vs)` in `FBF sig ar n`. -/
abbrev fFresh {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (p : Fin k) {a : ℕ}
    (ha : ar p = a) {n : ℕ} (vs : Fin a → Fin n) : FBF sig ar n :=
  BoundedFormula.rel (Sum.inl (RelSym.pred (Sum.inr (ULift.up p))))
    (fun i ↦ Term.var (.inr (vs (Fin.cast ha i))))

/-- Variable equality `x_i = x_j` in `FBF sig ar n`. -/
abbrev fEq {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} {n : ℕ}
    (i j : Fin n) : FBF sig ar n :=
  BoundedFormula.equal (Term.var (.inr i)) (Term.var (.inr j))

/-- Finite conjunction over a list of bounded formulas. -/
@[expose] def fBigAnd {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} {n : ℕ} :
    List (FBF sig ar n) → FBF sig ar n
  | [] => fTop
  | φ :: fs => φ ⊓ fBigAnd fs

/-- Finite disjunction over a list of bounded formulas. -/
@[expose] def fBigOr {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} {n : ℕ} :
    List (FBF sig ar n) → FBF sig ar n
  | [] => ⊥
  | φ :: fs => φ ⊔ fBigOr fs

/-- Satisfaction of `fBigAnd`. -/
theorem realize_fBigAnd {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) {n : ℕ} (fs : List (FBF sig ar n))
    (env : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n (fBigAnd fs)
      Empty.elim env ↔ ∀ φ ∈ fs, @BoundedFormula.Realize _ V
        (canonicalExtendStructure sig interp Rs) _ n φ Empty.elim env := by
  let _ := canonicalExtendStructure sig interp Rs
  induction fs with
  | nil => simp [fBigAnd, fTop, BoundedFormula.Realize]
  | cons φ fs ih =>
    simp only [fBigAnd, BoundedFormula.realize_inf, ih, List.mem_cons, forall_eq_or_imp]

/-- Satisfaction of `fBigOr`. -/
theorem realize_fBigOr {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) {n : ℕ} (fs : List (FBF sig ar n))
    (env : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n (fBigOr fs)
      Empty.elim env ↔ ∃ φ ∈ fs, @BoundedFormula.Realize _ V
        (canonicalExtendStructure sig interp Rs) _ n φ Empty.elim env := by
  let _ := canonicalExtendStructure sig interp Rs
  induction fs with
  | nil => simp [fBigOr]
  | cons φ fs ih =>
    simp only [fBigOr, BoundedFormula.realize_sup, ih, List.mem_cons, exists_eq_or_imp]

/-- Concatenation of two finite tuples `Fin n → W` and `Fin a → W`. -/
@[expose] def fAppend {W : Type*} {n a : ℕ} (env : Fin n → W) (xs : Fin a → W) :
    Fin (n + a) → W :=
  fun i ↦ if h : i.1 < n then env ⟨i.1, h⟩ else xs ⟨i.1 - n, by omega⟩

/-- Pointwise evaluation of `fAppend`. -/
theorem fAppend_apply {W : Type*} {n a : ℕ} (env : Fin n → W) (xs : Fin a → W)
    (i : Fin (n + a)) :
    fAppend env xs i = if h : i.1 < n then env ⟨i.1, h⟩ else xs ⟨i.1 - n, by omega⟩ := rfl

/-- Appending the empty tuple leaves `env` unchanged. -/
theorem fAppend_zero {W : Type*} {n : ℕ} (env : Fin n → W) :
    fAppend env Fin.elim0 = env := funext fun i ↦ by simp [fAppend]

/-- `Fin.snoc` commutes with `fAppend`. -/
theorem snoc_fAppend {W : Type*} {n a : ℕ} (env : Fin n → W) (xs : Fin a → W) (x : W) :
    Fin.snoc (α := fun _ ↦ W) (fAppend env xs) x = fAppend env (Fin.snoc xs x) := by
  funext i; by_cases h1 : i.1 < n + a
  · rw [show i = (⟨i.1, h1⟩ : Fin (n + a)).castSucc from rfl, Fin.snoc_castSucc]
    simp only [fAppend, Fin.val_castSucc]; split_ifs with h2
    · rfl
    · have h3 : i.1 - n < a := by omega
      rw [show (⟨i.1 - n, by omega⟩ : Fin (a + 1)) = (⟨i.1 - n, h3⟩ : Fin a).castSucc from rfl,
        Fin.snoc_castSucc]
  · have hi : i = Fin.last (n + a) := Fin.ext (by rw [Fin.val_last]; omega)
    subst hi; rw [Fin.snoc_last]; simp only [fAppend, Fin.val_last]
    have hnot : ¬ n + a < n := by omega
    simp only [hnot, ↓reduceDIte]
    rw [show (⟨n + a - n, by omega⟩ : Fin (a + 1)) = Fin.last a from Fin.ext (by simp),
      Fin.snoc_last]

/-- Reading the left block of `fAppend`. -/
@[simp] theorem fAppend_castAdd {W : Type*} {n a : ℕ} (env : Fin n → W) (xs : Fin a → W)
    (i : Fin n) : fAppend env xs (Fin.castAdd a i) = env i := by simp [fAppend, i.2]

/-- Reading the right block of `fAppend`. -/
@[simp] theorem fAppend_natAdd {W : Type*} {n a : ℕ} (env : Fin n → W) (xs : Fin a → W)
    (j : Fin a) : fAppend env xs (Fin.natAdd n j) = xs j := by simp [fAppend]

/-- Block universal quantification over `a` fresh variables. -/
@[expose] def fAllVec {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ (a : ℕ) {n : ℕ}, FBF sig ar (n + a) → FBF sig ar n
  | 0, _, φ => φ
  | a + 1, _, φ => fAllVec a (∀' φ)

/-- Block existential quantification over `a` fresh variables. -/
@[expose] def fExVec {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ (a : ℕ) {n : ℕ}, FBF sig ar (n + a) → FBF sig ar n
  | 0, _, φ => φ
  | a + 1, _, φ => fExVec a (∃' φ)

/-- Satisfaction of `fAllVec`. -/
theorem realize_fAllVec {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :
    ∀ (a : ℕ) {n : ℕ} (φ : FBF sig ar (n + a)) (env : Fin n → V),
      @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n (fAllVec a φ)
        Empty.elim env ↔ ∀ xs : Fin a → V, @BoundedFormula.Realize _ V
          (canonicalExtendStructure sig interp Rs) _ (n + a) φ Empty.elim (fAppend env xs)
  | 0, _, φ, env =>
    ⟨fun h xs ↦ by
      rw [show xs = Fin.elim0 from funext fun i ↦ Fin.elim0 i, fAppend_zero]; exact h,
     fun h ↦ by have h0 := h Fin.elim0; rwa [fAppend_zero] at h0⟩
  | a + 1, _, φ, env => by
    let _ := canonicalExtendStructure sig interp Rs
    rw [fAllVec, realize_fAllVec interp Rs a]
    simp only [BoundedFormula.realize_all]
    refine ⟨fun h xs ↦ ?_, fun h xs x ↦ ?_⟩
    · have h1 := h (Fin.init xs) (xs (Fin.last a))
      rwa [snoc_fAppend, Fin.snoc_init_self] at h1
    · rw [snoc_fAppend]; exact h (Fin.snoc xs x)

/-- Satisfaction of `fExVec`. -/
theorem realize_fExVec {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :
    ∀ (a : ℕ) {n : ℕ} (φ : FBF sig ar (n + a)) (env : Fin n → V),
      @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n (fExVec a φ)
        Empty.elim env ↔ ∃ xs : Fin a → V, @BoundedFormula.Realize _ V
          (canonicalExtendStructure sig interp Rs) _ (n + a) φ Empty.elim (fAppend env xs)
  | 0, _, φ, env =>
    ⟨fun h ↦ ⟨Fin.elim0, by rwa [fAppend_zero]⟩,
     fun ⟨xs, h⟩ ↦ by
      rw [show xs = Fin.elim0 from funext fun i ↦ Fin.elim0 i, fAppend_zero] at h; exact h⟩
  | a + 1, _, φ, env => by
    let _ := canonicalExtendStructure sig interp Rs
    rw [fExVec, realize_fExVec interp Rs a]
    simp only [BoundedFormula.realize_ex]
    refine ⟨fun ⟨xs, x, h⟩ ↦ ⟨Fin.snoc xs x, by rwa [← snoc_fAppend]⟩,
      fun ⟨xs, h⟩ ↦ ⟨Fin.init xs, xs (Fin.last a), by rwa [snoc_fAppend, Fin.snoc_init_self]⟩⟩

/-- Satisfaction of `fFresh`. -/
theorem realize_fFresh {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) (p : Fin k) {a : ℕ} (ha : ar p = a) {n : ℕ}
    (vs : Fin a → Fin n) (env : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n
      (fFresh p ha vs) Empty.elim env ↔ ((env ∘ vs) ∘ Fin.cast ha) ∈ Rs p := Iff.rfl

/-- Satisfaction of `fPred`. -/
theorem realize_fPred {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) (P : sig.Pred) {n : ℕ}
    (vs : Fin (sig.arity P) → Fin n) (env : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n
      (fPred P vs) Empty.elim env ↔ interp P (env ∘ vs) := Iff.rfl

/-- Satisfaction of `fEq`. -/
@[simp] theorem realize_fEq {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) {n : ℕ} (i j : Fin n) (env : Fin n → V) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n
      (fEq i j) Empty.elim env ↔ env i = env j := Iff.rfl

/-- Block universal quantification over `a` variables starting from `0` free variables. -/
@[expose] def fAllVec0 {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ (a : ℕ), FBF sig ar a → FBF sig ar 0
  | 0, φ => φ
  | a + 1, φ => fAllVec0 a (∀' φ)

/-- Block existential quantification over `a` variables starting from `0` free variables. -/
@[expose] def fExVec0 {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ (a : ℕ), FBF sig ar a → FBF sig ar 0
  | 0, φ => φ
  | a + 1, φ => fExVec0 a (∃' φ)

/-- Satisfaction of `fAllVec0`. -/
theorem realize_fAllVec0 {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :
    ∀ (a : ℕ) (φ : FBF sig ar a),
      @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ 0 (fAllVec0 a φ)
        Empty.elim Fin.elim0 ↔ ∀ xs : Fin a → V, @BoundedFormula.Realize _ V
          (canonicalExtendStructure sig interp Rs) _ a φ Empty.elim xs
  | 0, φ =>
    ⟨fun h xs ↦ by rwa [show xs = Fin.elim0 from funext fun i ↦ Fin.elim0 i], fun h ↦ h Fin.elim0⟩
  | a + 1, φ => by
    let _ := canonicalExtendStructure sig interp Rs
    rw [fAllVec0, realize_fAllVec0 interp Rs a]
    simp only [BoundedFormula.realize_all]
    exact ⟨fun h xs ↦ by simpa [Fin.snoc_init_self] using h (Fin.init xs) (xs (Fin.last a)),
      fun h xs x ↦ h (Fin.snoc xs x)⟩

/-- Satisfaction of `fExVec0`. -/
theorem realize_fExVec0 {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :
    ∀ (a : ℕ) (φ : FBF sig ar a),
      @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ 0 (fExVec0 a φ)
        Empty.elim Fin.elim0 ↔ ∃ xs : Fin a → V, @BoundedFormula.Realize _ V
          (canonicalExtendStructure sig interp Rs) _ a φ Empty.elim xs
  | 0, φ =>
    ⟨fun h ↦ ⟨Fin.elim0, h⟩,
      fun ⟨xs, h⟩ ↦ by rwa [show xs = Fin.elim0 from funext fun i ↦ Fin.elim0 i] at h⟩
  | a + 1, φ => by
    let _ := canonicalExtendStructure sig interp Rs
    rw [fExVec0, realize_fExVec0 interp Rs a]
    simp only [BoundedFormula.realize_ex]
    exact ⟨fun ⟨xs, x, h⟩ ↦ ⟨Fin.snoc xs x, h⟩,
      fun ⟨xs, h⟩ ↦ ⟨Fin.init xs, xs (Fin.last a), by rwa [Fin.snoc_init_self]⟩⟩

/-- Strict linear-order sentence for binary fresh predicate `lt`. -/
@[expose] def fStrictOrd {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) : FBF sig ar 0 :=
  (∀' (∼ (fFresh lt hlt ![0, 0]))) ⊓
    (∀' (∀' (∀' (fFresh lt hlt ![0, 1] ⟹ fFresh lt hlt ![1, 2] ⟹ fFresh lt hlt ![0, 2])))) ⊓
    (∀' (∀' (fFresh lt hlt ![0, 1] ⊔ fEq 0 1 ⊔ fFresh lt hlt ![1, 0])))

/-- Satisfaction characterization of `fStrictOrd`. -/
theorem realize_fStrictOrd {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) (lt : Fin k) (hlt : ar lt = 2) :
    @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ 0
        (fStrictOrd lt hlt) Empty.elim Fin.elim0 ↔
      let rel : V → V → Prop := fun x y ↦ (![x, y] ∘ Fin.cast hlt) ∈ Rs lt
      (∀ x, ¬ rel x x) ∧ (∀ x y z, rel x y → rel y z → rel x z) ∧
        (∀ x y, rel x y ∨ x = y ∨ rel y x) := by
  let _ := canonicalExtendStructure sig interp Rs
  have h2 (n : ℕ) (a b : Fin n) (env : Fin n → V) :
      ((env ∘ ![a, b]) ∘ Fin.cast hlt) = (![env a, env b] ∘ Fin.cast hlt) :=
    congrArg (· ∘ Fin.cast hlt) (funext fun j ↦ by fin_cases j <;> rfl)
  simp only [fStrictOrd, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    realize_fFresh, h2, realize_fEq]
  have hsn : ∀ {m : ℕ} (v : Fin m → V) (a : V) (i : Fin (m + 1)),
      Fin.snoc (α := fun _ ↦ V) v a i = if h : i.1 < m then v ⟨i.1, h⟩ else a :=
    fun {m} v a i ↦ by
      split_ifs with h
      · exact Fin.snoc_castSucc (α := fun _ ↦ V) a v ⟨i.1, h⟩
      · rw [show i = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega), Fin.snoc_last]
  simp only [hsn, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl, Nat.zero_lt_succ,
    Nat.succ_lt_succ_iff, dite_true, dite_false]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun x y ↦ or_assoc.mp (h3 x y)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun x y ↦ or_assoc.mpr (h3 x y)⟩⟩

/-- Formula asserting `v` is the minimum element under `lt`. -/
@[expose] def fMin {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) {n : ℕ} (v : Fin n) : FBF sig ar n :=
  ∀' (∼ (fFresh lt hlt ![Fin.last n, v.castSucc]))

/-- Formula asserting `v` is the maximum element under `lt`. -/
@[expose] def fMax {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) {n : ℕ} (v : Fin n) : FBF sig ar n :=
  ∀' (∼ (fFresh lt hlt ![v.castSucc, Fin.last n]))

/-- Formula asserting `v` is the immediate successor of `u` under `lt`. -/
@[expose] def fSucc {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) {n : ℕ} (u v : Fin n) : FBF sig ar n :=
  fFresh lt hlt ![u, v] ⊓
    ∀' (∼ (fFresh lt hlt ![u.castSucc, Fin.last n] ⊓ fFresh lt hlt ![Fin.last n, v.castSucc]))

/-- Componentwise equality of `a`-tuples. -/
@[expose] def fEqVec {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ (a : ℕ) {n : ℕ}, (Fin a → Fin n) → (Fin a → Fin n) → FBF sig ar n
  | 0, _, _, _ => fTop
  | a + 1, _, u, v => fEq (u 0) (v 0) ⊓ fEqVec a (Fin.tail u) (Fin.tail v)

/-- Formula asserting an `a`-tuple is the minimum tuple (`tupleIdx = 0`). -/
@[expose] def fMinVec {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) (a : ℕ) {n : ℕ} (u : Fin a → Fin n) : FBF sig ar n :=
  fBigAnd ((List.finRange a).map fun i ↦ fMin lt hlt (u i))

/-- Formula asserting an `a`-tuple is the maximum tuple (`tupleIdx = N^a - 1`). -/
@[expose] def fMaxVec {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) (a : ℕ) {n : ℕ} (u : Fin a → Fin n) : FBF sig ar n :=
  fBigAnd ((List.finRange a).map fun i ↦ fMax lt hlt (u i))

/-- Little-endian strict order on `a`-tuples (`tupleIdx u < tupleIdx v`). -/
@[expose] def fLtVec {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) :
    ∀ (a : ℕ) {n : ℕ}, (Fin a → Fin n) → (Fin a → Fin n) → FBF sig ar n
  | 0, _, _, _ => ⊥
  | a + 1, _, u, v =>
    fLtVec lt hlt a (Fin.tail u) (Fin.tail v) ⊔
      (fEqVec a (Fin.tail u) (Fin.tail v) ⊓ fFresh lt hlt ![u 0, v 0])

/-- Little-endian immediate successor on `a`-tuples (`tupleIdx v = tupleIdx u + 1`). -/
@[expose] def fSuccVec {sig : RelSignature.{u}} {k : ℕ} {ar : Fin k → ℕ} (lt : Fin k)
    (hlt : ar lt = 2) :
    ∀ (a : ℕ) {n : ℕ}, (Fin a → Fin n) → (Fin a → Fin n) → FBF sig ar n
  | 0, _, _, _ => ⊥
  | a + 1, _, u, v =>
    (fSucc lt hlt (u 0) (v 0) ⊓ fEqVec a (Fin.tail u) (Fin.tail v)) ⊔
      (fMax lt hlt (u 0) ⊓ fMin lt hlt (v 0) ⊓ fSuccVec lt hlt a (Fin.tail u) (Fin.tail v))

/-- Semantics of `fMin`, `fMax`, and `fSucc` on `Fin N` ordered by `e : Fin N ≃ Fin N`. -/
theorem realize_fOrd_helpers {sig : RelSignature.{u}} {N : ℕ} (hN : 0 < N)
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → Fin N) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → Fin N)) (lt : Fin k) (hlt : ar lt = 2)
    (e : Fin N ≃ Fin N)
    (he : ∀ x y : Fin N, (![x, y] ∘ Fin.cast hlt) ∈ Rs lt ↔ e.symm x < e.symm y) :
    let s := canonicalExtendStructure sig interp Rs
    (∀ {n} (v : Fin n) (env : Fin n → Fin N),
      @BoundedFormula.Realize _ (Fin N) s _ n (fMin lt hlt v) Empty.elim env ↔
        (e.symm (env v)).1 = 0) ∧
    (∀ {n} (v : Fin n) (env : Fin n → Fin N),
      @BoundedFormula.Realize _ (Fin N) s _ n (fMax lt hlt v) Empty.elim env ↔
        (e.symm (env v)).1 + 1 = N) ∧
    (∀ {n} (u v : Fin n) (env : Fin n → Fin N),
      @BoundedFormula.Realize _ (Fin N) s _ n (fSucc lt hlt u v) Empty.elim env ↔
        (e.symm (env v)).1 = (e.symm (env u)).1 + 1) := by
  let _ := canonicalExtendStructure sig interp Rs
  have h2 {n} (a b : Fin n) (env : Fin n → Fin N) :
      ((env ∘ ![a, b]) ∘ Fin.cast hlt) ∈ Rs lt ↔ e.symm (env a) < e.symm (env b) := by
    rw [congrArg (· ∘ Fin.cast hlt) (funext fun j : Fin 2 ↦ by fin_cases j <;> rfl :
      env ∘ ![a, b] = ![env a, env b])]
    exact he _ _
  refine ⟨fun v env ↦ ?_, fun v env ↦ ?_, fun u v env ↦ ?_⟩
  · simp only [fMin, BoundedFormula.realize_all, BoundedFormula.realize_not, realize_fFresh, h2,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨fun h ↦ ?_, fun h0 x hx ↦ by have : (e.symm x).1 < (e.symm (env v)).1 := hx; omega⟩
    by_contra hne
    exact h (e ⟨0, hN⟩) (by rw [e.symm_apply_apply]; exact Fin.lt_def.mpr (by dsimp; omega))
  · simp only [fMax, BoundedFormula.realize_all, BoundedFormula.realize_not, realize_fFresh, h2,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨fun h ↦ ?_, fun hm x hx ↦ by
      have h1 : (e.symm (env v)).1 < (e.symm x).1 := hx; have := (e.symm x).2; omega⟩
    have hv := (e.symm (env v)).2; by_contra hne
    exact h (e ⟨(e.symm (env v)).1 + 1, by omega⟩)
      (by rw [e.symm_apply_apply]; exact Fin.lt_def.mpr (by dsimp; omega))
  · simp only [fSucc, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_not, realize_fFresh, h2, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨fun ⟨hltuv, hno⟩ ↦ ?_, fun heq ↦ ⟨Fin.lt_def.mpr (by omega), fun z ⟨h1, h2⟩ ↦ by
      have : (e.symm (env u)).1 < (e.symm z).1 := h1
      have : (e.symm z).1 < (e.symm (env v)).1 := h2; omega⟩⟩
    have huv : (e.symm (env u)).1 < (e.symm (env v)).1 := hltuv
    have hv := (e.symm (env v)).2; by_contra hne
    exact hno (e ⟨(e.symm (env u)).1 + 1, by omega⟩)
      ⟨by rw [e.symm_apply_apply]; exact Fin.lt_def.mpr (by dsimp; omega),
       by rw [e.symm_apply_apply]; exact Fin.lt_def.mpr (by dsimp; omega)⟩

/-- Satisfaction of `fEqVec`. -/
theorem realize_fEqVec {sig : RelSignature.{u}} {V : Type*}
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → V) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → V)) :
    ∀ (a : ℕ) {n : ℕ} (u v : Fin a → Fin n) (env : Fin n → V),
      @BoundedFormula.Realize _ V (canonicalExtendStructure sig interp Rs) _ n
        (fEqVec a u v) Empty.elim env ↔ env ∘ u = env ∘ v
  | 0, _, _, _, _ => by
    let _ := canonicalExtendStructure sig interp Rs
    simp only [fEqVec, fTop, BoundedFormula.Realize, imp_self, true_iff]
    exact funext fun i ↦ Fin.elim0 i
  | a + 1, _, u, v, env => by
    let _ := canonicalExtendStructure sig interp Rs
    simp only [fEqVec, BoundedFormula.realize_inf, realize_fEq, realize_fEqVec interp Rs a]
    refine ⟨fun ⟨h0, ht⟩ ↦ funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun ht j) i,
      fun h ↦ ⟨congrFun h 0, funext fun j ↦ congrFun h j.succ⟩⟩

/-- Semantics of `fMinVec`, `fMaxVec`, `fLtVec`, and `fSuccVec` via `tupleIdx`. -/
theorem realize_fVec_order {sig : RelSignature.{u}} {N : ℕ} (hN : 0 < N)
    (interp : ∀ P : sig.Pred, (Fin (sig.arity P) → Fin N) → Prop) {k : ℕ} {ar : Fin k → ℕ}
    (Rs : ∀ i : Fin k, Set (Fin (ar i) → Fin N)) (lt : Fin k) (hlt : ar lt = 2)
    (e : Fin N ≃ Fin N)
    (he : ∀ x y : Fin N, (![x, y] ∘ Fin.cast hlt) ∈ Rs lt ↔ e.symm x < e.symm y) :
    ∀ (a : ℕ) {n : ℕ} (u v : Fin a → Fin n) (env : Fin n → Fin N),
      (@BoundedFormula.Realize _ (Fin N) (canonicalExtendStructure sig interp Rs) _ n
          (fMinVec lt hlt a u) Empty.elim env ↔
        tupleIdx (e.symm ∘ env ∘ u) = 0) ∧
      (@BoundedFormula.Realize _ (Fin N) (canonicalExtendStructure sig interp Rs) _ n
          (fMaxVec lt hlt a u) Empty.elim env ↔
        tupleIdx (e.symm ∘ env ∘ u) + 1 = N ^ a) ∧
      (@BoundedFormula.Realize _ (Fin N) (canonicalExtendStructure sig interp Rs) _ n
          (fLtVec lt hlt a u v) Empty.elim env ↔
        tupleIdx (e.symm ∘ env ∘ u) < tupleIdx (e.symm ∘ env ∘ v)) ∧
      (@BoundedFormula.Realize _ (Fin N) (canonicalExtendStructure sig interp Rs) _ n
          (fSuccVec lt hlt a u v) Empty.elim env ↔
        tupleIdx (e.symm ∘ env ∘ v) = tupleIdx (e.symm ∘ env ∘ u) + 1) := by
  let _ := canonicalExtendStructure sig interp Rs
  obtain ⟨hMin, hMax, hSucc⟩ := realize_fOrd_helpers hN interp Rs lt hlt e he
  have h2 {n} (a b : Fin n) (env : Fin n → Fin N) :
      ((env ∘ ![a, b]) ∘ Fin.cast hlt) ∈ Rs lt ↔ (e.symm (env a)).1 < (e.symm (env b)).1 := by
    rw [congrArg (· ∘ Fin.cast hlt) (funext fun j : Fin 2 ↦ by fin_cases j <;> rfl :
      env ∘ ![a, b] = ![env a, env b])]
    exact he _ _
  intro a; induction a with
  | zero =>
    intro n u v env
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fMinVec, fMaxVec, fLtVec, fSuccVec, fBigAnd, fTop,
      BoundedFormula.Realize]
  | succ a ih =>
    intro n u v env
    obtain ⟨ihMin, ihMax, ihLt, ihSucc⟩ := ih (Fin.tail u) (Fin.tail v) env
    have htail_u : Fin.tail (e.symm ∘ env ∘ u) = e.symm ∘ env ∘ Fin.tail u := rfl
    have htail_v : Fin.tail (e.symm ∘ env ∘ v) = e.symm ∘ env ∘ Fin.tail v := rfl
    have htu_lt := tupleIdx_lt (e.symm ∘ env ∘ Fin.tail u)
    have htv_lt := tupleIdx_lt (e.symm ∘ env ∘ Fin.tail v)
    have hu0 := (e.symm (env (u 0))).2; have hv0 := (e.symm (env (v 0))).2
    have hEqT : env ∘ Fin.tail u = env ∘ Fin.tail v ↔
        tupleIdx (e.symm ∘ env ∘ Fin.tail u) = tupleIdx (e.symm ∘ env ∘ Fin.tail v) :=
      ⟨fun h ↦ by rw [h], fun h ↦ by
        have ht := tupleIdx_injective h
        exact funext fun i ↦ e.symm.injective (congrFun ht i)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fMinVec, realize_fBigAnd]
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, hMin, tupleIdx_succ, htail_u, Function.comp_apply]
      refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
      · have htail0 : tupleIdx (e.symm ∘ env ∘ Fin.tail u) = 0 := by
          rw [← ihMin, fMinVec, realize_fBigAnd]
          simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
            forall_apply_eq_imp_iff, hMin]; exact fun j ↦ h j.succ
        simp [h 0, htail0]
      · have h0 : (e.symm (env (u 0))).1 = 0 := by omega
        have ht : tupleIdx (e.symm ∘ env ∘ Fin.tail u) = 0 := by nlinarith
        refine Fin.cases h0 (fun j ↦ ?_) i
        have h' := ihMin.mpr ht; rw [fMinVec, realize_fBigAnd] at h'
        exact (hMin _ _).mp (h' _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
    · rw [fMaxVec, realize_fBigAnd]
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, hMax, tupleIdx_succ, htail_u, pow_succ', Function.comp_apply]
      refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
      · have htm : tupleIdx (e.symm ∘ env ∘ Fin.tail u) + 1 = N ^ a := by
          rw [← ihMax, fMaxVec, realize_fBigAnd]
          simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
            forall_apply_eq_imp_iff, hMax]; exact fun j ↦ h j.succ
        nlinarith [h 0]
      · have hmul : N * (tupleIdx (e.symm ∘ env ∘ Fin.tail u) + 1) ≤ N * N ^ a :=
          Nat.mul_le_mul_left N htu_lt
        have h0 : (e.symm (env (u 0))).1 + 1 = N := by nlinarith
        have htm : tupleIdx (e.symm ∘ env ∘ Fin.tail u) + 1 = N ^ a := by nlinarith
        refine Fin.cases h0 (fun j ↦ ?_) i
        have h' := ihMax.mpr htm; rw [fMaxVec, realize_fBigAnd] at h'
        exact (hMax _ _).mp (h' _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
    · simp only [fLtVec, BoundedFormula.realize_sup, BoundedFormula.realize_inf, ihLt,
        realize_fEqVec, hEqT, realize_fFresh, h2, tupleIdx_succ, htail_u, htail_v,
        Function.comp_apply]
      exact ⟨fun h ↦ by rcases h with h | ⟨heq, h0⟩ <;> nlinarith,
        fun h ↦ by
          rcases lt_trichotomy (tupleIdx (e.symm ∘ env ∘ Fin.tail u))
            (tupleIdx (e.symm ∘ env ∘ Fin.tail v)) with h1 | h1 | h1
          · exact .inl h1
          · exact .inr ⟨h1, by nlinarith⟩
          · exfalso; nlinarith⟩
    · simp only [fSuccVec, BoundedFormula.realize_sup, BoundedFormula.realize_inf, hSucc,
        realize_fEqVec, hEqT, hMax, hMin, ihSucc, tupleIdx_succ, htail_u, htail_v,
        Function.comp_apply]
      exact ⟨fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> nlinarith,
        fun h ↦ by
          by_cases hwrap : (e.symm (env (u 0))).1 + 1 = N
          · have hmul : (e.symm (env (v 0))).1 + N * tupleIdx (e.symm ∘ env ∘ Fin.tail v) =
                N * (tupleIdx (e.symm ∘ env ∘ Fin.tail u) + 1) := by nlinarith
            have hv0_eq : (e.symm (env (v 0))).1 = 0 := by
              have hm := congrArg (· % N) hmul
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv0, Nat.mul_mod_right] at hm
              exact hm
            exact .inr ⟨⟨hwrap, hv0_eq⟩, Nat.mul_left_cancel hN (by omega)⟩
          · have hu1 : (e.symm (env (u 0))).1 + 1 < N := by omega
            have heq' : (e.symm (env (v 0))).1 + N * tupleIdx (e.symm ∘ env ∘ Fin.tail v) =
                ((e.symm (env (u 0))).1 + 1) + N * tupleIdx (e.symm ∘ env ∘ Fin.tail u) := by
              omega
            have hv0_eq : (e.symm (env (v 0))).1 = (e.symm (env (u 0))).1 + 1 := by
              have hm := congrArg (· % N) heq'
              rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt hv0, Nat.mod_eq_of_lt hu1] at hm
              exact hm
            exact .inl ⟨hv0_eq, (Nat.mul_left_cancel hN (by omega)).symm⟩⟩

/-- Every natural-number polynomial is strictly dominated by `n ^ D` on all `n ≥ 2`. -/
theorem exists_pow_gt_poly (P : Polynomial ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → P.eval n < n ^ D := by
  let S : ℕ := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i
  refine ⟨P.natDegree + S + 2, by omega, fun n hn ↦ ?_⟩
  have heval : P.eval n ≤ S * n ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h2 : S < 2 ^ (S + 2) := Nat.lt_trans (by omega : S < S + 2) Nat.lt_two_pow_self
  have hpow : 2 ^ (S + 2) ≤ n ^ (S + 2) := Nat.pow_le_pow_left hn _
  calc P.eval n ≤ S * n ^ P.natDegree := heval
    _ < n ^ (S + 2) * n ^ P.natDegree :=
      Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h2 hpow) (Nat.pow_pos (by omega))
    _ = n ^ (P.natDegree + S + 2) := by rw [← pow_add]; congr 1; omega

/-! ### 2. Small-Domain `ESO` Classification and Halting Uniqueness -/

/-- Constant-relation finite structure of size `sz` determined by `b : Fin m → Bool`. -/
@[expose] def mkSmallStruct {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m) (sz : ℕ)
    (b : Fin m → Bool) : FinRelStruct sig where
  size := sz
  rel P _ := b (eP P)

private lemma mkSmallStruct_eq_of_size_le_one {sig : RelSignature.{0}} {m : ℕ}
    (eP : sig.Pred ≃ Fin m) (S : FinRelStruct sig) (hsz : S.size ≤ 1) :
    ∃ b : Fin m → Bool,
      (S.size = 0 → ∀ r : Fin m, (h : sig.arity (eP.symm r) = 0) →
        b r = S.rel (eP.symm r) (fun i ↦ Fin.elim0 (h ▸ i))) ∧
      (∀ (h1 : S.size = 1) (r : Fin m), b r = S.rel (eP.symm r) (fun _ ↦ ⟨0, by omega⟩)) ∧
      S = mkSmallStruct eP S.size b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsz with h0 | h1
  · let b : Fin m → Bool := fun r ↦
      if h : sig.arity (eP.symm r) = 0 then S.rel (eP.symm r) (fun i ↦ Fin.elim0 (h ▸ i))
      else false
    refine ⟨b, fun _ r h ↦ by simp [b, h], fun h ↦ by omega, ?_⟩
    cases S with | mk sz rel =>
    dsimp only at h0; subst h0; congr 1; funext P t
    by_cases ha : sig.arity P = 0
    · simp only [b]
      have hP : sig.arity (eP.symm (eP P)) = 0 := by simpa using ha
      simp only [hP, dite_true]
      have hEq : eP.symm (eP P) = P := eP.symm_apply_apply P
      revert hP
      rw [hEq]
      intro hP; congr 1; funext i; exact Fin.elim0 (hP ▸ i)
    · exact Fin.elim0 (t ⟨0, Nat.pos_of_ne_zero ha⟩)
  · let b : Fin m → Bool := fun r ↦ S.rel (eP.symm r) (fun _ ↦ ⟨0, by omega⟩)
    refine ⟨b, fun h ↦ by omega, fun _ _ ↦ rfl, ?_⟩
    cases S with | mk sz rel =>
    dsimp only at h1; subst h1; congr 1; funext P t
    simp only [b]
    have hEq : eP.symm (eP P) = P := eP.symm_apply_apply P
    have hfin : ∀ a : ℕ, ∀ f g : Fin a → Fin 1, f = g :=
      fun _ _ _ ↦ funext fun i ↦ Fin.ext (by omega)
    rw [show rel (eP.symm (eP P)) (fun _ ↦ ⟨0, by omega⟩) = rel P t from by
      revert t; rw [hEq]; intro t; congr 1; exact hfin _ _ _]

/-- First-order (`0`-fresh-relation `ExistsSO`) sentence deciding `S.size ≤ 1 ∧ S ∈ K`. -/
noncomputable def esoSmallClass {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (K : Set (FinRelStruct sig)) [DecidablePred (· ∈ K)] : ExistsSO sig Empty :=
  let allB : List (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).toList
  let φ0 : FBF sig Fin.elim0 0 :=
    (∀' ⊥) ⊓ fBigOr ((allB.filter fun b ↦ mkSmallStruct eP 0 b ∈ K).map fun b ↦
      fBigAnd ((List.finRange m).filterMap fun r ↦
        if h : sig.arity (eP.symm r) = 0 then
          let atom : FBF sig Fin.elim0 0 := fPred (eP.symm r) (fun i ↦ Fin.elim0 (h ▸ i))
          some (if b r then atom else ∼ atom)
        else none))
  let φ1 : FBF sig Fin.elim0 0 :=
    (∃' (fEq 0 0)) ⊓ (∀' (∀' (fEq 0 1))) ⊓
      fBigOr ((allB.filter fun b ↦ mkSmallStruct eP 1 b ∈ K).map fun b ↦
        ∃' (fBigAnd ((List.finRange m).map fun r ↦
          let atom : FBF sig Fin.elim0 1 := fPred (eP.symm r) (fun _ ↦ 0)
          if b r then atom else ∼ atom)))
  ⟨0, Fin.elim0, φ0 ⊔ φ1⟩

/-- `esoSmallClass eP K` characterizes `S.size ≤ 1 ∧ S ∈ K` for all finite structures `S`. -/
theorem esoSmallClass_models_iff {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (K : Set (FinRelStruct sig)) [DecidablePred (· ∈ K)] (S : FinRelStruct sig) :
    (esoSmallClass eP K).Models S.toRelInstance ↔ S.size ≤ 1 ∧ S ∈ K := by
  rw [S.models_existsSO_iff]
  let Rs0 : ∀ i : Fin 0, Set (Fin (Fin.elim0 i) → Fin S.size) := fun i ↦ Fin.elim0 i
  refine Iff.trans (show (∃ Rs : ∀ i : Fin (esoSmallClass eP K).numFresh,
      Set (Fin ((esoSmallClass eP K).arities i) → Fin S.size),
        @BoundedFormula.Realize _ (Fin S.size)
          (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs) _ 0
          (esoSmallClass eP K).body Empty.elim Fin.elim0) ↔
      @BoundedFormula.Realize _ (Fin S.size)
        (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs0) _ 0
        (esoSmallClass eP K).body Empty.elim Fin.elim0 from
    ⟨fun ⟨Rs, h⟩ ↦ by rwa [show Rs = Rs0 from funext fun i ↦ Fin.elim0 i] at h,
     fun h ↦ ⟨Rs0, h⟩⟩) ?_
  dsimp only [esoSmallClass]
  let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs0
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_bot, BoundedFormula.realize_ex, realize_fEq, realize_fBigOr,
    List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨h0, ⟨_, ⟨b, hbK, rfl⟩, hmatch⟩⟩ | ⟨⟨⟨x₀, _⟩, h1⟩, ⟨_, ⟨b, hbK, rfl⟩, hmatch⟩⟩)
    · have hsz : S.size = 0 := by by_contra hne; exact h0 ⟨0, Nat.pos_of_ne_zero hne⟩
      refine ⟨by omega, ?_⟩
      have hEq : S = mkSmallStruct eP 0 b := by
        cases S with | mk sz rel =>
        dsimp only at hsz; subst hsz; congr 1; funext P t
        by_cases ha : sig.arity P = 0
        · rw [realize_fBigAnd] at hmatch
          have hP : sig.arity (eP.symm (eP P)) = 0 := by simpa using ha
          have hm := hmatch (if b (eP P) then fPred (eP.symm (eP P)) (fun i ↦ Fin.elim0 (hP ▸ i))
              else ∼ (fPred (eP.symm (eP P)) (fun i ↦ Fin.elim0 (hP ▸ i))))
            (List.mem_filterMap.mpr ⟨eP P, List.mem_finRange (eP P),
              by simp only [hP, ↓reduceDIte]⟩)
          have hEqP : eP.symm (eP P) = P := eP.symm_apply_apply P
          cases hbr : b (eP P) <;> simp only [hbr, Bool.false_eq_true, ↓reduceIte,
            BoundedFormula.realize_not, realize_fPred] at hm
          · exact Bool.eq_false_iff.mpr fun ht ↦ by
              revert hP hm; rw [hEqP]; intro hP hm
              exact hm (by convert ht)
          · revert hP hm; rw [hEqP]; intro hP hm; convert hm
        · exact Fin.elim0 (t ⟨0, Nat.pos_of_ne_zero ha⟩)
      rwa [hEq]
    · rw [BoundedFormula.realize_ex] at hmatch
      rcases hmatch with ⟨_, hmatch⟩
      have hsz : S.size = 1 := by
        have hpos : 0 < S.size := x₀.pos
        by_contra hne; have h2 : 1 < S.size := by omega
        have heq := h1 ⟨0, hpos⟩ ⟨1, h2⟩
        have h00 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
        have h11 : (1 : Fin 2) = Fin.last 1 := rfl
        rw [h00, h11, Fin.snoc_castSucc, Fin.snoc_last,
          show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] at heq
        have hv := congrArg Fin.val heq; simp at hv
      refine ⟨by omega, ?_⟩
      have hEq : S = mkSmallStruct eP 1 b := by
        cases S with | mk sz rel =>
        dsimp only at hsz; subst hsz; congr 1; funext P t
        rw [realize_fBigAnd] at hmatch
        have hm := hmatch _ (List.mem_map.mpr ⟨eP P, List.mem_finRange (eP P), rfl⟩)
        have hEqP : eP.symm (eP P) = P := eP.symm_apply_apply P
        cases hbr : b (eP P) <;> simp only [hbr, Bool.false_eq_true, ↓reduceIte,
          BoundedFormula.realize_not, realize_fPred] at hm
        · exact Bool.eq_false_iff.mpr fun ht ↦ by
            revert t ht hm; rw [hEqP]; intro t hm ht
            exact hm (by convert ht)
        · revert t hm; rw [hEqP]; intro t hm; convert hm
      rwa [hEq]
  · rintro ⟨hsz, hSK⟩
    obtain ⟨b, hb0, hb1, hEq⟩ := mkSmallStruct_eq_of_size_le_one eP S hsz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsz with h0 | h1
    · left; refine ⟨fun x ↦ absurd x.2 (by omega), ⟨_, ⟨b, h0 ▸ hEq ▸ hSK, rfl⟩, ?_⟩⟩
      rw [realize_fBigAnd]; intro φ hφ
      rcases List.mem_filterMap.mp hφ with ⟨r, _, hr⟩
      by_cases ha : sig.arity (eP.symm r) = 0
      · simp only [ha, ↓reduceDIte, Option.some.injEq] at hr; subst hr
        have hbr := hb0 h0 r ha
        cases hb : b r <;> simp only [Bool.false_eq_true, ↓reduceIte,
          BoundedFormula.realize_not, realize_fPred]
        · rw [hb] at hbr; intro ht
          have ht' : S.rel (eP.symm r) (fun i ↦ Fin.elim0 (ha ▸ i)) = true := by
            convert ht using 2; funext i; exact Fin.elim0 (ha ▸ i)
          rw [ht'] at hbr; cases hbr
        · rw [hb] at hbr; convert hbr.symm using 2; funext i; exact Fin.elim0 (ha ▸ i)
      · simp only [ha, ↓reduceDIte, reduceCtorEq] at hr
    · right
      refine ⟨⟨⟨⟨0, by omega⟩, trivial⟩, fun x y ↦ Fin.ext (by omega)⟩,
        ⟨_, ⟨b, h1 ▸ hEq ▸ hSK, rfl⟩, ?_⟩⟩
      rw [BoundedFormula.realize_ex]; refine ⟨⟨0, by omega⟩, ?_⟩
      rw [realize_fBigAnd]; intro φ hφ
      rcases List.mem_map.mp hφ with ⟨r, _, rfl⟩
      have hbr := hb1 h1 r
      cases hb : b r <;> simp only [Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.realize_not, realize_fPred]
      · rw [hb] at hbr; intro ht
        have ht' : S.rel (eP.symm r) (fun _ ↦ ⟨0, by omega⟩) = true := by
          convert ht using 2; funext i; exact Fin.ext (by omega)
        rw [ht'] at hbr; cases hbr
      · rw [hb] at hbr; convert hbr.symm using 2; funext i; exact Fin.ext (by omega)

/-- Any two halted iterates of a deterministic micro-machine from the same initial state are equal.
-/
theorem microCompiled_halt_unique {tm : Turing.FinTM2} (M : MicroCompiled tm)
    (init : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C)) {t₁ t₂ : ℕ}
    (h₁ : ((microStep M.prog)^[t₁] init).1 = none)
    (h₂ : ((microStep M.prog)^[t₂] init).1 = none) :
    (microStep M.prog)^[t₁] init = (microStep M.prog)^[t₂] init := by
  have hstay {a b : ℕ} (hab : a ≤ b) (ha : ((microStep M.prog)^[a] init).1 = none) :
      (microStep M.prog)^[b] init = (microStep M.prog)^[a] init := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm, Function.iterate_add_apply]
    rcases hr : (microStep M.prog)^[a] init with ⟨opc, v, S⟩
    rw [hr] at ha; dsimp only at ha; subst ha
    exact iterate_microStep_none M.prog v S d
  rcases le_total t₁ t₂ with h | h
  · exact (hstay h h₁).symm
  · exact hstay h h₂

/-! ### 3. Fagin Tableau Predicate Vocabulary and Sentence Construction -/

/-- Index type for the existential second-order predicates encoding a micro-machine tableau. -/
inductive FaginSym (m nK nPC nσ C : ℕ) : Type
  /-- Binary strict total order `<` on the domain. -/
  | lt
  /-- `(D + 1)`-ary placement of the unary prefix `1^n`. -/
  | unaryPos
  /-- `D`-ary singleton marking the `0` delimiter at position `n`. -/
  | delim
  /-- `(arity r + D)`-ary placement of predicate `r`'s truth-table block. -/
  | blockPos (r : Fin m)
  /-- `D`-ary singleton marking the last cell of the nondeterministic witness. -/
  | wEnd
  /-- `D`-ary control-state indicator at micro-step `t`. -/
  | ctrl (opc : Option (Fin nPC)) (v : Fin nσ)
  /-- `(D + (D + 1))`-ary stack-cell indicator at micro-step `t` and position `j`. -/
  | cell (k : Fin nK) (os : Option (Fin C))
deriving DecidableEq

/-- `Fintype` instance for `FaginSym`. -/
@[expose, instance_reducible]
def faginSymFintype (m nK nPC nσ C : ℕ) : Fintype (FaginSym m nK nPC nσ C) :=
  let T := Unit ⊕ Unit ⊕ Unit ⊕ Fin m ⊕ Unit ⊕ (Option (Fin nPC) × Fin nσ) ⊕
    (Fin nK × Option (Fin C))
  let toT : FaginSym m nK nPC nσ C → T
    | .lt => .inl ()
    | .unaryPos => .inr (.inl ())
    | .delim => .inr (.inr (.inl ()))
    | .blockPos r => .inr (.inr (.inr (.inl r)))
    | .wEnd => .inr (.inr (.inr (.inr (.inl ()))))
    | .ctrl opc v => .inr (.inr (.inr (.inr (.inr (.inl (opc, v))))))
    | .cell k os => .inr (.inr (.inr (.inr (.inr (.inr (k, os))))))
  let ofT : T → FaginSym m nK nPC nσ C
    | .inl () => .lt
    | .inr (.inl ()) => .unaryPos
    | .inr (.inr (.inl ())) => .delim
    | .inr (.inr (.inr (.inl r))) => .blockPos r
    | .inr (.inr (.inr (.inr (.inl ())))) => .wEnd
    | .inr (.inr (.inr (.inr (.inr (.inl (opc, v)))))) => .ctrl opc v
    | .inr (.inr (.inr (.inr (.inr (.inr (k, os)))))) => .cell k os
  Fintype.ofEquiv T ⟨ofT, toT, fun x ↦ by rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl,
    fun x ↦ by cases x <;> rfl⟩

/-- Arity of each Fagin tableau predicate symbol. -/
@[expose] def faginSymArity {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (D nK nPC nσ C : ℕ) : FaginSym m nK nPC nσ C → ℕ
  | .lt => 2
  | .unaryPos => D + 1
  | .delim => D
  | .blockPos r => sig.arity (eP.symm r) + D
  | .wEnd => D
  | .ctrl _ _ => D
  | .cell _ _ => D + (D + 1)

/-- Bundled compilation context for constructing Fagin's `ExistsSO` computation tableau from a
polynomial-time verifier over finite `sig`-structures. -/
structure FaginTableauCtx {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m) where
  /-- Witness-length polynomial bound. -/
  q : Polynomial ℕ
  /-- Original verifier predicate. -/
  V : FinRelStruct sig × List Bool → Bool
  /-- Compiled polynomial-time TM2 machine for the length-guarded verifier `V'`. -/
  Mtm : Turing.TM2ComputableInPolyTime
    (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)) encodeBool
    (fun p ↦ decide (p.2.length ≤ q.eval (encodeFinRelStruct eP p.1).length) && V p)
  /-- Uniform finite-stack micro-machine compiled from `Mtm.tm`. -/
  M : MicroCompiled Mtm.tm
  /-- Tuple dimension `D ≥ 1` bounding input length and micro-machine runtime by `n^D`. -/
  D : ℕ
  /-- Positivity of `D`. -/
  hD1 : 1 ≤ D
  /-- Polynomial dominance bounds for all domain sizes `n ≥ 2`. -/
  hD_bounds : ∀ n : ℕ, 2 ≤ n →
    encStructLen eP n + q.eval (encStructLen eP n) + 2 < n ^ D ∧
    M.maxDepth * Mtm.time.eval (encStructLen eP n + q.eval (encStructLen eP n)) + 1 < n ^ D

namespace FaginTableauCtx

variable {sig : RelSignature.{0}} {m : ℕ} {eP : sig.Pred ≃ Fin m} (ctx : FaginTableauCtx eP)

/-- Number of fresh existential predicates in the tableau vocabulary. -/
@[expose] def numF : ℕ :=
  let _ := faginSymFintype m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C
  Fintype.card (FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C)

/-- Enumeration of `FaginSym` as `Fin ctx.numF`. -/
@[expose] noncomputable def eSym :
    FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C ≃ Fin ctx.numF :=
  let _ := faginSymFintype m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C
  Fintype.equivFin _

/-- Arity profile of the existential tableau predicates. -/
@[expose] noncomputable def ar : Fin ctx.numF → ℕ :=
  fun i ↦ faginSymArity eP ctx.D ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C (ctx.eSym.symm i)

/-- Index of the strict order predicate `.lt`. -/
@[expose] noncomputable def pLT : Fin ctx.numF := ctx.eSym .lt

/-- The arity of `ctx.pLT` is `2`. -/
theorem hLT : ctx.ar ctx.pLT = 2 := by simp [ar, pLT, faginSymArity]

/-- Atomic formula referencing tableau symbol `s`. -/
@[expose] noncomputable def rS (s : FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C) {a : ℕ}
    (ha : faginSymArity eP ctx.D ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C s = a) {n : ℕ}
    (vs : Fin a → Fin n) : FBF sig ctx.ar n :=
  fFresh (ctx.eSym s) (by simp only [ar, ctx.eSym.symm_apply_apply]; exact ha) vs

/-- Contiguous slice `off, ..., off + a - 1` inside `Fin n`. -/
@[expose] def shift {n : ℕ} (off a : ℕ) (h : off + a ≤ n) : Fin a → Fin n :=
  fun i ↦ ⟨off + i.1, by omega⟩

/-- Unary-prefix placement atom. -/
@[expose] noncomputable def rUP {n : ℕ} (u : Fin n) (p : Fin ctx.D → Fin n) :
    FBF sig ctx.ar n := ctx.rS .unaryPos rfl (Fin.cons u p)

/-- Delimiter atom. -/
@[expose] noncomputable def rDel {n : ℕ} (p : Fin ctx.D → Fin n) : FBF sig ctx.ar n :=
  ctx.rS .delim rfl p

/-- Predicate block placement atom. -/
@[expose] noncomputable def rBP (r : Fin m) {n : ℕ}
    (u : Fin (sig.arity (eP.symm r)) → Fin n) (p : Fin ctx.D → Fin n) : FBF sig ctx.ar n :=
  ctx.rS (.blockPos r) rfl (fAppend u p)

/-- Witness-end atom. -/
@[expose] noncomputable def rWE {n : ℕ} (p : Fin ctx.D → Fin n) : FBF sig ctx.ar n :=
  ctx.rS .wEnd rfl p

/-- Control-state atom at time `t`. -/
@[expose] noncomputable def rCtrl (opc : Option (Fin ctx.M.nPC)) (v : Fin ctx.M.nσ) {n : ℕ}
    (t : Fin ctx.D → Fin n) : FBF sig ctx.ar n :=
  ctx.rS (.ctrl opc v) rfl t

/-- Stack-cell atom for stack `k`, symbol `os`, time `t`, position `j`. -/
@[expose] noncomputable def rCell (k : Fin ctx.M.nK) (os : Option (Fin ctx.M.C)) {n : ℕ}
    (t : Fin ctx.D → Fin n) (j : Fin (ctx.D + 1) → Fin n) : FBF sig ctx.ar n :=
  ctx.rS (.cell k os) rfl (fAppend t j)

/-- Input symbol encoding a tagged bit `b : Bool ⊕ Bool` in the uniform micro-alphabet. -/
@[expose] def symIn (b : Bool ⊕ Bool) : Fin ctx.M.C :=
  ctx.M.inSym (ctx.Mtm.inputAlphabet.symm b)

/-- Uniform index of the input stack `k₀`. -/
@[expose] def k0 : Fin ctx.M.nK := ctx.M.eK ctx.Mtm.tm.k₀

/-- Uniform index of the output stack `k₁`. -/
@[expose] def k1 : Fin ctx.M.nK := ctx.M.eK ctx.Mtm.tm.k₁

/-- Formula characterizing the last tape cell of the first `r` predicate blocks (or delimiter
for `r = 0`). -/
@[expose] noncomputable def prevEnd (r : ℕ) (hr : r ≤ m) {n : ℕ} (p : Fin ctx.D → Fin n) :
    FBF sig ctx.ar n :=
  match r with
  | 0 => ctx.rDel p
  | r' + 1 =>
    let rFin : Fin m := ⟨r', by omega⟩
    let a := sig.arity (eP.symm rFin)
    fExVec a (fMaxVec ctx.pLT ctx.hLT a (fun i ↦ Fin.natAdd n i) ⊓
      ctx.rBP rFin (fun i ↦ Fin.natAdd n i) (fun i ↦ Fin.castAdd a (p i)))

/-- Strict linear-order axiom. -/
@[expose] noncomputable def φOrd : FBF sig ctx.ar 0 := fStrictOrd ctx.pLT ctx.hLT

/-- Unary-prefix placement axioms. -/
@[expose] noncomputable def φUP : FBF sig ctx.ar 0 :=
  let D := ctx.D
  (∀' (fExVec D (ctx.rUP (Fin.castAdd D 0) (fun i ↦ Fin.natAdd 1 i)))) ⊓
  (fAllVec0 (1 + D + D) (ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega)) ⟹
    ctx.rUP ⟨0, by omega⟩ (shift (1 + D) D (by omega)) ⟹
    fEqVec D (shift 1 D (by omega)) (shift (1 + D) D (by omega)))) ⊓
  (fAllVec0 (1 + D) (fMin ctx.pLT ctx.hLT ⟨0, by omega⟩ ⟹
    (ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega)) ⟹
      fMinVec ctx.pLT ctx.hLT D (shift 1 D (by omega))) ⊓
    (fMinVec ctx.pLT ctx.hLT D (shift 1 D (by omega)) ⟹
      ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega))))) ⊓
  (fAllVec0 (2 + D + D) (fSucc ctx.pLT ctx.hLT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟹
    ctx.rUP ⟨0, by omega⟩ (shift 2 D (by omega)) ⟹
    (ctx.rUP ⟨1, by omega⟩ (shift (2 + D) D (by omega)) ⟹
      fSuccVec ctx.pLT ctx.hLT D (shift 2 D (by omega)) (shift (2 + D) D (by omega))) ⊓
    (fSuccVec ctx.pLT ctx.hLT D (shift 2 D (by omega)) (shift (2 + D) D (by omega)) ⟹
      ctx.rUP ⟨1, by omega⟩ (shift (2 + D) D (by omega)))))

/-- Delimiter placement axioms. -/
@[expose] noncomputable def φDel : FBF sig ctx.ar 0 :=
  let D := ctx.D
  (fExVec0 D (ctx.rDel (fun i ↦ i))) ⊓
  (fAllVec0 (D + D) (ctx.rDel (shift 0 D (by omega)) ⟹ ctx.rDel (shift D D (by omega)) ⟹
    fEqVec D (shift 0 D (by omega)) (shift D D (by omega)))) ⊓
  (fAllVec0 (1 + D + D) (fMax ctx.pLT ctx.hLT ⟨0, by omega⟩ ⟹
    ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega)) ⟹
    (ctx.rDel (shift (1 + D) D (by omega)) ⟹
      fSuccVec ctx.pLT ctx.hLT D (shift 1 D (by omega)) (shift (1 + D) D (by omega))) ⊓
    (fSuccVec ctx.pLT ctx.hLT D (shift 1 D (by omega)) (shift (1 + D) D (by omega)) ⟹
      ctx.rDel (shift (1 + D) D (by omega)))))

/-- Predicate block placement axioms. -/
@[expose] noncomputable def φBlocks : FBF sig ctx.ar 0 :=
  let D := ctx.D
  fBigAnd ((List.finRange m).map fun r ↦
    let a := sig.arity (eP.symm r)
    (fAllVec0 a (fExVec D (ctx.rBP r (fun i ↦ Fin.castAdd D i) (fun i ↦ Fin.natAdd a i)))) ⊓
    (fAllVec0 (a + D + D) (ctx.rBP r (shift 0 a (by omega)) (shift a D (by omega)) ⟹
      ctx.rBP r (shift 0 a (by omega)) (shift (a + D) D (by omega)) ⟹
      fEqVec D (shift a D (by omega)) (shift (a + D) D (by omega)))) ⊓
    (fAllVec0 (a + D + D) (fMinVec ctx.pLT ctx.hLT a (shift 0 a (by omega)) ⟹
      ctx.prevEnd r.1 (le_of_lt r.2) (shift a D (by omega)) ⟹
      (ctx.rBP r (shift 0 a (by omega)) (shift (a + D) D (by omega)) ⟹
        fSuccVec ctx.pLT ctx.hLT D (shift a D (by omega)) (shift (a + D) D (by omega))) ⊓
      (fSuccVec ctx.pLT ctx.hLT D (shift a D (by omega)) (shift (a + D) D (by omega)) ⟹
        ctx.rBP r (shift 0 a (by omega)) (shift (a + D) D (by omega))))) ⊓
    (fAllVec0 (a + a + D + D)
      (fSuccVec ctx.pLT ctx.hLT a (shift 0 a (by omega)) (shift a a (by omega)) ⟹
      ctx.rBP r (shift 0 a (by omega)) (shift (a + a) D (by omega)) ⟹
      (ctx.rBP r (shift a a (by omega)) (shift (a + a + D) D (by omega)) ⟹
        fSuccVec ctx.pLT ctx.hLT D (shift (a + a) D (by omega)) (shift (a + a + D) D (by omega))) ⊓
      (fSuccVec ctx.pLT ctx.hLT D (shift (a + a) D (by omega)) (shift (a + a + D) D (by omega)) ⟹
        ctx.rBP r (shift a a (by omega)) (shift (a + a + D) D (by omega))))))

/-- Witness-end placement axioms. -/
@[expose] noncomputable def φWE : FBF sig ctx.ar 0 :=
  let D := ctx.D
  (fExVec0 D (ctx.rWE (fun i ↦ i))) ⊓
  (fAllVec0 (D + D) (ctx.rWE (shift 0 D (by omega)) ⟹ ctx.rWE (shift D D (by omega)) ⟹
    fEqVec D (shift 0 D (by omega)) (shift D D (by omega)))) ⊓
  (fAllVec0 (D + D) (ctx.prevEnd m le_rfl (shift 0 D (by omega)) ⟹
    ctx.rWE (shift D D (by omega)) ⟹
    (fEqVec D (shift 0 D (by omega)) (shift D D (by omega)) ⊔
      fLtVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) (shift D D (by omega))))) ⊓
  (fAllVec0 D (ctx.rWE (fun i ↦ i) ⟹ ∼ (fMaxVec ctx.pLT ctx.hLT D (fun i ↦ i))))

/-- Tableau functionality axioms (unique control state and stack-cell symbol). -/
@[expose] noncomputable def φFunc : FBF sig ctx.ar 0 :=
  let D := ctx.D
  let allCtrl : List (Option (Fin ctx.M.nPC) × Fin ctx.M.nσ) := Finset.univ.toList
  let allSym : List (Option (Fin ctx.M.C)) := Finset.univ.toList
  (fAllVec0 D (fBigOr (allCtrl.map fun cv ↦ ctx.rCtrl cv.1 cv.2 (fun i ↦ i)))) ⊓
  (fAllVec0 D (fBigAnd (allCtrl.flatMap fun cv₁ ↦
    (allCtrl.filter (· ≠ cv₁)).map fun cv₂ ↦
      ∼ (ctx.rCtrl cv₁.1 cv₁.2 (fun i ↦ i) ⊓ ctx.rCtrl cv₂.1 cv₂.2 (fun i ↦ i))))) ⊓
  fBigAnd ((List.finRange ctx.M.nK).map fun k ↦
    (fAllVec0 (D + (D + 1)) (fBigOr (allSym.map fun os ↦
      ctx.rCell k os (shift 0 D (by omega)) (shift D (D + 1) (by omega))))) ⊓
    (fAllVec0 (D + (D + 1)) (fBigAnd (allSym.flatMap fun os₁ ↦
      (allSym.filter (· ≠ os₁)).map fun os₂ ↦
        ∼ (ctx.rCell k os₁ (shift 0 D (by omega)) (shift D (D + 1) (by omega)) ⊓
           ctx.rCell k os₂ (shift 0 D (by omega)) (shift D (D + 1) (by omega)))))))

/-- Initial-row axioms at `t = 0`. -/
@[expose] noncomputable def φInit : FBF sig ctx.ar 0 :=
  let D := ctx.D
  (fAllVec0 D (fMinVec ctx.pLT ctx.hLT D (fun i ↦ i) ⟹
    ctx.rCtrl (some ctx.M.pcMain) ctx.M.vInit (fun i ↦ i))) ⊓
  fBigAnd ((List.finRange ctx.M.nK).map fun k ↦
    if k = ctx.k0 then
      fAllVec0 (D + (D + 1)) (fMinVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) ⟹
        let tV := shift 0 D (by omega)
        let jV := shift D (D + 1) (by omega)
        let pV : Fin D → Fin (D + (D + 1)) := fun i ↦ jV i.castSucc
        let jHi : Fin (D + (D + 1)) := jV (Fin.last D)
        (∼ (fMin ctx.pLT ctx.hLT jHi) ⟹ ctx.rCell k none tV jV) ⊓
        (fMin ctx.pLT ctx.hLT jHi ⟹
          (∀' (ctx.rUP (Fin.last _) (fun i ↦ (pV i).castSucc) ⟹
            ctx.rCell k (some (ctx.symIn (.inl true))) (fun i ↦ (tV i).castSucc)
              (fun i ↦ (jV i).castSucc))) ⊓
          (ctx.rDel pV ⟹ ctx.rCell k (some (ctx.symIn (.inl false))) tV jV) ⊓
          fBigAnd ((List.finRange m).map fun r ↦
            let a := sig.arity (eP.symm r)
            fAllVec a (ctx.rBP r (fun i ↦ Fin.natAdd _ i) (fun i ↦ Fin.castAdd a (pV i)) ⟹
              (fPred (eP.symm r) (fun i ↦ Fin.natAdd _ i) ⟹
                ctx.rCell k (some (ctx.symIn (.inl true))) (fun i ↦ Fin.castAdd a (tV i))
                  (fun i ↦ Fin.castAdd a (jV i))) ⊓
              (∼ (fPred (eP.symm r) (fun i ↦ Fin.natAdd _ i)) ⟹
                ctx.rCell k (some (ctx.symIn (.inl false))) (fun i ↦ Fin.castAdd a (tV i))
                  (fun i ↦ Fin.castAdd a (jV i))))) ⊓
          fAllVec (D + D) (ctx.prevEnd m le_rfl (fun i ↦ Fin.natAdd _ (Fin.castAdd D i)) ⟹
            ctx.rWE (fun i ↦ Fin.natAdd _ (Fin.natAdd D i)) ⟹
            fLtVec ctx.pLT ctx.hLT D (fun i ↦ Fin.natAdd _ (Fin.castAdd D i))
              (fun i ↦ Fin.castAdd (D + D) (pV i)) ⟹
            (fEqVec D (fun i ↦ Fin.castAdd (D + D) (pV i))
                (fun i ↦ Fin.natAdd _ (Fin.natAdd D i)) ⊔
              fLtVec ctx.pLT ctx.hLT D (fun i ↦ Fin.castAdd (D + D) (pV i))
                (fun i ↦ Fin.natAdd _ (Fin.natAdd D i))) ⟹
            (ctx.rCell k (some (ctx.symIn (.inr false))) (fun i ↦ Fin.castAdd (D + D) (tV i))
                (fun i ↦ Fin.castAdd (D + D) (jV i)) ⊔
              ctx.rCell k (some (ctx.symIn (.inr true))) (fun i ↦ Fin.castAdd (D + D) (tV i))
                (fun i ↦ Fin.castAdd (D + D) (jV i)))) ⊓
          fAllVec D (ctx.rWE (fun i ↦ Fin.natAdd _ i) ⟹
            fLtVec ctx.pLT ctx.hLT D (fun i ↦ Fin.natAdd _ i) (fun i ↦ Fin.castAdd D (pV i)) ⟹
            ctx.rCell k none (fun i ↦ Fin.castAdd D (tV i)) (fun i ↦ Fin.castAdd D (jV i)))))
    else
      fAllVec0 (D + (D + 1)) (fMinVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) ⟹
        ctx.rCell k none (shift 0 D (by omega)) (shift D (D + 1) (by omega))))

/-- Single micro-step transition axioms from row `t` to row `t + 1`. -/
@[expose] noncomputable def φStep : FBF sig ctx.ar 0 :=
  let D := ctx.D
  let allCtrl : List (Option (Fin ctx.M.nPC) × Fin ctx.M.nσ) := Finset.univ.toList
  let allSym : List (Option (Fin ctx.M.C)) := Finset.univ.toList
  fAllVec0 (D + D) (fSuccVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) (shift D D (by omega)) ⟹
    let t1 := shift 0 D (by omega)
    let t2 := shift D D (by omega)
    fBigAnd (allCtrl.map fun cv ↦
      match cv.1 with
      | none => ctx.rCtrl none cv.2 t1 ⟹ ctx.rCtrl none cv.2 t2
      | some pc =>
        match ctx.M.prog pc with
        | .peek k _ _ | .pop k _ _ =>
          fAllVec (D + 1) (fMinVec ctx.pLT ctx.hLT (D + 1) (fun i ↦ Fin.natAdd _ i) ⟹
            fBigAnd (allSym.map fun hSym ↦
              let nxt := microStepCtrl ctx.M.prog (some pc) cv.2 hSym
              ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
                ctx.rCell k hSym (fun i ↦ Fin.castAdd (D + 1) (t1 i)) (fun i ↦ Fin.natAdd _ i) ⟹
                ctx.rCtrl nxt.1 nxt.2 (fun i ↦ Fin.castAdd (D + 1) (t2 i))))
        | _ =>
          let nxt := microStepCtrl ctx.M.prog (some pc) cv.2 none
          ctx.rCtrl (some pc) cv.2 t1 ⟹ ctx.rCtrl nxt.1 nxt.2 t2) ⊓
    fBigAnd (allCtrl.map fun cv ↦
      fBigAnd ((List.finRange ctx.M.nK).map fun k ↦
        let copyStk : FBF sig ctx.ar (D + D) :=
          fAllVec (D + 1) (fBigAnd (allSym.map fun os ↦
            ctx.rCtrl cv.1 cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
              ctx.rCell k os (fun i ↦ Fin.castAdd (D + 1) (t1 i)) (fun i ↦ Fin.natAdd _ i) ⟹
              ctx.rCell k os (fun i ↦ Fin.castAdd (D + 1) (t2 i)) (fun i ↦ Fin.natAdd _ i)))
        match cv.1 with
        | none => copyStk
        | some pc =>
          match ctx.M.prog pc with
          | .push k' f _ =>
            if k' = k then
              (fAllVec (D + 1) (fMinVec ctx.pLT ctx.hLT (D + 1) (fun i ↦ Fin.natAdd _ i) ⟹
                ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
                ctx.rCell k (some (f cv.2)) (fun i ↦ Fin.castAdd (D + 1) (t2 i))
                  (fun i ↦ Fin.natAdd _ i))) ⊓
              (fAllVec ((D + 1) + (D + 1)) (
                let j1 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                  fun i ↦ Fin.natAdd (D + D) (Fin.castAdd (D + 1) i)
                let j2 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                  fun i ↦ Fin.natAdd (D + D) (Fin.natAdd (D + 1) i)
                fSuccVec ctx.pLT ctx.hLT (D + 1) j1 j2 ⟹
                ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd _ (t1 i)) ⟹
                fBigAnd (allSym.map fun os ↦
                  ctx.rCell k os (fun i ↦ Fin.castAdd _ (t1 i)) j1 ⟹
                  ctx.rCell k os (fun i ↦ Fin.castAdd _ (t2 i)) j2)))
            else copyStk
          | .pop k' _ _ =>
            if k' = k then
              (fAllVec ((D + 1) + (D + 1)) (
                let j1 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                  fun i ↦ Fin.natAdd (D + D) (Fin.castAdd (D + 1) i)
                let j2 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                  fun i ↦ Fin.natAdd (D + D) (Fin.natAdd (D + 1) i)
                fSuccVec ctx.pLT ctx.hLT (D + 1) j1 j2 ⟹
                ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd _ (t1 i)) ⟹
                fBigAnd (allSym.map fun os ↦
                  ctx.rCell k os (fun i ↦ Fin.castAdd _ (t1 i)) j2 ⟹
                  ctx.rCell k os (fun i ↦ Fin.castAdd _ (t2 i)) j1))) ⊓
              (fAllVec (D + 1) (fMaxVec ctx.pLT ctx.hLT (D + 1) (fun i ↦ Fin.natAdd _ i) ⟹
                ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
                ctx.rCell k none (fun i ↦ Fin.castAdd (D + 1) (t2 i)) (fun i ↦ Fin.natAdd _ i)))
            else copyStk
          | _ => copyStk)))

/-- Final-row acceptance axiom at `t = n^D - 1`. -/
@[expose] noncomputable def φAcc : FBF sig ctx.ar 0 :=
  let _ := Classical.propDecidable
  let D := ctx.D
  fAllVec0 (D + (D + 1)) (fMaxVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) ⟹
    fMinVec ctx.pLT ctx.hLT (D + 1) (shift D (D + 1) (by omega)) ⟹
    fBigOr ((List.finRange ctx.M.nσ).map fun v ↦ ctx.rCtrl none v (shift 0 D (by omega))) ⊓
    fBigOr (((List.finRange ctx.M.C).filter fun c ↦
      decide (ctx.M.ev ctx.Mtm.tm.k₁ c = some (ctx.Mtm.outputAlphabet.symm true))).map fun c ↦
      ctx.rCell ctx.k1 (some c) (shift 0 D (by omega)) (shift D (D + 1) (by omega))))

/-- Complete existential second-order computation tableau sentence for `ctx`. -/
@[expose] noncomputable def esoSentence : ExistsSO sig Empty :=
  ⟨ctx.numF, ctx.ar,
    ctx.φOrd ⊓ ctx.φUP ⊓ ctx.φDel ⊓ ctx.φBlocks ⊓ ctx.φWE ⊓ ctx.φFunc ⊓ ctx.φInit ⊓ ctx.φStep ⊓
      ctx.φAcc⟩

/-- Arity lookup on `ctx.eSym s` recovers `faginSymArity`. -/
theorem ar_eSym (s : FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C) :
    ctx.ar (ctx.eSym s) = faginSymArity eP ctx.D ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C s := by
  simp only [ar, ctx.eSym.symm_apply_apply]

/-- Pointwise evaluation of `shift`. -/
theorem shift_apply {n : ℕ} (off a : ℕ) (h : off + a ≤ n) (i : Fin a) :
    shift off a h i = ⟨off + i.1, by omega⟩ := rfl

/-- Definitional unfolding of `k0`. -/
theorem k0_def : ctx.k0 = ctx.M.eK ctx.Mtm.tm.k₀ := rfl

/-- Definitional unfolding of `symIn`. -/
theorem symIn_def (b : Bool ⊕ Bool) : ctx.symIn b = ctx.M.inSym (ctx.Mtm.inputAlphabet.symm b) :=
  rfl

/-- Base case of `prevEnd`. -/
theorem prevEnd_zero (hr : 0 ≤ m) {n : ℕ} (p : Fin ctx.D → Fin n) :
    ctx.prevEnd 0 hr p = ctx.rDel p := rfl

/-- Successor case of `prevEnd`. -/
theorem prevEnd_succ (r' : ℕ) (hr : r' + 1 ≤ m) {n : ℕ} (p : Fin ctx.D → Fin n) :
    ctx.prevEnd (r' + 1) hr p =
      let rFin : Fin m := ⟨r', by omega⟩
      let a := sig.arity (eP.symm rFin)
      fExVec a (fMaxVec ctx.pLT ctx.hLT a (fun i ↦ Fin.natAdd n i) ⊓
        ctx.rBP rFin (fun i ↦ Fin.natAdd n i) (fun i ↦ Fin.castAdd a (p i))) := rfl

/-- Definitional unfolding of `esoSentence`. -/
theorem esoSentence_def :
    ctx.esoSentence =
      ⟨ctx.numF, ctx.ar,
        ctx.φOrd ⊓ ctx.φUP ⊓ ctx.φDel ⊓ ctx.φBlocks ⊓ ctx.φWE ⊓ ctx.φFunc ⊓ ctx.φInit ⊓ ctx.φStep ⊓
          ctx.φAcc⟩ := rfl

/-- Definitional unfolding of `φOrd`. -/
theorem φOrd_def : ctx.φOrd = fStrictOrd ctx.pLT ctx.hLT := rfl

/-- Definitional unfolding of `φUP`. -/
theorem φUP_def :
    ctx.φUP =
      let D := ctx.D
      (∀' (fExVec D (ctx.rUP (Fin.castAdd D 0) (fun i ↦ Fin.natAdd 1 i)))) ⊓
      (fAllVec0 (1 + D + D) (ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega)) ⟹
        ctx.rUP ⟨0, by omega⟩ (shift (1 + D) D (by omega)) ⟹
        fEqVec D (shift 1 D (by omega)) (shift (1 + D) D (by omega)))) ⊓
      (fAllVec0 (1 + D) (fMin ctx.pLT ctx.hLT ⟨0, by omega⟩ ⟹
        (ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega)) ⟹
          fMinVec ctx.pLT ctx.hLT D (shift 1 D (by omega))) ⊓
        (fMinVec ctx.pLT ctx.hLT D (shift 1 D (by omega)) ⟹
          ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega))))) ⊓
      (fAllVec0 (2 + D + D) (fSucc ctx.pLT ctx.hLT ⟨0, by omega⟩ ⟨1, by omega⟩ ⟹
        ctx.rUP ⟨0, by omega⟩ (shift 2 D (by omega)) ⟹
        (ctx.rUP ⟨1, by omega⟩ (shift (2 + D) D (by omega)) ⟹
          fSuccVec ctx.pLT ctx.hLT D (shift 2 D (by omega)) (shift (2 + D) D (by omega))) ⊓
        (fSuccVec ctx.pLT ctx.hLT D (shift 2 D (by omega)) (shift (2 + D) D (by omega)) ⟹
          ctx.rUP ⟨1, by omega⟩ (shift (2 + D) D (by omega))))) := rfl

/-- Definitional unfolding of `φDel`. -/
theorem φDel_def :
    ctx.φDel =
      let D := ctx.D
      (fExVec0 D (ctx.rDel (fun i ↦ i))) ⊓
      (fAllVec0 (D + D) (ctx.rDel (shift 0 D (by omega)) ⟹ ctx.rDel (shift D D (by omega)) ⟹
        fEqVec D (shift 0 D (by omega)) (shift D D (by omega)))) ⊓
      (fAllVec0 (1 + D + D) (fMax ctx.pLT ctx.hLT ⟨0, by omega⟩ ⟹
        ctx.rUP ⟨0, by omega⟩ (shift 1 D (by omega)) ⟹
        (ctx.rDel (shift (1 + D) D (by omega)) ⟹
          fSuccVec ctx.pLT ctx.hLT D (shift 1 D (by omega)) (shift (1 + D) D (by omega))) ⊓
        (fSuccVec ctx.pLT ctx.hLT D (shift 1 D (by omega)) (shift (1 + D) D (by omega)) ⟹
          ctx.rDel (shift (1 + D) D (by omega))))) := rfl

/-- Definitional unfolding of `φBlocks`. -/
theorem φBlocks_def :
    ctx.φBlocks =
      let D := ctx.D
      fBigAnd ((List.finRange m).map fun r ↦
        let a := sig.arity (eP.symm r)
        (fAllVec0 a (fExVec D (ctx.rBP r (fun i ↦ Fin.castAdd D i) (fun i ↦ Fin.natAdd a i)))) ⊓
        (fAllVec0 (a + D + D) (ctx.rBP r (shift 0 a (by omega)) (shift a D (by omega)) ⟹
          ctx.rBP r (shift 0 a (by omega)) (shift (a + D) D (by omega)) ⟹
          fEqVec D (shift a D (by omega)) (shift (a + D) D (by omega)))) ⊓
        (fAllVec0 (a + D + D) (fMinVec ctx.pLT ctx.hLT a (shift 0 a (by omega)) ⟹
          ctx.prevEnd r.1 (le_of_lt r.2) (shift a D (by omega)) ⟹
          (ctx.rBP r (shift 0 a (by omega)) (shift (a + D) D (by omega)) ⟹
            fSuccVec ctx.pLT ctx.hLT D (shift a D (by omega)) (shift (a + D) D (by omega))) ⊓
          (fSuccVec ctx.pLT ctx.hLT D (shift a D (by omega)) (shift (a + D) D (by omega)) ⟹
            ctx.rBP r (shift 0 a (by omega)) (shift (a + D) D (by omega))))) ⊓
        (fAllVec0 (a + a + D + D)
          (fSuccVec ctx.pLT ctx.hLT a (shift 0 a (by omega)) (shift a a (by omega)) ⟹
          ctx.rBP r (shift 0 a (by omega)) (shift (a + a) D (by omega)) ⟹
          (ctx.rBP r (shift a a (by omega)) (shift (a + a + D) D (by omega)) ⟹
            fSuccVec ctx.pLT ctx.hLT D (shift (a + a) D (by omega))
              (shift (a + a + D) D (by omega))) ⊓
          (fSuccVec ctx.pLT ctx.hLT D (shift (a + a) D (by omega))
              (shift (a + a + D) D (by omega)) ⟹
            ctx.rBP r (shift a a (by omega)) (shift (a + a + D) D (by omega)))))) := rfl

/-- Definitional unfolding of `φWE`. -/
theorem φWE_def :
    ctx.φWE =
      let D := ctx.D
      (fExVec0 D (ctx.rWE (fun i ↦ i))) ⊓
      (fAllVec0 (D + D) (ctx.rWE (shift 0 D (by omega)) ⟹ ctx.rWE (shift D D (by omega)) ⟹
        fEqVec D (shift 0 D (by omega)) (shift D D (by omega)))) ⊓
      (fAllVec0 (D + D) (ctx.prevEnd m le_rfl (shift 0 D (by omega)) ⟹
        ctx.rWE (shift D D (by omega)) ⟹
        (fEqVec D (shift 0 D (by omega)) (shift D D (by omega)) ⊔
          fLtVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) (shift D D (by omega))))) ⊓
      (fAllVec0 D (ctx.rWE (fun i ↦ i) ⟹ ∼ (fMaxVec ctx.pLT ctx.hLT D (fun i ↦ i)))) := rfl

/-- Definitional unfolding of `φFunc`. -/
theorem φFunc_def :
    ctx.φFunc =
      let D := ctx.D
      let allCtrl : List (Option (Fin ctx.M.nPC) × Fin ctx.M.nσ) := Finset.univ.toList
      let allSym : List (Option (Fin ctx.M.C)) := Finset.univ.toList
      (fAllVec0 D (fBigOr (allCtrl.map fun cv ↦ ctx.rCtrl cv.1 cv.2 (fun i ↦ i)))) ⊓
      (fAllVec0 D (fBigAnd (allCtrl.flatMap fun cv₁ ↦
        (allCtrl.filter (· ≠ cv₁)).map fun cv₂ ↦
          ∼ (ctx.rCtrl cv₁.1 cv₁.2 (fun i ↦ i) ⊓ ctx.rCtrl cv₂.1 cv₂.2 (fun i ↦ i))))) ⊓
      fBigAnd ((List.finRange ctx.M.nK).map fun k ↦
        (fAllVec0 (D + (D + 1)) (fBigOr (allSym.map fun os ↦
          ctx.rCell k os (shift 0 D (by omega)) (shift D (D + 1) (by omega))))) ⊓
        (fAllVec0 (D + (D + 1)) (fBigAnd (allSym.flatMap fun os₁ ↦
          (allSym.filter (· ≠ os₁)).map fun os₂ ↦
            ∼ (ctx.rCell k os₁ (shift 0 D (by omega)) (shift D (D + 1) (by omega)) ⊓
               ctx.rCell k os₂ (shift 0 D (by omega)) (shift D (D + 1) (by omega))))))) := rfl

/-- Definitional unfolding of `φInit`. -/
theorem φInit_def :
    ctx.φInit =
      let D := ctx.D
      (fAllVec0 D (fMinVec ctx.pLT ctx.hLT D (fun i ↦ i) ⟹
        ctx.rCtrl (some ctx.M.pcMain) ctx.M.vInit (fun i ↦ i))) ⊓
      fBigAnd ((List.finRange ctx.M.nK).map fun k ↦
        if k = ctx.k0 then
          fAllVec0 (D + (D + 1)) (fMinVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) ⟹
            let tV := shift 0 D (by omega)
            let jV := shift D (D + 1) (by omega)
            let pV : Fin D → Fin (D + (D + 1)) := fun i ↦ jV i.castSucc
            let jHi : Fin (D + (D + 1)) := jV (Fin.last D)
            (∼ (fMin ctx.pLT ctx.hLT jHi) ⟹ ctx.rCell k none tV jV) ⊓
            (fMin ctx.pLT ctx.hLT jHi ⟹
              (∀' (ctx.rUP (Fin.last _) (fun i ↦ (pV i).castSucc) ⟹
                ctx.rCell k (some (ctx.symIn (.inl true))) (fun i ↦ (tV i).castSucc)
                  (fun i ↦ (jV i).castSucc))) ⊓
              (ctx.rDel pV ⟹ ctx.rCell k (some (ctx.symIn (.inl false))) tV jV) ⊓
              fBigAnd ((List.finRange m).map fun r ↦
                let a := sig.arity (eP.symm r)
                fAllVec a (ctx.rBP r (fun i ↦ Fin.natAdd _ i) (fun i ↦ Fin.castAdd a (pV i)) ⟹
                  (fPred (eP.symm r) (fun i ↦ Fin.natAdd _ i) ⟹
                    ctx.rCell k (some (ctx.symIn (.inl true))) (fun i ↦ Fin.castAdd a (tV i))
                      (fun i ↦ Fin.castAdd a (jV i))) ⊓
                  (∼ (fPred (eP.symm r) (fun i ↦ Fin.natAdd _ i)) ⟹
                    ctx.rCell k (some (ctx.symIn (.inl false))) (fun i ↦ Fin.castAdd a (tV i))
                      (fun i ↦ Fin.castAdd a (jV i))))) ⊓
              fAllVec (D + D) (ctx.prevEnd m le_rfl (fun i ↦ Fin.natAdd _ (Fin.castAdd D i)) ⟹
                ctx.rWE (fun i ↦ Fin.natAdd _ (Fin.natAdd D i)) ⟹
                fLtVec ctx.pLT ctx.hLT D (fun i ↦ Fin.natAdd _ (Fin.castAdd D i))
                  (fun i ↦ Fin.castAdd (D + D) (pV i)) ⟹
                (fEqVec D (fun i ↦ Fin.castAdd (D + D) (pV i))
                    (fun i ↦ Fin.natAdd _ (Fin.natAdd D i)) ⊔
                  fLtVec ctx.pLT ctx.hLT D (fun i ↦ Fin.castAdd (D + D) (pV i))
                    (fun i ↦ Fin.natAdd _ (Fin.natAdd D i))) ⟹
                (ctx.rCell k (some (ctx.symIn (.inr false))) (fun i ↦ Fin.castAdd (D + D) (tV i))
                    (fun i ↦ Fin.castAdd (D + D) (jV i)) ⊔
                  ctx.rCell k (some (ctx.symIn (.inr true))) (fun i ↦ Fin.castAdd (D + D) (tV i))
                    (fun i ↦ Fin.castAdd (D + D) (jV i)))) ⊓
              fAllVec D (ctx.rWE (fun i ↦ Fin.natAdd _ i) ⟹
                fLtVec ctx.pLT ctx.hLT D (fun i ↦ Fin.natAdd _ i)
                  (fun i ↦ Fin.castAdd D (pV i)) ⟹
                ctx.rCell k none (fun i ↦ Fin.castAdd D (tV i)) (fun i ↦ Fin.castAdd D (jV i)))))
        else
          fAllVec0 (D + (D + 1)) (fMinVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) ⟹
            ctx.rCell k none (shift 0 D (by omega)) (shift D (D + 1) (by omega)))) := rfl

/-- Definitional unfolding of `φStep`. -/
theorem φStep_def :
    ctx.φStep =
      let D := ctx.D
      let allCtrl : List (Option (Fin ctx.M.nPC) × Fin ctx.M.nσ) := Finset.univ.toList
      let allSym : List (Option (Fin ctx.M.C)) := Finset.univ.toList
      fAllVec0 (D + D) (fSuccVec ctx.pLT ctx.hLT D (shift 0 D (by omega))
        (shift D D (by omega)) ⟹
        let t1 := shift 0 D (by omega)
        let t2 := shift D D (by omega)
        fBigAnd (allCtrl.map fun cv ↦
          match cv.1 with
          | none => ctx.rCtrl none cv.2 t1 ⟹ ctx.rCtrl none cv.2 t2
          | some pc =>
            match ctx.M.prog pc with
            | .peek k _ _ | .pop k _ _ =>
              fAllVec (D + 1) (fMinVec ctx.pLT ctx.hLT (D + 1) (fun i ↦ Fin.natAdd _ i) ⟹
                fBigAnd (allSym.map fun hSym ↦
                  let nxt := microStepCtrl ctx.M.prog (some pc) cv.2 hSym
                  ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
                    ctx.rCell k hSym (fun i ↦ Fin.castAdd (D + 1) (t1 i))
                      (fun i ↦ Fin.natAdd _ i) ⟹
                    ctx.rCtrl nxt.1 nxt.2 (fun i ↦ Fin.castAdd (D + 1) (t2 i))))
            | _ =>
              let nxt := microStepCtrl ctx.M.prog (some pc) cv.2 none
              ctx.rCtrl (some pc) cv.2 t1 ⟹ ctx.rCtrl nxt.1 nxt.2 t2) ⊓
        fBigAnd (allCtrl.map fun cv ↦
          fBigAnd ((List.finRange ctx.M.nK).map fun k ↦
            let copyStk : FBF sig ctx.ar (D + D) :=
              fAllVec (D + 1) (fBigAnd (allSym.map fun os ↦
                ctx.rCtrl cv.1 cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
                  ctx.rCell k os (fun i ↦ Fin.castAdd (D + 1) (t1 i)) (fun i ↦ Fin.natAdd _ i) ⟹
                  ctx.rCell k os (fun i ↦ Fin.castAdd (D + 1) (t2 i)) (fun i ↦ Fin.natAdd _ i)))
            match cv.1 with
            | none => copyStk
            | some pc =>
              match ctx.M.prog pc with
              | .push k' f _ =>
                if k' = k then
                  (fAllVec (D + 1) (fMinVec ctx.pLT ctx.hLT (D + 1) (fun i ↦ Fin.natAdd _ i) ⟹
                    ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
                    ctx.rCell k (some (f cv.2)) (fun i ↦ Fin.castAdd (D + 1) (t2 i))
                      (fun i ↦ Fin.natAdd _ i))) ⊓
                  (fAllVec ((D + 1) + (D + 1)) (
                    let j1 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                      fun i ↦ Fin.natAdd (D + D) (Fin.castAdd (D + 1) i)
                    let j2 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                      fun i ↦ Fin.natAdd (D + D) (Fin.natAdd (D + 1) i)
                    fSuccVec ctx.pLT ctx.hLT (D + 1) j1 j2 ⟹
                    ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd _ (t1 i)) ⟹
                    fBigAnd (allSym.map fun os ↦
                      ctx.rCell k os (fun i ↦ Fin.castAdd _ (t1 i)) j1 ⟹
                      ctx.rCell k os (fun i ↦ Fin.castAdd _ (t2 i)) j2)))
                else copyStk
              | .pop k' _ _ =>
                if k' = k then
                  (fAllVec ((D + 1) + (D + 1)) (
                    let j1 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                      fun i ↦ Fin.natAdd (D + D) (Fin.castAdd (D + 1) i)
                    let j2 : Fin (D + 1) → Fin ((D + D) + ((D + 1) + (D + 1))) :=
                      fun i ↦ Fin.natAdd (D + D) (Fin.natAdd (D + 1) i)
                    fSuccVec ctx.pLT ctx.hLT (D + 1) j1 j2 ⟹
                    ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd _ (t1 i)) ⟹
                    fBigAnd (allSym.map fun os ↦
                      ctx.rCell k os (fun i ↦ Fin.castAdd _ (t1 i)) j2 ⟹
                      ctx.rCell k os (fun i ↦ Fin.castAdd _ (t2 i)) j1))) ⊓
                  (fAllVec (D + 1) (fMaxVec ctx.pLT ctx.hLT (D + 1) (fun i ↦ Fin.natAdd _ i) ⟹
                    ctx.rCtrl (some pc) cv.2 (fun i ↦ Fin.castAdd (D + 1) (t1 i)) ⟹
                    ctx.rCell k none (fun i ↦ Fin.castAdd (D + 1) (t2 i))
                      (fun i ↦ Fin.natAdd _ i)))
                else copyStk
              | _ => copyStk))) := rfl

/-- Definitional unfolding of `φAcc`. -/
theorem φAcc_def :
    ctx.φAcc =
      let _ := Classical.propDecidable
      let D := ctx.D
      fAllVec0 (D + (D + 1)) (fMaxVec ctx.pLT ctx.hLT D (shift 0 D (by omega)) ⟹
        fMinVec ctx.pLT ctx.hLT (D + 1) (shift D (D + 1) (by omega)) ⟹
        fBigOr ((List.finRange ctx.M.nσ).map fun v ↦ ctx.rCtrl none v (shift 0 D (by omega))) ⊓
        fBigOr (((List.finRange ctx.M.C).filter fun c ↦
          decide (ctx.M.ev ctx.Mtm.tm.k₁ c = some (ctx.Mtm.outputAlphabet.symm true))).map fun c ↦
          ctx.rCell ctx.k1 (some c) (shift 0 D (by omega)) (shift D (D + 1) (by omega)))) := rfl

end FaginTableauCtx

end Logic.LindstromFaginJankov
