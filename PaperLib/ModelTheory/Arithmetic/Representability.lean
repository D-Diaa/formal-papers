module

public import Mathlib.Computability.RE
public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.ModelTheory.Order
public import PaperLib.ModelTheory.Syntax.BoundedOperations

import Mathlib.Tactic.FinCases

/-!
# First-Order Arithmetic and $\Sigma_1$-Representability of R.E. Predicates

This module defines the first-order language `PaperLib.FirstOrder.Language.arithmetic` of ordered
semiring arithmetic `(0, 1, +, *, ≤)`, equips `ℕ` with its standard structure, defines the class
`IsOrderSigma1` of bounded-universal existential arithmetic formulas, and proves Gödel's
$\Sigma_1$-representability theorem for every recursively enumerable predicate (`REPred`) on `ℕ`
under standard Lean axioms.

## Main definitions

* `PaperLib.FirstOrder.semiringFunc`, `PaperLib.FirstOrder.Language.semiring`,
  `PaperLib.FirstOrder.Language.arithmetic`: function symbols `0, 1, +, *` and the ordered
  first-order arithmetic language `semiring.sum Language.order`.
* `PaperLib.FirstOrder.Arithmetic.IsOrderSigma1`: inductive class of $\Sigma_1$ formulas of
  `Language.arithmetic` built from atomic and negated-atomic formulas via `⊓`, `⊔`, `∃'`, and
  bounded universal quantification `∀ x, x + 1 ≤ t → φ`.
* `PaperLib.FirstOrder.Arithmetic.pairFormula`, `PaperLib.FirstOrder.Arithmetic.betaFormula`:
  explicit $\Sigma_1$ formulas representing `Nat.pair` and Gödel's `Nat.beta` function in `ℕ`.

## Main results

* `PaperLib.FirstOrder.Arithmetic.realize_pairFormula_iff`,
  `PaperLib.FirstOrder.Arithmetic.realize_betaFormula_iff`: exact realization equivalences for
  `pairFormula` and `betaFormula` on `ℕ`.
* `PaperLib.FirstOrder.Arithmetic.exists_isOrderSigma1_of_natPartrec`: every `Nat.Partrec` partial
  function has a $\Sigma_1$-definable graph in `(ℕ, 0, 1, +, *, ≤)`.
* `PaperLib.FirstOrder.Arithmetic.exists_isOrderSigma1_of_rePred`: every `REPred` predicate on `ℕ`
  is represented by a unary `IsOrderSigma1` formula of `Language.arithmetic`.

## References

* K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*,
  Monatsh. Math. Phys. **38** (1931), 173–198.
* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press, 2001, §3.3.
* A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge Univ. Press,
  2000, Theorem 1.4.5.
-/

public section

universe u

namespace PaperLib.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure

/-- Function symbols of semiring arithmetic: `0`, `1`, `+`, and `*`. -/
inductive semiringFunc : ℕ → Type
  /-- The nullary constant symbol `0`. -/
  | zero : semiringFunc 0
  /-- The nullary constant symbol `1`. -/
  | one : semiringFunc 0
  /-- The binary addition symbol `+`. -/
  | add : semiringFunc 2
  /-- The binary multiplication symbol `*`. -/
  | mul : semiringFunc 2
  deriving DecidableEq

namespace Language

/-- Purely algebraic semiring language `{0, 1, +, *}`. -/
@[expose]
def semiring : _root_.FirstOrder.Language.{0, 0} :=
  { Functions := semiringFunc, Relations := fun _ ↦ Empty }

/-- First-order language of ordered semiring arithmetic `{0, 1, +, *, ≤}` defined as
`semiring.sum FirstOrder.Language.order`. -/
@[expose]
def arithmetic : _root_.FirstOrder.Language.{0, 0} :=
  semiring.sum _root_.FirstOrder.Language.order

/-- `Language.arithmetic` carries the order relation `≤` via `Sum.inr orderRel.le`. -/
instance instIsOrderedArithmetic : IsOrdered arithmetic :=
  ⟨Sum.inr orderRel.le⟩

/-- Zero term `0` in `Language.arithmetic.Term α`. -/
instance instZeroArithmeticTerm {α : Type*} : Zero (arithmetic.Term α) :=
  ⟨Constants.term (Sum.inl semiringFunc.zero)⟩

/-- Unit term `1` in `Language.arithmetic.Term α`. -/
instance instOneArithmeticTerm {α : Type*} : One (arithmetic.Term α) :=
  ⟨Constants.term (Sum.inl semiringFunc.one)⟩

/-- Addition `t₁ + t₂` on `Language.arithmetic.Term α`. -/
instance instAddArithmeticTerm {α : Type*} : Add (arithmetic.Term α) :=
  ⟨Functions.apply₂ (Sum.inl semiringFunc.add)⟩

/-- Multiplication `t₁ * t₂` on `Language.arithmetic.Term α`. -/
instance instMulArithmeticTerm {α : Type*} : Mul (arithmetic.Term α) :=
  ⟨Functions.apply₂ (Sum.inl semiringFunc.mul)⟩

/-- Standard `Language.arithmetic`-structure on `ℕ` interpreting `0, 1, +, *, ≤` as standard
natural-number arithmetic. -/
instance instStructureArithmeticNat : arithmetic.Structure ℕ where
  funMap {_}
    | .inl .zero, _ => 0
    | .inl .one, _ => 1
    | .inl .add, xs => xs 0 + xs 1
    | .inl .mul, xs => xs 0 * xs 1
    | .inr e, _ => e.elim
  RelMap {_}
    | .inl e, _ => e.elim
    | .inr .le, xs => xs 0 ≤ xs 1

end Language

namespace Arithmetic

@[simp]
theorem realize_zero {α : Type*} (v : α → ℕ) :
    (0 : Language.arithmetic.Term α).realize v = 0 := rfl

@[simp]
theorem realize_one {α : Type*} (v : α → ℕ) :
    (1 : Language.arithmetic.Term α).realize v = 1 := rfl

@[simp]
theorem realize_add {α : Type*} (t₁ t₂ : Language.arithmetic.Term α) (v : α → ℕ) :
    (t₁ + t₂).realize v = t₁.realize v + t₂.realize v := rfl

@[simp]
theorem realize_mul {α : Type*} (t₁ t₂ : Language.arithmetic.Term α) (v : α → ℕ) :
    (t₁ * t₂).realize v = t₁.realize v * t₂.realize v := rfl

@[simp]
theorem relMap_leSymb (xs : Fin 2 → ℕ) :
    RelMap (leSymb : Language.arithmetic.Relations 2) xs ↔ xs 0 ≤ xs 1 := Iff.rfl

@[simp]
theorem realize_le {α : Type*} {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin k))
    (v : α → ℕ) (xs : Fin k → ℕ) :
    (t₁.le t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := Iff.rfl

/-- Inductive class of $\Sigma_1$ formulas in `Language.arithmetic`: generated from falsum,
atomic and negated-atomic equalities and inequalities via conjunction, disjunction, existential
quantification, and bounded universal quantification `∀ x, x + 1 ≤ t → φ`. -/
inductive IsOrderSigma1 {α : Type u} :
    ∀ {k : ℕ}, Language.arithmetic.BoundedFormula α k → Prop
  /-- Falsum `⊥` is $\Sigma_1$. -/
  | falsum {k : ℕ} : IsOrderSigma1 (⊥ : Language.arithmetic.BoundedFormula α k)
  /-- Verum `⊤` is $\Sigma_1$. -/
  | top {k : ℕ} : IsOrderSigma1 (⊤ : Language.arithmetic.BoundedFormula α k)
  /-- Atomic equality `t₁ = t₂` is $\Sigma_1$. -/
  | equal {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin k)) :
      IsOrderSigma1 (t₁.bdEqual t₂)
  /-- Atomic inequality `t₁ ≤ t₂` is $\Sigma_1$. -/
  | le {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin k)) :
      IsOrderSigma1 (t₁.le t₂)
  /-- Conjunction preserves `IsOrderSigma1`. -/
  | inf {k : ℕ} {φ₁ φ₂ : Language.arithmetic.BoundedFormula α k} :
      IsOrderSigma1 φ₁ → IsOrderSigma1 φ₂ → IsOrderSigma1 (φ₁ ⊓ φ₂)
  /-- Disjunction preserves `IsOrderSigma1`. -/
  | sup {k : ℕ} {φ₁ φ₂ : Language.arithmetic.BoundedFormula α k} :
      IsOrderSigma1 φ₁ → IsOrderSigma1 φ₂ → IsOrderSigma1 (φ₁ ⊔ φ₂)
  /-- Unbounded existential quantification preserves `IsOrderSigma1`. -/
  | ex {k : ℕ} {φ : Language.arithmetic.BoundedFormula α (k + 1)} :
      IsOrderSigma1 φ → IsOrderSigma1 (∃' φ)
  /-- Bounded universal quantification `∀ x, x + 1 ≤ t↑ → φ` preserves `IsOrderSigma1`. -/
  | ballLt {k : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin k))
      {φ : Language.arithmetic.BoundedFormula α (k + 1)} :
      IsOrderSigma1 φ →
      IsOrderSigma1
        (∀' (Term.le ((Term.var (Sum.inr (Fin.last k)) :
            Language.arithmetic.Term (α ⊕ Fin (k + 1))) + 1)
          (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ))

private abbrev bv {k : ℕ} (i : Fin k) : Language.arithmetic.Term (Empty ⊕ Fin k) :=
  Term.var (Sum.inr i)

private lemma substBound_le {α : Type u} {m n : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin m))
    (σ : Fin m → Language.arithmetic.Term (α ⊕ Fin n)) :
    BoundedFormula.substBound (t₁.le t₂) σ =
      (t₁.subst (Sum.elim (fun a ↦ .var (.inl a)) σ)).le
        (t₂.subst (Sum.elim (fun a ↦ .var (.inl a)) σ)) := by
  apply congrArg (BoundedFormula.rel leSymb)
  ext i; fin_cases i <;> rfl

private theorem isOrderSigma1_substBound {α : Type u} {m n : ℕ}
    {φ : Language.arithmetic.BoundedFormula α m} (hφ : IsOrderSigma1 φ)
    (σ : Fin m → Language.arithmetic.Term (α ⊕ Fin n)) :
    IsOrderSigma1 (BoundedFormula.substBound φ σ) := by
  induction hφ generalizing n with
  | falsum => exact .falsum
  | top =>
    change IsOrderSigma1 (∼⊥)
    exact .top
  | equal t₁ t₂ => exact .equal _ _
  | le t₁ t₂ =>
    rw [substBound_le]
    exact .le _ _
  | inf _ _ ih₁ ih₂ => exact .inf (ih₁ σ) (ih₂ σ)
  | sup _ _ ih₁ ih₂ => exact .sup (ih₁ σ) (ih₂ σ)
  | ex _ ih => exact .ex (ih (BoundedFormula.liftBoundSubst σ))
  | @ballLt k t ψ _ ih =>
    have hterm :
        (t.relabel (Sum.map id Fin.castSucc)).subst
          (Sum.elim (fun a ↦ .var (.inl a)) (BoundedFormula.liftBoundSubst σ)) =
        (t.subst (Sum.elim (fun a ↦ .var (.inl a)) σ)).relabel (Sum.map id Fin.castSucc) := by
      induction t with
      | var x =>
        rcases x with a | i
        · rfl
        · dsimp only [Term.relabel, Sum.map_inr, Term.subst, Sum.elim_inr]
          rw [BoundedFormula.liftBoundSubst_castSucc]
      | func f ts iht =>
        simp only [Term.relabel, Term.subst, iht]
    have hvar :
        ((Term.var (Sum.inr (Fin.last k)) :
            Language.arithmetic.Term (α ⊕ Fin (k + 1))) + 1).subst
          (Sum.elim (fun a ↦ .var (.inl a)) (BoundedFormula.liftBoundSubst σ)) =
        (Term.var (Sum.inr (Fin.last n)) :
          Language.arithmetic.Term (α ⊕ Fin (n + 1))) + 1 := by
      have hlast : BoundedFormula.liftBoundSubst σ (Fin.last k) =
          Term.var (Sum.inr (Fin.last n)) := BoundedFormula.liftBoundSubst_last σ
      have hadd : (((Term.var (Sum.inr (Fin.last k)) :
          Language.arithmetic.Term (α ⊕ Fin (k + 1))) + 1).subst
            (Sum.elim (fun a ↦ .var (.inl a)) (BoundedFormula.liftBoundSubst σ))) =
          BoundedFormula.liftBoundSubst σ (Fin.last k) + 1 := by
        change Term.func (L := Language.arithmetic) (Sum.inl semiringFunc.add) _ =
          Term.func (L := Language.arithmetic) (Sum.inl semiringFunc.add) _
        congr 1; ext i; fin_cases i
        · rfl
        · change Term.func (L := Language.arithmetic) (Sum.inl semiringFunc.one) _ =
            Term.func (L := Language.arithmetic) (Sum.inl semiringFunc.one) _
          exact congrArg _ (Subsingleton.elim _ _)
      rw [hadd, hlast]
    rw [BoundedFormula.substBound_all, BoundedFormula.substBound_imp, substBound_le, hvar, hterm]
    exact .ballLt _ (ih (BoundedFormula.liftBoundSubst σ))

/-- Explicit quantifier-free `Language.arithmetic` formula in `![a, b, q]` defining
`Nat.pair a b = q`. -/
def pairFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  (Term.le (bv 0 + 1) (bv 1) ⊓ (bv 2).bdEqual (bv 1 * bv 1 + bv 0)) ⊔
    (Term.le (bv 1) (bv 0) ⊓ (bv 2).bdEqual (bv 0 * bv 0 + bv 0 + bv 1))

private theorem isOrderSigma1_pairFormula : IsOrderSigma1 pairFormula :=
  .sup (.inf (.le _ _) (.equal _ _)) (.inf (.le _ _) (.equal _ _))

/-- Over `ℕ`, `pairFormula` holds at `![a, b, q]` if and only if `Nat.pair a b = q`. -/
theorem realize_pairFormula_iff (a b q : ℕ) :
    pairFormula.Realize Empty.elim ![a, b, q] ↔ Nat.pair a b = q := by
  dsimp only [pairFormula, bv]
  simp only [_root_.FirstOrder.Language.BoundedFormula.realize_sup,
    _root_.FirstOrder.Language.BoundedFormula.realize_inf,
    _root_.FirstOrder.Language.BoundedFormula.realize_bdEqual, realize_le, realize_add,
    realize_mul, realize_one, Term.realize_var, Sum.elim_inr]
  change (a + 1 ≤ b ∧ q = b * b + a) ∨ (b ≤ a ∧ q = a * a + a + b) ↔ Nat.pair a b = q
  rw [Nat.pair]
  split_ifs with h
  · omega
  · omega

/-- Explicit $\Sigma_1$ `Language.arithmetic` formula in `![c, i, r]` defining Gödel's
`Nat.beta c i = r`. -/
def betaFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' ∃' ∃'
    (BoundedFormula.substBound pairFormula ![bv 3, bv 4, bv 0] ⊓
      (bv 3).bdEqual (bv 5 * ((bv 1 + 1) * bv 4 + 1) + bv 2) ⊓
      Term.le (bv 2 + 1) ((bv 1 + 1) * bv 4 + 1))

private theorem isOrderSigma1_betaFormula : IsOrderSigma1 betaFormula :=
  .ex (.ex (.ex (.inf (.inf (isOrderSigma1_substBound isOrderSigma1_pairFormula _)
    (.equal _ _)) (.le _ _))))

/-- Over `ℕ`, `betaFormula` holds at `![c, i, r]` if and only if `Nat.beta c i = r`. -/
theorem realize_betaFormula_iff (c i r : ℕ) :
    betaFormula.Realize Empty.elim ![c, i, r] ↔ Nat.beta c i = r := by
  dsimp only [betaFormula, bv]
  simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
    _root_.FirstOrder.Language.BoundedFormula.realize_inf, BoundedFormula.realize_substBound,
    _root_.FirstOrder.Language.BoundedFormula.realize_bdEqual, realize_le, realize_add,
    realize_mul, realize_one, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨u1, u2, q, ⟨hpair, hdiv⟩, hrem⟩
    have hp : (fun j : Fin 3 ↦ (![Term.var (Sum.inr 3), Term.var (Sum.inr 4),
        Term.var (Sum.inr 0)] j : Language.arithmetic.Term (Empty ⊕ Fin 6)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![c, i, r] u1) u2) q))) =
        ![u1, u2, c] := by
      ext j; fin_cases j <;> rfl
    rw [hp, realize_pairFormula_iff] at hpair
    change u1 = q * ((i + 1) * u2 + 1) + r at hdiv
    change r + 1 ≤ (i + 1) * u2 + 1 at hrem
    rw [Nat.beta, ← hpair, Nat.unpair_pair, hdiv]
    have hlt : r < (i + 1) * u2 + 1 := hrem
    rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · intro hbeta
    let u1 := c.unpair.1
    let u2 := c.unpair.2
    let d := (i + 1) * u2 + 1
    refine ⟨u1, u2, u1 / d, ⟨?_, ?_⟩, ?_⟩
    · have hp : (fun j : Fin 3 ↦ (![Term.var (Sum.inr 3), Term.var (Sum.inr 4),
          Term.var (Sum.inr 0)] j : Language.arithmetic.Term (Empty ⊕ Fin 6)).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![c, i, r] u1) u2) (u1 / d)))) =
          ![u1, u2, c] := by
        ext j; fin_cases j <;> rfl
      rw [hp, realize_pairFormula_iff]
      exact Nat.pair_unpair c
    · change u1 = (u1 / d) * d + r
      have hr : r = u1 % d := hbeta.symm
      rw [hr, Nat.mul_comm (u1 / d) d]
      exact (Nat.div_add_mod u1 d).symm
    · change r + 1 ≤ d
      have hr : r = u1 % d := hbeta.symm
      rw [hr]
      exact Nat.mod_lt u1 (Nat.succ_pos _)

private lemma sumElim_snoc_castSucc {k : ℕ} (xs : Fin k → ℕ) (a : ℕ)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim Empty.elim (Fin.snoc xs a)) =
      t.realize (Sum.elim Empty.elim xs) := by
  rw [Term.realize_relabel]
  congr 1
  ext x
  rcases x with e | j
  · exact e.elim
  · exact @Fin.snoc_castSucc k (fun _ ↦ ℕ) a xs j

private lemma realize_ballLt {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (xs : Fin k → ℕ) :
    (∀' (Term.le (bv (Fin.last k) + 1)
      (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ)).Realize Empty.elim xs ↔
      ∀ a < t.realize (Sum.elim Empty.elim xs), φ.Realize Empty.elim (Fin.snoc xs a) := by
  dsimp only [bv]
  simp only [_root_.FirstOrder.Language.BoundedFormula.realize_all,
    _root_.FirstOrder.Language.BoundedFormula.realize_imp, realize_le, realize_add, realize_one,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, sumElim_snoc_castSucc, Nat.succ_le_iff]

private lemma mem_prec_iff_seq (f g : ℕ →. ℕ) (a n y : ℕ) :
    y ∈ (Nat.rec (f a) (fun k IH ↦ do let i ← IH; g (Nat.pair a (Nat.pair k i))) n : Part ℕ) ↔
      ∃ seq : List ℕ, seq.length = n + 1 ∧
        seq[0]? = some (seq.getD 0 0) ∧
        seq.getD 0 0 ∈ f a ∧
        (∀ k < n, seq.getD (k + 1) 0 ∈ g (Nat.pair a (Nat.pair k (seq.getD k 0)))) ∧
        seq.getD n 0 = y := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro hy
      exact ⟨[y], rfl, rfl, hy, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, rfl⟩
    · rintro ⟨seq, _, _, h0, _, hlast⟩
      rwa [← hlast]
  | succ m ih =>
    change y ∈ (Part.bind (Nat.rec (f a) _ m) fun i ↦ g (Nat.pair a (Nat.pair m i))) ↔ _
    rw [Part.mem_bind_iff]
    constructor
    · rintro ⟨prev, hprev, hy⟩
      obtain ⟨seq, hlen, _, h0, hstep, hlast⟩ := (ih prev).mp hprev
      let seq' := seq ++ [y]
      have hget_old : ∀ j ≤ m, seq'.getD j 0 = seq.getD j 0 := fun j hj ↦ by
        have hlt : j < seq.length := by omega
        simp [seq', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hget_new : seq'.getD (m + 1) 0 = y := by
        simp [seq', List.getD_eq_getElem?_getD, hlen]
      refine ⟨seq', by simp [seq', hlen], ?_, ?_, ?_, hget_new⟩
      · have hpos : 0 < seq.length := by omega
        simp [seq', List.getD_eq_getElem?_getD, hpos]
      · rwa [hget_old 0 (Nat.zero_le m)]
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | hkm
        · rw [hget_old (k + 1) hlt, hget_old k (Nat.le_of_lt hlt)]
          exact hstep k hlt
        · rw [hkm, hget_new, hget_old m le_rfl, hlast]
          exact hy
    · rintro ⟨seq, hlen, _, h0, hstep, hlast⟩
      let seq₀ := seq.take (m + 1)
      have hget₀ : ∀ j ≤ m, seq₀.getD j 0 = seq.getD j 0 := fun j hj ↦ by
        have h1 : j < m + 1 := Nat.lt_succ_of_le hj
        have h2 : j < seq.length := by omega
        simp [seq₀, List.getD_eq_getElem?_getD, h1, h2]
      refine ⟨seq.getD m 0, (ih (seq.getD m 0)).mpr ⟨seq₀, by simp [seq₀, hlen], ?_, ?_, ?_,
        hget₀ m le_rfl⟩, ?_⟩
      · have hpos : 0 < seq₀.length := by simp [seq₀, hlen]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]
      · rwa [hget₀ 0 (Nat.zero_le m)]
      · intro k hk
        rw [hget₀ (k + 1) hk, hget₀ k (Nat.le_of_lt hk)]
        exact hstep k (Nat.lt_succ_of_lt hk)
      · rw [← hlast]
        exact hstep m (Nat.lt_succ_self m)

/-- Every partial recursive function `f : ℕ →. ℕ` (`Nat.Partrec f`) has a $\Sigma_1$-definable
graph in `(ℕ, 0, 1, +, *, ≤)`. -/
theorem exists_isOrderSigma1_of_natPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2, IsOrderSigma1 φ ∧
      ∀ x y : ℕ, φ.Realize Empty.elim ![x, y] ↔ y ∈ f x := by
  induction hf with
  | zero =>
    refine ⟨(bv 1).bdEqual 0, .equal _ _, fun x y ↦ ?_⟩
    simp [_root_.FirstOrder.Language.BoundedFormula.realize_bdEqual, pure, PFun.pure,
      Part.mem_some_iff]
  | succ =>
    refine ⟨(bv 1).bdEqual (bv 0 + 1), .equal _ _, fun x y ↦ ?_⟩
    simp [_root_.FirstOrder.Language.BoundedFormula.realize_bdEqual]
  | left =>
    refine ⟨∃' (BoundedFormula.substBound pairFormula ![bv 1, bv 2, bv 0]),
      .ex (isOrderSigma1_substBound isOrderSigma1_pairFormula _), fun x y ↦ ?_⟩
    simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
      BoundedFormula.realize_substBound, PFun.coe_val, Part.mem_some_iff]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨x.unpair.2, ?_⟩⟩
    · have hp : (fun i : Fin 3 ↦ (![bv 1, bv 2, bv 0] i :
          Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim Empty.elim (Fin.snoc ![x, y] b))) = ![y, b, x] := by
        ext i; fin_cases i <;> rfl
      rw [hp, realize_pairFormula_iff] at hb
      rw [← hb, Nat.unpair_pair]
    · have hp : (fun i : Fin 3 ↦ (![bv 1, bv 2, bv 0] i :
          Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim Empty.elim (Fin.snoc ![x, y] x.unpair.2))) = ![y, x.unpair.2, x] := by
        ext i; fin_cases i <;> rfl
      rw [hp, realize_pairFormula_iff, h, Nat.pair_unpair]
  | right =>
    refine ⟨∃' (BoundedFormula.substBound pairFormula ![bv 2, bv 1, bv 0]),
      .ex (isOrderSigma1_substBound isOrderSigma1_pairFormula _), fun x y ↦ ?_⟩
    simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
      BoundedFormula.realize_substBound, PFun.coe_val, Part.mem_some_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨x.unpair.1, ?_⟩⟩
    · have hp : (fun i : Fin 3 ↦ (![bv 2, bv 1, bv 0] i :
          Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim Empty.elim (Fin.snoc ![x, y] a))) = ![a, y, x] := by
        ext i; fin_cases i <;> rfl
      rw [hp, realize_pairFormula_iff] at ha
      rw [← ha, Nat.unpair_pair]
    · have hp : (fun i : Fin 3 ↦ (![bv 2, bv 1, bv 0] i :
          Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim Empty.elim (Fin.snoc ![x, y] x.unpair.1))) = ![x.unpair.1, y, x] := by
        ext i; fin_cases i <;> rfl
      rw [hp, realize_pairFormula_iff, h, Nat.pair_unpair]
  | pair _ _ ihf ihg =>
    obtain ⟨φf, hSigf, hφf⟩ := ihf
    obtain ⟨φg, hSigg, hφg⟩ := ihg
    refine ⟨∃' ∃' (BoundedFormula.substBound φf ![bv 0, bv 2] ⊓
        BoundedFormula.substBound φg ![bv 0, bv 3] ⊓
        BoundedFormula.substBound pairFormula ![bv 2, bv 3, bv 1]),
      .ex (.ex (.inf (.inf (isOrderSigma1_substBound hSigf _) (isOrderSigma1_substBound hSigg _))
        (isOrderSigma1_substBound isOrderSigma1_pairFormula _))), fun x y ↦ ?_⟩
    simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
      _root_.FirstOrder.Language.BoundedFormula.realize_inf, BoundedFormula.realize_substBound,
      Seq.seq, Functor.map, Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨yf, yg, ⟨hf1, hg1⟩, hp1⟩
      have ef : (fun i : Fin 2 ↦ (![bv 0, bv 2] i :
          Language.arithmetic.Term (Empty ⊕ Fin 4)).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![x, y] yf) yg))) = ![x, yf] := by
        ext i; fin_cases i <;> rfl
      have eg : (fun i : Fin 2 ↦ (![bv 0, bv 3] i :
          Language.arithmetic.Term (Empty ⊕ Fin 4)).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![x, y] yf) yg))) = ![x, yg] := by
        ext i; fin_cases i <;> rfl
      have ep : (fun i : Fin 3 ↦ (![bv 2, bv 3, bv 1] i :
          Language.arithmetic.Term (Empty ⊕ Fin 4)).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![x, y] yf) yg))) = ![yf, yg, y] := by
        ext i; fin_cases i <;> rfl
      rw [ef, hφf] at hf1
      rw [eg, hφg] at hg1
      rw [ep, realize_pairFormula_iff] at hp1
      exact ⟨Nat.pair yf, ⟨yf, hf1, rfl⟩, yg, hg1, hp1⟩
    · rintro ⟨_, ⟨yf, hf1, rfl⟩, yg, hg1, rfl⟩
      refine ⟨yf, yg, ⟨?_, ?_⟩, ?_⟩
      · have ef : (fun i : Fin 2 ↦ (![bv 0, bv 2] i :
            Language.arithmetic.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![x, Nat.pair yf yg] yf) yg))) = ![x, yf] := by
          ext i; fin_cases i <;> rfl
        rwa [ef, hφf]
      · have eg : (fun i : Fin 2 ↦ (![bv 0, bv 3] i :
            Language.arithmetic.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![x, Nat.pair yf yg] yf) yg))) = ![x, yg] := by
          ext i; fin_cases i <;> rfl
        rwa [eg, hφg]
      · have ep : (fun i : Fin 3 ↦ (![bv 2, bv 3, bv 1] i :
            Language.arithmetic.Term (Empty ⊕ Fin 4)).realize
            (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![x, Nat.pair yf yg] yf) yg))) =
            ![yf, yg, Nat.pair yf yg] := by
          ext i; fin_cases i <;> rfl
        rw [ep, realize_pairFormula_iff]
  | @comp f' g' _ _ ihf ihg =>
    obtain ⟨φf, hSigf, hφf⟩ := ihf
    obtain ⟨φg, hSigg, hφg⟩ := ihg
    refine ⟨∃' (BoundedFormula.substBound φg ![bv 0, bv 2] ⊓
        BoundedFormula.substBound φf ![bv 2, bv 1]),
      .ex (.inf (isOrderSigma1_substBound hSigg _) (isOrderSigma1_substBound hSigf _)),
      fun x y ↦ ?_⟩
    erw [Part.mem_bind_iff]
    simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
      _root_.FirstOrder.Language.BoundedFormula.realize_inf, BoundedFormula.realize_substBound]
    refine exists_congr fun z ↦ and_congr ?_ ?_
    · have eg : (fun i : Fin 2 ↦ (![bv 0, bv 2] i :
          Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim Empty.elim (Fin.snoc ![x, y] z))) = ![x, z] := by
        ext i; fin_cases i <;> rfl
      rw [eg, hφg]
    · have ef : (fun i : Fin 2 ↦ (![bv 2, bv 1] i :
          Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim Empty.elim (Fin.snoc ![x, y] z))) = ![z, y] := by
        ext i; fin_cases i <;> rfl
      rw [ef, hφf]
  | prec _ _ ihf ihg =>
    obtain ⟨φf, hSigf, hφf⟩ := ihf
    obtain ⟨φg, hSigg, hφg⟩ := ihg
    let initF : Language.arithmetic.BoundedFormula Empty 5 :=
      ∃' (BoundedFormula.substBound φf ![bv 2, bv 5] ⊓
        BoundedFormula.substBound betaFormula ![bv 4, 0, bv 5])
    let stepBody : Language.arithmetic.BoundedFormula Empty 6 :=
      ∃' ∃' ∃' ∃'
        (BoundedFormula.substBound betaFormula ![bv 4, bv 5, bv 6] ⊓
          BoundedFormula.substBound betaFormula
            ![bv 4, (bv 5 : Language.arithmetic.Term (Empty ⊕ Fin 10)) + 1, bv 7] ⊓
          BoundedFormula.substBound pairFormula ![bv 5, bv 6, bv 8] ⊓
          BoundedFormula.substBound pairFormula ![bv 2, bv 8, bv 9] ⊓
          BoundedFormula.substBound φg ![bv 9, bv 7])
    let stepAll : Language.arithmetic.BoundedFormula Empty 5 :=
      ∀' (Term.le (bv (Fin.last 5) + 1)
        ((bv 3).relabel (Sum.map id Fin.castSucc)) ⟹ stepBody)
    let fullF : Language.arithmetic.BoundedFormula Empty 2 :=
      ∃' ∃' ∃' (BoundedFormula.substBound pairFormula ![bv 2, bv 3, bv 0] ⊓
        initF ⊓ stepAll ⊓ BoundedFormula.substBound betaFormula ![bv 4, bv 3, bv 1])
    have hSigInit : IsOrderSigma1 initF := by
      dsimp only [initF]
      exact .ex (.inf (isOrderSigma1_substBound hSigf _)
        (isOrderSigma1_substBound isOrderSigma1_betaFormula _))
    have hSigStep : IsOrderSigma1 stepBody := by
      dsimp only [stepBody]
      exact .ex (.ex (.ex (.ex (.inf (.inf (.inf (.inf
        (isOrderSigma1_substBound isOrderSigma1_betaFormula _)
        (isOrderSigma1_substBound isOrderSigma1_betaFormula _))
        (isOrderSigma1_substBound isOrderSigma1_pairFormula _))
        (isOrderSigma1_substBound isOrderSigma1_pairFormula _))
        (isOrderSigma1_substBound hSigg _)))))
    have hSigfull : IsOrderSigma1 fullF := by
      dsimp only [fullF, stepAll]
      exact .ex (.ex (.ex (.inf (.inf (.inf
        (isOrderSigma1_substBound isOrderSigma1_pairFormula _) hSigInit)
        (.ballLt (k := 5) (bv 3) hSigStep))
        (isOrderSigma1_substBound isOrderSigma1_betaFormula _))))
    refine ⟨fullF, hSigfull, fun x y ↦ ?_⟩
    dsimp only [Nat.unpaired]
    rw [mem_prec_iff_seq]
    dsimp only [fullF, initF]
    simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
      _root_.FirstOrder.Language.BoundedFormula.realize_inf]
    constructor
    · rintro ⟨a, n, c, ⟨⟨hpair, r0, hr0f, hr0b⟩, hstep⟩, hlast⟩
      let s5 : Fin 5 → ℕ := Fin.snoc (Fin.snoc (Fin.snoc ![x, y] a) n) c
      have ep0 : (fun i : Fin 3 ↦ (![bv 2, bv 3, bv 0] i :
          Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
          ![a, n, x] := by ext i; fin_cases i <;> rfl
      rw [BoundedFormula.realize_substBound, ep0, realize_pairFormula_iff] at hpair
      have ha : a = x.unpair.1 := by rw [← hpair, Nat.unpair_pair]
      have hn : n = x.unpair.2 := by rw [← hpair, Nat.unpair_pair]
      subst ha hn
      have ef0 : (fun i : Fin 2 ↦ (![bv 2, bv 5] i :
          Language.arithmetic.Term (Empty ⊕ Fin 6)).realize
          (Sum.elim Empty.elim (Fin.snoc s5 r0))) = ![x.unpair.1, r0] := by
        ext i; fin_cases i <;> rfl
      have eb0 : (fun i : Fin 3 ↦ (![bv 4, 0, bv 5] i :
          Language.arithmetic.Term (Empty ⊕ Fin 6)).realize
          (Sum.elim Empty.elim (Fin.snoc s5 r0))) = ![c, 0, r0] := by
        ext i; fin_cases i <;> rfl
      rw [BoundedFormula.realize_substBound, ef0, hφf] at hr0f
      rw [BoundedFormula.realize_substBound, eb0, realize_betaFormula_iff] at hr0b
      have ebn : (fun i : Fin 3 ↦ (![bv 4, bv 3, bv 1] i :
          Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
          ![c, x.unpair.2, y] := by ext i; fin_cases i <;> rfl
      rw [BoundedFormula.realize_substBound, ebn, realize_betaFormula_iff] at hlast
      dsimp only [stepAll] at hstep
      rw [realize_ballLt] at hstep
      let seq : List ℕ := List.ofFn fun i : Fin (x.unpair.2 + 1) ↦ Nat.beta c i.val
      have hlen_seq : seq.length = x.unpair.2 + 1 := List.length_ofFn
      have hget_seq : ∀ j ≤ x.unpair.2, seq.getD j 0 = Nat.beta c j := fun j hj ↦ by
        have hlt : j < seq.length := by rw [hlen_seq]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp only [seq, List.getElem_ofFn]
      have h0_lt : 0 < seq.length := by rw [hlen_seq]; omega
      refine ⟨seq, hlen_seq, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt, Option.getD_some],
        ?_, ?_, ?_⟩
      · rw [hget_seq 0 (Nat.zero_le _), hr0b]; exact hr0f
      · intro k hk
        have hstep_k := hstep k hk
        dsimp only [stepBody] at hstep_k
        simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
          _root_.FirstOrder.Language.BoundedFormula.realize_inf] at hstep_k
        obtain ⟨prev, next, kp, arg, ⟨⟨⟨⟨hb1, hb2⟩, hp1⟩, hp2⟩, hg1⟩⟩ := hstep_k
        let s10 : Fin 10 → ℕ :=
          Fin.snoc (α := fun _ ↦ ℕ)
            (Fin.snoc (α := fun _ ↦ ℕ)
              (Fin.snoc (α := fun _ ↦ ℕ)
                (Fin.snoc (α := fun _ ↦ ℕ)
                  (Fin.snoc (α := fun _ ↦ ℕ) s5 k) prev) next) kp) arg
        have e1 : (fun i : Fin 3 ↦ (![bv 4, bv 5, bv 6] i :
            Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
            ![c, k, prev] := by ext i; fin_cases i <;> rfl
        have e2 : (fun i : Fin 3 ↦ (![bv 4, bv 5 + 1, bv 7] i :
            Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
            ![c, k + 1, next] := by ext i; fin_cases i <;> rfl
        have e3 : (fun i : Fin 3 ↦ (![bv 5, bv 6, bv 8] i :
            Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
            ![k, prev, kp] := by ext i; fin_cases i <;> rfl
        have e4 : (fun i : Fin 3 ↦ (![bv 2, bv 8, bv 9] i :
            Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
            ![x.unpair.1, kp, arg] := by ext i; fin_cases i <;> rfl
        have e5 : (fun i : Fin 2 ↦ (![bv 9, bv 7] i :
            Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
            ![arg, next] := by ext i; fin_cases i <;> rfl
        rw [BoundedFormula.realize_substBound, e1, realize_betaFormula_iff] at hb1
        rw [BoundedFormula.realize_substBound, e2, realize_betaFormula_iff] at hb2
        rw [BoundedFormula.realize_substBound, e3, realize_pairFormula_iff] at hp1
        rw [BoundedFormula.realize_substBound, e4, realize_pairFormula_iff] at hp2
        rw [BoundedFormula.realize_substBound, e5, hφg] at hg1
        rw [hget_seq (k + 1) hk, hget_seq k (Nat.le_of_lt hk), hb2, hb1, hp1, hp2]
        exact hg1
      · rw [hget_seq x.unpair.2 le_rfl, hlast]
    · rintro ⟨seq, hlen, _, h0, hstep, hlast⟩
      let c := Nat.unbeta seq
      have hbeta_eq : ∀ j ≤ x.unpair.2, Nat.beta c j = seq.getD j 0 := fun j hj ↦ by
        have hlt : j < seq.length := by omega
        have hb := Nat.beta_unbeta_coe seq ⟨j, hlt⟩
        simpa [c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hb
      let s5 : Fin 5 → ℕ := Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x.unpair.1) x.unpair.2) c
      refine ⟨x.unpair.1, x.unpair.2, c, ⟨⟨?_, seq.getD 0 0, ?_, ?_⟩, ?_⟩, ?_⟩
      · have ep0 : (fun i : Fin 3 ↦ (![bv 2, bv 3, bv 0] i :
            Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
            ![x.unpair.1, x.unpair.2, x] := by ext i; fin_cases i <;> rfl
        rw [BoundedFormula.realize_substBound, ep0, realize_pairFormula_iff]
        exact Nat.pair_unpair x
      · have ef0 : (fun i : Fin 2 ↦ (![bv 2, bv 5] i :
            Language.arithmetic.Term (Empty ⊕ Fin 6)).realize
            (Sum.elim Empty.elim (Fin.snoc s5 (seq.getD 0 0)))) =
            ![x.unpair.1, seq.getD 0 0] := by ext i; fin_cases i <;> rfl
        rwa [BoundedFormula.realize_substBound, ef0, hφf]
      · have eb0 : (fun i : Fin 3 ↦ (![bv 4, 0, bv 5] i :
            Language.arithmetic.Term (Empty ⊕ Fin 6)).realize
            (Sum.elim Empty.elim (Fin.snoc s5 (seq.getD 0 0)))) =
            ![c, 0, seq.getD 0 0] := by ext i; fin_cases i <;> rfl
        rw [BoundedFormula.realize_substBound, eb0, realize_betaFormula_iff]
        exact hbeta_eq 0 (Nat.zero_le _)
      · dsimp only [stepAll]
        rw [realize_ballLt]
        intro k hk
        dsimp only [stepBody]
        simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
          _root_.FirstOrder.Language.BoundedFormula.realize_inf]
        let prev := seq.getD k 0
        let next := seq.getD (k + 1) 0
        let kp := Nat.pair k prev
        let arg := Nat.pair x.unpair.1 kp
        let s10 : Fin 10 → ℕ :=
          Fin.snoc (α := fun _ ↦ ℕ)
            (Fin.snoc (α := fun _ ↦ ℕ)
              (Fin.snoc (α := fun _ ↦ ℕ)
                (Fin.snoc (α := fun _ ↦ ℕ)
                  (Fin.snoc (α := fun _ ↦ ℕ) s5 k) prev) next) kp) arg
        refine ⟨prev, next, kp, arg, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · have e1 : (fun i : Fin 3 ↦ (![bv 4, bv 5, bv 6] i :
              Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
              ![c, k, prev] := by ext i; fin_cases i <;> rfl
          rw [BoundedFormula.realize_substBound, e1, realize_betaFormula_iff]
          exact hbeta_eq k (Nat.le_of_lt hk)
        · have e2 : (fun i : Fin 3 ↦ (![bv 4, bv 5 + 1, bv 7] i :
              Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
              ![c, k + 1, next] := by ext i; fin_cases i <;> rfl
          rw [BoundedFormula.realize_substBound, e2, realize_betaFormula_iff]
          exact hbeta_eq (k + 1) hk
        · have e3 : (fun i : Fin 3 ↦ (![bv 5, bv 6, bv 8] i :
              Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
              ![k, prev, kp] := by ext i; fin_cases i <;> rfl
          rw [BoundedFormula.realize_substBound, e3, realize_pairFormula_iff]
        · have e4 : (fun i : Fin 3 ↦ (![bv 2, bv 8, bv 9] i :
              Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
              ![x.unpair.1, kp, arg] := by ext i; fin_cases i <;> rfl
          rw [BoundedFormula.realize_substBound, e4, realize_pairFormula_iff]
        · have e5 : (fun i : Fin 2 ↦ (![bv 9, bv 7] i :
              Language.arithmetic.Term (Empty ⊕ Fin 10)).realize (Sum.elim Empty.elim s10)) =
              ![arg, next] := by ext i; fin_cases i <;> rfl
          rw [BoundedFormula.realize_substBound, e5, hφg]
          exact hstep k hk
      · have ebn : (fun i : Fin 3 ↦ (![bv 4, bv 3, bv 1] i :
            Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
            ![c, x.unpair.2, y] := by ext i; fin_cases i <;> rfl
        rw [BoundedFormula.realize_substBound, ebn, realize_betaFormula_iff, hbeta_eq _ le_rfl,
          hlast]
  | @rfind f' _ ihf =>
    obtain ⟨φf, hSigf, hφf⟩ := ihf
    let hitF : Language.arithmetic.BoundedFormula Empty 2 :=
      ∃' (BoundedFormula.substBound pairFormula ![bv 0, bv 1, bv 2] ⊓
        BoundedFormula.substBound φf ![bv 2, 0])
    let missBody : Language.arithmetic.BoundedFormula Empty 3 :=
      ∃' ∃' (BoundedFormula.substBound pairFormula ![bv 0, bv 2, bv 3] ⊓
        BoundedFormula.substBound φf
          ![bv 3, (bv 4 : Language.arithmetic.Term (Empty ⊕ Fin 5)) + 1])
    let missAll : Language.arithmetic.BoundedFormula Empty 2 :=
      ∀' (Term.le (bv (Fin.last 2) + 1)
        ((bv 1).relabel (Sum.map id Fin.castSucc)) ⟹ missBody)
    have hSigHit : IsOrderSigma1 hitF := by
      dsimp only [hitF]
      exact .ex (.inf (isOrderSigma1_substBound isOrderSigma1_pairFormula _)
        (isOrderSigma1_substBound hSigf _))
    have hSigMiss : IsOrderSigma1 missBody := by
      dsimp only [missBody]
      exact .ex (.ex (.inf
        (isOrderSigma1_substBound isOrderSigma1_pairFormula _)
        (isOrderSigma1_substBound hSigf _)))
    have hSigAll : IsOrderSigma1 (hitF ⊓ missAll) := by
      dsimp only [missAll]
      exact .inf hSigHit (.ballLt (k := 2) (bv 1) hSigMiss)
    refine ⟨hitF ⊓ missAll, hSigAll, fun x y ↦ ?_⟩
    let fp : ℕ → Part ℕ := f'
    let g : ℕ →. Bool :=
      fun n ↦ (fun m ↦ decide (m = 0)) <$> fp (Nat.pair x n)
    change (hitF ⊓ missAll).Realize Empty.elim ![x, y] ↔ y ∈ Nat.rfind g
    dsimp only [missAll]
    rw [_root_.FirstOrder.Language.BoundedFormula.realize_inf, realize_ballLt, Nat.mem_rfind]
    change (hitF.Realize Empty.elim ![x, y] ∧
      ∀ a < (bv 1 : Language.arithmetic.Term (Empty ⊕ Fin 2)).realize (Sum.elim Empty.elim ![x, y]),
        missBody.Realize Empty.elim (Fin.snoc ![x, y] a)) ↔
      (true ∈ (fun m ↦ decide (m = 0)) <$> fp (Nat.pair x y) ∧
        ∀ m < y, false ∈ (fun m ↦ decide (m = 0)) <$> fp (Nat.pair x m))
    simp only [Functor.map, Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    refine and_congr ?_ (forall_congr' fun k ↦ imp_congr Iff.rfl ?_)
    · dsimp only [hitF]
      simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
        _root_.FirstOrder.Language.BoundedFormula.realize_inf]
      constructor
      · rintro ⟨pxy, hp, hf0⟩
        have ep : (fun i : Fin 3 ↦ (![bv 0, bv 1, bv 2] i :
            Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim Empty.elim (Fin.snoc ![x, y] pxy))) = ![x, y, pxy] := by
          ext i; fin_cases i <;> rfl
        have ef : (fun i : Fin 2 ↦ (![bv 2, 0] i :
            Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
            (Sum.elim Empty.elim (Fin.snoc ![x, y] pxy))) = ![pxy, 0] := by
          ext i; fin_cases i <;> rfl
        rw [BoundedFormula.realize_substBound, ep, realize_pairFormula_iff] at hp
        rw [BoundedFormula.realize_substBound, ef, hφf, ← hp] at hf0
        exact ⟨0, hf0, rfl⟩
      · rintro ⟨_, hf0, rfl⟩
        refine ⟨Nat.pair x y, ?_, ?_⟩
        · have ep : (fun i : Fin 3 ↦ (![bv 0, bv 1, bv 2] i :
              Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
              (Sum.elim Empty.elim (Fin.snoc ![x, y] (Nat.pair x y)))) =
              ![x, y, Nat.pair x y] := by ext i; fin_cases i <;> rfl
          rw [BoundedFormula.realize_substBound, ep, realize_pairFormula_iff]
        · have ef : (fun i : Fin 2 ↦ (![bv 2, 0] i :
              Language.arithmetic.Term (Empty ⊕ Fin 3)).realize
              (Sum.elim Empty.elim (Fin.snoc ![x, y] (Nat.pair x y)))) =
              ![Nat.pair x y, 0] := by ext i; fin_cases i <;> rfl
          rwa [BoundedFormula.realize_substBound, ef, hφf]
    · dsimp only [missBody]
      simp only [_root_.FirstOrder.Language.BoundedFormula.realize_ex,
        _root_.FirstOrder.Language.BoundedFormula.realize_inf]
      constructor
      · rintro ⟨pxk, m, hp, hfm⟩
        let s5 : Fin 5 → ℕ :=
          Fin.snoc (α := fun _ ↦ ℕ)
            (Fin.snoc (α := fun _ ↦ ℕ) (Fin.snoc (α := fun _ ↦ ℕ) ![x, y] k) pxk) m
        have ep : (fun i : Fin 3 ↦ (![bv 0, bv 2, bv 3] i :
            Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
            ![x, k, pxk] := by ext i; fin_cases i <;> rfl
        have ef : (fun i : Fin 2 ↦ (![bv 3, bv 4 + 1] i :
            Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
            ![pxk, m + 1] := by ext i; fin_cases i <;> rfl
        rw [BoundedFormula.realize_substBound, ep, realize_pairFormula_iff] at hp
        rw [BoundedFormula.realize_substBound, ef, hφf, ← hp] at hfm
        exact ⟨m + 1, hfm, Nat.succ_ne_zero m⟩
      · rintro ⟨v, hv, hne0⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        let pxk := Nat.pair x k
        let s5 : Fin 5 → ℕ :=
          Fin.snoc (α := fun _ ↦ ℕ)
            (Fin.snoc (α := fun _ ↦ ℕ) (Fin.snoc (α := fun _ ↦ ℕ) ![x, y] k) pxk) m
        refine ⟨pxk, m, ?_, ?_⟩
        · have ep : (fun i : Fin 3 ↦ (![bv 0, bv 2, bv 3] i :
              Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
              ![x, k, pxk] := by ext i; fin_cases i <;> rfl
          rw [BoundedFormula.realize_substBound, ep, realize_pairFormula_iff]
        · have ef : (fun i : Fin 2 ↦ (![bv 3, bv 4 + 1] i :
              Language.arithmetic.Term (Empty ⊕ Fin 5)).realize (Sum.elim Empty.elim s5)) =
              ![pxk, m + 1] := by ext i; fin_cases i <;> rfl
          rwa [BoundedFormula.realize_substBound, ef, hφf]

/-- **Gödel's $\Sigma_1$-Representability Theorem**: every recursively enumerable predicate
`P : ℕ → Prop` (`REPred P`) is represented in `(ℕ, 0, 1, +, *, ≤)` by a unary `IsOrderSigma1`
formula of `Language.arithmetic`. -/
theorem exists_isOrderSigma1_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 1, IsOrderSigma1 φ ∧
      ∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ P n := by
  obtain ⟨ψ, hSig, hψ⟩ := exists_isOrderSigma1_of_natPartrec hP
  refine ⟨BoundedFormula.substBound ψ ![bv 0, 0], isOrderSigma1_substBound hSig _, fun n ↦ ?_⟩
  rw [BoundedFormula.realize_substBound]
  have hev : (fun i : Fin 2 ↦ (![bv 0, 0] i :
      Language.arithmetic.Term (Empty ⊕ Fin 1)).realize (Sum.elim Empty.elim ![n])) =
      ![n, 0] := by ext i; fin_cases i <;> rfl
  rw [hev, hψ n 0]
  have hdec : Encodable.decode (α := ℕ) n = some n := Encodable.encodek n
  rw [hdec]
  simp only [Part.coe_some, Part.bind_some, Part.mem_map_iff, Part.mem_assert_iff,
    Part.mem_some_iff]
  exact ⟨fun ⟨_, ⟨hPn, _⟩, _⟩ ↦ hPn, fun hPn ↦ ⟨(), ⟨hPn, by simp⟩, rfl⟩⟩

end Arithmetic

end PaperLib.FirstOrder
