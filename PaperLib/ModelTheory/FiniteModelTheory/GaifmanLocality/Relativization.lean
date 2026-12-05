/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import PaperLib.ModelTheory.FiniteModelTheory.Gaifman
public import PaperLib.ModelTheory.Semantics.ExistentialNormalForm

import Mathlib.Tactic.FinCases

/-!
# Syntactic Gaifman Distance Formulas and Ball Relativization

This module develops computable first-order syntactic formulas for Gaifman adjacency, bounded
Gaifman graph distance, and tuple-neighborhood membership over any finite relational signature
presented by an enumeration `rels : List (Σ n, L.Relations n)`, together with quantifier
relativization to closed Gaifman balls (`ballRelativize`), local formulas (`IsLocalFormula`), and
basic local sentences (`basicLocalSentence`, `IsBasicLocalSentence`).

All results hold across all `L`-structures (finite or infinite, and empty when `k = 0`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.FirstOrder.Language.BoundedFormula.instPair`,
  `PaperLib.FirstOrder.Language.BoundedFormula.instSingle`: capture-free instantiation of
  1-variable and 2-variable `L`-formulas at arbitrary free or bound variable slots.
* `PaperLib.FirstOrder.Language.gaifmanAdjFormula`,
  `PaperLib.FirstOrder.Language.gaifmanDistFormula`,
  `PaperLib.FirstOrder.Language.gaifmanTupleDistFormulaAt`,
  `PaperLib.FirstOrder.Language.gaifmanTupleDistFormula`: computable syntactic formulas for
  Gaifman adjacency, bounded distance `edist u v ≤ r`, and tuple-neighborhood membership
  `w ∈ B_r(x)`, with semantic correctness theorems `realize_gaifmanAdjFormula`,
  `realize_gaifmanDistFormula`, `realize_gaifmanTupleDistFormulaAt`, and
  `realize_gaifmanTupleDistFormula`.
* `PaperLib.FirstOrder.Language.ballRelativize`, `PaperLib.FirstOrder.Language.IsLocalFormula`,
  `PaperLib.FirstOrder.Language.basicLocalSentence`,
  `PaperLib.FirstOrder.Language.IsBasicLocalSentence`: ball relativization, local formulas, and
  basic local sentences.
* `PaperLib.FirstOrder.Language.realize_ballRelativize_iff`,
  `PaperLib.FirstOrder.Language.realize_ballRelativize_formula_iff`,
  `PaperLib.FirstOrder.Language.realize_ballRelativize_ballRelativize_iff`,
  `PaperLib.FirstOrder.Language.realize_ballRelativize_gaifmanBallSubstructure_iff`: semantic
  characterization via `gaifmanBallSubstructure`, commutation with Boolean connectives, nested
  ball relativization for `r₁ ≤ r₂`, and ball relativization inside larger neighborhoods.

## References

* H. Gaifman (1982), *On local and non-local properties*, in
  *Proceedings of the Herbrand Symposium*, Studies in Logic and the Foundations of Mathematics
  **107**, North-Holland, pp. 105–135, `doi:10.1016/s0049-237x(08)71879-2`.
* L. Libkin (2004), *Elements of Finite Model Theory*, Springer-Verlag, Berlin,
  `doi:10.1007/978-3-662-07003-1`, Chapter 4 (Theorem 4.22).
-/

public section

universe u v w u'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### Variable-slot instantiation helpers -/

namespace BoundedFormula

/-- Instantiate a 2-variable `L`-formula `d : L.Formula (Fin 2)` at two variable positions
`x, y : α ⊕ Fin m` inside `L.BoundedFormula α m`. -/
@[expose] def instPair {L : Language.{u, v}} {α : Type u'} {m : ℕ}
    (d : L.Formula (Fin 2)) (x y : α ⊕ Fin m) : L.BoundedFormula α m :=
  BoundedFormula.relabel (n := m) ![x, y] d

/-- Definitional expansion of `BoundedFormula.instPair`. -/
theorem instPair_def {L : Language.{u, v}} {α : Type u'} {m : ℕ}
    (d : L.Formula (Fin 2)) (x y : α ⊕ Fin m) :
    instPair d x y = BoundedFormula.relabel (n := m) ![x, y] d := rfl

/-- Realization of `BoundedFormula.instPair d x y` evaluates `d` at `(x, y)`. -/
@[simp, grind =]
theorem realize_instPair {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (d : L.Formula (Fin 2)) {α : Type u'} {m : ℕ} (x y : α ⊕ Fin m)
    (v : α → M) (xs : Fin m → M) :
    (instPair d x y).Realize v xs ↔
      Formula.Realize d ![Sum.elim v xs x, Sum.elim v xs y] := by
  simp only [instPair, BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : xs ∘ (Fin.natAdd m : Fin 0 → Fin (m + 0)) = default := Subsingleton.elim _ _
  have h2 : xs ∘ (Fin.castAdd 0 : Fin m → Fin (m + 0)) = xs := by ext i; rfl
  have h3 : Sum.elim v xs ∘ ![x, y] = ![Sum.elim v xs x, Sum.elim v xs y] := by
    ext i
    fin_cases i <;> rfl
  rw [h1, h2, h3]

/-- Instantiate a 1-variable `L`-formula `θ : L.Formula (Fin 1)` at a variable position
`x : α ⊕ Fin m` inside `L.BoundedFormula α m`. -/
@[expose] def instSingle {L : Language.{u, v}} {α : Type u'} {m : ℕ}
    (θ : L.Formula (Fin 1)) (x : α ⊕ Fin m) : L.BoundedFormula α m :=
  BoundedFormula.relabel (n := m) ![x] θ

/-- Definitional expansion of `BoundedFormula.instSingle`. -/
theorem instSingle_def {L : Language.{u, v}} {α : Type u'} {m : ℕ}
    (θ : L.Formula (Fin 1)) (x : α ⊕ Fin m) :
    instSingle θ x = BoundedFormula.relabel (n := m) ![x] θ := rfl

/-- Realization of `BoundedFormula.instSingle θ x` evaluates `θ` at `x`. -/
@[simp, grind =]
theorem realize_instSingle {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (θ : L.Formula (Fin 1)) {α : Type u'} {m : ℕ} (x : α ⊕ Fin m)
    (v : α → M) (xs : Fin m → M) :
    (instSingle θ x).Realize v xs ↔ Formula.Realize θ ![Sum.elim v xs x] := by
  simp only [instSingle, BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : xs ∘ (Fin.natAdd m : Fin 0 → Fin (m + 0)) = default := Subsingleton.elim _ _
  have h2 : xs ∘ (Fin.castAdd 0 : Fin m → Fin (m + 0)) = xs := by ext i; rfl
  have h3 : Sum.elim v xs ∘ ![x] = ![Sum.elim v xs x] := by
    ext i
    fin_cases i
    rfl
  rw [h1, h2, h3]

end BoundedFormula

/-! ### First-Order Gaifman Distance Formulas -/

section DistanceFormulas

/-- Single relational witness disjunct for Gaifman adjacency along relation symbol `R` at
distinct coordinate indices `i` and `j`. -/
@[expose] def gaifmanAdjClause {L : Language.{u, v}} {n : ℕ} (R : L.Relations n)
    (i j : Fin n) : L.Formula (Fin 2) :=
  BoundedFormula.exs
    ((Term.var (Sum.inr i) =' Term.var (Sum.inl 0)) ⊓
      (Term.var (Sum.inr j) =' Term.var (Sum.inl 1)) ⊓
      BoundedFormula.rel R fun p ↦ Term.var (Sum.inr p))

/-- First-order Gaifman adjacency formula `adj(u, v)` with free variables `0` (`u`) and `1`
(`v`), built from an enumeration `rels` of arity-tagged relation symbols of `L`. -/
@[expose] def gaifmanAdjFormula {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) : L.Formula (Fin 2) :=
  ∼(Term.equal (Term.var 0) (Term.var 1)) ⊓
    BoundedFormula.listSup
      (rels.flatMap fun ⟨n, R⟩ ↦
        if 2 ≤ n then
          (List.finRange n).flatMap fun i ↦
            ((List.finRange n).filter (· ≠ i)).map fun j ↦
              gaifmanAdjClause R i j
        else [])

/-- Semantic correctness of `gaifmanAdjFormula`: when `rels` enumerates all relation symbols
of `L`, `gaifmanAdjFormula rels` characterizes adjacency in `gaifmanGraph L M`. -/
theorem realize_gaifmanAdjFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    (a b : M) :
    Formula.Realize (gaifmanAdjFormula rels) ![a, b] ↔ (gaifmanGraph L M).Adj a b := by
  simp only [gaifmanAdjFormula, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    Term.realize_var, Function.comp_apply, Sum.elim_inl,
    BoundedFormula.realize_listSup, List.mem_flatMap, gaifmanGraph_adj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨φ, ⟨⟨n, R⟩, _, hφ⟩, hreal⟩
    split_ifs at hφ with hn
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq, true_and] at hφ
      rcases hφ with ⟨i, j, hij, rfl⟩
      change Formula.Realize (gaifmanAdjClause R i j) ![a, b] at hreal
      simp only [gaifmanAdjClause, BoundedFormula.realize_exs,
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize] at hreal
      rcases hreal with ⟨w, ⟨⟨hi, hj⟩, hrel⟩⟩
      exact ⟨n, R, w, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩
    · simp at hφ
  · rintro ⟨n, R, x, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have hij : j ≠ i := by
      rintro rfl
      exact hne (hi.symm.trans hj)
    have hn : 2 ≤ n := by
      by_contra hlt
      have hsub : Subsingleton (Fin n) := ⟨fun p q ↦ Fin.ext (by omega)⟩
      exact hij (Subsingleton.elim j i)
    refine ⟨gaifmanAdjClause R i j, ⟨⟨n, R⟩, hrels R, ?_⟩, ?_⟩
    · split_ifs with hne2
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and]
        exact ⟨i, j, hij, rfl⟩
      · exact absurd hn hne2
    · change Formula.Realize (gaifmanAdjClause R i j) ![a, b]
      simp only [gaifmanAdjClause, BoundedFormula.realize_exs,
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize]
      exact ⟨x, ⟨⟨hi, hj⟩, hrel⟩⟩

/-- Recursive first-order bounded Gaifman distance formula `dist_{≤ r}(u, v)` in two free
variables `0` (`u`) and `1` (`v`). -/
@[expose] def gaifmanDistFormula {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) : ℕ → L.Formula (Fin 2)
  | 0 => Term.equal (Term.var 0) (Term.var 1)
  | r + 1 =>
    let prev := gaifmanDistFormula rels r
    prev ⊔ ∃' (BoundedFormula.instPair prev (Sum.inl 0) (Sum.inr 0) ⊓
      BoundedFormula.instPair (gaifmanAdjFormula rels) (Sum.inr 0) (Sum.inl 1))

/-- Semantic correctness of `gaifmanDistFormula`: `gaifmanDistFormula rels r` holds at `![a, b]`
if and only if `(gaifmanGraph L M).edist a b ≤ r`. -/
theorem realize_gaifmanDistFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels) :
    ∀ (r : ℕ) (a b : M),
      Formula.Realize (gaifmanDistFormula rels r) ![a, b] ↔ (gaifmanGraph L M).edist a b ≤ r
  | 0, a, b => by
    simp only [gaifmanDistFormula, Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
      Term.realize_relabel, Term.realize_var, Function.comp_apply, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change a = b ↔ b ∈ gaifmanBall L M a 0
    rw [gaifmanBall_zero, Set.mem_singleton_iff, eq_comm]
  | r + 1, a, b => by
    have ih := realize_gaifmanDistFormula (M := M) rels hrels r
    rw [gaifmanDistFormula, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_ex]
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_instPair]
    constructor
    · rintro (h | ⟨c, hc₁, hc₂⟩)
      · exact le_trans ((ih a b).mp h) (Nat.cast_le.mpr (Nat.le_succ r))
      · have hsnoc : Fin.snoc (α := fun _ ↦ M) (n := 0) default c 0 = c := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hsnoc] at hc₁ hc₂
        have hac : (gaifmanGraph L M).edist a c ≤ r := (ih a c).mp hc₁
        have hcb : (gaifmanGraph L M).Adj c b :=
          (realize_gaifmanAdjFormula rels hrels c b).mp hc₂
        exact SimpleGraph.adj_mem_metricBall_succ hac hcb
    · intro hle
      obtain ⟨p, hp⟩ := (SimpleGraph.mem_metricBall_iff_exists_walk (G := gaifmanGraph L M)).mp hle
      cases hrev : p.reverse with
      | nil =>
        cases p with
        | nil =>
          left
          exact (ih a a).mpr (by simp)
        | cons _ _ =>
          simp at hrev
      | @cons _ w _ hbw q =>
        right
        have hqlen : q.reverse.length ≤ r := by
          have hlen : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
          rw [hrev, SimpleGraph.Walk.length_cons] at hlen
          simp only [SimpleGraph.Walk.length_reverse]
          omega
        have haw : (gaifmanGraph L M).edist a w ≤ r :=
          (SimpleGraph.mem_metricBall_iff_exists_walk (G := gaifmanGraph L M)).mpr
            ⟨q.reverse, hqlen⟩
        have hsnoc : Fin.snoc (α := fun _ ↦ M) (n := 0) default w 0 = w := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        refine ⟨w, ?_, ?_⟩
        · simpa [hsnoc] using (ih a w).mpr haw
        · simpa [hsnoc] using (realize_gaifmanAdjFormula rels hrels w b).mpr hbw.symm

/-- First-order formula asserting `v ∈ B_r(x_0, ..., x_{k-1})` for a free tuple `Fin k` and a
variable position `v : Fin k ⊕ Fin m` inside `L.BoundedFormula (Fin k) m`. -/
@[expose] def gaifmanTupleDistFormulaAt {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) (k r : ℕ) {m : ℕ} (v : Fin k ⊕ Fin m) :
    L.BoundedFormula (Fin k) m :=
  BoundedFormula.listSup
    ((List.finRange k).map fun i ↦
      BoundedFormula.instPair (gaifmanDistFormula rels r) (Sum.inl i) v)

/-- First-order tuple-neighborhood membership formula `dist_{≤ r}(x̄, v)` in `k` free variables
and `1` bound variable (`v`). -/
@[expose] def gaifmanTupleDistFormula {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) (k r : ℕ) : L.BoundedFormula (Fin k) 1 :=
  gaifmanTupleDistFormulaAt rels k r (Sum.inr 0)

/-- Semantic correctness of `gaifmanTupleDistFormulaAt`. -/
theorem realize_gaifmanTupleDistFormulaAt {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r m : ℕ} (v : Fin k ⊕ Fin m) (a : Fin k → M) (xs : Fin m → M) :
    (gaifmanTupleDistFormulaAt rels k r v).Realize a xs ↔
      Sum.elim a xs v ∈ gaifmanTupleBall L M a r := by
  simp only [gaifmanTupleDistFormulaAt, BoundedFormula.realize_listSup, List.mem_map,
    List.mem_finRange, true_and, mem_gaifmanTupleBall_iff]
  constructor
  · rintro ⟨φ, ⟨i, rfl⟩, hreal⟩
    rw [BoundedFormula.realize_instPair] at hreal
    exact ⟨i, (realize_gaifmanDistFormula rels hrels r (a i) (Sum.elim a xs v)).mp hreal⟩
  · rintro ⟨i, hi⟩
    refine ⟨BoundedFormula.instPair (gaifmanDistFormula rels r) (Sum.inl i) v, ⟨i, rfl⟩, ?_⟩
    rw [BoundedFormula.realize_instPair]
    exact (realize_gaifmanDistFormula rels hrels r (a i) (Sum.elim a xs v)).mpr hi

/-- Semantic correctness of `gaifmanTupleDistFormula`. -/
theorem realize_gaifmanTupleDistFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (a : Fin k → M) (b : M) :
    (gaifmanTupleDistFormula rels k r).Realize a ![b] ↔ b ∈ gaifmanTupleBall L M a r :=
  realize_gaifmanTupleDistFormulaAt rels hrels (Sum.inr 0) a ![b]

end DistanceFormulas

/-! ### Ball Relativization, Local Formulas, and Basic Local Sentences -/

section BallRelativization

/-- Relativize all quantifiers of a bounded `L`-formula `ψ : L.BoundedFormula (Fin k) m` to the
closed Gaifman `r`-neighborhood of the `k` free variables `Fin k`. -/
@[expose] def ballRelativize {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    {k : ℕ} (r : ℕ) : ∀ {m : ℕ}, L.BoundedFormula (Fin k) m → L.BoundedFormula (Fin k) m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp ψ₁ ψ₂ => (ballRelativize rels r ψ₁).imp (ballRelativize rels r ψ₂)
  | m, .all ψ₀ =>
    (gaifmanTupleDistFormulaAt rels k r (Sum.inr (Fin.last m)) ⟹
      ballRelativize rels r ψ₀).all

@[simp, grind =] theorem ballRelativize_falsum {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} :
    ballRelativize rels r (.falsum : L.BoundedFormula (Fin k) m) = .falsum := rfl

@[simp, grind =] theorem ballRelativize_bot {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} :
    ballRelativize rels r (⊥ : L.BoundedFormula (Fin k) m) = ⊥ := rfl

@[simp, grind =] theorem ballRelativize_equal {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (t₁ t₂ : L.Term (Fin k ⊕ Fin m)) :
    ballRelativize rels r (.equal t₁ t₂) = .equal t₁ t₂ := rfl

@[simp, grind =] theorem ballRelativize_bdEqual {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (t₁ t₂ : L.Term (Fin k ⊕ Fin m)) :
    ballRelativize rels r (t₁ =' t₂) = (t₁ =' t₂) := rfl

@[simp, grind =] theorem ballRelativize_rel {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Fin k ⊕ Fin m)) :
    ballRelativize rels r (.rel R ts) = .rel R ts := rfl

@[simp, grind =] theorem ballRelativize_imp {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (ψ₁ ψ₂ : L.BoundedFormula (Fin k) m) :
    ballRelativize rels r (ψ₁ ⟹ ψ₂) =
      (ballRelativize rels r ψ₁ ⟹ ballRelativize rels r ψ₂) := rfl

@[simp, grind =] theorem ballRelativize_not {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (ψ : L.BoundedFormula (Fin k) m) :
    ballRelativize rels r (∼ψ) = ∼(ballRelativize rels r ψ) := rfl

@[simp, grind =] theorem ballRelativize_top {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} :
    ballRelativize rels r (⊤ : L.BoundedFormula (Fin k) m) = ⊤ := rfl

@[simp, grind =] theorem ballRelativize_inf {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (ψ₁ ψ₂ : L.BoundedFormula (Fin k) m) :
    ballRelativize rels r (ψ₁ ⊓ ψ₂) =
      (ballRelativize rels r ψ₁ ⊓ ballRelativize rels r ψ₂) := rfl

@[simp, grind =] theorem ballRelativize_sup {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (ψ₁ ψ₂ : L.BoundedFormula (Fin k) m) :
    ballRelativize rels r (ψ₁ ⊔ ψ₂) =
      (ballRelativize rels r ψ₁ ⊔ ballRelativize rels r ψ₂) := rfl

@[simp, grind =] theorem ballRelativize_listInf {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (l : List (L.BoundedFormula (Fin k) m)) :
    ballRelativize rels r (BoundedFormula.listInf l) =
      BoundedFormula.listInf (l.map (ballRelativize rels r)) := by
  induction l with
  | nil => rfl
  | cons ψ l ih => simp [BoundedFormula.listInf, ih]

@[simp, grind =] theorem ballRelativize_listSup {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r m : ℕ} (l : List (L.BoundedFormula (Fin k) m)) :
    ballRelativize rels r (BoundedFormula.listSup l) =
      BoundedFormula.listSup (l.map (ballRelativize rels r)) := by
  induction l with
  | nil => rfl
  | cons ψ l ih => simp [BoundedFormula.listSup, ih]

/-- A formula in `Fin k` is `r`-local around `Fin k` if it has the syntactic form
`ballRelativize rels r ψ` for some `ψ : L.Formula (Fin k)`. -/
@[expose] def IsLocalFormula {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (k r : ℕ) (φ : L.Formula (Fin k)) : Prop :=
  ∃ ψ : L.Formula (Fin k), φ = ballRelativize rels r ψ

/-- A basic local sentence with radius `r` and threshold `q`:
`∃ z_1 ... z_q, (⋀_{i < j} dist(z_i, z_j) > 2r) ∧ (⋀_i θ^{z_i, r}(z_i))`. -/
@[expose] def basicLocalSentence {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (r q : ℕ) (θ : L.Formula (Fin 1)) : L.Sentence :=
  BoundedFormula.exs
    ((BoundedFormula.listInf
        ((List.finRange q).flatMap fun i ↦
          ((List.finRange q).filter (fun j ↦ i < j)).map fun j ↦
            ∼(BoundedFormula.instPair (gaifmanDistFormula rels (2 * r))
                (Sum.inr i) (Sum.inr j)))) ⊓
      (BoundedFormula.listInf
        ((List.finRange q).map fun i ↦
          BoundedFormula.instSingle (ballRelativize rels r θ) (Sum.inr i))))

/-- Predicate asserting that an `L`-sentence is a basic local sentence of radius `r` and
threshold `q ≥ 1`. -/
@[expose] def IsBasicLocalSentence {L : Language.{u, v}} (rels : List (Σ n, L.Relations n))
    (r q : ℕ) (σ : L.Sentence) : Prop :=
  1 ≤ q ∧ ∃ θ : L.Formula (Fin 1), σ = basicLocalSentence rels r q θ

/-- Realization characterization of `basicLocalSentence`. -/
theorem realize_basicLocalSentence_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    (r q : ℕ) (θ : L.Formula (Fin 1)) :
    M ⊨ basicLocalSentence rels r q θ ↔
      ∃ z : Fin q → M,
        (∀ i j : Fin q, i < j → (2 * r : ℕ∞) < (gaifmanGraph L M).edist (z i) (z j)) ∧
        (∀ i : Fin q, Formula.Realize (ballRelativize rels r θ) ![z i]) := by
  simp only [basicLocalSentence, Sentence.Realize, BoundedFormula.realize_exs,
    BoundedFormula.realize_inf, BoundedFormula.realize_listInf, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  refine exists_congr fun z ↦ and_congr ?_ ?_
  · constructor
    · intro h i j hij
      have h' := h _ ⟨i, j, hij, rfl⟩
      rw [BoundedFormula.realize_not, BoundedFormula.realize_instPair] at h'
      have hdist := (realize_gaifmanDistFormula rels hrels (2 * r) (z i) (z j)).not.mp
        (by simpa using h')
      exact lt_of_not_ge hdist
    · rintro h _ ⟨i, j, hij, rfl⟩
      rw [BoundedFormula.realize_not, BoundedFormula.realize_instPair]
      have hdist := not_le_of_gt (h i j hij)
      exact (realize_gaifmanDistFormula rels hrels (2 * r) (z i) (z j)).not.mpr
        (by simpa using hdist)
  · constructor
    · intro h i
      have h' := h _ ⟨i, rfl⟩
      rw [BoundedFormula.realize_instSingle] at h'
      simpa using h'
    · rintro h _ ⟨i, rfl⟩
      rw [BoundedFormula.realize_instSingle]
      simpa using h i

/-- Semantic characterization of `ballRelativize`: evaluating `ballRelativize rels r ψ` in `M`
around `a` at coerced elements of `gaifmanBallSubstructure L M a r` is equivalent to evaluating
`ψ` inside `gaifmanBallSubstructure L M a r`. -/
theorem realize_ballRelativize_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k : ℕ} (r : ℕ) (a : Fin k → M) :
    ∀ {m : ℕ} (ψ : L.BoundedFormula (Fin k) m)
      (c : Fin m → gaifmanBallSubstructure L M a r),
      (ballRelativize rels r ψ).Realize a (fun j ↦ (c j).1) ↔
        ψ.Realize (fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a r i⟩) c
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, c => by
    let ι := (gaifmanBallSubstructure L M a r).subtype
    have hcomp :
        Sum.elim a (fun j ↦ (c j).1) =
          ι ∘ Sum.elim (fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a r i⟩) c := by
      ext x
      rcases x with i | j <;> rfl
    simp only [ballRelativize, BoundedFormula.Realize, hcomp, HomClass.realize_term]
    exact ι.injective.eq_iff
  | _, .rel R ts, c => by
    let ι := (gaifmanBallSubstructure L M a r).subtype
    have hcomp :
        Sum.elim a (fun j ↦ (c j).1) =
          ι ∘ Sum.elim (fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a r i⟩) c := by
      ext x
      rcases x with i | j <;> rfl
    simp only [ballRelativize, BoundedFormula.Realize, hcomp, HomClass.realize_term]
    rfl
  | _, .imp ψ₁ ψ₂, c => by
    simp only [ballRelativize, BoundedFormula.realize_imp]
    exact imp_congr
      (realize_ballRelativize_iff rels hrels r a ψ₁ c)
      (realize_ballRelativize_iff rels hrels r a ψ₂ c)
  | m, .all ψ₀, c => by
    simp only [ballRelativize, BoundedFormula.realize_all, BoundedFormula.realize_imp]
    constructor
    · intro h d
      have hd : (gaifmanTupleDistFormulaAt rels k r (Sum.inr (Fin.last m))).Realize
          a (Fin.snoc (fun j ↦ (c j).1) d.1) := by
        rw [realize_gaifmanTupleDistFormulaAt rels hrels]
        have hmem : d.1 ∈ gaifmanTupleBall L M a r := d.2
        simpa using hmem
      let cd : Fin (m + 1) → gaifmanBallSubstructure L M a r := Fin.snoc c d
      have hsnoc : (fun j ↦ (cd j).1) = Fin.snoc (fun j ↦ (c j).1) d.1 := by
        ext j
        refine Fin.lastCases (by simp [cd]) (fun j ↦ by simp [cd]) j
      have ih := (realize_ballRelativize_iff rels hrels r a ψ₀ cd).mp
      rw [hsnoc] at ih
      exact ih (h d.1 hd)
    · intro h d hd
      rw [realize_gaifmanTupleDistFormulaAt rels hrels] at hd
      have hmem : d ∈ gaifmanTupleBall L M a r := by simpa using hd
      have hd' : d ∈ gaifmanBallSubstructure L M a r := hmem
      let cd : Fin (m + 1) → gaifmanBallSubstructure L M a r := Fin.snoc c ⟨d, hd'⟩
      have hsnoc : (fun j ↦ (cd j).1) = Fin.snoc (fun j ↦ (c j).1) d := by
        ext j
        refine Fin.lastCases (by simp [cd]) (fun j ↦ by simp [cd]) j
      have ih := (realize_ballRelativize_iff rels hrels r a ψ₀ cd).mpr (h ⟨d, hd'⟩)
      rw [hsnoc] at ih
      exact ih

/-- Specialization of `realize_ballRelativize_iff` to `L.Formula (Fin k)` (`m = 0`). -/
theorem realize_ballRelativize_formula_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k : ℕ} (r : ℕ) (ψ : L.Formula (Fin k)) (a : Fin k → M) :
    Formula.Realize (ballRelativize rels r ψ) a ↔
      Formula.Realize ψ
        ((fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a r i⟩) :
          Fin k → gaifmanBallSubstructure L M a r) := by
  have h := realize_ballRelativize_iff rels hrels r a ψ Fin.elim0
  have h0 : (fun j : Fin 0 ↦ ((Fin.elim0 j : gaifmanBallSubstructure L M a r)).1) =
      (default : Fin 0 → M) := Subsingleton.elim _ _
  have h1 : (Fin.elim0 : Fin 0 → gaifmanBallSubstructure L M a r) = default := Subsingleton.elim _ _
  rw [h0, h1] at h
  exact h

/-- Nested ball relativization: when `r₁ ≤ r₂`, relativizing an `r₁`-local formula to radius
`r₂` is logically equivalent to the original `r₁`-local formula over all `L`-structures. -/
theorem realize_ballRelativize_ballRelativize_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (ψ : L.Formula (Fin k)) (a : Fin k → M) :
    Formula.Realize (ballRelativize rels r₂ (ballRelativize rels r₁ ψ)) a ↔
      Formula.Realize (ballRelativize rels r₁ ψ) a := by
  let N := gaifmanBallSubstructure L M a r₂
  let a' : Fin k → N := fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a r₂ i⟩
  let e := gaifmanBallSubstructureNestedIso L a r₂ r₁ hr
  have ha' :
      (⇑e ∘ fun i ↦ ⟨a' i, apply_mem_gaifmanBallSubstructure L N a' r₁ i⟩) =
        fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a r₁ i⟩ := by
    ext i
    rfl
  rw [realize_ballRelativize_formula_iff rels hrels r₂]
  rw [realize_ballRelativize_formula_iff rels hrels r₁]
  rw [realize_ballRelativize_formula_iff rels hrels r₁]
  let a'' : Fin k → gaifmanBallSubstructure L N a' r₁ :=
    fun i ↦ ⟨a' i, apply_mem_gaifmanBallSubstructure L N a' r₁ i⟩
  have he :
      Formula.Realize ψ (⇑e ∘ a'') ↔ Formula.Realize ψ a'' := by
    simpa [Formula.Realize, Subsingleton.elim (⇑e ∘ (default : Fin 0 → _)) default] using
      (StrongHomClass.realize_boundedFormula e ψ (v := a'') (xs := default))
  rw [← ha']
  exact he.symm

/-- Ball relativization inside a larger neighborhood: if `b ∈ B_R(ā)` satisfies
`edist (a i) b + r ≤ R` for some `i`, then `θ^{z, r}` holds at `b` inside `B_R(ā)` if and
only if it holds at `b` in `M`. -/
theorem realize_ballRelativize_gaifmanBallSubstructure_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [L.IsRelational] (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r R : ℕ} (a : Fin k → M) (b : gaifmanBallSubstructure L M a R)
    (hb : ∃ i : Fin k, (gaifmanGraph L M).edist (a i) b.1 + r ≤ R)
    (θ : L.Formula (Fin 1)) :
    Formula.Realize (ballRelativize rels r θ) ![b] ↔
      Formula.Realize (ballRelativize rels r θ) ![b.1] := by
  let N := gaifmanBallSubstructure L M a R
  let BN := gaifmanBallSubstructure L N ![b] r
  let BM := gaifmanBallSubstructure L M ![b.1] r
  let e : BN ≃[L] BM :=
    { toFun := fun u ↦
        ⟨u.1.1, by
          change u.1.1 ∈ gaifmanBallSubstructure L M ![b.1] r
          rw [mem_gaifmanBallSubstructure_iff]
          have hu := mem_gaifmanBallSubstructure_iff.mp u.2
          obtain ⟨_, hdist⟩ := hu
          have hle : (gaifmanGraph L M).edist b.1 u.1.1 ≤
              (gaifmanGraph L N).edist b u.1 :=
            edist_le_edist_inducedSubstructure b u.1
          exact ⟨0, le_trans hle (by simpa using hdist)⟩⟩
      invFun := fun v ↦
        ⟨⟨v.1, by
          change v.1 ∈ gaifmanBallSubstructure L M a R
          rw [mem_gaifmanBallSubstructure_iff]
          obtain ⟨_, hv⟩ := mem_gaifmanBallSubstructure_iff.mp v.2
          obtain ⟨i, hi⟩ := hb
          have hv' : (gaifmanGraph L M).edist b.1 v.1 ≤ r := by simpa using hv
          refine ⟨i, le_trans (SimpleGraph.edist_triangle (u := a i) (v := b.1) (w := v.1)) ?_⟩
          exact le_trans (add_le_add_right hv' _) hi⟩, by
          change _ ∈ gaifmanBallSubstructure L N ![b] r
          rw [mem_gaifmanBallSubstructure_iff]
          obtain ⟨_, hv⟩ := mem_gaifmanBallSubstructure_iff.mp v.2
          obtain ⟨i, hi⟩ := hb
          have hv' : (gaifmanGraph L M).edist b.1 v.1 ≤ r := by simpa using hv
          refine ⟨0, ?_⟩
          have hgeod :
              (gaifmanGraph L N).edist b
                ⟨v.1, by
                  change v.1 ∈ gaifmanBallSubstructure L M a R
                  rw [mem_gaifmanBallSubstructure_iff]
                  exact ⟨i, le_trans
                    (SimpleGraph.edist_triangle (u := a i) (v := b.1) (w := v.1))
                    (le_trans (add_le_add_right hv' _) hi)⟩⟩ =
                (gaifmanGraph L M).edist b.1 v.1 :=
            edist_gaifmanBallSubstructure_eq a R b _
              ⟨i, le_trans (add_le_add_right hv' _) hi⟩
          simpa using hgeod.le.trans hv'⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_fun' := fun {_} f _ ↦ isEmptyElim f
      map_rel' := fun {_} _ _ ↦ Iff.rfl }
  have h1 := realize_ballRelativize_formula_iff rels hrels r θ ![b]
  have h2 := realize_ballRelativize_formula_iff rels hrels r θ ![b.1]
  rw [h1, h2]
  let b' : Fin 1 → BN := fun i ↦ ⟨![b] i, apply_mem_gaifmanBallSubstructure L N ![b] r i⟩
  have he :
      Formula.Realize θ (⇑e ∘ b') ↔ Formula.Realize θ b' := by
    simpa [Formula.Realize, Subsingleton.elim (⇑e ∘ (default : Fin 0 → _)) default] using
      (StrongHomClass.realize_boundedFormula e θ (v := b') (xs := default))
  convert he.symm using 2
  ext i
  fin_cases i
  rfl

end BallRelativization

end PaperLib.FirstOrder.Language
