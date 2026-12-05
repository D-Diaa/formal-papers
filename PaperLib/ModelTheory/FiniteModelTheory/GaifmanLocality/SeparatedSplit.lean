/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.GaifmanLocality.Relativization

import Mathlib.Tactic.FinCases

/-!
# Separated Substructures and Syntactic Disjoint-Union Splitting

This module formalizes separated pairs of subsets in a relational first-order structure
(`SeparatedSubsets`), proves separation of far Gaifman neighborhoods
(`separatedSubsets_gaifmanTupleBall_gaifmanBall`), constructs the computable Feferman–Vaught-style
syntactic splitting `splitSep` over separated induced substructures together with its semantic
correctness theorem `realize_splitSep_iff`, and derives far-ball local formula decomposition
`farDecomp` (`realize_farDecomp_iff`).

All results hold across all `L`-structures (finite or infinite, and empty when `k = 0`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.FirstOrder.Language.SeparatedSubsets`: separation of two subsets `A, B ⊆ M` (disjoint
  carriers and no `L`-relation tuple of arity `≥ 1` meeting both `A` and `B`).
* `PaperLib.FirstOrder.Language.separatedSubsets_gaifmanTupleBall_gaifmanBall`,
  `PaperLib.FirstOrder.Language.gaifmanTupleBall_union_gaifmanBall_eq`: separation of
  `B_r(ā)` and `B_r(b)` whenever `edist (a i) b > 2r + 1` for all `i`, and union identity
  `B_r(ā) ∪ B_r(b) = B_r(ā, b)`.
* `PaperLib.FirstOrder.Language.BoundedFormula.ofFormula`,
  `PaperLib.FirstOrder.Language.BoundedFormula.toFormula`: round-trip conversions between
  `L.Formula (Fin k)` and `L.BoundedFormula Empty k`.
* `PaperLib.FirstOrder.Language.orPairs`, `PaperLib.FirstOrder.Language.andPairs`,
  `PaperLib.FirstOrder.Language.negPairs`, `PaperLib.FirstOrder.Language.subMasksLeft`,
  `PaperLib.FirstOrder.Language.forallLeft`, `PaperLib.FirstOrder.Language.subMasksRight`,
  `PaperLib.FirstOrder.Language.forallRight`, `PaperLib.FirstOrder.Language.splitSep`:
  computable syntactic splitting over separated induced substructures and its correctness theorem
  `realize_splitSep_iff`.
* `PaperLib.FirstOrder.Language.farDecomp`, `PaperLib.FirstOrder.Language.realize_farDecomp_iff`:
  computable far-ball local formula decomposition around `(ā, b)`.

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

/-! ### Separated Subsets and Far Gaifman Balls -/

section SeparatedSubsets

/-- Two subsets `A, B ⊆ M` of an `L`-structure `M` are separated if they are disjoint and no
relation symbol of arity `l ≥ 1` holds on a tuple in `(A ∪ B)^l` unless all its coordinates lie
in `A` or all lie in `B`. -/
@[expose] def SeparatedSubsets (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A B : Set M) : Prop :=
  Disjoint A B ∧
    ∀ {l : ℕ} (R : L.Relations l) (w : Fin l → M),
      1 ≤ l → (∀ p : Fin l, w p ∈ A ∪ B) → Structure.RelMap R w →
      (∀ p : Fin l, w p ∈ A) ∨ (∀ p : Fin l, w p ∈ B)

/-- Definitional expansion of `SeparatedSubsets`. -/
theorem separatedSubsets_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A B : Set M) :
    SeparatedSubsets L A B =
      (Disjoint A B ∧
        ∀ {l : ℕ} (R : L.Relations l) (w : Fin l → M),
          1 ≤ l → (∀ p : Fin l, w p ∈ A ∪ B) → Structure.RelMap R w →
          (∀ p : Fin l, w p ∈ A) ∨ (∀ p : Fin l, w p ∈ B)) := rfl

/-- Union identity for `gaifmanTupleBall` when appending a point `b`. -/
theorem gaifmanTupleBall_union_gaifmanBall_eq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k : ℕ} (a : Fin k → M) (b : M) (r : ℕ) :
    gaifmanTupleBall L M a r ∪ gaifmanBall L M b r =
      gaifmanTupleBall L M (Fin.snoc a b) r := by
  ext x
  simp only [Set.mem_union, mem_gaifmanTupleBall_iff, mem_gaifmanBall_iff]
  constructor
  · rintro (⟨i, hi⟩ | hb)
    · exact ⟨i.castSucc, by simpa using hi⟩
    · exact ⟨Fin.last k, by simpa using hb⟩
  · rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · left
      exact ⟨j, by simpa using hi⟩
    · right
      simpa using hi

/-- Two Gaifman neighborhoods `B_r(ā)` and `B_r(b)` separated by distance `> 2r + 1` are
`SeparatedSubsets` in `M`. -/
theorem separatedSubsets_gaifmanTupleBall_gaifmanBall {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {k : ℕ} (a : Fin k → M) (b : M) (r : ℕ)
    (hfar : ∀ i : Fin k, (2 * r + 1 : ℕ∞) < (gaifmanGraph L M).edist (a i) b) :
    SeparatedSubsets L (gaifmanTupleBall L M a r) (gaifmanBall L M b r) := by
  have hdisj : Disjoint (gaifmanTupleBall L M a r) (gaifmanBall L M b r) := by
    rw [Set.disjoint_left]
    intro u huA huB
    rw [mem_gaifmanTupleBall_iff] at huA
    rw [mem_gaifmanBall_iff] at huB
    obtain ⟨i, hi⟩ := huA
    have htri : (gaifmanGraph L M).edist (a i) b ≤
        (gaifmanGraph L M).edist (a i) u + (gaifmanGraph L M).edist u b :=
      SimpleGraph.edist_triangle
    have hle : (gaifmanGraph L M).edist (a i) b ≤ (2 * r + 1 : ℕ∞) := by
      have hub : (gaifmanGraph L M).edist u b ≤ r := by
        simpa [SimpleGraph.edist_comm] using huB
      have h2r : (r : ℕ∞) + (r : ℕ∞) ≤ (2 * r + 1 : ℕ∞) := by
        norm_cast
        omega
      exact htri.trans ((add_le_add hi hub).trans h2r)
    exact (not_lt_of_ge hle) (hfar i)
  refine ⟨hdisj, ?_⟩
  intro l R w _ hw hrel
  by_contra hsplit
  push Not at hsplit
  obtain ⟨⟨p, hpA⟩, ⟨q, hqB⟩⟩ := hsplit
  have hpB : w p ∈ gaifmanBall L M b r := (hw p).resolve_left hpA
  have hqA : w q ∈ gaifmanTupleBall L M a r := (hw q).resolve_right hqB
  have hne : w q ≠ w p := fun heq ↦ Set.disjoint_left.mp hdisj hqA (heq ▸ hpB)
  have hadj : (gaifmanGraph L M).Adj (w q) (w p) :=
    gaifmanGraph_adj.mpr ⟨hne, l, R, w, hrel, ⟨q, rfl⟩, ⟨p, rfl⟩⟩
  have hed1 : (gaifmanGraph L M).edist (w q) (w p) ≤ 1 :=
    (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
  rw [mem_gaifmanTupleBall_iff] at hqA
  rw [mem_gaifmanBall_iff] at hpB
  obtain ⟨i, hi⟩ := hqA
  have htri₁ : (gaifmanGraph L M).edist (a i) (w p) ≤
      (gaifmanGraph L M).edist (a i) (w q) + (gaifmanGraph L M).edist (w q) (w p) :=
    SimpleGraph.edist_triangle
  have htri₂ : (gaifmanGraph L M).edist (a i) b ≤
      (gaifmanGraph L M).edist (a i) (w p) + (gaifmanGraph L M).edist (w p) b :=
    SimpleGraph.edist_triangle
  have hpb : (gaifmanGraph L M).edist (w p) b ≤ r := by
    simpa [SimpleGraph.edist_comm] using hpB
  have hsum : (r : ℕ∞) + 1 + (r : ℕ∞) ≤ (2 * r + 1 : ℕ∞) := by
    norm_cast
    omega
  have hle : (gaifmanGraph L M).edist (a i) b ≤ (2 * r + 1 : ℕ∞) :=
    htri₂.trans ((add_le_add (htri₁.trans (add_le_add hi hed1)) hpb).trans hsum)
  exact (not_lt_of_ge hle) (hfar i)

end SeparatedSubsets

/-! ### Conversions between `L.Formula (Fin k)` and `L.BoundedFormula Empty k` -/

namespace BoundedFormula

/-- Embed `φ : L.Formula (Fin k)` as a closed bounded formula `L.BoundedFormula Empty k` with
`k` bound variable slots. -/
@[expose] def ofFormula {L : Language.{u, v}} {k : ℕ} (φ : L.Formula (Fin k)) :
    L.BoundedFormula Empty k :=
  BoundedFormula.relabel (n := k) Sum.inr φ

/-- Quantifier rank is preserved by `BoundedFormula.ofFormula`. -/
@[simp, grind =]
theorem quantifierRank_ofFormula {L : Language.{u, v}} {k : ℕ} (φ : L.Formula (Fin k)) :
    (ofFormula φ).quantifierRank = φ.quantifierRank :=
  _root_.FirstOrder.Language.BoundedFormula.quantifierRank_relabel _ _

/-- Realization of `BoundedFormula.ofFormula φ` at `xs : Fin k → M` equals `Formula.Realize φ xs`.
-/
@[simp, grind =]
theorem realize_ofFormula {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.Formula (Fin k)) (xs : Fin k → M) :
    (ofFormula φ).Realize Empty.elim xs ↔ Formula.Realize φ xs := by
  simp only [ofFormula, BoundedFormula.realize_relabel, Formula.Realize]
  have h0 : xs ∘ (Fin.natAdd k : Fin 0 → Fin (k + 0)) = default := Subsingleton.elim _ _
  have h1 : (Sum.elim (Empty.elim : Empty → M) (xs ∘ Fin.castAdd 0) ∘ Sum.inr) = xs := by
    ext i
    rfl
  rw [h0, h1]

/-- Auxiliary recursion converting `L.BoundedFormula Empty (k + m)` into
`L.BoundedFormula (Fin k) m`. -/
@[expose] def toFormulaAux {L : Language.{u, v}} (k : ℕ) :
    ∀ {m : ℕ}, L.BoundedFormula Empty (k + m) → L.BoundedFormula (Fin k) m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    .equal (t₁.relabel (Sum.elim Empty.elim (Fin.addCases Sum.inl Sum.inr)))
      (t₂.relabel (Sum.elim Empty.elim (Fin.addCases Sum.inl Sum.inr)))
  | _, .rel R ts =>
    .rel R fun i ↦ (ts i).relabel (Sum.elim Empty.elim (Fin.addCases Sum.inl Sum.inr))
  | _, .imp φ ψ => (toFormulaAux k φ).imp (toFormulaAux k ψ)
  | m, .all φ => (toFormulaAux k (m := m + 1) φ).all

/-- Convert `φ : L.BoundedFormula Empty k` into `L.Formula (Fin k)`. -/
@[expose] def toFormula {L : Language.{u, v}} {k : ℕ} (φ : L.BoundedFormula Empty k) :
    L.Formula (Fin k) :=
  toFormulaAux k (m := 0) φ

/-- `ballRelativize rels r` fixes `BoundedFormula.toFormula` of equality atoms. -/
@[simp] theorem ballRelativize_toFormula_equal {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin k)) :
    ballRelativize rels r (toFormula (.equal t₁ t₂)) = toFormula (.equal t₁ t₂) := by
  simp [toFormula, toFormulaAux]

/-- `ballRelativize rels r` fixes `BoundedFormula.toFormula` of relational atoms. -/
@[simp] theorem ballRelativize_toFormula_rel {L : Language.{u, v}}
    (rels : List (Σ n, L.Relations n)) {k r l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Empty ⊕ Fin k)) :
    ballRelativize rels r (toFormula (.rel R ts)) = toFormula (.rel R ts) := by
  simp [toFormula, toFormulaAux]

/-- Semantic correctness of `BoundedFormula.toFormulaAux`. -/
theorem realize_toFormulaAux {L : Language.{u, v}} {M : Type w} [L.Structure M] (k : ℕ) :
    ∀ {m : ℕ} (φ : L.BoundedFormula Empty (k + m)) (v : Fin k → M) (xs : Fin m → M),
      (toFormulaAux k φ).Realize v xs ↔ φ.Realize Empty.elim (Fin.append v xs)
  | _, .falsum, _, _ => by simp [toFormulaAux, BoundedFormula.Realize]
  | _, .equal t₁ t₂, v, xs => by
    simp only [toFormulaAux, BoundedFormula.Realize, Term.realize_relabel]
    have hcomp : Sum.elim v xs ∘ Sum.elim Empty.elim (Fin.addCases Sum.inl Sum.inr) =
        Sum.elim Empty.elim (Fin.append v xs) := by
      ext x
      rcases x with e | i
      · exact Empty.elim e
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
    rw [hcomp]
  | _, .rel R ts, v, xs => by
    simp only [toFormulaAux, BoundedFormula.Realize, Term.realize_relabel]
    have hcomp : Sum.elim v xs ∘ Sum.elim Empty.elim (Fin.addCases Sum.inl Sum.inr) =
        Sum.elim Empty.elim (Fin.append v xs) := by
      ext x
      rcases x with e | i
      · exact Empty.elim e
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
    simp_rw [hcomp]
  | _, .imp φ ψ, v, xs => by
    simp only [toFormulaAux, BoundedFormula.realize_imp]
    exact imp_congr (realize_toFormulaAux k φ v xs) (realize_toFormulaAux k ψ v xs)
  | m, .all φ, v, xs => by
    simp only [toFormulaAux, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    simpa [Fin.append_snoc] using realize_toFormulaAux k (m := m + 1) φ v (Fin.snoc xs a)
termination_by _ φ _ _ => sizeOf φ

/-- Realization of `BoundedFormula.toFormula φ` at `v : Fin k → M` agrees with `φ` at `v`. -/
@[simp, grind =]
theorem realize_toFormula {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty k) (v : Fin k → M) :
    Formula.Realize (toFormula φ) v ↔ φ.Realize Empty.elim v := by
  have h := realize_toFormulaAux k (m := 0) φ v default
  have happ : Fin.append v (default : Fin 0 → M) = v :=
    funext fun i ↦ Fin.append_left v (default : Fin 0 → M) i
  rw [happ] at h
  exact h

end BoundedFormula

/-! ### Syntactic Splitting over Separated Substructures -/

section SplitSeparated

private def termVar {L : Language.{u, v}} [L.IsRelational] {n : ℕ} :
    L.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func f _ => isEmptyElim f

private theorem termVar_eq {L : Language.{u, v}} [L.IsRelational] {n : ℕ}
    (t : L.Term (Empty ⊕ Fin n)) : t = Term.var (Sum.inr (termVar t)) := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · rfl
  | func f _ => exact isEmptyElim f

/-- Disjunction combinator for lists of `(A-formula, B-formula)` pairs. -/
@[expose] def orPairs {L : Language.{u, v}} {nA nB : ℕ}
    (L₁ L₂ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)) :
    List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB) :=
  L₁ ++ L₂

/-- Conjunction combinator for lists of `(A-formula, B-formula)` pairs. -/
@[expose] def andPairs {L : Language.{u, v}} {nA nB : ℕ}
    (L₁ L₂ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)) :
    List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB) :=
  L₁.flatMap fun p₁ ↦ L₂.map fun p₂ ↦ (p₁.1 ⊓ p₂.1, p₁.2 ⊓ p₂.2)

/-- Negation combinator for a list of `(A-formula, B-formula)` pairs. -/
@[expose] def negPairs {L : Language.{u, v}} {nA nB : ℕ} :
    List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB) →
      List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)
  | [] => [(⊤, ⊤)]
  | (γ, δ) :: rest => andPairs [(∼γ, ⊤), (⊤, ∼δ)] (negPairs rest)

/-- Subset-mask decomposition on the `A`-side for universal quantification over `A`. -/
@[expose] def subMasksLeft {L : Language.{u, v}} {nA nB : ℕ} :
    List (L.BoundedFormula Empty (nA + 1) × L.BoundedFormula Empty nB) →
      List (List (L.BoundedFormula Empty (nA + 1)) × L.BoundedFormula Empty nB)
  | [] => [([], ⊤)]
  | (γ, δ) :: rest =>
    (subMasksLeft rest).flatMap fun (Γ, Δ) ↦ [(γ :: Γ, δ ⊓ Δ), (Γ, ∼δ ⊓ Δ)]

/-- Left universal quantifier combinator over `A` for a list of `(γ, δ)` pairs. -/
@[expose] def forallLeft {L : Language.{u, v}} {nA nB : ℕ}
    (L₁ : List (L.BoundedFormula Empty (nA + 1) × L.BoundedFormula Empty nB)) :
    List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB) :=
  (subMasksLeft L₁).map fun (Γ, Δ) ↦ ((BoundedFormula.listSup Γ).all, Δ)

/-- Subset-mask decomposition on the `B`-side for universal quantification over `B`. -/
@[expose] def subMasksRight {L : Language.{u, v}} {nA nB : ℕ} :
    List (L.BoundedFormula Empty nA × L.BoundedFormula Empty (nB + 1)) →
      List (L.BoundedFormula Empty nA × List (L.BoundedFormula Empty (nB + 1)))
  | [] => [(⊤, [])]
  | (γ, δ) :: rest =>
    (subMasksRight rest).flatMap fun (Γ, Δ) ↦ [(γ ⊓ Γ, δ :: Δ), (∼γ ⊓ Γ, Δ)]

/-- Right universal quantifier combinator over `B` for a list of `(γ, δ)` pairs. -/
@[expose] def forallRight {L : Language.{u, v}} {nA nB : ℕ}
    (L₁ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty (nB + 1))) :
    List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB) :=
  (subMasksRight L₁).map fun (Γ, Δ) ↦ (Γ, (BoundedFormula.listSup Δ).all)

/-- Computable Feferman–Vaught syntactic splitting of a relational formula `φ` over two separated
substructures along a variable partition `π : Fin n → Fin nA ⊕ Fin nB`. -/
def splitSep {L : Language.{u, v}} [L.IsRelational] :
    ∀ {n nA nB : ℕ}, (Fin n → Fin nA ⊕ Fin nB) →
      L.BoundedFormula Empty n →
      List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)
  | _, _, _, _, .falsum => []
  | _, _, _, π, .equal t₁ t₂ =>
    match π (termVar t₁), π (termVar t₂) with
    | .inl j₁, .inl j₂ => [(Term.var (Sum.inr j₁) =' Term.var (Sum.inr j₂), ⊤)]
    | .inr j₁, .inr j₂ => [(⊤, Term.var (Sum.inr j₁) =' Term.var (Sum.inr j₂))]
    | _, _ => []
  | _, _, _, π, .rel (l := l) R ts =>
    match l, R, ts with
    | 0, R, _ => [(BoundedFormula.rel R (fun p ↦ Fin.elim0 p), ⊤)]
    | l + 1, R, ts =>
      let args : Fin (l + 1) → Fin _ ⊕ Fin _ := fun p ↦ π (termVar (ts p))
      if hA : ∀ p, (args p).isLeft then
        [(BoundedFormula.rel R (fun p ↦ Term.var (Sum.inr ((args p).getLeft (hA p)))), ⊤)]
      else if hB : ∀ p, (args p).isRight then
        [(⊤, BoundedFormula.rel R (fun p ↦ Term.var (Sum.inr ((args p).getRight (hB p)))))]
      else []
  | _, _, _, π, .imp φ₁ φ₂ =>
    orPairs (negPairs (splitSep π φ₁)) (splitSep π φ₂)
  | _, nA, nB, π, .all ψ =>
    let πA := Fin.snoc (Sum.map Fin.castSucc id ∘ π) (Sum.inl (Fin.last nA))
    let πB := Fin.snoc (Sum.map id Fin.castSucc ∘ π) (Sum.inr (Fin.last nB))
    andPairs (forallLeft (splitSep πA ψ)) (forallRight (splitSep πB ψ))

private def evalPairList {L : Language.{u, v}} {MA : Type*} {MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB)
    (l : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)) : Prop :=
  ∃ p ∈ l, p.1.Realize Empty.elim u ∧ p.2.Realize Empty.elim v

private theorem evalPairList_cons {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB)
    (p : L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)
    (rest : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)) :
    evalPairList u v (p :: rest) ↔
      (p.1.Realize Empty.elim u ∧ p.2.Realize Empty.elim v) ∨ evalPairList u v rest := by
  simp only [evalPairList, List.mem_cons, exists_eq_or_imp]

private theorem evalPairList_orPairs {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB)
    (L₁ L₂ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)) :
    evalPairList u v (orPairs L₁ L₂) ↔ evalPairList u v L₁ ∨ evalPairList u v L₂ := by
  simp only [evalPairList, orPairs, List.mem_append]
  aesop

private theorem evalPairList_andPairs {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB)
    (L₁ L₂ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB)) :
    evalPairList u v (andPairs L₁ L₂) ↔ evalPairList u v L₁ ∧ evalPairList u v L₂ := by
  simp only [evalPairList, andPairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, h₁, h₂⟩
    simp only [BoundedFormula.realize_inf] at h₁ h₂
    exact ⟨⟨p₁, hp₁, h₁.1, h₂.1⟩, ⟨p₂, hp₂, h₁.2, h₂.2⟩⟩
  · rintro ⟨⟨p₁, hp₁, hu₁, hv₁⟩, ⟨p₂, hp₂, hu₂, hv₂⟩⟩
    exact ⟨(p₁.1 ⊓ p₂.1, p₁.2 ⊓ p₂.2), ⟨p₁, hp₁, p₂, hp₂, rfl⟩,
      by simp [hu₁, hu₂], by simp [hv₁, hv₂]⟩

private theorem evalPairList_negPairs {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB) :
    ∀ L₁ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty nB),
      evalPairList u v (negPairs L₁) ↔ ¬ evalPairList u v L₁
  | [] => by simp [evalPairList, negPairs]
  | (γ, δ) :: rest => by
    rw [negPairs, evalPairList_andPairs, evalPairList_negPairs u v rest]
    have hhead :
        evalPairList u v [(∼γ, ⊤), (⊤, ∼δ)] ↔
          ¬ (γ.Realize Empty.elim u ∧ δ.Realize Empty.elim v) := by
      simp only [evalPairList, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨p, rfl | rfl, h1, h2⟩ <;> simp_all
      · intro h
        by_cases hγ : γ.Realize Empty.elim u
        · refine ⟨(⊤, ∼δ), Or.inr rfl, by simp, ?_⟩
          simp only [BoundedFormula.realize_not]
          exact fun hδ ↦ h ⟨hγ, hδ⟩
        · exact ⟨(∼γ, ⊤), Or.inl rfl, by simp [hγ], by simp⟩
    rw [hhead, evalPairList_cons]
    tauto

private theorem subMasksLeft_sound {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB) :
    ∀ (L₁ : List (L.BoundedFormula Empty (nA + 1) × L.BoundedFormula Empty nB))
      {Γ : List (L.BoundedFormula Empty (nA + 1))} {Δ : L.BoundedFormula Empty nB},
      (Γ, Δ) ∈ subMasksLeft L₁ → Δ.Realize Empty.elim v →
      ∀ γ ∈ Γ, ∃ p ∈ L₁, p.1 = γ ∧ p.2.Realize Empty.elim v
  | [], _, _, hmem, _, γ, hγ => by
    simp only [subMasksLeft, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩
    simp at hγ
  | (γ₀, δ₀) :: rest, Γ, Δ, hmem, hΔ, γ, hγ => by
    simp only [subMasksLeft, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨Γ', Δ'⟩, hrest, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [BoundedFormula.realize_inf] at hΔ
      rcases List.mem_cons.mp hγ with h | hγ'
      · exact ⟨(γ₀, δ₀), List.mem_cons_self, h.symm, hΔ.1⟩
      · obtain ⟨p, hp, hpeq, hpv⟩ := subMasksLeft_sound u v rest hrest hΔ.2 γ hγ'
        exact ⟨p, List.mem_cons_of_mem _ hp, hpeq, hpv⟩
    · simp only [BoundedFormula.realize_inf] at hΔ
      obtain ⟨p, hp, hpeq, hpv⟩ := subMasksLeft_sound u v rest hrest hΔ.2 γ hγ
      exact ⟨p, List.mem_cons_of_mem _ hp, hpeq, hpv⟩

private theorem subMasksLeft_complete {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB) :
    ∀ (L₁ : List (L.BoundedFormula Empty (nA + 1) × L.BoundedFormula Empty nB)),
      ∃ p ∈ subMasksLeft L₁, p.2.Realize Empty.elim v ∧
        ∀ a : MA, (∃ q ∈ L₁, q.1.Realize Empty.elim (Fin.snoc u a) ∧ q.2.Realize Empty.elim v) →
          ∃ γ ∈ p.1, γ.Realize Empty.elim (Fin.snoc u a)
  | [] => by
    refine ⟨([], ⊤), by simp [subMasksLeft], by simp, ?_⟩
    rintro a ⟨q, hq, _⟩
    simp at hq
  | (γ₀, δ₀) :: rest => by
    obtain ⟨⟨Γ, Δ⟩, hmem, hΔ, hcov⟩ := subMasksLeft_complete u v rest
    by_cases hδ : δ₀.Realize Empty.elim v
    · refine ⟨(γ₀ :: Γ, δ₀ ⊓ Δ), ?_, ?_, ?_⟩
      · simp only [subMasksLeft, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨(Γ, Δ), hmem, Or.inl rfl⟩
      · simp [hδ, hΔ]
      · rintro a ⟨q, hq, hqa, hqv⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨γ₀, List.mem_cons_self, hqa⟩
        · obtain ⟨γ, hγ, hγa⟩ := hcov a ⟨q, hq', hqa, hqv⟩
          exact ⟨γ, List.mem_cons_of_mem _ hγ, hγa⟩
    · refine ⟨(Γ, ∼δ₀ ⊓ Δ), ?_, ?_, ?_⟩
      · simp only [subMasksLeft, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨(Γ, Δ), hmem, Or.inr rfl⟩
      · simp [hδ, hΔ]
      · rintro a ⟨q, hq, hqa, hqv⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd hqv hδ
        · exact hcov a ⟨q, hq', hqa, hqv⟩

private theorem evalPairList_forallLeft {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB)
    (L₁ : List (L.BoundedFormula Empty (nA + 1) × L.BoundedFormula Empty nB)) :
    evalPairList u v (forallLeft L₁) ↔
      ∀ a : MA, evalPairList (Fin.snoc u a) v L₁ := by
  constructor
  · rintro ⟨p, hp, hΓ, hΔ⟩ a
    simp only [forallLeft, List.mem_map] at hp
    rcases hp with ⟨⟨Γ, Δ⟩, hmem, rfl⟩
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_listSup] at hΓ
    obtain ⟨γ, hγ, hγa⟩ := hΓ a
    obtain ⟨q, hq, rfl, hqv⟩ := subMasksLeft_sound u v L₁ hmem hΔ γ hγ
    exact ⟨q, hq, hγa, hqv⟩
  · intro ha
    obtain ⟨⟨Γ, Δ⟩, hmem, hΔ, hcov⟩ := subMasksLeft_complete u v L₁
    refine ⟨((BoundedFormula.listSup Γ).all, Δ), ?_, ?_, hΔ⟩
    · simp only [forallLeft, List.mem_map]
      exact ⟨(Γ, Δ), hmem, rfl⟩
    · simp only [BoundedFormula.realize_all, BoundedFormula.realize_listSup]
      intro a
      exact hcov a (ha a)

private theorem subMasksRight_sound {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB) :
    ∀ (L₁ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty (nB + 1)))
      {Γ : L.BoundedFormula Empty nA} {Δ : List (L.BoundedFormula Empty (nB + 1))},
      (Γ, Δ) ∈ subMasksRight L₁ → Γ.Realize Empty.elim u →
      ∀ δ ∈ Δ, ∃ p ∈ L₁, p.2 = δ ∧ p.1.Realize Empty.elim u
  | [], _, _, hmem, _, δ, hδ => by
    simp only [subMasksRight, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    simp at hδ
  | (γ₀, δ₀) :: rest, Γ, Δ, hmem, hΓ, δ, hδ => by
    simp only [subMasksRight, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨Γ', Δ'⟩, hrest, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [BoundedFormula.realize_inf] at hΓ
      rcases List.mem_cons.mp hδ with h | hδ'
      · exact ⟨(γ₀, δ₀), List.mem_cons_self, h.symm, hΓ.1⟩
      · obtain ⟨p, hp, hpeq, hpu⟩ := subMasksRight_sound u v rest hrest hΓ.2 δ hδ'
        exact ⟨p, List.mem_cons_of_mem _ hp, hpeq, hpu⟩
    · simp only [BoundedFormula.realize_inf] at hΓ
      obtain ⟨p, hp, hpeq, hpu⟩ := subMasksRight_sound u v rest hrest hΓ.2 δ hδ
      exact ⟨p, List.mem_cons_of_mem _ hp, hpeq, hpu⟩

private theorem subMasksRight_complete {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB) :
    ∀ (L₁ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty (nB + 1))),
      ∃ p ∈ subMasksRight L₁, p.1.Realize Empty.elim u ∧
        ∀ b : MB, (∃ q ∈ L₁, q.1.Realize Empty.elim u ∧ q.2.Realize Empty.elim (Fin.snoc v b)) →
          ∃ δ ∈ p.2, δ.Realize Empty.elim (Fin.snoc v b)
  | [] => by
    refine ⟨(⊤, []), by simp [subMasksRight], by simp, ?_⟩
    rintro b ⟨q, hq, _⟩
    simp at hq
  | (γ₀, δ₀) :: rest => by
    obtain ⟨⟨Γ, Δ⟩, hmem, hΓ, hcov⟩ := subMasksRight_complete u v rest
    by_cases hγ : γ₀.Realize Empty.elim u
    · refine ⟨(γ₀ ⊓ Γ, δ₀ :: Δ), ?_, ?_, ?_⟩
      · simp only [subMasksRight, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨(Γ, Δ), hmem, Or.inl rfl⟩
      · simp [hγ, hΓ]
      · rintro b ⟨q, hq, hqu, hqb⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨δ₀, List.mem_cons_self, hqb⟩
        · obtain ⟨δ, hδ, hδb⟩ := hcov b ⟨q, hq', hqu, hqb⟩
          exact ⟨δ, List.mem_cons_of_mem _ hδ, hδb⟩
    · refine ⟨(∼γ₀ ⊓ Γ, Δ), ?_, ?_, ?_⟩
      · simp only [subMasksRight, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨(Γ, Δ), hmem, Or.inr rfl⟩
      · simp [hγ, hΓ]
      · rintro b ⟨q, hq, hqu, hqb⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd hqu hγ
        · exact hcov b ⟨q, hq', hqu, hqb⟩

private theorem evalPairList_forallRight {L : Language.{u, v}} {MA MB : Type*}
    [L.Structure MA] [L.Structure MB] {nA nB : ℕ}
    (u : Fin nA → MA) (v : Fin nB → MB)
    (L₁ : List (L.BoundedFormula Empty nA × L.BoundedFormula Empty (nB + 1))) :
    evalPairList u v (forallRight L₁) ↔
      ∀ b : MB, evalPairList u (Fin.snoc v b) L₁ := by
  constructor
  · rintro ⟨p, hp, hΓ, hΔ⟩ b
    simp only [forallRight, List.mem_map] at hp
    rcases hp with ⟨⟨Γ, Δ⟩, hmem, rfl⟩
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_listSup] at hΔ
    obtain ⟨δ, hδ, hδb⟩ := hΔ b
    obtain ⟨q, hq, rfl, hqu⟩ := subMasksRight_sound u v L₁ hmem hΓ δ hδ
    exact ⟨q, hq, hqu, hδb⟩
  · intro hb
    obtain ⟨⟨Γ, Δ⟩, hmem, hΓ, hcov⟩ := subMasksRight_complete u v L₁
    refine ⟨(Γ, (BoundedFormula.listSup Δ).all), ?_, hΓ, ?_⟩
    · simp only [forallRight, List.mem_map]
      exact ⟨(Γ, Δ), hmem, rfl⟩
    · simp only [BoundedFormula.realize_all, BoundedFormula.realize_listSup]
      intro b
      exact hcov b (hb b)

/-- Combine a tuple `u : Fin nA → inducedSubstructure L A` and
`v : Fin nB → inducedSubstructure L B` into a tuple in `inducedSubstructure L (A ∪ B)` along a
partition `π : Fin n → Fin nA ⊕ Fin nB`. -/
@[expose] def combineSeparatedTuple {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {A B : Set M} {n nA nB : ℕ} (π : Fin n → Fin nA ⊕ Fin nB)
    (u : Fin nA → inducedSubstructure L A) (v : Fin nB → inducedSubstructure L B) :
    Fin n → inducedSubstructure L (A ∪ B) :=
  fun i ↦ match π i with
    | .inl j => ⟨(u j).1, Set.mem_union_left B (u j).2⟩
    | .inr j => ⟨(v j).1, Set.mem_union_right A (v j).2⟩

/-- Correctness of `splitSep`: realization of `φ` on the induced substructure on `A ∪ B` is
equivalent to the finite disjunction over `(γ, δ) ∈ splitSep π φ` of `γ` on `A` and `δ` on `B`. -/
theorem realize_splitSep_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]
    {A B : Set M} (hsep : SeparatedSubsets L A B) :
    ∀ {n nA nB : ℕ} (π : Fin n → Fin nA ⊕ Fin nB) (φ : L.BoundedFormula Empty n)
      (u : Fin nA → inducedSubstructure L A) (v : Fin nB → inducedSubstructure L B),
      φ.Realize Empty.elim (combineSeparatedTuple π u v) ↔
        ∃ p ∈ splitSep π φ,
          p.1.Realize Empty.elim u ∧ p.2.Realize Empty.elim v
  | _, _, _, _, .falsum, _, _ => by
    simp [splitSep, BoundedFormula.Realize]
  | _, _, _, π, .equal t₁ t₂, u, v => by
    have ht₁ := termVar_eq t₁
    have ht₂ := termVar_eq t₂
    rw [ht₁, ht₂]
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
    rw [splitSep, ← ht₁, ← ht₂]
    cases h1 : π (termVar t₁) with
    | inl j₁ =>
      cases h2 : π (termVar t₂) with
      | inl j₂ =>
        simp only [combineSeparatedTuple, h1, h2, List.mem_singleton, exists_eq_left,
          BoundedFormula.realize_top, BoundedFormula.realize_bdEqual, Term.realize_var,
          Sum.elim_inr, and_true]
        constructor <;> intro heq <;> ext <;> simpa using congrArg Subtype.val heq
      | inr j₂ =>
        simp only [combineSeparatedTuple, h1, h2, List.not_mem_nil, false_and, exists_false,
          iff_false]
        exact fun heq ↦ Set.disjoint_left.mp hsep.1 (u j₁).2 ((congrArg Subtype.val heq) ▸ (v j₂).2)
    | inr j₁ =>
      cases h2 : π (termVar t₂) with
      | inl j₂ =>
        simp only [combineSeparatedTuple, h1, h2, List.not_mem_nil, false_and, exists_false,
          iff_false]
        exact fun heq ↦ Set.disjoint_left.mp hsep.1 (u j₂).2 ((congrArg Subtype.val heq) ▸ (v j₁).2)
      | inr j₂ =>
        simp only [combineSeparatedTuple, h1, h2, List.mem_singleton, exists_eq_left,
          BoundedFormula.realize_top, BoundedFormula.realize_bdEqual, Term.realize_var,
          Sum.elim_inr, true_and]
        constructor <;> intro heq <;> ext <;> simpa using congrArg Subtype.val heq
  | _, _, _, π, .rel (l := l) R ts, u, v => by
    have hts : ∀ p, ts p = Term.var (Sum.inr (termVar (ts p))) := fun p ↦ termVar_eq (ts p)
    cases l with
    | zero =>
      simp only [splitSep, List.mem_singleton, exists_eq_left, BoundedFormula.realize_top,
        and_true]
      change Structure.RelMap R (M := M) (fun _ : Fin 0 ↦ _) ↔
        Structure.RelMap R (M := M) (fun _ : Fin 0 ↦ _)
      exact iff_of_eq (congrArg (Structure.RelMap R (M := M)) (Subsingleton.elim _ _))
    | succ l' =>
      dsimp only [splitSep]
      have hLHS :
          (BoundedFormula.rel R ts).Realize Empty.elim (combineSeparatedTuple π u v) ↔
            Structure.RelMap R
              (fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).1) := by
        simp only [BoundedFormula.Realize]
        have htr : (fun p ↦ (Term.realize (Sum.elim Empty.elim (combineSeparatedTuple π u v))
            (ts p)).1) = fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).1 := by
          ext p
          rw [hts p]
          rfl
        exact htr ▸ Iff.rfl
      rw [hLHS]
      split_ifs with hA hB
      · simp only [List.mem_singleton, exists_eq_left, BoundedFormula.realize_top, and_true]
        have hmatch : ∀ (x : Fin _ ⊕ Fin _) (hx : x.isLeft = true),
            ((match x with
              | .inl j => (⟨(u j).1, Set.mem_union_left B (u j).2⟩ :
                  inducedSubstructure L (A ∪ B))
              | .inr j => ⟨(v j).1, Set.mem_union_right A (v j).2⟩).1) =
              (u (x.getLeft hx)).1 := by
          rintro (j | j) hx
          · rfl
          · simp at hx
        have heq : (fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).1) =
            fun p ↦ (u ((π (termVar (ts p))).getLeft (hA p))).1 :=
          funext fun p ↦ hmatch (π (termVar (ts p))) (hA p)
        change Structure.RelMap R (M := M)
            (fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).1) ↔
          Structure.RelMap R (M := M) (fun p ↦ (u ((π (termVar (ts p))).getLeft (hA p))).1)
        rw [heq]
      · simp only [List.mem_singleton, exists_eq_left, BoundedFormula.realize_top, true_and]
        have hmatch : ∀ (x : Fin _ ⊕ Fin _) (hx : x.isRight = true),
            ((match x with
              | .inl j => (⟨(u j).1, Set.mem_union_left B (u j).2⟩ :
                  inducedSubstructure L (A ∪ B))
              | .inr j => ⟨(v j).1, Set.mem_union_right A (v j).2⟩).1) =
              (v (x.getRight hx)).1 := by
          rintro (j | j) hx
          · simp at hx
          · rfl
        have heq : (fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).1) =
            fun p ↦ (v ((π (termVar (ts p))).getRight (hB p))).1 :=
          funext fun p ↦ hmatch (π (termVar (ts p))) (hB p)
        change Structure.RelMap R (M := M)
            (fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).1) ↔
          Structure.RelMap R (M := M) (fun p ↦ (v ((π (termVar (ts p))).getRight (hB p))).1)
        rw [heq]
      · simp only [List.not_mem_nil, false_and, exists_false, iff_false]
        intro hrel
        have hw : ∀ p, (combineSeparatedTuple π u v (termVar (ts p))).1 ∈ A ∪ B :=
          fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).2
        rcases hsep.2 R (fun p ↦ (combineSeparatedTuple π u v (termVar (ts p))).1)
            (Nat.succ_pos l') hw hrel with hAllA | hAllB
        · apply hA
          intro p
          cases hpi : π (termVar (ts p)) with
          | inl _ => rfl
          | inr j =>
            have hmemB : (v j).1 ∈ B := (v j).2
            have hmemA : (v j).1 ∈ A := by
              have h := hAllA p
              simp only [combineSeparatedTuple, hpi] at h
              exact h
            exact False.elim (Set.disjoint_left.mp hsep.1 hmemA hmemB)
        · apply hB
          intro p
          cases hpi : π (termVar (ts p)) with
          | inl j =>
            have hmemA : (u j).1 ∈ A := (u j).2
            have hmemB : (u j).1 ∈ B := by
              have h := hAllB p
              simp only [combineSeparatedTuple, hpi] at h
              exact h
            exact False.elim (Set.disjoint_left.mp hsep.1 hmemA hmemB)
          | inr _ => rfl
  | _, _, _, π, .imp φ₁ φ₂, u, v => by
    rw [splitSep]
    change (φ₁.Realize Empty.elim (combineSeparatedTuple π u v) →
        φ₂.Realize Empty.elim (combineSeparatedTuple π u v)) ↔
      evalPairList u v (orPairs (negPairs (splitSep π φ₁)) (splitSep π φ₂))
    rw [evalPairList_orPairs, evalPairList_negPairs]
    have ih₁ := realize_splitSep_iff hsep π φ₁ u v
    have ih₂ := realize_splitSep_iff hsep π φ₂ u v
    change (φ₁.Realize Empty.elim (combineSeparatedTuple π u v) →
        φ₂.Realize Empty.elim (combineSeparatedTuple π u v)) ↔
      (¬ evalPairList u v (splitSep π φ₁)) ∨ evalPairList u v (splitSep π φ₂)
    change φ₁.Realize Empty.elim (combineSeparatedTuple π u v) ↔ evalPairList u v (splitSep π φ₁)
      at ih₁
    change φ₂.Realize Empty.elim (combineSeparatedTuple π u v) ↔ evalPairList u v (splitSep π φ₂)
      at ih₂
    tauto
  | n, nA, nB, π, .all ψ, u, v => by
    rw [splitSep]
    change (∀ x : inducedSubstructure L (A ∪ B),
        ψ.Realize Empty.elim (Fin.snoc (combineSeparatedTuple π u v) x)) ↔
      evalPairList u v (andPairs (forallLeft (splitSep _ ψ)) (forallRight (splitSep _ ψ)))
    rw [evalPairList_andPairs, evalPairList_forallLeft, evalPairList_forallRight]
    have hsplit :
        (∀ x : inducedSubstructure L (A ∪ B),
          ψ.Realize Empty.elim (Fin.snoc (combineSeparatedTuple π u v) x)) ↔
        (∀ a : inducedSubstructure L A,
          ψ.Realize Empty.elim (Fin.snoc (combineSeparatedTuple π u v)
            ⟨a.1, Set.mem_union_left B a.2⟩)) ∧
        (∀ b : inducedSubstructure L B,
          ψ.Realize Empty.elim (Fin.snoc (combineSeparatedTuple π u v)
            ⟨b.1, Set.mem_union_right A b.2⟩)) := by
      constructor
      · intro h
        exact ⟨fun a ↦ h _, fun b ↦ h _⟩
      · rintro ⟨hA, hB⟩ ⟨x, hx | hx⟩
        · exact hA ⟨x, hx⟩
        · exact hB ⟨x, hx⟩
    rw [hsplit]
    refine and_congr (forall_congr' fun a ↦ ?_) (forall_congr' fun b ↦ ?_)
    · have ihA := realize_splitSep_iff hsep
        (Fin.snoc (Sum.map Fin.castSucc id ∘ π) (Sum.inl (Fin.last nA))) ψ (Fin.snoc u a) v
      have htu :
          combineSeparatedTuple (Fin.snoc (Sum.map Fin.castSucc id ∘ π) (Sum.inl (Fin.last nA)))
              (Fin.snoc u a) v =
            Fin.snoc (combineSeparatedTuple π u v) ⟨a.1, Set.mem_union_left B a.2⟩ := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [combineSeparatedTuple]
        · intro j
          simp only [Fin.snoc_castSucc, combineSeparatedTuple, Function.comp_apply]
          cases π j <;> simp [Fin.snoc_castSucc]
      rw [htu] at ihA
      exact ihA
    · have ihB := realize_splitSep_iff hsep
        (Fin.snoc (Sum.map id Fin.castSucc ∘ π) (Sum.inr (Fin.last nB))) ψ u (Fin.snoc v b)
      have htv :
          combineSeparatedTuple (Fin.snoc (Sum.map id Fin.castSucc ∘ π) (Sum.inr (Fin.last nB)))
              u (Fin.snoc v b) =
            Fin.snoc (combineSeparatedTuple π u v) ⟨b.1, Set.mem_union_right A b.2⟩ := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [combineSeparatedTuple]
        · intro j
          simp only [Fin.snoc_castSucc, combineSeparatedTuple, Function.comp_apply]
          cases π j <;> simp [Fin.snoc_castSucc]
      rw [htv] at ihB
      exact ihB

end SplitSeparated

/-! ### Far-Ball Local Formula Decomposition -/

section FarBallDecomposition

/-- Partition of `Fin (k + 1)` sending the first `k` coordinates to `Sum.inl i` and the last
coordinate to `Sum.inr 0`. -/
@[expose] def farDecompPartition (k : ℕ) : Fin (k + 1) → Fin k ⊕ Fin 1 :=
  Fin.snoc (fun i ↦ Sum.inl i) (Sum.inr 0)

/-- Computable far-ball decomposition of a formula `α(x_0, ..., x_{k-1}, y)` into pairs of
`k`-variable and `1`-variable formulas. -/
def farDecomp {L : Language.{u, v}} [L.IsRelational] (k : ℕ)
    (α : L.Formula (Fin (k + 1))) : List (L.Formula (Fin k) × L.Formula (Fin 1)) :=
  (splitSep (farDecompPartition k) (BoundedFormula.ofFormula α)).map
    fun p ↦ (BoundedFormula.toFormula p.1, BoundedFormula.toFormula p.2)

/-- Semantic correctness of `farDecomp`: when `edist (a i) b > 2r + 1` for all `i < k`,
`α^{x̄ y, r}(ā, b)` holds if and only if some `(γ, δ) ∈ farDecomp k α` satisfies both
`γ^{x̄, r}(ā)` and `δ^{y, r}(b)`. -/
theorem realize_farDecomp_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]
    (rels : List (Σ n, L.Relations n))
    (hrels : ∀ {n : ℕ} (R : L.Relations n), ⟨n, R⟩ ∈ rels)
    {k r : ℕ} (α : L.Formula (Fin (k + 1))) (a : Fin k → M) (b : M)
    (hfar : ∀ i : Fin k, (2 * r + 1 : ℕ∞) < (gaifmanGraph L M).edist (a i) b) :
    Formula.Realize (ballRelativize rels r α) (Fin.snoc a b) ↔
      ∃ p ∈ farDecomp k α,
        Formula.Realize (ballRelativize rels r p.1) a ∧
        Formula.Realize (ballRelativize rels r p.2) ![b] := by
  let A := gaifmanTupleBall L M a r
  let B := gaifmanBall L M b r
  have hsep : SeparatedSubsets L A B :=
    separatedSubsets_gaifmanTupleBall_gaifmanBall a b r hfar
  have hunion : A ∪ B = gaifmanTupleBall L M (Fin.snoc a b) r :=
    gaifmanTupleBall_union_gaifmanBall_eq a b r
  have hBball : B = gaifmanTupleBall L M ![b] r := by
    ext x
    simp [B, mem_gaifmanTupleBall_iff, mem_gaifmanBall_iff]
  let u : Fin k → inducedSubstructure L A :=
    fun i ↦ ⟨a i, apply_mem_gaifmanTupleBall L M a r i⟩
  let v : Fin 1 → inducedSubstructure L B :=
    fun _ ↦ ⟨b, self_mem_gaifmanBall L M b r⟩
  let eAB : inducedSubstructure L (A ∪ B) ≃[L] gaifmanBallSubstructure L M (Fin.snoc a b) r :=
    { toFun := fun x ↦
        ⟨x.1, by change x.1 ∈ gaifmanTupleBall L M (Fin.snoc a b) r; rw [← hunion]; exact x.2⟩
      invFun := fun y ↦ ⟨y.1, by change y.1 ∈ A ∪ B; rw [hunion]; exact y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_fun' := fun {_} f _ ↦ isEmptyElim f
      map_rel' := fun {_} _ _ ↦ Iff.rfl }
  let eB : inducedSubstructure L B ≃[L] gaifmanBallSubstructure L M ![b] r :=
    { toFun := fun x ↦ ⟨x.1, by change x.1 ∈ gaifmanTupleBall L M ![b] r; rw [← hBball]; exact x.2⟩
      invFun := fun y ↦ ⟨y.1, by change y.1 ∈ B; rw [hBball]; exact y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_fun' := fun {_} f _ ↦ isEmptyElim f
      map_rel' := fun {_} _ _ ↦ Iff.rfl }
  let ab : Fin (k + 1) → M := Fin.snoc a b
  let snocSub : Fin (k + 1) → gaifmanBallSubstructure L M (Fin.snoc a b) r :=
    fun i ↦ ⟨ab i, apply_mem_gaifmanBallSubstructure L M ab r i⟩
  have hcomb : (⇑eAB ∘ combineSeparatedTuple (farDecompPartition k) u v) = snocSub := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Function.comp_apply, farDecompPartition, combineSeparatedTuple,
        Fin.snoc_last, snocSub, ab]
      rfl
    · intro j
      simp only [Function.comp_apply, farDecompPartition, combineSeparatedTuple,
        Fin.snoc_castSucc, snocSub, ab]
      rfl
  rw [realize_ballRelativize_formula_iff rels hrels r α (Fin.snoc a b)]
  change Formula.Realize α snocSub ↔ _
  rw [← hcomb]
  have heAB :
      Formula.Realize α (⇑eAB ∘ combineSeparatedTuple (farDecompPartition k) u v) ↔
        Formula.Realize α (combineSeparatedTuple (farDecompPartition k) u v) := by
    simpa [Formula.Realize, Subsingleton.elim (⇑eAB ∘ (default : Fin 0 → _)) default] using
      (StrongHomClass.realize_boundedFormula eAB α
        (v := combineSeparatedTuple (farDecompPartition k) u v) (xs := default))
  rw [heAB, ← BoundedFormula.realize_ofFormula,
    realize_splitSep_iff hsep (farDecompPartition k) (BoundedFormula.ofFormula α) u v]
  simp only [farDecomp, List.mem_map]
  constructor
  · rintro ⟨⟨γ, δ⟩, hmem, hγ, hδ⟩
    refine ⟨(BoundedFormula.toFormula γ, BoundedFormula.toFormula δ),
      ⟨(γ, δ), hmem, rfl⟩, ?_, ?_⟩
    · rw [realize_ballRelativize_formula_iff rels hrels r]
      exact (BoundedFormula.realize_toFormula γ u).mpr hγ
    · rw [realize_ballRelativize_formula_iff rels hrels r]
      have hvB :
          (⇑eB ∘ v) = fun i ↦ ⟨![b] i, apply_mem_gaifmanBallSubstructure L M ![b] r i⟩ := by
        ext i
        fin_cases i
        rfl
      rw [← hvB]
      have heB :
          Formula.Realize (BoundedFormula.toFormula δ) (⇑eB ∘ v) ↔
            Formula.Realize (BoundedFormula.toFormula δ) v := by
        simpa [Formula.Realize, Subsingleton.elim (⇑eB ∘ (default : Fin 0 → _)) default] using
          (StrongHomClass.realize_boundedFormula eB (BoundedFormula.toFormula δ)
            (v := v) (xs := default))
      exact heB.mpr ((BoundedFormula.realize_toFormula δ v).mpr hδ)
  · rintro ⟨⟨γ', δ'⟩, ⟨⟨γ, δ⟩, hmem, heq⟩, hγ', hδ'⟩
    have hγeq : BoundedFormula.toFormula γ = γ' := (Prod.mk.inj heq).1
    have hδeq : BoundedFormula.toFormula δ = δ' := (Prod.mk.inj heq).2
    subst hγeq hδeq
    rw [realize_ballRelativize_formula_iff rels hrels r] at hγ' hδ'
    have hvB :
        (⇑eB ∘ v) = fun i ↦ ⟨![b] i, apply_mem_gaifmanBallSubstructure L M ![b] r i⟩ := by
      ext i
      fin_cases i
      rfl
    rw [← hvB] at hδ'
    have heB :
        Formula.Realize (BoundedFormula.toFormula δ) (⇑eB ∘ v) ↔
          Formula.Realize (BoundedFormula.toFormula δ) v := by
      simpa [Formula.Realize, Subsingleton.elim (⇑eB ∘ (default : Fin 0 → _)) default] using
        (StrongHomClass.realize_boundedFormula eB (BoundedFormula.toFormula δ)
          (v := v) (xs := default))
    exact ⟨(γ, δ), hmem, (BoundedFormula.realize_toFormula γ u).mp hγ',
      (BoundedFormula.realize_toFormula δ v).mp (heB.mp hδ')⟩

end FarBallDecomposition

end PaperLib.FirstOrder.Language
