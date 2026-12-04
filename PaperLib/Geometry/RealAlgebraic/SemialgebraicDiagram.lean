/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import PaperLib.Geometry.RealAlgebraic.Dimension
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Semialgebraic Disjunctive Normal Form Representations and Diagram Complexity

Develops disjunctive normal form (DNF) representations of semialgebraic subsets of
$\mathbb{R}^n$ (`Fin n → ℝ`) as finite unions of polynomial equality-and-strict-inequality clauses,
together with their canonical polynomial-count and degree-sum diagram complexity invariants
(following Bourgain 2005, *Green's Function Estimates for Lattice Schrödinger Operators and
Applications*, Chapter 9, Definition 9.1):

- **Clauses and representations** (`RealAlgebraic.SemialgebraicClause`,
  `RealAlgebraic.SemialgebraicRep`, `RealAlgebraic.SemialgebraicClause.toSet`,
  `RealAlgebraic.SemialgebraicRep.toSet`): each clause pairs a single equality polynomial
  $p \in \mathbb{R}[X_1, \dots, X_n]$ with a finite list of strict inequality polynomials
  $q_1, \dots, q_m$, cutting out $\{x : p(x) = 0 \land \forall j,\, q_j(x) < 0\}$; a
  representation is a list of clauses whose realized set is their union.
- **Complexity invariants** (`RealAlgebraic.SemialgebraicClause.polyCount`,
  `RealAlgebraic.SemialgebraicClause.degreeSum`, `RealAlgebraic.SemialgebraicRep.polyCount`,
  `RealAlgebraic.SemialgebraicRep.degreeSum`, `RealAlgebraic.SemialgebraicRep.diagram`,
  `RealAlgebraic.semialgebraicK1`, `RealAlgebraic.semialgebraicK2`,
  `RealAlgebraic.semialgebraicDiagram`): the minimal polynomial count $k_1(S)$, minimal total
  degree sum $k_2(S)$, and diagram complexity $k_1(S) + k_2(S)$.
- **Equivalence with `TauCeti.IsSemialgebraic` and closure bounds**: exact equivalence between
  `TauCeti.IsSemialgebraic S` and existence of a `SemialgebraicRep n` realizing `S`, plus explicit
  complexity upper bounds for empty sets, ambient spaces, zero loci, strict sublevel sets, unions,
  intersections, complements, and polynomial pullbacks.
- **Separation and negative witnesses**: separation between $\emptyset$ and $\mathbb{R}^n$, and
  non-representability of the integer locus $\{x \in \mathbb{R}^1 : x_0 \in \mathbb{Z}\}$.
-/

public section

open MvPolynomial Set

namespace RealAlgebraic

/-! ### 1. Disjunctive Normal Form Semialgebraic Clauses and Representations -/

/-- A basic semialgebraic clause in $\mathbb{R}^n$, encoding one polynomial equality
$p(x) = 0$ and finitely many strict polynomial inequalities $q_1(x) < 0, \dots, q_m(x) < 0$. -/
@[ext]
structure SemialgebraicClause (n : ℕ) : Type where
  /-- The polynomial defining the equality constraint `p(x) = 0`. -/
  eqPoly : MvPolynomial (Fin n) ℝ
  /-- The list of polynomials defining the strict inequality constraints `q(x) < 0`. -/
  ltPolys : List (MvPolynomial (Fin n) ℝ)

/-- The subset of `Fin n → ℝ` cut out by a single `SemialgebraicClause n`. -/
def SemialgebraicClause.toSet {n : ℕ} (c : SemialgebraicClause n) : Set (Fin n → ℝ) :=
  {x | MvPolynomial.eval x c.eqPoly = 0 ∧ ∀ q ∈ c.ltPolys, MvPolynomial.eval x q < 0}

theorem SemialgebraicClause.toSet_def (n : ℕ) :
    (SemialgebraicClause.toSet (n := n)) = fun c ↦
      {x | MvPolynomial.eval x c.eqPoly = 0 ∧ ∀ q ∈ c.ltPolys, MvPolynomial.eval x q < 0} := by
  ext c x
  rfl

theorem SemialgebraicClause.toSet_eq {n : ℕ} (c : SemialgebraicClause n) :
    c.toSet =
      {x | MvPolynomial.eval x c.eqPoly = 0 ∧ ∀ q ∈ c.ltPolys, MvPolynomial.eval x q < 0} := by
  ext x
  rfl

@[simp]
theorem SemialgebraicClause.mem_toSet_iff {n : ℕ} (c : SemialgebraicClause n)
    (x : Fin n → ℝ) :
    x ∈ c.toSet ↔
      MvPolynomial.eval x c.eqPoly = 0 ∧ ∀ q ∈ c.ltPolys, MvPolynomial.eval x q < 0 :=
  Iff.rfl

/-- Number of polynomials in a clause, counting the equality polynomial and all strict
inequality polynomials. -/
@[expose]
def SemialgebraicClause.polyCount {n : ℕ} (c : SemialgebraicClause n) : ℕ :=
  1 + c.ltPolys.length

theorem SemialgebraicClause.polyCount_def (n : ℕ) :
    (SemialgebraicClause.polyCount (n := n)) = fun c ↦ 1 + c.ltPolys.length :=
  rfl

@[simp]
theorem SemialgebraicClause.polyCount_apply {n : ℕ} (c : SemialgebraicClause n) :
    c.polyCount = 1 + c.ltPolys.length :=
  rfl

/-- Every clause contains at least one polynomial (`c.eqPoly`). -/
theorem SemialgebraicClause.one_le_polyCount {n : ℕ} (c : SemialgebraicClause n) :
    1 ≤ c.polyCount :=
  Nat.le_add_right 1 c.ltPolys.length

/-- Sum of total degrees of all polynomials appearing in a clause. -/
@[expose]
def SemialgebraicClause.degreeSum {n : ℕ} (c : SemialgebraicClause n) : ℕ :=
  c.eqPoly.totalDegree + (c.ltPolys.map MvPolynomial.totalDegree).sum

theorem SemialgebraicClause.degreeSum_def (n : ℕ) :
    (SemialgebraicClause.degreeSum (n := n)) = fun c ↦
      c.eqPoly.totalDegree + (c.ltPolys.map MvPolynomial.totalDegree).sum :=
  rfl

@[simp]
theorem SemialgebraicClause.degreeSum_apply {n : ℕ} (c : SemialgebraicClause n) :
    c.degreeSum = c.eqPoly.totalDegree + (c.ltPolys.map MvPolynomial.totalDegree).sum :=
  rfl

/-- A disjunctive normal form representation of a semialgebraic subset of `Fin n → ℝ`,
given by a finite list of clauses whose union is the target set. -/
abbrev SemialgebraicRep (n : ℕ) : Type := List (SemialgebraicClause n)

/-- The subset of `Fin n → ℝ` realized as the union of the clauses in a `SemialgebraicRep n`. -/
def SemialgebraicRep.toSet {n : ℕ} (r : SemialgebraicRep n) : Set (Fin n → ℝ) :=
  ⋃ c ∈ r, c.toSet

theorem SemialgebraicRep.toSet_def (n : ℕ) :
    (SemialgebraicRep.toSet (n := n)) = fun r ↦ ⋃ c ∈ r, c.toSet := by
  ext r x
  simp [SemialgebraicRep.toSet]

theorem SemialgebraicRep.mem_toSet_iff_exists {n : ℕ} (r : SemialgebraicRep n)
    (x : Fin n → ℝ) :
    x ∈ SemialgebraicRep.toSet r ↔ ∃ c ∈ r, x ∈ c.toSet := by
  simp only [SemialgebraicRep.toSet, mem_iUnion, exists_prop]

@[simp]
theorem SemialgebraicRep.mem_toSet_iff {n : ℕ} (r : SemialgebraicRep n) (x : Fin n → ℝ) :
    x ∈ SemialgebraicRep.toSet r ↔ ∃ c ∈ r,
      MvPolynomial.eval x c.eqPoly = 0 ∧ ∀ q ∈ c.ltPolys, MvPolynomial.eval x q < 0 := by
  simp only [SemialgebraicRep.mem_toSet_iff_exists, SemialgebraicClause.mem_toSet_iff]

@[simp]
theorem SemialgebraicRep.toSet_nil {n : ℕ} :
    SemialgebraicRep.toSet ([] : SemialgebraicRep n) = ∅ := by
  ext x; simp

@[simp]
theorem SemialgebraicRep.toSet_cons {n : ℕ} (c : SemialgebraicClause n)
    (r : SemialgebraicRep n) :
    SemialgebraicRep.toSet (c :: r) = c.toSet ∪ SemialgebraicRep.toSet r := by
  ext x; simp

@[simp]
theorem SemialgebraicRep.toSet_append {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    SemialgebraicRep.toSet (r₁ ++ r₂) = SemialgebraicRep.toSet r₁ ∪ SemialgebraicRep.toSet r₂ := by
  ext x; simp [or_and_right, exists_or]

/-- Total number of polynomials across all clauses in a `SemialgebraicRep n`. -/
@[expose]
def SemialgebraicRep.polyCount {n : ℕ} (r : SemialgebraicRep n) : ℕ :=
  (r.map SemialgebraicClause.polyCount).sum

theorem SemialgebraicRep.polyCount_def (n : ℕ) :
    (SemialgebraicRep.polyCount (n := n)) = fun r ↦ (r.map SemialgebraicClause.polyCount).sum :=
  rfl

@[simp]
theorem SemialgebraicRep.polyCount_apply {n : ℕ} (r : SemialgebraicRep n) :
    SemialgebraicRep.polyCount r = (r.map SemialgebraicClause.polyCount).sum :=
  rfl

theorem SemialgebraicRep.polyCount_nil {n : ℕ} :
    SemialgebraicRep.polyCount ([] : SemialgebraicRep n) = 0 :=
  rfl

theorem SemialgebraicRep.polyCount_cons {n : ℕ} (c : SemialgebraicClause n)
    (r : SemialgebraicRep n) :
    SemialgebraicRep.polyCount (c :: r) = c.polyCount + SemialgebraicRep.polyCount r :=
  rfl

theorem SemialgebraicRep.polyCount_append {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    SemialgebraicRep.polyCount (r₁ ++ r₂) =
      SemialgebraicRep.polyCount r₁ + SemialgebraicRep.polyCount r₂ := by
  simp [SemialgebraicRep.polyCount]

theorem SemialgebraicRep.length_le_polyCount {n : ℕ} (r : SemialgebraicRep n) :
    r.length ≤ SemialgebraicRep.polyCount r := by
  induction r with
  | nil => simp
  | cons c r ih =>
    rw [List.length_cons, SemialgebraicRep.polyCount_cons, Nat.add_comm]
    exact Nat.add_le_add c.one_le_polyCount ih

/-- Total degree sum of all polynomials across all clauses in a `SemialgebraicRep n`. -/
@[expose]
def SemialgebraicRep.degreeSum {n : ℕ} (r : SemialgebraicRep n) : ℕ :=
  (r.map SemialgebraicClause.degreeSum).sum

theorem SemialgebraicRep.degreeSum_def (n : ℕ) :
    (SemialgebraicRep.degreeSum (n := n)) = fun r ↦ (r.map SemialgebraicClause.degreeSum).sum :=
  rfl

@[simp]
theorem SemialgebraicRep.degreeSum_apply {n : ℕ} (r : SemialgebraicRep n) :
    SemialgebraicRep.degreeSum r = (r.map SemialgebraicClause.degreeSum).sum :=
  rfl

theorem SemialgebraicRep.degreeSum_nil {n : ℕ} :
    SemialgebraicRep.degreeSum ([] : SemialgebraicRep n) = 0 :=
  rfl

theorem SemialgebraicRep.degreeSum_cons {n : ℕ} (c : SemialgebraicClause n)
    (r : SemialgebraicRep n) :
    SemialgebraicRep.degreeSum (c :: r) = c.degreeSum + SemialgebraicRep.degreeSum r :=
  rfl

theorem SemialgebraicRep.degreeSum_append {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    SemialgebraicRep.degreeSum (r₁ ++ r₂) =
      SemialgebraicRep.degreeSum r₁ + SemialgebraicRep.degreeSum r₂ := by
  simp [SemialgebraicRep.degreeSum]

/-- Diagram complexity of a representation, defined as the sum of its polynomial count and its
total degree sum. -/
@[expose]
def SemialgebraicRep.diagram {n : ℕ} (r : SemialgebraicRep n) : ℕ :=
  SemialgebraicRep.polyCount r + SemialgebraicRep.degreeSum r

theorem SemialgebraicRep.diagram_def (n : ℕ) :
    (SemialgebraicRep.diagram (n := n)) =
      fun r ↦ SemialgebraicRep.polyCount r + SemialgebraicRep.degreeSum r :=
  rfl

@[simp]
theorem SemialgebraicRep.diagram_apply {n : ℕ} (r : SemialgebraicRep n) :
    SemialgebraicRep.diagram r = SemialgebraicRep.polyCount r + SemialgebraicRep.degreeSum r :=
  rfl

theorem SemialgebraicRep.diagram_append {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    SemialgebraicRep.diagram (r₁ ++ r₂) =
      SemialgebraicRep.diagram r₁ + SemialgebraicRep.diagram r₂ := by
  simp only [SemialgebraicRep.diagram_apply, SemialgebraicRep.polyCount_append,
    SemialgebraicRep.degreeSum_append]
  omega

/-! ### 2. Boolean Operations, Polynomial Pullbacks,
  and Equivalence with `TauCeti.IsSemialgebraic` -/

/-- Every single clause cuts out a semialgebraic subset of `Fin n → ℝ`. -/
theorem SemialgebraicClause.isSemialgebraic {n : ℕ} (c : SemialgebraicClause n) :
    TauCeti.IsSemialgebraic c.toSet := by
  have hlt : TauCeti.IsSemialgebraic
      {x : Fin n → ℝ | ∀ q ∈ c.ltPolys, MvPolynomial.eval x q < 0} := by
    induction c.ltPolys with
    | nil => simp
    | cons q qs ih =>
      have hset : {x : Fin n → ℝ | ∀ q' ∈ q :: qs, MvPolynomial.eval x q' < 0} =
          {x | MvPolynomial.eval x q < 0} ∩ {x | ∀ q' ∈ qs, MvPolynomial.eval x q' < 0} := by
        ext x; simp
      rw [hset]
      exact (TauCeti.isSemialgebraic_eval_neg q).inter ih
  have hset : c.toSet =
      {x | MvPolynomial.eval x c.eqPoly = 0} ∩
        {x | ∀ q ∈ c.ltPolys, MvPolynomial.eval x q < 0} := by
    ext x; simp
  rw [hset]
  exact (TauCeti.isSemialgebraic_eval_eq_zero c.eqPoly).inter hlt

/-- Every `SemialgebraicRep n` realizes a `TauCeti.IsSemialgebraic` set. -/
theorem SemialgebraicRep.isSemialgebraic {n : ℕ} (r : SemialgebraicRep n) :
    TauCeti.IsSemialgebraic (SemialgebraicRep.toSet r) := by
  induction r with
  | nil => simp
  | cons c r ih =>
    rw [SemialgebraicRep.toSet_cons]
    exact c.isSemialgebraic.union ih

private noncomputable def clauseInter {n : ℕ} (c₁ c₂ : SemialgebraicClause n) :
    SemialgebraicClause n :=
  ⟨c₁.eqPoly ^ 2 + c₂.eqPoly ^ 2, c₁.ltPolys ++ c₂.ltPolys⟩

private lemma toSet_clauseInter {n : ℕ} (c₁ c₂ : SemialgebraicClause n) :
    (clauseInter c₁ c₂).toSet = c₁.toSet ∩ c₂.toSet := by
  ext x
  simp only [clauseInter, SemialgebraicClause.mem_toSet_iff, mem_inter_iff, map_add, map_pow,
    List.mem_append]
  have hsq : MvPolynomial.eval x c₁.eqPoly ^ 2 + MvPolynomial.eval x c₂.eqPoly ^ 2 = 0 ↔
      MvPolynomial.eval x c₁.eqPoly = 0 ∧ MvPolynomial.eval x c₂.eqPoly = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
  rw [hsq]
  refine ⟨fun ⟨⟨h1, h2⟩, hlt⟩ ↦ ⟨⟨h1, fun q hq ↦ hlt q (Or.inl hq)⟩,
    ⟨h2, fun q hq ↦ hlt q (Or.inr hq)⟩⟩, ?_⟩
  rintro ⟨⟨h1, hlt1⟩, ⟨h2, hlt2⟩⟩
  exact ⟨⟨h1, h2⟩, fun q hq ↦ hq.elim (hlt1 q) (hlt2 q)⟩

private lemma polyCount_clauseInter_le {n : ℕ} (c₁ c₂ : SemialgebraicClause n) :
    (clauseInter c₁ c₂).polyCount ≤ c₁.polyCount * c₂.polyCount := by
  simp only [clauseInter, SemialgebraicClause.polyCount_apply, List.length_append]
  nlinarith

private lemma degreeSum_clauseInter_le {n : ℕ} (c₁ c₂ : SemialgebraicClause n) :
    (clauseInter c₁ c₂).degreeSum ≤ 2 * (c₁.degreeSum + c₂.degreeSum) := by
  simp only [clauseInter, SemialgebraicClause.degreeSum_apply, List.map_append, List.sum_append]
  have hadd := MvPolynomial.totalDegree_add (c₁.eqPoly ^ 2) (c₂.eqPoly ^ 2)
  have h1 := MvPolynomial.totalDegree_pow c₁.eqPoly 2
  have h2 := MvPolynomial.totalDegree_pow c₂.eqPoly 2
  have hmax : (c₁.eqPoly ^ 2 + c₂.eqPoly ^ 2).totalDegree ≤
      2 * c₁.eqPoly.totalDegree + 2 * c₂.eqPoly.totalDegree :=
    hadd.trans (max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _)))
  omega

private noncomputable def repInter {n : ℕ} (r₁ r₂ : SemialgebraicRep n) : SemialgebraicRep n :=
  r₁.flatMap fun c₁ ↦ r₂.map fun c₂ ↦ clauseInter c₁ c₂

private lemma toSet_repInter {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    SemialgebraicRep.toSet (repInter r₁ r₂) =
      SemialgebraicRep.toSet r₁ ∩ SemialgebraicRep.toSet r₂ := by
  ext x
  simp only [repInter, SemialgebraicRep.mem_toSet_iff_exists, mem_inter_iff, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hx⟩
    rw [toSet_clauseInter] at hx
    exact ⟨⟨c₁, hc₁, hx.1⟩, ⟨c₂, hc₂, hx.2⟩⟩
  · rintro ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩
    exact ⟨clauseInter c₁ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
      (toSet_clauseInter c₁ c₂).symm ▸ ⟨hx₁, hx₂⟩⟩

private lemma length_repInter {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    (repInter r₁ r₂).length = r₁.length * r₂.length := by
  induction r₁ with
  | nil => simp [repInter]
  | cons c r₁ ih =>
    change (r₂.map (fun c₂ ↦ clauseInter c c₂) ++ repInter r₁ r₂).length =
      (r₁.length + 1) * r₂.length
    rw [List.length_append, List.length_map, ih]
    ring

private lemma polyCount_repInter_le {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    SemialgebraicRep.polyCount (repInter r₁ r₂) ≤
      SemialgebraicRep.polyCount r₁ * SemialgebraicRep.polyCount r₂ := by
  induction r₁ with
  | nil => simp [repInter]
  | cons c₁ r₁ ih =>
    have hmap : SemialgebraicRep.polyCount (r₂.map fun c₂ ↦ clauseInter c₁ c₂) ≤
        c₁.polyCount * SemialgebraicRep.polyCount r₂ := by
      clear ih
      induction r₂ with
      | nil => simp
      | cons c₂ r₂ ih₂ =>
        simp only [List.map_cons, SemialgebraicRep.polyCount_cons, Nat.mul_add]
        exact Nat.add_le_add (polyCount_clauseInter_le c₁ c₂) ih₂
    change SemialgebraicRep.polyCount ((r₂.map fun c₂ ↦ clauseInter c₁ c₂) ++ repInter r₁ r₂) ≤
      (c₁.polyCount + SemialgebraicRep.polyCount r₁) * SemialgebraicRep.polyCount r₂
    rw [SemialgebraicRep.polyCount_append, Nat.add_mul]
    exact Nat.add_le_add hmap ih

private lemma degreeSum_repInter_le {n : ℕ} (r₁ r₂ : SemialgebraicRep n) :
    SemialgebraicRep.degreeSum (repInter r₁ r₂) ≤
      2 * (r₂.length * SemialgebraicRep.degreeSum r₁ +
        r₁.length * SemialgebraicRep.degreeSum r₂) := by
  induction r₁ with
  | nil => simp [repInter]
  | cons c₁ r₁ ih =>
    have hmap : SemialgebraicRep.degreeSum (r₂.map fun c₂ ↦ clauseInter c₁ c₂) ≤
        2 * (r₂.length * c₁.degreeSum + SemialgebraicRep.degreeSum r₂) := by
      clear ih
      induction r₂ with
      | nil => simp
      | cons c₂ r₂ ih₂ =>
        simp only [List.map_cons, SemialgebraicRep.degreeSum_cons, List.length_cons]
        have hpair := degreeSum_clauseInter_le c₁ c₂
        nlinarith
    change SemialgebraicRep.degreeSum ((r₂.map fun c₂ ↦ clauseInter c₁ c₂) ++ repInter r₁ r₂) ≤
      2 * (r₂.length * (c₁.degreeSum + SemialgebraicRep.degreeSum r₁) +
        (r₁.length + 1) * SemialgebraicRep.degreeSum r₂)
    rw [SemialgebraicRep.degreeSum_append]
    nlinarith

private noncomputable def clauseCompl {n : ℕ} (c : SemialgebraicClause n) : SemialgebraicRep n :=
  [⟨0, [c.eqPoly]⟩, ⟨0, [-c.eqPoly]⟩] ++
    c.ltPolys.flatMap fun q ↦ [⟨q, []⟩, ⟨0, [-q]⟩]

private lemma toSet_clauseCompl {n : ℕ} (c : SemialgebraicClause n) :
    SemialgebraicRep.toSet (clauseCompl c) = c.toSetᶜ := by
  ext x
  simp only [clauseCompl, SemialgebraicRep.mem_toSet_iff, mem_compl_iff,
    SemialgebraicClause.mem_toSet_iff, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, List.mem_flatMap, not_and, not_forall, not_lt]
  constructor
  · rintro ⟨d, (rfl | rfl) | ⟨q, hq, rfl | rfl⟩, hd⟩
    · intro h0
      have := hd.2 c.eqPoly (List.mem_singleton_self _)
      rw [h0] at this; exact False.elim (lt_irrefl 0 this)
    · intro h0
      have := hd.2 (-c.eqPoly) (List.mem_singleton_self _)
      rw [map_neg, h0, neg_zero] at this; exact False.elim (lt_irrefl 0 this)
    · intro _
      exact ⟨q, hq, le_of_eq hd.1.symm⟩
    · intro _
      have h1 := hd.2 (-q) (List.mem_singleton_self _)
      rw [map_neg] at h1
      exact ⟨q, hq, by linarith⟩
  · intro h
    by_cases h0 : MvPolynomial.eval x c.eqPoly = 0
    · obtain ⟨q, hq, hle⟩ := h h0
      rcases eq_or_lt_of_le hle with hq0 | hqpos
      · refine ⟨⟨q, []⟩, Or.inr ⟨q, hq, Or.inl rfl⟩, hq0.symm, by simp⟩
      · refine ⟨⟨0, [-q]⟩, Or.inr ⟨q, hq, Or.inr rfl⟩, by simp, ?_⟩
        intro r hr
        rw [List.mem_singleton.mp hr, map_neg]
        linarith
    · rcases ne_iff_lt_or_gt.mp h0 with hlt | hgt
      · exact ⟨⟨0, [c.eqPoly]⟩, Or.inl (Or.inl rfl), by simp, fun r hr ↦
          (List.mem_singleton.mp hr).symm ▸ hlt⟩
      · refine ⟨⟨0, [-c.eqPoly]⟩, Or.inl (Or.inr rfl), by simp, fun r hr ↦ ?_⟩
        rw [List.mem_singleton.mp hr, map_neg]
        linarith

private lemma length_clauseCompl {n : ℕ} (c : SemialgebraicClause n) :
    (clauseCompl c).length = 2 + 2 * c.ltPolys.length := by
  simp only [clauseCompl, List.length_append, List.length_cons, List.length_nil]
  have hflat : (c.ltPolys.flatMap fun q ↦ ([⟨q, []⟩, ⟨0, [-q]⟩] : SemialgebraicRep n)).length =
      2 * c.ltPolys.length := by
    induction c.ltPolys with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  rw [hflat]

private lemma polyCount_clauseCompl_le {n : ℕ} (c : SemialgebraicClause n) :
    SemialgebraicRep.polyCount (clauseCompl c) ≤ 4 * c.polyCount := by
  simp only [clauseCompl, SemialgebraicRep.polyCount_append, SemialgebraicRep.polyCount_cons,
    SemialgebraicRep.polyCount_nil, SemialgebraicClause.polyCount_apply, List.length_cons,
    List.length_nil]
  have hflat : SemialgebraicRep.polyCount (c.ltPolys.flatMap fun q ↦ [⟨q, []⟩, ⟨0, [-q]⟩]) =
      3 * c.ltPolys.length := by
    induction c.ltPolys with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons, SemialgebraicRep.polyCount_append,
        SemialgebraicRep.polyCount_cons, SemialgebraicRep.polyCount_nil,
        SemialgebraicClause.polyCount_apply, List.length_nil, List.length_cons, ih]
      omega
  rw [hflat]
  omega

private lemma degreeSum_clauseCompl {n : ℕ} (c : SemialgebraicClause n) :
    SemialgebraicRep.degreeSum (clauseCompl c) = 2 * c.degreeSum := by
  simp only [clauseCompl, SemialgebraicRep.degreeSum_append, SemialgebraicRep.degreeSum_cons,
    SemialgebraicRep.degreeSum_nil, SemialgebraicClause.degreeSum_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, MvPolynomial.totalDegree_zero,
    MvPolynomial.totalDegree_neg, zero_add, add_zero]
  have hflat : SemialgebraicRep.degreeSum (c.ltPolys.flatMap fun q ↦ [⟨q, []⟩, ⟨0, [-q]⟩]) =
      2 * (c.ltPolys.map MvPolynomial.totalDegree).sum := by
    induction c.ltPolys with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons, SemialgebraicRep.degreeSum_append,
        SemialgebraicRep.degreeSum_cons, SemialgebraicRep.degreeSum_nil,
        SemialgebraicClause.degreeSum_apply, List.map_nil, List.sum_nil, List.map_cons,
        List.sum_cons, MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_neg, ih]
      omega
  rw [hflat]
  omega

private noncomputable def repCompl {n : ℕ} : SemialgebraicRep n → SemialgebraicRep n
  | [] => [⟨0, []⟩]
  | c :: r => repInter (clauseCompl c) (repCompl r)

private lemma toSet_repCompl {n : ℕ} (r : SemialgebraicRep n) :
    SemialgebraicRep.toSet (repCompl r) = (SemialgebraicRep.toSet r)ᶜ := by
  induction r with
  | nil =>
    ext x
    simp [repCompl]
  | cons c r ih =>
    simp only [repCompl, toSet_repInter, toSet_clauseCompl, ih, SemialgebraicRep.toSet_cons,
      compl_union]

private lemma polyCount_repCompl_le {n : ℕ} (r : SemialgebraicRep n) :
    SemialgebraicRep.polyCount (repCompl r) ≤
      (4 * SemialgebraicRep.polyCount r) ^ SemialgebraicRep.polyCount r := by
  have hgen : ∀ (L : SemialgebraicRep n) (B : ℕ), SemialgebraicRep.polyCount L ≤ B →
      SemialgebraicRep.polyCount (repCompl L) ≤ (4 * B) ^ SemialgebraicRep.polyCount L := by
    intro L B hB
    induction L with
    | nil => simp [repCompl]
    | cons c L ih =>
      rw [repCompl, SemialgebraicRep.polyCount_cons]
      have hc : 4 * c.polyCount ≤ 4 * B := by
        have : c.polyCount ≤ SemialgebraicRep.polyCount (c :: L) := by simp
        omega
      have hL : SemialgebraicRep.polyCount L ≤ B := le_trans (by simp) hB
      have hcpos : 1 ≤ c.polyCount := c.one_le_polyCount
      have hpow1 : 4 * c.polyCount ≤ (4 * B) ^ c.polyCount :=
        hc.trans (Nat.le_self_pow (Nat.ne_of_gt hcpos) (4 * B))
      calc SemialgebraicRep.polyCount (repInter (clauseCompl c) (repCompl L))
          ≤ SemialgebraicRep.polyCount (clauseCompl c) * SemialgebraicRep.polyCount (repCompl L) :=
            polyCount_repInter_le _ _
        _ ≤ (4 * c.polyCount) * (4 * B) ^ SemialgebraicRep.polyCount L :=
            Nat.mul_le_mul (polyCount_clauseCompl_le c) (ih hL)
        _ ≤ (4 * B) ^ c.polyCount * (4 * B) ^ SemialgebraicRep.polyCount L :=
            Nat.mul_le_mul_right _ hpow1
        _ = (4 * B) ^ (c.polyCount + SemialgebraicRep.polyCount L) := (pow_add _ _ _).symm
  exact hgen r (SemialgebraicRep.polyCount r) le_rfl

/-- Every `TauCeti.IsSemialgebraic` subset of `Fin n → ℝ` admits a `SemialgebraicRep n`. -/
theorem exists_rep_of_isSemialgebraic {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s :=
  TauCeti.IsSemialgebraic.induction
    (fun p ↦ ⟨[⟨p, []⟩], by ext x; simp⟩)
    (fun p ↦ ⟨[⟨0, [-p]⟩], by ext x; simp [map_neg]⟩)
    (fun _ _ ⟨r, hr⟩ ↦ ⟨repCompl r, (toSet_repCompl r).trans (congrArg compl hr)⟩)
    (fun _ _ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦
      ⟨r₁ ++ r₂, (SemialgebraicRep.toSet_append r₁ r₂).trans (congrArg₂ (· ∪ ·) hr₁ hr₂)⟩)
    hs

/-- A subset of `Fin n → ℝ` is `TauCeti.IsSemialgebraic` iff it is realized by a
`SemialgebraicRep n`. -/
theorem isSemialgebraic_iff_exists_rep {n : ℕ} {s : Set (Fin n → ℝ)} :
    TauCeti.IsSemialgebraic s ↔ ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s :=
  ⟨exists_rep_of_isSemialgebraic, fun ⟨r, hr⟩ ↦ hr ▸ r.isSemialgebraic⟩

private noncomputable def clauseBind₁ {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (c : SemialgebraicClause n) : SemialgebraicClause m :=
  ⟨MvPolynomial.bind₁ f c.eqPoly, c.ltPolys.map (MvPolynomial.bind₁ f)⟩

private noncomputable def repBind₁ {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (r : SemialgebraicRep n) : SemialgebraicRep m :=
  r.map (clauseBind₁ f)

private lemma eval_bind₁_eq {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p := by
  simp only [← MvPolynomial.coe_aeval_eq_eval]
  exact MvPolynomial.aeval_bind₁ x f p

private lemma toSet_clauseBind₁ {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (c : SemialgebraicClause n) :
    (clauseBind₁ f c).toSet = (fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (f i)) ⁻¹'
      c.toSet := by
  ext x
  simp only [clauseBind₁, SemialgebraicClause.mem_toSet_iff, mem_preimage, eval_bind₁_eq,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma toSet_repBind₁ {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (r : SemialgebraicRep n) :
    SemialgebraicRep.toSet (repBind₁ f r) =
      (fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (f i)) ⁻¹'
        SemialgebraicRep.toSet r := by
  ext x
  simp only [repBind₁, SemialgebraicRep.mem_toSet_iff_exists, mem_preimage, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
    rw [toSet_clauseBind₁] at hx
    exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    exact ⟨clauseBind₁ f c, ⟨c, hc, rfl⟩, (toSet_clauseBind₁ f c).symm ▸ hx⟩

private lemma polyCount_repBind₁ {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (r : SemialgebraicRep n) :
    SemialgebraicRep.polyCount (repBind₁ f r) = SemialgebraicRep.polyCount r := by
  induction r with
  | nil => simp [repBind₁]
  | cons c r ih =>
    simp only [repBind₁, List.map_cons, SemialgebraicRep.polyCount_cons, clauseBind₁,
      SemialgebraicClause.polyCount_apply, List.length_map] at ih ⊢
    exact congrArg _ ih

private lemma degreeSum_repBind₁_le {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (r : SemialgebraicRep n) :
    SemialgebraicRep.degreeSum (repBind₁ f r) ≤
      SemialgebraicRep.degreeSum r * (Finset.univ.sup fun i ↦ (f i).totalDegree) := by
  let D := Finset.univ.sup fun i ↦ (f i).totalDegree
  have hD : ∀ i : Fin n, (f i).totalDegree ≤ D := fun i ↦
    Finset.le_sup (f := fun j ↦ (f j).totalDegree) (Finset.mem_univ i)
  induction r with
  | nil => simp [repBind₁]
  | cons c r ih =>
    have hlt : ((c.ltPolys.map (MvPolynomial.bind₁ f)).map MvPolynomial.totalDegree).sum ≤
        (c.ltPolys.map MvPolynomial.totalDegree).sum * D := by
      induction c.ltPolys with
      | nil => simp
      | cons q qs ihq =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        exact Nat.add_le_add (MvPolynomial.totalDegree_bind₁_le hD q) ihq
    have hc : (clauseBind₁ f c).degreeSum ≤ c.degreeSum * D := by
      simp only [clauseBind₁, SemialgebraicClause.degreeSum_apply, Nat.add_mul]
      exact Nat.add_le_add (MvPolynomial.totalDegree_bind₁_le hD c.eqPoly) hlt
    change (clauseBind₁ f c).degreeSum + SemialgebraicRep.degreeSum (repBind₁ f r) ≤
      (c.degreeSum + SemialgebraicRep.degreeSum r) * D
    rw [Nat.add_mul]
    exact Nat.add_le_add hc ih

/-! ### 3. Canonical Diagram Invariants and Closure Upper Bounds -/

/-- Minimal polynomial count $k_1(S)$ over all `SemialgebraicRep n` realizing `S`
(totalized to `0` when `S` is not semialgebraic). -/
@[expose]
noncomputable def semialgebraicK1 {n : ℕ} (s : Set (Fin n → ℝ)) : ℕ :=
  sInf {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
    SemialgebraicRep.polyCount r = k}

theorem semialgebraicK1_def (n : ℕ) :
    (semialgebraicK1 (n := n)) = fun s ↦
      sInf {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
        SemialgebraicRep.polyCount r = k} :=
  rfl

theorem semialgebraicK1_apply {n : ℕ} (s : Set (Fin n → ℝ)) :
    semialgebraicK1 s = sInf {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
      SemialgebraicRep.polyCount r = k} :=
  rfl

/-- Minimal degree sum $k_2(S)$ over all `SemialgebraicRep n` realizing `S`
(totalized to `0` when `S` is not semialgebraic). -/
@[expose]
noncomputable def semialgebraicK2 {n : ℕ} (s : Set (Fin n → ℝ)) : ℕ :=
  sInf {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
    SemialgebraicRep.degreeSum r = k}

theorem semialgebraicK2_def (n : ℕ) :
    (semialgebraicK2 (n := n)) = fun s ↦
      sInf {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
        SemialgebraicRep.degreeSum r = k} :=
  rfl

theorem semialgebraicK2_apply {n : ℕ} (s : Set (Fin n → ℝ)) :
    semialgebraicK2 s = sInf {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
      SemialgebraicRep.degreeSum r = k} :=
  rfl

/-- Canonical semialgebraic diagram complexity `semialgebraicK1 s + semialgebraicK2 s`. -/
@[expose]
noncomputable def semialgebraicDiagram {n : ℕ} (s : Set (Fin n → ℝ)) : ℕ :=
  semialgebraicK1 s + semialgebraicK2 s

theorem semialgebraicDiagram_def (n : ℕ) :
    (semialgebraicDiagram (n := n)) = fun s ↦ semialgebraicK1 s + semialgebraicK2 s :=
  rfl

theorem semialgebraicDiagram_apply {n : ℕ} (s : Set (Fin n → ℝ)) :
    semialgebraicDiagram s = semialgebraicK1 s + semialgebraicK2 s :=
  rfl

/-- Any representation of `s` upper-bounds `semialgebraicK1 s`. -/
theorem semialgebraicK1_le_of_rep {n : ℕ} {s : Set (Fin n → ℝ)} (r : SemialgebraicRep n)
    (hr : SemialgebraicRep.toSet r = s) :
    semialgebraicK1 s ≤ SemialgebraicRep.polyCount r :=
  Nat.sInf_le ⟨r, hr, rfl⟩

/-- Any representation of `s` upper-bounds `semialgebraicK2 s`. -/
theorem semialgebraicK2_le_of_rep {n : ℕ} {s : Set (Fin n → ℝ)} (r : SemialgebraicRep n)
    (hr : SemialgebraicRep.toSet r = s) :
    semialgebraicK2 s ≤ SemialgebraicRep.degreeSum r :=
  Nat.sInf_le ⟨r, hr, rfl⟩

/-- Any representation of `s` upper-bounds `semialgebraicDiagram s`. -/
theorem semialgebraicDiagram_le_of_rep {n : ℕ} {s : Set (Fin n → ℝ)} (r : SemialgebraicRep n)
    (hr : SemialgebraicRep.toSet r = s) :
    semialgebraicDiagram s ≤ SemialgebraicRep.diagram r :=
  Nat.add_le_add (semialgebraicK1_le_of_rep r hr) (semialgebraicK2_le_of_rep r hr)

/-- Every semialgebraic set admits a representation achieving `semialgebraicK1 s`. -/
theorem exists_rep_polyCount_eq {n : ℕ} {s : Set (Fin n → ℝ)} (hs : TauCeti.IsSemialgebraic s) :
    ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
      SemialgebraicRep.polyCount r = semialgebraicK1 s := by
  obtain ⟨r₀, hr₀⟩ := exists_rep_of_isSemialgebraic hs
  have hne : {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
      SemialgebraicRep.polyCount r = k}.Nonempty :=
    ⟨SemialgebraicRep.polyCount r₀, r₀, hr₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Every semialgebraic set admits a representation achieving `semialgebraicK2 s`. -/
theorem exists_rep_degreeSum_eq {n : ℕ} {s : Set (Fin n → ℝ)} (hs : TauCeti.IsSemialgebraic s) :
    ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
      SemialgebraicRep.degreeSum r = semialgebraicK2 s := by
  obtain ⟨r₀, hr₀⟩ := exists_rep_of_isSemialgebraic hs
  have hne : {k | ∃ r : SemialgebraicRep n, SemialgebraicRep.toSet r = s ∧
      SemialgebraicRep.degreeSum r = k}.Nonempty :=
    ⟨SemialgebraicRep.degreeSum r₀, r₀, hr₀, rfl⟩
  exact Nat.sInf_mem hne

@[simp]
theorem semialgebraicK1_empty (n : ℕ) : semialgebraicK1 (∅ : Set (Fin n → ℝ)) = 0 :=
  Nat.eq_zero_of_le_zero (semialgebraicK1_le_of_rep [] SemialgebraicRep.toSet_nil)

@[simp]
theorem semialgebraicK2_empty (n : ℕ) : semialgebraicK2 (∅ : Set (Fin n → ℝ)) = 0 :=
  Nat.eq_zero_of_le_zero (semialgebraicK2_le_of_rep [] SemialgebraicRep.toSet_nil)

@[simp]
theorem semialgebraicDiagram_empty (n : ℕ) :
    semialgebraicDiagram (∅ : Set (Fin n → ℝ)) = 0 := by
  simp [semialgebraicDiagram_apply]

@[simp]
theorem semialgebraicK1_univ (n : ℕ) : semialgebraicK1 (Set.univ : Set (Fin n → ℝ)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine semialgebraicK1_le_of_rep [⟨0, []⟩] ?_
    ext x; simp
  · refine le_csInf ⟨1, [⟨0, []⟩], by ext x; simp, rfl⟩ ?_
    rintro k ⟨r, hr, rfl⟩
    cases r with
    | nil =>
      have h0 : (0 : Fin n → ℝ) ∈ SemialgebraicRep.toSet ([] : SemialgebraicRep n) := by
        rw [hr]; trivial
      simp at h0
    | cons c r' =>
      simpa [SemialgebraicRep.polyCount_cons] using
        Nat.le_add_right_of_le c.one_le_polyCount

@[simp]
theorem semialgebraicK2_univ (n : ℕ) : semialgebraicK2 (Set.univ : Set (Fin n → ℝ)) = 0 := by
  refine Nat.eq_zero_of_le_zero (semialgebraicK2_le_of_rep [⟨0, []⟩] ?_)
  ext x; simp

@[simp]
theorem semialgebraicDiagram_univ (n : ℕ) :
    semialgebraicDiagram (Set.univ : Set (Fin n → ℝ)) = 1 := by
  simp [semialgebraicDiagram_apply]

theorem semialgebraicK1_zeroLocus_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    semialgebraicK1 {x : Fin n → ℝ | MvPolynomial.eval x p = 0} ≤ 1 :=
  semialgebraicK1_le_of_rep [⟨p, []⟩] (by ext x; simp)

theorem semialgebraicK2_zeroLocus_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    semialgebraicK2 {x : Fin n → ℝ | MvPolynomial.eval x p = 0} ≤ p.totalDegree :=
  semialgebraicK2_le_of_rep [⟨p, []⟩] (by ext x; simp)

theorem semialgebraicDiagram_zeroLocus_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    semialgebraicDiagram {x : Fin n → ℝ | MvPolynomial.eval x p = 0} ≤ 1 + p.totalDegree :=
  Nat.add_le_add (semialgebraicK1_zeroLocus_le p) (semialgebraicK2_zeroLocus_le p)

theorem semialgebraicK1_lt_le {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    semialgebraicK1 {x : Fin n → ℝ | MvPolynomial.eval x q < 0} ≤ 2 :=
  semialgebraicK1_le_of_rep [⟨0, [q]⟩] (by ext x; simp)

theorem semialgebraicK2_lt_le {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    semialgebraicK2 {x : Fin n → ℝ | MvPolynomial.eval x q < 0} ≤ q.totalDegree := by
  have hset : SemialgebraicRep.toSet ([⟨0, [q]⟩] : SemialgebraicRep n) =
      {x : Fin n → ℝ | MvPolynomial.eval x q < 0} := by
    ext x; simp
  exact (semialgebraicK2_le_of_rep [⟨0, [q]⟩] hset).trans (by simp)

theorem semialgebraicDiagram_lt_le {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    semialgebraicDiagram {x : Fin n → ℝ | MvPolynomial.eval x q < 0} ≤ 2 + q.totalDegree :=
  Nat.add_le_add (semialgebraicK1_lt_le q) (semialgebraicK2_lt_le q)

theorem semialgebraicK1_union_le {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (ht : TauCeti.IsSemialgebraic t) :
    semialgebraicK1 (s ∪ t) ≤ semialgebraicK1 s + semialgebraicK1 t := by
  obtain ⟨r₁, hr₁, hk₁⟩ := exists_rep_polyCount_eq hs
  obtain ⟨r₂, hr₂, hk₂⟩ := exists_rep_polyCount_eq ht
  calc semialgebraicK1 (s ∪ t)
      ≤ SemialgebraicRep.polyCount (r₁ ++ r₂) :=
        semialgebraicK1_le_of_rep (r₁ ++ r₂) (by rw [SemialgebraicRep.toSet_append, hr₁, hr₂])
    _ = semialgebraicK1 s + semialgebraicK1 t := by
        rw [SemialgebraicRep.polyCount_append, hk₁, hk₂]

theorem semialgebraicK2_union_le {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (ht : TauCeti.IsSemialgebraic t) :
    semialgebraicK2 (s ∪ t) ≤ semialgebraicK2 s + semialgebraicK2 t := by
  obtain ⟨r₁, hr₁, hk₁⟩ := exists_rep_degreeSum_eq hs
  obtain ⟨r₂, hr₂, hk₂⟩ := exists_rep_degreeSum_eq ht
  calc semialgebraicK2 (s ∪ t)
      ≤ SemialgebraicRep.degreeSum (r₁ ++ r₂) :=
        semialgebraicK2_le_of_rep (r₁ ++ r₂) (by rw [SemialgebraicRep.toSet_append, hr₁, hr₂])
    _ = semialgebraicK2 s + semialgebraicK2 t := by
        rw [SemialgebraicRep.degreeSum_append, hk₁, hk₂]

theorem semialgebraicDiagram_union_le {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (ht : TauCeti.IsSemialgebraic t) :
    semialgebraicDiagram (s ∪ t) ≤ semialgebraicDiagram s + semialgebraicDiagram t := by
  have h1 := semialgebraicK1_union_le hs ht
  have h2 := semialgebraicK2_union_le hs ht
  simp only [semialgebraicDiagram_apply]
  omega

private lemma eval_eq_const_of_totalDegree_eq_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree = 0) (x : Fin n → ℝ) :
    MvPolynomial.eval x p = MvPolynomial.eval 0 p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp]
  simp

private noncomputable def dropConstClause {n : ℕ} (c : SemialgebraicClause n) :
    SemialgebraicClause n :=
  ⟨c.eqPoly, c.ltPolys.filter fun q ↦ decide (q.totalDegree ≠ 0)⟩

private lemma exists_normalized_rep_degreeSum_le {n : ℕ} (r : SemialgebraicRep n)
    (hne : SemialgebraicRep.toSet r ≠ Set.univ) :
    ∃ r' : SemialgebraicRep n, SemialgebraicRep.toSet r' = SemialgebraicRep.toSet r ∧
      SemialgebraicRep.degreeSum r' ≤ SemialgebraicRep.degreeSum r ∧
      r'.length ≤ SemialgebraicRep.degreeSum r' ∧
      ∀ c ∈ r', 1 ≤ c.degreeSum ∧ c.ltPolys.length ≤ c.degreeSum := by
  classical
  induction r with
  | nil =>
    exact ⟨[], rfl, le_rfl, le_rfl, fun _ h ↦ by cases h⟩
  | cons c r ih =>
    have hrne : SemialgebraicRep.toSet r ≠ Set.univ := fun huniv ↦ hne (by
      rw [SemialgebraicRep.toSet_cons, huniv, union_univ])
    obtain ⟨r', hr'set, hr'deg, hr'len, hr'c⟩ := ih hrne
    by_cases hdrop :
        (c.eqPoly.totalDegree = 0 ∧ MvPolynomial.eval 0 c.eqPoly ≠ 0) ∨
          (∃ q ∈ c.ltPolys, q.totalDegree = 0 ∧ 0 ≤ MvPolynomial.eval 0 q)
    · have hcempty : c.toSet = ∅ := by
        ext x
        simp only [SemialgebraicClause.mem_toSet_iff, mem_empty_iff_false, iff_false, not_and,
          not_forall, not_lt]
        rcases hdrop with ⟨hp0, hpne⟩ | ⟨q, hq, hq0, hqge⟩
        · intro hx0
          exact False.elim (hpne ((eval_eq_const_of_totalDegree_eq_zero hp0 x).symm.trans hx0))
        · intro _
          exact ⟨q, hq, (eval_eq_const_of_totalDegree_eq_zero hq0 x).symm ▸ hqge⟩
      refine ⟨r', ?_, ?_, hr'len, hr'c⟩
      · rw [SemialgebraicRep.toSet_cons, hcempty, empty_union, hr'set]
      · exact hr'deg.trans (by simp)
    · push Not at hdrop
      let c' : SemialgebraicClause n := dropConstClause c
      have hc'set : c'.toSet = c.toSet := by
        ext x
        simp only [c', dropConstClause, SemialgebraicClause.mem_toSet_iff, List.mem_filter,
          decide_eq_true_eq]
        refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq ↦ h q hq.1⟩
        by_cases hq0 : q.totalDegree = 0
        · rw [eval_eq_const_of_totalDegree_eq_zero hq0 x]
          exact hdrop.2 q hq hq0
        · exact h q ⟨hq, hq0⟩
      have hqs'_len : c'.ltPolys.length ≤ (c'.ltPolys.map MvPolynomial.totalDegree).sum := by
        have hpos : ∀ q ∈ c'.ltPolys, 1 ≤ q.totalDegree := fun q hq ↦ by
          have hq' := (List.mem_filter.mp hq).2
          simp only [decide_eq_true_eq] at hq'
          omega
        generalize hL : c'.ltPolys = L at hpos ⊢
        clear hL
        induction L with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hpos q List.mem_cons_self
          have h2 := ihq fun q' hq' ↦ hpos q' (List.mem_cons_of_mem q hq')
          omega
      have hqs'_sum : (c'.ltPolys.map MvPolynomial.totalDegree).sum ≤
          (c.ltPolys.map MvPolynomial.totalDegree).sum := by
        change ((c.ltPolys.filter fun q ↦ decide (q.totalDegree ≠ 0)).map
          MvPolynomial.totalDegree).sum ≤ (c.ltPolys.map MvPolynomial.totalDegree).sum
        induction c.ltPolys with
        | nil => simp
        | cons q qs ihq =>
          by_cases hq0 : q.totalDegree = 0
          · rw [List.filter_cons_of_neg (by simp [hq0]), List.map_cons, List.sum_cons, hq0,
              zero_add]
            exact ihq
          · rw [List.filter_cons_of_pos (by simp [hq0])]
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add_left ihq _
      have hc'deg_le : c'.degreeSum ≤ c.degreeSum := by
        simp only [c', dropConstClause, SemialgebraicClause.degreeSum_apply]
        exact Nat.add_le_add_left hqs'_sum _
      have hc'len : c'.ltPolys.length ≤ c'.degreeSum :=
        hqs'_len.trans (Nat.le_add_left _ _)
      have hc'pos : 1 ≤ c'.degreeSum := by
        by_contra! hzero
        have hdeg0 : c'.degreeSum = 0 := by omega
        have hp0 : c.eqPoly.totalDegree = 0 := by
          simp only [c', dropConstClause, SemialgebraicClause.degreeSum_apply] at hdeg0
          omega
        have hlen0 : c'.ltPolys.length = 0 := le_antisymm (hdeg0 ▸ hc'len) (Nat.zero_le _)
        have hqs0 : c'.ltPolys = [] := List.eq_nil_of_length_eq_zero hlen0
        have hc'univ : c'.toSet = Set.univ := by
          ext x
          simp only [SemialgebraicClause.mem_toSet_iff, hqs0, List.not_mem_nil, false_implies,
            implies_true, and_true, mem_univ, iff_true]
          change MvPolynomial.eval x c.eqPoly = 0
          rw [eval_eq_const_of_totalDegree_eq_zero hp0 x]
          by_contra hne0
          exact hne0 (hdrop.1 hp0)
        apply hne
        rw [SemialgebraicRep.toSet_cons, ← hc'set, hc'univ, univ_union]
      refine ⟨c' :: r', ?_, ?_, ?_, ?_⟩
      · rw [SemialgebraicRep.toSet_cons, hc'set, hr'set, SemialgebraicRep.toSet_cons]
      · simp only [SemialgebraicRep.degreeSum_cons]
        exact Nat.add_le_add hc'deg_le hr'deg
      · simp only [List.length_cons, SemialgebraicRep.degreeSum_cons]
        omega
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨hc'pos, hc'len⟩
        · exact hr'c d hd'

theorem semialgebraicK1_inter_le {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (ht : TauCeti.IsSemialgebraic t) :
    semialgebraicK1 (s ∩ t) ≤ semialgebraicK1 s * semialgebraicK1 t := by
  obtain ⟨r₁, hr₁, hk₁⟩ := exists_rep_polyCount_eq hs
  obtain ⟨r₂, hr₂, hk₂⟩ := exists_rep_polyCount_eq ht
  calc semialgebraicK1 (s ∩ t)
      ≤ SemialgebraicRep.polyCount (repInter r₁ r₂) :=
        semialgebraicK1_le_of_rep (repInter r₁ r₂) (by rw [toSet_repInter, hr₁, hr₂])
    _ ≤ SemialgebraicRep.polyCount r₁ * SemialgebraicRep.polyCount r₂ :=
        polyCount_repInter_le r₁ r₂
    _ = semialgebraicK1 s * semialgebraicK1 t := by rw [hk₁, hk₂]

theorem semialgebraicDiagram_inter_le {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (ht : TauCeti.IsSemialgebraic t) :
    semialgebraicDiagram (s ∩ t) ≤ 4 * semialgebraicDiagram s * semialgebraicDiagram t := by
  by_cases hsu : s = Set.univ
  · subst hsu
    rw [univ_inter, semialgebraicDiagram_univ]
    nlinarith
  by_cases htu : t = Set.univ
  · subst htu
    rw [inter_univ, semialgebraicDiagram_univ]
    nlinarith
  obtain ⟨r₁, hr₁, hk₁⟩ := exists_rep_degreeSum_eq hs
  obtain ⟨r₂, hr₂, hk₂⟩ := exists_rep_degreeSum_eq ht
  obtain ⟨r₁', hr₁'set, hr₁'deg, hr₁'len, _⟩ :=
    exists_normalized_rep_degreeSum_le r₁ (hr₁.symm ▸ hsu)
  obtain ⟨r₂', hr₂'set, hr₂'deg, hr₂'len, _⟩ :=
    exists_normalized_rep_degreeSum_le r₂ (hr₂.symm ▸ htu)
  have hk2_inter : semialgebraicK2 (s ∩ t) ≤ 4 * semialgebraicK2 s * semialgebraicK2 t := by
    have hdeg1 : SemialgebraicRep.degreeSum r₁' ≤ semialgebraicK2 s := hr₁'deg.trans_eq hk₁
    have hdeg2 : SemialgebraicRep.degreeSum r₂' ≤ semialgebraicK2 t := hr₂'deg.trans_eq hk₂
    calc semialgebraicK2 (s ∩ t)
        ≤ SemialgebraicRep.degreeSum (repInter r₁' r₂') :=
          semialgebraicK2_le_of_rep (repInter r₁' r₂')
            (by rw [toSet_repInter, hr₁'set, hr₂'set, hr₁, hr₂])
      _ ≤ 2 * (r₂'.length * SemialgebraicRep.degreeSum r₁' +
            r₁'.length * SemialgebraicRep.degreeSum r₂') := degreeSum_repInter_le r₁' r₂'
      _ ≤ 2 * (semialgebraicK2 t * semialgebraicK2 s + semialgebraicK2 s * semialgebraicK2 t) := by
          gcongr
          · exact hr₂'len.trans hdeg2
          · exact hr₁'len.trans hdeg1
      _ = 4 * semialgebraicK2 s * semialgebraicK2 t := by ring
  have hk1_inter := semialgebraicK1_inter_le hs ht
  simp only [semialgebraicDiagram_apply]
  nlinarith

theorem semialgebraicK1_compl_le {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    semialgebraicK1 sᶜ ≤ (4 * semialgebraicK1 s) ^ semialgebraicK1 s := by
  obtain ⟨r, hr, hk⟩ := exists_rep_polyCount_eq hs
  calc semialgebraicK1 sᶜ
      ≤ SemialgebraicRep.polyCount (repCompl r) :=
        semialgebraicK1_le_of_rep (repCompl r) (by rw [toSet_repCompl, hr])
    _ ≤ (4 * SemialgebraicRep.polyCount r) ^ SemialgebraicRep.polyCount r :=
        polyCount_repCompl_le r
    _ = (4 * semialgebraicK1 s) ^ semialgebraicK1 s := by rw [hk]

theorem semialgebraicK2_compl_le {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    semialgebraicK2 sᶜ ≤ semialgebraicK2 s * (8 * semialgebraicK2 s) ^ semialgebraicK2 s := by
  by_cases hsu : s = Set.univ
  · subst hsu; simp
  obtain ⟨r, hr, hk⟩ := exists_rep_degreeSum_eq hs
  obtain ⟨r', hr'set, hr'deg, hr'len, hr'c⟩ :=
    exists_normalized_rep_degreeSum_le r (hr.symm ▸ hsu)
  let K := semialgebraicK2 s
  have hK_deg : SemialgebraicRep.degreeSum r' ≤ K := hr'deg.trans_eq hk
  have hgen : ∀ L : SemialgebraicRep n, SemialgebraicRep.degreeSum L ≤ K →
      (∀ c ∈ L, 1 ≤ c.degreeSum ∧ c.ltPolys.length ≤ c.degreeSum) →
      (repCompl L).length ≤ (4 * K) ^ L.length ∧
        SemialgebraicRep.degreeSum (repCompl L) ≤ L.length * (8 * K) ^ L.length := by
    intro L hLK hLc
    induction L with
    | nil => simp [repCompl]
    | cons c L ih =>
      have hc1 : 1 ≤ c.degreeSum := (hLc c List.mem_cons_self).1
      have hclen : c.ltPolys.length ≤ c.degreeSum := (hLc c List.mem_cons_self).2
      have hL_deg : SemialgebraicRep.degreeSum L ≤ K := by
        simp only [SemialgebraicRep.degreeSum_cons] at hLK
        omega
      have hK_c : c.degreeSum ≤ K := by
        simp only [SemialgebraicRep.degreeSum_cons] at hLK
        omega
      obtain ⟨ih_len, ih_deg⟩ := ih hL_deg fun d hd ↦ hLc d (List.mem_cons_of_mem c hd)
      have hcc_len : (clauseCompl c).length ≤ 4 * K := by
        rw [length_clauseCompl]; omega
      have hcc_deg : SemialgebraicRep.degreeSum (clauseCompl c) ≤ 2 * K := by
        rw [degreeSum_clauseCompl]; omega
      have h48 : (4 * K) ^ L.length ≤ (8 * K) ^ L.length := Nat.pow_le_pow_left (by omega) _
      refine ⟨?_, ?_⟩
      · rw [repCompl, length_repInter, List.length_cons, pow_succ']
        exact Nat.mul_le_mul hcc_len ih_len
      · rw [repCompl, List.length_cons]
        have hstep := degreeSum_repInter_le (clauseCompl c) (repCompl L)
        have hterm1 : 2 * ((repCompl L).length * SemialgebraicRep.degreeSum (clauseCompl c)) ≤
            (8 * K) ^ (L.length + 1) := by
          calc 2 * ((repCompl L).length * SemialgebraicRep.degreeSum (clauseCompl c))
              ≤ 2 * ((4 * K) ^ L.length * (2 * K)) := by gcongr
            _ = (4 * K) * (4 * K) ^ L.length := by ring
            _ ≤ (8 * K) * (8 * K) ^ L.length := Nat.mul_le_mul (by omega) h48
            _ = (8 * K) ^ (L.length + 1) := (pow_succ' _ _).symm
        have hterm2 : 2 * ((clauseCompl c).length * SemialgebraicRep.degreeSum (repCompl L)) ≤
            L.length * (8 * K) ^ (L.length + 1) := by
          calc 2 * ((clauseCompl c).length * SemialgebraicRep.degreeSum (repCompl L))
              ≤ 2 * ((4 * K) * (L.length * (8 * K) ^ L.length)) := by gcongr
            _ = L.length * ((8 * K) * (8 * K) ^ L.length) := by ring
            _ = L.length * (8 * K) ^ (L.length + 1) := by rw [← pow_succ']
        linarith [hstep]
  obtain ⟨_, hdeg⟩ := hgen r' hK_deg hr'c
  have hr'len_K : r'.length ≤ K := hr'len.trans hK_deg
  have hpow_le : (8 * K) ^ r'.length ≤ (8 * K) ^ K := by
    by_cases hK0 : K = 0
    · have : r'.length = 0 := by omega
      simp [hK0, this]
    · exact Nat.pow_le_pow_right (by omega) hr'len_K
  calc semialgebraicK2 sᶜ
      ≤ SemialgebraicRep.degreeSum (repCompl r') :=
        semialgebraicK2_le_of_rep (repCompl r') (by rw [toSet_repCompl, hr'set, hr])
    _ ≤ r'.length * (8 * K) ^ r'.length := hdeg
    _ ≤ K * (8 * K) ^ K := Nat.mul_le_mul hr'len_K hpow_le

theorem semialgebraicDiagram_compl_le {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    semialgebraicDiagram sᶜ ≤
      (semialgebraicDiagram s + 1) * (8 * semialgebraicDiagram s) ^ semialgebraicDiagram s := by
  let D := semialgebraicDiagram s
  have hk1 := semialgebraicK1_compl_le hs
  have hk2 := semialgebraicK2_compl_le hs
  have hk1D : semialgebraicK1 s ≤ D := Nat.le_add_right _ _
  have hk2D : semialgebraicK2 s ≤ D := Nat.le_add_left _ _
  have hpow1 : (4 * semialgebraicK1 s) ^ semialgebraicK1 s ≤ (8 * D) ^ D := by
    by_cases hD0 : D = 0
    · have hk10 : semialgebraicK1 s = 0 := by omega
      simp [hD0, hk10]
    · calc (4 * semialgebraicK1 s) ^ semialgebraicK1 s
          ≤ (8 * D) ^ semialgebraicK1 s := Nat.pow_le_pow_left (by omega) _
        _ ≤ (8 * D) ^ D := Nat.pow_le_pow_right (by omega) hk1D
  have hpow2 : semialgebraicK2 s * (8 * semialgebraicK2 s) ^ semialgebraicK2 s ≤
    D * (8 * D) ^ D := by
    by_cases hD0 : D = 0
    · have hk20 : semialgebraicK2 s = 0 := by omega
      simp [hD0, hk20]
    · exact Nat.mul_le_mul hk2D ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) hk2D))
  calc semialgebraicDiagram sᶜ
      = semialgebraicK1 sᶜ + semialgebraicK2 sᶜ := semialgebraicDiagram_apply sᶜ
    _ ≤ (4 * semialgebraicK1 s) ^ semialgebraicK1 s +
          semialgebraicK2 s * (8 * semialgebraicK2 s) ^ semialgebraicK2 s :=
        Nat.add_le_add hk1 hk2
    _ ≤ (8 * D) ^ D + D * (8 * D) ^ D := Nat.add_le_add hpow1 hpow2
    _ = (D + 1) * (8 * D) ^ D := by ring

theorem semialgebraicK1_preimage_eval_le {n m : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (f : Fin n → MvPolynomial (Fin m) ℝ) :
    semialgebraicK1 ((fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (f i)) ⁻¹' s) ≤
      semialgebraicK1 s := by
  obtain ⟨r, hr, hk⟩ := exists_rep_polyCount_eq hs
  calc semialgebraicK1 ((fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (f i)) ⁻¹' s)
      ≤ SemialgebraicRep.polyCount (repBind₁ f r) :=
        semialgebraicK1_le_of_rep (repBind₁ f r) (by rw [toSet_repBind₁, hr])
    _ = semialgebraicK1 s := by rw [polyCount_repBind₁, hk]

theorem semialgebraicK2_preimage_eval_le {n m : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (f : Fin n → MvPolynomial (Fin m) ℝ) :
    semialgebraicK2 ((fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (f i)) ⁻¹' s) ≤
      semialgebraicK2 s * (Finset.univ.sup fun i ↦ (f i).totalDegree) := by
  obtain ⟨r, hr, hk⟩ := exists_rep_degreeSum_eq hs
  calc semialgebraicK2 ((fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (f i)) ⁻¹' s)
      ≤ SemialgebraicRep.degreeSum (repBind₁ f r) :=
        semialgebraicK2_le_of_rep (repBind₁ f r) (by rw [toSet_repBind₁, hr])
    _ ≤ SemialgebraicRep.degreeSum r * (Finset.univ.sup fun i ↦ (f i).totalDegree) :=
        degreeSum_repBind₁_le f r
    _ = semialgebraicK2 s * (Finset.univ.sup fun i ↦ (f i).totalDegree) := by rw [hk]

theorem semialgebraicDiagram_preimage_eval_le {n m : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (f : Fin n → MvPolynomial (Fin m) ℝ) :
    semialgebraicDiagram ((fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (f i)) ⁻¹' s) ≤
      semialgebraicDiagram s * (1 + Finset.univ.sup fun i ↦ (f i).totalDegree) := by
  have hk1 := semialgebraicK1_preimage_eval_le hs f
  have hk2 := semialgebraicK2_preimage_eval_le hs f
  simp only [semialgebraicDiagram_apply]
  nlinarith

/-! ### 4. Basic Separation and Non-Representability Witnesses -/

/-- Separation witness: the empty set has diagram `0`, whereas `Set.univ` has diagram `1`. -/
theorem semialgebraicDiagram_empty_vs_univ (n : ℕ) :
    semialgebraicDiagram (∅ : Set (Fin n → ℝ)) = 0 ∧
      1 ≤ semialgebraicDiagram (Set.univ : Set (Fin n → ℝ)) := by
  simp

/-- Negative witness: the integer locus `{x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k}` admits no
`SemialgebraicRep 1`. -/
theorem not_exists_semialgebraicRep_setOf_exists_int_fin_one :
    ¬ ∃ r : SemialgebraicRep 1,
      SemialgebraicRep.toSet r = {x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k} :=
  fun ⟨r, hr⟩ ↦ TauCeti.not_isSemialgebraic_setOf_exists_int_fin_one (hr ▸ r.isSemialgebraic)

/-- Totalized complexity witness: because `{x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k}` has no
`SemialgebraicRep 1`, `semialgebraicDiagram` defaults to `0` on it. -/
theorem semialgebraicDiagram_setOf_exists_int_fin_one :
    semialgebraicDiagram {x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k} = 0 := by
  have hemp1 : {k | ∃ r : SemialgebraicRep 1,
      SemialgebraicRep.toSet r = {x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k} ∧
        SemialgebraicRep.polyCount r = k} = ∅ := by
    ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, hr, -⟩
    exact not_exists_semialgebraicRep_setOf_exists_int_fin_one ⟨r, hr⟩
  have hemp2 : {k | ∃ r : SemialgebraicRep 1,
      SemialgebraicRep.toSet r = {x : Fin 1 → ℝ | ∃ k : ℤ, x 0 = k} ∧
        SemialgebraicRep.degreeSum r = k} = ∅ := by
    ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, hr, -⟩
    exact not_exists_semialgebraicRep_setOf_exists_int_fin_one ⟨r, hr⟩
  rw [semialgebraicDiagram_apply, semialgebraicK1_apply, semialgebraicK2_apply, hemp1, hemp2,
    Nat.sInf_empty]

end RealAlgebraic

end
