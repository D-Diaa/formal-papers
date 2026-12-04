module

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Combinatorics.BooleanFunction.CertificateSwitching

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate-Complexity Tail Bounds under Independent Block Projections

This module proves a general tail bound on the 1-certificate complexity of a width-`W` CNF formula
under a product of `K` independent single-free-leaf block projections (`BlockProj`). Whenever every
width-`W` DNF supported on `r` blocks (`1 ≤ r ≤ W`) accepts and is sensitive to all `r` blocks
with probability at most `2 ^ (-γ * r)` uniformly over free values, the probability that the
projected CNF accepts a fixed input `z` with 1-certificate complexity exceeding `q` is at most
`∑_{Λ = ⌈(q+1)/(2W+1)⌉}^K 2 ^ (-(γ - 2 log₂ K) * Λ)`.

## Main definitions

* `PaperLib.BooleanFunction.BlockProj`: single-block projection with one free leaf and fixed values
  on all other leaves.
* `PaperLib.BooleanFunction.applyBlockProjs`, `PaperLib.BooleanFunction.projectClause`,
  `PaperLib.BooleanFunction.projectCNF`: applying and projecting CNFs through block projections.
* `PaperLib.BooleanFunction.clauseBlockSupport`, `PaperLib.BooleanFunction.clauseSatSet`:
  block support `B(c)` and satisfying coordinate set `S(c)` of a clause.
* `PaperLib.BooleanFunction.flipOn`, `PaperLib.BooleanFunction.IsSensitiveOnBlocks`: block
  sensitivity for DNF formulas.

## Main results

* `PaperLib.BooleanFunction.isOneCertificate_projectCNF_iff`: transversal characterization of
  1-certificates of a projected CNF.
* `PaperLib.BooleanFunction.card_disjoint_families_le`: at most `K ^ (2 * Λ)` families of pairwise
  disjoint nonempty subsets of `Fin K` have union cardinality `Λ`.
* `PaperLib.BooleanFunction.certOne_tail_of_sensitivity_bound`: certificate-complexity tail bound
  under independent single-free-leaf block projections.

## References

* J. Håstad, B. Rossman, R. A. Servedio, and L.-Y. Tan, *An average-case depth hierarchy theorem
  for Boolean circuits*, J. ACM 64 (2017), no. 5, Art. 35, doi:10.1145/3095799.
* H. Buhrman and R. de Wolf, *Complexity measures and decision tree complexity: a survey*,
  Theor. Comput. Sci. 288 (2002), 21–43, doi:10.1016/S0304-3975(01)00144-X.
-/

public section

namespace PaperLib

namespace BooleanFunction

open Cslib Cslib.Logic.PL Finset

/-! ### Block projections and the certificate tail bound -/

/-- A single-block projection on a leaf index set `L`: fixes every leaf other than `freeLeaf` to
the Boolean value `fixed ℓ`, leaving `freeLeaf` carrying the block's free variable. -/
@[ext]
structure BlockProj (L : Type*) where
  /-- The unique free leaf of the block. -/
  freeLeaf : L
  /-- The fixed Boolean assignment to all leaves of the block. -/
  fixed : L → Bool

instance {L : Type*} [Fintype L] [DecidableEq L] : Fintype (BlockProj L) :=
  Fintype.ofEquiv (L × (L → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.freeLeaf, p.fixed)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Apply a single-block projection `p` with free-variable value `b` to leaf `ℓ`. -/
@[expose] def BlockProj.apply {L : Type*} [DecidableEq L] (p : BlockProj L) (b : Bool) (ℓ : L) :
    Bool :=
  if ℓ = p.freeLeaf then b else p.fixed ℓ

@[simp] theorem BlockProj.apply_freeLeaf {L : Type*} [DecidableEq L] (p : BlockProj L) (b : Bool) :
    p.apply b p.freeLeaf = b := by
  simp [BlockProj.apply]

/-- Evaluating a single-block projection at any leaf distinct from `freeLeaf` returns `fixed`. -/
theorem BlockProj.apply_of_ne {L : Type*} [DecidableEq L] (p : BlockProj L) (b : Bool) {ℓ : L}
    (h : ℓ ≠ p.freeLeaf) : p.apply b ℓ = p.fixed ℓ := by
  simp [BlockProj.apply, h]

/-- Conditional expression for `BlockProj.apply` on an arbitrary leaf `ℓ`. -/
theorem BlockProj.apply_eq_ite {L : Type*} [DecidableEq L] (p : BlockProj L) (b : Bool) (ℓ : L) :
    p.apply b ℓ = if ℓ = p.freeLeaf then b else p.fixed ℓ := rfl

/-- Apply a `K`-block projection `ρ` to a free-value vector `z : Fin K → Bool`, producing a
Boolean assignment on all block leaves `Fin K × L`. -/
@[expose] def applyBlockProjs {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (z : Fin K → Bool) (x : Fin K × L) : Bool :=
  (ρ x.1).apply (z x.1) x.2

@[simp] theorem applyBlockProjs_mk {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (z : Fin K → Bool) (i : Fin K) (ℓ : L) :
    applyBlockProjs ρ z (i, ℓ) = (ρ i).apply (z i) ℓ := rfl

/-- Pointwise evaluation of `applyBlockProjs` on a block-leaf pair `x`. -/
theorem applyBlockProjs_eq {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (z : Fin K → Bool) (x : Fin K × L) :
    applyBlockProjs ρ z x = (ρ x.1).apply (z x.1) x.2 := rfl

/-- Project a clause on `Fin K × L` through a `K`-block projection `ρ` into a clause on `Fin K`:
each literal on `(i, ℓ)` with `ℓ = (ρ i).freeLeaf` becomes a literal on `i`, while fixed leaves
either satisfy the clause (returning `none`) or are dropped. -/
@[expose] def projectClause {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (c : Clause (Fin K × L)) : Option (Clause (Fin K)) :=
  let rec
    /-- Recursive worker projecting literals of a block clause through `ρ`. -/
    go : Clause (Fin K × L) → Option (Clause (Fin K))
    | [] => some []
    | l :: ls =>
      if l.1.2 = (ρ l.1.1).freeLeaf then
        if (l.1.1, !l.2) ∈ (go ls |>.getD []) then none
        else
          match go ls with
          | none => none
          | some c' =>
            if (l.1.1, l.2) ∈ c' then some c' else some ((l.1.1, l.2) :: c')
      else
        if ((ρ l.1.1).fixed l.1.2 == l.2) then none else go ls
  go c

/-- Project a CNF on `Fin K × L` through a `K`-block projection `ρ` into a normalized CNF on
`Fin K`, deleting satisfied clauses. -/
@[expose] def projectCNF {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (Ψ : CNF (Fin K × L)) : CNF (Fin K) :=
  Ψ.filterMap (projectClause ρ)

@[simp] theorem projectCNF_nil {K : ℕ} {L : Type*} [DecidableEq L] (ρ : Fin K → BlockProj L) :
    projectCNF ρ ([] : CNF (Fin K × L)) = [] := rfl

/-- Membership of a projected clause in `projectCNF ρ Ψ`. -/
theorem mem_projectCNF_iff {K : ℕ} {L : Type*} [DecidableEq L] {ρ : Fin K → BlockProj L}
    {Ψ : CNF (Fin K × L)} {c' : Clause (Fin K)} :
    c' ∈ projectCNF ρ Ψ ↔ ∃ c ∈ Ψ, projectClause ρ c = some c' :=
  List.mem_filterMap

private theorem projectClause_go_eval {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (c : Clause (Fin K × L)) (z : Fin K → Bool) :
    (match projectClause.go ρ c with
      | none => true
      | some c' => Clause.eval z c') = Clause.eval (applyBlockProjs ρ z) c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    unfold projectClause.go
    by_cases hfree : l.1.2 = (ρ l.1.1).freeLeaf
    · simp only [hfree, ↓reduceIte]
      have hlit : Literal.eval (applyBlockProjs ρ z) l = Literal.eval z (l.1.1, l.2) := by
        simp [Literal.eval, applyBlockProjs, BlockProj.apply, hfree]
      cases hgo : projectClause.go ρ ls with
      | none =>
        rw [hgo] at ih
        simp only [Option.getD_none, List.not_mem_nil, ↓reduceIte]
        rw [Clause.eval_cons, ← ih, Bool.or_true]
      | some c' =>
        rw [hgo] at ih
        simp only [Option.getD_some]
        by_cases hcontra : (l.1.1, !l.2) ∈ c'
        · simp only [hcontra, ↓reduceIte]
          rw [Clause.eval_cons, hlit, ← ih]
          cases hzl : Literal.eval z (l.1.1, l.2)
          · have hc' : Clause.eval z c' = true := by
              rw [Clause.eval_eq_true_iff]
              refine ⟨(l.1.1, !l.2), hcontra, ?_⟩
              simp only [Literal.eval, beq_eq_false_iff_ne] at hzl
              cases h1 : z l.1.1 <;> cases h2 : l.2 <;> simp_all
            simp [hc']
          · simp
        · simp only [hcontra, ↓reduceIte]
          by_cases hmem : (l.1.1, l.2) ∈ c'
          · simp only [hmem, ↓reduceIte]
            rw [Clause.eval_cons, hlit, ← ih]
            cases hzl : Literal.eval z (l.1.1, l.2)
            · simp
            · have hc' : Clause.eval z c' = true := by
                rw [Clause.eval_eq_true_iff]
                exact ⟨(l.1.1, l.2), hmem, (Literal.eval_eq_true_iff z _).mp hzl⟩
              simp [hc']
          · simp only [hmem, ↓reduceIte, Clause.eval_cons, hlit, ← ih]
    · simp only [hfree, ↓reduceIte]
      have hlit : Literal.eval (applyBlockProjs ρ z) l = ((ρ l.1.1).fixed l.1.2 == l.2) := by
        simp [Literal.eval, applyBlockProjs, BlockProj.apply, hfree]
      cases hfx : ((ρ l.1.1).fixed l.1.2 == l.2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Clause.eval_cons, hlit, hfx, Bool.false_or, ih]
      · simp only [↓reduceIte]
        rw [Clause.eval_cons, hlit, hfx, Bool.true_or]

theorem eval_projectCNF {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (Ψ : CNF (Fin K × L)) (z : Fin K → Bool) :
    (projectCNF ρ Ψ).eval z = Ψ.eval (applyBlockProjs ρ z) := by
  induction Ψ with
  | nil => rfl
  | cons c Ψ ih =>
    simp only [projectCNF, List.filterMap_cons]
    have hc := projectClause_go_eval ρ c z
    cases hsub : projectClause ρ c with
    | none =>
      dsimp only
      change (match projectClause.go ρ c with | none => true | some c' => _) = _ at hc
      rw [show projectClause.go ρ c = none from hsub] at hc
      rw [CNF.eval_cons, ← hc, Bool.true_and]
      exact ih
    | some c' =>
      dsimp only
      change (match projectClause.go ρ c with | none => true | some c' => _) = _ at hc
      rw [show projectClause.go ρ c = some c' from hsub] at hc
      rw [CNF.eval_cons, CNF.eval_cons, ← hc]
      exact congrArg (Clause.eval z c' && ·) ih

private theorem projectClause_go_no_contra {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (c : Clause (Fin K × L)) {c' : Clause (Fin K)}
    (h : projectClause.go ρ c = some c') {l : Literal (Fin K)} (hl : l ∈ c') :
    (l.1, !l.2) ∉ c' := by
  induction c generalizing c' with
  | nil =>
    simp only [projectClause.go, Option.some.injEq] at h; subst h; simp at hl
  | cons l₀ ls ih =>
    unfold projectClause.go at h
    by_cases hfree : l₀.1.2 = (ρ l₀.1.1).freeLeaf
    · simp only [hfree, ↓reduceIte] at h
      cases hgo : projectClause.go ρ ls with
      | none => rw [hgo] at h; simp at h
      | some c'' =>
        rw [hgo] at h
        simp only [Option.getD_some] at h
        by_cases hcontra : (l₀.1.1, !l₀.2) ∈ c''
        · simp [hcontra] at h
        · simp only [hcontra, ↓reduceIte] at h
          by_cases hm : (l₀.1.1, l₀.2) ∈ c''
          · simp only [hm, ↓reduceIte, Option.some.injEq] at h
            subst h; exact ih hgo hl
          · simp only [hm, ↓reduceIte, Option.some.injEq] at h
            subst h
            intro hc
            rcases List.mem_cons.mp hl with rfl | hl'
            · rcases List.mem_cons.mp hc with hc0 | hc'
              · have h2 : (!l₀.2) = l₀.2 := (Prod.mk.inj hc0).2
                cases h2' : l₀.2 <;> simp [h2'] at h2
              · exact hcontra hc'
            · rcases List.mem_cons.mp hc with hc0 | hc'
              · have h1 : l.1 = l₀.1.1 := (Prod.mk.inj hc0).1
                have h2 : (!l.2) = l₀.2 := (Prod.mk.inj hc0).2
                have heq : (l₀.1.1, !l₀.2) = l := Prod.ext h1.symm (by rw [← h2]; simp)
                exact hcontra (heq ▸ hl')
              · exact ih hgo hl' hc'
    · simp only [hfree, ↓reduceIte] at h
      by_cases hfx : ((ρ l₀.1.1).fixed l₀.1.2 == l₀.2) = true
      · simp [hfx] at h
      · simp only [hfx] at h
        exact ih h hl

/-- The block support `B(c) ⊆ Fin K` of an original clause `c` on `Fin K × L`. -/
@[expose] def clauseBlockSupport {K : ℕ} {L : Type*} (c : Clause (Fin K × L)) : Finset (Fin K) :=
  (c.map fun l => l.1.1).toFinset

theorem card_clauseBlockSupport_le {K : ℕ} {L : Type*} (c : Clause (Fin K × L)) :
    (clauseBlockSupport c).card ≤ c.length :=
  (List.toFinset_card_le _).trans (by simp)

/-- The set `S(c) ⊆ Fin K` of coordinates on which a projected clause `c` is satisfied at `z`. -/
@[expose] def clauseSatSet {K : ℕ} (z : Fin K → Bool) (c : Clause (Fin K)) : Finset (Fin K) :=
  (c.filter fun l => Literal.eval z l).map Prod.fst |>.toFinset

theorem mem_clauseSatSet_iff {K : ℕ} {z : Fin K → Bool} {c : Clause (Fin K)} {i : Fin K} :
    i ∈ clauseSatSet z c ↔ ∃ b : Bool, (i, b) ∈ c ∧ z i = b := by
  simp only [clauseSatSet, List.mem_toFinset, List.mem_map, List.mem_filter, Literal.eval,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨j, b⟩, ⟨hm, hzb⟩, rfl⟩; exact ⟨b, hm, hzb⟩
  · rintro ⟨b, hm, hzb⟩; exact ⟨(i, b), ⟨hm, hzb⟩, rfl⟩

theorem clauseSatSet_subset_blockSupport {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (z : Fin K → Bool) {c : Clause (Fin K × L)} {c' : Clause (Fin K)}
    (h : projectClause ρ c = some c') :
    clauseSatSet z c' ⊆ clauseBlockSupport c := by
  have hmem : ∀ {l : Literal (Fin K)}, l ∈ c' → l.1 ∈ clauseBlockSupport c := by
    induction c generalizing c' with
    | nil =>
      intro l hl
      simp only [projectClause, projectClause.go, Option.some.injEq] at h
      subst h; simp at hl
    | cons l₀ ls ih =>
      intro l hl
      change projectClause.go ρ (l₀ :: ls) = some c' at h
      unfold projectClause.go at h
      by_cases hfree : l₀.1.2 = (ρ l₀.1.1).freeLeaf
      · simp only [hfree, ↓reduceIte] at h
        cases hgo : projectClause.go ρ ls with
        | none => rw [hgo] at h; simp at h
        | some c'' =>
          rw [hgo] at h; simp only [Option.getD_some] at h
          by_cases hcontra : (l₀.1.1, !l₀.2) ∈ c''
          · simp [hcontra] at h
          · simp only [hcontra, ↓reduceIte] at h
            by_cases hm : (l₀.1.1, l₀.2) ∈ c''
            · simp only [hm, ↓reduceIte, Option.some.injEq] at h
              subst h
              have := ih hgo hl
              simp only [clauseBlockSupport, List.map_cons, List.toFinset_cons]
              exact Finset.mem_insert_of_mem this
            · simp only [hm, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [clauseBlockSupport, List.map_cons, List.toFinset_cons]
              rcases List.mem_cons.mp hl with rfl | hl'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (ih hgo hl')
      · simp only [hfree, ↓reduceIte] at h
        by_cases hfx : ((ρ l₀.1.1).fixed l₀.1.2 == l₀.2) = true
        · simp [hfx] at h
        · simp only [hfx] at h
          simp only [clauseBlockSupport, List.map_cons, List.toFinset_cons]
          exact Finset.mem_insert_of_mem (ih h hl)
  intro i hi
  obtain ⟨b, hb, _⟩ := mem_clauseSatSet_iff.mp hi
  exact hmem hb

theorem card_clauseSatSet_le {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (z : Fin K → Bool) {c : Clause (Fin K × L)} {c' : Clause (Fin K)}
    (h : projectClause ρ c = some c') :
    (clauseSatSet z c').card ≤ c.length :=
  (Finset.card_le_card (clauseSatSet_subset_blockSupport ρ z h)).trans
    (card_clauseBlockSupport_le c)

/-- **Transversal characterization of 1-certificates**: a set `A ⊆ Fin K` is
a 1-certificate of a normalized projected CNF `H = projectCNF ρ Ψ` at `z` (with `H.eval z = true`)
if and only if `A` meets `clauseSatSet z c'` for every surviving clause `c' ∈ H`. -/
theorem isOneCertificate_projectCNF_iff {K : ℕ} {L : Type*} [DecidableEq L]
    (ρ : Fin K → BlockProj L) (Ψ : CNF (Fin K × L)) (z : Fin K → Bool)
    (hz : (projectCNF ρ Ψ).eval z = true) (A : Finset (Fin K)) :
    IsOneCertificate (projectCNF ρ Ψ).eval z A ↔
      ∀ c' ∈ projectCNF ρ Ψ, (A ∩ clauseSatSet z c').Nonempty := by
  constructor
  · intro hA c' hc'
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    -- Build an assignment `z'` agreeing with `z` on `A` that falsifies `c'`
    let z' : Fin K → Bool := fun i =>
      if i ∈ A then z i else if (i, false) ∈ c' then true else false
    have hagree : ∀ i ∈ A, z' i = z i := fun i hi => by simp [z', hi]
    have htrue := hA.eval_of_agree hagree
    rw [CNF.eval_eq_true_iff] at htrue
    have hc'true := htrue c' hc'
    rw [Clause.eval_eq_true_iff] at hc'true
    obtain ⟨l, hl, hzl⟩ := hc'true
    have hnotA : l.1 ∉ A := by
      intro hmem
      have hz'l : z' l.1 = z l.1 := hagree l.1 hmem
      rw [hz'l] at hzl
      have hsat : l.1 ∈ clauseSatSet z c' := mem_clauseSatSet_iff.mpr ⟨l.2, hl, hzl⟩
      have : l.1 ∈ A ∩ clauseSatSet z c' := Finset.mem_inter.mpr ⟨hmem, hsat⟩
      rw [hdisj] at this; simp at this
    simp only [z', hnotA, ↓reduceIte] at hzl
    simp only [projectCNF, List.mem_filterMap] at hc'
    obtain ⟨c₀, _, hsub⟩ := hc'
    cases hl2 : l.2
    · rw [hl2] at hzl
      have hmemf : (l.1, false) ∈ c' := hl2 ▸ hl
      simp [hmemf] at hzl
    · rw [hl2] at hzl
      have hnof : (l.1, false) ∉ c' := by
        have hcontra := projectClause_go_no_contra ρ c₀ hsub hl
        simpa [hl2] using hcontra
      simp [hnof] at hzl
  · intro hmeet
    refine IsOneCertificate.of_forall_agree hz fun z' hagree => ?_
    rw [CNF.eval_eq_true_iff]
    intro c' hc'
    obtain ⟨i, hi⟩ := hmeet c' hc'
    rw [Finset.mem_inter] at hi
    obtain ⟨b, hb, hzb⟩ := mem_clauseSatSet_iff.mp hi.2
    rw [Clause.eval_eq_true_iff]
    exact ⟨(i, b), hb, by rw [hagree i hi.1, hzb]⟩

/-- Flip the coordinates of `z` belonging to `U`. -/
@[expose] def flipOn {K : ℕ} (z : Fin K → Bool) (U : Finset (Fin K)) (i : Fin K) : Bool :=
  if i ∈ U then !z i else z i

@[simp] theorem flipOn_mem {K : ℕ} (z : Fin K → Bool) {U : Finset (Fin K)} {i : Fin K}
    (hi : i ∈ U) : flipOn z U i = !z i := by
  simp [flipOn, hi]

@[simp] theorem flipOn_notMem {K : ℕ} (z : Fin K → Bool) {U : Finset (Fin K)} {i : Fin K}
    (hi : i ∉ U) : flipOn z U i = z i := by
  simp [flipOn, hi]

/-- Coordinate evaluation of `flipOn z {i}` at `i`. -/
theorem flipOn_singleton_self {K : ℕ} (z : Fin K → Bool) (i : Fin K) :
    flipOn z {i} i = !z i := by
  simp [flipOn]

/-- Coordinate evaluation of `flipOn z {i}` off `i`. -/
theorem flipOn_singleton_of_ne {K : ℕ} (z : Fin K → Bool) {i j : Fin K} (h : j ≠ i) :
    flipOn z {i} j = z j := by
  simp [flipOn, h]

/-- Conditional expression for `flipOn` at coordinate `i`. -/
theorem flipOn_eq_ite {K : ℕ} (z : Fin K → Bool) (U : Finset (Fin K)) (i : Fin K) :
    flipOn z U i = if i ∈ U then !z i else z i := rfl

/-- A DNF `Φ` on the leaves of blocks in `U` (indexed by `Fin K × L`) accepts `x` and is
**sensitive at `x` to every block in `U`**: flipping the free variable of any single block `i ∈ U`
changes `Φ` from `true` to `false`. -/
@[expose] def IsSensitiveOnBlocks {K : ℕ} {L : Type*} [DecidableEq L]
    (Φ : DNF (Fin K × L)) (ρ : Fin K → BlockProj L) (z : Fin K → Bool)
    (U : Finset (Fin K)) : Prop :=
  Φ.eval (applyBlockProjs ρ z) = true ∧
    ∀ i ∈ U, Φ.eval (applyBlockProjs ρ (flipOn z {i})) = false

instance instDecidableIsSensitiveOnBlocks {K : ℕ} {L : Type*} [DecidableEq L]
    (Φ : DNF (Fin K × L)) (ρ : Fin K → BlockProj L) (z : Fin K → Bool)
    (U : Finset (Fin K)) : Decidable (IsSensitiveOnBlocks Φ ρ z U) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Characterization of block sensitivity of `Φ` on `U`. -/
theorem isSensitiveOnBlocks_iff {K : ℕ} {L : Type*} [DecidableEq L]
    {Φ : DNF (Fin K × L)} {ρ : Fin K → BlockProj L} {z : Fin K → Bool}
    {U : Finset (Fin K)} :
    IsSensitiveOnBlocks Φ ρ z U ↔
      Φ.eval (applyBlockProjs ρ z) = true ∧
        ∀ i ∈ U, Φ.eval (applyBlockProjs ρ (flipOn z {i})) = false :=
  Iff.rfl

/-- Count of families `𝒰` of pairwise disjoint nonempty subsets of `Fin K` whose union has exact
cardinality `Λ` is bounded by `K ^ (2 * Λ)`. -/
theorem card_disjoint_families_le {K Λ : ℕ} (hΛ : Λ ≤ K) :
    (Finset.univ.filter fun 𝒰 : Finset (Finset (Fin K)) =>
      (∀ U ∈ 𝒰, U.Nonempty) ∧
      (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ≠ V → Disjoint U V) ∧
      (𝒰.biUnion id).card = Λ).card ≤ K ^ (2 * Λ) := by
  classical
  -- Map each valid family `𝒰` injectively into `(Fin Λ → Fin K) × (Fin Λ → Fin Λ)`:
  -- sorted enumeration of `𝒰.biUnion id` together with the index of the first element of each part!
  let Fset := Finset.univ.filter fun 𝒰 : Finset (Finset (Fin K)) =>
    (∀ U ∈ 𝒰, U.Nonempty) ∧ (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ≠ V → Disjoint U V) ∧
    (𝒰.biUnion id).card = Λ
  by_cases hK : K = 0
  · subst hK
    have hΛ0 : Λ = 0 := by omega
    subst hΛ0
    have hsub : Fset ⊆ {∅} := by
      intro 𝒰 h𝒰
      simp only [Finset.mem_singleton]
      by_contra hne
      obtain ⟨U, hU⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨x, _⟩ := (Finset.mem_filter.mp h𝒰).2.1 U hU
      exact Fin.elim0 x
    calc Fset.card ≤ ({∅} : Finset (Finset (Finset (Fin 0)))).card := Finset.card_le_card hsub
      _ = 1 := by simp
      _ = 0 ^ (2 * 0) := by simp
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK
  let enc (𝒰 : Finset (Finset (Fin K))) : (Fin Λ → Fin K) × (Fin Λ → Fin Λ) :=
    if h : 𝒰 ∈ Fset then
      let S := 𝒰.biUnion id
      have hcard : S.card = Λ := (Finset.mem_filter.mp h).2.2.2
      let e : Fin Λ ≃o S := S.orderIsoOfFin hcard
      let f : Fin Λ → Fin K := fun j => (e j).1
      let g : Fin Λ → Fin Λ := fun j =>
        if hex : ∃ U ∈ 𝒰, (e j).1 ∈ U then
          let U := hex.choose
          have hU : U ∈ 𝒰 := hex.choose_spec.1
          have hne : U.Nonempty := (Finset.mem_filter.mp h).2.1 U hU
          let m := U.min' hne
          have hmS : m ∈ S := Finset.mem_biUnion.mpr ⟨U, hU, U.min'_mem hne⟩
          e.symm ⟨m, hmS⟩
        else
          j
      (f, g)
    else
      (fun _ => ⟨0, hKpos⟩, fun j => j)
  have hinj : Set.InjOn enc (Fset : Set (Finset (Finset (Fin K)))) := by
    intro 𝒰₁ h₁ 𝒰₂ h₂ heq
    have h₁' : 𝒰₁ ∈ Fset := h₁
    have h₂' : 𝒰₂ ∈ Fset := h₂
    have hcard1 : (𝒰₁.biUnion id).card = Λ := (Finset.mem_filter.mp h₁').2.2.2
    have hcard2 : (𝒰₂.biUnion id).card = Λ := (Finset.mem_filter.mp h₂').2.2.2
    have hne1 := (Finset.mem_filter.mp h₁').2.1
    have hne2 := (Finset.mem_filter.mp h₂').2.1
    have hdisj1 := (Finset.mem_filter.mp h₁').2.2.1
    have hdisj2 := (Finset.mem_filter.mp h₂').2.2.1
    have hf : (enc 𝒰₁).1 = (enc 𝒰₂).1 := congrArg Prod.fst heq
    have hg : (enc 𝒰₁).2 = (enc 𝒰₂).2 := congrArg Prod.snd heq
    let e₁ : Fin Λ ≃o 𝒰₁.biUnion id := (𝒰₁.biUnion id).orderIsoOfFin hcard1
    let e₂ : Fin Λ ≃o 𝒰₂.biUnion id := (𝒰₂.biUnion id).orderIsoOfFin hcard2
    have henc1 : ∀ j, (enc 𝒰₁).1 j = (e₁ j).1 := fun j => by
      dsimp only [enc]; rw [dite_eq_left h₁']
    have henc2 : ∀ j, (enc 𝒰₂).1 j = (e₂ j).1 := fun j => by
      dsimp only [enc]; rw [dite_eq_left h₂']
    have hS : 𝒰₁.biUnion id = 𝒰₂.biUnion id := by
      ext x
      constructor
      · intro hx
        let j := e₁.symm ⟨x, hx⟩
        have hfj := congrFun hf j
        rw [henc1, henc2] at hfj
        have hx1 : (e₁ j).1 = x := by simp [j]
        rw [← hx1, hfj]
        exact (e₂ j).2
      · intro hx
        let j := e₂.symm ⟨x, hx⟩
        have hfj := congrFun hf j
        rw [henc1, henc2] at hfj
        have hx2 : (e₂ j).1 = x := by simp [j]
        rw [← hx2, ← hfj]
        exact (e₁ j).2
    -- Show every element of `𝒰₁.biUnion id` has the same equivalence class in `𝒰₁` and `𝒰₂`
    have hclass : ∀ j : Fin Λ,
        ∀ U₁ ∈ 𝒰₁, (e₁ j).1 ∈ U₁ → ∀ U₂ ∈ 𝒰₂, (e₂ j).1 ∈ U₂ →
          U₁ = U₂ := by
      -- First prove `e₁ j = e₂ j` as values in `Fin K`
      have he_eq : ∀ j : Fin Λ, (e₁ j).1 = (e₂ j).1 := fun j => by
        have hfj := congrFun hf j
        rwa [henc1, henc2] at hfj
      -- Helper: for any `j`, `g` maps `j` to the index of `U.min'`
      have hg1 : ∀ (j : Fin Λ) {U : Finset (Fin K)} (hU : U ∈ 𝒰₁) (hjU : (e₁ j).1 ∈ U),
          ((e₁ ((enc 𝒰₁).2 j)).1) = U.min' (hne1 U hU) := by
        intro j U hU hjU
        have hex : ∃ U' ∈ 𝒰₁, (e₁ j).1 ∈ U' := ⟨U, hU, hjU⟩
        have hch : hex.choose = U := by
          by_contra hne
          have hd := hdisj1 _ hex.choose_spec.1 _ hU hne
          exact Finset.disjoint_left.mp hd hex.choose_spec.2 hjU
        have hval : (enc 𝒰₁).2 j =
            e₁.symm ⟨hex.choose.min' (hne1 _ hex.choose_spec.1),
              Finset.mem_biUnion.mpr ⟨hex.choose, hex.choose_spec.1,
                hex.choose.min'_mem (hne1 _ hex.choose_spec.1)⟩⟩ := by
          dsimp only [enc]
          rw [dite_eq_left h₁']
          dsimp only
          rw [dite_eq_left hex]
        rw [hval, OrderIso.apply_symm_apply]
        have hmin : ∀ (V : Finset (Fin K)) (hV : V.Nonempty), V = U →
            V.min' hV = U.min' (hne1 U hU) := by rintro _ _ rfl; rfl
        exact hmin _ (hne1 _ hex.choose_spec.1) hch
      have hg2 : ∀ (j : Fin Λ) {U : Finset (Fin K)} (hU : U ∈ 𝒰₂) (hjU : (e₂ j).1 ∈ U),
          ((e₂ ((enc 𝒰₂).2 j)).1) = U.min' (hne2 U hU) := by
        intro j U hU hjU
        have hex : ∃ U' ∈ 𝒰₂, (e₂ j).1 ∈ U' := ⟨U, hU, hjU⟩
        have hch : hex.choose = U := by
          by_contra hne
          have hd := hdisj2 _ hex.choose_spec.1 _ hU hne
          exact Finset.disjoint_left.mp hd hex.choose_spec.2 hjU
        have hval : (enc 𝒰₂).2 j =
            e₂.symm ⟨hex.choose.min' (hne2 _ hex.choose_spec.1),
              Finset.mem_biUnion.mpr ⟨hex.choose, hex.choose_spec.1,
                hex.choose.min'_mem (hne2 _ hex.choose_spec.1)⟩⟩ := by
          dsimp only [enc]
          rw [dite_eq_left h₂']
          dsimp only
          rw [dite_eq_left hex]
        rw [hval, OrderIso.apply_symm_apply]
        have hmin : ∀ (V : Finset (Fin K)) (hV : V.Nonempty), V = U →
            V.min' hV = U.min' (hne2 U hU) := by rintro _ _ rfl; rfl
        exact hmin _ (hne2 _ hex.choose_spec.1) hch
      intro j U₁ hU₁ hj1 U₂ hU₂ hj2
      ext x
      constructor
      · intro hx
        have hxS : x ∈ 𝒰₁.biUnion id := Finset.mem_biUnion.mpr ⟨U₁, hU₁, hx⟩
        let k := e₁.symm ⟨x, hxS⟩
        have hkx : (e₁ k).1 = x := by simp [k]
        have hkx2 : (e₂ k).1 = x := (he_eq k).symm.trans hkx
        have hxS2 : x ∈ 𝒰₂.biUnion id := hS ▸ hxS
        obtain ⟨U₂', hU₂', hx₂'⟩ := Finset.mem_biUnion.mp hxS2
        have hmin_eq : U₂'.min' (hne2 U₂' hU₂') = U₂.min' (hne2 U₂ hU₂) := by
          calc U₂'.min' (hne2 U₂' hU₂')
              = (e₂ ((enc 𝒰₂).2 k)).1 := (hg2 k hU₂' (hkx2.symm ▸ hx₂')).symm
            _ = (e₁ ((enc 𝒰₁).2 k)).1 := by rw [← hg, ← he_eq]
            _ = U₁.min' (hne1 U₁ hU₁) := hg1 k hU₁ (hkx.symm ▸ hx)
            _ = (e₁ ((enc 𝒰₁).2 j)).1 := (hg1 j hU₁ hj1).symm
            _ = (e₂ ((enc 𝒰₂).2 j)).1 := by rw [hg, he_eq]
            _ = U₂.min' (hne2 U₂ hU₂) := hg2 j hU₂ hj2
        have hUeq : U₂' = U₂ := by
          by_contra hne
          have hd := hdisj2 _ hU₂' _ hU₂ hne
          have hm1 : U₂'.min' (hne2 U₂' hU₂') ∈ U₂' := U₂'.min'_mem (hne2 U₂' hU₂')
          have hm2 : U₂'.min' (hne2 U₂' hU₂') ∈ U₂ := hmin_eq ▸ U₂.min'_mem (hne2 U₂ hU₂)
          exact Finset.disjoint_left.mp hd hm1 hm2
        exact hUeq ▸ hx₂'
      · intro hx
        have hxS2 : x ∈ 𝒰₂.biUnion id := Finset.mem_biUnion.mpr ⟨U₂, hU₂, hx⟩
        have hxS1 : x ∈ 𝒰₁.biUnion id := hS.symm ▸ hxS2
        let k := e₂.symm ⟨x, hxS2⟩
        have hkx2 : (e₂ k).1 = x := by simp [k]
        have hkx1 : (e₁ k).1 = x := (he_eq k).trans hkx2
        obtain ⟨U₁', hU₁', hx₁'⟩ := Finset.mem_biUnion.mp hxS1
        have hmin_eq : U₁'.min' (hne1 U₁' hU₁') = U₁.min' (hne1 U₁ hU₁) := by
          calc U₁'.min' (hne1 U₁' hU₁')
              = (e₁ ((enc 𝒰₁).2 k)).1 := (hg1 k hU₁' (hkx1.symm ▸ hx₁')).symm
            _ = (e₂ ((enc 𝒰₂).2 k)).1 := by rw [hg, he_eq]
            _ = U₂.min' (hne2 U₂ hU₂) := hg2 k hU₂ (hkx2.symm ▸ hx)
            _ = (e₂ ((enc 𝒰₂).2 j)).1 := (hg2 j hU₂ hj2).symm
            _ = (e₁ ((enc 𝒰₁).2 j)).1 := by rw [← hg, ← he_eq]
            _ = U₁.min' (hne1 U₁ hU₁) := hg1 j hU₁ hj1
        have hUeq : U₁' = U₁ := by
          by_contra hne
          have hd := hdisj1 _ hU₁' _ hU₁ hne
          have hm1 : U₁'.min' (hne1 U₁' hU₁') ∈ U₁' := U₁'.min'_mem (hne1 U₁' hU₁')
          have hm2 : U₁'.min' (hne1 U₁' hU₁') ∈ U₁ := hmin_eq ▸ U₁.min'_mem (hne1 U₁ hU₁)
          exact Finset.disjoint_left.mp hd hm1 hm2
        exact hUeq ▸ hx₁'
    ext U
    constructor
    · intro hU
      obtain ⟨x, hx⟩ := hne1 U hU
      have hxS : x ∈ 𝒰₁.biUnion id := Finset.mem_biUnion.mpr ⟨U, hU, hx⟩
      let j := e₁.symm ⟨x, hxS⟩
      have hj1 : (e₁ j).1 ∈ U := by simpa [j] using hx
      have hj2S : (e₂ j).1 ∈ 𝒰₂.biUnion id := (e₂ j).2
      obtain ⟨U₂, hU₂, hj2⟩ := Finset.mem_biUnion.mp hj2S
      exact (hclass j U hU hj1 U₂ hU₂ hj2) ▸ hU₂
    · intro hU
      obtain ⟨x, hx⟩ := hne2 U hU
      have hxS : x ∈ 𝒰₂.biUnion id := Finset.mem_biUnion.mpr ⟨U, hU, hx⟩
      let j := e₂.symm ⟨x, hxS⟩
      have hj2 : (e₂ j).1 ∈ U := by simpa [j] using hx
      have hj1S : (e₁ j).1 ∈ 𝒰₁.biUnion id := (e₁ j).2
      obtain ⟨U₁, hU₁, hj1⟩ := Finset.mem_biUnion.mp hj1S
      exact (hclass j U₁ hU₁ hj1 U hU hj2).symm ▸ hU₁
  calc Fset.card
      = (Fset.image enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset ((Fin Λ → Fin K) × (Fin Λ → Fin Λ))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = K ^ Λ * Λ ^ Λ := by simp [Fintype.card_prod]
    _ ≤ K ^ Λ * K ^ Λ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hΛ Λ)
    _ = K ^ (2 * Λ) := by rw [← pow_add, two_mul]

/-- Substitute fixed values of leaves outside `S` using `ρ` and `z` into a clause on `Fin K × L`,
returning `none` if satisfied and `some c'` with all surviving literals in `S`. -/
private def restrictClause {K : ℕ} {L : Type*} [DecidableEq L]
    (z : Fin K → Bool) (S : Finset (Fin K)) (ρ : Fin K → BlockProj L)
    (c : Clause (Fin K × L)) : Option (Clause (Fin K × L)) :=
  let rec go : Clause (Fin K × L) → Option (Clause (Fin K × L))
    | [] => some []
    | l :: ls =>
      if l.1.1 ∈ S then
        match go ls with
        | none => none
        | some c' => some (l :: c')
      else
        if (applyBlockProjs ρ z l.1 == l.2) then none else go ls
  go c

private def goodFamily {K : ℕ} (W : ℕ) (𝒰 : Finset (Finset (Fin K))) : Prop :=
  (∀ U ∈ 𝒰, U.Nonempty ∧ U.card ≤ W) ∧ (𝒰 : Set (Finset (Fin K))).PairwiseDisjoint id

private def avoidOther {K : ℕ} {L : Type*} (𝒰 : Finset (Finset (Fin K)))
    (U : Finset (Fin K)) (c : Clause (Fin K × L)) : Bool :=
  decide (∀ U' ∈ 𝒰, U' ≠ U → Disjoint (clauseBlockSupport c) U')

private def restrictedCNF {K : ℕ} {L : Type*} [DecidableEq L]
    (Ψ : CNF (Fin K × L)) (z : Fin K → Bool) (𝒰 : Finset (Finset (Fin K)))
    (U : Finset (Fin K)) (ρ : Fin K → BlockProj L) : CNF (Fin K × L) :=
  (Ψ.filter fun c => avoidOther 𝒰 U c).filterMap (restrictClause z (𝒰.biUnion id) ρ)

private def negCNF {V : Type*} (H : CNF V) : DNF V :=
  H.map fun c => c.map fun l => (l.1, !l.2)

private def familySensitiveEvent {K : ℕ} {L : Type*} [DecidableEq L]
    (Ψ : CNF (Fin K × L)) (z : Fin K → Bool) (𝒰 : Finset (Finset (Fin K)))
    (ρ : Fin K → BlockProj L) : Prop :=
  ∀ U ∈ 𝒰, IsSensitiveOnBlocks (negCNF (restrictedCNF Ψ z 𝒰 U ρ)) ρ (flipOn z U) U

private instance instDecidableFamilySensitiveEvent {K : ℕ} {L : Type*} [DecidableEq L]
    (Ψ : CNF (Fin K × L)) (z : Fin K → Bool) (𝒰 : Finset (Finset (Fin K)))
    (ρ : Fin K → BlockProj L) : Decidable (familySensitiveEvent Ψ z 𝒰 ρ) :=
  inferInstanceAs (Decidable (∀ U ∈ 𝒰, IsSensitiveOnBlocks _ _ _ _))

private theorem negCNF_eval {V : Type*} (H : CNF V) (x : V → Bool) :
    (negCNF H).eval x = !H.eval x := by
  induction H with
  | nil => simp [negCNF]
  | cons c H ih =>
    dsimp only [negCNF] at ih ⊢
    rw [List.map_cons, DNF.eval_cons, CNF.eval_cons, Bool.not_and, ih]
    congr 1
    clear ih
    induction c with
    | nil => simp
    | cons l ls ihl =>
      rw [List.map_cons, Term.eval_cons, Clause.eval_cons, Bool.not_or, ihl]
      congr 1
      simp only [Literal.eval]
      cases x l.1 <;> cases l.2 <;> rfl

private theorem restrictClause_eval {K : ℕ} {L : Type*} [DecidableEq L]
    (z : Fin K → Bool) (S : Finset (Fin K)) (ρ : Fin K → BlockProj L)
    (c : Clause (Fin K × L)) (x : Fin K × L → Bool)
    (hagree : ∀ i ℓ, i ∉ S → x (i, ℓ) = applyBlockProjs ρ z (i, ℓ)) :
    (match restrictClause z S ρ c with | none => true | some c' => Clause.eval x c') =
      Clause.eval x c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (match restrictClause.go z S ρ (l :: ls) with | none => true | some c' => _) = _
    unfold restrictClause.go
    by_cases hlS : l.1.1 ∈ S
    · simp only [hlS, ↓reduceIte]
      cases hgo : restrictClause.go z S ρ ls with
      | none =>
        change (match restrictClause.go z S ρ ls with | none => true | some _ => _) = _ at ih
        rw [hgo] at ih
        rw [Clause.eval_cons, ← ih, Bool.or_true]
      | some c' =>
        change (match restrictClause.go z S ρ ls with | none => true | some _ => _) = _ at ih
        rw [hgo] at ih
        dsimp only at ih ⊢
        rw [Clause.eval_cons, Clause.eval_cons, ← ih]
    · simp only [hlS, ↓reduceIte]
      have hx : Literal.eval x l = (applyBlockProjs ρ z l.1 == l.2) := by
        simp only [Literal.eval]
        have := hagree l.1.1 l.1.2 hlS
        exact congrArg (· == l.2) this
      cases hfx : (applyBlockProjs ρ z l.1 == l.2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Clause.eval_cons, hx, hfx, Bool.false_or]
        exact ih
      · simp only [↓reduceIte]
        rw [Clause.eval_cons, hx, hfx, Bool.true_or]

private theorem restrictClause_indep {K : ℕ} {L : Type*} [DecidableEq L]
    (z : Fin K → Bool) (S : Finset (Fin K)) (ρ₁ ρ₂ : Fin K → BlockProj L)
    (c : Clause (Fin K × L)) (hEq : ∀ i, i ∉ S → ρ₁ i = ρ₂ i) :
    restrictClause z S ρ₁ c = restrictClause z S ρ₂ c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change restrictClause.go z S ρ₁ (l :: ls) = restrictClause.go z S ρ₂ (l :: ls)
    unfold restrictClause.go
    by_cases hlS : l.1.1 ∈ S
    · simp only [hlS, ↓reduceIte, show restrictClause.go z S ρ₁ ls =
        restrictClause.go z S ρ₂ ls from ih]
    · simp only [hlS, ↓reduceIte]
      have h1 : applyBlockProjs ρ₁ z l.1 = applyBlockProjs ρ₂ z l.1 := by
        simp [applyBlockProjs, hEq l.1.1 hlS]
      rw [h1, show restrictClause.go z S ρ₁ ls = restrictClause.go z S ρ₂ ls from ih]

private theorem restrictClause_props {K : ℕ} {L : Type*} [DecidableEq L]
    (z : Fin K → Bool) (S : Finset (Fin K)) (ρ : Fin K → BlockProj L)
    (c c' : Clause (Fin K × L)) (h : restrictClause z S ρ c = some c') :
    c'.length ≤ c.length ∧ ∀ l ∈ c', l.1.1 ∈ S ∧ l.1.1 ∈ clauseBlockSupport c := by
  induction c generalizing c' with
  | nil =>
    change restrictClause.go z S ρ [] = some c' at h
    simp only [restrictClause.go, Option.some.injEq] at h
    subst h; exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons l₀ ls ih =>
    change restrictClause.go z S ρ (l₀ :: ls) = some c' at h
    unfold restrictClause.go at h
    split_ifs at h with hlS hfx
    · cases hgo : restrictClause.go z S ρ ls with
      | none => rw [hgo] at h; simp at h
      | some c'' =>
        rw [hgo] at h; cases h
        obtain ⟨hlen, hmem⟩ := ih c'' hgo
        refine ⟨Nat.succ_le_succ hlen, fun l hl => ?_⟩
        simp only [clauseBlockSupport, List.map_cons, List.toFinset_cons]
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact ⟨hlS, Finset.mem_insert_self _ _⟩
        · exact ⟨(hmem l hl').1, Finset.mem_insert_of_mem (hmem l hl').2⟩
    · obtain ⟨hlen, hmem⟩ := ih c' h
      refine ⟨hlen.trans (Nat.le_succ _), fun l hl => ?_⟩
      simp only [clauseBlockSupport, List.map_cons, List.toFinset_cons]
      exact ⟨(hmem l hl).1, Finset.mem_insert_of_mem (hmem l hl).2⟩

private theorem prob_familySensitiveEvent_le {K W : ℕ} {L : Type*}
    [Fintype L] [DecidableEq L] [Nonempty L]
    (μ : Fin K → BlockProj L → ℝ) (hμ_nonneg : ∀ i p, 0 ≤ μ i p)
    (hμ_sum : ∀ i, ∑ p : BlockProj L, μ i p = 1) {γ : ℝ}
    (hsens : ∀ (U : Finset (Fin K)), 1 ≤ U.card → U.card ≤ W →
      ∀ (Φ : DNF (Fin K × L)), dnfWidth Φ ≤ W → (∀ t ∈ Φ, ∀ l ∈ t, l.1.1 ∈ U) →
        ∀ (z : Fin K → Bool),
          ∑ ρU : {i : Fin K // i ∈ U} → BlockProj L,
            (∏ i : {i : Fin K // i ∈ U}, μ i.1 (ρU i)) *
              (if IsSensitiveOnBlocks Φ
                  (fun i => if hi : i ∈ U then ρU ⟨i, hi⟩ else ⟨Classical.arbitrary L,
                    fun _ => false⟩) z U then (1 : ℝ) else 0) ≤
            (2 : ℝ) ^ (-γ * (U.card : ℝ)))
    (Ψ : CNF (Fin K × L)) (hΨ : cnfWidth Ψ ≤ W) (z : Fin K → Bool)
    (𝒰 : Finset (Finset (Fin K))) (h𝒰 : goodFamily W 𝒰) :
    ∑ ρ : Fin K → BlockProj L,
      (∏ i : Fin K, μ i (ρ i)) * (if familySensitiveEvent Ψ z 𝒰 ρ then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-γ * ((𝒰.biUnion id).card : ℝ)) := by
  classical
  set S := 𝒰.biUnion id
  let eSplit : (Fin K → BlockProj L) ≃
      ({i : Fin K // i ∉ S} → BlockProj L) × ({i : Fin K // i ∈ S} → BlockProj L) :=
    (Equiv.piEquivPiSubtypeProd (fun i : Fin K => i ∉ S) (fun _ => BlockProj L)).trans
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.piCongrLeft' (fun _ => BlockProj L)
          (Equiv.subtypeEquivRight (fun _ => not_not))))
  have hsplit_sum :
      ∑ ρ : Fin K → BlockProj L,
        (∏ i : Fin K, μ i (ρ i)) * (if familySensitiveEvent Ψ z 𝒰 ρ then (1 : ℝ) else 0) =
      ∑ ρ_out : {i : Fin K // i ∉ S} → BlockProj L,
        (∏ i : {i : Fin K // i ∉ S}, μ i.1 (ρ_out i)) *
        ∑ ρ_in : {i : Fin K // i ∈ S} → BlockProj L,
          (∏ i : {i : Fin K // i ∈ S}, μ i.1 (ρ_in i)) *
          (if familySensitiveEvent Ψ z 𝒰
              (fun i => if hi : i ∈ S then ρ_in ⟨i, hi⟩ else ρ_out ⟨i, hi⟩)
            then (1 : ℝ) else 0) := by
    let merge (ρ_out : {i : Fin K // i ∉ S} → BlockProj L)
        (ρ_in : {i : Fin K // i ∈ S} → BlockProj L) : Fin K → BlockProj L :=
      fun i => if hi : i ∈ S then ρ_in ⟨i, hi⟩ else ρ_out ⟨i, hi⟩
    rw [← Equiv.sum_comp (Equiv.symm eSplit), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ_out _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ_in _ => ?_
    have hsymm : eSplit.symm (ρ_out, ρ_in) = merge ρ_out ρ_in := by
      apply eSplit.injective
      rw [eSplit.apply_symm_apply]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [eSplit, merge, i.2]
      · simp [eSplit, merge, i.2]
    rw [hsymm, ← mul_assoc]
    congr 1
    have hprod : (∏ i : Fin K, μ i (merge ρ_out ρ_in i)) =
        (∏ i ∈ Sᶜ, μ i (merge ρ_out ρ_in i)) * (∏ i ∈ S, μ i (merge ρ_out ρ_in i)) := by
      rw [← Finset.prod_compl_mul_prod S]
    rw [hprod]
    congr 1
    · refine Finset.prod_bij (fun i hi => (⟨i, Finset.mem_compl.mp hi⟩ : {i : Fin K // i ∉ S}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_compl.mpr i.2, rfl⟩)
        (fun i hi => by simp [merge, Finset.mem_compl.mp hi])
    · refine Finset.prod_bij (fun i hi => (⟨i, hi⟩ : {i : Fin K // i ∈ S}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, i.2, rfl⟩)
        (fun i hi => by simp [merge, hi])
  rw [hsplit_sum]
  have hinner : ∀ ρ_out : {i : Fin K // i ∉ S} → BlockProj L,
      ∑ ρ_in : {i : Fin K // i ∈ S} → BlockProj L,
        (∏ i : {i : Fin K // i ∈ S}, μ i.1 (ρ_in i)) *
        (if familySensitiveEvent Ψ z 𝒰
            (fun i => if hi : i ∈ S then ρ_in ⟨i, hi⟩ else ρ_out ⟨i, hi⟩)
          then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ (-γ * (S.card : ℝ)) := by
    intro ρ_out
    let base : Fin K → BlockProj L := fun i =>
      if hi : i ∈ S then ⟨Classical.arbitrary L, fun _ => false⟩ else ρ_out ⟨i, hi⟩
    have hH_eq : ∀ (U : Finset (Fin K)) (ρ_in : {i : Fin K // i ∈ S} → BlockProj L),
        restrictedCNF Ψ z 𝒰 U (fun i => if hi : i ∈ S then ρ_in ⟨i, hi⟩ else ρ_out ⟨i, hi⟩) =
          restrictedCNF Ψ z 𝒰 U base := by
      intro U ρ_in
      dsimp only [restrictedCNF]
      congr 1
      funext c
      exact restrictClause_indep z S _ base c fun i hi => by simp [base, hi]
    have hΦ_ok : ∀ U ∈ 𝒰,
        dnfWidth (negCNF (restrictedCNF Ψ z 𝒰 U base)) ≤ W ∧
        ∀ t ∈ negCNF (restrictedCNF Ψ z 𝒰 U base), ∀ l ∈ t, l.1.1 ∈ U := by
      intro U hU
      constructor
      · rw [dnfWidth_le_iff]
        intro t ht
        simp only [negCNF, List.mem_map] at ht
        obtain ⟨c', hc', rfl⟩ := ht
        simp only [restrictedCNF, List.mem_filterMap, List.mem_filter] at hc'
        obtain ⟨c, ⟨hcΨ, _⟩, hrc⟩ := hc'
        rw [List.length_map]
        exact (restrictClause_props z S base c c' hrc).1.trans ((length_le_cnfWidth hcΨ).trans hΨ)
      · intro t ht l hl
        simp only [negCNF, List.mem_map] at ht
        obtain ⟨c', hc', rfl⟩ := ht
        simp only [List.mem_map] at hl
        obtain ⟨l₀, hl₀, rfl⟩ := hl
        simp only [restrictedCNF, List.mem_filterMap, List.mem_filter] at hc'
        obtain ⟨c, ⟨_, hav⟩, hrc⟩ := hc'
        obtain ⟨hlS, hlB⟩ := (restrictClause_props z S base c c' hrc).2 l₀ hl₀
        obtain ⟨U', hU', hlU'⟩ := Finset.mem_biUnion.mp hlS
        by_cases hUU' : U' = U
        · exact hUU' ▸ hlU'
        · exfalso
          have hdisj : Disjoint (clauseBlockSupport c) U' := by
            simp only [avoidOther, decide_eq_true_eq] at hav
            exact hav U' hU' hUU'
          exact Finset.disjoint_left.mp hdisj hlB hlU'
    have hsens_eq : ∀ (U : Finset (Fin K)) (hU : U ∈ 𝒰)
        (ρ_in : {i : Fin K // i ∈ S} → BlockProj L),
        IsSensitiveOnBlocks (negCNF (restrictedCNF Ψ z 𝒰 U base))
          (fun i => if hi : i ∈ S then ρ_in ⟨i, hi⟩ else ρ_out ⟨i, hi⟩) (flipOn z U) U ↔
        IsSensitiveOnBlocks (negCNF (restrictedCNF Ψ z 𝒰 U base))
          (fun i => if hi : i ∈ U then ρ_in ⟨i, Finset.mem_biUnion.mpr ⟨U, hU, hi⟩⟩
                    else ⟨Classical.arbitrary L, fun _ => false⟩) (flipOn z U) U := by
      intro U hU ρ_in
      have hval : ∀ (ρ₁ ρ₂ : Fin K → BlockProj L) (w : Fin K → Bool),
          (∀ i ∈ U, ρ₁ i = ρ₂ i) →
          (negCNF (restrictedCNF Ψ z 𝒰 U base)).eval (applyBlockProjs ρ₁ w) =
            (negCNF (restrictedCNF Ψ z 𝒰 U base)).eval (applyBlockProjs ρ₂ w) := by
        intro ρ₁ ρ₂ w hEq
        have hterm : ∀ t ∈ negCNF (restrictedCNF Ψ z 𝒰 U base),
            Term.eval (applyBlockProjs ρ₁ w) t = Term.eval (applyBlockProjs ρ₂ w) t := by
          intro t ht
          have hlit : ∀ l ∈ t,
              Literal.eval (applyBlockProjs ρ₁ w) l = Literal.eval (applyBlockProjs ρ₂ w) l := by
            intro l hl
            have hiU := (hΦ_ok U hU).2 t ht l hl
            simp [Literal.eval, applyBlockProjs, hEq l.1.1 hiU]
          clear ht
          induction t with
          | nil => rfl
          | cons l ls iht =>
            rw [Term.eval_cons, Term.eval_cons, hlit l List.mem_cons_self,
              iht fun l' hl' => hlit l' (List.mem_cons_of_mem _ hl')]
        have hdnf : ∀ (Φ : DNF (Fin K × L)),
            (∀ t ∈ Φ, Term.eval (applyBlockProjs ρ₁ w) t = Term.eval (applyBlockProjs ρ₂ w) t) →
            Φ.eval (applyBlockProjs ρ₁ w) = Φ.eval (applyBlockProjs ρ₂ w) := by
          intro Φ ht
          induction Φ with
          | nil => rfl
          | cons t ts ih =>
            rw [DNF.eval_cons, DNF.eval_cons, ht t List.mem_cons_self,
              ih fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')]
        exact hdnf _ hterm
      simp only [IsSensitiveOnBlocks]
      have hEqU : ∀ i ∈ U,
          (fun i => if hi : i ∈ S then ρ_in ⟨i, hi⟩ else ρ_out ⟨i, hi⟩) i =
          (fun i => if hi : i ∈ U then ρ_in ⟨i, Finset.mem_biUnion.mpr ⟨U, hU, hi⟩⟩
                    else ⟨Classical.arbitrary L, fun _ => false⟩) i := by
        intro i hi
        have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨U, hU, hi⟩
        simp [hi, hiS]
      rw [hval _ _ (flipOn z U) hEqU]
      exact and_congr_right fun _ => forall₂_congr fun i _ => by
        rw [hval _ _ (flipOn (flipOn z U) {i}) hEqU]
    let ePart : ({i : Fin K // i ∈ S} → BlockProj L) ≃
        ∀ U : 𝒰, {i : Fin K // i ∈ U.1} → BlockProj L :=
      { toFun := fun ρ_in U i => ρ_in ⟨i.1, Finset.mem_biUnion.mpr ⟨U.1, U.2, i.2⟩⟩
        invFun := fun f i =>
          let h := Finset.mem_biUnion.mp i.2
          f ⟨h.choose, h.choose_spec.1⟩ ⟨i.1, h.choose_spec.2⟩
        left_inv := fun ρ_in => by funext i; rfl
        right_inv := fun f => by
          funext U i
          dsimp only
          have hiS : i.1 ∈ S := Finset.mem_biUnion.mpr ⟨U.1, U.2, i.2⟩
          set h := Finset.mem_biUnion.mp hiS
          have hUeq : h.choose = U.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (h𝒰.2 h.choose_spec.1 U.2 hne) h.choose_spec.2 i.2
          have hpair : ∀ (V : Finset (Fin K)) (hV : V ∈ 𝒰) (hiV : i.1 ∈ V),
              V = U.1 → f ⟨V, hV⟩ ⟨i.1, hiV⟩ = f U i := by
            rintro _ _ _ rfl; rfl
          exact hpair h.choose h.choose_spec.1 h.choose_spec.2 hUeq }
    have hfactor :
        ∑ ρ_in : {i : Fin K // i ∈ S} → BlockProj L,
          (∏ i : {i : Fin K // i ∈ S}, μ i.1 (ρ_in i)) *
          (if familySensitiveEvent Ψ z 𝒰
              (fun i => if hi : i ∈ S then ρ_in ⟨i, hi⟩ else ρ_out ⟨i, hi⟩)
            then (1 : ℝ) else 0) =
        ∏ U : 𝒰, ∑ ρU : {i : Fin K // i ∈ U.1} → BlockProj L,
          (∏ i : {i : Fin K // i ∈ U.1}, μ i.1 (ρU i)) *
          (if IsSensitiveOnBlocks (negCNF (restrictedCNF Ψ z 𝒰 U.1 base))
              (fun i => if hi : i ∈ U.1 then ρU ⟨i, hi⟩
                        else ⟨Classical.arbitrary L, fun _ => false⟩)
              (flipOn z U.1) U.1 then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp ePart.symm, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      · have h1 : (∏ i : {i : Fin K // i ∈ S}, μ i.1 (ePart.symm f i)) =
            ∏ i ∈ S, μ i (if hi : i ∈ S then ePart.symm f ⟨i, hi⟩
                          else ⟨Classical.arbitrary L, fun _ => false⟩) := by
          refine Finset.prod_bij (fun i _ => i.1) (fun i _ => i.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun i _ => by simp [i.2])
        rw [h1, Finset.prod_biUnion (fun U₁ h₁ U₂ h₂ hne => h𝒰.2 h₁ h₂ hne)]
        rw [← Finset.prod_coe_sort 𝒰]
        refine Finset.prod_congr rfl fun U _ => ?_
        refine Finset.prod_bij (fun i hi => ⟨i, hi⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, i.2, rfl⟩) (fun i hi => ?_)
        have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨U.1, U.2, hi⟩
        simp only [hiS, ↓reduceDIte]
        have hEq := congrFun (congrFun (ePart.right_inv f) U) ⟨i, hi⟩
        simpa [ePart] using congrArg (μ i) hEq
      · have hE_iff : familySensitiveEvent Ψ z 𝒰
            (fun i => if hi : i ∈ S then ePart.symm f ⟨i, hi⟩ else ρ_out ⟨i, hi⟩) ↔
            ∀ U : 𝒰, IsSensitiveOnBlocks (negCNF (restrictedCNF Ψ z 𝒰 U.1 base))
              (fun i => if hi : i ∈ U.1 then f U ⟨i, hi⟩
                        else ⟨Classical.arbitrary L, fun _ => false⟩) (flipOn z U.1) U.1 := by
          constructor
          · intro hE U
            have := hE U.1 U.2
            rw [hH_eq U.1 (ePart.symm f), hsens_eq U.1 U.2 (ePart.symm f)] at this
            have hEqf : ∀ i (hi : i ∈ U.1),
                ePart.symm f ⟨i, Finset.mem_biUnion.mpr ⟨U.1, U.2, hi⟩⟩ = f U ⟨i, hi⟩ :=
              fun i hi => congrFun (congrFun (ePart.right_inv f) U) ⟨i, hi⟩
            have hfn :
                (fun i => if hi : i ∈ U.1 then
                  ePart.symm f ⟨i, Finset.mem_biUnion.mpr ⟨U.1, U.2, hi⟩⟩
                  else ⟨Classical.arbitrary L, fun _ => false⟩) =
                (fun i => if hi : i ∈ U.1 then f U ⟨i, hi⟩
                  else ⟨Classical.arbitrary L, fun _ => false⟩) := by
              funext i; by_cases hi : i ∈ U.1 <;> simp [hi, hEqf]
            exact hfn ▸ this
          · intro hAll U hU
            rw [hH_eq U (ePart.symm f), hsens_eq U hU (ePart.symm f)]
            have hEqf : ∀ i (hi : i ∈ U),
                ePart.symm f ⟨i, Finset.mem_biUnion.mpr ⟨U, hU, hi⟩⟩ = f ⟨U, hU⟩ ⟨i, hi⟩ :=
              fun i hi => congrFun (congrFun (ePart.right_inv f) ⟨U, hU⟩) ⟨i, hi⟩
            have hfn :
                (fun i => if hi : i ∈ U then
                  ePart.symm f ⟨i, Finset.mem_biUnion.mpr ⟨U, hU, hi⟩⟩
                  else ⟨Classical.arbitrary L, fun _ => false⟩) =
                (fun i => if hi : i ∈ U then f ⟨U, hU⟩ ⟨i, hi⟩
                  else ⟨Classical.arbitrary L, fun _ => false⟩) := by
              funext i; by_cases hi : i ∈ U <;> simp [hi, hEqf]
            exact hfn.symm ▸ hAll ⟨U, hU⟩
        by_cases hE : ∀ U : 𝒰, IsSensitiveOnBlocks (negCNF (restrictedCNF Ψ z 𝒰 U.1 base))
            (fun i => if hi : i ∈ U.1 then f U ⟨i, hi⟩
                      else ⟨Classical.arbitrary L, fun _ => false⟩) (flipOn z U.1) U.1
        · simp only [hE_iff.mpr hE, ↓reduceIte]
          symm
          exact Finset.prod_eq_one fun U _ => by simp only [hE U, ↓reduceIte]
        · simp only [mt hE_iff.mp hE, ↓reduceIte]
          push Not at hE
          obtain ⟨U, hnotU⟩ := hE
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ U) (by simp only [hnotU, ↓reduceIte])
    rw [hfactor]
    have hprod_le :
        (∏ U : 𝒰, ∑ ρU : {i : Fin K // i ∈ U.1} → BlockProj L,
          (∏ i : {i : Fin K // i ∈ U.1}, μ i.1 (ρU i)) *
          (if IsSensitiveOnBlocks (negCNF (restrictedCNF Ψ z 𝒰 U.1 base))
              (fun i => if hi : i ∈ U.1 then ρU ⟨i, hi⟩
                        else ⟨Classical.arbitrary L, fun _ => false⟩)
              (flipOn z U.1) U.1 then (1 : ℝ) else 0)) ≤
        ∏ U : 𝒰, (2 : ℝ) ^ (-γ * (U.1.card : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun U _ => ?_) (fun U _ => ?_)
      · exact Finset.sum_nonneg fun ρU _ =>
          mul_nonneg (Finset.prod_nonneg fun i _ => hμ_nonneg _ _) (by split_ifs <;> norm_num)
      · obtain ⟨hne, hleW⟩ := h𝒰.1 U.1 U.2
        exact hsens U.1 (Finset.card_pos.mpr hne) hleW (negCNF (restrictedCNF Ψ z 𝒰 U.1 base))
          (hΦ_ok U.1 U.2).1 (hΦ_ok U.1 U.2).2 (flipOn z U.1)
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_coe_sort 𝒰 (fun U => (2 : ℝ) ^ (-γ * (U.card : ℝ))),
      ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.mul_sum]
    congr 2
    have hcardS : S.card = ∑ U ∈ 𝒰, U.card :=
      Finset.card_biUnion (fun _ h₁ _ h₂ hne => h𝒰.2 h₁ h₂ hne)
    rw [hcardS, Nat.cast_sum]
  calc ∑ ρ_out : {i : Fin K // i ∉ S} → BlockProj L,
          (∏ i : {i : Fin K // i ∉ S}, μ i.1 (ρ_out i)) * _
      ≤ ∑ ρ_out : {i : Fin K // i ∉ S} → BlockProj L,
          (∏ i : {i : Fin K // i ∉ S}, μ i.1 (ρ_out i)) * (2 : ℝ) ^ (-γ * (S.card : ℝ)) := by
        refine Finset.sum_le_sum fun ρ_out _ =>
          mul_le_mul_of_nonneg_left (hinner ρ_out) (Finset.prod_nonneg fun i _ => hμ_nonneg _ _)
    _ = (∑ ρ_out : {i : Fin K // i ∉ S} → BlockProj L,
          ∏ i : {i : Fin K // i ∉ S}, μ i.1 (ρ_out i)) * (2 : ℝ) ^ (-γ * (S.card : ℝ)) := by
        rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (-γ * (S.card : ℝ)) := by
        rw [← Fintype.prod_sum, Finset.prod_eq_one (fun i _ => hμ_sum i.1), one_mul]

private theorem exists_goodFamily_of_cert_gt {K W : ℕ} {L : Type*} [DecidableEq L]
    (Ψ : CNF (Fin K × L)) (hΨ : cnfWidth Ψ ≤ W) (z : Fin K → Bool) (q : ℕ)
    (ρ : Fin K → BlockProj L) (hHz : (projectCNF ρ Ψ).eval z = true)
    (hcert : q < certOneAt (projectCNF ρ Ψ).eval z) :
    ∃ 𝒰 : Finset (Finset (Fin K)), goodFamily W 𝒰 ∧
      (q + 1 + 2 * W) / (2 * W + 1) ≤ (𝒰.biUnion id).card ∧ familySensitiveEvent Ψ z 𝒰 ρ := by
  classical
  let Hρ := projectCNF ρ Ψ
  let satSets : Finset (Finset (Fin K)) := (Hρ.toFinset).image (clauseSatSet z)
  let minSets : Finset (Finset (Fin K)) :=
    satSets.filter fun U => ∀ V ∈ satSets, V ⊆ U → V = U
  have hsat_ne_le : ∀ U ∈ satSets, U.Nonempty ∧ U.card ≤ W := by
    intro U hU
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hU
    have hc'mem : c' ∈ Hρ := List.mem_toFinset.mp hc'
    have hHz' := (CNF.eval_eq_true_iff z Hρ).mp hHz c' hc'mem
    obtain ⟨l, hl, hzl⟩ := (Clause.eval_eq_true_iff z c').mp hHz'
    have hne : (clauseSatSet z c').Nonempty :=
      ⟨l.1, mem_clauseSatSet_iff.mpr ⟨l.2, hl, hzl⟩⟩
    simp only [Hρ, projectCNF, List.mem_filterMap] at hc'mem
    obtain ⟨c, hcΨ, hsub⟩ := hc'mem
    exact ⟨hne, (card_clauseSatSet_le ρ z hsub).trans ((length_le_cnfWidth hcΨ).trans hΨ)⟩
  have hmin_sub : ∀ U ∈ satSets, ∃ V ∈ minSets, V ⊆ U := by
    intro U
    induction hn : U.card using Nat.strong_induction_on generalizing U with
    | ind k ih =>
      intro hU
      by_cases hmin : ∀ V ∈ satSets, V ⊆ U → V = U
      · exact ⟨U, Finset.mem_filter.mpr ⟨hU, hmin⟩, Finset.Subset.refl _⟩
      · push Not at hmin
        obtain ⟨V, hV, hVU, hne⟩ := hmin
        have hlt : V.card < k :=
          hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVU, hne⟩)
        obtain ⟨V', hV', hV'V⟩ := ih V.card hlt V rfl hV
        exact ⟨V', hV', hV'V.trans hVU⟩
  let disjointFams : Finset (Finset (Finset (Fin K))) :=
    minSets.powerset.filter fun ℳ => (ℳ : Set (Finset (Fin K))).PairwiseDisjoint id
  have hdisj_ne : disjointFams.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨ℳ, hℳmem, hℳmax⟩ :=
    Finset.exists_max_image disjointFams Finset.card hdisj_ne
  have hℳsub : ℳ ⊆ minSets := Finset.mem_powerset.mp (Finset.mem_filter.mp hℳmem).1
  have hℳdisj : (ℳ : Set (Finset (Fin K))).PairwiseDisjoint id := (Finset.mem_filter.mp hℳmem).2
  have hℳcard : q + 1 ≤ (ℳ.biUnion id).card := by
    have hcert_union : IsOneCertificate Hρ.eval z (ℳ.biUnion id) := by
      rw [isOneCertificate_projectCNF_iff ρ Ψ z hHz]
      intro c' hc'
      have hSmem : clauseSatSet z c' ∈ satSets :=
        Finset.mem_image.mpr ⟨c', List.mem_toFinset.mpr hc', rfl⟩
      obtain ⟨V, hVmin, hVS⟩ := hmin_sub _ hSmem
      by_cases hVℳ : V ∈ ℳ
      · obtain ⟨i, hiV⟩ := (hsat_ne_le V (Finset.mem_filter.mp hVmin).1).1
        exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨V, hVℳ, hiV⟩, hVS hiV⟩⟩
      · have hnot_disj : ¬ Disjoint V (ℳ.biUnion id) := by
          intro hd
          let ℳ' := insert V ℳ
          have hℳ'sub : ℳ' ⊆ minSets := Finset.insert_subset hVmin hℳsub
          have hℳ'disj : (ℳ' : Set (Finset (Fin K))).PairwiseDisjoint id := by
            intro A hA B hB hAB
            simp only [ℳ', Finset.coe_insert, Set.mem_insert_iff] at hA hB
            rcases hA with rfl | hA <;> rcases hB with rfl | hB
            · exact absurd rfl hAB
            · exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hB) hd
            · exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hA) hd).symm
            · exact hℳdisj hA hB hAB
          have hℳ'mem : ℳ' ∈ disjointFams := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hℳ'sub, hℳ'disj⟩
          have hle := hℳmax ℳ' hℳ'mem
          rw [Finset.card_insert_of_notMem hVℳ] at hle
          omega
        rw [Finset.not_disjoint_iff] at hnot_disj
        obtain ⟨i, hiV, hiU⟩ := hnot_disj
        exact ⟨i, Finset.mem_inter.mpr ⟨hiU, hVS hiV⟩⟩
    have hlt := (lt_certOneAt_iff hHz).mp hcert (ℳ.biUnion id) hcert_union
    omega
  have hex_wit : ∀ U ∈ ℳ, ∃ c ∈ Ψ, ∃ c', projectClause ρ c = some c' ∧ clauseSatSet z c' = U := by
    intro U hU
    have hUsat : U ∈ satSets := (Finset.mem_filter.mp (hℳsub hU)).1
    obtain ⟨c', hc', hUc'⟩ := Finset.mem_image.mp hUsat
    have hc'mem : c' ∈ Hρ := List.mem_toFinset.mp hc'
    simp only [Hρ, projectCNF, List.mem_filterMap] at hc'mem
    obtain ⟨c, hcΨ, hsub⟩ := hc'mem
    exact ⟨c, hcΨ, c', hsub, hUc'⟩
  choose wit hwitΨ witProj hwitProj hwitSat using hex_wit
  let adj (U : Finset (Fin K)) : Finset (Finset (Fin K)) :=
    if hU : U ∈ ℳ then
      ℳ.filter fun U' => U' ≠ U ∧ (clauseBlockSupport (wit U hU) ∩ U').Nonempty
    else
      ∅
  have hloopless : ∀ U ∈ ℳ, U ∉ adj U := fun U hU => by simp [adj, hU]
  have hout : ∀ U ∈ ℳ, (adj U ∩ ℳ).card ≤ W := by
    intro U hU
    have hcard_B : (clauseBlockSupport (wit U hU)).card ≤ W :=
      (card_clauseBlockSupport_le _).trans ((length_le_cnfWidth (hwitΨ U hU)).trans hΨ)
    have hinj : ∃ f : Finset (Fin K) → Fin K,
        Set.InjOn f ((adj U ∩ ℳ : Finset (Finset (Fin K))) : Set (Finset (Fin K))) ∧
        ∀ U' ∈ adj U ∩ ℳ, f U' ∈ clauseBlockSupport (wit U hU) := by
      have hex : ∀ U' ∈ adj U ∩ ℳ, ∃ i, i ∈ clauseBlockSupport (wit U hU) ∩ U' := by
        intro U' hU'
        have h1 := (Finset.mem_inter.mp hU').1
        simp only [adj, hU, ↓reduceDIte, Finset.mem_filter] at h1
        exact h1.2.2
      refine ⟨fun U' => if h : U' ∈ adj U ∩ ℳ then (hex U' h).choose else ⟨0, by
        obtain ⟨x, _⟩ := (hsat_ne_le U (Finset.mem_filter.mp (hℳsub hU)).1).1
        exact Nat.zero_lt_of_lt x.2⟩, ?_, ?_⟩
      · intro A hA B hB hAB
        have hA' : A ∈ adj U ∩ ℳ := hA
        have hB' : B ∈ adj U ∩ ℳ := hB
        simp only [hA', hB', ↓reduceDIte] at hAB
        have hA_in : (hex A hA').choose ∈ A := (Finset.mem_inter.mp (hex A hA').choose_spec).2
        have hB_in : (hex B hB').choose ∈ B := (Finset.mem_inter.mp (hex B hB').choose_spec).2
        rw [hAB] at hA_in
        by_contra hne
        exact Finset.disjoint_left.mp (hℳdisj (Finset.mem_inter.mp hA').2
          (Finset.mem_inter.mp hB').2 hne) hA_in hB_in
      · intro U' hU'
        simp only [hU', ↓reduceDIte]
        exact (Finset.mem_inter.mp (hex U' hU').choose_spec).1
    obtain ⟨f, hfinj, hfmem⟩ := hinj
    calc (adj U ∩ ℳ).card
        = ((adj U ∩ ℳ).image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ (clauseBlockSupport (wit U hU)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hfmem)
      _ ≤ W := hcard_B
  obtain ⟨𝒰, h𝒰ℳ, hindep, hweight⟩ :=
    exists_indep_weight_ge_of_outdeg_le ℳ adj Finset.card W hloopless hout
  have h𝒰good : goodFamily W 𝒰 :=
    ⟨fun U hU => hsat_ne_le U (Finset.mem_filter.mp (hℳsub (h𝒰ℳ hU))).1,
     hℳdisj.subset (Finset.coe_subset.mpr h𝒰ℳ)⟩
  have h𝒰card : (q + 1 + 2 * W) / (2 * W + 1) ≤ (𝒰.biUnion id).card := by
    have h1 : (ℳ.biUnion id).card = ∑ U ∈ ℳ, U.card :=
      Finset.card_biUnion (fun _ h₁ _ h₂ hne => hℳdisj h₁ h₂ hne)
    have h2 : (𝒰.biUnion id).card = ∑ U ∈ 𝒰, U.card :=
      Finset.card_biUnion (fun _ h₁ _ h₂ hne => h𝒰good.2 h₁ h₂ hne)
    rw [h2]
    have hq' : q + 1 ≤ (2 * W + 1) * ∑ U ∈ 𝒰, U.card := (h1 ▸ hℳcard).trans hweight
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  refine ⟨𝒰, h𝒰good, h𝒰card, ?_⟩
  intro U hU
  have hUℳ : U ∈ ℳ := h𝒰ℳ hU
  rw [IsSensitiveOnBlocks, negCNF_eval]
  constructor
  · rw [Bool.not_eq_true']
    have hwit_in : ∃ c' ∈ restrictedCNF Ψ z 𝒰 U ρ,
        Clause.eval (applyBlockProjs ρ (flipOn z U)) c' = false := by
      have hav : avoidOther 𝒰 U (wit U hUℳ) = true := by
        simp only [avoidOther, decide_eq_true_eq]
        intro U' hU' hne
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hnon
        have hmem_adj : U' ∈ adj U := by
          simp only [adj, hUℳ, ↓reduceDIte, Finset.mem_filter]
          exact ⟨h𝒰ℳ hU', hne, hnon⟩
        exact hindep U hU U' hU' hmem_adj
      have hmem_filt : wit U hUℳ ∈ Ψ.filter (fun c => avoidOther 𝒰 U c) :=
        List.mem_filter.mpr ⟨hwitΨ U hUℳ, hav⟩
      have hagree_out : ∀ i ℓ, i ∉ 𝒰.biUnion id →
          applyBlockProjs ρ (flipOn z U) (i, ℓ) = applyBlockProjs ρ z (i, ℓ) := by
        intro i ℓ hi
        have hiU : i ∉ U := fun h => hi (Finset.mem_biUnion.mpr ⟨U, hU, h⟩)
        simp [applyBlockProjs, flipOn, hiU]
      have hwit_false : Clause.eval (applyBlockProjs ρ (flipOn z U)) (wit U hUℳ) = false := by
        have hev := projectClause_go_eval ρ (wit U hUℳ) (flipOn z U)
        change (match projectClause ρ (wit U hUℳ) with | none => true | some c' => _) = _ at hev
        rw [hwitProj U hUℳ] at hev
        rw [← hev, Bool.eq_false_iff]
        intro htrue
        obtain ⟨l, hl, hzl⟩ := (Clause.eval_eq_true_iff _ _).mp htrue
        by_cases hlU : l.1 ∈ U
        · have hsat_l : l.1 ∈ clauseSatSet z (witProj U hUℳ) := by
            rw [hwitSat U hUℳ]; exact hlU
          obtain ⟨b, hb, hzb⟩ := mem_clauseSatSet_iff.mp hsat_l
          have hbeq : b = l.2 := by
            by_contra hne
            have hb' : (l.1, !l.2) ∈ witProj U hUℳ := by
              have : b = !l.2 := by cases b <;> cases h2 : l.2 <;> simp_all
              exact this ▸ hb
            exact projectClause_go_no_contra ρ (wit U hUℳ) (hwitProj U hUℳ) hl hb'
          simp only [flipOn, hlU, ↓reduceIte] at hzl
          rw [hzb, hbeq] at hzl
          cases h2 : l.2 <;> simp [h2] at hzl
        · simp only [flipOn, hlU, ↓reduceIte] at hzl
          have hsat_l : l.1 ∈ clauseSatSet z (witProj U hUℳ) :=
            mem_clauseSatSet_iff.mpr ⟨l.2, hl, hzl⟩
          rw [hwitSat U hUℳ] at hsat_l
          exact hlU hsat_l
      have hr_ev := restrictClause_eval z (𝒰.biUnion id) ρ (wit U hUℳ)
        (applyBlockProjs ρ (flipOn z U)) hagree_out
      cases hr : restrictClause z (𝒰.biUnion id) ρ (wit U hUℳ) with
      | none =>
        rw [hr] at hr_ev
        rw [hwit_false] at hr_ev
        simp at hr_ev
      | some c' =>
        rw [hr] at hr_ev
        exact ⟨c', List.mem_filterMap.mpr ⟨wit U hUℳ, hmem_filt, hr⟩, hr_ev.trans hwit_false⟩
    obtain ⟨c', hc', hfc'⟩ := hwit_in
    rw [Bool.eq_false_iff]
    intro htrue
    have := (CNF.eval_eq_true_iff _ _).mp htrue c' hc'
    rw [hfc'] at this; simp at this
  · intro i hi
    rw [negCNF_eval, Bool.not_eq_false']
    rw [CNF.eval_eq_true_iff]
    intro c' hc'
    have ⟨c, hcf, hrc⟩ := List.mem_filterMap.mp hc'
    have hcΨ : c ∈ Ψ := (List.mem_filter.mp hcf).1
    have hagree_out : ∀ j ℓ, j ∉ 𝒰.biUnion id →
        applyBlockProjs ρ (flipOn (flipOn z U) {i}) (j, ℓ) = applyBlockProjs ρ z (j, ℓ) := by
      intro j ℓ hj
      have hjU : j ∉ U := fun h => hj (Finset.mem_biUnion.mpr ⟨U, hU, h⟩)
      have hji : j ≠ i := fun h => hjU (h ▸ hi)
      simp [applyBlockProjs, flipOn, hjU, hji]
    have hr_ev := restrictClause_eval z (𝒰.biUnion id) ρ c
      (applyBlockProjs ρ (flipOn (flipOn z U) {i})) hagree_out
    rw [hrc] at hr_ev
    dsimp only at hr_ev
    rw [hr_ev]
    have hflip_eq : flipOn (flipOn z U) {i} = flipOn z (U.erase i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [flipOn, hi]
      · simp [flipOn, hji]
    rw [hflip_eq]
    have hproj_ev := (projectClause_go_eval ρ c (flipOn z (U.erase i))).symm
    change Clause.eval (applyBlockProjs ρ (flipOn z (U.erase i))) c =
      match projectClause ρ c with | none => true | some c'' => _ at hproj_ev
    rw [hproj_ev]
    cases hpc : projectClause ρ c with
    | none => rfl
    | some c'' =>
      have hc''mem : c'' ∈ Hρ := List.mem_filterMap.mpr ⟨c, hcΨ, hpc⟩
      have hSc'' : clauseSatSet z c'' ∈ satSets :=
        Finset.mem_image.mpr ⟨c'', List.mem_toFinset.mpr hc''mem, rfl⟩
      have hnot_sub : ¬ (clauseSatSet z c'' ⊆ U.erase i) := by
        intro hsub
        have hUmin := (Finset.mem_filter.mp (hℳsub hUℳ)).2
        have heq := hUmin _ hSc'' (hsub.trans (Finset.erase_subset i U))
        have hi_in : i ∈ clauseSatSet z c'' := heq ▸ hi
        exact (Finset.mem_erase.mp (hsub hi_in)).1 rfl
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨j, hjS, hjnot⟩ := hnot_sub
      obtain ⟨b, hb, hzb⟩ := mem_clauseSatSet_iff.mp hjS
      rw [Clause.eval_eq_true_iff]
      refine ⟨(j, b), hb, ?_⟩
      simp [flipOn, hjnot, hzb]

/-- **Tail bound for 1-certificate complexity under independent block projections**:
suppose `μ` is an independent product distribution over single-block projections
on `K` blocks with finite nonempty leaf set `L`, and for every `1 ≤ r ≤ W` and every width-`W` DNF
`Φ` on the leaves of `r` blocks (with fixed assignments outside those blocks), the probability that
`Φ` accepts and is sensitive to all `r` blocks is at most `2 ^ (-γ * r)`, uniformly over all choices
of the free values `z`. Then for every width-`W` CNF `Ψ` on `Fin K × L`, every `z : Fin K → Bool`,
and every `q : ℕ`,
`Pr_ρ[H_ρ(z) = 1 ∧ cert_1(H_ρ, z) > q] ≤ ∑ Λ ∈ Icc ⌈(q+1)/(2W+1)⌉ K, 2 ^ (-(γ - 2 log₂ K) * Λ)`. -/
theorem certOne_tail_of_sensitivity_bound {K W : ℕ} {L : Type*}
    [Fintype L] [DecidableEq L] [Nonempty L]
    (μ : Fin K → BlockProj L → ℝ)
    (hμ_nonneg : ∀ i p, 0 ≤ μ i p)
    (hμ_sum : ∀ i, ∑ p : BlockProj L, μ i p = 1)
    {γ : ℝ}
    (hsens : ∀ (U : Finset (Fin K)), 1 ≤ U.card → U.card ≤ W →
      ∀ (Φ : DNF (Fin K × L)), dnfWidth Φ ≤ W →
        (∀ t ∈ Φ, ∀ l ∈ t, l.1.1 ∈ U) →
        ∀ (z : Fin K → Bool),
          ∑ ρU : {i : Fin K // i ∈ U} → BlockProj L,
            (∏ i : {i : Fin K // i ∈ U}, μ i.1 (ρU i)) *
              (if IsSensitiveOnBlocks Φ
                  (fun i => if hi : i ∈ U then ρU ⟨i, hi⟩ else ⟨Classical.arbitrary L,
                    fun _ => false⟩)
                  z U then (1 : ℝ) else 0) ≤
            (2 : ℝ) ^ (-γ * (U.card : ℝ)))
    (Ψ : CNF (Fin K × L)) (hΨ : cnfWidth Ψ ≤ W) (z : Fin K → Bool) (q : ℕ) :
    ∑ ρ : Fin K → BlockProj L,
      (∏ i : Fin K, μ i (ρ i)) *
        (if (projectCNF ρ Ψ).eval z = true ∧ q < certOneAt (projectCNF ρ Ψ).eval z then (1 : ℝ)
         else 0) ≤
      ∑ Λ ∈ Finset.Icc ((q + 1 + 2 * W) / (2 * W + 1)) K,
        (2 : ℝ) ^ (-(γ - 2 * Real.logb 2 K) * (Λ : ℝ)) := by
  classical
  let allFams (Λ : ℕ) : Finset (Finset (Finset (Fin K))) :=
    Finset.univ.filter fun 𝒰 : Finset (Finset (Fin K)) =>
      (∀ U ∈ 𝒰, U.Nonempty) ∧ (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ≠ V → Disjoint U V) ∧
      (𝒰.biUnion id).card = Λ
  have hpointwise : ∀ ρ : Fin K → BlockProj L,
      (if (projectCNF ρ Ψ).eval z = true ∧ q < certOneAt (projectCNF ρ Ψ).eval z then (1 : ℝ)
       else 0) ≤
      ∑ Λ ∈ Finset.Icc ((q + 1 + 2 * W) / (2 * W + 1)) K,
        ∑ 𝒰 ∈ allFams Λ,
          if goodFamily W 𝒰 ∧ familySensitiveEvent Ψ z 𝒰 ρ then (1 : ℝ) else 0 := by
    intro ρ
    split_ifs with h
    · obtain ⟨𝒰, h𝒰good, hΛlo, hE⟩ := exists_goodFamily_of_cert_gt Ψ hΨ z q ρ h.1 h.2
      set Λ := (𝒰.biUnion id).card
      have hΛhi : Λ ≤ K := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (𝒰.biUnion id)
      have hΛmem : Λ ∈ Finset.Icc ((q + 1 + 2 * W) / (2 * W + 1)) K :=
        Finset.mem_Icc.mpr ⟨hΛlo, hΛhi⟩
      have h𝒰mem : 𝒰 ∈ allFams Λ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun U hU => (h𝒰good.1 U hU).1,
          fun _ hU _ hV hne => h𝒰good.2 hU hV hne, rfl⟩
      have h1 : (1 : ℝ) ≤
          ∑ 𝒰' ∈ allFams Λ,
            if goodFamily W 𝒰' ∧ familySensitiveEvent Ψ z 𝒰' ρ then (1 : ℝ) else 0 := by
        simpa only [h𝒰good, hE, and_self, ↓reduceIte] using
          Finset.single_le_sum
            (f := fun 𝒰' =>
              if goodFamily W 𝒰' ∧ familySensitiveEvent Ψ z 𝒰' ρ then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) h𝒰mem
      exact h1.trans (Finset.single_le_sum
        (f := fun Λ' => ∑ 𝒰' ∈ allFams Λ',
          if goodFamily W 𝒰' ∧ familySensitiveEvent Ψ z 𝒰' ρ then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hΛmem)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc ∑ ρ : Fin K → BlockProj L,
        (∏ i : Fin K, μ i (ρ i)) *
          (if (projectCNF ρ Ψ).eval z = true ∧ q < certOneAt (projectCNF ρ Ψ).eval z then (1 : ℝ)
           else 0)
      ≤ ∑ ρ : Fin K → BlockProj L, (∏ i : Fin K, μ i (ρ i)) *
          ∑ Λ ∈ Finset.Icc ((q + 1 + 2 * W) / (2 * W + 1)) K,
            ∑ 𝒰 ∈ allFams Λ,
              if goodFamily W 𝒰 ∧ familySensitiveEvent Ψ z 𝒰 ρ then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun ρ _ =>
          mul_le_mul_of_nonneg_left (hpointwise ρ) (Finset.prod_nonneg fun i _ => hμ_nonneg _ _)
    _ = ∑ Λ ∈ Finset.Icc ((q + 1 + 2 * W) / (2 * W + 1)) K,
          ∑ 𝒰 ∈ allFams Λ,
            ∑ ρ : Fin K → BlockProj L,
              (∏ i : Fin K, μ i (ρ i)) *
                (if goodFamily W 𝒰 ∧ familySensitiveEvent Ψ z 𝒰 ρ then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Λ _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ Λ ∈ Finset.Icc ((q + 1 + 2 * W) / (2 * W + 1)) K,
          ∑ _𝒰 ∈ allFams Λ, (2 : ℝ) ^ (-γ * (Λ : ℝ)) := by
        refine Finset.sum_le_sum fun Λ _ => Finset.sum_le_sum fun 𝒰 h𝒰 => ?_
        have hΛeq : (𝒰.biUnion id).card = Λ := (Finset.mem_filter.mp h𝒰).2.2.2
        by_cases hg : goodFamily W 𝒰
        · simp only [hg, true_and]
          rw [← hΛeq]
          exact prob_familySensitiveEvent_le μ hμ_nonneg hμ_sum hsens Ψ hΨ z 𝒰 hg
        · simp only [hg, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          positivity
    _ ≤ ∑ Λ ∈ Finset.Icc ((q + 1 + 2 * W) / (2 * W + 1)) K,
          (2 : ℝ) ^ (-(γ - 2 * Real.logb 2 K) * (Λ : ℝ)) := by
        refine Finset.sum_le_sum fun Λ hΛ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hΛK : Λ ≤ K := (Finset.mem_Icc.mp hΛ).2
        have hcard : ((allFams Λ).card : ℝ) ≤ (K : ℝ) ^ (2 * Λ) := by
          exact_mod_cast card_disjoint_families_le hΛK
        by_cases hΛ0 : Λ = 0
        · subst hΛ0
          simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, pow_zero] at hcard ⊢
          exact hcard
        · have hKpos : (0 : ℝ) < K := by
            have : 0 < K := Nat.pos_of_ne_zero (by omega)
            exact_mod_cast this
          have hpowK : (K : ℝ) ^ (2 * Λ) = (2 : ℝ) ^ (2 * Real.logb 2 K * (Λ : ℝ)) := by
            rw [← Real.rpow_natCast (K : ℝ) (2 * Λ)]
            have hK2 : (K : ℝ) = (2 : ℝ) ^ Real.logb 2 K :=
              (Real.rpow_logb (by norm_num) (by norm_num) hKpos).symm
            conv_lhs => rw [hK2]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            push_cast
            congr 1; ring
          calc ((allFams Λ).card : ℝ) * (2 : ℝ) ^ (-γ * (Λ : ℝ))
              ≤ (K : ℝ) ^ (2 * Λ) * (2 : ℝ) ^ (-γ * (Λ : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = (2 : ℝ) ^ (2 * Real.logb 2 K * (Λ : ℝ)) * (2 : ℝ) ^ (-γ * (Λ : ℝ)) := by
                rw [hpowK]
            _ = (2 : ℝ) ^ (-(γ - 2 * Real.logb 2 K) * (Λ : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; ring

end BooleanFunction

end PaperLib
