module

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Perfect Matching Principle (`Count₂`) and Propositional Proof Systems

This module defines the propositional perfect matching principle `Count₂` (`count2CNF n`) on `n`
vertices over unordered-pair edge variables `Edge n`, together with monomial-size complexity for
Sum-of-Squares refutations (`sosRefutationSize`, `SOSRefutableInSize`) and a bounded-depth
unbounded-fan-in De Morgan Frege proof system (`DepthFormula`, `AC0Frege.IsProof`,
`AC0FregeRefutableInDepthSize`).

All definitions and results in this file are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProofComplexity.Edge`: unordered distinct pairs `{u, v}` of elements of `Fin n`,
  canonically represented by `fst < snd`.
* `PaperLib.ProofComplexity.count2CNF`: the CNF encoding of the perfect matching principle
  `Count₂(n)` on `n` vertices.
* `PaperLib.ProofComplexity.sosRefutationSize`, `PaperLib.ProofComplexity.SOSRefutableInSize`:
  monomial-count size of a Sum-of-Squares refutation.
* `PaperLib.ProofComplexity.DepthFormula`, `PaperLib.ProofComplexity.AC0Frege.IsProof`,
  `PaperLib.ProofComplexity.AC0FregeRefutableInDepthSize`: bounded-depth unbounded-fan-in Frege
  proofs and refutation complexity.

## Main results

* `PaperLib.ProofComplexity.satisfiable_count2CNF_iff`: `count2CNF n` is satisfiable if and only
  if `n` is even.
* `PaperLib.ProofComplexity.not_satisfiable_count2CNF_of_odd`: `count2CNF n` is unsatisfiable for
  every odd `n`.
* `PaperLib.ProofComplexity.AC0Frege.IsProof.eval`: soundness of bounded-depth Frege proofs.
* `PaperLib.ProofComplexity.not_satisfiable_of_ac0Frege_refutation`: soundness of bounded-depth
  Frege refutations of CNF formulas.

## References

* M. Ajtai, *Parity and the pigeonhole principle*, in *Feasible Mathematics*, Birkhäuser, 1990,
  pp. 1–24.
* J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge
  University Press, 1995, ISBN 978-0-521-45205-2.
* A. Atserias and T. Hakoniemi, *Size-Degree Trade-offs for Sums-of-Squares and Positivstellensatz
  Proofs*, CCC 2019, LIPIcs 137, pp. 24:1–24:20, doi:10.4230/LIPIcs.CCC.2019.24.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib.Logic.PL MvPolynomial

/-! ### Unordered edge variables for `Count₂` -/

/-- An unordered pair of distinct vertices in `Fin n`, canonically stored with `fst < snd`. -/
@[ext]
structure Edge (n : ℕ) where
  /-- The smaller endpoint of the edge. -/
  fst : Fin n
  /-- The larger endpoint of the edge. -/
  snd : Fin n
  /-- Strict ordering ensuring canonical representation and distinct endpoints. -/
  lt : fst < snd
deriving DecidableEq

namespace Edge

/-- Boolean incidence predicate: `e.incident k` holds iff `k` is an endpoint of `e`. -/
@[expose] def incident {n : ℕ} (e : Edge n) (k : Fin n) : Bool :=
  decide (e.fst = k ∨ e.snd = k)

/-- Incidence as a proposition. -/
theorem incident_eq_true_iff {n : ℕ} (e : Edge n) (k : Fin n) :
    e.incident k = true ↔ e.fst = k ∨ e.snd = k := by
  simp [incident]

/-- Construct the canonical edge connecting two distinct vertices `u ≠ v`. -/
def mkPair {n : ℕ} {u v : Fin n} (h : u ≠ v) : Edge n :=
  if hlt : u < v then ⟨u, v, hlt⟩ else ⟨v, u, lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- Symmetry of `mkPair`. -/
theorem mkPair_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    mkPair h = mkPair h.symm := by
  ext <;> simp only [mkPair] <;> split_ifs <;> omega

/-- `u` is incident to `mkPair h`. -/
theorem incident_mkPair_left {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (mkPair h).incident u = true := by
  simp only [mkPair, incident_eq_true_iff]
  split_ifs <;> simp

/-- `v` is incident to `mkPair h`. -/
theorem incident_mkPair_right {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (mkPair h).incident v = true := by
  simp only [mkPair, incident_eq_true_iff]
  split_ifs <;> simp

/-- Any vertex incident to `mkPair h` equals `u` or `v`. -/
theorem eq_or_eq_of_incident_mkPair {n : ℕ} {u v w : Fin n} (h : u ≠ v)
    (hw : (mkPair h).incident w = true) : w = u ∨ w = v := by
  simp only [mkPair, incident_eq_true_iff] at hw
  split_ifs at hw <;> rcases hw with rfl | rfl <;> simp

/-- Given a vertex `k` incident to `e`, return the other endpoint of `e`. -/
def other {n : ℕ} (e : Edge n) (k : Fin n) : Fin n :=
  if e.fst = k then e.snd else e.fst

/-- If `e` is incident to `k`, then `e.other k ≠ k`. -/
theorem other_ne {n : ℕ} {e : Edge n} {k : Fin n} (h : e.incident k = true) :
    e.other k ≠ k := by
  rcases (incident_eq_true_iff e k).mp h with rfl | rfl
  · simp [other, ne_of_gt e.lt]
  · simp [other, ne_of_lt e.lt]

/-- `e` is incident to `e.other k` whenever `e` is incident to `k`. -/
theorem incident_other {n : ℕ} {e : Edge n} {k : Fin n} (h : e.incident k = true) :
    e.incident (e.other k) = true := by
  rcases (incident_eq_true_iff e k).mp h with rfl | rfl
  · simp [other, incident_eq_true_iff]
  · simp [other, ne_of_lt e.lt, incident_eq_true_iff]

/-- Applying `other` twice recovers `k`. -/
theorem other_other {n : ℕ} {e : Edge n} {k : Fin n} (h : e.incident k = true) :
    e.other (e.other k) = k := by
  rcases (incident_eq_true_iff e k).mp h with rfl | rfl
  · simp [other, ne_of_lt e.lt]
  · simp [other, ne_of_lt e.lt]

/-- Reconstructing `e` from an incident vertex `k` and `e.other k`. -/
theorem mkPair_other {n : ℕ} {e : Edge n} {k : Fin n} (h : e.incident k = true) :
    mkPair (other_ne h).symm = e := by
  rcases (incident_eq_true_iff e k).mp h with rfl | rfl
  · ext <;> simp [mkPair, other, e.lt]
  · have hnot : ¬ e.snd < e.fst := not_lt.mpr e.lt.le
    ext <;> simp [mkPair, other, ne_of_lt e.lt, hnot]

/-- Explicit enumeration of all edges on `Fin n`. -/
def allList (n : ℕ) : List (Edge n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if h : i < j then some ⟨i, j, h⟩ else none

/-- Every edge appears in `allList n`. -/
theorem mem_allList {n : ℕ} (e : Edge n) : e ∈ allList n := by
  simp only [allList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  refine ⟨e.fst, e.snd, ?_⟩
  simp [e.lt]

/-- `allList n` has no duplicate entries. -/
theorem nodup_allList (n : ℕ) : (allList n).Nodup := by
  rw [allList, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.filterMap (fun a b c ha hb => ?_) (List.nodup_finRange n)
    split_ifs at ha hb with h1 h2
    · cases ha; cases hb; rfl
    · cases hb
    · cases ha
    · cases ha
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => ?_
    intro e he1 he2
    rw [List.mem_filterMap] at he1 he2
    rcases he1 with ⟨b1, _, hb1⟩
    rcases he2 with ⟨b2, _, hb2⟩
    split_ifs at hb1 hb2
    cases hb1; cases hb2; exact hij rfl

instance instFintype (n : ℕ) : Fintype (Edge n) where
  elems := ⟨allList n, nodup_allList n⟩
  complete := mem_allList

end Edge

/-! ### The Perfect Matching Principle `Count₂` -/

/-- All edges incident to vertex `k : Fin n`, listed in canonical order. -/
@[expose] def incidentEdges {n : ℕ} (k : Fin n) : List (Edge n) :=
  (Edge.allList n).filter fun e => e.incident k

/-- Membership in `incidentEdges k`. -/
theorem mem_incidentEdges_iff {n : ℕ} {k : Fin n} {e : Edge n} :
    e ∈ incidentEdges k ↔ e.incident k = true := by
  simp [incidentEdges, Edge.mem_allList]

/-- Coverage clause for vertex `k`: at least one incident edge is selected. -/
@[expose] def count2CoverClause {n : ℕ} (k : Fin n) : Clause (Edge n) :=
  (incidentEdges k).map fun e => (e, true)

/-- Expansion of `count2CoverClause k` as a mapped list over `incidentEdges k`. -/
theorem count2CoverClause_eq_map {n : ℕ} (k : Fin n) :
    count2CoverClause k = (incidentEdges k).map fun e => (e, true) := rfl

/-- Disjointness clauses for vertex `k`: no two distinct incident edges are both selected. -/
@[expose] def count2DisjointClauses {n : ℕ} (k : Fin n) : CNF (Edge n) :=
  (incidentEdges k).flatMap fun e₁ =>
    ((incidentEdges k).filter (fun e₂ => decide (e₁ ≠ e₂))).map fun e₂ =>
      [(e₁, false), (e₂, false)]

/-- Membership characterization of `count2DisjointClauses k`. -/
theorem mem_count2DisjointClauses_iff {n : ℕ} {k : Fin n} {c : Clause (Edge n)} :
    c ∈ count2DisjointClauses k ↔
      ∃ e₁, e₁.incident k = true ∧ ∃ e₂, e₂.incident k = true ∧ e₁ ≠ e₂ ∧
        c = [(e₁, false), (e₂, false)] := by
  simp only [count2DisjointClauses, List.mem_flatMap, List.mem_map, List.mem_filter,
    mem_incidentEdges_iff, decide_eq_true_eq]
  exact ⟨fun ⟨e₁, h₁, e₂, ⟨h₂, hne⟩, hc⟩ => ⟨e₁, h₁, e₂, h₂, hne, hc.symm⟩,
    fun ⟨e₁, h₁, e₂, h₂, hne, hc⟩ => ⟨e₁, h₁, e₂, ⟨h₂, hne⟩, hc.symm⟩⟩

/-- The CNF encoding of the perfect matching principle `Count₂(n)` on `n` vertices. -/
@[expose] def count2CNF (n : ℕ) : CNF (Edge n) :=
  (List.finRange n).map count2CoverClause ++
    (List.finRange n).flatMap count2DisjointClauses

/-- Expansion of `count2CNF n` into coverage and disjointness clauses. -/
theorem count2CNF_eq_append (n : ℕ) :
    count2CNF n = (List.finRange n).map count2CoverClause ++
      (List.finRange n).flatMap count2DisjointClauses := rfl

/-- Every coverage clause lies in `count2CNF n`. -/
theorem count2CoverClause_mem {n : ℕ} (k : Fin n) :
    count2CoverClause k ∈ count2CNF n :=
  List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩)

/-- Every pairwise disjointness clause lies in `count2CNF n`. -/
theorem count2DisjointClause_mem {n : ℕ} {k : Fin n} {e₁ e₂ : Edge n}
    (h₁ : e₁.incident k = true) (h₂ : e₂.incident k = true) (hne : e₁ ≠ e₂) :
    [(e₁, false), (e₂, false)] ∈ count2CNF n := by
  refine List.mem_append_right _ ?_
  simp only [List.mem_flatMap, List.mem_finRange, true_and, count2DisjointClauses, List.mem_map,
    List.mem_filter, mem_incidentEdges_iff, decide_eq_true_eq]
  exact ⟨k, e₁, h₁, e₂, ⟨h₂, hne⟩, rfl⟩

/-- Semantic characterization of `count2CNF n`: an assignment `σ` satisfies `count2CNF n` iff every
vertex `k : Fin n` has a unique selected incident edge. -/
theorem eval_count2CNF_eq_true_iff {n : ℕ} (σ : Edge n → Bool) :
    (count2CNF n).eval σ = true ↔ ∀ k : Fin n, ∃! e : Edge n, e.incident k = true ∧ σ e = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h k
    have hcov := h _ (count2CoverClause_mem k)
    rw [Clause.eval_eq_true_iff] at hcov
    obtain ⟨l, hl, hle⟩ := hcov
    simp only [count2CoverClause, List.mem_map, mem_incidentEdges_iff] at hl
    obtain ⟨e, he, rfl⟩ := hl
    have hle' : σ e = true := by simpa using hle
    refine ⟨e, ⟨he, hle'⟩, fun e' ⟨he', hσ'⟩ => ?_⟩
    by_contra hne
    have hdisj := h _ (count2DisjointClause_mem he' he hne)
    rw [Clause.eval_eq_true_iff] at hdisj
    rcases hdisj with ⟨l, hl, hle''⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [hσ', hle'] at hle''
  · intro h c hc
    rw [count2CNF, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hc
      obtain ⟨e, ⟨he, hσ⟩, _⟩ := h k
      rw [Clause.eval_eq_true_iff]
      exact ⟨(e, true), List.mem_map.2 ⟨e, mem_incidentEdges_iff.2 he, rfl⟩, by simp [hσ]⟩
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, count2DisjointClauses,
        List.mem_map, List.mem_filter, mem_incidentEdges_iff, decide_eq_true_eq] at hc
      obtain ⟨k, e₁, h₁, e₂, ⟨h₂, hne⟩, rfl⟩ := hc
      obtain ⟨e, _, huniq⟩ := h k
      rw [Clause.eval_eq_true_iff]
      by_cases hσ1 : σ e₁ = true
      · have hσ2 : σ e₂ = false := by
          by_contra h2t
          have h2' : σ e₂ = true := Bool.eq_true_of_not_eq_false h2t
          exact hne ((huniq e₁ ⟨h₁, hσ1⟩).trans (huniq e₂ ⟨h₂, h2'⟩).symm)
        exact ⟨(e₂, false), by simp, by simp [hσ2]⟩
      · exact ⟨(e₁, false), by simp, by simp [Bool.eq_false_iff.2 hσ1]⟩

/-- A fixed-point-free involution on a finite type implies its cardinality is even. -/
private theorem even_card_of_fixedPointFree_involution {α : Type*} [Fintype α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) : Even (Fintype.card α) := by
  classical
  have haux : ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → Even s.card := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨0, rfl⟩
      · let t := (s.erase x).erase (f x)
        have hfx : f x ∈ s := hs x hx
        have hne_x : f x ≠ x := hne x
        have htsub : t ⊂ s := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy), fun heq => ?_⟩
          have : x ∈ t := heq ▸ hx
          exact (Finset.mem_erase.1 (Finset.mem_erase.1 this).2).1 rfl
        have htclosed : ∀ y ∈ t, f y ∈ t := by
          intro y hy
          have h1 : y ≠ f x := (Finset.mem_erase.1 hy).1
          have hy' := (Finset.mem_erase.1 hy).2
          have h2 : y ≠ x := (Finset.mem_erase.1 hy').1
          have hys : y ∈ s := (Finset.mem_erase.1 hy').2
          refine Finset.mem_erase.2 ⟨fun h => h2 (by rw [← hinv y, h, hinv]),
            Finset.mem_erase.2 ⟨fun h => h1 (by rw [← hinv y, h]), hs y hys⟩⟩
        obtain ⟨k, hk⟩ := ih t htsub htclosed
        have hfx_mem : f x ∈ s.erase x := Finset.mem_erase.2 ⟨hne_x, hfx⟩
        have hcard : s.card = t.card + 2 := by
          have h1 : t.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem
          have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
          omega
        exact ⟨k + 1, by rw [hcard, hk]; ring⟩
  simpa using haux Finset.univ (fun _ _ => Finset.mem_univ _)

/-- **`Count₂(n)` is satisfiable if and only if `n` is even.** -/
theorem satisfiable_count2CNF_iff (n : ℕ) : (count2CNF n).Satisfiable ↔ Even n := by
  constructor
  · rintro ⟨σ, hσ⟩
    have huniq := (eval_count2CNF_eq_true_iff σ).1 hσ
    choose e he_spec he_uniq using huniq
    let f : Fin n → Fin n := fun k => (e k).other k
    have hf_ne : ∀ k, f k ≠ k := fun k => Edge.other_ne (he_spec k).1
    have hf_edge : ∀ k, e (f k) = e k := fun k =>
      (he_uniq (f k) (e k) ⟨Edge.incident_other (he_spec k).1, (he_spec k).2⟩).symm
    have hf_inv : ∀ k, f (f k) = k := fun k => by
      dsimp [f]
      rw [hf_edge k]
      exact Edge.other_other (he_spec k).1
    simpa using even_card_of_fixedPointFree_involution f hf_inv hf_ne
  · rintro ⟨m, rfl⟩
    let σ : Edge (m + m) → Bool := fun e => decide (e.fst.1 % 2 = 0 ∧ e.snd.1 = e.fst.1 + 1)
    refine ⟨σ, (eval_count2CNF_eq_true_iff σ).2 fun k => ?_⟩
    by_cases hk : k.1 % 2 = 0
    · have hk1 : k.1 + 1 < m + m := by omega
      let e0 : Edge (m + m) := ⟨k, ⟨k.1 + 1, hk1⟩, by simp [Fin.lt_def]⟩
      refine ⟨e0, ⟨by simp [e0, Edge.incident_eq_true_iff], by simp [σ, e0, hk]⟩, ?_⟩
      rintro e ⟨he, hσe⟩
      simp only [σ, decide_eq_true_eq] at hσe
      rcases (Edge.incident_eq_true_iff e k).1 he with h1 | h2
      · ext <;> simp [e0, h1, hσe.2]
      · omega
    · have hk1 : 0 < k.1 := by omega
      let e0 : Edge (m + m) := ⟨⟨k.1 - 1, by omega⟩, k, by simp [Fin.lt_def]; omega⟩
      refine ⟨e0, ⟨by simp [e0, Edge.incident_eq_true_iff], by simp [σ, e0]; omega⟩, ?_⟩
      rintro e ⟨he, hσe⟩
      simp only [σ, decide_eq_true_eq] at hσe
      rcases (Edge.incident_eq_true_iff e k).1 he with h1 | h2
      · omega
      · ext <;> simp [e0] <;> omega

/-- For every odd `n`, `count2CNF n` is unsatisfiable. -/
theorem not_satisfiable_count2CNF_of_odd {n : ℕ} (hn : Odd n) : ¬ (count2CNF n).Satisfiable := by
  rw [satisfiable_count2CNF_iff]
  exact Nat.not_even_iff_odd.2 hn

/-- `count2CNF 1` contains the empty clause, yielding a size-1 PCR refutation over any ring. -/
theorem count2CNF_one_pcr_refutable (R : Type*) [CommRing R] :
    PC.RefutableInSize ((count2CNF 1).toPCRPolys R) 1 := by
  have hempty : ([] : Clause (Edge 1)) ∈ count2CNF 1 := by
    have h := count2CoverClause_mem (n := 1) (0 : Fin 1)
    have hnil : incidentEdges (n := 1) (0 : Fin 1) = [] := by
      cases hlist : incidentEdges (n := 1) (0 : Fin 1) with
      | nil => rfl
      | cons e _ =>
        exfalso
        exact absurd e.lt (by omega)
    simpa [count2CoverClause, hnil] using h
  have h1mem : (1 : MvPolynomial (Literal (Edge 1)) R) ∈ (count2CNF 1).toPCRPolys R := by
    simpa using CNF.toPCRPoly_mem_toPCRPolys (R := R) hempty
  refine ⟨[1], PC.IsProof.nil.mem h1mem, List.mem_cons_self, ?_⟩
  simp only [PC.size_cons, PC.size_nil, add_zero]
  simpa using Clause.card_support_toPCRPoly_le (R := R) ([] : Clause (Edge 1))

/-! ### Monomial-count size for Sum-of-Squares refutations -/

/-- The monomial-count size of a Sum-of-Squares refutation `r`: the total number of monomials
across all ideal multipliers (weighted by axiom support size) and all squared polynomials. -/
@[expose] def sosRefutationSize {σ R : Type*} [CommRing R] [LinearOrder R]
    {F : List (MvPolynomial σ R)} {d : ℕ} (r : SOS.Refutation F d) : ℕ :=
  (∑ i : Fin F.length, (F.get i).support.card * (r.mult i).support.card) +
    (r.squares.map fun p => p.2.support.card).sum

/-- Expansion of `sosRefutationSize r` as multiplier-weighted support sum plus squares sum. -/
theorem sosRefutationSize_eq_sum {σ R : Type*} [CommRing R] [LinearOrder R]
    {F : List (MvPolynomial σ R)} {d : ℕ} (r : SOS.Refutation F d) :
    sosRefutationSize r =
      (∑ i : Fin F.length, (F.get i).support.card * (r.mult i).support.card) +
        (r.squares.map fun p => p.2.support.card).sum := rfl

/-- A polynomial system `F` has a Sum-of-Squares refutation of size at most `s`. -/
@[expose] def SOSRefutableInSize {σ R : Type*} [CommRing R] [LinearOrder R]
    (F : List (MvPolynomial σ R)) (s : ℕ) : Prop :=
  ∃ d, ∃ r : SOS.Refutation F d, sosRefutationSize r ≤ s

/-- Monotonicity of `SOSRefutableInSize` in the size bound. -/
theorem SOSRefutableInSize.mono {σ R : Type*} [CommRing R] [LinearOrder R]
    {F : List (MvPolynomial σ R)} {s₁ s₂ : ℕ} (h : SOSRefutableInSize F s₁) (hs : s₁ ≤ s₂) :
    SOSRefutableInSize F s₂ :=
  let ⟨d, r, hr⟩ := h
  ⟨d, r, hr.trans hs⟩

/-- Soundness of `SOSRefutableInSize` over any strictly ordered ring. -/
theorem SOSRefutableInSize.not_exists_eval_eq_zero {σ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {F : List (MvPolynomial σ R)} {s : ℕ} (h : SOSRefutableInSize F s) :
    ¬ ∃ x : σ → R, ∀ f ∈ F, eval x f = 0 :=
  let ⟨_, r, _⟩ := h
  r.refutableInDegree.not_exists_eval_eq_zero

/-- Soundness of `SOSRefutableInSize` on PCR-encoded CNFs over `ℝ`. -/
theorem not_satisfiable_of_sosRefutableInSize {V : Type*} [DecidableEq V] [Fintype V]
    {φ : CNF V} {s : ℕ} (h : SOSRefutableInSize (φ.toPCRPolys ℝ) s) : ¬ φ.Satisfiable := by
  rw [← CNF.exists_commonZero_toPCRPolys_iff (K := ℝ)]
  exact h.not_exists_eval_eq_zero

/-! ### Bounded-depth unbounded-fan-in Frege (`AC⁰`-Frege) -/

/-- Unbounded-fan-in De Morgan propositional formulas over atoms `V`. -/
inductive DepthFormula (V : Type*) where
  /-- Propositional falsity `⊥`. -/
  | bot : DepthFormula V
  /-- Propositional variable. -/
  | var (v : V) : DepthFormula V
  /-- Negation `¬φ`. -/
  | neg (φ : DepthFormula V) : DepthFormula V
  /-- Unbounded-fan-in disjunction `⋁ L`. -/
  | or (L : List (DepthFormula V)) : DepthFormula V
  /-- Unbounded-fan-in conjunction `⋀ L`. -/
  | and (L : List (DepthFormula V)) : DepthFormula V

namespace DepthFormula

variable {V : Type*}

/-- Boolean evaluation of an unbounded-fan-in formula. -/
def eval (σ : V → Bool) : DepthFormula V → Bool
  | .bot => false
  | .var v => σ v
  | .neg φ => !(eval σ φ)
  | .or L => L.any (eval σ)
  | .and L => L.all (eval σ)

/-- Implication abbreviation `φ → ψ := ¬φ ∨ ψ`. -/
@[expose] def imp (φ ψ : DepthFormula V) : DepthFormula V :=
  .or [.neg φ, ψ]

/-- Expansion of `imp φ ψ` as `DepthFormula.or [.neg φ, ψ]`. -/
theorem imp_eq_or (φ ψ : DepthFormula V) : imp φ ψ = .or [.neg φ, ψ] := rfl

/-- Evaluation of implication. -/
@[simp] theorem eval_imp (σ : V → Bool) (φ ψ : DepthFormula V) :
    (imp φ ψ).eval σ = (!(φ.eval σ) || ψ.eval σ) := by
  simp [imp, eval]

/-- Alternation depth of an unbounded-fan-in formula (`bot`, `var`, and `neg` of depth-0 have
depth `0`, while `or` and `and` increment depth by `1`). -/
@[expose] def depth : DepthFormula V → ℕ
  | .bot => 0
  | .var _ => 0
  | .neg φ => depth φ
  | .or L => 1 + (L.map depth).foldr max 0
  | .and L => 1 + (L.map depth).foldr max 0

/-- Formula size measured as the number of connectives and atoms. -/
@[expose] def size : DepthFormula V → ℕ
  | .bot => 1
  | .var _ => 1
  | .neg φ => 1 + size φ
  | .or L => 1 + (L.map size).sum
  | .and L => 1 + (L.map size).sum

/-- Every formula has size at least `1`. -/
theorem one_le_size (φ : DepthFormula V) : 1 ≤ φ.size := by
  cases φ <;> simp [size]

@[simp] theorem depth_bot : (DepthFormula.bot : DepthFormula V).depth = 0 := by rw [depth]

@[simp] theorem depth_var (v : V) : (DepthFormula.var v).depth = 0 := by rw [depth]

@[simp] theorem depth_neg (φ : DepthFormula V) : (DepthFormula.neg φ).depth = φ.depth := by
  rw [depth]

@[simp] theorem depth_or (L : List (DepthFormula V)) :
    (DepthFormula.or L).depth = 1 + (L.map depth).foldr max 0 := by
  rw [depth]

@[simp] theorem depth_and (L : List (DepthFormula V)) :
    (DepthFormula.and L).depth = 1 + (L.map depth).foldr max 0 := by
  rw [depth]

/-- Depth of an implication. -/
@[simp] theorem depth_imp (φ ψ : DepthFormula V) :
    (imp φ ψ).depth = 1 + max φ.depth ψ.depth := by
  simp [imp]

@[simp] theorem size_bot : (DepthFormula.bot : DepthFormula V).size = 1 := by rw [size]

@[simp] theorem size_var (v : V) : (DepthFormula.var v).size = 1 := by rw [size]

@[simp] theorem size_neg (φ : DepthFormula V) : (DepthFormula.neg φ).size = 1 + φ.size := by
  rw [size]

@[simp] theorem size_or (L : List (DepthFormula V)) :
    (DepthFormula.or L).size = 1 + (L.map size).sum := by
  rw [size]

@[simp] theorem size_and (L : List (DepthFormula V)) :
    (DepthFormula.and L).size = 1 + (L.map size).sum := by
  rw [size]

/-- Size of an implication. -/
@[simp] theorem size_imp (φ ψ : DepthFormula V) :
    (imp φ ψ).size = 2 + φ.size + ψ.size := by
  simp [imp]; omega

/-- Translate a literal `(v, b)` to a depth-`0` formula. -/
@[expose] def ofLiteral (l : Literal V) : DepthFormula V :=
  if l.2 then .var l.1 else .neg (.var l.1)

/-- Positive literal translation. -/
@[simp] theorem ofLiteral_pos (v : V) : ofLiteral (v, true) = .var v := rfl

/-- Negative literal translation. -/
@[simp] theorem ofLiteral_neg (v : V) : ofLiteral (v, false) = .neg (.var v) := rfl

@[simp] theorem depth_ofLiteral (l : Literal V) : (ofLiteral l).depth = 0 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [ofLiteral]

theorem size_ofLiteral_le (l : Literal V) : (ofLiteral l).size ≤ 2 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [ofLiteral]

/-- `ofLiteral` preserves Boolean semantics. -/
@[simp] theorem eval_ofLiteral (σ : V → Bool) (l : Literal V) :
    (ofLiteral l).eval σ = Literal.eval σ l := by
  rcases l with ⟨v, _ | _⟩ <;> simp [ofLiteral, eval, Literal.eval]

/-- Translate a CNF clause to an unbounded-fan-in disjunction of literals. -/
@[expose] def ofClause (c : Clause V) : DepthFormula V :=
  .or (c.map ofLiteral)

/-- Expansion of `ofClause c` as `.or (c.map ofLiteral)`. -/
theorem ofClause_eq_or (c : Clause V) : ofClause c = .or (c.map ofLiteral) := rfl

/-- Depth of a translated clause is `1`. -/
@[simp] theorem depth_ofClause (c : Clause V) : (ofClause c).depth = 1 := by
  rw [ofClause, depth_or, List.map_map]
  have h0 : ∀ L : List (Literal V), (L.map (depth ∘ ofLiteral)).foldr max 0 = 0 := by
    intro L; induction L with | nil => rfl | cons a tl ih => simp [ih]
  rw [h0]

/-- `ofClause` preserves Boolean semantics. -/
@[simp] theorem eval_ofClause (σ : V → Bool) (c : Clause V) :
    (ofClause c).eval σ = c.eval σ := by
  simp only [ofClause, eval, Clause.eval, List.any_map]
  congr 1
  funext l
  exact eval_ofLiteral σ l

/-- Substitute each variable `v : V` by a formula `f v : DepthFormula W`. -/
def subst {W : Type*} (f : V → DepthFormula W) : DepthFormula V → DepthFormula W
  | .bot => .bot
  | .var v => f v
  | .neg φ => .neg (subst f φ)
  | .or L => .or (L.map (subst f))
  | .and L => .and (L.map (subst f))

@[simp] theorem subst_bot {W : Type*} (f : V → DepthFormula W) : subst f .bot = .bot := by
  rw [subst]

@[simp] theorem subst_var {W : Type*} (f : V → DepthFormula W) (v : V) :
    subst f (.var v) = f v := by
  rw [subst]

@[simp] theorem subst_neg {W : Type*} (f : V → DepthFormula W) (φ : DepthFormula V) :
    subst f (.neg φ) = .neg (subst f φ) := by
  rw [subst]

@[simp] theorem subst_or {W : Type*} (f : V → DepthFormula W) (L : List (DepthFormula V)) :
    subst f (.or L) = .or (L.map (subst f)) := by
  rw [subst]

@[simp] theorem subst_and {W : Type*} (f : V → DepthFormula W) (L : List (DepthFormula V)) :
    subst f (.and L) = .and (L.map (subst f)) := by
  rw [subst]

@[simp] theorem subst_imp {W : Type*} (f : V → DepthFormula W) (φ ψ : DepthFormula V) :
    subst f (imp φ ψ) = imp (subst f φ) (subst f ψ) := by
  simp [imp]

private theorem list_any_congr_mem {α : Type*} {L : List α} {p q : α → Bool}
    (h : ∀ a ∈ L, p a = q a) : L.any p = L.any q := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem list_all_congr_mem {α : Type*} {L : List α} {p q : α → Bool}
    (h : ∀ a ∈ L, p a = q a) : L.all p = L.all q := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Evaluation of a substituted formula equals evaluation under the composed assignment. -/
theorem eval_subst {W : Type*} (f : V → DepthFormula W) (σ : W → Bool) :
    ∀ φ : DepthFormula V, (φ.subst f).eval σ = φ.eval (fun v => (f v).eval σ)
  | .bot => by simp [eval]
  | .var v => by simp [eval]
  | .neg φ => by simp [eval, eval_subst f σ φ]
  | .or L => by
      simp only [subst_or, eval, List.any_map]
      exact list_any_congr_mem fun ψ _ => eval_subst f σ ψ
  | .and L => by
      simp only [subst_and, eval, List.all_map]
      exact list_all_congr_mem fun ψ _ => eval_subst f σ ψ
termination_by φ => φ

private theorem foldr_max_le_foldr_max {α : Type*} (L : List α) (f g : α → ℕ)
    (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).foldr max 0 ≤ (L.map g).foldr max 0 := by
  induction L with
  | nil => exact le_rfl
  | cons a tl ih =>
    exact max_le_max (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem sum_map_le_mul {α : Type*} (L : List α) (f g : α → ℕ) (k : ℕ)
    (h : ∀ a ∈ L, f a ≤ k * g a) :
    (L.map f).sum ≤ k * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Substituting depth-`0` formulas (literals or constants) does not increase formula depth. -/
theorem depth_subst_le {W : Type*} {f : V → DepthFormula W} (hf : ∀ v, (f v).depth = 0) :
    ∀ φ : DepthFormula V, (φ.subst f).depth ≤ φ.depth
  | .bot => by simp
  | .var v => by simp [hf v]
  | .neg φ => by
      simp only [subst_neg, depth]
      exact depth_subst_le hf φ
  | .or L => by
      simp only [subst_or, depth, List.map_map]
      exact Nat.add_le_add_left (foldr_max_le_foldr_max L _ _ fun a ha => depth_subst_le hf a) 1
  | .and L => by
      simp only [subst_and, depth, List.map_map]
      exact Nat.add_le_add_left (foldr_max_le_foldr_max L _ _ fun a ha => depth_subst_le hf a) 1
termination_by φ => φ

/-- Substituting size-`≤ k` formulas increases formula size by at most a factor of `k`. -/
theorem size_subst_le {W : Type*} {f : V → DepthFormula W} {k : ℕ} (hk : 1 ≤ k)
    (hf : ∀ v, (f v).size ≤ k) :
    ∀ φ : DepthFormula V, (φ.subst f).size ≤ k * φ.size
  | .bot => by simp [hk]
  | .var v => by simpa [size] using hf v
  | .neg φ => by
      have ih := size_subst_le hk hf φ
      simp only [subst_neg, size, mul_add, mul_one]
      omega
  | .or L => by
      simp only [subst_or, size, List.map_map, mul_add, mul_one]
      have hsum := sum_map_le_mul L (size ∘ subst f) size k fun a _ => size_subst_le hk hf a
      omega
  | .and L => by
      simp only [subst_and, size, List.map_map, mul_add, mul_one]
      have hsum := sum_map_le_mul L (size ∘ subst f) size k fun a _ => size_subst_le hk hf a
      omega
termination_by φ => φ

end DepthFormula

namespace AC0Frege

open DepthFormula

variable {V : Type*}

/-- Standard sound axiom schemas for unbounded-fan-in De Morgan Frege proofs. -/
inductive IsAxiom : DepthFormula V → Prop
  /-- Excluded middle `¬φ ∨ φ`. -/
  | em (φ : DepthFormula V) : IsAxiom (.or [.neg φ, φ])
  /-- Double negation elimination `¬¬φ → φ`. -/
  | dne (φ : DepthFormula V) : IsAxiom (imp (.neg (.neg φ)) φ)
  /-- Double negation introduction `φ → ¬¬φ`. -/
  | dni (φ : DepthFormula V) : IsAxiom (imp φ (.neg (.neg φ)))
  /-- Explosion `⊥ → φ`. -/
  | exfalso (φ : DepthFormula V) : IsAxiom (imp .bot φ)
  /-- Disjunction introduction from a member `φ ∈ L`. -/
  | orIntro (φ : DepthFormula V) (L : List (DepthFormula V)) (h : φ ∈ L) :
      IsAxiom (imp φ (.or L))
  /-- De Morgan duality `¬(⋁ L) → ⋀ (L.map ¬)`. -/
  | notOrToAnd (L : List (DepthFormula V)) :
      IsAxiom (imp (.neg (.or L)) (.and (L.map .neg)))
  /-- De Morgan duality `⋀ (L.map ¬) → ¬(⋁ L)`. -/
  | andToNotOr (L : List (DepthFormula V)) :
      IsAxiom (imp (.and (L.map .neg)) (.neg (.or L)))
  /-- Conjunction elimination `⋀ L → φ` for `φ ∈ L`. -/
  | andElim (φ : DepthFormula V) (L : List (DepthFormula V)) (h : φ ∈ L) :
      IsAxiom (imp (.and L) φ)
  /-- Weakening / K-axiom `φ → (ψ → φ)`. -/
  | k (φ ψ : DepthFormula V) : IsAxiom (imp φ (imp ψ φ))
  /-- Distribution / S-axiom `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | s (φ ψ χ : DepthFormula V) : IsAxiom (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))

/-- Every `AC0Frege` axiom schema is a Boolean tautology. -/
theorem IsAxiom.eval {φ : DepthFormula V} (h : IsAxiom φ) (σ : V → Bool) : φ.eval σ = true := by
  cases h with
  | em φ => cases hφ : φ.eval σ <;> simp [DepthFormula.eval, hφ]
  | dne φ => cases hφ : φ.eval σ <;> simp [DepthFormula.eval, hφ]
  | dni φ => cases hφ : φ.eval σ <;> simp [DepthFormula.eval, hφ]
  | exfalso φ => simp [DepthFormula.eval]
  | orIntro φ L hmem =>
    simp only [eval_imp, DepthFormula.eval, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
    by_cases hφ : φ.eval σ = true
    · exact Or.inr ⟨φ, hmem, hφ⟩
    · exact Or.inl (Bool.eq_false_iff.2 hφ)
  | notOrToAnd L =>
    simp only [eval_imp, DepthFormula.eval, Bool.not_not, Bool.or_eq_true, List.any_eq_true,
      List.all_eq_true, List.mem_map]
    by_cases h : ∃ ψ ∈ L, ψ.eval σ = true
    · exact Or.inl h
    · push Not at h
      refine Or.inr fun _ ⟨ψ, hψ, hEq⟩ => ?_
      rw [← hEq, DepthFormula.eval, Bool.not_eq_true']
      exact Bool.eq_false_iff.2 (h ψ hψ)
  | andToNotOr L =>
    simp only [eval_imp, DepthFormula.eval, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false,
      List.mem_map]
    by_cases h : ∃ ψ ∈ L, ψ.eval σ = true
    · rcases h with ⟨ψ, hψ, htrue⟩
      exact Or.inl ⟨.neg ψ, ⟨ψ, hψ, rfl⟩, by simp [DepthFormula.eval, htrue]⟩
    · push Not at h
      refine Or.inr (Bool.eq_false_iff.2 fun hany => ?_)
      obtain ⟨ψ, hψ, htrue⟩ := List.any_eq_true.1 hany
      exact h ψ hψ htrue
  | andElim φ L hmem =>
    simp only [eval_imp, DepthFormula.eval, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false]
    by_cases hφ : φ.eval σ = true
    · exact Or.inr hφ
    · exact Or.inl ⟨φ, hmem, hφ⟩
  | k φ ψ =>
    cases hφ : φ.eval σ <;> cases hψ : ψ.eval σ <;> simp [hφ, hψ]
  | s φ ψ χ =>
    cases hφ : φ.eval σ <;> cases hψ : ψ.eval σ <;> cases hχ : χ.eval σ <;> simp [hφ, hψ, hχ]

/-- A bounded-depth unbounded-fan-in Frege proof of depth at most `d` from hypotheses `Γ`. -/
inductive IsProof (Γ : List (DepthFormula V)) (d : ℕ) : List (DepthFormula V) → Prop
  /-- Empty proof. -/
  | nil : IsProof Γ d []
  /-- Hypothesis line of depth at most `d`. -/
  | hyp {L φ} : IsProof Γ d L → φ ∈ Γ → φ.depth ≤ d → IsProof Γ d (φ :: L)
  /-- Axiom line of depth at most `d`. -/
  | ax {L φ} : IsProof Γ d L → IsAxiom φ → φ.depth ≤ d → IsProof Γ d (φ :: L)
  /-- Modus ponens from `φ` and `φ → ψ`. -/
  | mp {L φ ψ} : IsProof Γ d L → φ ∈ L → imp φ ψ ∈ L → ψ.depth ≤ d → IsProof Γ d (ψ :: L)
  /-- Conjunction introduction from all members of `S`. -/
  | andIntro {L S} : IsProof Γ d L → (∀ ψ ∈ S, ψ ∈ L) → (DepthFormula.and S).depth ≤ d →
      IsProof Γ d (.and S :: L)
  /-- Merging nested disjunctions (`or` flattening) / weakening of disjunction. -/
  | orWeak {L S T} : IsProof Γ d L → DepthFormula.or S ∈ L → (∀ ψ ∈ S, ψ ∈ T) →
      (DepthFormula.or T).depth ≤ d → IsProof Γ d (.or T :: L)

/-- Every axiom schema is preserved under variable substitution. -/
theorem IsAxiom.subst {W : Type*} (f : V → DepthFormula W) {φ : DepthFormula V}
    (h : IsAxiom φ) : IsAxiom (φ.subst f) := by
  cases h with
  | em φ => simpa using IsAxiom.em (φ.subst f)
  | dne φ => simpa using IsAxiom.dne (φ.subst f)
  | dni φ => simpa using IsAxiom.dni (φ.subst f)
  | exfalso φ => simpa using IsAxiom.exfalso (φ.subst f)
  | orIntro φ L hmem =>
    simpa using IsAxiom.orIntro (φ.subst f) (L.map (DepthFormula.subst f))
      (List.mem_map.2 ⟨φ, hmem, rfl⟩)
  | notOrToAnd L =>
    have hm : List.map (DepthFormula.subst f ∘ DepthFormula.neg) L =
        List.map (DepthFormula.neg ∘ DepthFormula.subst f) L :=
      List.map_congr_left fun x _ => by simp
    simpa [List.map_map, hm] using IsAxiom.notOrToAnd (L.map (DepthFormula.subst f))
  | andToNotOr L =>
    have hm : List.map (DepthFormula.subst f ∘ DepthFormula.neg) L =
        List.map (DepthFormula.neg ∘ DepthFormula.subst f) L :=
      List.map_congr_left fun x _ => by simp
    simpa [List.map_map, hm] using IsAxiom.andToNotOr (L.map (DepthFormula.subst f))
  | andElim φ L hmem =>
    simpa using IsAxiom.andElim (φ.subst f) (L.map (DepthFormula.subst f))
      (List.mem_map.2 ⟨φ, hmem, rfl⟩)
  | k φ ψ => simpa using IsAxiom.k (φ.subst f) (ψ.subst f)
  | s φ ψ χ => simpa using IsAxiom.s (φ.subst f) (ψ.subst f) (χ.subst f)

/-- Soundness of `AC0Frege.IsProof`. -/
theorem IsProof.eval {Γ L : List (DepthFormula V)} {d : ℕ} (h : IsProof Γ d L) {σ : V → Bool}
    (hΓ : ∀ γ ∈ Γ, γ.eval σ = true) : ∀ φ ∈ L, φ.eval σ = true := by
  induction h with
  | nil => simp
  | hyp _ hmem _ ih => exact List.forall_mem_cons.2 ⟨hΓ _ hmem, ih⟩
  | ax _ hax _ ih => exact List.forall_mem_cons.2 ⟨hax.eval σ, ih⟩
  | mp _ h1 h2 _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    have e1 := ih _ h1
    have e2 := ih _ h2
    simp only [eval_imp, e1, Bool.not_true, Bool.false_or] at e2
    exact e2
  | andIntro _ hS _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    simp only [DepthFormula.eval, List.all_eq_true]
    exact fun ψ hψ => ih ψ (hS ψ hψ)
  | orWeak _ hS hST _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    have eS := ih _ hS
    simp only [DepthFormula.eval, List.any_eq_true] at eS ⊢
    obtain ⟨ψ, hψ, htrue⟩ := eS
    exact ⟨ψ, hST ψ hψ, htrue⟩

/-- Proof size in `AC0Frege` is the sum of formula sizes across all proof lines. -/
@[expose] def proofSize (L : List (DepthFormula V)) : ℕ :=
  (L.map DepthFormula.size).sum

/-- Expansion of `AC0Frege.proofSize` as `(L.map DepthFormula.size).sum`. -/
theorem proofSize_eq_sum (L : List (DepthFormula V)) :
    proofSize L = (L.map DepthFormula.size).sum := rfl

@[simp] theorem proofSize_nil : proofSize ([] : List (DepthFormula V)) = 0 := rfl

@[simp] theorem proofSize_cons (φ : DepthFormula V) (L : List (DepthFormula V)) :
    proofSize (φ :: L) = φ.size + proofSize L := rfl

@[simp] theorem proofSize_append (L₁ L₂ : List (DepthFormula V)) :
    proofSize (L₁ ++ L₂) = proofSize L₁ + proofSize L₂ := by
  simp [proofSize]

/-- Monotonicity of `IsProof` in the hypothesis list. -/
theorem IsProof.mono {Γ Γ' L : List (DepthFormula V)} {d : ℕ}
    (h : IsProof Γ d L) (hsub : Γ ⊆ Γ') : IsProof Γ' d L := by
  induction h with
  | nil => exact .nil
  | hyp _ hmem hd ih => exact ih.hyp (hsub hmem) hd
  | ax _ hax hd ih => exact ih.ax hax hd
  | mp _ h1 h2 hd ih => exact ih.mp h1 h2 hd
  | andIntro _ hS hd ih => exact ih.andIntro hS hd
  | orWeak _ hS hST hd ih => exact ih.orWeak hS hST hd

/-- Substituting depth-`0` formulas maps any depth-`d` proof from `Γ` to a depth-`d` proof from
`Γ.map (subst f)`. -/
theorem IsProof.subst {W : Type*} {Γ L : List (DepthFormula V)} {d : ℕ}
    (h : IsProof Γ d L) {f : V → DepthFormula W} (hf : ∀ v, (f v).depth = 0) :
    IsProof (Γ.map (DepthFormula.subst f)) d (L.map (DepthFormula.subst f)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hmem hd ih =>
    exact ih.hyp (List.mem_map.2 ⟨_, hmem, rfl⟩) ((DepthFormula.depth_subst_le hf _).trans hd)
  | ax _ hax hd ih =>
    exact ih.ax (hax.subst f) ((DepthFormula.depth_subst_le hf _).trans hd)
  | mp _ h1 h2 hd ih =>
    exact ih.mp (List.mem_map.2 ⟨_, h1, rfl⟩)
      (List.mem_map.2 ⟨_, h2, DepthFormula.subst_imp f _ _⟩)
      ((DepthFormula.depth_subst_le hf _).trans hd)
  | @andIntro L S _ hS hd ih =>
    rw [List.map_cons, DepthFormula.subst_and]
    refine ih.andIntro (fun ψ hψ => ?_) ?_
    · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
      exact List.mem_map.2 ⟨χ, hS χ hχ, rfl⟩
    · rw [← DepthFormula.subst_and]
      exact (DepthFormula.depth_subst_le hf _).trans hd
  | @orWeak L S T _ hS hST hd ih =>
    rw [List.map_cons, DepthFormula.subst_or]
    refine ih.orWeak (List.mem_map.2 ⟨_, hS, DepthFormula.subst_or f S⟩) (fun ψ hψ => ?_) ?_
    · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
      exact List.mem_map.2 ⟨χ, hST χ hχ, rfl⟩
    · rw [← DepthFormula.subst_or]
      exact (DepthFormula.depth_subst_le hf _).trans hd

end AC0Frege

/-- A CNF formula `φ` has a depth-`d` `AC⁰`-Frege refutation of total formula size at most `s`. -/
@[expose] def AC0FregeRefutableInDepthSize {V : Type*} (φ : CNF V) (d s : ℕ) : Prop :=
  ∃ L : List (DepthFormula V),
    AC0Frege.IsProof (φ.map DepthFormula.ofClause) d L ∧
      DepthFormula.bot ∈ L ∧ AC0Frege.proofSize L ≤ s

/-- Soundness of bounded-depth Frege refutations of CNF formulas. -/
theorem not_satisfiable_of_ac0Frege_refutation {V : Type*} {φ : CNF V} {d s : ℕ}
    (h : AC0FregeRefutableInDepthSize φ d s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨L, hL, hbot, _⟩ := h
  have hΓ : ∀ γ ∈ φ.map DepthFormula.ofClause, γ.eval σ = true := by
    intro γ hγ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hγ
    rw [DepthFormula.eval_ofClause]
    exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc
  have hfalse := hL.eval hΓ DepthFormula.bot hbot
  simp [DepthFormula.eval] at hfalse

/-- Base case (`n = 1`): `count2CNF 1` has a depth-`2`, size-`12` `AC⁰`-Frege refutation. -/
theorem count2CNF_one_ac0Frege_refutable : AC0FregeRefutableInDepthSize (count2CNF 1) 2 12 := by
  have hempty : ([] : Clause (Edge 1)) ∈ count2CNF 1 := by
    have h := count2CoverClause_mem (n := 1) (0 : Fin 1)
    have hnil : incidentEdges (n := 1) (0 : Fin 1) = [] := by
      cases hlist : incidentEdges (n := 1) (0 : Fin 1) with
      | nil => rfl
      | cons e _ => exfalso; exact absurd e.lt (by omega)
    simpa [count2CoverClause, hnil] using h
  have hmem : DepthFormula.or ([] : List (DepthFormula (Edge 1))) ∈
      (count2CNF 1).map DepthFormula.ofClause :=
    List.mem_map.2 ⟨[], hempty, rfl⟩
  let orNil : DepthFormula (Edge 1) := .or []
  let impBot : DepthFormula (Edge 1) := DepthFormula.imp orNil .bot
  refine ⟨[.bot, impBot, orNil], ?_, List.mem_cons_self, ?_⟩
  · have h1 : AC0Frege.IsProof ((count2CNF 1).map DepthFormula.ofClause) 2 [orNil] :=
      AC0Frege.IsProof.nil.hyp hmem (by simp [orNil])
    have h2 : AC0Frege.IsProof ((count2CNF 1).map DepthFormula.ofClause) 2 [impBot, orNil] :=
      h1.orWeak List.mem_cons_self (fun _ h => by cases h) (by simp [orNil])
    exact h2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (by simp)
  · simp [impBot, orNil]

end PaperLib.ProofComplexity
