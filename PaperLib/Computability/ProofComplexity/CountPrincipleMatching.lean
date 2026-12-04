module

public import PaperLib.Computability.ProofComplexity.CountPrinciple
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Matchings and Matching Decision Trees

This module defines partial matchings `PM n` on `Fin n`, extension families `PMExt ρ₀ ℓ` with exact
double-counting bounds, and matching decision trees `MDT n` with partial evaluation and delta-branch
decomposition.

All definitions and theorems are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProofComplexity.PM`: partial matchings on `Fin n`.
* `PaperLib.ProofComplexity.PMExt`: partial matchings extending `ρ₀` with exactly `ℓ` unmatched
  vertices.
* `PaperLib.ProofComplexity.MDT`: matching decision trees over `Fin n`.
* `PaperLib.ProofComplexity.MDT.evalPartial`, `PaperLib.ProofComplexity.MDT.branchesDelta`:
  partial evaluation and delta-branch enumeration of a matching decision tree.
* `PaperLib.ProofComplexity.cdtAux`: bounded-budget canonical matching decision tree for a list of
  partial matching terms.

## Main results

* `PaperLib.ProofComplexity.card_pmExt_step`: exact one-step double counting between
  `PMExt ρ₀ ℓ` and `PMExt ρ₀ (ℓ - 2)`.
* `PaperLib.ProofComplexity.card_pmExt_mul_pow_le`: multi-step double-counting ratio inequality
  `#(PMExt ρ₀ (ℓ - 2 * b)) * (#(ρ₀.unmatched) - ℓ) ^ b ≤ #(PMExt ρ₀ ℓ) * (ℓ ^ 2) ^ b`.
* `PaperLib.ProofComplexity.MDT.exists_extend_evalPartial`: every partial matching with at least
  `2 * T.height` unmatched vertices extends by at most `T.height` edges to decide `T`.
* `PaperLib.ProofComplexity.MDT.branchesDelta_spec` and
  `PaperLib.ProofComplexity.MDT.branchesDelta_complete`: soundness and completeness of
  delta-branches.
* `PaperLib.ProofComplexity.cdtAux_height_le`, `PaperLib.ProofComplexity.cdtAux_evalPartial_true`,
  and `PaperLib.ProofComplexity.cdtAux_evalPartial_false`: height and soundness of `cdtAux`.

## References

* P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák, *Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs*, FOCS 1994, pp. 794–806, doi:10.1109/SFCS.1994.365714.
* J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge
  University Press, 1995, Chapter 12, ISBN 978-0-521-45205-2.
-/

public section

namespace PaperLib.ProofComplexity

open Finset

/-! ### Partial matchings on `Fin n` -/

/-- A partial matching on `Fin n`: a set of pairwise vertex-disjoint edges. -/
@[ext]
structure PM (n : ℕ) where
  /-- The edges selected by the partial matching. -/
  edges : Finset (Edge n)
  /-- Distinct edges share no common endpoint. -/
  disj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ →
    ∀ v : Fin n, ¬ (e₁.incident v = true ∧ e₂.incident v = true)

namespace PM

instance instDecidableEq (n : ℕ) : DecidableEq (PM n) :=
  fun a b => decidable_of_iff (a.edges = b.edges) PM.ext_iff.symm

instance instFintype (n : ℕ) : Fintype (PM n) :=
  Fintype.ofEquiv
    { s : Finset (Edge n) //
        ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ →
          ∀ v : Fin n, ¬ (e₁.incident v = true ∧ e₂.incident v = true) }
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun ρ => ⟨ρ.edges, ρ.disj⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- The empty partial matching on `Fin n`. -/
def empty (n : ℕ) : PM n := ⟨∅, by simp⟩

@[simp] theorem edges_empty (n : ℕ) : (empty n).edges = ∅ := by rfl

/-- The set of vertices matched by `ρ`. -/
def matched {n : ℕ} (ρ : PM n) : Finset (Fin n) :=
  ρ.edges.biUnion fun e => {e.fst, e.snd}

/-- Membership in `ρ.matched`. -/
theorem mem_matched_iff {n : ℕ} {ρ : PM n} {v : Fin n} :
    v ∈ ρ.matched ↔ ∃ e ∈ ρ.edges, e.incident v = true := by
  simp only [matched, mem_biUnion, mem_insert, mem_singleton, Edge.incident_eq_true_iff]
  exact ⟨fun ⟨e, he, hv⟩ => ⟨e, he, hv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩,
    fun ⟨e, he, hv⟩ => ⟨e, he, hv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩

/-- The set of vertices left unmatched by `ρ`. -/
def unmatched {n : ℕ} (ρ : PM n) : Finset (Fin n) :=
  Finset.univ \ ρ.matched

/-- Membership in `ρ.unmatched`. -/
theorem mem_unmatched_iff {n : ℕ} {ρ : PM n} {v : Fin n} :
    v ∈ ρ.unmatched ↔ v ∉ ρ.matched := by
  simp [unmatched]

/-- Characterization of unmatched vertices via edge incidence. -/
theorem mem_unmatched_iff_forall {n : ℕ} {ρ : PM n} {v : Fin n} :
    v ∈ ρ.unmatched ↔ ∀ e ∈ ρ.edges, e.incident v = false := by
  rw [mem_unmatched_iff, mem_matched_iff]
  constructor
  · intro h e he
    cases hi : e.incident v with
    | false => rfl
    | true => exact absurd ⟨e, he, hi⟩ h
  · rintro h ⟨e, he, hi⟩
    rw [h e he] at hi
    cases hi

@[simp] theorem matched_empty (n : ℕ) : (empty n).matched = ∅ := by
  simp [matched, empty]

@[simp] theorem unmatched_empty (n : ℕ) : (empty n).unmatched = Finset.univ := by
  simp [unmatched]

/-- Every matched vertex set has cardinality twice the number of edges. -/
theorem card_matched {n : ℕ} (ρ : PM n) : #(ρ.matched) = 2 * #(ρ.edges) := by
  rw [matched, card_biUnion]
  · calc
      ∑ e ∈ ρ.edges, #({e.fst, e.snd} : Finset (Fin n))
        = ∑ e ∈ ρ.edges, 2 := by
          refine sum_congr rfl fun e _ => card_pair (ne_of_lt e.lt)
      _ = #(ρ.edges) * 2 := by simp
      _ = 2 * #(ρ.edges) := Nat.mul_comm _ _
  · intro e₁ h₁ e₂ h₂ hne
    change Disjoint ({e₁.fst, e₁.snd} : Finset (Fin n)) {e₂.fst, e₂.snd}
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hi₁ : e₁.incident v = true := by
      simp only [mem_insert, mem_singleton] at hv₁
      rw [Edge.incident_eq_true_iff]
      exact hv₁.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    have hi₂ : e₂.incident v = true := by
      simp only [mem_insert, mem_singleton] at hv₂
      rw [Edge.incident_eq_true_iff]
      exact hv₂.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    exact ρ.disj e₁ h₁ e₂ h₂ hne v ⟨hi₁, hi₂⟩

/-- Unmatched vertices plus twice the matched edges equals `n`. -/
theorem card_unmatched_add {n : ℕ} (ρ : PM n) : #(ρ.unmatched) + 2 * #(ρ.edges) = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ρ.matched)
  rw [Finset.card_univ, Fintype.card_fin, card_matched] at h
  exact h

/-- Monotonicity of `matched` with respect to edge inclusion. -/
theorem matched_mono {n : ℕ} {ρ τ : PM n} (h : ρ.edges ⊆ τ.edges) : ρ.matched ⊆ τ.matched := by
  intro v hv
  obtain ⟨e, he, hi⟩ := mem_matched_iff.1 hv
  exact mem_matched_iff.2 ⟨e, h he, hi⟩

/-- Antitonicity of `unmatched` with respect to edge inclusion. -/
theorem unmatched_anti {n : ℕ} {ρ τ : PM n} (h : ρ.edges ⊆ τ.edges) : τ.unmatched ⊆ ρ.unmatched :=
  Finset.sdiff_subset_sdiff Subset.rfl (matched_mono h)

/-- Look up the partner of vertex `v` in `ρ`, if `v` is matched. -/
def partner? {n : ℕ} (ρ : PM n) (v : Fin n) : Option (Fin n) :=
  ((Edge.allList n).find? fun e => decide (e ∈ ρ.edges) && e.incident v).map fun e => e.other v

/-- Characterization of `partner? v = some u`. -/
theorem partner?_eq_some_iff {n : ℕ} {ρ : PM n} {v u : Fin n} :
    ρ.partner? v = some u ↔ ∃ e ∈ ρ.edges, e.incident v = true ∧ e.other v = u := by
  unfold partner?
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨e, hfind, rfl⟩
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    exact ⟨e, hpred.1, hpred.2, rfl⟩
  · rintro ⟨e, he, hi, rfl⟩
    cases hfind : (Edge.allList n).find? fun e' => decide (e' ∈ ρ.edges) && e'.incident v with
    | none =>
      have hnone := List.find?_eq_none.1 hfind e (Edge.mem_allList e)
      simp [he, hi] at hnone
    | some e' =>
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      have heq : e' = e := by
        by_contra hne
        exact ρ.disj e' hpred.1 e he hne v ⟨hpred.2, hi⟩
      exact ⟨e', rfl, by rw [heq]⟩

/-- Characterization of `partner? v = none`. -/
theorem partner?_eq_none_iff {n : ℕ} {ρ : PM n} {v : Fin n} :
    ρ.partner? v = none ↔ v ∈ ρ.unmatched := by
  rw [mem_unmatched_iff, mem_matched_iff]
  cases h : ρ.partner? v with
  | none =>
    simp only [true_iff]
    rintro ⟨e, he, hi⟩
    have hs : ρ.partner? v = some (e.other v) := partner?_eq_some_iff.2 ⟨e, he, hi, rfl⟩
    rw [h] at hs
    cases hs
  | some u =>
    simp only [reduceCtorEq, false_iff, not_not]
    obtain ⟨e, he, hi, _⟩ := partner?_eq_some_iff.1 h
    exact ⟨e, he, hi⟩

/-- Monotonicity of `partner?` under edge inclusion. -/
theorem partner?_mono {n : ℕ} {ρ τ : PM n} (h : ρ.edges ⊆ τ.edges) {v u : Fin n}
    (hp : ρ.partner? v = some u) : τ.partner? v = some u := by
  obtain ⟨e, he, hi, ho⟩ := partner?_eq_some_iff.1 hp
  exact partner?_eq_some_iff.2 ⟨e, h he, hi, ho⟩

/-- Compatibility of two partial matchings: their edge union is again a valid partial matching. -/
@[expose] def Compat {n : ℕ} (ρ τ : PM n) : Prop :=
  ∀ e₁ ∈ ρ.edges, ∀ e₂ ∈ τ.edges, e₁ ≠ e₂ →
    ∀ v : Fin n, ¬ (e₁.incident v = true ∧ e₂.incident v = true)

instance instDecidableCompat {n : ℕ} (ρ τ : PM n) : Decidable (Compat ρ τ) :=
  inferInstanceAs (Decidable (∀ e₁ ∈ ρ.edges, ∀ e₂ ∈ τ.edges, e₁ ≠ e₂ →
    ∀ v : Fin n, ¬ (e₁.incident v = true ∧ e₂.incident v = true)))

theorem compat_refl {n : ℕ} (ρ : PM n) : Compat ρ ρ := ρ.disj

theorem compat_symm {n : ℕ} {ρ τ : PM n} (h : Compat ρ τ) : Compat τ ρ :=
  fun e₁ h₁ e₂ h₂ hne v ⟨hi₁, hi₂⟩ => h e₂ h₂ e₁ h₁ hne.symm v ⟨hi₂, hi₁⟩

theorem compat_empty_left {n : ℕ} (ρ : PM n) : Compat (empty n) ρ := by
  intro e₁ h₁; simp [empty] at h₁

theorem compat_empty_right {n : ℕ} (ρ : PM n) : Compat ρ (empty n) :=
  compat_symm (compat_empty_left ρ)

theorem compat_of_subset {n : ℕ} {ρ₁ ρ₂ τ₁ τ₂ : PM n} (h₁ : ρ₁.edges ⊆ ρ₂.edges)
    (h₂ : τ₁.edges ⊆ τ₂.edges) (hc : Compat ρ₂ τ₂) : Compat ρ₁ τ₁ :=
  fun e₁ he₁ e₂ he₂ hne v hv => hc e₁ (h₁ he₁) e₂ (h₂ he₂) hne v hv

theorem compat_of_subset_common {n : ℕ} {ρ τ σ : PM n} (hρ : ρ.edges ⊆ σ.edges)
    (hτ : τ.edges ⊆ σ.edges) : Compat ρ τ :=
  compat_of_subset hρ hτ (compat_refl σ)

theorem compat_of_disjoint_matched {n : ℕ} {ρ τ : PM n} (h : Disjoint ρ.matched τ.matched) :
    Compat ρ τ := by
  intro e₁ h₁ e₂ h₂ _ v ⟨hi₁, hi₂⟩
  exact Finset.disjoint_left.1 h (mem_matched_iff.2 ⟨e₁, h₁, hi₁⟩)
    (mem_matched_iff.2 ⟨e₂, h₂, hi₂⟩)

/-- Union of two compatible partial matchings. -/
def union {n : ℕ} (ρ τ : PM n) (h : Compat ρ τ) : PM n where
  edges := ρ.edges ∪ τ.edges
  disj := fun e₁ h₁ e₂ h₂ hne v hv => by
    rcases mem_union.1 h₁ with h₁ | h₁ <;> rcases mem_union.1 h₂ with h₂ | h₂
    · exact ρ.disj e₁ h₁ e₂ h₂ hne v hv
    · exact h e₁ h₁ e₂ h₂ hne v hv
    · exact h e₂ h₂ e₁ h₁ hne.symm v ⟨hv.2, hv.1⟩
    · exact τ.disj e₁ h₁ e₂ h₂ hne v hv

@[simp] theorem edges_union {n : ℕ} (ρ τ : PM n) (h : Compat ρ τ) :
    (ρ.union τ h).edges = ρ.edges ∪ τ.edges := by rfl

theorem matched_union {n : ℕ} (ρ τ : PM n) (h : Compat ρ τ) :
    (ρ.union τ h).matched = ρ.matched ∪ τ.matched := by
  ext v
  simp only [mem_matched_iff, edges_union, mem_union]
  constructor
  · rintro ⟨e, he | he, hi⟩
    · exact Or.inl ⟨e, he, hi⟩
    · exact Or.inr ⟨e, he, hi⟩
  · rintro (⟨e, he, hi⟩ | ⟨e, he, hi⟩)
    · exact ⟨e, Or.inl he, hi⟩
    · exact ⟨e, Or.inr he, hi⟩

/-- Insert an edge whose endpoints are both unmatched in `ρ`. -/
def insertEdge {n : ℕ} (ρ : PM n) (e : Edge n)
    (h₁ : e.fst ∈ ρ.unmatched) (h₂ : e.snd ∈ ρ.unmatched) : PM n where
  edges := insert e ρ.edges
  disj := fun e₁ he₁ e₂ he₂ hne v ⟨hi₁, hi₂⟩ => by
    rcases mem_insert.1 he₁ with rfl | he₁'
    · rcases mem_insert.1 he₂ with rfl | he₂'
      · exact hne rfl
      · rcases (Edge.incident_eq_true_iff e₁ v).1 hi₁ with rfl | rfl
        · exact (mem_unmatched_iff.1 h₁) (mem_matched_iff.2 ⟨e₂, he₂', hi₂⟩)
        · exact (mem_unmatched_iff.1 h₂) (mem_matched_iff.2 ⟨e₂, he₂', hi₂⟩)
    · rcases mem_insert.1 he₂ with rfl | he₂'
      · rcases (Edge.incident_eq_true_iff e₂ v).1 hi₂ with rfl | rfl
        · exact (mem_unmatched_iff.1 h₁) (mem_matched_iff.2 ⟨e₁, he₁', hi₁⟩)
        · exact (mem_unmatched_iff.1 h₂) (mem_matched_iff.2 ⟨e₁, he₁', hi₁⟩)
      · exact ρ.disj e₁ he₁' e₂ he₂' hne v ⟨hi₁, hi₂⟩

@[simp] theorem edges_insertEdge {n : ℕ} (ρ : PM n) (e : Edge n)
    (h₁ : e.fst ∈ ρ.unmatched) (h₂ : e.snd ∈ ρ.unmatched) :
    (ρ.insertEdge e h₁ h₂).edges = insert e ρ.edges := by rfl

theorem not_mem_edges_of_unmatched {n : ℕ} {ρ : PM n} {e : Edge n}
    (h₁ : e.fst ∈ ρ.unmatched) : e ∉ ρ.edges := by
  intro he
  exact (mem_unmatched_iff.1 h₁) (mem_matched_iff.2 ⟨e, he, by simp [Edge.incident_eq_true_iff]⟩)

theorem card_edges_insertEdge {n : ℕ} (ρ : PM n) (e : Edge n)
    (h₁ : e.fst ∈ ρ.unmatched) (h₂ : e.snd ∈ ρ.unmatched) :
    #((ρ.insertEdge e h₁ h₂).edges) = #(ρ.edges) + 1 := by
  rw [edges_insertEdge, card_insert_of_notMem (not_mem_edges_of_unmatched h₁)]

theorem card_unmatched_insertEdge {n : ℕ} (ρ : PM n) (e : Edge n)
    (h₁ : e.fst ∈ ρ.unmatched) (h₂ : e.snd ∈ ρ.unmatched) :
    #((ρ.insertEdge e h₁ h₂).unmatched) + 2 = #(ρ.unmatched) := by
  have hρ := card_unmatched_add ρ
  have hρ' := card_unmatched_add (ρ.insertEdge e h₁ h₂)
  rw [card_edges_insertEdge] at hρ'
  omega

/-- Remove a set of edges from a partial matching. -/
def sdiff {n : ℕ} (ρ : PM n) (S : Finset (Edge n)) : PM n where
  edges := ρ.edges \ S
  disj := fun e₁ h₁ e₂ h₂ hne v hv =>
    ρ.disj e₁ (mem_sdiff.1 h₁).1 e₂ (mem_sdiff.1 h₂).1 hne v hv

@[simp] theorem edges_sdiff {n : ℕ} (ρ : PM n) (S : Finset (Edge n)) :
    (ρ.sdiff S).edges = ρ.edges \ S := by rfl

/-- Restrict a partial matching to a subset of its edges. -/
def sub {n : ℕ} (ρ : PM n) (S : Finset (Edge n)) (h : S ⊆ ρ.edges) : PM n where
  edges := S
  disj := fun e₁ h₁ e₂ h₂ hne v hv => ρ.disj e₁ (h h₁) e₂ (h h₂) hne v hv

@[simp] theorem edges_sub {n : ℕ} (ρ : PM n) (S : Finset (Edge n)) (h : S ⊆ ρ.edges) :
    (ρ.sub S h).edges = S := by rfl

private theorem mkPair_eq_edge {n : ℕ} (e : Edge n) (h : e.fst ≠ e.snd) : Edge.mkPair h = e := by
  have h1 := Edge.incident_mkPair_left h
  have h2 := Edge.incident_mkPair_right h
  rw [Edge.incident_eq_true_iff] at h1 h2
  have hlt := (Edge.mkPair h).lt
  have helt := e.lt
  ext
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

theorem mkPair_fst_unmatched {n : ℕ} {ρ : PM n} {v u : Fin n} (hv : v ∈ ρ.unmatched)
    (hu : u ∈ ρ.unmatched) (hne : v ≠ u) : (Edge.mkPair hne).fst ∈ ρ.unmatched := by
  have hi : (Edge.mkPair hne).incident (Edge.mkPair hne).fst = true := by
    simp [Edge.incident_eq_true_iff]
  rcases Edge.eq_or_eq_of_incident_mkPair hne hi with h | h <;> rw [h]
  · exact hv
  · exact hu

theorem mkPair_snd_unmatched {n : ℕ} {ρ : PM n} {v u : Fin n} (hv : v ∈ ρ.unmatched)
    (hu : u ∈ ρ.unmatched) (hne : v ≠ u) : (Edge.mkPair hne).snd ∈ ρ.unmatched := by
  have hi : (Edge.mkPair hne).incident (Edge.mkPair hne).snd = true := by
    simp [Edge.incident_eq_true_iff]
  rcases Edge.eq_or_eq_of_incident_mkPair hne hi with h | h <;> rw [h]
  · exact hv
  · exact hu

end PM

/-! ### Extension families `PMExt` and exact double counting -/

/-- All partial matchings extending `ρ₀` that leave exactly `ℓ` vertices unmatched. -/
def PMExt {n : ℕ} (ρ₀ : PM n) (ℓ : ℕ) : Finset (PM n) :=
  Finset.univ.filter fun ρ => ρ₀.edges ⊆ ρ.edges ∧ #(ρ.unmatched) = ℓ

theorem mem_pmExt_iff {n : ℕ} {ρ₀ ρ : PM n} {ℓ : ℕ} :
    ρ ∈ PMExt ρ₀ ℓ ↔ ρ₀.edges ⊆ ρ.edges ∧ #(ρ.unmatched) = ℓ := by
  simp [PMExt]

/-- Existence of a partial matching extending `ρ₀` with `ℓ` unmatched vertices whenever
`#(ρ₀.unmatched) - ℓ` is nonnegative and even. -/
theorem card_pmExt_pos {n : ℕ} (ρ₀ : PM n) {ℓ : ℕ} (hℓ : ℓ ≤ #(ρ₀.unmatched))
    (heven : Even (#(ρ₀.unmatched) - ℓ)) : 0 < #(PMExt ρ₀ ℓ) := by
  obtain ⟨k, hk⟩ := heven
  have hdiff : #(ρ₀.unmatched) = ℓ + 2 * k := by omega
  suffices h : ∀ (m : ℕ) (ρ : PM n), #(ρ.unmatched) = ℓ + 2 * m →
      ∃ τ : PM n, ρ.edges ⊆ τ.edges ∧ #(τ.unmatched) = ℓ by
    obtain ⟨τ, hsub, hcard⟩ := h k ρ₀ hdiff
    exact Finset.card_pos.2 ⟨τ, mem_pmExt_iff.2 ⟨hsub, hcard⟩⟩
  intro m
  induction m with
  | zero =>
    intro ρ hρ
    exact ⟨ρ, Subset.rfl, by omega⟩
  | succ m ih =>
    intro ρ hρ
    have hge2 : 1 < #(ρ.unmatched) := by omega
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.1 hge2
    let e := Edge.mkPair hne
    let ρ' := ρ.insertEdge e (PM.mkPair_fst_unmatched hu hv hne)
      (PM.mkPair_snd_unmatched hu hv hne)
    have hcard' : #(ρ'.unmatched) = ℓ + 2 * m := by
      have := PM.card_unmatched_insertEdge ρ e (PM.mkPair_fst_unmatched hu hv hne)
        (PM.mkPair_snd_unmatched hu hv hne)
      dsimp only [ρ']
      omega
    obtain ⟨τ, hsub, hτ⟩ := ih ρ' hcard'
    exact ⟨τ, (Finset.subset_insert e ρ.edges).trans hsub, hτ⟩

/-- Exact one-step double counting between `PMExt ρ₀ ℓ` and `PMExt ρ₀ (ℓ - 2)`. -/
theorem card_pmExt_step {n : ℕ} (ρ₀ : PM n) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ #(ρ₀.unmatched)) :
    #(PMExt ρ₀ (ℓ - 2)) * (#(ρ₀.unmatched) - ℓ + 2) = #(PMExt ρ₀ ℓ) * (ℓ * (ℓ - 1)) := by
  let A := PMExt ρ₀ ℓ
  let B := PMExt ρ₀ (ℓ - 2)
  let pairs := (A ×ˢ B).filter fun p => p.1.edges ⊆ p.2.edges
  have hleft : 2 * #pairs = #A * (ℓ * (ℓ - 1)) := by
    have hsplit : #pairs = ∑ ρ ∈ A, #(B.filter fun ρ' => ρ.edges ⊆ ρ'.edges) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.card_filter]
    rw [hsplit, Finset.mul_sum]
    have hterm : ∀ ρ ∈ A, 2 * #(B.filter fun ρ' => ρ.edges ⊆ ρ'.edges) = ℓ * (ℓ - 1) := by
      intro ρ hρ
      obtain ⟨hρ₀, hρu⟩ := mem_pmExt_iff.1 hρ
      let S := B.filter fun ρ' => ρ.edges ⊆ ρ'.edges
      let OP := (ρ.unmatched ×ˢ ρ.unmatched).filter fun p => p.1 ≠ p.2
      have hOP_card : #OP = ℓ * (ℓ - 1) := by
        rw [Finset.card_filter, Finset.sum_product]
        calc
          ∑ u ∈ ρ.unmatched, ∑ v ∈ ρ.unmatched, (if u ≠ v then 1 else 0)
            = ∑ u ∈ ρ.unmatched, #(ρ.unmatched.erase u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.card_filter]
              congr 1; ext v; simp [Finset.mem_erase, ne_comm, and_comm]
          _ = ∑ u ∈ ρ.unmatched, (ℓ - 1) := by
              refine Finset.sum_congr rfl fun u hu => by
                rw [Finset.card_erase_of_mem hu, hρu]
          _ = ℓ * (ℓ - 1) := by simp [hρu]
      let f : Fin n × Fin n → PM n := fun p =>
        if h : p.1 ∈ ρ.unmatched ∧ p.2 ∈ ρ.unmatched ∧ p.1 ≠ p.2 then
          ρ.insertEdge (Edge.mkPair h.2.2) (PM.mkPair_fst_unmatched h.1 h.2.1 h.2.2)
            (PM.mkPair_snd_unmatched h.1 h.2.1 h.2.2)
        else ρ
      have hf_maps : ∀ p ∈ OP, f p ∈ S := by
        intro p hp
        simp only [OP, mem_filter, mem_product] at hp
        have hcond : p.1 ∈ ρ.unmatched ∧ p.2 ∈ ρ.unmatched ∧ p.1 ≠ p.2 := ⟨hp.1.1, hp.1.2, hp.2⟩
        simp only [S, mem_filter, B, mem_pmExt_iff]
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hcond), PM.edges_insertEdge]
        have hu' := PM.card_unmatched_insertEdge ρ (Edge.mkPair hcond.2.2)
          (PM.mkPair_fst_unmatched hcond.1 hcond.2.1 hcond.2.2)
          (PM.mkPair_snd_unmatched hcond.1 hcond.2.1 hcond.2.2)
        refine ⟨⟨hρ₀.trans (Finset.subset_insert _ _), by omega⟩, Finset.subset_insert _ _⟩
      have hfib : ∀ ρ' ∈ S, #(OP.filter fun p => f p = ρ') = 2 := by
        intro ρ' hρ'
        simp only [S, mem_filter, B, mem_pmExt_iff] at hρ'
        have hdiff_card : #(ρ'.edges \ ρ.edges) = 1 := by
          have h1 := PM.card_unmatched_add ρ
          have h2' := PM.card_unmatched_add ρ'
          have h3 := Finset.card_sdiff_add_card_eq_card hρ'.2
          omega
        obtain ⟨e, he_eq⟩ := Finset.card_eq_one.1 hdiff_card
        have he_in : e ∈ ρ'.edges := (mem_sdiff.1 (he_eq ▸ mem_singleton_self e)).1
        have he_not : e ∉ ρ.edges := (mem_sdiff.1 (he_eq ▸ mem_singleton_self e)).2
        have hρ'_eq : ρ'.edges = insert e ρ.edges := by
          ext x
          by_cases hx : x ∈ ρ.edges
          · simp [hx, hρ'.2 hx]
          · simp only [hx, mem_insert, or_false]
            have : x ∈ ρ'.edges ↔ x ∈ ρ'.edges \ ρ.edges := by simp [hx]
            rw [this, he_eq, mem_singleton]
        have hf_unm : e.fst ∈ ρ.unmatched := by
          rw [PM.mem_unmatched_iff, PM.mem_matched_iff]
          rintro ⟨e', he', hi'⟩
          have hne' : e ≠ e' := fun h => he_not (h ▸ he')
          exact ρ'.disj e he_in e' (hρ'.2 he') hne' e.fst
            ⟨by simp [Edge.incident_eq_true_iff], hi'⟩
        have hs_unm : e.snd ∈ ρ.unmatched := by
          rw [PM.mem_unmatched_iff, PM.mem_matched_iff]
          rintro ⟨e', he', hi'⟩
          have hne' : e ≠ e' := fun h => he_not (h ▸ he')
          exact ρ'.disj e he_in e' (hρ'.2 he') hne' e.snd
            ⟨by simp [Edge.incident_eq_true_iff], hi'⟩
        have hset : OP.filter (fun p => f p = ρ') = {(e.fst, e.snd), (e.snd, e.fst)} := by
          ext ⟨u, v⟩
          simp only [mem_filter, OP, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨hu, hv⟩, hne⟩, hfeq⟩
            have hcond : u ∈ ρ.unmatched ∧ v ∈ ρ.unmatched ∧ u ≠ v := ⟨hu, hv, hne⟩
            dsimp only [f] at hfeq
            rw [dite_eq_left_of_eq_true (eq_true hcond)] at hfeq
            have hedge : Edge.mkPair hne = e := by
              have hmem : Edge.mkPair hne ∈ ρ'.edges := by
                rw [← hfeq, PM.edges_insertEdge]; exact mem_insert_self _ _
              rw [hρ'_eq, mem_insert] at hmem
              rcases hmem with h | h
              · exact h
              · exfalso
                exact PM.not_mem_edges_of_unmatched (PM.mkPair_fst_unmatched hu hv hne) h
            have h1 := Edge.incident_mkPair_left hne
            have h2'' := Edge.incident_mkPair_right hne
            rw [hedge, Edge.incident_eq_true_iff] at h1 h2''
            rcases h1 with h1 | h1 <;> rcases h2'' with h2'' | h2''
            · exact absurd (h1.symm.trans h2'') hne
            · exact Or.inl ⟨h1.symm, h2''.symm⟩
            · exact Or.inr ⟨h1.symm, h2''.symm⟩
            · exact absurd (h1.symm.trans h2'') hne
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · have hne : e.fst ≠ e.snd := ne_of_lt e.lt
              refine ⟨⟨⟨hf_unm, hs_unm⟩, hne⟩, ?_⟩
              have hcond : e.fst ∈ ρ.unmatched ∧ e.snd ∈ ρ.unmatched ∧ e.fst ≠ e.snd :=
                ⟨hf_unm, hs_unm, hne⟩
              dsimp only [f]
              rw [dite_eq_left_of_eq_true (eq_true hcond)]
              apply PM.ext
              rw [PM.edges_insertEdge, hρ'_eq, PM.mkPair_eq_edge e hne]
            · have hne : e.snd ≠ e.fst := ne_of_gt e.lt
              refine ⟨⟨⟨hs_unm, hf_unm⟩, hne⟩, ?_⟩
              have hcond : e.snd ∈ ρ.unmatched ∧ e.fst ∈ ρ.unmatched ∧ e.snd ≠ e.fst :=
                ⟨hs_unm, hf_unm, hne⟩
              dsimp only [f]
              rw [dite_eq_left_of_eq_true (eq_true hcond)]
              apply PM.ext
              rw [PM.edges_insertEdge, hρ'_eq, Edge.mkPair_symm, PM.mkPair_eq_edge e hne.symm]
        rw [hset, Finset.card_pair]
        intro heq_pair
        have := congrArg Prod.fst heq_pair
        exact ne_of_lt e.lt this
      have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := OP) (t := S) hf_maps
      rw [hOP_card] at hsum
      calc
        2 * #S = ∑ _ρ' ∈ S, 2 := by simp [Nat.mul_comm]
        _ = ∑ ρ' ∈ S, #(OP.filter fun p => f p = ρ') :=
          Finset.sum_congr rfl fun ρ' hρ' => (hfib ρ' hρ').symm
        _ = ℓ * (ℓ - 1) := hsum.symm
    calc
      ∑ ρ ∈ A, 2 * #(B.filter fun ρ' => ρ.edges ⊆ ρ'.edges)
        = ∑ _ρ ∈ A, (ℓ * (ℓ - 1)) := Finset.sum_congr rfl hterm
      _ = #A * (ℓ * (ℓ - 1)) := by simp
  have hright : 2 * #pairs = #B * (#(ρ₀.unmatched) - ℓ + 2) := by
    have hsplit : #pairs = ∑ ρ' ∈ B, #(A.filter fun ρ => ρ.edges ⊆ ρ'.edges) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun ρ' _ => ?_
      rw [Finset.card_filter]
    rw [hsplit, Finset.mul_sum]
    have hterm : ∀ ρ' ∈ B,
        2 * #(A.filter fun ρ => ρ.edges ⊆ ρ'.edges) = #(ρ₀.unmatched) - ℓ + 2 := by
      intro ρ' hρ'
      obtain ⟨hρ₀, hρ'u⟩ := mem_pmExt_iff.1 hρ'
      let T := A.filter fun ρ => ρ.edges ⊆ ρ'.edges
      have hcard_T : #(ρ'.edges \ ρ₀.edges) = #T := by
        refine Finset.card_bij (fun e _ => ρ'.sdiff {e}) ?_ ?_ ?_
        · intro e he
          obtain ⟨he_in, he_not⟩ := mem_sdiff.1 he
          simp only [T, mem_filter, A, mem_pmExt_iff, PM.edges_sdiff]
          have hsub0 : ρ₀.edges ⊆ ρ'.edges \ {e} := fun x hx =>
            mem_sdiff.2 ⟨hρ₀ hx, by simp [show x ≠ e from fun h => he_not (h ▸ hx)]⟩
          have hcard_e : #((ρ'.sdiff {e}).edges) + 1 = #(ρ'.edges) := by
            rw [PM.edges_sdiff, Finset.sdiff_singleton_eq_erase]
            exact Finset.card_erase_add_one he_in
          have h1 := PM.card_unmatched_add ρ'
          have h2' := PM.card_unmatched_add (ρ'.sdiff {e})
          refine ⟨⟨hsub0, by omega⟩, Finset.sdiff_subset⟩
        · intro e₁ he₁ e₂ he₂ heq
          have heq' := congrArg PM.edges heq
          simp only [PM.edges_sdiff] at heq'
          by_contra hne
          have hmem : e₁ ∈ ρ'.edges \ {e₂} :=
            mem_sdiff.2 ⟨(mem_sdiff.1 he₁).1, by simp [hne]⟩
          rw [← heq'] at hmem
          exact (mem_sdiff.1 hmem).2 (mem_singleton_self e₁)
        · intro ρ hρ
          simp only [T, mem_filter, A, mem_pmExt_iff] at hρ
          have hdiff : #(ρ'.edges \ ρ.edges) = 1 := by
            have h1 := PM.card_unmatched_add ρ
            have h2' := PM.card_unmatched_add ρ'
            have h3 := Finset.card_sdiff_add_card_eq_card hρ.2
            omega
          obtain ⟨e, he_eq⟩ := Finset.card_eq_one.1 hdiff
          have he_in : e ∈ ρ'.edges := (mem_sdiff.1 (he_eq ▸ mem_singleton_self e)).1
          have he_not : e ∉ ρ.edges := (mem_sdiff.1 (he_eq ▸ mem_singleton_self e)).2
          refine ⟨e, mem_sdiff.2 ⟨he_in, fun h => he_not (hρ.1.1 h)⟩, ?_⟩
          apply PM.ext
          ext x
          simp only [PM.edges_sdiff, mem_sdiff, mem_singleton]
          by_cases hx : x ∈ ρ.edges
          · simp [hx, hρ.2 hx, show x ≠ e from fun h => he_not (h ▸ hx)]
          · simp only [hx, iff_false, not_and, not_not]
            intro hx'
            have : x ∈ ρ'.edges \ ρ.edges := mem_sdiff.2 ⟨hx', hx⟩
            rw [he_eq, mem_singleton] at this
            exact this
      rw [← hcard_T]
      have h1 := PM.card_unmatched_add ρ₀
      have h2' := PM.card_unmatched_add ρ'
      have h3 := Finset.card_sdiff_add_card_eq_card hρ₀
      omega
    calc
      ∑ ρ' ∈ B, 2 * #(A.filter fun ρ => ρ.edges ⊆ ρ'.edges)
        = ∑ _ρ' ∈ B, (#(ρ₀.unmatched) - ℓ + 2) := Finset.sum_congr rfl hterm
      _ = #B * (#(ρ₀.unmatched) - ℓ + 2) := by simp
  exact hright.symm.trans hleft

/-- Multi-step double-counting inequality on `PMExt ρ₀`. -/
theorem card_pmExt_mul_pow_le {n : ℕ} (ρ₀ : PM n) {ℓ b : ℕ} (h2b : 2 * b ≤ ℓ)
    (hℓ : ℓ ≤ #(ρ₀.unmatched)) :
    #(PMExt ρ₀ (ℓ - 2 * b)) * (#(ρ₀.unmatched) - ℓ) ^ b ≤ #(PMExt ρ₀ ℓ) * (ℓ ^ 2) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have ih' := ih (by omega)
    let ℓ' := ℓ - 2 * b
    have h2 : 2 ≤ ℓ' := by omega
    have hℓ' : ℓ' ≤ #(ρ₀.unmatched) := by omega
    have hstep := card_pmExt_step ρ₀ h2 hℓ'
    have hsub_eq : ℓ - 2 * (b + 1) = ℓ' - 2 := by omega
    have hle1 : #(PMExt ρ₀ (ℓ' - 2)) * (#(ρ₀.unmatched) - ℓ) ≤ #(PMExt ρ₀ ℓ') * ℓ ^ 2 := by
      have hA : #(ρ₀.unmatched) - ℓ ≤ #(ρ₀.unmatched) - ℓ' + 2 := by omega
      have hB : ℓ' * (ℓ' - 1) ≤ ℓ ^ 2 := by
        calc
          ℓ' * (ℓ' - 1) ≤ ℓ' * ℓ' := Nat.mul_le_mul_left ℓ' (Nat.sub_le ℓ' 1)
          _ ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
          _ = ℓ ^ 2 := (sq ℓ).symm
      calc
        #(PMExt ρ₀ (ℓ' - 2)) * (#(ρ₀.unmatched) - ℓ)
          ≤ #(PMExt ρ₀ (ℓ' - 2)) * (#(ρ₀.unmatched) - ℓ' + 2) := Nat.mul_le_mul_left _ hA
        _ = #(PMExt ρ₀ ℓ') * (ℓ' * (ℓ' - 1)) := hstep
        _ ≤ #(PMExt ρ₀ ℓ') * ℓ ^ 2 := Nat.mul_le_mul_left _ hB
    rw [hsub_eq, pow_succ, pow_succ]
    calc
      #(PMExt ρ₀ (ℓ' - 2)) * ((#(ρ₀.unmatched) - ℓ) ^ b * (#(ρ₀.unmatched) - ℓ))
        = (#(PMExt ρ₀ (ℓ' - 2)) * (#(ρ₀.unmatched) - ℓ)) * (#(ρ₀.unmatched) - ℓ) ^ b := by ring
      _ ≤ (#(PMExt ρ₀ ℓ') * ℓ ^ 2) * (#(ρ₀.unmatched) - ℓ) ^ b := Nat.mul_le_mul_right _ hle1
      _ = (#(PMExt ρ₀ ℓ') * (#(ρ₀.unmatched) - ℓ) ^ b) * ℓ ^ 2 := by ring
      _ ≤ (#(PMExt ρ₀ ℓ) * (ℓ ^ 2) ^ b) * ℓ ^ 2 := Nat.mul_le_mul_right _ ih'
      _ = #(PMExt ρ₀ ℓ) * ((ℓ ^ 2) ^ b * ℓ ^ 2) := by ring

/-! ### Matching decision trees `MDT n` -/

/-- A matching decision tree querying the partner of a vertex `v : Fin n`. -/
inductive MDT (n : ℕ) where
  /-- Leaf outputting a Boolean value. -/
  | leaf (b : Bool) : MDT n
  /-- Internal node querying the matched partner of vertex `v`. -/
  | query (v : Fin n) (branch : Fin n → MDT n) : MDT n

namespace MDT

/-- Height (maximum query depth) of a matching decision tree. -/
def height {n : ℕ} : MDT n → ℕ
  | .leaf _ => 0
  | .query _ br => 1 + Finset.univ.sup fun u => (br u).height

@[simp] theorem height_leaf {n : ℕ} (b : Bool) : (MDT.leaf b : MDT n).height = 0 := by rfl

theorem height_query {n : ℕ} (v : Fin n) (br : Fin n → MDT n) :
    (MDT.query v br).height = 1 + Finset.univ.sup fun u => (br u).height := by rfl

theorem height_branch_le {n : ℕ} (v : Fin n) (br : Fin n → MDT n) (u : Fin n) :
    (br u).height + 1 ≤ (MDT.query v br).height := by
  have h : (br u).height ≤ Finset.univ.sup fun w => (br w).height :=
    Finset.le_sup (f := fun w => (br w).height) (Finset.mem_univ u)
  simp only [height]
  omega

/-- Negate all leaf outputs of a matching decision tree. -/
def neg {n : ℕ} : MDT n → MDT n
  | .leaf b => .leaf (!b)
  | .query v br => .query v fun u => (br u).neg

@[simp] theorem height_neg {n : ℕ} : ∀ T : MDT n, T.neg.height = T.height
  | .leaf _ => rfl
  | .query v br => by
      simp only [neg, height]
      congr 1
      refine Finset.sup_congr rfl fun u _ => height_neg (br u)

@[simp] theorem neg_neg {n : ℕ} : ∀ T : MDT n, T.neg.neg = T
  | .leaf b => by simp [neg]
  | .query v br => by
      simp only [neg]
      congr 1
      funext u
      exact neg_neg (br u)

/-- Atomic matching decision tree testing whether edge `e` is selected. -/
def ofEdge {n : ℕ} (e : Edge n) : MDT n :=
  .query e.fst fun u => if u = e.snd then .leaf true else .leaf false

theorem height_ofEdge {n : ℕ} (e : Edge n) : (ofEdge e).height = 1 := by
  simp only [ofEdge, height]
  have h0 : (Finset.univ.sup fun u : Fin n =>
      (if u = e.snd then (MDT.leaf true : MDT n) else .leaf false).height) = 0 := by
    apply Nat.le_zero.1
    refine Finset.sup_le fun u _ => ?_
    split_ifs <;> simp
  omega

/-- Partial evaluation of a matching decision tree `T` on a partial matching `σ`. -/
def evalPartial {n : ℕ} : MDT n → PM n → Option Bool
  | .leaf b, _ => some b
  | .query v br, σ =>
    match σ.partner? v with
    | some u => (br u).evalPartial σ
    | none => none

@[simp] theorem evalPartial_leaf {n : ℕ} (b : Bool) (σ : PM n) :
    (MDT.leaf b).evalPartial σ = some b := by rfl

theorem evalPartial_query {n : ℕ} (v : Fin n) (br : Fin n → MDT n) (σ : PM n) :
    (MDT.query v br).evalPartial σ =
      match σ.partner? v with
      | some u => (br u).evalPartial σ
      | none => none := by
  cases h : σ.partner? v <;> simp [evalPartial, h]

/-- Partial evaluation is monotone under edge inclusion. -/
theorem evalPartial_mono {n : ℕ} {σ τ : PM n} (h : σ.edges ⊆ τ.edges) :
    ∀ {T : MDT n} {b : Bool}, T.evalPartial σ = some b → T.evalPartial τ = some b
  | .leaf _, _, heq => heq
  | .query v br, _, heq => by
      simp only [evalPartial] at heq ⊢
      cases hp : σ.partner? v with
      | none => rw [hp] at heq; cases heq
      | some u =>
        rw [hp] at heq
        rw [PM.partner?_mono h hp]
        exact evalPartial_mono h heq

/-- Partial evaluation commutes with tree negation. -/
theorem evalPartial_neg {n : ℕ} (σ : PM n) :
    ∀ T : MDT n, T.neg.evalPartial σ = (T.evalPartial σ).map (!·)
  | .leaf _ => rfl
  | .query v br => by
      simp only [neg, evalPartial]
      cases σ.partner? v with
      | none => rfl
      | some u => exact evalPartial_neg σ (br u)

/-- Atomic edge tree evaluation: `ofEdge e` evaluates to `some true` iff `e ∈ σ.edges`. -/
theorem evalPartial_ofEdge_eq_true_iff {n : ℕ} (e : Edge n) (σ : PM n) :
    (ofEdge e).evalPartial σ = some true ↔ e ∈ σ.edges := by
  simp only [ofEdge, evalPartial]
  constructor
  · intro h
    cases hp : σ.partner? e.fst with
    | none => rw [hp] at h; cases h
    | some u =>
      rw [hp] at h
      dsimp only at h
      split_ifs at h with hu
      · subst hu
        obtain ⟨e', he', hi', ho'⟩ := PM.partner?_eq_some_iff.1 hp
        have hmk : Edge.mkPair (Edge.other_ne hi').symm = e' := Edge.mkPair_other hi'
        have hmk2 : Edge.mkPair (Edge.other_ne hi').symm = e := by
          have h1 : Edge.mkPair (Edge.other_ne hi').symm = Edge.mkPair (ne_of_lt e.lt) := by
            congr 1
          rw [h1, PM.mkPair_eq_edge e (ne_of_lt e.lt)]
        rw [← hmk2, hmk]
        exact he'
      · cases h
  · intro he
    have hi : e.incident e.fst = true := by simp [Edge.incident_eq_true_iff]
    have ho : e.other e.fst = e.snd := by
      have hi' := Edge.incident_other hi
      have hne' := Edge.other_ne hi
      rcases (Edge.incident_eq_true_iff e (e.other e.fst)).1 hi' with h | h
      · exact absurd h.symm hne'
      · exact h.symm
    rw [PM.partner?_eq_some_iff.2 ⟨e, he, hi, ho⟩]
    simp

/-- Any partial matching with at least `2 * T.height` unmatched vertices extends by at most
`T.height` edges to a partial matching deciding `T`. -/
theorem exists_extend_evalPartial {n : ℕ} :
    ∀ (T : MDT n) (σ : PM n), 2 * T.height ≤ #(σ.unmatched) →
      ∃ (τ : PM n) (b : Bool), σ.edges ⊆ τ.edges ∧ #(τ.edges \ σ.edges) ≤ T.height ∧
        T.evalPartial τ = some b
  | .leaf b, σ, _ => ⟨σ, b, Subset.rfl, by simp, rfl⟩
  | .query v br, σ, hunm => by
      cases hp : σ.partner? v with
      | some u =>
        have hle := height_branch_le v br u
        obtain ⟨τ, b, hsub, hcard, heval⟩ := exists_extend_evalPartial (br u) σ (by omega)
        refine ⟨τ, b, hsub, by omega, ?_⟩
        simp only [evalPartial, PM.partner?_mono hsub hp]
        exact heval
      | none =>
        have hv : v ∈ σ.unmatched := PM.partner?_eq_none_iff.1 hp
        have hpos : 1 < #(σ.unmatched) := by
          have : 1 ≤ (MDT.query v br).height := by simp [height]
          omega
        have hne_er : (σ.unmatched.erase v).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
          omega
        obtain ⟨u, hu_er⟩ := hne_er
        have hne : u ≠ v := (Finset.mem_erase.1 hu_er).1
        have hu : u ∈ σ.unmatched := (Finset.mem_erase.1 hu_er).2
        let e := Edge.mkPair hne.symm
        let σ' := σ.insertEdge e (PM.mkPair_fst_unmatched hv hu hne.symm)
          (PM.mkPair_snd_unmatched hv hu hne.symm)
        have hu' : #(σ'.unmatched) + 2 = #(σ.unmatched) :=
          PM.card_unmatched_insertEdge σ e (PM.mkPair_fst_unmatched hv hu hne.symm)
            (PM.mkPair_snd_unmatched hv hu hne.symm)
        have hle := height_branch_le v br u
        obtain ⟨τ, b, hsub', hcard', heval'⟩ := exists_extend_evalPartial (br u) σ' (by omega)
        have hsub : σ.edges ⊆ τ.edges := (Finset.subset_insert e σ.edges).trans hsub'
        have hdiff_le : #(τ.edges \ σ.edges) ≤ (MDT.query v br).height := by
          have h1 := Finset.card_sdiff_add_card_eq_card hsub
          have h2 := Finset.card_sdiff_add_card_eq_card hsub'
          have h3 : #(σ'.edges) = #(σ.edges) + 1 :=
            PM.card_edges_insertEdge σ e (PM.mkPair_fst_unmatched hv hu hne.symm)
              (PM.mkPair_snd_unmatched hv hu hne.symm)
          omega
        have hpart : σ'.partner? v = some u := by
          refine PM.partner?_eq_some_iff.2 ⟨e, mem_insert_self _ _,
            Edge.incident_mkPair_left hne.symm, ?_⟩
          have hinc_u := Edge.incident_mkPair_right hne.symm
          rcases Edge.eq_or_eq_of_incident_mkPair hne.symm
            (Edge.incident_other (Edge.incident_mkPair_left hne.symm)) with h | h
          · exact absurd h (Edge.other_ne (Edge.incident_mkPair_left hne.symm))
          · exact h
        refine ⟨τ, b, hsub, hdiff_le, ?_⟩
        simp only [evalPartial, PM.partner?_mono hsub' hpart]
        exact heval'

/-- Enumerate all `(δ, b)` delta-branches of `T` starting from `ρ`, where `δ` records only the
edges newly added beyond `ρ`. -/
def branchesDelta {n : ℕ} : MDT n → PM n → List (PM n × Bool)
  | .leaf b, _ => [(PM.empty n, b)]
  | .query v br, ρ =>
    match ρ.partner? v with
    | some u => (br u).branchesDelta ρ
    | none =>
      let avail := (List.finRange n).filter fun u => decide (u ∈ ρ.unmatched ∧ u ≠ v)
      avail.flatMap fun u =>
        if h : v ∈ ρ.unmatched ∧ u ∈ ρ.unmatched ∧ u ≠ v then
          let e := Edge.mkPair h.2.2.symm
          let ρ' := ρ.insertEdge e (PM.mkPair_fst_unmatched h.1 h.2.1 h.2.2.symm)
            (PM.mkPair_snd_unmatched h.1 h.2.1 h.2.2.symm)
          ((br u).branchesDelta ρ').filterMap fun p =>
            if hd : e.fst ∈ p.1.unmatched ∧ e.snd ∈ p.1.unmatched then
              some (p.1.insertEdge e hd.1 hd.2, p.2)
            else none
        else []

/-- Soundness of `branchesDelta`: every delta-branch is disjoint from `ρ`, has at most `T.height`
edges, and evaluates `T` to its Boolean label. -/
theorem branchesDelta_spec {n : ℕ} :
    ∀ (T : MDT n) (ρ : PM n) {δ : PM n} {b : Bool}, (δ, b) ∈ T.branchesDelta ρ →
      Disjoint ρ.matched δ.matched ∧ #(δ.edges) ≤ T.height ∧
        ∀ (hc : PM.Compat ρ δ), T.evalPartial (ρ.union δ hc) = some b
  | .leaf b₀, ρ, δ, b, hmem => by
      simp only [branchesDelta, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      refine ⟨by simp, by simp, fun _ => rfl⟩
  | .query v br, ρ, δ, b, hmem => by
      simp only [branchesDelta] at hmem
      cases hp : ρ.partner? v with
      | some u =>
        rw [hp] at hmem
        obtain ⟨hdisj, hcard, heval⟩ := branchesDelta_spec (br u) ρ hmem
        have hle := height_branch_le v br u
        refine ⟨hdisj, by omega, fun hc => ?_⟩
        simp only [evalPartial, PM.partner?_mono (τ := ρ.union δ hc) Finset.subset_union_left hp]
        exact heval hc
      | none =>
        rw [hp] at hmem
        simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hmem
        obtain ⟨u, ⟨hu, hne⟩, hsub⟩ := hmem
        have hv : v ∈ ρ.unmatched := PM.partner?_eq_none_iff.1 hp
        have hcond : v ∈ ρ.unmatched ∧ u ∈ ρ.unmatched ∧ u ≠ v := ⟨hv, hu, hne⟩
        rw [dite_eq_left_of_eq_true (eq_true hcond), List.mem_filterMap] at hsub
        obtain ⟨⟨δ', b'⟩, hmem', hopt⟩ := hsub
        let e := Edge.mkPair hne.symm
        let ρ' := ρ.insertEdge e (PM.mkPair_fst_unmatched hv hu hne.symm)
          (PM.mkPair_snd_unmatched hv hu hne.symm)
        by_cases hd : e.fst ∈ δ'.unmatched ∧ e.snd ∈ δ'.unmatched
        · rw [dite_eq_left_of_eq_true (eq_true hd)] at hopt
          simp only [Option.some.injEq, Prod.mk.injEq] at hopt
          obtain ⟨rfl, rfl⟩ := hopt
          obtain ⟨hdisj', hcard', heval'⟩ := branchesDelta_spec (br u) ρ' hmem'
          have hdisj : Disjoint ρ.matched (δ'.insertEdge e hd.1 hd.2).matched := by
            rw [Finset.disjoint_left]
            intro w hwρ hwδ
            obtain ⟨e₁, he₁, hi₁⟩ := PM.mem_matched_iff.1 hwδ
            rw [PM.edges_insertEdge, mem_insert] at he₁
            rcases he₁ with rfl | he₁
            · rcases Edge.eq_or_eq_of_incident_mkPair hne.symm hi₁ with rfl | rfl
              · exact (PM.mem_unmatched_iff.1 hv) hwρ
              · exact (PM.mem_unmatched_iff.1 hu) hwρ
            · exact Finset.disjoint_left.1 hdisj'
                (PM.matched_mono (Finset.subset_insert e ρ.edges) hwρ)
                (PM.mem_matched_iff.2 ⟨e₁, he₁, hi₁⟩)
          have hle := height_branch_le v br u
          have hcard : #((δ'.insertEdge e hd.1 hd.2).edges) ≤ (MDT.query v br).height := by
            rw [PM.card_edges_insertEdge]; omega
          refine ⟨hdisj, hcard, fun hc => ?_⟩
          have hpart : (ρ.union (δ'.insertEdge e hd.1 hd.2) hc).partner? v = some u := by
            refine PM.partner?_eq_some_iff.2 ⟨e, mem_union_right _ (mem_insert_self _ _),
              Edge.incident_mkPair_left hne.symm, ?_⟩
            rcases Edge.eq_or_eq_of_incident_mkPair hne.symm
              (Edge.incident_other (Edge.incident_mkPair_left hne.symm)) with h | h
            · exact absurd h (Edge.other_ne (Edge.incident_mkPair_left hne.symm))
            · exact h
          have hc' : PM.Compat ρ' δ' := PM.compat_of_disjoint_matched hdisj'
          have heq_union : ρ.union (δ'.insertEdge e hd.1 hd.2) hc = ρ'.union δ' hc' := by
            apply PM.ext
            simp only [PM.edges_union, PM.edges_insertEdge, ρ']
            ext x; simp [or_left_comm]
          dsimp only [e] at hpart heq_union
          rw [evalPartial, hpart, heq_union]
          exact heval' hc'
        · rw [dite_eq_right_of_eq_false (eq_false hd)] at hopt
          cases hopt

/-- Completeness of `branchesDelta`: if `σ` extends `ρ` and evaluates `T` to `some b`, then some
delta-branch `(δ, b) ∈ T.branchesDelta ρ` satisfies `δ.edges ⊆ σ.edges`. -/
theorem branchesDelta_complete {n : ℕ} :
    ∀ (T : MDT n) (ρ σ : PM n) {b : Bool}, ρ.edges ⊆ σ.edges → T.evalPartial σ = some b →
      ∃ δ : PM n, (δ, b) ∈ T.branchesDelta ρ ∧ δ.edges ⊆ σ.edges
  | .leaf b₀, ρ, σ, b, _, heval => by
      simp only [evalPartial, Option.some.injEq] at heval
      subst heval
      exact ⟨PM.empty n, by simp [branchesDelta], by simp⟩
  | .query v br, ρ, σ, b, hsub, heval => by
      simp only [branchesDelta]
      cases hp : ρ.partner? v with
      | some u =>
        simp only [evalPartial, PM.partner?_mono hsub hp] at heval
        exact branchesDelta_complete (br u) ρ σ hsub heval
      | none =>
        have hv : v ∈ ρ.unmatched := PM.partner?_eq_none_iff.1 hp
        simp only [evalPartial] at heval
        cases hσ : σ.partner? v with
        | none => rw [hσ] at heval; cases heval
        | some u =>
          rw [hσ] at heval
          obtain ⟨e, he_in, hi_v, ho_v⟩ := PM.partner?_eq_some_iff.1 hσ
          have hne : u ≠ v := by rw [← ho_v]; exact Edge.other_ne hi_v
          have he_eq : Edge.mkPair hne.symm = e := by
            have h1 := Edge.mkPair_other hi_v
            simpa [ho_v] using h1
          have hu : u ∈ ρ.unmatched := by
            rw [PM.mem_unmatched_iff, PM.mem_matched_iff]
            rintro ⟨e', he', hi'⟩
            have hne' : e' ≠ e := by
              intro h; subst h
              exact (PM.mem_unmatched_iff.1 hv) (PM.mem_matched_iff.2 ⟨e', he', hi_v⟩)
            have hi_u : e.incident u = true := by rw [← ho_v]; exact Edge.incident_other hi_v
            exact σ.disj e' (hsub he') e he_in hne' u ⟨hi', hi_u⟩
          let ρ' := ρ.insertEdge (Edge.mkPair hne.symm) (PM.mkPair_fst_unmatched hv hu hne.symm)
            (PM.mkPair_snd_unmatched hv hu hne.symm)
          have hsub' : ρ'.edges ⊆ σ.edges := by
            intro x hx
            rw [PM.edges_insertEdge, mem_insert] at hx
            rcases hx with rfl | hx
            · rw [he_eq]; exact he_in
            · exact hsub hx
          obtain ⟨δ', hmem', hδ'sub⟩ := branchesDelta_complete (br u) ρ' σ hsub' heval
          obtain ⟨hdisj', _, _⟩ := branchesDelta_spec (br u) ρ' hmem'
          have hd1 : (Edge.mkPair hne.symm).fst ∈ δ'.unmatched := by
            rw [PM.mem_unmatched_iff]
            intro hm
            exact Finset.disjoint_left.1 hdisj'
              (PM.mem_matched_iff.2 ⟨Edge.mkPair hne.symm, mem_insert_self _ _,
                by simp [Edge.incident_eq_true_iff]⟩) hm
          have hd2 : (Edge.mkPair hne.symm).snd ∈ δ'.unmatched := by
            rw [PM.mem_unmatched_iff]
            intro hm
            exact Finset.disjoint_left.1 hdisj'
              (PM.mem_matched_iff.2 ⟨Edge.mkPair hne.symm, mem_insert_self _ _,
                by simp [Edge.incident_eq_true_iff]⟩) hm
          refine ⟨δ'.insertEdge (Edge.mkPair hne.symm) hd1 hd2, ?_, ?_⟩
          · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            refine ⟨u, ⟨hu, hne⟩, ?_⟩
            have hcond : v ∈ ρ.unmatched ∧ u ∈ ρ.unmatched ∧ u ≠ v := ⟨hv, hu, hne⟩
            rw [dite_eq_left_of_eq_true (eq_true hcond), List.mem_filterMap]
            refine ⟨(δ', b), hmem', ?_⟩
            have hdd : (Edge.mkPair hne.symm).fst ∈ δ'.unmatched ∧
                (Edge.mkPair hne.symm).snd ∈ δ'.unmatched := ⟨hd1, hd2⟩
            rw [dite_eq_left_of_eq_true (eq_true hdd)]
          · intro x hx
            rw [PM.edges_insertEdge, mem_insert] at hx
            rcases hx with rfl | hx
            · rw [he_eq]; exact he_in
            · exact hδ'sub hx

end MDT

/-! ### Canonical matching decision tree `cdtAux` -/

/-- Canonical list of edges of `T` not yet present in `π`. -/
def diffEdges {n : ℕ} (T π : PM n) : List (Edge n) :=
  (Edge.allList n).filter fun e => decide (e ∈ T.edges ∧ e ∉ π.edges)

theorem mem_diffEdges_iff {n : ℕ} {T π : PM n} {e : Edge n} :
    e ∈ diffEdges T π ↔ e ∈ T.edges ∧ e ∉ π.edges := by
  simp [diffEdges, Edge.mem_allList]

theorem nodup_diffEdges {n : ℕ} (T π : PM n) : (diffEdges T π).Nodup :=
  (Edge.nodup_allList n).filter _

theorem diffEdges_eq_nil_iff {n : ℕ} {T π : PM n} :
    diffEdges T π = [] ↔ T.edges ⊆ π.edges := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h e he
    by_contra hnot
    exact h e (mem_diffEdges_iff.2 ⟨he, hnot⟩)
  · intro h e he
    obtain ⟨h1, h2⟩ := mem_diffEdges_iff.1 he
    exact h2 (h h1)

theorem length_diffEdges_le {n : ℕ} (T π : PM n) : (diffEdges T π).length ≤ #(T.edges) := by
  have hsub : (diffEdges T π).toFinset ⊆ T.edges := by
    intro e he
    exact (mem_diffEdges_iff.1 (List.mem_toFinset.1 he)).1
  calc
    (diffEdges T π).length = #((diffEdges T π).toFinset) :=
      (List.toFinset_card_of_nodup (nodup_diffEdges T π)).symm
    _ ≤ #(T.edges) := Finset.card_le_card hsub

/-- Canonical list of the `2 * β.length` endpoints of an edge list `β`. -/
def diffVertices {n : ℕ} (β : List (Edge n)) : List (Fin n) :=
  β.flatMap fun e => [e.fst, e.snd]

@[simp] theorem diffVertices_nil {n : ℕ} :
    diffVertices ([] : List (Edge n)) = [] := by rfl

@[simp] theorem diffVertices_cons {n : ℕ} (e : Edge n) (rest : List (Edge n)) :
    diffVertices (e :: rest) = e.fst :: e.snd :: diffVertices rest := by rfl

theorem mem_diffVertices_iff {n : ℕ} {β : List (Edge n)} {v : Fin n} :
    v ∈ diffVertices β ↔ ∃ e ∈ β, e.incident v = true := by
  simp only [diffVertices, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩ <;> exact ⟨e, he, by simp [Edge.incident_eq_true_iff]⟩
  · rintro ⟨e, he, hi⟩
    exact ⟨e, he, ((Edge.incident_eq_true_iff e v).1 hi).elim
      (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

theorem length_diffVertices {n : ℕ} (β : List (Edge n)) :
    (diffVertices β).length = 2 * β.length := by
  induction β with
  | nil => rfl
  | cons e tl ih => simp only [diffVertices, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega

/-- Query a list of vertices `vs` from partial matching `π`, skipping vertices already matched,
then invoke continuation `cont`. -/
def queryVerts {n : ℕ} : List (Fin n) → PM n → (PM n → Option (MDT n)) → Option (MDT n)
  | [], π, cont => cont π
  | v :: rest, π, cont =>
    match hp : π.partner? v with
    | some _ => queryVerts rest π cont
    | none =>
      let avail := (List.finRange n).filter fun u => decide (u ∈ π.unmatched ∧ u ≠ v)
      let childOpt (u : Fin n) : Option (MDT n) :=
        if h : u ∈ π.unmatched ∧ u ≠ v then
          let hv : v ∈ π.unmatched := PM.partner?_eq_none_iff.1 hp
          let e := Edge.mkPair h.2.symm
          queryVerts rest (π.insertEdge e (PM.mkPair_fst_unmatched hv h.1 h.2.symm)
            (PM.mkPair_snd_unmatched hv h.1 h.2.symm)) cont
        else some (.leaf false)
      if avail.all fun u => (childOpt u).isSome then
        some (.query v fun u => (childOpt u).getD (.leaf false))
      else
        none

@[simp] theorem queryVerts_nil {n : ℕ} (π : PM n) (cont : PM n → Option (MDT n)) :
    queryVerts [] π cont = cont π := by rfl

/-- If `queryVerts (v :: rest) π cont = none`, then either `v` is already matched in `π` and
`queryVerts rest π cont = none`, or some unmatched `u ≠ v` leads to `none` after inserting the
edge `{v, u}`. -/
theorem queryVerts_cons_eq_none_cases {n : ℕ} {v : Fin n} {rest : List (Fin n)} {π : PM n}
    {cont : PM n → Option (MDT n)} (hq : queryVerts (v :: rest) π cont = none) :
    (v ∈ π.matched ∧ queryVerts rest π cont = none) ∨
    ∃ (u : Fin n) (hv : v ∈ π.unmatched) (hu : u ∈ π.unmatched) (hne : v ≠ u),
      queryVerts rest (π.insertEdge (Edge.mkPair hne)
        (PM.mkPair_fst_unmatched hv hu hne)
        (PM.mkPair_snd_unmatched hv hu hne)) cont = none := by
  simp only [queryVerts] at hq
  split at hq
  · rename_i u hp
    obtain ⟨e, he, hi, _⟩ := PM.partner?_eq_some_iff.1 hp
    exact Or.inl ⟨PM.mem_matched_iff.2 ⟨e, he, hi⟩, hq⟩
  · rename_i hp
    by_cases hall : ((List.finRange n).filter fun u => decide (u ∈ π.unmatched ∧ u ≠ v)).all
        (fun u => (if h : u ∈ π.unmatched ∧ u ≠ v then
          queryVerts rest
            (π.insertEdge (Edge.mkPair h.2.symm)
              (PM.mkPair_fst_unmatched (PM.partner?_eq_none_iff.1 hp) h.1 h.2.symm)
              (PM.mkPair_snd_unmatched (PM.partner?_eq_none_iff.1 hp) h.1 h.2.symm)) cont
        else some (.leaf false)).isSome) = true
    · simp only [hall, ↓reduceIte] at hq; cases hq
    · have hnot : ∃ u ∈ (List.finRange n).filter (fun w => decide (w ∈ π.unmatched ∧ w ≠ v)),
          ¬ (if h : u ∈ π.unmatched ∧ u ≠ v then
            queryVerts rest
              (π.insertEdge (Edge.mkPair h.2.symm)
                (PM.mkPair_fst_unmatched (PM.partner?_eq_none_iff.1 hp) h.1 h.2.symm)
                (PM.mkPair_snd_unmatched (PM.partner?_eq_none_iff.1 hp) h.1 h.2.symm)) cont
          else some (.leaf false)).isSome = true := by
        by_contra h
        push Not at h
        exact hall (List.all_eq_true.2 h)
      obtain ⟨u, hu_mem, hnot_some⟩ := hnot
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu_mem
      obtain ⟨hu, hne⟩ := hu_mem
      have hv : v ∈ π.unmatched := PM.partner?_eq_none_iff.1 hp
      have hcond : u ∈ π.unmatched ∧ u ≠ v := ⟨hu, hne⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)] at hnot_some
      refine Or.inr ⟨u, hv, hu, hne.symm, ?_⟩
      cases hres : queryVerts rest
          (π.insertEdge (Edge.mkPair hne.symm)
            (PM.mkPair_fst_unmatched hv hu hne.symm)
            (PM.mkPair_snd_unmatched hv hu hne.symm)) cont with
      | none => rfl
      | some _ =>
        exfalso
        have hs : (queryVerts rest
            (π.insertEdge (Edge.mkPair hne.symm)
              (PM.mkPair_fst_unmatched hv hu hne.symm)
              (PM.mkPair_snd_unmatched hv hu hne.symm)) cont).isSome = true := by rw [hres]; rfl
        exact hnot_some hs

private theorem queryVerts_cons_eq_some_cases {n : ℕ} {v : Fin n} {rest : List (Fin n)}
    {π : PM n} {cont : PM n → Option (MDT n)} {T : MDT n}
    (hq : queryVerts (v :: rest) π cont = some T) :
    queryVerts rest π cont = some T ∨
    ∃ (hv : v ∈ π.unmatched) (br : Fin n → MDT n),
      T = .query v br ∧
      (∀ (u : Fin n) (hu : u ∈ π.unmatched) (hne : u ≠ v),
        queryVerts rest (π.insertEdge (Edge.mkPair hne.symm)
          (PM.mkPair_fst_unmatched hv hu hne.symm)
          (PM.mkPair_snd_unmatched hv hu hne.symm)) cont = some (br u)) ∧
      (∀ u : Fin n, ¬ (u ∈ π.unmatched ∧ u ≠ v) → br u = .leaf false) := by
  simp only [queryVerts] at hq
  split at hq
  · exact Or.inl hq
  · rename_i hp
    let hv : v ∈ π.unmatched := PM.partner?_eq_none_iff.1 hp
    let childOpt : Fin n → Option (MDT n) := fun u =>
      if h : u ∈ π.unmatched ∧ u ≠ v then
        queryVerts rest
          (π.insertEdge (Edge.mkPair h.2.symm)
            (PM.mkPair_fst_unmatched hv h.1 h.2.symm)
            (PM.mkPair_snd_unmatched hv h.1 h.2.symm)) cont
      else some (.leaf false)
    change (if ((List.finRange n).filter fun u => decide (u ∈ π.unmatched ∧ u ≠ v)).all
        (fun u => (childOpt u).isSome) then
      some (.query v fun u => (childOpt u).getD (.leaf false))
    else none) = some T at hq
    split at hq
    · rename_i hall
      simp only [Option.some.injEq] at hq
      refine Or.inr ⟨hv, fun u => (childOpt u).getD (.leaf false), hq.symm, ?_, ?_⟩
      · intro u hu hne
        have hcond : u ∈ π.unmatched ∧ u ≠ v := ⟨hu, hne⟩
        have hu_mem : u ∈ (List.finRange n).filter
            (fun w => decide (w ∈ π.unmatched ∧ w ≠ v)) := by
          simp [List.mem_filter, List.mem_finRange, hcond]
        have hsome := List.all_eq_true.1 hall u hu_mem
        dsimp only [childOpt] at hsome ⊢
        rw [dite_eq_left_of_eq_true (eq_true hcond)] at hsome ⊢
        cases hres : queryVerts rest
            (π.insertEdge (Edge.mkPair hne.symm)
              (PM.mkPair_fst_unmatched hv hu hne.symm)
              (PM.mkPair_snd_unmatched hv hu hne.symm)) cont with
        | none => rw [hres] at hsome; simp at hsome
        | some Tu => simp
      · intro u hnot
        dsimp only [childOpt]
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        rfl
    · cases hq

private theorem queryVerts_height_le {n : ℕ} {vs : List (Fin n)} {π : PM n}
    {cont : PM n → Option (MDT n)} {H : ℕ} {T : MDT n}
    (hcont : ∀ π' T', cont π' = some T' → T'.height ≤ H)
    (hq : queryVerts vs π cont = some T) : T.height ≤ vs.length + H := by
  induction vs generalizing π T with
  | nil =>
    simpa [queryVerts] using hcont π T hq
  | cons v rest ih =>
    rcases queryVerts_cons_eq_some_cases hq with hskip | ⟨hv, br, rfl, hbr, hleaf⟩
    · have h1 := ih hskip
      simp only [List.length_cons]
      omega
    · rw [MDT.height_query, List.length_cons]
      have hsup : (Finset.univ.sup fun u : Fin n => (br u).height) ≤ rest.length + H := by
        refine Finset.sup_le fun u _ => ?_
        by_cases hcond : u ∈ π.unmatched ∧ u ≠ v
        · exact ih (hbr u hcond.1 hcond.2)
        · rw [hleaf u hcond]; simp
      omega

private theorem queryVerts_evalPartial {n : ℕ} {vs : List (Fin n)} {π σ : PM n}
    {cont : PM n → Option (MDT n)} {T : MDT n} {b : Bool}
    (hq : queryVerts vs π cont = some T) (hsub : π.edges ⊆ σ.edges)
    (heval : T.evalPartial σ = some b) :
    ∃ (π' : PM n) (T' : MDT n), π.edges ⊆ π'.edges ∧ π'.edges ⊆ σ.edges ∧
      cont π' = some T' ∧ T'.evalPartial σ = some b := by
  induction vs generalizing π T with
  | nil =>
    exact ⟨π, T, Subset.rfl, hsub, hq, heval⟩
  | cons v rest ih =>
    rcases queryVerts_cons_eq_some_cases hq with hskip | ⟨hv, br, rfl, hbr, _⟩
    · exact ih hskip hsub heval
    · rw [MDT.evalPartial_query] at heval
      cases hσ : σ.partner? v with
      | none => rw [hσ] at heval; cases heval
      | some u =>
        rw [hσ] at heval
        dsimp only at heval
        obtain ⟨e, he_in, hi_v, ho_v⟩ := PM.partner?_eq_some_iff.1 hσ
        have hne : u ≠ v := by rw [← ho_v]; exact Edge.other_ne hi_v
        have he_eq : Edge.mkPair hne.symm = e := by
          have h1 := Edge.mkPair_other hi_v
          simpa [ho_v] using h1
        have hu : u ∈ π.unmatched := by
          rw [PM.mem_unmatched_iff, PM.mem_matched_iff]
          rintro ⟨e', he', hi'⟩
          have hne' : e' ≠ e := by
            intro h; subst h
            exact (PM.mem_unmatched_iff.1 hv) (PM.mem_matched_iff.2 ⟨e', he', hi_v⟩)
          have hi_u : e.incident u = true := by rw [← ho_v]; exact Edge.incident_other hi_v
          exact σ.disj e' (hsub he') e he_in hne' u ⟨hi', hi_u⟩
        let π₁ := π.insertEdge (Edge.mkPair hne.symm)
          (PM.mkPair_fst_unmatched hv hu hne.symm) (PM.mkPair_snd_unmatched hv hu hne.symm)
        have hsub₁ : π₁.edges ⊆ σ.edges := by
          intro x hx
          rw [PM.edges_insertEdge, mem_insert] at hx
          rcases hx with rfl | hx
          · rw [he_eq]; exact he_in
          · exact hsub hx
        obtain ⟨π', T', h1, h2, h3, h4⟩ := ih (hbr u hu hne) hsub₁ heval
        have hπ₁ : π.edges ⊆ π₁.edges := by
          rw [PM.edges_insertEdge]; exact Finset.subset_insert _ _
        exact ⟨π', T', hπ₁.trans h1, h2, h3, h4⟩

/-- Bounded-budget canonical matching decision tree for a list `F` of partial matching terms.
Returns `some T` when every branch requires fewer than `budget` new edges from `F`-terms,
and `none` when some branch accumulates at least `budget` new edges. -/
def cdtAux {n : ℕ} (F : List (PM n)) (budget : ℕ) (π : PM n) : Option (MDT n) :=
  match budget with
  | 0 => none
  | b + 1 =>
    match F.find? fun T => decide (PM.Compat π T) with
    | none => some (.leaf false)
    | some T =>
      let β := diffEdges T π
      if h0 : β = [] then
        some (.leaf true)
      else if hlt : β.length < b + 1 then
        queryVerts (diffVertices β) π fun π' => cdtAux F (b + 1 - β.length) π'
      else
        none
termination_by budget
decreasing_by
  have hpos : 0 < (diffEdges T π).length := List.length_pos_of_ne_nil h0
  omega

/-- Case analysis when `cdtAux F (b + 1) π = none`. -/
theorem cdtAux_succ_eq_none_cases {n : ℕ} {F : List (PM n)} {b : ℕ} {π : PM n}
    (hcdt : cdtAux F (b + 1) π = none) :
    ∃ T : PM n, F.find? (fun X => decide (PM.Compat π X)) = some T ∧
      diffEdges T π ≠ [] ∧
      (b + 1 ≤ (diffEdges T π).length ∨
        ((diffEdges T π).length < b + 1 ∧
          queryVerts (diffVertices (diffEdges T π)) π
            (fun π' => cdtAux F (b + 1 - (diffEdges T π).length) π') = none)) := by
  rw [cdtAux] at hcdt
  cases hfind : F.find? fun T => decide (PM.Compat π T) with
  | none => rw [hfind] at hcdt; cases hcdt
  | some T =>
    rw [hfind] at hcdt
    dsimp only at hcdt
    by_cases h0 : diffEdges T π = []
    · simp only [h0, ↓reduceDIte] at hcdt; cases hcdt
    · by_cases hlt : (diffEdges T π).length < b + 1
      · simp only [h0, hlt, ↓reduceDIte] at hcdt
        exact ⟨T, rfl, h0, Or.inr ⟨hlt, hcdt⟩⟩
      · exact ⟨T, rfl, h0, Or.inl (by omega)⟩

/-- Whenever `cdtAux F budget π = some T`, the resulting tree has height at most
`2 * (budget - 1)`. -/
theorem cdtAux_height_le {n : ℕ} (F : List (PM n)) :
    ∀ (budget : ℕ) (π : PM n) (T : MDT n),
      cdtAux F budget π = some T → T.height ≤ 2 * (budget - 1) := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro π T hcdt
    cases budget with
    | zero => simp [cdtAux] at hcdt
    | succ b =>
      rw [cdtAux] at hcdt
      cases hfind : F.find? fun P => decide (PM.Compat π P) with
      | none =>
        rw [hfind] at hcdt
        simp only [Option.some.injEq] at hcdt
        subst hcdt; simp
      | some P =>
        rw [hfind] at hcdt
        dsimp only at hcdt
        by_cases h0 : diffEdges P π = []
        · simp only [h0, ↓reduceDIte, Option.some.injEq] at hcdt
          subst hcdt; simp
        · by_cases hlt : (diffEdges P π).length < b + 1
          · simp only [h0, hlt, ↓reduceDIte] at hcdt
            have hpos : 0 < (diffEdges P π).length := List.length_pos_of_ne_nil h0
            have hdec : b + 1 - (diffEdges P π).length < b + 1 := by omega
            have hq := queryVerts_height_le
              (fun π' T' h' => ih (b + 1 - (diffEdges P π).length) hdec π' T' h') hcdt
            rw [length_diffVertices] at hq
            omega
          · simp only [h0, hlt, ↓reduceDIte] at hcdt; cases hcdt

/-- Soundness of `true` evaluations of `cdtAux F budget π`: some term `P ∈ F` is contained
in `σ`. -/
theorem cdtAux_evalPartial_true {n : ℕ} (F : List (PM n)) :
    ∀ (budget : ℕ) (π σ : PM n) (T : MDT n),
      cdtAux F budget π = some T → π.edges ⊆ σ.edges → T.evalPartial σ = some true →
        ∃ P ∈ F, P.edges ⊆ σ.edges := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro π σ T hcdt hsub heval
    cases budget with
    | zero => simp [cdtAux] at hcdt
    | succ b =>
      rw [cdtAux] at hcdt
      cases hfind : F.find? fun P => decide (PM.Compat π P) with
      | none =>
        rw [hfind] at hcdt
        simp only [Option.some.injEq] at hcdt
        subst hcdt; simp at heval
      | some P =>
        rw [hfind] at hcdt
        dsimp only at hcdt
        by_cases h0 : diffEdges P π = []
        · exact ⟨P, List.mem_of_find?_eq_some hfind, (diffEdges_eq_nil_iff.1 h0).trans hsub⟩
        · by_cases hlt : (diffEdges P π).length < b + 1
          · simp only [h0, hlt, ↓reduceDIte] at hcdt
            have hpos : 0 < (diffEdges P π).length := List.length_pos_of_ne_nil h0
            have hdec : b + 1 - (diffEdges P π).length < b + 1 := by omega
            obtain ⟨π', T', _, hsub', hcdt', heval'⟩ := queryVerts_evalPartial hcdt hsub heval
            exact ih (b + 1 - (diffEdges P π).length) hdec π' σ T' hcdt' hsub' heval'
          · simp only [h0, hlt, ↓reduceDIte] at hcdt; cases hcdt

/-- Soundness of `false` evaluations of `cdtAux F budget π`: every term `P ∈ F` is incompatible
with `σ`. -/
theorem cdtAux_evalPartial_false {n : ℕ} (F : List (PM n)) :
    ∀ (budget : ℕ) (π σ : PM n) (T : MDT n),
      cdtAux F budget π = some T → π.edges ⊆ σ.edges → T.evalPartial σ = some false →
        ∀ P ∈ F, ¬ PM.Compat σ P := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro π σ T hcdt hsub heval
    cases budget with
    | zero => simp [cdtAux] at hcdt
    | succ b =>
      rw [cdtAux] at hcdt
      cases hfind : F.find? fun P => decide (PM.Compat π P) with
      | none =>
        intro P hP hc
        have hnone := List.find?_eq_none.1 hfind P hP
        have hπc : PM.Compat π P := PM.compat_of_subset hsub Subset.rfl hc
        simp [hπc] at hnone
      | some P =>
        rw [hfind] at hcdt
        dsimp only at hcdt
        by_cases h0 : diffEdges P π = []
        · simp only [h0, ↓reduceDIte, Option.some.injEq] at hcdt
          subst hcdt; simp at heval
        · by_cases hlt : (diffEdges P π).length < b + 1
          · simp only [h0, hlt, ↓reduceDIte] at hcdt
            have hpos : 0 < (diffEdges P π).length := List.length_pos_of_ne_nil h0
            have hdec : b + 1 - (diffEdges P π).length < b + 1 := by omega
            obtain ⟨π', T', _, hsub', hcdt', heval'⟩ := queryVerts_evalPartial hcdt hsub heval
            exact ih (b + 1 - (diffEdges P π).length) hdec π' σ T' hcdt' hsub' heval'
          · simp only [h0, hlt, ↓reduceDIte] at hcdt; cases hcdt

end PaperLib.ProofComplexity
