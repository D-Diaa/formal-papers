module

public import PaperLib.Computability.ProofComplexity.CountPrincipleMatching

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Matching Decision Trees and the Matching Switching Lemma

This module defines bounded-budget canonical matching decision trees `cdtAux` for DNFs of small
partial matchings and proves the Matching Switching Lemma (`matching_switching_lemma`) via a
self-contained Razborov encoding on `PMExt ρ₀ ℓ`.

All definitions and theorems are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProofComplexity.matching_switching_lemma`: Razborov-encoding Matching Switching Lemma
  `#((PMExt ρ₀ ℓ).filter fun ρ => (cdtAux F s ρ).isNone) * 4 ^ s ≤ r * #(PMExt ρ₀ ℓ)` whenever
  `8 * r * ℓ ^ 4 ≤ #(ρ₀.unmatched) - ℓ`.

## References

* P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák, *Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs*, FOCS 1994, pp. 794–806, doi:10.1109/SFCS.1994.365714.
* J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge
  University Press, 1995, Chapter 12, ISBN 978-0-521-45205-2.
* A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*, in *Feasible
  Mathematics II*, Birkhäuser, 1995, pp. 344–386.
-/

public section

namespace PaperLib.ProofComplexity

open Finset

/-! ### Razborov injection for the Matching Switching Lemma -/

private inductive MatchVerts {n : ℕ} : List (Fin n) → PM n → PM n → Type
  | nil {π : PM n} : MatchVerts [] π (PM.empty n)
  | skip {v : Fin n} {vs : List (Fin n)} {π σ : PM n}
      (hm : v ∈ π.matched) (rest : MatchVerts vs π σ) :
      MatchVerts (v :: vs) π σ
  | pair {v u : Fin n} {vs : List (Fin n)} {π σ' : PM n}
      (hv : v ∈ π.unmatched) (hu : u ∈ π.unmatched) (hne : v ≠ u)
      (rest : MatchVerts vs
        (π.insertEdge (Edge.mkPair hne) (PM.mkPair_fst_unmatched hv hu hne)
          (PM.mkPair_snd_unmatched hv hu hne)) σ')
      (hd1 : (Edge.mkPair hne).fst ∈ σ'.unmatched)
      (hd2 : (Edge.mkPair hne).snd ∈ σ'.unmatched) :
      MatchVerts (v :: vs) π (σ'.insertEdge (Edge.mkPair hne) hd1 hd2)

private theorem matchVerts_disjoint_matched {n : ℕ} {vs : List (Fin n)} {π σ : PM n}
    (mv : MatchVerts vs π σ) : Disjoint π.matched σ.matched := by
  induction mv with
  | nil => simp
  | skip _ _ ih => exact ih
  | @pair v u vs π σ' hv hu hne _ hd1 hd2 ih =>
    rw [Finset.disjoint_left]
    intro w hwπ hwσ
    obtain ⟨e, he, hi⟩ := PM.mem_matched_iff.1 hwσ
    rw [PM.edges_insertEdge, mem_insert] at he
    rcases he with rfl | he
    · rcases Edge.eq_or_eq_of_incident_mkPair hne hi with rfl | rfl
      · exact (PM.mem_unmatched_iff.1 hv) hwπ
      · exact (PM.mem_unmatched_iff.1 hu) hwπ
    · exact Finset.disjoint_left.1 ih
        (PM.matched_mono (by rw [PM.edges_insertEdge]; exact Finset.subset_insert _ _) hwπ)
        (PM.mem_matched_iff.2 ⟨e, he, hi⟩)

private theorem matchVerts_covers {n : ℕ} {vs : List (Fin n)} {π σ : PM n}
    (mv : MatchVerts vs π σ) : ∀ v ∈ vs, v ∈ π.matched ∨ v ∈ σ.matched := by
  induction mv with
  | nil => intro v hv; cases hv
  | skip hm _ ih =>
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact Or.inl hm
    · exact ih w hw
  | @pair v u vs π σ' hv hu hne _ hd1 hd2 ih =>
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact Or.inr (PM.mem_matched_iff.2 ⟨Edge.mkPair hne,
        by rw [PM.edges_insertEdge]; exact mem_insert_self _ _,
        Edge.incident_mkPair_left hne⟩)
    · rcases ih w hw with h1 | h2
      · obtain ⟨e, he, hi⟩ := PM.mem_matched_iff.1 h1
        rw [PM.edges_insertEdge, mem_insert] at he
        rcases he with rfl | he
        · exact Or.inr (PM.mem_matched_iff.2 ⟨Edge.mkPair hne,
            by rw [PM.edges_insertEdge]; exact mem_insert_self _ _, hi⟩)
        · exact Or.inl (PM.mem_matched_iff.2 ⟨e, he, hi⟩)
      · exact Or.inr (PM.matched_mono
          (by rw [PM.edges_insertEdge]; exact Finset.subset_insert _ _) h2)

private theorem queryVerts_none_exists_matchVerts {n : ℕ} {vs : List (Fin n)} {π : PM n}
    {cont : PM n → Option (MDT n)} (hq : queryVerts vs π cont = none) :
    ∃ (σ : PM n), Nonempty (MatchVerts vs π σ) ∧
      ∃ (hc : PM.Compat π σ), cont (π.union σ hc) = none := by
  induction vs generalizing π with
  | nil =>
    rw [queryVerts_nil] at hq
    refine ⟨PM.empty n, ⟨MatchVerts.nil⟩, PM.compat_empty_right π, ?_⟩
    have heq : π.union (PM.empty n) (PM.compat_empty_right π) = π := by apply PM.ext; simp
    rw [heq]; exact hq
  | cons v rest ih =>
    rcases queryVerts_cons_eq_none_cases hq with ⟨hm, hq'⟩ | ⟨u, hv, hu, hne, hq'⟩
    · obtain ⟨σ, ⟨mv⟩, hc, hcont⟩ := ih hq'
      exact ⟨σ, ⟨MatchVerts.skip hm mv⟩, hc, hcont⟩
    · let e := Edge.mkPair hne
      let π₁ := π.insertEdge e (PM.mkPair_fst_unmatched hv hu hne)
        (PM.mkPair_snd_unmatched hv hu hne)
      obtain ⟨σ', ⟨mv'⟩, hc', hcont'⟩ := ih hq'
      have hdisj' := matchVerts_disjoint_matched mv'
      have hd1 : e.fst ∈ σ'.unmatched := by
        rw [PM.mem_unmatched_iff]
        intro hm
        exact Finset.disjoint_left.1 hdisj'
          (PM.mem_matched_iff.2 ⟨e, by rw [PM.edges_insertEdge]; exact mem_insert_self _ _,
            by simp [Edge.incident_eq_true_iff]⟩) hm
      have hd2 : e.snd ∈ σ'.unmatched := by
        rw [PM.mem_unmatched_iff]
        intro hm
        exact Finset.disjoint_left.1 hdisj'
          (PM.mem_matched_iff.2 ⟨e, by rw [PM.edges_insertEdge]; exact mem_insert_self _ _,
            by simp [Edge.incident_eq_true_iff]⟩) hm
      let σ := σ'.insertEdge e hd1 hd2
      have mv : MatchVerts (v :: rest) π σ := MatchVerts.pair hv hu hne mv' hd1 hd2
      have hc : PM.Compat π σ := PM.compat_of_disjoint_matched (matchVerts_disjoint_matched mv)
      have heq_u : π.union σ hc = π₁.union σ' hc' := by
        apply PM.ext
        simp only [PM.edges_union, PM.edges_insertEdge, σ, π₁]
        ext x; simp [or_left_comm]
      exact ⟨σ, ⟨mv⟩, hc, by rw [heq_u]; exact hcont'⟩

private inductive BadTrace {n : ℕ} (F : List (PM n)) : ℕ → PM n → Type
  | stop {budget : ℕ} {π T : PM n}
      (hfind : F.find? (fun X => decide (PM.Compat π X)) = some T)
      (hne : diffEdges T π ≠ [])
      (hle : budget ≤ (diffEdges T π).length) :
      BadTrace F budget π
  | step {budget : ℕ} {π T : PM n}
      (hfind : F.find? (fun X => decide (PM.Compat π X)) = some T)
      (hne : diffEdges T π ≠ [])
      (hlt : (diffEdges T π).length < budget)
      (σ : PM n) (mv : MatchVerts (diffVertices (diffEdges T π)) π σ)
      (hc : PM.Compat π σ)
      (rest : BadTrace F (budget - (diffEdges T π).length) (π.union σ hc)) :
      BadTrace F budget π

private theorem cdtAux_none_exists_badTrace {n : ℕ} (F : List (PM n)) :
    ∀ (budget : ℕ) (π : PM n), 1 ≤ budget → cdtAux F budget π = none →
      Nonempty (BadTrace F budget π) := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro π hpos hcdt
    cases budget with
    | zero => omega
    | succ b =>
      obtain ⟨T, hfind, h0, hle | ⟨hlt, hq⟩⟩ := cdtAux_succ_eq_none_cases hcdt
      · exact ⟨BadTrace.stop hfind h0 hle⟩
      · have hne_pos : 0 < (diffEdges T π).length := List.length_pos_of_ne_nil h0
        have hdec : b + 1 - (diffEdges T π).length < b + 1 := by omega
        obtain ⟨σ, ⟨mv⟩, hc, hcont⟩ := queryVerts_none_exists_matchVerts hq
        obtain ⟨rest⟩ := ih (b + 1 - (diffEdges T π).length) hdec (π.union σ hc)
          (by omega) hcont
        exact ⟨BadTrace.step hfind h0 hlt σ mv hc rest⟩

/-- Total number of `β`-edges collected across all stages of a bad trace. -/
private def BadTrace.totalBeta {n : ℕ} {F : List (PM n)} {budget : ℕ} {π : PM n} :
    BadTrace F budget π → ℕ
  | .stop (T := T) (π := π) _ _ _ => (diffEdges T π).length
  | .step (T := T) (π := π) _ _ _ _ _ _ rest => (diffEdges T π).length + rest.totalBeta

private theorem BadTrace.budget_le_totalBeta {n : ℕ} {F : List (PM n)} {budget : ℕ} {π : PM n}
    (tr : BadTrace F budget π) : budget ≤ tr.totalBeta := by
  induction tr with
  | stop _ _ hle => exact hle
  | step _ _ hlt _ _ _ _ ih => simp only [BadTrace.totalBeta]; omega

private theorem matchVerts_edges_hit {n : ℕ} {vs : List (Fin n)} {π σ : PM n}
    (mv : MatchVerts vs π σ) : ∀ e ∈ σ.edges, ∃ v ∈ vs, e.incident v = true := by
  induction mv with
  | nil => intro e he; simp at he
  | skip _ _ ih =>
    intro e he
    obtain ⟨w, hw, hi⟩ := ih e he
    exact ⟨w, List.mem_cons_of_mem _ hw, hi⟩
  | @pair v u vs π σ' _ _ hne _ hd1 hd2 ih =>
    intro e he
    rw [PM.edges_insertEdge, mem_insert] at he
    rcases he with rfl | he
    · exact ⟨v, List.mem_cons_self, Edge.incident_mkPair_left hne⟩
    · obtain ⟨w, hw, hi⟩ := ih e he
      exact ⟨w, List.mem_cons_of_mem _ hw, hi⟩

private theorem BadTrace.totalBeta_lt {n : ℕ} {F : List (PM n)} {r budget : ℕ} {π : PM n}
    (hF : ∀ P ∈ F, #(P.edges) ≤ r) (hb : 1 ≤ budget) (tr : BadTrace F budget π) :
    tr.totalBeta < budget + r := by
  induction tr with
  | @stop budget π T hfind _ _ =>
    simp only [BadTrace.totalBeta]
    have hT := hF T (List.mem_of_find?_eq_some hfind)
    have hlen := length_diffEdges_le T π
    omega
  | @step budget π T _ _ hlt _ _ _ rest ih =>
    simp only [BadTrace.totalBeta]
    have ih' := ih (by omega)
    omega

private theorem diffEdges_disjoint_matched {n : ℕ} {π T : PM n} (hc : PM.Compat π T) :
    ∀ e ∈ diffEdges T π, ∀ v : Fin n, e.incident v = true → v ∈ π.unmatched := by
  intro e he v hi
  obtain ⟨heT, heNot⟩ := mem_diffEdges_iff.1 he
  rw [PM.mem_unmatched_iff, PM.mem_matched_iff]
  rintro ⟨e', he', hi'⟩
  have hne : e' ≠ e := fun h => heNot (h ▸ he')
  exact hc e' he' e heT hne v ⟨hi', hi⟩

/-- The partial matching formed by the edges of `diffEdges T π`. -/
private def diffEdgesPM {n : ℕ} (T π : PM n) : PM n :=
  T.sub (diffEdges T π).toFinset (fun _ he => (mem_diffEdges_iff.1 (List.mem_toFinset.1 he)).1)

private theorem diffEdgesPM_disjoint_matched {n : ℕ} {π T : PM n} (hc : PM.Compat π T) :
    Disjoint π.matched (diffEdgesPM T π).matched := by
  rw [Finset.disjoint_left]
  intro v hvπ hvβ
  obtain ⟨e, he, hi⟩ := PM.mem_matched_iff.1 hvβ
  rw [diffEdgesPM, PM.edges_sub, List.mem_toFinset] at he
  exact (PM.mem_unmatched_iff.1 (diffEdges_disjoint_matched hc e he v hi)) hvπ

private theorem diffEdgesPM_card {n : ℕ} (T π : PM n) :
    #((diffEdgesPM T π).edges) = (diffEdges T π).length := by
  rw [diffEdgesPM, PM.edges_sub, List.toFinset_card_of_nodup (nodup_diffEdges T π)]

/-- The combined partial matching `β₁ ∪ ... ∪ β_k` of all `β`-edges along a bad trace, together
with its disjointness from `π.matched` and edge count `tr.totalBeta`. -/
private def BadTrace.betaPMData {n : ℕ} {F : List (PM n)} {budget : ℕ} {π : PM n} :
    (tr : BadTrace F budget π) →
      { β : PM n // Disjoint π.matched β.matched ∧ #(β.edges) = tr.totalBeta }
  | .stop (T := T) (π := π) hfind _ _ =>
    have hc : PM.Compat π T := of_decide_eq_true (by simpa using List.find?_some hfind)
    ⟨diffEdgesPM T π, diffEdgesPM_disjoint_matched hc, diffEdgesPM_card T π⟩
  | .step (T := T) (π := π) hfind _ _ σ mv hc rest =>
    have hcT : PM.Compat π T := of_decide_eq_true (by simpa using List.find?_some hfind)
    let β₁ := diffEdgesPM T π
    let ih := rest.betaPMData
    let βrest := ih.1
    have hdisj_rest : Disjoint (π.union σ hc).matched βrest.matched := ih.2.1
    have hcard_rest : #(βrest.edges) = rest.totalBeta := ih.2.2
    have hβ₁_sub : β₁.matched ⊆ (π.union σ hc).matched := by
      intro v hv
      obtain ⟨e, he, hi⟩ := PM.mem_matched_iff.1 hv
      dsimp only [β₁] at he
      rw [diffEdgesPM, PM.edges_sub, List.mem_toFinset] at he
      have hv_in : v ∈ diffVertices (diffEdges T π) :=
        mem_diffVertices_iff.2 ⟨e, he, hi⟩
      rw [PM.matched_union, mem_union]
      exact matchVerts_covers mv v hv_in
    have hdisj_β : Disjoint β₁.matched βrest.matched :=
      Finset.disjoint_of_subset_left hβ₁_sub hdisj_rest
    have hdisj_πrest : Disjoint π.matched βrest.matched :=
      Finset.disjoint_of_subset_left
        (PM.matched_mono (by rw [PM.edges_union]; exact Finset.subset_union_left)) hdisj_rest
    have hdisj_πβ₁ : Disjoint π.matched β₁.matched := diffEdgesPM_disjoint_matched hcT
    let β := β₁.union βrest (PM.compat_of_disjoint_matched hdisj_β)
    have hdisj_all : Disjoint π.matched β.matched := by
      rw [PM.matched_union]
      exact Finset.disjoint_union_right.2 ⟨hdisj_πβ₁, hdisj_πrest⟩
    have hdisj_edges : Disjoint β₁.edges βrest.edges := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hm₁ : e.fst ∈ β₁.matched :=
        PM.mem_matched_iff.2 ⟨e, he₁, by simp [Edge.incident_eq_true_iff]⟩
      have hm₂ : e.fst ∈ βrest.matched :=
        PM.mem_matched_iff.2 ⟨e, he₂, by simp [Edge.incident_eq_true_iff]⟩
      exact Finset.disjoint_left.1 hdisj_β hm₁ hm₂
    have hcard : #(β.edges) = (diffEdges T π).length + rest.totalBeta := by
      rw [PM.edges_union, Finset.card_union_of_disjoint hdisj_edges, diffEdgesPM_card, hcard_rest]
    ⟨β, hdisj_all, hcard⟩

/-- Canonical duplicate-free list of edges of a partial matching `T`. -/
private def edgeList {n : ℕ} (T : PM n) : List (Edge n) :=
  (Edge.allList n).filter fun e => decide (e ∈ T.edges)

private theorem mem_edgeList_iff {n : ℕ} {T : PM n} {e : Edge n} :
    e ∈ edgeList T ↔ e ∈ T.edges := by
  simp [edgeList, Edge.mem_allList]

private theorem length_edgeList {n : ℕ} (T : PM n) : (edgeList T).length = #(T.edges) := by
  have hnodup : (edgeList T).Nodup := (Edge.nodup_allList n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext e
  simp [mem_edgeList_iff]

/-- Canonical duplicate-free list of unmatched vertices of a partial matching `τ`. -/
private def unmList {n : ℕ} (τ : PM n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ∈ τ.unmatched)

private theorem mem_unmList_iff {n : ℕ} {τ : PM n} {v : Fin n} :
    v ∈ unmList τ ↔ v ∈ τ.unmatched := by
  simp [unmList, List.mem_finRange]

private theorem length_unmList {n : ℕ} (τ : PM n) : (unmList τ).length = #(τ.unmatched) := by
  have hnodup : (unmList τ).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext v
  simp [mem_unmList_iff]

/-- One symbol of auxiliary encoding per `β`-edge: edge index in `T`, stage-end flag, and two
partner indices in `unmList`. -/
private abbrev SwitchCode (r ℓ : ℕ) := Fin r × Bool × Fin ℓ × Fin ℓ

/-- Encode one vertex query against current partial matching `cur` using target edges `σ`. -/
private def encodeVert {n ℓ : ℕ} (hℓpos : 0 < ℓ) (v : Fin n) (cur σ : PM n) : Fin ℓ × PM n :=
  if hv : v ∈ cur.unmatched then
    match σ.partner? v with
    | some u =>
      if h : u ∈ cur.unmatched ∧ v ≠ u ∧ (unmList cur).idxOf u < ℓ then
        let e := Edge.mkPair h.2.1
        (⟨(unmList cur).idxOf u, h.2.2⟩,
          cur.insertEdge e (PM.mkPair_fst_unmatched hv h.1 h.2.1)
            (PM.mkPair_snd_unmatched hv h.1 h.2.1))
      else (⟨0, hℓpos⟩, cur)
    | none => (⟨0, hℓpos⟩, cur)
  else (⟨0, hℓpos⟩, cur)

/-- Decode one vertex query from `p : Fin ℓ`, updating `cur` and `added`. -/
private def replayVert {n ℓ : ℕ} (v : Fin n) (p : Fin ℓ) (cur : PM n) (added : Finset (Edge n)) :
    PM n × Finset (Edge n) :=
  if hv : v ∈ cur.unmatched then
    match (unmList cur)[p.1]? with
    | some u =>
      if h : u ∈ cur.unmatched ∧ v ≠ u then
        let e := Edge.mkPair h.2
        (cur.insertEdge e (PM.mkPair_fst_unmatched hv h.1 h.2)
          (PM.mkPair_snd_unmatched hv h.1 h.2), insert e added)
      else (cur, added)
    | none => (cur, added)
  else (cur, added)

private theorem replayVert_encodeVert {n ℓ : ℕ} (hℓpos : 0 < ℓ) {π σ Fcur : PM n}
    {S : Finset (Edge n)} {cur : PM n} {added₀ : Finset (Edge n)} {v : Fin n}
    (hS : S ⊆ σ.edges) (hcur : cur.edges = π.edges ∪ S ∪ Fcur.edges)
    (hπσ : Disjoint π.matched σ.matched) (hπF : Disjoint π.matched Fcur.matched)
    (hσF : Disjoint σ.matched Fcur.matched) (hℓ : #(cur.unmatched) ≤ ℓ)
    (hv_cov : v ∈ π.matched ∨ v ∈ σ.matched) :
    let res := encodeVert hℓpos v cur σ
    let dec := replayVert v res.1 cur (added₀ ∪ S)
    ∃ S' : Finset (Edge n), S ⊆ S' ∧ S' ⊆ σ.edges ∧
      res.2 = dec.1 ∧ dec.1.edges = π.edges ∪ S' ∪ Fcur.edges ∧
      dec.2 = added₀ ∪ S' ∧
      (v ∈ π.matched ∨ ∃ e ∈ S', e.incident v = true) := by
  dsimp only
  by_cases hv : v ∈ cur.unmatched
  · have hv_not_π : v ∉ π.matched := by
      intro hm
      have hsub : π.edges ⊆ cur.edges := by rw [hcur]; intro x hx; simp [hx]
      exact (PM.mem_unmatched_iff.1 hv) (PM.matched_mono hsub hm)
    have hv_σ : v ∈ σ.matched := hv_cov.resolve_left hv_not_π
    obtain ⟨e, he_σ, hi_v⟩ := PM.mem_matched_iff.1 hv_σ
    let u := e.other v
    have hpσ : σ.partner? v = some u := PM.partner?_eq_some_iff.2 ⟨e, he_σ, hi_v, rfl⟩
    have hne : v ≠ u := (Edge.other_ne hi_v).symm
    have he_eq : Edge.mkPair hne = e := Edge.mkPair_other hi_v
    have hi_u : e.incident u = true := Edge.incident_other hi_v
    have hu_σ : u ∈ σ.matched := PM.mem_matched_iff.2 ⟨e, he_σ, hi_u⟩
    have hu_unm : u ∈ cur.unmatched := by
      rw [PM.mem_unmatched_iff, PM.mem_matched_iff]
      rintro ⟨e', he', hi'⟩
      rw [hcur, mem_union, mem_union] at he'
      rcases he' with (he' | he') | he'
      · exact Finset.disjoint_left.1 hπσ (PM.mem_matched_iff.2 ⟨e', he', hi'⟩) hu_σ
      · have hne' : e' ≠ e := by
          intro h; subst h
          have he_in_cur : e' ∈ cur.edges := by rw [hcur]; simp [he']
          exact (PM.mem_unmatched_iff.1 hv) (PM.mem_matched_iff.2 ⟨e', he_in_cur, hi_v⟩)
        exact σ.disj e' (hS he') e he_σ hne' u ⟨hi', hi_u⟩
      · exact Finset.disjoint_left.1 hσF hu_σ (PM.mem_matched_iff.2 ⟨e', he', hi'⟩)
    have hidx_lt : (unmList cur).idxOf u < ℓ := by
      have hmem : u ∈ unmList cur := mem_unmList_iff.2 hu_unm
      have h1 : (unmList cur).idxOf u < (unmList cur).length := List.idxOf_lt_length_iff.2 hmem
      rw [length_unmList] at h1
      omega
    have hcond : u ∈ cur.unmatched ∧ v ≠ u ∧ (unmList cur).idxOf u < ℓ := ⟨hu_unm, hne, hidx_lt⟩
    have hcond2 : u ∈ cur.unmatched ∧ v ≠ u := ⟨hu_unm, hne⟩
    have hget : (unmList cur)[(unmList cur).idxOf u]? = some u := by
      have hmem : u ∈ unmList cur := mem_unmList_iff.2 hu_unm
      have hlt : (unmList cur).idxOf u < (unmList cur).length := List.idxOf_lt_length_iff.2 hmem
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    have henc_eq : encodeVert hℓpos v cur σ = (⟨(unmList cur).idxOf u, hidx_lt⟩,
        cur.insertEdge (Edge.mkPair hne) (PM.mkPair_fst_unmatched hv hu_unm hne)
          (PM.mkPair_snd_unmatched hv hu_unm hne)) := by
      unfold encodeVert
      rw [dite_eq_left_of_eq_true (eq_true hv), hpσ]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hrep_eq : replayVert v (encodeVert hℓpos v cur σ).1 cur (added₀ ∪ S) =
        (cur.insertEdge (Edge.mkPair hne) (PM.mkPair_fst_unmatched hv hu_unm hne)
          (PM.mkPair_snd_unmatched hv hu_unm hne), insert (Edge.mkPair hne) (added₀ ∪ S)) := by
      rw [henc_eq]
      unfold replayVert
      rw [dite_eq_left_of_eq_true (eq_true hv)]
      dsimp only
      rw [hget]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond2)]
    rw [hrep_eq, henc_eq]
    dsimp only
    refine ⟨insert e S, Finset.subset_insert e S, Finset.insert_subset he_σ hS, rfl, ?_, ?_,
      Or.inr ⟨e, mem_insert_self _ _, hi_v⟩⟩
    · rw [PM.edges_insertEdge, he_eq, hcur]
      ext x; simp [or_left_comm]
    · rw [he_eq]
      ext x; simp
  · have henc_eq : encodeVert hℓpos v cur σ = (⟨0, hℓpos⟩, cur) := by
      unfold encodeVert; rw [dite_eq_right_of_eq_false (eq_false hv)]
    have hrep_eq : replayVert v (encodeVert hℓpos v cur σ).1 cur (added₀ ∪ S) =
        (cur, added₀ ∪ S) := by
      unfold replayVert; rw [dite_eq_right_of_eq_false (eq_false hv)]
    rw [hrep_eq, henc_eq]
    dsimp only
    refine ⟨S, Subset.rfl, hS, rfl, hcur, rfl, ?_⟩
    have hv_m : v ∈ cur.matched := by
      by_contra hnm; exact hv (PM.mem_unmatched_iff.2 hnm)
    obtain ⟨e, he, hi⟩ := PM.mem_matched_iff.1 hv_m
    rw [hcur, mem_union, mem_union] at he
    rcases he with (he | he) | he
    · exact Or.inl (PM.mem_matched_iff.2 ⟨e, he, hi⟩)
    · exact Or.inr ⟨e, he, hi⟩
    · exfalso
      rcases hv_cov with hπ | hσ
      · exact Finset.disjoint_left.1 hπF hπ (PM.mem_matched_iff.2 ⟨e, he, hi⟩)
      · exact Finset.disjoint_left.1 hσF hσ (PM.mem_matched_iff.2 ⟨e, he, hi⟩)

/-- Encode one stage (`β` non-empty) as a list of `SwitchCode r ℓ` entries, returning the encoded
symbols and the updated partial matching `cur'`. -/
private def encodeStageEdges {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ) (T : PM n)
    (σ : PM n) : List (Edge n) → PM n → List (SwitchCode r ℓ) × PM n
  | [], cur => ([], cur)
  | e :: rest, cur =>
    let idxNat := (edgeList T).idxOf e
    let idx : Fin r := if h : idxNat < r then ⟨idxNat, h⟩ else ⟨0, hrpos⟩
    let isEnd : Bool := rest.isEmpty
    let (p₁, cur₁) := encodeVert hℓpos e.fst cur σ
    let (p₂, cur₂) := encodeVert hℓpos e.snd cur₁ σ
    let (tailCodes, curFinal) := encodeStageEdges hrpos hℓpos T σ rest cur₂
    ((idx, isEnd, p₁, p₂) :: tailCodes, curFinal)

private theorem encodeStageEdges_length {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ) (T σ : PM n) :
    ∀ (β : List (Edge n)) (cur : PM n), (encodeStageEdges hrpos hℓpos T σ β cur).1.length = β.length
  | [], _ => rfl
  | _ :: rest, cur => by
      simp only [encodeStageEdges, List.length_cons]
      exact congrArg (· + 1) (encodeStageEdges_length hrpos hℓpos T σ rest _)

/-- Encode a final (`stop`) stage: partner slots are dummy `0` because `σ_k` is not replayed. -/
private def encodeStopEdges {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ) (T : PM n) :
    List (Edge n) → List (SwitchCode r ℓ)
  | [] => []
  | e :: rest =>
    let idxNat := (edgeList T).idxOf e
    let idx : Fin r := if h : idxNat < r then ⟨idxNat, h⟩ else ⟨0, hrpos⟩
    (idx, rest.isEmpty, ⟨0, hℓpos⟩, ⟨0, hℓpos⟩) :: encodeStopEdges hrpos hℓpos T rest

private theorem encodeStopEdges_length {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ) (T : PM n) :
    ∀ (β : List (Edge n)), (encodeStopEdges hrpos hℓpos T β).length = β.length
  | [] => rfl
  | _ :: rest => by
      simp only [encodeStopEdges, List.length_cons]
      exact congrArg (· + 1) (encodeStopEdges_length hrpos hℓpos T rest)

/-- Encode a full `BadTrace` starting from `cur = π ∪ tr.betaPM`. -/
private def encodeTrace {n r ℓ : ℕ} {F : List (PM n)} {budget : ℕ} {π : PM n}
    (hrpos : 0 < r) (hℓpos : 0 < ℓ) : BadTrace F budget π → PM n → List (SwitchCode r ℓ)
  | .stop (T := T) (π := π) _ _ _, _ =>
    encodeStopEdges hrpos hℓpos T (diffEdges T π)
  | .step (T := T) (π := π) _ _ _ σ _ _ rest, cur =>
    let β := diffEdges T π
    let cur₁ := cur.sdiff β.toFinset
    let (stageCodes, cur₂) := encodeStageEdges hrpos hℓpos T σ β cur₁
    stageCodes ++ encodeTrace hrpos hℓpos rest cur₂

private theorem encodeTrace_length {n r ℓ : ℕ} {F : List (PM n)} {budget : ℕ} {π : PM n}
    (hrpos : 0 < r) (hℓpos : 0 < ℓ) (tr : BadTrace F budget π) (cur : PM n) :
    (encodeTrace hrpos hℓpos tr cur).length = tr.totalBeta := by
  induction tr generalizing cur with
  | @stop budget π T _ _ _ =>
    exact encodeStopEdges_length hrpos hℓpos T (diffEdges T π)
  | @step budget π T _ _ _ σ _ _ rest ih =>
    simp only [encodeTrace, List.length_append, BadTrace.totalBeta]
    rw [encodeStageEdges_length, ih]

/-- Split a code list at the first entry with `isEnd = true` (inclusive). -/
private def splitAtEnd {r ℓ : ℕ} : List (SwitchCode r ℓ) →
    List (SwitchCode r ℓ) × List (SwitchCode r ℓ)
  | [] => ([], [])
  | c :: rest =>
    if c.2.1 then ([c], rest)
    else
      let (hd, tl) := splitAtEnd rest
      (c :: hd, tl)

private theorem splitAtEnd_append {r ℓ : ℕ} :
    ∀ (L₁ L₂ : List (SwitchCode r ℓ)), L₁ ≠ [] →
      (∀ i (hi : i < L₁.length), L₁[i].2.1 = decide (i + 1 = L₁.length)) →
      splitAtEnd (L₁ ++ L₂) = (L₁, L₂)
  | [], _, hne, _ => absurd rfl hne
  | [c], L₂, _, hflag => by
      have hc : c.2.1 = true := by simpa using hflag 0 (by simp)
      simp [splitAtEnd, hc]
  | c₁ :: c₂ :: rest, L₂, _, hflag => by
      have hc₁ : c₁.2.1 = false := by
        have h0 := hflag 0 (by simp)
        simpa [Nat.succ_ne_zero] using h0
      rw [List.cons_append]
      simp only [splitAtEnd, hc₁, Bool.false_eq_true, ↓reduceIte]
      have hflag' : ∀ i (hi : i < (c₂ :: rest).length),
          (c₂ :: rest)[i].2.1 = decide (i + 1 = (c₂ :: rest).length) := by
        intro i hi
        have h := hflag (i + 1) (by simp at hi ⊢; omega)
        simpa using h
      rw [splitAtEnd_append (c₂ :: rest) L₂ (List.cons_ne_nil _ _) hflag']

private theorem encodeStageEdges_flags {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ) (T σ : PM n) :
    ∀ (β : List (Edge n)) (cur : PM n) (i : ℕ)
      (hi : i < (encodeStageEdges hrpos hℓpos T σ β cur).1.length),
      (encodeStageEdges hrpos hℓpos T σ β cur).1[i].2.1 =
        decide (i + 1 = (encodeStageEdges hrpos hℓpos T σ β cur).1.length)
  | [], _, i, hi => by simp [encodeStageEdges] at hi
  | [e], cur, i, hi => by
      simp only [encodeStageEdges, List.isEmpty_nil, List.length_cons, List.length_nil] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0; rfl
  | e₁ :: e₂ :: rest, cur, i, hi => by
      cases i with
      | zero => simp [encodeStageEdges, List.isEmpty_cons]
      | succ j =>
        let p₁ := encodeVert hℓpos e₁.fst cur σ
        let p₂ := encodeVert hℓpos e₁.snd p₁.2 σ
        let idxNat := (edgeList T).idxOf e₁
        let idx : Fin r := if h : idxNat < r then ⟨idxNat, h⟩ else ⟨0, hrpos⟩
        have hstep : (encodeStageEdges hrpos hℓpos T σ (e₁ :: e₂ :: rest) cur).1 =
            (idx, false, p₁.1, p₂.1) :: (encodeStageEdges hrpos hℓpos T σ (e₂ :: rest) p₂.2).1 :=
          rfl
        simp only [hstep, List.length_cons, List.getElem_cons_succ] at hi ⊢
        have ih := encodeStageEdges_flags hrpos hℓpos T σ (e₂ :: rest) p₂.2 j
          (Nat.lt_of_succ_lt_succ hi)
        exact ih.trans (by simp)

private theorem encodeStopEdges_flags {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ) (T : PM n) :
    ∀ (β : List (Edge n)) (i : ℕ) (hi : i < (encodeStopEdges hrpos hℓpos T β).length),
      (encodeStopEdges hrpos hℓpos T β)[i].2.1 =
        decide (i + 1 = (encodeStopEdges hrpos hℓpos T β).length)
  | [], i, hi => by simp [encodeStopEdges] at hi
  | [e], i, hi => by
      simp only [encodeStopEdges, List.isEmpty_nil, List.length_cons, List.length_nil] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0; rfl
  | e₁ :: e₂ :: rest, i, hi => by
      cases i with
      | zero => simp [encodeStopEdges, List.isEmpty_cons]
      | succ j =>
        let idxNat := (edgeList T).idxOf e₁
        let idx : Fin r := if h : idxNat < r then ⟨idxNat, h⟩ else ⟨0, hrpos⟩
        have hstep : encodeStopEdges hrpos hℓpos T (e₁ :: e₂ :: rest) =
            (idx, false, ⟨0, hℓpos⟩, ⟨0, hℓpos⟩) :: encodeStopEdges hrpos hℓpos T (e₂ :: rest) :=
          rfl
        simp only [hstep, List.length_cons, List.getElem_cons_succ] at hi ⊢
        have ih := encodeStopEdges_flags hrpos hℓpos T (e₂ :: rest) j (Nat.lt_of_succ_lt_succ hi)
        exact ih.trans (by simp)

/-- Replay decoded stage edges and partner codes on `(cur, added)`. -/
private def replayStage {n r ℓ : ℕ} :
    List (Edge n × SwitchCode r ℓ) → PM n → Finset (Edge n) → PM n × Finset (Edge n)
  | [], cur, added => (cur, added)
  | (e, (_, _, p₁, p₂)) :: rest, cur, added =>
    let (cur₁, added₁) := replayVert e.fst p₁ cur added
    let (cur₂, added₂) := replayVert e.snd p₂ cur₁ added₁
    replayStage rest cur₂ added₂

/-- Decode a Razborov code list back into the original partial matching `ρ`. -/
private def decodeTrace {n r ℓ : ℕ} (F : List (PM n)) :
    ℕ → PM n → Finset (Edge n) → List (SwitchCode r ℓ) → Option (PM n)
  | 0, _, _, _ => none
  | fuel + 1, cur, added, rem =>
    match F.find? fun T => decide (PM.Compat cur T) with
    | none => none
    | some T =>
      let (stageCodes, restCodes) := splitAtEnd rem
      let β := stageCodes.filterMap fun c => (edgeList T)[c.1.1]?
      let cur₁ := cur.sdiff β.toFinset
      if restCodes.isEmpty then
        some (cur₁.sdiff added)
      else
        let (cur₂, added₂) := replayStage (β.zip stageCodes) cur₁ added
        decodeTrace F fuel cur₂ added₂ restCodes

private theorem filterMap_encodeStopEdges {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ)
    {T : PM n} (hT : #(T.edges) ≤ r) :
    ∀ (β : List (Edge n)), (∀ e ∈ β, e ∈ T.edges) →
      (encodeStopEdges hrpos hℓpos T β).filterMap (fun c => (edgeList T)[c.1.1]?) = β
  | [], _ => rfl
  | e :: rest, hsub => by
      have heT : e ∈ T.edges := hsub e List.mem_cons_self
      have heL : e ∈ edgeList T := mem_edgeList_iff.2 heT
      have hlt : (edgeList T).idxOf e < (edgeList T).length := List.idxOf_lt_length_iff.2 heL
      have hlt_r : (edgeList T).idxOf e < r := by rw [length_edgeList] at hlt; omega
      have hget : (edgeList T)[(edgeList T).idxOf e]? = some e := by
        rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
      simp only [encodeStopEdges, List.filterMap_cons, hlt_r, ↓reduceDIte, hget]
      exact congrArg (e :: ·)
        (filterMap_encodeStopEdges hrpos hℓpos hT rest fun x hx =>
          hsub x (List.mem_cons_of_mem _ hx))

private theorem filterMap_encodeStageEdges {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ)
    {T σ : PM n} (hT : #(T.edges) ≤ r) :
    ∀ (β : List (Edge n)) (cur : PM n), (∀ e ∈ β, e ∈ T.edges) →
      (encodeStageEdges hrpos hℓpos T σ β cur).1.filterMap (fun c => (edgeList T)[c.1.1]?) = β
  | [], _, _ => rfl
  | e :: rest, cur, hsub => by
      have heT : e ∈ T.edges := hsub e List.mem_cons_self
      have heL : e ∈ edgeList T := mem_edgeList_iff.2 heT
      have hlt : (edgeList T).idxOf e < (edgeList T).length := List.idxOf_lt_length_iff.2 heL
      have hlt_r : (edgeList T).idxOf e < r := by rw [length_edgeList] at hlt; omega
      have hget : (edgeList T)[(edgeList T).idxOf e]? = some e := by
        rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
      simp only [encodeStageEdges, List.filterMap_cons, hlt_r, ↓reduceDIte, hget]
      exact congrArg (e :: ·)
        (filterMap_encodeStageEdges hrpos hℓpos hT rest _ fun x hx =>
          hsub x (List.mem_cons_of_mem _ hx))

private theorem replayStage_encodeStageEdges {n r ℓ : ℕ} (hrpos : 0 < r) (hℓpos : 0 < ℓ)
    {T π σ Fcur : PM n} (hπσ : Disjoint π.matched σ.matched)
    (hπF : Disjoint π.matched Fcur.matched) (hσF : Disjoint σ.matched Fcur.matched) :
    ∀ (β : List (Edge n)) (S : Finset (Edge n)) (cur : PM n) (added₀ : Finset (Edge n)),
      S ⊆ σ.edges → cur.edges = π.edges ∪ S ∪ Fcur.edges → #(cur.unmatched) ≤ ℓ →
      (∀ v ∈ diffVertices β, v ∈ π.matched ∨ v ∈ σ.matched) →
      let enc := encodeStageEdges hrpos hℓpos T σ β cur
      let dec := replayStage (β.zip enc.1) cur (added₀ ∪ S)
      ∃ S' : Finset (Edge n), S ⊆ S' ∧ S' ⊆ σ.edges ∧
        enc.2 = dec.1 ∧ dec.1.edges = π.edges ∪ S' ∪ Fcur.edges ∧
        dec.2 = added₀ ∪ S' ∧
        (∀ v ∈ diffVertices β, v ∈ π.matched ∨ ∃ e ∈ S', e.incident v = true)
  | [], S, cur, added₀, hS, hcur, _, _ =>
    ⟨S, Subset.rfl, hS, rfl, hcur, rfl, fun _ hv => by simp at hv⟩
  | e :: rest, S, cur, added₀, hS, hcur, hℓ, hcov => by
    have hcov_fst : e.fst ∈ π.matched ∨ e.fst ∈ σ.matched :=
      hcov e.fst (by simp)
    have hcov_snd : e.snd ∈ π.matched ∨ e.snd ∈ σ.matched :=
      hcov e.snd (by simp)
    have hcov_rest : ∀ v ∈ diffVertices rest, v ∈ π.matched ∨ v ∈ σ.matched := fun v hv =>
      hcov v (by simp [hv])
    obtain ⟨S₁, hSS₁, hS₁σ, hcur₁_eq, hcur₁_ed, hadd₁_eq, hfst_cov⟩ :=
      replayVert_encodeVert hℓpos hS hcur hπσ hπF hσF hℓ hcov_fst
    have hsub₁ : cur.edges ⊆ (encodeVert hℓpos e.fst cur σ).2.edges := by
      rw [hcur₁_eq, hcur₁_ed, hcur]
      intro x hx
      simp only [mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (hSS₁ h))
      · exact Or.inr h
    have hℓ₁ : #((encodeVert hℓpos e.fst cur σ).2.unmatched) ≤ ℓ :=
      (Finset.card_le_card (PM.unmatched_anti hsub₁)).trans hℓ
    have hcur₁_ed' : (encodeVert hℓpos e.fst cur σ).2.edges =
        π.edges ∪ S₁ ∪ Fcur.edges := by rw [hcur₁_eq, hcur₁_ed]
    obtain ⟨S₂, hS₁S₂, hS₂σ, hcur₂_eq, hcur₂_ed, hadd₂_eq, hsnd_cov⟩ :=
      replayVert_encodeVert hℓpos hS₁σ hcur₁_ed' hπσ hπF hσF hℓ₁ hcov_snd
    have hsub₂ : (encodeVert hℓpos e.fst cur σ).2.edges ⊆
        (encodeVert hℓpos e.snd (encodeVert hℓpos e.fst cur σ).2 σ).2.edges := by
      rw [hcur₂_eq, hcur₂_ed, hcur₁_ed']
      intro x hx
      simp only [mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (hS₁S₂ h))
      · exact Or.inr h
    have hℓ₂ : #((encodeVert hℓpos e.snd
        (encodeVert hℓpos e.fst cur σ).2 σ).2.unmatched) ≤ ℓ :=
      (Finset.card_le_card (PM.unmatched_anti hsub₂)).trans hℓ₁
    have hcur₂_ed' : (encodeVert hℓpos e.snd
        (encodeVert hℓpos e.fst cur σ).2 σ).2.edges = π.edges ∪ S₂ ∪ Fcur.edges := by
      rw [hcur₂_eq, hcur₂_ed]
    obtain ⟨S₃, hS₂S₃, hS₃σ, hcur₃_eq, hcur₃_ed, hadd₃_eq, hrest_cov⟩ :=
      replayStage_encodeStageEdges hrpos hℓpos hπσ hπF hσF rest S₂ _ added₀ hS₂σ hcur₂_ed' hℓ₂
        hcov_rest
    refine ⟨S₃, hSS₁.trans (hS₁S₂.trans hS₂S₃), hS₃σ, ?_, ?_, ?_, ?_⟩
    · simp only [encodeStageEdges, List.zip_cons_cons, replayStage]
      rw [← hcur₁_eq, hadd₁_eq, ← hcur₂_eq, hadd₂_eq]
      exact hcur₃_eq
    · simp only [encodeStageEdges, List.zip_cons_cons, replayStage]
      rw [← hcur₁_eq, hadd₁_eq, ← hcur₂_eq, hadd₂_eq]
      exact hcur₃_ed
    · simp only [encodeStageEdges, List.zip_cons_cons, replayStage]
      rw [← hcur₁_eq, hadd₁_eq, ← hcur₂_eq, hadd₂_eq]
      exact hadd₃_eq
    · intro v hv
      simp only [diffVertices_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact hfst_cov.imp id fun ⟨e', he', hi'⟩ => ⟨e', hS₂S₃ (hS₁S₂ he'), hi'⟩
      · exact hsnd_cov.imp id fun ⟨e', he', hi'⟩ => ⟨e', hS₂S₃ he', hi'⟩
      · exact hrest_cov v hv

private theorem find?_compat_of_ext {n : ℕ} {F : List (PM n)} {π cur T : PM n}
    (hfind : F.find? (fun X => decide (PM.Compat π X)) = some T)
    (hπ : π.edges ⊆ cur.edges) (hT : T.edges ⊆ cur.edges) :
    F.find? (fun X => decide (PM.Compat cur X)) = some T := by
  induction F with
  | nil => simp at hfind
  | cons P tl ih =>
    simp only [List.find?_cons] at hfind ⊢
    cases hP : decide (PM.Compat π P) with
    | true =>
      rw [hP] at hfind
      simp only [Option.some.injEq] at hfind
      subst P
      have hcurT : PM.Compat cur T := PM.compat_of_subset_common Subset.rfl hT
      simp [hcurT]
    | false =>
      rw [hP] at hfind
      have hnotπ : ¬ PM.Compat π P := by
        intro hc; rw [decide_eq_true hc] at hP; cases hP
      have hnotcur : ¬ PM.Compat cur P := fun hc => hnotπ (PM.compat_of_subset hπ Subset.rfl hc)
      simp only [decide_eq_false hnotcur]
      exact ih hfind

private theorem decodeTrace_encodeTrace {n r ℓ : ℕ} {F : List (PM n)} {budget : ℕ} {π : PM n}
    (hF : ∀ P ∈ F, #(P.edges) ≤ r) (hrpos : 0 < r) (hℓpos : 0 < ℓ)
    (tr : BadTrace F budget π) :
    ∀ (fuel : ℕ) (added : Finset (Edge n)), tr.totalBeta ≤ fuel →
      #(π.unmatched) ≤ ℓ → Disjoint added (π.edges \ added) →
      let cur := π.union tr.betaPMData.1 (PM.compat_of_disjoint_matched tr.betaPMData.2.1)
      decodeTrace F fuel cur added (encodeTrace hrpos hℓpos tr cur) = some (π.sdiff added) := by
  induction tr with
  | @stop budget π T hfind hne hle =>
    intro fuel added hfuel _ _
    have hpos : 0 < (diffEdges T π).length := List.length_pos_of_ne_nil hne
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := Nat.exists_eq_succ_of_ne_zero (by
      simp only [BadTrace.totalBeta] at hfuel; omega)
    dsimp only
    let β₁ := diffEdgesPM T π
    have hcT : PM.Compat π T := of_decide_eq_true (by simpa using List.find?_some hfind)
    let cur := π.union β₁ (PM.compat_of_disjoint_matched (diffEdgesPM_disjoint_matched hcT))
    have hTsub : T.edges ⊆ cur.edges := by
      intro e he
      rw [PM.edges_union, mem_union]
      by_cases hπ : e ∈ π.edges
      · exact Or.inl hπ
      · refine Or.inr ?_
        dsimp only [β₁]
        rw [diffEdgesPM, PM.edges_sub, List.mem_toFinset]
        exact mem_diffEdges_iff.2 ⟨he, hπ⟩
    have hfind' := find?_compat_of_ext hfind
      (by rw [PM.edges_union]; exact Finset.subset_union_left) hTsub
    have hcode_ne : encodeStopEdges hrpos hℓpos T (diffEdges T π) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [encodeStopEdges_length, List.length_nil] at this
      omega
    have hsplit : splitAtEnd (encodeStopEdges hrpos hℓpos T (diffEdges T π)) =
        (encodeStopEdges hrpos hℓpos T (diffEdges T π), []) := by
      simpa using splitAtEnd_append (encodeStopEdges hrpos hℓpos T (diffEdges T π)) [] hcode_ne
        (encodeStopEdges_flags hrpos hℓpos T (diffEdges T π))
    have hTcard : #(T.edges) ≤ r := hF T (List.mem_of_find?_eq_some hfind)
    have hβrec : (encodeStopEdges hrpos hℓpos T (diffEdges T π)).filterMap
        (fun c => (edgeList T)[c.1.1]?) = diffEdges T π :=
      filterMap_encodeStopEdges hrpos hℓpos hTcard (diffEdges T π)
        fun e he => (mem_diffEdges_iff.1 he).1
    change decodeTrace F (f + 1) cur added (encodeStopEdges hrpos hℓpos T (diffEdges T π)) =
      some (π.sdiff added)
    simp only [decodeTrace, hfind', hsplit, List.isEmpty_nil, ↓reduceIte, hβrec]
    congr 1
    apply PM.ext
    ext e
    simp only [PM.edges_sdiff, cur, PM.edges_union, β₁, diffEdgesPM, PM.edges_sub, mem_sdiff,
      mem_union, List.mem_toFinset, mem_diffEdges_iff]
    by_cases hπ : e ∈ π.edges <;> simp [hπ]
  | @step budget π T hfind hne hlt σ mv hc rest ih =>
    intro fuel added hfuel hℓ hdisj_add
    have hpos : 0 < (diffEdges T π).length := List.length_pos_of_ne_nil hne
    have hrest_pos : 0 < rest.totalBeta := by
      have := rest.budget_le_totalBeta; omega
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := Nat.exists_eq_succ_of_ne_zero (by
      simp only [BadTrace.totalBeta] at hfuel; omega)
    dsimp only
    let cur := π.union (BadTrace.step hfind hne hlt σ mv hc rest).betaPMData.1
      (PM.compat_of_disjoint_matched (BadTrace.step hfind hne hlt σ mv hc rest).betaPMData.2.1)
    let β₁ := diffEdgesPM T π
    let βrest := rest.betaPMData.1
    have hcT : PM.Compat π T := of_decide_eq_true (by simpa using List.find?_some hfind)
    have hcur_edges : cur.edges = π.edges ∪ (diffEdges T π).toFinset ∪ βrest.edges := by
      change (π.union (BadTrace.step hfind hne hlt σ mv hc rest).betaPMData.1 _).edges = _
      rw [PM.edges_union]
      change π.edges ∪ ((diffEdgesPM T π).union βrest _).edges = _
      rw [PM.edges_union, diffEdgesPM, PM.edges_sub, Finset.union_assoc]
    have hTsub : T.edges ⊆ cur.edges := by
      intro e he
      rw [hcur_edges, mem_union, mem_union]
      by_cases hπ : e ∈ π.edges
      · exact Or.inl (Or.inl hπ)
      · exact Or.inl (Or.inr (List.mem_toFinset.2 (mem_diffEdges_iff.2 ⟨he, hπ⟩)))
    have hπsub : π.edges ⊆ cur.edges := by
      rw [hcur_edges]; intro e he; exact mem_union_left _ (mem_union_left _ he)
    have hfind' := find?_compat_of_ext hfind hπsub hTsub
    let cur₁ := cur.sdiff (diffEdges T π).toFinset
    let stageCodes := (encodeStageEdges hrpos hℓpos T σ (diffEdges T π) cur₁).1
    let cur₂ := (encodeStageEdges hrpos hℓpos T σ (diffEdges T π) cur₁).2
    let restCodes := encodeTrace hrpos hℓpos rest cur₂
    have hstage_ne : stageCodes ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [encodeStageEdges_length, List.length_nil] at this
      omega
    have hrest_ne : restCodes ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [encodeTrace_length, List.length_nil] at this
      omega
    have hsplit : splitAtEnd (stageCodes ++ restCodes) = (stageCodes, restCodes) :=
      splitAtEnd_append stageCodes restCodes hstage_ne
        (encodeStageEdges_flags hrpos hℓpos T σ (diffEdges T π) cur₁)
    have hTcard : #(T.edges) ≤ r := hF T (List.mem_of_find?_eq_some hfind)
    have hβrec : stageCodes.filterMap (fun c => (edgeList T)[c.1.1]?) = diffEdges T π :=
      filterMap_encodeStageEdges hrpos hℓpos hTcard (diffEdges T π) cur₁
        fun e he => (mem_diffEdges_iff.1 he).1
    -- Establish `cur₁.edges = π.edges ∪ ∅ ∪ βrest.edges`:
    have hdisj_πσ : Disjoint π.matched σ.matched := matchVerts_disjoint_matched mv
    have hdisj_union_rest : Disjoint (π.union σ hc).matched βrest.matched := rest.betaPMData.2.1
    have hdisj_πrest : Disjoint π.matched βrest.matched :=
      Finset.disjoint_of_subset_left
        (PM.matched_mono (by rw [PM.edges_union]; exact Finset.subset_union_left)) hdisj_union_rest
    have hdisj_σrest : Disjoint σ.matched βrest.matched :=
      Finset.disjoint_of_subset_left
        (PM.matched_mono (by rw [PM.edges_union]; exact Finset.subset_union_right)) hdisj_union_rest
    have hdisj_β₁π : Disjoint (diffEdges T π).toFinset π.edges := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (mem_diffEdges_iff.1 (List.mem_toFinset.1 he1)).2 he2
    have hdisj_β₁rest : Disjoint (diffEdges T π).toFinset βrest.edges := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hinc : e.fst ∈ (π.union σ hc).matched := by
        have hv_in : e.fst ∈ diffVertices (diffEdges T π) :=
          mem_diffVertices_iff.2 ⟨e, List.mem_toFinset.1 he1, by simp [Edge.incident_eq_true_iff]⟩
        rw [PM.matched_union, mem_union]
        exact matchVerts_covers mv e.fst hv_in
      exact Finset.disjoint_left.1 hdisj_union_rest hinc
        (PM.mem_matched_iff.2 ⟨e, he2, by simp [Edge.incident_eq_true_iff]⟩)
    have hcur₁_ed : cur₁.edges = π.edges ∪ ∅ ∪ βrest.edges := by
      ext e
      simp only [cur₁, PM.edges_sdiff, hcur_edges, mem_sdiff, mem_union, Finset.notMem_empty,
        or_false]
      constructor
      · rintro ⟨(hπ | hβ) | hrest, hnotβ⟩
        · exact Or.inl hπ
        · exact absurd hβ hnotβ
        · exact Or.inr hrest
      · rintro (hπ | hrest)
        · exact ⟨Or.inl (Or.inl hπ), Finset.disjoint_right.1 hdisj_β₁π hπ⟩
        · exact ⟨Or.inr hrest, Finset.disjoint_right.1 hdisj_β₁rest hrest⟩
    have hπsub₁ : π.edges ⊆ cur₁.edges := by rw [hcur₁_ed]; intro x hx; simp [hx]
    have hℓ₁ : #(cur₁.unmatched) ≤ ℓ := (Finset.card_le_card (PM.unmatched_anti hπsub₁)).trans hℓ
    obtain ⟨S', _, hS'σ, hcur₂_eq, hcur₂_ed, hadd₂_eq, hcov_S'⟩ :=
      replayStage_encodeStageEdges hrpos hℓpos (T := T) hdisj_πσ hdisj_πrest hdisj_σrest
        (diffEdges T π) ∅ cur₁ added (Finset.empty_subset _) hcur₁_ed hℓ₁
        (matchVerts_covers mv)
    have hS'_eq : S' = σ.edges := by
      refine Finset.Subset.antisymm hS'σ fun e heσ => ?_
      obtain ⟨v, hv, hi⟩ := matchVerts_edges_hit mv e heσ
      rcases hcov_S' v hv with hvπ | ⟨e', he', hi'⟩
      · exact absurd (PM.mem_matched_iff.2 ⟨e, heσ, hi⟩) (Finset.disjoint_left.1 hdisj_πσ hvπ)
      · have heq : e' = e := by
          by_contra hne'
          exact σ.disj e' (hS'σ he') e heσ hne' v ⟨hi', hi⟩
        exact heq ▸ he'
    subst hS'_eq
    let curNext := (π.union σ hc).union βrest (PM.compat_of_disjoint_matched hdisj_union_rest)
    have hcur₂_is_next : cur₂ = curNext := by
      apply PM.ext
      dsimp only [cur₂, curNext]
      rw [hcur₂_eq, hcur₂_ed, PM.edges_union, PM.edges_union]
    have hrest_empty : restCodes.isEmpty = false := List.isEmpty_eq_false_iff.2 hrest_ne
    have hstep_dec : decodeTrace F (f + 1) cur added (stageCodes ++ restCodes) =
        decodeTrace F f curNext (added ∪ σ.edges) (encodeTrace hrpos hℓpos rest curNext) := by
      simp only [decodeTrace, hfind', hsplit, hβrec, hrest_empty, Bool.false_eq_true, ↓reduceIte]
      have hpair : replayStage ((diffEdges T π).zip stageCodes) cur₁ added =
          (curNext, added ∪ σ.edges) := by
        apply Prod.ext
        · dsimp only
          have h1 : (replayStage ((diffEdges T π).zip stageCodes) cur₁ (added ∪ ∅)).1 = cur₂ :=
            hcur₂_eq.symm
          rw [Finset.union_empty] at h1
          rw [h1, hcur₂_is_next]
        · dsimp only
          have h2 : (replayStage ((diffEdges T π).zip stageCodes) cur₁ (added ∪ ∅)).2 =
              added ∪ σ.edges := hadd₂_eq
          rwa [Finset.union_empty] at h2
      rw [hpair, ← hcur₂_is_next]
    change decodeTrace F (f + 1) cur added (stageCodes ++ restCodes) = some (π.sdiff added)
    rw [hstep_dec]
    have hℓ_next : #((π.union σ hc).unmatched) ≤ ℓ :=
      (Finset.card_le_card (PM.unmatched_anti
        (by rw [PM.edges_union]; exact Finset.subset_union_left))).trans hℓ
    have hih := ih f (added ∪ σ.edges) (by simp only [BadTrace.totalBeta] at hfuel; omega) hℓ_next
      Finset.disjoint_sdiff
    rw [hih]
    congr 1
    apply PM.ext
    ext e
    simp only [PM.edges_sdiff, PM.edges_union, mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨hπ | hσ, hnotA, hnotσ⟩
      · exact ⟨hπ, hnotA⟩
      · exact absurd hσ hnotσ
    · rintro ⟨hπ, hnotA⟩
      have hnotσ : e ∉ σ.edges := fun heσ => by
        have hm1 : e.fst ∈ π.matched :=
          PM.mem_matched_iff.2 ⟨e, hπ, by simp [Edge.incident_eq_true_iff]⟩
        have hm2 : e.fst ∈ σ.matched :=
          PM.mem_matched_iff.2 ⟨e, heσ, by simp [Edge.incident_eq_true_iff]⟩
        exact Finset.disjoint_left.1 hdisj_πσ hm1 hm2
      exact ⟨Or.inl hπ, hnotA, hnotσ⟩

/-- **Matching Switching Lemma** (Razborov encoding on partial matching extensions):
for a list `F` of partial matching terms each of size at most `r` (`1 ≤ r`), any base partial
matching `ρ₀`, unmatched target `ℓ` (`ℓ ≤ #(ρ₀.unmatched)`), and budget `s` (`1 ≤ s`), if
`8 * r * ℓ ^ 4 ≤ #(ρ₀.unmatched) - ℓ`, then at most `r / 4 ^ s` fraction of `ρ ∈ PMExt ρ₀ ℓ`
fail `cdtAux F s ρ`. -/
theorem matching_switching_lemma {n : ℕ} (ρ₀ : PM n) (F : List (PM n)) {r ℓ s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hℓ : ℓ ≤ #(ρ₀.unmatched))
    (hF : ∀ P ∈ F, #(P.edges) ≤ r)
    (hgap : 8 * r * ℓ ^ 4 ≤ #(ρ₀.unmatched) - ℓ) :
    #((PMExt ρ₀ ℓ).filter fun ρ => (cdtAux F s ρ).isNone) * 4 ^ s ≤ r * #(PMExt ρ₀ ℓ) := by
  let Bad := (PMExt ρ₀ ℓ).filter fun ρ => (cdtAux F s ρ).isNone
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hBad0 : #Bad = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      simp only [Bad, mem_filter, mem_pmExt_iff, Option.isNone_iff_eq_none] at hρ
      obtain ⟨⟨_, hρu⟩, hnone⟩ := hρ
      obtain ⟨tr⟩ := cdtAux_none_exists_badTrace F s ρ hs hnone
      have h1 := tr.budget_le_totalBeta
      have h2 := tr.betaPMData.2.1
      have h3 := tr.betaPMData.2.2
      have hcard_b : 2 * tr.totalBeta ≤ #(ρ.unmatched) := by
        have hsub : tr.betaPMData.1.matched ⊆ ρ.unmatched := by
          intro v hv
          rw [PM.mem_unmatched_iff]
          exact fun h => Finset.disjoint_left.1 h2 h hv
        have := Finset.card_le_card hsub
        rw [PM.card_matched, h3] at this
        exact this
      omega
    rw [hBad0, zero_mul]
    exact Nat.zero_le _
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  -- Assign each `ρ ∈ Bad` a canonical `BadTrace` (using `Classical.choice`):
  have htrace : ∀ ρ : PM n, ρ ∈ Bad → Nonempty (BadTrace F s ρ) := fun ρ hρ => by
    simp only [Bad, mem_filter, Option.isNone_iff_eq_none] at hρ
    exact cdtAux_none_exists_badTrace F s ρ hs hρ.2
  let getTrace : ∀ ρ : PM n, ρ ∈ Bad → BadTrace F s ρ :=
    fun ρ hρ => Classical.choice (htrace ρ hρ)
  let bucket (b : ℕ) : Finset (PM n) :=
    Bad.filter fun ρ => if h : ρ ∈ Bad then (getTrace ρ h).totalBeta = b else False
  have hBad_sum : #Bad = ∑ b ∈ Finset.Ico s (s + r), #(bucket b) := by
    have hmaps : ∀ ρ ∈ Bad, (if h : ρ ∈ Bad then (getTrace ρ h).totalBeta else s) ∈
        Finset.Ico s (s + r) := by
      intro ρ hρ
      simp only [hρ, ↓reduceDIte, Finset.mem_Ico]
      exact ⟨(getTrace ρ hρ).budget_le_totalBeta, (getTrace ρ hρ).totalBeta_lt hF hs⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ext ρ
    simp only [bucket, mem_filter]
    by_cases hρ : ρ ∈ Bad <;> simp [hρ]
  -- Bound each bucket `b ∈ Ico s (s + r)` by `#(bucket b) * 4 ^ s ≤ #(PMExt ρ₀ ℓ)`:
  have hbucket_bound : ∀ b ∈ Finset.Ico s (s + r), #(bucket b) * 4 ^ s ≤ #(PMExt ρ₀ ℓ) := by
    intro b hb
    rw [Finset.mem_Ico] at hb
    by_cases h2b : 2 * b ≤ ℓ
    · -- Injective map `bucket b → PMExt ρ₀ (ℓ - 2 * b) × (Fin b → SwitchCode r ℓ)`:
      let encMap : PM n → PM n × (Fin b → SwitchCode r ℓ) := fun ρ =>
        if h : ρ ∈ bucket b then
          have hρBad : ρ ∈ Bad := (mem_filter.1 h).1
          let tr := getTrace ρ hρBad
          have htb : tr.totalBeta = b := by
            have hh := (mem_filter.1 h).2
            simp only [hρBad, ↓reduceDIte] at hh
            exact hh
          let cur := ρ.union tr.betaPMData.1 (PM.compat_of_disjoint_matched tr.betaPMData.2.1)
          let codes := encodeTrace hr hℓpos tr cur
          have hlen : codes.length = b := (encodeTrace_length hr hℓpos tr cur).trans htb
          (cur, fun i => codes[i.1]'(by omega))
        else (ρ₀, fun _ => (⟨0, hr⟩, false, ⟨0, hℓpos⟩, ⟨0, hℓpos⟩))
      let Target := PMExt ρ₀ (ℓ - 2 * b) ×ˢ (Finset.univ : Finset (Fin b → SwitchCode r ℓ))
      have hcard_le : #(bucket b) ≤ #Target := by
        refine Finset.card_le_card_of_injOn encMap ?_ ?_
        · intro ρ hρ
          have hρBad : ρ ∈ Bad := (mem_filter.1 hρ).1
          have hρExt : ρ ∈ PMExt ρ₀ ℓ := (mem_filter.1 hρBad).1
          obtain ⟨hρ₀, hρu⟩ := mem_pmExt_iff.1 hρExt
          let tr := getTrace ρ hρBad
          have htb : tr.totalBeta = b := by
            have hh := (mem_filter.1 hρ).2
            simp only [hρBad, ↓reduceDIte] at hh
            exact hh
          let cur := ρ.union tr.betaPMData.1 (PM.compat_of_disjoint_matched tr.betaPMData.2.1)
          have hcur_unm : #(cur.unmatched) = ℓ - 2 * b := by
            have h1 := PM.card_unmatched_add ρ
            have h2 := PM.card_unmatched_add cur
            have hdisj_ed : Disjoint ρ.edges tr.betaPMData.1.edges := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              have hm1 : e.fst ∈ ρ.matched :=
                PM.mem_matched_iff.2 ⟨e, he1, by simp [Edge.incident_eq_true_iff]⟩
              have hm2 : e.fst ∈ tr.betaPMData.1.matched :=
                PM.mem_matched_iff.2 ⟨e, he2, by simp [Edge.incident_eq_true_iff]⟩
              exact Finset.disjoint_left.1 tr.betaPMData.2.1 hm1 hm2
            have h3 : #(cur.edges) = #(ρ.edges) + b := by
              rw [PM.edges_union, Finset.card_union_of_disjoint hdisj_ed, tr.betaPMData.2.2, htb]
            omega
          have hρ' : ρ ∈ bucket b := Finset.mem_coe.1 hρ
          dsimp only [Target, encMap]
          rw [dite_eq_left_of_eq_true (eq_true hρ')]
          simp only [Finset.mem_coe, mem_product, mem_pmExt_iff, mem_univ, and_true]
          exact ⟨hρ₀.trans (by rw [PM.edges_union]; exact Finset.subset_union_left), hcur_unm⟩
        · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
          have hρ₁' : ρ₁ ∈ bucket b := Finset.mem_coe.1 hρ₁
          have hρ₂' : ρ₂ ∈ bucket b := Finset.mem_coe.1 hρ₂
          have hBad₁ : ρ₁ ∈ Bad := (mem_filter.1 hρ₁').1
          have hBad₂ : ρ₂ ∈ Bad := (mem_filter.1 hρ₂').1
          have hℓ₁ : #(ρ₁.unmatched) = ℓ := (mem_pmExt_iff.1 (mem_filter.1 hBad₁).1).2
          have hℓ₂ : #(ρ₂.unmatched) = ℓ := (mem_pmExt_iff.1 (mem_filter.1 hBad₂).1).2
          let tr₁ := getTrace ρ₁ hBad₁
          let tr₂ := getTrace ρ₂ hBad₂
          have htb₁ : tr₁.totalBeta = b := by
            have hh := (mem_filter.1 hρ₁').2; simp only [hBad₁, ↓reduceDIte] at hh; exact hh
          have htb₂ : tr₂.totalBeta = b := by
            have hh := (mem_filter.1 hρ₂').2; simp only [hBad₂, ↓reduceDIte] at hh; exact hh
          let cur₁ := ρ₁.union tr₁.betaPMData.1
            (PM.compat_of_disjoint_matched tr₁.betaPMData.2.1)
          let cur₂ := ρ₂.union tr₂.betaPMData.1
            (PM.compat_of_disjoint_matched tr₂.betaPMData.2.1)
          let codes₁ := encodeTrace hr hℓpos tr₁ cur₁
          let codes₂ := encodeTrace hr hℓpos tr₂ cur₂
          have hlen₁ : codes₁.length = b := (encodeTrace_length hr hℓpos tr₁ cur₁).trans htb₁
          have hlen₂ : codes₂.length = b := (encodeTrace_length hr hℓpos tr₂ cur₂).trans htb₂
          dsimp only [encMap] at heq
          rw [dite_eq_left_of_eq_true (eq_true hρ₁'), dite_eq_left_of_eq_true (eq_true hρ₂'),
            Prod.mk.injEq] at heq
          have hcur_eq : cur₁ = cur₂ := heq.1
          have hcodes_eq : codes₁ = codes₂ := by
            refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
            exact congrFun heq.2 ⟨i, by omega⟩
          have hdec₁ := decodeTrace_encodeTrace hF hr hℓpos tr₁ b ∅ (by omega) (by omega)
            (Finset.disjoint_empty_left _)
          have hdec₂ := decodeTrace_encodeTrace hF hr hℓpos tr₂ b ∅ (by omega) (by omega)
            (Finset.disjoint_empty_left _)
          change decodeTrace F b cur₁ ∅ codes₁ = some (ρ₁.sdiff ∅) at hdec₁
          change decodeTrace F b cur₂ ∅ codes₂ = some (ρ₂.sdiff ∅) at hdec₂
          rw [hcur_eq, hcodes_eq, hdec₂] at hdec₁
          have hsdiff : ρ₁.sdiff ∅ = ρ₂.sdiff ∅ := Option.some.inj hdec₁.symm
          have h1 : ρ₁.sdiff ∅ = ρ₁ := by apply PM.ext; simp
          have h2 : ρ₂.sdiff ∅ = ρ₂ := by apply PM.ext; simp
          rw [h1, h2] at hsdiff
          exact hsdiff
      have hTarget_card : #Target = #(PMExt ρ₀ (ℓ - 2 * b)) * (2 * r * ℓ ^ 2) ^ b := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have hcode_card : Fintype.card (SwitchCode r ℓ) = 2 * r * ℓ ^ 2 := by
          simp only [SwitchCode, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          ring
        rw [hcode_card]
      have hDC := card_pmExt_mul_pow_le ρ₀ h2b hℓ
      have hmul : #(bucket b) * (#(ρ₀.unmatched) - ℓ) ^ b ≤
          #(PMExt ρ₀ ℓ) * (2 * r * ℓ ^ 4) ^ b := by
        calc
          #(bucket b) * (#(ρ₀.unmatched) - ℓ) ^ b
            ≤ (#(PMExt ρ₀ (ℓ - 2 * b)) * (2 * r * ℓ ^ 2) ^ b) * (#(ρ₀.unmatched) - ℓ) ^ b :=
              Nat.mul_le_mul_right _ (hTarget_card ▸ hcard_le)
          _ = (#(PMExt ρ₀ (ℓ - 2 * b)) * (#(ρ₀.unmatched) - ℓ) ^ b) * (2 * r * ℓ ^ 2) ^ b := by
              ring
          _ ≤ (#(PMExt ρ₀ ℓ) * (ℓ ^ 2) ^ b) * (2 * r * ℓ ^ 2) ^ b :=
              Nat.mul_le_mul_right _ hDC
          _ = #(PMExt ρ₀ ℓ) * (ℓ ^ 2 * (2 * r * ℓ ^ 2)) ^ b := by rw [mul_assoc, ← mul_pow]
          _ = #(PMExt ρ₀ ℓ) * (2 * r * ℓ ^ 4) ^ b := by
              congr 2; ring
      have hpos_pow : 0 < (2 * r * ℓ ^ 4) ^ b := by
        apply pow_pos
        have : 0 < ℓ ^ 4 := pow_pos hℓpos 4
        exact Nat.mul_pos (Nat.mul_pos (by omega) hr) this
      have h4_le : 4 ^ b * (2 * r * ℓ ^ 4) ^ b ≤ (#(ρ₀.unmatched) - ℓ) ^ b := by
        rw [← mul_pow]
        refine Nat.pow_le_pow_left ?_ b
        calc
          4 * (2 * r * ℓ ^ 4) = 8 * r * ℓ ^ 4 := by ring
          _ ≤ #(ρ₀.unmatched) - ℓ := hgap
      have h4b : #(bucket b) * 4 ^ b ≤ #(PMExt ρ₀ ℓ) := by
        refine Nat.le_of_mul_le_mul_right ?_ hpos_pow
        calc
          #(bucket b) * 4 ^ b * (2 * r * ℓ ^ 4) ^ b
            = #(bucket b) * (4 ^ b * (2 * r * ℓ ^ 4) ^ b) := by ring
          _ ≤ #(bucket b) * (#(ρ₀.unmatched) - ℓ) ^ b := Nat.mul_le_mul_left _ h4_le
          _ ≤ #(PMExt ρ₀ ℓ) * (2 * r * ℓ ^ 4) ^ b := hmul
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb.1)).trans h4b
    · -- If `ℓ < 2 * b`, `bucket b` is empty:
      have hemp : #(bucket b) = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ρ hρ
        have hρBad : ρ ∈ Bad := (mem_filter.1 hρ).1
        have hρu : #(ρ.unmatched) = ℓ := (mem_pmExt_iff.1 (mem_filter.1 hρBad).1).2
        let tr := getTrace ρ hρBad
        have htb : tr.totalBeta = b := by
          have hh := (mem_filter.1 hρ).2; simp only [hρBad, ↓reduceDIte] at hh; exact hh
        have hsub : tr.betaPMData.1.matched ⊆ ρ.unmatched := by
          intro v hv
          rw [PM.mem_unmatched_iff]
          exact fun h => Finset.disjoint_left.1 tr.betaPMData.2.1 h hv
        have hc := Finset.card_le_card hsub
        rw [PM.card_matched, tr.betaPMData.2.2, htb, hρu] at hc
        omega
      rw [hemp, zero_mul]
      exact Nat.zero_le _
  calc
    #Bad * 4 ^ s = (∑ b ∈ Finset.Ico s (s + r), #(bucket b)) * 4 ^ s := by rw [hBad_sum]
    _ = ∑ b ∈ Finset.Ico s (s + r), #(bucket b) * 4 ^ s := Finset.sum_mul _ _ _
    _ ≤ ∑ _b ∈ Finset.Ico s (s + r), #(PMExt ρ₀ ℓ) := Finset.sum_le_sum hbucket_bound
    _ = #(Finset.Ico s (s + r)) * #(PMExt ρ₀ ℓ) := by simp
    _ = r * #(PMExt ρ₀ ℓ) := by rw [Nat.card_Ico]; simp

end PaperLib.ProofComplexity
