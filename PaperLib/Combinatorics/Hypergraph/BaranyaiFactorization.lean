module

public import PaperLib.Combinatorics.Hypergraph.Baranyai
public import PaperLib.Combinatorics.Hypergraph.Factorization
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Baranyai's Theorem for `TauCeti.UniformHypergraph` `1`-Factorizations

This module defines `1`-factorability (`TauCeti.UniformHypergraph.IsOneFactorable`) on top of the
canonical `1`-factor and `1`-factorization predicates
`TauCeti.UniformHypergraph.IsOneFactor` and `TauCeti.UniformHypergraph.IsOneFactorization`
(`PaperLib.Combinatorics.Hypergraph.Factorization`), and bridges Baranyai's theorem
(`Hypergraph.exists_oneFactorization_completeUniform` from
`PaperLib.Combinatorics.Hypergraph.Baranyai`) to `TauCeti.UniformHypergraph.complete`.

## Main Definitions and Results

- `TauCeti.UniformHypergraph.IsOneFactorable`: existence of a finite `1`-factorization `ℱ`
  satisfying `H.IsOneFactorization ℱ`.
- `TauCeti.UniformHypergraph.IsOneFactorization.card_eq_of_complete`: every `1`-factorization
  of `complete k V` for `1 ≤ k ≤ Fintype.card V` has cardinality
  `(Fintype.card V - 1).choose (k - 1)`.
- `TauCeti.UniformHypergraph.exists_isOneFactorization_complete_of_dvd`: Baranyai's theorem on
  `TauCeti.UniformHypergraph.complete k V` whenever `1 ≤ k` and `k ∣ Fintype.card V`.
- `TauCeti.UniformHypergraph.isOneFactorable_complete_iff`: complete characterization
  `(complete k V).IsOneFactorable ↔ k ∣ Fintype.card V ∨ Fintype.card V < k` for `1 ≤ k`.
- `TauCeti.UniformHypergraph.isOneFactorable_complete_iff_dvd`: exact divisibility equivalence
  `(complete k V).IsOneFactorable ↔ k ∣ Fintype.card V` when
  `Fintype.card V = 0 ∨ k ≤ Fintype.card V`.

## References

- Zs. Baranyai, *On the factorization of the complete uniform hypergraph*, in *Infinite and Finite
  Sets* (Keszthely, 1973), Colloq. Math. Soc. János Bolyai 10, North-Holland (1975), pp. 91–108.
-/

public section

namespace TauCeti.UniformHypergraph

open Finset

section IsOneFactorable

variable {k : ℕ} {V : Type*}

/-- A `k`-uniform hypergraph `H` on `V` is *`1`-factorable* if it admits a finite `1`-factorization
`ℱ : Finset (UniformHypergraph k V)` satisfying `H.IsOneFactorization ℱ`. -/
def IsOneFactorable (H : UniformHypergraph k V) : Prop :=
  ∃ ℱ : Finset (UniformHypergraph k V), H.IsOneFactorization ℱ

/-- Definitional unfolding of `H.IsOneFactorable`. -/
lemma isOneFactorable_def (H : UniformHypergraph k V) :
    H.IsOneFactorable = ∃ ℱ : Finset (UniformHypergraph k V), H.IsOneFactorization ℱ := by rfl

/-- Logical characterization of `H.IsOneFactorable`. -/
lemma isOneFactorable_iff {H : UniformHypergraph k V} :
    H.IsOneFactorable ↔ ∃ ℱ : Finset (UniformHypergraph k V), H.IsOneFactorization ℱ := by rfl

/-- Any `k`-uniform hypergraph with empty hyperedge finset is `1`-factorable (via `ℱ = ∅`). -/
theorem isOneFactorable_of_edges_eq_empty {H : UniformHypergraph k V} (h : H.edges = ∅) :
    H.IsOneFactorable := by
  refine ⟨∅, ?_⟩
  rw [isOneFactorization_iff]
  refine ⟨fun _ hF ↦ (notMem_empty _ hF).elim, by simp, fun e ↦ ?_⟩
  simp [h]

/-- If `H` is `1`-factorable and has at least one hyperedge, then `k ∣ Fintype.card V`. -/
theorem IsOneFactorable.dvd_card_vert_of_nonempty [Fintype V] {H : UniformHypergraph k V}
    (h : H.IsOneFactorable) (hne : H.edges.Nonempty) : k ∣ Fintype.card V := by
  rcases h with ⟨ℱ, hℱ⟩
  rcases hne with ⟨e, he⟩
  rcases ((isOneFactorization_iff.mp hℱ).2.2 e).mp he with ⟨F, hF, _⟩
  exact ((isOneFactorization_iff.mp hℱ).1 F hF).dvd_card_vert

/-- Pushing forward along a bijection `σ : V ≃ W` preserves and reflects `IsOneFactorable`. -/
theorem isOneFactorable_mapEquiv_iff {W : Type*} {σ : V ≃ W} {H : UniformHypergraph k V} :
    (H.mapEquiv σ).IsOneFactorable ↔ H.IsOneFactorable := by
  classical
  constructor
  · rintro ⟨ℱ, hℱ⟩
    refine ⟨ℱ.image (mapEquiv σ.symm), ?_⟩
    have h' := (isOneFactorization_mapEquiv_iff (σ := σ.symm)).mpr hℱ
    rwa [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id] at h'
  · rintro ⟨ℱ, hℱ⟩
    exact ⟨ℱ.image (mapEquiv σ), (isOneFactorization_mapEquiv_iff (σ := σ)).mpr hℱ⟩

end IsOneFactorable

section BaranyaiComplete

variable {k : ℕ} {V : Type*}

/-- Every `1`-factorization `ℱ` of `complete k V` for `1 ≤ k ≤ Fintype.card V` has exact
cardinality `(Fintype.card V - 1).choose (k - 1)`. -/
theorem IsOneFactorization.card_eq_of_complete [Fintype V]
    {ℱ : Finset (UniformHypergraph k V)} (hk : 1 ≤ k) (hle : k ≤ Fintype.card V)
    (h : (complete k V).IsOneFactorization ℱ) :
    #ℱ = (Fintype.card V - 1).choose (k - 1) := by
  set n := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hle
  have hmul : #ℱ * n = k * n.choose k := by
    have hc := h.card_mul_card_vert
    rwa [card_edges_complete] at hc
  have hchoose : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have hsucc := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hk] at hsucc
    linarith
  exact Nat.mul_right_cancel hn_pos (hmul.trans (hchoose.symm.trans (mul_comm _ _)))

/-- **Baranyai's theorem** on `TauCeti.UniformHypergraph.complete`: whenever `1 ≤ k` and
`k ∣ Fintype.card V`, the complete `k`-uniform hypergraph `complete k V` admits a
`1`-factorization `ℱ : Finset (UniformHypergraph k V)`. -/
theorem exists_isOneFactorization_complete_of_dvd [Fintype V]
    (hk : 1 ≤ k) (hdvd : k ∣ Fintype.card V) :
    ∃ ℱ : Finset (UniformHypergraph k V), (complete k V).IsOneFactorization ℱ := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · refine ⟨∅, ?_⟩
    rw [isOneFactorization_iff]
    refine ⟨fun _ hF ↦ (notMem_empty _ hF).elim, by simp, fun e ↦ ?_⟩
    simp only [mem_edges_complete, notMem_empty, false_and, exists_false, iff_false]
    intro he
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    rw [Finset.eq_empty_of_isEmpty e, Finset.card_empty] at he
    omega
  · obtain ⟨M, P, _, hP_sub, _, hP_disj, hP_cov, hP_pair, hP_un⟩ :=
      Hypergraph.exists_oneFactorization_completeUniform (V := V) hk hdvd
    let F : Fin M → UniformHypergraph k V := fun j ↦
      { edges := (P j).image (fun s : Set V ↦ s.toFinset)
        edge_card := fun e he ↦ by
          rcases mem_image.mp he with ⟨s, hs, rfl⟩
          have hsE := hP_sub j hs
          rw [Hypergraph.mem_completeUniform_edgeSet_iff] at hsE
          have hfin : s.Finite := Set.toFinite s
          simpa [Set.ncard_eq_toFinset_card s hfin] using hsE.2 }
    have hF_mem : ∀ j e, e ∈ (F j).edges ↔ (e : Set V) ∈ P j := by
      intro j e
      constructor
      · intro he
        rcases mem_image.mp he with ⟨s, hs, rfl⟩
        simpa using hs
      · intro he
        exact mem_image.mpr ⟨(e : Set V), he, by simp⟩
    have hF_one : ∀ j, (complete k V).IsOneFactor (F j) := by
      intro j
      rw [isOneFactor_iff]
      refine ⟨fun e he ↦ mem_edges_complete.mpr ((F j).edge_card e he), fun v ↦ ?_⟩
      have hv_cov : v ∈ ⋃₀ (P j : Set (Set V)) := by rw [hP_cov j]; trivial
      rcases Set.mem_sUnion.mp hv_cov with ⟨s, hs, hvs⟩
      refine ⟨s.toFinset, ⟨mem_image.mpr ⟨s, hs, rfl⟩, Set.mem_toFinset.mpr hvs⟩, ?_⟩
      rintro e ⟨he, hve⟩
      have heP : (e : Set V) ∈ P j := (hF_mem j e).mp he
      have hEq : (e : Set V) = s := by
        by_contra hne
        have hdisj := hP_disj j heP hs hne
        exact Set.disjoint_left.mp hdisj hve hvs
      ext x
      simp [← hEq]
    have hF_disj : ∀ {j₁ j₂ : Fin M}, j₁ ≠ j₂ → Disjoint (F j₁).edges (F j₂).edges := by
      intro j₁ j₂ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      exact Finset.disjoint_left.mp (hP_pair hne) ((hF_mem j₁ e).mp he₁) ((hF_mem j₂ e).mp he₂)
    refine ⟨Finset.univ.image F, ?_⟩
    rw [isOneFactorization_iff]
    refine ⟨?_, ?_, fun e ↦ ?_⟩
    · intro G hG
      rcases mem_image.mp hG with ⟨j, -, rfl⟩
      exact hF_one j
    · intro G₁ hG₁ G₂ hG₂ hne
      rcases mem_image.mp hG₁ with ⟨j₁, -, rfl⟩
      rcases mem_image.mp hG₂ with ⟨j₂, -, rfl⟩
      exact hF_disj fun hj ↦ hne (congrArg F hj)
    · constructor
      · intro he
        have heE : (e : Set V) ∈ Hypergraph.edgeSet (Hypergraph.completeUniform V k) := by
          rw [Hypergraph.mem_completeUniform_edgeSet_iff]
          exact ⟨Set.toFinite _, by rw [Set.ncard_coe_finset]; exact mem_edges_complete.mp he⟩
        rw [← hP_un, Set.mem_iUnion] at heE
        rcases heE with ⟨j, hj⟩
        exact ⟨F j, mem_image_of_mem F (mem_univ j), (hF_mem j e).mpr hj⟩
      · rintro ⟨G, hG, heG⟩
        rcases mem_image.mp hG with ⟨j, -, rfl⟩
        exact (hF_one j).edges_subset heG

/-- **Complete Baranyai characterization** of `1`-factorability of `complete k V` for `1 ≤ k`:
`complete k V` is `1`-factorable if and only if `k ∣ Fintype.card V` or `Fintype.card V < k`
(in the latter case `complete k V` has no edges and is vacuously `1`-factorable with `ℱ = ∅`). -/
theorem isOneFactorable_complete_iff [Fintype V] (hk : 1 ≤ k) :
    (complete k V).IsOneFactorable ↔ k ∣ Fintype.card V ∨ Fintype.card V < k := by
  constructor
  · intro h
    by_cases hlt : Fintype.card V < k
    · exact Or.inr hlt
    · left
      have hcard_pos : 0 < #(complete k V).edges := by
        rw [card_edges_complete]
        exact Nat.choose_pos (Nat.le_of_not_lt hlt)
      exact h.dvd_card_vert_of_nonempty (Finset.card_pos.mp hcard_pos)
  · rintro (hdvd | hlt)
    · exact exists_isOneFactorization_complete_of_dvd hk hdvd
    · refine isOneFactorable_of_edges_eq_empty ?_
      rw [← Finset.card_eq_zero, card_edges_complete]
      exact Nat.choose_eq_zero_of_lt hlt

/-- **Baranyai's divisibility equivalence**: when `1 ≤ k` and
`Fintype.card V = 0 ∨ k ≤ Fintype.card V`, `complete k V` is `1`-factorable if and only if
`k ∣ Fintype.card V`. -/
theorem isOneFactorable_complete_iff_dvd [Fintype V] (hk : 1 ≤ k)
    (hV : Fintype.card V = 0 ∨ k ≤ Fintype.card V) :
    (complete k V).IsOneFactorable ↔ k ∣ Fintype.card V := by
  rw [isOneFactorable_complete_iff hk]
  rcases hV with h0 | hle
  · simp [h0]
  · simp [Nat.not_lt.mpr hle]

/-- Boundary sharpness example: `complete 2 (Fin 1)` has no edges and is `1`-factorable despite
`¬ (2 ∣ 1)`. -/
theorem isOneFactorable_complete_two_fin_one :
    (complete 2 (Fin 1)).IsOneFactorable ∧ ¬ (2 ∣ 1) := by
  refine ⟨(isOneFactorable_complete_iff (V := Fin 1) (by omega)).mpr (Or.inr (by simp)), ?_⟩
  omega

/-- Small base-case example: `complete 2 (Fin 4)` is `1`-factorable. -/
theorem isOneFactorable_complete_two_fin_four : (complete 2 (Fin 4)).IsOneFactorable :=
  (isOneFactorable_complete_iff (V := Fin 4) (by omega)).mpr (Or.inl (by simp))

/-- Small impossibility example: `complete 2 (Fin 3)` is not `1`-factorable. -/
theorem not_isOneFactorable_complete_two_fin_three : ¬ (complete 2 (Fin 3)).IsOneFactorable := by
  rw [isOneFactorable_complete_iff (V := Fin 3) (by omega)]
  simp

end BaranyaiComplete

end TauCeti.UniformHypergraph
