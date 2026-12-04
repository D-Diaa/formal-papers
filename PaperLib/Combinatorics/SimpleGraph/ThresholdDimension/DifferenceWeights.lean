module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.ThresholdSigned

import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.WeightedDigraphPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Bipartite Weights for Crossing-Quad-Free Two-Chain Graphs

This module constructs strict bipartite threshold weights for finite graphs partitioned into two
vicinal chains without a crossing non-edge quadruple: any such graph admits real vertex weights
`y : V → ℝ` separating same-part adjacency at threshold `0` and cross-part adjacency at threshold
`1`. The proof combines a Ferrers-diagram weight assignment on the low clique vertices with the
finite weighted-digraph strict potential theorem on the high clique vertices, followed by
interval-midpoint weights on the independent vertices, under standard Lean axioms.

## Main results

* `PaperLib.SimpleGraph.exists_strict_bipartite_weights_of_no_crossingQuad`: strict bipartite
  threshold weights for a crossing-non-edge-quadruple-free two-vicinal-chain partition.

## References

* C. Benzaken, P. L. Hammer, and D. de Werra, *Threshold characterization of graphs with Dilworth
  number two*, J. Graph Theory **9** (1985), no. 2, 245–267, doi:10.1002/jgt.3190090207.
* N. V. R. Mahadev and U. N. Peled, *Threshold Graphs and Related Topics*, Annals of Discrete
  Mathematics **56**, North-Holland, Amsterdam, 1995, ISBN 978-0-444-89287-4.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

section BipartiteWeights

section SingleChain

variable {V : Type*} {G : SimpleGraph V} {L : List V}

private def chainIndep [DecidableEq V] (G : SimpleGraph V) (L : List V) (u : V) : Prop :=
  u ∈ L ∧ ∃ v ∈ L, L.idxOf u < L.idxOf v ∧ ¬ G.Adj u v

private def chainClique [DecidableEq V] (G : SimpleGraph V) (L : List V) (u : V) : Prop :=
  u ∈ L ∧ ∀ v ∈ L, L.idxOf u < L.idxOf v → G.Adj u v

private lemma chain_vicinalLe_of_idxOf_le [DecidableEq V] (hL : G.IsVicinalChain L)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) (hle : L.idxOf u ≤ L.idxOf v) :
    G.VicinalLe u v := by
  have hiu : L.idxOf u < L.length := List.idxOf_lt_length_of_mem hu
  have hiv : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hv
  have hvic := hL.vicinalLe_of_le (i := ⟨L.idxOf u, hiu⟩) (j := ⟨L.idxOf v, hiv⟩) hle
  change G.VicinalLe L[L.idxOf u] L[L.idxOf v] at hvic
  rwa [List.getElem_idxOf hiu, List.getElem_idxOf hiv] at hvic

private lemma chain_idxOf_inj [DecidableEq V] {u v : V} (hu : u ∈ L) (hv : v ∈ L)
    (heq : L.idxOf u = L.idxOf v) : u = v := by
  have hiu : L.idxOf u < L.length := List.idxOf_lt_length_of_mem hu
  have hiv : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hv
  have h1 := List.getElem_idxOf hiu
  have h2 := List.getElem_idxOf hiv
  rw [← h1, ← h2]
  congr 1

private lemma chain_idxOf_lt_of_not_adj_adj [DecidableEq V] (hL : G.IsVicinalChain L)
    {u v z : V} (hu : u ∈ L) (hv : v ∈ L) (hzu : z ≠ u)
    (hnu : ¬ G.Adj z u) (hav : G.Adj z v) :
    L.idxOf u < L.idxOf v := by
  by_contra hle
  push Not at hle
  have hvic := chain_vicinalLe_of_idxOf_le hL hv hu hle
  rcases (vicinalLe_iff.mp hvic) z hav.symm with rfl | hadj
  · exact hzu rfl
  · exact hnu hadj.symm

private lemma chainIndep_or_chainClique [DecidableEq V] {u : V} (hu : u ∈ L) :
    chainIndep G L u ∨ chainClique G L u := by
  by_cases h : ∃ v ∈ L, L.idxOf u < L.idxOf v ∧ ¬ G.Adj u v
  · exact Or.inl ⟨hu, h⟩
  · push Not at h
    exact Or.inr ⟨hu, h⟩

private lemma not_chainIndep_and_chainClique [DecidableEq V] {u : V}
    (hI : chainIndep G L u) (hK : chainClique G L u) : False := by
  obtain ⟨_, v, hv, hlt, hna⟩ := hI
  exact hna (hK.2 v hv hlt)

private lemma chainIndep_idxOf_lt_chainClique [DecidableEq V] (hL : G.IsVicinalChain L)
    {u v : V} (hI : chainIndep G L u) (hK : chainClique G L v) :
    L.idxOf u < L.idxOf v := by
  by_contra hle
  push Not at hle
  have huv : u ≠ v := fun h ↦ not_chainIndep_and_chainClique hI (h ▸ hK)
  have hlt : L.idxOf v < L.idxOf u :=
    lt_of_le_of_ne hle fun h ↦ huv (chain_idxOf_inj hI.1 hK.1 h.symm)
  rcases hI with ⟨hIu, w, hw, huw, hnauw⟩
  have hvw : G.Adj v w := hK.2 w hw (lt_trans hlt huw)
  have hvic := chain_vicinalLe_of_idxOf_le hL hK.1 hIu hlt.le
  rcases (vicinalLe_iff.mp hvic) w hvw with rfl | hadj
  · exact Nat.lt_irrefl _ huw
  · exact hnauw hadj

private lemma chainIndep_not_adj [DecidableEq V] (hL : G.IsVicinalChain L)
    {u v : V} (hu : chainIndep G L u) (hv : chainIndep G L v) : ¬ G.Adj u v := by
  intro hadj
  have hne : u ≠ v := G.ne_of_adj hadj
  wlog hlt : L.idxOf u < L.idxOf v generalizing u v
  · have hgt : L.idxOf v < L.idxOf u :=
      lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (chain_idxOf_inj hu.1 hv.1 h.symm)
    exact this hv hu hadj.symm hne.symm hgt
  obtain ⟨_, w, hw, hvw, hnavw⟩ := hv
  have hvic := chain_vicinalLe_of_idxOf_le hL hu.1 hw (lt_trans hlt hvw).le
  rcases (vicinalLe_iff.mp hvic) v hadj with rfl | hwu
  · exact Nat.lt_irrefl _ hvw
  · exact hnavw hwu.symm

private lemma chainClique_adj [DecidableEq V] {u v : V}
    (hu : chainClique G L u) (hv : chainClique G L v) (hne : u ≠ v) : G.Adj u v := by
  rcases lt_trichotomy (L.idxOf u) (L.idxOf v) with hlt | heq | hgt
  · exact hu.2 v hv.1 hlt
  · exact absurd (chain_idxOf_inj hu.1 hv.1 heq) hne
  · exact (hv.2 u hu.1 hgt).symm

private lemma antitone_fin_iff_lt_card {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hanti : ∀ i j : Fin n, i ≤ j → P j → P i) (j : Fin n) :
    P j ↔ j.1 < (Finset.univ.filter P).card := by
  constructor
  · intro hj
    have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j.1) ⊆ Finset.univ.filter P := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hanti i j hi hj
    have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j.1).card = j.1 + 1 := by
      have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j.1).card =
          (Finset.range (j.1 + 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro k hk
          have hk' : k < j.1 + 1 := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnj
    have hsub : (Finset.univ.filter P) ⊆ Finset.univ.filter fun i : Fin n ↦ i.1 < j.1 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      push Not at hge
      exact hnj (hanti j i hge hi)
    have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < j.1).card = j.1 := by
      have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < j.1).card =
          (Finset.range j.1).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro k hk
          have hk' : k < j.1 := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk', rfl⟩
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega

private lemma sublist_idxOf_lt [DecidableEq V] {L₁ L₂ : List V}
    (hs : List.Sublist L₁ L₂) (hnd : L₂.Nodup) {u v : V}
    (hu : u ∈ L₁) (hv : v ∈ L₁) (hlt : L₂.idxOf u < L₂.idxOf v) :
    L₁.idxOf u < L₁.idxOf v := by
  induction hs generalizing u v with
  | slnil => simp at hu
  | cons a hsub ih =>
    rw [List.nodup_cons] at hnd
    have hua : u ≠ a := fun h ↦ hnd.1 (h ▸ hsub.subset hu)
    have hva : v ≠ a := fun h ↦ hnd.1 (h ▸ hsub.subset hv)
    exact ih hnd.2 hu hv (by
      simpa [List.idxOf_cons_ne _ hua.symm, List.idxOf_cons_ne _ hva.symm] using hlt)
  | cons_cons a hsub ih =>
    rw [List.nodup_cons] at hnd
    by_cases hua : a = u
    · subst hua
      have hva : a ≠ v := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
      simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hva]
    · by_cases hva : a = v
      · subst hva
        simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hua] at hlt
      · have hu' : u ∈ _ := (List.mem_cons.mp hu).resolve_left (Ne.symm hua)
        have hv' : v ∈ _ := (List.mem_cons.mp hv).resolve_left (Ne.symm hva)
        simpa [List.idxOf_cons_ne _ hua, List.idxOf_cons_ne _ hva] using
          ih hnd.2 hu' hv' (by
            simpa [List.idxOf_cons_ne _ hua, List.idxOf_cons_ne _ hva] using hlt)

end SingleChain

section ReducedWalks

private inductive HomWalk {α : Type*} (R : α → α → Prop) : α → α → ℕ → Prop
  | single {u v} : R u v → HomWalk R u v 1
  | cons {u v w k} : R u v → HomWalk R v w k → HomWalk R u w (k + 1)

private lemma HomWalk.pos {α : Type*} {R : α → α → Prop} {u v : α} {k : ℕ}
    (h : HomWalk R u v k) : 1 ≤ k := by
  cases h <;> omega

private lemma HomWalk.absorbLeft {α : Type*} {R T : α → α → Prop}
    (habs : ∀ a b c, T a b → R b c → R a c) {a b c : α} {k : ℕ}
    (hT : T a b) (hW : HomWalk R b c k) : HomWalk R a c k := by
  cases hW with
  | single hR => exact .single (habs _ _ _ hT hR)
  | cons hR rest => exact .cons (habs _ _ _ hT hR) rest

private lemma HomWalk.lastEdge {α : Type*} {R : α → α → Prop} {u v : α} {k : ℕ}
    (h : HomWalk R u v k) : ∃ z, R z v := by
  induction h with
  | single hR => exact ⟨_, hR⟩
  | cons _ _ ih => exact ih

end ReducedWalks

section TwoChainHelpers

private lemma bool_eq_of_ne_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private def chainIdx {V : Type*} [DecidableEq V] (L₁ L₂ : List V) (p : V → Bool) (v : V) : ℕ :=
  if p v = false then L₁.idxOf v else L₂.idxOf v

private def cliqueHi {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L L' : List V) (u : V) :
    Prop :=
  chainClique G L u ∧ ∀ v, chainClique G L' v → G.Adj u v

private def cliqueLo {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L L' : List V) (u : V) :
    Prop :=
  chainClique G L u ∧ ∃ v, chainClique G L' v ∧ ¬ G.Adj u v

private def hasSep {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L₁ L₂ : List V)
    (side : Bool) (u v : V) : Prop :=
  ∃ z : V, (if side = false then chainIndep G L₁ z else chainIndep G L₂ z) ∧
    ¬ G.Adj z u ∧ G.Adj z v

private lemma chainIdx_false {V : Type*} [DecidableEq V] {L₁ L₂ : List V} {p : V → Bool}
    {v : V} (hv : p v = false) : chainIdx L₁ L₂ p v = L₁.idxOf v := by
  simp [chainIdx, hv]

private lemma chainIdx_true {V : Type*} [DecidableEq V] {L₁ L₂ : List V} {p : V → Bool}
    {v : V} (hv : p v = true) : chainIdx L₁ L₂ p v = L₂.idxOf v := by
  simp [chainIdx, hv]

private lemma vicinalLe_of_chainIdx_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List V} {p : V → Bool}
    (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hp₁ : ∀ v : V, v ∈ L₁ ↔ p v = false) (hp₂ : ∀ v : V, v ∈ L₂ ↔ p v = true)
    {u v : V} (hp : p u = p v) (hle : chainIdx L₁ L₂ p u ≤ chainIdx L₁ L₂ p v) :
    G.VicinalLe u v := by
  cases hpu : p u with
  | false =>
    have hpv : p v = false := hp.symm.trans hpu
    rw [chainIdx_false hpu, chainIdx_false hpv] at hle
    exact chain_vicinalLe_of_idxOf_le hL₁ ((hp₁ _).mpr hpu) ((hp₁ _).mpr hpv) hle
  | true =>
    have hpv : p v = true := hp.symm.trans hpu
    rw [chainIdx_true hpu, chainIdx_true hpv] at hle
    exact chain_vicinalLe_of_idxOf_le hL₂ ((hp₂ _).mpr hpu) ((hp₂ _).mpr hpv) hle

private lemma chainIdx_lt_of_sep {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List V} {p : V → Bool}
    (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hp₁ : ∀ v : V, v ∈ L₁ ↔ p v = false) (hp₂ : ∀ v : V, v ∈ L₂ ↔ p v = true)
    {u v z : V} (hp : p u = p v) (hzu : z ≠ u) (hnu : ¬ G.Adj z u) (hav : G.Adj z v) :
    chainIdx L₁ L₂ p u < chainIdx L₁ L₂ p v := by
  cases hpu : p u with
  | false =>
    have hpv : p v = false := hp.symm.trans hpu
    rw [chainIdx_false hpu, chainIdx_false hpv]
    exact chain_idxOf_lt_of_not_adj_adj hL₁ ((hp₁ _).mpr hpu) ((hp₁ _).mpr hpv) hzu hnu hav
  | true =>
    have hpv : p v = true := hp.symm.trans hpu
    rw [chainIdx_true hpu, chainIdx_true hpv]
    exact chain_idxOf_lt_of_not_adj_adj hL₂ ((hp₂ _).mpr hpu) ((hp₂ _).mpr hpv) hzu hnu hav

private lemma cliqueLo_lt_cliqueHi_A {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List V} {p : V → Bool}
    (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hp₁ : ∀ v : V, v ∈ L₁ ↔ p v = false) (hp₂ : ∀ v : V, v ∈ L₂ ↔ p v = true)
    {u v : V} (hu : cliqueLo G L₁ L₂ u) (hv : cliqueHi G L₁ L₂ v) :
    chainIdx L₁ L₂ p u < chainIdx L₁ L₂ p v := by
  obtain ⟨hKu, w, hKw, hnuw⟩ := hu
  have hvw : G.Adj v w := hv.2 w hKw
  have hwu : w ≠ u := fun h ↦ by
    subst h
    exact absurd (((hp₂ _).mp hKw.1).symm.trans ((hp₁ _).mp hKu.1)) (by decide)
  exact chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂
    (((hp₁ _).mp hKu.1).trans ((hp₁ _).mp hv.1.1).symm) hwu (fun h ↦ hnuw h.symm) hvw.symm

private lemma cliqueLo_lt_cliqueHi_B {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List V} {p : V → Bool}
    (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hp₁ : ∀ v : V, v ∈ L₁ ↔ p v = false) (hp₂ : ∀ v : V, v ∈ L₂ ↔ p v = true)
    {u v : V} (hu : cliqueLo G L₂ L₁ u) (hv : cliqueHi G L₂ L₁ v) :
    chainIdx L₁ L₂ p u < chainIdx L₁ L₂ p v := by
  obtain ⟨hKu, w, hKw, hnuw⟩ := hu
  have hvw : G.Adj v w := hv.2 w hKw
  have hwu : w ≠ u := fun h ↦ by
    subst h
    exact absurd (((hp₁ _).mp hKw.1).symm.trans ((hp₂ _).mp hKu.1)) (by decide)
  exact chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂
    (((hp₂ _).mp hKu.1).trans ((hp₂ _).mp hv.1.1).symm) hwu (fun h ↦ hnuw h.symm) hvw.symm

/-- Step A: Ferrers-diagram weights on low clique vertices `cliqueLo G L₁ L₂ ∪ cliqueLo G L₂ L₁`. -/
private lemma exists_ferrers_low_weights {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {L₁ L₂ : List V} {p : V → Bool}
    (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hp₁ : ∀ v : V, v ∈ L₁ ↔ p v = false) (hp₂ : ∀ v : V, v ∈ L₂ ↔ p v = true) :
    ∃ xLo : V → ℝ,
      (∀ {v : V}, cliqueLo G L₂ L₁ v → 0 < xLo v ∧ xLo v < 1) ∧
      (∀ {u : V}, cliqueLo G L₁ L₂ u → 0 < xLo u ∧ xLo u < 1) ∧
      (∀ {v₁ v₂ : V}, cliqueLo G L₂ L₁ v₁ → cliqueLo G L₂ L₁ v₂ →
        chainIdx L₁ L₂ p v₁ < chainIdx L₁ L₂ p v₂ → xLo v₁ < xLo v₂) ∧
      (∀ {u₁ u₂ : V}, cliqueLo G L₁ L₂ u₁ → cliqueLo G L₁ L₂ u₂ →
        chainIdx L₁ L₂ p u₁ < chainIdx L₁ L₂ p u₂ → xLo u₁ < xLo u₂) ∧
      (∀ {u v : V}, cliqueLo G L₁ L₂ u → cliqueLo G L₂ L₁ v →
        (G.Adj u v → (1 : ℝ) < xLo u + xLo v) ∧ (¬ G.Adj u v → xLo u + xLo v < 1)) := by
  classical
  let L_Blo : List V := L₂.filter fun v ↦ decide (cliqueLo G L₂ L₁ v)
  let mB : ℕ := L_Blo.length
  have hmem_LBlo : ∀ v, v ∈ L_Blo ↔ cliqueLo G L₂ L₁ v := fun v ↦ by
    simp only [L_Blo, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩
  have hLBlo_sub : List.Sublist L_Blo L₂ := List.filter_sublist
  let first (u : V) : ℕ := (Finset.univ.filter fun j : Fin mB ↦ ¬ G.Adj u L_Blo[j.1]).card
  have hfirst_iff : ∀ {u : V}, p u = false → ∀ (j : Fin mB),
      ¬ G.Adj u L_Blo[j.1] ↔ j.1 < first u := by
    intro u hpu j
    refine antitone_fin_iff_lt_card (P := fun j : Fin mB ↦ ¬ G.Adj u L_Blo[j.1])
      (fun i k hik hnk hadj ↦ hnk ?_) j
    have hi_mem : L_Blo[i.1] ∈ L_Blo := List.getElem_mem i.2
    have hk_mem : L_Blo[k.1] ∈ L_Blo := List.getElem_mem k.2
    have hlt_le : L₂.idxOf L_Blo[i.1] ≤ L₂.idxOf L_Blo[k.1] := by
      by_contra hgt
      push Not at hgt
      have hlt' := sublist_idxOf_lt hLBlo_sub hL₂.nodup hk_mem hi_mem hgt
      have hndBlo : L_Blo.Nodup := hL₂.nodup.sublist hLBlo_sub
      rw [List.Nodup.idxOf_getElem hndBlo k.1 k.2, List.Nodup.idxOf_getElem hndBlo i.1 i.2] at hlt'
      exact Nat.not_lt.mpr hik hlt'
    have hvic := chain_vicinalLe_of_idxOf_le hL₂ ((hmem_LBlo _).mp hi_mem).1.1
      ((hmem_LBlo _).mp hk_mem).1.1 hlt_le
    rcases (vicinalLe_iff.mp hvic) u hadj.symm with heq | hku
    · have hpk : p L_Blo[k.1] = true := (hp₂ _).mp ((hmem_LBlo _).mp hk_mem).1.1
      rw [heq] at hpu
      exact absurd (hpu.symm.trans hpk) (by decide)
    · exact hku.symm
  have hfirst_bounds : ∀ {u : V}, cliqueLo G L₁ L₂ u → 1 ≤ first u ∧ first u ≤ mB := by
    intro u hu
    refine ⟨?_, ?_⟩
    · obtain ⟨hKu, v, hKv, hnuv⟩ := hu
      have hv_lo : cliqueLo G L₂ L₁ v := ⟨hKv, u, hKu, fun h ↦ hnuv h.symm⟩
      have hv_mem : v ∈ L_Blo := (hmem_LBlo v).mpr hv_lo
      let j : Fin mB := ⟨L_Blo.idxOf v, List.idxOf_lt_length_of_mem hv_mem⟩
      have hj_eq : L_Blo[j.1] = v := List.getElem_idxOf j.2
      have hna : ¬ G.Adj u L_Blo[j.1] := by rwa [hj_eq]
      have hlt := (hfirst_iff ((hp₁ _).mp hKu.1) j).mp hna
      omega
    · calc first u ≤ (Finset.univ : Finset (Fin mB)).card := Finset.card_filter_le ..
        _ = mB := by simp
  have hfirst_anti : ∀ {u₁ u₂ : V}, cliqueLo G L₁ L₂ u₁ → cliqueLo G L₁ L₂ u₂ →
      chainIdx L₁ L₂ p u₁ ≤ chainIdx L₁ L₂ p u₂ → first u₂ ≤ first u₁ := by
    intro u₁ u₂ hu₁ hu₂ hle
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro hadj
    apply hj
    have hpu₁ : p u₁ = false := (hp₁ _).mp hu₁.1.1
    have hpu₂ : p u₂ = false := (hp₁ _).mp hu₂.1.1
    have hvic := vicinalLe_of_chainIdx_le hL₁ hL₂ hp₁ hp₂ (hpu₁.trans hpu₂.symm) hle
    rcases (vicinalLe_iff.mp hvic) L_Blo[j.1] hadj with heq | h2
    · have hmem : L_Blo[j.1] ∈ L_Blo := List.getElem_mem j.2
      have hpb : p L_Blo[j.1] = true := (hp₂ _).mp ((hmem_LBlo _).mp hmem).1.1
      rw [heq] at hpb
      exact absurd (hpb.symm.trans hpu₂) (by decide)
    · exact h2
  let loVal (f : ℕ) : ℝ := ((mB : ℝ) - (f : ℝ)) / ((mB : ℝ) + 1)
  let hiVal (f : ℕ) : ℝ := ((mB : ℝ) + 1 - (f : ℝ)) / ((mB : ℝ) + 1)
  let bucket (f : ℕ) : List V := L₁.filter fun u ↦ decide (cliqueLo G L₁ L₂ u ∧ first u = f)
  let xLo (v : V) : ℝ :=
    if p v = true then ((L_Blo.idxOf v : ℝ) + 1) / ((mB : ℝ) + 1)
    else
      let f := first v
      let B := bucket f
      loVal f + (hiVal f - loVal f) * (((B.idxOf v : ℝ) + 1) / ((B.length : ℝ) + 1))
  have hxLo_KBlo : ∀ {v : V}, cliqueLo G L₂ L₁ v → 0 < xLo v ∧ xLo v < 1 := by
    intro v hv
    have hpv : p v = true := (hp₂ _).mp hv.1.1
    have hlt : L_Blo.idxOf v < mB := List.idxOf_lt_length_of_mem ((hmem_LBlo v).mpr hv)
    have hltR : (L_Blo.idxOf v : ℝ) + 1 < (mB : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hlt
    have hden : (0 : ℝ) < (mB : ℝ) + 1 := by positivity
    simp only [xLo, hpv, ↓reduceIte]
    exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr hltR⟩
  have hxLo_KAlo_bounds : ∀ {u : V}, cliqueLo G L₁ L₂ u →
      loVal (first u) < xLo u ∧ xLo u < hiVal (first u) := by
    intro u hu
    have hpu : p u = false := (hp₁ _).mp hu.1.1
    have huB : u ∈ bucket (first u) := List.mem_filter.mpr ⟨hu.1.1, decide_eq_true ⟨hu, rfl⟩⟩
    have hpos_lt : (bucket (first u)).idxOf u < (bucket (first u)).length :=
      List.idxOf_lt_length_of_mem huB
    have hden : (0 : ℝ) < ((bucket (first u)).length : ℝ) + 1 := by positivity
    have hfrac_pos : 0 < (((bucket (first u)).idxOf u : ℝ) + 1) /
        (((bucket (first u)).length : ℝ) + 1) := div_pos (by positivity) hden
    have hfrac_lt : (((bucket (first u)).idxOf u : ℝ) + 1) /
        (((bucket (first u)).length : ℝ) + 1) < 1 :=
      (div_lt_one hden).mpr (by exact_mod_cast Nat.succ_lt_succ hpos_lt)
    have hgap : 0 < hiVal (first u) - loVal (first u) := by
      have hmpos : (0 : ℝ) < (mB : ℝ) + 1 := by positivity
      dsimp only [loVal, hiVal]
      rw [← sub_div]
      exact div_pos (by linarith) hmpos
    simp only [xLo, hpu, Bool.false_eq_true, ↓reduceIte]
    constructor <;> nlinarith
  have hxLo_KAlo : ∀ {u : V}, cliqueLo G L₁ L₂ u → 0 < xLo u ∧ xLo u < 1 := by
    intro u hu
    obtain ⟨hf1, hfm⟩ := hfirst_bounds hu
    obtain ⟨hlo, hhi⟩ := hxLo_KAlo_bounds hu
    have hmpos : (0 : ℝ) < (mB : ℝ) + 1 := by positivity
    have hlo0 : 0 ≤ loVal (first u) := by
      dsimp only [loVal]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hfm)) hmpos.le
    have hhi1 : hiVal (first u) < 1 := by
      dsimp only [hiVal]
      rw [div_lt_one hmpos]
      have : (1 : ℝ) ≤ (first u : ℝ) := by exact_mod_cast hf1
      linarith
    exact ⟨lt_of_le_of_lt hlo0 hlo, lt_trans hhi hhi1⟩
  have hxLo_KBlo_mono : ∀ {v₁ v₂ : V}, cliqueLo G L₂ L₁ v₁ → cliqueLo G L₂ L₁ v₂ →
      chainIdx L₁ L₂ p v₁ < chainIdx L₁ L₂ p v₂ → xLo v₁ < xLo v₂ := by
    intro v₁ v₂ hv₁ hv₂ hlt
    have hp₁' : p v₁ = true := (hp₂ _).mp hv₁.1.1
    have hp₂' : p v₂ = true := (hp₂ _).mp hv₂.1.1
    rw [chainIdx_true hp₁', chainIdx_true hp₂'] at hlt
    have hlt' := sublist_idxOf_lt hLBlo_sub hL₂.nodup
      ((hmem_LBlo v₁).mpr hv₁) ((hmem_LBlo v₂).mpr hv₂) hlt
    have hden : (0 : ℝ) < (mB : ℝ) + 1 := by positivity
    simp only [xLo, hp₁', hp₂', ↓reduceIte]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hlt') hden
  have hxLo_KAlo_mono : ∀ {u₁ u₂ : V}, cliqueLo G L₁ L₂ u₁ → cliqueLo G L₁ L₂ u₂ →
      chainIdx L₁ L₂ p u₁ < chainIdx L₁ L₂ p u₂ → xLo u₁ < xLo u₂ := by
    intro u₁ u₂ hu₁ hu₂ hlt
    have hf_le := hfirst_anti hu₁ hu₂ hlt.le
    rcases lt_or_eq_of_le hf_le with hf_lt | hf_eq
    · obtain ⟨_, hhi₁⟩ := hxLo_KAlo_bounds hu₁
      obtain ⟨hlo₂, _⟩ := hxLo_KAlo_bounds hu₂
      have hmpos : (0 : ℝ) < (mB : ℝ) + 1 := by positivity
      have hmid : hiVal (first u₁) ≤ loVal (first u₂) := by
        dsimp only [hiVal, loVal]
        refine div_le_div_of_nonneg_right ?_ hmpos.le
        have : (first u₂ : ℝ) + 1 ≤ (first u₁ : ℝ) := by exact_mod_cast hf_lt
        linarith
      linarith
    · have hp₁' : p u₁ = false := (hp₁ _).mp hu₁.1.1
      have hp₂' : p u₂ = false := (hp₁ _).mp hu₂.1.1
      rw [chainIdx_false hp₁', chainIdx_false hp₂'] at hlt
      have hu₁B : u₁ ∈ bucket (first u₁) :=
        List.mem_filter.mpr ⟨hu₁.1.1, decide_eq_true ⟨hu₁, rfl⟩⟩
      have hu₂B : u₂ ∈ bucket (first u₁) :=
        List.mem_filter.mpr ⟨hu₂.1.1, decide_eq_true ⟨hu₂, hf_eq⟩⟩
      have hpos_lt := sublist_idxOf_lt List.filter_sublist hL₁.nodup hu₁B hu₂B hlt
      have hden : (0 : ℝ) < ((bucket (first u₁)).length : ℝ) + 1 := by positivity
      have hgap : 0 < hiVal (first u₁) - loVal (first u₁) := by
        have hmpos : (0 : ℝ) < (mB : ℝ) + 1 := by positivity
        dsimp only [loVal, hiVal]
        rw [← sub_div]
        exact div_pos (by linarith) hmpos
      have hfrac_lt : (((bucket (first u₁)).idxOf u₁ : ℝ) + 1) /
          (((bucket (first u₁)).length : ℝ) + 1) <
          (((bucket (first u₁)).idxOf u₂ : ℝ) + 1) /
          (((bucket (first u₁)).length : ℝ) + 1) :=
        div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hpos_lt) hden
      simp only [xLo, hp₁', hp₂', Bool.false_eq_true, ↓reduceIte]
      rw [hf_eq]
      nlinarith
  have hxLo_adj : ∀ {u v : V}, cliqueLo G L₁ L₂ u → cliqueLo G L₂ L₁ v →
      (G.Adj u v → (1 : ℝ) < xLo u + xLo v) ∧ (¬ G.Adj u v → xLo u + xLo v < 1) := by
    intro u v hu hv
    have hpu : p u = false := (hp₁ _).mp hu.1.1
    have hpv : p v = true := (hp₂ _).mp hv.1.1
    have hv_mem : v ∈ L_Blo := (hmem_LBlo v).mpr hv
    let j : Fin mB := ⟨L_Blo.idxOf v, List.idxOf_lt_length_of_mem hv_mem⟩
    have hj_eq : L_Blo[j.1] = v := List.getElem_idxOf j.2
    have hiff := hfirst_iff hpu j
    rw [hj_eq] at hiff
    obtain ⟨hlo, hhi⟩ := hxLo_KAlo_bounds hu
    have hxv : xLo v = ((j.1 : ℝ) + 1) / ((mB : ℝ) + 1) := by simp [xLo, hpv, j]
    have hmpos : (0 : ℝ) < (mB : ℝ) + 1 := by positivity
    constructor
    · intro hadj
      have hle : first u ≤ j.1 := not_lt.mp fun hlt ↦ (hiff.mpr hlt) hadj
      have hge1 : 1 ≤ loVal (first u) + xLo v := by
        rw [hxv]; dsimp only [loVal]
        rw [← add_div, one_le_div hmpos]
        have : (first u : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
        linarith
      linarith
    · intro hnadj
      have hlt : j.1 < first u := hiff.mp hnadj
      have hle1 : hiVal (first u) + xLo v ≤ 1 := by
        rw [hxv]; dsimp only [hiVal]
        rw [← add_div, div_le_one hmpos]
        have : (j.1 : ℝ) + 1 ≤ (first u : ℝ) := by exact_mod_cast hlt
        linarith
      linarith
  exact ⟨xLo, hxLo_KBlo, hxLo_KAlo, hxLo_KBlo_mono, hxLo_KAlo_mono, hxLo_adj⟩

private lemma cliqueLo_of_not_cliqueHi {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L L' : List V} {u : V} (hK : chainClique G L u) (hn : ¬ cliqueHi G L L' u) :
    cliqueLo G L L' u := by
  refine ⟨hK, ?_⟩
  by_contra h
  push Not at h
  exact hn ⟨hK, h⟩

/-- Step B: Extend low-clique Ferrers weights `xLo` to all clique vertices via Bellman–Ford
potentials on the difference-constraint digraph over high clique vertices. -/
private lemma exists_clique_weights_of_low_weights {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {L₁ L₂ : List V} {p : V → Bool}
    (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hp₁ : ∀ v : V, v ∈ L₁ ↔ p v = false) (hp₂ : ∀ v : V, v ∈ L₂ ↔ p v = true)
    (hno : ¬ ∃ a c b d : V, p a = false ∧ p c = false ∧ p b = true ∧ p d = true ∧
      a ≠ c ∧ b ≠ d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ G.Adj a d ∧ G.Adj b c)
    (xLo : V → ℝ)
    (hxLo_KBlo : ∀ {v : V}, cliqueLo G L₂ L₁ v → 0 < xLo v ∧ xLo v < 1)
    (hxLo_KAlo : ∀ {u : V}, cliqueLo G L₁ L₂ u → 0 < xLo u ∧ xLo u < 1)
    (hxLo_KBlo_mono : ∀ {v₁ v₂ : V}, cliqueLo G L₂ L₁ v₁ → cliqueLo G L₂ L₁ v₂ →
      chainIdx L₁ L₂ p v₁ < chainIdx L₁ L₂ p v₂ → xLo v₁ < xLo v₂)
    (hxLo_KAlo_mono : ∀ {u₁ u₂ : V}, cliqueLo G L₁ L₂ u₁ → cliqueLo G L₁ L₂ u₂ →
      chainIdx L₁ L₂ p u₁ < chainIdx L₁ L₂ p u₂ → xLo u₁ < xLo u₂) :
    ∃ xK : V → ℝ,
      (∀ {v : V}, cliqueHi G L₁ L₂ v ∨ cliqueHi G L₂ L₁ v → 1 < xK v) ∧
      (∀ {v : V}, cliqueLo G L₁ L₂ v ∨ cliqueLo G L₂ L₁ v → xK v = xLo v) ∧
      (∀ {v : V}, chainClique G L₁ v ∨ chainClique G L₂ v → 0 < xK v) ∧
      (∀ {u v : V}, (chainClique G L₁ u ∧ chainClique G L₁ v ∨
        chainClique G L₂ u ∧ chainClique G L₂ v) →
        chainIdx L₁ L₂ p u < chainIdx L₁ L₂ p v → xK u < xK v) ∧
      (∀ {a u v : V}, chainIndep G L₁ a → chainClique G L₁ u → cliqueHi G L₂ L₁ v →
        (¬ G.Adj a v → G.Adj a u → xK v - 1 < xK u) ∧
        (¬ G.Adj a u → G.Adj a v → xK u < xK v - 1)) ∧
      (∀ {b v u : V}, chainIndep G L₂ b → chainClique G L₂ v → cliqueHi G L₁ L₂ u →
        (¬ G.Adj b u → G.Adj b v → xK u - 1 < xK v) ∧
        (¬ G.Adj b v → G.Adj b u → xK v < xK u - 1)) := by
  let _ := Fintype.ofFinite V
  classical
  let HiV := {v : V // cliqueHi G L₁ L₂ v ∨ cliqueHi G L₂ L₁ v}
  let W := Option HiV
  have hIA_p : ∀ {v}, chainIndep G L₁ v → p v = false := fun hv ↦ (hp₁ _).mp hv.1
  have hKA_p : ∀ {v}, chainClique G L₁ v → p v = false := fun hv ↦ (hp₁ _).mp hv.1
  have hIB_p : ∀ {v}, chainIndep G L₂ v → p v = true := fun hv ↦ (hp₂ _).mp hv.1
  have hKB_p : ∀ {v}, chainClique G L₂ v → p v = true := fun hv ↦ (hp₂ _).mp hv.1
  have hHi_K : ∀ u : HiV, chainClique G L₁ u.1 ∨ chainClique G L₂ u.1 :=
    fun u ↦ u.2.imp (fun h ↦ h.1) (fun h ↦ h.1)
  have hHi_KA : ∀ {u : HiV}, p u.1 = false → cliqueHi G L₁ L₂ u.1 := fun {u} hpu ↦
    u.2.resolve_right fun hKB ↦ absurd ((hKB_p hKB.1).symm.trans hpu) (by decide)
  have hHi_KB : ∀ {u : HiV}, p u.1 = true → cliqueHi G L₂ L₁ u.1 := fun {u} hpu ↦
    u.2.resolve_left fun hKA ↦ absurd ((hKA_p hKA.1).symm.trans hpu) (by decide)
  have hHasSep_p : ∀ {side : Bool} {z : V},
      (if side = false then chainIndep G L₁ z else chainIndep G L₂ z) → p z = side := by
    intro side z hz
    cases side with
    | false => exact hIA_p (by simpa using hz)
    | true => exact hIB_p (by simpa using hz)
  have hHasSep_ne_K : ∀ {side : Bool} {z w : V},
      (if side = false then chainIndep G L₁ z else chainIndep G L₂ z) →
      (chainClique G L₁ w ∨ chainClique G L₂ w) → z ≠ w := by
    intro side z w hz hw hEq; subst hEq
    cases side with
    | false =>
      have hI : chainIndep G L₁ z := by simpa using hz
      rcases hw with hK | hK
      · exact not_chainIndep_and_chainClique hI hK
      · exact absurd ((hIA_p hI).symm.trans (hKB_p hK)) (by decide)
    | true =>
      have hI : chainIndep G L₂ z := by simpa using hz
      rcases hw with hK | hK
      · exact absurd ((hIB_p hI).symm.trans (hKA_p hK)) (by decide)
      · exact not_chainIndep_and_chainClique hI hK
  have hHasSep_cancel : ∀ {side : Bool} {x y w : V},
      (chainClique G L₁ x ∨ chainClique G L₂ x) →
      (chainClique G L₁ y ∨ chainClique G L₂ y) →
      (chainClique G L₁ w ∨ chainClique G L₂ w) →
      p x = p w → hasSep G L₁ L₂ side x y → hasSep G L₁ L₂ side y w →
      chainIdx L₁ L₂ p x < chainIdx L₁ L₂ p w := by
    intro side x y w hx hy hw hpxw ⟨z₁, hz₁, hnx, hay⟩ ⟨z₂, hz₂, hny, haw⟩
    have hpz : p z₂ = p z₁ := (hHasSep_p hz₂).trans (hHasSep_p hz₁).symm
    have hlt_z : chainIdx L₁ L₂ p z₂ < chainIdx L₁ L₂ p z₁ :=
      chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂ hpz (hHasSep_ne_K hz₂ hy).symm
        (fun h ↦ hny h.symm) hay.symm
    have hvic_z : G.VicinalLe z₂ z₁ := vicinalLe_of_chainIdx_le hL₁ hL₂ hp₁ hp₂ hpz hlt_z.le
    have hz₁w : G.Adj z₁ w := by
      rcases (vicinalLe_iff.mp hvic_z) w haw with rfl | h
      · exact absurd rfl (hHasSep_ne_K hz₁ hw).symm
      · exact h
    exact chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂ hpxw (hHasSep_ne_K hz₁ hx) hnx hz₁w
  have hHasSep_monoL : ∀ {side : Bool} {u₁ u₂ v : V},
      (chainClique G L₁ u₂ ∨ chainClique G L₂ u₂) → p u₁ = p u₂ →
      chainIdx L₁ L₂ p u₁ ≤ chainIdx L₁ L₂ p u₂ →
      hasSep G L₁ L₂ side u₂ v → hasSep G L₁ L₂ side u₁ v := by
    intro side u₁ u₂ v hu₂ hpu hle ⟨z, hz, hnu₂, hav⟩
    refine ⟨z, hz, fun hnu₁ ↦ hnu₂ ?_, hav⟩
    have hvic := vicinalLe_of_chainIdx_le hL₁ hL₂ hp₁ hp₂ hpu hle
    rcases (vicinalLe_iff.mp hvic) z hnu₁.symm with rfl | h
    · exact absurd rfl (hHasSep_ne_K hz hu₂)
    · exact h.symm
  have hHasSep_monoR : ∀ {side : Bool} {u v₁ v₂ : V},
      (chainClique G L₁ v₂ ∨ chainClique G L₂ v₂) → p v₁ = p v₂ →
      chainIdx L₁ L₂ p v₁ ≤ chainIdx L₁ L₂ p v₂ →
      hasSep G L₁ L₂ side u v₁ → hasSep G L₁ L₂ side u v₂ := by
    intro side u v₁ v₂ hv₂ hpv hle ⟨z, hz, hnu, hav₁⟩
    refine ⟨z, hz, hnu, ?_⟩
    have hvic := vicinalLe_of_chainIdx_le hL₁ hL₂ hp₁ hp₂ hpv hle
    rcases (vicinalLe_iff.mp hvic) z hav₁.symm with rfl | h
    · exact absurd rfl (hHasSep_ne_K hz hv₂)
    · exact h.symm
  let T0Rel (u v : HiV) : Prop := p u.1 = p v.1 ∧ chainIdx L₁ L₂ p u.1 < chainIdx L₁ L₂ p v.1
  let T3Rel (u v : HiV) : Prop := p u.1 ≠ p v.1 ∧ hasSep G L₁ L₂ (p u.1) u.1 v.1
  let T4Rel (u v : HiV) : Prop := p u.1 ≠ p v.1 ∧ hasSep G L₁ L₂ (p v.1) u.1 v.1
  let T1Rel (v : HiV) (w : ℝ) : Prop :=
    w = 1 ∨ ∃ u : V, (if p v.1 = true then cliqueLo G L₁ L₂ u else cliqueLo G L₂ L₁ u) ∧
      w = 1 + xLo u ∧ hasSep G L₁ L₂ (!p v.1) u v.1
  let T2Rel (v : HiV) (w : ℝ) : Prop :=
    ∃ u : V, (if p v.1 = true then cliqueLo G L₁ L₂ u else cliqueLo G L₂ L₁ u) ∧
      w = -(1 + xLo u) ∧ hasSep G L₁ L₂ (!p v.1) v.1 u
  have hT0_trans : ∀ {a b c : HiV}, T0Rel a b → T0Rel b c → T0Rel a c :=
    fun h1 h2 ↦ ⟨h1.1.trans h2.1, lt_trans h1.2 h2.2⟩
  have hT0_T3 : ∀ {a b c : HiV}, T0Rel a b → T3Rel b c → T3Rel a c := fun {_ b _} h0 h3 ↦
    ⟨by rw [h0.1]; exact h3.1, by rw [h0.1]; exact hHasSep_monoL (hHi_K b) h0.1 h0.2.le h3.2⟩
  have hT3_T0 : ∀ {a b c : HiV}, T3Rel a b → T0Rel b c → T3Rel a c := fun {_ _ c} h3 h0 ↦
    ⟨by rw [← h0.1]; exact h3.1, hHasSep_monoR (hHi_K c) h0.1 h0.2.le h3.2⟩
  have hT0_T4 : ∀ {a b c : HiV}, T0Rel a b → T4Rel b c → T4Rel a c := fun {_ b _} h0 h4 ↦
    ⟨by rw [h0.1]; exact h4.1, hHasSep_monoL (hHi_K b) h0.1 h0.2.le h4.2⟩
  have hT4_T0 : ∀ {a b c : HiV}, T4Rel a b → T0Rel b c → T4Rel a c := fun {_ _ c} h4 h0 ↦
    ⟨by rw [← h0.1]; exact h4.1, by rw [← h0.1]; exact hHasSep_monoR (hHi_K c) h0.1 h0.2.le h4.2⟩
  have hT3_T4 : ∀ {a b c : HiV}, T3Rel a b → T4Rel b c → T0Rel a c := by
    intro a b c h3 h4
    have hpac : p a.1 = p c.1 := bool_eq_of_ne_of_ne h3.1 h4.1
    have h4' := h4.2
    rw [← hpac] at h4'
    exact ⟨hpac, hHasSep_cancel (hHi_K a) (hHi_K b) (hHi_K c) hpac h3.2 h4'⟩
  have hT4_T3 : ∀ {a b c : HiV}, T4Rel a b → T3Rel b c → T0Rel a c := by
    intro a b c h4 h3
    have hpac : p a.1 = p c.1 := bool_eq_of_ne_of_ne h4.1 h3.1
    exact ⟨hpac, hHasSep_cancel (hHi_K a) (hHi_K b) (hHi_K c) hpac h4.2 h3.2⟩
  have hT3_T3 : ∀ {a b c : HiV}, T3Rel a b → T3Rel b c → T0Rel a c := by
    intro a b c ⟨h1ne, z₁, hz₁, hna₁, hab₁⟩ ⟨h2ne, z₂, hz₂, hnb₂, hbc₂⟩
    have hpac : p a.1 = p c.1 := bool_eq_of_ne_of_ne h1ne h2ne
    refine ⟨hpac, ?_⟩
    by_contra hle
    push Not at hle
    have hvic := vicinalLe_of_chainIdx_le hL₁ hL₂ hp₁ hp₂ hpac.symm hle
    have hza : G.Adj z₂ a.1 := by
      rcases (vicinalLe_iff.mp hvic) z₂ hbc₂.symm with rfl | h
      · exact absurd rfl (hHasSep_ne_K hz₂ (hHi_K a))
      · exact h.symm
    cases hpa : p a.1 with
    | false =>
      have hpb : p b.1 = true := by
        cases h : p b.1 with
        | false => exact absurd (hpa.trans h.symm) h1ne
        | true => rfl
      have hz₁' : chainIndep G L₁ z₁ := by simpa [hpa] using hz₁
      have hz₂' : chainIndep G L₂ z₂ := by simpa [hpb] using hz₂
      exact hno ⟨z₁, a.1, z₂, b.1, hIA_p hz₁', hpa, hIB_p hz₂', hpb,
        hHasSep_ne_K hz₁ (hHi_K a), hHasSep_ne_K hz₂ (hHi_K b),
        hna₁, hnb₂, hab₁, hza⟩
    | true =>
      have hpb : p b.1 = false := by
        cases h : p b.1 with
        | false => rfl
        | true => exact absurd (hpa.trans h.symm) h1ne
      have hz₁' : chainIndep G L₂ z₁ := by simpa [hpa] using hz₁
      have hz₂' : chainIndep G L₁ z₂ := by simpa [hpb] using hz₂
      exact hno ⟨z₂, b.1, z₁, a.1, hIA_p hz₂', hpb, hIB_p hz₁', hpa,
        hHasSep_ne_K hz₂ (hHi_K b), hHasSep_ne_K hz₁ (hHi_K a),
        hnb₂, hna₁, hza, hab₁⟩
  have hT3Walk_samePart : ∀ {k : ℕ} {u v : HiV},
      HomWalk T3Rel u v k → p u.1 = p v.1 → chainIdx L₁ L₂ p u.1 < chainIdx L₁ L₂ p v.1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u v hW hp
      cases hW with
      | single h3 => exact absurd hp h3.1
      | cons h1 rest =>
        cases rest with
        | single h2 => exact (hT3_T3 h1 h2).2
        | cons h2 rest' =>
          have h0 := hT3_T3 h1 h2
          exact lt_trans h0.2 (ih _ (by omega) rest' (h0.1.symm.trans hp))
  have hT3_T2_false : ∀ {a b : HiV} {w : ℝ}, T3Rel a b → T2Rel b w → False := by
    intro a b w ⟨hne, hsep1⟩ ⟨u, huLo, _, hsep2⟩
    have hpab : p a.1 = !p b.1 := bool_eq_not_of_ne hne
    cases hpb : p b.1 with
    | true =>
      have hpa : p a.1 = false := by rw [hpab, hpb]; rfl
      have huA : cliqueLo G L₁ L₂ u := by simpa [hpb] using huLo
      have haA : cliqueHi G L₁ L₂ a.1 := hHi_KA hpa
      have hlt1 : chainIdx L₁ L₂ p a.1 < chainIdx L₁ L₂ p u :=
        hHasSep_cancel (hHi_K a) (hHi_K b) (Or.inl huA.1)
          (hpa.trans (hKA_p huA.1).symm)
          (by simpa [hpa] using hsep1) (by simpa [hpb] using hsep2)
      have hlt2 := cliqueLo_lt_cliqueHi_A hL₁ hL₂ hp₁ hp₂ huA haA
      omega
    | false =>
      have hpa : p a.1 = true := by rw [hpab, hpb]; rfl
      have huB : cliqueLo G L₂ L₁ u := by simpa [hpb] using huLo
      have haB : cliqueHi G L₂ L₁ a.1 := hHi_KB hpa
      have hlt1 : chainIdx L₁ L₂ p a.1 < chainIdx L₁ L₂ p u :=
        hHasSep_cancel (hHi_K a) (hHi_K b) (Or.inr huB.1)
          (hpa.trans (hKB_p huB.1).symm)
          (by simpa [hpa] using hsep1) (by simpa [hpb] using hsep2)
      have hlt2 := cliqueLo_lt_cliqueHi_B hL₁ hL₂ hp₁ hp₂ huB haB
      omega
  -- Build the finite edge list E of D
  let hiList : List HiV := (Finset.univ : Finset HiV).toList
  let vList : List V := (Finset.univ : Finset V).toList
  let E0 : List (W × W × ℝ) :=
    hiList.flatMap fun u ↦ (hiList.filter fun v ↦ decide (T0Rel u v)).map
      fun v ↦ (some u, some v, (0 : ℝ))
  let E1a : List (W × W × ℝ) := hiList.map fun v ↦ (none, some v, (1 : ℝ))
  let E1b : List (W × W × ℝ) :=
    hiList.flatMap fun v ↦
      (vList.filter fun u ↦
        decide ((if p v.1 = true then cliqueLo G L₁ L₂ u else cliqueLo G L₂ L₁ u) ∧
          hasSep G L₁ L₂ (!p v.1) u v.1)).map fun u ↦ (none, some v, 1 + xLo u)
  let E2 : List (W × W × ℝ) :=
    hiList.flatMap fun v ↦
      (vList.filter fun u ↦
        decide ((if p v.1 = true then cliqueLo G L₁ L₂ u else cliqueLo G L₂ L₁ u) ∧
          hasSep G L₁ L₂ (!p v.1) v.1 u)).map fun u ↦ (some v, none, -(1 + xLo u))
  let E3 : List (W × W × ℝ) :=
    hiList.flatMap fun u ↦ (hiList.filter fun v ↦ decide (T3Rel u v)).map
      fun v ↦ (some u, some v, (1 : ℝ))
  let E4 : List (W × W × ℝ) :=
    hiList.flatMap fun u ↦ (hiList.filter fun v ↦ decide (T4Rel u v)).map
      fun v ↦ (some u, some v, (-1 : ℝ))
  let E : List (W × W × ℝ) := E0 ++ E1a ++ E1b ++ E2 ++ E3 ++ E4
  have hE0_mem : ∀ u v : HiV, T0Rel u v → (some u, some v, (0 : ℝ)) ∈ E := fun u v h ↦ by
    have hm : (some u, some v, (0 : ℝ)) ∈ E0 := by
      simp only [E0, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨u, Finset.mem_toList.mpr (Finset.mem_univ _), v,
        ⟨Finset.mem_toList.mpr (Finset.mem_univ _), h⟩, rfl⟩
    simp only [E, List.mem_append, hm, true_or]
  have hE1a_mem : ∀ v : HiV, (none, some v, (1 : ℝ)) ∈ E := fun v ↦ by
    have hm : (none, some v, (1 : ℝ)) ∈ E1a := by
      simp only [E1a, List.mem_map]
      exact ⟨v, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    simp only [E, List.mem_append, hm, true_or, or_true]
  have hE1b_mem : ∀ (v : HiV) (u : V),
      (if p v.1 = true then cliqueLo G L₁ L₂ u else cliqueLo G L₂ L₁ u) →
      hasSep G L₁ L₂ (!p v.1) u v.1 → (none, some v, 1 + xLo u) ∈ E := fun v u hlo hsep ↦ by
    have hm : (none, some v, 1 + xLo u) ∈ E1b := by
      simp only [E1b, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), u,
        ⟨Finset.mem_toList.mpr (Finset.mem_univ u), hlo, hsep⟩, rfl⟩
    simp only [E, List.mem_append, hm, true_or, or_true]
  have hE2_mem : ∀ (v : HiV) (u : V),
      (if p v.1 = true then cliqueLo G L₁ L₂ u else cliqueLo G L₂ L₁ u) →
      hasSep G L₁ L₂ (!p v.1) v.1 u → (some v, none, -(1 + xLo u)) ∈ E := fun v u hlo hsep ↦ by
    have hm : (some v, none, -(1 + xLo u)) ∈ E2 := by
      simp only [E2, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), u,
        ⟨Finset.mem_toList.mpr (Finset.mem_univ u), hlo, hsep⟩, rfl⟩
    simp only [E, List.mem_append, hm, true_or, or_true]
  have hE3_mem : ∀ u v : HiV, T3Rel u v → (some u, some v, (1 : ℝ)) ∈ E := fun u v h ↦ by
    have hm : (some u, some v, (1 : ℝ)) ∈ E3 := by
      simp only [E3, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨u, Finset.mem_toList.mpr (Finset.mem_univ _), v,
        ⟨Finset.mem_toList.mpr (Finset.mem_univ _), h⟩, rfl⟩
    simp only [E, List.mem_append, hm, true_or, or_true]
  have hE4_mem : ∀ u v : HiV, T4Rel u v → (some u, some v, (-1 : ℝ)) ∈ E := fun u v h ↦ by
    have hm : (some u, some v, (-1 : ℝ)) ∈ E4 := by
      simp only [E4, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨u, Finset.mem_toList.mpr (Finset.mem_univ _), v,
        ⟨Finset.mem_toList.mpr (Finset.mem_univ _), h⟩, rfl⟩
    simp only [E, List.mem_append, hm, or_true]
  have hE_classify : ∀ e ∈ E,
      (∃ v : HiV, e.1 = none ∧ e.2.1 = some v ∧ T1Rel v e.2.2) ∨
      (∃ v : HiV, e.1 = some v ∧ e.2.1 = none ∧ T2Rel v e.2.2) ∨
      (∃ u v : HiV, e.1 = some u ∧ e.2.1 = some v ∧
        ((T0Rel u v ∧ e.2.2 = 0) ∨ (T3Rel u v ∧ e.2.2 = 1) ∨ (T4Rel u v ∧ e.2.2 = -1))) := by
    intro e he
    simp only [E, List.mem_append] at he
    rcases he with (((((h | h) | h) | h) | h) | h)
    · simp only [E0, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      rcases h with ⟨u, _, v, ⟨_, h0⟩, rfl⟩
      exact Or.inr (Or.inr ⟨u, v, rfl, rfl, Or.inl ⟨h0, rfl⟩⟩)
    · simp only [E1a, List.mem_map] at h
      rcases h with ⟨v, _, rfl⟩
      exact Or.inl ⟨v, rfl, rfl, Or.inl rfl⟩
    · simp only [E1b, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      rcases h with ⟨v, _, u, ⟨_, hlo, hsep⟩, rfl⟩
      exact Or.inl ⟨v, rfl, rfl, Or.inr ⟨u, hlo, rfl, hsep⟩⟩
    · simp only [E2, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      rcases h with ⟨v, _, u, ⟨_, hlo, hsep⟩, rfl⟩
      exact Or.inr (Or.inl ⟨v, rfl, rfl, u, hlo, rfl, hsep⟩)
    · simp only [E3, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      rcases h with ⟨u, _, v, ⟨_, h3⟩, rfl⟩
      exact Or.inr (Or.inr ⟨u, v, rfl, rfl, Or.inr (Or.inl ⟨h3, rfl⟩)⟩)
    · simp only [E4, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      rcases h with ⟨u, _, v, ⟨_, h4⟩, rfl⟩
      exact Or.inr (Or.inr ⟨u, v, rfl, rfl, Or.inr (Or.inr ⟨h4, rfl⟩)⟩)
  -- Interior walk reduction theorem
  have hInterior : ∀ (l : List (W × W × ℝ)) (u v : HiV),
      IsDirectedWalk E (some u) (some v) l →
      (∀ k, k ≤ l.length → directedWalkVertex (some u) l k ≠ none) →
      (l = [] ∧ u = v ∧ directedWalkWeight l = 0) ∨
      (T0Rel u v ∧ directedWalkWeight l = 0) ∨
      (∃ k, HomWalk T3Rel u v k ∧ directedWalkWeight l = (k : ℝ)) ∨
      (∃ k, HomWalk T4Rel u v k ∧ directedWalkWeight l = -(k : ℝ)) := by
    intro l
    induction l with
    | nil =>
      intro u v hW _
      rw [isDirectedWalk_nil] at hW
      exact Or.inl ⟨rfl, Option.some.inj hW, directedWalkWeight_nil⟩
    | cons e es ih =>
      intro u v hW hnoNone
      rcases isDirectedWalk_cons.mp hW with ⟨heE, he1, htail⟩
      have hmid_ne : e.2.1 ≠ none := by
        have h1 := hnoNone 1 (by simp)
        simpa using h1
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hmid_ne
      rw [hm] at htail
      have htail_noNone : ∀ k, k ≤ es.length → directedWalkVertex (some m) es k ≠ none := by
        intro k hk
        have h1 := hnoNone (k + 1) (by simpa using Nat.succ_le_succ hk)
        simpa [hm] using h1
      have hEdge :
          (T0Rel u m ∧ e.2.2 = 0) ∨ (T3Rel u m ∧ e.2.2 = 1) ∨ (T4Rel u m ∧ e.2.2 = -1) := by
        rcases hE_classify e heE with ⟨_, h1, _⟩ | ⟨_, _, h2, _⟩ | ⟨u', m', hu', hm', hcase⟩
        · rw [he1] at h1; cases h1
        · rw [hm] at h2; cases h2
        · rw [he1] at hu'; rw [hm] at hm'
          cases Option.some.inj hu'; cases Option.some.inj hm'
          exact hcase
      have hIH := ih m v htail htail_noNone
      rw [directedWalkWeight_cons]
      rcases hEdge with ⟨h0, hw⟩ | ⟨h3, hw⟩ | ⟨h4, hw⟩
      · rcases hIH with ⟨_, rfl, hwt⟩ | ⟨h0', hwt⟩ | ⟨k, hW3, hwt⟩ | ⟨k, hW4, hwt⟩
        · exact Or.inr (Or.inl ⟨h0, by linarith⟩)
        · exact Or.inr (Or.inl ⟨hT0_trans h0 h0', by linarith⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨k,
            hW3.absorbLeft (fun a b c h1 h2 ↦ @hT0_T3 a b c h1 h2) h0, by linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨k,
            hW4.absorbLeft (fun a b c h1 h2 ↦ @hT0_T4 a b c h1 h2) h0, by linarith⟩))
      · rcases hIH with ⟨_, rfl, hwt⟩ | ⟨h0', hwt⟩ | ⟨k, hW3, hwt⟩ | ⟨k, hW4, hwt⟩
        · exact Or.inr (Or.inr (Or.inl ⟨1, .single h3, by push_cast; linarith⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨1, .single (hT3_T0 h3 h0'), by push_cast; linarith⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨k + 1, .cons h3 hW3, by push_cast; linarith⟩))
        · cases hW4 with
          | single h4' =>
            exact Or.inr (Or.inl ⟨hT3_T4 h3 h4', by push_cast at hwt; linarith⟩)
          | cons h4' rest =>
            rename_i k'
            have h0' := hT3_T4 h3 h4'
            exact Or.inr (Or.inr (Or.inr ⟨k',
              rest.absorbLeft (fun a b c h1 h2 ↦ @hT0_T4 a b c h1 h2) h0',
              by push_cast at hwt; linarith⟩))
      · rcases hIH with ⟨_, rfl, hwt⟩ | ⟨h0', hwt⟩ | ⟨k, hW3, hwt⟩ | ⟨k, hW4, hwt⟩
        · exact Or.inr (Or.inr (Or.inr ⟨1, .single h4, by push_cast; linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨1, .single (hT4_T0 h4 h0'), by push_cast; linarith⟩))
        · cases hW3 with
          | single h3' =>
            exact Or.inr (Or.inl ⟨hT4_T3 h4 h3', by push_cast at hwt; linarith⟩)
          | cons h3' rest =>
            rename_i k'
            have h0' := hT4_T3 h4 h3'
            exact Or.inr (Or.inr (Or.inl ⟨k',
              rest.absorbLeft (fun a b c h1 h2 ↦ @hT0_T3 a b c h1 h2) h0',
              by push_cast at hwt; linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨k + 1, .cons h4 hW4, by push_cast; linarith⟩))
  -- Minimal none-to-none excursion has negative weight
  have hExcursion_neg : ∀ (l : List (W × W × ℝ)),
      l ≠ [] → IsDirectedWalk E none none l →
      (∀ k, 0 < k → k < l.length → directedWalkVertex none l k ≠ none) →
      directedWalkWeight l < 0 := by
    intro l hne hW hmin
    cases l with
    | nil => exact absurd rfl hne
    | cons e₁ rest =>
      rcases isDirectedWalk_cons.mp hW with ⟨he₁E, he₁s, hrest⟩
      have h1 : ∃ z₀ : HiV, e₁.2.1 = some z₀ ∧ T1Rel z₀ e₁.2.2 := by
        rcases hE_classify e₁ he₁E with ⟨z₀, _, h2, hT1⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩
        · exact ⟨z₀, h2, hT1⟩
        · rw [he₁s] at h1; cases h1
        · rw [he₁s] at h1; cases h1
      obtain ⟨z₀, hz₀, hT1⟩ := h1
      rw [hz₀] at hrest
      have hrest_ne : rest ≠ [] := by
        intro hnil; subst hnil; rw [isDirectedWalk_nil] at hrest; cases hrest
      let P : List (W × W × ℝ) := rest.dropLast
      let e₂ : W × W × ℝ := rest.getLast hrest_ne
      have hPeq : rest = P ++ [e₂] := (List.dropLast_append_getLast hrest_ne).symm
      rw [hPeq] at hrest
      have hP_len : P.length ≤ (P ++ [e₂]).length := by simp
      obtain ⟨hPwalk, he₂walk⟩ := isDirectedWalk_take_drop hrest P.length hP_len
      rw [List.take_left] at hPwalk
      rw [List.drop_left] at he₂walk
      rcases isDirectedWalk_cons.mp he₂walk with ⟨he₂E, he₂s, he₂t⟩
      rw [isDirectedWalk_nil] at he₂t
      have h2 : ∃ zᵣ : HiV, e₂.1 = some zᵣ ∧ T2Rel zᵣ e₂.2.2 := by
        rcases hE_classify e₂ he₂E with ⟨_, _, h2, _⟩ | ⟨zᵣ, h1, _, hT2⟩ | ⟨_, _, _, h2, _⟩
        · rw [he₂t] at h2; cases h2
        · exact ⟨zᵣ, h1, hT2⟩
        · rw [he₂t] at h2; cases h2
      obtain ⟨zᵣ, hzᵣ, hT2⟩ := h2
      have hPv : directedWalkVertex (some z₀) (P ++ [e₂]) P.length = some zᵣ := by
        rw [← he₂s, hzᵣ]
      rw [hPv] at hPwalk
      have hP_noNone : ∀ k, k ≤ P.length → directedWalkVertex (some z₀) P k ≠ none := by
        intro k hk
        have hstep : directedWalkVertex none (e₁ :: (P ++ [e₂])) (k + 1) =
            directedWalkVertex (some z₀) P k := by
          simp only [directedWalkVertex_cons_succ, hz₀]
          have haux : ∀ (s : W) (Q : List (W × W × ℝ)) (j : ℕ), j ≤ Q.length →
              directedWalkVertex s (Q ++ [e₂]) j = directedWalkVertex s Q j := by
            intro s Q
            induction Q generalizing s with
            | nil =>
              intro j hj
              obtain rfl : j = 0 := by simpa using hj
              simp
            | cons x xs ih =>
              intro j hj
              cases j with
              | zero => simp
              | succ j' => simpa using ih x.2.1 j' (by simpa using hj)
          exact haux (some z₀) P k hk
        rw [← hstep, ← hPeq]
        exact hmin (k + 1) (by omega) (by rw [hPeq]; simp; omega)
      have hT1_lt2 : e₁.2.2 < 2 := by
        rcases hT1 with h1' | ⟨u₁, hu₁, hw₁, _⟩
        · linarith
        · cases hpz : p z₀.1 with
          | true =>
            have huA : cliqueLo G L₁ L₂ u₁ := by simpa [hpz] using hu₁
            linarith [(hxLo_KAlo huA).2]
          | false =>
            have huB : cliqueLo G L₂ L₁ u₁ := by simpa [hpz] using hu₁
            linarith [(hxLo_KBlo huB).2]
      have hT2_lt_neg1 : e₂.2.2 < -1 := by
        obtain ⟨u₂, hu₂, hw₂, _⟩ := hT2
        cases hpz : p zᵣ.1 with
        | true =>
          have huA : cliqueLo G L₁ L₂ u₂ := by simpa [hpz] using hu₂
          linarith [(hxLo_KAlo huA).1]
        | false =>
          have huB : cliqueLo G L₂ L₁ u₂ := by simpa [hpz] using hu₂
          linarith [(hxLo_KBlo huB).1]
      have hW_eq : directedWalkWeight (e₁ :: rest) =
          e₁.2.2 + directedWalkWeight P + e₂.2.2 := by
        rw [hPeq, directedWalkWeight_cons, directedWalkWeight_append, directedWalkWeight_cons,
          directedWalkWeight_nil]
        ring
      rw [hW_eq]
      have hSameOrder :
          p z₀.1 = p zᵣ.1 → chainIdx L₁ L₂ p z₀.1 ≤ chainIdx L₁ L₂ p zᵣ.1 →
            e₁.2.2 + e₂.2.2 < 0 := by
        intro hpEq hidxLe
        obtain ⟨u₂, hu₂, hw₂, hsep₂⟩ := hT2
        rcases hT1 with hw₁ | ⟨u₁, hu₁, hw₁, hsep₁⟩
        · linarith
        · have hsep₁' : hasSep G L₁ L₂ (!p zᵣ.1) u₁ zᵣ.1 := by
            rw [← hpEq]
            exact hHasSep_monoR (hHi_K zᵣ) hpEq hidxLe hsep₁
          cases hpz : p zᵣ.1 with
          | true =>
            have hpz0 : p z₀.1 = true := hpEq.trans hpz
            have hu₁A : cliqueLo G L₁ L₂ u₁ := by simpa [hpz0] using hu₁
            have hu₂A : cliqueLo G L₁ L₂ u₂ := by simpa [hpz] using hu₂
            have hlt : chainIdx L₁ L₂ p u₁ < chainIdx L₁ L₂ p u₂ :=
              hHasSep_cancel (Or.inl hu₁A.1) (hHi_K zᵣ) (Or.inl hu₂A.1)
                ((hKA_p hu₁A.1).trans (hKA_p hu₂A.1).symm)
                (by simpa [hpz] using hsep₁') (by simpa [hpz] using hsep₂)
            have hxlt := hxLo_KAlo_mono hu₁A hu₂A hlt
            linarith
          | false =>
            have hpz0 : p z₀.1 = false := hpEq.trans hpz
            have hu₁B : cliqueLo G L₂ L₁ u₁ := by simpa [hpz0] using hu₁
            have hu₂B : cliqueLo G L₂ L₁ u₂ := by simpa [hpz] using hu₂
            have hlt : chainIdx L₁ L₂ p u₁ < chainIdx L₁ L₂ p u₂ :=
              hHasSep_cancel (Or.inr hu₁B.1) (hHi_K zᵣ) (Or.inr hu₂B.1)
                ((hKB_p hu₁B.1).trans (hKB_p hu₂B.1).symm)
                (by simpa [hpz] using hsep₁') (by simpa [hpz] using hsep₂)
            have hxlt := hxLo_KBlo_mono hu₁B hu₂B hlt
            linarith
      rcases hInterior P z₀ zᵣ hPwalk hP_noNone with
        ⟨_, hEqz, hPw⟩ | ⟨h0, hPw⟩ | ⟨_, hW3, _⟩ | ⟨k, hW4, hPw⟩
      · subst hEqz; linarith [hSameOrder rfl le_rfl]
      · linarith [hSameOrder h0.1 h0.2.le]
      · obtain ⟨z', hlast⟩ := hW3.lastEdge
        exact absurd hT2 (fun h ↦ hT3_T2_false hlast h)
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hW4.pos
        linarith
  -- All nonempty closed walks in E have strictly negative weight
  have hAllNeg : ∀ (m : ℕ) (v : W) (l : List (W × W × ℝ)),
      l.length = m → l ≠ [] → IsDirectedWalk E v v l → directedWalkWeight l < 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hNoneNeg : ∀ (l : List (W × W × ℝ)),
          l.length = m → l ≠ [] → IsDirectedWalk E none none l → directedWalkWeight l < 0 := by
        intro l hlen hne hW
        by_cases hmid : ∃ k, 0 < k ∧ k < l.length ∧ directedWalkVertex none l k = none
        · obtain ⟨k, hk0, hkl, hvk⟩ := hmid
          obtain ⟨h1, h2⟩ := isDirectedWalk_take_drop hW k hkl.le
          rw [hvk] at h1 h2
          have hw1 := ih (l.take k).length (by simp; omega) none (l.take k) rfl
            (List.ne_nil_of_length_pos (by simp; omega)) h1
          have hw2 := ih (l.drop k).length (by simp; omega) none (l.drop k) rfl
            (List.ne_nil_of_length_pos (by simp; omega)) h2
          have hcat : directedWalkWeight l =
              directedWalkWeight (l.take k) + directedWalkWeight (l.drop k) := by
            conv_lhs => rw [← List.take_append_drop k l]
            exact directedWalkWeight_append ..
          linarith
        · push Not at hmid
          exact hExcursion_neg l hne hW hmid
      intro v l hlen hne hW
      cases v with
      | none => exact hNoneNeg l hlen hne hW
      | some u =>
        by_cases hvis : ∃ k, k ≤ l.length ∧ directedWalkVertex (some u) l k = none
        · obtain ⟨k, hkl, hvk⟩ := hvis
          obtain ⟨h1, h2⟩ := isDirectedWalk_take_drop hW k hkl
          rw [hvk] at h1 h2
          let lRot := l.drop k ++ l.take k
          have hRotLen : lRot.length = m := by
            simp only [lRot, List.length_append, List.length_drop, List.length_take]; omega
          have hRotNe : lRot ≠ [] := List.ne_nil_of_length_pos (by
            have : 0 < l.length := List.length_pos_of_ne_nil hne; omega)
          have hRotWeight : directedWalkWeight lRot = directedWalkWeight l := by
            dsimp only [lRot]; rw [directedWalkWeight_append]
            conv_rhs => rw [← List.take_append_drop k l, directedWalkWeight_append]
            ring
          rw [← hRotWeight]
          exact hNoneNeg lRot hRotLen hRotNe (isDirectedWalk_append h2 h1)
        · push Not at hvis
          rcases hInterior l u u hW hvis with
            ⟨hnil, _, _⟩ | ⟨h0, _⟩ | ⟨_, hW3, _⟩ | ⟨k, hW4, hwt⟩
          · exact absurd hnil hne
          · exact absurd h0.2 (Nat.lt_irrefl _)
          · exact absurd (hT3Walk_samePart hW3 rfl) (Nat.lt_irrefl _)
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hW4.pos
            linarith
  obtain ⟨pot, hpot⟩ := exists_strict_potential_of_neg_cycles E fun v l hne hW ↦
    hAllNeg l.length v l rfl hne hW
  let xK (v : V) : ℝ :=
    if h : cliqueHi G L₁ L₂ v ∨ cliqueHi G L₂ L₁ v then pot (some ⟨v, h⟩) - pot none else xLo v
  have hxK_hi_gt1 : ∀ {v : V}, cliqueHi G L₁ L₂ v ∨ cliqueHi G L₂ L₁ v → 1 < xK v := by
    intro v hv
    have := hpot _ (hE1a_mem ⟨v, hv⟩)
    simpa [xK, hv] using this
  have hxK_lo_eq : ∀ {v : V}, cliqueLo G L₁ L₂ v ∨ cliqueLo G L₂ L₁ v → xK v = xLo v := by
    intro v hv
    have hnot : ¬ (cliqueHi G L₁ L₂ v ∨ cliqueHi G L₂ L₁ v) := by
      rintro (hhi | hhi)
      · rcases hv with ⟨_, w, hKw, hna⟩ | ⟨hKB, _⟩
        · exact hna (hhi.2 w hKw)
        · exact absurd ((hKA_p hhi.1).symm.trans (hKB_p hKB)) (by decide)
      · rcases hv with ⟨hKA, _⟩ | ⟨_, w, hKw, hna⟩
        · exact absurd ((hKB_p hhi.1).symm.trans (hKA_p hKA)) (by decide)
        · exact hna (hhi.2 w hKw)
    simp [xK, hnot]
  have hxK_pos : ∀ {v : V}, chainClique G L₁ v ∨ chainClique G L₂ v → 0 < xK v := by
    intro v hv
    by_cases hhi : cliqueHi G L₁ L₂ v ∨ cliqueHi G L₂ L₁ v
    · linarith [hxK_hi_gt1 hhi]
    · rcases hv with hKA | hKB
      · have hlo := cliqueLo_of_not_cliqueHi hKA (fun h ↦ hhi (Or.inl h))
        rw [hxK_lo_eq (Or.inl hlo)]; exact (hxLo_KAlo hlo).1
      · have hlo := cliqueLo_of_not_cliqueHi hKB (fun h ↦ hhi (Or.inr h))
        rw [hxK_lo_eq (Or.inr hlo)]; exact (hxLo_KBlo hlo).1
  have hxK_mono : ∀ {u v : V},
      (chainClique G L₁ u ∧ chainClique G L₁ v ∨ chainClique G L₂ u ∧ chainClique G L₂ v) →
      chainIdx L₁ L₂ p u < chainIdx L₁ L₂ p v → xK u < xK v := by
    intro u v hpart hlt
    rcases hpart with ⟨hKu, hKv⟩ | ⟨hKu, hKv⟩
    · by_cases hu : cliqueHi G L₁ L₂ u <;> by_cases hv : cliqueHi G L₁ L₂ v
      · have := hpot _ (hE0_mem ⟨u, Or.inl hu⟩ ⟨v, Or.inl hv⟩
          ⟨(hKA_p hKu).trans (hKA_p hKv).symm, hlt⟩)
        simp only [xK, Or.inl hu, Or.inl hv, ↓reduceDIte]; linarith
      · exact absurd (lt_trans hlt
          (cliqueLo_lt_cliqueHi_A hL₁ hL₂ hp₁ hp₂ (cliqueLo_of_not_cliqueHi hKv hv) hu))
          (Nat.lt_irrefl _)
      · have hu_lo := cliqueLo_of_not_cliqueHi hKu hu
        rw [hxK_lo_eq (Or.inl hu_lo)]; linarith [(hxLo_KAlo hu_lo).2, hxK_hi_gt1 (Or.inl hv)]
      · have hu_lo := cliqueLo_of_not_cliqueHi hKu hu
        have hv_lo := cliqueLo_of_not_cliqueHi hKv hv
        rw [hxK_lo_eq (Or.inl hu_lo), hxK_lo_eq (Or.inl hv_lo)]
        exact hxLo_KAlo_mono hu_lo hv_lo hlt
    · by_cases hu : cliqueHi G L₂ L₁ u <;> by_cases hv : cliqueHi G L₂ L₁ v
      · have := hpot _ (hE0_mem ⟨u, Or.inr hu⟩ ⟨v, Or.inr hv⟩
          ⟨(hKB_p hKu).trans (hKB_p hKv).symm, hlt⟩)
        simp only [xK, Or.inr hu, Or.inr hv, ↓reduceDIte]; linarith
      · exact absurd (lt_trans hlt
          (cliqueLo_lt_cliqueHi_B hL₁ hL₂ hp₁ hp₂ (cliqueLo_of_not_cliqueHi hKv hv) hu))
          (Nat.lt_irrefl _)
      · have hu_lo := cliqueLo_of_not_cliqueHi hKu hu
        rw [hxK_lo_eq (Or.inr hu_lo)]; linarith [(hxLo_KBlo hu_lo).2, hxK_hi_gt1 (Or.inr hv)]
      · have hu_lo := cliqueLo_of_not_cliqueHi hKu hu
        have hv_lo := cliqueLo_of_not_cliqueHi hKv hv
        rw [hxK_lo_eq (Or.inr hu_lo), hxK_lo_eq (Or.inr hv_lo)]
        exact hxLo_KBlo_mono hu_lo hv_lo hlt
  have hsepA : ∀ {a u v : V}, chainIndep G L₁ a → chainClique G L₁ u → cliqueHi G L₂ L₁ v →
      (¬ G.Adj a v → G.Adj a u → xK v - 1 < xK u) ∧
      (¬ G.Adj a u → G.Adj a v → xK u < xK v - 1) := by
    intro a u v ha hKu hKv; constructor
    · intro hnav hau
      by_cases huhi : cliqueHi G L₁ L₂ u
      · have h4 : T4Rel ⟨v, Or.inr hKv⟩ ⟨u, Or.inl huhi⟩ :=
          ⟨by rw [hKB_p hKv.1, hKA_p hKu]; decide, by
            rw [hKA_p hKu]; exact ⟨a, by simpa using ha, hnav, hau⟩⟩
        have := hpot _ (hE4_mem _ _ h4)
        simp only [xK, Or.inr hKv, Or.inl huhi, ↓reduceDIte]; linarith
      · have hulo := cliqueLo_of_not_cliqueHi hKu huhi
        have h2 := hpot _ (hE2_mem ⟨v, Or.inr hKv⟩ u
          (by simpa [hKB_p hKv.1] using hulo) (by simpa [hKB_p hKv.1] using ⟨a, ha, hnav, hau⟩))
        rw [hxK_lo_eq (Or.inl hulo)]; simp only [xK, Or.inr hKv, ↓reduceDIte]; linarith
    · intro hnau hav
      by_cases huhi : cliqueHi G L₁ L₂ u
      · have h3 : T3Rel ⟨u, Or.inl huhi⟩ ⟨v, Or.inr hKv⟩ :=
          ⟨by rw [hKA_p hKu, hKB_p hKv.1]; decide, by
            rw [hKA_p hKu]; exact ⟨a, by simpa using ha, hnau, hav⟩⟩
        have := hpot _ (hE3_mem _ _ h3)
        simp only [xK, Or.inl huhi, Or.inr hKv, ↓reduceDIte]; linarith
      · have hulo := cliqueLo_of_not_cliqueHi hKu huhi
        have h1 := hpot _ (hE1b_mem ⟨v, Or.inr hKv⟩ u
          (by simpa [hKB_p hKv.1] using hulo) (by simpa [hKB_p hKv.1] using ⟨a, ha, hnau, hav⟩))
        rw [hxK_lo_eq (Or.inl hulo)]; simp only [xK, Or.inr hKv, ↓reduceDIte]; linarith
  have hsepB : ∀ {b v u : V}, chainIndep G L₂ b → chainClique G L₂ v → cliqueHi G L₁ L₂ u →
      (¬ G.Adj b u → G.Adj b v → xK u - 1 < xK v) ∧
      (¬ G.Adj b v → G.Adj b u → xK v < xK u - 1) := by
    intro b v u hb hKv hKu; constructor
    · intro hnbu hbv
      by_cases hvhi : cliqueHi G L₂ L₁ v
      · have h4 : T4Rel ⟨u, Or.inl hKu⟩ ⟨v, Or.inr hvhi⟩ :=
          ⟨by rw [hKA_p hKu.1, hKB_p hKv]; decide, by
            rw [hKB_p hKv]; exact ⟨b, by simpa using hb, hnbu, hbv⟩⟩
        have := hpot _ (hE4_mem _ _ h4)
        simp only [xK, Or.inl hKu, Or.inr hvhi, ↓reduceDIte]; linarith
      · have hvlo := cliqueLo_of_not_cliqueHi hKv hvhi
        have h2 := hpot _ (hE2_mem ⟨u, Or.inl hKu⟩ v
          (by simpa [hKA_p hKu.1] using hvlo) (by simpa [hKA_p hKu.1] using ⟨b, hb, hnbu, hbv⟩))
        rw [hxK_lo_eq (Or.inr hvlo)]; simp only [xK, Or.inl hKu, ↓reduceDIte]; linarith
    · intro hnbv hbu
      by_cases hvhi : cliqueHi G L₂ L₁ v
      · have h3 : T3Rel ⟨v, Or.inr hvhi⟩ ⟨u, Or.inl hKu⟩ :=
          ⟨by rw [hKB_p hKv, hKA_p hKu.1]; decide, by
            rw [hKB_p hKv]; exact ⟨b, by simpa using hb, hnbv, hbu⟩⟩
        have := hpot _ (hE3_mem _ _ h3)
        simp only [xK, Or.inr hvhi, Or.inl hKu, ↓reduceDIte]; linarith
      · have hvlo := cliqueLo_of_not_cliqueHi hKv hvhi
        have h1 := hpot _ (hE1b_mem ⟨u, Or.inl hKu⟩ v
          (by simpa [hKA_p hKu.1] using hvlo) (by simpa [hKA_p hKu.1] using ⟨b, hb, hnbv, hbu⟩))
        rw [hxK_lo_eq (Or.inr hvlo)]; simp only [xK, Or.inl hKu, ↓reduceDIte]; linarith
  exact ⟨xK, hxK_hi_gt1, hxK_lo_eq, hxK_pos, hxK_mono, hsepA, hsepB⟩

end TwoChainHelpers

/-- **Strict bipartite weight construction for crossing-non-edge-quad-free 2-chain graphs**:
if a finite graph `G` is partitioned by `p : V → Bool` into two vicinal chains `L₁, L₂` with no
crossing non-edge quadruple `(a, c, b, d)`, then there exist vertex weights `y : V → ℝ` such that
distinct same-part vertices are adjacent iff `0 < y u + y v` (with strict separation from `0`)
and distinct cross-part vertices are adjacent iff `1 < y u + y v` (with strict separation from
`1`). -/
theorem exists_strict_bipartite_weights_of_no_crossingQuad {V : Type*} [Finite V]
    {G : SimpleGraph V} {L₁ L₂ : List V} {p : V → Bool}
    (hL₁ : G.IsVicinalChain L₁) (hL₂ : G.IsVicinalChain L₂)
    (hp₁ : ∀ v : V, v ∈ L₁ ↔ p v = false)
    (hp₂ : ∀ v : V, v ∈ L₂ ↔ p v = true)
    (hno : ¬ ∃ a c b d : V, p a = false ∧ p c = false ∧ p b = true ∧ p d = true ∧
      a ≠ c ∧ b ≠ d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ G.Adj a d ∧ G.Adj b c) :
    ∃ (y : V → ℝ),
      (∀ ⦃u v : V⦄, u ≠ v → p u = p v →
        (G.Adj u v → (0 : ℝ) < y u + y v) ∧ (¬ G.Adj u v → y u + y v < 0)) ∧
      (∀ ⦃u v : V⦄, u ≠ v → p u ≠ p v →
        (G.Adj u v → (1 : ℝ) < y u + y v) ∧ (¬ G.Adj u v → y u + y v < 1)) := by
  let _ := Fintype.ofFinite V
  classical
  have hIA_p : ∀ {v}, chainIndep G L₁ v → p v = false := fun hv ↦ (hp₁ _).mp hv.1
  have hKA_p : ∀ {v}, chainClique G L₁ v → p v = false := fun hv ↦ (hp₁ _).mp hv.1
  have hIB_p : ∀ {v}, chainIndep G L₂ v → p v = true := fun hv ↦ (hp₂ _).mp hv.1
  have hKB_p : ∀ {v}, chainClique G L₂ v → p v = true := fun hv ↦ (hp₂ _).mp hv.1
  have hIA_IB_nadj : ∀ {a b : V}, chainIndep G L₁ a → chainIndep G L₂ b → ¬ G.Adj a b := by
    intro a b ha hb hab
    obtain ⟨haL, c, hcL, hac_lt, hnac⟩ := ha
    obtain ⟨hbL, d, hdL, hbd_lt, hnbd⟩ := hb
    have hpa : p a = false := (hp₁ a).mp haL
    have hpc : p c = false := (hp₁ c).mp hcL
    have hpb : p b = true := (hp₂ b).mp hbL
    have hpd : p d = true := (hp₂ d).mp hdL
    have hac_ne : a ≠ c := fun h ↦ by subst h; exact Nat.lt_irrefl _ hac_lt
    have hbd_ne : b ≠ d := fun h ↦ by subst h; exact Nat.lt_irrefl _ hbd_lt
    have hbc : G.Adj b c := by
      have hvic := chain_vicinalLe_of_idxOf_le hL₁ haL hcL hac_lt.le
      rcases (vicinalLe_iff.mp hvic) b hab with rfl | hcb
      · exact absurd (hpb.symm.trans hpc) (by decide)
      · exact hcb.symm
    have had : G.Adj a d := by
      have hvic := chain_vicinalLe_of_idxOf_le hL₂ hbL hdL hbd_lt.le
      rcases (vicinalLe_iff.mp hvic) a hab.symm with rfl | hda
      · exact absurd (hpa.symm.trans hpd) (by decide)
      · exact hda.symm
    exact hno ⟨a, c, b, d, hpa, hpc, hpb, hpd, hac_ne, hbd_ne, hnac, hnbd, had, hbc⟩
  have hIA_KBlo_nadj : ∀ {a b : V}, chainIndep G L₁ a → cliqueLo G L₂ L₁ b → ¬ G.Adj a b := by
    intro a b ha hb hab
    rcases hb with ⟨hKb, u, hKu, hnbu⟩
    have hlt := chainIndep_idxOf_lt_chainClique hL₁ ha hKu
    have hvic := chain_vicinalLe_of_idxOf_le hL₁ ha.1 hKu.1 hlt.le
    rcases (vicinalLe_iff.mp hvic) b hab with rfl | hub
    · exact absurd ((hKB_p hKb).symm.trans (hKA_p hKu)) (by decide)
    · exact hnbu hub.symm
  have hIB_KAlo_nadj : ∀ {b a : V}, chainIndep G L₂ b → cliqueLo G L₁ L₂ a → ¬ G.Adj b a := by
    intro b a hb ha hba
    rcases ha with ⟨hKa, v, hKv, hnav⟩
    have hlt := chainIndep_idxOf_lt_chainClique hL₂ hb hKv
    have hvic := chain_vicinalLe_of_idxOf_le hL₂ hb.1 hKv.1 hlt.le
    rcases (vicinalLe_iff.mp hvic) a hba with rfl | hva
    · exact absurd ((hKA_p hKa).symm.trans (hKB_p hKv)) (by decide)
    · exact hnav hva.symm
  obtain ⟨xLo, hxLo_KBlo, hxLo_KAlo, hxLo_KBlo_mono, hxLo_KAlo_mono, hxLo_adj⟩ :=
    exists_ferrers_low_weights hL₁ hL₂ hp₁ hp₂
  obtain ⟨xK, hxK_hi_gt1, hxK_lo_eq, hxK_pos, hxK_mono, hsepA, hsepB⟩ :=
    exists_clique_weights_of_low_weights hL₁ hL₂ hp₁ hp₂ hno xLo
      hxLo_KBlo hxLo_KAlo hxLo_KBlo_mono hxLo_KAlo_mono
  -- Independent-set weights via interval midpoints
  let loSetA (a : V) : Finset ℝ :=
    {0} ∪ ((Finset.univ.filter fun u : V ↦ chainClique G L₁ u ∧ ¬ G.Adj a u).image xK) ∪
      ((Finset.univ.filter fun v : V ↦ cliqueHi G L₂ L₁ v ∧ ¬ G.Adj a v).image fun v ↦ xK v - 1)
  let loA (a : V) : ℝ := (loSetA a).max' (by simp [loSetA])
  let hiSetA (a : V) : Finset ℝ :=
    {loA a + 2} ∪ ((Finset.univ.filter fun u : V ↦ chainClique G L₁ u ∧ G.Adj a u).image xK) ∪
      ((Finset.univ.filter fun v : V ↦ cliqueHi G L₂ L₁ v ∧ G.Adj a v).image fun v ↦ xK v - 1)
  let hiA (a : V) : ℝ := (hiSetA a).min' (by simp [hiSetA])
  let loSetB (b : V) : Finset ℝ :=
    {0} ∪ ((Finset.univ.filter fun v : V ↦ chainClique G L₂ v ∧ ¬ G.Adj b v).image xK) ∪
      ((Finset.univ.filter fun u : V ↦ cliqueHi G L₁ L₂ u ∧ ¬ G.Adj b u).image fun u ↦ xK u - 1)
  let loB (b : V) : ℝ := (loSetB b).max' (by simp [loSetB])
  let hiSetB (b : V) : Finset ℝ :=
    {loB b + 2} ∪ ((Finset.univ.filter fun v : V ↦ chainClique G L₂ v ∧ G.Adj b v).image xK) ∪
      ((Finset.univ.filter fun u : V ↦ cliqueHi G L₁ L₂ u ∧ G.Adj b u).image fun u ↦ xK u - 1)
  let hiB (b : V) : ℝ := (hiSetB b).min' (by simp [hiSetB])
  have hloA_lt_hiA : ∀ {a : V}, chainIndep G L₁ a → loA a < hiA a := by
    intro a ha
    rw [Finset.lt_min'_iff]
    intro β hβ
    rw [Finset.max'_lt_iff]
    intro α hα
    simp only [hiSetA, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    rcases hβ with (rfl | ⟨u₂, ⟨hKu₂, hau₂⟩, rfl⟩) | ⟨v₂, ⟨hKv₂, hav₂⟩, rfl⟩
    · have hle : α ≤ loA a := Finset.le_max' (loSetA a) α hα
      linarith
    · simp only [loSetA, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rcases hα with (rfl | ⟨u₁, ⟨hKu₁, hnau₁⟩, rfl⟩) | ⟨v₁, ⟨hKv₁, hnav₁⟩, rfl⟩
      · exact hxK_pos (Or.inl hKu₂)
      · have hne : a ≠ u₁ := fun h ↦ not_chainIndep_and_chainClique ha (h ▸ hKu₁)
        have hlt := chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂
          ((hKA_p hKu₁).trans (hKA_p hKu₂).symm) hne hnau₁ hau₂
        exact hxK_mono (Or.inl ⟨hKu₁, hKu₂⟩) hlt
      · exact (hsepA ha hKu₂ hKv₁).1 hnav₁ hau₂
    · simp only [loSetA, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rcases hα with (rfl | ⟨u₁, ⟨hKu₁, hnau₁⟩, rfl⟩) | ⟨v₁, ⟨hKv₁, hnav₁⟩, rfl⟩
      · linarith [hxK_hi_gt1 (Or.inr hKv₂)]
      · exact (hsepA ha hKu₁ hKv₂).2 hnau₁ hav₂
      · have hne : a ≠ v₁ := fun h ↦ by
          subst h; exact absurd ((hIA_p ha).symm.trans (hKB_p hKv₁.1)) (by decide)
        have hlt := chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂
          ((hKB_p hKv₁.1).trans (hKB_p hKv₂.1).symm) hne hnav₁ hav₂
        linarith [hxK_mono (Or.inr ⟨hKv₁.1, hKv₂.1⟩) hlt]
  have hloB_lt_hiB : ∀ {b : V}, chainIndep G L₂ b → loB b < hiB b := by
    intro b hb
    rw [Finset.lt_min'_iff]
    intro β hβ
    rw [Finset.max'_lt_iff]
    intro α hα
    simp only [hiSetB, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    rcases hβ with (rfl | ⟨v₂, ⟨hKv₂, hbv₂⟩, rfl⟩) | ⟨u₂, ⟨hKu₂, hbu₂⟩, rfl⟩
    · have hle : α ≤ loB b := Finset.le_max' (loSetB b) α hα
      linarith
    · simp only [loSetB, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rcases hα with (rfl | ⟨v₁, ⟨hKv₁, hnbv₁⟩, rfl⟩) | ⟨u₁, ⟨hKu₁, hnbu₁⟩, rfl⟩
      · exact hxK_pos (Or.inr hKv₂)
      · have hne : b ≠ v₁ := fun h ↦ not_chainIndep_and_chainClique hb (h ▸ hKv₁)
        have hlt := chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂
          ((hKB_p hKv₁).trans (hKB_p hKv₂).symm) hne hnbv₁ hbv₂
        exact hxK_mono (Or.inr ⟨hKv₁, hKv₂⟩) hlt
      · exact (hsepB hb hKv₂ hKu₁).1 hnbu₁ hbv₂
    · simp only [loSetB, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rcases hα with (rfl | ⟨v₁, ⟨hKv₁, hnbv₁⟩, rfl⟩) | ⟨u₁, ⟨hKu₁, hnbu₁⟩, rfl⟩
      · linarith [hxK_hi_gt1 (Or.inl hKu₂)]
      · exact (hsepB hb hKv₁ hKu₂).2 hnbv₁ hbu₂
      · have hne : b ≠ u₁ := fun h ↦ by
          subst h; exact absurd ((hIB_p hb).symm.trans (hKA_p hKu₁.1)) (by decide)
        have hlt := chainIdx_lt_of_sep hL₁ hL₂ hp₁ hp₂
          ((hKA_p hKu₁.1).trans (hKA_p hKu₂.1).symm) hne hnbu₁ hbu₂
        linarith [hxK_mono (Or.inl ⟨hKu₁.1, hKu₂.1⟩) hlt]
  -- Define final signed weights y
  let y (v : V) : ℝ :=
    if chainIndep G L₁ v then -((loA v + hiA v) / 2)
    else if chainIndep G L₂ v then -((loB v + hiB v) / 2)
    else xK v
  have hy_IA : ∀ {a : V}, chainIndep G L₁ a → y a = -((loA a + hiA a) / 2) := fun ha ↦ by
    simp [y, ha]
  have hy_IB : ∀ {b : V}, chainIndep G L₂ b → y b = -((loB b + hiB b) / 2) := fun {b} hb ↦ by
    have hnIA : ¬ chainIndep G L₁ b :=
      fun h ↦ absurd ((hIA_p h).symm.trans (hIB_p hb)) (by decide)
    simp [y, hnIA, hb]
  have hy_K : ∀ {v : V}, chainClique G L₁ v ∨ chainClique G L₂ v → y v = xK v := fun {v} hv ↦ by
    have hnIA : ¬ chainIndep G L₁ v := fun h ↦ by
      rcases hv with hK | hK
      · exact not_chainIndep_and_chainClique h hK
      · exact absurd ((hIA_p h).symm.trans (hKB_p hK)) (by decide)
    have hnIB : ¬ chainIndep G L₂ v := fun h ↦ by
      rcases hv with hK | hK
      · exact absurd ((hIB_p h).symm.trans (hKA_p hK)) (by decide)
      · exact not_chainIndep_and_chainClique h hK
    simp [y, hnIA, hnIB]
  have hy_IA_neg : ∀ {a : V}, chainIndep G L₁ a → y a < 0 := fun {a} ha ↦ by
    rw [hy_IA ha]
    have h0 : 0 ≤ loA a := Finset.le_max' (loSetA a) 0 (by simp [loSetA])
    linarith [hloA_lt_hiA ha]
  have hy_IB_neg : ∀ {b : V}, chainIndep G L₂ b → y b < 0 := fun {b} hb ↦ by
    rw [hy_IB hb]
    have h0 : 0 ≤ loB b := Finset.le_max' (loSetB b) 0 (by simp [loSetB])
    linarith [hloB_lt_hiB hb]
  have hIA_KA_sep : ∀ {a u : V}, chainIndep G L₁ a → chainClique G L₁ u →
      (G.Adj a u → (0 : ℝ) < y a + y u) ∧ (¬ G.Adj a u → y a + y u < 0) := by
    intro a u ha hKu; rw [hy_IA ha, hy_K (Or.inl hKu)]; have hlt := hloA_lt_hiA ha
    refine ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩
    · have hhi : hiA a ≤ xK u := Finset.min'_le (hiSetA a) (xK u) (by
        simp only [hiSetA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨u, ⟨hKu, hadj⟩, rfl⟩))
      linarith
    · have hlo : xK u ≤ loA a := Finset.le_max' (loSetA a) (xK u) (by
        simp only [loSetA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨u, ⟨hKu, hnadj⟩, rfl⟩))
      linarith
  have hIB_KB_sep : ∀ {b v : V}, chainIndep G L₂ b → chainClique G L₂ v →
      (G.Adj b v → (0 : ℝ) < y b + y v) ∧ (¬ G.Adj b v → y b + y v < 0) := by
    intro b v hb hKv; rw [hy_IB hb, hy_K (Or.inr hKv)]; have hlt := hloB_lt_hiB hb
    refine ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩
    · have hhi : hiB b ≤ xK v := Finset.min'_le (hiSetB b) (xK v) (by
        simp only [hiSetB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨v, ⟨hKv, hadj⟩, rfl⟩))
      linarith
    · have hlo : xK v ≤ loB b := Finset.le_max' (loSetB b) (xK v) (by
        simp only [loSetB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨v, ⟨hKv, hnadj⟩, rfl⟩))
      linarith
  have hIA_KBhi_sep : ∀ {a v : V}, chainIndep G L₁ a → cliqueHi G L₂ L₁ v →
      (G.Adj a v → (1 : ℝ) < y a + y v) ∧ (¬ G.Adj a v → y a + y v < 1) := by
    intro a v ha hKv; rw [hy_IA ha, hy_K (Or.inr hKv.1)]; have hlt := hloA_lt_hiA ha
    refine ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩
    · have hhi : hiA a ≤ xK v - 1 := Finset.min'_le (hiSetA a) (xK v - 1) (by
        simp only [hiSetA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inr ⟨v, ⟨hKv, hadj⟩, rfl⟩)
      linarith
    · have hlo : xK v - 1 ≤ loA a := Finset.le_max' (loSetA a) (xK v - 1) (by
        simp only [loSetA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inr ⟨v, ⟨hKv, hnadj⟩, rfl⟩)
      linarith
  have hIB_KAhi_sep : ∀ {b u : V}, chainIndep G L₂ b → cliqueHi G L₁ L₂ u →
      (G.Adj b u → (1 : ℝ) < y b + y u) ∧ (¬ G.Adj b u → y b + y u < 1) := by
    intro b u hb hKu; rw [hy_IB hb, hy_K (Or.inl hKu.1)]; have hlt := hloB_lt_hiB hb
    refine ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩
    · have hhi : hiB b ≤ xK u - 1 := Finset.min'_le (hiSetB b) (xK u - 1) (by
        simp only [hiSetB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inr ⟨u, ⟨hKu, hadj⟩, rfl⟩)
      linarith
    · have hlo : xK u - 1 ≤ loB b := Finset.le_max' (loSetB b) (xK u - 1) (by
        simp only [loSetB, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inr ⟨u, ⟨hKu, hnadj⟩, rfl⟩)
      linarith
  -- Verify all same-part and cross-part pairs
  refine ⟨y, ?_, ?_⟩
  · intro u v huv hpEq
    cases hpu : p u with
    | false =>
      have hpv : p v = false := hpEq.symm.trans hpu
      rcases chainIndep_or_chainClique ((hp₁ u).mpr hpu) with huI | huK <;>
      rcases chainIndep_or_chainClique ((hp₁ v).mpr hpv) with hvI | hvK
      · exact ⟨fun h ↦ absurd h (chainIndep_not_adj hL₁ huI hvI),
          fun _ ↦ by linarith [hy_IA_neg huI, hy_IA_neg hvI]⟩
      · exact hIA_KA_sep huI hvK
      · have h := hIA_KA_sep hvI huK
        exact ⟨fun hadj ↦ by linarith [h.1 hadj.symm],
          fun hnadj ↦ by linarith [h.2 (fun h' ↦ hnadj h'.symm)]⟩
      · exact ⟨fun _ ↦ by
          rw [hy_K (Or.inl huK), hy_K (Or.inl hvK)]
          linarith [hxK_pos (Or.inl huK), hxK_pos (Or.inl hvK)],
          fun h ↦ absurd (chainClique_adj huK hvK huv) h⟩
    | true =>
      have hpv : p v = true := hpEq.symm.trans hpu
      rcases chainIndep_or_chainClique ((hp₂ u).mpr hpu) with huI | huK <;>
      rcases chainIndep_or_chainClique ((hp₂ v).mpr hpv) with hvI | hvK
      · exact ⟨fun h ↦ absurd h (chainIndep_not_adj hL₂ huI hvI),
          fun _ ↦ by linarith [hy_IB_neg huI, hy_IB_neg hvI]⟩
      · exact hIB_KB_sep huI hvK
      · have h := hIB_KB_sep hvI huK
        exact ⟨fun hadj ↦ by linarith [h.1 hadj.symm],
          fun hnadj ↦ by linarith [h.2 (fun h' ↦ hnadj h'.symm)]⟩
      · exact ⟨fun _ ↦ by
          rw [hy_K (Or.inr huK), hy_K (Or.inr hvK)]
          linarith [hxK_pos (Or.inr huK), hxK_pos (Or.inr hvK)],
          fun h ↦ absurd (chainClique_adj huK hvK huv) h⟩
  · have hCrossAB : ∀ {u v : V}, p u = false → p v = true →
        (G.Adj u v → (1 : ℝ) < y u + y v) ∧ (¬ G.Adj u v → y u + y v < 1) := by
      intro u v hpu hpv
      rcases chainIndep_or_chainClique ((hp₁ u).mpr hpu) with huI | huK <;>
      rcases chainIndep_or_chainClique ((hp₂ v).mpr hpv) with hvI | hvK
      · exact ⟨fun h ↦ absurd h (hIA_IB_nadj huI hvI),
          fun _ ↦ by linarith [hy_IA_neg huI, hy_IB_neg hvI]⟩
      · by_cases hvHi : cliqueHi G L₂ L₁ v
        · exact hIA_KBhi_sep huI hvHi
        · have hvLo := cliqueLo_of_not_cliqueHi hvK hvHi
          exact ⟨fun h ↦ absurd h (hIA_KBlo_nadj huI hvLo), fun _ ↦ by
            rw [hy_K (Or.inr hvK), hxK_lo_eq (Or.inr hvLo)]
            linarith [hy_IA_neg huI, (hxLo_KBlo hvLo).2]⟩
      · by_cases huHi : cliqueHi G L₁ L₂ u
        · have h := hIB_KAhi_sep hvI huHi
          exact ⟨fun hadj ↦ by linarith [h.1 hadj.symm],
            fun hnadj ↦ by linarith [h.2 (fun h' ↦ hnadj h'.symm)]⟩
        · have huLo := cliqueLo_of_not_cliqueHi huK huHi
          exact ⟨fun h ↦ absurd h.symm (hIB_KAlo_nadj hvI huLo), fun _ ↦ by
            rw [hy_K (Or.inl huK), hxK_lo_eq (Or.inl huLo)]
            linarith [hy_IB_neg hvI, (hxLo_KAlo huLo).2]⟩
      · by_cases huHi : cliqueHi G L₁ L₂ u
        · exact ⟨fun _ ↦ by
            rw [hy_K (Or.inl huK), hy_K (Or.inr hvK)]
            linarith [hxK_hi_gt1 (Or.inl huHi), hxK_pos (Or.inr hvK)],
            fun h ↦ absurd (huHi.2 v hvK) h⟩
        · by_cases hvHi : cliqueHi G L₂ L₁ v
          · exact ⟨fun _ ↦ by
              rw [hy_K (Or.inl huK), hy_K (Or.inr hvK)]
              linarith [hxK_pos (Or.inl huK), hxK_hi_gt1 (Or.inr hvHi)],
              fun h ↦ absurd (hvHi.2 u huK).symm h⟩
          · have huLo := cliqueLo_of_not_cliqueHi huK huHi
            have hvLo := cliqueLo_of_not_cliqueHi hvK hvHi
            rw [hy_K (Or.inl huK), hy_K (Or.inr hvK), hxK_lo_eq (Or.inl huLo),
              hxK_lo_eq (Or.inr hvLo)]
            exact hxLo_adj huLo hvLo
    intro u v _ hpNe
    cases hpu : p u with
    | false =>
      have hpv : p v = true := by simpa [hpu] using (bool_eq_not_of_ne hpNe.symm)
      exact hCrossAB hpu hpv
    | true =>
      have hpv : p v = false := by simpa [hpu] using (bool_eq_not_of_ne hpNe.symm)
      have h := hCrossAB hpv hpu
      exact ⟨fun hadj ↦ by linarith [h.1 hadj.symm],
        fun hnadj ↦ by linarith [h.2 (fun h' ↦ hnadj h'.symm)]⟩

end BipartiteWeights

end PaperLib.SimpleGraph
