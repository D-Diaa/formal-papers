/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.Basic

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Cone Extension for Hypergraph Bootstrap Percolation

Adjoining `m` cone-apex vertices to an `r`-uniform hypergraph `G` on `V` — retaining `G.edges` on
`V` while including every `r`-subset of `V ⊕ Fin m` meeting `Fin m` — commutes step-for-step with
clique bootstrap percolation from `complete r (Fin k)` (`r ≤ k`) to `complete r (Fin (k + m))`.
Consequently, `maxBootstrapTime (complete r (Fin k)) n ≤ maxBootstrapTime (complete r (Fin (k + m)))
(n + m)`, and an asymptotic bound `M_{r+1}^r(n) = Θ(n^r)` propagates to `M_k^r(n) = Θ(n^r)` for
every fixed `k ≥ r + 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.UniformHypergraph.cliqueCone`: adjoins `m` cone-apex vertices `Fin m` to an
  `r`-uniform hypergraph on `V`.

## Main results

- `PaperLib.UniformHypergraph.cliqueCone_def`,
  `PaperLib.UniformHypergraph.mem_cliqueCone_edges_iff`,
  `PaperLib.UniformHypergraph.map_inl_mem_cliqueCone_edges_iff`,
  `PaperLib.UniformHypergraph.cliqueCone_inj`: basic membership and injectivity properties of
  `cliqueCone`.
- `PaperLib.UniformHypergraph.bootstrapStep_cliqueCone`,
  `PaperLib.UniformHypergraph.bootstrapIter_cliqueCone`,
  `PaperLib.UniformHypergraph.bootstrapTime_cliqueCone`: commutation with `bootstrapStep`,
  `bootstrapIter`, and `bootstrapTime` from `complete r (Fin k)` to `complete r (Fin (k + m))`.
- `PaperLib.UniformHypergraph.maxBootstrapTime_complete_le_add`: monotonicity of
  `maxBootstrapTime` under simultaneous shifts of clique size and vertex count.
- `PaperLib.UniformHypergraph.isTheta_maxBootstrapTime_complete_of_le`,
  `PaperLib.UniformHypergraph.isTheta_maxBootstrapTime_complete_of_succ`: asymptotic `Θ(n^r)`
  transfer from a fixed `k₀ ≥ r` (in particular `k₀ = r + 1`) to every fixed `k ≥ k₀`.

## References

- J. Balogh, B. Bollobás, and R. Morris (2012), *Graph bootstrap percolation*, Random Structures
  & Algorithms 41(4), pp. 413–440, `doi:10.1002/rsa.20458`.
- N. Morrison and J. A. Noel (2018), *Extremal bounds for bootstrap percolation in the
  hypercube*, Journal of Combinatorial Theory, Series A 156, pp. 61–84,
  `doi:10.1016/j.jcta.2017.11.018`.
- N. Alon (1985), *An extremal problem for sets with applications to graph theory*, Journal of
  Combinatorial Theory, Series A 40(1), pp. 82–89, `doi:10.1016/0097-3165(85)90048-2`.
- C. Berge (1989), *Hypergraphs: Combinatorics of Finite Sets*, North-Holland Mathematical
  Library 45, North-Holland, `doi:10.1016/s0924-6509(08)x7007-2`.

## Tags

uniform hypergraph, bootstrap percolation, weak saturation, clique cone, extremal running time
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace PaperLib.UniformHypergraph

section CliqueCone

variable {r : ℕ} {V : Type*}

/-- Adjoin `m` cone-apex vertices `Fin m` to an `r`-uniform hypergraph `G` on `V`, keeping all
hyperedges of `G` on `V` and adding every `r`-element subset of `V ⊕ Fin m` that meets `Fin m`. -/
@[expose] noncomputable def cliqueCone [Fintype V] (G : UniformHypergraph r V) (m : ℕ) :
    UniformHypergraph r (V ⊕ Fin m) := by
  classical
  exact ⟨G.edges.map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding ∪
    ((univ : Finset (V ⊕ Fin m)).powersetCard r).filter (fun f ↦ ∃ j : Fin m, Sum.inr j ∈ f),
    fun f hf ↦ by
      rcases mem_union.mp hf with hG | hcone
      · rcases mem_map.mp hG with ⟨e, he, rfl⟩
        simpa using G.edge_card e he
      · exact (mem_powersetCard.mp (mem_filter.mp hcone).1).2⟩

/-- Definitional expansion of `cliqueCone`. -/
lemma cliqueCone_def [Fintype V] (G : UniformHypergraph r V) (m : ℕ) :
    cliqueCone G m = by
      classical
      exact ⟨G.edges.map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding ∪
        ((univ : Finset (V ⊕ Fin m)).powersetCard r).filter
          (fun f ↦ ∃ j : Fin m, Sum.inr j ∈ f),
        fun f hf ↦ by
          rcases mem_union.mp hf with hG | hcone
          · rcases mem_map.mp hG with ⟨e, he, rfl⟩
            simpa using G.edge_card e he
          · exact (mem_powersetCard.mp (mem_filter.mp hcone).1).2⟩ := rfl

/-- Membership characterization of `(cliqueCone G m).edges`. -/
theorem mem_cliqueCone_edges_iff [Fintype V] {G : UniformHypergraph r V}
    {m : ℕ} {f : Finset (V ⊕ Fin m)} :
    f ∈ (cliqueCone G m).edges ↔
      (∃ e ∈ G.edges, e.map Function.Embedding.inl = f) ∨
        (#f = r ∧ ∃ j : Fin m, Sum.inr j ∈ f) := by
  classical
  change f ∈ G.edges.map (Finset.mapEmbedding Function.Embedding.inl).toEmbedding ∪
    ((univ : Finset (V ⊕ Fin m)).powersetCard r).filter (fun f ↦ ∃ j : Fin m, Sum.inr j ∈ f) ↔ _
  simp [mem_union, mem_map, mem_filter, mem_powersetCard]

/-- A subset embedded from `V` lies in `(cliqueCone G m).edges` iff it lies in `G.edges`. -/
@[grind =] theorem map_inl_mem_cliqueCone_edges_iff [Fintype V] {G : UniformHypergraph r V}
    {m : ℕ} {e : Finset V} :
    e.map Function.Embedding.inl ∈ (cliqueCone G m).edges ↔ e ∈ G.edges := by
  rw [mem_cliqueCone_edges_iff]
  refine ⟨?_, fun he ↦ .inl ⟨e, he, rfl⟩⟩
  rintro (⟨e', he', hEq⟩ | ⟨_, j, hj⟩)
  · exact (Finset.mapEmbedding (Function.Embedding.inl : V ↪ V ⊕ Fin m)).injective hEq ▸ he'
  · rcases mem_map.mp hj with ⟨_, _, h⟩
    cases h

/-- `cliqueCone` is injective in the base hypergraph `G`. -/
theorem cliqueCone_inj [Fintype V] {G₁ G₂ : UniformHypergraph r V} {m : ℕ} :
    cliqueCone G₁ m = cliqueCone G₂ m ↔ G₁ = G₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext e
  rw [← map_inl_mem_cliqueCone_edges_iff (m := m), h, map_inl_mem_cliqueCone_edges_iff]

private lemma exists_map_inl_of_forall_inr_notMem {m : ℕ}
    {f : Finset (V ⊕ Fin m)} (hno : ∀ j : Fin m, Sum.inr j ∉ f) :
    ∃ e : Finset V, e.map Function.Embedding.inl = f := by
  classical
  refine ⟨f.biUnion (Sum.elim (fun v ↦ {v}) (fun _ ↦ ∅)), ?_⟩
  ext x
  simp only [mem_map, mem_biUnion, Function.Embedding.inl_apply]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨v, ⟨y, hy, hv⟩, rfl⟩
    cases y with
    | inl v' =>
      rw [Sum.elim_inl, mem_singleton] at hv
      exact hv ▸ hy
    | inr j => exact absurd hy (hno j)
  · cases x with
    | inl v => exact ⟨v, ⟨.inl v, hx, by simp⟩, rfl⟩
    | inr j => exact absurd hx (hno j)

private lemma bootstrapStep_cliqueCone_inl_mp [Fintype V] {G : UniformHypergraph r V}
    {k : ℕ} (hk : r ≤ k) {m : ℕ} {e : Finset V}
    (hstep : #(e.map (Function.Embedding.inl : V ↪ V ⊕ Fin m)) = r ∧
      ∃ S ∈ (univ : Finset (V ⊕ Fin m)).powersetCard (k + m),
        e.map Function.Embedding.inl ⊆ S ∧
        ∀ f ∈ S.powersetCard r, f ≠ e.map Function.Embedding.inl →
          f ∈ (cliqueCone G m).edges) :
    #e = r ∧ ∃ S₀ ∈ (univ : Finset V).powersetCard k,
      e ⊆ S₀ ∧ ∀ g ∈ S₀.powersetCard r, g ≠ e → g ∈ G.edges := by
  classical
  rcases hstep with ⟨hcard_map, S, hS, heS, hall⟩
  have her : #e = r := by simpa using hcard_map
  let S_L : Finset V := univ.filter fun v ↦ Sum.inl v ∈ S
  let S_R : Finset (Fin m) := univ.filter fun j ↦ Sum.inr j ∈ S
  have hS_eq : S = S_L.map Function.Embedding.inl ∪ S_R.map Function.Embedding.inr := by
    ext x
    simp only [S_L, S_R, mem_union, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    cases x <;> simp
  have hdisj : Disjoint (S_L.map Function.Embedding.inl) (S_R.map Function.Embedding.inr) := by
    rw [disjoint_left]
    intro x hxL hxR
    rcases mem_map.mp hxL with ⟨_, _, rfl⟩
    rcases mem_map.mp hxR with ⟨_, _, h⟩
    cases h
  have hcard_sum : #S_L + #S_R = k + m := by
    have h1 : #S = k + m := (mem_powersetCard.mp hS).2
    rw [hS_eq, card_union_of_disjoint hdisj, card_map, card_map] at h1
    exact h1
  have hSR_le : #S_R ≤ m := (card_le_card (subset_univ S_R)).trans (by simp)
  have he_sub_SL : e ⊆ S_L := fun v hv ↦
    mem_filter.mpr ⟨mem_univ v, heS (mem_map_of_mem Function.Embedding.inl hv)⟩
  have hsdiff : k - r ≤ #(S_L \ e) := by
    rw [card_sdiff_of_subset he_sub_SL]; omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hsdiff
  have hdisj_eT : Disjoint e T :=
    disjoint_iff_ne.mpr fun a ha b hb hEq ↦ (mem_sdiff.mp (hTsub hb)).2 (hEq ▸ ha)
  let S₀ : Finset V := e ∪ T
  have hS₀_card : #S₀ = k := by
    rw [card_union_of_disjoint hdisj_eT, her, hTcard, Nat.add_sub_of_le hk]
  have hS₀_sub_SL : S₀ ⊆ S_L :=
    union_subset he_sub_SL (hTsub.trans sdiff_subset)
  refine ⟨her, S₀, mem_powersetCard.mpr ⟨subset_univ _, hS₀_card⟩, subset_union_left,
    fun g hg hge ↦ ?_⟩
  have hg_map_mem : g.map Function.Embedding.inl ∈ S.powersetCard r := by
    refine mem_powersetCard.mpr ⟨?_, by simp [(mem_powersetCard.mp hg).2]⟩
    calc g.map Function.Embedding.inl ⊆ S₀.map Function.Embedding.inl :=
          map_subset_map.mpr (mem_powersetCard.mp hg).1
      _ ⊆ S_L.map Function.Embedding.inl := map_subset_map.mpr hS₀_sub_SL
      _ ⊆ S := by rw [hS_eq]; exact subset_union_left
  have hg_ne : g.map (Function.Embedding.inl : V ↪ V ⊕ Fin m) ≠
      e.map (Function.Embedding.inl : V ↪ V ⊕ Fin m) := fun hEq ↦
    hge ((Finset.mapEmbedding (Function.Embedding.inl : V ↪ V ⊕ Fin m)).injective hEq)
  exact map_inl_mem_cliqueCone_edges_iff.mp (hall _ hg_map_mem hg_ne)

private lemma bootstrapStep_cliqueCone_inl_mpr [Fintype V] {G : UniformHypergraph r V}
    {k m : ℕ} {e : Finset V}
    (hstep : #e = r ∧ ∃ S₀ ∈ (univ : Finset V).powersetCard k,
      e ⊆ S₀ ∧ ∀ g ∈ S₀.powersetCard r, g ≠ e → g ∈ G.edges) :
    #(e.map (Function.Embedding.inl : V ↪ V ⊕ Fin m)) = r ∧
      ∃ S ∈ (univ : Finset (V ⊕ Fin m)).powersetCard (k + m),
        e.map Function.Embedding.inl ⊆ S ∧
        ∀ f ∈ S.powersetCard r, f ≠ e.map Function.Embedding.inl →
          f ∈ (cliqueCone G m).edges := by
  classical
  rcases hstep with ⟨her, S₀, hS₀, heS₀, hall⟩
  let S : Finset (V ⊕ Fin m) :=
    S₀.map Function.Embedding.inl ∪ (univ : Finset (Fin m)).map Function.Embedding.inr
  have hdisj :
      Disjoint (S₀.map Function.Embedding.inl)
        ((univ : Finset (Fin m)).map Function.Embedding.inr) := by
    rw [disjoint_left]
    intro x hxL hxR
    rcases mem_map.mp hxL with ⟨_, _, rfl⟩
    rcases mem_map.mp hxR with ⟨_, _, h⟩
    cases h
  have hS_card : #S = k + m := by
    rw [card_union_of_disjoint hdisj, card_map, card_map, (mem_powersetCard.mp hS₀).2,
      card_univ, Fintype.card_fin]
  refine ⟨by simp [her], S, mem_powersetCard.mpr ⟨subset_univ _, hS_card⟩,
    (map_subset_map.mpr heS₀).trans subset_union_left, fun h hh hne ↦ ?_⟩
  by_cases hj : ∃ j : Fin m, Sum.inr j ∈ h
  · exact mem_cliqueCone_edges_iff.mpr (.inr ⟨(mem_powersetCard.mp hh).2, hj⟩)
  · push Not at hj
    obtain ⟨g, rfl⟩ := exists_map_inl_of_forall_inr_notMem hj
    rw [map_inl_mem_cliqueCone_edges_iff]
    have hg_sub : g ⊆ S₀ := by
      intro v hv
      have hvS : Sum.inl v ∈ S := (mem_powersetCard.mp hh).1 (mem_map_of_mem _ hv)
      rcases mem_union.mp hvS with hvL | hvR
      · rcases mem_map.mp hvL with ⟨v', hv', hEq⟩
        exact Sum.inl.inj hEq ▸ hv'
      · rcases mem_map.mp hvR with ⟨_, _, hEq⟩
        cases hEq
    have hg_card : #g = r := by simpa using (mem_powersetCard.mp hh).2
    have hg_ne : g ≠ e := fun hEq ↦ hne (congrArg (Finset.map Function.Embedding.inl) hEq)
    exact hall g (mem_powersetCard.mpr ⟨hg_sub, hg_card⟩) hg_ne

/-- `cliqueCone` commutes with single-step clique bootstrap percolation from `complete r (Fin k)`
to `complete r (Fin (k + m))` whenever `r ≤ k`. -/
theorem bootstrapStep_cliqueCone [Fintype V] (G : UniformHypergraph r V) {k : ℕ} (hk : r ≤ k)
    (m : ℕ) :
    (cliqueCone G m).bootstrapStep (complete r (Fin (k + m))) =
      cliqueCone (G.bootstrapStep (complete r (Fin k))) m := by
  classical
  ext f
  by_cases hcone : ∃ j : Fin m, Sum.inr j ∈ f
  · by_cases hcard : #f = r
    · have hf_mem : f ∈ (cliqueCone G m).edges := mem_cliqueCone_edges_iff.mpr (.inr ⟨hcard, hcone⟩)
      exact iff_of_true (edges_subset_bootstrapStep _ _ hf_mem)
        (mem_cliqueCone_edges_iff.mpr (.inr ⟨hcard, hcone⟩))
    · refine iff_of_false
        (fun h ↦ hcard (((cliqueCone G m).bootstrapStep _).edge_card f h))
        (fun h ↦ hcard ((cliqueCone (G.bootstrapStep _) m).edge_card f h))
  · push Not at hcone
    obtain ⟨e, rfl⟩ := exists_map_inl_of_forall_inr_notMem hcone
    rw [map_inl_mem_cliqueCone_edges_iff, mem_bootstrapStep_complete_iff,
      mem_bootstrapStep_complete_iff, map_inl_mem_cliqueCone_edges_iff]
    exact or_congr_right ⟨bootstrapStep_cliqueCone_inl_mp hk, bootstrapStep_cliqueCone_inl_mpr⟩

/-- `cliqueCone` commutes with every iterate `bootstrapIter` whenever `r ≤ k`. -/
theorem bootstrapIter_cliqueCone [Fintype V] (G : UniformHypergraph r V) {k : ℕ} (hk : r ≤ k)
    (m t : ℕ) :
    (cliqueCone G m).bootstrapIter (complete r (Fin (k + m))) t =
      cliqueCone (G.bootstrapIter (complete r (Fin k)) t) m := by
  induction t with
  | zero => rfl
  | succ t ih => rw [bootstrapIter_succ, ih, bootstrapStep_cliqueCone _ hk, ← bootstrapIter_succ]

/-- `cliqueCone` preserves `bootstrapTime` from `complete r (Fin k)` to
`complete r (Fin (k + m))` whenever `r ≤ k`. -/
theorem bootstrapTime_cliqueCone [Fintype V] (G : UniformHypergraph r V) {k : ℕ} (hk : r ≤ k)
    (m : ℕ) :
    (cliqueCone G m).bootstrapTime (complete r (Fin (k + m))) =
      G.bootstrapTime (complete r (Fin k)) := by
  refine le_antisymm ?_ ?_
  · rw [bootstrapTime_le_iff, bootstrapIter_cliqueCone G hk, bootstrapIter_cliqueCone G hk,
      cliqueCone_inj]
    exact bootstrapTime_le_iff.mp le_rfl
  · rw [bootstrapTime_le_iff]
    have hEq := bootstrapTime_le_iff.mp
      (le_rfl : (cliqueCone G m).bootstrapTime (complete r (Fin (k + m))) ≤ _)
    rw [bootstrapIter_cliqueCone G hk, bootstrapIter_cliqueCone G hk, cliqueCone_inj] at hEq
    exact hEq

/-- Increasing both the clique size and vertex count by `m` does not decrease the extremal clique
bootstrap running time whenever `r ≤ k`. -/
theorem maxBootstrapTime_complete_le_add {r k : ℕ} (hk : r ≤ k) (m n : ℕ) :
    maxBootstrapTime (complete r (Fin k)) n ≤
      maxBootstrapTime (complete r (Fin (k + m))) (n + m) := by
  obtain ⟨G, hG⟩ := exists_bootstrapTime_eq_maxBootstrapTime (complete r (Fin k)) n
  rw [← hG, ← bootstrapTime_cliqueCone G hk m]
  exact bootstrapTime_le_maxBootstrapTime_of_card (by simp) (cliqueCone G m) _

/-- If `maxBootstrapTime (complete r (Fin k₀)) n = Θ(n^r)` as `n → ∞` for some `k₀ ≥ r`, then
`maxBootstrapTime (complete r (Fin k)) n = Θ(n^r)` for every fixed integer `k ≥ k₀`. -/
theorem isTheta_maxBootstrapTime_complete_of_le {r k₀ k : ℕ} (hr : r ≤ k₀) (hk : k₀ ≤ k)
    (hbase : (fun n : ℕ ↦ (maxBootstrapTime (complete r (Fin k₀)) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ r)) :
    (fun n : ℕ ↦ (maxBootstrapTime (complete r (Fin k)) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ r) := by
  refine ⟨isBigO_maxBootstrapTime_pow (complete r (Fin k)), ?_⟩
  let m : ℕ := k - k₀
  have hkm : k₀ + m = k := Nat.add_sub_of_le hk
  obtain ⟨c, hc_pos, hc_ev⟩ := hbase.symm.isBigO.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hc_ev
  obtain ⟨N₀, hN₀⟩ := hc_ev
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ r * c)
    (Filter.eventually_atTop.mpr ⟨max (2 * m) (N₀ + m), fun n hn ↦ ?_⟩)
  have hn_2m : 2 * m ≤ n := (le_max_left _ _).trans hn
  have hn_N₀ : N₀ + m ≤ n := (le_max_right _ _).trans hn
  let N : ℕ := n - m
  have hN_ge : N₀ ≤ N := by omega
  have hNm : N + m = n := Nat.sub_add_cancel (by omega : m ≤ n)
  have hn_le_2N : (n : ℝ) ≤ 2 * (N : ℝ) := by
    have : n ≤ 2 * N := by omega
    exact_mod_cast this
  have hbase_N := hN₀ N hN_ge
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg N) r),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbase_N
  have hstep : (maxBootstrapTime (complete r (Fin k₀)) N : ℝ) ≤
      (maxBootstrapTime (complete r (Fin k)) n : ℝ) := by
    have hle := maxBootstrapTime_complete_le_add hr m N
    rw [hkm, hNm] at hle
    exact_mod_cast hle
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) r),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ r ≤ (2 * (N : ℝ)) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_2N r
    _ = (2 : ℝ) ^ r * (N : ℝ) ^ r := mul_pow 2 (N : ℝ) r
    _ ≤ (2 : ℝ) ^ r * (c * (maxBootstrapTime (complete r (Fin k₀)) N : ℝ)) :=
        mul_le_mul_of_nonneg_left hbase_N (by positivity)
    _ = ((2 : ℝ) ^ r * c) * (maxBootstrapTime (complete r (Fin k₀)) N : ℝ) := by ring
    _ ≤ ((2 : ℝ) ^ r * c) * (maxBootstrapTime (complete r (Fin k)) n : ℝ) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)

/-- If `maxBootstrapTime (complete r (Fin (r + 1))) n = Θ(n^r)` as `n → ∞`, then
`maxBootstrapTime (complete r (Fin k)) n = Θ(n^r)` for every fixed integer `k ≥ r + 1`. -/
theorem isTheta_maxBootstrapTime_complete_of_succ {r k : ℕ} (hk : r + 1 ≤ k)
    (hbase : (fun n : ℕ ↦ (maxBootstrapTime (complete r (Fin (r + 1))) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ r)) :
    (fun n : ℕ ↦ (maxBootstrapTime (complete r (Fin k)) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ r) :=
  isTheta_maxBootstrapTime_complete_of_le (Nat.le_succ r) hk hbase

end CliqueCone

end PaperLib.UniformHypergraph
