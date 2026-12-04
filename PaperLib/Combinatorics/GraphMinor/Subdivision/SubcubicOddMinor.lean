module

public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Subcubic Odd-Minor and Even-Subdivision Equivalence

This module establishes the equivalence between odd minors and iterated even subdivisions for
pattern graphs of maximum degree at most `3`, together with degree-preservation bounds and
separation witnesses:

1. **Cut-walk parity and single-cut subdivision of odd minor models**: along any walk in the cut
   subgraph `G.cutSubgraph c`, walk length parity tracks whether the endpoints share the same
   color. Given an odd minor model `(B, c)` of a subcubic graph `H` in `G`, extracting internally
   disjoint stars inside each `G.cutSubgraph c`-connected branch set `B w` yields simple paths
   `P h` in `G` whose length is odd precisely when `c (center u) = c (center v)`. Subdividing the
   edge cut `F = H.edgeCutSet {w | c (center w) = true}` via `H.evenlySubdivideSet F` and splitting
   each even-length branch path at its first step produces an odd-path topological minor model of
   `H.evenlySubdivideSet F` in `G`.
2. **Subcubic odd-minor / even-subdivision equivalence**: whenever every vertex of `H` has finite
   open neighborhood of cardinality at most `3` (or `H` is locally finite of maximum degree at most
   `3`), `H` is an odd minor of `G` if and only if `G` is an iterated even subdivision of `H`.
3. **Degree upper-bound preservation and separation witnesses**: iterated even subdivisions preserve
   uniform open-neighborhood upper bounds `(∀ v, (G.neighborSet v).Finite ∧
   (G.neighborSet v).ncard ≤ k)` backward from host to pattern, yielding positive and negative
   separation witnesses showing both that `K_{1,4}` cannot appear as an even subdivision of any
   subcubic graph and that the degree-`3` hypothesis on the pattern graph is sharp even for
   subcubic host graphs.

## Main declarations

* `SimpleGraph.IsOddMinorModel.exists_evenCutSubdivision_oddPathTopologicalMinorModel_subcubic`:
  single-cut subdivision factorization of a subcubic odd minor model.
* `SimpleGraph.IsOddMinor.exists_evenCutSubdivision_oddPathTopologicalMinor_subcubic`:
  single-cut subdivision factorization of a subcubic odd minor.
* `SimpleGraph.IsOddMinor.isEvenSubdivision_of_forall_ncard_neighborSet_le_three`,
  `SimpleGraph.IsOddMinor.isEvenSubdivision_of_forall_degree_le_three`,
  `SimpleGraph.isOddMinor_iff_isEvenSubdivision_of_forall_ncard_neighborSet_le_three`,
  `SimpleGraph.isOddMinor_iff_isEvenSubdivision_of_forall_degree_le_three`: equivalence between
  odd minors and iterated even subdivisions for subcubic pattern graphs.
* `SimpleGraph.IsEvenSubdivision.forall_ncard_neighborSet_le`,
  `SimpleGraph.IsEvenSubdivision.forall_degree_le`,
  `SimpleGraph.not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_of_ncard_le_three`,
  `SimpleGraph.not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_of_degree_le_three`,
  `SimpleGraph.exists_isOddMinor_not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4`,
  `SimpleGraph.isEvenSubdivision_cycleGraph_three_five_witness`,
  `SimpleGraph.not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_cycleGraph_three`:
  degree-bound preservation under iterated even subdivisions and concrete separation witnesses.
-/

@[expose] public section

namespace SimpleGraph

section SubcubicOddMinor

universe u
variable {W V : Type*}

private lemma mem_dropLast_support_of_isPath {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support.dropLast) : z ∈ q.support ∧ z ≠ y := by
  refine ⟨List.mem_of_mem_dropLast hz, fun hzy ↦ ?_⟩
  have hnodup : q.support.Nodup := hq.support_nodup
  have hconcat : q.support.dropLast ++ [y] = q.support := by
    have hlast := Walk.getLast_support q
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rwa [hlast] at happ
  rw [← hconcat, List.nodup_append'] at hnodup
  exact hnodup.2.2 hz (hzy ▸ List.mem_singleton.mpr rfl)

private lemma exists_first_hit [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (P : V → Prop) (h : ∃ x ∈ p.support, P x) :
    ∃ (c : V) (hc : c ∈ p.support), P c ∧ ∀ y ∈ (p.takeUntil c hc).support, P y → y = c := by
  induction p with
  | @nil u =>
    rcases h with ⟨x, hx, hPx⟩
    rw [Walk.mem_support_nil_iff] at hx
    subst hx
    refine ⟨x, Walk.start_mem_support _, hPx, fun y hy _ ↦ ?_⟩
    simpa using hy
  | @cons u v w hadj q ih =>
    by_cases hPu : P u
    · refine ⟨u, Walk.start_mem_support _, hPu, fun y hy _ ↦ ?_⟩
      rw [Walk.takeUntil_first] at hy
      exact Walk.mem_support_nil_iff.mp hy
    · rcases h with ⟨x, hx, hPx⟩
      rw [Walk.support_cons, List.mem_cons] at hx
      have hxq : x ∈ q.support := hx.resolve_left fun hxu ↦ hPu (hxu ▸ hPx)
      obtain ⟨c, hc_q, hPc, hfirst⟩ := ih ⟨x, hxq, hPx⟩
      have huc : u ≠ c := fun huc ↦ hPu (huc ▸ hPc)
      have hc_p : c ∈ (Walk.cons hadj q).support := List.mem_of_mem_tail hc_q
      refine ⟨c, hc_p, hPc, fun y hy hPy ↦ ?_⟩
      rw [Walk.takeUntil_cons hc_q huc hadj, Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy_q
      · exact False.elim (hPu hPy)
      · exact hfirst y hy_q hPy

private lemma mem_support_map_induce {G : SimpleGraph V} {B : Set V}
    {a b : ↥B} (p : (G.induce B).Walk a b) {z : V}
    (hz : z ∈ (p.map (Embedding.induce B).toHom).support) :
    ∃ y : ↥B, y ∈ p.support ∧ y.1 = z := by
  rw [Walk.support_map] at hz
  exact List.mem_map.mp hz

private lemma even_length_cutSubgraph_walk_iff {G : SimpleGraph V} {c : V → Bool} :
    ∀ {a b : V} (p : (G.cutSubgraph c).Walk a b), Even p.length ↔ c a = c b
  | _, _, .nil => by simp
  | a, b, @Walk.cons _ _ _ y _ hadj q => by
    have ih := even_length_cutSubgraph_walk_iff q
    have hflip : c a ≠ c y := hadj.2
    rw [Walk.length_cons, Nat.even_add_one, ih]
    cases h1 : c a <;> cases h2 : c y <;> cases h3 : c b <;>
      simp only [h1, h2] at hflip <;>
      first | exact absurd rfl hflip | decide

private lemma exists_center_paths_fin3 {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (y : Fin 3 → V) (hy : ∀ i, y i ∈ B) :
    ∃ (c : V), c ∈ B ∧ ∃ q : ∀ i : Fin 3, G.Walk c (y i),
      (∀ i, (q i).IsPath) ∧
      (∀ i z, z ∈ (q i).support → z ∈ B) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ (q i).support → z ∈ (q j).support → z = c := by
  classical
  have hι_inj : Function.Injective (Embedding.induce B (G := G)).toHom := Subtype.val_injective
  obtain ⟨w₀₁⟩ := hconn.preconnected ⟨y 0, hy 0⟩ ⟨y 1, hy 1⟩
  let p₀₁ : (G.induce B).Walk ⟨y 0, hy 0⟩ ⟨y 1, hy 1⟩ := w₀₁.bypass
  have hp₀₁ : p₀₁.IsPath := w₀₁.bypass_isPath
  obtain ⟨w₂₀⟩ := hconn.preconnected ⟨y 2, hy 2⟩ ⟨y 0, hy 0⟩
  let p₂₀ : (G.induce B).Walk ⟨y 2, hy 2⟩ ⟨y 0, hy 0⟩ := w₂₀.bypass
  have hp₂₀ : p₂₀.IsPath := w₂₀.bypass_isPath
  obtain ⟨c₀, hc₀_p₂₀, hc₀_p₀₁, hfirst⟩ :=
    exists_first_hit p₂₀ (fun a ↦ a ∈ p₀₁.support)
      ⟨⟨y 0, hy 0⟩, Walk.end_mem_support _, Walk.start_mem_support _⟩
  let r : ∀ i : Fin 3, (G.induce B).Walk c₀ ⟨y i, hy i⟩
    | 0 => (p₀₁.takeUntil c₀ hc₀_p₀₁).reverse
    | 1 => p₀₁.dropUntil c₀ hc₀_p₀₁
    | 2 => (p₂₀.takeUntil c₀ hc₀_p₂₀).reverse
  have hr_path : ∀ i : Fin 3, (r i).IsPath
    | 0 => (hp₀₁.takeUntil hc₀_p₀₁).reverse
    | 1 => hp₀₁.dropUntil hc₀_p₀₁
    | 2 => (hp₂₀.takeUntil hc₀_p₂₀).reverse
  have hd01 : ∀ a : ↥B, a ∈ (r 0).support → a ∈ (r 1).support → a = c₀ := by
    intro a ha₀ ha₁
    rw [Walk.support_reverse, List.mem_reverse] at ha₀
    by_contra hne
    have hp_app : ((p₀₁.takeUntil c₀ hc₀_p₀₁).append (p₀₁.dropUntil c₀ hc₀_p₀₁)).IsPath :=
      (p₀₁.take_spec hc₀_p₀₁).symm ▸ hp₀₁
    exact (hp_app.ne_of_mem_support_of_append hne ha₀ ha₁) rfl
  have hd02 : ∀ a : ↥B, a ∈ (r 0).support → a ∈ (r 2).support → a = c₀ := by
    intro a ha₀ ha₂
    rw [Walk.support_reverse, List.mem_reverse] at ha₀ ha₂
    exact hfirst a ha₂ (p₀₁.support_takeUntil_subset_support hc₀_p₀₁ ha₀)
  have hd12 : ∀ a : ↥B, a ∈ (r 1).support → a ∈ (r 2).support → a = c₀ := by
    intro a ha₁ ha₂
    rw [Walk.support_reverse, List.mem_reverse] at ha₂
    exact hfirst a ha₂ (p₀₁.support_dropUntil_subset_support hc₀_p₀₁ ha₁)
  refine ⟨(Embedding.induce B).toHom c₀, c₀.2,
    fun i ↦ (r i).map (Embedding.induce B).toHom,
    fun i ↦ (hr_path i).map hι_inj, ?_, ?_⟩
  · intro i z hz
    rcases mem_support_map_induce (r i) hz with ⟨a, _, rfl⟩
    exact a.2
  · intro i j hij z hzi hzj
    rcases mem_support_map_induce (r i) hzi with ⟨a₁, ha₁, rfl⟩
    rcases mem_support_map_induce (r j) hzj with ⟨a₂, ha₂, heq⟩
    have ha : a₂ = a₁ := Subtype.ext heq
    subst ha
    suffices a₂ = c₀ from congrArg Subtype.val this
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd01 a₂ ha₁ ha₂
    · exact hd02 a₂ ha₁ ha₂
    · exact hd01 a₂ ha₂ ha₁
    · exact absurd rfl hij
    · exact hd12 a₂ ha₁ ha₂
    · exact hd02 a₂ ha₂ ha₁
    · exact hd12 a₂ ha₂ ha₁
    · exact absurd rfl hij

private lemma exists_center_paths_of_ncard_le_three {G : SimpleGraph V} {B : Set V}
    (hB_nonempty : B.Nonempty) (hconn : (G.induce B).Connected)
    {N : Set W} (hfin : N.Finite) (hdeg : N.ncard ≤ 3) (x : N → V) (hx : ∀ u, x u ∈ B) :
    ∃ (c : V), c ∈ B ∧ ∃ q : ∀ u : N, G.Walk c (x u),
      (∀ u, (q u).IsPath) ∧
      (∀ u z, z ∈ (q u).support → z ∈ B) ∧
      ∀ u₁ u₂, u₁ ≠ u₂ → ∀ z, z ∈ (q u₁).support → z ∈ (q u₂).support → z = c := by
  classical
  by_cases hN : Nonempty N
  · obtain ⟨u₀⟩ := hN
    let ft : Fintype N := hfin.fintype
    have hn : Fintype.card N ≤ 3 := by
      rw [Set.fintypeCard_eq_ncard]
      exact hdeg
    let emb : N ↪ Fin 3 := (Fintype.equivFin N).toEmbedding.trans (Fin.castLEEmb hn)
    let y : Fin 3 → V := fun i ↦ if h : ∃ u : N, emb u = i then x h.choose else x u₀
    have hy : ∀ i : Fin 3, y i ∈ B := fun i ↦ by
      dsimp [y]
      split_ifs with h
      · exact hx h.choose
      · exact hx u₀
    have hy_emb : ∀ u : N, y (emb u) = x u := fun u ↦ by
      have hex : ∃ u' : N, emb u' = emb u := ⟨u, rfl⟩
      dsimp [y]
      rw [dite_eq_left hex, emb.injective hex.choose_spec]
    obtain ⟨c, hc, q₃, hq₃_path, hq₃_B, hq₃_disj⟩ := exists_center_paths_fin3 hconn y hy
    refine ⟨c, hc, fun u ↦ (q₃ (emb u)).copy rfl (hy_emb u),
      fun u ↦ by simpa using hq₃_path (emb u),
      fun u z hz ↦ hq₃_B (emb u) z (by simpa using hz),
      fun u₁ u₂ hne z hz₁ hz₂ ↦ hq₃_disj (emb u₁) (emb u₂) (emb.injective.ne hne) z
        (by simpa using hz₁) (by simpa using hz₂)⟩
  · rw [not_nonempty_iff] at hN
    obtain ⟨c, hc⟩ := hB_nonempty
    exact ⟨c, hc, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
      fun u ↦ isEmptyElim u, fun u₁ ↦ isEmptyElim u₁⟩

private lemma isPath_append_edge_reverse {G : SimpleGraph V} {B₁ B₂ : Set V}
    (hdisj : Disjoint B₁ B₂) {c₁ x₁ c₂ x₂ : V}
    {q₁ : G.Walk c₁ x₁} {q₂ : G.Walk c₂ x₂} (hadj : G.Adj x₁ x₂)
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hB₁ : ∀ z ∈ q₁.support, z ∈ B₁) (hB₂ : ∀ z ∈ q₂.support, z ∈ B₂) :
    (q₁.append (Walk.cons hadj q₂.reverse)).IsPath := by
  have hdisj_left := Set.disjoint_left.mp hdisj
  have hrhs_path : (Walk.cons hadj q₂.reverse).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hq₂.reverse, fun hx₁_mem ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hx₁_mem
    exact hdisj_left (hB₁ x₁ q₁.end_mem_support) (hB₂ x₁ hx₁_mem)
  rw [Walk.isPath_append']
  refine ⟨hq₁.dropLast, hrhs_path, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨hz₁_supp, hz_ne_x₁⟩ := mem_dropLast_support_of_isPath hq₁ hz₁
  rw [Walk.support_cons, List.mem_cons] at hz₂
  rcases hz₂ with rfl | hz₂_rev
  · exact hz_ne_x₁ rfl
  · rw [Walk.support_reverse, List.mem_reverse] at hz₂_rev
    exact hdisj_left (hB₁ z hz₁_supp) (hB₂ z hz₂_rev)

private lemma exists_symmetric_witness_endpoints_mono {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} {c : V → Bool} (hB : IsOddMinorModel H G B c) :
    ∃ x : ∀ ⦃w u : W⦄, H.Adj w u → V,
      (∀ ⦃w u : W⦄ (h : H.Adj w u), x h ∈ B w) ∧
      ∀ ⦃u v : W⦄ (h : H.Adj u v), G.Adj (x h) (x h.symm) ∧ c (x h) = c (x h.symm) := by
  classical
  have hex_edge : ∀ e : H.edgeSet,
      ∃ x₁ ∈ B (Quot.out e.1).1, ∃ x₂ ∈ B (Quot.out e.1).2, G.Adj x₁ x₂ ∧ c x₁ = c x₂ := by
    intro e
    have hmk : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have hadj : H.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
      rw [← mem_edgeSet, hmk]
      exact e.2
    exact hB.exists_adj_mono hadj
  let x₁ : H.edgeSet → V := fun e ↦ (hex_edge e).choose
  let x₂ : H.edgeSet → V := fun e ↦ (hex_edge e).choose_spec.2.choose
  let x : ∀ ⦃w u : W⦄, H.Adj w u → V := fun w u h ↦
    if (Quot.out s(w, u)).1 = w then
      x₁ ⟨s(w, u), H.mem_edgeSet.mpr h⟩
    else
      x₂ ⟨s(w, u), H.mem_edgeSet.mpr h⟩
  refine ⟨x, ?_, ?_⟩
  · intro w u h
    dsimp [x]
    split_ifs with hw
    · have hm : x₁ ⟨s(w, u), H.mem_edgeSet.mpr h⟩ ∈ B (Quot.out s(w, u)).1 :=
        (hex_edge ⟨s(w, u), H.mem_edgeSet.mpr h⟩).choose_spec.1
      rwa [hw] at hm
    · have hmk : s((Quot.out s(w, u)).1, (Quot.out s(w, u)).2) = s(w, u) := Quot.out_eq s(w, u)
      have hw₂ : (Quot.out s(w, u)).2 = w :=
        (Sym2.eq_iff.mp hmk).elim (fun h1 ↦ (hw h1.1).elim) And.right
      have hm : x₂ ⟨s(w, u), H.mem_edgeSet.mpr h⟩ ∈ B (Quot.out s(w, u)).2 :=
        (hex_edge ⟨s(w, u), H.mem_edgeSet.mpr h⟩).choose_spec.2.choose_spec.1
      rwa [hw₂] at hm
  · intro u v h
    have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
    have he_eq :
        (⟨s(v, u), H.mem_edgeSet.mpr h.symm⟩ : H.edgeSet) = ⟨s(u, v), H.mem_edgeSet.mpr h⟩ :=
      Subtype.ext hcomm
    have hadj₁₂ : G.Adj (x₁ ⟨s(u, v), H.mem_edgeSet.mpr h⟩) (x₂ ⟨s(u, v), H.mem_edgeSet.mpr h⟩) :=
      (hex_edge ⟨s(u, v), H.mem_edgeSet.mpr h⟩).choose_spec.2.choose_spec.2.1
    have hcol₁₂ : c (x₁ ⟨s(u, v), H.mem_edgeSet.mpr h⟩) = c (x₂ ⟨s(u, v), H.mem_edgeSet.mpr h⟩) :=
      (hex_edge ⟨s(u, v), H.mem_edgeSet.mpr h⟩).choose_spec.2.choose_spec.2.2
    dsimp [x]
    rw [he_eq]
    have hmk : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
    rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [ite_eq_left h1, ite_eq_right (by rw [hcomm, h1]; exact h.ne)]
      exact ⟨hadj₁₂, hcol₁₂⟩
    · rw [ite_eq_right (by rw [h1]; exact h.ne.symm), ite_eq_left (by rw [hcomm]; exact h1)]
      exact ⟨hadj₁₂.symm, hcol₁₂.symm⟩

private lemma two_le_length_of_even_of_ne {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (heven : Even p.length) (hne : u ≠ v) : 2 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ q =>
    simp only [Walk.length_cons] at heven ⊢
    obtain ⟨k, hk⟩ := heven
    omega

private lemma odd_sub_one_of_even_of_two_le {n : ℕ} (heven : Even n) (hlen : 2 ≤ n) :
    Odd (n - 1) := by
  obtain ⟨k, hk⟩ := heven
  refine ⟨k - 1, ?_⟩
  omega

private lemma adj_start_getVert_one {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hlen : 1 ≤ p.length) : G.Adj u (p.getVert 1) := by
  have hadj := p.adj_getVert_succ (i := 0) hlen
  simpa using hadj

private lemma drop_one_isPath_and_props {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    (p.drop 1).IsPath ∧
    (p.drop 1).length = p.length - 1 ∧
    u ∉ (p.drop 1).support ∧
    (p.drop 1).support ⊆ p.support ∧
    p.getVert 1 ∈ p.support ∧
    p.getVert 1 ≠ u ∧
    p.getVert 1 ≠ v := by
  refine ⟨hp.drop 1, p.drop_length 1, ?_, (p.isSubwalk_drop 1).support_subset,
    p.getVert_mem_support 1, (adj_start_getVert_one p (by omega)).ne.symm, fun heq ↦ ?_⟩
  · intro hu_mem
    rcases p with _ | ⟨_, _ | ⟨_, r⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [Walk.cons_isPath_iff] at hp
      exact hp.2 hu_mem
  · rcases p with _ | ⟨hadj₁, _ | ⟨hadj₂, r⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [Walk.cons_isPath_iff] at hp
      have hnodup : (Walk.cons hadj₂ r).support.Nodup := hp.1.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at heq
      rw [heq] at hnodup
      exact hnodup.1 r.end_mem_support

private lemma isPath_copy {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') (hp : p.IsPath) : (p.copy hu hv).IsPath := by
  subst hu hv
  simpa using hp

private lemma odd_length_copy {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') (hp : Odd p.length) : Odd (p.copy hu hv).length := by
  rwa [Walk.length_copy]

private lemma mem_support_copy {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') {z : V} (hz : z ∈ (p.copy hu hv).support) :
    z ∈ p.support := by
  rwa [Walk.support_copy] at hz

/-- **Subcubic Odd-Minor Cut-Subdivision Factorization (Model Form)**: if `(B, c)` is an odd minor
model of `H` in `G` and every vertex of `H` has finite open neighborhood of cardinality at most `3`,
then subdividing the color-crossing edge cut `F = H.edgeCutSet {w | c (center w) = true}` yields
a graph `H.evenlySubdivideSet F` admitting an odd-path topological minor model in `G`. -/
theorem
    IsOddMinorModel.exists_evenCutSubdivision_oddPathTopologicalMinorModel_subcubic
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} {c : V → Bool}
    (hB : IsOddMinorModel H G B c)
    (hfin : ∀ w : W, (H.neighborSet w).Finite)
    (hdeg : ∀ w : W, (H.neighborSet w).ncard ≤ 3) :
    ∃ (X : Set W) (f : W ⊕ H.edgeCutSet X → V),
      IsOddPathTopologicalMinorModel (H.evenlySubdivideSet (H.edgeCutSet X)) G f := by
  classical
  obtain ⟨x, hx_mem, hx_adj⟩ := exists_symmetric_witness_endpoints_mono hB
  have hstar : ∀ w : W, ∃ (c₀ : V), c₀ ∈ B w ∧
      ∃ q : ∀ u : H.neighborSet w, (G.cutSubgraph c).Walk c₀ (x u.2),
        (∀ u, (q u).IsPath) ∧
        (∀ u z, z ∈ (q u).support → z ∈ B w) ∧
        ∀ u₁ u₂, u₁ ≠ u₂ → ∀ z, z ∈ (q u₁).support → z ∈ (q u₂).support → z = c₀ :=
    fun w ↦ exists_center_paths_of_ncard_le_three (hB.nonempty w) (hB.cut_connected w)
      (hfin w) (hdeg w) (fun u ↦ x u.2) (fun u ↦ hx_mem u.2)
  let center : W → V := fun w ↦ (hstar w).choose
  have hcenter_mem : ∀ w : W, center w ∈ B w := fun w ↦ (hstar w).choose_spec.1
  let qcut : ∀ (w : W) (u : H.neighborSet w), (G.cutSubgraph c).Walk (center w) (x u.2) :=
    fun w ↦ (hstar w).choose_spec.2.choose
  let φ : G.cutSubgraph c →g G := { toFun := id, map_rel' := fun h ↦ h.1 }
  let q : ∀ (w : W) (u : H.neighborSet w), G.Walk (center w) (x u.2) :=
    fun w u ↦ (qcut w u).map φ
  have hq_path : ∀ (w : W) (u : H.neighborSet w), (q w u).IsPath :=
    fun w u ↦ ((hstar w).choose_spec.2.choose_spec.1 u).map Function.injective_id
  have hq_B : ∀ (w : W) (u : H.neighborSet w) (z : V), z ∈ (q w u).support → z ∈ B w := by
    intro w u z hz
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨z', hz', rfl⟩
    exact (hstar w).choose_spec.2.choose_spec.2.1 u z' hz'
  have hq_disj : ∀ (w : W) (u₁ u₂ : H.neighborSet w), u₁ ≠ u₂ →
      ∀ z : V, z ∈ (q w u₁).support → z ∈ (q w u₂).support → z = center w := by
    intro w u₁ u₂ hne z hz₁ hz₂
    rw [Walk.support_map, List.mem_map] at hz₁ hz₂
    rcases hz₁ with ⟨z₁, hz₁', rfl⟩
    rcases hz₂ with ⟨z₂, hz₂', heq⟩
    have hzz : z₂ = z₁ := heq
    subst hzz
    exact (hstar w).choose_spec.2.choose_spec.2.2 u₁ u₂ hne z₂ hz₁' hz₂'
  have hq_even : ∀ (w : W) (u : H.neighborSet w),
      Even (q w u).length ↔ c (center w) = c (x u.2) := by
    intro w u
    simpa [q] using even_length_cutSubgraph_walk_iff (qcut w u)
  have hcenter_inj : Function.Injective center := by
    intro w₁ w₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hcenter_mem w₁) (heq ▸ hcenter_mem w₂)
  let P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (center u) (center v) :=
    fun u v h ↦ (q u ⟨v, h⟩).append (Walk.cons (hx_adj h).1 (q v ⟨u, h.symm⟩).reverse)
  have hP_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath := fun u v h ↦
    isPath_append_edge_reverse (hB.disjoint h.ne) (hx_adj h).1
      (hq_path u ⟨v, h⟩) (hq_path v ⟨u, h.symm⟩) (hq_B u ⟨v, h⟩) (hq_B v ⟨u, h.symm⟩)
  have hP_even : ∀ ⦃u v : W⦄ (h : H.Adj u v),
      Even (P h).length ↔ c (center u) ≠ c (center v) := by
    intro u v h
    have hlen : (P h).length = (q u ⟨v, h⟩).length + ((q v ⟨u, h.symm⟩).length + 1) := by
      simp [P, Walk.length_append, Walk.length_cons, Walk.length_reverse]
    rw [hlen, Nat.even_add, Nat.even_add_one, hq_even u ⟨v, h⟩, hq_even v ⟨u, h.symm⟩,
      (hx_adj h).2]
    cases c (center u) <;> cases c (center v) <;> cases c (x h.symm) <;> decide
  have hP_odd : ∀ ⦃u v : W⦄ (h : H.Adj u v),
      Odd (P h).length ↔ c (center u) = c (center v) := by
    intro u v h
    rw [← Nat.not_even_iff_odd, hP_even h, not_not]
  have hP_sub : ∀ ⦃u v : W⦄ (h : H.Adj u v) {z : V},
      z ∈ (P h).support → (z ∈ (q u ⟨v, h⟩).support ∧ z ∈ B u) ∨
        (z ∈ (q v ⟨u, h.symm⟩).support ∧ z ∈ B v) := by
    intro u v h z hz
    dsimp [P] at hz
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hzu | rfl | hzv
    · exact Or.inl ⟨hzu, hq_B u ⟨v, h⟩ z hzu⟩
    · exact Or.inl ⟨(q u ⟨v, h⟩).end_mem_support, hx_mem h⟩
    · exact Or.inr ⟨hzv, hq_B v ⟨u, h.symm⟩ z hzv⟩
  have hP_avoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W),
      center w ∈ (P h).support → w = u ∨ w = v := by
    intro u v h w hw
    rcases hP_sub h hw with ⟨_, hBu⟩ | ⟨_, hBv⟩
    · left
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hcenter_mem w) hBu
    · right
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hcenter_mem w) hBv
  have hP_disj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = center u₁ ∨ z = center v₁) ∧ (z = center u₂ ∨ z = center v₂) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    have hbranch_eq : ∀ {a b : W}, z ∈ B a → z ∈ B b → a = b := by
      intro a b ha hb
      by_contra hab
      exact Set.disjoint_left.mp (hB.disjoint hab) ha hb
    rcases hP_sub h₁ hz₁ with ⟨hzq₁, hzB₁⟩ | ⟨hzq₁, hzB₁⟩ <;>
    rcases hP_sub h₂ hz₂ with ⟨hzq₂, hzB₂⟩ | ⟨hzq₂, hzB₂⟩
    · have hu : u₁ = u₂ := hbranch_eq hzB₁ hzB₂
      subst hu
      have hv_ne : (⟨v₁, h₁⟩ : H.neighborSet u₁) ≠ ⟨v₂, h₂⟩ := fun hv ↦
        hne (by have hv' : v₁ = v₂ := congrArg Subtype.val hv; rw [hv'])
      have hzc : z = center u₁ := hq_disj u₁ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ hv_ne z hzq₁ hzq₂
      exact ⟨Or.inl hzc, Or.inl hzc⟩
    · have hu : u₁ = v₂ := hbranch_eq hzB₁ hzB₂
      subst hu
      have hv_ne : (⟨v₁, h₁⟩ : H.neighborSet u₁) ≠ ⟨u₂, h₂.symm⟩ := fun hv ↦
        hne (by have hv' : v₁ = u₂ := congrArg Subtype.val hv; rw [hv', Sym2.eq_swap])
      have hzc : z = center u₁ := hq_disj u₁ ⟨v₁, h₁⟩ ⟨u₂, h₂.symm⟩ hv_ne z hzq₁ hzq₂
      exact ⟨Or.inl hzc, Or.inr hzc⟩
    · have hv : v₁ = u₂ := hbranch_eq hzB₁ hzB₂
      subst hv
      have hu_ne : (⟨u₁, h₁.symm⟩ : H.neighborSet v₁) ≠ ⟨v₂, h₂⟩ := fun hu ↦
        hne (by have hu' : u₁ = v₂ := congrArg Subtype.val hu; rw [hu', Sym2.eq_swap])
      have hzc : z = center v₁ := hq_disj v₁ ⟨u₁, h₁.symm⟩ ⟨v₂, h₂⟩ hu_ne z hzq₁ hzq₂
      exact ⟨Or.inr hzc, Or.inl hzc⟩
    · have hv : v₁ = v₂ := hbranch_eq hzB₁ hzB₂
      subst hv
      have hu_ne : (⟨u₁, h₁.symm⟩ : H.neighborSet v₁) ≠ ⟨u₂, h₂.symm⟩ := fun hu ↦
        hne (by have hu' : u₁ = u₂ := congrArg Subtype.val hu; rw [hu'])
      have hzc : z = center v₁ := hq_disj v₁ ⟨u₁, h₁.symm⟩ ⟨u₂, h₂.symm⟩ hu_ne z hzq₁ hzq₂
      exact ⟨Or.inr hzc, Or.inr hzc⟩
  let X : Set W := {w : W | c (center w) = true}
  let F : Set (Sym2 W) := H.edgeCutSet X
  let H' : SimpleGraph (W ⊕ F) := H.evenlySubdivideSet F
  have hsym_mem_F : ∀ ⦃u v : W⦄, H.Adj u v → (s(u, v) ∈ F ↔ c (center u) ≠ c (center v)) := by
    intro u v huv
    rw [sym2_mem_edgeCutSet_iff]
    simp only [X, Set.mem_ofPred_eq, Bool.not_eq_true]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hne ↦ ⟨huv, ?_⟩⟩
    · rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> rw [hu, hv] <;> decide
    · cases hu : c (center u) <;> cases hv : c (center v) <;>
        simp only [hu, hv] at hne <;> simp_all
  let a_e : F → W := fun e ↦ (Quot.out e.1).1
  let b_e : F → W := fun e ↦ (Quot.out e.1).2
  have he_mk : ∀ e : F, s(a_e e, b_e e) = e.1 := fun e ↦ Quot.out_eq e.1
  have he_adj : ∀ e : F, H.Adj (a_e e) (b_e e) := fun e ↦
    H.mem_edgeSet.mp (he_mk e ▸ H.edgeCutSet_subset_edgeSet X e.2)
  have he_even : ∀ e : F, Even (P (he_adj e)).length := fun e ↦
    (hP_even (he_adj e)).mpr ((hsym_mem_F (he_adj e)).mp (he_mk e ▸ e.2))
  have he_len : ∀ e : F, 2 ≤ (P (he_adj e)).length := fun e ↦
    two_le_length_of_even_of_ne (P (he_adj e)) (he_even e) (hcenter_inj.ne (he_adj e).ne)
  let splitVert : F → V := fun e ↦ (P (he_adj e)).getVert 1
  let f : W ⊕ F → V := Sum.elim center splitVert
  have hsplit_ne_a : ∀ e : F, splitVert e ≠ center (a_e e) := fun e ↦
    (drop_one_isPath_and_props (P (he_adj e)) (hP_path (he_adj e)) (he_len e)).2.2.2.2.2.1
  have hsplit_ne_b : ∀ e : F, splitVert e ≠ center (b_e e) := fun e ↦
    (drop_one_isPath_and_props (P (he_adj e)) (hP_path (he_adj e)) (he_len e)).2.2.2.2.2.2
  have hsplit_ne_center : ∀ (w : W) (e : F), splitVert e ≠ center w := by
    intro w e heq
    have hmem : center w ∈ (P (he_adj e)).support :=
      heq ▸ (P (he_adj e)).getVert_mem_support 1
    rcases hP_avoid (he_adj e) w hmem with rfl | rfl
    · exact hsplit_ne_a e heq
    · exact hsplit_ne_b e heq
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    cases x₁ with
    | inl w₁ =>
      cases x₂ with
      | inl w₂ => exact congrArg Sum.inl (hcenter_inj heq)
      | inr e₂ => exact False.elim (hsplit_ne_center w₁ e₂ heq.symm)
    | inr e₁ =>
      cases x₂ with
      | inl w₂ => exact False.elim (hsplit_ne_center w₂ e₁ heq)
      | inr e₂ =>
        by_contra hne
        have hne_e : e₁ ≠ e₂ := fun h ↦ hne (congrArg Sum.inr h)
        have he_ne : s(a_e e₁, b_e e₁) ≠ s(a_e e₂, b_e e₂) := by
          rw [he_mk e₁, he_mk e₂]
          exact fun h ↦ hne_e (Subtype.ext h)
        have heq_sv : splitVert e₁ = splitVert e₂ := heq
        have hm₁ : splitVert e₁ ∈ (P (he_adj e₁)).support :=
          (P (he_adj e₁)).getVert_mem_support 1
        have hm₂ : splitVert e₁ ∈ (P (he_adj e₂)).support := by
          rw [heq_sv]
          exact (P (he_adj e₂)).getVert_mem_support 1
        rcases (hP_disj (he_adj e₁) (he_adj e₂) he_ne (splitVert e₁) hm₁ hm₂).1 with
          ha | hb
        · exact hsplit_ne_a e₁ ha
        · exact hsplit_ne_b e₁ hb
  let q₁ : ∀ e : F, G.Walk (center (a_e e)) (splitVert e) := fun e ↦
    (adj_start_getVert_one (P (he_adj e)) (by have := he_len e; omega)).toWalk
  let q₂ : ∀ e : F, G.Walk (splitVert e) (center (b_e e)) := fun e ↦
    (P (he_adj e)).drop 1
  have hq₁_path : ∀ e : F, (q₁ e).IsPath := fun e ↦
    (adj_start_getVert_one (P (he_adj e)) (by have := he_len e; omega)).isPath_toWalk
  have hq₂_path : ∀ e : F, (q₂ e).IsPath := fun e ↦
    (drop_one_isPath_and_props (P (he_adj e)) (hP_path (he_adj e)) (he_len e)).1
  have hq₁_odd : ∀ e : F, Odd (q₁ e).length := fun _ ↦ by
    simp [q₁]
  have hq₂_odd : ∀ e : F, Odd (q₂ e).length := fun e ↦ by
    have hlen2 : (q₂ e).length = (P (he_adj e)).length - 1 :=
      (drop_one_isPath_and_props (P (he_adj e)) (hP_path (he_adj e)) (he_len e)).2.1
    rw [hlen2]
    exact odd_sub_one_of_even_of_two_le (he_even e) (he_len e)
  have hq₁_sub : ∀ e : F, (q₁ e).support ⊆ (P (he_adj e)).support := by
    intro e z hz
    simp only [q₁, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact (P (he_adj e)).start_mem_support
    · exact (P (he_adj e)).getVert_mem_support 1
  have hq₂_sub : ∀ e : F, (q₂ e).support ⊆ (P (he_adj e)).support := fun e ↦
    (drop_one_isPath_and_props (P (he_adj e)) (hP_path (he_adj e)) (he_len e)).2.2.2.1
  have ha_not_mem_q₂ : ∀ e : F, center (a_e e) ∉ (q₂ e).support := fun e ↦
    (drop_one_isPath_and_props (P (he_adj e)) (hP_path (he_adj e)) (he_len e)).2.2.1
  have hb_not_mem_q₁ : ∀ e : F, center (b_e e) ∉ (q₁ e).support := by
    intro e hb
    simp only [q₁, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with hba | hbm
    · exact (he_adj e).ne.symm (hcenter_inj hba)
    · exact hsplit_ne_b e hbm.symm
  have hq₁_q₂_inter : ∀ (e : F) (z : V),
      z ∈ (q₁ e).support → z ∈ (q₂ e).support → z = splitVert e := by
    intro e z hz₁ hz₂
    simp only [q₁, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz₁
    rcases hz₁ with rfl | rfl
    · exact False.elim (ha_not_mem_q₂ e hz₂)
    · rfl
  let P' : ∀ ⦃x₁ x₂ : W ⊕ F⦄, H'.Adj x₁ x₂ → G.Walk (f x₁) (f x₂) := fun x₁ x₂ h' ↦
    match x₁, x₂ with
    | Sum.inl u, Sum.inl v => P ((evenlySubdivideSet_adj_inl_inl H F u v).mp h').1
    | Sum.inl w, Sum.inr e =>
      if hw : w = a_e e then
        (q₁ e).copy (congrArg center hw.symm) rfl
      else
        have hwb : w = b_e e := by
          have hmem : w ∈ s(a_e e, b_e e) :=
            (he_mk e).symm ▸ (evenlySubdivideSet_adj_inl_inr H F w e).mp h'
          exact (Sym2.mem_iff.mp hmem).resolve_left hw
        (q₂ e).reverse.copy (congrArg center hwb.symm) rfl
    | Sum.inr e, Sum.inl w =>
      if hw : w = a_e e then
        (q₁ e).reverse.copy rfl (congrArg center hw.symm)
      else
        have hwb : w = b_e e := by
          have hmem : w ∈ s(a_e e, b_e e) :=
            (he_mk e).symm ▸ (evenlySubdivideSet_adj_inr_inl H F e w).mp h'
          exact (Sym2.mem_iff.mp hmem).resolve_left hw
        (q₂ e).copy rfl (congrArg center hwb.symm)
    | Sum.inr e₁, Sum.inr e₂ =>
      False.elim ((evenlySubdivideSet_adj_inr_inr H F e₁ e₂).mp h')
  refine ⟨X, f, IsOddPathTopologicalMinorModel.of_unsymmetrized hf_inj P' ?_ ?_ ?_ ?_⟩
  · intro x₁ x₂ h'
    cases x₁ with
    | inl u =>
      cases x₂ with
      | inl v =>
        dsimp [P']
        exact hP_path ((evenlySubdivideSet_adj_inl_inl H F u v).mp h').1
      | inr e =>
        dsimp [P']
        split_ifs
        · exact isPath_copy (q₁ e) _ rfl (hq₁_path e)
        · exact isPath_copy (q₂ e).reverse _ rfl (hq₂_path e).reverse
    | inr e =>
      cases x₂ with
      | inl w =>
        dsimp [P']
        split_ifs
        · exact isPath_copy (q₁ e).reverse rfl _ (hq₁_path e).reverse
        · exact isPath_copy (q₂ e) rfl _ (hq₂_path e)
      | inr e₂ => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e e₂).mp h')
  · intro x₁ x₂ h'
    cases x₁ with
    | inl u =>
      cases x₂ with
      | inl v =>
        dsimp [P']
        have hadj := (evenlySubdivideSet_adj_inl_inl H F u v).mp h'
        exact (hP_odd hadj.1).mpr (by
          by_contra hne
          exact hadj.2 ((hsym_mem_F hadj.1).mpr hne))
      | inr e =>
        dsimp [P']
        split_ifs
        · exact odd_length_copy (q₁ e) _ rfl (hq₁_odd e)
        · exact odd_length_copy (q₂ e).reverse _ rfl (by simpa using hq₂_odd e)
    | inr e =>
      cases x₂ with
      | inl w =>
        dsimp [P']
        split_ifs
        · exact odd_length_copy (q₁ e).reverse rfl _ (by simpa using hq₁_odd e)
        · exact odd_length_copy (q₂ e) rfl _ (hq₂_odd e)
      | inr e₂ => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e e₂).mp h')
  · have hsupp_parent : ∀ ⦃x₁ x₂ : W ⊕ F⦄ (h' : H'.Adj x₁ x₂),
        (∀ w : W, center w ∈ (P' h').support → Sum.inl w = x₁ ∨ Sum.inl w = x₂) ∧
        (∀ e₀ : F, splitVert e₀ ∈ (P' h').support → Sum.inr e₀ = x₁ ∨ Sum.inr e₀ = x₂) := by
      intro x₁ x₂ h'
      cases x₁ with
      | inl u =>
        cases x₂ with
        | inl v =>
          dsimp [P']
          have hadj := (evenlySubdivideSet_adj_inl_inl H F u v).mp h'
          refine ⟨fun w hw ↦ ?_, fun e₀ he₀ ↦ ?_⟩
          · exact (hP_avoid hadj.1 w hw).imp (congrArg Sum.inl) (congrArg Sum.inl)
          · by_cases heq_e : e₀.1 = s(u, v)
            · exact False.elim (hadj.2 (heq_e ▸ e₀.2))
            · have he_ne : s(a_e e₀, b_e e₀) ≠ s(u, v) := by rwa [he_mk e₀]
              rcases (hP_disj (he_adj e₀) hadj.1 he_ne (splitVert e₀)
                ((P (he_adj e₀)).getVert_mem_support 1) he₀).1 with ha | hb
              · exact False.elim (hsplit_ne_a e₀ ha)
              · exact False.elim (hsplit_ne_b e₀ hb)
        | inr e =>
          refine ⟨fun w hw ↦ ?_, fun e₀ he₀ ↦ ?_⟩
          · dsimp [P'] at hw
            split_ifs at hw with hwa
            · have hw' := mem_support_copy (q₁ e) _ rfl hw
              have hmem : center w ∈ (P (he_adj e)).support := hq₁_sub e hw'
              rcases hP_avoid (he_adj e) w hmem with rfl | rfl
              · exact Or.inl (congrArg Sum.inl hwa.symm)
              · exact False.elim (hb_not_mem_q₁ e hw')
            · have hw' := mem_support_copy (q₂ e).reverse _ rfl hw
              rw [Walk.support_reverse, List.mem_reverse] at hw'
              have hmem : center w ∈ (P (he_adj e)).support := hq₂_sub e hw'
              rcases hP_avoid (he_adj e) w hmem with rfl | rfl
              · exact False.elim (ha_not_mem_q₂ e hw')
              · have hwb : u = b_e e := by
                  have hm : u ∈ s(a_e e, b_e e) :=
                    (he_mk e).symm ▸ (evenlySubdivideSet_adj_inl_inr H F u e).mp h'
                  exact (Sym2.mem_iff.mp hm).resolve_left hwa
                exact Or.inl (congrArg Sum.inl hwb.symm)
          · have he₀_P : splitVert e₀ ∈ (P (he_adj e)).support := by
              dsimp [P'] at he₀
              split_ifs at he₀
              · exact hq₁_sub e (mem_support_copy (q₁ e) _ rfl he₀)
              · have he₀' := mem_support_copy (q₂ e).reverse _ rfl he₀
                rw [Walk.support_reverse, List.mem_reverse] at he₀'
                exact hq₂_sub e he₀'
            by_cases heq_e : e₀ = e
            · exact Or.inr (congrArg Sum.inr heq_e)
            · have he_ne : s(a_e e₀, b_e e₀) ≠ s(a_e e, b_e e) := by
                rw [he_mk e₀, he_mk e]
                exact fun h ↦ heq_e (Subtype.ext h)
              rcases (hP_disj (he_adj e₀) (he_adj e) he_ne (splitVert e₀)
                ((P (he_adj e₀)).getVert_mem_support 1) he₀_P).1 with ha | hb
              · exact False.elim (hsplit_ne_a e₀ ha)
              · exact False.elim (hsplit_ne_b e₀ hb)
      | inr e =>
        cases x₂ with
        | inl w =>
          refine ⟨fun w₀ hw ↦ ?_, fun e₀ he₀ ↦ ?_⟩
          · dsimp [P'] at hw
            split_ifs at hw with hwa
            · have hw' := mem_support_copy (q₁ e).reverse rfl _ hw
              rw [Walk.support_reverse, List.mem_reverse] at hw'
              have hmem : center w₀ ∈ (P (he_adj e)).support := hq₁_sub e hw'
              rcases hP_avoid (he_adj e) w₀ hmem with rfl | rfl
              · exact Or.inr (congrArg Sum.inl hwa.symm)
              · exact False.elim (hb_not_mem_q₁ e hw')
            · have hw' := mem_support_copy (q₂ e) rfl _ hw
              have hmem : center w₀ ∈ (P (he_adj e)).support := hq₂_sub e hw'
              rcases hP_avoid (he_adj e) w₀ hmem with rfl | rfl
              · exact False.elim (ha_not_mem_q₂ e hw')
              · have hwb : w = b_e e := by
                  have hm : w ∈ s(a_e e, b_e e) :=
                    (he_mk e).symm ▸ (evenlySubdivideSet_adj_inr_inl H F e w).mp h'
                  exact (Sym2.mem_iff.mp hm).resolve_left hwa
                exact Or.inr (congrArg Sum.inl hwb.symm)
          · have he₀_P : splitVert e₀ ∈ (P (he_adj e)).support := by
              dsimp [P'] at he₀
              split_ifs at he₀
              · have he₀' := mem_support_copy (q₁ e).reverse rfl _ he₀
                rw [Walk.support_reverse, List.mem_reverse] at he₀'
                exact hq₁_sub e he₀'
              · exact hq₂_sub e (mem_support_copy (q₂ e) rfl _ he₀)
            by_cases heq_e : e₀ = e
            · exact Or.inl (congrArg Sum.inr heq_e)
            · have he_ne : s(a_e e₀, b_e e₀) ≠ s(a_e e, b_e e) := by
                rw [he_mk e₀, he_mk e]
                exact fun h ↦ heq_e (Subtype.ext h)
              rcases (hP_disj (he_adj e₀) (he_adj e) he_ne (splitVert e₀)
                ((P (he_adj e₀)).getVert_mem_support 1) he₀_P).1 with ha | hb
              · exact False.elim (hsplit_ne_a e₀ ha)
              · exact False.elim (hsplit_ne_b e₀ hb)
        | inr e₂ => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e e₂).mp h')
    intro x₁ x₂ h' z' hz'
    obtain ⟨hw, he⟩ := hsupp_parent h'
    cases z' with
    | inl w => exact hw w hz'
    | inr e₀ => exact he e₀ hz'
  · let parentEdge : W ⊕ F → W ⊕ F → Sym2 W
      | Sum.inl u, Sum.inl v => s(u, v)
      | Sum.inl _, Sum.inr e => e.1
      | Sum.inr e, Sum.inl _ => e.1
      | Sum.inr e₁, Sum.inr _ => e₁.1
    have hparent_spec : ∀ ⦃x₁ x₂ : W ⊕ F⦄ (h' : H'.Adj x₁ x₂),
        ∃ (u₀ v₀ : W) (h₀ : H.Adj u₀ v₀),
          s(u₀, v₀) = parentEdge x₁ x₂ ∧ (P' h').support ⊆ (P h₀).support := by
      intro x₁ x₂ h'
      cases x₁ with
      | inl u =>
        cases x₂ with
        | inl v =>
          refine ⟨u, v, ((evenlySubdivideSet_adj_inl_inl H F u v).mp h').1, rfl, ?_⟩
          exact fun z hz ↦ hz
        | inr e =>
          refine ⟨a_e e, b_e e, he_adj e, he_mk e, fun z hz ↦ ?_⟩
          dsimp [P'] at hz
          split_ifs at hz
          · exact hq₁_sub e (mem_support_copy (q₁ e) _ rfl hz)
          · have hz' := mem_support_copy (q₂ e).reverse _ rfl hz
            rw [Walk.support_reverse, List.mem_reverse] at hz'
            exact hq₂_sub e hz'
      | inr e =>
        cases x₂ with
        | inl w =>
          refine ⟨a_e e, b_e e, he_adj e, he_mk e, fun z hz ↦ ?_⟩
          dsimp [P'] at hz
          split_ifs at hz
          · have hz' := mem_support_copy (q₁ e).reverse rfl _ hz
            rw [Walk.support_reverse, List.mem_reverse] at hz'
            exact hq₁_sub e hz'
          · exact hq₂_sub e (mem_support_copy (q₂ e) rfl _ hz)
        | inr e₂ => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e e₂).mp h')
    have hcenter_mem_endpoints : ∀ ⦃x₁ x₂ : W ⊕ F⦄ (h' : H'.Adj x₁ x₂) (w : W),
        center w ∈ (P' h').support → center w = f x₁ ∨ center w = f x₂ := by
      intro x₁ x₂ h' w hw
      cases x₁ with
      | inl u =>
        cases x₂ with
        | inl v =>
          dsimp [P'] at hw
          exact (hP_avoid ((evenlySubdivideSet_adj_inl_inl H F u v).mp h').1 w hw).imp
            (congrArg center) (congrArg center)
        | inr e =>
          dsimp [P'] at hw
          split_ifs at hw with hwa
          · have hw' := mem_support_copy (q₁ e) _ rfl hw
            rcases hP_avoid (he_adj e) w (hq₁_sub e hw') with rfl | rfl
            · exact Or.inl (congrArg center hwa.symm)
            · exact False.elim (hb_not_mem_q₁ e hw')
          · have hw' := mem_support_copy (q₂ e).reverse _ rfl hw
            rw [Walk.support_reverse, List.mem_reverse] at hw'
            rcases hP_avoid (he_adj e) w (hq₂_sub e hw') with rfl | rfl
            · exact False.elim (ha_not_mem_q₂ e hw')
            · have hwb : u = b_e e := by
                have hm : u ∈ s(a_e e, b_e e) :=
                  (he_mk e).symm ▸ (evenlySubdivideSet_adj_inl_inr H F u e).mp h'
                exact (Sym2.mem_iff.mp hm).resolve_left hwa
              exact Or.inl (congrArg center hwb.symm)
      | inr e =>
        cases x₂ with
        | inl w₀ =>
          dsimp [P'] at hw
          split_ifs at hw with hwa
          · have hw' := mem_support_copy (q₁ e).reverse rfl _ hw
            rw [Walk.support_reverse, List.mem_reverse] at hw'
            rcases hP_avoid (he_adj e) w (hq₁_sub e hw') with rfl | rfl
            · exact Or.inr (congrArg center hwa.symm)
            · exact False.elim (hb_not_mem_q₁ e hw')
          · have hw' := mem_support_copy (q₂ e) rfl _ hw
            rcases hP_avoid (he_adj e) w (hq₂_sub e hw') with rfl | rfl
            · exact False.elim (ha_not_mem_q₂ e hw')
            · have hwb : w₀ = b_e e := by
                have hm : w₀ ∈ s(a_e e, b_e e) :=
                  (he_mk e).symm ▸ (evenlySubdivideSet_adj_inr_inl H F e w₀).mp h'
                exact (Sym2.mem_iff.mp hm).resolve_left hwa
              exact Or.inr (congrArg center hwb.symm)
        | inr e₂ => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e e₂).mp h')
    have hsplit_half_sub : ∀ (w : W) (e : F) (h' : H'.Adj (Sum.inl w) (Sum.inr e)),
        (w = a_e e ∧ (P' h').support ⊆ (q₁ e).support) ∨
        (w = b_e e ∧ (P' h').support ⊆ (q₂ e).support) := by
      intro w e h'
      dsimp [P']
      split_ifs with hwa
      · refine Or.inl ⟨hwa, fun z hz ↦ mem_support_copy (q₁ e) _ rfl hz⟩
      · have hwb : w = b_e e := by
          have hm : w ∈ s(a_e e, b_e e) :=
            (he_mk e).symm ▸ (evenlySubdivideSet_adj_inl_inr H F w e).mp h'
          exact (Sym2.mem_iff.mp hm).resolve_left hwa
        refine Or.inr ⟨hwb, fun z hz ↦ ?_⟩
        have hz' := mem_support_copy (q₂ e).reverse _ rfl hz
        rwa [Walk.support_reverse, List.mem_reverse] at hz'
    have hsplit_half_sub_symm : ∀ (e : F) (w : W) (h' : H'.Adj (Sum.inr e) (Sum.inl w)),
        (w = a_e e ∧ (P' h').support ⊆ (q₁ e).support) ∨
        (w = b_e e ∧ (P' h').support ⊆ (q₂ e).support) := by
      intro e w h'
      dsimp [P']
      split_ifs with hwa
      · refine Or.inl ⟨hwa, fun z hz ↦ ?_⟩
        have hz' := mem_support_copy (q₁ e).reverse rfl _ hz
        rwa [Walk.support_reverse, List.mem_reverse] at hz'
      · have hwb : w = b_e e := by
          have hm : w ∈ s(a_e e, b_e e) :=
            (he_mk e).symm ▸ (evenlySubdivideSet_adj_inr_inl H F e w).mp h'
          exact (Sym2.mem_iff.mp hm).resolve_left hwa
        exact Or.inr ⟨hwb, fun z hz ↦ mem_support_copy (q₂ e) rfl _ hz⟩
    intro x₁ y₁ x₂ y₂ h₁' h₂' hne z hz₁ hz₂
    by_cases hpe : parentEdge x₁ y₁ = parentEdge x₂ y₂
    · cases x₁ with
      | inl u₁ =>
        cases y₁ with
        | inl v₁ =>
          cases x₂ with
          | inl u₂ =>
            cases y₂ with
            | inl v₂ =>
              have hsym_eq : s(u₁, v₁) = s(u₂, v₂) := hpe
              rcases Sym2.eq_iff.mp hsym_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hne rfl)
              · exact False.elim (hne Sym2.eq_swap)
            | inr e₂ =>
              have hadj₁ := (evenlySubdivideSet_adj_inl_inl H F u₁ v₁).mp h₁'
              have he_eq : s(u₁, v₁) = e₂.1 := hpe
              exact False.elim (hadj₁.2 (he_eq ▸ e₂.2))
          | inr e₂ =>
            cases y₂ with
            | inl w₂ =>
              have hadj₁ := (evenlySubdivideSet_adj_inl_inl H F u₁ v₁).mp h₁'
              have he_eq : s(u₁, v₁) = e₂.1 := hpe
              exact False.elim (hadj₁.2 (he_eq ▸ e₂.2))
            | inr e₂' => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e₂ e₂').mp h₂')
        | inr e₁ =>
          cases x₂ with
          | inl u₂ =>
            cases y₂ with
            | inl v₂ =>
              have hadj₂ := (evenlySubdivideSet_adj_inl_inl H F u₂ v₂).mp h₂'
              have he_eq : e₁.1 = s(u₂, v₂) := hpe
              exact False.elim (hadj₂.2 (he_eq ▸ e₁.2))
            | inr e₂ =>
              obtain rfl : e₁ = e₂ := Subtype.ext hpe
              rcases hsplit_half_sub u₁ e₁ h₁' with ⟨rfl, hsub₁⟩ | ⟨rfl, hsub₁⟩ <;>
              rcases hsplit_half_sub u₂ e₁ h₂' with ⟨rfl, hsub₂⟩ | ⟨rfl, hsub₂⟩
              · exact False.elim (hne rfl)
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₁ hz₁) (hsub₂ hz₂)
                exact ⟨Or.inr hz_eq, Or.inr hz_eq⟩
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₂ hz₂) (hsub₁ hz₁)
                exact ⟨Or.inr hz_eq, Or.inr hz_eq⟩
              · exact False.elim (hne rfl)
          | inr e₂ =>
            cases y₂ with
            | inl w₂ =>
              obtain rfl : e₁ = e₂ := Subtype.ext hpe
              rcases hsplit_half_sub u₁ e₁ h₁' with ⟨rfl, hsub₁⟩ | ⟨rfl, hsub₁⟩ <;>
              rcases hsplit_half_sub_symm e₁ w₂ h₂' with ⟨rfl, hsub₂⟩ | ⟨rfl, hsub₂⟩
              · exact False.elim (hne Sym2.eq_swap)
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₁ hz₁) (hsub₂ hz₂)
                exact ⟨Or.inr hz_eq, Or.inl hz_eq⟩
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₂ hz₂) (hsub₁ hz₁)
                exact ⟨Or.inr hz_eq, Or.inl hz_eq⟩
              · exact False.elim (hne Sym2.eq_swap)
            | inr e₂' => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e₂ e₂').mp h₂')
      | inr e₁ =>
        cases y₁ with
        | inl w₁ =>
          cases x₂ with
          | inl u₂ =>
            cases y₂ with
            | inl v₂ =>
              have hadj₂ := (evenlySubdivideSet_adj_inl_inl H F u₂ v₂).mp h₂'
              have he_eq : e₁.1 = s(u₂, v₂) := hpe
              exact False.elim (hadj₂.2 (he_eq ▸ e₁.2))
            | inr e₂ =>
              obtain rfl : e₁ = e₂ := Subtype.ext hpe
              rcases hsplit_half_sub_symm e₁ w₁ h₁' with ⟨rfl, hsub₁⟩ | ⟨rfl, hsub₁⟩ <;>
              rcases hsplit_half_sub u₂ e₁ h₂' with ⟨rfl, hsub₂⟩ | ⟨rfl, hsub₂⟩
              · exact False.elim (hne Sym2.eq_swap)
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₁ hz₁) (hsub₂ hz₂)
                exact ⟨Or.inl hz_eq, Or.inr hz_eq⟩
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₂ hz₂) (hsub₁ hz₁)
                exact ⟨Or.inl hz_eq, Or.inr hz_eq⟩
              · exact False.elim (hne Sym2.eq_swap)
          | inr e₂ =>
            cases y₂ with
            | inl w₂ =>
              obtain rfl : e₁ = e₂ := Subtype.ext hpe
              rcases hsplit_half_sub_symm e₁ w₁ h₁' with ⟨rfl, hsub₁⟩ | ⟨rfl, hsub₁⟩ <;>
              rcases hsplit_half_sub_symm e₁ w₂ h₂' with ⟨rfl, hsub₂⟩ | ⟨rfl, hsub₂⟩
              · exact False.elim (hne rfl)
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₁ hz₁) (hsub₂ hz₂)
                exact ⟨Or.inl hz_eq, Or.inl hz_eq⟩
              · have hz_eq := hq₁_q₂_inter e₁ z (hsub₂ hz₂) (hsub₁ hz₁)
                exact ⟨Or.inl hz_eq, Or.inl hz_eq⟩
              · exact False.elim (hne rfl)
            | inr e₂' => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e₂ e₂').mp h₂')
        | inr e₁' => exact False.elim ((evenlySubdivideSet_adj_inr_inr H F e₁ e₁').mp h₁')
    · obtain ⟨u₁, v₁, h₁, hsym₁, hsub₁⟩ := hparent_spec h₁'
      obtain ⟨u₂, v₂, h₂, hsym₂, hsub₂⟩ := hparent_spec h₂'
      have hsym_ne : s(u₁, v₁) ≠ s(u₂, v₂) := by rwa [hsym₁, hsym₂]
      obtain ⟨hz_end, _⟩ := hP_disj h₁ h₂ hsym_ne z (hsub₁ hz₁) (hsub₂ hz₂)
      rcases hz_end with rfl | rfl
      · exact ⟨hcenter_mem_endpoints h₁' u₁ hz₁, hcenter_mem_endpoints h₂' u₁ hz₂⟩
      · exact ⟨hcenter_mem_endpoints h₁' v₁ hz₁, hcenter_mem_endpoints h₂' v₁ hz₂⟩

/-- **Subcubic Odd-Minor Cut-Subdivision Factorization**: if `H` is an odd minor of `G` and every
vertex of `H` has finite open neighborhood of cardinality at most `3`, then there exists a vertex
subset `X : Set W` such that `H.evenlySubdivideSet (H.edgeCutSet X)` is an odd-path topological
minor of `G`. -/
theorem
    IsOddMinor.exists_evenCutSubdivision_oddPathTopologicalMinor_subcubic
    {H : SimpleGraph W} {G : SimpleGraph V}
    (hmin : IsOddMinor H G)
    (hfin : ∀ w : W, (H.neighborSet w).Finite)
    (hdeg : ∀ w : W, (H.neighborSet w).ncard ≤ 3) :
    ∃ X : Set W, IsOddPathTopologicalMinor (H.evenlySubdivideSet (H.edgeCutSet X)) G := by
  rcases hmin with ⟨B, c, hB⟩
  obtain ⟨X, f, hf⟩ :=
    hB.exists_evenCutSubdivision_oddPathTopologicalMinorModel_subcubic hfin hdeg
  refine ⟨X, ?_⟩
  rw [isOddPathTopologicalMinor_iff]
  exact ⟨f, hf⟩

/-- **Subcubic Odd-Minor to Even-Subdivision Theorem**: if `H : SimpleGraph W` and
`G : SimpleGraph V` (`W, V : Type u`) satisfy `IsOddMinor H G` and every vertex of `H` has finite
open neighborhood of cardinality at most `3`, then `G` is an iterated even subdivision of `H`. -/
theorem IsOddMinor.isEvenSubdivision_of_forall_ncard_neighborSet_le_three
    {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (hmin : IsOddMinor H G)
    (hfin : ∀ w : W, (H.neighborSet w).Finite)
    (hdeg : ∀ w : W, (H.neighborSet w).ncard ≤ 3) :
    IsEvenSubdivision H G := by
  obtain ⟨X, htop⟩ :=
    hmin.exists_evenCutSubdivision_oddPathTopologicalMinor_subcubic hfin hdeg
  exact (IsEvenSubdivision.of_evenlySubdivideCut H X).trans
    (IsEvenSubdivision.of_oddPathTopologicalMinor htop)

/-- **Subcubic Odd-Minor / Even-Subdivision Equivalence (`Set.ncard` form)**: if every vertex of
`H : SimpleGraph W` (`W, V : Type u`) has finite open neighborhood of cardinality at most `3`, then
`IsOddMinor H G ↔ IsEvenSubdivision H G`. -/
theorem isOddMinor_iff_isEvenSubdivision_of_forall_ncard_neighborSet_le_three
    {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (hfin : ∀ w : W, (H.neighborSet w).Finite)
    (hdeg : ∀ w : W, (H.neighborSet w).ncard ≤ 3) :
    IsOddMinor H G ↔ IsEvenSubdivision H G :=
  ⟨fun h ↦ h.isEvenSubdivision_of_forall_ncard_neighborSet_le_three hfin hdeg,
    IsEvenSubdivision.isOddMinor⟩

/-- **Subcubic Odd-Minor to Even-Subdivision Theorem (Locally Finite Degree Form)**: if
`H : SimpleGraph W` is locally finite of maximum degree at most `3`, then `IsOddMinor H G` implies
`IsEvenSubdivision H G`. -/
theorem IsOddMinor.isEvenSubdivision_of_forall_degree_le_three
    {W V : Type u} {H : SimpleGraph W} [H.LocallyFinite] {G : SimpleGraph V}
    (hmin : IsOddMinor H G) (hdeg : ∀ w : W, H.degree w ≤ 3) :
    IsEvenSubdivision H G := by
  refine hmin.isEvenSubdivision_of_forall_ncard_neighborSet_le_three
    (fun w ↦ Set.toFinite (H.neighborSet w)) fun w ↦ ?_
  rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  exact hdeg w

/-- **Subcubic Odd-Minor / Even-Subdivision Equivalence (Locally Finite Degree Form)**: if
`H : SimpleGraph W` is locally finite of maximum degree at most `3`, then
`IsOddMinor H G ↔ IsEvenSubdivision H G`. -/
theorem isOddMinor_iff_isEvenSubdivision_of_forall_degree_le_three
    {W V : Type u} {H : SimpleGraph W} [H.LocallyFinite] {G : SimpleGraph V}
    (hdeg : ∀ w : W, H.degree w ≤ 3) :
    IsOddMinor H G ↔ IsEvenSubdivision H G :=
  ⟨fun h ↦ h.isEvenSubdivision_of_forall_degree_le_three hdeg,
    IsEvenSubdivision.isOddMinor⟩

/-- **Degree Upper-Bound Preservation under Iterated Even Subdivisions**: if `IsEvenSubdivision H G`
and every vertex of `G` has finite open neighborhood of cardinality at most `k`, then every vertex
of `H` also has finite open neighborhood of cardinality at most `k`. -/
theorem IsEvenSubdivision.forall_ncard_neighborSet_le
    {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsEvenSubdivision H G) {k : ℕ}
    (hG : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ k) :
    ∀ w : W, (H.neighborSet w).Finite ∧ (H.neighborSet w).ncard ≤ k := by
  classical
  induction h with
  | @of_iso W' V' H' G' e =>
    intro w
    have hfin : (H'.neighborSet w).Finite := (hG (e w)).1.of_equiv _ (e.mapNeighborSet w).symm
    let _ : Fintype (H'.neighborSet w) := hfin.fintype
    let _ : Fintype (G'.neighborSet (e w)) := (hG (e w)).1.fintype
    have hnc : (H'.neighborSet w).ncard = (G'.neighborSet (e w)).ncard := by
      rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
      exact Fintype.card_congr (e.mapNeighborSet w)
    exact ⟨hfin, hnc ▸ (hG (e w)).2⟩
  | @of_oddPathTopologicalMinor W' V' H' G' htop =>
    intro w
    rw [isOddPathTopologicalMinor_iff] at htop
    obtain ⟨f, hf⟩ := htop
    have hf_tm := hf.isTopologicalMinorModel
    have henc := hf_tm.encard_neighborSet_le w
    have hfin : (H'.neighborSet w).Finite := (hG (f w)).1.finite_of_encard_le henc
    exact ⟨hfin, (hf_tm.ncard_neighborSet_le w (hG (f w)).1).trans (hG (f w)).2⟩
  | @of_evenlySubdivideCut V' G' X =>
    intro v
    let F : Set (Sym2 V') := G'.edgeCutSet X
    let G'' : SimpleGraph (V' ⊕ F) := G'.evenlySubdivideSet F
    let toFun : G'.neighborSet v → G''.neighborSet (Sum.inl v) := fun u ↦
      if hmem : s(v, u.1) ∈ F then
        ⟨Sum.inr ⟨s(v, u.1), hmem⟩,
          (evenlySubdivideSet_adj_inl_inr G' F v ⟨s(v, u.1), hmem⟩).mpr
            (Sym2.mem_mk_left v u.1)⟩
      else
        ⟨Sum.inl u.1,
          (evenlySubdivideSet_adj_inl_inl G' F v u.1).mpr ⟨u.2, hmem⟩⟩
    have hinj : Function.Injective toFun := by
      intro u₁ u₂ heq
      have hval : (toFun u₁ : V' ⊕ F) = (toFun u₂ : V' ⊕ F) := congrArg Subtype.val heq
      dsimp [toFun] at hval
      by_cases h₁ : s(v, u₁.1) ∈ F <;> by_cases h₂ : s(v, u₂.1) ∈ F
      · rw [dite_eq_left h₁, dite_eq_left h₂] at hval
        simp only [Sum.inr.injEq, Subtype.mk.injEq] at hval
        apply Subtype.ext
        rcases Sym2.eq_iff.mp hval with ⟨_, hu⟩ | ⟨hvu₂, _⟩
        · exact hu
        · exact False.elim (u₂.2.ne hvu₂)
      · rw [dite_eq_left h₁, dite_eq_right h₂] at hval
        cases hval
      · rw [dite_eq_right h₁, dite_eq_left h₂] at hval
        cases hval
      · rw [dite_eq_right h₁, dite_eq_right h₂] at hval
        simp only [Sum.inl.injEq] at hval
        exact Subtype.ext hval
    let emb : G'.neighborSet v ↪ G''.neighborSet (Sum.inl v) := ⟨toFun, hinj⟩
    have henc : (G'.neighborSet v).encard ≤ (G''.neighborSet (Sum.inl v)).encard := emb.encard_le
    have hfin : (G'.neighborSet v).Finite := (hG (Sum.inl v)).1.finite_of_encard_le henc
    have hnc : (G'.neighborSet v).ncard ≤ (G''.neighborSet (Sum.inl v)).ncard := by
      rwa [← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq, (hG (Sum.inl v)).1.cast_ncard_eq]
    exact ⟨hfin, hnc.trans (hG (Sum.inl v)).2⟩
  | trans _ _ ih₁ ih₂ =>
    exact ih₁ (ih₂ hG)

/-- **Degree Upper-Bound Preservation under Iterated Even Subdivisions (Locally Finite Form)**: if
`IsEvenSubdivision H G` for locally finite graphs `H, G` and every vertex of `G` has degree at
most `k`, then every vertex of `H` has degree at most `k`. -/
theorem IsEvenSubdivision.forall_degree_le
    {W V : Type u} {H : SimpleGraph W} [H.LocallyFinite]
    {G : SimpleGraph V} [G.LocallyFinite]
    (h : IsEvenSubdivision H G) {k : ℕ} (hG : ∀ v : V, G.degree v ≤ k) :
    ∀ w : W, H.degree w ≤ k := by
  intro w
  have hres := h.forall_ncard_neighborSet_le (k := k) (fun v ↦ by
    refine ⟨Set.toFinite (G.neighborSet v), ?_⟩
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    exact hG v) w
  rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  exact hres.2

end SubcubicOddMinor

section Witnesses

universe u

private def splitK14 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 4 ∨ v = 5)) ∨
    ((u = 2 ∨ u = 3) ∧ v = 0) ∨
    ((u = 4 ∨ u = 5) ∧ v = 1)
  symm.symm u v := by
    fin_cases u <;> fin_cases v <;> decide
  loopless.irrefl u := by
    fin_cases u <;> decide

private instance instDecidableRelSplitK14Adj : DecidableRel splitK14.Adj := by
  intro u v
  dsimp [splitK14]
  infer_instance

private lemma splitK14_degree_le_three : ∀ v : Fin 6, splitK14.degree v ≤ 3 := by
  intro v
  fin_cases v <;> decide

private lemma completeBipartiteGraph_fin1_fin4_ncard_inl_zero :
    ((completeBipartiteGraph (Fin 1) (Fin 4)).neighborSet (Sum.inl 0)).ncard = 4 := by
  have hrange : (completeBipartiteGraph (Fin 1) (Fin 4)).neighborSet (Sum.inl 0) =
      Set.range Sum.inr := by
    ext x
    rcases x with i | j <;> simp
  rw [hrange, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma isOddMinor_completeBipartiteGraph_fin1_fin4_splitK14 :
    IsOddMinor (completeBipartiteGraph (Fin 1) (Fin 4)) splitK14 := by
  let B : Fin 1 ⊕ Fin 4 → Set (Fin 6)
    | Sum.inl _ => {0, 1}
    | Sum.inr 0 => {2}
    | Sum.inr 1 => {3}
    | Sum.inr 2 => {4}
    | Sum.inr 3 => {5}
  let c : Fin 6 → Bool := fun i ↦ decide (i = 0 ∨ i = 2 ∨ i = 3)
  refine ⟨B, c, ?_, ?_, ?_, ?_⟩
  · intro u
    rcases u with i | j
    · fin_cases i
      exact ⟨0, by simp [B]⟩
    · fin_cases j
      · exact ⟨2, by simp [B]⟩
      · exact ⟨3, by simp [B]⟩
      · exact ⟨4, by simp [B]⟩
      · exact ⟨5, by simp [B]⟩
  · intro u
    rw [connected_iff]
    rcases u with i | j
    · fin_cases i
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨0, by simp [B]⟩⟩⟩
      have hadj : (splitK14.cutSubgraph c).induce (B (Sum.inl 0)) |>.Adj
          ⟨0, by simp [B]⟩ ⟨1, by simp [B]⟩ := by
        refine ⟨by decide, ?_⟩
        change c 0 ≠ c 1
        decide
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact .refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact .refl _
    · fin_cases j
      · exact ⟨Preconnected.of_subsingleton, ⟨⟨2, by simp [B]⟩⟩⟩
      · exact ⟨Preconnected.of_subsingleton, ⟨⟨3, by simp [B]⟩⟩⟩
      · exact ⟨Preconnected.of_subsingleton, ⟨⟨4, by simp [B]⟩⟩⟩
      · exact ⟨Preconnected.of_subsingleton, ⟨⟨5, by simp [B]⟩⟩⟩
  · intro u v hne
    rw [Set.disjoint_left]
    intro x hxu hxv
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · fin_cases i₁; fin_cases i₂; exact hne rfl
    · fin_cases i₁; fin_cases j₂ <;> simp [B] at hxu hxv <;> omega
    · fin_cases j₁ <;> fin_cases i₂ <;> simp [B] at hxu hxv <;> omega
    · fin_cases j₁ <;> fin_cases j₂ <;> simp [B] at hxu hxv <;> first | exact hne rfl | omega
  · intro u v hadj
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · simp at hadj
    · fin_cases i₁; fin_cases j₂
      · exact ⟨0, by simp [B], 2, by simp [B], by decide, by decide⟩
      · exact ⟨0, by simp [B], 3, by simp [B], by decide, by decide⟩
      · exact ⟨1, by simp [B], 4, by simp [B], by decide, by decide⟩
      · exact ⟨1, by simp [B], 5, by simp [B], by decide, by decide⟩
    · fin_cases j₁ <;> fin_cases i₂
      · exact ⟨2, by simp [B], 0, by simp [B], by decide, by decide⟩
      · exact ⟨3, by simp [B], 0, by simp [B], by decide, by decide⟩
      · exact ⟨4, by simp [B], 1, by simp [B], by decide, by decide⟩
      · exact ⟨5, by simp [B], 1, by simp [B], by decide, by decide⟩
    · simp at hadj

private lemma isOddMinor_ulift_of_isOddMinor {A B : Type} {H : SimpleGraph A} {G : SimpleGraph B}
    (h : IsOddMinor H G) :
    IsOddMinor (H.comap (Equiv.ulift.{u, 0})) (G.comap (Equiv.ulift.{u, 0})) := by
  rcases h with ⟨br, c, hne, hconn, hdisj, hadj⟩
  refine ⟨fun u ↦ Equiv.ulift ⁻¹' br u.down, fun v ↦ c v.down, fun u ↦ ?_, fun u ↦ ?_,
    fun u₁ u₂ hne_u ↦ ?_, fun u₁ u₂ huv ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hne u.down
    exact ⟨⟨x⟩, hx⟩
  · let φ : (G.cutSubgraph c).induce (br u.down) →g
        ((G.comap Equiv.ulift).cutSubgraph (fun v ↦ c v.down)).induce
          (Equiv.ulift ⁻¹' br u.down) :=
      { toFun := fun z ↦ ⟨⟨z.1⟩, z.2⟩
        map_rel' := id }
    rw [connected_iff]
    obtain ⟨x₀, hx₀⟩ := hne u.down
    refine ⟨fun x y ↦ ?_, ⟨⟨⟨x₀⟩, hx₀⟩⟩⟩
    obtain ⟨w⟩ := (hconn u.down).preconnected ⟨x.1.down, x.2⟩ ⟨y.1.down, y.2⟩
    exact ⟨w.map φ⟩
  · exact (hdisj (fun h ↦ hne_u (Equiv.ulift.injective h))).preimage Equiv.ulift
  · obtain ⟨x, hx, y, hy, hxy, hcxy⟩ := hadj huv
    exact ⟨⟨x⟩, hx, ⟨y⟩, hy, hxy, hcxy⟩

/-- Negative witness: no graph `G` in which every vertex has finite open neighborhood of
cardinality at most `3` can be an iterated even subdivision of `K_{1,4}`
(`(completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift`). -/
theorem
    not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_of_ncard_le_three
    {V : Type u} {G : SimpleGraph V}
    (hG : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 3) :
    ¬ IsEvenSubdivision ((completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0}) G := by
  classical
  intro heven
  have hle := (heven.forall_ncard_neighborSet_le (k := 3) hG ⟨Sum.inl 0⟩).2
  let iso : (completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0} ≃g
      completeBipartiteGraph (Fin 1) (Fin 4) :=
    Iso.comap Equiv.ulift.{u, 0} (completeBipartiteGraph (Fin 1) (Fin 4))
  let _ : Fintype (((completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0}).neighborSet
      ⟨Sum.inl 0⟩) := (Set.toFinite _).fintype
  let _ : Fintype ((completeBipartiteGraph (Fin 1) (Fin 4)).neighborSet (Sum.inl 0)) :=
    (Set.toFinite _).fintype
  have hnc : (((completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0}).neighborSet
      ⟨Sum.inl 0⟩).ncard = 4 := by
    rw [← Set.fintypeCard_eq_ncard]
    have hcard : Fintype.card (((completeBipartiteGraph (Fin 1) (Fin 4)).comap
        Equiv.ulift.{u, 0}).neighborSet ⟨Sum.inl 0⟩) =
        Fintype.card ((completeBipartiteGraph (Fin 1) (Fin 4)).neighborSet (Sum.inl 0)) :=
      Fintype.card_congr (iso.mapNeighborSet ⟨Sum.inl 0⟩)
    rw [hcard, Set.fintypeCard_eq_ncard, completeBipartiteGraph_fin1_fin4_ncard_inl_zero]
  omega

/-- Negative witness (locally finite degree form): no locally finite graph `G` of maximum degree at
most `3` can be an iterated even subdivision of `K_{1,4}`. -/
theorem not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_of_degree_le_three
    {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : ∀ v : V, G.degree v ≤ 3) :
    ¬ IsEvenSubdivision ((completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0}) G := by
  refine not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_of_ncard_le_three
    fun v ↦ ⟨Set.toFinite (G.neighborSet v), ?_⟩
  rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  exact hG v

/-- Sharpness witness for the degree-`3` hypothesis on the pattern graph: there exists a finite
graph `G : SimpleGraph (ULift.{u} (Fin 6))` in which every vertex has finite open neighborhood of
cardinality at most `3` containing `K_{1,4}` as an odd minor, whereas `G` is not an iterated even
subdivision of `K_{1,4}`. -/
theorem exists_isOddMinor_not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4 :
    ∃ G : SimpleGraph (ULift.{u} (Fin 6)),
      (∀ v : ULift.{u} (Fin 6), (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 3) ∧
      IsOddMinor ((completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0}) G ∧
      ¬ IsEvenSubdivision
          ((completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0}) G := by
  classical
  let G : SimpleGraph (ULift.{u} (Fin 6)) := splitK14.comap Equiv.ulift.{u, 0}
  have hG : ∀ v : ULift.{u} (Fin 6), (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 3 := by
    intro v
    have hfin : (G.neighborSet v).Finite := Set.toFinite (G.neighborSet v)
    let _ : Fintype (G.neighborSet v) := hfin.fintype
    refine ⟨hfin, ?_⟩
    rw [← Set.fintypeCard_eq_ncard]
    have hcard : Fintype.card (G.neighborSet v) = Fintype.card (splitK14.neighborSet v.down) :=
      Fintype.card_congr ((Iso.comap (Equiv.ulift.{u, 0}) splitK14).mapNeighborSet v)
    rw [hcard, card_neighborSet_eq_degree]
    exact splitK14_degree_le_three v.down
  have hodd :
      IsOddMinor ((completeBipartiteGraph (Fin 1) (Fin 4)).comap Equiv.ulift.{u, 0}) G :=
    isOddMinor_ulift_of_isOddMinor.{u} isOddMinor_completeBipartiteGraph_fin1_fin4_splitK14
  exact ⟨G, hG, hodd,
    not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_of_ncard_le_three hG⟩

/-- Positive witness: `cycleGraph 5` is an iterated even subdivision of `cycleGraph 3`. -/
theorem isEvenSubdivision_cycleGraph_three_five_witness :
    IsEvenSubdivision (cycleGraph 3) (cycleGraph 5) :=
  isEvenSubdivision_cycleGraph_three_five

/-- Negative witness: `cycleGraph 3` is not an iterated even subdivision of `K_{1,4}`
(`completeBipartiteGraph (Fin 1) (Fin 4)`). -/
theorem not_isEvenSubdivision_completeBipartiteGraph_fin1_fin4_cycleGraph_three :
    ¬ IsEvenSubdivision (completeBipartiteGraph (Fin 1) (Fin 4)) (cycleGraph 3) := by
  intro heven
  have hle := (heven.forall_ncard_neighborSet_le (k := 3) (fun v ↦ by
    refine ⟨Set.toFinite ((cycleGraph 3).neighborSet v), ?_⟩
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    fin_cases v <;> decide) (Sum.inl 0)).2
  rw [completeBipartiteGraph_fin1_fin4_ncard_inl_zero] at hle
  omega

end Witnesses

end SimpleGraph
