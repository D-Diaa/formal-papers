module

public import PaperLib.Combinatorics.MinDegreeThreshold.AndrasfaiCliqueChromatic

import PaperLib.Meta.Megatheorem
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Thomassen's Odd-Cycle Theorem and the ABGKM Chromatic-Threshold Classification

This module proves Thomassen's odd-cycle chromatic-threshold theorem unconditionally under standard
Lean axioms and declares the ABGKM chromatic-threshold spectrum megatheorem alongside its
structural corollary and base-case / hypothesis-sharpness witnesses:
1. **Thomassen's odd-cycle chromatic-threshold theorem (under standard Lean axioms)**
   (`PaperLib.SimpleGraph.thomassen_chromaticThreshold_cycleGraph`): for every `k ≥ 3`, the odd
   cycle `cycleGraph (2 * k - 1)` has chromatic threshold `0`, proved via disjoint
   closed-neighborhood packing and bounded chromatic number of first and second BFS distance layers.
2. **Allen–Böttcher–Griffiths–Kohayakawa–Morris chromatic-threshold classification**
   (`PaperLib.SimpleGraph.abgkm_thresholdSpectrumAt_chromaticThreshold`): for every `r ≥ 3`, the
   `r`-chromatic slice of the chromatic-threshold spectrum equals the three-element set
   `{(r - 3) / (r - 2), (2 * r - 5) / (2 * r - 3), (r - 2) / (r - 1)}`.
3. **Proved `@[megatheorem_corollary]` consequence**: membership of `H.chromaticThreshold` in the
   three-point ABGKM set for arbitrary finite `r`-chromatic graphs
   (`PaperLib.SimpleGraph.abgkm_chromaticThreshold_mem`).
4. **Base cases, specializations, and hypothesis-sharpness witnesses (under standard Lean axioms)**:
   `PaperLib.SimpleGraph.chromaticThreshold_cycleGraph_five`,
   `PaperLib.SimpleGraph.not_chromaticThreshold_cycleGraph_three_eq_zero` (`3 ≤ k` is sharp at
   `k = 2`), `PaperLib.SimpleGraph.zero_mem_thresholdSpectrumAt_chromaticThreshold_two`, and
   `PaperLib.SimpleGraph.thresholdSpectrumAt_chromaticThreshold_two_ne_abgkmFormula` (`3 ≤ r` is
   sharp at `r = 2`).

## Main declarations

- `PaperLib.SimpleGraph.thomassen_chromaticThreshold_cycleGraph`: unconditional proof (under
  standard Lean axioms) that `(cycleGraph (2 * k - 1)).chromaticThreshold = 0` for `3 ≤ k`.
- `PaperLib.SimpleGraph.abgkm_thresholdSpectrumAt_chromaticThreshold`: canonical megatheorem
  classifying the `r`-chromatic chromatic-threshold spectrum (`3 ≤ r`).
- `PaperLib.SimpleGraph.abgkm_chromaticThreshold_mem`: `@[megatheorem_corollary]` trichotomy for
  general finite `r`-chromatic graphs.
- `PaperLib.SimpleGraph.chromaticThreshold_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_chromaticThreshold_cycleGraph_three_eq_zero`,
  `PaperLib.SimpleGraph.zero_mem_thresholdSpectrumAt_chromaticThreshold_two`,
  `PaperLib.SimpleGraph.thresholdSpectrumAt_chromaticThreshold_two_ne_abgkmFormula`:
  specializations, base cases, and hypothesis-sharpness theorems (under standard Lean axioms).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Thomassen's Odd-Cycle Chromatic-Threshold Theorem (under standard Lean axioms) -/

section ThomassenOddCycle

private lemma degree_induce_finset_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ = ((S.erase v).filter (G.Adj v)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, w.2⟩, hw⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, Finset.mem_of_mem_erase hwS⟩, (mem_neighborFinset _ _ _).mpr hadj, rfl⟩

private lemma colorable_induce_of_erase_degree_lt {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (_hv : v ∈ S) {C : ℕ}
    (hcol : (G.induce ((S.erase v : Finset V) : Set V)).Colorable C)
    (hdeg : ((S.erase v).filter (G.Adj v)).card < C) :
    (G.induce (S : Set V)).Colorable C := by
  classical
  obtain ⟨col⟩ := hcol
  let N : Finset V := (S.erase v).filter (G.Adj v)
  let used : Finset (Fin C) := N.attach.image fun w ↦ col ⟨w.1, (Finset.mem_filter.mp w.2).1⟩
  have hcard_lt : used.card < (Finset.univ : Finset (Fin C)).card := by
    calc
      used.card ≤ N.attach.card := Finset.card_image_le
      _ = N.card := Finset.card_attach
      _ < C := hdeg
      _ = (Finset.univ : Finset (Fin C)).card := (Fintype.card_fin C).symm
  have hne : (Finset.univ \ used).Nonempty :=
    Finset.card_pos.mp
      (lt_of_lt_of_le (Nat.sub_pos_of_lt hcard_lt) (Finset.le_card_sdiff used Finset.univ))
  obtain ⟨c₀, hc₀⟩ := hne
  have hc₀_not : c₀ ∉ used := (Finset.mem_sdiff.mp hc₀).2
  refine ⟨Coloring.mk
    (fun x : (S : Set V) ↦
      if hx : x.1 = v then c₀ else col ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩) ?_⟩
  intro x y hadj heq
  by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
  · exact absurd (hx.trans hy.symm) (G.ne_of_adj hadj)
  · simp only [hx, hy, dite_true, dite_false] at heq
    have hadj' : G.Adj x.1 y.1 := hadj
    rw [hx] at hadj'
    have hyN : y.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, y.2⟩, hadj'⟩
    exact hc₀_not (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_attach N ⟨y.1, hyN⟩))
  · simp only [hx, hy, dite_true, dite_false] at heq
    have hadj' : G.Adj x.1 y.1 := hadj
    rw [hy] at hadj'
    have hxN : x.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx, x.2⟩, hadj'.symm⟩
    exact hc₀_not (heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_attach N ⟨x.1, hxN⟩))
  · simp only [hx, hy, dite_false] at heq
    exact col.valid
      (show (G.induce ((S.erase v : Finset V) : Set V)).Adj
        ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ from hadj)
      heq

private lemma exists_walk_isPath_avoiding {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (F : Finset W) (x : W) (hxF : x ∉ F) :
    ∀ L : ℕ, (∀ w : W, F.card + L ≤ H.degree w) →
      ∃ (y : W) (p : H.Walk x y), p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∉ F
  | 0, _ =>
    ⟨x, .nil, .nil, rfl, fun z hz ↦ by
      rw [Walk.mem_support_nil_iff.mp hz]
      exact hxF⟩
  | L + 1, hdeg => by
    classical
    obtain ⟨y, p, hp_path, hp_len, hp_av⟩ :=
      exists_walk_isPath_avoiding H F x hxF L fun w ↦
        (by omega : F.card + L ≤ F.card + (L + 1)).trans (hdeg w)
    let B : Finset W := F ∪ (p.support.toFinset.erase y)
    have hy_mem : y ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
    have hcard_er : (p.support.toFinset.erase y).card ≤ L := by
      have h1 : (p.support.toFinset.erase y).card + 1 = p.support.toFinset.card :=
        Finset.card_erase_add_one hy_mem
      have h2 : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le p.support
      rw [Walk.length_support, hp_len] at h2
      omega
    have hB_lt : B.card < (H.neighborFinset y).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have hdeg_y := hdeg y
      have huni : B.card ≤ F.card + (p.support.toFinset.erase y).card :=
        Finset.card_union_le F (p.support.toFinset.erase y)
      omega
    have hne : (H.neighborFinset y \ B).Nonempty :=
      Finset.card_pos.mp
        (lt_of_lt_of_le (Nat.sub_pos_of_lt hB_lt) (Finset.le_card_sdiff B (H.neighborFinset y)))
    obtain ⟨y', hy'⟩ := hne
    obtain ⟨hy'_nb, hy'B⟩ := Finset.mem_sdiff.mp hy'
    have hadj : H.Adj y y' := (H.mem_neighborFinset y y').mp hy'_nb
    have hy'_not_p : y' ∉ p.support := fun hm ↦
      hy'B (Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, List.mem_toFinset.mpr hm⟩))
    have hy'_not_F : y' ∉ F := fun hF ↦ hy'B (Finset.mem_union_left _ hF)
    refine ⟨y', p.concat hadj, hp_path.concat hy'_not_p hadj, by simp [hp_len], fun z hz ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hp_av z hz
    · exact hy'_not_F

private lemma exists_cycle_of_path_adj_endpoints {V : Type*} {G : SimpleGraph V} {v a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hlen : 1 ≤ p.length) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hv_not : v ∉ p.support) :
    ∃ c : G.Walk v v, c.IsCycle ∧ c.length = p.length + 2 := by
  let q : G.Walk v b := Walk.cons hva p
  have hq_path : q.IsPath := hp.cons hv_not
  let r : G.Walk b v := hvb.symm.toWalk
  have hr_path : r.IsPath :=
    Walk.IsPath.nil.cons fun h ↦ (G.ne_of_adj hvb).symm (by simpa using h)
  have hdisj : q.support.tail.Disjoint r.support.tail := by
    intro z hzq hzr
    have hzr' : z = v := by simpa [r] using hzr
    subst hzr'
    have hq_tail : q.support.tail = p.support := rfl
    exact hv_not (hq_tail ▸ hzq)
  refine ⟨q.append r, hq_path.isCycle_append hr_path hdisj (.inl ?_), ?_⟩
  · simp [q]; omega
  · simp [q, r]

private lemma not_free_cycleGraph_of_path_within_neighbor {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hm : 2 ≤ m) {u a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hlen : p.length = 2 * m - 1) (hadj : ∀ z ∈ p.support, G.Adj u z) :
    ¬ (cycleGraph (2 * m + 1)).Free G := by
  have hu_not : u ∉ p.support := fun hm' ↦ G.loopless.irrefl u (hadj u hm')
  obtain ⟨c, hc, hclen⟩ :=
    exists_cycle_of_path_adj_endpoints hp (by omega) (hadj a p.start_mem_support)
      (hadj b p.end_mem_support) hu_not
  exact fun hfree ↦
    hfree ((cycleGraph_isContained_iff (by omega : 2 < 2 * m + 1)).mpr ⟨u, c, hc, by omega⟩)

private lemma colorable_neighborLayer_of_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hfree : (cycleGraph (2 * m + 1)).Free G) (v₀ : V) :
    (G.induce ((G.neighborFinset v₀ : Finset V) : Set V)).Colorable (2 * m - 1) := by
  classical
  have hstrong : ∀ (n : ℕ) (S : Finset V), S.card = n → S ⊆ G.neighborFinset v₀ →
      (G.induce (S : Set V)).Colorable (2 * m - 1) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hcard hSsub
      by_cases hSne : S.Nonempty
      · by_cases hlow : ∃ v ∈ S, ((S.erase v).filter (G.Adj v)).card < 2 * m - 1
        · obtain ⟨v, hv, hvdeg⟩ := hlow
          have hcard_er : (S.erase v).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hv
          have hcol_er :=
            ih (S.erase v).card hcard_er (S.erase v) rfl ((Finset.erase_subset v S).trans hSsub)
          exact colorable_induce_of_erase_degree_lt G hv hcol_er hvdeg
        · push Not at hlow
          exfalso
          obtain ⟨x₀, hx₀⟩ := hSne
          let K : SimpleGraph (S : Set V) := G.induce (S : Set V)
          have hK_deg :
              ∀ w : ↥(S : Set V), (∅ : Finset ↥(S : Set V)).card + (2 * m - 1) ≤ K.degree w :=
            fun w ↦ by
              rw [Finset.card_empty, zero_add, degree_induce_finset_eq G S w.2]
              exact hlow w.1 w.2
          obtain ⟨y, p, hp_path, hp_len, _⟩ :=
            exists_walk_isPath_avoiding K ∅ ⟨x₀, hx₀⟩ (by simp) (2 * m - 1) hK_deg
          let emb : K →g G := ⟨Subtype.val, fun h ↦ h⟩
          let pG : G.Walk x₀ y.1 := p.map emb
          have hpG_path : pG.IsPath := hp_path.map Subtype.val_injective
          have hpG_len : pG.length = 2 * m - 1 := by simp [pG, hp_len]
          have hpG_adj : ∀ z ∈ pG.support, G.Adj v₀ z := fun z hz ↦ by
            rw [Walk.support_map, List.mem_map] at hz
            obtain ⟨z', _, rfl⟩ := hz
            exact (G.mem_neighborFinset v₀ z'.1).mp (hSsub z'.2)
          exact not_free_cycleGraph_of_path_within_neighbor hm hpG_path hpG_len hpG_adj hfree
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        have _ : IsEmpty ((∅ : Finset V) : Set V) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
        exact Colorable.of_isEmpty (2 * m - 1)
  exact hstrong _ _ rfl Finset.Subset.rfl

private lemma not_free_cycleGraph_of_path_edist_two {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 2 ≤ m) {v₀ u₁ u₂ a b : V} (hu₁ : G.Adj v₀ u₁) (hu₂ : G.Adj v₀ u₂) (hne : u₁ ≠ u₂)
    (ha : G.Adj u₁ a) (hb : G.Adj u₂ b) {p : G.Walk a b} (hp : p.IsPath)
    (hlen : p.length = 2 * m - 3) (hed : ∀ z ∈ p.support, G.edist v₀ z = 2) :
    ¬ (cycleGraph (2 * m + 1)).Free G := by
  have hu₁_not : u₁ ∉ p.support := fun hm' ↦ by
    have h1 := edist_eq_one_iff_adj.mpr hu₁
    have h2 := hed u₁ hm'
    rw [h1] at h2
    norm_num at h2
  have hu₂_not : u₂ ∉ p.support := fun hm' ↦ by
    have h1 := edist_eq_one_iff_adj.mpr hu₂
    have h2 := hed u₂ hm'
    rw [h1] at h2
    norm_num at h2
  have hv₀_not : v₀ ∉ p.support := fun hm' ↦ by
    have h2 := hed v₀ hm'
    simp at h2
  let p' : G.Walk u₁ u₂ := Walk.cons ha (p.concat hb.symm)
  have hp'_path : p'.IsPath := by
    refine (hp.concat hu₂_not hb.symm).cons fun hm' ↦ ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm'
    exact hm'.elim hu₁_not hne
  have hv₀_not' : v₀ ∉ p'.support := by
    intro hm'
    simp only [p', Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_nil_iff, or_false] at hm'
    rcases hm' with rfl | hm' | rfl
    · exact hu₁.ne rfl
    · exact hv₀_not hm'
    · exact hu₂.ne rfl
  obtain ⟨c, hc, hclen⟩ :=
    exists_cycle_of_path_adj_endpoints hp'_path (by simp [p']) hu₁ hu₂ hv₀_not'
  exact fun hfree ↦
    hfree ((cycleGraph_isContained_iff (by omega : 2 < 2 * m + 1)).mpr
      ⟨v₀, c, hc, by simp [p'] at hclen; omega⟩)

private lemma colorable_two_of_edist_two_minDegree_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hfree : (cycleGraph (2 * m + 1)).Free G) (v₀ : V) {S : Finset V}
    (hS2 : ∀ x ∈ S, G.edist v₀ x = 2)
    (hdeg : ∀ x ∈ S, 2 * m - 1 ≤ ((S.erase x).filter (G.Adj x)).card) :
    (G.induce (S : Set V)).Colorable 2 := by
  classical
  let K : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hK_deg : ∀ x : ↥(S : Set V), 2 * m - 1 ≤ K.degree x := fun x ↦ by
    rw [degree_induce_finset_eq G S x.2]
    exact hdeg x.1 x.2
  refine isBipartite_iff_forall_walk_even_length.mpr fun w₀ W ↦ ?_
  by_contra hnot_even
  have hW_odd : Odd W.length := Nat.not_even_iff_odd.mp hnot_even
  have hex_nb : ∀ x : ↥(S : Set V), ∃ u : V, G.Adj v₀ u ∧ G.Adj u x.1 := fun x ↦ by
    obtain ⟨_, _, u, hu⟩ := edist_eq_two_iff.mp (hS2 x.1 x.2)
    rw [mem_commonNeighbors] at hu
    exact ⟨u, hu.1, hu.2.symm⟩
  let f : ↥(S : Set V) → V := fun x ↦ Classical.choose (hex_nb x)
  have hf_spec : ∀ x : ↥(S : Set V), G.Adj v₀ (f x) ∧ G.Adj (f x) x.1 :=
    fun x ↦ Classical.choose_spec (hex_nb x)
  have hpath_eq : ∀ {x y : ↥(S : Set V)} {p : K.Walk x y} {u₁ u₂ : V},
      p.IsPath → p.length = 2 * m - 3 →
      G.Adj v₀ u₁ → G.Adj u₁ x.1 → G.Adj v₀ u₂ → G.Adj u₂ y.1 → u₁ = u₂ := by
    intro x y p u₁ u₂ hp_path hp_len hu₁ hx hu₂ hy
    by_contra hne
    let emb : K →g G := ⟨Subtype.val, fun h ↦ h⟩
    let pG : G.Walk x.1 y.1 := p.map emb
    have hpG_path : pG.IsPath := hp_path.map Subtype.val_injective
    have hpG_len : pG.length = 2 * m - 3 := by simp [pG, hp_len]
    have hpG_ed : ∀ z ∈ pG.support, G.edist v₀ z = 2 := fun z hz ↦ by
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨z', _, rfl⟩ := hz
      exact hS2 z'.1 z'.2
    exact not_free_cycleGraph_of_path_edist_two hm hu₁ hu₂ hne hx hy hpG_path hpG_len hpG_ed
      hfree
  have htwo_step : ∀ {a b c : ↥(S : Set V)}, K.Adj a b → K.Adj b c → a ≠ c → f a = f c := by
    intro a b c hab hbc hac
    let F : Finset ↥(S : Set V) := {a, c}
    have hbF : b ∉ F := by
      simp only [F, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact K.loopless.irrefl _ (h ▸ hab)
      · exact K.loopless.irrefl _ (h ▸ hbc)
    have hF_deg : ∀ w : ↥(S : Set V), F.card + (2 * m - 4) ≤ K.degree w := fun w ↦ by
      have hcardF : F.card ≤ 2 := Finset.card_le_two
      have hw := hK_deg w
      omega
    obtain ⟨z, q, hq_path, hq_len, hq_av⟩ :=
      exists_walk_isPath_avoiding K F b hbF (2 * m - 4) hF_deg
    have ha_not : a ∉ q.support := fun hm' ↦ hq_av a hm' (by simp [F])
    have hc_not : c ∉ q.support := fun hm' ↦ hq_av c hm' (by simp [F])
    have hfz_a : f a = f z :=
      hpath_eq (p := Walk.cons hab q) (hq_path.cons ha_not) (by simp [hq_len]; omega)
        (hf_spec a).1 (hf_spec a).2 (hf_spec z).1 (hf_spec z).2
    have hfz_c : f c = f z :=
      hpath_eq (p := Walk.cons hbc.symm q) (hq_path.cons hc_not) (by simp [hq_len]; omega)
        (hf_spec c).1 (hf_spec c).2 (hf_spec z).1 (hf_spec z).2
    exact hfz_a.trans hfz_c.symm
  have heven_walk : ∀ (t : ℕ) {x y : ↥(S : Set V)} (p : K.Walk x y),
      p.length = 2 * t → f x = f y := by
    intro t
    induction t with
    | zero =>
      intro x y p hp0
      have heq : x = y := p.eq_of_length_eq_zero hp0
      subst heq
      rfl
    | succ t ih =>
      intro x y p hp_len
      match p with
      | .nil => simp at hp_len
      | .cons _ .nil => simp at hp_len; omega
      | .cons (v := b) h1 (.cons (v := x') h2 p') =>
        have hlen' : p'.length = 2 * t := by
          simp only [Walk.length_cons] at hp_len
          omega
        have hx'y : f x' = f y := ih p' hlen'
        by_cases hxx' : x = x'
        · rw [hxx', hx'y]
        · exact (htwo_step h1 h2 hxx').trans hx'y
  have ⟨w₁, hadj₀₁, hw₁₀⟩ : ∃ w₁ : ↥(S : Set V), K.Adj w₀ w₁ ∧ f w₁ = f w₀ := by
    cases W with
    | nil => simp at hW_odd
    | @cons _ w₁ _ hadj W' =>
      rw [Walk.length_cons] at hW_odd
      obtain ⟨t, ht⟩ := hW_odd
      exact ⟨w₁, hadj, heven_walk t W' (by omega)⟩
  have hreach_eq : ∀ z : ↥(S : Set V), K.Reachable w₀ z → f z = f w₀ := by
    intro z ⟨p⟩
    by_cases hp_ev : Even p.length
    · obtain ⟨t, ht⟩ := hp_ev
      exact (heven_walk t p (by omega)).symm
    · have hp_odd : Odd p.length := Nat.not_even_iff_odd.mp hp_ev
      obtain ⟨t, ht⟩ := hp_odd
      let p₁ : K.Walk w₁ z := Walk.cons hadj₀₁.symm p
      have hfw1z : f w₁ = f z := heven_walk (t + 1) p₁ (by simp [p₁]; omega)
      exact hfw1z.symm.trans hw₁₀
  let S'' : Finset ↥(S : Set V) := Finset.univ.filter fun z ↦ K.Reachable w₀ z
  have hw₀_mem : w₀ ∈ S'' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩
  let K'' : SimpleGraph (S'' : Set ↥(S : Set V)) := K.induce (S'' : Set ↥(S : Set V))
  have hK''_deg : ∀ z : ↥(S'' : Set ↥(S : Set V)),
      (∅ : Finset ↥(S'' : Set ↥(S : Set V))).card + (2 * m - 1) ≤ K''.degree z := fun z ↦ by
    rw [Finset.card_empty, zero_add, degree_induce_finset_eq K S'' z.2]
    have hz_reach : K.Reachable w₀ z.1 := (Finset.mem_filter.mp z.2).2
    have heq_nb : (S''.erase z.1).filter (K.Adj z.1) = K.neighborFinset z.1 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, S'', Finset.mem_univ, true_and,
        K.mem_neighborFinset]
      refine ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨⟨(K.ne_of_adj hadj).symm, ?_⟩, hadj⟩⟩
      exact hz_reach.trans hadj.reachable
    rw [heq_nb, card_neighborFinset_eq_degree]
    exact hK_deg z.1
  obtain ⟨y, q, hq_path, hq_len, _⟩ :=
    exists_walk_isPath_avoiding K'' ∅ ⟨w₀, hw₀_mem⟩ (by simp) (2 * m - 1) hK''_deg
  let emb₁ : K'' →g K := ⟨Subtype.val, fun h ↦ h⟩
  let emb₂ : K →g G := ⟨Subtype.val, fun h ↦ h⟩
  let qG : G.Walk w₀.1 y.1.1 := (q.map emb₁).map emb₂
  have hqG_path : qG.IsPath :=
    (hq_path.map fun _ _ h ↦ Subtype.ext h).map fun _ _ h ↦ Subtype.ext h
  have hqG_len : qG.length = 2 * m - 1 := by
    dsimp only [qG]
    rw [Walk.length_map, Walk.length_map, hq_len]
  have hqG_adj : ∀ z ∈ qG.support, G.Adj (f w₀) z := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨zK, hzK, rfl⟩ := hz
    rw [Walk.support_map, List.mem_map] at hzK
    obtain ⟨zK'', _, rfl⟩ := hzK
    have hreach : K.Reachable w₀ zK''.1 := (Finset.mem_filter.mp zK''.2).2
    rw [← hreach_eq zK''.1 hreach]
    exact (hf_spec zK''.1).2
  exact not_free_cycleGraph_of_path_within_neighbor hm hqG_path hqG_len hqG_adj hfree

private lemma colorable_secondLayer_of_free {V : Type*} [Fintype V]
    (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (hfree : (cycleGraph (2 * m + 1)).Free G) (v₀ : V) :
    (G.induce (((Finset.univ.filter fun x ↦ G.edist v₀ x = 2 : Finset V) : Finset V) :
      Set V)).Colorable (2 * m - 1) := by
  classical
  let L₂ : Finset V := Finset.univ.filter fun x ↦ G.edist v₀ x = 2
  have hstrong : ∀ (n : ℕ) (S : Finset V), S.card = n → S ⊆ L₂ →
      (G.induce (S : Set V)).Colorable (2 * m - 1) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hcard hSsub
      by_cases hSne : S.Nonempty
      · by_cases hlow : ∃ v ∈ S, ((S.erase v).filter (G.Adj v)).card < 2 * m - 1
        · obtain ⟨v, hv, hvdeg⟩ := hlow
          have hcard_er : (S.erase v).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hv
          have hcol_er :=
            ih (S.erase v).card hcard_er (S.erase v) rfl ((Finset.erase_subset v S).trans hSsub)
          exact colorable_induce_of_erase_degree_lt G hv hcol_er hvdeg
        · push Not at hlow
          have hS2 : ∀ x ∈ S, G.edist v₀ x = 2 := fun x hx ↦
            (Finset.mem_filter.mp (hSsub hx)).2
          have hcol2 := colorable_two_of_edist_two_minDegree_ge G hm hfree v₀ hS2 hlow
          exact hcol2.mono (by omega : 2 ≤ 2 * m - 1)
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        have _ : IsEmpty ((∅ : Finset V) : Set V) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
        exact Colorable.of_isEmpty (2 * m - 1)
  exact hstrong _ _ rfl Finset.Subset.rfl

private lemma colorable_ballTwo_of_free {V : Type*} [Finite V]
    (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (hfree : (cycleGraph (2 * m + 1)).Free G) (v₀ : V) :
    ∃ c : V → Unit ⊕ Fin (2 * m - 1) ⊕ Fin (2 * m - 1),
      ∀ {x y : V}, G.Adj x y →
        (x = v₀ ∨ G.Adj v₀ x ∨ G.edist v₀ x = 2) →
        (y = v₀ ∨ G.Adj v₀ y ∨ G.edist v₀ y = 2) →
        c x ≠ c y := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨c₁⟩ := colorable_neighborLayer_of_free G hm hfree v₀
  obtain ⟨c₂⟩ := colorable_secondLayer_of_free G hm hfree v₀
  let c : V → Unit ⊕ Fin (2 * m - 1) ⊕ Fin (2 * m - 1) := fun x ↦
    if x = v₀ then Sum.inl ()
    else if hx₁ : G.Adj v₀ x then
      Sum.inr (Sum.inl (c₁ ⟨x, (G.mem_neighborFinset v₀ x).mpr hx₁⟩))
    else if hx₂ : G.edist v₀ x = 2 then
      Sum.inr (Sum.inr (c₂ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩))
    else Sum.inl ()
  have hc_0 : c v₀ = Sum.inl () := by simp [c]
  have hc_1 : ∀ {z : V} (hz : G.Adj v₀ z),
      c z = Sum.inr (Sum.inl (c₁ ⟨z, (G.mem_neighborFinset v₀ z).mpr hz⟩)) := by
    intro z hz
    simp [c, hz.ne', hz]
  have hc_2 : ∀ {z : V} (hz : G.edist v₀ z = 2),
      c z = Sum.inr (Sum.inr (c₂ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩)) := by
    intro z hz
    have hzv₀ : z ≠ v₀ := fun h ↦ by subst h; simp at hz
    have hz₁ : ¬ G.Adj v₀ z := fun h ↦ by
      have h1 := edist_eq_one_iff_adj.mpr h
      rw [h1] at hz
      norm_num at hz
    simp [c, hzv₀, hz₁, hz]
  refine ⟨c, fun {x y} hadj hx hy heq ↦ ?_⟩
  rcases hx with rfl | hx₁ | hx₂
  · rcases hy with rfl | hy₁ | hy₂
    · exact G.loopless.irrefl _ hadj
    · rw [hc_0, hc_1 hy₁] at heq; cases heq
    · rw [hc_0, hc_2 hy₂] at heq; cases heq
  · rcases hy with rfl | hy₁ | hy₂
    · rw [hc_1 hx₁, hc_0] at heq; cases heq
    · rw [hc_1 hx₁, hc_1 hy₁] at heq
      have heq' :
          c₁ ⟨x, (G.mem_neighborFinset v₀ x).mpr hx₁⟩ =
            c₁ ⟨y, (G.mem_neighborFinset v₀ y).mpr hy₁⟩ :=
        Sum.inl.inj (Sum.inr.inj heq)
      exact c₁.valid (show (G.induce ((G.neighborFinset v₀ : Finset V) : Set V)).Adj
        ⟨x, (G.mem_neighborFinset v₀ x).mpr hx₁⟩ ⟨y, (G.mem_neighborFinset v₀ y).mpr hy₁⟩ from
        hadj) heq'
    · rw [hc_1 hx₁, hc_2 hy₂] at heq; cases heq
  · rcases hy with rfl | hy₁ | hy₂
    · rw [hc_2 hx₂, hc_0] at heq; cases heq
    · rw [hc_2 hx₂, hc_1 hy₁] at heq; cases heq
    · rw [hc_2 hx₂, hc_2 hy₂] at heq
      have heq' :
          c₂ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩ =
            c₂ ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₂⟩⟩ :=
        Sum.inr.inj (Sum.inr.inj heq)
      exact c₂.valid
        (show (G.induce (((Finset.univ.filter fun z ↦ G.edist v₀ z = 2 : Finset V) :
          Finset V) : Set V)).Adj
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₂⟩⟩ from hadj)
        heq'

private lemma isChromaticAdmissible_cycleGraph_odd {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    (cycleGraph (2 * m + 1)).IsChromaticAdmissible α := by
  classical
  refine isChromaticAdmissible_iff.mpr
    ⟨(Nat.floor (1 / α) + 1) * (1 + ((2 * m - 1) + (2 * m - 1))), fun n G _ hfree hdeg ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Colorable.of_isEmpty _
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let Nclosed : Fin n → Finset (Fin n) := fun v ↦ insert v (G.neighborFinset v)
    let ℱ : Finset (Finset (Fin n)) :=
      Finset.univ.powerset.filter fun S ↦ (S : Set (Fin n)).PairwiseDisjoint Nclosed
    have hemp : (∅ : Finset (Fin n)) ∈ ℱ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
    obtain ⟨S, hSℱ, hSmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨∅, hemp⟩
    have hSpair : (S : Set (Fin n)).PairwiseDisjoint Nclosed := (Finset.mem_filter.mp hSℱ).2
    have hScard_le : S.card ≤ Nat.floor (1 / α) := by
      have hsum_le : ∑ v ∈ S, (Nclosed v).card ≤ n := by
        rw [← Finset.card_biUnion hSpair]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hdeg_lb : ∀ v ∈ S, G.minDegree + 1 ≤ (Nclosed v).card := fun v _ ↦ by
        have hv_not : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
        rw [Finset.card_insert_of_notMem hv_not, card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (G.minDegree_le_degree v) 1
      have hmul_nat : S.card * G.minDegree ≤ n := by
        have h1 : S.card * (G.minDegree + 1) ≤ ∑ v ∈ S, (Nclosed v).card := by
          calc
            S.card * (G.minDegree + 1) = ∑ _v ∈ S, (G.minDegree + 1) := by simp
            _ ≤ ∑ v ∈ S, (Nclosed v).card := Finset.sum_le_sum hdeg_lb
        exact (Nat.mul_le_mul_left S.card (Nat.le_succ _)).trans (h1.trans hsum_le)
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hmulR : (S.card : ℝ) * (α * (n : ℝ)) ≤ (n : ℝ) := by
        have hminR : (S.card : ℝ) * (G.minDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul_nat
        exact (mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _)).trans hminR
      have hS_leR : (S.card : ℝ) ≤ 1 / α := by
        rw [le_div_iff₀ hα]
        nlinarith
      exact Nat.le_floor hS_leR
    have hcover : ∀ x : Fin n, ∃ v ∈ S, x = v ∨ G.Adj v x ∨ G.edist v x = 2 := by
      intro x
      by_cases hxS : x ∈ S
      · exact ⟨x, hxS, Or.inl rfl⟩
      · have hnot_mem : insert x S ∉ ℱ := fun hmem ↦ by
          have hle := hSmax (insert x S) hmem
          rw [Finset.card_insert_of_notMem hxS] at hle
          omega
        have hnot_pw : ¬ ((insert x S : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Nclosed :=
          fun hpw ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            hpw⟩)
        simp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun] at hnot_pw
        push Not at hnot_pw
        obtain ⟨u, hu, v, hv, huv, hndisj⟩ := hnot_pw
        have hdisj_or : ∃ v₀ ∈ S, ¬ Disjoint (Nclosed x) (Nclosed v₀) := by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huS
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvS
            · exact (huv rfl).elim
            · exact ⟨v, hvS, hndisj⟩
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvS
            · exact ⟨u, huS, fun h ↦ hndisj h.symm⟩
            · exact (hndisj (hSpair huS hvS huv)).elim
        obtain ⟨v₀, hv₀S, hv₀_nd⟩ := hdisj_or
        obtain ⟨y, hyx, hyv₀⟩ := Finset.not_disjoint_iff.mp hv₀_nd
        refine ⟨v₀, hv₀S, ?_⟩
        by_cases hxv₀ : x = v₀
        · exact Or.inl hxv₀
        · by_cases hadj_vx : G.Adj v₀ x
          · exact Or.inr (Or.inl hadj_vx)
          · refine Or.inr (Or.inr (edist_eq_two_iff.mpr ⟨Ne.symm hxv₀, hadj_vx, y, ?_⟩))
            rw [mem_commonNeighbors]
            have h1 : G.Adj v₀ y := by
              rcases Finset.mem_insert.mp hyv₀ with hy_eq | hy'
              · rcases Finset.mem_insert.mp hyx with hyx_eq | hyx_nb
                · exact (hxv₀ (hyx_eq.symm.trans hy_eq)).elim
                · exact (hadj_vx ((G.mem_neighborFinset x v₀).mp (hy_eq ▸ hyx_nb)).symm).elim
              · exact (G.mem_neighborFinset v₀ y).mp hy'
            have h2 : G.Adj x y := by
              rcases Finset.mem_insert.mp hyx with hyx_eq | hy'
              · rw [hyx_eq] at h1
                exact (hadj_vx h1).elim
              · exact (G.mem_neighborFinset x y).mp hy'
            exact ⟨h1, h2⟩
    let ballCol : ∀ v : S, {c : Fin n → Unit ⊕ Fin (2 * m - 1) ⊕ Fin (2 * m - 1) //
        ∀ {x y : Fin n}, G.Adj x y →
          (x = v.1 ∨ G.Adj v.1 x ∨ G.edist v.1 x = 2) →
          (y = v.1 ∨ G.Adj v.1 y ∨ G.edist v.1 y = 2) →
          c x ≠ c y} := fun v ↦
      ⟨Classical.choose (colorable_ballTwo_of_free G hm hfree v.1),
        Classical.choose_spec (colorable_ballTwo_of_free G hm hfree v.1)⟩
    let assign : Fin n → S := fun x ↦
      ⟨Classical.choose (hcover x), (Classical.choose_spec (hcover x)).1⟩
    have assign_spec : ∀ x : Fin n,
        x = (assign x).1 ∨ G.Adj (assign x).1 x ∨ G.edist (assign x).1 x = 2 :=
      fun x ↦ (Classical.choose_spec (hcover x)).2
    let col : G.Coloring (S × (Unit ⊕ Fin (2 * m - 1) ⊕ Fin (2 * m - 1))) :=
      Coloring.mk (fun x ↦ (assign x, (ballCol (assign x)).1 x)) fun {x y} hadj heq ↦ by
        have hfst : assign x = assign y := congrArg Prod.fst heq
        have hsnd : (ballCol (assign x)).1 x = (ballCol (assign y)).1 y := congrArg Prod.snd heq
        rw [← hfst] at hsnd
        have hy_spec : y = (assign x).1 ∨ G.Adj (assign x).1 y ∨ G.edist (assign x).1 y = 2 := by
          rw [hfst]
          exact assign_spec y
        exact (ballCol (assign x)).2 hadj (assign_spec x) hy_spec hsnd
    have hcard_col :
        Fintype.card (S × (Unit ⊕ Fin (2 * m - 1) ⊕ Fin (2 * m - 1))) ≤
          (Nat.floor (1 / α) + 1) * (1 + ((2 * m - 1) + (2 * m - 1))) := by
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (hScard_le.trans (Nat.le_succ _))
    exact col.colorable.mono hcard_col

end ThomassenOddCycle

/-- **Thomassen's Odd-Cycle Chromatic-Threshold Theorem** (Thomassen, *Combinatorica* 27 (2007),
241–243): for every integer `k ≥ 3`, the odd cycle `cycleGraph (2 * k - 1)` of length at least `5`
has chromatic threshold `(cycleGraph (2 * k - 1)).chromaticThreshold = 0`. -/
theorem thomassen_chromaticThreshold_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph (2 * k - 1)).chromaticThreshold = 0 := by
  obtain ⟨m, hm2, hk_eq⟩ : ∃ m : ℕ, 2 ≤ m ∧ 2 * k - 1 = 2 * m + 1 := ⟨k - 1, by omega, by omega⟩
  rw [hk_eq]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (chromaticThreshold_nonneg _)
  rw [zero_add]
  exact csInf_le (bddBelow_chromaticAdmissibleSet _)
    ⟨hε.le, isChromaticAdmissible_cycleGraph_odd hm2 hε⟩

/-- Specialization of Thomassen's theorem to the pentagon:
`(cycleGraph 5).chromaticThreshold = 0`. -/
theorem chromaticThreshold_cycleGraph_five : (cycleGraph 5).chromaticThreshold = 0 :=
  thomassen_chromaticThreshold_cycleGraph (le_rfl : 3 ≤ 3)

/-! ### 2. ABGKM Chromatic-Threshold Spectrum Megatheorem and Corollary -/

section ABGKMClassification

/-- **Allen–Böttcher–Griffiths–Kohayakawa–Morris Chromatic-Threshold Spectrum Theorem**
(Allen–Böttcher–Griffiths–Kohayakawa–Morris, *Adv. Math.* 235 (2013), 261–295): for every integer
`r ≥ 3`, the `r`-chromatic slice `thresholdSpectrumAt (fun P ↦ P.2.chromaticThreshold) r` equals
the three-element set `{(r - 3) / (r - 2), (2 * r - 5) / (2 * r - 3), (r - 2) / (r - 1)}`. -/
megatheorem abgkm_thresholdSpectrumAt_chromaticThreshold {r : ℕ} (hr : 3 ≤ r) :
    thresholdSpectrumAt (fun P ↦ P.2.chromaticThreshold) r =
      {((r : ℝ) - 3) / ((r : ℝ) - 2), (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3),
        ((r : ℝ) - 2) / ((r : ℝ) - 1)}

/-- **ABGKM Chromatic-Threshold Trichotomy**: for every finite vertex type `W`, simple graph
`H : SimpleGraph W`, and integer `r ≥ 3` with `H.chromaticNumber = r`, the chromatic threshold
`H.chromaticThreshold` belongs to
`{(r - 2) / (r - 1), (2 * r - 5) / (2 * r - 3), (r - 3) / (r - 2)}`. -/
@[megatheorem_corollary]
theorem abgkm_chromaticThreshold_mem {W : Type*} [Finite W] (H : SimpleGraph W) {r : ℕ}
    (hr : 3 ≤ r) (hchi : H.chromaticNumber = r) :
    H.chromaticThreshold ∈
      ({((r : ℝ) - 2) / ((r : ℝ) - 1), (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3),
        ((r : ℝ) - 3) / ((r : ℝ) - 2)} : Set ℝ) := by
  cases nonempty_fintype W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  let iso : H ≃g H' :=
    { toEquiv := e
      map_rel_iff' := by simp [H'] }
  have hmem : H.chromaticThreshold ∈
      thresholdSpectrumAt (fun P ↦ P.2.chromaticThreshold) r :=
    mem_thresholdSpectrumAt_iff.mpr
      ⟨⟨Fintype.card W, H'⟩, (chromaticNumber_congr iso).symm.trans hchi,
        (chromaticThreshold_congr iso).symm⟩
  rw [abgkm_thresholdSpectrumAt_chromaticThreshold hr] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  tauto

end ABGKMClassification

/-! ### 3. Base Cases and Hypothesis-Sharpness Witnesses (under standard Lean axioms) -/

section StandardLeanAxiomsSharpness

/-- Hypothesis-sharpness witness for `3 ≤ k` in `thomassen_chromaticThreshold_cycleGraph`: at
`k = 2` (`2 * k - 1 = 3`), `(cycleGraph 3).chromaticThreshold ≥ 1 / 3 ≠ 0`. -/
theorem not_chromaticThreshold_cycleGraph_three_eq_zero :
    (cycleGraph 3).chromaticThreshold ≠ 0 := by
  rw [cycleGraph_three_eq_top]
  have hge := one_third_le_chromaticThreshold_top_fin_three
  linarith

/-- Base-case (under standard Lean axioms) evaluation at `r = 2`: `0` belongs to the `2`-chromatic
slice `thresholdSpectrumAt (fun P ↦ P.2.chromaticThreshold) 2`, witnessed by `K_2`. -/
theorem zero_mem_thresholdSpectrumAt_chromaticThreshold_two :
    (0 : ℝ) ∈ thresholdSpectrumAt (fun P ↦ P.2.chromaticThreshold) 2 :=
  mem_thresholdSpectrumAt_iff.mpr
    ⟨⟨2, (⊤ : SimpleGraph (Fin 2))⟩, by simp, chromaticThreshold_top_fin_two⟩

/-- Hypothesis-sharpness witness for `3 ≤ r` in `abgkm_thresholdSpectrumAt_chromaticThreshold`: at
`r = 2`, the `2`-chromatic slice does not equal the three-term ABGKM formula set because
`(2 * 2 - 5) / (2 * 2 - 3) = -1 < 0`, whereas `chromaticThreshold` is nonnegative on all graphs. -/
theorem thresholdSpectrumAt_chromaticThreshold_two_ne_abgkmFormula :
    thresholdSpectrumAt (fun P ↦ P.2.chromaticThreshold) 2 ≠
      {((2 : ℝ) - 3) / ((2 : ℝ) - 2), (2 * (2 : ℝ) - 5) / (2 * (2 : ℝ) - 3),
        ((2 : ℝ) - 2) / ((2 : ℝ) - 1)} := by
  intro heq
  have hmem :
      (2 * (2 : ℝ) - 5) / (2 * (2 : ℝ) - 3) ∈
        thresholdSpectrumAt (fun P ↦ P.2.chromaticThreshold) 2 := by
    rw [heq]
    simp
  obtain ⟨P, _, hP⟩ := mem_thresholdSpectrumAt_iff.mp hmem
  have hnn : 0 ≤ P.2.chromaticThreshold := chromaticThreshold_nonneg P.2
  rw [hP] at hnn
  norm_num at hnn

end StandardLeanAxiomsSharpness

end PaperLib.SimpleGraph
