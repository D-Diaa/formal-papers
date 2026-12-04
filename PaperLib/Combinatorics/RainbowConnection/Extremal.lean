module

public import PaperLib.Combinatorics.RainbowConnection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Rainbow Connection Bounds: Matchings, Diameter, and Connectors

This module establishes reusable extremal bounds for rainbow connectivity on finite simple graphs:

1. **Greedy bipartite matching density bound**: every bipartite edge set `H.interedges A B`
   contains a matching `M ⊆ H.interedges A B` satisfying `(#(H.interedges A B) : ℝ) ≤
   (#M : ℝ) * (#A + #B)`, hence `γ * #A * #B / (#A + #B) ≤ #M` whenever `#(H.interedges A B) ≥
   γ * #A * #B`.
2. **Minimum-degree diameter bound**: every finite connected graph `G` on `n` vertices with minimum
   degree at least `ε * n` (`0 < ε`) satisfies `(G.diam : ℝ) < 3 / ε`.
3. **Partition `(a, b)`-rainbow connector bound**: if `V` is covered by `k ≥ 1` nonempty parts each
   internally both `a`-rainbow (`{0, 1, 2, 3}`) and `b`-rainbow (`{4, 5, 6, 7}`) connected under an
   `8`-edge-coloring of a connected graph `G`, recoloring a connector edge set of size at most
   `(k - 1) * G.diam` with fresh colors yields `G.rainbowConnectionNumber ≤ (k - 1) * G.diam + 8`.

## Main results

- `PaperLib.SimpleGraph.exists_bipartite_matching_mul_le`,
  `PaperLib.SimpleGraph.exists_bipartite_matching_div_le`
- `PaperLib.SimpleGraph.Connected.diam_lt_three_div_of_minDegree`
- `PaperLib.SimpleGraph.exists_connector_refinement_of_ab_rainbow`,
  `PaperLib.SimpleGraph.rainbowConnectionNumber_le_of_partition_ab_rainbow`

## References

- M. Krivelevich and R. Yuster, *The rainbow connection of a graph is (at most) reciprocal to its
  minimum degree*, Journal of Graph Theory (2010), DOI `10.1002/jgt.20418`.
- Y. Caro, A. Lev, Y. Roditty, Z. Tuza, and R. Yuster, *On Rainbow Connection*,
  The Electronic Journal of Combinatorics **15** (2008), R57, DOI `10.37236/781`.
- L. S. Chandran, A. Das, D. Rajendraprasad, and N. M. Varma, *Rainbow connection number and
  connected dominating sets*, Journal of Graph Theory (2012), DOI `10.1002/jgt.20643`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000,
  DOI `10.1002/0471722154`.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Greedy Bipartite Matching Density Bound -/

section BipartiteMatching

variable {V : Type*}

/-- Every finite bipartite edge set `H.interedges A B` contains a matching `M ⊆ H.interedges A B`
(injective on both coordinates) with `#(H.interedges A B) ≤ #M * (#A + #B)`. -/
theorem exists_bipartite_matching_mul_le (H : SimpleGraph V)
    [DecidableRel H.Adj] (A B : Finset V) :
    ∃ M : Finset (V × V),
      M ⊆ H.interedges A B ∧
      (M : Set (V × V)).InjOn Prod.fst ∧
      (M : Set (V × V)).InjOn Prod.snd ∧
      (H.interedges A B).card ≤ M.card * (A.card + B.card) := by
  classical
  let 𝒮 : Finset (Finset (V × V)) :=
    (H.interedges A B).powerset.filter fun M ↦
      (M : Set (V × V)).InjOn Prod.fst ∧ (M : Set (V × V)).InjOn Prod.snd
  have h𝒮_ne : 𝒮.Nonempty := ⟨∅, by simp [𝒮]⟩
  obtain ⟨M, hM_mem, hM_max⟩ := 𝒮.exists_max_image Finset.card h𝒮_ne
  simp only [𝒮, Finset.mem_filter, Finset.mem_powerset] at hM_mem
  rcases hM_mem with ⟨hM_sub, hM_fst, hM_snd⟩
  refine ⟨M, hM_sub, hM_fst, hM_snd, ?_⟩
  have hcov : H.interedges A B ⊆ (M.image Prod.fst ×ˢ B) ∪ (A ×ˢ M.image Prod.snd) := by
    rintro ⟨a, b⟩ hab
    have haA : a ∈ A := (Rel.mem_interedges_iff.mp hab).1
    have hbB : b ∈ B := (Rel.mem_interedges_iff.mp hab).2.1
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_image, not_or, not_and] at hnot
    have ha_not : ∀ p ∈ M, p.1 ≠ a := fun p hp heq ↦ hnot.1 ⟨p, hp, heq⟩ hbB
    have hb_not : ∀ p ∈ M, p.2 ≠ b := fun p hp heq ↦ hnot.2 haA ⟨p, hp, heq⟩
    have hab_not_M : (a, b) ∉ M := fun hm ↦ ha_not (a, b) hm rfl
    let M' : Finset (V × V) := insert (a, b) M
    have hM'_sub : M' ⊆ H.interedges A B := Finset.insert_subset_iff.mpr ⟨hab, hM_sub⟩
    have hM'_fst : (M' : Set (V × V)).InjOn Prod.fst := by
      rintro p₁ hp₁ p₂ hp₂ heq
      simp only [M', Finset.coe_insert, Set.mem_insert_iff] at hp₁ hp₂
      rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
      · rfl
      · exact (ha_not p₂ hp₂ heq.symm).elim
      · exact (ha_not p₁ hp₁ heq).elim
      · exact hM_fst hp₁ hp₂ heq
    have hM'_snd : (M' : Set (V × V)).InjOn Prod.snd := by
      rintro p₁ hp₁ p₂ hp₂ heq
      simp only [M', Finset.coe_insert, Set.mem_insert_iff] at hp₁ hp₂
      rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
      · rfl
      · exact (hb_not p₂ hp₂ heq.symm).elim
      · exact (hb_not p₁ hp₁ heq).elim
      · exact hM_snd hp₁ hp₂ heq
    have hM'_mem : M' ∈ 𝒮 := by
      simp only [𝒮, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hM'_sub, hM'_fst, hM'_snd⟩
    have hle := hM_max M' hM'_mem
    rw [Finset.card_insert_of_notMem hab_not_M] at hle
    omega
  calc (H.interedges A B).card
      ≤ ((M.image Prod.fst ×ˢ B) ∪ (A ×ˢ M.image Prod.snd)).card := Finset.card_le_card hcov
    _ ≤ (M.image Prod.fst ×ˢ B).card + (A ×ˢ M.image Prod.snd).card := Finset.card_union_le _ _
    _ = (M.image Prod.fst).card * B.card + A.card * (M.image Prod.snd).card := by
        simp [Finset.card_product]
    _ ≤ M.card * B.card + A.card * M.card :=
        Nat.add_le_add (Nat.mul_le_mul_right _ Finset.card_image_le)
          (Nat.mul_le_mul_left _ Finset.card_image_le)
    _ = M.card * (A.card + B.card) := by ring

/-- Real-valued bipartite matching density bound: if `#(H.interedges A B) ≥ γ * #A * #B`, then `H`
contains a matching `M ⊆ H.interedges A B` of size at least `γ * #A * #B / (#A + #B)`. -/
theorem exists_bipartite_matching_div_le (H : SimpleGraph V)
    [DecidableRel H.Adj] (A B : Finset V) {γ : ℝ}
    (hγ : γ * (A.card : ℝ) * (B.card : ℝ) ≤ ((H.interedges A B).card : ℝ)) :
    ∃ M : Finset (V × V),
      M ⊆ H.interedges A B ∧
      (M : Set (V × V)).InjOn Prod.fst ∧
      (M : Set (V × V)).InjOn Prod.snd ∧
      γ * (A.card : ℝ) * (B.card : ℝ) / ((A.card : ℝ) + (B.card : ℝ)) ≤ (M.card : ℝ) := by
  obtain ⟨M, hM_sub, hM_fst, hM_snd, hcard⟩ := exists_bipartite_matching_mul_le H A B
  refine ⟨M, hM_sub, hM_fst, hM_snd, ?_⟩
  by_cases hsum : A.card + B.card = 0
  · have hA0 : A.card = 0 := by omega
    have hB0 : B.card = 0 := by omega
    simp [hA0, hB0]
  · have hpos : (0 : ℝ) < (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsum
    rw [div_le_iff₀ hpos]
    have hcard_r : ((H.interedges A B).card : ℝ) ≤
        (M.card : ℝ) * ((A.card : ℝ) + (B.card : ℝ)) := by exact_mod_cast hcard
    exact hγ.trans hcard_r

end BipartiteMatching

/-! ### Minimum-Degree Diameter Bound -/

section MinDegreeDiam

/-- Every finite connected graph `G` on `n` vertices with minimum degree at least `ε * n` (`0 < ε`)
has diameter strictly less than `3 / ε`. -/
theorem Connected.diam_lt_three_div_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {ε : ℝ} (hε : 0 < ε)
    (hdeg : ∀ v : V, ε * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    (G.diam : ℝ) < 3 / ε := by
  classical
  rcases hG.nonempty with ⟨v₀⟩
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hdeg_lt : (G.degree v₀ : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast G.degree_lt_card_verts v₀
  have hε_lt_one : ε < 1 := by
    have := (hdeg v₀).trans_lt hdeg_lt
    have hn_r : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn_pos
    nlinarith [hn_r]
  by_cases hd2 : G.diam ≤ 2
  · have h3 : (3 : ℝ) < 3 / ε := by
      rw [lt_div_iff₀ hε]; linarith
    have hd_r : (G.diam : ℝ) ≤ 2 := by exact_mod_cast hd2
    linarith
  · push Not at hd2
    let d : ℕ := G.diam
    have hediam_ne_top : G.ediam ≠ ⊤ := by
      intro htop
      have : G.diam = 0 := by simp [_root_.SimpleGraph.diam, htop]
      omega
    have hediam_eq : G.ediam = (d : ℕ∞) := (ENat.natCast_toNat hediam_ne_top).symm
    -- Obtain `u, v` attaining `edist u v = d`.
    obtain ⟨u, v, huv_edist⟩ : ∃ u v : V, G.edist u v = (d : ℕ∞) := by
      have : Nonempty V := ⟨v₀⟩
      obtain ⟨u, hu⟩ := exists_eq_ciSup_of_finite (f := G.eccent)
      obtain ⟨v, hv⟩ := exists_edist_eq_eccent_of_finite (G := G) u
      refine ⟨u, v, ?_⟩
      rw [hv, hu]
      exact hediam_eq
    obtain ⟨p, hp_len⟩ := (hG.preconnected u v).exists_walk_length_eq_edist
    have hp_d : p.length = d := by
      rw [huv_edist] at hp_len
      exact Nat.cast_inj.mp hp_len
    -- Along a geodesic `p`, `j - i ≤ G.edist (p.getVert i) (p.getVert j)` for `i ≤ j ≤ d`!
    have hgeod : ∀ {i j : ℕ}, i ≤ j → j ≤ d →
        ((j - i : ℕ) : ℕ∞) ≤ G.edist (p.getVert i) (p.getVert j) := by
      intro i j hij hjd
      by_contra! hlt
      obtain ⟨q_mid, hq_mid⟩ :=
        (hG.preconnected (p.getVert i) (p.getVert j)).exists_walk_length_eq_edist
      rw [← hq_mid] at hlt
      have hlt_nat : q_mid.length < j - i := Nat.cast_lt.mp hlt
      -- Construct prefix `0..i` and suffix `j..d` by `take` / `drop`? Walk has `take` / `drop`?
      have hpre_suf : ∀ (x y : V) (w : G.Walk x y) (a : ℕ), a ≤ w.length →
          (∃ w₁ : G.Walk x (w.getVert a), w₁.length = a) ∧
          (∃ w₂ : G.Walk (w.getVert a) y, w₂.length = w.length - a) := by
        intro x y w a ha
        induction a generalizing x w with
        | zero =>
          exact ⟨⟨Walk.nil.copy rfl (w.getVert_zero.symm), by simp⟩,
            ⟨w.copy w.getVert_zero.symm rfl, by simp⟩⟩
        | succ a iha =>
          cases w with
          | nil => simp at ha
          | @cons _ z _ hxz w' =>
            simp only [Walk.length_cons] at ha
            rcases iha z w' (by omega) with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
            have hgv : (Walk.cons hxz w').getVert (a + 1) = w'.getVert a :=
              w'.getVert_cons_succ hxz
            refine ⟨⟨(Walk.cons hxz w₁).copy rfl hgv.symm, by simp [hw₁]⟩,
              ⟨w₂.copy hgv.symm rfl, by simp [hw₂]⟩⟩
      obtain ⟨⟨w₁, hw₁⟩, _⟩ := hpre_suf u v p i (by omega)
      obtain ⟨_, ⟨w₂, hw₂⟩⟩ := hpre_suf u v p j (by omega)
      let shortcut : G.Walk u v := w₁.append (q_mid.append w₂)
      have hsc_len : shortcut.length < d := by
        simp only [shortcut, Walk.length_append, hw₁, hw₂, hp_d]
        omega
      have hed_le : G.edist u v ≤ (shortcut.length : ℕ∞) := edist_le shortcut
      rw [huv_edist] at hed_le
      exact absurd (Nat.cast_le.mp hed_le) (by omega)
    let q : ℕ := d / 3
    let ball (a : Fin (q + 1)) : Finset V :=
      insert (p.getVert (3 * a.1)) (G.neighborFinset (p.getVert (3 * a.1)))
    have hdisj : (Set.univ : Set (Fin (q + 1))).PairwiseDisjoint ball := by
      intro a _ b _ hne
      change Disjoint (ball a) (ball b)
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hed_za : G.edist (p.getVert (3 * a.1)) z ≤ 1 := by
        rcases Finset.mem_insert.mp hza with rfl | hmem
        · simp
        · rw [mem_neighborFinset] at hmem
          exact (edist_le hmem.toWalk).trans (by simp)
      have hed_zb : G.edist z (p.getVert (3 * b.1)) ≤ 1 := by
        rcases Finset.mem_insert.mp hzb with rfl | hmem
        · simp
        · rw [mem_neighborFinset] at hmem
          exact (edist_le hmem.symm.toWalk).trans (by simp)
      have htri : G.edist (p.getVert (3 * a.1)) (p.getVert (3 * b.1)) ≤ 2 :=
        G.edist_triangle.trans (by
          calc G.edist (p.getVert (3 * a.1)) z + G.edist z (p.getVert (3 * b.1))
              ≤ 1 + 1 := add_le_add hed_za hed_zb
            _ = 2 := rfl)
      suffices hord : ∀ c₁ c₂ : Fin (q + 1), c₁.1 < c₂.1 →
          G.edist (p.getVert (3 * c₁.1)) (p.getVert (3 * c₂.1)) ≤ 2 → False by
        have hab_ne : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · exact hord a b hlt htri
        · exact hord b a hgt (edist_comm.trans_le htri)
      intro c₁ c₂ hlt htri_c
      have hc₂_le : 3 * c₂.1 ≤ d := by have := c₂.2; omega
      have hge3 : ((3 * c₂.1 - 3 * c₁.1 : ℕ) : ℕ∞) ≤
          G.edist (p.getVert (3 * c₁.1)) (p.getVert (3 * c₂.1)) :=
        hgeod (by omega) hc₂_le
      have hle2 : 3 * c₂.1 - 3 * c₁.1 ≤ 2 := Nat.cast_le.mp (hge3.trans htri_c)
      omega
    have hcard_sum : ∑ a : Fin (q + 1), (ball a).card ≤ Fintype.card V := by
      rw [← Finset.card_biUnion (fun a _ b _ hne ↦ hdisj (Set.mem_univ a) (Set.mem_univ b) hne)]
      exact Finset.card_le_univ _
    have hball_gt : ∀ a : Fin (q + 1),
        ε * (Fintype.card V : ℝ) < ((ball a).card : ℝ) := by
      intro a
      have hnot : p.getVert (3 * a.1) ∉ G.neighborFinset (p.getVert (3 * a.1)) := by
        simp [mem_neighborFinset]
      rw [Finset.card_insert_of_notMem hnot, ← _root_.SimpleGraph.degree]
      push_cast
      linarith [hdeg (p.getVert (3 * a.1))]
    have hsum_gt : ((q + 1 : ℕ) : ℝ) * (ε * (Fintype.card V : ℝ)) <
        ∑ a : Fin (q + 1), ((ball a).card : ℝ) := by
      have hne_univ : (Finset.univ : Finset (Fin (q + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      simpa using Finset.sum_lt_sum_of_nonempty hne_univ fun a _ ↦ hball_gt a
    have hsum_le_r : ∑ a : Fin (q + 1), ((ball a).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hcard_sum
    have hprod_lt : ((q + 1 : ℕ) : ℝ) * ε * (Fintype.card V : ℝ) <
        1 * (Fintype.card V : ℝ) := by linarith
    have hn_r : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn_pos
    have hq_eps : ((q + 1 : ℕ) : ℝ) * ε < 1 :=
      lt_of_mul_lt_mul_right hprod_lt hn_r.le
    rw [lt_div_iff₀ hε]
    have hd_le_q : (d : ℝ) < 3 * ((q + 1 : ℕ) : ℝ) := by
      have : d < 3 * (q + 1) := by dsimp [q]; omega
      exact_mod_cast this
    nlinarith

end MinDegreeDiam

/-! ### Partition `(a, b)`-Rainbow Connector Bound -/

section ConnectorBound

/-- Given a connected finite graph `G`, `k ≥ 1` nonempty subsets `P : Fin k → Set V` covering `V`,
and an `8`-coloring `c : G.EdgeLabeling (Fin 8)` under which every part `P i` is internally both
`{0..3}`-rainbow-connected and `{4..7}`-rainbow-connected, there exists a connector edge set
`E_T : Finset G.edgeSet` of size at most `(k - 1) * G.diam` such that assigning fresh distinct
colors to `E_T` refines `c` into a rainbow-connected `(E_T.card + 8)`-coloring of `G`. -/
theorem exists_connector_refinement_of_ab_rainbow {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Set V}
    (hcov : ⋃ i : Fin k, P i = Set.univ) (hne : ∀ i : Fin k, (P i).Nonempty)
    {c : G.EdgeLabeling (Fin 8)}
    (ha : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i,
      RainbowConnectedPairIn G c {x : Fin 8 | x.1 < 4} u v)
    (hb : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i,
      RainbowConnectedPairIn G c {x : Fin 8 | 4 ≤ x.1} u v) :
    ∃ (E_T : Finset G.edgeSet) (c' : G.EdgeLabeling (Fin (E_T.card + 8))),
      E_T.card ≤ (k - 1) * G.diam ∧
      EdgeLabeling.IsColorRefinement c' c ∧
      G.IsRainbowConnectedColoring c' := by
  classical
  have := Fintype.ofFinite V
  let i₀ : Fin k := ⟨0, hk⟩
  let r : Fin k → V := fun i ↦ Classical.choose (hne i)
  have hr_mem : ∀ i : Fin k, r i ∈ P i := fun i ↦ Classical.choose_spec (hne i)
  have hediam_ne_top : G.ediam ≠ ⊤ := by
    intro htop
    have : Nonempty V := hG.nonempty
    obtain ⟨u, hu⟩ := exists_eq_ciSup_of_finite (f := G.eccent)
    obtain ⟨w, hw⟩ := exists_edist_eq_eccent_of_finite (G := G) u
    have hed_top : G.edist u w = ⊤ := hw.trans (hu.trans htop)
    exact edist_ne_top_iff_reachable.mpr (hG.preconnected u w) hed_top
  -- For each `i ≠ i₀`, pick a shortest walk `W i : G.Walk (r i₀) (r i)` of length `≤ G.diam`.
  have hex_short : ∀ i : Fin k, ∃ w : G.Walk (r i₀) (r i), w.length ≤ G.diam := by
    intro i
    obtain ⟨w, hw⟩ := (hG.preconnected (r i₀) (r i)).exists_walk_length_eq_edist
    refine ⟨w, ?_⟩
    have hle : (w.length : ℕ∞) ≤ G.ediam := hw ▸ edist_le_ediam
    exact ENat.toNat_le_toNat hle hediam_ne_top
  let W : ∀ i : Fin k, G.Walk (r i₀) (r i) := fun i ↦
    if h : i = i₀ then Walk.nil.copy rfl (congrArg r h.symm) else Classical.choose (hex_short i)
  have hW_len : ∀ i : Fin k, i ≠ i₀ → (W i).length ≤ G.diam := by
    intro i hi; simp only [W, hi, ↓reduceDIte]; exact Classical.choose_spec (hex_short i)
  let others : Finset (Fin k) := Finset.univ.erase i₀
  let E_T : Finset G.edgeSet := others.biUnion fun i ↦ (W i).edgeList.toFinset
  have hET_card : E_T.card ≤ (k - 1) * G.diam := by
    calc E_T.card
        ≤ ∑ i ∈ others, (W i).edgeList.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ others, G.diam := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          exact (List.toFinset_card_le _).trans (by simp [hW_len i hne_i])
      _ = others.card * G.diam := by simp
      _ = (k - 1) * G.diam := by simp [others]
  let eqET : E_T ≃ Fin E_T.card := E_T.equivFin
  let c' : G.EdgeLabeling (Fin (E_T.card + 8)) := fun e ↦
    if he : e ∈ E_T then ⟨8 + (eqET ⟨e, he⟩).1, by omega⟩
    else ⟨(c e).1, by omega⟩
  have href : EdgeLabeling.IsColorRefinement c' c := by
    intro e₁ e₂ heq
    by_cases h1 : e₁ ∈ E_T <;> by_cases h2 : e₂ ∈ E_T
    · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have hidx : eqET ⟨e₁, h1⟩ = eqET ⟨e₂, h2⟩ := Fin.ext (by omega)
      have he12 : e₁ = e₂ := Subtype.mk.inj (eqET.injective hidx)
      rw [he12]
    · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have := (c e₂).2; omega
    · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have := (c e₁).2; omega
    · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext heq
  have hW_mem_ET : ∀ (i : Fin k) (e : G.edgeSet), e ∈ (W i).edgeList → e ∈ E_T := by
    intro i e he
    by_cases hi : i = i₀
    · subst hi; simp [W] at he
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩,
        List.mem_toFinset.mpr he⟩
  refine ⟨E_T, c', hET_card, href, isRainbowConnectedColoring_iff_forall.mpr fun u v ↦ ?_⟩
  obtain ⟨i, hi_u⟩ : ∃ i : Fin k, u ∈ P i := by
    have : u ∈ ⋃ i, P i := hcov ▸ Set.mem_univ u
    exact Set.mem_iUnion.mp this
  obtain ⟨j, hj_v⟩ : ∃ j : Fin k, v ∈ P j := by
    have : v ∈ ⋃ j, P j := hcov ▸ Set.mem_univ v
    exact Set.mem_iUnion.mp this
  by_cases hij : i = j
  · subst hij
    exact ((ha i u hi_u v hj_v).rainbowConnectedPair).of_isColorRefinement href
  · obtain ⟨pa, hpa_rain, hpa_lt4⟩ := ha i u hi_u (r i) (hr_mem i)
    obtain ⟨pb, hpb_rain, hpb_ge4⟩ := hb j (r j) (hr_mem j) v hj_v
    let pt : G.Walk (r i) (r j) := (W i).reverse.append (W j)
    have hpt_ET : ∀ e ∈ pt.edgeList, e ∈ E_T := by
      intro e he
      rw [Walk.edgeList_append, Walk.edgeList_reverse] at he
      rcases List.mem_append.mp he with he_i | he_j
      · exact hW_mem_ET i e (List.mem_reverse.mp he_i)
      · exact hW_mem_ET j e he_j
    let w_full : G.Walk u v := pa.append (pt.append pb)
    let q : G.Walk u v := w_full.bypass
    refine ⟨q, ?_⟩
    have hq_trail : q.IsTrail := w_full.bypass_isPath.isTrail
    have hq_nodup_edges : q.edgeList.Nodup := by
      have h1 : (q.edgeList.map Subtype.val).Nodup := by
        rw [Walk.edgeList_map_val]; exact hq_trail.edges_nodup
      exact List.Nodup.of_map Subtype.val h1
    have hq_sub : ∀ e ∈ q.edgeList, e ∈ pa.edgeList ∨ e ∈ pt.edgeList ∨ e ∈ pb.edgeList := by
      intro e he
      have hw : e ∈ w_full.edgeList := w_full.edgeList_bypass_sublist.subset he
      simpa [w_full, Walk.edgeList_append, or_assoc] using hw
    -- Helper: `c` is injective on `pa.edgeList` and on `pb.edgeList`.
    have hinj_walk : ∀ {x y : V} {pw : G.Walk x y}, pw.IsRainbow c →
        ∀ ⦃e₁⦄, e₁ ∈ pw.edgeList → ∀ ⦃e₂⦄, e₂ ∈ pw.edgeList → c e₁ = c e₂ → e₁ = e₂ := by
      intro x y pw hpw e₁ he₁ e₂ he₂ hceq
      have hnd : (pw.edgeList.map (c ·)).Nodup := Walk.isRainbow_iff.mp hpw
      rw [List.nodup_iff_injective_get] at hnd
      obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem he₁
      obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem he₂
      have hk := @hnd ⟨k₁, by rw [List.length_map]; exact hk₁⟩
        ⟨k₂, by rw [List.length_map]; exact hk₂⟩ (by simpa using hceq)
      simp only [Fin.mk.injEq] at hk
      subst hk; rfl
    rw [Walk.isRainbow_iff, List.nodup_iff_injective_get]
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hcol_eq
    have hm₁' : m₁ < q.edgeList.length := by rw [← List.length_map (c' ·)]; exact hm₁
    have hm₂' : m₂ < q.edgeList.length := by rw [← List.length_map (c' ·)]; exact hm₂
    simp only [List.get_eq_getElem, List.getElem_map] at hcol_eq
    let e₁ : G.edgeSet := q.edgeList[m₁]'hm₁'
    let e₂ : G.edgeSet := q.edgeList[m₂]'hm₂'
    suffices he_eq : e₁ = e₂ by
      rw [List.nodup_iff_injective_get] at hq_nodup_edges
      have hfin := @hq_nodup_edges ⟨m₁, hm₁'⟩ ⟨m₂, hm₂'⟩ he_eq
      exact Fin.ext (Fin.mk.inj hfin)
    change c' e₁ = c' e₂ at hcol_eq
    by_cases h1 : e₁ ∈ E_T
    · by_cases h2 : e₂ ∈ E_T
      · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at hcol_eq
        have hidx : eqET ⟨e₁, h1⟩ = eqET ⟨e₂, h2⟩ := Fin.ext (by omega)
        exact Subtype.mk.inj (eqET.injective hidx)
      · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at hcol_eq
        have := (c e₂).2; omega
    · by_cases h2 : e₂ ∈ E_T
      · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at hcol_eq
        have := (c e₁).2; omega
      · simp only [c', h1, h2, ↓reduceDIte, Fin.mk.injEq] at hcol_eq
        have hce : c e₁ = c e₂ := Fin.ext hcol_eq
        have h1_not_pt : e₁ ∉ pt.edgeList := fun hm ↦ h1 (hpt_ET e₁ hm)
        have h2_not_pt : e₂ ∉ pt.edgeList := fun hm ↦ h2 (hpt_ET e₂ hm)
        rcases hq_sub e₁ (List.getElem_mem hm₁') with h1a | h1t | h1b
        · have hc1 : (c e₁).1 < 4 := hpa_lt4 e₁ h1a
          rcases hq_sub e₂ (List.getElem_mem hm₂') with h2a | h2t | h2b
          · exact hinj_walk hpa_rain h1a h2a hce
          · exact (h2_not_pt h2t).elim
          · have hc2 : 4 ≤ (c e₂).1 := hpb_ge4 e₂ h2b
            omega
        · exact (h1_not_pt h1t).elim
        · have hc1 : 4 ≤ (c e₁).1 := hpb_ge4 e₁ h1b
          rcases hq_sub e₂ (List.getElem_mem hm₂') with h2a | h2t | h2b
          · have hc2 : (c e₂).1 < 4 := hpa_lt4 e₂ h2a
            omega
          · exact (h2_not_pt h2t).elim
          · exact hinj_walk hpb_rain h1b h2b hce

/-- Under the hypotheses of `exists_connector_refinement_of_ab_rainbow`, the rainbow connection
number of `G` is at most `(k - 1) * G.diam + 8`. -/
theorem rainbowConnectionNumber_le_of_partition_ab_rainbow {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) {P : Fin k → Set V}
    (hcov : ⋃ i : Fin k, P i = Set.univ) (hne : ∀ i : Fin k, (P i).Nonempty)
    {c : G.EdgeLabeling (Fin 8)}
    (ha : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i,
      RainbowConnectedPairIn G c {x : Fin 8 | x.1 < 4} u v)
    (hb : ∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i,
      RainbowConnectedPairIn G c {x : Fin 8 | 4 ≤ x.1} u v) :
    G.rainbowConnectionNumber ≤ ((k - 1) * G.diam + 8 : ℕ) := by
  have := Fintype.ofFinite V
  obtain ⟨E_T, c', hcard, _, hc'⟩ :=
    exists_connector_refinement_of_ab_rainbow hG hk hcov hne ha hb
  have hk_rc : G.IsKRainbowConnected (E_T.card + 8) := ⟨c', hc'⟩
  exact rainbowConnectionNumber_le_iff_isKRainbowConnected.mpr (hk_rc.mono (by omega))

end ConnectorBound

end PaperLib.SimpleGraph
