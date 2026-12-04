module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance

/-!
# Alternating Core Paths and Bipartite-Core Path Parity

Provides bipartite-core partition identities, odd closed-walk cycle extraction, and the
`S`-path parity obstruction theorem for `cycleGraph (2 * ℓ + 1)`-free finite simple graphs
relative to a high-degree bipartite core `W` and small complement `S = Finset.univ \ W`, proved
under standard Lean axioms.

## Main results

* `PaperLib.SimpleGraph.bipartite_partition_of_isBipartite`: decomposes an induced bipartite
  subgraph `G[W]` into disjoint independent finsets `A` and `B` with induced edge count
  `G.cutEdgeCount A B`.
* `PaperLib.SimpleGraph.exists_isCycle_odd_of_walk_odd`: extracts a simple odd cycle from any
  odd-length closed walk.
* `PaperLib.SimpleGraph.card_edgeFinset_induce_le_choose_two` and
  `PaperLib.SimpleGraph.isClique_of_card_edgeFinset_induce_eq_choose_two`: induced edge upper
  bound and clique equality criterion.
* `PaperLib.SimpleGraph.cutEdgeCount_compl_add_eq`: edge decomposition across `W` and
  `Finset.univ \ W`.
* `PaperLib.SimpleGraph.sPath_parity_of_bipartite_core_of_free_cycleGraph_odd`: proves
  `(Finset.univ \ W).card ≤ r`, balanced linear core part bounds, and that every simple path
  between distinct vertices of `W` whose internal vertices lie in `Finset.univ \ W` has even
  length between same-part endpoints and odd length between opposite-part endpoints.

## References

* Z. Yan and Y. Peng, *A strong structural stability of $C_{2k+1}$-free graphs*,
  J. Graph Theory **112** (2026), 151–160.
* L. Zou, Y. Li, and Y. Peng, *Strong spectral stabilities for $C_{2k+1}$-free graphs*,
  arXiv:2508.13643 (2025), Theorem 2.1.
-/

public section

namespace PaperLib

namespace SimpleGraph

open Finset _root_.SimpleGraph

/-! ### 1. Counting, Clique, and Walk/Cycle Helpers -/

section Helpers

private lemma prod_le_sq_sum_div_four (a b : ℕ) : a * b ≤ (a + b) ^ 2 / 4 := by
  have : 4 * (a * b) ≤ (a + b) ^ 2 := by zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
  omega

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; obtain ⟨k, hk⟩ := Nat.even_mul_pred_self m; omega

private lemma degreeIn_eq_right_of_indep {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {W A B : Finset V} {u : V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = W) (hA : ∀ v ∈ A, ¬ G.Adj u v) :
    G.degreeIn W u = G.degreeIn B u := by
  have h0 : G.degreeIn A u = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hA)
  rw [← hunion, G.degreeIn_union hdisj, h0, zero_add]

private lemma card_add_card_add_sdiff_eq {V : Type*} [Fintype V] [DecidableEq V]
    {W A B S : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = W) (hS : S = Finset.univ \ W) :
    A.card + B.card + S.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hS, add_comm,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W), Finset.card_univ]

private lemma cutEdgeCount_add_sum_missing {V : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ b ∈ B, (A.card - G.degreeIn A b)) + G.cutEdgeCount A B = A.card * B.card := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_right, ← Finset.sum_add_distrib]
  calc ∑ b ∈ B, (A.card - G.degreeIn A b + G.degreeIn A b)
      = ∑ _b ∈ B, A.card :=
          Finset.sum_congr rfl fun b _ ↦ Nat.sub_add_cancel (G.degreeIn_le_card A b)
    _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_missing_ge_mul_of_disj {V : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {A A' B' : Finset V} (hsub : A' ⊆ A)
    (hno : ∀ b ∈ B', ∀ a ∈ A', ¬ G.Adj a b) :
    B'.card * A'.card ≤ ∑ b ∈ B', (A.card - G.degreeIn A b) := by
  classical
  calc B'.card * A'.card = ∑ _b ∈ B', A'.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ b ∈ B', (A.card - G.degreeIn A b) := Finset.sum_le_sum fun b hb ↦ by
          have hle : A' ⊆ A \ G.neighborFinsetIn A b := fun a ha ↦ Finset.mem_sdiff.mpr
            ⟨hsub ha, fun hm ↦ hno b hb a ha (G.mem_neighborFinsetIn.mp hm).2.symm⟩
          have := Finset.card_le_card hle
          rwa [Finset.card_sdiff_of_subset (G.neighborFinsetIn_subset A b),
            ← G.degreeIn_def] at this

private lemma degreeIn_le_card_sdiff_singleton_add_one {V : Type*} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    G.degreeIn S u ≤ (G.neighborFinsetIn S u \ {v}).card + 1 := by
  have hsub : G.neighborFinsetIn S u ⊆ insert v (G.neighborFinsetIn S u \ {v}) := fun w hw ↦ by
    by_cases hwv : w = v; · exact hwv ▸ Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hw, Finset.notMem_singleton.mpr hwv⟩)
  rw [G.degreeIn_def]; exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Any finite vertex subset `S` induces at most `S.card.choose 2` edges in `G`. -/
theorem card_edgeFinset_induce_le_choose_two {V : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ S.card.choose 2 := by
  have hsum := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
  classical
  have hle : ∑ v ∈ S, G.degreeIn S v ≤ S.card * (S.card - 1) := by
    calc ∑ v ∈ S, G.degreeIn S v = ∑ v ∈ S, G.degreeIn (S.erase v) v :=
          Finset.sum_congr rfl fun v _ ↦ (G.degreeIn_erase_self S v).symm
      _ ≤ ∑ _v ∈ S, (S.card - 1) := Finset.sum_le_sum fun v hv ↦ by
          have := G.degreeIn_le_card (S.erase v) v; rwa [Finset.card_erase_of_mem hv] at this
      _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have := two_mul_choose_two S.card; omega

/-- A finite vertex subset `S` whose induced subgraph has `S.card.choose 2` edges is a
clique in `G`. -/
theorem isClique_of_card_edgeFinset_induce_eq_choose_two {V : Type*}
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hcard : (G.induce (S : Set V)).edgeFinset.card = S.card.choose 2) :
    G.IsClique (S : Set V) := by
  intro u hu v hv huv; by_contra hnot
  classical
  have hsub : (G.induce (S : Set V)).edgeFinset ⊂
      (⊤ : _root_.SimpleGraph (S : Set V)).edgeFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩),
        by rw [mem_edgeFinset, mem_edgeSet]; exact Subtype.coe_ne_coe.mp huv,
        by rw [mem_edgeFinset, mem_edgeSet]; exact hnot⟩
    · intro e he; induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact (G.induce (S : Set V)).ne_of_adj he
  have hlt := Finset.card_lt_card hsub
  rw [card_edgeFinset_top_eq_card_choose_two] at hlt
  simp only [SetLike.coe_sort_coe, Fintype.card_coe] at hlt; omega

private lemma exists_mem_sdiff_of_card_lt {α : Type*} {s t : Finset α}
    (h : t.card < s.card) : ∃ x ∈ s, x ∉ t := by
  classical
  have hpos : 0 < (s \ t).card := by
    have := Finset.card_le_card_sdiff_add_card (s := s) (t := t); omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩

private lemma isPath_append_of_inter_eq {V : Type*} {G : _root_.SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ w ∈ p.support, w ∈ q.support → w = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun w hwp w' hwq heq ↦ ?_⟩
  subst heq; have hwb := hinter w hwp (List.mem_of_mem_tail hwq); subst hwb
  rcases q with _ | ⟨_, q'⟩; · simp at hwq
  · have hnd := hq.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.tail_cons] at hwq; exact hnd.1 hwq

private lemma not_free_cycleGraph_of_W_S_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {W S : Finset V} (hS : S = Finset.univ \ W) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x y : V} (_hxy : x ≠ y) {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hp_len : 1 ≤ p.length) (hq_len : 2 ≤ q.length) (hp_supp : ∀ z ∈ p.support, z ∈ W)
    (hq_supp : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ S)
    (hlen : p.length + q.length = 2 * ℓ + 1) (hfree : (cycleGraph (2 * ℓ + 1)).Free G) : False := by
  have hdisj : p.support.tail.Disjoint q.reverse.support.tail := by
    rw [List.disjoint_left]; intro z hzp hzq
    have hzx : z ≠ x := by
      rintro rfl; rcases p with _ | ⟨_, p'⟩; · simp at hp_len
      · have hnd := hp.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hzp
    have hzy : z ≠ y := by
      rintro rfl; rcases hqr : q.reverse with _ | ⟨_, q'⟩
      · have h0 : q.reverse.length = 0 := by rw [hqr]; rfl
        rw [Walk.length_reverse] at h0; omega
      · have hnd := hq.reverse.support_nodup; rw [hqr, Walk.support_cons, List.nodup_cons] at hnd
        rw [hqr, Walk.support_cons, List.tail_cons] at hzq; exact hnd.1 hzq
    have hzs := hq_supp z
      (List.mem_reverse.mp (Walk.support_reverse q ▸ List.mem_of_mem_tail hzq)) hzx hzy
    exact (Finset.mem_sdiff.mp (hS ▸ hzs)).2 (hp_supp z (List.mem_of_mem_tail hzp))
  have hcyc : (p.append q.reverse).IsCycle :=
    hp.isCycle_append hq.reverse hdisj (Or.inr (by rw [Walk.length_reverse]; omega))
  exact hfree ((cycleGraph_isContained_iff (by omega)).mpr ⟨x, p.append q.reverse, hcyc,
    by simpa [Walk.length_append, Walk.length_reverse] using hlen⟩)

private lemma split_of_not_isPath {V : Type*} {G : _root_.SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b), ¬ w.IsPath →
      ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
        0 < q₂.length ∧ q₁.length + q₂.length + q₃.length = w.length
  | _, _, Walk.nil, hnot => False.elim (hnot Walk.IsPath.nil)
  | a, _, Walk.cons hadj w', hnot => by
    classical
    by_cases ha : a ∈ w'.support
    · have hlen := congrArg Walk.length (w'.take_spec ha); rw [Walk.length_append] at hlen
      exact ⟨a, Walk.nil, Walk.cons hadj (w'.takeUntil a ha), w'.dropUntil a ha,
        by simp, by simp; omega⟩
    · obtain ⟨z, q₁, q₂, q₃, hpos, hlen⟩ := split_of_not_isPath w' (fun hp ↦ hnot (hp.cons ha))
      exact ⟨z, Walk.cons hadj q₁, q₂, q₃, hpos, by simp; omega⟩

private lemma exists_isCycle_odd_of_walk_odd_aux {V : Type*} {G : _root_.SimpleGraph V} :
    ∀ (m : ℕ) {v : V} (p : G.Walk v v), p.length = m → Odd p.length →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length := by
  classical
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v p hpm hodd
    by_cases hcyc : p.IsCycle; · exact ⟨v, p, hcyc, hodd⟩
    rcases p with _ | ⟨hadj, p'⟩; · simp at hodd
    have hnot : ¬ p'.IsPath := fun hp' ↦ hcyc ((Walk.cons_isCycle_iff p' hadj).mpr
      ⟨hp', fun hed ↦ absurd hodd (by
        have h1 := hp'.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hed)
        rw [show (Walk.cons hadj p').length = 2 by simp [h1]]; decide)⟩)
    obtain ⟨z, q₁, q₂, q₃, hq₂_pos, hsum⟩ := split_of_not_isPath p' hnot
    let qs : G.Walk v v := Walk.cons hadj (q₁.append q₃)
    have htot : qs.length + q₂.length = (Walk.cons hadj p').length := by
      simp only [qs, Walk.length_cons, Walk.length_append]; omega
    rcases Nat.even_or_odd qs.length with hev | hq1_odd
    · have hq2_odd : Odd q₂.length := by
        rw [← Nat.not_even_iff_odd] at hodd ⊢; exact fun h2 ↦ hodd (htot ▸ hev.add h2)
      have hqs_pos : 0 < qs.length := by simp [qs]
      exact ih q₂.length (by rw [← hpm, ← htot]; omega) q₂ rfl hq2_odd
    · exact ih qs.length (by rw [← hpm, ← htot]; omega) qs rfl hq1_odd

/-- Every odd-length closed walk in a simple graph contains a simple odd cycle. -/
theorem exists_isCycle_odd_of_walk_odd {V : Type*} {G : _root_.SimpleGraph V}
    {v : V} (p : G.Walk v v) (hodd : Odd p.length) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length :=
  exists_isCycle_odd_of_walk_odd_aux p.length p rfl hodd

end Helpers

/-! ### 2. Bipartite Core Partition and Arithmetic Bounds -/

section CoreBounds

/-- Every induced bipartite subgraph `G[W]` admits a partition into disjoint independent
finsets `A` and `B` whose induced edge count equals `G.cutEdgeCount A B`. -/
theorem bipartite_partition_of_isBipartite {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {W : Finset V}
    (hbip : (G.induce (W : Set V)).IsBipartite) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = W ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧ (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
      (G.induce (W : Set V)).edgeFinset.card = G.cutEdgeCount A B := by
  obtain ⟨c⟩ := hbip
  let A : Finset V := W.filter (fun w ↦ ∃ h : w ∈ W, c ⟨w, h⟩ = 0)
  let B : Finset V := W \ A
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_union : A ∪ B = W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
    obtain ⟨huW, hcu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvW, hcv⟩ := (Finset.mem_filter.mp hv).2
    exact c.valid (show (G.induce (W : Set V)).Adj ⟨u, huW⟩ ⟨v, hvW⟩ from hadj)
      (hcu.trans hcv.symm)
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
    rcases Finset.mem_sdiff.mp hu with ⟨huW, huA⟩; rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvA⟩
    have hc1 : ∀ {z} (hzW : z ∈ W), z ∉ A → c ⟨z, hzW⟩ = 1 := fun {z} hzW hzA ↦ by
      have := (c ⟨z, hzW⟩).isLt
      have h0 : c ⟨z, hzW⟩ ≠ 0 := fun h ↦ hzA (Finset.mem_filter.mpr ⟨hzW, hzW, h⟩); omega
    exact c.valid (show (G.induce (W : Set V)).Adj ⟨u, huW⟩ ⟨v, hvW⟩ from hadj)
      ((hc1 huW huA).trans (hc1 hvW hvA).symm)
  have hhand : 2 * (G.induce (W : Set V)).edgeFinset.card = 2 * G.cutEdgeCount A B := by
    rw [← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce W, ← hAB_union,
      Finset.sum_union hAB_disj]
    have hsumA : ∑ u ∈ A, G.degreeIn (A ∪ B) u = G.cutEdgeCount A B := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left]
      exact Finset.sum_congr rfl fun u hu ↦ degreeIn_eq_right_of_indep hAB_disj rfl (hA_indep u hu)
    have hsumB : ∑ v ∈ B, G.degreeIn (A ∪ B) v = G.cutEdgeCount A B := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_right]
      exact Finset.sum_congr rfl fun v hv ↦ by
        rw [Finset.union_comm]
        exact degreeIn_eq_right_of_indep hAB_disj.symm rfl (hB_indep v hv)
    rw [hsumA, hsumB]; ring
  exact ⟨A, B, hAB_disj, hAB_union, hA_indep, hB_indep, by omega⟩

/-- Edge-count decomposition of `G` across `W` and its complement `Finset.univ \ W`. -/
theorem cutEdgeCount_compl_add_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    G.cutEdgeCount W (Finset.univ \ W) + (G.induce (W : Set V)).edgeFinset.card +
      (G.induce ((Finset.univ \ W : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
  have hS_compl : Wᶜ = Finset.univ \ W := by ext v; simp
  have hp := G.cutEdgeCount_add_induce_eq_card_edgeFinset (isBipartition_compl W)
  rwa [hS_compl] at hp

private lemma cutEdgeCount_W_S_le_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {W S : Finset V} {d : ℕ}
    (hS : S = Finset.univ \ W) (hW_out : ∀ v ∉ W, G.degreeIn W v < d) :
    G.cutEdgeCount W S ≤ S.card * d := by
  rw [G.cutEdgeCount_comm, G.cutEdgeCount_eq_sum_degreeIn_left]
  calc ∑ v ∈ S, G.degreeIn W v ≤ ∑ _v ∈ S, d :=
        Finset.sum_le_sum fun v hv ↦ (hW_out v (Finset.mem_sdiff.mp (hS ▸ hv)).2).le
    _ = S.card * d := by rw [Finset.sum_const, smul_eq_mul]

private lemma four_mul_eG_ineqs {n r s a b μ eG eW cutSW eS : ℕ}
    (hrn : r ≤ n) (hW_s : a + b + s = n) (hμ : eW + μ = a * b) (hpart : cutSW + eW + eS = eG)
    (hcut : cutSW ≤ s * (11 * r)) (heS : eS ≤ s.choose 2)
    (hedges : (n - r) ^ 2 / 4 + (r + 1).choose 2 ≤ eG) :
    ((n : ℤ) - r) ^ 2 - 3 + 2 * (r : ℤ) * (r + 1) ≤ 4 * (eG : ℤ) ∧
    4 * (eG : ℤ) = ((n : ℤ) - s) ^ 2 - ((a : ℤ) - b) ^ 2 - 4 * (μ : ℤ) +
      4 * (cutSW : ℤ) + 4 * (eS : ℤ) ∧
    4 * (cutSW : ℤ) ≤ 44 * (s : ℤ) * r ∧ 4 * (eS : ℤ) ≤ 2 * (s : ℤ) * ((s : ℤ) - 1) := by
  have hcr := two_mul_choose_two (r + 1); rw [Nat.add_sub_cancel] at hcr
  have hcs := two_mul_choose_two s
  have hdiv : (n - r) ^ 2 ≤ 4 * ((n - r) ^ 2 / 4) + 3 := by
    have := Nat.div_add_mod ((n - r) ^ 2) 4
    have := Nat.mod_lt ((n - r) ^ 2) (by decide : 0 < 4); omega
  have hedges_lb : ((n : ℤ) - r) ^ 2 - 3 + 2 * (r : ℤ) * (r + 1) ≤ 4 * (eG : ℤ) := by
    have h1 : (n - r) ^ 2 + 2 * ((r + 1) * r) ≤ 4 * eG + 3 := by linarith only [hedges, hdiv, hcr]
    zify [hrn] at h1; linarith only [h1, show ((r : ℤ) + 1) * r = (r : ℤ) * (r + 1) by ring]
  have h4e_z : 4 * (eG : ℤ) = ((n : ℤ) - s) ^ 2 - ((a : ℤ) - b) ^ 2 - 4 * (μ : ℤ) +
      4 * (cutSW : ℤ) + 4 * (eS : ℤ) := by
    have hab_z : (a : ℤ) + b = (n : ℤ) - s := by omega
    have hp_z : (cutSW : ℤ) + eW + eS = eG := by exact_mod_cast hpart
    have hm_z : (eW : ℤ) + μ = (a : ℤ) * b := by exact_mod_cast hμ
    have h4ab : 4 * ((a : ℤ) * b) = ((n : ℤ) - s) ^ 2 - ((a : ℤ) - b) ^ 2 := by
      linarith [show 4 * ((a : ℤ) * b) = ((a : ℤ) + b) ^ 2 - ((a : ℤ) - b) ^ 2 by ring,
        show ((a : ℤ) + b) ^ 2 = ((n : ℤ) - s) ^ 2 by rw [hab_z]]
    linarith only [hp_z, hm_z, h4ab]
  have hS_z : 4 * (eS : ℤ) ≤ 2 * (s : ℤ) * ((s : ℤ) - 1) := by
    have h4S : 4 * eS ≤ 2 * (s * (s - 1)) := by omega
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · simp [show eS = 0 by omega]
    have hs_z : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    have h4S_z : 4 * (eS : ℤ) ≤ 2 * ((s : ℤ) * ((s - 1 : ℕ) : ℤ)) := by exact_mod_cast h4S
    rw [hs_z] at h4S_z; linarith only [h4S_z]
  exact ⟨hedges_lb, h4e_z, by exact_mod_cast (by linarith only [hcut] : 4 * cutSW ≤ 44 * s * r),
    hS_z⟩

private lemma arithmetic_core_bounds {n r s a b μ eG eW cutSW eS : ℕ}
    (hr : 2 ≤ r) (hs_2r : s ≤ 2 * r) (hW_s : a + b + s = n)
    (hμ : eW + μ = a * b) (hpart : cutSW + eW + eS = eG)
    (hcut : cutSW ≤ s * (11 * r)) (heS : eS ≤ s.choose 2)
    (hn_big : 100000 * r ^ 2 + 1000 ≤ n) (hedges : (n - r) ^ 2 / 4 + (r + 1).choose 2 ≤ eG) :
    s ≤ r ∧ 4 * (μ : ℤ) + ((a : ℤ) - b) ^ 2 ≤ 2 * (r : ℤ) * n + 46 * (r : ℤ) ^ 2 ∧
    100 * μ ≤ 51 * r * n ∧ 49 * n ≤ 100 * a ∧ 49 * n ≤ 100 * b := by
  have hr_le_n : r ≤ n := by nlinarith only [hn_big, hr]
  obtain ⟨hedges_lb, h4e_z, hcut_z, hS_z⟩ :=
    four_mul_eG_ineqs hr_le_n hW_s hμ hpart hcut heS hedges
  have hn_z : 100000 * (r : ℤ) ^ 2 + 1000 ≤ n := by exact_mod_cast hn_big
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hs_le_r : s ≤ r := by
    by_contra hgt
    have hs1 : (r : ℤ) + 1 ≤ s := by exact_mod_cast (by omega : r + 1 ≤ s)
    have hs2r_z : (s : ℤ) ≤ 2 * r := by exact_mod_cast hs_2r
    have hs_le_n : (s : ℤ) ≤ n := by nlinarith only [hs2r_z, hn_z, hr2]
    have hdiff : ((n : ℤ) - s) ^ 2 ≤ ((n : ℤ) - (r + 1)) ^ 2 := by nlinarith only [hs1, hs_le_n]
    have h44 : 44 * (s : ℤ) * r + 2 * (s : ℤ) * ((s : ℤ) - 1) ≤ 96 * (r : ℤ) ^ 2 := by
      nlinarith only [hs1, hs2r_z, hr2]
    nlinarith only [hedges_lb, h4e_z, hcut_z, hS_z, hdiff, h44,
      (Nat.cast_nonneg μ : (0 : ℤ) ≤ μ), sq_nonneg ((a : ℤ) - b), hn_z, hr2]
  have hquad : 4 * (μ : ℤ) + ((a : ℤ) - b) ^ 2 ≤ 2 * (r : ℤ) * n + 46 * (r : ℤ) ^ 2 := by
    have hsr : (s : ℤ) ≤ r := Int.ofNat_le.mpr hs_le_r; have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg _
    have hns : ((n : ℤ) - s) ^ 2 - ((n : ℤ) - r) ^ 2 ≤ 2 * (r : ℤ) * n := by
      have heq : ((n : ℤ) - s) ^ 2 - ((n : ℤ) - r) ^ 2 = ((r : ℤ) - s) * (2 * n - r - s) := by ring
      nlinarith only [heq, hsr, hs0, hn_z, hr2]
    have hrem : -2 * (r : ℤ) * (r + 1) + 3 + 44 * (s : ℤ) * r + 2 * (s : ℤ) * ((s : ℤ) - 1) ≤
        46 * (r : ℤ) ^ 2 := by nlinarith only [hsr, hs0, hr2]
    linarith only [hedges_lb, h4e_z, hcut_z, hS_z, hns, hrem]
  have hμ_100 : 100 * μ ≤ 51 * r * n := by
    have hμ_z : 4 * (μ : ℤ) ≤ 2 * (r : ℤ) * n + 46 * (r : ℤ) ^ 2 := by
      linarith only [hquad, sq_nonneg ((a : ℤ) - b)]
    have h1150 : 1150 * (r : ℤ) ^ 2 ≤ (r : ℤ) * n := by nlinarith only [hn_z, hr2]
    exact_mod_cast (by linarith only [hμ_z, h1150] : 100 * (μ : ℤ) ≤ 51 * (r : ℤ) * n)
  have hab_diff : -(n : ℤ) ≤ 100 * ((a : ℤ) - b) ∧ 100 * ((a : ℤ) - b) ≤ n := by
    have hsq : (100 * ((a : ℤ) - b)) ^ 2 ≤ (n : ℤ) ^ 2 := by
      have h1 : ((a : ℤ) - b) ^ 2 ≤ 2 * (r : ℤ) * n + 46 * (r : ℤ) ^ 2 := by
        linarith only [hquad, (Nat.cast_nonneg μ : (0 : ℤ) ≤ μ)]
      have h2 : 46 * (r : ℤ) ^ 2 ≤ (r : ℤ) * n := by nlinarith only [hn_z, hr2]
      have h3 : 30000 * (r : ℤ) ≤ n := by nlinarith only [hn_z, hr2]
      nlinarith only [h1, h2, h3, hn_z, hr2]
    exact abs_le_of_sq_le_sq' hsq (by omega)
  have h100_sum : 99 * (n : ℤ) ≤ 100 * ((a : ℤ) + b) := by
    have hsr : (s : ℤ) ≤ r := by exact_mod_cast hs_le_r
    have hrn : 100 * (r : ℤ) ≤ n := by nlinarith only [hn_z, hr2]
    omega
  refine ⟨hs_le_r, hquad, hμ_100,
    by exact_mod_cast (by linarith only [h100_sum, hab_diff.1] : 49 * (n : ℤ) ≤ 100 * (a : ℤ)),
    by exact_mod_cast (by linarith only [h100_sum, hab_diff.2] : 49 * (n : ℤ) ≤ 100 * (b : ℤ))⟩

private lemma core_size_and_imbalance_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    {W A B : Finset V} (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = W)
    (hW_card : Fintype.card V - 2 * r ≤ W.card)
    (hW_out : ∀ v ∉ W, G.degreeIn W v < 11 * r)
    (hW_edges : (G.induce (W : Set V)).edgeFinset.card = G.cutEdgeCount A B)
    (hn_big : 100000 * r ^ 2 + 1000 ≤ Fintype.card V)
    (hedges : (Fintype.card V - r) ^ 2 / 4 + (r + 1).choose 2 ≤ G.edgeFinset.card) :
    let S := Finset.univ \ W
    let μ := A.card * B.card - (G.induce (W : Set V)).edgeFinset.card
    (G.induce (W : Set V)).edgeFinset.card + μ = A.card * B.card ∧ S.card ≤ r ∧
    4 * (μ : ℤ) + ((A.card : ℤ) - B.card) ^ 2 ≤
      2 * (r : ℤ) * Fintype.card V + 46 * (r : ℤ) ^ 2 ∧
    100 * μ ≤ 51 * r * Fintype.card V ∧
    49 * Fintype.card V ≤ 100 * A.card ∧ 49 * Fintype.card V ≤ 100 * B.card := by
  set S : Finset V := Finset.univ \ W
  have hW_add_s := card_add_card_add_sdiff_eq hAB_disj hAB_union rfl
  have hab_sum : A.card + B.card = W.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hW_le_ab : (G.induce (W : Set V)).edgeFinset.card ≤ A.card * B.card := by
    rw [hW_edges, G.cutEdgeCount_eq_sum_degreeIn_left]
    calc ∑ u ∈ A, G.degreeIn B u ≤ ∑ _u ∈ A, B.card :=
          Finset.sum_le_sum fun u _ ↦ G.degreeIn_le_card B u
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
  let μ : ℕ := A.card * B.card - (G.induce (W : Set V)).edgeFinset.card
  have hμ_add : (G.induce (W : Set V)).edgeFinset.card + μ = A.card * B.card :=
    Nat.add_sub_of_le hW_le_ab
  exact ⟨hμ_add, arithmetic_core_bounds hr (by dsimp only [S]; omega) hW_add_s hμ_add
    (cutEdgeCount_compl_add_eq G W) (cutEdgeCount_W_S_le_of_lt rfl hW_out)
    (card_edgeFinset_induce_le_choose_two G S) hn_big hedges⟩

end CoreBounds

/-! ### 3. High-Degree Mid-Sets and Alternating Paths in `G[W]` -/

section PathConnectivity

private lemma card_sdiff_mid_lt {V : Type*} [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} {r n μ : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (hW_edges : G.cutEdgeCount A B + μ = A.card * B.card)
    (hμ : 100 * μ ≤ 51 * r * n) (ha : 49 * n ≤ 100 * A.card) :
    (B \ B.filter (fun v ↦ 7 * A.card ≤ 10 * G.degreeIn A v)).card < 4 * r := by
  let B_mid := B.filter (fun v ↦ 7 * A.card ≤ 10 * G.degreeIn A v)
  have hμ_sum : μ = ∑ v ∈ B, (A.card - G.degreeIn A v) := by
    have := cutEdgeCount_add_sum_missing G A B; omega
  have h10μ : (B \ B_mid).card * (3 * A.card) ≤ 10 * μ := by
    calc (B \ B_mid).card * (3 * A.card)
        = ∑ _v ∈ B \ B_mid, (3 * A.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B \ B_mid, 10 * (A.card - G.degreeIn A v) := Finset.sum_le_sum fun v hv ↦ by
            rcases Finset.mem_sdiff.mp hv with ⟨hvB, hv_not⟩
            have : ¬ 7 * A.card ≤ 10 * G.degreeIn A v :=
              fun h ↦ hv_not (Finset.mem_filter.mpr ⟨hvB, h⟩)
            have := G.degreeIn_le_card A v; omega
      _ ≤ ∑ v ∈ B, 10 * (A.card - G.degreeIn A v) :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ = 10 * μ := by rw [← Finset.mul_sum, ← hμ_sum]
  by_contra hge
  change ¬ (B \ B_mid).card < 4 * r at hge
  have h1 : 4 * r * (147 * n) ≤ (B \ B_mid).card * (300 * A.card) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (B \ B_mid).card * (300 * A.card) ≤ 1000 * μ :=
    calc (B \ B_mid).card * (300 * A.card)
        = 100 * ((B \ B_mid).card * (3 * A.card)) := by ring
      _ ≤ 100 * (10 * μ) := Nat.mul_le_mul_left 100 h10μ
      _ = 1000 * μ := by ring
  have := Nat.mul_pos (by omega : 0 < r) hn; linarith only [h1, h2, hμ, this]

private lemma mid_degree_and_common_neighbors {V : Type*} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {ℓ r n : ℕ}
    (hr : 2 ≤ r) (hn_big : 100000 * r ^ 2 + 1000 * ℓ + 1000 ≤ n) (hb_lb : 49 * n ≤ 100 * B.card)
    (hB_sdiff : (B \ B.filter (fun v ↦ 7 * A.card ≤ 10 * G.degreeIn A v)).card < 4 * r) :
    let A_mid := A.filter (fun u ↦ 7 * B.card ≤ 10 * G.degreeIn B u)
    let B_mid := B.filter (fun v ↦ 7 * A.card ≤ 10 * G.degreeIn A v)
    (∀ a ∈ A_mid, 2 * ℓ + 10 ≤ G.degreeIn B_mid a) ∧
    (∀ a₁ ∈ A_mid, ∀ a₂ ∈ A_mid,
      2 * ℓ + 10 ≤ (G.neighborFinsetIn B_mid a₁ ∩ G.neighborFinsetIn B_mid a₂).card) := by
  let A_mid := A.filter (fun u ↦ 7 * B.card ≤ 10 * G.degreeIn B u)
  let B_mid := B.filter (fun v ↦ 7 * A.card ≤ 10 * G.degreeIn A v)
  change (B \ B_mid).card < 4 * r at hB_sdiff
  have hr_lin : 10000 * r ≤ n := by nlinarith only [hn_big, hr]
  have hB_mid_sub : B_mid ⊆ B := Finset.filter_subset _ _
  have hdeg_split : ∀ a : V, G.degreeIn B a = G.degreeIn B_mid a + G.degreeIn (B \ B_mid) a :=
    fun a ↦ by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hB_mid_sub,
        G.degreeIn_union disjoint_sdiff_self_right]
  refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
  · have := (Finset.mem_filter.mp ha).2; have := G.degreeIn_le_card (B \ B_mid) a
    have := hdeg_split a; change 2 * ℓ + 10 ≤ G.degreeIn B_mid a; omega
  · let S₁ := G.neighborFinsetIn B a₁; let S₂ := G.neighborFinsetIn B a₂
    have ha₁_d : 7 * B.card ≤ 10 * S₁.card := (Finset.mem_filter.mp ha₁).2
    have ha₂_d : 7 * B.card ≤ 10 * S₂.card := (Finset.mem_filter.mp ha₂).2
    have hu : (S₁ ∪ S₂).card ≤ B.card := Finset.card_le_card (Finset.union_subset
      (G.neighborFinsetIn_subset B a₁) (G.neighborFinsetIn_subset B a₂))
    have hi := Finset.card_inter_add_card_union S₁ S₂
    let T₁ := G.neighborFinsetIn B_mid a₁; let T₂ := G.neighborFinsetIn B_mid a₂
    have hsub : (S₁ ∩ S₂) \ (B \ B_mid) ⊆ T₁ ∩ T₂ := fun v hv ↦ by
      rcases Finset.mem_sdiff.mp hv with ⟨hv12, hv_not⟩
      rcases Finset.mem_inter.mp hv12 with ⟨hv1, hv2⟩; rw [G.mem_neighborFinsetIn] at hv1 hv2
      have hv_mid : v ∈ B_mid := by
        by_contra h; exact hv_not (Finset.mem_sdiff.mpr ⟨hv1.1, h⟩)
      exact Finset.mem_inter.mpr ⟨G.mem_neighborFinsetIn.mpr ⟨hv_mid, hv1.2⟩,
        G.mem_neighborFinsetIn.mpr ⟨hv_mid, hv2.2⟩⟩
    have := Finset.card_le_card_sdiff_add_card (s := S₁ ∩ S₂) (t := B \ B_mid)
    have := Finset.card_le_card hsub; change 2 * ℓ + 10 ≤ (T₁ ∩ T₂).card; omega

private lemma exists_even_isPath_avoiding_in {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {A₁ B₁ : Finset V} (hdisj : Disjoint A₁ B₁)
    {M : ℕ} (hdegA : ∀ a ∈ A₁, M ≤ G.degreeIn B₁ a) (hdegB : ∀ b ∈ B₁, M ≤ G.degreeIn A₁ b)
    (hcomB : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₁, M ≤ (G.neighborFinsetIn A₁ b₁ ∩ G.neighborFinsetIn A₁ b₂).card)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ {b b' : V} {F : Finset V}, b ∈ B₁ → b' ∈ B₁ → b ≠ b' → b ∉ F → b' ∉ F →
      F.card + 2 * k ≤ M → ∃ p : G.Walk b b', p.IsPath ∧ p.length = 2 * k ∧
        (∀ x ∈ p.support, x ∉ F) ∧ (∀ x ∈ p.support, x ∈ A₁ ∪ B₁) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro b b' F hb hb' hbb' hbF hb'F hFM
    obtain ⟨a, haI, haF⟩ := exists_mem_sdiff_of_card_lt
      (s := G.neighborFinsetIn A₁ b ∩ G.neighborFinsetIn A₁ b') (t := F)
      (lt_of_lt_of_le (by omega) (hcomB b hb b' hb'))
    rcases Finset.mem_inter.mp haI with ⟨hab, hab'⟩; rw [G.mem_neighborFinsetIn] at hab hab'
    have hab_ne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hab.1 (h ▸ hb)
    have hab'_ne : a ≠ b' := fun h ↦ Finset.disjoint_left.mp hdisj hab.1 (h ▸ hb')
    let p : G.Walk b b' := Walk.cons hab.2 (Walk.cons hab'.2.symm Walk.nil)
    refine ⟨p, Walk.IsPath.mk' (by simp [p, hab_ne.symm, hbb', hab'_ne]), by simp [p], ?_, ?_⟩
    · intro x hx; simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx; simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact Finset.mem_union_right A₁ hb;
        exact Finset.mem_union_left B₁ hab.1; exact Finset.mem_union_right A₁ hb']
  | succ k hk ih =>
    intro b b' F hb hb' hbb' hbF hb'F hFM
    obtain ⟨a₁, ha₁_nb, ha₁F⟩ := exists_mem_sdiff_of_card_lt
      (s := G.neighborFinsetIn A₁ b) (t := F)
      (by rw [← G.degreeIn_def]; exact lt_of_lt_of_le (by omega) (hdegB b hb))
    rw [G.mem_neighborFinsetIn] at ha₁_nb
    let F₁ : Finset V := insert b (insert b' F)
    have hF₁_c : F₁.card ≤ F.card + 2 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    obtain ⟨b₁, hb₁_nb, hb₁F₁⟩ := exists_mem_sdiff_of_card_lt
      (s := G.neighborFinsetIn B₁ a₁) (t := F₁)
      (by rw [← G.degreeIn_def]; exact lt_of_lt_of_le (by omega) (hdegA a₁ ha₁_nb.1))
    rw [G.mem_neighborFinsetIn] at hb₁_nb
    simp only [F₁, Finset.mem_insert, not_or] at hb₁F₁
    rcases hb₁F₁ with ⟨hb₁_ne_b, hb₁_ne_b', hb₁F⟩
    let F' : Finset V := insert b (insert a₁ F)
    have hF'_c : F'.card ≤ F.card + 2 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    have hb₁_ne_a₁ : b₁ ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb₁_nb.1 (h ▸ ha₁_nb.1)
    have hb'_ne_a₁ : b' ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb' (h ▸ ha₁_nb.1)
    have hb_ne_a₁ : b ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb (h ▸ ha₁_nb.1)
    obtain ⟨q, hq_path, hq_len, hq_avoid, hq_supp⟩ := ih (F := F') hb₁_nb.1 hb' hb₁_ne_b'
      (by simp [F', hb₁_ne_b, hb₁_ne_a₁, hb₁F])
      (by simp [F', hbb'.symm, hb'_ne_a₁, hb'F]) (by omega)
    have ha₁_q : a₁ ∉ q.support := fun h ↦
      hq_avoid a₁ h (Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ F))
    let q₁ : G.Walk a₁ b' := Walk.cons hb₁_nb.2 q
    have hb_q₁ : b ∉ q₁.support := by
      simp only [q₁, Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hb_ne_a₁, fun h ↦ hq_avoid b h (Finset.mem_insert_self b _)⟩
    refine ⟨Walk.cons ha₁_nb.2 q₁, (hq_path.cons ha₁_q).cons hb_q₁,
      by simp only [q₁, Walk.length_cons, hq_len]; omega, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [q₁, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hxq; { exact hbF }; { exact ha₁F }
      exact fun hxF ↦ hq_avoid x hxq (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxF))
    · simp only [q₁, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hxq; { exact Finset.mem_union_right A₁ hb }
      { exact Finset.mem_union_left B₁ ha₁_nb.1 }; exact hq_supp x hxq

private lemma deg_mid_gt {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {W A B B_mid : Finset V} {r : ℕ}
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = W)
    (hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hB_mid : B_mid ⊆ B)
    (hB_sdiff : (B \ B_mid).card < 4 * r) (hW_in : ∀ w ∈ W, 11 * r ≤ G.degreeIn W w)
    {u : V} (hu : u ∈ A) : 7 * r < G.degreeIn B_mid u := by
  have hdegW := hW_in u (hAB_union ▸ Finset.mem_union_left B hu)
  have hdegB_eq := degreeIn_eq_right_of_indep hAB_disj hAB_union (hA_indep u hu)
  have hsplit : G.degreeIn B u = G.degreeIn B_mid u + G.degreeIn (B \ B_mid) u := by
    conv_lhs =>
      rw [← Finset.union_sdiff_of_subset hB_mid, G.degreeIn_union disjoint_sdiff_self_right]
  have := G.degreeIn_le_card (B \ B_mid) u; omega

private lemma exists_isPath_in_W_even_same {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {W A B A_mid B_mid : Finset V} {r : ℕ}
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = W)
    (hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hA_mid : A_mid ⊆ A) (hB_mid : B_mid ⊆ B)
    (hB_sdiff : (B \ B_mid).card < 4 * r) (hW_in : ∀ w ∈ W, 11 * r ≤ G.degreeIn W w)
    (_hr : 2 ≤ r) {ℓ L : ℕ} (hL_lb : 4 ≤ L) (hL_ub : L ≤ 2 * ℓ) (hL_even : Even L)
    (hdegA : ∀ a ∈ A_mid, 2 * ℓ + 10 ≤ G.degreeIn B_mid a)
    (hdegB : ∀ b ∈ B_mid, 2 * ℓ + 10 ≤ G.degreeIn A_mid b)
    (hcomB : ∀ b₁ ∈ B_mid, ∀ b₂ ∈ B_mid,
      2 * ℓ + 10 ≤ (G.neighborFinsetIn A_mid b₁ ∩ G.neighborFinsetIn A_mid b₂).card)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∈ W := by
  have hx'_pos : 0 < (G.neighborFinsetIn B_mid x).card := by
    rw [← G.degreeIn_def]
    have := deg_mid_gt hAB_disj hAB_union hA_indep hB_mid hB_sdiff hW_in hx; omega
  obtain ⟨x', hx'_nb⟩ := Finset.card_pos.mp hx'_pos
  rw [G.mem_neighborFinsetIn] at hx'_nb
  have hx'_ne_y : x' ≠ y := fun h ↦ Finset.disjoint_right.mp hAB_disj (hB_mid hx'_nb.1) (h ▸ hy)
  obtain ⟨y', hy'_nb, hy'_not⟩ := exists_mem_sdiff_of_card_lt
    (s := G.neighborFinsetIn B_mid y) (t := {x, x'}) (by
    rw [← G.degreeIn_def]
    have : ({x, x'} : Finset V).card ≤ 2 := (Finset.card_insert_le x {x'}).trans (by simp)
    have := deg_mid_gt hAB_disj hAB_union hA_indep hB_mid hB_sdiff hW_in hy; omega)
  rw [G.mem_neighborFinsetIn] at hy'_nb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'_not
  rcases hy'_not with ⟨hy'_ne_x, hy'_ne_x'⟩; obtain ⟨m, hm⟩ := hL_even
  let F : Finset V := {x, y}
  have hF_c : F.card ≤ 2 := (Finset.card_insert_le x {y}).trans (by simp)
  have hx'F : x' ∉ F := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ Finset.disjoint_right.mp hAB_disj (hB_mid hx'_nb.1) (h ▸ hx), hx'_ne_y⟩
  have hy'F : y' ∉ F := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hy'_ne_x, fun h ↦ Finset.disjoint_right.mp hAB_disj (hB_mid hy'_nb.1) (h ▸ hy)⟩
  obtain ⟨q, hq_path, hq_len, hq_avoid, hq_supp⟩ := exists_even_isPath_avoiding_in
    (hAB_disj.mono hA_mid hB_mid) hdegA hdegB hcomB (by omega : 1 ≤ m - 1) hx'_nb.1 hy'_nb.1
    (Ne.symm hy'_ne_x') hx'F hy'F (by omega)
  let q₁ : G.Walk x y' := Walk.cons hx'_nb.2 q
  have hy_q₁ : y ∉ q₁.support := by
    simp only [q₁, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hxy.symm, fun h ↦ hq_avoid y h (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
  refine ⟨q₁.concat hy'_nb.2.symm,
    (hq_path.cons (fun h ↦ hq_avoid x h (Finset.mem_insert_self x {y}))).concat hy_q₁ hy'_nb.2.symm,
    by simp only [q₁, Walk.length_concat, Walk.length_cons, hq_len]; omega, fun z hz ↦ ?_⟩
  simp only [q₁, Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_cons] at hz
  rcases hz with (rfl | hz_q) | (rfl | hz_nil)
  · exact hAB_union ▸ Finset.mem_union_left B hx
  · exact (Finset.mem_union.mp (hq_supp z hz_q)).elim
      (fun h ↦ hAB_union ▸ Finset.mem_union_left B (hA_mid h))
      (fun h ↦ hAB_union ▸ Finset.mem_union_right A (hB_mid h))
  · exact hAB_union ▸ Finset.mem_union_left B hy
  · simp at hz_nil

private lemma exists_isPath_in_W_odd_opp {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {W A B A_mid B_mid : Finset V} {r : ℕ}
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = W)
    (hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_mid : A_mid ⊆ A) (hB_mid : B_mid ⊆ B)
    (hA_sdiff : (A \ A_mid).card < 4 * r) (hB_sdiff : (B \ B_mid).card < 4 * r)
    (hW_in : ∀ w ∈ W, 11 * r ≤ G.degreeIn W w)
    (_hr : 2 ≤ r) {ℓ L : ℕ} (hL_lb : 5 ≤ L) (hL_ub : L ≤ 2 * ℓ) (hL_odd : Odd L)
    (hdegA : ∀ a ∈ A_mid, 2 * ℓ + 10 ≤ G.degreeIn B_mid a)
    (hdegB : ∀ b ∈ B_mid, 2 * ℓ + 10 ≤ G.degreeIn A_mid b)
    (hcomB : ∀ b₁ ∈ B_mid, ∀ b₂ ∈ B_mid,
      2 * ℓ + 10 ≤ (G.neighborFinsetIn A_mid b₁ ∩ G.neighborFinsetIn A_mid b₂).card)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∈ W := by
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB_disj hx (h ▸ hy)
  obtain ⟨x', hx'_nb, hx'_not⟩ := exists_mem_sdiff_of_card_lt (by
    rw [Finset.card_singleton, ← G.degreeIn_def]
    have := deg_mid_gt hAB_disj hAB_union hA_indep hB_mid hB_sdiff hW_in hx; omega :
    ({y} : Finset V).card < (G.neighborFinsetIn B_mid x).card)
  rw [G.mem_neighborFinsetIn] at hx'_nb
  obtain ⟨y', hy'_nb, hy'_not⟩ := exists_mem_sdiff_of_card_lt (by
    rw [Finset.card_singleton, ← G.degreeIn_def]
    have := deg_mid_gt hAB_disj.symm (Finset.union_comm A B ▸ hAB_union)
      hB_indep hA_mid hA_sdiff hW_in hy; omega :
    ({x} : Finset V).card < (G.neighborFinsetIn A_mid y).card)
  rw [G.mem_neighborFinsetIn] at hy'_nb
  let F : Finset V := {x, y, y'}
  have hF_c : F.card ≤ 3 :=
    (Finset.card_insert_le x {y, y'}).trans (Nat.add_le_add_right (Finset.card_insert_le y {y'}) 1)
  obtain ⟨y'', hy''_nb, hy''_not⟩ := exists_mem_sdiff_of_card_lt
    (s := G.neighborFinsetIn B_mid y') (t := insert x' F) (by
    rw [← G.degreeIn_def]
    have : (insert x' F).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
    exact lt_of_lt_of_le (by omega) (hdegA y' hy'_nb.1))
  rw [G.mem_neighborFinsetIn] at hy''_nb; simp only [Finset.mem_insert, not_or] at hy''_not
  have hx'F : x' ∉ F := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ Finset.disjoint_right.mp hAB_disj (hB_mid hx'_nb.1) (h ▸ hx),
      Finset.notMem_singleton.mp hx'_not,
      fun h ↦ Finset.disjoint_right.mp hAB_disj (hB_mid hx'_nb.1) (h ▸ hA_mid hy'_nb.1)⟩
  obtain ⟨m, hm⟩ := hL_odd
  obtain ⟨q, hq_path, hq_len, hq_avoid, hq_supp⟩ := exists_even_isPath_avoiding_in
    (hAB_disj.mono hA_mid hB_mid) hdegA hdegB hcomB (by omega : 1 ≤ m - 1) hx'_nb.1 hy''_nb.1
    (Ne.symm hy''_not.1) hx'F hy''_not.2 (by omega)
  let q₁ : G.Walk x' y' := q.concat hy''_nb.2.symm
  let q₂ : G.Walk x y' := Walk.cons hx'_nb.2 q₁
  have hq₁ : q₁.IsPath := hq_path.concat (fun h ↦ hq_avoid y' h (by simp [F])) hy''_nb.2.symm
  have hq₂ : q₂.IsPath := hq₁.cons (by
    simp only [q₁, Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun h ↦ hq_avoid x h (by simp [F]), Ne.symm (Finset.notMem_singleton.mp hy'_not)⟩)
  have hy_q₂ : y ∉ q₂.support := by
    simp only [q₂, q₁, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, not_or]
    refine ⟨hxy.symm, fun h ↦ hq_avoid y h (by simp [F]),
      fun h ↦ Finset.disjoint_left.mp hAB_disj (hA_mid hy'_nb.1) (h ▸ hy)⟩
  refine ⟨q₂.concat hy'_nb.2.symm, hq₂.concat hy_q₂ hy'_nb.2.symm,
    by simp only [q₂, q₁, Walk.length_concat, Walk.length_cons, hq_len]; omega, fun z hz ↦ ?_⟩
  simp only [q₂, q₁, Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with (rfl | hz_q | rfl) | rfl
  · exact hAB_union ▸ Finset.mem_union_left B hx
  · exact (Finset.mem_union.mp (hq_supp z hz_q)).elim
      (fun h ↦ hAB_union ▸ Finset.mem_union_left B (hA_mid h))
      (fun h ↦ hAB_union ▸ Finset.mem_union_right A (hB_mid h))
  · exact hAB_union ▸ Finset.mem_union_left B (hA_mid hy'_nb.1)
  · exact hAB_union ▸ Finset.mem_union_right A hy

private lemma exists_isPath_in_W_of_core_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {W A B : Finset V} {ℓ r μ : ℕ}
    (hr : 2 ≤ r) (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = W)
    (hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hW_in : ∀ w ∈ W, 11 * r ≤ G.degreeIn W w)
    (hW_edges : (G.induce (W : Set V)).edgeFinset.card = G.cutEdgeCount A B)
    (hn_big : 100000 * r ^ 2 + 1000 * ℓ + 1000 ≤ Fintype.card V)
    (hμ_add : (G.induce (W : Set V)).edgeFinset.card + μ = A.card * B.card)
    (hμ_100 : 100 * μ ≤ 51 * r * Fintype.card V)
    (ha_lb : 49 * Fintype.card V ≤ 100 * A.card)
    (hb_lb : 49 * Fintype.card V ≤ 100 * B.card) :
    (∀ {x y : V}, ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) → x ≠ y → ∀ L, 4 ≤ L → L ≤ 2 * ℓ →
      Even L → ∃ p : G.Walk x y, p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∈ W) ∧
    (∀ {x y : V}, ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) → ∀ L, 5 ≤ L → L ≤ 2 * ℓ → Odd L →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∈ W) := by
  have hn_pos : 0 < Fintype.card V := by omega
  let A_mid := A.filter (fun u ↦ 7 * B.card ≤ 10 * G.degreeIn B u)
  let B_mid := B.filter (fun v ↦ 7 * A.card ≤ 10 * G.degreeIn A v)
  have hB_sd : (B \ B_mid).card < 4 * r :=
    card_sdiff_mid_lt G hr hn_pos (hW_edges ▸ hμ_add) hμ_100 ha_lb
  have hA_sd : (A \ A_mid).card < 4 * r := card_sdiff_mid_lt G hr hn_pos
    (by rw [G.cutEdgeCount_comm, mul_comm B.card A.card]; exact hW_edges ▸ hμ_add) hμ_100 hb_lb
  obtain ⟨hdegA, hcomA⟩ := mid_degree_and_common_neighbors G hr hn_big hb_lb hB_sd
  obtain ⟨hdegB, hcomB⟩ := mid_degree_and_common_neighbors G hr hn_big ha_lb hA_sd
  refine ⟨fun {x y} hsame hxy L hL1 hL2 hLe ↦ ?_, fun {x y} hopp L hL1 hL2 hLo ↦ ?_⟩
  · rcases hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact exists_isPath_in_W_even_same hAB_disj hAB_union hA_indep (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hB_sd hW_in hr hL1 hL2 hLe hdegA hdegB hcomB hx hy hxy
    · exact exists_isPath_in_W_even_same hAB_disj.symm (Finset.union_comm B A ▸ hAB_union)
        hB_indep (Finset.filter_subset _ _) (Finset.filter_subset _ _) hA_sd hW_in hr
        hL1 hL2 hLe hdegB hdegA hcomA hx hy hxy
  · rcases hopp with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact exists_isPath_in_W_odd_opp hAB_disj hAB_union hA_indep hB_indep
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) hA_sd hB_sd hW_in hr
        hL1 hL2 hLo hdegA hdegB hcomB hx hy
    · obtain ⟨p, hp, hp_len, hp_supp⟩ := exists_isPath_in_W_odd_opp hAB_disj hAB_union hA_indep
        hB_indep (Finset.filter_subset _ _) (Finset.filter_subset _ _) hA_sd hB_sd hW_in
        hr hL1 hL2 hLo hdegA hdegB hcomB hy hx
      exact ⟨p.reverse, hp.reverse, by simpa using hp_len, fun z hz ↦
        hp_supp z (List.mem_reverse.mp (Walk.support_reverse p ▸ hz))⟩

end PathConnectivity

/-! ### 4. Ruling Out Forbidden `S`-Paths -/

section ForbiddenSPaths

private structure CoreCtx {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (ℓ r : ℕ) where
  hℓ : 2 ≤ ℓ
  hr : 2 ≤ r
  hrℓ : r ≤ 2 * ℓ - 1
  W : Finset V
  A : Finset V
  B : Finset V
  S : Finset V
  hAB_disj : Disjoint A B
  hAB_union : A ∪ B = W
  hS : S = Finset.univ \ W
  hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v
  hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v
  hW_in : ∀ w ∈ W, 11 * r ≤ G.degreeIn W w
  hW_out : ∀ v ∉ W, G.degreeIn W v < 11 * r
  hW_edges : (G.induce (W : Set V)).edgeFinset.card = G.cutEdgeCount A B
  hs_le_r : S.card ≤ r
  hn_big : 100000 * r ^ 2 + 1000 * ℓ + 1000 ≤ Fintype.card V
  hfree : (cycleGraph (2 * ℓ + 1)).Free G
  hedges : (Fintype.card V - r) ^ 2 / 4 + (r + 1).choose 2 ≤ G.edgeFinset.card
  hconn_same : ∀ {x y : V}, ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) → x ≠ y →
    ∀ L, 4 ≤ L → L ≤ 2 * ℓ → Even L →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∈ W
  hconn_opp : ∀ {x y : V}, ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) →
    ∀ L, 5 ≤ L → L ≤ 2 * ℓ → Odd L →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = L ∧ ∀ z ∈ p.support, z ∈ W

private def CoreCtx.swap {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ}
    (ctx : CoreCtx G ℓ r) : CoreCtx G ℓ r :=
  { hℓ := ctx.hℓ, hr := ctx.hr, hrℓ := ctx.hrℓ, W := ctx.W, A := ctx.B, B := ctx.A, S := ctx.S,
    hAB_disj := ctx.hAB_disj.symm, hAB_union := Finset.union_comm ctx.B ctx.A ▸ ctx.hAB_union,
    hS := ctx.hS, hA_indep := ctx.hB_indep, hB_indep := ctx.hA_indep, hW_in := ctx.hW_in,
    hW_out := ctx.hW_out, hW_edges := G.cutEdgeCount_comm _ _ ▸ ctx.hW_edges,
    hs_le_r := ctx.hs_le_r, hn_big := ctx.hn_big, hfree := ctx.hfree, hedges := ctx.hedges,
    hconn_same := fun h ↦ ctx.hconn_same h.symm, hconn_opp := fun h ↦ ctx.hconn_opp h.symm }

private lemma cutEdgeCount_W_S_split_le {V : Type*} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {W S : Finset V} {u₁ u₂ : V}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hne : u₁ ≠ u₂) {d₁ d₂ c : ℕ}
    (h1 : G.degreeIn W u₁ ≤ d₁) (h2 : G.degreeIn W u₂ ≤ d₂)
    (hmid : ∀ u ∈ (S.erase u₁).erase u₂, G.degreeIn W u ≤ c) :
    G.cutEdgeCount W S ≤ d₁ + d₂ + c * (S.card - 2) := by
  rw [G.cutEdgeCount_comm, G.cutEdgeCount_eq_sum_degreeIn_left]
  have hu₂' : u₂ ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩
  have hsplit : ∑ u ∈ S, G.degreeIn W u = G.degreeIn W u₁ + G.degreeIn W u₂ +
      ∑ u ∈ (S.erase u₁).erase u₂, G.degreeIn W u := by
    rw [← Finset.add_sum_erase S _ hu₁, ← Finset.add_sum_erase (S.erase u₁) _ hu₂']; ring
  have hsum_mid : ∑ u ∈ (S.erase u₁).erase u₂, G.degreeIn W u ≤ c * (S.card - 2) := by
    calc ∑ u ∈ (S.erase u₁).erase u₂, G.degreeIn W u
        ≤ ∑ _u ∈ (S.erase u₁).erase u₂, c := Finset.sum_le_sum hmid
      _ = c * (S.card - 2) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu₂',
            Finset.card_erase_of_mem hu₁, mul_comm, Nat.sub_sub]
  omega

private lemma sPath_internal_card_le {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    {S : Finset V} {x y : V} (hxy : x ≠ y) {q : G.Walk x y} (hq : q.IsPath)
    (hq_supp : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ S) :
    q.length - 1 ≤ S.card ∧
      (q.length - 1 = S.card → (q.support.toFinset.erase x).erase y = S) := by
  let I : Finset V := (q.support.toFinset.erase x).erase y
  have hI_sub : I ⊆ S := fun z hz ↦ by
    simp only [I, Finset.mem_erase, List.mem_toFinset] at hz; exact hq_supp z hz.2.2 hz.2.1 hz.1
  have hy_mem : y ∈ q.support.toFinset.erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, List.mem_toFinset.mpr q.end_mem_support⟩
  have hcard : q.support.toFinset.card = q.length + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support]
  have hI_card : I.card = q.length - 1 := by
    rw [Finset.card_erase_of_mem hy_mem,
      Finset.card_erase_of_mem (List.mem_toFinset.mpr q.start_mem_support), hcard]; omega
  refine ⟨hI_card ▸ Finset.card_le_card hI_sub, fun heq ↦ ?_⟩
  have := Finset.card_le_card hI_sub
  exact Finset.eq_of_subset_of_card_le hI_sub (by change S.card ≤ I.card; omega)

private lemma sPath_split_append_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {W S : Finset V} (hS : S = Finset.univ \ W) {x y z : V}
    {q : G.Walk x y} (hq : q.IsPath) (hq_supp : ∀ w ∈ q.support, w ≠ x → w ≠ y → w ∈ S)
    {i : ℕ} (hi_lt : i < q.length) (huz : G.Adj (q.getVert i) z) (hzW : z ∈ W)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ p₁ : G.Walk x z, p₁.IsPath ∧ p₁.length = i + 1 ∧
      ∀ w ∈ p₁.support, w ≠ x → w ≠ z → w ∈ S := by
  have hz_not : z ∉ (q.take i).support := fun h ↦ (Finset.mem_sdiff.mp (hS ▸ hq_supp z
    (List.mem_of_mem_take (Walk.support_take q i ▸ h)) hzx hzy)).2 hzW
  refine ⟨(q.take i).concat huz, (hq.take i).concat hz_not huz,
    by simp [Walk.take_length, Nat.min_eq_left hi_lt.le], fun w hw hwx hwz ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw_pre | rfl; swap; · exact absurd rfl hwz
  have hwy : w ≠ y := by
    rintro rfl; obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_pre
    rw [Walk.take_length, Nat.min_eq_left hi_lt.le] at hj_le
    have hj_q : q.getVert j = q.getVert q.length := by
      have := q.take_getVert i j; rw [Nat.min_eq_right hj_le] at this
      rw [← this, hj_eq, Walk.getVert_length]
    have := hq.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega) (by simp) hj_q; omega
  exact hq_supp w (List.mem_of_mem_take (Walk.support_take q i ▸ hw_pre)) hwx hwy

private lemma sPath_split_append_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {W S : Finset V} (hS : S = Finset.univ \ W) {x y z : V}
    {q : G.Walk x y} (hq : q.IsPath) (hq_supp : ∀ w ∈ q.support, w ≠ x → w ≠ y → w ∈ S)
    {i : ℕ} (hi_pos : 0 < i) (hi_le : i ≤ q.length) (huz : G.Adj (q.getVert i) z) (hzW : z ∈ W)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ p₂ : G.Walk z y, p₂.IsPath ∧ p₂.length = q.length - i + 1 ∧
      ∀ w ∈ p₂.support, w ≠ z → w ≠ y → w ∈ S := by
  have hz_not : z ∉ (q.drop i).support := fun h ↦ (Finset.mem_sdiff.mp (hS ▸ hq_supp z
    (List.mem_of_mem_drop (Walk.drop_support_eq_support_drop_min q i ▸ h)) hzx hzy)).2 hzW
  refine ⟨Walk.cons huz.symm (q.drop i), (hq.drop i).cons hz_not, by simp [Walk.drop_length],
    fun w hw hwz hwy ↦ ?_⟩
  rw [Walk.support_cons, List.mem_cons] at hw
  rcases hw with rfl | hw_post; · exact absurd rfl hwz
  have hwx : w ≠ x := by
    rintro rfl; obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_post
    rw [Walk.drop_length] at hj_le
    have hj_q : q.getVert (i + j) = q.getVert 0 := by
      rw [← q.drop_getVert i j, hj_eq, Walk.getVert_zero]
    have := hq.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega) (by simp) hj_q; omega
  exact hq_supp w
    (List.mem_of_mem_drop (Walk.drop_support_eq_support_drop_min q i ▸ hw_post)) hwx hwy

private lemma sPath_cut_endpoints {V : Type*} {G : _root_.SimpleGraph V} {S : Finset V}
    {x y : V} {q : G.Walk x y} (hq : q.IsPath) (hlen : 3 ≤ q.length)
    (hq_supp : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ S) :
    q.getVert 1 ∈ S ∧ q.getVert (q.length - 1) ∈ S ∧ q.getVert 1 ≠ q.getVert (q.length - 1) ∧
      G.Adj x (q.getVert 1) ∧ G.Adj (q.getVert (q.length - 1)) y := by
  have hne : ∀ {j}, 0 < j → j < q.length → q.getVert j ≠ x ∧ q.getVert j ≠ y := fun hj0 hjL ↦
    ⟨fun h ↦ by
      have := hq.getVert_injOn hjL.le (by simp) (h.trans (Walk.getVert_zero q).symm); omega,
     fun h ↦ by
      have := hq.getVert_injOn hjL.le (by simp) (h.trans (Walk.getVert_length q).symm); omega⟩
  have h1 := hne (by omega : 0 < 1) (by omega : 1 < q.length)
  have hk := hne (by omega : 0 < q.length - 1) (by omega : q.length - 1 < q.length)
  refine ⟨hq_supp _ (Walk.getVert_mem_support q 1) h1.1 h1.2,
    hq_supp _ (Walk.getVert_mem_support q (q.length - 1)) hk.1 hk.2, fun h ↦ by
      have := hq.getVert_injOn (by omega : 1 ≤ q.length)
        (by omega : q.length - 1 ≤ q.length) h; omega,
    by simpa [Walk.getVert_zero] using q.adj_getVert_succ (by omega : 0 < q.length), ?_⟩
  have h := q.adj_getVert_succ (by omega : q.length - 1 < q.length)
  rwa [show q.length - 1 + 1 = q.length by omega, Walk.getVert_length] at h

private lemma side_xor_same {V : Type*} [DecidableEq V] {A B : Finset V}
    {x y z : V} (hxy : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) (hz : z ∈ A ∪ B) :
    ((x ∈ A ∧ z ∈ A) ∨ (x ∈ B ∧ z ∈ B)) ∧ ((z ∈ A ∧ y ∈ A) ∨ (z ∈ B ∧ y ∈ B)) ∨
    ((x ∈ A ∧ z ∈ B) ∨ (x ∈ B ∧ z ∈ A)) ∧ ((z ∈ A ∧ y ∈ B) ∨ (z ∈ B ∧ y ∈ A)) := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases Finset.mem_union.mp hz with hzA | hzB
  · exact Or.inl ⟨Or.inl ⟨hx, hzA⟩, Or.inl ⟨hzA, hy⟩⟩
  · exact Or.inr ⟨Or.inl ⟨hx, hzB⟩, Or.inr ⟨hzB, hy⟩⟩
  · exact Or.inr ⟨Or.inr ⟨hx, hzA⟩, Or.inl ⟨hzA, hy⟩⟩
  · exact Or.inl ⟨Or.inr ⟨hx, hzB⟩, Or.inr ⟨hzB, hy⟩⟩

private lemma side_xor_opp {V : Type*} [DecidableEq V] {A B : Finset V}
    {x y z : V} (hxy : (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) (hz : z ∈ A ∪ B) :
    ((x ∈ A ∧ z ∈ A) ∨ (x ∈ B ∧ z ∈ B)) ∧ ((z ∈ A ∧ y ∈ B) ∨ (z ∈ B ∧ y ∈ A)) ∨
    ((x ∈ A ∧ z ∈ B) ∨ (x ∈ B ∧ z ∈ A)) ∧ ((z ∈ A ∧ y ∈ A) ∨ (z ∈ B ∧ y ∈ B)) := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases Finset.mem_union.mp hz with hzA | hzB
  · exact Or.inl ⟨Or.inl ⟨hx, hzA⟩, Or.inl ⟨hzA, hy⟩⟩
  · exact Or.inr ⟨Or.inl ⟨hx, hzB⟩, Or.inr ⟨hzB, hy⟩⟩
  · exact Or.inr ⟨Or.inr ⟨hx, hzA⟩, Or.inl ⟨hzA, hy⟩⟩
  · exact Or.inl ⟨Or.inr ⟨hx, hzB⟩, Or.inr ⟨hzB, hy⟩⟩

private lemma arithmetic_L3_contradiction {n r s a b μ eG eW cutSW eS : ℕ}
    (hr : 2 ≤ r) (hsr : s ≤ r) (hrs : r ≤ s + 2) (hn_ge : r + 2 ≤ n)
    (hW_s : a + b + s = n) (hμ : eW + μ = a * b) (hpart : cutSW + eW + eS = eG)
    (hcut : cutSW ≤ s * (11 * r)) (heS : eS ≤ s.choose 2)
    (hμ_lb : a + b + (11 * r - 2) ^ 2 ≤ μ + 4)
    (hedges : (n - r) ^ 2 / 4 + (r + 1).choose 2 ≤ eG) : False := by
  obtain ⟨hedges_lb, h4e_z, hcut_z, hS_z⟩ :=
    four_mul_eG_ineqs (by omega : r ≤ n) hW_s hμ hpart hcut heS hedges
  have hμ_z : (n : ℤ) - s + (11 * (r : ℤ) - 2) ^ 2 ≤ (μ : ℤ) + 4 := by
    have h1 : (a : ℤ) + b = (n : ℤ) - s := by omega
    zify [show 2 ≤ 11 * r by omega] at hμ_lb; linarith only [h1, hμ_lb]
  have hns_sq : ((n : ℤ) - s) ^ 2 - 4 * ((n : ℤ) - s) ≤ ((n : ℤ) - r) ^ 2 - 4 := by
    have h3 : ((n : ℤ) - s - 2) ^ 2 ≤ ((n : ℤ) - r) ^ 2 := by
      nlinarith only [show (0 : ℤ) ≤ (n : ℤ) - s - 2 by omega,
        show (n : ℤ) - s - 2 ≤ (n : ℤ) - r by omega]
    linarith only [h3,
      show ((n : ℤ) - s) ^ 2 - 4 * ((n : ℤ) - s) = ((n : ℤ) - s - 2) ^ 2 - 4 by ring]
  have hsr_z : (s : ℤ) ≤ r := Int.ofNat_le.mpr hsr
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg _; have hr2 : (2 : ℤ) ≤ r := Int.ofNat_le.mpr hr
  have hcut_r : 44 * (s : ℤ) * r ≤ 44 * (r : ℤ) ^ 2 := by nlinarith only [hsr_z, hr2]
  have hS_r : 2 * (s : ℤ) * ((s : ℤ) - 1) ≤ 2 * (r : ℤ) * ((r : ℤ) - 1) := by
    nlinarith only [hsr_z, hs0, hr2]
  have hcomb : 2 * (r : ℤ) * (r + 1) - 3 ≤
      12 - 4 * (11 * (r : ℤ) - 2) ^ 2 + 44 * (r : ℤ) ^ 2 + 2 * (r : ℤ) * ((r : ℤ) - 1) := by
    linarith only [hedges_lb, h4e_z, hcut_z, hS_z, hμ_z, hns_sq, hcut_r, hS_r,
      sq_nonneg ((a : ℤ) - b)]
  have hpoly : 440 * (r : ℤ) ^ 2 - 172 * (r : ℤ) + 1 ≤ 0 := by
    linarith only [hcomb, show (11 * (r : ℤ) - 2) ^ 2 = 121 * (r : ℤ) ^ 2 - 44 * r + 4 by ring,
      show 2 * (r : ℤ) * (r + 1) = 2 * (r : ℤ) ^ 2 + 2 * r by ring,
      show 2 * (r : ℤ) * ((r : ℤ) - 1) = 2 * (r : ℤ) ^ 2 - 2 * r by ring]
  nlinarith only [hpoly, hr2]

private lemma not_sPath_opp_len_2l_sub_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {x y : V} (hx : x ∈ ctx.A) (hy : y ∈ ctx.B) {q : G.Walk x y} (hq : q.IsPath)
    (hq_len : q.length = 2 * ℓ - 2) (hq_supp : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ ctx.S) :
    False := by
  have hℓ := ctx.hℓ; have hr := ctx.hr; have hrℓ := ctx.hrℓ
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj hx (h ▸ hy)
  have hS_lb := (sPath_internal_card_le hxy hq hq_supp).1
  let N₁ := G.neighborFinsetIn ctx.B x \ {y}; let N₂ := G.neighborFinsetIn ctx.A y \ {x}
  have hno_edge : ∀ a ∈ N₂, ∀ b ∈ N₁, ¬ G.Adj a b := fun a ha b hb hab ↦ by
    rw [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinsetIn] at ha hb
    rcases ha with ⟨⟨haA, hya⟩, hax⟩; rcases hb with ⟨⟨hbB, hxb⟩, hby⟩
    let p : G.Walk x y := Walk.cons hxb (Walk.cons hab.symm (Walk.cons hya.symm Walk.nil))
    have hxb_ne : x ≠ b := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj hx (h ▸ hbB)
    have hba_ne : b ≠ a := fun h ↦ Finset.disjoint_right.mp ctx.hAB_disj hbB (h ▸ haA)
    have hay_ne : a ≠ y := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj haA (h ▸ hy)
    have hp : p.IsPath :=
      Walk.IsPath.mk' (by simp [p, hxb_ne, Ne.symm hax, hxy, hba_ne, hby, hay_ne])
    have hp_supp : ∀ z ∈ p.support, z ∈ ctx.W := fun z hz ↦ by
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        [exact ctx.hAB_union ▸ Finset.mem_union_left ctx.B hx;
         exact ctx.hAB_union ▸ Finset.mem_union_right ctx.A hbB;
         exact ctx.hAB_union ▸ Finset.mem_union_left ctx.B haA;
         exact ctx.hAB_union ▸ Finset.mem_union_right ctx.A hy]
    exact not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hxy hp hq (by simp [p]) (by omega)
      hp_supp hq_supp (by simp [p, hq_len]; omega) ctx.hfree
  have hdegB_x := degreeIn_eq_right_of_indep ctx.hAB_disj ctx.hAB_union (ctx.hA_indep x hx)
  have hdegA_y := degreeIn_eq_right_of_indep ctx.hAB_disj.symm
    (Finset.union_comm ctx.B ctx.A ▸ ctx.hAB_union) (ctx.hB_indep y hy)
  have hN₁_sub : N₁ ⊆ ctx.B := Finset.sdiff_subset.trans (G.neighborFinsetIn_subset ctx.B x)
  have hN₂_sub : N₂ ⊆ ctx.A := Finset.sdiff_subset.trans (G.neighborFinsetIn_subset ctx.A y)
  have hy_not_N₁ : y ∉ N₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self y)
  have hN₁_ge : 11 * r - 1 ≤ N₁.card := by
    have := ctx.hW_in x (ctx.hAB_union ▸ Finset.mem_union_left ctx.B hx)
    have := degreeIn_le_card_sdiff_singleton_add_one G ctx.B x y; dsimp only [N₁]; omega
  have hdegAy_ub := degreeIn_le_card_sdiff_singleton_add_one G ctx.A y x
  have hN₂_ge : 11 * r - 1 ≤ N₂.card := by
    have := ctx.hW_in y (ctx.hAB_union ▸ Finset.mem_union_right ctx.A hy)
    dsimp only [N₂]; omega
  let μ := ∑ b ∈ ctx.B, (ctx.A.card - G.degreeIn ctx.A b)
  have hμ_eq : (G.induce (ctx.W : Set V)).edgeFinset.card + μ = ctx.A.card * ctx.B.card := by
    have := cutEdgeCount_add_sum_missing G ctx.A ctx.B; have := ctx.hW_edges; omega
  let B_ins := insert y N₁
  have hBins_sub : B_ins ⊆ ctx.B := Finset.insert_subset hy hN₁_sub
  have hμ_split : μ = (∑ b ∈ N₁, (ctx.A.card - G.degreeIn ctx.A b)) +
      (ctx.A.card - G.degreeIn ctx.A y) +
      ∑ b ∈ ctx.B \ B_ins, (ctx.A.card - G.degreeIn ctx.A b) := by
    dsimp only [μ]; rw [← Finset.sum_sdiff hBins_sub, Finset.sum_insert hy_not_N₁]; ring
  have hsum_N₁ := sum_missing_ge_mul_of_disj G hN₂_sub fun b hb a ha ↦ hno_edge a ha b hb
  have hsum_rest : (ctx.B \ B_ins).card ≤
      ∑ b ∈ ctx.B \ B_ins, (ctx.A.card - G.degreeIn ctx.A b) := by
    simpa only [Finset.card_singleton, mul_one] using
      sum_missing_ge_mul_of_disj G (Finset.singleton_subset_iff.mpr hx) fun b hb a ha hadj ↦ by
        have ha_eq : a = x := Finset.mem_singleton.mp ha
        rcases Finset.mem_sdiff.mp hb with ⟨hbB, hb_not⟩
        have hbm : b ∈ G.neighborFinsetIn ctx.B x := G.mem_neighborFinsetIn.mpr ⟨hbB, ha_eq ▸ hadj⟩
        by_cases hby : b = y
        · exact hb_not (hby ▸ Finset.mem_insert_self _ _)
        · exact hb_not (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨hbm, Finset.notMem_singleton.mpr hby⟩))
  have hμ_lb : ctx.A.card + ctx.B.card + (11 * r - 2) ^ 2 ≤ μ + 4 := by
    have hAy_le := G.degreeIn_le_card ctx.A y
    have hBins_c : N₁.card + 1 ≤ ctx.B.card := by
      simpa [B_ins, Finset.card_insert_of_notMem hy_not_N₁] using Finset.card_le_card hBins_sub
    have hrest_c : (ctx.B \ B_ins).card = ctx.B.card - (N₁.card + 1) := by
      rw [Finset.card_sdiff_of_subset hBins_sub, Finset.card_insert_of_notMem hy_not_N₁]
    have h1 : N₁.card * N₂.card + (ctx.A.card - G.degreeIn ctx.A y) +
        (ctx.B.card - (N₁.card + 1)) ≤ μ := by omega
    have h2 : (11 * r - 2) * (11 * r - 2) ≤ (N₁.card - 1) * (N₂.card - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    zify [show 1 ≤ N₁.card by omega, show 1 ≤ N₂.card by omega, hAy_le, hBins_c] at h1 h2
    nlinarith only [h1, h2, sq (11 * (r : ℤ) - 2),
      show (G.degreeIn ctx.A y : ℤ) ≤ N₂.card + 1 by exact_mod_cast hdegAy_ub]
  have hn_ge : r + 2 ≤ Fintype.card V := by have := ctx.hn_big; nlinarith only [this, hr]
  exact arithmetic_L3_contradiction hr ctx.hs_le_r (by omega) hn_ge
    (card_add_card_add_sdiff_eq ctx.hAB_disj ctx.hAB_union ctx.hS) hμ_eq
    (ctx.hS ▸ cutEdgeCount_compl_add_eq G ctx.W) (cutEdgeCount_W_S_le_of_lt ctx.hS ctx.hW_out)
    (card_edgeFinset_induce_le_choose_two G ctx.S) hμ_lb ctx.hedges

private lemma not_sPath_opp_len_2l_sub_2_any {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {a b : V} (hab : (a ∈ ctx.A ∧ b ∈ ctx.B) ∨ (a ∈ ctx.B ∧ b ∈ ctx.A)) {p : G.Walk a b}
    (hp : p.IsPath) (hp_len : p.length = 2 * ℓ - 2)
    (hp_supp : ∀ w ∈ p.support, w ≠ a → w ≠ b → w ∈ ctx.S) : False := by
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_sPath_opp_len_2l_sub_2 ctx ha hb hp hp_len hp_supp
  · exact not_sPath_opp_len_2l_sub_2 ctx.swap ha hb hp hp_len hp_supp

private lemma not_adj_both_sides_of_mem_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {v a b : V} (hv : v ∈ ctx.S) (ha : a ∈ ctx.A) (hb : b ∈ ctx.B)
    (hva : G.Adj v a) (hvb : G.Adj v b) : False := by
  have hℓ := ctx.hℓ
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj ha (h ▸ hb)
  let q : G.Walk a b := Walk.cons hva.symm (Walk.cons hvb Walk.nil)
  have hq : q.IsPath := Walk.IsPath.mk' (by simp [q, hva.ne.symm, hab, hvb.ne])
  have hq_supp : ∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ ctx.S := fun z hz hza hzb ↦ by
    simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl; { exact absurd rfl hza }; { exact hv }; exact absurd rfl hzb
  rcases Nat.eq_or_lt_of_le hℓ with hℓ2 | hℓ3
  · exact not_sPath_opp_len_2l_sub_2 ctx ha hb hq (by simp [q]; omega) hq_supp
  · obtain ⟨p, hp, hp_len, hp_supp⟩ :=
      ctx.hconn_opp (Or.inl ⟨ha, hb⟩) (2 * ℓ - 1) (by omega) (by omega) ⟨ℓ - 1, by omega⟩
    exact not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hab hp hq (by omega) (by simp [q])
      hp_supp hq_supp (by simp [q, hp_len]; omega) ctx.hfree

private lemma sPath_neighborFinset_subset_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {x y : V} (_hxW : x ∈ ctx.W) (_hyW : y ∈ ctx.W) {q : G.Walk x y} (hq : q.IsPath)
    (hq_supp : ∀ w ∈ q.support, w ≠ x → w ≠ y → w ∈ ctx.S)
    (hlen_side : (q.length = 2 * ℓ - 1 ∧ ((x ∈ ctx.A ∧ y ∈ ctx.A) ∨ (x ∈ ctx.B ∧ y ∈ ctx.B))) ∨
      (q.length = 2 * ℓ ∧ ((x ∈ ctx.A ∧ y ∈ ctx.B) ∨ (x ∈ ctx.B ∧ y ∈ ctx.A))))
    (hI_eq : (q.support.toFinset.erase x).erase y = ctx.S)
    (hbad_L2 : q.length = 2 * ℓ → ∀ {a b : V},
      ((a ∈ ctx.A ∧ b ∈ ctx.A) ∨ (a ∈ ctx.B ∧ b ∈ ctx.B)) → a ≠ b →
      ∀ {p : G.Walk a b}, p.IsPath → p.length = 2 * ℓ - 1 →
      (∀ w ∈ p.support, w ≠ a → w ≠ b → w ∈ ctx.S) → False)
    {u : V} (hu : u ∈ (ctx.S.erase (q.getVert 1)).erase (q.getVert (q.length - 1))) :
    G.neighborFinsetIn ctx.W u ⊆ {x, y} := by
  have hℓ := ctx.hℓ
  have huI : u ∈ (q.support.toFinset.erase x).erase y :=
    hI_eq ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp
    (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huI)))
  have hi_range : 2 ≤ i ∧ i ≤ q.length - 2 := by
    have hi0 : i ≠ 0 := by rintro rfl; exact
      (Finset.mem_erase.mp (Finset.mem_erase.mp huI).2).1 (hi_eq ▸ Walk.getVert_zero q)
    have hi1 : i ≠ 1 := by
      rintro rfl; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 hi_eq.symm
    have hiL : i ≠ q.length := by
      rintro rfl; exact (Finset.mem_erase.mp huI).1 (hi_eq ▸ Walk.getVert_length q)
    have hiL1 : i ≠ q.length - 1 := by
      rintro rfl; exact (Finset.mem_erase.mp hu).1 hi_eq.symm
    omega
  intro z hz; rw [G.mem_neighborFinsetIn] at hz; rcases hz with ⟨hzW, huz⟩
  by_contra hz_not; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
  rcases hz_not with ⟨hzx, hzy⟩
  obtain ⟨p₁, hp₁, hp₁_len, hp₁_supp⟩ := sPath_split_append_left ctx.hS hq hq_supp
    (by omega : i < q.length) (hi_eq.symm ▸ huz) hzW hzx hzy
  obtain ⟨p₂, hp₂, hp₂_len, hp₂_supp⟩ := sPath_split_append_right ctx.hS hq hq_supp
    (by omega : 0 < i) hi_le (hi_eq.symm ▸ huz) hzW hzx hzy
  have kill_same : ∀ {a b}, a ≠ b → ((a ∈ ctx.A ∧ b ∈ ctx.A) ∨ (a ∈ ctx.B ∧ b ∈ ctx.B)) →
      ∀ {p : G.Walk a b}, p.IsPath → (∀ w ∈ p.support, w ≠ a → w ≠ b → w ∈ ctx.S) →
      3 ≤ p.length → p.length ≤ 2 * ℓ - 1 → Odd p.length →
      (p.length = 2 * ℓ - 1 → False) → False :=
    fun {a b} hab hs {p} hp hp_s _ h_ub h_odd htop_f ↦ by
      rcases Nat.eq_or_lt_of_le h_ub with htop | hlt; { exact htop_f htop }
      obtain ⟨m, hm⟩ := h_odd; obtain ⟨pw, hpw, _, hpw_s⟩ :=
        ctx.hconn_same hs hab (2 * ℓ + 1 - p.length) (by omega) (by omega) ⟨ℓ - m, by omega⟩
      exact not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hab hpw hp (by omega) (by omega)
        hpw_s hp_s (by omega) ctx.hfree
  have kill_opp : ∀ {a b}, a ≠ b → ((a ∈ ctx.A ∧ b ∈ ctx.B) ∨ (a ∈ ctx.B ∧ b ∈ ctx.A)) →
      ∀ {p : G.Walk a b}, p.IsPath → (∀ w ∈ p.support, w ≠ a → w ≠ b → w ∈ ctx.S) →
      4 ≤ p.length → p.length ≤ 2 * ℓ - 2 → Even p.length → False :=
    fun {a b} hab ho {p} hp hp_s _ h_ub h_ev ↦ by
      rcases Nat.eq_or_lt_of_le h_ub with htop | hlt
      · exact not_sPath_opp_len_2l_sub_2_any ctx ho hp htop hp_s
      · obtain ⟨m, hm⟩ := h_ev; obtain ⟨pw, hpw, _, hpw_s⟩ :=
          ctx.hconn_opp ho (2 * ℓ + 1 - p.length) (by omega) (by omega) ⟨ℓ - m, by omega⟩
        exact not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hab hpw hp (by omega) (by omega)
          hpw_s hp_s (by omega) ctx.hfree
  rcases hlen_side with ⟨hlen, hsame_xy⟩ | ⟨hlen, hopp_xy⟩ <;>
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases side_xor_same hsame_xy (ctx.hAB_union.symm ▸ hzW) with ⟨hs_xz, _⟩ | ⟨_, ho_zy⟩
    · exact kill_same (Ne.symm hzx) hs_xz hp₁ hp₁_supp (by omega) (by omega) ⟨m, by omega⟩
        (fun _ ↦ by omega)
    · exact kill_opp hzy ho_zy hp₂ hp₂_supp (by omega) (by omega) ⟨ℓ - m, by omega⟩
  · rcases side_xor_same hsame_xy (ctx.hAB_union.symm ▸ hzW) with ⟨_, hs_zy⟩ | ⟨ho_xz, _⟩
    · exact kill_same hzy hs_zy hp₂ hp₂_supp (by omega) (by omega) ⟨ℓ - m - 1, by omega⟩
        (fun _ ↦ by omega)
    · exact kill_opp (Ne.symm hzx) ho_xz hp₁ hp₁_supp (by omega) (by omega) ⟨m + 1, by omega⟩
  · rcases side_xor_opp hopp_xy (ctx.hAB_union.symm ▸ hzW) with ⟨hs_xz, _⟩ | ⟨_, hs_zy⟩
    · exact kill_same (Ne.symm hzx) hs_xz hp₁ hp₁_supp (by omega) (by omega) ⟨m, by omega⟩
        (fun htop ↦ hbad_L2 hlen hs_xz (Ne.symm hzx) hp₁ htop hp₁_supp)
    · exact kill_same hzy hs_zy hp₂ hp₂_supp (by omega) (by omega) ⟨ℓ - m, by omega⟩
        (fun htop ↦ hbad_L2 hlen hs_zy hzy hp₂ htop hp₂_supp)
  · rcases side_xor_opp hopp_xy (ctx.hAB_union.symm ▸ hzW) with ⟨_, ho_zy⟩ | ⟨ho_xz, _⟩
    · exact kill_opp hzy ho_zy hp₂ hp₂_supp (by omega) (by omega) ⟨ℓ - m, by omega⟩
    · exact kill_opp (Ne.symm hzx) ho_xz hp₁ hp₁_supp (by omega) (by omega) ⟨m + 1, by omega⟩

private lemma disjoint_nbhd_of_sPath_same_len_2l_sub_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {x' y' : V} (hx' : x' ∈ ctx.A) (hy' : y' ∈ ctx.A) (hx'y' : x' ≠ y') {q' : G.Walk x' y'}
    (hq' : q'.IsPath) (hq'_len : q'.length = 2 * ℓ - 1)
    (hq'_supp : ∀ z ∈ q'.support, z ≠ x' → z ≠ y' → z ∈ ctx.S) :
    Disjoint (G.neighborFinsetIn ctx.B x') (G.neighborFinsetIn ctx.B y') := by
  have hℓ := ctx.hℓ
  rw [Finset.disjoint_left]; intro b hb1 hb2; rw [G.mem_neighborFinsetIn] at hb1 hb2
  let p : G.Walk x' y' := Walk.cons hb1.2 (Walk.cons hb2.2.symm Walk.nil)
  have hx'b_ne : x' ≠ b := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj hx' (h ▸ hb1.1)
  have hby'_ne : b ≠ y' := fun h ↦ Finset.disjoint_right.mp ctx.hAB_disj hb2.1 (h ▸ hy')
  have hp : p.IsPath := Walk.IsPath.mk' (by simp [p, hx'b_ne, hx'y', hby'_ne])
  have hp_supp : ∀ z ∈ p.support, z ∈ ctx.W := fun z hz ↦ by
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> [exact ctx.hAB_union ▸ Finset.mem_union_left ctx.B hx';
      exact ctx.hAB_union ▸ Finset.mem_union_right ctx.A hb1.1;
      exact ctx.hAB_union ▸ Finset.mem_union_left ctx.B hy']
  exact not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hx'y' hp hq' (by simp [p]) (by omega)
    hp_supp hq'_supp (by simp [p, hq'_len]; omega) ctx.hfree

private lemma arithmetic_L2_r_case {n r ℓ eG eW cutSW eS : ℕ}
    (hr : 2 ≤ r) (hn_big : 100000 * r ^ 2 + 1000 * ℓ + 1000 ≤ n)
    (hpart : cutSW + eW + eS = eG) (hW_ub : eW ≤ (n - r - 1) ^ 2 / 4)
    (hcut_SW : cutSW ≤ r * (11 * r)) (heS : eS ≤ r.choose 2)
    (hedges : (n - r) ^ 2 / 4 + (r + 1).choose 2 ≤ eG) : False := by
  have hc_r := two_mul_choose_two r; have hc_r1 := two_mul_choose_two (r + 1)
  rw [Nat.add_sub_cancel] at hc_r1
  have hdiv1 : (n - r) ^ 2 ≤ 4 * ((n - r) ^ 2 / 4) + 3 := by
    have := Nat.div_add_mod ((n - r) ^ 2) 4
    have := Nat.mod_lt ((n - r) ^ 2) (by decide : 0 < 4); omega
  have h4e_lb : (n - r) ^ 2 + 2 * ((r + 1) * r) ≤ 4 * eG + 3 := by
    linarith only [hedges, hdiv1, hc_r1]
  have h4e_ub : 4 * eG ≤ (n - r - 1) ^ 2 + 4 * (r * (11 * r)) + 2 * (r * (r - 1)) := by
    have := Nat.mul_div_le ((n - r - 1) ^ 2) 4; omega
  have hn_z : 100000 * (r : ℤ) ^ 2 + 1000 * (ℓ : ℤ) + 1000 ≤ n := by exact_mod_cast hn_big
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hℓ0 : (0 : ℤ) ≤ ℓ := Nat.cast_nonneg _
  have h1 : (n - r : ℤ) ^ 2 + 2 * ((r : ℤ) + 1) * r ≤ 4 * (eG : ℤ) + 3 := by
    zify [show r ≤ n by nlinarith only [hn_z, hr2, hℓ0]] at h4e_lb; linarith only [h4e_lb]
  have h2 : 4 * (eG : ℤ) ≤
      ((n : ℤ) - r - 1) ^ 2 + 44 * (r : ℤ) ^ 2 + 2 * (r : ℤ) * ((r : ℤ) - 1) := by
    rw [Nat.sub_sub] at h4e_ub
    zify [show r + 1 ≤ n by nlinarith only [hn_z, hr2, hℓ0], show 1 ≤ r by omega] at h4e_ub
    nlinarith only [h4e_ub]
  nlinarith only [h1, h2, hn_z, hr2, hℓ0]

private lemma arithmetic_L2_contradiction {n r s a b G_indW eG cutSW eS Zcard : ℕ}
    (hr : 2 ≤ r) (hs_lt : s < r) (hs_eq : s = r - 1) (hW_s : a + b + s = n) (ha2 : 2 ≤ a)
    (hpart : cutSW + G_indW + eS = eG) (hW_ub : G_indW + 11 * r * Zcard ≤ (a - 1) * b)
    (hcut_ub : cutSW ≤ 2 * Zcard + 2 * s) (heS : eS ≤ s.choose 2)
    (hedges : (n - r) ^ 2 / 4 + (r + 1).choose 2 ≤ eG) : False := by
  have hab_prod : (a - 1) * b ≤ (n - r) ^ 2 / 4 := by
    rw [← show a - 1 + b = n - r by omega]; exact prod_le_sq_sum_div_four (a - 1) b
  have hc1 := two_mul_choose_two s; have hc2 := two_mul_choose_two (r + 1)
  rw [Nat.add_sub_cancel] at hc2
  have hchoose_step : s.choose 2 + 2 * s + 1 ≤ (r + 1).choose 2 := by
    have h2 : 2 * (s.choose 2 + 2 * s + 1) = s * (s - 1) + 4 * s + 2 := by omega
    zify [show 1 ≤ s by omega] at h2 hc2
    nlinarith only [h2, hc2, show (s : ℤ) = (r : ℤ) - 1 by omega]
  have hZ : 2 * Zcard ≤ 11 * r * Zcard := by nlinarith only [hr]
  omega

private lemma not_sPath_same_len_2l_sub_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {x y : V} (hx : x ∈ ctx.A) (hy : y ∈ ctx.A) (hxy : x ≠ y) {q : G.Walk x y} (hq : q.IsPath)
    (hq_len : q.length = 2 * ℓ - 1) (hq_supp : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ ctx.S) :
    False := by
  have hℓ := ctx.hℓ; have hr := ctx.hr; have hrℓ := ctx.hrℓ
  have hS_lb_pair := sPath_internal_card_le hxy hq hq_supp
  have hpart := ctx.hS ▸ cutEdgeCount_compl_add_eq G ctx.W
  have hW_add_s := card_add_card_add_sdiff_eq ctx.hAB_disj ctx.hAB_union ctx.hS
  have hA2 : 2 ≤ ctx.A.card := (Finset.card_pair hxy).symm.trans_le
    (Finset.card_le_card (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)))
  have heS := card_edgeFinset_induce_le_choose_two G ctx.S
  have hdisj_nb : ∀ {a b}, a ∈ ctx.A → b ∈ ctx.A → a ≠ b → ∀ {p : G.Walk a b}, p.IsPath →
      p.length = 2 * ℓ - 1 → (∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ ctx.S) →
      G.degreeIn ctx.B a + G.degreeIn ctx.B b ≤ ctx.B.card := fun {a b} ha hb hab {p} hp hl hs ↦ by
    rw [G.degreeIn_def, G.degreeIn_def, ← Finset.card_union_of_disjoint
      (disjoint_nbhd_of_sPath_same_len_2l_sub_1 ctx ha hb hab hp hl hs)]
    exact Finset.card_le_card (Finset.union_subset (G.neighborFinsetIn_subset _ _)
      (G.neighborFinsetIn_subset _ _))
  have hdeg_xy := hdisj_nb hx hy hxy hq hq_len hq_supp
  rcases Nat.eq_or_lt_of_le ctx.hs_le_r with hs_eq_r | hs_lt_r
  · have hcut_ub : G.cutEdgeCount ctx.A ctx.B ≤ (ctx.A.card - 1) * ctx.B.card := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left]
      let A' := (ctx.A.erase x).erase y
      have hyA : y ∈ ctx.A.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [← Finset.add_sum_erase ctx.A _ hx, ← Finset.add_sum_erase (ctx.A.erase x) _ hyA]
      have hsum_A' : ∑ u ∈ A', G.degreeIn ctx.B u ≤ (ctx.A.card - 2) * ctx.B.card := by
        calc ∑ u ∈ A', G.degreeIn ctx.B u ≤ ∑ _u ∈ A', ctx.B.card :=
              Finset.sum_le_sum fun u _ ↦ G.degreeIn_le_card ctx.B u
          _ = (ctx.A.card - 2) * ctx.B.card := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hyA,
                Finset.card_erase_of_mem hx, Nat.sub_sub]
      have hmul : ctx.B.card + (ctx.A.card - 2) * ctx.B.card = (ctx.A.card - 1) * ctx.B.card := by
        zify [show 1 ≤ ctx.A.card by omega, hA2]; ring
      dsimp only [A'] at hsum_A'; omega
    have hprod := prod_le_sq_sum_div_four (ctx.A.card - 1) ctx.B.card
    rw [show ctx.A.card - 1 + ctx.B.card = Fintype.card V - r - 1 by omega] at hprod
    have hcut_SW := cutEdgeCount_W_S_le_of_lt ctx.hS ctx.hW_out; rw [hs_eq_r] at hcut_SW heS
    exact arithmetic_L2_r_case hr ctx.hn_big hpart (ctx.hW_edges ▸ hcut_ub |>.trans hprod)
      hcut_SW heS ctx.hedges
  · have hs_eq : ctx.S.card = r - 1 := by omega
    have hI_eq_S : (q.support.toFinset.erase x).erase y = ctx.S := hS_lb_pair.2 (by omega)
    let u₁ := q.getVert 1; let u_k := q.getVert (q.length - 1)
    obtain ⟨hu₁_S, hu_k_S, hu₁_ne_uk, hadj_x_u₁, hadj_uk_y⟩ :=
      sPath_cut_endpoints hq (by omega) hq_supp
    have hxW : x ∈ ctx.W := ctx.hAB_union ▸ Finset.mem_union_left ctx.B hx
    have hyW : y ∈ ctx.W := ctx.hAB_union ▸ Finset.mem_union_left ctx.B hy
    have hmid_deg : ∀ u ∈ (ctx.S.erase u₁).erase u_k, G.degreeIn ctx.W u ≤ 2 := fun u hu ↦ by
      have hsub := sPath_neighborFinset_subset_endpoints ctx hxW hyW hq hq_supp
        (Or.inl ⟨hq_len, Or.inl ⟨hx, hy⟩⟩) hI_eq_S (fun h ↦ False.elim (by omega)) hu
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le x {y}).trans (by simp))
    let Z := ((G.neighborFinsetIn ctx.W u₁ ∪ G.neighborFinsetIn ctx.W u_k).erase x).erase y
    have hZ_sub_A : Z ⊆ (ctx.A.erase x).erase y := fun z hz ↦ by
      simp only [Z, Finset.mem_erase, Finset.mem_union, G.mem_neighborFinsetIn] at hz
      rcases hz with ⟨hzy, hzx, ⟨hzW, hu₁z⟩ | ⟨hzW, hukz⟩⟩ <;>
        refine Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, ?_⟩⟩ <;>
        rcases Finset.mem_union.mp (ctx.hAB_union.symm ▸ hzW) with hzA | hzB
      · exact hzA
      · exact False.elim (not_adj_both_sides_of_mem_S ctx hu₁_S hx hzB hadj_x_u₁.symm hu₁z)
      · exact hzA
      · exact False.elim (not_adj_both_sides_of_mem_S ctx hu_k_S hy hzB hadj_uk_y hukz)
    have hZ_disj_miss : ∀ z ∈ Z, 11 * r ≤ ctx.B.card - G.degreeIn ctx.B z := fun z hz ↦ by
      have hzA : z ∈ ctx.A := (Finset.mem_erase.mp (Finset.mem_erase.mp (hZ_sub_A hz)).2).2
      simp only [Z, Finset.mem_erase, Finset.mem_union, G.mem_neighborFinsetIn] at hz
      rcases hz with ⟨hzy, hzx, ⟨hzW, hu₁z⟩ | ⟨hzW, hukz⟩⟩
      · obtain ⟨p₂, hp₂, _, hp₂_s⟩ := sPath_split_append_right ctx.hS hq hq_supp
          (by omega : 0 < 1) (by omega : 1 ≤ q.length) hu₁z hzW hzx hzy
        have := hdisj_nb hzA hy hzy hp₂ (by omega) hp₂_s
        have hy_d := ctx.hW_in y hyW
        rw [degreeIn_eq_right_of_indep ctx.hAB_disj ctx.hAB_union (ctx.hA_indep y hy)] at hy_d
        omega
      · obtain ⟨p₁, hp₁, _, hp₁_s⟩ := sPath_split_append_left ctx.hS hq hq_supp
          (by omega : q.length - 1 < q.length) hukz hzW hzx hzy
        have := hdisj_nb hx hzA hzx.symm hp₁ (by omega) hp₁_s
        have hx_d := ctx.hW_in x hxW
        rw [degreeIn_eq_right_of_indep ctx.hAB_disj ctx.hAB_union (ctx.hA_indep x hx)] at hx_d
        omega
    let A_sub := insert x (insert y Z)
    have hx_not_Z : x ∉ insert y Z := by
      simp only [Finset.mem_insert, Finset.mem_erase, Z, not_or]; exact ⟨hxy, fun h ↦ h.2.1 rfl⟩
    have hy_not_Z : y ∉ Z := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hAsub_sub : A_sub ⊆ ctx.A := Finset.insert_subset hx (Finset.insert_subset hy
      (hZ_sub_A.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))
    have hmiss_lb : ctx.B.card + 11 * r * Z.card ≤
        ∑ u ∈ ctx.A, (ctx.B.card - G.degreeIn ctx.B u) := by
      calc ctx.B.card + 11 * r * Z.card
          ≤ (ctx.B.card - G.degreeIn ctx.B x) +
              ((ctx.B.card - G.degreeIn ctx.B y) + ∑ _z ∈ Z, 11 * r) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm Z.card]
              have := G.degreeIn_le_card ctx.B x; have := G.degreeIn_le_card ctx.B y; omega
        _ ≤ (ctx.B.card - G.degreeIn ctx.B x) + ((ctx.B.card - G.degreeIn ctx.B y) +
              ∑ z ∈ Z, (ctx.B.card - G.degreeIn ctx.B z)) := by
              gcongr with z hz; exact hZ_disj_miss z hz
        _ = ∑ u ∈ A_sub, (ctx.B.card - G.degreeIn ctx.B u) := by
              dsimp only [A_sub]; rw [Finset.sum_insert hx_not_Z, Finset.sum_insert hy_not_Z]
        _ ≤ ∑ u ∈ ctx.A, (ctx.B.card - G.degreeIn ctx.B u) := Finset.sum_le_sum_of_subset hAsub_sub
    have hW_ub : (G.induce (ctx.W : Set V)).edgeFinset.card + 11 * r * Z.card ≤
        (ctx.A.card - 1) * ctx.B.card := by
      have hadd := cutEdgeCount_add_sum_missing G ctx.B ctx.A
      rw [G.cutEdgeCount_comm, mul_comm ctx.B.card ctx.A.card] at hadd
      have hmul : ctx.B.card + (ctx.A.card - 1) * ctx.B.card = ctx.A.card * ctx.B.card := by
        zify [show 1 ≤ ctx.A.card by omega]; ring
      have := ctx.hW_edges; omega
    have hdeg_end : ∀ u, (∀ z ∈ G.neighborFinsetIn ctx.W u,
        z ∈ G.neighborFinsetIn ctx.W u₁ ∪ G.neighborFinsetIn ctx.W u_k) →
        G.degreeIn ctx.W u ≤ Z.card + 2 := fun u hsub ↦ by
      have hsub_ins : G.neighborFinsetIn ctx.W u ⊆ insert x (insert y Z) := fun z hz ↦ by
        by_cases hzx : z = x; · exact hzx ▸ Finset.mem_insert_self _ _
        by_cases hzy : z = y
        · exact Finset.mem_insert_of_mem (hzy ▸ Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hsub z hz⟩⟩))
      have hle := Finset.card_le_card hsub_ins
      rw [← G.degreeIn_def, Finset.card_insert_of_notMem hx_not_Z,
        Finset.card_insert_of_notMem hy_not_Z] at hle; omega
    have hcut_ub := cutEdgeCount_W_S_split_le G hu₁_S hu_k_S hu₁_ne_uk
      (hdeg_end u₁ fun _ h ↦ Finset.mem_union_left _ h)
      (hdeg_end u_k fun _ h ↦ Finset.mem_union_right _ h) hmid_deg
    exact arithmetic_L2_contradiction hr hs_lt_r hs_eq hW_add_s hA2 hpart hW_ub
      (by omega : G.cutEdgeCount ctx.W ctx.S ≤ 2 * Z.card + 2 * ctx.S.card) heS ctx.hedges

private lemma not_sPath_same_len_2l_sub_1_any {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {a b : V} (hab_side : (a ∈ ctx.A ∧ b ∈ ctx.A) ∨ (a ∈ ctx.B ∧ b ∈ ctx.B)) (hab : a ≠ b)
    {p : G.Walk a b} (hp : p.IsPath) (hp_len : p.length = 2 * ℓ - 1)
    (hp_supp : ∀ w ∈ p.support, w ≠ a → w ≠ b → w ∈ ctx.S) : False := by
  rcases hab_side with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_sPath_same_len_2l_sub_1 ctx ha hb hab hp hp_len hp_supp
  · exact not_sPath_same_len_2l_sub_1 ctx.swap ha hb hab hp hp_len hp_supp

private lemma not_sPath_opp_len_2l {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {x y : V} (hx : x ∈ ctx.A) (hy : y ∈ ctx.B) {q : G.Walk x y} (hq : q.IsPath)
    (hq_len : q.length = 2 * ℓ) (hq_supp : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ ctx.S) :
    False := by
  have hℓ := ctx.hℓ; have hr := ctx.hr; have hrℓ := ctx.hrℓ; have := ctx.hs_le_r
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj hx (h ▸ hy)
  have hS_lb_pair := sPath_internal_card_le hxy hq hq_supp
  have hs_eq : ctx.S.card = r := by omega
  have hI_eq_S : (q.support.toFinset.erase x).erase y = ctx.S := hS_lb_pair.2 (by omega)
  let u₁ := q.getVert 1; let u_r := q.getVert (q.length - 1)
  obtain ⟨hu₁_S, hu_r_S, hu₁_ne_ur, hadj_x_u₁, hadj_ur_y⟩ :=
    sPath_cut_endpoints hq (by omega) hq_supp
  have hxW : x ∈ ctx.W := ctx.hAB_union ▸ Finset.mem_union_left ctx.B hx
  have hyW : y ∈ ctx.W := ctx.hAB_union ▸ Finset.mem_union_right ctx.A hy
  have hmid_deg : ∀ u ∈ (ctx.S.erase u₁).erase u_r, G.degreeIn ctx.W u ≤ 1 := fun u hu ↦ by
    have huS : u ∈ ctx.S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
    have hsub := sPath_neighborFinset_subset_endpoints ctx hxW hyW hq hq_supp
      (Or.inr ⟨hq_len, Or.inl ⟨hx, hy⟩⟩) hI_eq_S
      (fun _ {a b} hs hab {p} hp hl hp_s ↦ not_sPath_same_len_2l_sub_1_any ctx hs hab hp hl hp_s) hu
    rw [G.degreeIn_def]; refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_; by_contra hab_ne
    rcases Finset.mem_insert.mp (hsub ha) with rfl | ha' <;>
      rcases Finset.mem_insert.mp (hsub hb) with rfl | hb'
    · exact hab_ne rfl
    · exact not_adj_both_sides_of_mem_S ctx huS hx hy (G.mem_neighborFinsetIn.mp ha).2
        ((Finset.mem_singleton.mp hb') ▸ (G.mem_neighborFinsetIn.mp hb).2)
    · exact not_adj_both_sides_of_mem_S ctx huS hx hy (G.mem_neighborFinsetIn.mp hb).2
        ((Finset.mem_singleton.mp ha') ▸ (G.mem_neighborFinsetIn.mp ha).2)
    · exact hab_ne ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm)
  have hno_edge_len2l : ∀ {a b : V}, a ∈ ctx.A → b ∈ ctx.B → ∀ {p : G.Walk a b}, p.IsPath →
      p.length = 2 * ℓ → (∀ w ∈ p.support, w ≠ a → w ≠ b → w ∈ ctx.S) → ¬ G.Adj a b :=
    fun {a b} ha hb {p} hp hp_l hp_s hab ↦ by
      let p_edge : G.Walk a b := Walk.cons hab Walk.nil
      have hp_edge : p_edge.IsPath := Walk.IsPath.mk' (by simp [p_edge, hab.ne])
      have hp_supp : ∀ w ∈ p_edge.support, w ∈ ctx.W := fun w hw ↦ by
        simp only [p_edge, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl; { exact ctx.hAB_union ▸ Finset.mem_union_left ctx.B ha }
        exact ctx.hAB_union ▸ Finset.mem_union_right ctx.A hb
      exact not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hab.ne hp_edge hp (by simp [p_edge])
        (by omega) hp_supp hp_s
        (by simp only [p_edge, Walk.length_cons, Walk.length_nil, hp_l]; omega) ctx.hfree
  have hnot_adj_xy : ¬ G.Adj x y := hno_edge_len2l hx hy hq hq_len hq_supp
  let Z₁ := G.neighborFinsetIn ctx.A u₁ \ {x}; let Z₂ := G.neighborFinsetIn ctx.B u_r \ {y}
  have hZ₁_miss : ∀ z ∈ Z₁, ¬ G.Adj z y := fun z hz ↦ by
    rcases Finset.mem_sdiff.mp hz with ⟨hz_nb, hzx⟩
    rcases G.mem_neighborFinsetIn.mp hz_nb with ⟨hzA, hu₁z⟩
    have hzy : z ≠ y := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj hzA (h ▸ hy)
    obtain ⟨p₂, hp₂, _, hp₂_s⟩ := sPath_split_append_right ctx.hS hq hq_supp (by omega : 0 < 1)
      (by omega : 1 ≤ q.length) hu₁z (ctx.hAB_union ▸ Finset.mem_union_left ctx.B hzA)
      (Finset.notMem_singleton.mp hzx) hzy
    exact hno_edge_len2l hzA hy hp₂ (by omega) hp₂_s
  have hZ₂_miss : ∀ w ∈ Z₂, ¬ G.Adj x w := fun w hw ↦ by
    rcases Finset.mem_sdiff.mp hw with ⟨hw_nb, hwy⟩
    rcases G.mem_neighborFinsetIn.mp hw_nb with ⟨hwB, hurw⟩
    have hwx : w ≠ x := fun h ↦ Finset.disjoint_left.mp ctx.hAB_disj hx (h ▸ hwB)
    obtain ⟨p₁, hp₁, _, hp₁_s⟩ := sPath_split_append_left ctx.hS hq hq_supp
      (by omega : q.length - 1 < q.length) hurw (ctx.hAB_union ▸ Finset.mem_union_right ctx.A hwB)
      hwx (Finset.notMem_singleton.mp hwy)
    exact hno_edge_len2l hx hwB hp₁ (by omega) hp₁_s
  have hdeg_u₁ : G.degreeIn ctx.W u₁ ≤ Z₁.card + 1 := by
    have hsub_u₁ : G.neighborFinsetIn ctx.W u₁ ⊆ insert x Z₁ := fun z hz ↦ by
      rcases G.mem_neighborFinsetIn.mp hz with ⟨hzW, hu₁z⟩
      rw [← ctx.hAB_union, Finset.mem_union] at hzW
      rcases hzW with hzA | hzB
      · by_cases hzx : z = x; · exact hzx ▸ Finset.mem_insert_self _ _
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨G.mem_neighborFinsetIn.mpr ⟨hzA, hu₁z⟩, Finset.notMem_singleton.mpr hzx⟩)
      · exact False.elim (not_adj_both_sides_of_mem_S ctx hu₁_S hx hzB hadj_x_u₁.symm hu₁z)
    have hle := (Finset.card_le_card hsub_u₁).trans (Finset.card_insert_le x Z₁)
    rwa [← G.degreeIn_def] at hle
  have hdeg_ur : G.degreeIn ctx.W u_r ≤ Z₂.card + 1 := by
    have hsub_ur : G.neighborFinsetIn ctx.W u_r ⊆ insert y Z₂ := fun w hw ↦ by
      rcases G.mem_neighborFinsetIn.mp hw with ⟨hwW, hurw⟩
      rw [← ctx.hAB_union, Finset.mem_union] at hwW
      rcases hwW with hwA | hwB
      · exact False.elim (not_adj_both_sides_of_mem_S ctx hu_r_S hwA hy hurw hadj_ur_y)
      · by_cases hwy : w = y; · exact hwy ▸ Finset.mem_insert_self _ _
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨G.mem_neighborFinsetIn.mpr ⟨hwB, hurw⟩, Finset.notMem_singleton.mpr hwy⟩)
    have hle := (Finset.card_le_card hsub_ur).trans (Finset.card_insert_le y Z₂)
    rwa [← G.degreeIn_def] at hle
  have hcut_ub := cutEdgeCount_W_S_split_le G hu₁_S hu_r_S hu₁_ne_ur hdeg_u₁ hdeg_ur hmid_deg
  let μ := ∑ b ∈ ctx.B, (ctx.A.card - G.degreeIn ctx.A b)
  have hμ_eq : (G.induce (ctx.W : Set V)).edgeFinset.card + μ = ctx.A.card * ctx.B.card := by
    have := cutEdgeCount_add_sum_missing G ctx.A ctx.B; have := ctx.hW_edges; omega
  have hμ_lb : 1 + Z₁.card + Z₂.card ≤ μ := by
    have hx_not_Z₁ : x ∉ Z₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self x)
    have hy_miss : 1 + Z₁.card ≤ ctx.A.card - G.degreeIn ctx.A y := by
      have h1 := sum_missing_ge_mul_of_disj G (B' := {y})
        (Finset.insert_subset hx (Finset.sdiff_subset.trans (G.neighborFinsetIn_subset ctx.A u₁)))
        fun b hb a ha ↦ by
          rw [Finset.mem_singleton] at hb; subst hb
          rcases Finset.mem_insert.mp ha with rfl | ha1; { exact hnot_adj_xy }; exact hZ₁_miss a ha1
      simpa [add_comm, Finset.card_insert_of_notMem hx_not_Z₁] using h1
    have hw_miss : Z₂.card ≤ ∑ w ∈ Z₂, (ctx.A.card - G.degreeIn ctx.A w) := by
      simpa only [Finset.card_singleton, mul_one] using
        sum_missing_ge_mul_of_disj G (Finset.singleton_subset_iff.mpr hx) fun w hw a ha ↦ by
          rw [Finset.mem_singleton] at ha; subst ha; exact hZ₂_miss w hw
    have hy_not_Z₂ : y ∉ Z₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self y)
    have hZ₂_sub : insert y Z₂ ⊆ ctx.B :=
      Finset.insert_subset hy (Finset.sdiff_subset.trans (G.neighborFinsetIn_subset ctx.B u_r))
    have hsub_sum :=
      Finset.sum_le_sum_of_subset (f := fun b ↦ ctx.A.card - G.degreeIn ctx.A b) hZ₂_sub
    rw [Finset.sum_insert hy_not_Z₂] at hsub_sum; omega
  have hW_add_s := card_add_card_add_sdiff_eq ctx.hAB_disj ctx.hAB_union ctx.hS
  have hab_prod : ctx.A.card * ctx.B.card ≤ (Fintype.card V - r) ^ 2 / 4 := by
    rw [← show ctx.A.card + ctx.B.card = Fintype.card V - r by omega]
    exact prod_le_sq_sum_div_four ctx.A.card ctx.B.card
  have hpart := ctx.hS ▸ cutEdgeCount_compl_add_eq G ctx.W
  have heS := card_edgeFinset_induce_le_choose_two G ctx.S; rw [hs_eq] at heS
  have hchoose_step : r + r.choose 2 = (r + 1).choose 2 := by
    rw [Nat.choose_succ_succ r 1, Nat.choose_one_right]
  have := ctx.hedges; omega

private lemma sPath_parity_mod_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ} (ctx : CoreCtx G ℓ r)
    {x y : V} (_hxW : x ∈ ctx.W) (_hyW : y ∈ ctx.W) (hxy : x ≠ y)
    {q : G.Walk x y} (hq : q.IsPath) (hq_supp : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ ctx.S) :
    (((x ∈ ctx.A ∧ y ∈ ctx.A) ∨ (x ∈ ctx.B ∧ y ∈ ctx.B)) → Even q.length) ∧
    (((x ∈ ctx.A ∧ y ∈ ctx.B) ∨ (x ∈ ctx.B ∧ y ∈ ctx.A)) → Odd q.length) := by
  have hS_lb := (sPath_internal_card_le hxy hq hq_supp).1
  have hq_le : q.length ≤ 2 * ℓ := by have := ctx.hℓ; have := ctx.hs_le_r; have := ctx.hrℓ; omega
  have hq_pos : 1 ≤ q.length := by
    rcases Nat.eq_zero_or_pos q.length with h0 | hp
    · exact absurd (Walk.eq_of_length_eq_zero h0) hxy
    · exact hp
  refine ⟨fun hsame ↦ ?_, fun hopp ↦ ?_⟩
  · rcases Nat.even_or_odd q.length with hev | ⟨m, hm⟩; { exact hev }
    rcases Nat.eq_or_lt_of_le hq_pos with h1 | h2
    · have hadj : G.Adj x y := by
        rcases q with _ | ⟨hadj', q'⟩; · simp at h1
        · rcases Walk.eq_of_length_eq_zero (by simpa using h1) with rfl; exact hadj'
      rcases hsame with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
      · exact absurd hadj (ctx.hA_indep x hxA y hyA)
      · exact absurd hadj (ctx.hB_indep x hxB y hyB)
    · rcases Nat.eq_or_lt_of_le (by omega : q.length ≤ 2 * ℓ - 1) with htop | hlt
      · exact False.elim (not_sPath_same_len_2l_sub_1_any ctx hsame hxy hq htop hq_supp)
      · obtain ⟨p, hp, hp_l, hp_s⟩ :=
          ctx.hconn_same hsame hxy (2 * ℓ + 1 - q.length) (by omega) (by omega) ⟨ℓ - m, by omega⟩
        exact False.elim (not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hxy hp hq
          (by omega) (by omega) hp_s hq_supp (by omega) ctx.hfree)
  · rcases Nat.even_or_odd q.length with ⟨m, hm⟩ | hodd; swap; { exact hodd }
    rcases Nat.eq_or_lt_of_le hq_le with htop | hlt
    · rcases hopp with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
      · exact False.elim (not_sPath_opp_len_2l ctx hxA hyB hq htop hq_supp)
      · exact False.elim (not_sPath_opp_len_2l ctx.swap hxB hyA hq htop hq_supp)
    · rcases Nat.eq_or_lt_of_le (by omega : q.length ≤ 2 * ℓ - 2) with htop2 | hlt2
      · exact False.elim (not_sPath_opp_len_2l_sub_2_any ctx hopp hq htop2 hq_supp)
      · obtain ⟨p, hp, hp_l, hp_s⟩ :=
          ctx.hconn_opp hopp (2 * ℓ + 1 - q.length) (by omega) (by omega) ⟨ℓ - m, by omega⟩
        exact False.elim (not_free_cycleGraph_of_W_S_paths ctx.hS (by omega) hxy hp hq
          (by omega) (by omega) hp_s hq_supp (by omega) ctx.hfree)

end ForbiddenSPaths

/-- Given a bipartite core `W = A ∪ B` of a sufficiently large `C_{2ℓ+1}`-free graph `G`
satisfying the Zou–Li–Peng core bounds and
`(Fintype.card V - r) ^ 2 / 4 + (r + 1).choose 2 ≤ G.edgeFinset.card`, the outside set
`S = Finset.univ \ W` has cardinality at most `r`, both parts `A` and `B` have cardinality at
least `49 * Fintype.card V / 100`, and every simple path between distinct vertices `x, y ∈ W`
whose internal vertices lie in `S` has even length when `x, y` belong to the same part and odd
length when they belong to opposite parts. -/
theorem sPath_parity_of_bipartite_core_of_free_cycleGraph_odd {V : Type*} [Fintype V]
    [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {ℓ r : ℕ}
    (hℓ : 2 ≤ ℓ) (hr : 2 ≤ r) (hrℓ : r ≤ 2 * ℓ - 1)
    (hn_big : 100000 * r ^ 2 + 1000 * ℓ + 1000 ≤ Fintype.card V)
    (hfree : (_root_.SimpleGraph.cycleGraph (2 * ℓ + 1)).Free G)
    (hedges : (Fintype.card V - r) ^ 2 / 4 + (r + 1).choose 2 ≤ G.edgeFinset.card)
    {W A B : Finset V} (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = W)
    (hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hW_card : Fintype.card V - 2 * r ≤ W.card)
    (hW_in : ∀ w ∈ W, 11 * r ≤ G.degreeIn W w)
    (hW_out : ∀ v ∉ W, G.degreeIn W v < 11 * r)
    (hW_edges : (G.induce (W : Set V)).edgeFinset.card = G.cutEdgeCount A B) :
    let S := Finset.univ \ W
    S.card ≤ r ∧ 49 * Fintype.card V ≤ 100 * A.card ∧ 49 * Fintype.card V ≤ 100 * B.card ∧
      ∀ {x y : V}, x ∈ W → y ∈ W → x ≠ y → ∀ {q : G.Walk x y}, q.IsPath →
        (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ S) →
        (((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) → Even q.length) ∧
        (((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) → Odd q.length) := by
  have hn_core : 100000 * r ^ 2 + 1000 ≤ Fintype.card V := by omega
  obtain ⟨hμ_add, hs_le_r, _, hμ_100, ha_lb, hb_lb⟩ :=
    core_size_and_imbalance_bounds hr hAB_disj hAB_union hW_card hW_out hW_edges hn_core hedges
  obtain ⟨hconn_same, hconn_opp⟩ := exists_isPath_in_W_of_core_bounds hr hAB_disj hAB_union
    hA_indep hB_indep hW_in hW_edges hn_big hμ_add hμ_100 ha_lb hb_lb
  let ctx : CoreCtx G ℓ r :=
    { hℓ, hr, hrℓ, W, A, B, S := Finset.univ \ W, hAB_disj, hAB_union, hS := rfl,
      hA_indep, hB_indep, hW_in, hW_out, hW_edges, hs_le_r, hn_big, hfree, hedges,
      hconn_same, hconn_opp }
  refine ⟨hs_le_r, ha_lb, hb_lb, fun {x y} hxW hyW hxy {q} hq hq_supp ↦ ?_⟩
  exact sPath_parity_mod_two ctx hxW hyW hxy hq hq_supp

end SimpleGraph

end PaperLib
