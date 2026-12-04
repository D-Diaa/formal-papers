module

public import PaperLib.Combinatorics.SimpleGraph.StrongClique

/-!
# Ore-Degree Reductions for Strong Cliques and $2K_2$-Free Edge Bounds

This module proves the Faron–Postle conditional Ore-degree reduction for strong cliques, an exact
$\frac{1}{4} \sigma_G(H)^2$ Ore-degree bound for bipartite strong cliques whose one part is
independent in the ambient graph, and the resulting $\frac{5}{16} \sigma_G(\top)^2$ (hence
$\frac{5}{4} \Delta(G)^2$, Chung–Gyárfás–Tuza–Trotter) edge bound for finite simple graphs with
complete line-graph square ($L(G)^{(2)} = \top$) under standard Lean axioms:

1. **Ambient-independent bipartite strong clique bound**:
   `SimpleGraph.Subgraph.IsStrongClique.four_mul_ncard_edgeSet_le_oreDegree_sq_of_isIndepSet`
   showing $4 |E(H)| \le \sigma_G(H)^2$ whenever $H$ carries all ambient edges crossing into an
   ambient independent set $Y \subseteq V$.
2. **Faron–Postle neighborhood partition and conditional Ore-degree reduction**:
   `SimpleGraph.Subgraph.IsStrongClique.ncard_edgeSet_le_of_bipartite_oreDegree` proving
   $|E(H)| \le \frac{1 + \beta}{4} \sigma_G(H)^2$ for $\beta \in [\frac{1}{4}, \frac{1}{3}]$ from
   induced Ore-degree bounds on strictly smaller bipartite subgraphs $H' \le H$.
3. **Sharp Ore-degree bound on complete line-graph squares**:
   `SimpleGraph.sixteen_mul_ncard_edgeSet_le_five_mul_oreDegree_sq_of_lineGraph_square_top`
   proving $16 |E(G)| \le 5 \, \sigma_G(\top)^2$ whenever $L(G)^{(2)} = \top$.

## Main declarations

* `SimpleGraph.Subgraph.IsStrongClique.four_mul_ncard_edgeSet_le_oreDegree_sq_of_isIndepSet`
* `SimpleGraph.Subgraph.IsStrongClique.ncard_edgeSet_le_of_bipartite_oreDegree`
* `SimpleGraph.sixteen_mul_ncard_edgeSet_le_five_mul_oreDegree_sq_of_lineGraph_square_top`
-/

public section

namespace SimpleGraph

/-! ### 1. Ambient-Independent Bipartite Strong Clique Bound -/

section IndepBipartite

/-- If $H \le G$ is a strong clique on a finite vertex type, $Y \subseteq V$ is an independent set
in the ambient graph $G$, and $H$ consists precisely of the edges of $G$ with one endpoint in $Y$
and one endpoint outside $Y$, then $4 |E(H)| \le \sigma_G(H)^2$. -/
theorem Subgraph.IsStrongClique.four_mul_ncard_edgeSet_le_oreDegree_sq_of_isIndepSet
    {V : Type*} [Finite V] {G : SimpleGraph V} {H : G.Subgraph} (hH : H.IsStrongClique)
    {Y : Set V} (hIndep : G.IsIndepSet Y)
    (hAdj : ∀ u v, H.Adj u v ↔ ((u ∉ Y ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∉ Y)) ∧ G.Adj u v) :
    4 * H.edgeSet.ncard ≤ H.oreDegree ^ 2 := by
  classical
  cases nonempty_fintype V
  by_cases hempty : H.edgeSet = ∅
  · simp [hempty]
  obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  let X : Finset V := Finset.univ.filter (· ∉ Y)
  let YF : Finset V := Finset.univ.filter (· ∈ Y)
  let nh (u : V) : Finset V := Finset.univ.filter (H.Adj u ·)
  have hX_ne : X.Nonempty := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := Subgraph.mem_edgeSet.mp he₀
      rcases (hAdj a b).mp hab with ⟨⟨ha, _⟩ | ⟨_, hb⟩, _⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  obtain ⟨x₀, hx₀X, hx₀_max⟩ := Finset.exists_max_image X (fun x ↦ (nh x).card) hX_ne
  have hx₀_notY : x₀ ∉ Y := (Finset.mem_filter.mp hx₀X).2
  let d : ℕ := (nh x₀).card
  have hd_pos : 1 ≤ d := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := Subgraph.mem_edgeSet.mp he₀
      rcases (hAdj a b).mp hab with ⟨⟨ha, _⟩ | ⟨_, hb⟩, _⟩
      · have haX : a ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        have hb_nh : b ∈ nh a := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
        exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨b, hb_nh⟩)).trans (hx₀_max a haX)
      · have hbX : b ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
        have ha_nh : a ∈ nh b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.symm⟩
        exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, ha_nh⟩)).trans (hx₀_max b hbX)
  have hnh_x₀ : nh x₀ = G.neighborFinset x₀ ∩ YF := by
    ext z
    simp only [nh, YF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      G.mem_neighborFinset, hAdj]
    refine ⟨fun ⟨h, hG⟩ ↦ ⟨hG, ?_⟩, fun ⟨hG, hzY⟩ ↦ ⟨Or.inl ⟨hx₀_notY, hzY⟩, hG⟩⟩
    rcases h with ⟨_, hzY⟩ | ⟨hxY, _⟩
    · exact hzY
    · exact False.elim (hx₀_notY hxY)
  have hdeg_x₀ : (G.neighborFinset x₀ ∩ X).card + d = G.degree x₀ := by
    have hdisj : Disjoint (G.neighborFinset x₀ ∩ X) (G.neighborFinset x₀ ∩ YF) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hz₁).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hz₂).2).2
    have hunion : (G.neighborFinset x₀ ∩ X) ∪ (G.neighborFinset x₀ ∩ YF) =
        G.neighborFinset x₀ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, X, YF, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hz : z ∈ Y <;> simp [hz]
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← hnh_x₀, G.card_neighborFinset_eq_degree] at hcard
    exact hcard
  have hnh_y_eq : ∀ y ∈ Y, nh y = G.neighborFinset y := by
    intro y hyY
    ext z
    simp only [nh, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset, hAdj]
    refine ⟨fun h ↦ h.2, fun hG ↦ ⟨Or.inr ⟨hyY, fun hzY ↦ ?_⟩, hG⟩⟩
    exact hIndep hyY hzY (G.ne_of_adj hG) hG
  have hforced : ∀ {x' y' : V}, x' ∉ Y → y' ∈ Y → H.Adj x' y' → y' ∉ nh x₀ →
      x' ∈ G.neighborFinset x₀ ∩ X := by
    intro x' y' hx'Y hy'Y hxy' hy'_not
    by_contra hx'_not
    have hx'X : x' ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ x', hx'Y⟩
    have hnot_adj : ¬ G.Adj x₀ x' := fun hadj ↦
      hx'_not (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₀ x').mpr hadj, hx'X⟩)
    have hne_x : x₀ ≠ x' := by
      rintro rfl
      exact hy'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ y', hxy'⟩)
    have hsub_nh : nh x₀ ⊆ nh x' := by
      intro y hy
      have hxy : H.Adj x₀ y := (Finset.mem_filter.mp hy).2
      have hyY : y ∈ Y := by
        rw [hnh_x₀] at hy
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
      have hy_ne_y' : y ≠ y' := fun h ↦ hy'_not (h ▸ hy)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
      rcases hH.eq_or_adj_of_adj hxy hxy' with h | h | h | h | h | h | h | h
      · exact False.elim (hne_x h)
      · exact False.elim (hx₀_notY (h ▸ hy'Y))
      · exact False.elim (hx'Y (h ▸ hyY))
      · exact False.elim (hy_ne_y' h)
      · exact False.elim (hnot_adj h)
      · exfalso
        have hy'_mem : y' ∈ G.neighborFinset x₀ ∩ YF :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₀ y').mpr h,
            Finset.mem_filter.mpr ⟨Finset.mem_univ y', hy'Y⟩⟩
        rw [← hnh_x₀] at hy'_mem
        exact hy'_not hy'_mem
      · exact (hAdj x' y).mpr ⟨Or.inl ⟨hx'Y, hyY⟩, h.symm⟩
      · exact False.elim (hIndep hyY hy'Y hy_ne_y' h)
    have hy'_mem' : y' ∈ nh x' := Finset.mem_filter.mpr ⟨Finset.mem_univ y', hxy'⟩
    have hins : insert y' (nh x₀) ⊆ nh x' := Finset.insert_subset hy'_mem' hsub_nh
    have hgt : d + 1 ≤ (nh x').card := by
      calc
        d + 1 = (insert y' (nh x₀)).card := (Finset.card_insert_of_notMem hy'_not).symm
        _ ≤ (nh x').card := Finset.card_le_card hins
    have hle : (nh x').card ≤ d := hx₀_max x' hx'X
    omega
  let E₁ : Finset (Sym2 V) :=
    (nh x₀).biUnion fun y ↦ (nh y).image fun x' ↦ s(x', y)
  let E₂ : Finset (Sym2 V) :=
    (G.neighborFinset x₀ ∩ X).biUnion fun x' ↦ (nh x').image fun y' ↦ s(x', y')
  have hfin_e : H.edgeSet.Finite := Set.toFinite H.edgeSet
  have hcov : hfin_e.toFinset ⊆ E₁ ∪ E₂ := by
    intro e he
    have heH : e ∈ H.edgeSet := (Set.Finite.mem_toFinset hfin_e).mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := Subgraph.mem_edgeSet.mp heH
      rcases (hAdj a b).mp hab with ⟨⟨haY, hbY⟩ | ⟨haY, hbY⟩, _⟩
      · by_cases hb_nh : b ∈ nh x₀
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hb_nh,
            Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.symm⟩, rfl⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨a, hforced haY hbY hab hb_nh,
              Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩, rfl⟩⟩)
      · by_cases ha_nh : a ∈ nh x₀
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, ha_nh,
            Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩,
              Sym2.eq_swap⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨b, hforced hbY haY hab.symm ha_nh,
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.symm⟩,
                Sym2.eq_swap⟩⟩)
  have hE₁_card : E₁.card ≤ ∑ y ∈ nh x₀, G.degree y := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y hy ↦ ?_)
    have hyY : y ∈ Y := by
      rw [hnh_x₀] at hy
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    exact Finset.card_image_le.trans (by rw [hnh_y_eq y hyY, G.card_neighborFinset_eq_degree])
  have hE₂_card : E₂.card ≤ (G.neighborFinset x₀ ∩ X).card * d := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ x' ∈ G.neighborFinset x₀ ∩ X, ((nh x').image fun y' ↦ s(x', y')).card ≤
          ∑ x' ∈ G.neighborFinset x₀ ∩ X, (nh x').card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ (G.neighborFinset x₀ ∩ X).card * d := by
        simpa using Finset.sum_le_card_nsmul (G.neighborFinset x₀ ∩ X) (fun x' ↦ (nh x').card) d
          fun x' hx' ↦ hx₀_max x' (Finset.mem_inter.mp hx').2
  have hm_add : H.edgeSet.ncard + d * d ≤ d * H.oreDegree := by
    have hm_le : H.edgeSet.ncard ≤
        (∑ y ∈ nh x₀, G.degree y) + (G.neighborFinset x₀ ∩ X).card * d := by
      rw [Set.ncard_eq_toFinset_card H.edgeSet hfin_e]
      exact ((Finset.card_le_card hcov).trans (Finset.card_union_le E₁ E₂)).trans
        (add_le_add hE₁_card hE₂_card)
    have hsum_ore : (∑ y ∈ nh x₀, G.degree y) + (G.neighborFinset x₀ ∩ X).card * d + d * d =
        ∑ y ∈ nh x₀, (G.degree x₀ + G.degree y) := by
      have hc1 : (G.neighborFinset x₀ ∩ X).card * d =
          ∑ _y ∈ nh x₀, (G.neighborFinset x₀ ∩ X).card := by
        simp [d, mul_comm]
      have hc2 : d * d = ∑ _y ∈ nh x₀, d := by
        simp [d]
      rw [hc1, hc2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hx0 := hdeg_x₀
      omega
    have hore_bound : ∑ y ∈ nh x₀, (G.degree x₀ + G.degree y) ≤ d * H.oreDegree := by
      calc
        ∑ y ∈ nh x₀, (G.degree x₀ + G.degree y) ≤ ∑ _y ∈ nh x₀, H.oreDegree :=
          Finset.sum_le_sum fun y hy ↦ H.degree_add_degree_le_oreDegree (Finset.mem_filter.mp hy).2
        _ = d * H.oreDegree := by simp [d]
    omega
  have hm_int : (4 : ℤ) * (H.edgeSet.ncard : ℤ) ≤ (H.oreDegree : ℤ) ^ 2 := by
    have hcast : (H.edgeSet.ncard : ℤ) + (d : ℤ) * (d : ℤ) ≤ (d : ℤ) * (H.oreDegree : ℤ) := by
      exact_mod_cast hm_add
    nlinarith [sq_nonneg ((H.oreDegree : ℤ) - 2 * (d : ℤ))]
  exact_mod_cast hm_int

end IndepBipartite

/-! ### 2. Real Quadratic Minimax Bound and Faron–Postle Neighborhood Decomposition -/

section FaronPostleEngine

private lemma faron_postle_quadratic_bound {m σ dx dy β : ℝ}
    (hσ : 0 ≤ σ) (hdy : 0 ≤ dy) (_hdy_dx : dy ≤ dx) (hsum : dx + dy ≤ σ)
    (hβ_lo : (1 / 4 : ℝ) ≤ β) (hβ_hi : β ≤ 1 / 3)
    (h1 : m ≤ dx * (σ - dx + dy))
    (h2 : 2 * m ≤ β * (σ - dx) ^ 2 + β * (σ - dy) ^ 2 + dx * (σ - dx + dy)) :
    m ≤ ((1 + β) / 4) * σ ^ 2 := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hdx0 : dx ≤ 0 := by linarith
    have hdy0 : dy = 0 := by linarith
    have hdx_nn : 0 ≤ dx := by linarith
    have hdx_eq : dx = 0 := by linarith
    subst hdx_eq hdy0
    linarith
  by_cases hcase1 : (σ + dy) ^ 2 ≤ (1 + β) * σ ^ 2
  · have hsq : 4 * (dx * (σ - dx + dy)) + (2 * dx - (σ + dy)) ^ 2 = (σ + dy) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * dx - (σ + dy))]
  · push Not at hcase1
    suffices hQ : β * (σ - dx) ^ 2 + β * (σ - dy) ^ 2 + dx * (σ - dx + dy) ≤
        ((1 + β) / 2) * σ ^ 2 by linarith
    by_cases hsub2b : σ ≤ (3 - 2 * β) * dy
    · have hid : ((1 + β) / 2) * σ ^ 2 -
          (β * (σ - dx) ^ 2 + β * (σ - dy) ^ 2 + dx * (σ - dx + dy)) =
          2 * (1 - β) * (dy - σ / 2) ^ 2 +
            (σ - dx - dy) * ((3 - 2 * β) * dy - σ) +
            (1 - β) * (σ - dx - dy) ^ 2 := by ring
      have hterm1 : 0 ≤ 2 * (1 - β) * (dy - σ / 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hterm2 : 0 ≤ (σ - dx - dy) * ((3 - 2 * β) * dy - σ) :=
        mul_nonneg (by linarith) (by linarith)
      have hterm3 : 0 ≤ (1 - β) * (σ - dx - dy) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    · push Not at hsub2b
      -- Rational lower bound `(4 / 9) * β * σ ≤ dy` from `(1 + β) * σ ^ 2 < (σ + dy) ^ 2`
      have hdy_lo : (4 / 9 : ℝ) * β * σ ≤ dy := by
        by_contra! hlt
        have hpos_lhs : 0 ≤ σ + dy := by linarith
        have hlt_sum : σ + dy < (1 + (4 / 9 : ℝ) * β) * σ := by linarith
        have hsq_lt : (σ + dy) ^ 2 < ((1 + (4 / 9 : ℝ) * β) * σ) ^ 2 :=
          sq_lt_sq' (by linarith) hlt_sum
        have hpoly : ((1 + (4 / 9 : ℝ) * β) * σ) ^ 2 ≤ (1 + β) * σ ^ 2 := by
          have hdiff : (1 + β) * σ ^ 2 - ((1 + (4 / 9 : ℝ) * β) * σ) ^ 2 =
              σ ^ 2 * β * ((11 / 243 : ℝ) + (16 / 81 : ℝ) * (1 / 3 - β)) := by ring
          have hnn : 0 ≤ σ ^ 2 * β * ((11 / 243 : ℝ) + (16 / 81 : ℝ) * (1 / 3 - β)) :=
            mul_nonneg (mul_nonneg (sq_nonneg σ) (by linarith)) (by linarith)
          linarith
        linarith
      let P : ℝ → ℝ := fun y ↦
        ((1 - 2 * β) * σ + y) ^ 2 + 4 * (1 - β) * β * ((σ - y) ^ 2 + σ ^ 2)
      have hcomp_sq : 4 * (1 - β) *
            (β * (σ - dx) ^ 2 + β * (σ - dy) ^ 2 + dx * (σ - dx + dy)) +
            (2 * (1 - β) * dx - ((1 - 2 * β) * σ + dy)) ^ 2 = P dy := by
        dsimp only [P]
        ring
      have hP_le : P dy ≤ 2 * (1 - β ^ 2) * σ ^ 2 := by
        let y_lo : ℝ := (4 / 9 : ℝ) * β * σ
        let y_hi : ℝ := σ / (3 - 2 * β)
        have hdenom : 0 < 3 - 2 * β := by linarith
        have hy_hi : dy ≤ y_hi := by
          dsimp only [y_hi]
          rw [le_div_iff₀ hdenom]
          linarith
        have hy_lo : y_lo ≤ dy := hdy_lo
        have hspan : 0 < y_hi - y_lo := by
          dsimp only [y_hi, y_lo]
          rw [sub_pos, lt_div_iff₀ hdenom]
          nlinarith
        have hP_lo : P y_lo ≤ 2 * (1 - β ^ 2) * σ ^ 2 := by
          let u : ℝ := 1 / 3 - β
          have hu : 0 ≤ u := by dsimp only [u]; linarith
          have hid : 2 * (1 - β ^ 2) * σ ^ 2 - P y_lo =
              (σ ^ 2 / 81) * ((79 / 81 : ℝ) + (3200 / 27 : ℝ) * u +
                (806 / 3 : ℝ) * u ^ 2 + (800 / 3 : ℝ) * u ^ 3 + 64 * u ^ 4) := by
            dsimp only [P, y_lo, u]
            ring
          have hnn : 0 ≤ (σ ^ 2 / 81) * ((79 / 81 : ℝ) + (3200 / 27 : ℝ) * u +
              (806 / 3 : ℝ) * u ^ 2 + (800 / 3 : ℝ) * u ^ 3 + 64 * u ^ 4) := by positivity
          linarith
        have hP_hi : P y_hi ≤ 2 * (1 - β ^ 2) * σ ^ 2 := by
          have hne : 3 - 2 * β ≠ 0 := ne_of_gt hdenom
          have hid : (3 - 2 * β) ^ 2 * (2 * (1 - β ^ 2) * σ ^ 2 - P y_hi) =
              2 * σ ^ 2 * (1 - 3 * β + 2 * β ^ 2) ^ 2 := by
            dsimp only [P, y_hi]
            field_simp [hne]
            ring
          have hnn : 0 ≤ (3 - 2 * β) ^ 2 * (2 * (1 - β ^ 2) * σ ^ 2 - P y_hi) := by
            rw [hid]
            positivity
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos hdenom))
        have hconv : (y_hi - y_lo) * P dy +
            (1 + 4 * (1 - β) * β) * (dy - y_lo) * (y_hi - dy) * (y_hi - y_lo) =
            (y_hi - dy) * P y_lo + (dy - y_lo) * P y_hi := by
          dsimp only [P]
          ring
        have hc2_nn : 0 ≤ (1 + 4 * (1 - β) * β) * (dy - y_lo) * (y_hi - dy) * (y_hi - y_lo) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by linarith))
            hspan.le
        have hrhs : (y_hi - dy) * P y_lo + (dy - y_lo) * P y_hi ≤
            (y_hi - y_lo) * (2 * (1 - β ^ 2) * σ ^ 2) := by
          have h1' : (y_hi - dy) * P y_lo ≤ (y_hi - dy) * (2 * (1 - β ^ 2) * σ ^ 2) :=
            mul_le_mul_of_nonneg_left hP_lo (by linarith)
          have h2' : (dy - y_lo) * P y_hi ≤ (dy - y_lo) * (2 * (1 - β ^ 2) * σ ^ 2) :=
            mul_le_mul_of_nonneg_left hP_hi (by linarith)
          linarith
        have hmul_le : (y_hi - y_lo) * P dy ≤ (y_hi - y_lo) * (2 * (1 - β ^ 2) * σ ^ 2) := by
          linarith
        exact le_of_mul_le_mul_left hmul_le hspan
      have h4_le : 4 * (1 - β) *
          (β * (σ - dx) ^ 2 + β * (σ - dy) ^ 2 + dx * (σ - dx + dy)) ≤
          4 * (1 - β) * (((1 + β) / 2) * σ ^ 2) := by
        have htarget : 2 * (1 - β ^ 2) * σ ^ 2 = 4 * (1 - β) * (((1 + β) / 2) * σ ^ 2) := by
          ring
        nlinarith [sq_nonneg (2 * (1 - β) * dx - ((1 - 2 * β) * σ + dy))]
      exact le_of_mul_le_mul_left h4_le (by linarith)

private def bipartiteCutSubgraph {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : G.Subgraph) (A₀ BF : Finset V) :
    G.Subgraph where
  verts := {v | v ∈ A₀ ∪ BF}
  Adj u v := (u ∈ A₀ ∧ v ∈ BF ∧ H.Adj u v) ∨ (u ∈ BF ∧ v ∈ A₀ ∧ H.Adj u v)
  adj_sub := by
    rintro u v (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact H.adj_sub h
  edge_vert := by
    rintro u v (⟨hu, _, _⟩ | ⟨hu, _, _⟩)
    · exact Finset.mem_union_left BF hu
    · exact Finset.mem_union_right A₀ hu
  symm := ⟨by
    rintro u v (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
    · exact Or.inr ⟨hv, hu, h.symm⟩
    · exact Or.inl ⟨hv, hu, h.symm⟩⟩

private lemma bipartiteCutSubgraph_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : G.Subgraph)
    (A₀ BF : Finset V) (hA₀ : ∀ v ∈ A₀, v ∈ H.verts) (hBF : ∀ v ∈ BF, v ∈ H.verts) :
    bipartiteCutSubgraph H A₀ BF ≤ H := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hA₀ v h
    · exact hBF v h
  · rintro u v (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h

private lemma bipartiteCutSubgraph_isBipartite {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : G.Subgraph)
    (A₀ BF : Finset V) (hdisj : Disjoint A₀ BF) :
    (bipartiteCutSubgraph H A₀ BF).coe.IsBipartite := by
  refine ⟨fun u ↦ if u.1 ∈ A₀ then (0 : Fin 2) else 1, ?_⟩
  rintro ⟨u, _⟩ ⟨v, _⟩ huv
  change (u ∈ A₀ ∧ v ∈ BF ∧ H.Adj u v) ∨ (u ∈ BF ∧ v ∈ A₀ ∧ H.Adj u v) at huv
  rcases huv with ⟨huA, hvB, _⟩ | ⟨huB, hvA, _⟩
  · have hv_notA : v ∉ A₀ := Finset.disjoint_right.mp hdisj hvB
    simp [huA, hv_notA]
  · have hu_notA : u ∉ A₀ := Finset.disjoint_right.mp hdisj huB
    simp [hu_notA, hvA]

private lemma bipartiteCutSubgraph_ncard_lt {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (H : G.Subgraph)
    (A₀ BF : Finset V) (hA₀ : ∀ v ∈ A₀, v ∈ H.verts) (hBF : ∀ v ∈ BF, v ∈ H.verts)
    {x₀ y₀ : V} (hxy₀ : H.Adj x₀ y₀) (hx₀_not : x₀ ∉ A₀ ∪ BF) :
    (bipartiteCutSubgraph H A₀ BF).edgeSet.ncard < H.edgeSet.ncard := by
  let H₀ := bipartiteCutSubgraph H A₀ BF
  have hle := bipartiteCutSubgraph_le H A₀ BF hA₀ hBF
  refine Set.ncard_lt_ncard ⟨Subgraph.edgeSet_mono hle, ?_⟩ (Set.toFinite H.edgeSet)
  intro hsub
  have he_mem : s(x₀, y₀) ∈ H₀.edgeSet := hsub (Subgraph.mem_edgeSet.mpr hxy₀)
  have hadj₀ : H₀.Adj x₀ y₀ := Subgraph.mem_edgeSet.mp he_mem
  exact hx₀_not (H₀.edge_vert hadj₀)

private lemma bipartiteCutSubgraph_ncard_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (H : G.Subgraph) [DecidableRel H.Adj]
    (A₀ BF : Finset V) (hdisj : Disjoint A₀ BF) :
    (bipartiteCutSubgraph H A₀ BF).edgeSet.ncard =
      ∑ b ∈ BF, ((Finset.univ.filter (H.Adj b ·)) ∩ A₀).card := by
  let H₀ := bipartiteCutSubgraph H A₀ BF
  have hfin : H₀.edgeSet.Finite := Set.toFinite H₀.edgeSet
  rw [Set.ncard_eq_toFinset_card H₀.edgeSet hfin]
  have hbij : hfin.toFinset =
      BF.biUnion (fun b ↦ ((Finset.univ.filter (H.Adj b ·)) ∩ A₀).image fun a ↦ s(a, b)) := by
    ext e
    rw [Set.Finite.mem_toFinset, Finset.mem_biUnion]
    induction e using Sym2.ind with
    | _ u v =>
      rw [Subgraph.mem_edgeSet]
      change ((u ∈ A₀ ∧ v ∈ BF ∧ H.Adj u v) ∨ (u ∈ BF ∧ v ∈ A₀ ∧ H.Adj u v)) ↔ _
      constructor
      · rintro (⟨huA, hvB, huv⟩ | ⟨huB, hvA, huv⟩)
        · exact ⟨v, hvB, Finset.mem_image.mpr
            ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.symm⟩, huA⟩,
              rfl⟩⟩
        · exact ⟨u, huB, Finset.mem_image.mpr
            ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩, hvA⟩,
              Sym2.eq_swap⟩⟩
      · rintro ⟨b, hbB, himg⟩
        rcases Finset.mem_image.mp himg with ⟨a, ha_int, heq⟩
        have hba : H.Adj b a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_int).1).2
        have haA : a ∈ A₀ := (Finset.mem_inter.mp ha_int).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨haA, hbB, hba.symm⟩
        · exact Or.inr ⟨hbB, haA, hba⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b hbB ↦ ?_
    refine Finset.card_image_of_injOn ?_
    intro a₁ ha₁ a₂ _ h
    have ha₁A : a₁ ∈ A₀ := (Finset.mem_inter.mp ha₁).2
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨hab, _⟩
    · exact h1
    · exact False.elim (Finset.disjoint_left.mp hdisj ha₁A (hab ▸ hbB))
  · intro b₁ _ b₂ hb₂ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨a₂, _, heq⟩
    have ha₁A : a₁ ∈ A₀ := (Finset.mem_inter.mp ha₁).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hbb⟩ | ⟨_, hba⟩
    · exact hne hbb.symm
    · exact False.elim (Finset.disjoint_left.mp hdisj (hba.symm ▸ ha₁A) hb₂)

private lemma bipartiteCutSubgraph_oreDegree_add_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : G.Subgraph} [DecidableRel H.Adj]
    (hH : H.IsStrongClique) (A₀ BF : Finset V)
    (hA₀ : ∀ v ∈ A₀, v ∈ H.verts) (hBF : ∀ v ∈ BF, v ∈ H.verts)
    {y₀ : V} (hy₀_disj : ∀ w ∈ A₀ ∪ BF, w ≠ y₀ ∧ ¬ G.Adj y₀ w)
    (hy₀_ore : (Finset.univ.filter (H.Adj y₀ ·)).card ≤ H.oreDegree) :
    (bipartiteCutSubgraph H A₀ BF).toInducedSubgraph.oreDegree +
        (Finset.univ.filter (H.Adj y₀ ·)).card ≤ H.oreDegree := by
  have : DecidableRel G.Adj := Classical.decRel _
  let H₀ := bipartiteCutSubgraph H A₀ BF
  let nhy := Finset.univ.filter (H.Adj y₀ ·)
  suffices hle : H₀.toInducedSubgraph.oreDegree ≤ H.oreDegree - nhy.card by
    change H₀.toInducedSubgraph.oreDegree + nhy.card ≤ H.oreDegree
    have hy₀_ore' : nhy.card ≤ H.oreDegree := hy₀_ore
    omega
  rw [Subgraph.oreDegree_le_iff]
  intro u v huv
  have huv₀ : H₀.Adj u.1 v.1 := (H₀.toInducedSubgraph_adj u v).mp huv
  have huvH : H.Adj u.1 v.1 := (bipartiteCutSubgraph_le H A₀ BF hA₀ hBF).2 huv₀
  have hu_mem : u.1 ∈ A₀ ∪ BF := u.2
  have hv_mem : v.1 ∈ A₀ ∪ BF := v.2
  have hcard_ind : ∀ z : H₀.verts,
      Nat.card ((G.induce H₀.verts).neighborSet z) =
        (G.neighborFinset z.1 ∩ (A₀ ∪ BF)).card := by
    intro z
    have heq : Nat.card ((G.induce H₀.verts).neighborSet z) =
        Nat.card (G.neighborFinset z.1 ∩ (A₀ ∪ BF) : Finset V) :=
      Nat.card_congr
        { toFun := fun w ↦ ⟨w.1.1,
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z.1 w.1.1).mpr w.2, w.1.2⟩⟩
          invFun := fun w ↦ ⟨⟨w.1, (Finset.mem_inter.mp w.2).2⟩,
            (G.mem_neighborFinset z.1 w.1).mp (Finset.mem_inter.mp w.2).1⟩
          left_inv := fun w ↦ by ext; rfl
          right_inv := fun w ↦ by ext; rfl }
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hnhy_sub : nhy ⊆
      (G.neighborFinset u.1 \ (A₀ ∪ BF)) ∪ (G.neighborFinset v.1 \ (A₀ ∪ BF)) := by
    intro z hz
    have hyz : H.Adj y₀ z := (Finset.mem_filter.mp hz).2
    have hyzG : G.Adj y₀ z := H.adj_sub hyz
    have hz_not : z ∉ A₀ ∪ BF := fun hzU ↦ (hy₀_disj z hzU).2 hyzG
    rcases hy₀_disj u.1 hu_mem with ⟨hu_ne_y, hnot_yu⟩
    rcases hy₀_disj v.1 hv_mem with ⟨hv_ne_y, hnot_yv⟩
    rcases hH.eq_or_adj_of_adj hyz huvH with h | h | h | h | h | h | h | h
    · exact False.elim (hu_ne_y h.symm)
    · exact False.elim (hv_ne_y h.symm)
    · exact False.elim (hz_not (h ▸ hu_mem))
    · exact False.elim (hz_not (h ▸ hv_mem))
    · exact False.elim (hnot_yu h)
    · exact False.elim (hnot_yv h)
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u.1 z).mpr h.symm, hz_not⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v.1 z).mpr h.symm, hz_not⟩)
  have hnhy_le : nhy.card ≤
      (G.neighborFinset u.1 \ (A₀ ∪ BF)).card + (G.neighborFinset v.1 \ (A₀ ∪ BF)).card :=
    (Finset.card_le_card hnhy_sub).trans (Finset.card_union_le _ _)
  have hdu : (G.neighborFinset u.1 ∩ (A₀ ∪ BF)).card +
      (G.neighborFinset u.1 \ (A₀ ∪ BF)).card = G.degree u.1 := by
    rw [Finset.card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree]
  have hdv : (G.neighborFinset v.1 ∩ (A₀ ∪ BF)).card +
      (G.neighborFinset v.1 \ (A₀ ∪ BF)).card = G.degree v.1 := by
    rw [Finset.card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree]
  have hore_uv : G.degree u.1 + G.degree v.1 ≤ H.oreDegree :=
    H.degree_add_degree_le_oreDegree huvH
  have hcu := hcard_ind u
  have hcv := hcard_ind v
  have hy₀_ore' : nhy.card ≤ H.oreDegree := hy₀_ore
  omega

private lemma two_mul_ncard_edgeSet_eq_sum_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} (H : G.Subgraph) [DecidablePred (· ∈ H.verts)] [DecidableRel H.Adj] :
    2 * H.edgeSet.ncard =
      ∑ u ∈ Finset.univ.filter (· ∈ H.verts), (Finset.univ.filter (H.Adj u ·)).card := by
  have : DecidableEq V := Classical.decEq V
  let VH := Finset.univ.filter (· ∈ H.verts)
  let ordH := (VH ×ˢ VH).filter fun p ↦ H.Adj p.1 p.2
  have hfin : H.edgeSet.Finite := Set.toFinite H.edgeSet
  rw [Set.ncard_eq_toFinset_card H.edgeSet hfin]
  have hord_sum : ordH.card = ∑ u ∈ VH, (Finset.univ.filter (H.Adj u ·)).card := by
    have hbij : ordH = VH.biUnion
        (fun u ↦ (Finset.univ.filter (H.Adj u ·)).image fun v ↦ (u, v)) := by
      ext ⟨u, v⟩
      simp only [ordH, VH, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image]
      refine ⟨fun ⟨⟨hu, _⟩, huv⟩ ↦ ⟨u, hu, v, huv, rfl⟩, ?_⟩
      rintro ⟨u', hu', v', huv', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨hu', H.edge_vert huv'.symm⟩, huv'⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦ ?_
      exact (Prod.mk.inj h).2
    · intro u₁ _ u₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hord_sum]
  have hbij_edges : ordH =
      hfin.toFinset.biUnion (fun e ↦ ordH.filter fun p ↦ s(p.1, p.2) = e) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun hp ↦ ⟨s(u, v), Subgraph.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2, hp, rfl⟩,
      fun ⟨_, _, hp, _⟩ ↦ hp⟩
  rw [hbij_edges, Finset.card_biUnion]
  · calc
      2 * hfin.toFinset.card = ∑ _e ∈ hfin.toFinset, 2 := by simp [mul_comm]
      _ = ∑ e ∈ hfin.toFinset, (ordH.filter fun p ↦ s(p.1, p.2) = e).card := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heH : e ∈ H.edgeSet := (Set.Finite.mem_toFinset hfin).mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := Subgraph.mem_edgeSet.mp heH
          have hne : (a, b) ≠ (b, a) := fun h ↦ G.ne_of_adj (H.adj_sub hab) (Prod.mk.inj h).1
          have hpair : ordH.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext ⟨u, v⟩
            simp only [ordH, VH, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            refine ⟨fun ⟨_, heq⟩ ↦ heq, ?_⟩
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨H.edge_vert hab, H.edge_vert hab.symm⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨H.edge_vert hab.symm, H.edge_vert hab⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hpair, Finset.card_pair hne]
  · intro e₁ _ e₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

private lemma exists_bipartite_cuts_of_isStrongClique {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {H : G.Subgraph}
    (hH : H.IsStrongClique) (hne : H.edgeSet.Nonempty) :
    ∃ (dx dy : ℕ) (Ax Ay BF : Finset V) (_ : ∀ v ∈ Ax, v ∈ H.verts)
      (_ : ∀ v ∈ Ay, v ∈ H.verts) (_ : ∀ v ∈ BF, v ∈ H.verts),
      let H₁ := bipartiteCutSubgraph H Ax BF
      let H₂ := bipartiteCutSubgraph H Ay BF
      dy ≤ dx ∧ dx + dy ≤ H.oreDegree ∧
      Disjoint Ax BF ∧ Disjoint Ay BF ∧
      (∀ b₁ ∈ BF, ∀ b₂ ∈ BF, ¬ H.Adj b₁ b₂) ∧
      H.edgeSet.ncard ≤ dx * (H.oreDegree + dy - dx) ∧
      2 * H.edgeSet.ncard ≤ H₁.edgeSet.ncard + H₂.edgeSet.ncard + dx * (H.oreDegree + dy - dx) ∧
      H₁ ≤ H ∧ H₁.coe.IsBipartite ∧ H₁.edgeSet.ncard < H.edgeSet.ncard ∧
      H₁.toInducedSubgraph.oreDegree + dy ≤ H.oreDegree ∧
      H₂ ≤ H ∧ H₂.coe.IsBipartite ∧ H₂.edgeSet.ncard < H.edgeSet.ncard ∧
      H₂.toInducedSubgraph.oreDegree + dx ≤ H.oreDegree := by
  cases nonempty_fintype V
  have : DecidableRel G.Adj := Classical.decRel _
  have : DecidablePred (· ∈ H.verts) := Classical.decPred _
  have : DecidableRel H.Adj := Classical.decRel _
  let VH : Finset V := Finset.univ.filter (· ∈ H.verts)
  let nh (u : V) : Finset V := Finset.univ.filter (H.Adj u ·)
  obtain ⟨e₀, he₀⟩ := hne
  have hVH_ne : VH.Nonempty := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      exact ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, H.edge_vert (Subgraph.mem_edgeSet.mp he₀)⟩⟩
  obtain ⟨x, hxVH, hx_max⟩ := Finset.exists_max_image VH (fun u ↦ (nh u).card) hVH_ne
  let dx : ℕ := (nh x).card
  have hnhx_ne : (nh x).Nonempty := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := Subgraph.mem_edgeSet.mp he₀
      have haVH : a ∈ VH := Finset.mem_filter.mpr ⟨Finset.mem_univ a, H.edge_vert hab⟩
      have hb_nha : b ∈ nh a := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
      exact Finset.card_pos.mp
        ((Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨b, hb_nha⟩)).trans (hx_max a haVH))
  obtain ⟨y, hy_nhx, hy_max⟩ := Finset.exists_max_image (nh x) (fun z ↦ (nh z).card) hnhx_ne
  let dy : ℕ := (nh y).card
  have hxy : H.Adj x y := (Finset.mem_filter.mp hy_nhx).2
  have hxyG : G.Adj x y := H.adj_sub hxy
  have hyVH : y ∈ VH := Finset.mem_filter.mpr ⟨Finset.mem_univ y, H.edge_vert hxy.symm⟩
  have hdy_dx : dy ≤ dx := hx_max y hyVH
  have hnh_le_deg : ∀ u : V, (nh u).card ≤ G.degree u := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun z hz ↦
      (G.mem_neighborFinset u z).mpr (H.adj_sub (Finset.mem_filter.mp hz).2)
  have hore_xy : G.degree x + G.degree y ≤ H.oreDegree := H.degree_add_degree_le_oreDegree hxy
  have hdx_dy_ore : dx + dy ≤ H.oreDegree :=
    (add_le_add (hnh_le_deg x) (hnh_le_deg y)).trans hore_xy
  let S : Finset V := (G.neighborFinset x ∪ G.neighborFinset y) ∩ VH
  let BF : Finset V := VH \ (G.neighborFinset x ∪ G.neighborFinset y)
  let Ax : Finset V := (G.neighborFinset x \ insert y (G.neighborFinset y)) ∩ VH
  let Ay : Finset V := (G.neighborFinset y \ insert x (G.neighborFinset x)) ∩ VH
  let Axy : Finset V := (G.neighborFinset x ∩ G.neighborFinset y) ∩ VH
  have hAx_V : ∀ v ∈ Ax, v ∈ H.verts := fun v hv ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  have hAy_V : ∀ v ∈ Ay, v ∈ H.verts := fun v hv ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  have hBF_V : ∀ v ∈ BF, v ∈ H.verts := fun v hv ↦
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  have hdisj_Ax_BF : Disjoint Ax BF := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_union_left _
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvA).1).1)
  have hdisj_Ay_BF : Disjoint Ay BF := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_union_right _
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvA).1).1)
  have hdisj_Ax_Ay : Disjoint Ax Ay := by
    rw [Finset.disjoint_left]
    intro v hvx hvy
    have hx_mem : v ∈ G.neighborFinset x := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvx).1).1
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvy).1).2 (Finset.mem_insert_of_mem hx_mem)
  have hBF_indep : ∀ b₁ ∈ BF, ∀ b₂ ∈ BF, ¬ H.Adj b₁ b₂ := by
    intro b₁ hb₁ b₂ hb₂ hb_adj
    have hb₁_out := (Finset.mem_sdiff.mp hb₁).2
    have hb₂_out := (Finset.mem_sdiff.mp hb₂).2
    have hx_in : x ∈ G.neighborFinset x ∪ G.neighborFinset y :=
      Finset.mem_union_right _ ((G.mem_neighborFinset y x).mpr hxyG.symm)
    have hy_in : y ∈ G.neighborFinset x ∪ G.neighborFinset y :=
      Finset.mem_union_left _ ((G.mem_neighborFinset x y).mpr hxyG)
    rcases hH.eq_or_adj_of_adj hxy hb_adj with h | h | h | h | h | h | h | h
    · exact hb₁_out (h ▸ hx_in)
    · exact hb₂_out (h ▸ hx_in)
    · exact hb₁_out (h ▸ hy_in)
    · exact hb₂_out (h ▸ hy_in)
    · exact hb₁_out (Finset.mem_union_left _ ((G.mem_neighborFinset x b₁).mpr h))
    · exact hb₂_out (Finset.mem_union_left _ ((G.mem_neighborFinset x b₂).mpr h))
    · exact hb₁_out (Finset.mem_union_right _ ((G.mem_neighborFinset y b₁).mpr h))
    · exact hb₂_out (Finset.mem_union_right _ ((G.mem_neighborFinset y b₂).mpr h))
  have hBF_nh_sub : ∀ b ∈ BF, nh b ⊆ Ax ∪ Ay ∪ Axy := by
    intro b hb w hw
    have hbw : H.Adj b w := (Finset.mem_filter.mp hw).2
    have hbwG : G.Adj b w := H.adj_sub hbw
    have hwVH : w ∈ VH := Finset.mem_filter.mpr ⟨Finset.mem_univ w, H.edge_vert hbw.symm⟩
    have hb_out := (Finset.mem_sdiff.mp hb).2
    have hw_in : w ∈ G.neighborFinset x ∪ G.neighborFinset y := by
      by_contra hw_out
      exact hBF_indep b hb w (Finset.mem_sdiff.mpr ⟨hwVH, hw_out⟩) hbw
    have hw_ne_x : w ≠ x := fun h ↦
      hb_out (Finset.mem_union_left _ ((G.mem_neighborFinset x b).mpr (h ▸ hbwG.symm)))
    have hw_ne_y : w ≠ y := fun h ↦
      hb_out (Finset.mem_union_right _ ((G.mem_neighborFinset y b).mpr (h ▸ hbwG.symm)))
    by_cases hwx : w ∈ G.neighborFinset x
    · by_cases hwy : w ∈ G.neighborFinset y
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwx, hwy⟩, hwVH⟩)
      · have hnot_ins : w ∉ insert y (G.neighborFinset y) := by
          simp [Finset.mem_insert, hw_ne_y, hwy]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwx, hnot_ins⟩, hwVH⟩))
    · have hwy : w ∈ G.neighborFinset y := by
        rcases Finset.mem_union.mp hw_in with hx' | hy'
        · exact False.elim (hwx hx')
        · exact hy'
      have hnot_ins : w ∉ insert x (G.neighborFinset x) := by
        simp [Finset.mem_insert, hw_ne_x, hwx]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwy, hnot_ins⟩, hwVH⟩))
  let H₁ := bipartiteCutSubgraph H Ax BF
  let H₂ := bipartiteCutSubgraph H Ay BF
  have hx_not_AxBF : x ∉ Ax ∪ BF := by
    intro hx_mem
    rcases Finset.mem_union.mp hx_mem with hxA | hxB
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxA).1).2
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hxyG.symm))
    · exact (Finset.mem_sdiff.mp hxB).2
        (Finset.mem_union_right _ ((G.mem_neighborFinset y x).mpr hxyG.symm))
  have hy_not_AyBF : y ∉ Ay ∪ BF := by
    intro hy_mem
    rcases Finset.mem_union.mp hy_mem with hyA | hyB
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyA).1).2
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hxyG))
    · exact (Finset.mem_sdiff.mp hyB).2
        (Finset.mem_union_left _ ((G.mem_neighborFinset x y).mpr hxyG))
  have hy_disj_AxBF : ∀ w ∈ Ax ∪ BF, w ≠ y ∧ ¬ G.Adj y w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwA | hwB
    · have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwA).1).2
      refine ⟨fun h ↦ ?_, fun hadj ↦ hnot (Finset.mem_insert_of_mem
        ((G.mem_neighborFinset y w).mpr hadj))⟩
      subst h
      exact hnot (Finset.mem_insert_self w _)
    · have hnot := (Finset.mem_sdiff.mp hwB).2
      refine ⟨fun h ↦ ?_, fun hadj ↦ hnot (Finset.mem_union_right _
        ((G.mem_neighborFinset y w).mpr hadj))⟩
      subst h
      exact hnot (Finset.mem_union_left _ ((G.mem_neighborFinset x w).mpr hxyG))
  have hx_disj_AyBF : ∀ w ∈ Ay ∪ BF, w ≠ x ∧ ¬ G.Adj x w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwA | hwB
    · have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwA).1).2
      refine ⟨fun h ↦ ?_, fun hadj ↦ hnot (Finset.mem_insert_of_mem
        ((G.mem_neighborFinset x w).mpr hadj))⟩
      subst h
      exact hnot (Finset.mem_insert_self w _)
    · have hnot := (Finset.mem_sdiff.mp hwB).2
      refine ⟨fun h ↦ ?_, fun hadj ↦ hnot (Finset.mem_union_left _
        ((G.mem_neighborFinset x w).mpr hadj))⟩
      subst h
      exact hnot (Finset.mem_union_right _ ((G.mem_neighborFinset y w).mpr hxyG.symm))
  -- Degree-sum decomposition across `VH = S ∪ BF`
  have hVH_split : ∑ u ∈ VH, (nh u).card = ∑ u ∈ S, (nh u).card + ∑ b ∈ BF, (nh b).card := by
    have hunion : S ∪ BF = VH := by
      ext u
      simp only [S, BF, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint S BF := by
      rw [Finset.disjoint_left]
      intro u huS huB
      exact (Finset.mem_sdiff.mp huB).2 (Finset.mem_inter.mp huS).1
    rw [← hunion, Finset.sum_union hdisj]
  have hnhx_sub_S : nh x ⊆ S := by
    intro z hz
    have hxz : H.Adj x z := (Finset.mem_filter.mp hz).2
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
      ((G.mem_neighborFinset x z).mpr (H.adj_sub hxz)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, H.edge_vert hxz.symm⟩⟩
  have hdx_le_S : dx ≤ S.card := Finset.card_le_card hnhx_sub_S
  have hS_sum : ∑ u ∈ S, (nh u).card ≤ dx * dy + (S.card - dx) * dx := by
    have hunion : nh x ∪ (S \ nh x) = S := Finset.union_sdiff_of_subset hnhx_sub_S
    have h1 : ∑ z ∈ nh x, (nh z).card ≤ dx * dy := by
      simpa [dx, dy] using Finset.sum_le_card_nsmul (nh x) (fun z ↦ (nh z).card) dy hy_max
    have h2 : ∑ w ∈ S \ nh x, (nh w).card ≤ (S.card - dx) * dx := by
      have hc : (S \ nh x).card = S.card - dx := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hnhx_sub_S]
      rw [← hc]
      simpa using Finset.sum_le_card_nsmul (S \ nh x) (fun w ↦ (nh w).card) dx
        fun w hw ↦ hx_max w (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2
    calc
      ∑ u ∈ S, (nh u).card = ∑ u ∈ nh x ∪ (S \ nh x), (nh u).card := by rw [hunion]
      _ = ∑ z ∈ nh x, (nh z).card + ∑ w ∈ S \ nh x, (nh w).card :=
        Finset.sum_union Finset.disjoint_sdiff
      _ ≤ dx * dy + (S.card - dx) * dx := add_le_add h1 h2
  have hAxy_sum : ∑ b ∈ BF, (nh b ∩ Axy).card ≤ Axy.card * dx := by
    have hswap : ∑ b ∈ BF, (nh b ∩ Axy).card = ∑ w ∈ Axy, (nh w ∩ BF).card := by
      have hl : ∀ b ∈ BF, (nh b ∩ Axy).card = ∑ w ∈ Axy, if H.Adj b w then 1 else 0 := by
        intro b _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext w
        simp [nh, Finset.mem_inter, Finset.mem_filter, and_comm]
      have hr : ∀ w ∈ Axy, (nh w ∩ BF).card = ∑ b ∈ BF, if H.Adj b w then 1 else 0 := by
        intro w _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext b
        simp only [nh, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩⟩
      rw [Finset.sum_congr rfl hl, Finset.sum_comm, ← Finset.sum_congr rfl hr]
    rw [hswap]
    calc
      ∑ w ∈ Axy, (nh w ∩ BF).card ≤ ∑ w ∈ Axy, (nh w).card :=
        Finset.sum_le_sum fun w _ ↦ Finset.card_le_card Finset.inter_subset_left
      _ ≤ Axy.card * dx := by
        simpa using Finset.sum_le_card_nsmul Axy (fun w ↦ (nh w).card) dx
          fun w hw ↦ hx_max w (Finset.mem_inter.mp hw).2
  have hBF_sum : ∑ b ∈ BF, (nh b).card ≤
      H₁.edgeSet.ncard + H₂.edgeSet.ncard + Axy.card * dx := by
    have h1 := bipartiteCutSubgraph_ncard_eq_sum H Ax BF hdisj_Ax_BF
    have h2 := bipartiteCutSubgraph_ncard_eq_sum H Ay BF hdisj_Ay_BF
    have hper : ∀ b ∈ BF,
        (nh b).card ≤ (nh b ∩ Ax).card + (nh b ∩ Ay).card + (nh b ∩ Axy).card := by
      intro b hb
      have hcov_b : nh b ⊆ (nh b ∩ Ax) ∪ (nh b ∩ Ay) ∪ (nh b ∩ Axy) := by
        intro w hw
        rcases Finset.mem_union.mp (hBF_nh_sub b hb hw) with hxy_u | hxy_i
        · rcases Finset.mem_union.mp hxy_u with hAx | hAy
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hAx⟩))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hAy⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hxy_i⟩)
      exact ((Finset.card_le_card hcov_b).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc
      ∑ b ∈ BF, (nh b).card ≤
          ∑ b ∈ BF, ((nh b ∩ Ax).card + (nh b ∩ Ay).card + (nh b ∩ Axy).card) :=
        Finset.sum_le_sum hper
      _ = (∑ b ∈ BF, (nh b ∩ Ax).card) + (∑ b ∈ BF, (nh b ∩ Ay).card) +
            (∑ b ∈ BF, (nh b ∩ Axy).card) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ H₁.edgeSet.ncard + H₂.edgeSet.ncard + Axy.card * dx := by
        rw [← h1, ← h2]
        exact Nat.add_le_add_left hAxy_sum _
  have hSAxy_le_ore : S.card + Axy.card ≤ H.oreDegree := by
    have hSu : S = (G.neighborFinset x ∩ VH) ∪ (G.neighborFinset y ∩ VH) := by
      ext u; simp [S, Finset.mem_inter, Finset.mem_union, or_and_right]
    have hAi : Axy = (G.neighborFinset x ∩ VH) ∩ (G.neighborFinset y ∩ VH) := by
      ext u
      simp only [Axy, Finset.mem_inter]
      tauto
    have hie := Finset.card_union_add_card_inter (G.neighborFinset x ∩ VH)
      (G.neighborFinset y ∩ VH)
    rw [← hSu, ← hAi] at hie
    have hx_le : (G.neighborFinset x ∩ VH).card ≤ G.degree x :=
      (Finset.card_le_card Finset.inter_subset_left).trans (G.card_neighborFinset_eq_degree x).le
    have hy_le : (G.neighborFinset y ∩ VH).card ≤ G.degree y :=
      (Finset.card_le_card Finset.inter_subset_left).trans (G.card_neighborFinset_eq_degree y).le
    omega
  have htwo_mul_le :
      2 * H.edgeSet.ncard ≤
        H₁.edgeSet.ncard + H₂.edgeSet.ncard + dx * (H.oreDegree + dy - dx) := by
    have h2 : 2 * H.edgeSet.ncard = ∑ u ∈ VH, (nh u).card := two_mul_ncard_edgeSet_eq_sum_deg H
    rw [hVH_split] at h2
    have hcomb : dx * dy + (S.card - dx) * dx + Axy.card * dx ≤
        dx * (H.oreDegree + dy - dx) := by
      have hsub_add : (S.card - dx) + Axy.card ≤ H.oreDegree - dx := by omega
      have hmul : ((S.card - dx) + Axy.card) * dx ≤ (H.oreDegree - dx) * dx :=
        Nat.mul_le_mul_right dx hsub_add
      have hrhs_eq : dx * dy + (H.oreDegree - dx) * dx = dx * (H.oreDegree + dy - dx) := by
        have h1 : H.oreDegree - dx + dy = H.oreDegree + dy - dx := by omega
        calc
          dx * dy + (H.oreDegree - dx) * dx = dx * (dy + (H.oreDegree - dx)) := by ring
          _ = dx * (H.oreDegree + dy - dx) := by rw [add_comm dy, h1]
      nlinarith
    omega
  have hH₁₂_sum_le : H₁.edgeSet.ncard + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by
    have hdisj_edges : Disjoint H₁.edgeSet H₂.edgeSet := by
      rw [Set.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ u v =>
        have h₁ : H₁.Adj u v := Subgraph.mem_edgeSet.mp he₁
        have h₂ : H₂.Adj u v := Subgraph.mem_edgeSet.mp he₂
        rcases h₁ with ⟨huAx, hvBF, _⟩ | ⟨huBF, hvAx, _⟩ <;>
          rcases h₂ with ⟨huAy, _, _⟩ | ⟨_, hvAy, _⟩
        · exact Finset.disjoint_left.mp hdisj_Ax_Ay huAx huAy
        · exact Finset.disjoint_right.mp hdisj_Ay_BF hvBF hvAy
        · exact Finset.disjoint_right.mp hdisj_Ay_BF huBF huAy
        · exact Finset.disjoint_left.mp hdisj_Ax_Ay hvAx hvAy
    have hunion_sub : H₁.edgeSet ∪ H₂.edgeSet ⊆ H.edgeSet :=
      Set.union_subset
        (Subgraph.edgeSet_mono (bipartiteCutSubgraph_le H Ax BF hAx_V hBF_V))
        (Subgraph.edgeSet_mono (bipartiteCutSubgraph_le H Ay BF hAy_V hBF_V))
    rw [← Set.ncard_union_eq hdisj_edges (Set.toFinite H₁.edgeSet) (Set.toFinite H₂.edgeSet)]
    exact Set.ncard_le_ncard hunion_sub (Set.toFinite H.edgeSet)
  refine ⟨dx, dy, Ax, Ay, BF, hAx_V, hAy_V, hBF_V, hdy_dx, hdx_dy_ore,
    hdisj_Ax_BF, hdisj_Ay_BF, hBF_indep, by omega, htwo_mul_le,
    bipartiteCutSubgraph_le H Ax BF hAx_V hBF_V,
    bipartiteCutSubgraph_isBipartite H Ax BF hdisj_Ax_BF,
    bipartiteCutSubgraph_ncard_lt H Ax BF hAx_V hBF_V hxy hx_not_AxBF,
    bipartiteCutSubgraph_oreDegree_add_le hH Ax BF hAx_V hBF_V hy_disj_AxBF
      (by omega : dy ≤ H.oreDegree),
    bipartiteCutSubgraph_le H Ay BF hAy_V hBF_V,
    bipartiteCutSubgraph_isBipartite H Ay BF hdisj_Ay_BF,
    bipartiteCutSubgraph_ncard_lt H Ay BF hAy_V hBF_V hxy.symm hy_not_AyBF,
    bipartiteCutSubgraph_oreDegree_add_le hH Ay BF hAy_V hBF_V hx_disj_AyBF
      (by omega : dx ≤ H.oreDegree)⟩

/-- **Faron–Postle conditional Ore-degree reduction**: let $H \le G$ be a strong clique in a finite
simple graph $G$, and let $\beta \in [\frac{1}{4}, \frac{1}{3}]$. If every bipartite subgraph
$H' \le H$ with $|E(H')| < |E(H)|$ satisfies $|E(H')| \le \beta \, \sigma_{G[V(H')]}(H')^2$, then
$|E(H)| \le \frac{1 + \beta}{4} \sigma_G(H)^2$. -/
theorem Subgraph.IsStrongClique.ncard_edgeSet_le_of_bipartite_oreDegree
    {V : Type*} [Finite V] {G : SimpleGraph V} {H : G.Subgraph} (hH : H.IsStrongClique)
    {β : ℝ} (hβ_lo : (1 / 4 : ℝ) ≤ β) (hβ_hi : β ≤ 1 / 3)
    (hbip : ∀ H' : G.Subgraph, H' ≤ H → H'.coe.IsBipartite →
      H'.edgeSet.ncard < H.edgeSet.ncard →
        (H'.edgeSet.ncard : ℝ) ≤ β * (H'.toInducedSubgraph.oreDegree : ℝ) ^ 2) :
    (H.edgeSet.ncard : ℝ) ≤ ((1 + β) / 4) * (H.oreDegree : ℝ) ^ 2 := by
  classical
  cases nonempty_fintype V
  by_cases hempty : H.edgeSet = ∅
  · simp only [hempty, Set.ncard_empty, Nat.cast_zero]
    have hpos : (0 : ℝ) ≤ (1 + β) / 4 := by linarith
    exact mul_nonneg hpos (sq_nonneg _)
  obtain ⟨dx, dy, Ax, Ay, BF, _, _, _, hdy_dx, hdx_dy_ore, _, _, _,
    hm_le, h2m_le, hH₁_le, hH₁_bip, hH₁_lt, hH₁_ore,
    hH₂_le, hH₂_bip, hH₂_lt, hH₂_ore⟩ :=
      exists_bipartite_cuts_of_isStrongClique hH (Set.nonempty_iff_ne_empty.mpr hempty)
  let H₁ := bipartiteCutSubgraph H Ax BF
  let H₂ := bipartiteCutSubgraph H Ay BF
  have hb₁ : (H₁.edgeSet.ncard : ℝ) ≤ β * ((H.oreDegree : ℝ) - (dy : ℝ)) ^ 2 := by
    have h := hbip H₁ hH₁_le hH₁_bip hH₁_lt
    have hore_le : (H₁.toInducedSubgraph.oreDegree : ℝ) ≤ (H.oreDegree : ℝ) - (dy : ℝ) := by
      have hc : (H₁.toInducedSubgraph.oreDegree : ℝ) + (dy : ℝ) ≤ (H.oreDegree : ℝ) := by
        exact_mod_cast hH₁_ore
      linarith
    have hsq : (H₁.toInducedSubgraph.oreDegree : ℝ) ^ 2 ≤ ((H.oreDegree : ℝ) - (dy : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) H₁.toInducedSubgraph.oreDegree,
        (by exact_mod_cast hdx_dy_ore : (dx : ℝ) + (dy : ℝ) ≤ (H.oreDegree : ℝ)),
        Nat.cast_nonneg (α := ℝ) dx]) hore_le
    exact h.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
  have hb₂ : (H₂.edgeSet.ncard : ℝ) ≤ β * ((H.oreDegree : ℝ) - (dx : ℝ)) ^ 2 := by
    have h := hbip H₂ hH₂_le hH₂_bip hH₂_lt
    have hore_le : (H₂.toInducedSubgraph.oreDegree : ℝ) ≤ (H.oreDegree : ℝ) - (dx : ℝ) := by
      have hc : (H₂.toInducedSubgraph.oreDegree : ℝ) + (dx : ℝ) ≤ (H.oreDegree : ℝ) := by
        exact_mod_cast hH₂_ore
      linarith
    have hsq : (H₂.toInducedSubgraph.oreDegree : ℝ) ^ 2 ≤ ((H.oreDegree : ℝ) - (dx : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) H₂.toInducedSubgraph.oreDegree,
        (by exact_mod_cast hdx_dy_ore : (dx : ℝ) + (dy : ℝ) ≤ (H.oreDegree : ℝ)),
        Nat.cast_nonneg (α := ℝ) dy]) hore_le
    exact h.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
  have hcast_prod : ((dx * (H.oreDegree + dy - dx) : ℕ) : ℝ) =
      (dx : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ) + (dy : ℝ)) := by
    have hge : dx ≤ H.oreDegree + dy := by omega
    rw [Nat.cast_mul, Nat.cast_sub hge, Nat.cast_add]
    ring
  have hm_real : (H.edgeSet.ncard : ℝ) ≤
      (dx : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ) + (dy : ℝ)) := by
    rw [← hcast_prod]
    exact_mod_cast hm_le
  have h2m_real : 2 * (H.edgeSet.ncard : ℝ) ≤
      β * ((H.oreDegree : ℝ) - (dx : ℝ)) ^ 2 + β * ((H.oreDegree : ℝ) - (dy : ℝ)) ^ 2 +
        (dx : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ) + (dy : ℝ)) := by
    have h2c : 2 * (H.edgeSet.ncard : ℝ) ≤
        (H₁.edgeSet.ncard : ℝ) + (H₂.edgeSet.ncard : ℝ) +
          ((dx * (H.oreDegree + dy - dx) : ℕ) : ℝ) := by
      exact_mod_cast h2m_le
    rw [hcast_prod] at h2c
    linarith
  exact faron_postle_quadratic_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hdy_dx) (by exact_mod_cast hdx_dy_ore) hβ_lo hβ_hi hm_real h2m_real

/-- **Sharp Ore-degree bound for graphs with complete line-graph square**: every finite simple
graph $G$ satisfying $L(G)^{(2)} = \top$ ($G$ is $2K_2$-free) satisfies
$16 |E(G)| \le 5 \, \sigma_G(\top)^2$. -/
theorem sixteen_mul_ncard_edgeSet_le_five_mul_oreDegree_sq_of_lineGraph_square_top
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcomp : G.lineGraph.graphPower 2 = ⊤) :
    16 * G.edgeSet.ncard ≤ 5 * (⊤ : G.Subgraph).oreDegree ^ 2 := by
  classical
  cases nonempty_fintype V
  let H : G.Subgraph := ⊤
  have hH : H.IsStrongClique := by
    refine Subgraph.isStrongClique_iff_edist.mpr fun e₁ e₂ _ _ ↦ ?_
    by_cases hne : e₁ = e₂
    · subst hne; simp
    · have hadj : (G.lineGraph.graphPower 2).Adj e₁ e₂ := by
        rw [hcomp]
        exact hne
      exact (graphPower_adj.mp hadj).2
  have hedge_eq : G.edgeSet.ncard = H.edgeSet.ncard := by
    simp [H, Subgraph.edgeSet_top]
  rw [hedge_eq]
  by_cases hempty : H.edgeSet = ∅
  · simp [hempty]
  obtain ⟨dx, dy, Ax, Ay, BF, hAx, hAy, hBF, hdy_dx, hdx_dy_ore,
    hdisj_Ax, hdisj_Ay, hBF_indep, hm_le, h2m_le,
    _, _, _, hH₁_ore, _, _, _, hH₂_ore⟩ :=
      exists_bipartite_cuts_of_isStrongClique hH (Set.nonempty_iff_ne_empty.mpr hempty)
  let H₁ := bipartiteCutSubgraph H Ax BF
  let H₂ := bipartiteCutSubgraph H Ay BF
  have hcut_quarter : ∀ (A₀ : Finset V) (hA₀ : ∀ v ∈ A₀, v ∈ H.verts), Disjoint A₀ BF →
      4 * (bipartiteCutSubgraph H A₀ BF).edgeSet.ncard ≤
        (bipartiteCutSubgraph H A₀ BF).toInducedSubgraph.oreDegree ^ 2 := by
    intro A₀ hA₀ hdisj₀
    let H₀ := bipartiteCutSubgraph H A₀ BF
    have hsc₀ : H₀.toInducedSubgraph.IsStrongClique :=
      (hH.mono (bipartiteCutSubgraph_le H A₀ BF hA₀ hBF)).toInducedSubgraph
    let Y₀ : Set H₀.verts := {u : H₀.verts | u.1 ∈ BF}
    have hindep₀ : (G.induce H₀.verts).IsIndepSet Y₀ := by
      intro u hu v hv _ hadj
      exact hBF_indep u.1 hu v.1 hv (Subgraph.top_adj.mpr hadj)
    have hadj₀ : ∀ u v : H₀.verts, H₀.toInducedSubgraph.Adj u v ↔
        ((u ∉ Y₀ ∧ v ∈ Y₀) ∨ (u ∈ Y₀ ∧ v ∉ Y₀)) ∧ (G.induce H₀.verts).Adj u v := by
      intro u v
      rw [Subgraph.toInducedSubgraph_adj]
      change ((u.1 ∈ A₀ ∧ v.1 ∈ BF ∧ H.Adj u.1 v.1) ∨
        (u.1 ∈ BF ∧ v.1 ∈ A₀ ∧ H.Adj u.1 v.1)) ↔
        ((u.1 ∉ BF ∧ v.1 ∈ BF) ∨ (u.1 ∈ BF ∧ v.1 ∉ BF)) ∧ G.Adj u.1 v.1
      have huU : u.1 ∈ A₀ ∪ BF := u.2
      have hvU : v.1 ∈ A₀ ∪ BF := v.2
      constructor
      · rintro (⟨huA, hvB, huv⟩ | ⟨huB, hvA, huv⟩)
        · exact ⟨Or.inl ⟨Finset.disjoint_left.mp hdisj₀ huA, hvB⟩, H.adj_sub huv⟩
        · exact ⟨Or.inr ⟨huB, Finset.disjoint_left.mp hdisj₀ hvA⟩, H.adj_sub huv⟩
      · rintro ⟨⟨hu_notB, hvB⟩ | ⟨huB, hv_notB⟩, hadjG⟩
        · have huA : u.1 ∈ A₀ := by
            rcases Finset.mem_union.mp huU with hA | hB
            · exact hA
            · exact False.elim (hu_notB hB)
          exact Or.inl ⟨huA, hvB, Subgraph.top_adj.mpr hadjG⟩
        · have hvA : v.1 ∈ A₀ := by
            rcases Finset.mem_union.mp hvU with hA | hB
            · exact hA
            · exact False.elim (hv_notB hB)
          exact Or.inr ⟨huB, hvA, Subgraph.top_adj.mpr hadjG⟩
    simpa only [Subgraph.ncard_edgeSet_toInducedSubgraph] using
      hsc₀.four_mul_ncard_edgeSet_le_oreDegree_sq_of_isIndepSet hindep₀ hadj₀
  have hb₁_nat := hcut_quarter Ax hAx hdisj_Ax
  have hb₂_nat := hcut_quarter Ay hAy hdisj_Ay
  have hb₁ : (H₁.edgeSet.ncard : ℝ) ≤ (1 / 4 : ℝ) * ((H.oreDegree : ℝ) - (dy : ℝ)) ^ 2 := by
    have hR : (4 : ℝ) * (H₁.edgeSet.ncard : ℝ) ≤ (H₁.toInducedSubgraph.oreDegree : ℝ) ^ 2 := by
      exact_mod_cast hb₁_nat
    have hore_le : (H₁.toInducedSubgraph.oreDegree : ℝ) ≤ (H.oreDegree : ℝ) - (dy : ℝ) := by
      have hc : (H₁.toInducedSubgraph.oreDegree : ℝ) + (dy : ℝ) ≤ (H.oreDegree : ℝ) := by
        exact_mod_cast hH₁_ore
      linarith
    have hsq : (H₁.toInducedSubgraph.oreDegree : ℝ) ^ 2 ≤ ((H.oreDegree : ℝ) - (dy : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) H₁.toInducedSubgraph.oreDegree,
        (by exact_mod_cast hdx_dy_ore : (dx : ℝ) + (dy : ℝ) ≤ (H.oreDegree : ℝ)),
        Nat.cast_nonneg (α := ℝ) dx]) hore_le
    linarith
  have hb₂ : (H₂.edgeSet.ncard : ℝ) ≤ (1 / 4 : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ)) ^ 2 := by
    have hR : (4 : ℝ) * (H₂.edgeSet.ncard : ℝ) ≤ (H₂.toInducedSubgraph.oreDegree : ℝ) ^ 2 := by
      exact_mod_cast hb₂_nat
    have hore_le : (H₂.toInducedSubgraph.oreDegree : ℝ) ≤ (H.oreDegree : ℝ) - (dx : ℝ) := by
      have hc : (H₂.toInducedSubgraph.oreDegree : ℝ) + (dx : ℝ) ≤ (H.oreDegree : ℝ) := by
        exact_mod_cast hH₂_ore
      linarith
    have hsq : (H₂.toInducedSubgraph.oreDegree : ℝ) ^ 2 ≤ ((H.oreDegree : ℝ) - (dx : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) H₂.toInducedSubgraph.oreDegree,
        (by exact_mod_cast hdx_dy_ore : (dx : ℝ) + (dy : ℝ) ≤ (H.oreDegree : ℝ)),
        Nat.cast_nonneg (α := ℝ) dy]) hore_le
    linarith
  have hcast_prod : ((dx * (H.oreDegree + dy - dx) : ℕ) : ℝ) =
      (dx : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ) + (dy : ℝ)) := by
    have hge : dx ≤ H.oreDegree + dy := by omega
    rw [Nat.cast_mul, Nat.cast_sub hge, Nat.cast_add]
    ring
  have hm_real : (H.edgeSet.ncard : ℝ) ≤
      (dx : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ) + (dy : ℝ)) := by
    rw [← hcast_prod]
    exact_mod_cast hm_le
  have h2m_real : 2 * (H.edgeSet.ncard : ℝ) ≤
      (1 / 4 : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ)) ^ 2 +
        (1 / 4 : ℝ) * ((H.oreDegree : ℝ) - (dy : ℝ)) ^ 2 +
        (dx : ℝ) * ((H.oreDegree : ℝ) - (dx : ℝ) + (dy : ℝ)) := by
    have h2c : 2 * (H.edgeSet.ncard : ℝ) ≤
        (H₁.edgeSet.ncard : ℝ) + (H₂.edgeSet.ncard : ℝ) +
          ((dx * (H.oreDegree + dy - dx) : ℕ) : ℝ) := by
      exact_mod_cast h2m_le
    rw [hcast_prod] at h2c
    linarith
  have hres := faron_postle_quadratic_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hdy_dx) (by exact_mod_cast hdx_dy_ore)
    (β := 1 / 4) le_rfl (by norm_num) hm_real h2m_real
  have h16_real : ((16 * H.edgeSet.ncard : ℕ) : ℝ) ≤ ((5 * H.oreDegree ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp h16_real

end FaronPostleEngine

end SimpleGraph
