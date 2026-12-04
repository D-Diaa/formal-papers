module

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `+6`-Additive and Pairwise `+6`-Additive Graph Spanners

Deterministic, zero-logarithmic-factor constructions of `+6`-additive spanners
(Baswana–Kavitha–Mehlhorn–Pettie, 2010) and pairwise `+6`-additive spanners (Kavitha, 2017) using
disjoint radius-1 star clusterings, a bridge pigeonhole lemma, and path-buying against a bounded
cluster-pair distance potential.

## Main declarations

* `SimpleGraph.exists_starClustering`: disjoint radius-1 star clustering of size `d + 1` with
  bounded unclustered subgraph.
* `SimpleGraph.exists_tight_bridge`: deterministic bridge-or-many-untight-pairs pigeonhole lemma.
* `SimpleGraph.exists_isAdditiveSpanner_six_card_le`,
  `SimpleGraph.exists_const_isAdditiveSpanner_six_card_le`: `+6`-additive spanner with
  `O(n ^ (4 / 3))` edges.
* `SimpleGraph.exists_isPairwiseSpanner_six_card_le`,
  `SimpleGraph.exists_const_isPairwiseSpanner_six_card_le`: pairwise `+6`-additive spanner for
  `P` with `O(n * |P| ^ (1 / 4))` edges.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Helper A: Disjoint star clustering -/

section StarClustering

private lemma card_edgeFinset_congr {H : SimpleGraph V} (inst₁ inst₂ : Fintype H.edgeSet) :
    (@edgeFinset V H inst₁).card = (@edgeFinset V H inst₂).card := by
  congr 1; ext e; simp [mem_edgeFinset]

/-- Disjoint radius-1 star clustering: for any finite graph `G` and parameter `d ≥ 1`, there exist
`t` pairwise disjoint vertex subsets `cluster i` of size `d + 1` centered at `center i` (with
`t * (d + 1) ≤ Fintype.card V`), a star subgraph `H_star ≤ G`, and an unclustered subgraph
`H_uncl ≤ G` such that `H_star` has at most `Fintype.card V` edges, `H_uncl` has at most
`Fintype.card V * d` edges, every cluster vertex is within `H_star`-edist `1` of its center, and
every `G`-edge outside `H_star ⊔ H_uncl` has at least one endpoint in some cluster. -/
theorem exists_starClustering (G : SimpleGraph V) [Fintype V] {d : ℕ} (hd : 1 ≤ d) :
    ∃ (t : ℕ) (center : Fin t → V) (cluster : Fin t → Finset V)
      (H_star H_uncl : SimpleGraph V),
      (∀ i : Fin t, center i ∈ cluster i ∧ (cluster i).card = d + 1 ∧
        ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v) ∧
      (∀ i j : Fin t, i ≠ j → Disjoint (cluster i) (cluster j)) ∧
      t * (d + 1) ≤ Fintype.card V ∧
      H_star ≤ G ∧ H_uncl ≤ G ∧
      (∀ [Fintype H_star.edgeSet], H_star.edgeFinset.card ≤ Fintype.card V) ∧
      (∀ [Fintype H_uncl.edgeSet], H_uncl.edgeFinset.card ≤ Fintype.card V * d) ∧
      (∀ i : Fin t, ∀ v ∈ cluster i, H_star.edist (center i) v ≤ 1) ∧
      (∀ u v : V, G.Adj u v → ¬ (H_star ⊔ H_uncl).Adj u v →
        ∃ i : Fin t, u ∈ cluster i ∨ v ∈ cluster i) := by
  classical
  let IsValid (ℱ : Finset (V × Finset V)) : Prop :=
    (∀ p ∈ ℱ, p.1 ∈ p.2 ∧ p.2.card = d + 1 ∧ ∀ v ∈ p.2, v ≠ p.1 → G.Adj p.1 v) ∧
    (∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → Disjoint p.2 q.2)
  have hvalid_empty : ∅ ∈ (Finset.univ : Finset (Finset (V × Finset V))).filter IsValid := by
    simp [IsValid]
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ :=
    ((Finset.univ : Finset (Finset (V × Finset V))).filter IsValid).exists_max_image
      Finset.card ⟨∅, hvalid_empty⟩
  have hℱ_valid : IsValid ℱ := (Finset.mem_filter.mp hℱ_mem).2
  let t : ℕ := ℱ.card
  let e : Fin t ≃ ℱ := ℱ.equivFin.symm
  let center : Fin t → V := fun i ↦ (e i).1.1
  let cluster : Fin t → Finset V := fun i ↦ (e i).1.2
  have hcluster_spec : ∀ i : Fin t, center i ∈ cluster i ∧ (cluster i).card = d + 1 ∧
      ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v := fun i ↦ hℱ_valid.1 (e i).1 (e i).2
  have hdisj : ∀ i j : Fin t, i ≠ j → Disjoint (cluster i) (cluster j) := fun i j hij ↦
    hℱ_valid.2 (e i).1 (e i).2 (e j).1 (e j).2 (fun heq ↦ hij (e.injective (Subtype.ext heq)))
  have hcard_t : t * (d + 1) ≤ Fintype.card V := by
    have hsum : (Finset.univ.biUnion cluster).card = t * (d + 1) := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
      simp [(hcluster_spec _).2.1]
    exact hsum ▸ Finset.card_le_univ _
  let U : Finset V := Finset.univ.filter (fun u ↦ ∀ i : Fin t, u ∉ cluster i)
  have hU_deg : ∀ u ∈ U, (U.filter (G.Adj u)).card < d := by
    intro u hu; by_contra hge
    obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hge)
    have hu_not_S' : u ∉ S' := fun huS ↦
      G.loopless.irrefl u (Finset.mem_filter.mp (hS'_sub huS)).2
    let C' : Finset V := insert u S'
    have hC'_card : C'.card = d + 1 := by rw [Finset.card_insert_of_notMem hu_not_S', hS'_card]
    have hC'_disj : ∀ p ∈ ℱ, Disjoint C' p.2 := by
      intro p hp; set i := ℱ.equivFin ⟨p, hp⟩
      have hpi : p.2 = cluster i := by change p.2 = (e i).1.2; simp [e, i]
      rw [hpi, Finset.disjoint_left]; intro v hvC hvcl
      rcases Finset.mem_insert.mp hvC with rfl | hvS
      · exact (Finset.mem_filter.mp hu).2 i hvcl
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hS'_sub hvS)).1).2 i hvcl
    have hnew_not_mem : (u, C') ∉ ℱ := fun hmem ↦
      Finset.disjoint_left.mp (hC'_disj (u, C') hmem)
        (Finset.mem_insert_self u S') (Finset.mem_insert_self u S')
    have hℱ'_valid : IsValid (insert (u, C') ℱ) := by
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hpℱ
        · refine ⟨Finset.mem_insert_self u S', hC'_card, fun v hv hvu ↦ ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact (hvu rfl).elim
          · exact (Finset.mem_filter.mp (hS'_sub hvS)).2
        · exact hℱ_valid.1 p hpℱ
      · rcases Finset.mem_insert.mp hp with rfl | hpℱ <;>
          rcases Finset.mem_insert.mp hq with rfl | hqℱ
        · exact (hpq rfl).elim
        · exact hC'_disj q hqℱ
        · exact (hC'_disj p hpℱ).symm
        · exact hℱ_valid.2 p hpℱ q hqℱ hpq
    have hcard_lt : ℱ.card < (insert (u, C') ℱ).card := by
      rw [Finset.card_insert_of_notMem hnew_not_mem]; omega
    exact absurd (hℱ_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℱ'_valid⟩))
      (Nat.not_le_of_lt hcard_lt)
  let E_star : Finset (Sym2 V) := Finset.univ.biUnion fun i : Fin t ↦
    ((cluster i).erase (center i)).image (fun v ↦ s(center i, v))
  let H_star : SimpleGraph V := SimpleGraph.fromEdgeSet (E_star : Set (Sym2 V))
  let H_uncl : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ x ∈ U ∧ y ∈ U
      symm := ⟨fun _ _ ⟨hadj, hx, hy⟩ ↦ ⟨hadj.symm, hy, hx⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ ↦ G.loopless.irrefl x hadj⟩ }
  have hHstar_le : H_star ≤ G := by
    intro x y ⟨he, _⟩
    obtain ⟨i, _, himg⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp himg
    have hadj : s(center i, v) ∈ G.edgeSet :=
      (hcluster_spec i).2.2 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
    have hmem : s(x, y) ∈ G.edgeSet := heq ▸ hadj
    exact hmem
  have hHstar_card : ∀ [Fintype H_star.edgeSet], H_star.edgeFinset.card ≤ Fintype.card V := by
    intro _
    have hsub : H_star.edgeFinset ⊆ E_star := fun q hq ↦ by
      rw [mem_edgeFinset, edgeSet_fromEdgeSet] at hq; exact Finset.mem_coe.mp hq.1
    have hE_card : E_star.card ≤ t * d :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem (hcluster_spec i).1, (hcluster_spec i).2.1])).trans (by simp))
    exact (Finset.card_le_card hsub).trans
      (hE_card.trans ((Nat.mul_le_mul_left t (Nat.le_succ d)).trans hcard_t))
  have hHuncl_card :
      ∀ [Fintype H_uncl.edgeSet], H_uncl.edgeFinset.card ≤ Fintype.card V * d := by
    intro inst
    have hdeg_le : ∀ v : V, H_uncl.degree v ≤ d := fun v ↦ by
      by_cases hv : v ∈ U
      · refine (Finset.card_le_card fun w hw ↦ ?_).trans (hU_deg v hv).le
        rw [mem_neighborFinset] at hw; exact Finset.mem_filter.mpr ⟨hw.2.2, hw.1⟩
      · have hempty : H_uncl.neighborFinset v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun w hw ↦ hv ((H_uncl.mem_neighborFinset v w).mp hw).2.1
        rw [← card_neighborFinset_eq_degree, hempty, Finset.card_empty]; omega
    rw [card_edgeFinset_congr inst H_uncl.fintypeEdgeSet]
    have hsum := H_uncl.sum_degrees_eq_twice_card_edges.symm
    have hsum_le : ∑ v : V, H_uncl.degree v ≤ Fintype.card V * d :=
      (Finset.sum_le_sum fun v _ ↦ hdeg_le v).trans (by simp)
    omega
  have hHstar_edist : ∀ i : Fin t, ∀ v ∈ cluster i, H_star.edist (center i) v ≤ 1 := by
    intro i v hv; by_cases hvc : v = center i
    · subst hvc; simp
    · have hadj : H_star.Adj (center i) v :=
        ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvc, hv⟩, rfl⟩⟩), Ne.symm hvc⟩
      exact (edist_eq_one_iff_adj.mpr hadj).le
  have hcover : ∀ u v : V, G.Adj u v → ¬ (H_star ⊔ H_uncl).Adj u v →
      ∃ i : Fin t, u ∈ cluster i ∨ v ∈ cluster i := by
    intro u v huv hnot; by_contra hnone; push Not at hnone
    exact hnot (Or.inr ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun i ↦ (hnone i).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun i ↦ (hnone i).2⟩⟩)
  exact ⟨t, center, cluster, H_star, H_uncl, hcluster_spec, hdisj, hcard_t,
    hHstar_le, fun _ _ ⟨h, _⟩ ↦ h, hHstar_card, hHuncl_card, hHstar_edist, hcover⟩

end StarClustering

/-! ### Helper B: Bridge pigeonhole lemma -/

section BridgePigeonhole

/-- Bridge pigeonhole lemma: for a relation `Tight` on `Fin r` with `1 ≤ a` and `4 * a < r`,
either there exist `x < a ≤ z < r - a ≤ y` with `Tight x z` and `Tight z y`, or there are at
least `a * (r - 2 * a)` ordered pairs `(x, y)` with `x < y` and `¬ Tight x y`. -/
theorem exists_tight_bridge {r a : ℕ} (ha : 1 ≤ a) (hr : 4 * a < r)
    (Tight : Fin r → Fin r → Prop) [DecidableRel Tight] :
    (∃ x z y : Fin r, x.1 < a ∧ a ≤ z.1 ∧ z.1 < r - a ∧ r - a ≤ y.1 ∧
      Tight x z ∧ Tight z y) ∨
    a * (r - 2 * a) ≤
      ((Finset.univ : Finset (Fin r × Fin r)).filter
        (fun p ↦ p.1.1 < p.2.1 ∧ ¬ Tight p.1 p.2)).card := by
  by_cases hbridge : ∃ x z y : Fin r,
      x.1 < a ∧ a ≤ z.1 ∧ z.1 < r - a ∧ r - a ≤ y.1 ∧ Tight x z ∧ Tight z y
  · exact Or.inl hbridge
  · right
    let Domain : Finset (ℕ × ℕ) := Finset.Ico 0 a ×ˢ Finset.Ico a (r - a)
    let Target : Finset (Fin r × Fin r) :=
      Finset.univ.filter (fun p ↦ p.1.1 < p.2.1 ∧ ¬ Tight p.1 p.2)
    let f : ℕ × ℕ → Fin r × Fin r := fun xz ↦
      if hx : xz.1 < r then
        if hz : xz.2 < r then
          if Tight ⟨xz.1, hx⟩ ⟨xz.2, hz⟩ then (⟨xz.2, hz⟩, ⟨r - 1 - xz.1, by omega⟩)
          else (⟨xz.1, hx⟩, ⟨xz.2, hz⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hf_mem : ∀ xz ∈ Domain, f xz ∈ Target := by
      intro ⟨x, z⟩ hxz; rcases Finset.mem_product.mp hxz with ⟨hxI, hzI⟩
      have hxa := (Finset.mem_Ico.mp hxI).2; have haz := (Finset.mem_Ico.mp hzI).1
      have hzr := (Finset.mem_Ico.mp hzI).2
      have hx : x < r := by omega
      have hz : z < r := by omega
      dsimp only [f]; simp only [hx, hz, ↓reduceDIte]
      split_ifs with hT <;> simp only [Target, Finset.mem_filter, Finset.mem_univ, true_and]
      · exact ⟨by omega, fun hTzy ↦ hbridge ⟨⟨x, hx⟩, ⟨z, hz⟩, ⟨r - 1 - x, by omega⟩,
          hxa, haz, hzr, show r - a ≤ r - 1 - x by omega, hT, hTzy⟩⟩
      · exact ⟨by omega, hT⟩
    have hf_inj : Set.InjOn f (Domain : Set (ℕ × ℕ)) := by
      intro ⟨x₁, z₁⟩ h₁ ⟨x₂, z₂⟩ h₂ heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨hxI₁, hzI₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨hxI₂, hzI₂⟩
      have hxa₁ := (Finset.mem_Ico.mp hxI₁).2; have haz₁ := (Finset.mem_Ico.mp hzI₁).1
      have hzr₁ := (Finset.mem_Ico.mp hzI₁).2; have hxa₂ := (Finset.mem_Ico.mp hxI₂).2
      have haz₂ := (Finset.mem_Ico.mp hzI₂).1; have hzr₂ := (Finset.mem_Ico.mp hzI₂).2
      have hx₁ : x₁ < r := by omega
      have hz₁ : z₁ < r := by omega
      have hx₂ : x₂ < r := by omega
      have hz₂ : z₂ < r := by omega
      dsimp only [f] at heq; simp only [hx₁, hz₁, hx₂, hz₂, ↓reduceDIte] at heq
      have h1 := congrArg (fun p : Fin r × Fin r ↦ p.1.1) heq
      have h2 := congrArg (fun p : Fin r × Fin r ↦ p.2.1) heq
      split_ifs at h1 h2 <;> dsimp at h1 h2 <;> ext <;> omega
    have hdom_card : Domain.card = a * (r - 2 * a) := by
      rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]; congr 1; omega
    exact hdom_card ▸ Finset.card_le_card_of_injOn f hf_mem hf_inj

end BridgePigeonhole

/-! ### Private walk-slice and cluster-potential machinery -/

section WalkAndPotential

private def walkSliceGraph {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (lo hi : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    {e | ∃ k : Fin p.length, lo ≤ k.1 ∧ k.1 < hi ∧ e = s(p.getVert k.1, p.getVert (k.1 + 1))}

private lemma walkSliceGraph_le {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (lo hi : ℕ) : walkSliceGraph p lo hi ≤ G := by
  intro u v ⟨⟨k, _, _, heq⟩, _⟩
  have hadj : s(p.getVert k.1, p.getVert (k.1 + 1)) ∈ G.edgeSet := p.adj_getVert_succ k.isLt
  exact (heq ▸ hadj : s(u, v) ∈ G.edgeSet)

private lemma walkSliceGraph_adj_step {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    {lo hi k : ℕ} (hlo : lo ≤ k) (hhi : k < hi) (hk : k < p.length) :
    (walkSliceGraph p lo hi).Adj (p.getVert k) (p.getVert (k + 1)) :=
  ⟨⟨⟨k, hk⟩, hlo, hhi, rfl⟩, (p.adj_getVert_succ hk).ne⟩

private lemma walkSliceGraph_dist_le {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    {lo hi i j : ℕ} (hloi : lo ≤ i) (hij : i ≤ j) (hjhi : j ≤ hi) (hj : j ≤ p.length) :
    (walkSliceGraph p lo hi).Reachable (p.getVert i) (p.getVert j) ∧
      (walkSliceGraph p lo hi).dist (p.getVert i) (p.getVert j) ≤ j - i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have h1 := walkSliceGraph_adj_step p (lo := lo) (hi := hi) hloi (by omega) (by omega)
    obtain ⟨hr, hd⟩ := ih (i := i + 1) (by omega) (Nat.le_add_right _ _) (by omega) (by omega)
    rw [show i + 1 + m = i + (m + 1) by omega] at hr hd
    have htri := h1.reachable.dist_triangle_left (p.getVert (i + (m + 1)))
    have hstep := dist_eq_one_iff_adj.mpr h1
    exact ⟨h1.reachable.trans hr, by omega⟩

private lemma card_edgeFinset_sup_walkSliceGraph_le
    {G H : SimpleGraph V} [DecidableRel H.Adj] {s t : V} (p : G.Walk s t) (lo hi : ℕ)
    [Fintype H.edgeSet] [Fintype (H ⊔ walkSliceGraph p lo hi).edgeSet] :
    (H ⊔ walkSliceGraph p lo hi).edgeFinset.card ≤ H.edgeFinset.card +
      ((Finset.univ : Finset (Fin p.length)).filter
        (fun k ↦ lo ≤ k.1 ∧ k.1 < hi ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))).card := by
  classical
  let M := (Finset.univ : Finset (Fin p.length)).filter
    (fun k ↦ lo ≤ k.1 ∧ k.1 < hi ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
  have hsub : (H ⊔ walkSliceGraph p lo hi).edgeFinset ⊆
      H.edgeFinset ∪ M.image (fun k ↦ s(p.getVert k.1, p.getVert (k.1 + 1))) := by
    intro e he; rw [mem_edgeFinset, edgeSet_sup] at he
    by_cases heH : e ∈ H.edgeSet
    · exact Finset.mem_union_left _ (mem_edgeFinset.mpr heH)
    · induction e using Sym2.ind with | _ u v =>
      rcases he with hH | ⟨⟨k, hlo, hhi, heq⟩, _⟩
      · exact (heH hH).elim
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlo, hhi, fun h ↦ heH (heq ▸ h)⟩,
            heq.symm⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

private lemma card_edgeFinset_sup_two_walkSliceGraph_le
    {G H : SimpleGraph V} [DecidableRel H.Adj] {s t : V} (p : G.Walk s t) (lo₁ hi₁ lo₂ hi₂ : ℕ)
    [Fintype H.edgeSet]
    [Fintype (H ⊔ walkSliceGraph p lo₁ hi₁ ⊔ walkSliceGraph p lo₂ hi₂).edgeSet] :
    (H ⊔ walkSliceGraph p lo₁ hi₁ ⊔ walkSliceGraph p lo₂ hi₂).edgeFinset.card ≤
      H.edgeFinset.card +
        ((Finset.univ : Finset (Fin p.length)).filter fun k ↦
          lo₁ ≤ k.1 ∧ k.1 < hi₁ ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1))).card +
        ((Finset.univ : Finset (Fin p.length)).filter fun k ↦
          lo₂ ≤ k.1 ∧ k.1 < hi₂ ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1))).card := by
  classical
  let M₁ := (Finset.univ : Finset (Fin p.length)).filter
    (fun k ↦ lo₁ ≤ k.1 ∧ k.1 < hi₁ ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
  let M₂ := (Finset.univ : Finset (Fin p.length)).filter
    (fun k ↦ lo₂ ≤ k.1 ∧ k.1 < hi₂ ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
  have hsub : (H ⊔ walkSliceGraph p lo₁ hi₁ ⊔ walkSliceGraph p lo₂ hi₂).edgeFinset ⊆
      H.edgeFinset ∪ M₁.image (fun k ↦ s(p.getVert k.1, p.getVert (k.1 + 1))) ∪
        M₂.image (fun k ↦ s(p.getVert k.1, p.getVert (k.1 + 1))) := by
    intro e he; rw [mem_edgeFinset, edgeSet_sup, edgeSet_sup] at he
    by_cases heH : e ∈ H.edgeSet
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_edgeFinset.mpr heH))
    · induction e using Sym2.ind with | _ u v =>
      rcases he with (hH | ⟨⟨k, hlo, hhi, heq⟩, _⟩) | ⟨⟨k, hlo, hhi, heq⟩, _⟩
      · exact (heH hH).elim
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlo, hhi, fun h ↦ heH (heq ▸ h)⟩,
            heq.symm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlo, hhi, fun h ↦ heH (heq ▸ h)⟩,
            heq.symm⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _)) Finset.card_image_le))

private lemma reachable_of_prefix_adj {G H : SimpleGraph V} {s t : V} (p : G.Walk s t)
    {a : ℕ} (ha : a ≤ p.length)
    (hpref : ∀ k : ℕ, k < a → H.Adj (p.getVert k) (p.getVert (k + 1))) :
    H.Reachable s (p.getVert a) ∧ H.dist s (p.getVert a) ≤ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨hr, hd⟩ := ih (Nat.le_of_succ_le ha) (fun k hk ↦ hpref k (Nat.lt_succ_of_lt hk))
    have hadj := hpref a (Nat.lt_succ_self a)
    have htri := hr.dist_triangle_left (p.getVert (a + 1))
    have h1 := dist_eq_one_iff_adj.mpr hadj
    exact ⟨hr.trans hadj.reachable, by omega⟩

private lemma reachable_of_suffix_adj {G H : SimpleGraph V} {s t : V} (p : G.Walk s t)
    {b : ℕ} (hb : b ≤ p.length)
    (hsuff : ∀ k : ℕ, b ≤ k → k < p.length → H.Adj (p.getVert k) (p.getVert (k + 1))) :
    H.Reachable (p.getVert b) t ∧ H.dist (p.getVert b) t ≤ p.length - b := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hb
  induction m generalizing b with
  | zero => obtain rfl : b = p.length := (by omega); simp
  | succ m ih =>
    have hadj := hsuff b le_rfl (by omega)
    obtain ⟨hr, hd⟩ := ih (b := b + 1) (by omega)
      (fun k hk1 hk2 ↦ hsuff k (by omega) hk2) (by omega)
    have htri := hadj.reachable.dist_triangle_left t
    have h1 := dist_eq_one_iff_adj.mpr hadj
    exact ⟨hadj.reachable.trans hr, by omega⟩

private lemma dist_getVert_eq_sub {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (hp : p.length = G.dist s t) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.Reachable (p.getVert a) (p.getVert b) ∧ G.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 := walkSliceGraph_dist_le p le_rfl (Nat.zero_le a) le_rfl (hab.trans hb)
  have h2 := walkSliceGraph_dist_le p le_rfl hab le_rfl hb
  have h3 := walkSliceGraph_dist_le p le_rfl hb le_rfl le_rfl
  have hr1 : G.Reachable s (p.getVert a) := by simpa using h1.1.mono (walkSliceGraph_le p 0 a)
  have hd1 : G.dist s (p.getVert a) ≤ a := by
    simpa using (h1.1.dist_anti (walkSliceGraph_le p 0 a)).trans h1.2
  have hr2 : G.Reachable (p.getVert a) (p.getVert b) := h2.1.mono (walkSliceGraph_le p a b)
  have hd2 : G.dist (p.getVert a) (p.getVert b) ≤ b - a :=
    (h2.1.dist_anti (walkSliceGraph_le p a b)).trans h2.2
  have hd3 : G.dist (p.getVert b) t ≤ p.length - b := by
    simpa [p.getVert_length] using (h3.1.dist_anti (walkSliceGraph_le p b p.length)).trans h3.2
  have htri1 := hr1.dist_triangle_left t; have htri2 := hr2.dist_triangle_left t
  exact ⟨hr2, by omega⟩

private lemma star_diameter_two {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (hp : p.length = G.dist s t) {C : Finset V} {c : V}
    (hstar : ∀ v ∈ C, v ≠ c → G.Adj c v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) (haC : p.getVert a ∈ C) (hbC : p.getVert b ∈ C) :
    b - a ≤ 2 := by
  have hdist_sub := (dist_getVert_eq_sub p hp hab hb).2
  have hda : G.Reachable (p.getVert a) c ∧ G.dist (p.getVert a) c ≤ 1 := by
    by_cases heq : p.getVert a = c
    · subst heq; simp
    · have hadj := (hstar _ haC heq).symm
      exact ⟨hadj.reachable, (dist_eq_one_iff_adj.mpr hadj).le⟩
  have hdb : G.dist c (p.getVert b) ≤ 1 := by
    by_cases heq : p.getVert b = c
    · subst heq; simp
    · exact (dist_eq_one_iff_adj.mpr (hstar _ hbC heq)).le
  have htri := hda.1.dist_triangle_left (p.getVert b); omega

private lemma card_edge_touching_star_le_four {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (hp : p.length = G.dist s t) {C : Finset V} {c : V}
    (hstar : ∀ v ∈ C, v ≠ c → G.Adj c v) (S : Finset (Fin p.length))
    (hS : ∀ k ∈ S, p.getVert k.1 ∈ C ∨ p.getVert (k.1 + 1) ∈ C) :
    S.card ≤ 4 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := S.exists_min_image Fin.val hne
    let a₀ : ℕ := if p.getVert k₀.1 ∈ C then k₀.1 else k₀.1 + 1
    have ha₀_mem : p.getVert a₀ ∈ C := by
      dsimp only [a₀]; split_ifs with h
      · exact h
      · exact (hS k₀ hk₀_mem).resolve_left h
    have ha₀_ge : k₀.1 ≤ a₀ := by dsimp only [a₀]; split_ifs <;> omega
    have ha₀_le : a₀ ≤ k₀.1 + 1 := by dsimp only [a₀]; split_ifs <;> omega
    have hsub : S.image Fin.val ⊆ Finset.Icc k₀.1 (k₀.1 + 3) := by
      intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      have hk_min := hk₀_min k hk
      refine Finset.mem_Icc.mpr ⟨hk_min, ?_⟩
      rcases hS k hk with hkC | hk1C
      · by_cases ha_le : a₀ ≤ k.1
        · have := star_diameter_two p hp hstar ha_le (Nat.le_of_lt k.isLt) ha₀_mem hkC; omega
        · omega
      · have := star_diameter_two p hp hstar (by omega) k.isLt ha₀_mem hk1C; omega
    have hc := (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
      (Finset.card_le_card hsub)
    rw [Nat.card_Icc] at hc; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private noncomputable def pairPotential (G H : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact if G.Reachable u v then
    if H.Reachable u v then min 5 (H.dist u v - G.dist u v) else 5
  else 0

private noncomputable def clusterPotential (G H : SimpleGraph V) {t : ℕ}
    (center : Fin t → V) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun p ↦ p.1 < p.2),
    pairPotential G H (center p.1) (center p.2)

private lemma pairPotential_le_five (G H : SimpleGraph V) (u v : V) :
    pairPotential G H u v ≤ 5 := by
  classical dsimp only [pairPotential]; split_ifs <;> omega

private lemma clusterPotential_le (G H : SimpleGraph V) {t : ℕ} (center : Fin t → V) :
    clusterPotential G H center ≤ 5 * (t * t) := by
  let S := (Finset.univ : Finset (Fin t × Fin t)).filter (fun p ↦ p.1 < p.2)
  have h1 : clusterPotential G H center ≤ ∑ _p ∈ S, 5 :=
    Finset.sum_le_sum fun p _ ↦ pairPotential_le_five G H (center p.1) (center p.2)
  have hS : S.card ≤ t * t := (Finset.card_filter_le _ _).trans (by simp)
  calc clusterPotential G H center ≤ S.card * 5 := by simpa [Finset.sum_const, smul_eq_mul] using h1
    _ ≤ t * t * 5 := Nat.mul_le_mul_right 5 hS
    _ = 5 * (t * t) := by ring

private lemma pairPotential_anti {G H H' : SimpleGraph V} (hle : H ≤ H') (u v : V) :
    pairPotential G H' u v ≤ pairPotential G H u v := by
  classical dsimp only [pairPotential]
  by_cases hG : G.Reachable u v
  · by_cases hH : H.Reachable u v
    · have hH' := hH.mono hle; simp only [hG, hH, hH', ↓reduceIte]
      have hdist := hH.dist_anti hle; omega
    · by_cases hH' : H'.Reachable u v <;> simp [hG, hH, hH']
  · simp [hG]

private lemma clusterPotential_anti {G H H' : SimpleGraph V} (hle : H ≤ H')
    {t : ℕ} (center : Fin t → V) :
    clusterPotential G H' center ≤ clusterPotential G H center :=
  Finset.sum_le_sum fun p _ ↦ pairPotential_anti hle (center p.1) (center p.2)

private lemma pairPotential_drop_of_buy {G H H' : SimpleGraph V}
    (hle : H ≤ H') (hH'G : H' ≤ G) {s t : V} (p : G.Walk s t) (hp : p.length = G.dist s t)
    (hwalk : walkSliceGraph p 0 p.length ≤ H') {c₁ c₂ : V} {v₁ v₂ : ℕ}
    (hv₁ : v₁ ≤ p.length) (hv₂ : v₂ ≤ p.length)
    (hc₁ : H.edist c₁ (p.getVert v₁) ≤ 1) (hc₂ : H.edist (p.getVert v₂) c₂ ≤ 1)
    (huntight : ¬ (H.edist c₁ c₂ ≤ G.edist (p.getVert v₁) (p.getVert v₂) + 2)) :
    pairPotential G H' c₁ c₂ + 1 ≤ pairPotential G H c₁ c₂ := by
  classical
  have h1r := reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hc₁)
  have h1d : H.dist c₁ (p.getVert v₁) ≤ 1 := Nat.cast_le.mp (h1r.coe_dist_eq_edist.le.trans hc₁)
  have h2r := reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hc₂)
  have h2d : H.dist (p.getVert v₂) c₂ ≤ 1 := Nat.cast_le.mp (h2r.coe_dist_eq_edist.le.trans hc₂)
  have hmr : (walkSliceGraph p 0 p.length).Reachable (p.getVert v₁) (p.getVert v₂) ∧
      (walkSliceGraph p 0 p.length).dist (p.getVert v₁) (p.getVert v₂) ≤
        G.dist (p.getVert v₁) (p.getVert v₂) := by
    by_cases hle12 : v₁ ≤ v₂
    · obtain ⟨hr, hd⟩ := walkSliceGraph_dist_le p (Nat.zero_le v₁) hle12 hv₂ hv₂
      have hG := (dist_getVert_eq_sub p hp hle12 hv₂).2; exact ⟨hr, by omega⟩
    · have hle21 := Nat.le_of_not_le hle12
      obtain ⟨hr, hd⟩ := walkSliceGraph_dist_le p (Nat.zero_le v₂) hle21 hv₁ hv₁
      have hG := (dist_getVert_eq_sub p hp hle21 hv₁).2
      rw [dist_comm] at hd hG; exact ⟨hr.symm, by omega⟩
  have hG1 := h1r.mono (hle.trans hH'G); have hG2 := h2r.mono (hle.trans hH'G)
  have hGm := hmr.1.mono (walkSliceGraph_le p 0 p.length); have hGc := hG1.trans (hGm.trans hG2)
  have hH'c := (h1r.mono hle).trans ((hmr.1.mono hwalk).trans (h2r.mono hle))
  have hH'd : H'.dist c₁ c₂ ≤ G.dist (p.getVert v₁) (p.getVert v₂) + 2 := by
    have hd1 := (h1r.dist_anti hle).trans h1d; have hd2 := (h2r.dist_anti hle).trans h2d
    have hdm := (hmr.1.dist_anti hwalk).trans hmr.2
    have ht1 := (h1r.mono hle).dist_triangle_left c₂
    have ht2 := (hmr.1.mono hwalk).dist_triangle_left c₂; omega
  have hGd_le : G.dist (p.getVert v₁) (p.getVert v₂) ≤ G.dist c₁ c₂ + 2 := by
    have hd1 : G.dist (p.getVert v₁) c₁ ≤ 1 := by
      rw [dist_comm]; exact (h1r.dist_anti (hle.trans hH'G)).trans h1d
    have hd2 : G.dist c₂ (p.getVert v₂) ≤ 1 := by
      rw [dist_comm]; exact (h2r.dist_anti (hle.trans hH'G)).trans h2d
    have ht1 := hG1.symm.dist_triangle_left (p.getVert v₂)
    have ht2 := hGc.dist_triangle_left (p.getVert v₂); omega
  have hG_le_H' := hH'c.dist_anti hH'G
  dsimp only [pairPotential]; simp only [hGc, hH'c, ↓reduceIte]
  split_ifs with hHc
  · have hH_gt : G.dist (p.getVert v₁) (p.getVert v₂) + 2 < H.dist c₁ c₂ := by
      by_contra hle_H; apply huntight
      rw [← hHc.coe_dist_eq_edist, ← hGm.coe_dist_eq_edist]
      exact_mod_cast Nat.le_of_not_lt hle_H
    omega
  · omega

private lemma clusterPotential_buy_le {G H H' : SimpleGraph V}
    (hle : H ≤ H') (hH'G : H' ≤ G) {s t : V} (p : G.Walk s t) (hp : p.length = G.dist s t)
    (hwalk : walkSliceGraph p 0 p.length ≤ H') {n_cl : ℕ} (center : Fin n_cl → V)
    (repIdx : Fin n_cl → ℕ) (U : Finset (Fin n_cl × Fin n_cl)) (hU_ord : ∀ q ∈ U, q.1 < q.2)
    (hU_rep : ∀ q ∈ U, repIdx q.1 ≤ p.length ∧ repIdx q.2 ≤ p.length ∧
      H.edist (center q.1) (p.getVert (repIdx q.1)) ≤ 1 ∧
      H.edist (p.getVert (repIdx q.2)) (center q.2) ≤ 1 ∧
      ¬ (H.edist (center q.1) (center q.2) ≤
        G.edist (p.getVert (repIdx q.1)) (p.getVert (repIdx q.2)) + 2)) :
    clusterPotential G H' center + U.card ≤ clusterPotential G H center := by
  let S := (Finset.univ : Finset (Fin n_cl × Fin n_cl)).filter (fun q ↦ q.1 < q.2)
  have hUS : U ⊆ S := fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, hU_ord q hq⟩
  have hsum : ∑ q ∈ S, (pairPotential G H' (center q.1) (center q.2) +
      if q ∈ U then 1 else 0) ≤ ∑ q ∈ S, pairPotential G H (center q.1) (center q.2) := by
    refine Finset.sum_le_sum fun q _ ↦ ?_; split_ifs with hqU
    · obtain ⟨hv1, hv2, hc1, hc2, hun⟩ := hU_rep q hqU
      exact pairPotential_drop_of_buy hle hH'G p hp hwalk hv1 hv2 hc1 hc2 hun
    · exact (Nat.le_of_eq (Nat.add_zero _)).trans (pairPotential_anti hle (center q.1) (center q.2))
  rw [Finset.sum_add_distrib] at hsum
  have hind : ∑ q ∈ S, (if q ∈ U then 1 else 0) = U.card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hUS]
  simpa [clusterPotential, S, hind] using hsum

private lemma edist_tight_to_dist {G H : SimpleGraph V} {s w : V}
    (p : G.Walk s w) (hp : p.length = G.dist s w) {c₁ c₂ : V} {v₁ v₂ : ℕ}
    (hv₁ : v₁ ≤ p.length) (hv₂ : v₂ ≤ p.length)
    (hT : H.edist c₁ c₂ ≤ G.edist (p.getVert v₁) (p.getVert v₂) + 2) :
    H.Reachable c₁ c₂ ∧ H.dist c₁ c₂ ≤ G.dist (p.getVert v₁) (p.getVert v₂) + 2 := by
  have hGreach : G.Reachable (p.getVert v₁) (p.getVert v₂) := by
    by_cases hij : v₁ ≤ v₂
    · exact (dist_getVert_eq_sub p hp hij hv₂).1
    · exact (dist_getVert_eq_sub p hp (Nat.le_of_not_le hij) hv₁).1.symm
  have hT' : H.edist c₁ c₂ ≤ ((G.dist (p.getVert v₁) (p.getVert v₂) + 2 : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_ofNat, hGreach.coe_dist_eq_edist]; exact hT
  have hrH := reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hT')
  exact ⟨hrH, Nat.cast_le.mp (hrH.coe_dist_eq_edist.le.trans hT')⟩

private lemma missingEdges_card_le_four_mul {G H : SimpleGraph V} [DecidableEq V]
    [DecidableRel H.Adj] {t : ℕ} {center : Fin t → V} {cluster : Fin t → Finset V}
    (hstarG : ∀ i : Fin t, ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v)
    (hboth : ∀ u v : V, G.Adj u v → ¬ H.Adj u v →
      (∃ i : Fin t, u ∈ cluster i) ∧ (∃ j : Fin t, v ∈ cluster j))
    {s w : V} (p : G.Walk s w) (hp : p.length = G.dist s w) :
    let M := (Finset.univ : Finset (Fin p.length)).filter
      (fun k ↦ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
    M.card ≤ 4 * (Finset.univ.filter fun i : Fin t ↦
      ∃ k ∈ M, p.getVert k.1 ∈ cluster i ∨ p.getVert (k.1 + 1) ∈ cluster i).card := by
  intro M
  let cls := Finset.univ.filter fun i : Fin t ↦
    ∃ k ∈ M, p.getVert k.1 ∈ cluster i ∨ p.getVert (k.1 + 1) ∈ cluster i
  have hsub : M ⊆ cls.biUnion (fun i ↦ M.filter fun k ↦
      p.getVert k.1 ∈ cluster i ∨ p.getVert (k.1 + 1) ∈ cluster i) := fun k hk ↦ by
    obtain ⟨⟨i, hi⟩, _⟩ := hboth _ _ (p.adj_getVert_succ k.isLt) (Finset.mem_filter.mp hk).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, hk, Or.inl hi⟩,
      Finset.mem_filter.mpr ⟨hk, Or.inl hi⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun i _ ↦ card_edge_touching_star_le_four p hp (hstarG i) _
      (fun k hk ↦ (Finset.mem_filter.mp hk).2)).trans (by simp [cls, mul_comm])))

private lemma buyFullWalk_spec {G H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    {s w : V} (p : G.Walk s w) :
    let H' := H ⊔ walkSliceGraph p 0 p.length
    H ≤ H' ∧ H' ≤ G ∧ H'.Reachable s w ∧ H'.dist s w ≤ p.length ∧
    ∀ [Fintype H.edgeSet] [Fintype H'.edgeSet],
      H'.edgeFinset.card ≤ H.edgeFinset.card +
        ((Finset.univ : Finset (Fin p.length)).filter
          (fun k ↦ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))).card := by
  dsimp only
  obtain ⟨hrW, hdW⟩ := walkSliceGraph_dist_le p le_rfl (Nat.zero_le p.length) le_rfl le_rfl
  rw [Walk.getVert_zero, p.getVert_length] at hrW hdW
  refine ⟨le_sup_left, sup_le hHG (walkSliceGraph_le p 0 p.length), hrW.mono le_sup_right,
    ((hrW.dist_anti le_sup_right).trans hdW).trans (by omega),
    fun [Fintype H.edgeSet] [Fintype (H ⊔ walkSliceGraph p 0 p.length).edgeSet] ↦ ?_⟩
  have hc := card_edgeFinset_sup_walkSliceGraph_le (H := H) p 0 p.length
  have hM_eq : ((Finset.univ : Finset (Fin p.length)).filter
      (fun k ↦ 0 ≤ k.1 ∧ k.1 < p.length ∧
        ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))).card =
      ((Finset.univ : Finset (Fin p.length)).filter
        (fun k ↦ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))).card := by
    congr 1; ext k; simp
  exact hM_eq ▸ hc

end WalkAndPotential

/-! ### Theorem 1: Baswana–Kavitha–Mehlhorn–Pettie `+6`-additive spanner -/

section AdditiveSix

private lemma exists_clusteredCover (G : SimpleGraph V) [Fintype V] {d : ℕ} (hd : 1 ≤ d) :
    ∃ (t : ℕ) (center : Fin t → V) (cluster : Fin t → Finset V) (H₀ : SimpleGraph V),
      (∀ i : Fin t, ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v) ∧
      (∀ i j : Fin t, i ≠ j → Disjoint (cluster i) (cluster j)) ∧
      t * d ≤ Fintype.card V ∧ H₀ ≤ G ∧
      (∀ [Fintype H₀.edgeSet], H₀.edgeFinset.card ≤ Fintype.card V + Fintype.card V * d) ∧
      (∀ i : Fin t, ∀ v ∈ cluster i, H₀.edist (center i) v ≤ 1) ∧
      (∀ u v : V, G.Adj u v → ¬ H₀.Adj u v →
        (∃ i : Fin t, u ∈ cluster i) ∧ (∃ j : Fin t, v ∈ cluster j)) := by
  classical
  let IsValid (ℱ : Finset (V × Finset V)) : Prop :=
    (∀ p ∈ ℱ, p.2.card = d ∧ ∀ v ∈ p.2, v ≠ p.1 → G.Adj p.1 v) ∧
    (∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → Disjoint p.2 q.2)
  have hvalid_empty : ∅ ∈ (Finset.univ : Finset (Finset (V × Finset V))).filter IsValid := by
    simp [IsValid]
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ :=
    ((Finset.univ : Finset (Finset (V × Finset V))).filter IsValid).exists_max_image
      Finset.card ⟨∅, hvalid_empty⟩
  have hℱ_valid : IsValid ℱ := (Finset.mem_filter.mp hℱ_mem).2
  let t : ℕ := ℱ.card
  let e : Fin t ≃ ℱ := ℱ.equivFin.symm
  let center : Fin t → V := fun i ↦ (e i).1.1
  let cluster : Fin t → Finset V := fun i ↦ (e i).1.2
  have hspec : ∀ i : Fin t, (cluster i).card = d ∧
      ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v := fun i ↦ hℱ_valid.1 (e i).1 (e i).2
  have hdisj : ∀ i j : Fin t, i ≠ j → Disjoint (cluster i) (cluster j) := fun i j hij ↦
    hℱ_valid.2 (e i).1 (e i).2 (e j).1 (e j).2 (fun heq ↦ hij (e.injective (Subtype.ext heq)))
  have hcard_t : t * d ≤ Fintype.card V := by
    have hsum : (Finset.univ.biUnion cluster).card = t * d := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
      simp [(hspec _).1]
    exact hsum ▸ Finset.card_le_univ _
  let U : Finset V := Finset.univ.filter (fun u ↦ ∀ i : Fin t, u ∉ cluster i)
  have hU_deg : ∀ c : V, (U.filter (G.Adj c)).card < d := by
    intro c; by_contra hge
    obtain ⟨X, hX_sub, hX_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hge)
    have hX_disj : ∀ p ∈ ℱ, Disjoint X p.2 := by
      intro p hp; set i := ℱ.equivFin ⟨p, hp⟩
      have hpi : p.2 = cluster i := by change p.2 = (e i).1.2; simp [e, i]
      rw [hpi, Finset.disjoint_left]
      exact fun v hvX hvcl ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hX_sub hvX)).1).2 i hvcl
    have hnew_not : (c, X) ∉ ℱ := fun hmem ↦ by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      exact Finset.disjoint_left.mp (hX_disj (c, X) hmem) hx₀ hx₀
    have hℱ'_valid : IsValid (insert (c, X) ℱ) := by
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hpℱ
        · exact ⟨hX_card, fun v hv _ ↦ (Finset.mem_filter.mp (hX_sub hv)).2⟩
        · exact hℱ_valid.1 p hpℱ
      · rcases Finset.mem_insert.mp hp with rfl | hpℱ <;>
          rcases Finset.mem_insert.mp hq with rfl | hqℱ
        · exact (hpq rfl).elim
        · exact hX_disj q hqℱ
        · exact (hX_disj p hpℱ).symm
        · exact hℱ_valid.2 p hpℱ q hqℱ hpq
    have hlt : ℱ.card < (insert (c, X) ℱ).card := by
      rw [Finset.card_insert_of_notMem hnew_not]; omega
    exact absurd (hℱ_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℱ'_valid⟩))
      (Nat.not_le_of_lt hlt)
  let E_star : Finset (Sym2 V) :=
    Finset.univ.biUnion fun i : Fin t ↦
      ((cluster i).erase (center i)).image (fun v ↦ s(center i, v))
  let E_uncl : Finset (Sym2 V) :=
    Finset.univ.biUnion fun c : V ↦ (U.filter (G.Adj c)).image (fun u ↦ s(c, u))
  let H₀ : SimpleGraph V := SimpleGraph.fromEdgeSet ((E_star ∪ E_uncl : Finset (Sym2 V)) : Set _)
  have hH₀G : H₀ ≤ G := by
    intro x y ⟨he, _⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with hst | hun
    · obtain ⟨i, _, himg⟩ := Finset.mem_biUnion.mp hst
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp himg
      have hadj : s(center i, v) ∈ G.edgeSet :=
        (hspec i).2 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
      exact (heq ▸ hadj : s(x, y) ∈ G.edgeSet)
    · obtain ⟨c, _, himg⟩ := Finset.mem_biUnion.mp hun
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp himg
      have hadj : s(c, u) ∈ G.edgeSet := (Finset.mem_filter.mp hu).2
      exact (heq ▸ hadj : s(x, y) ∈ G.edgeSet)
  have hH₀_card : ∀ [Fintype H₀.edgeSet],
      H₀.edgeFinset.card ≤ Fintype.card V + Fintype.card V * d := by
    intro _
    have hsub : H₀.edgeFinset ⊆ E_star ∪ E_uncl := fun q hq ↦ by
      rw [mem_edgeFinset, edgeSet_fromEdgeSet] at hq; exact Finset.mem_coe.mp hq.1
    have hc1 : E_star.card ≤ t * d :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦
        Finset.card_image_le.trans ((Finset.card_erase_le).trans (hspec i).1.le)).trans (by simp))
    have hc2 : E_uncl.card ≤ Fintype.card V * d :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun c _ ↦
        Finset.card_image_le.trans (hU_deg c).le).trans (by simp))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hc1.trans hcard_t) hc2))
  have hstar₀ : ∀ i : Fin t, ∀ v ∈ cluster i, H₀.edist (center i) v ≤ 1 := by
    intro i v hv; by_cases hvc : v = center i
    · subst hvc; simp
    · have hadj : H₀.Adj (center i) v :=
        ⟨Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvc, hv⟩, rfl⟩⟩)), Ne.symm hvc⟩
      exact (edist_eq_one_iff_adj.mpr hadj).le
  have hboth : ∀ u v : V, G.Adj u v → ¬ H₀.Adj u v →
      (∃ i : Fin t, u ∈ cluster i) ∧ (∃ j : Fin t, v ∈ cluster j) := by
    intro u v huv hnot
    refine ⟨by_contra fun hu ↦ ?_, by_contra fun hv ↦ ?_⟩
    · push Not at hu
      exact hnot ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, huv.symm⟩,
            Sym2.eq_swap⟩⟩)), huv.ne⟩
    · push Not at hv
      exact hnot ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, huv⟩,
            rfl⟩⟩)), huv.ne⟩
  exact ⟨t, center, cluster, H₀, fun i ↦ (hspec i).2, hdisj, hcard_t, hH₀G, hH₀_card,
    hstar₀, hboth⟩

private lemma exists_tight_midpoint {t : ℕ} {cls : Finset (Fin t)} {i_L i_R : Fin t}
    (hi_L : i_L ∈ cls) (hi_R : i_R ∈ cls) (hLR_ne : i_L ≠ i_R)
    {TightPair : Fin t → Fin t → Prop} [DecidableRel TightPair]
    (hsym : ∀ i j, TightPair i j ↔ TightPair j i) (hnot_LR : ¬ TightPair i_L i_R)
    (hnot_buy : ¬ (cls.card ≤
      2 * ((cls ×ˢ cls).filter (fun q ↦ q.1 < q.2 ∧ ¬ TightPair q.1 q.2)).card)) :
    ∃ m ∈ cls, TightPair i_L m ∧ TightPair m i_R := by
  let U := (cls ×ˢ cls).filter (fun q ↦ q.1 < q.2 ∧ ¬ TightPair q.1 q.2)
  let pairOf (a b : Fin t) : Fin t × Fin t := if a < b then (a, b) else (b, a)
  have hpair_mem : ∀ x y z : Fin t,
      z ∈ ({(pairOf x y).1, (pairOf x y).2} : Finset (Fin t)) ↔ z = x ∨ z = y := by
    intro x y z; dsimp only [pairOf]; split_ifs <;> simp [or_comm]
  have hpair_U : ∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → ¬ TightPair x y → pairOf x y ∈ U := by
    intro x hx y hy hxy hnot; dsimp only [pairOf]; split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt, hnot⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩,
        lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy), fun hT ↦ hnot ((hsym x y).mpr hT)⟩
  let Rest : Finset (Fin t) := (cls.erase i_L).erase i_R
  have hRest_card : Rest.card + 2 = cls.card := by
    have h1 : (cls.erase i_L).card + 1 = cls.card := Finset.card_erase_add_one hi_L
    have h2 : Rest.card + 1 = (cls.erase i_L).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hLR_ne, hi_R⟩)
    omega
  by_contra hnone; push Not at hnone
  let badMap : Fin t → Fin t × Fin t := fun m ↦
    if TightPair i_L m then pairOf m i_R else pairOf i_L m
  have hbad_mem : ∀ m ∈ Rest, badMap m ∈ U.erase (pairOf i_L i_R) := by
    intro m hm
    have hm_ne_R := Finset.ne_of_mem_erase hm
    have hm_er := Finset.mem_of_mem_erase hm
    have hm_ne_L := Finset.ne_of_mem_erase hm_er
    have hm_cls := Finset.mem_of_mem_erase hm_er
    dsimp only [badMap]; split_ifs with hLm
    · refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
        hpair_U m hm_cls i_R hi_R hm_ne_R (hnone m hm_cls hLm)⟩
      rcases (hpair_mem i_L i_R m).mp (heq ▸ (hpair_mem m i_R m).mpr (Or.inl rfl)) with rfl | rfl
      · exact hm_ne_L rfl
      · exact hm_ne_R rfl
    · refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
        hpair_U i_L hi_L m hm_cls (Ne.symm hm_ne_L) hLm⟩
      rcases (hpair_mem i_L i_R m).mp (heq ▸ (hpair_mem i_L m m).mpr (Or.inr rfl)) with rfl | rfl
      · exact hm_ne_L rfl
      · exact hm_ne_R rfl
  have hbad_inj : Set.InjOn badMap (Rest : Set (Fin t)) := by
    intro m₁ hm₁ m₂ _ heq
    have hm₁_R := Finset.ne_of_mem_erase (Finset.mem_coe.mp hm₁)
    have hm₁_L := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_coe.mp hm₁))
    dsimp only [badMap] at heq; split_ifs at heq with h1 h2 h2
    · rcases (hpair_mem m₂ i_R m₁).mp (heq ▸ (hpair_mem m₁ i_R m₁).mpr (Or.inl rfl)) with rfl | rfl
      · rfl
      · exact (hm₁_R rfl).elim
    · rcases (hpair_mem i_L m₂ m₁).mp (heq ▸ (hpair_mem m₁ i_R m₁).mpr (Or.inl rfl)) with rfl | rfl
      · exact (hm₁_L rfl).elim
      · exact (h2 h1).elim
    · rcases (hpair_mem m₂ i_R m₁).mp (heq ▸ (hpair_mem i_L m₁ m₁).mpr (Or.inr rfl)) with rfl | rfl
      · exact (h1 h2).elim
      · exact (hm₁_R rfl).elim
    · rcases (hpair_mem i_L m₂ m₁).mp (heq ▸ (hpair_mem i_L m₁ m₁).mpr (Or.inr rfl)) with rfl | rfl
      · exact (hm₁_L rfl).elim
      · rfl
  have hcard_inj : Rest.card ≤ (U.erase (pairOf i_L i_R)).card :=
    Finset.card_le_card_of_injOn badMap hbad_mem hbad_inj
  have hU_er : (U.erase (pairOf i_L i_R)).card + 1 = U.card :=
    Finset.card_erase_add_one (hpair_U i_L hi_L i_R hi_R hLR_ne hnot_LR)
  have hbuy_le : cls.card ≤ 2 * U.card := by omega
  exact hnot_buy hbuy_le

private lemma bkmp_step {G H : SimpleGraph V}
    {t : ℕ} {center : Fin t → V} {cluster : Fin t → Finset V}
    (hstarG : ∀ i : Fin t, ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v)
    (hHG : H ≤ G)
    (hstar : ∀ i : Fin t, ∀ v ∈ cluster i, H.edist (center i) v ≤ 1)
    (hboth : ∀ u v : V, G.Adj u v → ¬ H.Adj u v →
      (∃ i : Fin t, u ∈ cluster i) ∧ (∃ j : Fin t, v ∈ cluster j))
    {s w : V} (hreach : G.Reachable s w) :
    ∃ H' : SimpleGraph V,
      H ≤ H' ∧ H' ≤ G ∧ H'.Reachable s w ∧ H'.dist s w ≤ G.dist s w + 6 ∧
      ∀ [Fintype H.edgeSet] [Fintype H'.edgeSet],
        H'.edgeFinset.card + 8 * clusterPotential G H' center ≤
          H.edgeFinset.card + 8 * clusterPotential G H center := by
  classical
  have hnoop : ∀ [inst₁ : Fintype H.edgeSet] [inst₂ : Fintype H.edgeSet],
      (@edgeFinset V H inst₂).card + 8 * clusterPotential G H center ≤
        (@edgeFinset V H inst₁).card + 8 * clusterPotential G H center := by
    intro inst₁ inst₂; rw [card_edgeFinset_congr inst₂ inst₁]
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  let M : Finset (Fin p.length) :=
    Finset.univ.filter (fun k ↦ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
  let cls : Finset (Fin t) := Finset.univ.filter fun i ↦
    ∃ k ∈ M, p.getVert k.1 ∈ cluster i ∨ p.getVert (k.1 + 1) ∈ cluster i
  have hM_card : M.card ≤ 4 * cls.card := missingEdges_card_le_four_mul hstarG hboth p hp
  by_cases hM_ne : M.Nonempty
  · obtain ⟨k_a, hk_a_mem, hk_a_min⟩ := M.exists_min_image Fin.val hM_ne
    obtain ⟨k_b, hk_b_mem, hk_b_max⟩ := M.exists_max_image Fin.val hM_ne
    have hab_le : k_a.1 ≤ k_b.1 := hk_a_min k_b hk_b_mem
    have hpref : ∀ k : ℕ, k < k_a.1 → H.Adj (p.getVert k) (p.getVert (k + 1)) := fun k hk ↦ by
      by_contra hnot; exact absurd (hk_a_min ⟨k, lt_trans hk k_a.isLt⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)) (by dsimp; omega)
    have hsuff : ∀ k : ℕ, k_b.1 + 1 ≤ k → k < p.length →
        H.Adj (p.getVert k) (p.getVert (k + 1)) := fun k hk1 hk2 ↦ by
      by_contra hnot; exact absurd (hk_b_max ⟨k, hk2⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)) (by dsimp; omega)
    obtain ⟨⟨i_L, hi_L_mem⟩, _⟩ :=
      hboth _ _ (p.adj_getVert_succ k_a.isLt) (Finset.mem_filter.mp hk_a_mem).2
    obtain ⟨_, ⟨i_R, hi_R_mem⟩⟩ :=
      hboth _ _ (p.adj_getVert_succ k_b.isLt) (Finset.mem_filter.mp hk_b_mem).2
    have hi_L_cls : i_L ∈ cls :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_a, hk_a_mem, Or.inl hi_L_mem⟩
    have hi_R_cls : i_R ∈ cls :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_b, hk_b_mem, Or.inr hi_R_mem⟩
    obtain ⟨hr_pre, hd_pre⟩ := reachable_of_prefix_adj p (Nat.le_of_lt k_a.isLt) hpref
    obtain ⟨hr_suf, hd_suf⟩ := reachable_of_suffix_adj p (by omega : k_b.1 + 1 ≤ p.length) hsuff
    have hcL1 : H.edist (p.getVert k_a.1) (center i_L) ≤ 1 := by
      rw [edist_comm]; exact hstar i_L _ hi_L_mem
    have hcR1 : H.edist (center i_R) (p.getVert (k_b.1 + 1)) ≤ 1 := hstar i_R _ hi_R_mem
    have hrL := reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hcL1)
    have hdL : H.dist (p.getVert k_a.1) (center i_L) ≤ 1 :=
      Nat.cast_le.mp (hrL.coe_dist_eq_edist.le.trans hcL1)
    have hrR := reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hcR1)
    have hdR : H.dist (center i_R) (p.getVert (k_b.1 + 1)) ≤ 1 :=
      Nat.cast_le.mp (hrR.coe_dist_eq_edist.le.trans hcR1)
    by_cases hLR_eq : i_L = i_R
    · subst hLR_eq
      have ht1 := hr_pre.dist_triangle_left w; have ht2 := hrL.dist_triangle_left w
      have ht3 := hrR.dist_triangle_left w
      exact ⟨H, le_rfl, hHG, hr_pre.trans (hrL.trans (hrR.trans hr_suf)), by omega, @hnoop⟩
    · have hrep_ex : ∀ i ∈ cls, ∃ v : ℕ, k_a.1 ≤ v ∧ v ≤ k_b.1 + 1 ∧ p.getVert v ∈ cluster i := by
        intro i hi; obtain ⟨k, hkM, hki⟩ := (Finset.mem_filter.mp hi).2
        have h1 := hk_a_min k hkM; have h2 := hk_b_max k hkM
        rcases hki with hk0 | hk1
        · exact ⟨k.1, h1, by omega, hk0⟩
        · exact ⟨k.1 + 1, by omega, by omega, hk1⟩
      let repIdx : Fin t → ℕ := fun i ↦
        if i = i_L then k_a.1 else if i = i_R then k_b.1 + 1
        else if hi : i ∈ cls then Classical.choose (hrep_ex i hi) else 0
      have hrep_spec : ∀ i ∈ cls,
          k_a.1 ≤ repIdx i ∧ repIdx i ≤ k_b.1 + 1 ∧ p.getVert (repIdx i) ∈ cluster i := by
        intro i hi; dsimp only [repIdx]; split_ifs with h1 h2
        · subst h1; exact ⟨le_rfl, by omega, hi_L_mem⟩
        · subst h2; exact ⟨by omega, le_rfl, hi_R_mem⟩
        · exact Classical.choose_spec (hrep_ex i hi)
      have hrep_L : repIdx i_L = k_a.1 := by simp [repIdx]
      have hrep_R : repIdx i_R = k_b.1 + 1 := by simp [repIdx, Ne.symm hLR_eq]
      let TightPair (i j : Fin t) : Prop :=
        H.edist (center i) (center j) ≤ G.edist (p.getVert (repIdx i)) (p.getVert (repIdx j)) + 2
      have hTight_symm : ∀ i j : Fin t, TightPair i j ↔ TightPair j i := fun i j ↦ by
        dsimp only [TightPair]; rw [edist_comm (G := H), edist_comm (G := G)]
      let U_pairs := (cls ×ˢ cls).filter (fun q ↦ q.1 < q.2 ∧ ¬ TightPair q.1 q.2)
      have hkb_len : k_b.1 + 1 ≤ p.length := by omega
      by_cases hbuy : cls.card ≤ 2 * U_pairs.card
      · obtain ⟨hHH', hH'G, hrH', hdH', hcard_H'⟩ := buyFullWalk_spec hHG p
        refine ⟨H ⊔ walkSliceGraph p 0 p.length, hHH', hH'G, hrH', by omega,
          fun [Fintype H.edgeSet] [Fintype (H ⊔ walkSliceGraph p 0 p.length).edgeSet] ↦ ?_⟩
        have hpot := clusterPotential_buy_le hHH' hH'G p hp le_sup_right center repIdx U_pairs
          (fun q hq ↦ (Finset.mem_filter.mp hq).2.1)
          (fun q hq ↦ by
            rcases Finset.mem_filter.mp hq with ⟨hq_prod, _, hnotT⟩
            rcases Finset.mem_product.mp hq_prod with ⟨hq1, hq2⟩
            have hr1 := hrep_spec q.1 hq1; have hr2 := hrep_spec q.2 hq2
            refine ⟨hr1.2.1.trans hkb_len, hr2.2.1.trans hkb_len,
              hstar q.1 _ hr1.2.2, ?_, hnotT⟩
            rw [edist_comm]; exact hstar q.2 _ hr2.2.2)
        have hc : (H ⊔ walkSliceGraph p 0 p.length).edgeFinset.card ≤ H.edgeFinset.card + M.card :=
          hcard_H'
        omega
      · have hcLR : H.Reachable (center i_L) (center i_R) ∧
            H.dist (center i_L) (center i_R) ≤ k_b.1 + 1 - k_a.1 + 4 := by
          by_cases hdirect : TightPair i_L i_R
          · obtain ⟨hrd, hdd⟩ := edist_tight_to_dist p hp
              ((hrep_spec i_L hi_L_cls).2.1.trans hkb_len)
              ((hrep_spec i_R hi_R_cls).2.1.trans hkb_len) hdirect
            rw [hrep_L, hrep_R, (dist_getVert_eq_sub p hp (by omega) hkb_len).2] at hdd
            exact ⟨hrd, by omega⟩
          · obtain ⟨m, hm_cls, hLm, hmR⟩ :=
              exists_tight_midpoint hi_L_cls hi_R_cls hLR_eq hTight_symm hdirect hbuy
            obtain ⟨hr1, hd1⟩ := edist_tight_to_dist p hp
              ((hrep_spec i_L hi_L_cls).2.1.trans hkb_len)
              ((hrep_spec m hm_cls).2.1.trans hkb_len) hLm
            obtain ⟨hr2, hd2⟩ := edist_tight_to_dist p hp
              ((hrep_spec m hm_cls).2.1.trans hkb_len)
              ((hrep_spec i_R hi_R_cls).2.1.trans hkb_len) hmR
            obtain ⟨hm1, hm2, _⟩ := hrep_spec m hm_cls
            rw [hrep_L, (dist_getVert_eq_sub p hp hm1 (hm2.trans hkb_len)).2] at hd1
            rw [hrep_R, (dist_getVert_eq_sub p hp hm2 hkb_len).2] at hd2
            have htri := hr1.dist_triangle_left (center i_R)
            exact ⟨hr1.trans hr2, by omega⟩
        have ht1 := hr_pre.dist_triangle_left w; have ht2 := hrL.dist_triangle_left w
        have ht3 := hcLR.1.dist_triangle_left w; have ht4 := hrR.dist_triangle_left w
        have hcd := hcLR.2
        exact ⟨H, le_rfl, hHG, hr_pre.trans (hrL.trans (hcLR.1.trans (hrR.trans hr_suf))),
          by omega, @hnoop⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hM_ne
    have hall : ∀ k : ℕ, k < p.length → H.Adj (p.getVert k) (p.getVert (k + 1)) := by
      intro k hk; by_contra hnot
      have hkM : (⟨k, hk⟩ : Fin p.length) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hM_ne] at hkM; exact Finset.notMem_empty _ hkM
    obtain ⟨hr, hd⟩ := reachable_of_prefix_adj p le_rfl hall
    rw [p.getVert_length] at hr hd
    exact ⟨H, le_rfl, hHG, hr, by omega, @hnoop⟩

private lemma bkmp_fold [Finite V] {G H₀ : SimpleGraph V}
    {t : ℕ} {center : Fin t → V} {cluster : Fin t → Finset V}
    (hstarG : ∀ i : Fin t, ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v)
    (hH₀G : H₀ ≤ G) (hstar₀ : ∀ i : Fin t, ∀ v ∈ cluster i, H₀.edist (center i) v ≤ 1)
    (hboth₀ : ∀ u v : V, G.Adj u v → ¬ H₀.Adj u v →
      (∃ i : Fin t, u ∈ cluster i) ∧ (∃ j : Fin t, v ∈ cluster j)) :
    ∀ L : List (V × V), ∃ H : SimpleGraph V, H₀ ≤ H ∧ H ≤ G ∧
      (∀ q ∈ L, G.Reachable q.1 q.2 → H.Reachable q.1 q.2 ∧ H.dist q.1 q.2 ≤ G.dist q.1 q.2 + 6) ∧
      ∀ [Fintype H₀.edgeSet] [Fintype H.edgeSet],
        H.edgeFinset.card + 8 * clusterPotential G H center ≤
          H₀.edgeFinset.card + 8 * clusterPotential G H₀ center := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro L; induction L with
  | nil =>
    refine ⟨H₀, le_rfl, hH₀G, fun _ h ↦ False.elim (List.not_mem_nil h),
      fun [inst₀ : Fintype H₀.edgeSet] [inst : Fintype H₀.edgeSet] ↦ ?_⟩
    rw [card_edgeFinset_congr inst inst₀]
  | cons q L ih =>
    obtain ⟨H₁, hH₀H₁, hH₁G, hL, hpot₁⟩ := ih
    by_cases hrq : G.Reachable q.1 q.2
    · obtain ⟨H₂, hH₁H₂, hH₂G, hr₂, hd₂, hpot₂⟩ := bkmp_step (H := H₁) hstarG hH₁G
        (fun i v hv ↦ (edist_anti hH₀H₁).trans (hstar₀ i v hv))
        (fun u v huv hnot ↦ hboth₀ u v huv (fun h₀ ↦ hnot (hH₀H₁ h₀))) hrq
      refine ⟨H₂, hH₀H₁.trans hH₁H₂, hH₂G, fun p hp hrp ↦ ?_,
        fun [inst₀ : Fintype H₀.edgeSet] [inst₂ : Fintype H₂.edgeSet] ↦
          (@hpot₂ H₁.fintypeEdgeSet inst₂).trans (@hpot₁ inst₀ H₁.fintypeEdgeSet)⟩
      rcases List.mem_cons.mp hp with rfl | hpL
      · exact ⟨hr₂, hd₂⟩
      · exact ⟨(hL p hpL hrp).1.mono hH₁H₂,
          ((hL p hpL hrp).1.dist_anti hH₁H₂).trans (hL p hpL hrp).2⟩
    · refine ⟨H₁, hH₀H₁, hH₁G, fun p hp hrp ↦ ?_, @hpot₁⟩
      rcases List.mem_cons.mp hp with rfl | hpL
      · exact (hrq hrp).elim
      · exact hL p hpL hrp

/-- **Baswana–Kavitha–Mehlhorn–Pettie (2010) `+6`-additive spanner**: every finite simple graph `G`
on `n = Fintype.card V` vertices admits a `+6`-additive spanner `H ≤ G` with at most
`43 * n ^ (4 / 3)` edges. -/
theorem exists_isAdditiveSpanner_six_card_le (G : SimpleGraph V) [Fintype V] :
    ∃ H : SimpleGraph V, G.IsAdditiveSpanner 6 H ∧ ∀ [Fintype H.edgeSet],
      (H.edgeFinset.card : ℝ) ≤ 43 * (Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) := by
  classical
  let n : ℕ := Fintype.card V
  by_cases hn : n ≤ 1
  · refine ⟨⊥, isAdditiveSpanner_iff.mpr ⟨bot_le, fun u v _ ↦ ?_⟩,
      fun [Fintype (⊥ : SimpleGraph V).edgeSet] ↦ ?_⟩
    · have huv : u = v := (Fintype.card_le_one_iff_subsingleton.mp hn).elim u v
      subst huv; exact ⟨Reachable.refl _, by simp⟩
    · have hempty : (⊥ : SimpleGraph V).edgeFinset = ∅ := by ext e; simp [mem_edgeFinset]
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    let r13 : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    have hr13_ge_one : 1 ≤ r13 := Real.one_le_rpow hn_ge_one (by norm_num)
    let d : ℕ := Nat.ceil r13
    have hd_ge_one : 1 ≤ d := Nat.ceil_pos.mpr (by linarith)
    have hd_ge_r13 : r13 ≤ (d : ℝ) := Nat.le_ceil r13
    have hd_le : (d : ℝ) ≤ 2 * r13 := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r13)]
    obtain ⟨t, center, cluster, H₀, hstarG, _, ht_card, hH₀G, hH₀_card, hstar₀, hboth₀⟩ :=
      G.exists_clusteredCover hd_ge_one
    obtain ⟨H, _, hHG, hspan, hpot_bound⟩ :=
      bkmp_fold hstarG hH₀G hstar₀ hboth₀ (Finset.univ : Finset (V × V)).toList
    refine ⟨H, isAdditiveSpanner_iff.mpr ⟨hHG, fun u v hruv ↦ ?_⟩,
      fun [instH : Fintype H.edgeSet] ↦ ?_⟩
    · obtain ⟨hrH, hdH⟩ := hspan (u, v) (Finset.mem_toList.mpr (Finset.mem_univ (u, v))) hruv
      exact ⟨hrH, by exact_mod_cast hdH⟩
    · have hcard_nat : (@edgeFinset V H instH).card ≤ n + n * d + 40 * (t * t) := by
        have hp := @hpot_bound H₀.fintypeEdgeSet instH
        have hc0 : (@edgeFinset V H₀ H₀.fintypeEdgeSet).card ≤ n + n * d := hH₀_card
        have hp0 := clusterPotential_le G H₀ center; omega
      have ht_real : (t : ℝ) ≤ (n : ℝ) / r13 := by
        rw [le_div_iff₀ (by linarith)]
        have htd := mul_le_mul_of_nonneg_left hd_ge_r13 (Nat.cast_nonneg t)
        have ht_nat : (t : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_card
        linarith
      have hr43_eq : (n : ℝ) * r13 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
        dsimp only [r13]; rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
      have hr13_cube : r13 * r13 * r13 = (n : ℝ) := by
        dsimp only [r13]; rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have hr13_ne : r13 ≠ 0 := by linarith
      have ht2_real : (t : ℝ) * (t : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
        calc (t : ℝ) * (t : ℝ) ≤ ((n : ℝ) / r13) * ((n : ℝ) / r13) :=
              mul_le_mul ht_real ht_real (Nat.cast_nonneg t) (by positivity)
          _ = (n : ℝ) * r13 := by field_simp; nlinarith [hr13_cube]
          _ = (n : ℝ) ^ ((4 : ℝ) / 3) := hr43_eq
      have hn_le_r43 : (n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by rw [← hr43_eq]; nlinarith
      have hnd_le : (n : ℝ) * (d : ℝ) ≤ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
        have h := mul_le_mul_of_nonneg_left hd_le hn_pos.le; linarith
      have h1 := Nat.cast_le (α := ℝ).mpr hcard_nat; push_cast at h1
      change ((@edgeFinset V H instH).card : ℝ) ≤ 43 * (n : ℝ) ^ ((4 : ℝ) / 3); linarith

/-- Existential-constant form of the Baswana–Kavitha–Mehlhorn–Pettie `+6`-additive spanner
theorem. -/
theorem exists_const_isAdditiveSpanner_six_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      ∃ H : SimpleGraph V, G.IsAdditiveSpanner 6 H ∧ ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) :=
  ⟨43, by norm_num, fun _ _ G ↦ G.exists_isAdditiveSpanner_six_card_le⟩

end AdditiveSix

/-! ### Theorem 2: Kavitha `+6`-pairwise additive spanner -/

section PairwiseAdditiveSix

private lemma kavitha_step {G H : SimpleGraph V}
    {t : ℕ} {center : Fin t → V} {cluster : Fin t → Finset V}
    (hstarG : ∀ i : Fin t, ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v)
    (hdisj : ∀ i j : Fin t, i ≠ j → Disjoint (cluster i) (cluster j))
    (hHG : H ≤ G) (hstar : ∀ i : Fin t, ∀ v ∈ cluster i, H.edist (center i) v ≤ 1)
    (hboth : ∀ u v : V, G.Adj u v → ¬ H.Adj u v →
      (∃ i : Fin t, u ∈ cluster i) ∧ (∃ j : Fin t, v ∈ cluster j))
    {a : ℕ} (ha : 1 ≤ a) {s w : V} (hreach : G.Reachable s w) :
    ∃ H' : SimpleGraph V,
      H ≤ H' ∧ H' ≤ G ∧ H'.Reachable s w ∧ H'.dist s w ≤ G.dist s w + 6 ∧
      ∀ [Fintype H.edgeSet] [Fintype H'.edgeSet],
        a * H'.edgeFinset.card + 8 * clusterPotential G H' center ≤
          a * H.edgeFinset.card + 8 * clusterPotential G H center + 16 * a * a := by
  classical
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  let M : Finset (Fin p.length) :=
    Finset.univ.filter (fun k ↦ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
  let cls : Finset (Fin t) := Finset.univ.filter fun i ↦
    ∃ k ∈ M, p.getVert k.1 ∈ cluster i ∨ p.getVert (k.1 + 1) ∈ cluster i
  have hM_card : M.card ≤ 4 * cls.card := missingEdges_card_le_four_mul hstarG hboth p hp
  let r : ℕ := cls.card
  by_cases hr_short : r ≤ 4 * a
  · obtain ⟨hHH', hH'G, hrH', hdH', hcard_H'⟩ := buyFullWalk_spec hHG p
    refine ⟨H ⊔ walkSliceGraph p 0 p.length, hHH', hH'G, hrH', by omega,
      fun [Fintype H.edgeSet] [Fintype (H ⊔ walkSliceGraph p 0 p.length).edgeSet] ↦ ?_⟩
    have hpot := clusterPotential_anti hHH' (G := G) center
    have hc : (H ⊔ walkSliceGraph p 0 p.length).edgeFinset.card ≤ H.edgeFinset.card + 16 * a :=
      hcard_H'.trans (Nat.add_le_add_left (by omega : M.card ≤ 16 * a) _)
    have ha_mul := Nat.mul_le_mul_left a hc
    have ha_dist : a * (H.edgeFinset.card + 16 * a) = a * H.edgeFinset.card + 16 * a * a := by ring
    omega
  · have hr_gt : 4 * a < r := Nat.lt_of_not_ge hr_short
    let vertHits (i : Fin t) : Finset ℕ :=
      (Finset.Iic p.length).filter (fun v ↦ p.getVert v ∈ cluster i)
    have hhits_ne : ∀ i ∈ cls, (vertHits i).Nonempty := by
      intro i hi; obtain ⟨k, _, hki⟩ := (Finset.mem_filter.mp hi).2
      rcases hki with hk0 | hk1
      · exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_of_lt k.isLt), hk0⟩⟩
      · exact ⟨k.1 + 1, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr k.isLt, hk1⟩⟩
    let firstVert (i : Fin t) : ℕ :=
      if hi : i ∈ cls then (vertHits i).min' (hhits_ne i hi) else 0
    have hfv_spec : ∀ i ∈ cls, firstVert i ≤ p.length ∧ p.getVert (firstVert i) ∈ cluster i ∧
        ∀ v ≤ p.length, p.getVert v ∈ cluster i → firstVert i ≤ v ∧ v ≤ firstVert i + 2 := by
      intro i hi
      have hmem : firstVert i ∈ vertHits i := by
        dsimp only [firstVert]; simp only [hi, ↓reduceDIte]; exact Finset.min'_mem _ _
      obtain ⟨hfi_le, hfi_cl⟩ := Finset.mem_filter.mp hmem
      refine ⟨Finset.mem_Iic.mp hfi_le, hfi_cl, fun v hv_len hv_cl ↦ ?_⟩
      have hmin : firstVert i ≤ v := by
        dsimp only [firstVert]; simp only [hi, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hv_len, hv_cl⟩)
      have := star_diameter_two p hp (hstarG i) hmin hv_len hfi_cl hv_cl
      exact ⟨hmin, by omega⟩
    have hfv_inj : Set.InjOn firstVert (cls : Set (Fin t)) := by
      intro i₁ hi₁ i₂ hi₂ heq; by_contra hne
      have hc1 := (hfv_spec i₁ (Finset.mem_coe.mp hi₁)).2.1; rw [heq] at hc1
      exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne) hc1 (hfv_spec i₂ (Finset.mem_coe.mp hi₂)).2.1
    let fvSet : Finset ℕ := cls.image firstVert
    have hfvSet_card : fvSet.card = r := Finset.card_image_of_injOn hfv_inj
    let ordEmb : Fin r ↪o ℕ := fvSet.orderEmbOfFin hfvSet_card
    have hcl_ex : ∀ x : Fin r, ∃ i ∈ cls, firstVert i = ordEmb x := fun x ↦
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem fvSet hfvSet_card x)
    let clAt (x : Fin r) : Fin t := Classical.choose (hcl_ex x)
    have hclAt_spec : ∀ x : Fin r, clAt x ∈ cls ∧ firstVert (clAt x) = ordEmb x :=
      fun x ↦ Classical.choose_spec (hcl_ex x)
    have hclAt_inj : Function.Injective clAt := fun x y hxy ↦
      ordEmb.injective (by rw [← (hclAt_spec x).2, ← (hclAt_spec y).2, hxy])
    have hclAt_surj : ∀ i ∈ cls, ∃ x : Fin r, clAt x = i := by
      intro i hi
      obtain ⟨x, hx⟩ := (Finset.range_orderEmbOfFin fvSet hfvSet_card).symm ▸
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      exact ⟨x, hfv_inj (hclAt_spec x).1 hi (by rw [(hclAt_spec x).2, hx])⟩
    have hord_gap : ∀ x y : Fin r, x.1 ≤ y.1 → ordEmb x + (y.1 - x.1) ≤ ordEmb y := by
      intro x y hxy; obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hxy
      induction m generalizing x with
      | zero => obtain rfl : x = y := Fin.ext (by omega); simp
      | succ m ih =>
        let x' : Fin r := ⟨x.1 + 1, by omega⟩
        have hlt : ordEmb x < ordEmb x' := ordEmb.strictMono (show x < x' from Nat.lt_succ_self x.1)
        have hrec := ih x' (by dsimp [x']; omega) (by dsimp [x']; omega)
        have hsub_eq : y.1 - x'.1 = y.1 - (x.1 + 1) := rfl
        rw [hsub_eq] at hrec; omega
    let Tight (x y : Fin r) : Prop :=
      H.edist (center (clAt x)) (center (clAt y)) ≤
        G.edist (p.getVert (ordEmb x)) (p.getVert (ordEmb y)) + 2
    rcases exists_tight_bridge ha hr_gt Tight with ⟨x, z, y, hxa, haz, hzr, hya, hTxz, hTzy⟩ | hmany
    · let H' := H ⊔ walkSliceGraph p 0 (ordEmb x) ⊔ walkSliceGraph p (ordEmb y) p.length
      have hHH' : H ≤ H' := le_sup_left.trans le_sup_left
      have hH'G : H' ≤ G := sup_le (sup_le hHG (walkSliceGraph_le p 0 (ordEmb x)))
        (walkSliceGraph_le p (ordEmb y) p.length)
      have hx_len : ordEmb x ≤ p.length := (hclAt_spec x).2 ▸ (hfv_spec _ (hclAt_spec x).1).1
      have hz_len : ordEmb z ≤ p.length := (hclAt_spec z).2 ▸ (hfv_spec _ (hclAt_spec z).1).1
      have hy_len : ordEmb y ≤ p.length := (hclAt_spec y).2 ▸ (hfv_spec _ (hclAt_spec y).1).1
      have hxy_lt : ordEmb x < ordEmb z ∧ ordEmb z < ordEmb y :=
        ⟨ordEmb.strictMono (show x < z by change x.1 < z.1; omega),
         ordEmb.strictMono (show z < y by change z.1 < y.1; omega)⟩
      obtain ⟨hr_pre, hd_pre⟩ :=
        walkSliceGraph_dist_le p le_rfl (Nat.zero_le (ordEmb x)) le_rfl hx_len
      obtain ⟨hr_suf, hd_suf⟩ := walkSliceGraph_dist_le p le_rfl hy_len le_rfl le_rfl
      rw [Walk.getVert_zero] at hr_pre hd_pre; rw [p.getVert_length] at hr_suf hd_suf
      have hr1 : H'.Reachable s (p.getVert (ordEmb x)) :=
        hr_pre.mono (le_sup_right.trans le_sup_left)
      have hd1 : H'.dist s (p.getVert (ordEmb x)) ≤ ordEmb x :=
        ((hr_pre.dist_anti (le_sup_right.trans le_sup_left)).trans hd_pre).trans (by omega)
      have hr6 : H'.Reachable (p.getVert (ordEmb y)) w := hr_suf.mono le_sup_right
      have hd6 : H'.dist (p.getVert (ordEmb y)) w ≤ p.length - ordEmb y :=
        (hr_suf.dist_anti le_sup_right).trans hd_suf
      have hc_x : H'.edist (p.getVert (ordEmb x)) (center (clAt x)) ≤ 1 := by
        rw [edist_comm]; exact (edist_anti hHH').trans
          (hstar (clAt x) _ ((hclAt_spec x).2 ▸ (hfv_spec _ (hclAt_spec x).1).2.1))
      have hc_y : H'.edist (center (clAt y)) (p.getVert (ordEmb y)) ≤ 1 :=
        (edist_anti hHH').trans
          (hstar (clAt y) _ ((hclAt_spec y).2 ▸ (hfv_spec _ (hclAt_spec y).1).2.1))
      have hr2 := reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hc_x)
      have hd2 : H'.dist (p.getVert (ordEmb x)) (center (clAt x)) ≤ 1 :=
        Nat.cast_le.mp (hr2.coe_dist_eq_edist.le.trans hc_x)
      have hr5 := reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hc_y)
      have hd5 : H'.dist (center (clAt y)) (p.getVert (ordEmb y)) ≤ 1 :=
        Nat.cast_le.mp (hr5.coe_dist_eq_edist.le.trans hc_y)
      obtain ⟨hr3_H, hd3_H⟩ := edist_tight_to_dist p hp hx_len hz_len hTxz
      obtain ⟨hr4_H, hd4_H⟩ := edist_tight_to_dist p hp hz_len hy_len hTzy
      rw [(dist_getVert_eq_sub p hp hxy_lt.1.le hz_len).2] at hd3_H
      rw [(dist_getVert_eq_sub p hp hxy_lt.2.le hy_len).2] at hd4_H
      have hr3 : H'.Reachable (center (clAt x)) (center (clAt z)) := hr3_H.mono hHH'
      have hd3 : H'.dist (center (clAt x)) (center (clAt z)) ≤ ordEmb z - ordEmb x + 2 :=
        (hr3_H.dist_anti hHH').trans hd3_H
      have hr4 : H'.Reachable (center (clAt z)) (center (clAt y)) := hr4_H.mono hHH'
      have hd4 : H'.dist (center (clAt z)) (center (clAt y)) ≤ ordEmb y - ordEmb z + 2 :=
        (hr4_H.dist_anti hHH').trans hd4_H
      refine ⟨H', hHH', hH'G, hr1.trans (hr2.trans (hr3.trans (hr4.trans (hr5.trans hr6)))), ?_,
        fun [Fintype H.edgeSet] [Fintype H'.edgeSet] ↦ ?_⟩
      · have ht1 := hr1.dist_triangle_left w; have ht2 := hr2.dist_triangle_left w
        have ht3 := hr3.dist_triangle_left w; have ht4 := hr4.dist_triangle_left w
        have ht5 := hr5.dist_triangle_left w; omega
      · have hpot := clusterPotential_anti hHH' (G := G) center
        let M₁ := (Finset.univ : Finset (Fin p.length)).filter
          (fun k ↦ 0 ≤ k.1 ∧ k.1 < ordEmb x ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
        let M₂ := (Finset.univ : Finset (Fin p.length)).filter
          (fun k ↦ ordEmb y ≤ k.1 ∧ k.1 < p.length ∧ ¬ H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)))
        have hc_two : H'.edgeFinset.card ≤ H.edgeFinset.card + M₁.card + M₂.card :=
          card_edgeFinset_sup_two_walkSliceGraph_le (H := H) p 0 (ordEmb x) (ordEmb y) p.length
        let PreCls : Finset (Fin r) := Finset.univ.filter (fun u ↦ u.1 < a)
        have hM₁_sub : M₁ ⊆ PreCls.biUnion (fun u ↦ M₁.filter fun k ↦
            p.getVert k.1 ∈ cluster (clAt u) ∨ p.getVert (k.1 + 1) ∈ cluster (clAt u)) := by
          intro k hk; rcases Finset.mem_filter.mp hk with ⟨_, _, hkx, hnotH⟩
          obtain ⟨⟨i, hi_cl⟩, _⟩ := hboth _ _ (p.adj_getVert_succ k.isLt) hnotH
          have hi_cls : i ∈ cls := Finset.mem_filter.mpr ⟨Finset.mem_univ i, k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnotH⟩, Or.inl hi_cl⟩
          obtain ⟨u, rfl⟩ := hclAt_surj i hi_cls
          have hfv_le : ordEmb u ≤ k.1 := (hclAt_spec u).2 ▸
            ((hfv_spec _ hi_cls).2.2 k.1 (Nat.le_of_lt k.isLt) hi_cl).1
          have hu_lt_x : u.1 < x.1 := by
            by_contra hge
            have := (Nat.le_add_right _ _).trans (hord_gap x u (Nat.le_of_not_lt hge)); omega
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩,
            Finset.mem_filter.mpr ⟨hk, Or.inl hi_cl⟩⟩
        have hPre_card : PreCls.card ≤ a := by
          have hsub : PreCls.image Fin.val ⊆ Finset.range a := fun m hm ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
          simpa [Finset.card_image_of_injective _ Fin.val_injective] using Finset.card_le_card hsub
        have hM₁_card : M₁.card ≤ 4 * a :=
          (Finset.card_le_card hM₁_sub).trans (Finset.card_biUnion_le.trans
            ((Finset.sum_le_sum fun u _ ↦ card_edge_touching_star_le_four p hp (hstarG (clAt u)) _
              (fun k hk ↦ (Finset.mem_filter.mp hk).2)).trans
              (by simpa [mul_comm] using Nat.mul_le_mul_left 4 hPre_card)))
        let SufCls : Finset (Fin r) := Finset.univ.filter (fun u ↦ r - a ≤ u.1 + 2)
        have hM₂_sub : M₂ ⊆ SufCls.biUnion (fun u ↦ M₂.filter fun k ↦
            p.getVert k.1 ∈ cluster (clAt u) ∨ p.getVert (k.1 + 1) ∈ cluster (clAt u)) := by
          intro k hk; rcases Finset.mem_filter.mp hk with ⟨_, hyk, _, hnotH⟩
          obtain ⟨⟨i, hi_cl⟩, _⟩ := hboth _ _ (p.adj_getVert_succ k.isLt) hnotH
          have hi_cls : i ∈ cls := Finset.mem_filter.mpr ⟨Finset.mem_univ i, k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnotH⟩, Or.inl hi_cl⟩
          obtain ⟨u, rfl⟩ := hclAt_surj i hi_cls
          have hk_le_fv : k.1 ≤ ordEmb u + 2 := (hclAt_spec u).2 ▸
            ((hfv_spec _ hi_cls).2.2 k.1 (Nat.le_of_lt k.isLt) hi_cl).2
          have hy_le_u2 : y.1 ≤ u.1 + 2 := by
            by_contra hgt; have := hord_gap u y (by omega); omega
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩,
            Finset.mem_filter.mpr ⟨hk, Or.inl hi_cl⟩⟩
        have hSuf_card : SufCls.card ≤ 3 * a := by
          have hsub : SufCls.image Fin.val ⊆ Finset.Ico (r - a - 2) r := fun m hm ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
            have := (Finset.mem_filter.mp hu).2
            exact Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩
          have hc := (Finset.card_image_of_injective SufCls Fin.val_injective).symm.trans_le
            (Finset.card_le_card hsub)
          rw [Nat.card_Ico] at hc; omega
        have hM₂_card : M₂.card ≤ 12 * a := by
          have hc := (Finset.card_le_card hM₂_sub).trans (Finset.card_biUnion_le.trans
            ((Finset.sum_le_sum fun u _ ↦ card_edge_touching_star_le_four p hp (hstarG (clAt u)) _
              (fun k hk ↦ (Finset.mem_filter.mp hk).2)).trans
              (by simpa [mul_comm] using Nat.mul_le_mul_left 4 hSuf_card)))
          omega
        have ha_mul := Nat.mul_le_mul_left a
          (show H'.edgeFinset.card ≤ H.edgeFinset.card + 16 * a by omega)
        have ha_dist : a * (H.edgeFinset.card + 16 * a) = a * H.edgeFinset.card + 16 * a * a := by
          ring
        omega
    · obtain ⟨hHH', hH'G, hrH', hdH', hcard_H'⟩ := buyFullWalk_spec hHG p
      refine ⟨H ⊔ walkSliceGraph p 0 p.length, hHH', hH'G, hrH', by omega,
        fun [Fintype H.edgeSet] [Fintype (H ⊔ walkSliceGraph p 0 p.length).edgeSet] ↦ ?_⟩
      let U_fin := (Finset.univ : Finset (Fin r × Fin r)).filter
        (fun q ↦ q.1.1 < q.2.1 ∧ ¬ Tight q.1 q.2)
      let pairCl (q : Fin r × Fin r) : Fin t × Fin t :=
        if clAt q.1 < clAt q.2 then (clAt q.1, clAt q.2) else (clAt q.2, clAt q.1)
      let U_cl : Finset (Fin t × Fin t) := U_fin.image pairCl
      have hpairCl_inj : Set.InjOn pairCl (U_fin : Set (Fin r × Fin r)) := by
        intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        have hlt₁ : x₁.1 < y₁.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.1
        have hlt₂ : x₂.1 < y₂.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.1
        dsimp only [pairCl] at heq; split_ifs at heq with hc1 hc2 hc2 <;>
          rcases Prod.mk.inj heq with ⟨hx, hy⟩
        · exact Prod.ext (hclAt_inj hx) (hclAt_inj hy)
        · have := hclAt_inj hx; have := hclAt_inj hy; subst this; omega
        · have := hclAt_inj hx; have := hclAt_inj hy; subst this; omega
        · exact Prod.ext (hclAt_inj hy) (hclAt_inj hx)
      have hUcl_card : U_cl.card = U_fin.card := Finset.card_image_of_injOn hpairCl_inj
      have hpot := clusterPotential_buy_le hHH' hH'G p hp le_sup_right center firstVert U_cl
        (fun qp hqp ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hqp
          have hlt : q.1 ≠ q.2 := ne_of_lt (show q.1 < q.2 from (Finset.mem_filter.mp hq).2.1)
          dsimp only [pairCl]; split_ifs with hc
          · exact hc
          · exact lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm (hclAt_inj.ne hlt)))
        (fun qp hqp ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hqp
          have hnotT := (Finset.mem_filter.mp hq).2.2
          have hs1 := hclAt_spec q.1; have hs2 := hclAt_spec q.2
          have hf1 := hfv_spec _ hs1.1; have hf2 := hfv_spec _ hs2.1
          dsimp only [pairCl]; split_ifs
          · refine ⟨hf1.1, hf2.1, hstar _ _ hf1.2.1, ?_, ?_⟩
            · rw [edist_comm]; exact hstar _ _ hf2.2.1
            · rw [hs1.2, hs2.2]; exact hnotT
          · refine ⟨hf2.1, hf1.1, hstar _ _ hf2.2.1, ?_, ?_⟩
            · rw [edist_comm]; exact hstar _ _ hf1.2.1
            · rw [hs2.2, hs1.2, edist_comm (G := H), edist_comm (G := G)]; exact hnotT)
      have hc : (H ⊔ walkSliceGraph p 0 p.length).edgeFinset.card ≤ H.edgeFinset.card + M.card :=
        hcard_H'
      have har : 4 * a * r ≤ 8 * U_cl.card := by
        rw [hUcl_card]
        have h1 := Nat.mul_le_mul_left a (show 4 * r ≤ 8 * (r - 2 * a) by omega)
        have h2 : 8 * (a * (r - 2 * a)) ≤ 8 * U_fin.card := Nat.mul_le_mul_left 8 hmany
        nlinarith
      have haM : a * M.card ≤ 4 * a * r := by have := Nat.mul_le_mul_left a hM_card; linarith
      have haH' : a * (H ⊔ walkSliceGraph p 0 p.length).edgeFinset.card ≤
          a * H.edgeFinset.card + a * M.card := by
        have := Nat.mul_le_mul_left a hc; linarith [Nat.mul_add a H.edgeFinset.card M.card]
      omega

private lemma kavitha_fold [Finite V] {G H₀ : SimpleGraph V}
    {t : ℕ} {center : Fin t → V} {cluster : Fin t → Finset V}
    (hstarG : ∀ i : Fin t, ∀ v ∈ cluster i, v ≠ center i → G.Adj (center i) v)
    (hdisj : ∀ i j : Fin t, i ≠ j → Disjoint (cluster i) (cluster j))
    (hH₀G : H₀ ≤ G) (hstar₀ : ∀ i : Fin t, ∀ v ∈ cluster i, H₀.edist (center i) v ≤ 1)
    (hboth₀ : ∀ u v : V, G.Adj u v → ¬ H₀.Adj u v →
      (∃ i : Fin t, u ∈ cluster i) ∧ (∃ j : Fin t, v ∈ cluster j))
    {a : ℕ} (ha : 1 ≤ a) :
    ∀ L : List (V × V), ∃ H : SimpleGraph V, H₀ ≤ H ∧ H ≤ G ∧
      (∀ q ∈ L, G.Reachable q.1 q.2 → H.Reachable q.1 q.2 ∧ H.dist q.1 q.2 ≤ G.dist q.1 q.2 + 6) ∧
      ∀ [Fintype H₀.edgeSet] [Fintype H.edgeSet],
        a * H.edgeFinset.card + 8 * clusterPotential G H center ≤
          a * H₀.edgeFinset.card + 8 * clusterPotential G H₀ center + 16 * a * a * L.length := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro L; induction L with
  | nil =>
    refine ⟨H₀, le_rfl, hH₀G, fun _ h ↦ False.elim (List.not_mem_nil h),
      fun [inst₀ : Fintype H₀.edgeSet] [inst : Fintype H₀.edgeSet] ↦ ?_⟩
    rw [card_edgeFinset_congr inst inst₀]; simp
  | cons q L ih =>
    obtain ⟨H₁, hH₀H₁, hH₁G, hL, hpot₁⟩ := ih
    by_cases hrq : G.Reachable q.1 q.2
    · obtain ⟨H₂, hH₁H₂, hH₂G, hr₂, hd₂, hpot₂⟩ := kavitha_step (H := H₁) hstarG hdisj hH₁G
        (fun i v hv ↦ (edist_anti hH₀H₁).trans (hstar₀ i v hv))
        (fun u v huv hnot ↦ hboth₀ u v huv (fun h₀ ↦ hnot (hH₀H₁ h₀))) ha hrq
      refine ⟨H₂, hH₀H₁.trans hH₁H₂, hH₂G, fun p hp hrp ↦ ?_,
        fun [inst₀ : Fintype H₀.edgeSet] [inst₂ : Fintype H₂.edgeSet] ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hpL
        · exact ⟨hr₂, hd₂⟩
        · exact ⟨(hL p hpL hrp).1.mono hH₁H₂,
            ((hL p hpL hrp).1.dist_anti hH₁H₂).trans (hL p hpL hrp).2⟩
      · have hp2 := @hpot₂ H₁.fintypeEdgeSet inst₂; have hp1 := @hpot₁ inst₀ H₁.fintypeEdgeSet
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
    · refine ⟨H₁, hH₀H₁, hH₁G, fun p hp hrp ↦ ?_,
        fun [inst₀ : Fintype H₀.edgeSet] [inst₁ : Fintype H₁.edgeSet] ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hpL
        · exact (hrq hrp).elim
        · exact hL p hpL hrp
      · have hp1 := @hpot₁ inst₀ inst₁
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega

/-- **Kavitha (2017) `+6`-pairwise additive spanner**: for every finite simple graph `G` on
`n = Fintype.card V` vertices and every finite demand set `P : Finset (V × V)`, there exists a
pairwise `+6`-additive spanner `H ≤ G` for `P` with at most `75 * n * |P| ^ (1 / 4)` edges. -/
theorem exists_isPairwiseSpanner_six_card_le (G : SimpleGraph V) [Fintype V]
    (P : Finset (V × V)) :
    ∃ H : SimpleGraph V, G.IsPairwiseSpanner (P : Set (V × V)) (fun d ↦ d + 6) H ∧
      ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤ 75 * (Fintype.card V : ℝ) * (P.card : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  let n : ℕ := Fintype.card V
  let pc : ℕ := P.card
  by_cases htriv : n ≤ 1 ∨ pc = 0
  · refine ⟨⊥, ⟨bot_le, fun q hq _ ↦ ?_⟩, fun [Fintype (⊥ : SimpleGraph V).edgeSet] ↦ ?_⟩
    · rcases htriv with hn | hpc
      · rw [(Fintype.card_le_one_iff_subsingleton.mp hn).elim q.1 q.2]
        exact ⟨Reachable.refl _, by norm_num⟩
      · simp [Finset.card_eq_zero.mp hpc] at hq
    · have hempty : (⊥ : SimpleGraph V).edgeFinset = ∅ := by ext e; simp [mem_edgeFinset]
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · push Not at htriv
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpc_pos : (0 : ℝ) < (pc : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpc_ge_one : (1 : ℝ) ≤ (pc : ℝ) := by exact_mod_cast (show 1 ≤ pc by omega)
    by_cases hlarge : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (pc : ℝ)
    · obtain ⟨H, hspan, hcard⟩ := G.exists_isAdditiveSpanner_six_card_le
      refine ⟨H, ⟨hspan.1, fun q _ hrq ↦ hspan.2 q.1 q.2 hrq⟩,
        fun [instH : Fintype H.edgeSet] ↦ ?_⟩
      have hpow14 : ((n : ℝ) ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 4) ≤ (pc : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hlarge (by norm_num)
      rw [← Real.rpow_mul hn_pos.le, show ((4 : ℝ) / 3) * ((1 : ℝ) / 4) = (1 : ℝ) / 3 by norm_num]
        at hpow14
      have hr43 : (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
      have hle_np : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (n : ℝ) * (pc : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hr43]; exact mul_le_mul_of_nonneg_left hpow14 hn_pos.le
      have hc := @hcard instH
      change ((@edgeFinset V H instH).card : ℝ) ≤ 75 * (n : ℝ) * (pc : ℝ) ^ ((1 : ℝ) / 4)
      have hnp_nn : 0 ≤ (n : ℝ) * (pc : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      nlinarith
    · push Not at hlarge
      let p14 : ℝ := (pc : ℝ) ^ ((1 : ℝ) / 4)
      let p34 : ℝ := (pc : ℝ) ^ ((3 : ℝ) / 4)
      have hp14_ge_one : 1 ≤ p14 := Real.one_le_rpow hpc_ge_one (by norm_num)
      have hp34_pos : 0 < p34 := by positivity
      have hp_prod : p14 * p34 = (pc : ℝ) := by
        dsimp only [p14, p34]; rw [← Real.rpow_add hpc_pos]; norm_num
      have hp14_pow3 : p14 * p14 * p14 = p34 := by
        dsimp only [p14, p34]; rw [← Real.rpow_add hpc_pos, ← Real.rpow_add hpc_pos]; norm_num
      have hp34_lt_n : p34 < (n : ℝ) := by
        have h1 : p34 < ((n : ℝ) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_lt_rpow hpc_pos.le hlarge (by norm_num)
        rw [← Real.rpow_mul hn_pos.le, show ((4 : ℝ) / 3) * ((3 : ℝ) / 4) = 1 by norm_num,
          Real.rpow_one] at h1; exact h1
      have hratio_gt_one : 1 < (n : ℝ) / p34 := (one_lt_div hp34_pos).mpr hp34_lt_n
      let d : ℕ := Nat.ceil p14
      let a : ℕ := Nat.ceil ((n : ℝ) / p34)
      have hd_ge_one : 1 ≤ d := Nat.ceil_pos.mpr (by linarith)
      have ha_ge_one : 1 ≤ a := Nat.ceil_pos.mpr (by linarith)
      have hd_ge : p14 ≤ (d : ℝ) := Nat.le_ceil p14
      have hd_le : (d : ℝ) ≤ 2 * p14 := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ p14)]
      have ha_ge : (n : ℝ) / p34 ≤ (a : ℝ) := Nat.le_ceil _
      have ha_le : (a : ℝ) ≤ 2 * ((n : ℝ) / p34) := by
        linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (n : ℝ) / p34)]
      obtain ⟨t, center, cluster, H₀, hstarG, hdisj, ht_card, hH₀G, hH₀_card, hstar₀, hboth₀⟩ :=
        G.exists_clusteredCover hd_ge_one
      obtain ⟨H, _, hHG, hspan, hpot_bound⟩ :=
        kavitha_fold hstarG hdisj hH₀G hstar₀ hboth₀ ha_ge_one P.toList
      refine ⟨H, ⟨hHG, fun q hq hrq ↦ ?_⟩, fun [instH : Fintype H.edgeSet] ↦ ?_⟩
      · obtain ⟨hrH, hdH⟩ := hspan q (Finset.mem_toList.mpr (Finset.mem_coe.mp hq)) hrq
        refine ⟨hrH, ?_⟩; dsimp only; exact_mod_cast hdH
      · have hlen_P : P.toList.length = pc := Finset.length_toList P
        have hnat : a * (@edgeFinset V H instH).card ≤
            a * (n + n * d) + 40 * (t * t) + 16 * a * a * pc := by
          have hp := @hpot_bound H₀.fintypeEdgeSet instH; rw [hlen_P] at hp
          have hc0 : (@edgeFinset V H₀ H₀.fintypeEdgeSet).card ≤ n + n * d := hH₀_card
          have ham := Nat.mul_le_mul_left a hc0
          have hp0 := clusterPotential_le G H₀ center; omega
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_ge_one
        have hreal_mul : (a : ℝ) * ((@edgeFinset V H instH).card : ℝ) ≤
            (a : ℝ) * ((n : ℝ) + (n : ℝ) * (d : ℝ)) + 40 * ((t : ℝ) * (t : ℝ)) +
              16 * (a : ℝ) * (a : ℝ) * (pc : ℝ) := by
          have hcast := Nat.cast_le (α := ℝ).mpr hnat; push_cast at hcast; linarith
        have ht_real : (t : ℝ) ≤ (n : ℝ) / p14 := by
          rw [le_div_iff₀ (by linarith)]
          have h1 := mul_le_mul_of_nonneg_left hd_ge (Nat.cast_nonneg t)
          have h2 : (t : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_card
          linarith
        have ht2_bound : 40 * ((t : ℝ) * (t : ℝ)) ≤ (a : ℝ) * (40 * (n : ℝ) * p14) := by
          have ht2 : (t : ℝ) * (t : ℝ) ≤ ((n : ℝ) / p14) * ((n : ℝ) / p14) :=
            mul_le_mul ht_real ht_real (Nat.cast_nonneg t) (by positivity)
          have ha_p34 : (n : ℝ) ≤ (a : ℝ) * p34 := (div_le_iff₀ hp34_pos).mp ha_ge
          have ha_n : (n : ℝ) * (n : ℝ) ≤ (a : ℝ) * ((n : ℝ) * p14) * (p14 * p14) := by
            have := mul_le_mul_of_nonneg_right ha_p34 hn_pos.le; nlinarith [hp14_pow3]
          have hkey : ((n : ℝ) / p14) * ((n : ℝ) / p14) ≤ (a : ℝ) * ((n : ℝ) * p14) := by
            rw [div_mul_div_comm]; exact (div_le_iff₀ (by positivity : 0 < p14 * p14)).mpr ha_n
          nlinarith
        have hap34 : (a : ℝ) * p34 ≤ 2 * (n : ℝ) := by
          have h := (le_div_iff₀ hp34_pos).mp (show (a : ℝ) / 2 ≤ (n : ℝ) / p34 by linarith)
          linarith
        have hap_bound : 16 * (a : ℝ) * (pc : ℝ) ≤ 32 * (n : ℝ) * p14 := by
          nlinarith [hp_prod, hap34, hp14_ge_one]
        have hbase_bound : (n : ℝ) + (n : ℝ) * (d : ℝ) ≤ 3 * (n : ℝ) * p14 := by
          have := mul_le_mul_of_nonneg_left hd_le hn_pos.le; nlinarith
        have htot : (a : ℝ) * ((@edgeFinset V H instH).card : ℝ) ≤
            (a : ℝ) * (75 * (n : ℝ) * p14) := by nlinarith
        exact le_of_mul_le_mul_left htot ha_pos

/-- Existential-constant form of Kavitha's `+6`-pairwise additive spanner theorem. -/
theorem exists_const_isPairwiseSpanner_six_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)),
      ∃ H : SimpleGraph V, G.IsPairwiseSpanner (P : Set (V × V)) (fun d ↦ d + 6) H ∧
        ∀ [Fintype H.edgeSet],
          (H.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) * (P.card : ℝ) ^ ((1 : ℝ) / 4) :=
  ⟨75, by norm_num, fun _ _ G P ↦ G.exists_isPairwiseSpanner_six_card_le P⟩

end PairwiseAdditiveSix

/-! ### Non-vacuity `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for `+6`-additive and pairwise `+6`-additive spanners on
`Fin 8` (`K₈` vs `pathGraph 8`): `pathGraph 8` is a strict subgraph of `⊤ : SimpleGraph (Fin 8)`
(`7 < 28` edges) that is a `+6`-additive spanner (hence a pairwise `+6`-additive spanner for every
demand set) with maximum stretch `7 = 1 + 6`, and is NOT a `+5`-additive spanner. -/
theorem exists_nontrivial_isAdditiveSpanner_six_witness :
    ∃ (G H : SimpleGraph (Fin 8)),
      G.IsAdditiveSpanner 6 H ∧ H ≠ G ∧ ¬ G.IsAdditiveSpanner 5 H := by
  let G : SimpleGraph (Fin 8) := ⊤
  let H : SimpleGraph (Fin 8) := pathGraph 8
  have hHG : H ≤ G := fun _ _ h ↦ h.ne
  have hstep : ∀ i : ℕ, (hi : i + 1 < 8) → H.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := fun i hi ↦ by
    simp [H, pathGraph_adj]
  have hreach_le : ∀ a b : ℕ, (ha : a ≤ b) → (hb : b < 8) →
      H.Reachable ⟨a, by omega⟩ ⟨b, hb⟩ ∧ H.dist ⟨a, by omega⟩ ⟨b, hb⟩ ≤ b - a := by
    intro a b ha hb; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
    induction m generalizing a with
    | zero => simp
    | succ m ih =>
      have hadj := hstep a (by omega)
      have hb' : a + 1 + m < 8 := by omega
      obtain ⟨hr, hd⟩ := ih (a + 1) (Nat.le_add_right _ _) hb'
      have heq : (⟨a + 1 + m, hb'⟩ : Fin 8) = ⟨a + (m + 1), hb⟩ :=
        Fin.ext (Nat.add_right_comm a 1 m)
      rw [heq] at hr hd
      have htri := hadj.reachable.dist_triangle_left ⟨a + (m + 1), hb⟩
      have h1 := dist_eq_one_iff_adj.mpr hadj
      exact ⟨hadj.reachable.trans hr, by omega⟩
  have hwalk_lb : ∀ {u v : Fin 8} (p : H.Walk u v), v.val - u.val ≤ p.length := by
    intro u v p; induction p with
    | nil => simp
    | cons hadj _ ih => rw [pathGraph_adj] at hadj; simp only [Walk.length_cons]; omega
  refine ⟨G, H, isAdditiveSpanner_iff.mpr ⟨hHG, fun u v _ ↦ ?_⟩, ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv; exact ⟨Reachable.refl _, by simp⟩
    · have hG1 : G.dist u v = 1 := dist_top_of_ne huv
      by_cases hle : u.val ≤ v.val
      · obtain ⟨hr, hd⟩ := hreach_le u.val v.val hle v.isLt
        refine ⟨hr, ?_⟩; rw [hG1]; have hd7 : H.dist u v ≤ 7 := hd.trans (by omega)
        exact_mod_cast (by omega : H.dist u v ≤ 1 + 6)
      · obtain ⟨hr, hd⟩ := hreach_le v.val u.val (by omega) u.isLt
        refine ⟨hr.symm, ?_⟩; rw [hG1, dist_comm]; have hd7 : H.dist v u ≤ 7 := hd.trans (by omega)
        exact_mod_cast (by omega : H.dist v u ≤ 1 + 6)
  · intro heq
    have hadj : G.Adj 0 7 := by decide
    rw [← heq] at hadj; exact absurd hadj (by simp [H, pathGraph_adj])
  · intro h5; rw [isAdditiveSpanner_iff] at h5
    have hle5 := (h5.2 0 7 (show G.Adj 0 7 by decide).reachable).2
    rw [dist_top_of_ne (by decide : (0 : Fin 8) ≠ 7)] at hle5; push_cast at hle5
    obtain ⟨p, hp⟩ := (hreach_le 0 7 (by omega) (by omega)).1.exists_walk_length_eq_dist
    have hlb : 7 ≤ H.dist 0 7 := by have := hwalk_lb p; simpa [hp] using this
    have h7 : (7 : ℝ) ≤ (H.dist 0 7 : ℝ) := by exact_mod_cast hlb
    linarith

end Witnesses

end SimpleGraph
