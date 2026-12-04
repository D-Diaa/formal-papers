module

public import PaperLib.Combinatorics.SimpleGraph.BrushNumber.Basic
public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Brush Numbers of Disjoint Unions, Standard Graph Families, and Edge Perturbations

This module establishes additivity of `PaperLib.SimpleGraph.brushNumber` across disjoint sums,
finite indexed disjoint unions, and connected components; computes exact closed-form brush numbers
for paths, cycles, stars, and complete graphs; proves the `±1` single-edge perturbation bounds; and
constructs the 6-vertex double-star counterexample witnessing failure of subgraph monotonicity
alongside strict separation between `minDegree` and `brushNumber`.

## Main definitions

- `PaperLib.SimpleGraph.doubleStarSix`

## Main results

- **Disjoint unions and connected components**: `PaperLib.SimpleGraph.brushNumber_sum`,
  `PaperLib.SimpleGraph.brushNumber_sigmaGraph`,
  `PaperLib.SimpleGraph.brushNumber_eq_sum_connectedComponents`.
- **Standard graph families**: `PaperLib.SimpleGraph.brushNumber_pathGraph_of_le_one`,
  `PaperLib.SimpleGraph.brushNumber_pathGraph`, `PaperLib.SimpleGraph.brushNumber_cycleGraph`,
  `PaperLib.SimpleGraph.brushNumber_starGraph`,
  `PaperLib.SimpleGraph.brushNumber_starGraph_sum_unit`,
  `PaperLib.SimpleGraph.brushSum_of_isOrientationOf_top_fin`,
  `PaperLib.SimpleGraph.brushNumber_top_fin`, `PaperLib.SimpleGraph.brushNumber_top`.
- **Single-edge perturbation and non-monotonicity**:
  `PaperLib.SimpleGraph.brushNumber_sup_fromEdgeSet_singleton_le`,
  `PaperLib.SimpleGraph.brushNumber_le_brushNumber_sup_fromEdgeSet_singleton_add_one`,
  `PaperLib.SimpleGraph.isTree_doubleStarSix`, `PaperLib.SimpleGraph.brushNumber_doubleStarSix`,
  `PaperLib.SimpleGraph.brushNumber_doubleStarSix_add_edge`,
  `PaperLib.SimpleGraph.exists_connected_lt_brushNumber_of_lt`,
  `PaperLib.SimpleGraph.minDegree_lt_brushNumber_top_fin_four`.

## References

- M.-E. Messinger, R. J. Nowakowski, and P. Prałat, *Cleaning a network with brushes*,
  Theoretical Computer Science (2008), `zbl:1187.68185`.
- N. Alon, P. Prałat, and N. Wormald, *Cleaning regular graphs with brushes*,
  SIAM Journal on Discrete Mathematics (2008), `doi:10.1137/070703053`.
- R. Diestel, *Graph Theory*, Springer (2025), `doi:10.1007/978-3-662-70107-2`.
-/

public section

open Finset Relation

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Disjoint-Union Additivity and Connected Components -/

section DisjointUnion

private def sumDigraph {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) : Digraph (V ⊕ W) where
  Adj
    | .inl u₁, .inl u₂ => D₁.Adj u₁ u₂
    | .inr w₁, .inr w₂ => D₂.Adj w₁ w₂
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False

private lemma isOrientationOf_sumDigraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {D₁ : Digraph V} {D₂ : Digraph W} (h₁ : D₁.IsOrientationOf G) (h₂ : D₂.IsOrientationOf H) :
    (sumDigraph D₁ D₂).IsOrientationOf (G ⊕g H) := by
  rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext (u₁ | w₁) (u₂ | w₂)
    · exact iff_of_false (fun ⟨ha, hb⟩ ↦ h₁.isOriented.not_adj_symm ha hb) False.elim
    · exact iff_of_false (fun h ↦ h.1) False.elim
    · exact iff_of_false (fun h ↦ h.1) False.elim
    · exact iff_of_false (fun ⟨ha, hb⟩ ↦ h₂.isOriented.not_adj_symm ha hb) False.elim
  · ext (u₁ | w₁) (u₂ | w₂)
    · simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, sum_adj_inl,
        sumDigraph]
      exact ⟨fun h ↦ h.elim h₁.adj_of_adj fun hb ↦ (h₁.adj_of_adj hb).symm, h₁.adj_or_adj_of_adj⟩
    · simp [sumDigraph]
    · simp [sumDigraph]
    · simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, sum_adj_inr,
        sumDigraph]
      exact ⟨fun h ↦ h.elim h₂.adj_of_adj fun hb ↦ (h₂.adj_of_adj hb).symm, h₂.adj_or_adj_of_adj⟩

private lemma isAcyclic_sumDigraph {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) :
    (sumDigraph D₁ D₂).IsAcyclic := by
  have hsplit : ∀ {x y : V ⊕ W}, TransGen (sumDigraph D₁ D₂).Adj x y →
      (∃ u₁ u₂ : V, x = .inl u₁ ∧ y = .inl u₂ ∧ TransGen D₁.Adj u₁ u₂) ∨
        (∃ w₁ w₂ : W, x = .inr w₁ ∧ y = .inr w₂ ∧ TransGen D₂.Adj w₁ w₂) := by
    intro x y ht
    induction ht with
    | @single b hab =>
      cases x <;> cases b
      · exact .inl ⟨_, _, rfl, rfl, .single hab⟩
      · exact hab.elim
      · exact hab.elim
      · exact .inr ⟨_, _, rfl, rfl, .single hab⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨u₁, u₂, rfl, rfl, hu⟩ | ⟨w₁, w₂, rfl, rfl, hw⟩
      · cases c with
        | inl u₃ => exact .inl ⟨u₁, u₃, rfl, rfl, hu.tail hbc⟩
        | inr _ => exact hbc.elim
      · cases c with
        | inl _ => exact hbc.elim
        | inr w₃ => exact .inr ⟨w₁, w₃, rfl, rfl, hw.tail hbc⟩
  intro x hxx
  rcases hsplit hxx with ⟨u₁, u₂, hx₁, hx₂, hu⟩ | ⟨w₁, w₂, hx₁, hx₂, hw⟩
  · obtain rfl : u₁ = u₂ := Sum.inl.inj (hx₁.symm.trans hx₂)
    exact h₁ u₁ hu
  · obtain rfl : w₁ = w₂ := Sum.inr.inj (hx₁.symm.trans hx₂)
    exact h₂ w₁ hw

private lemma brushSum_sumDigraph {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    PaperLib.Digraph.brushSum (sumDigraph D₁ D₂) =
      PaperLib.Digraph.brushSum D₁ + PaperLib.Digraph.brushSum D₂ := by
  have houtL : ∀ u : V, (sumDigraph D₁ D₂).outDegree (.inl u) = D₁.outDegree u := by
    intro u
    rw [_root_.Digraph.outDegree_def, _root_.Digraph.outDegree_def,
      ← Set.ncard_image_of_injective _ (@Sum.inl_injective V W)]
    congr 1; refine Set.ext fun x ↦ ?_; rcases x with v | w <;> simp [sumDigraph]
  have hinL : ∀ u : V, (sumDigraph D₁ D₂).inDegree (.inl u) = D₁.inDegree u := by
    intro u
    rw [_root_.Digraph.inDegree_def, _root_.Digraph.inDegree_def,
      ← Set.ncard_image_of_injective _ (@Sum.inl_injective V W)]
    congr 1; refine Set.ext fun x ↦ ?_; rcases x with v | w <;> simp [sumDigraph]
  have houtR : ∀ w : W, (sumDigraph D₁ D₂).outDegree (.inr w) = D₂.outDegree w := by
    intro w
    rw [_root_.Digraph.outDegree_def, _root_.Digraph.outDegree_def,
      ← Set.ncard_image_of_injective _ (@Sum.inr_injective V W)]
    congr 1; refine Set.ext fun x ↦ ?_; rcases x with u | v <;> simp [sumDigraph]
  have hinR : ∀ w : W, (sumDigraph D₁ D₂).inDegree (.inr w) = D₂.inDegree w := by
    intro w
    rw [_root_.Digraph.inDegree_def, _root_.Digraph.inDegree_def,
      ← Set.ncard_image_of_injective _ (@Sum.inr_injective V W)]
    congr 1; refine Set.ext fun x ↦ ?_; rcases x with u | v <;> simp [sumDigraph]
  rw [PaperLib.Digraph.brushSum_def, Fintype.sum_sum_type, PaperLib.Digraph.brushSum_def,
    PaperLib.Digraph.brushSum_def]
  congr 1
  · exact Finset.sum_congr rfl fun u _ ↦ by
      rw [PaperLib.Digraph.brushImbalance_def, PaperLib.Digraph.brushImbalance_def, houtL, hinL]
  · exact Finset.sum_congr rfl fun w _ ↦ by
      rw [PaperLib.Digraph.brushImbalance_def, PaperLib.Digraph.brushImbalance_def, houtR, hinR]

/-- **Additivity of the brush number over binary disjoint sums**:
`b_r(G ⊕g H) = b_r(G) + b_r(H)`. -/
theorem brushNumber_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    brushNumber (G ⊕g H) = brushNumber G + brushNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D₁, hopt₁⟩ := exists_isOptimalBrushOrientation G
    obtain ⟨hD₁, hacyc₁, hsum₁⟩ := isOptimalBrushOrientation_iff.mp hopt₁
    obtain ⟨D₂, hopt₂⟩ := exists_isOptimalBrushOrientation H
    obtain ⟨hD₂, hacyc₂, hsum₂⟩ := isOptimalBrushOrientation_iff.mp hopt₂
    refine (brushNumber_le_brushSum_of_isAcyclic
      (isOrientationOf_sumDigraph hD₁ hD₂) (isAcyclic_sumDigraph hacyc₁ hacyc₂)).trans_eq ?_
    rw [brushSum_sumDigraph, hsum₁, hsum₂]
  · obtain ⟨D, hopt⟩ := exists_isOptimalBrushOrientation (G ⊕g H)
    obtain ⟨hD, hacyc, hsum⟩ := isOptimalBrushOrientation_iff.mp hopt
    let D₁ : Digraph V := ⟨fun u₁ u₂ ↦ D.Adj (.inl u₁) (.inl u₂)⟩
    let D₂ : Digraph W := ⟨fun w₁ w₂ ↦ D.Adj (.inr w₁) (.inr w₂)⟩
    have hD_eq : D = sumDigraph D₁ D₂ := by
      ext (u₁ | w₁) (u₂ | w₂)
      · rfl
      · exact iff_of_false (fun h ↦ by have := hD.adj_of_adj h; simp at this) False.elim
      · exact iff_of_false (fun h ↦ by have := hD.adj_of_adj h; simp at this) False.elim
      · rfl
    have hD₁ : D₁.IsOrientationOf G := by
      rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext u₁ u₂
        exact iff_of_false (fun ⟨ha, hb⟩ ↦ hD.isOriented.not_adj_symm ha hb) False.elim
      · ext u₁ u₂
        simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, D₁]
        exact ⟨fun h ↦ h.elim (fun ha ↦ sum_adj_inl.mp (hD.adj_of_adj ha))
            (fun hb ↦ (sum_adj_inl.mp (hD.adj_of_adj hb)).symm),
          fun huv ↦ hD.adj_or_adj_of_adj (sum_adj_inl.mpr huv)⟩
    have hD₂ : D₂.IsOrientationOf H := by
      rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext w₁ w₂
        exact iff_of_false (fun ⟨ha, hb⟩ ↦ hD.isOriented.not_adj_symm ha hb) False.elim
      · ext w₁ w₂
        simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, D₂]
        exact ⟨fun h ↦ h.elim (fun ha ↦ sum_adj_inr.mp (hD.adj_of_adj ha))
            (fun hb ↦ (sum_adj_inr.mp (hD.adj_of_adj hb)).symm),
          fun hwv ↦ hD.adj_or_adj_of_adj (sum_adj_inr.mpr hwv)⟩
    have hacyc₁ : D₁.IsAcyclic :=
      _root_.Digraph.Hom.isAcyclic_of_codomain ⟨Sum.inl, fun h ↦ h⟩ hacyc
    have hacyc₂ : D₂.IsAcyclic :=
      _root_.Digraph.Hom.isAcyclic_of_codomain ⟨Sum.inr, fun h ↦ h⟩ hacyc
    rw [← hsum, hD_eq, brushSum_sumDigraph]
    exact Nat.add_le_add (brushNumber_le_brushSum_of_isAcyclic hD₁ hacyc₁)
      (brushNumber_le_brushSum_of_isAcyclic hD₂ hacyc₂)

/-- **Additivity of the brush number over finite indexed disjoint unions**:
`b_r(⨆ i, G i) = ∑ i, b_r(G i)`. -/
theorem brushNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    brushNumber (sigmaGraph G) = ∑ i : ι, brushNumber (G i) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Fintype (U i)] (H : ∀ i, SimpleGraph (U i)),
        brushNumber (sigmaGraph H) = ∑ i : α, brushNumber (H i))
    ?_ ?_ ?_ ι W G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := Iso.brushNumber_eq (sigmaGraphCongrIso e fun i ↦
      (_root_.SimpleGraph.Iso.refl : H (e i) ≃g H (e i)))
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro U _ H
    have hbot : sigmaGraph H = ⊥ := by ext ⟨i, _⟩; exact PEmpty.elim i
    simp [hbot]
  · intro α _ ih U _ H
    rw [Iso.brushNumber_eq (sigmaGraphOptionIso H), brushNumber_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

/-- The brush number of a finite simple graph equals the sum of the brush numbers of its connected
components. -/
theorem brushNumber_eq_sum_connectedComponents {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    brushNumber G = ∑ c : G.ConnectedComponent, brushNumber (G.induce c.supp) := by
  rw [Iso.brushNumber_eq G.connectedComponentSigmaIso, brushNumber_sigmaGraph]
  rfl

end DisjointUnion

/-! ### 2. Exact Brush Numbers of Standard Graph Families -/

section StandardFamilies

/-- For `n ≤ 1`, the path graph `pathGraph n` has no edges and brush number `0`. -/
theorem brushNumber_pathGraph_of_le_one {n : ℕ} (hn : n ≤ 1) :
    brushNumber (pathGraph n) = 0 := by
  rw [brushNumber_eq_zero_iff]
  ext u v
  simp only [pathGraph_adj, bot_adj, iff_false]
  have := u.isLt
  have := v.isLt
  omega

/-- For `2 ≤ n`, the path graph `pathGraph n` on `n` vertices has brush number `1`. -/
theorem brushNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    brushNumber (pathGraph n) = 1 := by
  refine le_antisymm ?_ ?_
  · let ρ := AcyclicOrientation.ofLinearOrder (pathGraph n)
    refine (brushNumber_le_brushSum_of_isAcyclic
      ρ.isOrientationOf ρ.isAcyclic).trans_eq ?_
    have hadj : ∀ u v : Fin n, ρ.toDigraph.Adj u v ↔ u.1 + 1 = v.1 := by
      intro u v
      rw [AcyclicOrientation.ofLinearOrder_adj_iff, pathGraph_adj, Fin.lt_def]
      omega
    have hv0 : PaperLib.Digraph.brushImbalance ρ.toDigraph ⟨0, by omega⟩ = 1 := by
      have hout : ρ.toDigraph.outNeighborSet ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
        ext w
        simp only [_root_.Digraph.mem_outNeighborSet_iff, hadj, Set.mem_singleton_iff, Fin.ext_iff]
        omega
      have hin : ρ.toDigraph.inNeighborSet ⟨0, by omega⟩ = ∅ := by
        ext w
        simp only [_root_.Digraph.mem_inNeighborSet_iff, hadj, Set.mem_empty_iff_false, iff_false]
        omega
      rw [PaperLib.Digraph.brushImbalance_def, _root_.Digraph.outDegree_def,
        _root_.Digraph.inDegree_def, hout, hin, Set.ncard_singleton, Set.ncard_empty]
    have hv_ne : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
        PaperLib.Digraph.brushImbalance ρ.toDigraph k = 0 := by
      intro k hk
      have hkpos : 0 < k.1 := by
        by_contra h0
        refine hk (Fin.ext ?_)
        dsimp only
        omega
      have hin_pos : 0 < ρ.toDigraph.inDegree k :=
        _root_.Digraph.inDegree_pos_iff.mpr
          ⟨⟨k.1 - 1, by omega⟩, (hadj _ _).mpr (by dsimp only; omega)⟩
      have hout_le : ρ.toDigraph.outDegree k ≤ 1 := by
        by_cases hkn : k.1 + 1 < n
        · have hsub : ρ.toDigraph.outNeighborSet k ⊆ {⟨k.1 + 1, hkn⟩} := by
            intro w hw; rw [Set.mem_singleton_iff]; exact Fin.ext ((hadj k w).mp hw).symm
          exact (_root_.Digraph.outDegree_def _ _).trans_le
            ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _))
        · have hemp : ρ.toDigraph.outNeighborSet k = ∅ := by
            ext w
            simp only [_root_.Digraph.mem_outNeighborSet_iff, hadj, Set.mem_empty_iff_false,
              iff_false]
            have := w.isLt; omega
          rw [_root_.Digraph.outDegree_def, hemp, Set.ncard_empty]; omega
      rw [PaperLib.Digraph.brushImbalance_def]
      omega
    rw [PaperLib.Digraph.brushSum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      hv0, Finset.sum_eq_zero fun k hk ↦ hv_ne k (Finset.ne_of_mem_erase hk), add_zero]
  · have hne : pathGraph n ≠ ⊥ := by
      intro hbot
      have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (.inl rfl)
      rw [hbot] at hadj
      exact hadj
    have hnz : brushNumber (pathGraph n) ≠ 0 := mt brushNumber_eq_zero_iff.mp hne
    omega

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` on `n` vertices has brush number `2`. -/
theorem brushNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    brushNumber (cycleGraph n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  refine le_antisymm ?_ ?_
  · let ρ := AcyclicOrientation.ofLinearOrder (cycleGraph (m + 3))
    refine (brushNumber_le_brushSum_of_isAcyclic
      ρ.isOrientationOf ρ.isAcyclic).trans_eq ?_
    have hdeg : ∀ v : Fin (m + 3), ρ.toDigraph.outDegree v + ρ.toDigraph.inDegree v = 2 :=
      fun v ↦ (ρ.isOrientationOf.outDegree_add_inDegree v).trans cycleGraph_degree_three_le
    have hv0 : PaperLib.Digraph.brushImbalance ρ.toDigraph 0 = 2 := by
      have hin0 : ρ.toDigraph.inDegree 0 = 0 :=
        _root_.Digraph.inDegree_eq_zero_iff.mpr fun u hu ↦
          Nat.not_lt_zero u.1 (Fin.lt_def.mp ((AcyclicOrientation.ofLinearOrder_adj_iff _ _ _).mp
            hu).2)
      have hd0 := hdeg 0
      rw [PaperLib.Digraph.brushImbalance_def]
      omega
    have hv_ne : ∀ v : Fin (m + 3), v ≠ 0 →
        PaperLib.Digraph.brushImbalance ρ.toDigraph v = 0 := by
      intro v hv
      have hvpos : 0 < v.1 := Fin.pos_iff_ne_zero.mpr hv
      let u : Fin (m + 3) := ⟨v.1 - 1, by omega⟩
      have huv_path : (pathGraph (m + 3)).Adj u v :=
        pathGraph_adj.mpr (.inl (by dsimp only [u]; omega))
      have huv_D : ρ.toDigraph.Adj u v :=
        (AcyclicOrientation.ofLinearOrder_adj_iff _ u v).mpr
          ⟨pathGraph_le_cycleGraph huv_path, Fin.lt_def.mpr (by dsimp only [u]; omega)⟩
      have hin_pos : 0 < ρ.toDigraph.inDegree v := _root_.Digraph.inDegree_pos_iff.mpr ⟨u, huv_D⟩
      have hdv := hdeg v
      rw [PaperLib.Digraph.brushImbalance_def]
      omega
    rw [PaperLib.Digraph.brushSum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 3))),
      hv0, Finset.sum_eq_zero fun v hv ↦ hv_ne v (Finset.ne_of_mem_erase hv), add_zero]
  · have hmin : 2 ≤ (cycleGraph (m + 3)).minDegree :=
      le_minDegree_of_forall_le_degree _ 2 fun v ↦ cycleGraph_degree_three_le.ge
    exact hmin.trans (minDegree_le_brushNumber (cycleGraph (m + 3)))

private lemma brushSum_isOrientationOf_starGraph {V : Type*} [Fintype V] {r : V}
    {D : Digraph V} (hD : D.IsOrientationOf (starGraph r)) :
    PaperLib.Digraph.brushSum D = (D.outDegree r - D.inDegree r) + D.inDegree r := by
  classical
  rw [PaperLib.Digraph.brushSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    PaperLib.Digraph.brushImbalance_def]
  congr 1
  have hterm : ∀ v ∈ Finset.univ.erase r,
      PaperLib.Digraph.brushImbalance D v = if D.Adj v r then 1 else 0 := by
    intro v hv
    have hne : v ≠ r := Finset.ne_of_mem_erase hv
    have hdeg1 : D.outDegree v + D.inDegree v = 1 :=
      (hD.outDegree_add_inDegree v).trans (degree_starGraph_of_ne_center hne)
    by_cases hvr : D.Adj v r
    · have hout_pos : 0 < D.outDegree v := _root_.Digraph.outDegree_pos_iff.mpr ⟨r, hvr⟩
      rw [ite_eq_left hvr, PaperLib.Digraph.brushImbalance_def]; omega
    · have hadj : (starGraph r).Adj v r := starGraph_center_adj' hne.symm
      have hrv : D.Adj r v := (hD.adj_or_adj_of_adj hadj).resolve_left hvr
      have hin_pos : 0 < D.inDegree v := _root_.Digraph.inDegree_pos_iff.mpr ⟨r, hrv⟩
      rw [ite_eq_right hvr, PaperLib.Digraph.brushImbalance_def]; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.card_filter, D.inDegree_eq_card_filter r]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
    and_iff_right_iff_imp]
  rintro hvr rfl
  exact hD.isLoopless v hvr

/-- The star graph `starGraph r` on a finite vertex type `V` centered at `r : V` (having
`k = Fintype.card V - 1` leaves) has brush number `Fintype.card V / 2 = (k + 1) / 2`. -/
theorem brushNumber_starGraph {V : Type*} [Fintype V] (r : V) :
    brushNumber (starGraph r) = Fintype.card V / 2 := by
  classical
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  refine le_antisymm ?_ ?_
  · set n := Fintype.card V
    let m : Fin n := ⟨n / 2, Nat.div_lt_self (by omega) (by decide)⟩
    let e₀ : V ≃ Fin n := Fintype.equivFin V
    let σ : V ≃ Fin n := e₀.trans (Equiv.swap (e₀ r) m)
    have hσr : σ r = m := by simp [σ]
    let ρ := AcyclicOrientation.ofEquivFin (starGraph r) σ
    refine (brushNumber_le_brushSum_of_isAcyclic
      ρ.isOrientationOf ρ.isAcyclic).trans_eq ?_
    rw [brushSum_isOrientationOf_starGraph ρ.isOrientationOf]
    have hin : ρ.toDigraph.inDegree r = n / 2 := by
      rw [ρ.toDigraph.inDegree_eq_card_filter r]
      have hiff : ∀ v : V, ρ.toDigraph.Adj v r ↔ σ v < m := by
        intro v
        rw [AcyclicOrientation.ofEquivFin_adj_iff, hσr]
        refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨starGraph_center_adj' ?_, hlt⟩⟩
        rintro rfl
        exact lt_irrefl m (hσr ▸ hlt)
      have hbij : (Finset.univ.filter fun v : V ↦ ρ.toDigraph.Adj v r).card =
          (Finset.univ.filter fun i : Fin n ↦ i < m).card := by
        refine Finset.card_bij (fun v _ ↦ σ v)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff v).mp
            (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hiff _).mpr (by simpa using (Finset.mem_filter.mp hi).2)⟩, σ.apply_symm_apply i⟩)
      have hIio : (Finset.univ.filter fun i : Fin n ↦ i < m) = Finset.Iio m := by
        ext; simp
      rw [hbij, hIio, Fin.card_Iio]
    have hdeg : ρ.toDigraph.outDegree r + ρ.toDigraph.inDegree r = n - 1 :=
      (ρ.isOrientationOf.outDegree_add_inDegree r).trans degree_starGraph_center
    omega
  · obtain ⟨D, hopt⟩ := exists_isOptimalBrushOrientation (starGraph r)
    obtain ⟨hD, -, hsum⟩ := isOptimalBrushOrientation_iff.mp hopt
    rw [← hsum, brushSum_isOrientationOf_starGraph hD]
    have hdeg : D.outDegree r + D.inDegree r = Fintype.card V - 1 :=
      (hD.outDegree_add_inDegree r).trans degree_starGraph_center
    omega

/-- Specialization of `PaperLib.SimpleGraph.brushNumber_starGraph` to the `n`-leaf star graph
`K_{1, n}` on `Fin n ⊕ Unit`: its brush number is `(n + 1) / 2`. -/
theorem brushNumber_starGraph_sum_unit (n : ℕ) :
    brushNumber (starGraph (Sum.inr () : Fin n ⊕ Unit)) = (n + 1) / 2 := by
  rw [brushNumber_starGraph, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

private lemma sum_range_imbalance_eq_sq_div_four :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (n - 1 - 2 * k)) = (n * n) / 4
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [Finset.sum_range_succ']
    have hshift :
        (∑ k ∈ Finset.range (n + 1), (n + 2 - 1 - 2 * (k + 1))) =
          ∑ k ∈ Finset.range (n + 1), (n - 1 - 2 * k) :=
      Finset.sum_congr rfl fun k _ ↦ by omega
    rw [hshift, Finset.sum_range_succ, sum_range_imbalance_eq_sq_div_four n]
    have hlast : n - 1 - 2 * n = 0 := by omega
    have hstep : (n * n) / 4 + 0 + (n + 2 - 1 - 2 * 0) = ((n + 2) * (n + 2)) / 4 := by
      have : (n + 2) * (n + 2) = n * n + 4 * (n + 1) := by ring
      omega
    rw [hlast]
    exact hstep

/-- Every acyclic orientation `D` of the complete graph `⊤ : SimpleGraph (Fin n)` is a transitive
tournament with `PaperLib.Digraph.brushSum D = (n * n) / 4`. -/
theorem brushSum_of_isOrientationOf_top_fin {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin n))) (hacyc : D.IsAcyclic) :
    PaperLib.Digraph.brushSum D = (n * n) / 4 := by
  let T : Digraph (Fin n) := (AcyclicOrientation.ofLinearOrder (⊤ : SimpleGraph (Fin n))).toDigraph
  have hT_adj : ∀ i j : Fin n, T.Adj i j ↔ i < j := by
    intro i j
    rw [AcyclicOrientation.ofLinearOrder_adj_iff, top_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  obtain ⟨σ₀, hσ₀⟩ := _root_.Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  let σ : Fin n ≃ Fin n := σ₀.trans (finCongr (Fintype.card_fin n))
  have hσ_lt : ∀ {u v : Fin n}, D.Adj u v → σ u < σ v := fun huv ↦
    Fin.lt_def.mpr (Fin.lt_def.mp (hσ₀ huv))
  let φ : D.Iso T :=
    { toEquiv := σ
      map_rel_iff' := by
        intro u v
        rw [Equiv.coe_fn_mk, hT_adj]
        refine ⟨fun hlt ↦ ?_, hσ_lt⟩
        have hne : u ≠ v := fun heq ↦ lt_irrefl (σ u) (heq ▸ hlt)
        exact (hD.adj_or_adj_of_adj hne).resolve_right fun hvu ↦ lt_asymm hlt (hσ_lt hvu) }
  rw [← PaperLib.Digraph.Iso.brushSum_eq φ, PaperLib.Digraph.brushSum_def]
  have himb : ∀ k : Fin n, PaperLib.Digraph.brushImbalance T k = n - 1 - 2 * k.1 := by
    intro k
    have hin : T.inDegree k = k.1 := by
      have : DecidableRel T.Adj := fun i j ↦ decidable_of_iff (i < j) (hT_adj i j).symm
      rw [T.inDegree_eq_card_filter k]
      have hflt : (Finset.univ.filter fun i : Fin n ↦ T.Adj i k) = Finset.Iio k := by
        ext i; simp [hT_adj]
      rw [hflt, Fin.card_Iio]
    have hdeg : T.outDegree k + T.inDegree k = n - 1 := by
      have := ((AcyclicOrientation.ofLinearOrder
        (⊤ : SimpleGraph (Fin n))).isOrientationOf.outDegree_add_inDegree k)
      simpa using this
    rw [PaperLib.Digraph.brushImbalance_def]
    omega
  calc
    ∑ k : Fin n, PaperLib.Digraph.brushImbalance T k
        = ∑ k : Fin n, (n - 1 - 2 * k.1) := Finset.sum_congr rfl fun k _ ↦ himb k
    _ = ∑ k ∈ Finset.range n, (n - 1 - 2 * k) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ n - 1 - 2 * k) n
    _ = (n * n) / 4 := sum_range_imbalance_eq_sq_div_four n

/-- The complete graph `⊤ : SimpleGraph (Fin n)` has brush number `(n * n) / 4` (`⌊n² / 4⌋`). -/
theorem brushNumber_top_fin (n : ℕ) :
    brushNumber (⊤ : SimpleGraph (Fin n)) = (n * n) / 4 := by
  obtain ⟨D, hopt⟩ := exists_isOptimalBrushOrientation (⊤ : SimpleGraph (Fin n))
  obtain ⟨hD, hacyc, hsum⟩ := isOptimalBrushOrientation_iff.mp hopt
  exact hsum.symm.trans (brushSum_of_isOrientationOf_top_fin hD hacyc)

/-- The complete graph `⊤ : SimpleGraph V` on any finite vertex type `V` has brush number
`(Fintype.card V * Fintype.card V) / 4`. -/
theorem brushNumber_top {V : Type*} [Fintype V] :
    brushNumber (⊤ : SimpleGraph V) = (Fintype.card V * Fintype.card V) / 4 := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    _root_.SimpleGraph.Iso.completeGraph (Fintype.equivFin V)
  rw [Iso.brushNumber_eq e, brushNumber_top_fin]

end StandardFamilies

/-! ### 3. Single-Edge Perturbation Bounds and Failure of Subgraph Monotonicity -/

section PerturbationAndNonMonotonicity

private def insertArc {V : Type*} (D : Digraph V) (a b : V) : Digraph V where
  Adj u w := D.Adj u w ∨ (u = a ∧ w = b)

private lemma outDegree_insertArc_le {V : Type*} [Fintype V] (D : Digraph V) (a b x : V) :
    (x = a → (insertArc D a b).outDegree x ≤ D.outDegree x + 1) ∧
      (x ≠ a → (insertArc D a b).outDegree x = D.outDegree x) := by
  refine ⟨fun hxa ↦ ?_, fun hxa ↦ ?_⟩
  · subst hxa
    have hsub : (insertArc D x b).outNeighborSet x ⊆ insert b (D.outNeighborSet x) := by
      intro w hw
      rcases hw with h | ⟨-, hwb⟩
      · exact Set.mem_insert_of_mem b h
      · subst hwb; exact Set.mem_insert w _
    rw [_root_.Digraph.outDegree_def, _root_.Digraph.outDegree_def]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  · rw [_root_.Digraph.outDegree_def, _root_.Digraph.outDegree_def]
    congr 1; ext w
    simp [insertArc, hxa]

private lemma inDegree_insertArc_eq {V : Type*} [Fintype V] {D : Digraph V} {a b : V}
    (hnadj : ¬ D.Adj a b) (x : V) :
    (x = b → (insertArc D a b).inDegree x = D.inDegree x + 1) ∧
      (x ≠ b → (insertArc D a b).inDegree x = D.inDegree x) := by
  refine ⟨fun hxb ↦ ?_, fun hxb ↦ ?_⟩
  · subst hxb
    have hset : (insertArc D a x).inNeighborSet x = insert a (D.inNeighborSet x) := by
      ext u; simp [insertArc, or_comm]
    rw [_root_.Digraph.inDegree_def, _root_.Digraph.inDegree_def, hset,
      Set.ncard_insert_of_notMem hnadj (Set.toFinite _)]
  · rw [_root_.Digraph.inDegree_def, _root_.Digraph.inDegree_def]
    congr 1; ext u
    simp [insertArc, hxb]

/-- **Single-edge addition upper bound**: adding a single edge `{u, v}` increases `brushNumber G`
by at most `1`. -/
theorem brushNumber_sup_fromEdgeSet_singleton_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    brushNumber (G ⊔ fromEdgeSet {s(u, v)}) ≤ brushNumber G + 1 := by
  set G' := G ⊔ fromEdgeSet {s(u, v)}
  by_cases hsame : u = v ∨ G.Adj u v
  · have hG' : G' = G := by
      ext x y
      simp only [G', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        or_iff_left_iff_imp]
      rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hne⟩
      · exact hsame.elim (fun h ↦ (hne h).elim) id
      · exact hsame.elim (fun h ↦ (hne h.symm).elim) fun h ↦ h.symm
    rw [hG']
    omega
  · push Not at hsame
    rcases hsame with ⟨hne, hnadj⟩
    obtain ⟨D, hopt⟩ := exists_isOptimalBrushOrientation G
    obtain ⟨hD, hacyc, hsum⟩ := isOptimalBrushOrientation_iff.mp hopt
    obtain ⟨σ, hσ⟩ := _root_.Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
    have hex : ∃ a b : V, s(a, b) = s(u, v) ∧ σ a < σ b := by
      rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hgt
      · exact ⟨u, v, rfl, hlt⟩
      · exact ⟨v, u, Sym2.eq_swap, hgt⟩
    obtain ⟨a, b, hsym, hab_lt⟩ := hex
    have hab_ne : a ≠ b := fun heq ↦ lt_irrefl (σ a) (heq ▸ hab_lt)
    have hnadj_ab : ¬ G.Adj a b := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj
      · exact fun h ↦ hnadj h.symm
    have hnD_ab : ¬ D.Adj a b := fun h ↦ hnadj_ab (hD.adj_of_adj h)
    have hnD_ba : ¬ D.Adj b a := fun h ↦ hnadj_ab (hD.adj_of_adj h).symm
    let D' : Digraph V := insertArc D a b
    have hD' : D'.IsOrientationOf G' := by
      rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext x y
        simp only [_root_.Digraph.inf_adj, _root_.Digraph.reverse_adj, _root_.Digraph.bot_adj,
          iff_false, D', insertArc]
        rintro ⟨(hxy | ⟨rfl, rfl⟩), (hyx | ⟨rfl, hba⟩)⟩
        · exact hD.isOriented.not_adj_symm hxy hyx
        · subst hba; exact hnD_ba hxy
        · exact hnD_ba hyx
        · exact hab_ne rfl
      · ext x y
        simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, G', sup_adj,
          fromEdgeSet_adj, Set.mem_singleton_iff, ← hsym, Sym2.eq_iff, D', insertArc]
        constructor
        · rintro ((hxy | ⟨rfl, rfl⟩) | (hyx | ⟨rfl, rfl⟩))
          · exact .inl (hD.adj_of_adj hxy)
          · exact .inr ⟨.inl ⟨rfl, rfl⟩, hab_ne⟩
          · exact .inl (hD.adj_of_adj hyx).symm
          · exact .inr ⟨.inr ⟨rfl, rfl⟩, hab_ne.symm⟩
        · rintro (hxy | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
          · exact (hD.adj_or_adj_of_adj hxy).imp .inl .inl
          · exact .inl (.inr ⟨rfl, rfl⟩)
          · exact .inr (.inr ⟨rfl, rfl⟩)
    have hacyc' : D'.IsAcyclic :=
      _root_.Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨σ, fun x y hxy ↦
        hxy.elim (@hσ x y) fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hab_lt⟩
    refine (brushNumber_le_brushSum_of_isAcyclic hD' hacyc').trans ?_
    classical
    rw [← hsum, PaperLib.Digraph.brushSum_def, PaperLib.Digraph.brushSum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (a := a) _ _ (Finset.mem_univ a)]
    have ha_imb :
        PaperLib.Digraph.brushImbalance D' a ≤ PaperLib.Digraph.brushImbalance D a + 1 := by
      have hout := (outDegree_insertArc_le D a b a).1 rfl
      have hin := (inDegree_insertArc_eq hnD_ab a).2 hab_ne
      rw [PaperLib.Digraph.brushImbalance_def, PaperLib.Digraph.brushImbalance_def]
      dsimp only [D']
      omega
    have hrest : ∀ x ∈ Finset.univ.erase a,
        PaperLib.Digraph.brushImbalance D' x ≤ PaperLib.Digraph.brushImbalance D x := by
      intro x hx
      have hxa : x ≠ a := Finset.ne_of_mem_erase hx
      have hout := (outDegree_insertArc_le D a b x).2 hxa
      rw [PaperLib.Digraph.brushImbalance_def, PaperLib.Digraph.brushImbalance_def, hout]
      rcases eq_or_ne x b with rfl | hxb
      · rw [(inDegree_insertArc_eq hnD_ab x).1 rfl]; omega
      · rw [(inDegree_insertArc_eq hnD_ab x).2 hxb]
    have hsum_erase := Finset.sum_le_sum hrest
    omega

/-- **Single-edge addition lower bound**: adding a single edge `{u, v}` decreases `brushNumber G`
by at most `1`, i.e., `brushNumber G ≤ brushNumber (G ⊔ fromEdgeSet {s(u, v)}) + 1`. -/
theorem brushNumber_le_brushNumber_sup_fromEdgeSet_singleton_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    brushNumber G ≤ brushNumber (G ⊔ fromEdgeSet {s(u, v)}) + 1 := by
  set G' := G ⊔ fromEdgeSet {s(u, v)}
  by_cases hsame : u = v ∨ G.Adj u v
  · have hG' : G' = G := by
      ext x y
      simp only [G', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        or_iff_left_iff_imp]
      rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hne⟩
      · exact hsame.elim (fun h ↦ (hne h).elim) id
      · exact hsame.elim (fun h ↦ (hne h.symm).elim) fun h ↦ h.symm
    rw [hG']
    omega
  · push Not at hsame
    rcases hsame with ⟨hne, hnadj⟩
    obtain ⟨D', hopt'⟩ := exists_isOptimalBrushOrientation G'
    obtain ⟨hD', hacyc', hsum'⟩ := isOptimalBrushOrientation_iff.mp hopt'
    have huvG' : G'.Adj u v := .inr (by simp [hne])
    have hex : ∃ a b : V, s(a, b) = s(u, v) ∧ D'.Adj a b := by
      rcases hD'.adj_or_adj_of_adj huvG' with huvD | hvuD
      · exact ⟨u, v, rfl, huvD⟩
      · exact ⟨v, u, Sym2.eq_swap, hvuD⟩
    obtain ⟨a, b, hsym, habD'⟩ := hex
    have hab_ne : a ≠ b := hD'.isLoopless.ne_of_adj habD'
    have hnadj_ab : ¬ G.Adj a b := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj
      · exact fun h ↦ hnadj h.symm
    let D : Digraph V := ⟨fun x y ↦ D'.Adj x y ∧ ¬ (x = a ∧ y = b)⟩
    have hD'_eq : D' = insertArc D a b := by
      ext x y
      simp only [D, insertArc]
      exact ⟨fun h ↦ (em (x = a ∧ y = b)).elim .inr fun hn ↦ .inl ⟨h, hn⟩,
        fun h ↦ h.elim (fun h₁ ↦ h₁.1) fun ⟨rfl, rfl⟩ ↦ habD'⟩
    have hnD_ab : ¬ D.Adj a b := fun h ↦ h.2 ⟨rfl, rfl⟩
    have hle_DD' : D ≤ D' := fun _ _ h ↦ h.1
    have hD : D.IsOrientationOf G := by
      rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext x y
        exact iff_of_false (fun ⟨ha, hb⟩ ↦ hD'.isOriented.not_adj_symm ha.1 hb.1) False.elim
      · ext x y
        simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, D]
        constructor
        · rintro (⟨hxy, hn⟩ | ⟨hyx, hn⟩)
          · rcases hD'.adj_of_adj hxy with hG | hedge
            · exact hG
            · rw [fromEdgeSet_adj, Set.mem_singleton_iff, ← hsym, Sym2.eq_iff] at hedge
              rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hn ⟨rfl, rfl⟩).elim
              · exact (hD'.isOriented.not_adj_symm habD' hxy).elim
          · rcases hD'.adj_of_adj hyx with hG | hedge
            · exact hG.symm
            · rw [fromEdgeSet_adj, Set.mem_singleton_iff, ← hsym, Sym2.eq_iff] at hedge
              rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hn ⟨rfl, rfl⟩).elim
              · exact (hD'.isOriented.not_adj_symm habD' hyx).elim
        · intro hxy
          have hpair : ¬ (x = a ∧ y = b) ∧ ¬ (y = a ∧ x = b) :=
            ⟨fun ⟨rfl, rfl⟩ ↦ hnadj_ab hxy, fun ⟨rfl, rfl⟩ ↦ hnadj_ab hxy.symm⟩
          exact (hD'.adj_or_adj_of_adj (.inl hxy)).imp
            (fun h ↦ ⟨h, hpair.1⟩) (fun h ↦ ⟨h, hpair.2⟩)
    have hacyc : D.IsAcyclic := hacyc'.anti hle_DD'
    refine (brushNumber_le_brushSum_of_isAcyclic hD hacyc).trans ?_
    classical
    rw [← hsum', PaperLib.Digraph.brushSum_def, PaperLib.Digraph.brushSum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase (a := b) _ _ (Finset.mem_univ b)]
    have hout_all : ∀ x : V, D.outDegree x ≤ D'.outDegree x :=
      fun x ↦ _root_.Digraph.outDegree_mono hle_DD' x
    have hb_imb : PaperLib.Digraph.brushImbalance D b ≤ PaperLib.Digraph.brushImbalance D' b + 1 :=
      by
      have hout := hout_all b
      have hin : D'.inDegree b = D.inDegree b + 1 := by
        have h := (inDegree_insertArc_eq (D := D) hnD_ab b).1 rfl
        rwa [← hD'_eq] at h
      rw [PaperLib.Digraph.brushImbalance_def, PaperLib.Digraph.brushImbalance_def]
      omega
    have hrest : ∀ x ∈ Finset.univ.erase b,
        PaperLib.Digraph.brushImbalance D x ≤ PaperLib.Digraph.brushImbalance D' x := by
      intro x hx
      have hxb : x ≠ b := Finset.ne_of_mem_erase hx
      have hout := hout_all x
      have hin : D'.inDegree x = D.inDegree x := by
        have h := (inDegree_insertArc_eq (D := D) hnD_ab x).2 hxb
        rwa [← hD'_eq] at h
      rw [PaperLib.Digraph.brushImbalance_def, PaperLib.Digraph.brushImbalance_def, ← hin]
      omega
    have hsum_erase := Finset.sum_le_sum hrest
    omega

/-- The 6-vertex connected double-star tree `doubleStarSix` on `Fin 6`, with central edge `{0, 1}`,
leaves `2, 3` adjacent to `0`, and leaves `4, 5` adjacent to `1` (all six vertices have odd degrees
`3, 3, 1, 1, 1, 1`). -/
def doubleStarSix : SimpleGraph (Fin 6) :=
  fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.doubleStarSix`. -/
lemma doubleStarSix_def :
    doubleStarSix = fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)} := by rfl

/-- Explicit adjacency characterization of `PaperLib.SimpleGraph.doubleStarSix`. -/
theorem doubleStarSix_adj (u v : Fin 6) :
    doubleStarSix.Adj u v ↔
      (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
        s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5)) ∧ u ≠ v := by
  simp [doubleStarSix_def, fromEdgeSet_adj, or_assoc]

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.doubleStarSix`. -/
instance instDecidableRelDoubleStarSixAdj : DecidableRel doubleStarSix.Adj :=
  fun u v ↦ decidable_of_iff _ (doubleStarSix_adj u v).symm

/-- `PaperLib.SimpleGraph.doubleStarSix` is connected. -/
theorem connected_doubleStarSix : doubleStarSix.Connected := by
  have hr : ∀ v : Fin 6, doubleStarSix.Reachable v 0 := by
    intro v
    fin_cases v
    · exact .refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩

/-- `PaperLib.SimpleGraph.doubleStarSix` is a tree. -/
theorem isTree_doubleStarSix : doubleStarSix.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_doubleStarSix, ?_⟩
  rw [Nat.card_eq_fintype_card, ← doubleStarSix.edgeFinset_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  have hcard : doubleStarSix.edgeFinset.card = 5 := by decide
  omega

/-- The 6-vertex double-star tree `doubleStarSix` has brush number `3`. -/
theorem brushNumber_doubleStarSix : brushNumber doubleStarSix = 3 := by
  refine le_antisymm ?_ ?_
  · let h : Fin 6 → ℕ := ![2, 3, 0, 1, 4, 5]
    have hadj_sep : ∀ ⦃u v : Fin 6⦄, doubleStarSix.Adj u v → h u < h v ∨ h v < h u := by
      intro u v huv
      have hne : h u ≠ h v := by
        fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
      exact lt_or_gt_of_ne hne
    let ρ := AcyclicOrientation.ofHeight doubleStarSix h hadj_sep
    refine (brushNumber_le_brushSum_of_isAcyclic
      ρ.isOrientationOf ρ.isAcyclic).trans_eq ?_
    have : DecidableRel ρ.toDigraph.Adj :=
      fun u v ↦ decidable_of_iff (doubleStarSix.Adj u v ∧ h u < h v)
        (AcyclicOrientation.ofHeight_adj_iff doubleStarSix h hadj_sep u v).symm
    have hcalc : (∑ v : Fin 6,
        (Finset.card {w : Fin 6 | doubleStarSix.Adj v w ∧ ![2, 3, 0, 1, 4, 5] v <
            ![2, 3, 0, 1, 4, 5] w} -
          Finset.card {u : Fin 6 | doubleStarSix.Adj u v ∧ ![2, 3, 0, 1, 4, 5] u <
            ![2, 3, 0, 1, 4, 5] v})) = 3 := by decide
    rw [PaperLib.Digraph.brushSum_def]
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hcalc
    rw [PaperLib.Digraph.brushImbalance_def, ρ.toDigraph.outDegree_eq_card_filter v,
      ρ.toDigraph.inDegree_eq_card_filter v]
    congr 1 <;> refine congrArg Finset.card (Finset.filter_congr fun w _ ↦ ?_)
    · exact AcyclicOrientation.ofHeight_adj_iff doubleStarSix h hadj_sep v w
    · exact AcyclicOrientation.ofHeight_adj_iff doubleStarSix h hadj_sep w v
  · have hodd := card_odd_degree_le_two_mul_brushNumber doubleStarSix
    have hcard6 : (Finset.univ.filter fun v : Fin 6 ↦ Odd (doubleStarSix.degree v)).card = 6 := by
      have hall : ∀ v : Fin 6, Odd (doubleStarSix.degree v) := by
        intro v
        fin_cases v
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rw [Finset.filter_true_of_mem fun v _ ↦ hall v, Finset.card_univ, Fintype.card_fin]
    omega

/-- **Non-monotonicity of the brush number under edge addition**: adding the single edge `{2, 4}`
between leaves of `doubleStarSix` strictly decreases the brush number from `3` to `2`. -/
theorem brushNumber_doubleStarSix_add_edge :
    brushNumber (doubleStarSix ⊔ fromEdgeSet {s(2, 4)}) = 2 := by
  set G' : SimpleGraph (Fin 6) := doubleStarSix ⊔ fromEdgeSet {s(2, 4)}
  let inst : DecidableRel G'.Adj := fun u v ↦
    decidable_of_iff (doubleStarSix.Adj u v ∨ ((u = 2 ∧ v = 4 ∨ u = 4 ∧ v = 2) ∧ u ≠ v)) <| by
      simp [G', sup_adj, fromEdgeSet_adj]
  refine le_antisymm ?_ ?_
  · let h : Fin 6 → ℕ := ![1, 4, 2, 0, 3, 5]
    have hadj_sep : ∀ ⦃u v : Fin 6⦄, G'.Adj u v → h u < h v ∨ h v < h u := by
      intro u v huv
      have hne : h u ≠ h v := by
        fin_cases u <;> fin_cases v <;>
          first | exact absurd huv (by decide) | decide
      exact lt_or_gt_of_ne hne
    let ρ := AcyclicOrientation.ofHeight G' h hadj_sep
    refine (brushNumber_le_brushSum_of_isAcyclic
      ρ.isOrientationOf ρ.isAcyclic).trans_eq ?_
    have hcalc : (∑ v : Fin 6,
        (Finset.card {w : Fin 6 |
            (doubleStarSix.Adj v w ∨ ((v = 2 ∧ w = 4 ∨ v = 4 ∧ w = 2) ∧ v ≠ w)) ∧
              ![1, 4, 2, 0, 3, 5] v < ![1, 4, 2, 0, 3, 5] w} -
          Finset.card {u : Fin 6 |
            (doubleStarSix.Adj u v ∨ ((u = 2 ∧ v = 4 ∨ u = 4 ∧ v = 2) ∧ u ≠ v)) ∧
              ![1, 4, 2, 0, 3, 5] u < ![1, 4, 2, 0, 3, 5] v})) = 2 := by decide
    have : DecidableRel ρ.toDigraph.Adj :=
      fun u v ↦ decidable_of_iff (G'.Adj u v ∧ h u < h v)
        (AcyclicOrientation.ofHeight_adj_iff G' h hadj_sep u v).symm
    rw [PaperLib.Digraph.brushSum_def]
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hcalc
    rw [PaperLib.Digraph.brushImbalance_def, ρ.toDigraph.outDegree_eq_card_filter v,
      ρ.toDigraph.inDegree_eq_card_filter v]
    congr 1 <;> refine congrArg Finset.card (Finset.filter_congr fun w _ ↦ ?_)
    · simp [ρ, h, G', sup_adj, fromEdgeSet_adj]
    · simp [ρ, h, G', sup_adj, fromEdgeSet_adj]
  · have hodd := @card_odd_degree_le_two_mul_brushNumber _ _ G' inst
    have hcard4 : (Finset.univ.filter fun v : Fin 6 ↦ Odd (@degree _ G' v _)).card ≥ 4 := by
      have hsub : ({0, 1, 3, 5} : Finset (Fin 6)) ⊆
          Finset.univ.filter (fun v : Fin 6 ↦ Odd (@degree _ G' v _)) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      exact (by decide : ({0, 1, 3, 5} : Finset (Fin 6)).card = 4) ▸ Finset.card_le_card hsub
    omega

/-- Explicit witness on `Fin 6` that `PaperLib.SimpleGraph.brushNumber` is not monotone under
spanning subgraph inclusion, even among connected graphs: `G < G'`, `G.Connected`, `G'.Connected`,
yet `brushNumber G' < brushNumber G`. -/
theorem exists_connected_lt_brushNumber_of_lt :
    ∃ G G' : SimpleGraph (Fin 6),
      G < G' ∧ G.Connected ∧ G'.Connected ∧ brushNumber G' < brushNumber G := by
  refine ⟨doubleStarSix, doubleStarSix ⊔ fromEdgeSet {s(2, 4)}, ?_,
    connected_doubleStarSix, connected_doubleStarSix.mono le_sup_left, ?_⟩
  · refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
    have hadj : (doubleStarSix ⊔ fromEdgeSet {s(2, 4)}).Adj 2 4 := .inr (by simp)
    rw [← heq] at hadj
    exact absurd hadj (by decide)
  · rw [brushNumber_doubleStarSix_add_edge, brushNumber_doubleStarSix]
    decide

/-- Strict separation between `minDegree` (which initiates step 1 of brush cleaning) and
`brushNumber` (which cleans the entire graph) on the connected graph `⊤ : SimpleGraph (Fin 4)`:
`minDegree = 3 < 4 = brushNumber`. -/
theorem minDegree_lt_brushNumber_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      2 ≤ Fintype.card (Fin 4) ∧
      (⊤ : SimpleGraph (Fin 4)).minDegree < brushNumber (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨connected_top, by decide, ?_⟩
  have hmin : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by
    refine le_antisymm ?_ ?_
    · exact ((⊤ : SimpleGraph (Fin 4)).minDegree_le_degree 0).trans_eq (by simp)
    · exact le_minDegree_of_forall_le_degree _ 3 fun v ↦ by simp
  rw [hmin, brushNumber_top_fin]
  decide

end PerturbationAndNonMonotonicity

end PaperLib.SimpleGraph
