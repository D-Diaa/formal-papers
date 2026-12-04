module

public import PaperLib.Combinatorics.ObliviousRouting.RackeTree

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit Räcke Decompositions and Witnesses (under standard Lean axioms)

Unconditional (under standard Lean axioms) Räcke decompositions on complete graphs (`⊤`, height `1`,
congestion `2`),
general finite trees (`G.IsTree`, exact congestion `1`), and dyadic path/cycle graphs
(`pathGraph n`, `cycleGraph n`, height `≤ ⌈log₂ n⌉`, congestion `2 ⌈log₂ n⌉`), plus concrete
`[Nontrivial]` positive (`K_4`, `cycleGraph 4`) and negative (`⊥ : SimpleGraph (Fin 2)`) witnesses.

## Main declarations

- Complete graphs: `completeGraphRouting`, `completeGraphRackeDecomposition`,
  `completeGraphRackeDecomposition_{height, isRatioBalanced, isLCALocal, hasHubFlowDecomposition}`,
  `hasRackeDecomposition_top`, `admitsHHRRackeRouting_top`.
- Trees: `IsTree.treePath`, `IsTree.treeSubtree`, `IsTree.treeRouting`,
  `IsTree.treeRackeDecomposition`, `IsTree.exists_rackeDecomposition_congestion_one`.
- Paths & cycles: `SimpleGraph.finInterval`, `SimpleGraph.dyadicIntervals`,
  `SimpleGraph.pathHubFlow`, `SimpleGraph.pathRouting`, `SimpleGraph.dyadicRackeDecomposition`,
  `SimpleGraph.pathGraphRackeDecomposition`, `SimpleGraph.cycleGraphRackeDecomposition`,
  `SimpleGraph.hasRackeDecomposition_pathGraph`, `SimpleGraph.hasRackeDecomposition_cycleGraph`,
  `SimpleGraph.admitsHHRRackeRouting_pathGraph`, `SimpleGraph.admitsHHRRackeRouting_cycleGraph`.
- Witnesses: `SimpleGraph.hasRackeDecomposition_top_fin_four`,
  `SimpleGraph.admitsHHRRackeRouting_top_fin_four`,
  `SimpleGraph.hasRackeDecomposition_cycleGraph_four`,
  `SimpleGraph.admitsHHRRackeRouting_cycleGraph_four`,
  `SimpleGraph.not_hasRackeDecomposition_bot_fin_two`,
  `SimpleGraph.not_admitsHHRRackeRouting_bot_fin_two`.
-/

public section

open Finset Function
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Logarithmic Auxiliary Estimates -/

section LogAux

private lemma one_le_log_add_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) :=
  (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1)
    (by have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith [Real.exp_one_lt_d9]))

private lemma one_le_log_log_add_two {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Real.log (Real.log ((n : ℝ) + 2) + 2) :=
  (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1)
    (by linarith [one_le_log_add_two hn, Real.exp_one_lt_d9]))

private lemma clog_two_le_three_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 3 * Real.log ((n : ℝ) + 2) := by
  have hlog := one_le_log_add_two hn
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hge; push Not at hge
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge; omega
  have hlp : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by positivity)
      (by have : ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
          push_cast at this; linarith)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have : (1 : ℝ) < 2 * Real.log 2 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log ((2 : ℝ) ^ 2) :=
          Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith
  have hpred : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * (1 / 2) ≤ Real.log ((n : ℝ) + 2) :=
    (mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)).trans hlp.le
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hpred; linarith

end LogAux

/-! ### 2. Explicit Construction (under standard Lean axioms) 1: Complete Graphs (`⊤`) -/

section CompleteGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Valiant's 2-hop uniform oblivious routing on `⊤ : SimpleGraph V`. -/
noncomputable def completeGraphRouting (hcard : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).ObliviousRouting where
  flow u v x y := (1 / (Fintype.card V : ℝ)) *
    (((if x = u then 1 else 0) - (if x = v then 1 else 0)) +
      ((if y = v then 1 else 0) - (if y = u then 1 else 0)))
  isUnitFlow u v := by
    have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨⟨fun _ _ ↦ by ring, fun x y hnot ↦ ?_⟩, fun x ↦ ?_⟩
    · simp only [top_adj, not_not] at hnot; subst hnot; ring
    · simp only [flowDiv_def, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, sub_self, add_zero]; field_simp [hne]
  flow_self u := by ext x y; simp
  flow_swap u v := by ext x y; simp only [Pi.neg_apply]; ring

/-- Unconditional height-`1`, congestion-`2` Räcke decomposition for `⊤ : SimpleGraph V`. -/
noncomputable def completeGraphRackeDecomposition (hcard : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).RackeDecomposition where
  clusters := insert Finset.univ (Finset.univ.image fun v : V ↦ ({v} : Finset V))
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hC
    rcases hC with rfl | ⟨v, rfl⟩
    · exact Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    · exact Finset.singleton_nonempty v
  univ_mem _ := Finset.mem_insert_self _ _
  singleton_mem v := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  laminar C₁ hC₁ C₂ hC₂ := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
    rcases hC₁ with rfl | ⟨u, rfl⟩
    · exact Or.inr (Or.inr (Finset.subset_univ C₂))
    · rcases hC₂ with rfl | ⟨v, rfl⟩
      · exact Or.inr (Or.inl (Finset.subset_univ _))
      · by_cases huv : u = v
        · subst huv; exact Or.inr (Or.inl Finset.Subset.rfl)
        · exact Or.inl (Finset.disjoint_singleton.mpr huv)
  routing := completeGraphRouting hcard
  congestion := 2
  congestion_nonneg := by norm_num
  edgeLoad_le D L hD hL hcut x y := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    have hload : (completeGraphRouting hcard).edgeLoad D x y ≤
        (1 / (Fintype.card V : ℝ)) * (cutDemand D {x} + cutDemand D {y}) := by
      rw [ObliviousRouting.edgeLoad_def, ← sum_mul_cut_indicator D {x},
        ← sum_mul_cut_indicator D {y}, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
      have hpt : |(completeGraphRouting hcard).flow u v x y| ≤ (1 / (Fintype.card V : ℝ)) *
          (|(if u ∈ ({x} : Finset V) then (1 : ℝ) else 0) - (if v ∈ ({x} : Finset V) then 1 else 0)|
            + |(if u ∈ ({y} : Finset V) then (1 : ℝ) else 0) -
                (if v ∈ ({y} : Finset V) then 1 else 0)|) := by
        dsimp only [completeGraphRouting]; rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) (by positivity)
        rw [abs_sub_comm (if y = v then (1 : ℝ) else 0)]; simp only [Finset.mem_singleton, eq_comm]
      rw [← abs_sub_indicator_eq_cut {x}, ← abs_sub_indicator_eq_cut {y}]
      exact (mul_le_mul_of_nonneg_left hpt (hD u v)).trans_eq (by ring)
    have hc : ∀ z : V, cutDemand D {z} ≤ L * (Fintype.card V : ℝ) := fun z ↦ by
      have h1 := hcut {z}
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
      have hbd : ((⊤ : SimpleGraph V).edgeBoundaryFinset {z}).card = Fintype.card V - 1 := by
        rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton,
          show (⊤ : SimpleGraph V).neighborFinset z \ {z} = Finset.univ.erase z by
            ext w; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
      rw [hbd] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hL)
    calc (completeGraphRouting hcard).edgeLoad D x y
        ≤ (1 / (Fintype.card V : ℝ)) * (cutDemand D {x} + cutDemand D {y}) := hload
      _ ≤ (1 / (Fintype.card V : ℝ)) * (L * (Fintype.card V : ℝ) + L * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hc x) (hc y)) (by positivity)
      _ = 2 * L := by field_simp [hn_pos.ne']; ring

private lemma mem_completeClusters {hcard : 2 ≤ Fintype.card V} {C : Finset V} :
    C ∈ (completeGraphRackeDecomposition hcard).clusters ↔ C = Finset.univ ∨ ∃ v, C = {v} := by
  simp only [completeGraphRackeDecomposition, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and, eq_comm (a := C)]

/-- The flat complete-graph Räcke decomposition has congestion `2`. -/
@[simp] theorem completeGraphRackeDecomposition_congestion (hcard : 2 ≤ Fintype.card V) :
    (completeGraphRackeDecomposition hcard).congestion = 2 := by
  unfold completeGraphRackeDecomposition; rfl

/-- The flat complete-graph Räcke decomposition has exact height `1`. -/
theorem completeGraphRackeDecomposition_height (hcard : 2 ≤ Fintype.card V) :
    (completeGraphRackeDecomposition hcard).height = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun C hC ↦
      (Finset.card_le_card (t := {Finset.univ}) fun A hA ↦ ?_).trans (by simp)
    rw [Finset.mem_filter, mem_completeClusters] at hA
    rcases hA.1 with rfl | ⟨v, rfl⟩
    · exact Finset.mem_singleton_self _
    · have := Finset.card_pos.mpr ((completeGraphRackeDecomposition hcard).nonempty_of_mem C hC)
      have := Finset.card_lt_card hA.2; simp only [Finset.card_singleton] at this; omega
  · have ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hssub : ({v} : Finset V) ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ by
        have := congrArg Finset.card h; simp only [Finset.card_singleton, Finset.card_univ] at this
        omega⟩
    exact (Finset.one_le_card.mpr ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨(completeGraphRackeDecomposition hcard).univ_mem ⟨v, Finset.mem_univ v⟩, hssub⟩⟩).trans
      ((completeGraphRackeDecomposition hcard).clusterDepth_le_height
        ((completeGraphRackeDecomposition hcard).singleton_mem v))

/-- The flat complete-graph Räcke decomposition is `(3/4)`-ratio-balanced. -/
theorem completeGraphRackeDecomposition_isRatioBalanced (hcard : 2 ≤ Fintype.card V) :
    (completeGraphRackeDecomposition hcard).IsRatioBalanced (3 / 4) := fun C₁ hC₁ C₂ hC₂ hsub ↦ by
  rcases (mem_completeClusters (hcard := hcard)).mp hC₂ with rfl | ⟨v, rfl⟩
  · rcases (mem_completeClusters (hcard := hcard)).mp hC₁ with rfl | ⟨u, rfl⟩
    · exact (hsub.ne rfl).elim
    · simp only [Finset.card_singleton, Nat.cast_one, Finset.card_univ]
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hcard; linarith
  · have := Finset.card_pos.mpr ((completeGraphRackeDecomposition hcard).nonempty_of_mem C₁ hC₁)
    have := Finset.card_lt_card hsub; simp only [Finset.card_singleton] at this; omega

/-- The flat complete-graph Räcke decomposition is LCA-local. -/
theorem completeGraphRackeDecomposition_isLCALocal (hcard : 2 ≤ Fintype.card V) :
    (completeGraphRackeDecomposition hcard).IsLCALocal := fun u v x y hne ↦ by
  set R := completeGraphRackeDecomposition hcard
  by_cases huv : u = v
  · subst huv; exact (hne (by rw [R.routing.flow_self]; rfl)).elim
  · rcases (mem_completeClusters (hcard := hcard)).mp (R.lca_mem u v) with h | ⟨w, hw⟩
    · rw [h]; exact ⟨Finset.mem_univ x, Finset.mem_univ y⟩
    · have hu := R.left_mem_lca u v; have hv := R.right_mem_lca u v
      rw [hw, Finset.mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim

/-- The flat complete-graph Räcke decomposition admits a hub-flow LCA decomposition. -/
theorem completeGraphRackeDecomposition_hasHubFlowDecomposition (hcard : 2 ≤ Fintype.card V) :
    (completeGraphRackeDecomposition hcard).HasHubFlowDecomposition :=
  ⟨fun u _ x y ↦
    (1 / (Fintype.card V : ℝ)) * ((if x = u then 1 else 0) - (if y = u then 1 else 0)),
    fun u v ↦ by
      ext x y; dsimp only [completeGraphRackeDecomposition, completeGraphRouting, Pi.sub_apply]
      ring⟩

/-- Complete graphs on at least `2` vertices admit a height-`1`, congestion-`2` Räcke
decomposition. -/
theorem hasRackeDecomposition_top (hcard : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).HasRackeDecomposition 1 2 :=
  ⟨completeGraphRackeDecomposition hcard, (completeGraphRackeDecomposition_height hcard).le, le_rfl⟩

/-- Complete graphs on at least `2` vertices unconditionally satisfy `AdmitsHHRRackeRouting 2`. -/
theorem admitsHHRRackeRouting_top (hcard : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).AdmitsHHRRackeRouting 2 := by
  have hlog1 := one_le_log_add_two hcard; have hlog2 := one_le_log_log_add_two hcard
  refine ⟨by norm_num, completeGraphRackeDecomposition hcard,
    completeGraphRackeDecomposition_isRatioBalanced hcard,
    completeGraphRackeDecomposition_isLCALocal hcard, ?_, ?_⟩
  · rw [completeGraphRackeDecomposition_height hcard, Nat.cast_one]; linarith
  · change (2 : ℝ) ≤ 2 * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
      Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2)
    have : (1 : ℝ) ≤ (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 := by nlinarith
    nlinarith

end CompleteGraph

/-! ### 3. Explicit Construction (under standard Lean axioms) 2: General Finite Trees (`G.IsTree`)
-/

section TreeRacke
variable {V : Type*}

/-- The unique simple path between `u` and `v` in a tree `G`. -/
noncomputable def IsTree.treePath {G : SimpleGraph V} (hG : G.IsTree) (u v : V) : G.Walk u v :=
  (hG.existsUnique_path u v).choose

private lemma IsTree.treePath_isPath {G : SimpleGraph V} (hG : G.IsTree) (u v : V) :
    (hG.treePath u v).IsPath := (hG.existsUnique_path u v).choose_spec.1

private lemma IsTree.eq_treePath {G : SimpleGraph V} (hG : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p = hG.treePath u v := (hG.existsUnique_path u v).choose_spec.2 p hp

private lemma IsTree.adj_orientation {G : SimpleGraph V} (hG : G.IsTree) (r : V) {x y : V}
    (hadj : G.Adj x y) :
    (hG.treePath x r = Walk.cons hadj (hG.treePath y r) ∧ x ∉ (hG.treePath y r).support) ∨
      (hG.treePath y r = Walk.cons hadj.symm (hG.treePath x r) ∧
        y ∉ (hG.treePath x r).support) := by
  classical
  by_cases hxy : x ∈ (hG.treePath y r).support
  · right
    have hdrop := hG.eq_treePath ((hG.treePath_isPath y r).dropUntil hxy)
    have hyx : y ∉ (hG.treePath x r).support := fun hmem ↦ by
      have hnodup := (hG.treePath_isPath y r).support_nodup
      rw [← Walk.take_spec (hG.treePath y r) hxy, hdrop, Walk.support_append] at hnodup
      have hmt : y ∈ (hG.treePath x r).support.tail := by
        cases hwx : hG.treePath x r with
        | nil => simp [hwx] at hmem; exact (hadj.ne hmem.symm).elim
        | cons _ _ =>
          rw [hwx, Walk.support_cons, List.mem_cons] at hmem
          simpa [hwx] using hmem.resolve_left hadj.ne.symm
      exact (List.nodup_append.mp hnodup).2.2 y (Walk.start_mem_support _) y hmt rfl
    exact ⟨(hG.eq_treePath ((Walk.cons_isPath_iff hadj.symm _).mpr
      ⟨hG.treePath_isPath x r, hyx⟩)).symm, hyx⟩
  · exact Or.inl ⟨(hG.eq_treePath ((Walk.cons_isPath_iff hadj _).mpr
      ⟨hG.treePath_isPath y r, hxy⟩)).symm, hxy⟩

variable [Fintype V]

/-- The rooted subtree of vertices whose unique path to root `r` passes through `w`. -/
noncomputable def IsTree.treeSubtree [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    (r w : V) : Finset V := Finset.univ.filter fun u ↦ w ∈ (hG.treePath u r).support

private lemma IsTree.treeSubtree_laminar [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    (r a b : V) : Disjoint (hG.treeSubtree r a) (hG.treeSubtree r b) ∨
      hG.treeSubtree r a ⊆ hG.treeSubtree r b ∨ hG.treeSubtree r b ⊆ hG.treeSubtree r a := by
  by_cases hdisj : Disjoint (hG.treeSubtree r a) (hG.treeSubtree r b)
  · exact Or.inl hdisj
  · obtain ⟨u, hua, hub⟩ := Finset.not_disjoint_iff.mp hdisj
    have ha := (Finset.mem_filter.mp hua).2; have hb := (Finset.mem_filter.mp hub).2
    have hdrop : ∀ {z w : V} (hw : w ∈ (hG.treePath z r).support),
        (hG.treePath z r).dropUntil w hw = hG.treePath w r := fun hw ↦
      hG.eq_treePath ((hG.treePath_isPath _ r).dropUntil hw)
    have hsub : ∀ {w₁ w₂ : V}, w₂ ∈ (hG.treePath w₁ r).support →
        hG.treeSubtree r w₁ ⊆ hG.treeSubtree r w₂ := fun hmem z hz ↦ by
      have hw₁ := (Finset.mem_filter.mp hz).2; rw [← hdrop hw₁] at hmem
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, Walk.support_dropUntil_subset_support _ hw₁ hmem⟩
    by_cases hba : b ∈ ((hG.treePath u r).dropUntil a ha).support
    · rw [hdrop ha] at hba; exact Or.inr (Or.inl (hsub hba))
    · have hab : a ∈ ((hG.treePath u r).dropUntil b hb).support := by
        have ha' := ha
        rw [← Walk.take_spec (hG.treePath u r) hb, Walk.support_append, List.mem_append] at ha'
        rcases ha' with h1 | h2
        · exfalso
          have hp_eq : (((hG.treePath u r).takeUntil b hb).takeUntil a h1).append
              ((((hG.treePath u r).takeUntil b hb).dropUntil a h1).append
                ((hG.treePath u r).dropUntil b hb)) = hG.treePath u r := by
            rw [Walk.append_assoc, Walk.take_spec, Walk.take_spec]
          have hpath := (hp_eq.symm ▸ hG.treePath_isPath u r).of_append_right
          rw [(hdrop ha).trans (hG.eq_treePath hpath).symm, Walk.support_append,
            List.mem_append] at hba
          exact hba (Or.inl (Walk.end_mem_support _))
        · exact List.mem_of_mem_tail h2
      rw [hdrop hb] at hab; exact Or.inr (Or.inr (hsub hab))

private lemma IsTree.edgeBoundaryFinset_treeSubtree_eq_singleton [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (r : V) {x y : V} (hadj : G.Adj x y)
    (hpath : hG.treePath x r = Walk.cons hadj (hG.treePath y r))
    (hnot : x ∉ (hG.treePath y r).support) :
    G.edgeBoundaryFinset (hG.treeSubtree r x) = {s(x, y)} := by
  have haux : ∀ {a b : V}, G.Adj a b → a ∈ hG.treeSubtree r x → b ∉ hG.treeSubtree r x →
      a = x ∧ b = y := fun {a b} hab ha hb ↦ by
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' : x ∉ (hG.treePath b r).support := fun h ↦
      hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases hG.adj_orientation r hab with ⟨hp, -⟩ | ⟨hp, -⟩
    · rw [hp, Walk.support_cons, List.mem_cons] at ha'
      rcases ha' with rfl | hmem
      · have h1 := hpath.symm.trans hp; cases h1; exact ⟨rfl, rfl⟩
      · exact (hb' hmem).elim
    · have ha_in : a ∈ (hG.treePath b r).support := by rw [hp]; simp [Walk.start_mem_support]
      have hdrop := hG.eq_treePath ((hG.treePath_isPath b r).dropUntil ha_in)
      exact (hb' (Walk.support_dropUntil_subset_support _ ha_in (hdrop.symm ▸ ha'))).elim
  ext e; induction e using Sym2.inductionOn with
  | _ a b =>
    rw [sym2_mem_edgeBoundaryFinset_iff, Finset.mem_singleton]
    refine ⟨?_, fun heq ↦ ?_⟩
    · rintro ⟨hab, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩
      · obtain ⟨rfl, rfl⟩ := haux hab ha hb; rfl
      · obtain ⟨rfl, rfl⟩ := haux hab.symm hb ha; exact Sym2.eq_swap
    · have hxC : x ∈ hG.treeSubtree r x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, Walk.start_mem_support _⟩
      have hyC : y ∉ hG.treeSubtree r x := fun h ↦ hnot (Finset.mem_filter.mp h).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨hxC, hyC⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨hxC, hyC⟩⟩

/-- The canonical unique-path oblivious routing on a finite tree `G`. -/
noncomputable def IsTree.treeRouting [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.ObliviousRouting where
  flow u v := (hG.treePath u v).toUnitFlow
  isUnitFlow u v := (hG.treePath u v).isUnitFlow_toUnitFlow
  flow_self u := by rw [(hG.eq_treePath Walk.IsPath.nil).symm, Walk.toUnitFlow_nil]
  flow_swap u v := by
    rw [← hG.eq_treePath (hG.treePath_isPath u v).reverse, Walk.toUnitFlow_reverse]

/-- Every finite tree admits an exact Räcke decomposition with congestion ratio `1`. -/
noncomputable def IsTree.treeRackeDecomposition [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (r : V) : G.RackeDecomposition where
  clusters := (Finset.univ.image (hG.treeSubtree r)) ∪
    (Finset.univ.image fun v : V ↦ ({v} : Finset V))
  nonempty_of_mem C hC := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, Walk.start_mem_support _⟩⟩
    · exact Finset.singleton_nonempty v
  univ_mem _ := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by
    ext u; simp [IsTree.treeSubtree, Walk.end_mem_support]⟩)
  singleton_mem v := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  laminar C₁ hC₁ C₂ hC₂ := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
    rcases hC₁ with ⟨a, rfl⟩ | ⟨u, rfl⟩
    · rcases hC₂ with ⟨b, rfl⟩ | ⟨v, rfl⟩
      · exact hG.treeSubtree_laminar r a b
      · by_cases hv : v ∈ hG.treeSubtree r a
        · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hv))
        · exact Or.inl (Finset.disjoint_singleton_right.mpr hv)
    · by_cases hu : u ∈ C₂
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hu))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr hu)
  routing := hG.treeRouting
  congestion := 1
  congestion_nonneg := by norm_num
  edgeLoad_le D L hD hL hcut x y := by
    by_cases hadj : G.Adj x y
    · have hload : ∀ {a b : V} (hab : G.Adj a b),
          hG.treePath a r = Walk.cons hab (hG.treePath b r) →
          a ∉ (hG.treePath b r).support → hG.treeRouting.edgeLoad D a b ≤ 1 * L := by
        intro a b hab hp hnot
        set C := hG.treeSubtree r a
        have hbd := hG.edgeBoundaryFinset_treeSubtree_eq_singleton r hab hp hnot
        have haC : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Walk.start_mem_support _⟩
        have hbC : b ∈ Cᶜ := Finset.mem_compl.mpr fun h ↦ hnot (Finset.mem_filter.mp h).2
        have hflow : ∀ u v : V, hG.treeRouting.flow u v a b =
            (if u ∈ C then 1 else 0) - (if v ∈ C then 1 else 0) := fun u v ↦ by
          have hdiv : ∑ z ∈ C, flowDiv (hG.treeRouting.flow u v) z =
              (if u ∈ C then 1 else 0) - (if v ∈ C then 1 else 0) := by
            simp [ObliviousRouting.flowDiv_flow, Finset.sum_sub_distrib]
          rw [← hdiv, sum_flowDiv_subset (hG.treeRouting.isGraphFlow u v).skew C]; symm
          refine (Finset.sum_eq_single a (fun p hpC hpa ↦ Finset.sum_eq_zero fun q hq ↦
            (hG.treeRouting.isGraphFlow u v).eq_zero_of_not_adj fun hpq ↦ ?_)
            (fun h ↦ (h haC).elim)).trans (Finset.sum_eq_single b (fun q hq hqb ↦
              (hG.treeRouting.isGraphFlow u v).eq_zero_of_not_adj fun haq ↦ ?_)
              (fun h ↦ (h hbC).elim))
          · have hm : s(p, q) ∈ G.edgeBoundaryFinset C :=
              sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hpq, Or.inl ⟨hpC, Finset.mem_compl.mp hq⟩⟩
            rw [hbd, Finset.mem_singleton, Sym2.eq_iff] at hm
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hpa rfl
            · exact (Finset.mem_compl.mp hbC) hpC
          · have hm : s(a, q) ∈ G.edgeBoundaryFinset C :=
              sym2_mem_edgeBoundaryFinset_iff.mpr ⟨haq, Or.inl ⟨haC, Finset.mem_compl.mp hq⟩⟩
            rw [hbd, Finset.mem_singleton, Sym2.eq_iff] at hm
            rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
            · exact hqb rfl
            · exact (Finset.mem_compl.mp hq) haC
        have heq : hG.treeRouting.edgeLoad D a b = cutDemand D C := by
          rw [ObliviousRouting.edgeLoad_def, ← sum_mul_cut_indicator D C]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [hflow u v, abs_sub_indicator_eq_cut]
        rw [heq]
        have hc := hcut C (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
        rw [hbd, Finset.card_singleton, Nat.cast_one] at hc; linarith
      rcases hG.adj_orientation r hadj with ⟨hp, hnot⟩ | ⟨hp, hnot⟩
      · exact hload hadj hp hnot
      · rw [hG.treeRouting.edgeLoad_symm]; exact hload hadj.symm hp hnot
    · rw [hG.treeRouting.edgeLoad_eq_zero_of_not_adj D hadj]; linarith

/-- Every finite tree admits an exact Räcke decomposition of congestion ratio `1`. -/
theorem IsTree.exists_rackeDecomposition_congestion_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) : ∃ R : G.RackeDecomposition, R.congestion = 1 :=
  let ⟨r⟩ := hG.connected.nonempty; ⟨hG.treeRackeDecomposition r, rfl⟩

end TreeRacke

/-! ### 4. Explicit Constructions (under standard Lean axioms) 3 & 4: Dyadic Path and Cycle Graphs
-/

section DyadicPathCycle

/-- The half-open interval `{i : Fin n | a ≤ i.val < b}`. -/
@[expose] def finInterval (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a ≤ i.val ∧ i.val < b

/-- Definitional expansion of `SimpleGraph.finInterval`. -/
theorem finInterval_def (n a b : ℕ) :
    finInterval n a b = Finset.univ.filter fun i ↦ a ≤ i.val ∧ i.val < b := rfl

/-- Membership characterization for `SimpleGraph.finInterval`. -/
@[simp, grind =] theorem mem_finInterval {n a b : ℕ} {i : Fin n} :
    i ∈ finInterval n a b ↔ a ≤ i.val ∧ i.val < b := by simp [finInterval_def]

private lemma card_finInterval {n a b : ℕ} (hb : b ≤ n) : (finInterval n a b).card = b - a := by
  rw [← Nat.card_Ico a b]
  exact Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_Ico.mpr (mem_finInterval.mp hi))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_Ico] at hk; omega⟩,
      mem_finInterval.mpr (Finset.mem_Ico.mp hk), rfl⟩)

/-- Recursive midpoint-splitting dyadic interval hierarchy on `[a, a + len) ⊆ Fin n`. -/
def dyadicIntervals (n a len : ℕ) : Finset (Finset (Fin n)) :=
  if _h : len ≤ 1 then if len = 0 then ∅ else {finInterval n a (a + 1)}
  else let m := len / 2
    insert (finInterval n a (a + len))
      (dyadicIntervals n a m ∪ dyadicIntervals n (a + m) (len - m))
termination_by len

private lemma dyadicIntervals_of_two_le {n a len : ℕ} (h : 2 ≤ len) :
    dyadicIntervals n a len = insert (finInterval n a (a + len))
      (dyadicIntervals n a (len / 2) ∪ dyadicIntervals n (a + len / 2) (len - len / 2)) := by
  conv_lhs => unfold dyadicIntervals
  rw [dite_eq_right (by omega)]

private lemma dyadicIntervals_one (n a : ℕ) :
    dyadicIntervals n a 1 = {finInterval n a (a + 1)} := by unfold dyadicIntervals; simp

private lemma dyadicIntervals_root_mem {n a len : ℕ} (hlen : 1 ≤ len) :
    finInterval n a (a + len) ∈ dyadicIntervals n a len := by
  by_cases h2 : 2 ≤ len
  · rw [dyadicIntervals_of_two_le h2]; exact Finset.mem_insert_self _ _
  · obtain rfl : len = 1 := by omega
    rw [dyadicIntervals_one]; exact Finset.mem_singleton_self _

private lemma mem_dyadicIntervals {n a len : ℕ} (hlen : 1 ≤ len) {C : Finset (Fin n)}
    (hC : C ∈ dyadicIntervals n a len) :
    ∃ p q, a ≤ p ∧ p < q ∧ q ≤ a + len ∧ C = finInterval n p q := by
  induction len using Nat.strong_induction_on generalizing a C with
  | ind len ih =>
    by_cases h2 : 2 ≤ len
    · rw [dyadicIntervals_of_two_le h2, Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | hL | hR
      · exact ⟨a, a + len, le_rfl, by omega, le_rfl, rfl⟩
      · obtain ⟨p, q, h1, h2', h3, h4⟩ := ih (len / 2) (by omega) (by omega) hL
        exact ⟨p, q, h1, h2', by omega, h4⟩
      · obtain ⟨p, q, h1, h2', h3, h4⟩ := ih (len - len / 2) (by omega) (by omega) hR
        exact ⟨p, q, by omega, h2', by omega, h4⟩
    · obtain rfl : len = 1 := by omega
      rw [dyadicIntervals_one, Finset.mem_singleton] at hC
      exact ⟨a, a + 1, le_rfl, by omega, le_rfl, hC⟩

private lemma dyadicIntervals_spec {n a len : ℕ} (hlen : 1 ≤ len) (hbound : a + len ≤ n) :
    (∀ i : Fin n, a ≤ i.val ∧ i.val < a + len → {i} ∈ dyadicIntervals n a len) ∧
    (∀ C₁ ∈ dyadicIntervals n a len, ∀ C₂ ∈ dyadicIntervals n a len,
      Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) ∧
    (∀ C₁ ∈ dyadicIntervals n a len, ∀ C₂ ∈ dyadicIntervals n a len,
      C₁ ⊂ C₂ → (C₁.card : ℝ) ≤ (3 / 4 : ℝ) * (C₂.card : ℝ)) ∧
    (∀ C ∈ dyadicIntervals n a len,
      ((dyadicIntervals n a len).filter fun A ↦ C ⊂ A).card ≤ Nat.clog 2 len) ∧
    (∀ k, a ≤ k → k < a + len → ∃ F : Finset (Finset (Fin n)),
      F ⊆ dyadicIntervals n a len ∧ (F : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      F.biUnion id = finInterval n a k ∧ F.card ≤ Nat.clog 2 len) := by
  induction len using Nat.strong_induction_on generalizing a with
  | ind len ih =>
    by_cases h2 : 2 ≤ len
    · set m := len / 2
      obtain ⟨hS_L, hL_L, hB_L, hD_L, hP_L⟩ := ih m (by omega) (a := a) (by omega) (by omega)
      obtain ⟨hS_R, hL_R, hB_R, hD_R, hP_R⟩ :=
        ih (len - m) (by omega) (a := a + m) (by omega) (by omega)
      have hclogR : Nat.clog 2 (len - m) + 1 = Nat.clog 2 len := by
        rw [Nat.clog_of_two_le (by norm_num : 1 < 2) h2]; congr 2; omega
      have hsubL : dyadicIntervals n a m ⊆ dyadicIntervals n a len := fun _ hC ↦ by
        rw [dyadicIntervals_of_two_le h2]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)
      have hsubR' : dyadicIntervals n (a + m) (len - m) ⊆ dyadicIntervals n a len := fun _ hC ↦ by
        rw [dyadicIntervals_of_two_le h2]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)
      have hsubR : ∀ C ∈ dyadicIntervals n a len, C ⊆ finInterval n a (a + len) := by
        intro C hC i hi; obtain ⟨_, _, hp, _, hq, rfl⟩ := mem_dyadicIntervals hlen hC
        rw [mem_finInterval] at hi ⊢; omega
      have hneOf : ∀ C ∈ dyadicIntervals n a len, C.Nonempty := fun C hC ↦ by
        obtain ⟨p, q, _, hpq, hq, rfl⟩ := mem_dyadicIntervals hlen hC
        exact ⟨⟨p, by omega⟩, mem_finInterval.mpr ⟨le_rfl, hpq⟩⟩
      have hdisjLR : ∀ {A B : Finset (Fin n)}, A ∈ dyadicIntervals n a m →
          B ∈ dyadicIntervals n (a + m) (len - m) → Disjoint A B := fun hA hB ↦ by
        obtain ⟨_, _, _, _, hq₁, rfl⟩ := mem_dyadicIntervals (by omega) hA
        obtain ⟨_, _, hp₂, _, _, rfl⟩ := mem_dyadicIntervals (by omega) hB
        rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_finInterval] at hi₁ hi₂; omega
      refine ⟨fun i hi ↦ ?_, fun C₁ h₁ C₂ h₂ ↦ ?_, fun C₁ h₁ C₂ h₂ hsub ↦ ?_,
        fun C hC ↦ ?_, fun k hak hk ↦ ?_⟩
      · by_cases hm : i.val < a + m
        · exact hsubL (hS_L i ⟨hi.1, hm⟩)
        · exact hsubR' (hS_R i ⟨by omega, by omega⟩)
      · have h1' := hsubR C₁ h₁; have h2' := hsubR C₂ h₂
        rw [dyadicIntervals_of_two_le h2, Finset.mem_insert, Finset.mem_union] at h₁ h₂
        rcases h₁ with rfl | h₁L | h₁R
        · exact Or.inr (Or.inr h2')
        · rcases h₂ with rfl | h₂L | h₂R
          · exact Or.inr (Or.inl h1')
          · exact hL_L _ h₁L _ h₂L
          · exact Or.inl (hdisjLR h₁L h₂R)
        · rcases h₂ with rfl | h₂L | h₂R
          · exact Or.inr (Or.inl h1')
          · exact Or.inl (hdisjLR h₂L h₁R).symm
          · exact hL_R _ h₁R _ h₂R
      · obtain ⟨i, hi⟩ := hneOf C₁ h₁; have h2' := hsubR C₂ h₂
        rw [dyadicIntervals_of_two_le h2, Finset.mem_insert, Finset.mem_union] at h₁ h₂
        rcases h₂ with rfl | h₂L | h₂R
        · rw [card_finInterval hbound, show a + len - a = len by omega]
          have hbd_c : C₁.card ≤ len - m := by
            rcases h₁ with rfl | h₁L | h₁R
            · exact (hsub.ne rfl).elim
            · obtain ⟨p, q, hp, _, hq, rfl⟩ := mem_dyadicIntervals (by omega) h₁L
              rw [card_finInterval (by omega)]; omega
            · obtain ⟨p, q, hp, _, hq, rfl⟩ := mem_dyadicIntervals (by omega) h₁R
              rw [card_finInterval (by omega)]; omega
          have : (4 : ℝ) * (C₁.card : ℝ) ≤ 3 * (len : ℝ) := by
            exact_mod_cast (by omega : 4 * C₁.card ≤ 3 * len)
          linarith
        · rcases h₁ with rfl | h₁L | h₁R
          · exact (hsub.not_subset h2').elim
          · exact hB_L _ h₁L _ h₂L hsub
          · exact (Finset.disjoint_left.mp (hdisjLR h₂L h₁R) (hsub.subset hi) hi).elim
        · rcases h₁ with rfl | h₁L | h₁R
          · exact (hsub.not_subset h2').elim
          · exact (Finset.disjoint_left.mp (hdisjLR h₁L h₂R) hi (hsub.subset hi)).elim
          · exact hB_R _ h₁R _ h₂R hsub
      · obtain ⟨i, hi⟩ := hneOf C hC
        have hstep : ∀ {F₁ F₂ : Finset (Finset (Fin n))},
            dyadicIntervals n a len = insert (finInterval n a (a + len)) (F₁ ∪ F₂) →
            (∀ A ∈ F₂, Disjoint C A) →
            ((dyadicIntervals n a len).filter fun A ↦ C ⊂ A).card ≤
              (F₁.filter fun A ↦ C ⊂ A).card + 1 := fun {F₁ F₂} heq hdisj ↦ by
          have hsub : ((dyadicIntervals n a len).filter fun A ↦ C ⊂ A) ⊆
              insert (finInterval n a (a + len)) (F₁.filter fun A ↦ C ⊂ A) := fun A hA ↦ by
            rw [Finset.mem_filter, heq, Finset.mem_insert, Finset.mem_union] at hA
            rw [Finset.mem_insert, Finset.mem_filter]
            rcases hA.1 with rfl | h1 | h2'
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, hA.2⟩
            · exact (Finset.disjoint_left.mp (hdisj A h2') hi (hA.2.subset hi)).elim
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        rw [dyadicIntervals_of_two_le h2, Finset.mem_insert, Finset.mem_union] at hC
        rcases hC with rfl | hL | hR
        · have he : ((dyadicIntervals n a len).filter fun A ↦ finInterval n a (a + len) ⊂ A) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun A hA hlt ↦ hlt.not_subset (hsubR A hA)
          rw [he, Finset.card_empty]; exact Nat.zero_le _
        · exact (hstep (dyadicIntervals_of_two_le h2) fun _ hA ↦ hdisjLR hL hA).trans <|
            (Nat.add_le_add_right (hD_L C hL) 1).trans
              (hclogR ▸ Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
        · exact (hstep (by rw [dyadicIntervals_of_two_le h2, Finset.union_comm]) fun _ hA ↦
            (hdisjLR hA hR).symm).trans ((Nat.add_le_add_right (hD_R C hR) 1).trans hclogR.le)
      · by_cases hkm : k < a + m
        · obtain ⟨F, h1, h2', h3, h4⟩ := hP_L k hak hkm
          exact ⟨F, h1.trans hsubL, h2', h3, h4.trans (Nat.clog_mono_right 2 (by omega))⟩
        · by_cases hkeq : k = a + m
          · subst hkeq
            exact ⟨{finInterval n a (a + m)},
              Finset.singleton_subset_iff.mpr (hsubL (dyadicIntervals_root_mem (by omega))),
              by simp, by simp,
              by rw [Finset.card_singleton]; exact Nat.clog_pos (by norm_num) (by omega)⟩
          · obtain ⟨F', hF'sub, hF'disj, hF'cov, hF'card⟩ := hP_R k (by omega) (by omega)
            set L := finInterval n a (a + m)
            refine ⟨insert L F',
              Finset.insert_subset (hsubL (dyadicIntervals_root_mem (by omega)))
                (hF'sub.trans hsubR'),
              by rw [Finset.coe_insert]; exact hF'disj.insert fun B hB _ ↦
                hdisjLR (dyadicIntervals_root_mem (by omega)) (hF'sub hB),
              by rw [Finset.biUnion_insert, id, hF'cov]; ext i
                 simp only [Finset.mem_union, mem_finInterval, L]; omega,
              (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right hF'card 1).trans hclogR.le)⟩
    · obtain rfl : len = 1 := by omega
      rw [dyadicIntervals_one]
      refine ⟨fun i hi ↦ ?_, fun C₁ h₁ C₂ h₂ ↦ ?_, fun C₁ h₁ C₂ h₂ hsub ↦ ?_, fun C hC ↦ ?_,
        fun k hak hk ↦ ⟨∅, Finset.empty_subset _, by simp, ?_, by simp⟩⟩
      · obtain rfl : a = i.val := by omega
        rw [Finset.mem_singleton]; ext j
        simp only [mem_finInterval, Finset.mem_singleton, Fin.ext_iff]; omega
      · rw [Finset.mem_singleton] at h₁ h₂; subst h₁; subst h₂; exact Or.inr (Or.inl Subset.rfl)
      · rw [Finset.mem_singleton] at h₁ h₂; subst h₁; subst h₂; exact (hsub.ne rfl).elim
      · rw [Finset.mem_singleton] at hC; subst hC; simp
      · ext i; simp only [Finset.biUnion_empty, Finset.notMem_empty, mem_finInterval, false_iff]
        omega

/-- Canonical hub flow pushing one unit from `u` to `0` along `pathGraph n`. -/
@[expose] def pathHubFlow (n : ℕ) (u x y : Fin n) : ℝ :=
  if x.val + 1 = y.val then -(if y.val ≤ u.val then 1 else 0)
  else if y.val + 1 = x.val then (if x.val ≤ u.val then 1 else 0) else 0

private lemma flowDiv_pathHubFlow (n : ℕ) (u x : Fin n) :
    flowDiv (pathHubFlow n u) x =
      (if x.val = u.val then 1 else 0) - (if x.val = 0 then 1 else 0) := by
  rw [flowDiv_def]
  have hsum : ∀ (k : ℕ) (c : ℝ),
      (∑ y : Fin n, if y.val = k then c else 0) = if k < n then c else 0 := fun k c ↦ by
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [hk]
      · intro y _ hy; simp [show y.val ≠ k from fun h ↦ hy (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [show y.val ≠ k by omega]
  have hsplit : ∑ y : Fin n, pathHubFlow n u x y =
      (∑ y : Fin n, if y.val = x.val + 1 then -(if x.val + 1 ≤ u.val then (1 : ℝ) else 0) else 0) +
      (∑ y : Fin n, if y.val = x.val - 1 then
        (if 0 < x.val ∧ x.val ≤ u.val then (1 : ℝ) else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [pathHubFlow]; split_ifs <;> first | omega | ring
  rw [hsplit, hsum, hsum]; split_ifs <;> first | omega | ring

/-- The canonical spanning-path oblivious routing on `pathGraph n`. -/
def pathRouting (n : ℕ) : (pathGraph n).ObliviousRouting where
  flow u v := pathHubFlow n u - pathHubFlow n v
  isUnitFlow u v :=
    have hf : ∀ w, (pathGraph n).IsGraphFlow (pathHubFlow n w) := fun w ↦
      ⟨fun _ _ ↦ by simp only [pathHubFlow]; split_ifs <;> first | omega | ring,
       fun _ _ hnot ↦ by rw [pathGraph_adj, not_or] at hnot; simp [pathHubFlow, hnot.1, hnot.2]⟩
    ⟨(hf u).sub (hf v), fun x ↦ by
      rw [flowDiv_sub, flowDiv_pathHubFlow, flowDiv_pathHubFlow]; simp only [Fin.ext_iff]; ring⟩
  flow_self u := sub_self _
  flow_swap u v := (neg_sub _ _).symm

private lemma card_edgeBoundaryFinset_cycleGraph_interval_le_two {n p q : ℕ} (hn : 2 ≤ n)
    (hpq : p < q) (hq : q ≤ n) :
    ((cycleGraph n).edgeBoundaryFinset (finInterval n p q)).card ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set vL : Fin (m + 2) := ⟨p, by omega⟩; set vR : Fin (m + 2) := ⟨q - 1, by omega⟩
  have h1 : (1 : Fin (m + 2)).val = 1 := Fin.val_one' _
  have hstep : ∀ {a b : Fin (m + 2)}, (cycleGraph (m + 2)).Adj a b →
      a ∈ finInterval (m + 2) p q → b ∉ finInterval (m + 2) p q →
      s(a, b) ∈ ({s(vL, vL - 1), s(vR, vR + 1)} : Finset (Sym2 (Fin (m + 2)))) := by
    intro a b hab ha hb
    have ha' := mem_finInterval.mp ha; rw [mem_finInterval] at hb
    have hnb : b ∈ (cycleGraph (m + 2)).neighborFinset a := (mem_neighborFinset _ a b).mpr hab
    rw [cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hnb
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hnb with rfl | rfl
    · left; have hpeq : a.val = p := by
        by_contra hne
        have hval : (a - 1).val = a.val - 1 :=
          Fin.val_sub_one_of_ne_zero fun h ↦ by simp [h] at hne ha'; omega
        exact hb ⟨by omega, by omega⟩
      have : a = vL := Fin.ext hpeq; subst this; rfl
    · right; have hqeq : a.val + 1 = q := by
        by_contra hne
        have hval : (a + 1).val = a.val + 1 := by
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
        exact hb ⟨by omega, by omega⟩
      have : a = vR := Fin.ext (by dsimp [vR]; omega); subst this; rfl
  have hsub : (cycleGraph (m + 2)).edgeBoundaryFinset (finInterval (m + 2) p q) ⊆
      {s(vL, vL - 1), s(vR, vR + 1)} := fun e he ↦ by
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases sym2_mem_edgeBoundaryFinset_iff.mp he with ⟨hab, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩
      · exact hstep hab ha hb
      · convert hstep hab.symm hb ha using 1; exact Sym2.eq_swap
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Unified dyadic-interval Räcke decomposition for `pathGraph n ≤ G ≤ cycleGraph n`. -/
def dyadicRackeDecomposition {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hlo : pathGraph n ≤ G) (hhi : G ≤ cycleGraph n) : G.RackeDecomposition where
  clusters := dyadicIntervals n 0 n
  nonempty_of_mem C hC := by
    obtain ⟨p, q, -, hpq, hq, rfl⟩ := mem_dyadicIntervals (by omega) hC
    exact ⟨⟨p, by omega⟩, mem_finInterval.mpr ⟨le_rfl, hpq⟩⟩
  univ_mem _ := by
    rw [show (Finset.univ : Finset (Fin n)) = finInterval n 0 n by ext i; simp [i.isLt]]
    simpa using dyadicIntervals_root_mem (n := n) (a := 0) (len := n) (by omega)
  singleton_mem v :=
    (dyadicIntervals_spec (n := n) (a := 0) (len := n) (by omega) (by omega)).1 v
      ⟨Nat.zero_le _, by simp⟩
  laminar _ h₁ _ h₂ :=
    (dyadicIntervals_spec (n := n) (a := 0) (len := n) (by omega) (by omega)).2.1 _ h₁ _ h₂
  routing := (pathRouting n).mono hlo
  congestion := 2 * (Nat.clog 2 n : ℝ)
  congestion_nonneg := by positivity
  edgeLoad_le D L hD hL hcut x y := by
    have hstep : ∀ {a b : Fin n}, a.val + 1 = b.val →
        (pathRouting n).edgeLoad D a b ≤ (2 * (Nat.clog 2 n : ℝ)) * L := fun {a b} hab ↦ by
      have heq : (pathRouting n).edgeLoad D a b = cutDemand D (finInterval n 0 b.val) := by
        rw [ObliviousRouting.edgeLoad_def, ← sum_mul_cut_indicator D (finInterval n 0 b.val)]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ congrArg _ ?_
        change |pathHubFlow n u a b - pathHubFlow n v a b| = _
        simp only [pathHubFlow, hab, ↓reduceIte, mem_finInterval]
        split_ifs <;> first | omega | norm_num
      rw [heq]
      obtain ⟨F, hFsub, hFdisj, hFcov, hFcard⟩ :=
        (dyadicIntervals_spec (n := n) (a := 0) (len := n) (by omega) (by omega)).2.2.2.2
          b.val (Nat.zero_le _) (by simp)
      rw [← hFcov]
      calc cutDemand D (F.biUnion id)
          ≤ ∑ C ∈ F, cutDemand D C := cutDemand_biUnion_le hD F hFdisj
        _ ≤ ∑ C ∈ F, L * ((G.edgeBoundaryFinset C).card : ℝ) :=
            Finset.sum_le_sum fun C hC ↦ hcut C (hFsub hC)
        _ ≤ ∑ _C ∈ F, (2 * L) := Finset.sum_le_sum fun C hC ↦ by
            obtain ⟨p, q, -, hpq, hq, rfl⟩ := mem_dyadicIntervals (by omega) (hFsub hC)
            have hmono : G.edgeBoundaryFinset (finInterval n p q) ⊆
                (cycleGraph n).edgeBoundaryFinset (finInterval n p q) := fun e he ↦ by
              rw [mem_edgeBoundaryFinset_iff] at he ⊢; exact ⟨edgeSet_mono hhi he.1, he.2⟩
            have h2 : ((G.edgeBoundaryFinset (finInterval n p q)).card : ℝ) ≤ 2 := Nat.cast_le.mpr
              ((Finset.card_le_card hmono).trans
                (card_edgeBoundaryFinset_cycleGraph_interval_le_two hn hpq (by omega)))
            nlinarith
        _ = (F.card : ℝ) * (2 * L) := by simp
        _ ≤ (Nat.clog 2 n : ℝ) * (2 * L) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFcard) (by positivity)
        _ = (2 * (Nat.clog 2 n : ℝ)) * L := by ring
    change (pathRouting n).edgeLoad D x y ≤ _
    by_cases hadj : (pathGraph n).Adj x y
    · rcases pathGraph_adj.mp hadj with h1 | h2
      · exact hstep h1
      · rw [(pathRouting n).edgeLoad_symm]; exact hstep h2
    · rw [(pathRouting n).edgeLoad_eq_zero_of_not_adj D hadj]; positivity

/-- Unconditional logarithmic-height, `O(log n)`-congestion Räcke decomposition of `pathGraph n`. -/
def pathGraphRackeDecomposition {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).RackeDecomposition :=
  dyadicRackeDecomposition hn le_rfl pathGraph_le_cycleGraph

/-- Unconditional logarithmic-height, `O(log n)`-congestion Räcke decomposition of
`cycleGraph n`. -/
def cycleGraphRackeDecomposition {n : ℕ} (hn : 2 ≤ n) : (cycleGraph n).RackeDecomposition :=
  dyadicRackeDecomposition hn pathGraph_le_cycleGraph le_rfl

/-- Exact congestion ratio of `dyadicRackeDecomposition`. -/
@[simp] theorem dyadicRackeDecomposition_congestion {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hlo : pathGraph n ≤ G) (hhi : G ≤ cycleGraph n) :
    (dyadicRackeDecomposition hn hlo hhi).congestion = 2 * (Nat.clog 2 n : ℝ) := by
  unfold dyadicRackeDecomposition; rfl

/-- Exact congestion ratio of `pathGraphRackeDecomposition`. -/
@[simp] theorem pathGraphRackeDecomposition_congestion {n : ℕ} (hn : 2 ≤ n) :
    (pathGraphRackeDecomposition hn).congestion = 2 * (Nat.clog 2 n : ℝ) := by
  unfold pathGraphRackeDecomposition dyadicRackeDecomposition; rfl

/-- Exact congestion ratio of `cycleGraphRackeDecomposition`. -/
@[simp] theorem cycleGraphRackeDecomposition_congestion {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraphRackeDecomposition hn).congestion = 2 * (Nat.clog 2 n : ℝ) := by
  unfold cycleGraphRackeDecomposition dyadicRackeDecomposition; rfl

/-- Every cluster of `dyadicRackeDecomposition` is a nonempty half-open interval `finInterval n p q`
with `p < q ≤ n`. -/
theorem mem_dyadicRackeDecomposition_clusters {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hlo : pathGraph n ≤ G) (hhi : G ≤ cycleGraph n) {C : Finset (Fin n)}
    (hC : C ∈ (dyadicRackeDecomposition hn hlo hhi).clusters) :
    ∃ p q, p < q ∧ q ≤ n ∧ C = finInterval n p q := by
  obtain ⟨p, q, _, hpq, hq, rfl⟩ := mem_dyadicIntervals (n := n) (a := 0) (len := n) (by omega) hC
  exact ⟨p, q, hpq, by omega, rfl⟩

/-- Height of `dyadicRackeDecomposition` is at most `⌈log₂ n⌉`. -/
theorem dyadicRackeDecomposition_height_le {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hlo : pathGraph n ≤ G) (hhi : G ≤ cycleGraph n) :
    (dyadicRackeDecomposition hn hlo hhi).height ≤ Nat.clog 2 n :=
  Finset.sup_le fun _ hC ↦
    (dyadicIntervals_spec (n := n) (a := 0) (len := n) (by omega) (by omega)).2.2.2.1 _ hC

/-- `dyadicRackeDecomposition` is `(3/4)`-ratio-balanced. -/
theorem dyadicRackeDecomposition_isRatioBalanced {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hlo : pathGraph n ≤ G) (hhi : G ≤ cycleGraph n) :
    (dyadicRackeDecomposition hn hlo hhi).IsRatioBalanced (3 / 4) :=
  (dyadicIntervals_spec (n := n) (a := 0) (len := n) (by omega) (by omega)).2.2.1

/-- `dyadicRackeDecomposition` is LCA-local. -/
theorem dyadicRackeDecomposition_isLCALocal {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hlo : pathGraph n ≤ G) (hhi : G ≤ cycleGraph n) :
    (dyadicRackeDecomposition hn hlo hhi).IsLCALocal := fun u v x y hne ↦ by
  set R := dyadicRackeDecomposition hn hlo hhi
  obtain ⟨p, q, -, _, _, hlca_eq⟩ := mem_dyadicIntervals (by omega) (R.lca_mem u v)
  have hu := mem_finInterval.mp (hlca_eq ▸ R.left_mem_lca u v)
  have hv := mem_finInterval.mp (hlca_eq ▸ R.right_mem_lca u v)
  change pathHubFlow n u x y - pathHubFlow n v x y ≠ 0 at hne
  rw [hlca_eq, mem_finInterval, mem_finInterval]; simp only [pathHubFlow] at hne
  split_ifs at hne <;> simp_all <;> omega

/-- `dyadicRackeDecomposition` admits a hub-flow LCA decomposition. -/
theorem dyadicRackeDecomposition_hasHubFlowDecomposition {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hlo : pathGraph n ≤ G)
    (hhi : G ≤ cycleGraph n) : (dyadicRackeDecomposition hn hlo hhi).HasHubFlowDecomposition :=
  ⟨fun u _ ↦ pathHubFlow n u, fun _ _ ↦ rfl⟩

/-- Path graphs `pathGraph n` (`n ≥ 2`) admit a Räcke decomposition of height `≤ ⌈log₂ n⌉` and
congestion `≤ 2 ⌈log₂ n⌉`. -/
theorem hasRackeDecomposition_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).HasRackeDecomposition (Nat.clog 2 n) (2 * (Nat.clog 2 n : ℝ)) :=
  ⟨pathGraphRackeDecomposition hn,
    dyadicRackeDecomposition_height_le hn le_rfl pathGraph_le_cycleGraph, le_rfl⟩

/-- Cycle graphs `cycleGraph n` (`n ≥ 2`) admit a Räcke decomposition of height `≤ ⌈log₂ n⌉` and
congestion `≤ 2 ⌈log₂ n⌉`. -/
theorem hasRackeDecomposition_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).HasRackeDecomposition (Nat.clog 2 n) (2 * (Nat.clog 2 n : ℝ)) :=
  ⟨cycleGraphRackeDecomposition hn,
    dyadicRackeDecomposition_height_le hn pathGraph_le_cycleGraph le_rfl, le_rfl⟩

private lemma admitsHHR_six_dyadic {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hlo : pathGraph n ≤ G) (hhi : G ≤ cycleGraph n) :
    G.AdmitsHHRRackeRouting 6 := by
  have hlog1 := one_le_log_add_two hn; have hlog2 := one_le_log_log_add_two hn
  have hclog := clog_two_le_three_mul_log hn
  refine ⟨by norm_num, dyadicRackeDecomposition hn hlo hhi,
    dyadicRackeDecomposition_isRatioBalanced hn hlo hhi,
    dyadicRackeDecomposition_isLCALocal hn hlo hhi, ?_, ?_⟩
  · rw [Fintype.card_fin]
    have : ((dyadicRackeDecomposition hn hlo hhi).height : ℝ) ≤ (Nat.clog 2 n : ℝ) :=
      Nat.cast_le.mpr (dyadicRackeDecomposition_height_le hn hlo hhi)
    linarith
  · rw [Fintype.card_fin]
    change 2 * (Nat.clog 2 n : ℝ) ≤ 6 * (Real.log ((n : ℝ) + 2)) ^ 2 *
      Real.log (Real.log ((n : ℝ) + 2) + 2)
    have h2 : Real.log ((n : ℝ) + 2) ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith
    have h3 : (Real.log ((n : ℝ) + 2)) ^ 2 ≤
        (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (Real.log ((n : ℝ) + 2) + 2) := by nlinarith
    linarith

/-- Path graphs `pathGraph n` (`n ≥ 2`) unconditionally satisfy `AdmitsHHRRackeRouting 6`. -/
theorem admitsHHRRackeRouting_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).AdmitsHHRRackeRouting 6 :=
  admitsHHR_six_dyadic hn le_rfl pathGraph_le_cycleGraph

/-- Cycle graphs `cycleGraph n` (`n ≥ 2`, in particular `n ≥ 3`) unconditionally satisfy
`AdmitsHHRRackeRouting 6`. -/
theorem admitsHHRRackeRouting_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).AdmitsHHRRackeRouting 6 :=
  admitsHHR_six_dyadic hn pathGraph_le_cycleGraph le_rfl

end DyadicPathCycle

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `K_4` admits a height-`1`, congestion-`2` Räcke
decomposition. -/
theorem hasRackeDecomposition_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).HasRackeDecomposition 1 2 := hasRackeDecomposition_top (by simp)

/-- Positive `[Nontrivial]` witness: `K_4` satisfies `AdmitsHHRRackeRouting 2`. -/
theorem admitsHHRRackeRouting_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).AdmitsHHRRackeRouting 2 := admitsHHRRackeRouting_top (by simp)

/-- Positive `[Nontrivial]` witness: `cycleGraph 4` admits a height-`2`, congestion-`4` Räcke
decomposition. -/
theorem hasRackeDecomposition_cycleGraph_four : (cycleGraph 4).HasRackeDecomposition 2 4 := by
  have h := hasRackeDecomposition_cycleGraph (n := 4) (by norm_num)
  have hc : Nat.clog 2 4 = 2 := by decide
  rw [hc] at h; exact h.mono le_rfl (by norm_num)

/-- Positive `[Nontrivial]` witness: `cycleGraph 4` satisfies `AdmitsHHRRackeRouting 6`. -/
theorem admitsHHRRackeRouting_cycleGraph_four : (cycleGraph 4).AdmitsHHRRackeRouting 6 :=
  admitsHHRRackeRouting_cycleGraph (by norm_num)

/-- Negative `[Nontrivial]` witness: the disconnected edgeless graph on `Fin 2` admits no Räcke
decomposition for any height or congestion ratio. -/
theorem not_hasRackeDecomposition_bot_fin_two (h : ℕ) (α : ℝ) :
    ¬(⊥ : SimpleGraph (Fin 2)).HasRackeDecomposition h α := by
  rintro ⟨R, -, -⟩; obtain ⟨w⟩ := R.routing.connected.preconnected (0 : Fin 2) 1
  cases w with | cons hadj _ => exact hadj

/-- Negative `[Nontrivial]` witness: the disconnected edgeless graph on `Fin 2` fails
`AdmitsHHRRackeRouting C` for every constant `C`. -/
theorem not_admitsHHRRackeRouting_bot_fin_two (C : ℝ) :
    ¬(⊥ : SimpleGraph (Fin 2)).AdmitsHHRRackeRouting C := by
  rintro ⟨-, R, -, -, -, -⟩
  exact not_hasRackeDecomposition_bot_fin_two R.height R.congestion ⟨R, le_rfl, le_rfl⟩

end Witnesses

end SimpleGraph
