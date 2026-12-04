module

public import PaperLib.Optimization.DecisionDiagram.Basic

public import Mathlib.Data.Finset.Sort

/-!
# Multivalued Decision Diagrams: Greedy Layer Pruning and Restricted Construction

Reusable theory for width-bounded restricted multivalued decision diagram (`MDD`) construction:
layer node removal (`dropNodes`), shortest-prefix layer truncation (`layerShortestDist`,
`restrictLayerKeep`, `pruneNodesToWidth`, `pruneLayersToWidth`), top-down width-bounded greedy
restricted MDD construction (`TransitionFeasible`, `greedyRestrictedMDD`), soundness of primal
bounds, and a concrete `[Nontrivial]` (`n = 3`) restricted witness.

## Main declarations

- `Optimization.DecisionDiagram.MDD.dropNodes`,
  `Optimization.DecisionDiagram.MDD.dropNodes_isWellFormed`,
  `Optimization.DecisionDiagram.MDD.dropNodes_isFull`,
  `Optimization.DecisionDiagram.MDD.dropNodes_layerWidth_of_ne`,
  `Optimization.DecisionDiagram.MDD.dropNodes_layerWidth_le`,
  `Optimization.DecisionDiagram.MDD.dropNodes_sol_subset`,
  `Optimization.DecisionDiagram.MDD.shortestValue_le_dropNodes`,
  `Optimization.DecisionDiagram.MDD.IsRestricted.dropNodes`.
- `Optimization.DecisionDiagram.MDD.layerShortestDist`,
  `Optimization.DecisionDiagram.MDD.restrictLayerKeep`,
  `Optimization.DecisionDiagram.MDD.restrictLayerKeep_greedy_le`,
  `Optimization.DecisionDiagram.MDD.pruneNodesToWidth`,
  `Optimization.DecisionDiagram.MDD.pruneLayersToWidth`,
  `Optimization.DecisionDiagram.MDD.pruneLayersToWidth_isFull`,
  `Optimization.DecisionDiagram.MDD.pruneLayersToWidth_width_le`,
  `Optimization.DecisionDiagram.MDD.IsRestricted.pruneLayersToWidth`.
- `Optimization.DecisionDiagram.TransitionFeasible`,
  `Optimization.DecisionDiagram.greedyRestrictedMDD`,
  `Optimization.DecisionDiagram.greedyRestrictedMDD_isFull`,
  `Optimization.DecisionDiagram.greedyRestrictedMDD_width_le`,
  `Optimization.DecisionDiagram.greedyRestrictedMDD_isRestricted`.
- `Optimization.DecisionDiagram.sampleGreedyRestrictedMDD`,
  `Optimization.DecisionDiagram.exists_nontrivial_greedyRestricted_witness`.
-/

@[expose] public section

namespace Optimization.DecisionDiagram

namespace MDD

/-! ### Greedy Restricted-MDD Layer Pruning and Width Bounding -/

section GreedyPruning
variable {n : ℕ} {L K : Type*}

/-- Remove a finite subset `drop : Finset ℕ` of node identifiers from layer `j : Fin (n + 1)`
together with every arc originating from or targeting a dropped node on layer `j`. -/
def dropNodes (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) : MDD n L K where
  rootLayer := M.rootLayer
  termLayer := M.termLayer
  root := M.root
  terminal := M.terminal
  nodes i := if i = j then M.nodes j \ drop else M.nodes i
  arcs i := (M.arcs i).filter fun a ↦
    (i.castSucc = j → a.src ∉ drop) ∧ (i.succ = j → a.dst ∉ drop)

lemma dropNodes_def (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) :
    M.dropNodes j drop = ⟨M.rootLayer, M.termLayer, M.root, M.terminal,
      fun i ↦ if i = j then M.nodes j \ drop else M.nodes i,
      fun i ↦ (M.arcs i).filter fun a ↦
        (i.castSucc = j → a.src ∉ drop) ∧ (i.succ = j → a.dst ∉ drop)⟩ := rfl

@[simp, grind =] lemma dropNodes_rootLayer (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) :
    (M.dropNodes j drop).rootLayer = M.rootLayer := rfl

@[simp, grind =] lemma dropNodes_termLayer (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) :
    (M.dropNodes j drop).termLayer = M.termLayer := rfl

@[simp, grind =] lemma dropNodes_root (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) :
    (M.dropNodes j drop).root = M.root := rfl

@[simp, grind =] lemma dropNodes_terminal (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) :
    (M.dropNodes j drop).terminal = M.terminal := rfl

@[simp, grind =] lemma dropNodes_nodes (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ)
    (i : Fin (n + 1)) :
    (M.dropNodes j drop).nodes i = if i = j then M.nodes j \ drop else M.nodes i := rfl

@[simp, grind =] lemma dropNodes_arcs (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ)
    (i : Fin n) :
    (M.dropNodes j drop).arcs i = (M.arcs i).filter fun a ↦
      (i.castSucc = j → a.src ∉ drop) ∧ (i.succ = j → a.dst ∉ drop) := rfl

lemma dropNodes_arcs_subset (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) (i : Fin n) :
    (M.dropNodes j drop).arcs i ⊆ M.arcs i := Finset.filter_subset _ _

/-- Dropping nodes on an internal layer `M.rootLayer < j < M.termLayer` preserves `IsWellFormed`. -/
theorem dropNodes_isWellFormed {M : MDD n L K} (hwf : M.IsWellFormed) {j : Fin (n + 1)}
    (hrj : M.rootLayer < j) (hjt : j < M.termLayer) (drop : Finset ℕ) :
    (M.dropNodes j drop).IsWellFormed := by
  have h := (isWellFormed_iff M).mp hwf
  rw [isWellFormed_iff]
  refine ⟨hwf.rootLayer_le, by simp [hrj.ne, h.2.1], by simp [hjt.ne', h.2.2.1], fun i hi ↦ ?_,
    fun i a ha ↦ ?_⟩
  · simp only [dropNodes_nodes, dropNodes_rootLayer, dropNodes_termLayer] at hi ⊢
    rcases hi with hlt | hgt
    · simp [(hlt.trans hrj).ne, hwf.nodes_eq_empty_of_lt hlt]
    · simp [(hjt.trans hgt).ne', hwf.nodes_eq_empty_of_gt hgt]
  · obtain ⟨ha_mem, hs_nd, hd_nd⟩ := Finset.mem_filter.mp ha
    simp only [dropNodes_nodes]
    refine ⟨?_, ?_⟩
    · split_ifs with hij
      · exact Finset.mem_sdiff.mpr ⟨hij ▸ hwf.src_mem ha_mem, hs_nd hij⟩
      · exact hwf.src_mem ha_mem
    · split_ifs with hij
      · exact Finset.mem_sdiff.mpr ⟨hij ▸ hwf.dst_mem ha_mem, hd_nd hij⟩
      · exact hwf.dst_mem ha_mem

/-- Dropping nodes on an internal layer `0 < j.1 < n` preserves `IsFull`. -/
theorem dropNodes_isFull {M : MDD n L K} (hFull : M.IsFull) {j : Fin (n + 1)}
    (hj0 : 0 < j.1) (hjn : j.1 < n) (drop : Finset ℕ) :
    (M.dropNodes j drop).IsFull := by
  have hrj : M.rootLayer < j := by
    change M.rootLayer.1 < j.1; rw [hFull.rootLayer_eq]; exact hj0
  have hjt : j < M.termLayer := by
    change j.1 < M.termLayer.1; rw [hFull.termLayer_eq]; exact hjn
  exact (isFull_iff _).mpr ⟨dropNodes_isWellFormed hFull.isWellFormed hrj hjt drop,
    hFull.rootLayer_eq, hFull.termLayer_eq⟩

/-- Dropping nodes on layer `j` leaves the width of every other layer `i ≠ j` unchanged. -/
theorem dropNodes_layerWidth_of_ne (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ)
    {i : Fin (n + 1)} (hi : i ≠ j) :
    (M.dropNodes j drop).layerWidth i = M.layerWidth i := by
  rw [layerWidth_def, layerWidth_def, dropNodes_nodes,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]

/-- Dropping nodes on layer `j` never increases `layerWidth` at any layer. -/
theorem dropNodes_layerWidth_le (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ)
    (i : Fin (n + 1)) : (M.dropNodes j drop).layerWidth i ≤ M.layerWidth i := by
  rw [layerWidth_def, layerWidth_def, dropNodes_nodes]
  split_ifs with hij
  · exact (Finset.card_le_card Finset.sdiff_subset).trans (by rw [hij])
  · exact le_rfl

/-- Every root-to-terminal walk in `M.dropNodes j drop` lifts to a walk in `M` with identical
labels and weight. -/
theorem dropNodes_exists_path (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ)
    (p' : Quiver.Path (M.dropNodes j drop).rootNode (M.dropNodes j drop).termNode) :
    ∃ p : Quiver.Path M.rootNode M.termNode,
      M.pathLabels p = (M.dropNodes j drop).pathLabels p' ∧
      ∀ [AddMonoid K], p.addWeight M.arcWeight = p'.addWeight (M.dropNodes j drop).arcWeight := by
  let M' := M.dropNodes j drop
  have hlift : ∀ (v' : M'.Vertex) (q' : Quiver.Path M'.rootNode v'),
      ∃ (v : M.Vertex) (q : Quiver.Path M.rootNode v),
        v.1 = v'.1 ∧ M.pathLabels q = M'.pathLabels q' ∧
        ∀ [AddMonoid K], q.addWeight M.arcWeight = q'.addWeight M'.arcWeight := by
    intro v' q'
    induction q' with
    | nil => exact ⟨M.rootNode, Quiver.Path.nil, rfl, by simp, fun {_} ↦ by simp⟩
    | @cons u' w' q₀' e' ih =>
      obtain ⟨u, q₀, hu, hlbl, hwt⟩ := ih
      let i := M'.arrowStep e'
      let a := M'.arrowArc e'
      have ha : a ∈ M.arcs i := M.dropNodes_arcs_subset j drop i (M'.arrowArc_mem e')
      let w : M.Vertex := ⟨(i.succ, a.dst), M.arc_dst_mem_vertexFinset ha⟩
      let e : u ⟶ w := Arrow.mk' i a ha ((M'.arrow_castSucc_src e').trans hu.symm) rfl
      refine ⟨w, q₀.cons e, M'.arrow_succ_dst e', ?_, fun {_} ↦ ?_⟩
      · rw [M.pathLabels_cons, M'.pathLabels_cons, hlbl]; rfl
      · rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt]; rfl
  obtain ⟨v, p, hv, hlbl, hwt⟩ := hlift M'.termNode p'
  obtain rfl : v = M.termNode := Subtype.ext hv
  exact ⟨p, hlbl, hwt⟩

/-- Dropping nodes can only shrink `M.Sol`. -/
theorem dropNodes_sol_subset (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) :
    (M.dropNodes j drop).Sol ⊆ M.Sol := by
  rintro _ ⟨p', rfl⟩
  obtain ⟨p, hp_lbl, -⟩ := M.dropNodes_exists_path j drop p'
  exact ⟨p, hp_lbl⟩

/-- Dropping nodes never improves (never decreases) `M.shortestValue`. -/
theorem shortestValue_le_dropNodes [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : MDD n L K) (j : Fin (n + 1)) (drop : Finset ℕ) :
    M.shortestValue ≤ (M.dropNodes j drop).shortestValue := by
  rw [(M.dropNodes j drop).shortestValue_def, (M.dropNodes j drop).shortestDist_def]
  refine (M.dropNodes j drop).isConservativeWeight.le_shortestPathDist_iff.mpr fun p' ↦ ?_
  obtain ⟨p, -, hp_wt⟩ := M.dropNodes_exists_path j drop p'
  rw [← hp_wt]
  exact M.shortestValue_le_pathWeight p

/-- Dropping nodes on an internal layer `0 < j.1 < n` preserves `IsRestricted`. -/
theorem IsRestricted.dropNodes [LE K] [AddMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hRes : M.IsRestricted feasible obj) {j : Fin (n + 1)} (hj0 : 0 < j.1) (hjn : j.1 < n)
    (drop : Finset ℕ) : (M.dropNodes j drop).IsRestricted feasible obj := by
  have hFull := hRes.isFull
  have hFull' := dropNodes_isFull hFull hj0 hjn drop
  refine ⟨hFull', fun hF' p' ↦ ?_⟩
  obtain ⟨p, hp_lbl, hp_wt⟩ := M.dropNodes_exists_path j drop p'
  have hassign : (M.dropNodes j drop).pathAssign hF' p' = M.pathAssign hFull p :=
    List.ofFn_injective (by rw [ofFn_pathAssign, ofFn_pathAssign, hp_lbl])
  rw [hassign, ← hp_wt]
  exact hRes.2 hFull p

/-- Shortest-path distance from `M.rootNode` to `(j, u)`, returning `⊤` if `(j, u)` is absent from
`M.vertexFinset`. -/
noncomputable def layerShortestDist [AddCommMonoid K] [LE K] (M : MDD n L K)
    (j : Fin (n + 1)) (u : ℕ) : WithTop K := by
  classical
  exact if h : (j, u) ∈ M.vertexFinset then M.shortestDist ⟨(j, u), h⟩ else ⊤

lemma layerShortestDist_def [AddCommMonoid K] [LE K] (M : MDD n L K) (j : Fin (n + 1)) (u : ℕ) :
    M.layerShortestDist j u = (by
      classical
      exact if h : (j, u) ∈ M.vertexFinset then M.shortestDist ⟨(j, u), h⟩ else ⊤) := rfl

/-- Ordered list of layer-`j` nodes sorted non-decreasingly by `M.layerShortestDist j`. -/
noncomputable def sortedLayerNodes [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) : List ℕ := by
  classical
  exact ((M.nodes j).sort (· ≤ ·)).mergeSort
    fun u v ↦ decide (M.layerShortestDist j u ≤ M.layerShortestDist j v)

lemma sortedLayerNodes_perm [AddCommMonoid K] [LinearOrder K] (M : MDD n L K) (j : Fin (n + 1)) :
    (M.sortedLayerNodes j).Perm ((M.nodes j).sort (· ≤ ·)) := by
  classical
  exact List.mergeSort_perm _ _

lemma sortedLayerNodes_pairwise [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) :
    (M.sortedLayerNodes j).Pairwise
      fun u v ↦ M.layerShortestDist j u ≤ M.layerShortestDist j v := by
  classical
  simpa [sortedLayerNodes] using List.pairwise_mergeSort'
    (r := fun u v ↦ M.layerShortestDist j u ≤ M.layerShortestDist j v)
    ((M.nodes j).sort (· ≤ ·))

/-- Subset of at most `w_m` nodes on layer `j` with smallest `M.layerShortestDist j`. -/
noncomputable def restrictLayerKeep [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) : Finset ℕ := by
  classical
  exact ((M.sortedLayerNodes j).take w_m).toFinset

lemma restrictLayerKeep_def [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) :
    M.restrictLayerKeep j w_m = (by
      classical
      exact ((M.sortedLayerNodes j).take w_m).toFinset) := rfl

lemma restrictLayerKeep_subset [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) : M.restrictLayerKeep j w_m ⊆ M.nodes j := by
  classical
  intro u hu
  rw [restrictLayerKeep_def, List.mem_toFinset] at hu
  exact (Finset.mem_sort _).mp ((M.sortedLayerNodes_perm j).subset (List.mem_of_mem_take hu))

lemma restrictLayerKeep_card_le [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) : (M.restrictLayerKeep j w_m).card ≤ w_m := by
  classical
  rw [restrictLayerKeep_def]
  exact (List.toFinset_card_le _).trans (List.length_take_le _ _)

/-- **Greedy node-selection property**: every kept node in `M.restrictLayerKeep j w_m` has
`layerShortestDist` at most that of every discarded node in `M.nodes j \ M.restrictLayerKeep j w_m`.
-/
theorem restrictLayerKeep_greedy_le [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) {u v : ℕ} (hu : u ∈ M.restrictLayerKeep j w_m)
    (hv : v ∈ M.nodes j \ M.restrictLayerKeep j w_m) :
    M.layerShortestDist j u ≤ M.layerShortestDist j v := by
  classical
  rw [restrictLayerKeep_def, List.mem_toFinset] at hu
  obtain ⟨hv_nodes, hv_not⟩ := Finset.mem_sdiff.mp hv
  rw [restrictLayerKeep_def, List.mem_toFinset] at hv_not
  have hv_sorted : v ∈ M.sortedLayerNodes j :=
    (M.sortedLayerNodes_perm j).mem_iff.mpr ((Finset.mem_sort _).mpr hv_nodes)
  have hsplit : M.sortedLayerNodes j =
      (M.sortedLayerNodes j).take w_m ++ (M.sortedLayerNodes j).drop w_m :=
    (List.take_append_drop w_m (M.sortedLayerNodes j)).symm
  have hv_drop : v ∈ (M.sortedLayerNodes j).drop w_m := by
    have hv_app := hv_sorted; rw [hsplit, List.mem_append] at hv_app
    exact hv_app.resolve_left hv_not
  have hpw := M.sortedLayerNodes_pairwise j
  rw [hsplit, List.pairwise_append] at hpw
  exact hpw.2.2 u hu v hv_drop

/-- Prune layer `j` to at most `w_m` nodes by dropping all nodes outside
`M.restrictLayerKeep j w_m` and their incident arcs. -/
noncomputable def pruneNodesToWidth [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) : MDD n L K :=
  M.dropNodes j (M.nodes j \ M.restrictLayerKeep j w_m)

lemma pruneNodesToWidth_def [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) :
    M.pruneNodesToWidth j w_m = M.dropNodes j (M.nodes j \ M.restrictLayerKeep j w_m) := rfl

lemma pruneNodesToWidth_nodes_target [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) :
    (M.pruneNodesToWidth j w_m).nodes j = M.restrictLayerKeep j w_m := by
  rw [pruneNodesToWidth_def, dropNodes_nodes, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Finset.sdiff_sdiff_eq_self (M.restrictLayerKeep_subset j w_m)]

lemma pruneNodesToWidth_layerWidth_le [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (j : Fin (n + 1)) (w_m : ℕ) :
    (M.pruneNodesToWidth j w_m).layerWidth j ≤ w_m := by
  rw [layerWidth_def, pruneNodesToWidth_nodes_target]
  exact M.restrictLayerKeep_card_le j w_m

/-- Top-down pruning across all internal layers `1 ... n - 1` so every internal layer has width
at most `w_m`, preserving `IsFull` and `IsRestricted`. -/
noncomputable def pruneLayersToWidth [AddCommMonoid K] [LinearOrder K] (M : MDD n L K)
    (w_m : ℕ) : MDD n L K :=
  ((List.finRange (n + 1)).filter fun j ↦ decide (0 < j.1 ∧ j.1 < n)).foldl
    (fun cur j ↦ cur.pruneNodesToWidth j w_m) M

lemma pruneLayersToWidth_def [AddCommMonoid K] [LinearOrder K] (M : MDD n L K) (w_m : ℕ) :
    M.pruneLayersToWidth w_m =
      ((List.finRange (n + 1)).filter fun j ↦ decide (0 < j.1 ∧ j.1 < n)).foldl
        (fun cur j ↦ cur.pruneNodesToWidth j w_m) M := rfl

private lemma pruneLayers_foldl_inv [AddCommMonoid K] [LinearOrder K] (w_m : ℕ)
    (js : List (Fin (n + 1))) (hjs : ∀ j ∈ js, 0 < j.1 ∧ j.1 < n) (M : MDD n L K) :
    (M.IsFull → (js.foldl (fun cur j ↦ cur.pruneNodesToWidth j w_m) M).IsFull) ∧
    (js.foldl (fun cur j ↦ cur.pruneNodesToWidth j w_m) M).Sol ⊆ M.Sol ∧
    (∀ [IsOrderedAddMonoid K],
      M.shortestValue ≤ (js.foldl (fun cur j ↦ cur.pruneNodesToWidth j w_m) M).shortestValue) ∧
    (∀ {feasible obj}, M.IsRestricted feasible obj →
      (js.foldl (fun cur j ↦ cur.pruneNodesToWidth j w_m) M).IsRestricted feasible obj) ∧
    (∀ i : Fin (n + 1), i ∈ js →
      (js.foldl (fun cur j ↦ cur.pruneNodesToWidth j w_m) M).layerWidth i ≤ w_m) ∧
    (∀ i : Fin (n + 1), i ∉ js →
      (js.foldl (fun cur j ↦ cur.pruneNodesToWidth j w_m) M).layerWidth i = M.layerWidth i) := by
  induction js generalizing M with
  | nil =>
    exact ⟨id, subset_rfl, fun {_} ↦ le_rfl, id, fun _ h ↦ by simp at h, fun _ _ ↦ rfl⟩
  | cons j js ih =>
    have hj := hjs j (by simp)
    have hrest : ∀ k ∈ js, 0 < k.1 ∧ k.1 < n := fun k hk ↦ hjs k (by simp [hk])
    obtain ⟨ihFull, ihSol, ihVal, ihRes, ihIn, ihOut⟩ := ih hrest (M.pruneNodesToWidth j w_m)
    refine ⟨fun hF ↦ ihFull (dropNodes_isFull hF hj.1 hj.2 _),
      ihSol.trans (M.dropNodes_sol_subset j _), ?_,
      fun hR ↦ ihRes (hR.dropNodes hj.1 hj.2 _), ?_, ?_⟩
    · intro _
      exact (M.shortestValue_le_dropNodes j _).trans (@ihVal ‹_›)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi_js
      · by_cases hi_in : i ∈ js
        · exact ihIn i hi_in
        · dsimp only [List.foldl]
          rw [ihOut i hi_in]
          exact M.pruneNodesToWidth_layerWidth_le i w_m
      · exact ihIn i hi_js
    · intro i hi
      have hne : i ≠ j := fun h ↦ hi (by simp [h])
      have hi_js : i ∉ js := fun h ↦ hi (by simp [h])
      dsimp only [List.foldl]
      rw [ihOut i hi_js, pruneNodesToWidth_def, dropNodes_layerWidth_of_ne _ _ _ hne]

/-- Top-down multi-layer pruning preserves `IsFull`. -/
theorem pruneLayersToWidth_isFull [AddCommMonoid K] [LinearOrder K] {M : MDD n L K}
    (hFull : M.IsFull) (w_m : ℕ) : (M.pruneLayersToWidth w_m).IsFull :=
  (pruneLayers_foldl_inv w_m _ (fun j hj ↦ by
    simpa using (List.mem_filter.mp hj).2) M).1 hFull

/-- For `1 ≤ w_m` and full `M`, `M.pruneLayersToWidth w_m` has maximum width `≤ w_m`. -/
theorem pruneLayersToWidth_width_le [AddCommMonoid K] [LinearOrder K] {M : MDD n L K}
    (hFull : M.IsFull) {w_m : ℕ} (hwm : 1 ≤ w_m) :
    (M.pruneLayersToWidth w_m).width ≤ w_m := by
  have hinv := pruneLayers_foldl_inv w_m
    ((List.finRange (n + 1)).filter fun j ↦ decide (0 < j.1 ∧ j.1 < n))
    (fun j hj ↦ by simpa using (List.mem_filter.mp hj).2) M
  rw [pruneLayersToWidth_def, width_def]
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hi : i ∈ (List.finRange (n + 1)).filter fun j ↦ decide (0 < j.1 ∧ j.1 < n)
  · exact hinv.2.2.2.2.1 i hi
  · rw [hinv.2.2.2.2.2 i hi]
    have hi_bounds : i.1 = 0 ∨ i.1 = n := by
      have hm := List.mem_finRange i
      by_contra hcon
      exact hi (List.mem_filter.mpr ⟨hm, by simp only [decide_eq_true_eq]; omega⟩)
    rcases hi_bounds with hi0 | hin
    · have hi_eq : i = M.rootLayer := Fin.ext (by rw [hFull.rootLayer_eq]; exact hi0)
      rw [hi_eq, layerWidth_def, hFull.isWellFormed.card_nodes_rootLayer]; exact hwm
    · have hi_eq : i = M.termLayer := Fin.ext (by rw [hFull.termLayer_eq]; exact hin)
      rw [hi_eq, layerWidth_def, hFull.isWellFormed.card_nodes_termLayer]; exact hwm

/-- Top-down multi-layer pruning preserves `IsRestricted`. -/
theorem IsRestricted.pruneLayersToWidth [AddCommMonoid K] [LinearOrder K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hRes : M.IsRestricted feasible obj) (w_m : ℕ) :
    (M.pruneLayersToWidth w_m).IsRestricted feasible obj :=
  (pruneLayers_foldl_inv w_m _ (fun j hj ↦ by
    simpa using (List.mem_filter.mp hj).2) M).2.2.2.1 hRes

end GreedyPruning

end MDD

/-! ### Top-Down Width-Bounded Greedy Restricted MDD Constructor -/

section GreedyConstructor
variable {n : ℕ} {S L K : Type*}

/-- A variable assignment `x : Fin n → L` with total weight `w : K` is realizable in the
transition system `(s₀, succs)` if there exists a valid state-and-cost trace across layers
`0 ... n`. -/
def TransitionFeasible [AddCommMonoid K] (s₀ : S) (succs : Fin n → S → List (L × S × K))
    (x : Fin n → L) (w : K) : Prop :=
  ∃ (σ : Fin (n + 1) → S) (c : Fin n → K),
    σ 0 = s₀ ∧ w = ∑ j : Fin n, c j ∧
    ∀ j : Fin n, (x j, σ j.succ, c j) ∈ succs j (σ j.castSucc)

lemma transitionFeasible_def [AddCommMonoid K] (s₀ : S)
    (succs : Fin n → S → List (L × S × K)) (x : Fin n → L) (w : K) :
    TransitionFeasible s₀ succs x w =
      (∃ (σ : Fin (n + 1) → S) (c : Fin n → K),
        σ 0 = s₀ ∧ w = ∑ j : Fin n, c j ∧
        ∀ j : Fin n, (x j, σ j.succ, c j) ∈ succs j (σ j.castSucc)) := rfl

section GreedyBuild

/-- One-step raw expansion from `(state, dist)` entries on layer `j`. -/
def greedyRawStep [AddCommMonoid K] (succs : Fin n → S → List (L × S × K)) (j : Fin n)
    (layer : List (S × K)) : List (ℕ × L × S × K × K) :=
  (List.finRange layer.length).flatMap fun u ↦
    let (s, d) := layer[u]
    (succs j s).map fun (l, s', c) ↦ (u.1, l, s', c, d + c)

private lemma greedyRawStep_mem [AddCommMonoid K] {succs : Fin n → S → List (L × S × K)}
    {j : Fin n} {layer : List (S × K)} {x : ℕ × L × S × K × K}
    (hx : x ∈ greedyRawStep succs j layer) :
    ∃ (h : x.1 < layer.length), (x.2.1, x.2.2.1, x.2.2.2.1) ∈ succs j (layer[x.1]'h).1 := by
  simp only [greedyRawStep, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hx
  rcases hx with ⟨u, ⟨l, s', c⟩, hsucc, rfl⟩
  exact ⟨u.2, hsucc⟩

variable [AddCommMonoid K] [LinearOrder K]

/-- Width-bounded greedy pruning of `greedyRawStep` retaining up to `w_m` lowest-cost nodes on
internal destination layers `j.1 + 1 < n`. -/
def greedyKeptStep (succs : Fin n → S → List (L × S × K)) (w_m : ℕ) (j : Fin n)
    (layer : List (S × K)) : List (ℕ × L × S × K × K) :=
  let raw := greedyRawStep succs j layer
  if j.1 + 1 < n then
    (raw.mergeSort fun x y ↦ decide (x.2.2.2.2 ≤ y.2.2.2.2)).take w_m
  else raw

/-- Recursive layer-state table `(state, prefixDist)` generated top-down up to width `w_m`. -/
def greedyLayerRec (s₀ : S) (succs : Fin n → S → List (L × S × K)) (w_m : ℕ) :
    ℕ → List (S × K)
  | 0 => [(s₀, 0)]
  | m + 1 =>
    if hm : m < n then
      (greedyKeptStep succs w_m ⟨m, hm⟩ (greedyLayerRec s₀ succs w_m m)).map
        fun (_, _, s', _, d') ↦ (s', d')
    else []

private lemma greedyLayerRec_length_le (s₀ : S) (succs : Fin n → S → List (L × S × K))
    {w_m : ℕ} (hwm : 1 ≤ w_m) (m : ℕ) (hm : m < n) :
    (greedyLayerRec s₀ succs w_m m).length ≤ w_m := by
  cases m with
  | zero => simpa [greedyLayerRec] using hwm
  | succ k =>
    have hk : k < n := Nat.lt_of_succ_lt hm
    simp only [greedyLayerRec, hk, ↓reduceDIte, List.length_map, greedyKeptStep, hm, ↓reduceIte]
    exact List.length_take_le _ _

/-- Top-down greedy width-bounded restricted MDD constructor from initial state `s₀` and layer
transition function `succs`, retaining at each internal layer `1 ... n - 1` at most `w_m` nodes
with smallest accumulated prefix cost. -/
noncomputable def greedyRestrictedMDD (s₀ : S) (succs : Fin n → S → List (L × S × K))
    (w_m : ℕ) : MDD n L K where
  rootLayer := 0
  termLayer := ⟨n, Nat.lt_succ_self n⟩
  root := 0
  terminal := 0
  nodes i :=
    if i.1 = 0 then {0}
    else if i.1 = n then {0}
    else Finset.range (greedyLayerRec s₀ succs w_m i.1).length
  arcs j := by
    classical
    let kept := greedyKeptStep succs w_m j (greedyLayerRec s₀ succs w_m j.1)
    exact if j.1 + 1 < n then
      ((List.finRange kept.length).map fun v ↦
        let (u, l, _, c, _) := kept[v]
        ⟨u, v.1, l, c⟩).toFinset
    else
      (kept.map fun (u, l, _, c, _) ↦ ⟨u, 0, l, c⟩).toFinset

@[simp, grind =] lemma greedyRestrictedMDD_rootLayer (s₀ : S)
    (succs : Fin n → S → List (L × S × K)) (w_m : ℕ) :
    (greedyRestrictedMDD s₀ succs w_m).rootLayer = 0 := rfl

@[simp, grind =] lemma greedyRestrictedMDD_termLayer (s₀ : S)
    (succs : Fin n → S → List (L × S × K)) (w_m : ℕ) :
    (greedyRestrictedMDD s₀ succs w_m).termLayer = ⟨n, Nat.lt_succ_self n⟩ := rfl

private lemma greedyKeptStep_mem_raw {succs : Fin n → S → List (L × S × K)} {w_m : ℕ}
    {j : Fin n} {layer : List (S × K)} {x : ℕ × L × S × K × K}
    (hx : x ∈ greedyKeptStep succs w_m j layer) :
    x ∈ greedyRawStep succs j layer := by
  dsimp [greedyKeptStep] at hx
  split_ifs at hx
  · exact (List.mergeSort_perm _ _).subset (List.mem_of_mem_take hx)
  · exact hx

/-- `greedyRestrictedMDD` is unconditionally full and well-formed. -/
theorem greedyRestrictedMDD_isFull (s₀ : S) (succs : Fin n → S → List (L × S × K)) (w_m : ℕ) :
    (greedyRestrictedMDD s₀ succs w_m).IsFull := by
  classical
  rw [MDD.isFull_iff, MDD.isWellFormed_iff]
  refine ⟨⟨Fin.zero_le _, by simp [greedyRestrictedMDD], by simp [greedyRestrictedMDD],
    fun i hi ↦ ?_, fun j a ha ↦ ?_⟩, rfl, rfl⟩
  · rcases hi with hlt | hgt
    · exact absurd hlt (Fin.not_lt_zero i)
    · exfalso; have : n < i.1 := hgt; have := i.2; omega
  · dsimp only [greedyRestrictedMDD] at ha ⊢
    split_ifs at ha with hjn
    · rw [List.mem_toFinset, List.mem_map] at ha
      rcases ha with ⟨v, _, rfl⟩
      have hx_kept : (greedyKeptStep succs w_m j (greedyLayerRec s₀ succs w_m j.1))[v] ∈
          greedyKeptStep succs w_m j (greedyLayerRec s₀ succs w_m j.1) :=
        List.getElem_mem v.2
      obtain ⟨hx_len, -⟩ := greedyRawStep_mem (greedyKeptStep_mem_raw hx_kept)
      refine ⟨?_, ?_⟩
      · by_cases hj0 : j.1 = 0
        · have h1 : (greedyLayerRec s₀ succs w_m j.1).length = 1 := by rw [hj0]; rfl
          rw [h1] at hx_len
          simp only [Fin.val_castSucc, hj0, ↓reduceIte, Finset.mem_singleton] at *
          exact Nat.lt_one_iff.mp hx_len
        · have hjne : j.1 ≠ n := by omega
          simp only [Fin.val_castSucc, hj0, ↓reduceIte, hjne, Finset.mem_range]; exact hx_len
      · have hs0 : j.1 + 1 ≠ 0 := by omega
        have hsn : j.1 + 1 ≠ n := by omega
        simp only [Fin.val_succ, hs0, ↓reduceIte, hsn, Finset.mem_range, greedyLayerRec, j.2,
          ↓reduceDIte, List.length_map]
        exact v.2
    · rw [List.mem_toFinset, List.mem_map] at ha
      rcases ha with ⟨x, hx_kept, rfl⟩
      obtain ⟨hx_len, -⟩ := greedyRawStep_mem (greedyKeptStep_mem_raw hx_kept)
      refine ⟨?_, ?_⟩
      · by_cases hj0 : j.1 = 0
        · have h1 : (greedyLayerRec s₀ succs w_m j.1).length = 1 := by rw [hj0]; rfl
          rw [h1] at hx_len
          simp only [Fin.val_castSucc, hj0, ↓reduceIte, Finset.mem_singleton]
          exact Nat.lt_one_iff.mp hx_len
        · have hjne : j.1 ≠ n := by omega
          simp only [Fin.val_castSucc, hj0, ↓reduceIte, hjne, Finset.mem_range]; exact hx_len
      · have hsn : j.1 + 1 = n := by omega
        simp only [Fin.val_succ, hsn]
        split_ifs <;> exact Finset.mem_singleton_self 0

/-- Whenever `1 ≤ w_m`, `greedyRestrictedMDD` has maximum width at most `w_m`. -/
theorem greedyRestrictedMDD_width_le (s₀ : S) (succs : Fin n → S → List (L × S × K)) {w_m : ℕ}
    (hwm : 1 ≤ w_m) : (greedyRestrictedMDD s₀ succs w_m).width ≤ w_m := by
  rw [MDD.width_def]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [MDD.layerWidth_def]
  dsimp only [greedyRestrictedMDD]
  split_ifs with hi0 hin
  · simpa using hwm
  · simpa using hwm
  · have hi_lt : i.1 < n := by have := i.2; omega
    exact (Finset.card_range _).trans_le (greedyLayerRec_length_le s₀ succs hwm i.1 hi_lt)

private lemma greedyRestrictedMDD_arc_spec {s₀ : S} {succs : Fin n → S → List (L × S × K)}
    {w_m : ℕ} (j : Fin n) {a : MDArc L K}
    (ha : a ∈ (greedyRestrictedMDD s₀ succs w_m).arcs j) :
    ∃ (hsrc : a.src < (greedyLayerRec s₀ succs w_m j.1).length)
      (s' : S), (a.label, s', a.val) ∈ succs j ((greedyLayerRec s₀ succs w_m j.1)[a.src]'hsrc).1 ∧
      (j.1 + 1 < n → ∃ (hdst : a.dst < (greedyLayerRec s₀ succs w_m (j.1 + 1)).length),
        ((greedyLayerRec s₀ succs w_m (j.1 + 1))[a.dst]'hdst).1 = s') := by
  classical
  dsimp only [greedyRestrictedMDD] at ha
  split_ifs at ha with hjn
  · rw [List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨v, _, rfl⟩
    let kept := greedyKeptStep succs w_m j (greedyLayerRec s₀ succs w_m j.1)
    have hx_kept : kept[v] ∈ kept := List.getElem_mem v.2
    obtain ⟨hx_len, hsucc⟩ := greedyRawStep_mem (greedyKeptStep_mem_raw hx_kept)
    refine ⟨hx_len, (kept[v]).2.2.1, hsucc, fun _ ↦ ?_⟩
    have hdst_len : v.1 < (greedyLayerRec s₀ succs w_m (j.1 + 1)).length := by
      simp only [greedyLayerRec, j.2, ↓reduceDIte, List.length_map]; exact v.2
    refine ⟨hdst_len, ?_⟩
    simp only [greedyLayerRec, j.2, ↓reduceDIte, List.getElem_map]
    rfl
  · rw [List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨x, hx_kept, rfl⟩
    obtain ⟨hx_len, hsucc⟩ := greedyRawStep_mem (greedyKeptStep_mem_raw hx_kept)
    exact ⟨hx_len, x.2.2.1, hsucc, fun h ↦ absurd h hjn⟩

/-- **Restricted Soundness of `greedyRestrictedMDD`**: whenever every full transition chain of
`(s₀, succs)` represents a feasible solution `x ∈ feasible` with `obj x ≤ w`,
`greedyRestrictedMDD s₀ succs w_m` is restricted for `(feasible, obj)`. -/
theorem greedyRestrictedMDD_isRestricted (s₀ : S) (succs : Fin n → S → List (L × S × K))
    (w_m : ℕ) {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hsound : ∀ x w, TransitionFeasible s₀ succs x w → x ∈ feasible ∧ obj x ≤ w) :
    (greedyRestrictedMDD s₀ succs w_m).IsRestricted feasible obj := by
  let M := greedyRestrictedMDD s₀ succs w_m
  have hFull := greedyRestrictedMDD_isFull s₀ succs w_m
  refine ⟨hFull, fun hF p ↦ ?_⟩
  have hprefix : ∀ (m : ℕ), m ≤ n → ∀ (v : M.Vertex) (hv : v.1.1.1 = m),
      ∀ (q : Quiver.Path M.rootNode v),
      ∃ (σ : Fin (m + 1) → S) (c : Fin m → K),
        σ 0 = s₀ ∧ q.addWeight M.arcWeight = ∑ i : Fin m, c i ∧
        (∀ hmn : m < n, ∃ hlen : v.1.2 < (greedyLayerRec s₀ succs w_m m).length,
          ((greedyLayerRec s₀ succs w_m m)[v.1.2]'hlen).1 = σ ⟨m, Nat.lt_succ_self m⟩) ∧
        (∀ i : Fin m,
          ((M.pathLabels q)[i.1]'(by
            rw [M.pathLabels_length, hv, M.rootNode_val, hFull.rootLayer_eq]
            simp only [Fin.val_zero, Nat.sub_zero]; exact i.2),
            σ i.succ, c i) ∈ succs ⟨i.1, by omega⟩ (σ i.castSucc)) := by
    intro m hm v hv q
    induction m generalizing v with
    | zero =>
      have hp0 : q.length = 0 := by
        have hl := M.path_length_add_layer q
        rw [M.rootNode_val, hFull.rootLayer_eq, hv] at hl; simpa using hl
      obtain rfl := Quiver.Path.eq_of_length_zero q hp0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero q hp0
      have hv0 : M.rootNode.1.2 = 0 := congrArg Prod.snd M.rootNode_val
      exact ⟨fun _ ↦ s₀, Fin.elim0, rfl, by simp,
        fun _ ↦ ⟨by rw [hv0]; simp [greedyLayerRec], rfl⟩, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      have hp_ne : q.length ≠ 0 := by
        have hl := M.path_length_add_layer q
        rw [M.rootNode_val, hFull.rootLayer_eq, hv] at hl; simp at hl; omega
      obtain ⟨w, q₀, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons q).mp hp_ne
      have hw_layer : w.1.1.1 = k := by have := M.arrow_layer_succ e; omega
      have hkn : k < n := hm
      obtain ⟨σ₀, c₀, hσ₀, hwt₀, hw_state, hstep₀⟩ := ih hkn.le w hw_layer q₀
      have hstep_e : M.arrowStep e = ⟨k, hkn⟩ := Fin.ext (by
        have hs := congrArg (Fin.val ∘ Prod.fst) (M.arrow_castSucc_src e)
        simpa [Fin.val_castSucc, hw_layer] using hs)
      have ha_mem : M.arrowArc e ∈ M.arcs ⟨k, hkn⟩ := hstep_e ▸ M.arrowArc_mem e
      obtain ⟨hsrc_len, s', hs'_succ, hs'_layer⟩ := greedyRestrictedMDD_arc_spec ⟨k, hkn⟩ ha_mem
      have hsrc_eq : (M.arrowArc e).src = w.1.2 := congrArg Prod.snd (M.arrow_castSucc_src e)
      have hdst_eq : (M.arrowArc e).dst = v.1.2 := congrArg Prod.snd (M.arrow_succ_dst e)
      obtain ⟨hw_len, hw_eq⟩ := hw_state hkn
      have hw_state_eq : ((greedyLayerRec s₀ succs w_m k)[(M.arrowArc e).src]'hsrc_len).1 =
          σ₀ ⟨k, Nat.lt_succ_self k⟩ := by
        simpa [hsrc_eq] using hw_eq
      rw [hw_state_eq] at hs'_succ
      let σ : Fin (k + 2) → S := Fin.snoc σ₀ s'
      let c : Fin (k + 1) → K := Fin.snoc c₀ (M.arrowVal e)
      refine ⟨σ, c, ?_, ?_, fun hk1 ↦ ?_, fun i ↦ ?_⟩
      · simpa [σ, Fin.snoc_castSucc] using hσ₀
      · rw [Quiver.Path.addWeight_cons, hwt₀, Fin.sum_univ_castSucc]
        simp [c]
      · obtain ⟨hdst_len, hdst_st⟩ := hs'_layer hk1
        refine ⟨by simpa [hdst_eq] using hdst_len, ?_⟩
        have hsn : σ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = s' := by
          have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
          rw [hlast]; exact Fin.snoc_last (α := fun _ ↦ S) s' σ₀
        rw [hsn]; simpa [hdst_eq] using hdst_st
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hlen_q₀ : (M.pathLabels q₀).length = k := by
            rw [M.pathLabels_length, hw_layer, M.rootNode_val, hFull.rootLayer_eq]; simp
          have hle_k : (M.pathLabels q₀).length ≤ k := hlen_q₀.le
          have hlbl_last : (M.pathLabels (q₀.cons e))[k]'(by
              rw [M.pathLabels_cons, List.length_append, List.length_singleton, hlen_q₀]; omega) =
              (M.arrowArc e).label := by
            have heq : M.pathLabels (q₀.cons e) = M.pathLabels q₀ ++ [(M.arrowArc e).label] :=
              M.pathLabels_cons q₀ e
            simp only [heq, List.getElem_append_right hle_k, hlen_q₀, Nat.sub_self,
              List.getElem_singleton]
          have h_sig_last : σ (Fin.last (k + 1)) = s' := Fin.snoc_last (α := fun _ ↦ S) s' σ₀
          have h_c_last : c (Fin.last k) = (M.arrowArc e).val :=
            Fin.snoc_last (α := fun _ ↦ K) (M.arrowVal e) c₀
          have h_sig_cast : σ (Fin.last k).castSucc = σ₀ (Fin.last k) :=
            Fin.snoc_castSucc (α := fun _ ↦ S) s' σ₀ (Fin.last k)
          change ((M.pathLabels (q₀.cons e))[k]'_, σ (Fin.last (k + 1)), c (Fin.last k)) ∈
            succs ⟨k, hkn⟩ (σ (Fin.last k).castSucc)
          rw [hlbl_last, h_sig_last, h_c_last, h_sig_cast]
          exact hs'_succ
        · have hlen_q₀ : (M.pathLabels q₀).length = k := by
            rw [M.pathLabels_length, hw_layer, M.rootNode_val, hFull.rootLayer_eq]; simp
          have hlt_j : j.1 < (M.pathLabels q₀).length := hlen_q₀.symm ▸ j.2
          have hlbl_j : (M.pathLabels (q₀.cons e))[j.1]'(by
              rw [M.pathLabels_cons, List.length_append, List.length_singleton, hlen_q₀]; omega) =
              (M.pathLabels q₀)[j.1]'hlt_j := by
            simp only [M.pathLabels_cons, List.getElem_append_left hlt_j]
          have h1 : σ j.castSucc.succ = σ₀ j.succ := by
            rw [← Fin.castSucc_succ]; exact Fin.snoc_castSucc (α := fun _ ↦ S) s' σ₀ j.succ
          have h2 : σ j.castSucc.castSucc = σ₀ j.castSucc :=
            Fin.snoc_castSucc (α := fun _ ↦ S) s' σ₀ j.castSucc
          have h3 : c j.castSucc = c₀ j := Fin.snoc_castSucc (α := fun _ ↦ K) (M.arrowVal e) c₀ j
          simp only [Fin.val_castSucc]
          rw [hlbl_j, h1, h2, h3]; exact hstep₀ j
  obtain ⟨σ, c, hσ0, hwt, -, hsteps⟩ := hprefix n le_rfl M.termNode
    (by rw [M.termNode_val, hFull.termLayer_eq]) p
  refine hsound (M.pathAssign hF p) (p.addWeight M.arcWeight) ⟨σ, c, hσ0, hwt, fun j ↦ ?_⟩
  simpa [M.pathAssign_def] using hsteps j

end GreedyBuild

end GreedyConstructor


/-! ### Concrete `[Nontrivial]` Greedy-Restriction Witness (`n = 3`) -/

section RestrictionWitnesses

/-- Concrete greedy restricted MDD built top-down for the 3-stage `sampleFeasible` transitions
with width limit `w_m = 1`. -/
noncomputable def sampleGreedyRestrictedMDD : MDD 3 ℕ ℤ :=
  greedyRestrictedMDD ([] : List ℕ) (fun j s ↦
    match j.1 with
    | 0 => [(0, [0], 0), (1, [1], 3)]
    | 1 => if s = [0] then [(1, [0, 1], 1)] else if s = [1] then [(0, [1, 0], 0)] else []
    | _ => if s = [0, 1] then [(2, [0, 1, 2], 4)]
      else if s = [1, 0] then [(2, [1, 0, 2], 4)] else []) 1


/-- **Concrete `[Nontrivial]` Greedy Restricted Witness (`n = 3, w_m = 1`)**:
`sampleGreedyRestrictedMDD` is full, has width `≤ 1`, and satisfies `IsRestricted sampleFeasible
sampleObj`. -/
theorem exists_nontrivial_greedyRestricted_witness :
    Nontrivial (Fin 3) ∧
      sampleGreedyRestrictedMDD.IsFull ∧
      sampleGreedyRestrictedMDD.width ≤ 1 ∧
      sampleGreedyRestrictedMDD.IsRestricted sampleFeasible sampleObj ∧
      probOptVal sampleFeasible sampleObj ≤ sampleGreedyRestrictedMDD.shortestValue := by
  let succs3 : Fin 3 → List ℕ → List (ℕ × List ℕ × ℤ) := fun j s ↦
    match j.1 with
    | 0 => [(0, [0], 0), (1, [1], 3)]
    | 1 => if s = [0] then [(1, [0, 1], 1)] else if s = [1] then [(0, [1, 0], 0)] else []
    | _ => if s = [0, 1] then [(2, [0, 1, 2], 4)]
      else if s = [1, 0] then [(2, [1, 0, 2], 4)] else []
  have hFull := greedyRestrictedMDD_isFull ([] : List ℕ) succs3 1
  have hw := greedyRestrictedMDD_width_le ([] : List ℕ) succs3 (by decide : 1 ≤ 1)
  have hRes : sampleGreedyRestrictedMDD.IsRestricted sampleFeasible sampleObj := by
    refine greedyRestrictedMDD_isRestricted ([] : List ℕ) succs3 1
      fun x w ⟨σ, c, hσ0, hwt, hstep⟩ ↦ ?_
    have h0 : (x 0, σ 1, c 0) ∈ [(0, [0], 0), (1, [1], 3)] := hstep 0
    have h1 : (x 1, σ 2, c 1) ∈ (if σ 1 = [0] then [(1, [0, 1], 1)]
      else if σ 1 = [1] then [(0, [1, 0], 0)] else []) := hstep 1
    have h2 : (x 2, σ 3, c 2) ∈ (if σ 2 = [0, 1] then [(2, [0, 1, 2], 4)]
      else if σ 2 = [1, 0] then [(2, [1, 0, 2], 4)] else []) := hstep 2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h0
    rcases h0 with ⟨hx0, hσ1, hc0⟩ | ⟨hx0, hσ1, hc0⟩
    · simp only [hσ1, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨hx1, hσ2, hc1⟩
      simp only [hσ2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h2
      rcases h2 with ⟨hx2, -, hc2⟩
      have hx_eq : x = ![0, 1, 2] := by ext i; fin_cases i <;> simp [hx0, hx1, hx2]
      refine ⟨hx_eq ▸ .inl rfl, ?_⟩
      rw [hx_eq, hwt, Fin.sum_univ_three, hc0, hc1, hc2]
      simp [sampleObj_apply]
    · have hne : ([1] : List ℕ) ≠ [0] := by decide
      simp only [hσ1, hne, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨hx1, hσ2, hc1⟩
      have hne2 : ([1, 0] : List ℕ) ≠ [0, 1] := by decide
      simp only [hσ2, hne2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h2
      rcases h2 with ⟨hx2, -, hc2⟩
      have hx_eq : x = ![1, 0, 2] := by ext i; fin_cases i <;> simp [hx0, hx1, hx2]
      refine ⟨hx_eq ▸ .inr rfl, ?_⟩
      rw [hx_eq, hwt, Fin.sum_univ_three, hc0, hc1, hc2]
      simp [sampleObj_apply]
  exact ⟨inferInstance, hFull, hw, hRes, hRes.probOptVal_le_shortestValue_of_finite
    sampleFeasible_finite⟩

end RestrictionWitnesses

end Optimization.DecisionDiagram
