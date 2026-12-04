module

public import PaperLib.Optimization.DecisionDiagram.Basic

/-!
# Decision Diagram Subgraph Peeling, Dead-Node Pruning, and State-Aligned Relaxations

Reusable theory for top-down subgraph peeling (`peel`), iterative dead-node pruning
(`pruneDeadNodes`), exact path-space partitioning, dual bound monotonicity, optimal-path exact-node
selection heuristics (last exact parent vs. frontier exact node), and state-aligned width-bounded
initial multivalued decision diagrams (`stateAlignedInitMDD`) with exact arc-value preservation.

## Main declarations

- `Optimization.DecisionDiagram.MDD.inArcs`, `Optimization.DecisionDiagram.MDD.outArcs`,
  `Optimization.DecisionDiagram.MDD.prefixSol`, `Optimization.DecisionDiagram.MDD.completedSol`.
- `Optimization.DecisionDiagram.MDD.peelNodes`,
  `Optimization.DecisionDiagram.MDD.backwardReachNodes`,
  `Optimization.DecisionDiagram.MDD.hasNoDeadNodes`,
  `Optimization.DecisionDiagram.MDD.pruneDeadNodes`,
  `Optimization.DecisionDiagram.MDD.IsWellFormed.pruneDeadNodes_sol`,
  `Optimization.DecisionDiagram.MDD.IsWellFormed.pruneDeadNodes_shortestValue`.
- `Optimization.DecisionDiagram.MDD.peeledSubdiagram`,
  `Optimization.DecisionDiagram.MDD.rawRemainder`,
  `Optimization.DecisionDiagram.MDD.peeledRemainder`,
  `Optimization.DecisionDiagram.MDD.peel`.
- `Optimization.DecisionDiagram.MDD.peeledSubdiagram_totalNodes_le`,
  `Optimization.DecisionDiagram.MDD.IsWellFormed.sol_eq_peeledRemainder_union_completed`,
  `Optimization.DecisionDiagram.MDD.shortestValue_le_peeledRemainder`,
  `Optimization.DecisionDiagram.MDD.IsWellFormed.shortestValue_eq_min_peel`,
  `Optimization.DecisionDiagram.MDD.IsWellFormed.shortestValue_lt_peeledRemainder`.
- `Optimization.DecisionDiagram.MDD.isFrontierExactOnPath`,
  `Optimization.DecisionDiagram.MDD.isLastExactParentOnPath`,
  `Optimization.DecisionDiagram.MDD.exists_unique_frontierExactOnPath`,
  `Optimization.DecisionDiagram.MDD.exists_unique_lastExactParentOnPath`,
  `Optimization.DecisionDiagram.MDD.lastExact_layer_le_frontier_layer`.
- `Optimization.DecisionDiagram.MDD.IsIncomingLabelUniform`,
  `Optimization.DecisionDiagram.MDD.IsPairwiseArcSimple`,
  `Optimization.DecisionDiagram.MDD.card_inArcs_le_width_of_isPairwiseArcSimple`,
  `Optimization.DecisionDiagram.stateAlignedInitMDD`,
  `Optimization.DecisionDiagram.peelLayerOneSharpnessMDD`,
  `Optimization.DecisionDiagram.exists_nontrivial_peel_witness`.
-/

@[expose] public section

namespace Optimization.DecisionDiagram

namespace MDD

/-! ### Incident Arcs, Subdiagram Walk Transfer, and Layer-Splitting -/

section WalkInfrastructure
variable {n : ℕ} {L K : Type*}

/-- Incoming arcs at step `j : Fin n` ending at node identifier `v : ℕ` on layer `j.succ`. -/
def inArcs (M : MDD n L K) (j : Fin n) (v : ℕ) : Finset (MDArc L K) :=
  (M.arcs j).filter fun a ↦ a.dst = v
lemma inArcs_def (M : MDD n L K) (j : Fin n) (v : ℕ) :
    M.inArcs j v = (M.arcs j).filter fun a ↦ a.dst = v := rfl
@[simp, grind =] lemma mem_inArcs_iff (M : MDD n L K) (j : Fin n) (v : ℕ) {a : MDArc L K} :
    a ∈ M.inArcs j v ↔ a ∈ M.arcs j ∧ a.dst = v := Finset.mem_filter

/-- Outgoing arcs at step `j : Fin n` originating at node identifier `u : ℕ` on layer
`j.castSucc`. -/
def outArcs (M : MDD n L K) (j : Fin n) (u : ℕ) : Finset (MDArc L K) :=
  (M.arcs j).filter fun a ↦ a.src = u
lemma outArcs_def (M : MDD n L K) (j : Fin n) (u : ℕ) :
    M.outArcs j u = (M.arcs j).filter fun a ↦ a.src = u := rfl
@[simp, grind =] lemma mem_outArcs_iff (M : MDD n L K) (j : Fin n) (u : ℕ) {a : MDArc L K} :
    a ∈ M.outArcs j u ↔ a ∈ M.arcs j ∧ a.src = u := Finset.mem_filter

/-- Prefix label sequences realized by walks in `M` from `M.rootNode` to `u : M.Vertex`. -/
def prefixSol (M : MDD n L K) (u : M.Vertex) : Set (List L) :=
  Set.range fun p : Quiver.Path M.rootNode u ↦ M.pathLabels p
lemma prefixSol_def (M : MDD n L K) (u : M.Vertex) :
    M.prefixSol u = Set.range fun p : Quiver.Path M.rootNode u ↦ M.pathLabels p := rfl
@[simp, grind =] lemma mem_prefixSol_iff (M : MDD n L K) (u : M.Vertex) {xs : List L} :
    xs ∈ M.prefixSol u ↔ ∃ p : Quiver.Path M.rootNode u, M.pathLabels p = xs := Iff.rfl

/-- Concatenated label sequences formed by prepending `prefixLabels` to `U.Sol`. -/
def completedSol (prefixLabels : Set (List L)) (U : MDD n L K) : Set (List L) :=
  { zs | ∃ xs ∈ prefixLabels, ∃ ys ∈ U.Sol, xs ++ ys = zs }
lemma completedSol_def (prefixLabels : Set (List L)) (U : MDD n L K) :
    completedSol prefixLabels U = { zs | ∃ xs ∈ prefixLabels, ∃ ys ∈ U.Sol, xs ++ ys = zs } := rfl
@[simp, grind =] lemma mem_completedSol_iff (prefixLabels : Set (List L)) (U : MDD n L K)
    {zs : List L} :
    zs ∈ completedSol prefixLabels U ↔ ∃ xs ∈ prefixLabels, ∃ ys ∈ U.Sol, xs ++ ys = zs := Iff.rfl

/-- Predicate stating that every arrow along `p : Quiver.Path u v` in `M` belongs to the
step-indexed arc family `S`. -/
def pathArcsMem (M : MDD n L K) (S : Fin n → Finset (MDArc L K)) :
    ∀ {u v : M.Vertex}, Quiver.Path u v → Prop
  | _, _, .nil => True
  | _, _, .cons q e => M.pathArcsMem S q ∧ M.arrowArc e ∈ S (M.arrowStep e)
@[simp] lemma pathArcsMem_nil (M : MDD n L K) (S : Fin n → Finset (MDArc L K))
    (u : M.Vertex) : M.pathArcsMem S (Quiver.Path.nil : Quiver.Path u u) := by simp [pathArcsMem]
@[simp, grind =] lemma pathArcsMem_cons (M : MDD n L K) (S : Fin n → Finset (MDArc L K))
    {u v w : M.Vertex} (q : Quiver.Path u v) (e : v ⟶ w) :
    M.pathArcsMem S (q.cons e) ↔ M.pathArcsMem S q ∧ M.arrowArc e ∈ S (M.arrowStep e) := by
  simp [pathArcsMem]
lemma pathArcsMem_comp (M : MDD n L K) (S : Fin n → Finset (MDArc L K))
    {u v w : M.Vertex} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    M.pathArcsMem S (p.comp q) ↔ M.pathArcsMem S p ∧ M.pathArcsMem S q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Quiver.Path.comp_cons, pathArcsMem_cons, pathArcsMem_cons, ih, and_assoc]
lemma pathArcsMem_of_subset {M : MDD n L K} {S : Fin n → Finset (MDArc L K)}
    (hsub : ∀ j : Fin n, M.arcs j ⊆ S j) {u v : M.Vertex} (p : Quiver.Path u v) :
    M.pathArcsMem S p := by
  induction p with
  | nil => simp
  | cons q e ih => rw [pathArcsMem_cons]; exact ⟨ih, hsub _ (M.arrowArc_mem e)⟩

/-- Walk transfer lemma from `M₁` to `M₂`: whenever every arc traversed by `p` lies in `M₂.arcs`
and the endpoints carry identical `(layer, nodeId)` pairs, there is a walk `p'` in `M₂` with
identical `pathLabels`, `vertices` coordinates, and `addWeight`. -/
theorem exists_transferPath {M₁ M₂ : MDD n L K} {u₁ v₁ : M₁.Vertex}
    (p : Quiver.Path u₁ v₁) (u₂ v₂ : M₂.Vertex) (hu : u₁.1 = u₂.1) (hv : v₁.1 = v₂.1)
    (hp : M₁.pathArcsMem M₂.arcs p) :
    ∃ p' : Quiver.Path u₂ v₂,
      M₂.pathLabels p' = M₁.pathLabels p ∧
      p'.vertices.map (fun v ↦ v.1) = p.vertices.map (fun v ↦ v.1) ∧
      ∀ [AddMonoid K], p'.addWeight M₂.arcWeight = p.addWeight M₁.arcWeight := by
  induction p generalizing v₂ with
  | nil =>
    obtain rfl : u₂ = v₂ := Subtype.ext (hu.symm.trans hv)
    refine ⟨Quiver.Path.nil, by simp, congrArg (· :: []) hu.symm, ?_⟩
    intro _; simp
  | @cons b c q e ih =>
    obtain ⟨hq, he⟩ := (M₁.pathArcsMem_cons M₂.arcs q e).mp hp
    have hb_mem : b.1 ∈ M₂.vertexFinset := by
      have hs := M₁.arrow_castSucc_src e; rw [← hs]; exact M₂.arc_src_mem_vertexFinset he
    let w₂ : M₂.Vertex := ⟨b.1, hb_mem⟩
    obtain ⟨q', hlbl, hverts, hwt⟩ := ih w₂ rfl hq
    let e' : w₂ ⟶ v₂ := Arrow.mk' (M₁.arrowStep e) (M₁.arrowArc e) he
      (M₁.arrow_castSucc_src e) ((M₁.arrow_succ_dst e).trans hv)
    refine ⟨q'.cons e', ?_, ?_, ?_⟩
    · rw [M₂.pathLabels_cons, M₁.pathLabels_cons, hlbl, M₁.arrowLabel_eq_arrowArc_label]; rfl
    · simp only [Quiver.Path.vertices_cons, List.concat_eq_append, List.map_append,
        List.map_cons, List.map_nil, hverts, hv]
    · intro _; rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt,
        M₁.arcWeight_eq_arrowVal, M₁.arrowVal_eq_arrowArc_val]; rfl

lemma getElem_vertices_layer {M : MDD n L K} {u v : M.Vertex} (p : Quiver.Path u v)
    (m : ℕ) (hm : m < p.vertices.length) : (p.vertices[m]).1.1.1 = u.1.1.1 + m := by
  obtain ⟨w, p₁, _, _, hp₁_len, hw⟩ := p.exists_eq_comp_and_length_eq_of_lt_length m hm
  rw [← hw, ← hp₁_len, M.path_length_add_layer p₁]
lemma layer_bounds_of_mem_vertices {M : MDD n L K} {u v w : M.Vertex} (p : Quiver.Path u v)
    (hw : w ∈ p.vertices) : u.1.1 ≤ w.1.1 ∧ w.1.1 ≤ v.1.1 := by
  obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices hw
  have h1 := M.path_length_add_layer p₁; have h2 := M.path_length_add_layer p₂
  exact ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega)⟩

/-- Any walk in `M` visits each layer at most once: two vertices in `p.vertices` with equal layer
indices are equal. -/
theorem eq_of_mem_vertices_of_layer_eq {M : MDD n L K} {u v w₁ w₂ : M.Vertex}
    (p : Quiver.Path u v) (hw₁ : w₁ ∈ p.vertices) (hw₂ : w₂ ∈ p.vertices)
    (hlayer : w₁.1.1 = w₂.1.1) : w₁ = w₂ := by
  obtain ⟨m₁, hm₁, rfl⟩ := List.getElem_of_mem hw₁; obtain ⟨m₂, hm₂, rfl⟩ := List.getElem_of_mem hw₂
  have hl₁ := getElem_vertices_layer p m₁ hm₁; have hl₂ := getElem_vertices_layer p m₂ hm₂
  have heq : m₁ = m₂ := by
    have hval : (p.vertices[m₁]).1.1.1 = (p.vertices[m₂]).1.1.1 := congrArg Fin.val hlayer; omega
  subst heq; rfl

/-- Every walk `p : Quiver.Path u v` in `M` splits uniquely at every intermediate layer `k` with
`u.1.1 ≤ k` and `k ≤ v.1.1`. -/
theorem exists_split_at_layer {M : MDD n L K} {u v : M.Vertex} (p : Quiver.Path u v)
    (k : Fin (n + 1)) (huk : u.1.1 ≤ k) (hkv : k ≤ v.1.1) :
    ∃ (w : M.Vertex) (p₁ : Quiver.Path u w) (p₂ : Quiver.Path w v),
      w.1.1 = k ∧ w ∈ p.vertices ∧ p = p₁.comp p₂ := by
  have hp_len := M.path_length_add_layer p
  have hd : k.1 - u.1.1.1 ≤ p.length := by
    have := Fin.le_iff_val_le_val.mp huk; have := Fin.le_iff_val_le_val.mp hkv; omega
  obtain ⟨w, p₁, p₂, hp_eq, hp₁_len⟩ := p.exists_eq_comp_of_le_length hd
  have hw_layer : w.1.1 = k := Fin.ext (by
    have h1 := M.path_length_add_layer p₁; have := Fin.le_iff_val_le_val.mp huk; omega)
  exact ⟨w, p₁, p₂, hw_layer, hp_eq ▸ Quiver.Path.vertices_comp p₁ p₂ ▸
    List.mem_append_right _ p₂.start_mem_vertices, hp_eq⟩

lemma arrow_endpoints_mem_vertices_of_cons_comp {M : MDD n L K} {u v x y : M.Vertex}
    (p₁ : Quiver.Path u x) (e : x ⟶ y) (p₂ : Quiver.Path y v) :
    x ∈ ((p₁.cons e).comp p₂).vertices ∧ y ∈ ((p₁.cons e).comp p₂).vertices := by
  refine ⟨?_, ?_⟩
  · rw [Quiver.Path.vertices_comp]; apply List.mem_append_left
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.dropLast_append_of_ne_nil (by simp)]
    simp
  · rw [Quiver.Path.vertices_comp]; exact List.mem_append_right _ p₂.start_mem_vertices

private lemma path_comp_cons_left {M : MDD n L K} {u x y z : M.Vertex}
    (q : Quiver.Path u x) (e : x ⟶ y) (s : Quiver.Path y z) :
    (q.cons e).comp s = q.comp ((Quiver.Path.nil.cons e).comp s) := by
  induction s with | nil => simp | cons s' f ihs => simp [Quiver.Path.comp_cons, ihs]

end WalkInfrastructure

/-! ### Top-Down Reachability, Backward Reachability, and Dead-Node Pruning -/

section DeadNodePruning
variable {n : ℕ} {L K : Type*}

/-- Auxiliary forward-reachability recursion computing node identifiers at layer index `m : ℕ`
reachable from `(k, u)` in `M`. -/
def peelNodesAux (M : MDD n L K) (k u : ℕ) : ℕ → Finset ℕ
  | 0 => if k = 0 then {u} else ∅
  | m + 1 => if m + 1 < k then ∅ else if m + 1 = k then {u}
    else if hm : m < n then
      ((M.arcs ⟨m, hm⟩).filter fun a ↦ a.src ∈ M.peelNodesAux k u m).image MDArc.dst
    else ∅

/-- Node identifiers on layer `i : Fin (n + 1)` reachable top-down in `M` starting from split node
`(k, u)`. -/
def peelNodes (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (i : Fin (n + 1)) : Finset ℕ :=
  M.peelNodesAux k.1 u i.1
lemma peelNodes_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (i : Fin (n + 1)) :
    M.peelNodes k u i = M.peelNodesAux k.1 u i.1 := rfl
@[simp, grind =] lemma peelNodes_of_lt (M : MDD n L K) {k i : Fin (n + 1)} (u : ℕ) (hi : i < k) :
    M.peelNodes k u i = ∅ := by
  rw [peelNodes_def]; have hlt : i.1 < k.1 := hi
  rcases hi_eq : i.1 with _ | m
  · have hk_ne : k.1 ≠ 0 := by omega
    simp [peelNodesAux, hk_ne]
  · have hm_lt : m + 1 < k.1 := by omega
    simp [peelNodesAux, hm_lt]
@[simp, grind =] lemma peelNodes_self (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    M.peelNodes k u k = {u} := by
  rw [peelNodes_def]; rcases hk : k.1 with _ | m <;> simp [peelNodesAux]
@[simp, grind =] lemma peelNodes_succ_of_le (M : MDD n L K) {k : Fin (n + 1)} (u : ℕ)
    {j : Fin n} (hj : k ≤ j.castSucc) :
    M.peelNodes k u j.succ =
      ((M.arcs j).filter fun a ↦ a.src ∈ M.peelNodes k u j.castSucc).image MDArc.dst := by
  have hle : k.1 ≤ j.1 := hj; have h1 : ¬ j.1 + 1 < k.1 := by omega
  have h2 : j.1 + 1 ≠ k.1 := by omega
  rw [peelNodes_def, peelNodes_def, Fin.val_succ, Fin.val_castSucc, peelNodesAux]
  simp only [h1, ↓reduceIte, h2, j.2, ↓reduceDIte]

lemma peelNodes_subset_nodes {M : MDD n L K} (hwf : M.IsWellFormed) {k : Fin (n + 1)} {u : ℕ}
    (hu : u ∈ M.nodes k) (i : Fin (n + 1)) : M.peelNodes k u i ⊆ M.nodes i := by
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · rw [M.peelNodes_of_lt u hlt]; exact Finset.empty_subset _
  · rw [M.peelNodes_self]; exact Finset.singleton_subset_iff.mpr hu
  · have hi_pos : 0 < i.1 := by have : k.1 < i.1 := hgt; omega
    let j : Fin n := ⟨i.1 - 1, by omega⟩
    have hj_succ : j.succ = i := Fin.ext (by simp [j]; omega)
    have hj_le : k ≤ j.castSucc :=
      Fin.le_iff_val_le_val.mpr (by have : k.1 < i.1 := hgt; simp [j]; omega)
    rw [← hj_succ, M.peelNodes_succ_of_le u hj_le]
    intro m hm; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    exact hwf.dst_mem (Finset.mem_filter.mp ha).1

/-- Exact walk-reachability characterization of `M.peelNodes k u i`. -/
theorem mem_peelNodes_iff {M : MDD n L K} {k : Fin (n + 1)} {u : ℕ} {uV : M.Vertex}
    (huV : uV.1 = (k, u)) {i : Fin (n + 1)} {m : ℕ} :
    m ∈ M.peelNodes k u i ↔ ∃ v : M.Vertex, v.1 = (i, m) ∧ Nonempty (Quiver.Path uV v) := by
  induction hi_val : i.1 using Nat.strong_induction_on generalizing i m with
  | _ idx ih =>
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · rw [M.peelNodes_of_lt u hlt]
      simp only [Finset.notMem_empty, false_iff, not_exists, not_and, not_nonempty_iff]
      refine fun v hv ↦ ⟨fun p ↦ ?_⟩
      have hlen := M.path_length_add_layer p; have hlt_val : i.1 < k.1 := hlt
      rw [huV, hv] at hlen; change k.1 + p.length = i.1 at hlen; omega
    · rw [M.peelNodes_self, Finset.mem_singleton]
      refine ⟨fun hmu ↦ hmu ▸ ⟨uV, huV, ⟨Quiver.Path.nil⟩⟩, fun ⟨v, hv, ⟨p⟩⟩ ↦ ?_⟩
      have hlen := M.path_length_add_layer p
      have hp0 : p.length = 0 := by rw [huV, hv] at hlen; change i.1 + p.length = i.1 at hlen; omega
      obtain rfl := Quiver.Path.eq_of_length_zero p hp0
      exact (Prod.mk.inj (huV.symm.trans hv)).2.symm
    · have hi_pos : 0 < i.1 := by have : k.1 < i.1 := hgt; omega
      let j : Fin n := ⟨i.1 - 1, by have := i.2; omega⟩
      have hj_succ : j.succ = i := Fin.ext (by simp [j]; omega)
      have hj_le : k ≤ j.castSucc :=
        Fin.le_iff_val_le_val.mpr (by have : k.1 < i.1 := hgt; change k.1 ≤ i.1 - 1; omega)
      have hj_lt_idx : j.castSucc.1 < idx := by change i.1 - 1 < idx; omega
      rw [← hj_succ, M.peelNodes_succ_of_le u hj_le]
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨a, ⟨ha, hsrc⟩, hdst⟩ ↦ ?_, fun ⟨v, hv, ⟨p⟩⟩ ↦ ?_⟩
      · obtain ⟨w, hw, ⟨q⟩⟩ := (ih j.castSucc.1 hj_lt_idx rfl).mp hsrc
        let v : M.Vertex := ⟨(j.succ, m), hdst ▸ M.arc_dst_mem_vertexFinset ha⟩
        exact ⟨v, rfl, ⟨q.cons (Arrow.mk' j a ha (by rw [hw]) (by simp [v, hdst]))⟩⟩
      · have hp_ne : p.length ≠ 0 := by
          have hlen := M.path_length_add_layer p; have hlt_val : k.1 < (j.succ).1 := hj_succ ▸ hgt
          rw [huV, hv] at hlen; change k.1 + p.length = (j.succ).1 at hlen; omega
        obtain ⟨w, q, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp hp_ne
        have hstep : M.arrowStep e = j := Fin.ext (by
          have hdst := congrArg Prod.fst (M.arrow_succ_dst e)
          rw [hv] at hdst; simpa [Fin.val_succ] using congrArg Fin.val hdst)
        have hsrc_mem : (M.arrowArc e).src ∈ M.peelNodes k u j.castSucc :=
          (ih j.castSucc.1 hj_lt_idx rfl).mpr ⟨w, hstep ▸ (M.arrow_castSucc_src e).symm, ⟨q⟩⟩
        have hdst_eq : (M.arrowArc e).dst = m := by
          have hd := congrArg Prod.snd (M.arrow_succ_dst e); rwa [hv] at hd
        exact ⟨M.arrowArc e, ⟨hstep ▸ M.arrowArc_mem e, hsrc_mem⟩, hdst_eq⟩

/-- Auxiliary backward-reachability recursion indexed by steps `d = n - i` downward from layer `n`,
collecting node identifiers that admit a directed walk to `(M.termLayer, M.terminal)`. -/
def backwardReachSteps (M : MDD n L K) : ℕ → Finset ℕ
  | 0 => if M.termLayer.1 = n then {M.terminal} else ∅
  | d + 1 => let i := n - (d + 1)
    if M.termLayer.1 < i then ∅ else if i = M.termLayer.1 then {M.terminal}
    else if hi : i < n then
      ((M.arcs ⟨i, hi⟩).filter fun a ↦ a.dst ∈ M.backwardReachSteps d).image MDArc.src
    else ∅

/-- Node identifiers on layer `i : Fin (n + 1)` that can reach `(M.termLayer, M.terminal)` in
`M`. -/
def backwardReachNodes (M : MDD n L K) (i : Fin (n + 1)) : Finset ℕ :=
  M.backwardReachSteps (n - i.1)
lemma backwardReachNodes_def (M : MDD n L K) (i : Fin (n + 1)) :
    M.backwardReachNodes i = M.backwardReachSteps (n - i.1) := rfl
@[simp, grind =] lemma backwardReachNodes_of_gt (M : MDD n L K) {i : Fin (n + 1)}
    (hi : M.termLayer < i) : M.backwardReachNodes i = ∅ := by
  rw [backwardReachNodes_def]; have hgt : M.termLayer.1 < i.1 := hi
  have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
  rcases hd : n - i.1 with _ | d
  · have hi_eq : i.1 = n := by omega
    simp [backwardReachSteps]; omega
  · have hn_sub : n - (d + 1) = i.1 := by omega
    simp [backwardReachSteps, hn_sub, hgt]
@[simp, grind =] lemma backwardReachNodes_termLayer (M : MDD n L K) :
    M.backwardReachNodes M.termLayer = {M.terminal} := by
  rw [backwardReachNodes_def]; have hle : M.termLayer.1 ≤ n := Nat.lt_succ_iff.mp M.termLayer.2
  rcases hd : n - M.termLayer.1 with _ | d
  · have heq : M.termLayer.1 = n := by omega
    simp [backwardReachSteps, heq]
  · have hn_sub : n - (d + 1) = M.termLayer.1 := by omega
    simp [backwardReachSteps, hn_sub]
@[simp, grind =] lemma backwardReachNodes_castSucc_of_le (M : MDD n L K) {j : Fin n}
    (hj : j.succ ≤ M.termLayer) :
    M.backwardReachNodes j.castSucc =
      ((M.arcs j).filter fun a ↦ a.dst ∈ M.backwardReachNodes j.succ).image MDArc.src := by
  have hj_lt : j.1 < n := j.2; have hj_le : j.1 + 1 ≤ M.termLayer.1 := hj
  let d := n - (j.1 + 1)
  have hd_succ : n - j.castSucc.1 = d + 1 := by simp [d]; omega
  have hn_sub : n - (d + 1) = j.1 := by omega
  have h1 : ¬ M.termLayer.1 < j.1 := by omega
  have h2 : j.1 ≠ M.termLayer.1 := by omega
  rw [backwardReachNodes_def, backwardReachNodes_def, hd_succ, show n - j.succ.1 = d from rfl]
  simp [backwardReachSteps, hn_sub, h1, h2, hj_lt]

/-- Exact walk-reachability characterization of `M.backwardReachNodes i` toward `M.termNode`. -/
theorem mem_backwardReachNodes_iff (M : MDD n L K) {i : Fin (n + 1)} {m : ℕ} :
    m ∈ M.backwardReachNodes i ↔
      ∃ v : M.Vertex, v.1 = (i, m) ∧ Nonempty (Quiver.Path v M.termNode) := by
  induction hd : n - i.1 using Nat.strong_induction_on generalizing i m with
  | _ idx ih =>
    rcases lt_trichotomy M.termLayer i with hgt | hterm_eq | hlt
    · rw [M.backwardReachNodes_of_gt hgt]
      simp only [Finset.notMem_empty, false_iff, not_exists, not_and, not_nonempty_iff]
      refine fun v hv ↦ ⟨fun p ↦ ?_⟩
      have hlen := M.path_length_add_layer p
      have hgt_val : M.termLayer.1 < i.1 := hgt
      rw [hv, M.termNode_val] at hlen; change i.1 + p.length = M.termLayer.1 at hlen; omega
    · subst hterm_eq
      rw [M.backwardReachNodes_termLayer, Finset.mem_singleton]
      refine ⟨fun hmt ↦ hmt ▸ ⟨M.termNode, rfl, ⟨Quiver.Path.nil⟩⟩, fun ⟨v, hv, ⟨p⟩⟩ ↦ ?_⟩
      have hlen := M.path_length_add_layer p
      have hp0 : p.length = 0 := by
        rw [hv, M.termNode_val] at hlen
        change M.termLayer.1 + p.length = M.termLayer.1 at hlen; omega
      obtain rfl := Quiver.Path.eq_of_length_zero p hp0
      exact (Prod.mk.inj hv.symm).2
    · have hi_lt : i.1 < n := by have : i.1 < M.termLayer.1 := hlt; have := M.termLayer.2; omega
      let j : Fin n := ⟨i.1, hi_lt⟩
      have hj_cast : j.castSucc = i := rfl
      have hj_le : j.succ ≤ M.termLayer :=
        Fin.le_iff_val_le_val.mpr (by have : i.1 < M.termLayer.1 := hlt; simp [j]; omega)
      have hd_lt_idx : n - j.succ.1 < idx := by simp [j, ← hd]; omega
      rw [← hj_cast, M.backwardReachNodes_castSucc_of_le hj_le]
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨a, ⟨ha, hdst⟩, hsrc⟩ ↦ ?_, fun ⟨v, hv, ⟨p⟩⟩ ↦ ?_⟩
      · obtain ⟨w, hw, ⟨q⟩⟩ := (ih (n - j.succ.1) hd_lt_idx rfl).mp hdst
        let v : M.Vertex := ⟨(j.castSucc, m), hsrc ▸ M.arc_src_mem_vertexFinset ha⟩
        exact ⟨v, rfl, ⟨(Quiver.Path.nil.cons (Arrow.mk' j a ha (by simp [v, hsrc])
          (by rw [hw]))).comp q⟩⟩
      · have hp_pos : 0 < p.length := by
          have hlen := M.path_length_add_layer p; have hlt_val : i.1 < M.termLayer.1 := hlt
          rw [hv, M.termNode_val] at hlen; change i.1 + p.length = M.termLayer.1 at hlen; omega
        obtain ⟨w, p₁, p₂, rfl, hp₁_len⟩ := p.exists_eq_comp_of_le_length (n := 1) hp_pos
        obtain ⟨u₀, p₀, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp (by omega)
        have hp₀_len : p₀.length = 0 := by rw [Quiver.Path.length_cons] at hp₁_len; omega
        obtain rfl := Quiver.Path.eq_of_length_zero p₀ hp₀_len
        have hstep : M.arrowStep e = j := Fin.ext (by
          have hs := congrArg Prod.fst (M.arrow_castSucc_src e)
          rw [hv] at hs; simpa [j] using congrArg Fin.val hs)
        have hdst_mem : (M.arrowArc e).dst ∈ M.backwardReachNodes j.succ :=
          (ih (n - j.succ.1) hd_lt_idx rfl).mpr ⟨w, hstep ▸ (M.arrow_succ_dst e).symm, ⟨p₂⟩⟩
        have hsrc_eq : (M.arrowArc e).src = m := by
          have hs := congrArg Prod.snd (M.arrow_castSucc_src e); rwa [hv] at hs
        exact ⟨M.arrowArc e, ⟨hstep ▸ M.arrowArc_mem e, hdst_mem⟩, hsrc_eq⟩

/-- An MDD `D` has *no dead nodes* if every registered node on every intermediate layer
`D.rootLayer < i < D.termLayer` has at least one incoming arc and at least one outgoing arc
(the termination invariant of Algorithm 4 lines 24–28). -/
def hasNoDeadNodes (D : MDD n L K) : Prop :=
  ∀ i : Fin (n + 1), D.rootLayer < i → i < D.termLayer → ∀ m ∈ D.nodes i,
    (∃ j : Fin n, j.succ = i ∧ (D.inArcs j m).Nonempty) ∧
    (∃ j : Fin n, j.castSucc = i ∧ (D.outArcs j m).Nonempty)

lemma hasNoDeadNodes_def (D : MDD n L K) :
    D.hasNoDeadNodes = (∀ i : Fin (n + 1), D.rootLayer < i → i < D.termLayer → ∀ m ∈ D.nodes i,
      (∃ j : Fin n, j.succ = i ∧ (D.inArcs j m).Nonempty) ∧
      (∃ j : Fin n, j.castSucc = i ∧ (D.outArcs j m).Nonempty)) := rfl
@[simp, grind =] lemma hasNoDeadNodes_iff (D : MDD n L K) :
    D.hasNoDeadNodes ↔ ∀ i : Fin (n + 1), D.rootLayer < i → i < D.termLayer → ∀ m ∈ D.nodes i,
      (∃ j : Fin n, j.succ = i ∧ (D.inArcs j m).Nonempty) ∧
      (∃ j : Fin n, j.castSucc = i ∧ (D.outArcs j m).Nonempty) := Iff.rfl

/-- Computable layer node sets surviving iterative dead-node removal in `D`: `{D.root}` at
`D.rootLayer`, `{D.terminal}` at `D.termLayer`, nodes in `D.nodes i` that lie on a root-to-terminal
walk at `D.rootLayer < i < D.termLayer`, and `∅` outside `[D.rootLayer, D.termLayer]`. -/
def prunedNodes (D : MDD n L K) (i : Fin (n + 1)) : Finset ℕ :=
  if i = D.rootLayer then {D.root}
  else if i = D.termLayer then {D.terminal}
  else if D.rootLayer < i ∧ i < D.termLayer then
    D.nodes i ∩ D.peelNodes D.rootLayer D.root i ∩ D.backwardReachNodes i
  else ∅

lemma prunedNodes_def (D : MDD n L K) (i : Fin (n + 1)) :
    D.prunedNodes i = (if i = D.rootLayer then {D.root}
      else if i = D.termLayer then {D.terminal}
      else if D.rootLayer < i ∧ i < D.termLayer then
        D.nodes i ∩ D.peelNodes D.rootLayer D.root i ∩ D.backwardReachNodes i
      else ∅) := rfl
@[simp] lemma prunedNodes_rootLayer (D : MDD n L K) : D.prunedNodes D.rootLayer = {D.root} := by
  simp [prunedNodes_def]

lemma IsWellFormed.prunedNodes_termLayer {D : MDD n L K} (hwf : D.IsWellFormed) :
    D.prunedNodes D.termLayer = {D.terminal} := by
  rw [prunedNodes_def]; by_cases hrt : D.termLayer = D.rootLayer
  · have h := (isWellFormed_iff D).mp hwf
    have hset : ({D.root} : Finset ℕ) = {D.terminal} := by rw [← h.2.1, ← hrt, h.2.2.1]
    simp [hrt, hset]
  · simp [hrt]

lemma prunedNodes_of_between (D : MDD n L K) {i : Fin (n + 1)}
    (hri : D.rootLayer < i) (hit : i < D.termLayer) :
    D.prunedNodes i = D.nodes i ∩ D.peelNodes D.rootLayer D.root i ∩ D.backwardReachNodes i := by
  simp [prunedNodes_def, hri.ne', hit.ne, hri, hit]

/-- Prune all dead internal nodes (those lacking either a path from `D.rootNode` or a path to
`D.termNode`) and their incident arcs from `D`, keeping `{D.root}` and `{D.terminal}`. -/
def pruneDeadNodes (D : MDD n L K) : MDD n L K where
  rootLayer := D.rootLayer; termLayer := D.termLayer; root := D.root; terminal := D.terminal
  nodes := D.prunedNodes
  arcs j := (D.arcs j).filter fun a ↦
    a.src ∈ D.prunedNodes j.castSucc ∧ a.dst ∈ D.prunedNodes j.succ
lemma pruneDeadNodes_def (D : MDD n L K) :
    D.pruneDeadNodes = ⟨D.rootLayer, D.termLayer, D.root, D.terminal, D.prunedNodes,
      fun j ↦ (D.arcs j).filter fun a ↦
        a.src ∈ D.prunedNodes j.castSucc ∧ a.dst ∈ D.prunedNodes j.succ⟩ := rfl
@[simp, grind =] lemma pruneDeadNodes_rootLayer (D : MDD n L K) :
    D.pruneDeadNodes.rootLayer = D.rootLayer := rfl
@[simp, grind =] lemma pruneDeadNodes_termLayer (D : MDD n L K) :
    D.pruneDeadNodes.termLayer = D.termLayer := rfl
@[simp, grind =] lemma pruneDeadNodes_root (D : MDD n L K) : D.pruneDeadNodes.root = D.root := rfl
@[simp, grind =] lemma pruneDeadNodes_terminal (D : MDD n L K) :
    D.pruneDeadNodes.terminal = D.terminal := rfl
@[simp, grind =] lemma pruneDeadNodes_nodes (D : MDD n L K) (i : Fin (n + 1)) :
    D.pruneDeadNodes.nodes i = D.prunedNodes i := rfl
@[simp, grind =] lemma pruneDeadNodes_arcs (D : MDD n L K) (j : Fin n) :
    D.pruneDeadNodes.arcs j = (D.arcs j).filter fun a ↦
      a.src ∈ D.prunedNodes j.castSucc ∧ a.dst ∈ D.prunedNodes j.succ := rfl
lemma pruneDeadNodes_arcs_subset (D : MDD n L K) (j : Fin n) :
    D.pruneDeadNodes.arcs j ⊆ D.arcs j := Finset.filter_subset _ _

lemma prunedNodes_subset {D : MDD n L K} (hwf : D.IsWellFormed) (i : Fin (n + 1)) :
    D.prunedNodes i ⊆ D.nodes i := by
  rw [prunedNodes_def]; split_ifs with h1 h2 h3
  · exact h1 ▸ Finset.singleton_subset_iff.mpr hwf.root_mem
  · exact h2 ▸ Finset.singleton_subset_iff.mpr hwf.terminal_mem
  · exact Finset.inter_subset_left.trans Finset.inter_subset_left
  · exact Finset.empty_subset _

/-- `pruneDeadNodes` preserves `IsWellFormed`. -/
theorem IsWellFormed.pruneDeadNodes {D : MDD n L K} (hwf : D.IsWellFormed) :
    D.pruneDeadNodes.IsWellFormed := by
  rw [isWellFormed_iff]
  refine ⟨hwf.rootLayer_le, D.prunedNodes_rootLayer, hwf.prunedNodes_termLayer, fun i hi ↦ ?_,
    fun j a ha ↦ (Finset.mem_filter.mp ha).2⟩
  simp only [pruneDeadNodes_nodes, pruneDeadNodes_rootLayer, pruneDeadNodes_termLayer,
    prunedNodes_def] at hi ⊢
  rcases hi with hlt | hgt
  · have h1 : i ≠ D.rootLayer := hlt.ne
    have h2 : i ≠ D.termLayer := (hlt.trans_le hwf.rootLayer_le).ne
    have h3 : ¬ (D.rootLayer < i ∧ i < D.termLayer) := fun h ↦ lt_asymm hlt h.1
    simp [h1, h2, h3]
  · have h1 : i ≠ D.rootLayer := (hwf.rootLayer_le.trans_lt hgt).ne'
    have h2 : i ≠ D.termLayer := hgt.ne'
    have h3 : ¬ (D.rootLayer < i ∧ i < D.termLayer) := fun h ↦ lt_asymm hgt h.2
    simp [h1, h2, h3]

/-- `pruneDeadNodes` preserves `IsFull`. -/
theorem IsFull.pruneDeadNodes {D : MDD n L K} (hFull : D.IsFull) : D.pruneDeadNodes.IsFull :=
  (isFull_iff _).mpr ⟨hFull.isWellFormed.pruneDeadNodes, hFull.rootLayer_eq, hFull.termLayer_eq⟩

/-- `pruneDeadNodes` never increases layer width or maximum width. -/
theorem pruneDeadNodes_width_le {D : MDD n L K} (hwf : D.IsWellFormed) :
    D.pruneDeadNodes.width ≤ D.width := by
  rw [width_def]; refine Finset.sup_le fun i _ ↦ ?_; rw [layerWidth_def]
  exact (Finset.card_le_card (prunedNodes_subset hwf i)).trans (D.card_nodes_le_width i)

/-- **Termination Invariant of Dead-Node Pruning**: for any well-formed `D`, `D.pruneDeadNodes`
has no dead internal nodes (`hasNoDeadNodes`). -/
theorem IsWellFormed.pruneDeadNodes_hasNoDeadNodes {D : MDD n L K} (hwf : D.IsWellFormed) :
    D.pruneDeadNodes.hasNoDeadNodes := by
  rw [hasNoDeadNodes_iff]; intro i hri hit m hm
  rw [pruneDeadNodes_nodes] at hm; have hm_pruned : m ∈ D.prunedNodes i := hm
  rw [D.prunedNodes_of_between hri hit] at hm
  have hm_back := (Finset.mem_inter.mp hm).2
  have hm_fwd := (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).2
  refine ⟨?_, ?_⟩
  · have hi_pos : 0 < i.1 := by have : D.rootLayer.1 < i.1 := hri; omega
    let j₁ : Fin n := ⟨i.1 - 1, by have : i.1 < D.termLayer.1 := hit; have := D.termLayer.2; omega⟩
    have hj₁_succ : j₁.succ = i := Fin.ext (by simp [j₁]; omega)
    have hj₁_le : D.rootLayer ≤ j₁.castSucc :=
      Fin.le_iff_val_le_val.mpr (by have : D.rootLayer.1 < i.1 := hri; simp [j₁]; omega)
    rw [← hj₁_succ, D.peelNodes_succ_of_le D.root hj₁_le] at hm_fwd
    obtain ⟨a, ha_flt, hdst⟩ := Finset.mem_image.mp hm_fwd
    obtain ⟨ha, hsrc_fwd⟩ := Finset.mem_filter.mp ha_flt
    have hsrc_pruned : a.src ∈ D.prunedNodes j₁.castSucc := by
      rcases eq_or_lt_of_le hj₁_le with hroot_eq | hroot_lt
      · rw [← hroot_eq, D.prunedNodes_rootLayer]
        have hs := hwf.src_mem ha; rwa [← hroot_eq, ((isWellFormed_iff D).mp hwf).2.1] at hs
      · rw [D.prunedNodes_of_between hroot_lt
          ((Fin.castSucc_lt_succ (i := j₁)).trans (hj₁_succ.symm ▸ hit))]
        refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwf.src_mem ha, hsrc_fwd⟩, ?_⟩
        rw [D.backwardReachNodes_castSucc_of_le (hj₁_succ.symm ▸ hit.le)]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hdst ▸ hj₁_succ ▸ hm_back⟩, rfl⟩
    refine ⟨j₁, hj₁_succ, ⟨a, ?_⟩⟩
    rw [mem_inArcs_iff, pruneDeadNodes_arcs, Finset.mem_filter]
    exact ⟨⟨ha, hsrc_pruned, hdst ▸ hj₁_succ ▸ hm_pruned⟩, hdst⟩
  · have hi_lt_n : i.1 < n := by have : i.1 < D.termLayer.1 := hit; have := D.termLayer.2; omega
    let j₂ : Fin n := ⟨i.1, hi_lt_n⟩
    have hj₂_le : j₂.succ ≤ D.termLayer :=
      Fin.le_iff_val_le_val.mpr (by have : i.1 < D.termLayer.1 := hit; simp [j₂]; omega)
    rw [show i = j₂.castSucc from rfl, D.backwardReachNodes_castSucc_of_le hj₂_le] at hm_back
    obtain ⟨b, hb_flt, hsrc⟩ := Finset.mem_image.mp hm_back
    obtain ⟨hb, hdst_back⟩ := Finset.mem_filter.mp hb_flt
    have hdst_pruned : b.dst ∈ D.prunedNodes j₂.succ := by
      rcases eq_or_lt_of_le hj₂_le with hterm_eq | hterm_lt
      · rw [hterm_eq, hwf.prunedNodes_termLayer]
        have hd := hwf.dst_mem hb; rwa [hterm_eq, ((isWellFormed_iff D).mp hwf).2.2.1] at hd
      · rw [D.prunedNodes_of_between (hri.trans (Fin.castSucc_lt_succ (i := j₂))) hterm_lt]
        refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hwf.dst_mem hb, ?_⟩, hdst_back⟩
        rw [D.peelNodes_succ_of_le D.root hri.le]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hsrc ▸ hm_fwd⟩, rfl⟩
    refine ⟨j₂, rfl, ⟨b, ?_⟩⟩
    rw [mem_outArcs_iff, pruneDeadNodes_arcs, Finset.mem_filter]
    exact ⟨⟨hb, hsrc ▸ hm_pruned, hdst_pruned⟩, hsrc⟩

/-- Every root-to-terminal walk in a well-formed `D` uses solely arcs in `D.pruneDeadNodes`. -/
lemma IsWellFormed.pathArcsMem_pruneDeadNodes {D : MDD n L K} (hwf : D.IsWellFormed)
    (p : Quiver.Path D.rootNode D.termNode) : D.pathArcsMem D.pruneDeadNodes.arcs p := by
  have hmem_pruned : ∀ v : D.Vertex, v ∈ p.vertices → v.1.2 ∈ D.prunedNodes v.1.1 := by
    intro v hv; obtain ⟨p₁, p₂, hp_eq⟩ := p.exists_eq_comp_of_mem_vertices hv
    have hbds := D.layer_bounds_of_mem_vertices p hv
    rcases eq_or_lt_of_le hbds.1 with h1 | hlt1
    · rw [D.eq_of_mem_vertices_of_layer_eq p hv p.start_mem_vertices h1.symm]; simp
    · rcases eq_or_lt_of_le hbds.2 with h2 | hlt2
      · rw [D.eq_of_mem_vertices_of_layer_eq p hv p.end_mem_vertices h2, termNode_val,
          hwf.prunedNodes_termLayer]; exact Finset.mem_singleton_self _
      · rw [D.prunedNodes_of_between hlt1 hlt2]
        have hv_nodes : v.1.2 ∈ D.nodes v.1.1 := by
          have hp₁_ne : p₁.length ≠ 0 := by
            have hlen := D.path_length_add_layer p₁; have hlt : D.rootLayer.1 < v.1.1.1 := hlt1
            rw [D.rootNode_val] at hlen; change D.rootLayer.1 + p₁.length = v.1.1.1 at hlen; omega
          obtain ⟨_, _, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp hp₁_ne
          have hd := D.arrow_succ_dst e; have hd_mem := hwf.dst_mem (D.arrowArc_mem e)
          rwa [← congrArg Prod.fst hd, ← congrArg Prod.snd hd]
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv_nodes,
          (D.mem_peelNodes_iff D.rootNode_val).mpr ⟨v, Prod.eta v.1 |>.symm, ⟨p₁⟩⟩⟩,
          D.mem_backwardReachNodes_iff.mpr ⟨v, Prod.eta v.1 |>.symm, ⟨p₂⟩⟩⟩
  have haux : ∀ {w : D.Vertex} (q : Quiver.Path D.rootNode w) (r : Quiver.Path w D.termNode),
      p = q.comp r → D.pathArcsMem D.pruneDeadNodes.arcs q := by
    intro w q; induction q with
    | nil => intro _ _; simp
    | @cons x y q' e ih =>
      intro r hp_eq; rw [pathArcsMem_cons]
      refine ⟨ih ((Quiver.Path.nil.cons e).comp r) (hp_eq.trans (path_comp_cons_left q' e r)), ?_⟩
      have hxy := D.arrow_endpoints_mem_vertices_of_cons_comp q' e r; rw [← hp_eq] at hxy
      rw [pruneDeadNodes_arcs, Finset.mem_filter]; refine ⟨D.arrowArc_mem e, ?_, ?_⟩
      · have hs := D.arrow_castSucc_src e
        have hx := hmem_pruned x hxy.1; rwa [← congrArg Prod.fst hs, ← congrArg Prod.snd hs] at hx
      · have hd := D.arrow_succ_dst e
        have hy := hmem_pruned y hxy.2; rwa [← congrArg Prod.fst hd, ← congrArg Prod.snd hd] at hy
  exact haux p Quiver.Path.nil (by simp)

/-- Dead-node pruning preserves `Sol` identically on every well-formed MDD. -/
theorem IsWellFormed.pruneDeadNodes_sol {D : MDD n L K} (hwf : D.IsWellFormed) :
    D.pruneDeadNodes.Sol = D.Sol := by
  ext xs; simp only [mem_sol_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨p', hlbl, -, -⟩ := exists_transferPath p D.rootNode D.termNode rfl rfl
      (D.pruneDeadNodes.pathArcsMem_of_subset D.pruneDeadNodes_arcs_subset p)
    exact ⟨p', hlbl.trans hp⟩
  · obtain ⟨p', hlbl, -, -⟩ := exists_transferPath p
      D.pruneDeadNodes.rootNode D.pruneDeadNodes.termNode rfl rfl (hwf.pathArcsMem_pruneDeadNodes p)
    exact ⟨p', hlbl.trans hp⟩

/-- Dead-node pruning preserves `SolFn` identically on every well-formed MDD. -/
theorem IsWellFormed.pruneDeadNodes_solFn {D : MDD n L K} (hwf : D.IsWellFormed) :
    D.pruneDeadNodes.SolFn = D.SolFn := by rw [solFn_def, solFn_def, hwf.pruneDeadNodes_sol]

/-- Dead-node pruning preserves the optimal shortest-path value `shortestValue` on every
well-formed MDD. -/
theorem IsWellFormed.pruneDeadNodes_shortestValue [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {D : MDD n L K} (hwf : D.IsWellFormed) :
    D.pruneDeadNodes.shortestValue = D.shortestValue := by
  refine le_antisymm ?_ ?_
  · rw [D.shortestValue_def, D.shortestDist_def]
    refine D.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    obtain ⟨p', -, -, hwt⟩ := exists_transferPath p D.pruneDeadNodes.rootNode
      D.pruneDeadNodes.termNode rfl rfl (hwf.pathArcsMem_pruneDeadNodes p)
    exact hwt ▸ D.pruneDeadNodes.shortestValue_le_pathWeight p'
  · rw [D.pruneDeadNodes.shortestValue_def, D.pruneDeadNodes.shortestDist_def]
    refine D.pruneDeadNodes.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    obtain ⟨p', -, -, hwt⟩ := exists_transferPath p D.rootNode D.termNode rfl rfl
      (D.pruneDeadNodes.pathArcsMem_of_subset D.pruneDeadNodes_arcs_subset p)
    exact hwt ▸ D.shortestValue_le_pathWeight p'

/-- Conversely, in any well-formed MDD with `hasNoDeadNodes`, every node on an intermediate layer
`D.rootLayer < i < D.termLayer` lies in `D.prunedNodes i` (so iterative dead-node removal is at a
fixed point). -/
theorem IsWellFormed.prunedNodes_eq_of_hasNoDeadNodes {D : MDD n L K} (hwf : D.IsWellFormed)
    (hno : D.hasNoDeadNodes) {i : Fin (n + 1)} (hri : D.rootLayer < i) (hit : i < D.termLayer) :
    D.prunedNodes i = D.nodes i := by
  refine Finset.Subset.antisymm (prunedNodes_subset hwf i) fun m hm ↦ ?_
  rw [D.prunedNodes_of_between hri hit]
  have h_fwd : ∀ (l : Fin (n + 1)), D.rootLayer ≤ l → l < D.termLayer →
      ∀ x ∈ D.nodes l, x ∈ D.peelNodes D.rootLayer D.root l := by
    intro l; induction hl_val : l.1 - D.rootLayer.1 generalizing l with
    | zero =>
      intro hrl _ x hx
      have hl_eq : l = D.rootLayer := Fin.ext (by have := Fin.le_iff_val_le_val.mp hrl; omega)
      subst hl_eq; rw [D.peelNodes_self]; rwa [((isWellFormed_iff D).mp hwf).2.1] at hx
    | succ d ih =>
      intro hrl hlt x hx; have hrl_strict : D.rootLayer < l := Fin.lt_def.mpr (by omega)
      obtain ⟨⟨j, rfl, ⟨a, ha⟩⟩, -⟩ := (hasNoDeadNodes_iff D).mp hno l hrl_strict hlt x hx
      obtain ⟨ha_mem, hdst⟩ := (D.mem_inArcs_iff j x).mp ha
      have hj_le : D.rootLayer ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by
        have : D.rootLayer.1 < (j.succ).1 := hrl_strict; simp at this ⊢; omega)
      rw [D.peelNodes_succ_of_le D.root hj_le]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_mem,
        ih j.castSucc (by simp at hl_val ⊢; omega) hj_le
          ((Fin.castSucc_lt_succ (i := j)).trans hlt) a.src (hwf.src_mem ha_mem)⟩, hdst⟩
  have h_bwd : ∀ (l : Fin (n + 1)), D.rootLayer < l → l ≤ D.termLayer →
      ∀ x ∈ D.nodes l, x ∈ D.backwardReachNodes l := by
    intro l; induction hl_val : D.termLayer.1 - l.1 generalizing l with
    | zero =>
      intro _ hlt x hx
      have hl_eq : l = D.termLayer := Fin.ext (by have := Fin.le_iff_val_le_val.mp hlt; omega)
      subst hl_eq; rw [D.backwardReachNodes_termLayer]
      rwa [((isWellFormed_iff D).mp hwf).2.2.1] at hx
    | succ d ih =>
      intro hrl hlt x hx; have hlt_strict : l < D.termLayer := Fin.lt_def.mpr (by omega)
      obtain ⟨-, ⟨j, rfl, ⟨b, hb⟩⟩⟩ := (hasNoDeadNodes_iff D).mp hno l hrl hlt_strict x hx
      obtain ⟨hb_mem, hsrc⟩ := (D.mem_outArcs_iff j x).mp hb
      have hj_le : j.succ ≤ D.termLayer := Fin.le_iff_val_le_val.mpr (by
        have : (j.castSucc).1 < D.termLayer.1 := hlt_strict; simp at this ⊢; omega)
      rw [D.backwardReachNodes_castSucc_of_le hj_le]
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_mem,
        ih j.succ (by simp at hl_val ⊢; omega)
          (hrl.trans (Fin.castSucc_lt_succ (i := j))) hj_le b.dst (hwf.dst_mem hb_mem)⟩, hsrc⟩
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_inter.mpr ⟨hm, h_fwd i hri.le hit m hm⟩, h_bwd i hri hit.le m hm⟩

end DeadNodePruning

/-! ### Top-Down Subgraph Peeling, Path Partition, and Bound Monotonicity -/

section SubgraphPeeling
variable {n : ℕ} {L K : Type*}

/-- Layer node sets of the peeled subdiagram induced by `(k, u)` in `M`: `{M.terminal}` at
`M.termLayer`, `M.peelNodes k u i` for `i < M.termLayer`, and `∅` above `M.termLayer`. -/
def peeledNodes (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (i : Fin (n + 1)) : Finset ℕ :=
  if i = M.termLayer then {M.terminal} else if i ≤ M.termLayer then M.peelNodes k u i else ∅
lemma peeledNodes_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (i : Fin (n + 1)) :
    M.peeledNodes k u i = (if i = M.termLayer then {M.terminal}
      else if i ≤ M.termLayer then M.peelNodes k u i else ∅) := rfl

/-- The peeled subdiagram `U = M.peeledSubdiagram k u` rooted at `(k, u)` and terminating at
`(M.termLayer, M.terminal)`, collecting all top-down reachable nodes and outgoing arcs from
`(k, u)`. -/
def peeledSubdiagram (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) : MDD n L K where
  rootLayer := k; termLayer := M.termLayer; root := u; terminal := M.terminal
  nodes := M.peeledNodes k u
  arcs j := (M.arcs j).filter fun a ↦
    a.src ∈ M.peeledNodes k u j.castSucc ∧ a.dst ∈ M.peeledNodes k u j.succ

lemma peeledSubdiagram_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    M.peeledSubdiagram k u = ⟨k, M.termLayer, u, M.terminal, M.peeledNodes k u, fun j ↦
      (M.arcs j).filter fun a ↦
        a.src ∈ M.peeledNodes k u j.castSucc ∧ a.dst ∈ M.peeledNodes k u j.succ⟩ := rfl
@[simp, grind =] lemma peeledSubdiagram_rootLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.peeledSubdiagram k u).rootLayer = k := rfl
@[simp, grind =] lemma peeledSubdiagram_termLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.peeledSubdiagram k u).termLayer = M.termLayer := rfl
@[simp, grind =] lemma peeledSubdiagram_root (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.peeledSubdiagram k u).root = u := rfl
@[simp, grind =] lemma peeledSubdiagram_terminal (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.peeledSubdiagram k u).terminal = M.terminal := rfl
@[simp, grind =] lemma peeledSubdiagram_nodes (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (i : Fin (n + 1)) : (M.peeledSubdiagram k u).nodes i = M.peeledNodes k u i := rfl
@[simp, grind =] lemma peeledSubdiagram_arcs (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (j : Fin n) :
    (M.peeledSubdiagram k u).arcs j = (M.arcs j).filter fun a ↦
      a.src ∈ M.peeledNodes k u j.castSucc ∧ a.dst ∈ M.peeledNodes k u j.succ := rfl
lemma peeledSubdiagram_arcs_subset (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (j : Fin n) :
    (M.peeledSubdiagram k u).arcs j ⊆ M.arcs j := Finset.filter_subset _ _

/-- Raw remainder diagram obtained by removing `u` from `M.nodes k` and deleting all arcs incident
to `(k, u)`, prior to dead-node cleanup. -/
def rawRemainder (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) : MDD n L K where
  rootLayer := M.rootLayer; termLayer := M.termLayer; root := M.root; terminal := M.terminal
  nodes i := if i = k then M.nodes k \ {u} else M.nodes i
  arcs j := (M.arcs j).filter fun a ↦ (j.castSucc = k → a.src ≠ u) ∧ (j.succ = k → a.dst ≠ u)

lemma rawRemainder_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    M.rawRemainder k u = ⟨M.rootLayer, M.termLayer, M.root, M.terminal,
      fun i ↦ if i = k then M.nodes k \ {u} else M.nodes i,
      fun j ↦ (M.arcs j).filter fun a ↦
        (j.castSucc = k → a.src ≠ u) ∧ (j.succ = k → a.dst ≠ u)⟩ := rfl
@[simp, grind =] lemma rawRemainder_rootLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.rawRemainder k u).rootLayer = M.rootLayer := rfl
@[simp, grind =] lemma rawRemainder_termLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.rawRemainder k u).termLayer = M.termLayer := rfl
@[simp, grind =] lemma rawRemainder_root (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.rawRemainder k u).root = M.root := rfl
@[simp, grind =] lemma rawRemainder_terminal (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.rawRemainder k u).terminal = M.terminal := rfl
@[simp, grind =] lemma rawRemainder_nodes (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (i : Fin (n + 1)) :
    (M.rawRemainder k u).nodes i = if i = k then M.nodes k \ {u} else M.nodes i := rfl
@[simp, grind =] lemma rawRemainder_arcs (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (j : Fin n) :
    (M.rawRemainder k u).arcs j = (M.arcs j).filter fun a ↦
      (j.castSucc = k → a.src ≠ u) ∧ (j.succ = k → a.dst ≠ u) := rfl
lemma rawRemainder_arcs_subset (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (j : Fin n) :
    (M.rawRemainder k u).arcs j ⊆ M.arcs j := Finset.filter_subset _ _

/-- Cleaned remainder diagram `D* = M.peeledRemainder k u` obtained from `M.rawRemainder k u` by
pruning all dead internal nodes (`in(m) = ∅` or `out(m) = ∅`). -/
def peeledRemainder (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) : MDD n L K :=
  (M.rawRemainder k u).pruneDeadNodes
lemma peeledRemainder_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    M.peeledRemainder k u = (M.rawRemainder k u).pruneDeadNodes := rfl

/-- Bundled peel operator returning `(M.peeledSubdiagram k u, M.peeledRemainder k u)`. -/
def peel (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) : MDD n L K × MDD n L K :=
  (M.peeledSubdiagram k u, M.peeledRemainder k u)
lemma peel_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    M.peel k u = (M.peeledSubdiagram k u, M.peeledRemainder k u) := rfl
@[simp, grind =] lemma peel_fst (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.peel k u).1 = M.peeledSubdiagram k u := rfl
@[simp, grind =] lemma peel_snd (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    (M.peel k u).2 = M.peeledRemainder k u := rfl

lemma peeledRemainder_arcs_subset (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (j : Fin n) :
    (M.peeledRemainder k u).arcs j ⊆ M.arcs j :=
  ((M.rawRemainder k u).pruneDeadNodes_arcs_subset j).trans (M.rawRemainder_arcs_subset k u j)

/-- Whenever `k < M.termLayer`, `M.peeledSubdiagram k u` is unconditionally well-formed. -/
theorem peeledSubdiagram_isWellFormed (M : MDD n L K) {k : Fin (n + 1)} (u : ℕ)
    (hkt : k < M.termLayer) : (M.peeledSubdiagram k u).IsWellFormed := by
  rw [isWellFormed_iff]
  refine ⟨hkt.le, by simp [peeledNodes_def, hkt.ne, hkt.le], by simp [peeledNodes_def],
    fun i hi ↦ ?_, fun j a ha ↦ (Finset.mem_filter.mp ha).2⟩
  simp only [peeledSubdiagram_nodes, peeledSubdiagram_rootLayer, peeledSubdiagram_termLayer,
    peeledNodes_def] at hi ⊢
  rcases hi with hlt | hgt
  · simp [(hlt.trans hkt).ne, (hlt.trans hkt).le, M.peelNodes_of_lt u hlt]
  · simp [hgt.ne', not_le.mpr hgt]

lemma peeledNodes_subset_nodes {M : MDD n L K} (hwf : M.IsWellFormed) {k : Fin (n + 1)} {u : ℕ}
    (hu : u ∈ M.nodes k) (i : Fin (n + 1)) : M.peeledNodes k u i ⊆ M.nodes i := by
  rw [peeledNodes_def]; split_ifs
  · subst_vars; exact Finset.singleton_subset_iff.mpr hwf.terminal_mem
  · exact M.peelNodes_subset_nodes hwf hu i
  · exact Finset.empty_subset _

/-- Peeling never increases the maximum width: `(M.peeledSubdiagram k u).width ≤ M.width`. -/
theorem peeledSubdiagram_width_le {M : MDD n L K} (hwf : M.IsWellFormed) {k : Fin (n + 1)} {u : ℕ}
    (hu : u ∈ M.nodes k) : (M.peeledSubdiagram k u).width ≤ M.width := by
  rw [width_def]; refine Finset.sup_le fun i _ ↦ ?_; rw [layerWidth_def]
  exact (Finset.card_le_card (M.peeledNodes_subset_nodes hwf hu i)).trans (M.card_nodes_le_width i)

/-- **Peeled Subdiagram Node-Count Bound**: for a well-formed `M` with `M.termLayer.1 = n`,
`k < M.termLayer`, `u ∈ M.nodes k`, and `M.width ≤ w`,
`(M.peeledSubdiagram k u).totalNodes ≤ (n - k.1 - 1) * w + 2`. -/
theorem peeledSubdiagram_totalNodes_le {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} {u : ℕ} (hu : u ∈ M.nodes k) (hkt : k < M.termLayer)
    (hterm : M.termLayer.1 = n) {w : ℕ} (hw : M.width ≤ w) :
    (M.peeledSubdiagram k u).totalNodes ≤ (n - k.1 - 1) * w + 2 := by
  simpa [hterm] using totalNodes_le_of_isWellFormed (M.peeledSubdiagram_isWellFormed u hkt) hkt
    ((M.peeledSubdiagram_width_le hwf hu).trans hw)

/-- Specializing `peeledSubdiagram_totalNodes_le` to `1 ≤ k.1` yields the sharp universal bound
`(n - 2) * w + 2` across all internal split layers. -/
theorem peeledSubdiagram_totalNodes_le_of_ge_one {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} {u : ℕ} (hu : u ∈ M.nodes k) (hk : 1 ≤ k.1) (hkt : k < M.termLayer)
    (hterm : M.termLayer.1 = n) {w : ℕ} (hw : M.width ≤ w) :
    (M.peeledSubdiagram k u).totalNodes ≤ (n - 2) * w + 2 :=
  (M.peeledSubdiagram_totalNodes_le hwf hu hkt hterm hw).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right w (by omega)) 2)

/-- Specializing `peeledSubdiagram_totalNodes_le` to `2 ≤ k.1` (e.g. when layer `1` is already a
singleton root-successor layer and peeling begins at layer `k ≥ 2`) yields `(n - 3) * w + 2`. -/
theorem peeledSubdiagram_totalNodes_le_of_ge_two {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} {u : ℕ} (hu : u ∈ M.nodes k) (hk : 2 ≤ k.1) (hkt : k < M.termLayer)
    (hterm : M.termLayer.1 = n) {w : ℕ} (hw : M.width ≤ w) :
    (M.peeledSubdiagram k u).totalNodes ≤ (n - 3) * w + 2 :=
  (M.peeledSubdiagram_totalNodes_le hwf hu hkt hterm hw).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right w (by omega)) 2)

/-- When `M` is well-formed and `M.rootLayer < k < M.termLayer`, `M.rawRemainder k u` is
well-formed. -/
theorem IsWellFormed.rawRemainder {M : MDD n L K} (hwf : M.IsWellFormed) {k : Fin (n + 1)}
    (u : ℕ) (hrk : M.rootLayer < k) (hkt : k < M.termLayer) :
    (M.rawRemainder k u).IsWellFormed := by
  have h := (isWellFormed_iff M).mp hwf; rw [isWellFormed_iff]
  refine ⟨hwf.rootLayer_le, by simp [hrk.ne, h.2.1], by simp [hkt.ne', h.2.2.1], fun i hi ↦ ?_,
    fun j a ha ↦ ?_⟩
  · simp only [rawRemainder_nodes, rawRemainder_rootLayer, rawRemainder_termLayer] at hi ⊢
    rcases hi with hlt | hgt
    · simp [(hlt.trans hrk).ne, hwf.nodes_eq_empty_of_lt hlt]
    · simp [(hkt.trans hgt).ne', hwf.nodes_eq_empty_of_gt hgt]
  · obtain ⟨ha_mem, hsrc_ne, hdst_ne⟩ := Finset.mem_filter.mp ha
    simp only [rawRemainder_nodes]; refine ⟨?_, ?_⟩
    · split_ifs with hjk
      · exact Finset.mem_sdiff.mpr
          ⟨hjk ▸ hwf.src_mem ha_mem, Finset.mem_singleton.not.mpr (hsrc_ne hjk)⟩
      · exact hwf.src_mem ha_mem
    · split_ifs with hjk
      · exact Finset.mem_sdiff.mpr
          ⟨hjk ▸ hwf.dst_mem ha_mem, Finset.mem_singleton.not.mpr (hdst_ne hjk)⟩
      · exact hwf.dst_mem ha_mem

/-- `M.peeledRemainder k u` is well-formed whenever `M.IsWellFormed` and
`M.rootLayer < k < M.termLayer`. -/
theorem IsWellFormed.peeledRemainder {M : MDD n L K} (hwf : M.IsWellFormed) {k : Fin (n + 1)}
    (u : ℕ) (hrk : M.rootLayer < k) (hkt : k < M.termLayer) :
    (M.peeledRemainder k u).IsWellFormed := (hwf.rawRemainder u hrk hkt).pruneDeadNodes
/-- `M.peeledRemainder k u` preserves `IsFull` whenever `M.rootLayer < k < M.termLayer`. -/
theorem IsFull.peeledRemainder {M : MDD n L K} (hFull : M.IsFull) {k : Fin (n + 1)}
    (u : ℕ) (hrk : M.rootLayer < k) (hkt : k < M.termLayer) :
    (M.peeledRemainder k u).IsFull :=
  (isFull_iff _).mpr ⟨hFull.isWellFormed.peeledRemainder u hrk hkt,
    hFull.rootLayer_eq, hFull.termLayer_eq⟩
/-- `M.peeledRemainder k u` satisfies `hasNoDeadNodes`. -/
theorem IsWellFormed.peeledRemainder_hasNoDeadNodes {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} (u : ℕ) (hrk : M.rootLayer < k) (hkt : k < M.termLayer) :
    (M.peeledRemainder k u).hasNoDeadNodes :=
  (hwf.rawRemainder u hrk hkt).pruneDeadNodes_hasNoDeadNodes
/-- `M.peeledRemainder k u` never exceeds `M.width`. -/
theorem IsWellFormed.peeledRemainder_width_le {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} (u : ℕ) (hrk : M.rootLayer < k) (hkt : k < M.termLayer) :
    (M.peeledRemainder k u).width ≤ M.width := by
  refine (pruneDeadNodes_width_le (hwf.rawRemainder u hrk hkt)).trans ?_
  rw [width_def]; refine Finset.sup_le fun i _ ↦ ?_; rw [layerWidth_def, rawRemainder_nodes]
  split_ifs with hik
  · exact (Finset.card_le_card Finset.sdiff_subset).trans (M.card_nodes_le_width k)
  · exact M.card_nodes_le_width i

lemma IsWellFormed.pathArcsMem_peeledSubdiagram {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} {u : ℕ} {uV : M.Vertex} (huV : uV.1 = (k, u))
    {v : M.Vertex} (hv_le : v.1.1 ≤ M.termLayer) (q : Quiver.Path uV v) :
    M.pathArcsMem (M.peeledSubdiagram k u).arcs q := by
  induction q with
  | nil => simp
  | @cons x y q' e ih =>
    have hx_lt_term : x.1.1 < M.termLayer := (M.arrow_layer_lt e).trans_le hv_le
    rw [pathArcsMem_cons]; refine ⟨ih hx_lt_term.le, ?_⟩
    rw [peeledSubdiagram_arcs, Finset.mem_filter]
    have ha := M.arrowArc_mem e; have hs := M.arrow_castSucc_src e; have hd := M.arrow_succ_dst e
    have hx_fwd := (M.mem_peelNodes_iff huV).mpr ⟨x, hs.symm, ⟨q'⟩⟩
    have hy_fwd := (M.mem_peelNodes_iff huV).mpr ⟨y, hd.symm, ⟨q'.cons e⟩⟩
    refine ⟨ha, ?_, ?_⟩
    · have hcast : (M.arrowStep e).castSucc = x.1.1 := congrArg Prod.fst hs
      simp [peeledNodes_def, hcast ▸ hx_lt_term.ne, hcast ▸ hx_lt_term.le, hx_fwd]
    · have hsucc : (M.arrowStep e).succ = y.1.1 := congrArg Prod.fst hd
      rw [peeledNodes_def]; split_ifs with h1 h2
      · have hd_mem := hwf.dst_mem ha; rwa [h1, ((isWellFormed_iff M).mp hwf).2.2.1] at hd_mem
      · exact hy_fwd
      · exact absurd (hsucc ▸ hv_le) h2

lemma pathArcsMem_rawRemainder_of_notMem {M : MDD n L K} {k : Fin (n + 1)} {u : ℕ}
    {uV : M.Vertex} (huV : uV.1 = (k, u)) (p : Quiver.Path M.rootNode M.termNode)
    (havoid : uV ∉ p.vertices) : M.pathArcsMem (M.rawRemainder k u).arcs p := by
  have haux : ∀ {w : M.Vertex} (q : Quiver.Path M.rootNode w) (r : Quiver.Path w M.termNode),
      p = q.comp r → M.pathArcsMem (M.rawRemainder k u).arcs q := by
    intro w q; induction q with
    | nil => intro _ _; simp
    | @cons x y q' e ih =>
      intro r hp_eq; rw [pathArcsMem_cons]
      refine ⟨ih ((Quiver.Path.nil.cons e).comp r) (hp_eq.trans (path_comp_cons_left q' e r)), ?_⟩
      have hxy := M.arrow_endpoints_mem_vertices_of_cons_comp q' e r; rw [← hp_eq] at hxy
      rw [rawRemainder_arcs, Finset.mem_filter]
      refine ⟨M.arrowArc_mem e, fun hjk hsrc ↦ havoid ?_, fun hjk hdst ↦ havoid ?_⟩
      · have hx_eq : x = uV := Subtype.ext (by
          have hs := M.arrow_castSucc_src e; rw [hjk, hsrc] at hs; exact hs.symm.trans huV.symm)
        exact hx_eq ▸ hxy.1
      · have hy_eq : y = uV := Subtype.ext (by
          have hd := M.arrow_succ_dst e; rw [hjk, hdst] at hd; exact hd.symm.trans huV.symm)
        exact hy_eq ▸ hxy.2
  exact haux p Quiver.Path.nil (by simp)

lemma exists_path_avoid_of_rawRemainder {M : MDD n L K} {k : Fin (n + 1)} {u : ℕ}
    (hrk : M.rootLayer < k) {uV : M.Vertex} (huV : uV.1 = (k, u))
    (pRem : Quiver.Path (M.rawRemainder k u).rootNode (M.rawRemainder k u).termNode) :
    ∃ p : Quiver.Path M.rootNode M.termNode,
      uV ∉ p.vertices ∧ M.pathLabels p = (M.rawRemainder k u).pathLabels pRem ∧
      ∀ [AddMonoid K], p.addWeight M.arcWeight = pRem.addWeight (M.rawRemainder k u).arcWeight := by
  have hmem := (M.rawRemainder k u).pathArcsMem_of_subset (M.rawRemainder_arcs_subset k u) pRem
  obtain ⟨p, hlbl, hverts, hwt⟩ := exists_transferPath pRem M.rootNode M.termNode rfl rfl hmem
  refine ⟨p, fun huV_mem ↦ ?_, hlbl, hwt⟩
  have hku_mem : (k, u) ∈ pRem.vertices.map (fun v : (M.rawRemainder k u).Vertex ↦ v.1) :=
    hverts ▸ (huV ▸ List.mem_map_of_mem (f := fun v : M.Vertex ↦ v.1) huV_mem)
  obtain ⟨vRem, hvRem_mem, hvRem_eq⟩ := List.mem_map.mp hku_mem
  obtain ⟨p₁, _, hpRem_eq⟩ := pRem.exists_eq_comp_of_mem_vertices hvRem_mem
  have hp₁_ne : p₁.length ≠ 0 := by
    have hlen := (M.rawRemainder k u).path_length_add_layer p₁
    have hrk_val : M.rootLayer.1 < k.1 := hrk
    rw [(M.rawRemainder k u).rootNode_val, hvRem_eq] at hlen
    change M.rootLayer.1 + p₁.length = k.1 at hlen; omega
  obtain ⟨_, _, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp hp₁_ne
  have ha := (Finset.mem_filter.mp ((M.rawRemainder k u).arrowArc_mem e)).2
  have hd := (M.rawRemainder k u).arrow_succ_dst e; rw [hvRem_eq] at hd
  exact ha.2 (Prod.mk.inj hd).1 (Prod.mk.inj hd).2

/-- **Exact Path-Space Partition of Subgraph Peeling**: for any well-formed `M` and internal node
`uV : M.Vertex` with `uV.1 = (k, u)` (`M.rootLayer < k < M.termLayer`), `M.Sol` decomposes into
`(M.peeledRemainder k u).Sol` and `completedSol (M.prefixSol uV) (M.peeledSubdiagram k u)`. -/
theorem IsWellFormed.sol_eq_peeledRemainder_union_completed {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} {u : ℕ} (hrk : M.rootLayer < k) (hkt : k < M.termLayer)
    {uV : M.Vertex} (huV : uV.1 = (k, u)) :
    M.Sol = (M.peeledRemainder k u).Sol ∪
      completedSol (M.prefixSol uV) (M.peeledSubdiagram k u) := by
  rw [peeledRemainder_def, (hwf.rawRemainder u hrk hkt).pruneDeadNodes_sol]
  ext zs; simp only [Set.mem_union, mem_sol_iff, mem_completedSol_iff, mem_prefixSol_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, ?_⟩
  · by_cases havoid : uV ∈ p.vertices
    · obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices havoid
      obtain ⟨pSub, hlbl, -, -⟩ := exists_transferPath p₂
        (M.peeledSubdiagram k u).rootNode (M.peeledSubdiagram k u).termNode huV rfl
        (hwf.pathArcsMem_peeledSubdiagram huV le_rfl p₂)
      exact .inr ⟨M.pathLabels p₁, ⟨p₁, rfl⟩, (M.peeledSubdiagram k u).pathLabels pSub,
        ⟨pSub, rfl⟩, by rw [hlbl, ← M.pathLabels_comp, hp]⟩
    · obtain ⟨pRem, hlbl, -, -⟩ := exists_transferPath p
        (M.rawRemainder k u).rootNode (M.rawRemainder k u).termNode rfl rfl
        (pathArcsMem_rawRemainder_of_notMem huV p havoid)
      exact .inl ⟨pRem, hlbl.trans hp⟩
  · rintro (⟨pRem, hpRem⟩ | ⟨xs, ⟨p₁, rfl⟩, ys, ⟨pSub, rfl⟩, rfl⟩)
    · obtain ⟨p, -, hlbl, -⟩ := exists_path_avoid_of_rawRemainder hrk huV pRem
      exact ⟨p, hlbl.trans hpRem⟩
    · obtain ⟨p₂, hlbl, -, -⟩ := exists_transferPath pSub uV M.termNode huV.symm rfl
        ((M.peeledSubdiagram k u).pathArcsMem_of_subset (M.peeledSubdiagram_arcs_subset k u) pSub)
      exact ⟨p₁.comp p₂, by rw [M.pathLabels_comp, hlbl]⟩

/-- **Relaxation Preservation Under Peeling**: if `M.IsRelaxed feasible obj`, then every feasible
assignment `x ∈ feasible` is realized with weight `≤ obj x` either in `M.peeledRemainder k u` or
by concatenating a prefix walk to `uV` in `M` with a walk in `M.peeledSubdiagram k u`. -/
theorem IsRelaxed.peel_partition [LE K] [AddMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (hRel : M.IsRelaxed feasible obj)
    {k : Fin (n + 1)} {u : ℕ} (hrk : M.rootLayer < k) (hkt : k < M.termLayer)
    {uV : M.Vertex} (huV : uV.1 = (k, u)) {x : Fin n → L} (hx : x ∈ feasible) :
    (∃ pRem : Quiver.Path (M.peeledRemainder k u).rootNode (M.peeledRemainder k u).termNode,
      (M.peeledRemainder k u).pathAssign (hRel.isFull.peeledRemainder u hrk hkt) pRem = x ∧
      pRem.addWeight (M.peeledRemainder k u).arcWeight ≤ obj x) ∨
    (∃ (pPref : Quiver.Path M.rootNode uV)
       (pSub : Quiver.Path (M.peeledSubdiagram k u).rootNode (M.peeledSubdiagram k u).termNode),
      M.pathLabels pPref ++ (M.peeledSubdiagram k u).pathLabels pSub = List.ofFn x ∧
      pPref.addWeight M.arcWeight + pSub.addWeight (M.peeledSubdiagram k u).arcWeight ≤ obj x) := by
  obtain ⟨p, hp_assign, hp_wt⟩ := hRel.2 hRel.isFull x hx; have hwf := hRel.isFull.isWellFormed
  by_cases havoid : uV ∈ p.vertices
  · obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices havoid
    obtain ⟨pSub, hlbl, -, hwt⟩ := exists_transferPath p₂
      (M.peeledSubdiagram k u).rootNode (M.peeledSubdiagram k u).termNode huV rfl
      (hwf.pathArcsMem_peeledSubdiagram huV le_rfl p₂)
    refine .inr ⟨p₁, pSub, ?_, ?_⟩
    · rw [hlbl, ← M.pathLabels_comp, ← M.ofFn_pathAssign hRel.isFull (p₁.comp p₂), hp_assign]
    · rwa [hwt, ← Quiver.Path.addWeight_comp]
  · obtain ⟨pRaw, hlbl_raw, -, hwt_raw⟩ := exists_transferPath p
      (M.rawRemainder k u).rootNode (M.rawRemainder k u).termNode rfl rfl
      (pathArcsMem_rawRemainder_of_notMem huV p havoid)
    obtain ⟨pRem, hlbl_rem, -, hwt_rem⟩ := exists_transferPath pRaw
      (M.peeledRemainder k u).rootNode (M.peeledRemainder k u).termNode rfl rfl
      ((hwf.rawRemainder u hrk hkt).pathArcsMem_pruneDeadNodes pRaw)
    refine .inl ⟨pRem, List.ofFn_injective ?_, ?_⟩
    · rw [(M.peeledRemainder k u).ofFn_pathAssign, hlbl_rem, hlbl_raw,
        ← M.ofFn_pathAssign hRel.isFull p, hp_assign]
    · rwa [hwt_rem, hwt_raw]

section BoundMonotonicity
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Dual Bound Monotonicity of Peeling**: removing and peeling `(k, u)` can only strengthen
(weakly increase) the shortest-path dual bound of the remainder diagram:
`M.shortestValue ≤ (M.peeledRemainder k u).shortestValue`. -/
theorem shortestValue_le_peeledRemainder (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) :
    M.shortestValue ≤ (M.peeledRemainder k u).shortestValue := by
  rw [(M.peeledRemainder k u).shortestValue_def, (M.peeledRemainder k u).shortestDist_def]
  refine (M.peeledRemainder k u).isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
  obtain ⟨p', -, -, hwt⟩ := exists_transferPath p M.rootNode M.termNode rfl rfl
    ((M.peeledRemainder k u).pathArcsMem_of_subset (M.peeledRemainder_arcs_subset k u) p)
  exact hwt ▸ M.shortestValue_le_pathWeight p'

/-- **Exact Shortest-Path Decomposition Under Peeling**: for any well-formed `M` and internal vertex
`uV` with `uV.1 = (k, u)` (`M.rootLayer < k < M.termLayer`),
`M.shortestValue = min (M.peeledRemainder k u).shortestValue
  (M.shortestDist uV + (M.peeledSubdiagram k u).shortestValue)`. -/
theorem IsWellFormed.shortestValue_eq_min_peel {M : MDD n L K} (hwf : M.IsWellFormed)
    {k : Fin (n + 1)} {u : ℕ} (hrk : M.rootLayer < k) (hkt : k < M.termLayer)
    {uV : M.Vertex} (huV : uV.1 = (k, u)) :
    M.shortestValue = min (M.peeledRemainder k u).shortestValue
      (M.shortestDist uV + (M.peeledSubdiagram k u).shortestValue) := by
  refine le_antisymm (le_min (M.shortestValue_le_peeledRemainder k u) ?_) ?_
  · by_cases h1 : M.shortestDist uV = ⊤
    · rw [h1, WithTop.top_add]; exact le_top
    · by_cases h2 : (M.peeledSubdiagram k u).shortestValue = ⊤
      · rw [h2, WithTop.add_top]; exact le_top
      · have hreach₁ : Nonempty (Quiver.Path M.rootNode uV) := by
          rwa [← not_isEmpty_iff, ← M.shortestDist_eq_top_iff]
        have hreach₂ : Nonempty (Quiver.Path (M.peeledSubdiagram k u).rootNode
            (M.peeledSubdiagram k u).termNode) := by
          rwa [← not_isEmpty_iff, ← (M.peeledSubdiagram k u).shortestValue_eq_top_iff]
        obtain ⟨p₁, -, -, hp₁_eq⟩ :=
          M.isConservativeWeight.exists_lt_card_addWeight_eq_shortestPathDist hreach₁
        obtain ⟨pSub, hpSub_eq⟩ :=
          (M.peeledSubdiagram k u).exists_path_addWeight_eq_shortestValue hreach₂
        obtain ⟨p₂, -, -, hwt⟩ := exists_transferPath pSub uV M.termNode huV.symm rfl
          ((M.peeledSubdiagram k u).pathArcsMem_of_subset (M.peeledSubdiagram_arcs_subset k u) pSub)
        rw [M.shortestDist_def, ← hp₁_eq, ← hpSub_eq, ← hwt, ← WithTop.coe_add,
          ← Quiver.Path.addWeight_comp]
        exact M.shortestValue_le_pathWeight (p₁.comp p₂)
  · rw [M.shortestValue_def, M.shortestDist_def]
    refine M.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    by_cases havoid : uV ∈ p.vertices
    · obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices havoid
      obtain ⟨pSub, -, -, hwt⟩ := exists_transferPath p₂
        (M.peeledSubdiagram k u).rootNode (M.peeledSubdiagram k u).termNode huV rfl
        (hwf.pathArcsMem_peeledSubdiagram huV le_rfl p₂)
      refine min_le_of_right_le ?_
      rw [Quiver.Path.addWeight_comp, WithTop.coe_add, ← hwt]
      exact add_le_add (M.isConservativeWeight.shortestPathDist_le_addWeight p₁)
        ((M.peeledSubdiagram k u).shortestValue_le_pathWeight pSub)
    · obtain ⟨pRaw, -, -, hwt⟩ := exists_transferPath p
        (M.rawRemainder k u).rootNode (M.rawRemainder k u).termNode rfl rfl
        (pathArcsMem_rawRemainder_of_notMem huV p havoid)
      refine min_le_of_left_le ?_
      rw [peeledRemainder_def, (hwf.rawRemainder u hrk hkt).pruneDeadNodes_shortestValue, ← hwt]
      exact (M.rawRemainder k u).shortestValue_le_pathWeight pRaw

/-- **Strict Bound Improvement Along Uniquely Optimal Nodes**: if `M.shortestValue ≠ ⊤` and every
optimal root-to-terminal walk in `M` passes through `uV` (`uV.1 = (k, u)`), then peeling `(k, u)`
strictly increases the remainder's shortest-path bound:
`M.shortestValue < (M.peeledRemainder k u).shortestValue`. -/
theorem IsWellFormed.shortestValue_lt_peeledRemainder {M : MDD n L K}
    (hwf : M.IsWellFormed) {k : Fin (n + 1)} {u : ℕ} (hrk : M.rootLayer < k)
    (hkt : k < M.termLayer) {uV : M.Vertex} (huV : uV.1 = (k, u))
    (hne_top : M.shortestValue ≠ ⊤)
    (hopt : ∀ p : Quiver.Path M.rootNode M.termNode,
      ((p.addWeight M.arcWeight : K) : WithTop K) = M.shortestValue → uV ∈ p.vertices) :
    M.shortestValue < (M.peeledRemainder k u).shortestValue := by
  refine lt_of_le_of_ne (M.shortestValue_le_peeledRemainder k u) fun heq ↦ ?_
  rw [peeledRemainder_def, (hwf.rawRemainder u hrk hkt).pruneDeadNodes_shortestValue] at heq
  have hraw_ne_top : (M.rawRemainder k u).shortestValue ≠ ⊤ := heq ▸ hne_top
  have hreach_raw : Nonempty (Quiver.Path (M.rawRemainder k u).rootNode
      (M.rawRemainder k u).termNode) := by
    rwa [← not_isEmpty_iff, ← (M.rawRemainder k u).shortestValue_eq_top_iff]
  obtain ⟨pRaw, hpRaw_eq⟩ := (M.rawRemainder k u).exists_path_addWeight_eq_shortestValue hreach_raw
  obtain ⟨p, havoid, -, hwt⟩ := exists_path_avoid_of_rawRemainder hrk huV pRaw
  exact havoid (hopt p (by rw [hwt, hpRaw_eq, ← heq]))

end BoundMonotonicity

end SubgraphPeeling

/-! ### Optimal-Path Exact-Node Heuristics: Frontier vs. Last Exact Parent -/

section ExactNodeHeuristics
variable {n : ℕ} {L K : Type*}

/-- The *frontier exact node* heuristic on a walk `p`: `u` lies on `p`, satisfies `exactPred u`,
and maximizes the layer index `v.1.1` among all exact vertices visited along `p`. -/
def isFrontierExactOnPath (M : MDD n L K) (exactPred : M.Vertex → Prop)
    (p : Quiver.Path M.rootNode M.termNode) (u : M.Vertex) : Prop :=
  u ∈ p.vertices ∧ exactPred u ∧ ∀ v ∈ p.vertices, exactPred v → v.1.1 ≤ u.1.1
lemma isFrontierExactOnPath_def (M : MDD n L K) (exactPred : M.Vertex → Prop)
    (p : Quiver.Path M.rootNode M.termNode) (u : M.Vertex) :
    M.isFrontierExactOnPath exactPred p u =
      (u ∈ p.vertices ∧ exactPred u ∧ ∀ v ∈ p.vertices, exactPred v → v.1.1 ≤ u.1.1) := rfl
@[simp, grind =] lemma isFrontierExactOnPath_iff (M : MDD n L K) (exactPred : M.Vertex → Prop)
    (p : Quiver.Path M.rootNode M.termNode) (u : M.Vertex) :
    M.isFrontierExactOnPath exactPred p u ↔
      u ∈ p.vertices ∧ exactPred u ∧ ∀ v ∈ p.vertices, exactPred v → v.1.1 ≤ u.1.1 := Iff.rfl

/-- The *last exact node* (first exact parent of an inexact child) heuristic on a walk `p`: `u`
lies on `p`, satisfies `exactPred u`, admits an outgoing arrow to an inexact child, and minimizes
`v.1.1` among all such vertices visited along `p`. -/
def isLastExactParentOnPath (M : MDD n L K) (exactPred : M.Vertex → Prop)
    (p : Quiver.Path M.rootNode M.termNode) (u : M.Vertex) : Prop :=
  u ∈ p.vertices ∧ exactPred u ∧ (∃ w : M.Vertex, Nonempty (u ⟶ w) ∧ ¬ exactPred w) ∧
    ∀ v ∈ p.vertices, exactPred v → (∃ w : M.Vertex, Nonempty (v ⟶ w) ∧ ¬ exactPred w) →
      u.1.1 ≤ v.1.1
lemma isLastExactParentOnPath_def (M : MDD n L K) (exactPred : M.Vertex → Prop)
    (p : Quiver.Path M.rootNode M.termNode) (u : M.Vertex) :
    M.isLastExactParentOnPath exactPred p u =
      (u ∈ p.vertices ∧ exactPred u ∧ (∃ w : M.Vertex, Nonempty (u ⟶ w) ∧ ¬ exactPred w) ∧
        ∀ v ∈ p.vertices, exactPred v → (∃ w : M.Vertex, Nonempty (v ⟶ w) ∧ ¬ exactPred w) →
          u.1.1 ≤ v.1.1) := rfl
@[simp, grind =] lemma isLastExactParentOnPath_iff (M : MDD n L K) (exactPred : M.Vertex → Prop)
    (p : Quiver.Path M.rootNode M.termNode) (u : M.Vertex) :
    M.isLastExactParentOnPath exactPred p u ↔
      u ∈ p.vertices ∧ exactPred u ∧ (∃ w : M.Vertex, Nonempty (u ⟶ w) ∧ ¬ exactPred w) ∧
        ∀ v ∈ p.vertices, exactPred v → (∃ w : M.Vertex, Nonempty (v ⟶ w) ∧ ¬ exactPred w) →
          u.1.1 ≤ v.1.1 := Iff.rfl

/-- Uniqueness of the frontier exact node along any root-to-terminal walk `p`. -/
theorem isFrontierExactOnPath_unique {M : MDD n L K} {exactPred : M.Vertex → Prop}
    {p : Quiver.Path M.rootNode M.termNode} {u₁ u₂ : M.Vertex}
    (h₁ : M.isFrontierExactOnPath exactPred p u₁) (h₂ : M.isFrontierExactOnPath exactPred p u₂) :
    u₁ = u₂ :=
  M.eq_of_mem_vertices_of_layer_eq p h₁.1 h₂.1
    (le_antisymm (h₂.2.2 u₁ h₁.1 h₁.2.1) (h₁.2.2 u₂ h₂.1 h₂.2.1))

/-- Uniqueness of the last exact parent along any root-to-terminal walk `p`. -/
theorem isLastExactParentOnPath_unique {M : MDD n L K} {exactPred : M.Vertex → Prop}
    {p : Quiver.Path M.rootNode M.termNode} {u₁ u₂ : M.Vertex}
    (h₁ : M.isLastExactParentOnPath exactPred p u₁)
    (h₂ : M.isLastExactParentOnPath exactPred p u₂) : u₁ = u₂ :=
  M.eq_of_mem_vertices_of_layer_eq p h₁.1 h₂.1
    (le_antisymm (h₁.2.2.2 u₂ h₂.1 h₂.2.1 h₂.2.2.1) (h₂.2.2.2 u₁ h₁.1 h₁.2.1 h₁.2.2.1))

/-- **Existence and Uniqueness of the Frontier Exact Node**: whenever `exactPred M.rootNode` holds,
every root-to-terminal walk `p` admits a unique frontier exact node. -/
theorem exists_unique_frontierExactOnPath (M : MDD n L K) {exactPred : M.Vertex → Prop}
    (hroot : exactPred M.rootNode) (p : Quiver.Path M.rootNode M.termNode) :
    ∃! u : M.Vertex, M.isFrontierExactOnPath exactPred p u := by
  classical
  let S : Finset M.Vertex := p.vertices.toFinset.filter exactPred
  obtain ⟨u, huS, hmax⟩ := S.exists_max_image (fun v : M.Vertex ↦ v.1.1)
    ⟨M.rootNode, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_vertices, hroot⟩⟩
  obtain ⟨hu_mem, hu_ex⟩ := Finset.mem_filter.mp huS
  have hu_front : M.isFrontierExactOnPath exactPred p u := ⟨List.mem_toFinset.mp hu_mem, hu_ex,
    fun v hv hv_ex ↦ hmax v (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hv_ex⟩)⟩
  exact ⟨u, hu_front, fun v hv ↦ M.isFrontierExactOnPath_unique hv hu_front⟩

/-- **Existence and Uniqueness of the Last Exact Parent**: whenever `exactPred M.rootNode` and
`¬ exactPred M.termNode`, every root-to-terminal walk `p` admits a unique first exact vertex with
an inexact child. -/
theorem exists_unique_lastExactParentOnPath (M : MDD n L K) {exactPred : M.Vertex → Prop}
    (hroot : exactPred M.rootNode) (hterm : ¬ exactPred M.termNode)
    (p : Quiver.Path M.rootNode M.termNode) :
    ∃! u : M.Vertex, M.isLastExactParentOnPath exactPred p u := by
  classical
  have hex : ∀ {z : M.Vertex} (q : Quiver.Path M.rootNode z), ¬ exactPred z →
      ∃ v ∈ q.vertices, exactPred v ∧ ∃ w : M.Vertex, Nonempty (v ⟶ w) ∧ ¬ exactPred w := by
    intro z q; induction q with
    | nil => intro hz; exact absurd hroot hz
    | @cons x y q' e ih =>
      intro hy; by_cases hx : exactPred x
      · exact ⟨x, (Quiver.Path.mem_vertices_cons q' e).mpr (.inl q'.end_mem_vertices),
          hx, ⟨y, ⟨e⟩, hy⟩⟩
      · obtain ⟨v, hv_mem, hv_ex, hv_ch⟩ := ih hx
        exact ⟨v, (Quiver.Path.mem_vertices_cons q' e).mpr (.inl hv_mem), hv_ex, hv_ch⟩
  obtain ⟨v₀, hv₀_mem, hv₀_ex, hv₀_ch⟩ := hex p hterm
  let S : Finset M.Vertex := p.vertices.toFinset.filter
    fun v ↦ exactPred v ∧ ∃ w : M.Vertex, Nonempty (v ⟶ w) ∧ ¬ exactPred w
  obtain ⟨u, huS, hmin⟩ := S.exists_min_image (fun v : M.Vertex ↦ v.1.1)
    ⟨v₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv₀_mem, hv₀_ex, hv₀_ch⟩⟩
  obtain ⟨hu_mem, hu_ex, hu_ch⟩ := Finset.mem_filter.mp huS
  have hu_last : M.isLastExactParentOnPath exactPred p u :=
    ⟨List.mem_toFinset.mp hu_mem, hu_ex, hu_ch, fun v hv hv_ex hv_ch ↦
      hmin v (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hv_ex, hv_ch⟩)⟩
  exact ⟨u, hu_last, fun v hv ↦ M.isLastExactParentOnPath_unique hv hu_last⟩

/-- **Layer Ordering of Exact-Node Heuristics**: on any walk `p`, the last exact parent sits at or
above (earlier layer index than) the frontier exact node. -/
theorem lastExact_layer_le_frontier_layer {M : MDD n L K} {exactPred : M.Vertex → Prop}
    {p : Quiver.Path M.rootNode M.termNode} {uLast uFront : M.Vertex}
    (hLast : M.isLastExactParentOnPath exactPred p uLast)
    (hFront : M.isFrontierExactOnPath exactPred p uFront) :
    uLast.1.1 ≤ uFront.1.1 := hFront.2.2 uLast hLast.1 hLast.2.1

end ExactNodeHeuristics

/-! ### Incoming-Label Uniformity, Pairwise Arc Simplicity, and In-Degree Bounds -/

section ExactArcStructure
variable {n : ℕ} {L K : Type*}

/-- Every node in `M` receives incoming arcs of a single uniform variable label (`a₁.dst = a₂.dst →
a₁.label = a₂.label`), preventing relaxed multi-label states on internal nodes. -/
def IsIncomingLabelUniform (M : MDD n L K) : Prop :=
  ∀ i : Fin n, ∀ a₁ ∈ M.arcs i, ∀ a₂ ∈ M.arcs i, a₁.dst = a₂.dst → a₁.label = a₂.label
lemma isIncomingLabelUniform_def (M : MDD n L K) :
    M.IsIncomingLabelUniform =
      (∀ i : Fin n, ∀ a₁ ∈ M.arcs i, ∀ a₂ ∈ M.arcs i, a₁.dst = a₂.dst → a₁.label = a₂.label) := rfl
@[simp, grind =] lemma isIncomingLabelUniform_iff (M : MDD n L K) :
    M.IsIncomingLabelUniform ↔
      ∀ i : Fin n, ∀ a₁ ∈ M.arcs i, ∀ a₂ ∈ M.arcs i, a₁.dst = a₂.dst → a₁.label = a₂.label :=
  Iff.rfl

/-- At most one directed arc connects any pair `(src, dst)` on consecutive layers of `M`. -/
def IsPairwiseArcSimple (M : MDD n L K) : Prop :=
  ∀ i : Fin n, ∀ a₁ ∈ M.arcs i, ∀ a₂ ∈ M.arcs i, a₁.src = a₂.src ∧ a₁.dst = a₂.dst → a₁ = a₂
lemma isPairwiseArcSimple_def (M : MDD n L K) :
    M.IsPairwiseArcSimple =
      (∀ i : Fin n, ∀ a₁ ∈ M.arcs i, ∀ a₂ ∈ M.arcs i,
        a₁.src = a₂.src ∧ a₁.dst = a₂.dst → a₁ = a₂) := rfl
@[simp, grind =] lemma isPairwiseArcSimple_iff (M : MDD n L K) :
    M.IsPairwiseArcSimple ↔
      ∀ i : Fin n, ∀ a₁ ∈ M.arcs i, ∀ a₂ ∈ M.arcs i,
        a₁.src = a₂.src ∧ a₁.dst = a₂.dst → a₁ = a₂ := Iff.rfl

lemma IsIncomingLabelUniform.of_arcs_subset {M₁ M₂ : MDD n L K} (h : M₂.IsIncomingLabelUniform)
    (hsub : ∀ i : Fin n, M₁.arcs i ⊆ M₂.arcs i) : M₁.IsIncomingLabelUniform :=
  fun i a₁ ha₁ a₂ ha₂ hdst ↦ h i a₁ (hsub i ha₁) a₂ (hsub i ha₂) hdst
lemma IsPairwiseArcSimple.of_arcs_subset {M₁ M₂ : MDD n L K} (h : M₂.IsPairwiseArcSimple)
    (hsub : ∀ i : Fin n, M₁.arcs i ⊆ M₂.arcs i) : M₁.IsPairwiseArcSimple :=
  fun i a₁ ha₁ a₂ ha₂ hsd ↦ h i a₁ (hsub i ha₁) a₂ (hsub i ha₂) hsd

/-- `peeledSubdiagram` preserves `IsIncomingLabelUniform` (arcs are exact copies from `M`). -/
theorem IsIncomingLabelUniform.peeledSubdiagram {M : MDD n L K} (h : M.IsIncomingLabelUniform)
    (k : Fin (n + 1)) (u : ℕ) : (M.peeledSubdiagram k u).IsIncomingLabelUniform :=
  h.of_arcs_subset (M.peeledSubdiagram_arcs_subset k u)
/-- `peeledRemainder` preserves `IsIncomingLabelUniform` (arcs are exact copies from `M`). -/
theorem IsIncomingLabelUniform.peeledRemainder {M : MDD n L K} (h : M.IsIncomingLabelUniform)
    (k : Fin (n + 1)) (u : ℕ) : (M.peeledRemainder k u).IsIncomingLabelUniform :=
  h.of_arcs_subset (M.peeledRemainder_arcs_subset k u)
/-- `peeledSubdiagram` preserves `IsPairwiseArcSimple`. -/
theorem IsPairwiseArcSimple.peeledSubdiagram {M : MDD n L K} (h : M.IsPairwiseArcSimple)
    (k : Fin (n + 1)) (u : ℕ) : (M.peeledSubdiagram k u).IsPairwiseArcSimple :=
  h.of_arcs_subset (M.peeledSubdiagram_arcs_subset k u)
/-- `peeledRemainder` preserves `IsPairwiseArcSimple`. -/
theorem IsPairwiseArcSimple.peeledRemainder {M : MDD n L K} (h : M.IsPairwiseArcSimple)
    (k : Fin (n + 1)) (u : ℕ) : (M.peeledRemainder k u).IsPairwiseArcSimple :=
  h.of_arcs_subset (M.peeledRemainder_arcs_subset k u)

/-- **In-Degree Bound Under `IsPairwiseArcSimple`**: in any well-formed pairwise-arc-simple MDD of
width `≤ w`, every node `v` on layer `i.succ` has at most `w` incoming arcs. -/
theorem card_inArcs_le_width_of_isPairwiseArcSimple {M : MDD n L K} (hwf : M.IsWellFormed)
    (hSimple : M.IsPairwiseArcSimple) {w : ℕ} (hw : M.width ≤ w) (i : Fin n) (v : ℕ) :
    ((M.arcs i).filter fun a ↦ a.dst = v).card ≤ w := by
  refine (Finset.card_le_card_of_injOn MDArc.src
    (fun a ha ↦ hwf.src_mem (Finset.mem_filter.mp ha).1) ?_).trans
    ((M.card_nodes_le_width i.castSucc).trans hw)
  intro a₁ ha₁ a₂ ha₂ hsrc
  obtain ⟨h₁, hd₁⟩ := Finset.mem_filter.mp ha₁; obtain ⟨h₂, hd₂⟩ := Finset.mem_filter.mp ha₂
  exact hSimple i a₁ h₁ a₂ h₂ ⟨hsrc, hd₁.trans hd₂.symm⟩

end ExactArcStructure

end MDD

/-! ### State-Aligned Width-`m` Initial MDD and Concrete `[Nontrivial]` Witnesses -/

section StateAligned
variable {n m : ℕ} {K : Type*} [DecidableEq K] [Zero K]

/-- State-aligned width-`m` initial MDD over `n` decision steps with state space `Fin m` and a
zero-cost terminal sink-collection step (`none`), ensuring every node has a unique incoming state
label (`IsIncomingLabelUniform`) and pairwise-simple inter-layer arcs (`IsPairwiseArcSimple`). -/
def stateAlignedInitMDD (initFeas : Fin m → Bool) (initCost : Fin m → K)
    (stepFeas : Fin n → Fin m → Fin m → Bool) (stepCost : Fin n → Fin m → Fin m → K) :
    MDD (n + 1) (Option (Fin m)) K where
  rootLayer := 0
  termLayer := ⟨n + 1, Nat.lt_succ_self _⟩
  root := 0
  terminal := 0
  nodes i :=
    if i = 0 then {0} else if i = ⟨n + 1, Nat.lt_succ_self _⟩ then {0} else Finset.range m
  arcs j :=
    if n = 0 then {⟨0, 0, none, 0⟩}
    else if j.1 = 0 then
      (Finset.univ.filter fun s : Fin m ↦ initFeas s = true).image
        fun s ↦ ⟨0, s.1, some s, initCost s⟩
    else if hj : j.1 < n then
      (Finset.univ.filter fun p : Fin m × Fin m ↦ stepFeas ⟨j.1, hj⟩ p.1 p.2 = true).image
        fun p ↦ ⟨p.1.1, p.2.1, some p.2, stepCost ⟨j.1, hj⟩ p.1 p.2⟩
    else Finset.univ.image fun s : Fin m ↦ ⟨s.1, 0, none, 0⟩
section StateAlignedProps
variable (initFeas : Fin m → Bool) (initCost : Fin m → K)
  (stepFeas : Fin n → Fin m → Fin m → Bool) (stepCost : Fin n → Fin m → Fin m → K)

lemma stateAlignedInitMDD_nodes (i : Fin (n + 2)) :
    (stateAlignedInitMDD initFeas initCost stepFeas stepCost).nodes i =
      if i = 0 then {0} else if i = ⟨n + 1, Nat.lt_succ_self _⟩ then {0} else Finset.range m := rfl

lemma stateAlignedInitMDD_arcs (j : Fin (n + 1)) :
    (stateAlignedInitMDD initFeas initCost stepFeas stepCost).arcs j =
      if n = 0 then {⟨0, 0, none, 0⟩}
      else if j.1 = 0 then (Finset.univ.filter fun s : Fin m ↦ initFeas s = true).image
        fun s ↦ ⟨0, s.1, some s, initCost s⟩
      else if hj : j.1 < n then
        (Finset.univ.filter fun p : Fin m × Fin m ↦ stepFeas ⟨j.1, hj⟩ p.1 p.2 = true).image
          fun p ↦ ⟨p.1.1, p.2.1, some p.2, stepCost ⟨j.1, hj⟩ p.1 p.2⟩
      else Finset.univ.image fun s : Fin m ↦ ⟨s.1, 0, none, 0⟩ := rfl

/-- `stateAlignedInitMDD` is a full well-formed MDD. -/
theorem stateAlignedInitMDD_isFull :
    (stateAlignedInitMDD initFeas initCost stepFeas stepCost).IsFull := by
  rw [MDD.isFull_iff, MDD.isWellFormed_iff]
  refine ⟨⟨Fin.zero_le _, rfl, by simp [stateAlignedInitMDD], fun i hi ↦ ?_, fun j a ha ↦ ?_⟩,
    rfl, rfl⟩
  · rcases hi with hlt | hgt
    · exact absurd hlt (Fin.not_lt_zero i)
    · exfalso; have : n + 1 < i.1 := hgt; have := i.2; omega
  · simp only [stateAlignedInitMDD] at ha ⊢
    have hc_t : j.castSucc ≠ ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext_iff.not.mpr (by simp; omega)
    split_ifs at ha with hn0 hj0 hjn
    · subst hn0; have hj0' : j = 0 := Fin.eq_zero j; subst hj0'
      rw [Finset.mem_singleton] at ha; subst ha; simp
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
      simp [(Fin.ext hj0 : j.castSucc = 0), Fin.succ_ne_zero j,
        (Fin.ext_iff.not.mpr (by simp [hj0]; omega) : j.succ ≠ ⟨n + 1, Nat.lt_succ_self _⟩), s.2]
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp ha
      simp [(Fin.ext_iff.not.mpr hj0 : j.castSucc ≠ 0), hc_t, Fin.succ_ne_zero j,
        (Fin.ext_iff.not.mpr (by simp; omega) : j.succ ≠ ⟨n + 1, Nat.lt_succ_self _⟩),
        p.1.2, p.2.2]
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
      simp [(Fin.ext_iff.not.mpr hj0 : j.castSucc ≠ 0), hc_t,
        (Fin.ext (by simp; have := j.2; omega) : j.succ = ⟨n + 1, Nat.lt_succ_self _⟩), s.2]

/-- Whenever `0 < m`, `stateAlignedInitMDD` has width at most `m`. -/
theorem stateAlignedInitMDD_width_le (hm : 0 < m) :
    (stateAlignedInitMDD initFeas initCost stepFeas stepCost).width ≤ m := by
  rw [MDD.width_def]; refine Finset.sup_le fun i _ ↦ ?_; rw [MDD.layerWidth_def]
  simp only [stateAlignedInitMDD]; split_ifs <;> simp [Nat.succ_le_of_lt hm]

/-- `stateAlignedInitMDD` satisfies `IsIncomingLabelUniform` across all steps. -/
theorem stateAlignedInitMDD_isIncomingLabelUniform :
    (stateAlignedInitMDD initFeas initCost stepFeas stepCost).IsIncomingLabelUniform := by
  rw [MDD.isIncomingLabelUniform_iff]; intro j a₁ ha₁ a₂ ha₂ hdst
  simp only [stateAlignedInitMDD] at ha₁ ha₂
  split_ifs at ha₁ ha₂ with hn0 hj0 hjn
  · rw [Finset.mem_singleton] at ha₁ ha₂; rw [ha₁, ha₂]
  · obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp ha₂; exact congrArg some (Fin.ext hdst)
  · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp ha₂; exact congrArg some (Fin.ext hdst)
  · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ha₂; rfl

/-- `stateAlignedInitMDD` satisfies `IsPairwiseArcSimple` across all steps. -/
theorem stateAlignedInitMDD_isPairwiseArcSimple :
    (stateAlignedInitMDD initFeas initCost stepFeas stepCost).IsPairwiseArcSimple := by
  rw [MDD.isPairwiseArcSimple_iff]; intro j a₁ ha₁ a₂ ha₂ ⟨hsrc, hdst⟩
  simp only [stateAlignedInitMDD] at ha₁ ha₂
  split_ifs at ha₁ ha₂ with hn0 hj0 hjn
  · rw [Finset.mem_singleton] at ha₁ ha₂; exact ha₁.trans ha₂.symm
  · obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp ha₂; obtain rfl : s₁ = s₂ := Fin.ext hdst; rfl
  · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp ha₂
    obtain rfl : p₁ = p₂ := Prod.ext (Fin.ext hsrc) (Fin.ext hdst); rfl
  · obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp ha₂; obtain rfl : s₁ = s₂ := Fin.ext hsrc; rfl

end StateAlignedProps

end StateAligned

section PeelingWitnesses

/-- Concrete 3-variable width-2 state-aligned MDD witnessing exact path partitioning, dead-node
cleanup, strict dual bound strengthening `3 < 8` upon peeling `(1, 0)`, and tightness of the
layer-1 peeled node-count bound `(n - 2) * w + 2 = 4 > (n - 3) * w + 2 = 2`. -/
def peelLayerOneSharpnessMDD : MDD 3 ℕ ℤ where
  rootLayer := 0
  termLayer := 3
  root := 0
  terminal := 0
  nodes | 0 => {0} | 1 => {0, 1} | 2 => {0, 1} | 3 => {0}
  arcs
    | 0 => { ⟨0, 0, 0, 1⟩, ⟨0, 1, 1, 5⟩ }
    | 1 => { ⟨0, 0, 0, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 1, 0, 2⟩ }
    | 2 => { ⟨0, 0, 2, 1⟩, ⟨1, 0, 2, 1⟩ }

lemma peelLayerOneSharpnessMDD_isFull : peelLayerOneSharpnessMDD.IsFull := by
  refine ⟨⟨by decide, rfl, rfl, fun i hi ↦ ?_, fun i a ha ↦ ?_⟩, rfl, rfl⟩
  · rcases hi with h | h <;> fin_cases i <;> contradiction
  · fin_cases i <;> revert a ha <;> decide

/-- Contrasting width-1 multi-arc counterexample on `sampleRelaxedMDD`: `width = 1`, yet node `0`
at step `0` receives `2 > 1` incoming arcs because `IsPairwiseArcSimple` fails. -/
theorem sampleRelaxedMDD_card_inArcs_gt_width :
    ¬ sampleRelaxedMDD.IsPairwiseArcSimple ∧
      sampleRelaxedMDD.width < ((sampleRelaxedMDD.arcs 0).filter fun a ↦ a.dst = 0).card := by
  refine ⟨fun h ↦ ?_, by decide⟩
  have heq := h 0 ⟨0, 0, 0, 0⟩ (by decide) ⟨0, 0, 1, 3⟩ (by decide) ⟨rfl, rfl⟩
  exact absurd (congrArg MDArc.label heq) (by decide)

/-- **Concrete `[Nontrivial]` Peeling & Sharpness Benchmark (`n = 3, w = 2`)**: certifies exact
solution partitioning, dead-node pruning on layer `2`, strict dual-bound improvement `3 < 8` after
peeling `(1, 0)`, and attainment of `(3 - 2) * 2 + 2 = 4` nodes in `peeledSubdiagram 1 0`. -/
theorem exists_nontrivial_peel_witness :
    Nontrivial (Fin 3) ∧ peelLayerOneSharpnessMDD.IsFull ∧
      peelLayerOneSharpnessMDD.IsPairwiseArcSimple ∧ peelLayerOneSharpnessMDD.width = 2 ∧
      (peelLayerOneSharpnessMDD.peeledSubdiagram 1 0).totalNodes = 4 ∧
      (peelLayerOneSharpnessMDD.peeledRemainder 1 0).nodes 2 = {1} ∧
      peelLayerOneSharpnessMDD.shortestValue <
        (peelLayerOneSharpnessMDD.peeledRemainder 1 0).shortestValue := by
  have hFull := peelLayerOneSharpnessMDD_isFull
  have hSimple : peelLayerOneSharpnessMDD.IsPairwiseArcSimple := by
    rw [MDD.isPairwiseArcSimple_iff]; intro i; fin_cases i <;> decide
  refine ⟨inferInstance, hFull, hSimple, by decide, by decide, by decide, ?_⟩
  let uV : peelLayerOneSharpnessMDD.Vertex := ⟨(1, 0), by decide⟩
  let u₂ : peelLayerOneSharpnessMDD.Vertex := ⟨(2, 0), by decide⟩
  let e₀ : peelLayerOneSharpnessMDD.rootNode ⟶ uV :=
    MDD.Arrow.mk' 0 ⟨0, 0, 0, 1⟩ (by decide) rfl rfl
  let e₁ : uV ⟶ u₂ := MDD.Arrow.mk' 1 ⟨0, 0, 0, 1⟩ (by decide) rfl rfl
  let e₂ : u₂ ⟶ peelLayerOneSharpnessMDD.termNode :=
    MDD.Arrow.mk' 2 ⟨0, 0, 2, 1⟩ (by decide) rfl rfl
  have hwt3 : ((((Quiver.Path.nil.cons e₀).cons e₁).cons e₂).addWeight
      peelLayerOneSharpnessMDD.arcWeight) = 3 := by
    simp only [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, MDD.arcWeight_mk',
      e₀, e₁, e₂]; decide
  have hle3 : peelLayerOneSharpnessMDD.shortestValue ≤ ((3 : ℤ) : WithTop ℤ) := by
    simpa [hwt3] using peelLayerOneSharpnessMDD.shortestValue_le_pathWeight
      (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂)
  let R := peelLayerOneSharpnessMDD.peeledRemainder 1 0
  have hR_full : R.IsFull := hFull.peeledRemainder 0 (by decide) (by decide)
  have hge8 : ((8 : ℤ) : WithTop ℤ) ≤ R.shortestValue := by
    rw [R.shortestValue_def, R.shortestDist_def]
    refine R.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    have hp_len : p.length = 3 := by
      have h := R.path_length_add_layer p
      rw [R.rootNode_val, R.termNode_val, hR_full.rootLayer_eq, hR_full.termLayer_eq] at h
      simpa using h
    obtain ⟨v₂, p₂, f₂, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp (by omega)
    obtain ⟨v₁, p₁, f₁, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₂).mp (by
      rw [Quiver.Path.length_cons] at hp_len; omega)
    obtain ⟨v₀, p₀, f₀, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp (by
      rw [Quiver.Path.length_cons, Quiver.Path.length_cons] at hp_len; omega)
    have hp₀ : p₀.length = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hp_len))
    obtain rfl := Quiver.Path.eq_of_length_zero p₀ hp₀
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p₀ hp₀
    have hs₀ : R.arrowStep f₀ = 0 := Fin.ext (by
      have h := congrArg (Fin.val ∘ Prod.fst) (R.arrow_castSucc_src f₀)
      rw [R.rootNode_val, hR_full.rootLayer_eq] at h; simpa using h)
    have hs₂ : R.arrowStep f₂ = 2 := Fin.ext (by
      have h := congrArg (Fin.val ∘ Prod.fst) (R.arrow_succ_dst f₂)
      rw [R.termNode_val, hR_full.termLayer_eq] at h; change (R.arrowStep f₂).1 + 1 = 3 at h; omega)
    have hs₁ : R.arrowStep f₁ = 1 := Fin.ext (by
      have h0 := R.arrow_layer_succ f₀
      have h1 := congrArg (Fin.val ∘ Prod.fst) (R.arrow_castSucc_src f₁)
      rw [R.rootNode_val, hR_full.rootLayer_eq] at h0
      change ((R.arrowStep f₁).castSucc).1 = v₁.1.1.1 at h1
      have h0' : v₁.1.1.1 = 1 := by simpa using h0
      rw [Fin.val_castSucc, h0'] at h1; exact h1)
    have heq₀ : R.arrowArc f₀ = ⟨0, 1, 1, 5⟩ := Finset.mem_singleton.mp
      ((show R.arcs 0 = {⟨0, 1, 1, 5⟩} by decide) ▸ (hs₀ ▸ R.arrowArc_mem f₀))
    have heq₁ : R.arrowArc f₁ = ⟨1, 1, 0, 2⟩ := Finset.mem_singleton.mp
      ((show R.arcs 1 = {⟨1, 1, 0, 2⟩} by decide) ▸ (hs₁ ▸ R.arrowArc_mem f₁))
    have heq₂ : R.arrowArc f₂ = ⟨1, 0, 2, 1⟩ := Finset.mem_singleton.mp
      ((show R.arcs 2 = {⟨1, 0, 2, 1⟩} by decide) ▸ (hs₂ ▸ R.arrowArc_mem f₂))
    rw [WithTop.coe_le_coe]
    simp only [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, R.arcWeight_eq_arrowVal,
      R.arrowVal_eq_arrowArc_val, heq₀, heq₁, heq₂]; decide
  exact lt_of_le_of_lt hle3 (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by decide)) hge8)

end PeelingWitnesses

end Optimization.DecisionDiagram
