module

public import PaperLib.Optimization.DecisionDiagram.Separation
public import PaperLib.Optimization.DecisionDiagram.Peeling

public import Mathlib.Data.Finset.Sort

/-!
# Multivalued Decision Diagrams: Separation Refinement Loop and Static Split Order

Reusable theory for separation-based refinement of multivalued decision diagrams (`MDD`):
the assignment-separation refinement loop (`assignSplitPred`, `splitAssignStep`,
`refineStepWithFilter`, `refineLayerNodes`, `refineLayer`, `refineBySeparation`) with
duplicate-label sequencing filtering (`dupLabelArcFilter`), the static split-order subgraph
commutation and label-domain equivalence properties on peeled subdiagrams, and a concrete
`[Nontrivial]` (`n = 3`) separation-refinement witness.

## Main declarations

- `Optimization.DecisionDiagram.MDD.assignSplitPred`,
  `Optimization.DecisionDiagram.MDD.splitAssignStep`,
  `Optimization.DecisionDiagram.MDD.refineStepWithFilter`,
  `Optimization.DecisionDiagram.MDD.splitAssignStep_mem_allDown_pos`,
  `Optimization.DecisionDiagram.MDD.refineStepWithFilter_isFull`,
  `Optimization.DecisionDiagram.MDD.refineStepWithFilter_width_le`,
  `Optimization.DecisionDiagram.MDD.refineStepWithFilter_mem_allDown_pos`,
  `Optimization.DecisionDiagram.MDD.shortestValue_le_refineStepWithFilter`,
  `Optimization.DecisionDiagram.MDD.refineStepWithFilter_isRelaxed`.
- `Optimization.DecisionDiagram.MDD.selectSplitNodeIds`,
  `Optimization.DecisionDiagram.MDD.refineLayerNodes`,
  `Optimization.DecisionDiagram.MDD.refineLayer`,
  `Optimization.DecisionDiagram.MDD.refineBySeparation`,
  `Optimization.DecisionDiagram.MDD.refineBySeparation_isWellFormed`,
  `Optimization.DecisionDiagram.MDD.refineBySeparation_isFull`,
  `Optimization.DecisionDiagram.MDD.refineBySeparation_width_le`,
  `Optimization.DecisionDiagram.MDD.refineBySeparation_shortestValue_le`,
  `Optimization.DecisionDiagram.MDD.refineBySeparation_isRelaxed`,
  `Optimization.DecisionDiagram.MDD.dupLabelArcFilter`,
  `Optimization.DecisionDiagram.MDD.dupLabelArcFilter_isSoundArcFilter`,
  `Optimization.DecisionDiagram.MDD.refineBySeparation_dupLabel_isRelaxed`.
- `Optimization.DecisionDiagram.MDD.splitNode_filterArcs_comm`,
  `Optimization.DecisionDiagram.MDD.peeledSubdiagram_splitNode_sol`,
  `Optimization.DecisionDiagram.MDD.peeledSubdiagram_splitNode_shortestValue`,
  `Optimization.DecisionDiagram.MDD.peeledSubdiagram_mem_allDown_of_exact`,
  `Optimization.DecisionDiagram.MDD.peeledSubdiagram_someDown_iff`,
  `Optimization.DecisionDiagram.MDD.peeledSubdiagram_allDown_iff`,
  `Optimization.DecisionDiagram.MDD.peeledSubdiagram_selectSplitNodes_iff`,
  `Optimization.DecisionDiagram.MDD.peeledSubdiagram_assignSplitPred_eq`.
- `Optimization.DecisionDiagram.sampleRefinedBySepMDD`,
  `Optimization.DecisionDiagram.exists_nontrivial_refineBySeparation_witness`.
-/

@[expose] public section

namespace Optimization.DecisionDiagram

namespace MDD

/-! ### Separation Refinement Loop (Algorithm 1) -/

section SeparationRefinement
variable {n : ℕ} {L K : Type*}

/-- Assignment-label split predicate on layer `k`: returns `true` iff incoming arc `a` has label `φ`
or originates at a predecessor `(k - 1, a.src)` already containing `φ` in `M.allDown`. -/
noncomputable def assignSplitPred (M : MDD n L K) (k : Fin (n + 1)) (φ : L)
    (a : MDArc L K) : Bool := by
  classical
  let prev : Fin (n + 1) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
  exact decide (φ = a.label ∨
    ∃ hmem : (prev, a.src) ∈ M.vertexFinset, φ ∈ M.allDown ⟨(prev, a.src), hmem⟩)

lemma assignSplitPred_def (M : MDD n L K) (k : Fin (n + 1)) (φ : L) (a : MDArc L K) :
    M.assignSplitPred k φ a = (by
      classical
      let prev : Fin (n + 1) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
      exact decide (φ = a.label ∨
        ∃ hmem : (prev, a.src) ∈ M.vertexFinset, φ ∈ M.allDown ⟨(prev, a.src), hmem⟩)) :=
  rfl

lemma assignSplitPred_eq_true_iff {M : MDD n L K} {k : Fin (n + 1)} {φ : L} {i : Fin n}
    (hin : i.1 + 1 = k.1) {b : MDArc L K} (hb : b ∈ M.arcs i) :
    M.assignSplitPred k φ b = true ↔
      b.label = φ ∨ φ ∈ M.allDown ⟨(i.castSucc, b.src), M.arc_src_mem_vertexFinset hb⟩ := by
  classical
  let prev : Fin (n + 1) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
  have hicast : i.castSucc = prev := Fin.ext (by simp [prev, Fin.val_castSucc]; omega)
  rw [assignSplitPred_def, decide_eq_true_iff]
  constructor
  · rintro (rfl | ⟨hmem, hall⟩)
    · exact Or.inl rfl
    · right
      have heq : (⟨(prev, b.src), hmem⟩ : M.Vertex) =
          ⟨(i.castSucc, b.src), M.arc_src_mem_vertexFinset hb⟩ :=
        Subtype.ext (Prod.ext hicast.symm rfl)
      exact heq ▸ hall
  · rintro (rfl | hall)
    · exact Or.inl rfl
    · right
      have hmem : (prev, b.src) ∈ M.vertexFinset := hicast ▸ M.arc_src_mem_vertexFinset hb
      have heq : (⟨(i.castSucc, b.src), M.arc_src_mem_vertexFinset hb⟩ : M.Vertex) =
          ⟨(prev, b.src), hmem⟩ := Subtype.ext (Prod.ext hicast rfl)
      exact ⟨hmem, heq ▸ hall⟩

/-- Single node-splitting step at `(k, u)` using fresh identifiers `M.freshId1 k`, `M.freshId2 k`,
and `M.assignSplitPred k φ`. -/
noncomputable def splitAssignStep (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (φ : L) :
    MDD n L K :=
  M.splitNode k u (M.freshId1 k) (M.freshId2 k) (M.assignSplitPred k φ)

lemma splitAssignStep_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (φ : L) :
    M.splitAssignStep k u φ =
      M.splitNode k u (M.freshId1 k) (M.freshId2 k) (M.assignSplitPred k φ) := rfl

@[simp, grind =] lemma splitAssignStep_rootLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) : (M.splitAssignStep k u φ).rootLayer = M.rootLayer := rfl

@[simp, grind =] lemma splitAssignStep_termLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) : (M.splitAssignStep k u φ).termLayer = M.termLayer := rfl

@[simp, grind =] lemma splitAssignStep_root (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) : (M.splitAssignStep k u φ).root = M.root := rfl

@[simp, grind =] lemma splitAssignStep_terminal (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) : (M.splitAssignStep k u φ).terminal = M.terminal := rfl

/-- Split node `(k, u)` on `φ` via `splitAssignStep` and then filter arcs using `keep`. -/
noncomputable def refineStepWithFilter (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (φ : L)
    (keep : Fin n → MDArc L K → Bool) : MDD n L K :=
  (M.splitAssignStep k u φ).filterArcs keep

lemma refineStepWithFilter_def (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (φ : L)
    (keep : Fin n → MDArc L K → Bool) :
    M.refineStepWithFilter k u φ keep = (M.splitAssignStep k u φ).filterArcs keep := rfl

@[simp, grind =] lemma refineStepWithFilter_rootLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) (keep : Fin n → MDArc L K → Bool) :
    (M.refineStepWithFilter k u φ keep).rootLayer = M.rootLayer := rfl

@[simp, grind =] lemma refineStepWithFilter_termLayer (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) (keep : Fin n → MDArc L K → Bool) :
    (M.refineStepWithFilter k u φ keep).termLayer = M.termLayer := rfl

@[simp, grind =] lemma refineStepWithFilter_root (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) (keep : Fin n → MDArc L K → Bool) :
    (M.refineStepWithFilter k u φ keep).root = M.root := rfl

@[simp, grind =] lemma refineStepWithFilter_terminal (M : MDD n L K) (k : Fin (n + 1)) (u : ℕ)
    (φ : L) (keep : Fin n → MDArc L K → Bool) :
    (M.refineStepWithFilter k u φ keep).terminal = M.terminal := rfl

lemma splitAssignStep_isWellFormed {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1))
    (hroot : M.rootLayer < k) (hterm : k < M.termLayer) (u : ℕ) (φ : L) :
    (M.splitAssignStep k u φ).IsWellFormed :=
  splitNode_isWellFormed hwf k hroot hterm u (M.freshId1 k) (M.freshId2 k)
    (M.assignSplitPred k φ)

lemma splitAssignStep_isFull {M : MDD n L K} (hFull : M.IsFull) (k : Fin (n + 1))
    (hk0 : 0 < k.1) (hkn : k.1 < n) (u : ℕ) (φ : L) :
    (M.splitAssignStep k u φ).IsFull :=
  splitNode_isFull hFull k hk0 hkn u (M.freshId1 k) (M.freshId2 k) (M.assignSplitPred k φ)

/-- `refineStepWithFilter` preserves `IsWellFormed` on internal layers
`M.rootLayer < k < M.termLayer`. -/
theorem refineStepWithFilter_isWellFormed {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) (u : ℕ) (φ : L)
    (keep : Fin n → MDArc L K → Bool) : (M.refineStepWithFilter k u φ keep).IsWellFormed :=
  filterArcs_isWellFormed (splitAssignStep_isWellFormed hwf k hroot hterm u φ) keep

/-- `refineStepWithFilter` preserves `IsFull` on internal layers `0 < k.1 < n`. -/
theorem refineStepWithFilter_isFull {M : MDD n L K} (hFull : M.IsFull) (k : Fin (n + 1))
    (hk0 : 0 < k.1) (hkn : k.1 < n) (u : ℕ) (φ : L) (keep : Fin n → MDArc L K → Bool) :
    (M.refineStepWithFilter k u φ keep).IsFull :=
  filterArcs_isFull (splitAssignStep_isFull hFull k hk0 hkn u φ) keep

/-- Width preservation of `refineStepWithFilter`: if `M.width ≤ w_m`, `M.layerWidth k < w_m`, and
`u ∈ M.nodes k`, then `(M.refineStepWithFilter k u φ keep).width ≤ w_m`. -/
theorem refineStepWithFilter_width_le {M : MDD n L K} (k : Fin (n + 1)) {u w_m : ℕ}
    (hu : u ∈ M.nodes k) (hw : M.width ≤ w_m) (hk : M.layerWidth k < w_m) (φ : L)
    (keep : Fin n → MDArc L K → Bool) :
    (M.refineStepWithFilter k u φ keep).width ≤ w_m := by
  rw [refineStepWithFilter_def, filterArcs_width, width_def]
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik
    rw [splitAssignStep_def, splitNode_layerWidth_target M i hu (M.freshId1_notMem i)
      (M.freshId2_notMem i) (M.freshId1_ne_freshId2 i) _]
    exact hk
  · rw [splitAssignStep_def, splitNode_layerWidth_of_ne M k _ _ _ _ hik]
    exact (M.layerWidth_le_width i).trans hw

/-- **Positive-branch separation for `splitAssignStep`**: every walk to `(k, M.freshId1 k)` in
`M.splitAssignStep k u φ` traverses label `φ`. -/
theorem splitAssignStep_mem_allDown_pos [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u : ℕ}
    (hu : u ∈ M.nodes k) (φ : L)
    (u₁Node : (M.splitAssignStep k u φ).Vertex) (hu₁Node : u₁Node.1 = (k, M.freshId1 k)) :
    φ ∈ (M.splitAssignStep k u φ).allDown u₁Node := by
  refine splitNode_mem_allDown_pos hwf k hroot hterm hu (M.freshId1_notMem k)
    (M.freshId2_notMem k) (M.freshId1_ne_freshId2 k) (M.assignSplitPred k φ) φ ?_ u₁Node hu₁Node
  intro i b hb hin _ hpred
  exact (M.assignSplitPred_eq_true_iff hin hb).mp hpred

/-- Arc filtering monotonically enlarges `allDown`: whenever `M'.arcs ⊆ M.arcs` with matching root,
`M.allDown u ⊆ M'.allDown u'`. -/
theorem allDown_subset_of_arcs_subset {M M' : MDD n L K}
    (hrootL : M'.rootLayer = M.rootLayer) (hroot : M'.root = M.root)
    (hsub : ∀ i : Fin n, M'.arcs i ⊆ M.arcs i) {u : M.Vertex} {u' : M'.Vertex} (hu : u'.1 = u.1) :
    M.allDown u ⊆ M'.allDown u' := fun l hl p' ↦ by
  have hrt : M'.rootNode.1 = M.rootNode.1 := by
    rw [M'.rootNode_val, M.rootNode_val, hrootL, hroot]
  obtain ⟨p, hlbl, -⟩ :=
    exists_transferPath p' M.rootNode u hrt hu (M'.pathArcsMem_of_subset hsub p')
  rw [← hlbl]; exact hl p

/-- **Positive-branch separation after filtering**: `φ` lies in
`(M.refineStepWithFilter k u φ keep).allDown` at `(k, M.freshId1 k)`. -/
theorem refineStepWithFilter_mem_allDown_pos [AddCommMonoid K] {M : MDD n L K}
    (hwf : M.IsWellFormed) (k : Fin (n + 1)) (hroot : M.rootLayer < k) (hterm : k < M.termLayer)
    {u : ℕ} (hu : u ∈ M.nodes k) (φ : L) (keep : Fin n → MDArc L K → Bool)
    (u₁Node : (M.refineStepWithFilter k u φ keep).Vertex)
    (hu₁Node : u₁Node.1 = (k, M.freshId1 k)) :
    φ ∈ (M.refineStepWithFilter k u φ keep).allDown u₁Node := by
  have hu₁_mem : M.freshId1 k ∈ (M.splitAssignStep k u φ).nodes k := by
    rw [splitAssignStep_def, splitNode_nodes_target]
    exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  let v₁ : (M.splitAssignStep k u φ).Vertex :=
    ⟨(k, M.freshId1 k), (M.splitAssignStep k u φ).mem_vertexFinset_of_mem_nodes hu₁_mem⟩
  exact allDown_subset_of_arcs_subset (M := M.splitAssignStep k u φ)
    (M' := M.refineStepWithFilter k u φ keep) rfl rfl
    ((M.splitAssignStep k u φ).filterArcs_arcs_subset keep) (by rw [hu₁Node])
    (splitAssignStep_mem_allDown_pos hwf k hroot hterm hu φ v₁ rfl)

/-- `refineStepWithFilter` never decreases `shortestValue`. -/
theorem shortestValue_le_refineStepWithFilter [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed) (k : Fin (n + 1))
    (hroot : M.rootLayer < k) (hterm : k < M.termLayer) {u : ℕ} (hu : u ∈ M.nodes k) (φ : L)
    (keep : Fin n → MDArc L K → Bool) :
    M.shortestValue ≤ (M.refineStepWithFilter k u φ keep).shortestValue := by
  have h1 : M.shortestValue = (M.splitAssignStep k u φ).shortestValue :=
    (splitNode_shortestValue hwf k hroot hterm hu (M.freshId1_notMem k)
      (M.freshId2_notMem k) _).symm
  rw [h1, refineStepWithFilter_def]
  exact (M.splitAssignStep k u φ).shortestValue_le_filterArcs keep

/-- `refineStepWithFilter` preserves `IsRelaxed` whenever `keep` is a sound arc filter on the split
diagram `M.splitAssignStep k u φ`. -/
theorem refineStepWithFilter_isRelaxed [AddCommMonoid K] [LE K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hRel : M.IsRelaxed feasible obj) (k : Fin (n + 1)) (hk0 : 0 < k.1) (hkn : k.1 < n)
    {u : ℕ} (_hu : u ∈ M.nodes k) (φ : L) {keep : Fin n → MDArc L K → Bool}
    (hsound : (M.splitAssignStep k u φ).IsSoundArcFilter feasible obj keep) :
    (M.refineStepWithFilter k u φ keep).IsRelaxed feasible obj := by
  have hFull₁ := splitAssignStep_isFull hRel.isFull k hk0 hkn u φ
  exact hsound.filterArcs_isRelaxed hFull₁

/-- Sorted list of node identifiers on layer `k` belonging to `M.selectSplitNodes k φ`. -/
noncomputable def selectSplitNodeIds (M : MDD n L K) (k : Fin (n + 1)) (φ : L) : List ℕ := by
  classical
  exact ((M.nodes k).sort (· ≤ ·)).filter fun u ↦
    ∃ hmem : (k, u) ∈ M.vertexFinset, ⟨(k, u), hmem⟩ ∈ M.selectSplitNodes k φ

lemma selectSplitNodeIds_def (M : MDD n L K) (k : Fin (n + 1)) (φ : L) :
    M.selectSplitNodeIds k φ = (by
      classical
      exact ((M.nodes k).sort (· ≤ ·)).filter fun u ↦
        ∃ hmem : (k, u) ∈ M.vertexFinset, ⟨(k, u), hmem⟩ ∈ M.selectSplitNodes k φ) := rfl

/-- Iterate over candidate node identifiers `cand : List ℕ` on layer `k`, splitting and filtering
each valid member while `cur.layerWidth k < w_m`. -/
noncomputable def refineLayerNodes (M : MDD n L K) (k : Fin (n + 1)) (w_m : ℕ) (φ : L)
    (cand : List ℕ) (keepRule : MDD n L K → Fin n → MDArc L K → Bool) : MDD n L K := by
  classical
  exact cand.foldl (fun cur u ↦
    if cur.layerWidth k < w_m ∧ u ∈ cur.nodes k then
      cur.refineStepWithFilter k u φ (keepRule (cur.splitAssignStep k u φ))
    else cur) M

lemma refineLayerNodes_def (M : MDD n L K) (k : Fin (n + 1)) (w_m : ℕ) (φ : L)
    (cand : List ℕ) (keepRule : MDD n L K → Fin n → MDArc L K → Bool) :
    M.refineLayerNodes k w_m φ cand keepRule = (by
      classical
      exact cand.foldl (fun cur u ↦
        if cur.layerWidth k < w_m ∧ u ∈ cur.nodes k then
          cur.refineStepWithFilter k u φ (keepRule (cur.splitAssignStep k u φ))
        else cur) M) := rfl

/-- Single pass over an assignment ordering `ordering : List L` on layer `k`, selecting candidate
split nodes for each `φ ∈ ordering` while `cur.layerWidth k < w_m`. -/
noncomputable def refineLayerPass (M : MDD n L K) (k : Fin (n + 1)) (w_m : ℕ)
    (ordering : List L) (keepRule : MDD n L K → Fin n → MDArc L K → Bool) : MDD n L K :=
  ordering.foldl (fun cur φ ↦
    if cur.layerWidth k < w_m then
      cur.refineLayerNodes k w_m φ (cur.selectSplitNodeIds k φ) keepRule
    else cur) M

/-- Auxiliary `rounds`-step separation iteration on layer `k` bounded by width `w_m`. -/
noncomputable def refineLayerAux (M : MDD n L K) (k : Fin (n + 1)) (w_m : ℕ)
    (ordering : List L) (keepRule : MDD n L K → Fin n → MDArc L K → Bool) : ℕ → MDD n L K
  | 0 => M
  | r + 1 =>
    let cur := M.refineLayerAux k w_m ordering keepRule r
    if cur.layerWidth k < w_m then cur.refineLayerPass k w_m ordering keepRule else cur

/-- Repeated separation pass on layer `k` bounded by `w_m` rounds (Algorithm 1 inner `while` loop,
since each split strictly increases `layerWidth k` by `1` up to `w_m`). -/
noncomputable def refineLayer (M : MDD n L K) (k : Fin (n + 1)) (w_m : ℕ) (ordering : List L)
    (keepRule : MDD n L K → Fin n → MDArc L K → Bool) : MDD n L K :=
  M.refineLayerAux k w_m ordering keepRule w_m

lemma refineLayer_def (M : MDD n L K) (k : Fin (n + 1)) (w_m : ℕ) (ordering : List L)
    (keepRule : MDD n L K → Fin n → MDArc L K → Bool) :
    M.refineLayer k w_m ordering keepRule = M.refineLayerAux k w_m ordering keepRule w_m := rfl

/-- **Algorithm 1 (`algo:RelaxedAlgo`) — Separation Refinement Loop**: refines internal layers
`1 ... n - 1` top-down up to maximum width `w_m` using assignment ordering `ordering` and
diagram-dependent arc-filter rule `keepRule`. -/
noncomputable def refineBySeparation (M : MDD n L K) (w_m : ℕ) (ordering : List L)
    (keepRule : MDD n L K → Fin n → MDArc L K → Bool) : MDD n L K :=
  ((List.finRange (n + 1)).filter fun k ↦ decide (0 < k.1 ∧ k.1 < n)).foldl
    (fun cur k ↦ cur.refineLayer k w_m ordering keepRule) M

lemma refineBySeparation_def (M : MDD n L K) (w_m : ℕ) (ordering : List L)
    (keepRule : MDD n L K → Fin n → MDArc L K → Bool) :
    M.refineBySeparation w_m ordering keepRule =
      ((List.finRange (n + 1)).filter fun k ↦ decide (0 < k.1 ∧ k.1 < n)).foldl
        (fun cur k ↦ cur.refineLayer k w_m ordering keepRule) M := rfl

private lemma refineStep_invariant {w_m : ℕ}
    (keepRule : MDD n L K → Fin n → MDArc L K → Bool)
    (P : MDD n L K → Prop)
    (hstep : ∀ (D : MDD n L K) (k : Fin (n + 1)) (u : ℕ) (φ : L),
      0 < k.1 → k.1 < n → P D → D.layerWidth k < w_m → u ∈ D.nodes k →
      P (D.refineStepWithFilter k u φ (keepRule (D.splitAssignStep k u φ)))) :
    (∀ (D : MDD n L K) (k : Fin (n + 1)) (φ : L) (cand : List ℕ),
      0 < k.1 → k.1 < n → P D → P (D.refineLayerNodes k w_m φ cand keepRule)) ∧
    (∀ (D : MDD n L K) (k : Fin (n + 1)) (ordering : List L),
      0 < k.1 → k.1 < n → P D → P (D.refineLayer k w_m ordering keepRule)) ∧
    (∀ (D : MDD n L K) (ordering : List L),
      P D → P (D.refineBySeparation w_m ordering keepRule)) := by
  have hNodes : ∀ (D : MDD n L K) (k : Fin (n + 1)) (φ : L) (cand : List ℕ),
      0 < k.1 → k.1 < n → P D → P (D.refineLayerNodes k w_m φ cand keepRule) := by
    intro D k φ cand hk0 hkn hD
    rw [refineLayerNodes_def]
    induction cand generalizing D with
    | nil => exact hD
    | cons u us ih =>
      dsimp only [List.foldl_cons]
      split_ifs with hcond
      · exact ih _ (hstep D k u φ hk0 hkn hD hcond.1 hcond.2)
      · exact ih D hD
  have hPass : ∀ (D : MDD n L K) (k : Fin (n + 1)) (ordering : List L),
      0 < k.1 → k.1 < n → P D → P (D.refineLayerPass k w_m ordering keepRule) := by
    intro D k ordering hk0 hkn hD
    dsimp [refineLayerPass]
    induction ordering generalizing D with
    | nil => exact hD
    | cons φ φs ih =>
      dsimp only [List.foldl_cons]
      split_ifs
      · exact ih _ (hNodes D k φ (D.selectSplitNodeIds k φ) hk0 hkn hD)
      · exact ih D hD
  have hLayerAux : ∀ (t : ℕ) (D : MDD n L K) (k : Fin (n + 1)) (ordering : List L),
      0 < k.1 → k.1 < n → P D → P (D.refineLayerAux k w_m ordering keepRule t) := by
    intro t D k ordering hk0 hkn hD
    induction t with
    | zero => exact hD
    | succ r ih =>
      dsimp only [refineLayerAux]
      split_ifs
      · exact hPass _ k ordering hk0 hkn ih
      · exact ih
  have hLayer : ∀ (D : MDD n L K) (k : Fin (n + 1)) (ordering : List L),
      0 < k.1 → k.1 < n → P D → P (D.refineLayer k w_m ordering keepRule) :=
    fun D k ordering hk0 hkn hD ↦ hLayerAux w_m D k ordering hk0 hkn hD
  refine ⟨hNodes, hLayer, fun D ordering hD ↦ ?_⟩
  rw [refineBySeparation_def]
  have hfold : ∀ (ks : List (Fin (n + 1))) (cur : MDD n L K),
      (∀ k ∈ ks, 0 < k.1 ∧ k.1 < n) → P cur →
      P (ks.foldl (fun c k ↦ c.refineLayer k w_m ordering keepRule) cur) := by
    intro ks cur hks hcur
    induction ks generalizing cur with
    | nil => exact hcur
    | cons k ks ih =>
      have hk := hks k (by simp)
      exact ih _ (fun l hl ↦ hks l (by simp [hl])) (hLayer cur k ordering hk.1 hk.2 hcur)
  exact hfold _ D (fun k hk ↦ by simpa using (List.mem_filter.mp hk).2) hD

/-- `refineBySeparation` preserves `IsFull`. -/
theorem refineBySeparation_isFull {M : MDD n L K} (hFull : M.IsFull) (w_m : ℕ)
    (ordering : List L) (keepRule : MDD n L K → Fin n → MDArc L K → Bool) :
    (M.refineBySeparation w_m ordering keepRule).IsFull :=
  (refineStep_invariant keepRule MDD.IsFull fun _ k _ _ hk0 hkn hD _ _ ↦
    refineStepWithFilter_isFull hD k hk0 hkn _ _ _).2.2 M ordering hFull

/-- `refineBySeparation` preserves `IsWellFormed` when `M.IsFull`. -/
theorem refineBySeparation_isWellFormed {M : MDD n L K} (hFull : M.IsFull) (w_m : ℕ)
    (ordering : List L) (keepRule : MDD n L K → Fin n → MDArc L K → Bool) :
    (M.refineBySeparation w_m ordering keepRule).IsWellFormed :=
  (refineBySeparation_isFull hFull w_m ordering keepRule).isWellFormed

/-- If `M.width ≤ w_m`, then `M.refineBySeparation w_m ordering keepRule` maintains `width ≤ w_m`.
-/
theorem refineBySeparation_width_le {M : MDD n L K} {w_m : ℕ} (hw : M.width ≤ w_m)
    (ordering : List L) (keepRule : MDD n L K → Fin n → MDArc L K → Bool) :
    (M.refineBySeparation w_m ordering keepRule).width ≤ w_m :=
  (refineStep_invariant keepRule (fun D ↦ D.width ≤ w_m) fun _ k _ _ _ _ hD hk hu ↦
    refineStepWithFilter_width_le k hu hD hk _ _).2.2 M ordering hw

/-- `refineBySeparation` never weakens `M.shortestValue` on full MDDs. -/
theorem refineBySeparation_shortestValue_le [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {M : MDD n L K} (hFull : M.IsFull) (w_m : ℕ) (ordering : List L)
    (keepRule : MDD n L K → Fin n → MDArc L K → Bool) :
    M.shortestValue ≤ (M.refineBySeparation w_m ordering keepRule).shortestValue :=
  (refineStep_invariant keepRule (fun D ↦ D.IsFull ∧ M.shortestValue ≤ D.shortestValue)
    fun D k u φ hk0 hkn ⟨hDF, hDv⟩ _ hu ↦ by
      have hroot : D.rootLayer < k := by
        change D.rootLayer.1 < k.1; rw [hDF.rootLayer_eq]; exact hk0
      have hterm : k < D.termLayer := by
        change k.1 < D.termLayer.1; rw [hDF.termLayer_eq]; exact hkn
      exact ⟨refineStepWithFilter_isFull hDF k hk0 hkn u φ _,
        hDv.trans (shortestValue_le_refineStepWithFilter hDF.isWellFormed k hroot hterm hu φ _)⟩
    ).2.2 M ordering ⟨hFull, le_rfl⟩ |>.2

/-- **Relaxation Soundness of `refineBySeparation`**: if `M` is relaxed for `(feasible, obj)` and
`keepRule` yields a sound arc filter (`IsSoundArcFilter`) on every relaxed split diagram, then the
refined MDD remains relaxed. -/
theorem refineBySeparation_isRelaxed [AddCommMonoid K] [LE K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hRel : M.IsRelaxed feasible obj) (w_m : ℕ) (ordering : List L)
    (keepRule : MDD n L K → Fin n → MDArc L K → Bool)
    (hsound :
      ∀ D : MDD n L K, D.IsRelaxed feasible obj → D.IsSoundArcFilter feasible obj (keepRule D)) :
    (M.refineBySeparation w_m ordering keepRule).IsRelaxed feasible obj :=
  (refineStep_invariant keepRule (fun D ↦ D.IsRelaxed feasible obj)
    fun D k u φ hk0 hkn hDR _ hu ↦ by
      have hsplit : (D.splitAssignStep k u φ).IsRelaxed feasible obj :=
        splitNode_isRelaxed hDR k hk0 hkn hu (D.freshId1_notMem k) (D.freshId2_notMem k) _
      exact refineStepWithFilter_isRelaxed hDR k hk0 hkn hu φ (hsound _ hsplit)
    ).2.2 M ordering hRel

/-- Duplicate-label (AllDifferent) arc filter for sequencing problems: drops an arc `a` at step `i`
whenever `a.label` already belongs to `M.allDown (i.castSucc, a.src)`. -/
noncomputable def dupLabelArcFilter (M : MDD n L K) (i : Fin n) (a : MDArc L K) : Bool := by
  classical
  exact !decide (∃ hmem : (i.castSucc, a.src) ∈ M.vertexFinset,
    a.label ∈ M.allDown ⟨(i.castSucc, a.src), hmem⟩)

lemma dupLabelArcFilter_def (M : MDD n L K) (i : Fin n) (a : MDArc L K) :
    M.dupLabelArcFilter i a = (by
      classical
      exact !decide (∃ hmem : (i.castSucc, a.src) ∈ M.vertexFinset,
        a.label ∈ M.allDown ⟨(i.castSucc, a.src), hmem⟩)) := rfl

private lemma path_comp_cons_left_ref {M : MDD n L K} {u x y z : M.Vertex}
    (q : Quiver.Path u x) (e : x ⟶ y) (s : Quiver.Path y z) :
    (q.cons e).comp s = q.comp ((Quiver.Path.nil.cons e).comp s) := by
  induction s with
  | nil => simp
  | cons s' f ihs => simp [Quiver.Path.comp_cons, ihs]

private lemma pathLabels_cast_ref (M : MDD n L K) {a b a' b' : M.Vertex} (q : Quiver.Path a b)
    (ha : a = a') (hb : b = b') : M.pathLabels (q.cast ha hb) = M.pathLabels q := by
  subst ha; subst hb; rfl

private lemma addWeight_cast_ref [AddMonoid K] (M : MDD n L K) {a b a' b' : M.Vertex}
    (q : Quiver.Path a b) (ha : a = a') (hb : b = b') :
    (q.cast ha hb).addWeight M.arcWeight = q.addWeight M.arcWeight := by
  subst ha; subst hb; rfl

/-- **AllDifferent Soundness Theorem**: whenever every `x ∈ feasible` is injective
(`Function.Injective x`) and `M.IsRelaxed feasible obj`, `M.dupLabelArcFilter` is a sound arc
filter on `M`. -/
theorem dupLabelArcFilter_isSoundArcFilter [LE K] [AddMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hinj : ∀ x ∈ feasible, Function.Injective x) (hRel : M.IsRelaxed feasible obj) :
    M.IsSoundArcFilter feasible obj M.dupLabelArcFilter := by
  classical
  refine isSoundArcFilter_of_no_feasible_path hRel fun hFull p hpfeas ↦ ?_
  have hp_len_eq : (M.pathLabels p).length = n := by
    rw [M.pathLabels_length, M.rootNode_val, M.termNode_val,
      hFull.rootLayer_eq, hFull.termLayer_eq]; simp
  have hkept_prefix : ∀ {v : M.Vertex} (q : Quiver.Path M.rootNode v)
      (r : Quiver.Path v M.termNode), p = q.comp r → M.PathKept M.dupLabelArcFilter q := by
    intro v q; induction q with
    | nil => intro _ _; simp
    | @cons u v₀ q' e ih =>
      intro r hp_eq
      rw [pathKept_cons]
      refine ⟨ih ((Quiver.Path.nil.cons e).comp r)
        (hp_eq.trans (path_comp_cons_left_ref q' e r)), ?_⟩
      rw [dupLabelArcFilter_def, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨hmem, hall⟩
      let i := M.arrowStep e
      let a := M.arrowArc e
      have hu_eq : u = ⟨(i.castSucc, a.src), hmem⟩ := Subtype.ext (M.arrow_castSucc_src e).symm
      have hmem_lbl : a.label ∈ M.pathLabels q' := by
        have hq := hall (q'.cast rfl hu_eq)
        rwa [pathLabels_cast_ref M q' rfl hu_eq] at hq
      obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hmem_lbl
      have hq'_len : (M.pathLabels q').length = i.1 := by
        rw [M.pathLabels_length, M.rootNode_val, hFull.rootLayer_eq]
        have := congrArg (Fin.val ∘ Prod.fst) (M.arrow_castSucc_src e)
        simpa [Fin.val_castSucc] using this.symm
      have hm_lt_i : m < i.1 := hq'_len ▸ hm_lt
      have hp_comp : M.pathLabels p =
          (M.pathLabels q' ++ [a.label]) ++ M.pathLabels r := by
        rw [hp_eq, M.pathLabels_comp, M.pathLabels_cons, M.arrowLabel_eq_arrowArc_label]
      have hof : List.ofFn (M.pathAssign hFull p) = M.pathLabels p := M.ofFn_pathAssign hFull p
      have hx_m : M.pathAssign hFull p ⟨m, Nat.lt_trans hm_lt_i i.2⟩ = a.label := by
        have hm_n : m < n := Nat.lt_trans hm_lt_i i.2
        have hm_p : m < (M.pathLabels p).length := hp_len_eq.symm ▸ hm_n
        have hg := congrArg (fun l : List L ↦ l[m]?) hof
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hm_n),
          List.getElem?_eq_getElem hm_p, Option.some_inj, List.getElem_ofFn] at hg
        rw [hg]
        have h1 : (M.pathLabels p)[m]'hm_p = (M.pathLabels q' ++ [a.label])[m]'(by
          simp [hq'_len]; omega) := by
          simp_rw [hp_comp]; rw [List.getElem_append_left (by simp [hq'_len]; omega)]
        rw [h1, List.getElem_append_left hm_lt]; exact hm_eq
      have hx_i : M.pathAssign hFull p i = a.label := by
        have hi_p : i.1 < (M.pathLabels p).length := hp_len_eq.symm ▸ i.2
        have hg := congrArg (fun l : List L ↦ l[i.1]?) hof
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2),
          List.getElem?_eq_getElem hi_p, Option.some_inj, List.getElem_ofFn] at hg
        rw [hg]
        have h1 : (M.pathLabels p)[i.1]'hi_p = (M.pathLabels q' ++ [a.label])[i.1]'(by
          simp [hq'_len]) := by
          simp_rw [hp_comp]; rw [List.getElem_append_left (by simp [hq'_len])]
        rw [h1, List.getElem_append_right (by omega)]; simp [hq'_len]
      have hidx_val : (⟨m, Nat.lt_trans hm_lt_i i.2⟩ : Fin n).1 = i.1 :=
        congrArg Fin.val (hinj _ hpfeas (hx_m.trans hx_i.symm))
      change m = i.1 at hidx_val
      omega
  exact hkept_prefix p Quiver.Path.nil (by simp)

/-- **Unconditional AllDifferent Refinement Soundness**: for sequencing feasibility
(`∀ x ∈ feasible, Function.Injective x`), `refineBySeparation` with `dupLabelArcFilter` preserves
`IsRelaxed`. -/
theorem refineBySeparation_dupLabel_isRelaxed [AddCommMonoid K] [LE K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K}
    (hinj : ∀ x ∈ feasible, Function.Injective x) (hRel : M.IsRelaxed feasible obj)
    (w_m : ℕ) (ordering : List L) :
    (M.refineBySeparation w_m ordering MDD.dupLabelArcFilter).IsRelaxed feasible obj :=
  refineBySeparation_isRelaxed hRel w_m ordering MDD.dupLabelArcFilter
    fun _ hD ↦ dupLabelArcFilter_isSoundArcFilter hinj hD

end SeparationRefinement

/-! ### Static Split-Order Subgraph Commutation and Label-Domain Equivalence -/

section StaticSplitOrder
variable {n : ℕ} {L K : Type*}

private lemma filterArcs_arcs_eq (M : MDD n L K) (keep : Fin n → MDArc L K → Bool) (i : Fin n) :
    (M.filterArcs keep).arcs i = (M.arcs i).filter fun a ↦ keep i a = true := rfl

/-- **Diagram Commutation of Splits and Disjoint-Layer Arc Filtering**: splitting a node at layer
`j` commutes identically with an arc filter `keep` that leaves steps `j - 1` and `j` untouched
(such as prefix filtering below layer `k < j`). -/
theorem splitNode_filterArcs_comm (M : MDD n L K) (j : Fin (n + 1)) (y y₁ y₂ : ℕ)
    (pred : MDArc L K → Bool) (keep : Fin n → MDArc L K → Bool)
    (hkeep : ∀ i : Fin n, i.1 + 1 = j.1 ∨ i.1 = j.1 → ∀ a, keep i a = true) :
    (M.filterArcs keep).splitNode j y y₁ y₂ pred =
      (M.splitNode j y y₁ y₂ pred).filterArcs keep := by
  refine MDD.ext rfl rfl rfl rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · by_cases hij : i = j
    · subst hij
      rw [splitNode_nodes_target, filterArcs_nodes, filterArcs_nodes, splitNode_nodes_target]
    · rw [splitNode_nodes_eq_self _ _ _ _ _ _ hij, filterArcs_nodes, filterArcs_nodes,
        splitNode_nodes_eq_self _ _ _ _ _ _ hij]
  · by_cases hin : i.1 + 1 = j.1
    · have hk : ∀ a, keep i a = true := hkeep i (.inl hin)
      rw [splitNode_arcs_in (M.filterArcs keep) _ _ _ _ _ hin, filterArcs_arcs_eq,
        filterArcs_arcs_eq, splitNode_arcs_in M _ _ _ _ _ hin]
      simp [hk]
    · by_cases hout : i.1 = j.1
      · have hk : ∀ a, keep i a = true := hkeep i (.inr hout)
        rw [splitNode_arcs_out (M.filterArcs keep) _ _ _ _ _ hout, filterArcs_arcs_eq,
          filterArcs_arcs_eq, splitNode_arcs_out M _ _ _ _ _ hout]
        simp [hk]
      · rw [splitNode_arcs_other _ _ _ _ _ _ hin hout, filterArcs_arcs_eq, filterArcs_arcs_eq,
          splitNode_arcs_other _ _ _ _ _ _ hin hout]

private def splitProjCoord (j : Fin (n + 1)) (y y₁ y₂ : ℕ) (x : Fin (n + 1) × ℕ) :
    Fin (n + 1) × ℕ :=
  if x.1 = j ∧ (x.2 = y₁ ∨ x.2 = y₂) then (j, y) else x

private lemma splitProjCoord_mem {M : MDD n L K} (hwf : M.IsWellFormed) (j : Fin (n + 1))
    (hrj : M.rootLayer < j) (hjt : j < M.termLayer) {y y₁ y₂ : ℕ} (hy : y ∈ M.nodes j)
    (pred : MDArc L K → Bool) (v : (M.splitNode j y y₁ y₂ pred).Vertex) :
    splitProjCoord j y y₁ y₂ v.1 ∈ M.vertexFinset := by
  classical
  have hwf' := splitNode_isWellFormed hwf j hrj hjt y y₁ y₂ pred
  rcases v with ⟨vp, hvp⟩
  by_cases hhit : vp.1 = j ∧ (vp.2 = y₁ ∨ vp.2 = y₂)
  · simp only [splitProjCoord, hhit, and_self, ↓reduceIte]; exact M.mem_vertexFinset_of_mem_nodes hy
  · simp only [splitProjCoord, hhit, ↓reduceIte]
    have hlayer : ∀ (i : Fin (n + 1)) (x : ℕ),
        x ∈ (M.splitNode j y y₁ y₂ pred).nodes i → (i, x) = vp → vp ∈ M.vertexFinset := by
      intro i x hx hix; rw [← hix]; by_cases hij : i = j
      · subst hij; rw [splitNode_nodes_target] at hx
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with ⟨hxm, -⟩ | rfl | rfl
        · exact M.mem_vertexFinset_of_mem_nodes hxm
        · exact absurd ⟨(congrArg Prod.fst hix).symm, Or.inl (congrArg Prod.snd hix).symm⟩ hhit
        · exact absurd ⟨(congrArg Prod.fst hix).symm, Or.inr (congrArg Prod.snd hix).symm⟩ hhit
      · rw [splitNode_nodes_eq_self _ _ _ _ _ _ hij] at hx
        exact M.mem_vertexFinset_of_mem_nodes hx
    rw [(M.splitNode j y y₁ y₂ pred).vertexFinset_def] at hvp
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and] at hvp
    rcases hvp with hvp | hvp | ⟨i, x, hx, hix⟩ | ⟨i, ⟨a, ha, hia⟩ | ⟨a, ha, hia⟩⟩
    · rw [hvp]; exact M.root_mem_vertexFinset
    · rw [hvp]; exact M.terminal_mem_vertexFinset
    · exact hlayer i x hx hix
    · exact hlayer i.castSucc a.src (hwf'.src_mem ha) hia
    · exact hlayer i.succ a.dst (hwf'.dst_mem ha) hia

private def splitProjVertex {M : MDD n L K} (hwf : M.IsWellFormed) (j : Fin (n + 1))
    (hrj : M.rootLayer < j) (hjt : j < M.termLayer) {y y₁ y₂ : ℕ} (hy : y ∈ M.nodes j)
    (pred : MDArc L K → Bool) (v : (M.splitNode j y y₁ y₂ pred).Vertex) : M.Vertex :=
  ⟨splitProjCoord j y y₁ y₂ v.1, splitProjCoord_mem hwf j hrj hjt hy pred v⟩

private lemma splitProj_suffix_path [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    {j : Fin (n + 1)} (hrj : M.rootLayer < j) (hjt : j < M.termLayer) {y y₁ y₂ : ℕ}
    (hy : y ∈ M.nodes j) (hy₁ : y₁ ∉ M.nodes j) (hy₂ : y₂ ∉ M.nodes j)
    (pred : MDArc L K → Bool) {v w : (M.splitNode j y y₁ y₂ pred).Vertex}
    (p : Quiver.Path v w) :
    ∃ p' : Quiver.Path (splitProjVertex hwf j hrj hjt hy pred v)
        (splitProjVertex hwf j hrj hjt hy pred w),
      M.pathLabels p' = (M.splitNode j y y₁ y₂ pred).pathLabels p ∧
      p'.addWeight M.arcWeight = p.addWeight (M.splitNode j y y₁ y₂ pred).arcWeight := by
  classical
  induction p with
  | nil => exact ⟨Quiver.Path.nil, by simp, by simp⟩
  | @cons v₁ v₂ p₀ e ih =>
    obtain ⟨p₀', hlbl, hwt⟩ := ih
    let M' := M.splitNode j y y₁ y₂ pred
    let i := M'.arrowStep e; let a := M'.arrowArc e
    have ha : a ∈ M'.arcs i := M'.arrowArc_mem e
    have hsrc : (i.castSucc, a.src) = v₁.1 := M'.arrow_castSucc_src e
    have hdst : (i.succ, a.dst) = v₂.1 := M'.arrow_succ_dst e
    have hstep_arrow : ∃ e' :
        splitProjVertex hwf j hrj hjt hy pred v₁ ⟶
        splitProjVertex hwf j hrj hjt hy pred v₂,
        M.arrowLabel e' = M'.arrowLabel e ∧ M.arcWeight e' = M'.arcWeight e := by
      by_cases hin : i.1 + 1 = j.1
      · have hisucc : i.succ = j := Fin.ext hin
        have hicast : i.castSucc ≠ j := fun h ↦ by
          have hv : i.1 = j.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
          omega
        rw [splitNode_arcs_in _ _ _ _ _ _ hin] at ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
        have hbs : b.src = a.src := by rw [← hba]; split_ifs <;> rfl
        have hpv₁ : (i.castSucc, b.src) = splitProjCoord j y y₁ y₂ v₁.1 := by
          dsimp only [splitProjCoord]; split_ifs with hhit
          · exact absurd hhit.1 ((congrArg Prod.fst hsrc).symm.trans_ne hicast)
          · rw [← hsrc, hbs]
        have hpv₂ : (i.succ, b.dst) = splitProjCoord j y y₁ y₂ v₂.1 := by
          have hw1 : v₂.1.1 = j := (congrArg Prod.fst hdst).symm.trans hisucc
          have hw2 : v₂.1.2 = a.dst := (congrArg Prod.snd hdst).symm
          by_cases hby : b.dst = y
          · have had : a.dst = if pred b then y₁ else y₂ := by rw [← hba]; simp [hby]
            have hor : v₂.1.2 = y₁ ∨ v₂.1.2 = y₂ := by rw [hw2, had]; split_ifs <;> simp
            simp [splitProjCoord, hw1, hor, hisucc, hby]
          · have had : a.dst = b.dst := by rw [← hba]; simp [hby]
            have hmem : b.dst ∈ M.nodes j := hisucc ▸ hwf.dst_mem hb
            have h1 : v₂.1.2 ≠ y₁ := by rw [hw2, had]; exact fun h ↦ hy₁ (h ▸ hmem)
            have h2 : v₂.1.2 ≠ y₂ := by rw [hw2, had]; exact fun h ↦ hy₂ (h ▸ hmem)
            dsimp only [splitProjCoord]; split_ifs with hhit
            · exact absurd hhit.2 (by rintro (h | h) <;> [exact h1 h; exact h2 h])
            · rw [← hdst, had]
        refine ⟨Arrow.mk' i b hb hpv₁ hpv₂, ?_, ?_⟩
        · change b.label = a.label; rw [← hba]; split_ifs <;> rfl
        · change b.val = a.val; rw [← hba]; split_ifs <;> rfl
      · by_cases hout : i.1 = j.1
        · have hicast : i.castSucc = j := Fin.ext hout
          have hisucc : i.succ ≠ j := fun h ↦ by
            have hv : i.1 + 1 = j.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
            omega
          rw [splitNode_arcs_out _ _ _ _ _ _ hout] at ha
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at ha
          have hpv₂ : splitProjCoord j y y₁ y₂ v₂.1 = (i.succ, a.dst) := by
            dsimp only [splitProjCoord]; split_ifs with hhit
            · exact absurd hhit.1 ((congrArg Prod.fst hdst).symm.trans_ne hisucc)
            · exact hdst.symm
          have hv1 : v₁.1.1 = j := (congrArg Prod.fst hsrc).symm.trans hicast
          have hv2 : v₁.1.2 = a.src := (congrArg Prod.snd hsrc).symm
          rcases ha with (⟨haM, -⟩ | ⟨b, ⟨hbM, hby⟩, hba⟩) | ⟨b, ⟨hbM, hby⟩, hba⟩
          · have hmem : a.src ∈ M.nodes j := hicast ▸ hwf.src_mem haM
            have h1 : v₁.1.2 ≠ y₁ := by rw [hv2]; exact fun h ↦ hy₁ (h ▸ hmem)
            have h2 : v₁.1.2 ≠ y₂ := by rw [hv2]; exact fun h ↦ hy₂ (h ▸ hmem)
            exact ⟨Arrow.mk' i a haM (by
              simp only [splitProjVertex, splitProjCoord]; split_ifs with hhit
              · exact absurd hhit.2 (by rintro (h | h) <;> [exact h1 h; exact h2 h])
              · exact hsrc) hpv₂.symm, rfl, rfl⟩
          · have has : a.src = y₁ := by rw [← hba]
            have had : a.dst = b.dst := by rw [← hba]
            have hpv₁ : (i.castSucc, b.src) = splitProjCoord j y y₁ y₂ v₁.1 := by
              simp [splitProjCoord, hv1, hv2, has, hicast, hby]
            exact ⟨Arrow.mk' i b hbM hpv₁ (had ▸ hpv₂.symm),
              by change b.label = a.label; rw [← hba], by change b.val = a.val; rw [← hba]⟩
          · have has : a.src = y₂ := by rw [← hba]
            have had : a.dst = b.dst := by rw [← hba]
            have hpv₁ : (i.castSucc, b.src) = splitProjCoord j y y₁ y₂ v₁.1 := by
              simp [splitProjCoord, hv1, hv2, has, hicast, hby]
            exact ⟨Arrow.mk' i b hbM hpv₁ (had ▸ hpv₂.symm),
              by change b.label = a.label; rw [← hba], by change b.val = a.val; rw [← hba]⟩
        · have hicast : i.castSucc ≠ j := fun h ↦
            hout (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
          have hisucc : i.succ ≠ j := fun h ↦
            hin (by simpa [Fin.val_succ] using congrArg Fin.val h)
          rw [splitNode_arcs_other _ _ _ _ _ _ hin hout] at ha
          refine ⟨Arrow.mk' i a ha
            (by simp only [splitProjVertex, splitProjCoord]; split_ifs with hhit
                · exact absurd hhit.1 ((congrArg Prod.fst hsrc).symm.trans_ne hicast)
                · exact hsrc)
            (by simp only [splitProjVertex, splitProjCoord]; split_ifs with hhit
                · exact absurd hhit.1 ((congrArg Prod.fst hdst).symm.trans_ne hisucc)
                · exact hdst), rfl, rfl⟩
    obtain ⟨e', helbl, hewt⟩ := hstep_arrow
    refine ⟨p₀'.cons e', by simp only [pathLabels_cons, hlbl, helbl], ?_⟩
    simp only [Quiver.Path.addWeight_cons, hwt, hewt]; rfl

private lemma splitLift_suffix_path [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    {k j : Fin (n + 1)} (hkj : k < j) {u y y₁ y₂ : ℕ}
    (hu : u ∈ M.nodes k) (hy : y ∈ M.nodes j) (hy₁ : y₁ ∉ M.nodes j) (hy₂ : y₂ ∉ M.nodes j)
    (pred : MDArc L K → Bool) {uV : M.Vertex} (huV : uV.1 = (k, u)) {v : M.Vertex}
    (p : Quiver.Path uV v) :
    let M' := M.splitNode j y y₁ y₂ pred
    let uV' : M'.Vertex := ⟨(k, u), M'.mem_vertexFinset_of_mem_nodes (by
      rw [splitNode_nodes_eq_self _ _ _ _ _ _ hkj.ne]; exact hu)⟩
    ∃ (v' : M'.Vertex) (p' : Quiver.Path uV' v'),
      splitProjCoord j y y₁ y₂ v'.1 = v.1 ∧ (v'.1.1 = j → v'.1.2 ≠ y) ∧
      (v.1.1 ≠ j → v'.1 = v.1) ∧
      M'.pathLabels p' = M.pathLabels p ∧ p'.addWeight M'.arcWeight = p.addWeight M.arcWeight := by
  classical
  intro M' uV'
  have hrk : M.rootLayer ≤ k := by
    by_contra hlt
    have he := hwf.nodes_eq_empty_of_lt (lt_of_not_ge hlt)
    rw [he] at hu
    exact Finset.notMem_empty _ hu
  have hrj : M.rootLayer < j := hrk.trans_lt hkj
  induction p with
  | nil =>
    exact ⟨uV', Quiver.Path.nil, by simp [uV', huV, splitProjCoord, hkj.ne],
      fun hj ↦ absurd hj (by simpa [uV'] using hkj.ne), fun _ ↦ huV.symm, by simp, by simp⟩
  | @cons v₁ v₂ p₀ e ih =>
    obtain ⟨v₁', p₀', hvproj, hvnoty, hvne, hlbl, hwt⟩ := ih
    let i := M.arrowStep e; let a := M.arrowArc e
    have ha : a ∈ M.arcs i := M.arrowArc_mem e
    have hsrc : (i.castSucc, a.src) = v₁.1 := M.arrow_castSucc_src e
    have hdst : (i.succ, a.dst) = v₂.1 := M.arrow_succ_dst e
    have hv1 : v₁.1.1 = i.castSucc := (congrArg Prod.fst hsrc).symm
    have hw1 : v₂.1.1 = i.succ := (congrArg Prod.fst hdst).symm
    have step_nonTarget : ∀ {a' : MDArc L K} (ha' : a' ∈ M'.arcs i) (hisucc : i.succ ≠ j)
        (hsrc' : (i.castSucc, a'.src) = v₁'.1) (hdst' : a'.dst = a.dst)
        (hlbl' : a'.label = a.label) (hval' : a'.val = a.val),
        ∃ (v₂' : M'.Vertex) (p' : Quiver.Path uV' v₂'),
          splitProjCoord j y y₁ y₂ v₂'.1 = v₂.1 ∧ (v₂'.1.1 = j → v₂'.1.2 ≠ y) ∧
          (v₂.1.1 ≠ j → v₂'.1 = v₂.1) ∧ M'.pathLabels p' = M.pathLabels (p₀.cons e) ∧
          p'.addWeight M'.arcWeight = (p₀.cons e).addWeight M.arcWeight := by
      intro a' ha' hisucc hsrc' hdst' hlbl' hval'
      let v₂' : M'.Vertex := ⟨(i.succ, a'.dst), M'.arc_dst_mem_vertexFinset ha'⟩
      let e' : v₁' ⟶ v₂' := Arrow.mk' i a' ha' hsrc' rfl
      have hv₂'_eq : v₂'.1 = v₂.1 := by
        change (i.succ, a'.dst) = v₂.1; rw [hdst']; exact hdst
      refine ⟨v₂', p₀'.cons e', ?_, fun hj ↦ absurd hj hisucc, fun _ ↦ hv₂'_eq, ?_, ?_⟩
      · dsimp only [splitProjCoord]; split_ifs with hhit
        · rw [hv₂'_eq, ← hdst] at hhit; exact absurd hhit.1 hisucc
        · exact hv₂'_eq
      · rw [M'.pathLabels_cons, M.pathLabels_cons, hlbl, M'.arrowLabel_mk',
          M.arrowLabel_eq_arrowArc_label, hlbl']
      · rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt, M'.arcWeight_mk',
          M.arcWeight_eq_arrowVal, M.arrowVal_eq_arrowArc_val, hval']
    by_cases hin : i.1 + 1 = j.1
    · have hisucc : i.succ = j := Fin.ext hin
      have hicast : i.castSucc ≠ j := fun h ↦ by
        have hv : i.1 = j.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
        omega
      have hv₁'eq : v₁'.1 = v₁.1 := hvne (hv1.symm ▸ hicast)
      let a' : MDArc L K := if a.dst = y then { a with dst := if pred a then y₁ else y₂ } else a
      have ha' : a' ∈ M'.arcs i := by
        rw [splitNode_arcs_in _ _ _ _ _ _ hin]; exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      let v₂' : M'.Vertex := ⟨(i.succ, a'.dst), M'.arc_dst_mem_vertexFinset ha'⟩
      have hsrc' : (i.castSucc, a'.src) = v₁'.1 := by
        rw [hv₁'eq, ← hsrc]; have : a'.src = a.src := by dsimp [a']; split_ifs <;> rfl
        rw [this]
      let e' : v₁' ⟶ v₂' := Arrow.mk' i a' ha' hsrc' rfl
      refine ⟨v₂', p₀'.cons e', ?_, ?_, fun hwk ↦ absurd (hw1.trans hisucc) hwk, ?_, ?_⟩
      · change splitProjCoord j y y₁ y₂ (i.succ, a'.dst) = v₂.1
        by_cases hay : a.dst = y
        · have had : a'.dst = if pred a then y₁ else y₂ := by simp [a', hay]
          have hor : a'.dst = y₁ ∨ a'.dst = y₂ := by rw [had]; split_ifs <;> simp
          simp [splitProjCoord, hisucc, hor, ← hdst, hay]
        · have had : a'.dst = a.dst := by simp [a', hay]
          have hmem : a.dst ∈ M.nodes j := hisucc ▸ hwf.dst_mem ha
          have h1 : a'.dst ≠ y₁ := by rw [had]; exact fun h ↦ hy₁ (h ▸ hmem)
          have h2 : a'.dst ≠ y₂ := by rw [had]; exact fun h ↦ hy₂ (h ▸ hmem)
          dsimp only [splitProjCoord]; split_ifs with hhit
          · exact absurd hhit.2 (by rintro (h | h) <;> [exact h1 h; exact h2 h])
          · rw [had]; exact hdst
      · intro _; change a'.dst ≠ y; dsimp [a']; split_ifs with hay _
        · intro heq; rw [mdArc_dst_mk] at heq; exact hy₁ (heq ▸ hy)
        · intro heq; rw [mdArc_dst_mk] at heq; exact hy₂ (heq ▸ hy)
        · exact hay
      · rw [M'.pathLabels_cons, M.pathLabels_cons, hlbl, M'.arrowLabel_mk',
          M.arrowLabel_eq_arrowArc_label]
        have : a'.label = a.label := by dsimp [a']; split_ifs <;> rfl
        rw [this]
      · rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, hwt, M'.arcWeight_mk',
          M.arcWeight_eq_arrowVal, M.arrowVal_eq_arrowArc_val]
        have : a'.val = a.val := by dsimp [a']; split_ifs <;> rfl
        rw [this]
    · by_cases hout : i.1 = j.1
      · have hicast : i.castSucc = j := Fin.ext hout
        have hisucc : i.succ ≠ j := fun h ↦ by
          have hv : i.1 + 1 = j.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
          omega
        have hv'1 : v₁'.1.1 = j := by
          by_cases hhit : v₁'.1.1 = j ∧ (v₁'.1.2 = y₁ ∨ v₁'.1.2 = y₂)
          · exact hhit.1
          · simp only [splitProjCoord, hhit, ↓reduceIte] at hvproj; rw [hvproj, hv1, hicast]
        by_cases hay : a.src = y
        · have hv'12 : v₁'.1.2 = y₁ ∨ v₁'.1.2 = y₂ := by
            by_cases hhit : v₁'.1.1 = j ∧ (v₁'.1.2 = y₁ ∨ v₁'.1.2 = y₂)
            · exact hhit.2
            · simp only [splitProjCoord, hhit, ↓reduceIte] at hvproj
              exact absurd (by rw [congrArg Prod.snd hvproj, ← congrArg Prod.snd hsrc, hay])
                (hvnoty hv'1)
          rcases hv'12 with hy1_eq | hy2_eq
          · have ha' : { a with src := y₁ } ∈ M'.arcs i := by
              rw [splitNode_arcs_out _ _ _ _ _ _ hout]; exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨a, Finset.mem_filter.mpr ⟨ha, hay⟩, rfl⟩))
            exact step_nonTarget ha' hisucc
              (Prod.ext (hicast.trans hv'1.symm) hy1_eq.symm) rfl rfl rfl
          · have ha' : { a with src := y₂ } ∈ M'.arcs i := by
              rw [splitNode_arcs_out _ _ _ _ _ _ hout]; exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hay⟩, rfl⟩)
            exact step_nonTarget ha' hisucc
              (Prod.ext (hicast.trans hv'1.symm) hy2_eq.symm) rfl rfl rfl
        · have hv'eq : v₁'.1 = v₁.1 := by
            by_cases hhit : v₁'.1.1 = j ∧ (v₁'.1.2 = y₁ ∨ v₁'.1.2 = y₂)
            · simp only [splitProjCoord, hhit, and_self, ↓reduceIte] at hvproj
              exact absurd ((congrArg Prod.snd hsrc).trans (congrArg Prod.snd hvproj).symm) hay
            · simpa [splitProjCoord, hhit] using hvproj
          have ha' : a ∈ M'.arcs i := by
            rw [splitNode_arcs_out _ _ _ _ _ _ hout]; exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hay⟩))
          exact step_nonTarget ha' hisucc (hv'eq.symm ▸ hsrc) rfl rfl rfl
      · have hicast : i.castSucc ≠ j := fun h ↦
          hout (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
        have hisucc : i.succ ≠ j := fun h ↦
          hin (by simpa [Fin.val_succ] using congrArg Fin.val h)
        have ha' : a ∈ M'.arcs i := by rw [splitNode_arcs_other _ _ _ _ _ _ hin hout]; exact ha
        exact step_nonTarget ha' hisucc ((hvne (hv1.symm ▸ hicast)).symm ▸ hsrc) rfl rfl rfl

private lemma pathLabels_cast_eq {M : MDD n L K} {u₁ u₂ v₁ v₂ : M.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Quiver.Path u₁ v₁) :
    M.pathLabels (p.cast hu hv) = M.pathLabels p := by
  subst hu; subst hv; rfl

private lemma addWeight_cast_eq [AddMonoid K] {M : MDD n L K} {u₁ u₂ v₁ v₂ : M.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Quiver.Path u₁ v₁) :
    (p.cast hu hv).addWeight M.arcWeight = p.addWeight M.arcWeight := by
  subst hu; subst hv; rfl

private lemma peeledSubdiagram_splitNode_exists_path [AddCommMonoid K] {M : MDD n L K}
    (hwf : M.IsWellFormed) {k j : Fin (n + 1)} (hkj : k < j) (hjt : j < M.termLayer)
    {u y y₁ y₂ : ℕ} (hu : u ∈ M.nodes k) (hy : y ∈ M.nodes j) (hy₁ : y₁ ∉ M.nodes j)
    (hy₂ : y₂ ∉ M.nodes j) (pred : MDArc L K → Bool) (xs : List L) (w : K) :
    (∃ p' : Quiver.Path ((M.splitNode j y y₁ y₂ pred).peeledSubdiagram k u).rootNode
        ((M.splitNode j y y₁ y₂ pred).peeledSubdiagram k u).termNode,
        ((M.splitNode j y y₁ y₂ pred).peeledSubdiagram k u).pathLabels p' = xs ∧
        p'.addWeight ((M.splitNode j y y₁ y₂ pred).peeledSubdiagram k u).arcWeight = w) ↔
      (∃ p : Quiver.Path (M.peeledSubdiagram k u).rootNode (M.peeledSubdiagram k u).termNode,
        (M.peeledSubdiagram k u).pathLabels p = xs ∧
        p.addWeight (M.peeledSubdiagram k u).arcWeight = w) := by
  set M' := M.splitNode j y y₁ y₂ pred
  have hrk : M.rootLayer ≤ k := by
    by_contra hlt; have he := hwf.nodes_eq_empty_of_lt (lt_of_not_ge hlt)
    rw [he] at hu; exact Finset.notMem_empty _ hu
  have hrj : M.rootLayer < j := hrk.trans_lt hkj
  have hwf' := splitNode_isWellFormed hwf j hrj hjt y y₁ y₂ pred
  let uV : M.Vertex := ⟨(k, u), M.mem_vertexFinset_of_mem_nodes hu⟩
  let uV' : M'.Vertex := ⟨(k, u), M'.mem_vertexFinset_of_mem_nodes (by
    rw [splitNode_nodes_eq_self _ _ _ _ _ _ hkj.ne]; exact hu)⟩
  constructor
  · rintro ⟨pSub', hp_lbl, hp_wt⟩
    obtain ⟨p', hp'_lbl, -, hp'_wt⟩ := exists_transferPath pSub' uV' M'.termNode rfl rfl
      ((M'.peeledSubdiagram k u).pathArcsMem_of_subset (M'.peeledSubdiagram_arcs_subset k u) pSub')
    obtain ⟨p₀, hp₀_lbl, hp₀_wt⟩ := splitProj_suffix_path hwf hrj hjt hy hy₁ hy₂ pred p'
    have hu_eq : splitProjVertex hwf j hrj hjt hy pred uV' = uV :=
      Subtype.ext (by simp [splitProjVertex, uV', uV, splitProjCoord, hkj.ne])
    have ht_eq : splitProjVertex hwf j hrj hjt hy pred M'.termNode = M.termNode :=
      Subtype.ext (by simp [splitProjVertex, M', splitNode_termLayer, splitProjCoord, hjt.ne'])
    let p := p₀.cast hu_eq ht_eq
    have hp_arcs := hwf.pathArcsMem_peeledSubdiagram (k := k) (u := u) rfl
      (le_refl M.termLayer) p
    obtain ⟨pSub, hpSub_lbl, -, hpSub_wt⟩ := exists_transferPath p
      (M.peeledSubdiagram k u).rootNode (M.peeledSubdiagram k u).termNode rfl rfl hp_arcs
    refine ⟨pSub, ?_, ?_⟩
    · dsimp only [p] at hpSub_lbl
      rw [hpSub_lbl, pathLabels_cast_eq, hp₀_lbl, hp'_lbl, hp_lbl]
    · dsimp only [p] at hpSub_wt
      rw [hpSub_wt, addWeight_cast_eq, hp₀_wt, hp'_wt, hp_wt]
  · rintro ⟨pSub, hp_lbl, hp_wt⟩
    obtain ⟨p, hp_lbl', -, hp_wt'⟩ := exists_transferPath pSub uV M.termNode rfl rfl
      ((M.peeledSubdiagram k u).pathArcsMem_of_subset (M.peeledSubdiagram_arcs_subset k u) pSub)
    obtain ⟨v', (p' : Quiver.Path uV' v'), -, -, hvne, hp'_lbl, hp'_wt⟩ :=
      splitLift_suffix_path hwf hkj hu hy hy₁ hy₂ pred (uV := uV) rfl p
    have hv'_term : v' = M'.termNode := Subtype.ext (hvne hjt.ne')
    let p'' := p'.cast rfl hv'_term
    have hp''_arcs := hwf'.pathArcsMem_peeledSubdiagram (k := k) (u := u) rfl
      (le_refl M.termLayer) p''
    obtain ⟨pSub', hpSub'_lbl, -, hpSub'_wt⟩ := exists_transferPath p''
      (M'.peeledSubdiagram k u).rootNode (M'.peeledSubdiagram k u).termNode rfl rfl hp''_arcs
    refine ⟨pSub', ?_, ?_⟩
    · dsimp only [p''] at hpSub'_lbl
      rw [hpSub'_lbl, pathLabels_cast_eq (M := M'), hp'_lbl, hp_lbl', hp_lbl]
    · dsimp only [p''] at hpSub'_wt
      rw [hpSub'_wt, addWeight_cast_eq (M := M'), hp'_wt, hp_wt', hp_wt]

/-- **Static Split-Order Solution Invariance**: splitting any node `y` at a later layer `j > k`
preserves `(M.peeledSubdiagram k u).Sol` identically. -/
theorem peeledSubdiagram_splitNode_sol [AddCommMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed)
    {k j : Fin (n + 1)} (hkj : k < j) (hjt : j < M.termLayer) {u y y₁ y₂ : ℕ}
    (hu : u ∈ M.nodes k) (hy : y ∈ M.nodes j) (hy₁ : y₁ ∉ M.nodes j) (hy₂ : y₂ ∉ M.nodes j)
    (pred : MDArc L K → Bool) :
    ((M.splitNode j y y₁ y₂ pred).peeledSubdiagram k u).Sol = (M.peeledSubdiagram k u).Sol := by
  ext xs
  simp only [mem_sol_iff]
  constructor
  · rintro ⟨p', hp'⟩
    exact ((peeledSubdiagram_splitNode_exists_path hwf hkj hjt hu hy hy₁ hy₂ pred xs
      (p'.addWeight _)).mp ⟨p', hp', rfl⟩).imp fun _ h ↦ h.1
  · rintro ⟨p, hp⟩
    exact ((peeledSubdiagram_splitNode_exists_path hwf hkj hjt hu hy hy₁ hy₂ pred xs
      (p.addWeight _)).mpr ⟨p, hp, rfl⟩).imp fun _ h ↦ h.1

private lemma shortestValue_eq_of_path_weight_iff [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (D₁ D₂ : MDD n L K)
    (h12 : ∀ p₁ : Quiver.Path D₁.rootNode D₁.termNode,
      ∃ p₂ : Quiver.Path D₂.rootNode D₂.termNode,
        p₂.addWeight D₂.arcWeight = p₁.addWeight D₁.arcWeight)
    (h21 : ∀ p₂ : Quiver.Path D₂.rootNode D₂.termNode,
      ∃ p₁ : Quiver.Path D₁.rootNode D₁.termNode,
        p₁.addWeight D₁.arcWeight = p₂.addWeight D₂.arcWeight) :
    D₁.shortestValue = D₂.shortestValue := by
  refine le_antisymm ?_ ?_
  · by_cases hempty : IsEmpty (Quiver.Path D₂.rootNode D₂.termNode)
    · have hemp₁ : IsEmpty (Quiver.Path D₁.rootNode D₁.termNode) :=
        ⟨fun p₁ ↦ let ⟨p₂, _⟩ := h12 p₁; hempty.false p₂⟩
      rw [D₁.shortestValue_eq_top_iff.mpr hemp₁, D₂.shortestValue_eq_top_iff.mpr hempty]
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨p₂, hp₂⟩ := D₂.exists_path_addWeight_eq_shortestValue hempty
      obtain ⟨p₁, hwt⟩ := h21 p₂
      calc D₁.shortestValue
          ≤ ((p₁.addWeight D₁.arcWeight : K) : WithTop K) := D₁.shortestValue_le_pathWeight p₁
        _ = ((p₂.addWeight D₂.arcWeight : K) : WithTop K) := by rw [hwt]
        _ = D₂.shortestValue := hp₂
  · by_cases hempty : IsEmpty (Quiver.Path D₁.rootNode D₁.termNode)
    · have hemp₂ : IsEmpty (Quiver.Path D₂.rootNode D₂.termNode) :=
        ⟨fun p₂ ↦ let ⟨p₁, _⟩ := h21 p₂; hempty.false p₁⟩
      rw [D₂.shortestValue_eq_top_iff.mpr hemp₂, D₁.shortestValue_eq_top_iff.mpr hempty]
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨p₁, hp₁⟩ := D₁.exists_path_addWeight_eq_shortestValue hempty
      obtain ⟨p₂, hwt⟩ := h12 p₁
      calc D₂.shortestValue
          ≤ ((p₂.addWeight D₂.arcWeight : K) : WithTop K) := D₂.shortestValue_le_pathWeight p₂
        _ = ((p₁.addWeight D₁.arcWeight : K) : WithTop K) := by rw [hwt]
        _ = D₁.shortestValue := hp₁

/-- **Static Split-Order Bound Invariance**: splitting any node `y` at a later layer `j > k`
preserves `(M.peeledSubdiagram k u).shortestValue` identically. -/
theorem peeledSubdiagram_splitNode_shortestValue [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {M : MDD n L K} (hwf : M.IsWellFormed) {k j : Fin (n + 1)}
    (hkj : k < j) (hjt : j < M.termLayer) {u y y₁ y₂ : ℕ} (hu : u ∈ M.nodes k)
    (hy : y ∈ M.nodes j) (hy₁ : y₁ ∉ M.nodes j) (hy₂ : y₂ ∉ M.nodes j)
    (pred : MDArc L K → Bool) :
    ((M.splitNode j y y₁ y₂ pred).peeledSubdiagram k u).shortestValue =
      (M.peeledSubdiagram k u).shortestValue :=
  shortestValue_eq_of_path_weight_iff _ _
    (fun p' ↦ let ⟨p, _, hwt⟩ := (peeledSubdiagram_splitNode_exists_path hwf hkj hjt hu hy hy₁ hy₂
      pred _ _).mp ⟨p', rfl, rfl⟩; ⟨p, hwt⟩)
    (fun p ↦ let ⟨p', _, hwt⟩ := (peeledSubdiagram_splitNode_exists_path hwf hkj hjt hu hy hy₁ hy₂
      pred _ _).mpr ⟨p, rfl, rfl⟩; ⟨p', hwt⟩)

/-- If `uV` dominates `v` (every root-to-`v` walk visits `uV`), every label in `M.allDown uV`
already lies in `M.allDown v`. -/
theorem peeledSubdiagram_mem_allDown_of_exact {M : MDD n L K} {uV v : M.Vertex}
    (hdom : ∀ p : Quiver.Path M.rootNode v, uV ∈ p.vertices) {φ : L} (hφ : φ ∈ M.allDown uV) :
    φ ∈ M.allDown v := fun p ↦ by
  obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices (hdom p)
  rw [M.pathLabels_comp, List.mem_append]
  exact Or.inl (hφ p₁)

/-- For a reachable sequencing-exact vertex `uV = (k, u)` dominating `v` (`v.1.1 ≤ M.termLayer`),
`someDown` at `v` matches `(M.peeledSubdiagram k u).someDown` on every label `φ ∉ M.allDown uV`. -/
theorem peeledSubdiagram_someDown_iff {M : MDD n L K} (hwf : M.IsWellFormed) {k : Fin (n + 1)}
    {u : ℕ} {uV v : M.Vertex} (huV : uV.1 = (k, u)) (hex : M.IsSeqExactNode uV)
    (hv_le : v.1.1 ≤ M.termLayer) (vP : (M.peeledSubdiagram k u).Vertex) (hvP : vP.1 = v.1)
    (hdom : ∀ p : Quiver.Path M.rootNode v, uV ∈ p.vertices)
    (hreach : Nonempty (Quiver.Path M.rootNode uV)) {φ : L} (hnot : φ ∉ M.allDown uV) :
    φ ∈ M.someDown v ↔ φ ∈ (M.peeledSubdiagram k u).someDown vP := by
  have heq_u : M.someDown uV = M.allDown uV := ((M.isSeqExactNode_iff uV).mp hex).1
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices (hdom p)
    rw [M.pathLabels_comp, List.mem_append] at hp
    have hp₂ : φ ∈ M.pathLabels p₂ :=
      hp.resolve_left fun h1 ↦ hnot (heq_u ▸ ⟨p₁, h1⟩)
    obtain ⟨pSub, hlbl, -⟩ := exists_transferPath p₂ (M.peeledSubdiagram k u).rootNode vP
      (by simp [huV]) hvP.symm (hwf.pathArcsMem_peeledSubdiagram huV hv_le p₂)
    exact ⟨pSub, hlbl ▸ hp₂⟩
  · rintro ⟨pSub, hpSub⟩
    rcases hreach with ⟨p₁⟩
    obtain ⟨p₂, hlbl, -⟩ := exists_transferPath pSub uV v huV.symm hvP
      ((M.peeledSubdiagram k u).pathArcsMem_of_subset (M.peeledSubdiagram_arcs_subset k u) pSub)
    exact ⟨p₁.comp p₂, by rw [M.pathLabels_comp, List.mem_append]; exact Or.inr (hlbl ▸ hpSub)⟩

/-- For a reachable sequencing-exact vertex `uV = (k, u)` dominating `v` (`v.1.1 ≤ M.termLayer`),
`allDown` at `v` matches `(M.peeledSubdiagram k u).allDown` on every label `φ ∉ M.allDown uV`. -/
theorem peeledSubdiagram_allDown_iff {M : MDD n L K} (hwf : M.IsWellFormed) {k : Fin (n + 1)}
    {u : ℕ} {uV v : M.Vertex} (huV : uV.1 = (k, u)) (hex : M.IsSeqExactNode uV)
    (hv_le : v.1.1 ≤ M.termLayer) (vP : (M.peeledSubdiagram k u).Vertex) (hvP : vP.1 = v.1)
    (hdom : ∀ p : Quiver.Path M.rootNode v, uV ∈ p.vertices)
    (hreach : Nonempty (Quiver.Path M.rootNode uV)) {φ : L} (hnot : φ ∉ M.allDown uV) :
    φ ∈ M.allDown v ↔ φ ∈ (M.peeledSubdiagram k u).allDown vP := by
  have heq_u : M.someDown uV = M.allDown uV := ((M.isSeqExactNode_iff uV).mp hex).1
  constructor
  · intro hall pSub
    rcases hreach with ⟨p₁⟩
    obtain ⟨p₂, hlbl, -⟩ := exists_transferPath pSub uV v huV.symm hvP
      ((M.peeledSubdiagram k u).pathArcsMem_of_subset (M.peeledSubdiagram_arcs_subset k u) pSub)
    have hp := hall (p₁.comp p₂)
    rw [M.pathLabels_comp, List.mem_append] at hp
    exact hlbl ▸ hp.resolve_left fun h1 ↦ hnot (heq_u ▸ ⟨p₁, h1⟩)
  · intro hall p
    obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices (hdom p)
    obtain ⟨pSub, hlbl, -⟩ := exists_transferPath p₂ (M.peeledSubdiagram k u).rootNode vP
      (by simp [huV]) hvP.symm (hwf.pathArcsMem_peeledSubdiagram huV hv_le p₂)
    rw [M.pathLabels_comp, List.mem_append]
    exact Or.inr (hlbl ▸ hall pSub)

/-- Under dominance by a reachable sequencing-exact vertex `(k, u)`, separation candidates at
downstream layer `j ≤ M.termLayer` coincide between `M` and `M.peeledSubdiagram k u` on every
label `φ ∉ M.allDown uV`. -/
theorem peeledSubdiagram_selectSplitNodes_iff {M : MDD n L K} (hwf : M.IsWellFormed)
    {k j : Fin (n + 1)} (hjt : j ≤ M.termLayer) {u : ℕ} {uV v : M.Vertex} (huV : uV.1 = (k, u))
    (hex : M.IsSeqExactNode uV) (vP : (M.peeledSubdiagram k u).Vertex) (hvP : vP.1 = v.1)
    (hvj : v.1.1 = j) (hv_mem : v.1.2 ∈ (M.peeledSubdiagram k u).nodes j)
    (hdom : ∀ p : Quiver.Path M.rootNode v, uV ∈ p.vertices)
    (hreach : Nonempty (Quiver.Path M.rootNode uV)) {φ : L} (hnot : φ ∉ M.allDown uV)
    (hu_mem : u ∈ M.nodes k) :
    v ∈ M.selectSplitNodes j φ ↔ vP ∈ (M.peeledSubdiagram k u).selectSplitNodes j φ := by
  have hv_le : v.1.1 ≤ M.termLayer := hvj ▸ hjt
  have hv_in_M : v.1.2 ∈ M.nodes j := by
    have := M.peeledNodes_subset_nodes hwf hu_mem j; exact this (by simpa using hv_mem)
  simp only [mem_selectSplitNodes_iff, Set.mem_sdiff]
  rw [peeledSubdiagram_someDown_iff hwf huV hex hv_le vP hvP hdom hreach hnot,
    peeledSubdiagram_allDown_iff hwf huV hex hv_le vP hvP hdom hreach hnot]
  exact ⟨fun h ↦ ⟨hvP ▸ h.1, hvP ▸ hv_mem, h.2.2⟩, fun h ↦ ⟨hvj, hv_in_M, h.2.2⟩⟩

/-- **Static Split-Order `assignSplitPred` Equivalence (Sec. 3)**: on any arc entering layer
`j > k` from a vertex dominated by a reachable sequencing-exact node `uV = (k, u)`,
`assignSplitPred` in `M` and in `M.peeledSubdiagram k u` agree on every label `φ ∉ M.allDown uV`. -/
theorem peeledSubdiagram_assignSplitPred_eq {M : MDD n L K} (hwf : M.IsWellFormed)
    {k j : Fin (n + 1)} (_hkj : k < j) (hjt : j ≤ M.termLayer) {u : ℕ} {uV : M.Vertex}
    (huV : uV.1 = (k, u)) (hex : M.IsSeqExactNode uV)
    (hreach : Nonempty (Quiver.Path M.rootNode uV)) {i : Fin n} (hin : i.1 + 1 = j.1)
    {b : MDArc L K} (hb : b ∈ (M.peeledSubdiagram k u).arcs i)
    (hdom : ∀ p : Quiver.Path M.rootNode ⟨(i.castSucc, b.src),
      M.arc_src_mem_vertexFinset (M.peeledSubdiagram_arcs_subset k u i hb)⟩, uV ∈ p.vertices)
    {φ : L} (hnot : φ ∉ M.allDown uV) :
    M.assignSplitPred j φ b = (M.peeledSubdiagram k u).assignSplitPred j φ b := by
  have hbM : b ∈ M.arcs i := M.peeledSubdiagram_arcs_subset k u i hb
  let vM : M.Vertex := ⟨(i.castSucc, b.src), M.arc_src_mem_vertexFinset hbM⟩
  let vP : (M.peeledSubdiagram k u).Vertex :=
    ⟨(i.castSucc, b.src), (M.peeledSubdiagram k u).arc_src_mem_vertexFinset hb⟩
  have hv_le : vM.1.1 ≤ M.termLayer := by
    change i.castSucc ≤ M.termLayer; exact (Fin.castSucc_lt_succ (i := i)).le.trans (by
      have : i.succ = j := Fin.ext hin; rw [this]; exact hjt)
  apply Bool.eq_iff_iff.mpr
  rw [M.assignSplitPred_eq_true_iff hin hbM,
    (M.peeledSubdiagram k u).assignSplitPred_eq_true_iff hin hb]
  exact or_congr_right
    (peeledSubdiagram_allDown_iff hwf huV hex hv_le vP rfl hdom hreach hnot)

end StaticSplitOrder

end MDD


/-! ### Concrete `[Nontrivial]` Separation-Refinement Witness (`n = 3`) -/

section RefinementWitnesses

/-- Result of running Algorithm 1 (`refineBySeparation`) on `sampleRelaxedMDD` with width cap
`w_m = 2`, ordering `[0, 1, 2]`, and `MDD.dupLabelArcFilter`. -/
noncomputable def sampleRefinedBySepMDD : MDD 3 ℕ ℤ :=
  sampleRelaxedMDD.refineBySeparation 2 [0, 1, 2] MDD.dupLabelArcFilter

private lemma sampleFeasible_injective : ∀ x ∈ sampleFeasible, Function.Injective x := by
  rintro x (rfl | rfl) a b hab <;> fin_cases a <;> fin_cases b <;> simp_all

/-- **Concrete `[Nontrivial]` Separation-Loop Witness (`n = 3, w_m = 2`)**: running
`refineBySeparation` with `assignSplitPred` and `dupLabelArcFilter` on `sampleRelaxedMDD` yields a
full relaxed MDD of width `≤ 2` whose `shortestValue` lies between `sampleRelaxedMDD.shortestValue`
and the exact optimum `5`. -/
theorem exists_nontrivial_refineBySeparation_witness :
    Nontrivial (Fin 3) ∧
      sampleRefinedBySepMDD.IsFull ∧
      sampleRefinedBySepMDD.IsRelaxed sampleFeasible sampleObj ∧
      sampleRefinedBySepMDD.width ≤ 2 ∧
      sampleRelaxedMDD.shortestValue ≤ sampleRefinedBySepMDD.shortestValue ∧
      sampleRefinedBySepMDD.shortestValue ≤ ((5 : ℤ) : WithTop ℤ) := by
  have hFull := MDD.refineBySeparation_isFull sampleRelaxedMDD_isFull 2 [0, 1, 2]
    MDD.dupLabelArcFilter
  have hRel := MDD.refineBySeparation_dupLabel_isRelaxed sampleFeasible_injective
    sampleRelaxedMDD_isRelaxed 2 [0, 1, 2]
  have hw := MDD.refineBySeparation_width_le (M := sampleRelaxedMDD) (w_m := 2)
    (by rw [sampleRelaxedMDD_width]; decide) [0, 1, 2] MDD.dupLabelArcFilter
  have hmono := MDD.refineBySeparation_shortestValue_le sampleRelaxedMDD_isFull 2 [0, 1, 2]
    MDD.dupLabelArcFilter
  have hle5 : sampleRefinedBySepMDD.shortestValue ≤ ((5 : ℤ) : WithTop ℤ) := by
    have h := hRel.shortestValue_le_probOptVal_of_finite sampleFeasible_finite
    rw [sampleProbOptVal] at h; exact h
  exact ⟨inferInstance, hFull, hRel, hw, hmono, hle5⟩

end RefinementWitnesses

end Optimization.DecisionDiagram
