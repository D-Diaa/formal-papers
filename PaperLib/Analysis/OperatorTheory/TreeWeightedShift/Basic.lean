module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Weighted Shifts on Rooted Directed Trees: Generations, Norms, Adjoints, and Cauchy Duals

Foundational Jabłoński–Jung–Stochel theory of bounded weighted shifts on `lp (fun _ : V ↦ ℂ) 2`:
Hilbert-space left-invertibility criteria (`ContinuousLinearMap.HasLeftInverse`); rooted directed
trees (`PaperLib.Digraph.IsRootedDirectedTree`), outward geodesic orientation, unique parents,
leaflessness, out-local finiteness, iterated children, depths, generations, and
`PaperLib.Digraph.branchingIndex`; bounded weighted shifts (`PaperLib.Digraph.weightedShift`),
closed-graph boundedness, operator norms, moment recursion, adjoints, isometry and
left-invertibility criteria, and `PaperLib.Digraph.cauchyDualShift`; and canonical ray
(`PaperLib.Digraph.natRayDigraph`) and binary tree (`PaperLib.Digraph.binaryTreeDigraph`)
witnesses.

## Main declarations

- `PaperLib.ContinuousLinearMap.hasLeftInverse_iff_isUnit_adjoint_comp_self`,
  `PaperLib.ContinuousLinearMap.hasLeftInverse_iff_exists_lower_bound`,
  `PaperLib.Digraph.IsRootedDirectedTree`,
  `PaperLib.Digraph.isRootedDirectedTree_iff_forall_reflTransGen`,
  `PaperLib.Digraph.treeParent`, `PaperLib.Digraph.iteratedChildren`,
  `PaperLib.Digraph.treeGeneration`, `PaperLib.Digraph.branchingIndex`
- `PaperLib.Digraph.IsBoundedShiftWeight`, `PaperLib.Digraph.weightedShift`,
  `PaperLib.Digraph.opNorm_weightedShift`,
  `PaperLib.Digraph.norm_weightedShift_pow_succ_single_sq`,
  `PaperLib.Digraph.adjoint_pow_weightedShift_pow_single`,
  `PaperLib.Digraph.cauchyDualShift`,
  `PaperLib.Digraph.cauchyDualShift_eq_comp_ringInverse`,
  `PaperLib.Digraph.natRayDigraph`, `PaperLib.Digraph.binaryTreeDigraph`

## References

- Z. J. Jabłoński, I. B. Jung, and J. Stochel, *Weighted Shifts on Directed Trees*, Mem. Amer.
  Math. Soc. **216** (2012), no. 1017, doi:10.1090/s0065-9266-2011-00644-1.
- S. Shimorin, *Wold-type decompositions and wandering subspaces for operators close to isometries*,
  J. Reine Angew. Math. **531** (2001), 147–189, doi:10.1515/crll.2001.013.
- S. Chavan and S. Trivedi, *An analytic model for left-invertible weighted shifts on directed
  trees*, J. London Math. Soc. **94** (2016), 253–279, doi:10.1112/jlms/jdw029.
-/

public section
open Function Relation Filter
open scoped NNReal ENNReal ComplexConjugate Topology InnerProductSpace

namespace PaperLib.ContinuousLinearMap
open _root_.ContinuousLinearMap
/-- Operator-composition characterization of `ContinuousLinearMap.HasLeftInverse`. -/
theorem hasLeftInverse_iff_exists_comp_eq_id {R E F : Type*} [Semiring R]
    [TopologicalSpace E] [AddCommMonoid E] [Module R E]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {T : E →L[R] F} :
    T.HasLeftInverse ↔ ∃ L : F →L[R] E, L.comp T = .id R E :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨L, ext hL⟩, fun ⟨L, hL⟩ ↦ ⟨L, fun x ↦ DFunLike.congr_fun hL x⟩⟩
section Normed
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Every continuous linear map with a continuous left inverse is bounded below by `c > 0`. -/
theorem HasLeftInverse.exists_lower_bound {T : E →L[𝕜] F} (h : T.HasLeftInverse) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨L, hL⟩ := hasLeftInverse_iff_exists_comp_eq_id.mp h
  have hpos : 0 < max ‖L‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(max ‖L‖ 1)⁻¹, inv_pos.mpr hpos, fun x ↦ (inv_mul_le_iff₀ hpos).mpr ?_⟩
  calc ‖x‖ = ‖L (T x)‖ := by
        rw [← _root_.ContinuousLinearMap.comp_apply, hL, _root_.ContinuousLinearMap.id_apply]
    _ ≤ ‖L‖ * ‖T x‖ := L.le_opNorm (T x)
    _ ≤ max ‖L‖ 1 * ‖T x‖ := by gcongr; exact le_max_left _ _
end Normed
section Hilbert
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
private lemma isUnit_adjoint_comp_self_of_lower_bound {T : E →L[𝕜] F} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : E, c * ‖x‖ ≤ ‖T x‖) : IsUnit (T.adjoint.comp T) := by
  have hc2 : (0 : ℝ≥0) < ⟨c ^ 2, sq_nonneg c⟩ := by exact_mod_cast sq_pos_of_pos hc
  refine isUnit_of_forall_le_norm_inner_map (T.adjoint.comp T) hc2 fun x ↦ ?_
  rw [_root_.ContinuousLinearMap.comp_apply, adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    norm_pow, RCLike.norm_ofReal, abs_norm]
  calc ‖x‖ ^ 2 * (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = (c * ‖x‖) ^ 2 := by push_cast; ring
    _ ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg x)) (hbound x) 2

/-- On complete inner product spaces, `T` has a continuous left inverse iff `T.adjoint.comp T` is a
unit. -/
theorem hasLeftInverse_iff_isUnit_adjoint_comp_self {T : E →L[𝕜] F} :
    T.HasLeftInverse ↔ IsUnit (T.adjoint.comp T) := by
  refine ⟨fun h ↦ ?_, fun hunit ↦ hasLeftInverse_iff_exists_comp_eq_id.mpr
    ⟨(↑(hunit.unit⁻¹) : E →L[𝕜] E).comp T.adjoint, ?_⟩⟩
  · obtain ⟨c, hc, hbound⟩ := HasLeftInverse.exists_lower_bound h
    exact isUnit_adjoint_comp_self_of_lower_bound hc hbound
  · change (↑(hunit.unit⁻¹) : E →L[𝕜] E) * (T.adjoint.comp T) = 1; exact hunit.val_inv_mul

/-- On complete inner product spaces, `T` has a continuous left inverse iff `T` is uniformly bounded
below. -/
theorem hasLeftInverse_iff_exists_lower_bound {T : E →L[𝕜] F} :
    T.HasLeftInverse ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x‖ :=
  ⟨HasLeftInverse.exists_lower_bound, fun ⟨_, hc, hbound⟩ ↦
    hasLeftInverse_iff_isUnit_adjoint_comp_self.mpr
      (isUnit_adjoint_comp_self_of_lower_bound hc hbound)⟩

/-- The Gram operator `T.adjoint.comp T` of a left-invertible Hilbert-space operator is a unit. -/
theorem HasLeftInverse.isUnit_adjoint_comp_self {T : E →L[𝕜] F} (h : T.HasLeftInverse) :
    IsUnit (T.adjoint.comp T) := hasLeftInverse_iff_isUnit_adjoint_comp_self.mp h
end Hilbert
end PaperLib.ContinuousLinearMap
namespace PaperLib.Digraph
open _root_.Digraph
section RootedDirectedTrees
variable {V : Type*}
/-- The `n`-fold iterated child set `\mathrm{Chi}^{\langle n \rangle}(v)` of `v` in `D`. -/
def iteratedChildren (D : Digraph V) : ℕ → V → Set V
  | 0, v => {v}
  | n + 1, v => ⋃ u ∈ iteratedChildren D n v, D.outNeighborSet u
section DefsExplicit
variable (D : Digraph V)
/-- `(D, r)` is a rooted directed tree if `D` is a rooted tree and `r` is a source of `D`. -/
def IsRootedDirectedTree (r : V) : Prop := D.IsRootedTree ∧ D.IsSource r

lemma isRootedDirectedTree_def (r : V) :
    IsRootedDirectedTree D r = (D.IsRootedTree ∧ D.IsSource r) := by rfl

/-- A digraph is leafless if no vertex is a sink (every vertex has at least one outgoing arc). -/
def IsLeafless : Prop := ∀ v : V, ¬ D.IsSink v

lemma isLeafless_def : IsLeafless D = ∀ v : V, ¬ D.IsSink v := by rfl

@[simp, grind =] theorem iteratedChildren_zero (v : V) : iteratedChildren D 0 v = {v} := by rfl

@[simp, grind =] theorem iteratedChildren_succ (n : ℕ) (v : V) :
    iteratedChildren D (n + 1) v = ⋃ u ∈ iteratedChildren D n v, D.outNeighborSet u := by rfl

/-- Single-step iterated children coincide with `D.outNeighborSet v`. -/
theorem iteratedChildren_one (v : V) : iteratedChildren D 1 v = D.outNeighborSet v := by simp

/-- Semigroup law for iterated child sets `(m + n)`. -/
theorem iteratedChildren_add (m n : ℕ) (v : V) :
    iteratedChildren D (m + n) v = ⋃ u ∈ iteratedChildren D m v, iteratedChildren D n u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, iteratedChildren_succ, ih]; ext w
    simp only [Set.mem_iUnion, iteratedChildren_succ]
    exact ⟨fun ⟨x, ⟨u, hu, hx⟩, hw⟩ ↦ ⟨u, hu, x, hx, hw⟩,
      fun ⟨u, hu, x, hx, hw⟩ ↦ ⟨x, ⟨u, hu, hx⟩, hw⟩⟩

/-- Geodesic depth of a vertex `v` relative to `r` in `D.toSimpleGraphInclusive`. -/
noncomputable def treeDepth (r v : V) : ℕ := D.toSimpleGraphInclusive.vertexLength r v

lemma treeDepth_def (r v : V) : treeDepth D r v = D.toSimpleGraphInclusive.vertexLength r v := by
  rfl

@[simp, grind =] theorem treeDepth_root (r : V) : treeDepth D r r = 0 :=
  SimpleGraph.vertexLength_self _ r

/-- The `n`-th generation `\mathcal{G}_n = \{v \in V \mid d_v = n\}` of `D` relative to `r`. -/
def treeGeneration (r : V) (n : ℕ) : Set V := {v : V | treeDepth D r v = n}

lemma treeGeneration_def (r : V) (n : ℕ) :
    treeGeneration D r n = {v : V | treeDepth D r v = n} := by rfl

/-- Distinct generations of `D` are disjoint. -/
theorem pairwise_disjoint_treeGeneration (r : V) :
    Pairwise fun m n : ℕ ↦ Disjoint (treeGeneration D r m) (treeGeneration D r n) :=
  fun _ _ hmn ↦ Set.disjoint_left.mpr fun _ hvm hvn ↦ hmn (hvm.symm.trans hvn)

/-- The set `V_\prec` of branching vertices (vertices with at least two distinct out-neighbors). -/
def branchingVertices : Set V := {v : V | (D.outNeighborSet v).Nontrivial}

lemma branchingVertices_def : branchingVertices D = {v : V | (D.outNeighborSet v).Nontrivial} := by
  rfl

/-- The branching index `k_{\mathcal{T}} \in \mathbb{N} \cup \{\infty\}` of `(D, r)`. -/
noncomputable def branchingIndex (r : V) : ℕ∞ :=
  sSup ((fun v ↦ ((treeDepth D r v + 1 : ℕ) : ℕ∞)) '' branchingVertices D)

lemma branchingIndex_def (r : V) : branchingIndex D r =
    sSup ((fun v ↦ ((treeDepth D r v + 1 : ℕ) : ℕ∞)) '' branchingVertices D) := by rfl
end DefsExplicit
section DefsImplicit
variable {D : Digraph V}
@[grind =] theorem isRootedDirectedTree_iff {r : V} :
    IsRootedDirectedTree D r ↔ D.IsRootedTree ∧ D.IsSource r := .rfl

@[grind =] theorem isLeafless_iff : IsLeafless D ↔ ∀ v : V, ¬ D.IsSink v := .rfl

@[grind =] theorem isLeafless_iff_outNeighborSet_nonempty :
    IsLeafless D ↔ ∀ v : V, (D.outNeighborSet v).Nonempty := by
  simp_rw [isLeafless_iff, isSink_iff_outNeighborSet_eq_empty, Set.nonempty_iff_ne_empty]

@[simp, grind =] theorem mem_treeGeneration_iff {r v : V} {n : ℕ} :
    v ∈ treeGeneration D r n ↔ treeDepth D r v = n := .rfl

@[simp, grind =] theorem mem_branchingVertices_iff {v : V} :
    v ∈ branchingVertices D ↔ (D.outNeighborSet v).Nontrivial := .rfl

/-- If `v ∈ branchingVertices D`, then `treeDepth D r v + 1 ≤ branchingIndex D r`. -/
theorem le_branchingIndex_of_mem_branchingVertices {r v : V} (hv : v ∈ branchingVertices D) :
    ((treeDepth D r v + 1 : ℕ) : ℕ∞) ≤ branchingIndex D r := le_sSup ⟨v, hv, rfl⟩

/-- The branching index vanishes if and only if `D` has no branching vertices. -/
@[simp] theorem branchingIndex_eq_zero_iff {r : V} :
    branchingIndex D r = 0 ↔ branchingVertices D = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_, fun h ↦ by
    simp [branchingIndex_def, h]⟩
  have hle := le_branchingIndex_of_mem_branchingVertices (r := r) hv
  rw [h] at hle; exact absurd hle (by simp)
end DefsImplicit
@[simp] theorem iUnion_treeGeneration (D : Digraph V) (r : V) :
    ⋃ n : ℕ, treeGeneration D r n = Set.univ := by ext v; simp
section TreeAPI1
variable {D : Digraph V} {r : V}
theorem IsRootedDirectedTree.isRootedTree (hD : IsRootedDirectedTree D r) : D.IsRootedTree := hD.1

theorem IsRootedDirectedTree.isSource_root (hD : IsRootedDirectedTree D r) : D.IsSource r := hD.2

theorem IsRootedDirectedTree.isTree (hD : IsRootedDirectedTree D r) :
    D.toSimpleGraphInclusive.IsTree := hD.1.isOrientedTree.2

theorem IsRootedDirectedTree.isOriented (hD : IsRootedDirectedTree D r) : D.IsOriented :=
  hD.1.isRootedForest.isOriented

theorem IsRootedDirectedTree.isAcyclic (hD : IsRootedDirectedTree D r) : D.IsAcyclic :=
  hD.1.isAcyclic

/-- Directed arcs in `(D, r)` coincide with outward geodesic children in
`D.toSimpleGraphInclusive`. -/
theorem IsRootedDirectedTree.adj_iff_isChild (hD : IsRootedDirectedTree D r) {u v : V} :
    D.Adj u v ↔ hD.isTree.IsChild r u v := by
  have hor : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨hD.isOriented, rfl⟩
  have hpar_adj : ∀ d : ℕ, ∀ w : V, D.toSimpleGraphInclusive.dist r w = d → w ≠ r →
      D.Adj (hD.isTree.treeParent r w) w := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hdist hw; set p := hD.isTree.treeParent r w
      have hcpw : hD.isTree.IsChild r p w := hD.isTree.isChild_treeParent hw
      have hdist_pw := (hD.isTree.isChild_iff_adj_and_dist_eq.mp hcpw).2
      rcases hor.adj_or_adj_of_adj hcpw.adj with hpw | hwp
      · exact hpw
      · exfalso; by_cases hp : p = r
        · exact hD.2 w (hp ▸ hwp)
        · have hcqp : hD.isTree.IsChild r (hD.isTree.treeParent r p) p :=
            hD.isTree.isChild_treeParent hp
          have hdist_qp := (hD.isTree.isChild_iff_adj_and_dist_eq.mp hcqp).2
          have hwq := hD.1.isRootedForest.eq_of_adj_right hwp (ih _ (by omega) p rfl hp)
          rw [hwq] at hdist_pw; omega
  refine ⟨fun huv ↦ ?_, fun hc ↦
    (hD.isTree.isAncestor_treeParent_of_isChild hc) ▸ hpar_adj _ v rfl hc.ne_root⟩
  rcases (hD.isTree.adj_iff_isChild_or_isChild (o := r)).mp (hor.adj_of_adj huv) with hc | hc
  · exact hc
  · exact (hD.isOriented.not_adj_symm huv
      ((hD.isTree.isAncestor_treeParent_of_isChild hc) ▸ hpar_adj _ u rfl hc.ne_root)).elim

/-- No directed arc in `(D, r)` enters the root `r`. -/
theorem IsRootedDirectedTree.ne_root_of_adj {u v : V} (hD : IsRootedDirectedTree D r)
    (h : D.Adj u v) : v ≠ r := (hD.adj_iff_isChild.mp h).ne_root

/-- In `(D, r)`, `r` is the unique source of `D`. -/
theorem IsRootedDirectedTree.isSource_iff {v : V} (hD : IsRootedDirectedTree D r) :
    D.IsSource v ↔ v = r :=
  ⟨fun hv ↦ by_contra fun hne ↦ hv _ (hD.adj_iff_isChild.mpr (hD.isTree.isChild_treeParent hne)),
    fun h ↦ h ▸ hD.2⟩

/-- The out-neighborhood of `v` in `(D, r)` equals `hD.isTree.children r v`. -/
theorem IsRootedDirectedTree.outNeighborSet_eq_children (hD : IsRootedDirectedTree D r) (v : V) :
    D.outNeighborSet v = hD.isTree.children r v := Set.ext fun _ ↦ hD.adj_iff_isChild
end TreeAPI1
/-- The unique parent of `v` in `(D, r)`, normalized to send `r` to `r`. -/
noncomputable def treeParent (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r) (v : V) : V :=
  hD.isTree.treeParent r v

lemma treeParent_def (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r) (v : V) :
    treeParent D hD v = hD.isTree.treeParent r v := by rfl

@[simp, grind =] theorem treeParent_root (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r) :
    treeParent D hD r = r := hD.isTree.treeParent_root r
section TreeAPI2
variable {D : Digraph V} {r : V}
/-- Every non-root vertex `v ≠ r` has a directed arc from `treeParent D hD v` to `v`. -/
theorem IsRootedDirectedTree.adj_treeParent_of_ne {v : V} (hD : IsRootedDirectedTree D r)
    (hv : v ≠ r) : D.Adj (treeParent D hD v) v :=
  hD.adj_iff_isChild.mpr (hD.isTree.isChild_treeParent hv)

/-- If `D.Adj u v` in `(D, r)`, then `treeParent D hD v = u`. -/
theorem IsRootedDirectedTree.treeParent_eq_of_adj {u v : V} (hD : IsRootedDirectedTree D r)
    (h : D.Adj u v) : treeParent D hD v = u :=
  hD.isTree.isAncestor_treeParent_of_isChild (hD.adj_iff_isChild.mp h)

/-- Characterization of arcs via `treeParent`: `D.Adj u v ↔ v ≠ r ∧ treeParent D hD v = u`. -/
theorem IsRootedDirectedTree.adj_iff_ne_root_and_treeParent_eq {u v : V}
    (hD : IsRootedDirectedTree D r) : D.Adj u v ↔ v ≠ r ∧ treeParent D hD v = u :=
  ⟨fun h ↦ ⟨hD.ne_root_of_adj h, hD.treeParent_eq_of_adj h⟩,
    fun ⟨hv, hpar⟩ ↦ hpar ▸ hD.adj_treeParent_of_ne hv⟩

/-- Every vertex in a rooted directed tree is reachable from the root along directed arcs. -/
theorem IsRootedDirectedTree.reflTransGen_root (hD : IsRootedDirectedTree D r) (v : V) :
    ReflTransGen D.Adj r v := by
  suffices ∀ d : ℕ, ∀ w : V, D.toSimpleGraphInclusive.dist r w = d → ReflTransGen D.Adj r w from
    this _ v rfl
  intro d; induction d with
  | zero => intro w hdist; exact (hD.isTree.connected.dist_eq_zero_iff.mp hdist).symm ▸ .refl
  | succ d ih =>
    intro w hdist; have hw : w ≠ r := by rintro rfl; simp at hdist
    have hcpw : hD.isTree.IsChild r (treeParent D hD w) w := hD.isTree.isChild_treeParent hw
    have hdist_p : D.toSimpleGraphInclusive.dist r (treeParent D hD w) = d := by
      have := (hD.isTree.isChild_iff_adj_and_dist_eq.mp hcpw).2; omega
    exact (ih _ hdist_p).tail (hD.adj_treeParent_of_ne hw)

private lemma transGen_of_isPath_cons (hor : D.IsOrientationOf D.toSimpleGraphInclusive)
    (hin : ∀ v : V, (D.inNeighborSet v).Subsingleton) :
    ∀ {u v w : V} (huv : D.toSimpleGraphInclusive.Adj u v)
      (q : D.toSimpleGraphInclusive.Walk v w),
      (SimpleGraph.Walk.cons huv q).IsPath → D.Adj u v → TransGen D.Adj u w
  | _, _, _, _, .nil, _, huv_d => .single huv_d
  | u, v, _, huv, @SimpleGraph.Walk.cons _ _ _ z _ hvz q', hp, huv_d => by
    have huz : u ≠ z := fun h ↦ by subst h; have hnd := hp.support_nodup; simp at hnd
    have hvz_d : D.Adj v z :=
      (hor.adj_or_adj_of_adj hvz).elim id fun hzv ↦ (huz (hin v huv_d hzv)).elim
    exact TransGen.head huv_d (transGen_of_isPath_cons hor hin hvz q' hp.of_cons hvz_d)

/-- `(D, r)` is a rooted directed tree iff `r` is a source, in-degrees are `≤ 1`, and every vertex
is reachable from `r` along directed arcs. -/
theorem isRootedDirectedTree_iff_forall_reflTransGen : IsRootedDirectedTree D r ↔
      D.IsSource r ∧ (∀ v : V, (D.inNeighborSet v).Subsingleton) ∧
        ∀ v : V, ReflTransGen D.Adj r v := by
  refine ⟨fun hD ↦ ⟨hD.2, hD.1.2, hD.reflTransGen_root⟩, fun ⟨hr, hin, hreach⟩ ↦ ?_⟩
  have hacycD : D.IsAcyclic := by
    suffices ∀ v : V, ReflTransGen D.Adj r v → ¬ TransGen D.Adj v v from fun v ↦ this v (hreach v)
    intro v hv; induction hv with
    | refl => intro hrr; obtain ⟨u, -, hur⟩ := TransGen.tail'_iff.mp hrr; exact hr u hur
    | @tail u z _ huv ih =>
      intro hzz; obtain ⟨w, hzw, hwz⟩ := TransGen.tail'_iff.mp hzz
      exact ih (TransGen.head' huv ((hin z hwz huv) ▸ hzw))
  have hor : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨hacycD.isOriented, rfl⟩
  have hconn : D.toSimpleGraphInclusive.Connected := by
    refine D.toSimpleGraphInclusive.connected_iff_exists_forall_reachable.mpr ⟨r, fun v ↦ ?_⟩
    induction hreach v with
    | refl => exact .refl r
    | tail _ hadj ih => exact ih.trans (hor.adj_of_adj hadj).reachable
  have hno_fwd : ∀ {x y : V} (p : D.toSimpleGraphInclusive.Walk y x),
      p.IsPath → 2 ≤ p.length → D.Adj x y → False := by
    intro x y p hp hlen hdxy; cases p with
    | nil => simp at hlen
    | @cons _ z _ hyz p' =>
      cases p' with
      | nil => simp at hlen
      | @cons _ _ _ hzw p'' =>
        have hzx : z ≠ x := fun h ↦ by
          subst h; have hnd := hp.support_nodup; simp [SimpleGraph.Walk.end_mem_support] at hnd
        have hyz_d : D.Adj y z :=
          (hor.adj_or_adj_of_adj hyz).elim id fun hzy ↦ (hzx (hin y hzy hdxy)).elim
        exact hacycD x (TransGen.head hdxy
          (transGen_of_isPath_cons hor hin hyz (.cons hzw p'') hp hyz_d))
  have hacycG : D.toSimpleGraphInclusive.IsAcyclic := by
    intro v₀ c hc; have hlen3 : 3 ≤ c.length := hc.three_le_length; cases c with
    | nil => simp at hlen3
    | @cons _ v₁ _ hv₀v₁ q =>
      have hq_path : q.IsPath := by
        simpa using (SimpleGraph.Walk.cons_isCycle_iff q hv₀v₁).mp hc |>.1
      have hq_len : 2 ≤ q.length := by simp only [SimpleGraph.Walk.length_cons] at hlen3; omega
      exact (hor.adj_or_adj_of_adj hv₀v₁).elim (hno_fwd q hq_path hq_len)
        (hno_fwd q.reverse hq_path.reverse (by rwa [SimpleGraph.Walk.length_reverse]))
  exact ⟨⟨⟨hacycD.isOriented, ⟨hconn, hacycG⟩⟩, hin⟩, hr⟩

/-- Walking `n` parent steps backwards from any `w ∈ iteratedChildren D n u` recovers `u`. -/
theorem IsRootedDirectedTree.iterate_treeParent_of_mem_iteratedChildren
    (hD : IsRootedDirectedTree D r) {n : ℕ} {u w : V} (hw : w ∈ iteratedChildren D n u) :
    (treeParent D hD)^[n] w = u := by
  induction n generalizing w with
  | zero => simpa using hw
  | succ n ih =>
    simp only [iteratedChildren_succ, Set.mem_iUnion, mem_outNeighborSet_iff] at hw
    obtain ⟨x, hx, hxw⟩ := hw; rw [Function.iterate_succ_apply, hD.treeParent_eq_of_adj hxw]
    exact ih hx

/-- For distinct `u ≠ v`, `iteratedChildren D n u` and `iteratedChildren D n v` are disjoint. -/
theorem IsRootedDirectedTree.disjoint_iteratedChildren_of_ne {u v : V}
    (hD : IsRootedDirectedTree D r) (huv : u ≠ v) (n : ℕ) :
    Disjoint (iteratedChildren D n u) (iteratedChildren D n v) :=
  Set.disjoint_left.mpr fun _ hwu hwv ↦ huv
    ((hD.iterate_treeParent_of_mem_iteratedChildren hwu).symm.trans
      (hD.iterate_treeParent_of_mem_iteratedChildren hwv))

theorem IsRootedDirectedTree.treeDepth_eq_zero_iff {v : V} (hD : IsRootedDirectedTree D r) :
    treeDepth D r v = 0 ↔ v = r := hD.isTree.vertexLength_eq_zero_iff

theorem IsRootedDirectedTree.treeDepth_of_adj {u v : V} (hD : IsRootedDirectedTree D r)
    (h : D.Adj u v) : treeDepth D r v = treeDepth D r u + 1 :=
  (hD.adj_iff_isChild.mp h).vertexLength_eq

theorem IsRootedDirectedTree.treeDepth_treeParent_add_one {v : V} (hD : IsRootedDirectedTree D r)
    (hv : v ≠ r) : treeDepth D r (treeParent D hD v) + 1 = treeDepth D r v :=
  (hD.treeDepth_of_adj (hD.adj_treeParent_of_ne hv)).symm

/-- Every vertex in `iteratedChildren D n v` has depth `treeDepth D r v + n`. -/
theorem IsRootedDirectedTree.treeDepth_of_mem_iteratedChildren {v w : V}
    (hD : IsRootedDirectedTree D r) {n : ℕ} (hw : w ∈ iteratedChildren D n v) :
    treeDepth D r w = treeDepth D r v + n := by
  induction n generalizing w with
  | zero => rcases Set.mem_singleton_iff.mp hw with rfl; simp
  | succ n ih =>
    simp only [iteratedChildren_succ, Set.mem_iUnion, mem_outNeighborSet_iff] at hw
    obtain ⟨u, hu, huw⟩ := hw; rw [hD.treeDepth_of_adj huw, ih hu, Nat.add_assoc]

/-- In `(D, r)`, `treeGeneration D r n = iteratedChildren D n r`. -/
theorem IsRootedDirectedTree.treeGeneration_eq_iteratedChildren_root
    (hD : IsRootedDirectedTree D r) (n : ℕ) :
    treeGeneration D r n = iteratedChildren D n r := by
  refine Set.Subset.antisymm ?_ fun w hw ↦ ?_
  · induction n with
    | zero => intro v hv; exact Set.mem_singleton_iff.mpr (hD.treeDepth_eq_zero_iff.mp hv)
    | succ n ih =>
      intro v hv; rw [mem_treeGeneration_iff] at hv; have hne : v ≠ r := by rintro rfl; simp at hv
      have hp : treeDepth D r (treeParent D hD v) = n := by
        have := hD.treeDepth_treeParent_add_one hne; omega
      exact Set.mem_biUnion (ih hp) (hD.adj_treeParent_of_ne hne)
  · rw [mem_treeGeneration_iff, hD.treeDepth_of_mem_iteratedChildren hw, treeDepth_root, zero_add]

@[simp] theorem IsRootedDirectedTree.treeGeneration_zero (hD : IsRootedDirectedTree D r) :
    treeGeneration D r 0 = {r} := by
  rw [hD.treeGeneration_eq_iteratedChildren_root 0, iteratedChildren_zero]

/-- Every generation of an out-locally finite rooted directed tree is finite. -/
theorem IsRootedDirectedTree.finite_treeGeneration (hD : IsRootedDirectedTree D r)
    (hlf : D.IsOutLocallyFinite) (n : ℕ) : (treeGeneration D r n).Finite := by
  rw [hD.treeGeneration_eq_iteratedChildren_root]; induction n with
  | zero => exact Set.finite_singleton r
  | succ n ih => exact ih.biUnion fun u _ ↦ hlf u

/-- `(D, r)` is out-locally finite if and only if all of its generations are finite. -/
theorem IsRootedDirectedTree.isOutLocallyFinite_iff_forall_finite_treeGeneration
    (hD : IsRootedDirectedTree D r) :
    D.IsOutLocallyFinite ↔ ∀ n : ℕ, (treeGeneration D r n).Finite :=
  ⟨hD.finite_treeGeneration, fun hfin v ↦
    (hfin (treeDepth D r v + 1)).subset fun _ hu ↦ hD.treeDepth_of_adj hu⟩
end TreeAPI2
end RootedDirectedTrees
section WeightedShift
variable {V : Type*}
/-- Canonical bijection between `(Σ v : V, D.outNeighborSet v)` and `{u : V // u ≠ r}`. -/
noncomputable def IsRootedDirectedTree.sigmaOutNeighborEquivNeRoot
    {D : Digraph V} {r : V} (hD : IsRootedDirectedTree D r) :
    (Σ v : V, D.outNeighborSet v) ≃ {u : V // u ≠ r} where
  toFun p := ⟨p.2.1, hD.ne_root_of_adj p.2.2⟩
  invFun u := ⟨treeParent D hD u.1, ⟨u.1, hD.adj_treeParent_of_ne u.2⟩⟩
  left_inv := fun ⟨v, ⟨u, huv⟩⟩ ↦ by obtain rfl := (hD.treeParent_eq_of_adj huv).symm; rfl
  right_inv _ := rfl

@[simp] theorem IsRootedDirectedTree.sigmaOutNeighborEquivNeRoot_apply_coe
    {D : Digraph V} {r : V} (hD : IsRootedDirectedTree D r) (p : Σ v : V, D.outNeighborSet v) :
    (hD.sigmaOutNeighborEquivNeRoot p : V) = p.2.1 := by rfl

/-- Raw weighted shift action `\Lambda_{\mathcal{T}, w}` on functions `V → ℂ`. -/
noncomputable def rawWeightedShift (D : Digraph V) (w : V → ℂ) (f : V → ℂ) (v : V) : ℂ := by
  classical exact if h : ∃ u, D.Adj u v then w v * f h.choose else 0

lemma rawWeightedShift_def (D : Digraph V) (w : V → ℂ) (f : V → ℂ) (v : V) :
    rawWeightedShift D w f v =
      @dite ℂ (∃ u, D.Adj u v) (Classical.dec _) (fun h ↦ w v * f h.choose) (fun _ ↦ 0) := by rfl
section RawAPI
variable {D : Digraph V} {r : V}
@[simp, grind =] theorem IsRootedDirectedTree.rawWeightedShift_root
    (hD : IsRootedDirectedTree D r) (w f : V → ℂ) : rawWeightedShift D w f r = 0 := by
  rw [rawWeightedShift_def, dite_eq_right_of_eq_false (eq_false fun ⟨u, hur⟩ ↦ hD.2 u hur)]

/-- On a directed arc `D.Adj u v`, `(rawWeightedShift D w f) v = w v * f u`. -/
theorem IsRootedDirectedTree.rawWeightedShift_of_adj {u v : V}
    (hD : IsRootedDirectedTree D r) (h : D.Adj u v) (w f : V → ℂ) :
    rawWeightedShift D w f v = w v * f u := by
  have hex : ∃ x, D.Adj x v := ⟨u, h⟩
  rw [rawWeightedShift_def, dite_eq_left_of_eq_true (eq_true hex),
    hD.1.isRootedForest.eq_of_adj_right hex.choose_spec h]

/-- Away from the root, `rawWeightedShift D w f v = w v * f (treeParent D hD v)`. -/
theorem IsRootedDirectedTree.rawWeightedShift_of_ne {v : V} (hD : IsRootedDirectedTree D r)
    (hv : v ≠ r) (w f : V → ℂ) : rawWeightedShift D w f v = w v * f (treeParent D hD v) :=
  hD.rawWeightedShift_of_adj (hD.adj_treeParent_of_ne hv) w f

theorem IsRootedDirectedTree.rawWeightedShift_add
    (hD : IsRootedDirectedTree D r) (w f₁ f₂ : V → ℂ) (v : V) :
    rawWeightedShift D w (f₁ + f₂) v = rawWeightedShift D w f₁ v + rawWeightedShift D w f₂ v := by
  by_cases hv : v = r <;> simp [hv, hD.rawWeightedShift_root, hD.rawWeightedShift_of_ne, mul_add]

theorem IsRootedDirectedTree.rawWeightedShift_smul
    (hD : IsRootedDirectedTree D r) (w : V → ℂ) (c : ℂ) (f : V → ℂ) (v : V) :
    rawWeightedShift D w (c • f) v = c * rawWeightedShift D w f v := by
  by_cases hv : v = r <;>
    simp [hv, hD.rawWeightedShift_root, hD.rawWeightedShift_of_ne, mul_left_comm]
end RawAPI
/-- Bounded shift weight condition `sup_v ∑_{u ∈ Chi(v)} ‖w u‖^2 < ∞`. -/
def IsBoundedShiftWeight (D : Digraph V) (w : V → ℂ) : Prop :=
  (∀ v : V, Summable fun u : D.outNeighborSet v ↦ ‖w u‖ ^ 2) ∧
    BddAbove (Set.range fun v : V ↦ ∑' u : D.outNeighborSet v, ‖w u‖ ^ 2)

lemma isBoundedShiftWeight_def (D : Digraph V) (w : V → ℂ) : IsBoundedShiftWeight D w =
      ((∀ v : V, Summable fun u : D.outNeighborSet v ↦ ‖w u‖ ^ 2) ∧
        BddAbove (Set.range fun v : V ↦ ∑' u : D.outNeighborSet v, ‖w u‖ ^ 2)) := by rfl

@[grind =] theorem isBoundedShiftWeight_iff {D : Digraph V} {w : V → ℂ} : IsBoundedShiftWeight D w ↔
      (∀ v : V, Summable fun u : D.outNeighborSet v ↦ ‖w u‖ ^ 2) ∧
        BddAbove (Set.range fun v : V ↦ ∑' u : D.outNeighborSet v, ‖w u‖ ^ 2) := .rfl

/-- Nonzero weight condition `w u ≠ 0` for all `u ≠ r`. -/
def HasNonzeroShiftWeights (D : Digraph V) (r : V) (w : V → ℂ) : Prop :=
  IsRootedDirectedTree D r ∧ ∀ u : V, u ≠ r → w u ≠ 0

lemma hasNonzeroShiftWeights_def (D : Digraph V) (r : V) (w : V → ℂ) :
    HasNonzeroShiftWeights D r w = (IsRootedDirectedTree D r ∧ ∀ u : V, u ≠ r → w u ≠ 0) := by rfl

/-- Positive real weight condition `0 < (w u).re ∧ (w u).im = 0` for all `u ≠ r`. -/
def HasPositiveShiftWeights (D : Digraph V) (r : V) (w : V → ℂ) : Prop :=
  IsRootedDirectedTree D r ∧ ∀ u : V, u ≠ r → 0 < (w u).re ∧ (w u).im = 0

lemma hasPositiveShiftWeights_def (D : Digraph V) (r : V) (w : V → ℂ) :
    HasPositiveShiftWeights D r w =
      (IsRootedDirectedTree D r ∧ ∀ u : V, u ≠ r → 0 < (w u).re ∧ (w u).im = 0) := by rfl
section WeightPredImplicit
variable {D : Digraph V} {r : V} {w : V → ℂ}
@[grind =] theorem hasNonzeroShiftWeights_iff :
    HasNonzeroShiftWeights D r w ↔ IsRootedDirectedTree D r ∧ ∀ u : V, u ≠ r → w u ≠ 0 := .rfl

@[grind =] theorem hasPositiveShiftWeights_iff : HasPositiveShiftWeights D r w ↔
      IsRootedDirectedTree D r ∧ ∀ u : V, u ≠ r → 0 < (w u).re ∧ (w u).im = 0 := .rfl

theorem HasPositiveShiftWeights.hasNonzeroShiftWeights (hw : HasPositiveShiftWeights D r w) :
    HasNonzeroShiftWeights D r w :=
  ⟨hw.1, fun u hu h0 ↦ by have := (hw.2 u hu).1; simp [h0] at this⟩

theorem HasPositiveShiftWeights.eq_ofReal_norm {u : V} (hw : HasPositiveShiftWeights D r w)
    (hu : u ≠ r) : w u = (‖w u‖ : ℂ) := by
  obtain ⟨hre, him⟩ := hw.2 u hu
  rw [show w u = ((w u).re : ℂ) from Complex.ext rfl (by simp [him]), Complex.norm_real,
    Real.norm_of_nonneg hre.le]

theorem HasPositiveShiftWeights.norm_pos {u : V} (hw : HasPositiveShiftWeights D r w) (hu : u ≠ r) :
    0 < ‖w u‖ := norm_pos_iff.mpr (hw.hasNonzeroShiftWeights.2 u hu)
end WeightPredImplicit
private lemma summable_norm_sq_lp (f : lp (fun _ : V ↦ ℂ) 2) : Summable fun v : V ↦ ‖f v‖ ^ 2 := by
  simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)

private lemma norm_sq_lp_eq_tsum (f : lp (fun _ : V ↦ ℂ) 2) : ‖f‖ ^ 2 = ∑' v : V, ‖f v‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f

private lemma memℓp_two_iff_summable_norm_sq {g : V → ℂ} :
    Memℓp g 2 ↔ Summable fun v ↦ ‖g v‖ ^ 2 := by
  simpa using memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (f := g)

private lemma summable_and_tsum_rawWeightedShift_sq {D : Digraph V} {r : V}
    (hD : IsRootedDirectedTree D r) {w : V → ℂ} (hw : IsBoundedShiftWeight D w)
    (f : lp (fun _ : V ↦ ℂ) 2) :
    (Summable fun z : V ↦ ‖rawWeightedShift D w f z‖ ^ 2) ∧
      (Summable fun v : V ↦ (∑' u : D.outNeighborSet v, ‖w u‖ ^ 2) * ‖f v‖ ^ 2) ∧
      (∑' z : V, ‖rawWeightedShift D w f z‖ ^ 2) =
        ∑' v : V, (∑' u : D.outNeighborSet v, ‖w u‖ ^ 2) * ‖f v‖ ^ 2 := by
  obtain ⟨hsum_w, C, hC⟩ := hw; let g : V → ℝ := fun z ↦ ‖rawWeightedShift D w f z‖ ^ 2
  have hzero_out : ∀ z ∉ Set.range (Subtype.val : {z : V // z ≠ r} → V), g z = 0 := fun z hz ↦ by
    have hzr : z = r := by_contra fun hne ↦ hz ⟨⟨z, hne⟩, rfl⟩
    simp [g, hzr, hD.rawWeightedShift_root]
  let φ : (Σ v : V, D.outNeighborSet v) → ℝ := fun p ↦ ‖w p.2.1‖ ^ 2 * ‖f p.1‖ ^ 2
  have hcomp : (fun u : {z : V // z ≠ r} ↦ g u.1) ∘ hD.sigmaOutNeighborEquivNeRoot = φ := by
    ext ⟨v, ⟨u, huv⟩⟩; simp [g, φ, hD.rawWeightedShift_of_adj huv, mul_pow]
  have hφ_fiber : ∀ v : V, Summable fun u : D.outNeighborSet v ↦ φ ⟨v, u⟩ :=
    fun v ↦ (hsum_w v).mul_right (‖f v‖ ^ 2)
  have hbase_sum : Summable fun v : V ↦ (∑' u : D.outNeighborSet v, ‖w u‖ ^ 2) * ‖f v‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      (fun v ↦ mul_le_mul_of_nonneg_right ((hC ⟨v, rfl⟩).trans (le_max_left C 0)) (sq_nonneg _))
      ((summable_norm_sq_lp f).mul_left (max C 0))
  have hφ_sum : Summable φ := (summable_sigma_of_nonneg fun _ ↦ by positivity).mpr
    ⟨hφ_fiber, hbase_sum.congr fun _ ↦ by dsimp only [φ]; exact tsum_mul_right.symm⟩
  have hsub_sum : Summable (fun u : {z : V // z ≠ r} ↦ g u.1) := by
    rwa [← hD.sigmaOutNeighborEquivNeRoot.summable_iff, hcomp]
  refine ⟨(Subtype.val_injective.summable_iff hzero_out).mp hsub_sum, hbase_sum, ?_⟩
  rw [← Subtype.val_injective.tsum_eq (fun z hz ↦ by_contra fun hnot ↦ hz (hzero_out z hnot)),
    ← hD.sigmaOutNeighborEquivNeRoot.tsum_eq,
    show (fun p ↦ g (hD.sigmaOutNeighborEquivNeRoot p).1) = φ from hcomp,
    hφ_sum.tsum_sigma' hφ_fiber]
  exact tsum_congr fun _ ↦ by dsimp only [φ]; exact tsum_mul_right

/-- **Boundedness criterion**: `rawWeightedShift` preserves `lp 2` iff `IsBoundedShiftWeight w`. -/
theorem IsRootedDirectedTree.isBoundedShiftWeight_iff_forall_memℓp
    {D : Digraph V} {r : V} (hD : IsRootedDirectedTree D r) {w : V → ℂ} :
    IsBoundedShiftWeight D w ↔ ∀ f : lp (fun _ : V ↦ ℂ) 2, Memℓp (rawWeightedShift D w f) 2 := by
  refine ⟨fun hw f ↦ memℓp_two_iff_summable_norm_sq.mpr
    (summable_and_tsum_rawWeightedShift_sq hD hw f).1, fun hmem ↦ ?_⟩
  classical
  let rawLin : lp (fun _ : V ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨rawWeightedShift D w f, hmem f⟩
      map_add' := fun f₁ f₂ ↦ lp.ext (funext (hD.rawWeightedShift_add w f₁ f₂))
      map_smul' := fun c f ↦ lp.ext (funext (hD.rawWeightedShift_smul w c f)) }
  have heval : ∀ v : V, Continuous (fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f v) := fun v ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
      simpa [one_mul, dist_eq_norm] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f₁ - f₂) v).continuous
  let T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
    _root_.ContinuousLinearMap.ofSeqClosedGraph (g := rawLin) fun u x y hux huy ↦ by
      ext v; have hy_v : Tendsto (fun n ↦ (rawLin (u n)) v) atTop (𝓝 (y v)) :=
        ((heval v).tendsto y).comp huy
      by_cases hv : v = r
      · rw [hv] at hy_v ⊢
        rw [show (fun n ↦ (rawLin (u n)) r) = fun _ ↦ (0 : ℂ) from
          funext fun n ↦ hD.rawWeightedShift_root w (u n)] at hy_v
        exact (tendsto_nhds_unique hy_v tendsto_const_nhds).trans
          (hD.rawWeightedShift_root w x).symm
      · rw [show (fun n ↦ (rawLin (u n)) v) = fun n ↦ w v * u n (treeParent D hD v) from
          funext fun n ↦ hD.rawWeightedShift_of_ne hv w (u n)] at hy_v
        exact (tendsto_nhds_unique hy_v
          (((heval (treeParent D hD v)).tendsto x |>.comp hux).const_mul (w v))).trans
          (hD.rawWeightedShift_of_ne hv w x).symm
  have hsum_le : ∀ (v : V) (s : Finset (D.outNeighborSet v)), ∑ u ∈ s, ‖w u.1‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    intro v s; have hmap : ∑ u ∈ s, ‖w u.1‖ ^ 2 =
        ∑ z ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, ‖(T (lp.single 2 v 1)) z‖ ^ 2 := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun ⟨u, huv⟩ _ ↦ ?_
      change ‖w u‖ ^ 2 = ‖rawWeightedShift D w (lp.single 2 v 1) u‖ ^ 2
      rw [hD.rawWeightedShift_of_adj huv, lp.single_apply, Pi.single_eq_same, mul_one]
    have hle1 := (summable_norm_sq_lp (T (lp.single 2 v 1))).sum_le_tsum
      (s.map ⟨Subtype.val, Subtype.val_injective⟩) fun _ _ ↦ sq_nonneg _
    have hle2 : ‖T (lp.single 2 v 1)‖ ≤ ‖T‖ := by
      simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using T.le_opNorm (lp.single 2 v 1)
    exact (hmap.trans_le (hle1.trans_eq (norm_sq_lp_eq_tsum _).symm)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hle2 2)
  exact ⟨fun v ↦ summable_of_sum_le (fun _ ↦ sq_nonneg _) (hsum_le v), ⟨‖T‖ ^ 2, by
    rintro _ ⟨v, rfl⟩; exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (hsum_le v)⟩⟩

private lemma rawWeightedShift_lp_norm_le {D : Digraph V} {r : V} (hD : IsRootedDirectedTree D r)
    {w : V → ℂ} (hw : IsBoundedShiftWeight D w) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v : V, (∑' u : D.outNeighborSet v, ‖w u‖ ^ 2) ≤ M) (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖(⟨rawWeightedShift D w f, hD.isBoundedShiftWeight_iff_forall_memℓp.mp hw f⟩ :
      lp (fun _ : V ↦ ℂ) 2)‖ ≤ Real.sqrt M * ‖f‖ := by
  let g : lp (fun _ : V ↦ ℂ) 2 :=
    ⟨rawWeightedShift D w f, hD.isBoundedShiftWeight_iff_forall_memℓp.mp hw f⟩
  obtain ⟨_, hbase_sum, htsum_eq⟩ := summable_and_tsum_rawWeightedShift_sq hD hw f
  have hsq : ‖g‖ ^ 2 ≤ (Real.sqrt M * ‖f‖) ^ 2 := by
    rw [norm_sq_lp_eq_tsum g, mul_pow, Real.sq_sqrt hM0, norm_sq_lp_eq_tsum f, ← tsum_mul_left]
    change (∑' z : V, ‖rawWeightedShift D w f z‖ ^ 2) ≤ _; rw [htsum_eq]
    exact Summable.tsum_le_tsum (fun v ↦ mul_le_mul_of_nonneg_right (hM v) (sq_nonneg _))
      hbase_sum ((summable_norm_sq_lp f).mul_left M)
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
section ShiftCore
variable (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- The bounded weighted shift operator `S_w : lp 2 →L[ℂ] lp 2` on `(D, r)`. -/
noncomputable def weightedShift : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨rawWeightedShift D w f,
        hD.isBoundedShiftWeight_iff_forall_memℓp.mp hw f⟩
      map_add' := fun f₁ f₂ ↦ lp.ext (funext (hD.rawWeightedShift_add w f₁ f₂))
      map_smul' := fun c f ↦ lp.ext (funext (hD.rawWeightedShift_smul w c f)) }
    (Real.sqrt (max (sSup (Set.range fun v : V ↦ ∑' u : D.outNeighborSet v, ‖w u‖ ^ 2)) 0))
    fun f ↦ by
      exact rawWeightedShift_lp_norm_le hD hw (le_max_right _ _)
        (fun v ↦ (le_csSup hw.2 ⟨v, rfl⟩).trans (le_max_left _ _)) f

@[simp] theorem coe_weightedShift (f : lp (fun _ : V ↦ ℂ) 2) :
    (weightedShift D hD w hw f : V → ℂ) = rawWeightedShift D w f := by rfl

@[simp, grind =] theorem weightedShift_apply (f : lp (fun _ : V ↦ ℂ) 2) (v : V) :
    (weightedShift D hD w hw f) v = rawWeightedShift D w f v := by rfl

/-- The bounded weighted shift vanishes at the root vertex. -/
theorem weightedShift_apply_root (f : lp (fun _ : V ↦ ℂ) 2) : (weightedShift D hD w hw f) r = 0 :=
  hD.rawWeightedShift_root w f

/-- Exact Parseval identity for `weightedShift D hD w hw`. -/
theorem norm_weightedShift_sq (f : lp (fun _ : V ↦ ℂ) 2) : ‖weightedShift D hD w hw f‖ ^ 2 =
      ∑' v : V, (∑' u : D.outNeighborSet v, ‖w u‖ ^ 2) * ‖f v‖ ^ 2 :=
  (norm_sq_lp_eq_tsum _).trans (summable_and_tsum_rawWeightedShift_sq hD hw f).2.2
end ShiftCore
theorem weightedShift_apply_of_ne (D : Digraph V) {r v : V} (hD : IsRootedDirectedTree D r)
    (hv : v ≠ r) (w : V → ℂ) (hw : IsBoundedShiftWeight D w) (f : lp (fun _ : V ↦ ℂ) 2) :
    (weightedShift D hD w hw f) v = w v * f (treeParent D hD v) := hD.rawWeightedShift_of_ne hv w f

theorem weightedShift_apply_of_adj (D : Digraph V) {r u v : V} (hD : IsRootedDirectedTree D r)
    (h : D.Adj u v) (w : V → ℂ) (hw : IsBoundedShiftWeight D w) (f : lp (fun _ : V ↦ ℂ) 2) :
    (weightedShift D hD w hw f) v = w v * f u := hD.rawWeightedShift_of_adj h w f
section BasisFormulas
variable [DecidableEq V] (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- Coordinate action of `weightedShift D` on `lp.single 2 v 1`. -/
theorem weightedShift_single_apply (v u : V) : (weightedShift D hD w hw (lp.single 2 v 1)) u =
      @ite ℂ (D.Adj v u) (Classical.dec _) (w u) 0 := by
  by_cases huv : D.Adj v u
  · rw [ite_eq_left huv, weightedShift_apply_of_adj D hD huv]; simp
  · rw [ite_eq_right huv]; by_cases hur : u = r
    · subst hur; exact weightedShift_apply_root D hD w hw _
    · rw [weightedShift_apply_of_ne D hD hur]
      have hne : treeParent D hD u ≠ v := fun hp ↦ huv (hp ▸ hD.adj_treeParent_of_ne hur)
      simp [lp.single_apply, Pi.single_eq_of_ne hne]

/-- Unconditional expansion `S e_v = ∑_{u ∈ Chi(v)} w(u) • e_u` in `lp (fun _ : V ↦ ℂ) 2`. -/
theorem hasSum_weightedShift_single (v : V) :
    HasSum (fun u : D.outNeighborSet v ↦ w u.1 • lp.single 2 u.1 (1 : ℂ))
      (weightedShift D hD w hw (lp.single 2 v 1)) := by
  set S := weightedShift D hD w hw
  have hsingle := lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (S (lp.single 2 v 1))
  have hzero : ∀ z ∉ Set.range (Subtype.val : D.outNeighborSet v → V),
      lp.single (E := fun _ : V ↦ ℂ) 2 z ((S (lp.single 2 v 1)) z) = 0 := by
    intro z hz; have hnot : ¬ D.Adj v z := fun hadj ↦ hz ⟨⟨z, hadj⟩, rfl⟩
    rw [show (S (lp.single 2 v 1)) z = 0 from by
      rw [weightedShift_single_apply D hD w hw v z, ite_eq_right hnot], lp.single_zero]
  refine ((Subtype.val_injective.hasSum_iff hzero).mpr hsingle).congr_fun fun ⟨u, huv⟩ ↦ ?_
  have huv' : D.Adj v u := huv; dsimp only [Function.comp_apply]
  rw [show (S (lp.single 2 v 1)) u = w u from by
    rw [weightedShift_single_apply D hD w hw v u, ite_eq_left huv']]
  simpa using (lp.single_smul (E := fun _ : V ↦ ℂ) 2 u (w u) (1 : ℂ)).symm

/-- Norm squared of `S e_v` equals `∑' u : D.outNeighborSet v, ‖w u‖ ^ 2`. -/
theorem norm_weightedShift_single_sq (v : V) :
    ‖weightedShift D hD w hw (lp.single 2 v 1)‖ ^ 2 = ∑' u : D.outNeighborSet v, ‖w u‖ ^ 2 := by
  rw [norm_weightedShift_sq D hD w hw, tsum_eq_single v]; · simp
  intro x hxv; simp [lp.single_apply, Pi.single_eq_of_ne hxv]

theorem norm_weightedShift_sq_eq_tsum_single (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖weightedShift D hD w hw f‖ ^ 2 =
      ∑' v : V, ‖weightedShift D hD w hw (lp.single 2 v 1)‖ ^ 2 * ‖f v‖ ^ 2 := by
  simp_rw [norm_weightedShift_single_sq, norm_weightedShift_sq]

/-- The `n`-th power `(S ^ n) e_v` vanishes outside `iteratedChildren D n v`. -/
theorem weightedShift_pow_single_eq_zero_of_notMem_iteratedChildren (n : ℕ) (v z : V)
    (hz : z ∉ iteratedChildren D n v) :
    (((weightedShift D hD w hw) ^ n) (lp.single 2 v 1)) z = 0 := by
  induction n generalizing z with
  | zero =>
    have hzv : z ≠ v := fun h ↦ hz (by simp [h]); simp [lp.single_apply, Pi.single_eq_of_ne hzv]
  | succ n ih =>
    rw [pow_succ', _root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.comp_apply]
    by_cases hzr : z = r
    · subst hzr; exact weightedShift_apply_root D hD w hw _
    · rw [weightedShift_apply_of_ne D hD hzr, ih (treeParent D hD z) fun hp ↦
        hz (Set.mem_biUnion hp (hD.adj_treeParent_of_ne hzr)), mul_zero]
end BasisFormulas
section NormAndAdjoint
variable (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- Exact operator norm formula for a bounded weighted shift. -/
theorem opNorm_weightedShift : ‖weightedShift D hD w hw‖ =
      Real.sqrt (sSup (Set.range fun v : V ↦ ∑' u : D.outNeighborSet v, ‖w u‖ ^ 2)) := by classical
  set S := weightedShift D hD w hw
  have hsup0 : 0 ≤ sSup (Set.range fun v : V ↦ ∑' u : D.outNeighborSet v, ‖w u‖ ^ 2) :=
    le_trans (tsum_nonneg fun _ ↦ sq_nonneg _) (le_csSup hw.2 ⟨r, rfl⟩)
  refine le_antisymm (_root_.ContinuousLinearMap.opNorm_le_bound S (Real.sqrt_nonneg _) fun f ↦
    rawWeightedShift_lp_norm_le hD hw hsup0 (fun v ↦ le_csSup hw.2 ⟨v, rfl⟩) f) ?_
  rw [Real.sqrt_le_iff]; refine ⟨norm_nonneg S, csSup_le ⟨_, ⟨r, rfl⟩⟩ ?_⟩
  rintro _ ⟨v, rfl⟩; dsimp only; rw [← norm_weightedShift_single_sq D hD w hw v]
  have hle : ‖S (lp.single 2 v 1)‖ ≤ ‖S‖ := by
    simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using S.le_opNorm (lp.single 2 v 1)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Explicit pointwise formula for `(weightedShift D hD w hw).adjoint`. -/
theorem adjoint_weightedShift_apply (f : lp (fun _ : V ↦ ℂ) 2) (v : V) :
    ((weightedShift D hD w hw).adjoint f) v =
      ∑' u : D.outNeighborSet v, star (w u.1) * f u.1 := by classical
  set S := weightedShift D hD w hw
  have h1 : (S.adjoint f) v = ⟪lp.single 2 v (1 : ℂ), S.adjoint f⟫_ℂ := by
    rw [lp.inner_single_left]; simp
  rw [h1, _root_.ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum]
  have hsupp : Function.support (fun z : V ↦ ⟪(S (lp.single 2 v 1)) z, f z⟫_ℂ) ⊆
      Set.range (Subtype.val : D.outNeighborSet v → V) := by
    intro z hz; by_contra hnot_mem; have hnot : ¬ D.Adj v z := fun hadj ↦ hnot_mem ⟨⟨z, hadj⟩, rfl⟩
    apply hz; dsimp only; rw [show (S (lp.single 2 v 1)) z = 0 from by
      rw [weightedShift_single_apply D hD w hw v z, ite_eq_right hnot], inner_zero_left]
  rw [← Subtype.val_injective.tsum_eq hsupp]; refine tsum_congr fun ⟨u, huv⟩ ↦ ?_
  have huv' : D.Adj v u := huv; rw [show (S (lp.single 2 v 1)) u = w u from by
    rw [weightedShift_single_apply D hD w hw v u, ite_eq_left huv']]
  simp [RCLike.inner_apply, mul_comm]
end NormAndAdjoint
section PowersAndAdjoint
variable [DecidableEq V]
/-- For distinct vertices `u ≠ v`, `(S ^ n) e_u` and `(S ^ n) e_v` are orthogonal in `lp 2`. -/
theorem inner_weightedShift_pow_single_of_ne
    (D : Digraph V) {r u v : V} (hD : IsRootedDirectedTree D r) (huv : u ≠ v)
    (w : V → ℂ) (hw : IsBoundedShiftWeight D w) (n : ℕ) :
    ⟪((weightedShift D hD w hw) ^ n) (lp.single 2 u 1),
      ((weightedShift D hD w hw) ^ n) (lp.single 2 v 1)⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]; refine (tsum_congr fun z ↦ ?_).trans tsum_zero
  by_cases hzu : z ∈ iteratedChildren D n u
  · rw [weightedShift_pow_single_eq_zero_of_notMem_iteratedChildren D hD w hw n v z
      (Set.disjoint_left.mp (hD.disjoint_iteratedChildren_of_ne huv n) hzu), inner_zero_right]
  · rw [weightedShift_pow_single_eq_zero_of_notMem_iteratedChildren D hD w hw n u z hzu,
      inner_zero_left]

/-- For any non-root vertex `u ≠ r`, `S† e_u = star(w u) • e_{treeParent u}`. -/
theorem adjoint_weightedShift_single_of_ne (D : Digraph V) {r u : V}
    (hD : IsRootedDirectedTree D r) (hu : u ≠ r) (w : V → ℂ) (hw : IsBoundedShiftWeight D w) :
    (weightedShift D hD w hw).adjoint (lp.single 2 u 1) =
      star (w u) • lp.single 2 (treeParent D hD u) 1 := by
  ext v; rw [adjoint_weightedShift_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  by_cases hv : v = treeParent D hD u
  · subst hv
    rw [Pi.single_eq_same, smul_eq_mul, mul_one, tsum_eq_single ⟨u, hD.adj_treeParent_of_ne hu⟩]
    · simp
    · rintro ⟨z, _⟩ hne; simp [lp.single_apply, Pi.single_eq_of_ne (Subtype.coe_ne_coe.mpr hne)]
  · rw [Pi.single_eq_of_ne hv, smul_zero]; refine (tsum_congr fun ⟨z, hzv⟩ ↦ ?_).trans tsum_zero
    have hzu : z ≠ u := fun h ↦ hv (h ▸ (hD.treeParent_eq_of_adj hzv).symm)
    simp [lp.single_apply, Pi.single_eq_of_ne hzu]
section UniformBinders2
variable (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- Moment recursion for squared norms of powers of a weighted shift. -/
theorem norm_weightedShift_pow_succ_single_sq (n : ℕ) (v : V) :
    ‖((weightedShift D hD w hw) ^ (n + 1)) (lp.single 2 v 1)‖ ^ 2 =
      ∑' u : D.outNeighborSet v,
        ‖w u.1‖ ^ 2 * ‖((weightedShift D hD w hw) ^ n) (lp.single 2 u.1 1)‖ ^ 2 := by classical
  set S := weightedShift D hD w hw; set x := (S ^ (n + 1)) (lp.single 2 v 1)
  let F : D.outNeighborSet v → lp (fun _ : V ↦ ℂ) 2 := fun u ↦ w u.1 • ((S ^ n) (lp.single 2 u.1 1))
  have hpow_sum : HasSum F x := by
    have hx_eq : x = (S ^ n) (S (lp.single 2 v 1)) := by
      dsimp only [x]; rw [pow_succ, _root_.ContinuousLinearMap.mul_def,
        _root_.ContinuousLinearMap.comp_apply]
    rw [hx_eq]; simpa [F, map_smul] using (S ^ n).hasSum (hasSum_weightedShift_single D hD w hw v)
  have hinner_eq : ∀ u : D.outNeighborSet v, ⟪x, F u⟫_ℂ = ⟪F u, F u⟫_ℂ := by
    intro u
    have hzu : HasSum (fun u' ↦ ⟪F u, F u'⟫_ℂ) ⟪F u, x⟫_ℂ := (innerSL ℂ (F u)).hasSum hpow_sum
    have heq_fn : (fun u' ↦ ⟪F u, F u'⟫_ℂ) = fun u' ↦ if u' = u then ⟪F u, F u⟫_ℂ else 0 := by
      ext u'; by_cases hu' : u' = u
      · subst hu'; simp
      · rw [ite_eq_right hu']; dsimp only [F]
        rw [inner_smul_left, inner_smul_right,
          inner_weightedShift_pow_single_of_ne D hD (Subtype.coe_ne_coe.mpr (Ne.symm hu')) w hw n,
          mul_zero, mul_zero]
    rw [heq_fn] at hzu
    rw [← inner_conj_symm x (F u), hzu.unique (hasSum_ite_eq u ⟪F u, F u⟫_ℂ), inner_conj_symm]
  have hre_sum : HasSum (fun u ↦ RCLike.re ⟪x, F u⟫_ℂ) (RCLike.re ⟪x, x⟫_ℂ) :=
    RCLike.reCLM.hasSum ((innerSL ℂ x).hasSum hpow_sum)
  have hfinal : HasSum
      (fun u : D.outNeighborSet v ↦ ‖w u.1‖ ^ 2 * ‖(S ^ n) (lp.single 2 u.1 1)‖ ^ 2) (‖x‖ ^ 2) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]; exact hre_sum.congr_fun fun u ↦ by
      rw [hinner_eq u, inner_self_eq_norm_sq (𝕜 := ℂ), norm_smul, mul_pow]
  exact hfinal.tsum_eq.symm

/-- `S† e_r = 0` for the root `r` of `(D, r)`. -/
@[simp] theorem adjoint_weightedShift_single_root :
    (weightedShift D hD w hw).adjoint (lp.single 2 r 1) = 0 := by
  ext v; rw [adjoint_weightedShift_apply]; simp only [lp.coeFn_zero, Pi.zero_apply]
  refine (tsum_congr fun ⟨u, huv⟩ ↦ ?_).trans tsum_zero
  simp [lp.single_apply, Pi.single_eq_of_ne (hD.ne_root_of_adj huv)]

/-- Diagonal action `((S† ^ n) ((S ^ n) e_v)) = (‖(S ^ n) e_v‖ ^ 2 : ℂ) • e_v`. -/
theorem adjoint_pow_weightedShift_pow_single (n : ℕ) (v : V) :
    ((weightedShift D hD w hw).adjoint ^ n)
        (((weightedShift D hD w hw) ^ n) (lp.single 2 v 1)) =
      ((‖((weightedShift D hD w hw) ^ n) (lp.single 2 v 1)‖ ^ 2 : ℝ) : ℂ) • lp.single 2 v 1 := by
  set S := weightedShift D hD w hw; have hadj_pow : S.adjoint ^ n = (S ^ n).adjoint := by
    simp only [← _root_.ContinuousLinearMap.star_eq_adjoint, star_pow]
  ext u; have hlhs : ((S.adjoint ^ n) ((S ^ n) (lp.single 2 v 1))) u =
      ⟪(S ^ n) (lp.single 2 u 1), (S ^ n) (lp.single 2 v 1)⟫_ℂ := by
    rw [hadj_pow, ← _root_.ContinuousLinearMap.adjoint_inner_right, lp.inner_single_left]; simp
  rw [hlhs, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]; by_cases huv : u = v
  · subst huv; simp [inner_self_eq_norm_sq_to_K]
  · rw [inner_weightedShift_pow_single_of_ne D hD huv w hw n, Pi.single_eq_of_ne huv, smul_zero]

/-- **Isometry criterion**: `S` is an isometry iff `‖S e_v‖ = 1` for every vertex `v : V`. -/
theorem isometry_weightedShift_iff : Isometry (weightedShift D hD w hw) ↔
      ∀ v : V, ‖weightedShift D hD w hw (lp.single 2 v 1)‖ = 1 := by
  set S := weightedShift D hD w hw
  refine ⟨fun hiso v ↦ ?_, fun h1 ↦ AddMonoidHomClass.isometry_of_norm S fun f ↦ ?_⟩
  · rw [hiso.norm_map_of_map_zero (map_zero S)]
    simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  · have hsq : ‖S f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_weightedShift_sq_eq_tsum_single D hD w hw f, norm_sq_lp_eq_tsum f]
      exact tsum_congr fun v ↦ by
        rw [show weightedShift D hD w hw = S from rfl, h1 v, one_pow, one_mul]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- **Left-invertibility criterion**: `S` has a continuous left inverse iff `‖S e_v‖` is bounded
below. -/
theorem hasLeftInverse_weightedShift_iff : (weightedShift D hD w hw).HasLeftInverse ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v : V, c ≤ ‖weightedShift D hD w hw (lp.single 2 v 1)‖ := by
  set S := weightedShift D hD w hw; rw [ContinuousLinearMap.hasLeftInverse_iff_exists_lower_bound]
  refine ⟨fun ⟨c, hc, hbound⟩ ↦ ⟨c, hc, fun v ↦ ?_⟩, fun ⟨c, hc, hbound⟩ ↦ ⟨c, hc, fun f ↦ ?_⟩⟩
  · simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using hbound (lp.single 2 v 1)
  · obtain ⟨_, hbase_sum, _⟩ := summable_and_tsum_rawWeightedShift_sq hD hw f
    have hsq : (c * ‖f‖) ^ 2 ≤ ‖S f‖ ^ 2 := by
      rw [mul_pow, norm_sq_lp_eq_tsum f, ← tsum_mul_left,
        norm_weightedShift_sq_eq_tsum_single D hD w hw f]
      refine Summable.tsum_le_tsum
        (fun v ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hbound v) 2) (sq_nonneg _))
        ((summable_norm_sq_lp f).mul_left (c ^ 2)) ?_
      simpa [norm_weightedShift_single_sq] using hbase_sum
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
end UniformBinders2
end PowersAndAdjoint
section CauchyDual
private lemma lp_ext_single [DecidableEq V] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T₁ T₂ : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] F}
    (h : ∀ v : V, T₁ (lp.single 2 v 1) = T₂ (lp.single 2 v 1)) : T₁ = T₂ :=
  lp.ext_continuousLinearMap (by norm_num) fun v ↦ _root_.ContinuousLinearMap.ext_ring (h v)
section WeightAPI
variable (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
/-- Cauchy dual weight family `w'(u) = w(u) / ‖S e_{treeParent u}‖ ^ 2` for `u ≠ r` (`0` at `r`). -/
noncomputable def cauchyDualWeight (u : V) : ℂ := by
  classical
  exact if u = r then 0
    else w u / ((‖weightedShift D hD w hw (lp.single 2 (treeParent D hD u) 1)‖ ^ 2 : ℝ) : ℂ)

@[simp] theorem cauchyDualWeight_root : cauchyDualWeight D hD w hw r = 0 := by
  classical simp [cauchyDualWeight]
end WeightAPI
section WeightDecidableAPI
variable [DecidableEq V] (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
lemma cauchyDualWeight_def (u : V) : cauchyDualWeight D hD w hw u = if u = r then 0
      else w u / ((‖weightedShift D hD w hw (lp.single 2 (treeParent D hD u) 1)‖ ^ 2 : ℝ) : ℂ) := by
  rw [cauchyDualWeight]; split_ifs with hur; · rfl
  congr 5; ext x; simp [lp.single_apply, Pi.single_apply]

private lemma cauchyDualWeight_norm_sq_eq (v : V) (u : D.outNeighborSet v) :
    ‖cauchyDualWeight D hD w hw u.1‖ ^ 2 =
      ‖w u.1‖ ^ 2 * ((‖weightedShift D hD w hw (lp.single 2 v 1)‖ ^ 2) ^ 2)⁻¹ := by
  rw [cauchyDualWeight_def, ite_eq_right (hD.ne_root_of_adj u.2), hD.treeParent_eq_of_adj u.2,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_pow, div_eq_mul_inv]

private lemma tsum_cauchyDualWeight_norm_sq (v : V)
    (hpos : 0 < ‖weightedShift D hD w hw (lp.single 2 v 1)‖) :
    (∑' u : D.outNeighborSet v, ‖cauchyDualWeight D hD w hw u.1‖ ^ 2) =
      (‖weightedShift D hD w hw (lp.single 2 v 1)‖ ^ 2)⁻¹ := by
  simp_rw [cauchyDualWeight_norm_sq_eq D hD w hw v]
  rw [tsum_mul_right, ← norm_weightedShift_single_sq D hD w hw v]; field_simp [hpos.ne']
end WeightDecidableAPI
theorem cauchyDualWeight_of_ne [DecidableEq V] (D : Digraph V) {r u : V}
    (hD : IsRootedDirectedTree D r) (hu : u ≠ r) (w : V → ℂ) (hw : IsBoundedShiftWeight D w) :
    cauchyDualWeight D hD w hw u =
      w u / ((‖weightedShift D hD w hw (lp.single 2 (treeParent D hD u) 1)‖ ^ 2 : ℝ) : ℂ) := by
  rw [cauchyDualWeight_def, ite_eq_right hu]

theorem cauchyDualWeight_of_adj [DecidableEq V] (D : Digraph V) {r v u : V}
    (hD : IsRootedDirectedTree D r) (hvu : D.Adj v u)
    (w : V → ℂ) (hw : IsBoundedShiftWeight D w) :
    cauchyDualWeight D hD w hw u =
      w u / ((‖weightedShift D hD w hw (lp.single 2 v 1)‖ ^ 2 : ℝ) : ℂ) := by
  rw [cauchyDualWeight_of_ne D hD (hD.ne_root_of_adj hvu), hD.treeParent_eq_of_adj hvu]

/-- When `S_w` has a continuous left inverse, its Cauchy dual weights satisfy
`IsBoundedShiftWeight D`. -/
theorem isBoundedShiftWeight_cauchyDualWeight (D : Digraph V) {r : V}
    (hD : IsRootedDirectedTree D r) (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
    (hleft : (weightedShift D hD w hw).HasLeftInverse) :
    IsBoundedShiftWeight D (cauchyDualWeight D hD w hw) := by classical
  obtain ⟨c, hc, hbound⟩ := (hasLeftInverse_weightedShift_iff D hD w hw).mp hleft
  refine ⟨fun v ↦ ?_, ⟨(c ^ 2)⁻¹, ?_⟩⟩
  · simp_rw [cauchyDualWeight_norm_sq_eq D hD w hw v]; exact (hw.1 v).mul_right _
  · rintro _ ⟨v, rfl⟩; dsimp only
    rw [tsum_cauchyDualWeight_norm_sq D hD w hw v (hc.trans_le (hbound v))]
    exact inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hbound v) 2)
section DualOps
variable (D : Digraph V) {r : V} (hD : IsRootedDirectedTree D r)
  (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
  (hleft : (weightedShift D hD w hw).HasLeftInverse)
/-- The **Cauchy dual weighted shift** `S'_w = S_{w'}` of a left-invertible weighted shift `S_w`. -/
noncomputable def cauchyDualShift : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  weightedShift D hD (cauchyDualWeight D hD w hw)
    (isBoundedShiftWeight_cauchyDualWeight D hD w hw hleft)

/-- Operator formula for the Cauchy dual shift: `S' = S ∘L Ring.inverse (S† ∘L S)`. -/
theorem cauchyDualShift_eq_comp_ringInverse : cauchyDualShift D hD w hw hleft =
      (weightedShift D hD w hw).comp
        (Ring.inverse ((weightedShift D hD w hw).adjoint.comp (weightedShift D hD w hw))) := by
  classical
  set S := weightedShift D hD w hw; set G := S.adjoint.comp S
  obtain ⟨c, hc, hbound⟩ := (hasLeftInverse_weightedShift_iff D hD w hw).mp hleft
  refine lp_ext_single fun v ↦ ?_; set α : ℂ := ((‖S (lp.single 2 v 1)‖ ^ 2 : ℝ) : ℂ)
  have hGe : G (lp.single 2 v 1) = α • lp.single 2 v 1 := by
    simpa [G, α, pow_one] using adjoint_pow_weightedShift_pow_single D hD w hw 1 v
  have hα : α ≠ 0 := by dsimp only [α]; exact_mod_cast (sq_pos_of_pos (hc.trans_le (hbound v))).ne'
  have hinv_e : Ring.inverse G (lp.single 2 v 1) = α⁻¹ • lp.single 2 v 1 := by
    have hcancel := DFunLike.congr_fun
      (Ring.inverse_mul_cancel G
        (ContinuousLinearMap.HasLeftInverse.isUnit_adjoint_comp_self hleft))
      (lp.single 2 v 1)
    rw [_root_.ContinuousLinearMap.mul_def, _root_.ContinuousLinearMap.comp_apply, hGe,
      map_smul] at hcancel
    have h2 := congrArg (α⁻¹ • ·) hcancel; rwa [inv_smul_smul₀ hα] at h2
  rw [_root_.ContinuousLinearMap.comp_apply, hinv_e, map_smul]; ext u
  rw [cauchyDualShift, weightedShift_single_apply, lp.coeFn_smul, Pi.smul_apply,
    weightedShift_single_apply]
  by_cases huv : D.Adj v u
  · rw [ite_eq_left huv, ite_eq_left huv, cauchyDualWeight_of_adj D hD huv]
    exact div_eq_inv_mul (w u) α
  · simp [ite_eq_right huv]

/-- Unit-inverse operator formula `S' = S ∘L ↑(u⁻¹)` for the unit `u` of `S† ∘L S`. -/
theorem cauchyDualShift_eq_comp_inv_unit : cauchyDualShift D hD w hw hleft =
      (weightedShift D hD w hw).comp
        (↑((ContinuousLinearMap.HasLeftInverse.isUnit_adjoint_comp_self hleft).unit⁻¹) :
          lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) := by
  rw [cauchyDualShift_eq_comp_ringInverse]; congr 1
  simpa [IsUnit.unit_spec] using
    Ring.inverse_unit (ContinuousLinearMap.HasLeftInverse.isUnit_adjoint_comp_self hleft).unit

/-- Duality relation `(S'_w)† ∘L S_w = .id ℂ _`. -/
@[simp] theorem adjoint_cauchyDualShift_comp_weightedShift :
    (cauchyDualShift D hD w hw hleft).adjoint.comp (weightedShift D hD w hw) =
      _root_.ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) := by
  set S := weightedShift D hD w hw; set G := S.adjoint.comp S
  have hGsa : G.adjoint = G :=
    (_root_.ContinuousLinearMap.isPositive_adjoint_comp_self S).isSelfAdjoint
  have hinv_adj : (Ring.inverse G).adjoint = Ring.inverse G := by
    simpa [_root_.ContinuousLinearMap.star_eq_adjoint, hGsa] using (Ring.inverse_star G).symm
  rw [cauchyDualShift_eq_comp_ringInverse, _root_.ContinuousLinearMap.adjoint_comp, hinv_adj,
    _root_.ContinuousLinearMap.comp_assoc]
  exact Ring.inverse_mul_cancel G
    (ContinuousLinearMap.HasLeftInverse.isUnit_adjoint_comp_self hleft)
end DualOps
/-- Reciprocal basis-norm identity `‖S'_w e_v‖ = ‖S_w e_v‖⁻¹` for all `v : V`. -/
@[simp] theorem norm_cauchyDualShift_single [DecidableEq V] (D : Digraph V) {r : V}
    (hD : IsRootedDirectedTree D r) (w : V → ℂ) (hw : IsBoundedShiftWeight D w)
    (hleft : (weightedShift D hD w hw).HasLeftInverse) (v : V) :
    ‖cauchyDualShift D hD w hw hleft (lp.single 2 v 1)‖ =
      (‖weightedShift D hD w hw (lp.single 2 v 1)‖)⁻¹ := by
  obtain ⟨c, hc, hbound⟩ := (hasLeftInverse_weightedShift_iff D hD w hw).mp hleft
  have hpos := hc.trans_le (hbound v); refine sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
  rw [cauchyDualShift, norm_weightedShift_single_sq, tsum_cauchyDualWeight_norm_sq D hD w hw v hpos,
    inv_pow]
end CauchyDual
end WeightedShift
section CanonicalWitnesses
/-- The unilateral ray digraph `0 → 1 → 2 → ⋯` on `ℕ`. -/
def natRayDigraph : Digraph ℕ where Adj m n := n = m + 1

lemma natRayDigraph_def : natRayDigraph = ⟨fun m n ↦ n = m + 1⟩ := by rfl

@[simp, grind =] theorem natRayDigraph_adj (m n : ℕ) : natRayDigraph.Adj m n ↔ n = m + 1 := .rfl

/-- `natRayDigraph` is a rooted directed tree with root `0`. -/
theorem isRootedDirectedTree_natRayDigraph : IsRootedDirectedTree natRayDigraph 0 := by
  rw [isRootedDirectedTree_iff_forall_reflTransGen]
  refine ⟨fun u hu ↦ by simp at hu, fun n u₁ hu₁ u₂ hu₂ ↦ ?_, fun n ↦ ?_⟩
  · simp only [mem_inNeighborSet_iff, natRayDigraph_adj] at hu₁ hu₂; omega
  · induction n with | zero => exact .refl | succ n ih => exact ih.tail rfl

theorem isLeafless_natRayDigraph : IsLeafless natRayDigraph :=
  isLeafless_iff_outNeighborSet_nonempty.mpr fun m ↦ ⟨m + 1, rfl⟩

theorem isOutLocallyFinite_natRayDigraph : natRayDigraph.IsOutLocallyFinite := fun m ↦
  (Set.finite_singleton (m + 1)).subset fun _ hn ↦ hn

@[simp] theorem treeDepth_natRayDigraph (n : ℕ) : treeDepth natRayDigraph 0 n = n := by
  induction n with
  | zero => exact treeDepth_root _ 0
  | succ n ih => rw [isRootedDirectedTree_natRayDigraph.treeDepth_of_adj rfl, ih]

@[simp] theorem branchingVertices_natRayDigraph : branchingVertices natRayDigraph = ∅ := by
  ext m; simp only [mem_branchingVertices_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, ha, b, hb, hab⟩; exact hab (ha.trans hb.symm)

/-- The unilateral ray `natRayDigraph` has branching index `0`. -/
@[simp] theorem branchingIndex_natRayDigraph : branchingIndex natRayDigraph 0 = 0 :=
  branchingIndex_eq_zero_iff.mpr branchingVertices_natRayDigraph

/-- The full binary tree digraph on `List Bool`, with arcs `xs → b :: xs` for `b : Bool`. -/
def binaryTreeDigraph : Digraph (List Bool) where Adj xs ys := ∃ b : Bool, ys = b :: xs

lemma binaryTreeDigraph_def : binaryTreeDigraph = ⟨fun xs ys ↦ ∃ b : Bool, ys = b :: xs⟩ := by rfl

@[grind =] theorem binaryTreeDigraph_adj (xs ys : List Bool) :
    binaryTreeDigraph.Adj xs ys ↔ ∃ b : Bool, ys = b :: xs := .rfl

/-- `binaryTreeDigraph` is a rooted directed tree with root `[]`. -/
theorem isRootedDirectedTree_binaryTreeDigraph : IsRootedDirectedTree binaryTreeDigraph [] := by
  rw [isRootedDirectedTree_iff_forall_reflTransGen]
  refine ⟨fun xs ⟨b, h⟩ ↦ by simp at h, fun ys xs₁ ⟨b₁, h₁⟩ xs₂ ⟨b₂, h₂⟩ ↦ ?_, fun xs ↦ ?_⟩
  · subst h₁; injection h₂
  · induction xs with | nil => exact .refl | cons b xs ih => exact ih.tail ⟨b, rfl⟩

theorem isLeafless_binaryTreeDigraph : IsLeafless binaryTreeDigraph :=
  isLeafless_iff_outNeighborSet_nonempty.mpr fun xs ↦ ⟨true :: xs, ⟨true, rfl⟩⟩

theorem isOutLocallyFinite_binaryTreeDigraph : binaryTreeDigraph.IsOutLocallyFinite := by
  intro xs; refine ({true :: xs, false :: xs} : Set (List Bool)).toFinite.subset ?_
  rintro ys ⟨b, rfl⟩; cases b <;> simp

@[simp] theorem treeDepth_binaryTreeDigraph (xs : List Bool) :
    treeDepth binaryTreeDigraph [] xs = xs.length := by
  induction xs with
  | nil => exact treeDepth_root _ []
  | cons b xs ih =>
    rw [isRootedDirectedTree_binaryTreeDigraph.treeDepth_of_adj ⟨b, rfl⟩, ih, List.length_cons]

@[simp] theorem branchingVertices_binaryTreeDigraph :
    branchingVertices binaryTreeDigraph = Set.univ := by
  ext xs; simp only [mem_branchingVertices_iff, Set.mem_univ, iff_true]
  exact ⟨true :: xs, ⟨true, rfl⟩, false :: xs, ⟨false, rfl⟩, by simp⟩

/-- Every vertex of `binaryTreeDigraph` branches, so its branching index is `⊤` (`∞`). -/
@[simp] theorem branchingIndex_binaryTreeDigraph : branchingIndex binaryTreeDigraph [] = ⊤ := by
  cases h : branchingIndex binaryTreeDigraph [] with
  | top => rfl
  | coe m =>
    exfalso; have hmem : List.replicate m true ∈ branchingVertices binaryTreeDigraph := by simp
    have hle := le_branchingIndex_of_mem_branchingVertices (r := []) hmem
    rw [h, treeDepth_binaryTreeDigraph, List.length_replicate] at hle; norm_cast at hle; omega
end CanonicalWitnesses
end PaperLib.Digraph
