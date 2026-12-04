module

public import PaperLib.Combinatorics.Hypergraph.CartesianProduct
public import PaperLib.Combinatorics.Hypergraph.EdgeGated
public import PaperLib.Combinatorics.Hypergraph.Wiener

/-!
# Partial Cube-Hypergraphs and Burosch–Ceccherini Characterizations

This module develops edge-gated permanence under binary and indexed Cartesian products, closer-set
convexity of cube-hypergraphs $\mathcal{Q}_k^n$, partial cube-hypergraphs
(`Hypergraph.IsPartialCube`), the Burosch–Ceccherini convexity and $\Theta$-transitivity
characterizations of finite connected $k$-uniform partial cube-hypergraphs, and the embedding of
finite $k$-uniform hypertrees as partial cube-hypergraphs.

## Main declarations

- **Edge-gated products and cube-hypergraphs**: `Hypergraph.IsEdgeGated.boxProd`,
  `Hypergraph.IsEdgeGated.piBoxProd`, `Hypergraph.isEdgeGated_singleEdgeCube`,
  `Hypergraph.isEdgeGated_cubeHypergraph`, `Hypergraph.cubeHypergraph_edgeCloserSet_eq`,
  `Hypergraph.cubeHypergraph_isConvexSet_edgePartition`.
- **Partial cube-hypergraphs**: `Hypergraph.IsPartialCube`, `Hypergraph.isPartialCube_def`,
  `Hypergraph.IsPartialCube.isUniform`, `Hypergraph.IsPartialCube.finite_vertexSet`,
  `Hypergraph.IsPartialCube.isConnected_of_nonempty`, `Hypergraph.IsPartialCube.isEdgeGated`,
  `Hypergraph.IsPartialCube.isConvexSet_edgePartition`, `Hypergraph.IsPartialCube.isLinear`,
  `Hypergraph.Iso.isPartialCube_iff`, `Hypergraph.IsPartialCube.of_isIsometricSubhypergraph`,
  `Hypergraph.isPartialCube_cubeHypergraph`.
- **Burosch–Ceccherini characterizations**: `Hypergraph.isPartialCube_iff_isEdgeGated_and_convex`,
  `Hypergraph.isPartialCube_iff_isEdgeGated_and_theta_trans`,
  `Hypergraph.IsPartialCube.theta_symm`, `Hypergraph.IsPartialCube.theta_trans`,
  `Hypergraph.IsPartialCube.equivalence_theta`,
  `Hypergraph.IsEdgeGated.isConvexSet_edgePartition_of_theta_trans`.
- **Hypertrees as partial cube-hypergraphs**: `Hypergraph.IsHypertree.isEdgeGated`,
  `Hypergraph.IsHypertree.theta_iff_eq`, `Hypergraph.IsHypertree.isPartialCube`.
- **Witnesses**: `Hypergraph.exists_isPartialCube_and_not_isPartialCube`.
-/

namespace Hypergraph

section CubeProperties

variable {V W : Type*}

/-- The Cartesian (box) product of two connected edge-gated hypergraphs is edge-gated. -/
public theorem IsEdgeGated.boxProd {G : Hypergraph V} {H : Hypergraph W}
    (hGconn : G.IsConnected) (hHconn : H.IsConnected)
    (hG : G.IsEdgeGated) (hH : H.IsEdgeGated) : (G.boxProd H).IsEdgeGated := by
  rintro f (⟨e, he, w, hw, rfl⟩ | ⟨v, hv, e', he', rfl⟩) ⟨x, y⟩ ⟨hx, hy⟩
  · obtain ⟨g, hg⟩ := hG e he x hx
    refine ⟨(g, w), ⟨hg.mem, rfl⟩, boxProd_vertReachable_iff.mpr ⟨hg.vertReachable, hHconn.2 hy hw⟩,
      ?_⟩
    intro ⟨a, b⟩ ⟨ha, hb⟩ hne
    simp only [Set.mem_singleton_iff] at hb; subst hb
    have hag : a ≠ g := fun h ↦ hne (Prod.ext h rfl)
    rw [boxProd_edist ⟨hx, hy⟩ ⟨G.mem_vertexSet_of_mem_edgeSet he ha, hw⟩,
      boxProd_edist ⟨hx, hy⟩ ⟨G.mem_vertexSet_of_mem_edgeSet he hg.mem, hw⟩,
      hg.edist_eq_add_one ha hag]
    ac_rfl
  · obtain ⟨g, hg⟩ := hH e' he' y hy
    refine ⟨(v, g), ⟨rfl, hg.mem⟩, boxProd_vertReachable_iff.mpr ⟨hGconn.2 hx hv, hg.vertReachable⟩,
      ?_⟩
    intro ⟨a, b⟩ ⟨ha, hb⟩ hne
    simp only [Set.mem_singleton_iff] at ha; subst ha
    have hbg : b ≠ g := fun h ↦ hne (Prod.ext rfl h)
    rw [boxProd_edist ⟨hx, hy⟩ ⟨hv, H.mem_vertexSet_of_mem_edgeSet he' hb⟩,
      boxProd_edist ⟨hx, hy⟩ ⟨hv, H.mem_vertexSet_of_mem_edgeSet he' hg.mem⟩,
      hg.edist_eq_add_one hb hbg]
    ac_rfl

/-- Over a finite index type, the indexed Cartesian product of connected edge-gated hypergraphs is
edge-gated. -/
public theorem IsEdgeGated.piBoxProd {ι : Type*} {β : ι → Type*} [Finite ι]
    {H : ∀ i, Hypergraph (β i)} (hconn : ∀ i, (H i).IsConnected)
    (hEG : ∀ i, (H i).IsEdgeGated) : (Hypergraph.piBoxProd H).IsEdgeGated := by
  classical
  let _ := Fintype.ofFinite ι
  have hpiConn : (Hypergraph.piBoxProd H).IsConnected := IsConnected.piBoxProd hconn
  rintro f ⟨i, x, e, hx, he, rfl⟩ z hz
  obtain ⟨g, hg⟩ := hEG i e he (z i) (hz i (Set.mem_univ i))
  let w : ∀ j, β j := Function.update x i g
  have hw_mem : w ∈ {y | y i ∈ e ∧ ∀ j, j ≠ i → y j = x j} :=
    ⟨by simpa [w] using hg.mem, fun j hj ↦ by simp [w, hj]⟩
  have hwV : w ∈ V(Hypergraph.piBoxProd H) :=
    (Hypergraph.piBoxProd H).mem_vertexSet_of_mem_edgeSet ⟨i, x, e, hx, he, rfl⟩ hw_mem
  refine ⟨w, (hpiConn.isGateInEdge_iff_dist ⟨i, x, e, hx, he, rfl⟩ hz).mpr ⟨hw_mem, ?_⟩⟩
  intro a ha hne
  have haV : a ∈ V(Hypergraph.piBoxProd H) :=
    (Hypergraph.piBoxProd H).mem_vertexSet_of_mem_edgeSet ⟨i, x, e, hx, he, rfl⟩ ha
  have hai_ne : a i ≠ g := fun heq ↦ hne <| funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [w] using heq
    · simp [w, hji, ha.2 j hji]
  rw [piBoxProd_dist hconn hz haV, piBoxProd_dist hconn hz hwV,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (H j).dist (z j) (a j) =
      ∑ j ∈ Finset.univ.erase i, (H j).dist (z j) (w j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hji := Finset.ne_of_mem_erase hj
      simp [w, hji, ha.2 j hji]
  have hi_eq : (H i).dist (z i) (a i) = (H i).dist (z i) (w i) + 1 := by
    simpa [w] using hg.dist_eq_add_one ha.1 hai_ne
  omega

/-- For `1 ≤ k`, the single-hyperedge cube `singleEdgeCube k` is edge-gated. -/
public theorem isEdgeGated_singleEdgeCube {k : ℕ} (hk : 1 ≤ k) :
    (singleEdgeCube k).IsEdgeGated := by
  intro e he x _
  obtain ⟨-, rfl⟩ := mem_singleEdgeCube_edgeSet_iff.mp he
  exact ⟨x, isGateInEdge_self_of_mem (mem_singleEdgeCube_edgeSet_iff.mpr ⟨hk, rfl⟩)
    (Set.mem_univ x)⟩

/-- For `1 ≤ k`, every $k$-uniform $n$-dimensional cube-hypergraph `cubeHypergraph k n` is
edge-gated. -/
public theorem isEdgeGated_cubeHypergraph {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (cubeHypergraph k n).IsEdgeGated := by
  rw [cubeHypergraph_eq_piBoxProd hk n]
  exact IsEdgeGated.piBoxProd (fun _ ↦ isConnected_singleEdgeCube hk)
    (fun _ ↦ isEdgeGated_singleEdgeCube hk)

/-- For `2 ≤ k`, in `cubeHypergraph k n`, the edge-relative closer set of a vertex `a` on a
combinatorial line `e = cubeLineEdge k n i x` is the coordinate hyperplane `{y | y i = a i}`. -/
theorem cubeHypergraph_edgeCloserSet_eq {k n : ℕ} (hk : 2 ≤ k) {i : Fin n}
    {x a : Fin n → Fin k} (ha : a ∈ cubeLineEdge k n i x) :
    (cubeHypergraph k n).edgeCloserSet a (cubeLineEdge k n i x) = {y | y i = a i} := by
  have hk1 : 1 ≤ k := by omega
  have he : cubeLineEdge k n i x ∈ E(cubeHypergraph k n) :=
    mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk1, i, x, rfl⟩
  have hconn := isConnected_cubeHypergraph hk1 n
  ext y
  rw [hconn.mem_edgeCloserSet_iff_dist he ha]
  simp only [cubeHypergraph_vertexSet, Set.mem_univ, true_and, Set.mem_ofPred_eq,
    cubeHypergraph_dist_eq_hammingDist hk1 n]
  have hdiff : ∀ b ∈ cubeLineEdge k n i x,
      hammingDist y b =
        (if y i ≠ b i then 1 else 0) +
          ∑ j ∈ Finset.univ.erase i, if y j ≠ x j then 1 else 0 := fun b hb ↦ by
    rw [hammingDist, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hb j (Finset.ne_of_mem_erase hj)]
  constructor
  · intro hlt
    by_contra hne
    let b : Fin n → Fin k := Function.update a i (y i)
    have hb_mem : b ∈ cubeLineEdge k n i x := fun j hj ↦ by
      simp [b, hj, ha j hj]
    have hba : b ≠ a := fun h ↦ hne (by simpa [b] using congrFun h i)
    have h1 := hlt b hb_mem hba
    rw [hdiff a ha, hdiff b hb_mem] at h1
    simp only [b, Function.update_self, ne_eq, not_true_eq_false, ↓reduceIte, hne,
      not_false_eq_true] at h1
    omega
  · intro hyi b hb hba
    have hbi : b i ≠ a i := fun heq ↦ hba <| funext fun j ↦ by
      by_cases hji : j = i
      · exact hji ▸ heq
      · exact (hb j hji).trans (ha j hji).symm
    rw [hdiff a ha, hdiff b hb, hyi]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hbi.symm, not_false_eq_true]
    omega

/-- For `2 ≤ k`, every closer-vertex partition block of every hyperedge in `cubeHypergraph k n`
is metrically convex. -/
theorem cubeHypergraph_isConvexSet_edgePartition {k n : ℕ} (hk : 2 ≤ k) :
    ∀ e ∈ E(cubeHypergraph k n), ∀ A ∈ (cubeHypergraph k n).edgePartition e,
      (cubeHypergraph k n).IsConvexSet A := by
  have hk1 : 1 ≤ k := by omega
  have hconn := isConnected_cubeHypergraph hk1 n
  intro e he A hA
  obtain ⟨-, i, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
  obtain ⟨a, ha, rfl⟩ := mem_edgePartition_iff.mp hA
  rw [cubeHypergraph_edgeCloserSet_eq hk ha, hconn.isConvexSet_iff_dist]
  refine ⟨Set.subset_univ _, fun u hu v hv z _ hsum ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hu hv ⊢
  simp only [cubeHypergraph_dist_eq_hammingDist hk1 n, hammingDist, Finset.card_filter] at hsum
  have htri : ∀ j : Fin n,
      (if u j ≠ v j then (1 : ℕ) else 0) ≤
        (if u j ≠ z j then 1 else 0) + (if z j ≠ v j then 1 else 0) := fun j ↦ by
    by_cases h1 : u j = z j <;> by_cases h2 : z j = v j <;> by_cases h3 : u j = v j <;>
      simp_all
  by_contra hzi
  have hi_strict : (if u i ≠ v i then (1 : ℕ) else 0) <
      (if u i ≠ z i then 1 else 0) + (if z i ≠ v i then 1 else 0) := by
    have hzv : z i ≠ v i := fun h ↦ hzi (h.trans hv)
    have huv : u i = v i := hu.trans hv.symm
    simp [hzv, huv]
  have hsum_lt : ∑ j : Fin n, (if u j ≠ v j then (1 : ℕ) else 0) <
      ∑ j : Fin n, ((if u j ≠ z j then 1 else 0) + (if z j ≠ v j then 1 else 0)) :=
    Finset.sum_lt_sum (fun j _ ↦ htri j) ⟨i, Finset.mem_univ i, hi_strict⟩
  rw [Finset.sum_add_distrib] at hsum_lt
  omega

end CubeProperties

section PartialCube

variable {V W : Type*}

/-- A hypergraph `H` is a *`k`-uniform partial cube-hypergraph* (`H.IsPartialCube k`) if `H`
isometrically embeds into `cubeHypergraph k n` for some dimension `n : ℕ`. -/
def IsPartialCube (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ n : ℕ, H.IsIsometricEmb (cubeHypergraph k n)

/-- Definitional unfolding of `Hypergraph.IsPartialCube`. -/
lemma isPartialCube_def (H : Hypergraph V) (k : ℕ) :
    H.IsPartialCube k ↔ ∃ n : ℕ, H.IsIsometricEmb (cubeHypergraph k n) := Iff.rfl

/-- Every cube-hypergraph `cubeHypergraph k n` is a partial cube-hypergraph. -/
theorem isPartialCube_cubeHypergraph (k n : ℕ) : (cubeHypergraph k n).IsPartialCube k :=
  ⟨n, (Iso.refl _).isIsometricEmb⟩

/-- Every `k`-partial cube-hypergraph (`1 ≤ k`) is `k`-uniform. -/
theorem IsPartialCube.isUniform {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : H.IsPartialCube k) : H.IsUniform k := by
  obtain ⟨n, H', hH'iso, ⟨φ⟩⟩ := h
  exact φ.isUniform_iff.mpr fun e he ↦ isUniform_cubeHypergraph hk n e (hH'iso.1.2 he)

/-- Every partial cube-hypergraph has a finite vertex set. -/
theorem IsPartialCube.finite_vertexSet {H : Hypergraph V} {k : ℕ} (h : H.IsPartialCube k) :
    V(H).Finite := by
  obtain ⟨n, H', -, ⟨φ⟩⟩ := h
  have : Finite V(H') := Set.finite_coe_iff.mpr (Set.toFinite _)
  exact Set.finite_coe_iff.mp (Finite.of_equiv V(H') φ.toEquiv.symm)

/-- Every nonempty partial cube-hypergraph (`1 ≤ k`) is connected. -/
theorem IsPartialCube.isConnected_of_nonempty {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : H.IsPartialCube k) (hne : V(H).Nonempty) : H.IsConnected := by
  obtain ⟨n, H', hH'iso, ⟨φ⟩⟩ := h
  have hne' : V(H').Nonempty := let ⟨v, hv⟩ := hne; ⟨φ.toEquiv ⟨v, hv⟩, (φ.toEquiv ⟨v, hv⟩).2⟩
  exact φ.isConnected_iff.mpr
    (hH'iso.isConnected_of_isConnected hne' (isConnected_cubeHypergraph hk n))

/-- Every partial cube-hypergraph (`1 ≤ k`) is edge-gated. -/
theorem IsPartialCube.isEdgeGated {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : H.IsPartialCube k) : H.IsEdgeGated := by
  obtain ⟨n, H', hH'iso, ⟨φ⟩⟩ := h
  exact φ.isEdgeGated_iff.mpr
    ((isEdgeGated_cubeHypergraph hk n).of_isIsometricSubhypergraph hH'iso)

/-- Every partial cube-hypergraph (`1 ≤ k`) is linear. -/
theorem IsPartialCube.isLinear {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : H.IsPartialCube k) : H.IsLinear :=
  (h.isEdgeGated hk).isLinear

/-- Hypergraph isomorphisms preserve `Hypergraph.IsPartialCube`. -/
theorem Iso.isPartialCube_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) {k : ℕ} :
    G.IsPartialCube k ↔ H.IsPartialCube k :=
  ⟨fun ⟨n, h⟩ ↦ ⟨n, φ.symm.isIsometricEmb.trans h⟩,
   fun ⟨n, h⟩ ↦ ⟨n, φ.isIsometricEmb.trans h⟩⟩

/-- Every isometric subhypergraph of a partial cube-hypergraph is a partial cube-hypergraph. -/
theorem IsPartialCube.of_isIsometricSubhypergraph {H' H : Hypergraph V} {k : ℕ}
    (hiso : H'.IsIsometricSubhypergraph H) (hH : H.IsPartialCube k) : H'.IsPartialCube k :=
  let ⟨n, h⟩ := hH; ⟨n, hiso.isIsometricEmb.trans h⟩

private theorem iso_isConvexSet_mapSet {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {X : Set V} (hX : G.IsConvexSet X) : H.IsConvexSet (φ.mapSet X) := by
  refine ⟨φ.mapSet_subset_vertexSet X, fun u hu v hv hr z hz hsum ↦ ?_⟩
  obtain ⟨huH, huG⟩ := φ.mem_mapSet_iff.mp hu
  obtain ⟨hvH, hvG⟩ := φ.mem_mapSet_iff.mp hv
  let u' : V(G) := φ.toEquiv.symm ⟨u, huH⟩
  let v' : V(G) := φ.toEquiv.symm ⟨v, hvH⟩
  let z' : V(G) := φ.toEquiv.symm ⟨z, hz⟩
  have hu_eq : (φ.toEquiv u' : W) = u := congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)
  have hv_eq : (φ.toEquiv v' : W) = v := congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)
  have hz_eq : (φ.toEquiv z' : W) = z := congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)
  have hsum' : G.edist u' z' + G.edist z' v' = G.edist u' v' := by
    rw [← φ.edist_eq u' z', ← φ.edist_eq z' v', ← φ.edist_eq u' v', hu_eq, hv_eq, hz_eq]
    exact hsum
  have hr' : G.VertReachable u' v' := φ.vertReachable_iff.mp (by rw [hu_eq, hv_eq]; exact hr)
  exact φ.mem_mapSet_iff.mpr ⟨hz, hX.2 u'.1 huG v'.1 hvG hr' z'.1 z'.2 hsum'⟩

private theorem isConvexSet_edgePartition_of_isIsometricSubhypergraph {H' H : Hypergraph V}
    (hiso : H'.IsIsometricSubhypergraph H)
    (hconv : ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A) :
    ∀ e ∈ E(H'), ∀ A ∈ H'.edgePartition e, H'.IsConvexSet A := by
  intro e he A hA
  obtain ⟨a, ha, rfl⟩ := mem_edgePartition_iff.mp hA
  have hconvH := hconv e (hiso.1.2 he) (H.edgeCloserSet a e) (H.edgeCloserSet_mem_edgePartition ha)
  have heq : H'.edgeCloserSet a e = H.edgeCloserSet a e ∩ V(H') := by
    ext z
    simp only [mem_edgeCloserSet_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨hz', hlt⟩ ↦ ⟨⟨hiso.1.1 hz', fun b hb hne ↦ ?_⟩, hz'⟩,
      fun ⟨⟨_, hlt⟩, hz'⟩ ↦ ⟨hz', fun b hb hne ↦ ?_⟩⟩
    · rw [← hiso.2 z hz' a (H'.mem_vertexSet_of_mem_edgeSet he ha),
        ← hiso.2 z hz' b (H'.mem_vertexSet_of_mem_edgeSet he hb)]
      exact hlt b hb hne
    · rw [hiso.2 z hz' a (H'.mem_vertexSet_of_mem_edgeSet he ha),
        hiso.2 z hz' b (H'.mem_vertexSet_of_mem_edgeSet he hb)]
      exact hlt b hb hne
  rw [heq]
  refine ⟨Set.inter_subset_right, fun u hu v hv hr z hz hsum ↦ ⟨?_, hz⟩⟩
  have hsumH : H.edist u z + H.edist z v = H.edist u v := by
    rw [← hiso.2 u hu.2 z hz, ← hiso.2 z hz v hv.2, ← hiso.2 u hu.2 v hv.2]; exact hsum
  exact hconvH.2 u hu.1 v hv.1 (hr.of_isSubhypergraph hiso.1) z (hiso.1.1 hz) hsumH

/-- Every closer-vertex partition block of every hyperedge in a partial cube-hypergraph (`2 ≤ k`)
is metrically convex. -/
theorem IsPartialCube.isConvexSet_edgePartition {H : Hypergraph V} {k : ℕ} (hk : 2 ≤ k)
    (h : H.IsPartialCube k) :
    ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A := by
  obtain ⟨n, H', hH'iso, ⟨φ⟩⟩ := h
  have hconv' := isConvexSet_edgePartition_of_isIsometricSubhypergraph hH'iso
    (cubeHypergraph_isConvexSet_edgePartition hk)
  intro e he A hA
  have heV : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet he
  have hA_in : φ.mapSet A ∈ H'.edgePartition (φ.mapSet e) := by
    rw [φ.edgePartition_eq heV]; exact ⟨A, hA, rfl⟩
  have hAV : A ⊆ V(H) := by
    obtain ⟨a, -, rfl⟩ := mem_edgePartition_iff.mp hA; exact H.edgeCloserSet_subset_vertexSet a e
  have hconvA := iso_isConvexSet_mapSet φ.symm (hconv' (φ.mapSet e) (φ.mapSet_mem_edgeSet he)
    (φ.mapSet A) hA_in)
  rwa [φ.symm_mapSet_mapSet hAV] at hconvA

/-! ### Core construction: edge-gated + transitive $\Theta$ implies partial cube-hypergraph -/

private lemma gate_eq_of_mem_edge_not_theta {H : Hypergraph V} {k : ℕ}
    (hEG : H.IsEdgeGated) (hu : H.IsUniform k)
    {e f : Set V} (he : e ∈ E(H)) (hf : f ∈ E(H)) (hnot : ¬ H.Theta e f)
    {u v g : V} (hu_f : u ∈ f) (hv_f : v ∈ f) (hg : H.IsGateInEdge u e g) :
    H.IsGateInEdge v e g := by
  rcases hEG.edge_inter_edgeCloserSet_dichotomy he hf with huniq | ⟨a, ha, hsub⟩
  · exact (hnot ((hEG.theta_iff_forall_existsUnique_of_isUniform hu he hf).mpr huniq)).elim
  · have hug : g = a := hg.unique ((hEG.mem_edgeCloserSet_iff_isGateInEdge he ha).mp (hsub hu_f))
    exact hug ▸ (hEG.mem_edgeCloserSet_iff_isGateInEdge he ha).mp (hsub hv_f)

private lemma gate_ne_of_theta {H : Hypergraph V} {k : ℕ}
    (hEG : H.IsEdgeGated) (hu : H.IsUniform k)
    {e f : Set V} (hθ : H.Theta e f)
    {u v gu gv : V} (hu_f : u ∈ f) (hv_f : v ∈ f) (huv : u ≠ v)
    (hgu : H.IsGateInEdge u e gu) (hgv : H.IsGateInEdge v e gv) : gu ≠ gv := by
  intro heq; subst heq
  have huniq := (hEG.theta_iff_forall_existsUnique_of_isUniform hu hθ.mem_left hθ.mem_right).mp hθ
    gu hgu.mem
  exact huv (huniq.unique
    ⟨hu_f, (hEG.mem_edgeCloserSet_iff_isGateInEdge hθ.mem_left hgu.mem).mpr hgu⟩
    ⟨hv_f, (hEG.mem_edgeCloserSet_iff_isGateInEdge hθ.mem_left hgu.mem).mpr hgv⟩)

private lemma walk_tail_eq_dist {H : Hypergraph V} {a b c : V} {e : Set V}
    (he : e ∈ E(H)) (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) (p : H.Walk b c)
    (hlen : (Walk.cons e he ha hb hab p).length = H.dist a c) :
    p.length = H.dist b c := by
  refine le_antisymm ?_ (H.dist_le_walk_length p)
  have htri := H.dist_triangle_of_vertReachable
    (VertReachable.of_mem_edgeSet he ha hb) p.vertReachable
  rw [dist_eq_one_iff.mpr ⟨hab, e, he, ha, hb⟩] at htri
  simp only [Walk.length_cons] at hlen
  omega

private lemma shortest_walk_not_theta_head {H : Hypergraph V} {k : ℕ}
    (hEG : H.IsEdgeGated) (hu : H.IsUniform k) :
    ∀ {a b c : V} {e : Set V} (he : e ∈ E(H)) (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b)
      (p : H.Walk b c), (Walk.cons e he ha hb hab p).length = H.dist a c →
      ∀ f ∈ p.edges, ¬ H.Theta e f := by
  intro a b c e he ha hb hab p hlen f hf hθ
  have hgen : ∀ {x y : V} (q : H.Walk x y) (g : V),
      H.IsGateInEdge x e g → (∀ f' ∈ q.edges, ¬ H.Theta e f') →
      H.IsGateInEdge y e g := by
    intro x y q g hgx hno
    induction q with
    | nil _ => exact hgx
    | cons e' he' hx' hy' _ r ih =>
      exact ih (gate_eq_of_mem_edge_not_theta hEG hu he he'
        (hno e' List.mem_cons_self) hx' hy' hgx)
        fun f' hf' ↦ hno f' (List.mem_cons_of_mem _ hf')
  have hfirst : ∀ {x y : V} (q : H.Walk x y), (∃ f ∈ q.edges, H.Theta e f) →
      ∃ (z w : V) (f' : Set V) (hf' : f' ∈ E(H)) (_ : z ∈ f') (_ : w ∈ f') (_ : z ≠ w)
        (q₁ : H.Walk x z) (q₂ : H.Walk w y),
        H.Theta e f' ∧ (∀ g ∈ q₁.edges, ¬ H.Theta e g) ∧
          q₁.length + 1 + q₂.length = q.length := by
    intro x y q hex
    induction q with
    | nil _ => obtain ⟨_, h, _⟩ := hex; simp at h
    | @cons u v _ e' he' hu' hv' huv' r ih =>
      by_cases hθ' : H.Theta e e'
      · exact ⟨u, v, e', he', hu', hv', huv', .nil (H.mem_vertexSet_of_mem_edgeSet he' hu'), r,
          hθ', by simp, by simp; omega⟩
      · obtain ⟨f₀, hf₀, hθ₀⟩ := hex
        have hf₀' : f₀ ∈ r.edges := (List.mem_cons.mp hf₀).resolve_left fun h ↦ hθ' (h ▸ hθ₀)
        obtain ⟨z, w, f', hf', hz, hw, hzw, q₁, q₂, hθf, hno, hqlen⟩ := ih ⟨f₀, hf₀', hθ₀⟩
        refine ⟨z, w, f', hf', hz, hw, hzw, .cons e' he' hu' hv' huv' q₁, q₂, hθf, ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact hθ'
          · exact hno g hg'
        · simp only [Walk.length_cons]; omega
  obtain ⟨z, w, f', hf', hz, hw, hzw, q₁, q₂, hθf, hno, hqlen⟩ := hfirst p ⟨f, hf, hθ⟩
  have hgz : H.IsGateInEdge z e b := hgen q₁ b (isGateInEdge_self_of_mem he hb) hno
  obtain ⟨gw, hgw⟩ := hEG e he w (H.mem_vertexSet_of_mem_edgeSet hf' hw)
  have hgbw : b ≠ gw := gate_ne_of_theta hEG hu hθf hz hw hzw hgz hgw
  have hd_aw_le : H.dist a w ≤ H.dist b z + 1 := by
    have h2 : H.dist w b = H.dist w gw + 1 := hgw.dist_eq_add_one hb hgbw
    have h3 : H.dist w a ≤ H.dist w gw + 1 := by
      by_cases hga : a = gw
      · subst hga; omega
      · rw [hgw.dist_eq_add_one ha hga]
    have hbw : H.dist b w ≤ H.dist b z + 1 :=
      H.dist_le_add_one_of_adj hgz.vertReachable.symm ⟨f', hf', hz, hw⟩
    rw [H.dist_comm b w] at hbw
    rw [H.dist_comm a w]
    omega
  have hd_ac_le : H.dist a c ≤ q₁.length + 1 + q₂.length := by
    have htri := H.dist_triangle_of_vertReachable
      ((VertReachable.of_mem_edgeSet he ha hb).trans (q₁.vertReachable.trans
        (VertReachable.of_mem_edgeSet hf' hz hw))) q₂.vertReachable
    have hbz : H.dist b z ≤ q₁.length := H.dist_le_walk_length q₁
    have hwc : H.dist w c ≤ q₂.length := H.dist_le_walk_length q₂
    omega
  simp only [Walk.length_cons] at hlen
  omega

private lemma shortest_walk_pairwise_not_theta {H : Hypergraph V} {k : ℕ}
    (hEG : H.IsEdgeGated) (hu : H.IsUniform k) :
    ∀ {u v : V} (w : H.Walk u v), w.length = H.dist u v →
      w.edges.Pairwise fun e₁ e₂ ↦ ¬ H.Theta e₁ e₂
  | _, _, .nil _, _ => List.Pairwise.nil
  | _, _, .cons e he hu' hv' huv p, hlen => by
    refine List.pairwise_cons.mpr ⟨shortest_walk_not_theta_head hEG hu he hu' hv' huv p hlen,
      shortest_walk_pairwise_not_theta hEG hu p
        (walk_tail_eq_dist he hu' hv' huv p hlen)⟩

private noncomputable def imageHypergraph {H : Hypergraph V} {W : Type*} (φ : V(H) → W) :
    Hypergraph W where
  vertexSet := Set.range φ
  edgeSet := {f | ∃ e ∈ E(H), f = φ '' (Subtype.val ⁻¹' e)}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨v, rfl⟩

private noncomputable def imageHypergraphIso {H : Hypergraph V} {W : Type*} {φ : V(H) → W}
    (hφ_inj : Function.Injective φ) : H.Iso (imageHypergraph φ) := by
  let eqv : V(H) ≃ V(imageHypergraph φ) := Equiv.ofBijective (fun v ↦ ⟨φ v, ⟨v, rfl⟩⟩)
    ⟨fun u v h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩⟩
  have hmap_eq : ∀ s : Set V,
      Subtype.val '' (eqv '' (Subtype.val ⁻¹' s)) = φ '' (Subtype.val ⁻¹' s) := fun s ↦ by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, ⟨v, hv, h1⟩, h2⟩ ↦ ⟨v, hv, h2 ▸ congrArg Subtype.val h1⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨eqv v, ⟨v, hv, rfl⟩, h⟩⟩
  exact Iso.ofBijectiveEdges eqv
    (fun e he ↦ ⟨e, he, by rw [Hypergraph.mapSet_def, hmap_eq e]⟩)
    (by
      rintro _ ⟨e, he, rfl⟩
      convert he using 1; ext v
      simp only [Hypergraph.mapSet_def, Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨x, ⟨y, hy, h1⟩, h2⟩ ↦ ?_, fun hv ↦ ?_⟩
      · obtain ⟨w, hw, hwy⟩ := hy
        have hwy' : y = eqv w := Subtype.ext hwy.symm
        have hvw : eqv.symm y = w := by rw [hwy', eqv.symm_apply_apply]
        have hxw : x = w := h1.symm.trans hvw
        rw [← h2, hxw]; exact hw
      · have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hv
        exact ⟨⟨v, hvV⟩, ⟨eqv ⟨v, hvV⟩, ⟨⟨v, hvV⟩, hv, rfl⟩, eqv.symm_apply_apply _⟩, rfl⟩)

private lemma hammingDist_le_walk_length_of_step {H : Hypergraph V} {k m : ℕ}
    (idxOf : E(H) → Fin m) (φ : V(H) → (Fin m → Fin k))
    (hφ_step_eq : ∀ {e : E(H)} {u v : V(H)}, u.1 ∈ e.1 → v.1 ∈ e.1 →
      ∀ {i : Fin m}, i ≠ idxOf e → φ u i = φ v i) :
    ∀ {u v : V} (w : H.Walk u v),
      hammingDist (φ ⟨u, w.start_mem⟩) (φ ⟨v, w.end_mem⟩) ≤ w.length
  | _, _, .nil _ => by simp
  | x, z, .cons e he hx hy hxy p => by
    have h1 : hammingDist (φ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩)
        (φ ⟨_, p.start_mem⟩) ≤ 1 := by
      rw [hammingDist]
      have hsub : Finset.univ.filter (fun i ↦
          φ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩ i ≠ φ ⟨_, p.start_mem⟩ i) ⊆
          {idxOf ⟨e, he⟩} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_singleton]
        by_contra hne
        exact hi.2 (hφ_step_eq (e := ⟨e, he⟩) hx hy hne)
      exact (Finset.card_le_card hsub).trans (by simp)
    calc hammingDist (φ ⟨x, _⟩) (φ ⟨z, _⟩)
        ≤ hammingDist (φ ⟨x, _⟩) (φ ⟨_, p.start_mem⟩) +
            hammingDist (φ ⟨_, p.start_mem⟩) (φ ⟨z, _⟩) := hammingDist_triangle _ _ _
      _ ≤ 1 + p.length :=
        Nat.add_le_add h1 (hammingDist_le_walk_length_of_step idxOf φ hφ_step_eq p)
      _ = (Walk.cons e he hx hy hxy p).length := by simp [Nat.add_comm]

private lemma walk_coord_const_of_notMem {H : Hypergraph V} {k m : ℕ}
    (idxOf : E(H) → Fin m) (φ : V(H) → (Fin m → Fin k))
    (hφ_step_eq : ∀ {e : E(H)} {u v : V(H)}, u.1 ∈ e.1 → v.1 ∈ e.1 →
      ∀ {i : Fin m}, i ≠ idxOf e → φ u i = φ v i) :
    ∀ {u v : V} (w : H.Walk u v) (i : Fin m),
      (∀ e ∈ w.edges, ∀ he : e ∈ E(H), idxOf ⟨e, he⟩ ≠ i) →
      φ ⟨u, w.start_mem⟩ i = φ ⟨v, w.end_mem⟩ i
  | _, _, .nil _, _, _ => rfl
  | x, _, .cons e he hx hy _ p, i, hno => by
    have h1 : φ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩ i = φ ⟨_, p.start_mem⟩ i :=
      hφ_step_eq (e := ⟨e, he⟩) hx hy (Ne.symm (hno e List.mem_cons_self he))
    exact h1.trans (walk_coord_const_of_notMem idxOf φ hφ_step_eq p i
      fun f hf hfE ↦ hno f (List.mem_cons_of_mem _ hf) hfE)

private lemma exists_diff_coords_of_pairwise_not_theta {H : Hypergraph V} {k m : ℕ}
    (idxOf : E(H) → Fin m) (φ : V(H) → (Fin m → Fin k))
    (hidx_theta : ∀ {e f : E(H)}, idxOf e = idxOf f → H.Theta e.1 f.1)
    (hφ_step_eq : ∀ {e : E(H)} {u v : V(H)}, u.1 ∈ e.1 → v.1 ∈ e.1 →
      ∀ {i : Fin m}, i ≠ idxOf e → φ u i = φ v i)
    (hφ_step_ne : ∀ {e : E(H)} {u v : V(H)}, u.1 ∈ e.1 → v.1 ∈ e.1 →
      u ≠ v → φ u (idxOf e) ≠ φ v (idxOf e)) :
    ∀ {a b : V} (q : H.Walk a b), (q.edges.Pairwise fun e₁ e₂ ↦ ¬ H.Theta e₁ e₂) →
      ∃ S : Finset (Fin m), S.card = q.length ∧
        (∀ i ∈ S, ∃ e ∈ q.edges, ∃ he : e ∈ E(H), idxOf ⟨e, he⟩ = i) ∧
        (∀ i ∈ S, φ ⟨a, q.start_mem⟩ i ≠ φ ⟨b, q.end_mem⟩ i)
  | _, _, .nil _, _ => ⟨∅, rfl, by simp, by simp⟩
  | x, z, .cons e he hx hy hxy r, hq => by
    classical
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hq
    obtain ⟨S, hScard, hSmem, hSdiff⟩ :=
      exists_diff_coords_of_pairwise_not_theta idxOf φ hidx_theta hφ_step_eq hφ_step_ne r htail
    let i₀ := idxOf ⟨e, he⟩
    have hi₀_not : i₀ ∉ S := fun hi₀ ↦ by
      obtain ⟨f, hf, hfE, hfi⟩ := hSmem i₀ hi₀
      exact hhead f hf (hidx_theta (e := ⟨e, he⟩) (f := ⟨f, hfE⟩) hfi.symm)
    refine ⟨insert i₀ S, by rw [Finset.card_insert_of_notMem hi₀_not, hScard]; rfl, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact ⟨e, List.mem_cons_self, he, rfl⟩
      · obtain ⟨f, hf, hfE, hfi⟩ := hSmem i hiS
        exact ⟨f, List.mem_cons_of_mem _ hf, hfE, hfi⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · have hneq_xy : φ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩ i₀ ≠
            φ ⟨_, r.start_mem⟩ i₀ :=
          hφ_step_ne (e := ⟨e, he⟩) hx hy (fun h ↦ hxy (congrArg Subtype.val h))
        have heq_yz : φ ⟨_, r.start_mem⟩ i₀ = φ ⟨z, r.end_mem⟩ i₀ :=
          walk_coord_const_of_notMem idxOf φ hφ_step_eq r i₀ fun f hf hfE hfi ↦
            hhead f hf (hidx_theta (e := ⟨e, he⟩) (f := ⟨f, hfE⟩) hfi.symm)
        rw [← heq_yz]; exact hneq_xy
      · have hne_i : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ hiS)
        have heq_xy : φ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩ i =
            φ ⟨_, r.start_mem⟩ i :=
          hφ_step_eq (e := ⟨e, he⟩) hx hy hne_i
        rw [heq_xy]; exact hSdiff i hiS

private theorem isPartialCube_of_isEdgeGated_and_theta_trans {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hconn : H.IsConnected) (hu : H.IsUniform k) (hk : 2 ≤ k)
    (hEG : H.IsEdgeGated)
    (htrans : ∀ ⦃e₁ e₂ e₃⦄, H.Theta e₁ e₂ → H.Theta e₂ e₃ → H.Theta e₁ e₃) :
    H.IsPartialCube k := by
  classical
  have hk1 : 1 ≤ k := by omega
  let s : Setoid E(H) := ⟨fun e₁ e₂ ↦ H.Theta e₁.1 e₂.1,
    ⟨fun e ↦ Theta.refl e.2, fun h ↦ hEG.theta_symm_of_isUniform hu h, fun h₁ h₂ ↦ htrans h₁ h₂⟩⟩
  have hEfin : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  have hQfin : Finite (Quotient s) := Quotient.finite s
  let m : ℕ := Nat.card (Quotient s)
  let qEquiv : Quotient s ≃ Fin m := Finite.equivFin (Quotient s)
  let rep : Fin m → E(H) := fun i ↦ Quotient.out (qEquiv.symm i)
  let idxOf : E(H) → Fin m := fun e ↦ qEquiv (Quotient.mk s e)
  have hrep_theta_iff : ∀ (i : Fin m) (e : E(H)),
      H.Theta (rep i).1 e.1 ↔ idxOf e = i := fun i e ↦ by
    have h1 : H.Theta (rep i).1 e.1 ↔ Quotient.mk s (rep i) = Quotient.mk s e :=
      Quotient.eq (r := s) |>.symm
    rw [h1, ← qEquiv.apply_eq_iff_eq]
    simp [rep, idxOf, eq_comm]
  have hidx_theta : ∀ {e f : E(H)}, idxOf e = idxOf f → H.Theta e.1 f.1 := fun {e f} h ↦ by
    have h1 : H.Theta (rep (idxOf e)).1 e.1 := (hrep_theta_iff (idxOf e) e).mpr rfl
    have h2 : H.Theta (rep (idxOf e)).1 f.1 := (hrep_theta_iff (idxOf e) f).mpr h.symm
    exact htrans (hEG.theta_symm_of_isUniform hu h1) h2
  let edgeFin : ∀ i : Fin m, (rep i).1 ≃ Fin k := fun i ↦
    have : Finite (rep i).1 := (hu.finite_of_mem (rep i).2).to_subtype
    (Finite.equivFin (rep i).1).trans
      (finCongr ((Nat.card_coe_set_eq (rep i).1).trans (hu.ncard_eq (rep i).2)))
  let gateOf : ∀ (i : Fin m) (v : V(H)), (rep i).1 := fun i v ↦
    let h := hEG (rep i).1 (rep i).2 v.1 v.2; ⟨h.choose, h.choose_spec.mem⟩
  have hgateOf_spec : ∀ (i : Fin m) (v : V(H)), H.IsGateInEdge v.1 (rep i).1 (gateOf i v).1 :=
    fun i v ↦ (hEG (rep i).1 (rep i).2 v.1 v.2).choose_spec
  let φ : V(H) → (Fin m → Fin k) := fun v i ↦ edgeFin i (gateOf i v)
  have hφ_step_eq : ∀ {e : E(H)} {u v : V(H)}, u.1 ∈ e.1 → v.1 ∈ e.1 →
      ∀ {i : Fin m}, i ≠ idxOf e → φ u i = φ v i := by
    intro e u v hu_e hv_e i hi
    have hnot : ¬ H.Theta (rep i).1 e.1 := fun hθ ↦ hi ((hrep_theta_iff i e).mp hθ).symm
    have hgv : H.IsGateInEdge v.1 (rep i).1 (gateOf i u).1 :=
      gate_eq_of_mem_edge_not_theta hEG hu (rep i).2 e.2 hnot hu_e hv_e (hgateOf_spec i u)
    simp [φ, Subtype.ext (hgv.unique (hgateOf_spec i v))]
  have hφ_step_ne : ∀ {e : E(H)} {u v : V(H)}, u.1 ∈ e.1 → v.1 ∈ e.1 →
      u ≠ v → φ u (idxOf e) ≠ φ v (idxOf e) := by
    intro e u v hu_e hv_e huv heq
    have hθ : H.Theta (rep (idxOf e)).1 e.1 := (hrep_theta_iff (idxOf e) e).mpr rfl
    exact gate_ne_of_theta hEG hu hθ hu_e hv_e (fun h ↦ huv (Subtype.ext h))
      (hgateOf_spec (idxOf e) u) (hgateOf_spec (idxOf e) v)
      (congrArg Subtype.val ((edgeFin (idxOf e)).injective heq))
  have hdist_eq : ∀ u v : V(H), hammingDist (φ u) (φ v) = H.dist u.1 v.1 := fun u v ↦ by
    obtain ⟨w, hw⟩ := H.exists_walk_length_eq_dist (hconn.2 u.2 v.2)
    obtain ⟨S, hScard, -, hSdiff⟩ := exists_diff_coords_of_pairwise_not_theta idxOf φ hidx_theta
      hφ_step_eq hφ_step_ne w (shortest_walk_pairwise_not_theta hEG hu w hw)
    refine le_antisymm ((hammingDist_le_walk_length_of_step idxOf φ hφ_step_eq w).trans_eq hw) ?_
    rw [← hw, ← hScard, hammingDist]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSdiff i hi⟩
  have hφ_inj : Function.Injective φ := fun u v heq ↦ by
    have hd : H.dist u.1 v.1 = 0 := by rw [← hdist_eq u v, heq, hammingDist_self]
    exact Subtype.ext ((hconn.dist_eq_zero_iff u.2 v.2).mp hd)
  have hφ_edge : ∀ (e : E(H)) (u : V(H)), u.1 ∈ e.1 →
      φ '' (Subtype.val ⁻¹' e.1) = cubeLineEdge k m (idxOf e) (φ u) := by
    intro e u hu_e
    ext y
    simp only [Set.mem_image, Set.mem_preimage, mem_cubeLineEdge_iff]
    refine ⟨fun ⟨v, hv_e, hv⟩ j hj ↦ hv ▸ hφ_step_eq (e := e) hv_e hu_e hj, fun hy ↦ ?_⟩
    let a : (rep (idxOf e)).1 := (edgeFin (idxOf e)).symm (y (idxOf e))
    have hθ : H.Theta (rep (idxOf e)).1 e.1 := (hrep_theta_iff (idxOf e) e).mpr rfl
    obtain ⟨b, ⟨hb_e, hb_c⟩, -⟩ :=
      (hEG.theta_iff_forall_existsUnique_of_isUniform hu (rep (idxOf e)).2 e.2).mp hθ a.1 a.2
    have hbV : b ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet e.2 hb_e
    refine ⟨⟨b, hbV⟩, hb_e, funext fun j ↦ ?_⟩
    by_cases hj : j = idxOf e
    · subst hj
      have hgb : H.IsGateInEdge b (rep (idxOf e)).1 a.1 :=
        (hEG.mem_edgeCloserSet_iff_isGateInEdge (rep (idxOf e)).2 a.2).mp hb_c
      simp [φ, Subtype.ext ((hgateOf_spec (idxOf e) ⟨b, hbV⟩).unique hgb), a]
    · rw [hφ_step_eq (e := e) hb_e hu_e hj, ← hy j hj]
  let iso : H.Iso (imageHypergraph φ) := imageHypergraphIso hφ_inj
  have hH'sub : (imageHypergraph φ).IsSubhypergraph (cubeHypergraph k m) := by
    refine ⟨Set.subset_univ _, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨u, hu_e⟩ := (hu.hasNonemptyEdges hk1) e he
    have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hu_e
    rw [hφ_edge ⟨e, he⟩ ⟨u, huV⟩ hu_e]
    exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk1, idxOf ⟨e, he⟩, φ ⟨u, huV⟩, rfl⟩
  refine ⟨m, imageHypergraph φ,
    (isIsometricSubhypergraph_iff_dist (iso.isConnected_iff.mp hconn)).mpr ⟨hH'sub, ?_⟩, ⟨iso⟩⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  rw [cubeHypergraph_dist_eq_hammingDist hk1 m, hdist_eq u v]
  exact iso.dist_eq u v

/-- **Convexity characterization of partial cube-hypergraphs.** A finite connected `k`-uniform
hypergraph (`2 ≤ k`) is a partial cube-hypergraph if and only if it is edge-gated and every
closer-vertex partition block `A ∈ H.edgePartition e` (`e ∈ E(H)`) is metrically convex. -/
theorem isPartialCube_iff_isEdgeGated_and_convex {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hconn : H.IsConnected) (hu : H.IsUniform k) (hk : 2 ≤ k) :
    H.IsPartialCube k ↔
      H.IsEdgeGated ∧ ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A :=
  ⟨fun h ↦ ⟨h.isEdgeGated (by omega), h.isConvexSet_edgePartition hk⟩,
   fun ⟨hEG, hconv⟩ ↦ isPartialCube_of_isEdgeGated_and_theta_trans hV hconn hu hk hEG
     fun _ _ _ h₁₂ h₂₃ ↦ hEG.theta_trans_of_convex_isUniform hu hconv h₁₂ h₂₃⟩

/-- **$\Theta$-transitivity characterization of partial cube-hypergraphs.** A finite connected
`k`-uniform hypergraph (`2 ≤ k`) is a partial cube-hypergraph if and only if it is edge-gated and
the Djoković–Winkler relation `H.Theta` is transitive. -/
theorem isPartialCube_iff_isEdgeGated_and_theta_trans {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hconn : H.IsConnected) (hu : H.IsUniform k) (hk : 2 ≤ k) :
    H.IsPartialCube k ↔
      H.IsEdgeGated ∧ ∀ ⦃e₁ e₂ e₃⦄, H.Theta e₁ e₂ → H.Theta e₂ e₃ → H.Theta e₁ e₃ :=
  ⟨fun h ↦ ⟨h.isEdgeGated (by omega), fun _ _ _ h₁₂ h₂₃ ↦
      (h.isEdgeGated (by omega)).theta_trans_of_convex_isUniform hu
        (h.isConvexSet_edgePartition hk) h₁₂ h₂₃⟩,
   fun ⟨hEG, htrans⟩ ↦ isPartialCube_of_isEdgeGated_and_theta_trans hV hconn hu hk hEG htrans⟩

/-- Symmetry of `H.Theta` for any partial cube-hypergraph (`1 ≤ k`). -/
theorem IsPartialCube.theta_symm {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : H.IsPartialCube k) {e₁ e₂ : Set V} (hθ : H.Theta e₁ e₂) : H.Theta e₂ e₁ :=
  (h.isEdgeGated hk).theta_symm_of_isUniform (h.isUniform hk) hθ

/-- Transitivity of `H.Theta` for any partial cube-hypergraph (`2 ≤ k`). -/
theorem IsPartialCube.theta_trans {H : Hypergraph V} {k : ℕ} (hk : 2 ≤ k)
    (h : H.IsPartialCube k) {e₁ e₂ e₃ : Set V}
    (h₁₂ : H.Theta e₁ e₂) (h₂₃ : H.Theta e₂ e₃) : H.Theta e₁ e₃ :=
  (h.isEdgeGated (by omega)).theta_trans_of_convex_isUniform (h.isUniform (by omega))
    (h.isConvexSet_edgePartition hk) h₁₂ h₂₃

/-- In any partial cube-hypergraph (`2 ≤ k`), the Djoković–Winkler relation `H.Theta` restricts to
an equivalence relation on `E(H)`. -/
theorem IsPartialCube.equivalence_theta {H : Hypergraph V} {k : ℕ} (hk : 2 ≤ k)
    (h : H.IsPartialCube k) :
    Equivalence (fun e₁ e₂ : E(H) ↦ H.Theta e₁.1 e₂.1) :=
  ⟨fun e ↦ Theta.refl e.2, fun hθ ↦ h.theta_symm (by omega) hθ,
   fun h₁₂ h₂₃ ↦ h.theta_trans hk h₁₂ h₂₃⟩

/-- In a finite connected `k`-uniform (`2 ≤ k`) edge-gated hypergraph with transitive $\Theta$,
every closer-vertex partition block is metrically convex. -/
theorem IsEdgeGated.isConvexSet_edgePartition_of_theta_trans {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hconn : H.IsConnected) (hu : H.IsUniform k) (hk : 2 ≤ k)
    (hEG : H.IsEdgeGated)
    (htrans : ∀ ⦃e₁ e₂ e₃⦄, H.Theta e₁ e₂ → H.Theta e₂ e₃ → H.Theta e₁ e₃) :
    ∀ e ∈ E(H), ∀ A ∈ H.edgePartition e, H.IsConvexSet A :=
  ((isPartialCube_iff_isEdgeGated_and_convex hV hconn hu hk).mp
    ((isPartialCube_iff_isEdgeGated_and_theta_trans hV hconn hu hk).mpr ⟨hEG, htrans⟩)).2

end PartialCube

section Hypertrees

variable {V : Type*}

private lemma exists_mem_edge_componentOf_deleteEdge {H : Hypergraph V} (hT : H.IsHypertree)
    {e : Set V} (he : e ∈ E(H)) {x : V} (hx : x ∈ V(H)) :
    ∃ a ∈ e, x ∈ (H.deleteEdge e).componentOf a := by
  have hcomp : (H.deleteEdge e).componentOf x ∈ (H.deleteEdge e).components :=
    (H.deleteEdge e).componentOf_mem_components hx
  rw [(hT.deleteEdge_components_eq_image he).1] at hcomp
  obtain ⟨a, ha, haeq⟩ := hcomp
  exact ⟨a, ha, haeq ▸ (H.deleteEdge e).mem_componentOf_self hx⟩

private lemma hypertree_dist_add_one_of_deleteEdge_componentOf {H : Hypergraph V}
    (hT : H.IsHypertree) {e : Set V} (he : e ∈ E(H)) {x a b : V}
    (ha : a ∈ e) (hb : b ∈ e) (hab : b ≠ a)
    (hxa : x ∈ (H.deleteEdge e).componentOf a) :
    H.dist x b = H.dist x a + 1 := by
  have hreach_del : (H.deleteEdge e).VertReachable a x := mem_componentOf_iff.mp hxa
  obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp hreach_del.symm
  obtain ⟨p, hp, -, -, -⟩ := w.exists_isPath_le
  let pH : H.Walk x a := p.ofSubhypergraph (H.isSubhypergraph_deleteEdge e)
  have hpH_path : pH.IsPath := by
    rw [Walk.isPath_def, Walk.vertices_ofSubhypergraph, Walk.edges_ofSubhypergraph]; exact hp
  have he_not_pH : e ∉ pH.edges := fun hm ↦
    (p.mem_edgeSet_of_mem_edges (by simpa [pH] using hm)).2 rfl
  have hb_not_pH : b ∉ pH.vertices := fun hm ↦ by
    have hbx : (H.deleteEdge e).VertReachable x b := by
      have hm' : b ∈ p.vertices := by simpa [pH] using hm
      have key : ∀ {u v : V} (q : (H.deleteEdge e).Walk u v), b ∈ q.vertices →
          (H.deleteEdge e).VertReachable u b := by
        intro u v q hq
        induction q with
        | nil hu =>
          simp only [Walk.vertices_nil, List.mem_singleton] at hq
          subst hq
          exact VertReachable.refl hu
        | cons f hf hu hv _ r ih =>
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact VertReachable.refl ((H.deleteEdge e).mem_vertexSet_of_mem_edgeSet hf hu)
          · exact (VertReachable.of_mem_edgeSet hf hu hv).trans (ih hq')
      exact key p hm'
    exact hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he ha hb hab.symm
      (hreach_del.trans hbx)
  let step : H.Walk a b :=
    .cons e he ha hb hab.symm (.nil (H.mem_vertexSet_of_mem_edgeSet he hb))
  let q : H.Walk x b := pH.append step
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    refine ⟨?_, ?_⟩
    · have hqv : q.vertices = pH.vertices ++ [b] := by
        simp only [q, step, Walk.vertices_append, Walk.vertices_cons, Walk.vertices_nil,
          List.tail_cons]
        cases h : pH <;> simp
      rw [hqv]
      exact List.nodup_append.mpr ⟨hpH_path.1, List.nodup_singleton b,
        fun y hy z hz ↦ by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h ↦ hb_not_pH (h ▸ hy)⟩
    · simp only [q, step, Walk.edges_append, Walk.edges_cons, Walk.edges_nil]
      exact List.nodup_append.mpr ⟨hpH_path.2, List.nodup_singleton e,
        fun f hf g hg ↦ by
          simp only [List.mem_singleton] at hg; subst hg; exact fun h ↦ he_not_pH (h ▸ hf)⟩
  rw [← hT.isPath_eq_dist hq_path, ← hT.isPath_eq_dist hpH_path]
  simp [q, step]

/-- Every hypertree is edge-gated. -/
theorem IsHypertree.isEdgeGated {H : Hypergraph V} (hT : H.IsHypertree) : H.IsEdgeGated := by
  intro e he x hx
  obtain ⟨a, ha, hxa⟩ := exists_mem_edge_componentOf_deleteEdge hT he hx
  exact ⟨a, (hT.isConnected.isGateInEdge_iff_dist he hx).mpr
    ⟨ha, fun b hb hba ↦ hypertree_dist_add_one_of_deleteEdge_componentOf hT he ha hb hba hxa⟩⟩

private lemma hypertree_edgeCloserSet_eq_componentOf_deleteEdge {H : Hypergraph V}
    (hT : H.IsHypertree) {e : Set V} (he : e ∈ E(H)) {a : V} (ha : a ∈ e) :
    H.edgeCloserSet a e = (H.deleteEdge e).componentOf a := by
  have hEG := hT.isEdgeGated
  ext x
  constructor
  · intro hx
    have hga := (hEG.mem_edgeCloserSet_iff_isGateInEdge he ha).mp hx
    obtain ⟨b, hb, hxb⟩ := exists_mem_edge_componentOf_deleteEdge hT he hx.1
    have hgb : H.IsGateInEdge x e b := (hT.isConnected.isGateInEdge_iff_dist he hx.1).mpr
      ⟨hb, fun c hc hcb ↦ hypertree_dist_add_one_of_deleteEdge_componentOf hT he hb hc hcb hxb⟩
    exact (hga.unique hgb) ▸ hxb
  · intro hxa
    have hxV : x ∈ V(H) := (H.deleteEdge e).componentOf_subset_vertexSet a hxa
    exact (hEG.mem_edgeCloserSet_iff_isGateInEdge he ha).mpr
      ((hT.isConnected.isGateInEdge_iff_dist he hxV).mpr
        ⟨ha, fun b hb hba ↦ hypertree_dist_add_one_of_deleteEdge_componentOf hT he ha hb hba hxa⟩)

/-- In a hypertree, two hyperedges (with the first nontrivial) are $\Theta$-related if and only if
they belong to `E(H)` and are equal. -/
theorem IsHypertree.theta_iff_eq {H : Hypergraph V} (hT : H.IsHypertree) {e e' : Set V}
    (hnt : e.Nontrivial) : H.Theta e e' ↔ e ∈ E(H) ∧ e = e' := by
  refine ⟨fun hθ ↦ ⟨hθ.mem_left, ?_⟩, fun ⟨he, hEq⟩ ↦ hEq ▸ Theta.refl he⟩
  by_contra hne
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := hnt
  have hmeet := (theta_iff_forall_nonempty.mp hθ).2.2
  obtain ⟨u₁, hu₁_e', hu₁_c⟩ := hmeet a₁ ha₁
  obtain ⟨u₂, hu₂_e', hu₂_c⟩ := hmeet a₂ ha₂
  rw [hypertree_edgeCloserSet_eq_componentOf_deleteEdge hT hθ.mem_left ha₁] at hu₁_c
  rw [hypertree_edgeCloserSet_eq_componentOf_deleteEdge hT hθ.mem_left ha₂] at hu₂_c
  have hreach12 : (H.deleteEdge e).VertReachable u₁ u₂ :=
    VertReachable.of_mem_edgeSet (H := H.deleteEdge e) ⟨hθ.mem_right, Ne.symm hne⟩ hu₁_e' hu₂_e'
  have hr1 : (H.deleteEdge e).VertReachable a₁ u₁ := mem_componentOf_iff.mp hu₁_c
  have hr2 : (H.deleteEdge e).VertReachable a₂ u₂ := mem_componentOf_iff.mp hu₂_c
  exact hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hθ.mem_left ha₁ ha₂ ha₁₂
    ((hr1.trans hreach12).trans hr2.symm)

/-- Every finite `k`-uniform hypertree (`2 ≤ k`) is a partial cube-hypergraph. -/
theorem IsHypertree.isPartialCube {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hT : H.IsHypertree) (hu : H.IsUniform k) (hk : 2 ≤ k) :
    H.IsPartialCube k := by
  refine (isPartialCube_iff_isEdgeGated_and_theta_trans hV hT.isConnected hu hk).mpr
    ⟨hT.isEdgeGated, fun e₁ e₂ e₃ h₁₂ h₂₃ ↦ ?_⟩
  have hnt₁ : e₁.Nontrivial := by
    have : Finite e₁ := (hu.finite_of_mem h₁₂.mem_left).to_subtype
    exact Set.one_lt_ncard_iff_nontrivial.mp (by rw [hu.ncard_eq h₁₂.mem_left]; omega)
  have h12eq : e₁ = e₂ := ((hT.theta_iff_eq hnt₁).mp h₁₂).2
  exact h12eq ▸ h₂₃

end Hypertrees

section Witnesses

private def nonEdgeGatedTripleFin4 : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 1, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma nonEdgeGatedTripleFin4_isConnected : nonEdgeGatedTripleFin4.IsConnected := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
  have h0x : ∀ x : Fin 4, nonEdgeGatedTripleFin4.VertReachable 0 x := fun x ↦ by
    fin_cases x
    · exact VertReachable.refl (Set.mem_univ 0)
    · exact VertReachable.of_mem_edgeSet (H := nonEdgeGatedTripleFin4) (Or.inl rfl)
        (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (H := nonEdgeGatedTripleFin4) (Or.inl rfl)
        (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (H := nonEdgeGatedTripleFin4) (Or.inr rfl)
        (by simp) (by simp)
  exact (h0x u).symm.trans (h0x v)

private lemma nonEdgeGatedTripleFin4_isUniform : nonEdgeGatedTripleFin4.IsUniform 3 := by
  rintro e (rfl | rfl)
  · exact ⟨Set.toFinite _, by rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]⟩
  · exact ⟨Set.toFinite _, by rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]⟩

private lemma nonEdgeGatedTripleFin4_not_isPartialCube :
    ¬ nonEdgeGatedTripleFin4.IsPartialCube 3 := by
  intro hpc
  have hlin := hpc.isLinear (by decide)
  have hne : ({0, 1, 2} : Set (Fin 4)) ≠ {0, 1, 3} := fun h ↦ by
    have h2 : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) := h ▸ by simp
    simp at h2
  have h01 : (0 : Fin 4) = 1 :=
    hlin.inter_subsingleton (Or.inl rfl) (Or.inr rfl) hne
      ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
  exact absurd h01 (by decide)

/-- `[Nontrivial]` positive and negative witnesses for `Hypergraph.IsPartialCube`:
`singleEdgeCube 3` on `Fin 3` is `3`-uniform, connected, and a partial cube-hypergraph, whereas
the nonlinear `3`-uniform hypergraph `{{0, 1, 2}, {0, 1, 3}}` on `Fin 4` is connected and
`3`-uniform yet not a partial cube-hypergraph. -/
theorem exists_isPartialCube_and_not_isPartialCube :
    (∃ H : Hypergraph (Fin 3), H.IsConnected ∧ H.IsUniform 3 ∧ H.IsPartialCube 3) ∧
      ∃ G : Hypergraph (Fin 4), G.IsConnected ∧ G.IsUniform 3 ∧ ¬ G.IsPartialCube 3 :=
  ⟨⟨singleEdgeCube 3, isConnected_singleEdgeCube (by decide), isUniform_singleEdgeCube 3,
      (cubeHypergraphOneIso 3).isPartialCube_iff.mp (isPartialCube_cubeHypergraph 3 1)⟩,
    ⟨nonEdgeGatedTripleFin4, nonEdgeGatedTripleFin4_isConnected,
      nonEdgeGatedTripleFin4_isUniform, nonEdgeGatedTripleFin4_not_isPartialCube⟩⟩

end Witnesses

end Hypergraph
