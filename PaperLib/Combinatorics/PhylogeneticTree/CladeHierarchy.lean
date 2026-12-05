module

public import PaperLib.Combinatorics.PhylogeneticTree.UltrametricSpace

/-!
# Ultrametric Clade Hierarchies, Rooted-Triple Uniqueness, and Equidistant Tree Bijection

This module establishes the correspondence between projective/tropical three-point ultrametrics on
a finite taxon type `ι` and equidistant rooted phylogenetic `ι`-trees with strictly positive
internal branch lengths and arbitrary real pendant leaf lengths under standard Lean axioms:

1. **Off-diagonal ultrametric balls (`PhylogeneticTree.ultraBall`)**: center invariance and the
   laminar inclusion-or-disjointness hierarchy for arbitrary real radii `r ∈ ℝ`.
2. **Clade and rooted-triple reconstruction (`PhylogeneticTreeGraph.isoOfCladeRangeEq`,
   `EquidistantTree.nonempty_iso_of_hasRootedTriple_iff`,
   `EquidistantTree.iso_and_height_eq_of_treeDist_eq`)**: topological and metric uniqueness.
3. **Existence and characterization
   (`PhylogeneticTree.isThreePointUltrametric_iff_exists_equidistantTree`,
   `PhylogeneticTree.isUltrametricDissimilarity_iff_exists_equidistantTree`)**: laminar clade
   construction, classical nonnegative characterization, and a negative-distance `Fin 3` witness.
-/

public section

namespace PhylogeneticTree

universe u v w

/-! ### 1. Off-Diagonal Ultrametric Balls and Laminar Hierarchy -/

variable {ι : Type u}

/-- The closed off-diagonal ultrametric ball `{j | j = i ∨ d i j ≤ r}` around `i` at radius `r`. -/
noncomputable def ultraBall [Fintype ι] (d : ι → ι → ℝ) (i : ι) (r : ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ j = i ∨ d i j ≤ r

theorem ultraBall_def [Fintype ι] (d : ι → ι → ℝ) (i : ι) (r : ℝ)
    [DecidablePred fun j ↦ j = i ∨ d i j ≤ r] :
    ultraBall d i r = Finset.univ.filter (fun j ↦ j = i ∨ d i j ≤ r) := by
  classical ext j; simp [ultraBall]

@[simp, grind =] theorem mem_ultraBall_iff [Fintype ι] {d : ι → ι → ℝ} {i j : ι} {r : ℝ} :
    j ∈ ultraBall d i r ↔ j = i ∨ d i j ≤ r := by classical simp [ultraBall]

theorem self_mem_ultraBall [Fintype ι] (d : ι → ι → ℝ) (i : ι) (r : ℝ) :
    i ∈ ultraBall d i r := by simp

private lemma ultraBall_mono [Fintype ι] {d : ι → ι → ℝ} {i : ι} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ultraBall d i r₁ ⊆ ultraBall d i r₂ := fun _ hj ↦ by
  rw [mem_ultraBall_iff] at hj ⊢; exact hj.imp id fun h ↦ h.trans hr

private lemma ultraBall_subset_of_mem [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {i k : ι} {r : ℝ} (hk : k ∈ ultraBall d i r) : ultraBall d k r ⊆ ultraBall d i r := by
  rcases mem_ultraBall_iff.mp hk with rfl | hdik; · exact Finset.Subset.refl _
  intro j hj; rw [mem_ultraBall_iff] at hj ⊢
  rcases eq_or_ne j i with rfl | hji; · exact Or.inl rfl
  rcases eq_or_ne j k with rfl | hjk; · exact Or.inr hdik
  rcases eq_or_ne i k with rfl | hik; · exact Or.inr (hj.resolve_left hjk)
  exact Or.inr ((hd.triangle_max_of_ne hik hji.symm hjk.symm).trans
    (max_le hdik (hj.resolve_left hjk)))

/-- Every member of an off-diagonal ultrametric ball is a center of that ball (`r ∈ ℝ`). -/
theorem ultraBall_eq_of_mem [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {i k : ι} {r : ℝ} (hk : k ∈ ultraBall d i r) : ultraBall d k r = ultraBall d i r := by
  have hi : i ∈ ultraBall d k r := by
    rw [mem_ultraBall_iff] at hk ⊢; exact hk.imp Eq.symm fun h ↦ by rwa [hd.symm k i]
  exact Finset.Subset.antisymm (ultraBall_subset_of_mem hd hk) (ultraBall_subset_of_mem hd hi)

/-- Laminar hierarchy: for `r₁ ≤ r₂`, any two off-diagonal balls are disjoint or nested. -/
theorem ultraBall_subset_or_disjoint [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {i₁ i₂ : ι} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    Disjoint (ultraBall d i₁ r₁) (ultraBall d i₂ r₂) ∨
      ultraBall d i₁ r₁ ⊆ ultraBall d i₂ r₂ := by
  refine or_iff_not_imp_left.mpr fun hdisj ↦ ?_
  obtain ⟨k, hk₁, hk₂⟩ := Finset.not_disjoint_iff.mp hdisj
  rw [← ultraBall_eq_of_mem hd hk₁, ← ultraBall_eq_of_mem hd hk₂]; exact ultraBall_mono hr

/-! ### 2. Clade Reconstruction, Rooted-Triple Topology Determination, and Metric Uniqueness -/

namespace PhylogeneticTreeGraph
variable {V : Type v} {V₁ : Type v} {V₂ : Type w}

/-- Every internal vertex `v` on a nontrivial taxon set equals `T.lca i j` for some `i ≠ j`. -/
theorem exists_ne_lca_eq_of_notMem_range_leaf [Nontrivial ι]
    (T : PhylogeneticTreeGraph ι V) {v : V} (hv : v ∉ Set.range T.leaf) :
    ∃ i j : ι, i ≠ j ∧ T.lca i j = v := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc_ne⟩ := T.exists_two_children_of_nonleaf hv
  obtain ⟨i, hi⟩ := T.exists_leaf_isAncestor c₁; obtain ⟨j, hj⟩ := T.exists_leaf_isAncestor c₂
  have hij : i ≠ j := fun h ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hc_ne) hi (h ▸ hj)
  have hv_anc : T.isTree.IsAncestor T.root v (T.lca i j) := (T.isAncestor_lca_iff_isAncestor).mpr
    ⟨T.isTree.isAncestor_trans hc₁.isAncestor hi, T.isTree.isAncestor_trans hc₂.isAncestor hj⟩
  refine ⟨i, j, hij, by_contra fun hne ↦ ?_⟩
  obtain ⟨c, hc, hcl⟩ := exists_child_of_isAncestor_ne T.isTree hv_anc (Ne.symm hne)
  have hc1 : c = c₁ := by_contra fun h1 ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc hc₁ h1)
    (T.isTree.isAncestor_trans hcl (T.lca_isAncestor_left i j)) hi
  have hc2 : c = c₂ := by_contra fun h2 ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc hc₂ h2)
    (T.isTree.isAncestor_trans hcl (T.lca_isAncestor_right i j)) hj
  exact hc_ne (hc1.symm.trans hc2)

private lemma isChild_iff_covBy_isAncestor {G : SimpleGraph V} (hG : G.IsTree) {o u v : V} :
    hG.IsChild o u v ↔ u ≠ v ∧ hG.IsAncestor o u v ∧
      ∀ w, hG.IsAncestor o u w → hG.IsAncestor o w v → w = u ∨ w = v := by
  refine ⟨fun hc ↦ ⟨hc.ne, hc.isAncestor, fun w huw hwv ↦ or_iff_not_imp_left.mpr fun hwu ↦
    by_contra fun hwv_ne ↦ ?_⟩, fun ⟨hne, huv, hcov⟩ ↦ ?_⟩
  · have := hG.vertexLength_lt_of_isAncestor_ne huw (Ne.symm hwu)
    have := hG.vertexLength_lt_of_isAncestor_ne hwv hwv_ne; have := hc.vertexLength_eq; omega
  · obtain ⟨c, huc, hcv⟩ := exists_child_of_isAncestor_ne hG huv hne
    exact (hcov c huc.isAncestor hcv).elim (fun h ↦ absurd h.symm huc.ne) (fun h ↦ h ▸ huc)

private lemma iso_isAncestor_iff {T₁ : PhylogeneticTreeGraph ι V₁}
    {T₂ : PhylogeneticTreeGraph ι V₂} (e : T₁.Iso T₂) {u v : V₁} :
    T₂.isTree.IsAncestor T₂.root (e.graphIso u) (e.graphIso v) ↔
      T₁.isTree.IsAncestor T₁.root u v := by
  rw [T₂.isTree.isAncestor_iff_dist_add_dist_eq, T₁.isTree.isAncestor_iff_dist_add_dist_eq,
    ← e.map_root, e.graphIso.dist_eq, e.graphIso.dist_eq, e.graphIso.dist_eq]

/-- Any phylogenetic tree isomorphism preserves vertex clades. -/
theorem Iso.cladeOf_graphIso [Fintype ι] {T₁ : PhylogeneticTreeGraph ι V₁}
    {T₂ : PhylogeneticTreeGraph ι V₂} (e : T₁.Iso T₂) (v : V₁) :
    T₂.cladeOf (e.graphIso v) = T₁.cladeOf v := by
  ext i; rw [T₂.mem_cladeOf_iff_isAncestor, T₁.mem_cladeOf_iff_isAncestor, ← e.map_leaf i,
    iso_isAncestor_iff e]

/-- Any phylogenetic tree isomorphism preserves pairwise least common ancestors. -/
theorem Iso.lca_graphIso {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) (i j : ι) : e.graphIso (T₁.lca i j) = T₂.lca i j := by
  refine T₂.isTree.isAncestor_antisymm (o := T₂.root) ?_ ?_
  · rw [T₂.isAncestor_lca_iff_isAncestor, ← e.map_leaf i, ← e.map_leaf j,
      iso_isAncestor_iff e, iso_isAncestor_iff e]
    exact ⟨T₁.lca_isAncestor_left i j, T₁.lca_isAncestor_right i j⟩
  · obtain ⟨u, hu⟩ := e.graphIso.surjective (T₂.lca i j)
    rw [← hu, iso_isAncestor_iff e, T₁.isAncestor_lca_iff_isAncestor,
      ← iso_isAncestor_iff e, ← iso_isAncestor_iff e, e.map_leaf i, e.map_leaf j, hu]
    exact ⟨T₂.lca_isAncestor_left i j, T₂.lca_isAncestor_right i j⟩

/-- Canonical isomorphism between two phylogenetic tree graphs on a nonempty finite taxon set
whose vertex clade maps have the same range. -/
noncomputable def isoOfCladeRangeEq [Fintype ι] [Nonempty ι]
    {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (hrange : Set.range T₁.cladeOf = Set.range T₂.cladeOf) : T₁.Iso T₂ := by
  have hmem : ∀ v : V₁, T₁.cladeOf v ∈ Set.range T₂.cladeOf := fun v ↦ hrange ▸ ⟨v, rfl⟩
  let e₂ := Equiv.ofInjective T₂.cladeOf T₂.cladeOf_injective
  let f : V₁ → V₂ := fun v ↦ e₂.symm ⟨T₁.cladeOf v, hmem v⟩
  have hf : ∀ v : V₁, T₂.cladeOf (f v) = T₁.cladeOf v := fun v ↦
    congrArg Subtype.val (e₂.apply_symm_apply ⟨T₁.cladeOf v, hmem v⟩)
  let φ : V₁ ≃ V₂ := Equiv.ofBijective f ⟨fun u v h ↦ T₁.cladeOf_injective
    ((hf u).symm.trans ((congrArg T₂.cladeOf h).trans (hf v))), fun w ↦
      let ⟨v, hv⟩ : T₂.cladeOf w ∈ Set.range T₁.cladeOf := hrange.symm ▸ ⟨w, rfl⟩
      ⟨v, T₂.cladeOf_injective ((hf v).trans hv)⟩⟩
  have hclade : ∀ v : V₁, T₂.cladeOf (φ v) = T₁.cladeOf v := hf
  have hanc : ∀ u v : V₁,
      T₂.isTree.IsAncestor T₂.root (φ u) (φ v) ↔ T₁.isTree.IsAncestor T₁.root u v := fun u v ↦ by
    rw [← T₂.cladeOf_subset_iff_isAncestor, ← T₁.cladeOf_subset_iff_isAncestor, hclade, hclade]
  have hchild : ∀ u v : V₁,
      T₂.isTree.IsChild T₂.root (φ u) (φ v) ↔ T₁.isTree.IsChild T₁.root u v := fun u v ↦ by
    rw [isChild_iff_covBy_isAncestor T₂.isTree, isChild_iff_covBy_isAncestor T₁.isTree,
      φ.injective.ne_iff, hanc u v]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h w huw hwv ↦ (h (φ w) ((hanc u w).mpr huw) ((hanc w v).mpr hwv)).imp
        (fun h1 ↦ φ.injective h1) (fun h2 ↦ φ.injective h2), fun h w' huw' hwv' ↦ ?_⟩
    obtain ⟨w, rfl⟩ := φ.surjective w'
    exact (h w ((hanc u w).mp huw') ((hanc w v).mp hwv')).imp (congrArg φ) (congrArg φ)
  refine ⟨⟨φ, fun {u v} ↦ by
      rw [T₂.isTree.adj_iff_isChild_or_isChild (o := T₂.root),
        T₁.isTree.adj_iff_isChild_or_isChild (o := T₁.root), hchild u v, hchild v u]⟩,
    T₂.cladeOf_injective (by
      change T₂.cladeOf (φ T₁.root) = T₂.cladeOf T₂.root
      rw [hclade, T₁.cladeOf_root, T₂.cladeOf_root]),
    fun i ↦ T₂.cladeOf_injective (by
      change T₂.cladeOf (φ (T₁.leaf i)) = T₂.cladeOf (T₂.leaf i)
      rw [hclade, T₁.cladeOf_leaf, T₂.cladeOf_leaf])⟩

@[simp] theorem cladeOf_isoOfCladeRangeEq [Fintype ι] [Nonempty ι]
    {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (hrange : Set.range T₁.cladeOf = Set.range T₂.cladeOf) (v : V₁) :
    T₂.cladeOf ((isoOfCladeRangeEq hrange).graphIso v) = T₁.cladeOf v :=
  (isoOfCladeRangeEq hrange).cladeOf_graphIso v

/-- Two phylogenetic tree graphs on a nonempty finite taxon set are isomorphic iff they have the
exact same set of vertex clades. -/
theorem nonempty_iso_iff_range_cladeOf_eq [Fintype ι] [Nonempty ι]
    (T₁ : PhylogeneticTreeGraph ι V₁) (T₂ : PhylogeneticTreeGraph ι V₂) :
    Nonempty (T₁.Iso T₂) ↔ Set.range T₁.cladeOf = Set.range T₂.cladeOf := by
  refine ⟨fun ⟨e⟩ ↦ Set.ext fun C ↦ ⟨fun ⟨v, hv⟩ ↦ ⟨e.graphIso v, (e.cladeOf_graphIso v).trans hv⟩,
    fun ⟨w, hw⟩ ↦ ?_⟩, fun h ↦ ⟨isoOfCladeRangeEq h⟩⟩
  obtain ⟨v, rfl⟩ := e.graphIso.surjective w; exact ⟨v, (e.cladeOf_graphIso v).symm.trans hw⟩

end PhylogeneticTreeGraph

namespace EquidistantTree

variable {V : Type v} {V₁ : Type v} {V₂ : Type w}

/-- For distinct taxa `i ≠ j` in an equidistant tree `T`, a taxon `x` belongs to the clade of
`T.toGraph.lca i j` iff `T.treeDist` does not display the rooted triple `ij|x`. -/
theorem mem_cladeOf_lca_iff_not_hasRootedTriple [Fintype ι] (T : EquidistantTree ι V)
    {i j : ι} (hij : i ≠ j) (x : ι) :
    x ∈ T.toGraph.cladeOf (T.toGraph.lca i j) ↔ ¬ HasRootedTriple T.treeDist i j x := by
  rw [T.toGraph.mem_cladeOf_iff_isAncestor, T.hasRootedTriple_treeDist_iff]
  rcases eq_or_ne i x with rfl | hix; · simp [T.toGraph.lca_isAncestor_left]
  rcases eq_or_ne j x with rfl | hjx; · simp [T.toGraph.lca_isAncestor_right]
  simp only [hij, hix, hjx, ne_eq, not_false_eq_true, true_and, not_lt]
  rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.toGraph.isTree
      (T.toGraph.lca_isAncestor_left i j) (T.toGraph.lca_isAncestor_left i x) with h1 | h2
  · refine ⟨fun _ ↦ ?_, fun _ ↦ T.toGraph.isTree.isAncestor_trans h1
        (T.toGraph.lca_isAncestor_right i x)⟩
    simpa [SimpleGraph.vertexLength_def] using T.toGraph.isTree.vertexLength_le_of_isAncestor h1
  · refine ⟨fun hx ↦ ?_, fun hle ↦ ?_⟩
    · rw [T.toGraph.isTree.isAncestor_antisymm
        ((T.toGraph.isAncestor_lca_iff_isAncestor).mpr ⟨T.toGraph.lca_isAncestor_left i j, hx⟩) h2]
    · have heq : T.toGraph.lca i x = T.toGraph.lca i j := by_contra fun hne ↦ by
        have hlt := T.toGraph.isTree.vertexLength_lt_of_isAncestor_ne h2 hne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt; omega
      exact heq ▸ T.toGraph.lca_isAncestor_right i x

private lemma cladeOf_range_subset_of_hasRootedTriple_iff [Fintype ι] [Nontrivial ι]
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂)
    (h : ∀ i j k : ι, HasRootedTriple T₁.treeDist i j k ↔ HasRootedTriple T₂.treeDist i j k) :
    Set.range T₁.toGraph.cladeOf ⊆ Set.range T₂.toGraph.cladeOf := by
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ Set.range T₁.toGraph.leaf
  · obtain ⟨i, rfl⟩ := hv
    exact ⟨T₂.toGraph.leaf i, by rw [T₁.toGraph.cladeOf_leaf, T₂.toGraph.cladeOf_leaf]⟩
  · obtain ⟨i, j, hij, rfl⟩ := T₁.toGraph.exists_ne_lca_eq_of_notMem_range_leaf hv
    exact ⟨T₂.toGraph.lca i j, Finset.ext fun x ↦ by
      rw [T₂.mem_cladeOf_lca_iff_not_hasRootedTriple hij,
        T₁.mem_cladeOf_lca_iff_not_hasRootedTriple hij, h i j x]⟩

/-- Two equidistant phylogenetic trees on a taxon set `ι` that induce the same rooted triples have
isomorphic underlying rooted phylogenetic tree graphs. -/
theorem nonempty_iso_of_hasRootedTriple_iff
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂)
    (h : ∀ i j k : ι, HasRootedTriple T₁.treeDist i j k ↔ HasRootedTriple T₂.treeDist i j k) :
    Nonempty (T₁.toGraph.Iso T₂.toGraph) := by
  by_cases hsub : Subsingleton ι
  · have := T₁.toGraph.subsingleton_of_subsingleton_taxa
    have := T₂.toGraph.subsingleton_of_subsingleton_taxa
    exact ⟨⟨⟨⟨fun _ ↦ T₂.toGraph.root, fun _ ↦ T₁.toGraph.root,
      fun v ↦ Subsingleton.elim _ v, fun w ↦ Subsingleton.elim _ w⟩,
      fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩,
      Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    have := T₁.toGraph.finite_taxa; have := Fintype.ofFinite ι
    exact (PhylogeneticTreeGraph.nonempty_iso_iff_range_cladeOf_eq T₁.toGraph T₂.toGraph).mpr
      (Set.Subset.antisymm (cladeOf_range_subset_of_hasRootedTriple_iff T₁ T₂ h)
        (cladeOf_range_subset_of_hasRootedTriple_iff T₂ T₁ fun i j k ↦ (h i j k).symm))

/-- **Metric Uniqueness of Equidistant Phylogenetic Trees**: on any nonempty taxon set `ι`, equal
pairwise leaf distances `T₁.treeDist = T₂.treeDist` induce an isomorphism preserving all vertex
heights and all signed branch lengths. -/
theorem iso_and_height_eq_of_treeDist_eq [Nonempty ι]
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂) (hd : T₁.treeDist = T₂.treeDist) :
    ∃ e : T₁.toGraph.Iso T₂.toGraph,
      (∀ v : V₁, T₂.height (e.graphIso v) = T₁.height v) ∧
      (∀ s : Sym2 V₁, T₂.branchLength (Sym2.map e.graphIso s) = T₁.branchLength s) := by
  obtain ⟨e⟩ := nonempty_iso_of_hasRootedTriple_iff T₁ T₂ fun i j k ↦ by rw [hd]
  have hheight : ∀ v : V₁, T₂.height (e.graphIso v) = T₁.height v := fun v ↦ by
    by_cases hv : v ∈ Set.range T₁.toGraph.leaf
    · obtain ⟨i, rfl⟩ := hv; rw [e.map_leaf i, T₁.height_leaf, T₂.height_leaf]
    · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp fun _ ↦
        have := T₁.toGraph.subsingleton_of_subsingleton_taxa
        hv ⟨Classical.arbitrary ι, Subsingleton.elim _ _⟩
      obtain ⟨i, j, hij, rfl⟩ := T₁.toGraph.exists_ne_lca_eq_of_notMem_range_leaf hv
      rw [e.lca_graphIso i j]
      have hdist : T₁.treeDist i j = T₂.treeDist i j := congrFun (congrFun hd i) j
      rw [T₁.treeDist_of_ne hij, T₂.treeDist_of_ne hij] at hdist; linarith
  refine ⟨e, hheight, Sym2.ind fun u v ↦ ?_⟩
  change T₂.branchLength s(e.graphIso u, e.graphIso v) = T₁.branchLength s(u, v)
  simp only [branchLength_mk, ← e.map_root, e.graphIso.dist_eq, hheight]

/-- **Intrinsic-Interior Constancy of Equidistant Tree Topology**: on any convex set `C`, an affine
family of three-point ultrametrics induces a constant rooted tree topology across
`intrinsicInterior ℝ C` up to arbitrary off-diagonal additive shifts. -/
theorem nonempty_iso_of_mem_intrinsicInterior_affine {E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    (D : E →ᵃ[ℝ] (ι → ι → ℝ))
    (hultra : ∀ z ∈ C, IsThreePointUltrametric (fun a b ↦ if a = b then 0 else D z a b))
    {x y : E} (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ intrinsicInterior ℝ C)
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂) {c₁ c₂ : ℝ}
    (hT₁ : ∀ a b, a ≠ b → T₁.treeDist a b = D x a b + c₁)
    (hT₂ : ∀ a b, a ≠ b → T₂.treeDist a b = D y a b + c₂) :
    Nonempty (T₁.toGraph.Iso T₂.toGraph) :=
  nonempty_iso_of_hasRootedTriple_iff T₁ T₂ fun i j k ↦
    (hasRootedTriple_iff_of_offDiag_eq_add c₁ hT₁ i j k).trans <|
      (hasRootedTriple_iff_of_mem_intrinsicInterior_affine hC D hultra hx hy i j k).trans
        (hasRootedTriple_iff_of_offDiag_eq_add c₂ hT₂ i j k).symm

end EquidistantTree

/-! ### 3. Laminar Clade Construction of Equidistant Trees from Three-Point Ultrametrics -/

private noncomputable def subsingletonEquidistantTree [Subsingleton ι] :
    EquidistantTree ι (ULift.{u} PUnit) :=
  ⟨⟨⊥, ⟨{ preconnected := fun u v ↦ by rw [Subsingleton.elim u v]
          nonempty := ⟨ULift.up PUnit.unit⟩ }, SimpleGraph.isAcyclic_bot⟩,
    inferInstance, ULift.up PUnit.unit,
    ⟨fun _ ↦ ULift.up PUnit.unit, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦ by simp,
    fun v hv ↦ absurd (Subsingleton.elim v _) hv, fun v hv _ ↦ absurd (Subsingleton.elim v _) hv,
    by simp⟩, fun _ ↦ 0, fun _ ↦ rfl, fun _ _ hadj _ _ ↦ False.elim hadj⟩

section NontrivialConstruction
private lemma sup_offDiag_ultraBall_eq [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {a b : ι} (hab : a ≠ b) (hS : (ultraBall d a (d a b)).offDiag.Nonempty) :
    (ultraBall d a (d a b)).offDiag.sup' hS (fun p ↦ d p.1 p.2) = d a b := by
  refine le_antisymm (Finset.sup'_le hS _ fun ⟨x, y⟩ hxy ↦ ?_) ?_
  · obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    rw [← ultraBall_eq_of_mem hd hx, mem_ultraBall_iff] at hy; exact hy.resolve_left (Ne.symm hne)
  · have hab_mem : (a, b) ∈ (ultraBall d a (d a b)).offDiag :=
      Finset.mem_offDiag.mpr ⟨self_mem_ultraBall d a _, mem_ultraBall_iff.mpr (Or.inr le_rfl), hab⟩
    exact Finset.le_sup' (f := fun p : ι × ι ↦ d p.1 p.2) hab_mem
variable [Fintype ι] [DecidableEq ι] {d : ι → ι → ℝ}
private noncomputable def cladeFamily (d : ι → ι → ℝ) : Finset (Finset ι) :=
  (Finset.univ.image fun i : ι ↦ ({i} : Finset ι)) ∪
    (Finset.univ : Finset ι).offDiag.image fun p ↦ ultraBall d p.1 (d p.1 p.2)

private abbrev CladeVert (d : ι → ι → ℝ) : Type u := {C : Finset ι // C ∈ cladeFamily d}

private lemma ultraBall_mem_cladeFamily (d : ι → ι → ℝ) {a b : ι} (hab : a ≠ b) :
    ultraBall d a (d a b) ∈ cladeFamily d := Finset.mem_union_right _ (Finset.mem_image.mpr
  ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩, rfl⟩)

private noncomputable def cladeLeaf (d : ι → ι → ℝ) : ι ↪ CladeVert d :=
  ⟨fun i ↦ ⟨{i}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
    fun _ _ h ↦ Finset.singleton_injective (Subtype.mk.inj h)⟩

private lemma nonempty_of_mem_cladeFamily {C : Finset ι} (hC : C ∈ cladeFamily d) : C.Nonempty := by
  rcases Finset.mem_union.mp hC with hsing | hint
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsing; exact ⟨i, Finset.mem_singleton_self i⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hint; exact ⟨p.1, self_mem_ultraBall d p.1 _⟩

private lemma one_lt_card_of_notMem_leaf {v : CladeVert d}
    (hv : v ∉ Set.range (cladeLeaf d)) : 1 < v.1.card := by
  have := (nonempty_of_mem_cladeFamily v.2).card_pos
  by_contra hle; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : v.1.card = 1)
  exact hv ⟨i, Subtype.ext hi.symm⟩

private lemma eq_ultraBall_of_mem_cladeFamily_of_one_lt_card {C : Finset ι}
    (hC : C ∈ cladeFamily d) (hcard : 1 < C.card) :
    ∃ a b : ι, a ≠ b ∧ C = ultraBall d a (d a b) := by
  rcases Finset.mem_union.mp hC with hsing | hint
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsing; rw [Finset.card_singleton] at hcard; omega
  · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hint
    exact ⟨a, b, (Finset.mem_offDiag.mp hp).2.2, rfl⟩

private lemma cladeFamily_laminar (hd : IsThreePointUltrametric d) {A B : Finset ι}
    (hA : A ∈ cladeFamily d) (hB : B ∈ cladeFamily d) : Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  rcases Finset.mem_union.mp hA with hAs | hAi
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hAs
    exact if hi : i ∈ B then Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hi))
      else Or.inl (Finset.disjoint_singleton_left.mpr hi)
  · rcases Finset.mem_union.mp hB with hBs | hBi
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hBs
      exact if hj : j ∈ A then Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hj))
        else Or.inl (Finset.disjoint_singleton_right.mpr hj)
    · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp hAi; obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp hBi
      exact (le_total (d p₁.1 p₁.2) (d p₂.1 p₂.2)).elim
        (fun hr ↦ (ultraBall_subset_or_disjoint hd hr).imp id Or.inl)
        (fun hr ↦ (ultraBall_subset_or_disjoint hd hr).imp (fun h ↦ h.symm) Or.inr)

private lemma sup_offDiag_lt_of_ssubset (hd : IsThreePointUltrametric d) {A B : Finset ι}
    (hA : A ∈ cladeFamily d) (hB : B ∈ cladeFamily d) (hAB : A ⊂ B)
    (hSA : A.offDiag.Nonempty) (hSB : B.offDiag.Nonempty) :
    A.offDiag.sup' hSA (fun p ↦ d p.1 p.2) < B.offDiag.sup' hSB (fun p ↦ d p.1 p.2) := by
  have ⟨⟨x₀, y₀⟩, hxy₀⟩ := hSA; obtain ⟨hx₀, hy₀, hne₀⟩ := Finset.mem_offDiag.mp hxy₀
  have hcardA : 1 < A.card := Finset.one_lt_card.mpr ⟨x₀, hx₀, y₀, hy₀, hne₀⟩
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := eq_ultraBall_of_mem_cladeFamily_of_one_lt_card hA hcardA
  obtain ⟨a₂, b₂, hab₂, rfl⟩ :=
    eq_ultraBall_of_mem_cladeFamily_of_one_lt_card hB (hcardA.trans (Finset.card_lt_card hAB))
  rw [sup_offDiag_ultraBall_eq hd hab₁ hSA, sup_offDiag_ultraBall_eq hd hab₂ hSB]
  have ha₁B := hAB.subset (self_mem_ultraBall d a₁ _)
  have hb₁B := hAB.subset (mem_ultraBall_iff.mpr (Or.inr le_rfl))
  rw [← ultraBall_eq_of_mem hd ha₁B] at hb₁B hAB
  exact lt_of_le_of_ne ((mem_ultraBall_iff.mp hb₁B).resolve_left (Ne.symm hab₁))
    fun heq ↦ hAB.ne (by rw [heq])
variable [Nontrivial ι]
private lemma univ_mem_cladeFamily (d : ι → ι → ℝ) : (Finset.univ : Finset ι) ∈ cladeFamily d := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne ι
  obtain ⟨⟨a, b⟩, hp, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι).offDiag
    (fun p ↦ d p.1 p.2) ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      hab₀⟩⟩
  have heq : ultraBall d a (d a b) = Finset.univ := Finset.eq_univ_of_forall fun j ↦
    if hja : j = a then mem_ultraBall_iff.mpr (Or.inl hja) else mem_ultraBall_iff.mpr (Or.inr
      (hmax (a, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Ne.symm hja⟩)))
  exact heq ▸ ultraBall_mem_cladeFamily d (Finset.mem_offDiag.mp hp).2.2

private noncomputable def cladeRoot (d : ι → ι → ℝ) : CladeVert d :=
  ⟨Finset.univ, univ_mem_cladeFamily d⟩

private noncomputable def cladeSupersets (v : CladeVert d) : Finset (CladeVert d) :=
  Finset.univ.filter fun u : CladeVert d ↦ v.1 ⊂ u.1

private lemma cladeSupersets_nonempty {v : CladeVert d} (hv : v ≠ cladeRoot d) :
    (cladeSupersets v).Nonempty := ⟨cladeRoot d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
  ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ v.1, fun h ↦ hv (Subtype.ext h)⟩⟩⟩

private noncomputable def cladePar (d : ι → ι → ℝ) (v : CladeVert d) : CladeVert d :=
  if hv : v = cladeRoot d then cladeRoot d else Classical.choose (Finset.exists_min_image
    (cladeSupersets v) (fun u ↦ u.1.card) (cladeSupersets_nonempty hv))

private lemma ssubset_cladePar {v : CladeVert d} (hv : v ≠ cladeRoot d) :
    v.1 ⊂ (cladePar d v).1 := by
  have hm : cladePar d v ∈ cladeSupersets v := by simpa only [cladePar, hv, ↓reduceDIte] using
    (Classical.choose_spec (Finset.exists_min_image (cladeSupersets v) (fun u ↦ u.1.card)
      (cladeSupersets_nonempty hv))).1
  exact (Finset.mem_filter.mp hm).2

private lemma ssubset_iff_cladePar_subset (hd : IsThreePointUltrametric d)
    {v : CladeVert d} (hv : v ≠ cladeRoot d) (u : CladeVert d) :
    v.1 ⊂ u.1 ↔ (cladePar d v).1 ⊆ u.1 := by
  refine ⟨fun hvu ↦ ?_, fun hpu ↦ (ssubset_cladePar hv).trans_subset hpu⟩
  have hcard : (cladePar d v).1.card ≤ u.1.card := by
    simpa only [cladePar, hv, ↓reduceDIte] using (Classical.choose_spec
      (Finset.exists_min_image (cladeSupersets v) (fun w ↦ w.1.card)
        (cladeSupersets_nonempty hv))).2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩)
  obtain ⟨x, hx⟩ := nonempty_of_mem_cladeFamily v.2
  have hndisj := Finset.not_disjoint_iff.mpr ⟨x, (ssubset_cladePar hv).subset hx, hvu.subset hx⟩
  exact ((cladeFamily_laminar hd (cladePar d v).2 u.2).resolve_left hndisj).elim id
    fun hsup ↦ (Finset.eq_of_subset_of_card_le hsup hcard).symm.subset

private noncomputable def cladeGraph (d : ι → ι → ℝ) : SimpleGraph (CladeVert d) where
  Adj u v := (u ≠ cladeRoot d ∧ v = cladePar d u) ∨ (v ≠ cladeRoot d ∧ u = cladePar d v)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ h.elim
    (fun ⟨hu, heq⟩ ↦ (ssubset_cladePar hu).ne (congrArg Subtype.val heq))
    (fun ⟨hu, heq⟩ ↦ (ssubset_cladePar hu).ne (congrArg Subtype.val heq))⟩

private noncomputable def cladeEdgeEquiv (d : ι → ι → ℝ) :
    {v : CladeVert d // v ≠ cladeRoot d} ≃ (cladeGraph d).edgeSet :=
  Equiv.ofBijective (fun v ↦ ⟨s(v.1, cladePar d v.1), Or.inl ⟨v.2, rfl⟩⟩) ⟨fun v₁ v₂ heq ↦ by
    rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨h1, _⟩ | ⟨h1, h2⟩; · exact Subtype.ext h1
    have := Finset.card_lt_card (ssubset_cladePar v₁.2)
    have := Finset.card_lt_card (ssubset_cladePar v₂.2)
    have := congrArg (fun x ↦ x.1.card) h1; have := congrArg (fun x ↦ x.1.card) h2; omega,
    fun ⟨s, hs⟩ ↦ Sym2.ind (fun u w hs ↦ by
      have hs' : (cladeGraph d).Adj u w := hs
      rcases hs' with ⟨hu, hpar⟩ | ⟨hw, hpar⟩
      · subst hpar; exact ⟨⟨u, hu⟩, rfl⟩
      · subst hpar; exact ⟨⟨w, hw⟩, Subtype.ext Sym2.eq_swap⟩) s hs⟩

private lemma cladeGraph_isTree (d : ι → ι → ℝ) : (cladeGraph d).IsTree := by
  have hreach : ∀ v : CladeVert d, (cladeGraph d).Reachable v (cladeRoot d) := fun v ↦ by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι - v.1.card = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rcases eq_or_ne v (cladeRoot d) with rfl | hv; · rfl
      have := Finset.card_lt_card (ssubset_cladePar hv)
      have : (cladePar d v).1.card ≤ Fintype.card ι := Finset.card_le_univ _
      exact (SimpleGraph.Adj.reachable (Or.inl ⟨hv, rfl⟩)).trans
        (ih (Fintype.card ι - (cladePar d v).1.card) (by omega) _ rfl)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨{ preconnected := fun u v ↦ (hreach u).trans (hreach v).symm
            nonempty := ⟨cladeRoot d⟩ }, ?_⟩
  rw [← Nat.card_congr (cladeEdgeEquiv d), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have heq : Fintype.card {v : CladeVert d // v ≠ cladeRoot d} =
      ((Finset.univ : Finset (CladeVert d)).erase (cladeRoot d)).card :=
    (Fintype.card_coe _).symm ▸ Fintype.card_congr
      ⟨fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩,
        fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : 0 < Fintype.card (CladeVert d) := Fintype.card_pos_iff.mpr ⟨cladeRoot d⟩; omega

private lemma cladeGraph_child_and_isAncestor (hd : IsThreePointUltrametric d) (v : CladeVert d) :
    (v ≠ cladeRoot d → (cladeGraph_isTree d).IsChild (cladeRoot d) (cladePar d v) v) ∧
    (∀ u : CladeVert d, (cladeGraph_isTree d).IsAncestor (cladeRoot d) u v ↔ v.1 ⊆ u.1) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι - v.1.card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases eq_or_ne v (cladeRoot d) with rfl | hv
    · refine ⟨fun h ↦ absurd rfl h, fun u ↦ ?_⟩; rw [(cladeGraph_isTree d).isAncestor_root_iff]
      exact ⟨fun h ↦ h ▸ Finset.Subset.refl _,
        fun h ↦ Subtype.ext (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x))⟩
    · have := Finset.card_lt_card (ssubset_cladePar hv)
      have : (cladePar d v).1.card ≤ Fintype.card ι := Finset.card_le_univ _
      have ih_par := ih (Fintype.card ι - (cladePar d v).1.card) (by omega) (cladePar d v) rfl
      have hchild : (cladeGraph_isTree d).IsChild (cladeRoot d) (cladePar d v) v :=
        (((cladeGraph_isTree d).adj_iff_isChild_or_isChild (o := cladeRoot d)).mp
          (Or.inr ⟨hv, rfl⟩)).resolve_right fun hvp ↦
          (ssubset_cladePar hv).not_subset ((ih_par.2 v).mp hvp.isAncestor)
      refine ⟨fun _ ↦ hchild, fun u ↦ ?_⟩
      rw [(cladeGraph_isTree d).isAncestor_iff_eq_or_isAncestor_treeParent hv,
        (cladeGraph_isTree d).isAncestor_treeParent_of_isChild hchild, ih_par.2 u,
        ← ssubset_iff_cladePar_subset hd hv u, ssubset_iff_subset_ne]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ Finset.Subset.refl _) And.left,
        fun hsub ↦ if huv : u = v then Or.inl huv
          else Or.inr ⟨hsub, fun hval ↦ huv (Subtype.ext hval.symm)⟩⟩

private lemma exists_max_child_containing (hd : IsThreePointUltrametric d)
    {u : CladeVert d} {a : ι} (ha : a ∈ u.1) (hcard : 1 < u.1.card) :
    ∃ w : CladeVert d, w ≠ cladeRoot d ∧ cladePar d w = u ∧ a ∈ w.1 := by
  let S : Finset (CladeVert d) := Finset.univ.filter fun w ↦ a ∈ w.1 ∧ w.1 ⊂ u.1
  have hSne : S.Nonempty := ⟨cladeLeaf d a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_singleton_self a, ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr ha,
      fun heq ↦ by
        have hc : ({a} : Finset ι).card = u.1.card := congrArg Finset.card heq
        rw [Finset.card_singleton] at hc; omega⟩⟩⟩
  obtain ⟨w, hwS, hwmax⟩ := Finset.exists_max_image S (fun x ↦ x.1.card) hSne
  obtain ⟨-, haw, hwu⟩ := Finset.mem_filter.mp hwS
  have hw_root : w ≠ cladeRoot d := fun hr ↦
    hwu.not_subset (by rw [hr]; exact Finset.subset_univ u.1)
  have hpu := (ssubset_iff_cladePar_subset hd hw_root u).mp hwu
  refine ⟨w, hw_root, by_contra fun hne ↦ ?_, haw⟩
  have := Finset.card_lt_card (ssubset_cladePar hw_root)
  have := hwmax (cladePar d w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (ssubset_cladePar hw_root).subset haw,
    ssubset_iff_subset_ne.mpr ⟨hpu, fun hval ↦ hne (Subtype.ext hval)⟩⟩); omega

private lemma exists_two_children_cladePar (hd : IsThreePointUltrametric d)
    {u : CladeVert d} (hu_int : u ∉ Set.range (cladeLeaf d)) :
    ∃ w₁ w₂ : CladeVert d, w₁ ≠ w₂ ∧
      w₁ ≠ cladeRoot d ∧ cladePar d w₁ = u ∧ w₂ ≠ cladeRoot d ∧ cladePar d w₂ = u := by
  have hcard := one_lt_card_of_notMem_leaf hu_int
  obtain ⟨a, b, hab, hu_eq⟩ := eq_ultraBall_of_mem_cladeFamily_of_one_lt_card u.2 hcard
  obtain rfl : u = ⟨ultraBall d a (d a b), ultraBall_mem_cladeFamily d hab⟩ := Subtype.ext hu_eq
  have ha : a ∈ ultraBall d a (d a b) := self_mem_ultraBall d a (d a b)
  have hb : b ∈ ultraBall d a (d a b) := mem_ultraBall_iff.mpr (Or.inr le_rfl)
  obtain ⟨w₁, hw₁r, hw₁p, haw₁⟩ := exists_max_child_containing hd ha hcard
  obtain ⟨w₂, hw₂r, hw₂p, hbw₂⟩ := exists_max_child_containing hd hb hcard
  refine ⟨w₁, w₂, fun h12 ↦ ?_, hw₁r, hw₁p, hw₂r, hw₂p⟩; subst h12
  have hw₁_ssub : w₁.1 ⊂ ultraBall d a (d a b) := by
    have hss := ssubset_cladePar hw₁r; rwa [hw₁p] at hss
  have hab_w₁ : (a, b) ∈ w₁.1.offDiag := Finset.mem_offDiag.mpr ⟨haw₁, hbw₂, hab⟩
  have hSu : (ultraBall d a (d a b)).offDiag.Nonempty :=
    ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  have hlt := sup_offDiag_lt_of_ssubset hd w₁.2 (ultraBall_mem_cladeFamily d hab) hw₁_ssub
    ⟨(a, b), hab_w₁⟩ hSu
  rw [sup_offDiag_ultraBall_eq hd hab hSu] at hlt
  linarith [Finset.le_sup' (f := fun p : ι × ι ↦ d p.1 p.2) hab_w₁]

private lemma card_le_ncard_neighborSet {u : CladeVert d} {T : Finset (CladeVert d)}
    (h : ∀ x ∈ T, (cladeGraph d).Adj u x) : T.card ≤ ((cladeGraph d).neighborSet u).ncard := by
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard (s := (T : Set _))
    (t := (cladeGraph d).neighborSet u) (fun x hx ↦ h x (Finset.mem_coe.mp hx)) (Set.toFinite _)

private lemma cladeLeaf_ncard_le_one (d : ι → ι → ℝ) (i : ι) :
    ((cladeGraph d).neighborSet (cladeLeaf d i)).ncard ≤ 1 := by
  refine (Set.ncard_le_ncard (t := {cladePar d (cladeLeaf d i)}) (fun w hw ↦ ?_)
    (Set.finite_singleton _)).trans (by simp)
  rcases hw with ⟨_, rfl⟩ | ⟨hw_root, hpar⟩; · rfl
  have hss := ssubset_cladePar hw_root; rw [← hpar] at hss
  have hcard : w.1.card < ({i} : Finset ι).card := Finset.card_lt_card hss
  have := (nonempty_of_mem_cladeFamily w.2).card_pos; rw [Finset.card_singleton] at hcard; omega

private lemma three_le_ncard_of_internal (hd : IsThreePointUltrametric d)
    {u : CladeVert d} (hu_root : u ≠ cladeRoot d) (hu_int : u ∉ Set.range (cladeLeaf d)) :
    3 ≤ ((cladeGraph d).neighborSet u).ncard := by
  obtain ⟨w₁, w₂, h12, hw₁r, hw₁p, hw₂r, hw₂p⟩ := exists_two_children_cladePar hd hu_int
  have hpu_lt := Finset.card_lt_card (ssubset_cladePar hu_root)
  have := hw₁p ▸ Finset.card_lt_card (ssubset_cladePar hw₁r)
  have := hw₂p ▸ Finset.card_lt_card (ssubset_cladePar hw₂r)
  have hp1 : cladePar d u ≠ w₁ := fun h ↦ by rw [h] at hpu_lt; omega
  have hp2 : cladePar d u ≠ w₂ := fun h ↦ by rw [h] at hpu_lt; omega
  have hle := card_le_ncard_neighborSet (u := u) (T := {cladePar d u, w₁, w₂}) fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact Or.inl ⟨hu_root, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact Or.inr ⟨hw₁r, hw₁p.symm⟩
    rw [Finset.mem_singleton.mp hx]; exact Or.inr ⟨hw₂r, hw₂p.symm⟩
  rwa [Finset.card_insert_of_notMem (by simp [hp1, hp2]), Finset.card_pair h12] at hle

private noncomputable def cladeTreeGraph (hd : IsThreePointUltrametric d) :
    PhylogeneticTreeGraph ι (CladeVert d) where
  graph := cladeGraph d; isTree := cladeGraph_isTree d; finite_verts := inferInstance
  root := cladeRoot d; leaf := cladeLeaf d; leaf_ncard_le_one := cladeLeaf_ncard_le_one d
  no_nonroot_ncard_two u hu_root := by
    rcases em (u ∈ Set.range (cladeLeaf d)) with ⟨i, rfl⟩ | hu_leaf
    · have := cladeLeaf_ncard_le_one d i; omega
    · have := three_le_ncard_of_internal hd hu_root hu_leaf; omega
  leaves_cover_ncard_le_one u hu_root hle1 := by
    by_contra hu_int; have := three_le_ncard_of_internal hd hu_root hu_int; omega
  root_ncard_ne_one := by
    have hroot_int : cladeRoot d ∉ Set.range (cladeLeaf d) := fun ⟨i, hi⟩ ↦ by
      have hcard : Finset.univ.card = ({i} : Finset ι).card := congrArg (fun x ↦ x.1.card) hi.symm
      rw [Finset.card_univ, Finset.card_singleton] at hcard
      have := Fintype.one_lt_card (α := ι); omega
    obtain ⟨w₁, w₂, h12, hw₁r, hw₁p, hw₂r, hw₂p⟩ := exists_two_children_cladePar hd hroot_int
    have hle := card_le_ncard_neighborSet (u := cladeRoot d) (T := {w₁, w₂}) fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact Or.inr ⟨hw₁r, hw₁p.symm⟩
      rw [Finset.mem_singleton.mp hx]; exact Or.inr ⟨hw₂r, hw₂p.symm⟩
    rw [Finset.card_pair h12] at hle; omega

private noncomputable def cladeHeight (d : ι → ι → ℝ) (v : CladeVert d) : ℝ :=
  if h : v.1.offDiag.Nonempty then (1 / 2 : ℝ) * v.1.offDiag.sup' h (fun p ↦ d p.1 p.2) else 0

private noncomputable def cladeEquidistantTree (hd : IsThreePointUltrametric d) :
    EquidistantTree ι (CladeVert d) where
  toGraph := cladeTreeGraph hd; height := cladeHeight d
  height_leaf i := dite_eq_right_iff.mpr fun h ↦
    absurd h (by change ¬ ({i} : Finset ι).offDiag.Nonempty; simp)
  height_lt_of_internal_child u v hadj hlt hv_int := by
    change (cladeGraph d).dist (cladeRoot d) u < (cladeGraph d).dist (cladeRoot d) v at hlt
    have hchild : (cladeGraph_isTree d).IsChild (cladeRoot d) u v :=
      (((cladeGraph_isTree d).adj_iff_isChild_or_isChild (o := cladeRoot d)).mp
        hadj).resolve_right fun hvu ↦ by
        have hd_eq := hvu.vertexLength_eq; simp only [SimpleGraph.vertexLength_def] at hd_eq; omega
    have hv_ssub : v.1 ⊂ u.1 := (hchild.unique_parent
      ((cladeGraph_child_and_isAncestor hd v).1 hchild.ne_root)) ▸ ssubset_cladePar hchild.ne_root
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (one_lt_card_of_notMem_leaf hv_int)
    have hSv : v.1.offDiag.Nonempty := ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
    have hSu : u.1.offDiag.Nonempty :=
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hv_ssub.subset hx, hv_ssub.subset hy, hxy⟩⟩
    have := sup_offDiag_lt_of_ssubset hd v.2 u.2 hv_ssub hSv hSu
    simp only [cladeHeight, hSv, hSu, ↓reduceDIte]; linarith

private lemma cladeTreeGraph_lca_eq (hd : IsThreePointUltrametric d) {i j : ι} (hij : i ≠ j) :
    (cladeTreeGraph hd).lca i j = ⟨ultraBall d i (d i j), ultraBall_mem_cladeFamily d hij⟩ := by
  let b : CladeVert d := ⟨ultraBall d i (d i j), ultraBall_mem_cladeFamily d hij⟩
  have hchar : ∀ u : CladeVert d, (cladeGraph_isTree d).IsAncestor (cladeRoot d) u b ↔
      (cladeGraph_isTree d).IsAncestor (cladeRoot d) u (cladeLeaf d i) ∧
        (cladeGraph_isTree d).IsAncestor (cladeRoot d) u (cladeLeaf d j) := fun u ↦ by
    rw [(cladeGraph_child_and_isAncestor hd b).2 u,
      (cladeGraph_child_and_isAncestor hd (cladeLeaf d i)).2 u,
      (cladeGraph_child_and_isAncestor hd (cladeLeaf d j)).2 u]
    change ultraBall d i (d i j) ⊆ u.1 ↔ ({i} : Finset ι) ⊆ u.1 ∧ ({j} : Finset ι) ⊆ u.1
    rw [Finset.singleton_subset_iff, Finset.singleton_subset_iff]
    refine ⟨fun h ↦ ⟨h (self_mem_ultraBall d i _), h (mem_ultraBall_iff.mpr (Or.inr le_rfl))⟩,
      fun ⟨hi, hj⟩ ↦ ?_⟩
    obtain ⟨a₁, b₁, -, hu_eq⟩ := eq_ultraBall_of_mem_cladeFamily_of_one_lt_card u.2
      (Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩)
    rw [hu_eq] at hi hj ⊢; rw [← ultraBall_eq_of_mem hd hi] at hj ⊢
    exact ultraBall_mono ((mem_ultraBall_iff.mp hj).resolve_left (Ne.symm hij))
  exact (cladeTreeGraph hd).isTree.isAncestor_antisymm
    ((hchar _).mpr ⟨(cladeTreeGraph hd).lca_isAncestor_left i j,
      (cladeTreeGraph hd).lca_isAncestor_right i j⟩)
    (((cladeTreeGraph hd).isAncestor_lca_iff_isAncestor).mpr
      ((hchar b).mp ((cladeTreeGraph hd).isTree.isAncestor_refl _ b)))
end NontrivialConstruction

/-- **Equidistant Tree Representation of Three-Point Ultrametrics**: every three-point ultrametric
`d` on a finite type `ι : Type u` equals `T.treeDist` for a finite equidistant `ι`-tree `T`. -/
theorem exists_equidistantTree_of_isThreePointUltrametric [Finite ι] {d : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) :
    ∃ (V : Type u) (_ : Fintype V) (T : EquidistantTree ι V), T.treeDist = d := by
  classical
  have := Fintype.ofFinite ι; by_cases hsub : Subsingleton ι
  · refine ⟨ULift.{u} PUnit, inferInstance, subsingletonEquidistantTree, ?_⟩
    ext i j; rw [Subsingleton.elim i j, EquidistantTree.treeDist_self, hd.diag]
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    refine ⟨CladeVert d, inferInstance, cladeEquidistantTree hd, ?_⟩
    ext i j; rcases eq_or_ne i j with rfl | hij; · rw [EquidistantTree.treeDist_self, hd.diag]
    rw [(cladeEquidistantTree hd).treeDist_of_ne hij]; dsimp only [cladeEquidistantTree]
    rw [cladeTreeGraph_lca_eq hd hij]
    have hS : (ultraBall d i (d i j)).offDiag.Nonempty := ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨self_mem_ultraBall d i _, mem_ultraBall_iff.mpr (Or.inr le_rfl), hij⟩⟩
    simp only [cladeHeight, hS, ↓reduceDIte, sup_offDiag_ultraBall_eq hd hij hS]; ring

/-- A function `d` on a finite taxon type `ι : Type u` is a three-point ultrametric iff
`d = T.treeDist` for some equidistant phylogenetic `ι`-tree `T` on a vertex type in `Type u`. -/
theorem isThreePointUltrametric_iff_exists_equidistantTree [Finite ι] (d : ι → ι → ℝ) :
    IsThreePointUltrametric d ↔ ∃ (V : Type u) (T : EquidistantTree ι V), T.treeDist = d :=
  ⟨fun hd ↦ let ⟨V, _, T, hT⟩ := exists_equidistantTree_of_isThreePointUltrametric hd; ⟨V, T, hT⟩,
   fun ⟨_, T, hT⟩ ↦ hT ▸ T.isThreePointUltrametric_treeDist⟩

/-- Every classical ultrametric dissimilarity `d` on a finite taxon type `ι : Type u` is realized
by a finite equidistant phylogenetic `ι`-tree with everywhere nonnegative vertex heights. -/
theorem exists_equidistantTree_nonneg_of_isUltrametricDissimilarity [Finite ι] {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) :
    ∃ (V : Type u) (_ : Fintype V) (T : EquidistantTree ι V),
      (∀ v : V, 0 ≤ T.height v) ∧ T.treeDist = d := by
  classical
  by_cases hsub : Subsingleton ι
  · refine ⟨ULift.{u} PUnit, inferInstance, subsingletonEquidistantTree, fun _ ↦ le_rfl, ?_⟩
    ext i j; rw [Subsingleton.elim i j, EquidistantTree.treeDist_self, hd.diag]
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨V, hV, T, hT⟩ :=
      exists_equidistantTree_of_isThreePointUltrametric hd.isThreePointUltrametric
    refine ⟨V, hV, T, fun v ↦ ?_, hT⟩
    by_cases hv : v ∈ Set.range T.toGraph.leaf
    · obtain ⟨i, rfl⟩ := hv; rw [T.height_leaf]
    · obtain ⟨i, j, hij, rfl⟩ := T.toGraph.exists_ne_lca_eq_of_notMem_range_leaf hv
      have hdist : T.treeDist i j = d i j := congrFun (congrFun hT i) j
      rw [T.treeDist_of_ne hij] at hdist; linarith [hd.nonneg i j]

/-- A function `d` on a finite taxon type `ι : Type u` is a classical ultrametric dissimilarity iff
`d = T.treeDist` for some equidistant phylogenetic `ι`-tree `T` with nonnegative vertex heights. -/
theorem isUltrametricDissimilarity_iff_exists_equidistantTree [Finite ι] (d : ι → ι → ℝ) :
    IsUltrametricDissimilarity d ↔
      ∃ (V : Type u) (T : EquidistantTree ι V), (∀ v : V, 0 ≤ T.height v) ∧ T.treeDist = d :=
  ⟨fun hd ↦ let ⟨V, _, T, hnn, hT⟩ := exists_equidistantTree_nonneg_of_isUltrametricDissimilarity hd
    ⟨V, T, hnn, hT⟩,
   fun ⟨_, T, hnn, hT⟩ ↦ hT ▸ T.isUltrametricDissimilarity_treeDist_of_height_nonneg hnn⟩

/-- Concrete non-classical witness on `Fin 3`: a finite equidistant `Fin 3`-tree with `d 0 1 = -2`
and `d 0 2 = d 1 2 = -1` displaying `01|2` that is not a classical nonnegative ultrametric. -/
theorem exists_nonclassical_threePointUltrametric_equidistantTree_fin_three :
    ∃ (V : Type) (_ : Fintype V) (T : EquidistantTree (Fin 3) V),
      T.treeDist 0 1 = -2 ∧ T.treeDist 0 2 = -1 ∧ T.treeDist 1 2 = -1 ∧
      HasRootedTriple T.treeDist 0 1 2 ∧
      IsThreePointUltrametric T.treeDist ∧ ¬ IsUltrametricDissimilarity T.treeDist := by
  let d : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -2 else -1
  have hd : IsThreePointUltrametric d := by
    rw [isThreePointUltrametric_iff, isDissimilarityMap_iff]
    refine ⟨⟨fun i ↦ by simp [d], fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [d]⟩,
      fun i j k hij hik hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [d]⟩
  obtain ⟨V, hV, T, hT⟩ := exists_equidistantTree_of_isThreePointUltrametric hd
  refine ⟨V, hV, T, ?_⟩; rw [hT]
  refine ⟨by norm_num [d], by norm_num [d], by norm_num [d], ?_, hd, fun hcl ↦ ?_⟩
  · rw [hasRootedTriple_iff]; norm_num [d]
  · have := hcl.nonneg 0 1; norm_num [d] at this

end PhylogeneticTree
