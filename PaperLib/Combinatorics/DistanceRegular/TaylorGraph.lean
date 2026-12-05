module

public import PaperLib.Combinatorics.DistanceRegular.Defs
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic

/-!
# Taylor Graphs, Parity of Common Neighbors, and Concrete Realizations

Theory of Taylor graphs ($2$-antipodal distance-regular graphs of diameter $3$), their canonical
antipodal involution automorphism, Brouwer--Cohen--Neumaier Theorem 1.5.3 on the parity of
adjacent common-neighbor counts $\lambda$, bridges to edge-regularity and non-strong-regularity,
and concrete realizations on the $3$-cube $Q_3$ (`SimpleGraph.hypercubeGraph 3`) and regular
icosahedron (`SimpleGraph.icosahedronGraph`).

## Main declarations

* `SimpleGraph.IsDistanceRegularGraph.exists_isEdgeRegularWith`,
  `SimpleGraph.IsDistanceRegularGraph.isEdgeRegular`,
  `SimpleGraph.IsDistanceRegularOfDiam.isEdgeRegular`,
  `SimpleGraph.IsAntipodalWith.not_isSRGWith`, `SimpleGraph.IsAntipodalWith.not_isStronglyRegular`:
  bridges to edge-regular and strongly regular graphs.
* `SimpleGraph.IsTaylorGraph`, `SimpleGraph.isTaylorGraph_def`, `SimpleGraph.isTaylorGraph_iff`,
  `SimpleGraph.Iso.isTaylorGraph_iff`, `SimpleGraph.IsTaylorGraph.card_verts_eq`,
  `SimpleGraph.IsTaylorGraph.existsUnique_edist_eq_three`, `SimpleGraph.IsTaylorGraph.antipode`,
  `SimpleGraph.IsTaylorGraph.antipodeIso`: Taylor-graph predicate, API, and antipodal automorphism.
* `SimpleGraph.IsTaylorGraph.add_card_commonNeighbors_eq_of_edist_eq_two`,
  `SimpleGraph.IsTaylorGraph.even_of_isEdgeRegularWith`,
  `SimpleGraph.IsTaylorGraph.two_dvd_add_two_of_isEdgeRegularWith`:
  Brouwer--Cohen--Neumaier Theorem 1.5.3 (`Even l` and `2 ∣ l + 2`).
* `hypercubeGraph 3` and `icosahedronGraph` realizations, `SimpleGraph.icosahedronAntipode`,
  `SimpleGraph.icosahedronGraph_antipodalRel_iff`,
  `SimpleGraph.instDecidableRelAntipodalRelIcosahedronGraph`,
  `SimpleGraph.not_isTaylorGraph_top_bool`, `SimpleGraph.exists_isTaylorGraph`,
  `SimpleGraph.exists_not_isTaylorGraph`: concrete realizations and `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/- Distance-regular and antipodal bridges to edge-regularity -/

section Bridges

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every finite distance-regular graph is edge-regular for some parameters `(v, k, l)`. -/
theorem IsDistanceRegularGraph.exists_isEdgeRegularWith (h : G.IsDistanceRegularGraph) :
    ∃ v k l, G.IsEdgeRegularWith v k l := by
  have := h.nonempty
  obtain ⟨k, l, hreg, hcn⟩ := h.exists_isRegularOfDegree_and_card_commonNeighbors
  exact ⟨Fintype.card V, k, l, isEdgeRegularWith_iff.mpr ⟨rfl, Fintype.card_pos, hreg, hcn⟩⟩

/-- Every finite distance-regular graph is edge-regular. -/
theorem IsDistanceRegularGraph.isEdgeRegular (h : G.IsDistanceRegularGraph) : G.IsEdgeRegular :=
  isEdgeRegular_iff.mpr h.exists_isEdgeRegularWith

/-- Every finite distance-regular graph of diameter `d` is edge-regular. -/
theorem IsDistanceRegularOfDiam.isEdgeRegular {d : ℕ} (h : G.IsDistanceRegularOfDiam d) :
    G.IsEdgeRegular := h.isDistanceRegularGraph.isEdgeRegular

/-- No diameter-`3` `a`-antipodal graph is strongly regular with parameters `(v, k, l, μ)`. -/
theorem IsAntipodalWith.not_isSRGWith {a v k l μ : ℕ} (ha : G.IsAntipodalWith 3 a) :
    ¬ G.IsSRGWith v k l μ := fun hsrg ↦ by
  obtain ⟨x⟩ := ha.nonempty
  obtain ⟨y, hydist, hypos⟩ := ha.exists_edist_eq_two_and_one_le_card_commonNeighbors x
  obtain ⟨hyne, hynadj, _⟩ := edist_eq_two_iff.mp hydist
  have hμ_pos : 1 ≤ μ := hsrg.of_not_adj hyne hynadj ▸ hypos
  obtain ⟨z, hzmem, hzx⟩ := Finset.exists_mem_ne (ha.card_antipodalFibre_eq x ▸ ha.two_le) x
  have hzdist : G.edist x z = 3 :=
    (antipodalRelAt_iff.mp (mem_antipodalFibre_iff.mp hzmem)).resolve_left hzx.symm
  obtain ⟨hzne, hznadj, hzempty⟩ := two_lt_edist_iff.mp (by rw [hzdist]; decide)
  have hμ_zero : μ = 0 := by
    have h0 := hsrg.of_not_adj hzne hznadj; simp [hzempty] at h0; exact h0.symm
  omega

/-- No diameter-`3` `a`-antipodal graph is strongly regular. -/
theorem IsAntipodalWith.not_isStronglyRegular {a : ℕ} (ha : G.IsAntipodalWith 3 a) :
    ¬ G.IsStronglyRegular := by
  rw [isStronglyRegular_iff]; rintro ⟨_, _, _, _, hsrg⟩; exact ha.not_isSRGWith hsrg

end Bridges

/- Taylor graphs and antipodal involution API -/

section TaylorGraph

variable [Fintype V]

/-- A finite simple graph `G` is a *Taylor graph* if it is distance-regular of diameter `3` and
`2`-antipodal of diameter `3`. -/
def IsTaylorGraph (G : SimpleGraph V) : Prop :=
  G.IsDistanceRegularOfDiam 3 ∧ G.IsAntipodalWith 3 2

/-- Definitional unfolding of `SimpleGraph.IsTaylorGraph`. -/
theorem isTaylorGraph_def (G : SimpleGraph V) :
    G.IsTaylorGraph ↔ G.IsDistanceRegularOfDiam 3 ∧ G.IsAntipodalWith 3 2 := Iff.rfl

@[simp, grind =]
theorem isTaylorGraph_iff {G : SimpleGraph V} :
    G.IsTaylorGraph ↔ G.IsDistanceRegularOfDiam 3 ∧ G.IsAntipodalWith 3 2 := Iff.rfl

section Projections

variable {G : SimpleGraph V}

/-- Distance-regularity of diameter `3` projection from `IsTaylorGraph`. -/
theorem IsTaylorGraph.isDistanceRegularOfDiam (h : G.IsTaylorGraph) :
    G.IsDistanceRegularOfDiam 3 := h.1

/-- Distance-regularity projection from `IsTaylorGraph`. -/
theorem IsTaylorGraph.isDistanceRegularGraph (h : G.IsTaylorGraph) : G.IsDistanceRegularGraph :=
  h.1.isDistanceRegularGraph

/-- `2`-antipodality of diameter `3` projection from `IsTaylorGraph`. -/
theorem IsTaylorGraph.isAntipodalWith (h : G.IsTaylorGraph) : G.IsAntipodalWith 3 2 := h.2

/-- Nonemptiness of the vertex set of a Taylor graph. -/
theorem IsTaylorGraph.nonempty (h : G.IsTaylorGraph) : Nonempty V := h.2.nonempty

/-- Every Taylor graph is connected. -/
theorem IsTaylorGraph.connected (h : G.IsTaylorGraph) : G.Connected := h.2.connected

/-- Every Taylor graph has extended diameter `3`. -/
theorem IsTaylorGraph.ediam_eq (h : G.IsTaylorGraph) : G.ediam = 3 := h.1.ediam_eq

/-- Every Taylor graph has diameter `3`. -/
theorem IsTaylorGraph.diam_eq (h : G.IsTaylorGraph) : G.diam = 3 := h.1.diam_eq

/-- Every Taylor graph is edge-regular. -/
theorem IsTaylorGraph.isEdgeRegular [DecidableRel G.Adj] (h : G.IsTaylorGraph) :
    G.IsEdgeRegular := h.isDistanceRegularGraph.isEdgeRegular

/-- No Taylor graph is strongly regular. -/
theorem IsTaylorGraph.not_isStronglyRegular [DecidableRel G.Adj] (h : G.IsTaylorGraph) :
    ¬ G.IsStronglyRegular := h.isAntipodalWith.not_isStronglyRegular

/-- `SimpleGraph.IsTaylorGraph` is invariant under graph isomorphism. -/
theorem Iso.isTaylorGraph_iff [Fintype W] {H : SimpleGraph W} (f : G ≃g H) :
    G.IsTaylorGraph ↔ H.IsTaylorGraph := by
  rw [SimpleGraph.isTaylorGraph_iff, SimpleGraph.isTaylorGraph_iff,
    f.isDistanceRegularOfDiam_iff, f.isAntipodalWith_iff]

/-- Every `k`-regular Taylor graph has `2 * (k + 1)` vertices. -/
theorem IsTaylorGraph.card_verts_eq [G.LocallyFinite] (h : G.IsTaylorGraph) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : Fintype.card V = 2 * (k + 1) :=
  h.isAntipodalWith.card_eq_mul_add_one_of_isRegularOfDegree h.isDistanceRegularOfDiam hreg

/-- Every vertex `x` in a Taylor graph has a unique vertex at distance `3` from `x`. -/
theorem IsTaylorGraph.existsUnique_edist_eq_three (h : G.IsTaylorGraph) (x : V) :
    ∃! y : V, G.edist x y = 3 := by
  obtain ⟨y, hy⟩ :=
    Finset.card_eq_one.mp (by simpa using h.isAntipodalWith.card_distSphereFinset_three_eq x)
  exact ⟨y, mem_distSphereFinset.mp (hy ▸ Finset.mem_singleton_self y),
    fun z hz ↦ Finset.mem_singleton.mp (hy ▸ mem_distSphereFinset.mpr hz)⟩

/-- The unique antipode of a vertex `x` at distance `3` in a Taylor graph `G`. -/
noncomputable def IsTaylorGraph.antipode (h : G.IsTaylorGraph) (x : V) : V :=
  Classical.choose (h.existsUnique_edist_eq_three x)

/-- Definitional unfolding of `SimpleGraph.IsTaylorGraph.antipode`. -/
theorem IsTaylorGraph.antipode_def (h : G.IsTaylorGraph) (x : V) :
    h.antipode x = Classical.choose (h.existsUnique_edist_eq_three x) := rfl

/-- The antipode of `x` in a Taylor graph is at extended distance `3` from `x`. -/
@[simp]
theorem IsTaylorGraph.edist_antipode (h : G.IsTaylorGraph) (x : V) :
    G.edist x (h.antipode x) = 3 := (Classical.choose_spec (h.existsUnique_edist_eq_three x)).1

/-- Every vertex in a Taylor graph is distinct from its antipode. -/
theorem IsTaylorGraph.antipode_ne (h : G.IsTaylorGraph) (x : V) : h.antipode x ≠ x := fun heq ↦ by
  have hdist := h.edist_antipode x; rw [heq, edist_self] at hdist
  exact (by decide : (0 : ℕ∞) ≠ 3) hdist

/-- Taking the antipode in a Taylor graph is an involution. -/
@[simp]
theorem IsTaylorGraph.antipode_antipode (h : G.IsTaylorGraph) (x : V) :
    h.antipode (h.antipode x) = x :=
  ((Classical.choose_spec (h.existsUnique_edist_eq_three (h.antipode x))).2 x
    (edist_comm.trans (h.edist_antipode x))).symm

/-- Characterization of the antipode in a Taylor graph via distance `3`. -/
theorem IsTaylorGraph.antipode_eq_iff (h : G.IsTaylorGraph) {x y : V} :
    h.antipode x = y ↔ G.edist x y = 3 :=
  ⟨fun heq ↦ heq ▸ h.edist_antipode x,
   fun hdist ↦ ((Classical.choose_spec (h.existsUnique_edist_eq_three x)).2 y hdist).symm⟩

/-- In a Taylor graph, the antipodal fibre of `x` is the unordered pair `{x, h.antipode x}`. -/
theorem IsTaylorGraph.antipodalFibre_eq_pair [DecidableEq V] (h : G.IsTaylorGraph) (x : V) :
    G.antipodalFibre 3 x = {x, h.antipode x} := by
  ext y
  simp only [mem_antipodalFibre_iff, antipodalRelAt_iff, Nat.cast_ofNat, ← h.antipode_eq_iff,
    Finset.mem_insert, Finset.mem_singleton, eq_comm (a := x), eq_comm (a := h.antipode x)]

/-- No vertex in a Taylor graph is adjacent to its antipode. -/
theorem IsTaylorGraph.not_adj_antipode (h : G.IsTaylorGraph) (x : V) :
    ¬ G.Adj x (h.antipode x) := fun hadj ↦
  (by decide : (1 : ℕ∞) ≠ 3) ((edist_eq_one_iff_adj.mpr hadj).symm.trans (h.edist_antipode x))

private lemma notMem_antipodalFibre_of_ne (h : G.IsTaylorGraph) {x y : V}
    (hyx : y ≠ x) (hyax : y ≠ h.antipode x) : y ∉ G.antipodalFibre 3 x := by
  rw [mem_antipodalFibre_iff, antipodalRelAt_iff]
  simp only [Nat.cast_ofNat, ← h.antipode_eq_iff, not_or]; exact ⟨hyx.symm, hyax.symm⟩

private lemma not_adj_antipode_of_adj (h : G.IsTaylorGraph) {x y : V}
    (hadj : G.Adj x y) : ¬ G.Adj x (h.antipode y) := fun hadj' ↦ by
  have htri := G.edist_triangle (u := y) (v := x) (w := h.antipode y)
  rw [h.edist_antipode y, edist_eq_one_iff_adj.mpr hadj.symm,
    edist_eq_one_iff_adj.mpr hadj'] at htri
  exact absurd htri (by decide)

/-- In a Taylor graph, a vertex `y` is adjacent to `h.antipode x` if and only if
`G.edist x y = 2`. -/
theorem IsTaylorGraph.adj_antipode_iff_edist_eq_two (h : G.IsTaylorGraph) (x y : V) :
    G.Adj y (h.antipode x) ↔ G.edist x y = 2 := by
  classical
  by_cases hyx : y = x
  · subst hyx; exact iff_of_false (h.not_adj_antipode y) (by simp)
  by_cases hyax : y = h.antipode x
  · subst hyax; refine iff_of_false (G.loopless.irrefl _) ?_; rw [h.edist_antipode]; decide
  have hy_notMem := notMem_antipodalFibre_of_ne h hyx hyax
  have hcard1 := h.isAntipodalWith.card_neighborFinset_inter_antipodalFibre_eq_one
    h.isDistanceRegularOfDiam hy_notMem
  refine ⟨fun hadj ↦ ?_, fun hdist2 ↦ ?_⟩
  · rcases h.isAntipodalWith.edist_eq_one_or_two_of_notMem_antipodalFibre hy_notMem with h1 | h2
    · exact (not_adj_antipode_of_adj h (edist_eq_one_iff_adj.mp h1).symm hadj).elim
    · exact h2
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp (hcard1.symm ▸ Nat.one_pos)
    rw [Finset.mem_inter, mem_neighborFinset, h.antipodalFibre_eq_pair x, Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz.2 with rfl | rfl
    · exact absurd (hdist2 ▸ edist_eq_one_iff_adj.mpr hz.1.symm) (by decide)
    · exact hz.1

/-- Taking antipodes in a Taylor graph preserves adjacency. -/
theorem IsTaylorGraph.adj_antipode_of_adj (h : G.IsTaylorGraph) {x y : V}
    (hadj : G.Adj x y) : G.Adj (h.antipode x) (h.antipode y) := by
  have hne1 : h.antipode x ≠ y := fun heq ↦ h.not_adj_antipode x (heq ▸ hadj)
  have hne2 : h.antipode x ≠ h.antipode y := fun heq ↦
    hadj.ne (by simpa using congrArg h.antipode heq)
  rcases h.isAntipodalWith.edist_eq_one_or_two_of_notMem_antipodalFibre
      (notMem_antipodalFibre_of_ne h hne1 hne2) with h1 | h2
  · exact (not_adj_antipode_of_adj h hadj.symm (edist_eq_one_iff_adj.mp h1)).elim
  · exact (h.adj_antipode_iff_edist_eq_two y (h.antipode x)).mpr h2

/-- The canonical antipodal involution of a Taylor graph `G`, bundled as a graph automorphism
`G ≃g G`. -/
noncomputable def IsTaylorGraph.antipodeIso (h : G.IsTaylorGraph) : G ≃g G where
  toFun := h.antipode
  invFun := h.antipode
  left_inv := h.antipode_antipode
  right_inv := h.antipode_antipode
  map_rel_iff' := ⟨fun hadj ↦ by simpa using h.adj_antipode_of_adj hadj, h.adj_antipode_of_adj⟩

@[simp]
theorem IsTaylorGraph.antipodeIso_apply (h : G.IsTaylorGraph) (x : V) :
    h.antipodeIso x = h.antipode x := rfl

@[simp]
theorem IsTaylorGraph.antipodeIso_symm_apply (h : G.IsTaylorGraph) (x : V) :
    h.antipodeIso.symm x = h.antipode x := rfl

end Projections

end TaylorGraph

/- Brouwer--Cohen--Neumaier Theorem 1.5.3: parity of λ -/

section Parity

private lemma edist_eq_two_of_path_two {G : SimpleGraph V} {u a v : V}
    (h1 : G.Adj u a) (h2 : G.Adj a v) (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : G.edist u v = 2 :=
  edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨a, G.mem_commonNeighbors.mpr ⟨h1, h2.symm⟩⟩⟩

variable [Fintype V] {G : SimpleGraph V}

/-- In a `k`-regular Taylor graph where adjacent vertices share `l` common neighbors, any pair
`x, y` at distance `2` satisfies `l + Fintype.card (G.commonNeighbors x y) + 1 = k`. -/
theorem IsTaylorGraph.add_card_commonNeighbors_eq_of_edist_eq_two [DecidableRel G.Adj]
    (h : G.IsTaylorGraph) {k l : ℕ} (hreg : G.IsRegularOfDegree k)
    (hcn : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = l)
    {x y : V} (hxy : G.edist x y = 2) :
    l + Fintype.card (G.commonNeighbors x y) + 1 = k := by
  classical
  let y' := h.antipode y
  have hadj_xy' : G.Adj x y' := (h.adj_antipode_iff_edist_eq_two y x).mpr (edist_comm.trans hxy)
  have hy'_mem : y' ∈ G.neighborFinset x := (mem_neighborFinset G x y').mpr hadj_xy'
  have hnot_adj_xy : ¬ G.Adj x y := (edist_eq_two_iff.mp hxy).2.1
  have hpart : (G.neighborFinset x).erase y' =
      (G.neighborFinset x ∩ G.neighborFinset y') ∪ (G.neighborFinset x ∩ G.neighborFinset y) := by
    ext w
    simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_union, Finset.mem_inter]
    refine ⟨fun ⟨hwy', hxw⟩ ↦ ?_, ?_⟩
    · have hwy : w ≠ y := fun heq ↦ hnot_adj_xy (heq ▸ hxw)
      have hcard1 := h.isAntipodalWith.card_neighborFinset_inter_antipodalFibre_eq_one
        h.isDistanceRegularOfDiam (notMem_antipodalFibre_of_ne h hwy hwy')
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (hcard1.symm ▸ Nat.one_pos)
      rw [Finset.mem_inter, mem_neighborFinset, h.antipodalFibre_eq_pair y, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact Or.inr ⟨hxw, hz.1.symm⟩
      · exact Or.inl ⟨hxw, hz.1.symm⟩
    · rintro (⟨hxw, hy'w⟩ | ⟨hxw, hyw⟩)
      · exact ⟨hy'w.ne.symm, hxw⟩
      · exact ⟨fun heq ↦ h.not_adj_antipode y (by subst heq; exact hyw), hxw⟩
  have hdisj : Disjoint (G.neighborFinset x ∩ G.neighborFinset y')
      (G.neighborFinset x ∩ G.neighborFinset y) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      simp only [Finset.mem_inter, mem_neighborFinset] at hw1 hw2
      exact not_adj_antipode_of_adj h hw2.2.symm hw1.2.symm
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_inter_eq_card_commonNeighbors,
    card_neighborFinset_inter_eq_card_commonNeighbors, hcn x y' hadj_xy'] at hcard
  have herase := Finset.card_erase_add_one hy'_mem
  rw [card_neighborFinset_eq_degree, hreg.degree_eq x, hcard] at herase
  exact herase

private lemma exists_bcn_triple (h : G.IsTaylorGraph) :
    ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ z ≠ y ∧ ¬ G.Adj y z ∧ G.edist x (h.antipode z) = 2 := by
  classical
  obtain ⟨x⟩ := h.nonempty
  obtain ⟨z', hxz', hpos⟩ := h.isAntipodalWith.exists_edist_eq_two_and_one_le_card_commonNeighbors x
  obtain ⟨⟨y, hxy, hyz'⟩⟩ := Fintype.card_pos_iff.mp hpos
  let z := h.antipode z'
  have hxz : G.Adj x z := (by
    simpa [z] using h.antipodeIso.map_adj_iff.mpr
      ((h.adj_antipode_iff_edist_eq_two x z').mpr hxz') : G.Adj z x).symm
  have hzy : z ≠ y := fun heq ↦ h.not_adj_antipode z' (by simpa [z, heq] using hyz')
  have hnadj : ¬ G.Adj y z := fun hyz ↦ not_adj_antipode_of_adj h hyz (by simpa [z] using hyz'.symm)
  exact ⟨x, y, z, hxy, hxz, hzy, hnadj, by simpa [z] using hxz'⟩

/-- **Brouwer--Cohen--Neumaier Theorem 1.5.3**: in any Taylor graph with edge-regular parameters
`(v, k, l)`, the adjacent common-neighbor parameter `l` is even. -/
theorem IsTaylorGraph.even_of_isEdgeRegularWith [DecidableRel G.Adj] {v k l : ℕ}
    (h : G.IsTaylorGraph) (hG : G.IsEdgeRegularWith v k l) : Even l := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hzy, hnadj, hxz'⟩ := exists_bcn_triple h
  let z' := h.antipode z
  have hyz' : G.Adj y z' := (h.adj_antipode_iff_edist_eq_two z y).mpr
    (edist_eq_two_of_path_two hxz.symm hxy hzy fun ha ↦ hnadj ha.symm)
  let A := G.neighborFinset x ∩ G.neighborFinset y
  let B := G.neighborFinset x ∩ G.neighborFinset z
  let S := G.neighborFinset y ∩ G.neighborFinset z'
  have hS1 : S.filter (fun w ↦ G.Adj x w) = A \ B := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff, S, A, B]
    refine ⟨fun ⟨⟨hyw, hz'w⟩, hxw⟩ ↦ ⟨⟨hxw, hyw⟩, fun ⟨_, hzw⟩ ↦
        not_adj_antipode_of_adj h hzw.symm hz'w.symm⟩,
      fun ⟨⟨hxw, hyw⟩, hnot⟩ ↦ ⟨⟨hyw, ((h.adj_antipode_iff_edist_eq_two z w).mpr
        (edist_eq_two_of_path_two hxz.symm hxw (fun heq ↦ hnadj (heq ▸ hyw))
          fun hzw ↦ hnot ⟨hxw, hzw⟩)).symm⟩, hxw⟩⟩
  have hS2 : (S.filter (fun w ↦ ¬ G.Adj x w)).card = (B \ A).card := by
    refine Finset.card_bij (fun w _ ↦ h.antipode w) (fun w hw ↦ ?_)
      (fun w₁ _ w₂ _ heq ↦ by simpa using congrArg h.antipode heq) (fun u hu ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff,
        S, B, A] at hw ⊢
      rcases hw with ⟨⟨hyw, hz'w⟩, hnxw⟩
      have hzu : G.Adj z (h.antipode w) := by
        simpa [z'] using h.antipodeIso.map_adj_iff.mpr hz'w
      have hne_wx : w ≠ x := fun heq ↦ by
        rw [heq] at hz'w; rw [edist_eq_one_iff_adj.mpr hz'w.symm] at hxz'
        exact absurd hxz' (by decide)
      have hne_wax : w ≠ h.antipode x := fun heq ↦
        not_adj_antipode_of_adj h hxy.symm (heq ▸ hyw)
      have hnotMem := notMem_antipodalFibre_of_ne h
        (fun heq ↦ hne_wax ((h.antipode_antipode w).symm.trans (congrArg h.antipode heq)))
        (fun heq ↦ hne_wx ((h.antipode_antipode w).symm.trans
          ((congrArg h.antipode heq).trans (h.antipode_antipode x))))
      have hxu : G.Adj x (h.antipode w) := by
        rcases h.isAntipodalWith.edist_eq_one_or_two_of_notMem_antipodalFibre hnotMem with h1 | h2
        · exact edist_eq_one_iff_adj.mp h1
        · have hax := (h.adj_antipode_iff_edist_eq_two (h.antipode w) x).mpr (edist_comm.trans h2)
          rw [h.antipode_antipode] at hax; exact (hnxw hax).elim
      exact ⟨⟨hxu, hzu⟩, fun ⟨_, hyu⟩ ↦ not_adj_antipode_of_adj h hyw hyu⟩
    · simp only [Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset, Finset.mem_filter,
        B, A, S] at hu ⊢
      rcases hu with ⟨⟨hxu, hzu⟩, hnot⟩
      refine ⟨h.antipode u, ⟨⟨?_, ?_⟩, not_adj_antipode_of_adj h hxu⟩, h.antipode_antipode u⟩
      · exact (h.adj_antipode_iff_edist_eq_two u y).mpr (edist_eq_two_of_path_two hxu.symm hxy
          (fun heq ↦ hnadj (heq ▸ hzu).symm) (fun ha ↦ hnot ⟨hxu, ha.symm⟩))
      · simpa [z'] using h.antipodeIso.map_adj_iff.mpr hzu
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun w ↦ G.Adj x w)
  rw [hG.card_neighborFinset_inter_eq hyz', hS1, hS2] at hsum
  have hAB : (A \ B).card + (A ∩ B).card = l := by
    rw [Finset.card_sdiff_add_card_inter, hG.card_neighborFinset_inter_eq hxy]
  have hBA : (B \ A).card + (A ∩ B).card = l := by
    rw [Finset.inter_comm A B, Finset.card_sdiff_add_card_inter,
      hG.card_neighborFinset_inter_eq hxz]
  exact ⟨(A \ B).card, by omega⟩

/-- Corollary of Brouwer--Cohen--Neumaier Theorem 1.5.3: `2 ∣ l + 2` for any Taylor graph with
edge-regular parameters `(v, k, l)`. -/
theorem IsTaylorGraph.two_dvd_add_two_of_isEdgeRegularWith [DecidableRel G.Adj] {v k l : ℕ}
    (h : G.IsTaylorGraph) (hG : G.IsEdgeRegularWith v k l) : 2 ∣ l + 2 := by
  rcases h.even_of_isEdgeRegularWith hG with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩

end Parity

/- Concrete realizations on the 3-cube and icosahedron, and negative witnesses -/

section Realizations

private def cubeXorIso (a : Fin 3 → Bool) : hypercubeGraph 3 ≃g hypercubeGraph 3 where
  toFun x i := xor (x i) (a i)
  invFun x i := xor (x i) (a i)
  left_inv x := funext fun i ↦ by cases hx : x i <;> cases ha : a i <;> simp [hx, ha]
  right_inv x := funext fun i ↦ by cases hx : x i <;> cases ha : a i <;> simp [hx, ha]
  map_rel_iff' := by
    have hxor : ∀ b₁ b₂ b₃ : Bool, (xor b₁ b₃ = xor b₂ b₃ ↔ b₁ = b₂) := by decide
    simp [hypercubeGraph_adj, hxor]

private def cubePermIso (σ : Equiv.Perm (Fin 3)) : hypercubeGraph 3 ≃g hypercubeGraph 3 where
  toEquiv := σ.arrowCongr (Equiv.refl Bool)
  map_rel_iff' {x y} := (hammingGraphCongr σ (Equiv.refl Bool)).map_rel_iff' (a := x) (b := y)

private def cubeCanon (d : ℕ) : Fin 3 → Bool := fun i ↦ decide (i.val < d)

private def cubePermToCanon (z : Fin 3 → Bool) : Equiv.Perm (Fin 3) :=
  match z 0, z 1, z 2 with
  | true, false, true => Equiv.swap 1 2
  | false, true, true | false, false, true => Equiv.swap 0 2
  | false, true, false => Equiv.swap 0 1
  | _, _, _ => Equiv.refl _

private lemma cubePermToCanon_apply (z : Fin 3 → Bool) :
    cubePermIso (cubePermToCanon z) z = cubeCanon (hammingDist (fun _ ↦ false) z) := by
  have htab : ∀ b0 b1 b2 : Bool,
      let w : Fin 3 → Bool := fun k ↦ match k.val with | 0 => b0 | 1 => b1 | _ => b2
      cubePermIso (cubePermToCanon w) w = cubeCanon (hammingDist (fun _ ↦ false) w) := by decide
  have hz : z = fun k ↦ match k.val with | 0 => z 0 | 1 => z 1 | _ => z 2 := by
    ext k; fin_cases k <;> rfl
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  exact htab (z 0) (z 1) (z 2)

private lemma isDistanceRegular_of_orbit_canon [Fintype V] {G : SimpleGraph V}
    (hne : Nonempty V) (hconn : G.Connected) (x₀ : V) (canon : ℕ → V)
    (horb : ∀ x y : V, ∀ d : ℕ, G.edist x y = d → ∃ σ : G ≃g G, σ x = x₀ ∧ σ y = canon d) :
    G.IsDistanceRegularGraph := by
  classical
  refine isDistanceRegularGraph_iff.mpr ⟨hne, hconn, fun i j d ↦
    ⟨(G.distSphereFinset x₀ i ∩ G.distSphereFinset (canon d) j).card, fun x y hxy ↦ ?_⟩⟩
  obtain ⟨σ, hσx, hσy⟩ := horb x y d hxy
  rw [← hσx, ← hσy, ← σ.distSphereFinset_map x i, ← σ.distSphereFinset_map y j, ← Finset.map_inter,
    Finset.card_map]

/-- The $3$-dimensional hypercube graph `hypercubeGraph 3` is `(8, 3, 0)`-edge-regular. -/
theorem isEdgeRegularWith_hypercubeGraph_three :
    (hypercubeGraph 3).IsEdgeRegularWith 8 3 0 := by
  refine isEdgeRegularWith_iff.mpr ⟨by simp, by decide,
    isRegularOfDegree_hypercubeGraph 3, fun x y hxy ↦ ?_⟩
  rw [Fintype.card_eq_zero_iff, isEmpty_subtype]
  rintro z ⟨hxz, hyz⟩
  obtain ⟨c⟩ := isBipartite_hypercubeGraph 3
  have hc1 := c.valid hxy; have hc2 := c.valid hxz; have hc3 := c.valid hyz; omega

/-- The $3$-dimensional hypercube graph `hypercubeGraph 3` is distance-regular of diameter `3`. -/
theorem isDistanceRegularOfDiam_hypercubeGraph_three :
    (hypercubeGraph 3).IsDistanceRegularOfDiam 3 := by
  have hed : (hypercubeGraph 3).ediam = 3 := le_antisymm
    (ediam_le_of_edist_le fun x y ↦ by
      rw [edist_hypercubeGraph]
      exact Nat.cast_le.mpr (le_trans (Finset.card_filter_le _ _) (Finset.card_fin 3).le))
    ((show (hypercubeGraph 3).edist (fun _ ↦ false) (fun _ ↦ true) = 3 by
      rw [edist_hypercubeGraph]; decide) ▸ edist_le_ediam)
  refine isDistanceRegularOfDiam_iff.mpr ⟨isDistanceRegular_of_orbit_canon inferInstance
    (connected_hypercubeGraph 3) (fun _ ↦ false) cubeCanon fun x y d hxy ↦ ?_, hed⟩
  let z := cubeXorIso x y
  have hx0 : cubeXorIso x x = fun _ ↦ false := funext fun k ↦ by simp [cubeXorIso]
  have hdist : hammingDist (fun _ ↦ false) z = d := by
    have he := ((cubeXorIso x).edist_eq x y).trans hxy
    rw [hx0, edist_hypercubeGraph] at he; exact Nat.cast_injective he
  refine ⟨(cubeXorIso x).trans (cubePermIso (cubePermToCanon z)), ?_, ?_⟩
  · simp only [RelIso.trans_apply, hx0]; rfl
  · simp only [RelIso.trans_apply]
    exact (cubePermToCanon_apply z).trans (congrArg cubeCanon hdist)

/-- The $3$-dimensional hypercube graph `hypercubeGraph 3` is `2`-antipodal of diameter `3`. -/
theorem isAntipodalWith_hypercubeGraph_three : (hypercubeGraph 3).IsAntipodalWith 3 2 := by
  have hrel : ∀ x y : Fin 3 → Bool,
      (hypercubeGraph 3).antipodalRelAt 3 x y ↔ y = x ∨ y = fun i ↦ !x i := fun x y ↦ by
    rw [antipodalRelAt_iff, edist_hypercubeGraph, Nat.cast_inj, eq_comm (a := x)]
    refine or_congr Iff.rfl ?_
    have hsum := hammingDist_add_hammingDist_not x y; rw [Fintype.card_fin] at hsum
    rw [eq_comm (a := y), ← hammingDist_eq_zero (x := fun i ↦ !x i) (y := y)]; omega
  refine isAntipodalWith_iff.mpr ⟨inferInstance,
    isDistanceRegularOfDiam_hypercubeGraph_three.ediam_eq, by decide,
    ⟨fun _ ↦ Or.inl rfl, antipodalRelAt_symm, fun {x y z} hxy hyz ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [hrel] at hxy hyz ⊢
    rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (funext fun i ↦ Bool.not_not (x i))
  · have hfib : (hypercubeGraph 3).antipodalFibre 3 x = {x, fun i ↦ !x i} := by
      ext y; rw [mem_antipodalFibre_iff, hrel, Finset.mem_insert, Finset.mem_singleton]
    have hne : x ≠ fun i ↦ !x i := fun h ↦ by
      have h0 := congrFun h 0; cases hx : x 0 <;> simp [hx] at h0
    rw [hfib, Finset.card_pair hne]

/-- The $3$-dimensional hypercube graph `hypercubeGraph 3` is a Taylor graph. -/
theorem isTaylorGraph_hypercubeGraph_three : (hypercubeGraph 3).IsTaylorGraph :=
  isTaylorGraph_iff.mpr
    ⟨isDistanceRegularOfDiam_hypercubeGraph_three, isAntipodalWith_hypercubeGraph_three⟩

/-- The antipodal involution on the vertices `Fin 12` of `icosahedronGraph`. -/
def icosahedronAntipode (u : Fin 12) : Fin 12 :=
  if u.val < 5 then ⟨5 + (u.val + 3) % 5, by omega⟩
  else if u.val < 10 then ⟨(u.val - 5 + 2) % 5, by omega⟩
  else if u.val = 10 then 11 else 10

/-- Definitional unfolding of `SimpleGraph.icosahedronAntipode`. -/
theorem icosahedronAntipode_def (u : Fin 12) :
    icosahedronAntipode u =
      if u.val < 5 then ⟨5 + (u.val + 3) % 5, by omega⟩
      else if u.val < 10 then ⟨(u.val - 5 + 2) % 5, by omega⟩
      else if u.val = 10 then 11 else 10 := rfl

/-- Applying `icosahedronAntipode` twice returns the original vertex. -/
@[simp]
theorem icosahedronAntipode_antipode (u : Fin 12) :
    icosahedronAntipode (icosahedronAntipode u) = u := by revert u; decide

private def icoDist (u v : Fin 12) : ℕ :=
  if u = v then 0 else if icosahedronGraph.Adj u v then 1 else if v = icosahedronAntipode u then 3
  else 2

private lemma icosahedronGraph_edist_eq (u v : Fin 12) :
    icosahedronGraph.edist u v = icoDist u v := by
  by_cases huv : u = v
  · subst huv; simp [icoDist]
  by_cases hadj : icosahedronGraph.Adj u v
  · rw [edist_eq_one_iff_adj.mpr hadj]; dsimp [icoDist]
    simp only [huv, ↓reduceIte, hadj, Nat.cast_one]
  by_cases hant : v = icosahedronAntipode u
  · subst hant
    have hgt : (2 : ℕ∞) < icosahedronGraph.edist u (icosahedronAntipode u) := by
      refine two_lt_edist_iff.mpr ⟨huv, hadj, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
      rw [mem_commonNeighbors] at hw; revert u w hw; decide
    have hwalk : ∀ a : Fin 12, ∃ w₁ w₂ : Fin 12, icosahedronGraph.Adj a w₁ ∧
        icosahedronGraph.Adj w₁ w₂ ∧ icosahedronGraph.Adj w₂ (icosahedronAntipode a) := by decide
    obtain ⟨w₁, w₂, h1, h2, h3⟩ := hwalk u
    have hle : icosahedronGraph.edist u (icosahedronAntipode u) ≤ 3 := by
      simpa [Walk.length] using (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))).edist_le
    cases hd : icosahedronGraph.edist u (icosahedronAntipode u) with
    | top => simp [hd] at hle
    | coe n =>
      have hn1 : 2 < n := Nat.cast_lt.mp (hd ▸ hgt)
      have hn2 : n ≤ 3 := Nat.cast_le.mp (hd ▸ hle)
      dsimp [icoDist]; simp only [huv, ↓reduceIte, hadj, (by omega : n = 3)]
  · have hstep : ∀ a b : Fin 12, a ≠ b → ¬ icosahedronGraph.Adj a b → b ≠ icosahedronAntipode a →
        ∃ w : Fin 12, icosahedronGraph.Adj a w ∧ icosahedronGraph.Adj w b := by decide
    obtain ⟨w, h1, h2⟩ := hstep u v huv hadj hant
    rw [edist_eq_two_iff.mpr ⟨huv, hadj, ⟨w, h1, h2.symm⟩⟩]
    dsimp [icoDist]; simp only [huv, ↓reduceIte, hadj, hant, Nat.cast_ofNat]

/-- Characterization of the diameter-`3` antipodal relation on `icosahedronGraph`. -/
theorem icosahedronGraph_antipodalRel_iff (u v : Fin 12) :
    icosahedronGraph.antipodalRelAt 3 u v ↔ u = v ∨ v = icosahedronAntipode u := by
  rw [antipodalRelAt_iff, icosahedronGraph_edist_eq, Nat.cast_inj]
  have hne : ∀ a : Fin 12, a ≠ icosahedronAntipode a ∧
      ¬ icosahedronGraph.Adj a (icosahedronAntipode a) := by decide
  refine or_congr Iff.rfl ?_
  dsimp [icoDist]; split_ifs with h1 h2 h3
  · exact iff_of_false (by decide) fun h ↦ (hne u).1 (h1.trans h)
  · exact iff_of_false (by decide) fun h ↦ (hne u).2 (h ▸ h2)
  · exact iff_of_true rfl h3
  · exact iff_of_false (by decide) h3

/- This instance is safe and creates no typeclass diamonds because `icosahedronGraph` is a concrete
graph constant on `Fin 12` and `Decidable` is a subsingleton class. -/
/-- Computable decidability of the diameter-`3` antipodal relation on `icosahedronGraph`. -/
@[instance_reducible]
instance instDecidableRelAntipodalRelIcosahedronGraph :
    DecidableRel (icosahedronGraph.antipodalRelAt 3) :=
  fun u v ↦ decidable_of_iff (u = v ∨ v = icosahedronAntipode u)
    (icosahedronGraph_antipodalRel_iff u v).symm

/-- The icosahedral graph `icosahedronGraph` is `(12, 5, 2)`-edge-regular. -/
theorem isEdgeRegularWith_icosahedronGraph : icosahedronGraph.IsEdgeRegularWith 12 5 2 := by
  refine isEdgeRegularWith_iff.mpr ⟨Fintype.card_fin 12, by decide,
    isRegularOfDegree_icosahedronGraph, fun u v huv ↦ ?_⟩
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert u v huv; decide

private def icoRhoFun (u : Fin 12) : Fin 12 :=
  if u.val < 5 then ⟨(u.val + 1) % 5, by omega⟩
  else if u.val < 10 then ⟨5 + (u.val - 5 + 1) % 5, by omega⟩ else u

private def icoRhoInvFun (u : Fin 12) : Fin 12 :=
  if u.val < 5 then ⟨(u.val + 4) % 5, by omega⟩
  else if u.val < 10 then ⟨5 + (u.val - 5 + 4) % 5, by omega⟩ else u

private def icoGammaFun (u : Fin 12) : Fin 12 := match u.val with
  | 10 => 0 | 0 => 1 | 1 => 10 | 2 => 4 | 4 => 6 | 6 => 2
  | 3 => 5 | 5 => 7 | 7 => 3 | 8 => 9 | 9 => 11 | _ => 8

private def icoRho : icosahedronGraph ≃g icosahedronGraph :=
  ⟨⟨icoRhoFun, icoRhoInvFun, by decide, by decide⟩, by decide⟩

private def icoRhoPow : ℕ → (icosahedronGraph ≃g icosahedronGraph)
  | 0 => .refl
  | n + 1 => (icoRhoPow n).trans icoRho

private lemma icoRhoPow_apply (n : ℕ) (x : Fin 12) : icoRhoPow n x = icoRhoFun^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg icoRhoFun ih).trans (Function.iterate_succ_apply' _ n x).symm

private def icoCanon (d : ℕ) : Fin 12 :=
  if d = 0 then 10 else if d = 1 then 0 else if d = 2 then 5 else 11

private lemma ico_pair_orbit (x y : Fin 12) (d : ℕ) (hxy : icosahedronGraph.edist x y = d) :
    ∃ σ : icosahedronGraph ≃g icosahedronGraph, σ x = 10 ∧ σ y = icoCanon d := by
  let γ : icosahedronGraph ≃g icosahedronGraph :=
    ⟨⟨icoGammaFun, icoGammaFun ∘ icoGammaFun, by decide, by decide⟩, by decide⟩
  let α : icosahedronGraph ≃g icosahedronGraph :=
    ⟨⟨icosahedronAntipode, icosahedronAntipode, icosahedronAntipode_antipode,
      icosahedronAntipode_antipode⟩, by decide⟩
  have hnorth : ∀ a : Fin 12, ∃ σ₁ : icosahedronGraph ≃g icosahedronGraph, σ₁ a = 10 := by
    have hlt5 : ∀ a : Fin 12, a.val < 5 →
        ∃ k : Fin 5, icoGammaFun (icoGammaFun (icoRhoFun^[k.val] a)) = 10 := by decide
    have h510 : ∀ a : Fin 12, 5 ≤ a.val → a.val < 10 → (icosahedronAntipode a).val < 5 := by decide
    intro a
    by_cases ha10 : a = 10
    · exact ⟨.refl, ha10⟩
    by_cases ha11 : a = 11
    · exact ⟨α, by subst ha11; decide⟩
    by_cases ha5 : a.val < 5
    · obtain ⟨k, hk⟩ := hlt5 a ha5
      exact ⟨(icoRhoPow k.val).trans (γ.trans γ), by
        simpa [γ, RelIso.trans_apply, icoRhoPow_apply] using hk⟩
    · obtain ⟨k, hk⟩ := hlt5 (icosahedronAntipode a) (h510 a (by omega) (by omega))
      exact ⟨α.trans ((icoRhoPow k.val).trans (γ.trans γ)), by
        simpa [α, γ, RelIso.trans_apply, icoRhoPow_apply] using hk⟩
  obtain ⟨σ₁, hσ₁⟩ := hnorth x
  have hd' : icoDist 10 (σ₁ y) = d := by
    have h1 := (σ₁.edist_eq x y).trans hxy
    rw [hσ₁, icosahedronGraph_edist_eq] at h1; exact Nat.cast_injective h1
  have horb10 : ∀ b : Fin 12, ∃ k : Fin 5,
      icoRhoFun^[k.val] 10 = 10 ∧ icoRhoFun^[k.val] b = icoCanon (icoDist 10 b) := by decide
  obtain ⟨k, hk10, hkb⟩ := horb10 (σ₁ y)
  exact ⟨σ₁.trans (icoRhoPow k.val), by simp [RelIso.trans_apply, icoRhoPow_apply, hσ₁, hk10],
    by simp [RelIso.trans_apply, icoRhoPow_apply, hkb, hd']⟩

/-- The icosahedral graph `icosahedronGraph` is distance-regular of diameter `3`. -/
theorem isDistanceRegularOfDiam_icosahedronGraph :
    icosahedronGraph.IsDistanceRegularOfDiam 3 :=
  isDistanceRegularOfDiam_iff.mpr
    ⟨isDistanceRegular_of_orbit_canon inferInstance connected_icosahedronGraph 10 icoCanon
      ico_pair_orbit,
     le_antisymm
      (ediam_le_of_edist_le fun u v ↦ by
        rw [icosahedronGraph_edist_eq]
        exact Nat.cast_le.mpr (by dsimp [icoDist]; split_ifs <;> omega))
      ((show icosahedronGraph.edist 10 11 = (3 : ℕ) by rw [icosahedronGraph_edist_eq]; decide) ▸
        edist_le_ediam)⟩

/-- The icosahedral graph `icosahedronGraph` is `2`-antipodal of diameter `3`. -/
theorem isAntipodalWith_icosahedronGraph : icosahedronGraph.IsAntipodalWith 3 2 := by
  refine isAntipodalWith_iff.mpr ⟨inferInstance,
    isDistanceRegularOfDiam_icosahedronGraph.ediam_eq, by decide,
    ⟨fun _ ↦ Or.inl rfl, antipodalRelAt_symm, fun {x y z} hxy hyz ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [icosahedronGraph_antipodalRel_iff] at hxy hyz ⊢
    rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (icosahedronAntipode_antipode x).symm
  · have hfib : icosahedronGraph.antipodalFibre 3 x = {x, icosahedronAntipode x} := by
      ext y
      rw [mem_antipodalFibre_iff, icosahedronGraph_antipodalRel_iff, Finset.mem_insert,
        Finset.mem_singleton, eq_comm (a := x)]
    have hne : ∀ a : Fin 12, a ≠ icosahedronAntipode a := by decide
    rw [hfib, Finset.card_pair (hne x)]

/-- The icosahedral graph `icosahedronGraph` is a Taylor graph. -/
theorem isTaylorGraph_icosahedronGraph : icosahedronGraph.IsTaylorGraph :=
  isTaylorGraph_iff.mpr
    ⟨isDistanceRegularOfDiam_icosahedronGraph, isAntipodalWith_icosahedronGraph⟩

/-- Negative `[Nontrivial]` witness: `(⊤ : SimpleGraph Bool)` is not a Taylor graph. -/
theorem not_isTaylorGraph_top_bool : ¬ (⊤ : SimpleGraph Bool).IsTaylorGraph := fun h ↦ by
  have hnat : (1 : ℕ) = 3 := Nat.cast_injective (ediam_top.symm.trans h.ediam_eq); omega

/-- Positive `[Nontrivial]` existence witness for `SimpleGraph.IsTaylorGraph`. -/
theorem exists_isTaylorGraph :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V), G.IsTaylorGraph :=
  ⟨Fin 3 → Bool, inferInstance, inferInstance, hypercubeGraph 3, isTaylorGraph_hypercubeGraph_three⟩

/-- Negative `[Nontrivial]` existence witness: a connected graph that is not a Taylor graph. -/
theorem exists_not_isTaylorGraph :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      G.Connected ∧ ¬ G.IsTaylorGraph :=
  ⟨Bool, inferInstance, inferInstance, ⊤, connected_top, not_isTaylorGraph_top_bool⟩

end Realizations

end SimpleGraph
