module

public import PaperLib.Combinatorics.Graph.Biadjacency

/-!
# Multiplicity-Function Multigraphs, Triangular Multigraphs, and Triangular Degree Sequences

This module constructs loopless undirected multigraphs directly from edge-multiplicity functions
`m : Sym2 α → ℕ` (`Graph.ofMultiplicity`), connects any finite loopless multigraph
`G : Graph α β` to its symmetric multiplicity function `G.multiplicityFun : Sym2 α → ℕ` via the
canonical degree and adjacency formulas, and develops the theory of triangular multigraphs
(`Graph.IsTriangular`)—loopless multigraphs in which every edge lies in a triangle—together with
pushforward embeddings of multiplicity functions (`Graph.embedMultiplicity`) and triangular
multigraph degree sequences (`Graph.IsTriangularDegreeSeq`), including their relabeling invariance
and gluing theorem along vertex embeddings.

## Main declarations

* `Graph.ofMultiplicity`: canonical loopless undirected multigraph on vertex type `α` with edge
  type `Sym2 α × ℕ` determined by `m : Sym2 α → ℕ`.
* `Graph.ofMultiplicity_loopless`, `Graph.adj_ofMultiplicity_iff`,
  `Graph.linkEdgeSet_ofMultiplicity`, `Graph.edgeMultiplicity_ofMultiplicity_of_ne`,
  `Graph.edgeMultiplicity_ofMultiplicity_self`, `Graph.finite_edgeSet_ofMultiplicity`,
  `Graph.degree_ofMultiplicity`, `Graph.degree_ofMultiplicity_eq_sum_univ`,
  `Graph.degree_ofMultiplicity_add`: basic link, adjacency, edge-multiplicity, finiteness, and
  degree calculus for `Graph.ofMultiplicity`.
* `Graph.edgeMultiplicity_self_eq_zero`, `Graph.edgeMultiplicity_pos_iff_adj`,
  `Graph.incidenceSet_eq_biUnion_linkEdgeSet`, `Graph.degree_eq_sum_edgeMultiplicity`,
  `Graph.multiplicityFun`, `Graph.degree_ofMultiplicity_multiplicityFun`: multiplicity and degree
  identities for general finite loopless multigraphs.
* `Graph.IsTriangular`, `Graph.isTriangular_def`, `Graph.IsTriangular.loopless`,
  `Graph.isTriangular_iff_loopless_and_forall_adj`,
  `Graph.isTriangular_iff_loopless_and_toSimpleGraph`, `Graph.Iso.isTriangular_iff`,
  `Graph.isTriangular_ofMultiplicity_iff`, `Graph.isTriangular_ofMultiplicity_add`,
  `Graph.isTriangular_ofMultiplicity_multiplicityFun_iff`: triangular multigraphs, isomorphism
  invariance, reduction to underlying simple graphs and multiplicity functions, and closure under
  edge-multiplicity addition.
* `Graph.embedMultiplicity`, `Graph.embedMultiplicity_apply_apply`,
  `Graph.embedMultiplicity_eq_zero_of_notMem_left`,
  `Graph.embedMultiplicity_eq_zero_of_notMem_right`,
  `Graph.isTriangular_ofMultiplicity_embedMultiplicity`,
  `Graph.degree_ofMultiplicity_embedMultiplicity_apply`,
  `Graph.degree_ofMultiplicity_embedMultiplicity_of_notMem`: pushforward of a multiplicity function
  along a vertex embedding `f : ι ↪ α`, preserving triangularity and vertex degrees.
* `Graph.IsTriangularDegreeSeq`, `Graph.isTriangularDegreeSeq_def`,
  `Graph.isTriangularDegreeSeq_of_graph`, `Graph.isTriangularDegreeSeq_iff_exists_ofMultiplicity`,
  `Graph.isTriangularDegreeSeq_comp_equiv`, `Graph.isTriangularDegreeSeq_add_embed`: triangular
  multigraph degree sequences, canonical multiplicity realization, relabeling invariance, and
  superposition/gluing along vertex embeddings.
* `Graph.isTriangularDegreeSeq_fin3_four`, `Graph.not_isTriangularDegreeSeq_fin2_two`: concrete
  positive and negative examples on `Fin 3` and `Fin 2`.
-/

public section

open Set
open scoped Graph Sym2

universe u v u' v'

namespace Graph

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-! ### General Multiplicity and Degree Relations -/

section GeneralMultiplicity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- In a loopless multigraph, the self-edge multiplicity of every vertex is `0`. -/
private theorem edgeMultiplicity_self_eq_zero [G.Loopless] (x : α) :
    G.edgeMultiplicity x x = 0 := by
  have hempty : G.linkEdgeSet x x = ∅ := by
    ext e
    simp only [mem_linkEdgeSet_iff, isLink_self_iff, mem_empty_iff_false, iff_false]
    exact G.not_isLoopAt e x
  rw [edgeMultiplicity_def, hempty, Set.ncard_empty]

/-- When `G.linkEdgeSet x y` is finite, positive edge multiplicity is equivalent to adjacency. -/
theorem edgeMultiplicity_pos_iff_adj {x y : α} (hfin : (G.linkEdgeSet x y).Finite) :
    0 < G.edgeMultiplicity x y ↔ G.Adj x y := by
  rw [edgeMultiplicity_def, Set.ncard_pos hfin]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, (G.mem_linkEdgeSet_iff x y e).mp he⟩,
    fun ⟨e, he⟩ ↦ ⟨e, (G.mem_linkEdgeSet_iff x y e).mpr he⟩⟩

/-- In a multigraph on a finite ambient vertex type, the incidence set of `x` is the union of its
link edge sets across all vertices. -/
theorem incidenceSet_eq_biUnion_linkEdgeSet [Fintype α] (x : α) :
    G.incidenceSet x = ⋃ y ∈ (Finset.univ : Finset α), G.linkEdgeSet x y := by
  ext e
  simp only [mem_incidenceSet, Inc, mem_iUnion, Finset.mem_univ, exists_prop, true_and,
    mem_linkEdgeSet_iff]

/-- In a finite-edge loopless multigraph on a finite vertex type, the degree of `x` is the sum of
its edge multiplicities across all vertices. -/
theorem degree_eq_sum_edgeMultiplicity [G.Loopless] [Fintype α] (hE : E(G).Finite) (x : α) :
    G.degree x = ∑ y : α, G.edgeMultiplicity x y := by
  rw [G.degree_eq_incidenceCount, incidenceCount_def, G.incidenceSet_eq_biUnion_linkEdgeSet x,
    ncard_biUnion_finset]
  · simp only [edgeMultiplicity_def]
  · intro y₁ _ y₂ _ hne
    exact G.disjoint_linkEdgeSet_of_ne_right x hne
  · intro y _
    exact finite_linkEdgeSet hE x y

/-- The symmetric multiplicity function `Sym2 α → ℕ` recording the number of parallel edges of `G`
between each unordered pair of vertices. -/
noncomputable def multiplicityFun (G : Graph α β) : Sym2 α → ℕ :=
  Sym2.lift ⟨G.edgeMultiplicity, G.edgeMultiplicity_symm⟩

/-- Evaluation of `G.multiplicityFun` on an unordered pair `s(x, y)`. -/
@[simp, grind =]
theorem multiplicityFun_mk (G : Graph α β) (x y : α) :
    G.multiplicityFun s(x, y) = G.edgeMultiplicity x y := (rfl)

end GeneralMultiplicity

/-! ### Canonical Multigraph of a Multiplicity Function -/

section OfMultiplicity

variable {α : Type u}

/-- The canonical loopless undirected multigraph on vertex type `α` with edge type `Sym2 α × ℕ`
determined by a multiplicity function `m : Sym2 α → ℕ`, placing `m s(x, y)` parallel edges
`(s(x, y), 0), ..., (s(x, y), m s(x, y) - 1)` between each pair of distinct vertices `x ≠ y`. -/
def ofMultiplicity (m : Sym2 α → ℕ) : Graph α (Sym2 α × ℕ) where
  vertexSet := Set.univ
  edgeSet := {e | ¬ e.1.IsDiag ∧ e.2 < m e.1}
  IsLink e x y := x ≠ y ∧ e.1 = s(x, y) ∧ e.2 < m s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h ↦
    ⟨h.1.symm, by rw [h.2.1, Sym2.eq_swap], by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have heq : s(_, _) = s(_, _) := h₁.2.1.symm.trans h₂.2.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨p, k⟩
    induction p using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨hdiag, hk⟩
        have hxy : x ≠ y := fun h ↦ hdiag (Sym2.mk_isDiag_iff.mpr h)
        exact ⟨x, y, hxy, rfl, hk⟩
      · rintro ⟨u, v, huv, hp, hk⟩
        rw [← hp] at hk
        refine ⟨?_, hk⟩
        intro hdiag
        have hxy : x = y := Sym2.mk_isDiag_iff.mp hdiag
        rw [hxy] at hp
        rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `Graph.ofMultiplicity m` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_ofMultiplicity (m : Sym2 α → ℕ) : V(ofMultiplicity m) = Set.univ := (rfl)

/-- Link characterization of `Graph.ofMultiplicity m`. -/
@[simp, grind =]
theorem isLink_ofMultiplicity_iff (m : Sym2 α → ℕ) (e : Sym2 α × ℕ) (x y : α) :
    (ofMultiplicity m).IsLink e x y ↔ x ≠ y ∧ e.1 = s(x, y) ∧ e.2 < m s(x, y) := Iff.rfl

/-- Edge-set membership characterization of `Graph.ofMultiplicity m`. -/
@[simp, grind =]
theorem mem_edgeSet_ofMultiplicity_iff (m : Sym2 α → ℕ) (e : Sym2 α × ℕ) :
    e ∈ E(ofMultiplicity m) ↔ ¬ e.1.IsDiag ∧ e.2 < m e.1 := Iff.rfl

/-- Every multigraph `Graph.ofMultiplicity m` is loopless. -/
instance ofMultiplicity_loopless (m : Sym2 α → ℕ) : (ofMultiplicity m).Loopless where
  not_isLoopAt _ _ h := h.1 rfl

/-- Adjacency in `Graph.ofMultiplicity m` holds between distinct vertices with positive
multiplicity. -/
@[simp, grind =]
theorem adj_ofMultiplicity_iff (m : Sym2 α → ℕ) (x y : α) :
    (ofMultiplicity m).Adj x y ↔ x ≠ y ∧ 0 < m s(x, y) := by
  constructor
  · rintro ⟨e, hxy, _, hk⟩
    exact ⟨hxy, Nat.zero_lt_of_lt hk⟩
  · rintro ⟨hxy, hm⟩
    exact ⟨(s(x, y), 0), hxy, rfl, hm⟩

/-- For distinct vertices `x ≠ y`, the link edge set between `x` and `y` in
`Graph.ofMultiplicity m` is the image of `Finset.range (m s(x, y))` under
`fun k ↦ (s(x, y), k)`. -/
theorem linkEdgeSet_ofMultiplicity (m : Sym2 α → ℕ) {x y : α} (hxy : x ≠ y) :
    (ofMultiplicity m).linkEdgeSet x y =
      (fun k ↦ (s(x, y), k)) '' (Finset.range (m s(x, y)) : Set ℕ) := by
  ext ⟨p, k⟩
  simp only [mem_linkEdgeSet_iff, isLink_ofMultiplicity_iff, mem_image, Finset.mem_coe,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, rfl, hk⟩
    exact ⟨k, hk, rfl, rfl⟩
  · rintro ⟨k', hk', rfl, rfl⟩
    exact ⟨hxy, rfl, hk'⟩

/-- For distinct vertices `x ≠ y`, the edge multiplicity in `Graph.ofMultiplicity m` is `m s(x, y)`.
-/
@[simp, grind =]
theorem edgeMultiplicity_ofMultiplicity_of_ne (m : Sym2 α → ℕ) {x y : α} (hxy : x ≠ y) :
    (ofMultiplicity m).edgeMultiplicity x y = m s(x, y) := by
  rw [edgeMultiplicity_def, linkEdgeSet_ofMultiplicity m hxy,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Set.ncard_coe_finset, Finset.card_range]

/-- Self-multiplicity in `Graph.ofMultiplicity m` is `0`. -/
@[grind =]
theorem edgeMultiplicity_ofMultiplicity_self (m : Sym2 α → ℕ) (x : α) :
    (ofMultiplicity m).edgeMultiplicity x x = 0 :=
  edgeMultiplicity_self_eq_zero x

/-- When `α` is finite, `Graph.ofMultiplicity m` has finitely many edges. -/
theorem finite_edgeSet_ofMultiplicity [Finite α] (m : Sym2 α → ℕ) :
    E(ofMultiplicity m).Finite := by
  have hsub : E(ofMultiplicity m) ⊆ ⋃ p : Sym2 α, (fun k ↦ (p, k)) '' Set.Iio (m p) := by
    intro ⟨p, k⟩ hk
    exact mem_iUnion.mpr ⟨p, ⟨k, hk.2, rfl⟩⟩
  exact (Set.finite_iUnion fun p ↦ (Set.finite_Iio (m p)).image _).subset hsub

/-- On a finite vertex type, the degree of `x` in `Graph.ofMultiplicity m` is the sum of `m s(x, y)`
over all vertices `y ≠ x`. -/
theorem degree_ofMultiplicity [Fintype α] [DecidableEq α] (m : Sym2 α → ℕ) (x : α) :
    (ofMultiplicity m).degree x = ∑ y ∈ Finset.univ.erase x, m s(x, y) := by
  rw [degree_eq_sum_edgeMultiplicity (finite_edgeSet_ofMultiplicity m) x,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    edgeMultiplicity_ofMultiplicity_self, zero_add]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  exact edgeMultiplicity_ofMultiplicity_of_ne m (Finset.ne_of_mem_erase hy).symm

/-- When `m` vanishes on the diagonal, the degree of `x` in `Graph.ofMultiplicity m` is the full
sum `∑ y, m s(x, y)`. -/
theorem degree_ofMultiplicity_eq_sum_univ [Fintype α] (m : Sym2 α → ℕ)
    (hdiag : ∀ x, m s(x, x) = 0) (x : α) :
    (ofMultiplicity m).degree x = ∑ y : α, m s(x, y) := by
  classical
  rw [degree_ofMultiplicity, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hdiag x, zero_add]

/-- Degree in `Graph.ofMultiplicity` is additive in the multiplicity function. -/
theorem degree_ofMultiplicity_add [Finite α] (m₁ m₂ : Sym2 α → ℕ) (x : α) :
    (ofMultiplicity (m₁ + m₂)).degree x =
      (ofMultiplicity m₁).degree x + (ofMultiplicity m₂).degree x := by
  classical
  cases nonempty_fintype α
  simp only [degree_ofMultiplicity, Pi.add_apply, Finset.sum_add_distrib]

/-- Rebuilding a finite loopless multigraph `G` from `G.multiplicityFun` preserves all vertex
degrees. -/
theorem degree_ofMultiplicity_multiplicityFun {β : Type v} {G : Graph α β} [G.Loopless]
    [Finite α] (hE : E(G).Finite) (x : α) :
    (ofMultiplicity G.multiplicityFun).degree x = G.degree x := by
  cases nonempty_fintype α
  rw [degree_ofMultiplicity_eq_sum_univ G.multiplicityFun
      (fun y ↦ edgeMultiplicity_self_eq_zero y) x,
    degree_eq_sum_edgeMultiplicity hE x]
  rfl

end OfMultiplicity

/-! ### Triangular Multigraphs -/

section Triangular

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A multigraph `G` is *triangular* if it is loopless and every edge links two vertices that share
a third common neighbor in `G`. -/
def IsTriangular (G : Graph α β) : Prop :=
  ∀ ⦃e x y⦄, G.IsLink e x y → x ≠ y ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj x z ∧ G.Adj y z

/-- Unfolding characterization of `Graph.IsTriangular`. -/
theorem isTriangular_def (G : Graph α β) :
    G.IsTriangular ↔
      ∀ ⦃e x y⦄, G.IsLink e x y → x ≠ y ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj x z ∧ G.Adj y z :=
  Iff.rfl

/-- Every triangular multigraph is loopless. -/
theorem IsTriangular.loopless (h : G.IsTriangular) : G.Loopless where
  not_isLoopAt _ _ hx := (h hx).1 rfl

/-- A multigraph is triangular if and only if it is loopless and every pair of adjacent vertices has
a third common neighbor. -/
theorem isTriangular_iff_loopless_and_forall_adj (G : Graph α β) :
    G.IsTriangular ↔
      G.Loopless ∧ ∀ x y, G.Adj x y → ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj x z ∧ G.Adj y z := by
  constructor
  · intro h
    refine ⟨h.loopless, fun x y ⟨e, he⟩ ↦ (h he).2⟩
  · rintro ⟨hloop, hadj⟩ e x y he
    exact ⟨he.ne, hadj x y he.adj⟩

/-- A multigraph is triangular if and only if it is loopless and every edge of its underlying simple
graph `G.toSimpleGraph` lies in a triangle. -/
theorem isTriangular_iff_loopless_and_toSimpleGraph (G : Graph α β) :
    G.IsTriangular ↔
      G.Loopless ∧ ∀ u v : V(G), G.toSimpleGraph.Adj u v →
        ∃ w : V(G), G.toSimpleGraph.Adj u w ∧ G.toSimpleGraph.Adj v w := by
  rw [isTriangular_iff_loopless_and_forall_adj]
  constructor
  · rintro ⟨hloop, htri⟩
    refine ⟨hloop, fun u v huv ↦ ?_⟩
    obtain ⟨z, hzx, hzy, hxz, hyz⟩ := htri u.1 v.1 huv.2
    exact ⟨⟨z, hxz.right_mem⟩,
      ⟨fun h ↦ hzx (congrArg Subtype.val h).symm, hxz⟩,
      ⟨fun h ↦ hzy (congrArg Subtype.val h).symm, hyz⟩⟩
  · rintro ⟨hloop, htri⟩
    refine ⟨hloop, fun x y hxy ↦ ?_⟩
    have huv : G.toSimpleGraph.Adj ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩ :=
      ⟨fun h ↦ hxy.ne (congrArg Subtype.val h), hxy⟩
    obtain ⟨w, huw, hvw⟩ := htri ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩ huv
    exact ⟨w.1, fun h ↦ huw.1 (Subtype.ext h.symm), fun h ↦ hvw.1 (Subtype.ext h.symm),
      huw.2, hvw.2⟩

private theorem Iso.isTriangular_of_iso (Φ : G.Iso H) (hG : G.IsTriangular) : H.IsTriangular := by
  intro e x y he
  let e' : G.edgeSet := Φ.edgeEquiv.symm ⟨e, he.edge_mem⟩
  let x' : G.vertexSet := Φ.vertexEquiv.symm ⟨x, he.left_mem⟩
  let y' : G.vertexSet := Φ.vertexEquiv.symm ⟨y, he.right_mem⟩
  have he' : G.IsLink e'.1 x'.1 y'.1 := by
    rw [← Φ.map_isLink_iff e' x' y']
    simpa only [e', x', y', Equiv.apply_symm_apply] using he
  obtain ⟨hne', z, hzx', hzy', ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hG he'
  refine ⟨fun hxy ↦ hne' ?_, (Φ.vertexEquiv ⟨z, he₁.right_mem⟩ : α'), ?_, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val
      (show x' = y' from congrArg Φ.vertexEquiv.symm (Subtype.ext hxy))
  · intro hz
    have hsub : Φ.vertexEquiv ⟨z, he₁.right_mem⟩ = ⟨x, he.left_mem⟩ := Subtype.ext hz
    exact hzx' (congrArg Subtype.val (Φ.vertexEquiv.eq_symm_apply.mpr hsub))
  · intro hz
    have hsub : Φ.vertexEquiv ⟨z, he₁.right_mem⟩ = ⟨y, he.right_mem⟩ := Subtype.ext hz
    exact hzy' (congrArg Subtype.val (Φ.vertexEquiv.eq_symm_apply.mpr hsub))
  · refine ⟨(Φ.edgeEquiv ⟨e₁, he₁.edge_mem⟩ : β'), ?_⟩
    have hm := Φ.map_isLink he₁
    simpa only [x', Subtype.coe_eta, Equiv.apply_symm_apply] using hm
  · refine ⟨(Φ.edgeEquiv ⟨e₂, he₂.edge_mem⟩ : β'), ?_⟩
    have hm := Φ.map_isLink he₂
    simpa only [y', Subtype.coe_eta, Equiv.apply_symm_apply] using hm

/-- Multigraph isomorphisms preserve and reflect triangularity. -/
theorem Iso.isTriangular_iff (Φ : G.Iso H) : G.IsTriangular ↔ H.IsTriangular :=
  ⟨Φ.isTriangular_of_iso, Φ.symm.isTriangular_of_iso⟩

/-- Characterization of triangularity for `Graph.ofMultiplicity m` directly in terms of `m`. -/
theorem isTriangular_ofMultiplicity_iff (m : Sym2 α → ℕ) :
    (ofMultiplicity m).IsTriangular ↔
      ∀ x y, x ≠ y → 0 < m s(x, y) →
        ∃ z, z ≠ x ∧ z ≠ y ∧ 0 < m s(x, z) ∧ 0 < m s(y, z) := by
  rw [isTriangular_iff_loopless_and_forall_adj]
  simp only [ofMultiplicity_loopless, true_and, adj_ofMultiplicity_iff]
  constructor
  · intro h x y hxy hm
    obtain ⟨z, hzx, hzy, ⟨_, hxz⟩, ⟨_, hyz⟩⟩ := h x y ⟨hxy, hm⟩
    exact ⟨z, hzx, hzy, hxz, hyz⟩
  · intro h x y ⟨hxy, hm⟩
    obtain ⟨z, hzx, hzy, hxz, hyz⟩ := h x y hxy hm
    exact ⟨z, hzx, hzy, ⟨hzx.symm, hxz⟩, ⟨hzy.symm, hyz⟩⟩

/-- Pointwise addition of multiplicity functions preserves triangularity. -/
theorem isTriangular_ofMultiplicity_add {m₁ m₂ : Sym2 α → ℕ}
    (h₁ : (ofMultiplicity m₁).IsTriangular) (h₂ : (ofMultiplicity m₂).IsTriangular) :
    (ofMultiplicity (m₁ + m₂)).IsTriangular := by
  rw [isTriangular_ofMultiplicity_iff] at h₁ h₂ ⊢
  intro x y hxy hpos
  simp only [Pi.add_apply] at hpos ⊢
  by_cases hm₁ : 0 < m₁ s(x, y)
  · obtain ⟨z, hzx, hzy, hxz, hyz⟩ := h₁ x y hxy hm₁
    exact ⟨z, hzx, hzy, by omega, by omega⟩
  · have hm₂ : 0 < m₂ s(x, y) := by omega
    obtain ⟨z, hzx, hzy, hxz, hyz⟩ := h₂ x y hxy hm₂
    exact ⟨z, hzx, hzy, by omega, by omega⟩

/-- For a finite-edge loopless multigraph `G`, rebuilding `G` from `G.multiplicityFun` preserves
and reflects triangularity. -/
theorem isTriangular_ofMultiplicity_multiplicityFun_iff [G.Loopless] (hE : E(G).Finite) :
    (ofMultiplicity G.multiplicityFun).IsTriangular ↔ G.IsTriangular := by
  rw [isTriangular_ofMultiplicity_iff, isTriangular_iff_loopless_and_forall_adj]
  simp only [‹G.Loopless›, true_and, multiplicityFun_mk]
  constructor
  · intro h x y hxy
    have hpos : 0 < G.edgeMultiplicity x y :=
      (edgeMultiplicity_pos_iff_adj (finite_linkEdgeSet hE x y)).mpr hxy
    obtain ⟨z, hzx, hzy, hxz, hyz⟩ := h x y hxy.ne hpos
    exact ⟨z, hzx, hzy,
      (edgeMultiplicity_pos_iff_adj (finite_linkEdgeSet hE x z)).mp hxz,
      (edgeMultiplicity_pos_iff_adj (finite_linkEdgeSet hE y z)).mp hyz⟩
  · intro h x y _ hpos
    have hxy : G.Adj x y :=
      (edgeMultiplicity_pos_iff_adj (finite_linkEdgeSet hE x y)).mp hpos
    obtain ⟨z, hzx, hzy, hxz, hyz⟩ := h x y hxy
    exact ⟨z, hzx, hzy,
      (edgeMultiplicity_pos_iff_adj (finite_linkEdgeSet hE x z)).mpr hxz,
      (edgeMultiplicity_pos_iff_adj (finite_linkEdgeSet hE y z)).mpr hyz⟩

end Triangular

/-! ### Pushforward of Multiplicity Functions along Vertex Embeddings -/

section EmbedMultiplicity

variable {ι : Type u'} {α : Type u}

/-- Pushforward of a multiplicity function `m : Sym2 ι → ℕ` along an injection `f : ι ↪ α`,
assigning `m s(i, j)` to `s(f i, f j)` and `0` to pairs not contained in `Set.range f`. -/
noncomputable def embedMultiplicity (f : ι ↪ α) (m : Sym2 ι → ℕ) : Sym2 α → ℕ :=
  Sym2.lift
    ⟨fun x y ↦ by
        classical
        exact if hx : ∃ i, f i = x then
          if hy : ∃ j, f j = y then m s(hx.choose, hy.choose) else 0
        else 0,
      by
        intro x y
        classical
        by_cases hx : ∃ i, f i = x <;> by_cases hy : ∃ j, f j = y <;>
          simp [hx, hy, Sym2.eq_swap]⟩

/-- Evaluating `embedMultiplicity f m` on an embedded pair `s(f i, f j)` recovers `m s(i, j)`. -/
@[simp, grind =]
theorem embedMultiplicity_apply_apply (f : ι ↪ α) (m : Sym2 ι → ℕ) (i j : ι) :
    embedMultiplicity f m s(f i, f j) = m s(i, j) := by
  classical
  simp only [embedMultiplicity, Sym2.lift_mk]
  split_ifs with hi hj
  · rw [f.injective hi.choose_spec, f.injective hj.choose_spec]
  · exact absurd ⟨j, rfl⟩ hj
  · exact absurd ⟨i, rfl⟩ hi

/-- `embedMultiplicity f m` vanishes whenever the left vertex lies outside `Set.range f`. -/
theorem embedMultiplicity_eq_zero_of_notMem_left (f : ι ↪ α) (m : Sym2 ι → ℕ) {x : α}
    (hx : x ∉ Set.range f) (y : α) :
    embedMultiplicity f m s(x, y) = 0 := by
  classical
  simp only [embedMultiplicity, Sym2.lift_mk]
  split_ifs with h
  · exact absurd h hx
  · exact absurd h hx
  · rfl

/-- `embedMultiplicity f m` vanishes whenever the right vertex lies outside `Set.range f`. -/
theorem embedMultiplicity_eq_zero_of_notMem_right (f : ι ↪ α) (m : Sym2 ι → ℕ) (x : α) {y : α}
    (hy : y ∉ Set.range f) :
    embedMultiplicity f m s(x, y) = 0 := by
  rw [Sym2.eq_swap]
  exact embedMultiplicity_eq_zero_of_notMem_left f m hy x

/-- Pushing forward a triangular multiplicity function along a vertex embedding preserves
triangularity. -/
theorem isTriangular_ofMultiplicity_embedMultiplicity (f : ι ↪ α) {m : Sym2 ι → ℕ}
    (hm : (ofMultiplicity m).IsTriangular) :
    (ofMultiplicity (embedMultiplicity f m)).IsTriangular := by
  rw [isTriangular_ofMultiplicity_iff] at hm ⊢
  intro x y hxy hpos
  by_cases hx : x ∈ Set.range f
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [embedMultiplicity_apply_apply] at hpos
      have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
      obtain ⟨k, hki, hkj, hik, hjk⟩ := hm i j hij hpos
      refine ⟨f k, fun h ↦ hki (f.injective h), fun h ↦ hkj (f.injective h), ?_, ?_⟩
      · rwa [embedMultiplicity_apply_apply]
      · rwa [embedMultiplicity_apply_apply]
    · rw [embedMultiplicity_eq_zero_of_notMem_right f m x hy] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
  · rw [embedMultiplicity_eq_zero_of_notMem_left f m hx y] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)

/-- At an embedded vertex `f i`, the degree in `ofMultiplicity (embedMultiplicity f m)` equals the
degree of `i` in `ofMultiplicity m`. -/
theorem degree_ofMultiplicity_embedMultiplicity_apply [Finite α]
    (f : ι ↪ α) (m : Sym2 ι → ℕ) (i : ι) :
    (ofMultiplicity (embedMultiplicity f m)).degree (f i) = (ofMultiplicity m).degree i := by
  have : Finite ι := Finite.of_injective f f.injective
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype α
  rw [degree_ofMultiplicity, degree_ofMultiplicity]
  have hsub : (Finset.univ.erase i).map f ⊆ Finset.univ.erase (f i) := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase hj (f.injective h), Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact embedMultiplicity_apply_apply f m i j
  · intro y hy hnot
    refine embedMultiplicity_eq_zero_of_notMem_right f m (f i) ?_
    rintro ⟨j, rfl⟩
    refine hnot (Finset.mem_map.mpr ⟨j, ?_, rfl⟩)
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase hy (congrArg f h), Finset.mem_univ _⟩

/-- Every vertex outside `Set.range f` has degree `0` in `ofMultiplicity (embedMultiplicity f m)`.
-/
theorem degree_ofMultiplicity_embedMultiplicity_of_notMem [Finite α]
    (f : ι ↪ α) (m : Sym2 ι → ℕ) {x : α} (hx : x ∉ Set.range f) :
    (ofMultiplicity (embedMultiplicity f m)).degree x = 0 := by
  classical
  cases nonempty_fintype α
  rw [degree_ofMultiplicity]
  exact Finset.sum_eq_zero fun y _ ↦ embedMultiplicity_eq_zero_of_notMem_left f m hx y

end EmbedMultiplicity

/-! ### Triangular Multigraph Degree Sequences -/

section TriangularDegreeSeq

/-- A degree sequence `d : V → ℕ` is *triangular* (`Graph.IsTriangularDegreeSeq`) if it is
realized as the vertex degree function of a finite-edge triangular multigraph on full vertex set
`Set.univ`. -/
def IsTriangularDegreeSeq {V : Type u} (d : V → ℕ) : Prop :=
  ∃ (E : Type u) (G : Graph V E),
    V(G) = Set.univ ∧ E(G).Finite ∧ G.IsTriangular ∧ ∀ v : V, G.degree v = d v

/-- Unfolding characterization of `Graph.IsTriangularDegreeSeq`. -/
theorem isTriangularDegreeSeq_def {V : Type u} (d : V → ℕ) :
    IsTriangularDegreeSeq d ↔
      ∃ (E : Type u) (G : Graph V E),
        V(G) = Set.univ ∧ E(G).Finite ∧ G.IsTriangular ∧ ∀ v : V, G.degree v = d v :=
  Iff.rfl

/-- Any finite-edge triangular multigraph on a finite vertex type `V` with edge type in an arbitrary
universe certifies `IsTriangularDegreeSeq d`. -/
theorem isTriangularDegreeSeq_of_graph {V : Type u} {E : Type v} [Finite V]
    {G : Graph V E} (hE : E(G).Finite) (htri : G.IsTriangular)
    {d : V → ℕ} (hd : ∀ v : V, G.degree v = d v) :
    IsTriangularDegreeSeq d := by
  have : G.Loopless := htri.loopless
  refine ⟨Sym2 V × ℕ, ofMultiplicity G.multiplicityFun, rfl,
    finite_edgeSet_ofMultiplicity G.multiplicityFun,
    (isTriangular_ofMultiplicity_multiplicityFun_iff hE).mpr htri, fun v ↦ ?_⟩
  rw [degree_ofMultiplicity_multiplicityFun hE v, hd v]

/-- On a finite vertex type `V`, `IsTriangularDegreeSeq d` is equivalent to the existence of a
multiplicity function `m : Sym2 V → ℕ` whose canonical multigraph `ofMultiplicity m` is triangular
and has degree sequence `d`. -/
theorem isTriangularDegreeSeq_iff_exists_ofMultiplicity {V : Type u} [Finite V] (d : V → ℕ) :
    IsTriangularDegreeSeq d ↔
      ∃ m : Sym2 V → ℕ,
        (ofMultiplicity m).IsTriangular ∧ ∀ v : V, (ofMultiplicity m).degree v = d v := by
  constructor
  · rintro ⟨E, G, _, hE, htri, hd⟩
    have : G.Loopless := htri.loopless
    exact ⟨G.multiplicityFun, (isTriangular_ofMultiplicity_multiplicityFun_iff hE).mpr htri,
      fun v ↦ by rw [degree_ofMultiplicity_multiplicityFun hE v, hd v]⟩
  · rintro ⟨m, htri, hd⟩
    exact ⟨Sym2 V × ℕ, ofMultiplicity m, rfl, finite_edgeSet_ofMultiplicity m, htri, hd⟩

/-- Triangular degree sequences are invariant under vertex relabeling by an equivalence `V ≃ W`. -/
@[simp, grind =]
theorem isTriangularDegreeSeq_comp_equiv {V : Type u} {W : Type u'} [Finite W]
    (e : V ≃ W) (d : W → ℕ) :
    IsTriangularDegreeSeq (d ∘ e) ↔ IsTriangularDegreeSeq d := by
  have : Finite V := Finite.of_injective e e.injective
  rw [isTriangularDegreeSeq_iff_exists_ofMultiplicity,
    isTriangularDegreeSeq_iff_exists_ofMultiplicity]
  constructor
  · rintro ⟨m, htri, hd⟩
    refine ⟨embedMultiplicity e.toEmbedding m,
      isTriangular_ofMultiplicity_embedMultiplicity e.toEmbedding htri, fun w ↦ ?_⟩
    have hw : e (e.symm w) = w := e.apply_symm_apply w
    rw [← hw]
    exact (degree_ofMultiplicity_embedMultiplicity_apply e.toEmbedding m (e.symm w)).trans
      (by simpa [hw] using hd (e.symm w))
  · rintro ⟨m, htri, hd⟩
    refine ⟨embedMultiplicity e.symm.toEmbedding m,
      isTriangular_ofMultiplicity_embedMultiplicity e.symm.toEmbedding htri, fun v ↦ ?_⟩
    have hv : e.symm (e v) = v := e.symm_apply_apply v
    calc
      (ofMultiplicity (embedMultiplicity e.symm.toEmbedding m)).degree v
          = (ofMultiplicity (embedMultiplicity e.symm.toEmbedding m)).degree (e.symm (e v)) := by
        rw [hv]
      _ = (ofMultiplicity m).degree (e v) :=
        degree_ofMultiplicity_embedMultiplicity_apply e.symm.toEmbedding m (e v)
      _ = (d ∘ e) v := hd (e v)

private theorem degree_embedMultiplicity_eq_sum_ite {ι : Type u'} {V : Type u}
    [Fintype ι] [Finite V] [DecidableEq V] (f : ι ↪ V) (m : Sym2 ι → ℕ)
    {d : ι → ℕ} (hd : ∀ i, (ofMultiplicity m).degree i = d i) (v : V) :
    (ofMultiplicity (embedMultiplicity f m)).degree v =
      ∑ i : ι, if f i = v then d i else 0 := by
  by_cases hv : v ∈ Set.range f
  · obtain ⟨i₀, rfl⟩ := hv
    rw [degree_ofMultiplicity_embedMultiplicity_apply, hd i₀, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji
      exact ite_eq_right_iff.mpr fun h ↦ absurd (f.injective h) hji
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  · rw [degree_ofMultiplicity_embedMultiplicity_of_notMem f m hv]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h⟩ hv

/-- **Gluing theorem for triangular degree sequences**: superposing two triangular multigraphs
embedded along injections `f₁ : ι₁ ↪ V` and `f₂ : ι₂ ↪ V` yields a triangular multigraph on `V`
whose vertex degrees sum the pulled-back degrees from each component. -/
theorem isTriangularDegreeSeq_add_embed {ι₁ : Type u'} {ι₂ : Type v'} {V : Type u}
    [Fintype ι₁] [Fintype ι₂] [Finite V] [DecidableEq V]
    (f₁ : ι₁ ↪ V) (f₂ : ι₂ ↪ V) {d₁ : ι₁ → ℕ} {d₂ : ι₂ → ℕ}
    (h₁ : IsTriangularDegreeSeq d₁) (h₂ : IsTriangularDegreeSeq d₂)
    {d : V → ℕ}
    (hd : ∀ v : V,
      d v = (∑ i : ι₁, if f₁ i = v then d₁ i else 0) +
        (∑ j : ι₂, if f₂ j = v then d₂ j else 0)) :
    IsTriangularDegreeSeq d := by
  rw [isTriangularDegreeSeq_iff_exists_ofMultiplicity] at h₁ h₂ ⊢
  obtain ⟨m₁, htri₁, hd₁⟩ := h₁
  obtain ⟨m₂, htri₂, hd₂⟩ := h₂
  refine ⟨embedMultiplicity f₁ m₁ + embedMultiplicity f₂ m₂,
    isTriangular_ofMultiplicity_add
      (isTriangular_ofMultiplicity_embedMultiplicity f₁ htri₁)
      (isTriangular_ofMultiplicity_embedMultiplicity f₂ htri₂),
    fun v ↦ ?_⟩
  rw [degree_ofMultiplicity_add,
    degree_embedMultiplicity_eq_sum_ite f₁ m₁ hd₁ v,
    degree_embedMultiplicity_eq_sum_ite f₂ m₂ hd₂ v, hd v]

end TriangularDegreeSeq

/-! ### Concrete Examples -/

section Examples

/-- The doubled triangle (`m ≡ 2`) on `Fin 3` realizes the constant degree sequence `4` as a
triangular multigraph. -/
theorem isTriangularDegreeSeq_fin3_four :
    IsTriangularDegreeSeq (fun _ : Fin 3 ↦ 4) := by
  rw [isTriangularDegreeSeq_iff_exists_ofMultiplicity]
  refine ⟨fun _ ↦ 2, ?_, fun v ↦ ?_⟩
  · rw [isTriangular_ofMultiplicity_iff]
    intro x y hxy _
    fin_cases x <;> fin_cases y
    all_goals first
      | exact absurd rfl hxy
      | exact ⟨2, by decide, by decide, by decide, by decide⟩
      | exact ⟨1, by decide, by decide, by decide, by decide⟩
      | exact ⟨0, by decide, by decide, by decide, by decide⟩
  · rw [degree_ofMultiplicity]
    fin_cases v <;> decide

/-- On `Fin 2`, a multigraph with positive degree cannot be triangular because no third vertex
exists to close a triangle. -/
theorem not_isTriangularDegreeSeq_fin2_two :
    ¬ IsTriangularDegreeSeq (fun _ : Fin 2 ↦ 2) := by
  rw [isTriangularDegreeSeq_iff_exists_ofMultiplicity]
  rintro ⟨m, htri, hd⟩
  have hdeg : (ofMultiplicity m).degree (0 : Fin 2) = 2 := hd 0
  rw [degree_ofMultiplicity] at hdeg
  have hm01 : m s((0 : Fin 2), 1) = 2 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simpa only [herase, Finset.sum_singleton] using hdeg
  rw [isTriangular_ofMultiplicity_iff] at htri
  obtain ⟨z, hz0, hz1, _, _⟩ := htri 0 1 (by decide) (by omega)
  fin_cases z
  · exact hz0 rfl
  · exact hz1 rfl

end Examples

end Graph
