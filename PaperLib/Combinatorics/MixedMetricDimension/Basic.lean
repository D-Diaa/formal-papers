module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

/-!
# Edge Metric Dimension, Structural Membership Laws, and Maximal-Neighbor Characterization

This module extends `PaperLib.Combinatorics.SimpleGraph.MetricDimension` with edge metric
generators and edge metric dimension, the 0--1 linear-inequality characterization of mixed metric
generators and mixed metric dimension, twin and simplicial/leaf membership laws for mixed metric
generators, the complement-singleton generator criterion, and the exact characterization of finite
simple graphs satisfying `G.mixedMetricDim = Fintype.card V` via maximal neighbors.

## Main declarations

* `SimpleGraph.IsEdgeMetricGenerator`, `SimpleGraph.edgeMetricDim`: edge metric generators and edge
  metric dimension on `SimpleGraph V`, with `IsMixedMetricGenerator.isEdgeMetricGenerator`,
  `edgeMetricDim_le_mixedMetricDim`, and `max_metricDim_edgeMetricDim_le_mixedMetricDim`.
* `SimpleGraph.Connected.isMixedMetricGenerator_iff_linear_ineq`,
  `SimpleGraph.Connected.mixedMetricDim_eq_sInf_linear_program`: equivalence between mixed metric
  generators / `mixedMetricDim` on finite connected graphs and 0--1 indicator vectors satisfying
  pairwise distance-difference linear constraints.
* `SimpleGraph.AreTrueTwins`, `SimpleGraph.AreFalseTwins`, `SimpleGraph.IsMaximalNeighbor`:
  closed-neighborhood twins, open-neighborhood twins, and maximal neighbors (`u ∈ N(v)` with
  `N[v] ⊆ N[u]`).
* `SimpleGraph.AreTrueTwins.mem_of_isMixedMetricGenerator`,
  `SimpleGraph.AreFalseTwins.mem_or_mem_of_isMetricGenerator`,
  `SimpleGraph.AreFalseTwins.mem_or_mem_of_isMixedMetricGenerator`,
  `SimpleGraph.IsSimplicial.mem_of_isMixedMetricGenerator`,
  `SimpleGraph.IsLeaf.mem_of_isMixedMetricGenerator`,
  `SimpleGraph.mem_of_degree_eq_one_of_isMixedMetricGenerator`: structural forced-membership laws.
* `SimpleGraph.isMixedMetricGenerator_compl_singleton_of_forall_adj`,
  `SimpleGraph.mixedMetricDim_eq_card_iff_forall_exists_isMaximalNeighbor`: complement-singleton
  mixed metric generator criterion and characterization of `G.mixedMetricDim = Fintype.card V`.
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Edge metric generators and edge metric dimension -/

section EdgeMetricDimension

variable {V W : Type*}

/-- A vertex subset `S : Set V` is an *edge metric generator* of `G` if every pair of distinct
edges `e₁ ≠ e₂` in `G.edgeSet` is distinguished by `G.edgeEDist v` for some `v ∈ S`. -/
def IsEdgeMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → ∃ v ∈ S, G.edgeEDist v e₁.1 ≠ G.edgeEDist v e₂.1

/-- Unfolding identity for `SimpleGraph.IsEdgeMetricGenerator`. -/
theorem isEdgeMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsEdgeMetricGenerator S =
      (∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → ∃ v ∈ S, G.edgeEDist v e₁.1 ≠ G.edgeEDist v e₂.1) := by rfl

/-- Contrapositive characterization of `SimpleGraph.IsEdgeMetricGenerator`: edges with identical
extended vertex--edge distances to every `v ∈ S` coincide. -/
theorem isEdgeMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsEdgeMetricGenerator S ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, (∀ v ∈ S, G.edgeEDist v e₁.1 = G.edgeEDist v e₂.1) → e₁ = e₂ := by
  rw [isEdgeMetricGenerator_def]
  refine ⟨fun h e₁ e₂ heq ↦ by_contra fun hne ↦ let ⟨v, hv, hd⟩ := h hne; hd (heq v hv),
    fun h e₁ e₂ hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

/-- The *edge metric dimension* `G.edgeMetricDim` of a simple graph `G`, defined as the infimum of
cardinalities of finite edge metric generators of `G`. -/
noncomputable def edgeMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsEdgeMetricGenerator (S : Set V)}

/-- Unfolding identity for `SimpleGraph.edgeMetricDim`. -/
theorem edgeMetricDim_def (G : SimpleGraph V) :
    G.edgeMetricDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsEdgeMetricGenerator (S : Set V)} := by rfl

/-- On a connected graph, `IsEdgeMetricGenerator` can be checked with `G.edgeDist`. -/
theorem Connected.isEdgeMetricGenerator_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) :
    G.IsEdgeMetricGenerator S ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → ∃ v ∈ S, G.edgeDist v e₁.1 ≠ G.edgeDist v e₂.1 := by
  rw [isEdgeMetricGenerator_def]
  refine forall₃_congr fun e₁ e₂ _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← hconn.coe_edgeDist_eq_edgeEDist v e₁.1, ← hconn.coe_edgeDist_eq_edgeEDist v e₂.1,
    Nat.cast_injective.ne_iff]

/-- Any superset of an edge metric generator is an edge metric generator. -/
theorem IsEdgeMetricGenerator.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsEdgeMetricGenerator S) : G.IsEdgeMetricGenerator T := fun _ _ hne ↦
  let ⟨v, hv, hd⟩ := hS hne
  ⟨v, hST hv, hd⟩

/-- Every mixed metric generator of `G` is in particular an edge metric generator of `G`. -/
theorem IsMixedMetricGenerator.isEdgeMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMixedMetricGenerator S) : G.IsEdgeMetricGenerator S := fun _ _ hne ↦
  hS (fun h ↦ hne (Sum.inr.inj h))

/-- The full vertex set `Set.univ` is always an edge metric generator of `G`. -/
theorem isEdgeMetricGenerator_univ (G : SimpleGraph V) :
    G.IsEdgeMetricGenerator (Set.univ : Set V) :=
  G.isMixedMetricGenerator_univ.isEdgeMetricGenerator

/-- Every finite graph admits a finite edge metric generator of cardinality `G.edgeMetricDim`. -/
theorem exists_finset_card_eq_edgeMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.edgeMetricDim ∧ G.IsEdgeMetricGenerator (S : Set V) := by
  classical
  cases nonempty_fintype V
  exact show G.edgeMetricDim ∈
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsEdgeMetricGenerator (S : Set V)} from
    Nat.sInf_mem
      ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isEdgeMetricGenerator_univ⟩

/-- Any finite edge metric generator `S` yields `G.edgeMetricDim ≤ S.card`. -/
theorem edgeMetricDim_le_of_isEdgeMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsEdgeMetricGenerator (S : Set V)) : G.edgeMetricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- On any finite graph, the edge metric dimension is at most the mixed metric dimension. -/
theorem edgeMetricDim_le_mixedMetricDim [Finite V] (G : SimpleGraph V) :
    G.edgeMetricDim ≤ G.mixedMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
  exact (edgeMetricDim_le_of_isEdgeMetricGenerator hS.isEdgeMetricGenerator).trans_eq hcard

/-- On any finite graph, `max G.metricDim G.edgeMetricDim ≤ G.mixedMetricDim`. -/
theorem max_metricDim_edgeMetricDim_le_mixedMetricDim [Finite V] (G : SimpleGraph V) :
    max G.metricDim G.edgeMetricDim ≤ G.mixedMetricDim :=
  max_le G.metricDim_le_mixedMetricDim G.edgeMetricDim_le_mixedMetricDim

/-- Graph isomorphisms preserve edge metric generators. -/
theorem Iso.isEdgeMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsEdgeMetricGenerator (f '' S) ↔ G.IsEdgeMetricGenerator S := by
  rw [isEdgeMetricGenerator_def, isEdgeMetricGenerator_def]
  refine ⟨fun h e₁ e₂ hne ↦ ?_, fun h e₁ e₂ hne ↦ ?_⟩
  · obtain ⟨w, ⟨v, hv, rfl⟩, hd⟩ := h (f.mapEdgeSet.injective.ne hne)
    exact ⟨v, hv, by simpa [Iso.mapEdgeSet] using hd⟩
  · obtain ⟨v, hv, hd⟩ := h (f.mapEdgeSet.symm.injective.ne hne)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    have h₁ := Subtype.ext_iff.mp (f.mapEdgeSet.apply_symm_apply e₁)
    have h₂ := Subtype.ext_iff.mp (f.mapEdgeSet.apply_symm_apply e₂)
    change Sym2.map f (f.mapEdgeSet.symm e₁).1 = e₁.1 at h₁
    change Sym2.map f (f.mapEdgeSet.symm e₂).1 = e₂.1 at h₂
    rw [← h₁, ← h₂, f.edgeEDist_map, f.edgeEDist_map]
    exact hd

/-- Graph isomorphisms preserve edge metric dimension. -/
theorem Iso.edgeMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.edgeMetricDim = H.edgeMetricDim := by
  classical
  rw [edgeMetricDim_def, edgeMetricDim_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isEdgeMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isEdgeMetricGenerator_iff.mpr hT⟩

/-- Every connected finite graph on a nontrivial vertex type satisfies
`2 ≤ G.mixedMetricDim` and `G.mixedMetricDim ≤ Fintype.card V`. -/
theorem Connected.two_le_and_mixedMetricDim_le_card [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    2 ≤ G.mixedMetricDim ∧ G.mixedMetricDim ≤ Fintype.card V := by
  refine ⟨?_, G.mixedMetricDim_le_card⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ => exact two_le_mixedMetricDim_of_exists_adj ⟨u, w, hadj⟩

end EdgeMetricDimension

/-! ### 2. 0--1 integer linear-inequality characterization -/

section LinearProgram

variable {V : Type*}

/-- On a connected finite graph, a binary indicator vector `y : V → ℕ` (`y v ∈ {0, 1}`) satisfies
the pairwise element-distance linear inequalities
`1 ≤ ∑ v, |elemDist v z₁ - elemDist v z₂| * y v` for all `z₁ ≠ z₂` in `V ⊕ G.edgeSet` if and only
if `{v | y v = 1}` is a mixed metric generator of `G`. -/
theorem Connected.isMixedMetricGenerator_iff_linear_ineq [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {y : V → ℕ} (hy : ∀ v, y v = 0 ∨ y v = 1) :
    G.IsMixedMetricGenerator {v : V | y v = 1} ↔
      ∀ z₁ z₂ : V ⊕ G.edgeSet, z₁ ≠ z₂ →
        1 ≤ ∑ v : V, Int.natAbs ((G.elemDist v z₁ : ℤ) - (G.elemDist v z₂ : ℤ)) * y v := by
  rw [hconn.isMixedMetricGenerator_iff_dist]
  refine ⟨fun hgen z₁ z₂ hne ↦ ?_, fun hineq z₁ z₂ hne ↦ ?_⟩
  · obtain ⟨v₀, hv₀, hdist⟩ := hgen hne
    have hpos : 1 ≤ Int.natAbs ((G.elemDist v₀ z₁ : ℤ) - (G.elemDist v₀ z₂ : ℤ)) * y v₀ := by
      rw [hv₀, mul_one]
      have hsub_ne : (G.elemDist v₀ z₁ : ℤ) - (G.elemDist v₀ z₂ : ℤ) ≠ 0 :=
        sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hdist)
      exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hsub_ne)
    exact hpos.trans (Finset.single_le_sum
      (f := fun v ↦ Int.natAbs ((G.elemDist v z₁ : ℤ) - (G.elemDist v z₂ : ℤ)) * y v)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀))
  · have hsum_pos : 0 < ∑ v : V,
        Int.natAbs ((G.elemDist v z₁ : ℤ) - (G.elemDist v z₂ : ℤ)) * y v := hineq z₁ z₂ hne
    obtain ⟨v₀, _, hv₀_pos⟩ := Finset.sum_pos_iff.mp hsum_pos
    rcases hy v₀ with hy0 | hy1
    · rw [hy0, mul_zero] at hv₀_pos; exact (lt_irrefl 0 hv₀_pos).elim
    · refine ⟨v₀, hy1, fun heq ↦ ?_⟩
      rw [heq, sub_self, Int.natAbs_zero, zero_mul] at hv₀_pos
      exact lt_irrefl 0 hv₀_pos

/-- On a connected finite graph, `G.mixedMetricDim` equals the minimum objective value `∑ v, y v`
over all 0--1 vectors `y : V → ℕ` satisfying the pairwise element-distance linear constraints. -/
theorem Connected.mixedMetricDim_eq_sInf_linear_program [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.mixedMetricDim =
      sInf {k : ℕ | ∃ y : V → ℕ, (∀ v, y v = 0 ∨ y v = 1) ∧ (∑ v : V, y v) = k ∧
        ∀ z₁ z₂ : V ⊕ G.edgeSet, z₁ ≠ z₂ →
          1 ≤ ∑ v : V, Int.natAbs ((G.elemDist v z₁ : ℤ) - (G.elemDist v z₂ : ℤ)) * y v} := by
  classical
  rw [mixedMetricDim_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    let y : V → ℕ := fun v ↦ if v ∈ S then 1 else 0
    have hy : ∀ v, y v = 0 ∨ y v = 1 := fun v ↦ by by_cases hv : v ∈ S <;> simp [y, hv]
    have hset : {v : V | y v = 1} = (S : Set V) := by
      ext v; by_cases hv : v ∈ S <;> simp [y, hv]
    have hsum : (∑ v : V, y v) = S.card := by simp [y]
    exact ⟨y, hy, hsum, (hconn.isMixedMetricGenerator_iff_linear_ineq hy).mp (hset ▸ hS)⟩
  · rintro ⟨y, hy, rfl, hineq⟩
    let S : Finset V := Finset.univ.filter fun v ↦ y v = 1
    have hcoe : (S : Set V) = {v : V | y v = 1} := by ext v; simp [S]
    have hcard : S.card = ∑ v : V, y v := by
      have hy_eq : ∀ v : V, y v = if v ∈ S then 1 else 0 := fun v ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hy v with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hy_eq]
      simp
    exact ⟨S, hcard, hcoe ▸ (hconn.isMixedMetricGenerator_iff_linear_ineq hy).mpr hineq⟩

end LinearProgram

/-! ### 3. Structural membership laws: true twins, false twins, simplicial vertices, and leaves -/

section StructuralMembership

variable {V : Type*}

/-- Distinct vertices `u` and `v` are *true twins* in `G` if they have identical closed
neighborhoods `N[u] = N[v]` (`∀ w, (w = u ∨ G.Adj u w) ↔ (w = v ∨ G.Adj v w)`). -/
def AreTrueTwins (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w : V, (w = u ∨ G.Adj u w) ↔ (w = v ∨ G.Adj v w)

/-- Unfolding identity for `SimpleGraph.AreTrueTwins`. -/
theorem areTrueTwins_def (G : SimpleGraph V) (u v : V) :
    G.AreTrueTwins u v = (u ≠ v ∧ ∀ w : V, (w = u ∨ G.Adj u w) ↔ (w = v ∨ G.Adj v w)) := by rfl

/-- Symmetry of `SimpleGraph.AreTrueTwins`. -/
theorem AreTrueTwins.symm {G : SimpleGraph V} {u v : V} (h : G.AreTrueTwins u v) :
    G.AreTrueTwins v u :=
  ⟨h.1.symm, fun w ↦ (h.2 w).symm⟩

/-- True twins are adjacent. -/
theorem AreTrueTwins.adj {G : SimpleGraph V} {u v : V} (h : G.AreTrueTwins u v) : G.Adj u v := by
  have hv := (h.2 u).mp (Or.inl rfl)
  rcases hv with heq | hadj
  · exact (h.1 heq).elim
  · exact hadj.symm

/-- Distinct vertices `u` and `v` are *false twins* in `G` if they have identical open
neighborhoods `G.neighborSet u = G.neighborSet v`. -/
def AreFalseTwins (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.neighborSet u = G.neighborSet v

/-- Unfolding identity for `SimpleGraph.AreFalseTwins`. -/
theorem areFalseTwins_def (G : SimpleGraph V) (u v : V) :
    G.AreFalseTwins u v = (u ≠ v ∧ G.neighborSet u = G.neighborSet v) := by rfl

/-- Symmetry of `SimpleGraph.AreFalseTwins`. -/
theorem AreFalseTwins.symm {G : SimpleGraph V} {u v : V} (h : G.AreFalseTwins u v) :
    G.AreFalseTwins v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- A vertex `u` is a *maximal neighbor* of `v` in `G` if `G.Adj v u` and `N[v] ⊆ N[u]`, i.e.,
every neighbor `w` of `v` satisfies `w = u` or `G.Adj u w`. -/
def IsMaximalNeighbor (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj v u ∧ ∀ w : V, G.Adj v w → w = u ∨ G.Adj u w

/-- Unfolding identity for `SimpleGraph.IsMaximalNeighbor`. -/
theorem isMaximalNeighbor_def (G : SimpleGraph V) (u v : V) :
    G.IsMaximalNeighbor u v = (G.Adj v u ∧ ∀ w : V, G.Adj v w → w = u ∨ G.Adj u w) := by rfl

/-- Closed-neighborhood inclusion characterization of `SimpleGraph.IsMaximalNeighbor`. -/
theorem isMaximalNeighbor_iff_closed_subset {G : SimpleGraph V} {u v : V} :
    G.IsMaximalNeighbor u v ↔
      G.Adj v u ∧ insert v (G.neighborSet v) ⊆ insert u (G.neighborSet u) := by
  rw [isMaximalNeighbor_def]
  refine ⟨fun ⟨hadj, hsub⟩ ↦ ⟨hadj, fun w hw ↦ ?_⟩, fun ⟨hadj, hsub⟩ ↦ ⟨hadj, fun w hw ↦ ?_⟩⟩
  · rcases Set.mem_insert_iff.mp hw with rfl | hvw
    · exact Set.mem_insert_of_mem _ hadj.symm
    · exact hsub w hvw
  · exact hsub (Set.mem_insert_of_mem v hw)

/-- Key first-step domination lemma: if `G.IsMaximalNeighbor u v`, then for every vertex `x ≠ v`,
`G.edist x u ≤ G.edist x v`, and hence `G.edgeEDist x s(v, u) = G.edist x u`. -/
private lemma IsMaximalNeighbor.edgeEDist_eq_edist {G : SimpleGraph V} {u v x : V}
    (hmax : G.IsMaximalNeighbor u v) (hxv : x ≠ v) :
    G.edgeEDist x s(v, u) = G.edist x u := by
  have hle : G.edist x u ≤ G.edist x v := by
    rw [edist_comm (u := x) (v := u), edist_comm (u := x) (v := v)]
    rcases eq_or_ne (G.edist v x) ⊤ with htop | hfin
    · simp [htop]
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hfin
      change G.edist v x = (k : ℕ∞) at hk
      obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hk
      cases p with
      | nil => exact (hxv rfl).elim
      | @cons _ w _ hvw q =>
        rw [hk, ← hp, Walk.length_cons, Nat.cast_add, Nat.cast_one]
        rcases hmax.2 w hvw with rfl | huw
        · exact (edist_le q).trans (le_self_add)
        · exact edist_le (Walk.cons huw q)
  rw [edgeEDist_mk, min_eq_right hle]

/-- If `G.IsMaximalNeighbor u v`, then `v` belongs to every mixed metric generator of `G`. -/
theorem IsMaximalNeighbor.mem_of_isMixedMetricGenerator {G : SimpleGraph V} {u v : V}
    (hmax : G.IsMaximalNeighbor u v) {S : Set V} (hS : G.IsMixedMetricGenerator S) : v ∈ S := by
  let e : G.edgeSet := ⟨s(v, u), hmax.1⟩
  obtain ⟨x, hxS, hdiff⟩ := hS (Sum.inl_ne_inr (a := u) (b := e))
  by_contra hxv_mem
  have hxv : x ≠ v := fun h ↦ hxv_mem (h ▸ hxS)
  exact hdiff (by simp [e, hmax.edgeEDist_eq_edist hxv])

/-- If `u` and `v` are true twins in `G`, then both `u` and `v` belong to every mixed metric
generator of `G`. -/
theorem AreTrueTwins.mem_of_isMixedMetricGenerator {G : SimpleGraph V} {u v : V}
    (htw : G.AreTrueTwins u v) {S : Set V} (hS : G.IsMixedMetricGenerator S) :
    u ∈ S ∧ v ∈ S := by
  have hmax_vu : G.IsMaximalNeighbor v u :=
    ⟨htw.adj, fun w huw ↦ (htw.2 w).mp (Or.inr huw)⟩
  have hmax_uv : G.IsMaximalNeighbor u v :=
    ⟨htw.symm.adj, fun w hvw ↦ (htw.symm.2 w).mp (Or.inr hvw)⟩
  exact ⟨hmax_vu.mem_of_isMixedMetricGenerator hS, hmax_uv.mem_of_isMixedMetricGenerator hS⟩

/-- If `u` and `v` are false twins in `G`, then every metric generator `S` of `G` contains at least
one of `u` and `v`. -/
theorem AreFalseTwins.mem_or_mem_of_isMetricGenerator {G : SimpleGraph V} {u v : V}
    (hft : G.AreFalseTwins u v) {S : Set V} (hS : G.IsMetricGenerator S) : u ∈ S ∨ v ∈ S := by
  have hle_step : ∀ {a b x : V}, G.neighborSet a = G.neighborSet b → x ≠ a →
      G.edist x b ≤ G.edist x a := by
    intro a b x hnb hxa
    rw [edist_comm (u := x) (v := b), edist_comm (u := x) (v := a)]
    rcases eq_or_ne (G.edist a x) ⊤ with htop | hfin
    · simp [htop]
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hfin
      change G.edist a x = (k : ℕ∞) at hk
      obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hk
      cases p with
      | nil => exact (hxa rfl).elim
      | @cons _ w _ haw q =>
        have hbw : G.Adj b w := by
          have : w ∈ G.neighborSet a := haw
          rwa [hnb] at this
        rw [hk, ← hp]
        exact edist_le (Walk.cons hbw q)
  obtain ⟨x, hxS, hdiff⟩ := hS hft.1
  by_cases hxu : x = u
  · exact Or.inl (hxu ▸ hxS)
  · by_cases hxv : x = v
    · exact Or.inr (hxv ▸ hxS)
    · exfalso
      exact hdiff (le_antisymm (hle_step hft.2.symm hxv) (hle_step hft.2 hxu))

/-- If `u` and `v` are false twins in `G`, then every mixed metric generator `S` of `G` contains at
least one of `u` and `v`. -/
theorem AreFalseTwins.mem_or_mem_of_isMixedMetricGenerator {G : SimpleGraph V} {u v : V}
    (hft : G.AreFalseTwins u v) {S : Set V} (hS : G.IsMixedMetricGenerator S) : u ∈ S ∨ v ∈ S :=
  hft.mem_or_mem_of_isMetricGenerator hS.isMetricGenerator

/-- Every simplicial (extreme) vertex `u` having at least one neighbor belongs to every mixed
metric generator of `G`. -/
theorem IsSimplicial.mem_of_isMixedMetricGenerator {G : SimpleGraph V} {u : V}
    (hsim : G.IsSimplicial u) (hne : (G.neighborSet u).Nonempty) {S : Set V}
    (hS : G.IsMixedMetricGenerator S) : u ∈ S := by
  obtain ⟨v, huv⟩ := hne
  have hmax : G.IsMaximalNeighbor v u := by
    refine ⟨huv, fun w huw ↦ ?_⟩
    by_cases hwv : w = v
    · exact Or.inl hwv
    · exact Or.inr (hsim huv huw (Ne.symm hwv))
  exact hmax.mem_of_isMixedMetricGenerator hS

/-- Every leaf vertex `u` (`G.IsLeaf u`) belongs to every mixed metric generator of `G`. -/
theorem IsLeaf.mem_of_isMixedMetricGenerator {G : SimpleGraph V} {u : V}
    (hleaf : G.IsLeaf u) {S : Set V} (hS : G.IsMixedMetricGenerator S) : u ∈ S := by
  have hsim : G.IsSimplicial u := fun x hx y hy hxy ↦
    (hxy (hleaf.eq_of_adj hx hy)).elim
  exact hsim.mem_of_isMixedMetricGenerator hleaf.nonempty_neighborSet hS

/-- Every degree-`1` vertex `u` belongs to every mixed metric generator of `G`. -/
theorem mem_of_degree_eq_one_of_isMixedMetricGenerator {G : SimpleGraph V} {u : V}
    [Fintype (G.neighborSet u)] (hdeg : G.degree u = 1) {S : Set V}
    (hS : G.IsMixedMetricGenerator S) : u ∈ S :=
  (G.isLeaf_iff_degree_eq_one.mpr hdeg).mem_of_isMixedMetricGenerator hS

end StructuralMembership

/-! ### 4. Complement-singleton criterion and maximal-neighbor characterization of `mdim = |V|` -/

section MaximalNeighborCharacterization

variable {V : Type*}

private lemma exists_mem_not_mem_of_ne_edgeSet' {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) : ∃ v : V, v ∈ e₁.1 ∧ v ∉ e₂.1 := by
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, _⟩
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := hs₁.ne
      by_contra hnot
      push Not at hnot
      have ha : a = c ∨ a = d := Sym2.mem_iff.mp (hnot a (by simp))
      have hb : b = c ∨ b = d := Sym2.mem_iff.mp (hnot b (by simp))
      apply hne
      apply Subtype.ext
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim

private lemma compl_singleton_sep_edges {G : SimpleGraph V} (v : V) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) :
    ∃ x ∈ ({v}ᶜ : Set V), G.edgeEDist x e₁.1 ≠ G.edgeEDist x e₂.1 := by
  obtain ⟨u₁, hu₁, hnot₁⟩ := exists_mem_not_mem_of_ne_edgeSet' hne
  by_cases huv₁ : u₁ = v
  · subst huv₁
    obtain ⟨u₂, hu₂, hnot₂⟩ := exists_mem_not_mem_of_ne_edgeSet' hne.symm
    have hu₂_ne : u₂ ≠ u₁ := fun h ↦ hnot₂ (h ▸ hu₁)
    exact ⟨u₂, hu₂_ne, fun heq ↦
      hnot₂ ((G.edgeEDist_eq_zero_iff).mp (heq.trans ((G.edgeEDist_eq_zero_iff).mpr hu₂)))⟩
  · exact ⟨u₁, huv₁, fun heq ↦
      hnot₁ ((G.edgeEDist_eq_zero_iff).mp (heq.symm.trans ((G.edgeEDist_eq_zero_iff).mpr hu₁)))⟩

/-- Complement-singleton mixed metric generator criterion: for any vertex `v : V`, if for every
neighbor `w` of `v` there exists `x ∈ {v}ᶜ` with `G.edgeEDist x s(v, w) ≠ G.edist x w`, then `{v}ᶜ`
is a mixed metric generator of `G`. -/
theorem isMixedMetricGenerator_compl_singleton_of_forall_adj {G : SimpleGraph V} (v : V)
    (hsep : ∀ w : V, G.Adj v w → ∃ x ∈ ({v}ᶜ : Set V), G.edgeEDist x s(v, w) ≠ G.edist x w) :
    G.IsMixedMetricGenerator ({v}ᶜ : Set V) := by
  have hv_edge : ∀ (u : V) (e : G.edgeSet),
      ∃ x ∈ ({v}ᶜ : Set V), G.edist x u ≠ G.edgeEDist x e.1 := by
    intro u e
    by_cases huv : u = v
    · subst huv
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        by_cases hau : a = u
        · subst hau
          exact ⟨b, hs.ne.symm, by simp [edist_eq_zero_iff, hs.ne.symm]⟩
        · exact ⟨a, hau, by simp [edist_eq_zero_iff, hau]⟩
    · by_cases hue : u ∈ e.1
      · rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · by_cases hbv : b = v
            · subst hbv
              obtain ⟨x, hx, hne⟩ := hsep u hs.symm
              exact ⟨x, hx, by simpa [Sym2.eq_swap] using hne.symm⟩
            · exact ⟨b, hbv, by simp [edist_eq_zero_iff, hs.ne.symm]⟩
          · by_cases hav : a = v
            · subst hav
              obtain ⟨x, hx, hne⟩ := hsep u hs
              exact ⟨x, hx, hne.symm⟩
            · exact ⟨a, hav, by simp [edist_eq_zero_iff, hs.ne]⟩
      · exact ⟨u, huv, fun heq ↦
          hue ((G.edgeEDist_eq_zero_iff).mp (heq.symm.trans (by simp)))⟩
  rintro (u | e₁) (w | e₂) hxy
  · have huw : u ≠ w := fun h ↦ hxy (h ▸ rfl)
    by_cases huv : u = v
    · subst huv
      refine ⟨w, huw.symm, ?_⟩
      simp only [elemEDist_inl, edist_self]
      exact fun heq ↦ huw (edist_eq_zero_iff.mp heq).symm
    · refine ⟨u, huv, ?_⟩
      simp only [elemEDist_inl, edist_self]
      exact fun heq ↦ huw (edist_eq_zero_iff.mp heq.symm)
  · exact hv_edge u e₂
  · obtain ⟨x, hx, hne⟩ := hv_edge w e₁
    exact ⟨x, hx, hne.symm⟩
  · exact compl_singleton_sep_edges v fun h ↦ hxy (h ▸ rfl)

/-- For any vertex `v`, `{v}ᶜ` is a mixed metric generator of `G` if and only if `v` has no maximal
neighbor in `G`. -/
theorem isMixedMetricGenerator_compl_singleton_iff_not_exists_isMaximalNeighbor
    {G : SimpleGraph V} (v : V) :
    G.IsMixedMetricGenerator ({v}ᶜ : Set V) ↔ ¬ ∃ u : V, G.IsMaximalNeighbor u v := by
  refine ⟨fun hgen ⟨u, hmax⟩ ↦ ?_, fun hno ↦ ?_⟩
  · exact hmax.mem_of_isMixedMetricGenerator hgen rfl
  · refine isMixedMetricGenerator_compl_singleton_of_forall_adj v fun w hvw ↦ ?_
    have hnot : ¬ G.IsMaximalNeighbor w v := fun h ↦ hno ⟨w, h⟩
    rw [isMaximalNeighbor_def] at hnot
    push Not at hnot
    obtain ⟨v', hvv', hne_w, hnot_adj⟩ := hnot hvw
    have hv'_ne_v : v' ≠ v := G.ne_of_adj hvv' |>.symm
    refine ⟨v', hv'_ne_v, ?_⟩
    have hed_le : G.edgeEDist v' s(v, w) ≤ 1 := by
      rw [edgeEDist_mk, edist_eq_one_iff_adj.mpr hvv'.symm]
      exact min_le_left _ _
    intro heq
    rw [heq] at hed_le
    rcases edist_le_one_iff_adj_or_eq.mp hed_le with hadj | heq'
    · exact hnot_adj hadj.symm
    · exact hne_w heq'

/-- **Characterization of graphs with maximum mixed metric dimension**: on any finite vertex type
`V`, `G.mixedMetricDim = Fintype.card V` holds if and only if every vertex of `G` admits a maximal
neighbor. -/
theorem mixedMetricDim_eq_card_iff_forall_exists_isMaximalNeighbor [Fintype V]
    (G : SimpleGraph V) :
    G.mixedMetricDim = Fintype.card V ↔ ∀ v : V, ∃ u : V, G.IsMaximalNeighbor u v := by
  classical
  refine ⟨fun hdim v ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hno
    have hgen := (isMixedMetricGenerator_compl_singleton_iff_not_exists_isMaximalNeighbor v).mpr hno
    have hcoe : ((Finset.univ.erase v : Finset V) : Set V) = ({v}ᶜ : Set V) := by ext x; simp
    have hle := mixedMetricDim_le_of_isMixedMetricGenerator (S := Finset.univ.erase v) (hcoe ▸ hgen)
    rw [hdim, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  · apply le_antisymm G.mixedMetricDim_le_card
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
    have huniv : S = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨u, hmax⟩ := hall v
      exact hmax.mem_of_isMixedMetricGenerator hS
    rw [← hcard, huniv, Finset.card_univ]

end MaximalNeighborCharacterization

end SimpleGraph
