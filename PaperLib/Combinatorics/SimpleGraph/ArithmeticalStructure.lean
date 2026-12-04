module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Order.WellQuasiOrder

/-!
# Arithmetical Structures on Simple Graphs and the Clique-Star Transformation

This module develops the general theory of arithmetical structures on finite simple graphs
`G : SimpleGraph V` and the Corrales–Valencia clique-star transformation:

1. **Vertex neighborhood subgraph & generalized Laplacian**: `SimpleGraph.neighborSubgraph` and
   `SimpleGraph.genLapMatrix` (`Matrix.diagonal d - G.adjMatrix R`), with entry formulas, symmetry,
   matrix-vector product, specialization to `SimpleGraph.lapMatrix`, and non-positive off-diagonal
   entries.
2. **Arithmetical structures and `r`-structures**: `IsArithStructure`, `ArithStructure`,
   `IsArithRStructure`, `ArithRStructure`, `arithDOfR`, `laplacianArithD`, `laplacianArithR`,
   `arithUnitCount`, kernel characterization over `ℤ`, equivalence `arithStructureEquivRStructure`,
   Laplacian existence, and isomorphism transfer `Iso.arithStructureEquiv`.
3. **Fundamental identities, incomparability, uniqueness, and finiteness**: bilinear symmetry
   (`sum_d_mul_r_mul_r_eq`, `sum_sub_d_mul_r_mul_r_eq_zero`), `d`-vector incomparability
   (`eq_of_le`), uniqueness of `r` given `d` on connected graphs
   (`Connected.eq_of_isArithStructure_same_d`), Lorenzini's finiteness theorem on connected graphs
   via Dickson's lemma (`Connected.finite_arithStructure`, `Connected.finite_arithRStructure`),
   non-Laplacian degree dichotomy (`exists_lt_and_gt_degree_of_ne`), and non-adjacency of `d = 1`
   vertices (`one_lt_d_of_adj_of_d_eq_one`).
4. **Clique-star and iterated clique-star transformations**: `cliqueStar`, `card_cliqueStar`,
   `cliqueStarD`, `cliqueStarR`, forward extension, Corrales–Valencia bijection
   `cliqueStarArithEquiv`, pendant-edge and edge-subdivision specializations, sharpness
   counterexample on `⊥ : SimpleGraph Unit`, iterated operations (`iterCliqueStarVert`,
   `CliqueSeq`, `iterCliqueStar`, `iterCliqueStarD`, `iterCliqueStarR`,
   `iterCliqueStarSuccArithEquiv`), and monotonicity (`cliqueStarArithEmbedding`,
   `card_arithStructure_le_cliqueStar`).
5. **Complete classification on `K₃ ≅ C₃`**: `c3ArithPairs`, `card_c3ArithPairs`,
   `isArithStructure_completeGraph_fin3_iff`, `c3ArithStructureEquiv`,
   `fintypeCard_arithStructure_completeGraph_fin3`, `arithUnitCount_completeGraph_fin3_eq`, and
   `arithUnitCount_completeGraph_fin3_pos`, plus non-vacuity and disconnectedness witnesses.

## Main declarations

- `SimpleGraph.neighborSubgraph`, `SimpleGraph.genLapMatrix`,
  `SimpleGraph.isSymm_genLapMatrix`, `SimpleGraph.genLapMatrix_mulVec_apply`,
  `SimpleGraph.genLapMatrix_degree_eq_lapMatrix`, `SimpleGraph.genLapMatrix_offDiag_nonpos`
- `SimpleGraph.IsArithStructure`, `SimpleGraph.ArithStructure`,
  `SimpleGraph.IsArithRStructure`, `SimpleGraph.ArithRStructure`,
  `SimpleGraph.arithDOfR`, `SimpleGraph.laplacianArithD`, `SimpleGraph.laplacianArithR`,
  `SimpleGraph.arithUnitCount`, `SimpleGraph.isArithStructure_iff_genLapMatrix_mulVec_eq_zero`,
  `SimpleGraph.arithStructureEquivRStructure`, `SimpleGraph.isArithStructure_laplacian`,
  `SimpleGraph.Iso.isArithStructure_iff`, `SimpleGraph.Iso.arithStructureEquiv`
- `SimpleGraph.IsArithStructure.sum_d_mul_r_mul_r_eq`,
  `SimpleGraph.IsArithStructure.sum_sub_d_mul_r_mul_r_eq_zero`,
  `SimpleGraph.IsArithStructure.eq_of_le`,
  `SimpleGraph.Connected.eq_of_isArithStructure_same_d`,
  `SimpleGraph.Connected.finite_arithStructure`,
  `SimpleGraph.Connected.finite_arithRStructure`,
  `SimpleGraph.Connected.fintypeArithStructure`,
  `SimpleGraph.Connected.fintypeArithRStructure`,
  `SimpleGraph.IsArithStructure.exists_lt_and_gt_degree_of_ne`,
  `SimpleGraph.IsArithStructure.one_lt_d_of_adj_of_d_eq_one`,
  `SimpleGraph.IsArithStructure.one_lt_d_of_adj_of_d_eq_one_of_connected`
- `SimpleGraph.cliqueStar`, `SimpleGraph.card_cliqueStar`, `SimpleGraph.cliqueStarD`,
  `SimpleGraph.cliqueStarR`, `SimpleGraph.IsArithStructure.cliqueStar`,
  `SimpleGraph.isArithStructure_cliqueStar_iff`, `SimpleGraph.cliqueStarArithEquiv`,
  `SimpleGraph.IsArithStructure.cliqueStar_singleton`,
  `SimpleGraph.isArithStructure_cliqueStar_singleton_iff`,
  `SimpleGraph.cliqueStarSingletonArithEquiv`, `SimpleGraph.IsArithStructure.cliqueStar_pair`,
  `SimpleGraph.isArithStructure_cliqueStar_pair_iff`, `SimpleGraph.cliqueStarPairArithEquiv`,
  `SimpleGraph.counterexample_isArithStructure_cliqueStar_singleton`,
  `SimpleGraph.iterCliqueStarVert`, `SimpleGraph.CliqueSeq`, `SimpleGraph.iterCliqueStar`,
  `SimpleGraph.iterCliqueStarD`, `SimpleGraph.iterCliqueStarR`,
  `SimpleGraph.iterCliqueStarSuccArithEquiv`, `SimpleGraph.cliqueStarArithEmbedding`,
  `SimpleGraph.card_arithStructure_le_cliqueStar`
- `SimpleGraph.c3ArithPairs`, `SimpleGraph.card_c3ArithPairs`,
  `SimpleGraph.isArithStructure_completeGraph_fin3_iff`, `SimpleGraph.c3ArithStructureEquiv`,
  `SimpleGraph.fintypeCard_arithStructure_completeGraph_fin3`,
  `SimpleGraph.arithUnitCount_completeGraph_fin3_eq`,
  `SimpleGraph.arithUnitCount_completeGraph_fin3_pos`,
  `SimpleGraph.exists_not_finite_arithStructure_disconnected`
-/

@[expose] public section

namespace SimpleGraph

open Finset Matrix

/-! ### Vertex Neighborhood Subgraph and Generalized Laplacian Matrix -/

section NeighborAndGenLap

variable {V : Type*} (G : SimpleGraph V)

/-- The subgraph of `G` induced by the open neighborhood `G.neighborSet v` of a vertex `v`. -/
def neighborSubgraph (v : V) : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)

theorem neighborSubgraph_def (v : V) : G.neighborSubgraph v = G.induce (G.neighborSet v) := rfl

@[simp, grind =]
theorem neighborSubgraph_adj_iff (v : V) (x y : G.neighborSet v) :
    (G.neighborSubgraph v).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- The generalized Laplacian matrix `Matrix.diagonal d - G.adjMatrix R` of a simple graph `G`
associated with a diagonal vector `d : V → R`. -/
def genLapMatrix (R : Type*) [AddGroupWithOne R] [DecidableEq V] [DecidableRel G.Adj]
    (d : V → R) : Matrix V V R :=
  Matrix.diagonal d - G.adjMatrix R

theorem genLapMatrix_def (R : Type*) [AddGroupWithOne R] [DecidableEq V] [DecidableRel G.Adj]
    (d : V → R) : G.genLapMatrix R d = Matrix.diagonal d - G.adjMatrix R := rfl

@[simp, grind =]
theorem genLapMatrix_apply_same (R : Type*) [AddGroupWithOne R] [DecidableEq V]
    [DecidableRel G.Adj] (d : V → R) (v : V) : G.genLapMatrix R d v v = d v := by
  simp [genLapMatrix_def]

@[simp, grind =]
theorem genLapMatrix_apply_of_ne (R : Type*) [AddGroupWithOne R] [DecidableEq V]
    [DecidableRel G.Adj] (d : V → R) {u v : V} (huv : u ≠ v) :
    G.genLapMatrix R d u v = if G.Adj u v then -1 else 0 := by
  simp only [genLapMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply_ne _ huv,
    adjMatrix_apply, zero_sub]
  split_ifs <;> simp

/-- The generalized Laplacian matrix of a simple graph is symmetric. -/
theorem isSymm_genLapMatrix (R : Type*) [AddGroupWithOne R] [DecidableEq V] [DecidableRel G.Adj]
    (d : V → R) : (G.genLapMatrix R d).IsSymm :=
  (Matrix.isSymm_diagonal d).sub G.isSymm_adjMatrix

/-- Entrywise formula for multiplying the generalized Laplacian matrix by a vector. -/
theorem genLapMatrix_mulVec_apply {R : Type*} [Fintype V] [NonAssocRing R] [DecidableEq V]
    [DecidableRel G.Adj] (d x : V → R) (v : V) :
    (G.genLapMatrix R d *ᵥ x) v = d v * x v - ∑ w ∈ G.neighborFinset v, x w := by
  simp only [genLapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    adjMatrix_mulVec_apply]

/-- Evaluating `genLapMatrix` on the vertex degree vector recovers `SimpleGraph.lapMatrix`. -/
theorem genLapMatrix_degree_eq_lapMatrix (R : Type*) [Fintype V] [AddGroupWithOne R]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.genLapMatrix R (fun v ↦ (G.degree v : R)) = G.lapMatrix R := rfl

/-- Every off-diagonal entry of the generalized Laplacian matrix is non-positive. -/
theorem genLapMatrix_offDiag_nonpos (R : Type*) [Ring R] [PartialOrder R] [IsOrderedRing R]
    [DecidableEq V] [DecidableRel G.Adj] (d : V → R) {u v : V} (huv : u ≠ v) :
    G.genLapMatrix R d u v ≤ 0 := by
  rw [genLapMatrix_apply_of_ne G R d huv]
  split_ifs
  · exact neg_nonpos.mpr zero_le_one
  · exact le_rfl

end NeighborAndGenLap

/-! ### Arithmetical Structures and `r`-Structures -/

section ArithStructureDefs

variable {V : Type*} (G : SimpleGraph V)

/-- A pair `(d, r)` of functions `V → ℕ` is an arithmetical structure on a finite simple graph `G`
if `d` and `r` are strictly positive everywhere, `Finset.univ.gcd r = 1`, and
`d v * r v = ∑ w ∈ G.neighborFinset v, r w` for every vertex `v`. -/
def IsArithStructure [Fintype V] [DecidableRel G.Adj] (d r : V → ℕ) : Prop :=
  (∀ v, 0 < d v) ∧ (∀ v, 0 < r v) ∧ (Finset.univ.gcd r = 1) ∧
    ∀ v, d v * r v = ∑ w ∈ G.neighborFinset v, r w

/-- The subtype of all arithmetical structures `(d, r)` on a finite simple graph `G`. -/
abbrev ArithStructure [Fintype V] [DecidableRel G.Adj] : Type _ :=
  { p : (V → ℕ) × (V → ℕ) // G.IsArithStructure p.1 p.2 }

/-- A weight vector `r : V → ℕ` is an arithmetical `r`-structure on a finite simple graph `G` if
`r` is strictly positive everywhere, `Finset.univ.gcd r = 1`, and at every vertex `v` the neighbor
weight sum is positive and divisible by `r v`. -/
def IsArithRStructure [Fintype V] [DecidableRel G.Adj] (r : V → ℕ) : Prop :=
  (∀ v, 0 < r v) ∧ (Finset.univ.gcd r = 1) ∧
    ∀ v, 0 < ∑ w ∈ G.neighborFinset v, r w ∧ r v ∣ ∑ w ∈ G.neighborFinset v, r w

/-- The subtype of all arithmetical `r`-structures on a finite simple graph `G`. -/
abbrev ArithRStructure [Fintype V] [DecidableRel G.Adj] : Type _ :=
  { r : V → ℕ // G.IsArithRStructure r }

/-- The `d`-vector determined by a weight vector `r : V → ℕ` on `G`, mapping each vertex `v` to
`(∑ w ∈ G.neighborFinset v, r w) / r v`. -/
def arithDOfR [Fintype V] [DecidableRel G.Adj] (r : V → ℕ) (v : V) : ℕ :=
  (∑ w ∈ G.neighborFinset v, r w) / r v

/-- The vertex degree vector `v ↦ G.degree v`, forming the `d`-vector of the Laplacian
arithmetical structure. -/
def laplacianArithD [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ := G.degree v

/-- The all-ones vector `v ↦ 1`, forming the `r`-vector of the Laplacian arithmetical structure. -/
def laplacianArithR (V : Type*) : V → ℕ := fun _ ↦ 1

/-- The number of vertices `v` at which `r v = 1`. -/
def arithUnitCount [Fintype V] (r : V → ℕ) : ℕ := (Finset.univ.filter fun v ↦ r v = 1).card

theorem isArithStructure_def [Fintype V] [DecidableRel G.Adj] (d r : V → ℕ) :
    G.IsArithStructure d r ↔
      (∀ v, 0 < d v) ∧ (∀ v, 0 < r v) ∧ (Finset.univ.gcd r = 1) ∧
        ∀ v, d v * r v = ∑ w ∈ G.neighborFinset v, r w := Iff.rfl

theorem isArithStructure_iff [Fintype V] [DecidableRel G.Adj] (d r : V → ℕ) :
    G.IsArithStructure d r ↔
      (∀ v, 0 < d v) ∧ (∀ v, 0 < r v) ∧ (Finset.univ.gcd r = 1) ∧
        ∀ v, d v * r v = ∑ w ∈ G.neighborFinset v, r w := Iff.rfl

theorem isArithRStructure_def [Fintype V] [DecidableRel G.Adj] (r : V → ℕ) :
    G.IsArithRStructure r ↔
      (∀ v, 0 < r v) ∧ (Finset.univ.gcd r = 1) ∧
        ∀ v, 0 < ∑ w ∈ G.neighborFinset v, r w ∧ r v ∣ ∑ w ∈ G.neighborFinset v, r w := Iff.rfl

theorem isArithRStructure_iff [Fintype V] [DecidableRel G.Adj] (r : V → ℕ) :
    G.IsArithRStructure r ↔
      (∀ v, 0 < r v) ∧ (Finset.univ.gcd r = 1) ∧
        ∀ v, 0 < ∑ w ∈ G.neighborFinset v, r w ∧ r v ∣ ∑ w ∈ G.neighborFinset v, r w := Iff.rfl

theorem arithDOfR_def [Fintype V] [DecidableRel G.Adj] (r : V → ℕ) :
    G.arithDOfR r = fun v ↦ (∑ w ∈ G.neighborFinset v, r w) / r v := rfl

@[simp, grind =]
theorem arithDOfR_apply [Fintype V] [DecidableRel G.Adj] (r : V → ℕ) (v : V) :
    G.arithDOfR r v = (∑ w ∈ G.neighborFinset v, r w) / r v := rfl

theorem laplacianArithD_def [Fintype V] [DecidableRel G.Adj] :
    G.laplacianArithD = fun v ↦ G.degree v := rfl

@[simp, grind =]
theorem laplacianArithD_apply [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.laplacianArithD v = G.degree v := rfl

theorem laplacianArithR_def (V : Type*) : laplacianArithR V = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem laplacianArithR_apply (V : Type*) (v : V) : laplacianArithR V v = 1 := rfl

theorem arithUnitCount_def [Fintype V] (r : V → ℕ) :
    arithUnitCount r = (Finset.univ.filter fun v ↦ r v = 1).card := rfl

@[simp, grind =]
theorem arithUnitCount_laplacianArithR [Fintype V] :
    arithUnitCount (laplacianArithR V) = Fintype.card V := by simp [arithUnitCount_def]

end ArithStructureDefs

section ArithStructureAPI

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem IsArithStructure.d_pos {d r : V → ℕ} (h : G.IsArithStructure d r) (v : V) : 0 < d v :=
  h.1 v

theorem IsArithStructure.r_pos {d r : V → ℕ} (h : G.IsArithStructure d r) (v : V) : 0 < r v :=
  h.2.1 v

theorem IsArithStructure.gcd_eq_one {d r : V → ℕ} (h : G.IsArithStructure d r) :
    Finset.univ.gcd r = 1 := h.2.2.1

theorem IsArithStructure.d_mul_r_eq {d r : V → ℕ} (h : G.IsArithStructure d r) (v : V) :
    d v * r v = ∑ w ∈ G.neighborFinset v, r w := h.2.2.2 v

theorem IsArithStructure.neighbor_sum_pos {d r : V → ℕ} (h : G.IsArithStructure d r) (v : V) :
    0 < ∑ w ∈ G.neighborFinset v, r w := by
  rw [← h.d_mul_r_eq v]; exact Nat.mul_pos (h.d_pos v) (h.r_pos v)

theorem IsArithStructure.degree_pos {d r : V → ℕ} (h : G.IsArithStructure d r) (v : V) :
    0 < G.degree v := by
  by_contra hdeg
  have hempty : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hdeg)
  have hpos := h.neighbor_sum_pos v; simp [hempty] at hpos

theorem IsArithStructure.arithDOfR_eq {d r : V → ℕ} (h : G.IsArithStructure d r) :
    G.arithDOfR r = d := by
  funext v; rw [arithDOfR_apply, ← h.d_mul_r_eq v, Nat.mul_div_cancel _ (h.r_pos v)]

theorem IsArithStructure.isArithRStructure {d r : V → ℕ} (h : G.IsArithStructure d r) :
    G.IsArithRStructure r :=
  ⟨h.r_pos, h.gcd_eq_one, fun v ↦
    ⟨h.neighbor_sum_pos v, ⟨d v, by rw [← h.d_mul_r_eq v, mul_comm]⟩⟩⟩

theorem IsArithRStructure.r_pos {r : V → ℕ} (h : G.IsArithRStructure r) (v : V) : 0 < r v :=
  h.1 v

theorem IsArithRStructure.gcd_eq_one {r : V → ℕ} (h : G.IsArithRStructure r) :
    Finset.univ.gcd r = 1 := h.2.1

theorem IsArithRStructure.neighbor_sum_pos {r : V → ℕ} (h : G.IsArithRStructure r) (v : V) :
    0 < ∑ w ∈ G.neighborFinset v, r w := (h.2.2 v).1

theorem IsArithRStructure.dvd_neighbor_sum {r : V → ℕ} (h : G.IsArithRStructure r) (v : V) :
    r v ∣ ∑ w ∈ G.neighborFinset v, r w := (h.2.2 v).2

/-- Every arithmetical `r`-structure canonically determines an arithmetical structure
`(G.arithDOfR r, r)`. -/
theorem IsArithRStructure.isArithStructure_arithDOfR {r : V → ℕ} (h : G.IsArithRStructure r) :
    G.IsArithStructure (G.arithDOfR r) r := by
  refine ⟨fun v ↦ ?_, h.r_pos, h.gcd_eq_one, fun v ↦ ?_⟩
  · have hmul : G.arithDOfR r v * r v = ∑ w ∈ G.neighborFinset v, r w := by
      rw [arithDOfR_apply, Nat.div_mul_cancel (h.dvd_neighbor_sum v)]
    exact Nat.pos_of_mul_pos_right (hmul ▸ h.neighbor_sum_pos v)
  · rw [arithDOfR_apply, Nat.div_mul_cancel (h.dvd_neighbor_sum v)]

/-- Characterization of arithmetical structures in terms of the kernel of the integral
generalized Laplacian matrix `G.genLapMatrix ℤ d`. -/
theorem isArithStructure_iff_genLapMatrix_mulVec_eq_zero [DecidableEq V] (d r : V → ℕ) :
    G.IsArithStructure d r ↔
      (∀ v, 0 < d v) ∧ (∀ v, 0 < r v) ∧ (Finset.univ.gcd r = 1) ∧
        G.genLapMatrix ℤ (fun v ↦ (d v : ℤ)) *ᵥ (fun v ↦ (r v : ℤ)) = 0 := by
  simp only [SimpleGraph.isArithStructure_iff, funext_iff, genLapMatrix_mulVec_apply,
    Pi.zero_apply, sub_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun v ↦ ?_
  rw [← Nat.cast_mul, ← Nat.cast_sum, Nat.cast_inj]

variable (G) in
/-- The canonical bijection between arithmetical structures `(d, r)` and arithmetical
`r`-structures on `G`. -/
def arithStructureEquivRStructure : G.ArithStructure ≃ G.ArithRStructure where
  toFun p := ⟨p.1.2, p.2.isArithRStructure⟩
  invFun r := ⟨(G.arithDOfR r.1, r.1), r.2.isArithStructure_arithDOfR⟩
  left_inv p := Subtype.ext (Prod.ext p.2.arithDOfR_eq rfl)
  right_inv _ := rfl

@[simp, grind =]
theorem arithStructureEquivRStructure_apply (p : G.ArithStructure) :
    (G.arithStructureEquivRStructure p).1 = p.1.2 := rfl

@[simp, grind =]
theorem arithStructureEquivRStructure_symm_apply (r : G.ArithRStructure) :
    (G.arithStructureEquivRStructure.symm r).1 = (G.arithDOfR r.1, r.1) := rfl

/-- On any finite nonempty graph with no isolated vertices, the degree vector and all-ones vector
form the Laplacian arithmetical structure. -/
theorem isArithStructure_laplacian [Nonempty V] (hdeg : ∀ v, 0 < G.degree v) :
    G.IsArithStructure G.laplacianArithD (laplacianArithR V) :=
  ⟨hdeg, fun _ ↦ Nat.one_pos,
    Nat.dvd_one.mp (Finset.gcd_dvd (Finset.mem_univ (Classical.arbitrary V))),
    fun v ↦ by simp [laplacianArithD_apply, laplacianArithR_apply]⟩

/-- Graph isomorphisms preserve and reflect arithmetical structures via precomposition. -/
theorem Iso.isArithStructure_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) (d r : W → ℕ) :
    G.IsArithStructure (d ∘ e) (r ∘ e) ↔ H.IsArithStructure d r := by
  have hgcd : Finset.univ.gcd (r ∘ e) = Finset.univ.gcd r := by
    classical
    have huniv : Finset.univ.image e = (Finset.univ : Finset W) := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨e.symm w, e.apply_symm_apply w⟩
    rw [← huniv, Finset.gcd_image]
  have hsum : ∀ v : V, ∑ w ∈ G.neighborFinset v, r (e w) =
      ∑ u ∈ H.neighborFinset (e v), r u := fun v ↦ by
    refine Finset.sum_nbij e ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
    · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact e.map_rel_iff.mpr hw
    · intro u hu; rw [Finset.mem_coe, mem_neighborFinset] at hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      rwa [Finset.mem_coe, mem_neighborFinset, ← e.map_rel_iff, e.apply_symm_apply]
  simp only [SimpleGraph.isArithStructure_iff, Function.comp_apply, hgcd]
  refine ⟨fun ⟨hd, hr, hg, heq⟩ ↦ ⟨fun u ↦ by simpa using hd (e.symm u),
    fun u ↦ by simpa using hr (e.symm u), hg, fun u ↦ ?_⟩,
    fun ⟨hd, hr, hg, heq⟩ ↦ ⟨fun v ↦ hd (e v), fun v ↦ hr (e v), hg, fun v ↦ ?_⟩⟩
  · have h := heq (e.symm u); rwa [hsum (e.symm u), e.apply_symm_apply] at h
  · rw [hsum v]; exact heq (e v)

/-- A graph isomorphism `e : G ≃g H` induces a canonical bijection between `G.ArithStructure` and
`H.ArithStructure`. -/
def Iso.arithStructureEquiv {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : G.ArithStructure ≃ H.ArithStructure where
  toFun p := ⟨(p.1.1 ∘ e.symm, p.1.2 ∘ e.symm), (e.symm.isArithStructure_iff p.1.1 p.1.2).mpr p.2⟩
  invFun q := ⟨(q.1.1 ∘ e, q.1.2 ∘ e), (e.isArithStructure_iff q.1.1 q.1.2).mpr q.2⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun v ↦ by simp) (funext fun v ↦ by simp))
  right_inv q := Subtype.ext (Prod.ext (funext fun w ↦ by simp) (funext fun w ↦ by simp))

@[simp, grind =]
theorem Iso.arithStructureEquiv_apply {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) (p : G.ArithStructure) :
    (e.arithStructureEquiv p).1 = (p.1.1 ∘ e.symm, p.1.2 ∘ e.symm) := rfl

@[simp, grind =]
theorem Iso.arithStructureEquiv_symm_apply {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) (q : H.ArithStructure) :
    (e.arithStructureEquiv.symm q).1 = (q.1.1 ∘ e, q.1.2 ∘ e) := rfl

end ArithStructureAPI

/-! ### Fundamental Identities, Incomparability, and Uniqueness -/

section FundamentalIdentities

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Bilinear symmetry identity for any two arithmetical structures `(d₁, r₁)` and `(d₂, r₂)` on
the same finite simple graph `G`. -/
theorem IsArithStructure.sum_d_mul_r_mul_r_eq {d₁ r₁ d₂ r₂ : V → ℕ}
    (h₁ : G.IsArithStructure d₁ r₁) (h₂ : G.IsArithStructure d₂ r₂) :
    ∑ v : V, d₁ v * r₁ v * r₂ v = ∑ v : V, d₂ v * r₁ v * r₂ v := by
  have hnb : ∀ v : V, G.neighborFinset v = Finset.univ.filter (G.Adj v) := fun v ↦ by
    ext w; simp [mem_neighborFinset]
  have lhs_eq : ∑ v : V, d₁ v * r₁ v * r₂ v =
      ∑ v : V, ∑ w : V, if G.Adj v w then r₁ w * r₂ v else 0 :=
    Finset.sum_congr rfl fun v _ ↦ by rw [h₁.d_mul_r_eq v, Finset.sum_mul, hnb v, Finset.sum_filter]
  have rhs_eq : ∑ v : V, d₂ v * r₁ v * r₂ v =
      ∑ w : V, ∑ v : V, if G.Adj w v then r₁ w * r₂ v else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by
      have hmul : d₂ w * r₁ w * r₂ w = r₁ w * (d₂ w * r₂ w) := by ring
      rw [hmul, h₂.d_mul_r_eq w, Finset.mul_sum, hnb w, Finset.sum_filter]
  rw [lhs_eq, rhs_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [G.adj_comm]

/-- Integral difference form of the bilinear symmetry identity for two arithmetical structures
`(d₁, r₁)` and `(d₂, r₂)`. -/
theorem IsArithStructure.sum_sub_d_mul_r_mul_r_eq_zero {d₁ r₁ d₂ r₂ : V → ℕ}
    (h₁ : G.IsArithStructure d₁ r₁) (h₂ : G.IsArithStructure d₂ r₂) :
    ∑ v : V, ((d₁ v : ℤ) - d₂ v) * r₁ v * r₂ v = 0 := by
  have hnat := congrArg (Nat.cast (R := ℤ)) (h₁.sum_d_mul_r_mul_r_eq h₂)
  push_cast at hnat
  calc
    ∑ v : V, ((d₁ v : ℤ) - d₂ v) * r₁ v * r₂ v
        = ∑ v : V, ((d₁ v : ℤ) * r₁ v * r₂ v - (d₂ v : ℤ) * r₁ v * r₂ v) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ v : V, (d₁ v : ℤ) * r₁ v * r₂ v) - ∑ v : V, (d₂ v : ℤ) * r₁ v * r₂ v :=
          Finset.sum_sub_distrib _ _
    _ = 0 := sub_eq_zero.mpr hnat

/-- Incomparability of `d`-vectors: if `(d₁, r₁)` and `(d₂, r₂)` are arithmetical structures on `G`
satisfying `d₁ v ≤ d₂ v` for all `v`, then `d₁ = d₂`. -/
theorem IsArithStructure.eq_of_le {d₁ r₁ d₂ r₂ : V → ℕ}
    (h₁ : G.IsArithStructure d₁ r₁) (h₂ : G.IsArithStructure d₂ r₂)
    (hle : ∀ v, d₁ v ≤ d₂ v) : d₁ = d₂ := by
  have hterm : ∀ v ∈ (Finset.univ : Finset V), d₁ v * r₁ v * r₂ v ≤ d₂ v * r₁ v * r₂ v :=
    fun v _ ↦ Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hle v))
  have heq := (Finset.sum_eq_sum_iff_of_le hterm).mp (h₁.sum_d_mul_r_mul_r_eq h₂)
  funext v
  exact Nat.eq_of_mul_eq_mul_right (h₁.r_pos v)
    (Nat.eq_of_mul_eq_mul_right (h₂.r_pos v) (heq v (Finset.mem_univ v)))

/-- Existence of a vertex minimizing `f v / g v` over a nonempty finset via cross-multiplication. -/
private lemma exists_min_ratio {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℕ} (hg : ∀ a, 0 < g a) : ∃ v₀ ∈ s, ∀ w ∈ s, f v₀ * g w ≤ f w * g v₀ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun w hw ↦ by rw [mem_singleton.mp hw]⟩
  | cons a t _ _ ih =>
    obtain ⟨m, hm, hmin⟩ := ih
    rcases le_total (f a * g m) (f m * g a) with h | h
    · refine ⟨a, Finset.mem_cons_self a t, fun w hw ↦ ?_⟩
      rcases Finset.mem_cons.mp hw with rfl | hwt
      · exact le_rfl
      · refine Nat.le_of_mul_le_mul_right (c := g m) ?_ (hg m)
        calc
          f a * g w * g m = f a * g m * g w := by ring
          _ ≤ f m * g a * g w := Nat.mul_le_mul_right (g w) h
          _ = f m * g w * g a := by ring
          _ ≤ f w * g m * g a := Nat.mul_le_mul_right (g a) (hmin w hwt)
          _ = f w * g a * g m := by ring
    · refine ⟨m, Finset.mem_cons_of_mem hm, fun w hw ↦ ?_⟩
      rcases Finset.mem_cons.mp hw with rfl | hwt <;> [exact h; exact hmin w hwt]

/-- On a connected finite simple graph, the `d`-vector of an arithmetical structure uniquely
determines the `r`-vector. -/
theorem Connected.eq_of_isArithStructure_same_d (hG : G.Connected) {d r₁ r₂ : V → ℕ}
    (h₁ : G.IsArithStructure d r₁) (h₂ : G.IsArithStructure d r₂) : r₁ = r₂ := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀, _, hmin⟩ := exists_min_ratio (Finset.univ_nonempty (α := V)) h₂.r_pos
  have hstep : ∀ u v : V, G.Adj u v → r₁ v₀ * r₂ u = r₁ u * r₂ v₀ →
      r₁ v₀ * r₂ v = r₁ v * r₂ v₀ := fun u v huv hu ↦ by
    have hsum : ∑ w ∈ G.neighborFinset u, r₁ v₀ * r₂ w =
        ∑ w ∈ G.neighborFinset u, r₁ w * r₂ v₀ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← h₂.d_mul_r_eq u, ← h₁.d_mul_r_eq u]
      calc
        r₁ v₀ * (d u * r₂ u) = d u * (r₁ v₀ * r₂ u) := by ring
        _ = d u * (r₁ u * r₂ v₀) := by rw [hu]
        _ = d u * r₁ u * r₂ v₀ := by ring
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hmin w (Finset.mem_univ w))).mp hsum v
      ((mem_neighborFinset G u v).mpr huv)
  have hwalk : ∀ {u v : V}, G.Walk u v → r₁ v₀ * r₂ u = r₁ u * r₂ v₀ →
      r₁ v₀ * r₂ v = r₁ v * r₂ v₀ := by
    intro u v p; induction p with
    | nil => exact id
    | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hstep x y hxy hx)
  have hall : ∀ u : V, r₁ v₀ * r₂ u = r₁ u * r₂ v₀ := fun u ↦ by
    obtain ⟨p⟩ := hG.preconnected v₀ u; exact hwalk p rfl
  have hgcd : r₁ v₀ = r₂ v₀ := by
    have h1 : (Finset.univ.gcd fun u ↦ r₁ v₀ * r₂ u) = Finset.univ.gcd fun u ↦ r₂ v₀ * r₁ u :=
      Finset.gcd_congr rfl fun u _ ↦ by rw [hall u, mul_comm]
    rw [Finset.gcd_mul_left, Finset.gcd_mul_left, h₂.gcd_eq_one, h₁.gcd_eq_one] at h1
    simpa using h1
  funext u; have hu := hall u; rw [hgcd, mul_comm (r₁ u)] at hu
  exact (Nat.eq_of_mul_eq_mul_left (h₂.r_pos v₀) hu).symm

/-- Lorenzini's finiteness theorem: every connected finite simple graph admits only finitely many
arithmetical structures. -/
theorem Connected.finite_arithStructure (hG : G.Connected) : Finite G.ArithStructure := by
  have hanti : IsAntichain (· ≤ ·) (Set.range fun p : G.ArithStructure ↦ p.1.1) := by
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne hle
    exact hne (p₁.2.eq_of_le p₂.2 hle)
  have hfin : (Set.range fun p : G.ArithStructure ↦ p.1.1).Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain hanti
  have : Finite (Set.range fun p : G.ArithStructure ↦ p.1.1) := hfin.to_subtype
  refine Finite.of_injective
    (fun p : G.ArithStructure ↦ (⟨p.1.1, p, rfl⟩ : Set.range fun q : G.ArithStructure ↦ q.1.1))
    fun p₁ p₂ h ↦ ?_
  have hd : p₁.1.1 = p₂.1.1 := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext hd (hG.eq_of_isArithStructure_same_d p₁.2 (hd ▸ p₂.2)))

/-- Every connected finite simple graph admits only finitely many arithmetical `r`-structures. -/
theorem Connected.finite_arithRStructure (hG : G.Connected) : Finite G.ArithRStructure := by
  have := hG.finite_arithStructure
  exact Finite.of_equiv G.ArithStructure G.arithStructureEquivRStructure

/-- Noncomputable `Fintype` structure on `G.ArithStructure` for a connected finite simple graph. -/
@[instance_reducible]
noncomputable def Connected.fintypeArithStructure (hG : G.Connected) :
    Fintype G.ArithStructure :=
  have := hG.finite_arithStructure
  Fintype.ofFinite G.ArithStructure

/-- Noncomputable `Fintype` structure on `G.ArithRStructure` for a connected finite simple graph. -/
@[instance_reducible]
noncomputable def Connected.fintypeArithRStructure (hG : G.Connected) :
    Fintype G.ArithRStructure :=
  have := hG.finite_arithRStructure
  Fintype.ofFinite G.ArithRStructure

/-- On a connected nontrivial finite simple graph, every vertex has positive degree. -/
private lemma connected_degree_pos (hG : G.Connected) [Nontrivial V] (v : V) : 0 < G.degree v := by
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hvu _ => exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hvu⟩

/-- Any non-Laplacian arithmetical structure on a connected nontrivial finite simple graph has a
vertex with `d v < G.degree v` and a vertex with `G.degree w < d w`. -/
theorem IsArithStructure.exists_lt_and_gt_degree_of_ne (hG : G.Connected) [Nontrivial V]
    {d r : V → ℕ} (h : G.IsArithStructure d r) (hr : r ≠ laplacianArithR V) :
    (∃ v, d v < G.degree v) ∧ (∃ w, G.degree w < d w) := by
  have hlap := isArithStructure_laplacian (connected_degree_pos hG)
  refine ⟨by by_contra hno; push Not at hno
             exact hr (hG.eq_of_isArithStructure_same_d h (hlap.eq_of_le h hno ▸ hlap)),
    by by_contra hno; push Not at hno
       exact hr (hG.eq_of_isArithStructure_same_d h (h.eq_of_le hlap hno ▸ hlap))⟩

/-- If `u` and `v` are adjacent in `G` and at least one of them has degree `> 1`, then `d u = 1`
forces `1 < d v`. -/
theorem IsArithStructure.one_lt_d_of_adj_of_d_eq_one {d r : V → ℕ}
    (h : G.IsArithStructure d r) {u v : V} (huv : G.Adj u v) (hdu : d u = 1)
    (hdeg : 1 < G.degree u ∨ 1 < G.degree v) : 1 < d v := by
  classical
  by_contra hdv
  have hdv1 : d v = 1 := by have := h.d_pos v; omega
  have hu_eq : r u = r v + ∑ w ∈ (G.neighborFinset u).erase v, r w := by
    have := h.d_mul_r_eq u
    rwa [hdu, one_mul, ← Finset.add_sum_erase _ _ ((mem_neighborFinset G u v).mpr huv)] at this
  have hv_eq : r v = r u + ∑ w ∈ (G.neighborFinset v).erase u, r w := by
    have := h.d_mul_r_eq v
    rwa [hdv1, one_mul,
      ← Finset.add_sum_erase _ _ ((mem_neighborFinset G v u).mpr huv.symm)] at this
  have hdeg_one : ∀ {a b : V}, G.Adj a b → ∑ w ∈ (G.neighborFinset a).erase b, r w = 0 →
      G.degree a = 1 := fun {a b} hab hsum ↦ by
    have hemp : (G.neighborFinset a).erase b = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun w hw ↦ by
        have := h.r_pos w
        have := Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) hw; omega
    have hc := Finset.card_erase_add_one ((mem_neighborFinset G a b).mpr hab)
    rwa [hemp, Finset.card_empty, zero_add, eq_comm] at hc
  have := hdeg_one huv (by omega); have := hdeg_one huv.symm (by omega); omega

/-- On a connected graph with at least `3` vertices, no two adjacent vertices can both have
`d = 1`. -/
theorem IsArithStructure.one_lt_d_of_adj_of_d_eq_one_of_connected (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {d r : V → ℕ} (h : G.IsArithStructure d r)
    {u v : V} (huv : G.Adj u v) (hdu : d u = 1) : 1 < d v := by
  classical
  have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun x _ ↦ by
      by_cases hxu : x = u; · simp [hxu]
      · simp [hno x hxu]
    have : Fintype.card V ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two; omega
  obtain ⟨w, hwu, hwv⟩ := hex
  obtain ⟨p⟩ := hG.preconnected u w
  have hex_edge : ∀ {x z : V} (q : G.Walk x z), (x = u ∨ x = v) → z ≠ u → z ≠ v →
      ∃ y : V, y ≠ u ∧ y ≠ v ∧ (G.Adj u y ∨ G.Adj v y) := by
    intro x z q; induction q with
    | nil => rintro (rfl | rfl) hzu hzv <;> [exact absurd rfl hzu; exact absurd rfl hzv]
    | @cons a b c hab _ ih =>
      intro ha hcu hcv
      by_cases hb : b = u ∨ b = v
      · exact ih hb hcu hcv
      · push Not at hb
        exact ⟨b, hb.1, hb.2, ha.elim (fun h ↦ Or.inl (h ▸ hab)) (fun h ↦ Or.inr (h ▸ hab))⟩
  obtain ⟨y, hyu, hyv, hadj⟩ := hex_edge p (Or.inl rfl) hwu hwv
  have hgt : ∀ (a b c : V), b ≠ c → G.Adj a b → G.Adj a c → 1 < G.degree a :=
    fun a b c hbc hab hac ↦ by
      have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (mem_neighborFinset G a z).mpr hab
        · rw [Finset.mem_singleton.mp hz']; exact (mem_neighborFinset G a c).mpr hac
      have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hbc] at hle
  exact h.one_lt_d_of_adj_of_d_eq_one huv hdu
    (hadj.elim (fun huy ↦ Or.inl (hgt u v y hyv.symm huv huy))
      (fun hvy ↦ Or.inr (hgt v u y hyu.symm huv.symm hvy)))

end FundamentalIdentities

/-! ### Corrales–Valencia Clique-Star Transformation -/

section CliqueStar

variable {V : Type*}

/-- The Corrales–Valencia clique-star transformation `cs(G, C)` of a simple graph `G` at a finite
vertex subset `C`: deletes all edges with both endpoints in `C` and adjoins a new vertex
`Sum.inr ()` adjacent precisely to the vertices of `C`. -/
def cliqueStar (G : SimpleGraph V) (C : Finset V) : SimpleGraph (V ⊕ Unit) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C)
    | Sum.inl u, Sum.inr () => u ∈ C
    | Sum.inr (), Sum.inl v => v ∈ C
    | Sum.inr (), Sum.inr () => False
  symm := ⟨fun x y ↦ by
    cases x <;> cases y
    · rintro ⟨h, hnot⟩; exact ⟨h.symm, fun ⟨hv, hu⟩ ↦ hnot ⟨hu, hv⟩⟩
    · exact id
    · exact id
    · exact False.elim⟩
  loopless := ⟨fun x ↦ by
    cases x
    · rintro ⟨h, _⟩; exact G.loopless.irrefl _ h
    · exact id⟩

theorem cliqueStar_def (G : SimpleGraph V) (C : Finset V) (x y : V ⊕ Unit) :
    (G.cliqueStar C).Adj x y ↔
      match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C)
      | Sum.inl u, Sum.inr () => u ∈ C
      | Sum.inr (), Sum.inl v => v ∈ C
      | Sum.inr (), Sum.inr () => False := Iff.rfl

/-- Decidability of adjacency on `G.cliqueStar C`. -/
instance instDecidableRelCliqueStarAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (C : Finset V) : DecidableRel (G.cliqueStar C).Adj
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable (_ ∧ ¬ (_ ∧ _)))
  | Sum.inl _, Sum.inr () => inferInstanceAs (Decidable (_ ∈ C))
  | Sum.inr (), Sum.inl _ => inferInstanceAs (Decidable (_ ∈ C))
  | Sum.inr (), Sum.inr () => inferInstanceAs (Decidable False)

@[simp, grind =]
theorem cliqueStar_adj_inl_inl (G : SimpleGraph V) (C : Finset V) (u v : V) :
    (G.cliqueStar C).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C) := Iff.rfl

@[simp, grind =]
theorem cliqueStar_adj_inl_inr (G : SimpleGraph V) (C : Finset V) (u : V) :
    (G.cliqueStar C).Adj (Sum.inl u) (Sum.inr ()) ↔ u ∈ C := Iff.rfl

@[simp, grind =]
theorem cliqueStar_adj_inr_inl (G : SimpleGraph V) (C : Finset V) (v : V) :
    (G.cliqueStar C).Adj (Sum.inr ()) (Sum.inl v) ↔ v ∈ C := Iff.rfl

/-- The new star vertex in `G.cliqueStar C` is not adjacent to itself. -/
theorem cliqueStar_adj_inr_inr (G : SimpleGraph V) (C : Finset V) :
    ¬ (G.cliqueStar C).Adj (Sum.inr ()) (Sum.inr ()) := id

/-- The clique-star transformation increases the number of vertices by `1`. -/
theorem card_cliqueStar [Fintype V] : Fintype.card (V ⊕ Unit) = Fintype.card V + 1 := by simp

/-- The `d`-vector on `G.cliqueStar C` induced by `d : V → ℕ`: increments `d u` by `1` for
`u ∈ C`, preserves `d u` for `u ∉ C`, and sets `1` at the new star vertex `Sum.inr ()`. -/
def cliqueStarD [DecidableEq V] (C : Finset V) (d : V → ℕ) : V ⊕ Unit → ℕ
  | Sum.inl u => if u ∈ C then d u + 1 else d u
  | Sum.inr () => 1

/-- The `r`-vector on `G.cliqueStar C` induced by `r : V → ℕ`: preserves `r` on original vertices
and assigns `∑ w ∈ C, r w` to the new star vertex `Sum.inr ()`. -/
def cliqueStarR (C : Finset V) (r : V → ℕ) : V ⊕ Unit → ℕ
  | Sum.inl u => r u
  | Sum.inr () => ∑ w ∈ C, r w

theorem cliqueStarD_def [DecidableEq V] (C : Finset V) (d : V → ℕ) (x : V ⊕ Unit) :
    cliqueStarD C d x =
      match x with
      | Sum.inl u => if u ∈ C then d u + 1 else d u
      | Sum.inr () => 1 := rfl

theorem cliqueStarR_def (C : Finset V) (r : V → ℕ) (x : V ⊕ Unit) :
    cliqueStarR C r x =
      match x with
      | Sum.inl u => r u
      | Sum.inr () => ∑ w ∈ C, r w := rfl

@[simp, grind =]
theorem cliqueStarD_inl [DecidableEq V] (C : Finset V) (d : V → ℕ) (u : V) :
    cliqueStarD C d (Sum.inl u) = if u ∈ C then d u + 1 else d u := rfl

@[simp, grind =]
theorem cliqueStarD_inr [DecidableEq V] (C : Finset V) (d : V → ℕ) :
    cliqueStarD C d (Sum.inr ()) = 1 := rfl

@[simp, grind =]
theorem cliqueStarR_inl (C : Finset V) (r : V → ℕ) (u : V) :
    cliqueStarR C r (Sum.inl u) = r u := rfl

@[simp, grind =]
theorem cliqueStarR_inr (C : Finset V) (r : V → ℕ) :
    cliqueStarR C r (Sum.inr ()) = ∑ w ∈ C, r w := rfl

/-- Neighbor sum in `G.cliqueStar C` at the new star vertex `Sum.inr ()`. -/
private lemma cliqueStar_sum_inr (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) (f : V ⊕ Unit → ℕ) :
    ∑ y ∈ (G.cliqueStar C).neighborFinset (Sum.inr ()), f y = ∑ w ∈ C, f (Sum.inl w) := by
  symm; refine Finset.sum_nbij Sum.inl (fun w hw ↦ (mem_neighborFinset _ _ _).mpr hw)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_coe, mem_neighborFinset] at hy
  cases y with | inl w => exact ⟨w, hy, rfl⟩ | inr a => cases a; exact False.elim hy

/-- Neighbor sum in `G.cliqueStar C` at `Sum.inl u` for `u ∉ C`. -/
private lemma cliqueStar_sum_inl_of_notMem (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) {u : V} (hu : u ∉ C) (f : V ⊕ Unit → ℕ) :
    ∑ y ∈ (G.cliqueStar C).neighborFinset (Sum.inl u), f y =
      ∑ w ∈ G.neighborFinset u, f (Sum.inl w) := by
  symm; refine Finset.sum_nbij Sum.inl
    (fun w hw ↦ by rw [mem_neighborFinset] at hw ⊢; exact ⟨hw, fun h ↦ hu h.1⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_coe, mem_neighborFinset] at hy
  cases y with
  | inl w => exact ⟨w, (mem_neighborFinset G u w).mpr hy.1, rfl⟩
  | inr a => cases a; exact absurd hy hu

/-- Neighbor sum in `G.cliqueStar C` at `Sum.inl u` for `u ∈ C` when `C` is a clique. -/
private lemma cliqueStar_sum_inl_of_mem (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) (hC : G.IsClique (C : Set V)) {u : V} (hu : u ∈ C)
    (f : V ⊕ Unit → ℕ) (hf : f (Sum.inr ()) = ∑ w ∈ C, f (Sum.inl w)) :
    ∑ y ∈ (G.cliqueStar C).neighborFinset (Sum.inl u), f y =
      f (Sum.inl u) + ∑ w ∈ G.neighborFinset u, f (Sum.inl w) := by
  rw [← Finset.add_sum_erase _ _ ((mem_neighborFinset _ _ _).mpr hu :
    Sum.inr () ∈ (G.cliqueStar C).neighborFinset (Sum.inl u)), hf]
  have herase : ∑ y ∈ ((G.cliqueStar C).neighborFinset (Sum.inl u)).erase (Sum.inr ()), f y =
      ∑ w ∈ G.neighborFinset u \ C, f (Sum.inl w) := by
    symm; refine Finset.sum_nbij Sum.inl (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Sum.inl.inj h)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sdiff, mem_neighborFinset] at hw
      rw [Finset.mem_erase, mem_neighborFinset]
      exact ⟨Sum.inl_ne_inr, hw.1, fun h ↦ hw.2 h.2⟩
    · rw [Finset.mem_coe, Finset.mem_erase, mem_neighborFinset] at hy
      cases y with
      | inl w =>
        exact ⟨w, by rw [Finset.mem_coe, Finset.mem_sdiff, mem_neighborFinset]
                     exact ⟨hy.2.1, fun hwC ↦ hy.2.2 ⟨hu, hwC⟩⟩, rfl⟩
      | inr a => cases a; exact absurd rfl hy.1
  have hsub : C.erase u ⊆ G.neighborFinset u := fun w hw ↦ by
    rw [Finset.mem_erase] at hw; exact (mem_neighborFinset G u w).mpr (hC hu hw.2 hw.1.symm)
  have hsdiff : G.neighborFinset u \ C = G.neighborFinset u \ C.erase u := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun hwC ↦ h2 ⟨(G.ne_of_adj h1).symm, hwC⟩⟩⟩
  rw [herase, ← Finset.add_sum_erase _ _ hu, hsdiff, add_assoc,
    add_comm (∑ x ∈ C.erase u, f (Sum.inl x)), Finset.sum_sdiff hsub]

/-- Forward direction of the Corrales–Valencia clique-star theorem: every arithmetical structure
`(d, r)` on `G` extends to an arithmetical structure `(cliqueStarD C d, cliqueStarR C r)` on
`G.cliqueStar C` for every nonempty clique `C`. -/
theorem IsArithStructure.cliqueStar {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d r : V → ℕ} (h : G.IsArithStructure d r)
    (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V)) :
    (G.cliqueStar C).IsArithStructure (cliqueStarD C d) (cliqueStarR C r) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, fun x ↦ ?_⟩
  · cases x with
    | inl u => simp only [cliqueStarD_inl]; split_ifs <;> [exact Nat.succ_pos _; exact h.d_pos u]
    | inr a => cases a; exact Nat.one_pos
  · cases x with
    | inl u => exact h.r_pos u
    | inr a => cases a; exact Finset.sum_pos (fun v _ ↦ h.r_pos v) hCne
  · exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Finset.dvd_gcd fun u _ ↦
      Finset.gcd_dvd (f := cliqueStarR C r) (Finset.mem_univ (Sum.inl u)))
  · cases x with
    | inl u =>
      by_cases hu : u ∈ C
      · simp only [cliqueStarD_inl, hu, ite_true, cliqueStarR_inl]
        rw [cliqueStar_sum_inl_of_mem G C hC hu _ rfl, add_mul, one_mul, add_comm, h.d_mul_r_eq u]
        rfl
      · simp only [cliqueStarD_inl, hu, ite_false, cliqueStarR_inl]
        rw [cliqueStar_sum_inl_of_notMem G C hu _]; exact h.d_mul_r_eq u
    | inr a => cases a; rw [cliqueStarD_inr, one_mul, cliqueStarR_inr, cliqueStar_sum_inr]; rfl

/-- Corrales–Valencia clique-star characterization: when `C` is a nonempty clique whose vertices
all have positive degree in `G`, the arithmetical structures `(d', r')` on `G.cliqueStar C` with
`d' (Sum.inr ()) = 1` are precisely the images `(cliqueStarD C d, cliqueStarR C r)` of arithmetical
structures `(d, r)` on `G`. -/
theorem isArithStructure_cliqueStar_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V))
    (hdeg : ∀ v ∈ C, 0 < G.degree v) (d' r' : V ⊕ Unit → ℕ) :
    (G.cliqueStar C).IsArithStructure d' r' ∧ d' (Sum.inr ()) = 1 ↔
      ∃ d r, G.IsArithStructure d r ∧ d' = cliqueStarD C d ∧ r' = cliqueStarR C r := by
  refine ⟨fun ⟨h', hd'⟩ ↦ ?_, fun ⟨d, r, h, hd, hr⟩ ↦ hd ▸ hr ▸ ⟨h.cliqueStar C hCne hC, rfl⟩⟩
  let d : V → ℕ := fun u ↦ if u ∈ C then d' (Sum.inl u) - 1 else d' (Sum.inl u)
  let r : V → ℕ := fun u ↦ r' (Sum.inl u)
  have hr_inr : r' (Sum.inr ()) = ∑ w ∈ C, r w := by
    have h := h'.d_mul_r_eq (Sum.inr ()); rwa [hd', one_mul, cliqueStar_sum_inr] at h
  have hd_gt : ∀ u ∈ C, 1 < d' (Sum.inl u) := fun u hu ↦ by
    have heq := h'.d_mul_r_eq (Sum.inl u)
    rw [cliqueStar_sum_inl_of_mem G C hC hu r' hr_inr] at heq
    have hsum_pos : 0 < ∑ z ∈ G.neighborFinset u, r' (Sum.inl z) :=
      Finset.sum_pos (fun z _ ↦ h'.r_pos (Sum.inl z)) (Finset.card_pos.mp (hdeg u hu))
    exact Nat.lt_of_mul_lt_mul_right (by rw [one_mul, heq]; omega)
  refine ⟨d, r, ⟨fun u ↦ ?_, fun u ↦ h'.r_pos (Sum.inl u), ?_, fun u ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [d]; split_ifs with hu <;> [have := hd_gt u hu; exact h'.d_pos (Sum.inl u)]; omega
  · apply Nat.dvd_one.mp; rw [← h'.gcd_eq_one]; refine Finset.dvd_gcd fun x _ ↦ ?_
    cases x with
    | inl u => exact Finset.gcd_dvd (Finset.mem_univ u)
    | inr a => cases a; rw [hr_inr]; exact Finset.dvd_sum fun w _ ↦ Finset.gcd_dvd (mem_univ w)
  · dsimp only [d, r]; split_ifs with hu
    · have heq := h'.d_mul_r_eq (Sum.inl u)
      rw [cliqueStar_sum_inl_of_mem G C hC hu r' hr_inr] at heq
      have := hd_gt u hu; rw [Nat.sub_mul, one_mul]; omega
    · have heq := h'.d_mul_r_eq (Sum.inl u); rwa [cliqueStar_sum_inl_of_notMem G C hu r'] at heq
  · funext x; cases x with
    | inl u =>
      simp only [cliqueStarD_inl, d]; split_ifs with hu <;> [have := hd_gt u hu; rfl]; omega
    | inr a => cases a; exact hd'
  · funext x; cases x with | inl _ => rfl | inr a => cases a; exact hr_inr

/-- Canonical bijection between `G.ArithStructure` and the `d' (Sum.inr ()) = 1` arithmetical
structures on `G.cliqueStar C` for any nonempty clique `C` whose vertices have positive degree. -/
def cliqueStarArithEquiv (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V))
    (hdeg : ∀ v ∈ C, 0 < G.degree v) :
    G.ArithStructure ≃
      { p : (G.cliqueStar C).ArithStructure // p.1.1 (Sum.inr ()) = 1 } where
  toFun p := ⟨⟨(cliqueStarD C p.1.1, cliqueStarR C p.1.2), p.2.cliqueStar C hCne hC⟩, rfl⟩
  invFun q :=
    ⟨(fun u ↦ if u ∈ C then q.1.1.1 (Sum.inl u) - 1 else q.1.1.1 (Sum.inl u),
      fun u ↦ q.1.1.2 (Sum.inl u)), by
      obtain ⟨d, r, h, hd, hr⟩ :=
        (G.isArithStructure_cliqueStar_iff C hCne hC hdeg q.1.1.1 q.1.1.2).mp ⟨q.1.2, q.2⟩
      have hd_eq :
          (fun u ↦ if u ∈ C then q.1.1.1 (Sum.inl u) - 1 else q.1.1.1 (Sum.inl u)) = d := by
        funext u; rw [hd, cliqueStarD_inl]; split_ifs <;> simp
      have hr_eq : (fun u ↦ q.1.1.2 (Sum.inl u)) = r := by funext u; rw [hr, cliqueStarR_inl]
      rwa [hd_eq, hr_eq]⟩
  left_inv p := Subtype.ext <| Prod.ext
    (funext fun u ↦ by simp only [cliqueStarD_inl]; split_ifs <;> simp) rfl
  right_inv q := by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨d, r, _, hd, hr⟩ :=
      (G.isArithStructure_cliqueStar_iff C hCne hC hdeg q.1.1.1 q.1.1.2).mp ⟨q.1.2, q.2⟩
    refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · cases x with
      | inl u => dsimp only; rw [hd, cliqueStarD_inl]; split_ifs with hu <;> simp [hu]
      | inr a => cases a; exact hd.symm ▸ rfl
    · cases x with
      | inl u => dsimp only; rw [hr]; rfl
      | inr a => cases a; dsimp only; rw [hr]; rfl

@[simp, grind =]
theorem cliqueStarArithEquiv_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V))
    (hdeg : ∀ v ∈ C, 0 < G.degree v) (p : G.ArithStructure) :
    (G.cliqueStarArithEquiv C hCne hC hdeg p).1.1 = (cliqueStarD C p.1.1, cliqueStarR C p.1.2) :=
  rfl

@[simp, grind =]
theorem cliqueStarArithEquiv_symm_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V))
    (hdeg : ∀ v ∈ C, 0 < G.degree v)
    (q : { p : (G.cliqueStar C).ArithStructure // p.1.1 (Sum.inr ()) = 1 }) :
    (G.cliqueStarArithEquiv C hCne hC hdeg |>.symm q).1 =
      (fun u ↦ if u ∈ C then q.1.1.1 (Sum.inl u) - 1 else q.1.1.1 (Sum.inl u),
        fun u ↦ q.1.1.2 (Sum.inl u)) := rfl

/-- Pendant-edge specialization (`C = {v}`): every arithmetical structure on `G` extends to
`G.cliqueStar {v}`. -/
theorem IsArithStructure.cliqueStar_singleton {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d r : V → ℕ} (h : G.IsArithStructure d r) (v : V) :
    (G.cliqueStar {v}).IsArithStructure (cliqueStarD {v} d) (cliqueStarR {v} r) :=
  h.cliqueStar {v} (Finset.singleton_nonempty v) (by simp)

/-- Pendant-edge characterization when `0 < G.degree v`. -/
theorem isArithStructure_cliqueStar_singleton_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (hdeg : 0 < G.degree v) (d' r' : V ⊕ Unit → ℕ) :
    (G.cliqueStar {v}).IsArithStructure d' r' ∧ d' (Sum.inr ()) = 1 ↔
      ∃ d r, G.IsArithStructure d r ∧ d' = cliqueStarD {v} d ∧ r' = cliqueStarR {v} r :=
  G.isArithStructure_cliqueStar_iff {v} (Finset.singleton_nonempty v) (by simp)
    (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hdeg) d' r'

/-- Pendant-edge bijection onto the `d' (Sum.inr ()) = 1` arithmetical structures on
`G.cliqueStar {v}` when `0 < G.degree v`. -/
def cliqueStarSingletonArithEquiv (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (hdeg : 0 < G.degree v) :
    G.ArithStructure ≃
      { p : (G.cliqueStar {v}).ArithStructure // p.1.1 (Sum.inr ()) = 1 } :=
  G.cliqueStarArithEquiv {v} (Finset.singleton_nonempty v) (by simp)
    (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hdeg)

/-- An adjacent pair `{u, w}` forms a 2-clique whose endpoints both have positive degree. -/
theorem isClique_pair_and_degree_pos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u w : V} (huw : G.Adj u w) :
    G.IsClique (({u, w} : Finset V) : Set V) ∧ ∀ v ∈ ({u, w} : Finset V), 0 < G.degree v := by
  refine ⟨fun a ha b hb hab ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact huw
    · exact huw.symm
    · exact absurd rfl hab
  · rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset G v w).mpr huw⟩
    · rw [Finset.mem_singleton.mp hv']
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr huw.symm⟩

/-- Edge-subdivision specialization (`C = {u, w}` with `G.Adj u w`): every arithmetical structure
on `G` extends to `G.cliqueStar {u, w}`. -/
theorem IsArithStructure.cliqueStar_pair {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d r : V → ℕ} (h : G.IsArithStructure d r)
    {u w : V} (huw : G.Adj u w) :
    (G.cliqueStar {u, w}).IsArithStructure (cliqueStarD {u, w} d) (cliqueStarR {u, w} r) :=
  h.cliqueStar {u, w} (Finset.insert_nonempty u {w}) (G.isClique_pair_and_degree_pos huw).1

/-- Edge-subdivision characterization for any edge `G.Adj u w`. -/
theorem isArithStructure_cliqueStar_pair_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u w : V} (huw : G.Adj u w) (d' r' : V ⊕ Unit → ℕ) :
    (G.cliqueStar {u, w}).IsArithStructure d' r' ∧ d' (Sum.inr ()) = 1 ↔
      ∃ d r, G.IsArithStructure d r ∧ d' = cliqueStarD {u, w} d ∧ r' = cliqueStarR {u, w} r :=
  G.isArithStructure_cliqueStar_iff {u, w} (Finset.insert_nonempty u {w})
    (G.isClique_pair_and_degree_pos huw).1 (G.isClique_pair_and_degree_pos huw).2 d' r'

/-- Edge-subdivision bijection onto the `d' (Sum.inr ()) = 1` arithmetical structures on
`G.cliqueStar {u, w}` for any edge `G.Adj u w`. -/
def cliqueStarPairArithEquiv (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u w : V} (huw : G.Adj u w) :
    G.ArithStructure ≃
      { p : (G.cliqueStar {u, w}).ArithStructure // p.1.1 (Sum.inr ()) = 1 } :=
  G.cliqueStarArithEquiv {u, w} (Finset.insert_nonempty u {w})
    (G.isClique_pair_and_degree_pos huw).1 (G.isClique_pair_and_degree_pos huw).2

/-- Sharpness counterexample showing that the reverse direction of `isArithStructure_cliqueStar_iff`
requires `0 < G.degree v` for `v ∈ C`: on `⊥ : SimpleGraph Unit` with singleton clique `{()}`,
`((fun _ ↦ 1), (fun _ ↦ 1))` is an arithmetical structure on `(⊥).cliqueStar {()}` with
`d' (Sum.inr ()) = 1`, yet `⊥ : SimpleGraph Unit` admits no arithmetical structure. -/
theorem counterexample_isArithStructure_cliqueStar_singleton :
    ((⊥ : SimpleGraph Unit).cliqueStar {()}).IsArithStructure (fun _ ↦ 1) (fun _ ↦ 1) ∧
      (fun _ : Unit ⊕ Unit ↦ (1 : ℕ)) (Sum.inr ()) = 1 ∧
      ¬ ∃ d r, (⊥ : SimpleGraph Unit).IsArithStructure d r := by
  refine ⟨⟨fun _ ↦ Nat.one_pos, fun _ ↦ Nat.one_pos,
    Nat.dvd_one.mp (Finset.gcd_dvd (Finset.mem_univ (Sum.inl ()))), fun x ↦ ?_⟩, rfl, ?_⟩
  · cases x with
    | inl a =>
      cases a
      have hnb : ((⊥ : SimpleGraph Unit).cliqueStar {()}).neighborFinset (Sum.inl ()) =
          {Sum.inr ()} := by decide
      simp [hnb]
    | inr a =>
      cases a
      have hnb : ((⊥ : SimpleGraph Unit).cliqueStar {()}).neighborFinset (Sum.inr ()) =
          {Sum.inl ()} := by decide
      simp [hnb]
  · rintro ⟨_, _, h⟩; have hdeg := h.degree_pos (); simp at hdeg

/-- The canonical injection from `G.ArithStructure` into `(G.cliqueStar C).ArithStructure` for any
nonempty clique `C`. -/
def cliqueStarArithEmbedding (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V)) :
    G.ArithStructure ↪ (G.cliqueStar C).ArithStructure where
  toFun p := ⟨(cliqueStarD C p.1.1, cliqueStarR C p.1.2), p.2.cliqueStar C hCne hC⟩
  inj' p₁ p₂ h := by
    apply Subtype.ext
    have hd := congrArg (fun x : (G.cliqueStar C).ArithStructure ↦ x.1.1) h
    have hr := congrArg (fun x : (G.cliqueStar C).ArithStructure ↦ x.1.2) h
    refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ congrFun hr (Sum.inl u))
    have hu := congrFun hd (Sum.inl u)
    simp only [cliqueStarD_inl] at hu; split_ifs at hu <;> omega

@[simp, grind =]
theorem cliqueStarArithEmbedding_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V))
    (p : G.ArithStructure) :
    (G.cliqueStarArithEmbedding C hCne hC p).1 = (cliqueStarD C p.1.1, cliqueStarR C p.1.2) := rfl

/-- Applying a clique-star transformation at a nonempty clique never decreases the number of
arithmetical structures. -/
theorem card_arithStructure_le_cliqueStar (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Finset V) (hCne : C.Nonempty) (hC : G.IsClique (C : Set V))
    [Fintype G.ArithStructure] [Fintype (G.cliqueStar C).ArithStructure] :
    Fintype.card G.ArithStructure ≤ Fintype.card (G.cliqueStar C).ArithStructure :=
  Fintype.card_le_of_injective _ (G.cliqueStarArithEmbedding C hCne hC).injective

/-! ### Iterated Clique-Star Operations -/

/-- The vertex type obtained from `V` after `n` clique-star operations, adjoining `n` copies of
`Unit`. -/
def iterCliqueStarVert (V : Type*) : ℕ → Type _
  | 0 => V
  | n + 1 => iterCliqueStarVert V n ⊕ Unit

/-- `Fintype` instance on `iterCliqueStarVert V n`. -/
instance instFintypeIterCliqueStarVert [Fintype V] : ∀ n : ℕ, Fintype (iterCliqueStarVert V n)
  | 0 => inferInstanceAs (Fintype V)
  | n + 1 =>
    let _ := instFintypeIterCliqueStarVert n
    inferInstanceAs (Fintype (iterCliqueStarVert V n ⊕ Unit))

/-- `DecidableEq` instance on `iterCliqueStarVert V n`. -/
instance instDecidableEqIterCliqueStarVert [DecidableEq V] :
    ∀ n : ℕ, DecidableEq (iterCliqueStarVert V n)
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 =>
    let _ := instDecidableEqIterCliqueStarVert n
    inferInstanceAs (DecidableEq (iterCliqueStarVert V n ⊕ Unit))

@[simp]
theorem card_iterCliqueStarVert [Fintype V] (n : ℕ) :
    Fintype.card (iterCliqueStarVert V n) = Fintype.card V + n := by
  induction n with
  | zero => exact (Nat.add_zero _).symm
  | succ n ih =>
    change Fintype.card (iterCliqueStarVert V n ⊕ Unit) = Fintype.card V + (n + 1)
    rw [Fintype.card_sum, Fintype.card_unit, ih, add_assoc]

/-- A sequence of `n` finite vertex subsets specifying `n` successive clique-star operations
starting from vertex type `V`. -/
inductive CliqueSeq (V : Type*) : ℕ → Type _
  | nil : CliqueSeq V 0
  | snoc {n : ℕ} (cs : CliqueSeq V n) (C : Finset (iterCliqueStarVert V n)) : CliqueSeq V (n + 1)

/-- The graph obtained from `G` by applying the sequence `cs` of clique-star operations. -/
def iterCliqueStar (G : SimpleGraph V) :
    ∀ {n : ℕ}, CliqueSeq V n → SimpleGraph (iterCliqueStarVert V n)
  | _, .nil => G
  | _, .snoc cs C => (G.iterCliqueStar cs).cliqueStar C

@[simp, grind =]
theorem iterCliqueStar_nil (G : SimpleGraph V) :
    G.iterCliqueStar (.nil : CliqueSeq V 0) = G := rfl

@[simp, grind =]
theorem iterCliqueStar_snoc (G : SimpleGraph V) {n : ℕ} (cs : CliqueSeq V n)
    (C : Finset (iterCliqueStarVert V n)) :
    G.iterCliqueStar (.snoc cs C) = (G.iterCliqueStar cs).cliqueStar C := rfl

/-- Decidability of adjacency on `G.iterCliqueStar cs`. -/
instance instDecidableRelIterCliqueStarAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : ∀ {n : ℕ} (cs : CliqueSeq V n), DecidableRel (G.iterCliqueStar cs).Adj
  | _, .nil => inferInstanceAs (DecidableRel G.Adj)
  | _, .snoc cs C =>
    let _ := instDecidableRelIterCliqueStarAdj G cs
    instDecidableRelCliqueStarAdj (G.iterCliqueStar cs) C

/-- The `d`-vector induced by applying the clique-star sequence `cs` to `d : V → ℕ`. -/
def iterCliqueStarD [DecidableEq V] (d : V → ℕ) :
    ∀ {n : ℕ}, CliqueSeq V n → iterCliqueStarVert V n → ℕ
  | _, .nil => d
  | _, .snoc cs C => cliqueStarD C (iterCliqueStarD d cs)

/-- The `r`-vector induced by applying the clique-star sequence `cs` to `r : V → ℕ`. -/
def iterCliqueStarR (r : V → ℕ) : ∀ {n : ℕ}, CliqueSeq V n → iterCliqueStarVert V n → ℕ
  | _, .nil => r
  | _, .snoc cs C => cliqueStarR C (iterCliqueStarR r cs)

@[simp, grind =]
theorem iterCliqueStarD_nil [DecidableEq V] (d : V → ℕ) :
    iterCliqueStarD d (.nil : CliqueSeq V 0) = d := rfl

@[simp, grind =]
theorem iterCliqueStarD_snoc [DecidableEq V] (d : V → ℕ) {n : ℕ} (cs : CliqueSeq V n)
    (C : Finset (iterCliqueStarVert V n)) :
    iterCliqueStarD d (.snoc cs C) = cliqueStarD C (iterCliqueStarD d cs) := rfl

@[simp, grind =]
theorem iterCliqueStarR_nil (r : V → ℕ) :
    iterCliqueStarR r (.nil : CliqueSeq V 0) = r := rfl

@[simp, grind =]
theorem iterCliqueStarR_snoc (r : V → ℕ) {n : ℕ} (cs : CliqueSeq V n)
    (C : Finset (iterCliqueStarVert V n)) :
    iterCliqueStarR r (.snoc cs C) = cliqueStarR C (iterCliqueStarR r cs) := rfl

/-- One-step bijection for iterated clique-star operations relating arithmetical structures on
`G.iterCliqueStar cs` with those on `G.iterCliqueStar (.snoc cs C)` having `d = 1` at the newly
added star vertex. -/
def iterCliqueStarSuccArithEquiv (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {n : ℕ} (cs : CliqueSeq V n) (C : Finset (iterCliqueStarVert V n))
    (hCne : C.Nonempty) (hC : (G.iterCliqueStar cs).IsClique (C : Set _))
    (hdeg : ∀ v ∈ C, 0 < (G.iterCliqueStar cs).degree v) :
    (G.iterCliqueStar cs).ArithStructure ≃
      { p : (G.iterCliqueStar (.snoc cs C)).ArithStructure // p.1.1 (Sum.inr ()) = 1 } :=
  (G.iterCliqueStar cs).cliqueStarArithEquiv C hCne hC hdeg

end CliqueStar

/-! ### Complete Classification of Arithmetical Structures on `K₃ ≅ C₃` -/

section ClassificationK3

/-- The explicit 10-element `Finset` of all arithmetical structures `(d, r)` on the complete graph
`completeGraph (Fin 3)` (isomorphic to the 3-cycle `C₃`). -/
def c3ArithPairs : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  {(![2, 2, 2], ![1, 1, 1]), (![5, 2, 1], ![1, 2, 3]), (![2, 1, 5], ![2, 3, 1]),
   (![1, 5, 2], ![3, 1, 2]), (![5, 1, 2], ![1, 3, 2]), (![1, 2, 5], ![3, 2, 1]),
   (![2, 5, 1], ![2, 1, 3]), (![3, 3, 1], ![1, 1, 2]), (![3, 1, 3], ![1, 2, 1]),
   (![1, 3, 3], ![2, 1, 1])}

/-- There are exactly `10` distinct pairs in `c3ArithPairs`. -/
theorem card_c3ArithPairs : c3ArithPairs.card = 10 := by decide

/-- Ordered positive triple classification for the `K₃` arithmetical equations. -/
private lemma k3_ordered_solutions {d₀ d₁ d₂ a b c : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≤ b) (hbc : b ≤ c)
    (hgcd : Nat.gcd a (Nat.gcd b c) = 1)
    (he₀ : d₀ * a = b + c) (he₁ : d₁ * b = a + c) (he₂ : d₂ * c = a + b) :
    (d₀ = 2 ∧ d₁ = 2 ∧ d₂ = 2 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
    (d₀ = 5 ∧ d₁ = 2 ∧ d₂ = 1 ∧ a = 1 ∧ b = 2 ∧ c = 3) ∨
    (d₀ = 3 ∧ d₁ = 3 ∧ d₂ = 1 ∧ a = 1 ∧ b = 1 ∧ c = 2) := by
  have hd₂_le : d₂ ≤ 2 := by nlinarith
  have hd₂_cases : d₂ = 1 ∨ d₂ = 2 := by omega
  rcases hd₂_cases with rfl | rfl
  · have hc_eq : c = a + b := by omega
    have h1 : (d₁ - 1) * b = 2 * a := by rw [Nat.sub_mul, one_mul]; omega
    have hd₁_ge : 2 ≤ d₁ := by nlinarith
    have hd₁_le : d₁ ≤ 3 := by nlinarith
    have hd₁_cases : d₁ = 2 ∨ d₁ = 3 := by omega
    rcases hd₁_cases with rfl | rfl
    · have ha1 : a = 1 := Nat.dvd_one.mp <| hgcd ▸
        Nat.dvd_gcd dvd_rfl (Nat.dvd_gcd ⟨2, by omega⟩ ⟨3, by omega⟩)
      exact Or.inr (Or.inl ⟨by subst ha1; omega, rfl, rfl, ha1, by omega, by omega⟩)
    · have ha1 : a = 1 := Nat.dvd_one.mp <| hgcd ▸
        Nat.dvd_gcd dvd_rfl (Nat.dvd_gcd ⟨1, by omega⟩ ⟨2, by omega⟩)
      exact Or.inr (Or.inr ⟨by subst ha1; omega, rfl, rfl, ha1, by omega, by omega⟩)
  · have ha1 : a = 1 := Nat.dvd_one.mp <| hgcd ▸
      Nat.dvd_gcd dvd_rfl (Nat.dvd_gcd ⟨1, by omega⟩ ⟨1, by omega⟩)
    have hb1 : b = 1 := by omega
    exact Or.inl ⟨by subst ha1; omega, by subst hb1; omega, rfl, ha1, hb1, by omega⟩

private lemma fin3_gcd_eq (r : Fin 3 → ℕ) :
    Finset.univ.gcd r = Nat.gcd (r 0) (Nat.gcd (r 1) (r 2)) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_singleton]
  simp only [normalize_eq]; rfl

private lemma fin3_neighbor_sum (r : Fin 3 → ℕ) :
    (∑ w ∈ (completeGraph (Fin 3)).neighborFinset 0, r w = r 1 + r 2) ∧
    (∑ w ∈ (completeGraph (Fin 3)).neighborFinset 1, r w = r 0 + r 2) ∧
    (∑ w ∈ (completeGraph (Fin 3)).neighborFinset 2, r w = r 0 + r 1) := by
  have h0 : (completeGraph (Fin 3)).neighborFinset 0 = {1, 2} := by decide
  have h1 : (completeGraph (Fin 3)).neighborFinset 1 = {0, 2} := by decide
  have h2 : (completeGraph (Fin 3)).neighborFinset 2 = {0, 1} := by decide
  exact ⟨by rw [h0, Finset.sum_pair (by decide)],
    by rw [h1, Finset.sum_pair (by decide)], by rw [h2, Finset.sum_pair (by decide)]⟩

private lemma fin3_eq_vec {f : Fin 3 → ℕ} {a b c : ℕ}
    (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) : f = ![a, b, c] := by
  funext i; fin_cases i <;> assumption

private lemma isArithStructure_completeGraph_fin3_of_eq {d r : Fin 3 → ℕ}
    {d₀ d₁ d₂ r₀ r₁ r₂ : ℕ} (hd : d = ![d₀, d₁, d₂]) (hr : r = ![r₀, r₁, r₂])
    (hpos : 0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂)
    (hgcd : Nat.gcd r₀ (Nat.gcd r₁ r₂) = 1)
    (heq : d₀ * r₀ = r₁ + r₂ ∧ d₁ * r₁ = r₀ + r₂ ∧ d₂ * r₂ = r₀ + r₁) :
    (completeGraph (Fin 3)).IsArithStructure d r := by
  subst hd; subst hr
  obtain ⟨hs0, hs1, hs2⟩ := fin3_neighbor_sum ![r₀, r₁, r₂]
  refine ⟨fun i ↦ by fin_cases i <;> simp [hpos], fun i ↦ by fin_cases i <;> simp [hpos],
    by rw [fin3_gcd_eq]; exact hgcd, fun i ↦ ?_⟩
  fin_cases i
  · change d₀ * r₀ = ∑ w ∈ (completeGraph (Fin 3)).neighborFinset 0, ![r₀, r₁, r₂] w
    rw [hs0]; exact heq.1
  · change d₁ * r₁ = ∑ w ∈ (completeGraph (Fin 3)).neighborFinset 1, ![r₀, r₁, r₂] w
    rw [hs1]; exact heq.2.1
  · change d₂ * r₂ = ∑ w ∈ (completeGraph (Fin 3)).neighborFinset 2, ![r₀, r₁, r₂] w
    rw [hs2]; exact heq.2.2

/-- Complete classification of arithmetical structures on `K₃ ≅ C₃`: a pair `(d, r)` is an
arithmetical structure on `completeGraph (Fin 3)` if and only if `(d, r) ∈ c3ArithPairs`. -/
theorem isArithStructure_completeGraph_fin3_iff (d r : Fin 3 → ℕ) :
    (completeGraph (Fin 3)).IsArithStructure d r ↔ (d, r) ∈ c3ArithPairs := by
  constructor
  · intro h
    obtain ⟨hs0, hs1, hs2⟩ := fin3_neighbor_sum r
    have he0 : d 0 * r 0 = r 1 + r 2 := by rw [h.d_mul_r_eq 0, hs0]
    have he1 : d 1 * r 1 = r 0 + r 2 := by rw [h.d_mul_r_eq 1, hs1]
    have he2 : d 2 * r 2 = r 0 + r 1 := by rw [h.d_mul_r_eq 2, hs2]
    have hg : Nat.gcd (r 0) (Nat.gcd (r 1) (r 2)) = 1 := fin3_gcd_eq r ▸ h.gcd_eq_one
    have hg102 : Nat.gcd (r 1) (Nat.gcd (r 0) (r 2)) = 1 := by
      rw [← Nat.gcd_assoc, Nat.gcd_comm (r 1), Nat.gcd_assoc]; exact hg
    have hg201 : Nat.gcd (r 2) (Nat.gcd (r 0) (r 1)) = 1 := by
      rw [Nat.gcd_comm (r 2), Nat.gcd_assoc]; exact hg
    have hmem_of : ∀ {d₀ d₁ d₂ r₀ r₁ r₂ : ℕ},
        d 0 = d₀ → d 1 = d₁ → d 2 = d₂ → r 0 = r₀ → r 1 = r₁ → r 2 = r₂ →
        (![d₀, d₁, d₂], ![r₀, r₁, r₂]) ∈ c3ArithPairs → (d, r) ∈ c3ArithPairs := by
      intro _ _ _ _ _ _ hd0 hd1 hd2 hr0 hr1 hr2 hm
      rwa [fin3_eq_vec hd0 hd1 hd2, fin3_eq_vec hr0 hr1 hr2]
    rcases le_total (r 0) (r 1) with h01 | h10
    · rcases le_total (r 1) (r 2) with h12 | h21
      · rcases k3_ordered_solutions (h.d_pos 1) (h.d_pos 2) (h.r_pos 0) (h.r_pos 1) (h.r_pos 2)
            h01 h12 hg he0 he1 he2 with
          ⟨hd0, hd1, hd2, hr0, hr1, hr2⟩ | ⟨hd0, hd1, hd2, hr0, hr1, hr2⟩ |
          ⟨hd0, hd1, hd2, hr0, hr1, hr2⟩ <;> exact hmem_of hd0 hd1 hd2 hr0 hr1 hr2 (by decide)
      · rcases le_total (r 0) (r 2) with h02 | h20
        · rcases k3_ordered_solutions (h.d_pos 2) (h.d_pos 1) (h.r_pos 0) (h.r_pos 2) (h.r_pos 1)
              h02 h21 (Nat.gcd_comm (r 2) (r 1) ▸ hg) (he0.trans (add_comm _ _)) he2 he1 with
            ⟨hd0, hd2, hd1, hr0, hr2, hr1⟩ | ⟨hd0, hd2, hd1, hr0, hr2, hr1⟩ |
            ⟨hd0, hd2, hd1, hr0, hr2, hr1⟩ <;> exact hmem_of hd0 hd1 hd2 hr0 hr1 hr2 (by decide)
        · rcases k3_ordered_solutions (h.d_pos 0) (h.d_pos 1) (h.r_pos 2) (h.r_pos 0) (h.r_pos 1)
              h20 h01 hg201 he2 (he0.trans (add_comm _ _)) (he1.trans (add_comm _ _)) with
            ⟨hd2, hd0, hd1, hr2, hr0, hr1⟩ | ⟨hd2, hd0, hd1, hr2, hr0, hr1⟩ |
            ⟨hd2, hd0, hd1, hr2, hr0, hr1⟩ <;> exact hmem_of hd0 hd1 hd2 hr0 hr1 hr2 (by decide)
    · rcases le_total (r 0) (r 2) with h02 | h20
      · rcases k3_ordered_solutions (h.d_pos 0) (h.d_pos 2) (h.r_pos 1) (h.r_pos 0) (h.r_pos 2)
            h10 h02 hg102 he1 he0 (he2.trans (add_comm _ _)) with
          ⟨hd1, hd0, hd2, hr1, hr0, hr2⟩ | ⟨hd1, hd0, hd2, hr1, hr0, hr2⟩ |
          ⟨hd1, hd0, hd2, hr1, hr0, hr2⟩ <;> exact hmem_of hd0 hd1 hd2 hr0 hr1 hr2 (by decide)
      · rcases le_total (r 1) (r 2) with h12 | h21
        · rcases k3_ordered_solutions (h.d_pos 2) (h.d_pos 0) (h.r_pos 1) (h.r_pos 2) (h.r_pos 0)
              h12 h20 (Nat.gcd_comm (r 2) (r 0) ▸ hg102)
              (he1.trans (add_comm _ _)) (he2.trans (add_comm _ _)) he0 with
            ⟨hd1, hd2, hd0, hr1, hr2, hr0⟩ | ⟨hd1, hd2, hd0, hr1, hr2, hr0⟩ |
            ⟨hd1, hd2, hd0, hr1, hr2, hr0⟩ <;> exact hmem_of hd0 hd1 hd2 hr0 hr1 hr2 (by decide)
        · rcases k3_ordered_solutions (h.d_pos 1) (h.d_pos 0) (h.r_pos 2) (h.r_pos 1) (h.r_pos 0)
              h21 h10 (Nat.gcd_comm (r 1) (r 0) ▸ hg201)
              (he2.trans (add_comm _ _)) (he1.trans (add_comm _ _)) (he0.trans (add_comm _ _)) with
            ⟨hd2, hd1, hd0, hr2, hr1, hr0⟩ | ⟨hd2, hd1, hd0, hr2, hr1, hr0⟩ |
            ⟨hd2, hd1, hd0, hr2, hr1, hr0⟩ <;> exact hmem_of hd0 hd1 hd2 hr0 hr1 hr2 (by decide)
  · intro hmem
    simp only [c3ArithPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ |
      ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
      exact isArithStructure_completeGraph_fin3_of_eq hd hr (by decide) (by decide) (by decide)

/-- Canonical bijection between `(completeGraph (Fin 3)).ArithStructure` and the 10-element finset
`c3ArithPairs`. -/
def c3ArithStructureEquiv : (completeGraph (Fin 3)).ArithStructure ≃ c3ArithPairs where
  toFun p := ⟨p.1, (isArithStructure_completeGraph_fin3_iff p.1.1 p.1.2).mp p.2⟩
  invFun q := ⟨q.1, (isArithStructure_completeGraph_fin3_iff q.1.1 q.1.2).mpr q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem c3ArithStructureEquiv_apply (p : (completeGraph (Fin 3)).ArithStructure) :
    (c3ArithStructureEquiv p).1 = p.1 := rfl

@[simp, grind =]
theorem c3ArithStructureEquiv_symm_apply (q : c3ArithPairs) :
    (c3ArithStructureEquiv.symm q).1 = q.1 := rfl

/-- `Fintype` instance on `(completeGraph (Fin 3)).ArithStructure`. -/
instance instFintypeArithStructureCompleteGraphFin3 :
    Fintype (completeGraph (Fin 3)).ArithStructure :=
  Fintype.ofEquiv c3ArithPairs c3ArithStructureEquiv.symm

/-- The complete graph `K₃ ≅ C₃` has exactly `10` arithmetical structures. -/
theorem fintypeCard_arithStructure_completeGraph_fin3 :
    Fintype.card (completeGraph (Fin 3)).ArithStructure = 10 := by
  rw [Fintype.card_congr c3ArithStructureEquiv, Fintype.card_coe, card_c3ArithPairs]

/-- Every arithmetical structure `(d, r)` on `K₃ ≅ C₃` satisfies
`arithUnitCount r = 9 - (d 0 + d 1 + d 2)`. -/
theorem arithUnitCount_completeGraph_fin3_eq {d r : Fin 3 → ℕ}
    (h : (completeGraph (Fin 3)).IsArithStructure d r) :
    arithUnitCount r = 9 - (d 0 + d 1 + d 2) := by
  have hmem := (isArithStructure_completeGraph_fin3_iff d r).mp h
  simp only [c3ArithPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every arithmetical structure on `K₃ ≅ C₃` has at least one vertex with weight `r v = 1`. -/
theorem arithUnitCount_completeGraph_fin3_pos {d r : Fin 3 → ℕ}
    (h : (completeGraph (Fin 3)).IsArithStructure d r) : 0 < arithUnitCount r := by
  have hmem := (isArithStructure_completeGraph_fin3_iff d r).mp h
  simp only [c3ArithPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end ClassificationK3

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `IsArithStructure` on the nontrivial graph `completeGraph (Fin 3)`. -/
theorem exists_isArithStructure_completeGraph_fin3 :
    ∃ d r, (completeGraph (Fin 3)).IsArithStructure d r :=
  ⟨![5, 2, 1], ![1, 2, 3],
    (isArithStructure_completeGraph_fin3_iff ![5, 2, 1] ![1, 2, 3]).mpr (by decide)⟩

/-- Negative witness for `IsArithStructure` on the nontrivial graph `completeGraph (Fin 3)`. -/
theorem exists_not_isArithStructure_completeGraph_fin3 :
    ∃ d r, ¬ (completeGraph (Fin 3)).IsArithStructure d r := by
  refine ⟨![1, 1, 1], ![1, 1, 1], fun h ↦ ?_⟩
  have h0 := h.d_mul_r_eq 0; rw [(fin3_neighbor_sum ![1, 1, 1]).1] at h0; simp at h0

/-- Positive witness for `IsArithRStructure` on the nontrivial graph `completeGraph (Fin 3)`. -/
theorem exists_isArithRStructure_completeGraph_fin3 :
    ∃ r, (completeGraph (Fin 3)).IsArithRStructure r :=
  let ⟨_, r, h⟩ := exists_isArithStructure_completeGraph_fin3; ⟨r, h.isArithRStructure⟩

/-- Negative witness for `IsArithRStructure` on the nontrivial graph `completeGraph (Fin 3)`. -/
theorem exists_not_isArithRStructure_completeGraph_fin3 :
    ∃ r, ¬ (completeGraph (Fin 3)).IsArithRStructure r := by
  refine ⟨![2, 2, 2], fun h ↦ ?_⟩
  have hg := h.gcd_eq_one; rw [fin3_gcd_eq] at hg; simp at hg

/-- Sharpness witness for `Connected.finite_arithStructure`: a disconnected finite simple graph on
`Fin 4` (consisting of the two disjoint edges `{0, 1}` and `{2, 3}`) admits infinitely many
arithmetical structures `(fun _ ↦ 1, ![1, 1, k + 1, k + 1])`. -/
theorem exists_not_finite_arithStructure_disconnected :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj), ¬ Finite G.ArithStructure := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)
  let _ : DecidableRel G.Adj := fun u v ↦ by
    dsimp [G, SimpleGraph.fromRel]; infer_instance
  refine ⟨G, inferInstance, fun hfin ↦ ?_⟩
  have hmem : ∀ k : ℕ, G.IsArithStructure (fun _ ↦ 1) ![1, 1, k + 1, k + 1] := fun k ↦ by
    refine ⟨fun _ ↦ Nat.one_pos, fun v ↦ by fin_cases v <;> simp, ?_, fun v ↦ ?_⟩
    · exact Nat.dvd_one.mp (Finset.gcd_dvd (s := Finset.univ) (b := (0 : Fin 4)) (by simp))
    · fin_cases v
      · change 1 * (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) 0 =
          ∑ w ∈ G.neighborFinset 0, (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) w
        have hnb : G.neighborFinset 0 = {1} := by decide
        rw [hnb]; simp
      · change 1 * (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) 1 =
          ∑ w ∈ G.neighborFinset 1, (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) w
        have hnb : G.neighborFinset 1 = {0} := by decide
        rw [hnb]; simp
      · change 1 * (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) 2 =
          ∑ w ∈ G.neighborFinset 2, (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) w
        have hnb : G.neighborFinset 2 = {3} := by decide
        rw [hnb]; simp
      · change 1 * (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) 3 =
          ∑ w ∈ G.neighborFinset 3, (![1, 1, k + 1, k + 1] : Fin 4 → ℕ) w
        have hnb : G.neighborFinset 3 = {2} := by decide
        rw [hnb]; simp
  let f : ℕ → G.ArithStructure := fun k ↦ ⟨(fun _ ↦ 1, ![1, 1, k + 1, k + 1]), hmem k⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h2 : (![1, 1, a + 1, a + 1] : Fin 4 → ℕ) 2 = (![1, 1, b + 1, b + 1] : Fin 4 → ℕ) 2 :=
      congrFun (congrArg (fun p : G.ArithStructure ↦ p.1.2) hab) 2
    simpa using h2
  have : Infinite G.ArithStructure := Infinite.of_injective f hinj
  exact not_finite G.ArithStructure

end Witnesses

end SimpleGraph
