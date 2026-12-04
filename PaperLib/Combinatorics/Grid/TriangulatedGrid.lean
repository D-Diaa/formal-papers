module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import PaperLib.Topology.Path.Arc

/-!
# Finite Triangulated Grid Graphs, Coloring, Degree Bounds, and Planarity

This module develops finite $m \times n$ triangulated rectangular grid graphs
`Combinatorics.Grid.triangulatedGridGraph` on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, obtained
from `Combinatorics.Grid.rectGridGraph` by adding the northeast/southwest main diagonal edges
$(i, j) \sim (i + 1, j + 1)$ so that adjacency agrees with unit hexagonal distance
`Combinatorics.Grid.triangularDist` $= 1$. We establish structural embeddings into
`SimpleGraph.triangularLatticeGraph` and `Combinatorics.Grid.rectGridGraph`, coordinate-swap
isomorphism, connectedness, maximum degree $6$ (attained at all interior cells), canonical
$3$-coloring modulo $3$ with exact chromatic number $3$ for $m, n \ge 2$, and (Lean with standard
axioms)
straight-line and topological planarity via the integer lattice drawing $(i, j) \mapsto i + j\,i$.

## Main declarations

- `Combinatorics.Grid.triangulatedGridGraph`, `Combinatorics.Grid.triangulatedGridGraph_def`,
  `Combinatorics.Grid.triangulatedGridGraph_adj`,
  `Combinatorics.Grid.instDecidableRelTriangulatedGridGraphAdj`,
  `Combinatorics.Grid.triangulatedGridGraph_adj_iff`: the finite $m \times n$ triangulated grid
  graph on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, decidable adjacency, and coordinate
  characterization via `Combinatorics.Grid.rectGridGraph` plus diagonal steps.
- `Combinatorics.Grid.rectGridGraph_le_triangulatedGridGraph`,
  `Combinatorics.Grid.triangulatedGridGraph_eq_rectGridGraph_of_le_one`,
  `Combinatorics.Grid.triangulatedGridToTriZ2Embedding`,
  `Combinatorics.Grid.triangulatedGridSwapIso`: spanning-subgraph inclusion of
  `Combinatorics.Grid.rectGridGraph`, coincidence when $\min(m, n) \le 1$, induced subgraph
  embedding into `SimpleGraph.triangularLatticeGraph`, and transpose isomorphism.
- `Combinatorics.Grid.preconnected_triangulatedGridGraph`,
  `Combinatorics.Grid.connected_triangulatedGridGraph`,
  `Combinatorics.Grid.degree_triangulatedGridGraph_le_six`,
  `Combinatorics.Grid.degree_triangulatedGridGraph_eq_six_of_interior`: connectedness for
  $m, n \ge 1$, universal degree upper bound $6$, and exact degree $6$ at interior cells.
- `Combinatorics.Grid.triangulatedGridColoring`,
  `Combinatorics.Grid.colorable_three_triangulatedGridGraph`,
  `Combinatorics.Grid.chromaticNumber_triangulatedGridGraph_of_two_le`,
  `Combinatorics.Grid.not_colorable_two_triangulatedGridGraph_of_two_le`,
  `Combinatorics.Grid.isBipartite_triangulatedGridGraph_of_le_one`: proper $3$-coloring
  $(u_1 + u_2) \bmod 3$, $3$-colorability, exact chromatic number $3$ when $m, n \ge 2$, and
  bipartiteness when $m \le 1$ or $n \le 1$.
- `Combinatorics.Grid.triangulatedGridPlanarVertex`,
  `Combinatorics.Grid.isPlanarDrawing_triangulatedGridGraph`,
  `Combinatorics.Grid.isStraightLinePlanar_triangulatedGridGraph`,
  `Combinatorics.Grid.isTopologicallyPlanar_triangulatedGridGraph`: proved in Lean with standard
  axioms, straight-line and
  topological planarity via the explicit lattice vertex placement
  $(i, j) \mapsto i + j\,i \in \mathbb{C}$.
-/

@[expose] public section

namespace Combinatorics.Grid

section TriangulatedGridGraphDef

/-- The finite $m \times n$ triangulated rectangular grid graph on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, in which two cells $u$ and $v$ are adjacent if and only
if their integer lattice embeddings have hexagonal distance
`Combinatorics.Grid.triangularDist` $((u_1 : \mathbb{Z}), (u_2 : \mathbb{Z}))$
$((v_1 : \mathbb{Z}), (v_2 : \mathbb{Z})) = 1$. -/
def triangulatedGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v := triangularDist ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) = 1
  symm := ⟨fun _ _ h ↦ (triangularDist_comm _ _).trans h⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `Combinatorics.Grid.triangulatedGridGraph`. -/
lemma triangulatedGridGraph_def (m n : ℕ) :
    triangulatedGridGraph m n =
      { Adj := fun u v ↦
          triangularDist ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) = 1
        symm := ⟨fun _ _ h ↦ (triangularDist_comm _ _).trans h⟩
        loopless := ⟨fun u h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `Combinatorics.Grid.triangulatedGridGraph` is unit hexagonal distance. -/
@[simp, grind =] lemma triangulatedGridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (triangulatedGridGraph m n).Adj u v ↔
      triangularDist ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) = 1 := Iff.rfl

/- Global `DecidableRel` instance on `(triangulatedGridGraph m n).Adj` is safe because it is keyed
on the irreducible project constant `triangulatedGridGraph` and cannot create diamonds. -/
/-- Adjacency in `Combinatorics.Grid.triangulatedGridGraph` is decidable. -/
instance instDecidableRelTriangulatedGridGraphAdj (m n : ℕ) :
    DecidableRel (triangulatedGridGraph m n).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (triangularDist ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) = 1))

/-- Coordinate characterization of adjacency in `Combinatorics.Grid.triangulatedGridGraph`: two
cells are adjacent if and only if they are adjacent in `Combinatorics.Grid.rectGridGraph` or
differ by a diagonal step $(+1, +1)$. -/
theorem triangulatedGridGraph_adj_iff {m n : ℕ} {u v : Fin m × Fin n} :
    (triangulatedGridGraph m n).Adj u v ↔
      (rectGridGraph m n).Adj u v ∨
        ((u.1 : ℕ) + 1 = v.1 ∧ (u.2 : ℕ) + 1 = v.2) ∨
          ((v.1 : ℕ) + 1 = u.1 ∧ (v.2 : ℕ) + 1 = u.2) := by
  rw [triangulatedGridGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk,
    rectGridGraph_adj, rectGridDist_def]
  omega

/-- The rectangular grid graph `Combinatorics.Grid.rectGridGraph` $m$ $n$ is a spanning subgraph
of `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$. -/
theorem rectGridGraph_le_triangulatedGridGraph (m n : ℕ) :
    rectGridGraph m n ≤ triangulatedGridGraph m n :=
  fun _ _ h ↦ triangulatedGridGraph_adj_iff.mpr (Or.inl h)

/-- When at least one grid dimension satisfies $m \le 1$ or $n \le 1$, no diagonal edges fit in
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, so `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$
coincides with `Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
theorem triangulatedGridGraph_eq_rectGridGraph_of_le_one {m n : ℕ} (h : m ≤ 1 ∨ n ≤ 1) :
    triangulatedGridGraph m n = rectGridGraph m n := by
  ext u v
  rw [triangulatedGridGraph_adj_iff]
  refine ⟨fun hadj ↦ ?_, Or.inl⟩
  rcases hadj with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hr
  · have hu1 := u.1.isLt; have hv1 := v.1.isLt
    have hu2 := u.2.isLt; have hv2 := v.2.isLt
    omega
  · have hu1 := u.1.isLt; have hv1 := v.1.isLt
    have hu2 := u.2.isLt; have hv2 := v.2.isLt
    omega

end TriangulatedGridGraphDef

section BridgesAndStructuralProperties

/-- Canonical graph embedding $(u_1, u_2) \mapsto (u_1, u_2) \in \mathbb{Z} \times \mathbb{Z}$ of
`Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ into `SimpleGraph.triangularLatticeGraph`. -/
def triangulatedGridToTriZ2Embedding (m n : ℕ) :
    triangulatedGridGraph m n ↪g SimpleGraph.triangularLatticeGraph where
  toEmbedding :=
    { toFun := fun u ↦ ((u.1 : ℤ), (u.2 : ℤ))
      inj' := by
        intro u v h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)) }
  map_rel_iff' {u v} := by
    rw [Function.Embedding.coeFn_mk, SimpleGraph.triangularLatticeGraph_adj,
      triangulatedGridGraph_adj]

/-- Definitional unfolding of the underlying map of
`Combinatorics.Grid.triangulatedGridToTriZ2Embedding`. -/
lemma triangulatedGridToTriZ2Embedding_def (m n : ℕ) :
    (triangulatedGridToTriZ2Embedding m n : Fin m × Fin n → ℤ × ℤ) =
      fun u ↦ ((u.1 : ℤ), (u.2 : ℤ)) := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.triangulatedGridToTriZ2Embedding`. -/
@[simp, grind =] lemma triangulatedGridToTriZ2Embedding_apply {m n : ℕ} (u : Fin m × Fin n) :
    triangulatedGridToTriZ2Embedding m n u = ((u.1 : ℤ), (u.2 : ℤ)) := rfl

/-- Transpose graph isomorphism $(u_1, u_2) \mapsto (u_2, u_1)$ between
`Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ and
`Combinatorics.Grid.triangulatedGridGraph` $n$ $m$. -/
def triangulatedGridSwapIso (m n : ℕ) :
    triangulatedGridGraph m n ≃g triangulatedGridGraph n m where
  toEquiv := Equiv.prodComm (Fin m) (Fin n)
  map_rel_iff' {u v} := by
    simp only [Equiv.prodComm_apply, triangulatedGridGraph_adj]
    have hswap : ∀ w : Fin m × Fin n,
        ((w.swap.1 : ℤ), (w.swap.2 : ℤ)) = ((w.1 : ℤ), (w.2 : ℤ)).swap :=
      fun _ ↦ rfl
    rw [hswap u, hswap v, triangularDist_swap]

/-- The underlying equivalence of `Combinatorics.Grid.triangulatedGridSwapIso` is
`Equiv.prodComm`. -/
lemma triangulatedGridSwapIso_def (m n : ℕ) :
    (triangulatedGridSwapIso m n).toEquiv = Equiv.prodComm (Fin m) (Fin n) := rfl

/-- Forward action of `Combinatorics.Grid.triangulatedGridSwapIso`: coordinate swap. -/
@[simp, grind =] lemma triangulatedGridSwapIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    triangulatedGridSwapIso m n u = u.swap := rfl

/-- Inverse action of `Combinatorics.Grid.triangulatedGridSwapIso`: coordinate swap. -/
@[simp, grind =] lemma triangulatedGridSwapIso_symm_apply {m n : ℕ} (v : Fin n × Fin m) :
    (triangulatedGridSwapIso m n).symm v = v.swap := rfl

/-- The inverse of `Combinatorics.Grid.triangulatedGridSwapIso` $m$ $n$ is
`Combinatorics.Grid.triangulatedGridSwapIso` $n$ $m$. -/
@[simp, grind =] lemma triangulatedGridSwapIso_symm (m n : ℕ) :
    (triangulatedGridSwapIso m n).symm = triangulatedGridSwapIso n m := rfl

/-- `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ is preconnected for all
$m, n \in \mathbb{N}$. -/
theorem preconnected_triangulatedGridGraph (m n : ℕ) :
    (triangulatedGridGraph m n).Preconnected := fun u v ↦ by
  obtain ⟨w⟩ := reachable_rectGridGraph u v
  exact ⟨w.map (SimpleGraph.Hom.ofLE (rectGridGraph_le_triangulatedGridGraph m n))⟩

/-- For nonempty dimensions ($m, n \ge 1$), `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$
is connected. -/
theorem connected_triangulatedGridGraph (m n : ℕ) [NeZero m] [NeZero n] :
    (triangulatedGridGraph m n).Connected :=
  ⟨preconnected_triangulatedGridGraph m n⟩

/-- Every cell $u$ in `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ has degree at most
$6$. -/
theorem degree_triangulatedGridGraph_le_six (m n : ℕ) (u : Fin m × Fin n) :
    (triangulatedGridGraph m n).degree u ≤ 6 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  calc
    Fintype.card ((triangulatedGridGraph m n).neighborSet u)
        ≤ Fintype.card (SimpleGraph.triangularLatticeGraph.neighborSet
            (triangulatedGridToTriZ2Embedding m n u)) :=
      Fintype.card_le_of_embedding ((triangulatedGridToTriZ2Embedding m n).mapNeighborSet u)
    _ = SimpleGraph.triangularLatticeGraph.degree (triangulatedGridToTriZ2Embedding m n u) :=
      SimpleGraph.card_neighborSet_eq_degree _ _
    _ = 6 := SimpleGraph.triangularLatticeGraph_degree _

/-- Every interior cell $u = (u_1, u_2)$ ($0 < u_1$, $u_1 + 1 < m$, $0 < u_2$, $u_2 + 1 < n$) in
`Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ has degree equal to $6$. -/
theorem degree_triangulatedGridGraph_eq_six_of_interior {m n : ℕ} {u : Fin m × Fin n}
    (h01 : 0 < u.1.val) (hm : u.1.val + 1 < m) (h02 : 0 < u.2.val) (hn : u.2.val + 1 < n) :
    (triangulatedGridGraph m n).degree u = 6 := by
  have hsub : SimpleGraph.triangularLatticeGraph.neighborSet
        (triangulatedGridToTriZ2Embedding m n u) ⊆
      Set.range (triangulatedGridToTriZ2Embedding m n) := by
    intro q hq
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.triangularLatticeGraph_adj, triangularDist_def,
      triangulatedGridToTriZ2Embedding_apply] at hq
    have hq_le := triangularNorm_le_iff.mp hq.le
    rw [Prod.fst_sub, Prod.snd_sub] at hq_le
    refine ⟨(⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩), ?_⟩
    exact Prod.ext (by simp; omega) (by simp; omega)
  have hdeg := SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range hsub
  rw [SimpleGraph.triangularLatticeGraph_degree] at hdeg
  exact hdeg.symm

end BridgesAndStructuralProperties

section ColoringAndChromaticNumber

/-- Adjacent cells in `Combinatorics.Grid.triangulatedGridGraph` have distinct modulo-$3$
coordinate sums. -/
lemma triangulatedGridColor_ne_of_adj {m n : ℕ} {u v : Fin m × Fin n}
    (h : (triangulatedGridGraph m n).Adj u v) :
    (⟨((u.1 : ℕ) + u.2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) ≠
      ⟨((v.1 : ℕ) + v.2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  intro heq
  have hmod : ((u.1 : ℕ) + u.2) % 3 = ((v.1 : ℕ) + v.2) % 3 := congrArg Fin.val heq
  rcases triangulatedGridGraph_adj_iff.mp h with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases rectGridGraph_adj_iff.mp hr with ⟨hu1, hu2 | hu2⟩ | ⟨hu2, hu1 | hu1⟩
    · have hu1' : (u.1 : ℕ) = v.1 := congrArg Fin.val hu1; omega
    · have hu1' : (u.1 : ℕ) = v.1 := congrArg Fin.val hu1; omega
    · have hu2' : (u.2 : ℕ) = v.2 := congrArg Fin.val hu2; omega
    · have hu2' : (u.2 : ℕ) = v.2 := congrArg Fin.val hu2; omega
  · omega
  · omega

/-- Canonical proper $3$-coloring of `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ sending
each cell $u = (u_1, u_2)$ to $(u_1 + u_2) \bmod 3 \in \mathrm{Fin}\,3$. -/
def triangulatedGridColoring (m n : ℕ) : (triangulatedGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun u ↦ ⟨((u.1 : ℕ) + u.2) % 3, Nat.mod_lt _ (by omega)⟩)
    fun h ↦ triangulatedGridColor_ne_of_adj h

/-- Definitional unfolding of `Combinatorics.Grid.triangulatedGridColoring`. -/
lemma triangulatedGridColoring_def (m n : ℕ) :
    triangulatedGridColoring m n =
      SimpleGraph.Coloring.mk
        (fun u ↦ ⟨((u.1 : ℕ) + u.2) % 3, Nat.mod_lt _ (by omega)⟩)
        (fun h ↦ triangulatedGridColor_ne_of_adj h) := rfl

/-- Evaluation of `Combinatorics.Grid.triangulatedGridColoring`. -/
@[simp, grind =] lemma triangulatedGridColoring_apply {m n : ℕ} (u : Fin m × Fin n) :
    triangulatedGridColoring m n u = ⟨((u.1 : ℕ) + u.2) % 3, Nat.mod_lt _ (by omega)⟩ := rfl

/-- Every finite triangulated grid graph `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ is
$3$-colorable. -/
theorem colorable_three_triangulatedGridGraph (m n : ℕ) :
    (triangulatedGridGraph m n).Colorable 3 :=
  ⟨triangulatedGridColoring m n⟩

/-- When $m \le 1$ or $n \le 1$, `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ is
bipartite ($2$-colorable). -/
theorem isBipartite_triangulatedGridGraph_of_le_one {m n : ℕ} (h : m ≤ 1 ∨ n ≤ 1) :
    (triangulatedGridGraph m n).IsBipartite := by
  rw [triangulatedGridGraph_eq_rectGridGraph_of_le_one h]
  exact isBipartite_rectGridGraph m n

/-- Whenever $m \ge 2$ and $n \ge 2$, `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ has
chromatic number $3$. -/
theorem chromaticNumber_triangulatedGridGraph_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (triangulatedGridGraph m n).chromaticNumber = 3 := by
  apply le_antisymm (colorable_three_triangulatedGridGraph m n).chromaticNumber_le
  let f : Fin 3 → Fin m × Fin n
    | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
    | 1 => (⟨1, hm⟩, ⟨0, by omega⟩)
    | 2 => (⟨1, hm⟩, ⟨1, hn⟩)
  have hf : Pairwise fun i j ↦ (triangulatedGridGraph m n).Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      { rw [triangulatedGridGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
        dsimp [f]
        decide }
  exact SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f hf

/-- Whenever $m \ge 2$ and $n \ge 2$, `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ is not
$2$-colorable (i.e., not bipartite), because it contains a triangle $(0,0)-(1,0)-(1,1)$. -/
theorem not_colorable_two_triangulatedGridGraph_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ (triangulatedGridGraph m n).Colorable 2 := by
  intro hcol
  have hle : (triangulatedGridGraph m n).chromaticNumber ≤ 2 := hcol.chromaticNumber_le
  rw [chromaticNumber_triangulatedGridGraph_of_two_le hm hn] at hle
  exact absurd hle (by decide)

end ColoringAndChromaticNumber

section Planarity

/-- Explicit planar lattice vertex placement $(i, j) \mapsto i + j\,i \in \mathbb{C}$ for
`Combinatorics.Grid.triangulatedGridGraph` $m$ $n$. -/
def triangulatedGridPlanarVertex {m n : ℕ} (u : Fin m × Fin n) : ℂ :=
  (u.1.val : ℝ) + (u.2.val : ℝ) * Complex.I

/-- Definitional unfolding of `Combinatorics.Grid.triangulatedGridPlanarVertex`. -/
lemma triangulatedGridPlanarVertex_def {m n : ℕ} (u : Fin m × Fin n) :
    triangulatedGridPlanarVertex u = (u.1.val : ℝ) + (u.2.val : ℝ) * Complex.I := rfl

/-- Real coordinate of `Combinatorics.Grid.triangulatedGridPlanarVertex`. -/
@[simp, grind =] lemma triangulatedGridPlanarVertex_re {m n : ℕ} (u : Fin m × Fin n) :
    (triangulatedGridPlanarVertex u).re = (u.1.val : ℝ) := by
  simp [triangulatedGridPlanarVertex_def]

/-- Imaginary coordinate of `Combinatorics.Grid.triangulatedGridPlanarVertex`. -/
@[simp, grind =] lemma triangulatedGridPlanarVertex_im {m n : ℕ} (u : Fin m × Fin n) :
    (triangulatedGridPlanarVertex u).im = (u.2.val : ℝ) := by
  simp [triangulatedGridPlanarVertex_def]

/-- Injectivity of the straight-line vertex placement
`Combinatorics.Grid.triangulatedGridPlanarVertex`. -/
lemma injective_triangulatedGridPlanarVertex (m n : ℕ) :
    Function.Injective (@triangulatedGridPlanarVertex m n) := by
  intro u v huv
  have hre : (u.1.val : ℝ) = (v.1.val : ℝ) := by
    simpa [triangulatedGridPlanarVertex_re] using congrArg Complex.re huv
  have him : (u.2.val : ℝ) = (v.2.val : ℝ) := by
    simpa [triangulatedGridPlanarVertex_im] using congrArg Complex.im huv
  exact Prod.ext (Fin.ext (Nat.cast_injective hre)) (Fin.ext (Nat.cast_injective him))

private lemma not_natCast_add_eq_natCast {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : (a : ℝ) + r = (b : ℝ)) : False := by
  have h1 : a < b := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ))
  have h2 : b < a + 1 := by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + 1)
  omega

private lemma eq_of_natCast_add_eq_natCast_add {a b : ℕ} {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (h : (a : ℝ) + r₁ = (b : ℝ) + r₂) : a = b := by
  have h1 : a < b + 1 := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + 1)
  have h2 : b < a + 1 := by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + 1)
  omega

private lemma triangulatedGrid_segment_Ioo_coords {m n : ℕ} {u v : Fin m × Fin n}
    (h : (triangulatedGridGraph m n).Adj u v) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    let z := _root_.Path.segment (triangulatedGridPlanarVertex u) (triangulatedGridPlanarVertex v) t
    (∃ (i : Fin m) (j : ℕ) (hj : j + 1 < n) (r : ℝ), 0 < r ∧ r < 1 ∧
      z.re = (i.val : ℝ) ∧ z.im = (j : ℝ) + r ∧
      s(u, v) = s((i, ⟨j, by omega⟩), (i, ⟨j + 1, hj⟩))) ∨
    (∃ (i : ℕ) (hi : i + 1 < m) (j : Fin n) (r : ℝ), 0 < r ∧ r < 1 ∧
      z.re = (i : ℝ) + r ∧ z.im = (j.val : ℝ) ∧
      s(u, v) = s((⟨i, by omega⟩, j), (⟨i + 1, hi⟩, j))) ∨
    (∃ (i : ℕ) (hi : i + 1 < m) (j : ℕ) (hj : j + 1 < n) (r : ℝ), 0 < r ∧ r < 1 ∧
      z.re = (i : ℝ) + r ∧ z.im = (j : ℝ) + r ∧
      s(u, v) = s((⟨i, by omega⟩, ⟨j, by omega⟩), (⟨i + 1, hi⟩, ⟨j + 1, hj⟩))) := by
  intro z
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hzre : z.re = (1 - (t : ℝ)) * (u.1.val : ℝ) + (t : ℝ) * (v.1.val : ℝ) := by
    simp [z, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      triangulatedGridPlanarVertex]
  have hzim : z.im = (1 - (t : ℝ)) * (u.2.val : ℝ) + (t : ℝ) * (v.2.val : ℝ) := by
    simp [z, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      triangulatedGridPlanarVertex]
  rcases triangulatedGridGraph_adj_iff.mp h with hrect | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases rectGridGraph_adj_iff.mp hrect with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
    · left
      refine ⟨u.1, u.2.val, hcol ▸ v.2.isLt, (t : ℝ), ht0, ht1, ?_, ?_, ?_⟩
      · rw [hzre, hrow]; ring
      · rw [hzim, ← hcol]; push_cast; ring
      · exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext rfl (Fin.ext rfl))
          (Prod.ext hrow.symm (Fin.ext hcol.symm))
    · left
      refine ⟨u.1, v.2.val, hcol ▸ u.2.isLt, 1 - (t : ℝ), by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [hzre, hrow]; ring
      · rw [hzim, ← hcol]; push_cast; ring
      · exact Sym2.eq_swap.trans (congrArg₂ (fun a b ↦ s(a, b))
          (Prod.ext hrow.symm (Fin.ext rfl)) (Prod.ext rfl (Fin.ext hcol.symm)))
    · right; left
      refine ⟨u.1.val, hrow ▸ v.1.isLt, u.2, (t : ℝ), ht0, ht1, ?_, ?_, ?_⟩
      · rw [hzre, ← hrow]; push_cast; ring
      · rw [hzim, hcol]; ring
      · exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext (Fin.ext rfl) rfl)
          (Prod.ext (Fin.ext hrow.symm) hcol.symm)
    · right; left
      refine ⟨v.1.val, hrow ▸ u.1.isLt, u.2, 1 - (t : ℝ), by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [hzre, ← hrow]; push_cast; ring
      · rw [hzim, hcol]; ring
      · exact Sym2.eq_swap.trans (congrArg₂ (fun a b ↦ s(a, b))
          (Prod.ext (Fin.ext rfl) hcol.symm) (Prod.ext (Fin.ext hrow.symm) rfl))
  · right; right
    refine ⟨u.1.val, h1 ▸ v.1.isLt, u.2.val, h2 ▸ v.2.isLt, (t : ℝ), ht0, ht1, ?_, ?_, ?_⟩
    · rw [hzre, ← h1]; push_cast; ring
    · rw [hzim, ← h2]; push_cast; ring
    · exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
  · right; right
    refine ⟨v.1.val, h1 ▸ u.1.isLt, v.2.val, h2 ▸ u.2.isLt, 1 - (t : ℝ),
      by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [hzre, ← h1]; push_cast; ring
    · rw [hzim, ← h2]; push_cast; ring
    · exact Sym2.eq_swap.trans (congrArg₂ (fun a b ↦ s(a, b))
        (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))

/-- Explicit straight-line planar drawing of `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ in
$\mathbb{C}$ placing each vertex $(i, j)$ at $i + j\,i$ and each edge along the straight line
segment between its endpoints. -/
theorem isPlanarDrawing_triangulatedGridGraph (m n : ℕ) :
    (triangulatedGridGraph m n).IsPlanarDrawing triangulatedGridPlanarVertex
      (fun u v _ ↦ _root_.Path.segment (triangulatedGridPlanarVertex u)
        (triangulatedGridPlanarVertex v)) := by
  refine SimpleGraph.isPlanarDrawing_iff.mpr ⟨injective_triangulatedGridPlanarVertex m n,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne
      ((injective_triangulatedGridPlanarVertex m n).ne h.ne), ?_, ?_, ?_⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w ⟨t, ht, htw⟩
    rcases triangulatedGrid_segment_Ioo_coords h ht with
      ⟨_, j, _, r, hr0, hr1, _, him, -⟩ |
      ⟨i, _, _, r, hr0, hr1, hre, _, -⟩ |
      ⟨i, _, j, _, r, hr0, hr1, hre, _, -⟩
    · exact not_natCast_add_eq_natCast hr0 hr1
        (him.symm.trans ((congrArg Complex.im htw).trans (triangulatedGridPlanarVertex_im w)))
    · exact not_natCast_add_eq_natCast hr0 hr1
        (hre.symm.trans ((congrArg Complex.re htw).trans (triangulatedGridPlanarVertex_re w)))
    · exact not_natCast_add_eq_natCast hr0 hr1
        (hre.symm.trans ((congrArg Complex.re htw).trans (triangulatedGridPlanarVertex_re w)))
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    rcases triangulatedGrid_segment_Ioo_coords h hs with
      ⟨i₁, j₁, hj₁, r₁, hr₁0, hr₁1, hre₁, him₁, he₁⟩ |
      ⟨i₁, hi₁, j₁, r₁, hr₁0, hr₁1, hre₁, him₁, he₁⟩ |
      ⟨i₁, hi₁, j₁, hj₁, r₁, hr₁0, hr₁1, hre₁, him₁, he₁⟩ <;>
    rcases triangulatedGrid_segment_Ioo_coords h' ht with
      ⟨i₂, j₂, hj₂, r₂, hr₂0, hr₂1, hre₂, him₂, he₂⟩ |
      ⟨i₂, hi₂, j₂, r₂, hr₂0, hr₂1, hre₂, him₂, he₂⟩ |
      ⟨i₂, hi₂, j₂, hj₂, r₂, hr₂0, hr₂1, hre₂, him₂, he₂⟩
    · have hi : i₁ = i₂ := Fin.ext <| Nat.cast_injective <|
        hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂)
      have hj : j₁ = j₂ := eq_of_natCast_add_eq_natCast_add hr₁0 hr₁1 hr₂0 hr₂1
        (him₁.symm.trans ((congrArg Complex.im hst.symm).trans him₂))
      subst hi hj
      exact hne (he₁.trans he₂.symm)
    · exact not_natCast_add_eq_natCast hr₂0 hr₂1
        (hre₂.symm.trans ((congrArg Complex.re hst).trans hre₁))
    · exact not_natCast_add_eq_natCast hr₂0 hr₂1
        (hre₂.symm.trans ((congrArg Complex.re hst).trans hre₁))
    · exact not_natCast_add_eq_natCast hr₁0 hr₁1
        (hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂))
    · have hi : i₁ = i₂ := eq_of_natCast_add_eq_natCast_add hr₁0 hr₁1 hr₂0 hr₂1
        (hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂))
      have hj : j₁ = j₂ := Fin.ext <| Nat.cast_injective <|
        him₁.symm.trans ((congrArg Complex.im hst.symm).trans him₂)
      subst hi hj
      exact hne (he₁.trans he₂.symm)
    · exact not_natCast_add_eq_natCast hr₂0 hr₂1
        (him₂.symm.trans ((congrArg Complex.im hst).trans him₁))
    · exact not_natCast_add_eq_natCast hr₁0 hr₁1
        (hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂))
    · exact not_natCast_add_eq_natCast hr₁0 hr₁1
        (him₁.symm.trans ((congrArg Complex.im hst.symm).trans him₂))
    · have hi : i₁ = i₂ := eq_of_natCast_add_eq_natCast_add hr₁0 hr₁1 hr₂0 hr₂1
        (hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂))
      have hj : j₁ = j₂ := eq_of_natCast_add_eq_natCast_add hr₁0 hr₁1 hr₂0 hr₂1
        (him₁.symm.trans ((congrArg Complex.im hst.symm).trans him₂))
      subst hi hj
      exact hne (he₁.trans he₂.symm)

/-- Every finite triangulated grid graph `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ is
straight-line planar in $\mathbb{C}$. -/
theorem isStraightLinePlanar_triangulatedGridGraph (m n : ℕ) :
    (triangulatedGridGraph m n).IsStraightLinePlanar :=
  ⟨triangulatedGridPlanarVertex, isPlanarDrawing_triangulatedGridGraph m n⟩

/-- Every finite triangulated grid graph `Combinatorics.Grid.triangulatedGridGraph` $m$ $n$ is
topologically planar in $\mathbb{C}$. -/
theorem isTopologicallyPlanar_triangulatedGridGraph (m n : ℕ) :
    (triangulatedGridGraph m n).IsTopologicallyPlanar :=
  (isStraightLinePlanar_triangulatedGridGraph m n).isTopologicallyPlanar

end Planarity

section ConcreteWitnesses

/-- Concrete positive diagonal-edge witness in `Combinatorics.Grid.triangulatedGridGraph` $3$ $3$:
$(0, 0) \sim (1, 1)$. -/
lemma triangulatedGridGraph_three_adj_diag :
    (triangulatedGridGraph 3 3).Adj ((0 : Fin 3), (0 : Fin 3)) ((1 : Fin 3), (1 : Fin 3)) := by
  rw [triangulatedGridGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
  decide

/-- Concrete non-tautology anti-diagonal witness in `Combinatorics.Grid.triangulatedGridGraph`
$3$ $3$: $(0, 1)$ and $(1, 0)$ are not adjacent. -/
lemma not_triangulatedGridGraph_three_adj_antidiag :
    ¬ (triangulatedGridGraph 3 3).Adj ((0 : Fin 3), (1 : Fin 3)) ((1 : Fin 3), (0 : Fin 3)) := by
  rw [triangulatedGridGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
  decide

/-- Concrete interior degree-$6$ witness: the center vertex $(1, 1)$ of
`Combinatorics.Grid.triangulatedGridGraph` $3$ $3$ has degree $6$. -/
lemma degree_triangulatedGridGraph_three_center :
    (triangulatedGridGraph 3 3).degree ((1 : Fin 3), (1 : Fin 3)) = 6 :=
  degree_triangulatedGridGraph_eq_six_of_interior (by decide) (by decide) (by decide) (by decide)

/-- Concrete non-regularity boundary witness: the off-diagonal corner $(0, 2)$ of
`Combinatorics.Grid.triangulatedGridGraph` $3$ $3$ has degree $2$ (adjacent only to $(0, 1)$ and
$(1, 2)$). -/
lemma degree_triangulatedGridGraph_three_corner :
    (triangulatedGridGraph 3 3).degree ((0 : Fin 3), (2 : Fin 3)) = 2 := by
  decide

/-- Concrete non-$2$-colorability witness: `Combinatorics.Grid.triangulatedGridGraph` $3$ $3$ is
not $2$-colorable. -/
lemma not_colorable_two_triangulatedGridGraph_three :
    ¬ (triangulatedGridGraph 3 3).Colorable 2 :=
  not_colorable_two_triangulatedGridGraph_of_two_le (by decide) (by decide)

/-- Concrete $3$-colorability witness: `Combinatorics.Grid.triangulatedGridGraph` $3$ $3$ is
$3$-colorable. -/
lemma colorable_three_triangulatedGridGraph_three :
    (triangulatedGridGraph 3 3).Colorable 3 :=
  colorable_three_triangulatedGridGraph 3 3

/-- Concrete chromatic-number witness: `Combinatorics.Grid.triangulatedGridGraph` $3$ $3$ has
chromatic number $3$. -/
lemma chromaticNumber_triangulatedGridGraph_three :
    (triangulatedGridGraph 3 3).chromaticNumber = 3 :=
  chromaticNumber_triangulatedGridGraph_of_two_le (by decide) (by decide)

/-- Concrete straight-line planarity witness on the nontrivial $3 \times 3$ triangulated grid. -/
lemma isStraightLinePlanar_triangulatedGridGraph_three :
    (triangulatedGridGraph 3 3).IsStraightLinePlanar :=
  isStraightLinePlanar_triangulatedGridGraph 3 3

/-- Concrete topological planarity witness on the nontrivial $3 \times 3$ triangulated grid. -/
lemma isTopologicallyPlanar_triangulatedGridGraph_three :
    (triangulatedGridGraph 3 3).IsTopologicallyPlanar :=
  isTopologicallyPlanar_triangulatedGridGraph 3 3

end ConcreteWitnesses

end Combinatorics.Grid
