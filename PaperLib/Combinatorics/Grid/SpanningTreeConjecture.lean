module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace

import PaperLib.Combinatorics.Grid.HararyHarborth

/-!
# Cyclomatic Number, Square Extremality, and the Induced-Grid Spanning-Tree Conjecture

This module develops the signed integer formula for the cyclomatic number (cycle rank / first Betti
number) of finite connected simple graphs, axis-aligned translated planar integer rectangles and
their canonical graph isomorphisms with finite rectangular grid graphs, the discrete
intermediate-value interval theorem for coordinate projections of connected induced grid graphs, the
exposed-boundary inequality chain and sharp square-extremality characterizations for edge count and
cyclomatic number on $n^2$-cell induced grid graphs, and the canonical formulation of the
Induced-Grid Spanning-Tree Maximization Conjecture together with its unconditional small-order cases
($n \le 2$) and sharpness counterexamples.

## Main declarations

- **Signed cyclomatic formula on connected finite graphs**:
  `SimpleGraph.Connected.intCast_cyclomaticNumber` (building on `SimpleGraph.cyclomaticNumber` from
  `PaperLib.Combinatorics.SimpleGraph.CycleSpace`).
- **Translated planar integer rectangles and square counts**: `Combinatorics.Grid.gridRectFinset`,
  `Combinatorics.Grid.polyominoGraphGridRectIso`,
  `Combinatorics.Grid.spanningTreeCount_polyominoGraph_gridRectFinset`,
  `Combinatorics.Grid.connected_polyominoGraph_gridRectFinset`,
  `Combinatorics.Grid.card_edgeFinset_rectGridGraph_sq`,
  `Combinatorics.Grid.internalEdges_gridRectFinset_sq`,
  `Combinatorics.Grid.polyominoPerimeter_gridRectFinset_sq`,
  `Combinatorics.Grid.cyclomaticNumber_rectGridGraph_sq`,
  `Combinatorics.Grid.cyclomaticNumber_polyominoGraph_gridRectFinset_sq`.
- **Projection intervals, boundary chain, and square extremality**:
  `Combinatorics.Grid.projX_eq_Icc_of_connected`, `Combinatorics.Grid.projY_eq_Icc_of_connected`,
  `Combinatorics.Grid.four_mul_le_four_mul_sqrt_card_proj`,
  `Combinatorics.Grid.four_mul_sqrt_card_proj_le_two_mul_add`,
  `Combinatorics.Grid.two_mul_card_proj_add_le_polyominoPerimeter_real`,
  `Combinatorics.Grid.four_mul_le_two_mul_card_proj_add`,
  `Combinatorics.Grid.four_mul_le_polyominoPerimeter_of_card_sq`,
  `Combinatorics.Grid.internalEdges_le_two_mul_sq_of_card_sq`,
  `Combinatorics.Grid.intCast_edgeFinset_sub_card_add_one_le_sq`,
  `Combinatorics.Grid.cyclomaticNumber_polyominoGraph_le_sq_of_card_sq`,
  `Combinatorics.Grid.polyominoPerimeter_eq_four_mul_iff`,
  `Combinatorics.Grid.internalEdges_eq_two_mul_sq_iff`,
  `Combinatorics.Grid.cyclomaticNumber_polyominoGraph_eq_sq_iff`,
  `Combinatorics.Grid.nonempty_iso_rectGridGraph_of_internalEdges_eq`,
  `Combinatorics.Grid.nonempty_iso_rectGridGraph_of_cyclomaticNumber_eq`.
- **Induced-grid spanning-tree conjecture, base cases, and sharpness**:
  `Combinatorics.Grid.InducedGridSpanningTreeConjectureAt`,
  `Combinatorics.Grid.InducedGridSpanningTreeConjecture`,
  `Combinatorics.Grid.inducedGridSpanningTreeConjectureAt_zero`,
  `Combinatorics.Grid.inducedGridSpanningTreeConjectureAt_one`,
  `Combinatorics.Grid.inducedGridSpanningTreeConjectureAt_two`,
  `Combinatorics.Grid.lTetromino`,
  `Combinatorics.Grid.cyclomaticNumber_polyominoGraph_lTetromino`,
  `Combinatorics.Grid.spanningTreeCount_lTetromino_lt_rectGridGraph_two`,
  `Combinatorics.Grid.not_exists_Icc_eq_projX_disconnected_pair`.
-/

@[expose] public section

namespace SimpleGraph

/-- Signed integer formula `(G.cyclomaticNumber : ℤ) = |E(G)| - |V(G)| + 1` for a finite connected
simple graph `G`. -/
theorem Connected.intCast_cyclomaticNumber {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] (hG : G.Connected) :
    (G.cyclomaticNumber : ℤ) = (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 1 := by
  have h := hG.cyclomaticNumber_add_card_verts
  omega

end SimpleGraph

namespace Combinatorics.Grid

section GridRectangles

/-- The translated axis-aligned planar integer rectangle
$R(x_0, y_0; \ell, m) = [x_0, x_0 + \ell) \times [y_0, y_0 + m) \subseteq \mathbb{Z}^2$ with lower
left corner $(x_0, y_0)$ and side lengths $\ell, m \in \mathbb{N}$. -/
def gridRectFinset (x₀ y₀ : ℤ) (ℓ m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico x₀ (x₀ + (ℓ : ℤ)) ×ˢ Finset.Ico y₀ (y₀ + (m : ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.gridRectFinset`. -/
lemma gridRectFinset_def (x₀ y₀ : ℤ) (ℓ m : ℕ) :
    gridRectFinset x₀ y₀ ℓ m =
      Finset.Ico x₀ (x₀ + (ℓ : ℤ)) ×ˢ Finset.Ico y₀ (y₀ + (m : ℤ)) := rfl

/-- Coordinate membership characterization for `Combinatorics.Grid.gridRectFinset`. -/
@[simp, grind =]
lemma mem_gridRectFinset {x₀ y₀ : ℤ} {ℓ m : ℕ} {u : ℤ × ℤ} :
    u ∈ gridRectFinset x₀ y₀ ℓ m ↔
      x₀ ≤ u.1 ∧ u.1 < x₀ + (ℓ : ℤ) ∧ y₀ ≤ u.2 ∧ u.2 < y₀ + (m : ℤ) := by
  simp only [gridRectFinset_def, Finset.mem_product, Finset.mem_Ico, and_assoc]

/-- The cardinality of `Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;\ell\;m$ is $\ell \cdot m$. -/
@[simp, grind =]
lemma card_gridRectFinset (x₀ y₀ : ℤ) (ℓ m : ℕ) :
    (gridRectFinset x₀ y₀ ℓ m).card = ℓ * m := by
  rw [gridRectFinset_def, Finset.card_product, Int.card_Ico, Int.card_Ico]; simp

/-- A rectangle of width $0$ is empty. -/
@[simp, grind =]
lemma gridRectFinset_zero_left (x₀ y₀ : ℤ) (m : ℕ) : gridRectFinset x₀ y₀ 0 m = ∅ := by
  simp [gridRectFinset_def]

/-- `Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;\ell\;m$ is nonempty if and only if $1 \le \ell$
and $1 \le m$. -/
lemma nonempty_gridRectFinset_iff {x₀ y₀ : ℤ} {ℓ m : ℕ} :
    (gridRectFinset x₀ y₀ ℓ m).Nonempty ↔ 1 ≤ ℓ ∧ 1 ≤ m := by
  rw [← Finset.card_pos, card_gridRectFinset, Nat.pos_iff_ne_zero, mul_ne_zero_iff]; omega

/-- Canonical coordinate-shift graph isomorphism between the induced grid graph on
`Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;\ell\;m$ and `Combinatorics.Grid.rectGridGraph`
$\ell\;m$, sending $(x, y)$ to $(x - x_0, y - y_0)$ with inverse
$(i, j) \mapsto (x_0 + i, y_0 + j)$. -/
def polyominoGraphGridRectIso (x₀ y₀ : ℤ) (ℓ m : ℕ) :
    polyominoGraph (gridRectFinset x₀ y₀ ℓ m) ≃g rectGridGraph ℓ m where
  toFun u :=
    (⟨(u.1.1 - x₀).toNat, by have hu := mem_gridRectFinset.mp u.2; omega⟩,
     ⟨(u.1.2 - y₀).toNat, by have hu := mem_gridRectFinset.mp u.2; omega⟩)
  invFun v := ⟨(x₀ + (v.1 : ℤ), y₀ + (v.2 : ℤ)), by rw [mem_gridRectFinset]; dsimp only; omega⟩
  left_inv u := by
    have hu := mem_gridRectFinset.mp u.2
    ext <;> (dsimp only; omega)
  right_inv v := by ext <;> (dsimp only; omega)
  map_rel_iff' {u v} := by
    have hu := mem_gridRectFinset.mp u.2
    have hv := mem_gridRectFinset.mp v.2
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj, rectGridDist_def, polyominoGraph_adj,
      gridGraphZ2_adj]
    omega

/-- Definitional unfolding of the forward map of `Combinatorics.Grid.polyominoGraphGridRectIso`. -/
lemma polyominoGraphGridRectIso_def (x₀ y₀ : ℤ) (ℓ m : ℕ) :
    (polyominoGraphGridRectIso x₀ y₀ ℓ m : gridRectFinset x₀ y₀ ℓ m → Fin ℓ × Fin m) =
      fun u ↦
        (⟨(u.1.1 - x₀).toNat, by have hu := mem_gridRectFinset.mp u.2; omega⟩,
         ⟨(u.1.2 - y₀).toNat, by have hu := mem_gridRectFinset.mp u.2; omega⟩) := rfl

/-- Forward evaluation of `Combinatorics.Grid.polyominoGraphGridRectIso`. -/
@[simp, grind =]
lemma polyominoGraphGridRectIso_apply (x₀ y₀ : ℤ) (ℓ m : ℕ) (u : gridRectFinset x₀ y₀ ℓ m) :
    polyominoGraphGridRectIso x₀ y₀ ℓ m u =
      (⟨(u.1.1 - x₀).toNat, by have hu := mem_gridRectFinset.mp u.2; omega⟩,
       ⟨(u.1.2 - y₀).toNat, by have hu := mem_gridRectFinset.mp u.2; omega⟩) := rfl

/-- Inverse evaluation of `Combinatorics.Grid.polyominoGraphGridRectIso` on lattice coordinates. -/
@[simp, grind =]
lemma polyominoGraphGridRectIso_symm_apply (x₀ y₀ : ℤ) (ℓ m : ℕ) (v : Fin ℓ × Fin m) :
    ((polyominoGraphGridRectIso x₀ y₀ ℓ m).symm v).1 = (x₀ + (v.1 : ℤ), y₀ + (v.2 : ℤ)) := rfl

/-- Every translated planar integer rectangle $R(x_0, y_0; \ell, m)$ has the same spanning-tree
count in `Combinatorics.Grid.polyominoGraph` as `Combinatorics.Grid.rectGridGraph` $\ell\;m$. -/
@[simp, grind =]
theorem spanningTreeCount_polyominoGraph_gridRectFinset (x₀ y₀ : ℤ) (ℓ m : ℕ) :
    (polyominoGraph (gridRectFinset x₀ y₀ ℓ m)).spanningTreeCount =
      (rectGridGraph ℓ m).spanningTreeCount :=
  (polyominoGraphGridRectIso x₀ y₀ ℓ m).spanningTreeCount_eq

/-- Whenever $1 \le \ell$ and $1 \le m$, the induced grid graph on
`Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;\ell\;m$ is connected. -/
theorem connected_polyominoGraph_gridRectFinset (x₀ y₀ : ℤ) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (polyominoGraph (gridRectFinset x₀ y₀ ℓ m)).Connected :=
  (polyominoGraphGridRectIso x₀ y₀ ℓ m).symm.connected_iff.mp (connected_rectGridGraph_of_pos hℓ hm)

/-- Whenever $1 \le \ell$ and $1 \le m$, `Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;\ell\;m$ is
a polyomino. -/
theorem isPolyomino_gridRectFinset (x₀ y₀ : ℤ) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    IsPolyomino (gridRectFinset x₀ y₀ ℓ m) :=
  ⟨nonempty_gridRectFinset_iff.mpr ⟨hℓ, hm⟩, connected_polyominoGraph_gridRectFinset x₀ y₀ hℓ hm⟩

/-- Exact edge count of `Combinatorics.Grid.rectGridGraph` $\ell\;m$ for $1 \le \ell$ and
$1 \le m$: $|E(\Gamma_{\ell, m})| = 2 \ell m - \ell - m$. -/
theorem card_edgeFinset_rectGridGraph {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (rectGridGraph ℓ m).edgeFinset.card = 2 * ℓ * m - ℓ - m := by
  have hiso := (polyominoGraphGridRectIso 0 0 ℓ m).card_edgeFinset_eq
  have hrect : gridRectFinset 0 0 ℓ m = rectStripPolyomino ℓ m 0 := by
    rw [gridRectFinset_def, zero_add, zero_add, rectStripPolyomino_zero_right]
  rw [← hiso, ← internalEdges_def, hrect]
  exact internalEdges_rectStripPolyomino_zero hℓ hm

/-- Exact internal-edge count of a nonempty translated rectangle ($1 \le \ell$, $1 \le m$):
$e(R(x_0, y_0; \ell, m)) = 2 \ell m - \ell - m$. -/
theorem internalEdges_gridRectFinset (x₀ y₀ : ℤ) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    internalEdges (gridRectFinset x₀ y₀ ℓ m) = 2 * ℓ * m - ℓ - m := by
  rw [internalEdges_def, (polyominoGraphGridRectIso x₀ y₀ ℓ m).card_edgeFinset_eq,
    card_edgeFinset_rectGridGraph hℓ hm]

/-- Exact exposed-boundary perimeter of a nonempty translated rectangle ($1 \le \ell$, $1 \le m$):
$\mathrm{perim}(R(x_0, y_0; \ell, m)) = 2(\ell + m)$. -/
theorem polyominoPerimeter_gridRectFinset (x₀ y₀ : ℤ) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    polyominoPerimeter (gridRectFinset x₀ y₀ ℓ m) = 2 * (ℓ + m) := by
  have hhand := two_mul_internalEdges_add_polyominoPerimeter (gridRectFinset x₀ y₀ ℓ m)
  rw [internalEdges_gridRectFinset x₀ y₀ hℓ hm, card_gridRectFinset, Nat.sub_sub] at hhand
  have hle : ℓ + m ≤ 2 * ℓ * m := by nlinarith
  have hmul : 2 * ℓ * m = 2 * (ℓ * m) := by ring
  omega

/-- For every $n \in \mathbb{N}$, the $n \times n$ square grid graph
`Combinatorics.Grid.rectGridGraph` $n\;n$ has $2 n (n - 1)$ edges. -/
@[simp, grind =]
theorem card_edgeFinset_rectGridGraph_sq (n : ℕ) :
    (rectGridGraph n n).edgeFinset.card = 2 * n * (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [← (polyominoGraphGridRectIso 0 0 0 0).card_edgeFinset_eq, ← internalEdges_def,
      gridRectFinset_zero_left, internalEdges_empty]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [card_edgeFinset_rectGridGraph hn1 hn1]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [Nat.add_sub_cancel, Nat.sub_sub]
    have h1 : 2 * (k + 1) * (k + 1) = 2 * (k + 1) * k + ((k + 1) + (k + 1)) := by ring
    omega

/-- For every $n \in \mathbb{N}$ and $x_0, y_0 \in \mathbb{Z}$, the $n \times n$ integer square
`Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;n\;n$ has $2 n (n - 1)$ internal edges. -/
@[simp, grind =]
theorem internalEdges_gridRectFinset_sq (x₀ y₀ : ℤ) (n : ℕ) :
    internalEdges (gridRectFinset x₀ y₀ n n) = 2 * n * (n - 1) := by
  rw [internalEdges_def, (polyominoGraphGridRectIso x₀ y₀ n n).card_edgeFinset_eq,
    card_edgeFinset_rectGridGraph_sq]

/-- For every $n \in \mathbb{N}$ and $x_0, y_0 \in \mathbb{Z}$, the $n \times n$ integer square
`Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;n\;n$ has exposed boundary perimeter $4 n$. -/
@[simp, grind =]
theorem polyominoPerimeter_gridRectFinset_sq (x₀ y₀ : ℤ) (n : ℕ) :
    polyominoPerimeter (gridRectFinset x₀ y₀ n n) = 4 * n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [gridRectFinset_zero_left, polyominoPerimeter_empty, mul_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [polyominoPerimeter_gridRectFinset x₀ y₀ hn1 hn1]; omega

/-- For every $n \in \mathbb{N}$, the $n \times n$ square grid graph
`Combinatorics.Grid.rectGridGraph` $n\;n$ has cyclomatic number $(n - 1)^2$ in $\mathbb{N}$
(equal to $0$ at $n = 0$ and $(n - 1)^2$ for $n \ge 1$). -/
@[simp, grind =]
theorem cyclomaticNumber_rectGridGraph_sq (n : ℕ) :
    (rectGridGraph n n).cyclomaticNumber = (n - 1) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr fun v ↦ Fin.elim0 v.1
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [(connected_rectGridGraph_of_pos hn1 hn1).cyclomaticNumber_eq,
      card_edgeFinset_rectGridGraph_sq, Fintype.card_prod, Fintype.card_fin]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [Nat.add_sub_cancel]
    have h1 : 2 * (k + 1) * k + 1 = (k + 1) * (k + 1) + k ^ 2 := by ring
    omega

/-- For every $n \in \mathbb{N}$ and $x_0, y_0 \in \mathbb{Z}$, the induced grid graph on the
$n \times n$ integer square `Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;n\;n$ has cyclomatic
number $(n - 1)^2$ in $\mathbb{N}$ (equal to $0$ at $n = 0$ and $(n - 1)^2$ for $n \ge 1$). -/
@[simp, grind =]
theorem cyclomaticNumber_polyominoGraph_gridRectFinset_sq (x₀ y₀ : ℤ) (n : ℕ) :
    (polyominoGraph (gridRectFinset x₀ y₀ n n)).cyclomaticNumber = (n - 1) ^ 2 := by
  rw [(polyominoGraphGridRectIso x₀ y₀ n n).cyclomaticNumber_eq, cyclomaticNumber_rectGridGraph_sq]

/-- The $1 \times 1$ square grid graph `Combinatorics.Grid.rectGridGraph` $1\;1$ has $1$ spanning
tree. -/
@[simp, grind =]
theorem spanningTreeCount_rectGridGraph_one : (rectGridGraph 1 1).spanningTreeCount = 1 := by
  have hconn : (rectGridGraph 1 1).Connected := connected_rectGridGraph
  have hacyc : (rectGridGraph 1 1).IsAcyclic :=
    SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp (by simp)
  exact SimpleGraph.IsTree.spanningTreeCount_eq_one ⟨hconn, hacyc⟩

/-- The $2 \times 2$ square grid graph `Combinatorics.Grid.rectGridGraph` $2\;2$ has $4$ spanning
trees. -/
@[simp, grind =]
theorem spanningTreeCount_rectGridGraph_two : (rectGridGraph 2 2).spanningTreeCount = 4 := by
  rw [rectGridGraph_eq_boxProd, SimpleGraph.spanningTreeCount_boxProd_pathGraph_two]

end GridRectangles

section SquareExtremality

/-- Connectedness of `Combinatorics.Grid.polyominoGraph` $S$ implies that $S$ is nonempty. -/
lemma nonempty_of_connected_polyominoGraph {S : Finset (ℤ × ℤ)}
    (hconn : (polyominoGraph S).Connected) : S.Nonempty := by
  obtain ⟨⟨u, hu⟩⟩ := hconn.nonempty
  exact ⟨u, hu⟩

/-- Connectedness of `Combinatorics.Grid.polyominoGraph` $S$ implies that `projX S` is nonempty. -/
lemma projX_nonempty_of_connected {S : Finset (ℤ × ℤ)}
    (hconn : (polyominoGraph S).Connected) : (projX S).Nonempty := by
  rw [projX_def]; exact (nonempty_of_connected_polyominoGraph hconn).image Prod.fst

/-- Connectedness of `Combinatorics.Grid.polyominoGraph` $S$ implies that `projY S` is nonempty. -/
lemma projY_nonempty_of_connected {S : Finset (ℤ × ℤ)}
    (hconn : (polyominoGraph S).Connected) : (projY S).Nonempty := by
  rw [projY_def]; exact (nonempty_of_connected_polyominoGraph hconn).image Prod.snd

private lemma mem_image_of_walk {S : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ)
    (hf : ∀ a b, gridGraphZ2.Adj a b → (f a - f b).natAbs ≤ 1) {u v : S}
    (w : (polyominoGraph S).Walk u v) {z : ℤ}
    (hz : min (f u.1) (f v.1) ≤ z ∧ z ≤ max (f u.1) (f v.1)) :
    z ∈ S.image f := by
  induction w with
  | @nil u =>
    have hzu : z = f u.1 := by simp at hz; omega
    exact hzu ▸ Finset.mem_image_of_mem f u.2
  | @cons u y v hadj p ih =>
    by_cases hzu : z = f u.1
    · exact hzu ▸ Finset.mem_image_of_mem f u.2
    · have hstep : (f u.1 - f y.1).natAbs ≤ 1 := hf u.1 y.1 (polyominoGraph_adj.mp hadj)
      rcases hz with ⟨hmin, hmax⟩
      rw [min_le_iff] at hmin
      rw [le_max_iff] at hmax
      exact ih ⟨min_le_iff.mpr (by omega), le_max_iff.mpr (by omega)⟩

/-- **Horizontal Projection Interval Theorem**: if the induced grid graph
`Combinatorics.Grid.polyominoGraph` $S$ is connected, then $\pi_X(S)$ equals the closed integer
interval $[x_{\min}, x_{\max}]$. -/
theorem projX_eq_Icc_of_connected {S : Finset (ℤ × ℤ)}
    (hconn : (polyominoGraph S).Connected) :
    projX S = Finset.Icc ((projX S).min' (projX_nonempty_of_connected hconn))
      ((projX S).max' (projX_nonempty_of_connected hconn)) := by
  set hX := projX_nonempty_of_connected hconn
  set xmin := (projX S).min' hX
  set xmax := (projX S).max' hX
  ext z
  rw [Finset.mem_Icc]
  refine ⟨fun hz ↦ ⟨Finset.min'_le _ z hz, Finset.le_max' _ z hz⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := mem_projX.mp (Finset.min'_mem (projX S) hX)
  obtain ⟨y₂, hy₂⟩ := mem_projX.mp (Finset.max'_mem (projX S) hX)
  obtain ⟨w⟩ := hconn ⟨(xmin, y₁), hy₁⟩ ⟨(xmax, y₂), hy₂⟩
  have hle : xmin ≤ xmax := Finset.min'_le _ xmax (Finset.max'_mem (projX S) hX)
  rw [projX_def]
  exact mem_image_of_walk Prod.fst (fun _ _ h ↦ by rw [gridGraphZ2_adj] at h; omega) w
    ⟨by simp [hle, h1], by simp [hle, h2]⟩

/-- **Vertical Projection Interval Theorem**: if the induced grid graph
`Combinatorics.Grid.polyominoGraph` $S$ is connected, then $\pi_Y(S)$ equals the closed integer
interval $[y_{\min}, y_{\max}]$. -/
theorem projY_eq_Icc_of_connected {S : Finset (ℤ × ℤ)}
    (hconn : (polyominoGraph S).Connected) :
    projY S = Finset.Icc ((projY S).min' (projY_nonempty_of_connected hconn))
      ((projY S).max' (projY_nonempty_of_connected hconn)) := by
  set hY := projY_nonempty_of_connected hconn
  set ymin := (projY S).min' hY
  set ymax := (projY S).max' hY
  ext z
  rw [Finset.mem_Icc]
  refine ⟨fun hz ↦ ⟨Finset.min'_le _ z hz, Finset.le_max' _ z hz⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := mem_projY.mp (Finset.min'_mem (projY S) hY)
  obtain ⟨x₂, hx₂⟩ := mem_projY.mp (Finset.max'_mem (projY S) hY)
  obtain ⟨w⟩ := hconn ⟨(x₁, ymin), hx₁⟩ ⟨(x₂, ymax), hx₂⟩
  have hle : ymin ≤ ymax := Finset.min'_le _ ymax (Finset.max'_mem (projY S) hY)
  rw [projY_def]
  exact mem_image_of_walk Prod.snd (fun _ _ h ↦ by rw [gridGraphZ2_adj] at h; omega) w
    ⟨by simp [hle, h1], by simp [hle, h2]⟩

/-- First link $4n \le 4\sqrt{wh}$ of the real exposed-boundary inequality chain for any finite
configuration $S \subseteq \mathbb{Z}^2$ with $|S| = n^2$, where $w = |\pi_X(S)|$ and
$h = |\pi_Y(S)|$. -/
theorem four_mul_le_four_mul_sqrt_card_proj {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hcard : S.card = n ^ 2) :
    (4 : ℝ) * n ≤ 4 * Real.sqrt (((projX S).card : ℝ) * ((projY S).card : ℝ)) := by
  have hle : (n : ℝ) ^ 2 ≤ ((projX S).card : ℝ) * ((projY S).card : ℝ) := by
    have h := card_le_card_projX_mul_card_projY S
    rw [hcard] at h
    exact_mod_cast h
  have hsqrt : (n : ℝ) ≤ Real.sqrt (((projX S).card : ℝ) * ((projY S).card : ℝ)) := by
    calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
      _ ≤ Real.sqrt (((projX S).card : ℝ) * ((projY S).card : ℝ)) := Real.sqrt_le_sqrt hle
  linarith

/-- Second link $4\sqrt{wh} \le 2w + 2h$ of the real exposed-boundary inequality chain for any
finite configuration $S \subseteq \mathbb{Z}^2$, where $w = |\pi_X(S)|$ and $h = |\pi_Y(S)|$. -/
theorem four_mul_sqrt_card_proj_le_two_mul_add (S : Finset (ℤ × ℤ)) :
    4 * Real.sqrt (((projX S).card : ℝ) * ((projY S).card : ℝ)) ≤
      2 * ((projX S).card : ℝ) + 2 * ((projY S).card : ℝ) := by
  set w : ℝ := ((projX S).card : ℝ)
  set h : ℝ := ((projY S).card : ℝ)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hsq : (2 * Real.sqrt (w * h)) ^ 2 = 4 * w * h := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hw hh)]; ring
  have hs : 0 ≤ Real.sqrt (w * h) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (w - h)]

/-- Third link $2w + 2h \le \mathrm{perim}(S)$ of the real exposed-boundary inequality chain for
any finite configuration $S \subseteq \mathbb{Z}^2$, where $w = |\pi_X(S)|$ and
$h = |\pi_Y(S)|$. -/
theorem two_mul_card_proj_add_le_polyominoPerimeter_real (S : Finset (ℤ × ℤ)) :
    2 * ((projX S).card : ℝ) + 2 * ((projY S).card : ℝ) ≤ (polyominoPerimeter S : ℝ) := by
  have h : (2 * ((projX S).card + (projY S).card) : ℝ) ≤ (polyominoPerimeter S : ℝ) := by
    exact_mod_cast two_mul_card_proj_le_polyominoPerimeter S
  linarith

/-- Natural-number projection sum bound $4n \le 2(|\pi_X(S)| + |\pi_Y(S)|)$ for any finite
configuration $S \subseteq \mathbb{Z}^2$ with $|S| = n^2$. -/
theorem four_mul_le_two_mul_card_proj_add {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hcard : S.card = n ^ 2) :
    4 * n ≤ 2 * ((projX S).card + (projY S).card) := by
  have h1 := four_mul_le_four_mul_sqrt_card_proj hcard
  have h2 := four_mul_sqrt_card_proj_le_two_mul_add S
  have h3 : ((4 * n : ℕ) : ℝ) ≤ ((2 * ((projX S).card + (projY S).card) : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h3

/-- Exposed-perimeter lower bound $4n \le \mathrm{perim}(S)$ for any finite configuration
$S \subseteq \mathbb{Z}^2$ with $|S| = n^2$. -/
theorem four_mul_le_polyominoPerimeter_of_card_sq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hcard : S.card = n ^ 2) :
    4 * n ≤ polyominoPerimeter S :=
  (four_mul_le_two_mul_card_proj_add hcard).trans (two_mul_card_proj_le_polyominoPerimeter S)

/-- **Square Internal-Edge Upper Bound**: every finite configuration $S \subseteq \mathbb{Z}^2$
with $|S| = n^2$ satisfies $e(S) \le 2 n (n - 1)$. -/
theorem internalEdges_le_two_mul_sq_of_card_sq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hcard : S.card = n ^ 2) :
    internalEdges S ≤ 2 * n * (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst hS; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hhand := two_mul_internalEdges_add_polyominoPerimeter S
    have hperim := four_mul_le_polyominoPerimeter_of_card_sq hcard
    rw [hcard] at hhand
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [Nat.add_sub_cancel]
    have h1 : 4 * (k + 1) ^ 2 = 2 * (2 * (k + 1) * k) + 4 * (k + 1) := by ring
    omega

/-- Signed integer upper bound $|E(\mathbb{Z}^2[S])| - |S| + 1 \le (n - 1)^2$ for any finite
configuration $S \subseteq \mathbb{Z}^2$ with $|S| = n^2$. -/
theorem intCast_edgeFinset_sub_card_add_one_le_sq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hcard : S.card = n ^ 2) :
    ((polyominoGraph S).edgeFinset.card : ℤ) - (S.card : ℤ) + 1 ≤ ((n : ℤ) - 1) ^ 2 := by
  rw [← internalEdges_def, hcard]
  rcases eq_or_ne n 0 with rfl | hn
  · have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst hS; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have he : (internalEdges S : ℤ) ≤ ((2 * n * (n - 1) : ℕ) : ℤ) := by
      exact_mod_cast internalEdges_le_two_mul_sq_of_card_sq hcard
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    push_cast at he ⊢
    rw [hsub] at he
    nlinarith

private lemma one_le_of_connected_of_card_sq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2) : 1 ≤ n := by
  have hpos : 0 < S.card := Finset.card_pos.mpr (nonempty_of_connected_polyominoGraph hconn)
  rw [hcard] at hpos
  by_contra hn0
  have hz : n = 0 := by omega
  simp [hz] at hpos

/-- **Square Cyclomatic-Number Upper Bound**: every finite configuration $S \subseteq \mathbb{Z}^2$
with $|S| = n^2$ whose induced grid graph `Combinatorics.Grid.polyominoGraph` $S$ is connected
satisfies $\rho(\mathbb{Z}^2[S]) \le (n - 1)^2$. -/
theorem cyclomaticNumber_polyominoGraph_le_sq_of_card_sq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2) :
    (polyominoGraph S).cyclomaticNumber ≤ (n - 1) ^ 2 := by
  have hn : 1 ≤ n := one_le_of_connected_of_card_sq hconn hcard
  have hcr := hconn.intCast_cyclomaticNumber
  rw [Fintype.card_coe] at hcr
  have hle := intCast_edgeFinset_sub_card_add_one_le_sq hcard
  rw [← hcr] at hle
  have hle' : ((polyominoGraph S).cyclomaticNumber : ℤ) ≤ (((n - 1) ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one]; exact hle
  exact_mod_cast hle'

/-- **Sharp Perimeter Square Characterization**: for any finite configuration $S \subseteq
\mathbb{Z}^2$ with $|S| = n^2$ whose induced grid graph is connected, $\mathrm{perim}(S) = 4n$
holds if and only if $S$ is a translated $n \times n$ integer square
`Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;n\;n$. -/
theorem polyominoPerimeter_eq_four_mul_iff {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2) :
    polyominoPerimeter S = 4 * n ↔ ∃ x₀ y₀ : ℤ, S = gridRectFinset x₀ y₀ n n := by
  constructor
  · intro hperim
    have hlow := four_mul_le_two_mul_card_proj_add hcard
    have hhigh := two_mul_card_proj_le_polyominoPerimeter S
    have hsum : (projX S).card + (projY S).card = 2 * n := by omega
    have hprod : n ^ 2 ≤ (projX S).card * (projY S).card := by
      simpa [hcard] using card_le_card_projX_mul_card_projY S
    have hsZ : ((projX S).card : ℤ) + ((projY S).card : ℤ) = 2 * (n : ℤ) := by exact_mod_cast hsum
    have hpZ : (n : ℤ) ^ 2 ≤ ((projX S).card : ℤ) * ((projY S).card : ℤ) := by exact_mod_cast hprod
    have hwZ : ((projX S).card : ℤ) = n := by
      nlinarith [sq_nonneg (((projX S).card : ℤ) - ((projY S).card : ℤ))]
    have hw : (projX S).card = n := Nat.cast_inj.mp hwZ
    have hh : (projY S).card = n := by omega
    have hS_prod : S = projX S ×ˢ projY S := by
      refine Finset.eq_of_subset_of_card_le (subset_projX_product_projY S) ?_
      rw [Finset.card_product, hw, hh, hcard, sq]
    set hX := projX_nonempty_of_connected hconn
    set hY := projY_nonempty_of_connected hconn
    set x₀ := (projX S).min' hX
    set x₁ := (projX S).max' hX
    set y₀ := (projY S).min' hY
    set y₁ := (projY S).max' hY
    have hx_eq : projX S = Finset.Icc x₀ x₁ := projX_eq_Icc_of_connected hconn
    have hy_eq : projY S = Finset.Icc y₀ y₁ := projY_eq_Icc_of_connected hconn
    have hx_le : x₀ ≤ x₁ := Finset.min'_le _ x₁ (Finset.max'_mem _ hX)
    have hy_le : y₀ ≤ y₁ := Finset.min'_le _ y₁ (Finset.max'_mem _ hY)
    have hx_card : (Finset.Icc x₀ x₁).card = n := hx_eq ▸ hw
    have hy_card : (Finset.Icc y₀ y₁).card = n := hy_eq ▸ hh
    rw [Int.card_Icc] at hx_card hy_card
    have hx_ico : Finset.Icc x₀ x₁ = Finset.Ico x₀ (x₀ + (n : ℤ)) := by
      ext z; rw [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hy_ico : Finset.Icc y₀ y₁ = Finset.Ico y₀ (y₀ + (n : ℤ)) := by
      ext z; rw [Finset.mem_Icc, Finset.mem_Ico]; omega
    exact ⟨x₀, y₀, by rw [hS_prod, hx_eq, hy_eq, hx_ico, hy_ico, ← gridRectFinset_def]⟩
  · rintro ⟨x₀, y₀, rfl⟩
    exact polyominoPerimeter_gridRectFinset_sq x₀ y₀ n

/-- **Sharp Internal-Edge Square Characterization**: for any finite configuration $S \subseteq
\mathbb{Z}^2$ with $|S| = n^2$ whose induced grid graph is connected, $e(S) = 2 n (n - 1)$ holds if
and only if $S$ is a translated $n \times n$ integer square `Combinatorics.Grid.gridRectFinset`
$x_0\;y_0\;n\;n$. -/
theorem internalEdges_eq_two_mul_sq_iff {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2) :
    internalEdges S = 2 * n * (n - 1) ↔ ∃ x₀ y₀ : ℤ, S = gridRectFinset x₀ y₀ n n := by
  rw [← polyominoPerimeter_eq_four_mul_iff hconn hcard]
  have hn : 1 ≤ n := one_le_of_connected_of_card_sq hconn hcard
  have hhand := two_mul_internalEdges_add_polyominoPerimeter S
  rw [hcard] at hhand
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have h1 : 4 * (k + 1) ^ 2 = 2 * (2 * (k + 1) * k) + 4 * (k + 1) := by ring
  omega

/-- **Sharp Cyclomatic-Number Square Characterization**: for any finite configuration $S \subseteq
\mathbb{Z}^2$ with $|S| = n^2$ whose induced grid graph is connected,
$\rho(\mathbb{Z}^2[S]) = (n - 1)^2$ holds if and only if $S$ is a translated $n \times n$ integer
square `Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;n\;n$. -/
theorem cyclomaticNumber_polyominoGraph_eq_sq_iff {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2) :
    (polyominoGraph S).cyclomaticNumber = (n - 1) ^ 2 ↔
      ∃ x₀ y₀ : ℤ, S = gridRectFinset x₀ y₀ n n := by
  rw [← internalEdges_eq_two_mul_sq_iff hconn hcard]
  have hn : 1 ≤ n := one_le_of_connected_of_card_sq hconn hcard
  have hcr := hconn.cyclomaticNumber_add_card_verts
  rw [Fintype.card_coe, hcard, ← internalEdges_def] at hcr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have h1 : k ^ 2 + (k + 1) ^ 2 = 2 * (k + 1) * k + 1 := by ring
  omega

/-- Any connected $n^2$-cell induced grid graph attaining $2 n (n - 1)$ internal edges is
isomorphic to `Combinatorics.Grid.rectGridGraph` $n\;n$. -/
theorem nonempty_iso_rectGridGraph_of_internalEdges_eq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2)
    (hedges : internalEdges S = 2 * n * (n - 1)) :
    Nonempty (polyominoGraph S ≃g rectGridGraph n n) := by
  obtain ⟨x₀, y₀, rfl⟩ := (internalEdges_eq_two_mul_sq_iff hconn hcard).mp hedges
  exact ⟨polyominoGraphGridRectIso x₀ y₀ n n⟩

/-- Any connected $n^2$-cell induced grid graph attaining cyclomatic number $(n - 1)^2$ is
isomorphic to `Combinatorics.Grid.rectGridGraph` $n\;n$. -/
theorem nonempty_iso_rectGridGraph_of_cyclomaticNumber_eq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2)
    (hcr : (polyominoGraph S).cyclomaticNumber = (n - 1) ^ 2) :
    Nonempty (polyominoGraph S ≃g rectGridGraph n n) := by
  obtain ⟨x₀, y₀, rfl⟩ := (cyclomaticNumber_polyominoGraph_eq_sq_iff hconn hcard).mp hcr
  exact ⟨polyominoGraphGridRectIso x₀ y₀ n n⟩

/-- Any connected $n^2$-cell induced grid graph attaining $2 n (n - 1)$ internal edges has the same
spanning-tree count as `Combinatorics.Grid.rectGridGraph` $n\;n$. -/
theorem spanningTreeCount_eq_of_internalEdges_eq {S : Finset (ℤ × ℤ)} {n : ℕ}
    (hconn : (polyominoGraph S).Connected) (hcard : S.card = n ^ 2)
    (hedges : internalEdges S = 2 * n * (n - 1)) :
    (polyominoGraph S).spanningTreeCount = (rectGridGraph n n).spanningTreeCount := by
  obtain ⟨e⟩ := nonempty_iso_rectGridGraph_of_internalEdges_eq hconn hcard hedges
  exact e.spanningTreeCount_eq

end SquareExtremality

section SpanningTreeConjecture

/-- Order-$n$ instance of the **Induced-Grid Spanning-Tree Maximization Conjecture**
(Procaccia and Tucker-Foltz, SODA 2022, pp. 3754–3771; Tapp, Electron. J. Combin. 31(1), 2024,
P1.26; Zhang, `arXiv:2605.23773v1`, 2026): every finite cell configuration $S \subseteq
\mathbb{Z}^2$ of cardinality $n^2$ whose induced grid graph `Combinatorics.Grid.polyominoGraph` $S$
is connected satisfies $\tau(\mathbb{Z}^2[S]) \le \tau(\Gamma_{n, n})$. -/
def InducedGridSpanningTreeConjectureAt (n : ℕ) : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    S.card = n ^ 2 →
      (polyominoGraph S).Connected →
        (polyominoGraph S).spanningTreeCount ≤ (rectGridGraph n n).spanningTreeCount

/-- Definitional unfolding of `Combinatorics.Grid.InducedGridSpanningTreeConjectureAt`. -/
lemma inducedGridSpanningTreeConjectureAt_def (n : ℕ) :
    InducedGridSpanningTreeConjectureAt n =
      (∀ S : Finset (ℤ × ℤ),
        S.card = n ^ 2 →
          (polyominoGraph S).Connected →
            (polyominoGraph S).spanningTreeCount ≤ (rectGridGraph n n).spanningTreeCount) := rfl

/-- Logical characterization of `Combinatorics.Grid.InducedGridSpanningTreeConjectureAt`. -/
@[simp, grind =]
lemma inducedGridSpanningTreeConjectureAt_iff (n : ℕ) :
    InducedGridSpanningTreeConjectureAt n ↔
      ∀ S : Finset (ℤ × ℤ),
        S.card = n ^ 2 →
          (polyominoGraph S).Connected →
            (polyominoGraph S).spanningTreeCount ≤ (rectGridGraph n n).spanningTreeCount :=
  Iff.rfl

/-- **Induced-Grid Spanning-Tree Maximization Conjecture** (Procaccia and Tucker-Foltz, SODA 2022,
pp. 3754–3771; Tapp, Electron. J. Combin. 31(1), 2024, P1.26; Zhang, `arXiv:2605.23773v1`, 2026):
for every integer $n \ge 1$ and every finite configuration $S \subseteq \mathbb{Z}^2$ with
$|S| = n^2$ whose induced grid graph $\mathbb{Z}^2[S]$ is connected, the number of spanning trees
satisfies $\tau(\mathbb{Z}^2[S]) \le \tau(\Gamma_{n, n})$. -/
def InducedGridSpanningTreeConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → InducedGridSpanningTreeConjectureAt n

/-- Definitional unfolding of `Combinatorics.Grid.InducedGridSpanningTreeConjecture`. -/
lemma inducedGridSpanningTreeConjecture_def :
    InducedGridSpanningTreeConjecture =
      (∀ n : ℕ, 1 ≤ n → InducedGridSpanningTreeConjectureAt n) := rfl

/-- Logical characterization of `Combinatorics.Grid.InducedGridSpanningTreeConjecture`. -/
@[simp, grind =]
lemma inducedGridSpanningTreeConjecture_iff :
    InducedGridSpanningTreeConjecture ↔
      ∀ n : ℕ, 1 ≤ n → InducedGridSpanningTreeConjectureAt n := Iff.rfl

/-- Conditional extremality corollary: if `Combinatorics.Grid.InducedGridSpanningTreeConjectureAt`
$n$ holds for $1 \le n$, then `(rectGridGraph n n).spanningTreeCount` is the greatest element of
the set of spanning-tree counts across all $n^2$-ominoes in $\mathbb{Z}^2$, attained by
`Combinatorics.Grid.gridRectFinset` $0\;0\;n\;n$. -/
theorem InducedGridSpanningTreeConjectureAt.isGreatest_spanningTreeCount {n : ℕ} (hn : 1 ≤ n)
    (hconj : InducedGridSpanningTreeConjectureAt n) :
    IsGreatest
      ((fun S : Finset (ℤ × ℤ) ↦ (polyominoGraph S).spanningTreeCount) ''
        {S | IsNOmino (n ^ 2) S})
      (rectGridGraph n n).spanningTreeCount := by
  refine ⟨⟨gridRectFinset 0 0 n n, ⟨isPolyomino_gridRectFinset 0 0 hn hn, ?_⟩,
      spanningTreeCount_polyominoGraph_gridRectFinset 0 0 n n⟩, ?_⟩
  · rw [card_gridRectFinset, sq]
  · rintro _ ⟨S, hS, rfl⟩
    exact hconj S hS.card_eq hS.isPolyomino.connected

/-- Conditional global extremality corollary: under
`Combinatorics.Grid.InducedGridSpanningTreeConjecture`, for every $1 \le n$,
`(rectGridGraph n n).spanningTreeCount` is the greatest spanning-tree count over all $n^2$-ominoes
in $\mathbb{Z}^2$. -/
theorem InducedGridSpanningTreeConjecture.isGreatest_spanningTreeCount
    (hconj : InducedGridSpanningTreeConjecture) {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest
      ((fun S : Finset (ℤ × ℤ) ↦ (polyominoGraph S).spanningTreeCount) ''
        {S | IsNOmino (n ^ 2) S})
      (rectGridGraph n n).spanningTreeCount :=
  (hconj n hn).isGreatest_spanningTreeCount hn

/-- Unconditional $n = 0$ base case of
`Combinatorics.Grid.InducedGridSpanningTreeConjectureAt` (vacuously true since no connected graph
has $0$ vertices). -/
theorem inducedGridSpanningTreeConjectureAt_zero :
    InducedGridSpanningTreeConjectureAt 0 := by
  intro S hcard hconn
  exact False.elim (Nat.not_le_of_gt (one_le_of_connected_of_card_sq hconn hcard) (Nat.zero_le 0))

/-- Unconditional $n = 1$ base case of
`Combinatorics.Grid.InducedGridSpanningTreeConjectureAt`: every $1$-cell polyomino has $1$ spanning
tree, matching `Combinatorics.Grid.rectGridGraph` $1\;1$. -/
theorem inducedGridSpanningTreeConjectureAt_one :
    InducedGridSpanningTreeConjectureAt 1 := by
  intro S hcard hconn
  have he0 : internalEdges S = 2 * 1 * (1 - 1) :=
    Nat.eq_zero_of_le_zero (internalEdges_le_two_mul_sq_of_card_sq hcard)
  exact (spanningTreeCount_eq_of_internalEdges_eq hconn hcard he0).le

/-- Unconditional $n = 2$ base case of
`Combinatorics.Grid.InducedGridSpanningTreeConjectureAt`: every connected $4$-cell induced grid
graph has cyclomatic number at most $1$, hence is either a tree ($\tau = 1 \le 4$) or a translated
$2 \times 2$ square ($\tau = 4$). -/
theorem inducedGridSpanningTreeConjectureAt_two :
    InducedGridSpanningTreeConjectureAt 2 := by
  intro S hcard hconn
  have hle : (polyominoGraph S).cyclomaticNumber ≤ 1 := by
    simpa using cyclomaticNumber_polyominoGraph_le_sq_of_card_sq hconn hcard
  rcases (by omega :
      (polyominoGraph S).cyclomaticNumber = 0 ∨ (polyominoGraph S).cyclomaticNumber = 1) with
    hcr0 | hcr1
  · have hacyc : (polyominoGraph S).IsAcyclic :=
      SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hcr0
    have htree : (polyominoGraph S).IsTree := ⟨hconn, hacyc⟩
    rw [htree.spanningTreeCount_eq_one, spanningTreeCount_rectGridGraph_two]; omega
  · obtain ⟨e⟩ :=
      nonempty_iso_rectGridGraph_of_cyclomaticNumber_eq hconn hcard (by simpa using hcr1)
    exact e.spanningTreeCount_eq.le

end SpanningTreeConjecture

section SharpnessWitnesses

/-- The canonical $4$-cell $L$-tetromino $\{(0, 0), (1, 0), (2, 0), (0, 1)\} \subseteq
\mathbb{Z}^2$, witnessing a connected $2^2$-cell configuration with strictly fewer internal edges,
strictly smaller cyclomatic number, and strictly fewer spanning trees than the $2 \times 2$
square. -/
def lTetromino : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (0, 1)}

/-- Definitional unfolding of `Combinatorics.Grid.lTetromino`. -/
lemma lTetromino_def : lTetromino = {(0, 0), (1, 0), (2, 0), (0, 1)} := rfl

private lemma lTetromino_eq_inserts :
    lTetromino = insert (2, 0) (insert (1, 0) (insert (0, 0) {(0, 1)})) := by
  ext u; simp only [lTetromino_def, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- `Combinatorics.Grid.lTetromino` has cardinality $4 = 2^2$. -/
@[simp, grind =]
lemma card_lTetromino : lTetromino.card = 4 := by rw [lTetromino_def]; decide

/-- `Combinatorics.Grid.lTetromino` is a connected polyomino. -/
theorem isPolyomino_lTetromino : IsPolyomino lTetromino := by
  rw [lTetromino_eq_inserts]
  have h1 : IsPolyomino (insert (0, 0) {(0, 1)}) :=
    (isPolyomino_singleton (0, 1)).insert_of_adj (Finset.mem_singleton_self _)
      (gridGraphZ2_adj_sub_one_snd 0 1).symm
  have h2 : IsPolyomino (insert (1, 0) (insert (0, 0) {(0, 1)})) :=
    h1.insert_of_adj (Finset.mem_insert_self _ _) (gridGraphZ2_adj_add_one_fst 0 0).symm
  exact h2.insert_of_adj (Finset.mem_insert_self _ _) (gridGraphZ2_adj_add_one_fst 1 0).symm

/-- The induced grid graph on `Combinatorics.Grid.lTetromino` is connected. -/
theorem connected_polyominoGraph_lTetromino : (polyominoGraph lTetromino).Connected :=
  isPolyomino_lTetromino.connected

/-- `Combinatorics.Grid.lTetromino` has $3$ internal edges (strictly less than $2 \cdot 2 \cdot 1 =
4$). -/
@[simp, grind =]
theorem internalEdges_lTetromino : internalEdges lTetromino = 3 := by
  rw [lTetromino_eq_inserts]
  have hm0 : ((0 : ℤ), (0 : ℤ)) ∉ ({(0, 1)} : Finset (ℤ × ℤ)) := by decide
  have hm1 : ((1 : ℤ), (0 : ℤ)) ∉ (insert (0, 0) {(0, 1)} : Finset (ℤ × ℤ)) := by decide
  have hm2 : ((2 : ℤ), (0 : ℤ)) ∉
      (insert (1, 0) (insert (0, 0) {(0, 1)}) : Finset (ℤ × ℤ)) := by decide
  have h0 : internalEdges {(0, 1)} = 0 := by
    simpa using internalEdges_insert (P := ∅) (v := (0, 1)) (Finset.notMem_empty _)
  rw [internalEdges_insert hm2, internalEdges_insert hm1, internalEdges_insert hm0, h0]
  decide

/-- `Combinatorics.Grid.lTetromino` has exposed perimeter $10$ (strictly greater than $4 \cdot 2 =
8$). -/
@[simp, grind =]
theorem polyominoPerimeter_lTetromino : polyominoPerimeter lTetromino = 10 := by
  have h := two_mul_internalEdges_add_polyominoPerimeter lTetromino
  rw [internalEdges_lTetromino, card_lTetromino] at h; omega

/-- The induced grid graph on `Combinatorics.Grid.lTetromino` has cyclomatic number $0$. -/
@[simp, grind =]
theorem cyclomaticNumber_polyominoGraph_lTetromino :
    (polyominoGraph lTetromino).cyclomaticNumber = 0 := by
  rw [connected_polyominoGraph_lTetromino.cyclomaticNumber_eq, ← internalEdges_def,
    internalEdges_lTetromino, Fintype.card_coe, card_lTetromino]

/-- The induced grid graph on `Combinatorics.Grid.lTetromino` is a tree. -/
theorem isTree_polyominoGraph_lTetromino : (polyominoGraph lTetromino).IsTree :=
  ⟨connected_polyominoGraph_lTetromino,
    SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp
      cyclomaticNumber_polyominoGraph_lTetromino⟩

/-- The induced grid graph on `Combinatorics.Grid.lTetromino` has exactly $1$ spanning tree. -/
@[simp, grind =]
theorem spanningTreeCount_polyominoGraph_lTetromino :
    (polyominoGraph lTetromino).spanningTreeCount = 1 :=
  isTree_polyominoGraph_lTetromino.spanningTreeCount_eq_one

/-- `Combinatorics.Grid.lTetromino` has strictly fewer spanning trees ($1$) than the $2 \times 2$
square grid graph `Combinatorics.Grid.rectGridGraph` $2\;2$ ($4$). -/
theorem spanningTreeCount_lTetromino_lt_rectGridGraph_two :
    (polyominoGraph lTetromino).spanningTreeCount < (rectGridGraph 2 2).spanningTreeCount := by
  rw [spanningTreeCount_polyominoGraph_lTetromino, spanningTreeCount_rectGridGraph_two]; omega

/-- `Combinatorics.Grid.lTetromino` is not equal to any translated $2 \times 2$ square
`Combinatorics.Grid.gridRectFinset` $x_0\;y_0\;2\;2$. -/
theorem not_exists_gridRectFinset_eq_lTetromino :
    ¬ ∃ x₀ y₀ : ℤ, lTetromino = gridRectFinset x₀ y₀ 2 2 := by
  rw [← internalEdges_eq_two_mul_sq_iff connected_polyominoGraph_lTetromino card_lTetromino,
    internalEdges_lTetromino]; omega

/-- The disconnected two-cell configuration $\{(0, 0), (2, 0)\} \subseteq \mathbb{Z}^2$ has a
disconnected induced grid graph. -/
theorem not_connected_polyominoGraph_disconnected_pair :
    ¬ (polyominoGraph {(0, 0), (2, 0)}).Connected := fun hconn ↦
  not_isPolyomino_disconnected_pair ⟨by simp, hconn⟩

/-- The horizontal projection of the disconnected pair $\{(0, 0), (2, 0)\}$ is $\{0, 2\}$. -/
lemma projX_disconnected_pair : projX ({(0, 0), (2, 0)} : Finset (ℤ × ℤ)) = {0, 2} := by
  rw [projX_def]; decide

/-- Sharpness of the connectedness hypothesis in `Combinatorics.Grid.projX_eq_Icc_of_connected`:
the disconnected two-cell configuration $\{(0, 0), (2, 0)\} \subseteq \mathbb{Z}^2$ has horizontal
projection $\{0, 2\}$, which is not equal to any closed integer interval $[a, b]$. -/
theorem not_exists_Icc_eq_projX_disconnected_pair :
    ¬ ∃ a b : ℤ, projX ({(0, 0), (2, 0)} : Finset (ℤ × ℤ)) = Finset.Icc a b := by
  rintro ⟨a, b, hab⟩
  rw [projX_disconnected_pair] at hab
  have h0 : (0 : ℤ) ∈ Finset.Icc a b := hab ▸ by simp
  have h2 : (2 : ℤ) ∈ Finset.Icc a b := hab ▸ by simp
  rw [Finset.mem_Icc] at h0 h2
  have h1 : (1 : ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← hab] at h1
  simp at h1

end SharpnessWitnesses

end Combinatorics.Grid
