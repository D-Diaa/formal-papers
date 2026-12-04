module

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Finite Rectangular Grid Graphs, Directional Step Balance, and Manhattan Metric

This module develops the combinatorial, directional-walk, coloring, connectedness, and exact
shortest-path metric theory of finite rectangular grid graphs $\Gamma_{m, n}$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$.

## Main declarations
- `Combinatorics.Grid.rectGridDist`, `Combinatorics.Grid.rectGridGraph`: Manhattan ($\ell_1$)
  distance on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ and the finite rectangular grid graph with
  unit $\ell_1$-step adjacency.
- `Combinatorics.Grid.rectGridSwapIso`, `Combinatorics.Grid.rectGridToZ2Embedding`,
  `Combinatorics.Grid.rectGridGraph_eq_boxProd`, `Combinatorics.Grid.rectGridIsoBoxProd`:
  transpose graph isomorphism, canonical graph embedding into `Combinatorics.Grid.gridGraphZ2`,
  and Cartesian box-product identification with `SimpleGraph.pathGraph` factors.
- `Combinatorics.Grid.IsUpStep`, `Combinatorics.Grid.IsDownStep`,
  `Combinatorics.Grid.IsLeftStep`, `Combinatorics.Grid.IsRightStep`,
  `Combinatorics.Grid.upStepCount`, `Combinatorics.Grid.downStepCount`,
  `Combinatorics.Grid.leftStepCount`, `Combinatorics.Grid.rightStepCount`: directional step
  predicates and walk step counters on `Combinatorics.Grid.rectGridGraph`, walk length
  decomposition (`Combinatorics.Grid.walk_length_eq_stepCounts`), displacement identities
  (`Combinatorics.Grid.fst_add_downStepCount_eq`, `Combinatorics.Grid.snd_add_rightStepCount_eq`),
  and closed-walk balance and parity (`Combinatorics.Grid.upStepCount_eq_downStepCount_of_closed`,
  `Combinatorics.Grid.leftStepCount_eq_rightStepCount_of_closed`,
  `Combinatorics.Grid.even_length_of_closed_walk`).
- `Combinatorics.Grid.rectGridParity`, `Combinatorics.Grid.rectGridColoring`,
  `Combinatorics.Grid.isBipartite_rectGridGraph`,
  `Combinatorics.Grid.isBipartiteWith_rectGridGraph`,
  `Combinatorics.Grid.chromaticNumber_rectGridGraph_of_one_lt`,
  `Combinatorics.Grid.connected_rectGridGraph`, `Combinatorics.Grid.rectGridGraph_dist`,
  `Combinatorics.Grid.rectGridGraph_edist`: checkerboard $2$-coloring, bipartiteness, chromatic
  number, connectedness, and exact shortest-path Manhattan metric.
-/

@[expose] public section

namespace Combinatorics.Grid

section RectGridBridges

/-- The Manhattan ($\ell_1$) distance $|u_1 - v_1| + |u_2 - v_2|$ between two cells
$u = (u_1, u_2)$ and $v = (v_1, v_2)$ of the $m \times n$ rectangular grid
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def rectGridDist {m n : ℕ} (u v : Fin m × Fin n) : ℕ :=
  ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs

/-- Definitional unfolding of `Combinatorics.Grid.rectGridDist`. -/
lemma rectGridDist_def {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist u v = ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs := rfl

/-- Reflexivity of `Combinatorics.Grid.rectGridDist`. -/
@[simp, grind =] lemma rectGridDist_self {m n : ℕ} (u : Fin m × Fin n) :
    rectGridDist u u = 0 := by simp [rectGridDist_def]

/-- `Combinatorics.Grid.rectGridDist` vanishes if and only if the two cells are equal. -/
@[simp, grind =] lemma rectGridDist_eq_zero {m n : ℕ} {u v : Fin m × Fin n} :
    rectGridDist u v = 0 ↔ u = v := by
  rw [rectGridDist_def, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]; omega

/-- Symmetry of Manhattan distance on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
lemma rectGridDist_comm {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist u v = rectGridDist v u := by
  rw [rectGridDist_def, rectGridDist_def]; omega

/-- Triangle inequality for Manhattan distance on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
lemma rectGridDist_triangle {m n : ℕ} (u v w : Fin m × Fin n) :
    rectGridDist u w ≤ rectGridDist u v + rectGridDist v w := by
  rw [rectGridDist_def, rectGridDist_def, rectGridDist_def]; omega

/-- Coordinate swap preserves `Combinatorics.Grid.rectGridDist`. -/
@[simp, grind =] lemma rectGridDist_swap {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist u.swap v.swap = rectGridDist u v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  rw [rectGridDist_def, rectGridDist_def, Prod.swap_prod_mk, Prod.swap_prod_mk]
  dsimp only
  omega

/-- The finite $m \times n$ rectangular grid graph on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$,
in which two cells $u$ and $v$ are adjacent if and only if
`Combinatorics.Grid.rectGridDist` $u$ $v = 1$. -/
def rectGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v := rectGridDist u v = 1
  symm := ⟨fun u v h ↦ (rectGridDist_comm v u).trans h⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of `Combinatorics.Grid.rectGridGraph`. -/
lemma rectGridGraph_def (m n : ℕ) :
    rectGridGraph m n =
      { Adj := fun u v ↦ rectGridDist u v = 1
        symm := ⟨fun u v h ↦ (rectGridDist_comm v u).trans h⟩
        loopless := ⟨fun u h ↦ by simp at h⟩ } := rfl

/-- Adjacency in `Combinatorics.Grid.rectGridGraph` is unit Manhattan distance. -/
@[simp, grind =] lemma rectGridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔ rectGridDist u v = 1 := Iff.rfl

/- Global `DecidableRel` instance on `(rectGridGraph m n).Adj` is safe because it is keyed on the
irreducible project constant `rectGridGraph` and cannot create typeclass diamonds. -/
/-- Adjacency in `Combinatorics.Grid.rectGridGraph` is decidable. -/
instance instDecidableRelRectGridGraphAdj (m n : ℕ) :
    DecidableRel (rectGridGraph m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (rectGridDist u v = 1))

/-- Two grid cells have Manhattan distance $1$ if and only if they lie in the same row with
consecutive column indices or in the same column with consecutive row indices. -/
lemma rectGridDist_eq_one_iff {m n : ℕ} {u v : Fin m × Fin n} :
    rectGridDist u v = 1 ↔
      (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
        (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) := by
  rw [rectGridDist_def, Fin.ext_iff, Fin.ext_iff]; omega

/-- Coordinate characterization of adjacency in `Combinatorics.Grid.rectGridGraph`: two cells are
adjacent if and only if they share a row with consecutive columns or share a column with
consecutive rows. -/
lemma rectGridGraph_adj_iff {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔
      (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
        (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) :=
  rectGridDist_eq_one_iff

/-- Transpose graph isomorphism $(u_1, u_2) \mapsto (u_2, u_1)$ between
`Combinatorics.Grid.rectGridGraph` $m$ $n$ and `Combinatorics.Grid.rectGridGraph` $n$ $m$. -/
def rectGridSwapIso (m n : ℕ) : rectGridGraph m n ≃g rectGridGraph n m where
  toEquiv := Equiv.prodComm (Fin m) (Fin n)
  map_rel_iff' {u v} := by simp [Equiv.prodComm_apply]

/-- The underlying equivalence of `Combinatorics.Grid.rectGridSwapIso` is `Equiv.prodComm`. -/
lemma rectGridSwapIso_def (m n : ℕ) :
    (rectGridSwapIso m n).toEquiv = Equiv.prodComm (Fin m) (Fin n) := rfl

/-- Forward action of `Combinatorics.Grid.rectGridSwapIso`: coordinate swap. -/
@[simp, grind =] lemma rectGridSwapIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridSwapIso m n u = u.swap := rfl

/-- Inverse action of `Combinatorics.Grid.rectGridSwapIso`: coordinate swap. -/
@[simp, grind =] lemma rectGridSwapIso_symm_apply {m n : ℕ} (v : Fin n × Fin m) :
    (rectGridSwapIso m n).symm v = v.swap := rfl

/-- The inverse of `Combinatorics.Grid.rectGridSwapIso` $m$ $n$ is
`Combinatorics.Grid.rectGridSwapIso` $n$ $m$. -/
@[simp, grind =] lemma rectGridSwapIso_symm (m n : ℕ) :
    (rectGridSwapIso m n).symm = rectGridSwapIso n m := rfl

/-- Compatibility of `Combinatorics.Grid.rectGridDist` with integer coordinate inclusion into
$\mathbb{Z} \times \mathbb{Z}$. -/
lemma rectGridDist_coe_int {m n : ℕ} (u v : Fin m × Fin n) :
    ((u.1 : ℤ) - (v.1 : ℤ)).natAbs + ((u.2 : ℤ) - (v.2 : ℤ)).natAbs = rectGridDist u v := rfl

/-- Canonical graph embedding $(u_1, u_2) \mapsto (u_1, u_2) \in \mathbb{Z} \times \mathbb{Z}$ of
`Combinatorics.Grid.rectGridGraph` $m$ $n$ into `Combinatorics.Grid.gridGraphZ2`. -/
def rectGridToZ2Embedding (m n : ℕ) : rectGridGraph m n ↪g gridGraphZ2 where
  toEmbedding :=
    { toFun := fun u ↦ ((u.1 : ℤ), (u.2 : ℤ))
      inj' := by
        intro u v h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)) }
  map_rel_iff' {u v} := by
    rw [Function.Embedding.coeFn_mk, gridGraphZ2_adj, rectGridGraph_adj, rectGridDist_def]

/-- Definitional unfolding of the underlying map of `Combinatorics.Grid.rectGridToZ2Embedding`. -/
lemma rectGridToZ2Embedding_def (m n : ℕ) :
    (rectGridToZ2Embedding m n : Fin m × Fin n → ℤ × ℤ) =
      fun u ↦ ((u.1 : ℤ), (u.2 : ℤ)) := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.rectGridToZ2Embedding`. -/
@[simp, grind =] lemma rectGridToZ2Embedding_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridToZ2Embedding m n u = ((u.1 : ℤ), (u.2 : ℤ)) := rfl

/-- `Combinatorics.Grid.rectGridGraph` $m$ $n$ coincides with the Cartesian box product
`SimpleGraph.boxProd` of `SimpleGraph.pathGraph` $m$ and `SimpleGraph.pathGraph` $n$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
theorem rectGridGraph_eq_boxProd (m n : ℕ) :
    rectGridGraph m n =
      SimpleGraph.boxProd (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) := by
  ext u v
  rw [rectGridGraph_adj_iff, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    SimpleGraph.pathGraph_adj]
  tauto

/-- Canonical identity graph isomorphism between `Combinatorics.Grid.rectGridGraph` $m$ $n$ and
the Cartesian box product of `SimpleGraph.pathGraph` $m$ and `SimpleGraph.pathGraph` $n$. -/
def rectGridIsoBoxProd (m n : ℕ) :
    rectGridGraph m n ≃g
      SimpleGraph.boxProd (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) where
  toEquiv := Equiv.refl (Fin m × Fin n)
  map_rel_iff' {u v} := by simp only [Equiv.refl_apply, ← rectGridGraph_eq_boxProd]

/-- The underlying equivalence of `Combinatorics.Grid.rectGridIsoBoxProd` is `Equiv.refl`. -/
lemma rectGridIsoBoxProd_def (m n : ℕ) :
    (rectGridIsoBoxProd m n).toEquiv = Equiv.refl (Fin m × Fin n) := rfl

/-- Forward action of `Combinatorics.Grid.rectGridIsoBoxProd`. -/
@[simp, grind =] lemma rectGridIsoBoxProd_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridIsoBoxProd m n u = u := rfl

/-- Inverse action of `Combinatorics.Grid.rectGridIsoBoxProd`. -/
@[simp, grind =] lemma rectGridIsoBoxProd_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (rectGridIsoBoxProd m n).symm u = u := rfl

end RectGridBridges

section DirectionalSteps

/-- Predicate asserting that $(u, v)$ is a unit upward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($v_1 + 1 = u_1$ and $v_2 = u_2$). -/
def IsUpStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (v.1 : ℕ) + 1 = u.1 ∧ v.2 = u.2

/-- Predicate asserting that $(u, v)$ is a unit downward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($u_1 + 1 = v_1$ and $v_2 = u_2$). -/
def IsDownStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 : ℕ) + 1 = v.1 ∧ v.2 = u.2

/-- Predicate asserting that $(u, v)$ is a unit leftward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($v_1 = u_1$ and $v_2 + 1 = u_2$). -/
def IsLeftStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  v.1 = u.1 ∧ (v.2 : ℕ) + 1 = u.2

/-- Predicate asserting that $(u, v)$ is a unit rightward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($v_1 = u_1$ and $u_2 + 1 = v_2$). -/
def IsRightStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  v.1 = u.1 ∧ (u.2 : ℕ) + 1 = v.2

/-- Coordinate characterization of `Combinatorics.Grid.IsUpStep`. -/
@[simp, grind =] lemma isUpStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsUpStep u v ↔ (v.1 : ℕ) + 1 = u.1 ∧ v.2 = u.2 := Iff.rfl

/-- Coordinate characterization of `Combinatorics.Grid.IsDownStep`. -/
@[simp, grind =] lemma isDownStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsDownStep u v ↔ (u.1 : ℕ) + 1 = v.1 ∧ v.2 = u.2 := Iff.rfl

/-- Coordinate characterization of `Combinatorics.Grid.IsLeftStep`. -/
@[simp, grind =] lemma isLeftStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsLeftStep u v ↔ v.1 = u.1 ∧ (v.2 : ℕ) + 1 = u.2 := Iff.rfl

/-- Coordinate characterization of `Combinatorics.Grid.IsRightStep`. -/
@[simp, grind =] lemma isRightStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsRightStep u v ↔ v.1 = u.1 ∧ (u.2 : ℕ) + 1 = v.2 := Iff.rfl

/- Global `Decidable` instances on directional step predicates are safe because each is keyed on
its dedicated irreducible predicate in `Combinatorics.Grid`. -/
/-- Decidability of `Combinatorics.Grid.IsUpStep`. -/
instance instDecidableIsUpStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsUpStep u v) :=
  inferInstanceAs (Decidable ((v.1 : ℕ) + 1 = u.1 ∧ v.2 = u.2))

/-- Decidability of `Combinatorics.Grid.IsDownStep`. -/
instance instDecidableIsDownStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsDownStep u v) :=
  inferInstanceAs (Decidable ((u.1 : ℕ) + 1 = v.1 ∧ v.2 = u.2))

/-- Decidability of `Combinatorics.Grid.IsLeftStep`. -/
instance instDecidableIsLeftStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsLeftStep u v) :=
  inferInstanceAs (Decidable (v.1 = u.1 ∧ (v.2 : ℕ) + 1 = u.2))

/-- Decidability of `Combinatorics.Grid.IsRightStep`. -/
instance instDecidableIsRightStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsRightStep u v) :=
  inferInstanceAs (Decidable (v.1 = u.1 ∧ (u.2 : ℕ) + 1 = v.2))

/-- Reversing the endpoints exchanges `Combinatorics.Grid.IsUpStep` and
`Combinatorics.Grid.IsDownStep`. -/
lemma isUpStep_symm_iff {m n : ℕ} {u v : Fin m × Fin n} : IsUpStep v u ↔ IsDownStep u v := by
  simp [eq_comm]

/-- Reversing the endpoints exchanges `Combinatorics.Grid.IsLeftStep` and
`Combinatorics.Grid.IsRightStep`. -/
lemma isLeftStep_symm_iff {m n : ℕ} {u v : Fin m × Fin n} : IsLeftStep v u ↔ IsRightStep u v := by
  simp [eq_comm]

/-- Swapping coordinates turns `Combinatorics.Grid.IsUpStep` into
`Combinatorics.Grid.IsLeftStep`. -/
lemma isUpStep_swap_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsUpStep u.swap v.swap ↔ IsLeftStep u v := by simp [and_comm]

/-- Swapping coordinates turns `Combinatorics.Grid.IsDownStep` into
`Combinatorics.Grid.IsRightStep`. -/
lemma isDownStep_swap_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsDownStep u.swap v.swap ↔ IsRightStep u v := by simp [and_comm]

/-- Irreflexivity of `Combinatorics.Grid.IsUpStep`. -/
lemma not_isUpStep_self {m n : ℕ} (u : Fin m × Fin n) : ¬ IsUpStep u u := by simp

/-- Irreflexivity of `Combinatorics.Grid.IsDownStep`. -/
lemma not_isDownStep_self {m n : ℕ} (u : Fin m × Fin n) : ¬ IsDownStep u u := by simp

/-- Irreflexivity of `Combinatorics.Grid.IsLeftStep`. -/
lemma not_isLeftStep_self {m n : ℕ} (u : Fin m × Fin n) : ¬ IsLeftStep u u := by simp

/-- Irreflexivity of `Combinatorics.Grid.IsRightStep`. -/
lemma not_isRightStep_self {m n : ℕ} (u : Fin m × Fin n) : ¬ IsRightStep u u := by simp

/-- An upward step is not a downward step. -/
lemma IsUpStep.not_isDownStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    ¬ IsDownStep u v := by simp only [isUpStep_iff, isDownStep_iff] at h ⊢; omega

/-- An upward step is not a leftward step. -/
lemma IsUpStep.not_isLeftStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    ¬ IsLeftStep u v := by simp only [isUpStep_iff, isLeftStep_iff, Fin.ext_iff] at h ⊢; omega

/-- An upward step is not a rightward step. -/
lemma IsUpStep.not_isRightStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    ¬ IsRightStep u v := by simp only [isUpStep_iff, isRightStep_iff, Fin.ext_iff] at h ⊢; omega

/-- A downward step is not an upward step. -/
lemma IsDownStep.not_isUpStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsDownStep u v) :
    ¬ IsUpStep u v := fun hu ↦ hu.not_isDownStep h

/-- A downward step is not a leftward step. -/
lemma IsDownStep.not_isLeftStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsDownStep u v) :
    ¬ IsLeftStep u v := by simp only [isDownStep_iff, isLeftStep_iff, Fin.ext_iff] at h ⊢; omega

/-- A downward step is not a rightward step. -/
lemma IsDownStep.not_isRightStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsDownStep u v) :
    ¬ IsRightStep u v := by simp only [isDownStep_iff, isRightStep_iff, Fin.ext_iff] at h ⊢; omega

/-- A leftward step is not an upward step. -/
lemma IsLeftStep.not_isUpStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    ¬ IsUpStep u v := fun hu ↦ hu.not_isLeftStep h

/-- A leftward step is not a downward step. -/
lemma IsLeftStep.not_isDownStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    ¬ IsDownStep u v := fun hd ↦ hd.not_isLeftStep h

/-- A leftward step is not a rightward step. -/
lemma IsLeftStep.not_isRightStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    ¬ IsRightStep u v := by simp only [isLeftStep_iff, isRightStep_iff] at h ⊢; omega

/-- A rightward step is not an upward step. -/
lemma IsRightStep.not_isUpStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsRightStep u v) :
    ¬ IsUpStep u v := fun hu ↦ hu.not_isRightStep h

/-- A rightward step is not a downward step. -/
lemma IsRightStep.not_isDownStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsRightStep u v) :
    ¬ IsDownStep u v := fun hd ↦ hd.not_isRightStep h

/-- A rightward step is not a leftward step. -/
lemma IsRightStep.not_isLeftStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsRightStep u v) :
    ¬ IsLeftStep u v := fun hl ↦ hl.not_isRightStep h

/-- Every upward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsUpStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inr ⟨h.2.symm, Or.inr h.1⟩)

/-- Every downward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsDownStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsDownStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inr ⟨h.2.symm, Or.inl h.1⟩)

/-- Every leftward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsLeftStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inl ⟨h.1.symm, Or.inr h.2⟩)

/-- Every rightward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsRightStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsRightStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inl ⟨h.1.symm, Or.inl h.2⟩)

/-- Exact directional partition of adjacency in `Combinatorics.Grid.rectGridGraph`: two cells are
adjacent if and only if the step $(u, v)$ is upward, downward, leftward, or rightward. -/
theorem rectGridGraph_adj_iff_step {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔
      IsUpStep u v ∨ IsDownStep u v ∨ IsLeftStep u v ∨ IsRightStep u v := by
  rw [rectGridGraph_adj_iff, isUpStep_iff, isDownStep_iff, isLeftStep_iff, isRightStep_iff]
  simp only [eq_comm (a := v.1), eq_comm (a := v.2)]
  tauto

private lemma step_indicator_sum_of_adj {m n : ℕ} {u v : Fin m × Fin n}
    (h : (rectGridGraph m n).Adj u v) :
    (if IsUpStep u v then 1 else 0) + (if IsDownStep u v then 1 else 0) +
      (if IsLeftStep u v then 1 else 0) + (if IsRightStep u v then 1 else 0) = 1 := by
  rcases rectGridGraph_adj_iff_step.mp h with hu | hd | hl | hr
  · simp only [hu, hu.not_isDownStep, hu.not_isLeftStep, hu.not_isRightStep, ↓reduceIte]
  · simp only [hd, hd.not_isUpStep, hd.not_isLeftStep, hd.not_isRightStep, ↓reduceIte]
  · simp only [hl, hl.not_isUpStep, hl.not_isDownStep, hl.not_isRightStep, ↓reduceIte]
  · simp only [hr, hr.not_isUpStep, hr.not_isDownStep, hr.not_isLeftStep, ↓reduceIte]

end DirectionalSteps

section WalkStepBalance

/-- Number of upward steps (`Combinatorics.Grid.IsUpStep`) along a walk $w$ in
`Combinatorics.Grid.rectGridGraph`. -/
def upStepCount {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) : ℕ :=
  w.darts.countP fun d ↦ decide (IsUpStep d.fst d.snd)

/-- Number of downward steps (`Combinatorics.Grid.IsDownStep`) along a walk $w$ in
`Combinatorics.Grid.rectGridGraph`. -/
def downStepCount {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) : ℕ :=
  w.darts.countP fun d ↦ decide (IsDownStep d.fst d.snd)

/-- Number of leftward steps (`Combinatorics.Grid.IsLeftStep`) along a walk $w$ in
`Combinatorics.Grid.rectGridGraph`. -/
def leftStepCount {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) : ℕ :=
  w.darts.countP fun d ↦ decide (IsLeftStep d.fst d.snd)

/-- Number of rightward steps (`Combinatorics.Grid.IsRightStep`) along a walk $w$ in
`Combinatorics.Grid.rectGridGraph`. -/
def rightStepCount {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) : ℕ :=
  w.darts.countP fun d ↦ decide (IsRightStep d.fst d.snd)

/-- Definitional unfolding of `Combinatorics.Grid.upStepCount`. -/
lemma upStepCount_def {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) :
    upStepCount w = w.darts.countP fun d ↦ decide (IsUpStep d.fst d.snd) := rfl

/-- Definitional unfolding of `Combinatorics.Grid.downStepCount`. -/
lemma downStepCount_def {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) :
    downStepCount w = w.darts.countP fun d ↦ decide (IsDownStep d.fst d.snd) := rfl

/-- Definitional unfolding of `Combinatorics.Grid.leftStepCount`. -/
lemma leftStepCount_def {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) :
    leftStepCount w = w.darts.countP fun d ↦ decide (IsLeftStep d.fst d.snd) := rfl

/-- Definitional unfolding of `Combinatorics.Grid.rightStepCount`. -/
lemma rightStepCount_def {m n : ℕ} {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) :
    rightStepCount w = w.darts.countP fun d ↦ decide (IsRightStep d.fst d.snd) := rfl

private lemma darts_countP_cons {V : Type*} {G : SimpleGraph V} (P : V → V → Prop)
    [DecidableRel P] {u y v : V} (h : G.Adj u y) (p : G.Walk y v) :
    (SimpleGraph.Walk.cons h p).darts.countP (fun d ↦ decide (P d.fst d.snd)) =
      (if P u y then 1 else 0) + p.darts.countP (fun d ↦ decide (P d.fst d.snd)) := by
  rw [SimpleGraph.Walk.darts_cons, List.countP_cons]
  by_cases hp : P u y <;> simp [hp, Nat.add_comm]

private lemma darts_countP_reverse {V : Type*} {G : SimpleGraph V} (P Q : V → V → Prop)
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ x y, P y x ↔ Q x y)
    {u v : V} (w : G.Walk u v) :
    w.reverse.darts.countP (fun d ↦ decide (P d.fst d.snd)) =
      w.darts.countP (fun d ↦ decide (Q d.fst d.snd)) := by
  rw [SimpleGraph.Walk.darts_reverse, List.countP_reverse, List.countP_map]
  exact List.countP_congr fun d _ ↦ by simp [hPQ]

private lemma darts_countP_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (P : W → W → Prop) (Q : V → V → Prop) [DecidableRel P] [DecidableRel Q]
    (hPQ : ∀ x y, P (f x) (f y) ↔ Q x y) {u v : V} (w : G.Walk u v) :
    (w.map f).darts.countP (fun d ↦ decide (P d.fst d.snd)) =
      w.darts.countP (fun d ↦ decide (Q d.fst d.snd)) := by
  induction w with
  | nil => simp
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.map_cons, darts_countP_cons, darts_countP_cons, ih]
    have hxy := hPQ x y
    by_cases hq : Q x y <;> simp [hq, hxy]

/-- The empty walk in `Combinatorics.Grid.rectGridGraph` has zero upward steps. -/
@[simp, grind =] lemma upStepCount_nil {m n : ℕ} (u : Fin m × Fin n) :
    upStepCount (.nil : (rectGridGraph m n).Walk u u) = 0 := rfl

/-- The empty walk in `Combinatorics.Grid.rectGridGraph` has zero downward steps. -/
@[simp, grind =] lemma downStepCount_nil {m n : ℕ} (u : Fin m × Fin n) :
    downStepCount (.nil : (rectGridGraph m n).Walk u u) = 0 := rfl

/-- The empty walk in `Combinatorics.Grid.rectGridGraph` has zero leftward steps. -/
@[simp, grind =] lemma leftStepCount_nil {m n : ℕ} (u : Fin m × Fin n) :
    leftStepCount (.nil : (rectGridGraph m n).Walk u u) = 0 := rfl

/-- The empty walk in `Combinatorics.Grid.rectGridGraph` has zero rightward steps. -/
@[simp, grind =] lemma rightStepCount_nil {m n : ℕ} (u : Fin m × Fin n) :
    rightStepCount (.nil : (rectGridGraph m n).Walk u u) = 0 := rfl

/-- Step-cons recursion for `Combinatorics.Grid.upStepCount`. -/
@[simp, grind =] lemma upStepCount_cons {m n : ℕ} {u y v : Fin m × Fin n}
    (h : (rectGridGraph m n).Adj u y) (p : (rectGridGraph m n).Walk y v) :
    upStepCount (.cons h p) = (if IsUpStep u y then 1 else 0) + upStepCount p :=
  darts_countP_cons IsUpStep h p

/-- Step-cons recursion for `Combinatorics.Grid.downStepCount`. -/
@[simp, grind =] lemma downStepCount_cons {m n : ℕ} {u y v : Fin m × Fin n}
    (h : (rectGridGraph m n).Adj u y) (p : (rectGridGraph m n).Walk y v) :
    downStepCount (.cons h p) = (if IsDownStep u y then 1 else 0) + downStepCount p :=
  darts_countP_cons IsDownStep h p

/-- Step-cons recursion for `Combinatorics.Grid.leftStepCount`. -/
@[simp, grind =] lemma leftStepCount_cons {m n : ℕ} {u y v : Fin m × Fin n}
    (h : (rectGridGraph m n).Adj u y) (p : (rectGridGraph m n).Walk y v) :
    leftStepCount (.cons h p) = (if IsLeftStep u y then 1 else 0) + leftStepCount p :=
  darts_countP_cons IsLeftStep h p

/-- Step-cons recursion for `Combinatorics.Grid.rightStepCount`. -/
@[simp, grind =] lemma rightStepCount_cons {m n : ℕ} {u y v : Fin m × Fin n}
    (h : (rectGridGraph m n).Adj u y) (p : (rectGridGraph m n).Walk y v) :
    rightStepCount (.cons h p) = (if IsRightStep u y then 1 else 0) + rightStepCount p :=
  darts_countP_cons IsRightStep h p

/-- Additivity of `Combinatorics.Grid.upStepCount` under walk concatenation. -/
@[simp, grind =] lemma upStepCount_append {m n : ℕ} {u v w : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (q : (rectGridGraph m n).Walk v w) :
    upStepCount (p.append q) = upStepCount p + upStepCount q := by
  rw [upStepCount_def, upStepCount_def, upStepCount_def, SimpleGraph.Walk.darts_append,
    List.countP_append]

/-- Additivity of `Combinatorics.Grid.downStepCount` under walk concatenation. -/
@[simp, grind =] lemma downStepCount_append {m n : ℕ} {u v w : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (q : (rectGridGraph m n).Walk v w) :
    downStepCount (p.append q) = downStepCount p + downStepCount q := by
  rw [downStepCount_def, downStepCount_def, downStepCount_def, SimpleGraph.Walk.darts_append,
    List.countP_append]

/-- Additivity of `Combinatorics.Grid.leftStepCount` under walk concatenation. -/
@[simp, grind =] lemma leftStepCount_append {m n : ℕ} {u v w : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (q : (rectGridGraph m n).Walk v w) :
    leftStepCount (p.append q) = leftStepCount p + leftStepCount q := by
  rw [leftStepCount_def, leftStepCount_def, leftStepCount_def, SimpleGraph.Walk.darts_append,
    List.countP_append]

/-- Additivity of `Combinatorics.Grid.rightStepCount` under walk concatenation. -/
@[simp, grind =] lemma rightStepCount_append {m n : ℕ} {u v w : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (q : (rectGridGraph m n).Walk v w) :
    rightStepCount (p.append q) = rightStepCount p + rightStepCount q := by
  rw [rightStepCount_def, rightStepCount_def, rightStepCount_def, SimpleGraph.Walk.darts_append,
    List.countP_append]

/-- Invariance of `Combinatorics.Grid.upStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma upStepCount_copy {m n : ℕ} {u v u' v' : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (hu : u = u') (hv : v = v') :
    upStepCount (p.copy hu hv) = upStepCount p := by subst hu hv; rfl

/-- Invariance of `Combinatorics.Grid.downStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma downStepCount_copy {m n : ℕ} {u v u' v' : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (hu : u = u') (hv : v = v') :
    downStepCount (p.copy hu hv) = downStepCount p := by subst hu hv; rfl

/-- Invariance of `Combinatorics.Grid.leftStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma leftStepCount_copy {m n : ℕ} {u v u' v' : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (hu : u = u') (hv : v = v') :
    leftStepCount (p.copy hu hv) = leftStepCount p := by subst hu hv; rfl

/-- Invariance of `Combinatorics.Grid.rightStepCount` under endpoint transport
`SimpleGraph.Walk.copy`. -/
@[simp, grind =] lemma rightStepCount_copy {m n : ℕ} {u v u' v' : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk u v) (hu : u = u') (hv : v = v') :
    rightStepCount (p.copy hu hv) = rightStepCount p := by subst hu hv; rfl

/-- Reversing a walk turns downward steps into upward steps. -/
@[simp, grind =] lemma upStepCount_reverse {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    upStepCount w.reverse = downStepCount w :=
  darts_countP_reverse IsUpStep IsDownStep (fun _ _ ↦ isUpStep_symm_iff) w

/-- Reversing a walk turns upward steps into downward steps. -/
@[simp, grind =] lemma downStepCount_reverse {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    downStepCount w.reverse = upStepCount w :=
  darts_countP_reverse IsDownStep IsUpStep (fun _ _ ↦ isUpStep_symm_iff.symm) w

/-- Reversing a walk turns rightward steps into leftward steps. -/
@[simp, grind =] lemma leftStepCount_reverse {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    leftStepCount w.reverse = rightStepCount w :=
  darts_countP_reverse IsLeftStep IsRightStep (fun _ _ ↦ isLeftStep_symm_iff) w

/-- Reversing a walk turns leftward steps into rightward steps. -/
@[simp, grind =] lemma rightStepCount_reverse {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    rightStepCount w.reverse = leftStepCount w :=
  darts_countP_reverse IsRightStep IsLeftStep (fun _ _ ↦ isLeftStep_symm_iff.symm) w

/-- Mapping a walk along `Combinatorics.Grid.rectGridSwapIso` converts leftward steps into upward
steps. -/
lemma upStepCount_map_swap {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    upStepCount (w.map (rectGridSwapIso m n).toHom) = leftStepCount w :=
  darts_countP_map (rectGridSwapIso m n).toHom IsUpStep IsLeftStep
    (fun _ _ ↦ isUpStep_swap_iff) w

/-- Mapping a walk along `Combinatorics.Grid.rectGridSwapIso` converts rightward steps into
downward steps. -/
lemma downStepCount_map_swap {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    downStepCount (w.map (rectGridSwapIso m n).toHom) = rightStepCount w :=
  darts_countP_map (rectGridSwapIso m n).toHom IsDownStep IsRightStep
    (fun _ _ ↦ isDownStep_swap_iff) w

/-- Mapping a walk along `Combinatorics.Grid.rectGridSwapIso` converts upward steps into leftward
steps. -/
lemma leftStepCount_map_swap {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    leftStepCount (w.map (rectGridSwapIso m n).toHom) = upStepCount w :=
  darts_countP_map (rectGridSwapIso m n).toHom IsLeftStep IsUpStep
    (fun x y ↦ (isUpStep_swap_iff (u := x.swap) (v := y.swap)).symm) w

/-- Mapping a walk along `Combinatorics.Grid.rectGridSwapIso` converts downward steps into
rightward steps. -/
lemma rightStepCount_map_swap {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    rightStepCount (w.map (rectGridSwapIso m n).toHom) = downStepCount w :=
  darts_countP_map (rectGridSwapIso m n).toHom IsRightStep IsDownStep
    (fun x y ↦ (isDownStep_swap_iff (u := x.swap) (v := y.swap)).symm) w

/-- **Directional Length Decomposition**: the length of any walk in
`Combinatorics.Grid.rectGridGraph` equals the sum of its upward, downward, leftward, and rightward
step counts. -/
theorem walk_length_eq_stepCounts {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    w.length = upStepCount w + downStepCount w + leftStepCount w + rightStepCount w := by
  induction w with
  | nil => simp
  | cons h p ih =>
    have hstep := step_indicator_sum_of_adj h
    rw [SimpleGraph.Walk.length_cons, upStepCount_cons, downStepCount_cons, leftStepCount_cons,
      rightStepCount_cons, ih]
    omega

/-- **Vertical Displacement Identity**: along any walk $w$ from $u$ to $v$ in
`Combinatorics.Grid.rectGridGraph`, the starting row plus downward steps equals the ending row
plus upward steps. -/
theorem fst_add_downStepCount_eq {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    (u.1 : ℕ) + downStepCount w = (v.1 : ℕ) + upStepCount w := by
  induction w with
  | nil => simp
  | @cons u y v h p ih =>
    rw [downStepCount_cons, upStepCount_cons]
    rcases rectGridGraph_adj_iff_step.mp h with hu | hd | hl | hr
    · have hu1 := hu.1; simp only [hu, hu.not_isDownStep, ↓reduceIte]; omega
    · have hd1 := hd.1; simp only [hd, hd.not_isUpStep, ↓reduceIte]; omega
    · have hl1 : (y.1 : ℕ) = u.1 := congrArg Fin.val hl.1
      simp only [hl.not_isUpStep, hl.not_isDownStep, ↓reduceIte]; omega
    · have hr1 : (y.1 : ℕ) = u.1 := congrArg Fin.val hr.1
      simp only [hr.not_isUpStep, hr.not_isDownStep, ↓reduceIte]; omega

/-- Signed integer vertical displacement along a walk in `Combinatorics.Grid.rectGridGraph`. -/
theorem intCast_fst_sub_eq_down_sub_up {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    (v.1 : ℤ) - u.1 = (downStepCount w : ℤ) - upStepCount w := by
  have h := fst_add_downStepCount_eq w; omega

/-- **Horizontal Displacement Identity**: along any walk $w$ from $u$ to $v$ in
`Combinatorics.Grid.rectGridGraph`, the starting column plus rightward steps equals the ending
column plus leftward steps. -/
theorem snd_add_rightStepCount_eq {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    (u.2 : ℕ) + rightStepCount w = (v.2 : ℕ) + leftStepCount w := by
  have h := fst_add_downStepCount_eq (w.map (rectGridSwapIso m n).toHom)
  rwa [downStepCount_map_swap, upStepCount_map_swap] at h

/-- Signed integer horizontal displacement along a walk in `Combinatorics.Grid.rectGridGraph`. -/
theorem intCast_snd_sub_eq_right_sub_left {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    (v.2 : ℤ) - u.2 = (rightStepCount w : ℤ) - leftStepCount w := by
  have h := snd_add_rightStepCount_eq w; omega

/-- Every walk from $u$ to $v$ in `Combinatorics.Grid.rectGridGraph` has length at least the
Manhattan distance `Combinatorics.Grid.rectGridDist` $u$ $v$. -/
theorem rectGridDist_le_walk_length {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    rectGridDist u v ≤ w.length := by
  have hv := intCast_fst_sub_eq_down_sub_up w
  have hh := intCast_snd_sub_eq_right_sub_left w
  rw [rectGridDist_def, walk_length_eq_stepCounts]
  omega

/-- **Closed-Walk Vertical Step Balance**: every closed walk in `Combinatorics.Grid.rectGridGraph`
takes an equal number of upward and downward steps. -/
theorem upStepCount_eq_downStepCount_of_closed {m n : ℕ} {u : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u u) :
    upStepCount w = downStepCount w := by
  have h := fst_add_downStepCount_eq w; omega

/-- **Closed-Walk Horizontal Step Balance**: every closed walk in
`Combinatorics.Grid.rectGridGraph` takes an equal number of leftward and rightward steps. -/
theorem leftStepCount_eq_rightStepCount_of_closed {m n : ℕ} {u : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u u) :
    leftStepCount w = rightStepCount w := by
  have h := snd_add_rightStepCount_eq w; omega

/-- **Closed-Walk Even Length Formula**: the length of every closed walk $w$ in
`Combinatorics.Grid.rectGridGraph` equals $2 (\mathrm{upStepCount}(w) +
\mathrm{leftStepCount}(w))$. -/
theorem closed_walk_length_eq_two_mul {m n : ℕ} {u : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u u) :
    w.length = 2 * (upStepCount w + leftStepCount w) := by
  have hv := upStepCount_eq_downStepCount_of_closed w
  have hh := leftStepCount_eq_rightStepCount_of_closed w
  rw [walk_length_eq_stepCounts]
  omega

/-- **Closed-Walk Parity**: every closed walk in `Combinatorics.Grid.rectGridGraph` has even
length. -/
theorem even_length_of_closed_walk {m n : ℕ} {u : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u u) :
    Even w.length :=
  ⟨upStepCount w + leftStepCount w, by rw [closed_walk_length_eq_two_mul, two_mul]⟩

end WalkStepBalance

section ColoringMetric

/-- Checkerboard parity $(u_1 + u_2) \bmod 2 \in \mathrm{Fin}\,2$ of a cell
$u = (u_1, u_2) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def rectGridParity {m n : ℕ} (u : Fin m × Fin n) : Fin 2 :=
  ⟨((u.1 : ℕ) + u.2) % 2, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `Combinatorics.Grid.rectGridParity`. -/
lemma rectGridParity_def {m n : ℕ} (u : Fin m × Fin n) :
    rectGridParity u = ⟨((u.1 : ℕ) + u.2) % 2, Nat.mod_lt _ (by omega)⟩ := rfl

/-- Underlying natural-number value of `Combinatorics.Grid.rectGridParity`. -/
@[simp, grind =] lemma val_rectGridParity {m n : ℕ} (u : Fin m × Fin n) :
    (rectGridParity u : ℕ) = ((u.1 : ℕ) + u.2) % 2 := rfl

/-- Coordinate swap preserves `Combinatorics.Grid.rectGridParity`. -/
@[simp, grind =] lemma rectGridParity_swap {m n : ℕ} (u : Fin m × Fin n) :
    rectGridParity u.swap = rectGridParity u := by ext; simp [Nat.add_comm]

/-- Adjacent cells in `Combinatorics.Grid.rectGridGraph` have opposite checkerboard parity. -/
lemma rectGridParity_ne_of_adj {m n : ℕ} {u v : Fin m × Fin n}
    (h : (rectGridGraph m n).Adj u v) :
    rectGridParity u ≠ rectGridParity v := by
  rw [rectGridGraph_adj_iff] at h
  intro heq
  have hv : ((u.1 : ℕ) + u.2) % 2 = ((v.1 : ℕ) + v.2) % 2 := congrArg Fin.val heq
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have h1' : (u.1 : ℕ) = v.1 := congrArg Fin.val h1; omega
  · have h1' : (u.1 : ℕ) = v.1 := congrArg Fin.val h1; omega
  · have h2' : (u.2 : ℕ) = v.2 := congrArg Fin.val h2; omega
  · have h2' : (u.2 : ℕ) = v.2 := congrArg Fin.val h2; omega

/-- Canonical proper $2$-coloring of `Combinatorics.Grid.rectGridGraph` assigning each cell its
checkerboard parity `Combinatorics.Grid.rectGridParity`. -/
def rectGridColoring (m n : ℕ) : (rectGridGraph m n).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk rectGridParity fun h ↦ rectGridParity_ne_of_adj h

/-- Definitional unfolding of `Combinatorics.Grid.rectGridColoring`. -/
lemma rectGridColoring_def (m n : ℕ) :
    rectGridColoring m n =
      SimpleGraph.Coloring.mk rectGridParity (fun h ↦ rectGridParity_ne_of_adj h) := rfl

/-- Evaluation of `Combinatorics.Grid.rectGridColoring`. -/
@[simp, grind =] lemma rectGridColoring_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridColoring m n u = rectGridParity u := rfl

/-- Every finite rectangular grid graph `Combinatorics.Grid.rectGridGraph` is bipartite. -/
theorem isBipartite_rectGridGraph (m n : ℕ) : (rectGridGraph m n).IsBipartite :=
  ⟨rectGridColoring m n⟩

/-- Explicit checkerboard bipartition of `Combinatorics.Grid.rectGridGraph` into even-parity and
odd-parity cell sets. -/
theorem isBipartiteWith_rectGridGraph (m n : ℕ) :
    (rectGridGraph m n).IsBipartiteWith {u | rectGridParity u = 0} {u | rectGridParity u = 1} where
  disjoint := Set.disjoint_left.mpr fun u hu0 hu1 ↦ by
    have : (0 : Fin 2) = 1 := hu0.symm.trans hu1; omega
  mem_of_adj u v hadj := by
    have hne := rectGridParity_ne_of_adj hadj
    have hu : rectGridParity u = 0 ∨ rectGridParity u = 1 := by
      rcases rectGridParity u with ⟨c, hc⟩
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    have hv : rectGridParity v = 0 ∨ rectGridParity v = 1 := by
      rcases rectGridParity v with ⟨c, hc⟩
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · exact False.elim (hne (hu0.trans hv0.symm))
    · exact Or.inl ⟨hu0, hv1⟩
    · exact Or.inr ⟨hu1, hv0⟩
    · exact False.elim (hne (hu1.trans hv1.symm))

/-- Whenever $m, n \ge 1$ and $\max(m, n) \ge 2$, `Combinatorics.Grid.rectGridGraph` $m$ $n$ has
chromatic number $2$. -/
theorem chromaticNumber_rectGridGraph_of_one_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 2 ≤ m ∨ 2 ≤ n) :
    (rectGridGraph m n).chromaticNumber = 2 := by
  rw [SimpleGraph.chromaticNumber_eq_two_iff]
  refine ⟨isBipartite_rectGridGraph m n, fun hbot ↦ ?_⟩
  rcases hmn with hm2 | hn2
  · have hadj : (rectGridGraph m n).Adj (⟨0, hm⟩, ⟨0, hn⟩) (⟨1, hm2⟩, ⟨0, hn⟩) := by
      rw [rectGridGraph_adj, rectGridDist_def]; simp
    rw [hbot] at hadj; exact hadj
  · have hadj : (rectGridGraph m n).Adj (⟨0, hm⟩, ⟨0, hn⟩) (⟨0, hm⟩, ⟨1, hn2⟩) := by
      rw [rectGridGraph_adj, rectGridDist_def]; simp
    rw [hbot] at hadj; exact hadj

/-- `Combinatorics.Grid.rectGridGraph` $m$ $n$ is preconnected for all $m, n \in \mathbb{N}$. -/
theorem preconnected_rectGridGraph (m n : ℕ) : (rectGridGraph m n).Preconnected := by
  rw [rectGridGraph_eq_boxProd]
  exact (SimpleGraph.preconnected_pathGraph m).boxProd (SimpleGraph.preconnected_pathGraph n)

/-- Every pair of cells in `Combinatorics.Grid.rectGridGraph` $m$ $n$ is mutually reachable. -/
lemma reachable_rectGridGraph {m n : ℕ} (u v : Fin m × Fin n) :
    (rectGridGraph m n).Reachable u v :=
  preconnected_rectGridGraph m n u v

/-- For nonempty dimensions ($m, n \ge 1$), `Combinatorics.Grid.rectGridGraph` $m$ $n$
is connected. -/
theorem connected_rectGridGraph {m n : ℕ} [NeZero m] [NeZero n] :
    (rectGridGraph m n).Connected :=
  ⟨preconnected_rectGridGraph m n⟩

/-- Explicit positivity form of `Combinatorics.Grid.connected_rectGridGraph`: when $0 < m$ and
$0 < n$, `Combinatorics.Grid.rectGridGraph` $m$ $n$ is connected. -/
theorem connected_rectGridGraph_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (rectGridGraph m n).Connected := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  exact connected_rectGridGraph

private lemma exists_rectGridGraph_walk_length {m n : ℕ} :
    ∀ d : ℕ, ∀ u v : Fin m × Fin n, rectGridDist u v = d →
      ∃ w : (rectGridGraph m n).Walk u v, w.length = d
  | 0, u, v, hd => by
    have huv : u = v := rectGridDist_eq_zero.mp hd
    subst huv; exact ⟨.nil, rfl⟩
  | d + 1, u, v, hd => by
    rw [rectGridDist_def] at hd
    by_cases h1 : u.1 ≠ v.1
    · have hlt_or_gt : (u.1 : ℕ) < v.1 ∨ (v.1 : ℕ) < u.1 :=
        Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h1)
      rcases hlt_or_gt with hlt | hgt
      · let u' : Fin m × Fin n := (⟨(u.1 : ℕ) + 1, by omega⟩, u.2)
        have hadj : (rectGridGraph m n).Adj u u' :=
          IsDownStep.adj ⟨rfl, rfl⟩
        obtain ⟨w, hw⟩ := exists_rectGridGraph_walk_length d u' v
          (by rw [rectGridDist_def]; simp only [u']; omega)
        exact ⟨.cons hadj w, by simp [hw]⟩
      · let u' : Fin m × Fin n := (⟨(u.1 : ℕ) - 1, by omega⟩, u.2)
        have hadj : (rectGridGraph m n).Adj u u' :=
          IsUpStep.adj ⟨by simp only [u']; omega, rfl⟩
        obtain ⟨w, hw⟩ := exists_rectGridGraph_walk_length d u' v
          (by rw [rectGridDist_def]; simp only [u']; omega)
        exact ⟨.cons hadj w, by simp [hw]⟩
    · push Not at h1
      have h2 : (u.2 : ℕ) < v.2 ∨ (v.2 : ℕ) < u.2 := by
        have hne : (u.2 : ℕ) ≠ v.2 := by
          have : (u.1 : ℕ) = v.1 := congrArg Fin.val h1
          omega
        exact Nat.lt_or_gt_of_ne hne
      rcases h2 with hlt | hgt
      · let u' : Fin m × Fin n := (u.1, ⟨(u.2 : ℕ) + 1, by omega⟩)
        have hadj : (rectGridGraph m n).Adj u u' :=
          IsRightStep.adj ⟨rfl, rfl⟩
        obtain ⟨w, hw⟩ := exists_rectGridGraph_walk_length d u' v
          (by rw [rectGridDist_def]; simp only [u']; omega)
        exact ⟨.cons hadj w, by simp [hw]⟩
      · let u' : Fin m × Fin n := (u.1, ⟨(u.2 : ℕ) - 1, by omega⟩)
        have hadj : (rectGridGraph m n).Adj u u' :=
          IsLeftStep.adj ⟨rfl, by simp only [u']; omega⟩
        obtain ⟨w, hw⟩ := exists_rectGridGraph_walk_length d u' v
          (by rw [rectGridDist_def]; simp only [u']; omega)
        exact ⟨.cons hadj w, by simp [hw]⟩

/-- **Exact Shortest-Path Metric ($\mathbb{N}$)**: the shortest-path distance in
`Combinatorics.Grid.rectGridGraph` equals the Manhattan distance
`Combinatorics.Grid.rectGridDist`. -/
@[simp, grind =] theorem rectGridGraph_dist {m n : ℕ} (u v : Fin m × Fin n) :
    (rectGridGraph m n).dist u v = rectGridDist u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_rectGridGraph_walk_length _ u v rfl
    exact (SimpleGraph.dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := (reachable_rectGridGraph u v).exists_walk_length_eq_dist
    exact (rectGridDist_le_walk_length w).trans_eq hw

/-- **Exact Extended Shortest-Path Metric ($\mathbb{N}_\infty$)**: the extended shortest-path
distance in `Combinatorics.Grid.rectGridGraph` equals
`Combinatorics.Grid.rectGridDist` coerced to $\mathbb{N}_\infty$. -/
@[simp, grind =] theorem rectGridGraph_edist {m n : ℕ} (u v : Fin m × Fin n) :
    (rectGridGraph m n).edist u v = rectGridDist u v := by
  rw [← (reachable_rectGridGraph u v).coe_dist_eq_edist, rectGridGraph_dist]


end ColoringMetric

section ConcreteWitnesses

/-- Concrete positive witness of distinct adjacent cells in
`Combinatorics.Grid.rectGridGraph` $4$ $4$. -/
lemma exists_ne_rectGridGraph_adj :
    ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ (rectGridGraph 4 4).Adj u v :=
  ⟨((0 : Fin 4), (0 : Fin 4)), ((0 : Fin 4), (1 : Fin 4)), by decide, by
    rw [rectGridGraph_adj, rectGridDist_def]; decide⟩

/-- Concrete non-tautology witness of distinct non-adjacent cells in
`Combinatorics.Grid.rectGridGraph` $4$ $4$. -/
lemma exists_ne_not_rectGridGraph_adj :
    ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ ¬ (rectGridGraph 4 4).Adj u v :=
  ⟨((0 : Fin 4), (0 : Fin 4)), ((2 : Fin 4), (2 : Fin 4)), by decide, by
    rw [rectGridGraph_adj, rectGridDist_def]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsUpStep` on the $4 \times 4$ grid. -/
lemma exists_ne_isUpStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ IsUpStep u v :=
  ⟨((1 : Fin 4), (0 : Fin 4)), ((0 : Fin 4), (0 : Fin 4)), by decide, by rw [isUpStep_iff]; decide⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsUpStep` on the $4 \times 4$ grid. -/
lemma exists_ne_not_isUpStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ ¬ IsUpStep u v :=
  ⟨((0 : Fin 4), (0 : Fin 4)), ((1 : Fin 4), (0 : Fin 4)), by decide, by rw [isUpStep_iff]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsDownStep` on the $4 \times 4$ grid. -/
lemma exists_ne_isDownStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ IsDownStep u v :=
  ⟨((0 : Fin 4), (0 : Fin 4)), ((1 : Fin 4), (0 : Fin 4)), by decide, by
    rw [isDownStep_iff]; decide⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsDownStep` on the $4 \times 4$ grid. -/
lemma exists_ne_not_isDownStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ ¬ IsDownStep u v :=
  ⟨((1 : Fin 4), (0 : Fin 4)), ((0 : Fin 4), (0 : Fin 4)), by decide, by
    rw [isDownStep_iff]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsLeftStep` on the $4 \times 4$ grid. -/
lemma exists_ne_isLeftStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ IsLeftStep u v :=
  ⟨((0 : Fin 4), (1 : Fin 4)), ((0 : Fin 4), (0 : Fin 4)), by decide, by
    rw [isLeftStep_iff]; decide⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsLeftStep` on the $4 \times 4$ grid. -/
lemma exists_ne_not_isLeftStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ ¬ IsLeftStep u v :=
  ⟨((0 : Fin 4), (0 : Fin 4)), ((0 : Fin 4), (1 : Fin 4)), by decide, by
    rw [isLeftStep_iff]; decide⟩

/-- Concrete positive witness for `Combinatorics.Grid.IsRightStep` on the $4 \times 4$ grid. -/
lemma exists_ne_isRightStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ IsRightStep u v :=
  ⟨((0 : Fin 4), (0 : Fin 4)), ((0 : Fin 4), (1 : Fin 4)), by decide, by
    rw [isRightStep_iff]; decide⟩

/-- Concrete non-tautology witness for `Combinatorics.Grid.IsRightStep` on the $4 \times 4$ grid. -/
lemma exists_ne_not_isRightStep : ∃ u v : Fin 4 × Fin 4, u ≠ v ∧ ¬ IsRightStep u v :=
  ⟨((0 : Fin 4), (1 : Fin 4)), ((0 : Fin 4), (0 : Fin 4)), by decide, by
    rw [isRightStep_iff]; decide⟩

/-- Concrete unit-square closed walk on `Combinatorics.Grid.rectGridGraph` $4$ $4$ witnessing
nonzero balanced step counts ($1$ step in each of the four directions, total length $4$). -/
lemma exists_closed_walk_pos_stepCounts :
    ∃ w : (rectGridGraph 4 4).Walk ((0 : Fin 4), (0 : Fin 4)) ((0 : Fin 4), (0 : Fin 4)),
      upStepCount w = 1 := by
  have h1 : (rectGridGraph 4 4).Adj ((0 : Fin 4), (0 : Fin 4)) ((0 : Fin 4), (1 : Fin 4)) := by
    rw [rectGridGraph_adj, rectGridDist_def]; decide
  have h2 : (rectGridGraph 4 4).Adj ((0 : Fin 4), (1 : Fin 4)) ((1 : Fin 4), (1 : Fin 4)) := by
    rw [rectGridGraph_adj, rectGridDist_def]; decide
  have h3 : (rectGridGraph 4 4).Adj ((1 : Fin 4), (1 : Fin 4)) ((1 : Fin 4), (0 : Fin 4)) := by
    rw [rectGridGraph_adj, rectGridDist_def]; decide
  have h4 : (rectGridGraph 4 4).Adj ((1 : Fin 4), (0 : Fin 4)) ((0 : Fin 4), (0 : Fin 4)) := by
    rw [rectGridGraph_adj, rectGridDist_def]; decide
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), ?_⟩
  simp only [upStepCount_cons, upStepCount_nil, isUpStep_iff]
  decide

/-- Opposite corners $(0, 0)$ and $(3, 3)$ in `Combinatorics.Grid.rectGridGraph` $4$ $4$ have
shortest-path distance $6$. -/
lemma rectGridGraph_dist_corner_four :
    (rectGridGraph 4 4).dist ((0 : Fin 4), (0 : Fin 4)) ((3 : Fin 4), (3 : Fin 4)) = 6 := by
  rw [rectGridGraph_dist, rectGridDist_def]; decide


end ConcreteWitnesses

end Combinatorics.Grid
