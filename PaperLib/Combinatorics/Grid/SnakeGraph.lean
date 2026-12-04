module

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Data.List.TakeDrop

/-!
# Snake Graphs on the Planar Integer Grid

This module develops the combinatorial foundation of snake graphs on $\mathbb{Z} \times \mathbb{Z}$
built by gluing unit square tiles along consecutive right and up steps, together with their
straight and zigzag specializations (including the $0$-tile single-edge boundary case).

## Main declarations
- `Combinatorics.Grid.SnakeStep`, `Combinatorics.Grid.SnakeStep.dual`,
  `Combinatorics.Grid.SnakeStep.vec`: elementary right/up tile-gluing steps, step duality, and
  lattice displacement vectors.
- `Combinatorics.Grid.snakeTileOrigin`, `Combinatorics.Grid.snakeTileOrigin_zero`,
  `Combinatorics.Grid.snakeTileOrigin_succ`, `Combinatorics.Grid.fst_add_snd_snakeTileOrigin`,
  `Combinatorics.Grid.snakeTileOrigin_fst_mono`, `Combinatorics.Grid.snakeTileOrigin_snd_mono`,
  `Combinatorics.Grid.snakeTileOrigin_injective`: bottom-left lattice coordinates of the tiles
  $T_0, \dots, T_{|w|}$ determined by a step word $w$, coordinate monotonicity, and injectivity.
- `Combinatorics.Grid.unitSquareVertices`, `Combinatorics.Grid.snakeVertices`,
  `Combinatorics.Grid.snakeGraph`: unit-square vertex sets, snake-graph vertex sets, and induced
  planar grid graphs.
- `Combinatorics.Grid.snakeTileBL`, `Combinatorics.Grid.snakeTileBR`,
  `Combinatorics.Grid.snakeTileTL`, `Combinatorics.Grid.snakeTileTR`,
  `Combinatorics.Grid.snakeTileBottomEdge`, `Combinatorics.Grid.snakeTileTopEdge`,
  `Combinatorics.Grid.snakeTileLeftEdge`, `Combinatorics.Grid.snakeTileRightEdge`: tile corners
  and boundary edges inside `Combinatorics.Grid.snakeGraph`, together with shared-edge identities
  `Combinatorics.Grid.sharedEdge_right` and `Combinatorics.Grid.sharedEdge_up`.
- `Combinatorics.Grid.snakeVertices_append_step`, `Combinatorics.Grid.card_snakeVertices`,
  `Combinatorics.Grid.snakeGraph_adj_iff_exists_tile`,
  `Combinatorics.Grid.isPolyomino_snakeVertices`, `Combinatorics.Grid.snakeGraph_connected`:
  inductive vertex growth, vertex count $2|w| + 4$, absence of non-tile chord edges in the induced
  grid graph, and connectivity (polyomino property).
- `Combinatorics.Grid.straightSnakeWord`, `Combinatorics.Grid.zigzagSnakeWord`,
  `Combinatorics.Grid.straightSnakeVertices`, `Combinatorics.Grid.straightSnakeGraph`,
  `Combinatorics.Grid.zigzagSnakeVertices`, `Combinatorics.Grid.zigzagSnakeGraph`,
  `Combinatorics.Grid.snakeTileOrigin_straightSnakeWord`,
  `Combinatorics.Grid.snakeTileOrigin_zigzagSnakeWord`: straight and zigzag snake graphs for all
  $n \in \mathbb{N}$ with exact vertex counts $2n + 2$ and closed-form tile-origin formulas.

All results are proved under standard Lean axioms.
-/

public section

namespace Combinatorics.Grid

section SnakeStep

/-- A gluing step from one unit square tile of a snake graph to the next: either east (`right`)
or north (`up`). -/
inductive SnakeStep
  | right
  | up
  deriving DecidableEq, Repr

/-- Reflection duality exchanging horizontal (`right`) and vertical (`up`) snake steps. -/
def SnakeStep.dual : SnakeStep → SnakeStep
  | .right => .up
  | .up => .right

/-- Definitional unfolding of `Combinatorics.Grid.SnakeStep.dual`. -/
theorem SnakeStep.dual_def :
    SnakeStep.dual = fun s ↦ match s with | .right => .up | .up => .right := by rfl

/-- The dual of a right step is an up step. -/
@[simp] theorem SnakeStep.dual_right : SnakeStep.dual .right = .up := by rfl

/-- The dual of an up step is a right step. -/
@[simp] theorem SnakeStep.dual_up : SnakeStep.dual .up = .right := by rfl

/-- Step duality is an involution. -/
@[simp] theorem SnakeStep.dual_dual (s : SnakeStep) : s.dual.dual = s := by
  cases s <;> rfl

/-- The unit lattice displacement vector in $\mathbb{Z} \times \mathbb{Z}$ associated with a
`Combinatorics.Grid.SnakeStep`. -/
def SnakeStep.vec : SnakeStep → ℤ × ℤ
  | .right => (1, 0)
  | .up => (0, 1)

/-- Definitional unfolding of `Combinatorics.Grid.SnakeStep.vec`. -/
theorem SnakeStep.vec_def :
    SnakeStep.vec = fun s ↦ match s with | .right => (1, 0) | .up => (0, 1) := by rfl

/-- A right step translates tile origins by $(1, 0)$. -/
@[simp] theorem SnakeStep.vec_right : SnakeStep.vec .right = (1, 0) := by rfl

/-- An up step translates tile origins by $(0, 1)$. -/
@[simp] theorem SnakeStep.vec_up : SnakeStep.vec .up = (0, 1) := by rfl

end SnakeStep

section TileOrigins

private lemma count_right_add_count_up (l : List SnakeStep) :
    l.count .right + l.count .up = l.length := by
  induction l with
  | nil => simp
  | cons s t ih =>
    cases s with
    | right => simp; omega
    | up => simp; omega

private lemma count_take_mono (w : List SnakeStep) (s : SnakeStep) {a b : ℕ} (hab : a ≤ b) :
    (w.take a).count s ≤ (w.take b).count s := by
  have hpref : w.take a <+: w.take b := by
    have h : (w.take b).take a = w.take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    rw [← h]
    exact List.take_prefix a (w.take b)
  exact hpref.sublist.count_le s

/-- The bottom-left lattice coordinate of the $k$-th unit square tile $T_k$ in the snake graph
determined by the step word $w : \mathrm{List}\;\mathrm{SnakeStep}$. -/
def snakeTileOrigin (w : List SnakeStep) (k : Fin (w.length + 1)) : ℤ × ℤ :=
  (((w.take k.val).count .right : ℤ), ((w.take k.val).count .up : ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.snakeTileOrigin`. -/
theorem snakeTileOrigin_def (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileOrigin w k =
      (((w.take k.val).count .right : ℤ), ((w.take k.val).count .up : ℤ)) := by rfl

/-- The initial tile $T_0$ of every snake graph has origin $(0, 0)$. -/
@[simp] theorem snakeTileOrigin_zero (w : List SnakeStep) :
    snakeTileOrigin w 0 = (0, 0) := by
  simp [snakeTileOrigin_def]

/-- Advancing from tile $T_k$ to tile $T_{k+1}$ shifts the tile origin by the vector of the $k$-th
step $w[k]$. -/
theorem snakeTileOrigin_succ (w : List SnakeStep) (k : Fin w.length) :
    snakeTileOrigin w k.succ = snakeTileOrigin w k.castSucc + (w[k.val]).vec := by
  have htake : w.take (k.val + 1) = w.take k.val ++ [w[k.val]] :=
    List.take_succ_eq_append_getElem k.isLt
  simp only [snakeTileOrigin_def, Fin.val_succ, Fin.val_castSucc, htake, List.count_append,
    List.count_singleton]
  cases w[k.val] <;> simp [Prod.mk_add_mk]

/-- The sum of the two coordinates of the $k$-th tile origin equals $k$. -/
theorem fst_add_snd_snakeTileOrigin (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileOrigin w k).1 + (snakeTileOrigin w k).2 = k.val := by
  rw [snakeTileOrigin_def]
  have hlen : (w.take k.val).length = k.val := List.length_take_of_le (Nat.le_of_lt_succ k.isLt)
  have hsum := count_right_add_count_up (w.take k.val)
  omega

/-- Every tile origin has nonnegative first coordinate. -/
theorem snakeTileOrigin_fst_nonneg (w : List SnakeStep) (k : Fin (w.length + 1)) :
    0 ≤ (snakeTileOrigin w k).1 := by
  rw [snakeTileOrigin_def]
  exact Nat.cast_nonneg _

/-- Every tile origin has nonnegative second coordinate. -/
theorem snakeTileOrigin_snd_nonneg (w : List SnakeStep) (k : Fin (w.length + 1)) :
    0 ≤ (snakeTileOrigin w k).2 := by
  rw [snakeTileOrigin_def]
  exact Nat.cast_nonneg _

/-- The first coordinate of `Combinatorics.Grid.snakeTileOrigin` is monotonically nondecreasing in
the tile index. -/
theorem snakeTileOrigin_fst_mono (w : List SnakeStep) {i j : Fin (w.length + 1)} (hij : i ≤ j) :
    (snakeTileOrigin w i).1 ≤ (snakeTileOrigin w j).1 := by
  rw [snakeTileOrigin_def, snakeTileOrigin_def]
  exact Nat.cast_le.mpr (count_take_mono w .right hij)

/-- The second coordinate of `Combinatorics.Grid.snakeTileOrigin` is monotonically nondecreasing in
the tile index. -/
theorem snakeTileOrigin_snd_mono (w : List SnakeStep) {i j : Fin (w.length + 1)} (hij : i ≤ j) :
    (snakeTileOrigin w i).2 ≤ (snakeTileOrigin w j).2 := by
  rw [snakeTileOrigin_def, snakeTileOrigin_def]
  exact Nat.cast_le.mpr (count_take_mono w .up hij)

/-- Distinct tiles in a snake graph have distinct bottom-left origins. -/
theorem snakeTileOrigin_injective (w : List SnakeStep) :
    Function.Injective (snakeTileOrigin w) := by
  intro i j hij
  have hi := fst_add_snd_snakeTileOrigin w i
  have hj := fst_add_snd_snakeTileOrigin w j
  rw [hij] at hi
  exact Fin.ext (by omega)

private lemma snakeTileOrigin_append_castSucc (w : List SnakeStep) (s : SnakeStep)
    (k : Fin (w.length + 1)) :
    snakeTileOrigin (w ++ [s]) (k.castSucc.cast (by simp)) = snakeTileOrigin w k := by
  simp only [snakeTileOrigin_def, Fin.val_cast, Fin.val_castSucc]
  rw [List.take_append_of_le_length (Nat.le_of_lt_succ k.isLt)]

private lemma snakeTileOrigin_append_last (w : List SnakeStep) (s : SnakeStep) :
    snakeTileOrigin (w ++ [s]) (Fin.last (w ++ [s]).length) =
      snakeTileOrigin w (Fin.last w.length) + s.vec := by
  have hlen : (w ++ [s]).length = w.length + 1 := by simp
  let k : Fin (w ++ [s]).length := ⟨w.length, by omega⟩
  have hlast : Fin.last (w ++ [s]).length = k.succ := by
    apply Fin.ext
    simp [k, hlen]
  have hcast : k.castSucc = (Fin.last w.length).castSucc.cast (by simp) := by
    apply Fin.ext
    simp [k]
  have hget : (w ++ [s])[k.val] = s := by
    simp [k]
  rw [hlast, snakeTileOrigin_succ, hcast, snakeTileOrigin_append_castSucc, hget]

private lemma exists_snakeTileOrigin_fst_eq (w : List SnakeStep) {i j : Fin (w.length + 1)}
    (hij : i ≤ j) {x : ℤ}
    (hx₁ : (snakeTileOrigin w i).1 ≤ x) (hx₂ : x ≤ (snakeTileOrigin w j).1) :
    ∃ k : Fin (w.length + 1), i ≤ k ∧ k ≤ j ∧ (snakeTileOrigin w k).1 = x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    subst hji
    exact ⟨j, le_rfl, le_rfl, le_antisymm hx₁ hx₂⟩
  | succ d ih =>
    have hjpos : 0 < j.val := by omega
    let j' : Fin w.length := ⟨j.val - 1, by omega⟩
    have hj_eq : j = j'.succ := Fin.ext (by simp [j']; omega)
    have hstep0 : (snakeTileOrigin w j'.succ).1 =
        (snakeTileOrigin w j'.castSucc).1 + (w[j'.val]).vec.1 := by
      rw [snakeTileOrigin_succ]
      rfl
    have hstep : (snakeTileOrigin w j).1 =
        (snakeTileOrigin w j'.castSucc).1 + (w[j'.val]).vec.1 := by
      rwa [← hj_eq] at hstep0
    have hvec_le : (w[j'.val]).vec.1 ≤ 1 := by cases w[j'.val] <;> simp
    by_cases hxj : x = (snakeTileOrigin w j).1
    · exact ⟨j, hij, le_rfl, hxj.symm⟩
    · have hle : x ≤ (snakeTileOrigin w j'.castSucc).1 := by omega
      have hij' : i ≤ j'.castSucc := by
        change i.val ≤ j'.val
        simp only [j']; omega
      have hd' : j'.castSucc.val = i.val + d := by
        simp only [Fin.val_castSucc, j']; omega
      obtain ⟨k, hik, hkj', hkx⟩ := ih hij' hle hd'
      exact ⟨k, hik, hkj'.trans (by change j'.val ≤ j.val; simp only [j']; omega), hkx⟩

private lemma exists_snakeTileOrigin_snd_eq (w : List SnakeStep) {i j : Fin (w.length + 1)}
    (hij : i ≤ j) {y : ℤ}
    (hy₁ : (snakeTileOrigin w i).2 ≤ y) (hy₂ : y ≤ (snakeTileOrigin w j).2) :
    ∃ k : Fin (w.length + 1), i ≤ k ∧ k ≤ j ∧ (snakeTileOrigin w k).2 = y := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    subst hji
    exact ⟨j, le_rfl, le_rfl, le_antisymm hy₁ hy₂⟩
  | succ d ih =>
    have hjpos : 0 < j.val := by omega
    let j' : Fin w.length := ⟨j.val - 1, by omega⟩
    have hj_eq : j = j'.succ := Fin.ext (by simp [j']; omega)
    have hstep0 : (snakeTileOrigin w j'.succ).2 =
        (snakeTileOrigin w j'.castSucc).2 + (w[j'.val]).vec.2 := by
      rw [snakeTileOrigin_succ]
      rfl
    have hstep : (snakeTileOrigin w j).2 =
        (snakeTileOrigin w j'.castSucc).2 + (w[j'.val]).vec.2 := by
      rwa [← hj_eq] at hstep0
    have hvec_le : (w[j'.val]).vec.2 ≤ 1 := by cases w[j'.val] <;> simp
    by_cases hyj : y = (snakeTileOrigin w j).2
    · exact ⟨j, hij, le_rfl, hyj.symm⟩
    · have hle : y ≤ (snakeTileOrigin w j'.castSucc).2 := by omega
      have hij' : i ≤ j'.castSucc := by
        change i.val ≤ j'.val
        simp only [j']; omega
      have hd' : j'.castSucc.val = i.val + d := by
        simp only [Fin.val_castSucc, j']; omega
      obtain ⟨k, hik, hkj', hky⟩ := ih hij' hle hd'
      exact ⟨k, hik, hkj'.trans (by change j'.val ≤ j.val; simp only [j']; omega), hky⟩

end TileOrigins

section SnakeGraphDef

/-- The four lattice corner vertices of the unit square with bottom-left corner $p$. -/
def unitSquareVertices (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}

/-- Definitional unfolding of `Combinatorics.Grid.unitSquareVertices`. -/
theorem unitSquareVertices_def (p : ℤ × ℤ) :
    unitSquareVertices p = {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)} := by rfl

/-- Membership characterization for `Combinatorics.Grid.unitSquareVertices`. -/
@[simp] theorem mem_unitSquareVertices {p v : ℤ × ℤ} :
    v ∈ unitSquareVertices p ↔
      v = p ∨ v = (p.1 + 1, p.2) ∨ v = (p.1, p.2 + 1) ∨ v = (p.1 + 1, p.2 + 1) := by
  simp only [unitSquareVertices_def, Finset.mem_insert, Finset.mem_singleton]

/-- Every unit square has exactly $4$ distinct lattice corner vertices. -/
theorem card_unitSquareVertices (p : ℤ × ℤ) : (unitSquareVertices p).card = 4 := by
  rw [unitSquareVertices_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

/-- The finite set of lattice vertices of the snake graph associated with the step word $w$. -/
def snakeVertices (w : List SnakeStep) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun k : Fin (w.length + 1) ↦ unitSquareVertices (snakeTileOrigin w k)

/-- Definitional unfolding of `Combinatorics.Grid.snakeVertices`. -/
theorem snakeVertices_def (w : List SnakeStep) :
    snakeVertices w =
      Finset.univ.biUnion fun k : Fin (w.length + 1) ↦
        unitSquareVertices (snakeTileOrigin w k) := by rfl

/-- Membership characterization for `Combinatorics.Grid.snakeVertices`. -/
@[simp] theorem mem_snakeVertices {w : List SnakeStep} {v : ℤ × ℤ} :
    v ∈ snakeVertices w ↔
      ∃ k : Fin (w.length + 1), v ∈ unitSquareVertices (snakeTileOrigin w k) := by
  simp only [snakeVertices_def, Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- The empty step word produces the single unit square at the origin. -/
@[simp] theorem snakeVertices_nil : snakeVertices [] = unitSquareVertices (0, 0) := by
  ext v
  simp only [mem_snakeVertices]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k = 0 := Fin.ext (by have := k.isLt; simp at this ⊢)
    rwa [hk0, snakeTileOrigin_zero] at hk
  · intro hv
    exact ⟨0, by rwa [snakeTileOrigin_zero]⟩

/-- The snake graph associated with a step word $w$, defined as the induced subgraph of
`Combinatorics.Grid.gridGraphZ2` on `Combinatorics.Grid.snakeVertices` $w$. -/
def snakeGraph (w : List SnakeStep) : SimpleGraph (snakeVertices w) :=
  polyominoGraph (snakeVertices w)

/-- Definitional unfolding of `Combinatorics.Grid.snakeGraph`. -/
theorem snakeGraph_def (w : List SnakeStep) :
    snakeGraph w = polyominoGraph (snakeVertices w) := by rfl

/-- Two vertices of `Combinatorics.Grid.snakeGraph` $w$ are adjacent if and only if they are
adjacent in `Combinatorics.Grid.gridGraphZ2`. -/
@[simp] theorem snakeGraph_adj {w : List SnakeStep} {u v : snakeVertices w} :
    (snakeGraph w).Adj u v ↔ gridGraphZ2.Adj u.1 v.1 := by rfl

/-- Adjacency in `Combinatorics.Grid.snakeGraph` is decidable. -/
instance instDecidableRelSnakeGraphAdj (w : List SnakeStep) :
    DecidableRel (snakeGraph w).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gridGraphZ2.Adj u.1 v.1))

/-- The bottom-left corner vertex of tile $T_k$ in `Combinatorics.Grid.snakeVertices` $w$. -/
def snakeTileBL (w : List SnakeStep) (k : Fin (w.length + 1)) : snakeVertices w :=
  ⟨snakeTileOrigin w k, mem_snakeVertices.mpr ⟨k, mem_unitSquareVertices.mpr (Or.inl rfl)⟩⟩

/-- The bottom-right corner vertex of tile $T_k$ in `Combinatorics.Grid.snakeVertices` $w$. -/
def snakeTileBR (w : List SnakeStep) (k : Fin (w.length + 1)) : snakeVertices w :=
  ⟨((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2),
    mem_snakeVertices.mpr ⟨k, mem_unitSquareVertices.mpr (Or.inr (Or.inl rfl))⟩⟩

/-- The top-left corner vertex of tile $T_k$ in `Combinatorics.Grid.snakeVertices` $w$. -/
def snakeTileTL (w : List SnakeStep) (k : Fin (w.length + 1)) : snakeVertices w :=
  ⟨((snakeTileOrigin w k).1, (snakeTileOrigin w k).2 + 1),
    mem_snakeVertices.mpr ⟨k, mem_unitSquareVertices.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩

/-- The top-right corner vertex of tile $T_k$ in `Combinatorics.Grid.snakeVertices` $w$. -/
def snakeTileTR (w : List SnakeStep) (k : Fin (w.length + 1)) : snakeVertices w :=
  ⟨((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2 + 1),
    mem_snakeVertices.mpr ⟨k, mem_unitSquareVertices.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩⟩

/-- Underlying lattice coordinate of `Combinatorics.Grid.snakeTileBL`. -/
@[simp] theorem snakeTileBL_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileBL w k : ℤ × ℤ) = snakeTileOrigin w k := by rfl

/-- Underlying lattice coordinate of `Combinatorics.Grid.snakeTileBR`. -/
@[simp] theorem snakeTileBR_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileBR w k : ℤ × ℤ) = ((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2) := by rfl

/-- Underlying lattice coordinate of `Combinatorics.Grid.snakeTileTL`. -/
@[simp] theorem snakeTileTL_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileTL w k : ℤ × ℤ) = ((snakeTileOrigin w k).1, (snakeTileOrigin w k).2 + 1) := by rfl

/-- Underlying lattice coordinate of `Combinatorics.Grid.snakeTileTR`. -/
@[simp] theorem snakeTileTR_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileTR w k : ℤ × ℤ) =
      ((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2 + 1) := by rfl

/-- The bottom boundary edge of tile $T_k$ in `Combinatorics.Grid.snakeGraph` $w$. -/
def snakeTileBottomEdge (w : List SnakeStep) (k : Fin (w.length + 1)) :
    Sym2 (snakeVertices w) :=
  s(snakeTileBL w k, snakeTileBR w k)

/-- Definitional unfolding of `Combinatorics.Grid.snakeTileBottomEdge`. -/
theorem snakeTileBottomEdge_def (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileBottomEdge w k = s(snakeTileBL w k, snakeTileBR w k) := by rfl

/-- The top boundary edge of tile $T_k$ in `Combinatorics.Grid.snakeGraph` $w$. -/
def snakeTileTopEdge (w : List SnakeStep) (k : Fin (w.length + 1)) :
    Sym2 (snakeVertices w) :=
  s(snakeTileTL w k, snakeTileTR w k)

/-- Definitional unfolding of `Combinatorics.Grid.snakeTileTopEdge`. -/
theorem snakeTileTopEdge_def (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileTopEdge w k = s(snakeTileTL w k, snakeTileTR w k) := by rfl

/-- The left boundary edge of tile $T_k$ in `Combinatorics.Grid.snakeGraph` $w$. -/
def snakeTileLeftEdge (w : List SnakeStep) (k : Fin (w.length + 1)) :
    Sym2 (snakeVertices w) :=
  s(snakeTileBL w k, snakeTileTL w k)

/-- Definitional unfolding of `Combinatorics.Grid.snakeTileLeftEdge`. -/
theorem snakeTileLeftEdge_def (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileLeftEdge w k = s(snakeTileBL w k, snakeTileTL w k) := by rfl

/-- The right boundary edge of tile $T_k$ in `Combinatorics.Grid.snakeGraph` $w$. -/
def snakeTileRightEdge (w : List SnakeStep) (k : Fin (w.length + 1)) :
    Sym2 (snakeVertices w) :=
  s(snakeTileBR w k, snakeTileTR w k)

/-- Definitional unfolding of `Combinatorics.Grid.snakeTileRightEdge`. -/
theorem snakeTileRightEdge_def (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileRightEdge w k = s(snakeTileBR w k, snakeTileTR w k) := by rfl

/-- Every tile's bottom boundary edge lies in the edge set of `Combinatorics.Grid.snakeGraph`. -/
theorem snakeTileBottomEdge_mem_edgeSet (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileBottomEdge w k ∈ (snakeGraph w).edgeSet := by
  rw [snakeTileBottomEdge_def, SimpleGraph.mem_edgeSet, snakeGraph_adj, snakeTileBL_val,
    snakeTileBR_val, gridGraphZ2_adj]
  omega

/-- Every tile's top boundary edge lies in the edge set of `Combinatorics.Grid.snakeGraph`. -/
theorem snakeTileTopEdge_mem_edgeSet (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileTopEdge w k ∈ (snakeGraph w).edgeSet := by
  rw [snakeTileTopEdge_def, SimpleGraph.mem_edgeSet, snakeGraph_adj, snakeTileTL_val,
    snakeTileTR_val, gridGraphZ2_adj]
  omega

/-- Every tile's left boundary edge lies in the edge set of `Combinatorics.Grid.snakeGraph`. -/
theorem snakeTileLeftEdge_mem_edgeSet (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileLeftEdge w k ∈ (snakeGraph w).edgeSet := by
  rw [snakeTileLeftEdge_def, SimpleGraph.mem_edgeSet, snakeGraph_adj, snakeTileBL_val,
    snakeTileTL_val, gridGraphZ2_adj]
  omega

/-- Every tile's right boundary edge lies in the edge set of `Combinatorics.Grid.snakeGraph`. -/
theorem snakeTileRightEdge_mem_edgeSet (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileRightEdge w k ∈ (snakeGraph w).edgeSet := by
  rw [snakeTileRightEdge_def, SimpleGraph.mem_edgeSet, snakeGraph_adj, snakeTileBR_val,
    snakeTileTR_val, gridGraphZ2_adj]
  omega

end SnakeGraphDef

section StructuralTheorems

private lemma mem_snakeVertices_le_last_fst {w : List SnakeStep} {v : ℤ × ℤ}
    (hv : v ∈ snakeVertices w) :
    v.1 ≤ (snakeTileOrigin w (Fin.last w.length)).1 + 1 := by
  obtain ⟨k, hk⟩ := mem_snakeVertices.mp hv
  have hmono : (snakeTileOrigin w k).1 ≤ (snakeTileOrigin w (Fin.last w.length)).1 :=
    snakeTileOrigin_fst_mono w (Fin.le_last k)
  rw [mem_unitSquareVertices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> omega

private lemma mem_snakeVertices_le_last_snd {w : List SnakeStep} {v : ℤ × ℤ}
    (hv : v ∈ snakeVertices w) :
    v.2 ≤ (snakeTileOrigin w (Fin.last w.length)).2 + 1 := by
  obtain ⟨k, hk⟩ := mem_snakeVertices.mp hv
  have hmono : (snakeTileOrigin w k).2 ≤ (snakeTileOrigin w (Fin.last w.length)).2 :=
    snakeTileOrigin_snd_mono w (Fin.le_last k)
  rw [mem_unitSquareVertices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> omega

/-- Appending one step $s$ to a word $w$ adjoins exactly two new lattice vertices to
`Combinatorics.Grid.snakeVertices` $w$, extending the final tile east or north. -/
theorem snakeVertices_append_step (w : List SnakeStep) (s : SnakeStep) :
    let p := snakeTileOrigin w (Fin.last w.length)
    snakeVertices (w ++ [s]) =
      snakeVertices w ∪
        match s with
        | .right => {(p.1 + 2, p.2), (p.1 + 2, p.2 + 1)}
        | .up => {(p.1, p.2 + 2), (p.1 + 1, p.2 + 2)} := by
  dsimp only
  generalize hp : snakeTileOrigin w (Fin.last w.length) = p
  ext v
  simp only [mem_snakeVertices, Finset.mem_union]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hlast : k = Fin.last (w ++ [s]).length
    · subst hlast
      rw [snakeTileOrigin_append_last, hp, mem_unitSquareVertices] at hk
      cases s with
      | right =>
        simp only [SnakeStep.vec_right, Prod.fst_add, Prod.snd_add, add_zero] at hk
        dsimp only
        rcases hk with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨Fin.last w.length, by
            rw [hp, mem_unitSquareVertices]
            exact Or.inr (Or.inl (Prod.ext rfl (add_zero _)))⟩
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Prod.ext (by omega) rfl)
        · exact Or.inl ⟨Fin.last w.length, by
            rw [hp, mem_unitSquareVertices]; exact Or.inr (Or.inr (Or.inr rfl))⟩
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Prod.ext (by omega) rfl)
      | up =>
        simp only [SnakeStep.vec_up, Prod.fst_add, Prod.snd_add, add_zero] at hk
        dsimp only
        rcases hk with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨Fin.last w.length, by
            rw [hp, mem_unitSquareVertices]
            exact Or.inr (Or.inr (Or.inl (Prod.ext (add_zero _) rfl)))⟩
        · exact Or.inl ⟨Fin.last w.length, by
            rw [hp, mem_unitSquareVertices]; exact Or.inr (Or.inr (Or.inr rfl))⟩
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Prod.ext rfl (by omega))
        · right
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Prod.ext rfl (by omega))
    · have hklt : k.val < w.length + 1 := by
        have h1 : k.val < (w ++ [s]).length + 1 := k.isLt
        have h2 : k.val ≠ (w ++ [s]).length := fun h ↦ hlast (Fin.ext h)
        simp only [List.length_append, List.length_singleton] at h1 h2
        omega
      let k' : Fin (w.length + 1) := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc.cast (by simp) := Fin.ext rfl
      rw [hk_eq, snakeTileOrigin_append_castSucc] at hk
      exact Or.inl ⟨k', hk⟩
  · rintro (⟨k, hk⟩ | hv)
    · refine ⟨k.castSucc.cast (by simp), ?_⟩
      rwa [snakeTileOrigin_append_castSucc]
    · refine ⟨Fin.last (w ++ [s]).length, ?_⟩
      rw [snakeTileOrigin_append_last, hp, mem_unitSquareVertices]
      cases s with
      | right =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [SnakeStep.vec_right, Prod.fst_add, Prod.snd_add, add_zero]
        rcases hv with rfl | rfl
        · exact Or.inr (Or.inl (Prod.ext (by ring) rfl))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext (by ring) rfl)))
      | up =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [SnakeStep.vec_up, Prod.fst_add, Prod.snd_add, add_zero]
        rcases hv with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl (by ring))))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl (by ring))))

/-- The snake graph associated with a word $w$ of length $m$ has exactly $2m + 4$ vertices. -/
theorem card_snakeVertices (w : List SnakeStep) :
    (snakeVertices w).card = 2 * w.length + 4 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [snakeVertices_nil, card_unitSquareVertices]
    simp
  | append_singleton w s ih =>
    rw [snakeVertices_append_step]
    generalize hp : snakeTileOrigin w (Fin.last w.length) = p
    cases s with
    | right =>
      have hdisj : Disjoint (snakeVertices w) {(p.1 + 2, p.2), (p.1 + 2, p.2 + 1)} := by
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        have hle := mem_snakeVertices_le_last_fst hv₁
        rw [hp] at hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂
        rcases hv₂ with rfl | rfl <;> omega
      have hne : ((p.1 + 2, p.2) : ℤ × ℤ) ≠ (p.1 + 2, p.2 + 1) := by
        intro h; have := (Prod.mk.inj h).2; omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, ih]
      simp; omega
    | up =>
      have hdisj : Disjoint (snakeVertices w) {(p.1, p.2 + 2), (p.1 + 1, p.2 + 2)} := by
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        have hle := mem_snakeVertices_le_last_snd hv₁
        rw [hp] at hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂
        rcases hv₂ with rfl | rfl <;> omega
      have hne : ((p.1, p.2 + 2) : ℤ × ℤ) ≠ (p.1 + 1, p.2 + 2) := by
        intro h; have := (Prod.mk.inj h).1; omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, ih]
      simp; omega

private lemma exists_tile_containing_horiz_adj (w : List SnakeStep) {u : ℤ × ℤ}
    (hu : u ∈ snakeVertices w) (hv : (u.1 + 1, u.2) ∈ snakeVertices w) :
    ∃ k : Fin (w.length + 1),
      u ∈ unitSquareVertices (snakeTileOrigin w k) ∧
        (u.1 + 1, u.2) ∈ unitSquareVertices (snakeTileOrigin w k) := by
  obtain ⟨i, hi⟩ := mem_snakeVertices.mp hu
  obtain ⟨j, hj⟩ := mem_snakeVertices.mp hv
  rw [mem_unitSquareVertices] at hi hj
  by_cases hi1 : (snakeTileOrigin w i).1 = u.1
  · refine ⟨i, mem_unitSquareVertices.mpr hi, mem_unitSquareVertices.mpr ?_⟩
    rcases hi with rfl | h | h | h
    · exact Or.inr (Or.inl rfl)
    · exfalso; have h1 := congrArg Prod.fst h; dsimp at h1; omega
    · have h2 := congrArg Prod.snd h; dsimp at h2
      exact Or.inr (Or.inr (Or.inr (Prod.ext (by omega) h2)))
    · exfalso; have h1 := congrArg Prod.fst h; dsimp at h1; omega
  · by_cases hj1 : (snakeTileOrigin w j).1 = u.1
    · refine ⟨j, mem_unitSquareVertices.mpr ?_, mem_unitSquareVertices.mpr hj⟩
      rcases hj with h | h | h | h
      · exfalso; have h1 := congrArg Prod.fst h; dsimp at h1; omega
      · have h2 := congrArg Prod.snd h; dsimp at h2
        exact Or.inl (Prod.ext hj1.symm h2)
      · exfalso; have h1 := congrArg Prod.fst h; dsimp at h1; omega
      · have h2 := congrArg Prod.snd h; dsimp at h2
        exact Or.inr (Or.inr (Or.inl (Prod.ext hj1.symm h2)))
    · have hpi1 : (snakeTileOrigin w i).1 = u.1 - 1 := by
        rcases hi with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨h1, _⟩; omega)
      have hpj1 : (snakeTileOrigin w j).1 = u.1 + 1 := by
        rcases hj with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨h1, _⟩; omega)
      have hij : i ≤ j := by
        by_contra hlt
        have hji : j ≤ i := le_of_not_ge hlt
        have hmono := snakeTileOrigin_fst_mono w hji
        omega
      obtain ⟨k, hik, hkj, hkx⟩ :=
        exists_snakeTileOrigin_fst_eq w hij (x := u.1) (by omega) (by omega)
      have hpi2 : u.2 ≤ (snakeTileOrigin w i).2 + 1 := by
        rcases hi with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨_, h2⟩; omega)
      have hpj2 : (snakeTileOrigin w j).2 ≤ u.2 := by
        rcases hj with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨_, h2⟩; omega)
      have hpk2_lo : (snakeTileOrigin w i).2 ≤ (snakeTileOrigin w k).2 :=
        snakeTileOrigin_snd_mono w hik
      have hpk2_hi : (snakeTileOrigin w k).2 ≤ (snakeTileOrigin w j).2 :=
        snakeTileOrigin_snd_mono w hkj
      have hcases : u.2 = (snakeTileOrigin w k).2 ∨ u.2 = (snakeTileOrigin w k).2 + 1 := by omega
      refine ⟨k, mem_unitSquareVertices.mpr ?_, mem_unitSquareVertices.mpr ?_⟩
      · rcases hcases with hy | hy
        · exact Or.inl (Prod.ext hkx.symm hy)
        · exact Or.inr (Or.inr (Or.inl (Prod.ext hkx.symm hy)))
      · rcases hcases with hy | hy
        · exact Or.inr (Or.inl (Prod.ext (by omega) hy))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext (by omega) hy)))

private lemma exists_tile_containing_vert_adj (w : List SnakeStep) {u : ℤ × ℤ}
    (hu : u ∈ snakeVertices w) (hv : (u.1, u.2 + 1) ∈ snakeVertices w) :
    ∃ k : Fin (w.length + 1),
      u ∈ unitSquareVertices (snakeTileOrigin w k) ∧
        (u.1, u.2 + 1) ∈ unitSquareVertices (snakeTileOrigin w k) := by
  obtain ⟨i, hi⟩ := mem_snakeVertices.mp hu
  obtain ⟨j, hj⟩ := mem_snakeVertices.mp hv
  rw [mem_unitSquareVertices] at hi hj
  by_cases hi2 : (snakeTileOrigin w i).2 = u.2
  · refine ⟨i, mem_unitSquareVertices.mpr hi, mem_unitSquareVertices.mpr ?_⟩
    rcases hi with rfl | h | h | h
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have h1 := congrArg Prod.fst h; dsimp at h1
      exact Or.inr (Or.inr (Or.inr (Prod.ext h1 (by omega))))
    · exfalso; have h2 := congrArg Prod.snd h; dsimp at h2; omega
    · exfalso; have h2 := congrArg Prod.snd h; dsimp at h2; omega
  · by_cases hj2 : (snakeTileOrigin w j).2 = u.2
    · refine ⟨j, mem_unitSquareVertices.mpr ?_, mem_unitSquareVertices.mpr hj⟩
      rcases hj with h | h | h | h
      · exfalso; have h2 := congrArg Prod.snd h; dsimp at h2; omega
      · exfalso; have h2 := congrArg Prod.snd h; dsimp at h2; omega
      · have h1 := congrArg Prod.fst h; dsimp at h1
        exact Or.inl (Prod.ext h1 hj2.symm)
      · have h1 := congrArg Prod.fst h; dsimp at h1
        exact Or.inr (Or.inl (Prod.ext h1 hj2.symm))
    · have hpi2 : (snakeTileOrigin w i).2 = u.2 - 1 := by
        rcases hi with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨_, h2⟩; omega)
      have hpj2 : (snakeTileOrigin w j).2 = u.2 + 1 := by
        rcases hj with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨_, h2⟩; omega)
      have hij : i ≤ j := by
        by_contra hlt
        have hji : j ≤ i := le_of_not_ge hlt
        have hmono := snakeTileOrigin_snd_mono w hji
        omega
      obtain ⟨k, hik, hkj, hky⟩ :=
        exists_snakeTileOrigin_snd_eq w hij (y := u.2) (by omega) (by omega)
      have hpi1 : u.1 ≤ (snakeTileOrigin w i).1 + 1 := by
        rcases hi with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨h1, _⟩; omega)
      have hpj1 : (snakeTileOrigin w j).1 ≤ u.1 := by
        rcases hj with h | h | h | h <;>
          (rcases Prod.ext_iff.mp h with ⟨h1, _⟩; omega)
      have hpk1_lo : (snakeTileOrigin w i).1 ≤ (snakeTileOrigin w k).1 :=
        snakeTileOrigin_fst_mono w hik
      have hpk1_hi : (snakeTileOrigin w k).1 ≤ (snakeTileOrigin w j).1 :=
        snakeTileOrigin_fst_mono w hkj
      have hcases : u.1 = (snakeTileOrigin w k).1 ∨ u.1 = (snakeTileOrigin w k).1 + 1 := by omega
      refine ⟨k, mem_unitSquareVertices.mpr ?_, mem_unitSquareVertices.mpr ?_⟩
      · rcases hcases with hx | hx
        · exact Or.inl (Prod.ext hx hky.symm)
        · exact Or.inr (Or.inl (Prod.ext hx hky.symm))
      · rcases hcases with hx | hx
        · exact Or.inr (Or.inr (Or.inl (Prod.ext hx (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext hx (by omega))))

/-- Two vertices of `Combinatorics.Grid.snakeGraph` $w$ are adjacent if and only if they form one
of the four boundary edges of some tile $T_k$. In particular, the induced grid graph contains no
spurious chord edges between non-adjacent tiles. -/
theorem snakeGraph_adj_iff_exists_tile (w : List SnakeStep) {u v : snakeVertices w} :
    (snakeGraph w).Adj u v ↔
      ∃ k : Fin (w.length + 1),
        s(u, v) = snakeTileBottomEdge w k ∨
        s(u, v) = snakeTileTopEdge w k ∨
        s(u, v) = snakeTileLeftEdge w k ∨
        s(u, v) = snakeTileRightEdge w k := by
  constructor
  · intro hadj
    have hgrid : gridGraphZ2.Adj u.1 v.1 := snakeGraph_adj.mp hadj
    have hex : ∃ k : Fin (w.length + 1),
        u.1 ∈ unitSquareVertices (snakeTileOrigin w k) ∧
        v.1 ∈ unitSquareVertices (snakeTileOrigin w k) := by
      rw [gridGraphZ2_adj_iff] at hgrid
      rcases hgrid with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
      · have hu_eq : u.1 = (v.1.1, v.1.2 + 1) := Prod.ext hx hy
        obtain ⟨k, hk1, hk2⟩ := exists_tile_containing_vert_adj w v.2 (hu_eq ▸ u.2)
        exact ⟨k, hu_eq.symm ▸ hk2, hk1⟩
      · have hv_eq : v.1 = (u.1.1, u.1.2 + 1) := Prod.ext hx.symm (by omega)
        obtain ⟨k, hk1, hk2⟩ := exists_tile_containing_vert_adj w u.2 (hv_eq ▸ v.2)
        exact ⟨k, hk1, hv_eq.symm ▸ hk2⟩
      · have hu_eq : u.1 = (v.1.1 + 1, v.1.2) := Prod.ext hx hy
        obtain ⟨k, hk1, hk2⟩ := exists_tile_containing_horiz_adj w v.2 (hu_eq ▸ u.2)
        exact ⟨k, hu_eq.symm ▸ hk2, hk1⟩
      · have hv_eq : v.1 = (u.1.1 + 1, u.1.2) := Prod.ext (by omega) hy.symm
        obtain ⟨k, hk1, hk2⟩ := exists_tile_containing_horiz_adj w u.2 (hv_eq ▸ v.2)
        exact ⟨k, hk1, hv_eq.symm ▸ hk2⟩
    obtain ⟨k, huk, hvk⟩ := hex
    refine ⟨k, ?_⟩
    rw [mem_unitSquareVertices] at huk hvk
    rw [gridGraphZ2_adj] at hgrid
    have hu_cases :
        u = snakeTileBL w k ∨ u = snakeTileBR w k ∨
        u = snakeTileTL w k ∨ u = snakeTileTR w k := by
      rcases huk with h | h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
    have hv_cases :
        v = snakeTileBL w k ∨ v = snakeTileBR w k ∨
        v = snakeTileTL w k ∨ v = snakeTileTR w k := by
      rcases hvk with h | h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
    rcases hu_cases with rfl | rfl | rfl | rfl <;>
      rcases hv_cases with rfl | rfl | rfl | rfl
    · simp only [snakeTileBL_val] at hgrid; omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · simp only [snakeTileBL_val, snakeTileTR_val] at hgrid; omega
    · exact Or.inl (Sym2.eq_swap)
    · simp only [snakeTileBR_val] at hgrid; omega
    · simp only [snakeTileBR_val, snakeTileTL_val] at hgrid; omega
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (Sym2.eq_swap)))
    · simp only [snakeTileTL_val, snakeTileBR_val] at hgrid; omega
    · simp only [snakeTileTL_val] at hgrid; omega
    · exact Or.inr (Or.inl rfl)
    · simp only [snakeTileTR_val, snakeTileBL_val] at hgrid; omega
    · exact Or.inr (Or.inr (Or.inr (Sym2.eq_swap)))
    · exact Or.inr (Or.inl (Sym2.eq_swap))
    · simp only [snakeTileTR_val] at hgrid; omega
  · rintro ⟨k, h | h | h | h⟩
    · have := snakeTileBottomEdge_mem_edgeSet w k
      rwa [← h, SimpleGraph.mem_edgeSet] at this
    · have := snakeTileTopEdge_mem_edgeSet w k
      rwa [← h, SimpleGraph.mem_edgeSet] at this
    · have := snakeTileLeftEdge_mem_edgeSet w k
      rwa [← h, SimpleGraph.mem_edgeSet] at this
    · have := snakeTileRightEdge_mem_edgeSet w k
      rwa [← h, SimpleGraph.mem_edgeSet] at this

/-- The vertex set of every snake graph is a polyomino in $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isPolyomino_snakeVertices (w : List SnakeStep) : IsPolyomino (snakeVertices w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : IsPolyomino ({(0, 0)} : Finset (ℤ × ℤ)) := isPolyomino_singleton (0, 0)
    have h1 : IsPolyomino (insert (1, 0) {(0, 0)}) :=
      h0.insert_of_adj (Finset.mem_singleton_self _) (by simp)
    have h2 : IsPolyomino (insert (0, 1) (insert (1, 0) {(0, 0)})) :=
      h1.insert_of_adj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by simp)
    have h3 : IsPolyomino (insert (1, 1) (insert (0, 1) (insert (1, 0) {(0, 0)}))) :=
      h2.insert_of_adj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (by simp)
    have heq : snakeVertices [] = insert (1, 1) (insert (0, 1) (insert (1, 0) {(0, 0)})) := by
      ext v
      simp only [snakeVertices_nil, mem_unitSquareVertices, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rwa [heq]
  | append_singleton w s ih =>
    set p := snakeTileOrigin w (Fin.last w.length)
    cases s with
    | right =>
      have hp1 : (p.1 + 1, p.2) ∈ snakeVertices w :=
        mem_snakeVertices.mpr ⟨Fin.last w.length, mem_unitSquareVertices.mpr (Or.inr (Or.inl rfl))⟩
      have hp2 : (p.1 + 1, p.2 + 1) ∈ snakeVertices w :=
        mem_snakeVertices.mpr
          ⟨Fin.last w.length, mem_unitSquareVertices.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      have h1 : IsPolyomino (insert (p.1 + 2, p.2) (snakeVertices w)) :=
        ih.insert_of_adj hp1 (by rw [gridGraphZ2_adj]; omega)
      have h2 : IsPolyomino (insert (p.1 + 2, p.2 + 1) (insert (p.1 + 2, p.2) (snakeVertices w))) :=
        h1.insert_of_adj (Finset.mem_insert_of_mem hp2) (by rw [gridGraphZ2_adj]; omega)
      have heq : snakeVertices (w ++ [.right]) =
          insert (p.1 + 2, p.2 + 1) (insert (p.1 + 2, p.2) (snakeVertices w)) := by
        rw [snakeVertices_append_step]
        ext v
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rwa [heq]
    | up =>
      have hp1 : (p.1, p.2 + 1) ∈ snakeVertices w :=
        mem_snakeVertices.mpr
          ⟨Fin.last w.length, mem_unitSquareVertices.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      have hp2 : (p.1 + 1, p.2 + 1) ∈ snakeVertices w :=
        mem_snakeVertices.mpr
          ⟨Fin.last w.length, mem_unitSquareVertices.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      have h1 : IsPolyomino (insert (p.1, p.2 + 2) (snakeVertices w)) :=
        ih.insert_of_adj hp1 (by rw [gridGraphZ2_adj]; omega)
      have h2 : IsPolyomino (insert (p.1 + 1, p.2 + 2) (insert (p.1, p.2 + 2) (snakeVertices w))) :=
        h1.insert_of_adj (Finset.mem_insert_of_mem hp2) (by rw [gridGraphZ2_adj]; omega)
      have heq : snakeVertices (w ++ [.up]) =
          insert (p.1 + 1, p.2 + 2) (insert (p.1, p.2 + 2) (snakeVertices w)) := by
        rw [snakeVertices_append_step]
        ext v
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rwa [heq]

/-- Every snake graph `Combinatorics.Grid.snakeGraph` $w$ is connected. -/
theorem snakeGraph_connected (w : List SnakeStep) : (snakeGraph w).Connected :=
  (isPolyomino_snakeVertices w).connected

/-- When step $w[k]$ is `right`, the right edge of tile $T_k$ coincides with the left edge of
tile $T_{k+1}$. -/
theorem sharedEdge_right (w : List SnakeStep) (k : Fin w.length) (h : w[k.val] = .right) :
    snakeTileRightEdge w k.castSucc = snakeTileLeftEdge w k.succ := by
  have horig : snakeTileOrigin w k.succ = snakeTileOrigin w k.castSucc + (1, 0) := by
    rw [snakeTileOrigin_succ, h, SnakeStep.vec_right]
  have h1 : snakeTileBR w k.castSucc = snakeTileBL w k.succ := by
    apply Subtype.ext
    rw [snakeTileBR_val, snakeTileBL_val, horig]
    apply Prod.ext <;> simp
  have h2 : snakeTileTR w k.castSucc = snakeTileTL w k.succ := by
    apply Subtype.ext
    rw [snakeTileTR_val, snakeTileTL_val, horig]
    apply Prod.ext <;> simp
  rw [snakeTileRightEdge_def, snakeTileLeftEdge_def, h1, h2]

/-- When step $w[k]$ is `up`, the top edge of tile $T_k$ coincides with the bottom edge of
tile $T_{k+1}$. -/
theorem sharedEdge_up (w : List SnakeStep) (k : Fin w.length) (h : w[k.val] = .up) :
    snakeTileTopEdge w k.castSucc = snakeTileBottomEdge w k.succ := by
  have horig : snakeTileOrigin w k.succ = snakeTileOrigin w k.castSucc + (0, 1) := by
    rw [snakeTileOrigin_succ, h, SnakeStep.vec_up]
  have h1 : snakeTileTL w k.castSucc = snakeTileBL w k.succ := by
    apply Subtype.ext
    rw [snakeTileTL_val, snakeTileBL_val, horig]
    apply Prod.ext <;> simp
  have h2 : snakeTileTR w k.castSucc = snakeTileBR w k.succ := by
    apply Subtype.ext
    rw [snakeTileTR_val, snakeTileBR_val, horig]
    apply Prod.ext <;> simp
  rw [snakeTileTopEdge_def, snakeTileBottomEdge_def, h1, h2]

end StructuralTheorems

section StraightAndZigzag

/-- The step word of length $n$ consisting solely of right steps, producing a horizontal strip of
$n + 1$ square tiles. -/
def straightSnakeWord (n : ℕ) : List SnakeStep :=
  List.replicate n .right

/-- Definitional unfolding of `Combinatorics.Grid.straightSnakeWord`. -/
theorem straightSnakeWord_def (n : ℕ) :
    straightSnakeWord n = List.replicate n .right := by rfl

/-- The length of `Combinatorics.Grid.straightSnakeWord` $n$ is $n$. -/
@[simp] theorem length_straightSnakeWord (n : ℕ) : (straightSnakeWord n).length = n := by
  simp [straightSnakeWord_def]

/-- Every entry of `Combinatorics.Grid.straightSnakeWord` $n$ is a right step. -/
@[simp] theorem getElem_straightSnakeWord (n : ℕ) (i : ℕ)
    (hi : i < (straightSnakeWord n).length) :
    (straightSnakeWord n)[i] = .right := by
  simp [straightSnakeWord_def]

/-- The alternating step word of length $n$ starting with `up, right, up, right, ...`, producing a
zigzag snake graph of $n + 1$ square tiles. -/
def zigzagSnakeWord (n : ℕ) : List SnakeStep :=
  (List.range n).map fun i ↦ if Even i then .up else .right

/-- Definitional unfolding of `Combinatorics.Grid.zigzagSnakeWord`. -/
theorem zigzagSnakeWord_def (n : ℕ) :
    zigzagSnakeWord n = (List.range n).map fun i ↦ if Even i then .up else .right := by rfl

/-- The length of `Combinatorics.Grid.zigzagSnakeWord` $n$ is $n$. -/
@[simp] theorem length_zigzagSnakeWord (n : ℕ) : (zigzagSnakeWord n).length = n := by
  simp [zigzagSnakeWord_def]

/-- The $i$-th entry of `Combinatorics.Grid.zigzagSnakeWord` $n$ is `up` for even $i$ and `right`
for odd $i$. -/
@[simp] theorem getElem_zigzagSnakeWord (n : ℕ) (i : ℕ)
    (hi : i < (zigzagSnakeWord n).length) :
    (zigzagSnakeWord n)[i] = if Even i then .up else .right := by
  simp [zigzagSnakeWord_def]

/-- The vertex set of the straight snake graph with $n$ tiles (for $n = 0$, the single vertical
edge $\{(0, 0), (0, 1)\}$). -/
def straightSnakeVertices (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (n + 1)).biUnion fun i ↦ {((i : ℤ), 0), ((i : ℤ), 1)}

/-- Definitional unfolding of `Combinatorics.Grid.straightSnakeVertices`. -/
theorem straightSnakeVertices_def (n : ℕ) :
    straightSnakeVertices n =
      (Finset.range (n + 1)).biUnion fun i ↦ {((i : ℤ), 0), ((i : ℤ), 1)} := by rfl

/-- Membership characterization for `Combinatorics.Grid.straightSnakeVertices`. -/
@[simp] theorem mem_straightSnakeVertices {n : ℕ} {v : ℤ × ℤ} :
    v ∈ straightSnakeVertices n ↔ 0 ≤ v.1 ∧ v.1 ≤ n ∧ (v.2 = 0 ∨ v.2 = 1) := by
  simp only [straightSnakeVertices_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩ <;> simp <;> omega
  · rintro ⟨h0, hle, h2⟩
    refine ⟨v.1.toNat, by omega, ?_⟩
    rcases h2 with h2 | h2
    · left; exact Prod.ext (by omega) h2
    · right; exact Prod.ext (by omega) h2

/-- The straight snake graph with $n$ tiles has exactly $2n + 2$ vertices. -/
theorem card_straightSnakeVertices (n : ℕ) : (straightSnakeVertices n).card = 2 * n + 2 := by
  rw [straightSnakeVertices_def, Finset.card_biUnion]
  · have hpair : ∀ i ∈ Finset.range (n + 1),
        ({((i : ℤ), 0), ((i : ℤ), 1)} : Finset (ℤ × ℤ)).card = 2 := fun i _ ↦
      Finset.card_pair (by intro h; have := (Prod.mk.inj h).2; omega)
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
      have := (Prod.mk.inj h).1 <;> omega

/-- Exact tile-origin formula for `Combinatorics.Grid.straightSnakeWord`: tile $T_k$ sits at
$(k, 0)$. -/
theorem snakeTileOrigin_straightSnakeWord (n : ℕ)
    (k : Fin ((straightSnakeWord n).length + 1)) :
    snakeTileOrigin (straightSnakeWord n) k = ((k.val : ℤ), 0) := by
  have hk : k.val ≤ n := by
    have h1 := k.isLt
    have h2 := length_straightSnakeWord n
    omega
  rw [snakeTileOrigin_def]
  have htake : (straightSnakeWord n).take k.val = List.replicate k.val .right := by
    generalize k.val = m at hk ⊢
    rw [straightSnakeWord_def, List.take_replicate, Nat.min_eq_left hk]
  rw [htake]
  have h1 : (List.replicate k.val SnakeStep.right).count .right = k.val := by simp
  have h2 : (List.replicate k.val SnakeStep.right).count .up = 0 := by simp [List.count_replicate]
  rw [h1, h2]
  simp

/-- For $n \ge 0$, `Combinatorics.Grid.straightSnakeVertices` $(n + 1)$ coincides with
`Combinatorics.Grid.snakeVertices` of `Combinatorics.Grid.straightSnakeWord` $n$. -/
theorem straightSnakeVertices_succ_eq_snakeVertices (n : ℕ) :
    straightSnakeVertices (n + 1) = snakeVertices (straightSnakeWord n) := by
  ext v
  simp only [mem_straightSnakeVertices, mem_snakeVertices]
  constructor
  · rintro ⟨h0, hle, hy⟩
    by_cases htop : v.1 = (n : ℤ) + 1
    · refine ⟨⟨n, by rw [length_straightSnakeWord]; omega⟩, ?_⟩
      rw [snakeTileOrigin_straightSnakeWord, mem_unitSquareVertices]
      rcases hy with hy | hy
      · exact Or.inr (Or.inl (Prod.ext (by omega) hy))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext (by omega) hy)))
    · refine ⟨⟨v.1.toNat, by rw [length_straightSnakeWord]; omega⟩, ?_⟩
      rw [snakeTileOrigin_straightSnakeWord, mem_unitSquareVertices]
      rcases hy with hy | hy
      · exact Or.inl (Prod.ext (by dsimp; omega) hy)
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by dsimp; omega) hy)))
  · rintro ⟨k, hk⟩
    rw [snakeTileOrigin_straightSnakeWord, mem_unitSquareVertices] at hk
    have hk_le : k.val ≤ n := by
      have h1 := k.isLt
      have h2 := length_straightSnakeWord n
      omega
    rcases hk with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- The straight snake graph with $n$ square tiles (a single vertical edge when $n = 0$). -/
def straightSnakeGraph (n : ℕ) : SimpleGraph (straightSnakeVertices n) :=
  polyominoGraph (straightSnakeVertices n)

/-- Definitional unfolding of `Combinatorics.Grid.straightSnakeGraph`. -/
theorem straightSnakeGraph_def (n : ℕ) :
    straightSnakeGraph n = polyominoGraph (straightSnakeVertices n) := by rfl

/-- Adjacency in `Combinatorics.Grid.straightSnakeGraph` $n$ is induced from
`Combinatorics.Grid.gridGraphZ2`. -/
@[simp] theorem straightSnakeGraph_adj {n : ℕ} {u v : straightSnakeVertices n} :
    (straightSnakeGraph n).Adj u v ↔ gridGraphZ2.Adj u.1 v.1 := by rfl

/-- Adjacency in `Combinatorics.Grid.straightSnakeGraph` is decidable. -/
instance instDecidableRelStraightSnakeGraphAdj (n : ℕ) :
    DecidableRel (straightSnakeGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gridGraphZ2.Adj u.1 v.1))

/-- The vertex set of the zigzag snake graph with $n$ square tiles (for $n = 0$, the single
horizontal edge $\{(0, 0), (1, 0)\}$). -/
def zigzagSnakeVertices : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0), (1, 0)}
  | n + 1 => snakeVertices (zigzagSnakeWord n)

/-- Definitional unfolding of `Combinatorics.Grid.zigzagSnakeVertices`. -/
theorem zigzagSnakeVertices_def :
    zigzagSnakeVertices =
      fun n ↦ match n with
      | 0 => {(0, 0), (1, 0)}
      | n + 1 => snakeVertices (zigzagSnakeWord n) := by rfl

/-- The $0$-tile zigzag snake graph has vertex set $\{(0, 0), (1, 0)\}$. -/
@[simp] theorem zigzagSnakeVertices_zero :
    zigzagSnakeVertices 0 = {(0, 0), (1, 0)} := by rfl

/-- For $n \ge 0$, the $(n + 1)$-tile zigzag snake graph has vertex set
`Combinatorics.Grid.snakeVertices` (`Combinatorics.Grid.zigzagSnakeWord` $n$). -/
@[simp] theorem zigzagSnakeVertices_succ (n : ℕ) :
    zigzagSnakeVertices (n + 1) = snakeVertices (zigzagSnakeWord n) := by rfl

/-- The zigzag snake graph with $n$ tiles has exactly $2n + 2$ vertices. -/
theorem card_zigzagSnakeVertices (n : ℕ) : (zigzagSnakeVertices n).card = 2 * n + 2 := by
  cases n with
  | zero =>
    rw [zigzagSnakeVertices_zero, Finset.card_pair]
    intro h; have := (Prod.mk.inj h).1; omega
  | succ n =>
    rw [zigzagSnakeVertices_succ, card_snakeVertices, length_zigzagSnakeWord]
    omega

/-- The zigzag snake graph with $n$ square tiles (a single horizontal edge when $n = 0$). -/
def zigzagSnakeGraph (n : ℕ) : SimpleGraph (zigzagSnakeVertices n) :=
  polyominoGraph (zigzagSnakeVertices n)

/-- Definitional unfolding of `Combinatorics.Grid.zigzagSnakeGraph`. -/
theorem zigzagSnakeGraph_def (n : ℕ) :
    zigzagSnakeGraph n = polyominoGraph (zigzagSnakeVertices n) := by rfl

/-- Adjacency in `Combinatorics.Grid.zigzagSnakeGraph` $n$ is induced from
`Combinatorics.Grid.gridGraphZ2`. -/
@[simp] theorem zigzagSnakeGraph_adj {n : ℕ} {u v : zigzagSnakeVertices n} :
    (zigzagSnakeGraph n).Adj u v ↔ gridGraphZ2.Adj u.1 v.1 := by rfl

/-- Adjacency in `Combinatorics.Grid.zigzagSnakeGraph` is decidable. -/
instance instDecidableRelZigzagSnakeGraphAdj (n : ℕ) :
    DecidableRel (zigzagSnakeGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gridGraphZ2.Adj u.1 v.1))

/-- Exact tile-origin formula for `Combinatorics.Grid.zigzagSnakeWord`: tile $T_k$ sits at
$(\lfloor k / 2 \rfloor, \lfloor (k + 1) / 2 \rfloor)$. -/
theorem snakeTileOrigin_zigzagSnakeWord (n : ℕ)
    (k : Fin ((zigzagSnakeWord n).length + 1)) :
    snakeTileOrigin (zigzagSnakeWord n) k =
      ((k.val : ℤ) / 2, ((k.val : ℤ) + 1) / 2) := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    change snakeTileOrigin (zigzagSnakeWord n) 0 = _
    simp [snakeTileOrigin_zero]
  | succ m ih =>
    have hm_lt : m < (zigzagSnakeWord n).length := Nat.lt_of_succ_lt_succ hm
    let km : Fin (zigzagSnakeWord n).length := ⟨m, hm_lt⟩
    have hsucc : (⟨m + 1, hm⟩ : Fin ((zigzagSnakeWord n).length + 1)) = km.succ := rfl
    have hprev := ih (Nat.lt_trans hm_lt (Nat.lt_succ_self _))
    rw [hsucc, snakeTileOrigin_succ]
    change snakeTileOrigin (zigzagSnakeWord n) ⟨m, _⟩ +
        ((zigzagSnakeWord n)[m]'hm_lt).vec = _
    rw [hprev, getElem_zigzagSnakeWord]
    have hval : (km.succ : ℕ) = m + 1 := rfl
    rw [hval]
    by_cases hev : Even m
    · simp only [hev, ↓reduceIte, SnakeStep.vec_up, Prod.mk_add_mk, add_zero]
      obtain ⟨r, rfl⟩ := hev
      apply Prod.ext <;> omega
    · simp only [hev, ↓reduceIte, SnakeStep.vec_right, Prod.mk_add_mk, add_zero]
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨r, rfl⟩ := hev
      apply Prod.ext <;> omega

/-- Every straight snake vertex set is a polyomino. -/
theorem isPolyomino_straightSnakeVertices (n : ℕ) : IsPolyomino (straightSnakeVertices n) := by
  cases n with
  | zero =>
    have h0 : IsPolyomino ({(0, 0)} : Finset (ℤ × ℤ)) := isPolyomino_singleton (0, 0)
    have h1 : IsPolyomino (insert (0, 1) {(0, 0)}) :=
      h0.insert_of_adj (Finset.mem_singleton_self _) (by simp)
    have heq : straightSnakeVertices 0 = insert (0, 1) {(0, 0)} := by
      ext v
      simp only [mem_straightSnakeVertices, Nat.cast_zero, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]
      omega
    rwa [heq]
  | succ n =>
    rw [straightSnakeVertices_succ_eq_snakeVertices]
    exact isPolyomino_snakeVertices (straightSnakeWord n)

/-- Every zigzag snake vertex set is a polyomino. -/
theorem isPolyomino_zigzagSnakeVertices (n : ℕ) : IsPolyomino (zigzagSnakeVertices n) := by
  cases n with
  | zero =>
    have h0 : IsPolyomino ({(0, 0)} : Finset (ℤ × ℤ)) := isPolyomino_singleton (0, 0)
    have h1 : IsPolyomino (insert (1, 0) {(0, 0)}) :=
      h0.insert_of_adj (Finset.mem_singleton_self _) (by simp)
    have heq : zigzagSnakeVertices 0 = insert (1, 0) {(0, 0)} := by
      ext v
      simp only [zigzagSnakeVertices_zero, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rwa [heq]
  | succ n =>
    rw [zigzagSnakeVertices_succ]
    exact isPolyomino_snakeVertices (zigzagSnakeWord n)

end StraightAndZigzag

section ConcreteWitnesses

/-- Concrete witness: the straight snake graph for `straightSnakeWord 3` has $10$ vertices. -/
theorem card_snakeVertices_straightSnakeWord_three :
    (snakeVertices (straightSnakeWord 3)).card = 10 := by
  rw [card_snakeVertices, length_straightSnakeWord]

/-- Concrete witness: the final tile of `straightSnakeWord 3` has origin $(3, 0)$. -/
theorem snakeTileOrigin_straightSnakeWord_three_last :
    snakeTileOrigin (straightSnakeWord 3) (Fin.last _) = (3, 0) := by
  rw [snakeTileOrigin_straightSnakeWord]
  simp

/-- Concrete witness: the zigzag snake graph for `zigzagSnakeWord 4` has $12$ vertices. -/
theorem card_snakeVertices_zigzagSnakeWord_four :
    (snakeVertices (zigzagSnakeWord 4)).card = 12 := by
  rw [card_snakeVertices, length_zigzagSnakeWord]

/-- Concrete witness: the final tile of `zigzagSnakeWord 4` has origin $(2, 2)$. -/
theorem snakeTileOrigin_zigzagSnakeWord_four_last :
    snakeTileOrigin (zigzagSnakeWord 4) (Fin.last _) = (2, 2) := by
  rw [snakeTileOrigin_zigzagSnakeWord]
  simp

end ConcreteWitnesses

end Combinatorics.Grid
