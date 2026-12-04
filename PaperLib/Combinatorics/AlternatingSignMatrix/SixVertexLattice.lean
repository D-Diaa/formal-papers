module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Six-Vertex Lattice Model

This module develops the combinatorial and algebraic foundations of the **six-vertex model**
(ice-type lattice model) on rectangular grids, following Baxter (*Exactly Solved Models in
Statistical Mechanics*, 1982) and Kuperberg (*Another proof of the alternating-sign matrix
conjecture*, 1996).

At each lattice vertex `(r, c)` of an `n × m` grid, the four incident horizontal and vertical
edges carry boolean orientations (`false` for left/down arrows, `true` for right/up arrows)
subject to the **ice rule** (arrow conservation): the number of incoming arrows equals the number
of outgoing arrows. This leaves six admissible local vertex configurations `a₁, a₂, b₁, b₂, c₁, c₂`,
weighted by position-dependent Boltzmann weights `Weights α β R`.

## Main declarations

* `Combinatorics.SixVertex.VertexType`: the six ice-rule vertex configurations
  `a₁, a₂, b₁, b₂, c₁, c₂`, their boundary edge tuple `VertexType.edges`, the inverse lookup
  `vertexTypeOfEdges`, round-trip lemmas (`vertexTypeOfEdges_edges`,
  `edges_of_vertexTypeOfEdges_eq_some`), and the conservation equivalence
  `isSome_vertexTypeOfEdges_iff`.
* `Combinatorics.SixVertex.Weights`: position-dependent Boltzmann weights over a ring `R`,
  vertex evaluation `Weights.eval`, and semiring homomorphism pushforward `Weights.map`.
* `Combinatorics.SixVertex.BoundaryCondition`: fixed boolean orientations on the left, right,
  top, and bottom boundaries of an `n × m` grid.
* `Combinatorics.SixVertex.AdmissibleState`: ice-rule-consistent grid configurations matching a
  given `BoundaryCondition n m`, equipped with `DecidableEq`, `Fintype`, local vertex lookup
  `AdmissibleState.vertexAt`, Boltzmann configuration weight `AdmissibleState.weight`, and the
  partition function `partitionFunction`.
* `Combinatorics.SixVertex.AdmissibleState.row_flow_conservation` and
  `Combinatorics.SixVertex.AdmissibleState.total_boundary_conservation`: row-by-row and global
  arrow-flux conservation laws.
* `Combinatorics.SixVertex.dwbcBoundary` and `Combinatorics.SixVertex.dwbcPartitionFunction`:
  Domain-Wall Boundary Conditions (DWBC) on an `n × n` grid together with exact evaluations for
  `n = 0, 1, 2, 3` (`dwbcPartitionFunction_zero`, `dwbcPartitionFunction_one`,
  `dwbcPartitionFunction_two`, `card_admissibleState_dwbc_three`, `dwbcPartitionFunction_three`).
-/

@[expose] public section

namespace Combinatorics.SixVertex

/-! ### Local Vertex Types and the Ice Rule -/

/-- The six local vertex configurations of the six-vertex (ice-type) lattice model. -/
inductive VertexType
  | a₁
  | a₂
  | b₁
  | b₂
  | c₁
  | c₂
  deriving DecidableEq, Repr

/-- Equivalence between `VertexType` and `Fin 6`. -/
def VertexType.equivFin : VertexType ≃ Fin 6 where
  toFun
    | .a₁ => 0
    | .a₂ => 1
    | .b₁ => 2
    | .b₂ => 3
    | .c₁ => 4
    | .c₂ => 5
  invFun
    | ⟨0, _⟩ => .a₁
    | ⟨1, _⟩ => .a₂
    | ⟨2, _⟩ => .b₁
    | ⟨3, _⟩ => .b₂
    | ⟨4, _⟩ => .c₁
    | ⟨5, _⟩ => .c₂
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeVertexType : Fintype VertexType :=
  Fintype.ofEquiv _ VertexType.equivFin.symm

/-- The incident edge orientations `(left, top, right, bottom)` of a `VertexType`, where `false`
denotes a left- or downward-pointing arrow and `true` denotes a right- or upward-pointing arrow. -/
def VertexType.edges : VertexType → Bool × Bool × Bool × Bool
  | .a₁ => (false, false, false, false)
  | .a₂ => (true, true, true, true)
  | .b₁ => (false, true, false, true)
  | .b₂ => (true, false, true, false)
  | .c₁ => (false, true, true, false)
  | .c₂ => (true, false, false, true)

@[simp]
theorem VertexType.edges_a₁ : VertexType.a₁.edges = (false, false, false, false) := rfl

@[simp]
theorem VertexType.edges_a₂ : VertexType.a₂.edges = (true, true, true, true) := rfl

@[simp]
theorem VertexType.edges_b₁ : VertexType.b₁.edges = (false, true, false, true) := rfl

@[simp]
theorem VertexType.edges_b₂ : VertexType.b₂.edges = (true, false, true, false) := rfl

@[simp]
theorem VertexType.edges_c₁ : VertexType.c₁.edges = (false, true, true, false) := rfl

@[simp]
theorem VertexType.edges_c₂ : VertexType.c₂.edges = (true, false, false, true) := rfl

/-- Partial inverse of `VertexType.edges`: returns `some v` when `(l, t, r, b)` satisfies the
ice rule `l + t = r + b`, and `none` otherwise. -/
def vertexTypeOfEdges (l t r b : Bool) : Option VertexType :=
  match l, t, r, b with
  | false, false, false, false => some .a₁
  | true, true, true, true => some .a₂
  | false, true, false, true => some .b₁
  | true, false, true, false => some .b₂
  | false, true, true, false => some .c₁
  | true, false, false, true => some .c₂
  | _, _, _, _ => none

/-- Definitional unfolding lemma for `vertexTypeOfEdges`. -/
theorem vertexTypeOfEdges_def (l t r b : Bool) :
    vertexTypeOfEdges l t r b =
      match l, t, r, b with
      | false, false, false, false => some .a₁
      | true, true, true, true => some .a₂
      | false, true, false, true => some .b₁
      | true, false, true, false => some .b₂
      | false, true, true, false => some .c₁
      | true, false, false, true => some .c₂
      | _, _, _, _ => none := rfl

@[simp]
theorem vertexTypeOfEdges_a₁ : vertexTypeOfEdges false false false false = some .a₁ := rfl

@[simp]
theorem vertexTypeOfEdges_a₂ : vertexTypeOfEdges true true true true = some .a₂ := rfl

@[simp]
theorem vertexTypeOfEdges_b₁ : vertexTypeOfEdges false true false true = some .b₁ := rfl

@[simp]
theorem vertexTypeOfEdges_b₂ : vertexTypeOfEdges true false true false = some .b₂ := rfl

@[simp]
theorem vertexTypeOfEdges_c₁ : vertexTypeOfEdges false true true false = some .c₁ := rfl

@[simp]
theorem vertexTypeOfEdges_c₂ : vertexTypeOfEdges true false false true = some .c₂ := rfl

/-- Decoding the edge tuple of any vertex type recovers that vertex type. -/
@[simp]
theorem vertexTypeOfEdges_edges (v : VertexType) :
    vertexTypeOfEdges v.edges.1 v.edges.2.1 v.edges.2.2.1 v.edges.2.2.2 = some v := by
  cases v <;> rfl

/-- If `vertexTypeOfEdges l t r b` produces `some v`, then `v.edges` equals `(l, t, r, b)`. -/
theorem edges_of_vertexTypeOfEdges_eq_some {l t r b : Bool} {v : VertexType}
    (h : vertexTypeOfEdges l t r b = some v) : v.edges = (l, t, r, b) := by
  cases l <;> cases t <;> cases r <;> cases b <;> cases h <;> rfl

/-- Four incident boolean edge orientations determine a valid six-vertex configuration if and only
if path-conservation (the ice rule) `l.toNat + t.toNat = r.toNat + b.toNat` holds. -/
theorem isSome_vertexTypeOfEdges_iff (l t r b : Bool) :
    (vertexTypeOfEdges l t r b).isSome ↔ l.toNat + t.toNat = r.toNat + b.toNat := by
  cases l <;> cases t <;> cases r <;> cases b <;> decide

/-- Characterization of `vertexTypeOfEdges l t r b = some v` in terms of `v.edges`. -/
theorem vertexTypeOfEdges_eq_some_iff (l t r b : Bool) (v : VertexType) :
    vertexTypeOfEdges l t r b = some v ↔ v.edges = (l, t, r, b) := by
  refine ⟨edges_of_vertexTypeOfEdges_eq_some, fun h ↦ ?_⟩
  have h1 : v.edges.1 = l := congrArg Prod.fst h
  have h2 : v.edges.2.1 = t := congrArg (fun p ↦ p.2.1) h
  have h3 : v.edges.2.2.1 = r := congrArg (fun p ↦ p.2.2.1) h
  have h4 : v.edges.2.2.2 = b := congrArg (fun p ↦ p.2.2.2) h
  rw [← h1, ← h2, ← h3, ← h4]
  exact vertexTypeOfEdges_edges v

/-! ### Boltzmann Weights -/

/-- Position-dependent Boltzmann weights assigning an element of `R` to each of the six vertex
types at every pair `(i, j) : α × β`. -/
@[ext]
structure Weights (α : Type*) (β : Type*) (R : Type*) where
  /-- Boltzmann weight for vertex type `a₁`. -/
  a₁ : α → β → R
  /-- Boltzmann weight for vertex type `a₂`. -/
  a₂ : α → β → R
  /-- Boltzmann weight for vertex type `b₁`. -/
  b₁ : α → β → R
  /-- Boltzmann weight for vertex type `b₂`. -/
  b₂ : α → β → R
  /-- Boltzmann weight for vertex type `c₁`. -/
  c₁ : α → β → R
  /-- Boltzmann weight for vertex type `c₂`. -/
  c₂ : α → β → R

/-- Evaluate the Boltzmann weight of vertex type `v` at spectral parameters `(i, j)`. -/
def Weights.eval {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) : VertexType → R
  | .a₁ => W.a₁ i j
  | .a₂ => W.a₂ i j
  | .b₁ => W.b₁ i j
  | .b₂ => W.b₂ i j
  | .c₁ => W.c₁ i j
  | .c₂ => W.c₂ i j

/-- Definitional unfolding lemma for `Weights.eval`. -/
theorem Weights.eval_def {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) (v : VertexType) :
    W.eval i j v =
      match v with
      | .a₁ => W.a₁ i j
      | .a₂ => W.a₂ i j
      | .b₁ => W.b₁ i j
      | .b₂ => W.b₂ i j
      | .c₁ => W.c₁ i j
      | .c₂ => W.c₂ i j := by
  cases v <;> rfl

@[simp]
theorem Weights.eval_a₁ {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) : W.eval i j .a₁ = W.a₁ i j := rfl

@[simp]
theorem Weights.eval_a₂ {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) : W.eval i j .a₂ = W.a₂ i j := rfl

@[simp]
theorem Weights.eval_b₁ {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) : W.eval i j .b₁ = W.b₁ i j := rfl

@[simp]
theorem Weights.eval_b₂ {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) : W.eval i j .b₂ = W.b₂ i j := rfl

@[simp]
theorem Weights.eval_c₁ {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) : W.eval i j .c₁ = W.c₁ i j := rfl

@[simp]
theorem Weights.eval_c₂ {α : Type*} {β : Type*} {R : Type*}
    (W : Weights α β R) (i : α) (j : β) : W.eval i j .c₂ = W.c₂ i j := rfl

/-- Push forward a system of Boltzmann weights along a semiring homomorphism `f : R →+* S`. -/
def Weights.map {α : Type*} {β : Type*} {R : Type*} {S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S) (W : Weights α β R) : Weights α β S where
  a₁ i j := f (W.a₁ i j)
  a₂ i j := f (W.a₂ i j)
  b₁ i j := f (W.b₁ i j)
  b₂ i j := f (W.b₂ i j)
  c₁ i j := f (W.c₁ i j)
  c₂ i j := f (W.c₂ i j)

@[simp]
theorem Weights.map_eval {α : Type*} {β : Type*} {R : Type*} {S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S) (W : Weights α β R)
    (i : α) (j : β) (v : VertexType) :
    (W.map f).eval i j v = f (W.eval i j v) := by
  cases v <;> rfl

/-! ### Boundary Conditions, Admissible States, and Partition Functions -/

/-- Fixed boundary edge orientations on an `n × m` rectangular lattice. -/
@[ext]
structure BoundaryCondition (n m : ℕ) where
  /-- Left boundary edge orientations for each row `r : Fin n`. -/
  left : Fin n → Bool
  /-- Right boundary edge orientations for each row `r : Fin n`. -/
  right : Fin n → Bool
  /-- Top boundary edge orientations for each column `c : Fin m`. -/
  top : Fin m → Bool
  /-- Bottom boundary edge orientations for each column `c : Fin m`. -/
  bottom : Fin m → Bool
  deriving DecidableEq

/-- Equivalence between `BoundaryCondition n m` and the 4-tuple of boundary edge arrays. -/
def BoundaryCondition.equivTuple (n m : ℕ) :
    BoundaryCondition n m ≃ (Fin n → Bool) × (Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool) where
  toFun bc := (bc.left, bc.right, bc.top, bc.bottom)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv bc := by cases bc; rfl
  right_inv p := by rcases p with ⟨l, r, t, b⟩; rfl

instance instFintypeBoundaryCondition (n m : ℕ) : Fintype (BoundaryCondition n m) :=
  Fintype.ofEquiv _ (BoundaryCondition.equivTuple n m).symm

/-- An ice-rule-admissible edge configuration on an `n × m` grid matching boundary condition `bc`.
Horizontal edges sit on `(r, k) : Fin n × Fin (m + 1)` and vertical edges sit on
`(k, c) : Fin (n + 1) × Fin m`. -/
@[ext]
structure AdmissibleState (n m : ℕ) (bc : BoundaryCondition n m) where
  /-- Horizontal edge orientations (`m + 1` vertical columns of horizontal segments per row). -/
  horiz : Fin n → Fin (m + 1) → Bool
  /-- Vertical edge orientations (`n + 1` horizontal rows of vertical segments per column). -/
  vert : Fin (n + 1) → Fin m → Bool
  /-- Left boundary condition. -/
  left_eq : ∀ r, horiz r 0 = bc.left r
  /-- Right boundary condition. -/
  right_eq : ∀ r, horiz r (Fin.last m) = bc.right r
  /-- Top boundary condition. -/
  top_eq : ∀ c, vert 0 c = bc.top c
  /-- Bottom boundary condition. -/
  bottom_eq : ∀ c, vert (Fin.last n) c = bc.bottom c
  /-- Local arrow conservation (ice rule) at every lattice vertex `(r, c)`. -/
  conserved : ∀ (r : Fin n) (c : Fin m),
    (horiz r c.castSucc).toNat + (vert r.castSucc c).toNat =
      (horiz r c.succ).toNat + (vert r.succ c).toNat

instance instDecidableEqAdmissibleState (n m : ℕ) (bc : BoundaryCondition n m) :
    DecidableEq (AdmissibleState n m bc) := fun s₁ s₂ ↦
  decidable_of_iff (s₁.horiz = s₂.horiz ∧ s₁.vert = s₂.vert)
    ⟨fun ⟨h₁, h₂⟩ ↦ AdmissibleState.ext h₁ h₂, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Embedding of `AdmissibleState n m bc` as a decidable subtype of
`(Fin n → Fin (m + 1) → Bool) × (Fin (n + 1) → Fin m → Bool)`. -/
def AdmissibleState.equivSubtype (n m : ℕ) (bc : BoundaryCondition n m) :
    AdmissibleState n m bc ≃
      { p : (Fin n → Fin (m + 1) → Bool) × (Fin (n + 1) → Fin m → Bool) //
        (∀ r, p.1 r 0 = bc.left r) ∧
        (∀ r, p.1 r (Fin.last m) = bc.right r) ∧
        (∀ c, p.2 0 c = bc.top c) ∧
        (∀ c, p.2 (Fin.last n) c = bc.bottom c) ∧
        (∀ (r : Fin n) (c : Fin m),
          (p.1 r c.castSucc).toNat + (p.2 r.castSucc c).toNat =
            (p.1 r c.succ).toNat + (p.2 r.succ c).toNat) } where
  toFun s :=
    ⟨(s.horiz, s.vert), s.left_eq, s.right_eq, s.top_eq, s.bottom_eq, s.conserved⟩
  invFun p :=
    { horiz := p.1.1
      vert := p.1.2
      left_eq := p.2.1
      right_eq := p.2.2.1
      top_eq := p.2.2.2.1
      bottom_eq := p.2.2.2.2.1
      conserved := p.2.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨⟨h, v⟩, hp⟩; rfl

instance instFintypeAdmissibleState (n m : ℕ) (bc : BoundaryCondition n m) :
    Fintype (AdmissibleState n m bc) :=
  Fintype.ofEquiv _ (AdmissibleState.equivSubtype n m bc).symm

/-- The local `VertexType` at cell `(r, c)` of an admissible state `s`. -/
def AdmissibleState.vertexAt {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) (r : Fin n) (c : Fin m) : VertexType :=
  (vertexTypeOfEdges
    (s.horiz r c.castSucc) (s.vert r.castSucc c) (s.horiz r c.succ) (s.vert r.succ c)).get
    ((isSome_vertexTypeOfEdges_iff _ _ _ _).2 (s.conserved r c))

/-- Definitional unfolding lemma for `AdmissibleState.vertexAt`. -/
theorem AdmissibleState.vertexAt_def {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) (r : Fin n) (c : Fin m) :
    s.vertexAt r c =
      (vertexTypeOfEdges
        (s.horiz r c.castSucc) (s.vert r.castSucc c) (s.horiz r c.succ) (s.vert r.succ c)).get
        ((isSome_vertexTypeOfEdges_iff _ _ _ _).2 (s.conserved r c)) := rfl

/-- Decoding `s.vertexAt r c` via `vertexTypeOfEdges` yields `some (s.vertexAt r c)`. -/
@[simp]
theorem AdmissibleState.vertexTypeOfEdges_vertexAt {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) (r : Fin n) (c : Fin m) :
    vertexTypeOfEdges
      (s.horiz r c.castSucc) (s.vert r.castSucc c) (s.horiz r c.succ) (s.vert r.succ c) =
      some (s.vertexAt r c) := by
  simp [AdmissibleState.vertexAt]

/-- The edge tuple of `s.vertexAt r c` equals the four incident edge orientations at `(r, c)`. -/
@[simp]
theorem AdmissibleState.edges_vertexAt {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) (r : Fin n) (c : Fin m) :
    (s.vertexAt r c).edges =
      (s.horiz r c.castSucc, s.vert r.castSucc c, s.horiz r c.succ, s.vert r.succ c) :=
  edges_of_vertexTypeOfEdges_eq_some (s.vertexTypeOfEdges_vertexAt r c)

/-- The Boltzmann weight of an admissible configuration `s`, defined as the product of local
vertex weights `W.eval (I r) (J c) (s.vertexAt r c)` over all `(r, c) : Fin n × Fin m`. -/
def AdmissibleState.weight {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) (W : Weights α β R) (I : Fin n → α) (J : Fin m → β) : R :=
  ∏ r : Fin n, ∏ c : Fin m, W.eval (I r) (J c) (s.vertexAt r c)

/-- Definitional unfolding lemma for `AdmissibleState.weight`. -/
theorem AdmissibleState.weight_def {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) (W : Weights α β R) (I : Fin n → α) (J : Fin m → β) :
    s.weight W I J = ∏ r : Fin n, ∏ c : Fin m, W.eval (I r) (J c) (s.vertexAt r c) := rfl

/-- The six-vertex partition function on an `n × m` lattice with boundary condition `bc`,
spectral parameters `I`, `J`, and Boltzmann weights `W`. -/
def partitionFunction {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin m → β)
    (bc : BoundaryCondition n m) : R :=
  ∑ s : AdmissibleState n m bc, s.weight W I J

/-- Definitional unfolding lemma for `partitionFunction`. -/
theorem partitionFunction_def {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin m → β)
    (bc : BoundaryCondition n m) :
    partitionFunction W I J bc = ∑ s : AdmissibleState n m bc, s.weight W I J := rfl

/-- Pushing weights forward along a semiring homomorphism `f` commutes with taking the partition
function. -/
theorem partitionFunction_map {α : Type*} {β : Type*} {R : Type*} {S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {n m : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin m → β)
    (bc : BoundaryCondition n m) :
    partitionFunction (W.map f) I J bc = f (partitionFunction W I J bc) := by
  simp [partitionFunction, AdmissibleState.weight, map_sum, map_prod]

/-! ### Row and Global Flow Conservation -/

/-- Row-by-row arrow conservation: the left boundary flux plus the upper vertical flux across
row `r` equals the right boundary flux plus the lower vertical flux across row `r`. -/
theorem AdmissibleState.row_flow_conservation {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) (r : Fin n) :
    (bc.left r).toNat + ∑ c : Fin m, (s.vert r.castSucc c).toNat =
      (bc.right r).toNat + ∑ c : Fin m, (s.vert r.succ c).toNat := by
  have hsum :
      (∑ c : Fin m, (s.horiz r c.castSucc).toNat) + ∑ c : Fin m, (s.vert r.castSucc c).toNat =
        (∑ c : Fin m, (s.horiz r c.succ).toNat) + ∑ c : Fin m, (s.vert r.succ c).toNat := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ s.conserved r c
  have hcast :
      ∑ k : Fin (m + 1), (s.horiz r k).toNat =
        (∑ c : Fin m, (s.horiz r c.castSucc).toNat) + (bc.right r).toNat := by
    rw [Fin.sum_univ_castSucc, s.right_eq r]
  have hsucc :
      ∑ k : Fin (m + 1), (s.horiz r k).toNat =
        (bc.left r).toNat + ∑ c : Fin m, (s.horiz r c.succ).toNat := by
    rw [Fin.sum_univ_succ, s.left_eq r]
  linarith

/-- Global boundary arrow conservation: the sum of left and top boundary fluxes equals the sum
of right and bottom boundary fluxes for any admissible state. -/
theorem AdmissibleState.total_boundary_conservation {n m : ℕ} {bc : BoundaryCondition n m}
    (s : AdmissibleState n m bc) :
    (∑ r : Fin n, (bc.left r).toNat) + (∑ c : Fin m, (bc.top c).toNat) =
      (∑ r : Fin n, (bc.right r).toNat) + (∑ c : Fin m, (bc.bottom c).toNat) := by
  have hrow :
      (∑ r : Fin n, (bc.left r).toNat) +
          ∑ r : Fin n, ∑ c : Fin m, (s.vert r.castSucc c).toNat =
        (∑ r : Fin n, (bc.right r).toNat) +
          ∑ r : Fin n, ∑ c : Fin m, (s.vert r.succ c).toNat := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ s.row_flow_conservation r
  have hcast :
      ∑ k : Fin (n + 1), ∑ c : Fin m, (s.vert k c).toNat =
        (∑ r : Fin n, ∑ c : Fin m, (s.vert r.castSucc c).toNat) +
          ∑ c : Fin m, (bc.bottom c).toNat := by
    rw [Fin.sum_univ_castSucc]
    simp [s.bottom_eq]
  have hsucc :
      ∑ k : Fin (n + 1), ∑ c : Fin m, (s.vert k c).toNat =
        (∑ c : Fin m, (bc.top c).toNat) +
          ∑ r : Fin n, ∑ c : Fin m, (s.vert r.succ c).toNat := by
    rw [Fin.sum_univ_succ]
    simp [s.top_eq]
  linarith

/-! ### Domain-Wall Boundary Conditions (DWBC) and Small-Order Evaluations -/

/-- Domain-Wall Boundary Conditions (DWBC) on an `n × n` grid: arrows enter on the top (`true`)
and exit on the right (`true`), while the left (`false`) and bottom (`false`) edges point outward
/ downward (`false`). -/
def dwbcBoundary (n : ℕ) : BoundaryCondition n n where
  left _ := false
  right _ := true
  top _ := true
  bottom _ := false

@[simp]
theorem dwbcBoundary_left (n : ℕ) (r : Fin n) : (dwbcBoundary n).left r = false := rfl

@[simp]
theorem dwbcBoundary_right (n : ℕ) (r : Fin n) : (dwbcBoundary n).right r = true := rfl

@[simp]
theorem dwbcBoundary_top (n : ℕ) (c : Fin n) : (dwbcBoundary n).top c = true := rfl

@[simp]
theorem dwbcBoundary_bottom (n : ℕ) (c : Fin n) : (dwbcBoundary n).bottom c = false := rfl

/-- The six-vertex partition function with Domain-Wall Boundary Conditions on an `n × n` grid. -/
def dwbcPartitionFunction {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin n → β) : R :=
  partitionFunction W I J (dwbcBoundary n)

/-- Definitional unfolding lemma for `dwbcPartitionFunction`. -/
theorem dwbcPartitionFunction_def {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin n → β) :
    dwbcPartitionFunction W I J = partitionFunction W I J (dwbcBoundary n) := rfl

private def dwbcStateZero : AdmissibleState 0 0 (dwbcBoundary 0) where
  horiz r := Fin.elim0 r
  vert _ c := Fin.elim0 c
  left_eq r := Fin.elim0 r
  right_eq r := Fin.elim0 r
  top_eq c := Fin.elim0 c
  bottom_eq c := Fin.elim0 c
  conserved r := Fin.elim0 r

private instance instUniqueDWBCZero : Unique (AdmissibleState 0 0 (dwbcBoundary 0)) where
  default := dwbcStateZero
  uniq s := by
    ext r c
    · exact Fin.elim0 r
    · exact Fin.elim0 c

/-- For `n = 0`, the DWBC partition function equals `1`. -/
theorem dwbcPartitionFunction_zero {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (I : Fin 0 → α) (J : Fin 0 → β) :
    dwbcPartitionFunction W I J = 1 := by
  simp [dwbcPartitionFunction, partitionFunction, AdmissibleState.weight]

private def dwbcStateOne : AdmissibleState 1 1 (dwbcBoundary 1) where
  horiz _ k := decide (k = 1)
  vert k _ := decide (k = 0)
  left_eq r := by fin_cases r; rfl
  right_eq r := by fin_cases r; rfl
  top_eq c := by fin_cases c; rfl
  bottom_eq c := by fin_cases c; rfl
  conserved r c := by fin_cases r; fin_cases c; rfl

private instance instUniqueDWBCOne : Unique (AdmissibleState 1 1 (dwbcBoundary 1)) where
  default := dwbcStateOne
  uniq s := by
    ext r k
    · fin_cases r; fin_cases k
      · exact s.left_eq 0
      · exact s.right_eq 0
    · fin_cases r <;> fin_cases k
      · exact s.top_eq 0
      · exact s.bottom_eq 0

/-- For `n = 1`, the unique DWBC state has vertex type `c₁`, so the partition function equals
`W.c₁ (I 0) (J 0)`. -/
theorem dwbcPartitionFunction_one {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (I : Fin 1 → α) (J : Fin 1 → β) :
    dwbcPartitionFunction W I J = W.c₁ (I 0) (J 0) := by
  simp [dwbcPartitionFunction, partitionFunction, AdmissibleState.weight, default, dwbcStateOne,
    AdmissibleState.vertexAt, vertexTypeOfEdges]

private def dwbcStateTwoA : AdmissibleState 2 2 (dwbcBoundary 2) where
  horiz
    | 0, k => decide (k ≠ 0)
    | 1, k => decide (k = 2)
  vert
    | 0, _ => true
    | 1, 0 => false
    | 1, 1 => true
    | 2, _ => false
  left_eq r := by fin_cases r <;> rfl
  right_eq r := by fin_cases r <;> rfl
  top_eq c := by fin_cases c <;> rfl
  bottom_eq c := by fin_cases c <;> rfl
  conserved r c := by fin_cases r <;> fin_cases c <;> rfl

private def dwbcStateTwoB : AdmissibleState 2 2 (dwbcBoundary 2) where
  horiz
    | 0, k => decide (k = 2)
    | 1, k => decide (k ≠ 0)
  vert
    | 0, _ => true
    | 1, 0 => true
    | 1, 1 => false
    | 2, _ => false
  left_eq r := by fin_cases r <;> rfl
  right_eq r := by fin_cases r <;> rfl
  top_eq c := by fin_cases c <;> rfl
  bottom_eq c := by fin_cases c <;> rfl
  conserved r c := by fin_cases r <;> fin_cases c <;> rfl

private def dwbcTwoEquivBool : AdmissibleState 2 2 (dwbcBoundary 2) ≃ Bool where
  toFun s := s.horiz 0 1
  invFun b := cond b dwbcStateTwoA dwbcStateTwoB
  left_inv s := by
    have hl0 : s.horiz 0 0 = false := s.left_eq 0
    have hl1 : s.horiz 1 0 = false := s.left_eq 1
    have hr0 : s.horiz 0 2 = true := s.right_eq 0
    have hr1 : s.horiz 1 2 = true := s.right_eq 1
    have ht0 : s.vert 0 0 = true := s.top_eq 0
    have ht1 : s.vert 0 1 = true := s.top_eq 1
    have hb0 : s.vert 2 0 = false := s.bottom_eq 0
    have hb1 : s.vert 2 1 = false := s.bottom_eq 1
    have hc00 : (s.horiz 0 0).toNat + (s.vert 0 0).toNat =
        (s.horiz 0 1).toNat + (s.vert 1 0).toNat := s.conserved 0 0
    have hc01 : (s.horiz 0 1).toNat + (s.vert 0 1).toNat =
        (s.horiz 0 2).toNat + (s.vert 1 1).toNat := s.conserved 0 1
    have hc10 : (s.horiz 1 0).toNat + (s.vert 1 0).toNat =
        (s.horiz 1 1).toNat + (s.vert 2 0).toNat := s.conserved 1 0
    have hc11 : (s.horiz 1 1).toNat + (s.vert 1 1).toNat =
        (s.horiz 1 2).toNat + (s.vert 2 1).toNat := s.conserved 1 1
    cases h01 : s.horiz 0 1 <;> cases h11 : s.horiz 1 1 <;>
      cases v10 : s.vert 1 0 <;> cases v11 : s.vert 1 1
    all_goals
      simp only [h01, h11, v10, v11, hl0, hl1, hr0, hr1, ht0, ht1, hb0, hb1,
        Bool.toNat_false, Bool.toNat_true] at hc00 hc01 hc10 hc11
      try omega
    · dsimp only
      rw [h01]
      ext r k
      · fin_cases r <;> fin_cases k <;>
          simp [dwbcStateTwoB, hl0, hl1, hr0, hr1, h01, h11]
      · fin_cases r <;> fin_cases k <;>
          simp [dwbcStateTwoB, ht0, ht1, hb0, hb1, v10, v11]
    · dsimp only
      rw [h01]
      ext r k
      · fin_cases r <;> fin_cases k <;>
          simp [dwbcStateTwoA, hl0, hl1, hr0, hr1, h01, h11]
      · fin_cases r <;> fin_cases k <;>
          simp [dwbcStateTwoA, ht0, ht1, hb0, hb1, v10, v11]
  right_inv b := by cases b <;> rfl

/-- For `n = 2`, the DWBC partition function evaluates to the exact two-term sum
`W.c₁ (I 0) (J 0) * W.a₂ (I 0) (J 1) * W.a₁ (I 1) (J 0) * W.c₁ (I 1) (J 1) +
 W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.c₁ (I 1) (J 0) * W.b₂ (I 1) (J 1)`. -/
theorem dwbcPartitionFunction_two {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (I : Fin 2 → α) (J : Fin 2 → β) :
    dwbcPartitionFunction W I J =
      W.c₁ (I 0) (J 0) * W.a₂ (I 0) (J 1) * W.a₁ (I 1) (J 0) * W.c₁ (I 1) (J 1) +
        W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.c₁ (I 1) (J 0) * W.b₂ (I 1) (J 1) := by
  unfold dwbcPartitionFunction partitionFunction
  rw [← dwbcTwoEquivBool.symm.sum_comp]
  simp only [Fintype.sum_bool, dwbcTwoEquivBool, Equiv.coe_fn_symm_mk, Bool.cond_true,
    Bool.cond_false, AdmissibleState.weight, Fin.prod_univ_two, AdmissibleState.vertexAt,
    dwbcStateTwoA, dwbcStateTwoB, vertexTypeOfEdges]
  norm_num [Weights.eval]
  ring

private def mkDWBCThree
    (h01 h02 h11 h12 h21 h22 v10 v11 v12 v20 v21 v22 : Bool)
    (hc00 : 1 = h01.toNat + v10.toNat)
    (hc01 : h01.toNat + 1 = h02.toNat + v11.toNat)
    (hc02 : h02.toNat + 1 = 1 + v12.toNat)
    (hc10 : v10.toNat = h11.toNat + v20.toNat)
    (hc11 : h11.toNat + v11.toNat = h12.toNat + v21.toNat)
    (hc12 : h12.toNat + v12.toNat = 1 + v22.toNat)
    (hc20 : v20.toNat = h21.toNat)
    (hc21 : h21.toNat + v21.toNat = h22.toNat)
    (hc22 : h22.toNat + v22.toNat = 1) :
    AdmissibleState 3 3 (dwbcBoundary 3) where
  horiz
    | 0, 0 => false
    | 0, 1 => h01
    | 0, 2 => h02
    | 0, 3 => true
    | 1, 0 => false
    | 1, 1 => h11
    | 1, 2 => h12
    | 1, 3 => true
    | 2, 0 => false
    | 2, 1 => h21
    | 2, 2 => h22
    | 2, 3 => true
  vert
    | 0, _ => true
    | 1, 0 => v10
    | 1, 1 => v11
    | 1, 2 => v12
    | 2, 0 => v20
    | 2, 1 => v21
    | 2, 2 => v22
    | 3, _ => false
  left_eq r := by fin_cases r <;> rfl
  right_eq r := by fin_cases r <;> rfl
  top_eq c := by fin_cases c <;> rfl
  bottom_eq c := by fin_cases c <;> rfl
  conserved r c := by
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.castSucc_mk, Fin.succ_mk, Bool.toNat_false, Bool.toNat_true,
        zero_add, add_zero] <;> assumption

private def dwbcThreeOfFin (i : Fin 7) : AdmissibleState 3 3 (dwbcBoundary 3) :=
  match i.val with
  | 0 => mkDWBCThree true true false true false false false true true false false true
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | 1 => mkDWBCThree false true true true false false true false true false false true
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | 2 => mkDWBCThree true true false false false true false true true false true false
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | 3 => mkDWBCThree false true false false true true true false true true false false
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | 4 => mkDWBCThree false false true true false true true true false false true false
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | 5 => mkDWBCThree false false false true true true true true false true false false
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | _ => mkDWBCThree false true true false false true true false true false true false
      rfl rfl rfl rfl rfl rfl rfl rfl rfl

private def dwbcThreeToFin (s : AdmissibleState 3 3 (dwbcBoundary 3)) : Fin 7 :=
  match s.horiz 0 1, s.horiz 0 2, s.horiz 1 1, s.horiz 1 2, s.horiz 2 1 with
  | true, true, false, true, false => 0
  | false, true, true, true, false => 1
  | true, true, false, false, false => 2
  | false, true, false, false, true => 3
  | false, false, true, true, false => 4
  | false, false, false, true, true => 5
  | _, _, _, _, _ => 6

private def dwbcThreeEquivFin : AdmissibleState 3 3 (dwbcBoundary 3) ≃ Fin 7 where
  toFun := dwbcThreeToFin
  invFun := dwbcThreeOfFin
  left_inv s := by
    have hl0 : s.horiz 0 0 = false := s.left_eq 0
    have hl1 : s.horiz 1 0 = false := s.left_eq 1
    have hl2 : s.horiz 2 0 = false := s.left_eq 2
    have hr0 : s.horiz 0 3 = true := s.right_eq 0
    have hr1 : s.horiz 1 3 = true := s.right_eq 1
    have hr2 : s.horiz 2 3 = true := s.right_eq 2
    have ht0 : s.vert 0 0 = true := s.top_eq 0
    have ht1 : s.vert 0 1 = true := s.top_eq 1
    have ht2 : s.vert 0 2 = true := s.top_eq 2
    have hb0 : s.vert 3 0 = false := s.bottom_eq 0
    have hb1 : s.vert 3 1 = false := s.bottom_eq 1
    have hb2 : s.vert 3 2 = false := s.bottom_eq 2
    have hc00 : (s.horiz 0 0).toNat + (s.vert 0 0).toNat =
        (s.horiz 0 1).toNat + (s.vert 1 0).toNat := s.conserved 0 0
    have hc01 : (s.horiz 0 1).toNat + (s.vert 0 1).toNat =
        (s.horiz 0 2).toNat + (s.vert 1 1).toNat := s.conserved 0 1
    have hc02 : (s.horiz 0 2).toNat + (s.vert 0 2).toNat =
        (s.horiz 0 3).toNat + (s.vert 1 2).toNat := s.conserved 0 2
    have hc10 : (s.horiz 1 0).toNat + (s.vert 1 0).toNat =
        (s.horiz 1 1).toNat + (s.vert 2 0).toNat := s.conserved 1 0
    have hc11 : (s.horiz 1 1).toNat + (s.vert 1 1).toNat =
        (s.horiz 1 2).toNat + (s.vert 2 1).toNat := s.conserved 1 1
    have hc12 : (s.horiz 1 2).toNat + (s.vert 1 2).toNat =
        (s.horiz 1 3).toNat + (s.vert 2 2).toNat := s.conserved 1 2
    have hc20 : (s.horiz 2 0).toNat + (s.vert 2 0).toNat =
        (s.horiz 2 1).toNat + (s.vert 3 0).toNat := s.conserved 2 0
    have hc21 : (s.horiz 2 1).toNat + (s.vert 2 1).toNat =
        (s.horiz 2 2).toNat + (s.vert 3 1).toNat := s.conserved 2 1
    have hc22 : (s.horiz 2 2).toNat + (s.vert 2 2).toNat =
        (s.horiz 2 3).toNat + (s.vert 3 2).toNat := s.conserved 2 2
    rw [hl0, ht0] at hc00
    rw [ht1] at hc01
    rw [ht2, hr0] at hc02
    rw [hl1] at hc10
    rw [hr1] at hc12
    rw [hl2, hb0] at hc20
    rw [hb1] at hc21
    rw [hr2, hb2] at hc22
    rcases h01 : s.horiz 0 1 with _ | _ <;> rcases v10 : s.vert 1 0 with _ | _
    all_goals (simp only [h01, v10, Bool.toNat_false, Bool.toNat_true] at hc00 hc01 hc10; try omega)
    all_goals (rcases h02 : s.horiz 0 2 with _ | _ <;> rcases v11 : s.vert 1 1 with _ | _)
    all_goals (simp only [h02, v11, Bool.toNat_false, Bool.toNat_true] at hc01 hc02 hc11; try omega)
    all_goals (rcases v12 : s.vert 1 2 with _ | _)
    all_goals (simp only [v12, Bool.toNat_false, Bool.toNat_true] at hc02 hc12; try omega)
    all_goals (rcases h11 : s.horiz 1 1 with _ | _ <;> rcases v20 : s.vert 2 0 with _ | _)
    all_goals (simp only [h11, v20, Bool.toNat_false, Bool.toNat_true] at hc10 hc11 hc20; try omega)
    all_goals (rcases h12 : s.horiz 1 2 with _ | _ <;> rcases v21 : s.vert 2 1 with _ | _)
    all_goals (simp only [h12, v21, Bool.toNat_false, Bool.toNat_true] at hc11 hc12 hc21; try omega)
    all_goals (rcases v22 : s.vert 2 2 with _ | _)
    all_goals (simp only [v22, Bool.toNat_false, Bool.toNat_true] at hc12 hc22; try omega)
    all_goals (rcases h21 : s.horiz 2 1 with _ | _)
    all_goals (simp only [h21, Bool.toNat_false, Bool.toNat_true] at hc20 hc21; try omega)
    all_goals (rcases h22 : s.horiz 2 2 with _ | _)
    all_goals (simp only [h22, Bool.toNat_false, Bool.toNat_true] at hc21 hc22; try omega)
    all_goals
      dsimp only [dwbcThreeToFin]
      rw [h01, h02, h11, h12, h21]
      dsimp only [dwbcThreeOfFin]
      ext r k
      · fin_cases r <;> fin_cases k <;>
          simp [mkDWBCThree, hl0, hl1, hl2, hr0, hr1, hr2, h01, h02, h11, h12, h21, h22]
      · fin_cases r <;> fin_cases k <;>
          simp [mkDWBCThree, ht0, ht1, ht2, hb0, hb1, hb2, v10, v11, v12, v20, v21, v22]
  right_inv i := by fin_cases i <;> rfl

/-- There are exactly `7` admissible six-vertex configurations with Domain-Wall Boundary
Conditions on a `3 × 3` lattice, corresponding bijectively to the `7` alternating sign matrices
of order `3`. -/
theorem card_admissibleState_dwbc_three :
    Fintype.card (AdmissibleState 3 3 (dwbcBoundary 3)) = 7 := by
  simpa using Fintype.card_congr dwbcThreeEquivFin

/-- Exact 7-term expansion of the `3 × 3` DWBC partition function, summing over the six
permutation-matrix configurations and the unique `c₂`-containing configuration. -/
theorem dwbcPartitionFunction_three {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (I : Fin 3 → α) (J : Fin 3 → β) :
    dwbcPartitionFunction W I J =
      W.c₁ (I 0) (J 0) * W.a₂ (I 0) (J 1) * W.a₂ (I 0) (J 2) *
        W.a₁ (I 1) (J 0) * W.c₁ (I 1) (J 1) * W.a₂ (I 1) (J 2) *
        W.a₁ (I 2) (J 0) * W.a₁ (I 2) (J 1) * W.c₁ (I 2) (J 2) +
      W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.a₂ (I 0) (J 2) *
        W.c₁ (I 1) (J 0) * W.b₂ (I 1) (J 1) * W.a₂ (I 1) (J 2) *
        W.a₁ (I 2) (J 0) * W.a₁ (I 2) (J 1) * W.c₁ (I 2) (J 2) +
      W.c₁ (I 0) (J 0) * W.a₂ (I 0) (J 1) * W.a₂ (I 0) (J 2) *
        W.a₁ (I 1) (J 0) * W.b₁ (I 1) (J 1) * W.c₁ (I 1) (J 2) *
        W.a₁ (I 2) (J 0) * W.c₁ (I 2) (J 1) * W.b₂ (I 2) (J 2) +
      W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.a₂ (I 0) (J 2) *
        W.b₁ (I 1) (J 0) * W.a₁ (I 1) (J 1) * W.c₁ (I 1) (J 2) *
        W.c₁ (I 2) (J 0) * W.b₂ (I 2) (J 1) * W.b₂ (I 2) (J 2) +
      W.b₁ (I 0) (J 0) * W.b₁ (I 0) (J 1) * W.c₁ (I 0) (J 2) *
        W.c₁ (I 1) (J 0) * W.a₂ (I 1) (J 1) * W.b₂ (I 1) (J 2) *
        W.a₁ (I 2) (J 0) * W.c₁ (I 2) (J 1) * W.b₂ (I 2) (J 2) +
      W.b₁ (I 0) (J 0) * W.b₁ (I 0) (J 1) * W.c₁ (I 0) (J 2) *
        W.b₁ (I 1) (J 0) * W.c₁ (I 1) (J 1) * W.b₂ (I 1) (J 2) *
        W.c₁ (I 2) (J 0) * W.b₂ (I 2) (J 1) * W.b₂ (I 2) (J 2) +
      W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.a₂ (I 0) (J 2) *
        W.c₁ (I 1) (J 0) * W.c₂ (I 1) (J 1) * W.c₁ (I 1) (J 2) *
        W.a₁ (I 2) (J 0) * W.c₁ (I 2) (J 1) * W.b₂ (I 2) (J 2) := by
  unfold dwbcPartitionFunction partitionFunction
  rw [← dwbcThreeEquivFin.symm.sum_comp, Fin.sum_univ_seven]
  simp only [dwbcThreeEquivFin, Equiv.coe_fn_symm_mk]
  have hcs2 : Fin.castSucc (2 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have h0 : (dwbcThreeOfFin 0).weight W I J =
      (W.c₁ (I 0) (J 0) * W.a₂ (I 0) (J 1) * W.a₂ (I 0) (J 2)) *
      ((W.a₁ (I 1) (J 0) * W.c₁ (I 1) (J 1) * W.a₂ (I 1) (J 2)) *
       (W.a₁ (I 2) (J 0) * W.a₁ (I 2) (J 1) * W.c₁ (I 2) (J 2))) := by
    rw [show (0 : Fin 7) = ⟨0, by decide⟩ from rfl]
    simp only [AdmissibleState.weight, Fin.prod_univ_three, Weights.eval, dwbcThreeOfFin,
      mkDWBCThree, AdmissibleState.vertexAt, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, vertexTypeOfEdges, Option.get_some]; ring
  have h1 : (dwbcThreeOfFin 1).weight W I J =
      (W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.a₂ (I 0) (J 2)) *
      ((W.c₁ (I 1) (J 0) * W.b₂ (I 1) (J 1) * W.a₂ (I 1) (J 2)) *
       (W.a₁ (I 2) (J 0) * W.a₁ (I 2) (J 1) * W.c₁ (I 2) (J 2))) := by
    rw [show (1 : Fin 7) = ⟨1, by decide⟩ from rfl]
    simp only [AdmissibleState.weight, Fin.prod_univ_three, Weights.eval, dwbcThreeOfFin,
      mkDWBCThree, AdmissibleState.vertexAt, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, vertexTypeOfEdges, Option.get_some]; ring
  have h2 : (dwbcThreeOfFin 2).weight W I J =
      (W.c₁ (I 0) (J 0) * W.a₂ (I 0) (J 1) * W.a₂ (I 0) (J 2)) *
      ((W.a₁ (I 1) (J 0) * W.b₁ (I 1) (J 1) * W.c₁ (I 1) (J 2)) *
       (W.a₁ (I 2) (J 0) * W.c₁ (I 2) (J 1) * W.b₂ (I 2) (J 2))) := by
    rw [show (2 : Fin 7) = ⟨2, by decide⟩ from rfl]
    simp only [AdmissibleState.weight, Fin.prod_univ_three, Weights.eval, dwbcThreeOfFin,
      mkDWBCThree, AdmissibleState.vertexAt, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, vertexTypeOfEdges, Option.get_some]; ring
  have h3 : (dwbcThreeOfFin 3).weight W I J =
      (W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.a₂ (I 0) (J 2)) *
      ((W.b₁ (I 1) (J 0) * W.a₁ (I 1) (J 1) * W.c₁ (I 1) (J 2)) *
       (W.c₁ (I 2) (J 0) * W.b₂ (I 2) (J 1) * W.b₂ (I 2) (J 2))) := by
    rw [show (3 : Fin 7) = ⟨3, by decide⟩ from rfl]
    simp only [AdmissibleState.weight, Fin.prod_univ_three, Weights.eval, dwbcThreeOfFin,
      mkDWBCThree, AdmissibleState.vertexAt, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, vertexTypeOfEdges, Option.get_some]; ring
  have h4 : (dwbcThreeOfFin 4).weight W I J =
      (W.b₁ (I 0) (J 0) * W.b₁ (I 0) (J 1) * W.c₁ (I 0) (J 2)) *
      ((W.c₁ (I 1) (J 0) * W.a₂ (I 1) (J 1) * W.b₂ (I 1) (J 2)) *
       (W.a₁ (I 2) (J 0) * W.c₁ (I 2) (J 1) * W.b₂ (I 2) (J 2))) := by
    rw [show (4 : Fin 7) = ⟨4, by decide⟩ from rfl]
    simp only [AdmissibleState.weight, Fin.prod_univ_three, Weights.eval, dwbcThreeOfFin,
      mkDWBCThree, AdmissibleState.vertexAt, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, vertexTypeOfEdges, Option.get_some]; ring
  have h5 : (dwbcThreeOfFin 5).weight W I J =
      (W.b₁ (I 0) (J 0) * W.b₁ (I 0) (J 1) * W.c₁ (I 0) (J 2)) *
      ((W.b₁ (I 1) (J 0) * W.c₁ (I 1) (J 1) * W.b₂ (I 1) (J 2)) *
       (W.c₁ (I 2) (J 0) * W.b₂ (I 2) (J 1) * W.b₂ (I 2) (J 2))) := by
    rw [show (5 : Fin 7) = ⟨5, by decide⟩ from rfl]
    simp only [AdmissibleState.weight, Fin.prod_univ_three, Weights.eval, dwbcThreeOfFin,
      mkDWBCThree, AdmissibleState.vertexAt, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, vertexTypeOfEdges, Option.get_some]; ring
  have h6 : (dwbcThreeOfFin 6).weight W I J =
      (W.b₁ (I 0) (J 0) * W.c₁ (I 0) (J 1) * W.a₂ (I 0) (J 2)) *
      ((W.c₁ (I 1) (J 0) * W.c₂ (I 1) (J 1) * W.c₁ (I 1) (J 2)) *
       (W.a₁ (I 2) (J 0) * W.c₁ (I 2) (J 1) * W.b₂ (I 2) (J 2))) := by
    simp only [AdmissibleState.weight, Fin.prod_univ_three, Weights.eval, dwbcThreeOfFin,
      mkDWBCThree, AdmissibleState.vertexAt, Fin.castSucc_zero, Fin.castSucc_one, hcs2,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, vertexTypeOfEdges, Option.get_some]; ring
  rw [h0, h1, h2, h3, h4, h5, h6]
  ring

end Combinatorics.SixVertex
