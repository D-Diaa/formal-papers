module

public import PaperLib.Combinatorics.AlternatingSignMatrix.SixVertexLattice
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Yang-Baxter Equations and Row/Column Swaps for the Six-Vertex Model

This module develops the horizontal and vertical cross-vertex configurations, cross-vertex
Boltzmann weights, zero-extended boundary evaluations, Yang-Baxter integrability equations, and
row/column transposition combinators for the six-vertex lattice model, following Baxter (*Exactly
Solved Models in Statistical Mechanics*, 1982) and Brubaker, Bump, and Friedberg (*Schur
polynomials and the Yang-Baxter equation*, *Comm. Math. Phys.* 308 (2011), 281–301).

## Main declarations

* `Combinatorics.SixVertex.HCrossVertexType` and `Combinatorics.SixVertex.VCrossVertexType`:
  the six ice-rule-admissible horizontal and vertical cross-vertex configurations, their edge
  encodings `edges`, partial inverse lookups `hCrossVertexTypeOfEdges` /
  `vCrossVertexTypeOfEdges`, and conservation equivalences.
* `Combinatorics.SixVertex.HCrossWeights` and `Combinatorics.SixVertex.VCrossWeights`:
  spectral-parameter-dependent Boltzmann weights for horizontal and vertical cross vertices,
  together with `eval` and zero-extended `evalOpt` evaluation helpers.
* `Combinatorics.SixVertex.HorizontalYangBaxter` and
  `Combinatorics.SixVertex.VerticalYangBaxter`: the horizontal and vertical Yang-Baxter
  integrability equations relating cross vertices to adjacent rows or columns of square lattice
  vertices.
* `Combinatorics.SixVertex.swapRows`, `Combinatorics.SixVertex.setTwoRows`,
  `Combinatorics.SixVertex.swapCols`, and `Combinatorics.SixVertex.setTwoCols`: row and column
  transposition combinators on spectral parameters and boundary conditions.
-/

@[expose] public section

namespace Combinatorics.SixVertex

/-! ### Horizontal and Vertical Cross Vertices -/

/-- The six ice-rule-admissible local configurations of a horizontal cross vertex joining two
adjacent rows. -/
inductive HCrossVertexType
  | a₁
  | a₂
  | b₁
  | b₂
  | c₁
  | c₂
  deriving DecidableEq, Repr

/-- Equivalence between `HCrossVertexType` and `Fin 6`. -/
def HCrossVertexType.equivFin : HCrossVertexType ≃ Fin 6 where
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

instance instFintypeHCrossVertexType : Fintype HCrossVertexType :=
  Fintype.ofEquiv _ HCrossVertexType.equivFin.symm

/-- Incident edge orientations `(nw, sw, ne, se)` of a horizontal cross vertex, ordered as
upper-left (`nw`), lower-left (`sw`), upper-right (`ne`), and lower-right (`se`). -/
def HCrossVertexType.edges : HCrossVertexType → Bool × Bool × Bool × Bool
  | .a₁ => (false, false, false, false)
  | .a₂ => (true, true, true, true)
  | .b₁ => (true, false, false, true)
  | .b₂ => (false, true, true, false)
  | .c₁ => (true, false, true, false)
  | .c₂ => (false, true, false, true)

/-- Partial inverse of `HCrossVertexType.edges`: returns `some v` when `(nw, sw, ne, se)` obeys
left-to-right flow conservation `nw + sw = ne + se`, and `none` otherwise. -/
def hCrossVertexTypeOfEdges (nw sw ne se : Bool) : Option HCrossVertexType :=
  match nw, sw, ne, se with
  | false, false, false, false => some .a₁
  | true, true, true, true => some .a₂
  | true, false, false, true => some .b₁
  | false, true, true, false => some .b₂
  | true, false, true, false => some .c₁
  | false, true, false, true => some .c₂
  | _, _, _, _ => none

/-- Definitional unfolding lemma for `hCrossVertexTypeOfEdges`. -/
theorem hCrossVertexTypeOfEdges_def (nw sw ne se : Bool) :
    hCrossVertexTypeOfEdges nw sw ne se =
      match nw, sw, ne, se with
      | false, false, false, false => some .a₁
      | true, true, true, true => some .a₂
      | true, false, false, true => some .b₁
      | false, true, true, false => some .b₂
      | true, false, true, false => some .c₁
      | false, true, false, true => some .c₂
      | _, _, _, _ => none := rfl

@[simp]
theorem hCrossVertexTypeOfEdges_a₁ :
    hCrossVertexTypeOfEdges false false false false = some .a₁ := rfl

@[simp]
theorem hCrossVertexTypeOfEdges_a₂ :
    hCrossVertexTypeOfEdges true true true true = some .a₂ := rfl

@[simp]
theorem hCrossVertexTypeOfEdges_b₁ :
    hCrossVertexTypeOfEdges true false false true = some .b₁ := rfl

@[simp]
theorem hCrossVertexTypeOfEdges_b₂ :
    hCrossVertexTypeOfEdges false true true false = some .b₂ := rfl

@[simp]
theorem hCrossVertexTypeOfEdges_c₁ :
    hCrossVertexTypeOfEdges true false true false = some .c₁ := rfl

@[simp]
theorem hCrossVertexTypeOfEdges_c₂ :
    hCrossVertexTypeOfEdges false true false true = some .c₂ := rfl

@[simp]
theorem hCrossVertexTypeOfEdges_edges (v : HCrossVertexType) :
    hCrossVertexTypeOfEdges v.edges.1 v.edges.2.1 v.edges.2.2.1 v.edges.2.2.2 = some v := by
  cases v <;> rfl

/-- If `hCrossVertexTypeOfEdges nw sw ne se` returns `some v`, then `v.edges = (nw, sw, ne, se)`. -/
theorem edges_of_hCrossVertexTypeOfEdges_eq_some {nw sw ne se : Bool} {v : HCrossVertexType}
    (h : hCrossVertexTypeOfEdges nw sw ne se = some v) : v.edges = (nw, sw, ne, se) := by
  cases nw <;> cases sw <;> cases ne <;> cases se <;> cases h <;> rfl

/-- A 4-tuple `(nw, sw, ne, se)` encodes a horizontal cross vertex if and only if
`nw.toNat + sw.toNat = ne.toNat + se.toNat`. -/
theorem isSome_hCrossVertexTypeOfEdges_iff (nw sw ne se : Bool) :
    (hCrossVertexTypeOfEdges nw sw ne se).isSome ↔ nw.toNat + sw.toNat = ne.toNat + se.toNat := by
  cases nw <;> cases sw <;> cases ne <;> cases se <;> decide

/-- The six ice-rule-admissible local configurations of a vertical cross vertex joining two
adjacent columns. -/
inductive VCrossVertexType
  | a₁
  | a₂
  | b₁
  | b₂
  | c₁
  | c₂
  deriving DecidableEq, Repr

/-- Equivalence between `VCrossVertexType` and `Fin 6`. -/
def VCrossVertexType.equivFin : VCrossVertexType ≃ Fin 6 where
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

instance instFintypeVCrossVertexType : Fintype VCrossVertexType :=
  Fintype.ofEquiv _ VCrossVertexType.equivFin.symm

/-- Incident edge orientations `(nw, ne, sw, se)` of a vertical cross vertex, ordered as
upper-left (`nw`), upper-right (`ne`), lower-left (`sw`), and lower-right (`se`). -/
def VCrossVertexType.edges : VCrossVertexType → Bool × Bool × Bool × Bool
  | .a₁ => (false, false, false, false)
  | .a₂ => (true, true, true, true)
  | .b₁ => (false, true, true, false)
  | .b₂ => (true, false, false, true)
  | .c₁ => (true, false, true, false)
  | .c₂ => (false, true, false, true)

/-- Partial inverse of `VCrossVertexType.edges`: returns `some v` when `(nw, ne, sw, se)` obeys
top-to-bottom flow conservation `nw + ne = sw + se`, and `none` otherwise. -/
def vCrossVertexTypeOfEdges (nw ne sw se : Bool) : Option VCrossVertexType :=
  match nw, ne, sw, se with
  | false, false, false, false => some .a₁
  | true, true, true, true => some .a₂
  | false, true, true, false => some .b₁
  | true, false, false, true => some .b₂
  | true, false, true, false => some .c₁
  | false, true, false, true => some .c₂
  | _, _, _, _ => none

/-- Definitional unfolding lemma for `vCrossVertexTypeOfEdges`. -/
theorem vCrossVertexTypeOfEdges_def (nw ne sw se : Bool) :
    vCrossVertexTypeOfEdges nw ne sw se =
      match nw, ne, sw, se with
      | false, false, false, false => some .a₁
      | true, true, true, true => some .a₂
      | false, true, true, false => some .b₁
      | true, false, false, true => some .b₂
      | true, false, true, false => some .c₁
      | false, true, false, true => some .c₂
      | _, _, _, _ => none := rfl

@[simp]
theorem vCrossVertexTypeOfEdges_a₁ :
    vCrossVertexTypeOfEdges false false false false = some .a₁ := rfl

@[simp]
theorem vCrossVertexTypeOfEdges_a₂ :
    vCrossVertexTypeOfEdges true true true true = some .a₂ := rfl

@[simp]
theorem vCrossVertexTypeOfEdges_b₁ :
    vCrossVertexTypeOfEdges false true true false = some .b₁ := rfl

@[simp]
theorem vCrossVertexTypeOfEdges_b₂ :
    vCrossVertexTypeOfEdges true false false true = some .b₂ := rfl

@[simp]
theorem vCrossVertexTypeOfEdges_c₁ :
    vCrossVertexTypeOfEdges true false true false = some .c₁ := rfl

@[simp]
theorem vCrossVertexTypeOfEdges_c₂ :
    vCrossVertexTypeOfEdges false true false true = some .c₂ := rfl

@[simp]
theorem vCrossVertexTypeOfEdges_edges (v : VCrossVertexType) :
    vCrossVertexTypeOfEdges v.edges.1 v.edges.2.1 v.edges.2.2.1 v.edges.2.2.2 = some v := by
  cases v <;> rfl

/-- If `vCrossVertexTypeOfEdges nw ne sw se` returns `some v`, then `v.edges = (nw, ne, sw, se)`. -/
theorem edges_of_vCrossVertexTypeOfEdges_eq_some {nw ne sw se : Bool} {v : VCrossVertexType}
    (h : vCrossVertexTypeOfEdges nw ne sw se = some v) : v.edges = (nw, ne, sw, se) := by
  cases nw <;> cases ne <;> cases sw <;> cases se <;> cases h <;> rfl

/-- A 4-tuple `(nw, ne, sw, se)` encodes a vertical cross vertex if and only if
`nw.toNat + ne.toNat = sw.toNat + se.toNat`. -/
theorem isSome_vCrossVertexTypeOfEdges_iff (nw ne sw se : Bool) :
    (vCrossVertexTypeOfEdges nw ne sw se).isSome ↔ nw.toNat + ne.toNat = sw.toNat + se.toNat := by
  cases nw <;> cases ne <;> cases sw <;> cases se <;> decide

/-! ### Cross-Vertex Boltzmann Weights and Zero-Extended Evaluations -/

/-- Boltzmann weights for horizontal cross vertices parameterized by pairs `(u, v) : α × α`. -/
@[ext]
structure HCrossWeights (α : Type*) (R : Type*) where
  /-- Weight for horizontal cross vertex `a₁^H`. -/
  a₁ : α → α → R
  /-- Weight for horizontal cross vertex `a₂^H`. -/
  a₂ : α → α → R
  /-- Weight for horizontal cross vertex `b₁^H`. -/
  b₁ : α → α → R
  /-- Weight for horizontal cross vertex `b₂^H`. -/
  b₂ : α → α → R
  /-- Weight for horizontal cross vertex `c₁^H`. -/
  c₁ : α → α → R
  /-- Weight for horizontal cross vertex `c₂^H`. -/
  c₂ : α → α → R

/-- Evaluate `WH` at spectral parameters `(u, v)` and horizontal cross vertex `w`. -/
def HCrossWeights.eval {α : Type*} {R : Type*}
    (WH : HCrossWeights α R) (u v : α) : HCrossVertexType → R
  | .a₁ => WH.a₁ u v
  | .a₂ => WH.a₂ u v
  | .b₁ => WH.b₁ u v
  | .b₂ => WH.b₂ u v
  | .c₁ => WH.c₁ u v
  | .c₂ => WH.c₂ u v

/-- Definitional unfolding lemma for `HCrossWeights.eval`. -/
theorem HCrossWeights.eval_def {α : Type*} {R : Type*}
    (WH : HCrossWeights α R) (u v : α) (w : HCrossVertexType) :
    WH.eval u v w =
      match w with
      | .a₁ => WH.a₁ u v
      | .a₂ => WH.a₂ u v
      | .b₁ => WH.b₁ u v
      | .b₂ => WH.b₂ u v
      | .c₁ => WH.c₁ u v
      | .c₂ => WH.c₂ u v := by
  cases w <;> rfl

@[simp]
theorem HCrossWeights.eval_a₁ {α : Type*} {R : Type*} (WH : HCrossWeights α R) (u v : α) :
    WH.eval u v .a₁ = WH.a₁ u v := rfl

@[simp]
theorem HCrossWeights.eval_a₂ {α : Type*} {R : Type*} (WH : HCrossWeights α R) (u v : α) :
    WH.eval u v .a₂ = WH.a₂ u v := rfl

@[simp]
theorem HCrossWeights.eval_b₁ {α : Type*} {R : Type*} (WH : HCrossWeights α R) (u v : α) :
    WH.eval u v .b₁ = WH.b₁ u v := rfl

@[simp]
theorem HCrossWeights.eval_b₂ {α : Type*} {R : Type*} (WH : HCrossWeights α R) (u v : α) :
    WH.eval u v .b₂ = WH.b₂ u v := rfl

@[simp]
theorem HCrossWeights.eval_c₁ {α : Type*} {R : Type*} (WH : HCrossWeights α R) (u v : α) :
    WH.eval u v .c₁ = WH.c₁ u v := rfl

@[simp]
theorem HCrossWeights.eval_c₂ {α : Type*} {R : Type*} (WH : HCrossWeights α R) (u v : α) :
    WH.eval u v .c₂ = WH.c₂ u v := rfl

/-- Evaluate `WH` on boundary edge tuple `(nw, sw, ne, se)`, returning `0` when the tuple violates
the horizontal cross-vertex ice rule. -/
def HCrossWeights.evalOpt {α : Type*} {R : Type*} [Semiring R]
    (WH : HCrossWeights α R) (u v : α) (nw sw ne se : Bool) : R :=
  match hCrossVertexTypeOfEdges nw sw ne se with
  | some w => WH.eval u v w
  | none => 0

/-- Definitional unfolding lemma for `HCrossWeights.evalOpt`. -/
theorem HCrossWeights.evalOpt_def {α : Type*} {R : Type*} [Semiring R]
    (WH : HCrossWeights α R) (u v : α) (nw sw ne se : Bool) :
    WH.evalOpt u v nw sw ne se =
      match hCrossVertexTypeOfEdges nw sw ne se with
      | some w => WH.eval u v w
      | none => 0 := rfl

/-- Boltzmann weights for vertical cross vertices parameterized by pairs `(u, v) : β × β`. -/
@[ext]
structure VCrossWeights (β : Type*) (R : Type*) where
  /-- Weight for vertical cross vertex `a₁^V`. -/
  a₁ : β → β → R
  /-- Weight for vertical cross vertex `a₂^V`. -/
  a₂ : β → β → R
  /-- Weight for vertical cross vertex `b₁^V`. -/
  b₁ : β → β → R
  /-- Weight for vertical cross vertex `b₂^V`. -/
  b₂ : β → β → R
  /-- Weight for vertical cross vertex `c₁^V`. -/
  c₁ : β → β → R
  /-- Weight for vertical cross vertex `c₂^V`. -/
  c₂ : β → β → R

/-- Evaluate `WV` at spectral parameters `(u, v)` and vertical cross vertex `w`. -/
def VCrossWeights.eval {β : Type*} {R : Type*}
    (WV : VCrossWeights β R) (u v : β) : VCrossVertexType → R
  | .a₁ => WV.a₁ u v
  | .a₂ => WV.a₂ u v
  | .b₁ => WV.b₁ u v
  | .b₂ => WV.b₂ u v
  | .c₁ => WV.c₁ u v
  | .c₂ => WV.c₂ u v

/-- Definitional unfolding lemma for `VCrossWeights.eval`. -/
theorem VCrossWeights.eval_def {β : Type*} {R : Type*}
    (WV : VCrossWeights β R) (u v : β) (w : VCrossVertexType) :
    WV.eval u v w =
      match w with
      | .a₁ => WV.a₁ u v
      | .a₂ => WV.a₂ u v
      | .b₁ => WV.b₁ u v
      | .b₂ => WV.b₂ u v
      | .c₁ => WV.c₁ u v
      | .c₂ => WV.c₂ u v := by
  cases w <;> rfl

@[simp]
theorem VCrossWeights.eval_a₁ {β : Type*} {R : Type*} (WV : VCrossWeights β R) (u v : β) :
    WV.eval u v .a₁ = WV.a₁ u v := rfl

@[simp]
theorem VCrossWeights.eval_a₂ {β : Type*} {R : Type*} (WV : VCrossWeights β R) (u v : β) :
    WV.eval u v .a₂ = WV.a₂ u v := rfl

@[simp]
theorem VCrossWeights.eval_b₁ {β : Type*} {R : Type*} (WV : VCrossWeights β R) (u v : β) :
    WV.eval u v .b₁ = WV.b₁ u v := rfl

@[simp]
theorem VCrossWeights.eval_b₂ {β : Type*} {R : Type*} (WV : VCrossWeights β R) (u v : β) :
    WV.eval u v .b₂ = WV.b₂ u v := rfl

@[simp]
theorem VCrossWeights.eval_c₁ {β : Type*} {R : Type*} (WV : VCrossWeights β R) (u v : β) :
    WV.eval u v .c₁ = WV.c₁ u v := rfl

@[simp]
theorem VCrossWeights.eval_c₂ {β : Type*} {R : Type*} (WV : VCrossWeights β R) (u v : β) :
    WV.eval u v .c₂ = WV.c₂ u v := rfl

/-- Evaluate `WV` on boundary edge tuple `(nw, ne, sw, se)`, returning `0` when the tuple violates
the vertical cross-vertex ice rule. -/
def VCrossWeights.evalOpt {β : Type*} {R : Type*} [Semiring R]
    (WV : VCrossWeights β R) (u v : β) (nw ne sw se : Bool) : R :=
  match vCrossVertexTypeOfEdges nw ne sw se with
  | some w => WV.eval u v w
  | none => 0

/-- Definitional unfolding lemma for `VCrossWeights.evalOpt`. -/
theorem VCrossWeights.evalOpt_def {β : Type*} {R : Type*} [Semiring R]
    (WV : VCrossWeights β R) (u v : β) (nw ne sw se : Bool) :
    WV.evalOpt u v nw ne sw se =
      match vCrossVertexTypeOfEdges nw ne sw se with
      | some w => WV.eval u v w
      | none => 0 := rfl

/-- Evaluate square-lattice weights `W` on boundary edge tuple `(l, t, r, b)`, returning `0` when
the tuple violates the six-vertex ice rule. -/
def Weights.evalOpt {α : Type*} {β : Type*} {R : Type*} [Semiring R]
    (W : Weights α β R) (i : α) (j : β) (l t r b : Bool) : R :=
  match vertexTypeOfEdges l t r b with
  | some w => W.eval i j w
  | none => 0

/-- Definitional unfolding lemma for `Weights.evalOpt`. -/
theorem Weights.evalOpt_def {α : Type*} {β : Type*} {R : Type*} [Semiring R]
    (W : Weights α β R) (i : α) (j : β) (l t r b : Bool) :
    W.evalOpt i j l t r b =
      match vertexTypeOfEdges l t r b with
      | some w => W.eval i j w
      | none => 0 := rfl

@[simp]
theorem Weights.evalOpt_of_conserved {α : Type*} {β : Type*} {R : Type*} [Semiring R]
    (W : Weights α β R) (i : α) (j : β) {l t r b : Bool}
    (hc : l.toNat + t.toNat = r.toNat + b.toNat) :
    W.evalOpt i j l t r b =
      W.eval i j ((vertexTypeOfEdges l t r b).get
        ((isSome_vertexTypeOfEdges_iff l t r b).2 hc)) := by
  cases l <;> cases t <;> cases r <;> cases b <;>
    simp [Weights.evalOpt, vertexTypeOfEdges_def] at hc ⊢

theorem Weights.evalOpt_eq_zero_of_not_conserved {α : Type*} {β : Type*} {R : Type*} [Semiring R]
    (W : Weights α β R) (i : α) (j : β) {l t r b : Bool}
    (hc : l.toNat + t.toNat ≠ r.toNat + b.toNat) :
    W.evalOpt i j l t r b = 0 := by
  unfold Weights.evalOpt
  cases h : vertexTypeOfEdges l t r b
  · rfl
  · exfalso
    have hs : (vertexTypeOfEdges l t r b).isSome := by simp [h]
    exact hc ((isSome_vertexTypeOfEdges_iff l t r b).1 hs)

/-! ### Yang-Baxter Integrability Equations -/

/-- The horizontal Yang-Baxter equation for square-lattice weights `W` and horizontal cross-vertex
weights `WH`: moving a horizontal cross vertex `WH x₂ x₁` from left to right across a column with
parameter `y` swaps the upper row parameter `x₁` and lower row parameter `x₂`. -/
def HorizontalYangBaxter {α : Type*} {β : Type*} {R : Type*} [Semiring R]
    (W : Weights α β R) (WH : HCrossWeights α R) : Prop :=
  ∀ (x₁ x₂ : α) (y : β) (nw sw t₁ t₂ r₁ r₂ : Bool),
    ∑ i₃ : Bool, ∑ j₃ : Bool, ∑ k₃ : Bool,
      WH.evalOpt x₂ x₁ nw sw i₃ j₃ *
        W.evalOpt x₂ y i₃ t₁ r₁ k₃ *
        W.evalOpt x₁ y j₃ k₃ r₂ t₂ =
    ∑ i₃ : Bool, ∑ j₃ : Bool, ∑ k₃ : Bool,
      W.evalOpt x₁ y nw t₁ i₃ k₃ *
        W.evalOpt x₂ y sw k₃ j₃ t₂ *
        WH.evalOpt x₂ x₁ i₃ j₃ r₁ r₂

/-- The vertical Yang-Baxter equation for square-lattice weights `W` and vertical cross-vertex
weights `WV`: moving a vertical cross vertex `WV y₂ y₁` from bottom to top across a row with
parameter `x` swaps the left column parameter `y₁` and right column parameter `y₂`. -/
def VerticalYangBaxter {α : Type*} {β : Type*} {R : Type*} [Semiring R]
    (W : Weights α β R) (WV : VCrossWeights β R) : Prop :=
  ∀ (x : α) (y₁ y₂ : β) (nw ne l₁ l₂ sw se : Bool),
    ∑ i₃ : Bool, ∑ j₃ : Bool, ∑ k₃ : Bool,
      W.evalOpt x y₂ l₁ nw k₃ i₃ *
        W.evalOpt x y₁ k₃ ne l₂ j₃ *
        WV.evalOpt y₂ y₁ i₃ j₃ sw se =
    ∑ i₃ : Bool, ∑ j₃ : Bool, ∑ k₃ : Bool,
      WV.evalOpt y₂ y₁ nw ne i₃ j₃ *
        W.evalOpt x y₁ l₁ i₃ k₃ sw *
        W.evalOpt x y₂ k₃ j₃ l₂ se

/-! ### Row and Column Swaps -/

/-- Swap two row indices `r₀` and `r₁` in a row-indexed function. -/
def swapRows {n : ℕ} {γ : Type*} (r₀ r₁ : Fin n) (f : Fin n → γ) : Fin n → γ :=
  f ∘ Equiv.swap r₀ r₁

/-- Definitional unfolding lemma for `swapRows`. -/
theorem swapRows_def {n : ℕ} {γ : Type*} (r₀ r₁ : Fin n) (f : Fin n → γ) :
    swapRows r₀ r₁ f = f ∘ Equiv.swap r₀ r₁ := rfl

@[simp]
theorem swapRows_apply {n : ℕ} {γ : Type*} (r₀ r₁ : Fin n) (f : Fin n → γ) (r : Fin n) :
    swapRows r₀ r₁ f r = f (Equiv.swap r₀ r₁ r) := rfl

/-- Update two row boundary entries `r₀` and `r₁` simultaneously. -/
def setTwoRows {n : ℕ} (f : Fin n → Bool) (r₀ r₁ : Fin n) (b₀ b₁ : Bool) : Fin n → Bool :=
  Function.update (Function.update f r₀ b₀) r₁ b₁

/-- Definitional unfolding lemma for `setTwoRows`. -/
theorem setTwoRows_def {n : ℕ} (f : Fin n → Bool) (r₀ r₁ : Fin n) (b₀ b₁ : Bool) :
    setTwoRows f r₀ r₁ b₀ b₁ = Function.update (Function.update f r₀ b₀) r₁ b₁ := rfl

@[simp]
theorem setTwoRows_apply {n : ℕ} (f : Fin n → Bool) (r₀ r₁ : Fin n) (b₀ b₁ : Bool) (r : Fin n) :
    setTwoRows f r₀ r₁ b₀ b₁ r = Function.update (Function.update f r₀ b₀) r₁ b₁ r := rfl

/-- Swap two column indices `c₀` and `c₁` in a column-indexed function. -/
def swapCols {m : ℕ} {γ : Type*} (c₀ c₁ : Fin m) (f : Fin m → γ) : Fin m → γ :=
  f ∘ Equiv.swap c₀ c₁

/-- Definitional unfolding lemma for `swapCols`. -/
theorem swapCols_def {m : ℕ} {γ : Type*} (c₀ c₁ : Fin m) (f : Fin m → γ) :
    swapCols c₀ c₁ f = f ∘ Equiv.swap c₀ c₁ := rfl

@[simp]
theorem swapCols_apply {m : ℕ} {γ : Type*} (c₀ c₁ : Fin m) (f : Fin m → γ) (c : Fin m) :
    swapCols c₀ c₁ f c = f (Equiv.swap c₀ c₁ c) := rfl

/-- Update two column boundary entries `c₀` and `c₁` simultaneously. -/
def setTwoCols {m : ℕ} (f : Fin m → Bool) (c₀ c₁ : Fin m) (b₀ b₁ : Bool) : Fin m → Bool :=
  Function.update (Function.update f c₀ b₀) c₁ b₁

/-- Definitional unfolding lemma for `setTwoCols`. -/
theorem setTwoCols_def {m : ℕ} (f : Fin m → Bool) (c₀ c₁ : Fin m) (b₀ b₁ : Bool) :
    setTwoCols f c₀ c₁ b₀ b₁ = Function.update (Function.update f c₀ b₀) c₁ b₁ := rfl

@[simp]
theorem setTwoCols_apply {m : ℕ} (f : Fin m → Bool) (c₀ c₁ : Fin m) (b₀ b₁ : Bool) (c : Fin m) :
    setTwoCols f c₀ c₁ b₀ b₁ c = Function.update (Function.update f c₀ b₀) c₁ b₁ c := rfl

end Combinatorics.SixVertex
