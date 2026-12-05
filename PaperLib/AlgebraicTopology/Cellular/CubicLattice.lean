module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cubic Lattice Cellular Chains, Cochains, Half-Translations, and Higher Cup Products

This module formalizes the three-dimensional cubic lattice $\Lambda = R^3$ over an arbitrary
additive abelian group $R$ with a distinguished unit $1 \in R$ (encompassing both the infinite
cubic lattice $R = \mathbb{Z}$ and finite periodic three-tori $R = \mathbb{Z}/L\mathbb{Z}$),
together with its cellular chain and cochain complexes over any commutative ring $K$.

## Main declarations

- **Cells, orientations, and translations** (`AlgebraicTopology.CubicLattice`): `Vertex`, `Cube`,
  `Edge`, `Face`, `basisDir`, `faceAxis1`, `faceAxis2`, `orientSign`, `halfTransVertexCube`,
  `halfTransCubeVertex`, `invHalfTransVertexCube`, `invHalfTransCubeVertex`, `halfTransEdge`,
  `halfTransFace`, `invHalfTransEdge`, `invHalfTransFace`, `fullTransVertex`, `fullTransEdge`,
  `fullTransFace`, `fullTransCube`, together with composition and inverse-cancellation theorems.
- **Chains, coboundaries, Stokes, and half-translation intertwining**: `Cochain0`, `Cochain1`,
  `Cochain2`, `Cochain3`, `bdryEdge`, `bdryFace`, `bdryCube`, `bdryChain1`, `bdryChain2`,
  `bdryChain3`, `pairing`, `cobdry0`, `cobdry1`, `cobdry2`, `indVertex`, `indEdge`, `indFace`,
  `indCube`, $\partial \circ \partial = 0$ (`bdryChain1_bdryFace_eq_zero`,
  `bdryChain2_bdryCube_eq_zero`), $\delta \circ \delta = 0$ (`cobdry1_cobdry0_eq_zero`,
  `cobdry2_cobdry1_eq_zero`), adjointness (`pairing_cobdry1_eq_pairing_bdryFace`,
  `pairing_cobdry2_eq_pairing_bdryCube`), and signed and mod-$2$ half-translation intertwining
  (`bdryCube_halfTransVertex_eq`, `bdryFace_halfTransEdge_eq`, `cobdry1_halfTransFace_eq`,
  `bdryEdge_halfTransFace_eq`).
- **Cup products, higher cup products, and Leibniz identities**: `cup21`, `cup12`, `cup1_22`,
  `cup1_13`, `cup1_31`, `cup2_23`, `cup2_32`, `cup3_33`, `cup1_12`, `cup1_21`, `cup2_22`,
  `integral3`, `integral3_cup21_ind`, `integral3_cup12_ind`, pointwise coboundary Leibniz
  identities (`cobdry2_cup1_12`, `cobdry2_cup1_21`, `cobdry2_cup2_22`, `cup3_33_cobdry2_right`),
  and integrated Leibniz identities (`integral3_cup1_22_cobdry1_left`,
  `integral3_cup1_31_cobdry2_left`, `integral3_cup1_22_cobdry1_mod2`,
  `integral3_cup2_32_cobdry2_left`, `integral3_cup3_33_cobdry2_right`).
-/

public section

universe u v

namespace AlgebraicTopology.CubicLattice

/-! ### 1. Cells, Orientations, and Half-Translations -/

section Cells

/-- Vertices of the 3D cubic lattice over coordinate type `R`. -/
abbrev Vertex (R : Type u) := Fin 3 → R

/-- Unit cubes `[x, x+1] × [y, y+1] × [z, z+1]` of the 3D cubic lattice, indexed by their
minimal coordinate vertex. -/
abbrev Cube (R : Type u) := Fin 3 → R

/-- Oriented 1-cells (edges) of the 3D cubic lattice, given by an axis direction `dir : Fin 3`
and base vertex `base : Vertex R`. -/
@[ext]
structure Edge (R : Type u) where
  /-- Coordinate axis direction of the edge (`0`, `1`, or `2`). -/
  dir : Fin 3
  /-- Minimal coordinate vertex of the edge. -/
  base : Vertex R
  deriving DecidableEq

/-- Oriented 2-cells (plaquettes / faces) of the 3D cubic lattice, given by a normal axis
`normal : Fin 3` and base vertex `base : Vertex R`. -/
@[ext]
structure Face (R : Type u) where
  /-- Normal coordinate axis of the face (`0`, `1`, or `2`). -/
  normal : Fin 3
  /-- Minimal coordinate vertex of the face. -/
  base : Vertex R
  deriving DecidableEq

/-- Canonical equivalence identifying `Edge R` with `Fin 3 × Vertex R`. -/
def edgeEquivProd {R : Type u} : Edge R ≃ Fin 3 × Vertex R where
  toFun e := (e.dir, e.base)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem edgeEquivProd_def {R : Type u} :
    (edgeEquivProd : Edge R ≃ Fin 3 × Vertex R) =
      ⟨fun e ↦ (e.dir, e.base), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp] theorem edgeEquivProd_apply {R : Type u} (e : Edge R) :
    edgeEquivProd e = (e.dir, e.base) := by rfl

@[simp] theorem edgeEquivProd_symm_apply {R : Type u} (p : Fin 3 × Vertex R) :
    edgeEquivProd.symm p = ⟨p.1, p.2⟩ := by rfl

/-- Canonical equivalence identifying `Face R` with `Fin 3 × Vertex R`. -/
def faceEquivProd {R : Type u} : Face R ≃ Fin 3 × Vertex R where
  toFun f := (f.normal, f.base)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem faceEquivProd_def {R : Type u} :
    (faceEquivProd : Face R ≃ Fin 3 × Vertex R) =
      ⟨fun f ↦ (f.normal, f.base), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp] theorem faceEquivProd_apply {R : Type u} (f : Face R) :
    faceEquivProd f = (f.normal, f.base) := by rfl

@[simp] theorem faceEquivProd_symm_apply {R : Type u} (p : Fin 3 × Vertex R) :
    faceEquivProd.symm p = ⟨p.1, p.2⟩ := by rfl

instance instFiniteEdge {R : Type u} [Finite R] : Finite (Edge R) :=
  Finite.of_equiv (Fin 3 × Vertex R) edgeEquivProd.symm

instance instFintypeEdge {R : Type u} [Fintype R] : Fintype (Edge R) :=
  Fintype.ofEquiv (Fin 3 × Vertex R) edgeEquivProd.symm

instance instFiniteFace {R : Type u} [Finite R] : Finite (Face R) :=
  Finite.of_equiv (Fin 3 × Vertex R) faceEquivProd.symm

instance instFintypeFace {R : Type u} [Fintype R] : Fintype (Face R) :=
  Fintype.ofEquiv (Fin 3 × Vertex R) faceEquivProd.symm

/-- Standard basis displacement `e_d` along coordinate axis `d : Fin 3`. -/
@[expose] def basisDir {R : Type u} [Zero R] [One R] (d : Fin 3) : Vertex R := Pi.single d 1

theorem basisDir_def {R : Type u} [Zero R] [One R] (d : Fin 3) :
    (basisDir d : Vertex R) = Pi.single d 1 := rfl

@[simp] theorem basisDir_apply {R : Type u} [Zero R] [One R] (d i : Fin 3) :
    (basisDir d : Vertex R) i = if i = d then 1 else 0 := by
  rw [basisDir_def, Pi.single_apply]

/-- Sum of the three basis vectors equals the all-ones vector. -/
theorem basisDir_sum_eq_one {R : Type u} [AddCommMonoid R] [One R] :
    (basisDir 0 : Vertex R) + basisDir 1 + basisDir 2 = fun _ ↦ 1 := by
  ext i; fin_cases i <;> simp

/-- Complement indicator of axis `0` equals `basisDir 1 + basisDir 2`. -/
theorem compBasisDir_zero {R : Type u} [AddCommMonoid R] [One R] :
    (fun i : Fin 3 ↦ if i = 0 then (0 : R) else 1) = basisDir 1 + basisDir 2 := by
  ext i; fin_cases i <;> simp

/-- Complement indicator of axis `1` equals `basisDir 0 + basisDir 2`. -/
theorem compBasisDir_one {R : Type u} [AddCommMonoid R] [One R] :
    (fun i : Fin 3 ↦ if i = 1 then (0 : R) else 1) = basisDir 0 + basisDir 2 := by
  ext i; fin_cases i <;> simp

/-- Complement indicator of axis `2` equals `basisDir 0 + basisDir 1`. -/
theorem compBasisDir_two {R : Type u} [AddCommMonoid R] [One R] :
    (fun i : Fin 3 ↦ if i = 2 then (0 : R) else 1) = basisDir 0 + basisDir 1 := by
  ext i; fin_cases i <;> simp

/-- Complement indicator `fun i ↦ if i = d then 0 else 1` plus `basisDir d` equals `1`. -/
theorem compBasisDir_add_basisDir {R : Type u} [AddCommMonoid R] [One R] (d : Fin 3) :
    (fun i ↦ if i = d then (0 : R) else 1) + basisDir d = fun _ ↦ 1 := by
  ext i; by_cases h : i = d <;> simp [h]

/-- `basisDir d` plus its complement indicator equals `fun _ ↦ 1`. -/
theorem basisDir_add_compBasisDir {R : Type u} [AddCommMonoid R] [One R] (d : Fin 3) :
    basisDir d + (fun i ↦ if i = d then (0 : R) else 1) = fun _ ↦ 1 := by
  rw [add_comm, compBasisDir_add_basisDir]

/-- Canonical ascending basis-shift normalization helper `(1, 0) ↦ (0, 1)`. -/
private theorem add_basisDir_1_0 {R : Type u} [AddCommMonoid R] [One R] (c : Vertex R) :
    c + basisDir 1 + basisDir 0 = c + basisDir 0 + basisDir 1 := add_right_comm _ _ _

/-- Canonical ascending basis-shift normalization helper `(2, 0) ↦ (0, 2)`. -/
private theorem add_basisDir_2_0 {R : Type u} [AddCommMonoid R] [One R] (c : Vertex R) :
    c + basisDir 2 + basisDir 0 = c + basisDir 0 + basisDir 2 := add_right_comm _ _ _

/-- Canonical ascending basis-shift normalization helper `(2, 1) ↦ (1, 2)`. -/
private theorem add_basisDir_2_1 {R : Type u} [AddCommMonoid R] [One R] (c : Vertex R) :
    c + basisDir 2 + basisDir 1 = c + basisDir 1 + basisDir 2 := add_right_comm _ _ _

/-- First varying coordinate axis (in ascending order) of a face with normal `n`. -/
@[expose] def faceAxis1 (n : Fin 3) : Fin 3 := if n = 0 then 1 else 0

theorem faceAxis1_def (n : Fin 3) : faceAxis1 n = if n = 0 then 1 else 0 := rfl

@[simp] theorem faceAxis1_zero : faceAxis1 0 = 1 := rfl

@[simp] theorem faceAxis1_one : faceAxis1 1 = 0 := rfl

@[simp] theorem faceAxis1_two : faceAxis1 2 = 0 := rfl

/-- Second varying coordinate axis (in ascending order) of a face with normal `n`. -/
@[expose] def faceAxis2 (n : Fin 3) : Fin 3 := if n = 2 then 1 else 2

theorem faceAxis2_def (n : Fin 3) : faceAxis2 n = if n = 2 then 1 else 2 := rfl

@[simp] theorem faceAxis2_zero : faceAxis2 0 = 2 := rfl

@[simp] theorem faceAxis2_one : faceAxis2 1 = 2 := rfl

@[simp] theorem faceAxis2_two : faceAxis2 2 = 1 := rfl

/-- Relative orientation sign `(+1, -1, +1)` on axes `(0, 1, 2)`. -/
@[expose] def orientSign (d : Fin 3) : ℤ := if d = 1 then -1 else 1

theorem orientSign_def (d : Fin 3) : orientSign d = if d = 1 then -1 else 1 := rfl

theorem orientSign_apply (d : Fin 3) : orientSign d = if d = 1 then -1 else 1 := rfl

@[simp] theorem orientSign_zero : orientSign 0 = 1 := rfl

@[simp] theorem orientSign_one : orientSign 1 = -1 := rfl

@[simp] theorem orientSign_two : orientSign 2 = 1 := rfl

/-- Squaring `orientSign` yields `1`. -/
@[simp] theorem orientSign_mul_self (d : Fin 3) : orientSign d * orientSign d = 1 := by
  fin_cases d <;> rfl

/-- Cast of `orientSign d` into a ring of characteristic `2` equals `1`. -/
@[simp] theorem orientSign_cast_charTwo {K : Type v} [Ring K] [CharP K 2] (d : Fin 3) :
    (orientSign d : K) = 1 := by
  fin_cases d
  · simp
  · simpa using CharTwo.neg_eq (1 : K)
  · simp

end Cells

section HalfTranslations

variable {R : Type u}

/-- Forward half-translation $t^{1/2}$ from a vertex to the cube sharing its minimal corner. -/
@[expose] def halfTransVertexCube (v : Vertex R) : Cube R := v

theorem halfTransVertexCube_def : (halfTransVertexCube : Vertex R → Cube R) = fun v ↦ v := rfl

@[simp] theorem halfTransVertexCube_apply (v : Vertex R) : halfTransVertexCube v = v := rfl

/-- Inverse half-translation $t^{-1/2}$ from cubes to vertices
(inverse to `halfTransVertexCube`). -/
@[expose] def invHalfTransVertexCube (c : Cube R) : Vertex R := c

theorem invHalfTransVertexCube_def : (invHalfTransVertexCube : Cube R → Vertex R) = fun c ↦ c :=
  rfl

@[simp] theorem invHalfTransVertexCube_apply (c : Cube R) : invHalfTransVertexCube c = c := rfl

/-- `invHalfTransVertexCube` is left inverse to `halfTransVertexCube`. -/
theorem invHalfTransVertexCube_halfTransVertexCube (v : Vertex R) :
    invHalfTransVertexCube (halfTransVertexCube v) = v := rfl

/-- `invHalfTransVertexCube` is right inverse to `halfTransVertexCube`. -/
theorem halfTransVertexCube_invHalfTransVertexCube (c : Cube R) :
    halfTransVertexCube (invHalfTransVertexCube c) = c := rfl

/-- Equivalence `Vertex R ≃ Cube R` induced by `halfTransVertexCube`. -/
def halfTransVertexCubeEquiv : Vertex R ≃ Cube R where
  toFun := halfTransVertexCube
  invFun := invHalfTransVertexCube
  left_inv := invHalfTransVertexCube_halfTransVertexCube
  right_inv := halfTransVertexCube_invHalfTransVertexCube

theorem halfTransVertexCubeEquiv_def :
    (halfTransVertexCubeEquiv : Vertex R ≃ Cube R) =
      ⟨halfTransVertexCube, invHalfTransVertexCube,
        invHalfTransVertexCube_halfTransVertexCube,
        halfTransVertexCube_invHalfTransVertexCube⟩ := by rfl

@[simp] theorem halfTransVertexCubeEquiv_apply (v : Vertex R) :
    halfTransVertexCubeEquiv v = halfTransVertexCube v := by rfl

@[simp] theorem halfTransVertexCubeEquiv_symm_apply (c : Cube R) :
    halfTransVertexCubeEquiv.symm c = invHalfTransVertexCube c := by rfl

variable [AddCommGroup R] [One R]

/-- Forward half-translation $t^{1/2}$ mapping a cube to its maximal corner vertex. -/
@[expose] def halfTransCubeVertex (c : Cube R) : Vertex R := c + fun _ ↦ 1

theorem halfTransCubeVertex_def :
    (halfTransCubeVertex : Cube R → Vertex R) = fun c ↦ c + fun _ ↦ 1 := rfl

@[simp] theorem halfTransCubeVertex_apply (c : Cube R) :
    halfTransCubeVertex c = c + fun _ ↦ 1 := rfl

/-- Inverse half-translation $t^{-1/2}$ from vertices to cubes
(inverse to `halfTransCubeVertex`). -/
@[expose] def invHalfTransCubeVertex (v : Vertex R) : Cube R := v - fun _ ↦ 1

theorem invHalfTransCubeVertex_def :
    (invHalfTransCubeVertex : Vertex R → Cube R) = fun v ↦ v - fun _ ↦ 1 := rfl

@[simp] theorem invHalfTransCubeVertex_apply (v : Vertex R) :
    invHalfTransCubeVertex v = v - fun _ ↦ 1 := rfl

/-- Forward half-translation $t^{1/2}$ mapping an edge to its dual face. -/
@[expose] def halfTransEdge (e : Edge R) : Face R := ⟨e.dir, e.base + basisDir e.dir⟩

theorem halfTransEdge_def :
    (halfTransEdge : Edge R → Face R) = fun e ↦ ⟨e.dir, e.base + basisDir e.dir⟩ := rfl

@[simp] theorem halfTransEdge_normal (e : Edge R) : (halfTransEdge e).normal = e.dir := rfl

@[simp] theorem halfTransEdge_base (e : Edge R) :
    (halfTransEdge e).base = e.base + basisDir e.dir := rfl

/-- Forward half-translation $t^{1/2}$ mapping a face to its dual edge. -/
@[expose] def halfTransFace (f : Face R) : Edge R :=
  ⟨f.normal, f.base + fun i ↦ if i = f.normal then 0 else 1⟩

theorem halfTransFace_def :
    (halfTransFace : Face R → Edge R) =
      fun f ↦ ⟨f.normal, f.base + fun i ↦ if i = f.normal then 0 else 1⟩ := rfl

@[simp] theorem halfTransFace_dir (f : Face R) : (halfTransFace f).dir = f.normal := rfl

@[simp] theorem halfTransFace_base (f : Face R) :
    (halfTransFace f).base = f.base + fun i ↦ if i = f.normal then 0 else 1 := rfl

/-- Inverse half-translation $t^{-1/2}$ from edges to faces (inverse to `halfTransFace`). -/
@[expose] def invHalfTransEdge (e : Edge R) : Face R :=
  ⟨e.dir, e.base - fun i ↦ if i = e.dir then 0 else 1⟩

theorem invHalfTransEdge_def :
    (invHalfTransEdge : Edge R → Face R) =
      fun e ↦ ⟨e.dir, e.base - fun i ↦ if i = e.dir then 0 else 1⟩ := rfl

@[simp] theorem invHalfTransEdge_normal (e : Edge R) : (invHalfTransEdge e).normal = e.dir := rfl

@[simp] theorem invHalfTransEdge_base (e : Edge R) :
    (invHalfTransEdge e).base = e.base - fun i ↦ if i = e.dir then 0 else 1 := rfl

/-- Inverse half-translation $t^{-1/2}$ from faces to edges (inverse to `halfTransEdge`). -/
@[expose] def invHalfTransFace (f : Face R) : Edge R := ⟨f.normal, f.base - basisDir f.normal⟩

theorem invHalfTransFace_def :
    (invHalfTransFace : Face R → Edge R) = fun f ↦ ⟨f.normal, f.base - basisDir f.normal⟩ := rfl

@[simp] theorem invHalfTransFace_dir (f : Face R) : (invHalfTransFace f).dir = f.normal := rfl

@[simp] theorem invHalfTransFace_base (f : Face R) :
    (invHalfTransFace f).base = f.base - basisDir f.normal := rfl

/-- Diagonal full unit translation $t$ on vertices (`v ↦ v + (1, 1, 1)`). -/
@[expose] def fullTransVertex (v : Vertex R) : Vertex R := v + fun _ ↦ 1

theorem fullTransVertex_def :
    (fullTransVertex : Vertex R → Vertex R) = fun v ↦ v + fun _ ↦ 1 := rfl

@[simp] theorem fullTransVertex_apply (v : Vertex R) : fullTransVertex v = v + fun _ ↦ 1 := rfl

/-- Diagonal full unit translation $t$ on edges. -/
@[expose] def fullTransEdge (e : Edge R) : Edge R := ⟨e.dir, e.base + fun _ ↦ 1⟩

theorem fullTransEdge_def :
    (fullTransEdge : Edge R → Edge R) = fun e ↦ ⟨e.dir, e.base + fun _ ↦ 1⟩ := rfl

@[simp] theorem fullTransEdge_dir (e : Edge R) : (fullTransEdge e).dir = e.dir := rfl

@[simp] theorem fullTransEdge_base (e : Edge R) :
    (fullTransEdge e).base = e.base + fun _ ↦ 1 := rfl

/-- Diagonal full unit translation $t$ on faces. -/
@[expose] def fullTransFace (f : Face R) : Face R := ⟨f.normal, f.base + fun _ ↦ 1⟩

theorem fullTransFace_def :
    (fullTransFace : Face R → Face R) = fun f ↦ ⟨f.normal, f.base + fun _ ↦ 1⟩ := rfl

@[simp] theorem fullTransFace_normal (f : Face R) : (fullTransFace f).normal = f.normal := rfl

@[simp] theorem fullTransFace_base (f : Face R) :
    (fullTransFace f).base = f.base + fun _ ↦ 1 := rfl

/-- Diagonal full unit translation $t$ on cubes. -/
@[expose] def fullTransCube (c : Cube R) : Cube R := c + fun _ ↦ 1

theorem fullTransCube_def : (fullTransCube : Cube R → Cube R) = fun c ↦ c + fun _ ↦ 1 := rfl

@[simp] theorem fullTransCube_apply (c : Cube R) : fullTransCube c = c + fun _ ↦ 1 := rfl

/-- Composing `halfTransFace` and `halfTransEdge` recovers `fullTransEdge`. -/
@[simp] theorem halfTransFace_halfTransEdge (e : Edge R) :
    halfTransFace (halfTransEdge e) = fullTransEdge e := by
  apply Edge.ext
  · rfl
  · ext i; by_cases h : i = e.dir <;> simp [h]

/-- Composing `halfTransEdge` and `halfTransFace` recovers `fullTransFace`. -/
@[simp] theorem halfTransEdge_halfTransFace (f : Face R) :
    halfTransEdge (halfTransFace f) = fullTransFace f := by
  apply Face.ext
  · rfl
  · simp [add_assoc, compBasisDir_add_basisDir]

/-- Composing `halfTransCubeVertex` and `halfTransVertexCube` gives `fullTransVertex`. -/
theorem halfTransCubeVertex_halfTransVertexCube (v : Vertex R) :
    halfTransCubeVertex (halfTransVertexCube v) = fullTransVertex v := rfl

/-- Composing `halfTransVertexCube` and `halfTransCubeVertex` gives `fullTransCube`. -/
theorem halfTransVertexCube_halfTransCubeVertex (c : Cube R) :
    halfTransVertexCube (halfTransCubeVertex c) = fullTransCube c := rfl

/-- `invHalfTransEdge` is left inverse to `halfTransFace`. -/
@[simp] theorem invHalfTransEdge_halfTransFace (f : Face R) :
    invHalfTransEdge (halfTransFace f) = f := by
  apply Face.ext
  · rfl
  · ext i; by_cases h : i = f.normal <;> simp [h]

/-- `invHalfTransEdge` is right inverse to `halfTransFace`. -/
@[simp] theorem halfTransFace_invHalfTransEdge (e : Edge R) :
    halfTransFace (invHalfTransEdge e) = e := by
  apply Edge.ext
  · rfl
  · ext i; by_cases h : i = e.dir <;> simp [h]

/-- `invHalfTransFace` is left inverse to `halfTransEdge`. -/
@[simp] theorem invHalfTransFace_halfTransEdge (e : Edge R) :
    invHalfTransFace (halfTransEdge e) = e := by
  apply Edge.ext
  · rfl
  · simp

/-- `invHalfTransFace` is right inverse to `halfTransEdge`. -/
@[simp] theorem halfTransEdge_invHalfTransFace (f : Face R) :
    halfTransEdge (invHalfTransFace f) = f := by
  apply Face.ext
  · rfl
  · simp

/-- `invHalfTransCubeVertex` is left inverse to `halfTransCubeVertex`. -/
theorem invHalfTransCubeVertex_halfTransCubeVertex (c : Cube R) :
    invHalfTransCubeVertex (halfTransCubeVertex c) = c := by simp

/-- `invHalfTransCubeVertex` is right inverse to `halfTransCubeVertex`. -/
theorem halfTransCubeVertex_invHalfTransCubeVertex (v : Vertex R) :
    halfTransCubeVertex (invHalfTransCubeVertex v) = v := by simp

/-- Equivalence `Cube R ≃ Vertex R` induced by `halfTransCubeVertex`. -/
def halfTransCubeVertexEquiv : Cube R ≃ Vertex R where
  toFun := halfTransCubeVertex
  invFun := invHalfTransCubeVertex
  left_inv := invHalfTransCubeVertex_halfTransCubeVertex
  right_inv := halfTransCubeVertex_invHalfTransCubeVertex

theorem halfTransCubeVertexEquiv_def :
    (halfTransCubeVertexEquiv : Cube R ≃ Vertex R) =
      ⟨halfTransCubeVertex, invHalfTransCubeVertex,
        invHalfTransCubeVertex_halfTransCubeVertex,
        halfTransCubeVertex_invHalfTransCubeVertex⟩ := by rfl

@[simp] theorem halfTransCubeVertexEquiv_apply (c : Cube R) :
    halfTransCubeVertexEquiv c = halfTransCubeVertex c := by rfl

@[simp] theorem halfTransCubeVertexEquiv_symm_apply (v : Vertex R) :
    halfTransCubeVertexEquiv.symm v = invHalfTransCubeVertex v := by rfl

/-- Equivalence `Edge R ≃ Face R` induced by `halfTransEdge`. -/
def halfTransEdgeEquiv : Edge R ≃ Face R where
  toFun := halfTransEdge
  invFun := invHalfTransFace
  left_inv := invHalfTransFace_halfTransEdge
  right_inv := halfTransEdge_invHalfTransFace

theorem halfTransEdgeEquiv_def :
    (halfTransEdgeEquiv : Edge R ≃ Face R) =
      ⟨halfTransEdge, invHalfTransFace, invHalfTransFace_halfTransEdge,
        halfTransEdge_invHalfTransFace⟩ := by rfl

@[simp] theorem halfTransEdgeEquiv_apply (e : Edge R) :
    halfTransEdgeEquiv e = halfTransEdge e := by rfl

@[simp] theorem halfTransEdgeEquiv_symm_apply (f : Face R) :
    halfTransEdgeEquiv.symm f = invHalfTransFace f := by rfl

/-- Equivalence `Face R ≃ Edge R` induced by `halfTransFace`. -/
def halfTransFaceEquiv : Face R ≃ Edge R where
  toFun := halfTransFace
  invFun := invHalfTransEdge
  left_inv := invHalfTransEdge_halfTransFace
  right_inv := halfTransFace_invHalfTransEdge

theorem halfTransFaceEquiv_def :
    (halfTransFaceEquiv : Face R ≃ Edge R) =
      ⟨halfTransFace, invHalfTransEdge, invHalfTransEdge_halfTransFace,
        halfTransFace_invHalfTransEdge⟩ := by rfl

@[simp] theorem halfTransFaceEquiv_apply (f : Face R) :
    halfTransFaceEquiv f = halfTransFace f := by rfl

@[simp] theorem halfTransFaceEquiv_symm_apply (e : Edge R) :
    halfTransFaceEquiv.symm e = invHalfTransEdge e := by rfl

/-- `orientSign` is preserved by `halfTransEdge`. -/
theorem orientSign_halfTransEdge (e : Edge R) :
    orientSign (halfTransEdge e).normal = orientSign e.dir := rfl

/-- `orientSign` is preserved by `halfTransFace`. -/
theorem orientSign_halfTransFace (f : Face R) :
    orientSign (halfTransFace f).dir = orientSign f.normal := rfl

/-- `orientSign` is preserved by `invHalfTransEdge`. -/
theorem orientSign_invHalfTransEdge (e : Edge R) :
    orientSign (invHalfTransEdge e).normal = orientSign e.dir := rfl

/-- `orientSign` is preserved by `invHalfTransFace`. -/
theorem orientSign_invHalfTransFace (f : Face R) :
    orientSign (invHalfTransFace f).dir = orientSign f.normal := rfl

end HalfTranslations

/-! ### 2. Chains, Cochains, Boundaries, Coboundaries, and Duality -/

section ChainsAndCochains

/-- Degree-$0$ cochains on the cubic lattice with coefficients in `K`. -/
abbrev Cochain0 (R : Type u) (K : Type v) := Vertex R → K

/-- Degree-$1$ cochains on the cubic lattice with coefficients in `K`. -/
abbrev Cochain1 (R : Type u) (K : Type v) := Edge R → K

/-- Degree-$2$ cochains on the cubic lattice with coefficients in `K`. -/
abbrev Cochain2 (R : Type u) (K : Type v) := Face R → K

/-- Degree-$3$ cochains on the cubic lattice with coefficients in `K`. -/
abbrev Cochain3 (R : Type u) (K : Type v) := Cube R → K

section Indicators

variable {R : Type u} [DecidableEq R] {K : Type v} [Zero K] [One K]

/-- Indicator $0$-cochain supported at a single vertex `v`. -/
def indVertex (v : Vertex R) : Cochain0 R K := fun w ↦ if w = v then 1 else 0

theorem indVertex_def (v : Vertex R) :
    (indVertex v : Cochain0 R K) = fun w ↦ if w = v then 1 else 0 := by rfl

@[simp] theorem indVertex_apply (v w : Vertex R) :
    (indVertex v : Cochain0 R K) w = if w = v then 1 else 0 := by rfl

/-- Indicator $1$-cochain supported at a single edge `e`. -/
def indEdge (e : Edge R) : Cochain1 R K := fun e' ↦ if e' = e then 1 else 0

theorem indEdge_def (e : Edge R) :
    (indEdge e : Cochain1 R K) = fun e' ↦ if e' = e then 1 else 0 := by rfl

@[simp] theorem indEdge_apply (e e' : Edge R) :
    (indEdge e : Cochain1 R K) e' = if e' = e then 1 else 0 := by rfl

/-- Indicator $2$-cochain supported at a single face `f`. -/
def indFace (f : Face R) : Cochain2 R K := fun f' ↦ if f' = f then 1 else 0

theorem indFace_def (f : Face R) :
    (indFace f : Cochain2 R K) = fun f' ↦ if f' = f then 1 else 0 := by rfl

@[simp] theorem indFace_apply (f f' : Face R) :
    (indFace f : Cochain2 R K) f' = if f' = f then 1 else 0 := by rfl

/-- Indicator $3$-cochain supported at a single cube `c`. -/
def indCube (c : Cube R) : Cochain3 R K := fun c' ↦ if c' = c then 1 else 0

theorem indCube_def (c : Cube R) :
    (indCube c : Cochain3 R K) = fun c' ↦ if c' = c then 1 else 0 := by rfl

@[simp] theorem indCube_apply (c c' : Cube R) :
    (indCube c : Cochain3 R K) c' = if c' = c then 1 else 0 := by rfl

end Indicators

section Pairing

variable {K : Type v} [CommRing K]

/-- Canonical evaluation pairing between a cochain `α → K` and a finitely supported chain
`α →₀ K`. -/
noncomputable def pairing {α : Type*} (a : α → K) (x : α →₀ K) : K :=
  Finsupp.linearCombination K a x

theorem pairing_def {α : Type*} (a : α → K) (x : α →₀ K) :
    pairing a x = Finsupp.linearCombination K a x := by rfl

theorem pairing_apply {α : Type*} (a : α → K) (x : α →₀ K) :
    pairing a x = x.sum fun i c ↦ c * a i := by
  rw [pairing_def, Finsupp.linearCombination_apply]; simp [smul_eq_mul]

@[simp] theorem pairing_single {α : Type*} (a : α → K) (i : α) (k : K) :
    pairing a (Finsupp.single i k) = k * a i := by
  rw [pairing_def, Finsupp.linearCombination_single, smul_eq_mul]

@[simp] theorem pairing_zero_right {α : Type*} (a : α → K) : pairing a (0 : α →₀ K) = 0 := by
  rw [pairing_def, map_zero]

@[simp] theorem pairing_zero_left {α : Type*} (x : α →₀ K) : pairing (0 : α → K) x = 0 := by
  rw [pairing_def, Finsupp.linearCombination_zero_apply]

@[simp] theorem pairing_add_right {α : Type*} (a : α → K) (x y : α →₀ K) :
    pairing a (x + y) = pairing a x + pairing a y := by
  simp only [pairing_def, map_add]

@[simp] theorem pairing_sub_right {α : Type*} (a : α → K) (x y : α →₀ K) :
    pairing a (x - y) = pairing a x - pairing a y := by
  simp only [pairing_def, map_sub]

@[simp] theorem pairing_smul_right {α : Type*} (a : α → K) (k : K) (x : α →₀ K) :
    pairing a (k • x) = k * pairing a x := by
  simp only [pairing_def, map_smul, smul_eq_mul]

@[simp] theorem pairing_add_left {α : Type*} (a b : α → K) (x : α →₀ K) :
    pairing (a + b) x = pairing a x + pairing b x := by
  simp [pairing_apply, mul_add, Finsupp.sum_add]

@[simp] theorem pairing_sub_left {α : Type*} (a b : α → K) (x : α →₀ K) :
    pairing (a - b) x = pairing a x - pairing b x := by
  simp [pairing_apply, mul_sub, Finsupp.sum_sub]

@[simp] theorem pairing_smul_left {α : Type*} (k : K) (a : α → K) (x : α →₀ K) :
    pairing (fun i ↦ k * a i) x = k * pairing a x := by
  simp only [pairing_apply, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

end Pairing

section Coboundary

variable {R : Type u} [AddCommGroup R] [One R] {K : Type v} [CommRing K]

/-- Cellular coboundary $\delta : C^0(R; K) \to C^1(R; K)$. -/
def cobdry0 (a : Cochain0 R K) (e : Edge R) : K := a (e.base + basisDir e.dir) - a e.base

theorem cobdry0_def (a : Cochain0 R K) :
    cobdry0 a = fun e ↦ a (e.base + basisDir e.dir) - a e.base := by rfl

@[simp] theorem cobdry0_apply (a : Cochain0 R K) (e : Edge R) :
    cobdry0 a e = a (e.base + basisDir e.dir) - a e.base := by rfl

/-- Cellular coboundary $\delta : C^1(R; K) \to C^2(R; K)$. -/
def cobdry1 (a : Cochain1 R K) (f : Face R) : K :=
  a ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩ -
    a ⟨faceAxis2 f.normal, f.base⟩ -
    a ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ +
    a ⟨faceAxis1 f.normal, f.base⟩

theorem cobdry1_def (a : Cochain1 R K) :
    cobdry1 a = fun f ↦
      a ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩ -
        a ⟨faceAxis2 f.normal, f.base⟩ -
        a ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ +
        a ⟨faceAxis1 f.normal, f.base⟩ := by rfl

@[simp] theorem cobdry1_apply (a : Cochain1 R K) (f : Face R) :
    cobdry1 a f =
      a ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩ -
        a ⟨faceAxis2 f.normal, f.base⟩ -
        a ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ +
        a ⟨faceAxis1 f.normal, f.base⟩ := by rfl

/-- Cellular coboundary $\delta : C^2(R; K) \to C^3(R; K)$. -/
def cobdry2 (a : Cochain2 R K) (c : Cube R) : K :=
  a ⟨0, c + basisDir 0⟩ - a ⟨0, c⟩ - a ⟨1, c + basisDir 1⟩ + a ⟨1, c⟩ +
    a ⟨2, c + basisDir 2⟩ - a ⟨2, c⟩

theorem cobdry2_def (a : Cochain2 R K) :
    cobdry2 a = fun c ↦
      a ⟨0, c + basisDir 0⟩ - a ⟨0, c⟩ - a ⟨1, c + basisDir 1⟩ + a ⟨1, c⟩ +
        a ⟨2, c + basisDir 2⟩ - a ⟨2, c⟩ := by rfl

@[simp] theorem cobdry2_apply (a : Cochain2 R K) (c : Cube R) :
    cobdry2 a c =
      a ⟨0, c + basisDir 0⟩ - a ⟨0, c⟩ - a ⟨1, c + basisDir 1⟩ + a ⟨1, c⟩ +
        a ⟨2, c + basisDir 2⟩ - a ⟨2, c⟩ := by rfl

/-- Sum presentation of `cobdry2 a c` weighted by `orientSign`. -/
theorem cobdry2_eq_sum (a : Cochain2 R K) (c : Cube R) :
    cobdry2 a c = ∑ d : Fin 3, (orientSign d : K) * (a ⟨d, c + basisDir d⟩ - a ⟨d, c⟩) := by
  rw [Fin.sum_univ_three, cobdry2_apply]
  simp only [orientSign_zero, orientSign_one, orientSign_two, Int.cast_one, Int.cast_neg]
  ring

/-- $\delta_1 \circ \delta_0 = 0$ on $0$-cochains, pointwise at each face. -/
theorem cobdry1_cobdry0_eq_zero_apply (a : Cochain0 R K) (f : Face R) :
    cobdry1 (cobdry0 a) f = 0 := by
  simp only [cobdry1_apply, cobdry0_apply]
  rw [add_right_comm f.base (basisDir (faceAxis2 f.normal)) (basisDir (faceAxis1 f.normal))]
  ring

/-- $\delta_1 \circ \delta_0 = 0$ as a map on $0$-cochains. -/
@[simp] theorem cobdry1_cobdry0_eq_zero (a : Cochain0 R K) : cobdry1 (cobdry0 a) = 0 := by
  funext f; exact cobdry1_cobdry0_eq_zero_apply a f

/-- $\delta_2 \circ \delta_1 = 0$ on $1$-cochains, pointwise at each cube. -/
theorem cobdry2_cobdry1_eq_zero_apply (a : Cochain1 R K) (c : Cube R) :
    cobdry2 (cobdry1 a) c = 0 := by
  simp only [cobdry2_apply, cobdry1_apply, faceAxis1_zero, faceAxis2_zero,
    faceAxis1_one, faceAxis2_one, faceAxis1_two, faceAxis2_two, add_assoc]
  simp only [← add_assoc, add_basisDir_1_0, add_basisDir_2_0, add_basisDir_2_1]
  ring

/-- $\delta_2 \circ \delta_1 = 0$ as a map on $1$-cochains. -/
@[simp] theorem cobdry2_cobdry1_eq_zero (a : Cochain1 R K) : cobdry2 (cobdry1 a) = 0 := by
  funext c; exact cobdry2_cobdry1_eq_zero_apply a c

end Coboundary

section BoundariesAndStokes

/-- Rewriting `(a = b) ↔ (c = d)` via difference cancellation `a - b = d - c`. -/
private theorem vertex_iff_neg {R : Type u} [AddCommGroup R] {a b c d : Vertex R}
    (h : a - b = d - c) : a = b ↔ c = d := by
  rw [← sub_eq_zero, h, sub_eq_zero, eq_comm]

variable {R : Type u} [AddCommGroup R] [One R]

/-- Cellular boundary of an edge `e : Edge R` as a finitely supported $0$-chain over `K`. -/
noncomputable def bdryEdge (K : Type v) [CommRing K] (e : Edge R) : Vertex R →₀ K :=
  Finsupp.single (e.base + basisDir e.dir) 1 - Finsupp.single e.base 1

theorem bdryEdge_def {K : Type v} [CommRing K] (e : Edge R) :
    bdryEdge K e = Finsupp.single (e.base + basisDir e.dir) 1 - Finsupp.single e.base 1 := by rfl

@[simp] theorem bdryEdge_apply [DecidableEq R] {K : Type v} [CommRing K] (e : Edge R)
    (v : Vertex R) :
    bdryEdge K e v =
      (if e.base + basisDir e.dir = v then (1 : K) else 0) - (if e.base = v then 1 else 0) := by
  simp [bdryEdge_def, Finsupp.single_apply]

/-- Cellular boundary of a face `f : Face R` as a finitely supported $1$-chain over `K`. -/
noncomputable def bdryFace (K : Type v) [CommRing K] (f : Face R) : Edge R →₀ K :=
  let a₁ := faceAxis1 f.normal
  let a₂ := faceAxis2 f.normal
  Finsupp.single ⟨a₂, f.base + basisDir a₁⟩ 1 - Finsupp.single ⟨a₂, f.base⟩ 1 -
    Finsupp.single ⟨a₁, f.base + basisDir a₂⟩ 1 + Finsupp.single ⟨a₁, f.base⟩ 1

theorem bdryFace_def {K : Type v} [CommRing K] (f : Face R) :
    bdryFace K f =
      Finsupp.single ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩ 1 -
        Finsupp.single ⟨faceAxis2 f.normal, f.base⟩ 1 -
        Finsupp.single ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ 1 +
        Finsupp.single ⟨faceAxis1 f.normal, f.base⟩ 1 := by rfl

@[simp] theorem bdryFace_apply [DecidableEq R] {K : Type v} [CommRing K] (f : Face R)
    (e : Edge R) :
    bdryFace K f e =
      (if (⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩ : Edge R) = e then
        (1 : K) else 0) -
      (if (⟨faceAxis2 f.normal, f.base⟩ : Edge R) = e then 1 else 0) -
      (if (⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ : Edge R) = e then
        1 else 0) +
      (if (⟨faceAxis1 f.normal, f.base⟩ : Edge R) = e then 1 else 0) := by
  simp [bdryFace_def, Finsupp.single_apply]

/-- Cellular boundary of a cube `c : Cube R` as a finitely supported $2$-chain over `K`. -/
noncomputable def bdryCube (K : Type v) [CommRing K] (c : Cube R) : Face R →₀ K :=
  Finsupp.single ⟨0, c + basisDir 0⟩ 1 - Finsupp.single ⟨0, c⟩ 1 -
    Finsupp.single ⟨1, c + basisDir 1⟩ 1 + Finsupp.single ⟨1, c⟩ 1 +
    Finsupp.single ⟨2, c + basisDir 2⟩ 1 - Finsupp.single ⟨2, c⟩ 1

theorem bdryCube_def {K : Type v} [CommRing K] (c : Cube R) :
    bdryCube K c =
      Finsupp.single ⟨0, c + basisDir 0⟩ 1 - Finsupp.single ⟨0, c⟩ 1 -
        Finsupp.single ⟨1, c + basisDir 1⟩ 1 + Finsupp.single ⟨1, c⟩ 1 +
        Finsupp.single ⟨2, c + basisDir 2⟩ 1 - Finsupp.single ⟨2, c⟩ 1 := by rfl

@[simp] theorem bdryCube_apply [DecidableEq R] {K : Type v} [CommRing K] (c : Cube R)
    (f : Face R) :
    bdryCube K c f =
      (if (⟨0, c + basisDir 0⟩ : Face R) = f then (1 : K) else 0) -
      (if (⟨0, c⟩ : Face R) = f then 1 else 0) -
      (if (⟨1, c + basisDir 1⟩ : Face R) = f then 1 else 0) +
      (if (⟨1, c⟩ : Face R) = f then 1 else 0) +
      (if (⟨2, c + basisDir 2⟩ : Face R) = f then 1 else 0) -
      (if (⟨2, c⟩ : Face R) = f then 1 else 0) := by
  simp [bdryCube_def, Finsupp.single_apply]

variable {K : Type v} [CommRing K]

/-- Sum presentation of `bdryCube` weighted by `orientSign`. -/
theorem bdryCube_eq_sum (c : Cube R) :
    bdryCube K c =
      ∑ d : Fin 3, (orientSign d : K) •
        (Finsupp.single ⟨d, c + basisDir d⟩ (1 : K) - Finsupp.single ⟨d, c⟩ 1) := by
  rw [Fin.sum_univ_three, bdryCube_def]
  simp only [orientSign_zero, orientSign_one, orientSign_two, Int.cast_one, Int.cast_neg,
    one_smul, neg_smul]
  abel

/-- `K`-linear cellular boundary map from $1$-chains to $0$-chains. -/
noncomputable def bdryChain1 : (Edge R →₀ K) →ₗ[K] (Vertex R →₀ K) :=
  Finsupp.linearCombination K (bdryEdge K)

theorem bdryChain1_def :
    (bdryChain1 : (Edge R →₀ K) →ₗ[K] (Vertex R →₀ K)) =
      Finsupp.linearCombination K (bdryEdge K) := by rfl

@[simp] theorem bdryChain1_single (e : Edge R) (k : K) :
    bdryChain1 (Finsupp.single e k) = k • bdryEdge K e := by
  rw [bdryChain1_def, Finsupp.linearCombination_single]

/-- `K`-linear cellular boundary map from $2$-chains to $1$-chains. -/
noncomputable def bdryChain2 : (Face R →₀ K) →ₗ[K] (Edge R →₀ K) :=
  Finsupp.linearCombination K (bdryFace K)

theorem bdryChain2_def :
    (bdryChain2 : (Face R →₀ K) →ₗ[K] (Edge R →₀ K)) =
      Finsupp.linearCombination K (bdryFace K) := by rfl

@[simp] theorem bdryChain2_single (f : Face R) (k : K) :
    bdryChain2 (Finsupp.single f k) = k • bdryFace K f := by
  rw [bdryChain2_def, Finsupp.linearCombination_single]

/-- `K`-linear cellular boundary map from $3$-chains to $2$-chains. -/
noncomputable def bdryChain3 : (Cube R →₀ K) →ₗ[K] (Face R →₀ K) :=
  Finsupp.linearCombination K (bdryCube K)

theorem bdryChain3_def :
    (bdryChain3 : (Cube R →₀ K) →ₗ[K] (Face R →₀ K)) =
      Finsupp.linearCombination K (bdryCube K) := by rfl

@[simp] theorem bdryChain3_single (c : Cube R) (k : K) :
    bdryChain3 (Finsupp.single c k) = k • bdryCube K c := by
  rw [bdryChain3_def, Finsupp.linearCombination_single]

/-- $\partial_1 \circ \partial_2 = 0$ on every face `f : Face R`. -/
@[simp] theorem bdryChain1_bdryFace_eq_zero (f : Face R) : bdryChain1 (bdryFace K f) = 0 := by
  rw [bdryFace_def]
  simp only [map_add, map_sub, bdryChain1_single, one_smul, bdryEdge_def]
  rw [add_right_comm f.base (basisDir (faceAxis2 f.normal)) (basisDir (faceAxis1 f.normal))]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
  abel

/-- $\partial_1 \circ \partial_2 = 0$ on arbitrary $2$-chains. -/
theorem bdryChain1_bdryChain2 (y : Face R →₀ K) : bdryChain1 (bdryChain2 y) = 0 := by
  rw [bdryChain2_def]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single f k =>
    rw [Finsupp.linearCombination_single, map_smul, bdryChain1_bdryFace_eq_zero, smul_zero]

/-- $\partial_2 \circ \partial_3 = 0$ on every cube `c : Cube R`. -/
@[simp] theorem bdryChain2_bdryCube_eq_zero (c : Cube R) : bdryChain2 (bdryCube K c) = 0 := by
  rw [bdryCube_def]
  simp only [map_add, map_sub, bdryChain2_single, one_smul, bdryFace_def,
    faceAxis1_zero, faceAxis2_zero, faceAxis1_one, faceAxis2_one,
    faceAxis1_two, faceAxis2_two]
  rw [add_basisDir_1_0, add_basisDir_2_0, add_basisDir_2_1]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
  abel

/-- $\partial_2 \circ \partial_3 = 0$ on arbitrary $3$-chains. -/
theorem bdryChain2_bdryChain3 (z : Cube R →₀ K) : bdryChain2 (bdryChain3 z) = 0 := by
  rw [bdryChain3_def]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single c k =>
    rw [Finsupp.linearCombination_single, map_smul, bdryChain2_bdryCube_eq_zero, smul_zero]

/-- Stokes / adjointness identity `(δ a₀)(e) = a₀(∂ e)`. -/
theorem pairing_cobdry0_eq_pairing_bdryEdge (a : Cochain0 R K) (e : Edge R) :
    cobdry0 a e = pairing a (bdryEdge K e) := by simp [cobdry0_apply, bdryEdge_def]

/-- Stokes / adjointness identity for `cobdry0` and `bdryChain1`. -/
theorem pairing_cobdry0_eq_pairing_bdryChain1 (a : Cochain0 R K) (x : Edge R →₀ K) :
    pairing (cobdry0 a) x = pairing a (bdryChain1 x) := by
  rw [pairing_def, bdryChain1_def, pairing_def, Finsupp.linearCombination_linearCombination]
  congr 2; funext e; exact pairing_cobdry0_eq_pairing_bdryEdge a e

/-- Stokes / adjointness identity `(δ a₁)(f) = a₁(∂ f)`. -/
theorem pairing_cobdry1_eq_pairing_bdryFace (a : Cochain1 R K) (f : Face R) :
    cobdry1 a f = pairing a (bdryFace K f) := by simp [cobdry1_apply, bdryFace_def]

/-- Stokes / adjointness identity for `cobdry1` and `bdryChain2`. -/
theorem pairing_cobdry1_eq_pairing_bdryChain2 (a : Cochain1 R K) (y : Face R →₀ K) :
    pairing (cobdry1 a) y = pairing a (bdryChain2 y) := by
  rw [pairing_def, bdryChain2_def, pairing_def, Finsupp.linearCombination_linearCombination]
  congr 2; funext f; exact pairing_cobdry1_eq_pairing_bdryFace a f

/-- Stokes / adjointness identity `(δ a₂)(c) = a₂(∂ c)`. -/
theorem pairing_cobdry2_eq_pairing_bdryCube (a : Cochain2 R K) (c : Cube R) :
    cobdry2 a c = pairing a (bdryCube K c) := by simp [cobdry2_apply, bdryCube_def]

/-- Stokes / adjointness identity for `cobdry2` and `bdryChain3`. -/
theorem pairing_cobdry2_eq_pairing_bdryChain3 (a : Cochain2 R K) (z : Cube R →₀ K) :
    pairing (cobdry2 a) z = pairing a (bdryChain3 z) := by
  rw [pairing_def, bdryChain3_def, pairing_def, Finsupp.linearCombination_linearCombination]
  congr 2; funext c; exact pairing_cobdry2_eq_pairing_bdryCube a c

section HalfTransIntertwining

variable [DecidableEq R]

omit [AddCommGroup R] [One R] in
private theorem pairing_indEdge (e : Edge R) (x : Edge R →₀ K) :
    pairing (indEdge e) x = x e := by
  rw [pairing_apply, Finsupp.sum]
  simp only [indEdge_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finsupp.mem_support_iff, ne_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- Exact signed intertwining between `bdryCube` of `halfTransVertexCube v` and `cobdry0` of
`indVertex v`, evaluated at `halfTransEdge e`. -/
theorem bdryCube_halfTransVertex_apply (v : Vertex R) (e : Edge R) :
    bdryCube K (halfTransVertexCube v) (halfTransEdge e) =
      -(orientSign e.dir : K) * cobdry0 (indVertex v) e := by
  rcases e with ⟨d, b⟩
  (fin_cases d <;>
    simp [bdryCube_apply, halfTransVertexCube_apply, halfTransEdge, Face.mk.injEq,
      add_left_inj, eq_comm]); ring

/-- Exact signed intertwining between `bdryCube` of `halfTransVertexCube v` and `cobdry0` of
`indVertex v`, evaluated at an arbitrary face `f`. -/
theorem bdryCube_halfTransVertex_eq (v : Vertex R) (f : Face R) :
    bdryCube K (halfTransVertexCube v) f =
      -(orientSign f.normal : K) * cobdry0 (indVertex v) (invHalfTransFace f) := by
  simpa using bdryCube_halfTransVertex_apply (K := K) v (invHalfTransFace f)

/-- Mod-$2$ intertwining $\partial(t^{1/2} v) = t^{1/2}(\delta v)$ for `bdryCube` and
`cobdry0`. -/
theorem bdryCube_halfTransVertex_mod2 [CharP K 2] (v : Vertex R) (e : Edge R) :
    bdryCube K (halfTransVertexCube v) (halfTransEdge e) = cobdry0 (indVertex v) e := by
  rw [bdryCube_halfTransVertex_apply, orientSign_cast_charTwo, neg_mul, one_mul, CharTwo.neg_eq]

/-- Exact signed intertwining between `bdryFace` of `halfTransEdge e` and `cobdry1` of
`indEdge e`, evaluated at `halfTransFace f`. -/
theorem bdryFace_halfTransEdge_apply (e : Edge R) (f : Face R) :
    bdryFace K (halfTransEdge e) (halfTransFace f) =
      (orientSign e.dir * orientSign f.normal : K) * cobdry1 (indEdge e) f := by
  rcases e with ⟨d, b⟩; rcases f with ⟨n, p⟩
  fin_cases d <;> fin_cases n <;>
    simp only [bdryFace_apply, cobdry1_apply, halfTransEdge, halfTransFace, Edge.mk.injEq,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, compBasisDir_zero,
      compBasisDir_one, compBasisDir_two, faceAxis1_zero, faceAxis2_zero, faceAxis1_one,
      faceAxis2_one, faceAxis1_two, faceAxis2_two, orientSign_zero, orientSign_one,
      orientSign_two, Int.cast_one, Int.cast_neg, Fin.reduceEq, add_assoc, indEdge_apply,
      false_and, true_and, ↓reduceIte, mul_one, mul_zero, mul_neg, neg_mul, neg_neg, one_mul,
      sub_self, sub_zero, zero_sub, add_zero, one_ne_zero, add_left_inj]
  · simp_rw [vertex_iff_neg (a := b + basisDir 0) (b := p + (basisDir 0 + basisDir 2))
      (c := p + basisDir 2) (d := b) (by abel), eq_comm (a := b)]
    ring
  · simp_rw [vertex_iff_neg (a := b + basisDir 0) (b := p + (basisDir 0 + basisDir 1))
      (c := p + basisDir 1) (d := b) (by abel), eq_comm (a := b)]
    ring
  · simp_rw [vertex_iff_neg (a := b + basisDir 1) (b := p + (basisDir 1 + basisDir 2))
      (c := p + basisDir 2) (d := b) (by abel), eq_comm (a := b)]
    ring
  · simp_rw [vertex_iff_neg (a := b + (basisDir 1 + basisDir 0))
        (b := p + (basisDir 0 + basisDir 1)) (c := p) (d := b) (by abel),
      vertex_iff_neg (a := b + basisDir 1) (b := p + (basisDir 0 + basisDir 1))
        (c := p + basisDir 0) (d := b) (by abel)]
    ring
  · simp_rw [vertex_iff_neg (a := b + (basisDir 2 + basisDir 1))
        (b := p + (basisDir 1 + basisDir 2)) (c := p) (d := b) (by abel),
      vertex_iff_neg (a := b + basisDir 2) (b := p + (basisDir 1 + basisDir 2))
        (c := p + basisDir 1) (d := b) (by abel)]
    ring
  · simp_rw [vertex_iff_neg (a := b + (basisDir 2 + basisDir 0))
        (b := p + (basisDir 0 + basisDir 2)) (c := p) (d := b) (by abel),
      vertex_iff_neg (a := b + basisDir 2) (b := p + (basisDir 0 + basisDir 2))
        (c := p + basisDir 0) (d := b) (by abel)]
    ring

/-- Exact signed intertwining between `bdryFace` of `halfTransEdge e` and `cobdry1` of
`indEdge e`, evaluated at an arbitrary edge `e'`. -/
theorem bdryFace_halfTransEdge_eq (e e' : Edge R) :
    bdryFace K (halfTransEdge e) e' =
      (orientSign e.dir * orientSign e'.dir : K) * cobdry1 (indEdge e) (invHalfTransEdge e') := by
  simpa using bdryFace_halfTransEdge_apply (K := K) e (invHalfTransEdge e')

/-- Mod-$2$ intertwining $\partial(t^{1/2} e) = t^{1/2}(\delta e)$ for `bdryFace` and
`cobdry1`. -/
theorem bdryFace_halfTransEdge_mod2 [CharP K 2] (e : Edge R) (f : Face R) :
    bdryFace K (halfTransEdge e) (halfTransFace f) = cobdry1 (indEdge e) f := by
  rw [bdryFace_halfTransEdge_apply]; simp

/-- Exact signed intertwining between `cobdry1 (indEdge (halfTransFace f))` and `bdryFace K f`,
evaluated at `halfTransEdge e`. -/
theorem cobdry1_halfTransFace_apply (f : Face R) (e : Edge R) :
    cobdry1 (indEdge (halfTransFace f)) (halfTransEdge e) =
      (orientSign f.normal * orientSign e.dir : K) * bdryFace K f e := by
  have h1 : cobdry1 (indEdge (halfTransFace f)) (halfTransEdge e) =
      bdryFace K (halfTransEdge e) (halfTransFace f) := by
    rw [pairing_cobdry1_eq_pairing_bdryFace, pairing_indEdge]
  have h2 : cobdry1 (indEdge e) f = bdryFace K f e := by
    rw [pairing_cobdry1_eq_pairing_bdryFace, pairing_indEdge]
  rw [h1, bdryFace_halfTransEdge_apply, h2,
    mul_comm (orientSign e.dir : K) (orientSign f.normal : K)]

/-- Exact signed intertwining between `cobdry1 (indEdge (halfTransFace f))` and `bdryFace K f`,
evaluated at an arbitrary face `g`. -/
theorem cobdry1_halfTransFace_eq (f g : Face R) :
    cobdry1 (indEdge (halfTransFace f)) g =
      (orientSign f.normal * orientSign g.normal : K) *
        bdryFace K f (invHalfTransFace g) := by
  simpa using cobdry1_halfTransFace_apply (K := K) f (invHalfTransFace g)

/-- Mod-$2$ intertwining $\delta(t^{1/2} f) = t^{1/2}(\partial f)$ for `cobdry1` and
`bdryFace`. -/
theorem cobdry1_halfTransFace_mod2 [CharP K 2] (f : Face R) (e : Edge R) :
    cobdry1 (indEdge (halfTransFace f)) (halfTransEdge e) = bdryFace K f e := by
  rw [cobdry1_halfTransFace_apply]; simp

/-- Exact signed intertwining between `bdryEdge` of `halfTransFace f` and `cobdry2` of
`indFace f`, evaluated at `halfTransCubeVertex c`. -/
theorem bdryEdge_halfTransFace_apply (f : Face R) (c : Cube R) :
    bdryEdge K (halfTransFace f) (halfTransCubeVertex c) =
      -(orientSign f.normal : K) * cobdry2 (indFace f) c := by
  rcases f with ⟨n, p⟩
  fin_cases n <;>
    simp only [bdryEdge_apply, cobdry2_apply, halfTransFace, halfTransCubeVertex, Face.mk.injEq,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, compBasisDir_zero,
      compBasisDir_one, compBasisDir_two, ← basisDir_sum_eq_one, add_assoc, orientSign_zero,
      orientSign_one, orientSign_two, Int.cast_one, Int.cast_neg, Fin.reduceEq, indFace_apply,
      false_and, true_and, ↓reduceIte, sub_zero, zero_sub, zero_add, add_zero, neg_mul, one_mul,
      neg_neg, neg_sub, one_ne_zero, add_left_inj]
  · simp_rw [vertex_iff_neg (a := p + (basisDir 1 + (basisDir 2 + basisDir 0)))
      (b := c + (basisDir 0 + (basisDir 1 + basisDir 2))) (c := c) (d := p) (by abel),
      vertex_iff_neg (a := p + (basisDir 1 + basisDir 2))
        (b := c + (basisDir 0 + (basisDir 1 + basisDir 2))) (c := c + basisDir 0) (d := p)
        (by abel)]
  · simp_rw [vertex_iff_neg (a := p + (basisDir 0 + (basisDir 2 + basisDir 1)))
      (b := c + (basisDir 0 + (basisDir 1 + basisDir 2))) (c := c) (d := p) (by abel),
      vertex_iff_neg (a := p + (basisDir 0 + basisDir 2))
        (b := c + (basisDir 0 + (basisDir 1 + basisDir 2))) (c := c + basisDir 1) (d := p)
        (by abel)]
    ring
  · simp_rw [vertex_iff_neg (a := p + (basisDir 0 + basisDir 1))
      (b := c + (basisDir 0 + (basisDir 1 + basisDir 2))) (c := c + basisDir 2) (d := p)
      (by abel), eq_comm (a := p)]

/-- Exact signed intertwining between `bdryEdge` of `halfTransFace f` and `cobdry2` of
`indFace f`, evaluated at an arbitrary vertex `v`. -/
theorem bdryEdge_halfTransFace_eq (f : Face R) (v : Vertex R) :
    bdryEdge K (halfTransFace f) v =
      -(orientSign f.normal : K) * cobdry2 (indFace f) (invHalfTransCubeVertex v) := by
  simpa using bdryEdge_halfTransFace_apply (K := K) f (invHalfTransCubeVertex v)

/-- Mod-$2$ intertwining $\partial(t^{1/2} f) = t^{1/2}(\delta f)$ for `bdryEdge` and
`cobdry2`. -/
theorem bdryEdge_halfTransFace_mod2 [CharP K 2] (f : Face R) (c : Cube R) :
    bdryEdge K (halfTransFace f) (halfTransCubeVertex c) = cobdry2 (indFace f) c := by
  rw [bdryEdge_halfTransFace_apply, orientSign_cast_charTwo, neg_mul, one_mul, CharTwo.neg_eq]

end HalfTransIntertwining

end BoundariesAndStokes

end ChainsAndCochains

/-! ### 3. Cup Products, Higher Cup Products, and Leibniz Identities -/

section CupProducts

section PointwiseCups

variable {R : Type u} {K : Type v} [CommRing K]

/-- Higher cup-$3$ product $C^3 \times C^3 \to C^3$ on the 3D cubic lattice. -/
@[nolint defsWithUnderscore]
def cup3_33 (a₃ b₃ : Cochain3 R K) : Cochain3 R K := fun c ↦ a₃ c * b₃ c

theorem cup3_33_def (a₃ b₃ : Cochain3 R K) : cup3_33 a₃ b₃ = fun c ↦ a₃ c * b₃ c := by rfl

@[simp] theorem cup3_33_apply (a₃ b₃ : Cochain3 R K) (c : Cube R) :
    cup3_33 a₃ b₃ c = a₃ c * b₃ c := by rfl

/-- Degree-$2$ higher cup-$2$ product $C^2 \times C^2 \to C^2$ appearing in pointwise Leibniz. -/
@[nolint defsWithUnderscore]
def cup2_22 (a₂ b₂ : Cochain2 R K) : Cochain2 R K := fun f ↦ a₂ f * b₂ f

theorem cup2_22_def (a₂ b₂ : Cochain2 R K) : cup2_22 a₂ b₂ = fun f ↦ a₂ f * b₂ f := by rfl

@[simp] theorem cup2_22_apply (a₂ b₂ : Cochain2 R K) (f : Face R) :
    cup2_22 a₂ b₂ f = a₂ f * b₂ f := by rfl

end PointwiseCups

section Integral3Base

variable {R : Type u} [Fintype R] {K : Type v} [CommRing K]

/-- Total lattice integral of a $3$-cochain over a finite (periodic) cubic lattice. -/
def integral3 (x : Cochain3 R K) : K := ∑ c : Cube R, x c

theorem integral3_def (x : Cochain3 R K) : integral3 x = ∑ c : Cube R, x c := by rfl

theorem integral3_apply (x : Cochain3 R K) : integral3 x = ∑ c : Cube R, x c := by rfl

@[simp] theorem integral3_zero : integral3 (0 : Cochain3 R K) = 0 := by simp [integral3_def]

@[simp] theorem integral3_add (x y : Cochain3 R K) :
    integral3 (x + y) = integral3 x + integral3 y := by simp [integral3_def, Finset.sum_add_distrib]

@[simp] theorem integral3_sub (x y : Cochain3 R K) :
    integral3 (x - y) = integral3 x - integral3 y := by simp [integral3_def, Finset.sum_sub_distrib]

@[simp] theorem integral3_neg (x : Cochain3 R K) : integral3 (-x) = -integral3 x := by
  simp [integral3_def]

end Integral3Base

section Integral3Shift

variable {R : Type u} [AddCommGroup R] [Fintype R] {K : Type v} [CommRing K]

/-- `integral3` is invariant under lattice translations. -/
theorem integral3_shift (x : Cochain3 R K) (v : Vertex R) :
    integral3 (fun c ↦ x (c + v)) = integral3 x := by
  simpa [integral3_def] using (Equiv.sum_comp (Equiv.addRight v) x)

end Integral3Shift

variable {R : Type u} [AddCommGroup R] [One R] {K : Type v} [CommRing K]

/-- Cup product $C^2 \times C^1 \to C^3$ on the 3D cubic lattice. -/
def cup21 (a₂ : Cochain2 R K) (b₁ : Cochain1 R K) : Cochain3 R K :=
  fun c ↦ ∑ d : Fin 3,
    (orientSign d : K) * a₂ ⟨d, c⟩ * b₁ ⟨d, c + fun i ↦ if i = d then 0 else 1⟩

theorem cup21_def (a₂ : Cochain2 R K) (b₁ : Cochain1 R K) :
    cup21 a₂ b₁ = fun c ↦ ∑ d : Fin 3,
      (orientSign d : K) * a₂ ⟨d, c⟩ * b₁ ⟨d, c + fun i ↦ if i = d then 0 else 1⟩ := by rfl

@[simp] theorem cup21_apply (a₂ : Cochain2 R K) (b₁ : Cochain1 R K) (c : Cube R) :
    cup21 a₂ b₁ c = ∑ d : Fin 3,
      (orientSign d : K) * a₂ ⟨d, c⟩ * b₁ ⟨d, c + fun i ↦ if i = d then 0 else 1⟩ := by rfl

/-- Cup product $C^1 \times C^2 \to C^3$ on the 3D cubic lattice. -/
def cup12 (a₁ : Cochain1 R K) (b₂ : Cochain2 R K) : Cochain3 R K :=
  fun c ↦ ∑ d : Fin 3, (orientSign d : K) * a₁ ⟨d, c⟩ * b₂ ⟨d, c + basisDir d⟩

theorem cup12_def (a₁ : Cochain1 R K) (b₂ : Cochain2 R K) :
    cup12 a₁ b₂ = fun c ↦ ∑ d : Fin 3,
      (orientSign d : K) * a₁ ⟨d, c⟩ * b₂ ⟨d, c + basisDir d⟩ := by rfl

@[simp] theorem cup12_apply (a₁ : Cochain1 R K) (b₂ : Cochain2 R K) (c : Cube R) :
    cup12 a₁ b₂ c = ∑ d : Fin 3,
      (orientSign d : K) * a₁ ⟨d, c⟩ * b₂ ⟨d, c + basisDir d⟩ := by rfl

/-- Higher cup-$1$ product $C^2 \times C^2 \to C^3$ on the 3D cubic lattice. -/
@[nolint defsWithUnderscore]
def cup1_22 (a₂ b₂ : Cochain2 R K) : Cochain3 R K :=
  fun c ↦
    a₂ ⟨0, c⟩ * b₂ ⟨1, c + basisDir 1⟩ + a₂ ⟨0, c⟩ * b₂ ⟨2, c⟩ -
      a₂ ⟨1, c⟩ * b₂ ⟨0, c + basisDir 0⟩ + a₂ ⟨1, c + basisDir 1⟩ * b₂ ⟨2, c⟩ -
      a₂ ⟨2, c + basisDir 2⟩ * b₂ ⟨0, c + basisDir 0⟩ -
      a₂ ⟨2, c + basisDir 2⟩ * b₂ ⟨1, c⟩

theorem cup1_22_def (a₂ b₂ : Cochain2 R K) :
    cup1_22 a₂ b₂ = fun c ↦
      a₂ ⟨0, c⟩ * b₂ ⟨1, c + basisDir 1⟩ + a₂ ⟨0, c⟩ * b₂ ⟨2, c⟩ -
        a₂ ⟨1, c⟩ * b₂ ⟨0, c + basisDir 0⟩ + a₂ ⟨1, c + basisDir 1⟩ * b₂ ⟨2, c⟩ -
        a₂ ⟨2, c + basisDir 2⟩ * b₂ ⟨0, c + basisDir 0⟩ -
        a₂ ⟨2, c + basisDir 2⟩ * b₂ ⟨1, c⟩ := by rfl

@[simp] theorem cup1_22_apply (a₂ b₂ : Cochain2 R K) (c : Cube R) :
    cup1_22 a₂ b₂ c =
      a₂ ⟨0, c⟩ * b₂ ⟨1, c + basisDir 1⟩ + a₂ ⟨0, c⟩ * b₂ ⟨2, c⟩ -
        a₂ ⟨1, c⟩ * b₂ ⟨0, c + basisDir 0⟩ + a₂ ⟨1, c + basisDir 1⟩ * b₂ ⟨2, c⟩ -
        a₂ ⟨2, c + basisDir 2⟩ * b₂ ⟨0, c + basisDir 0⟩ -
        a₂ ⟨2, c + basisDir 2⟩ * b₂ ⟨1, c⟩ := by rfl

/-- Higher cup-$1$ product $C^1 \times C^3 \to C^3$ on the 3D cubic lattice. -/
@[nolint defsWithUnderscore]
def cup1_13 (a₁ : Cochain1 R K) (b₃ : Cochain3 R K) : Cochain3 R K :=
  fun c ↦ b₃ c * (a₁ ⟨2, c⟩ + a₁ ⟨1, c + basisDir 2⟩ + a₁ ⟨0, c + basisDir 1 + basisDir 2⟩)

theorem cup1_13_def (a₁ : Cochain1 R K) (b₃ : Cochain3 R K) :
    cup1_13 a₁ b₃ = fun c ↦ b₃ c *
      (a₁ ⟨2, c⟩ + a₁ ⟨1, c + basisDir 2⟩ + a₁ ⟨0, c + basisDir 1 + basisDir 2⟩) := by rfl

@[simp] theorem cup1_13_apply (a₁ : Cochain1 R K) (b₃ : Cochain3 R K) (c : Cube R) :
    cup1_13 a₁ b₃ c = b₃ c *
      (a₁ ⟨2, c⟩ + a₁ ⟨1, c + basisDir 2⟩ + a₁ ⟨0, c + basisDir 1 + basisDir 2⟩) := by rfl

/-- Higher cup-$1$ product $C^3 \times C^1 \to C^3$ on the 3D cubic lattice. -/
@[nolint defsWithUnderscore]
def cup1_31 (a₃ : Cochain3 R K) (b₁ : Cochain1 R K) : Cochain3 R K :=
  fun c ↦ a₃ c * (b₁ ⟨0, c⟩ + b₁ ⟨1, c + basisDir 0⟩ + b₁ ⟨2, c + basisDir 0 + basisDir 1⟩)

theorem cup1_31_def (a₃ : Cochain3 R K) (b₁ : Cochain1 R K) :
    cup1_31 a₃ b₁ = fun c ↦ a₃ c *
      (b₁ ⟨0, c⟩ + b₁ ⟨1, c + basisDir 0⟩ + b₁ ⟨2, c + basisDir 0 + basisDir 1⟩) := by rfl

@[simp] theorem cup1_31_apply (a₃ : Cochain3 R K) (b₁ : Cochain1 R K) (c : Cube R) :
    cup1_31 a₃ b₁ c = a₃ c *
      (b₁ ⟨0, c⟩ + b₁ ⟨1, c + basisDir 0⟩ + b₁ ⟨2, c + basisDir 0 + basisDir 1⟩) := by rfl

/-- Higher cup-$2$ product $C^2 \times C^3 \to C^3$ on the 3D cubic lattice. -/
@[nolint defsWithUnderscore]
def cup2_23 (a₂ : Cochain2 R K) (b₃ : Cochain3 R K) : Cochain3 R K :=
  fun c ↦ b₃ c * (a₂ ⟨0, c⟩ + a₂ ⟨1, c + basisDir 1⟩ + a₂ ⟨2, c⟩)

theorem cup2_23_def (a₂ : Cochain2 R K) (b₃ : Cochain3 R K) :
    cup2_23 a₂ b₃ = fun c ↦ b₃ c * (a₂ ⟨0, c⟩ + a₂ ⟨1, c + basisDir 1⟩ + a₂ ⟨2, c⟩) := by rfl

@[simp] theorem cup2_23_apply (a₂ : Cochain2 R K) (b₃ : Cochain3 R K) (c : Cube R) :
    cup2_23 a₂ b₃ c = b₃ c * (a₂ ⟨0, c⟩ + a₂ ⟨1, c + basisDir 1⟩ + a₂ ⟨2, c⟩) := by rfl

/-- Higher cup-$2$ product $C^3 \times C^2 \to C^3$ on the 3D cubic lattice. -/
@[nolint defsWithUnderscore]
def cup2_32 (a₃ : Cochain3 R K) (b₂ : Cochain2 R K) : Cochain3 R K :=
  fun c ↦ a₃ c * (b₂ ⟨0, c + basisDir 0⟩ + b₂ ⟨1, c⟩ + b₂ ⟨2, c + basisDir 2⟩)

theorem cup2_32_def (a₃ : Cochain3 R K) (b₂ : Cochain2 R K) :
    cup2_32 a₃ b₂ = fun c ↦
      a₃ c * (b₂ ⟨0, c + basisDir 0⟩ + b₂ ⟨1, c⟩ + b₂ ⟨2, c + basisDir 2⟩) := by rfl

@[simp] theorem cup2_32_apply (a₃ : Cochain3 R K) (b₂ : Cochain2 R K) (c : Cube R) :
    cup2_32 a₃ b₂ c =
      a₃ c * (b₂ ⟨0, c + basisDir 0⟩ + b₂ ⟨1, c⟩ + b₂ ⟨2, c + basisDir 2⟩) := by rfl

/-- Degree-$2$ higher cup-$1$ product $C^1 \times C^2 \to C^2$ appearing in pointwise Leibniz. -/
@[nolint defsWithUnderscore]
def cup1_12 (a₁ : Cochain1 R K) (b₂ : Cochain2 R K) : Cochain2 R K :=
  fun f ↦ b₂ f *
    (a₁ ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ +
      a₁ ⟨faceAxis2 f.normal, f.base⟩)

theorem cup1_12_def (a₁ : Cochain1 R K) (b₂ : Cochain2 R K) :
    cup1_12 a₁ b₂ = fun f ↦ b₂ f *
      (a₁ ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ +
        a₁ ⟨faceAxis2 f.normal, f.base⟩) := by rfl

@[simp] theorem cup1_12_apply (a₁ : Cochain1 R K) (b₂ : Cochain2 R K) (f : Face R) :
    cup1_12 a₁ b₂ f = b₂ f *
      (a₁ ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ +
        a₁ ⟨faceAxis2 f.normal, f.base⟩) := by rfl

/-- Degree-$2$ higher cup-$1$ product $C^2 \times C^1 \to C^2$ appearing in pointwise Leibniz. -/
@[nolint defsWithUnderscore]
def cup1_21 (a₂ : Cochain2 R K) (b₁ : Cochain1 R K) : Cochain2 R K :=
  fun f ↦ a₂ f *
    (b₁ ⟨faceAxis1 f.normal, f.base⟩ +
      b₁ ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩)

theorem cup1_21_def (a₂ : Cochain2 R K) (b₁ : Cochain1 R K) :
    cup1_21 a₂ b₁ = fun f ↦ a₂ f *
      (b₁ ⟨faceAxis1 f.normal, f.base⟩ +
        b₁ ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩) := by rfl

@[simp] theorem cup1_21_apply (a₂ : Cochain2 R K) (b₁ : Cochain1 R K) (f : Face R) :
    cup1_21 a₂ b₁ f = a₂ f *
      (b₁ ⟨faceAxis1 f.normal, f.base⟩ +
        b₁ ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩) := by rfl

/-- Pointwise Leibniz identity for `cobdry2 (cup1_12 e f)` on every cube `c`. -/
theorem cobdry2_cup1_12 (e : Cochain1 R K) (f : Cochain2 R K) (c : Cube R) :
    cobdry2 (cup1_12 e f) c =
      -cup1_22 (cobdry1 e) f c + cup1_13 e (cobdry2 f) c - cup12 e f c + cup21 f e c := by
  simp only [cobdry2_apply, cup1_12_apply, cup1_22_apply, cobdry1_apply, cup1_13_apply,
    cup12_apply, cup21_apply, Fin.sum_univ_three, orientSign_zero, orientSign_one,
    orientSign_two, Int.cast_one, Int.cast_neg, faceAxis1_zero, faceAxis2_zero,
    faceAxis1_one, faceAxis2_one, faceAxis1_two, faceAxis2_two, compBasisDir_zero,
    compBasisDir_one, compBasisDir_two, add_assoc]
  simp only [← add_assoc, add_basisDir_1_0, add_basisDir_2_0, add_basisDir_2_1]
  ring

/-- Pointwise Leibniz identity for `cobdry2 (cup1_21 f e)` on every cube `c`. -/
theorem cobdry2_cup1_21 (f : Cochain2 R K) (e : Cochain1 R K) (c : Cube R) :
    cobdry2 (cup1_21 f e) c =
      cup1_31 (cobdry2 f) e c + cup1_22 f (cobdry1 e) c + cup21 f e c - cup12 e f c := by
  simp only [cobdry2_apply, cup1_21_apply, cup1_31_apply, cup1_22_apply, cobdry1_apply,
    cup21_apply, cup12_apply, Fin.sum_univ_three, orientSign_zero, orientSign_one,
    orientSign_two, Int.cast_one, Int.cast_neg, faceAxis1_zero, faceAxis2_zero,
    faceAxis1_one, faceAxis2_one, faceAxis1_two, faceAxis2_two, compBasisDir_zero,
    compBasisDir_one, compBasisDir_two, add_assoc]
  simp only [← add_assoc, add_basisDir_1_0, add_basisDir_2_0]
  ring

/-- Pointwise Leibniz identity for `cobdry2 (cup2_22 f g)` on every cube `c`. -/
theorem cobdry2_cup2_22 (f g : Cochain2 R K) (c : Cube R) :
    cobdry2 (cup2_22 f g) c =
      cup2_32 (cobdry2 f) g c + cup2_23 f (cobdry2 g) c + cup1_22 f g c + cup1_22 g f c := by
  simp only [cobdry2_apply, cup2_22_apply, cup2_32_apply, cup2_23_apply, cup1_22_apply]; ring

/-- Pointwise cup-$3$ Leibniz identity on every cube `c`. -/
theorem cup3_33_cobdry2_right (a₃ : Cochain3 R K) (b₂ : Cochain2 R K) (c : Cube R) :
    cup3_33 a₃ (cobdry2 b₂) c - cup2_32 a₃ b₂ c + cup2_23 b₂ a₃ c = 0 := by
  simp only [cup3_33_apply, cobdry2_apply, cup2_32_apply, cup2_23_apply]; ring

/-- Telescoping sum of `cobdry2 a₂` over any finite box `B : Finset (Cube R)` containing the
support of `a₂` and its `-basisDir d` shifts vanishes identically (valid on `R = ℤ` as well
as periodic lattices). -/
theorem sum_cobdry2_eq_zero_of_support (B : Finset (Cube R)) (a₂ : Cochain2 R K)
    (hB : ∀ (d : Fin 3) (v : Vertex R), a₂ ⟨d, v⟩ ≠ 0 → v ∈ B ∧ v - basisDir d ∈ B) :
    ∑ c ∈ B, cobdry2 a₂ c = 0 := by
  classical
  have hsum : ∑ c ∈ B, cobdry2 a₂ c =
      ∑ d : Fin 3, (orientSign d : K) *
        ((∑ c ∈ B, a₂ ⟨d, c + basisDir d⟩) - ∑ c ∈ B, a₂ ⟨d, c⟩) := by
    simp_rw [cobdry2_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hsum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hdiff : (∑ c ∈ B, a₂ ⟨d, c + basisDir d⟩) = ∑ c ∈ B, a₂ ⟨d, c⟩ := by
    let S : Finset (Cube R) := B ∪ B.image (· + basisDir d)
    have hsub1 : B ⊆ S := Finset.subset_union_left
    have hsub2 : B.image (· + basisDir d) ⊆ S := Finset.subset_union_right
    have h1 : (∑ c ∈ B, a₂ ⟨d, c + basisDir d⟩) = ∑ v ∈ B.image (· + basisDir d), a₂ ⟨d, v⟩ := by
      symm; exact Finset.sum_image fun x _ y _ hxy ↦ add_right_cancel hxy
    rw [h1, Finset.sum_subset hsub2, ← Finset.sum_subset hsub1]
    · intro v _ hvB; by_contra hnz; exact hvB (hB d v hnz).1
    · intro v _ hvim; by_contra hnz; apply hvim
      exact Finset.mem_image.mpr ⟨v - basisDir d, (hB d v hnz).2, sub_add_cancel v (basisDir d)⟩
  rw [hdiff, sub_self, mul_zero]

section Integral3

variable [Fintype R]

/-- Integral of any exact $3$-cochain `cobdry2 a₂` vanishes on a finite periodic lattice. -/
@[simp] theorem integral3_cobdry2 (a₂ : Cochain2 R K) : integral3 (cobdry2 a₂) = 0 := by
  have h : integral3 (cobdry2 a₂) =
      ∑ d : Fin 3, (orientSign d : K) *
        ((∑ c : Cube R, a₂ ⟨d, c + basisDir d⟩) - ∑ c : Cube R, a₂ ⟨d, c⟩) := by
    rw [integral3_def]; simp_rw [cobdry2_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hshift : (∑ c : Cube R, a₂ ⟨d, c + basisDir d⟩) = ∑ c : Cube R, a₂ ⟨d, c⟩ :=
    Equiv.sum_comp (Equiv.addRight (basisDir d)) (fun c : Cube R ↦ a₂ ⟨d, c⟩)
  rw [hshift, sub_self, mul_zero]

/-- Indicator evaluation $\int (\mathbf{1}_f \smile \mathbf{1}_e)$ on a finite cubic lattice. -/
theorem integral3_cup21_ind [DecidableEq R] (f : Face R) (e : Edge R) :
    integral3 (cup21 (indFace f : Cochain2 R K) (indEdge e)) =
      if halfTransFace f = e then (orientSign f.normal : K) else 0 := by
  rw [integral3_def]; simp_rw [cup21_apply]; rw [Finset.sum_comm]
  have hd : ∀ d : Fin 3, d ≠ f.normal →
      (∑ c : Cube R, (orientSign d : K) * indFace f ⟨d, c⟩ * indEdge e ⟨d, c +
        fun i ↦ if i = d then 0 else 1⟩) = 0 := by
    intro d hd; refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : (⟨d, c⟩ : Face R) ≠ f := fun h ↦ hd (congrArg Face.normal h)
    simp [hne]
  rw [Finset.sum_eq_single f.normal (fun d _ hd' ↦ hd d hd') (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hc : ∀ c : Cube R, c ≠ f.base →
      (orientSign f.normal : K) * indFace f ⟨f.normal, c⟩ *
        indEdge e ⟨f.normal, c + fun i ↦ if i = f.normal then 0 else 1⟩ = 0 := by
    intro c hc; have hne : (⟨f.normal, c⟩ : Face R) ≠ f := fun h ↦ hc (congrArg Face.base h)
    simp [hne]
  rw [Finset.sum_eq_single f.base (fun c _ hc' ↦ hc c hc') (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hf : (⟨f.normal, f.base⟩ : Face R) = f := rfl
  have he : (⟨f.normal, f.base + fun i ↦ if i = f.normal then 0 else 1⟩ : Edge R) =
      halfTransFace f := rfl
  rw [hf, he, indFace_apply, indEdge_apply]; split_ifs <;> simp

/-- Indicator evaluation $\int (\mathbf{1}_e \smile \mathbf{1}_f)$ on a finite cubic lattice. -/
theorem integral3_cup12_ind [DecidableEq R] (e : Edge R) (f : Face R) :
    integral3 (cup12 (indEdge e : Cochain1 R K) (indFace f)) =
      if halfTransEdge e = f then (orientSign e.dir : K) else 0 := by
  rw [integral3_def]; simp_rw [cup12_apply]; rw [Finset.sum_comm]
  have hd : ∀ d : Fin 3, d ≠ e.dir →
      (∑ c : Cube R, (orientSign d : K) * indEdge e ⟨d, c⟩ * indFace f ⟨d, c + basisDir d⟩) =
        0 := by
    intro d hd; refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : (⟨d, c⟩ : Edge R) ≠ e := fun h ↦ hd (congrArg Edge.dir h)
    simp [hne]
  rw [Finset.sum_eq_single e.dir (fun d _ hd' ↦ hd d hd') (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hc : ∀ c : Cube R, c ≠ e.base →
      (orientSign e.dir : K) * indEdge e ⟨e.dir, c⟩ * indFace f ⟨e.dir, c + basisDir e.dir⟩ =
        0 := by
    intro c hc; have hne : (⟨e.dir, c⟩ : Edge R) ≠ e := fun h ↦ hc (congrArg Edge.base h)
    simp [hne]
  rw [Finset.sum_eq_single e.base (fun c _ hc' ↦ hc c hc') (fun h ↦ absurd (Finset.mem_univ _) h)]
  have he : (⟨e.dir, e.base⟩ : Edge R) = e := rfl
  have hf : (⟨e.dir, e.base + basisDir e.dir⟩ : Face R) = halfTransEdge e := rfl
  rw [he, hf, indEdge_apply, indFace_apply]; split_ifs <;> simp

/-- Integrated higher cup-$1$ Leibniz identity:
$\int (\delta e \smile_1 f) - \int (e \smile_1 \delta f) + \int (e \smile f) - \int (f \smile e)$
$= 0$. -/
theorem integral3_cup1_22_cobdry1_left (e : Cochain1 R K) (f : Cochain2 R K) :
    integral3 (cup1_22 (cobdry1 e) f) - integral3 (cup1_13 e (cobdry2 f)) +
        integral3 (cup12 e f) - integral3 (cup21 f e) = 0 := by
  have hpt :
      cup1_22 (cobdry1 e) f - cup1_13 e (cobdry2 f) + cup12 e f - cup21 f e =
        -cobdry2 (cup1_12 e f) := by
    funext c; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, cobdry2_cup1_12]; ring
  have hint := congrArg integral3 hpt
  rw [integral3_neg, integral3_cobdry2, neg_zero] at hint
  simpa only [integral3_add, integral3_sub] using hint

/-- Integrated higher cup-$1$ Leibniz identity (reversed degree pairing):
$\int (\delta f \smile_1 e) + \int (f \smile_1 \delta e) + \int (f \smile e) - \int (e \smile f)$
$= 0$. -/
theorem integral3_cup1_31_cobdry2_left (f : Cochain2 R K) (e : Cochain1 R K) :
    integral3 (cup1_31 (cobdry2 f) e) + integral3 (cup1_22 f (cobdry1 e)) +
        integral3 (cup21 f e) - integral3 (cup12 e f) = 0 := by
  have hpt :
      cup1_31 (cobdry2 f) e + cup1_22 f (cobdry1 e) + cup21 f e - cup12 e f =
        cobdry2 (cup1_21 f e) := by
    funext c; exact (cobdry2_cup1_21 f e c).symm
  have hint := congrArg integral3 hpt
  rw [integral3_cobdry2] at hint
  simpa only [integral3_add, integral3_sub] using hint

/-- Mod-$2$ integrated higher cup-$1$ Leibniz identity over any ring of characteristic `2`. -/
theorem integral3_cup1_22_cobdry1_mod2 [CharP K 2] (e : Cochain1 R K) (f : Cochain2 R K) :
    integral3 (cup1_22 (cobdry1 e) f) + integral3 (cup1_13 e (cobdry2 f)) +
        integral3 (cup12 e f) + integral3 (cup21 f e) = 0 := by
  have h := integral3_cup1_22_cobdry1_left e f
  simp only [sub_eq_add_neg, CharTwo.neg_eq] at h; exact h

/-- Integrated higher cup-$1$ identity specialized to two $1$-cochains `f = cobdry1 e'`. -/
theorem integral3_cup1_22_cobdry1_cobdry1 (e e' : Cochain1 R K) :
    integral3 (cup1_22 (cobdry1 e) (cobdry1 e')) +
        integral3 (cup12 e (cobdry1 e')) - integral3 (cup21 (cobdry1 e') e) = 0 := by
  have h := integral3_cup1_22_cobdry1_left e (cobdry1 e')
  have h0 : cup1_13 e (cobdry2 (cobdry1 e')) = 0 := by funext c; simp
  rw [h0, integral3_zero, sub_zero] at h; exact h

/-- Mod-$2$ integrated higher cup-$1$ identity specialized to `f = cobdry1 e'`. -/
theorem integral3_cup1_22_cobdry1_cobdry1_mod2 [CharP K 2] (e e' : Cochain1 R K) :
    integral3 (cup1_22 (cobdry1 e) (cobdry1 e')) =
      integral3 (cup12 e (cobdry1 e')) + integral3 (cup21 (cobdry1 e') e) := by
  have h := integral3_cup1_22_cobdry1_cobdry1 e e'
  simp only [sub_eq_add_neg, CharTwo.neg_eq] at h
  rw [← CharTwo.neg_eq (integral3 (cup12 e (cobdry1 e')) + integral3 (cup21 (cobdry1 e') e)),
    eq_neg_iff_add_eq_zero, ← add_assoc]
  exact h

/-- Integrated higher cup-$2$ Leibniz identity for two $2$-cochains:
$\int (\delta f \smile_2 g) + \int (f \smile_2 \delta g) +
 \int (f \smile_1 g) + \int (g \smile_1 f) = 0$. -/
theorem integral3_cup2_32_cobdry2_left (f g : Cochain2 R K) :
    integral3 (cup2_32 (cobdry2 f) g) + integral3 (cup2_23 f (cobdry2 g)) +
        integral3 (cup1_22 f g) + integral3 (cup1_22 g f) = 0 := by
  have hpt :
      cup2_32 (cobdry2 f) g + cup2_23 f (cobdry2 g) + cup1_22 f g + cup1_22 g f =
        cobdry2 (cup2_22 f g) := by
    funext c; exact (cobdry2_cup2_22 f g c).symm
  have hint := congrArg integral3 hpt
  rw [integral3_cobdry2] at hint
  simpa only [integral3_add] using hint

/-- Integrated higher cup-$3$ Leibniz identity:
$\int (a_3 \smile_3 \delta b_2) - \int (a_3 \smile_2 b_2) + \int (b_2 \smile_2 a_3) = 0$. -/
theorem integral3_cup3_33_cobdry2_right (a₃ : Cochain3 R K) (b₂ : Cochain2 R K) :
    integral3 (cup3_33 a₃ (cobdry2 b₂)) - integral3 (cup2_32 a₃ b₂) +
        integral3 (cup2_23 b₂ a₃) = 0 := by
  have hpt : cup3_33 a₃ (cobdry2 b₂) - cup2_32 a₃ b₂ + cup2_23 b₂ a₃ = 0 := by
    funext c; exact cup3_33_cobdry2_right a₃ b₂ c
  have hint := congrArg integral3 hpt
  simpa only [integral3_add, integral3_sub, integral3_zero] using hint

end Integral3

end CupProducts

section Witnesses

/-- Non-vacuity witness on the periodic 3-torus `(ZMod 4)^3` over `ℤ` for `cup21` and `cup12`
indicator pairings along axis `1` (where `orientSign 1 = -1`). -/
theorem witness_torus_zmod4_cup_ind :
    let f : Face (ZMod 4) := ⟨1, 0⟩
    integral3 (cup21 (indFace f : Cochain2 (ZMod 4) ℤ) (indEdge (halfTransFace f))) = -1 ∧
      integral3 (cup12 (indEdge (halfTransFace f) : Cochain1 (ZMod 4) ℤ)
        (indFace (halfTransEdge (halfTransFace f)))) = -1 := by
  constructor
  · rw [integral3_cup21_ind]; simp
  · rw [integral3_cup12_ind]; simp

/-- Non-vacuity witness on `(ZMod 2)^3` over `ZMod 2` illustrating the mod-$2$ Leibniz and
half-translation intertwining identities simultaneously. -/
theorem witness_torus_zmod2_leibniz :
    let v : Vertex (ZMod 2) := 0
    let e : Edge (ZMod 2) := ⟨0, 0⟩
    bdryCube (ZMod 2) (halfTransVertexCube v) (halfTransEdge e) = cobdry0 (indVertex v) e ∧
      integral3 (cup1_22 (cobdry1 (indEdge e : Cochain1 (ZMod 2) (ZMod 2)))
        (indFace ⟨0, 0⟩)) +
        integral3 (cup1_13 (indEdge e : Cochain1 (ZMod 2) (ZMod 2))
          (cobdry2 (indFace ⟨0, 0⟩))) +
        integral3 (cup12 (indEdge e : Cochain1 (ZMod 2) (ZMod 2)) (indFace ⟨0, 0⟩)) +
        integral3 (cup21 (indFace ⟨0, 0⟩ : Cochain2 (ZMod 2) (ZMod 2)) (indEdge e)) = 0 :=
  ⟨bdryCube_halfTransVertex_mod2 0 ⟨0, 0⟩,
    integral3_cup1_22_cobdry1_mod2 (indEdge ⟨0, 0⟩) (indFace ⟨0, 0⟩)⟩

end Witnesses

end AlgebraicTopology.CubicLattice
