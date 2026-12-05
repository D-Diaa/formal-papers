module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Whitney Forms, Simplicial Cochains, Barycentric Face Vectors, and Discrete de Rham Complexes

Reusable finite-element infrastructure for simplicial Whitney forms and discrete de Rham
complexes in three dimensions, built directly on `Mathlib`'s cross product (`⨯₃`), dot product
(`⬝ᵥ`), alternating maps, matrix linear maps, and interval integrals:

1. **3D simplicial face vectors and barycentric subdivision**: `SimplicialFaceVector3`,
   `eulerChar_barycentricSubdivision`, `cubicalFiveTetFaceVector`, `cubicalFiveTetBoundaryFaces`,
   and `eulerChar_cubicalFiveTet`.
2. **Discrete simplicial cochains and ordered incidence**: `Cochain`, `cochainInner`, orthonormal
   `charCochain`, and ordered incidence `edgeVertexIncidence`, `faceEdgeIncidence`,
   `tetFaceIncidence` satisfying `∂² = 0`.
3. **Whitney 1- and 2-form vector fields, curl expansion, and 3D Hodge star**: `whitneyEdgeField`,
   `whitneyFaceField`, `whitneyEdgeCurl`, `sum_whitneyEdgeField_eq_grad`,
   `whitneyEdgeCurl_eq_sum_whitneyFaceField`, `linearIndependent_of_biorthogonal`, and
   `hodgeStar3LinearEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] ((Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ)`.
4. **Discrete de Rham complex and rank–nullity obstruction**: `discreteDivFreeSubmodule`,
   `discreteKerDivSubmodule`, `discreteDivFreeSubmodule_le_ker`,
   `finrank_discreteDivFreeSubmodule_add_range_le`,
   `finrank_discreteDivFreeSubmodule_lt_card_edges`, and the explicit reference tetrahedron
   complex (`refTetD0`, `refTetD1`, `refTetD2`) with `finrank = 3 < 6`.
5. **Continuous $L^2(\Delta^2)$ and $L^2(\Delta^3)$ non-orthogonality**: exact iterated interval
   integrals proving nonzero off-diagonal Gram entries `1 / 6`, `1 / 24`, and `2 / 15`.

## Main declarations

* `FiniteElement.SimplicialFaceVector3`, `FiniteElement.SimplicialFaceVector3.eulerChar`,
  `FiniteElement.SimplicialFaceVector3.barycentricSubdivision`,
  `FiniteElement.eulerChar_barycentricSubdivision`, `FiniteElement.cubicalFiveTetFaceVector`,
  `FiniteElement.cubicalFiveTetBoundaryFaces`, `FiniteElement.eulerChar_cubicalFiveTet`,
  `FiniteElement.refTetFaceVector`.
* `FiniteElement.Cochain`, `FiniteElement.cochainInner`, `FiniteElement.charCochain`,
  `FiniteElement.cochainInner_charCochain`, `FiniteElement.linearIndependent_charCochain`,
  `FiniteElement.edgeVertexIncidence`, `FiniteElement.faceEdgeIncidence`,
  `FiniteElement.tetFaceIncidence`,
  `FiniteElement.sum_edgeVertexIncidence_mul_faceEdgeIncidence_eq_zero`,
  `FiniteElement.sum_faceEdgeIncidence_mul_tetFaceIncidence_eq_zero`.
* `FiniteElement.whitneyEdgeField`, `FiniteElement.whitneyFaceField`,
  `FiniteElement.whitneyEdgeCurl`, `FiniteElement.sum_whitneyEdgeField_eq_grad`,
  `FiniteElement.whitneyEdgeCurl_eq_sum_whitneyFaceField`,
  `FiniteElement.whitneyEdgeCurl_eq_sum_whitneyFaceField_tet`,
  `FiniteElement.linearIndependent_of_biorthogonal`, `FiniteElement.hodgeStar3LinearEquiv`.
* `FiniteElement.discreteDivFreeSubmodule`, `FiniteElement.discreteKerDivSubmodule`,
  `FiniteElement.discreteDivFreeSubmodule_le_ker`,
  `FiniteElement.finrank_discreteDivFreeSubmodule_add_range_le`,
  `FiniteElement.finrank_discreteDivFreeSubmodule_lt_card_edges`,
  `FiniteElement.refTetD0`, `FiniteElement.refTetD1`, `FiniteElement.refTetD2`,
  `FiniteElement.finrank_discreteDivFreeSubmodule_refTetD1`.
* `FiniteElement.refTriBaryCoord`, `FiniteElement.refTriBaryGrad`,
  `FiniteElement.refTetBaryCoord`, `FiniteElement.refTetBaryGrad`,
  `FiniteElement.l2InnerRefTri`, `FiniteElement.l2InnerRefTet`,
  `FiniteElement.l2InnerRefTri_whitneyEdge_01_02`,
  `FiniteElement.l2InnerRefTet_whitneyEdge_01_02`,
  `FiniteElement.l2InnerRefTet_whitneyFace_012_013`.
-/

@[expose] public section

namespace FiniteElement

open scoped Matrix

/-! ### 1. 3D Simplicial Face Vectors, Barycentric Subdivision, and Cubical 5-Tet Grids -/

section SimplicialFaceVectors

/-- Combinatorial $f$-vector `(V, E, F, T)` of a finite 3-dimensional simplicial complex. -/
@[ext]
structure SimplicialFaceVector3 where
  /-- Number of 0-simplices (vertices). -/
  numVertices : ℕ
  /-- Number of 1-simplices (edges). -/
  numEdges : ℕ
  /-- Number of 2-simplices (triangular faces). -/
  numFaces : ℕ
  /-- Number of 3-simplices (tetrahedra). -/
  numTets : ℕ
  deriving DecidableEq, Repr

/-- The Euler characteristic `χ = V - E + F - T` of a 3D simplicial face vector. -/
def SimplicialFaceVector3.eulerChar (f : SimplicialFaceVector3) : ℤ :=
  (f.numVertices : ℤ) - f.numEdges + f.numFaces - f.numTets

theorem SimplicialFaceVector3.eulerChar_def (f : SimplicialFaceVector3) :
    f.eulerChar = (f.numVertices : ℤ) - f.numEdges + f.numFaces - f.numTets := rfl

@[simp, grind =] theorem SimplicialFaceVector3.eulerChar_mk (v e fa t : ℕ) :
    (SimplicialFaceVector3.mk v e fa t).eulerChar = (v : ℤ) - e + fa - t := rfl

/-- Face vector of the first barycentric subdivision of a 3D simplicial complex:
`V' = V + E + F + T`, `E' = 2E + 6F + 14T`, `F' = 6F + 36T`, `T' = 24T`. -/
def SimplicialFaceVector3.barycentricSubdivision (f : SimplicialFaceVector3) :
    SimplicialFaceVector3 where
  numVertices := f.numVertices + f.numEdges + f.numFaces + f.numTets
  numEdges := 2 * f.numEdges + 6 * f.numFaces + 14 * f.numTets
  numFaces := 6 * f.numFaces + 36 * f.numTets
  numTets := 24 * f.numTets

theorem SimplicialFaceVector3.barycentricSubdivision_def (f : SimplicialFaceVector3) :
    f.barycentricSubdivision =
      ⟨f.numVertices + f.numEdges + f.numFaces + f.numTets,
        2 * f.numEdges + 6 * f.numFaces + 14 * f.numTets,
        6 * f.numFaces + 36 * f.numTets, 24 * f.numTets⟩ := rfl

@[simp, grind =] theorem SimplicialFaceVector3.barycentricSubdivision_numVertices
    (f : SimplicialFaceVector3) :
    f.barycentricSubdivision.numVertices = f.numVertices + f.numEdges + f.numFaces + f.numTets :=
  rfl

@[simp, grind =] theorem SimplicialFaceVector3.barycentricSubdivision_numEdges
    (f : SimplicialFaceVector3) :
    f.barycentricSubdivision.numEdges = 2 * f.numEdges + 6 * f.numFaces + 14 * f.numTets := rfl

@[simp, grind =] theorem SimplicialFaceVector3.barycentricSubdivision_numFaces
    (f : SimplicialFaceVector3) :
    f.barycentricSubdivision.numFaces = 6 * f.numFaces + 36 * f.numTets := rfl

@[simp, grind =] theorem SimplicialFaceVector3.barycentricSubdivision_numTets
    (f : SimplicialFaceVector3) :
    f.barycentricSubdivision.numTets = 24 * f.numTets := rfl

/-- First barycentric subdivision preserves the Euler characteristic of any 3D face vector. -/
theorem eulerChar_barycentricSubdivision (f : SimplicialFaceVector3) :
    f.barycentricSubdivision.eulerChar = f.eulerChar := by
  simp only [SimplicialFaceVector3.eulerChar_def,
    SimplicialFaceVector3.barycentricSubdivision_numVertices,
    SimplicialFaceVector3.barycentricSubdivision_numEdges,
    SimplicialFaceVector3.barycentricSubdivision_numFaces,
    SimplicialFaceVector3.barycentricSubdivision_numTets]
  push_cast; ring

/-- The 3D simplicial face vector of an `nx × ny × nz` regular cubical grid in which each unit cell
is subdivided into five tetrahedra with alternating face diagonals across adjacent cubes. -/
def cubicalFiveTetFaceVector (nx ny nz : ℕ) : SimplicialFaceVector3 where
  numVertices := (nx + 1) * (ny + 1) * (nz + 1)
  numEdges :=
    nx * (ny + 1) * (nz + 1) + (nx + 1) * ny * (nz + 1) + (nx + 1) * (ny + 1) * nz +
      (nx * ny * (nz + 1) + nx * (ny + 1) * nz + (nx + 1) * ny * nz)
  numFaces :=
    2 * (nx * ny * (nz + 1) + nx * (ny + 1) * nz + (nx + 1) * ny * nz) + 4 * nx * ny * nz
  numTets := 5 * nx * ny * nz

theorem cubicalFiveTetFaceVector_def (nx ny nz : ℕ) :
    cubicalFiveTetFaceVector nx ny nz =
      ⟨(nx + 1) * (ny + 1) * (nz + 1),
        nx * (ny + 1) * (nz + 1) + (nx + 1) * ny * (nz + 1) + (nx + 1) * (ny + 1) * nz +
          (nx * ny * (nz + 1) + nx * (ny + 1) * nz + (nx + 1) * ny * nz),
        2 * (nx * ny * (nz + 1) + nx * (ny + 1) * nz + (nx + 1) * ny * nz) + 4 * nx * ny * nz,
        5 * nx * ny * nz⟩ := rfl

@[simp, grind =] theorem cubicalFiveTetFaceVector_numVertices (nx ny nz : ℕ) :
    (cubicalFiveTetFaceVector nx ny nz).numVertices = (nx + 1) * (ny + 1) * (nz + 1) := rfl

@[simp, grind =] theorem cubicalFiveTetFaceVector_numEdges (nx ny nz : ℕ) :
    (cubicalFiveTetFaceVector nx ny nz).numEdges =
      nx * (ny + 1) * (nz + 1) + (nx + 1) * ny * (nz + 1) + (nx + 1) * (ny + 1) * nz +
        (nx * ny * (nz + 1) + nx * (ny + 1) * nz + (nx + 1) * ny * nz) := rfl

@[simp, grind =] theorem cubicalFiveTetFaceVector_numFaces (nx ny nz : ℕ) :
    (cubicalFiveTetFaceVector nx ny nz).numFaces =
      2 * (nx * ny * (nz + 1) + nx * (ny + 1) * nz + (nx + 1) * ny * nz) +
        4 * nx * ny * nz := rfl

@[simp, grind =] theorem cubicalFiveTetFaceVector_numTets (nx ny nz : ℕ) :
    (cubicalFiveTetFaceVector nx ny nz).numTets = 5 * nx * ny * nz := rfl

/-- Number of boundary triangular faces of an `nx × ny × nz` five-tetrahedra cubical mesh. -/
def cubicalFiveTetBoundaryFaces (nx ny nz : ℕ) : ℕ := 4 * (nx * ny + nx * nz + ny * nz)

theorem cubicalFiveTetBoundaryFaces_def (nx ny nz : ℕ) :
    cubicalFiveTetBoundaryFaces nx ny nz = 4 * (nx * ny + nx * nz + ny * nz) := rfl

/-- Under first barycentric subdivision, each 2D boundary triangle splits into 6 subtriangles. -/
def barycentricBoundaryFaces (numBoundaryFaces : ℕ) : ℕ := 6 * numBoundaryFaces

theorem barycentricBoundaryFaces_def (n : ℕ) : barycentricBoundaryFaces n = 6 * n := rfl

/-- Every `nx × ny × nz` five-tetrahedra cubical grid is combinatorially contractible (`χ = 1`). -/
theorem eulerChar_cubicalFiveTet (nx ny nz : ℕ) :
    (cubicalFiveTetFaceVector nx ny nz).eulerChar = 1 := by
  simp only [SimplicialFaceVector3.eulerChar_def, cubicalFiveTetFaceVector_numVertices,
    cubicalFiveTetFaceVector_numEdges, cubicalFiveTetFaceVector_numFaces,
    cubicalFiveTetFaceVector_numTets]
  push_cast; ring

/-- The face vector of a single 3-simplex (tetrahedron): 4 vertices, 6 edges, 4 faces, 1 tet. -/
def refTetFaceVector : SimplicialFaceVector3 := ⟨4, 6, 4, 1⟩

theorem refTetFaceVector_def : refTetFaceVector = ⟨4, 6, 4, 1⟩ := rfl

/-- A single tetrahedron has Euler characteristic `1`. -/
theorem eulerChar_refTetFaceVector : refTetFaceVector.eulerChar = 1 := by decide

/-- First barycentric subdivision of a single tetrahedron has face vector `(15, 50, 60, 24)`. -/
theorem barycentricSubdivision_refTetFaceVector :
    refTetFaceVector.barycentricSubdivision = ⟨15, 50, 60, 24⟩ := by decide

/-- The boundary of a single tetrahedron (`(4, 6, 4, 0)`) is a 2-sphere with `χ = 2 ≠ 1`. -/
theorem exists_simplicialFaceVector3_eulerChar_ne_one :
    ∃ f : SimplicialFaceVector3, f.eulerChar ≠ 1 := ⟨⟨4, 6, 4, 0⟩, by decide⟩

end SimplicialFaceVectors

/-! ### 2. Discrete Cochains, Characteristic Basis, and Ordered Simplicial Incidence -/

section DiscreteCochains

/-- The space of real-valued discrete cochains on an oriented simplex index type `α`. -/
abbrev Cochain (α : Type*) := α → ℝ

/-- The canonical discrete Euclidean inner product `∑ a, c a * d a` on `Cochain α`. -/
def cochainInner {α : Type*} [Fintype α] (c d : Cochain α) : ℝ :=
  ∑ a : α, c a * d a

theorem cochainInner_def {α : Type*} [Fintype α] (c d : Cochain α) :
    cochainInner c d = ∑ a : α, c a * d a := rfl

theorem cochainInner_comm {α : Type*} [Fintype α] (c d : Cochain α) :
    cochainInner c d = cochainInner d c := by simp only [cochainInner_def, mul_comm]

theorem cochainInner_nonneg {α : Type*} [Fintype α] (c : Cochain α) :
    0 ≤ cochainInner c c := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (c a)

/-- The characteristic cochain `a*` evaluating to `1` on simplex `a` and `0` elsewhere. -/
def charCochain {α : Type*} [DecidableEq α] (a : α) : Cochain α :=
  fun b ↦ if b = a then 1 else 0

theorem charCochain_def {α : Type*} [DecidableEq α] (a : α) :
    charCochain a = fun b ↦ if b = a then 1 else 0 := rfl

@[simp, grind =] theorem charCochain_apply {α : Type*} [DecidableEq α] (a b : α) :
    charCochain a b = if b = a then 1 else 0 := rfl

theorem charCochain_self {α : Type*} [DecidableEq α] (a : α) :
    charCochain a a = 1 := by simp

theorem charCochain_of_ne {α : Type*} [DecidableEq α] {a b : α} (h : b ≠ a) :
    charCochain a b = 0 := by simp [h]

/-- Characteristic cochains are orthonormal with respect to `cochainInner`. -/
@[simp]
theorem cochainInner_charCochain {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    cochainInner (charCochain a) (charCochain b) = if a = b then 1 else 0 := by
  rw [cochainInner_def]
  by_cases hab : a = b
  · subst hab; simp [charCochain_apply]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa]

/-- Every cochain expands uniquely as a linear combination of characteristic cochains. -/
theorem cochain_eq_sum_charCochain {α : Type*} [Fintype α] [DecidableEq α] (c : Cochain α) :
    c = ∑ a : α, c a • charCochain a := by
  funext b; simp [Finset.sum_apply, charCochain_apply]

/-- Characteristic cochains on any index type `α` are linearly independent over `ℝ`. -/
theorem linearIndependent_charCochain {α : Type*} [DecidableEq α] :
    LinearIndependent ℝ (charCochain (α := α)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hval := congr_fun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, charCochain_apply, Pi.zero_apply] at hval
  simpa [hi] using hval

end DiscreteCochains

section OrderedIncidence

variable {V : Type*} [DecidableEq V]

/-- Oriented vertex-edge incidence `b_{p, e}` for `e = (v₀, v₁)`: `+1` if `p = v₁`, `-1` if
`p = v₀` (with `v₀ ≠ v₁`), and `0` otherwise. -/
def edgeVertexIncidence (p : V) (e : V × V) : ℤ :=
  if p = e.2 then 1 else if p = e.1 then -1 else 0

theorem edgeVertexIncidence_def (p : V) (e : V × V) :
    edgeVertexIncidence p e = if p = e.2 then 1 else if p = e.1 then -1 else 0 := rfl

/-- Oriented edge-face incidence `b_{e, f}` for `f = (v₀, v₁, v₂)`: `+1` on `(v₁, v₂)` and
`(v₀, v₁)`, `-1` on `(v₀, v₂)`, and `0` otherwise. -/
def faceEdgeIncidence (e : V × V) (f : V × V × V) : ℤ :=
  if e = (f.2.1, f.2.2) then 1 else if e = (f.1, f.2.2) then -1
  else if e = (f.1, f.2.1) then 1 else 0

theorem faceEdgeIncidence_def (e : V × V) (f : V × V × V) :
    faceEdgeIncidence e f =
      if e = (f.2.1, f.2.2) then 1 else if e = (f.1, f.2.2) then -1
      else if e = (f.1, f.2.1) then 1 else 0 := rfl

/-- Oriented face-tetrahedron incidence `b_{f, t}` for `t = (v₀, v₁, v₂, v₃)`: alternating signs
`+1, -1, +1, -1` on the four omitted-vertex boundary faces. -/
def tetFaceIncidence (f : V × V × V) (t : V × V × V × V) : ℤ :=
  if f = (t.2.1, t.2.2.1, t.2.2.2) then 1 else if f = (t.1, t.2.2.1, t.2.2.2) then -1
  else if f = (t.1, t.2.1, t.2.2.2) then 1 else if f = (t.1, t.2.1, t.2.2.1) then -1 else 0

theorem tetFaceIncidence_def (f : V × V × V) (t : V × V × V × V) :
    tetFaceIncidence f t =
      if f = (t.2.1, t.2.2.1, t.2.2.2) then 1 else if f = (t.1, t.2.2.1, t.2.2.2) then -1
      else if f = (t.1, t.2.1, t.2.2.2) then 1 else if f = (t.1, t.2.1, t.2.2.1) then -1
      else 0 := rfl

end OrderedIncidence

section OrderedIncidenceBoundary

/-- Exact boundary-squared-zero identity `∂₁ ∘ ∂₂ = 0` on any strictly ordered triangle
`f = (v₀, v₁, v₂)` with `v₀ < v₁ < v₂`. -/
theorem sum_edgeVertexIncidence_mul_faceEdgeIncidence_eq_zero {W : Type*} [LinearOrder W]
    (p : W) (f : W × W × W) (h01 : f.1 < f.2.1) (h12 : f.2.1 < f.2.2) :
    edgeVertexIncidence p (f.2.1, f.2.2) * faceEdgeIncidence (f.2.1, f.2.2) f +
      edgeVertexIncidence p (f.1, f.2.2) * faceEdgeIncidence (f.1, f.2.2) f +
      edgeVertexIncidence p (f.1, f.2.1) * faceEdgeIncidence (f.1, f.2.1) f = 0 := by
  rcases f with ⟨v0, v1, v2⟩
  dsimp only at h01 h12 ⊢
  have h01' : v0 ≠ v1 := ne_of_lt h01
  have h12' : v1 ≠ v2 := ne_of_lt h12
  have h02' : v0 ≠ v2 := ne_of_lt (lt_trans h01 h12)
  simp only [edgeVertexIncidence_def, faceEdgeIncidence_def, Prod.mk.injEq, h01', h12',
    and_self, and_false, false_and, ↓reduceIte]
  by_cases hp2 : p = v2
  · subst hp2; simp [h12'.symm, h02'.symm]
  · by_cases hp1 : p = v1
    · subst hp1; simp [h12', h01'.symm]
    · by_cases hp0 : p = v0
      · subst hp0; simp [h02', h01']
      · simp [hp2, hp1, hp0]

/-- Exact boundary-squared-zero identity `∂₂ ∘ ∂₃ = 0` on any strictly ordered tetrahedron
`t = (v₀, v₁, v₂, v₃)` with `v₀ < v₁ < v₂ < v₃`. -/
theorem sum_faceEdgeIncidence_mul_tetFaceIncidence_eq_zero {W : Type*} [LinearOrder W]
    (e : W × W) (t : W × W × W × W)
    (h01 : t.1 < t.2.1) (h12 : t.2.1 < t.2.2.1) (h23 : t.2.2.1 < t.2.2.2) :
    faceEdgeIncidence e (t.2.1, t.2.2.1, t.2.2.2) *
        tetFaceIncidence (t.2.1, t.2.2.1, t.2.2.2) t +
      faceEdgeIncidence e (t.1, t.2.2.1, t.2.2.2) *
        tetFaceIncidence (t.1, t.2.2.1, t.2.2.2) t +
      faceEdgeIncidence e (t.1, t.2.1, t.2.2.2) *
        tetFaceIncidence (t.1, t.2.1, t.2.2.2) t +
      faceEdgeIncidence e (t.1, t.2.1, t.2.2.1) *
        tetFaceIncidence (t.1, t.2.1, t.2.2.1) t = 0 := by
  rcases t with ⟨v0, v1, v2, v3⟩
  dsimp only at h01 h12 h23 ⊢
  have n01 : v0 ≠ v1 := ne_of_lt h01
  have n12 : v1 ≠ v2 := ne_of_lt h12
  have n23 : v2 ≠ v3 := ne_of_lt h23
  have n02 : v0 ≠ v2 := ne_of_lt (lt_trans h01 h12)
  have n13 : v1 ≠ v3 := ne_of_lt (lt_trans h12 h23)
  simp only [faceEdgeIncidence_def, tetFaceIncidence_def, Prod.mk.injEq, n01, n12, n23,
    and_self, and_false, false_and, ↓reduceIte]
  by_cases h23e : e = (v2, v3)
  · subst h23e; simp [n12.symm, n02.symm, n23.symm, n13.symm]
  by_cases h13e : e = (v1, v3)
  · subst h13e; simp [n12, n01.symm, n23.symm, n13.symm]
  by_cases h12e : e = (v1, v2)
  · subst h12e; simp [n12, n01.symm, n23]
  by_cases h03e : e = (v0, v3)
  · subst h03e; simp [n01, n02, n23.symm, n13.symm]
  by_cases h02e : e = (v0, v2)
  · subst h02e; simp [n01, n02, n12.symm, n23]
  by_cases h01e : e = (v0, v1)
  · subst h01e; simp [n01, n02, n12, n13]
  simp only [h23e, h13e, h12e, h03e, h02e, h01e, ↓reduceIte, mul_one, mul_neg, neg_zero, add_zero]

end OrderedIncidenceBoundary

/-! ### 3. Whitney Edge and Face Vector Fields, Curl Identity, and 3D Hodge Star -/

section WhitneyFields

variable {V X : Type*}

/-- The Whitney 1-form metric-dual edge vector field
`W_{p, q}(x) = λ_p(x) ∇λ_q(x) - λ_q(x) ∇λ_p(x)`. -/
def whitneyEdgeField (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q : V) (x : X) :
    Fin 3 → ℝ :=
  coord p x • grad q x - coord q x • grad p x

theorem whitneyEdgeField_def (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q : V) (x : X) :
    whitneyEdgeField coord grad p q x = coord p x • grad q x - coord q x • grad p x := rfl

@[simp] theorem whitneyEdgeField_self (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p : V)
    (x : X) : whitneyEdgeField coord grad p p x = 0 := by simp [whitneyEdgeField_def]

theorem whitneyEdgeField_swap (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q : V) (x : X) :
    whitneyEdgeField coord grad q p x = -whitneyEdgeField coord grad p q x := by
  simp [whitneyEdgeField_def, neg_sub]

/-- The Whitney 2-form Hodge-star metric-dual face vector field
`W_{p, q, r}(x) = 2 (λ_p (∇λ_q × ∇λ_r) + λ_q (∇λ_r × ∇λ_p) + λ_r (∇λ_p × ∇λ_q))`. -/
def whitneyFaceField (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q r : V) (x : X) :
    Fin 3 → ℝ :=
  (2 : ℝ) • (coord p x • (grad q x ⨯₃ grad r x) + coord q x • (grad r x ⨯₃ grad p x) +
    coord r x • (grad p x ⨯₃ grad q x))

theorem whitneyFaceField_def (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q r : V)
    (x : X) :
    whitneyFaceField coord grad p q r x =
      (2 : ℝ) • (coord p x • (grad q x ⨯₃ grad r x) + coord q x • (grad r x ⨯₃ grad p x) +
        coord r x • (grad p x ⨯₃ grad q x)) := rfl

theorem whitneyFaceField_cyclic (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q r : V)
    (x : X) :
    whitneyFaceField coord grad q r p x = whitneyFaceField coord grad p q r x := by
  simp only [whitneyFaceField_def]; congr 1; abel

theorem whitneyFaceField_swap_left (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q r : V)
    (x : X) :
    whitneyFaceField coord grad q p r x = -whitneyFaceField coord grad p q r x := by
  simp only [whitneyFaceField_def, ← smul_neg]
  congr 1
  have h1 : grad p x ⨯₃ grad r x = -(grad r x ⨯₃ grad p x) := by rw [cross_anticomm]
  have h2 : grad r x ⨯₃ grad q x = -(grad q x ⨯₃ grad r x) := by rw [cross_anticomm]
  have h3 : grad q x ⨯₃ grad p x = -(grad p x ⨯₃ grad q x) := by rw [cross_anticomm]
  rw [h1, h2, h3]; simp only [smul_neg]; abel

theorem whitneyFaceField_swap_right (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ)) (p q r : V)
    (x : X) :
    whitneyFaceField coord grad p r q x = -whitneyFaceField coord grad p q r x := by
  rw [← whitneyFaceField_cyclic, whitneyFaceField_swap_left, whitneyFaceField_cyclic,
    whitneyFaceField_cyclic]

/-- The piecewise constant curl `U_{p, q}(x) = curl W_{p, q}(x) = 2 (∇λ_p(x) × ∇λ_q(x))`. -/
def whitneyEdgeCurl (grad : V → X → (Fin 3 → ℝ)) (p q : V) (x : X) : Fin 3 → ℝ :=
  (2 : ℝ) • (grad p x ⨯₃ grad q x)

theorem whitneyEdgeCurl_def (grad : V → X → (Fin 3 → ℝ)) (p q : V) (x : X) :
    whitneyEdgeCurl grad p q x = (2 : ℝ) • (grad p x ⨯₃ grad q x) := rfl

@[simp] theorem whitneyEdgeCurl_self (grad : V → X → (Fin 3 → ℝ)) (p : V) (x : X) :
    whitneyEdgeCurl grad p p x = 0 := by simp [whitneyEdgeCurl_def]

theorem whitneyEdgeCurl_swap (grad : V → X → (Fin 3 → ℝ)) (p q : V) (x : X) :
    whitneyEdgeCurl grad q p x = -whitneyEdgeCurl grad p q x := by
  simp [whitneyEdgeCurl_def, ← smul_neg, cross_anticomm]

/-- **Gradient reproduction identity**: on any finite vertex set `s` forming a partition of unity
with zero gradient sum, the sum of Whitney edge fields incident to `p` reproduces `grad p x`. -/
theorem sum_whitneyEdgeField_eq_grad (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ))
    (s : Finset V) (p : V) (x : X)
    (hsum : ∑ q ∈ s, coord q x = 1) (hgrad : ∑ q ∈ s, grad q x = 0) :
    ∑ q ∈ s, whitneyEdgeField coord grad q p x = grad p x := by
  simp only [whitneyEdgeField_def, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    hsum, hgrad, one_smul, smul_zero, sub_zero]

/-- **Simplicial curl expansion identity**: on any finite simplex vertex set `s` containing
distinct vertices `p ≠ q` with partition-of-unity sum `1` and zero gradient sum, the curl
`U_{p, q}` equals the sum of the Whitney face fields `W_{p, q, r}` over `r ∈ s \ {p, q}`. -/
theorem whitneyEdgeCurl_eq_sum_whitneyFaceField [DecidableEq V]
    (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ))
    (s : Finset V) {p q : V} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) (x : X)
    (hsum : ∑ v ∈ s, coord v x = 1) (hgrad : ∑ v ∈ s, grad v x = 0) :
    whitneyEdgeCurl grad p q x =
      ∑ r ∈ (s.erase p).erase q, whitneyFaceField coord grad p q r x := by
  have hq_erase : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hcoord_rem : ∑ r ∈ (s.erase p).erase q, coord r x = 1 - coord p x - coord q x := by
    have h1 := Finset.add_sum_erase (s.erase p) (fun r ↦ coord r x) hq_erase
    have h2 := Finset.add_sum_erase s (fun r ↦ coord r x) hp
    linarith
  have hgrad_rem : ∑ r ∈ (s.erase p).erase q, grad r x = -(grad p x + grad q x) := by
    have h1 := Finset.add_sum_erase (s.erase p) (fun r ↦ grad r x) hq_erase
    have h2 := Finset.add_sum_erase s (fun r ↦ grad r x) hp
    exact eq_neg_of_add_eq_zero_right (by rw [add_assoc, h1, h2, hgrad])
  have hcross1 : grad q x ⨯₃ (-(grad p x + grad q x)) = grad p x ⨯₃ grad q x := by
    rw [map_neg, map_add, cross_self, add_zero, cross_anticomm]
  have hcross2 : (-(grad p x + grad q x)) ⨯₃ grad p x = grad p x ⨯₃ grad q x := by
    rw [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, cross_self, zero_add,
      cross_anticomm]
  simp only [whitneyFaceField_def, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hterm1 : ∑ r ∈ (s.erase p).erase q, (grad q x ⨯₃ grad r x) = grad p x ⨯₃ grad q x := by
    rw [← map_sum, hgrad_rem, hcross1]
  have hterm2 : ∑ r ∈ (s.erase p).erase q, (grad r x ⨯₃ grad p x) = grad p x ⨯₃ grad q x := by
    have hsum_left : ∑ r ∈ (s.erase p).erase q, (grad r x ⨯₃ grad p x) =
        (∑ r ∈ (s.erase p).erase q, grad r x) ⨯₃ grad p x := by rw [map_sum, LinearMap.sum_apply]
    rw [hsum_left, hgrad_rem, hcross2]
  have hterm3 : ∑ r ∈ (s.erase p).erase q, coord r x • (grad p x ⨯₃ grad q x) =
      (1 - coord p x - coord q x) • (grad p x ⨯₃ grad q x) := by rw [← Finset.sum_smul, hcoord_rem]
  rw [hterm1, hterm2, hterm3, ← add_smul, ← add_smul]
  have hcoeff : coord p x + coord q x + (1 - coord p x - coord q x) = 1 := by ring
  rw [hcoeff, one_smul, whitneyEdgeCurl_def]

/-- **Tetrahedral curl expansion identity**: on any 3-simplex `(v0, v1, v2, v3)` whose barycentric
coordinates sum to `1` and gradients sum to `0`, `U_{v0, v1} = W_{v0, v1, v2} + W_{v0, v1, v3}`. -/
theorem whitneyEdgeCurl_eq_sum_whitneyFaceField_tet
    (coord : V → X → ℝ) (grad : V → X → (Fin 3 → ℝ))
    (v0 v1 v2 v3 : V) (x : X)
    (hsum : coord v0 x + coord v1 x + coord v2 x + coord v3 x = 1)
    (hgrad : grad v0 x + grad v1 x + grad v2 x + grad v3 x = 0) :
    whitneyEdgeCurl grad v0 v1 x =
      whitneyFaceField coord grad v0 v1 v2 x + whitneyFaceField coord grad v0 v1 v3 x := by
  have hcoord_rem : coord v2 x + coord v3 x = 1 - coord v0 x - coord v1 x := by linarith
  have hgrad_rem : grad v2 x + grad v3 x = -(grad v0 x + grad v1 x) :=
    eq_neg_of_add_eq_zero_right (by rw [← add_assoc, hgrad])
  have hcross1 : grad v1 x ⨯₃ (grad v2 x + grad v3 x) = grad v0 x ⨯₃ grad v1 x := by
    rw [hgrad_rem, map_neg, map_add, cross_self, add_zero, cross_anticomm]
  have hcross2 : (grad v2 x + grad v3 x) ⨯₃ grad v0 x = grad v0 x ⨯₃ grad v1 x := by
    rw [hgrad_rem, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, cross_self, zero_add,
      cross_anticomm]
  rw [whitneyFaceField_def, whitneyFaceField_def, ← smul_add, whitneyEdgeCurl_def]
  congr 1
  have hcomb :
      (coord v0 x • (grad v1 x ⨯₃ grad v2 x) + coord v1 x • (grad v2 x ⨯₃ grad v0 x) +
          coord v2 x • (grad v0 x ⨯₃ grad v1 x)) +
        (coord v0 x • (grad v1 x ⨯₃ grad v3 x) + coord v1 x • (grad v3 x ⨯₃ grad v0 x) +
          coord v3 x • (grad v0 x ⨯₃ grad v1 x)) =
      coord v0 x • (grad v1 x ⨯₃ (grad v2 x + grad v3 x)) +
        coord v1 x • ((grad v2 x + grad v3 x) ⨯₃ grad v0 x) +
        (coord v2 x + coord v3 x) • (grad v0 x ⨯₃ grad v1 x) := by
    rw [map_add, map_add, LinearMap.add_apply, smul_add, smul_add, add_smul]; abel
  rw [hcomb, hcross1, hcross2, hcoord_rem, ← add_smul, ← add_smul]
  have hcoeff : coord v0 x + coord v1 x + (1 - coord v0 x - coord v1 x) = 1 := by ring
  rw [hcoeff, one_smul]

end WhitneyFields

section BiorthogonalAndHodgeStar

/-- **Biorthogonal linear independence**: any family `φ : ι → E` in a real vector space admitting
linear functionals `L : ι → E →ₗ[ℝ] ℝ` with `L j (φ i) = δ_{ij}` is linearly independent over `ℝ`.
This applies directly to Whitney edge forms (via edge periods) and face forms (via face fluxes). -/
theorem linearIndependent_of_biorthogonal {ι E : Type*} [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E]
    (φ : ι → E) (L : ι → E →ₗ[ℝ] ℝ)
    (hdual : ∀ i j, L j (φ i) = if i = j then 1 else 0) :
    LinearIndependent ℝ φ := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h0 : L i (∑ j ∈ s, c j • φ j) = 0 := by rw [hc, map_zero]
  rw [map_sum] at h0
  simp only [map_smul, smul_eq_mul, hdual] at h0
  simpa [hi] using h0

/-- Forward map of the 3D Euclidean Hodge star isomorphism identifying a vector `v ∈ ℝ³` with the
alternating 2-form `(u, w) ↦ v ⬝ᵥ (u ⨯₃ w)` on `ℝ³`. -/
def hodgeStar3ToAlt (v : Fin 3 → ℝ) : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun u := v ⬝ᵥ (u 0 ⨯₃ u 1)
  map_update_add' u i x y := by
    fin_cases i <;> simp [Function.update, map_add, dotProduct_add]
  map_update_smul' u i c x := by
    fin_cases i <;> simp [Function.update, map_smul, dotProduct_smul]
  map_eq_zero_of_eq' u i j huv hij := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have h01 : u 0 = u 1 := huv
      change v ⬝ᵥ (u 0 ⨯₃ u 1) = 0; rw [h01, cross_self, dotProduct_zero]
    · have h10 : u 1 = u 0 := huv
      change v ⬝ᵥ (u 0 ⨯₃ u 1) = 0; rw [h10, cross_self, dotProduct_zero]
    · exact (hij rfl).elim

theorem hodgeStar3ToAlt_def (v : Fin 3 → ℝ) (u : Fin 2 → Fin 3 → ℝ) :
    hodgeStar3ToAlt v u = v ⬝ᵥ (u 0 ⨯₃ u 1) := rfl

@[simp, grind =] theorem hodgeStar3ToAlt_apply (v : Fin 3 → ℝ) (u : Fin 2 → Fin 3 → ℝ) :
    hodgeStar3ToAlt v u = v ⬝ᵥ (u 0 ⨯₃ u 1) := rfl

/-- Inverse map of the 3D Euclidean Hodge star isomorphism recovering the metric-dual vector
`ω ↦ ![ω ![e₁, e₂], ω ![e₂, e₀], ω ![e₀, e₁]]` from an alternating 2-form `ω` on `ℝ³`. -/
def hodgeStar3FromAlt (ω : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) : Fin 3 → ℝ :=
  ![ω ![Pi.single 1 1, Pi.single 2 1],
    ω ![Pi.single 2 1, Pi.single 0 1],
    ω ![Pi.single 0 1, Pi.single 1 1]]

theorem hodgeStar3FromAlt_def (ω : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    hodgeStar3FromAlt ω =
      ![ω ![Pi.single 1 1, Pi.single 2 1],
        ω ![Pi.single 2 1, Pi.single 0 1],
        ω ![Pi.single 0 1, Pi.single 1 1]] := rfl

private lemma alt2_fin3_expand (ω : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) (a b : Fin 3 → ℝ) :
    ω ![a, b] =
      (a 1 * b 2 - a 2 * b 1) * ω ![Pi.single 1 1, Pi.single 2 1] +
      (a 2 * b 0 - a 0 * b 2) * ω ![Pi.single 2 1, Pi.single 0 1] +
      (a 0 * b 1 - a 1 * b 0) * ω ![Pi.single 0 1, Pi.single 1 1] := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 + a 2 • Pi.single 2 1 := by
    ext k; fin_cases k <;> simp
  have hb : b = b 0 • Pi.single 0 1 + b 1 • Pi.single 1 1 + b 2 • Pi.single 2 1 := by
    ext k; fin_cases k <;> simp
  have hupd0 : ∀ u v w : Fin 3 → ℝ, Function.update ![u, w] 0 v = ![v, w] := fun _ _ _ ↦ by
    ext k; fin_cases k <;> rfl
  have hupd1 : ∀ u v w : Fin 3 → ℝ, Function.update ![u, v] 1 w = ![u, w] := fun _ _ _ ↦ by
    ext k; fin_cases k <;> rfl
  have hadd_l : ∀ x y z : Fin 3 → ℝ, ω ![x + y, z] = ω ![x, z] + ω ![y, z] := fun x y z ↦ by
    simpa [hupd0] using ω.map_update_add ![x, z] 0 x y
  have hadd_r : ∀ x y z : Fin 3 → ℝ, ω ![x, y + z] = ω ![x, y] + ω ![x, z] := fun x y z ↦ by
    simpa [hupd1] using ω.map_update_add ![x, y] 1 y z
  have hsmul_l : ∀ (c : ℝ) (x y : Fin 3 → ℝ), ω ![c • x, y] = c * ω ![x, y] := fun c x y ↦ by
    simpa [hupd0, smul_eq_mul] using ω.map_update_smul ![x, y] 0 c x
  have hsmul_r : ∀ (c : ℝ) (x y : Fin 3 → ℝ), ω ![x, c • y] = c * ω ![x, y] := fun c x y ↦ by
    simpa [hupd1, smul_eq_mul] using ω.map_update_smul ![x, y] 1 c y
  have hself : ∀ x : Fin 3 → ℝ, ω ![x, x] = 0 := fun x ↦
    ω.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  have hswap : ∀ x y : Fin 3 → ℝ, ω ![y, x] = -ω ![x, y] := fun x y ↦ by
    have h0 := hself (x + y)
    rw [hadd_l, hadd_r, hadd_r, hself x, hself y, zero_add, add_zero] at h0; linarith
  conv_lhs => rw [ha, hb]
  simp only [hadd_l, hadd_r, hsmul_l, hsmul_r, hself, mul_zero, add_zero, zero_add]
  rw [hswap (Pi.single 1 1) (Pi.single 2 1), hswap (Pi.single 2 1) (Pi.single 0 1),
    hswap (Pi.single 0 1) (Pi.single 1 1)]
  ring

/-- The 3D Euclidean Hodge star linear equivalence
`(Fin 3 → ℝ) ≃ₗ[ℝ] ((Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ)` sending `v` to `(u, w) ↦ v ⬝ᵥ (u ⨯₃ w)`. -/
def hodgeStar3LinearEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] ((Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) where
  toFun := hodgeStar3ToAlt
  invFun := hodgeStar3FromAlt
  map_add' v₁ v₂ := by ext u; simp [hodgeStar3ToAlt_apply, add_dotProduct]
  map_smul' c v := by ext u; simp [hodgeStar3ToAlt_apply, smul_dotProduct]
  left_inv v := by
    ext i
    fin_cases i <;>
      simp [hodgeStar3FromAlt_def, hodgeStar3ToAlt_apply, cross_apply, Matrix.vecHead,
        Matrix.vecTail]
  right_inv ω := by
    ext u
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    conv_rhs => rw [hu]
    rw [hodgeStar3ToAlt_apply, hodgeStar3FromAlt_def, cross_apply, Matrix.vec3_dotProduct,
      alt2_fin3_expand ω (u 0) (u 1)]
    dsimp only [Matrix.cons_val]; ring

theorem hodgeStar3LinearEquiv_def (v : Fin 3 → ℝ) :
    hodgeStar3LinearEquiv v = hodgeStar3ToAlt v := rfl

@[simp, grind =] theorem hodgeStar3LinearEquiv_apply (v : Fin 3 → ℝ) (u : Fin 2 → Fin 3 → ℝ) :
    hodgeStar3LinearEquiv v u = v ⬝ᵥ (u 0 ⨯₃ u 1) := rfl

@[simp, grind =] theorem hodgeStar3LinearEquiv_symm_apply (ω : (Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    hodgeStar3LinearEquiv.symm ω = hodgeStar3FromAlt ω := rfl

end BiorthogonalAndHodgeStar

/-! ### 4. Discrete de Rham Complex, `Div_0(K)`, and Rank–Nullity Dimension Bound -/

section DiscreteDeRham

/-- The discrete curl-image subspace `Div_0(K) = im(D₁)` of face 2-cochains. -/
def discreteDivFreeSubmodule {E F : Type*} [Fintype E] (D1 : Matrix F E ℝ) :
    Submodule ℝ (F → ℝ) :=
  LinearMap.range D1.mulVecLin

theorem discreteDivFreeSubmodule_def {E F : Type*} [Fintype E] (D1 : Matrix F E ℝ) :
    discreteDivFreeSubmodule D1 = LinearMap.range D1.mulVecLin := rfl

@[simp, grind =] theorem mem_discreteDivFreeSubmodule_iff {E F : Type*} [Fintype E]
    (D1 : Matrix F E ℝ) (y : F → ℝ) :
    y ∈ discreteDivFreeSubmodule D1 ↔ ∃ x : E → ℝ, D1.mulVec x = y := Iff.rfl

/-- The discrete divergence-kernel subspace `ker(D₂)` of face 2-cochains. -/
def discreteKerDivSubmodule {F T : Type*} [Fintype F] (D2 : Matrix T F ℝ) :
    Submodule ℝ (F → ℝ) :=
  LinearMap.ker D2.mulVecLin

theorem discreteKerDivSubmodule_def {F T : Type*} [Fintype F] (D2 : Matrix T F ℝ) :
    discreteKerDivSubmodule D2 = LinearMap.ker D2.mulVecLin := rfl

@[simp, grind =] theorem mem_discreteKerDivSubmodule_iff {F T : Type*} [Fintype F]
    (D2 : Matrix T F ℝ) (y : F → ℝ) :
    y ∈ discreteKerDivSubmodule D2 ↔ D2.mulVec y = 0 := Iff.rfl

/-- Whenever `D₂ * D₁ = 0` (`div ∘ curl = 0`), every discrete curl lies in `ker(D₂)`. -/
theorem discreteDivFreeSubmodule_le_ker {E F T : Type*} [Fintype E] [Fintype F]
    {D1 : Matrix F E ℝ} {D2 : Matrix T F ℝ} (hcomplex : D2 * D1 = 0) :
    discreteDivFreeSubmodule D1 ≤ discreteKerDivSubmodule D2 := by
  intro y ⟨x, hx⟩
  rw [← hx, mem_discreteKerDivSubmodule_iff]
  change D2.mulVec (D1.mulVec x) = 0
  rw [Matrix.mulVec_mulVec, hcomplex, Matrix.zero_mulVec]

/-- Whenever `D₁ * D₀ = 0` (`curl ∘ grad = 0`), every discrete gradient lies in `ker(D₁)`. -/
theorem range_mulVecLin_le_ker_of_mul_eq_zero {V E F : Type*} [Fintype V] [Fintype E]
    {D0 : Matrix E V ℝ} {D1 : Matrix F E ℝ} (hcomplex : D1 * D0 = 0) :
    LinearMap.range D0.mulVecLin ≤ LinearMap.ker D1.mulVecLin := by
  intro y ⟨x, hx⟩
  rw [← hx]
  change D1.mulVec (D0.mulVec x) = 0
  rw [Matrix.mulVec_mulVec, hcomplex, Matrix.zero_mulVec]

/-- **Rank–nullity syzygy bound for `Div_0(K)`**: if `D₁ * D₀ = 0`, then
`dim Div_0(K) + dim im(D₀) ≤ |E|`. -/
theorem finrank_discreteDivFreeSubmodule_add_range_le {V E F : Type*} [Fintype V] [Fintype E]
    {D0 : Matrix E V ℝ} {D1 : Matrix F E ℝ} (hcomplex : D1 * D0 = 0) :
    Module.finrank ℝ (discreteDivFreeSubmodule D1) +
      Module.finrank ℝ (LinearMap.range D0.mulVecLin) ≤ Fintype.card E := by
  have hker : Module.finrank ℝ (LinearMap.range D0.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker D1.mulVecLin) :=
    Submodule.finrank_mono (range_mulVecLin_le_ker_of_mul_eq_zero hcomplex)
  have hrn : Module.finrank ℝ (LinearMap.range D1.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker D1.mulVecLin) = Fintype.card E := by
    rw [LinearMap.finrank_range_add_finrank_ker D1.mulVecLin, Module.finrank_fintype_fun_eq_card]
  rw [discreteDivFreeSubmodule_def]; omega

/-- **Strict dimension drop of `Div_0(K)`**: whenever `D₁ * D₀ = 0` and `D₀ ≠ 0`,
`dim Div_0(K) < |E|`. -/
theorem finrank_discreteDivFreeSubmodule_lt_card_edges {V E F : Type*} [Finite V] [Fintype E]
    {D0 : Matrix E V ℝ} {D1 : Matrix F E ℝ} (hcomplex : D1 * D0 = 0) (hD0 : D0 ≠ 0) :
    Module.finrank ℝ (discreteDivFreeSubmodule D1) < Fintype.card E := by
  have : Fintype V := Fintype.ofFinite V
  have hrange_ne : LinearMap.range D0.mulVecLin ≠ ⊥ := by
    intro hbot
    apply hD0
    ext i j
    classical
    have hmem : D0.mulVec (Pi.single j (1 : ℝ)) ∈ LinearMap.range D0.mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single] using congr_fun hmem i
  have hpos : 0 < Module.finrank ℝ (LinearMap.range D0.mulVecLin) := by
    rw [Module.finrank_pos_iff_of_free]
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne with ⟨y, hy, hne⟩
    exact ⟨⟨⟨y, hy⟩, 0, Subtype.coe_ne_coe.mp hne⟩⟩
  have hbound := finrank_discreteDivFreeSubmodule_add_range_le hcomplex
  omega

/-- Edge-vertex coboundary matrix `D₀ : ℝ⁴ → ℝ⁶` of the reference tetrahedron `Δ³` with edges
`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def refTetD0 : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun e v ↦ match e.val, v.val with
    | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 0 => -1 | 2, 3 => 1
    | 3, 1 => -1 | 3, 2 => 1 | 4, 1 => -1 | 4, 3 => 1 | 5, 2 => -1 | 5, 3 => 1 | _, _ => 0

theorem refTetD0_def : refTetD0 = Matrix.of fun (e : Fin 6) (v : Fin 4) ↦ match e.val, v.val with
    | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 0 => -1 | 2, 3 => 1
    | 3, 1 => -1 | 3, 2 => 1 | 4, 1 => -1 | 4, 3 => 1 | 5, 2 => -1 | 5, 3 => 1 | _, _ => 0 := rfl

/-- Face-edge coboundary matrix `D₁ : ℝ⁶ → ℝ⁴` of the reference tetrahedron `Δ³` with faces
`(1,2,3), (0,2,3), (0,1,3), (0,1,2)`. -/
def refTetD1 : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun f e ↦ match f.val, e.val with
    | 0, 3 => 1 | 0, 4 => -1 | 0, 5 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 5 => 1
    | 2, 0 => 1 | 2, 2 => -1 | 2, 4 => 1 | 3, 0 => 1 | 3, 1 => -1 | 3, 3 => 1 | _, _ => 0

theorem refTetD1_def : refTetD1 = Matrix.of fun (f : Fin 4) (e : Fin 6) ↦ match f.val, e.val with
    | 0, 3 => 1 | 0, 4 => -1 | 0, 5 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 5 => 1
    | 2, 0 => 1 | 2, 2 => -1 | 2, 4 => 1 | 3, 0 => 1 | 3, 1 => -1 | 3, 3 => 1 | _, _ => 0 := rfl

/-- Tetrahedron-face coboundary matrix `D₂ : ℝ⁴ → ℝ¹` of the reference tetrahedron `Δ³`. -/
def refTetD2 : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ f ↦ match f.val with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | _ => 0

theorem refTetD2_def : refTetD2 = Matrix.of fun (_ : Fin 1) (f : Fin 4) ↦
    match f.val with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | _ => 0 := rfl

/-- Exactness of `curl ∘ grad = 0` on the reference tetrahedron: `refTetD1 * refTetD0 = 0`. -/
theorem refTetD1_mul_refTetD0 : refTetD1 * refTetD0 = 0 := by
  ext f v; fin_cases f <;> fin_cases v <;>
    simp [Matrix.mul_apply, refTetD1_def, refTetD0_def, Fin.sum_univ_six]

/-- Exactness of `div ∘ curl = 0` on the reference tetrahedron: `refTetD2 * refTetD1 = 0`. -/
theorem refTetD2_mul_refTetD1 : refTetD2 * refTetD1 = 0 := by
  ext t e; fin_cases t; fin_cases e <;>
    simp [Matrix.mul_apply, refTetD2_def, refTetD1_def, Fin.sum_univ_four]

/-- On the reference tetrahedron `Δ³`, `Div_0(Δ³) = ker(refTetD2)`. -/
theorem discreteDivFreeSubmodule_refTetD1_eq_ker :
    discreteDivFreeSubmodule refTetD1 = discreteKerDivSubmodule refTetD2 := by
  apply le_antisymm (discreteDivFreeSubmodule_le_ker refTetD2_mul_refTetD1)
  intro y hy
  rw [mem_discreteKerDivSubmodule_iff] at hy
  have hsum : y 0 - y 1 + y 2 - y 3 = 0 := by
    have h0 := congr_fun hy 0
    simp only [Matrix.mulVec, dotProduct, refTetD2_def, Matrix.of_apply, Fin.sum_univ_four,
      Pi.zero_apply] at h0
    norm_num at h0; linarith
  refine ⟨![y 2, y 1, 0, y 3 - y 2 + y 1, 0, 0], ?_⟩
  ext f; fin_cases f <;> simp [Matrix.mulVec, dotProduct, refTetD1_def, Fin.sum_univ_six] <;>
    linarith

/-- On the reference tetrahedron `Δ³`, `dim Div_0(Δ³) = 3`. -/
theorem finrank_discreteDivFreeSubmodule_refTetD1 :
    Module.finrank ℝ (discreteDivFreeSubmodule refTetD1) = 3 := by
  rw [discreteDivFreeSubmodule_refTetD1_eq_ker, discreteKerDivSubmodule_def]
  have hsurj : LinearMap.range refTetD2.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨![y 0, 0, 0, 0], ?_⟩
    ext t; fin_cases t; simp [Matrix.mulVec, dotProduct, refTetD2_def, Fin.sum_univ_four]
  have hrn := LinearMap.finrank_range_add_finrank_ker refTetD2.mulVecLin
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hrn
  simp only [Fintype.card_fin] at hrn; omega

/-- Concrete counterexample showing `dim Div_0(K) < |E|` on the reference tetrahedron (`3 < 6`). -/
theorem finrank_discreteDivFreeSubmodule_refTetD1_lt :
    Module.finrank ℝ (discreteDivFreeSubmodule refTetD1) < Fintype.card (Fin 6) := by
  rw [finrank_discreteDivFreeSubmodule_refTetD1]; decide

end DiscreteDeRham

/-! ### 5. Continuous $L^2(\Delta^2)$ and $L^2(\Delta^3)$ Non-Orthogonality of Whitney Forms -/

section ContinuousL2NonOrthogonality

/-- Standard barycentric coordinates on the reference triangle `Δ² ⊂ ℝ²`. -/
def refTriBaryCoord (i : Fin 3) (p : ℝ × ℝ) : ℝ :=
  match i with | 0 => 1 - p.1 - p.2 | 1 => p.1 | 2 => p.2

theorem refTriBaryCoord_def (i : Fin 3) (p : ℝ × ℝ) :
    refTriBaryCoord i p = match i with | 0 => 1 - p.1 - p.2 | 1 => p.1 | 2 => p.2 := rfl

/-- Constant barycentric gradients of `refTriBaryCoord` embedded in `ℝ³`. -/
def refTriBaryGrad (i : Fin 3) (_p : ℝ × ℝ) : Fin 3 → ℝ :=
  match i with | 0 => ![-1, -1, 0] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0]

theorem refTriBaryGrad_def (i : Fin 3) (p : ℝ × ℝ) :
    refTriBaryGrad i p =
      match i with | 0 => ![-1, -1, 0] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] := rfl

/-- Partition of unity for `refTriBaryCoord`. -/
theorem sum_refTriBaryCoord (p : ℝ × ℝ) : ∑ i : Fin 3, refTriBaryCoord i p = 1 := by
  simp only [Fin.sum_univ_three, refTriBaryCoord_def]; ring

/-- Zero gradient sum for `refTriBaryGrad`. -/
theorem sum_refTriBaryGrad (p : ℝ × ℝ) : ∑ i : Fin 3, refTriBaryGrad i p = 0 := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, refTriBaryGrad_def]

/-- Standard barycentric coordinates on the reference tetrahedron `Δ³ ⊂ ℝ³`. -/
def refTetBaryCoord (i : Fin 4) (p : ℝ × ℝ × ℝ) : ℝ :=
  match i with | 0 => 1 - p.1 - p.2.1 - p.2.2 | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2

theorem refTetBaryCoord_def (i : Fin 4) (p : ℝ × ℝ × ℝ) :
    refTetBaryCoord i p =
      match i with | 0 => 1 - p.1 - p.2.1 - p.2.2 | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2 := rfl

/-- Constant barycentric gradients of `refTetBaryCoord` in `ℝ³`. -/
def refTetBaryGrad (i : Fin 4) (_p : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  match i with | 0 => ![-1, -1, -1] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![0, 0, 1]

theorem refTetBaryGrad_def (i : Fin 4) (p : ℝ × ℝ × ℝ) :
    refTetBaryGrad i p =
      match i with
      | 0 => ![-1, -1, -1] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![0, 0, 1] := rfl

/-- Partition of unity for `refTetBaryCoord`. -/
theorem sum_refTetBaryCoord (p : ℝ × ℝ × ℝ) : ∑ i : Fin 4, refTetBaryCoord i p = 1 := by
  simp only [Fin.sum_univ_four, refTetBaryCoord_def]; ring

/-- Zero gradient sum for `refTetBaryGrad`. -/
theorem sum_refTetBaryGrad (p : ℝ × ℝ × ℝ) : ∑ i : Fin 4, refTetBaryGrad i p = 0 := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_four, refTetBaryGrad_def]

/-- Exact continuous $L^2(\Delta^2)$ inner product via iterated interval integration. -/
noncomputable def l2InnerRefTri (u v : (ℝ × ℝ) → (Fin 3 → ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), u (x, y) ⬝ᵥ v (x, y)

theorem l2InnerRefTri_def (u v : (ℝ × ℝ) → (Fin 3 → ℝ)) :
    l2InnerRefTri u v =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), u (x, y) ⬝ᵥ v (x, y) := rfl

/-- Exact continuous $L^2(\Delta^3)$ inner product via iterated interval integration. -/
noncomputable def l2InnerRefTet (u v : (ℝ × ℝ × ℝ) → (Fin 3 → ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y),
    u (x, y, z) ⬝ᵥ v (x, y, z)

theorem l2InnerRefTet_def (u v : (ℝ × ℝ × ℝ) → (Fin 3 → ℝ)) :
    l2InnerRefTet u v =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y),
        u (x, y, z) ⬝ᵥ v (x, y, z) := rfl

private lemma intervalIntegral_poly2 (a b c u : ℝ) :
    ∫ t in (0 : ℝ)..u, (a + b * t + c * t ^ 2) = a * u + b * u ^ 2 / 2 + c * u ^ 3 / 3 := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ a) MeasureTheory.volume 0 u := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t : ℝ ↦ b * t) MeasureTheory.volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have h3 : IntervalIntegrable (fun t : ℝ ↦ c * t ^ 2) MeasureTheory.volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]; norm_num; ring

private lemma intervalIntegral_poly3 (a b c d u : ℝ) :
    ∫ t in (0 : ℝ)..u, (a + b * t + c * t ^ 2 + d * t ^ 3) =
      a * u + b * u ^ 2 / 2 + c * u ^ 3 / 3 + d * u ^ 4 / 4 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 u)
      (Continuous.intervalIntegrable (by fun_prop) 0 u), intervalIntegral_poly2,
    intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

private lemma intervalIntegral_poly4 (a b c d e u : ℝ) :
    ∫ t in (0 : ℝ)..u, (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) =
      a * u + b * u ^ 2 / 2 + c * u ^ 3 / 3 + d * u ^ 4 / 4 + e * u ^ 5 / 5 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 u)
      (Continuous.intervalIntegrable (by fun_prop) 0 u), intervalIntegral_poly3,
    intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

/-- **Continuous $L^2(\Delta^2)$ non-orthogonality of Whitney 1-forms**: on the reference triangle
`Δ²`, the adjacent edge forms `W_{01}` and `W_{02}` have exact inner product `1 / 6 ≠ 0`. -/
theorem l2InnerRefTri_whitneyEdge_01_02 :
    l2InnerRefTri (whitneyEdgeField refTriBaryCoord refTriBaryGrad 0 1)
      (whitneyEdgeField refTriBaryCoord refTriBaryGrad 0 2) = 1 / 6 := by
  rw [l2InnerRefTri_def]
  have hdot : ∀ x y : ℝ,
      whitneyEdgeField refTriBaryCoord refTriBaryGrad 0 1 (x, y) ⬝ᵥ
        whitneyEdgeField refTriBaryCoord refTriBaryGrad 0 2 (x, y) =
      (x - x ^ 2) + 1 * y + (-1) * y ^ 2 := fun x y ↦ by
    simp only [whitneyEdgeField_def, refTriBaryCoord_def, refTriBaryGrad_def,
      Matrix.vec3_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  simp_rw [hdot, intervalIntegral_poly2]
  have houter : ∀ x : ℝ,
      (x - x ^ 2) * (1 - x) + 1 * (1 - x) ^ 2 / 2 + (-1) * (1 - x) ^ 3 / 3 =
        (1 / 6 : ℝ) + 1 * x + (-5 / 2 : ℝ) * x ^ 2 + (4 / 3 : ℝ) * x ^ 3 := fun x ↦ by ring
  simp_rw [houter, intervalIntegral_poly3]; norm_num

/-- Non-vanishing corollary for adjacent Whitney 1-forms on `Δ²`. -/
theorem l2InnerRefTri_whitneyEdge_01_02_ne_zero :
    l2InnerRefTri (whitneyEdgeField refTriBaryCoord refTriBaryGrad 0 1)
      (whitneyEdgeField refTriBaryCoord refTriBaryGrad 0 2) ≠ 0 := by
  rw [l2InnerRefTri_whitneyEdge_01_02]; norm_num

/-- **Continuous $L^2(\Delta^3)$ non-orthogonality of Whitney 1-forms**: on the reference
tetrahedron `Δ³`, the adjacent edge forms `W_{01}` and `W_{02}` have exact inner product
`1 / 24 ≠ 0`. -/
theorem l2InnerRefTet_whitneyEdge_01_02 :
    l2InnerRefTet (whitneyEdgeField refTetBaryCoord refTetBaryGrad 0 1)
      (whitneyEdgeField refTetBaryCoord refTetBaryGrad 0 2) = 1 / 24 := by
  rw [l2InnerRefTet_def]
  have hdot : ∀ x y z : ℝ,
      whitneyEdgeField refTetBaryCoord refTetBaryGrad 0 1 (x, y, z) ⬝ᵥ
        whitneyEdgeField refTetBaryCoord refTetBaryGrad 0 2 (x, y, z) =
      (x + y - x ^ 2 - y ^ 2 + x * y) + (-(x + y)) * z + 0 * z ^ 2 := fun x y z ↦ by
    simp only [whitneyEdgeField_def, refTetBaryCoord_def, refTetBaryGrad_def,
      Matrix.vec3_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  simp_rw [hdot, intervalIntegral_poly2]
  have hmid : ∀ x y : ℝ,
      (x + y - x ^ 2 - y ^ 2 + x * y) * (1 - x - y) +
          (-(x + y)) * (1 - x - y) ^ 2 / 2 + 0 * (1 - x - y) ^ 3 / 3 =
        (x / 2 - x ^ 2 + x ^ 3 / 2) + (1 / 2 + x - 3 / 2 * x ^ 2) * y +
          (-1 - 3 / 2 * x) * y ^ 2 + (1 / 2 : ℝ) * y ^ 3 := fun x y ↦ by ring
  simp_rw [hmid, intervalIntegral_poly3]
  have houter : ∀ x : ℝ,
      (x / 2 - x ^ 2 + x ^ 3 / 2) * (1 - x) + (1 / 2 + x - 3 / 2 * x ^ 2) * (1 - x) ^ 2 / 2 +
          (-1 - 3 / 2 * x) * (1 - x) ^ 3 / 3 + (1 / 2 : ℝ) * (1 - x) ^ 4 / 4 =
        (1 / 24 : ℝ) + (1 / 2 : ℝ) * x + (-7 / 4 : ℝ) * x ^ 2 + (11 / 6 : ℝ) * x ^ 3 +
          (-5 / 8 : ℝ) * x ^ 4 := fun x ↦ by ring
  simp_rw [houter, intervalIntegral_poly4]; norm_num

/-- Non-vanishing corollary for adjacent Whitney 1-forms on `Δ³`. -/
theorem l2InnerRefTet_whitneyEdge_01_02_ne_zero :
    l2InnerRefTet (whitneyEdgeField refTetBaryCoord refTetBaryGrad 0 1)
      (whitneyEdgeField refTetBaryCoord refTetBaryGrad 0 2) ≠ 0 := by
  rw [l2InnerRefTet_whitneyEdge_01_02]; norm_num

/-- **Continuous $L^2(\Delta^3)$ non-orthogonality of Whitney 2-forms**: on the reference
tetrahedron `Δ³`, the adjacent face forms `W_{012}` and `W_{013}` have exact inner product
`2 / 15 ≠ 0`. -/
theorem l2InnerRefTet_whitneyFace_012_013 :
    l2InnerRefTet (whitneyFaceField refTetBaryCoord refTetBaryGrad 0 1 2)
      (whitneyFaceField refTetBaryCoord refTetBaryGrad 0 1 3) = 2 / 15 := by
  rw [l2InnerRefTet_def]
  have hdot : ∀ x y z : ℝ,
      whitneyFaceField refTetBaryCoord refTetBaryGrad 0 1 2 (x, y, z) ⬝ᵥ
        whitneyFaceField refTetBaryCoord refTetBaryGrad 0 1 3 (x, y, z) =
      (4 * (y - x ^ 2 - y ^ 2)) + 4 * z + (-4) * z ^ 2 := fun x y z ↦ by
    simp only [whitneyFaceField_def, refTetBaryCoord_def, refTetBaryGrad_def, cross_apply,
      Matrix.vec3_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  simp_rw [hdot, intervalIntegral_poly2]
  have hmid : ∀ x y : ℝ,
      4 * (y - x ^ 2 - y ^ 2) * (1 - x - y) + 4 * (1 - x - y) ^ 2 / 2 +
          (-4) * (1 - x - y) ^ 3 / 3 =
        (2 / 3 - 6 * x ^ 2 + 16 / 3 * x ^ 3) + (4 - 8 * x + 8 * x ^ 2) * y +
          (-10 + 8 * x) * y ^ 2 + (16 / 3 : ℝ) * y ^ 3 := fun x y ↦ by ring
  simp_rw [hmid, intervalIntegral_poly3]
  have houter : ∀ x : ℝ,
      (2 / 3 - 6 * x ^ 2 + 16 / 3 * x ^ 3) * (1 - x) +
          (4 - 8 * x + 8 * x ^ 2) * (1 - x) ^ 2 / 2 +
          (-10 + 8 * x) * (1 - x) ^ 3 / 3 +
          (16 / 3 : ℝ) * (1 - x) ^ 4 / 4 =
        (2 / 3 : ℝ) + (-4 / 3 : ℝ) * x + (-2 : ℝ) * x ^ 2 + (16 / 3 : ℝ) * x ^ 3 +
          (-8 / 3 : ℝ) * x ^ 4 := fun x ↦ by ring
  simp_rw [houter, intervalIntegral_poly4]; norm_num

/-- Non-vanishing corollary for adjacent Whitney 2-forms on `Δ³`. -/
theorem l2InnerRefTet_whitneyFace_012_013_ne_zero :
    l2InnerRefTet (whitneyFaceField refTetBaryCoord refTetBaryGrad 0 1 2)
      (whitneyFaceField refTetBaryCoord refTetBaryGrad 0 1 3) ≠ 0 := by
  rw [l2InnerRefTet_whitneyFace_012_013]; norm_num

end ContinuousL2NonOrthogonality

end FiniteElement
