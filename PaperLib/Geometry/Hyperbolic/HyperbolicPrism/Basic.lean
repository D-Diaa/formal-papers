module

public import PaperLib.Geometry.Hyperbolic.HyperplanePolarity
public import PaperLib.Geometry.Hyperbolic.Simplex.Volume
public import PaperLib.Geometry.Hyperbolic.Simplex.Schlafli

/-!
# Compact Hyperbolic Quadrilateral Prisms: Gram Matrix, Canonical Realization, and Vertices

This module develops the foundational algebra and canonical Beltrami–Klein realization of a
compact 3D **hyperbolic quadrilateral prism** (a doubly-truncated hyperbolic tetrahedron with two
ultra-ideal vertices whose polar truncating hyperplanes intersect along the prism altitude).

## Main declarations

- `TauCeti.Hyperboloid.prismGramMatrix`, `TauCeti.Hyperboloid.IsCompactHyperbolicPrism`,
  `TauCeti.Hyperboloid.prismMu`, `TauCeti.Hyperboloid.prismEdge1`–`prismEdge6`: face Gram matrix,
  open admissibility predicate, altitude dihedral angle, and essential edge lengths.
- `TauCeti.Hyperboloid.prismNormal`, `TauCeti.Hyperboloid.prismTruncNormal`,
  `TauCeti.Hyperboloid.prismBasis`, `TauCeti.Hyperboloid.prismVertexCoords`,
  `TauCeti.Hyperboloid.prismKleinVertex`, `TauCeti.Hyperboloid.prismVertex`,
  `TauCeti.Hyperboloid.prismKleinRegion`, `TauCeti.Hyperboloid.prismVolume`.
-/

@[expose] public section

open PaperLib.Geometry.Hyperbolic
namespace TauCeti.Hyperboloid

open scoped Real RealInnerProductSpace
open MeasureTheory Set Filter Topology

/-! ### 1. Prism Gram Matrix, Admissibility, and Cofactor Parameters -/

section PrismBasic

/-- The 4×4 symmetric face Gram matrix of a hyperbolic quadrilateral prism with essential
dihedral angles `θ₁, θ₂, θ₃, θ₅, θ₆` and altitude `ℓ`. -/
noncomputable def prismGramMatrix (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.unitDiagSymm4 (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
    (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)

lemma prismGramMatrix_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      Matrix.unitDiagSymm4 (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
        (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ) := rfl

lemma isSymm_prismGramMatrix (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).IsSymm :=
  Matrix.isSymm_unitDiagSymm4 _ _ _ _ _ _

/-- Admissibility predicate for a compact 3D hyperbolic quadrilateral prism with essential
dihedral angles `θ₁, θ₂, θ₃, θ₅, θ₆ ∈ (0, π)` and altitude `ℓ > 0`.

In addition to the ten Gram determinant/cofactor sign conditions, the four strict inequalities
`cos θ₂ * cosh ℓ + cos θ₆ > 0`, `cos θ₃ * cosh ℓ + cos θ₅ > 0`,
`cos θ₂ + cos θ₆ * cosh ℓ > 0`, `cos θ₃ + cos θ₅ * cosh ℓ > 0` express that both endpoints
of the altitude edge lie strictly inside the half-spaces of the two opposite lateral faces. -/
def IsCompactHyperbolicPrism (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : Prop :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  θ₁ ∈ Ioo 0 Real.pi ∧ θ₂ ∈ Ioo 0 Real.pi ∧ θ₃ ∈ Ioo 0 Real.pi ∧
  θ₅ ∈ Ioo 0 Real.pi ∧ θ₆ ∈ Ioo 0 Real.pi ∧ 0 < ℓ ∧
  G.det < 0 ∧ G.cofactor 0 0 < 0 ∧ G.cofactor 1 1 < 0 ∧
  0 < G.cofactor 2 2 ∧ 0 < G.cofactor 3 3 ∧
  0 < G.cofactor 0 2 ∧ 0 < G.cofactor 0 3 ∧
  0 < G.cofactor 1 2 ∧ 0 < G.cofactor 1 3 ∧ 0 < G.cofactor 2 3 ∧
  0 < Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆ ∧
  0 < Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅ ∧
  0 < Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ ∧
  0 < Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ

lemma isCompactHyperbolicPrism_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      (let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
       θ₁ ∈ Ioo 0 Real.pi ∧ θ₂ ∈ Ioo 0 Real.pi ∧ θ₃ ∈ Ioo 0 Real.pi ∧
       θ₅ ∈ Ioo 0 Real.pi ∧ θ₆ ∈ Ioo 0 Real.pi ∧ 0 < ℓ ∧
       G.det < 0 ∧ G.cofactor 0 0 < 0 ∧ G.cofactor 1 1 < 0 ∧
       0 < G.cofactor 2 2 ∧ 0 < G.cofactor 3 3 ∧
       0 < G.cofactor 0 2 ∧ 0 < G.cofactor 0 3 ∧
       0 < G.cofactor 1 2 ∧ 0 < G.cofactor 1 3 ∧ 0 < G.cofactor 2 3 ∧
       0 < Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆ ∧
       0 < Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅ ∧
       0 < Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ ∧
       0 < Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) := rfl

/-- The dihedral angle `μ` along the altitude edge of a hyperbolic quadrilateral prism. -/
noncomputable def prismMu (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  Real.arccos (G.cofactor 0 1 / Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1))

/-- Essential edge length `ℓ₁` (along `n₀ ∩ n₁`, opposite the altitude edge). -/
noncomputable def prismEdge1 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  Real.arcosh (G.cofactor 2 3 / Real.sqrt (G.cofactor 2 2 * G.cofactor 3 3))

/-- Essential edge length `ℓ₂` (along `n₀ ∩ n₂`, dihedral angle `θ₂`). -/
noncomputable def prismEdge2 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  Real.arsinh (G.cofactor 1 3 / Real.sqrt (-G.cofactor 1 1 * G.cofactor 3 3))

/-- Essential edge length `ℓ₃` (along `n₁ ∩ n₂`, dihedral angle `θ₃`). -/
noncomputable def prismEdge3 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  Real.arsinh (G.cofactor 0 3 / Real.sqrt (-G.cofactor 0 0 * G.cofactor 3 3))

/-- Essential edge length `ℓ₅` (along `n₁ ∩ n₃`, dihedral angle `θ₅`). -/
noncomputable def prismEdge5 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  Real.arsinh (G.cofactor 0 2 / Real.sqrt (-G.cofactor 0 0 * G.cofactor 2 2))

/-- Essential edge length `ℓ₆` (along `n₀ ∩ n₃`, dihedral angle `θ₆`). -/
noncomputable def prismEdge6 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  Real.arsinh (G.cofactor 1 2 / Real.sqrt (-G.cofactor 1 1 * G.cofactor 2 2))

lemma prismMu_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      Real.arccos ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) := rfl

lemma prismEdge1_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismEdge1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      Real.arcosh ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 3 /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3)) := rfl

lemma prismEdge2_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismEdge2 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      Real.arsinh ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3)) := rfl

lemma prismEdge3_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismEdge3 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      Real.arsinh ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3)) := rfl

lemma prismEdge5_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismEdge5 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      Real.arsinh ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2)) := rfl

lemma prismEdge6_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismEdge6 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      Real.arsinh ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2)) := rfl

section AdmissibleBounds

variable {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}

lemma IsCompactHyperbolicPrism.sinh_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < Real.sinh ℓ := Real.sinh_pos_iff.mpr h.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.det_neg (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det < 0 := h.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c00_neg (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 < 0 := h.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c11_neg (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 < 0 := h.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c22_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 := h.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c33_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 := h.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c02_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 := h.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c03_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c12_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c13_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.c23_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 3 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.t0_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.t1_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.b0_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsCompactHyperbolicPrism.b1_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Exact Jacobi identity for the `(0, 1)` cofactor: `c₀₀ c₁₁ - c₀₁² = -det(G) sinh² ℓ`. -/
lemma prismGramMatrix_jacobi_01 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 -
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 ^ 2 =
    -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sinh ℓ ^ 2 := by
  have hj := Matrix.jacobi_unitDiagSymm4_zero_one (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
    (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
  rw [prismGramMatrix_def, hj]
  linear_combination (Matrix.unitDiagSymm4 (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
    (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)).det * (-Real.cosh_sq_sub_sinh_sq ℓ)

/-- Exact Jacobi identity for the `(2, 3)` cofactor: `c₂₃² - c₂₂ c₃₃ = -det(G) sin² θ₁`. -/
lemma prismGramMatrix_jacobi_23 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 3 ^ 2 -
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 =
    -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sin θ₁ ^ 2 := by
  have hj := Matrix.jacobi_unitDiagSymm4_two_three (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
    (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
  rw [prismGramMatrix_def]
  linear_combination -hj + (Matrix.unitDiagSymm4 (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
    (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)).det * Real.sin_sq_add_cos_sq θ₁

theorem abs_prismCosMu_lt_one (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    |(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
      Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)| < 1 := by
  set G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  have h01pos : 0 < G.cofactor 0 0 * G.cofactor 1 1 := mul_pos_of_neg_of_neg h.c00_neg h.c11_neg
  have hsq : G.cofactor 0 1 ^ 2 < G.cofactor 0 0 * G.cofactor 1 1 := by
    have hj := prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    linarith [mul_pos (neg_pos.mpr h.det_neg) (sq_pos_of_pos h.sinh_pos)]
  have hden : 0 < Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1) := Real.sqrt_pos.mpr h01pos
  rw [abs_div, abs_of_pos hden, div_lt_one hden, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

theorem prismMu_mem_Ioo (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ∈ Ioo 0 Real.pi := by
  have habs := abs_lt.mp (abs_prismCosMu_lt_one h)
  exact ⟨Real.arccos_pos.mpr habs.2, Real.arccos_lt_pi.mpr habs.1⟩

theorem cos_prismMu (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    Real.cos (prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) =
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
  have habs := abs_le.mp (abs_prismCosMu_lt_one h).le
  exact Real.cos_arccos habs.1 habs.2

theorem sin_prismMu (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    Real.sin (prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) =
      Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
  have h01pos : 0 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := mul_pos_of_neg_of_neg h.c00_neg h.c11_neg
  have hdet_pos : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hsin_pos : 0 < Real.sin (prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi (prismMu_mem_Ioo h).1 (prismMu_mem_Ioo h).2
  have hrhs_pos : 0 < Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
      Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) :=
    div_pos (mul_pos h.sinh_pos (Real.sqrt_pos.mpr hdet_pos)) (Real.sqrt_pos.mpr h01pos)
  have hsq : Real.sin (prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) ^ 2 =
      (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) ^ 2 := by
    rw [Real.sin_sq, cos_prismMu h, div_pow, div_pow, mul_pow,
      Real.sq_sqrt h01pos.le, Real.sq_sqrt hdet_pos.le]
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff h01pos.ne', one_mul]
    linear_combination prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  nlinarith

theorem one_lt_prismCoshEdge1 (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    1 < (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 3 /
      Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3) := by
  set G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  have h23pos : 0 < G.cofactor 2 2 * G.cofactor 3 3 := mul_pos h.c22_pos h.c33_pos
  have hsin1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h.1.1 h.1.2
  have hlt : G.cofactor 2 2 * G.cofactor 3 3 < G.cofactor 2 3 ^ 2 := by
    linarith [prismGramMatrix_jacobi_23 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ,
      mul_pos (neg_pos.mpr h.det_neg) (sq_pos_of_pos hsin1)]
  rw [one_lt_div (Real.sqrt_pos.mpr h23pos), ← Real.sqrt_sq h.c23_pos.le]
  exact Real.sqrt_lt_sqrt h23pos.le hlt

theorem cosh_prismEdge1 (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    Real.cosh (prismEdge1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) =
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 3 /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3) :=
  Real.cosh_arcosh (one_lt_prismCoshEdge1 h).le

theorem prismEdge1_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < prismEdge1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  have hge : 0 ≤ prismEdge1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := Real.arcosh_nonneg (one_lt_prismCoshEdge1 h).le
  rcases hge.eq_or_lt with h0 | hpos
  · exfalso; have h1 := cosh_prismEdge1 h; rw [← h0, Real.cosh_zero] at h1
    linarith [one_lt_prismCoshEdge1 h]
  · exact hpos

theorem sinh_prismEdge2 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    Real.sinh (prismEdge2 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) =
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3) := Real.sinh_arsinh _

theorem sinh_prismEdge3 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    Real.sinh (prismEdge3 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) =
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3) := Real.sinh_arsinh _

theorem sinh_prismEdge5 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    Real.sinh (prismEdge5 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) =
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2) := Real.sinh_arsinh _

theorem sinh_prismEdge6 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    Real.sinh (prismEdge6 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) =
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2) := Real.sinh_arsinh _

theorem prismEdge2_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < prismEdge2 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ :=
  Real.sinh_pos_iff.mp <| by
    rw [sinh_prismEdge2]
    exact div_pos h.c13_pos (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr h.c11_neg) h.c33_pos))

theorem prismEdge3_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < prismEdge3 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ :=
  Real.sinh_pos_iff.mp <| by
    rw [sinh_prismEdge3]
    exact div_pos h.c03_pos (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr h.c00_neg) h.c33_pos))

theorem prismEdge5_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < prismEdge5 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ :=
  Real.sinh_pos_iff.mp <| by
    rw [sinh_prismEdge5]
    exact div_pos h.c02_pos (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr h.c00_neg) h.c22_pos))

theorem prismEdge6_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < prismEdge6 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ :=
  Real.sinh_pos_iff.mp <| by
    rw [sinh_prismEdge6]
    exact div_pos h.c12_pos (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr h.c11_neg) h.c22_pos))

/-- Openness of `IsCompactHyperbolicPrism` along any continuous 1-parameter curve. -/
theorem eventually_isCompactHyperbolicPrism
    {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ → ℝ} {s₀ : ℝ}
    (h0 : IsCompactHyperbolicPrism (θ₁ s₀) (θ₂ s₀) (θ₃ s₀) (θ₅ s₀) (θ₆ s₀) (ℓ s₀))
    (hc₁ : ContinuousAt θ₁ s₀) (hc₂ : ContinuousAt θ₂ s₀) (hc₃ : ContinuousAt θ₃ s₀)
    (hc₅ : ContinuousAt θ₅ s₀) (hc₆ : ContinuousAt θ₆ s₀) (hcl : ContinuousAt ℓ s₀) :
    ∀ᶠ s in 𝓝 s₀, IsCompactHyperbolicPrism (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s) := by
  let G : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦
    prismGramMatrix (θ₁ s) (θ₂ s) (θ₃ s) (θ₅ s) (θ₆ s) (ℓ s)
  have hdet : ContinuousAt (fun s ↦ (G s).det) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.det_unitDiagSymm4]; fun_prop
  have hc00 : ContinuousAt (fun s ↦ (G s).cofactor 0 0) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero]; fun_prop
  have hc11 : ContinuousAt (fun s ↦ (G s).cofactor 1 1) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one]; fun_prop
  have hc22 : ContinuousAt (fun s ↦ (G s).cofactor 2 2) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_two_two]; fun_prop
  have hc33 : ContinuousAt (fun s ↦ (G s).cofactor 3 3) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_three_three]; fun_prop
  have hc02 : ContinuousAt (fun s ↦ (G s).cofactor 0 2) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_two]; fun_prop
  have hc03 : ContinuousAt (fun s ↦ (G s).cofactor 0 3) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_three]; fun_prop
  have hc12 : ContinuousAt (fun s ↦ (G s).cofactor 1 2) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_two]; fun_prop
  have hc13 : ContinuousAt (fun s ↦ (G s).cofactor 1 3) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_three]; fun_prop
  have hc23 : ContinuousAt (fun s ↦ (G s).cofactor 2 3) s₀ := by
    simp only [G, prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_two_three]; fun_prop
  filter_upwards [hc₁.eventually (isOpen_Ioo.mem_nhds h0.1),
    hc₂.eventually (isOpen_Ioo.mem_nhds h0.2.1),
    hc₃.eventually (isOpen_Ioo.mem_nhds h0.2.2.1),
    hc₅.eventually (isOpen_Ioo.mem_nhds h0.2.2.2.1),
    hc₆.eventually (isOpen_Ioo.mem_nhds h0.2.2.2.2.1),
    hcl.eventually (isOpen_Ioi.mem_nhds h0.2.2.2.2.2.1),
    hdet.eventually (isOpen_Iio.mem_nhds h0.det_neg),
    hc00.eventually (isOpen_Iio.mem_nhds h0.c00_neg),
    hc11.eventually (isOpen_Iio.mem_nhds h0.c11_neg),
    hc22.eventually (isOpen_Ioi.mem_nhds h0.c22_pos),
    hc33.eventually (isOpen_Ioi.mem_nhds h0.c33_pos),
    hc02.eventually (isOpen_Ioi.mem_nhds h0.c02_pos),
    hc03.eventually (isOpen_Ioi.mem_nhds h0.c03_pos),
    hc12.eventually (isOpen_Ioi.mem_nhds h0.c12_pos),
    hc13.eventually (isOpen_Ioi.mem_nhds h0.c13_pos),
    hc23.eventually (isOpen_Ioi.mem_nhds h0.c23_pos),
    (show ContinuousAt (fun s ↦ Real.cos (θ₂ s) * Real.cosh (ℓ s) + Real.cos (θ₆ s)) s₀ by
      fun_prop).eventually (isOpen_Ioi.mem_nhds h0.t0_pos),
    (show ContinuousAt (fun s ↦ Real.cos (θ₃ s) * Real.cosh (ℓ s) + Real.cos (θ₅ s)) s₀ by
      fun_prop).eventually (isOpen_Ioi.mem_nhds h0.t1_pos),
    (show ContinuousAt (fun s ↦ Real.cos (θ₂ s) + Real.cos (θ₆ s) * Real.cosh (ℓ s)) s₀ by
      fun_prop).eventually (isOpen_Ioi.mem_nhds h0.b0_pos),
    (show ContinuousAt (fun s ↦ Real.cos (θ₃ s) + Real.cos (θ₅ s) * Real.cosh (ℓ s)) s₀ by
      fun_prop).eventually (isOpen_Ioi.mem_nhds h0.b1_pos)] with
    s h1 h2 h3 h5 h6 hl hdt h00 h11 h22 h33 h02 h03 h12 h13 h23 ht0 ht1 hb0 hb1
  exact ⟨h1, h2, h3, h5, h6, hl, hdt, h00, h11, h22, h33,
    h02, h03, h12, h13, h23, ht0, ht1, hb0, hb1⟩

end AdmissibleBounds

end PrismBasic

/-! ### 2. Canonical Realization, Oblique Basis, and Eight Vertices -/

section CanonicalRealization

/-- Helper constructing a 3D Euclidean vector from explicit Cartesian coordinates `(x, y, z)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

@[simp] lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    @inner ℝ _ _ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, vec3_apply_zero, vec3_apply_one, vec3_apply_two]; ring

lemma norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]; ring

lemma lorentzForm_vec3 (t₁ x₁ y₁ z₁ t₂ x₂ y₂ z₂ : ℝ) :
    lorentzForm (t₁, vec3 x₁ y₁ z₁) (t₂, vec3 x₂ y₂ z₂) =
      -t₁ * t₂ + x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [lorentzForm_apply, inner_vec3]; ring

/-- The four canonical outward unit spacelike face normals `n₀, n₁, n₂, n₃` of the hyperbolic
quadrilateral prism in `ℝ × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def prismNormal (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)
  | 0 =>
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ,
     vec3 (Real.sqrt (-G.cofactor 1 1) / Real.sinh ℓ) 0 (Real.cos θ₂))
  | 1 =>
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ,
     vec3 (G.cofactor 0 1 / (Real.sinh ℓ * Real.sqrt (-G.cofactor 1 1)))
       (Real.sqrt (-G.det) / Real.sqrt (-G.cofactor 1 1)) (Real.cos θ₃))
  | 2 => (0, vec3 0 0 (-1))
  | 3 => (Real.sinh ℓ, vec3 0 0 (Real.cosh ℓ))

/-- The two canonical outward unit spacelike truncating normals `u₀, u₁` polar to the two
ultra-ideal vertices `v₀, v₁`. -/
noncomputable def prismTruncNormal (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)
  | 0 =>
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let den := Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1)
    (0, vec3 (-(Real.sinh ℓ * Real.sqrt (-G.det) / den)) (G.cofactor 0 1 / den) 0)
  | 1 => (0, vec3 0 (-1) 0)

/-- The adapted oblique basis map `(a, b, w) ↦ a e_A + b e_B + w e_C` in Beltrami–Klein
coordinates, with `e_A = (1, 0, 0)`, `e_B = (cos μ, sin μ, 0)`, `e_C = (0, 0, tanh ℓ)`. -/
noncomputable def prismBasis (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  let den := Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1)
  vec3 (a + b * (G.cofactor 0 1 / den))
    (b * (Real.sinh ℓ * Real.sqrt (-G.det) / den))
    (w * (Real.sinh ℓ / Real.cosh ℓ))

lemma prismNormal_zero (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0 =
      ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sinh ℓ,
       vec3 (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) / Real.sinh ℓ)
         0 (Real.cos θ₂)) := rfl
lemma prismNormal_one (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 =
      ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / Real.sinh ℓ,
       vec3 ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
          (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)))
         (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1))
         (Real.cos θ₃)) := rfl
lemma prismNormal_two (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2 = (0, vec3 0 0 (-1)) := rfl
lemma prismNormal_three (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3 = (Real.sinh ℓ, vec3 0 0 (Real.cosh ℓ)) := rfl
lemma prismTruncNormal_zero (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let den := Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1)
    prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0 =
      (0, vec3 (-(Real.sinh ℓ * Real.sqrt (-G.det) / den)) (G.cofactor 0 1 / den) 0) := rfl
lemma prismTruncNormal_one (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 = (0, vec3 0 (-1) 0) := rfl
lemma prismBasis_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w : ℝ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let den := Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1)
    prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w =
      vec3 (a + b * (G.cofactor 0 1 / den)) (b * (Real.sinh ℓ * Real.sqrt (-G.det) / den))
        (w * (Real.sinh ℓ / Real.cosh ℓ)) := rfl

section AlgebraicIdentities

lemma prism_neg_c11_eq (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 =
      (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) ^ 2 + Real.sinh ℓ ^ 2 * Real.sin θ₂ ^ 2 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one]
  linear_combination (1 - Real.cos θ₂ ^ 2) * Real.cosh_sq_sub_sinh_sq ℓ -
    Real.sinh ℓ ^ 2 * Real.sin_sq_add_cos_sq θ₂

lemma prism_neg_c11_eq_b0 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 =
      (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) ^ 2 + Real.sinh ℓ ^ 2 * Real.sin θ₆ ^ 2 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one]
  linear_combination (1 - Real.cos θ₆ ^ 2) * Real.cosh_sq_sub_sinh_sq ℓ -
    Real.sinh ℓ ^ 2 * Real.sin_sq_add_cos_sq θ₆

lemma prism_neg_c00_eq (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 =
      (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) ^ 2 + Real.sinh ℓ ^ 2 * Real.sin θ₃ ^ 2 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero]
  linear_combination (1 - Real.cos θ₃ ^ 2) * Real.cosh_sq_sub_sinh_sq ℓ -
    Real.sinh ℓ ^ 2 * Real.sin_sq_add_cos_sq θ₃

lemma prism_neg_c00_eq_b1 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 =
      (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) ^ 2 + Real.sinh ℓ ^ 2 * Real.sin θ₅ ^ 2 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero]
  linear_combination (1 - Real.cos θ₅ ^ 2) * Real.cosh_sq_sub_sinh_sq ℓ -
    Real.sinh ℓ ^ 2 * Real.sin_sq_add_cos_sq θ₅

lemma prism_c01_eq (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 =
      (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) * (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) -
      Real.sinh ℓ ^ 2 * (Real.cos θ₁ + Real.cos θ₂ * Real.cos θ₃) := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_one]
  linear_combination -(Real.cos θ₁ + Real.cos θ₂ * Real.cos θ₃) * Real.cosh_sq_sub_sinh_sq ℓ

lemma prism_linear_comb_c13 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) -
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
      (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) =
    Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one,
    Matrix.cofactor_unitDiagSymm4_zero_one, Matrix.cofactor_unitDiagSymm4_one_three]
  linear_combination (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅ +
    Real.cos θ₁ * Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₁ * Real.cos θ₆ +
    Real.cos θ₃ * Real.cos θ₂ * Real.cos θ₆ - Real.cos θ₅ * Real.cos θ₂ ^ 2) *
    Real.cosh_sq_sub_sinh_sq ℓ

lemma prism_linear_comb_c12 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) -
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
      (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) =
    Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one,
    Matrix.cofactor_unitDiagSymm4_zero_one, Matrix.cofactor_unitDiagSymm4_one_two]
  linear_combination (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ +
    Real.cos θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.cos θ₆ * Real.cosh ℓ -
    Real.cos θ₃ * Real.cos θ₆ ^ 2 + Real.cos θ₅ * Real.cos θ₂ * Real.cos θ₆) *
    Real.cosh_sq_sub_sinh_sq ℓ

lemma prism_linear_comb_c03 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) -
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
      (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) =
    Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero,
    Matrix.cofactor_unitDiagSymm4_zero_one, Matrix.cofactor_unitDiagSymm4_zero_three]
  linear_combination (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆ +
    Real.cos θ₁ * Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₁ * Real.cos θ₅ +
    Real.cos θ₂ * Real.cos θ₃ * Real.cos θ₅ - Real.cos θ₆ * Real.cos θ₃ ^ 2) *
    Real.cosh_sq_sub_sinh_sq ℓ

lemma prism_linear_comb_c02 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) -
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
      (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) =
    Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 := by
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero,
    Matrix.cofactor_unitDiagSymm4_zero_one, Matrix.cofactor_unitDiagSymm4_zero_two]
  linear_combination (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ +
    Real.cos θ₁ * Real.cos θ₃ + Real.cos θ₁ * Real.cos θ₅ * Real.cosh ℓ -
    Real.cos θ₂ * Real.cos θ₅ ^ 2 + Real.cos θ₆ * Real.cos θ₃ * Real.cos θ₅) *
    Real.cosh_sq_sub_sinh_sq ℓ

lemma prism_dual_lin_03 {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ} (hsl : Real.sinh ℓ ≠ 0) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3 *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 =
    (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) := by
  refine mul_left_cancel₀ (pow_ne_zero 2 hsl) ?_
  linear_combination (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
    (prism_linear_comb_c03 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
    (prism_linear_comb_c13 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) * (prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)

lemma prism_dual_lin_13 {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ} (hsl : Real.sinh ℓ ≠ 0) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 +
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3 *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) =
    (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) := by
  refine mul_left_cancel₀ (pow_ne_zero 2 hsl) ?_
  linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
    (prism_linear_comb_c03 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
    (prism_linear_comb_c13 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) * (prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)

lemma prism_dual_lin_02 {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ} (hsl : Real.sinh ℓ ≠ 0) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 =
    (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) := by
  refine mul_left_cancel₀ (pow_ne_zero 2 hsl) ?_
  linear_combination (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
    (prism_linear_comb_c02 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
    (prism_linear_comb_c12 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) * (prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)

lemma prism_dual_lin_12 {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ} (hsl : Real.sinh ℓ ≠ 0) :
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 +
    (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) =
    (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) := by
  refine mul_left_cancel₀ (pow_ne_zero 2 hsl) ?_
  linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 *
    (prism_linear_comb_c02 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
    (prism_linear_comb_c12 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).symm +
    (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) * (prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)

end AlgebraicIdentities

/-- The four canonical face normals `prismNormal` realize `prismGramMatrix` as their exact
Lorentzian Gram matrix. -/
theorem normalGramMatrix_prismNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    normalGramMatrix (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) = prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  have hsl : Real.sinh ℓ ≠ 0 := h.sinh_pos.ne'
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hs1 : Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) ≠ 0 :=
    (Real.sqrt_pos.mpr hc11).ne'
  have hch := Real.cosh_sq_sub_sinh_sq ℓ
  ext i j; rw [normalGramMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
     dsimp only [prismNormal]; rw [lorentzForm_vec3])
  · change _ = (1 : ℝ); field_simp [hsl]; rw [Real.sq_sqrt hc11.le]
    linear_combination (prism_neg_c11_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) +
      Real.sinh ℓ ^ 2 * Real.sin_sq_add_cos_sq θ₂
  · change _ = -Real.cos θ₁; field_simp [hsl, hs1]
    linear_combination Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
      (prism_c01_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  · change _ = -Real.cos θ₂; ring
  · change _ = -Real.cos θ₆; field_simp [hsl]; ring
  · change _ = -Real.cos θ₁; field_simp [hsl, hs1]
    linear_combination Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
      (prism_c01_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  · change _ = (1 : ℝ); field_simp [hsl, hs1]; rw [Real.sq_sqrt hc11.le, Real.sq_sqrt hdet.le]
    linear_combination -(prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) -
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
        ((prism_neg_c00_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) + Real.sinh ℓ ^ 2 * Real.sin_sq_add_cos_sq θ₃)
  · change _ = -Real.cos θ₃; ring
  · change _ = -Real.cos θ₅; field_simp [hsl]; ring
  · change _ = -Real.cos θ₂; ring
  · change _ = -Real.cos θ₃; ring
  · change _ = (1 : ℝ); ring
  · change _ = -Real.cosh ℓ; ring
  · change _ = -Real.cos θ₆; field_simp [hsl]; ring
  · change _ = -Real.cos θ₅; field_simp [hsl]; ring
  · change _ = -Real.cosh ℓ; ring
  · change _ = (1 : ℝ); linear_combination hch

theorem isSpacelikeUnit_prismNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (i : Fin 4) :
    IsSpacelikeUnit (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i) := by
  have hG := congr_fun (congr_fun (normalGramMatrix_prismNormal h) i) i
  rw [normalGramMatrix_apply] at hG; rw [isSpacelikeUnit_iff, hG]; fin_cases i <;> rfl

theorem isSpacelikeUnit_prismTruncNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 2) :
    IsSpacelikeUnit (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k) := by
  rw [isSpacelikeUnit_iff]; fin_cases k
  · dsimp only [prismTruncNormal]; rw [lorentzForm_vec3, ← cos_prismMu h, ← sin_prismMu h]
    linear_combination Real.sin_sq_add_cos_sq (prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  · dsimp only [prismTruncNormal]; rw [lorentzForm_vec3]; ring

theorem lorentzForm_prismTruncNormal_01 {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0)
      (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) = -Real.cos (prismMu θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) := by
  dsimp only [prismTruncNormal]; rw [lorentzForm_vec3, cos_prismMu h]; ring

/-- Orthogonality of the two truncating hyperplanes to the three faces meeting at their
respective ultra-ideal vertices. -/
theorem lorentzForm_prismTruncNormal_prismNormal {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) = 0 ∧
    lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2) = 0 ∧
    lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3) = 0 ∧
    lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) = 0 ∧
    lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2) = 0 ∧
    lorentzForm (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3) = 0 := by
  have hsl : Real.sinh ℓ ≠ 0 := h.sinh_pos.ne'
  have hs1 : Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (neg_pos.mpr h.c11_neg)).ne'
  have hden : Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg h.c00_neg h.c11_neg)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [prismTruncNormal, prismNormal]; rw [lorentzForm_vec3])
  · field_simp [hsl, hs1, hden]; ring
  · ring
  · ring
  · ring
  · ring
  · ring

private lemma prism_sqrt_c00_c11 {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) =
      Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
      Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
  rw [← Real.sqrt_mul (neg_pos.mpr h.c00_neg).le]; congr 1; ring

section BasisPairings

variable {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}

lemma lorentzForm_prismBasis_u0 (a b w : ℝ) :
    lorentzForm (1, prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w) (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) =
      -a * (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) := by
  dsimp only [prismBasis, prismTruncNormal]; rw [lorentzForm_vec3]; ring

lemma lorentzForm_prismBasis_u1 (a b w : ℝ) :
    lorentzForm (1, prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w) (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) =
      -b * (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) := by
  dsimp only [prismBasis, prismTruncNormal]; rw [lorentzForm_vec3]; ring

lemma lorentzForm_prismBasis_n2 (a b w : ℝ) :
    lorentzForm (1, prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2) =
      -w * (Real.sinh ℓ / Real.cosh ℓ) := by
  dsimp only [prismBasis, prismNormal]; rw [lorentzForm_vec3]; ring

lemma lorentzForm_prismBasis_n3 (a b w : ℝ) :
    lorentzForm (1, prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3) =
      (w - 1) * Real.sinh ℓ := by
  dsimp only [prismBasis, prismNormal]; rw [lorentzForm_vec3]
  field_simp [(Real.cosh_pos ℓ).ne']; ring

lemma lorentzForm_prismBasis_n0 (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (a b w : ℝ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let t0 := Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆
    let b0 := Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ
    lorentzForm (1, prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0) =
      (a * Real.sqrt (-G.cofactor 1 1) + b * (G.cofactor 0 1 / Real.sqrt (-G.cofactor 0 0)) +
        w * (t0 - b0 / Real.cosh ℓ) - t0) / Real.sinh ℓ := by
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  dsimp only [prismBasis, prismNormal]; rw [lorentzForm_vec3, prism_sqrt_c00_c11 h]
  field_simp [h.sinh_pos.ne', (Real.cosh_pos ℓ).ne',
    (Real.sqrt_pos.mpr hc00).ne', (Real.sqrt_pos.mpr hc11).ne']
  linear_combination -w * Real.cos θ₂ *
    Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
    Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) * Real.cosh_sq_sub_sinh_sq ℓ

lemma lorentzForm_prismBasis_n1 (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (a b w : ℝ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let t1 := Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅
    let b1 := Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ
    lorentzForm (1, prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ a b w) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) =
      (a * (G.cofactor 0 1 / Real.sqrt (-G.cofactor 1 1)) + b * Real.sqrt (-G.cofactor 0 0) +
        w * (t1 - b1 / Real.cosh ℓ) - t1) / Real.sinh ℓ := by
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  dsimp only [prismBasis, prismNormal]; rw [lorentzForm_vec3, prism_sqrt_c00_c11 h]
  field_simp [h.sinh_pos.ne', (Real.cosh_pos ℓ).ne',
    (Real.sqrt_pos.mpr hc00).ne', (Real.sqrt_pos.mpr hc11).ne']
  ring_nf
  rw [Real.sq_sqrt hc00.le, Real.sq_sqrt hc11.le, Real.sq_sqrt hdet.le]
  linear_combination -b * Real.cosh ℓ * (prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) -
    w * Real.cos θ₃ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) * Real.cosh_sq_sub_sinh_sq ℓ

end BasisPairings

/-- Oblique `(a, b, w)` coordinates of the eight canonical prism vertices in binary order
`(000, 001, 100, 101, 010, 011, 110, 111)`. -/
noncomputable def prismVertexCoords (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : Fin 8 → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | 1 => (0, 0, 1)
  | 2 =>
    let s1 := Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)
    ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / s1, 0, 0)
  | 3 =>
    let s1 := Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)
    ((Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / (Real.cosh ℓ * s1), 0, 1)
  | 4 =>
    let s0 := Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)
    (0, (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) / s0, 0)
  | 5 =>
    let s0 := Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)
    (0, (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / (Real.cosh ℓ * s0), 1)
  | 6 =>
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    (G.cofactor 0 3 * Real.sqrt (-G.cofactor 1 1) / (-G.det),
     G.cofactor 1 3 * Real.sqrt (-G.cofactor 0 0) / (-G.det), 0)
  | 7 =>
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    (G.cofactor 0 2 * Real.sqrt (-G.cofactor 1 1) / (Real.cosh ℓ * (-G.det)),
     G.cofactor 1 2 * Real.sqrt (-G.cofactor 0 0) / (Real.cosh ℓ * (-G.det)), 1)

/-- The eight explicit Beltrami–Klein vertices of the canonical compact hyperbolic quadrilateral
prism, indexed by `Fin 8` in binary order `(000, 001, 100, 101, 010, 011, 110, 111)`. -/
noncomputable def prismKleinVertex (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) (k : Fin 8) :
    EuclideanSpace ℝ (Fin 3) :=
  let c := prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k
  prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ c.1 c.2.1 c.2.2

lemma prismVertexCoords_zero (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 0 = (0, 0, 0) := rfl
lemma prismVertexCoords_one (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 = (0, 0, 1) := rfl
lemma prismVertexCoords_two (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2 =
      ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1), 0, 0) := rfl
lemma prismVertexCoords_three (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3 =
      ((Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) /
        (Real.cosh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)), 0, 1) := rfl
lemma prismVertexCoords_four (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 4 =
      (0, (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0), 0) := rfl
lemma prismVertexCoords_five (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 5 =
      (0, (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) /
        (Real.cosh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)), 1) := rfl
lemma prismVertexCoords_six (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6 =
      (G.cofactor 0 3 * Real.sqrt (-G.cofactor 1 1) / (-G.det),
       G.cofactor 1 3 * Real.sqrt (-G.cofactor 0 0) / (-G.det), 0) := rfl
lemma prismVertexCoords_seven (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 =
      (G.cofactor 0 2 * Real.sqrt (-G.cofactor 1 1) / (Real.cosh ℓ * (-G.det)),
       G.cofactor 1 2 * Real.sqrt (-G.cofactor 0 0) / (Real.cosh ℓ * (-G.det)), 1) := rfl
lemma prismKleinVertex_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) (k : Fin 8) :
    let c := prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k
    prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k = prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ c.1 c.2.1 c.2.2 := rfl

lemma prismKleinVertex_six_eq {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6 =
      vec3 ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) / Real.sqrt (-G.cofactor 1 1))
        (Real.sinh ℓ * G.cofactor 1 3 /
          (Real.sqrt (-G.cofactor 1 1) * Real.sqrt (-G.det))) 0 := by
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  · rw [prism_sqrt_c00_c11 h]
    field_simp [(Real.sqrt_pos.mpr hc00).ne', (Real.sqrt_pos.mpr hc11).ne', hdet.ne', h.det_neg.ne]
    rw [Real.sq_sqrt hc11.le]
    linear_combination -prism_dual_lin_03 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅)
      (θ₆ := θ₆) h.sinh_pos.ne'
  · rw [prism_sqrt_c00_c11 h]
    field_simp [(Real.sqrt_pos.mpr hc00).ne', (Real.sqrt_pos.mpr hc11).ne',
      (Real.sqrt_pos.mpr hdet).ne', hdet.ne', h.det_neg.ne]
    rw [Real.sq_sqrt hdet.le]; field_simp [h.det_neg.ne]
  · ring

lemma prismKleinVertex_seven_eq {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 =
      vec3 ((Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) /
          (Real.cosh ℓ * Real.sqrt (-G.cofactor 1 1)))
        (Real.sinh ℓ * G.cofactor 1 2 /
          (Real.cosh ℓ * Real.sqrt (-G.cofactor 1 1) * Real.sqrt (-G.det)))
        (Real.sinh ℓ / Real.cosh ℓ) := by
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  · rw [prism_sqrt_c00_c11 h]
    field_simp [(Real.cosh_pos ℓ).ne', (Real.sqrt_pos.mpr hc00).ne',
      (Real.sqrt_pos.mpr hc11).ne', hdet.ne', h.det_neg.ne]
    rw [Real.sq_sqrt hc11.le]
    linear_combination -prism_dual_lin_02 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅)
      (θ₆ := θ₆) h.sinh_pos.ne'
  · rw [prism_sqrt_c00_c11 h]
    field_simp [(Real.cosh_pos ℓ).ne', (Real.sqrt_pos.mpr hc00).ne',
      (Real.sqrt_pos.mpr hc11).ne', (Real.sqrt_pos.mpr hdet).ne', hdet.ne', h.det_neg.ne]
    rw [Real.sq_sqrt hdet.le]; field_simp [h.det_neg.ne]
  · ring

/-- Exact formulas for `1 - ‖V_k‖²` for all eight Klein vertices. -/
theorem one_sub_norm_sq_prismKleinVertex_eq {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let V := prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    1 - ‖V 0‖ ^ 2 = 1 ∧
    1 - ‖V 1‖ ^ 2 = 1 / Real.cosh ℓ ^ 2 ∧
    1 - ‖V 2‖ ^ 2 = Real.sinh ℓ ^ 2 * Real.sin θ₂ ^ 2 / (-G.cofactor 1 1) ∧
    1 - ‖V 3‖ ^ 2 = Real.sinh ℓ ^ 2 * Real.sin θ₆ ^ 2 / (Real.cosh ℓ ^ 2 * (-G.cofactor 1 1)) ∧
    1 - ‖V 4‖ ^ 2 = Real.sinh ℓ ^ 2 * Real.sin θ₃ ^ 2 / (-G.cofactor 0 0) ∧
    1 - ‖V 5‖ ^ 2 = Real.sinh ℓ ^ 2 * Real.sin θ₅ ^ 2 / (Real.cosh ℓ ^ 2 * (-G.cofactor 0 0)) ∧
    1 - ‖V 6‖ ^ 2 = Real.sinh ℓ ^ 2 * G.cofactor 3 3 / (-G.det) ∧
    1 - ‖V 7‖ ^ 2 = Real.sinh ℓ ^ 2 * G.cofactor 2 2 / (Real.cosh ℓ ^ 2 * (-G.det)) := by
  have hcl : Real.cosh ℓ ≠ 0 := (Real.cosh_pos ℓ).ne'
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hch := Real.cosh_sq_sub_sinh_sq ℓ
  have hcs_sq : ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) ^ 2 +
      (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
        Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) ^ 2 = 1 := by
    rw [← cos_prismMu h, ← sin_prismMu h]; linear_combination Real.sin_sq_add_cos_sq _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [norm_sq_vec3]; ring
  · dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [norm_sq_vec3]
    field_simp [hcl]; linear_combination hch
  · dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [norm_sq_vec3]
    have hfac : ∀ a c : ℝ,
        (a + 0 * c) ^ 2 + (0 * (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
          Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
            (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1))) ^ 2 +
        (0 * (Real.sinh ℓ / Real.cosh ℓ)) ^ 2 = a ^ 2 := fun _ _ ↦ by ring
    rw [hfac, div_pow, Real.sq_sqrt hc11.le, sub_eq_iff_eq_add, ← add_div, eq_div_iff hc11.ne',
      one_mul]
    linear_combination prism_neg_c11_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  · dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [norm_sq_vec3]
    have hfac : ∀ a c z : ℝ,
        (a + 0 * c) ^ 2 + (0 * (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
          Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
            (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1))) ^ 2 + (1 * z) ^ 2 =
        a ^ 2 + z ^ 2 := fun _ _ _ ↦ by ring
    rw [hfac, div_pow, mul_pow, Real.sq_sqrt hc11.le, div_pow,
      eq_div_iff (mul_ne_zero (pow_ne_zero 2 hcl) hc11.ne'), sub_mul, one_mul, add_mul,
      div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hcl) hc11.ne'), div_mul_eq_mul_div,
      mul_comm (Real.sinh ℓ ^ 2), mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hcl)]
    linear_combination (prism_neg_c11_eq_b0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) +
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) * hch
  · dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [norm_sq_vec3]
    have hfac : ∀ u v c : ℝ,
        (0 + c * u) ^ 2 + (c * v) ^ 2 + (0 * (Real.sinh ℓ / Real.cosh ℓ)) ^ 2 =
        c ^ 2 * (u ^ 2 + v ^ 2) := fun _ _ _ ↦ by ring
    rw [hfac, hcs_sq, mul_one, div_pow, Real.sq_sqrt hc00.le]
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hc00.ne', one_mul]
    linear_combination prism_neg_c00_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  · dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [norm_sq_vec3]
    have hfac : ∀ u v c z : ℝ,
        (0 + c * u) ^ 2 + (c * v) ^ 2 + (1 * z) ^ 2 = c ^ 2 * (u ^ 2 + v ^ 2) + z ^ 2 :=
      fun _ _ _ _ ↦ by ring
    rw [hfac, hcs_sq, mul_one, div_pow, mul_pow, Real.sq_sqrt hc00.le, div_pow,
      eq_div_iff (mul_ne_zero (pow_ne_zero 2 hcl) hc00.ne'), sub_mul, one_mul, add_mul,
      div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hcl) hc00.ne'), div_mul_eq_mul_div,
      mul_comm (Real.sinh ℓ ^ 2), mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hcl)]
    linear_combination (prism_neg_c00_eq_b1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) +
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) * hch
  · rw [prismKleinVertex_six_eq h, norm_sq_vec3]
    have hj13 := Matrix.jacobi_unitDiagSymm4_one_three (-Real.cos θ₁) (-Real.cos θ₂)
      (-Real.cos θ₆) (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
    rw [← prismGramMatrix_def] at hj13
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, div_pow, mul_pow,
      Real.sq_sqrt hc11.le, Real.sq_sqrt hdet.le]
    refine mul_right_cancel₀ (mul_ne_zero hc11.ne' hdet.ne') ?_
    have hclear1 : ∀ x y c d : ℝ, c ≠ 0 → d ≠ 0 →
        (1 - (x / c + y / (c * d))) * (c * d) = c * d - x * d - y :=
      fun _ _ _ _ hc hd ↦ by field_simp [hc, hd]; ring
    have hclear2 : ∀ z c d : ℝ, d ≠ 0 → (z / d) * (c * d) = z * c :=
      fun _ _ _ hd ↦ by field_simp [hd]
    rw [hclear1 _ _ _ _ hc11.ne' hdet.ne', hclear2 _ _ _ hdet.ne']
    linear_combination -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det *
        (prism_neg_c11_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) +
      Real.sinh ℓ ^ 2 * (hj13 - (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sin_sq_add_cos_sq θ₂)
  · rw [prismKleinVertex_seven_eq h, norm_sq_vec3]
    have hj12 := Matrix.jacobi_unitDiagSymm4_one_two (-Real.cos θ₁) (-Real.cos θ₂)
      (-Real.cos θ₆) (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
    rw [← prismGramMatrix_def] at hj12
    simp only [div_pow, mul_pow, Real.sq_sqrt hc11.le, Real.sq_sqrt hdet.le]
    have hcl2 : Real.cosh ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hcl
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hcl2 hc11.ne') hdet.ne') ?_
    have hclear1 : ∀ x y w k c d : ℝ, k ≠ 0 → c ≠ 0 → d ≠ 0 →
        (1 - (x / (k * c) + y / (k * c * d) + w / k)) * (k * c * d) =
          k * c * d - x * d - y - w * c * d :=
      fun _ _ _ _ _ _ hk hc hd ↦ by field_simp [hk, hc, hd]; ring
    have hclear2 : ∀ z k c d : ℝ, k ≠ 0 → d ≠ 0 → (z / (k * d)) * (k * c * d) = z * c :=
      fun _ _ _ _ hk hd ↦ by field_simp [hk, hd]
    rw [hclear1 _ _ _ _ _ _ hcl2 hc11.ne' hdet.ne', hclear2 _ _ _ _ hcl2 hdet.ne']
    linear_combination -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det *
        (prism_neg_c11_eq_b0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ +
          (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) * hch) +
      Real.sinh ℓ ^ 2 * (hj12 - (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sin_sq_add_cos_sq θ₆)

theorem one_sub_norm_sq_prismKleinVertex {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 8) :
    0 < 1 - ‖prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k‖ ^ 2 := by
  have heq := one_sub_norm_sq_prismKleinVertex_eq h
  have hcl : 0 < Real.cosh ℓ := Real.cosh_pos ℓ
  have hsl : 0 < Real.sinh ℓ := h.sinh_pos
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hsin2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi h.2.1.1 h.2.1.2
  have hsin3 : 0 < Real.sin θ₃ := Real.sin_pos_of_pos_of_lt_pi h.2.2.1.1 h.2.2.1.2
  have hsin5 : 0 < Real.sin θ₅ := Real.sin_pos_of_pos_of_lt_pi h.2.2.2.1.1 h.2.2.2.1.2
  have hsin6 : 0 < Real.sin θ₆ := Real.sin_pos_of_pos_of_lt_pi h.2.2.2.2.1.1 h.2.2.2.2.1.2
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [heq.1]; positivity
  · rw [heq.2.1]; positivity
  · rw [heq.2.2.1]; positivity
  · rw [heq.2.2.2.1]; positivity
  · rw [heq.2.2.2.2.1]; positivity
  · rw [heq.2.2.2.2.2.1]; positivity
  · rw [heq.2.2.2.2.2.2.1]; exact div_pos (mul_pos (sq_pos_of_pos hsl) h.c33_pos) hdet
  · rw [heq.2.2.2.2.2.2.2]
    exact div_pos (mul_pos (sq_pos_of_pos hsl) h.c22_pos) (mul_pos (sq_pos_of_pos hcl) hdet)

theorem norm_prismKleinVertex_lt_one {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 8) :
    ‖prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k‖ < 1 := by
  have h1 := one_sub_norm_sq_prismKleinVertex h k
  nlinarith [norm_nonneg (prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k)]

/-- Hyperboloid lift of the eight vertices of the canonical hyperbolic quadrilateral prism. -/
noncomputable def prismVertex {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 8) :
    hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  (hyperboloidToKlein (E := EuclideanSpace ℝ (Fin 3))).symm
    ⟨prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k,
      by rw [Metric.mem_ball, dist_zero_right]; exact norm_prismKleinVertex_lt_one h k⟩

@[simp] lemma kleinCoord_prismVertex {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 8) :
    kleinCoord (prismVertex h k) = prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k := by
  rw [kleinCoord_eq_hyperboloidToKlein, prismVertex]
  exact congrArg (fun x : KleinBall (EuclideanSpace ℝ (Fin 3)) ↦ x.toBall.1)
    ((hyperboloidToKlein (E := EuclideanSpace ℝ (Fin 3))).apply_symm_apply _)

/-- The compact Beltrami–Klein polyhedral region of the canonical hyperbolic quadrilateral prism. -/
noncomputable def prismKleinRegion (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋂ i : Fin 4, kleinHalfSpace (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i)) ∩
  (⋂ k : Fin 2, kleinHalfSpace (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k))

lemma mem_prismKleinRegion_iff {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ↔
      (∀ i : Fin 4, lorentzForm (1, x) (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i) ≤ 0) ∧
      (∀ k : Fin 2, lorentzForm (1, x) (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k) ≤ 0) := by
  simp [prismKleinRegion, kleinHalfSpace_def]

/-- The hyperbolic volume of a compact hyperbolic quadrilateral prism. -/
noncomputable def prismVolume (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) : ℝ :=
  (kleinVolumeMeasure 3).real (prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)

lemma prismVolume_def (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    prismVolume θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      (kleinVolumeMeasure 3).real (prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) := rfl

/-- Exact `cosh` of the hyperbolic distance between two Klein-ball lifts. -/
lemma cosh_hyperboloidDist_eq_klein {p q : hyperboloid (EuclideanSpace ℝ (Fin 3))} :
    Real.cosh (hyperboloidDist p q) =
      (1 - @inner ℝ _ _ (kleinCoord p) (kleinCoord q)) /
        Real.sqrt ((1 - ‖kleinCoord p‖ ^ 2) * (1 - ‖kleinCoord q‖ ^ 2)) := by
  have hp1 : 0 < (p : ℝ × EuclideanSpace ℝ (Fin 3)).1 := time_pos p
  have hq1 : 0 < (q : ℝ × EuclideanSpace ℝ (Fin 3)).1 := time_pos q
  rw [cosh_hyperboloidDist, lorentzForm_apply, one_sub_norm_kleinCoord_sq p,
    one_sub_norm_kleinCoord_sq q, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), Real.sqrt_inv,
    Real.sqrt_inv, Real.sqrt_sq hp1.le, Real.sqrt_sq hq1.le, kleinCoord_def, kleinCoord_def,
    inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply, star_trivial]; field_simp [hp1.ne', hq1.ne']; ring

private lemma eq_of_cosh_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Real.cosh a = Real.cosh b) : a = b := by
  have h1 := congr_arg Real.arcosh h
  rwa [Real.arcosh_cosh ha, Real.arcosh_cosh hb] at h1

/-- Incidence of all eight prism vertices against all six face hyperplanes. -/
theorem prismKleinVertex_incidence {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let V := prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let n := prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let u := prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    (lorentzForm (1, V 0) (n 0) < 0 ∧ lorentzForm (1, V 1) (n 0) < 0 ∧
     lorentzForm (1, V 2) (n 0) = 0 ∧ lorentzForm (1, V 3) (n 0) = 0 ∧
     lorentzForm (1, V 4) (n 0) < 0 ∧ lorentzForm (1, V 5) (n 0) < 0 ∧
     lorentzForm (1, V 6) (n 0) = 0 ∧ lorentzForm (1, V 7) (n 0) = 0) ∧
    (lorentzForm (1, V 0) (n 1) < 0 ∧ lorentzForm (1, V 1) (n 1) < 0 ∧
     lorentzForm (1, V 2) (n 1) < 0 ∧ lorentzForm (1, V 3) (n 1) < 0 ∧
     lorentzForm (1, V 4) (n 1) = 0 ∧ lorentzForm (1, V 5) (n 1) = 0 ∧
     lorentzForm (1, V 6) (n 1) = 0 ∧ lorentzForm (1, V 7) (n 1) = 0) ∧
    (lorentzForm (1, V 0) (n 2) = 0 ∧ lorentzForm (1, V 1) (n 2) < 0 ∧
     lorentzForm (1, V 2) (n 2) = 0 ∧ lorentzForm (1, V 3) (n 2) < 0 ∧
     lorentzForm (1, V 4) (n 2) = 0 ∧ lorentzForm (1, V 5) (n 2) < 0 ∧
     lorentzForm (1, V 6) (n 2) = 0 ∧ lorentzForm (1, V 7) (n 2) < 0) ∧
    (lorentzForm (1, V 0) (n 3) < 0 ∧ lorentzForm (1, V 1) (n 3) = 0 ∧
     lorentzForm (1, V 2) (n 3) < 0 ∧ lorentzForm (1, V 3) (n 3) = 0 ∧
     lorentzForm (1, V 4) (n 3) < 0 ∧ lorentzForm (1, V 5) (n 3) = 0 ∧
     lorentzForm (1, V 6) (n 3) < 0 ∧ lorentzForm (1, V 7) (n 3) = 0) ∧
    (lorentzForm (1, V 0) (u 0) = 0 ∧ lorentzForm (1, V 1) (u 0) = 0 ∧
     lorentzForm (1, V 2) (u 0) < 0 ∧ lorentzForm (1, V 3) (u 0) < 0 ∧
     lorentzForm (1, V 4) (u 0) = 0 ∧ lorentzForm (1, V 5) (u 0) = 0 ∧
     lorentzForm (1, V 6) (u 0) < 0 ∧ lorentzForm (1, V 7) (u 0) < 0) ∧
    (lorentzForm (1, V 0) (u 1) = 0 ∧ lorentzForm (1, V 1) (u 1) = 0 ∧
     lorentzForm (1, V 2) (u 1) = 0 ∧ lorentzForm (1, V 3) (u 1) = 0 ∧
     lorentzForm (1, V 4) (u 1) < 0 ∧ lorentzForm (1, V 5) (u 1) < 0 ∧
     lorentzForm (1, V 6) (u 1) < 0 ∧ lorentzForm (1, V 7) (u 1) < 0) := by
  have hsl : 0 < Real.sinh ℓ := h.sinh_pos
  have hcl : 0 < Real.cosh ℓ := Real.cosh_pos ℓ
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hs0 : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) :=
    Real.sqrt_pos.mpr hc00
  have hs1 : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) :=
    Real.sqrt_pos.mpr hc11
  have hsmu : 0 < Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
      Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
    rw [← sin_prismMu h]
    exact Real.sin_pos_of_pos_of_lt_pi (prismMu_mem_Ioo h).1 (prismMu_mem_Ioo h).2
  have ht0 := h.t0_pos; have ht1 := h.t1_pos; have hb0 := h.b0_pos; have hb1 := h.b1_pos
  have h03 := h.c03_pos; have h02 := h.c02_pos; have h13 := h.c13_pos; have h12 := h.c12_pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    dsimp only [prismKleinVertex, prismVertexCoords]
  · rw [lorentzForm_prismBasis_n0 h]; simp only [zero_mul, add_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ht0) hsl
  · rw [lorentzForm_prismBasis_n0 h]; simp only [zero_mul, add_zero, one_mul, zero_add]
    rw [show _ - _ = -(Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / Real.cosh ℓ by ring]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hb0) hcl) hsl
  · rw [lorentzForm_prismBasis_n0 h]; field_simp [hsl.ne', hs1.ne']; ring
  · rw [lorentzForm_prismBasis_n0 h]; field_simp [hsl.ne', hcl.ne', hs1.ne']; ring
  · rw [lorentzForm_prismBasis_n0 h]
    have hval : (0 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
        (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) /
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
          ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) +
        0 * ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) -
          (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / Real.cosh ℓ) -
        (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆)) / Real.sinh ℓ =
        -(Real.sinh ℓ * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3) /
          (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) := by
      rw [div_eq_div_iff hsl.ne' hc00.ne']
      field_simp [hcl.ne', hs0.ne']; rw [Real.sq_sqrt hc00.le]
      linear_combination Real.cosh ℓ * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prism_linear_comb_c03 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    rw [hval]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hsl h03)) hc00
  · rw [lorentzForm_prismBasis_n0 h]
    have hval : (0 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
        (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) /
          (Real.cosh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) *
          ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) +
        1 * ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) -
          (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / Real.cosh ℓ) -
        (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆)) / Real.sinh ℓ =
        -(Real.sinh ℓ * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2) /
          (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) := by
      rw [div_eq_div_iff hsl.ne' (mul_ne_zero hcl.ne' hc00.ne')]
      field_simp [hcl.ne', hs0.ne']; rw [Real.sq_sqrt hc00.le]
      linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prism_linear_comb_c02 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    rw [hval]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hsl h02)) (mul_pos hcl hc00)
  · rw [lorentzForm_prismBasis_n0 h]
    have hid := prism_dual_lin_03 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆) hsl.ne'
    set D := -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det
    field_simp [hsl.ne', hcl.ne', hs0.ne', hdet.ne']; rw [Real.sq_sqrt hc11.le]
    linear_combination Real.cosh ℓ * hid
  · rw [lorentzForm_prismBasis_n0 h]
    have hid := prism_dual_lin_02 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆) hsl.ne'
    set D := -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det
    field_simp [hsl.ne', hcl.ne', hs0.ne', hdet.ne']; rw [Real.sq_sqrt hc11.le]
    linear_combination hid
  -- Face n1
  · rw [lorentzForm_prismBasis_n1 h]; simp only [zero_mul, add_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ht1) hsl
  · rw [lorentzForm_prismBasis_n1 h]; simp only [zero_mul, add_zero, one_mul, zero_add]
    rw [show _ - _ = -(Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / Real.cosh ℓ by ring]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hb1) hcl) hsl
  · rw [lorentzForm_prismBasis_n1 h]
    have hval : ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) /
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
          ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) +
        0 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) +
        0 * ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) -
          (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / Real.cosh ℓ) -
        (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅)) / Real.sinh ℓ =
        -(Real.sinh ℓ * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3) /
          (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
      rw [div_eq_div_iff hsl.ne' hc11.ne']
      field_simp [hcl.ne', hs1.ne']; rw [Real.sq_sqrt hc11.le]
      linear_combination Real.cosh ℓ * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
        (prism_linear_comb_c13 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    rw [hval]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hsl h13)) hc11
  · rw [lorentzForm_prismBasis_n1 h]
    have hval : ((Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) /
          (Real.cosh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) *
          ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) +
        0 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) +
        1 * ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) -
          (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / Real.cosh ℓ) -
        (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅)) / Real.sinh ℓ =
        -(Real.sinh ℓ * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2) /
          (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) := by
      rw [div_eq_div_iff hsl.ne' (mul_ne_zero hcl.ne' hc11.ne')]
      field_simp [hcl.ne', hs1.ne']; rw [Real.sq_sqrt hc11.le]
      linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
        (prism_linear_comb_c12 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    rw [hval]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hsl h12)) (mul_pos hcl hc11)
  · rw [lorentzForm_prismBasis_n1 h]; field_simp [hsl.ne', hs0.ne']; ring
  · rw [lorentzForm_prismBasis_n1 h]; field_simp [hsl.ne', hcl.ne', hs0.ne']; ring
  · rw [lorentzForm_prismBasis_n1 h]
    have hid := prism_dual_lin_13 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆) hsl.ne'
    set D := -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det
    field_simp [hsl.ne', hcl.ne', hs1.ne', hdet.ne']; rw [Real.sq_sqrt hc00.le]
    linear_combination Real.cosh ℓ * hid
  · rw [lorentzForm_prismBasis_n1 h]
    have hid := prism_dual_lin_12 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆) hsl.ne'
    set D := -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det
    field_simp [hsl.ne', hcl.ne', hs1.ne', hdet.ne']; rw [Real.sq_sqrt hc00.le]
    linear_combination hid
  -- Faces n2, n3, u0, u1
  all_goals first
    | (rw [lorentzForm_prismBasis_n2]; nlinarith [div_pos hsl hcl])
    | (rw [lorentzForm_prismBasis_n3]; linarith)
    | (rw [lorentzForm_prismBasis_u0]
       first
         | (simp only [neg_zero, zero_mul])
         | exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hsmu)
    | (rw [lorentzForm_prismBasis_u1]
       first
         | (simp only [neg_zero, zero_mul])
         | exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hsmu)

theorem prismKleinVertex_mem_prismKleinRegion {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 8) :
    prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k ∈ prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  have hi := prismKleinVertex_incidence h
  rw [mem_prismKleinRegion_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1]
  · fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [hi.2.2.2.2.1, hi.2.2.2.2.2]

/-- Exact hyperbolic lengths of the six essential edges of the canonical prism. -/
theorem prismVertex_essential_edgeLengths {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    hyperboloidDist (prismVertex h 6) (prismVertex h 7) = prismEdge1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ∧
    hyperboloidDist (prismVertex h 2) (prismVertex h 6) = prismEdge2 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ∧
    hyperboloidDist (prismVertex h 4) (prismVertex h 6) = prismEdge3 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ∧
    hyperboloidDist (prismVertex h 5) (prismVertex h 7) = prismEdge5 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ∧
    hyperboloidDist (prismVertex h 3) (prismVertex h 7) = prismEdge6 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ∧
    hyperboloidDist (prismVertex h 0) (prismVertex h 1) = ℓ := by
  have hcl : 0 < Real.cosh ℓ := Real.cosh_pos ℓ
  have hsl : 0 < Real.sinh ℓ := h.sinh_pos
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hs0 : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) :=
    Real.sqrt_pos.mpr hc00
  have hs1 : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) :=
    Real.sqrt_pos.mpr hc11
  have hsd : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) := Real.sqrt_pos.mpr hdet
  have hch := Real.cosh_sq_sub_sinh_sq ℓ
  have hnorms := one_sub_norm_sq_prismKleinVertex_eq h
  have hsqrt_mul : Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) =
      Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
      Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
    rw [← Real.sqrt_mul hc00.le]; congr 1; ring
  have harsinh : ∀ (p q : hyperboloid (EuclideanSpace ℝ (Fin 3))) (a b c d : ℝ),
      0 < a → 0 < b → 0 < c → 0 < d →
      1 - ‖kleinCoord p‖ ^ 2 = a → 1 - ‖kleinCoord q‖ ^ 2 = b →
      1 - @inner ℝ _ _ (kleinCoord p) (kleinCoord q) = a →
      a * d = b * (d + c ^ 2) →
      hyperboloidDist p q = Real.arsinh (c / Real.sqrt d) := fun p q a b c d ha hb hc hd hp hq
        hdot hrel ↦ by
    have hcsq : Real.cosh (hyperboloidDist p q) ^ 2 = 1 + (c / Real.sqrt d) ^ 2 := by
      rw [cosh_hyperboloidDist_eq_klein, hp, hq, hdot, div_pow, Real.sq_sqrt (mul_pos ha hb).le,
        div_pow, Real.sq_sqrt hd.le]
      field_simp [hb.ne', hd.ne']; linarith
    have hsh : Real.sinh (hyperboloidDist p q) ^ 2 = (c / Real.sqrt d) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (hyperboloidDist p q)]
    have hsh_eq : Real.sinh (hyperboloidDist p q) = c / Real.sqrt d := by
      nlinarith [Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg p q),
        div_pos hc (Real.sqrt_pos.mpr hd)]
    exact Real.sinh_injective (by rw [hsh_eq, Real.sinh_arsinh])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Edge 1: V6 - V7 = prismEdge1
    have hcosh : Real.cosh (hyperboloidDist (prismVertex h 6) (prismVertex h 7)) =
        Real.cosh (prismEdge1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) := by
      rw [cosh_hyperboloidDist_eq_klein, kleinCoord_prismVertex, kleinCoord_prismVertex,
        hnorms.2.2.2.2.2.2.1, hnorms.2.2.2.2.2.2.2, cosh_prismEdge1 h]
      have hden : Real.sqrt ((Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 /
            (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)) *
          (Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 /
            (Real.cosh ℓ ^ 2 * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)))) =
          Real.sinh ℓ ^ 2 * Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
            (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3) /
            (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)) := by
        rw [show (Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 /
              (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)) *
            (Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 /
              (Real.cosh ℓ ^ 2 * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))) =
            (Real.sinh ℓ ^ 2 / (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))) ^ 2 *
              ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
                (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      have hnum : 1 - @inner ℝ _ _ (prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6)
          (prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7) =
          Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 3 /
            (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)) := by
        rw [prismKleinVertex_six_eq h, prismKleinVertex_seven_eq h, inner_vec3]
        field_simp [hcl.ne', hs1.ne', hsd.ne']
        rw [Real.sq_sqrt hc11.le, Real.sq_sqrt hdet.le]
        field_simp [hcl.ne', h.c11_neg.ne, h.det_neg.ne]
        have hcross := Matrix.jacobi_unitDiagSymm4_cross_12_13 (-Real.cos θ₁) (-Real.cos θ₂)
          (-Real.cos θ₆) (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
        rw [← prismGramMatrix_def] at hcross
        have hc11_def : (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 =
            1 - Real.cos θ₂ ^ 2 - Real.cos θ₆ ^ 2 - Real.cosh ℓ ^ 2 -
            2 * Real.cos θ₂ * Real.cos θ₆ * Real.cosh ℓ := by
          rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one]; ring
        linear_combination -Real.sinh ℓ ^ 2 * hcross +
          Real.cosh ℓ * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * (hc11_def - hch) -
          (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * (Real.cos θ₂ * Real.cos θ₆) * hch
      rw [hden, hnum]
      field_simp [hsl.ne', hcl.ne', h.det_neg.ne,
        (Real.sqrt_pos.mpr (mul_pos h.c22_pos h.c33_pos)).ne']
    exact eq_of_cosh_eq_of_nonneg (hyperboloidDist_nonneg _ _) (prismEdge1_pos h).le hcosh
  · -- Edge 2: V2 - V6 = prismEdge2
    refine harsinh (prismVertex h 2) (prismVertex h 6)
      (Real.sinh ℓ ^ 2 * Real.sin θ₂ ^ 2 / (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1))
      (Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 /
        (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))
      ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3)
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3)
      (by rw [← hnorms.2.2.1]; exact one_sub_norm_sq_prismKleinVertex h 2)
      (by rw [← hnorms.2.2.2.2.2.2.1]; exact one_sub_norm_sq_prismKleinVertex h 6)
      h.c13_pos (mul_pos hc11 h.c33_pos)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.1)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.2.2.2.2.1)
      (by rw [kleinCoord_prismVertex, kleinCoord_prismVertex, ← hnorms.2.2.1,
            prismKleinVertex_six_eq h]
          dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]
          rw [inner_vec3, norm_sq_vec3]; ring) ?_
    have hj := Matrix.jacobi_unitDiagSymm4_one_three (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
      (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
    rw [← prismGramMatrix_def] at hj
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hc11.ne' hdet.ne']
    linear_combination Real.sinh ℓ ^ 2 *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 *
      (hj - (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sin_sq_add_cos_sq θ₂)
  · -- Edge 3: V4 - V6 = prismEdge3
    refine harsinh (prismVertex h 4) (prismVertex h 6)
      (Real.sinh ℓ ^ 2 * Real.sin θ₃ ^ 2 / (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0))
      (Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 /
        (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))
      ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3)
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3)
      (by rw [← hnorms.2.2.2.2.1]; exact one_sub_norm_sq_prismKleinVertex h 4)
      (by rw [← hnorms.2.2.2.2.2.2.1]; exact one_sub_norm_sq_prismKleinVertex h 6)
      h.c03_pos (mul_pos hc00 h.c33_pos)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.2.2.1)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.2.2.2.2.1) ?_ ?_
    · rw [kleinCoord_prismVertex, kleinCoord_prismVertex, prismKleinVertex_six_eq h]
      dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [inner_vec3, hsqrt_mul]
      rw [eq_div_iff hc00.ne']
      field_simp [hcl.ne', hs0.ne', hs1.ne', hsd.ne']
      rw [Real.sq_sqrt hc00.le, Real.sq_sqrt hc11.le]
      linear_combination (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) * Real.cosh ℓ *
        ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) * (prism_linear_comb_c13 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) +
          (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
            (prism_neg_c00_eq θ₁ θ₂ θ₃ θ₅ θ₆ ℓ))
    · have hj := Matrix.jacobi_unitDiagSymm4_zero_three (-Real.cos θ₁) (-Real.cos θ₂)
        (-Real.cos θ₆) (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
      rw [← prismGramMatrix_def] at hj
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hc00.ne' hdet.ne']
      linear_combination Real.sinh ℓ ^ 2 *
        (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 3 3 *
        (hj - (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sin_sq_add_cos_sq θ₃)
  · -- Edge 5: V5 - V7 = prismEdge5
    refine harsinh (prismVertex h 5) (prismVertex h 7)
      (Real.sinh ℓ ^ 2 * Real.sin θ₅ ^ 2 /
        (Real.cosh ℓ ^ 2 * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)))
      (Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 /
        (Real.cosh ℓ ^ 2 * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)))
      ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2)
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2)
      (by rw [← hnorms.2.2.2.2.2.1]; exact one_sub_norm_sq_prismKleinVertex h 5)
      (by rw [← hnorms.2.2.2.2.2.2.2]; exact one_sub_norm_sq_prismKleinVertex h 7)
      h.c02_pos (mul_pos hc00 h.c22_pos)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.2.2.2.1)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.2.2.2.2.2) ?_ ?_
    · rw [kleinCoord_prismVertex, kleinCoord_prismVertex, prismKleinVertex_seven_eq h]
      dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [inner_vec3, hsqrt_mul]
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hcl.ne') hc00.ne')]
      field_simp [hcl.ne', hs0.ne', hs1.ne', hsd.ne']
      rw [Real.sq_sqrt hc00.le, Real.sq_sqrt hc11.le]
      linear_combination (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
        ((Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) * (prism_linear_comb_c12 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) +
          (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
            (prism_neg_c00_eq_b1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ +
              (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) * hch))
    · have hj := Matrix.jacobi_unitDiagSymm4_zero_two (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
        (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
      rw [← prismGramMatrix_def] at hj
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hcl.ne') hc00.ne')
          (mul_ne_zero (pow_ne_zero 2 hcl.ne') hdet.ne')]
      linear_combination Real.cosh ℓ ^ 2 * Real.sinh ℓ ^ 2 *
        (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
        (hj - (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sin_sq_add_cos_sq θ₅)
  · -- Edge 6: V3 - V7 = prismEdge6
    refine harsinh (prismVertex h 3) (prismVertex h 7)
      (Real.sinh ℓ ^ 2 * Real.sin θ₆ ^ 2 /
        (Real.cosh ℓ ^ 2 * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)))
      (Real.sinh ℓ ^ 2 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 /
        (Real.cosh ℓ ^ 2 * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)))
      ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2)
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2)
      (by rw [← hnorms.2.2.2.1]; exact one_sub_norm_sq_prismKleinVertex h 3)
      (by rw [← hnorms.2.2.2.2.2.2.2]; exact one_sub_norm_sq_prismKleinVertex h 7)
      h.c12_pos (mul_pos hc11 h.c22_pos)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.2.1)
      (by rw [kleinCoord_prismVertex]; exact hnorms.2.2.2.2.2.2.2)
      (by rw [kleinCoord_prismVertex, kleinCoord_prismVertex, ← hnorms.2.2.2.1,
            prismKleinVertex_seven_eq h]
          dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]
          rw [inner_vec3, norm_sq_vec3]; ring) ?_
    have hj := Matrix.jacobi_unitDiagSymm4_one_two (-Real.cos θ₁) (-Real.cos θ₂) (-Real.cos θ₆)
      (-Real.cos θ₃) (-Real.cos θ₅) (-Real.cosh ℓ)
    rw [← prismGramMatrix_def] at hj
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hcl.ne') hc11.ne')
        (mul_ne_zero (pow_ne_zero 2 hcl.ne') hdet.ne')]
    linear_combination Real.cosh ℓ ^ 2 * Real.sinh ℓ ^ 2 *
      (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) *
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 2 2 *
      (hj - (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det * Real.sin_sq_add_cos_sq θ₆)
  · -- Altitude edge: V0 - V1 = ℓ
    have hcosh : Real.cosh (hyperboloidDist (prismVertex h 0) (prismVertex h 1)) = Real.cosh ℓ := by
      rw [cosh_hyperboloidDist_eq_klein, kleinCoord_prismVertex, kleinCoord_prismVertex,
        hnorms.1, hnorms.2.1]
      dsimp only [prismKleinVertex, prismVertexCoords, prismBasis]; rw [inner_vec3]
      simp only [zero_mul, add_zero, sub_zero, one_mul, one_div, Real.sqrt_inv,
        Real.sqrt_sq hcl.le, div_inv_eq_mul]
    exact eq_of_cosh_eq_of_nonneg (hyperboloidDist_nonneg _ _) h.2.2.2.2.2.1.le hcosh

end CanonicalRealization

end TauCeti.Hyperboloid
