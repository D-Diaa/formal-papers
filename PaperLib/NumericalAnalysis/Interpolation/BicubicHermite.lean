module

public import PaperLib.NumericalAnalysis.Interpolation.CubicHermite

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Two-Dimensional Tensor-Product Bicubic Hermite Grid Interpolation

This module constructs the two-dimensional uniform-grid $16$-term tensor-product bicubic Hermite
interpolant $H_{\Delta x, \Delta y}[V, D_x, D_y, D_{xy}] : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ on Cartesian grid cells $[i \Delta x, (i + 1)\Delta x] \times [j \Delta y,
(j + 1)\Delta y]$ ($\Delta x > 0$, $\Delta y > 0$). We establish commuting one-dimensional
`cubicHermiteInterp` operator factorizations in both coordinate orders, coordinate-slice
$C^1(\mathbb{R})$ regularity, joint continuity on $\mathbb{R} \times \mathbb{R}$, exact nodal
matching of values, first partial derivatives, and mixed cross-derivatives, the exact additive and
skew-gradient decoupling of separable data $V_{i,j} = A_i + B_j$, quantitative two-dimensional
$C^4$ error bounds of order $O(\Delta x^4 + \Delta y^4)$ in value and $O(\Delta x^3 + \Delta y^3)$
in first partial derivatives, exact reproduction of tensor-product cubic polynomials, and the
two-dimensional quartic cell-center sharpness witness.

## Main declarations

- **Bicubic Hermite operator and 2D jet sampling**: `bicubicHermiteInterp`, `sampleGrid2D`,
  `sampleGrid2DDerivX`, `sampleGrid2DDerivY`, `sampleGrid2DDerivXY`, `sampleBicubicHermiteInterp`.
- **Tensor-product factorizations, regularity, and nodal jet matching**:
  `bicubicHermiteInterp_eq_cubicHermiteInterp_y`,
  `bicubicHermiteInterp_eq_cubicHermiteInterp_x`, `bicubicHermiteInterp_add`,
  `bicubicHermiteInterp_smul`, `bicubicHermiteInterp_sub`, `bicubicHermiteInterp_const`,
  `bicubicHermiteInterp_gridNode`, `contDiff_one_bicubicHermiteInterp_fst`,
  `contDiff_one_bicubicHermiteInterp_snd`, `continuous_bicubicHermiteInterp`,
  `deriv_fst_bicubicHermiteInterp_uniformGridNode`,
  `deriv_snd_bicubicHermiteInterp_uniformGridNode`,
  `deriv_fst_bicubicHermiteInterp_gridNode`, `deriv_snd_bicubicHermiteInterp_gridNode`,
  `deriv_fst_deriv_snd_bicubicHermiteInterp_gridNode`,
  `deriv_snd_deriv_fst_bicubicHermiteInterp_gridNode`.
- **Separable streamfunction / potential decomposition and skew-gradient**:
  `bicubicHermiteInterp_separable`, `bicubicHermiteInterp_separable_skewGrad`,
  `hasDerivAt_snd_bicubicHermiteInterp_separable`,
  `hasDerivAt_fst_bicubicHermiteInterp_separable`.
- **Quantitative 2D $C^4$ error bounds and polynomial/quartic witnesses**:
  `abs_sub_sampleBicubicHermiteInterp_le_anisotropic`,
  `abs_deriv_fst_sub_sampleBicubicHermiteInterp_le_anisotropic`,
  `abs_deriv_snd_sub_sampleBicubicHermiteInterp_le_anisotropic`,
  `abs_sub_sampleBicubicHermiteInterp_le`,
  `abs_deriv_fst_sub_sampleBicubicHermiteInterp_le`,
  `abs_deriv_snd_sub_sampleBicubicHermiteInterp_le`,
  `sampleBicubicHermiteInterp_reproduces_mul_cubic`, `quarticBicubicWitness`,
  `sampleBicubicHermiteInterp_quarticBicubicWitness_center`,
  `abs_sub_sampleBicubicHermiteInterp_quarticBicubicWitness_center`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace NumericalAnalysis

section BicubicDefinitionAndFactorization

/-- Uniform-grid two-dimensional $16$-term tensor-product bicubic Hermite interpolant
$H_{\Delta x, \Delta y}[V, D_x, D_y, D_{xy}](p)$ on cell
`(⌊p.1 / dx⌋, ⌊p.2 / dy⌋)` with local coordinates `sx = p.1 / dx - ⌊p.1 / dx⌋` and
`sy = p.2 / dy - ⌊p.2 / dy⌋`. -/
def bicubicHermiteInterp (dx dy : ℝ) (V Dx Dy Dxy : ℤ → ℤ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let i := gridCellIndex dx p.1
  let j := gridCellIndex dy p.2
  let sx := gridLocalCoord dx p.1
  let sy := gridLocalCoord dy p.2
  (hermiteH00 sx * hermiteH00 sy * V i j +
      hermiteH01 sx * hermiteH00 sy * V (i + 1) j +
      hermiteH00 sx * hermiteH01 sy * V i (j + 1) +
      hermiteH01 sx * hermiteH01 sy * V (i + 1) (j + 1)) +
    dx * (hermiteH10 sx * hermiteH00 sy * Dx i j +
      hermiteH11 sx * hermiteH00 sy * Dx (i + 1) j +
      hermiteH10 sx * hermiteH01 sy * Dx i (j + 1) +
      hermiteH11 sx * hermiteH01 sy * Dx (i + 1) (j + 1)) +
    dy * (hermiteH00 sx * hermiteH10 sy * Dy i j +
      hermiteH01 sx * hermiteH10 sy * Dy (i + 1) j +
      hermiteH00 sx * hermiteH11 sy * Dy i (j + 1) +
      hermiteH01 sx * hermiteH11 sy * Dy (i + 1) (j + 1)) +
    dx * dy * (hermiteH10 sx * hermiteH10 sy * Dxy i j +
      hermiteH11 sx * hermiteH10 sy * Dxy (i + 1) j +
      hermiteH10 sx * hermiteH11 sy * Dxy i (j + 1) +
      hermiteH11 sx * hermiteH11 sy * Dxy (i + 1) (j + 1))

lemma bicubicHermiteInterp_def (dx dy : ℝ) (V Dx Dy Dxy : ℤ → ℤ → ℝ) :
    bicubicHermiteInterp dx dy V Dx Dy Dxy = fun p ↦
      let i := gridCellIndex dx p.1
      let j := gridCellIndex dy p.2
      let sx := gridLocalCoord dx p.1
      let sy := gridLocalCoord dy p.2
      (hermiteH00 sx * hermiteH00 sy * V i j +
          hermiteH01 sx * hermiteH00 sy * V (i + 1) j +
          hermiteH00 sx * hermiteH01 sy * V i (j + 1) +
          hermiteH01 sx * hermiteH01 sy * V (i + 1) (j + 1)) +
        dx * (hermiteH10 sx * hermiteH00 sy * Dx i j +
          hermiteH11 sx * hermiteH00 sy * Dx (i + 1) j +
          hermiteH10 sx * hermiteH01 sy * Dx i (j + 1) +
          hermiteH11 sx * hermiteH01 sy * Dx (i + 1) (j + 1)) +
        dy * (hermiteH00 sx * hermiteH10 sy * Dy i j +
          hermiteH01 sx * hermiteH10 sy * Dy (i + 1) j +
          hermiteH00 sx * hermiteH11 sy * Dy i (j + 1) +
          hermiteH01 sx * hermiteH11 sy * Dy (i + 1) (j + 1)) +
        dx * dy * (hermiteH10 sx * hermiteH10 sy * Dxy i j +
          hermiteH11 sx * hermiteH10 sy * Dxy (i + 1) j +
          hermiteH10 sx * hermiteH11 sy * Dxy i (j + 1) +
          hermiteH11 sx * hermiteH11 sy * Dxy (i + 1) (j + 1)) := rfl

@[simp, grind =] lemma bicubicHermiteInterp_apply (dx dy : ℝ) (V Dx Dy Dxy : ℤ → ℤ → ℝ)
    (p : ℝ × ℝ) :
    bicubicHermiteInterp dx dy V Dx Dy Dxy p =
      let i := gridCellIndex dx p.1
      let j := gridCellIndex dy p.2
      let sx := gridLocalCoord dx p.1
      let sy := gridLocalCoord dy p.2
      (hermiteH00 sx * hermiteH00 sy * V i j +
          hermiteH01 sx * hermiteH00 sy * V (i + 1) j +
          hermiteH00 sx * hermiteH01 sy * V i (j + 1) +
          hermiteH01 sx * hermiteH01 sy * V (i + 1) (j + 1)) +
        dx * (hermiteH10 sx * hermiteH00 sy * Dx i j +
          hermiteH11 sx * hermiteH00 sy * Dx (i + 1) j +
          hermiteH10 sx * hermiteH01 sy * Dx i (j + 1) +
          hermiteH11 sx * hermiteH01 sy * Dx (i + 1) (j + 1)) +
        dy * (hermiteH00 sx * hermiteH10 sy * Dy i j +
          hermiteH01 sx * hermiteH10 sy * Dy (i + 1) j +
          hermiteH00 sx * hermiteH11 sy * Dy i (j + 1) +
          hermiteH01 sx * hermiteH11 sy * Dy (i + 1) (j + 1)) +
        dx * dy * (hermiteH10 sx * hermiteH10 sy * Dxy i j +
          hermiteH11 sx * hermiteH10 sy * Dxy (i + 1) j +
          hermiteH10 sx * hermiteH11 sy * Dxy i (j + 1) +
          hermiteH11 sx * hermiteH11 sy * Dxy (i + 1) (j + 1)) := rfl

/-- Nodal value sampling $V^u_{i,j} = u(x_i, y_j)$ on the 2D uniform grid. -/
def sampleGrid2D (dx dy : ℝ) (u : ℝ × ℝ → ℝ) : ℤ → ℤ → ℝ :=
  fun i j ↦ u (uniformGridNode dx i, uniformGridNode dy j)

lemma sampleGrid2D_def (dx dy : ℝ) (u : ℝ × ℝ → ℝ) :
    sampleGrid2D dx dy u = fun i j ↦ u (uniformGridNode dx i, uniformGridNode dy j) := rfl

@[simp, grind =] lemma sampleGrid2D_apply (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (i j : ℤ) :
    sampleGrid2D dx dy u i j = u (uniformGridNode dx i, uniformGridNode dy j) := rfl

/-- Nodal $x$-partial-derivative sampling $(D_x^u)_{i,j} = \partial_x u(x_i, y_j)$ on the 2D
uniform grid. -/
def sampleGrid2DDerivX (dx dy : ℝ) (u : ℝ × ℝ → ℝ) : ℤ → ℤ → ℝ :=
  fun i j ↦ deriv (fun x' ↦ u (x', uniformGridNode dy j)) (uniformGridNode dx i)

lemma sampleGrid2DDerivX_def (dx dy : ℝ) (u : ℝ × ℝ → ℝ) :
    sampleGrid2DDerivX dx dy u =
      fun i j ↦ deriv (fun x' ↦ u (x', uniformGridNode dy j)) (uniformGridNode dx i) := rfl

@[simp, grind =] lemma sampleGrid2DDerivX_apply (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (i j : ℤ) :
    sampleGrid2DDerivX dx dy u i j =
      deriv (fun x' ↦ u (x', uniformGridNode dy j)) (uniformGridNode dx i) := rfl

/-- Nodal $y$-partial-derivative sampling $(D_y^u)_{i,j} = \partial_y u(x_i, y_j)$ on the 2D
uniform grid. -/
def sampleGrid2DDerivY (dx dy : ℝ) (u : ℝ × ℝ → ℝ) : ℤ → ℤ → ℝ :=
  fun i j ↦ deriv (fun y' ↦ u (uniformGridNode dx i, y')) (uniformGridNode dy j)

lemma sampleGrid2DDerivY_def (dx dy : ℝ) (u : ℝ × ℝ → ℝ) :
    sampleGrid2DDerivY dx dy u =
      fun i j ↦ deriv (fun y' ↦ u (uniformGridNode dx i, y')) (uniformGridNode dy j) := rfl

@[simp, grind =] lemma sampleGrid2DDerivY_apply (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (i j : ℤ) :
    sampleGrid2DDerivY dx dy u i j =
      deriv (fun y' ↦ u (uniformGridNode dx i, y')) (uniformGridNode dy j) := rfl

/-- Nodal mixed cross-derivative sampling $(D_{xy}^u)_{i,j} = \partial_x(\partial_y u)(x_i, y_j)$
on the 2D uniform grid. -/
def sampleGrid2DDerivXY (dx dy : ℝ) (u : ℝ × ℝ → ℝ) : ℤ → ℤ → ℝ :=
  fun i j ↦ deriv (fun x' ↦ deriv (fun y' ↦ u (x', y')) (uniformGridNode dy j))
    (uniformGridNode dx i)

lemma sampleGrid2DDerivXY_def (dx dy : ℝ) (u : ℝ × ℝ → ℝ) :
    sampleGrid2DDerivXY dx dy u = fun i j ↦
      deriv (fun x' ↦ deriv (fun y' ↦ u (x', y')) (uniformGridNode dy j))
        (uniformGridNode dx i) := rfl

@[simp, grind =] lemma sampleGrid2DDerivXY_apply (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (i j : ℤ) :
    sampleGrid2DDerivXY dx dy u i j =
      deriv (fun x' ↦ deriv (fun y' ↦ u (x', y')) (uniformGridNode dy j))
        (uniformGridNode dx i) := rfl

/-- Canonical bicubic Hermite interpolant $H_{\Delta x, \Delta y}[u]$ obtained by sampling values,
first partial derivatives, and mixed cross-derivatives of $u : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ at the 2D uniform grid nodes. -/
def sampleBicubicHermiteInterp (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  bicubicHermiteInterp dx dy (sampleGrid2D dx dy u) (sampleGrid2DDerivX dx dy u)
    (sampleGrid2DDerivY dx dy u) (sampleGrid2DDerivXY dx dy u) p

lemma sampleBicubicHermiteInterp_def (dx dy : ℝ) (u : ℝ × ℝ → ℝ) :
    sampleBicubicHermiteInterp dx dy u =
      bicubicHermiteInterp dx dy (sampleGrid2D dx dy u) (sampleGrid2DDerivX dx dy u)
        (sampleGrid2DDerivY dx dy u) (sampleGrid2DDerivXY dx dy u) := rfl

@[simp, grind =] lemma sampleBicubicHermiteInterp_apply (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    sampleBicubicHermiteInterp dx dy u p =
      bicubicHermiteInterp dx dy (sampleGrid2D dx dy u) (sampleGrid2DDerivX dx dy u)
        (sampleGrid2DDerivY dx dy u) (sampleGrid2DDerivXY dx dy u) p := rfl

/-- Tensor-product factorization of `bicubicHermiteInterp` as outer $y$-interpolation applied to
1D $x$-interpolated grid rows. -/
theorem bicubicHermiteInterp_eq_cubicHermiteInterp_y (dx dy : ℝ) (V Dx Dy Dxy : ℤ → ℤ → ℝ)
    (x y : ℝ) :
    bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y) =
      cubicHermiteInterp dy
        (fun m ↦ cubicHermiteInterp dx (fun k ↦ V k m) (fun k ↦ Dx k m) x)
        (fun m ↦ cubicHermiteInterp dx (fun k ↦ Dy k m) (fun k ↦ Dxy k m) x) y := by
  simp only [bicubicHermiteInterp_apply, cubicHermiteInterp_apply]; ring

/-- Tensor-product factorization of `bicubicHermiteInterp` as outer $x$-interpolation applied to
1D $y$-interpolated grid columns. -/
theorem bicubicHermiteInterp_eq_cubicHermiteInterp_x (dx dy : ℝ) (V Dx Dy Dxy : ℤ → ℤ → ℝ)
    (x y : ℝ) :
    bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y) =
      cubicHermiteInterp dx
        (fun k ↦ cubicHermiteInterp dy (V k) (Dy k) y)
        (fun k ↦ cubicHermiteInterp dy (Dx k) (Dxy k) y) x := by
  simp only [bicubicHermiteInterp_apply, cubicHermiteInterp_apply]; ring

/-- Additivity of `bicubicHermiteInterp` in the nodal jet quadruple `(V, Dx, Dy, Dxy)`. -/
theorem bicubicHermiteInterp_add (dx dy : ℝ) (V₁ Dx₁ Dy₁ Dxy₁ V₂ Dx₂ Dy₂ Dxy₂ : ℤ → ℤ → ℝ)
    (p : ℝ × ℝ) :
    bicubicHermiteInterp dx dy (V₁ + V₂) (Dx₁ + Dx₂) (Dy₁ + Dy₂) (Dxy₁ + Dxy₂) p =
      bicubicHermiteInterp dx dy V₁ Dx₁ Dy₁ Dxy₁ p +
        bicubicHermiteInterp dx dy V₂ Dx₂ Dy₂ Dxy₂ p := by
  simp only [bicubicHermiteInterp_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `bicubicHermiteInterp` in `(V, Dx, Dy, Dxy)`. -/
theorem bicubicHermiteInterp_smul (dx dy c : ℝ) (V Dx Dy Dxy : ℤ → ℤ → ℝ) (p : ℝ × ℝ) :
    bicubicHermiteInterp dx dy (c • V) (c • Dx) (c • Dy) (c • Dxy) p =
      c * bicubicHermiteInterp dx dy V Dx Dy Dxy p := by
  simp only [bicubicHermiteInterp_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Subtraction compatibility of `bicubicHermiteInterp` in `(V, Dx, Dy, Dxy)`. -/
theorem bicubicHermiteInterp_sub (dx dy : ℝ) (V₁ Dx₁ Dy₁ Dxy₁ V₂ Dx₂ Dy₂ Dxy₂ : ℤ → ℤ → ℝ)
    (p : ℝ × ℝ) :
    bicubicHermiteInterp dx dy (V₁ - V₂) (Dx₁ - Dx₂) (Dy₁ - Dy₂) (Dxy₁ - Dxy₂) p =
      bicubicHermiteInterp dx dy V₁ Dx₁ Dy₁ Dxy₁ p -
        bicubicHermiteInterp dx dy V₂ Dx₂ Dy₂ Dxy₂ p := by
  simp only [bicubicHermiteInterp_apply, Pi.sub_apply]; ring

/-- Zero preservation: when values and derivative arrays vanish, `bicubicHermiteInterp` is zero. -/
theorem bicubicHermiteInterp_zero (dx dy : ℝ) (p : ℝ × ℝ) :
    bicubicHermiteInterp dx dy 0 0 0 0 p = 0 := by
  simp [bicubicHermiteInterp_apply]

/-- Constant preservation: when `V` is constant `c` and all derivative arrays vanish,
`bicubicHermiteInterp` evaluates identically to `c`. -/
theorem bicubicHermiteInterp_const (dx dy c : ℝ) (p : ℝ × ℝ) :
    bicubicHermiteInterp dx dy (fun _ _ ↦ c) 0 0 0 p = c := by
  rcases p with ⟨x, y⟩
  rw [bicubicHermiteInterp_eq_cubicHermiteInterp_y]
  have h1 : (fun m : ℤ ↦ cubicHermiteInterp dx (fun _ ↦ c) (fun k ↦ (0 : ℤ → ℤ → ℝ) k m) x) =
      fun _ ↦ c := by
    ext m; exact cubicHermiteInterp_const dx c x
  have h2 : (fun m : ℤ ↦ cubicHermiteInterp dx (fun k ↦ (0 : ℤ → ℤ → ℝ) k m)
      (fun k ↦ (0 : ℤ → ℤ → ℝ) k m) x) = 0 := by
    ext m; exact cubicHermiteInterp_zero dx x
  rw [h1, h2, cubicHermiteInterp_const]

/-- Nodal evaluation of `bicubicHermiteInterp` at every 2D grid node
`(uniformGridNode dx i, uniformGridNode dy j)` whenever `dx ≠ 0` and `dy ≠ 0`. -/
theorem bicubicHermiteInterp_gridNode {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (i j : ℤ) :
    bicubicHermiteInterp dx dy V Dx Dy Dxy (uniformGridNode dx i, uniformGridNode dy j) =
      V i j := by
  rw [bicubicHermiteInterp_eq_cubicHermiteInterp_y,
    cubicHermiteInterp_uniformGridNode hdy, cubicHermiteInterp_uniformGridNode hdx]

/-- Coordinate $C^1(\mathbb{R})$ smoothness of `x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)`
for any `0 < dx` and fixed `y : ℝ`. -/
theorem contDiff_one_bicubicHermiteInterp_fst {dx : ℝ} (hdx : 0 < dx) (dy : ℝ)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (y : ℝ) :
    ContDiff ℝ 1 (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) := by
  have hfun : (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) =
      cubicHermiteInterp dx (fun k ↦ cubicHermiteInterp dy (V k) (Dy k) y)
        (fun k ↦ cubicHermiteInterp dy (Dx k) (Dxy k) y) := by
    ext x'; exact bicubicHermiteInterp_eq_cubicHermiteInterp_x dx dy V Dx Dy Dxy x' y
  rw [hfun]; exact contDiff_one_cubicHermiteInterp hdx _ _

/-- Coordinate $C^1(\mathbb{R})$ smoothness of `y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')`
for any `0 < dy` and fixed `x : ℝ`. -/
theorem contDiff_one_bicubicHermiteInterp_snd (dx : ℝ) {dy : ℝ} (hdy : 0 < dy)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (x : ℝ) :
    ContDiff ℝ 1 (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) := by
  have hfun : (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) =
      cubicHermiteInterp dy
        (fun m ↦ cubicHermiteInterp dx (fun k ↦ V k m) (fun k ↦ Dx k m) x)
        (fun m ↦ cubicHermiteInterp dx (fun k ↦ Dy k m) (fun k ↦ Dxy k m) x) := by
    ext y'; exact bicubicHermiteInterp_eq_cubicHermiteInterp_y dx dy V Dx Dy Dxy x y'
  rw [hfun]; exact contDiff_one_cubicHermiteInterp hdy _ _

/-- Joint continuity of `bicubicHermiteInterp dx dy V Dx Dy Dxy` on `ℝ × ℝ` when `0 < dx` and
`0 < dy`. -/
theorem continuous_bicubicHermiteInterp {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) :
    Continuous (bicubicHermiteInterp dx dy V Dx Dy Dxy) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  let Vx : ℤ → ℝ → ℝ := fun m x ↦ cubicHermiteInterp dx (fun k ↦ V k m) (fun k ↦ Dx k m) x
  let Dyx : ℤ → ℝ → ℝ := fun m x ↦ cubicHermiteInterp dx (fun k ↦ Dy k m) (fun k ↦ Dxy k m) x
  let strip : ℤ → ℝ × ℝ → ℝ := fun m q ↦
    let sy := (q.2 - uniformGridNode dy m) / dy
    hermiteH00 sy * Vx m q.1 + hermiteH10 sy * (dy * Dyx m q.1) +
      hermiteH01 sy * Vx (m + 1) q.1 + hermiteH11 sy * (dy * Dyx (m + 1) q.1)
  have hstrip_cont : ∀ m : ℤ, Continuous (strip m) := by
    intro m
    have hV0 : Continuous (fun q : ℝ × ℝ ↦ Vx m q.1) :=
      (continuous_cubicHermiteInterp hdx (fun k ↦ V k m) (fun k ↦ Dx k m)).comp continuous_fst
    have hV1 : Continuous (fun q : ℝ × ℝ ↦ Vx (m + 1) q.1) :=
      (continuous_cubicHermiteInterp hdx (fun k ↦ V k (m + 1))
        (fun k ↦ Dx k (m + 1))).comp continuous_fst
    have hD0 : Continuous (fun q : ℝ × ℝ ↦ Dyx m q.1) :=
      (continuous_cubicHermiteInterp hdx (fun k ↦ Dy k m) (fun k ↦ Dxy k m)).comp continuous_fst
    have hD1 : Continuous (fun q : ℝ × ℝ ↦ Dyx (m + 1) q.1) :=
      (continuous_cubicHermiteInterp hdx (fun k ↦ Dy k (m + 1))
        (fun k ↦ Dxy k (m + 1))).comp continuous_fst
    have hc00 : Continuous (fun q : ℝ × ℝ ↦ hermiteH00 ((q.2 - uniformGridNode dy m) / dy)) := by
      simp only [hermiteH00_apply]; fun_prop
    have hc10 : Continuous (fun q : ℝ × ℝ ↦ hermiteH10 ((q.2 - uniformGridNode dy m) / dy)) := by
      simp only [hermiteH10_apply]; fun_prop
    have hc01 : Continuous (fun q : ℝ × ℝ ↦ hermiteH01 ((q.2 - uniformGridNode dy m) / dy)) := by
      simp only [hermiteH01_apply]; fun_prop
    have hc11 : Continuous (fun q : ℝ × ℝ ↦ hermiteH11 ((q.2 - uniformGridNode dy m) / dy)) := by
      simp only [hermiteH11_apply]; fun_prop
    exact (((hc00.mul hV0).add (hc10.mul (continuous_const.mul hD0))).add
      (hc01.mul hV1)).add (hc11.mul (continuous_const.mul hD1))
  have hstrip_eq : ∀ (m : ℤ) (q : ℝ × ℝ),
      q.2 ∈ Set.Icc (uniformGridNode dy m) (uniformGridNode dy (m + 1)) →
      bicubicHermiteInterp dx dy V Dx Dy Dxy q = strip m q := by
    intro m ⟨x, y⟩ hy
    rw [bicubicHermiteInterp_eq_cubicHermiteInterp_y,
      cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdy _ _ m hy,
      cubicHermiteCellPoly_apply]
  set j := gridCellIndex dy y₀
  have hsy := gridLocalCoord_mem_Ico dy y₀
  have hy₀_ge : uniformGridNode dy j ≤ y₀ := by
    rw [uniformGridNode_add_localCoord hdy.ne' y₀]; nlinarith [hsy.1]
  have hy₀_lt : y₀ < uniformGridNode dy (j + 1) := by
    rw [uniformGridNode_add_localCoord hdy.ne' y₀, uniformGridNode_apply, uniformGridNode_apply,
      Int.cast_add, Int.cast_one]
    nlinarith [hsy.2]
  rcases eq_or_lt_of_le hy₀_ge with hy₀_eq | hy₀_gt
  · rw [← hy₀_eq, ← continuousWithinAt_univ]
    have huniv : (Set.univ : Set (ℝ × ℝ)) =
        (Set.univ ×ˢ Set.Iic (uniformGridNode dy j)) ∪
          (Set.univ ×ˢ Set.Ici (uniformGridNode dy j)) := by
      ext ⟨x, y⟩; simp [le_total]
    rw [huniv, continuousWithinAt_union]
    have hsub1 : j - 1 + 1 = j := by ring
    constructor
    · have hnhds : Set.univ ×ˢ Set.Icc (uniformGridNode dy (j - 1)) (uniformGridNode dy j) ∈
          nhdsWithin (x₀, uniformGridNode dy j)
            (Set.univ ×ˢ Set.Iic (uniformGridNode dy j)) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.univ ×ˢ Set.Ioi (uniformGridNode dy (j - 1)),
          isOpen_univ.prod isOpen_Ioi, ⟨trivial, ?_⟩, fun q hq ↦ ⟨trivial, hq.1.2.le, hq.2.2⟩⟩
        rw [Set.mem_Ioi, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_one]
        linarith
      have hpt : bicubicHermiteInterp dx dy V Dx Dy Dxy (x₀, uniformGridNode dy j) =
          strip (j - 1) (x₀, uniformGridNode dy j) :=
        hstrip_eq (j - 1) (x₀, uniformGridNode dy j)
          (by rw [hsub1, Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub,
                Int.cast_one]; exact ⟨by linarith, le_rfl⟩)
      refine ((hstrip_cont (j - 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ hpt
      filter_upwards [hnhds] with q hq
      have hq2 := hq.2
      exact hstrip_eq (j - 1) q (by rwa [hsub1])
    · have hnhds : Set.univ ×ˢ Set.Icc (uniformGridNode dy j) (uniformGridNode dy (j + 1)) ∈
          nhdsWithin (x₀, uniformGridNode dy j)
            (Set.univ ×ˢ Set.Ici (uniformGridNode dy j)) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.univ ×ˢ Set.Iio (uniformGridNode dy (j + 1)),
          isOpen_univ.prod isOpen_Iio, ⟨trivial, ?_⟩, fun q hq ↦ ⟨trivial, hq.2.2, hq.1.2.le⟩⟩
        rw [Set.mem_Iio, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
        linarith
      have hpt : bicubicHermiteInterp dx dy V Dx Dy Dxy (x₀, uniformGridNode dy j) =
          strip j (x₀, uniformGridNode dy j) :=
        hstrip_eq j (x₀, uniformGridNode dy j)
          (by rw [Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add,
                Int.cast_one]; exact ⟨le_rfl, by linarith⟩)
      refine ((hstrip_cont j).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ hpt
      filter_upwards [hnhds] with q hq
      exact hstrip_eq j q hq.2
  · refine (hstrip_cont j).continuousAt.congr ?_
    have hopen : Set.univ ×ˢ Set.Ioo (uniformGridNode dy j) (uniformGridNode dy (j + 1)) ∈
        nhds (x₀, y₀) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy₀_gt, hy₀_lt⟩
    filter_upwards [hopen] with q hq
    exact (hstrip_eq j q ⟨hq.2.1.le, hq.2.2.le⟩).symm

/-- Along any vertical grid line `x = uniformGridNode dx i` (`0 < dx`), the $x$-partial derivative
of `bicubicHermiteInterp` equals the 1D $y$-Hermite interpolant of `(Dx i, Dxy i)`. -/
theorem hasDerivAt_fst_bicubicHermiteInterp_uniformGridNode {dx : ℝ} (hdx : 0 < dx) (dy : ℝ)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (i : ℤ) (y : ℝ) :
    HasDerivAt (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y))
      (cubicHermiteInterp dy (Dx i) (Dxy i) y) (uniformGridNode dx i) := by
  have hfun : (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) =
      cubicHermiteInterp dx (fun k ↦ cubicHermiteInterp dy (V k) (Dy k) y)
        (fun k ↦ cubicHermiteInterp dy (Dx k) (Dxy k) y) := by
    ext x'; exact bicubicHermiteInterp_eq_cubicHermiteInterp_x dx dy V Dx Dy Dxy x' y
  rw [hfun]
  exact hasDerivAt_cubicHermiteInterp_uniformGridNode hdx _ _ i

/-- Formula for $\partial_x H_{\Delta x, \Delta y}(x_i, y)$ (`0 < dx`). -/
theorem deriv_fst_bicubicHermiteInterp_uniformGridNode {dx : ℝ} (hdx : 0 < dx) (dy : ℝ)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (i : ℤ) (y : ℝ) :
    deriv (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) (uniformGridNode dx i) =
      cubicHermiteInterp dy (Dx i) (Dxy i) y :=
  (hasDerivAt_fst_bicubicHermiteInterp_uniformGridNode hdx dy V Dx Dy Dxy i y).deriv

/-- Along any horizontal grid line `y = uniformGridNode dy j` (`0 < dy`), the $y$-partial
derivative of `bicubicHermiteInterp` equals the 1D $x$-Hermite interpolant of
`(Dy · j, Dxy · j)`. -/
theorem hasDerivAt_snd_bicubicHermiteInterp_uniformGridNode (dx : ℝ) {dy : ℝ} (hdy : 0 < dy)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (x : ℝ) (j : ℤ) :
    HasDerivAt (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y'))
      (cubicHermiteInterp dx (fun k ↦ Dy k j) (fun k ↦ Dxy k j) x) (uniformGridNode dy j) := by
  have hfun : (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) =
      cubicHermiteInterp dy
        (fun m ↦ cubicHermiteInterp dx (fun k ↦ V k m) (fun k ↦ Dx k m) x)
        (fun m ↦ cubicHermiteInterp dx (fun k ↦ Dy k m) (fun k ↦ Dxy k m) x) := by
    ext y'; exact bicubicHermiteInterp_eq_cubicHermiteInterp_y dx dy V Dx Dy Dxy x y'
  rw [hfun]
  exact hasDerivAt_cubicHermiteInterp_uniformGridNode hdy _ _ j

/-- Formula for $\partial_y H_{\Delta x, \Delta y}(x, y_j)$ (`0 < dy`). -/
theorem deriv_snd_bicubicHermiteInterp_uniformGridNode (dx : ℝ) {dy : ℝ} (hdy : 0 < dy)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (x : ℝ) (j : ℤ) :
    deriv (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) (uniformGridNode dy j) =
      cubicHermiteInterp dx (fun k ↦ Dy k j) (fun k ↦ Dxy k j) x :=
  (hasDerivAt_snd_bicubicHermiteInterp_uniformGridNode dx hdy V Dx Dy Dxy x j).deriv

/-- Nodal $x$-partial-derivative interpolation at `(x_i, y_j)` (`0 < dx`, `dy ≠ 0`). -/
theorem deriv_fst_bicubicHermiteInterp_gridNode {dx dy : ℝ} (hdx : 0 < dx) (hdy : dy ≠ 0)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (i j : ℤ) :
    deriv (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', uniformGridNode dy j))
      (uniformGridNode dx i) = Dx i j := by
  rw [deriv_fst_bicubicHermiteInterp_uniformGridNode hdx,
    cubicHermiteInterp_uniformGridNode hdy]

/-- Nodal $y$-partial-derivative interpolation at `(x_i, y_j)` (`dx ≠ 0`, `0 < dy`). -/
theorem deriv_snd_bicubicHermiteInterp_gridNode {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : 0 < dy)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (i j : ℤ) :
    deriv (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (uniformGridNode dx i, y'))
      (uniformGridNode dy j) = Dy i j := by
  rw [deriv_snd_bicubicHermiteInterp_uniformGridNode dx hdy,
    cubicHermiteInterp_uniformGridNode hdx]

/-- Nodal mixed cross-derivative $\partial_x(\partial_y H)(x_i, y_j) = (D_{xy})_{i,j}$
(`0 < dx`, `0 < dy`). -/
theorem deriv_fst_deriv_snd_bicubicHermiteInterp_gridNode {dx dy : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) (V Dx Dy Dxy : ℤ → ℤ → ℝ) (i j : ℤ) :
    deriv (fun x' ↦ deriv (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y'))
      (uniformGridNode dy j)) (uniformGridNode dx i) = Dxy i j := by
  have hfun : (fun x' ↦ deriv (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y'))
      (uniformGridNode dy j)) =
      cubicHermiteInterp dx (fun k ↦ Dy k j) (fun k ↦ Dxy k j) := by
    ext x'; exact deriv_snd_bicubicHermiteInterp_uniformGridNode dx hdy V Dx Dy Dxy x' j
  rw [hfun, deriv_cubicHermiteInterp_uniformGridNode hdx]

/-- Nodal mixed cross-derivative $\partial_y(\partial_x H)(x_i, y_j) = (D_{xy})_{i,j}$
(`0 < dx`, `0 < dy`). -/
theorem deriv_snd_deriv_fst_bicubicHermiteInterp_gridNode {dx dy : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) (V Dx Dy Dxy : ℤ → ℤ → ℝ) (i j : ℤ) :
    deriv (fun y' ↦ deriv (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y'))
      (uniformGridNode dx i)) (uniformGridNode dy j) = Dxy i j := by
  have hfun : (fun y' ↦ deriv (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y'))
      (uniformGridNode dx i)) = cubicHermiteInterp dy (Dx i) (Dxy i) := by
    ext y'; exact deriv_fst_bicubicHermiteInterp_uniformGridNode hdx dy V Dx Dy Dxy i y'
  rw [hfun, deriv_cubicHermiteInterp_uniformGridNode hdy]

end BicubicDefinitionAndFactorization

section SeparableDecomposition

/-- **Separable decomposition of 2D bicubic Hermite interpolation**: whenever
`V i j = A i + B j`, `Dx i j = DA i`, `Dy i j = DB j`, and `Dxy i j = 0` for all `i j : ℤ`, the
2D tensor-product bicubic Hermite interpolant splits identically into the sum of 1D cubic Hermite
interpolants `cubicHermiteInterp dx A DA x + cubicHermiteInterp dy B DB y`. -/
theorem bicubicHermiteInterp_separable (dx dy : ℝ) {V Dx Dy Dxy : ℤ → ℤ → ℝ}
    {A DA B DB : ℤ → ℝ} (hV : ∀ i j : ℤ, V i j = A i + B j)
    (hDx : ∀ i j : ℤ, Dx i j = DA i) (hDy : ∀ i j : ℤ, Dy i j = DB j)
    (hDxy : ∀ i j : ℤ, Dxy i j = 0) (x y : ℝ) :
    bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y) =
      cubicHermiteInterp dx A DA x + cubicHermiteInterp dy B DB y := by
  rw [bicubicHermiteInterp_apply, cubicHermiteInterp_apply, cubicHermiteInterp_apply]
  simp only [hV, hDx, hDy, hDxy]
  have hx1 := hermiteH00_add_hermiteH01 (gridLocalCoord dx x)
  have hy1 := hermiteH00_add_hermiteH01 (gridLocalCoord dy y)
  linear_combination
    (hermiteH00 (gridLocalCoord dx x) * A (gridCellIndex dx x) +
      hermiteH10 (gridLocalCoord dx x) * (dx * DA (gridCellIndex dx x)) +
      hermiteH01 (gridLocalCoord dx x) * A (gridCellIndex dx x + 1) +
      hermiteH11 (gridLocalCoord dx x) * (dx * DA (gridCellIndex dx x + 1))) * hy1 +
    (hermiteH00 (gridLocalCoord dy y) * B (gridCellIndex dy y) +
      hermiteH10 (gridLocalCoord dy y) * (dy * DB (gridCellIndex dy y)) +
      hermiteH01 (gridLocalCoord dy y) * B (gridCellIndex dy y + 1) +
      hermiteH11 (gridLocalCoord dy y) * (dy * DB (gridCellIndex dy y + 1))) * hx1

/-- For separable data and `0 < dy`, the $y$-slice of `bicubicHermiteInterp` is differentiable
everywhere with derivative `deriv (cubicHermiteInterp dy B DB) y`. -/
theorem hasDerivAt_snd_bicubicHermiteInterp_separable (dx : ℝ) {dy : ℝ} (hdy : 0 < dy)
    {V Dx Dy Dxy : ℤ → ℤ → ℝ} {A DA B DB : ℤ → ℝ} (hV : ∀ i j : ℤ, V i j = A i + B j)
    (hDx : ∀ i j : ℤ, Dx i j = DA i) (hDy : ∀ i j : ℤ, Dy i j = DB j)
    (hDxy : ∀ i j : ℤ, Dxy i j = 0) (x y : ℝ) :
    HasDerivAt (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y'))
      (deriv (cubicHermiteInterp dy B DB) y) y := by
  have hfun : (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) =
      fun y' ↦ cubicHermiteInterp dx A DA x + cubicHermiteInterp dy B DB y' := by
    ext y'; exact bicubicHermiteInterp_separable dx dy hV hDx hDy hDxy x y'
  rw [hfun]
  exact ((differentiable_cubicHermiteInterp hdy B DB y).hasDerivAt).const_add
    (cubicHermiteInterp dx A DA x)

/-- For separable data and `0 < dx`, the $x$-slice of `bicubicHermiteInterp` is differentiable
everywhere with derivative `deriv (cubicHermiteInterp dx A DA) x`. -/
theorem hasDerivAt_fst_bicubicHermiteInterp_separable {dx : ℝ} (hdx : 0 < dx) (dy : ℝ)
    {V Dx Dy Dxy : ℤ → ℤ → ℝ} {A DA B DB : ℤ → ℝ} (hV : ∀ i j : ℤ, V i j = A i + B j)
    (hDx : ∀ i j : ℤ, Dx i j = DA i) (hDy : ∀ i j : ℤ, Dy i j = DB j)
    (hDxy : ∀ i j : ℤ, Dxy i j = 0) (x y : ℝ) :
    HasDerivAt (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y))
      (deriv (cubicHermiteInterp dx A DA) x) x := by
  have hfun : (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) =
      fun x' ↦ cubicHermiteInterp dx A DA x' + cubicHermiteInterp dy B DB y := by
    ext x'; exact bicubicHermiteInterp_separable dx dy hV hDx hDy hDxy x' y
  rw [hfun]
  exact ((differentiable_cubicHermiteInterp hdx A DA x).hasDerivAt).add_const
    (cubicHermiteInterp dy B DB y)

/-- **Separable skew-gradient decoupling**: for separable 2D Hermite data `V i j = A i + B j`,
`Dx i j = DA i`, `Dy i j = DB j`, `Dxy i j = 0`, the skew-gradient
`(∂_y H(x, y), -∂_x H(x, y))` equals
`(deriv (cubicHermiteInterp dy B DB) y, -deriv (cubicHermiteInterp dx A DA) x)`. -/
theorem bicubicHermiteInterp_separable_skewGrad (dx dy : ℝ) {V Dx Dy Dxy : ℤ → ℤ → ℝ}
    {A DA B DB : ℤ → ℝ} (hV : ∀ i j : ℤ, V i j = A i + B j)
    (hDx : ∀ i j : ℤ, Dx i j = DA i) (hDy : ∀ i j : ℤ, Dy i j = DB j)
    (hDxy : ∀ i j : ℤ, Dxy i j = 0) (x y : ℝ) :
    (deriv (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) y,
      -deriv (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) x) =
      (deriv (cubicHermiteInterp dy B DB) y, -deriv (cubicHermiteInterp dx A DA) x) := by
  have hy : (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) =
      fun y' ↦ cubicHermiteInterp dx A DA x + cubicHermiteInterp dy B DB y' := by
    ext y'; exact bicubicHermiteInterp_separable dx dy hV hDx hDy hDxy x y'
  have hx : (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) =
      fun x' ↦ cubicHermiteInterp dx A DA x' + cubicHermiteInterp dy B DB y := by
    ext x'; exact bicubicHermiteInterp_separable dx dy hV hDx hDy hDxy x' y
  rw [hy, hx, deriv_const_add, deriv_add_const]

end SeparableDecomposition

section TwoDimensionalErrorBounds

private lemma deriv_fst_eq_fderiv_apply {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    deriv (fun x' ↦ u (x', y)) x = fderiv ℝ u (x, y) (1, 0) := by
  have hp : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact ((hu (x, y)).hasFDerivAt.comp_hasDerivAt x hp).deriv

private lemma deriv_snd_eq_fderiv_apply {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    deriv (fun y' ↦ u (x, y')) y = fderiv ℝ u (x, y) (0, 1) := by
  have hp : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact ((hu (x, y)).hasFDerivAt.comp_hasDerivAt y hp).deriv

private lemma deriv_snd_deriv_fst_eq_of_contDiff_two {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (x y : ℝ) :
    deriv (fun y' ↦ deriv (fun x' ↦ u (x', y')) x) y =
      deriv (fun x' ↦ deriv (fun y' ↦ u (x', y')) y) x := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hfderiv_cont : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ u) := hfderiv_cont.differentiable one_ne_zero
  have hfun1 : (fun y' ↦ deriv (fun x' ↦ u (x', y')) x) =
      fun y' ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ u (x, y')) := by
    ext y'; exact deriv_fst_eq_fderiv_apply hu_diff x y'
  have hfun2 : (fun x' ↦ deriv (fun y' ↦ u (x', y')) y) =
      fun x' ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ u (x', y)) := by
    ext x'; exact deriv_snd_eq_fderiv_apply hu_diff x' y
  have hd1 : HasDerivAt (fun y' ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ u (x, y'))) ((fderiv ℝ (fderiv ℝ u) (x, y) (0, 1)) (1, 0)) y := by
    have hp : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    have hcomp := (hfderiv_diff (x, y)).hasFDerivAt.comp_hasDerivAt y hp
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt y hcomp
  have hd2 : HasDerivAt (fun x' ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ u (x', y))) ((fderiv ℝ (fderiv ℝ u) (x, y) (1, 0)) (0, 1)) x := by
    have hp : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    have hcomp := (hfderiv_diff (x, y)).hasFDerivAt.comp_hasDerivAt x hp
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x hcomp
  rw [hfun1, hfun2, hd1.deriv, hd2.deriv]
  exact ((hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0))

private lemma abs_cubicHermiteInterp_le {dy EV ED : ℝ} (hdy : 0 ≤ dy) {V D : ℤ → ℝ}
    (hV : ∀ m : ℤ, |V m| ≤ EV) (hD : ∀ m : ℤ, |D m| ≤ ED) (y : ℝ) :
    |cubicHermiteInterp dy V D y| ≤ EV + dy / 4 * ED := by
  have hEV : 0 ≤ EV := (abs_nonneg _).trans (hV 0)
  have hED : 0 ≤ ED := (abs_nonneg _).trans (hD 0)
  let j := gridCellIndex dy y
  let sy := gridLocalCoord dy y
  have hsy_mem : sy ∈ Set.Icc (0 : ℝ) 1 := by
    have h := gridLocalCoord_mem_Ico dy y; exact ⟨h.1, h.2.le⟩
  have h00 := hermiteH00_nonneg hsy_mem
  have h01 := hermiteH01_nonneg hsy_mem
  have hsum := hermiteH00_add_hermiteH01 sy
  have h1011 := abs_hermiteH10_add_abs_hermiteH11_le hsy_mem
  rw [cubicHermiteInterp_apply]
  have hrew : hermiteH00 sy * V j + hermiteH10 sy * (dy * D j) +
      hermiteH01 sy * V (j + 1) + hermiteH11 sy * (dy * D (j + 1)) =
      (hermiteH00 sy * V j + hermiteH01 sy * V (j + 1)) +
        dy * (hermiteH10 sy * D j + hermiteH11 sy * D (j + 1)) := by ring
  calc
    |hermiteH00 sy * V j + hermiteH10 sy * (dy * D j) +
        hermiteH01 sy * V (j + 1) + hermiteH11 sy * (dy * D (j + 1))|
      = |(hermiteH00 sy * V j + hermiteH01 sy * V (j + 1)) +
          dy * (hermiteH10 sy * D j + hermiteH11 sy * D (j + 1))| := by
          simp only [j, sy]; rw [hrew]
    _ ≤ |hermiteH00 sy * V j + hermiteH01 sy * V (j + 1)| +
          |dy * (hermiteH10 sy * D j + hermiteH11 sy * D (j + 1))| := abs_add_le _ _
    _ ≤ (hermiteH00 sy * |V j| + hermiteH01 sy * |V (j + 1)|) +
          dy * (|hermiteH10 sy| * |D j| + |hermiteH11 sy| * |D (j + 1)|) := by
          gcongr
          · refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg h00, abs_of_nonneg h01]
          · rw [abs_mul, abs_of_nonneg hdy]
            gcongr
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
    _ ≤ (hermiteH00 sy * EV + hermiteH01 sy * EV) +
          dy * (|hermiteH10 sy| * ED + |hermiteH11 sy| * ED) := by
          gcongr
          · exact hV j
          · exact hV (j + 1)
          · exact hD j
          · exact hD (j + 1)
    _ = (hermiteH00 sy + hermiteH01 sy) * EV +
          dy * (|hermiteH10 sy| + |hermiteH11 sy|) * ED := by ring
    _ ≤ 1 * EV + dy * (1 / 4) * ED := by
          rw [hsum]
          gcongr
    _ = EV + dy / 4 * ED := by ring

private lemma deriv_fst_bicubicHermiteInterp_eq {dx : ℝ} (hdx : 0 < dx) (dy : ℝ)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (x y : ℝ) :
    deriv (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) x =
      cubicHermiteInterp dy
        (fun m ↦ deriv (cubicHermiteInterp dx (fun k ↦ V k m) (fun k ↦ Dx k m)) x)
        (fun m ↦ deriv (cubicHermiteInterp dx (fun k ↦ Dy k m) (fun k ↦ Dxy k m)) x) y := by
  let j := gridCellIndex dy y
  let sy := gridLocalCoord dy y
  have hfun : (fun x' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x', y)) = fun x' ↦
      hermiteH00 sy * cubicHermiteInterp dx (fun k ↦ V k j) (fun k ↦ Dx k j) x' +
        hermiteH10 sy * (dy * cubicHermiteInterp dx (fun k ↦ Dy k j) (fun k ↦ Dxy k j) x') +
        hermiteH01 sy * cubicHermiteInterp dx (fun k ↦ V k (j + 1)) (fun k ↦ Dx k (j + 1)) x' +
        hermiteH11 sy * (dy * cubicHermiteInterp dx (fun k ↦ Dy k (j + 1))
          (fun k ↦ Dxy k (j + 1)) x') := by
    ext x'
    rw [bicubicHermiteInterp_eq_cubicHermiteInterp_y, cubicHermiteInterp_apply]
  have hd1 := ((differentiable_cubicHermiteInterp hdx (fun k ↦ V k j)
    (fun k ↦ Dx k j) x).hasDerivAt).const_mul (hermiteH00 sy)
  have hd2 := (((differentiable_cubicHermiteInterp hdx (fun k ↦ Dy k j)
    (fun k ↦ Dxy k j) x).hasDerivAt).const_mul dy).const_mul (hermiteH10 sy)
  have hd3 := ((differentiable_cubicHermiteInterp hdx (fun k ↦ V k (j + 1))
    (fun k ↦ Dx k (j + 1)) x).hasDerivAt).const_mul (hermiteH01 sy)
  have hd4 := (((differentiable_cubicHermiteInterp hdx (fun k ↦ Dy k (j + 1))
    (fun k ↦ Dxy k (j + 1)) x).hasDerivAt).const_mul dy).const_mul (hermiteH11 sy)
  rw [hfun, (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv, cubicHermiteInterp_apply]

private lemma deriv_snd_bicubicHermiteInterp_eq (dx : ℝ) {dy : ℝ} (hdy : 0 < dy)
    (V Dx Dy Dxy : ℤ → ℤ → ℝ) (x y : ℝ) :
    deriv (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) y =
      cubicHermiteInterp dx
        (fun k ↦ deriv (cubicHermiteInterp dy (V k) (Dy k)) y)
        (fun k ↦ deriv (cubicHermiteInterp dy (Dx k) (Dxy k)) y) x := by
  let i := gridCellIndex dx x
  let sx := gridLocalCoord dx x
  have hfun : (fun y' ↦ bicubicHermiteInterp dx dy V Dx Dy Dxy (x, y')) = fun y' ↦
      hermiteH00 sx * cubicHermiteInterp dy (V i) (Dy i) y' +
        hermiteH10 sx * (dx * cubicHermiteInterp dy (Dx i) (Dxy i) y') +
        hermiteH01 sx * cubicHermiteInterp dy (V (i + 1)) (Dy (i + 1)) y' +
        hermiteH11 sx * (dx * cubicHermiteInterp dy (Dx (i + 1)) (Dxy (i + 1)) y') := by
    ext y'
    rw [bicubicHermiteInterp_eq_cubicHermiteInterp_x, cubicHermiteInterp_apply]
  have hd1 := ((differentiable_cubicHermiteInterp hdy (V i) (Dy i) y).hasDerivAt).const_mul
    (hermiteH00 sx)
  have hd2 := (((differentiable_cubicHermiteInterp hdy (Dx i) (Dxy i) y).hasDerivAt).const_mul
    dx).const_mul (hermiteH10 sx)
  have hd3 := ((differentiable_cubicHermiteInterp hdy (V (i + 1))
    (Dy (i + 1)) y).hasDerivAt).const_mul (hermiteH01 sx)
  have hd4 := (((differentiable_cubicHermiteInterp hdy (Dx (i + 1))
    (Dxy (i + 1)) y).hasDerivAt).const_mul dx).const_mul (hermiteH11 sx)
  rw [hfun, (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv, cubicHermiteInterp_apply]

/-- **Anisotropic 2D $C^4$ value error bound for bicubic Hermite interpolation**: if `0 < dx`,
`0 < dy`, `ContDiff ℝ 4 u`, and the coordinate fourth derivatives satisfy
`‖∂_x^4 u‖ ≤ Mx4`, `‖∂_y^4 u‖ ≤ My4`, and `‖∂_x^3(∂_y u)‖ ≤ Mxy31`, then
`|u(x, y) - H_{dx, dy}[u](x, y)| ≤ Mx4 / 384 * dx^4 + Mxy31 / 192 * dx^3 * dy +
My4 / 384 * dy^4`. -/
theorem abs_sub_sampleBicubicHermiteInterp_le_anisotropic {dx dy Mx4 My4 Mxy31 : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hMx4 : ∀ x y : ℝ, ‖iteratedDeriv 4 (fun x' ↦ u (x', y)) x‖ ≤ Mx4)
    (hMy4 : ∀ x y : ℝ, ‖iteratedDeriv 4 (fun y' ↦ u (x, y')) y‖ ≤ My4)
    (hMxy31 : ∀ x y : ℝ, ‖iteratedDeriv 3 (fun x' ↦ deriv (fun y' ↦ u (x', y')) y) x‖ ≤ Mxy31)
    (x y : ℝ) :
    |u (x, y) - sampleBicubicHermiteInterp dx dy u (x, y)| ≤
      Mx4 / 384 * dx ^ 4 + Mxy31 / 192 * dx ^ 3 * dy + My4 / 384 * dy ^ 4 := by
  let fy : ℝ → ℝ := fun y' ↦ u (x, y')
  have hfy_cont : ContDiff ℝ 4 fy := hu.comp (contDiff_const.prodMk contDiff_id)
  let Hy : ℝ := cubicHermiteInterp dy (sampleUniformGrid dy fy)
    (sampleUniformGrid dy (deriv fy)) y
  have hterm1 : |u (x, y) - Hy| ≤ My4 / 384 * dy ^ 4 :=
    abs_sub_cubicHermiteInterp_le hdy hfy_cont (fun y' ↦ hMy4 x y') y
  let Vx : ℤ → ℝ := fun m ↦ cubicHermiteInterp dx
    (fun k ↦ sampleGrid2D dx dy u k m) (fun k ↦ sampleGrid2DDerivX dx dy u k m) x
  let Dyx : ℤ → ℝ := fun m ↦ cubicHermiteInterp dx
    (fun k ↦ sampleGrid2DDerivY dx dy u k m) (fun k ↦ sampleGrid2DDerivXY dx dy u k m) x
  have hfac : sampleBicubicHermiteInterp dx dy u (x, y) = cubicHermiteInterp dy Vx Dyx y := by
    rw [sampleBicubicHermiteInterp_apply, bicubicHermiteInterp_eq_cubicHermiteInterp_y]
  have hEV : ∀ m : ℤ, |(sampleUniformGrid dy fy - Vx) m| ≤ Mx4 / 384 * dx ^ 4 := by
    intro m
    let gx : ℝ → ℝ := fun x' ↦ u (x', uniformGridNode dy m)
    have hgx_cont : ContDiff ℝ 4 gx := hu.comp (contDiff_id.prodMk contDiff_const)
    have hV_eq : (fun k ↦ sampleGrid2D dx dy u k m) = sampleUniformGrid dx gx := by
      ext k; simp only [sampleGrid2D_apply, sampleUniformGrid_apply, gx]
    have hD_eq : (fun k ↦ sampleGrid2DDerivX dx dy u k m) = sampleUniformGrid dx (deriv gx) := by
      ext k; simp only [sampleGrid2DDerivX_apply, sampleUniformGrid_apply, gx]
    simp only [Pi.sub_apply, sampleUniformGrid_apply, fy, Vx, hV_eq, hD_eq]
    exact abs_sub_cubicHermiteInterp_le hdx hgx_cont (fun x' ↦ hMx4 x' (uniformGridNode dy m)) x
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdy_cont3 : ∀ m : ℤ, ContDiff ℝ 3 (fun x' ↦ deriv (fun y' ↦ u (x', y'))
      (uniformGridNode dy m)) := by
    intro m
    have hfun : (fun x' ↦ deriv (fun y' ↦ u (x', y')) (uniformGridNode dy m)) =
        fun x' ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
          (fderiv ℝ u (x', uniformGridNode dy m)) := by
      ext x'; exact deriv_snd_eq_fderiv_apply hu_diff x' (uniformGridNode dy m)
    rw [hfun]
    have hf3 : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (m := 3) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hf3.comp (contDiff_id.prodMk contDiff_const))
  have hED : ∀ m : ℤ, |(sampleUniformGrid dy (deriv fy) - Dyx) m| ≤ Mxy31 / 48 * dx ^ 3 := by
    intro m
    let wx : ℝ → ℝ := fun x' ↦ deriv (fun y' ↦ u (x', y')) (uniformGridNode dy m)
    have hV_eq : (fun k ↦ sampleGrid2DDerivY dx dy u k m) = sampleUniformGrid dx wx := by
      ext k; simp only [sampleGrid2DDerivY_apply, sampleUniformGrid_apply, wx]
    have hD_eq : (fun k ↦ sampleGrid2DDerivXY dx dy u k m) = sampleUniformGrid dx (deriv wx) := by
      ext k; simp only [sampleGrid2DDerivXY_apply, sampleUniformGrid_apply, wx]
    simp only [Pi.sub_apply, sampleUniformGrid_apply, fy, Dyx, hV_eq, hD_eq]
    exact abs_sub_cubicHermiteInterp_le_of_contDiff_three hdx (hdy_cont3 m)
      (fun x' ↦ hMxy31 x' (uniformGridNode dy m)) x
  have hterm2 : |Hy - sampleBicubicHermiteInterp dx dy u (x, y)| ≤
      Mx4 / 384 * dx ^ 4 + dy / 4 * (Mxy31 / 48 * dx ^ 3) := by
    rw [hfac, ← cubicHermiteInterp_sub]
    exact abs_cubicHermiteInterp_le hdy.le hEV hED y
  calc
    |u (x, y) - sampleBicubicHermiteInterp dx dy u (x, y)|
      = |(u (x, y) - Hy) + (Hy - sampleBicubicHermiteInterp dx dy u (x, y))| := by ring_nf
    _ ≤ |u (x, y) - Hy| + |Hy - sampleBicubicHermiteInterp dx dy u (x, y)| := abs_add_le _ _
    _ ≤ My4 / 384 * dy ^ 4 + (Mx4 / 384 * dx ^ 4 + dy / 4 * (Mxy31 / 48 * dx ^ 3)) :=
        add_le_add hterm1 hterm2
    _ = Mx4 / 384 * dx ^ 4 + Mxy31 / 192 * dx ^ 3 * dy + My4 / 384 * dy ^ 4 := by ring

/-- **Anisotropic 2D $C^4$ $x$-partial-derivative error bound**: for `0 < dx`, `0 < dy`, and
`ContDiff ℝ 4 u` with directional fourth-derivative bounds `Mx4`, `Mxy31`, and `Mxy13`,
`|∂_x u(x, y) - ∂_x H_{dx, dy}[u](x, y)| ≤ Mx4 / 24 * dx^3 + Mxy31 / 16 * dx^2 * dy +
Mxy13 / 48 * dy^3`. -/
theorem abs_deriv_fst_sub_sampleBicubicHermiteInterp_le_anisotropic {dx dy Mx4 Mxy31 Mxy13 : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hMx4 : ∀ x y : ℝ, ‖iteratedDeriv 4 (fun x' ↦ u (x', y)) x‖ ≤ Mx4)
    (hMxy31 : ∀ x y : ℝ, ‖iteratedDeriv 3 (fun x' ↦ deriv (fun y' ↦ u (x', y')) y) x‖ ≤ Mxy31)
    (hMxy13 : ∀ x y : ℝ, ‖iteratedDeriv 3 (fun y' ↦ deriv (fun x' ↦ u (x', y')) x) y‖ ≤ Mxy13)
    (x y : ℝ) :
    |deriv (fun x' ↦ u (x', y)) x -
      deriv (fun x' ↦ sampleBicubicHermiteInterp dx dy u (x', y)) x| ≤
      Mx4 / 24 * dx ^ 3 + Mxy31 / 16 * dx ^ 2 * dy + Mxy13 / 48 * dy ^ 3 := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf3 : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (m := 3) (by norm_num)
  let qy : ℝ → ℝ := fun y' ↦ deriv (fun x' ↦ u (x', y')) x
  have hqy_cont : ContDiff ℝ 3 qy := by
    have hfun : qy = fun y' ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ u (x, y')) := by
      ext y'; exact deriv_fst_eq_fderiv_apply hu_diff x y'
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hf3.comp (contDiff_const.prodMk contDiff_id))
  let Gy : ℝ := cubicHermiteInterp dy (sampleUniformGrid dy qy)
    (sampleUniformGrid dy (deriv qy)) y
  have hterm1 : |deriv (fun x' ↦ u (x', y)) x - Gy| ≤ Mxy13 / 48 * dy ^ 3 :=
    abs_sub_cubicHermiteInterp_le_of_contDiff_three hdy hqy_cont (fun y' ↦ hMxy13 x y') y
  let dVx : ℤ → ℝ := fun m ↦ deriv (cubicHermiteInterp dx
    (fun k ↦ sampleGrid2D dx dy u k m) (fun k ↦ sampleGrid2DDerivX dx dy u k m)) x
  let dDyx : ℤ → ℝ := fun m ↦ deriv (cubicHermiteInterp dx
    (fun k ↦ sampleGrid2DDerivY dx dy u k m) (fun k ↦ sampleGrid2DDerivXY dx dy u k m)) x
  have hfac : deriv (fun x' ↦ sampleBicubicHermiteInterp dx dy u (x', y)) x =
      cubicHermiteInterp dy dVx dDyx y := by
    simp only [sampleBicubicHermiteInterp_apply]
    exact deriv_fst_bicubicHermiteInterp_eq hdx dy _ _ _ _ x y
  have hEV : ∀ m : ℤ, |(sampleUniformGrid dy qy - dVx) m| ≤ Mx4 / 24 * dx ^ 3 := by
    intro m
    let gx : ℝ → ℝ := fun x' ↦ u (x', uniformGridNode dy m)
    have hgx_cont : ContDiff ℝ 4 gx := hu.comp (contDiff_id.prodMk contDiff_const)
    have hV_eq : (fun k ↦ sampleGrid2D dx dy u k m) = sampleUniformGrid dx gx := by
      ext k; simp only [sampleGrid2D_apply, sampleUniformGrid_apply, gx]
    have hD_eq : (fun k ↦ sampleGrid2DDerivX dx dy u k m) = sampleUniformGrid dx (deriv gx) := by
      ext k; simp only [sampleGrid2DDerivX_apply, sampleUniformGrid_apply, gx]
    simp only [Pi.sub_apply, sampleUniformGrid_apply, qy, dVx, hV_eq, hD_eq]
    exact abs_deriv_sub_deriv_cubicHermiteInterp_le hdx hgx_cont
      (fun x' ↦ hMx4 x' (uniformGridNode dy m)) x
  have hED : ∀ m : ℤ, |(sampleUniformGrid dy (deriv qy) - dDyx) m| ≤ Mxy31 / 4 * dx ^ 2 := by
    intro m
    let wx : ℝ → ℝ := fun x' ↦ deriv (fun y' ↦ u (x', y')) (uniformGridNode dy m)
    have hwx_cont : ContDiff ℝ 3 wx := by
      have hfun : wx = fun x' ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
          (fderiv ℝ u (x', uniformGridNode dy m)) := by
        ext x'; exact deriv_snd_eq_fderiv_apply hu_diff x' (uniformGridNode dy m)
      rw [hfun]
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (hf3.comp (contDiff_id.prodMk contDiff_const))
    have hschwarz : deriv qy (uniformGridNode dy m) = deriv wx x :=
      deriv_snd_deriv_fst_eq_of_contDiff_two (hu.of_le (by norm_num)) x (uniformGridNode dy m)
    have hV_eq : (fun k ↦ sampleGrid2DDerivY dx dy u k m) = sampleUniformGrid dx wx := by
      ext k; simp only [sampleGrid2DDerivY_apply, sampleUniformGrid_apply, wx]
    have hD_eq : (fun k ↦ sampleGrid2DDerivXY dx dy u k m) = sampleUniformGrid dx (deriv wx) := by
      ext k; simp only [sampleGrid2DDerivXY_apply, sampleUniformGrid_apply, wx]
    simp only [Pi.sub_apply, sampleUniformGrid_apply, hschwarz, dDyx, hV_eq, hD_eq]
    exact abs_deriv_sub_deriv_cubicHermiteInterp_le_of_contDiff_three hdx hwx_cont
      (fun x' ↦ hMxy31 x' (uniformGridNode dy m)) x
  have hterm2 : |Gy - deriv (fun x' ↦ sampleBicubicHermiteInterp dx dy u (x', y)) x| ≤
      Mx4 / 24 * dx ^ 3 + dy / 4 * (Mxy31 / 4 * dx ^ 2) := by
    rw [hfac, ← cubicHermiteInterp_sub]
    exact abs_cubicHermiteInterp_le hdy.le hEV hED y
  calc
    |deriv (fun x' ↦ u (x', y)) x -
        deriv (fun x' ↦ sampleBicubicHermiteInterp dx dy u (x', y)) x|
      = |(deriv (fun x' ↦ u (x', y)) x - Gy) +
          (Gy - deriv (fun x' ↦ sampleBicubicHermiteInterp dx dy u (x', y)) x)| := by ring_nf
    _ ≤ |deriv (fun x' ↦ u (x', y)) x - Gy| +
          |Gy - deriv (fun x' ↦ sampleBicubicHermiteInterp dx dy u (x', y)) x| := abs_add_le _ _
    _ ≤ Mxy13 / 48 * dy ^ 3 + (Mx4 / 24 * dx ^ 3 + dy / 4 * (Mxy31 / 4 * dx ^ 2)) :=
        add_le_add hterm1 hterm2
    _ = Mx4 / 24 * dx ^ 3 + Mxy31 / 16 * dx ^ 2 * dy + Mxy13 / 48 * dy ^ 3 := by ring

/-- **Anisotropic 2D $C^4$ $y$-partial-derivative error bound**: for `0 < dx`, `0 < dy`, and
`ContDiff ℝ 4 u` with directional fourth-derivative bounds `My4`, `Mxy13`, and `Mxy31`,
`|∂_y u(x, y) - ∂_y H_{dx, dy}[u](x, y)| ≤ My4 / 24 * dy^3 + Mxy13 / 16 * dy^2 * dx +
Mxy31 / 48 * dx^3`. -/
theorem abs_deriv_snd_sub_sampleBicubicHermiteInterp_le_anisotropic {dx dy My4 Mxy13 Mxy31 : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hMy4 : ∀ x y : ℝ, ‖iteratedDeriv 4 (fun y' ↦ u (x, y')) y‖ ≤ My4)
    (hMxy13 : ∀ x y : ℝ, ‖iteratedDeriv 3 (fun y' ↦ deriv (fun x' ↦ u (x', y')) x) y‖ ≤ Mxy13)
    (hMxy31 : ∀ x y : ℝ, ‖iteratedDeriv 3 (fun x' ↦ deriv (fun y' ↦ u (x', y')) y) x‖ ≤ Mxy31)
    (x y : ℝ) :
    |deriv (fun y' ↦ u (x, y')) y -
      deriv (fun y' ↦ sampleBicubicHermiteInterp dx dy u (x, y')) y| ≤
      My4 / 24 * dy ^ 3 + Mxy13 / 16 * dy ^ 2 * dx + Mxy31 / 48 * dx ^ 3 := by
  let uSwap : ℝ × ℝ → ℝ := fun q ↦ u (q.2, q.1)
  have huSwap : ContDiff ℝ 4 uSwap := hu.comp (contDiff_snd.prodMk contDiff_fst)
  have hinterp_swap : ∀ y' : ℝ, sampleBicubicHermiteInterp dy dx uSwap (y', x) =
      sampleBicubicHermiteInterp dx dy u (x, y') := by
    intro y'
    rw [sampleBicubicHermiteInterp_apply, sampleBicubicHermiteInterp_apply,
      bicubicHermiteInterp_eq_cubicHermiteInterp_x dy dx,
      bicubicHermiteInterp_eq_cubicHermiteInterp_y dx dy]
    have h1 : (fun k : ℤ ↦ cubicHermiteInterp dx (sampleGrid2D dy dx uSwap k)
        (sampleGrid2DDerivY dy dx uSwap k) x) =
        fun m : ℤ ↦ cubicHermiteInterp dx (fun k ↦ sampleGrid2D dx dy u k m)
          (fun k ↦ sampleGrid2DDerivX dx dy u k m) x := by
      ext m
      have ha : sampleGrid2D dy dx uSwap m = fun k ↦ sampleGrid2D dx dy u k m := by
        ext k; simp only [sampleGrid2D_apply, uSwap]
      have hb : sampleGrid2DDerivY dy dx uSwap m = fun k ↦ sampleGrid2DDerivX dx dy u k m := by
        ext k; simp only [sampleGrid2DDerivY_apply, sampleGrid2DDerivX_apply, uSwap]
      rw [ha, hb]
    have h2 : (fun k : ℤ ↦ cubicHermiteInterp dx (sampleGrid2DDerivX dy dx uSwap k)
        (sampleGrid2DDerivXY dy dx uSwap k) x) =
        fun m : ℤ ↦ cubicHermiteInterp dx (fun k ↦ sampleGrid2DDerivY dx dy u k m)
          (fun k ↦ sampleGrid2DDerivXY dx dy u k m) x := by
      ext m
      have ha : sampleGrid2DDerivX dy dx uSwap m = fun k ↦ sampleGrid2DDerivY dx dy u k m := by
        ext k; simp only [sampleGrid2DDerivX_apply, sampleGrid2DDerivY_apply, uSwap]
      have hb : sampleGrid2DDerivXY dy dx uSwap m = fun k ↦ sampleGrid2DDerivXY dx dy u k m := by
        ext k
        simp only [sampleGrid2DDerivXY_apply, uSwap]
        exact deriv_snd_deriv_fst_eq_of_contDiff_two (hu.of_le (by norm_num))
          (uniformGridNode dx k) (uniformGridNode dy m)
      rw [ha, hb]
    rw [h1, h2]
  have hderiv_eq : deriv (fun y' ↦ sampleBicubicHermiteInterp dx dy u (x, y')) y =
      deriv (fun y' ↦ sampleBicubicHermiteInterp dy dx uSwap (y', x)) y := by
    congr 1; ext y'; exact (hinterp_swap y').symm
  rw [hderiv_eq]
  exact abs_deriv_fst_sub_sampleBicubicHermiteInterp_le_anisotropic hdy hdx huSwap
    (fun y' x' ↦ hMy4 x' y') (fun y' x' ↦ hMxy13 x' y') (fun x' y' ↦ hMxy31 y' x') y x

private lemma norm_iteratedDeriv_fst_le {n : ℕ} {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ n w)
    (x y : ℝ) :
    ‖iteratedDeriv n (fun x' ↦ w (x', y)) x‖ ≤ ‖iteratedFDeriv ℝ n w (x, y)‖ := by
  let wy : ℝ × ℝ → ℝ := fun z ↦ w ((0, y) + z)
  have hwy : ContDiff ℝ n wy := hw.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun x' : ℝ ↦ w (x', y)) = wy ∘ (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    ext x'; simp [wy]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    (ContinuousLinearMap.inl ℝ ℝ ℝ).iteratedFDeriv_comp_right hwy x le_rfl]
  have hshift : iteratedFDeriv ℝ n wy (ContinuousLinearMap.inl ℝ ℝ ℝ x) =
      iteratedFDeriv ℝ n w (x, y) := by
    simpa [wy] using iteratedFDeriv_comp_add_left n ((0 : ℝ), y) (x, 0)
  rw [hshift, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ((iteratedFDeriv ℝ n w (x, y)).le_opNorm _).trans ?_
  have hprod : ∏ _i : Fin n, ‖ContinuousLinearMap.inl ℝ ℝ ℝ 1‖ = 1 := by
    simp [ContinuousLinearMap.inl_apply, Prod.norm_def]
  rw [hprod, mul_one]

private lemma norm_iteratedDeriv_snd_le {n : ℕ} {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ n w)
    (x y : ℝ) :
    ‖iteratedDeriv n (fun y' ↦ w (x, y')) y‖ ≤ ‖iteratedFDeriv ℝ n w (x, y)‖ := by
  let wx : ℝ × ℝ → ℝ := fun z ↦ w ((x, 0) + z)
  have hwx : ContDiff ℝ n wx := hw.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun y' : ℝ ↦ w (x, y')) = wx ∘ (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
    ext y'; simp [wx]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    (ContinuousLinearMap.inr ℝ ℝ ℝ).iteratedFDeriv_comp_right hwx y le_rfl]
  have hshift : iteratedFDeriv ℝ n wx (ContinuousLinearMap.inr ℝ ℝ ℝ y) =
      iteratedFDeriv ℝ n w (x, y) := by
    simpa [wx] using iteratedFDeriv_comp_add_left n (x, (0 : ℝ)) (0, y)
  rw [hshift, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ((iteratedFDeriv ℝ n w (x, y)).le_opNorm _).trans ?_
  have hprod : ∏ _i : Fin n, ‖ContinuousLinearMap.inr ℝ ℝ ℝ 1‖ = 1 := by
    simp [ContinuousLinearMap.inr_apply, Prod.norm_def]
  rw [hprod, mul_one]

private lemma directional_bounds_of_iteratedFDeriv_four {u : ℝ × ℝ → ℝ} {M₄ : ℝ}
    (hu : ContDiff ℝ 4 u) (hM₄ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 4 u p‖ ≤ M₄) :
    (∀ x y : ℝ, ‖iteratedDeriv 4 (fun x' ↦ u (x', y)) x‖ ≤ M₄) ∧
      (∀ x y : ℝ, ‖iteratedDeriv 4 (fun y' ↦ u (x, y')) y‖ ≤ M₄) ∧
      (∀ x y : ℝ, ‖iteratedDeriv 3 (fun x' ↦ deriv (fun y' ↦ u (x', y')) y) x‖ ≤ M₄) ∧
      (∀ x y : ℝ, ‖iteratedDeriv 3 (fun y' ↦ deriv (fun x' ↦ u (x', y')) x) y‖ ≤ M₄) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf3 : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (m := 3) (by norm_num)
  let wy : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ u p (0, 1)
  let wx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ u p (1, 0)
  have hwy : ContDiff ℝ 3 wy :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hf3
  have hwx : ContDiff ℝ 3 wx :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hf3
  refine ⟨fun x y ↦ (norm_iteratedDeriv_fst_le hu x y).trans (hM₄ (x, y)),
    fun x y ↦ (norm_iteratedDeriv_snd_le hu x y).trans (hM₄ (x, y)),
    fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hfun : (fun x' ↦ deriv (fun y' ↦ u (x', y')) y) = fun x' ↦ wy (x', y) := by
      ext x'; exact deriv_snd_eq_fderiv_apply hu_diff x' y
    rw [hfun]
    refine (norm_iteratedDeriv_fst_le hwy x y).trans ?_
    refine (norm_iteratedFDeriv_clm_apply_const hf3.contDiffAt le_rfl).trans ?_
    have hc : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [hc, one_mul, norm_iteratedFDeriv_fderiv]
    exact hM₄ (x, y)
  · have hfun : (fun y' ↦ deriv (fun x' ↦ u (x', y')) x) = fun y' ↦ wx (x, y') := by
      ext y'; exact deriv_fst_eq_fderiv_apply hu_diff x y'
    rw [hfun]
    refine (norm_iteratedDeriv_snd_le hwx x y).trans ?_
    refine (norm_iteratedFDeriv_clm_apply_const hf3.contDiffAt le_rfl).trans ?_
    have hc : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [hc, one_mul, norm_iteratedFDeriv_fderiv]
    exact hM₄ (x, y)

/-- **Quantitative 2D $C^4$ value error bound ($O(\Delta x^4 + \Delta y^4)$)**: if `0 < dx`,
`0 < dy`, `ContDiff ℝ 4 u`, and `∀ p, ‖iteratedFDeriv ℝ 4 u p‖ ≤ M₄`, then for every
`(x, y) : ℝ × ℝ`,
`|u (x, y) - sampleBicubicHermiteInterp dx dy u (x, y)| ≤ M₄ / 128 * (dx ^ 4 + dy ^ 4)`. -/
theorem abs_sub_sampleBicubicHermiteInterp_le {dx dy M₄ : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 4 u p‖ ≤ M₄) (x y : ℝ) :
    |u (x, y) - sampleBicubicHermiteInterp dx dy u (x, y)| ≤
      M₄ / 128 * (dx ^ 4 + dy ^ 4) := by
  have hM0 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ (x, y))
  obtain ⟨h1, h2, h3, _⟩ := directional_bounds_of_iteratedFDeriv_four hu hM₄
  refine (abs_sub_sampleBicubicHermiteInterp_le_anisotropic hdx hdy hu h1 h2 h3 x y).trans ?_
  have hyoung : dx ^ 3 * dy ≤ 3 / 4 * dx ^ 4 + 1 / 4 * dy ^ 4 := by
    have hnn : 0 ≤ (dx - dy) ^ 2 * (3 * dx ^ 2 + 2 * dx * dy + dy ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hyoung hM0
  have hx4 : 0 ≤ M₄ * dx ^ 4 := mul_nonneg hM0 (pow_nonneg hdx.le 4)
  have hy4 : 0 ≤ M₄ * dy ^ 4 := mul_nonneg hM0 (pow_nonneg hdy.le 4)
  linarith

/-- **Quantitative 2D $C^4$ $x$-partial-derivative error bound ($O(\Delta x^3 + \Delta y^3)$)**:
if `0 < dx`, `0 < dy`, `ContDiff ℝ 4 u`, and `∀ p, ‖iteratedFDeriv ℝ 4 u p‖ ≤ M₄`, then for every
`(x, y) : ℝ × ℝ`,
`|∂_x u(x, y) - ∂_x H_{dx, dy}[u](x, y)| ≤ M₄ / 12 * (dx ^ 3 + dy ^ 3)`. -/
theorem abs_deriv_fst_sub_sampleBicubicHermiteInterp_le {dx dy M₄ : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 4 u p‖ ≤ M₄) (x y : ℝ) :
    |deriv (fun x' ↦ u (x', y)) x -
      deriv (fun x' ↦ sampleBicubicHermiteInterp dx dy u (x', y)) x| ≤
      M₄ / 12 * (dx ^ 3 + dy ^ 3) := by
  have hM0 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ (x, y))
  obtain ⟨h1, _, h3, h4⟩ := directional_bounds_of_iteratedFDeriv_four hu hM₄
  refine (abs_deriv_fst_sub_sampleBicubicHermiteInterp_le_anisotropic hdx hdy hu h1 h3 h4 x y).trans
    ?_
  have hyoung : dx ^ 2 * dy ≤ 2 / 3 * dx ^ 3 + 1 / 3 * dy ^ 3 := by
    have hnn : 0 ≤ (dx - dy) ^ 2 * (2 * dx + dy) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hyoung hM0
  have hy3 : 0 ≤ M₄ * dy ^ 3 := mul_nonneg hM0 (pow_nonneg hdy.le 3)
  linarith

/-- **Quantitative 2D $C^4$ $y$-partial-derivative error bound ($O(\Delta x^3 + \Delta y^3)$)**:
if `0 < dx`, `0 < dy`, `ContDiff ℝ 4 u`, and `∀ p, ‖iteratedFDeriv ℝ 4 u p‖ ≤ M₄`, then for every
`(x, y) : ℝ × ℝ`,
`|∂_y u(x, y) - ∂_y H_{dx, dy}[u](x, y)| ≤ M₄ / 12 * (dx ^ 3 + dy ^ 3)`. -/
theorem abs_deriv_snd_sub_sampleBicubicHermiteInterp_le {dx dy M₄ : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hM₄ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 4 u p‖ ≤ M₄) (x y : ℝ) :
    |deriv (fun y' ↦ u (x, y')) y -
      deriv (fun y' ↦ sampleBicubicHermiteInterp dx dy u (x, y')) y| ≤
      M₄ / 12 * (dx ^ 3 + dy ^ 3) := by
  have hM0 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ (x, y))
  obtain ⟨_, h2, h3, h4⟩ := directional_bounds_of_iteratedFDeriv_four hu hM₄
  refine (abs_deriv_snd_sub_sampleBicubicHermiteInterp_le_anisotropic hdx hdy hu h2 h4 h3 x y).trans
    ?_
  have hyoung : dy ^ 2 * dx ≤ 2 / 3 * dy ^ 3 + 1 / 3 * dx ^ 3 := by
    have hnn : 0 ≤ (dy - dx) ^ 2 * (2 * dy + dx) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hyoung hM0
  have hx3 : 0 ≤ M₄ * dx ^ 3 := mul_nonneg hM0 (pow_nonneg hdx.le 3)
  linarith

end TwoDimensionalErrorBounds

section PolynomialExactnessAndSharpness

/-- Exact reproduction of tensor-product cubic polynomials $u(x, y) = P(x) Q(y)$ (`P.degree ≤ 3`,
`Q.degree ≤ 3`) by `sampleBicubicHermiteInterp` when `0 < dx` and `0 < dy`. -/
theorem sampleBicubicHermiteInterp_reproduces_mul_cubic {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {P Q : ℝ[X]} (hP : P.degree ≤ 3) (hQ : Q.degree ≤ 3) (x y : ℝ) :
    sampleBicubicHermiteInterp dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) (x, y) =
      P.eval x * Q.eval y := by
  have hdP : ∀ z c : ℝ, deriv (fun x' ↦ P.eval x' * c) z = deriv (fun x' ↦ P.eval x') z * c := by
    intro z c
    exact (((P.hasDerivAt z).mul_const c).deriv).trans (by rw [(P.hasDerivAt z).deriv])
  have hdQ : ∀ z c : ℝ, deriv (fun y' ↦ c * Q.eval y') z = c * deriv (fun y' ↦ Q.eval y') z := by
    intro z c
    exact (((Q.hasDerivAt z).const_mul c).deriv).trans (by rw [(Q.hasDerivAt z).deriv])
  rw [sampleBicubicHermiteInterp_apply, bicubicHermiteInterp_eq_cubicHermiteInterp_y]
  have hVx : (fun m : ℤ ↦ cubicHermiteInterp dx
      (fun k ↦ sampleGrid2D dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m)
      (fun k ↦ sampleGrid2DDerivX dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m) x) =
      P.eval x • sampleUniformGrid dy (fun y' ↦ Q.eval y') := by
    ext m
    have hV : (fun k : ℤ ↦ sampleGrid2D dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m) =
        Q.eval (uniformGridNode dy m) • sampleUniformGrid dx (fun x' ↦ P.eval x') := by
      ext k; simp [sampleGrid2D_apply, sampleUniformGrid_apply, mul_comm]
    have hD : (fun k : ℤ ↦ sampleGrid2DDerivX dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m) =
        Q.eval (uniformGridNode dy m) •
          sampleUniformGrid dx (deriv (fun x' ↦ P.eval x')) := by
      ext k; simp [sampleGrid2DDerivX_apply, sampleUniformGrid_apply, hdP, mul_comm]
    rw [hV, hD, cubicHermiteInterp_smul, cubicHermiteInterp_reproduces_cubic hdx hP x]
    simp [sampleUniformGrid_apply, mul_comm]
  have hDyx : (fun m : ℤ ↦ cubicHermiteInterp dx
      (fun k ↦ sampleGrid2DDerivY dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m)
      (fun k ↦ sampleGrid2DDerivXY dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m) x) =
      P.eval x • sampleUniformGrid dy (deriv (fun y' ↦ Q.eval y')) := by
    ext m
    have hV : (fun k : ℤ ↦ sampleGrid2DDerivY dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m) =
        deriv (fun y' ↦ Q.eval y') (uniformGridNode dy m) •
          sampleUniformGrid dx (fun x' ↦ P.eval x') := by
      ext k; simp [sampleGrid2DDerivY_apply, sampleUniformGrid_apply, mul_comm]
    have hD : (fun k : ℤ ↦ sampleGrid2DDerivXY dx dy (fun p ↦ P.eval p.1 * Q.eval p.2) k m) =
        deriv (fun y' ↦ Q.eval y') (uniformGridNode dy m) •
          sampleUniformGrid dx (deriv (fun x' ↦ P.eval x')) := by
      ext k
      simp only [sampleGrid2DDerivXY_apply, sampleUniformGrid_apply, Pi.smul_apply, smul_eq_mul]
      have hinner : (fun x' ↦ deriv (fun y' ↦ P.eval x' * Q.eval y') (uniformGridNode dy m)) =
          fun x' ↦ P.eval x' * deriv (fun y' ↦ Q.eval y') (uniformGridNode dy m) := by
        ext x'; exact hdQ (uniformGridNode dy m) (P.eval x')
      rw [hinner, hdP, mul_comm]
    rw [hV, hD, cubicHermiteInterp_smul, cubicHermiteInterp_reproduces_cubic hdx hP x]
    simp [sampleUniformGrid_apply, mul_comm]
  rw [hVx, hDyx, cubicHermiteInterp_smul, cubicHermiteInterp_reproduces_cubic hdy hQ y]

/-- Separable two-dimensional quartic cell-center sharpness witness
$w_{\Delta x, \Delta y}(x, y) = x^2(x - \Delta x)^2 + y^2(y - \Delta y)^2$. -/
def quarticBicubicWitness (dx dy : ℝ) (p : ℝ × ℝ) : ℝ :=
  quarticHermiteWitness dx p.1 + quarticHermiteWitness dy p.2

lemma quarticBicubicWitness_def (dx dy : ℝ) :
    quarticBicubicWitness dx dy =
      fun p ↦ quarticHermiteWitness dx p.1 + quarticHermiteWitness dy p.2 := rfl

@[simp, grind =] lemma quarticBicubicWitness_apply (dx dy : ℝ) (p : ℝ × ℝ) :
    quarticBicubicWitness dx dy p =
      quarticHermiteWitness dx p.1 + quarticHermiteWitness dy p.2 := rfl

/-- At the cell center `(dx / 2, dy / 2)` (`0 < dx`, `0 < dy`), `sampleBicubicHermiteInterp`
vanishes on `quarticBicubicWitness dx dy`. -/
theorem sampleBicubicHermiteInterp_quarticBicubicWitness_center {dx dy : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) :
    sampleBicubicHermiteInterp dx dy (quarticBicubicWitness dx dy) (dx / 2, dy / 2) = 0 := by
  rw [sampleBicubicHermiteInterp_apply]
  have hsep := bicubicHermiteInterp_separable dx dy
    (V := sampleGrid2D dx dy (quarticBicubicWitness dx dy))
    (Dx := sampleGrid2DDerivX dx dy (quarticBicubicWitness dx dy))
    (Dy := sampleGrid2DDerivY dx dy (quarticBicubicWitness dx dy))
    (Dxy := sampleGrid2DDerivXY dx dy (quarticBicubicWitness dx dy))
    (A := sampleUniformGrid dx (quarticHermiteWitness dx))
    (DA := sampleUniformGrid dx (deriv (quarticHermiteWitness dx)))
    (B := sampleUniformGrid dy (quarticHermiteWitness dy))
    (DB := sampleUniformGrid dy (deriv (quarticHermiteWitness dy)))
    (fun i j ↦ by simp only [sampleGrid2D_apply, quarticBicubicWitness_apply,
      sampleUniformGrid_apply])
    (fun i j ↦ by simp only [sampleGrid2DDerivX_apply, quarticBicubicWitness_apply,
      sampleUniformGrid_apply, deriv_add_const])
    (fun i j ↦ by simp only [sampleGrid2DDerivY_apply, quarticBicubicWitness_apply,
      sampleUniformGrid_apply, deriv_const_add])
    (fun i j ↦ by
      simp only [sampleGrid2DDerivXY_apply, quarticBicubicWitness_apply]
      have h1 : (fun x' ↦ deriv (fun y' ↦ quarticHermiteWitness dx x' +
          quarticHermiteWitness dy y') (uniformGridNode dy j)) =
          fun _ ↦ deriv (quarticHermiteWitness dy) (uniformGridNode dy j) := by
        ext x'; exact deriv_const_add _
      rw [h1, deriv_const])
    (dx / 2) (dy / 2)
  rw [hsep, cubicHermiteInterp_quarticHermiteWitness_midpoint hdx,
    cubicHermiteInterp_quarticHermiteWitness_midpoint hdy, add_zero]

/-- Two-dimensional cell-center quartic sharpness: for `0 < dx` and `0 < dy`, the bicubic Hermite
interpolation error of `quarticBicubicWitness dx dy` at `(dx / 2, dy / 2)` equals
`(24 / 384) * (dx ^ 4 + dy ^ 4) = (dx ^ 4 + dy ^ 4) / 16`. -/
theorem abs_sub_sampleBicubicHermiteInterp_quarticBicubicWitness_center {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) :
    |quarticBicubicWitness dx dy (dx / 2, dy / 2) -
      sampleBicubicHermiteInterp dx dy (quarticBicubicWitness dx dy) (dx / 2, dy / 2)| =
      (24 : ℝ) / 384 * (dx ^ 4 + dy ^ 4) := by
  rw [sampleBicubicHermiteInterp_quarticBicubicWitness_center hdx hdy, sub_zero,
    quarticBicubicWitness_apply, quarticHermiteWitness_apply, quarticHermiteWitness_apply]
  have hval : (dx / 2) ^ 2 * (dx / 2 - dx) ^ 2 + (dy / 2) ^ 2 * (dy / 2 - dy) ^ 2 =
      (24 : ℝ) / 384 * (dx ^ 4 + dy ^ 4) := by ring
  rw [hval, abs_of_pos (by positivity)]

end PolynomialExactnessAndSharpness

end NumericalAnalysis
