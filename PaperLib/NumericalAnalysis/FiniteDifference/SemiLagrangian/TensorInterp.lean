module

public import PaperLib.NumericalAnalysis.Interpolation.TensorHat
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Euclidean $\mathbb{Q}_1$ Tensor-Product Interpolation and $C^1$ Consistency

This module lifts regular-grid multilinear $\mathbb{Q}_1$ tensor-product hat interpolation from
`PaperLib.NumericalAnalysis.Interpolation.TensorHat` (`Fin d → ℝ`, $\ell^\infty$ metric) to
`EuclideanSpace ℝ (Fin d)` ($\ell^2$ inner-product metric) in namespace
`PaperLib.NumericalAnalysis`, establishing exact affine reproduction for inner-product functionals
and first-order $o(\Delta x)$ Taylor consistency for $C^1$ functions under standard Lean axioms.

## Main definitions

- `PaperLib.NumericalAnalysis.euclidGridNode`: regular lattice node embedded in
  `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.NumericalAnalysis.euclidGridInterp`: multilinear $\mathbb{Q}_1$ tensor-product
  regular-grid interpolant on `EuclideanSpace ℝ (Fin d)`.

## Main results

- `PaperLib.NumericalAnalysis.euclidGridNode_def`,
  `PaperLib.NumericalAnalysis.euclidGridNode_apply`,
  `PaperLib.NumericalAnalysis.ofLp_euclidGridNode`,
  `PaperLib.NumericalAnalysis.euclidGridNode_zero`,
  `PaperLib.NumericalAnalysis.euclidGridNode_add`,
  `PaperLib.NumericalAnalysis.euclidGridNode_injective`: Euclidean lattice node API and
  injectivity for nonzero step size.
- `PaperLib.NumericalAnalysis.euclidGridInterp_def`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_zero`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_const`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_gridNode`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_add`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_sub`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_smul`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_add_const`: algebraic linearity, nodality, and
  constant/shift equivariance.
- `PaperLib.NumericalAnalysis.dist_euclidGridNode_le_of_mem_activeGridCell`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_mono`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_le_of_le`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_mono_of_ball`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_mono_of_closedBall`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_mem_Icc`,
  `PaperLib.NumericalAnalysis.abs_euclidGridInterp_sub_le`,
  `PaperLib.NumericalAnalysis.abs_euclidGridInterp_sub_le_of_forall`,
  `PaperLib.NumericalAnalysis.continuous_euclidGridInterp`,
  `PaperLib.NumericalAnalysis.abs_euclidGridInterp_sub_le_of_lip`: Euclidean cell bounds,
  monotonicity, discrete maximum principle, $\ell^\infty$ nonexpansivity, continuity, and global
  $O(\sqrt{d}\,\Delta x)$ Lipschitz error.
- `PaperLib.NumericalAnalysis.euclidGridInterp_affine_clm`,
  `PaperLib.NumericalAnalysis.euclidGridInterp_affine`,
  `PaperLib.NumericalAnalysis.exists_euclidGridInterp_sub_le_mul_of_contDiffAt`: exact affine
  reproduction and first-order $o(\Delta x)$ Taylor consistency for $C^1$ functions.

## References

- Maurizio Falcone and Roberto Ferretti, *Semi-Lagrangian Approximation Schemes for Linear and
  Hamilton-Jacobi Equations*, SIAM, 2013, `doi:10.1137/1.9781611973051`.
- Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  Texts in Applied Mathematics, Springer, New York, 2007, `doi:10.1007/978-0-387-75934-0`.
-/

public section

namespace PaperLib.NumericalAnalysis

open scoped InnerProductSpace

section EuclidGridNode

variable {d : ℕ}

/-- Regular lattice node `z ↦ WithLp.toLp 2 (gridNode Δx z)` in `EuclideanSpace ℝ (Fin d)`. -/
def euclidGridNode (Δx : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (gridNode Δx z)

/-- Definitional expansion of `euclidGridNode`. -/
lemma euclidGridNode_def (Δx : ℝ) (z : Fin d → ℤ) :
    euclidGridNode Δx z = WithLp.toLp 2 (gridNode Δx z) := by rfl

/-- Coordinatewise evaluation of `euclidGridNode`. -/
@[simp, grind =]
lemma euclidGridNode_apply (Δx : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    euclidGridNode Δx z i = (z i : ℝ) * Δx := by
  simp [euclidGridNode_def, gridNode_apply]

/-- Underlying tuple of `euclidGridNode Δx z`. -/
@[simp, grind =]
lemma ofLp_euclidGridNode (Δx : ℝ) (z : Fin d → ℤ) :
    (euclidGridNode Δx z).ofLp = gridNode Δx z := by rfl

/-- The zero lattice index maps to the origin in `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
lemma euclidGridNode_zero (Δx : ℝ) : euclidGridNode (d := d) Δx 0 = 0 := by
  ext i
  simp

/-- Additivity of `euclidGridNode Δx` with respect to lattice indices. -/
theorem euclidGridNode_add (Δx : ℝ) (z w : Fin d → ℤ) :
    euclidGridNode Δx (z + w) = euclidGridNode Δx z + euclidGridNode Δx w := by
  ext i
  simp [add_mul]

/-- Injectivity of `euclidGridNode Δx` for every nonzero mesh step `Δx ≠ 0`. -/
theorem euclidGridNode_injective {Δx : ℝ} (hΔx : Δx ≠ 0) :
    Function.Injective (euclidGridNode (d := d) Δx) := by
  intro z w h
  apply gridNode_injective hΔx
  exact congrArg WithLp.ofLp h

end EuclidGridNode

section EuclidGridInterp

variable {d : ℕ}

/-- Multilinear $\mathbb{Q}_1$ tensor-product regular-grid interpolant on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclidGridInterp (Δx : ℝ) (φ : (Fin d → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gridTensorInterp Δx φ x.ofLp

/-- Definitional expansion of `euclidGridInterp`. -/
lemma euclidGridInterp_def (Δx : ℝ) (φ : (Fin d → ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx φ x = gridTensorInterp Δx φ x.ofLp := by rfl

/-- Interpolating the zero grid function returns `0`. -/
@[simp, grind =]
theorem euclidGridInterp_zero (Δx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (0 : (Fin d → ℤ) → ℝ) x = 0 := by
  simp [euclidGridInterp_def]

/-- Exact reproduction of constant grid functions for `Δx > 0`. -/
@[simp]
theorem euclidGridInterp_const {Δx : ℝ} (hΔx : 0 < Δx) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (fun _ ↦ c) x = c := by
  rw [euclidGridInterp_def, gridTensorInterp_const hΔx]

/-- Nodal interpolation identity `euclidGridInterp Δx φ (euclidGridNode Δx z) = φ z`
for `Δx > 0`. -/
@[simp, grind =]
theorem euclidGridInterp_gridNode {Δx : ℝ} (hΔx : 0 < Δx) (φ : (Fin d → ℤ) → ℝ)
    (z : Fin d → ℤ) :
    euclidGridInterp Δx φ (euclidGridNode Δx z) = φ z := by
  rw [euclidGridInterp_def, ofLp_euclidGridNode, gridTensorInterp_gridNode hΔx]

/-- Additivity of `euclidGridInterp` in the nodal values. -/
@[simp, grind =]
theorem euclidGridInterp_add (Δx : ℝ) (φ ψ : (Fin d → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (φ + ψ) x =
      euclidGridInterp Δx φ x + euclidGridInterp Δx ψ x := by
  rw [euclidGridInterp_def, gridTensorInterp_add, euclidGridInterp_def, euclidGridInterp_def]

/-- Subtractivity of `euclidGridInterp` in the nodal values. -/
@[simp, grind =]
theorem euclidGridInterp_sub (Δx : ℝ) (φ ψ : (Fin d → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (φ - ψ) x =
      euclidGridInterp Δx φ x - euclidGridInterp Δx ψ x := by
  rw [euclidGridInterp_def, gridTensorInterp_sub, euclidGridInterp_def, euclidGridInterp_def]

/-- Scalar homogeneity of `euclidGridInterp` in the nodal values. -/
@[simp, grind =]
theorem euclidGridInterp_smul (Δx c : ℝ) (φ : (Fin d → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (c • φ) x = c * euclidGridInterp Δx φ x := by
  rw [euclidGridInterp_def, gridTensorInterp_smul, euclidGridInterp_def]

/-- Shift by a constant under `euclidGridInterp` for `Δx > 0`. -/
@[simp]
theorem euclidGridInterp_add_const {Δx : ℝ} (hΔx : 0 < Δx) (φ : (Fin d → ℤ) → ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (fun z ↦ φ z + c) x = euclidGridInterp Δx φ x + c := by
  change euclidGridInterp Δx (φ + fun _ ↦ c) x = euclidGridInterp Δx φ x + c
  rw [euclidGridInterp_add, euclidGridInterp_const hΔx]

/-- Euclidean distance bound `dist (euclidGridNode Δx z) x ≤ √d * Δx` for every active
cell vertex `z ∈ activeGridCell Δx x.ofLp` when `Δx > 0`. -/
theorem dist_euclidGridNode_le_of_mem_activeGridCell {Δx : ℝ} (hΔx : 0 < Δx)
    {z : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} (hz : z ∈ activeGridCell Δx x.ofLp) :
    dist (euclidGridNode Δx z) x ≤ Real.sqrt d * Δx := by
  rw [EuclideanSpace.dist_eq]
  have hsq : ∑ i : Fin d, dist (euclidGridNode Δx z i) (x i) ^ 2 ≤ (d : ℝ) * Δx ^ 2 := by
    calc ∑ i : Fin d, dist (euclidGridNode Δx z i) (x i) ^ 2
        ≤ ∑ _ : Fin d, Δx ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |euclidGridNode Δx z i - x i| ≤ Δx := by
            simpa [euclidGridNode_apply, gridNode_apply] using
              abs_gridNode_sub_le_of_mem_activeGridCell hΔx hz i
          have hpair := abs_le.mp hi
          rw [Real.dist_eq, sq_abs]
          exact sq_le_sq' hpair.1 hpair.2
      _ = (d : ℝ) * Δx ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, dist (euclidGridNode Δx z i) (x i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * Δx ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * Real.sqrt (Δx ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * Δx := by rw [Real.sqrt_sq hΔx.le]

/-- Local monotonicity of `euclidGridInterp` on the active cell `activeGridCell Δx x.ofLp`. -/
theorem euclidGridInterp_mono {Δx : ℝ} {φ ψ : (Fin d → ℤ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ∀ z ∈ activeGridCell Δx x.ofLp, φ z ≤ ψ z) :
    euclidGridInterp Δx φ x ≤ euclidGridInterp Δx ψ x :=
  gridTensorInterp_mono h

/-- Global monotonicity of `euclidGridInterp`. -/
theorem euclidGridInterp_le_of_le (Δx : ℝ) {φ ψ : (Fin d → ℤ) → ℝ} (h : φ ≤ ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx φ x ≤ euclidGridInterp Δx ψ x :=
  gridTensorInterp_le_of_le Δx h x.ofLp

/-- Local open-ball monotonicity of `euclidGridInterp`: if `dist x x₀ + √d * Δx < r`, then
pointwise order on grid nodes inside `Metric.ball x₀ r` implies order of interpolants at `x`. -/
theorem euclidGridInterp_mono_of_ball {Δx r : ℝ} (hΔx : 0 < Δx)
    {φ ψ : (Fin d → ℤ) → ℝ} {x x₀ : EuclideanSpace ℝ (Fin d)}
    (hr : dist x x₀ + Real.sqrt d * Δx < r)
    (h : ∀ z : Fin d → ℤ, euclidGridNode Δx z ∈ Metric.ball x₀ r → φ z ≤ ψ z) :
    euclidGridInterp Δx φ x ≤ euclidGridInterp Δx ψ x := by
  refine euclidGridInterp_mono fun z hz ↦ h z ?_
  rw [Metric.mem_ball]
  have hz_le := dist_euclidGridNode_le_of_mem_activeGridCell hΔx hz
  linarith [dist_triangle (euclidGridNode Δx z) x x₀]

/-- Local closed-ball monotonicity of `euclidGridInterp`: if `dist x x₀ + √d * Δx ≤ r`, then
pointwise order on grid nodes inside `Metric.closedBall x₀ r` implies order at `x`. -/
theorem euclidGridInterp_mono_of_closedBall {Δx r : ℝ} (hΔx : 0 < Δx)
    {φ ψ : (Fin d → ℤ) → ℝ} {x x₀ : EuclideanSpace ℝ (Fin d)}
    (hr : dist x x₀ + Real.sqrt d * Δx ≤ r)
    (h : ∀ z : Fin d → ℤ, euclidGridNode Δx z ∈ Metric.closedBall x₀ r → φ z ≤ ψ z) :
    euclidGridInterp Δx φ x ≤ euclidGridInterp Δx ψ x := by
  refine euclidGridInterp_mono fun z hz ↦ h z ?_
  rw [Metric.mem_closedBall]
  have hz_le := dist_euclidGridNode_le_of_mem_activeGridCell hΔx hz
  linarith [dist_triangle (euclidGridNode Δx z) x x₀]

/-- Discrete maximum/minimum principle (convex-hull enclosure) for `euclidGridInterp`. -/
theorem euclidGridInterp_mem_Icc {Δx m M : ℝ} (hΔx : 0 < Δx) {φ : (Fin d → ℤ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ∀ z ∈ activeGridCell Δx x.ofLp, φ z ∈ Set.Icc m M) :
    euclidGridInterp Δx φ x ∈ Set.Icc m M :=
  gridTensorInterp_mem_Icc hΔx h

/-- Local `ℓ^∞` nonexpansivity of `euclidGridInterp` on the active cell. -/
theorem abs_euclidGridInterp_sub_le {Δx M : ℝ} (hΔx : 0 < Δx)
    (φ ψ : (Fin d → ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hM : ∀ z ∈ activeGridCell Δx x.ofLp, |φ z - ψ z| ≤ M) :
    |euclidGridInterp Δx φ x - euclidGridInterp Δx ψ x| ≤ M :=
  abs_gridTensorInterp_sub_le hΔx φ ψ x.ofLp hM

/-- Global `ℓ^∞` nonexpansivity of `euclidGridInterp`. -/
theorem abs_euclidGridInterp_sub_le_of_forall {Δx M : ℝ} (hΔx : 0 < Δx)
    (φ ψ : (Fin d → ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (hM : ∀ z, |φ z - ψ z| ≤ M) :
    |euclidGridInterp Δx φ x - euclidGridInterp Δx ψ x| ≤ M :=
  abs_euclidGridInterp_sub_le hΔx φ ψ x fun z _ ↦ hM z

/-- Continuity of `x ↦ euclidGridInterp Δx φ x` on `EuclideanSpace ℝ (Fin d)` for `Δx > 0`. -/
theorem continuous_euclidGridInterp {Δx : ℝ} (hΔx : 0 < Δx) (φ : (Fin d → ℤ) → ℝ) :
    Continuous (euclidGridInterp Δx φ) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ gridTensorInterp Δx φ x.ofLp
  exact (continuous_gridTensorInterp hΔx φ).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous

/-- First-order `O(√d * Δx)` interpolation error for a Euclidean-Lipschitz function. -/
theorem abs_euclidGridInterp_sub_le_of_lip {Δx L : ℝ} (hΔx : 0 < Δx) (hL : 0 ≤ L)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ u v, |φ u - φ v| ≤ L * dist u v)
    (x : EuclideanSpace ℝ (Fin d)) :
    |euclidGridInterp Δx (fun z ↦ φ (euclidGridNode Δx z)) x - φ x| ≤
      L * Real.sqrt d * Δx := by
  have hconst : φ x = euclidGridInterp Δx (fun _ ↦ φ x) x :=
    (euclidGridInterp_const hΔx (φ x) x).symm
  rw [hconst]
  refine abs_euclidGridInterp_sub_le hΔx (fun z ↦ φ (euclidGridNode Δx z)) (fun _ ↦ φ x) x
    fun z hz ↦ ?_
  calc |φ (euclidGridNode Δx z) - φ x|
      ≤ L * dist (euclidGridNode Δx z) x := hφ (euclidGridNode Δx z) x
    _ ≤ L * (Real.sqrt d * Δx) :=
        mul_le_mul_of_nonneg_left (dist_euclidGridNode_le_of_mem_activeGridCell hΔx hz) hL
    _ = L * Real.sqrt d * Δx := by ring

end EuclidGridInterp

section AffineAndConsistency

variable {d : ℕ}

/-- Exact reproduction of affine continuous-linear functionals `y ↦ c + L (y - x₀)` on
`EuclideanSpace ℝ (Fin d)` for `Δx > 0`. -/
theorem euclidGridInterp_affine_clm {Δx : ℝ} (hΔx : 0 < Δx) (c : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x₀ y : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (fun z ↦ c + L (euclidGridNode Δx z - x₀)) y = c + L (y - x₀) := by
  let L' : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    L.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  let A : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u ↦ c + L (WithLp.toLp 2 u - x₀)
      linear := L'
      map_vadd' := fun p v ↦ by
        have hsub : WithLp.toLp 2 (v + p) - x₀ =
            WithLp.toLp 2 v + (WithLp.toLp 2 p - x₀) := by
          ext i
          simp [WithLp.toLp_add]
          ring
        change c + L (WithLp.toLp 2 (v + p) - x₀) =
          L (WithLp.toLp 2 v) + (c + L (WithLp.toLp 2 p - x₀))
        rw [hsub, map_add]
        ring }
  have hA_node : ∀ z : Fin d → ℤ,
      c + L (euclidGridNode Δx z - x₀) = A (gridNode Δx z) := fun z ↦ rfl
  have hA_y : c + L (y - x₀) = A y.ofLp := rfl
  simp_rw [hA_node]
  rw [euclidGridInterp_def, gridTensorInterp_affineMap hΔx A y.ofLp, ← hA_y]

/-- Exact reproduction of affine inner-product functionals `y ↦ c + ⟪p, y - x₀⟫_ℝ` on
`EuclideanSpace ℝ (Fin d)` for `Δx > 0`. -/
theorem euclidGridInterp_affine {Δx : ℝ} (hΔx : 0 < Δx) (c : ℝ)
    (p x₀ y : EuclideanSpace ℝ (Fin d)) :
    euclidGridInterp Δx (fun z ↦ c + ⟪p, euclidGridNode Δx z - x₀⟫_ℝ) y =
      c + ⟪p, y - x₀⟫_ℝ :=
  euclidGridInterp_affine_clm hΔx c (innerSL ℝ p) x₀ y

/-- First-order $o(\Delta x)$ interpolation consistency for functions that are $C^1$ at $x_0$:
for every `ε > 0`, there exists `δ > 0` such that whenever `0 < Δx < δ / 2` and
`y ∈ Metric.ball x₀ (δ / 2)`, the multilinear interpolant satisfies
`|euclidGridInterp Δx (fun z ↦ φ (euclidGridNode Δx z)) y - φ y| ≤ ε * Δx`. -/
theorem exists_euclidGridInterp_sub_le_mul_of_contDiffAt
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 1 φ x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Δx : ℝ} {y : EuclideanSpace ℝ (Fin d)},
      0 < Δx → Δx < δ / 2 → y ∈ Metric.ball x₀ (δ / 2) →
      |euclidGridInterp Δx (fun z ↦ φ (euclidGridNode Δx z)) y - φ y| ≤ ε * Δx := by
  let ε' : ℝ := ε / (Real.sqrt d + 1)
  have hdenom : 0 < Real.sqrt d + 1 := by positivity
  have hε' : 0 < ε' := div_pos hε hdenom
  obtain ⟨r₀, hr₀, hdiff⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hφ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt_one)
  obtain ⟨r₁, hr₁, hcont⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hφ.continuousAt_fderiv one_ne_zero).eventually (Metric.ball_mem_nhds _ (half_pos hε')))
  let r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let δ : ℝ := r / (Real.sqrt d + 1)
  have hδ : 0 < δ := div_pos hr hdenom
  refine ⟨δ, hδ, fun {Δx y} hΔx hΔx_lt hy ↦ ?_⟩
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball] at hy ⊢
    have hmul : δ / 2 ≤ r / 2 := by
      have hr2 : r / (Real.sqrt d + 1) ≤ r :=
        div_le_self hr.le (by linarith [Real.sqrt_nonneg d])
      exact div_le_div_of_nonneg_right hr2 (by norm_num)
    linarith
  have hy_aff : φ y =
      euclidGridInterp Δx (fun z ↦ φ y + fderiv ℝ φ y (euclidGridNode Δx z - y)) y := by
    rw [euclidGridInterp_affine_clm hΔx, sub_self, map_zero, add_zero]
  rw [hy_aff]
  refine abs_euclidGridInterp_sub_le hΔx _ _ y fun z hz ↦ ?_
  have hz_ball : euclidGridNode Δx z ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball] at hy ⊢
    have hz_dist := dist_euclidGridNode_le_of_mem_activeGridCell hΔx hz
    have hsum_lt : Real.sqrt d * Δx + dist y x₀ < (Real.sqrt d + 1) * (δ / 2) := by
      have h1 : Real.sqrt d * Δx ≤ Real.sqrt d * (δ / 2) :=
        mul_le_mul_of_nonneg_left hΔx_lt.le (Real.sqrt_nonneg d)
      nlinarith
    have hδ_eq : (Real.sqrt d + 1) * (δ / 2) = r / 2 := by
      dsimp [δ]
      field_simp [hdenom.ne']
    linarith [dist_triangle (euclidGridNode Δx z) y x₀]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ φ u - fderiv ℝ φ y u
  have hg_fderiv : ∀ w ∈ Metric.ball x₀ r,
      HasFDerivAt g (fderiv ℝ φ w - fderiv ℝ φ y) w := fun w hw ↦
    (hdiff w (Metric.ball_subset_ball (min_le_left _ _) hw)).hasFDerivAt.sub
      (fderiv ℝ φ y).hasFDerivAt
  have hg_bound : ∀ w ∈ Metric.ball x₀ r, ‖fderiv ℝ φ w - fderiv ℝ φ y‖ ≤ ε' := fun w hw ↦ by
    have hw1 : dist (fderiv ℝ φ w) (fderiv ℝ φ x₀) < ε' / 2 :=
      hcont w (Metric.ball_subset_ball (min_le_right _ _) hw)
    have hy1 : dist (fderiv ℝ φ y) (fderiv ℝ φ x₀) < ε' / 2 :=
      hcont y (Metric.ball_subset_ball (min_le_right _ _) hy_ball)
    rw [dist_eq_norm] at hw1 hy1
    have htri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ φ w) (fderiv ℝ φ x₀) (fderiv ℝ φ y)
    rw [norm_sub_rev (fderiv ℝ φ x₀) (fderiv ℝ φ y)] at htri
    linarith
  have hmvt := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw ↦ (hg_fderiv w hw).hasFDerivWithinAt) hg_bound hy_ball hz_ball
  have hdiff_eq : φ (euclidGridNode Δx z) - (φ y + fderiv ℝ φ y (euclidGridNode Δx z - y)) =
      g (euclidGridNode Δx z) - g y := by
    simp only [g, map_sub]
    ring
  rw [hdiff_eq, ← Real.norm_eq_abs, ← dist_eq_norm]
  calc ‖g (euclidGridNode Δx z) - g y‖
      ≤ ε' * ‖euclidGridNode Δx z - y‖ := hmvt
    _ = ε' * dist (euclidGridNode Δx z) y := by rw [dist_eq_norm]
    _ ≤ ε' * (Real.sqrt d * Δx) :=
        mul_le_mul_of_nonneg_left (dist_euclidGridNode_le_of_mem_activeGridCell hΔx hz) hε'.le
    _ ≤ ε' * ((Real.sqrt d + 1) * Δx) := by gcongr; linarith
    _ = ε * Δx := by
        dsimp [ε']
        field_simp [hdenom.ne']

end AffineAndConsistency

section Witnesses

/-- Concrete `Fin 2` Euclidean affine reproduction witness at an interior point `(1 / 2, 1 / 4)`. -/
private theorem euclidGridInterp_witness_fin2_affine :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[2, -3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 4]
    euclidGridInterp (1 / 2 : ℝ) (fun z ↦ (5 : ℝ) + ⟪p, euclidGridNode (1 / 2) z - x₀⟫_ℝ) y =
      13 / 4 := by
  intro p x₀ y
  rw [euclidGridInterp_affine (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [p, x₀, y, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Step-size sharpness witness at `Δx = 0`: constant reproduction fails when `Δx > 0`
is omitted on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem euclidGridInterp_sharpness_step_zero :
    euclidGridInterp (d := 2) 0 (fun _ ↦ (1 : ℝ)) 0 = 4 := by
  rw [euclidGridInterp_def, gridTensorInterp_def]
  have hconst : ∀ z ∈ activeGridCell (ι := Fin 2) 0 (0 : EuclideanSpace ℝ (Fin 2)).ofLp,
      gridTensorHat 0 z (0 : EuclideanSpace ℝ (Fin 2)).ofLp * (1 : ℝ) = 1 := fun z _ ↦ by
    simp [gridTensorHat_def]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_activeGridCell]
  norm_num

end Witnesses

end PaperLib.NumericalAnalysis
