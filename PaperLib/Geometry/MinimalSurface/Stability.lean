module

public import PaperLib.Geometry.MeanCurvatureBernstein.ConstantMeanCurvature
public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import PaperLib.Geometry.MinimalSurface.PolarCover

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Divergence-Form Minimal Graph Equation, Area Calibration, and Logarithmic Cutoffs

Foundational analytic pillars for minimal graphs, calibrations, stability, and annular capacity
estimates in arbitrary dimension, specialized to planar domains in `ℝ²`:

1. **Normalized horizontal graph flux (`graphFlux`) and divergence-form minimal graph PDE**:
   `X(u)(x) = (∇ u(x)) / √(1 + ‖∇ u(x)‖²)` assembled from `TauCeti.graphFluxCoord`, its strict
   unit-ball norm bound `‖X(u)(x)‖² = ‖∇ u(x)‖² / (1 + ‖∇ u(x)‖²) < 1`, the exact 2D divergence
   identity `∂_x (X₀(u)) + ∂_y (X₁(u)) = ℳ(u) / W³` derived via
   `TauCeti.graphMeanCurvature_eq_sum_fderiv_graphFluxCoord` and
   `graphMeanCurvature_eq_minimalGraphOp_div`, and `isMinimalGraphOn_iff_div_graphFlux_eq_zero`.
2. **Dimension-independent area density (`areaDensity`) and strict calibration inequality**:
   `A(p) = √(1 + ‖p‖²)` on any real seminormed additive group, bridged to
   `TauCeti.graphAreaElement`; smoothness, Fréchet derivative, gradient, quantitative coercivity
   lower bound `‖q - p‖² / (2 A(p)² A(q)) ≤ A(q) - A(p) - ⟪A(p)⁻¹ • p, q - p⟫_ℝ`, pointwise strict
   calibration inequality (`= 0 ↔ q = p`), and `n`-dimensional / 2D graphical corollaries.
3. **Logarithmic annular capacity cutoffs (`logCutoff`)**: radial cutoff `η_{r₀, R} : E → ℝ` equal
   to `1` for `‖x‖ ≤ r₀`, `log(R / ‖x‖) / log(R / r₀)` on
   `Metric.ball (0 : E) R \ Metric.closedBall 0 r₀`, and `0` for `R ≤ ‖x‖`, with bounds, scaling
   invariance, radial antitonicity, continuity, compact support (`[ProperSpace E]`), `C^n`
   smoothness, exact Fréchet derivative, gradient `-(‖x‖² log(R / r₀))⁻¹ • x`, gradient norm
   `(‖x‖ log(R / r₀))⁻¹`, and 2D specializations on `planarAnnulus`.

## Main declarations

- `MinimalSurface.graphFlux`: flux vector field `X(u)(x) ∈ ℝⁿ` with norm bounds, affine flux,
  2D divergence identities (`div_graphFlux_eq_of_contDiffAt`, `div_graphFlux_eq`,
  `div_graphFlux_eq_rpow`), and `isMinimalGraphOn_iff_div_graphFlux_eq_zero`.
- `MinimalSurface.areaDensity`: nonparametric area density `√(1 + ‖p‖²)`, regularity, derivatives,
  `areaDensity_calibration_lower_bound`, `areaDensity_calibration`,
  `graphAreaElement_calibration`, and `graphAreaElement_calibration_fin2`.
- `MinimalSurface.logCutoff`: radial logarithmic cutoff `η_{r₀, R}`, clamped representation
  `logCutoff_eq_clamped`, bounds, continuity, `hasCompactSupport_logCutoff`,
  `contDiffOn_logCutoff`, `hasFDerivAt_logCutoff`, `fderiv_logCutoff`, `gradient_logCutoff`,
  `norm_gradient_logCutoff`, and `planarAnnulus` API including `graphGradSq_logCutoff`.
- Witnesses: `witness_div_graphFlux_zero`, `witness_div_graphFlux_affine`,
  `witness_div_graphFlux_paraboloid`, `witness_areaDensity_calibration_strict`,
  `witness_areaDensity_calibration_eq`, `witness_logCutoff_values`, `witness_logCutoff_gradient`.
-/

public section

open InnerProductSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Normalized horizontal graph flux and divergence-form minimal graph PDE -/

section GraphFlux

variable {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- Normalized horizontal graph flux `X(u)(x) = (∇ u(x)) / √(1 + ‖∇ u(x)‖²) ∈ ℝⁿ`, assembled
from `TauCeti.graphFluxCoord`. -/
noncomputable def graphFlux : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ TauCeti.graphFluxCoord u i x)

/-- Unfolding identity for `MinimalSurface.graphFlux`. -/
theorem graphFlux_def : graphFlux u x = WithLp.toLp 2 (fun i ↦ TauCeti.graphFluxCoord u i x) :=
  by rfl

/-- Coordinate evaluation of `MinimalSurface.graphFlux`. -/
@[simp, grind =] theorem graphFlux_apply (i : Fin n) :
    graphFlux u x i = TauCeti.graphFluxCoord u i x := by rfl

/-- Scalar-multiple form `graphFlux u x = (TauCeti.graphAreaElement u x)⁻¹ • ∇ u x`. -/
theorem graphFlux_eq_smul_gradient : graphFlux u x = (TauCeti.graphAreaElement u x)⁻¹ • ∇ u x := by
  ext i
  rw [graphFlux_apply, TauCeti.graphFluxCoord_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

private theorem gradient_neg_eq : ∇ (-u) x = -∇ u x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_neg, neg_apply, inner_neg_left, inner_gradient_left]

private theorem gradient_add_const_eq (c : ℝ) : ∇ (fun y ↦ u y + c) x = ∇ u x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_add_const, inner_gradient_left]

/-- `graphFlux` is odd under vertical reflection `u ↦ -u`. -/
@[simp, grind =] theorem graphFlux_neg : graphFlux (-u) x = -graphFlux u x := by
  rw [graphFlux_eq_smul_gradient, graphFlux_eq_smul_gradient, TauCeti.graphAreaElement_apply,
    TauCeti.graphAreaElement_apply, gradient_neg_eq, norm_neg, smul_neg]

/-- `graphFlux` is invariant under vertical translations `u ↦ u + c`. -/
@[simp] theorem graphFlux_add_const (c : ℝ) : graphFlux (fun y ↦ u y + c) x = graphFlux u x := by
  rw [graphFlux_eq_smul_gradient, graphFlux_eq_smul_gradient, TauCeti.graphAreaElement_apply,
    TauCeti.graphAreaElement_apply, gradient_add_const_eq]

/-- Squared Euclidean norm identity `‖graphFlux u x‖² = ‖∇ u x‖² / (1 + ‖∇ u x‖²)`. -/
theorem norm_sq_graphFlux : ‖graphFlux u x‖ ^ 2 = ‖∇ u x‖ ^ 2 / (1 + ‖∇ u x‖ ^ 2) := by
  rw [graphFlux_eq_smul_gradient, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (TauCeti.graphAreaElement_pos u x), mul_pow, inv_pow, TauCeti.sq_graphAreaElement,
    div_eq_inv_mul]

/-- Strict pointwise squared-norm bound `‖graphFlux u x‖² < 1` in arbitrary dimension `n`. -/
theorem norm_sq_graphFlux_lt_one : ‖graphFlux u x‖ ^ 2 < 1 := by
  rw [norm_sq_graphFlux, div_lt_one (by positivity)]; linarith

/-- Strict pointwise Euclidean norm bound `‖graphFlux u x‖ < 1` in arbitrary dimension `n`. -/
theorem norm_graphFlux_lt_one : ‖graphFlux u x‖ < 1 :=
  (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by
    simpa only [one_pow] using norm_sq_graphFlux_lt_one u x)

/-- Non-strict pointwise Euclidean norm bound `‖graphFlux u x‖ ≤ 1` in arbitrary dimension `n`. -/
theorem norm_graphFlux_le_one : ‖graphFlux u x‖ ≤ 1 := (norm_graphFlux_lt_one u x).le

/-- Cube of `TauCeti.graphAreaElement u x` expressed as `(1 + ‖∇ u x‖²) ^ (3 / 2)`. -/
theorem graphAreaElement_pow_three :
    TauCeti.graphAreaElement u x ^ 3 = (1 + ‖∇ u x‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [TauCeti.graphAreaElement_apply, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((1 + ‖∇ u x‖ ^ 2) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
  norm_num

end GraphFlux

/-- Normalized flux of any affine height function `y ↦ a + ⟪c, y⟫_ℝ` is `(√(1 + ‖c‖²))⁻¹ • c`. -/
theorem graphFlux_affine {n : ℕ} (a : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    graphFlux (fun y ↦ a + inner ℝ c y) x = (√(1 + ‖c‖ ^ 2))⁻¹ • c := by
  have hgrad : ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ a + inner ℝ c y) x = c := by
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ a + inner ℝ c y)
        (innerSL ℝ c) x :=
      ((hasFDerivAt_const a x).fun_add (innerSL ℝ c).hasFDerivAt).congr_fderiv (zero_add _)
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, innerSL_apply_apply]
  rw [graphFlux_eq_smul_gradient, TauCeti.graphAreaElement_apply, hgrad]

/-- `graphFlux` vanishes identically on constant functions. -/
@[simp] theorem graphFlux_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    graphFlux (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  simpa using graphFlux_affine c (0 : EuclideanSpace ℝ (Fin n)) x

section DivergenceForm2D

/-- First planar flux coordinate expressed via `partialX`. -/
theorem graphFluxCoord_zero_eq_partialX (u : ℝ² → ℝ) (x : ℝ²) :
    TauCeti.graphFluxCoord u 0 x = partialX u x / TauCeti.graphAreaElement u x := by
  rw [TauCeti.graphFluxCoord_apply, partialX_eq_gradient]

/-- Second planar flux coordinate expressed via `partialY`. -/
theorem graphFluxCoord_one_eq_partialY (u : ℝ² → ℝ) (x : ℝ²) :
    TauCeti.graphFluxCoord u 1 x = partialY u x / TauCeti.graphAreaElement u x := by
  rw [TauCeti.graphFluxCoord_apply, partialY_eq_gradient]

/-- Sum of squares of planar flux coordinates equals `graphGradSq u x / (1 + graphGradSq u x)`. -/
theorem graphFlux_sq_sum_fin2 (u : ℝ² → ℝ) (x : ℝ²) :
    TauCeti.graphFluxCoord u 0 x ^ 2 + TauCeti.graphFluxCoord u 1 x ^ 2 =
      graphGradSq u x / (1 + graphGradSq u x) := by
  have h := norm_sq_graphFlux u x
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, graphFlux_apply, graphFlux_apply,
    ← graphGradSq_eq_norm_sq_gradient] at h

/-- Cube of `TauCeti.graphAreaElement u x` in 2D partial-derivative coordinates. -/
theorem graphAreaElement_pow_three_fin2 (u : ℝ² → ℝ) (x : ℝ²) :
    TauCeti.graphAreaElement u x ^ 3 =
      (1 + partialX u x ^ 2 + partialY u x ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [graphAreaElement_pow_three, ← graphGradSq_eq_norm_sq_gradient, graphGradSq_def, add_assoc]

/-- Pointwise 2D divergence identity at any `C²` point `x ∈ ℝ²`:
`∂_x (X₀(u))(x) + ∂_y (X₁(u))(x) = ℳ(u)(x) / W(u)(x)³`. -/
theorem div_graphFlux_eq_of_contDiffAt {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    partialX (TauCeti.graphFluxCoord u 0) x + partialY (TauCeti.graphFluxCoord u 1) x =
      minimalGraphOp u x / TauCeti.graphAreaElement u x ^ 3 := by
  have hdiv := TauCeti.graphMeanCurvature_eq_sum_fderiv_graphFluxCoord hu
  rw [Fin.sum_univ_two, ← partialX_def, ← partialY_def] at hdiv
  rw [← hdiv, graphMeanCurvature_eq_minimalGraphOp_div hu]

/-- **Exact Divergence Identity on open planar domains**: for `u ∈ C²(Ω)` on open `Ω ⊆ ℝ²` and
`x ∈ Ω`, `∂_x (X₀(u))(x) + ∂_y (X₁(u))(x) = ℳ(u)(x) / W(u)(x)³`. -/
theorem div_graphFlux_eq {u : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {x : ℝ²} (hx : x ∈ Ω) :
    partialX (TauCeti.graphFluxCoord u 0) x + partialY (TauCeti.graphFluxCoord u 1) x =
      minimalGraphOp u x / TauCeti.graphAreaElement u x ^ 3 :=
  div_graphFlux_eq_of_contDiffAt (hu.contDiffAt (hΩ.mem_nhds hx))

/-- **Exact Divergence Identity (`rpow` denominator)**: for `u ∈ C²(Ω)` on open `Ω ⊆ ℝ²` and
`x ∈ Ω`, `∂_x (X₀(u))(x) + ∂_y (X₁(u))(x) = ℳ(u)(x) / (1 + u_x² + u_y²)^(3/2)`. -/
theorem div_graphFlux_eq_rpow {u : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {x : ℝ²} (hx : x ∈ Ω) :
    partialX (TauCeti.graphFluxCoord u 0) x + partialY (TauCeti.graphFluxCoord u 1) x =
      minimalGraphOp u x / (1 + partialX u x ^ 2 + partialY u x ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [div_graphFlux_eq hΩ hu hx, graphAreaElement_pow_three_fin2]

/-- **Divergence-form characterization of `IsMinimalGraphOn`**: `u` is a minimal graph on `Ω ⊆ ℝ²`
iff `Ω` is open, `u ∈ C²(Ω)`, and the divergence of the horizontal graph flux vanishes on `Ω`. -/
theorem isMinimalGraphOn_iff_div_graphFlux_eq_zero {u : ℝ² → ℝ} {Ω : Set ℝ²} :
    IsMinimalGraphOn u Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        ∀ x ∈ Ω, partialX (TauCeti.graphFluxCoord u 0) x +
          partialY (TauCeti.graphFluxCoord u 1) x = 0 := by
  rw [isMinimalGraphOn_iff_graphMeanCurvature_eq_zero]
  refine and_congr_right fun hΩ ↦ and_congr_right fun hu ↦ forall₂_congr fun x hx ↦ ?_
  rw [TauCeti.graphMeanCurvature_eq_sum_fderiv_graphFluxCoord (hu.contDiffAt (hΩ.mem_nhds hx)),
    Fin.sum_univ_two, ← partialX_def, ← partialY_def]

/-- Positive witness 1 (zero function): `u ≡ 0` has vanishing flux and vanishing divergence. -/
theorem witness_div_graphFlux_zero (x : ℝ²) :
    graphFlux (fun _ : ℝ² ↦ (0 : ℝ)) x = 0 ∧
      partialX (TauCeti.graphFluxCoord (fun _ : ℝ² ↦ (0 : ℝ)) 0) x +
        partialY (TauCeti.graphFluxCoord (fun _ : ℝ² ↦ (0 : ℝ)) 1) x = 0 := by
  refine ⟨graphFlux_const 0 x, ?_⟩
  have hm : IsMinimalGraphOn (fun _ : ℝ² ↦ (0 : ℝ)) Set.univ :=
    (isMinimalGraphOn_affine 0 0 0 Set.univ isOpen_univ).congr fun _ _ ↦ by simp
  exact (isMinimalGraphOn_iff_div_graphFlux_eq_zero.mp hm).2.2 x (Set.mem_univ x)

/-- Positive witness 2 (tilted plane `u(y) = y₀`): constant nonzero flux `(√2)⁻¹ • e₀` satisfying
`‖graphFlux u x‖ = (√2)⁻¹ < 1` and vanishing flux divergence everywhere on `ℝ²`. -/
theorem witness_div_graphFlux_affine (x : ℝ²) :
    let u : ℝ² → ℝ := fun y ↦ y 0
    graphFlux u x = (√2)⁻¹ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      ‖graphFlux u x‖ = (√2)⁻¹ ∧
      ‖graphFlux u x‖ < 1 ∧
      partialX (TauCeti.graphFluxCoord u 0) x + partialY (TauCeti.graphFluxCoord u 1) x = 0 := by
  intro u
  have hu_eq : u = fun y : ℝ² ↦ 0 + inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y := by
    ext y; simp [u, EuclideanSpace.inner_single_left]
  have hflux : graphFlux u x = (√2)⁻¹ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have h := graphFlux_affine 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x
    rw [← hu_eq, PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow, one_add_one_eq_two] at h
    exact h
  have hnorm : ‖graphFlux u x‖ = (√2)⁻¹ := by
    rw [hflux, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr two_pos),
      PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
  have hm : IsMinimalGraphOn u Set.univ :=
    (isMinimalGraphOn_affine 1 0 0 Set.univ isOpen_univ).congr fun y _ ↦ by simp [u]
  exact ⟨hflux, hnorm, norm_graphFlux_lt_one u x,
    (isMinimalGraphOn_iff_div_graphFlux_eq_zero.mp hm).2.2 x (Set.mem_univ x)⟩

/-- Negative witness (paraboloid `u(y) = y₀² + y₁²`): at `0`, flux divergence equals `4 ≠ 0`. -/
theorem witness_div_graphFlux_paraboloid :
    let u : ℝ² → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
    partialX (TauCeti.graphFluxCoord u 0) 0 + partialY (TauCeti.graphFluxCoord u 1) 0 = 4 ∧
      (4 : ℝ) ≠ 0 := by
  intro u
  have hc : ContDiff ℝ 2 u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hW : TauCeti.graphAreaElement u 0 = 1 := by
    rw [graphAreaElement_eq_sqrt_partials, partialX_paraboloid, partialY_paraboloid]; simp
  rw [div_graphFlux_eq isOpen_univ hc.contDiffOn (Set.mem_univ (0 : ℝ²)),
    minimalGraphOp_paraboloid_zero, hW]
  norm_num

end DivergenceForm2D

/-! ### 2. Dimension-independent area density and strict calibration inequality -/

section AreaDensitySeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Nonparametric area integrand `A(p) = √(1 + ‖p‖²)` on any real seminormed additive group. -/
noncomputable def areaDensity (p : E) : ℝ := √(1 + ‖p‖ ^ 2)

/-- Unfolding identity for `MinimalSurface.areaDensity`. -/
theorem areaDensity_def (p : E) : areaDensity p = √(1 + ‖p‖ ^ 2) := by rfl

/-- The area density is bounded below by `1`. -/
theorem one_le_areaDensity (p : E) : 1 ≤ areaDensity p :=
  (areaDensity_def p).symm ▸ Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

/-- Strict positivity of `MinimalSurface.areaDensity`. -/
theorem areaDensity_pos (p : E) : 0 < areaDensity p := zero_lt_one.trans_le (one_le_areaDensity p)

/-- Nonvanishing of `MinimalSurface.areaDensity`. -/
theorem areaDensity_ne_zero (p : E) : areaDensity p ≠ 0 := (areaDensity_pos p).ne'

/-- Squaring `MinimalSurface.areaDensity` recovers `1 + ‖p‖²`. -/
theorem sq_areaDensity (p : E) : areaDensity p ^ 2 = 1 + ‖p‖ ^ 2 := by
  rw [areaDensity_def, Real.sq_sqrt (by positivity)]

/-- At `p = 0`, `areaDensity 0 = 1`. -/
@[simp, grind =] theorem areaDensity_zero : areaDensity (0 : E) = 1 := by simp [areaDensity_def]

/-- `areaDensity` is even: `areaDensity (-p) = areaDensity p`. -/
@[simp, grind =] theorem areaDensity_neg (p : E) : areaDensity (-p) = areaDensity p := by
  simp [areaDensity_def]

/-- Global continuity of `MinimalSurface.areaDensity`. -/
theorem continuous_areaDensity : Continuous (areaDensity (E := E)) := by
  rw [show (areaDensity (E := E)) = fun p ↦ √(1 + ‖p‖ ^ 2) from funext areaDensity_def]
  exact (continuous_const.add (continuous_norm.pow 2)).sqrt

section InnerSeminormed

variable [InnerProductSpace ℝ E]

/-- Algebraic factorization identity for the calibration defect of `areaDensity`:
`A(p) · (A(q) - A(p) - ⟪A(p)⁻¹ • p, q - p⟫_ℝ) = A(p) A(q) - (1 + ⟪p, q⟫_ℝ)`. -/
theorem areaDensity_calibration_mul (p q : E) :
    areaDensity p *
        (areaDensity q - areaDensity p - inner ℝ ((areaDensity p)⁻¹ • p) (q - p)) =
      areaDensity p * areaDensity q - (1 + inner ℝ p q) := by
  have hWp : areaDensity p ≠ 0 := areaDensity_ne_zero p
  have hsq : areaDensity p ^ 2 = 1 + ‖p‖ ^ 2 := sq_areaDensity p
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
  field_simp [hWp]; linear_combination -hsq

private theorem areaDensity_lagrange_ineq (p q : E) :
    ‖q - p‖ ^ 2 ≤ (areaDensity p * areaDensity q) ^ 2 - (1 + inner ℝ p q) ^ 2 := by
  have hcs : inner ℝ p q ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p q) 2
    rwa [sq_abs, mul_pow] at h2
  have hsub : ‖q - p‖ ^ 2 = ‖q‖ ^ 2 - 2 * inner ℝ p q + ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [mul_pow, sq_areaDensity, sq_areaDensity, hsub]; nlinarith

/-- **Quantitative strict calibration lower bound** in any real seminormed inner product space:
`‖q - p‖² / (2 A(p)² A(q)) ≤ A(q) - A(p) - ⟪A(p)⁻¹ • p, q - p⟫_ℝ`. -/
theorem areaDensity_calibration_lower_bound (p q : E) :
    ‖q - p‖ ^ 2 / (2 * areaDensity p ^ 2 * areaDensity q) ≤
      areaDensity q - areaDensity p - inner ℝ ((areaDensity p)⁻¹ • p) (q - p) := by
  have hWp : 0 < areaDensity p := areaDensity_pos p
  have hWq : 0 < areaDensity q := areaDensity_pos q
  have hlag := areaDensity_lagrange_ineq p q
  have habs : |1 + inner ℝ p q| ≤ areaDensity p * areaDensity q := by
    have h := sq_le_sq.mp (show (1 + inner ℝ p q) ^ 2 ≤ (areaDensity p * areaDensity q) ^ 2 by
      linarith [sq_nonneg ‖q - p‖])
    rwa [abs_of_pos (mul_pos hWp hWq)] at h
  have hle : 1 + inner ℝ p q ≤ areaDensity p * areaDensity q := (le_abs_self _).trans habs
  have hprod : ‖q - p‖ ^ 2 ≤ 2 * (areaDensity p * areaDensity q) *
      (areaDensity p * areaDensity q - (1 + inner ℝ p q)) := by
    have h1 : (areaDensity p * areaDensity q) ^ 2 - (1 + inner ℝ p q) ^ 2 =
        (areaDensity p * areaDensity q + (1 + inner ℝ p q)) *
          (areaDensity p * areaDensity q - (1 + inner ℝ p q)) := by ring
    exact hlag.trans (h1 ▸ mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle))
  rw [← areaDensity_calibration_mul p q] at hprod
  rw [div_le_iff₀ (show 0 < 2 * areaDensity p ^ 2 * areaDensity q by positivity)]; linarith

end InnerSeminormed

end AreaDensitySeminormed

/-- Characterization `areaDensity p = 1 ↔ p = 0` in any normed additive group. -/
theorem areaDensity_eq_one_iff {E : Type*} [NormedAddCommGroup E] (p : E) :
    areaDensity p = 1 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ areaDensity_zero⟩
  have hsq : 1 + ‖p‖ ^ 2 = 1 := by rw [← sq_areaDensity p, h, one_pow]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

/-- Bridge `areaDensity (∇ u x) = TauCeti.graphAreaElement u x` in arbitrary dimension `n`. -/
theorem areaDensity_gradient_eq_graphAreaElement {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : areaDensity (∇ u x) = TauCeti.graphAreaElement u x := by
  rw [areaDensity_def, TauCeti.graphAreaElement_apply]

section AreaDensityInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness (`ContDiff ℝ n`) of `areaDensity` on any real inner product space. -/
theorem contDiff_areaDensity {n : WithTop ℕ∞} : ContDiff ℝ n (areaDensity (E := E)) := by
  rw [show (areaDensity (E := E)) = fun p ↦ √(1 + ‖p‖ ^ 2) from funext areaDensity_def]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun p ↦ by positivity

/-- Exact Fréchet derivative `HasFDerivAt` of `areaDensity` at `p`: `DA(p) = A(p)⁻¹ • ⟪p, ·⟫_ℝ`. -/
theorem hasFDerivAt_areaDensity (p : E) :
    HasFDerivAt (areaDensity (E := E)) ((areaDensity p)⁻¹ • innerSL ℝ p) p := by
  have h1 : HasFDerivAt (fun q : E ↦ 1 + ‖q‖ ^ 2) (2 • innerSL ℝ p) p :=
    ((hasFDerivAt_const (1 : ℝ) p).fun_add
      (hasStrictFDerivAt_norm_sq p).hasFDerivAt).congr_fderiv (zero_add _)
  refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt p h1).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    areaDensity_def]
  field_simp [(Real.sqrt_pos.mpr (show 0 < 1 + ‖p‖ ^ 2 by positivity)).ne']

/-- Exact Fréchet derivative `fderiv ℝ areaDensity p = (areaDensity p)⁻¹ • innerSL ℝ p`. -/
theorem fderiv_areaDensity (p : E) :
    fderiv ℝ (areaDensity (E := E)) p = (areaDensity p)⁻¹ • innerSL ℝ p :=
  (hasFDerivAt_areaDensity p).fderiv

/-- Evaluation of `fderiv ℝ areaDensity p` as an inner product with `(areaDensity p)⁻¹ • p`. -/
theorem fderiv_areaDensity_apply (p v : E) :
    fderiv ℝ (areaDensity (E := E)) p v = inner ℝ ((areaDensity p)⁻¹ • p) v := by
  rw [fderiv_areaDensity, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]

/-- Exact gradient `∇ areaDensity p = (areaDensity p)⁻¹ • p` in any real Hilbert space. -/
theorem gradient_areaDensity [CompleteSpace E] (p : E) :
    ∇ (areaDensity (E := E)) p = (areaDensity p)⁻¹ • p := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_areaDensity_apply]

/-- **Pointwise Calibration Inequality (Strict Convexity of the Area Density)** in any real
inner product space `E`: `A(q) - A(p) - ⟪A(p)⁻¹ • p, q - p⟫_ℝ ≥ 0`, with equality iff `q = p`. -/
theorem areaDensity_calibration (p q : E) :
    0 ≤ areaDensity q - areaDensity p - inner ℝ ((areaDensity p)⁻¹ • p) (q - p) ∧
      (areaDensity q - areaDensity p - inner ℝ ((areaDensity p)⁻¹ • p) (q - p) = 0 ↔ q = p) := by
  have hlow := areaDensity_calibration_lower_bound p q
  have hWp : 0 < areaDensity p := areaDensity_pos p
  have hWq : 0 < areaDensity q := areaDensity_pos q
  have hden : 0 < 2 * areaDensity p ^ 2 * areaDensity q := by positivity
  refine ⟨le_trans (by positivity) hlow, ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; simp⟩⟩
  rw [heq, div_le_iff₀ hden, zero_mul] at hlow
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hlow (sq_nonneg _))))

/-- Strict inequality form of `areaDensity_calibration`: for `q ≠ p`, the defect is positive. -/
theorem areaDensity_calibration_pos_of_ne {p q : E} (hne : q ≠ p) :
    0 < areaDensity q - areaDensity p - inner ℝ ((areaDensity p)⁻¹ • p) (q - p) :=
  lt_of_le_of_ne (areaDensity_calibration p q).1 fun h0 ↦
    hne ((areaDensity_calibration p q).2.mp h0.symm)

end AreaDensityInner

/-- **Pointwise graph calibration inequality in arbitrary dimension `n`**:
`W(v)(x) - W(u)(x) - ⟪X(u)(x), ∇ v(x) - ∇ u(x)⟫_ℝ ≥ 0`, with equality iff `∇ v(x) = ∇ u(x)`. -/
theorem graphAreaElement_calibration {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ TauCeti.graphAreaElement v x - TauCeti.graphAreaElement u x -
          inner ℝ (graphFlux u x) (∇ v x - ∇ u x) ∧
      (TauCeti.graphAreaElement v x - TauCeti.graphAreaElement u x -
          inner ℝ (graphFlux u x) (∇ v x - ∇ u x) = 0 ↔ ∇ v x = ∇ u x) := by
  simpa only [areaDensity_gradient_eq_graphAreaElement, graphFlux_eq_smul_gradient] using
    areaDensity_calibration (∇ u x) (∇ v x)

/-- **2D pointwise graph calibration inequality** in planar partial-derivative coordinates. -/
theorem graphAreaElement_calibration_fin2 (u v : ℝ² → ℝ) (x : ℝ²) :
    0 ≤ TauCeti.graphAreaElement v x - TauCeti.graphAreaElement u x -
        (TauCeti.graphFluxCoord u 0 x * (partialX v x - partialX u x) +
         TauCeti.graphFluxCoord u 1 x * (partialY v x - partialY u x)) ∧
      (TauCeti.graphAreaElement v x - TauCeti.graphAreaElement u x -
          (TauCeti.graphFluxCoord u 0 x * (partialX v x - partialX u x) +
           TauCeti.graphFluxCoord u 1 x * (partialY v x - partialY u x)) = 0 ↔
        partialX v x = partialX u x ∧ partialY v x = partialY u x) := by
  have hcal := graphAreaElement_calibration u v x
  have hinner : inner ℝ (graphFlux u x) (∇ v x - ∇ u x) =
      TauCeti.graphFluxCoord u 0 x * (partialX v x - partialX u x) +
      TauCeti.graphFluxCoord u 1 x * (partialY v x - partialY u x) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, graphFlux_apply, RCLike.inner_apply, conj_trivial,
      ← partialX_eq_gradient, ← partialY_eq_gradient]; ring
  rw [hinner] at hcal
  refine ⟨hcal.1, hcal.2.trans ?_⟩
  rw [PiLp.ext_iff, Fin.forall_fin_two, partialX_eq_gradient, partialX_eq_gradient,
    partialY_eq_gradient, partialY_eq_gradient]

/-- Strictness witness for `areaDensity_calibration`: at `p = 0`, `q = e₀ ∈ ℝ²`, the defect
equals `√2 - 1 > 0`. -/
theorem witness_areaDensity_calibration_strict :
    let q : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    areaDensity q - areaDensity (0 : ℝ²) -
        inner ℝ ((areaDensity (0 : ℝ²))⁻¹ • (0 : ℝ²)) (q - 0) = √2 - 1 ∧ 0 < √2 - 1 := by
  intro q
  have hq : areaDensity q = √2 := by
    rw [areaDensity_def, PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow, one_add_one_eq_two]
  refine ⟨by rw [hq, areaDensity_zero, smul_zero, inner_zero_left, sub_zero], ?_⟩
  have h : (1 : ℝ) < √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Equality witness for `areaDensity_calibration`: at `p = q = e₀ ∈ ℝ²`, the defect vanishes. -/
theorem witness_areaDensity_calibration_eq :
    let p : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    areaDensity p - areaDensity p - inner ℝ ((areaDensity p)⁻¹ • p) (p - p) = 0 := by intro p; simp

/-! ### 3. Logarithmic annular capacity cutoffs (`logCutoff`) -/

section LogCutoffSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Radial logarithmic capacity cutoff `η_{r₀, R} : E → ℝ` equal to `1` for `‖x‖ ≤ r₀`,
`Real.log (R / ‖x‖) / Real.log (R / r₀)` for `r₀ < ‖x‖ < R`, and `0` for `R ≤ ‖x‖`. -/
noncomputable def logCutoff (r₀ R : ℝ) (x : E) : ℝ :=
  if ‖x‖ ≤ r₀ then 1
  else if ‖x‖ < R then Real.log (R / ‖x‖) / Real.log (R / r₀)
  else 0

/-- Unfolding identity for `MinimalSurface.logCutoff`. -/
theorem logCutoff_def (r₀ R : ℝ) (x : E) :
    logCutoff r₀ R x =
      if ‖x‖ ≤ r₀ then 1
      else if ‖x‖ < R then Real.log (R / ‖x‖) / Real.log (R / r₀)
      else 0 := by rfl

/-- On the inner closed ball `{‖x‖ ≤ r₀}`, `logCutoff r₀ R x = 1`. -/
theorem logCutoff_of_norm_le {r₀ R : ℝ} {x : E} (hx : ‖x‖ ≤ r₀) : logCutoff r₀ R x = 1 := by
  rw [logCutoff_def, ite_eq_left hx]

/-- At the origin `0 : E`, `logCutoff r₀ R 0 = 1` whenever `0 ≤ r₀`. -/
theorem logCutoff_zero {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) : logCutoff r₀ R (0 : E) = 1 :=
  logCutoff_of_norm_le (by simpa using hr₀)

/-- `logCutoff` is radially symmetric (even under negation). -/
@[simp, grind =] theorem logCutoff_neg (r₀ R : ℝ) (x : E) :
    logCutoff r₀ R (-x) = logCutoff r₀ R x := by simp only [logCutoff_def, norm_neg]

/-- On the open radial shell `{x | r₀ < ‖x‖ ∧ ‖x‖ < R}`,
`logCutoff r₀ R x = Real.log (R / ‖x‖) / Real.log (R / r₀)`. -/
theorem logCutoff_of_lt_norm_lt {r₀ R : ℝ} {x : E} (h₁ : r₀ < ‖x‖) (h₂ : ‖x‖ < R) :
    logCutoff r₀ R x = Real.log (R / ‖x‖) / Real.log (R / r₀) := by
  rw [logCutoff_def, ite_eq_right (not_le.mpr h₁), ite_eq_left h₂]

/-- On the canonical open annulus `Metric.ball 0 R \ Metric.closedBall 0 r₀`,
`logCutoff r₀ R x = Real.log (R / ‖x‖) / Real.log (R / r₀)`. -/
theorem logCutoff_of_mem_annulus {r₀ R : ℝ} {x : E}
    (hx : x ∈ Metric.ball (0 : E) R \ Metric.closedBall 0 r₀) :
    logCutoff r₀ R x = Real.log (R / ‖x‖) / Real.log (R / r₀) := by
  rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hx
  exact logCutoff_of_lt_norm_lt hx.2 hx.1

/-- Outside the outer ball (`r₀ < R` and `R ≤ ‖x‖`), `logCutoff r₀ R x = 0`. -/
theorem logCutoff_of_le_norm {r₀ R : ℝ} (hr : r₀ < R) {x : E} (hx : R ≤ ‖x‖) :
    logCutoff r₀ R x = 0 := by
  rw [logCutoff_def, ite_eq_right (not_le.mpr (hr.trans_le hx)), ite_eq_right (not_lt.mpr hx)]

/-- Clamped logarithmic representation of `logCutoff r₀ R` for `0 < r₀ < R` on any seminormed
additive group: `logCutoff r₀ R x = Real.log (R / min (max ‖x‖ r₀) R) / Real.log (R / r₀)`. -/
theorem logCutoff_eq_clamped {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) (x : E) :
    logCutoff r₀ R x = Real.log (R / min (max ‖x‖ r₀) R) / Real.log (R / r₀) := by
  have hR : 0 < R := hr₀.trans hr
  have hlog_pos : 0 < Real.log (R / r₀) := Real.log_pos ((one_lt_div hr₀).mpr hr)
  rw [logCutoff_def]
  split_ifs with h1 h2
  · rw [max_eq_right h1, min_eq_left hr.le, div_self hlog_pos.ne']
  · rw [max_eq_left (not_le.mp h1).le, min_eq_left h2.le]
  · have hge : R ≤ ‖x‖ := not_lt.mp h2
    rw [max_eq_left (hr.le.trans hge), min_eq_right hge, div_self hR.ne', Real.log_one, zero_div]

private theorem logCutoff_eq_on_annulus {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : E}
    (hx : x ∈ Metric.ball (0 : E) R \ Metric.closedBall 0 r₀) :
    logCutoff r₀ R x = (Real.log R - (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2)) / Real.log (R / r₀) := by
  have hR : 0 < R := hr₀.trans hr
  rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hx
  rw [logCutoff_of_lt_norm_lt hx.2 hx.1, Real.log_div hR.ne' (hr₀.trans hx.2).ne', Real.log_pow]
  push_cast; ring

/-- Unit-interval bounds `0 ≤ logCutoff r₀ R x ∧ logCutoff r₀ R x ≤ 1` for `0 < r₀ < R`. -/
theorem logCutoff_bounds {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) (x : E) :
    0 ≤ logCutoff r₀ R x ∧ logCutoff r₀ R x ≤ 1 := by
  rw [logCutoff_eq_clamped hr₀ hr x]
  set ρ := min (max ‖x‖ r₀) R
  have hR : 0 < R := hr₀.trans hr
  have hρ_ge : r₀ ≤ ρ := le_min (le_max_right _ _) hr.le
  have hlog_pos : 0 < Real.log (R / r₀) := Real.log_pos ((one_lt_div hr₀).mpr hr)
  refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (hr₀.trans_le hρ_ge)).mpr (min_le_right _ _)))
    hlog_pos.le, (div_le_one hlog_pos).mpr (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left hR.le hr₀ hρ_ge))⟩

/-- Pointwise nonnegativity `0 ≤ logCutoff r₀ R x` for `0 < r₀ < R`. -/
theorem logCutoff_nonneg {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) (x : E) :
    0 ≤ logCutoff r₀ R x := (logCutoff_bounds hr₀ hr x).1

/-- Pointwise upper bound `logCutoff r₀ R x ≤ 1` for `0 < r₀ < R`. -/
theorem logCutoff_le_one {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) (x : E) :
    logCutoff r₀ R x ≤ 1 := (logCutoff_bounds hr₀ hr x).2

/-- Radial antitonicity: for `0 < r₀ < R`, `‖x‖ ≤ ‖y‖` implies
`logCutoff r₀ R y ≤ logCutoff r₀ R x`. -/
theorem logCutoff_antitone_norm {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x y : E}
    (hxy : ‖x‖ ≤ ‖y‖) : logCutoff r₀ R y ≤ logCutoff r₀ R x := by
  rw [logCutoff_eq_clamped hr₀ hr x, logCutoff_eq_clamped hr₀ hr y]
  have hR : 0 < R := hr₀.trans hr
  have hlog_pos : 0 < Real.log (R / r₀) := Real.log_pos ((one_lt_div hr₀).mpr hr)
  have hρx_pos : 0 < min (max ‖x‖ r₀) R := hr₀.trans_le (le_min (le_max_right _ _) hr.le)
  have hρy_pos : 0 < min (max ‖y‖ r₀) R := hr₀.trans_le (le_min (le_max_right _ _) hr.le)
  exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hR hρy_pos)
    (div_le_div_of_nonneg_left hR.le hρx_pos (min_le_min_right R (max_le_max_right r₀ hxy))))
    hlog_pos.le

/-- Global continuity of `logCutoff r₀ R` on any real seminormed additive group for `0 < r₀ < R`. -/
theorem continuous_logCutoff {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) :
    Continuous (logCutoff (E := E) r₀ R) := by
  rw [show logCutoff (E := E) r₀ R =
      fun x : E ↦ Real.log (R / min (max ‖x‖ r₀) R) / Real.log (R / r₀) from
    funext (logCutoff_eq_clamped hr₀ hr)]
  have hρ_cont : Continuous (fun x : E ↦ min (max ‖x‖ r₀) R) :=
    (continuous_norm.max continuous_const).min continuous_const
  have hρ_ne : ∀ x : E, min (max ‖x‖ r₀) R ≠ 0 := fun _ ↦
    (hr₀.trans_le (le_min (le_max_right _ _) hr.le)).ne'
  exact ((continuous_const.div hρ_cont hρ_ne).log
    fun x ↦ div_ne_zero (hr₀.trans hr).ne' (hρ_ne x)).div_const _

/-- For `r₀ < R`, the open support of `logCutoff r₀ R` is contained in `Metric.ball 0 R`. -/
theorem support_logCutoff_subset_ball {r₀ R : ℝ} (hr : r₀ < R) :
    Function.support (logCutoff (E := E) r₀ R) ⊆ Metric.ball (0 : E) R := fun _ hx ↦ by
  rw [mem_ball_zero_iff]; by_contra h; exact hx (logCutoff_of_le_norm hr (not_lt.mp h))

/-- For `r₀ < R`, the topological support of `logCutoff r₀ R` lies in `Metric.closedBall 0 R`. -/
theorem tsupport_logCutoff_subset_closedBall {r₀ R : ℝ} (hr : r₀ < R) :
    tsupport (logCutoff (E := E) r₀ R) ⊆ Metric.closedBall (0 : E) R :=
  closure_minimal ((support_logCutoff_subset_ball hr).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

/-- In any proper seminormed additive group `E`, `logCutoff r₀ R` has compact support for
`r₀ < R`. -/
theorem hasCompactSupport_logCutoff [ProperSpace E] {r₀ R : ℝ} (hr : r₀ < R) :
    HasCompactSupport (logCutoff (E := E) r₀ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
    ((support_logCutoff_subset_ball hr).trans Metric.ball_subset_closedBall)

/-- Positive radial scaling invariance of `logCutoff` in any real seminormed space. -/
theorem logCutoff_scale_invariant [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (r₀ R : ℝ) (x : E) :
    logCutoff (c * r₀) (c * R) (c • x) = logCutoff r₀ R x := by
  simp only [logCutoff_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    mul_le_mul_iff_right₀ hc, mul_lt_mul_iff_right₀ hc,
    mul_div_mul_left R ‖x‖ hc.ne', mul_div_mul_left R r₀ hc.ne']

end LogCutoffSeminormed

section LogCutoffInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness (`ContDiffOn ℝ n`, in particular `C^∞`) of `logCutoff r₀ R` on the canonical open
annulus `Metric.ball 0 R \ Metric.closedBall 0 r₀` in any real inner product space. -/
theorem contDiffOn_logCutoff {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (logCutoff (E := E) r₀ R) (Metric.ball 0 R \ Metric.closedBall 0 r₀) := by
  have hne : ∀ x ∈ Metric.ball (0 : E) R \ Metric.closedBall 0 r₀, ‖x‖ ^ 2 ≠ 0 := fun x hx ↦ by
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hx
    exact pow_ne_zero 2 (hr₀.trans hx.2).ne'
  have hmodel : ContDiffOn ℝ n
      (fun x : E ↦ (Real.log R - (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2)) / Real.log (R / r₀))
      (Metric.ball 0 R \ Metric.closedBall 0 r₀) :=
    (contDiffOn_const.sub
      (contDiffOn_const.mul ((contDiff_norm_sq ℝ).contDiffOn.log hne))).div_const _
  exact hmodel.congr fun x hx ↦ logCutoff_eq_on_annulus hr₀ hr hx

/-- Exact Fréchet derivative `HasFDerivAt` of `logCutoff r₀ R` at any point of
`Metric.ball 0 R \ Metric.closedBall 0 r₀` in any real inner product space. -/
theorem hasFDerivAt_logCutoff {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : E}
    (hx : x ∈ Metric.ball (0 : E) R \ Metric.closedBall 0 r₀) :
    HasFDerivAt (logCutoff r₀ R)
      ((-(1 / (‖x‖ ^ 2 * Real.log (R / r₀)))) • innerSL ℝ x) x := by
  have hopen : IsOpen (Metric.ball (0 : E) R \ Metric.closedBall 0 r₀) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hgt : r₀ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx.2
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hr₀.trans hgt).ne'
  have hlog_ne : Real.log (R / r₀) ≠ 0 := (Real.log_pos ((one_lt_div hr₀).mpr hr)).ne'
  have hev : logCutoff r₀ R =ᶠ[𝓝 x]
      fun y : E ↦ (Real.log R - (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2)) * (Real.log (R / r₀))⁻¹ := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [logCutoff_eq_on_annulus hr₀ hr hy, div_eq_mul_inv]
  have hlog := (Real.hasDerivAt_log hsq_ne).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsub := (hasFDerivAt_const (Real.log R) x).sub (hlog.const_mul (1 / 2 : ℝ))
  refine ((hsub.mul_const (Real.log (R / r₀))⁻¹).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, zero_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp [hsq_ne, hlog_ne]; ring

/-- Exact Fréchet derivative `fderiv` of `logCutoff r₀ R` on
`Metric.ball 0 R \ Metric.closedBall 0 r₀`. -/
theorem fderiv_logCutoff {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : E}
    (hx : x ∈ Metric.ball (0 : E) R \ Metric.closedBall 0 r₀) :
    fderiv ℝ (logCutoff r₀ R) x = (-(1 / (‖x‖ ^ 2 * Real.log (R / r₀)))) • innerSL ℝ x :=
  (hasFDerivAt_logCutoff hr₀ hr hx).fderiv

/-- Exact gradient vector `∇ (logCutoff r₀ R) x = -(‖x‖² log(R / r₀))⁻¹ • x` on
`Metric.ball 0 R \ Metric.closedBall 0 r₀` in any real Hilbert space. -/
theorem gradient_logCutoff [CompleteSpace E] {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : E}
    (hx : x ∈ Metric.ball (0 : E) R \ Metric.closedBall 0 r₀) :
    gradient (logCutoff r₀ R) x = (-(1 / (‖x‖ ^ 2 * Real.log (R / r₀)))) • x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_logCutoff hr₀ hr hx, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]

/-- Exact gradient norm `‖∇ (logCutoff r₀ R) x‖ = 1 / (‖x‖ log(R / r₀))` on
`Metric.ball 0 R \ Metric.closedBall 0 r₀` in any real Hilbert space. -/
theorem norm_gradient_logCutoff [CompleteSpace E] {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : E}
    (hx : x ∈ Metric.ball (0 : E) R \ Metric.closedBall 0 r₀) :
    ‖gradient (logCutoff r₀ R) x‖ = 1 / (‖x‖ * Real.log (R / r₀)) := by
  have hx_pos : 0 < ‖x‖ := hr₀.trans (by simpa [mem_closedBall_zero_iff] using hx.2)
  have hlog_pos : 0 < Real.log (R / r₀) := Real.log_pos ((one_lt_div hr₀).mpr hr)
  rw [gradient_logCutoff hr₀ hr hx, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (one_div_pos.mpr (mul_pos (sq_pos_of_pos hx_pos) hlog_pos))]
  field_simp [hx_pos.ne', hlog_pos.ne']

end LogCutoffInner

section LogCutoffPlanar

/-- On `planarAnnulus r₀ R`, `logCutoff r₀ R x = Real.log (R / ‖x‖) / Real.log (R / r₀)`. -/
theorem logCutoff_of_mem_planarAnnulus {r₀ R : ℝ} {x : ℝ²} (hx : x ∈ planarAnnulus r₀ R) :
    logCutoff r₀ R x = Real.log (R / ‖x‖) / Real.log (R / r₀) := by
  obtain ⟨h₁, h₂⟩ := mem_planarAnnulus_iff.mp hx; exact logCutoff_of_lt_norm_lt h₁ h₂

/-- Smoothness (`ContDiffOn ℝ n`) of `logCutoff r₀ R` on `planarAnnulus r₀ R`. -/
theorem contDiffOn_logCutoff_planarAnnulus {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R)
    {n : WithTop ℕ∞} : ContDiffOn ℝ n (logCutoff r₀ R) (planarAnnulus r₀ R) := by
  rw [planarAnnulus_eq_diff_closedBall]; exact contDiffOn_logCutoff hr₀ hr

/-- Exact gradient vector of `logCutoff r₀ R` on `planarAnnulus r₀ R`. -/
theorem gradient_logCutoff_planarAnnulus {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : ℝ²}
    (hx : x ∈ planarAnnulus r₀ R) :
    gradient (logCutoff r₀ R) x = (-(1 / (‖x‖ ^ 2 * Real.log (R / r₀)))) • x := by
  rw [planarAnnulus_eq_diff_closedBall] at hx; exact gradient_logCutoff hr₀ hr hx

/-- Exact gradient norm of `logCutoff r₀ R` on `planarAnnulus r₀ R`. -/
theorem norm_gradient_logCutoff_planarAnnulus {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : ℝ²}
    (hx : x ∈ planarAnnulus r₀ R) :
    ‖gradient (logCutoff r₀ R) x‖ = 1 / (‖x‖ * Real.log (R / r₀)) := by
  rw [planarAnnulus_eq_diff_closedBall] at hx; exact norm_gradient_logCutoff hr₀ hr hx

/-- First planar partial derivative `∂_x (logCutoff r₀ R)` on `planarAnnulus r₀ R`. -/
theorem partialX_logCutoff_planarAnnulus {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : ℝ²}
    (hx : x ∈ planarAnnulus r₀ R) :
    partialX (logCutoff r₀ R) x = -(x 0) / (‖x‖ ^ 2 * Real.log (R / r₀)) := by
  rw [partialX_eq_gradient, gradient_logCutoff_planarAnnulus hr₀ hr hx, PiLp.smul_apply,
    smul_eq_mul]; ring

/-- Second planar partial derivative `∂_y (logCutoff r₀ R)` on `planarAnnulus r₀ R`. -/
theorem partialY_logCutoff_planarAnnulus {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : ℝ²}
    (hx : x ∈ planarAnnulus r₀ R) :
    partialY (logCutoff r₀ R) x = -(x 1) / (‖x‖ ^ 2 * Real.log (R / r₀)) := by
  rw [partialY_eq_gradient, gradient_logCutoff_planarAnnulus hr₀ hr hx, PiLp.smul_apply,
    smul_eq_mul]; ring

/-- Squared partial-derivative norm `graphGradSq (logCutoff r₀ R) x = 1 / (‖x‖ log(R / r₀))²`
on `planarAnnulus r₀ R`. -/
theorem graphGradSq_logCutoff {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < R) {x : ℝ²}
    (hx : x ∈ planarAnnulus r₀ R) :
    graphGradSq (logCutoff r₀ R) x = 1 / (‖x‖ * Real.log (R / r₀)) ^ 2 := by
  rw [graphGradSq_eq_norm_sq_gradient, norm_gradient_logCutoff_planarAnnulus hr₀ hr hx,
    div_pow, one_pow]

/-- Concrete witnesses for `logCutoff`: inner value `1` at `0`, exterior value `0` at `2 • e₀`
for `(r₀, R) = (1, 2)`, and midpoint annular value `1 / 2` at `2 • e₀` for `(r₀, R) = (1, 4)`. -/
theorem witness_logCutoff_values :
    let e₀ : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    logCutoff 1 2 (0 : ℝ²) = 1 ∧
      logCutoff 1 2 ((2 : ℝ) • e₀) = 0 ∧
      logCutoff 1 4 ((2 : ℝ) • e₀) = 1 / 2 := by
  intro e₀
  have hnorm : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; simp [e₀, PiLp.norm_single]
  refine ⟨logCutoff_zero zero_le_one, logCutoff_of_le_norm (by norm_num) (by rw [hnorm]), ?_⟩
  rw [logCutoff_of_lt_norm_lt (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num), hnorm,
    show (4 : ℝ) / 2 = 2 by norm_num, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; field_simp [(Real.log_pos one_lt_two).ne']

/-- Concrete annular gradient witness for `logCutoff 1 4` at `2 • e₀ ∈ planarAnnulus 1 4`:
exact nonzero gradient norm `1 / (2 log 4) > 0`. -/
theorem witness_logCutoff_gradient :
    let x : ℝ² := (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ‖gradient (logCutoff 1 4) x‖ = 1 / (2 * Real.log 4) ∧ 0 < ‖gradient (logCutoff 1 4) x‖ := by
  intro x
  have hnorm : ‖x‖ = 2 := by simp [x, norm_smul, PiLp.norm_single]
  have hx : x ∈ planarAnnulus 1 4 := by rw [mem_planarAnnulus_iff, hnorm]; norm_num
  have hval : ‖gradient (logCutoff 1 4) x‖ = 1 / (2 * Real.log 4) := by
    simpa [hnorm] using norm_gradient_logCutoff_planarAnnulus (by norm_num) (by norm_num) hx
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact ⟨hval, by rw [hval]; positivity⟩

end LogCutoffPlanar

end MinimalSurface
