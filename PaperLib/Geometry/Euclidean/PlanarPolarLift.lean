module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Planar Oriented Frames, Wedge Products, and Polar-Angle Lifts

This module develops two-dimensional oriented Euclidean vector algebra and continuous polar-angle
lifts on `EuclideanSpace ℝ (Fin 2)`:

1. **Oriented planar frame, quarter-turn rotation, and scalar wedge product**
   (`PlanarConvexCurve.e1Vec`, `PlanarConvexCurve.e2Vec`, `PlanarConvexCurve.unitDir`,
   `PlanarConvexCurve.rot90`, `PlanarConvexCurve.wedge2D`): canonical basis vectors, unit-circle
   direction map $\mathbf{u}(\phi) = (\cos\phi, \sin\phi)$, counterclockwise quarter-turn
   $\mathbf{v}^\perp = (-v_1, v_0)$, scalar wedge product
   $\mathbf{v} \wedge \mathbf{w} = v_0 w_1 - v_1 w_0$, Lagrange's identity, orthonormal frame
   expansion, and subtraction formulas.
2. **Continuous polar-angle lifts on $\mathbb{R}^2 \setminus \{0\}$**
   (`PlanarConvexCurve.polarAngleLift`, `PlanarConvexCurve.polar_reconstruction_of_hasDerivAt`,
   `PlanarConvexCurve.polar_reconstruction_of_integral_curve`): integral lift
   $\theta(s) = \theta_a + \int_a^s (\zeta \wedge \dot{\zeta}) / \|\zeta\|^2$
   and exact polar identity $\zeta(s) = \|\zeta(s)\| \mathbf{u}(\theta(s))$ for both $C^1$ curves
   and monotone tangent-angle integral curves avoiding the origin.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace

namespace PlanarConvexCurve

/-! ### 1. Oriented Planar Frame, Quarter-Turn Rotation, and Wedge Product -/

section Frame

/-- Standard horizontal basis vector $\mathbf{e}_1 = (1, 0)$ in $\mathbb{R}^2$. -/
noncomputable def e1Vec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Standard vertical basis vector $\mathbf{e}_2 = (0, 1)$ in $\mathbb{R}^2$. -/
noncomputable def e2Vec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

@[simp, grind =]
theorem e1Vec_zero : e1Vec 0 = 1 := rfl

@[simp, grind =]
theorem e1Vec_one : e1Vec 1 = 0 := rfl

@[simp, grind =]
theorem e2Vec_zero : e2Vec 0 = 0 := rfl

@[simp, grind =]
theorem e2Vec_one : e2Vec 1 = 1 := rfl

/-- Coordinatewise equality for `EuclideanSpace ℝ (Fin 2)`. -/
theorem ext_coords {v w : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Decomposition of any vector in `EuclideanSpace ℝ (Fin 2)` in the canonical basis. -/
theorem eq_smul_e1Vec_add_smul_e2Vec (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • e1Vec + v 1 • e2Vec := by
  refine ext_coords ?_ ?_ <;> simp

/-- Coordinate formula for the real Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_eq_coords (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Coordinate formula for the squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

/-- Unit direction vector $\mathbf{u}(\phi) = (\cos\phi, \sin\phi)$ in $\mathbb{R}^2$. -/
noncomputable def unitDir (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos φ • e1Vec + Real.sin φ • e2Vec

/-- Definitional unfolding of `PlanarConvexCurve.unitDir`. -/
theorem unitDir_def (φ : ℝ) :
    unitDir φ = Real.cos φ • e1Vec + Real.sin φ • e2Vec :=
  rfl

@[simp, grind =]
theorem unitDir_zero_coord (φ : ℝ) : unitDir φ 0 = Real.cos φ := by
  simp [unitDir]

@[simp, grind =]
theorem unitDir_one_coord (φ : ℝ) : unitDir φ 1 = Real.sin φ := by
  simp [unitDir]

@[simp, grind =]
theorem unitDir_zero_angle : unitDir 0 = e1Vec := by
  refine ext_coords ?_ ?_ <;> simp

/-- Counterclockwise quarter-turn $\mathbf{v}^\perp = (-v_1, v_0)$ in $\mathbb{R}^2$. -/
noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-v 1) • e1Vec + v 0 • e2Vec

/-- Definitional unfolding of `PlanarConvexCurve.rot90`. -/
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = (-v 1) • e1Vec + v 0 • e2Vec :=
  rfl

@[simp, grind =]
theorem rot90_zero_coord (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := by
  simp [rot90]

@[simp, grind =]
theorem rot90_one_coord (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := by
  simp [rot90]

/-- Scalar two-dimensional wedge product $\mathbf{v} \wedge \mathbf{w} = v_0 w_1 - v_1 w_0$. -/
def wedge2D (v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 0 * w 1 - v 1 * w 0

/-- Definitional unfolding of `PlanarConvexCurve.wedge2D`. -/
theorem wedge2D_def (v w : EuclideanSpace ℝ (Fin 2)) :
    wedge2D v w = v 0 * w 1 - v 1 * w 0 :=
  rfl

@[simp, grind =]
theorem wedge2D_zero_right (v : EuclideanSpace ℝ (Fin 2)) : wedge2D v 0 = 0 := by
  simp [wedge2D]

@[simp, grind =]
theorem wedge2D_zero_left (v : EuclideanSpace ℝ (Fin 2)) : wedge2D 0 v = 0 := by
  simp [wedge2D]

/-- Unit norm of $\mathbf{e}_1$. -/
@[simp, grind =]
theorem norm_e1Vec : ‖e1Vec‖ = 1 := by
  have hsq : ‖e1Vec‖ ^ 2 = 1 := by rw [norm_sq_eq_coords]; norm_num
  nlinarith [norm_nonneg e1Vec]

/-- Unit norm of $\mathbf{e}_2$. -/
@[simp, grind =]
theorem norm_e2Vec : ‖e2Vec‖ = 1 := by
  have hsq : ‖e2Vec‖ ^ 2 = 1 := by rw [norm_sq_eq_coords]; norm_num
  nlinarith [norm_nonneg e2Vec]

/-- Quarter-turn of $\mathbf{e}_1$ equals $\mathbf{e}_2$. -/
@[simp, grind =]
theorem rot90_e1Vec : rot90 e1Vec = e2Vec := by
  refine ext_coords ?_ ?_ <;> simp

/-- Every direction vector $\mathbf{u}(\phi)$ has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_unitDir (φ : ℝ) : ‖unitDir φ‖ = 1 := by
  have hsq : ‖unitDir φ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_coords, unitDir_zero_coord, unitDir_one_coord]
    exact Real.cos_sq_add_sin_sq φ
  nlinarith [norm_nonneg (unitDir φ)]

/-- Quarter-turn of $\mathbf{u}(\phi)$ shifts the angle by $+\pi/2$. -/
theorem rot90_unitDir (φ : ℝ) : rot90 (unitDir φ) = unitDir (φ + Real.pi / 2) := by
  refine ext_coords ?_ ?_
  · simp [Real.cos_add]
  · simp [Real.sin_add]

/-- Classical derivative $\frac{d}{d\phi} \mathbf{u}(\phi) = \mathbf{u}(\phi)^\perp$. -/
theorem hasDerivAt_unitDir (φ : ℝ) :
    HasDerivAt unitDir (rot90 (unitDir φ)) φ := by
  unfold unitDir
  have hc := (Real.hasDerivAt_cos φ).smul_const e1Vec
  have hs := (Real.hasDerivAt_sin φ).smul_const e2Vec
  refine (hc.add hs).congr_deriv ?_
  refine ext_coords ?_ ?_ <;> simp

/-- Continuity of $\phi \mapsto \mathbf{u}(\phi)$. -/
theorem continuous_unitDir : Continuous unitDir :=
  continuous_iff_continuousAt.mpr fun φ ↦ (hasDerivAt_unitDir φ).continuousAt

/-- `rot90` is an isometry in norm. -/
@[simp, grind =]
theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords, rot90_zero_coord, rot90_one_coord]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

/-- `rot90 v` is orthogonal to `v`. -/
@[simp, grind =]
theorem inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (rot90 v) v = 0 := by
  rw [inner_eq_coords]
  simp
  ring

/-- Applying `rot90` twice negates a vector. -/
@[simp, grind =]
theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  refine ext_coords ?_ ?_ <;> simp

/-- Linearity of `rot90` over addition. -/
theorem rot90_add (v w : EuclideanSpace ℝ (Fin 2)) : rot90 (v + w) = rot90 v + rot90 w := by
  refine ext_coords ?_ ?_
  · simp; ring
  · simp

/-- Linearity of `rot90` over subtraction. -/
theorem rot90_sub (v w : EuclideanSpace ℝ (Fin 2)) : rot90 (v - w) = rot90 v - rot90 w := by
  refine ext_coords ?_ ?_
  · simp; ring
  · simp

/-- Linearity of `rot90` over scalar multiplication. -/
theorem rot90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : rot90 (c • v) = c • rot90 v := by
  refine ext_coords ?_ ?_ <;> simp

/-- The scalar wedge product equals $\langle \mathbf{v}^\perp, \mathbf{w} \rangle$. -/
theorem wedge2D_eq_inner_rot90 (v w : EuclideanSpace ℝ (Fin 2)) :
    wedge2D v w = inner ℝ (rot90 v) w := by
  rw [wedge2D_def, inner_eq_coords]
  simp
  ring

/-- Skew-symmetry $\mathbf{v} \wedge \mathbf{w} = -\mathbf{w} \wedge \mathbf{v}$. -/
theorem wedge2D_anticomm (v w : EuclideanSpace ℝ (Fin 2)) :
    wedge2D v w = -wedge2D w v := by
  rw [wedge2D_def, wedge2D_def]
  ring

/-- Alternating property $\mathbf{v} \wedge \mathbf{v} = 0$. -/
@[simp, grind =]
theorem wedge2D_self (v : EuclideanSpace ℝ (Fin 2)) : wedge2D v v = 0 := by
  rw [wedge2D_def]
  ring

/-- Two-dimensional Lagrange identity
$\langle \mathbf{v}, \mathbf{w} \rangle^2 + (\mathbf{v} \wedge \mathbf{w})^2
  = \|\mathbf{v}\|^2 \|\mathbf{w}\|^2$. -/
theorem inner_sq_add_wedge2D_sq (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v w ^ 2 + wedge2D v w ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [inner_eq_coords, wedge2D_def, norm_sq_eq_coords, norm_sq_eq_coords]
  ring

/-- Cauchy–Schwarz / Hadamard bound
$|\mathbf{v} \wedge \mathbf{w}| \le \|\mathbf{v}\| \|\mathbf{w}\|$. -/
theorem abs_wedge2D_le_mul_norm (v w : EuclideanSpace ℝ (Fin 2)) :
    |wedge2D v w| ≤ ‖v‖ * ‖w‖ := by
  have hsq : wedge2D v w ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    have hlag := inner_sq_add_wedge2D_sq v w
    nlinarith [sq_nonneg (inner ℝ v w)]
  have hnn : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg v) (norm_nonneg w)
  simpa [abs_of_nonneg hnn] using sq_le_sq.mp hsq

/-- Orthonormal frame decomposition along any unit vector $\mathbf{v} \in \mathbb{S}^1$:
$\mathbf{z} = \langle \mathbf{v}, \mathbf{z} \rangle \mathbf{v}
  + (\mathbf{v} \wedge \mathbf{z}) \mathbf{v}^\perp$. -/
theorem orthonormal_decomp_of_norm_one {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    z = inner ℝ v z • v + wedge2D v z • rot90 v := by
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := norm_sq_eq_coords v
    rw [hv, one_pow] at this
    exact this.symm
  refine ext_coords ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coords,
      wedge2D_def, rot90_zero_coord]
    calc
      z 0 = (v 0 ^ 2 + v 1 ^ 2) * z 0 := by rw [hv_sq, one_mul]
      _ = (v 0 * z 0 + v 1 * z 1) * v 0 + (v 0 * z 1 - v 1 * z 0) * -v 1 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coords,
      wedge2D_def, rot90_one_coord]
    calc
      z 1 = (v 0 ^ 2 + v 1 ^ 2) * z 1 := by rw [hv_sq, one_mul]
      _ = (v 0 * z 0 + v 1 * z 1) * v 1 + (v 0 * z 1 - v 1 * z 0) * v 0 := by ring

/-- Inner product of two unit directions:
$\langle \mathbf{u}(\alpha), \mathbf{u}(\beta) \rangle = \cos(\beta - \alpha)$. -/
theorem inner_unitDir_unitDir (α β : ℝ) :
    inner ℝ (unitDir α) (unitDir β) = Real.cos (β - α) := by
  rw [inner_eq_coords, unitDir_zero_coord, unitDir_one_coord, unitDir_zero_coord,
    unitDir_one_coord, Real.cos_sub]
  ring

/-- Scalar wedge product of two unit directions:
$\mathbf{u}(\alpha) \wedge \mathbf{u}(\beta) = \sin(\beta - \alpha)$. -/
theorem wedge2D_unitDir_unitDir (α β : ℝ) :
    wedge2D (unitDir α) (unitDir β) = Real.sin (β - α) := by
  rw [wedge2D_def, unitDir_zero_coord, unitDir_one_coord, unitDir_zero_coord,
    unitDir_one_coord, Real.sin_sub]
  ring

/-- Interval integrability of `g ∘ φ` on `[u, v] ⊆ [a, b]` when `φ` is monotone on `[a, b]` and
`g` is continuous and bounded. -/
theorem intervalIntegrable_comp_monotoneOn {a b : ℝ} {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Icc a b)) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    IntervalIntegrable (fun τ ↦ g (φ τ)) volume u v := by
  have hab : a ≤ b := hu.1.trans hu.2
  let φ_ext : ℝ → ℝ := fun τ ↦ φ (max a (min b τ))
  have hmem_ext : ∀ τ : ℝ, max a (min b τ) ∈ Icc a b := fun τ ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hmono_ext : Monotone φ_ext := fun x y hxy ↦
    hmono (hmem_ext x) (hmem_ext y) (max_le_max_left a (min_le_min_left b hxy))
  have hmeas : Measurable fun τ ↦ g (φ_ext τ) := hg_cont.measurable.comp hmono_ext.measurable
  have hint_ext : IntervalIntegrable (fun τ ↦ g (φ_ext τ)) volume u v := by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    simpa [Real.norm_eq_abs] using hM (φ_ext x)
  have hsub : uIcc u v ⊆ Icc a b := by
    rcases le_total u v with huv | hvu
    · rw [uIcc_of_le huv]; exact Icc_subset_Icc hu.1 hv.2
    · rw [uIcc_of_ge hvu]; exact Icc_subset_Icc hv.1 hu.2
  refine hint_ext.congr fun τ hτ ↦ ?_
  have hmem : τ ∈ Icc a b := hsub (uIoc_subset_uIcc hτ)
  dsimp [φ_ext]
  rw [min_eq_right hmem.2, max_eq_right hmem.1]

/-- Interval integrability of `unitDir ∘ φ` on `[u, v] ⊆ [a, b]` when `φ` is monotone on
`[a, b]`. -/
theorem intervalIntegrable_unitDir_of_monotoneOn {a b : ℝ} {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Icc a b)) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    IntervalIntegrable (fun τ ↦ unitDir (φ τ)) volume u v := by
  have hc := intervalIntegrable_comp_monotoneOn hmono Real.continuous_cos
    Real.abs_cos_le_one hu hv
  have hs := intervalIntegrable_comp_monotoneOn hmono Real.continuous_sin
    Real.abs_sin_le_one hu hv
  exact ⟨(hc.1.smul_const e1Vec).add (hs.1.smul_const e2Vec),
    (hc.2.smul_const e1Vec).add (hs.2.smul_const e2Vec)⟩

/-- Coordinatewise splitting of `∫ τ in u..v, unitDir (φ τ)` for monotone `φ`. -/
theorem integral_unitDir_coords {a b : ℝ} {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Icc a b)) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ τ in u..v, unitDir (φ τ) =
      (∫ τ in u..v, Real.cos (φ τ)) • e1Vec + (∫ τ in u..v, Real.sin (φ τ)) • e2Vec := by
  have hc := intervalIntegrable_comp_monotoneOn hmono Real.continuous_cos
    Real.abs_cos_le_one hu hv
  have hs := intervalIntegrable_comp_monotoneOn hmono Real.continuous_sin
    Real.abs_sin_le_one hu hv
  have hc_vec : IntervalIntegrable (fun τ ↦ Real.cos (φ τ) • e1Vec) volume u v :=
    ⟨hc.1.smul_const e1Vec, hc.2.smul_const e1Vec⟩
  have hs_vec : IntervalIntegrable (fun τ ↦ Real.sin (φ τ) • e2Vec) volume u v :=
    ⟨hs.1.smul_const e2Vec, hs.2.smul_const e2Vec⟩
  calc
    ∫ τ in u..v, unitDir (φ τ)
        = ∫ τ in u..v, (Real.cos (φ τ) • e1Vec + Real.sin (φ τ) • e2Vec) := rfl
    _ = (∫ τ in u..v, Real.cos (φ τ) • e1Vec) + (∫ τ in u..v, Real.sin (φ τ) • e2Vec) :=
        intervalIntegral.integral_add hc_vec hs_vec
    _ = (∫ τ in u..v, Real.cos (φ τ)) • e1Vec + (∫ τ in u..v, Real.sin (φ τ)) • e2Vec := by
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]

end Frame

/-! ### 2. Continuous Polar-Angle Lift of Planar Curves Avoiding the Origin -/

section PolarLift

/-- Integral polar-angle lift anchored at $(a, \theta_a)$:
$\Theta_{\zeta, \zeta', a, \theta_a}(s)
  = \theta_a + \int_a^s \frac{\zeta(\tau) \wedge \zeta'(\tau)}{\|\zeta(\tau)\|^2}\, d\tau$. -/
noncomputable def polarAngleLift (ζ ζ' : ℝ → EuclideanSpace ℝ (Fin 2))
    (a θ_a s : ℝ) : ℝ :=
  θ_a + ∫ τ in a..s, wedge2D (ζ τ) (ζ' τ) / ‖ζ τ‖ ^ 2

/-- Definitional unfolding of `PlanarConvexCurve.polarAngleLift`. -/
theorem polarAngleLift_def (ζ ζ' : ℝ → EuclideanSpace ℝ (Fin 2)) (a θ_a s : ℝ) :
    polarAngleLift ζ ζ' a θ_a s =
      θ_a + ∫ τ in a..s, wedge2D (ζ τ) (ζ' τ) / ‖ζ τ‖ ^ 2 :=
  rfl

/-- At the anchor point $s = a$, `PlanarConvexCurve.polarAngleLift` evaluates to $\theta_a$. -/
@[simp, grind =]
theorem polarAngleLift_self (ζ ζ' : ℝ → EuclideanSpace ℝ (Fin 2)) (a θ_a : ℝ) :
    polarAngleLift ζ ζ' a θ_a a = θ_a := by
  simp [polarAngleLift]

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f τ * f') τ := by
  have hm := hf.mul hf
  refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (f s))).congr_deriv ?_
  ring

private lemma hasDerivAt_polarInvariant_zero {x₀ x₁ θ : ℝ → ℝ} {v₀ v₁ τ : ℝ}
    (hR_ne : x₀ τ ^ 2 + x₁ τ ^ 2 ≠ 0)
    (hx₀ : HasDerivAt x₀ v₀ τ) (hx₁ : HasDerivAt x₁ v₁ τ)
    (hθ : HasDerivAt θ ((x₀ τ * v₁ - x₁ τ * v₀) / (x₀ τ ^ 2 + x₁ τ ^ 2)) τ) :
    HasDerivAt
      (fun s ↦ (Real.cos (θ s) * x₁ s - Real.sin (θ s) * x₀ s) ^ 2 /
        (x₀ s ^ 2 + x₁ s ^ 2))
      0 τ := by
  have hd_R : HasDerivAt (fun s ↦ x₀ s ^ 2 + x₁ s ^ 2)
      (2 * x₀ τ * v₀ + 2 * x₁ τ * v₁) τ :=
    ((hasDerivAt_sq hx₀).add (hasDerivAt_sq hx₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_cos : HasDerivAt (fun s ↦ Real.cos (θ s))
      (-Real.sin (θ τ) * ((x₀ τ * v₁ - x₁ τ * v₀) / (x₀ τ ^ 2 + x₁ τ ^ 2))) τ :=
    (Real.hasDerivAt_cos (θ τ)).comp τ hθ
  have hd_sin : HasDerivAt (fun s ↦ Real.sin (θ s))
      (Real.cos (θ τ) * ((x₀ τ * v₁ - x₁ τ * v₀) / (x₀ τ ^ 2 + x₁ τ ^ 2))) τ :=
    (Real.hasDerivAt_sin (θ τ)).comp τ hθ
  have hd_Q : HasDerivAt (fun s ↦ Real.cos (θ s) * x₁ s - Real.sin (θ s) * x₀ s) _ τ :=
    ((hd_cos.mul hx₁).sub (hd_sin.mul hx₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_Q2 := hasDerivAt_sq hd_Q
  refine ((hd_Q2.div hd_R hR_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  field_simp [hR_ne]
  ring

private lemma polar_eq_of_invariant_zero {a b : ℝ} (hab : a ≤ b)
    {ζ : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hζ_cont : ContinuousOn ζ (Icc a b))
    (hθ_cont : ContinuousOn θ (Icc a b))
    (hζ_ne : ∀ s ∈ Icc a b, ζ s ≠ 0)
    (ha_init : ζ a = ‖ζ a‖ • unitDir (θ a))
    (hH_zero : ∀ s ∈ Icc a b,
      (Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0) ^ 2 /
        (ζ s 0 ^ 2 + ζ s 1 ^ 2) = 0) :
    ∀ s ∈ Icc a b, ζ s = ‖ζ s‖ • unitDir (θ s) := by
  have hQ_zero : ∀ s ∈ Icc a b, wedge2D (unitDir (θ s)) (ζ s) = 0 := by
    intro s hs
    have hnorm_pos : 0 < ‖ζ s‖ := norm_pos_iff.mpr (hζ_ne s hs)
    have hR_pos : 0 < ζ s 0 ^ 2 + ζ s 1 ^ 2 := by
      rw [← norm_sq_eq_coords]
      exact sq_pos_of_pos hnorm_pos
    rcases div_eq_zero_iff.mp (hH_zero s hs) with hQ2 | hR0
    · rw [wedge2D_def, unitDir_zero_coord, unitDir_one_coord]
      exact sq_eq_zero_iff.mp hQ2
    · linarith
  let P : ℝ → ℝ := fun s ↦ inner ℝ (unitDir (θ s)) (ζ s)
  have hP_cont : ContinuousOn P (Icc a b) :=
    (continuous_unitDir.comp_continuousOn hθ_cont).inner hζ_cont
  have hP_sq : ∀ s ∈ Icc a b, P s ^ 2 = ‖ζ s‖ ^ 2 := by
    intro s hs
    have hlag := inner_sq_add_wedge2D_sq (unitDir (θ s)) (ζ s)
    rw [hQ_zero s hs, norm_unitDir] at hlag
    dsimp [P]
    linarith
  have hPa_pos : 0 < P a := by
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    dsimp [P]
    rw [ha_init, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one]
    exact norm_pos_iff.mpr (hζ_ne a ha_mem)
  intro s hs
  have hPs_pos : 0 < P s := by
    by_contra hle
    push Not at hle
    have hivt : (0 : ℝ) ∈ P '' Icc a s :=
      intermediate_value_Icc' hs.1 (hP_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hle, hPa_pos.le⟩
    obtain ⟨c, hc_mem, hc0⟩ := hivt
    have hc_ab : c ∈ Icc a b := ⟨hc_mem.1, hc_mem.2.trans hs.2⟩
    have hsq := hP_sq c hc_ab
    rw [hc0, zero_pow two_ne_zero] at hsq
    have hnorm_pos : 0 < ‖ζ c‖ := norm_pos_iff.mpr (hζ_ne c hc_ab)
    nlinarith
  have hPs_eq : P s = ‖ζ s‖ := by
    nlinarith [hP_sq s hs, norm_nonneg (ζ s)]
  have hdec := orthonormal_decomp_of_norm_one (norm_unitDir (θ s)) (ζ s)
  rw [hQ_zero s hs, zero_smul, add_zero] at hdec
  dsimp [P] at hPs_eq
  rwa [hPs_eq] at hdec

/-- Polar reconstruction for $C^1$ planar curves avoiding the origin on $[a, b]$. -/
theorem polar_reconstruction_of_hasDerivAt {a b : ℝ} (hab : a ≤ b)
    {ζ ζ' : ℝ → EuclideanSpace ℝ (Fin 2)} {θ_a : ℝ}
    (hderiv : ∀ s, HasDerivAt ζ (ζ' s) s)
    (hcont' : Continuous ζ')
    (hζ_ne : ∀ s ∈ Icc a b, ζ s ≠ 0)
    (ha_init : ζ a = ‖ζ a‖ • unitDir θ_a) :
    let θ := polarAngleLift ζ ζ' a θ_a
    (∀ s ∈ Icc a b, HasDerivAt θ (wedge2D (ζ s) (ζ' s) / ‖ζ s‖ ^ 2) s) ∧
      (∀ s ∈ Icc a b, ζ s = ‖ζ s‖ • unitDir (θ s)) := by
  intro θ
  have hζ_cont : Continuous ζ := continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
  let ω : ℝ → ℝ := fun τ ↦ wedge2D (ζ τ) (ζ' τ) / ‖ζ τ‖ ^ 2
  have hnorm_cont : ContinuousOn (fun s ↦ ‖ζ s‖) (Icc a b) :=
    continuous_norm.comp_continuousOn hζ_cont.continuousOn
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab) hnorm_cont
  have hr_pos : 0 < ‖ζ s_min‖ := norm_pos_iff.mpr (hζ_ne s_min hs_min_mem)
  let U : Set ℝ := {s | ‖ζ s_min‖ / 2 < ‖ζ s‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp hζ_cont)
  have hsub_U : Icc a b ⊆ U := fun s hs ↦ by
    have hle : ‖ζ s_min‖ ≤ ‖ζ s‖ := isMinOn_iff.mp hs_min s hs
    dsimp [U]
    linarith
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hω_cont_U : ContinuousOn ω U := by
    intro τ hτ
    have hnum : ContinuousAt (fun s ↦ wedge2D (ζ s) (ζ' s)) τ :=
      (((proj0.continuous.comp hζ_cont).mul (proj1.continuous.comp hcont')).sub
        ((proj1.continuous.comp hζ_cont).mul (proj0.continuous.comp hcont'))).continuousAt
    have hden : ContinuousAt (fun s ↦ ‖ζ s‖ ^ 2) τ :=
      ((continuous_norm.comp hζ_cont).pow 2).continuousAt
    have hτ_pos : 0 < ‖ζ τ‖ := lt_trans (half_pos hr_pos) hτ
    exact (hnum.div hden (pow_ne_zero 2 hτ_pos.ne')).continuousWithinAt
  have hω_cont : ContinuousOn ω (Icc a b) := hω_cont_U.mono hsub_U
  have hθ_deriv : ∀ s ∈ Icc a b, HasDerivAt θ (ω s) s := by
    intro s hs
    have hU_nhds : U ∈ 𝓝 s := hU_open.mem_nhds (hsub_U hs)
    have hint_as : IntervalIntegrable ω volume a s :=
      (hω_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter ω (𝓝 s) volume :=
      hω_cont_U.stronglyMeasurableAtFilter hU_open s (hsub_U hs)
    have hcont_at : ContinuousAt ω s := hω_cont_U.continuousAt hU_nhds
    have hd_int := intervalIntegral.integral_hasDerivAt_right hint_as hmeas hcont_at
    exact (hd_int.const_add θ_a).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hθ_deriv, ?_⟩
  have hθ_cont : ContinuousOn θ (Icc a b) :=
    fun s hs ↦ (hθ_deriv s hs).continuousAt.continuousWithinAt
  let H : ℝ → ℝ := fun s ↦
    (Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0) ^ 2 / (ζ s 0 ^ 2 + ζ s 1 ^ 2)
  have hH_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt H 0 (Icc a b) s := by
    intro s hs
    have hx₀ : HasDerivAt (fun t ↦ ζ t 0) (ζ' s 0) s :=
      (proj0.hasFDerivAt.comp_hasDerivAt s (hderiv s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hx₁ : HasDerivAt (fun t ↦ ζ t 1) (ζ' s 1) s :=
      (proj1.hasFDerivAt.comp_hasDerivAt s (hderiv s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hR_ne : ζ s 0 ^ 2 + ζ s 1 ^ 2 ≠ 0 := by
      rw [← norm_sq_eq_coords]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hζ_ne s hs))
    have hθ_s : HasDerivAt θ
        ((ζ s 0 * ζ' s 1 - ζ s 1 * ζ' s 0) / (ζ s 0 ^ 2 + ζ s 1 ^ 2)) s := by
      simpa [ω, wedge2D_def, norm_sq_eq_coords] using hθ_deriv s hs
    exact (hasDerivAt_polarInvariant_zero hR_ne hx₀ hx₁ hθ_s).hasDerivWithinAt
  have hHa : H a = 0 := by
    have hθa : θ a = θ_a := polarAngleLift_self ζ ζ' a θ_a
    have hqa : Real.cos θ_a * (‖ζ a‖ • unitDir θ_a) 1 -
        Real.sin θ_a * (‖ζ a‖ • unitDir θ_a) 0 = 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul, unitDir_zero_coord, unitDir_one_coord]
      ring
    dsimp [H]
    rw [hθa, ha_init, hqa]
    simp
  have hH_zero : ∀ s ∈ Icc a b, H s = 0 := by
    intro s hs
    have h0 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hH_deriv
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hab⟩ hs
    simp only [norm_zero, zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0.trans hHa
  exact polar_eq_of_invariant_zero hab hζ_cont.continuousOn hθ_cont hζ_ne
    (by simpa [θ, polarAngleLift_self] using ha_init) hH_zero

private lemma lipschitzOnWith_mul_of_bdd {f g : ℝ → ℝ} {s : Set ℝ} {Kf Kg Bf Bg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hBf : ∀ x ∈ s, |f x| ≤ Bf) (hBg : ∀ x ∈ s, |g x| ≤ Bg) :
    LipschitzOnWith (Kf * Bg + Bf * Kg) (fun x ↦ f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have df := (lipschitzOnWith_iff_dist_le_mul.mp hf) x hx y hy
  have dg := (lipschitzOnWith_iff_dist_le_mul.mp hg) x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul] at df dg ⊢
  calc
    |f x * g x - f y * g y|
        = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ ((Kf : ℝ) * |x - y|) * (Bg : ℝ) + (Bf : ℝ) * ((Kg : ℝ) * |x - y|) := by
        gcongr
        · exact hBg x hx
        · exact hBf y hy
    _ = ((Kf : ℝ) * (Bg : ℝ) + (Bf : ℝ) * (Kg : ℝ)) * |x - y| := by ring

/-- Polar reconstruction for monotone tangent-angle integral curves avoiding the origin on
$[a, b]$. -/
theorem polar_reconstruction_of_integral_curve {a b : ℝ} (hab : a ≤ b)
    {ζ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {θ_a : ℝ}
    (hmono : MonotoneOn φ (Icc a b))
    (hrep : ∀ s ∈ Icc a b, ζ s = ζ a + ∫ τ in a..s, unitDir (φ τ))
    (hζ_ne : ∀ s ∈ Icc a b, ζ s ≠ 0)
    (ha_init : ζ a = ‖ζ a‖ • unitDir θ_a) :
    let θ := polarAngleLift ζ (fun τ ↦ unitDir (φ τ)) a θ_a
    (∃ L : ℝ≥0, LipschitzOnWith L θ (Icc a b)) ∧
      (∀ s ∈ Icc a b, ζ s = ‖ζ s‖ • unitDir (θ s)) := by
  intro θ
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hv_int : IntervalIntegrable (fun τ ↦ unitDir (φ τ)) volume a b :=
    intervalIntegrable_unitDir_of_monotoneOn hmono ha_mem hb_mem
  have hζ_lip : LipschitzOnWith 1 ζ (Icc a b) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int hrep
      (Eventually.of_forall fun τ ↦ by simp [norm_unitDir])
  have hζ_cont : ContinuousOn ζ (Icc a b) := hζ_lip.continuousOn
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab) (continuous_norm.comp_continuousOn hζ_cont)
  have hr_pos : 0 < ‖ζ s_min‖ := norm_pos_iff.mpr (hζ_ne s_min hs_min_mem)
  let M : ℝ≥0 := ⟨1 / ‖ζ s_min‖, by positivity⟩
  let ω : ℝ → ℝ := fun τ ↦ wedge2D (ζ τ) (unitDir (φ τ)) / ‖ζ τ‖ ^ 2
  have hω_bdd : ∀ τ ∈ Icc a b, |ω τ| ≤ (M : ℝ) := by
    intro τ hτ
    dsimp [ω, M]
    have hnorm_ge : ‖ζ s_min‖ ≤ ‖ζ τ‖ := isMinOn_iff.mp hs_min τ hτ
    have hτ_pos : 0 < ‖ζ τ‖ := lt_of_lt_of_le hr_pos hnorm_ge
    rw [abs_div, abs_of_pos (sq_pos_of_pos hτ_pos)]
    have hw_le : |wedge2D (ζ τ) (unitDir (φ τ))| ≤ ‖ζ τ‖ := by
      simpa [norm_unitDir] using abs_wedge2D_le_mul_norm (ζ τ) (unitDir (φ τ))
    calc
      |wedge2D (ζ τ) (unitDir (φ τ))| / ‖ζ τ‖ ^ 2
          ≤ ‖ζ τ‖ / ‖ζ τ‖ ^ 2 := div_le_div_of_nonneg_right hw_le (sq_nonneg _)
      _ = 1 / ‖ζ τ‖ := by field_simp [hτ_pos.ne']
      _ ≤ 1 / ‖ζ s_min‖ := one_div_le_one_div_of_le hr_pos hnorm_ge
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hω_int : IntervalIntegrable ω volume a b := by
    let clamp : ℝ → ℝ := fun τ ↦ max a (min b τ)
    have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Icc a b := fun τ ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    let φ_ext : ℝ → ℝ := fun τ ↦ φ (clamp τ)
    have hmono_ext : Monotone φ_ext := fun x y hxy ↦
      hmono (hclamp_mem x) (hclamp_mem y) (max_le_max_left a (min_le_min_left b hxy))
    let ζ_ext : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ ζ (clamp τ)
    have hζ_ext_cont : Continuous ζ_ext :=
      hζ_cont.comp_continuous hclamp_cont hclamp_mem
    let ω_ext : ℝ → ℝ := fun τ ↦
      (ζ_ext τ 0 * Real.sin (φ_ext τ) - ζ_ext τ 1 * Real.cos (φ_ext τ)) / ‖ζ_ext τ‖ ^ 2
    have hmeas_ω : Measurable ω_ext := by
      have h0 : Measurable fun τ ↦ ζ_ext τ 0 := (proj0.continuous.comp hζ_ext_cont).measurable
      have h1 : Measurable fun τ ↦ ζ_ext τ 1 := (proj1.continuous.comp hζ_ext_cont).measurable
      have hc : Measurable fun τ ↦ Real.cos (φ_ext τ) :=
        Real.continuous_cos.measurable.comp hmono_ext.measurable
      have hs : Measurable fun τ ↦ Real.sin (φ_ext τ) :=
        Real.continuous_sin.measurable.comp hmono_ext.measurable
      have hden : Measurable fun τ ↦ ‖ζ_ext τ‖ ^ 2 :=
        ((continuous_norm.comp hζ_ext_cont).pow 2).measurable
      have hm := ((h0.mul hs).sub (h1.mul hc)).div hden
      have hfn : (((fun τ ↦ ζ_ext τ 0) * fun τ ↦ Real.sin (φ_ext τ)) -
          (fun τ ↦ ζ_ext τ 1) * fun τ ↦ Real.cos (φ_ext τ)) /
          (fun τ ↦ ‖ζ_ext τ‖ ^ 2) = ω_ext := by
        ext τ; rfl
      rwa [hfn] at hm
    have hint_ext : IntervalIntegrable ω_ext volume a b := by
      rw [intervalIntegrable_iff]
      refine (integrableOn_const (C := (M : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        hmeas_ω.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      rw [min_eq_left hab, max_eq_right hab] at hτ
      have hmem : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2⟩
      have hcl : clamp τ = τ := by dsimp [clamp]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
      have heq : ω_ext τ = ω τ := by simp [ω_ext, ω, ζ_ext, φ_ext, hcl, wedge2D_def]
      simpa [Real.norm_eq_abs, heq] using hω_bdd τ hmem
    refine hint_ext.congr fun τ hτ ↦ ?_
    rw [uIoc_of_le hab] at hτ
    have hcl : clamp τ = τ := by dsimp [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1.le]
    simp [ω_ext, ω, ζ_ext, φ_ext, hcl, wedge2D_def]
  have hθ_rep : ∀ s ∈ Icc a b, θ s = θ a + ∫ τ in a..s, ω τ := fun s _ ↦ by
    simp [θ, ω, polarAngleLift]
  have hθ_lip : LipschitzOnWith M θ (Icc a b) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hω_int hθ_rep
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hω_bdd τ hτ))
  refine ⟨⟨M, hθ_lip⟩, ?_⟩
  have hae_ζ := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv_int hrep
  have hae_θ := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hω_int hθ_rep
  let H : ℝ → ℝ := fun s ↦
    (Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0) ^ 2 / (ζ s 0 ^ 2 + ζ s 1 ^ 2)
  have hBζ : ∀ s ∈ Icc a b, ‖ζ s‖ ≤ ‖ζ a‖ + (b - a) := fun s hs ↦ by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hζ_lip) s hs a ha_mem
    rw [dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hs.1)] at hd
    linarith [norm_sub_norm_le (ζ s) (ζ a), hs.2]
  let B : ℝ≥0 := ⟨‖ζ a‖ + (b - a), by linarith [norm_nonneg (ζ a)]⟩
  have h0_lip : LipschitzOnWith 1 (fun s ↦ ζ s 0) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    calc
      dist (ζ x 0) (ζ y 0) = |ζ x 0 - ζ y 0| := Real.dist_eq _ _
      _ ≤ ‖ζ x - ζ y‖ := by
        have hsq := norm_sq_eq_coords (ζ x - ζ y)
        have : |ζ x 0 - ζ y 0| ^ 2 ≤ ‖ζ x - ζ y‖ ^ 2 := by
          rw [sq_abs]; simp only [PiLp.sub_apply] at hsq; nlinarith [sq_nonneg (ζ x 1 - ζ y 1)]
        simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp this
      _ = dist (ζ x) (ζ y) := (dist_eq_norm _ _).symm
      _ ≤ (1 : ℝ≥0) * dist x y := (lipschitzOnWith_iff_dist_le_mul.mp hζ_lip) x hx y hy
  have h1_lip : LipschitzOnWith 1 (fun s ↦ ζ s 1) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    calc
      dist (ζ x 1) (ζ y 1) = |ζ x 1 - ζ y 1| := Real.dist_eq _ _
      _ ≤ ‖ζ x - ζ y‖ := by
        have hsq := norm_sq_eq_coords (ζ x - ζ y)
        have : |ζ x 1 - ζ y 1| ^ 2 ≤ ‖ζ x - ζ y‖ ^ 2 := by
          rw [sq_abs]; simp only [PiLp.sub_apply] at hsq; nlinarith [sq_nonneg (ζ x 0 - ζ y 0)]
        simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp this
      _ = dist (ζ x) (ζ y) := (dist_eq_norm _ _).symm
      _ ≤ (1 : ℝ≥0) * dist x y := (lipschitzOnWith_iff_dist_le_mul.mp hζ_lip) x hx y hy
  have h0_bdd : ∀ s ∈ Icc a b, |ζ s 0| ≤ (B : ℝ) := fun s hs ↦ by
    have hsq := norm_sq_eq_coords (ζ s)
    have : |ζ s 0| ≤ ‖ζ s‖ := by
      have : |ζ s 0| ^ 2 ≤ ‖ζ s‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (ζ s 1)]
      simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp this
    exact this.trans (hBζ s hs)
  have h1_bdd : ∀ s ∈ Icc a b, |ζ s 1| ≤ (B : ℝ) := fun s hs ↦ by
    have hsq := norm_sq_eq_coords (ζ s)
    have : |ζ s 1| ≤ ‖ζ s‖ := by
      have : |ζ s 1| ^ 2 ≤ ‖ζ s‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (ζ s 0)]
      simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp this
    exact this.trans (hBζ s hs)
  have hcos_lip1 : LipschitzWith 1 Real.cos :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_cos fun x ↦ by
      rw [Real.deriv_cos, ← NNReal.coe_le_coe]
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x
  have hsin_lip1 : LipschitzWith 1 Real.sin :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_sin fun x ↦ by
      rw [Real.deriv_sin, ← NNReal.coe_le_coe]
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x
  have hc_lip : LipschitzOnWith (1 * M) (fun s ↦ Real.cos (θ s)) (Icc a b) :=
    hcos_lip1.comp_lipschitzOnWith hθ_lip
  have hs_lip : LipschitzOnWith (1 * M) (fun s ↦ Real.sin (θ s)) (Icc a b) :=
    hsin_lip1.comp_lipschitzOnWith hθ_lip
  have hx0_sq := lipschitzOnWith_mul_of_bdd h0_lip h0_lip h0_bdd h0_bdd
  have hx1_sq := lipschitzOnWith_mul_of_bdd h1_lip h1_lip h1_bdd h1_bdd
  have hR_lip := hx0_sq.add hx1_sq
  let KR : ℝ≥0 := 1 * B + B * 1 + (1 * B + B * 1)
  have hR_min : ∀ s ∈ Icc a b, ‖ζ s_min‖ ^ 2 ≤ ζ s 0 ^ 2 + ζ s 1 ^ 2 := fun s hs ↦ by
    rw [← norm_sq_eq_coords]
    have hge : ‖ζ s_min‖ ≤ ‖ζ s‖ := isMinOn_iff.mp hs_min s hs
    exact sq_le_sq' (by linarith [hr_pos]) hge
  let Kinv : ℝ≥0 := ⟨(KR : ℝ) / ‖ζ s_min‖ ^ 4, by positivity⟩
  have hRinv_lip : LipschitzOnWith Kinv (fun s ↦ (ζ s 0 ^ 2 + ζ s 1 ^ 2)⁻¹) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hRx_pos : 0 < ζ x 0 ^ 2 + ζ x 1 ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hr_pos) (hR_min x hx)
    have hRy_pos : 0 < ζ y 0 ^ 2 + ζ y 1 ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hr_pos) (hR_min y hy)
    have hdR := (lipschitzOnWith_iff_dist_le_mul.mp hR_lip) x hx y hy
    simp only [Real.dist_eq, sq] at hdR ⊢
    have hprod_ge : ‖ζ s_min‖ ^ 4 ≤
        (ζ x 0 * ζ x 0 + ζ x 1 * ζ x 1) * (ζ y 0 * ζ y 0 + ζ y 1 * ζ y 1) := by
      have hx_ge := hR_min x hx
      have hy_ge := hR_min y hy
      simp only [sq] at hx_ge hy_ge
      have hsq_nn : 0 ≤ ‖ζ s_min‖ * ‖ζ s_min‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hy_nn : 0 ≤ ζ y 0 * ζ y 0 + ζ y 1 * ζ y 1 :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      calc
        ‖ζ s_min‖ ^ 4 = (‖ζ s_min‖ * ‖ζ s_min‖) * (‖ζ s_min‖ * ‖ζ s_min‖) := by ring
        _ ≤ (ζ x 0 * ζ x 0 + ζ x 1 * ζ x 1) * (ζ y 0 * ζ y 0 + ζ y 1 * ζ y 1) :=
          mul_le_mul hx_ge hy_ge hsq_nn (hsq_nn.trans hx_ge)
    set Rx := ζ x 0 * ζ x 0 + ζ x 1 * ζ x 1
    set Ry := ζ y 0 * ζ y 0 + ζ y 1 * ζ y 1
    have hRx_p : 0 < Rx := by simpa [Rx, sq] using hRx_pos
    have hRy_p : 0 < Ry := by simpa [Ry, sq] using hRy_pos
    have hRxy_p : 0 < Rx * Ry := mul_pos hRx_p hRy_p
    have hinv_diff : |Rx⁻¹ - Ry⁻¹| = |Rx - Ry| / (Rx * Ry) := by
      have hsub_inv : Rx⁻¹ - Ry⁻¹ = -((Rx - Ry) / (Rx * Ry)) := by
        field_simp [hRx_p.ne', hRy_p.ne']
        ring
      rw [hsub_inv, abs_neg, abs_div, abs_of_pos hRxy_p]
    rw [hinv_diff]
    have hr4_pos : 0 < ‖ζ s_min‖ ^ 4 := by positivity
    calc
      |Rx - Ry| / (Rx * Ry)
          ≤ |Rx - Ry| / ‖ζ s_min‖ ^ 4 :=
            div_le_div_of_nonneg_left (abs_nonneg _) hr4_pos hprod_ge
      _ ≤ ((KR : ℝ) * |x - y|) / ‖ζ s_min‖ ^ 4 :=
            div_le_div_of_nonneg_right hdR hr4_pos.le
      _ = (Kinv : ℝ) * |x - y| := by
            change ((KR : ℝ) * |x - y|) / ‖ζ s_min‖ ^ 4 = ((KR : ℝ) / ‖ζ s_min‖ ^ 4) * |x - y|
            ring
  let Binv : ℝ≥0 := ⟨1 / ‖ζ s_min‖ ^ 2, by positivity⟩
  have hRinv_bdd : ∀ s ∈ Icc a b, |(ζ s 0 ^ 2 + ζ s 1 ^ 2)⁻¹| ≤ (Binv : ℝ) := fun s hs ↦ by
    have hRs_pos : 0 < ζ s 0 ^ 2 + ζ s 1 ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hr_pos) (hR_min s hs)
    rw [abs_of_pos (inv_pos.mpr hRs_pos), ← one_div]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hr_pos) (hR_min s hs)
  have hcx1 := lipschitzOnWith_mul_of_bdd (Bf := 1) hc_lip h1_lip
    (fun s _ ↦ by simpa using Real.abs_cos_le_one (θ s)) h1_bdd
  have hsx0 := lipschitzOnWith_mul_of_bdd (Bf := 1) hs_lip h0_lip
    (fun s _ ↦ by simpa using Real.abs_sin_le_one (θ s)) h0_bdd
  let KQ : ℝ≥0 := (1 * M * B + 1 * 1) + (1 * M * B + 1 * 1)
  have hQ_lip : LipschitzOnWith KQ (fun s ↦ Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0)
      (Icc a b) := by
    convert hcx1.add hsx0.neg using 2
  have hQ_bdd : ∀ s ∈ Icc a b, |Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0| ≤
      ((B + B : ℝ≥0) : ℝ) := fun s hs ↦ by
    calc
      |Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0|
          ≤ |Real.cos (θ s) * ζ s 1| + |Real.sin (θ s) * ζ s 0| := abs_sub _ _
      _ = |Real.cos (θ s)| * |ζ s 1| + |Real.sin (θ s)| * |ζ s 0| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (B : ℝ) + 1 * (B : ℝ) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact h1_bdd s hs
          · exact Real.abs_sin_le_one _
          · exact h0_bdd s hs
      _ = ((B + B : ℝ≥0) : ℝ) := by push_cast; ring
  have hQ2_lip := lipschitzOnWith_mul_of_bdd (Bf := B + B) (Bg := B + B)
    hQ_lip hQ_lip hQ_bdd hQ_bdd
  have hQ2_bdd : ∀ s ∈ Icc a b,
      |(Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0) *
        (Real.cos (θ s) * ζ s 1 - Real.sin (θ s) * ζ s 0)| ≤
        (((B + B) * (B + B) : ℝ≥0) : ℝ) := fun s hs ↦ by
    rw [abs_mul]
    exact mul_self_le_mul_self (abs_nonneg _) (hQ_bdd s hs)
  have hH_raw := lipschitzOnWith_mul_of_bdd (Bf := (B + B) * (B + B)) (Bg := Binv)
    hQ2_lip hRinv_lip hQ2_bdd hRinv_bdd
  have hKH : LipschitzOnWith ((KQ * (B + B) + (B + B) * KQ) * Binv +
      (B + B) * (B + B) * Kinv) H (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy
    simpa only [H, sq, div_eq_mul_inv] using hH_raw hx hy
  have hH_ac : AbsolutelyContinuousOnInterval H a b := hKH.absolutelyContinuousOnInterval
  have hae_H0 : ∀ᵐ s ∂volume, s ∈ uIcc a b → HasDerivAt H 0 s := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae_ζ hae_θ
    filter_upwards [hae_ζ, hae_θ] with s hdζ hdθ hs_u
    rw [uIcc_of_le hab] at hs_u
    have hx₀ : HasDerivAt (fun t ↦ ζ t 0) (unitDir (φ s) 0) s :=
      (proj0.hasFDerivAt.comp_hasDerivAt s (hdζ hs_u)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hx₁ : HasDerivAt (fun t ↦ ζ t 1) (unitDir (φ s) 1) s :=
      (proj1.hasFDerivAt.comp_hasDerivAt s (hdζ hs_u)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hR_ne : ζ s 0 ^ 2 + ζ s 1 ^ 2 ≠ 0 := by
      rw [← norm_sq_eq_coords]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hζ_ne s hs_u))
    have hθ_s : HasDerivAt θ
        ((ζ s 0 * unitDir (φ s) 1 - ζ s 1 * unitDir (φ s) 0) / (ζ s 0 ^ 2 + ζ s 1 ^ 2)) s := by
      simpa [ω, wedge2D_def, norm_sq_eq_coords] using hdθ hs_u
    exact hasDerivAt_polarInvariant_zero hR_ne hx₀ hx₁ hθ_s
  obtain ⟨C, hC⟩ := hH_ac.const_of_ae_hasDerivAt_zero hae_H0
  have hHa : H a = 0 := by
    have hθa : θ a = θ_a := polarAngleLift_self ζ _ a θ_a
    have hqa : Real.cos θ_a * (‖ζ a‖ • unitDir θ_a) 1 -
        Real.sin θ_a * (‖ζ a‖ • unitDir θ_a) 0 = 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul, unitDir_zero_coord, unitDir_one_coord]
      ring
    dsimp [H]
    rw [hθa, ha_init, hqa]
    simp
  have hH_zero : ∀ s ∈ Icc a b, H s = 0 := by
    intro s hs
    rw [uIcc_of_le hab] at hC
    rw [hC s hs, ← hC a ha_mem, hHa]
  exact polar_eq_of_invariant_zero hab hζ_cont hθ_lip.continuousOn hζ_ne
    (by simpa [θ, polarAngleLift_self] using ha_init) hH_zero

end PolarLift

end PlanarConvexCurve
