module

public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Power-Law Degenerate Parabolic Equations, Uniqueness, and Cox–Hobson Bubbles

This file develops the classical theory of one-dimensional power-law degenerate parabolic
(constant-elasticity-of-variance, CEV) equations and backward Feller equations on the half-line:

* the power-degenerate operator
  `powerDegenerateOp a α u τ y = ∂_τ u(τ, y) - a y^{2α} ∂_{yy} u(τ, y)` and the backward Feller
  operator `backwardFellerOp a b c U τ x = ∂_τ U(τ, x) - (a x ∂_{xx} U(τ, x) + (b x + c) ∂_x U)`,
* the CEV-to-Feller power change of variables
  `cevToFellerCoord a α y = (2 a (1 - α)^2)⁻¹ y^{2(1 - α)}` for `α ≠ 1`, which pulls
  `backwardFellerOp 2 0 ((1 - 2 α) / (1 - α))` back to `powerDegenerateOp a α`, together with the
  specialization `(a, α) = (2, 3/2)` (`x = y⁻¹`, `c = 4`),
* uniform sublinear spatial growth `HasSublinearGrowthOn` and Ekström–Tysk uniqueness theorems both
  on `[0, T] × [0, ∞)` (with prescribed or intrinsic `0 < α` boundary behavior at `y = 0`) and on
  `[0, T] × (0, ∞)` for an inaccessible origin `1 ≤ α` under `o(y^{-2α})` or bounded behavior near
  `y = 0`,
* Cox–Hobson's explicit Gaussian-CDF asset solution `coxHobsonAsset` and strict local-martingale
  bubble `coxHobsonBubble` for the `α = 2` CEV equation (`a = σ² / 2`), establishing classical PDE
  satisfaction, continuity on `[0, ∞) × (0, ∞)` with zero initial data for the bubble, and exact
  linear asymptotics `coxHobsonBubble σ t y / y → 1` as `y → +∞` witnessing sharpness of the
  sublinear-growth uniqueness threshold.

## Main declarations

* `PaperLib.DegenerateParabolic.powerDegenerateOp`,
  `PaperLib.DegenerateParabolic.backwardFellerOp`: power-law degenerate parabolic (CEV) and
  backward Feller differential operators with linearity lemmas.
* `PaperLib.DegenerateParabolic.cevToFellerCoord`,
  `PaperLib.DegenerateParabolic.powerDegenerateOp_comp_cevToFellerCoord`,
  `PaperLib.DegenerateParabolic.powerDegenerateOp_two_three_halves_comp_inv`: CEV-to-Feller
  coordinate transformation and its `(a, α) = (2, 3/2)` reciprocal specialization.
* `PaperLib.DegenerateParabolic.HasSublinearGrowthOn`,
  `PaperLib.DegenerateParabolic.eq_of_powerDegenerateOp_eq_on_Ici`,
  `PaperLib.DegenerateParabolic.eq_of_powerDegenerateOp_eq_on_Ioi`: uniform sublinear spatial
  growth and Ekström–Tysk uniqueness theorems on closed and open half-lines.
* `PaperLib.DegenerateParabolic.coxHobsonAsset`, `PaperLib.DegenerateParabolic.coxHobsonBubble`,
  `PaperLib.DegenerateParabolic.powerDegenerateOp_coxHobsonBubble`,
  `PaperLib.DegenerateParabolic.not_hasSublinearGrowthOn_coxHobsonBubble`: Cox–Hobson (`α = 2`)
  explicit asset and bubble solutions, regularity, initial-value behavior, and linear growth at
  infinity.

## References

* Erik Ekström and Johan Tysk, *Bubbles, convexity and the Black–Scholes equation*, Annals of
  Applied Probability 19 (2009), 1369–1384, doi:10.1214/08-aap579.
* Erik Ekström and Johan Tysk, *Boundary conditions for the single-factor term structure equation*,
  Annals of Applied Probability 21 (2010), 332–350, doi:10.1214/10-aap698.
* Y.-L. Hsu, T.-I. Lin, and C.-F. Lee, *Constant elasticity of variance (CEV) option pricing model:
  Integration and detailed derivation*, Mathematics and Computers in Simulation 79 (2007), 60–71,
  doi:10.1016/j.matcom.2007.09.012.
-/

public section

noncomputable section

open Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace PaperLib.DegenerateParabolic

/-! ### Part 1: Power-Degenerate (CEV) and Backward Feller Operators -/

section Operators

/-- The one-dimensional power-law degenerate parabolic (CEV) differential operator
`(\mathcal{L}_{a, α} u)(τ, y) = ∂_τ u(τ, y) - a y^{2α} ∂_{yy} u(τ, y)`. -/
def powerDegenerateOp (a α : ℝ) (u : ℝ → ℝ → ℝ) (τ y : ℝ) : ℝ :=
  deriv (fun s ↦ u s y) τ - a * y ^ (2 * α) * deriv (deriv (u τ)) y

/-- Defining formula for `powerDegenerateOp`. -/
theorem powerDegenerateOp_def (a α : ℝ) (u : ℝ → ℝ → ℝ) (τ y : ℝ) :
    powerDegenerateOp a α u τ y =
      deriv (fun s ↦ u s y) τ - a * y ^ (2 * α) * deriv (deriv (u τ)) y := by
  rfl

/-- Zero-function evaluation for `powerDegenerateOp`. -/
@[simp]
theorem powerDegenerateOp_zero (a α τ y : ℝ) :
    powerDegenerateOp a α 0 τ y = 0 := by
  simp [powerDegenerateOp]

/-- Constant-function evaluation for `powerDegenerateOp`. -/
@[simp]
theorem powerDegenerateOp_const (a α c τ y : ℝ) :
    powerDegenerateOp a α (fun _ _ ↦ c) τ y = 0 := by
  have h1 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  simp [powerDegenerateOp, h1]

/-- Negation linearity of `powerDegenerateOp`. -/
@[simp]
theorem powerDegenerateOp_neg (a α : ℝ) (u : ℝ → ℝ → ℝ) (τ y : ℝ) :
    powerDegenerateOp a α (-u) τ y = -powerDegenerateOp a α u τ y := by
  have h1 : deriv (-u τ) = fun z ↦ -deriv (u τ) z := funext fun _ ↦ deriv.neg
  have h2 : deriv (fun s ↦ -u s y) τ = -deriv (fun s ↦ u s y) τ := deriv.neg
  have h3 : deriv (fun z ↦ -deriv (u τ) z) y = -deriv (deriv (u τ)) y := deriv.neg
  simp only [powerDegenerateOp, Pi.neg_apply, h1, h2, h3]
  ring

/-- Scalar linearity of `powerDegenerateOp`. -/
@[simp]
theorem powerDegenerateOp_smul (a α c : ℝ) (u : ℝ → ℝ → ℝ) (τ y : ℝ) :
    powerDegenerateOp a α (c • u) τ y = c * powerDegenerateOp a α u τ y := by
  have h1 : deriv (c • u τ) = fun z ↦ c * deriv (u τ) z :=
    funext fun _ ↦ deriv_const_mul_field c
  have h2 : deriv (fun s ↦ c * u s y) τ = c * deriv (fun s ↦ u s y) τ := deriv_const_mul_field c
  have h3 : deriv (fun z ↦ c * deriv (u τ) z) y = c * deriv (deriv (u τ)) y :=
    deriv_const_mul_field c
  simp only [powerDegenerateOp, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
  ring

private lemma deriv_deriv_add_of_contDiffAt {f g : ℝ → ℝ} {y : ℝ}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    deriv (deriv (f + g)) y = deriv (deriv f) y + deriv (deriv g) y := by
  have hf_ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have hg_ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have h_eq : deriv (f + g) =ᶠ[𝓝 y] fun z ↦ deriv f z + deriv g z :=
    (hf_ev.and hg_ev).mono fun _ ⟨hfz, hgz⟩ ↦ deriv_add hfz hgz
  have hdf : DifferentiableAt ℝ (deriv f) y :=
    (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) y :=
    (hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd : deriv (fun z ↦ deriv f z + deriv g z) y = deriv (deriv f) y + deriv (deriv g) y :=
    (hdf.hasDerivAt.add hdg.hasDerivAt).deriv
  rw [h_eq.deriv_eq, hd]

/-- Additive linearity of `powerDegenerateOp` for functions `C^2` in space and differentiable in
time. -/
theorem powerDegenerateOp_add {a α τ y : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu_y : ContDiffAt ℝ 2 (u τ) y) (hv_y : ContDiffAt ℝ 2 (v τ) y)
    (hu_τ : DifferentiableAt ℝ (fun s ↦ u s y) τ)
    (hv_τ : DifferentiableAt ℝ (fun s ↦ v s y) τ) :
    powerDegenerateOp a α (u + v) τ y =
      powerDegenerateOp a α u τ y + powerDegenerateOp a α v τ y := by
  have hdτ : deriv (fun s ↦ u s y + v s y) τ =
      deriv (fun s ↦ u s y) τ + deriv (fun s ↦ v s y) τ :=
    (hu_τ.hasDerivAt.add hv_τ.hasDerivAt).deriv
  simp only [powerDegenerateOp, Pi.add_apply]
  rw [hdτ, deriv_deriv_add_of_contDiffAt hu_y hv_y]
  ring

/-- Subtractive linearity of `powerDegenerateOp` for functions `C^2` in space and differentiable in
time. -/
theorem powerDegenerateOp_sub {a α τ y : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu_y : ContDiffAt ℝ 2 (u τ) y) (hv_y : ContDiffAt ℝ 2 (v τ) y)
    (hu_τ : DifferentiableAt ℝ (fun s ↦ u s y) τ)
    (hv_τ : DifferentiableAt ℝ (fun s ↦ v s y) τ) :
    powerDegenerateOp a α (u - v) τ y =
      powerDegenerateOp a α u τ y - powerDegenerateOp a α v τ y := by
  rw [sub_eq_add_neg, powerDegenerateOp_add hu_y hv_y.neg hu_τ hv_τ.neg, powerDegenerateOp_neg,
    sub_eq_add_neg]

/-- The backward Feller differential operator
`(\mathcal{F}_{a, b, c} U)(τ, x) = ∂_τ U(τ, x) - (a x ∂_{xx} U(τ, x) + (b x + c) ∂_x U(τ, x))`. -/
def backwardFellerOp (a b c : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) τ - (a * x * deriv (deriv (u τ)) x + (b * x + c) * deriv (u τ) x)

/-- Defining formula for `backwardFellerOp`. -/
theorem backwardFellerOp_def (a b c : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    backwardFellerOp a b c u τ x =
      deriv (fun s ↦ u s x) τ - (a * x * deriv (deriv (u τ)) x + (b * x + c) * deriv (u τ) x) := by
  rfl

/-- Zero-function evaluation for `backwardFellerOp`. -/
@[simp]
theorem backwardFellerOp_zero (a b c τ x : ℝ) :
    backwardFellerOp a b c 0 τ x = 0 := by
  simp [backwardFellerOp]

/-- Constant-function evaluation for `backwardFellerOp`. -/
@[simp]
theorem backwardFellerOp_const (a b c d τ x : ℝ) :
    backwardFellerOp a b c (fun _ _ ↦ d) τ x = 0 := by
  have h1 : deriv (fun _ : ℝ ↦ d) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ d
  simp [backwardFellerOp, h1]

/-- Negation linearity of `backwardFellerOp`. -/
@[simp]
theorem backwardFellerOp_neg (a b c : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    backwardFellerOp a b c (-u) τ x = -backwardFellerOp a b c u τ x := by
  have h1 : deriv (-u τ) = fun z ↦ -deriv (u τ) z := funext fun _ ↦ deriv.neg
  have h2 : deriv (fun s ↦ -u s x) τ = -deriv (fun s ↦ u s x) τ := deriv.neg
  have h3 : deriv (fun z ↦ -deriv (u τ) z) x = -deriv (deriv (u τ)) x := deriv.neg
  simp only [backwardFellerOp, Pi.neg_apply, h1, h2, h3]
  ring

/-- Scalar linearity of `backwardFellerOp`. -/
@[simp]
theorem backwardFellerOp_smul (a b c k : ℝ) (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    backwardFellerOp a b c (k • u) τ x = k * backwardFellerOp a b c u τ x := by
  have h1 : deriv (k • u τ) = fun z ↦ k * deriv (u τ) z :=
    funext fun _ ↦ deriv_const_mul_field k
  have h2 : deriv (fun s ↦ k * u s x) τ = k * deriv (fun s ↦ u s x) τ := deriv_const_mul_field k
  have h3 : deriv (fun z ↦ k * deriv (u τ) z) x = k * deriv (deriv (u τ)) x :=
    deriv_const_mul_field k
  simp only [backwardFellerOp, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
  ring

/-- Additive linearity of `backwardFellerOp` for functions `C^2` in space and differentiable in
time. -/
theorem backwardFellerOp_add {a b c τ x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu_x : ContDiffAt ℝ 2 (u τ) x) (hv_x : ContDiffAt ℝ 2 (v τ) x)
    (hu_τ : DifferentiableAt ℝ (fun s ↦ u s x) τ)
    (hv_τ : DifferentiableAt ℝ (fun s ↦ v s x) τ) :
    backwardFellerOp a b c (u + v) τ x =
      backwardFellerOp a b c u τ x + backwardFellerOp a b c v τ x := by
  have hd1 : deriv (u τ + v τ) x = deriv (u τ) x + deriv (v τ) x :=
    deriv_add (hu_x.differentiableAt (by simp)) (hv_x.differentiableAt (by simp))
  have hdτ : deriv (fun s ↦ u s x + v s x) τ =
      deriv (fun s ↦ u s x) τ + deriv (fun s ↦ v s x) τ :=
    (hu_τ.hasDerivAt.add hv_τ.hasDerivAt).deriv
  simp only [backwardFellerOp, Pi.add_apply]
  rw [hdτ, deriv_deriv_add_of_contDiffAt hu_x hv_x, hd1]
  ring

/-- Subtractive linearity of `backwardFellerOp` for functions `C^2` in space and differentiable in
time. -/
theorem backwardFellerOp_sub {a b c τ x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu_x : ContDiffAt ℝ 2 (u τ) x) (hv_x : ContDiffAt ℝ 2 (v τ) x)
    (hu_τ : DifferentiableAt ℝ (fun s ↦ u s x) τ)
    (hv_τ : DifferentiableAt ℝ (fun s ↦ v s x) τ) :
    backwardFellerOp a b c (u - v) τ x =
      backwardFellerOp a b c u τ x - backwardFellerOp a b c v τ x := by
  rw [sub_eq_add_neg, backwardFellerOp_add hu_x hv_x.neg hu_τ hv_τ.neg, backwardFellerOp_neg,
    sub_eq_add_neg]

end Operators

/-! ### Part 2: CEV-to-Feller Coordinate Transformation -/

section CevToFeller

/-- The CEV-to-Feller power change of variables
`x(y) = (2 a (1 - α)^2)⁻¹ y^{2(1 - α)}` mapping `(0, ∞)` onto `(0, ∞)` for `0 < a` and `α ≠ 1`. -/
def cevToFellerCoord (a α y : ℝ) : ℝ :=
  (2 * a * (1 - α) ^ 2)⁻¹ * y ^ (2 * (1 - α))

/-- Defining formula for `cevToFellerCoord`. -/
theorem cevToFellerCoord_def (a α y : ℝ) :
    cevToFellerCoord a α y = (2 * a * (1 - α) ^ 2)⁻¹ * y ^ (2 * (1 - α)) := by
  rfl

/-- `cevToFellerCoord a α` maps `(0, ∞)` into `(0, ∞)` when `0 < a` and `α ≠ 1`. -/
theorem cevToFellerCoord_pos {a α y : ℝ} (ha : 0 < a) (hα : α ≠ 1) (hy : 0 < y) :
    0 < cevToFellerCoord a α y := by
  have _hα' : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [cevToFellerCoord]
  positivity

/-- First derivative of `cevToFellerCoord a α` on `(0, ∞)`. -/
theorem hasDerivAt_cevToFellerCoord {a α y : ℝ} (ha : 0 < a) (hα : α ≠ 1) (hy : 0 < y) :
    HasDerivAt (cevToFellerCoord a α) ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α)) y := by
  have ha' : a ≠ 0 := ha.ne'
  have hα' : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hd : HasDerivAt (cevToFellerCoord a α)
      ((2 * a * (1 - α) ^ 2)⁻¹ * (2 * (1 - α) * y ^ (2 * (1 - α) - 1))) y :=
    (Real.hasDerivAt_rpow_const (p := 2 * (1 - α)) (Or.inl hy.ne')).const_mul
      (2 * a * (1 - α) ^ 2)⁻¹
  refine hd.congr_deriv ?_
  rw [show 2 * (1 - α) - 1 = 1 - 2 * α from by ring]
  field_simp

/-- Smoothness of `cevToFellerCoord a α` at any positive spatial point `0 < y`. -/
theorem contDiffAt_cevToFellerCoord (a α : ℝ) {y : ℝ} {n : WithTop ℕ∞} (hy : 0 < y) :
    ContDiffAt ℝ n (cevToFellerCoord a α) y :=
  contDiffAt_const.mul (ContDiffAt.rpow_const_of_ne contDiffAt_id hy.ne')

/-- Under `x = cevToFellerCoord a α y` (`0 < a`, `α ≠ 1`, `0 < y`), pulling back a spatially `C^2`
function `U` identifies the power-degenerate operator `powerDegenerateOp a α` with the backward
Feller operator `backwardFellerOp 2 0 ((1 - 2 * α) / (1 - α))`. -/
theorem powerDegenerateOp_comp_cevToFellerCoord {a α y τ : ℝ} {U : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hα : α ≠ 1) (hy : 0 < y)
    (hU : ContDiffAt ℝ 2 (U τ) (cevToFellerCoord a α y)) :
    powerDegenerateOp a α (fun s z ↦ U s (cevToFellerCoord a α z)) τ y =
      backwardFellerOp 2 0 ((1 - 2 * α) / (1 - α)) U τ (cevToFellerCoord a α y) := by
  have ha' : a ≠ 0 := ha.ne'
  have hα' : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  set φ := cevToFellerCoord a α
  have hφ_cont : ContinuousAt φ y := (contDiffAt_cevToFellerCoord a α hy (n := 2)).continuousAt
  have h_d1_ev : deriv (fun z ↦ U τ (φ z)) =ᶠ[𝓝 y]
      fun z ↦ deriv (U τ) (φ z) * ((a * (1 - α))⁻¹ * z ^ (1 - 2 * α)) := by
    filter_upwards [Ioi_mem_nhds hy, hφ_cont.eventually (hU.eventually (by simp))] with z hz hUz
    exact (((hUz.differentiableAt (by simp)).hasDerivAt).comp z
      (hasDerivAt_cevToFellerCoord ha hα hz)).deriv
  have hd_left : HasDerivAt (fun z ↦ deriv (U τ) (φ z))
      (deriv (deriv (U τ)) (φ y) * ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α))) y :=
    (((hU.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).comp y
      (hasDerivAt_cevToFellerCoord ha hα hy)
  have hd_right : HasDerivAt (fun z ↦ (a * (1 - α))⁻¹ * z ^ (1 - 2 * α))
      ((a * (1 - α))⁻¹ * ((1 - 2 * α) * y ^ (1 - 2 * α - 1))) y :=
    (Real.hasDerivAt_rpow_const (p := 1 - 2 * α) (Or.inl hy.ne')).const_mul (a * (1 - α))⁻¹
  have hd2 : deriv (deriv (fun z ↦ U τ (φ z))) y =
      deriv (deriv (U τ)) (φ y) * ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α)) *
        ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α)) +
      deriv (U τ) (φ y) * ((a * (1 - α))⁻¹ * ((1 - 2 * α) * y ^ (1 - 2 * α - 1))) := by
    rw [h_d1_ev.deriv_eq]
    exact (hd_left.mul hd_right).deriv
  simp only [powerDegenerateOp, backwardFellerOp, zero_mul, zero_add, hd2]
  have hy1 : y ^ (2 * α) * (y ^ (1 - 2 * α) * y ^ (1 - 2 * α)) = y ^ (2 * (1 - α)) := by
    rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  have hy2 : y ^ (2 * α) * y ^ (1 - 2 * α - 1) = 1 := by
    rw [← Real.rpow_add hy, show 2 * α + (1 - 2 * α - 1) = 0 from by ring, Real.rpow_zero]
  have hmain : a * y ^ (2 * α) *
      (deriv (deriv (U τ)) (φ y) * ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α)) *
        ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α)) +
      deriv (U τ) (φ y) * ((a * (1 - α))⁻¹ * ((1 - 2 * α) * y ^ (1 - 2 * α - 1)))) =
      2 * φ y * deriv (deriv (U τ)) (φ y) + (1 - 2 * α) / (1 - α) * deriv (U τ) (φ y) := by
    have hexp1 : a * y ^ (2 * α) *
        (deriv (deriv (U τ)) (φ y) * ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α)) *
          ((a * (1 - α))⁻¹ * y ^ (1 - 2 * α))) =
        a * (a * (1 - α))⁻¹ * (a * (1 - α))⁻¹ *
          (y ^ (2 * α) * (y ^ (1 - 2 * α) * y ^ (1 - 2 * α))) *
          deriv (deriv (U τ)) (φ y) := by ring
    have hexp2 : a * y ^ (2 * α) *
        (deriv (U τ) (φ y) * ((a * (1 - α))⁻¹ * ((1 - 2 * α) * y ^ (1 - 2 * α - 1)))) =
        a * (a * (1 - α))⁻¹ * (1 - 2 * α) * (y ^ (2 * α) * y ^ (1 - 2 * α - 1)) *
          deriv (U τ) (φ y) := by ring
    rw [mul_add, hexp1, hexp2, hy1, hy2]
    change _ = 2 * ((2 * a * (1 - α) ^ 2)⁻¹ * y ^ (2 * (1 - α))) * deriv (deriv (U τ)) (φ y) +
      (1 - 2 * α) / (1 - α) * deriv (U τ) (φ y)
    field_simp
  rw [hmain]

/-- Classical solution pullback under `cevToFellerCoord`: if `U` is `C^2` in space and
differentiable in time at `(τ, cevToFellerCoord a α y)` (`0 < a`, `α ≠ 1`, `0 < y`), then the
pullback `u(s, z) = U(s, cevToFellerCoord a α z)` is `C^2` in space at `y`, differentiable in time
at `τ`, and satisfies the CEV–Feller operator identity. -/
theorem contDiffAt_and_powerDegenerateOp_comp_cevToFellerCoord {a α y τ : ℝ} {U : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hα : α ≠ 1) (hy : 0 < y)
    (hU : ContDiffAt ℝ 2 (U τ) (cevToFellerCoord a α y))
    (hU_τ : DifferentiableAt ℝ (fun s ↦ U s (cevToFellerCoord a α y)) τ) :
    ContDiffAt ℝ 2 (fun z ↦ U τ (cevToFellerCoord a α z)) y ∧
      DifferentiableAt ℝ (fun s ↦ U s (cevToFellerCoord a α y)) τ ∧
      powerDegenerateOp a α (fun s z ↦ U s (cevToFellerCoord a α z)) τ y =
        backwardFellerOp 2 0 ((1 - 2 * α) / (1 - α)) U τ (cevToFellerCoord a α y) :=
  ⟨hU.comp y (contDiffAt_cevToFellerCoord a α hy), hU_τ,
    powerDegenerateOp_comp_cevToFellerCoord ha hα hy hU⟩

/-- At `(a, α) = (2, 3 / 2)`, the CEV-to-Feller coordinate transformation reduces to the reciprocal
map `y ↦ y⁻¹`. -/
@[simp]
theorem cevToFellerCoord_two_three_halves (y : ℝ) :
    cevToFellerCoord 2 (3 / 2) y = y⁻¹ := by
  rw [cevToFellerCoord, show (2 * (2 : ℝ) * (1 - 3 / 2) ^ 2)⁻¹ = 1 from by norm_num,
    show (2 : ℝ) * (1 - 3 / 2) = -1 from by norm_num, one_mul, Real.rpow_neg_one]

/-- At `(a, α) = (2, 3 / 2)` (`c = (1 - 2 α) / (1 - α) = 4`), the reciprocal change of variables
`y ↦ y⁻¹` on `(0, ∞)` pulls `backwardFellerOp 2 0 4` (`∂_τ U - (2 x ∂_{xx} U + 4 ∂_x U)`) back to
`powerDegenerateOp 2 (3 / 2)` (`∂_τ u - 2 y^3 ∂_{yy} u`). -/
theorem powerDegenerateOp_two_three_halves_comp_inv {y τ : ℝ} {U : ℝ → ℝ → ℝ}
    (hy : 0 < y) (hU : ContDiffAt ℝ 2 (U τ) y⁻¹) :
    powerDegenerateOp 2 (3 / 2) (fun s z ↦ U s z⁻¹) τ y =
      backwardFellerOp 2 0 4 U τ y⁻¹ := by
  have hU' : ContDiffAt ℝ 2 (U τ) (cevToFellerCoord 2 (3 / 2) y) := by
    rwa [cevToFellerCoord_two_three_halves]
  have h := powerDegenerateOp_comp_cevToFellerCoord (τ := τ)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (3 / 2 : ℝ) ≠ 1) hy hU'
  have hc : (1 - 2 * (3 / 2 : ℝ)) / (1 - 3 / 2) = 4 := by norm_num
  simpa only [cevToFellerCoord_two_three_halves, hc] using h

end CevToFeller

/-! ### Part 3: Sublinear Spatial Growth and Ekström–Tysk Uniqueness Theorems -/

section SublinearUniqueness

/-- Uniform sublinear spatial growth of `u` as `y → +∞` on the time horizon `[0, T]`:
for every `ε > 0`, there exists `R > 0` such that `|u τ y| ≤ ε * y` for all `τ ∈ [0, T]` and
`y ≥ R`. -/
def HasSublinearGrowthOn (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ ε > 0, ∃ R > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, R ≤ y → |u τ y| ≤ ε * y

/-- Defining formula for `HasSublinearGrowthOn`. -/
theorem hasSublinearGrowthOn_def (u : ℝ → ℝ → ℝ) (T : ℝ) :
    HasSublinearGrowthOn u T =
      (∀ ε > 0, ∃ R > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, R ≤ y → |u τ y| ≤ ε * y) := by
  rfl

/-- Characterization of `HasSublinearGrowthOn`. -/
@[grind =]
theorem hasSublinearGrowthOn_iff {u : ℝ → ℝ → ℝ} {T : ℝ} :
    HasSublinearGrowthOn u T ↔
      ∀ ε > 0, ∃ R > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, R ≤ y → |u τ y| ≤ ε * y :=
  Iff.rfl

/-- The identically zero function has sublinear growth on `[0, T]`. -/
@[simp]
theorem hasSublinearGrowthOn_zero (T : ℝ) : HasSublinearGrowthOn 0 T := fun ε hε ↦
  ⟨1, one_pos, fun _ _ _ hy ↦ by
    simp only [Pi.zero_apply, abs_zero]; exact mul_nonneg hε.le (zero_le_one.trans hy)⟩

/-- Sublinear growth is preserved under negation. -/
theorem HasSublinearGrowthOn.neg {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : HasSublinearGrowthOn u T) :
    HasSublinearGrowthOn (-u) T := fun ε hε ↦ by
  obtain ⟨R, hR, h⟩ := hu ε hε
  exact ⟨R, hR, fun τ hτ y hy ↦ by simpa only [Pi.neg_apply, abs_neg] using h hτ hy⟩

/-- Equivalence characterization of `HasSublinearGrowthOn` under negation. -/
@[simp]
theorem hasSublinearGrowthOn_neg_iff {u : ℝ → ℝ → ℝ} {T : ℝ} :
    HasSublinearGrowthOn (-u) T ↔ HasSublinearGrowthOn u T :=
  ⟨fun h ↦ neg_neg u ▸ h.neg, HasSublinearGrowthOn.neg⟩

/-- Sublinear growth is closed under addition. -/
theorem HasSublinearGrowthOn.add {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : HasSublinearGrowthOn u T) (hv : HasSublinearGrowthOn v T) :
    HasSublinearGrowthOn (u + v) T := fun ε hε ↦ by
  obtain ⟨R₁, hR₁, h₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨R₂, _, h₂⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun τ hτ y hy ↦ ?_⟩
  have hsum := add_le_add (h₁ hτ ((le_max_left R₁ R₂).trans hy))
    (h₂ hτ ((le_max_right R₁ R₂).trans hy))
  simp only [Pi.add_apply]
  linarith [abs_add_le (u τ y) (v τ y)]

/-- Sublinear growth is closed under subtraction. -/
theorem HasSublinearGrowthOn.sub {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : HasSublinearGrowthOn u T) (hv : HasSublinearGrowthOn v T) :
    HasSublinearGrowthOn (u - v) T :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Sublinear growth is closed under constant multiplication. -/
theorem HasSublinearGrowthOn.const_mul {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : HasSublinearGrowthOn u T) (c : ℝ) :
    HasSublinearGrowthOn (fun τ y ↦ c * u τ y) T := by
  by_cases hc : c = 0
  · subst hc
    intro ε hε
    exact ⟨1, one_pos, fun _ _ _ hy ↦ by
      simp only [zero_mul, abs_zero]; exact mul_nonneg hε.le (zero_le_one.trans hy)⟩
  · intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨R, hR, h⟩ := hu (ε / |c|) (div_pos hε hc_pos)
    refine ⟨R, hR, fun τ hτ y hy ↦ ?_⟩
    calc |c * u τ y| = |c| * |u τ y| := abs_mul c (u τ y)
      _ ≤ |c| * (ε / |c| * y) := mul_le_mul_of_nonneg_left (h hτ hy) hc_pos.le
      _ = ε * y := by have hne := hc_pos.ne'; field_simp

/-- Sublinear growth is closed under scalar multiplication. -/
theorem HasSublinearGrowthOn.smul {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : HasSublinearGrowthOn u T) (c : ℝ) :
    HasSublinearGrowthOn (c • u) T :=
  hu.const_mul c

/-- Any function uniformly bounded on `[0, T] × (0, ∞)` has sublinear spatial growth on `[0, T]`. -/
theorem hasSublinearGrowthOn_of_bounded {u : ℝ → ℝ → ℝ} {T C : ℝ}
    (hbound : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 < y → |u τ y| ≤ C) :
    HasSublinearGrowthOn u T := fun ε hε ↦ by
  refine ⟨max 1 (C / ε), lt_max_of_lt_left one_pos, fun τ hτ y hy ↦ ?_⟩
  have hy_pos : 0 < y := one_pos.trans_le ((le_max_left 1 (C / ε)).trans hy)
  have hCy : C ≤ y * ε := (div_le_iff₀ hε).mp ((le_max_right 1 (C / ε)).trans hy)
  linarith [hbound hτ hy_pos]

private lemma deriv_nonneg_of_max_on_Icc {g : ℝ → ℝ} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hg : DifferentiableAt ℝ g τ₀) (hmax : ∀ s ∈ Icc 0 τ₀, g s ≤ g τ₀) :
    0 ≤ deriv g τ₀ := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.1 hg.hasDerivAt).1 ?_
  have hmem : Ioo 0 τ₀ ∈ 𝓝[<] τ₀ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Ioi 0, Ioi_mem_nhds hτ₀, fun _ h ↦ h⟩
  filter_upwards [hmem] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (hmax s ⟨hs.1.le, hs.2.le⟩)) (sub_nonpos.2 hs.2.le)

private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {y₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f y₀) (hmax : IsLocalMax f y₀) :
    deriv (deriv f) y₀ ≤ 0 := by
  have hd0 : deriv f y₀ = 0 := hmax.deriv_eq_zero
  have hdf : HasDerivAt (deriv f) (deriv (deriv f) y₀) y₀ :=
    ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  by_contra! hpos
  have hev_slope :=
    ((hasDerivAt_iff_tendsto_slope_left_right.1 hdf).2).eventually (Ioi_mem_nhds hpos)
  have hev_dpos : ∀ᶠ z in 𝓝[>] y₀, 0 < deriv f z := by
    filter_upwards [hev_slope, self_mem_nhdsWithin] with z hz hzy
    rw [slope_def_field, hd0, sub_zero] at hz
    exact (div_pos_iff_of_pos_right (sub_pos.2 hzy)).1 hz
  have hf_diff : ∀ᶠ z in 𝓝 y₀, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have hall : ∀ᶠ z in 𝓝[>] y₀, f z ≤ f y₀ ∧ DifferentiableAt ℝ f z ∧ 0 < deriv f z :=
    (hmax.filter_mono nhdsWithin_le_nhds).and
      ((hf_diff.filter_mono nhdsWithin_le_nhds).and hev_dpos)
  obtain ⟨b, hyb, hb_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hyb' : y₀ < b := hyb
  let z₁ := (y₀ + b) / 2
  have hyz₁ : y₀ < z₁ := by dsimp [z₁]; linarith
  have hz₁b : z₁ < b := by dsimp [z₁]; linarith
  have hf_cont : ContinuousOn f (Icc y₀ z₁) := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.1 with rfl | hlt
    · exact (hf.differentiableAt (by simp)).continuousAt.continuousWithinAt
    · exact (hb_sub ⟨hlt, hz.2.trans_lt hz₁b⟩).2.1.continuousAt.continuousWithinAt
  have hf_diff_Ioo : DifferentiableOn ℝ f (Ioo y₀ z₁) := fun z hz ↦
    (hb_sub ⟨hz.1, hz.2.trans hz₁b⟩).2.1.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hyz₁ hf_cont hf_diff_Ioo
  have hc_pos : 0 < deriv f c := (hb_sub ⟨hc.1, hc.2.trans hz₁b⟩).2.2
  have hc_nonpos : deriv f c ≤ 0 := hslope ▸ div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hb_sub ⟨hyz₁, hz₁b⟩).1) (sub_pos.2 hyz₁).le
  linarith

/-- Compact-rectangle parabolic maximum principle for `powerDegenerateOp a α` (`0 < a`, `0 ≤ l`). -/
private lemma max_principle_rect {a α τ₀ l r : ℝ} {w : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hl : 0 ≤ l) (hτ₀ : 0 < τ₀) (hlr : l < r)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 τ₀ ×ˢ Icc l r))
    (hw_init : ∀ y ∈ Icc l r, w 0 y ≤ 0)
    (hw_left : ∀ τ ∈ Icc 0 τ₀, w τ l ≤ 0)
    (hw_right : ∀ τ ∈ Icc 0 τ₀, w τ r ≤ 0)
    (hw_c2 : ∀ τ ∈ Ioc 0 τ₀, ∀ y ∈ Ioo l r, ContDiffAt ℝ 2 (w τ) y)
    (hw_diff : ∀ τ ∈ Ioc 0 τ₀, ∀ y ∈ Ioo l r, DifferentiableAt ℝ (fun s ↦ w s y) τ)
    (hw_sub : ∀ τ ∈ Ioc 0 τ₀, ∀ y ∈ Ioo l r, powerDegenerateOp a α w τ y < 0) :
    ∀ τ ∈ Icc 0 τ₀, ∀ y ∈ Icc l r, w τ y ≤ 0 := by
  have hcomp : IsCompact (Icc 0 τ₀ ×ˢ Icc l r) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 τ₀ ×ˢ Icc l r).Nonempty := ⟨(0, l), ⟨le_rfl, hτ₀.le⟩, ⟨le_rfl, hlr.le⟩⟩
  obtain ⟨p, hm_mem, hm_max⟩ := hcomp.exists_isMaxOn hne hw_cont
  rcases p with ⟨τm, ym⟩
  have hτm : τm ∈ Icc 0 τ₀ := hm_mem.1
  have hym : ym ∈ Icc l r := hm_mem.2
  have hm_le : ∀ τ ∈ Icc 0 τ₀, ∀ y ∈ Icc l r, w τ y ≤ w τm ym :=
    fun τ hτ y hy ↦ isMaxOn_iff.mp hm_max (τ, y) ⟨hτ, hy⟩
  have hw_nonpos : w τm ym ≤ 0 := by
    by_contra! hw_pos
    have hτm_pos : 0 < τm := by
      rcases eq_or_lt_of_le hτm.1 with rfl | hpos
      · linarith [hw_init ym hym]
      · exact hpos
    have hym_gt : l < ym := by
      rcases eq_or_lt_of_le hym.1 with rfl | hlt
      · linarith [hw_left τm hτm]
      · exact hlt
    have hym_lt : ym < r := by
      rcases eq_or_lt_of_le hym.2 with rfl | hlt
      · linarith [hw_right τm hτm]
      · exact hlt
    have hτm_Ioc : τm ∈ Ioc 0 τ₀ := ⟨hτm_pos, hτm.2⟩
    have hym_Ioo : ym ∈ Ioo l r := ⟨hym_gt, hym_lt⟩
    have hym_pos : 0 < ym := hl.trans_lt hym_gt
    have hw_y_max : IsLocalMax (w τm) ym := by
      filter_upwards [Icc_mem_nhds hym_gt hym_lt] with y hy
      exact hm_le τm hτm y hy
    have hd2 := deriv_deriv_nonpos_of_isLocalMax (hw_c2 τm hτm_Ioc ym hym_Ioo) hw_y_max
    have hd1 := deriv_nonneg_of_max_on_Icc hτm_pos (hw_diff τm hτm_Ioc ym hym_Ioo)
      fun s hs ↦ hm_le s ⟨hs.1, hs.2.trans hτm.2⟩ ym hym
    have hay_pos : 0 < a * ym ^ (2 * α) := mul_pos ha (Real.rpow_pos_of_pos hym_pos (2 * α))
    have hterm : a * ym ^ (2 * α) * deriv (deriv (w τm)) ym ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hay_pos.le hd2
    have hop_lt := hw_sub τm hτm_Ioc ym hym_Ioo
    rw [powerDegenerateOp] at hop_lt
    linarith
  exact fun τ hτ y hy ↦ (hm_le τ hτ y hy).trans hw_nonpos

private lemma extend_eq_to_top_of_continuousOn {T y : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    {S : Set ℝ} (hy : y ∈ S) (hT : 0 < T)
    (hu₁ : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ S))
    (hu₂ : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ S))
    (heq : ∀ τ ∈ Ioo 0 T, u₁ τ y = u₂ τ y) :
    u₁ T y = u₂ T y := by
  have hc₁ : ContinuousOn (fun s ↦ u₁ s y) (Icc 0 T) :=
    hu₁.comp (Continuous.prodMk_left y).continuousOn fun s hs ↦ ⟨hs, hy⟩
  have hc₂ : ContinuousOn (fun s ↦ u₂ s y) (Icc 0 T) :=
    hu₂.comp (Continuous.prodMk_left y).continuousOn fun s hs ↦ ⟨hs, hy⟩
  have hlim_seq : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * T) atTop (𝓝 T) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const T
  have hmem_Ioo : ∀ n : ℕ, (1 - ((n : ℝ) + 2)⁻¹) * T ∈ Ioo 0 T := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two hn
    exact ⟨mul_pos (by linarith) hT, by nlinarith [show 0 < ((n : ℝ) + 2)⁻¹ by positivity]⟩
  have hlim_within : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * T) atTop (𝓝[Icc 0 T] T) :=
    tendsto_nhdsWithin_iff.2
      ⟨hlim_seq, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmem_Ioo n)⟩
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  exact tendsto_nhds_unique ((hc₁ T hT_mem).tendsto.comp hlim_within)
    (((hc₂ T hT_mem).tendsto.comp hlim_within).congr fun n ↦ (heq _ (hmem_Ioo n)).symm)

private lemma le_of_powerDegenerateOp_eq_on_Ici_aux {a α T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0)
    (hinit : ∀ ⦃y⦄, 0 ≤ y → u₁ 0 y ≤ u₂ 0 y)
    (hbdry : ∀ ⦃τ⦄, τ ∈ Icc 0 T → u₁ τ 0 ≤ u₂ τ 0)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T)
    {τ₀ y₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 T) (hy₀ : 0 ≤ y₀) :
    u₁ τ₀ y₀ ≤ u₂ τ₀ y₀ := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hden_pos : 0 < y₀ + τ₀ + 1 := by linarith [hτ₀.1, hy₀]
  set ε := η / (y₀ + τ₀ + 1)
  have hε : 0 < ε := div_pos hη hden_pos
  obtain ⟨R₁, _, hgr₁⟩ := hu₁_growth (ε / 2) (half_pos hε)
  obtain ⟨R₂, _, hgr₂⟩ := hu₂_growth (ε / 2) (half_pos hε)
  set R := max (y₀ + 1) (max R₁ R₂)
  have hR_pos : 0 < R := (by linarith : 0 < y₀ + 1).trans_le (le_max_left _ _)
  have hy₀_R : y₀ ≤ R := (by linarith : y₀ ≤ y₀ + 1).trans (le_max_left _ _)
  have hR₁_le : R₁ ≤ R := (le_max_left R₁ R₂).trans (le_max_right (y₀ + 1) _)
  have hR₂_le : R₂ ≤ R := (le_max_right R₁ R₂).trans (le_max_right (y₀ + 1) _)
  let φlin : ℝ → ℝ → ℝ := fun τ y ↦ ε * (y + τ)
  let w : ℝ → ℝ → ℝ := (u₁ - u₂) - φlin
  have hK_sub : Icc 0 τ₀ ×ˢ Icc 0 R ⊆ Icc 0 T ×ˢ Ici 0 := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hτ₀.2.le⟩, hp.2.1⟩
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 τ₀ ×ˢ Icc 0 R) :=
    ((hu₁_cont.mono hK_sub).sub (hu₂_cont.mono hK_sub)).sub
      (continuous_const.mul (continuous_snd.add continuous_fst)).continuousOn
  have hw_le := max_principle_rect ha le_rfl hτ₀.1 hR_pos hw_cont
    (fun y hy ↦ by
      have h1 := hinit hy.1
      have h2 : 0 ≤ ε * (y + 0) := mul_nonneg hε.le (by linarith [hy.1])
      linarith [show w 0 y = (u₁ 0 y - u₂ 0 y) - ε * (y + 0) from rfl])
    (fun τ hτ ↦ by
      have h1 := hbdry ⟨hτ.1, hτ.2.trans hτ₀.2.le⟩
      have h2 : 0 ≤ ε * (0 + τ) := mul_nonneg hε.le (by linarith [hτ.1])
      linarith [show w τ 0 = (u₁ τ 0 - u₂ τ 0) - ε * (0 + τ) from rfl])
    (fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hτ₀.2.le⟩
      have h1 := hgr₁ hτT hR₁_le
      have h2 := hgr₂ hτT hR₂_le
      have h3 : 0 ≤ ε * τ := mul_nonneg hε.le hτ.1
      linarith [le_abs_self (u₁ τ R), neg_le_abs (u₂ τ R),
        show w τ R = (u₁ τ R - u₂ τ R) - ε * (R + τ) from rfl])
    (fun τ hτ y hy ↦
      ((hu₁_c2 ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy.1).sub
        (hu₂_c2 ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy.1)).sub
        (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)))
    (fun τ hτ y hy ↦
      ((hu₁_diff ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy.1).sub
        (hu₂_diff ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy.1)).sub
        ((differentiableAt_const ε).mul ((differentiableAt_const y).add differentiableAt_id)))
    (fun τ hτ y hy ↦ by
      have hτ' : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩
      have hφ_c2 : ContDiffAt ℝ 2 (φlin τ) y :=
        contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)
      have hφ_diff : DifferentiableAt ℝ (fun s ↦ φlin s y) τ :=
        (differentiableAt_const ε).mul ((differentiableAt_const y).add differentiableAt_id)
      have hφ_op : powerDegenerateOp a α φlin τ y = ε := by
        have ht : deriv (fun s ↦ φlin s y) τ = ε := by
          have hd : HasDerivAt (fun s ↦ ε * (y + s)) (ε * (0 + 1)) τ :=
            ((hasDerivAt_const τ y).add (hasDerivAt_id' τ)).const_mul ε
          simpa only [zero_add, mul_one] using hd.deriv
        have hy1 : deriv (φlin τ) = fun _ ↦ ε := funext fun z ↦ by
          have hd : HasDerivAt (fun x ↦ ε * (x + τ)) (ε * (1 + 0)) z :=
            ((hasDerivAt_id' z).add (hasDerivAt_const z τ)).const_mul ε
          simpa only [add_zero, mul_one] using hd.deriv
        rw [powerDegenerateOp, ht, hy1, deriv_const, mul_zero, sub_zero]
      rw [powerDegenerateOp_sub ((hu₁_c2 hτ' hy.1).sub (hu₂_c2 hτ' hy.1)) hφ_c2
        ((hu₁_diff hτ' hy.1).sub (hu₂_diff hτ' hy.1)) hφ_diff,
        powerDegenerateOp_sub (hu₁_c2 hτ' hy.1) (hu₂_c2 hτ' hy.1)
          (hu₁_diff hτ' hy.1) (hu₂_diff hτ' hy.1),
        hu₁_pde hτ' hy.1, hu₂_pde hτ' hy.1, hφ_op]
      linarith)
  have hw0 := hw_le τ₀ ⟨hτ₀.1.le, le_rfl⟩ y₀ ⟨hy₀, hy₀_R⟩
  have hε_bound : ε * (y₀ + τ₀) ≤ η := by
    calc ε * (y₀ + τ₀) ≤ ε * (y₀ + τ₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = η := div_mul_cancel₀ η hden_pos.ne'
  linarith [show w τ₀ y₀ = (u₁ τ₀ y₀ - u₂ τ₀ y₀) - ε * (y₀ + τ₀) from rfl]

/-- **Ekström–Tysk Uniqueness on `[0, T] × [0, ∞)`**: any two solutions of
`powerDegenerateOp a α u = 0` on `(0, T) × (0, ∞)` (`0 < a`) that are continuous on
`[0, T] × [0, ∞)`, agree at `τ = 0` and on the spatial boundary `y = 0`, and have uniform sublinear
spatial growth on `[0, T]` coincide throughout `[0, T] × [0, ∞)`. -/
theorem eq_of_powerDegenerateOp_eq_on_Ici {a α T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0)
    (hinit : ∀ ⦃y⦄, 0 ≤ y → u₁ 0 y = u₂ 0 y)
    (hbdry : ∀ ⦃τ⦄, τ ∈ Icc 0 T → u₁ τ 0 = u₂ τ 0)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u₁ τ y = u₂ τ y := by
  have hIoo : ∀ τ ∈ Ioo 0 T, ∀ y, 0 ≤ y → u₁ τ y = u₂ τ y := fun τ hτ y hy ↦
    le_antisymm
      (le_of_powerDegenerateOp_eq_on_Ici_aux ha hu₁_cont hu₂_cont hu₁_c2 hu₂_c2 hu₁_diff hu₂_diff
        hu₁_pde hu₂_pde (fun _ hz ↦ (hinit hz).le) (fun _ hs ↦ (hbdry hs).le)
        hu₁_growth hu₂_growth hτ hy)
      (le_of_powerDegenerateOp_eq_on_Ici_aux ha hu₂_cont hu₁_cont hu₂_c2 hu₁_c2 hu₂_diff hu₁_diff
        hu₂_pde hu₁_pde (fun _ hz ↦ (hinit hz).symm.le) (fun _ hs ↦ (hbdry hs).symm.le)
        hu₂_growth hu₁_growth hτ hy)
  intro τ hτ y hy
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · exact hinit hy
  · rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
    · exact extend_eq_to_top_of_continuousOn hy hτ_pos hu₁_cont hu₂_cont fun s hs ↦ hIoo s hs y hy
    · exact hIoo τ ⟨hτ_pos, hτ_lt⟩ y hy

/-- When `0 < α`, the diffusion coefficient `y^{2α}` vanishes at `y = 0`, so any function
continuous on `[0, T] × [0, ∞)` and satisfying `powerDegenerateOp a α u τ 0 = 0` on `(0, T)` is
constant in time along `y = 0`. -/
theorem eq_at_zero_of_powerDegenerateOp_zero {a α T : ℝ} {u : ℝ → ℝ → ℝ}
    (hα : 0 < α)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Ici 0))
    (hu_diff₀ : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → DifferentiableAt ℝ (fun s ↦ u s 0) τ)
    (hu_pde₀ : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → powerDegenerateOp a α u τ 0 = 0) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → u τ 0 = u 0 0 := by
  have h0_pow : (0 : ℝ) ^ (2 * α) = 0 := Real.zero_rpow (by positivity)
  have hderiv_zero : ∀ s ∈ Ioo 0 T, deriv (fun r ↦ u r 0) s = 0 := fun s hs ↦ by
    have h := hu_pde₀ hs
    rw [powerDegenerateOp, h0_pow, mul_zero, zero_mul, sub_zero] at h
    exact h
  have hc : ContinuousOn (fun s ↦ u s 0) (Icc 0 T) :=
    hu_cont.comp (Continuous.prodMk_left (0 : ℝ)).continuousOn fun s hs ↦ ⟨hs, le_rfl⟩
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · rfl
  · obtain ⟨c, hc_mem, hslope⟩ := exists_deriv_eq_slope (fun s ↦ u s 0) hτ_pos
      (hc.mono fun s hs ↦ ⟨hs.1, hs.2.trans hτ.2⟩)
      (fun s hs ↦ (hu_diff₀ ⟨hs.1, hs.2.trans_le hτ.2⟩).differentiableWithinAt)
    rw [hderiv_zero c ⟨hc_mem.1, hc_mem.2.trans_le hτ.2⟩, sub_zero, eq_comm, div_eq_zero_iff]
      at hslope
    exact hslope.elim sub_eq_zero.mp fun hne ↦ absurd hne hτ_pos.ne'

/-- **Ekström–Tysk Uniqueness on `[0, T] × [0, ∞)` with Intrinsic Degenerate Boundary (`0 < α`)**:
when `0 < α` and the PDE `powerDegenerateOp a α uᵢ τ 0 = 0` holds up to `y = 0` on `(0, T)`,
boundary equality at `y = 0` follows automatically from initial equality `u₁ 0 y = u₂ 0 y`. -/
theorem eq_of_powerDegenerateOp_eq_on_Ici_of_pos {a α T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hα : 0 < α)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ici 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ici 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0)
    (hu₁_diff₀ : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → DifferentiableAt ℝ (fun s ↦ u₁ s 0) τ)
    (hu₂_diff₀ : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → DifferentiableAt ℝ (fun s ↦ u₂ s 0) τ)
    (hu₁_pde₀ : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → powerDegenerateOp a α u₁ τ 0 = 0)
    (hu₂_pde₀ : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → powerDegenerateOp a α u₂ τ 0 = 0)
    (hinit : ∀ ⦃y⦄, 0 ≤ y → u₁ 0 y = u₂ 0 y)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 ≤ y → u₁ τ y = u₂ τ y := by
  refine eq_of_powerDegenerateOp_eq_on_Ici ha hu₁_cont hu₂_cont hu₁_c2 hu₂_c2 hu₁_diff hu₂_diff
    hu₁_pde hu₂_pde hinit (fun τ hτ ↦ ?_) hu₁_growth hu₂_growth
  rw [eq_at_zero_of_powerDegenerateOp_zero hα hu₁_cont hu₁_diff₀ hu₁_pde₀ hτ,
    eq_at_zero_of_powerDegenerateOp_zero hα hu₂_cont hu₂_diff₀ hu₂_pde₀ hτ, hinit le_rfl]

private lemma open_barrier_rpow_le {α y : ℝ} (hα : 1 ≤ α) (hy : 0 < y) :
    y ^ (-2 : ℝ) ≤ y + y ^ (-(2 * α)) := by
  rcases le_or_gt y 1 with hy1 | hy1
  · linarith [Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith : -(2 * α) ≤ -2)]
  · linarith [Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by norm_num : (-2 : ℝ) ≤ 0),
      Real.rpow_pos_of_pos hy (-(2 * α))]

private lemma open_barrier_op_pos {a α ε τ y : ℝ}
    (ha : 0 < a) (hα : 1 ≤ α) (hε : 0 < ε) (hy : 0 < y) :
    0 < powerDegenerateOp a α
      (fun s z ↦ ε * Real.exp ((2 * α * (2 * α + 1) * a + 1) * s) * (z + z ^ (-(2 * α)))) τ y := by
  set K := 2 * α * (2 * α + 1) * a + 1
  set E := ε * Real.exp (K * τ)
  have _hE_pos : 0 < E := by positivity
  have ht_deriv : deriv (fun s ↦ ε * Real.exp (K * s) * (y + y ^ (-(2 * α)))) τ =
      K * E * (y + y ^ (-(2 * α))) := by
    have h1 : HasDerivAt (fun s ↦ K * s) K τ := by simpa using (hasDerivAt_id' τ).const_mul K
    rw [((h1.exp.const_mul ε).mul_const (y + y ^ (-(2 * α)))).deriv]
    ring
  have hy_d1_ev : deriv (fun z ↦ E * (z + z ^ (-(2 * α)))) =ᶠ[𝓝 y]
      fun z ↦ E * (1 + -(2 * α) * z ^ (-(2 * α) - 1)) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact (((hasDerivAt_id' z).add
      (Real.hasDerivAt_rpow_const (p := -(2 * α)) (Or.inl hz.ne'))).const_mul E).deriv
  have hy_d2 : deriv (deriv (fun z ↦ E * (z + z ^ (-(2 * α))))) y =
      E * (2 * α * (2 * α + 1) * y ^ (-(2 * α) - 2)) := by
    rw [hy_d1_ev.deriv_eq]
    have hd2 := (hasDerivAt_const y (1 : ℝ)).add
      ((Real.hasDerivAt_rpow_const (p := -(2 * α) - 1) (Or.inl hy.ne')).const_mul (-(2 * α)))
    have hd2' : deriv (fun z ↦ E * (1 + -(2 * α) * z ^ (-(2 * α) - 1))) y =
        E * (0 + -(2 * α) * ((-(2 * α) - 1) * y ^ (-(2 * α) - 1 - 1))) :=
      (hd2.const_mul E).deriv
    rw [hd2', show -(2 * α) - 1 - 1 = -(2 * α) - 2 from by ring]
    ring
  rw [powerDegenerateOp, ht_deriv, hy_d2]
  have hy_pow : y ^ (2 * α) * y ^ (-(2 * α) - 2) = y ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hterm : a * y ^ (2 * α) * (E * (2 * α * (2 * α + 1) * y ^ (-(2 * α) - 2))) =
      2 * α * (2 * α + 1) * a * E * y ^ (-2 : ℝ) := by
    rw [show a * y ^ (2 * α) * (E * (2 * α * (2 * α + 1) * y ^ (-(2 * α) - 2))) =
      2 * α * (2 * α + 1) * a * E * (y ^ (2 * α) * y ^ (-(2 * α) - 2)) from by ring, hy_pow]
  rw [hterm]
  have hcoeff_nonneg : 0 ≤ 2 * α * (2 * α + 1) * a * E := by
    have _hα0 : 0 ≤ α := by linarith
    positivity
  have hle := mul_le_mul_of_nonneg_left (open_barrier_rpow_le hα hy) hcoeff_nonneg
  have hsum_pos : 0 < E * (y + y ^ (-(2 * α))) := by
    have _hyr := Real.rpow_pos_of_pos hy (-(2 * α)); positivity
  have _hK_id : K * E * (y + y ^ (-(2 * α))) - 2 * α * (2 * α + 1) * a * E * (y + y ^ (-(2 * α))) =
      E * (y + y ^ (-(2 * α))) := by
    change (2 * α * (2 * α + 1) * a + 1) * E * (y + y ^ (-(2 * α))) - _ = _; ring
  linarith

private lemma le_of_powerDegenerateOp_eq_on_Ioi_aux {a α T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hα : 1 ≤ α)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ioi 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ioi 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0)
    (hinit : ∀ ⦃y⦄, 0 < y → u₁ 0 y ≤ u₂ 0 y)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T)
    (hu₁_orig : ∀ ε > 0, ∃ δ ∈ Ioo 0 1,
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₁ τ y| ≤ ε * y ^ (-(2 * α)))
    (hu₂_orig : ∀ ε > 0, ∃ δ ∈ Ioo 0 1,
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₂ τ y| ≤ ε * y ^ (-(2 * α)))
    {τ₀ y₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 T) (hy₀ : 0 < y₀) :
    u₁ τ₀ y₀ ≤ u₂ τ₀ y₀ := by
  set K := 2 * α * (2 * α + 1) * a + 1
  have hK_pos : 0 < K := by
    have _hα0 : 0 ≤ α := by linarith
    positivity
  set B₀ := Real.exp (K * τ₀) * (y₀ + y₀ ^ (-(2 * α)))
  have hB₀_pos : 0 < B₀ := by
    have _hyr := Real.rpow_pos_of_pos hy₀ (-(2 * α))
    positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε := η / B₀
  have hε : 0 < ε := div_pos hη hB₀_pos
  obtain ⟨R₁, _, hgr₁⟩ := hu₁_growth (ε / 2) (half_pos hε)
  obtain ⟨R₂, _, hgr₂⟩ := hu₂_growth (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hor₁⟩ := hu₁_orig (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hor₂⟩ := hu₂_orig (ε / 2) (half_pos hε)
  set R := max (y₀ + 1) (max R₁ R₂)
  set δ := min (y₀ / 2) (min δ₁ δ₂) / 2
  have hm_pos : 0 < min (y₀ / 2) (min δ₁ δ₂) := lt_min (half_pos hy₀) (lt_min hδ₁.1 hδ₂.1)
  have hδ_pos : 0 < δ := half_pos hm_pos
  have hδ_lt_y₀ : δ < y₀ :=
    ((half_lt_self hm_pos).trans_le (min_le_left _ _)).trans (half_lt_self hy₀)
  have hy₀_lt_R : y₀ < R := (by linarith : y₀ < y₀ + 1).trans_le (le_max_left _ _)
  have hR₁_le : R₁ ≤ R := (le_max_left R₁ R₂).trans (le_max_right (y₀ + 1) _)
  have hR₂_le : R₂ ≤ R := (le_max_right R₁ R₂).trans (le_max_right (y₀ + 1) _)
  let W : ℝ → ℝ → ℝ := fun τ y ↦ ε * Real.exp (K * τ) * (y + y ^ (-(2 * α)))
  let w : ℝ → ℝ → ℝ := (u₁ - u₂) - W
  have hQ_sub : Icc 0 τ₀ ×ˢ Icc δ R ⊆ Icc 0 T ×ˢ Ioi 0 := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hτ₀.2.le⟩, hδ_pos.trans_le hp.2.1⟩
  have hW_cont : ContinuousOn (Function.uncurry W) (Icc 0 τ₀ ×ˢ Icc δ R) := fun p hp ↦ by
    have hp2 : p.2 ≠ 0 := (hδ_pos.trans_le hp.2.1).ne'
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ ε * Real.exp (K * q.1)) p :=
      (continuousAt_const (y := ε)).mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_const (y := K)).mul continuousAt_fst))
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 + q.2 ^ (-(2 * α))) p :=
      continuousAt_snd.add (continuousAt_snd.rpow_const (Or.inl hp2))
    exact (hc1.mul hc2).continuousWithinAt
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 τ₀ ×ˢ Icc δ R) :=
    ((hu₁_cont.mono hQ_sub).sub (hu₂_cont.mono hQ_sub)).sub hW_cont
  have hw_le := max_principle_rect ha hδ_pos.le hτ₀.1 (hδ_lt_y₀.trans hy₀_lt_R) hw_cont
    (fun y hy ↦ by
      have hym_pos : 0 < y := hδ_pos.trans_le hy.1
      have hW0 : 0 ≤ W 0 y := by
        have _hyr := Real.rpow_pos_of_pos hym_pos (-(2 * α)); dsimp only [W]; positivity
      linarith [hinit hym_pos, show w 0 y = (u₁ 0 y - u₂ 0 y) - W 0 y from rfl])
    (fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hτ₀.2.le⟩
      have hδ₁' : δ < δ₁ :=
        (half_lt_self hm_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hδ₂' : δ < δ₂ :=
        (half_lt_self hm_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h1 := hor₁ hτT ⟨hδ_pos, hδ₁'⟩
      have h2 := hor₂ hτT ⟨hδ_pos, hδ₂'⟩
      have hexp : 1 ≤ Real.exp (K * τ) := Real.one_le_exp (mul_nonneg hK_pos.le hτ.1)
      have _hδr : 0 < δ ^ (-(2 * α)) := Real.rpow_pos_of_pos hδ_pos _
      have hWδ : ε * δ ^ (-(2 * α)) ≤ W τ δ := by
        calc ε * δ ^ (-(2 * α)) ≤ ε * 1 * (δ + δ ^ (-(2 * α))) := by nlinarith
          _ ≤ ε * Real.exp (K * τ) * (δ + δ ^ (-(2 * α))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hε.le) (by positivity)
      linarith [le_abs_self (u₁ τ δ), neg_le_abs (u₂ τ δ),
        show w τ δ = (u₁ τ δ - u₂ τ δ) - W τ δ from rfl])
    (fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hτ₀.2.le⟩
      have h1 := hgr₁ hτT hR₁_le
      have h2 := hgr₂ hτT hR₂_le
      have hexp : 1 ≤ Real.exp (K * τ) := Real.one_le_exp (mul_nonneg hK_pos.le hτ.1)
      have hR_pos : 0 < R := hy₀.trans hy₀_lt_R
      have hRr : 0 < R ^ (-(2 * α)) := Real.rpow_pos_of_pos hR_pos _
      have hWR : ε * R ≤ W τ R := by
        calc ε * R ≤ ε * 1 * (R + R ^ (-(2 * α))) := by nlinarith
          _ ≤ ε * Real.exp (K * τ) * (R + R ^ (-(2 * α))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hε.le) (by positivity)
      linarith [le_abs_self (u₁ τ R), neg_le_abs (u₂ τ R),
        show w τ R = (u₁ τ R - u₂ τ R) - W τ R from rfl])
    (fun τ hτ y hy ↦ by
      have hy_pos : 0 < y := hδ_pos.trans hy.1
      exact ((hu₁_c2 ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy_pos).sub
        (hu₂_c2 ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy_pos)).sub
        (contDiffAt_const.mul
          (contDiffAt_id.add (ContDiffAt.rpow_const_of_ne contDiffAt_id hy_pos.ne'))))
    (fun τ hτ y hy ↦ by
      have hy_pos : 0 < y := hδ_pos.trans hy.1
      exact ((hu₁_diff ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy_pos).sub
        (hu₂_diff ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩ hy_pos)).sub
        (((differentiableAt_const K |>.mul differentiableAt_id).exp.const_mul ε).mul_const _))
    (fun τ hτ y hy ↦ by
      have hτ' : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_lt hτ₀.2⟩
      have hy_pos : 0 < y := hδ_pos.trans hy.1
      have hW_c2 : ContDiffAt ℝ 2 (W τ) y :=
        contDiffAt_const.mul
          (contDiffAt_id.add (ContDiffAt.rpow_const_of_ne contDiffAt_id hy_pos.ne'))
      have hW_diff : DifferentiableAt ℝ (fun s ↦ W s y) τ :=
        ((differentiableAt_const K |>.mul differentiableAt_id).exp.const_mul ε).mul_const _
      have hop : 0 < powerDegenerateOp a α W τ y := open_barrier_op_pos ha hα hε hy_pos
      rw [powerDegenerateOp_sub ((hu₁_c2 hτ' hy_pos).sub (hu₂_c2 hτ' hy_pos)) hW_c2
        ((hu₁_diff hτ' hy_pos).sub (hu₂_diff hτ' hy_pos)) hW_diff,
        powerDegenerateOp_sub (hu₁_c2 hτ' hy_pos) (hu₂_c2 hτ' hy_pos)
          (hu₁_diff hτ' hy_pos) (hu₂_diff hτ' hy_pos),
        hu₁_pde hτ' hy_pos, hu₂_pde hτ' hy_pos]
      linarith)
  have hw0 := hw_le τ₀ ⟨hτ₀.1.le, le_rfl⟩ y₀ ⟨hδ_lt_y₀.le, hy₀_lt_R.le⟩
  have hW₀ : W τ₀ y₀ = η := by
    dsimp only [W]
    rw [mul_assoc]
    exact div_mul_cancel₀ η hB₀_pos.ne'
  linarith [show w τ₀ y₀ = (u₁ τ₀ y₀ - u₂ τ₀ y₀) - W τ₀ y₀ from rfl]

/-- **Ekström–Tysk Uniqueness on `[0, T] × (0, ∞)` for Inaccessible Origin (`1 ≤ α`)**:
when `0 < a` and `1 ≤ α`, any two solutions of `powerDegenerateOp a α u = 0` on `(0, T) × (0, ∞)`
that are continuous on `[0, T] × (0, ∞)`, agree at `τ = 0`, have uniform sublinear growth as
`y → +∞`, and satisfy `uᵢ(τ, y) = o(y^{-2α})` uniformly on `[0, T]` as `y → 0⁺` coincide throughout
`[0, T] × (0, ∞)` without requiring a boundary condition at `y = 0`. -/
theorem eq_of_powerDegenerateOp_eq_on_Ioi {a α T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hα : 1 ≤ α)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ioi 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ioi 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0)
    (hinit : ∀ ⦃y⦄, 0 < y → u₁ 0 y = u₂ 0 y)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T)
    (hu₁_orig : ∀ ε > 0, ∃ δ ∈ Ioo 0 1,
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₁ τ y| ≤ ε * y ^ (-(2 * α)))
    (hu₂_orig : ∀ ε > 0, ∃ δ ∈ Ioo 0 1,
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u₂ τ y| ≤ ε * y ^ (-(2 * α))) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 < y → u₁ τ y = u₂ τ y := by
  have hIoo : ∀ τ ∈ Ioo 0 T, ∀ y, 0 < y → u₁ τ y = u₂ τ y := fun τ hτ y hy ↦
    le_antisymm
      (le_of_powerDegenerateOp_eq_on_Ioi_aux ha hα hu₁_cont hu₂_cont hu₁_c2 hu₂_c2 hu₁_diff
        hu₂_diff hu₁_pde hu₂_pde (fun _ hz ↦ (hinit hz).le) hu₁_growth hu₂_growth
        hu₁_orig hu₂_orig hτ hy)
      (le_of_powerDegenerateOp_eq_on_Ioi_aux ha hα hu₂_cont hu₁_cont hu₂_c2 hu₁_c2 hu₂_diff
        hu₁_diff hu₂_pde hu₁_pde (fun _ hz ↦ (hinit hz).symm.le) hu₂_growth hu₁_growth
        hu₂_orig hu₁_orig hτ hy)
  intro τ hτ y hy
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · exact hinit hy
  · rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
    · exact extend_eq_to_top_of_continuousOn hy hτ_pos hu₁_cont hu₂_cont fun s hs ↦ hIoo s hs y hy
    · exact hIoo τ ⟨hτ_pos, hτ_lt⟩ y hy

private lemma origin_rpow_control_of_bounded {α T C : ℝ} {u : ℝ → ℝ → ℝ}
    (hα : 0 < α)
    (hbdd : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioc 0 1 → |u τ y| ≤ C) :
    ∀ ε > 0, ∃ δ ∈ Ioo 0 1,
      ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioo 0 δ → |u τ y| ≤ ε * y ^ (-(2 * α)) := by
  intro ε hε
  set M := max C 1
  have hM_pos : 0 < M := lt_max_of_lt_right one_pos
  have h2α_pos : 0 < 2 * α := by positivity
  set δ := min (1 / 2) ((ε / M) ^ (1 / (2 * α)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε hM_pos) _)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, ⟨hδ_pos, hδ_lt_one⟩, fun τ hτ y hy ↦ ?_⟩
  have hy_pow_le : y ^ (2 * α) ≤ ε / M := by
    calc y ^ (2 * α)
        ≤ ((ε / M) ^ (1 / (2 * α))) ^ (2 * α) :=
          Real.rpow_le_rpow hy.1.le (hy.2.le.trans (min_le_right _ _)) h2α_pos.le
      _ = (ε / M) ^ ((1 / (2 * α)) * (2 * α)) :=
          (Real.rpow_mul (div_pos hε hM_pos).le _ _).symm
      _ = ε / M := by rw [one_div_mul_cancel h2α_pos.ne', Real.rpow_one]
  have hy_pow_pos : 0 < y ^ (2 * α) := Real.rpow_pos_of_pos hy.1 _
  have hmul : y ^ (2 * α) * M ≤ ε := (le_div_iff₀ hM_pos).mp hy_pow_le
  have hM_le : M ≤ ε * y ^ (-(2 * α)) := by
    rw [Real.rpow_neg hy.1.le, ← div_eq_mul_inv, le_div_iff₀ hy_pow_pos]
    linarith
  exact (hbdd hτ ⟨hy.1, (hy.2.trans hδ_lt_one).le⟩).trans ((le_max_left C 1).trans hM_le)

/-- **Ekström–Tysk Uniqueness on `[0, T] × (0, ∞)` for Functions Bounded Near Zero (`1 ≤ α`)**:
when `0 < a` and `1 ≤ α`, any two solutions of `powerDegenerateOp a α u = 0` on `(0, T) × (0, ∞)`
that are continuous on `[0, T] × (0, ∞)`, agree at `τ = 0`, have uniform sublinear growth at
`+∞`, and are bounded on `[0, T] × (0, 1]` coincide throughout `[0, T] × (0, ∞)`. -/
theorem eq_of_powerDegenerateOp_eq_on_Ioi_of_bounded_near_zero {a α T C₁ C₂ : ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hα : 1 ≤ α)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ Ioi 0))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ Ioi 0))
    (hu₁_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₁ τ) y)
    (hu₂_c2 : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → ContDiffAt ℝ 2 (u₂ τ) y)
    (hu₁_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₁ s y) τ)
    (hu₂_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → DifferentiableAt ℝ (fun s ↦ u₂ s y) τ)
    (hu₁_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₁ τ y = 0)
    (hu₂_pde : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ ⦃y⦄, 0 < y → powerDegenerateOp a α u₂ τ y = 0)
    (hinit : ∀ ⦃y⦄, 0 < y → u₁ 0 y = u₂ 0 y)
    (hu₁_growth : HasSublinearGrowthOn u₁ T)
    (hu₂_growth : HasSublinearGrowthOn u₂ T)
    (hu₁_bdd : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioc 0 1 → |u₁ τ y| ≤ C₁)
    (hu₂_bdd : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, y ∈ Ioc 0 1 → |u₂ τ y| ≤ C₂) :
    ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃y⦄, 0 < y → u₁ τ y = u₂ τ y :=
  eq_of_powerDegenerateOp_eq_on_Ioi ha hα hu₁_cont hu₂_cont hu₁_c2 hu₂_c2 hu₁_diff hu₂_diff
    hu₁_pde hu₂_pde hinit hu₁_growth hu₂_growth
    (origin_rpow_control_of_bounded (zero_lt_one.trans_le hα) hu₁_bdd)
    (origin_rpow_control_of_bounded (zero_lt_one.trans_le hα) hu₂_bdd)

end SublinearUniqueness

/-! ### Part 4: Cox–Hobson (`α = 2`) Explicit Asset and Bubble Solutions -/

section CoxHobson

/-- Cox–Hobson fundamental asset-price solution for the `α = 2` CEV model (`dY_t = σ Y_t^2 dW_t`):
`y * (1 - 2 * Φ(-1 / (σ * y * √t)))` for `t > 0`, and `y` for `t ≤ 0`, where `Φ` is the standard
Gaussian cumulative distribution function `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
def coxHobsonAsset (σ t y : ℝ) : ℝ :=
  if t ≤ 0 then y
  else y * (1 - 2 *
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(1 / (σ * y * √t))))

/-- Defining formula for `coxHobsonAsset`. -/
theorem coxHobsonAsset_def (σ t y : ℝ) :
    coxHobsonAsset σ t y =
      if t ≤ 0 then y
      else y * (1 - 2 *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(1 / (σ * y * √t)))) := by
  rfl

/-- Cox–Hobson strict local-martingale bubble for the `α = 2` CEV model (`dY_t = σ Y_t^2 dW_t`):
`2 * y * Φ(-1 / (σ * y * √t))` for `t > 0`, and `0` for `t ≤ 0`, where `Φ` is the standard
Gaussian cumulative distribution function `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
def coxHobsonBubble (σ t y : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else 2 * y * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(1 / (σ * y * √t)))

/-- Defining formula for `coxHobsonBubble`. -/
theorem coxHobsonBubble_def (σ t y : ℝ) :
    coxHobsonBubble σ t y =
      if t ≤ 0 then 0
      else 2 * y *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(1 / (σ * y * √t))) := by
  rfl

/-- Evaluation of `coxHobsonAsset` at nonpositive times `t ≤ 0`. -/
@[simp]
theorem coxHobsonAsset_of_nonpos {t : ℝ} (σ y : ℝ) (ht : t ≤ 0) :
    coxHobsonAsset σ t y = y := by
  simp [coxHobsonAsset, ht]

/-- Evaluation of `coxHobsonBubble` at nonpositive times `t ≤ 0`. -/
@[simp]
theorem coxHobsonBubble_of_nonpos {t : ℝ} (σ y : ℝ) (ht : t ≤ 0) :
    coxHobsonBubble σ t y = 0 := by
  simp [coxHobsonBubble, ht]

/-- Initial value `coxHobsonAsset σ 0 y = y` at `t = 0`. -/
theorem coxHobsonAsset_zero_left (σ y : ℝ) :
    coxHobsonAsset σ 0 y = y :=
  coxHobsonAsset_of_nonpos σ y le_rfl

/-- Initial value `coxHobsonBubble σ 0 y = 0` at `t = 0`. -/
theorem coxHobsonBubble_zero_left (σ y : ℝ) :
    coxHobsonBubble σ 0 y = 0 :=
  coxHobsonBubble_of_nonpos σ y le_rfl

/-- Evaluation of `coxHobsonAsset` at positive times `t > 0`. -/
theorem coxHobsonAsset_of_pos {t : ℝ} (σ y : ℝ) (ht : 0 < t) :
    coxHobsonAsset σ t y =
      y * (1 - 2 *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(1 / (σ * y * √t)))) := by
  simp [coxHobsonAsset, not_le.mpr ht]

/-- Evaluation of `coxHobsonBubble` at positive times `t > 0`. -/
theorem coxHobsonBubble_of_pos {t : ℝ} (σ y : ℝ) (ht : 0 < t) :
    coxHobsonBubble σ t y =
      2 * y *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(1 / (σ * y * √t))) := by
  simp [coxHobsonBubble, not_le.mpr ht]

/-- Martingale-asset plus bubble decomposition: `coxHobsonAsset σ t y + coxHobsonBubble σ t y = y`
for all `σ`, `t`, and `y`. -/
@[simp]
theorem coxHobsonAsset_add_coxHobsonBubble (σ t y : ℝ) :
    coxHobsonAsset σ t y + coxHobsonBubble σ t y = y := by
  by_cases ht : t ≤ 0
  · simp [coxHobsonAsset, coxHobsonBubble, ht]
  · simp only [coxHobsonAsset, coxHobsonBubble, ht, ↓reduceIte]; ring

/-- The Cox–Hobson bubble is strictly positive for all `t > 0` and `y > 0`. -/
theorem coxHobsonBubble_pos {t y : ℝ} (σ : ℝ) (ht : 0 < t) (hy : 0 < y) :
    0 < coxHobsonBubble σ t y := by
  rw [coxHobsonBubble_of_pos σ y ht]
  have hcdf : 0 < cdf (gaussianReal 0 1) (-(1 / (σ * y * √t))) :=
    cdf_gaussianReal_pos 0 one_ne_zero _
  positivity

/-- The Cox–Hobson fundamental asset value is strictly positive for `0 < σ`, `0 < t`, `0 < y`. -/
theorem coxHobsonAsset_pos {σ t y : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    0 < coxHobsonAsset σ t y := by
  rw [coxHobsonAsset_of_pos σ y ht]
  have harg_neg : -(1 / (σ * y * √t)) < 0 := neg_neg_of_pos (one_div_pos.mpr (by positivity))
  have hcdf_lt : cdf (gaussianReal 0 1) (-(1 / (σ * y * √t))) < 1 / 2 := by
    calc cdf (gaussianReal 0 1) (-(1 / (σ * y * √t)))
        < cdf (gaussianReal 0 1) 0 := strictMono_cdf_gaussianReal 0 one_ne_zero harg_neg
      _ = 1 / 2 := cdf_gaussianReal_self 0 one_ne_zero
  exact mul_pos hy (by linarith)

/-- For `0 < σ`, `0 < t`, and `0 < y`, the Cox–Hobson bubble is strictly bounded above by `y`. -/
theorem coxHobsonBubble_lt_self {σ t y : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    coxHobsonBubble σ t y < y := by
  linarith [coxHobsonAsset_add_coxHobsonBubble σ t y, coxHobsonAsset_pos hσ ht hy]

private lemma contDiff_cdf_gaussianReal_zero_one :
    ContDiff ℝ 2 (cdf (gaussianReal 0 1)) := by
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 :=
    funext fun z ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).deriv
  rw [hderiv, funext gaussianPDFReal_zero_one]
  fun_prop

private lemma continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal 0 1)) :=
  contDiff_cdf_gaussianReal_zero_one.continuous

private lemma tendsto_cdf_gaussianReal_zero_one_atBot :
    Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) := by
  have hdiv : Tendsto (fun z : ℝ ↦ z / √2) atBot atBot :=
    Tendsto.atBot_div_const (Real.sqrt_pos.2 zero_lt_two) tendsto_id
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (TauCeti.Real.tendsto_erf_atBot.comp hdiv)).div_const 2
  have herf : Tendsto (fun z : ℝ ↦ (1 + TauCeti.Real.erf (z / √2)) / 2) atBot (𝓝 0) := by
    simpa using h
  exact herf.congr fun z ↦ (cdf_gaussianReal_zero_one z).symm

/-- Spatial `C^2` regularity of `coxHobsonBubble σ t` at `y > 0` for `0 < σ` and `0 < t`. -/
theorem contDiffAt_coxHobsonBubble {σ t y : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    ContDiffAt ℝ 2 (coxHobsonBubble σ t) y := by
  have heq : coxHobsonBubble σ t =
      fun z ↦ 2 * z * cdf (gaussianReal 0 1) (-(1 / (σ * z * √t))) :=
    funext fun z ↦ coxHobsonBubble_of_pos σ z ht
  rw [heq]
  have hden_ne : σ * y * √t ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ.ne' hy.ne') (Real.sqrt_pos.2 ht).ne'
  have hden : ContDiffAt ℝ 2 (fun z : ℝ ↦ σ * z * √t) y :=
    (contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const
  have harg : ContDiffAt ℝ 2 (fun z : ℝ ↦ -(1 / (σ * z * √t))) y :=
    ((contDiffAt_const (c := (1 : ℝ))).div hden hden_ne).neg
  exact (contDiffAt_const.mul contDiffAt_id).mul
    (contDiff_cdf_gaussianReal_zero_one.contDiffAt.comp y harg)

/-- Spatial `C^2` regularity of `coxHobsonAsset σ t` at `y > 0` for `0 < σ` and `0 < t`. -/
theorem contDiffAt_coxHobsonAsset {σ t y : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    ContDiffAt ℝ 2 (coxHobsonAsset σ t) y := by
  have heq : coxHobsonAsset σ t = fun z ↦ z - coxHobsonBubble σ t z :=
    funext fun z ↦ by linarith [coxHobsonAsset_add_coxHobsonBubble σ t z]
  rw [heq]
  exact contDiffAt_id.sub (contDiffAt_coxHobsonBubble hσ ht hy)

private lemma hasDerivAt_coxHobsonBubble_time {σ t y : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (fun s ↦ coxHobsonBubble σ s y)
      (gaussianPDFReal 0 1 (-(1 / (σ * y * √t))) / (σ * t * √t)) t := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hy_ne : y ≠ 0 := hy.ne'
  have hrt_ne : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hden_ne : σ * y * √t ≠ 0 := mul_ne_zero (mul_ne_zero hσ_ne hy_ne) hrt_ne
  have hev : (fun s ↦ coxHobsonBubble σ s y) =ᶠ[𝓝 t]
      fun s ↦ 2 * y * cdf (gaussianReal 0 1) (-(σ * y * √s)⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [coxHobsonBubble_of_pos σ y hs, one_div]
  have hd_den : HasDerivAt (fun s ↦ σ * y * √s) (σ * y * (1 / (2 * √t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul (σ * y)
  have hd_arg : HasDerivAt (fun s ↦ -(σ * y * √s)⁻¹)
      (-(-(σ * y * (1 / (2 * √t))) / (σ * y * √t) ^ 2)) t :=
    (hd_den.inv hden_ne).neg
  have hd_comp : HasDerivAt (fun s ↦ 2 * y * cdf (gaussianReal 0 1) (-(σ * y * √s)⁻¹))
      (2 * y * (gaussianPDFReal 0 1 (-(σ * y * √t)⁻¹) *
        (-(-(σ * y * (1 / (2 * √t))) / (σ * y * √t) ^ 2)))) t :=
    ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp t hd_arg).const_mul (2 * y)
  refine (hd_comp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [one_div]
  field_simp
  rw [hsq]
  ring

/-- Time differentiability of `coxHobsonBubble σ · y` at `t > 0` for `0 < σ` and `0 < y`. -/
theorem differentiableAt_coxHobsonBubble_time {σ t y : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    DifferentiableAt ℝ (fun s ↦ coxHobsonBubble σ s y) t :=
  (hasDerivAt_coxHobsonBubble_time hσ ht hy).differentiableAt

/-- Time differentiability of `coxHobsonAsset σ · y` at `t > 0` for `0 < σ` and `0 < y`. -/
theorem differentiableAt_coxHobsonAsset_time {σ t y : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    DifferentiableAt ℝ (fun s ↦ coxHobsonAsset σ s y) t := by
  have heq : (fun s ↦ coxHobsonAsset σ s y) = fun s ↦ y - coxHobsonBubble σ s y :=
    funext fun s ↦ by linarith [coxHobsonAsset_add_coxHobsonBubble σ s y]
  rw [heq]
  exact (differentiableAt_const y).sub (differentiableAt_coxHobsonBubble_time hσ ht hy)

/-- The Cox–Hobson bubble solves the `α = 2` CEV parabolic equation
`∂_t u - (σ² / 2) y^4 ∂_{yy} u = 0` classically for all `0 < σ`, `0 < t`, and `0 < y`. -/
theorem powerDegenerateOp_coxHobsonBubble {σ t y : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    powerDegenerateOp (σ ^ 2 / 2) 2 (coxHobsonBubble σ) t y = 0 := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hy_ne : y ≠ 0 := hy.ne'
  have hrt_ne : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  set c := σ * √t
  have hc_ne : c ≠ 0 := mul_ne_zero hσ_ne hrt_ne
  have ht_deriv := (hasDerivAt_coxHobsonBubble_time hσ ht hy).deriv
  let ζ : ℝ → ℝ := fun z ↦ -(c * z)⁻¹
  have hζ_eq : ∀ z, -(1 / (σ * z * √t)) = ζ z := fun z ↦ by simp only [ζ, c, one_div]; ring_nf
  have hζ_deriv : ∀ {z : ℝ}, 0 < z → HasDerivAt ζ (1 / (c * z ^ 2)) z := fun {z} hz ↦ by
    have hz_ne : z ≠ 0 := hz.ne'
    have hcz : c * z ≠ 0 := mul_ne_zero hc_ne hz_ne
    refine ((((hasDerivAt_id' z).const_mul c).inv hcz).neg).congr_deriv ?_
    field_simp
  let G : ℝ → ℝ := fun w ↦ 2 * cdf (gaussianReal 0 1) w - 2 * w * gaussianPDFReal 0 1 w
  have hG_deriv : ∀ w : ℝ, HasDerivAt G (2 * w ^ 2 * gaussianPDFReal 0 1 w) w := fun w ↦ by
    have hcdf := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).const_mul 2
    have hpdf := hasDerivAt_gaussianPDFReal 0 1 w
    simp only [sub_zero, NNReal.coe_one, div_one] at hpdf
    refine (hcdf.sub (((hasDerivAt_id' w).const_mul 2).mul hpdf)).congr_deriv ?_
    ring
  have hd1_ev : deriv (coxHobsonBubble σ t) =ᶠ[𝓝 y] fun z ↦ G (ζ z) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    have hz_ne : z ≠ 0 := hz.ne'
    have hfun : coxHobsonBubble σ t = fun w ↦ 2 * w * cdf (gaussianReal 0 1) (ζ w) :=
      funext fun w ↦ by rw [coxHobsonBubble_of_pos σ w ht, hζ_eq]
    have hd_prod : HasDerivAt (fun w ↦ 2 * w * cdf (gaussianReal 0 1) (ζ w))
        (2 * 1 * cdf (gaussianReal 0 1) (ζ z) +
          2 * z * (gaussianPDFReal 0 1 (ζ z) * (1 / (c * z ^ 2)))) z :=
      ((hasDerivAt_id' z).const_mul 2).mul
        ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (ζ z)).comp z (hζ_deriv hz))
    rw [hfun, hd_prod.deriv]
    simp only [G, ζ]
    field_simp
    ring
  have hd2 : deriv (deriv (coxHobsonBubble σ t)) y =
      2 * (ζ y) ^ 2 * gaussianPDFReal 0 1 (ζ y) * (1 / (c * y ^ 2)) := by
    rw [hd1_ev.deriv_eq]
    exact ((hG_deriv (ζ y)).comp y (hζ_deriv hy)).deriv
  rw [powerDegenerateOp, ht_deriv, hd2, hζ_eq y, show y ^ ((2 : ℝ) * 2) = y ^ 4 from by norm_num]
  have hc3 : c ^ 3 = σ ^ 3 * t * √t := by
    calc c ^ 3 = σ ^ 3 * (√t ^ 2 * √t) := by simp only [c]; ring
      _ = σ ^ 3 * (t * √t) := by rw [Real.sq_sqrt ht.le]
      _ = σ ^ 3 * t * √t := by ring
  simp only [ζ]
  field_simp
  rw [hc3]
  ring

/-- The Cox–Hobson asset function solves the `α = 2` CEV parabolic equation
`∂_t u - (σ² / 2) y^4 ∂_{yy} u = 0` classically for all `0 < σ`, `0 < t`, and `0 < y`. -/
theorem powerDegenerateOp_coxHobsonAsset {σ t y : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hy : 0 < y) :
    powerDegenerateOp (σ ^ 2 / 2) 2 (coxHobsonAsset σ) t y = 0 := by
  let linY : ℝ → ℝ → ℝ := fun _ z ↦ z
  have heq : coxHobsonAsset σ = linY - coxHobsonBubble σ :=
    funext fun s ↦ funext fun z ↦ by
      change coxHobsonAsset σ s z = z - coxHobsonBubble σ s z
      linarith [coxHobsonAsset_add_coxHobsonBubble σ s z]
  have hlin_op : powerDegenerateOp (σ ^ 2 / 2) 2 linY t y = 0 := by
    have hd1 : deriv (linY t) = fun _ ↦ 1 := funext fun _ ↦ deriv_id _
    simp [powerDegenerateOp, linY, hd1]
  rw [heq, powerDegenerateOp_sub contDiffAt_id (contDiffAt_coxHobsonBubble hσ ht hy)
    (differentiableAt_const y) (differentiableAt_coxHobsonBubble_time hσ ht hy),
    hlin_op, powerDegenerateOp_coxHobsonBubble hσ ht hy, sub_zero]

/-- For `0 < σ`, the Cox–Hobson bubble is jointly continuous on `[0, ∞) × (0, ∞)` (vanishing along
the initial slice `t = 0`). -/
theorem continuousOn_coxHobsonBubble {σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn (Function.uncurry (coxHobsonBubble σ)) (Ici 0 ×ˢ Ioi 0) := by
  intro q hq
  rcases q with ⟨t₀, y₀⟩
  have ht₀ : 0 ≤ t₀ := hq.1
  have hy₀ : 0 < y₀ := hq.2
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · rw [ContinuousWithinAt, Function.uncurry_apply_pair, coxHobsonBubble_zero_left]
    let g : ℝ → ℝ := fun t ↦
      if t ≤ 0 then 0
      else 4 * y₀ * cdf (gaussianReal 0 1) (-(1 / (2 * σ * y₀ * √t)))
    have hg_pos : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have hrt : Tendsto (fun t : ℝ ↦ 2 * σ * y₀ * √t) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h0 : Tendsto (fun t : ℝ ↦ √t) (𝓝 0) (𝓝 (√0)) := Real.continuous_sqrt.continuousAt
          rw [Real.sqrt_zero] at h0
          simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul (2 * σ * y₀)
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 0 < t := ht
          have _hrt_p : 0 < √t := Real.sqrt_pos.2 ht'
          change 0 < 2 * σ * y₀ * √t
          positivity
      have hinv : Tendsto (fun t : ℝ ↦ (2 * σ * y₀ * √t)⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp hrt
      have hneg : Tendsto (fun t : ℝ ↦ -(1 / (2 * σ * y₀ * √t))) (𝓝[>] 0) atBot :=
        (tendsto_neg_atTop_atBot.comp hinv).congr fun t ↦ by simp [one_div]
      have hcdf := (tendsto_cdf_gaussianReal_zero_one_atBot.comp hneg).const_mul (4 * y₀)
      rw [mul_zero] at hcdf
      refine hcdf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp [g, not_le.mpr ht']
    have hIci_eq : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hg_Ici : Tendsto g (𝓝[Ici 0] 0) (𝓝 0) := by
      rw [hIci_eq, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
      refine ⟨hg_pos, ?_⟩
      have hg0 : g 0 = 0 := by simp [g]
      intro s hs
      rw [← hg0] at hs
      exact tendsto_pure_nhds g 0 hs
    have hf_fst : Tendsto (fun p : ℝ × ℝ ↦ g p.1) (𝓝[Ici 0 ×ˢ Ioi 0] ((0 : ℝ), y₀)) (𝓝 0) := by
      refine hg_Ici.comp (tendsto_nhdsWithin_iff.2
        ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with p hp using hp.1
    have h_y_nbhd : univ ×ˢ Ioo (y₀ / 2) (2 * y₀) ∈ 𝓝 ((0 : ℝ), y₀) :=
      prod_mem_nhds univ_mem (Ioo_mem_nhds (half_lt_self hy₀) (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf_fst ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ⟨t, y⟩ hp
      by_cases ht : t ≤ 0
      · simp [Function.uncurry, ht]
      · exact (coxHobsonBubble_pos σ (not_le.mp ht) hp.2).le
    · filter_upwards [self_mem_nhdsWithin, h_y_nbhd |> nhdsWithin_le_nhds] with ⟨t, y⟩ hp hpy
      by_cases ht : t ≤ 0
      · simp [Function.uncurry, g, ht]
      · have htp : 0 < t := not_le.mp ht
        have hyp : 0 < y := hp.2
        have hy2 : y < 2 * y₀ := hpy.2.2
        have hrt_p : 0 < √t := Real.sqrt_pos.2 htp
        have harg_le : -(1 / (σ * y * √t)) ≤ -(1 / (2 * σ * y₀ * √t)) := by
          refine neg_le_neg (one_div_le_one_div_of_le (by positivity) ?_)
          nlinarith [mul_pos hσ hrt_p]
        have hcdf_le : cdf (gaussianReal 0 1) (-(1 / (σ * y * √t))) ≤
            cdf (gaussianReal 0 1) (-(1 / (2 * σ * y₀ * √t))) :=
          (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone harg_le
        have hcdf_nonneg : 0 ≤ cdf (gaussianReal 0 1) (-(1 / (2 * σ * y₀ * √t))) :=
          (cdf_gaussianReal_pos 0 one_ne_zero _).le
        simp only [Function.uncurry_apply_pair, coxHobsonBubble_of_pos σ y htp, g, ht, ↓reduceIte]
        calc 2 * y * cdf (gaussianReal 0 1) (-(1 / (σ * y * √t)))
            ≤ 2 * y * cdf (gaussianReal 0 1) (-(1 / (2 * σ * y₀ * √t))) :=
              mul_le_mul_of_nonneg_left hcdf_le (by positivity)
          _ ≤ 4 * y₀ * cdf (gaussianReal 0 1) (-(1 / (2 * σ * y₀ * √t))) := by nlinarith
  · have hopen : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (t₀, y₀) :=
      prod_mem_nhds (Ioi_mem_nhds ht₀_pos) (Ioi_mem_nhds hy₀)
    have hden_ne : σ * y₀ * √t₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hσ.ne' hy₀.ne') (Real.sqrt_pos.2 ht₀_pos).ne'
    let F : ℝ × ℝ → ℝ := fun p ↦
      2 * p.2 * cdf (gaussianReal 0 1) (-(1 / (σ * p.2 * √p.1)))
    have hden_cont : ContinuousAt (fun p : ℝ × ℝ ↦ σ * p.2 * √p.1) (t₀, y₀) :=
      (continuousAt_const.mul continuousAt_snd).mul
        (Real.continuous_sqrt.continuousAt.comp continuousAt_fst)
    have hF_cont : ContinuousAt F (t₀, y₀) :=
      (continuousAt_const.mul continuousAt_snd).mul
        (continuous_cdf_gaussianReal_zero_one.continuousAt.comp
          (((continuousAt_const (y := (1 : ℝ))).div hden_cont hden_ne).neg))
    have heq : Function.uncurry (coxHobsonBubble σ) =ᶠ[𝓝 (t₀, y₀)] F := by
      filter_upwards [hopen] with p hp using coxHobsonBubble_of_pos σ p.2 hp.1
    exact (hF_cont.congr heq.symm).continuousWithinAt

/-- For `0 < σ`, the Cox–Hobson asset price is jointly continuous on `[0, ∞) × (0, ∞)`. -/
theorem continuousOn_coxHobsonAsset {σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn (Function.uncurry (coxHobsonAsset σ)) (Ici 0 ×ˢ Ioi 0) := by
  have heq : Function.uncurry (coxHobsonAsset σ) =
      fun p ↦ p.2 - Function.uncurry (coxHobsonBubble σ) p := by
    ext ⟨t, y⟩
    simp only [Function.uncurry_apply_pair]
    linarith [coxHobsonAsset_add_coxHobsonBubble σ t y]
  rw [heq]
  exact continuous_snd.continuousOn.sub (continuousOn_coxHobsonBubble hσ)

/-- For `0 < σ` and `0 < y`, the Cox–Hobson bubble tends to `0` as `t → 0⁺`. -/
theorem tendsto_coxHobsonBubble_nhdsGT_zero {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    Tendsto (fun t ↦ coxHobsonBubble σ t y) (𝓝[>] 0) (𝓝 0) := by
  have hc := continuousOn_coxHobsonBubble hσ ((0 : ℝ), y) ⟨le_rfl, hy⟩
  rw [ContinuousWithinAt, Function.uncurry_apply_pair, coxHobsonBubble_zero_left] at hc
  have hmap : Tendsto (fun t : ℝ ↦ (t, y)) (𝓝[>] (0 : ℝ)) (𝓝[Ici 0 ×ˢ Ioi 0] ((0 : ℝ), y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ⟨ht.le, hy⟩
  exact (hc.comp hmap).congr fun _ ↦ rfl

/-- For `0 < σ` and `0 < y`, the Cox–Hobson asset value tends to `y` (in particular `≠ 0`) as
`t → 0⁺`. -/
theorem tendsto_coxHobsonAsset_nhdsGT_zero {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    Tendsto (fun t ↦ coxHobsonAsset σ t y) (𝓝[>] 0) (𝓝 y) := by
  have heq : (fun t ↦ coxHobsonAsset σ t y) = fun t ↦ y - coxHobsonBubble σ t y :=
    funext fun t ↦ by linarith [coxHobsonAsset_add_coxHobsonBubble σ t y]
  rw [heq]
  simpa using (tendsto_const_nhds (x := y)).sub (tendsto_coxHobsonBubble_nhdsGT_zero hσ hy)

/-- Exact linear spatial growth of the Cox–Hobson bubble at infinity: for `0 < σ` and `0 < t`,
`coxHobsonBubble σ t y / y → 1` as `y → +∞`. -/
theorem tendsto_coxHobsonBubble_div_atTop {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Tendsto (fun y ↦ coxHobsonBubble σ t y / y) atTop (𝓝 1) := by
  have hprod : Tendsto (fun y : ℝ ↦ σ * √t * y) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hσ (Real.sqrt_pos.2 ht)) tendsto_id
  have harg : Tendsto (fun y : ℝ ↦ -(1 / (σ * y * √t))) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp hprod).neg
    rw [neg_zero] at hinv
    exact hinv.congr fun y ↦ by simp only [Function.comp_apply, one_div]; ring_nf
  have hcdf : Tendsto (fun y : ℝ ↦ 2 * cdf (gaussianReal 0 1) (-(1 / (σ * y * √t))))
      atTop (𝓝 1) := by
    have h := (continuous_cdf_gaussianReal_zero_one.continuousAt.tendsto.comp harg).const_mul 2
    have h12 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [cdf_gaussianReal_self 0 one_ne_zero, h12] at h
    exact h
  refine hcdf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [coxHobsonBubble_of_pos σ y ht]
  field_simp

/-- Sublinear spatial decay of the Cox–Hobson asset price relative to `y`: for `0 < σ` and `0 < t`,
`coxHobsonAsset σ t y / y → 0` as `y → +∞`. -/
theorem tendsto_coxHobsonAsset_div_atTop {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Tendsto (fun y ↦ coxHobsonAsset σ t y / y) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_coxHobsonBubble_div_atTop hσ ht)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hid := coxHobsonAsset_add_coxHobsonBubble σ t y
  have hy_ne : y ≠ 0 := hy.ne'
  calc 1 - coxHobsonBubble σ t y / y
      = (y - coxHobsonBubble σ t y) / y := by field_simp
    _ = coxHobsonAsset σ t y / y := by congr 1; linarith

/-- The Cox–Hobson bubble fails uniform sublinear spatial growth on `[0, T]` for every `0 < σ` and
`0 < T`, witnessing sharpness of the sublinear-growth hypothesis in Ekström–Tysk uniqueness. -/
theorem not_hasSublinearGrowthOn_coxHobsonBubble {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ¬ HasSublinearGrowthOn (coxHobsonBubble σ) T := by
  intro hsub
  obtain ⟨R, hR_pos, hR⟩ := hsub (1 / 2) (by norm_num)
  have hev : ∀ᶠ y in atTop, (3 / 4 : ℝ) < coxHobsonBubble σ T y / y :=
    (tendsto_coxHobsonBubble_div_atTop hσ hT).eventually
      (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  obtain ⟨y, hy_R, hy_gt⟩ := (eventually_ge_atTop R |>.and hev).exists
  have hy_pos : 0 < y := hR_pos.trans_le hy_R
  have hb := hR ⟨hT.le, le_rfl⟩ hy_R
  rw [abs_of_pos (coxHobsonBubble_pos σ hT hy_pos)] at hb
  have hdiv_le : coxHobsonBubble σ T y / y ≤ 1 / 2 := (div_le_iff₀ hy_pos).2 hb
  linarith

end CoxHobson

end PaperLib.DegenerateParabolic
