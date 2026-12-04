module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents

/-!
# Cubic Regularization Subproblems, Uniform Convexity, and Gradient Dominance

Cubic-regularized second-order subproblems, Nesterov–Polyak necessary and sufficient global
optimality conditions, first-order supporting lower bounds for uniformly convex functions, and
`(τ, α)`-gradient dominance criteria on real inner product and normed spaces.

## Main declarations

* `PaperLib.UniformConvexOn.{add_add_le_of_hasLineDerivWithinAt, add_add_le_of_hasFDerivWithinAt,
  add_inner_add_le_of_hasFDerivAt}`: first-order supporting lower bounds for uniformly convex
  functions.
* `PaperLib.Optimization.cubicSubproblemModel`, `PaperLib.Optimization.hasFDerivAt_norm_cube`,
  `PaperLib.Optimization.hasFDerivAt_cubicSubproblemModel`,
  `PaperLib.Optimization.IsCubicSubproblemMin`:
  cubic regularization subproblem model, calculus, and global minimality predicate.
* `PaperLib.Optimization.exists_isCubicSubproblemMin`,
  `PaperLib.Optimization.IsCubicSubproblemMin.{grad_eq_zero, inner_add_cubic_eq_zero,
  norm_add_apply_eq, inner_add_half_mul_norm_sq_nonneg, neg_half_mul_norm_mul_norm_sq_le_inner,
  apply_le_neg_mul_norm_cube}`,
  `PaperLib.Optimization.isCubicSubproblemMin_of_grad_eq_zero_of_inner_nonneg`:
  finite-dimensional existence and Nesterov–Polyak necessary and sufficient optimality conditions.
* `PaperLib.Optimization.IsGradientDominated`,
  `PaperLib.Optimization.isPolyakLojasiewicz_iff_isGradientDominated`,
  `PaperLib.Optimization.IsGradientDominated.{of_convexOn, of_uniformConvexOn,
  of_uniformConvexOn_isMin}`:
  `(τ, α)`-gradient dominance, Polyak–Łojasiewicz equivalence, bounded convex diameter bound,
  and uniform convexity criterion.
* `PaperLib.Optimization.{isGradientDominated_norm_sq, not_isGradientDominated_norm_sq_of_lt,
  not_isGradientDominated_norm_sq_of_two_lt}`:
  non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

/-! ### First-order supporting lower bounds for uniformly convex functions -/

namespace PaperLib.UniformConvexOn

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {φ : ℝ → ℝ}
  {f : E → ℝ} {x y : E} {d : ℝ} {f' : E →L[ℝ] ℝ}

private lemma nonpos_zero_of_mem (hf : UniformConvexOn s φ f) (hx : x ∈ s) : φ 0 ≤ 0 := by
  have h := hf.2 hx hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by rw [← add_smul]; norm_num
  simp only [hmid, sub_self, norm_zero, smul_eq_mul] at h; linarith

/-- First-order supporting lower bound for a uniformly convex function, using a line derivative
within `s`: if `f` is `φ`-uniformly convex on `s` and has `d` as line derivative within `s` at
`x ∈ s` along `y - x` (`y ∈ s`), then `f x + d + φ ‖y - x‖ ≤ f y`. -/
theorem add_add_le_of_hasLineDerivWithinAt (hf : UniformConvexOn s φ f) (hx : x ∈ s)
    (hy : y ∈ s) (hd : HasLineDerivWithinAt ℝ f d s x (y - x)) :
    f x + d + φ ‖y - x‖ ≤ f y := by
  rcases eq_or_ne x y with rfl | _
  · rw [sub_self, HasLineDerivWithinAt] at hd
    simp only [smul_zero, add_zero] at hd
    have hpre : (fun _ : ℝ ↦ x) ⁻¹' s = Set.univ := by ext; simp [hx]
    rw [hpre, hasDerivWithinAt_univ] at hd
    have hd0 : d = 0 := hd.unique (hasDerivAt_const (0 : ℝ) (f x))
    have hφ0 : φ 0 ≤ 0 := nonpos_zero_of_mem hf hx
    simp only [sub_self, norm_zero, hd0, add_zero]; linarith
  · set g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
    have hg : HasDerivWithinAt g d (Ioi 0) 0 :=
      HasDerivWithinAt.mono_of_mem_nhdsWithin hd <|
        mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
          fun _ ht ↦ hf.1.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
    have hgs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg
    have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, slope g 0 t ≤ f y - f x - (1 - t) * φ ‖y - x‖ := by
      intro t ht
      have hconv := hf.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hxy : (1 - t) • x + t • y = x + t • (y - x) := by module
      simp only [hxy, smul_eq_mul, norm_sub_rev x y] at hconv
      simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
      rw [div_le_iff₀ ht.1]; linarith
    have hlim : Tendsto (fun t : ℝ ↦ f y - f x - (1 - t) * φ ‖y - x‖) (𝓝[>] 0)
        (𝓝 (f y - f x - (1 - 0) * φ ‖y - x‖)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hle := le_of_tendsto_of_tendsto hgs hlim
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
    linarith

/-- First-order supporting lower bound for a uniformly convex function, using a Fréchet
derivative within `s`: `f x + f' (y - x) + φ ‖y - x‖ ≤ f y`. -/
theorem add_add_le_of_hasFDerivWithinAt (hf : UniformConvexOn s φ f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasFDerivWithinAt f f' s x) :
    f x + f' (y - x) + φ ‖y - x‖ ≤ f y :=
  PaperLib.UniformConvexOn.add_add_le_of_hasLineDerivWithinAt hf hx hy (hd.hasLineDerivWithinAt _)

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {φ : ℝ → ℝ} {f : E → ℝ} {g : E → E} {x : E}

/-- First-order supporting lower bound on a real inner product space for a function uniformly
convex on `Set.univ` with gradient `g x` at `x`:
`f x + ⟪g x, y - x⟫_ℝ + φ ‖y - x‖ ≤ f y`. -/
theorem add_inner_add_le_of_hasFDerivAt (hf : UniformConvexOn Set.univ φ f)
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (y : E) :
    f x + ⟪g x, y - x⟫_ℝ + φ ‖y - x‖ ≤ f y := by
  simpa using PaperLib.UniformConvexOn.add_add_le_of_hasFDerivWithinAt hf
    (mem_univ x) (mem_univ y) hd.hasFDerivWithinAt

end InnerProductSpace

end PaperLib.UniformConvexOn

namespace PaperLib.Optimization

/-! ### Cubic regularization subproblem model and minimality -/

section CubicModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cubic regularization subproblem model at base point `x` with gradient `g`, Hessian operator
`H`, and cubic regularization parameter `M`:
`⟪g, y - x⟫_ℝ + (1 / 2) * ⟪H (y - x), y - x⟫_ℝ + (M / 6) * ‖y - x‖ ^ 3`. -/
def cubicSubproblemModel (M : ℝ) (g : E) (H : E →L[ℝ] E) (x y : E) : ℝ :=
  ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ + M / 6 * ‖y - x‖ ^ 3

/-- Defining formula for `PaperLib.Optimization.cubicSubproblemModel`. -/
theorem cubicSubproblemModel_def (M : ℝ) (g : E) (H : E →L[ℝ] E) (x y : E) :
    cubicSubproblemModel M g H x y =
      ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ + M / 6 * ‖y - x‖ ^ 3 :=
  (rfl)

/-- Evaluating `cubicSubproblemModel` at the base point `x` returns `0`. -/
@[simp, grind =]
theorem cubicSubproblemModel_self (M : ℝ) (g : E) (H : E →L[ℝ] E) (x : E) :
    cubicSubproblemModel M g H x x = 0 := by
  simp [cubicSubproblemModel_def]

/-- Global continuity of `cubicSubproblemModel M g H x`. -/
theorem continuous_cubicSubproblemModel (M : ℝ) (g : E) (H : E →L[ℝ] E) (x : E) :
    Continuous (cubicSubproblemModel M g H x) := by
  have heq : cubicSubproblemModel M g H x = fun y : E ↦
      ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ + M / 6 * ‖y - x‖ ^ 3 :=
    funext (cubicSubproblemModel_def M g H x)
  have hsub : Continuous fun y : E ↦ y - x := continuous_id.sub continuous_const
  rw [heq]; exact ((continuous_const.inner hsub).add
    (continuous_const.mul ((H.continuous.comp hsub).inner hsub))).add
    (continuous_const.mul ((continuous_norm.comp hsub).pow 3))

/-- Everywhere Fréchet differentiability of the cubed norm `s ↦ ‖s‖ ^ 3` on a real inner product
space, including at the origin `s = 0`. -/
theorem hasFDerivAt_norm_cube (s : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ 3) ((3 * ‖s‖) • innerSL ℝ s) s := by
  have hr := hasFDerivAt_norm_rpow s (p := (3 : ℝ)) (by norm_num)
  rw [show (fun z : E ↦ ‖z‖ ^ (3 : ℝ)) = fun z : E ↦ ‖z‖ ^ 3 from
    funext fun z ↦ Real.rpow_natCast ‖z‖ 3] at hr
  refine hr.congr_fderiv ?_
  by_cases hs : s = 0 <;> simp [hs, show (3 : ℝ) - 2 = 1 by norm_num]

/-- Fréchet derivative of `cubicSubproblemModel M g H x` when `H` is symmetric:
at `y`, the derivative is `innerSL ℝ (g + H (y - x) + (M / 2 * ‖y - x‖) • (y - x))`. -/
theorem hasFDerivAt_cubicSubproblemModel {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (M : ℝ) (g : E) (x y : E) :
    HasFDerivAt (cubicSubproblemModel M g H x)
      (innerSL ℝ (g + H (y - x) + (M / 2 * ‖y - x‖) • (y - x))) y := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x
  have hd1 : HasFDerivAt (fun z : E ↦ ⟪g, z - x⟫_ℝ) (innerSL ℝ g) y := by
    simpa [Function.comp_def] using (innerSL ℝ g).hasFDerivAt.comp y hsub
  have hd2_quad : HasFDerivAt (fun z : E ↦ ⟪H z, z⟫_ℝ) (2 • innerSL ℝ (H (y - x))) (y - x) := by
    refine ((H.hasFDerivAt (x := y - x)).inner ℝ (hasFDerivAt_id (y - x))).congr_fderiv ?_
    ext v
    have hsym : ⟪H v, y - x⟫_ℝ = ⟪H (y - x), v⟫_ℝ := by
      change ⟪(H : E →ₗ[ℝ] E) v, y - x⟫_ℝ = ⟪(H : E →ₗ[ℝ] E) (y - x), v⟫_ℝ
      rw [hH v (y - x), real_inner_comm]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
      innerSL_apply_apply, nsmul_eq_mul, id_eq, hsym]
    ring
  have hd2 : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪H (z - x), z - x⟫_ℝ)
      (innerSL ℝ (H (y - x))) y := by
    refine ((hd2_quad.comp y hsub).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hd3 : HasFDerivAt (fun z : E ↦ M / 6 * ‖z - x‖ ^ 3)
      (innerSL ℝ ((M / 2 * ‖y - x‖) • (y - x))) y := by
    refine (((hasFDerivAt_norm_cube (y - x)).comp y hsub).const_smul (M / 6)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hsum : HasFDerivAt (cubicSubproblemModel M g H x)
      (innerSL ℝ g + innerSL ℝ (H (y - x)) + innerSL ℝ ((M / 2 * ‖y - x‖) • (y - x))) y := by
    convert (hd1.add hd2).add hd3 using 1
    ext z; exact cubicSubproblemModel_def M g H x z
  refine hsum.congr_fderiv ?_
  ext v; simp only [add_apply, innerSL_apply_apply, inner_add_left]

/-- Predicate asserting that `y` is a global minimizer of `cubicSubproblemModel M g H x`
over `E`. -/
def IsCubicSubproblemMin (M : ℝ) (g : E) (H : E →L[ℝ] E) (x y : E) : Prop :=
  IsMinOn (cubicSubproblemModel M g H x) Set.univ y

/-- Defining formula for `PaperLib.Optimization.IsCubicSubproblemMin`. -/
theorem isCubicSubproblemMin_def (M : ℝ) (g : E) (H : E →L[ℝ] E) (x y : E) :
    IsCubicSubproblemMin M g H x y = IsMinOn (cubicSubproblemModel M g H x) Set.univ y :=
  (rfl)

/-- Characterization of `PaperLib.Optimization.IsCubicSubproblemMin` as global minimization of
`cubicSubproblemModel M g H x`. -/
@[grind =]
theorem isCubicSubproblemMin_iff {M : ℝ} {g : E} {H : E →L[ℝ] E} {x y : E} :
    IsCubicSubproblemMin M g H x y ↔
      ∀ z : E, cubicSubproblemModel M g H x y ≤ cubicSubproblemModel M g H x z :=
  isMinOn_univ_iff

/-- Unwrapping `IsCubicSubproblemMin` into `IsMinOn`. -/
theorem IsCubicSubproblemMin.isMinOn {M : ℝ} {g : E} {H : E →L[ℝ] E} {x y : E}
    (h : IsCubicSubproblemMin M g H x y) :
    IsMinOn (cubicSubproblemModel M g H x) Set.univ y :=
  h

/-- Global comparison `cubicSubproblemModel M g H x y ≤ cubicSubproblemModel M g H x z` from
cubic subproblem minimality. -/
theorem IsCubicSubproblemMin.le_apply {M : ℝ} {g : E} {H : E →L[ℝ] E} {x y : E}
    (h : IsCubicSubproblemMin M g H x y) (z : E) :
    cubicSubproblemModel M g H x y ≤ cubicSubproblemModel M g H x z :=
  h (mem_univ z)

/-- At a cubic subproblem minimizer `y`, the model value is nonpositive. -/
theorem IsCubicSubproblemMin.nonpos {M : ℝ} {g : E} {H : E →L[ℝ] E} {x y : E}
    (h : IsCubicSubproblemMin M g H x y) :
    cubicSubproblemModel M g H x y ≤ 0 := by
  simpa using h.le_apply x

end CubicModel

/-! ### Existence and Nesterov–Polyak optimality conditions -/

section CubicOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Existence of a global cubic subproblem minimizer** in finite dimensions whenever `0 < M`,
proved via coercivity outside a large closed ball and compactness. -/
theorem exists_isCubicSubproblemMin [FiniteDimensional ℝ E] {M : ℝ} (hM : 0 < M)
    (g : E) (H : E →L[ℝ] E) (x : E) :
    ∃ y : E, IsCubicSubproblemMin M g H x y := by
  let R : ℝ := 1 + 12 * ‖g‖ / M + 6 * ‖H‖ / M
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 12 * ‖g‖ / M := by positivity
    have : 0 ≤ 6 * ‖H‖ / M := by positivity
    linarith
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨y, _, hy_min⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x, mem_closedBall_self hRpos.le⟩ (continuous_cubicSubproblemModel M g H x).continuousOn
  refine ⟨y, isCubicSubproblemMin_iff.2 fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall x R
  · exact hy_min hz
  · have hRz : R < ‖z - x‖ := not_le.1 (mt mem_closedBall_iff_norm.2 hz)
    have hr1 : 1 ≤ ‖z - x‖ := hR1.trans hRz.le
    have hrg : 12 * ‖g‖ / M ≤ ‖z - x‖ := by linarith [show (0 : ℝ) ≤ 6 * ‖H‖ / M by positivity]
    have hrH : 6 * ‖H‖ / M ≤ ‖z - x‖ := by linarith [show (0 : ℝ) ≤ 12 * ‖g‖ / M by positivity]
    have hlin : ‖g‖ * ‖z - x‖ ≤ M / 12 * ‖z - x‖ ^ 3 := by
      rw [div_le_iff₀ hM] at hrg
      have hsq : ‖z - x‖ ≤ ‖z - x‖ ^ 2 := by nlinarith
      have h1 : ‖g‖ ≤ M / 12 * ‖z - x‖ ^ 2 := by nlinarith [show 0 ≤ M / 12 by positivity]
      nlinarith [norm_nonneg (z - x)]
    have hquad : (1 / 2 : ℝ) * ‖H‖ * ‖z - x‖ ^ 2 ≤ M / 12 * ‖z - x‖ ^ 3 := by
      rw [div_le_iff₀ hM] at hrH
      nlinarith [sq_nonneg ‖z - x‖]
    have hin1 : -⟪g, z - x⟫_ℝ ≤ ‖g‖ * ‖z - x‖ := by
      rw [← inner_neg_right]
      exact (real_inner_le_norm g (-(z - x))).trans_eq (by rw [norm_neg])
    have hin2 : -⟪H (z - x), z - x⟫_ℝ ≤ ‖H‖ * ‖z - x‖ ^ 2 := by
      rw [← inner_neg_left]
      have hcs := real_inner_le_norm (-(H (z - x))) (z - x)
      rw [norm_neg] at hcs
      nlinarith [H.le_opNorm (z - x), norm_nonneg (z - x)]
    have hz0 : 0 ≤ cubicSubproblemModel M g H x z := by rw [cubicSubproblemModel_def]; linarith
    have hyx : cubicSubproblemModel M g H x y ≤ cubicSubproblemModel M g H x x :=
      hy_min (mem_closedBall_self hRpos.le)
    rw [cubicSubproblemModel_self] at hyx
    exact hyx.trans hz0

/-- **Nesterov–Polyak first-order optimality condition:** at a global minimizer `y` of the
cubic subproblem with symmetric `H`, `g + H (y - x) + (M / 2 * ‖y - x‖) • (y - x) = 0`. -/
theorem IsCubicSubproblemMin.grad_eq_zero {M : ℝ} {g : E} {H : E →L[ℝ] E} {x y : E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hmin : IsCubicSubproblemMin M g H x y) :
    g + H (y - x) + (M / 2 * ‖y - x‖) • (y - x) = 0 := by
  have hzero := (hmin.isMinOn.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
    (hasFDerivAt_cubicSubproblemModel hH M g x y)
  have hsq := congrArg
    (fun L : E →L[ℝ] ℝ ↦ L (g + H (y - x) + (M / 2 * ‖y - x‖) • (y - x))) hzero
  simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
    norm_eq_zero] at hsq
  exact hsq

/-- **Scalar first-order optimality identity:**
`⟪g, y - x⟫_ℝ + ⟪H (y - x), y - x⟫_ℝ + M / 2 * ‖y - x‖ ^ 3 = 0`. -/
theorem IsCubicSubproblemMin.inner_add_cubic_eq_zero {M : ℝ} {g : E} {H : E →L[ℝ] E} {x y : E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hmin : IsCubicSubproblemMin M g H x y) :
    ⟪g, y - x⟫_ℝ + ⟪H (y - x), y - x⟫_ℝ + M / 2 * ‖y - x‖ ^ 3 = 0 := by
  have h0 := congrArg (fun v : E ↦ ⟪v, y - x⟫_ℝ) (hmin.grad_eq_zero hH)
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at h0
  linarith [show (M / 2 * ‖y - x‖) * ‖y - x‖ ^ 2 = M / 2 * ‖y - x‖ ^ 3 by ring]

/-- **Gradient-step residual norm identity:** for `0 ≤ M`, symmetric `H`, and a cubic
minimizer `y`, `‖g + H (y - x)‖ = M / 2 * ‖y - x‖ ^ 2`. -/
theorem IsCubicSubproblemMin.norm_add_apply_eq {M : ℝ} {g : E} {H : E →L[ℝ] E} {x y : E}
    (hM : 0 ≤ M) (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hmin : IsCubicSubproblemMin M g H x y) :
    ‖g + H (y - x)‖ = M / 2 * ‖y - x‖ ^ 2 := by
  have hgrad := eq_neg_of_add_eq_zero_left (hmin.grad_eq_zero hH)
  rw [hgrad, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]; ring

private lemma inner_add_half_mul_norm_sq_nonneg_of_ne_zero {M : ℝ} {g : E} {H : E →L[ℝ] E}
    {x y : E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hmin : IsCubicSubproblemMin M g H x y)
    {v : E} (hvs : ⟪v, y - x⟫_ℝ ≠ 0) :
    0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖y - x‖) * ‖v‖ ^ 2 := by
  set s : E := y - x
  have hv_ne : v ≠ 0 := fun hv0 ↦ hvs (by simp [hv0])
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
  set t : ℝ := -2 * ⟪v, s⟫_ℝ / ‖v‖ ^ 2
  have ht_ne : t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hvs) hv_sq_pos.ne'
  set w : E := s + t • v
  have hw_sq : ‖w‖ ^ 2 = ‖s‖ ^ 2 := by
    dsimp [w]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcross : 2 * (t * ⟪s, v⟫_ℝ) + t ^ 2 * ‖v‖ ^ 2 = 0 := by
      dsimp [t]; rw [real_inner_comm v s]; field_simp [hv_sq_pos.ne']; ring
    linarith
  have hw_norm : ‖w‖ = ‖s‖ := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hw_sq
  have hdiff : 0 ≤ cubicSubproblemModel M g H x (x + w) - cubicSubproblemModel M g H x y :=
    sub_nonneg.2 (hmin.le_apply (x + w))
  rw [cubicSubproblemModel_def, cubicSubproblemModel_def, add_sub_cancel_left] at hdiff
  change 0 ≤ ⟪g, w⟫_ℝ + (1 / 2 : ℝ) * ⟪H w, w⟫_ℝ + M / 6 * ‖w‖ ^ 3 -
      (⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪H s, s⟫_ℝ + M / 6 * ‖s‖ ^ 3) at hdiff
  have hgw : ⟪g, w⟫_ℝ = ⟪g, s⟫_ℝ + t * ⟪g, v⟫_ℝ := by
    dsimp [w]; rw [inner_add_right, real_inner_smul_right]
  have hsym : ⟪H v, s⟫_ℝ = ⟪H s, v⟫_ℝ := by
    change ⟪(H : E →ₗ[ℝ] E) v, s⟫_ℝ = ⟪(H : E →ₗ[ℝ] E) s, v⟫_ℝ; rw [hH v s, real_inner_comm]
  have hHw : ⟪H w, w⟫_ℝ = ⟪H s, s⟫_ℝ + 2 * t * ⟪H s, v⟫_ℝ + t ^ 2 * ⟪H v, v⟫_ℝ := by
    dsimp [w]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, hsym]
    ring
  have hgrad_v : ⟪g, v⟫_ℝ + ⟪H s, v⟫_ℝ = -(M / 2 * ‖s‖) * ⟪s, v⟫_ℝ := by
    have h0 := congrArg (fun u : E ↦ ⟪u, v⟫_ℝ) (hmin.grad_eq_zero hH)
    rw [inner_zero_left] at h0
    change ⟪g + H s + (M / 2 * ‖s‖) • s, v⟫_ℝ = 0 at h0
    rw [inner_add_left, inner_add_left, real_inner_smul_left] at h0; linarith
  have hts : t * ⟪s, v⟫_ℝ = -(1 / 2 : ℝ) * t ^ 2 * ‖v‖ ^ 2 := by
    dsimp [t]; rw [real_inner_comm v s]; field_simp [hv_sq_pos.ne']
  have hexpr : ⟪g, w⟫_ℝ + (1 / 2 : ℝ) * ⟪H w, w⟫_ℝ + M / 6 * ‖w‖ ^ 3 -
      (⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪H s, s⟫_ℝ + M / 6 * ‖s‖ ^ 3) =
      (1 / 2 : ℝ) * t ^ 2 * (⟪H v, v⟫_ℝ + (M / 2 * ‖s‖) * ‖v‖ ^ 2) := by
    rw [hgw, hHw, hw_norm]
    calc ⟪g, s⟫_ℝ + t * ⟪g, v⟫_ℝ +
          (1 / 2 : ℝ) * (⟪H s, s⟫_ℝ + 2 * t * ⟪H s, v⟫_ℝ + t ^ 2 * ⟪H v, v⟫_ℝ) +
          M / 6 * ‖s‖ ^ 3 - (⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪H s, s⟫_ℝ + M / 6 * ‖s‖ ^ 3)
        = t * (⟪g, v⟫_ℝ + ⟪H s, v⟫_ℝ) + (1 / 2 : ℝ) * t ^ 2 * ⟪H v, v⟫_ℝ := by ring
      _ = -(M / 2 * ‖s‖) * (t * ⟪s, v⟫_ℝ) + (1 / 2 : ℝ) * t ^ 2 * ⟪H v, v⟫_ℝ := by
          rw [hgrad_v]; ring
      _ = (1 / 2 : ℝ) * t ^ 2 * (⟪H v, v⟫_ℝ + (M / 2 * ‖s‖) * ‖v‖ ^ 2) := by rw [hts]; ring
  rw [hexpr] at hdiff
  exact nonneg_of_mul_nonneg_right hdiff (mul_pos (by norm_num) (sq_pos_of_ne_zero ht_ne))

/-- **Nesterov–Polyak second-order optimality condition:** at a global minimizer `y` of the
cubic subproblem with symmetric `H`, `0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖y - x‖) * ‖v‖ ^ 2` for every
`v : E`. -/
theorem IsCubicSubproblemMin.inner_add_half_mul_norm_sq_nonneg {M : ℝ} {g : E}
    {H : E →L[ℝ] E} {x y : E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hmin : IsCubicSubproblemMin M g H x y) (v : E) :
    0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖y - x‖) * ‖v‖ ^ 2 := by
  rcases eq_or_ne y x with rfl | hyx
  · have hg0 : g = 0 := by simpa using hmin.grad_eq_zero hH
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ + M / 6 * t * ‖v‖ ^ 3 :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        have hle := hmin.le_apply (y + t • v)
        rw [cubicSubproblemModel_self, cubicSubproblemModel_def, add_sub_cancel_left, hg0,
          inner_zero_left, zero_add, map_smul, real_inner_smul_left, real_inner_smul_right,
          norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hle
        exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos ht)
    have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ + M / 6 * t * ‖v‖ ^ 3)
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ⟪H v, v⟫_ℝ + M / 6 * 0 * ‖v‖ ^ 3)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have h0 : 0 ≤ (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ := by simpa using ge_of_tendsto hlim hev
    simpa [sub_self, norm_zero] using show 0 ≤ ⟪H v, v⟫_ℝ by linarith
  · by_cases hvs : ⟪v, y - x⟫_ℝ = 0
    · set s : E := y - x
      have hs_sq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyx))
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          0 ≤ ⟪H (v + t • s), v + t • s⟫_ℝ + (M / 2 * ‖s‖) * ‖v + t • s‖ ^ 2 :=
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
          have hne : ⟪v + t • s, s⟫_ℝ ≠ 0 := by
            rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hvs, zero_add]
            exact (mul_pos ht hs_sq_pos).ne'
          exact inner_add_half_mul_norm_sq_nonneg_of_ne_zero hH hmin hne
      have hcont : Continuous fun t : ℝ ↦
          ⟪H (v + t • s), v + t • s⟫_ℝ + (M / 2 * ‖s‖) * ‖v + t • s‖ ^ 2 := by
        have hv_cont : Continuous fun t : ℝ ↦ v + t • s :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact ((H.continuous.comp hv_cont).inner hv_cont).add
          (continuous_const.mul ((continuous_norm.comp hv_cont).pow 2))
      exact ge_of_tendsto (by simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds) hev
    · exact inner_add_half_mul_norm_sq_nonneg_of_ne_zero hH hmin hvs

/-- Equivalent lower curvature bound for a cubic subproblem minimizer:
`-(M / 2 * ‖y - x‖) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ`. -/
theorem IsCubicSubproblemMin.neg_half_mul_norm_mul_norm_sq_le_inner {M : ℝ} {g : E}
    {H : E →L[ℝ] E} {x y : E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hmin : IsCubicSubproblemMin M g H x y) (v : E) :
    -(M / 2 * ‖y - x‖) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
  linarith [hmin.inner_add_half_mul_norm_sq_nonneg hH v]

/-- **Cubic model optimal decrease bound:** at a cubic subproblem minimizer `y` with symmetric
`H`, `cubicSubproblemModel M g H x y ≤ -(M / 12) * ‖y - x‖ ^ 3`. -/
theorem IsCubicSubproblemMin.apply_le_neg_mul_norm_cube {M : ℝ} {g : E} {H : E →L[ℝ] E}
    {x y : E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hmin : IsCubicSubproblemMin M g H x y) :
    cubicSubproblemModel M g H x y ≤ -(M / 12) * ‖y - x‖ ^ 3 := by
  have h1 := hmin.inner_add_cubic_eq_zero hH
  have h2 := hmin.neg_half_mul_norm_mul_norm_sq_le_inner hH (y - x)
  rw [cubicSubproblemModel_def]
  have hpow : (M / 2 * ‖y - x‖) * ‖y - x‖ ^ 2 = M / 2 * ‖y - x‖ ^ 3 := by ring
  linarith

/-- **Nesterov–Polyak sufficiency theorem:** when `0 ≤ M` and `H` is symmetric, any point `y`
satisfying the first-order equation `g + H (y - x) + (M / 2 * ‖y - x‖) • (y - x) = 0` and
the second-order condition `∀ v, 0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖y - x‖) * ‖v‖ ^ 2` is a global
minimizer of the cubic subproblem model. -/
theorem isCubicSubproblemMin_of_grad_eq_zero_of_inner_nonneg {M : ℝ} (hM : 0 ≤ M)
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {x y : E}
    (hgrad : g + H (y - x) + (M / 2 * ‖y - x‖) • (y - x) = 0)
    (hcurv : ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖y - x‖) * ‖v‖ ^ 2) :
    IsCubicSubproblemMin M g H x y := by
  rw [isCubicSubproblemMin_iff]
  intro z
  set s : E := y - x
  set u : E := z - x
  set lam : ℝ := M / 2 * ‖s‖
  have hg_eq : g = -H s - lam • s := by
    have h1 := eq_neg_of_add_eq_zero_left hgrad
    change g + H s = -(lam • s) at h1
    rw [eq_sub_iff_add_eq.2 h1]; abel
  have hquad_exp : (1 / 2 : ℝ) * ⟪H u, u⟫_ℝ - (1 / 2 : ℝ) * ⟪H s, s⟫_ℝ - ⟪H s, u - s⟫_ℝ =
      (1 / 2 : ℝ) * ⟪H (u - s), u - s⟫_ℝ := by
    have hHu : ⟪H u, u⟫_ℝ = ⟪H s, s⟫_ℝ + 2 * ⟪H s, u - s⟫_ℝ + ⟪H (u - s), u - s⟫_ℝ := by
      conv_lhs => rw [show u = s + (u - s) by abel]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      have hsym : ⟪H (u - s), s⟫_ℝ = ⟪H s, u - s⟫_ℝ := by
        change ⟪(H : E →ₗ[ℝ] E) (u - s), s⟫_ℝ = ⟪(H : E →ₗ[ℝ] E) s, u - s⟫_ℝ
        rw [hH (u - s) s, real_inner_comm]
      rw [hsym]; ring
    linarith
  have hnorm_exp : lam * ⟪s, u - s⟫_ℝ =
      (1 / 2 : ℝ) * lam * (‖u‖ ^ 2 - ‖s‖ ^ 2 - ‖u - s‖ ^ 2) := by
    have hu_sq : ‖u‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, u - s⟫_ℝ + ‖u - s‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real s (u - s)
    rw [show ‖u‖ ^ 2 - ‖s‖ ^ 2 - ‖u - s‖ ^ 2 = 2 * ⟪s, u - s⟫_ℝ by linarith [hu_sq]]; ring
  have hmodel_diff : cubicSubproblemModel M g H x z - cubicSubproblemModel M g H x y =
      (1 / 2 : ℝ) * (⟪H (u - s), u - s⟫_ℝ + lam * ‖u - s‖ ^ 2) +
        M / 12 * (‖u‖ - ‖s‖) ^ 2 * (2 * ‖u‖ + ‖s‖) := by
    rw [cubicSubproblemModel_def, cubicSubproblemModel_def]
    change ⟪g, u⟫_ℝ + (1 / 2 : ℝ) * ⟪H u, u⟫_ℝ + M / 6 * ‖u‖ ^ 3 -
        (⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪H s, s⟫_ℝ + M / 6 * ‖s‖ ^ 3) = _
    have hg_diff : ⟪g, u⟫_ℝ - ⟪g, s⟫_ℝ = -⟪H s, u - s⟫_ℝ - lam * ⟪s, u - s⟫_ℝ := by
      rw [← inner_sub_right, hg_eq, inner_sub_left, inner_neg_left, real_inner_smul_left]
    have hcub_alg : M / 6 * ‖u‖ ^ 3 - M / 6 * ‖s‖ ^ 3 -
        (1 / 2 : ℝ) * lam * (‖u‖ ^ 2 - ‖s‖ ^ 2) =
        M / 12 * (‖u‖ - ‖s‖) ^ 2 * (2 * ‖u‖ + ‖s‖) := by dsimp [lam]; ring
    linarith [hg_diff, hquad_exp, hnorm_exp, hcub_alg]
  have hterm1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hcurv (u - s))
  have hterm2 : 0 ≤ M / 12 * (‖u‖ - ‖s‖) ^ 2 * (2 * ‖u‖ + ‖s‖) :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)
  linarith

end CubicOptimality

/-! ### `(τ, α)`-Gradient dominance and structural criteria -/

section GradientDominance

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `(τ, α)`-gradient dominance on a subset `Q ⊆ E`: `0 < τ`, `1 ≤ α`, and for every `x ∈ Q`,
`fStar ≤ f x` and `f x - fStar ≤ τ * ‖g x‖ ^ α`. -/
def IsGradientDominated (τ α fStar : ℝ) (f : E → ℝ) (g : E → E) (Q : Set E) : Prop :=
  0 < τ ∧ 1 ≤ α ∧ ∀ x ∈ Q, fStar ≤ f x ∧ f x - fStar ≤ τ * ‖g x‖ ^ α

/-- Defining formula for `PaperLib.Optimization.IsGradientDominated`. -/
theorem isGradientDominated_def (τ α fStar : ℝ) (f : E → ℝ) (g : E → E) (Q : Set E) :
    IsGradientDominated τ α fStar f g Q =
      (0 < τ ∧ 1 ≤ α ∧ ∀ x ∈ Q, fStar ≤ f x ∧ f x - fStar ≤ τ * ‖g x‖ ^ α) :=
  (rfl)

/-- Characterization of `PaperLib.Optimization.IsGradientDominated`. -/
@[grind =]
theorem isGradientDominated_iff {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E} :
    IsGradientDominated τ α fStar f g Q ↔
      0 < τ ∧ 1 ≤ α ∧ ∀ x ∈ Q, fStar ≤ f x ∧ f x - fStar ≤ τ * ‖g x‖ ^ α :=
  Iff.rfl

namespace IsGradientDominated

/-- Strict positivity of the gradient-dominance constant `τ`. -/
theorem pos {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E}
    (h : IsGradientDominated τ α fStar f g Q) : 0 < τ :=
  h.1

/-- Exponent bound `1 ≤ α` in `IsGradientDominated`. -/
theorem one_le {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E}
    (h : IsGradientDominated τ α fStar f g Q) : 1 ≤ α :=
  h.2.1

/-- Function-value lower bound `fStar ≤ f x` for `x ∈ Q`. -/
theorem le_apply {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E}
    (h : IsGradientDominated τ α fStar f g Q) {x : E} (hx : x ∈ Q) : fStar ≤ f x :=
  (h.2.2 x hx).1

/-- Suboptimality nonnegativity `0 ≤ f x - fStar` for `x ∈ Q`. -/
theorem sub_nonneg {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E}
    (h : IsGradientDominated τ α fStar f g Q) {x : E} (hx : x ∈ Q) : 0 ≤ f x - fStar :=
  _root_.sub_nonneg.2 (h.le_apply hx)

/-- Gradient-dominance inequality `f x - fStar ≤ τ * ‖g x‖ ^ α` for `x ∈ Q`. -/
theorem sub_le {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E}
    (h : IsGradientDominated τ α fStar f g Q) {x : E} (hx : x ∈ Q) :
    f x - fStar ≤ τ * ‖g x‖ ^ α :=
  (h.2.2 x hx).2

/-- Every stationary point `x ∈ Q` with `g x = 0` achieves `f x = fStar`. -/
theorem apply_eq_of_eq_zero {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E}
    (h : IsGradientDominated τ α fStar f g Q) {x : E} (hx : x ∈ Q) (hg : g x = 0) :
    f x = fStar := by
  have hle := h.sub_le hx
  rw [hg, norm_zero, Real.zero_rpow (zero_lt_one.trans_le h.one_le).ne', mul_zero] at hle
  linarith [h.le_apply hx]

/-- Restriction of gradient dominance to a smaller subset `Q' ⊆ Q`. -/
theorem mono_set {τ α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q Q' : Set E}
    (h : IsGradientDominated τ α fStar f g Q) (hQ : Q' ⊆ Q) :
    IsGradientDominated τ α fStar f g Q' :=
  ⟨h.pos, h.one_le, fun _ hx ↦ h.2.2 _ (hQ hx)⟩

/-- Monotonicity of `IsGradientDominated` in the constant `τ ≤ τ'`. -/
theorem mono_tau {τ τ' α fStar : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E}
    (h : IsGradientDominated τ α fStar f g Q) (hτ : τ ≤ τ') :
    IsGradientDominated τ' α fStar f g Q :=
  ⟨h.pos.trans_le hτ, h.one_le, fun _ hx ↦ ⟨h.le_apply hx, (h.sub_le hx).trans
    (mul_le_mul_of_nonneg_right hτ (Real.rpow_nonneg (norm_nonneg _) _))⟩⟩

/-- Exponent reduction under bounded gradient norm `‖g x‖ ≤ G` on `Q` for `1 ≤ α' ≤ α` and
`0 < G`. -/
theorem mono_exponent_of_norm_grad_le_of_pos {τ α α' fStar G : ℝ} {f : E → ℝ} {g : E → E}
    {Q : Set E} (h : IsGradientDominated τ α fStar f g Q) (hα' : 1 ≤ α') (hα : α' ≤ α)
    (hGpos : 0 < G) (hG : ∀ x ∈ Q, ‖g x‖ ≤ G) :
    IsGradientDominated (τ * G ^ (α - α')) α' fStar f g Q := by
  refine ⟨mul_pos h.pos (Real.rpow_pos_of_pos hGpos _), hα', fun x hx ↦ ⟨h.le_apply hx, ?_⟩⟩
  have hpow_eq : ‖g x‖ ^ α = ‖g x‖ ^ (α - α') * ‖g x‖ ^ α' := by
    by_cases hgx : ‖g x‖ = 0
    · simp [hgx, Real.zero_rpow (zero_lt_one.trans_le (hα'.trans hα)).ne',
        Real.zero_rpow (zero_lt_one.trans_le hα').ne']
    · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgx)), sub_add_cancel]
  have hpow_le : ‖g x‖ ^ (α - α') ≤ G ^ (α - α') :=
    Real.rpow_le_rpow (norm_nonneg _) (hG x hx) (_root_.sub_nonneg.2 hα)
  calc f x - fStar ≤ τ * ‖g x‖ ^ α := h.sub_le hx
    _ = τ * (‖g x‖ ^ (α - α') * ‖g x‖ ^ α') := by rw [hpow_eq]
    _ ≤ τ * (G ^ (α - α') * ‖g x‖ ^ α') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (norm_nonneg _) _)) h.pos.le
    _ = τ * G ^ (α - α') * ‖g x‖ ^ α' := by ring

/-- Exponent reduction under bounded gradient norm `‖g x‖ ≤ G` on `Q` for `1 ≤ α' ≤ α`,
without requiring positivity of `G`. -/
theorem mono_exponent_of_norm_grad_le {τ α α' fStar G : ℝ} {f : E → ℝ} {g : E → E}
    {Q : Set E} (h : IsGradientDominated τ α fStar f g Q) (hα' : 1 ≤ α') (hα : α' ≤ α)
    (hG : ∀ x ∈ Q, ‖g x‖ ≤ G) :
    IsGradientDominated (τ * max 1 G ^ (α - α')) α' fStar f g Q :=
  h.mono_exponent_of_norm_grad_le_of_pos hα' hα (zero_lt_one.trans_le (le_max_left 1 G))
    fun x hx ↦ (hG x hx).trans (le_max_right 1 G)

end IsGradientDominated

/-- Equivalence between the Polyak–Łojasiewicz inequality `TauCeti.IsPolyakLojasiewicz`
and `(1 / (2 * μ), 2)`-gradient dominance on `Set.univ` for `0 < μ`. -/
theorem isPolyakLojasiewicz_iff_isGradientDominated {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) :
    TauCeti.IsPolyakLojasiewicz μ fStar f g ↔
      IsGradientDominated (1 / (2 * μ)) 2 fStar f g Set.univ := by
  rw [TauCeti.isPolyakLojasiewicz_iff, isGradientDominated_iff]
  have hτ : 0 < 1 / (2 * μ) := by positivity
  have h2μ : 0 < 2 * μ := by positivity
  simp only [hμ, hτ, (by norm_num : (1 : ℝ) ≤ 2), mem_univ, forall_true_left, true_and,
    Real.rpow_two]
  refine ⟨fun h x ↦ ⟨(h x).1, ?_⟩, fun h x ↦ ⟨(h x).1, ?_⟩⟩
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ h2μ]; linarith [(h x).2]
  · have hx := (h x).2; rw [one_div, inv_mul_eq_div, le_div_iff₀ h2μ] at hx; linarith

end Seminormed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Convex bounded-domain gradient dominance:** a convex function `f` on a set `Q` of
diameter at most `D > 0` attaining its minimum on `Q` at `xStar ∈ Q` and having Fréchet
derivatives within `Q` given by `g` is `(D, 1)`-gradient dominated on `Q`. -/
theorem IsGradientDominated.of_convexOn {D : ℝ} {f : E → ℝ} {g : E → E} {Q : Set E} {xStar : E}
    (hconv : ConvexOn ℝ Q f) (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar) (hD : 0 < D)
    (hdiam : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D)
    (hd : ∀ x ∈ Q, HasFDerivWithinAt f (innerSL ℝ (g x)) Q x) :
    IsGradientDominated D 1 (f xStar) f g Q := by
  refine isGradientDominated_iff.2 ⟨hD, le_rfl, fun x hx ↦ ⟨hmin hx, ?_⟩⟩
  have hsupp := PaperLib.UniformConvexOn.add_add_le_of_hasFDerivWithinAt
    (uniformConvexOn_zero.2 hconv) hx hxStar (hd x hx)
  simp only [Pi.zero_apply, add_zero, innerSL_apply_apply] at hsupp
  have hneg : f x - f xStar ≤ ⟪g x, x - xStar⟫_ℝ := by
    rw [show x - xStar = -(xStar - x) by abel, inner_neg_right]; linarith
  have hcs := hneg.trans (real_inner_le_norm (g x) (x - xStar))
  have hbd := mul_le_mul_of_nonneg_left (hdiam x hx xStar hxStar) (norm_nonneg (g x))
  rw [Real.rpow_one]; linarith

/-- **Uniform-convexity gradient dominance criterion:** if `1 < s`, `0 < μ`, `f` is uniformly
convex on `Set.univ` with modulus `r ↦ μ / s * r ^ s`, `fStar` is the global infimum of `f`,
and `f` has gradient `g x` everywhere, then `f` is `(τ, s / (s - 1))`-gradient dominated with
`τ = (s - 1) / s * (1 / μ) ^ (1 / (s - 1))`. -/
theorem IsGradientDominated.of_uniformConvexOn {s μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : 1 < s) (hμ : 0 < μ)
    (huc : UniformConvexOn Set.univ (fun r ↦ μ / s * r ^ s) f)
    (hglb : IsGLB (Set.range f) fStar) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsGradientDominated ((s - 1) / s * (1 / μ) ^ (1 / (s - 1))) (s / (s - 1))
      fStar f g Set.univ := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs_sub_pos : 0 < s - 1 := sub_pos.2 hs
  have hconj : s.HolderConjugate (s / (s - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hs).2 rfl
  refine isGradientDominated_iff.2 ⟨by positivity, (one_le_div hs_sub_pos).2 (by linarith),
    fun x _ ↦ ⟨hglb.1 ⟨x, rfl⟩, ?_⟩⟩
  have hlow : f x - ((s - 1) / s * (1 / μ) ^ (1 / (s - 1))) * ‖g x‖ ^ (s / (s - 1)) ≤ fStar := by
    refine hglb.2 ?_
    rintro _ ⟨y, rfl⟩
    have hsupp := PaperLib.UniformConvexOn.add_inner_add_le_of_hasFDerivAt huc (hd x) y
    have hneg : -⟪g x, y - x⟫_ℝ ≤ ‖g x‖ * ‖y - x‖ := by
      rw [← inner_neg_right]
      exact (real_inner_le_norm (g x) (-(y - x))).trans_eq (by rw [norm_neg])
    set a : ℝ := μ ^ (1 / s) * ‖y - x‖
    set b : ℝ := μ ^ (-(1 / s)) * ‖g x‖
    have hyoung := Real.young_inequality_of_nonneg (a := a) (b := b)
      (by positivity) (by positivity) hconj
    have hab : a * b = ‖g x‖ * ‖y - x‖ := by
      calc (μ ^ (1 / s) * ‖y - x‖) * (μ ^ (-(1 / s)) * ‖g x‖)
          = (μ ^ (1 / s + -(1 / s))) * (‖g x‖ * ‖y - x‖) := by rw [Real.rpow_add hμ]; ring
        _ = ‖g x‖ * ‖y - x‖ := by simp
    have ha_pow : a ^ s / s = μ / s * ‖y - x‖ ^ s := by
      dsimp [a]; rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hμ.le,
        one_div_mul_cancel hs_pos.ne', Real.rpow_one]; ring
    have hb_pow : b ^ (s / (s - 1)) / (s / (s - 1)) =
        ((s - 1) / s * (1 / μ) ^ (1 / (s - 1))) * ‖g x‖ ^ (s / (s - 1)) := by
      dsimp [b]; rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hμ.le,
        show -(1 / s) * (s / (s - 1)) = -(1 / (s - 1)) by field_simp [hs_pos.ne', hs_sub_pos.ne'],
        Real.rpow_neg hμ.le, ← Real.inv_rpow hμ.le, one_div]
      field_simp [hs_pos.ne', hs_sub_pos.ne']
    rw [hab, ha_pow, hb_pow] at hyoung; linarith
  linarith

/-- **Uniform-convexity gradient dominance criterion at a global minimizer.** -/
theorem IsGradientDominated.of_uniformConvexOn_isMin {s μ : ℝ} {f : E → ℝ} {g : E → E}
    {xStar : E} (hs : 1 < s) (hμ : 0 < μ)
    (huc : UniformConvexOn Set.univ (fun r ↦ μ / s * r ^ s) f)
    (hmin : IsMinOn f Set.univ xStar) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsGradientDominated ((s - 1) / s * (1 / μ) ^ (1 / (s - 1))) (s / (s - 1))
      (f xStar) f g Set.univ :=
  IsGradientDominated.of_uniformConvexOn hs hμ huc
    ⟨fun _ ⟨y, hy⟩ ↦ hy ▸ hmin (mem_univ y), fun _ hb ↦ hb ⟨xStar, rfl⟩⟩ hd

end InnerProduct

end GradientDominance

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma diagonal_fin2_symm (d : Fin 2 → ℝ) :
    ((Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ i : Fin 2, v.ofLp i * Matrix.mulVec (Matrix.diagonal d) u.ofLp i =
      ∑ i : Fin 2, Matrix.mulVec (Matrix.diagonal d) v.ofLp i * u.ofLp i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal]; ring

private lemma diagonal_fin2_apply (d : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ((Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap v) i = d i * v i := by
  change Matrix.mulVec (Matrix.diagonal d) v.ofLp i = d i * v.ofLp i
  simp [Matrix.mulVec_diagonal]

private lemma diagonal_fin2_inner (d : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap v, v⟫_ℝ =
      d 0 * (v 0) ^ 2 + d 1 * (v 1) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, diagonal_fin2_apply]; ring

/-- **Non-vacuity and boundary-tightness witness for indefinite cubic regularization on `ℝ²`:**
for `H = diag(1, -2)`, `g = (-3, 0) ≠ 0`, `x = 0`, `y = (1, 0)`, and `M = 4`, `H` is indefinite
symmetric, `y` is a global minimizer of `cubicSubproblemModel 4 g H 0`, both the first-order
equation and the second-order boundary equality at `e₁` hold, and `M' = 4` is the unique
parameter making `y` optimal for `(g, H, 0)`. -/
private theorem isCubicSubproblemMin_diagonal_fin2_witness :
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Matrix.diagonal ![(1 : ℝ), -2]).toEuclideanLin.toContinuousLinearMap
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-3)
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    g ≠ 0 ∧ (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      ⟪H e₁, e₁⟫_ℝ < 0 ∧ 0 < ⟪H e₀, e₀⟫_ℝ ∧ IsCubicSubproblemMin 4 g H 0 y ∧
      g + H (y - 0) + (4 / 2 * ‖y - 0‖) • (y - 0) = 0 ∧
      ⟪H e₁, e₁⟫_ℝ + (4 / 2 * ‖y - 0‖) * ‖e₁‖ ^ 2 = 0 ∧
      ∀ M' : ℝ, IsCubicSubproblemMin M' g H 0 y → M' = 4 := by
  intro H g y e₀ e₁
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0; simp [g] at this
  have hsym := diagonal_fin2_symm ![(1 : ℝ), -2]
  have hy_norm : ‖y‖ = 1 := by dsimp [y]; rw [PiLp.norm_single, norm_one]
  have he1_norm : ‖e₁‖ = 1 := by dsimp [e₁]; rw [PiLp.norm_single, norm_one]
  have hH_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      H v i = ![(1 : ℝ), -2] i * v i := diagonal_fin2_apply _ v i
  have hH_inner (v : EuclideanSpace ℝ (Fin 2)) :
      ⟪H v, v⟫_ℝ = 1 * (v 0) ^ 2 + (-2 : ℝ) * (v 1) ^ 2 := diagonal_fin2_inner _ v
  have hHe0 : ⟪H e₀, e₀⟫_ℝ = 1 := by rw [hH_inner]; dsimp [e₀]; simp
  have hHe1 : ⟪H e₁, e₁⟫_ℝ = -2 := by rw [hH_inner]; dsimp [e₁]; simp
  have hgrad_M : ∀ M' : ℝ, (g + H (y - 0) + (M' / 2 * ‖y - 0‖) • (y - 0)) 0 = M' / 2 - 2 := by
    intro M'; rw [sub_zero, hy_norm, mul_one]
    change g 0 + H y 0 + (M' / 2) * y 0 = M' / 2 - 2
    rw [hH_apply y 0]; dsimp [g, y]; simp; ring
  have hgrad : g + H (y - 0) + (4 / 2 * ‖y - 0‖) • (y - 0) = 0 := by
    ext i; rw [sub_zero, hy_norm, mul_one]
    change g i + H y i + (4 / 2) * y i = 0
    rw [hH_apply y i]; fin_cases i <;> [ (dsimp [g, y]; simp; norm_num); (dsimp [g, y]; simp) ]
  have hcurv : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪H v, v⟫_ℝ + (4 / 2 * ‖y - 0‖) * ‖v‖ ^ 2 := by
    intro v; rw [sub_zero, hy_norm, mul_one, hH_inner v, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 0)]
  have hmin := isCubicSubproblemMin_of_grad_eq_zero_of_inner_nonneg (by norm_num) hsym hgrad hcurv
  have htight : ⟪H e₁, e₁⟫_ℝ + (4 / 2 * ‖y - 0‖) * ‖e₁‖ ^ 2 = 0 := by
    rw [sub_zero, hy_norm, he1_norm, hHe1]; norm_num
  have huniq : ∀ M' : ℝ, IsCubicSubproblemMin M' g H 0 y → M' = 4 := fun M' hm' ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (hm'.grad_eq_zero hsym)
    rw [hgrad_M M', PiLp.zero_apply] at h0; linarith
  exact ⟨hg_ne, hsym, by linarith, by linarith, hmin, hgrad, htight, huniq⟩

/-- **Quadratic witness for `IsGradientDominated.of_uniformConvexOn`:** on any real inner
product space `E`, `x ↦ ‖x‖ ^ 2` with gradient `x ↦ (2 : ℝ) • x` satisfies
`IsGradientDominated (1 / 4) 2 0` on `Set.univ`. -/
theorem isGradientDominated_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsGradientDominated (1 / 4) 2 0 (fun x : E ↦ ‖x‖ ^ 2) (fun x : E ↦ (2 : ℝ) • x)
      Set.univ := by
  have hsc : StrongConvexOn Set.univ 2 (fun x : E ↦ ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex, show (fun x : E ↦ ‖x‖ ^ 2 - (2 : ℝ) / 2 * ‖x‖ ^ 2) =
      fun _ ↦ (0 : ℝ) from funext fun x ↦ by ring]
    exact convexOn_const (0 : ℝ) convex_univ
  have huc : UniformConvexOn Set.univ (fun r ↦ (2 : ℝ) / 2 * r ^ (2 : ℝ))
      (fun x : E ↦ ‖x‖ ^ 2) := by simpa [StrongConvexOn, Real.rpow_two] using hsc
  have hmin : IsMinOn (fun x : E ↦ ‖x‖ ^ 2) Set.univ 0 := fun x _ ↦ by simp
  have hd : ∀ x : E, HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := fun x ↦ by
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_; ext v; simp [nsmul_eq_mul]
  have hgd := IsGradientDominated.of_uniformConvexOn_isMin (s := 2) (μ := 2)
    (by norm_num) (by norm_num) huc hmin hd
  rwa [show ((2 : ℝ) - 1) / 2 * (1 / 2) ^ (1 / ((2 : ℝ) - 1)) = 1 / 4 by norm_num,
    show (2 : ℝ) / (2 - 1) = 2 by norm_num, norm_zero, zero_pow two_ne_zero] at hgd

/-- **Sharpness of constant `1 / 4`:** on any nontrivial real inner product space,
`x ↦ ‖x‖ ^ 2` fails `IsGradientDominated τ 2 0` for every `τ < 1 / 4`. -/
theorem not_isGradientDominated_norm_sq_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {τ : ℝ} (hτ : τ < 1 / 4) :
    ¬ IsGradientDominated τ 2 0 (fun x : E ↦ ‖x‖ ^ 2) (fun x : E ↦ (2 : ℝ) • x) Set.univ := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have hle := h.sub_le (mem_univ v)
  rw [sub_zero, Real.rpow_two, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow] at hle
  nlinarith

/-- **Sharpness of exponent `2`:** on any nontrivial real inner product space, `x ↦ ‖x‖ ^ 2`
fails `IsGradientDominated τ α 0` for every `τ : ℝ` and every `α > 2` (showing that gradient
dominance exponents cannot be increased). -/
theorem not_isGradientDominated_norm_sq_of_two_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {τ α : ℝ} (hα : 2 < α) :
    ¬ IsGradientDominated τ α 0 (fun x : E ↦ ‖x‖ ^ 2) (fun x : E ↦ (2 : ℝ) • x) Set.univ := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t : ℝ := min (1 / 2) ((1 / (2 ^ α * τ * ‖v‖ ^ (α - 2))) ^ (1 / (α - 2)) / 2)
  have hα2 : 0 < α - 2 := sub_pos.2 hα
  have hτ_pos := h.pos
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hle := h.sub_le (mem_univ (t • v))
  rw [sub_zero, smul_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * t), mul_pow,
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow zero_le_two ht_pos.le] at hle
  have ht_rpow : t ^ α = t ^ (α - 2) * t ^ (2 : ℕ) := by
    rw [← Real.rpow_two t, ← Real.rpow_add ht_pos, sub_add_cancel]
  have hv_rpow : ‖v‖ ^ α = ‖v‖ ^ (α - 2) * ‖v‖ ^ (2 : ℕ) := by
    rw [← Real.rpow_two ‖v‖, ← Real.rpow_add hv_pos, sub_add_cancel]
  have ht2 : t ^ (α - 2) ≤ (1 / (2 ^ α * τ * ‖v‖ ^ (α - 2))) * (1 / 2) ^ (α - 2) := by
    have hpow := Real.rpow_le_rpow ht_pos.le (min_le_right _ _ :
      t ≤ (1 / (2 ^ α * τ * ‖v‖ ^ (α - 2))) ^ (1 / (α - 2)) / 2) hα2.le
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hα2.ne', Real.rpow_one, one_div] at hpow
    simpa [one_div] using hpow
  have hhalf_lt : (1 / 2 : ℝ) ^ (α - 2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα2
  have ht_lt : t ^ (α - 2) < 1 / (2 ^ α * τ * ‖v‖ ^ (α - 2)) := by
    have hpos1 : 0 < 1 / (2 ^ α * τ * ‖v‖ ^ (α - 2)) := by positivity
    nlinarith
  have hmul : 2 ^ α * τ * ‖v‖ ^ (α - 2) * t ^ (α - 2) < 1 := by
    have hpos : 0 < 2 ^ α * τ * ‖v‖ ^ (α - 2) := by positivity
    have := mul_lt_mul_of_pos_left ht_lt hpos
    rwa [mul_one_div_cancel hpos.ne'] at this
  have h2 : τ * (2 ^ α * (t ^ (α - 2) * t ^ 2) * (‖v‖ ^ (α - 2) * ‖v‖ ^ 2)) <
      t ^ 2 * ‖v‖ ^ 2 := by
    calc τ * (2 ^ α * (t ^ (α - 2) * t ^ 2) * (‖v‖ ^ (α - 2) * ‖v‖ ^ 2))
        = (2 ^ α * τ * ‖v‖ ^ (α - 2) * t ^ (α - 2)) * (t ^ 2 * ‖v‖ ^ 2) := by ring
      _ < 1 * (t ^ 2 * ‖v‖ ^ 2) :=
          mul_lt_mul_of_pos_right hmul (mul_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos hv_pos))
      _ = t ^ 2 * ‖v‖ ^ 2 := one_mul _
  rw [ht_rpow, hv_rpow] at hle; linarith

end Witnesses

end PaperLib.Optimization

end
