/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic
public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Calculus
public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Coercivity
public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Criteria
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Convex.Strong

/-!
# Euclidean Constrained Proximal Operators and Smooth Descent Bounds

Foundational Euclidean gradient, smoothness descent, and constrained proximal operator API built on
`PaperLib.VariationalAnalysis.proxOn` and `TauCeti.moreauYosidaResolvent` for stochastic
compositional optimization:

1. **Canonical Euclidean gradient (`Optimization.euclidGrad`)**:
   - Riesz representation `euclidGrad φ x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)`
     on any complete real inner product space, with inner-product evaluation, norm equality,
     adjoint chain rule `euclidGrad (φ ∘ ψ) x = (fderiv ℝ ψ x).adjoint (euclidGrad φ (ψ x))`,
     convex supporting-tangent inequality, vector-valued $L$-smoothness remainder bound
     `‖ψ y - ψ x - fderiv ℝ ψ x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2`, and scalar $L$-smooth descent
     inequality `φ y ≤ φ x + ⟪euclidGrad φ x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`.
2. **Constrained Euclidean proximal operator (`Optimization.euclidProx`)**:
   - Real-stepsize constrained proximal mapping
     `euclidProx R X α z = PaperLib.VariationalAnalysis.proxOn (fun y ↦ (R y : EReal))`
     `X α.toNNReal z`,
     with domain membership `euclidProx R X α z ∈ X`, global `1`-Lipschitz continuity, continuity,
     measurability, first-order proximal optimality inequality, three-point proximal descent
     `‖xbar - y‖ ^ 2 + 2 * α * (R xbar - R y)` bounded by
     `‖x - y‖ ^ 2 - ‖xbar - x‖ ^ 2 + 2 * α * ⟪v, y - xbar⟫_ℝ`,
     step-displacement bound
     `‖euclidProx R X α (x - α • v) - x‖ ≤ α * (‖v‖ + 2 * L_R)`, and
     automatic Lipschitz continuity of globally convex functions on compact convex sets.
3. **Positive and negative witnesses**:
   - Concrete evaluation of `Optimization.euclidProx` on the closed unit box in
     `EuclideanSpace ℝ (Fin 2)` and non-uniqueness counterexample on the non-convex set
     `{-1, 1} ⊆ ℝ`.

## Main declarations

- `Optimization.euclidGrad`, `Optimization.euclidGrad_def`,
  `Optimization.inner_euclidGrad_left`, `Optimization.inner_euclidGrad_right`,
  `Optimization.norm_euclidGrad`, `Optimization.hasFDerivAt_of_differentiableAt`,
  `Optimization.euclidGrad_comp`, `Optimization.lipschitzWith_fderiv_iff_euclidGrad`,
  `Optimization.convexOn_tangent_le`, `Optimization.norm_sub_fderiv_apply_le_of_lipschitzWith`,
  `Optimization.sub_le_add_half_norm_sq_of_lipschitzWith_euclidGrad`.
- `Optimization.euclidProx`, `Optimization.euclidProx_def`, `Optimization.euclidProx_mem`,
  `Optimization.lipschitzWith_euclidProx`, `Optimization.continuous_euclidProx`,
  `Optimization.measurable_euclidProx`, `Optimization.euclidProx_optimality`,
  `Optimization.norm_euclidProx_sub_sq_le`, `Optimization.norm_euclidProx_sub_le_of_lipschitzOn`,
  `Optimization.exists_lipschitzOnWith_of_convexOn_univ_isCompact`.
- `Optimization.euclidProx_unitBox_witness`, `Optimization.not_subsingleton_proxSetOn_twoPoints`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Canonical Euclidean gradient and smooth descent -/

section EuclidGrad

/-- Canonical Riesz-represented gradient `∇ φ(x)` of a scalar function `φ : E → ℝ` on a complete
real inner product space `E`. -/
noncomputable def euclidGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)

/-- Definitional unfolding of `Optimization.euclidGrad`. -/
theorem euclidGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x : E) :
    euclidGrad φ x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x) :=
  rfl

/-- Inner product pairing with `Optimization.euclidGrad φ x` on the left equals `fderiv ℝ φ x v`.
-/
@[simp, grind =]
theorem inner_euclidGrad_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x v : E) :
    ⟪euclidGrad φ x, v⟫_ℝ = fderiv ℝ φ x v :=
  InnerProductSpace.toDual_symm_apply

/-- Inner product pairing with `Optimization.euclidGrad φ x` on the right equals
`fderiv ℝ φ x v`. -/
theorem inner_euclidGrad_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x v : E) :
    ⟪v, euclidGrad φ x⟫_ℝ = fderiv ℝ φ x v := by
  rw [real_inner_comm, inner_euclidGrad_left]

/-- Norm equality `‖euclidGrad φ x‖ = ‖fderiv ℝ φ x‖`. -/
theorem norm_euclidGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x : E) :
    ‖euclidGrad φ x‖ = ‖fderiv ℝ φ x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map _

/-- Fréchet derivative representation `HasFDerivAt φ (innerSL ℝ (euclidGrad φ x)) x` at any
differentiable point `x`. -/
theorem hasFDerivAt_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (euclidGrad φ x)) x :=
  hφ.hasFDerivAt.congr_fderiv ((InnerProductSpace.toDual ℝ E).apply_symm_apply _).symm

/-- Adjoint chain rule for `Optimization.euclidGrad`:
`euclidGrad (fun u ↦ φ (ψ u)) x = (fderiv ℝ ψ x).adjoint (euclidGrad φ (ψ x))`. -/
theorem euclidGrad_comp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {ψ : E₁ → E₂} {φ : E₂ → ℝ} {x : E₁} (hψ : DifferentiableAt ℝ ψ x)
    (hφ : DifferentiableAt ℝ φ (ψ x)) :
    euclidGrad (fun u ↦ φ (ψ u)) x = (fderiv ℝ ψ x).adjoint (euclidGrad φ (ψ x)) := by
  apply (InnerProductSpace.toDual ℝ E₁).injective
  ext v
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_euclidGrad_left, fderiv_fun_comp x hφ hψ, ContinuousLinearMap.comp_apply,
    ← inner_euclidGrad_left, ← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_adjoint]

/-- `LipschitzWith L (fderiv ℝ φ)` is equivalent to `LipschitzWith L (euclidGrad φ)`. -/
theorem lipschitzWith_fderiv_iff_euclidGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : E → ℝ) (L : ℝ≥0) :
    LipschitzWith L (fderiv ℝ φ) ↔ LipschitzWith L (euclidGrad φ) := by
  simp only [lipschitzWith_iff_dist_le_mul, dist_eq_norm, euclidGrad_def,
    ← map_sub, (InnerProductSpace.toDual ℝ E).symm.norm_map]

/-- First-order supporting tangent inequality for a differentiable function convex on `X`. -/
theorem convexOn_tangent_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} {φ : E → ℝ} (hconv : ConvexOn ℝ X φ)
    (hdiff : Differentiable ℝ φ) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    φ x + ⟪euclidGrad φ x, y - x⟫_ℝ ≤ φ y := by
  have hstrong : StrongConvexOn X 0 φ :=
    ⟨hconv.1, fun u hu v hv a b ha hb hab ↦ by simpa using hconv.2 hu hv ha hb hab⟩
  have hderivWithin : HasFDerivWithinAt φ (fderiv ℝ φ x) X x :=
    (hdiff x).hasFDerivAt.hasFDerivWithinAt
  have hineq := hstrong.add_add_le_of_hasFDerivWithinAt hx hy hderivWithin
  rw [inner_euclidGrad_left]
  linarith

/-- Vector-valued $L$-smoothness quadratic remainder bound: if `ψ : E₁ → E₂` is differentiable with
`∀ u v, ‖fderiv ℝ ψ u - fderiv ℝ ψ v‖ ≤ L * ‖u - v‖` (`0 ≤ L`), then
`‖ψ y - ψ x - fderiv ℝ ψ x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2`. -/
theorem norm_sub_fderiv_apply_le_of_lipschitzWith {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {ψ : E₁ → E₂} {L : ℝ} (hL : 0 ≤ L) (hψ : Differentiable ℝ ψ)
    (hlip : ∀ u v : E₁, ‖fderiv ℝ ψ u - fderiv ℝ ψ v‖ ≤ L * ‖u - v‖) (x y : E₁) :
    ‖ψ y - ψ x - fderiv ℝ ψ x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E₂ := fun t ↦ ψ (x + t • (y - x))
  let γ' : ℝ → E₂ := fun t ↦ fderiv ℝ ψ (x + t • (y - x)) (y - x)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact (hψ (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline
  have hcont_fderiv : Continuous (fderiv ℝ ψ) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip u v).continuous
  have hcont_γ' : Continuous γ' :=
    (hcont_fderiv.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hint : IntervalIntegrable γ' volume 0 1 := hcont_γ'.intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, γ' t = ψ y - ψ x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [γ] using h
  have hsub_int :
      ψ y - ψ x - (fderiv ℝ ψ x) (y - x) =
        ∫ t in (0 : ℝ)..1, (γ' t - (fderiv ℝ ψ x) (y - x)) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hftc]
    simp
  have hnorm_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖γ' t - (fderiv ℝ ψ x) (y - x)‖ ≤ (L * ‖y - x‖ ^ 2) * t := fun t ht ↦ by
    have hdiff_op :
        γ' t - (fderiv ℝ ψ x) (y - x) =
          (fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x) := by
      simp [γ']
    rw [hdiff_op]
    have h1 :
        ‖(fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)‖ ≤
          ‖fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x‖ * ‖y - x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 :
        ‖fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x‖ ≤
          L * ‖(x + t • (y - x)) - x‖ :=
      hlip _ _
    have h3 : ‖(x + t • (y - x)) - x‖ = t * ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have h4 :
        ‖fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x‖ * ‖y - x‖ ≤
          (L * (t * ‖y - x‖)) * ‖y - x‖ := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    calc
      ‖(fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)‖
          ≤ ‖fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x‖ * ‖y - x‖ := h1
      _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ := h4
      _ = (L * ‖y - x‖ ^ 2) * t := by ring
  have hint_norm :
      IntervalIntegrable (fun t ↦ ‖γ' t - (fderiv ℝ ψ x) (y - x)‖) volume 0 1 :=
    (hcont_γ'.sub continuous_const).norm.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (L * ‖y - x‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hle_int := intervalIntegral.integral_mono_on zero_le_one hint_norm hint_rhs hnorm_bound
  have hrhs_eval : ∫ t in (0 : ℝ)..1, (L * ‖y - x‖ ^ 2) * t = (L / 2) * ‖y - x‖ ^ 2 := by
    have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ by
          simpa [two_mul] using ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      exact h
    rw [intervalIntegral.integral_const_mul, hid]
    ring
  rw [hsub_int]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (hle_int.trans_eq hrhs_eval)

/-- Scalar $L$-smooth quadratic descent inequality: if `φ : E → ℝ` is differentiable and
`∀ u v, ‖euclidGrad φ u - euclidGrad φ v‖ ≤ L * ‖u - v‖` (`0 ≤ L`), then
`φ y ≤ φ x + ⟪euclidGrad φ x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem sub_le_add_half_norm_sq_of_lipschitzWith_euclidGrad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : Differentiable ℝ φ)
    (hlip : ∀ u v : E, ‖euclidGrad φ u - euclidGrad φ v‖ ≤ L * ‖u - v‖) (x y : E) :
    φ y ≤ φ x + ⟪euclidGrad φ x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have hlip_fderiv : ∀ u v : E, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ L * ‖u - v‖ := fun u v ↦ by
    have h := hlip u v
    rwa [euclidGrad_def, euclidGrad_def, ← map_sub,
      (InnerProductSpace.toDual ℝ E).symm.norm_map] at h
  have hrem := norm_sub_fderiv_apply_le_of_lipschitzWith hL hφ hlip_fderiv x y
  have hle : φ y - φ x - fderiv ℝ φ x (y - x) ≤ ‖φ y - φ x - fderiv ℝ φ x (y - x)‖ :=
    Real.le_norm_self _
  rw [inner_euclidGrad_left]
  linarith

end EuclidGrad

/-! ### Constrained Euclidean proximal operator -/

section EuclidProx

/-- Constrained Euclidean proximal operator `prox_{α R, X}(z)` with real step size `α`,
defined via `PaperLib.VariationalAnalysis.proxOn` on the extended-real lift `y ↦ (R y : EReal)`. -/
noncomputable def euclidProx {E : Type*} [NormedAddCommGroup E]
    (R : E → ℝ) (X : Set E) (α : ℝ) (z : E) : E :=
  PaperLib.VariationalAnalysis.proxOn (fun y ↦ (R y : EReal)) X α.toNNReal z

/-- Definitional unfolding of `Optimization.euclidProx`. -/
theorem euclidProx_def {E : Type*} [NormedAddCommGroup E]
    (R : E → ℝ) (X : Set E) (α : ℝ) (z : E) :
    euclidProx R X α z =
      PaperLib.VariationalAnalysis.proxOn (fun y ↦ (R y : EReal)) X α.toNNReal z :=
  rfl

private lemma isProxConvexAtOn_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {R : E → ℝ} {X : Set E} {α : ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hR_conv : ConvexOn ℝ X R) (hR_cont : ContinuousOn R X) (hα : 0 < α) :
    PaperLib.VariationalAnalysis.IsProxConvexAtOn 1 α.toNNReal (fun y ↦ (R y : EReal)) X Set.univ :=
  PaperLib.VariationalAnalysis.isProxConvexAtOn_one_coe_of_convexOn hX_ne hX_closed hX_conv
    hR_conv hR_cont.lowerSemicontinuousOn (Real.toNNReal_pos.mpr hα)

/-- Feasibility `euclidProx R X α z ∈ X` for convex continuous `R` on nonempty closed convex `X`
and `0 < α`. -/
theorem euclidProx_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {R : E → ℝ} {X : Set E} {α : ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hR_conv : ConvexOn ℝ X R) (hR_cont : ContinuousOn R X) (hα : 0 < α) (z : E) :
    euclidProx R X α z ∈ X := by
  obtain ⟨y₀, hy₀⟩ := hX_ne
  exact (isProxConvexAtOn_coe ⟨y₀, hy₀⟩ hX_closed hX_conv hR_conv hR_cont hα).proxOn_mem_K
    (fun _ ↦ EReal.coe_ne_bot _) ⟨y₀, hy₀, EReal.coe_ne_top _⟩ (Set.mem_univ z)

/-- Global `1`-Lipschitz continuity (nonexpansiveness) of `Optimization.euclidProx R X α`. -/
theorem lipschitzWith_euclidProx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {R : E → ℝ} {X : Set E} {α : ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hR_conv : ConvexOn ℝ X R) (hR_cont : ContinuousOn R X) (hα : 0 < α) :
    LipschitzWith 1 (euclidProx R X α) := by
  obtain ⟨y₀, hy₀⟩ := hX_ne
  rw [← lipschitzOnWith_univ]
  exact (isProxConvexAtOn_coe ⟨y₀, hy₀⟩ hX_closed hX_conv hR_conv hR_cont
    hα).lipschitzOnWith_one_proxOn (fun _ ↦ EReal.coe_ne_bot _) ⟨y₀, hy₀, EReal.coe_ne_top _⟩

/-- Global continuity of `Optimization.euclidProx R X α`. -/
theorem continuous_euclidProx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {R : E → ℝ} {X : Set E} {α : ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hR_conv : ConvexOn ℝ X R) (hR_cont : ContinuousOn R X) (hα : 0 < α) :
    Continuous (euclidProx R X α) :=
  (lipschitzWith_euclidProx hX_ne hX_closed hX_conv hR_conv hR_cont hα).continuous

/-- Borel measurability of `Optimization.euclidProx R X α`. -/
theorem measurable_euclidProx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {R : E → ℝ} {X : Set E} {α : ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hR_conv : ConvexOn ℝ X R) (hR_cont : ContinuousOn R X) (hα : 0 < α) :
    Measurable (euclidProx R X α) :=
  (continuous_euclidProx hX_ne hX_closed hX_conv hR_conv hR_cont hα).measurable

/-- First-order variational optimality inequality for `Optimization.euclidProx R X α`:
`R (euclidProx R X α z) - R y ≤ (1 / α) * ⟪euclidProx R X α z - z, y - euclidProx R X α z⟫_ℝ`
for every `y ∈ X`. -/
theorem euclidProx_optimality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {R : E → ℝ} {X : Set E} {α : ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hR_conv : ConvexOn ℝ X R) (hR_cont : ContinuousOn R X) (hα : 0 < α)
    (z : E) {y : E} (hy : y ∈ X) :
    R (euclidProx R X α z) - R y ≤
      (1 / α) * ⟪euclidProx R X α z - z, y - euclidProx R X α z⟫_ℝ := by
  obtain ⟨y₀, hy₀⟩ := hX_ne
  have hh := isProxConvexAtOn_coe ⟨y₀, hy₀⟩ hX_closed hX_conv hR_conv hR_cont hα
  have hmem := hh.proxOn_mem_proxSetOn (Set.mem_univ z)
  have hineq := hh.toReal_sub_le (fun _ ↦ EReal.coe_ne_bot _) ⟨y₀, hy₀, EReal.coe_ne_top _⟩
    (Set.mem_univ z) hmem hy (EReal.coe_ne_top (R y))
  simpa only [euclidProx_def, EReal.toReal_coe, Real.coe_toNNReal α hα.le] using hineq

/-- Three-point proximal descent inequality for a constrained proximal gradient step
`xbar = euclidProx R X α (x - α • v)` and any comparison point `y ∈ X`:
`‖xbar - y‖ ^ 2 + 2 * α * (R xbar - R y)` is at most
`‖x - y‖ ^ 2 - ‖xbar - x‖ ^ 2 + 2 * α * ⟪v, y - xbar⟫_ℝ`. -/
theorem norm_euclidProx_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {R : E → ℝ} {X : Set E} {α : ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hR_conv : ConvexOn ℝ X R) (hR_cont : ContinuousOn R X) (hα : 0 < α)
    (x v : E) {y : E} (hy : y ∈ X) :
    let xbar := euclidProx R X α (x - α • v)
    ‖xbar - y‖ ^ 2 + 2 * α * (R xbar - R y) ≤
      ‖x - y‖ ^ 2 - ‖xbar - x‖ ^ 2 + 2 * α * ⟪v, y - xbar⟫_ℝ := by
  intro xbar
  have hopt := euclidProx_optimality hX_ne hX_closed hX_conv hR_conv hR_cont hα (x - α • v) hy
  change R xbar - R y ≤ (1 / α) * ⟪xbar - (x - α • v), y - xbar⟫_ℝ at hopt
  have hmul := mul_le_mul_of_nonneg_left hopt (show (0 : ℝ) ≤ 2 * α by positivity)
  have hcancel : (2 * α) * ((1 / α) * ⟪xbar - (x - α • v), y - xbar⟫_ℝ) =
      2 * ⟪xbar - (x - α • v), y - xbar⟫_ℝ := by
    field_simp [hα.ne']
  rw [hcancel] at hmul
  have hsplit : ⟪xbar - (x - α • v), y - xbar⟫_ℝ =
      ⟪xbar - x, y - xbar⟫_ℝ + α * ⟪v, y - xbar⟫_ℝ := by
    rw [show xbar - (x - α • v) = (xbar - x) + α • v by abel, inner_add_left, real_inner_smul_left]
  have hpol : ‖x - y‖ ^ 2 =
      ‖xbar - x‖ ^ 2 + 2 * ⟪xbar - x, y - xbar⟫_ℝ + ‖xbar - y‖ ^ 2 := by
    rw [show x - y = (x - xbar) + (xbar - y) by abel, norm_add_sq_real (x - xbar) (xbar - y),
      norm_sub_rev x xbar, show x - xbar = -(xbar - x) by abel, inner_neg_left,
      show xbar - y = -(y - xbar) by abel, inner_neg_right, neg_neg]
  linarith

/-- One-step proximal displacement bound when `R` is `L_R`-Lipschitz on `X` and `x ∈ X`:
`‖euclidProx R X α (x - α • v) - x‖ ≤ α * (‖v‖ + 2 * L_R)`. -/
theorem norm_euclidProx_sub_le_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {R : E → ℝ} {X : Set E} {L_R : ℝ≥0} {α : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hR_conv : ConvexOn ℝ X R)
    (hR_lip : LipschitzOnWith L_R R X) (hα : 0 < α) {x : E} (hx : x ∈ X) (v : E) :
    ‖euclidProx R X α (x - α • v) - x‖ ≤ α * (‖v‖ + 2 * (L_R : ℝ)) := by
  have hX_ne : X.Nonempty := ⟨x, hx⟩
  have hR_cont : ContinuousOn R X := hR_lip.continuousOn
  have hnonexp := (lipschitzWith_euclidProx hX_ne hX_closed hX_conv hR_conv hR_cont
    hα).dist_le_mul (x - α • v) x
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_of_nonneg hα.le] at hnonexp
  have hh := isProxConvexAtOn_coe hX_ne hX_closed hX_conv hR_conv hR_cont hα
  have hp₀_mem : euclidProx R X α x ∈
      PaperLib.VariationalAnalysis.proxSetOn (fun y ↦ (R y : EReal)) X α.toNNReal x :=
    hh.proxOn_mem_proxSetOn (Set.mem_univ x)
  have hp₀_X : euclidProx R X α x ∈ X :=
    euclidProx_mem hX_ne hX_closed hX_conv hR_conv hR_cont hα x
  have hstep₀ := PaperLib.VariationalAnalysis.norm_sub_le_of_mem_proxSetOn_lipschitzOn
    (Real.toNNReal_pos.mpr hα) (fun _ ↦ EReal.coe_ne_bot _) hx (EReal.coe_ne_top (R x))
    hp₀_mem L_R.2 (by
      rw [EReal.toReal_coe, EReal.toReal_coe, ← dist_eq_norm, dist_comm (euclidProx R X α x) x]
      exact sub_le_iff_le_add'.mpr (hR_lip.le_add_mul hx hp₀_X))
  rw [Real.coe_toNNReal α hα.le] at hstep₀
  calc
    ‖euclidProx R X α (x - α • v) - x‖
        ≤ ‖euclidProx R X α (x - α • v) - euclidProx R X α x‖ +
            ‖euclidProx R X α x - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ α * ‖v‖ + 2 * α * (L_R : ℝ) := add_le_add hnonexp hstep₀
    _ = α * (‖v‖ + 2 * (L_R : ℝ)) := by ring

/-- Every finite-valued convex function `R : E → ℝ` on a finite-dimensional real normed space is
globally Lipschitz on any compact convex subset `X`. -/
theorem exists_lipschitzOnWith_of_convexOn_univ_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) {R : E → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    ∃ L_R : ℝ≥0, LipschitzOnWith L_R R X := by
  classical
  have hloc := hR.locallyLipschitz
  have hball : ∀ x : E, ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K R (Metric.ball x r) := fun x ↦ by
    obtain ⟨K, U, hU, hK⟩ := hloc x
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨K, r, hr, hK.mono hrU⟩
  choose K_of r_of hr_pos hLip_of using hball
  obtain ⟨s, hs_cov⟩ := hX_comp.elim_finite_subcover
    (fun x : X ↦ Metric.ball x.1 (r_of x.1 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos x))⟩)
  refine ⟨s.sup (fun i : X ↦ K_of i.1), hX_conv.lipschitzOnWith_of_finite_closed_cover
    (fun i : s ↦ Metric.closedBall i.1.1 (r_of i.1.1 / 2))
    (fun _ ↦ Metric.isClosed_closedBall) ?_ fun i ↦ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hs_cov hx)
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.ball_subset_closedBall hxy⟩
  · have hsub : X ∩ Metric.closedBall i.1.1 (r_of i.1.1 / 2) ⊆ Metric.ball i.1.1 (r_of i.1.1) :=
      Set.inter_subset_right.trans
        (Metric.closedBall_subset_ball (half_lt_self (hr_pos i.1.1)))
    exact ((hLip_of i.1.1).mono hsub).weaken (Finset.le_sup (f := fun j : X ↦ K_of j.1) i.2)

end EuclidProx

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Active witness evaluating `Optimization.euclidProx` on the closed unit box
`{x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc 0 1}` with `R = 0` and step size `α = 1`,
projecting `(2, -1)` to `(1, 0)`. -/
theorem euclidProx_unitBox_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Set.Icc 0 1}
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    euclidProx (fun _ ↦ (0 : ℝ)) X 1 z = WithLp.toLp 2 ![1, 0] := by
  intro X z
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hpX : p ∈ X := fun i ↦ by fin_cases i <;> simp [p]
  have hX_ne : X.Nonempty := ⟨p, hpX⟩
  have hX_closed : IsClosed X := by
    have hpi : X = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Set.Icc 0 1 := by
      ext x; simp [X]
    rw [hpi]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)
  have hX_conv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab
  have hh := isProxConvexAtOn_coe hX_ne hX_closed hX_conv
    (convexOn_const 0 hX_conv) continuousOn_const one_pos
  have hmem :
      p ∈ PaperLib.VariationalAnalysis.proxSetOn (fun _ ↦ ((0 : ℝ) : EReal)) X (1 : ℝ≥0) z := by
    rw [PaperLib.VariationalAnalysis.mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
    intro y
    by_cases hyX : y ∈ X
    · rw [VariationalAnalysis.charIndicator_of_mem hpX,
        VariationalAnalysis.charIndicator_of_mem hyX]
      simp only [EReal.coe_zero, zero_add, add_zero, EReal.coe_le_coe_iff,
        dist_eq_norm, PiLp.norm_sq_eq_of_L2, NNReal.coe_one, mul_one, Fin.sum_univ_two]
      have hy0 := hyX 0
      have hy1 := hyX 1
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, p, z, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h0 : (1 : ℝ) ≤ (2 - y 0) ^ 2 := by nlinarith [hy0.1, hy0.2]
      have h1 : (1 : ℝ) ≤ (-1 - y 1) ^ 2 := by nlinarith [hy1.1, hy1.2]
      linarith
    · rw [VariationalAnalysis.charIndicator_of_notMem hyX]
      simp only [EReal.coe_zero, zero_add, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
  simpa only [euclidProx_def] using
    ((hh.eq_proxOn_iff_mem_proxSetOn (fun _ ↦ EReal.coe_ne_bot _)
      ⟨p, hpX, EReal.coe_ne_top _⟩ (Set.mem_univ z)).2
      (by simpa only [Real.toNNReal_one] using hmem)).symm

/-- Negative sharpness witness showing that removing convexity of `X` destroys uniqueness of the
constrained Moreau–Yosida resolvent: for `X = {-1, 1} ⊆ ℝ`, `proxSetOn 0 X 1 0 = {-1, 1}` is not
a subsingleton. -/
theorem not_subsingleton_proxSetOn_twoPoints :
    ¬ (PaperLib.VariationalAnalysis.proxSetOn (fun _ : ℝ ↦ (0 : EReal))
      ({-1, 1} : Set ℝ) 1 0).Subsingleton := by
  intro hsub
  have hmem : ∀ x ∈ ({-1, 1} : Set ℝ),
      x ∈ PaperLib.VariationalAnalysis.proxSetOn (fun _ : ℝ ↦ (0 : EReal))
        ({-1, 1} : Set ℝ) 1 0 := by
    intro x hx
    rw [PaperLib.VariationalAnalysis.mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
    intro y
    by_cases hy : y ∈ ({-1, 1} : Set ℝ)
    · rw [VariationalAnalysis.charIndicator_of_mem hx, VariationalAnalysis.charIndicator_of_mem hy]
      simp only [add_zero]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    · rw [VariationalAnalysis.charIndicator_of_notMem hy]
      simp only [zero_add, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
  have h1 : (1 : ℝ) ∈ PaperLib.VariationalAnalysis.proxSetOn (fun _ : ℝ ↦ (0 : EReal))
      ({-1, 1} : Set ℝ) 1 0 :=
    hmem 1 (by simp)
  have hm1 : (-1 : ℝ) ∈ PaperLib.VariationalAnalysis.proxSetOn (fun _ : ℝ ↦ (0 : EReal))
      ({-1, 1} : Set ℝ) 1 0 :=
    hmem (-1) (by simp)
  have heq := hsub hm1 h1
  norm_num at heq

end Witnesses

end Optimization

