/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Least Squares and Gauss–Newton Foundations

Coordinate-free foundations for nonlinear least-squares minimization
`f(v) = (1 / 2) * ‖r(v)‖ ^ 2` between real inner product and Hilbert spaces `E` and `F`, proved
under standard Lean axioms, covering the objective, gradient, Gauss–Newton normal operator,
sublevel sets, descent cosine, first- and second-order Fréchet calculus, segment descent and
residual Taylor bounds, Gauss–Newton step uniqueness via Lax–Milgram coercivity, descent-angle
bounds, and an explicit non-convergent undamped Gauss–Newton oscillation witness.

## Main definitions

* `PaperLib.Optimization.nlsObjective`, `PaperLib.Optimization.nlsLevelSet`,
  `PaperLib.Optimization.descentCosine`: nonlinear least-squares objective `(1 / 2) * ‖r(v)‖ ^ 2`,
  initial sublevel set, and descent cosine.
* `PaperLib.Optimization.nlsGrad`, `PaperLib.Optimization.nlsGaussNewtonOp`,
  `PaperLib.Optimization.nlsHessianOp`: Riesz gradient `(J v).adjoint (r v)`, Gauss–Newton normal
  operator `J.adjoint ∘L J`, and second-order Hessian operator on real Hilbert spaces.
* `PaperLib.Optimization.IsGaussNewtonStep`, `PaperLib.Optimization.nlsGaussNewtonStep`,
  `PaperLib.Optimization.gaussNewtonSeq`: Gauss–Newton normal-equation step predicate, selected
  step, and undamped Gauss–Newton iterate sequence.

## Main results

* `PaperLib.Optimization.hasFDerivAt_nlsObjective`,
  `PaperLib.Optimization.norm_fderiv_le_of_lipschitz`,
  `PaperLib.Optimization.norm_fderiv_le_of_lipschitzOn_ball`,
  `PaperLib.Optimization.hasLipschitzGrad_nlsObjective`,
  `PaperLib.Optimization.nlsObjective_add_le_of_lipschitzOn_segment`,
  `PaperLib.Optimization.norm_sub_add_fderiv_le_of_lipschitzOn_segment`,
  `PaperLib.Optimization.hasFDerivAt_nlsGrad`,
  `PaperLib.Optimization.tendsto_nlsGrad_zero_of_tendsto_residual_zero`: first- and second-order
  Fréchet calculus, `L`-smoothness, segment bounds, and zero-residual gradient convergence.
* `PaperLib.Optimization.existsUnique_isGaussNewtonStep`,
  `PaperLib.Optimization.inner_grad_eq_neg_norm_apply_sq`,
  `PaperLib.Optimization.inner_grad_le_neg_sq_mul_norm_sq`,
  `PaperLib.Optimization.inner_grad_lt_zero`,
  `PaperLib.Optimization.norm_grad_le_opNorm_mul_norm_apply`,
  `PaperLib.Optimization.norm_grad_le_opNorm_sq_mul_norm`,
  `PaperLib.Optimization.norm_step_le_of_coercive`,
  `PaperLib.Optimization.div_le_descentCosine_of_isGaussNewtonStep`: Lax–Milgram step existence and
  uniqueness, descent bounds, and condition-number angle lower bound.
* `PaperLib.Optimization.exists_gaussNewtonSeq_oscillates`: concrete smooth full-rank
  non-convergent undamped Gauss–Newton oscillation witness.

## References

* G. H. Golub and V. Pereyra, *The differentiation of pseudo-inverses and nonlinear least squares
  problems whose variables separate*, SIAM J. Numer. Anal. **10** (1973), 413–432,
  `doi:10.1137/0710036`.
* D. W. Marquardt, *An algorithm for least-squares estimation of nonlinear parameters*, J. Soc.
  Indust. Appl. Math. **11** (1963), 431–441, `doi:10.1137/0111030`.
* J. J. Moré, *The Levenberg–Marquardt algorithm: Implementation and theory*, in *Numerical
  Analysis*, Lecture Notes in Mathematics **630**, Springer, 1978, 105–116,
  `doi:10.1007/bfb0067700`.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  `doi:10.1137/1.9781611971484`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Core nonlinear least-squares definitions and APIs -/

section Objective

section Seminormed

variable {E F : Type*} [SeminormedAddCommGroup F]

/-- Nonlinear least-squares objective `(1 / 2) * ‖r v‖ ^ 2` associated with a residual map
`r : E → F`. -/
noncomputable def nlsObjective (r : E → F) (v : E) : ℝ :=
  (1 / 2 : ℝ) * ‖r v‖ ^ 2

/-- Defining formula for `PaperLib.Optimization.nlsObjective`. -/
theorem nlsObjective_def (r : E → F) (v : E) :
    nlsObjective r v = (1 / 2 : ℝ) * ‖r v‖ ^ 2 := by rfl

/-- The nonlinear least-squares objective is always nonnegative. -/
theorem nlsObjective_nonneg (r : E → F) (v : E) : 0 ≤ nlsObjective r v := by
  rw [nlsObjective_def]
  positivity

end Seminormed

section Normed

variable {E F : Type*} [NormedAddCommGroup F]

/-- The nonlinear least-squares objective vanishes at `v` if and only if `r v = 0`. -/
@[simp, grind =]
theorem nlsObjective_eq_zero_iff (r : E → F) (v : E) :
    nlsObjective r v = 0 ↔ r v = 0 := by
  rw [nlsObjective_def]
  constructor
  · intro h
    have hnorm : ‖r v‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)
  · intro h
    simp [h]

end Normed

section LevelSet

variable {E F : Type*} [SeminormedAddCommGroup F]

/-- Comparison of nonlinear least-squares objective values is equivalent to comparison of residual
norms. -/
theorem nlsObjective_le_iff_norm_le (r : E → F) (v w : E) :
    nlsObjective r v ≤ nlsObjective r w ↔ ‖r v‖ ≤ ‖r w‖ := by
  rw [nlsObjective_def, nlsObjective_def, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith

/-- Sublevel set `{v : E | nlsObjective r v ≤ nlsObjective r v₀}` of the nonlinear least-squares
objective determined by an initial point `v₀`. -/
def nlsLevelSet (r : E → F) (v₀ : E) : Set E :=
  {v : E | nlsObjective r v ≤ nlsObjective r v₀}

/-- Defining formula for `PaperLib.Optimization.nlsLevelSet`. -/
theorem nlsLevelSet_def (r : E → F) (v₀ : E) :
    nlsLevelSet r v₀ = {v : E | nlsObjective r v ≤ nlsObjective r v₀} := by rfl

/-- Membership in `nlsLevelSet r v₀` is equivalent to `nlsObjective r v ≤ nlsObjective r v₀`. -/
@[simp, grind =]
theorem mem_nlsLevelSet_iff (r : E → F) (v₀ v : E) :
    v ∈ nlsLevelSet r v₀ ↔ nlsObjective r v ≤ nlsObjective r v₀ := by rfl

/-- Membership in `nlsLevelSet r v₀` is equivalent to `‖r v‖ ≤ ‖r v₀‖`. -/
theorem mem_nlsLevelSet_iff_norm_le (r : E → F) (v₀ v : E) :
    v ∈ nlsLevelSet r v₀ ↔ ‖r v‖ ≤ ‖r v₀‖ := by
  rw [mem_nlsLevelSet_iff, nlsObjective_le_iff_norm_le]

/-- The anchor point `v₀` always belongs to its own nonlinear least-squares sublevel set. -/
theorem self_mem_nlsLevelSet (r : E → F) (v₀ : E) : v₀ ∈ nlsLevelSet r v₀ := by
  rw [mem_nlsLevelSet_iff]

end LevelSet

section DescentCosine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine of the angle between the negative gradient `-g` and a search direction `s`, defined by
`⟪-g, s⟫ / (‖g‖ * ‖s‖)`. -/
noncomputable def descentCosine (g s : E) : ℝ :=
  ⟪-g, s⟫ / (‖g‖ * ‖s‖)

/-- Defining formula for `PaperLib.Optimization.descentCosine`. -/
theorem descentCosine_def (g s : E) :
    descentCosine g s = ⟪-g, s⟫ / (‖g‖ * ‖s‖) := by rfl

/-- Multiplying `descentCosine g s` by `‖g‖ * ‖s‖` recovers `⟪-g, s⟫` for all `g s : E`. -/
@[simp, grind =]
theorem descentCosine_mul_norm_mul_norm (g s : E) :
    descentCosine g s * ‖g‖ * ‖s‖ = ⟪-g, s⟫ := by
  by_cases hg : g = 0
  · simp [hg, descentCosine_def]
  · by_cases hs : s = 0
    · simp [hs, descentCosine_def]
    · rw [descentCosine_def, mul_assoc, div_mul_cancel₀]
      exact mul_ne_zero (norm_ne_zero_iff.2 hg) (norm_ne_zero_iff.2 hs)

/-- The absolute value of `descentCosine g s` never exceeds `1`. -/
theorem abs_descentCosine_le_one (g s : E) : |descentCosine g s| ≤ 1 := by
  rw [descentCosine_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg s))]
  by_cases h : ‖g‖ * ‖s‖ = 0
  · rw [h, div_zero]
    exact zero_le_one
  · have hpos : 0 < ‖g‖ * ‖s‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg g) (norm_nonneg s))
      (Ne.symm h)
    rw [div_le_one hpos]
    simpa [norm_neg] using abs_real_inner_le_norm (-g) s

end DescentCosine

end Objective

section HilbertOperators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Nonlinear least-squares gradient `(J v).adjoint (r v)` on real Hilbert spaces `E` and `F`. -/
noncomputable def nlsGrad (r : E → F) (J : E → E →L[ℝ] F) (v : E) : E :=
  (J v).adjoint (r v)

/-- Defining formula for `PaperLib.Optimization.nlsGrad`. -/
theorem nlsGrad_def (r : E → F) (J : E → E →L[ℝ] F) (v : E) :
    nlsGrad r J v = (J v).adjoint (r v) := by rfl

/-- Adjoint identity for the nonlinear least-squares gradient:
`⟪nlsGrad r J v, u⟫ = ⟪r v, J v u⟫`. -/
@[simp, grind =]
theorem inner_nlsGrad_eq (r : E → F) (J : E → E →L[ℝ] F) (v u : E) :
    ⟪nlsGrad r J v, u⟫ = ⟪r v, J v u⟫ := by
  rw [nlsGrad_def, ContinuousLinearMap.adjoint_inner_left]

/-- Gauss–Newton normal operator `J.adjoint ∘L J` associated with a continuous linear operator
`J : E →L[ℝ] F` between real Hilbert spaces. -/
noncomputable def nlsGaussNewtonOp (J : E →L[ℝ] F) : E →L[ℝ] E :=
  J.adjoint.comp J

/-- Defining formula for `PaperLib.Optimization.nlsGaussNewtonOp`. -/
theorem nlsGaussNewtonOp_def (J : E →L[ℝ] F) :
    nlsGaussNewtonOp J = J.adjoint.comp J := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.nlsGaussNewtonOp`. -/
@[simp, grind =]
theorem nlsGaussNewtonOp_apply (J : E →L[ℝ] F) (u : E) :
    nlsGaussNewtonOp J u = J.adjoint (J u) := by rfl

/-- Bilinear form identity for the Gauss–Newton normal operator:
`⟪nlsGaussNewtonOp J u, w⟫ = ⟪J u, J w⟫`. -/
@[grind =]
theorem inner_nlsGaussNewtonOp (J : E →L[ℝ] F) (u w : E) :
    ⟪nlsGaussNewtonOp J u, w⟫ = ⟪J u, J w⟫ := by
  rw [nlsGaussNewtonOp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Symmetry of the Gauss–Newton normal operator with respect to the real inner product. -/
theorem inner_nlsGaussNewtonOp_symm (J : E →L[ℝ] F) (u w : E) :
    ⟪nlsGaussNewtonOp J u, w⟫ = ⟪u, nlsGaussNewtonOp J w⟫ := by
  rw [inner_nlsGaussNewtonOp, real_inner_comm (nlsGaussNewtonOp J w) u, inner_nlsGaussNewtonOp,
    real_inner_comm]

/-- Quadratic form identity for the Gauss–Newton normal operator:
`⟪nlsGaussNewtonOp J u, u⟫ = ‖J u‖ ^ 2`. -/
@[grind =]
theorem inner_nlsGaussNewtonOp_self_eq_norm_sq (J : E →L[ℝ] F) (u : E) :
    ⟪nlsGaussNewtonOp J u, u⟫ = ‖J u‖ ^ 2 := by
  rw [inner_nlsGaussNewtonOp, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of the Gauss–Newton normal operator. -/
theorem inner_nlsGaussNewtonOp_self_nonneg (J : E →L[ℝ] F) (u : E) :
    0 ≤ ⟪nlsGaussNewtonOp J u, u⟫ := by
  rw [inner_nlsGaussNewtonOp_self_eq_norm_sq]
  exact sq_nonneg _

end HilbertOperators

/-! ### First- and second-order calculus and smoothness -/

section Calculus

section LipschitzNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `r : E → F` has Fréchet derivative `J v` at `v` and is `L_r`-Lipschitz on the open ball
`Metric.ball v δ` (`0 < δ`) with `0 ≤ L_r`, then `‖J v‖ ≤ L_r`. -/
theorem norm_fderiv_le_of_lipschitzOn_ball {r : E → F} {J : E → E →L[ℝ] F} {v : E}
    {L_r δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L_r) (hr : HasFDerivAt r (J v) v)
    (hlip : ∀ x ∈ Metric.ball v δ, ∀ y ∈ Metric.ball v δ, ‖r x - r y‖ ≤ L_r * ‖x - y‖) :
    ‖J v‖ ≤ L_r := by
  refine hr.le_of_lip' hL ?_
  filter_upwards [Metric.ball_mem_nhds v hδ] with x hx
  exact hlip x hx v (Metric.mem_ball_self hδ)

/-- If `r : E → F` has Fréchet derivative `J v` at `v` and is globally `L_r`-Lipschitz with
`0 ≤ L_r`, then `‖J v‖ ≤ L_r`. -/
theorem norm_fderiv_le_of_lipschitz {r : E → F} {J : E → E →L[ℝ] F} {v : E} {L_r : ℝ}
    (hL : 0 ≤ L_r) (hr : HasFDerivAt r (J v) v)
    (hlip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖) : ‖J v‖ ≤ L_r :=
  norm_fderiv_le_of_lipschitzOn_ball zero_lt_one hL hr fun x _ y _ ↦ hlip x y

end LipschitzNorm

section SegmentTaylor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma hasDerivAt_segment_path (v s : E) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ v + τ • s) s t := by
  simpa using ((hasDerivAt_id t).smul_const s).const_add v

/-- Residual first-order Taylor bound along a segment: if `r` is Fréchet differentiable with
derivative `J` along `[v, v + s]` and `‖J (v + t • s) - J v‖ ≤ L_J * (t * ‖s‖)` for all
`t ∈ [0, 1]`, then `‖r (v + s) - (r v + J v s)‖ ≤ (L_J / 2) * ‖s‖ ^ 2`. -/
theorem norm_sub_add_fderiv_le_of_lipschitzOn_segment {r : E → F} {J : E → E →L[ℝ] F}
    {v s : E} {L_J : ℝ}
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt r (J (v + t • s)) (v + t • s))
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ‖J (v + t • s) - J v‖ ≤ L_J * (t * ‖s‖)) :
    ‖r (v + s) - (r v + J v s)‖ ≤ (L_J / 2) * ‖s‖ ^ 2 := by
  set e : F := r (v + s) - (r v + J v s)
  have hinner_le : ∀ w : F, ‖w‖ ≤ 1 → ⟪w, e⟫ ≤ (L_J / 2) * ‖s‖ ^ 2 := by
    intro w hw
    let φ : ℝ → ℝ := fun t ↦
      ⟪w, r (v + t • s) - r v - t • J v s⟫ - (L_J / 2) * t ^ 2 * ‖s‖ ^ 2
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (⟪w, (J (v + t • s) - J v) s⟫ - L_J * t * ‖s‖ ^ 2) t := by
      intro t ht
      have h1 : HasDerivAt (fun τ : ℝ ↦ r (v + τ • s)) (J (v + t • s) s) t :=
        (hr t ht).comp_hasDerivAt t (hasDerivAt_segment_path v s t)
      have h2 : HasDerivAt (fun τ : ℝ ↦ r (v + τ • s) - r v - τ • J v s)
          ((J (v + t • s) - J v) s) t := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ τ • J v s) (J v s) t := by
          simpa using (hasDerivAt_id t).smul_const (J v s)
        simpa [Pi.sub_def, sub_apply] using (h1.sub_const (r v)).sub hlin
      have h3 : HasDerivAt (fun τ : ℝ ↦ ⟪w, r (v + τ • s) - r v - τ • J v s⟫)
          ⟪w, (J (v + t • s) - J v) s⟫ t := by
        simpa using (hasDerivAt_const t w).inner ℝ h2
      have h4 : HasDerivAt (fun τ : ℝ ↦ (L_J / 2) * τ ^ 2 * ‖s‖ ^ 2) (L_J * t * ‖s‖ ^ 2) t := by
        have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t)
        have hmul := ((hpow.const_mul (L_J / 2)).mul_const (‖s‖ ^ 2))
        convert hmul using 1
        ring
      exact h3.sub h4
    have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    have hanti : AntitoneOn φ (Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1) hcont
        (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hcs : ⟪w, (J (v + t • s) - J v) s⟫ ≤ ‖w‖ * ‖(J (v + t • s) - J v) s‖ :=
        real_inner_le_norm w _
      have hop : ‖(J (v + t • s) - J v) s‖ ≤ ‖J (v + t • s) - J v‖ * ‖s‖ :=
        ContinuousLinearMap.le_opNorm _ s
      have hstep : ‖(J (v + t • s) - J v) s‖ ≤ L_J * t * ‖s‖ ^ 2 := by
        calc
          ‖(J (v + t • s) - J v) s‖ ≤ ‖J (v + t • s) - J v‖ * ‖s‖ := hop
          _ ≤ (L_J * (t * ‖s‖)) * ‖s‖ :=
            mul_le_mul_of_nonneg_right (hJ t ht_mem) (norm_nonneg s)
          _ = L_J * t * ‖s‖ ^ 2 := by ring
      have hnonneg : 0 ≤ ‖(J (v + t • s) - J v) s‖ := norm_nonneg _
      have hmul : ‖w‖ * ‖(J (v + t • s) - J v) s‖ ≤ 1 * ‖(J (v + t • s) - J v) s‖ :=
        mul_le_mul_of_nonneg_right hw hnonneg
      linarith
    have h10 : φ 1 ≤ φ 0 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      zero_le_one
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = ⟪w, e⟫ - (L_J / 2) * ‖s‖ ^ 2 := by
      simp [φ, e, sub_sub]
    linarith
  by_cases he : e = 0
  · rw [he, norm_zero]
    have h0 := hinner_le 0 (by simp)
    simpa [he] using h0
  · have hpos : 0 < ‖e‖ := norm_pos_iff.2 he
    have hw : ‖‖e‖⁻¹ • e‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hbound := hinner_le (‖e‖⁻¹ • e) hw
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul] at hbound
    exact hbound

end SegmentTaylor

section HilbertCalculus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Fréchet derivative of the nonlinear least-squares objective: if `HasFDerivAt r (J v) v`, then
`HasFDerivAt (nlsObjective r) (innerSL ℝ (nlsGrad r J v)) v`. -/
theorem hasFDerivAt_nlsObjective {r : E → F} {J : E → E →L[ℝ] F} {v : E}
    (hr : HasFDerivAt r (J v) v) :
    HasFDerivAt (nlsObjective r) (innerSL ℝ (nlsGrad r J v)) v := by
  have hsq : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) • ‖r x‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (r v)).comp (J v))) v :=
    hr.norm_sq.const_smul (1 / 2 : ℝ)
  have hfun : (fun x : E ↦ (1 / 2 : ℝ) • ‖r x‖ ^ 2) = nlsObjective r := by
    ext x
    simp [nlsObjective_def]
  rw [hfun] at hsq
  refine hsq.congr_fderiv ?_
  ext u
  simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_nlsGrad_eq]

/-- Global `L`-smoothness of the nonlinear least-squares objective: if `‖r v‖ ≤ ω`, `r` has
Fréchet derivative `J` everywhere, `r` is `L_r`-Lipschitz, and `J` is `L_J`-Lipschitz, then
`nlsObjective r` has `(L_r ^ 2 + ω * L_J)`-Lipschitz gradient `nlsGrad r J`. -/
theorem hasLipschitzGrad_nlsObjective {r : E → F} {J : E → E →L[ℝ] F} {ω L_r L_J : ℝ}
    (hω : 0 ≤ ω) (hLr : 0 ≤ L_r) (hLJ : 0 ≤ L_J)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖) :
    TauCeti.HasLipschitzGrad (L_r ^ 2 + ω * L_J) (nlsObjective r) (nlsGrad r J) := by
  refine ⟨by positivity, fun v ↦ hasFDerivAt_nlsObjective (hr_deriv v), fun x y ↦ ?_⟩
  have hJx : ‖J x‖ ≤ L_r := norm_fderiv_le_of_lipschitz hLr (hr_deriv x) hr_lip
  have hsplit : nlsGrad r J x - nlsGrad r J y =
      (J x).adjoint (r x - r y) + (J x - J y).adjoint (r y) := by
    simp only [nlsGrad_def, map_sub, sub_apply]
    abel
  rw [hsplit]
  calc
    ‖(J x).adjoint (r x - r y) + (J x - J y).adjoint (r y)‖
        ≤ ‖(J x).adjoint (r x - r y)‖ + ‖(J x - J y).adjoint (r y)‖ := norm_add_le _ _
    _ ≤ ‖(J x).adjoint‖ * ‖r x - r y‖ + ‖(J x - J y).adjoint‖ * ‖r y‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ = ‖J x‖ * ‖r x - r y‖ + ‖J x - J y‖ * ‖r y‖ := by
      simp only [LinearIsometryEquiv.norm_map]
    _ ≤ L_r * (L_r * ‖x - y‖) + (L_J * ‖x - y‖) * ω :=
      add_le_add
        (mul_le_mul hJx (hr_lip x y) (norm_nonneg _) hLr)
        (mul_le_mul (hJ_lip x y) (hr_bdd y) (norm_nonneg _)
          (mul_nonneg hLJ (norm_nonneg _)))
    _ = (L_r ^ 2 + ω * L_J) * ‖x - y‖ := by ring

/-- Segment descent lemma for the nonlinear least-squares objective: if `r` is Fréchet
differentiable along `[v, v + s]` and `‖nlsGrad r J (v + t • s) - nlsGrad r J v‖ ≤ L_g * (t * ‖s‖)`
for all `t ∈ [0, 1]`, then
`nlsObjective r (v + s) ≤ nlsObjective r v + ⟪nlsGrad r J v, s⟫ + (L_g / 2) * ‖s‖ ^ 2`. -/
theorem nlsObjective_add_le_of_lipschitzOn_segment {r : E → F} {J : E → E →L[ℝ] F}
    {v s : E} {L_g : ℝ}
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt r (J (v + t • s)) (v + t • s))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖nlsGrad r J (v + t • s) - nlsGrad r J v‖ ≤ L_g * (t * ‖s‖)) :
    nlsObjective r (v + s) ≤ nlsObjective r v + ⟪nlsGrad r J v, s⟫ + (L_g / 2) * ‖s‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦
    nlsObjective r (v + t • s) - nlsObjective r v - t * ⟪nlsGrad r J v, s⟫ -
      (L_g / 2) * t ^ 2 * ‖s‖ ^ 2
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (⟪nlsGrad r J (v + t • s) - nlsGrad r J v, s⟫ - L_g * t * ‖s‖ ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun τ : ℝ ↦ nlsObjective r (v + τ • s))
        ⟪nlsGrad r J (v + t • s), s⟫ t := by
      have hd := (hasFDerivAt_nlsObjective (hr t ht)).comp_hasDerivAt t
        (hasDerivAt_segment_path v s t)
      simpa only [Function.comp_def, innerSL_apply_apply] using hd
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪nlsGrad r J v, s⟫) ⟪nlsGrad r J v, s⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪nlsGrad r J v, s⟫
    have h3 : HasDerivAt (fun τ : ℝ ↦ (L_g / 2) * τ ^ 2 * ‖s‖ ^ 2) (L_g * t * ‖s‖ ^ 2) t := by
      have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t)
      have hmul := ((hpow.const_mul (L_g / 2)).mul_const (‖s‖ ^ 2))
      convert hmul using 1
      ring
    have hsub := ((h1.sub_const (nlsObjective r v)).sub h2).sub h3
    convert hsub using 1
    rw [inner_sub_left]
  have hcont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn ψ (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hcs : ⟪nlsGrad r J (v + t • s) - nlsGrad r J v, s⟫ ≤
        ‖nlsGrad r J (v + t • s) - nlsGrad r J v‖ * ‖s‖ :=
      real_inner_le_norm _ s
    have hstep : ‖nlsGrad r J (v + t • s) - nlsGrad r J v‖ * ‖s‖ ≤ L_g * t * ‖s‖ ^ 2 := by
      calc
        ‖nlsGrad r J (v + t • s) - nlsGrad r J v‖ * ‖s‖
            ≤ (L_g * (t * ‖s‖)) * ‖s‖ :=
          mul_le_mul_of_nonneg_right (hg t ht_mem) (norm_nonneg s)
        _ = L_g * t * ‖s‖ ^ 2 := by ring
    linarith
  have h10 : ψ 1 ≤ ψ 0 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = nlsObjective r (v + s) - nlsObjective r v - ⟪nlsGrad r J v, s⟫ -
      (L_g / 2) * ‖s‖ ^ 2 := by
    simp [ψ]
  linarith

/-- Second-order Hessian operator of the nonlinear least-squares objective associated with a
Jacobian `J : E →L[ℝ] F`, second derivative `H_r : E →L[ℝ] E →L[ℝ] F`, and residual `r₀ : F`:
its bilinear form satisfies `⟪nlsHessianOp J H_r r₀ u, w⟫ = ⟪J u, J w⟫ + ⟪r₀, H_r u w⟫`. -/
noncomputable def nlsHessianOp (J : E →L[ℝ] F) (H_r : E →L[ℝ] E →L[ℝ] F) (r₀ : F) :
    E →L[ℝ] E :=
  nlsGaussNewtonOp J +
    InnerProductSpace.continuousLinearMapOfBilin
      ((ContinuousLinearMap.compL ℝ E F ℝ (innerSL ℝ r₀)).comp H_r)

/-- Defining formula for `PaperLib.Optimization.nlsHessianOp`. -/
theorem nlsHessianOp_def (J : E →L[ℝ] F) (H_r : E →L[ℝ] E →L[ℝ] F) (r₀ : F) :
    nlsHessianOp J H_r r₀ =
      nlsGaussNewtonOp J +
        InnerProductSpace.continuousLinearMapOfBilin
          ((ContinuousLinearMap.compL ℝ E F ℝ (innerSL ℝ r₀)).comp H_r) := by rfl

/-- Bilinear form identity for the nonlinear least-squares Hessian operator:
`⟪nlsHessianOp J H_r r₀ u, w⟫ = ⟪J u, J w⟫ + ⟪r₀, H_r u w⟫`. -/
@[simp, grind =]
theorem inner_nlsHessianOp (J : E →L[ℝ] F) (H_r : E →L[ℝ] E →L[ℝ] F) (r₀ : F) (u w : E) :
    ⟪nlsHessianOp J H_r r₀ u, w⟫ = ⟪J u, J w⟫ + ⟪r₀, H_r u w⟫ := by
  rw [nlsHessianOp_def, add_apply, inner_add_left, inner_nlsGaussNewtonOp,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, innerSL_apply_apply]

/-- Fréchet derivative of the nonlinear least-squares gradient: if `HasFDerivAt r (J v) v` and
`HasFDerivAt J H_r v`, then `HasFDerivAt (nlsGrad r J) (nlsHessianOp (J v) H_r (r v)) v`. -/
theorem hasFDerivAt_nlsGrad {r : E → F} {J : E → E →L[ℝ] F} {H_r : E →L[ℝ] E →L[ℝ] F} {v : E}
    (hr : HasFDerivAt r (J v) v) (hJ : HasFDerivAt J H_r v) :
    HasFDerivAt (nlsGrad r J) (nlsHessianOp (J v) H_r (r v)) v := by
  let adjCLM : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hJadj : HasFDerivAt (fun x : E ↦ (J x).adjoint) (adjCLM.comp H_r) v :=
    adjCLM.hasFDerivAt.comp v hJ
  have heval : HasFDerivAt (fun x : E ↦ (J x).adjoint (r x))
      ((ContinuousLinearMap.id ℝ (F →L[ℝ] E)).precompR E (J v).adjoint (J v) +
        (ContinuousLinearMap.id ℝ (F →L[ℝ] E)).precompL E (adjCLM.comp H_r) (r v)) v :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] E)).hasFDerivAt_of_bilinear hJadj hr
  have hfun : (fun x : E ↦ (J x).adjoint (r x)) = nlsGrad r J := by
    ext x
    rw [nlsGrad_def]
  rw [hfun] at heval
  refine heval.congr_fderiv ?_
  ext u
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [add_apply, inner_add_left, inner_nlsHessianOp]
  have h1 : ⟪(ContinuousLinearMap.id ℝ (F →L[ℝ] E)).precompR E (J v).adjoint (J v) u, w⟫ =
      ⟪J v u, J v w⟫ := by
    simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪(ContinuousLinearMap.id ℝ (F →L[ℝ] E)).precompL E (adjCLM.comp H_r) (r v) u, w⟫ =
      ⟪r v, H_r u w⟫ := by
    simp [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply, adjCLM,
      ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2]

/-- Zero-residual convergence: if `r (v k) → 0` and the Jacobian norms `‖J (v k)‖` remain
uniformly bounded, then `nlsGrad r J (v k) → 0`. -/
theorem tendsto_nlsGrad_zero_of_tendsto_residual_zero {r : E → F} {J : E → E →L[ℝ] F}
    {v : ℕ → E} (hr : Tendsto (fun k : ℕ ↦ r (v k)) atTop (𝓝 0))
    (hJ : ∃ C : ℝ, ∀ k : ℕ, ‖J (v k)‖ ≤ C) :
    Tendsto (fun k : ℕ ↦ nlsGrad r J (v k)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hJ
  have hnorm_r : Tendsto (fun k : ℕ ↦ ‖r (v k)‖) atTop (𝓝 0) := by
    simpa using hr.norm
  have hupper : Tendsto (fun k : ℕ ↦ max C 0 * ‖r (v k)‖) atTop (𝓝 0) := by
    simpa using hnorm_r.const_mul (max C 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hupper
  calc
    ‖nlsGrad r J (v k)‖ = ‖(J (v k)).adjoint (r (v k))‖ := by rw [nlsGrad_def]
    _ ≤ ‖(J (v k)).adjoint‖ * ‖r (v k)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖J (v k)‖ * ‖r (v k)‖ := by simp only [LinearIsometryEquiv.norm_map]
    _ ≤ max C 0 * ‖r (v k)‖ :=
      mul_le_mul_of_nonneg_right ((hC k).trans (le_max_left C 0)) (norm_nonneg _)

end HilbertCalculus

end Calculus

/-! ### Gauss–Newton step, coercivity, descent angle, and oscillation witness -/

section GaussNewton

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Predicate characterizing a Gauss–Newton step `s : E` for Jacobian `J : E →L[ℝ] F` and residual
`r : F`: `nlsGaussNewtonOp J s = -J.adjoint r`. -/
def IsGaussNewtonStep (J : E →L[ℝ] F) (r : F) (s : E) : Prop :=
  nlsGaussNewtonOp J s = -J.adjoint r

/-- Defining formula for `PaperLib.Optimization.IsGaussNewtonStep`. -/
theorem isGaussNewtonStep_def (J : E →L[ℝ] F) (r : F) (s : E) :
    IsGaussNewtonStep J r s = (nlsGaussNewtonOp J s = -J.adjoint r) := by rfl

/-- Characterization of `PaperLib.Optimization.IsGaussNewtonStep` as the normal equation
`nlsGaussNewtonOp J s = -J.adjoint r`. -/
@[simp, grind =]
theorem isGaussNewtonStep_iff (J : E →L[ℝ] F) (r : F) (s : E) :
    IsGaussNewtonStep J r s ↔ nlsGaussNewtonOp J s = -J.adjoint r := by rfl

/-- Existence and uniqueness of the Gauss–Newton step when `J` is bounded below by `ν > 0`
(`∀ z, ν * ‖z‖ ≤ ‖J z‖`), proved via the Lax–Milgram theorem. -/
theorem existsUnique_isGaussNewtonStep {J : E →L[ℝ] F} {r : F} {ν : ℝ}
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) :
    ∃! s : E, IsGaussNewtonStep J r s := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ (E := E)).comp (nlsGaussNewtonOp J)
  have hB_apply : ∀ u w : E, B u w = ⟪J u, J w⟫ := fun u w ↦ by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_nlsGaussNewtonOp]
  have hcoerc : IsCoercive B := by
    refine ⟨ν ^ 2, sq_pos_of_pos hν, fun u ↦ ?_⟩
    rw [hB_apply, real_inner_self_eq_norm_sq]
    have hu := hJ u
    have hsq : (ν * ‖u‖) ^ 2 ≤ ‖J u‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hν.le (norm_nonneg u)) hu 2
    nlinarith
  let e : E ≃L[ℝ] E := hcoerc.continuousLinearEquivOfBilin
  have he_eq : ∀ u : E, e u = nlsGaussNewtonOp J u := fun u ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [hcoerc.continuousLinearEquivOfBilin_apply, hB_apply, inner_nlsGaussNewtonOp]
  refine ⟨e.symm (-J.adjoint r), ?_, ?_⟩
  · dsimp only
    rw [isGaussNewtonStep_iff, ← he_eq]
    exact e.apply_symm_apply (-J.adjoint r)
  · intro s hs
    rw [isGaussNewtonStep_iff, ← he_eq] at hs
    calc
      s = e.symm (e s) := (e.symm_apply_apply s).symm
      _ = e.symm (-J.adjoint r) := congrArg e.symm hs

/-- Selected Gauss–Newton step solving `nlsGaussNewtonOp J s = -J.adjoint r`, defaulting to `0`
when no solution exists. -/
noncomputable def nlsGaussNewtonStep (J : E →L[ℝ] F) (r : F) : E := by
  classical
  exact if h : ∃ s : E, IsGaussNewtonStep J r s then h.choose else 0

/-- Defining formula for `PaperLib.Optimization.nlsGaussNewtonStep`. -/
theorem nlsGaussNewtonStep_def (J : E →L[ℝ] F) (r : F) :
    nlsGaussNewtonStep J r =
      @dite E (∃ s : E, IsGaussNewtonStep J r s) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- When a Gauss–Newton step exists, `nlsGaussNewtonStep J r` equals the witness `h.choose`. -/
theorem nlsGaussNewtonStep_eq_choose {J : E →L[ℝ] F} {r : F}
    (h : ∃ s : E, IsGaussNewtonStep J r s) :
    nlsGaussNewtonStep J r = h.choose := by
  rw [nlsGaussNewtonStep_def, dite_eq_left h]

/-- When no Gauss–Newton step exists, `nlsGaussNewtonStep J r` defaults to `0`. -/
theorem nlsGaussNewtonStep_of_not_exists {J : E →L[ℝ] F} {r : F}
    (h : ¬ ∃ s : E, IsGaussNewtonStep J r s) :
    nlsGaussNewtonStep J r = 0 := by
  rw [nlsGaussNewtonStep_def, dite_eq_right h]

/-- Under coercivity `∀ z, ν * ‖z‖ ≤ ‖J z‖` (`0 < ν`), `nlsGaussNewtonStep J r` satisfies the
Gauss–Newton normal equation. -/
theorem isGaussNewtonStep_nlsGaussNewtonStep {J : E →L[ℝ] F} {r : F} {ν : ℝ}
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) :
    IsGaussNewtonStep J r (nlsGaussNewtonStep J r) := by
  have hex : ∃ s : E, IsGaussNewtonStep J r s := (existsUnique_isGaussNewtonStep hν hJ).exists
  rw [nlsGaussNewtonStep_eq_choose hex]
  exact hex.choose_spec

/-- Under coercivity `∀ z, ν * ‖z‖ ≤ ‖J z‖` (`0 < ν`), any solution `s` of the Gauss–Newton normal
equation equals `nlsGaussNewtonStep J r`. -/
theorem eq_nlsGaussNewtonStep_of_isGaussNewtonStep {J : E →L[ℝ] F} {r : F} {s : E} {ν : ℝ}
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) (hs : IsGaussNewtonStep J r s) :
    s = nlsGaussNewtonStep J r :=
  (existsUnique_isGaussNewtonStep hν hJ).unique hs (isGaussNewtonStep_nlsGaussNewtonStep hν hJ)

/-- At a stationary point (`J.adjoint r = 0`) under coercivity `∀ z, ν * ‖z‖ ≤ ‖J z‖` (`0 < ν`),
the Gauss–Newton step vanishes. -/
theorem nlsGaussNewtonStep_eq_zero_of_grad_eq_zero {J : E →L[ℝ] F} {r : F} {ν : ℝ}
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) (hg : J.adjoint r = 0) :
    nlsGaussNewtonStep J r = 0 := by
  symm
  refine eq_nlsGaussNewtonStep_of_isGaussNewtonStep hν hJ ?_
  rw [isGaussNewtonStep_iff, map_zero, hg, neg_zero]

/-- Directional derivative identity along a Gauss–Newton step:
`⟪J.adjoint r, s⟫ = -‖J s‖ ^ 2`. -/
theorem inner_grad_eq_neg_norm_apply_sq {J : E →L[ℝ] F} {r : F} {s : E}
    (hs : IsGaussNewtonStep J r s) :
    ⟪J.adjoint r, s⟫ = -‖J s‖ ^ 2 := by
  rw [isGaussNewtonStep_iff] at hs
  have hneg : J.adjoint r = -nlsGaussNewtonOp J s := by
    rw [hs, neg_neg]
  rw [hneg, inner_neg_left, inner_nlsGaussNewtonOp_self_eq_norm_sq]

/-- Coercive descent bound along a Gauss–Newton step: if `0 ≤ ν` and `∀ z, ν * ‖z‖ ≤ ‖J z‖`, then
`⟪J.adjoint r, s⟫ ≤ -(ν ^ 2) * ‖s‖ ^ 2`. -/
theorem inner_grad_le_neg_sq_mul_norm_sq {J : E →L[ℝ] F} {r : F} {s : E} {ν : ℝ}
    (hν : 0 ≤ ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) (hs : IsGaussNewtonStep J r s) :
    ⟪J.adjoint r, s⟫ ≤ -(ν ^ 2) * ‖s‖ ^ 2 := by
  rw [inner_grad_eq_neg_norm_apply_sq hs]
  have hsq : (ν * ‖s‖) ^ 2 ≤ ‖J s‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hν (norm_nonneg s)) (hJ s) 2
  nlinarith

/-- Strict descent along a Gauss–Newton step at any non-stationary point under coercivity
`∀ z, ν * ‖z‖ ≤ ‖J z‖` (`0 < ν`). -/
theorem inner_grad_lt_zero {J : E →L[ℝ] F} {r : F} {s : E} {ν : ℝ}
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) (hg : J.adjoint r ≠ 0)
    (hs : IsGaussNewtonStep J r s) :
    ⟪J.adjoint r, s⟫ < 0 := by
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [isGaussNewtonStep_iff, h0, map_zero] at hs
    exact hg (neg_eq_zero.1 hs.symm)
  have hle := inner_grad_le_neg_sq_mul_norm_sq hν.le hJ hs
  have hpos : 0 < ν ^ 2 * ‖s‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos (norm_pos_iff.2 hs_ne))
  linarith

/-- Gradient norm bound by the operator norm of `J` and the linearized step `‖J s‖`:
`‖J.adjoint r‖ ≤ ‖J‖ * ‖J s‖`. -/
theorem norm_grad_le_opNorm_mul_norm_apply {J : E →L[ℝ] F} {r : F} {s : E}
    (hs : IsGaussNewtonStep J r s) :
    ‖J.adjoint r‖ ≤ ‖J‖ * ‖J s‖ := by
  rw [isGaussNewtonStep_iff] at hs
  have hneg : J.adjoint r = -J.adjoint (J s) := by
    simpa [nlsGaussNewtonOp_apply] using congrArg Neg.neg hs.symm
  rw [hneg, norm_neg]
  calc
    ‖J.adjoint (J s)‖ ≤ ‖J.adjoint‖ * ‖J s‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖J‖ * ‖J s‖ := by simp only [LinearIsometryEquiv.norm_map]

/-- Gradient norm bound by `‖J‖ ^ 2 * ‖s‖` along a Gauss–Newton step. -/
theorem norm_grad_le_opNorm_sq_mul_norm {J : E →L[ℝ] F} {r : F} {s : E}
    (hs : IsGaussNewtonStep J r s) :
    ‖J.adjoint r‖ ≤ ‖J‖ ^ 2 * ‖s‖ := by
  calc
    ‖J.adjoint r‖ ≤ ‖J‖ * ‖J s‖ := norm_grad_le_opNorm_mul_norm_apply hs
    _ ≤ ‖J‖ * (‖J‖ * ‖s‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J s) (norm_nonneg J)
    _ = ‖J‖ ^ 2 * ‖s‖ := by ring

/-- Coercive upper bound on the Gauss–Newton step norm: `‖s‖ ≤ ‖J.adjoint r‖ / ν ^ 2`. -/
theorem norm_step_le_of_coercive {J : E →L[ℝ] F} {r : F} {s : E} {ν : ℝ}
    (hν : 0 < ν) (hJ : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) (hs : IsGaussNewtonStep J r s) :
    ‖s‖ ≤ ‖J.adjoint r‖ / ν ^ 2 := by
  have h1 : ν ^ 2 * ‖s‖ ^ 2 ≤ ‖J.adjoint r‖ * ‖s‖ := by
    have hdesc := inner_grad_le_neg_sq_mul_norm_sq hν.le hJ hs
    have hcs : -⟪J.adjoint r, s⟫ ≤ ‖J.adjoint r‖ * ‖s‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-J.adjoint r) s
    linarith
  have h2 : ν ^ 2 * ‖s‖ ≤ ‖J.adjoint r‖ := by
    by_cases hs0 : ‖s‖ = 0
    · simp [hs0]
    · have hspos : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg s) (Ne.symm hs0)
      exact le_of_mul_le_mul_right (by nlinarith) hspos
  exact (le_div_iff₀' (sq_pos_of_pos hν)).2 h2

/-- Condition-number lower bound on the Gauss–Newton descent cosine: if `0 < ν`, `0 < L_r`,
`∀ z, ν * ‖z‖ ≤ ‖J z‖`, `‖J‖ ≤ L_r`, and `J.adjoint r ≠ 0`, then
`ν / L_r ≤ descentCosine (J.adjoint r) s`. -/
theorem div_le_descentCosine_of_isGaussNewtonStep {J : E →L[ℝ] F} {r : F} {s : E} {ν L_r : ℝ}
    (hν : 0 < ν) (hLr : 0 < L_r) (hJ_low : ∀ z : E, ν * ‖z‖ ≤ ‖J z‖) (hJ_up : ‖J‖ ≤ L_r)
    (hg : J.adjoint r ≠ 0) (hs : IsGaussNewtonStep J r s) :
    ν / L_r ≤ descentCosine (J.adjoint r) s := by
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [isGaussNewtonStep_iff, h0, map_zero] at hs
    exact hg (neg_eq_zero.1 hs.symm)
  have hden_pos : 0 < ‖J.adjoint r‖ * ‖s‖ :=
    mul_pos (norm_pos_iff.2 hg) (norm_pos_iff.2 hs_ne)
  rw [descentCosine_def, inner_neg_left, inner_grad_eq_neg_norm_apply_sq hs, neg_neg,
    div_le_div_iff₀ hLr hden_pos]
  have hgrad : ‖J.adjoint r‖ ≤ L_r * ‖J s‖ :=
    (norm_grad_le_opNorm_mul_norm_apply hs).trans
      (mul_le_mul_of_nonneg_right hJ_up (norm_nonneg _))
  have hmul := mul_le_mul hgrad (hJ_low s) (mul_nonneg hν.le (norm_nonneg s))
    (mul_nonneg hLr.le (norm_nonneg _))
  nlinarith

/-- Undamped Gauss–Newton iterate sequence starting at `v₀`:
`v_{k+1} = v_k + nlsGaussNewtonStep (J v_k) (r v_k)`. -/
noncomputable def gaussNewtonSeq (r : E → F) (J : E → E →L[ℝ] F) (v₀ : E) : ℕ → E
  | 0 => v₀
  | k + 1 =>
    let vk := gaussNewtonSeq r J v₀ k
    vk + nlsGaussNewtonStep (J vk) (r vk)

/-- Initial iterate of `PaperLib.Optimization.gaussNewtonSeq`. -/
@[simp, grind =]
theorem gaussNewtonSeq_zero (r : E → F) (J : E → E →L[ℝ] F) (v₀ : E) :
    gaussNewtonSeq r J v₀ 0 = v₀ := by rfl

/-- One-step recurrence for `PaperLib.Optimization.gaussNewtonSeq`. -/
@[simp, grind =]
theorem gaussNewtonSeq_succ (r : E → F) (J : E → E →L[ℝ] F) (v₀ : E) (k : ℕ) :
    gaussNewtonSeq r J v₀ (k + 1) =
      gaussNewtonSeq r J v₀ k +
        nlsGaussNewtonStep (J (gaussNewtonSeq r J v₀ k)) (r (gaussNewtonSeq r J v₀ k)) := by rfl

end GaussNewton

/-! ### Concrete undamped Gauss–Newton oscillation witness -/

section OscillationWitness

private noncomputable def oscResidual (v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos v + Real.pi, Real.sin v]

private noncomputable def oscDerivVec (v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin v, Real.cos v]

private noncomputable def oscJacobian (v : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (oscDerivVec v)

private lemma norm_oscDerivVec (v : ℝ) : ‖oscDerivVec v‖ = 1 := by
  have hsq : ‖oscDerivVec v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [oscDerivVec, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (oscDerivVec v)]

private lemma norm_oscResidual_le (v : ℝ) : ‖oscResidual v‖ ≤ Real.pi + 1 := by
  have hsplit : oscResidual v =
      WithLp.toLp 2 ![Real.pi, 0] + WithLp.toLp 2 ![Real.cos v, Real.sin v] := by
    ext i
    fin_cases i <;> simp [oscResidual, add_comm]
  rw [hsplit]
  have h1 : ‖(WithLp.toLp 2 ![Real.pi, 0] : EuclideanSpace ℝ (Fin 2))‖ = Real.pi := by
    have hsq : ‖(WithLp.toLp 2 ![Real.pi, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = Real.pi ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.pi, 0] : EuclideanSpace ℝ (Fin 2)), Real.pi_pos]
  have h2 : ‖(WithLp.toLp 2 ![Real.cos v, Real.sin v] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![Real.cos v, Real.sin v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos v, Real.sin v] : EuclideanSpace ℝ (Fin 2))]
  calc
    ‖(WithLp.toLp 2 ![Real.pi, 0] : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 ![Real.cos v, Real.sin v]‖
        ≤ ‖(WithLp.toLp 2 ![Real.pi, 0] : EuclideanSpace ℝ (Fin 2))‖ +
          ‖(WithLp.toLp 2 ![Real.cos v, Real.sin v] : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
    _ = Real.pi + 1 := by rw [h1, h2]

private lemma hasDerivAt_toLp_two {f g : ℝ → ℝ} {f' g' v : ℝ}
    (hf : HasDerivAt f f' v) (hg : HasDerivAt g g' v) :
    HasDerivAt (fun x : ℝ ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) v := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h := (hf.smul_const e₀).add (hg.smul_const e₁)
  have hfun : ((fun x : ℝ ↦ f x • e₀) + fun x : ℝ ↦ g x • e₁) =
      fun x : ℝ ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2)) := by
    ext x i
    fin_cases i <;> simp [e₀, e₁]
  have hval : f' • e₀ + g' • e₁ = (WithLp.toLp 2 ![f', g'] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  rwa [hfun, hval] at h

private lemma hasFDerivAt_oscResidual (v : ℝ) : HasFDerivAt oscResidual (oscJacobian v) v := by
  have hd : HasDerivAt oscResidual (oscDerivVec v) v :=
    hasDerivAt_toLp_two ((Real.hasDerivAt_cos v).add_const Real.pi) (Real.hasDerivAt_sin v)
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext t
  simp [oscJacobian]

private lemma norm_oscJacobian_apply (v z : ℝ) : ‖oscJacobian v z‖ = ‖z‖ := by
  simp [oscJacobian, norm_smul, norm_oscDerivVec]

private lemma norm_oscResidual_sub_le (x y : ℝ) : ‖oscResidual x - oscResidual y‖ ≤ ‖x - y‖ := by
  have hnorm_deriv : ∀ t : ℝ, ‖oscJacobian t‖ ≤ 1 := fun t ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [norm_oscJacobian_apply, one_mul]
  have hlip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t _ ↦ (hasFDerivAt_oscResidual t).hasFDerivWithinAt)
    (fun t _ ↦ hnorm_deriv t) convex_univ (mem_univ y) (mem_univ x)
  simpa using hlip

private lemma norm_oscJacobian_sub_le (x y : ℝ) : ‖oscJacobian x - oscJacobian y‖ ≤ ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  have hsub : (oscJacobian x - oscJacobian y) z = z • (oscDerivVec x - oscDerivVec y) := by
    simp [oscJacobian, smul_sub]
  rw [hsub, norm_smul]
  have hdiff : ‖oscDerivVec x - oscDerivVec y‖ ≤ ‖x - y‖ := by
    have hd : ∀ t : ℝ, HasFDerivAt oscDerivVec
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (WithLp.toLp 2 ![-Real.cos t, -Real.sin t])) t := fun t ↦ by
      have h1 : HasDerivAt oscDerivVec (WithLp.toLp 2 ![-Real.cos t, -Real.sin t]) t :=
        hasDerivAt_toLp_two (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
      refine h1.hasFDerivAt.congr_fderiv ?_
      ext u
      simp
    have hbd : ∀ t : ℝ, ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (WithLp.toLp 2 ![-Real.cos t, -Real.sin t])‖ ≤ 1 := fun t ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      have hvec : ‖(WithLp.toLp 2 ![-Real.cos t, -Real.sin t] :
          EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![-Real.cos t, -Real.sin t] :
            EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] :
          EuclideanSpace ℝ (Fin 2))]
      simp [norm_smul, hvec]
    have hlip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t _ ↦ (hd t).hasFDerivWithinAt) (fun t _ ↦ hbd t) convex_univ (mem_univ y) (mem_univ x)
    simpa using hlip
  calc
    ‖z‖ * ‖oscDerivVec x - oscDerivVec y‖ ≤ ‖z‖ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hdiff (norm_nonneg z)
    _ = ‖x - y‖ * ‖z‖ := mul_comm _ _

private lemma real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫ = x * y := by
  calc
    ⟪x, y⟫ = ⟪x • (1 : ℝ), y • (1 : ℝ)⟫ := by simp
    _ = x * (y * ⟪(1 : ℝ), (1 : ℝ)⟫) := by rw [real_inner_smul_left, real_inner_smul_right]
    _ = x * y := by simp

private lemma oscGrad_eq (v : ℝ) :
    nlsGrad oscResidual oscJacobian v = -Real.pi * Real.sin v := by
  have h1 : ⟪nlsGrad oscResidual oscJacobian v, (1 : ℝ)⟫ = -Real.pi * Real.sin v := by
    rw [inner_nlsGrad_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [oscResidual, oscJacobian, oscDerivVec]
    ring
  simpa [real_inner_eq_mul] using h1

private lemma oscStep_eq (v : ℝ) :
    nlsGaussNewtonStep (oscJacobian v) (oscResidual v) = Real.pi * Real.sin v := by
  symm
  refine eq_nlsGaussNewtonStep_of_isGaussNewtonStep zero_lt_one
    (fun z ↦ by rw [one_mul, norm_oscJacobian_apply]) ?_
  rw [isGaussNewtonStep_iff]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_nlsGaussNewtonOp, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [oscJacobian, oscDerivVec, oscResidual, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    real_inner_eq_mul]
  calc
    Real.pi * Real.sin v * -Real.sin v * (w * -Real.sin v) +
        Real.pi * Real.sin v * Real.cos v * (w * Real.cos v)
      = Real.pi * Real.sin v * w * (Real.sin v ^ 2 + Real.cos v ^ 2) := by ring
    _ = Real.pi * Real.sin v * w * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = -((Real.cos v + Real.pi) * (w * -Real.sin v) + Real.sin v * (w * Real.cos v)) := by ring

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]

private lemma oscSeq_even_odd (k : ℕ) :
    gaussNewtonSeq oscResidual oscJacobian (Real.pi / 2) (2 * k) = Real.pi / 2 ∧
    gaussNewtonSeq oscResidual oscJacobian (Real.pi / 2) (2 * k + 1) = 3 * Real.pi / 2 := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [mul_zero, zero_add, gaussNewtonSeq_succ, gaussNewtonSeq_zero, oscStep_eq,
      Real.sin_pi_div_two]
    ring
  | succ k ih =>
    have hstep1 :
        gaussNewtonSeq oscResidual oscJacobian (Real.pi / 2) (2 * (k + 1)) = Real.pi / 2 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, gaussNewtonSeq_succ, ih.2, oscStep_eq,
        sin_three_pi_div_two]
      ring
    refine ⟨hstep1, ?_⟩
    rw [gaussNewtonSeq_succ, hstep1, oscStep_eq, Real.sin_pi_div_two]
    ring

/-- Concrete undamped Gauss–Newton oscillation witness: there exist a smooth residual map
`r : ℝ → EuclideanSpace ℝ (Fin 2)` and its Fréchet derivative
`J : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)` satisfying global residual boundedness (`ω = π + 1`),
global Lipschitz continuity of `r` and `J` (`L_r = 1`, `L_J = 1`), and uniform full-rank coercivity
(`ν = 1`), such that the undamped Gauss–Newton sequence starting at `π / 2` oscillates permanently
between `π / 2` and `3π / 2` and its gradients fail to converge to `0`. -/
theorem exists_gaussNewtonSeq_oscillates :
    ∃ (r : ℝ → EuclideanSpace ℝ (Fin 2)) (J : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ v : ℝ, ‖r v‖ ≤ Real.pi + 1) ∧
      (∀ v : ℝ, HasFDerivAt r (J v) v) ∧
      (∀ x y : ℝ, ‖r x - r y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : ℝ, ‖J x - J y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ v z : ℝ, 1 * ‖z‖ ≤ ‖J v z‖) ∧
      (∀ k : ℕ, gaussNewtonSeq r J (Real.pi / 2) (2 * k) = Real.pi / 2) ∧
      (∀ k : ℕ, gaussNewtonSeq r J (Real.pi / 2) (2 * k + 1) = 3 * Real.pi / 2) ∧
      ¬ Tendsto (fun k : ℕ ↦ nlsGrad r J (gaussNewtonSeq r J (Real.pi / 2) k)) atTop (𝓝 0) := by
  refine ⟨oscResidual, oscJacobian, norm_oscResidual_le, hasFDerivAt_oscResidual, ?_, ?_, ?_,
    fun k ↦ (oscSeq_even_odd k).1, fun k ↦ (oscSeq_even_odd k).2, ?_⟩
  · intro x y
    simpa using norm_oscResidual_sub_le x y
  · intro x y
    simpa using norm_oscJacobian_sub_le x y
  · intro v z
    rw [one_mul, norm_oscJacobian_apply]
  · intro htend
    have hsub : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hcomp := htend.comp hsub
    have hconst : (fun k : ℕ ↦ nlsGrad oscResidual oscJacobian
        (gaussNewtonSeq oscResidual oscJacobian (Real.pi / 2) (2 * k))) =
        fun _ : ℕ ↦ -Real.pi := by
      ext k
      rw [(oscSeq_even_odd k).1, oscGrad_eq, Real.sin_pi_div_two, mul_one]
    change Tendsto (fun k : ℕ ↦ nlsGrad oscResidual oscJacobian
        (gaussNewtonSeq oscResidual oscJacobian (Real.pi / 2) (2 * k))) atTop (𝓝 0) at hcomp
    rw [hconst] at hcomp
    have hzero : (-Real.pi : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcomp
    linarith [Real.pi_pos]

end OscillationWitness

end PaperLib.Optimization
