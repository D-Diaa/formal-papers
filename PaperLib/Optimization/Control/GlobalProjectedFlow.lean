/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.VectorFieldProj
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Dynamics.Flow.OfLipschitz
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.MonotoneOperator.SmoothMonotone

/-!
# Globally Projected Dynamical Systems and Fukushima–Gao Lyapunov Theory

Globally projected dynamical systems $\dot{x} = \beta(P_K(x - \alpha F(x)) - x)$ for Stampacchia
variational inequalities $\mathrm{VI}(K, F)$ on a nonempty complete convex subset $K$ of a real
inner product space $E$:

1. **Squared-distance envelope (`PaperLib.Optimization.halfDistSq`)**: nonnegativity, zero-locus
   equivalence $d_K(x) = 0 \iff x \in K$, two-sided quadratic sandwich, and exact Fréchet
   derivative / gradient.
2. **Globally projected field (`PaperLib.Optimization.globalProjField`)**: variational-inequality
   rest-point equivalence, global and domain-restricted Lipschitz continuity, and Xia–Wang
   exponential set approach and positive invariance on $[0, T]$, $[0, T)$, and $[0, \infty)$.
3. **Fukushima–Gao smooth Lyapunov theory (`PaperLib.Optimization.fukushimaLyapunov`)**: Gao
   projection step inequality, envelope decomposition, quadratic lower and Lipschitz upper bounds on
   $K$, exact Fréchet derivative, unconditional-step-size ($\forall \alpha, \beta > 0$) smooth
   monotone Lyapunov stability, and smooth strongly monotone global exponential decay.
4. **Gao non-smooth radial contraction**: pointwise radial inequality on $K$ without
   differentiability of $F$, and sharp `/ 4` and `/ 8` trajectory exponential decay bounds.
5. **Planar witnesses (`EuclideanSpace ℝ (Fin 2)`)**: active-boundary witness
   `PaperLib.Optimization.activeBoundaryField` ($z^* = (0, 1)$, $F(z^*) \neq 0$) and step-size
   sharpness witness `PaperLib.Optimization.largeSkewField`
   ($\alpha = 1 > 4\nu / L^2 = 4 / 101$).

## Main declarations

- `PaperLib.Optimization.halfDistSq`, `PaperLib.Optimization.halfDistSq_def`,
  `PaperLib.Optimization.halfDistSq_nonneg`,
  `PaperLib.Optimization.halfDistSq_le_half_norm_sub_sq`,
  `PaperLib.Optimization.halfDistSq_eq_zero_iff`, `PaperLib.Optimization.halfDistSq_of_mem`,
  `PaperLib.Optimization.abs_halfDistSq_sub_inner_le`,
  `PaperLib.Optimization.hasFDerivAt_halfDistSq`,
  `PaperLib.Optimization.differentiable_halfDistSq`,
  `PaperLib.Optimization.hasGradientAt_halfDistSq`.
- `PaperLib.Optimization.globalProjField`, `PaperLib.Optimization.globalProjField_def`,
  `PaperLib.Optimization.globalProjField_zero_beta`,
  `PaperLib.Optimization.globalProjField_eq_zero_iff_isVariationalInequalitySol`,
  `PaperLib.Optimization.lipschitzOnWith_globalProjField`,
  `PaperLib.Optimization.lipschitzWith_globalProjField`,
  `PaperLib.Optimization.continuousOn_globalProjField`,
  `PaperLib.Optimization.continuous_globalProjField`,
  `PaperLib.Optimization.norm_sub_hilbertProjection_le_exp_Icc`,
  `PaperLib.Optimization.mem_of_globalProjField_Icc`,
  `PaperLib.Optimization.norm_sub_hilbertProjection_le_exp_Ico`,
  `PaperLib.Optimization.mem_of_globalProjField_Ico`,
  `PaperLib.Optimization.norm_sub_hilbertProjection_le_exp_of_globalProjField`,
  `PaperLib.Optimization.mem_of_globalProjField`.
- `PaperLib.Optimization.inner_sub_hilbertProjection_step_ge`,
  `PaperLib.Optimization.fukushimaLyapunov`, `PaperLib.Optimization.fukushimaLyapunov_def`,
  `PaperLib.Optimization.fukushimaLyapunov_self_of_isVariationalInequalitySol`,
  `PaperLib.Optimization.fukushimaLyapunov_eq_sub_halfDistSq`,
  `PaperLib.Optimization.norm_sub_sq_le_fukushimaLyapunov`,
  `PaperLib.Optimization.half_norm_sub_sq_le_fukushimaLyapunov`,
  `PaperLib.Optimization.fukushimaLyapunov_nonneg`,
  `PaperLib.Optimization.fukushimaLyapunov_le_of_norm_sub_le`,
  `PaperLib.Optimization.fukushimaLyapunov_le_of_lipschitzOn`,
  `PaperLib.Optimization.hasFDerivAt_fukushimaLyapunov`,
  `PaperLib.Optimization.fukushimaLyapunov_le_of_monotone`,
  `PaperLib.Optimization.lyapunovStable_globalProjField_of_monotone`,
  `PaperLib.Optimization.fukushimaLyapunov_le_exp_of_stronglyMonotone`,
  `PaperLib.Optimization.norm_sub_le_exp_of_stronglyMonotone_eq_zero`.
- `PaperLib.Optimization.inner_sub_hilbertProjection_radial_ge`,
  `PaperLib.Optimization.norm_sub_le_exp_Icc_of_globalProjField_stronglyMonotone`,
  `PaperLib.Optimization.norm_sub_le_exp_of_globalProjField_stronglyMonotone`,
  `PaperLib.Optimization.norm_sub_le_exp_div_eight_of_globalProjField_stronglyMonotone`.
- `PaperLib.Optimization.activeBoundaryField`, `PaperLib.Optimization.activeBoundaryFDeriv`,
  `PaperLib.Optimization.isStronglyMonotoneOperatorOn_activeBoundaryField`,
  `PaperLib.Optimization.lipschitzWith_activeBoundaryField`,
  `PaperLib.Optimization.hasFDerivAt_activeBoundaryField`,
  `PaperLib.Optimization.isVariationalInequalitySol_euclidNonnegOrthant_activeBoundaryField_iff`,
  `PaperLib.Optimization.largeSkewField`, `PaperLib.Optimization.largeSkewFDeriv`,
  `PaperLib.Optimization.isStronglyMonotoneOperatorOn_largeSkewField`,
  `PaperLib.Optimization.norm_largeSkewField_sub_eq`,
  `PaperLib.Optimization.isVariationalInequalitySol_euclidNonnegOrthant_largeSkewField_iff`.

## References

* Masao Fukushima, *Equivalent differentiable optimization problems and descent methods for
  asymmetric variational inequality problems*, Mathematical Programming (1992),
  https://doi.org/10.1007/bf01585696.
* Paul Dupuis and Anna Nagurney, *Dynamical systems and variational inequalities*, Annals of
  Operations Research (1993), https://doi.org/10.1007/bf02073589.
* Anna Nagurney and Ding Zhang, *Projected Dynamical Systems and Variational Inequalities with
  Applications*, Springer, 1996, https://doi.org/10.1007/978-1-4615-2301-7.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Springer, 2017, https://doi.org/10.1007/978-3-319-48311-5.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Calculus of the Squared-Distance Envelope -/

section HalfDistSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half squared-distance envelope $d_K(x) = \frac{1}{2}\|x - P_K(x)\|^2$ to a nonempty complete
convex subset `K` of a real inner product space `E`. -/
@[expose] noncomputable def halfDistSq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.halfDistSq`. -/
theorem halfDistSq_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) :
    halfDistSq K hne hcomp hconv x =
      (1 / 2 : ℝ) * ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2 :=
  rfl

/-- `PaperLib.Optimization.halfDistSq` is everywhere nonnegative. -/
theorem halfDistSq_nonneg (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) : 0 ≤ halfDistSq K hne hcomp hconv x := by
  rw [halfDistSq_def]; positivity

/-- Distance-minimizing upper bound `halfDistSq ... x ≤ (1 / 2) * ‖x - y‖ ^ 2` for `y ∈ K`. -/
theorem halfDistSq_le_half_norm_sub_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) {y : E} (hy : y ∈ K) :
    halfDistSq K hne hcomp hconv x ≤ (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [halfDistSq_def]
  set p := GameTheory.hilbertProjection K hne hcomp hconv x
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hy
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real (x - p) (y - p)]
    linarith [sq_nonneg ‖y - p‖]
  linarith

/-- `PaperLib.Optimization.halfDistSq` vanishes at `x` if and only if `x ∈ K`. -/
@[simp, grind =]
theorem halfDistSq_eq_zero_iff {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {x : E} :
    halfDistSq K hne hcomp hconv x = 0 ↔ x ∈ K := by
  rw [halfDistSq_def]
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have h0 : x = GameTheory.hilbertProjection K hne hcomp hconv x :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    exact h0 ▸ GameTheory.hilbertProjection_mem K hne hcomp hconv x
  · rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv hx, sub_self, norm_zero]; norm_num

/-- `PaperLib.Optimization.halfDistSq` vanishes on `K`. -/
@[simp]
theorem halfDistSq_of_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {x : E} (hx : x ∈ K) :
    halfDistSq K hne hcomp hconv x = 0 :=
  (halfDistSq_eq_zero_iff hne hcomp hconv).mpr hx

private lemma halfDistSq_sub_inner_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x y : E) :
    (halfDistSq K hne hcomp hconv y - halfDistSq K hne hcomp hconv x) -
        ⟪x - GameTheory.hilbertProjection K hne hcomp hconv x, y - x⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  set px := GameTheory.hilbertProjection K hne hcomp hconv x
  have hle := halfDistSq_le_half_norm_sub_sq hne hcomp hconv y
    (GameTheory.hilbertProjection_mem K hne hcomp hconv x)
  have hexp : ‖y - px‖ ^ 2 = ‖x - px‖ ^ 2 + 2 * ⟪x - px, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [show y - px = (x - px) + (y - x) by abel, norm_add_sq_real]
  rw [halfDistSq_def K hne hcomp hconv x]; linarith

/-- **Global two-sided quadratic sandwich** for `PaperLib.Optimization.halfDistSq`. -/
theorem abs_halfDistSq_sub_inner_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x y : E) :
    |(halfDistSq K hne hcomp hconv y - halfDistSq K hne hcomp hconv x) -
        ⟪x - GameTheory.hilbertProjection K hne hcomp hconv x, y - x⟫_ℝ| ≤
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  refine abs_le.mpr ⟨?_, halfDistSq_sub_inner_le hne hcomp hconv x y⟩
  set px := GameTheory.hilbertProjection K hne hcomp hconv x
  set py := GameTheory.hilbertProjection K hne hcomp hconv y
  have hswap := halfDistSq_sub_inner_le hne hcomp hconv y x
  rw [norm_sub_rev x y] at hswap
  have hlip : ‖py - px‖ ≤ ‖y - x‖ := by
    simpa [dist_eq_norm] using
      (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul y x
  have hcs : ⟪py - px, y - x⟫_ℝ ≤ ‖y - x‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq (sq _).symm)
  have hinner :
      ⟪y - py, x - y⟫_ℝ + ⟪x - px, y - x⟫_ℝ = -‖y - x‖ ^ 2 + ⟪py - px, y - x⟫_ℝ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right, ← sub_eq_neg_add, ← inner_sub_left,
      show (x - px) - (y - py) = -(y - x) + (py - px) by abel, inner_add_left, inner_neg_left,
      real_inner_self_eq_norm_sq]
  linarith

/-- **Exact Fréchet derivative of `PaperLib.Optimization.halfDistSq`** at every `x : E`. -/
theorem hasFDerivAt_halfDistSq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) :
    HasFDerivAt (halfDistSq K hne hcomp hconv)
      (innerSL ℝ (x - GameTheory.hilbertProjection K hne hcomp hconv x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  exact (abs_halfDistSq_sub_inner_le hne hcomp hconv x y).trans
    (by nlinarith [norm_nonneg (y - x)])

/-- `PaperLib.Optimization.halfDistSq` is everywhere Fréchet differentiable on `E`. -/
theorem differentiable_halfDistSq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) : Differentiable ℝ (halfDistSq K hne hcomp hconv) :=
  fun x ↦ (hasFDerivAt_halfDistSq hne hcomp hconv x).differentiableAt

/-- On a real Hilbert space, `PaperLib.Optimization.halfDistSq` has gradient `x - P_K x` at
`x`. -/
theorem hasGradientAt_halfDistSq [CompleteSpace E] {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x : E) :
    HasGradientAt (halfDistSq K hne hcomp hconv)
      (x - GameTheory.hilbertProjection K hne hcomp hconv x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_halfDistSq hne hcomp hconv x using 1
  ext w; simp

end HalfDistSq

/-! ### 2. Globally Projected Vector Field and Xia–Wang Exponential Set Approach -/

section GlobalProjField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Globally projected dynamical system vector field
$G_{\alpha, \beta}(x) = \beta(P_K(x - \alpha F(x)) - x)$. -/
@[expose] noncomputable def globalProjField (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α β : ℝ) (F : E → E) (x : E) : E :=
  β • (GameTheory.hilbertProjection K hne hcomp hconv (x - α • F x) - x)

/-- Definitional unfolding of `PaperLib.Optimization.globalProjField`. -/
theorem globalProjField_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α β : ℝ) (F : E → E) (x : E) :
    globalProjField K hne hcomp hconv α β F x =
      β • (GameTheory.hilbertProjection K hne hcomp hconv (x - α • F x) - x) :=
  rfl

/-- At zero gain `β = 0`, `PaperLib.Optimization.globalProjField` vanishes identically. -/
@[simp]
theorem globalProjField_zero_beta (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (x : E) :
    globalProjField K hne hcomp hconv α 0 F x = 0 := by
  rw [globalProjField_def, zero_smul]

/-- **Equilibrium equivalence**: for `0 < α` and `β ≠ 0`, `globalProjField ... x = 0` iff `x`
solves `VI(K, F)`. -/
theorem globalProjField_eq_zero_iff_isVariationalInequalitySol {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (F : E → E) (x : E) :
    globalProjField K hne hcomp hconv α β F x = 0 ↔
      GameTheory.IsVariationalInequalitySol K F x := by
  rw [globalProjField_def, smul_eq_zero, or_iff_right hβ, sub_eq_zero,
    GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hα]

/-- Domain-restricted Lipschitz continuity of `PaperLib.Optimization.globalProjField`. -/
theorem lipschitzOnWith_globalProjField {K D : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α β : ℝ) {F : E → E} {L : ℝ≥0} (hF : LipschitzOnWith L F D) :
    LipschitzOnWith (‖β‖₊ * (2 + ‖α‖₊ * L))
      (globalProjField K hne hcomp hconv α β F) D := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [globalProjField_def, dist_eq_norm, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat,
    coe_nnNorm, Real.norm_eq_abs]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have h1 := (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
    (x - α • F x) (y - α • F y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
  have hFxy : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul x hx y hy
  have hproj :
      ‖GameTheory.hilbertProjection K hne hcomp hconv (x - α • F x) -
          GameTheory.hilbertProjection K hne hcomp hconv (y - α • F y)‖ ≤
        (1 + |α| * (L : ℝ)) * ‖x - y‖ := by
    calc ‖GameTheory.hilbertProjection K hne hcomp hconv (x - α • F x) -
            GameTheory.hilbertProjection K hne hcomp hconv (y - α • F y)‖
        ≤ ‖(x - y) - α • (F x - F y)‖ := by
          simpa [show (x - α • F x) - (y - α • F y) = (x - y) - α • (F x - F y) by
            rw [smul_sub]; abel] using h1
      _ ≤ ‖x - y‖ + |α| * ‖F x - F y‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le (x - y) (α • (F x - F y))
      _ ≤ (1 + |α| * (L : ℝ)) * ‖x - y‖ := by nlinarith [abs_nonneg α]
  have hsub :
      ‖(GameTheory.hilbertProjection K hne hcomp hconv (x - α • F x) - x) -
          (GameTheory.hilbertProjection K hne hcomp hconv (y - α • F y) - y)‖ ≤
        (2 + |α| * (L : ℝ)) * ‖x - y‖ := by
    rw [show (GameTheory.hilbertProjection K hne hcomp hconv (x - α • F x) - x) -
        (GameTheory.hilbertProjection K hne hcomp hconv (y - α • F y) - y) =
      (GameTheory.hilbertProjection K hne hcomp hconv (x - α • F x) -
        GameTheory.hilbertProjection K hne hcomp hconv (y - α • F y)) - (x - y) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hsub (abs_nonneg β)).trans_eq (by ring)

/-- Global Lipschitz continuity of `PaperLib.Optimization.globalProjField`. -/
theorem lipschitzWith_globalProjField {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α β : ℝ) {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) :
    LipschitzWith (‖β‖₊ * (2 + ‖α‖₊ * L))
      (globalProjField K hne hcomp hconv α β F) :=
  lipschitzOnWith_univ.mp (lipschitzOnWith_globalProjField hne hcomp hconv α β hF.lipschitzOnWith)

/-- Continuity of `PaperLib.Optimization.globalProjField` on `D ⊆ E` when `F` is continuous on
`D`. -/
theorem continuousOn_globalProjField {K D : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α β : ℝ) {F : E → E} (hF : ContinuousOn F D) :
    ContinuousOn (globalProjField K hne hcomp hconv α β F) D :=
  continuousOn_const.smul
    (((GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp_continuousOn
      (continuousOn_id.sub (continuousOn_const.smul hF))).sub continuousOn_id)

/-- Global continuity of `PaperLib.Optimization.globalProjField` when `F` is continuous on `E`. -/
theorem continuous_globalProjField {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α β : ℝ) {F : E → E} (hF : Continuous F) :
    Continuous (globalProjField K hne hcomp hconv α β F) :=
  continuousOn_univ.mp (continuousOn_globalProjField hne hcomp hconv α β hF.continuousOn)

/-- **Xia–Wang exponential set approach on `[0, T]`**: for `0 ≤ β`, the distance from `x t` to `K`
decays at rate `Real.exp (-β * t)` along any right-hand trajectory of `globalProjField`. -/
theorem norm_sub_hilbertProjection_le_exp_Icc {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β T : ℝ} (hβ : 0 ≤ β) {F : E → E}
    {x : ℝ → E} (hx : ContinuousOn x (Icc 0 T))
    (hxd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt x (globalProjField K hne hcomp hconv α β F (x t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t - GameTheory.hilbertProjection K hne hcomp hconv (x t)‖ ≤
      ‖x 0 - GameTheory.hilbertProjection K hne hcomp hconv (x 0)‖ * Real.exp (-β * t) := by
  let V : ℝ → ℝ := fun s ↦ halfDistSq K hne hcomp hconv (x s)
  let V' : ℝ → ℝ := fun s ↦
    ⟪x s - GameTheory.hilbertProjection K hne hcomp hconv (x s),
      globalProjField K hne hcomp hconv α β F (x s)⟫_ℝ
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    (differentiable_halfDistSq K hne hcomp hconv).continuous.comp_continuousOn hx
  have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hasFDerivAt_halfDistSq hne hcomp hconv (x s)).comp_hasDerivWithinAt s (hxd s hs)
  have hVle : ∀ s ∈ Ico 0 T, V' s ≤ -(2 * β) * V s := fun s _ ↦ by
    set ps := GameTheory.hilbertProjection K hne hcomp hconv (x s)
    set xsTilde := GameTheory.hilbertProjection K hne hcomp hconv (x s - α • F (x s))
    have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x s)
      (GameTheory.hilbertProjection_mem K hne hcomp hconv (x s - α • F (x s)))
    have hinner : ⟪x s - ps, xsTilde - x s⟫_ℝ ≤ -‖x s - ps‖ ^ 2 := by
      rw [show xsTilde - x s = (xsTilde - ps) - (x s - ps) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq]
      linarith
    dsimp only [V', V]
    rw [globalProjField_def, real_inner_smul_right, halfDistSq_def]
    nlinarith
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hVd hVle ht
  dsimp only [V] at hle
  rw [halfDistSq_def, halfDistSq_def, sub_zero] at hle
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-β * t) = -(2 * β * t) by push_cast; ring]
  linarith

/-- **Positive invariance of `K` on `[0, T]`** for `PaperLib.Optimization.globalProjField`
(`0 ≤ β`). -/
theorem mem_of_globalProjField_Icc {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α β T : ℝ} (hβ : 0 ≤ β) {F : E → E} {x : ℝ → E}
    (hx₀ : x 0 ∈ K) (hx : ContinuousOn x (Icc 0 T))
    (hxd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt x (globalProjField K hne hcomp hconv α β F (x t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ K := by
  have hle := norm_sub_hilbertProjection_le_exp_Icc hne hcomp hconv hβ hx hxd ht
  rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv hx₀, sub_self, norm_zero,
    zero_mul] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm ▸
    GameTheory.hilbertProjection_mem K hne hcomp hconv (x t)

/-- **Xia–Wang exponential set approach on `[0, T)`**. -/
theorem norm_sub_hilbertProjection_le_exp_Ico {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β T : ℝ} (hβ : 0 ≤ β) {F : E → E}
    {x : ℝ → E} (hx : ContinuousOn x (Ico 0 T))
    (hxd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt x (globalProjField K hne hcomp hconv α β F (x t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖x t - GameTheory.hilbertProjection K hne hcomp hconv (x t)‖ ≤
      ‖x 0 - GameTheory.hilbertProjection K hne hcomp hconv (x 0)‖ * Real.exp (-β * t) :=
  norm_sub_hilbertProjection_le_exp_Icc hne hcomp hconv hβ
    (hx.mono (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩))
    (fun s hs ↦ hxd s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩

/-- **Positive invariance of `K` on `[0, T)`** for `PaperLib.Optimization.globalProjField`
(`0 ≤ β`). -/
theorem mem_of_globalProjField_Ico {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α β T : ℝ} (hβ : 0 ≤ β) {F : E → E} {x : ℝ → E}
    (hx₀ : x 0 ∈ K) (hx : ContinuousOn x (Ico 0 T))
    (hxd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt x (globalProjField K hne hcomp hconv α β F (x t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) : x t ∈ K :=
  mem_of_globalProjField_Icc hne hcomp hconv hβ hx₀
    (hx.mono (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩))
    (fun s hs ↦ hxd s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩

/-- **Global Xia–Wang exponential set approach on `[0, ∞)`** (`0 ≤ β`). -/
theorem norm_sub_hilbertProjection_le_exp_of_globalProjField {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β : ℝ} (hβ : 0 ≤ β) {F : E → E}
    {x : ℝ → E} (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ici 0,
      HasDerivWithinAt x (globalProjField K hne hcomp hconv α β F (x t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - GameTheory.hilbertProjection K hne hcomp hconv (x t)‖ ≤
      ‖x 0 - GameTheory.hilbertProjection K hne hcomp hconv (x 0)‖ * Real.exp (-β * t) :=
  norm_sub_hilbertProjection_le_exp_Icc hne hcomp hconv hβ
    (hx.mono Icc_subset_Ici_self) (fun s hs ↦ hxd s hs.1) ⟨ht, le_rfl⟩

/-- **Global positive invariance of `K` on `[0, ∞)`** for `PaperLib.Optimization.globalProjField`
(`0 ≤ β`). -/
theorem mem_of_globalProjField {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α β : ℝ} (hβ : 0 ≤ β) {F : E → E} {x : ℝ → E}
    (hx₀ : x 0 ∈ K) (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ici 0,
      HasDerivWithinAt x (globalProjField K hne hcomp hconv α β F (x t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ K :=
  mem_of_globalProjField_Icc hne hcomp hconv hβ hx₀
    (hx.mono Icc_subset_Ici_self) (fun s hs ↦ hxd s hs.1) ⟨ht, le_rfl⟩

end GlobalProjField

/-! ### 3. Gao Projection Step Inequality and Fukushima–Gao Smooth Lyapunov Theory -/

section FukushimaGaoLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gao projection step inequality**: for every `z : E`, `zStar ∈ K`, and `α : ℝ`, with
`zTilde := GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)`,
`‖z - zTilde‖ ^ 2 + α * ⟪z - zStar, F z⟫_ℝ ≤ ⟪z - zStar + α • F z, z - zTilde⟫_ℝ`. -/
theorem inner_sub_hilbertProjection_step_ge {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (z : E) {zStar : E} (hzStar : zStar ∈ K) :
    ‖z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)‖ ^ 2 +
        α * ⟪z - zStar, F z⟫_ℝ ≤
      ⟪z - zStar + α • F z,
        z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)⟫_ℝ := by
  set zTilde := GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (z - α • F z) hzStar
  have hid :
      ⟪z - zStar + α • F z, z - zTilde⟫_ℝ - (‖z - zTilde‖ ^ 2 + α * ⟪z - zStar, F z⟫_ℝ) =
        -⟪(z - α • F z) - zTilde, zStar - zTilde⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, ← real_inner_self_eq_norm_sq,
      show (z - α • F z) - zTilde = (z - zTilde) - α • F z by abel,
      inner_sub_left (z - zTilde) (α • F z), real_inner_smul_left]
    have ha : ⟪z - zStar, z - zTilde⟫_ℝ - ⟪z - zTilde, z - zTilde⟫_ℝ =
        -⟪z - zTilde, zStar - zTilde⟫_ℝ := by
      rw [← inner_sub_left, show (z - zStar) - (z - zTilde) = -(zStar - zTilde) by abel,
        inner_neg_left, real_inner_comm]
    have hb : α * (⟪F z, z - zTilde⟫_ℝ - ⟪z - zStar, F z⟫_ℝ) = α * ⟪F z, zStar - zTilde⟫_ℝ := by
      rw [real_inner_comm (F z) (z - zStar), ← inner_sub_right,
        show (z - zTilde) - (z - zStar) = zStar - zTilde by abel]
    linarith
  linarith

/-- **Fukushima–Gao smooth Lyapunov function** combining Fukushima's regularized gap function with
the half squared distance to `zStar`. -/
@[expose] noncomputable def fukushimaLyapunov (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (zStar z : E) : ℝ :=
  α * ⟪z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z), F z⟫_ℝ -
    (1 / 2 : ℝ) * ‖z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)‖ ^ 2 +
    (1 / 2 : ℝ) * ‖z - zStar‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.fukushimaLyapunov`. -/
theorem fukushimaLyapunov_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (zStar z : E) :
    fukushimaLyapunov K hne hcomp hconv α F zStar z =
      α * ⟪z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z), F z⟫_ℝ -
        (1 / 2 : ℝ) * ‖z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖z - zStar‖ ^ 2 :=
  rfl

/-- At any solution `zStar` of `VI(K, F)` with `0 < α`, `fukushimaLyapunov` vanishes at `zStar`. -/
theorem fukushimaLyapunov_self_of_isVariationalInequalitySol {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α : ℝ} (hα : 0 < α) {F : E → E} {zStar : E}
    (hzStar : GameTheory.IsVariationalInequalitySol K F zStar) :
    fukushimaLyapunov K hne hcomp hconv α F zStar zStar = 0 := by
  rw [fukushimaLyapunov_def,
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hα).mp hzStar,
    sub_self, inner_zero_left, norm_zero]
  norm_num

/-- **Envelope decomposition** of `PaperLib.Optimization.fukushimaLyapunov` via
`PaperLib.Optimization.halfDistSq`. -/
theorem fukushimaLyapunov_eq_sub_halfDistSq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (zStar z : E) :
    fukushimaLyapunov K hne hcomp hconv α F zStar z =
      (1 / 2 : ℝ) * ‖α • F z‖ ^ 2 - halfDistSq K hne hcomp hconv (z - α • F z) +
        (1 / 2 : ℝ) * ‖z - zStar‖ ^ 2 := by
  rw [fukushimaLyapunov_def, halfDistSq_def]
  set zTilde := GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)
  rw [show (z - α • F z) - zTilde = (z - zTilde) - α • F z by abel,
    norm_sub_sq_real (z - zTilde) (α • F z), real_inner_smul_right]
  ring

/-- **Quadratic lower bound on `K`**: for every `z ∈ K`,
`(1 / 2) * ‖z - P_K (z - α • F z)‖ ^ 2 + (1 / 2) * ‖z - zStar‖ ^ 2 ≤ fukushimaLyapunov ... z`. -/
theorem norm_sub_sq_le_fukushimaLyapunov {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (zStar : E) {z : E} (hz : z ∈ K) :
    (1 / 2 : ℝ) * ‖z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖z - zStar‖ ^ 2 ≤
      fukushimaLyapunov K hne hcomp hconv α F zStar z := by
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (z - α • F z) hz
  rw [fukushimaLyapunov_def]
  set zTilde := GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)
  rw [show (z - α • F z) - zTilde = (z - zTilde) - α • F z by abel, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_comm (z - zTilde) (F z)] at hvi
  linarith

/-- Coercivity lower bound `(1 / 2) * ‖z - zStar‖ ^ 2 ≤ fukushimaLyapunov ... z` for `z ∈ K`. -/
theorem half_norm_sub_sq_le_fukushimaLyapunov {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (zStar : E) {z : E}
    (hz : z ∈ K) :
    (1 / 2 : ℝ) * ‖z - zStar‖ ^ 2 ≤ fukushimaLyapunov K hne hcomp hconv α F zStar z := by
  have h := norm_sub_sq_le_fukushimaLyapunov hne hcomp hconv α F zStar hz
  linarith [sq_nonneg ‖z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)‖]

/-- Nonnegativity of `PaperLib.Optimization.fukushimaLyapunov` on `K`. -/
theorem fukushimaLyapunov_nonneg {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (F : E → E) (zStar : E) {z : E} (hz : z ∈ K) :
    0 ≤ fukushimaLyapunov K hne hcomp hconv α F zStar z :=
  le_trans (by positivity) (half_norm_sub_sq_le_fukushimaLyapunov hne hcomp hconv α F zStar hz)

/-- Pointwise upper bound on `PaperLib.Optimization.fukushimaLyapunov` from a norm-difference bound
at `zStar` (`0 ≤ α`, `zStar` solving `VI(K, F)`). -/
theorem fukushimaLyapunov_le_of_norm_sub_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α L : ℝ} (hα : 0 ≤ α) {F : E → E} {zStar z : E}
    (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hFz : ‖F z - F zStar‖ ≤ L * ‖z - zStar‖) :
    fukushimaLyapunov K hne hcomp hconv α F zStar z ≤
      α * ⟪z - zStar, F zStar⟫_ℝ + ((1 + α ^ 2 * L ^ 2) / 2) * ‖z - zStar‖ ^ 2 := by
  rw [fukushimaLyapunov_def]
  set zTilde := GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)
  have hvi := mul_nonneg hα
    (hzStar.inner_nonneg (GameTheory.hilbertProjection_mem K hne hcomp hconv (z - α • F z)))
  have hsplit_F :
      α * ⟪z - zTilde, F z⟫_ℝ =
        α * ⟪z - zStar, F zStar⟫_ℝ - α * ⟪F zStar, zTilde - zStar⟫_ℝ +
          α * ⟪z - zTilde, F z - F zStar⟫_ℝ := by
    conv_lhs => rw [show F z = F zStar + (F z - F zStar) by abel]
    rw [inner_add_right, show z - zTilde = (z - zStar) - (zTilde - zStar) by abel,
      inner_sub_left, real_inner_comm (zTilde - zStar) (F zStar)]
    ring
  have hyoung :
      α * ⟪z - zTilde, F z - F zStar⟫_ℝ - (1 / 2 : ℝ) * ‖z - zTilde‖ ^ 2 ≤
        (α ^ 2 / 2) * ‖F z - F zStar‖ ^ 2 := by
    have hsq := sq_nonneg ‖(z - zTilde) - α • (F z - F zStar)‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hsq
    linarith
  have hF_sq : ‖F z - F zStar‖ ^ 2 ≤ L ^ 2 * ‖z - zStar‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hFz 2).trans_eq (mul_pow _ _ 2)
  have hFz_scaled :
      (α ^ 2 / 2) * ‖F z - F zStar‖ ^ 2 ≤ (α ^ 2 * L ^ 2 / 2) * ‖z - zStar‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hF_sq (by positivity)).trans_eq (by ring)
  linarith

/-- **Upper bound on `K` under Lipschitzness** (`0 ≤ α`, `zStar` solving `VI(K, F)`). -/
theorem fukushimaLyapunov_le_of_lipschitzOn {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α L : ℝ} (hα : 0 ≤ α) {F : E → E} {zStar : E}
    (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖) {z : E} (hz : z ∈ K) :
    fukushimaLyapunov K hne hcomp hconv α F zStar z ≤
      α * ⟪z - zStar, F zStar⟫_ℝ + ((1 + α ^ 2 * L ^ 2) / 2) * ‖z - zStar‖ ^ 2 :=
  fukushimaLyapunov_le_of_norm_sub_le hne hcomp hconv hα hzStar (hlip z hz zStar hzStar.mem)

private lemma hasFDerivAt_half_norm_sq (u₀ : E) :
    HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ u₀) u₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds u₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with u hu
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have hexp : (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖u₀‖ ^ 2 - (innerSL ℝ u₀) (u - u₀) =
      (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2 := by
    rw [show ‖u‖ ^ 2 = ‖u₀ + (u - u₀)‖ ^ 2 by rw [add_sub_cancel], norm_add_sq_real,
      innerSL_apply_apply]
    ring
  rw [hexp, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (u - u₀)]

/-- **Exact Fréchet derivative of `PaperLib.Optimization.fukushimaLyapunov`** at `z : E` when
`HasFDerivAt F F'z z`. -/
theorem hasFDerivAt_fukushimaLyapunov {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) {F : E → E} {F'z : E →L[ℝ] E} (zStar : E) {z : E}
    (hF : HasFDerivAt F F'z z) :
    HasFDerivAt (fukushimaLyapunov K hne hcomp hconv α F zStar)
      (innerSL ℝ
          (z - zStar + α • F z -
            (z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z))) +
        α • (innerSL ℝ
          (z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z))).comp F'z) z := by
  have heq : fukushimaLyapunov K hne hcomp hconv α F zStar =
      fun w ↦ (1 / 2 : ℝ) * ‖α • F w‖ ^ 2 - halfDistSq K hne hcomp hconv (w - α • F w) +
        (1 / 2 : ℝ) * ‖w - zStar‖ ^ 2 := by
    ext w; exact fukushimaLyapunov_eq_sub_halfDistSq K hne hcomp hconv α F zStar w
  rw [heq]
  have hαF := hF.const_smul α
  have h1 := (hasFDerivAt_half_norm_sq (α • F z)).comp z hαF
  have h2 := (hasFDerivAt_halfDistSq hne hcomp hconv (z - α • F z)).comp z
    ((hasFDerivAt_id z).sub hαF)
  have h3 := (hasFDerivAt_half_norm_sq (z - zStar)).comp z ((hasFDerivAt_id z).sub_const zStar)
  have hcomb : HasFDerivAt
      (fun w ↦ (1 / 2 : ℝ) * ‖α • F w‖ ^ 2 - halfDistSq K hne hcomp hconv (w - α • F w) +
        (1 / 2 : ℝ) * ‖w - zStar‖ ^ 2) _ z := (h1.sub h2).add h3
  refine hcomb.congr_fderiv ?_
  ext h
  set zTilde := GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

private noncomputable def fukushimaDerivAt (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α β : ℝ) (F : E → E) (F' : E → E →L[ℝ] E) (zStar w : E) : ℝ :=
  (innerSL ℝ (w - zStar + α • F w -
      (w - GameTheory.hilbertProjection K hne hcomp hconv (w - α • F w))) +
    α • (innerSL ℝ
      (w - GameTheory.hilbertProjection K hne hcomp hconv (w - α • F w))).comp (F' w))
    (globalProjField K hne hcomp hconv α β F w)

private lemma fukushimaDerivAt_le_of_monotone {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {F : E → E} {F' : E → E →L[ℝ] E} {zStar w : E} (hzStar : zStar ∈ K) (hw : w ∈ K)
    (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z) (hF' : ContinuousOn F' K) :
    fukushimaDerivAt K hne hcomp hconv α β F F' zStar w ≤ -(α * β) * ⟪w - zStar, F w⟫_ℝ := by
  dsimp only [fukushimaDerivAt]
  rw [globalProjField_def]
  set wTilde := GameTheory.hilbertProjection K hne hcomp hconv (w - α • F w)
  have hval :
      (innerSL ℝ (w - zStar + α • F w - (w - wTilde)) +
          α • (innerSL ℝ (w - wTilde)).comp (F' w)) (β • (wTilde - w)) =
        -β * (⟪w - zStar + α • F w, w - wTilde⟫_ℝ - ‖w - wTilde‖ ^ 2 +
          α * ⟪w - wTilde, F' w (w - wTilde)⟫_ℝ) := by
    rw [show wTilde - w = -(w - wTilde) by abel, map_smul, map_neg, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, inner_sub_left,
      real_inner_self_eq_norm_sq, smul_eq_mul, smul_eq_mul]
    ring
  have hfderiv_nn : 0 ≤ ⟪w - wTilde, F' w (w - wTilde)⟫_ℝ := by
    rw [real_inner_comm]
    exact MonotoneOperator.inner_fderiv_nonneg_of_isMonotoneOperatorOn_convex hconv hmono hF
      (hF' w hw) hw hw (GameTheory.hilbertProjection_mem K hne hcomp hconv _)
  have hstep := inner_sub_hilbertProjection_step_ge hne hcomp hconv α F w hzStar
  have hsum :
      α * ⟪w - zStar, F w⟫_ℝ ≤
        ⟪w - zStar + α • F w, w - wTilde⟫_ℝ - ‖w - wTilde‖ ^ 2 +
          α * ⟪w - wTilde, F' w (w - wTilde)⟫_ℝ := by
    linarith [mul_nonneg hα hfderiv_nn]
  rw [hval]
  exact (mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr hβ)).trans_eq (by ring)

private lemma continuousOn_fukushimaLyapunov_comp {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (α : ℝ) {F : E → E} {F' : E → E →L[ℝ] E}
    (zStar : E) (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z) {z : ℝ → E}
    (hz_cont : ContinuousOn z (Ici 0)) (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ K) :
    ContinuousOn (fun t ↦ fukushimaLyapunov K hne hcomp hconv α F zStar (z t)) (Ici 0) := by
  have hF_cont : ContinuousOn F K := fun w hw ↦ (hF w hw).continuousAt.continuousWithinAt
  have hFz : ContinuousOn (fun t ↦ F (z t)) (Ici 0) := hF_cont.comp hz_cont hz_mem
  have hproj : ContinuousOn
      (fun t ↦ GameTheory.hilbertProjection K hne hcomp hconv (z t - α • F (z t))) (Ici 0) :=
    (GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp_continuousOn
      (hz_cont.sub (continuousOn_const.smul hFz))
  have hdiff := hz_cont.sub hproj
  exact ((continuousOn_const.mul (hdiff.inner hFz)).sub
    (continuousOn_const.mul (hdiff.norm.pow 2))).add
    (continuousOn_const.mul ((hz_cont.sub continuousOn_const).norm.pow 2))

/-- **Unconditional-step-size Lyapunov dissipation for smooth monotone operators**: for all
`0 < α` and `0 < β`, `fukushimaLyapunov` is nonincreasing along trajectories starting in `K`. -/
theorem fukushimaLyapunov_le_of_monotone {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {F : E → E}
    {F' : E → E →L[ℝ] E} {zStar : E}
    (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z) (hF' : ContinuousOn F' K)
    {z : ℝ → E} (hz₀ : z 0 ∈ K) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt z (globalProjField K hne hcomp hconv α β F (z t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    fukushimaLyapunov K hne hcomp hconv α F zStar (z t) ≤
        fukushimaLyapunov K hne hcomp hconv α F zStar (z 0) ∧
      ‖z t - zStar‖ ≤ Real.sqrt (2 * fukushimaLyapunov K hne hcomp hconv α F zStar (z 0)) := by
  have hz_mem : ∀ s ∈ Ici (0 : ℝ), z s ∈ K :=
    fun s hs ↦ mem_of_globalProjField hne hcomp hconv hβ.le hz₀ hz_cont hz_deriv hs
  let V : ℝ → ℝ := fun s ↦ fukushimaLyapunov K hne hcomp hconv α F zStar (z s)
  let V' : ℝ → ℝ := fun s ↦ fukushimaDerivAt K hne hcomp hconv α β F F' zStar (z s)
  have hV_cont := continuousOn_fukushimaLyapunov_comp hne hcomp hconv α zStar hF hz_cont hz_mem
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hasFDerivAt_fukushimaLyapunov hne hcomp hconv α zStar
      (hF (z s) (hz_mem s hs))).comp_hasDerivWithinAt s (hz_deriv s hs)
  have hVle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(0 : ℝ) * V s := fun s hs ↦ by
    have hzs := hz_mem s hs
    have hd := fukushimaDerivAt_le_of_monotone hne hcomp hconv hα.le hβ.le hzStar.mem hzs
      hmono hF hF'
    have hm := hmono (z s) hzs zStar hzStar.mem
    have hvi := hzStar.inner_nonneg hzs
    rw [inner_sub_left] at hm
    have hinner_nn : 0 ≤ ⟪z s - zStar, F (z s)⟫_ℝ := by rw [real_inner_comm]; linarith
    linarith [mul_nonneg (mul_nonneg hα.le hβ.le) hinner_nn]
  have hVt : V t ≤ V 0 := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd hVle ht
  refine ⟨hVt, le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  rw [Real.sq_sqrt (mul_nonneg (by norm_num)
    (fukushimaLyapunov_nonneg hne hcomp hconv α F zStar hz₀))]
  linarith [half_norm_sub_sq_le_fukushimaLyapunov hne hcomp hconv α F zStar (hz_mem t ht)]

/-- **Classical `ε`-`δ` Lyapunov stability** on `K` for smooth monotone operators, valid for all
`0 < α` and `0 < β`. -/
theorem lyapunovStable_globalProjField_of_monotone {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F : E → E} {F' : E → E →L[ℝ] E} {zStar : E}
    (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z) (hF' : ContinuousOn F' K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ → E, z 0 ∈ K → ‖z 0 - zStar‖ < δ → ContinuousOn z (Ici 0) →
      (∀ t ∈ Ici 0,
        HasDerivWithinAt z (globalProjField K hne hcomp hconv α β F (z t)) (Ici t) t) →
      ∀ t ≥ 0, ‖z t - zStar‖ < ε := by
  have hV_contAt :=
    (hasFDerivAt_fukushimaLyapunov hne hcomp hconv α zStar (hF zStar hzStar.mem)).continuousAt
  have hV_zero := fukushimaLyapunov_self_of_isVariationalInequalitySol hne hcomp hconv hα hzStar
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hV_contAt (ε ^ 2 / 2) (half_pos (sq_pos_of_pos hε))
  refine ⟨δ, hδ_pos, fun z hz₀ hdist hz_cont hz_deriv t ht ↦ ?_⟩
  have hball := hδ (by simpa [dist_eq_norm] using hdist)
  rw [Real.dist_eq, hV_zero, sub_zero] at hball
  have hV0_lt : 2 * fukushimaLyapunov K hne hcomp hconv α F zStar (z 0) < ε ^ 2 := by
    linarith [(abs_lt.mp hball).2]
  have hV0_nn := fukushimaLyapunov_nonneg hne hcomp hconv α F zStar hz₀
  exact ((fukushimaLyapunov_le_of_monotone hne hcomp hconv hα hβ hzStar hmono hF hF' hz₀ hz_cont
    hz_deriv ht).2).trans_lt ((Real.sqrt_lt_sqrt (by positivity) hV0_lt).trans_eq
      (Real.sqrt_sq hε.le))

/-- **Unconditional-step-size global exponential decay** for smooth `ν`-strongly monotone
`L`-Lipschitz operators (`0 < α`, `0 < β`, `0 < ν`). -/
theorem fukushimaLyapunov_le_exp_of_stronglyMonotone {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β ν L : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) {F : E → E} {F' : E → E →L[ℝ] E} {zStar : E}
    (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K ν F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z) (hF' : ContinuousOn F' K)
    {z : ℝ → E} (hz₀ : z 0 ∈ K) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt z (globalProjField K hne hcomp hconv α β F (z t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let κ := min 1 (2 * α * ν / (1 + α ^ 2 * L ^ 2))
    0 < κ ∧
      fukushimaLyapunov K hne hcomp hconv α F zStar (z t) ≤
        fukushimaLyapunov K hne hcomp hconv α F zStar (z 0) * Real.exp (-(β * κ) * t) ∧
      ‖z t - zStar‖ ≤
        Real.sqrt (2 * fukushimaLyapunov K hne hcomp hconv α F zStar (z 0)) *
          Real.exp (-(β * κ / 2) * t) := by
  intro κ
  have hden_pos : 0 < 1 + α ^ 2 * L ^ 2 := by positivity
  have hκ_pos : 0 < κ := lt_min zero_lt_one (by positivity)
  have hz_mem : ∀ s ∈ Ici (0 : ℝ), z s ∈ K :=
    fun s hs ↦ mem_of_globalProjField hne hcomp hconv hβ.le hz₀ hz_cont hz_deriv hs
  have hmono := hstrong.isMonotoneOperatorOn hν.le
  let V : ℝ → ℝ := fun s ↦ fukushimaLyapunov K hne hcomp hconv α F zStar (z s)
  let V' : ℝ → ℝ := fun s ↦ fukushimaDerivAt K hne hcomp hconv α β F F' zStar (z s)
  have hV_cont := continuousOn_fukushimaLyapunov_comp hne hcomp hconv α zStar hF hz_cont hz_mem
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hasFDerivAt_fukushimaLyapunov hne hcomp hconv α zStar
      (hF (z s) (hz_mem s hs))).comp_hasDerivWithinAt s (hz_deriv s hs)
  have hVle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(β * κ) * V s := fun s hs ↦ by
    have hzs := hz_mem s hs
    have hd := fukushimaDerivAt_le_of_monotone hne hcomp hconv hα.le hβ.le hzStar.mem hzs
      hmono hF hF'
    have hstr := hstrong (z s) hzs zStar hzStar.mem
    have hvi : 0 ≤ ⟪z s - zStar, F zStar⟫_ℝ := by
      rw [real_inner_comm]; exact hzStar.inner_nonneg hzs
    have hsplit :
        ⟪z s - zStar, F (z s)⟫_ℝ =
          ⟪z s - zStar, F zStar⟫_ℝ + ⟪F (z s) - F zStar, z s - zStar⟫_ℝ := by
      rw [real_inner_comm (z s - zStar) (F (z s) - F zStar), ← inner_add_right, add_sub_cancel]
    have hκ_le2 : κ * ((1 + α ^ 2 * L ^ 2) / 2) ≤ α * ν :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [hden_pos.ne'])
    have hup := fukushimaLyapunov_le_of_lipschitzOn hne hcomp hconv hα.le hzStar hlip hzs
    have h1 : κ * (α * ⟪z s - zStar, F zStar⟫_ℝ) ≤ α * ⟪z s - zStar, F zStar⟫_ℝ :=
      mul_le_of_le_one_left (mul_nonneg hα.le hvi) (min_le_left _ _)
    have h2 : κ * (((1 + α ^ 2 * L ^ 2) / 2) * ‖z s - zStar‖ ^ 2) ≤
        α * ν * ‖z s - zStar‖ ^ 2 := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hκ_le2 (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left hup hκ_pos.le
    have hκV : κ * V s ≤ α * ⟪z s - zStar, F (z s)⟫_ℝ := by rw [hsplit]; nlinarith
    have h4 := mul_le_mul_of_nonpos_left hκV (neg_nonpos.mpr hβ.le)
    linarith [show -(α * β) * ⟪z s - zStar, F (z s)⟫_ℝ = -β * (α * ⟪z s - zStar, F (z s)⟫_ℝ) by
      ring, show -β * (κ * V s) = -(β * κ) * V s by ring]
  have hVt : V t ≤ V 0 * Real.exp (-(β * κ) * t) := by
    simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd hVle ht
  refine ⟨hκ_pos, hVt, le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)⟩
  have hV0_nn := fukushimaLyapunov_nonneg hne hcomp hconv α F zStar hz₀
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
    show (2 : ℕ) * (-(β * κ / 2) * t) = -(β * κ) * t by push_cast; ring]
  linarith [half_norm_sub_sq_le_fukushimaLyapunov hne hcomp hconv α F zStar (hz_mem t ht)]

/-- **Linear-prefactor global exponential decay** when `zStar ∈ K` satisfies `F zStar = 0`. -/
theorem norm_sub_le_exp_of_stronglyMonotone_eq_zero {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β ν L : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) {F : E → E} {F' : E → E →L[ℝ] E} {zStar : E}
    (hzStar : zStar ∈ K) (hFzStar : F zStar = 0)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K ν F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z) (hF' : ContinuousOn F' K)
    {z : ℝ → E} (hz₀ : z 0 ∈ K) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt z (globalProjField K hne hcomp hconv α β F (z t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let κ := min 1 (2 * α * ν / (1 + α ^ 2 * L ^ 2))
    ‖z t - zStar‖ ≤
      Real.sqrt (1 + α ^ 2 * L ^ 2) * ‖z 0 - zStar‖ * Real.exp (-(β * κ / 2) * t) := by
  intro κ
  have hvi : GameTheory.IsVariationalInequalitySol K F zStar :=
    GameTheory.isVariationalInequalitySol_iff.mpr ⟨hzStar, fun _ _ ↦ by simp [hFzStar]⟩
  have hmain := (fukushimaLyapunov_le_exp_of_stronglyMonotone hne hcomp hconv hα hβ hν hvi hstrong
    hlip hF hF' hz₀ hz_cont hz_deriv ht).2.2
  have hup := fukushimaLyapunov_le_of_lipschitzOn hne hcomp hconv hα.le hvi hlip hz₀
  rw [hFzStar, inner_zero_right, mul_zero, zero_add] at hup
  have hsqrt :
      Real.sqrt (2 * fukushimaLyapunov K hne hcomp hconv α F zStar (z 0)) ≤
        Real.sqrt (1 + α ^ 2 * L ^ 2) * ‖z 0 - zStar‖ := by
    calc Real.sqrt (2 * fukushimaLyapunov K hne hcomp hconv α F zStar (z 0))
        ≤ Real.sqrt ((1 + α ^ 2 * L ^ 2) * ‖z 0 - zStar‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (1 + α ^ 2 * L ^ 2) * ‖z 0 - zStar‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  exact hmain.trans (mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le)

end FukushimaGaoLyapunov

/-! ### 4. Gao Non-Smooth Radial Contraction -/

section GaoRadialContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gao pointwise radial contraction inequality** (without differentiability of `F`). -/
theorem inner_sub_hilbertProjection_radial_ge {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α ν L : ℝ} (hα : 0 ≤ α) {F : E → E}
    {zStar : E} (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K ν F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖) {z : E} (hz : z ∈ K) :
    (α * (4 * ν - α * L ^ 2) / 4) * ‖z - zStar‖ ^ 2 ≤
      ⟪z - zStar, z - GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)⟫_ℝ := by
  have hstep := inner_sub_hilbertProjection_step_ge hne hcomp hconv α F z hzStar.mem
  set u := z - zStar
  set zTilde := GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)
  set w := z - zTilde
  change ‖w‖ ^ 2 + α * ⟪u, F z⟫_ℝ ≤ ⟪u + α • F z, w⟫_ℝ at hstep
  have hdiff : α * (⟪F z, w⟫_ℝ - ⟪u, F z⟫_ℝ) = -(α * ⟪F z, u - w⟫_ℝ) := by
    rw [real_inner_comm (F z) u, ← inner_sub_right, show w - u = -(u - w) by abel,
      inner_neg_right, mul_neg]
  have h1 : ‖w‖ ^ 2 + α * ⟪F z, u - w⟫_ℝ ≤ ⟪u, w⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left] at hstep
    linarith
  have hsplit_Fz :
      α * ⟪F z, u - w⟫_ℝ =
        α * ⟪F z - F zStar, u⟫_ℝ - α * ⟪F z - F zStar, w⟫_ℝ + α * ⟪F zStar, zTilde - zStar⟫_ℝ := by
    conv_lhs => rw [show F z = (F z - F zStar) + F zStar by abel]
    rw [inner_add_left, inner_sub_right, show u - w = zTilde - zStar by dsimp only [u, w]; abel]
    ring
  have hvi := mul_nonneg hα
    (hzStar.inner_nonneg (GameTheory.hilbertProjection_mem K hne hcomp hconv (z - α • F z)))
  have hstr := mul_le_mul_of_nonneg_left (hstrong z hz zStar hzStar.mem) hα
  have hyoung : α * ⟪F z - F zStar, w⟫_ℝ ≤ ‖w‖ ^ 2 + (α ^ 2 / 4) * ‖F z - F zStar‖ ^ 2 := by
    have hsq := sq_nonneg ‖w - (α / 2) • (F z - F zStar)‖
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F z - F zStar) w, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hsq
    linarith
  have hF_sq : ‖F z - F zStar‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hlip z hz zStar hzStar.mem) 2).trans_eq (mul_pow _ _ 2)
  have hF_scaled :
      (α ^ 2 / 4) * ‖F z - F zStar‖ ^ 2 ≤ (α ^ 2 * L ^ 2 / 4) * ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hF_sq (by positivity)).trans_eq (by ring)
  have hcoef :
      α * (ν * ‖u‖ ^ 2) - (α ^ 2 * L ^ 2 / 4) * ‖u‖ ^ 2 =
        (α * (4 * ν - α * L ^ 2) / 4) * ‖u‖ ^ 2 := by
    ring
  linarith [hcoef]

/-- **Gao non-smooth trajectory exponential bound on `[0, T]`** (sharp `/ 4` exponent). -/
theorem norm_sub_le_exp_Icc_of_globalProjField_stronglyMonotone {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β ν L T : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {F : E → E} {zStar : E} (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K ν F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {z : ℝ → E} (hz₀ : z 0 ∈ K) (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt z (globalProjField K hne hcomp hconv α β F (z t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z t - zStar‖ ≤
      ‖z 0 - zStar‖ * Real.exp (-(α * β * (4 * ν - α * L ^ 2) / 4) * t) := by
  have hz_mem : ∀ s ∈ Icc 0 T, z s ∈ K :=
    fun s hs ↦ mem_of_globalProjField_Icc hne hcomp hconv hβ hz₀ hz_cont hz_deriv hs
  let W : ℝ → ℝ := fun s ↦ ‖z s - zStar‖ ^ 2
  let W' : ℝ → ℝ := fun s ↦
    2 * ⟪z s - zStar, globalProjField K hne hcomp hconv α β F (z s)⟫_ℝ
  have hW_cont : ContinuousOn W (Icc 0 T) := ((hz_cont.sub continuousOn_const).norm).pow 2
  have hW_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt W (W' s) (Ici s) s :=
    fun s hs ↦ ODE.hasDerivWithinAt_norm_sq ((hz_deriv s hs).sub_const zStar)
  have hW_le : ∀ s ∈ Ico 0 T, W' s ≤ -(α * β * (4 * ν - α * L ^ 2) / 2) * W s := fun s hs ↦ by
    have hrad := inner_sub_hilbertProjection_radial_ge hne hcomp hconv hα hzStar hstrong hlip
      (hz_mem s (Ico_subset_Icc_self hs))
    dsimp only [W', W]
    rw [globalProjField_def,
      show GameTheory.hilbertProjection K hne hcomp hconv (z s - α • F (z s)) - z s =
        -(z s - GameTheory.hilbertProjection K hne hcomp hconv (z s - α • F (z s))) by abel,
      smul_neg, inner_neg_right, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonpos_left hrad (show -(2 * β) ≤ 0 by linarith)
    linarith
  have hWt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le ht
  dsimp only [W] at hWt
  rw [sub_zero] at hWt
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  rw [mul_pow, ← Real.exp_nat_mul,
    show (2 : ℕ) * (-(α * β * (4 * ν - α * L ^ 2) / 4) * t) =
      -(α * β * (4 * ν - α * L ^ 2) / 2 * t) by push_cast; ring]
  exact hWt

/-- **Gao non-smooth global radial contraction on `[0, ∞)`** (sharp `/ 4` exponent). -/
theorem norm_sub_le_exp_of_globalProjField_stronglyMonotone {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β ν L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {F : E → E} {zStar : E} (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K ν F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {z : ℝ → E} (hz₀ : z 0 ∈ K) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt z (globalProjField K hne hcomp hconv α β F (z t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t - zStar‖ ≤
      ‖z 0 - zStar‖ * Real.exp (-(α * β * (4 * ν - α * L ^ 2) / 4) * t) :=
  norm_sub_le_exp_Icc_of_globalProjField_stronglyMonotone hne hcomp hconv hα hβ hzStar hstrong
    hlip hz₀ (hz_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hz_deriv s hs.1) ⟨ht, le_rfl⟩

/-- **Gao `/ 8`-rate radial contraction corollary** under `α * L ^ 2 ≤ 4 * ν`. -/
theorem norm_sub_le_exp_div_eight_of_globalProjField_stronglyMonotone {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {α β ν L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hstep : α * L ^ 2 ≤ 4 * ν)
    {F : E → E} {zStar : E} (hzStar : GameTheory.IsVariationalInequalitySol K F zStar)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K ν F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {z : ℝ → E} (hz₀ : z 0 ∈ K) (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt z (globalProjField K hne hcomp hconv α β F (z t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t - zStar‖ ≤
      ‖z 0 - zStar‖ * Real.exp (-(α * β * (4 * ν - α * L ^ 2) / 8) * t) := by
  have h4 := norm_sub_le_exp_of_globalProjField_stronglyMonotone hne hcomp hconv hα hβ hzStar
    hstrong hlip hz₀ hz_cont hz_deriv ht
  have hnonneg : 0 ≤ α * β * (4 * ν - α * L ^ 2) * t :=
    mul_nonneg (mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.mpr hstep)) ht
  exact h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))

end GaoRadialContraction

/-! ### 5. Active-Boundary and Step-Size Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Affine strongly monotone planar operator $F(x_0, x_1) = (x_0 - x_1 + 2, x_0 + x_1 - 1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def activeBoundaryField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - x 1 + 2, x 0 + x 1 - 1]

/-- Definitional unfolding of `PaperLib.Optimization.activeBoundaryField`. -/
theorem activeBoundaryField_def (x : EuclideanSpace ℝ (Fin 2)) :
    activeBoundaryField x = WithLp.toLp 2 ![x 0 - x 1 + 2, x 0 + x 1 - 1] :=
  rfl

@[simp, grind =]
theorem activeBoundaryField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    activeBoundaryField x 0 = x 0 - x 1 + 2 :=
  rfl

@[simp, grind =]
theorem activeBoundaryField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    activeBoundaryField x 1 = x 0 + x 1 - 1 :=
  rfl

private lemma norm_activeBoundaryField_sub_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖activeBoundaryField x - activeBoundaryField y‖ ^ 2 = 2 * ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, activeBoundaryField_apply_zero, activeBoundaryField_apply_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- `PaperLib.Optimization.activeBoundaryField` is `1`-strongly monotone on every `K`. -/
theorem isStronglyMonotoneOperatorOn_activeBoundaryField (K : Set (EuclideanSpace ℝ (Fin 2))) :
    GameTheory.IsStronglyMonotoneOperatorOn K 1 activeBoundaryField := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, activeBoundaryField_apply_zero, activeBoundaryField_apply_one,
    star_trivial, Real.norm_eq_abs, sq_abs]
  linarith

/-- `PaperLib.Optimization.activeBoundaryField` is globally `√2`-Lipschitz on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_activeBoundaryField :
    LipschitzWith (Real.toNNReal (Real.sqrt 2)) activeBoundaryField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by norm_num), norm_activeBoundaryField_sub_sq]

/-- Constant continuous linear derivative of `PaperLib.Optimization.activeBoundaryField`. -/
@[expose] noncomputable def activeBoundaryFDeriv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight ![-1, 0] +
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight ![0, 1]) ∘L
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap

/-- `PaperLib.Optimization.activeBoundaryField` has constant Fréchet derivative
`activeBoundaryFDeriv`. -/
theorem hasFDerivAt_activeBoundaryField (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt activeBoundaryField activeBoundaryFDeriv z := by
  have heq : activeBoundaryField =
      fun x ↦ activeBoundaryFDeriv x + WithLp.toLp 2 ![(2 : ℝ), -1] := by
    ext x i; fin_cases i <;> simp [activeBoundaryField_def, activeBoundaryFDeriv] <;> ring
  rw [heq]
  exact activeBoundaryFDeriv.hasFDerivAt.add_const _

/-- On `euclidNonnegOrthant 2`, `WithLp.toLp 2 ![0, 1]` is the unique variational inequality
solution of `activeBoundaryField`, with nonzero boundary residual
`activeBoundaryField ![0, 1] ≠ 0`. -/
theorem isVariationalInequalitySol_euclidNonnegOrthant_activeBoundaryField_iff
    (x : EuclideanSpace ℝ (Fin 2)) :
    (GameTheory.IsVariationalInequalitySol (euclidNonnegOrthant 2) activeBoundaryField x ↔
      x = WithLp.toLp 2 ![(0 : ℝ), 1]) ∧
      activeBoundaryField (WithLp.toLp 2 ![(0 : ℝ), 1]) ≠ 0 := by
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hzStar_sol :
      GameTheory.IsVariationalInequalitySol (euclidNonnegOrthant 2) activeBoundaryField zStar := by
    rw [GameTheory.isVariationalInequalitySol_iff, mem_euclidNonnegOrthant_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [zStar], fun y hy ↦ ?_⟩
    rw [mem_euclidNonnegOrthant_iff] at hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hy0 := hy 0
    simp only [zStar, star_trivial, PiLp.sub_apply, activeBoundaryField_apply_zero,
      activeBoundaryField_apply_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hstrict :=
    (isStronglyMonotoneOperatorOn_activeBoundaryField
      (euclidNonnegOrthant 2)).isStrictlyMonotoneOperatorOn one_pos
  refine ⟨⟨fun hx ↦
    GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      hstrict hx hzStar_sol, fun h ↦ h ▸ hzStar_sol⟩, fun h0 ↦ ?_⟩
  have hval : activeBoundaryField zStar 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v ↦ v 0) h0
  norm_num [zStar] at hval

/-- **Active-boundary global flow witness**: Xia–Wang infeasible approach from `(-1, -1)` and
Fukushima–Gao global exponential decay to `(0, 1)` on `euclidNonnegOrthant 2`. -/
private theorem activeBoundaryField_feasibility_and_lyapunov_witness :
    let hne := nonempty_euclidNonnegOrthant 2
    let hcomp := (isClosed_euclidNonnegOrthant 2).isComplete
    let hconv := convex_euclidNonnegOrthant 2
    let hlip := lipschitzWith_globalProjField hne hcomp hconv 1 1 lipschitzWith_activeBoundaryField
    let Φ := TauCeti.flowOfLipschitz
      (globalProjField (euclidNonnegOrthant 2) hne hcomp hconv 1 1 activeBoundaryField) hlip
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -1]
    let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    x₀ ∉ euclidNonnegOrthant 2 ∧
      (∀ t ≥ 0,
        ‖Φ t x₀ - GameTheory.hilbertProjection (euclidNonnegOrthant 2) hne hcomp hconv (Φ t x₀)‖ ≤
          Real.sqrt 2 * Real.exp (-t)) ∧
      (∀ z₀ ∈ euclidNonnegOrthant 2, ∀ t ≥ 0,
        Φ t z₀ ∈ euclidNonnegOrthant 2 ∧
          ‖Φ t z₀ - zStar‖ ≤
            Real.sqrt
                (2 * fukushimaLyapunov (euclidNonnegOrthant 2) hne hcomp hconv 1 activeBoundaryField
                  zStar z₀) *
              Real.exp (-(1 / 3 : ℝ) * t)) := by
  intro hne hcomp hconv hlip Φ x₀ zStar
  have hx₀_notMem : x₀ ∉ euclidNonnegOrthant 2 := by
    rw [mem_euclidNonnegOrthant_iff]; intro h; have h0 := h 0; norm_num [x₀] at h0
  have hx₀_dist :
      ‖x₀ - GameTheory.hilbertProjection (euclidNonnegOrthant 2) hne hcomp hconv x₀‖ =
        Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x₀, PiLp.sub_apply, hilbertProjection_euclidNonnegOrthant_apply, Real.norm_eq_abs,
      sq_abs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hx₀_notMem, fun t ht ↦ ?_, fun z₀ hz₀ t ht ↦ ?_⟩
  · have htraj := norm_sub_hilbertProjection_le_exp_of_globalProjField hne hcomp hconv zero_le_one
      (x := fun s ↦ Φ s x₀)
      (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hlip x₀ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hlip x₀ s).hasDerivWithinAt) ht
    simpa only [Flow.map_zero_apply, hx₀_dist, neg_one_mul] using htraj
  · have hz₀_init : Φ 0 z₀ ∈ euclidNonnegOrthant 2 := by simpa using hz₀
    have hcont : ContinuousOn (fun s ↦ Φ s z₀) (Ici 0) :=
      fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hlip z₀ s).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ Φ s z₀)
        (globalProjField (euclidNonnegOrthant 2) hne hcomp hconv 1 1 activeBoundaryField (Φ s z₀))
        (Ici s) s :=
      fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hlip z₀ s).hasDerivWithinAt
    have hmem := mem_of_globalProjField hne hcomp hconv zero_le_one hz₀_init hcont hderiv ht
    have hzStar_sol :=
      ((isVariationalInequalitySol_euclidNonnegOrthant_activeBoundaryField_iff zStar).1).mpr rfl
    have hlip_on : ∀ x ∈ euclidNonnegOrthant 2, ∀ y ∈ euclidNonnegOrthant 2,
        ‖activeBoundaryField x - activeBoundaryField y‖ ≤ Real.sqrt 2 * ‖x - y‖ := by
      intro x _ y _
      have h := lipschitzWith_activeBoundaryField.dist_le_mul x y
      rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), dist_eq_norm, dist_eq_norm] at h
    have hfuk := (fukushimaLyapunov_le_exp_of_stronglyMonotone hne hcomp hconv one_pos one_pos
      one_pos hzStar_sol (isStronglyMonotoneOperatorOn_activeBoundaryField (euclidNonnegOrthant 2))
      hlip_on (fun w _ ↦ hasFDerivAt_activeBoundaryField w) continuousOn_const hz₀_init hcont
      hderiv ht).2.2
    have hrate :
        (1 : ℝ) * min 1 (2 * 1 * 1 / (1 + 1 ^ 2 * (Real.sqrt 2) ^ 2)) / 2 = 1 / 3 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [Flow.map_zero_apply, hrate] at hfuk
    exact ⟨hmem, hfuk⟩

/-- Strongly monotone planar operator $H(x_0, x_1) = (x_0 - 10 x_1, 10 x_0 + x_1)$
($L = \sqrt{101}$, $\nu = 1$, threshold $4\nu / L^2 = 4 / 101$). -/
@[expose] def largeSkewField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - 10 * x 1, 10 * x 0 + x 1]

/-- Definitional unfolding of `PaperLib.Optimization.largeSkewField`. -/
theorem largeSkewField_def (x : EuclideanSpace ℝ (Fin 2)) :
    largeSkewField x = WithLp.toLp 2 ![x 0 - 10 * x 1, 10 * x 0 + x 1] :=
  rfl

@[simp, grind =]
theorem largeSkewField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    largeSkewField x 0 = x 0 - 10 * x 1 :=
  rfl

@[simp, grind =]
theorem largeSkewField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    largeSkewField x 1 = 10 * x 0 + x 1 :=
  rfl

/-- `PaperLib.Optimization.largeSkewField` is `1`-strongly monotone on every `K`. -/
theorem isStronglyMonotoneOperatorOn_largeSkewField (K : Set (EuclideanSpace ℝ (Fin 2))) :
    GameTheory.IsStronglyMonotoneOperatorOn K 1 largeSkewField := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, largeSkewField_apply_zero, largeSkewField_apply_one, star_trivial,
    Real.norm_eq_abs, sq_abs]
  linarith

/-- `PaperLib.Optimization.largeSkewField` scales Euclidean distances by the exact factor
`√101`. -/
theorem norm_largeSkewField_sub_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖largeSkewField x - largeSkewField y‖ = Real.sqrt 101 * ‖x - y‖ := by
  have hsq : ‖largeSkewField x - largeSkewField y‖ ^ 2 = (Real.sqrt 101 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, largeSkewField_apply_zero, largeSkewField_apply_one,
      Real.norm_eq_abs, sq_abs]
    ring
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Constant continuous linear derivative of `PaperLib.Optimization.largeSkewField`. -/
@[expose] noncomputable def largeSkewFDeriv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight ![-10, 0] +
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight ![0, 10]) ∘L
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap

private lemma hasFDerivAt_largeSkewField (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt largeSkewField largeSkewFDeriv z := by
  have heq : largeSkewField = largeSkewFDeriv := by
    ext x i; fin_cases i <;> simp [largeSkewField_def, largeSkewFDeriv] <;> ring
  rw [heq]; exact largeSkewFDeriv.hasFDerivAt

/-- On `euclidNonnegOrthant 2`, `0` is the unique variational inequality solution of
`largeSkewField`. -/
theorem isVariationalInequalitySol_euclidNonnegOrthant_largeSkewField_iff
    (x : EuclideanSpace ℝ (Fin 2)) :
    GameTheory.IsVariationalInequalitySol (euclidNonnegOrthant 2) largeSkewField x ↔ x = 0 := by
  have h0_sol : GameTheory.IsVariationalInequalitySol (euclidNonnegOrthant 2) largeSkewField 0 := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨zero_mem_euclidNonnegOrthant 2, fun _ _ ↦ ?_⟩
    have hzero : largeSkewField 0 = 0 := by ext i; fin_cases i <;> simp
    simp [hzero]
  refine ⟨fun hx ↦ GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    ((isStronglyMonotoneOperatorOn_largeSkewField
      (euclidNonnegOrthant 2)).isStrictlyMonotoneOperatorOn
      one_pos) hx h0_sol, fun h ↦ h ▸ h0_sol⟩

/-- **Step-size sharpness witness beyond `4 * ν / L ^ 2`**: at `α = 1 > 4 / 101` and
`z = (1 / 5, 1) ∈ euclidNonnegOrthant 2`, `⟪z - 0, z - P_K (z - α • H z)⟫_ℝ = -24 / 25 < 0`, while
`fukushimaLyapunov` strictly dissipates at rate `-2452 / 25 < 0`. -/
private theorem largeSkewField_radial_contraction_sharpness_witness :
    let hne := nonempty_euclidNonnegOrthant 2
    let hcomp := (isClosed_euclidNonnegOrthant 2).isComplete
    let hconv := convex_euclidNonnegOrthant 2
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 5 : ℝ), 1]
    z ∈ euclidNonnegOrthant 2 ∧
      (4 * (1 : ℝ) / (Real.sqrt 101) ^ 2 < 1) ∧
      ⟪z - 0,
          z - GameTheory.hilbertProjection (euclidNonnegOrthant 2) hne hcomp hconv
            (z - (1 : ℝ) • largeSkewField z)⟫_ℝ = -24 / 25 ∧
      ∃ Df : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        HasFDerivAt
          (fukushimaLyapunov (euclidNonnegOrthant 2) hne hcomp hconv 1 largeSkewField 0) Df z ∧
        Df (globalProjField (euclidNonnegOrthant 2) hne hcomp hconv 1 1 largeSkewField z) =
          -2452 / 25 := by
  intro hne hcomp hconv z
  have hz_mem : z ∈ euclidNonnegOrthant 2 := by
    rw [mem_euclidNonnegOrthant_iff]; intro i; fin_cases i <;> norm_num [z]
  have hthresh : 4 * (1 : ℝ) / (Real.sqrt 101) ^ 2 < 1 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrad :
      ⟪z - 0,
          z - GameTheory.hilbertProjection (euclidNonnegOrthant 2) hne hcomp hconv
            (z - (1 : ℝ) • largeSkewField z)⟫_ℝ = -24 / 25 := by
    rw [sub_zero, one_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [z, star_trivial, PiLp.sub_apply, hilbertProjection_euclidNonnegOrthant_apply,
      largeSkewField_apply_zero, largeSkewField_apply_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  refine ⟨hz_mem, hthresh, hrad, _,
    hasFDerivAt_fukushimaLyapunov hne hcomp hconv 1 0 (hasFDerivAt_largeSkewField z), ?_⟩
  set zTilde :=
    GameTheory.hilbertProjection (euclidNonnegOrthant 2) hne hcomp hconv
      (z - (1 : ℝ) • largeSkewField z)
  have hFDeriv_apply (v : EuclideanSpace ℝ (Fin 2)) : largeSkewFDeriv v = largeSkewField v := by
    ext i; fin_cases i <;> simp [largeSkewField_def, largeSkewFDeriv] <;> ring
  simp only [globalProjField_def, one_smul, sub_zero, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, hFDeriv_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [zTilde, z, one_smul, star_trivial, PiLp.add_apply, PiLp.sub_apply,
    hilbertProjection_euclidNonnegOrthant_apply, largeSkewField_apply_zero,
    largeSkewField_apply_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end PlanarWitnesses

end PaperLib.Optimization
