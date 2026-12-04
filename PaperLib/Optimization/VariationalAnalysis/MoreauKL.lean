/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Kurdyka–Łojasiewicz Exponent Transfer for High-Order Moreau Envelopes

This module proves the Kurdyka–Łojasiewicz (`KL`) exponent transfer theorems for the joint
high-order proximal potential $\Phi(x, y) := \varphi(y) + \frac{1}{p\gamma}\|x - y\|^p$ on the
$L^2$ product space `WithLp 2 (E × E)` and for the high-order Moreau envelope (`HOME`)
$\varphi_\gamma^p$, together with their one-sided counterparts and sharpness witnesses:

1. **Joint high-order proximal potential and limiting subdifferential calculus**:
   `VariationalAnalysis.highOrderProxJoint` wraps `highOrderProxObj` on `WithLp 2 (E × E)`, and
   `VariationalAnalysis.mem_limitingSubdiff_highOrderProxJoint_iff` characterizes
   `limitingSubdiff (highOrderProxJoint φ p γ) z` exactly via coordinate projections and smooth
   perturbation.
2. **KL exponent transfer to the joint proximal potential**:
   for $1 < p$, $\gamma > 0$, and $\theta \in [(p - 1) / p, 1)$, if `φ` satisfies
   `HasTwoSidedLojasiewiczAt φ x₀ θ` (resp. one-sided `HasSubdiffLojasiewiczAt φ x₀ θ`), then
   `highOrderProxJoint φ p γ` satisfies `HasTwoSidedLojasiewiczAt` (resp. `HasSubdiffLojasiewiczAt`)
   at `WithLp.toLp 2 (x₀, x₀)` with the same exponent $\theta$; off the diagonal ($x \neq y$),
   noncriticality gives every exponent $\theta \in [0, 1)$.
3. **KL exponent transfer to the high-order Moreau envelope**:
   in a finite-dimensional real inner product space, for proper lower semicontinuous `φ`, $1 < p$,
   $0 < \gamma < \mathrm{highOrderProxThreshold}\,\varphi\,p$, and $\theta \in [(p - 1) / p, 1)$,
   `HasTwoSidedLojasiewiczAt φ x₀ θ` (resp. `HasSubdiffLojasiewiczAt φ x₀ θ`) transfers to
   `HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ` (resp. `HasSubdiffLojasiewiczAt`),
   both at proximal fixed points `x₀ ∈ proxFixedSet φ p γ` and unconditionally at arbitrary `x₀`.
4. **`[Nontrivial]` non-vacuity and sharpness witnesses**:
   $\varphi(x) = x^2$ ($p = 2$, $\gamma = 1$, $\theta = 1/2$) witnesses positive exponent
   preservation, while $\varphi(x) = |x|$ ($p = 2$, $\gamma = 1$) satisfies Łojasiewicz at $0$
   with exponent $0$ yet fails Łojasiewicz at $0$ with exponent $0$ for both
   `highOrderMoreauEnv φ 2 1` and `highOrderProxJoint φ 2 1`, proving sharpness of the
   threshold $\theta \ge (p - 1) / p$.

## Main declarations

- `VariationalAnalysis.highOrderProxJoint`, `VariationalAnalysis.highOrderProxJoint_def`,
  `VariationalAnalysis.highOrderProxJoint_apply`,
  `VariationalAnalysis.mem_limitingSubdiff_highOrderProxJoint_iff`.
- `VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderProxJoint_of_ne`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderProxJoint_diag`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderProxJoint_of_forall`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_highOrderProxJoint_diag`.
- `VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderMoreauEnv`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderMoreauEnv_of_forall`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_highOrderMoreauEnv`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_highOrderMoreauEnv_of_forall`.
- `VariationalAnalysis.exists_nontrivial_hasTwoSidedLojasiewiczAt_highOrderMoreau`,
  `VariationalAnalysis.exists_nontrivial_not_hasTwoSidedLojasiewiczAt_highOrderMoreau_zero`.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Joint High-Order Proximal Potential and Limiting Subdifferential Calculus -/

section JointPotential

/-- The joint high-order proximal potential `(x, y) ↦ highOrderProxObj φ p γ x y` viewed as a
function on the `L^2` product space `WithLp 2 (E × E)`. -/
noncomputable def highOrderProxJoint {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) (p γ : ℝ) (z : WithLp 2 (E × E)) : EReal :=
  highOrderProxObj φ p γ z.fst z.snd

/-- Definitional unfolding of `VariationalAnalysis.highOrderProxJoint`. -/
theorem highOrderProxJoint_def {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) (p γ : ℝ) :
    highOrderProxJoint φ p γ =
      fun z : WithLp 2 (E × E) ↦ highOrderProxObj φ p γ z.fst z.snd := rfl

/-- Componentwise evaluation of `VariationalAnalysis.highOrderProxJoint`. -/
@[simp, grind =]
theorem highOrderProxJoint_apply {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) (p γ : ℝ) (z : WithLp 2 (E × E)) :
    highOrderProxJoint φ p γ z = highOrderProxObj φ p γ z.fst z.snd := rfl

private noncomputable def withLpInl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] WithLp 2 (E × E) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm :
      E × E →L[ℝ] WithLp 2 (E × E)).comp (ContinuousLinearMap.inl ℝ E E)

private noncomputable def withLpInr (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] WithLp 2 (E × E) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm :
      E × E →L[ℝ] WithLp 2 (E × E)).comp (ContinuousLinearMap.inr ℝ E E)

private lemma norm_comp_withLpInl_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : WithLp 2 (E × E) →L[ℝ] ℝ) :
    ‖ξ.comp (withLpInl E)‖ ≤ ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun u ↦ by
    calc ‖(ξ.comp (withLpInl E)) u‖
        = ‖ξ (WithLp.toLp 2 (u, (0 : E)))‖ := rfl
      _ ≤ ‖ξ‖ * ‖WithLp.toLp 2 (u, (0 : E))‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ‖u‖ := by rw [WithLp.norm_toLp_fst]

private lemma norm_comp_withLpInr_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : WithLp 2 (E × E) →L[ℝ] ℝ) :
    ‖ξ.comp (withLpInr E)‖ ≤ ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun v ↦ by
    calc ‖(ξ.comp (withLpInr E)) v‖
        = ‖ξ (WithLp.toLp 2 ((0 : E), v))‖ := rfl
      _ ≤ ‖ξ‖ * ‖WithLp.toLp 2 ((0 : E), v)‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ‖v‖ := by rw [WithLp.norm_toLp_snd]

/-- Exact limiting-subdifferential characterization of `highOrderProxJoint φ p γ` on
`WithLp 2 (E × E)` for `1 < p` and `0 < γ`: `ξ ∈ limitingSubdiff (highOrderProxJoint φ p γ) z`
if and only if its first-coordinate restriction equals `((1 / γ) * ‖z.fst - z.snd‖ ^ (p - 2)) •
innerSL ℝ (z.fst - z.snd)` and its second-coordinate restriction plus that vector lies in
`limitingSubdiff φ z.snd`. -/
theorem mem_limitingSubdiff_highOrderProxJoint_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {p γ : ℝ} (hp : 1 < p)
    {z : WithLp 2 (E × E)} {ξ : WithLp 2 (E × E) →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (highOrderProxJoint φ p γ) z ↔
      ξ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm :
          E × E →L[ℝ] WithLp 2 (E × E)).comp (ContinuousLinearMap.inl ℝ E E)) =
        ((1 / γ) * ‖z.fst - z.snd‖ ^ (p - 2)) • innerSL ℝ (z.fst - z.snd) ∧
      ξ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm :
          E × E →L[ℝ] WithLp 2 (E × E)).comp (ContinuousLinearMap.inr ℝ E E)) +
        ((1 / γ) * ‖z.fst - z.snd‖ ^ (p - 2)) • innerSL ℝ (z.fst - z.snd) ∈
        limitingSubdiff φ z.snd := by
  let swap : WithLp 2 (E × E) ≃L[ℝ] WithLp 2 (E × E) :=
    (LinearIsometryEquiv.withLpProdComm 2 ℝ E E).toContinuousLinearEquiv
  let q : WithLp 2 (E × E) → ℝ := fun w ↦ ‖w.snd - w.fst‖ ^ p / (p * γ)
  let diffMap : WithLp 2 (E × E) →L[ℝ] E := WithLp.sndL 2 ℝ E E - WithLp.fstL 2 ℝ E E
  have hq_cd : ContDiff ℝ 1 q := by
    have h1 : ContDiff ℝ 1 (fun u : E ↦ ‖u‖ ^ p / (p * γ)) := by
      have h0 : (fun u : E ↦ ‖u‖ ^ p / (p * γ)) = fun u : E ↦ (‖u‖ ^ p / p) / γ := by
        ext u; ring
      rw [h0]
      exact (contDiff_one_rpow_norm_div hp).div_const γ
    exact h1.comp diffMap.contDiff
  let g' : E →L[ℝ] ℝ := ((1 / γ) * ‖z.fst - z.snd‖ ^ (p - 2)) • innerSL ℝ (z.fst - z.snd)
  have hq_fd : HasFDerivAt q (g'.comp diffMap) (swap z) := by
    have hbase : HasFDerivAt (fun u : E ↦ (‖u‖ ^ p / p) / γ) g' (z.fst - z.snd) := by
      convert (hasFDerivAt_rpow_norm_div (z.fst - z.snd) hp).const_mul γ⁻¹ using 1
      · ext u; ring
      · ext v
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, g']
        ring
    have hcomp := hbase.comp (swap z) diffMap.hasFDerivAt
    convert hcomp using 1
    ext w
    simp only [Function.comp_apply, q, diffMap, sub_apply, WithLp.sndL_apply, WithLp.fstL_apply]
    ring
  have hfun : highOrderProxJoint φ p γ =
      (fun w : WithLp 2 (E × E) ↦ φ w.fst + (q w : EReal)) ∘ swap := by
    ext w
    simp only [Function.comp_apply, highOrderProxJoint_apply, highOrderProxObj_apply, q]
    have h1 : (swap w).fst = w.snd := rfl
    have h2 : (swap w).snd = w.fst := rfl
    rw [h1, h2]
  have hcomp_eq : ξ = (ξ.comp (swap : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E))).comp
      (swap : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E)) := by
    ext w; rfl
  have hstep : ξ ∈ limitingSubdiff (highOrderProxJoint φ p γ) z ↔
      ξ.comp (swap : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E)) ∈
        limitingSubdiff (fun w : WithLp 2 (E × E) ↦ φ w.fst + (q w : EReal)) (swap z) := by
    conv_lhs => rw [hfun, hcomp_eq]
    exact mem_limitingSubdiff_comp_continuousLinearEquiv swap
  rw [hstep, mem_limitingSubdiff_withLp_fst_add_coe_iff (hq_cd.contDiffAt), hq_fd.fderiv]
  have h_swap_inl : (ξ.comp (swap : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E)) -
        g'.comp diffMap).comp (withLpInl E) =
      ξ.comp (withLpInr E) + g' := by
    ext v
    simp [swap, withLpInl, withLpInr, diffMap, g', sub_eq_add_neg]
  have h_swap_inr_ξ :
      (ξ.comp (swap : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E))).comp (withLpInr E) =
        ξ.comp (withLpInl E) := by
    ext v; simp [swap, withLpInl, withLpInr]
  have h_swap_inr_g : (g'.comp diffMap).comp (withLpInr E) = g' := by
    ext v; simp [withLpInr, diffMap, g']
  change ((ξ.comp (swap : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E)) -
      g'.comp diffMap).comp (withLpInl E)) ∈ limitingSubdiff φ (swap z).fst ∧
    (ξ.comp (swap : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E))).comp (withLpInr E) =
      (g'.comp diffMap).comp (withLpInr E) ↔
    ξ.comp (withLpInl E) = g' ∧ ξ.comp (withLpInr E) + g' ∈ limitingSubdiff φ z.snd
  rw [h_swap_inl, h_swap_inr_ξ, h_swap_inr_g, show (swap z).fst = z.snd from rfl, and_comm]

end JointPotential

/-! ### KL Exponent Transfer to the Joint High-Order Proximal Potential -/

section JointKL

private lemma p_mul_theta_ge_p_sub_one {p θ : ℝ} (hp : 1 < p)
    (hθ : (p - 1) / p ≤ θ) : p - 1 ≤ p * θ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  calc p - 1 = p * ((p - 1) / p) := by field_simp [hp_pos.ne']
    _ ≤ p * θ := mul_le_mul_of_nonneg_left hθ hp_pos.le

private lemma theta_mem_Ioo_of_Ico {p θ : ℝ} (hp : 1 < p)
    (hθ : θ ∈ Set.Ico ((p - 1) / p) 1) : θ ∈ Set.Ioo 0 1 :=
  ⟨(div_pos (sub_pos.2 hp) (zero_lt_one.trans hp)).trans_le hθ.1, hθ.2⟩

private lemma rpow_pen_div_le {p γ θ d n : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hθ_lo : (p - 1) / p ≤ θ) (hθ_pos : 0 < θ) (hd_nn : 0 ≤ d) (hd_le : d ≤ 1)
    (hn : n = (1 / γ) * d ^ (p - 1)) :
    (d ^ p / (p * γ)) ^ θ ≤ ((p * γ) ^ (-θ) * γ) * n := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpθ : p - 1 ≤ p * θ := p_mul_theta_ge_p_sub_one hp hθ_lo
  have hpow_le : d ^ (p * θ) ≤ d ^ (p - 1) := by
    rcases eq_or_lt_of_le hd_nn with rfl | hpos
    · rw [Real.zero_rpow (mul_pos hp_pos hθ_pos).ne', Real.zero_rpow (sub_pos.2 hp).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hd_le hpθ
  calc (d ^ p / (p * γ)) ^ θ
      = (d ^ p) ^ θ / (p * γ) ^ θ :=
        Real.div_rpow (Real.rpow_nonneg hd_nn p) (mul_pos hp_pos hγ).le θ
    _ = (p * γ) ^ (-θ) * d ^ (p * θ) := by
        rw [← Real.rpow_mul hd_nn, div_eq_mul_inv,
          ← Real.rpow_neg (mul_pos hp_pos hγ).le, mul_comm]
    _ ≤ (p * γ) ^ (-θ) * d ^ (p - 1) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (mul_pos hp_pos hγ).le _)
    _ = ((p * γ) ^ (-θ) * γ) * ((1 / γ) * d ^ (p - 1)) := by field_simp [hγ.ne']
    _ = ((p * γ) ^ (-θ) * γ) * n := by rw [← hn]

/-- Off the diagonal (`z.fst ≠ z.snd`), the joint potential `highOrderProxJoint φ p γ` is
automatically noncritical (`0 ∉ limitingSubdiff`), and therefore satisfies
`HasTwoSidedLojasiewiczAt` at `z` for every exponent `θ ∈ Set.Ico 0 1` whenever `φ z.snd` is
finite. -/
theorem hasTwoSidedLojasiewiczAt_highOrderProxJoint_of_ne {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {p γ θ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    {z : WithLp 2 (E × E)} (hne : z.fst ≠ z.snd)
    (hbot : φ z.snd ≠ ⊥) (htop : φ z.snd ≠ ⊤) (hθ : θ ∈ Set.Ico 0 1) :
    HasTwoSidedLojasiewiczAt (highOrderProxJoint φ p γ) z θ := by
  have hfin_bot : highOrderProxJoint φ p γ z ≠ ⊥ := by
    rw [highOrderProxJoint_apply, highOrderProxObj_apply]
    exact EReal.add_ne_bot_iff.2 ⟨hbot, EReal.coe_ne_bot _⟩
  have hfin_top : highOrderProxJoint φ p γ z ≠ ⊤ := by
    rw [highOrderProxJoint_apply, highOrderProxObj_apply]
    exact EReal.add_ne_top htop (EReal.coe_ne_top _)
  refine hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff hfin_bot hfin_top ?_ hθ
  intro h0
  obtain ⟨h0_eq, _⟩ := (mem_limitingSubdiff_highOrderProxJoint_iff hp).1 h0
  rw [ContinuousLinearMap.zero_comp] at h0_eq
  exact hne (sub_eq_zero.1 ((smul_innerSL_rpow_eq_zero_iff (z.fst - z.snd) hp hγ).1 h0_eq.symm))

/-- **KL exponent transfer to the joint proximal potential (diagonal point)**: for `1 < p`,
`0 < γ`, and `θ ∈ Set.Ico ((p - 1) / p) 1`, if `HasTwoSidedLojasiewiczAt φ x₀ θ`, then
`HasTwoSidedLojasiewiczAt (highOrderProxJoint φ p γ) (WithLp.toLp 2 (x₀, x₀)) θ`. -/
theorem hasTwoSidedLojasiewiczAt_highOrderProxJoint_diag {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {x₀ : E} {p γ θ : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) (hθ : θ ∈ Set.Ico ((p - 1) / p) 1)
    (hkl : HasTwoSidedLojasiewiczAt φ x₀ θ) :
    HasTwoSidedLojasiewiczAt (highOrderProxJoint φ p γ) (WithLp.toLp 2 (x₀, x₀)) θ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hθ_Ioo : θ ∈ Set.Ioo 0 1 := theta_mem_Ioo_of_Ico hp hθ
  have hθ_Ico : θ ∈ Set.Ico 0 1 := ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at hkl ⊢
  rcases hkl with ⟨_, hbot, htop, U, hU, η, hη, c, hc, hkl_ineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let z₀ : WithLp 2 (E × E) := WithLp.toLp 2 (x₀, x₀)
  have hz₀_val : highOrderProxJoint φ p γ z₀ = φ x₀ := by
    simp [z₀, Real.zero_rpow hp_pos.ne']
  have hz₀_bot : highOrderProxJoint φ p γ z₀ ≠ ⊥ := by rwa [hz₀_val]
  have hz₀_top : highOrderProxJoint φ p γ z₀ ≠ ⊤ := by rwa [hz₀_val]
  let δ : ℝ := min r (min (1 / 2) (((p * γ * (η / 4)) ^ (1 / p)) / 2))
  have hδ_pos : 0 < δ := by
    have hpow_pos : 0 < (p * γ * (η / 4)) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    exact lt_min hr (lt_min (by norm_num) (half_pos hpow_pos))
  let C_inv : ℝ := 3 * max c⁻¹ ((p * γ) ^ (-θ) * γ)
  have hC_inv_pos : 0 < C_inv := by
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.2 hc
    exact mul_pos (by norm_num) (lt_of_lt_of_le hc_inv_pos (le_max_left _ _))
  refine ⟨hθ_Ico, hz₀_bot, hz₀_top, Metric.ball z₀ δ, Metric.ball_mem_nhds z₀ hδ_pos,
    η / 2, half_pos hη, C_inv⁻¹, inv_pos.2 hC_inv_pos,
    fun w hw hwbot hwtop _ hlt ξ hξ ↦ ?_⟩
  set x : E := w.fst
  set y : E := w.snd
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball] at hw ⊢
    calc dist y x₀ = dist w.snd z₀.snd := rfl
      _ ≤ dist w z₀ := WithLp.dist_snd_le w z₀
      _ < δ := hw
      _ ≤ r := min_le_left _ _
  have hx_dist : ‖x - x₀‖ < δ := by
    calc ‖x - x₀‖ = dist w.fst z₀.fst := by rw [dist_eq_norm]; rfl
      _ ≤ dist w z₀ := WithLp.dist_fst_le w z₀
      _ < δ := hw
  have hy_dist : ‖y - x₀‖ < δ := by
    calc ‖y - x₀‖ = dist w.snd z₀.snd := by rw [dist_eq_norm]; rfl
      _ ≤ dist w z₀ := WithLp.dist_snd_le w z₀
      _ < δ := hw
  have hxy_lt : ‖x - y‖ < 2 * δ := by
    calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hx_dist hy_dist
      _ = 2 * δ := by ring
  have hxy_le1 : ‖x - y‖ ≤ 1 := by
    have h2δ_le1 : 2 * δ ≤ 1 := by
      have : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    exact hxy_lt.le.trans h2δ_le1
  have hpen_nn : 0 ≤ ‖x - y‖ ^ p / (p * γ) :=
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_pos hp_pos hγ).le
  have hpen_le : ‖x - y‖ ^ p / (p * γ) ≤ η / 4 := by
    have h2δ_le : 2 * δ ≤ (p * γ * (η / 4)) ^ (1 / p) := by
      have : δ ≤ ((p * γ * (η / 4)) ^ (1 / p)) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hpow_le : ‖x - y‖ ^ p ≤ ((p * γ * (η / 4)) ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hxy_lt.le.trans h2δ_le) hp_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow_le
    exact (div_le_iff₀ (mul_pos hp_pos hγ)).2 (by linarith)
  have hybot : φ y ≠ ⊥ := fun h ↦ hwbot (by simp [y, h])
  have hytop : φ y ≠ ⊤ := fun h ↦ hwtop (by
    rw [highOrderProxJoint_apply, highOrderProxObj_apply, h,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  have hw_toReal : (highOrderProxJoint φ p γ w).toReal =
      (φ y).toReal + ‖x - y‖ ^ p / (p * γ) := by
    change (φ y + ((‖x - y‖ ^ p / (p * γ) : ℝ) : EReal)).toReal = _
    rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
  have hz₀_toReal : (highOrderProxJoint φ p γ z₀).toReal = (φ x₀).toReal := by rw [hz₀_val]
  rw [hz₀_toReal] at hlt ⊢
  have hy_diff_lt : |(φ y).toReal - (φ x₀).toReal| < η := by
    have h1 : (φ y).toReal - (φ x₀).toReal =
        ((highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal) - ‖x - y‖ ^ p / (p * γ) := by
      linarith [hw_toReal]
    rw [h1]
    calc |((highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal) - ‖x - y‖ ^ p / (p * γ)|
        ≤ |(highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal| + |‖x - y‖ ^ p / (p * γ)| :=
          abs_sub _ _
      _ = |(highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal| + ‖x - y‖ ^ p / (p * γ) := by
          rw [abs_of_nonneg hpen_nn]
      _ < η / 2 + η / 4 := by linarith
      _ < η := by linarith
  obtain ⟨hξ1, hξ2⟩ := (mem_limitingSubdiff_highOrderProxJoint_iff hp).1 hξ
  set g' : E →L[ℝ] ℝ := ((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)
  set ζ : E →L[ℝ] ℝ := ξ.comp (withLpInr E) + g'
  have hζ_mem : ζ ∈ limitingSubdiff φ y := hξ2
  have hg'_norm : ‖g'‖ ≤ ‖ξ‖ := by
    simpa [g', withLpInl, hξ1] using norm_comp_withLpInl_le ξ
  have hζ_norm : ‖ζ‖ ≤ 2 * ‖ξ‖ := by
    calc ‖ζ‖ ≤ ‖ξ.comp (withLpInr E)‖ + ‖g'‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ + ‖ξ‖ := add_le_add (norm_comp_withLpInr_le ξ) hg'_norm
      _ = 2 * ‖ξ‖ := by ring
  have hterm1 : |(φ y).toReal - (φ x₀).toReal| ^ θ ≤ c⁻¹ * ‖ζ‖ := by
    rcases eq_or_lt_of_le (abs_nonneg ((φ y).toReal - (φ x₀).toReal)) with heq | hpos
    · rw [← heq, Real.zero_rpow hθ_Ioo.1.ne']
      exact mul_nonneg (inv_pos.2 hc).le (norm_nonneg ζ)
    · have hkl_y := hkl_ineq y (hrU hy_ball) hybot hytop hpos hy_diff_lt ζ hζ_mem
      have hmul := mul_le_mul_of_nonneg_left hkl_y (inv_pos.2 hc).le
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
  have hterm2 : (‖x - y‖ ^ p / (p * γ)) ^ θ ≤ ((p * γ) ^ (-θ) * γ) * ‖g'‖ :=
    rpow_pen_div_le hp hγ hθ.1 hθ_Ioo.1 (norm_nonneg _) hxy_le1
      (norm_smul_innerSL_rpow (x - y) hp hγ)
  have hcomb : |(highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal| ^ θ ≤ C_inv * ‖ξ‖ := by
    have habs_le : |(highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal| ≤
        |(φ y).toReal - (φ x₀).toReal| + ‖x - y‖ ^ p / (p * γ) := by
      rw [hw_toReal, add_sub_right_comm]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hpen_nn])
    have hpow_add := Real.rpow_add_le_add_rpow (abs_nonneg ((φ y).toReal - (φ x₀).toReal))
      hpen_nn hθ_Ioo.1.le hθ_Ioo.2.le
    have hM1 : c⁻¹ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) := le_max_left _ _
    have hM2 : (p * γ) ^ (-θ) * γ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) := le_max_right _ _
    calc |(highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal| ^ θ
        ≤ (|(φ y).toReal - (φ x₀).toReal| + ‖x - y‖ ^ p / (p * γ)) ^ θ :=
          Real.rpow_le_rpow (abs_nonneg _) habs_le hθ_Ioo.1.le
      _ ≤ |(φ y).toReal - (φ x₀).toReal| ^ θ + (‖x - y‖ ^ p / (p * γ)) ^ θ := hpow_add
      _ ≤ c⁻¹ * ‖ζ‖ + ((p * γ) ^ (-θ) * γ) * ‖g'‖ := add_le_add hterm1 hterm2
      _ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) * ‖ζ‖ +
            max c⁻¹ ((p * γ) ^ (-θ) * γ) * ‖g'‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hM2 (norm_nonneg _))
      _ = max c⁻¹ ((p * γ) ^ (-θ) * γ) * (‖ζ‖ + ‖g'‖) := by ring
      _ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) * (2 * ‖ξ‖ + ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hζ_norm hg'_norm)
            (le_trans (inv_pos.2 hc).le hM1)
      _ = C_inv * ‖ξ‖ := by dsimp only [C_inv]; ring
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.2 hC_inv_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hC_inv_pos.ne', one_mul] at hmul

/-- **Global KL exponent transfer to `highOrderProxJoint`**: if `φ` satisfies
`HasTwoSidedLojasiewiczAt φ y θ` (`θ ∈ Set.Ico ((p - 1) / p) 1`) at every point `y` with nonempty
`limitingSubdiff φ y`, then `highOrderProxJoint φ p γ` satisfies `HasTwoSidedLojasiewiczAt` at
every point `z` with nonempty `limitingSubdiff (highOrderProxJoint φ p γ) z`. -/
theorem hasTwoSidedLojasiewiczAt_highOrderProxJoint_of_forall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {p γ θ : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) (hθ : θ ∈ Set.Ico ((p - 1) / p) 1)
    (hkl : ∀ y : E, (limitingSubdiff φ y).Nonempty → HasTwoSidedLojasiewiczAt φ y θ)
    {z : WithLp 2 (E × E)} (hz : (limitingSubdiff (highOrderProxJoint φ p γ) z).Nonempty) :
    HasTwoSidedLojasiewiczAt (highOrderProxJoint φ p γ) z θ := by
  obtain ⟨ξ, hξ⟩ := hz
  have hbot : φ z.snd ≠ ⊥ := fun h ↦ hξ.1 (by simp [h])
  have htop : φ z.snd ≠ ⊤ := fun h ↦ hξ.2.1 (by
    rw [highOrderProxJoint_apply, highOrderProxObj_apply, h,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  by_cases hdiag : z.fst = z.snd
  · obtain ⟨_, hξ2⟩ := (mem_limitingSubdiff_highOrderProxJoint_iff hp).1 hξ
    have hz_eq : z = WithLp.toLp 2 (z.snd, z.snd) :=
      WithLp.ofLp_injective 2 (Prod.ext hdiag rfl)
    rw [hz_eq]
    exact hasTwoSidedLojasiewiczAt_highOrderProxJoint_diag hp hγ hθ
      (hkl z.snd ⟨_, hξ2⟩)
  · exact hasTwoSidedLojasiewiczAt_highOrderProxJoint_of_ne hp hγ hdiag hbot htop
      ⟨(div_nonneg (sub_nonneg.2 hp.le) (zero_lt_one.trans hp).le).trans hθ.1, hθ.2⟩

/-- **One-sided KL exponent transfer to `highOrderProxJoint` (diagonal point)**: for `1 < p`,
`0 < γ`, and `θ ∈ Set.Ico ((p - 1) / p) 1`, one-sided `HasSubdiffLojasiewiczAt φ x₀ θ` transfers
to `HasSubdiffLojasiewiczAt (highOrderProxJoint φ p γ) (WithLp.toLp 2 (x₀, x₀)) θ`. -/
theorem hasSubdiffLojasiewiczAt_highOrderProxJoint_diag {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {x₀ : E} {p γ θ : ℝ}
    (hp : 1 < p) (hγ : 0 < γ) (hθ : θ ∈ Set.Ico ((p - 1) / p) 1)
    (hkl : HasSubdiffLojasiewiczAt φ x₀ θ) :
    HasSubdiffLojasiewiczAt (highOrderProxJoint φ p γ) (WithLp.toLp 2 (x₀, x₀)) θ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hθ_Ioo : θ ∈ Set.Ioo 0 1 := theta_mem_Ioo_of_Ico hp hθ
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm] at hkl ⊢
  rcases hkl with ⟨_, hbot, htop, U, hU, η, hη, c, hc, hkl_ineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let z₀ : WithLp 2 (E × E) := WithLp.toLp 2 (x₀, x₀)
  have hz₀_val : highOrderProxJoint φ p γ z₀ = φ x₀ := by
    simp [z₀, Real.zero_rpow hp_pos.ne']
  have hz₀_bot : highOrderProxJoint φ p γ z₀ ≠ ⊥ := by rwa [hz₀_val]
  have hz₀_top : highOrderProxJoint φ p γ z₀ ≠ ⊤ := by rwa [hz₀_val]
  let δ : ℝ := min r (min (1 / 2) (((p * γ * (η / 2)) ^ (1 / p)) / 2))
  have hδ_pos : 0 < δ := by
    have hpow_pos : 0 < (p * γ * (η / 2)) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    exact lt_min hr (lt_min (by norm_num) (half_pos hpow_pos))
  let C_inv : ℝ := 3 * max c⁻¹ ((p * γ) ^ (-θ) * γ)
  have hC_inv_pos : 0 < C_inv := by
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.2 hc
    exact mul_pos (by norm_num) (lt_of_lt_of_le hc_inv_pos (le_max_left _ _))
  refine ⟨hθ_Ioo, hz₀_bot, hz₀_top, Metric.ball z₀ δ, Metric.ball_mem_nhds z₀ hδ_pos,
    η, hη, C_inv⁻¹, inv_pos.2 hC_inv_pos, fun w hw hwbot hwtop hwval ξ hξ ↦ ?_⟩
  set x : E := w.fst
  set y : E := w.snd
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball] at hw ⊢
    calc dist y x₀ = dist w.snd z₀.snd := rfl
      _ ≤ dist w z₀ := WithLp.dist_snd_le w z₀
      _ < δ := hw
      _ ≤ r := min_le_left _ _
  have hx_dist : ‖x - x₀‖ < δ := by
    calc ‖x - x₀‖ = dist w.fst z₀.fst := by rw [dist_eq_norm]; rfl
      _ ≤ dist w z₀ := WithLp.dist_fst_le w z₀
      _ < δ := hw
  have hy_dist : ‖y - x₀‖ < δ := by
    calc ‖y - x₀‖ = dist w.snd z₀.snd := by rw [dist_eq_norm]; rfl
      _ ≤ dist w z₀ := WithLp.dist_snd_le w z₀
      _ < δ := hw
  have hxy_lt : ‖x - y‖ < 2 * δ := by
    calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hx_dist hy_dist
      _ = 2 * δ := by ring
  have hxy_le1 : ‖x - y‖ ≤ 1 := by
    have h2δ_le1 : 2 * δ ≤ 1 := by
      have : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    exact hxy_lt.le.trans h2δ_le1
  have hpen_nn : 0 ≤ ‖x - y‖ ^ p / (p * γ) :=
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_pos hp_pos hγ).le
  have hybot : φ y ≠ ⊥ := fun h ↦ hwbot (by simp [y, h])
  have hytop : φ y ≠ ⊤ := fun h ↦ hwtop (by
    rw [highOrderProxJoint_apply, highOrderProxObj_apply, h,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  have hw_toReal : (highOrderProxJoint φ p γ w).toReal =
      (φ y).toReal + ‖x - y‖ ^ p / (p * γ) := by
    change (φ y + ((‖x - y‖ ^ p / (p * γ) : ℝ) : EReal)).toReal = _
    rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
  have hz₀_toReal : (highOrderProxJoint φ p γ z₀).toReal = (φ x₀).toReal := by rw [hz₀_val]
  rw [hz₀_toReal] at hwval ⊢
  obtain ⟨hξ1, hξ2⟩ := (mem_limitingSubdiff_highOrderProxJoint_iff hp).1 hξ
  set g' : E →L[ℝ] ℝ := ((1 / γ) * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)
  set ζ : E →L[ℝ] ℝ := ξ.comp (withLpInr E) + g'
  have hg'_norm : ‖g'‖ ≤ ‖ξ‖ := by
    simpa [g', withLpInl, hξ1] using norm_comp_withLpInl_le ξ
  have hζ_norm : ‖ζ‖ ≤ 2 * ‖ξ‖ := by
    calc ‖ζ‖ ≤ ‖ξ.comp (withLpInr E)‖ + ‖g'‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ + ‖ξ‖ := add_le_add (norm_comp_withLpInr_le ξ) hg'_norm
      _ = 2 * ‖ξ‖ := by ring
  have hterm2 : (‖x - y‖ ^ p / (p * γ)) ^ θ ≤ ((p * γ) ^ (-θ) * γ) * ‖g'‖ :=
    rpow_pen_div_le hp hγ hθ.1 hθ_Ioo.1 (norm_nonneg _) hxy_le1
      (norm_smul_innerSL_rpow (x - y) hp hγ)
  have hcomb : ((highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal) ^ θ ≤ C_inv * ‖ξ‖ := by
    have hM1 : c⁻¹ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) := le_max_left _ _
    have hM2 : (p * γ) ^ (-θ) * γ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) := le_max_right _ _
    by_cases hy_le : (φ y).toReal ≤ (φ x₀).toReal
    · have hdiff_le : (highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal ≤
          ‖x - y‖ ^ p / (p * γ) := by linarith [hw_toReal]
      calc ((highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal) ^ θ
          ≤ (‖x - y‖ ^ p / (p * γ)) ^ θ :=
            Real.rpow_le_rpow (sub_pos.2 hwval.1).le hdiff_le hθ_Ioo.1.le
        _ ≤ ((p * γ) ^ (-θ) * γ) * ‖g'‖ := hterm2
        _ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) * ‖ξ‖ :=
            mul_le_mul hM2 hg'_norm (norm_nonneg _) (le_trans (inv_pos.2 hc).le hM1)
        _ ≤ C_inv * ‖ξ‖ := by
            dsimp only [C_inv]
            nlinarith [norm_nonneg ξ, le_trans (inv_pos.2 hc).le hM1]
    · push Not at hy_le
      have hy_lt : (φ y).toReal < (φ x₀).toReal + η := by
        linarith [hwval.2, hw_toReal]
      have hkl_y := hkl_ineq y (hrU hy_ball) hybot hytop ⟨hy_le, hy_lt⟩ ζ hξ2
      have hterm1 : ((φ y).toReal - (φ x₀).toReal) ^ θ ≤ c⁻¹ * ‖ζ‖ := by
        have hmul := mul_le_mul_of_nonneg_left hkl_y (inv_pos.2 hc).le
        rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
      have hpow_add := Real.rpow_add_le_add_rpow (sub_pos.2 hy_le).le
        hpen_nn hθ_Ioo.1.le hθ_Ioo.2.le
      calc ((highOrderProxJoint φ p γ w).toReal - (φ x₀).toReal) ^ θ
          = (((φ y).toReal - (φ x₀).toReal) + ‖x - y‖ ^ p / (p * γ)) ^ θ := by
            rw [hw_toReal]; ring_nf
        _ ≤ ((φ y).toReal - (φ x₀).toReal) ^ θ + (‖x - y‖ ^ p / (p * γ)) ^ θ := hpow_add
        _ ≤ c⁻¹ * ‖ζ‖ + ((p * γ) ^ (-θ) * γ) * ‖g'‖ := add_le_add hterm1 hterm2
        _ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) * ‖ζ‖ +
              max c⁻¹ ((p * γ) ^ (-θ) * γ) * ‖g'‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hM2 (norm_nonneg _))
        _ = max c⁻¹ ((p * γ) ^ (-θ) * γ) * (‖ζ‖ + ‖g'‖) := by ring
        _ ≤ max c⁻¹ ((p * γ) ^ (-θ) * γ) * (2 * ‖ξ‖ + ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hζ_norm hg'_norm)
              (le_trans (inv_pos.2 hc).le hM1)
        _ = C_inv * ‖ξ‖ := by dsimp only [C_inv]; ring
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.2 hC_inv_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hC_inv_pos.ne', one_mul] at hmul

end JointKL

/-! ### KL Exponent Transfer to the High-Order Moreau Envelope -/

section HomeKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **KL exponent transfer to HOME at a proximal fixed point**: in a finite-dimensional real inner
product space, if `φ` is proper, lsc, `1 < p`, `0 < γ < highOrderProxThreshold φ p`,
`x₀ ∈ proxFixedSet φ p γ`, and `HasTwoSidedLojasiewiczAt φ x₀ θ` with `θ ∈ Set.Ico ((p - 1) / p) 1`,
then `HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ`. -/
theorem hasTwoSidedLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ θ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    {x₀ : E} (hx₀ : x₀ ∈ proxFixedSet φ p γ)
    (hθ : θ ∈ Set.Ico ((p - 1) / p) 1) (hkl : HasTwoSidedLojasiewiczAt φ x₀ θ) :
    HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hθ_Ioo : θ ∈ Set.Ioo 0 1 := theta_mem_Ioo_of_Ico hp hθ
  have hθ_Ico : θ ∈ Set.Ico 0 1 := ⟨hθ_Ioo.1.le, hθ_Ioo.2⟩
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at hkl ⊢
  rcases hkl with ⟨_, _, _, U, hU, η, hη, c, hc, hkl_ineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let r₁ : ℝ := min r (min 1 ((p * γ * (η / 2)) ^ (1 / p)))
  have hr₁_pos : 0 < r₁ := by
    have hpow_pos : 0 < (p * γ * (η / 2)) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    exact lt_min hr (lt_min zero_lt_one hpow_pos)
  let m_far : ℝ := (1 / γ) * (r₁ / 4) ^ (p - 1)
  have hm_far_pos : 0 < m_far := by
    have h1 : 0 < r₁ / 4 := by positivity
    positivity
  let K_near : ℝ := c⁻¹ + (p * γ) ^ (-θ) * γ
  let K_far : ℝ := (η / 2) ^ θ / m_far
  let K : ℝ := max K_near K_far
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < K_near) (le_max_left _ _)
  have hx₀_toReal : (highOrderMoreauEnv φ p γ x₀).toReal = (φ x₀).toReal := by
    have h := toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp (mem_proxFixedSet_iff.1 hx₀)
    simpa [Real.zero_rpow hp_pos.ne'] using h
  refine ⟨hθ_Ico, highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x₀,
    highOrderMoreauEnv_ne_top hφ p γ x₀,
    Metric.ball x₀ (r₁ / 4), Metric.ball_mem_nhds x₀ (by positivity),
    η / 2, half_pos hη, K⁻¹, inv_pos.2 hK_pos, fun x hx _ _ _ hlt ξ hξ ↦ ?_⟩
  rw [hx₀_toReal] at hlt ⊢
  obtain ⟨y, hy, hξ_eq⟩ := limitingSubdiff_highOrderMoreauEnv_subset hφ hlsc hp hγ hγ_lt hξ
  have hξ_norm : ‖ξ‖ = (1 / γ) * ‖x - y‖ ^ (p - 1) := by
    rw [hξ_eq]; exact norm_smul_innerSL_rpow (x - y) hp hγ
  have hx_toReal : (highOrderMoreauEnv φ p γ x).toReal =
      (φ y).toReal + ‖x - y‖ ^ p / (p * γ) :=
    toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hy
  have hpen_nn : 0 ≤ ‖x - y‖ ^ p / (p * γ) :=
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_pos hp_pos hγ).le
  have hpow_le : |(highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal| ^ θ ≤ K * ‖ξ‖ := by
    by_cases hy_ball : y ∈ Metric.ball x₀ (r₁ / 2)
    · have hyU : y ∈ U := hrU <| by
        rw [Metric.mem_ball] at hy_ball ⊢
        exact hy_ball.trans_le ((by linarith : r₁ / 2 ≤ r₁).trans (min_le_left _ _))
      have hxy_lt : ‖x - y‖ < r₁ := by
        rw [Metric.mem_ball, dist_eq_norm] at hx hy_ball
        calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
          _ < r₁ / 4 + r₁ / 2 := add_lt_add hx hy_ball
          _ < r₁ := by linarith
      have hxy_le1 : ‖x - y‖ ≤ 1 := hxy_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hpen_le : ‖x - y‖ ^ p / (p * γ) ≤ η / 2 := by
        have hr₁_le : r₁ ≤ (p * γ * (η / 2)) ^ (1 / p) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hpow : ‖x - y‖ ^ p ≤ ((p * γ * (η / 2)) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (hxy_lt.le.trans hr₁_le) hp_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
        exact (div_le_iff₀ (mul_pos hp_pos hγ)).2 (by linarith)
      have hy_diff_lt : |(φ y).toReal - (φ x₀).toReal| < η := by
        have h1 : (φ y).toReal - (φ x₀).toReal =
            ((highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal) - ‖x - y‖ ^ p / (p * γ) := by
          linarith [hx_toReal]
        rw [h1]
        calc |((highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal) - ‖x - y‖ ^ p / (p * γ)|
            ≤ |(highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal| +
                |‖x - y‖ ^ p / (p * γ)| := abs_sub _ _
          _ = |(highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal| +
                ‖x - y‖ ^ p / (p * γ) := by rw [abs_of_nonneg hpen_nn]
          _ < η / 2 + η / 2 := by linarith
          _ = η := add_halves η
      have hξ_φ : ξ ∈ limitingSubdiff φ y := by
        rw [hξ_eq]; exact mem_limitingSubdiff_of_mem_highOrderProxOp hp hγ hy
      have hterm1 : |(φ y).toReal - (φ x₀).toReal| ^ θ ≤ c⁻¹ * ‖ξ‖ := by
        rcases eq_or_lt_of_le (abs_nonneg ((φ y).toReal - (φ x₀).toReal)) with heq | hpos
        · rw [← heq, Real.zero_rpow hθ_Ioo.1.ne']
          exact mul_nonneg (inv_pos.2 hc).le (norm_nonneg ξ)
        · have hkl_y := hkl_ineq y hyU (apply_ne_bot_of_mem_highOrderProxOp hy)
            (apply_ne_top_of_mem_highOrderProxOp hy) hpos hy_diff_lt ξ hξ_φ
          have hmul := mul_le_mul_of_nonneg_left hkl_y (inv_pos.2 hc).le
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
      have hterm2 : (‖x - y‖ ^ p / (p * γ)) ^ θ ≤ ((p * γ) ^ (-θ) * γ) * ‖ξ‖ :=
        rpow_pen_div_le hp hγ hθ.1 hθ_Ioo.1 (norm_nonneg _) hxy_le1 hξ_norm
      have habs_le : |(highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal| ≤
          |(φ y).toReal - (φ x₀).toReal| + ‖x - y‖ ^ p / (p * γ) := by
        rw [hx_toReal, add_sub_right_comm]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hpen_nn])
      have hpow_add := Real.rpow_add_le_add_rpow (abs_nonneg ((φ y).toReal - (φ x₀).toReal))
        hpen_nn hθ_Ioo.1.le hθ_Ioo.2.le
      calc |(highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal| ^ θ
          ≤ (|(φ y).toReal - (φ x₀).toReal| + ‖x - y‖ ^ p / (p * γ)) ^ θ :=
            Real.rpow_le_rpow (abs_nonneg _) habs_le hθ_Ioo.1.le
        _ ≤ |(φ y).toReal - (φ x₀).toReal| ^ θ + (‖x - y‖ ^ p / (p * γ)) ^ θ := hpow_add
        _ ≤ c⁻¹ * ‖ξ‖ + ((p * γ) ^ (-θ) * γ) * ‖ξ‖ := add_le_add hterm1 hterm2
        _ = K_near * ‖ξ‖ := by dsimp only [K_near]; ring
        _ ≤ K * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hy_ball
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hxy_ge : r₁ / 4 ≤ ‖x - y‖ := by
        have htri : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
          calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by rw [sub_sub_sub_cancel_left]
            _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
            _ = ‖x - y‖ + ‖x - x₀‖ := add_comm _ _
        linarith
      have hξ_ge : m_far ≤ ‖ξ‖ := by
        rw [hξ_norm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hxy_ge (sub_pos.2 hp).le) (one_div_pos.2 hγ).le
      have hval_pow : |(highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal| ^ θ ≤
          (η / 2) ^ θ :=
        Real.rpow_le_rpow (abs_nonneg _) hlt.le hθ_Ioo.1.le
      calc |(highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal| ^ θ
          ≤ (η / 2) ^ θ := hval_pow
        _ = K_far * m_far := by dsimp only [K_far]; field_simp [hm_far_pos.ne']
        _ ≤ K_far * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ_ge (by positivity)
        _ ≤ K * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hpow_le (inv_pos.2 hK_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul] at hmul

/-- **KL exponent transfer to HOME at an arbitrary point**: in a finite-dimensional real inner
product space, if `φ` is proper, lsc, `1 < p`, `0 < γ < highOrderProxThreshold φ p`, and
`HasTwoSidedLojasiewiczAt φ x₀ θ` with `θ ∈ Set.Ico ((p - 1) / p) 1`, then
`HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ`. -/
theorem hasTwoSidedLojasiewiczAt_highOrderMoreauEnv {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ θ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    {x₀ : E} (hθ : θ ∈ Set.Ico ((p - 1) / p) 1) (hkl : HasTwoSidedLojasiewiczAt φ x₀ θ) :
    HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ := by
  by_cases hx₀ : x₀ ∈ proxFixedSet φ p γ
  · exact hasTwoSidedLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet
      hφ hlsc hp hγ hγ_lt hx₀ hθ hkl
  · have h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff (highOrderMoreauEnv φ p γ) x₀ := fun hmem ↦
      hx₀ (limitingCritSet_highOrderMoreauEnv_subset_proxFixedSet hφ hlsc hp hγ hγ_lt hmem)
    exact hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x₀)
      (highOrderMoreauEnv_ne_top hφ p γ x₀) h0
      ⟨(div_nonneg (sub_nonneg.2 hp.le) (zero_lt_one.trans hp).le).trans hθ.1, hθ.2⟩

/-- **Global KL exponent transfer to HOME**: if `φ` satisfies `HasTwoSidedLojasiewiczAt φ y θ`
(`θ ∈ Set.Ico ((p - 1) / p) 1`) at every point `y` with nonempty `limitingSubdiff φ y`, then
`highOrderMoreauEnv φ p γ` satisfies `HasTwoSidedLojasiewiczAt` with exponent `θ` at every
point `x : E`. -/
theorem hasTwoSidedLojasiewiczAt_highOrderMoreauEnv_of_forall {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ θ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    (hθ : θ ∈ Set.Ico ((p - 1) / p) 1)
    (hkl : ∀ y : E, (limitingSubdiff φ y).Nonempty → HasTwoSidedLojasiewiczAt φ y θ)
    (x : E) :
    HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ p γ) x θ := by
  by_cases hx : x ∈ proxFixedSet φ p γ
  · have hcrit : (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x :=
      frechetCritSet_subset_limitingCritSet φ (proxFixedSet_subset_frechetCritSet hp hγ hx)
    exact hasTwoSidedLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet
      hφ hlsc hp hγ hγ_lt hx hθ (hkl x ⟨0, hcrit⟩)
  · have h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff (highOrderMoreauEnv φ p γ) x := fun hmem ↦
      hx (limitingCritSet_highOrderMoreauEnv_subset_proxFixedSet hφ hlsc hp hγ hγ_lt hmem)
    exact hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x)
      (highOrderMoreauEnv_ne_top hφ p γ x) h0
      ⟨(div_nonneg (sub_nonneg.2 hp.le) (zero_lt_one.trans hp).le).trans hθ.1, hθ.2⟩

/-- **One-sided KL exponent transfer to HOME at a proximal fixed point**: one-sided
`HasSubdiffLojasiewiczAt φ x₀ θ` (`θ ∈ Set.Ico ((p - 1) / p) 1`) transfers to
`HasSubdiffLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ`. -/
theorem hasSubdiffLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ θ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    {x₀ : E} (hx₀ : x₀ ∈ proxFixedSet φ p γ)
    (hθ : θ ∈ Set.Ico ((p - 1) / p) 1) (hkl : HasSubdiffLojasiewiczAt φ x₀ θ) :
    HasSubdiffLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hθ_Ioo : θ ∈ Set.Ioo 0 1 := theta_mem_Ioo_of_Ico hp hθ
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm] at hkl ⊢
  rcases hkl with ⟨_, _, _, U, hU, η, hη, c, hc, hkl_ineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let r₁ : ℝ := min r (min 1 ((p * γ * (η / 2)) ^ (1 / p)))
  have hr₁_pos : 0 < r₁ := by
    have hpow_pos : 0 < (p * γ * (η / 2)) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    exact lt_min hr (lt_min zero_lt_one hpow_pos)
  let m_far : ℝ := (1 / γ) * (r₁ / 4) ^ (p - 1)
  have hm_far_pos : 0 < m_far := by
    have h1 : 0 < r₁ / 4 := by positivity
    positivity
  let K_near : ℝ := c⁻¹ + (p * γ) ^ (-θ) * γ
  let K_far : ℝ := η ^ θ / m_far
  let K : ℝ := max K_near K_far
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < K_near) (le_max_left _ _)
  have hx₀_toReal : (highOrderMoreauEnv φ p γ x₀).toReal = (φ x₀).toReal := by
    have h := toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp (mem_proxFixedSet_iff.1 hx₀)
    simpa [Real.zero_rpow hp_pos.ne'] using h
  refine ⟨hθ_Ioo, highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x₀,
    highOrderMoreauEnv_ne_top hφ p γ x₀,
    Metric.ball x₀ (r₁ / 4), Metric.ball_mem_nhds x₀ (by positivity),
    η, hη, K⁻¹, inv_pos.2 hK_pos, fun x hx _ _ hxval ξ hξ ↦ ?_⟩
  rw [hx₀_toReal] at hxval ⊢
  obtain ⟨y, hy, hξ_eq⟩ := limitingSubdiff_highOrderMoreauEnv_subset hφ hlsc hp hγ hγ_lt hξ
  have hξ_norm : ‖ξ‖ = (1 / γ) * ‖x - y‖ ^ (p - 1) := by
    rw [hξ_eq]; exact norm_smul_innerSL_rpow (x - y) hp hγ
  have hx_toReal : (highOrderMoreauEnv φ p γ x).toReal =
      (φ y).toReal + ‖x - y‖ ^ p / (p * γ) :=
    toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hy
  have hpen_nn : 0 ≤ ‖x - y‖ ^ p / (p * γ) :=
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_pos hp_pos hγ).le
  have hpow_le : ((highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal) ^ θ ≤ K * ‖ξ‖ := by
    by_cases hy_ball : y ∈ Metric.ball x₀ (r₁ / 2)
    · have hyU : y ∈ U := hrU <| by
        rw [Metric.mem_ball] at hy_ball ⊢
        exact hy_ball.trans_le ((by linarith : r₁ / 2 ≤ r₁).trans (min_le_left _ _))
      have hxy_lt : ‖x - y‖ < r₁ := by
        rw [Metric.mem_ball, dist_eq_norm] at hx hy_ball
        calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
          _ < r₁ / 4 + r₁ / 2 := add_lt_add hx hy_ball
          _ < r₁ := by linarith
      have hxy_le1 : ‖x - y‖ ≤ 1 := hxy_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hterm2 : (‖x - y‖ ^ p / (p * γ)) ^ θ ≤ ((p * γ) ^ (-θ) * γ) * ‖ξ‖ :=
        rpow_pen_div_le hp hγ hθ.1 hθ_Ioo.1 (norm_nonneg _) hxy_le1 hξ_norm
      by_cases hy_le : (φ y).toReal ≤ (φ x₀).toReal
      · have hdiff_le : (highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal ≤
            ‖x - y‖ ^ p / (p * γ) := by linarith [hx_toReal]
        calc ((highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal) ^ θ
            ≤ (‖x - y‖ ^ p / (p * γ)) ^ θ :=
              Real.rpow_le_rpow (sub_pos.2 hxval.1).le hdiff_le hθ_Ioo.1.le
          _ ≤ ((p * γ) ^ (-θ) * γ) * ‖ξ‖ := hterm2
          _ ≤ K_near * ‖ξ‖ := by
              dsimp only [K_near]
              nlinarith [norm_nonneg ξ, (inv_pos.2 hc).le]
          _ ≤ K * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · push Not at hy_le
        have hy_lt : (φ y).toReal < (φ x₀).toReal + η := by
          linarith [hxval.2, hx_toReal]
        have hξ_φ : ξ ∈ limitingSubdiff φ y := by
          rw [hξ_eq]; exact mem_limitingSubdiff_of_mem_highOrderProxOp hp hγ hy
        have hkl_y := hkl_ineq y hyU (apply_ne_bot_of_mem_highOrderProxOp hy)
          (apply_ne_top_of_mem_highOrderProxOp hy) ⟨hy_le, hy_lt⟩ ξ hξ_φ
        have hterm1 : ((φ y).toReal - (φ x₀).toReal) ^ θ ≤ c⁻¹ * ‖ξ‖ := by
          have hmul := mul_le_mul_of_nonneg_left hkl_y (inv_pos.2 hc).le
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
        have hpow_add := Real.rpow_add_le_add_rpow (sub_pos.2 hy_le).le
          hpen_nn hθ_Ioo.1.le hθ_Ioo.2.le
        calc ((highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal) ^ θ
            = (((φ y).toReal - (φ x₀).toReal) + ‖x - y‖ ^ p / (p * γ)) ^ θ := by
              rw [hx_toReal]; ring_nf
          _ ≤ ((φ y).toReal - (φ x₀).toReal) ^ θ + (‖x - y‖ ^ p / (p * γ)) ^ θ := hpow_add
          _ ≤ c⁻¹ * ‖ξ‖ + ((p * γ) ^ (-θ) * γ) * ‖ξ‖ := add_le_add hterm1 hterm2
          _ = K_near * ‖ξ‖ := by dsimp only [K_near]; ring
          _ ≤ K * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hy_ball
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hxy_ge : r₁ / 4 ≤ ‖x - y‖ := by
        have htri : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
          calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by rw [sub_sub_sub_cancel_left]
            _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
            _ = ‖x - y‖ + ‖x - x₀‖ := add_comm _ _
        linarith
      have hξ_ge : m_far ≤ ‖ξ‖ := by
        rw [hξ_norm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hxy_ge (sub_pos.2 hp).le) (one_div_pos.2 hγ).le
      have hval_pow : ((highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal) ^ θ ≤ η ^ θ :=
        Real.rpow_le_rpow (sub_pos.2 hxval.1).le (by linarith [hxval.2]) hθ_Ioo.1.le
      calc ((highOrderMoreauEnv φ p γ x).toReal - (φ x₀).toReal) ^ θ
          ≤ η ^ θ := hval_pow
        _ = K_far * m_far := by dsimp only [K_far]; field_simp [hm_far_pos.ne']
        _ ≤ K_far * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ_ge (by positivity)
        _ ≤ K * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hpow_le (inv_pos.2 hK_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul] at hmul

/-- **One-sided KL exponent transfer to HOME at an arbitrary point**: one-sided
`HasSubdiffLojasiewiczAt φ x₀ θ` (`θ ∈ Set.Ico ((p - 1) / p) 1`) transfers to
`HasSubdiffLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ`. -/
theorem hasSubdiffLojasiewiczAt_highOrderMoreauEnv {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ θ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    {x₀ : E} (hθ : θ ∈ Set.Ico ((p - 1) / p) 1) (hkl : HasSubdiffLojasiewiczAt φ x₀ θ) :
    HasSubdiffLojasiewiczAt (highOrderMoreauEnv φ p γ) x₀ θ := by
  by_cases hx₀ : x₀ ∈ proxFixedSet φ p γ
  · exact hasSubdiffLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet
      hφ hlsc hp hγ hγ_lt hx₀ hθ hkl
  · have h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff (highOrderMoreauEnv φ p γ) x₀ := fun hmem ↦
      hx₀ (limitingCritSet_highOrderMoreauEnv_subset_proxFixedSet hφ hlsc hp hγ hγ_lt hmem)
    exact hasSubdiffLojasiewiczAt_of_zero_notMem_limitingSubdiff
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x₀)
      (highOrderMoreauEnv_ne_top hφ p γ x₀) h0 (theta_mem_Ioo_of_Ico hp hθ)

/-- **Global one-sided KL exponent transfer to HOME**: if `φ` satisfies
`HasSubdiffLojasiewiczAt φ y θ` (`θ ∈ Set.Ico ((p - 1) / p) 1`) at every point `y` with nonempty
`limitingSubdiff φ y`, then `highOrderMoreauEnv φ p γ` satisfies `HasSubdiffLojasiewiczAt` with
exponent `θ` at every `x : E`. -/
theorem hasSubdiffLojasiewiczAt_highOrderMoreauEnv_of_forall {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    {p γ θ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold φ p)
    (hθ : θ ∈ Set.Ico ((p - 1) / p) 1)
    (hkl : ∀ y : E, (limitingSubdiff φ y).Nonempty → HasSubdiffLojasiewiczAt φ y θ)
    (x : E) :
    HasSubdiffLojasiewiczAt (highOrderMoreauEnv φ p γ) x θ := by
  by_cases hx : x ∈ proxFixedSet φ p γ
  · have hcrit : (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x :=
      frechetCritSet_subset_limitingCritSet φ (proxFixedSet_subset_frechetCritSet hp hγ hx)
    exact hasSubdiffLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet
      hφ hlsc hp hγ hγ_lt hx hθ (hkl x ⟨0, hcrit⟩)
  · have h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff (highOrderMoreauEnv φ p γ) x := fun hmem ↦
      hx (limitingCritSet_highOrderMoreauEnv_subset_proxFixedSet hφ hlsc hp hγ hγ_lt hmem)
    exact hasSubdiffLojasiewiczAt_of_zero_notMem_limitingSubdiff
      (highOrderMoreauEnv_ne_bot hφ hlsc hp hγ hγ_lt x)
      (highOrderMoreauEnv_ne_top hφ p γ x) h0 (theta_mem_Ioo_of_Ico hp hθ)

end HomeKL

/-! ### Non-Vacuity and Exponent-Threshold Sharpness Witnesses -/

section Witnesses

private lemma frechetSubdiff_congr_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiff f x = frechetSubdiff g x := by
  ext ξ
  have hx : f x = g x := hfg.eq_of_nhds
  simp only [mem_frechetSubdiff_iff, hx]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  exact eventually_congr (hfg.mono fun y hy ↦ by rw [hy])

private lemma limitingSubdiff_subset_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiff f x ⊆ limitingSubdiff g x := by
  obtain ⟨s, hs_eq, hs_open, hxs⟩ := eventually_nhds_iff.1 hfg
  intro ξ hξ
  rcases hξ with ⟨hb, ht, u, η, hη_mem, hu, hval, hη⟩
  have hxg : f x = g x := hs_eq x hxs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hs_open.mem_nhds hxs))
  refine ⟨hxg ▸ hb, hxg ▸ ht, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
  · have hus : u (n + N) ∈ s := hN (n + N) (Nat.le_add_left N n)
    have hnhds : f =ᶠ[𝓝 (u (n + N))] g :=
      eventually_nhds_iff.2 ⟨s, hs_eq, hs_open, hus⟩
    exact (frechetSubdiff_congr_of_eventuallyEq hnhds) ▸ (hη_mem (n + N))
  · have hval' := hval.comp (tendsto_add_atTop_nat N)
    rw [hxg] at hval'
    exact hval'.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [hs_eq (u (n + N)) (hN (n + N) (Nat.le_add_left N n))]

private lemma limitingSubdiff_congr_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiff f x = limitingSubdiff g x :=
  Subset.antisymm (limitingSubdiff_subset_of_eventuallyEq hfg)
    (limitingSubdiff_subset_of_eventuallyEq hfg.symm)

/-- `[Nontrivial]` positive witness for `highOrderProxJoint` and `highOrderMoreauEnv` KL exponent
preservation: for `φ(x) = x ^ 2` on `ℝ`, `p = 2`, `γ = 1`, `0` is a proximal fixed point with
`HasTwoSidedLojasiewiczAt φ 0 (1 / 2)`, and both `highOrderProxJoint φ 2 1` at `(0, 0)` and
`highOrderMoreauEnv φ 2 1` at `0` satisfy `HasTwoSidedLojasiewiczAt` with exponent `1 / 2`. -/
theorem exists_nontrivial_hasTwoSidedLojasiewiczAt_highOrderMoreau :
    let φ : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    IsProperPotential φ ∧ LowerSemicontinuous φ ∧ highOrderProxThreshold φ 2 = ⊤ ∧
      (0 : ℝ) ∈ proxFixedSet φ 2 1 ∧
      HasTwoSidedLojasiewiczAt φ 0 (1 / 2) ∧
      HasTwoSidedLojasiewiczAt (highOrderProxJoint φ 2 1) (WithLp.toLp 2 ((0 : ℝ), 0)) (1 / 2) ∧
      HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ 2 1) 0 (1 / 2) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let φ : ℝ → EReal := fun t ↦ (g t : EReal)
  have hprop : IsProperPotential φ := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (continuous_id.pow 2)).lowerSemicontinuous
  have hthresh : highOrderProxThreshold φ 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos fun y ↦
      EReal.coe_le_coe_iff.2 (sq_nonneg y)
  have hfix : (0 : ℝ) ∈ proxFixedSet φ 2 1 := by
    rw [mem_proxFixedSet_iff]
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun y ↦ ?_)
    simp only [φ, g, highOrderProxObj_apply, zero_pow two_ne_zero, zero_sub, norm_neg,
      Real.norm_eq_abs, Real.rpow_two, sq_abs, zero_div, EReal.coe_zero, add_zero,
      ← EReal.coe_add]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg y]
  have hkl : HasTwoSidedLojasiewiczAt φ 0 (1 / 2) := by
    rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 2, by norm_num, fun y _ _ _ _ _ ξ hξ ↦ ?_⟩
    have hg_cd : ContDiffAt ℝ 1 g y := (contDiff_id.pow 2).contDiffAt
    have hg_deriv : HasDerivAt g (2 * y) y := by simpa [g] using hasDerivAt_pow 2 y
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_cd, Set.mem_singleton_iff] at hξ
    have hξ1 : ξ 1 = 2 * y := by rw [hξ, hg_deriv.hasFDerivAt.fderiv]; simp
    have hnorm : 2 * |y| ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      rw [hξ1, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    have hrpow : |(φ y).toReal - (φ 0).toReal| ^ (1 / 2 : ℝ) = |y| := by
      simp only [φ, g, EReal.toReal_coe, zero_pow two_ne_zero, sub_zero,
        abs_of_nonneg (sq_nonneg y), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hrpow]
    exact hnorm
  have hθ : (1 / 2 : ℝ) ∈ Set.Ico (((2 : ℝ) - 1) / 2) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hprop, hlsc, hthresh, hfix, hkl,
    hasTwoSidedLojasiewiczAt_highOrderProxJoint_diag one_lt_two zero_lt_one hθ hkl,
    hasTwoSidedLojasiewiczAt_highOrderMoreauEnv_of_mem_proxFixedSet hprop hlsc one_lt_two
      zero_lt_one (hthresh ▸ ENNReal.ofReal_lt_top) hfix hθ hkl⟩

private lemma not_hasTwoSidedLojasiewiczAt_abs_env :
    ¬ HasTwoSidedLojasiewiczAt
        (highOrderMoreauEnv (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 2 1) 0 0 := by
  let φ : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  change ¬ HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ 2 1) 0 0
  have henv_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      highOrderMoreauEnv φ 2 1 x = ((x ^ 2 / 2 : ℝ) : EReal) := by
    intro x hx
    refine le_antisymm ?_ (le_highOrderMoreauEnv_iff.2 fun y ↦ ?_)
    · simpa [φ, highOrderProxObj_apply] using highOrderMoreauEnv_le φ 2 1 x 0
    · rw [highOrderProxObj_apply]
      dsimp only [φ]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, Real.rpow_two, sq_abs]
      have hx_abs : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
      have hxy : x * y ≤ |y| := by
        calc x * y ≤ |x * y| := le_abs_self _
          _ = |x| * |y| := abs_mul x y
          _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx_abs (abs_nonneg y)
          _ = |y| := one_mul _
      nlinarith [sq_nonneg y]
  have henv0 : highOrderMoreauEnv φ 2 1 0 = (0 : EReal) := by
    simpa using henv_eq 0 ⟨by norm_num, by norm_num⟩
  intro h
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at h
  rcases h with ⟨_, _, _, U, hU, η, hη, c, hc, hkl_ineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let x : ℝ := min (r / 2) (min (1 / 2) (min (c / 2) (Real.sqrt η / 2)))
  have hx_pos : 0 < x := lt_min (half_pos hr) (lt_min (by norm_num)
    (lt_min (half_pos hc) (half_pos (Real.sqrt_pos.2 hη))))
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by
    have : x ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith⟩
  have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
    have : x ≤ r / 2 := min_le_left _ _
    linarith
  have hx_sq_lt : x ^ 2 / 2 < η := by
    have hx_le : x ≤ Real.sqrt η / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : x ^ 2 ≤ (Real.sqrt η / 2) ^ 2 := by nlinarith
    rw [div_pow, Real.sq_sqrt hη.le] at hsq
    linarith
  have hx_val : highOrderMoreauEnv φ 2 1 x = ((x ^ 2 / 2 : ℝ) : EReal) := henv_eq x hx_Ioo
  have hdiff_pos : 0 < |(highOrderMoreauEnv φ 2 1 x).toReal -
      (highOrderMoreauEnv φ 2 1 0).toReal| := by
    rw [hx_val, henv0, EReal.toReal_coe, EReal.toReal_zero, sub_zero,
      abs_of_pos (by positivity)]
    positivity
  have hdiff_lt : |(highOrderMoreauEnv φ 2 1 x).toReal -
      (highOrderMoreauEnv φ 2 1 0).toReal| < η := by
    rw [hx_val, henv0, EReal.toReal_coe, EReal.toReal_zero, sub_zero,
      abs_of_pos (by positivity)]
    exact hx_sq_lt
  have hev : highOrderMoreauEnv φ 2 1 =ᶠ[𝓝 x] fun t : ℝ ↦ ((t ^ 2 / 2 : ℝ) : EReal) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2) henv_eq
  have hcd : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ 2 / 2) x :=
    ((contDiff_id.pow 2).div_const 2).contDiffAt
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  let ξ : ℝ →L[ℝ] ℝ := x • ContinuousLinearMap.id ℝ ℝ
  have hξ_mem : ξ ∈ limitingSubdiff (highOrderMoreauEnv φ 2 1) x := by
    rw [limitingSubdiff_congr_of_eventuallyEq hev,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd, Set.mem_singleton_iff,
      hd.hasFDerivAt.fderiv]
    ext; simp [ξ, smul_eq_mul]
  have hbound := hkl_ineq x (hrU hx_ball) (by rw [hx_val]; exact EReal.coe_ne_bot _)
    (by rw [hx_val]; exact EReal.coe_ne_top _) hdiff_pos hdiff_lt ξ hξ_mem
  rw [Real.rpow_zero, mul_one] at hbound
  have hξ_norm : ‖ξ‖ = x := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_of_nonneg hx_pos.le, ContinuousLinearMap.norm_id, mul_one]
  have hx_le_c2 : x ≤ c / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  linarith

private lemma not_hasTwoSidedLojasiewiczAt_abs_joint :
    ¬ HasTwoSidedLojasiewiczAt
        (highOrderProxJoint (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 2 1)
        (WithLp.toLp 2 ((0 : ℝ), 0)) 0 := by
  let φ : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  change ¬ HasTwoSidedLojasiewiczAt (highOrderProxJoint φ 2 1) (WithLp.toLp 2 ((0 : ℝ), 0)) 0
  intro h
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at h
  rcases h with ⟨_, _, _, U, hU, η, hη, c, hc, hkl_ineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let x : ℝ := min (r / 2) (min (c / 4) (Real.sqrt η / 2))
  have hx_pos : 0 < x :=
    lt_min (half_pos hr) (lt_min (by positivity) (half_pos (Real.sqrt_pos.2 hη)))
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), 0)
  let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (x, 0)
  have hw_ball : w ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_w : ‖w - z₀‖ = x := by
      have heq : w - z₀ = WithLp.toLp 2 (x, (0 : ℝ)) := by
        apply WithLp.ofLp_injective 2; ext <;> simp [w, z₀]
      rw [heq, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_of_pos hx_pos]
    rw [hnorm_w]
    have : x ≤ r / 2 := min_le_left _ _
    linarith
  have hz₀_val : highOrderProxJoint φ 2 1 z₀ = (0 : EReal) := by
    simp [z₀, φ, highOrderProxObj_apply]
  have hw_val : highOrderProxJoint φ 2 1 w = ((x ^ 2 / 2 : ℝ) : EReal) := by
    simp [w, φ, highOrderProxObj_apply, Real.norm_eq_abs]
  have hdiff_pos : 0 < |(highOrderProxJoint φ 2 1 w).toReal -
      (highOrderProxJoint φ 2 1 z₀).toReal| := by
    rw [hw_val, hz₀_val, EReal.toReal_coe, EReal.toReal_zero, sub_zero,
      abs_of_pos (by positivity)]
    positivity
  have hdiff_lt : |(highOrderProxJoint φ 2 1 w).toReal -
      (highOrderProxJoint φ 2 1 z₀).toReal| < η := by
    rw [hw_val, hz₀_val, EReal.toReal_coe, EReal.toReal_zero, sub_zero,
      abs_of_pos (by positivity)]
    have hx_le : x ≤ Real.sqrt η / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : x ^ 2 ≤ (Real.sqrt η / 2) ^ 2 := by nlinarith
    rw [div_pow, Real.sq_sqrt hη.le] at hsq
    linarith
  have h0_sub : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ 0 :=
    zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (Filter.Eventually.of_forall fun t ↦ EReal.coe_le_coe_iff.2 (by simp [abs_nonneg]))
  let g' : ℝ →L[ℝ] ℝ := x • ContinuousLinearMap.id ℝ ℝ
  let ξ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    g'.comp (WithLp.fstL 2 ℝ ℝ ℝ) - g'.comp (WithLp.sndL 2 ℝ ℝ ℝ)
  have hξ_mem : ξ ∈ limitingSubdiff (highOrderProxJoint φ 2 1) w := by
    rw [mem_limitingSubdiff_highOrderProxJoint_iff one_lt_two]
    have hg'_eq : ((1 / (1 : ℝ)) * ‖w.fst - w.snd‖ ^ ((2 : ℝ) - 2)) •
        innerSL ℝ (w.fst - w.snd) = g' := by
      ext
      simp [w, g', sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos, Real.rpow_zero]
    rw [hg'_eq]
    refine ⟨?_, ?_⟩
    · ext; simp [ξ, g', smul_eq_mul]
    · have hzero : ξ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
          ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) + g' = 0 := by
        ext; simp [ξ, g', smul_eq_mul]
      rw [hzero]
      exact h0_sub
  have hbound := hkl_ineq w (hrU hw_ball) (by rw [hw_val]; exact EReal.coe_ne_bot _)
    (by rw [hw_val]; exact EReal.coe_ne_top _) hdiff_pos hdiff_lt ξ hξ_mem
  rw [Real.rpow_zero, mul_one] at hbound
  have hξ_norm : ‖ξ‖ ≤ 2 * x := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hfst : |u.fst| ≤ ‖u‖ := WithLp.norm_fst_le _ u
    have hsnd : |u.snd| ≤ ‖u‖ := WithLp.norm_snd_le _ u
    have hu_val : ‖ξ u‖ = |x * (u.fst - u.snd)| := by
      simp [ξ, g', smul_eq_mul, mul_sub]
    rw [hu_val, abs_mul, abs_of_pos hx_pos]
    have habs : |u.fst - u.snd| ≤ 2 * ‖u‖ := by
      calc |u.fst - u.snd| ≤ |u.fst| + |u.snd| := abs_sub _ _
        _ ≤ ‖u‖ + ‖u‖ := add_le_add hfst hsnd
        _ = 2 * ‖u‖ := by ring
    nlinarith
  have hx_le_c4 : x ≤ c / 4 := (min_le_right _ _).trans (min_le_left _ _)
  linarith

/-- `[Nontrivial]` sharpness witness for the exponent threshold `θ ≥ (p - 1) / p`: for
`φ(x) = |x|` on `ℝ`, `p = 2`, `γ = 1`, `0` is a proximal fixed point and `φ` satisfies
`HasTwoSidedLojasiewiczAt φ 0 0` (exponent `0 < (2 - 1) / 2 = 1 / 2`), yet both
`highOrderMoreauEnv φ 2 1` at `0` and `highOrderProxJoint φ 2 1` at `(0, 0)` fail
`HasTwoSidedLojasiewiczAt` with exponent `0`. -/
theorem exists_nontrivial_not_hasTwoSidedLojasiewiczAt_highOrderMoreau_zero :
    let φ : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    (0 : ℝ) ∈ proxFixedSet φ 2 1 ∧
      HasTwoSidedLojasiewiczAt φ 0 0 ∧
      ¬ HasTwoSidedLojasiewiczAt (highOrderMoreauEnv φ 2 1) 0 0 ∧
      ¬ HasTwoSidedLojasiewiczAt (highOrderProxJoint φ 2 1) (WithLp.toLp 2 ((0 : ℝ), 0)) 0 := by
  let φ : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  have hfix : (0 : ℝ) ∈ proxFixedSet φ 2 1 := by
    rw [mem_proxFixedSet_iff]
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun y ↦ ?_)
    simp only [φ, highOrderProxObj_apply, abs_zero, zero_sub, norm_neg, Real.norm_eq_abs,
      Real.rpow_two, sq_abs]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [abs_nonneg y, sq_nonneg y]
  have hkl0 : HasTwoSidedLojasiewiczAt φ 0 0 := by
    rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨le_rfl, zero_lt_one⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 1, zero_lt_one,
      fun y _ _ _ hpos _ ξ hξ ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]
    have hy0 : y ≠ 0 := fun hy ↦ by subst hy; simp [φ] at hpos
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · have hev : φ =ᶠ[𝓝 y] fun t : ℝ ↦ ((-t : ℝ) : EReal) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp [φ, abs_of_neg ht]
      have hcd : ContDiffAt ℝ 1 (fun t : ℝ ↦ -t) y := contDiff_id.neg.contDiffAt
      have hsub_eq : limitingSubdiff φ y = {fderiv ℝ (fun t : ℝ ↦ -t) y} := by
        rw [limitingSubdiff_congr_of_eventuallyEq hev]
        exact limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd
      rw [hsub_eq, Set.mem_singleton_iff] at hξ
      have hξ1 : ξ 1 = -1 := by
        rw [hξ, (hasDerivAt_neg y).hasFDerivAt.fderiv]; simp
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      simpa [hξ1] using h1
    · have hev : φ =ᶠ[𝓝 y] fun t : ℝ ↦ (t : EReal) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by simp [φ, abs_of_pos ht]
      have hcd : ContDiffAt ℝ 1 (fun t : ℝ ↦ t) y := contDiff_id.contDiffAt
      have hsub_eq : limitingSubdiff φ y = {fderiv ℝ (fun t : ℝ ↦ t) y} := by
        rw [limitingSubdiff_congr_of_eventuallyEq hev]
        exact limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd
      rw [hsub_eq, Set.mem_singleton_iff] at hξ
      have hξ1 : ξ 1 = 1 := by
        rw [hξ, (hasDerivAt_id' y).hasFDerivAt.fderiv]; simp
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      simpa [hξ1] using h1
  exact ⟨hfix, hkl0, not_hasTwoSidedLojasiewiczAt_abs_env,
    not_hasTwoSidedLojasiewiczAt_abs_joint⟩

end Witnesses

end VariationalAnalysis
