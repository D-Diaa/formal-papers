/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalMomentEvolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Smooth Compactly Supported Density in Weighted $H^1_\gamma(\mathbb{R}^d)$

This module proves that every whole-space Sobolev function $f \in H^1(\mathbb{R}^d)$ with
weighted gradient $\langle \cdot \rangle^{\gamma/2} \nabla_w f \in L^2(\mathbb{R}^d; \mathbb{R}^d)$
($\gamma \ge 0$, $d \ge 1$) can be approximated simultaneously in $L^2(\mathbb{R}^d)$ and in the
weighted $L^2$ gradient norm by functions $g_n \in C_c^\infty(\mathbb{R}^d)$.

The proof combines:
1. A weighted commutator bound for normalized smooth bump mollifications using
   `TauCeti.tendsto_eLpNorm_normed_convolution_sub` and `TauCeti.eLpNorm_normed_convolution_le`.
2. A weighted Hardy inequality for $C^2 \cap L^2$ functions on $\mathbb{R}^d$ ($d \ge 1$) via the
   $C^1_c$ divergence theorem applied to $(\zeta_R \omega_\varepsilon f^2) v$, showing
   $\langle \cdot \rangle^{\gamma/2 - 1} f \in L^2(\mathbb{R}^d)$.
3. Radial cutoff truncation $\zeta_R f_k$ of the mollified approximants and diagonalization.

## Main declarations

- `TauCeti.PDE.abs_japaneseBracket_sub_le`: $1$-Lipschitz bound for `japaneseBracket`.
- `TauCeti.PDE.tendsto_weighted_eLpNorm_two_normed_convolution_sub`: weighted $L^2$ convergence of
  normalized bump mollifications.
- `TauCeti.PDE.memLp_two_japaneseBracket_sub_one_mul_of_contDiff`: weighted Hardy inequality for
  $C^2 \cap L^2$ functions in dimension $d \ge 1$.
- `TauCeti.PDE.exists_smooth_compactSupport_approx_weightedH1`: $C_c^\infty(\mathbb{R}^d)$ density
  in weighted $H^1_\gamma(\mathbb{R}^d)$.
-/

@[expose] public section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution

namespace TauCeti.PDE

open PaperLib.Analysis.ParabolicCauchyRegularity

variable {d : ℕ}

/-! ### Section 1: Lipschitz Japanese bracket and weighted $L^2$ mollification -/

/-- The Japanese bracket is $1$-Lipschitz on $\mathbb{R}^d$:
$|\langle x \rangle - \langle y \rangle| \le \|x - y\|$. -/
lemma abs_japaneseBracket_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    |japaneseBracket x - japaneseBracket y| ≤ ‖x - y‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ contDiff_japaneseBracket.differentiable (by simp) z)
    (fun z _ ↦ norm_fderiv_japaneseBracket_le z) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_rpow_ratio_sub_one_le {α r : ℝ} (hα : 0 ≤ α) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) {x y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ r) :
    |japaneseBracket x ^ α / japaneseBracket (x - y) ^ α - 1| ≤
      max ((1 + r) ^ α - 1) (1 - (1 - r) ^ α) := by
  have hdiff : |japaneseBracket x - japaneseBracket (x - y)| ≤ r := by
    calc |japaneseBracket x - japaneseBracket (x - y)|
        ≤ ‖x - (x - y)‖ := abs_japaneseBracket_sub_le x (x - y)
      _ = ‖y‖ := by simp
      _ ≤ r := hy
  have hjb : 1 ≤ japaneseBracket (x - y) := one_le_japaneseBracket (x - y)
  have hjb_pos : 0 < japaneseBracket (x - y) := japaneseBracket_pos (x - y)
  have hup : japaneseBracket x / japaneseBracket (x - y) ≤ 1 + r := by
    rw [div_le_iff₀ hjb_pos]
    have h1 : japaneseBracket x ≤ japaneseBracket (x - y) + r := by
      linarith [(abs_le.mp hdiff).2]
    nlinarith
  have hlo : 1 - r ≤ japaneseBracket x / japaneseBracket (x - y) := by
    rw [le_div_iff₀ hjb_pos]
    have h1 : japaneseBracket (x - y) - r ≤ japaneseBracket x := by
      linarith [(abs_le.mp hdiff).1]
    nlinarith
  have hratio_eq : japaneseBracket x ^ α / japaneseBracket (x - y) ^ α =
      (japaneseBracket x / japaneseBracket (x - y)) ^ α :=
    (Real.div_rpow (japaneseBracket_nonneg x) (japaneseBracket_nonneg (x - y)) α).symm
  have hle_up : (japaneseBracket x / japaneseBracket (x - y)) ^ α ≤ (1 + r) ^ α :=
    Real.rpow_le_rpow (div_nonneg (japaneseBracket_nonneg x) hjb_pos.le) hup hα
  have hle_lo : (1 - r) ^ α ≤ (japaneseBracket x / japaneseBracket (x - y)) ^ α :=
    Real.rpow_le_rpow (by linarith) hlo hα
  rw [hratio_eq, abs_le]
  constructor
  · have h1 : 1 - (1 - r) ^ α ≤ max ((1 + r) ^ α - 1) (1 - (1 - r) ^ α) := le_max_right _ _
    linarith
  · have h2 : (1 + r) ^ α - 1 ≤ max ((1 + r) ^ α - 1) (1 - (1 - r) ^ α) := le_max_left _ _
    linarith

private lemma weighted_commutator_pointwise_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f 2 volume)
    (hfw : MemLp (fun v ↦ japaneseBracket v ^ α • f v) 2 volume)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (hr : φ.rOut ≤ 1 / 2)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖japaneseBracket v ^ α • ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) v) -
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume]
          (fun w ↦ japaneseBracket w ^ α • f w)) v‖ ≤
      max ((1 + φ.rOut) ^ α - 1) (1 - (1 - φ.rOut) ^ α) *
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume]
          (fun w ↦ ‖japaneseBracket w ^ α • f w‖)) v := by
  set G : EuclideanSpace ℝ (Fin d) → F := fun w ↦ japaneseBracket w ^ α • f w
  set ε : ℝ := max ((1 + φ.rOut) ^ α - 1) (1 - (1 - φ.rOut) ^ α)
  have hε_nn : 0 ≤ ε := by
    refine le_trans ?_ (le_max_left _ _)
    have : (1 : ℝ) ≤ (1 + φ.rOut) ^ α := Real.one_le_rpow (by linarith [φ.rOut_pos]) hα
    linarith
  have hφ_c : Continuous (φ.normed volume) := (φ.contDiff_normed (n := 0)).continuous
  have hi_f : Integrable (fun y ↦ φ.normed volume y • f (v - y)) volume := by
    simpa only [lsmul_apply] using
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        hφ_c (hf.locallyIntegrable (by norm_num)) v).integrable
  have hi_G : Integrable (fun y ↦ φ.normed volume y • G (v - y)) volume := by
    simpa only [lsmul_apply] using
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        hφ_c (hfw.locallyIntegrable (by norm_num)) v).integrable
  have hi_nG : Integrable (fun y ↦ φ.normed volume y * ‖G (v - y)‖) volume := by
    simpa only [lsmul_apply, smul_eq_mul] using
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        hφ_c (hfw.norm.locallyIntegrable (by norm_num)) v).integrable
  have hi_sf : Integrable
      (fun y ↦ japaneseBracket v ^ α • (φ.normed volume y • f (v - y))) volume :=
    hi_f.smul (japaneseBracket v ^ α)
  have hdiff_eq : japaneseBracket v ^ α • ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) v) -
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume] G) v =
      ∫ y, φ.normed volume y •
        ((japaneseBracket v ^ α / japaneseBracket (v - y) ^ α - 1) • G (v - y)) := by
    simp only [convolution_def, lsmul_apply]
    rw [← integral_smul, ← integral_sub hi_sf hi_G]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hpos : japaneseBracket (v - y) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (japaneseBracket_pos (v - y)) α).ne'
    dsimp only [G]
    rw [sub_smul, one_smul, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; congr 1; field_simp [hpos]
  rw [hdiff_eq]
  calc ‖∫ y, φ.normed volume y •
          ((japaneseBracket v ^ α / japaneseBracket (v - y) ^ α - 1) • G (v - y))‖
      ≤ ∫ y, ‖φ.normed volume y •
          ((japaneseBracket v ^ α / japaneseBracket (v - y) ^ α - 1) • G (v - y))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, ε * (φ.normed volume y * ‖G (v - y)‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hi_nG.const_mul ε) (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (φ.nonneg_normed y)]
        by_cases hy : y ∈ Function.support (φ.normed volume)
        · rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hy
          have hrat := abs_rpow_ratio_sub_one_le (x := v) hα φ.rOut_pos.le hr hy.le
          calc φ.normed volume y *
                (|japaneseBracket v ^ α / japaneseBracket (v - y) ^ α - 1| * ‖G (v - y)‖)
              ≤ φ.normed volume y * (ε * ‖G (v - y)‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hrat (norm_nonneg _)) (φ.nonneg_normed y)
            _ = ε * (φ.normed volume y * ‖G (v - y)‖) := by ring
        · rw [Function.notMem_support.mp hy, zero_mul, zero_mul, mul_zero]
    _ = ε * ∫ y, φ.normed volume y * ‖G (v - y)‖ := integral_const_mul _ _
    _ = ε * (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun w ↦ ‖G w‖)) v := by
        simp only [convolution_def, lsmul_apply, smul_eq_mul]

/-- Weighted $L^2$ convergence of normalized bump mollifications: if $f \in L^2$ and
$\langle \cdot \rangle^\alpha f \in L^2$ ($\alpha \ge 0$), then
$\langle \cdot \rangle^\alpha (\varphi_k \star f - f) \to 0$ in $L^2$ as `rOut → 0`. -/
theorem tendsto_weighted_eLpNorm_two_normed_convolution_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {α : ℝ} (hα : 0 ≤ α)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f 2 volume)
    (hfw : MemLp (fun v ↦ japaneseBracket v ^ α • f v) 2 volume)
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d))}
    (hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun v ↦ japaneseBracket v ^ α •
      (((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) v - f v)) 2 volume) atTop (𝓝 0) := by
  set G : EuclideanSpace ℝ (Fin d) → F := fun w ↦ japaneseBracket w ^ α • f w
  set ε : ℕ → ℝ := fun k ↦ max ((1 + (φ k).rOut) ^ α - 1) (1 - (1 - (φ k).rOut) ^ α)
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (1 + (φ k).rOut) ^ α - 1) atTop (𝓝 0) := by
      have ha : Tendsto (fun k ↦ 1 + (φ k).rOut) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hφ
      have hb : Tendsto (fun k ↦ (1 + (φ k).rOut) ^ α) atTop (𝓝 ((1 : ℝ) ^ α)) :=
        (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp ha
      simpa only [Real.one_rpow, sub_self] using hb.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 : Tendsto (fun k ↦ 1 - (1 - (φ k).rOut) ^ α) atTop (𝓝 0) := by
      have ha : Tendsto (fun k ↦ 1 - (φ k).rOut) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hφ
      have hb : Tendsto (fun k ↦ (1 - (φ k).rOut) ^ α) atTop (𝓝 ((1 : ℝ) ^ α)) :=
        (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp ha
      simpa only [Real.one_rpow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
    simpa only [max_self] using h1.max h2
  have hmain : Tendsto
      (fun k ↦ eLpNorm ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] G - G) 2 volume)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hφ hfw
  have hcomm_rhs : Tendsto
      (fun k ↦ ENNReal.ofReal (ε k) * eLpNorm G 2 volume) atTop (𝓝 0) := by
    have hof : Tendsto (fun k ↦ ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hε_tend
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const hof (Or.inr hfw.eLpNorm_lt_top.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
    (by simpa only [add_zero] using hcomm_rhs.add hmain)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hφ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hk_r : (φ k).rOut ≤ 1 / 2 := hk
  have hε_nn : 0 ≤ ε k := le_trans (by
    have h1le : (1 : ℝ) ≤ (1 + (φ k).rOut) ^ α :=
      Real.one_le_rpow (by linarith [(φ k).rOut_pos]) hα
    linarith) (le_max_left _ _)
  have hsplit : (fun v ↦ japaneseBracket v ^ α •
      (((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) v - f v)) =
      (fun v ↦ japaneseBracket v ^ α • ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) v -
        ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] G) v) +
      ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] G - G) := funext fun v ↦ by
    dsimp only [Pi.add_apply, Pi.sub_apply, G]
    rw [smul_sub]; abel
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
  have haesm_lhs : AEStronglyMeasurable
      (fun v ↦ japaneseBracket v ^ α • ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) v -
        ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] G) v) volume := by
    have hc1 : Continuous ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
      ((φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((φ k).contDiff_normed (n := (0 : ℕ∞))) (hf.locallyIntegrable (by norm_num))).continuous
    have hc2 : Continuous ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] G) :=
      ((φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((φ k).contDiff_normed (n := (0 : ℕ∞))) (hfw.locallyIntegrable (by norm_num))).continuous
    exact (((continuous_japaneseBracket_rpow α).smul hc1).sub hc2).aestronglyMeasurable
  have hmono : eLpNorm
      (fun v ↦ japaneseBracket v ^ α • ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) v -
        ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] G) v) 2 volume ≤
      eLpNorm (ε k • ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] (fun w ↦ ‖G w‖))) 2 volume := by
    refine eLpNorm_mono haesm_lhs fun v ↦ ?_
    have hpt := weighted_commutator_pointwise_le hα hf hfw (φ k) hk_r v
    have hconv_nn :
        0 ≤ ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] (fun w ↦ ‖G w‖)) v := by
      simp only [convolution_def, lsmul_apply, smul_eq_mul]
      exact integral_nonneg fun y ↦ mul_nonneg ((φ k).nonneg_normed y) (norm_nonneg _)
    dsimp only [Pi.smul_apply]
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε_nn hconv_nn)]
    exact hpt
  calc eLpNorm (fun v ↦ japaneseBracket v ^ α •
          ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) v -
          ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] G) v) 2 volume
      ≤ eLpNorm (ε k • ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume]
          (fun w ↦ ‖G w‖))) 2 volume := hmono
    _ = ENNReal.ofReal (ε k) * eLpNorm
          ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] (fun w ↦ ‖G w‖)) 2 volume := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_nn]
    _ ≤ ENNReal.ofReal (ε k) * eLpNorm (fun w ↦ ‖G w‖) 2 volume :=
        mul_le_mul_of_nonneg_left
          (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (φ k) hfw.norm) zero_le
    _ = ENNReal.ofReal (ε k) * eLpNorm G 2 volume := by
        rw [eLpNorm_norm G hfw.aestronglyMeasurable]

/-! ### Section 2: Weighted Hardy inequality for $C^2 \cap L^2$ functions -/

private lemma pointwiseDiv_id (v : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (fun w : EuclideanSpace ℝ (Fin d) ↦ w) v = (d : ℝ) := by
  change pointwiseDiv id v = (d : ℝ)
  rw [pointwiseDiv_eq_sum differentiableAt_id]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) v
        (EuclideanSpace.single i 1) = 1 := by
    intro i
    have hproj : (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) =
        EuclideanSpace.proj (𝕜 := ℝ) i := rfl
    rw [hproj, ContinuousLinearMap.fderiv]
    simp
  simp [hterm]

private lemma gradient_radialCutoff_eq_zero_of_two_mul_lt {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin d)} (hv : 2 * R < ‖v‖) :
    gradient (radialCutoff R) v = 0 := by
  have hopen : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R))ᶜ ∈ 𝓝 v :=
    Metric.isClosed_closedBall.isOpen_compl.mem_nhds (by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]; exact not_le.mpr hv)
  have hev : radialCutoff R =ᶠ[𝓝 v] 0 := by
    filter_upwards [hopen] with w hw
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hw
    exact radialCutoff_eq_zero_of_le_norm hR (not_le.mp hw).le
  simp [gradient, hev.fderiv_eq]

private lemma radialCutoff_gradient_inner_bound (d : ℕ) :
    ∃ C_r ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ v : EuclideanSpace ℝ (Fin d),
      |inner ℝ (gradient (radialCutoff R) v) v| ≤ C_r := by
  obtain ⟨C_b, hCb_nn, hgrad⟩ := exists_bound_gradient_radialCutoff d
  refine ⟨2 * C_b, by positivity, fun {R} hR v ↦ ?_⟩
  by_cases hv : ‖v‖ ≤ 2 * R
  · calc |inner ℝ (gradient (radialCutoff R) v) v|
        ≤ ‖gradient (radialCutoff R) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (C_b / R) * (2 * R) :=
          mul_le_mul (hgrad hR v) hv (norm_nonneg v) (div_nonneg hCb_nn hR.le)
      _ = 2 * C_b := by field_simp [hR.ne']
  · push Not at hv
    rw [gradient_radialCutoff_eq_zero_of_two_mul_lt hR hv, inner_zero_left, abs_zero]
    positivity

private lemma regularizedWeight_le_inv_rpow {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) ^ (α / 2) ≤ ε⁻¹ ^ (α / 2) := by
  have hden_pos : 0 < 1 + ε * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg ‖v‖]
  have hrat_nn : 0 ≤ (1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2)) := by positivity
  refine Real.rpow_le_rpow hrat_nn ?_ (by positivity)
  rw [div_le_iff₀ hden_pos]
  have : ε⁻¹ * (1 + ε * (1 + ‖v‖ ^ 2)) = ε⁻¹ + (1 + ‖v‖ ^ 2) := by field_simp [hε.ne']
  linarith [inv_pos.mpr hε]

private lemma regularizedWeight_mul_norm_sq_le {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) ^ (α / 2) * ‖v‖ ^ 2 ≤
      japaneseBracket v ^ (α + 2) := by
  have hq_ge : 1 ≤ 1 + ‖v‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖v‖)
  have hden_pos : 0 < 1 + ε * (1 + ‖v‖ ^ 2) := by nlinarith
  have hrat_pos : 0 < (1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2)) :=
    div_pos (lt_of_lt_of_le zero_lt_one hq_ge) hden_pos
  have h1 : ((1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) ^ (α / 2) ≤ (1 + ‖v‖ ^ 2) ^ (α / 2) :=
    Real.rpow_le_rpow hrat_pos.le (div_le_self (by linarith) (by nlinarith)) (by positivity)
  have h2 : (1 + ‖v‖ ^ 2) ^ (α / 2) = japaneseBracket v ^ α := by
    rw [← japaneseBracket_sq v, ← Real.rpow_natCast, ← Real.rpow_mul (japaneseBracket_nonneg v)]
    congr 1; push_cast; ring
  have h3 : ‖v‖ ^ 2 ≤ japaneseBracket v ^ 2 := by rw [japaneseBracket_sq v]; linarith
  calc ((1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) ^ (α / 2) * ‖v‖ ^ 2
      ≤ japaneseBracket v ^ α * japaneseBracket v ^ 2 :=
        mul_le_mul (h1.trans_eq h2) h3 (sq_nonneg ‖v‖)
          (Real.rpow_nonneg (japaneseBracket_nonneg v) α)
    _ = japaneseBracket v ^ α * japaneseBracket v ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = japaneseBracket v ^ (α + 2) := (Real.rpow_add (japaneseBracket_pos v) α 2).symm

private lemma contDiff_regularizedWeight {α ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) ^ (α / 2)) := by
  have hq_cd : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖v‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hden_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < 1 + ε * (1 + ‖v‖ ^ 2) := fun v ↦ by
    nlinarith [sq_nonneg ‖v‖]
  have hrat_cd : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) :=
    hq_cd.div (contDiff_const.add (contDiff_const.mul hq_cd)) fun v ↦ (hden_pos v).ne'
  exact hrat_cd.rpow_const_of_ne fun v ↦
    (div_pos (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2) (hden_pos v)).ne'

private lemma fderiv_regularizedWeight_self_nonneg {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖w‖ ^ 2) / (1 + ε * (1 + ‖w‖ ^ 2))) ^ (α / 2)) v v := by
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ 1 + ‖w‖ ^ 2
  have hden_pos : 0 < 1 + ε * q v := by dsimp only [q]; nlinarith [sq_nonneg ‖v‖]
  have hrat_pos : 0 < q v / (1 + ε * q v) := div_pos (by dsimp only [q]; positivity) hden_pos
  have hq_fd : HasFDerivAt q (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (1 : ℝ)
  have hd_rat : HasDerivAt (fun s : ℝ ↦ s / (1 + ε * s)) (1 / (1 + ε * q v) ^ 2) (q v) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + ε * s) ε (q v) := by
      simpa only [mul_one] using ((hasDerivAt_id' (q v)).const_mul ε).const_add (1 : ℝ)
    refine (HasDerivAt.div (hasDerivAt_id' (q v)) h1 hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hd_pow : HasDerivAt (fun s : ℝ ↦ (s / (1 + ε * s)) ^ (α / 2))
      ((α / 2) * (q v / (1 + ε * q v)) ^ (α / 2 - 1) * (1 / (1 + ε * q v) ^ 2)) (q v) :=
    (HasDerivAt.rpow_const hd_rat (Or.inl hrat_pos.ne')).congr_deriv (by ring)
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦
        (q w / (1 + ε * q w)) ^ (α / 2))
      (((α / 2) * (q v / (1 + ε * q v)) ^ (α / 2 - 1) * (1 / (1 + ε * q v) ^ 2)) •
        (2 • innerSL ℝ v)) v := hd_pow.comp_hasFDerivAt v hq_fd
  rw [hcomp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  have hp1 : 0 ≤ (q v / (1 + ε * q v)) ^ (α / 2 - 1) :=
    Real.rpow_nonneg hrat_pos.le (α / 2 - 1)
  positivity

private lemma weighted_hardy_pointwise_bound (hd : 0 < d) {α R : ℝ}
    {wt f : EuclideanSpace ℝ (Fin d) → ℝ} (hwt_cd : ContDiff ℝ 1 wt)
    (hwt_nn : ∀ v, 0 ≤ wt v) (hwt_rad_nn : ∀ v, 0 ≤ fderiv ℝ wt v v)
    (hwt_mul_norm_sq : ∀ v, wt v * ‖v‖ ^ 2 ≤ japaneseBracket v ^ (α + 2))
    (hf_cd : ContDiff ℝ 2 f) (v : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * (radialCutoff R v * wt v * f v ^ 2) ≤
      |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2 +
      ((d : ℝ) / 2) * (radialCutoff R v * wt v * f v ^ 2) +
      (2 / (d : ℝ)) * (japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2) +
      pointwiseDiv (fun w ↦ (radialCutoff R w * wt w * f w ^ 2) • w) v := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ radialCutoff R w * wt w * f w ^ 2
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (((contDiff_radialCutoff R).of_le (by simp)).mul hwt_cd).mul
      ((hf_cd.of_le one_le_two).pow 2)
  have hdiv_eq : pointwiseDiv (fun w ↦ φ w • w) v =
      inner ℝ (gradient (radialCutoff R) v) v * wt v * f v ^ 2 +
      radialCutoff R v * fderiv ℝ wt v v * f v ^ 2 +
      2 * radialCutoff R v * wt v * f v * inner ℝ (gradient f v) v +
      (d : ℝ) * (radialCutoff R v * wt v * f v ^ 2) := by
    have hsmul := pointwiseDiv_smul_apply (F := fun w : EuclideanSpace ℝ (Fin d) ↦ w)
      (hφ_c1.differentiable one_ne_zero v) differentiableAt_id
    rw [hsmul, pointwiseDiv_id]
    have hfd_r := ((contDiff_radialCutoff R).differentiable (by simp) v).hasFDerivAt
    have hfd_wt := (hwt_cd.differentiable one_ne_zero v).hasFDerivAt
    have hfd_f := (hf_cd.differentiable (by norm_num) v).hasFDerivAt
    have hfd_f2 : HasFDerivAt (fun w ↦ f w ^ 2) ((2 * f v) • fderiv ℝ f v) v := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hfd_f.pow 2
    have hfd_φ : HasFDerivAt φ
        ((radialCutoff R v * wt v) • ((2 * f v) • fderiv ℝ f v) +
          f v ^ 2 • (radialCutoff R v • fderiv ℝ wt v +
            wt v • fderiv ℝ (radialCutoff R) v)) v := (hfd_r.mul hfd_wt).mul hfd_f2
    have hinner_φ : inner ℝ (gradient φ v) v = fderiv ℝ φ v v := by simp [gradient]
    have hinner_r : inner ℝ (gradient (radialCutoff R) v) v =
        fderiv ℝ (radialCutoff R) v v := by simp [gradient]
    have hinner_f : inner ℝ (gradient f v) v = fderiv ℝ f v v := by simp [gradient]
    rw [hinner_φ, hfd_φ.fderiv, hinner_r, hinner_f]
    simp only [add_apply, smul_apply, smul_eq_mul, φ]
    ring
  rw [show pointwiseDiv (fun w ↦ (radialCutoff R w * wt w * f w ^ 2) • w) v =
      pointwiseDiv (fun w ↦ φ w • w) v from rfl, hdiv_eq]
  have h1 : 0 ≤ radialCutoff R v * fderiv ℝ wt v v * f v ^ 2 :=
    mul_nonneg (mul_nonneg (radialCutoff_nonneg R v) (hwt_rad_nn v)) (sq_nonneg _)
  have h2 : -(inner ℝ (gradient (radialCutoff R) v) v * wt v * f v ^ 2) ≤
      |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2 := by
    have := neg_le_abs (inner ℝ (gradient (radialCutoff R) v) v)
    have hnn : 0 ≤ wt v * f v ^ 2 := mul_nonneg (hwt_nn v) (sq_nonneg _)
    nlinarith
  have h3 : -(2 * radialCutoff R v * wt v * f v * inner ℝ (gradient f v) v) ≤
      ((d : ℝ) / 2) * (radialCutoff R v * wt v * f v ^ 2) +
        (2 / (d : ℝ)) * (japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2) := by
    have hcs : |f v * inner ℝ (gradient f v) v| ≤ |f v| * (‖gradient f v‖ * ‖v‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    have hyoung : 2 * |f v| * (‖gradient f v‖ * ‖v‖) ≤
        ((d : ℝ) / 2) * f v ^ 2 + (2 / (d : ℝ)) * (‖v‖ ^ 2 * ‖gradient f v‖ ^ 2) := by
      have hsq : 0 ≤ ((d : ℝ) * |f v| - 2 * (‖v‖ * ‖gradient f v‖)) ^ 2 / (2 * (d : ℝ)) := by
        positivity
      have heq : ((d : ℝ) / 2) * f v ^ 2 + (2 / (d : ℝ)) * (‖v‖ ^ 2 * ‖gradient f v‖ ^ 2) -
            2 * |f v| * (‖gradient f v‖ * ‖v‖) =
          ((d : ℝ) * |f v| - 2 * (‖v‖ * ‖gradient f v‖)) ^ 2 / (2 * (d : ℝ)) := by
        rw [← sq_abs (f v)]; field_simp [hd_pos.ne']; ring
      linarith
    have hmul_rwt : 0 ≤ radialCutoff R v * wt v :=
      mul_nonneg (radialCutoff_nonneg R v) (hwt_nn v)
    have h4 : -(2 * radialCutoff R v * wt v * f v * inner ℝ (gradient f v) v) ≤
        radialCutoff R v * wt v * (2 * |f v| * (‖gradient f v‖ * ‖v‖)) := by
      have := neg_le_abs (f v * inner ℝ (gradient f v) v)
      nlinarith [hcs]
    have h5 : radialCutoff R v * wt v * ((2 / (d : ℝ)) * (‖v‖ ^ 2 * ‖gradient f v‖ ^ 2)) ≤
        (2 / (d : ℝ)) * (japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2) := by
      have hle1 : radialCutoff R v * (wt v * ‖v‖ ^ 2) ≤ japaneseBracket v ^ (α + 2) :=
        calc radialCutoff R v * (wt v * ‖v‖ ^ 2)
            ≤ 1 * (wt v * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (radialCutoff_le_one R v)
                (mul_nonneg (hwt_nn v) (sq_nonneg _))
          _ = wt v * ‖v‖ ^ 2 := one_mul _
          _ ≤ japaneseBracket v ^ (α + 2) := hwt_mul_norm_sq v
      have h6 : (2 / (d : ℝ)) * (radialCutoff R v * (wt v * ‖v‖ ^ 2)) * ‖gradient f v‖ ^ 2 ≤
          (2 / (d : ℝ)) * japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle1 (by positivity)) (sq_nonneg _)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hyoung hmul_rwt]
  linarith

private lemma weighted_hardy_cutoff_bound (hd : 0 < d) {α R : ℝ} (hR : 0 < R)
    {wt f : EuclideanSpace ℝ (Fin d) → ℝ} (hwt_cd : ContDiff ℝ 1 wt)
    (hwt_nn : ∀ v, 0 ≤ wt v) (hwt_rad_nn : ∀ v, 0 ≤ fderiv ℝ wt v v)
    (hwt_mul_norm_sq : ∀ v, wt v * ‖v‖ ^ 2 ≤ japaneseBracket v ^ (α + 2))
    (hf_cd : ContDiff ℝ 2 f)
    (hgrad_sq_int : Integrable (fun v ↦ japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2)
      volume) :
    ((d : ℝ) / 2) * ∫ v, radialCutoff R v * wt v * f v ^ 2 ≤
      (∫ v, |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2) +
        (2 / (d : ℝ)) * ∫ v, japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2 := by
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ radialCutoff R v * wt v * f v ^ 2
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (((contDiff_radialCutoff R).of_le (by simp)).mul hwt_cd).mul
      ((hf_cd.of_le one_le_two).pow 2)
  have hV_c1 : ContDiff ℝ 1 (fun v ↦ φ v • v) := hφ_c1.smul contDiff_id
  have hV_cpt : HasCompactSupport (fun v ↦ φ v • v) :=
    (((hasCompactSupport_radialCutoff hR).mul_right).mul_right).smul_right
  have hdiv0 := integral_pointwiseDiv_eq_zero_of_compactSupport hV_c1 hV_cpt
  have hi_φ : Integrable (fun v ↦ radialCutoff R v * wt v * f v ^ 2) volume :=
    ((((contDiff_radialCutoff R).continuous.mul hwt_cd.continuous).mul
      (hf_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      ((hasCompactSupport_radialCutoff hR).mul_right.mul_right))
  have hi_cut : Integrable
      (fun v ↦ |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2) volume := by
    have hc : Continuous
        (fun v ↦ |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2) :=
      ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((contDiff_radialCutoff R).continuous_fderiv (by simp))).inner continuous_id).abs.mul
        hwt_cd.continuous).mul (hf_cd.continuous.pow 2)
    have hsupp : HasCompactSupport
        (fun v : EuclideanSpace ℝ (Fin d) ↦ |inner ℝ (gradient (radialCutoff R) v) v|) :=
      ((hasCompactSupport_radialCutoff hR).fderiv (𝕜 := ℝ)).mono' fun v hv ↦
        subset_closure fun h0 ↦ hv (by simp [gradient, h0])
    exact hc.integrable_of_hasCompactSupport (hsupp.mul_right.mul_right)
  have hi_div : Integrable (fun v ↦ pointwiseDiv (fun w ↦ φ w • w) v) volume :=
    (continuous_pointwiseDiv_of_contDiff_one hV_c1).integrable_of_hasCompactSupport
      (hV_cpt.of_isClosed_subset isClosed_closure
        (closure_minimal (fun v hv ↦ by
          by_contra hnot
          have hev : (fun w ↦ φ w • w) =ᶠ[𝓝 v] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          exact hv (by simp [pointwiseDiv_apply, hev.fderiv_eq])) isClosed_closure))
  have hi1 : Integrable (fun v ↦
      |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2 +
      ((d : ℝ) / 2) * (radialCutoff R v * wt v * f v ^ 2)) volume :=
    hi_cut.add (hi_φ.const_mul ((d : ℝ) / 2))
  have hi2 : Integrable (fun v ↦
      |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2 +
      ((d : ℝ) / 2) * (radialCutoff R v * wt v * f v ^ 2) +
      (2 / (d : ℝ)) * (japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2)) volume :=
    hi1.add (hgrad_sq_int.const_mul (2 / (d : ℝ)))
  have hi_rhs : Integrable (fun v ↦
      |inner ℝ (gradient (radialCutoff R) v) v| * wt v * f v ^ 2 +
      ((d : ℝ) / 2) * (radialCutoff R v * wt v * f v ^ 2) +
      (2 / (d : ℝ)) * (japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2) +
      pointwiseDiv (fun w ↦ φ w • w) v) volume :=
    hi2.add hi_div
  have hint := integral_mono (hi_φ.const_mul (d : ℝ)) hi_rhs
    (weighted_hardy_pointwise_bound hd hwt_cd hwt_nn hwt_rad_nn hwt_mul_norm_sq hf_cd)
  rw [integral_const_mul, integral_add hi2 hi_div, hdiv0, add_zero,
    integral_add hi1 (hgrad_sq_int.const_mul _),
    integral_add hi_cut (hi_φ.const_mul _), integral_const_mul, integral_const_mul] at hint
  linarith

private lemma weighted_hardy_regularized_bound {d : ℕ} (hd : 0 < d) {α ε : ℝ} (hα : 0 ≤ α)
    (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_L2 : MemLp f 2 volume)
    (hgrad_L2 : MemLp (fun v ↦ japaneseBracket v ^ ((α + 2) / 2) • gradient f v) 2 volume) :
    ∫ v, ((1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) ^ (α / 2) * f v ^ 2 ≤
      (4 / ((d : ℝ) ^ 2)) * ∫ v, japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2 := by
  set wt : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    ((1 + ‖v‖ ^ 2) / (1 + ε * (1 + ‖v‖ ^ 2))) ^ (α / 2)
  have hwt_nn : ∀ v, 0 ≤ wt v := fun v ↦ Real.rpow_nonneg (by positivity) (α / 2)
  have hwt_cd : ContDiff ℝ 1 wt := contDiff_regularizedWeight hε
  have hf_sq_int : Integrable (fun v ↦ f v ^ 2) volume := hf_L2.integrable_sq
  have hgrad_sq_int : Integrable (fun v ↦ japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2)
      volume := by
    refine hgrad_L2.norm.integrable_sq.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) ((α + 2) / 2)),
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (japaneseBracket_nonneg v)]
    congr 2; push_cast; ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨C_r, hCr_nn, hcut_bd⟩ := radialCutoff_gradient_inner_bound d
  have hL_tend : Tendsto (fun n : ℕ ↦
      ((d : ℝ) / 2) * ∫ v, radialCutoff ((n : ℝ) + 1) v * wt v * f v ^ 2) atTop
      (𝓝 (((d : ℝ) / 2) * ∫ v, wt v * f v ^ 2)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
      (bound := fun v ↦ ε⁻¹ ^ (α / 2) * f v ^ 2)
      (fun n ↦ ((((contDiff_radialCutoff ((n : ℝ) + 1)).continuous.mul hwt_cd.continuous).mul
        (hf_cd.continuous.pow 2)).aestronglyMeasurable))
      (hf_sq_int.const_mul _)
      (fun n ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
          (radialCutoff_nonneg _ v) (hwt_nn v)) (sq_nonneg _))]
        calc radialCutoff ((n : ℝ) + 1) v * wt v * f v ^ 2
            ≤ (1 * ε⁻¹ ^ (α / 2)) * f v ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul (radialCutoff_le_one _ v)
                (regularizedWeight_le_inv_rpow hα hε v) (hwt_nn v) zero_le_one) (sq_nonneg _)
          _ = ε⁻¹ ^ (α / 2) * f v ^ 2 := by rw [one_mul])
      (Eventually.of_forall fun v ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖v‖)] with n hn
        have hle : ‖v‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖v‖).trans
          (by exact_mod_cast (by omega : Nat.ceil ‖v‖ ≤ n + 1))
        rw [radialCutoff_eq_one_of_norm_le (by positivity) hle, one_mul]))
  have hcut_tend : Tendsto (fun n : ℕ ↦
      ∫ v, |inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) v| * wt v * f v ^ 2)
      atTop (𝓝 0) := by
    have h0 : ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun v ↦ (C_r * ε⁻¹ ^ (α / 2)) * f v ^ 2)
      (fun n ↦ (((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((contDiff_radialCutoff ((n : ℝ) + 1)).continuous_fderiv (by simp))).inner
        continuous_id).abs.mul hwt_cd.continuous).mul
        (hf_cd.continuous.pow 2)).aestronglyMeasurable)
      (hf_sq_int.const_mul _)
      (fun n ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (hwt_nn v))
          (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hcut_bd (by positivity) v)
          (regularizedWeight_le_inv_rpow hα hε v) (hwt_nn v) hCr_nn) (sq_nonneg _))
      (Eventually.of_forall fun v ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖v‖)] with n hn
        have hlt : ‖v‖ < (n : ℝ) + 1 :=
          (Nat.le_ceil ‖v‖).trans_lt (by exact_mod_cast (by omega : Nat.ceil ‖v‖ < n + 1))
        have hev : radialCutoff ((n : ℝ) + 1) =ᶠ[𝓝 v] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (show v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) by
              simpa [Metric.mem_ball, dist_zero_right] using hlt)] with w hw
          exact radialCutoff_eq_one_of_norm_le (by positivity)
            (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le)
        have hgr0 : gradient (radialCutoff ((n : ℝ) + 1)) v = 0 := by
          simp [gradient, hev.fderiv_eq]
        simp [hgr0])
  have hR_tend : Tendsto (fun n : ℕ ↦
      (∫ v, |inner ℝ (gradient (radialCutoff ((n : ℝ) + 1)) v) v| * wt v * f v ^ 2) +
        (2 / (d : ℝ)) * ∫ v, japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2) atTop
      (𝓝 ((2 / (d : ℝ)) * ∫ v, japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2)) := by
    simpa only [zero_add] using hcut_tend.add tendsto_const_nhds
  have hlim := le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun n ↦
    weighted_hardy_cutoff_bound hd (by positivity : (0 : ℝ) < (n : ℝ) + 1) hwt_cd hwt_nn
      (fderiv_regularizedWeight_self_nonneg hα hε) (regularizedWeight_mul_norm_sq_le hα hε)
      hf_cd hgrad_sq_int)
  have hmul := mul_le_mul_of_nonneg_left hlim (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
  have hL : (2 / (d : ℝ)) * (((d : ℝ) / 2) * ∫ v, wt v * f v ^ 2) = ∫ v, wt v * f v ^ 2 := by
    field_simp [hd_pos.ne']
  have hR : (2 / (d : ℝ)) * ((2 / (d : ℝ)) *
        ∫ v, japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2) =
      (4 / ((d : ℝ) ^ 2)) * ∫ v, japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2 := by
    field_simp [hd_pos.ne']; ring
  linarith

/-- **Weighted Hardy inequality**: for $d \ge 1$, $\gamma \in \mathbb{R}$, and
$f \in C^2(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with
$\langle \cdot \rangle^{\gamma/2} \nabla f \in L^2(\mathbb{R}^d; \mathbb{R}^d)$, the lower-order
weighted profile $\langle \cdot \rangle^{\gamma/2 - 1} f$ lies in $L^2(\mathbb{R}^d)$. -/
theorem memLp_two_japaneseBracket_sub_one_mul_of_contDiff (hd : 0 < d) {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_L2 : MemLp f 2 volume)
    (hgrad_L2 : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient f v) 2 volume) :
    MemLp (fun v ↦ japaneseBracket v ^ (γ / 2 - 1) * f v) 2 volume := by
  by_cases hγ2 : γ ≤ 2
  · refine hf_L2.mono (((continuous_japaneseBracket_rpow (γ / 2 - 1)).mul
      hf_cd.continuous).aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket v) (by linarith))
  · push Not at hγ2
    set α : ℝ := γ - 2
    have hα : 0 ≤ α := by dsimp only [α]; linarith
    have hγ_eq : α + 2 = γ := by dsimp only [α]; ring
    have hgrad_α :
        MemLp (fun v ↦ japaneseBracket v ^ ((α + 2) / 2) • gradient f v) 2 volume := by
      simpa only [hγ_eq] using hgrad_L2
    set M : ℝ :=
      (4 / ((d : ℝ) ^ 2)) * ∫ v, japaneseBracket v ^ (α + 2) * ‖gradient f v‖ ^ 2
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
      (integral_nonneg fun v ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _)
        (sq_nonneg _))
    set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    set g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n v ↦
      ENNReal.ofReal (((1 + ‖v‖ ^ 2) / (1 + ε n * (1 + ‖v‖ ^ 2))) ^ (α / 2) * f v ^ 2)
    have hcont_n : ∀ n : ℕ, Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖v‖ ^ 2) / (1 + ε n * (1 + ‖v‖ ^ 2))) ^ (α / 2) * f v ^ 2) := fun n ↦ by
      have hq : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖v‖ ^ 2) :=
        continuous_const.add (continuous_norm.pow 2)
      refine ((hq.div (continuous_const.add (continuous_const.mul hq)) fun v ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, ε]
        positivity).rpow_const fun v ↦ Or.inr (by positivity)).mul
        (hf_cd.continuous.pow 2)
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      ENNReal.continuous_ofReal.measurable.comp (hcont_n n).measurable
    have hlim_pt : ∀ v, Tendsto (fun n ↦ g n v) atTop
        (𝓝 (ENNReal.ofReal ((japaneseBracket v ^ (γ / 2 - 1) * f v) ^ 2))) := fun v ↦ by
      have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hden : Tendsto (fun n ↦ 1 + ε n * (1 + ‖v‖ ^ 2)) atTop (𝓝 1) := by
        simpa only [zero_mul, add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hε0.mul_const (1 + ‖v‖ ^ 2))
      have hdiv : Tendsto (fun n ↦ (1 + ‖v‖ ^ 2) / (1 + ε n * (1 + ‖v‖ ^ 2))) atTop
          (𝓝 (1 + ‖v‖ ^ 2)) := by
        have h := (tendsto_const_nhds (x := 1 + ‖v‖ ^ 2)).div hden one_ne_zero
        rw [div_one] at h
        exact h.congr fun _ ↦ rfl
      have hpow : Tendsto (fun n ↦
          ((1 + ‖v‖ ^ 2) / (1 + ε n * (1 + ‖v‖ ^ 2))) ^ (α / 2)) atTop
          (𝓝 ((1 + ‖v‖ ^ 2) ^ (α / 2))) :=
        (Real.continuousAt_rpow_const (1 + ‖v‖ ^ 2) (α / 2)
          (Or.inl (by positivity))).tendsto.comp hdiv
      have hval : (1 + ‖v‖ ^ 2) ^ (α / 2) * f v ^ 2 =
          (japaneseBracket v ^ (γ / 2 - 1) * f v) ^ 2 := by
        have h1 : (1 + ‖v‖ ^ 2) ^ (α / 2) = (japaneseBracket v ^ (γ / 2 - 1)) ^ 2 := by
          rw [← japaneseBracket_sq, ← Real.rpow_natCast,
            ← Real.rpow_mul (japaneseBracket_nonneg v), ← Real.rpow_natCast,
            ← Real.rpow_mul (japaneseBracket_nonneg v)]
          congr 1; dsimp only [α]; push_cast; ring
        rw [mul_pow, h1]
      rw [← hval]
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hpow.mul_const (f v ^ 2))
    have hfatou : ∫⁻ v, ENNReal.ofReal ((japaneseBracket v ^ (γ / 2 - 1) * f v) ^ 2) ≤
        ENNReal.ofReal M := by
      have h1 : (fun v ↦ ENNReal.ofReal ((japaneseBracket v ^ (γ / 2 - 1) * f v) ^ 2)) =
          fun v ↦ liminf (fun n ↦ g n v) atTop :=
        funext fun v ↦ (hlim_pt v).liminf_eq.symm
      rw [h1]
      refine (lintegral_liminf_le hg_meas).trans ?_
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
      have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
      have hbd := weighted_hardy_regularized_bound hd hα hε_pos hf_cd hf_L2 hgrad_α
      have hi_n : Integrable (fun v ↦
          ((1 + ‖v‖ ^ 2) / (1 + ε n * (1 + ‖v‖ ^ 2))) ^ (α / 2) * f v ^ 2) volume := by
        refine Integrable.mono' (hf_L2.integrable_sq.const_mul ((ε n)⁻¹ ^ (α / 2)))
          (hcont_n n).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (regularizedWeight_le_inv_rpow hα hε_pos v) (sq_nonneg _)
      have hnn : ∀ v, 0 ≤
          ((1 + ‖v‖ ^ 2) / (1 + ε n * (1 + ‖v‖ ^ 2))) ^ (α / 2) * f v ^ 2 :=
        fun v ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi_n (Eventually.of_forall hnn)]
      exact ENNReal.ofReal_le_ofReal hbd
    have haesm : AEStronglyMeasurable
        (fun v ↦ japaneseBracket v ^ (γ / 2 - 1) * f v) volume :=
      ((continuous_japaneseBracket_rpow (γ / 2 - 1)).mul hf_cd.continuous).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top haesm]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hlint : ∫⁻ v, ‖japaneseBracket v ^ (γ / 2 - 1) * f v‖ₑ ^ (2 : ℝ) =
        ∫⁻ v, ENNReal.ofReal ((japaneseBracket v ^ (γ / 2 - 1) * f v) ^ 2) := by
      refine lintegral_congr fun v ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hlint]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne

/-! ### Section 3: Smooth compactly supported density in weighted $H^1_\gamma$ -/

private lemma eLpNorm_two_eq_ofReal_sqrt_integral {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : MemLp g 2 volume) :
    eLpNorm g 2 volume = ENNReal.ofReal (Real.sqrt (∫ v, ‖g v‖ ^ 2)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have heq : (∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ v, ‖g v‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg.norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun v ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      Real.rpow_two]
  rw [heq,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    Real.sqrt_eq_rpow]

private lemma tendsto_radialCutoff_truncation_L2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_L2 : MemLp f 2 volume) :
    Tendsto (fun n : ℕ ↦
      eLpNorm ((fun v ↦ radialCutoff ((n : ℝ) + 1) v * f v) - f) 2 volume) atTop (𝓝 0) := by
  have hsub_le : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin d)),
      |radialCutoff ((n : ℝ) + 1) v * f v - f v| ≤ |f v| := fun n v ↦ by
    rw [show radialCutoff ((n : ℝ) + 1) v * f v - f v =
      (radialCutoff ((n : ℝ) + 1) v - 1) * f v by ring, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_le]
    exact ⟨by linarith [radialCutoff_nonneg ((n : ℝ) + 1) v],
      by linarith [radialCutoff_le_one ((n : ℝ) + 1) v]⟩
  have hint_tend : Tendsto (fun n : ℕ ↦
      ∫ v, ‖radialCutoff ((n : ℝ) + 1) v * f v - f v‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (bound := fun v ↦ ‖f v‖ ^ 2)
      (fun n ↦ ((((contDiff_radialCutoff ((n : ℝ) + 1)).continuous.mul hf_cd.continuous).sub
        hf_cd.continuous).norm.pow 2).aestronglyMeasurable)
      hf_L2.norm.integrable_sq
      (fun n ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [hsub_le n v, abs_nonneg (radialCutoff ((n : ℝ) + 1) v * f v - f v),
          abs_nonneg (f v)])
      (Eventually.of_forall fun v ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖v‖)] with n hn
        have hle : ‖v‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖v‖).trans
          (by exact_mod_cast (by omega : Nat.ceil ‖v‖ ≤ n + 1))
        rw [radialCutoff_eq_one_of_norm_le (by positivity) hle, one_mul, sub_self, norm_zero,
          sq, mul_zero])
  have hsqrt : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.sqrt (∫ v, ‖radialCutoff ((n : ℝ) + 1) v * f v - f v‖ ^ 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp hint_tend
  refine hsqrt.congr fun n ↦ ?_
  have hmem : MemLp ((fun v ↦ radialCutoff ((n : ℝ) + 1) v * f v) - f) 2 volume :=
    hf_L2.mono ((((contDiff_radialCutoff ((n : ℝ) + 1)).continuous.mul
      hf_cd.continuous).sub hf_cd.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hsub_le n v)
  exact (eLpNorm_two_eq_ofReal_sqrt_integral hmem).symm

private lemma exists_weighted_gradient_radialCutoff_bound (d : ℕ) (γ : ℝ) :
    ∃ C_b ≥ 0, ∀ {R : ℝ}, 1 ≤ R → ∀ v : EuclideanSpace ℝ (Fin d),
      japaneseBracket v ^ (γ / 2) * ‖gradient (radialCutoff R) v‖ ≤
        (3 * C_b) * japaneseBracket v ^ (γ / 2 - 1) := by
  obtain ⟨C_b, hCb_nn, hgrad_b⟩ := exists_bound_gradient_radialCutoff d
  refine ⟨C_b, hCb_nn, fun {R} hR v ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  by_cases hv : ‖v‖ ≤ 2 * R
  · have hjb_le : japaneseBracket v ≤ 3 * R := by
      have h1 : japaneseBracket v ≤ 1 + ‖v‖ := by
        nlinarith [japaneseBracket_sq v, japaneseBracket_nonneg v, norm_nonneg v]
      linarith
    have hpow : japaneseBracket v ^ (γ / 2) =
        japaneseBracket v ^ (γ / 2 - 1) * japaneseBracket v := by
      rw [← Real.rpow_add_one (japaneseBracket_pos v).ne']; congr 1; ring
    rw [hpow, mul_assoc]
    calc japaneseBracket v ^ (γ / 2 - 1) *
          (japaneseBracket v * ‖gradient (radialCutoff R) v‖)
        ≤ japaneseBracket v ^ (γ / 2 - 1) * ((3 * R) * (C_b / R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hjb_le (hgrad_b hR_pos v) (norm_nonneg _) (by positivity))
            (Real.rpow_nonneg (japaneseBracket_nonneg v) _)
      _ = (3 * C_b) * japaneseBracket v ^ (γ / 2 - 1) := by field_simp [hR_pos.ne']
  · push Not at hv
    rw [gradient_radialCutoff_eq_zero_of_two_mul_lt hR_pos hv, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (japaneseBracket_nonneg v) _)

private lemma gradient_radialCutoff_mul_sub {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (R : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    gradient (fun w ↦ radialCutoff R w * f w) v - gradient f v =
      (radialCutoff R v - 1) • gradient f v + f v • gradient (radialCutoff R) v := by
  have hfd : HasFDerivAt (fun w ↦ radialCutoff R w * f w)
      (radialCutoff R v • fderiv ℝ f v + f v • fderiv ℝ (radialCutoff R) v) v :=
    ((contDiff_radialCutoff R).differentiable (by simp) v).hasFDerivAt.mul
      (hf_cd.differentiable (by simp) v).hasFDerivAt
  have hgr : gradient (fun w ↦ radialCutoff R w * f w) v =
      radialCutoff R v • gradient f v + f v • gradient (radialCutoff R) v := by
    simp only [gradient, hfd.fderiv, map_add, map_smul]
  rw [hgr, sub_smul, one_smul]
  abel

private lemma tendsto_radialCutoff_truncation_weightedGrad (hd : 0 < d) {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_L2 : MemLp f 2 volume)
    (hgrad_L2 : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient f v) 2 volume) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun v ↦ japaneseBracket v ^ (γ / 2) •
      (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)) 2 volume)
      atTop (𝓝 0) := by
  have hhardy := memLp_two_japaneseBracket_sub_one_mul_of_contDiff hd
    (hf_cd.of_le (by simp)) hf_L2 hgrad_L2
  obtain ⟨C_b, hCb_nn, hcut_grad_bd⟩ := exists_weighted_gradient_radialCutoff_bound d γ
  set B : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    2 * (‖japaneseBracket v ^ (γ / 2) • gradient f v‖ ^ 2 +
      (3 * C_b) ^ 2 * ‖japaneseBracket v ^ (γ / 2 - 1) * f v‖ ^ 2)
  have hB_int : Integrable B volume :=
    (hgrad_L2.norm.integrable_sq.add (hhardy.norm.integrable_sq.const_mul _)).const_mul 2
  have hpt_bd : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin d)),
      ‖japaneseBracket v ^ (γ / 2) •
        (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)‖ ^ 2 ≤ B v := by
    intro n v
    rw [gradient_radialCutoff_mul_sub hf_cd, smul_add]
    have h1 : ‖japaneseBracket v ^ (γ / 2) •
          ((radialCutoff ((n : ℝ) + 1) v - 1) • gradient f v)‖ ≤
        ‖japaneseBracket v ^ (γ / 2) • gradient f v‖ := by
      rw [smul_comm, norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [abs_le]
      exact ⟨by linarith [radialCutoff_nonneg ((n : ℝ) + 1) v],
        by linarith [radialCutoff_le_one ((n : ℝ) + 1) v]⟩
    have h2 : ‖japaneseBracket v ^ (γ / 2) •
          (f v • gradient (radialCutoff ((n : ℝ) + 1)) v)‖ ≤
        (3 * C_b) * ‖japaneseBracket v ^ (γ / 2 - 1) * f v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _), abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _)]
      calc japaneseBracket v ^ (γ / 2) *
              (|f v| * ‖gradient (radialCutoff ((n : ℝ) + 1)) v‖)
          = |f v| * (japaneseBracket v ^ (γ / 2) *
              ‖gradient (radialCutoff ((n : ℝ) + 1)) v‖) := by ring
        _ ≤ |f v| * ((3 * C_b) * japaneseBracket v ^ (γ / 2 - 1)) :=
            mul_le_mul_of_nonneg_left (hcut_grad_bd (by linarith) v) (abs_nonneg _)
        _ = (3 * C_b) * (japaneseBracket v ^ (γ / 2 - 1) * |f v|) := by ring
    have htri := norm_add_le
      (japaneseBracket v ^ (γ / 2) • ((radialCutoff ((n : ℝ) + 1) v - 1) • gradient f v))
      (japaneseBracket v ^ (γ / 2) • (f v • gradient (radialCutoff ((n : ℝ) + 1)) v))
    have hsum := htri.trans (add_le_add h1 h2)
    dsimp only [B]
    nlinarith [norm_nonneg (japaneseBracket v ^ (γ / 2) •
        ((radialCutoff ((n : ℝ) + 1) v - 1) • gradient f v) +
        japaneseBracket v ^ (γ / 2) • (f v • gradient (radialCutoff ((n : ℝ) + 1)) v)),
      sq_nonneg (‖japaneseBracket v ^ (γ / 2) • gradient f v‖ -
        (3 * C_b) * ‖japaneseBracket v ^ (γ / 2 - 1) * f v‖)]
  have hcont_n : ∀ n : ℕ, Continuous (fun v ↦ japaneseBracket v ^ (γ / 2) •
      (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)) := fun n ↦
    (continuous_japaneseBracket_rpow (γ / 2)).smul
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (((contDiff_radialCutoff ((n : ℝ) + 1)).mul hf_cd).continuous_fderiv (by simp))).sub
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hf_cd.continuous_fderiv (by simp))))
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ v, ‖japaneseBracket v ^ (γ / 2) •
      (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (bound := B)
      (fun n ↦ ((hcont_n n).norm.pow 2).aestronglyMeasurable) hB_int
      (fun n ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt_bd n v)
      (Eventually.of_forall fun v ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖v‖)] with n hn
        have hlt : ‖v‖ < (n : ℝ) + 1 :=
          (Nat.le_ceil ‖v‖).trans_lt (by exact_mod_cast (by omega : Nat.ceil ‖v‖ < n + 1))
        have hev : (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) =ᶠ[𝓝 v] f := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (show v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) by
              simpa [Metric.mem_ball, dist_zero_right] using hlt)] with w hw
          rw [radialCutoff_eq_one_of_norm_le (by positivity)
            (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le), one_mul]
        have hgr_eq : gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v =
            gradient f v := by simp [gradient, hev.fderiv_eq]
        rw [hgr_eq, sub_self, smul_zero, norm_zero, sq, mul_zero])
  have hsqrt : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.sqrt (∫ v,
      ‖japaneseBracket v ^ (γ / 2) •
        (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)‖ ^ 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp hint_tend
  refine hsqrt.congr fun n ↦ ?_
  have hmem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) •
      (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)) 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (hcont_n n).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hle_B : ∫⁻ v, ‖japaneseBracket v ^ (γ / 2) •
          (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)‖ₑ ^
          (2 : ℝ) ≤ ∫⁻ v, ENNReal.ofReal (B v) := by
      refine lintegral_mono fun v ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (hpt_bd n v)
    have hB_fin : ∫⁻ v, ENNReal.ofReal (B v) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hB_int (Eventually.of_forall fun v ↦ by
        dsimp only [B]; positivity)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_of_le_of_lt hle_B hB_fin).ne
  exact (eLpNorm_two_eq_ofReal_sqrt_integral hmem).symm

private lemma tendsto_radialCutoff_truncation_weightedH1 (hd : 0 < d) {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_L2 : MemLp f 2 volume)
    (hgrad_L2 : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient f v) 2 volume) :
    Tendsto (fun n : ℕ ↦
      eLpNorm ((fun v ↦ radialCutoff ((n : ℝ) + 1) v * f v) - f) 2 volume) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ eLpNorm (fun v ↦ japaneseBracket v ^ (γ / 2) •
      (gradient (fun w ↦ radialCutoff ((n : ℝ) + 1) w * f w) v - gradient f v)) 2 volume)
      atTop (𝓝 0) :=
  ⟨tendsto_radialCutoff_truncation_L2 hf_cd hf_L2,
    tendsto_radialCutoff_truncation_weightedGrad hd hf_cd hf_L2 hgrad_L2⟩

/-- **$C_c^\infty(\mathbb{R}^d)$ density in weighted $H^1_\gamma(\mathbb{R}^d)$**: for every
$d \ge 1$, $\gamma \ge 0$, and $f \in H^1(\mathbb{R}^d)$ with
$\langle \cdot \rangle^{\gamma/2} \nabla_w f \in L^2(\mathbb{R}^d; \mathbb{R}^d)$, there exists
a sequence $g_n \in C_c^\infty(\mathbb{R}^d)$ converging to $f$ in $L^2(\mathbb{R}^d)$ and
satisfying $\langle \cdot \rangle^{\gamma/2} (\nabla g_n - \nabla_w f) \to 0$ in
$L^2(\mathbb{R}^d; \mathbb{R}^d)$. -/
theorem exists_smooth_compactSupport_approx_weightedH1 (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWholeSpaceSobolevH1 f)
    (hf_grad : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient f v)
      2 volume) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      Tendsto (fun n ↦ eLpNorm (g n - f) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun v ↦ japaneseBracket v ^ (γ / 2) •
        (gradient (g n) v - wholeSpaceWeakGradient f v)) 2 volume) atTop (𝓝 0) := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun k ↦
    ⟨1 / (4 * ((k : ℝ) + 1)), 1 / (2 * ((k : ℝ) + 1)), by positivity, by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hφ_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h1.congr fun k ↦ by dsimp only [φ]; field_simp
  let fk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦
    (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hfk_cd : ∀ k, ContDiff ℝ ∞ (fk k) := fun k ↦
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ k).contDiff_normed (hf.memLp_two.locallyIntegrable (by norm_num))
  have hfk_L2 : ∀ k, MemLp (fk k) 2 volume := fun k ↦
    lt_of_le_of_lt
      (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (φ k) hf.memLp_two)
      hf.memLp_two.eLpNorm_lt_top
  have hfk_grad_eq : ∀ k, gradient (fk k) =
      (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] wholeSpaceWeakGradient f := by
    intro k
    ext1 x
    have hU_mem : MemLp (fun y ↦ innerSL ℝ (wholeSpaceWeakGradient f y)) 2 volume :=
      hf.memLp_wholeSpaceWeakGradient.mono
        ((innerSL ℝ).continuous.comp_aestronglyMeasurable
          hf.memLp_wholeSpaceWeakGradient.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ (innerSL_apply_norm ℝ _).le)
    have hflip : fk k = f ⋆[(lsmul ℝ ℝ).flip, volume] (φ k).normed volume :=
      (convolution_flip (L := lsmul ℝ ℝ) (f := (φ k).normed volume) (g := f)).symm
    have hfd := hf.hasWeakFDerivOn_wholeSpaceWeakGradient.fderiv_convolution_right
      (hf.memLp_two.locallyIntegrable (by norm_num))
      (hU_mem.locallyIntegrable (by norm_num))
      ((φ k).normed volume) (φ k).contDiff_normed (φ k).hasCompactSupport_normed x
      (fun _ _ ↦ trivial)
    rw [gradient, hflip, hfd, convolution_flip]
    have hi : Integrable (fun y ↦ (φ k).normed volume y •
        innerSL ℝ (wholeSpaceWeakGradient f (x - y))) volume := by
      simpa only [lsmul_apply] using
        ((φ k).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
          ((φ k).contDiff_normed (n := 0)).continuous
          (hU_mem.locallyIntegrable (by norm_num)) x).integrable
    simp only [convolution_def, lsmul_apply]
    let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
    change e _ = _
    rw [← e.integral_comp_comm hi]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((φ k).normed volume y • innerSL ℝ (wholeSpaceWeakGradient f (x - y))) =
      (φ k).normed volume y • wholeSpaceWeakGradient f (x - y)
    rw [map_smul]
    congr 1
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply _
  have hfk_val_tend : Tendsto (fun k ↦ eLpNorm (fk k - f) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hφ_tend hf.memLp_two
  have hfk_grad_tend : Tendsto (fun k ↦ eLpNorm (fun v ↦ japaneseBracket v ^ (γ / 2) •
      (gradient (fk k) v - wholeSpaceWeakGradient f v)) 2 volume) atTop (𝓝 0) := by
    simpa only [hfk_grad_eq] using tendsto_weighted_eLpNorm_two_normed_convolution_sub
      (by positivity : 0 ≤ γ / 2) hf.memLp_wholeSpaceWeakGradient hf_grad hφ_tend
  have hfk_grad_L2 : ∀ᶠ k in atTop,
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (fk k) v) 2 volume := by
    filter_upwards [hfk_grad_tend.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with k hk
    have hdiff_mem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) •
        (gradient (fk k) v - wholeSpaceWeakGradient f v)) 2 volume := hk
    refine (hdiff_mem.add hf_grad).ae_eq (Eventually.of_forall fun v ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [smul_sub, sub_add_cancel]
  -- Diagonalize: for each n, choose k_n and R_n with both errors < 1 / (n + 1)
  have hex : ∀ n : ℕ, ∃ (k R_idx : ℕ),
      eLpNorm ((fun v ↦ radialCutoff ((R_idx : ℝ) + 1) v * fk k v) - f) 2 volume <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      eLpNorm (fun v ↦ japaneseBracket v ^ (γ / 2) •
        (gradient (fun w ↦ radialCutoff ((R_idx : ℝ) + 1) w * fk k w) v -
          wholeSpaceWeakGradient f v)) 2 volume <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    set δ : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1)))
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
    have hδ_add : δ + δ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have hev_k := (hfk_val_tend.eventually (gt_mem_nhds hδ_pos)).and
      ((hfk_grad_tend.eventually (gt_mem_nhds hδ_pos)).and hfk_grad_L2)
    obtain ⟨k, hk_val, hk_grad, hk_mem⟩ := hev_k.exists
    obtain ⟨htr_val, htr_grad⟩ :=
      tendsto_radialCutoff_truncation_weightedH1 hd (hfk_cd k) (hfk_L2 k) hk_mem
    obtain ⟨R_idx, hR_val, hR_grad⟩ :=
      ((htr_val.eventually (gt_mem_nhds hδ_pos)).and
        (htr_grad.eventually (gt_mem_nhds hδ_pos))).exists
    refine ⟨k, R_idx, ?_, ?_⟩
    · have hsplit : ((fun v ↦ radialCutoff ((R_idx : ℝ) + 1) v * fk k v) - f) =
          ((fun v ↦ radialCutoff ((R_idx : ℝ) + 1) v * fk k v) - fk k) + (fk k - f) := by
        ext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [hsplit, ← hδ_add]
      exact (eLpNorm_add_le one_le_two).trans_lt (ENNReal.add_lt_add hR_val hk_val)
    · have hsplit : (fun v ↦ japaneseBracket v ^ (γ / 2) •
          (gradient (fun w ↦ radialCutoff ((R_idx : ℝ) + 1) w * fk k w) v -
            wholeSpaceWeakGradient f v)) =
          (fun v ↦ japaneseBracket v ^ (γ / 2) •
            (gradient (fun w ↦ radialCutoff ((R_idx : ℝ) + 1) w * fk k w) v -
              gradient (fk k) v)) +
          (fun v ↦ japaneseBracket v ^ (γ / 2) •
            (gradient (fk k) v - wholeSpaceWeakGradient f v)) := funext fun v ↦ by
        dsimp only [Pi.add_apply]; rw [← smul_add, sub_add_sub_cancel]
      rw [hsplit, ← hδ_add]
      exact (eLpNorm_add_le one_le_two).trans_lt (ENNReal.add_lt_add hR_grad hk_grad)
  choose k_seq R_seq h_err using hex
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨fun n v ↦ radialCutoff ((R_seq n : ℝ) + 1) v * fk (k_seq n) v, fun n ↦
    ⟨(contDiff_radialCutoff _).mul (hfk_cd _),
      (hasCompactSupport_radialCutoff (by positivity)).mul_right⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      (fun n ↦ (h_err n).1.le),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      (fun n ↦ (h_err n).2.le)⟩

end TauCeti.PDE
