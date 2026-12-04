/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.NonlocalPerimeter.DirectionalBound
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.Topology.Sets.Opens

/-!
# Nonlocal Perimeter $\Gamma$-Convergence

Unconditional $\Gamma$-$\liminf$ lower bounds for scaled nonlocal perimeter functionals on arbitrary
open domains via mollifier contraction and smooth Taylor linearization, together with pointwise
convergence on $\mathrm{BV}(\Omega)$ and sequential $L^1(\Omega)$ $\Gamma$-convergence on bounded
Lipschitz domains and arbitrary constrained subsets under standard Lean axioms.

## Main declarations

* `MeasureTheory.kernelInteraction_congr_ae`, `MeasureTheory.nonlocalPerimeter_congr_ae`:
  invariance under $\mu|_{\Omega}$-almost-everywhere equality.
* `MeasureTheory.liminf_smooth_nonlocalPerimeter_ge`: interior lower bound
  $|D w_0|(V) \le \liminf_{k \to \infty} C_G(e_0) \mathcal{P}_{G, \varepsilon_k, W}(w_k)$ along
  uniformly $C^1$-convergent sequences on $V \Subset W$.
* `MeasureTheory.le_liminf_nonlocalPerimeter`: general $\Gamma$-$\liminf$ inequality on arbitrary
  open domains $\Omega \subseteq E$ under $L^1(\Omega)$-convergence.
* `MeasureTheory.tendsto_nonlocalPerimeter_of_isBoundedLipschitzDomain`: pointwise limit
  $\lim_{\varepsilon \to 0^+} C_G(e_0) \mathcal{P}_{G, \varepsilon, \Omega}(u) = |Du|(\Omega)$ on
  bounded Lipschitz domains.
* `MeasureTheory.tendstoGamma_nonlocalPerimeter_of_isBoundedLipschitzDomain`,
  `MeasureTheory.tendstoGamma_nonlocalPerimeter_subtype_of_isBoundedLipschitzDomain`: sequential
  $\Gamma$-convergence on $L^1(\Omega)$ and on arbitrary constrained subtypes
  $\{u \in L^1(\Omega) \mid P(u)\}$.
* `MeasureTheory.nonlocalPerimeter_gamma_witness`: concrete one-dimensional jump-discontinuity
  witness on $B(0, 1) \subset \mathbb{R}^1$.
-/

public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

section Congruence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- `MeasureTheory.kernelInteraction` depends only on the $\mu|_{\Omega}$-almost-everywhere class
of $u$. -/
theorem kernelInteraction_congr_ae {μ : Measure E} {G : E → ℝ} {ε : ℝ} {Ω : Set E}
    {u v : E → ℝ} (huv : u =ᵐ[μ.restrict Ω] v) :
    kernelInteraction μ G ε Ω u = kernelInteraction μ G ε Ω v := by
  rw [kernelInteraction_def, kernelInteraction_def]
  congr 1
  exact integral_congr_ae (huv.mono fun x hx ↦
    integral_congr_ae (huv.mono fun y hy ↦ by dsimp only; rw [hx, hy]))

/-- `MeasureTheory.nonlocalPerimeter` depends only on the $\mu|_{\Omega}$-almost-everywhere class
of $u$. -/
theorem nonlocalPerimeter_congr_ae {μ : Measure E} {G : E → ℝ} {ε : ℝ} {Ω : Set E}
    {u v : E → ℝ} (huv : u =ᵐ[μ.restrict Ω] v) :
    nonlocalPerimeter μ G ε Ω u = nonlocalPerimeter μ G ε Ω v := by
  rw [nonlocalPerimeter_def, nonlocalPerimeter_def]
  split_ifs with hε
  · rw [kernelInteraction_congr_ae huv]
  · rfl

end Congruence

section SmoothLiminf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private lemma integrable_abs_fderiv_apply {V : Opens E} (hV_cpt : IsCompact (closure (V : Set E)))
    {w₀ : E → ℝ} (hw₀ : ContDiff ℝ 1 w₀) (z : E) :
    IntegrableOn (fun x : E ↦ |fderiv ℝ w₀ x z|) (V : Set E) μ := by
  have hcont : Continuous (fun x : E ↦ |fderiv ℝ w₀ x z|) :=
    ((hw₀.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs
  exact (hcont.continuousOn.integrableOn_compact hV_cpt).mono_set subset_closure

omit [FiniteDimensional ℝ E] in
private lemma setIntegral_abs_fderiv_le_norm {V : Opens E}
    (hV_cpt : IsCompact (closure (V : Set E))) {w₀ : E → ℝ} (hw₀ : ContDiff ℝ 1 w₀) (z : E) :
    ∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ ≤
      (∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ) * ‖z‖ := by
  have hcont_norm : Continuous (fun x : E ↦ ‖fderiv ℝ w₀ x‖) :=
    (hw₀.continuous_fderiv one_ne_zero).norm
  have hi_rhs : IntegrableOn (fun x : E ↦ ‖fderiv ℝ w₀ x‖ * ‖z‖) (V : Set E) μ :=
    ((hcont_norm.mul continuous_const).continuousOn.integrableOn_compact hV_cpt).mono_set
      subset_closure
  refine (setIntegral_mono_on (integrable_abs_fderiv_apply hV_cpt hw₀ z) hi_rhs
    V.isOpen.measurableSet fun x _ ↦ (fderiv ℝ w₀ x).le_opNorm z).trans_eq ?_
  exact integral_mul_const ‖z‖ _

/-- **Smooth interior lower bound along uniformly $C^1$-convergent sequences.** If $V \Subset W$
are open sets with $\overline{V}$ compact, $\varepsilon_k \to 0^+$, and $w_k, w_0 \in C^1(E)$
satisfy $w_k \in L^1(W)$ and $D w_k \to D w_0$ uniformly on $W$, then
$|D w_0|(V) \le \liminf_{k \to \infty} C_G(e_0) \mathcal{P}_{G, \varepsilon_k, W}(w_k)$
in $[-\infty, +\infty]$. -/
theorem liminf_smooth_nonlocalPerimeter_ge {G : E → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G
    z) (hG_int : Integrable G μ) (hG_one : ∫ z, G z ∂μ = 1) (hG_mom : Integrable (fun z ↦ G z *
    ‖z‖) μ) {e₀ : E} (he₀ : ‖e₀‖ = 1) {V W : Opens E} (hV_cpt : IsCompact (closure (V : Set E)))
    (hVW : closure (V : Set E) ⊆ (W : Set E)) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim :
    Tendsto ε atTop (𝓝 0)) {w : ℕ → E → ℝ} {w₀ : E → ℝ} (hw_c1 : ∀ k, ContDiff ℝ 1 (w k))
    (hw₀_c1 : ContDiff ℝ 1 w₀) (hw_int : ∀ k, IntegrableOn (w k) (W : Set E) μ) (hw_unif :
    TendstoUniformlyOn (fun k x ↦ fderiv ℝ (w k) x) (fderiv ℝ w₀) atTop (W : Set E)) :
    ((totalVariationOn μ V w₀).toReal : EReal) ≤ liminf (fun k ↦ ((nonlocalConstant μ G e₀ *
      nonlocalPerimeter μ G (ε k) (W : Set E) (w k) : ℝ) : EReal)) atTop := by
  classical
  have hC_pos := nonlocalConstant_pos hG_nn hG_int hG_one hG_mom he₀
  have hKc : IsCompact (closure (V : Set E)) := hV_cpt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hKc.exists_cthickening_subset_open W.isOpen hVW
  have hK_cpt : IsCompact (cthickening δ (closure (V : Set E))) := hKc.cthickening
  have hV_sub_W : (V : Set E) ⊆ W := subset_closure.trans hVW
  have huc : UniformContinuousOn (fderiv ℝ w₀) (cthickening δ (closure (V : Set E))) :=
    hK_cpt.uniformContinuousOn_of_continuous (hw₀_c1.continuous_fderiv one_ne_zero).continuousOn
  have hw₀_norm_int : IntegrableOn (fun x ↦ ‖fderiv ℝ w₀ x‖) (V : Set E) μ :=
    ((hw₀_c1.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact
      hV_cpt).mono_set subset_closure
  have hV_meas : MeasurableSet (V : Set E) := V.isOpen.measurableSet
  have hV_fin : μ (V : Set E) < ⊤ := (measure_mono subset_closure).trans_lt hV_cpt.measure_lt_top
  have htv_eq : (totalVariationOn μ V w₀).toReal = ∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ := by
    have hloc : LocallyLipschitzOn (V : Set E) w₀ := hw₀_c1.locallyLipschitz.locallyLipschitzOn
    rw [hloc.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    have hm : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ w₀ x‖) (μ.restrict (V : Set E)) :=
      (hw₀_c1.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable.restrict
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hm]
    congr 1; exact setLIntegral_congr_fun hV_meas fun x _ ↦ (ofReal_norm _).symm
  have hcont_abs_fderiv : Continuous (fun z : E ↦ ∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) := by
    refine continuous_iff_continuousAt.2 fun z₀ ↦
      continuousAt_of_dominated (bound := fun x ↦ ‖fderiv ℝ w₀ x‖ * (‖z₀‖ + 1)) ?_ ?_ ?_ ?_
    · exact .of_forall fun z ↦ (((hw₀_c1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).abs).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds z₀ zero_lt_one] with z hz
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_abs]
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hlt : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.1 hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by simp
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := add_comm _ _
      exact ((fderiv ℝ w₀ x).le_opNorm z).trans (mul_le_mul_of_nonneg_left hzn (norm_nonneg _))
    · exact ((hw₀_c1.continuous_fderiv one_ne_zero).norm.mul
        continuous_const).continuousOn.integrableOn_compact hV_cpt |>.mono_set subset_closure
    · exact .of_forall fun x ↦
        ((continuous_abs.comp ((fderiv ℝ w₀ x).continuous))).continuousAt
  have hbd_R : ∀ (R : ℝ), 0 < R →
      (((nonlocalConstant μ G e₀ / 2) * ∫ z in closedBall (0 : E) R,
        G z * (∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) ∂μ : ℝ) : EReal) ≤
      liminf (fun k ↦ ((nonlocalConstant μ G e₀ *
        nonlocalPerimeter μ G (ε k) (W : Set E) (w k) : ℝ) : EReal)) atTop := by
    intro R hR
    have hbd_η : ∀ η : ℝ, 0 < η →
        (((nonlocalConstant μ G e₀ / 2) * ∫ z in closedBall (0 : E) R,
          G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖)
            ∂μ : ℝ) : EReal) ≤
        liminf (fun k ↦ ((nonlocalConstant μ G e₀ *
          nonlocalPerimeter μ G (ε k) (W : Set E) (w k) : ℝ) : EReal)) atTop := by
      intro η hη
      obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
      have hk_unif : ∀ᶠ k in atTop, ∀ x ∈ (W : Set E), ‖fderiv ℝ (w k) x - fderiv ℝ w₀ x‖ < η / 2 :=
        by simpa [Metric.tendstoUniformlyOn_iff, dist_eq_norm, norm_sub_rev] using
          Metric.tendstoUniformlyOn_iff.1 hw_unif (η / 2) (half_pos hη)
      have hk_eps : ∀ᶠ k in atTop, ε k * R < min δ r := by
        have ht : Tendsto (fun k ↦ ε k * R) atTop (𝓝 0) := by simpa using hε_lim.mul_const R
        exact ht.eventually (gt_mem_nhds (lt_min hδ_pos hr_pos))
      have hk_ev : ∀ᶠ k in atTop, (nonlocalConstant μ G e₀ / 2) * ∫ z in closedBall (0 : E) R,
          G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖) ∂μ ≤
          nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (W : Set E) (w k) := by
        filter_upwards [hk_unif, hk_eps] with k hku hke
        have hstep_mem : ∀ x ∈ (V : Set E), ∀ z ∈ closedBall (0 : E) R, ∀ t ∈ Icc (0 : ℝ) 1,
            x + t • (ε k • z) ∈ cthickening δ (closure (V : Set E)) := by
          intro x hx z hz t ⟨ht0, ht1⟩
          refine closedBall_subset_cthickening (subset_closure hx) δ ?_
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
            Real.norm_of_nonneg ht0, Real.norm_of_nonneg (hε_pos k).le]
          have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
          have h1 : ε k * ‖z‖ ≤ ε k * R := mul_le_mul_of_nonneg_left hzR (hε_pos k).le
          exact ((mul_le_of_le_one_left (mul_nonneg (hε_pos k).le (norm_nonneg z)) ht1).trans
            h1).trans (hke.trans_le (min_le_left _ _)).le
        have hdiff_ge : ∀ x ∈ (V : Set E), ∀ z ∈ closedBall (0 : E) R,
            |fderiv ℝ w₀ x z| - η * ‖z‖ ≤ (ε k)⁻¹ * |w k (x + ε k • z) - w k x| := by
          intro x hx z hz
          have hmv : ‖w k (x + ε k • z) - w k x - fderiv ℝ w₀ x (ε k • z)‖ ≤
              η * ‖ε k • z‖ := by
            have hconv : Convex ℝ (segment ℝ x (x + ε k • z)) := convex_segment _ _
            have hder : ∀ y ∈ segment ℝ x (x + ε k • z), DifferentiableAt ℝ (w k) y := fun y _ ↦
              (hw_c1 k).differentiable one_ne_zero y
            have hbd_y : ∀ y ∈ segment ℝ x (x + ε k • z),
                ‖fderiv ℝ (w k) y - fderiv ℝ w₀ x‖ ≤ η := by
              rintro y ⟨a, b, ha, hb, hab, rfl⟩
              have hy_eq : a • x + b • (x + ε k • z) = x + b • (ε k • z) := by
                rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
              rw [hy_eq]
              have hy_K := hstep_mem x hx z hz b ⟨hb, by linarith⟩
              have hx_K := self_subset_cthickening (δ := δ) (closure (V : Set E))
                (subset_closure hx)
              have h1 := hku _ (hδ_sub hy_K)
              have hdist : dist (x + b • (ε k • z)) x < r := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
                  Real.norm_of_nonneg hb, Real.norm_of_nonneg (hε_pos k).le]
                have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
                calc b * (ε k * ‖z‖) ≤ 1 * (ε k * R) :=
                      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hzR (hε_pos k).le)
                        (mul_nonneg (hε_pos k).le (norm_nonneg z)) zero_le_one
                  _ < r := by simpa using hke.trans_le (min_le_right _ _)
              have h2 := hr_uc _ hy_K _ hx_K hdist; rw [dist_eq_norm] at h2
              calc ‖fderiv ℝ (w k) (x + b • (ε k • z)) - fderiv ℝ w₀ x‖
                  ≤ ‖fderiv ℝ (w k) (x + b • (ε k • z)) - fderiv ℝ w₀ (x + b • (ε k • z))‖ +
                      ‖fderiv ℝ w₀ (x + b • (ε k • z)) - fderiv ℝ w₀ x‖ :=
                    norm_sub_le_norm_sub_add_norm_sub _ _ _
                _ ≤ η / 2 + η / 2 := add_le_add h1.le h2.le
                _ = η := add_halves η
            simpa only [add_sub_cancel_left] using hconv.norm_image_sub_le_of_norm_fderiv_le' hder
              hbd_y (left_mem_segment _ _ _) (right_mem_segment _ _ _)
          rw [norm_smul, Real.norm_of_nonneg (hε_pos k).le] at hmv
          have hrev : ‖fderiv ℝ w₀ x (ε k • z)‖ - ‖w k (x + ε k • z) - w k x‖ ≤
              η * (ε k * ‖z‖) := by
            calc ‖fderiv ℝ w₀ x (ε k • z)‖ - ‖w k (x + ε k • z) - w k x‖
                ≤ ‖fderiv ℝ w₀ x (ε k • z) - (w k (x + ε k • z) - w k x)‖ :=
                  norm_sub_norm_le _ _
              _ = ‖w k (x + ε k • z) - w k x - fderiv ℝ w₀ x (ε k • z)‖ := norm_sub_rev _ _
              _ ≤ η * (ε k * ‖z‖) := hmv
          rw [Real.norm_eq_abs, Real.norm_eq_abs, map_smul, smul_eq_mul, abs_mul,
            abs_of_pos (hε_pos k)] at hrev
          have hmul : ε k * |fderiv ℝ w₀ x z| - ε k * (η * ‖z‖) ≤ |w k (x + ε k • z) - w k x| := by
            linarith
          have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 (hε_pos k).le)
          simpa [mul_sub, inv_mul_cancel_left₀ (hε_pos k).ne'] using hdiv
        have hw_k_on_Wz : ∀ z ∈ closedBall (0 : E) R,
            IntegrableOn (fun x ↦ (ε k)⁻¹ * |w k (x + ε k • z) - w k x|)
              ((W : Set E) ∩ (· + ε k • z) ⁻¹' (W : Set E)) μ := by
          intro z _
          let wk₀ := (W : Set E).indicator (w k)
          have hwk₀ : Integrable wk₀ μ := (integrable_indicator_iff W.isOpen.measurableSet).2
            (hw_int k)
          refine (((hwk₀.comp_add_right (ε k • z)).sub hwk₀).norm.const_mul
            (ε k)⁻¹).integrableOn.congr_fun (fun x hx ↦ ?_)
            (W.isOpen.measurableSet.inter (W.isOpen.measurableSet.preimage
              (measurable_add_const _)))
          have hx1 : x ∈ (W : Set E) := hx.1; have hx2 : x + ε k • z ∈ (W : Set E) := hx.2
          dsimp only [wk₀, Pi.sub_apply]
          rw [Real.norm_eq_abs, indicator_of_mem hx2, indicator_of_mem hx1]
        have hF_k := integrable_nonlocalPerimeter_shift hG_nn hG_int (hε_pos k)
          W.isOpen.measurableSet (hw_int k)
        have hinner_bd : ∀ z ∈ closedBall (0 : E) R,
            (∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖ ≤
              ∫ x in (W : Set E) ∩ (· + ε k • z) ⁻¹' (W : Set E),
                (ε k)⁻¹ * |w k (x + ε k • z) - w k x| ∂μ := by
          intro z hz
          have hV_sub_Wz : (V : Set E) ⊆ (W : Set E) ∩ (· + ε k • z) ⁻¹' (W : Set E) := fun x hx ↦
            ⟨hV_sub_W hx, by simpa using hδ_sub (hstep_mem x hx z hz 1 ⟨zero_le_one, le_rfl⟩)⟩
          have hi_diff_V : IntegrableOn (fun x ↦ |fderiv ℝ w₀ x z| - η * ‖z‖) (V : Set E) μ :=
            (integrable_abs_fderiv_apply hV_cpt hw₀_c1 z).sub
              (integrableOn_const (hs := hV_fin.ne))
          have hi_W_on_V : IntegrableOn (fun x ↦ (ε k)⁻¹ * |w k (x + ε k • z) - w k x|)
              (V : Set E) μ := (hw_k_on_Wz z hz).mono_set hV_sub_Wz
          have hsub_eval : ∫ x in (V : Set E), (|fderiv ℝ w₀ x z| - η * ‖z‖) ∂μ =
              (∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖ := by
            rw [integral_sub (integrable_abs_fderiv_apply hV_cpt hw₀_c1 z)
              (integrableOn_const (hs := hV_fin.ne)), setIntegral_const, smul_eq_mul]; ring
          calc (∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖
              = ∫ x in (V : Set E), (|fderiv ℝ w₀ x z| - η * ‖z‖) ∂μ := hsub_eval.symm
            _ ≤ ∫ x in (V : Set E), (ε k)⁻¹ * |w k (x + ε k • z) - w k x| ∂μ :=
                setIntegral_mono_on hi_diff_V hi_W_on_V hV_meas fun x hx ↦ hdiff_ge x hx z hz
            _ ≤ ∫ x in (W : Set E) ∩ (· + ε k • z) ⁻¹' (W : Set E),
                  (ε k)⁻¹ * |w k (x + ε k • z) - w k x| ∂μ :=
                setIntegral_mono_set (hw_k_on_Wz z hz) (.of_forall fun x ↦
                  mul_nonneg (inv_nonneg.2 (hε_pos k).le) (abs_nonneg _)) hV_sub_Wz.eventuallySubset
        have hi_left : IntegrableOn (fun z : E ↦ G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ)
            - η * μ.real (V : Set E) * ‖z‖)) (closedBall (0 : E) R) μ := by
          have hmaj : IntegrableOn (fun z : E ↦
              ((∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ) + η * μ.real (V : Set E)) * (G z * ‖z‖))
              (closedBall (0 : E) R) μ := (hG_mom.const_mul _).integrableOn
          have hmeas : AEStronglyMeasurable (fun z : E ↦ G z *
              ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖))
              (μ.restrict (closedBall (0 : E) R)) :=
            hG_int.aestronglyMeasurable.restrict.mul
              ((hcont_abs_fderiv.sub (continuous_const.mul
                continuous_norm)).aestronglyMeasurable.restrict)
          refine hmaj.mono' hmeas (.of_forall fun z ↦ ?_)
          have h1 : |∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ| ≤
              (∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ) * ‖z‖ := by
            rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
            exact setIntegral_abs_fderiv_le_norm hV_cpt hw₀_c1 z
          have h2 : |η * μ.real (V : Set E) * ‖z‖| = η * μ.real (V : Set E) * ‖z‖ :=
            abs_of_nonneg (by positivity)
          calc ‖G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) -
                η * μ.real (V : Set E) * ‖z‖)‖
              = G z * |(∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) -
                  η * μ.real (V : Set E) * ‖z‖| := by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn z)]
            _ ≤ G z * ((∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ) * ‖z‖ +
                  η * μ.real (V : Set E) * ‖z‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (hG_nn z)
                exact (abs_sub _ _).trans (add_le_add h1 h2.le)
            _ = ((∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ) + η * μ.real (V : Set E)) *
                  (G z * ‖z‖) := by ring
        have hmono_R : ∫ z in closedBall (0 : E) R, G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z|
            ∂μ) - η * μ.real (V : Set E) * ‖z‖) ∂μ ≤ ∫ z in closedBall (0 : E) R, G (-z) * ∫ x in
            (W : Set E) ∩ (· + ε k • z) ⁻¹' (W : Set E), (ε k)⁻¹ * |w k (x + ε k • z) - w k x| ∂μ
            ∂μ := by
          refine setIntegral_mono_on hi_left hF_k.integrableOn measurableSet_closedBall
            fun z hz ↦ ?_
          rw [hG.neg z]; exact mul_le_mul_of_nonneg_left (hinner_bd z hz) (hG_nn z)
        have hmono_all : ∫ z in closedBall (0 : E) R, G (-z) * ∫ x in (W : Set E) ∩ (· + ε k • z)
            ⁻¹' (W : Set E), (ε k)⁻¹ * |w k (x + ε k • z) - w k x| ∂μ ∂μ ≤ ∫ z : E, G (-z) * ∫ x
            in (W : Set E) ∩ (· + ε k • z) ⁻¹' (W : Set E), (ε k)⁻¹ * |w k (x + ε k • z) - w k x|
            ∂μ ∂μ :=
          setIntegral_le_integral hF_k (.of_forall fun z ↦ mul_nonneg (hG_nn (-z))
            (integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.2 (hε_pos k).le) (abs_nonneg _)))
        rw [nonlocalPerimeter_eq_integral_shift hG_nn hG_int (hε_pos k) W.isOpen.measurableSet
          (hw_int k)]
        calc (nonlocalConstant μ G e₀ / 2) * ∫ z in closedBall (0 : E) R, G z * ((∫ x in (V : Set
              E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖) ∂μ
            = nonlocalConstant μ G e₀ * ((1 / 2 : ℝ) * ∫ z in closedBall (0 : E) R, G z * ((∫ x in
                (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖) ∂μ) := by ring
          _ ≤ nonlocalConstant μ G e₀ * ((1 / 2 : ℝ) * ∫ z : E, G (-z) * ∫ x in (W : Set E) ∩ (·
                + ε k • z) ⁻¹' (W : Set E), (ε k)⁻¹ * |w k (x + ε k • z) - w k x| ∂μ ∂μ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono_R.trans hmono_all)
                (by norm_num)) hC_pos.le
      exact le_liminf_of_le (by isBoundedDefault)
        (hk_ev.mono fun _ hk ↦ EReal.coe_le_coe_iff.2 hk)
    have hi1 : IntegrableOn (fun z : E ↦ G z * ∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ)
        (closedBall (0 : E) R) μ := by
      have hmaj : IntegrableOn (fun z : E ↦ (∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ) * (G z *
          ‖z‖)) (closedBall (0 : E) R) μ := (hG_mom.const_mul _).integrableOn
      refine hmaj.mono' (hG_int.aestronglyMeasurable.restrict.mul
        hcont_abs_fderiv.aestronglyMeasurable.restrict) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn z),
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact (mul_le_mul_of_nonneg_left
        (setIntegral_abs_fderiv_le_norm (μ := μ) hV_cpt hw₀_c1 z) (hG_nn z)).trans_eq (by ring)
    have hi2 : IntegrableOn (fun z : E ↦ G z * (μ.real (V : Set E) * ‖z‖))
        (closedBall (0 : E) R) μ := by
      have : (fun z : E ↦ G z * (μ.real (V : Set E) * ‖z‖)) =
          fun z ↦ μ.real (V : Set E) * (G z * ‖z‖) := by ext z; ring
      rw [this]; exact (hG_mom.const_mul _).integrableOn
    have htend : Tendsto (fun η : ℝ ↦ (nonlocalConstant μ G e₀ / 2) * ∫ z in closedBall (0 : E) R,
        G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖) ∂μ)
        (𝓝[>] 0) (𝓝 ((nonlocalConstant μ G e₀ / 2) * ∫ z in closedBall (0 : E) R,
          G z * (∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) ∂μ)) := by
      have heq : ∀ η : ℝ, (nonlocalConstant μ G e₀ / 2) * ∫ z in closedBall (0 : E) R,
          G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η * μ.real (V : Set E) * ‖z‖) ∂μ =
          (nonlocalConstant μ G e₀ / 2) * ((∫ z in closedBall (0 : E) R, G z * ∫ x in (V : Set E),
            |fderiv ℝ w₀ x z| ∂μ ∂μ) - η * ∫ z in closedBall (0 : E) R,
              G z * (μ.real (V : Set E) * ‖z‖) ∂μ) := fun η ↦ by
        have heq_fn : (fun z : E ↦ G z * ((∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) - η *
            μ.real (V : Set E) * ‖z‖)) = fun z ↦ (G z * ∫ x in (V : Set E), |fderiv ℝ w₀ x z|
            ∂μ) - η * (G z * (μ.real (V : Set E) * ‖z‖)) := funext fun z ↦ by ring
        rw [heq_fn, integral_sub hi1 (hi2.const_mul η), integral_const_mul]
      simp_rw [heq]
      have hlim := (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
        (∫ z in closedBall (0 : E) R, G z * (μ.real (V : Set E) * ‖z‖) ∂μ)).const_sub
        (∫ z in closedBall (0 : E) R, G z * ∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ ∂μ)
      simpa using hlim.const_mul (nonlocalConstant μ G e₀ / 2)
    exact le_of_tendsto (EReal.tendsto_coe.2 htend)
      (eventually_nhdsWithin_iff.2 (.of_forall fun η hη ↦ hbd_η η (mem_Ioi.1 hη)))
  have hL : (totalVariationOn μ V w₀).toReal = (nonlocalConstant μ G e₀ / 2) * ∫ z : E,
      G z * (∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) ∂μ := by
    let F : E × E → ℝ := fun p ↦ G p.1 * |fderiv ℝ w₀ p.2 p.1|
    have hF_meas : AEStronglyMeasurable F (μ.prod (μ.restrict (V : Set E))) := by
      have hcont_f : Continuous (fun p : E × E ↦ |fderiv ℝ w₀ p.2 p.1|) :=
        (((hw₀_c1.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
          continuous_fst).abs
      exact (hG_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul hcont_f.aestronglyMeasurable
    have hF_int : Integrable F (μ.prod (μ.restrict (V : Set E))) := by
      have : Integrable (fun p : E × E ↦ (G p.1 * ‖p.1‖) * ‖fderiv ℝ w₀ p.2‖)
          (μ.prod (μ.restrict (V : Set E))) := hG_mom.mul_prod hw₀_norm_int
      refine this.mono' hF_meas (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn p.1), abs_abs]
      calc G p.1 * |fderiv ℝ w₀ p.2 p.1|
          ≤ G p.1 * (‖fderiv ℝ w₀ p.2‖ * ‖p.1‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ w₀ p.2).le_opNorm p.1) (hG_nn p.1)
        _ = (G p.1 * ‖p.1‖) * ‖fderiv ℝ w₀ p.2‖ := by ring
    have hF_left : (fun z : E ↦ G z * ∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) =
        fun z ↦ ∫ x, F (z, x) ∂(μ.restrict (V : Set E)) :=
      funext fun z ↦ (integral_const_mul (G z) _).symm
    have hF_right : ∀ x : E, ∫ z, F (z, x) ∂μ =
        nonlocalDirectionalIntegral μ G e₀ * ‖fderiv ℝ w₀ x‖ := fun x ↦ by
      let v : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w₀ x)
      have hv_norm : ‖v‖ = ‖fderiv ℝ w₀ x‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
      have hev : ∀ z : E, fderiv ℝ w₀ x z = ⟪z, v⟫ := fun z ↦ by
        rw [real_inner_comm]
        exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)
          (x := z) (y := fderiv ℝ w₀ x)).symm
      simp_rw [F, hev]
      rw [integral_mul_abs_inner_eq hG he₀ v, hv_norm]
    rw [htv_eq, hF_left, integral_integral_swap hF_int]
    simp_rw [hF_right, integral_const_mul, nonlocalConstant_def]
    field_simp [(nonlocalDirectionalIntegral_pos hG_nn hG_int hG_one hG_mom he₀).ne']
  have htend_R : Tendsto (fun R : ℝ ↦ (nonlocalConstant μ G e₀ / 2) *
      ∫ z in closedBall (0 : E) R, G z * (∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) ∂μ)
      atTop (𝓝 (totalVariationOn μ V w₀).toReal) := by
    rw [hL]
    have hF_int_all : Integrable (fun z : E ↦ G z * ∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ) μ :=
      by
      have hmaj : Integrable (fun z : E ↦ (∫ x in (V : Set E), ‖fderiv ℝ w₀ x‖ ∂μ) * (G z * ‖z‖))
          μ := hG_mom.const_mul _
      refine hmaj.mono' (hG_int.aestronglyMeasurable.mul hcont_abs_fderiv.aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn z),
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact (mul_le_mul_of_nonneg_left
        (setIntegral_abs_fderiv_le_norm (μ := μ) hV_cpt hw₀_c1 z) (hG_nn z)).trans_eq (by ring)
    let g_all : E → ℝ := fun z ↦ G z * ∫ x in (V : Set E), |fderiv ℝ w₀ x z| ∂μ
    have hdct : Tendsto (fun R : ℝ ↦ ∫ z, (closedBall (0 : E) R).indicator g_all z ∂μ) atTop
        (𝓝 (∫ z, g_all z ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ |g_all z|)
        (.of_forall fun R ↦ hF_int_all.aestronglyMeasurable.indicator measurableSet_closedBall)
        (.of_forall fun R ↦ .of_forall fun z ↦ ?_) hF_int_all.abs (.of_forall fun z ↦ ?_)
      · by_cases hz : z ∈ closedBall (0 : E) R
        · simp [hz]
        · simp [hz, abs_nonneg]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ‖z‖] with R hR
        rw [indicator_of_mem (by simpa [mem_closedBall_zero_iff] using hR)]
    have hdct' := (hdct.congr (fun R ↦ integral_indicator measurableSet_closedBall)).const_mul
      (nonlocalConstant μ G e₀ / 2)
    simpa only [g_all] using hdct'
  exact le_of_tendsto (EReal.tendsto_coe.2 htend_R)
    (eventually_gt_atTop (0 : ℝ) |>.mono hbd_R)

end SmoothLiminf

section GammaLiminf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **General $\Gamma$-$\liminf$ inequality on arbitrary open domains.** Let $\Omega \subseteq E$
be open, let $G$ be radial, nonnegative, integrable with $\int G = 1$ and finite first moment, and
let $\|e_0\| = 1$. If $\varepsilon_k \to 0^+$ and $u_k \to u_0$ in $L^1(\Omega)$, then
$|D u_0|(\Omega) \le \liminf_{k \to \infty} C_G(e_0) \mathcal{P}_{G, \varepsilon_k, \Omega}(u_k)$
in $[-\infty, +\infty]$. -/
theorem le_liminf_nonlocalPerimeter {G : E → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_int : Integrable G μ) (hG_one : ∫ z, G z ∂μ = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖)
    μ) {e₀ : E} (he₀ : ‖e₀‖ = 1) (Ω : Opens E) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim :
    Tendsto ε atTop (𝓝 0)) {u : ℕ → E → ℝ} {u₀ : E → ℝ} (hu_int : ∀ k, IntegrableOn (u k) (Ω : Set
    E) μ) (hu₀_int : IntegrableOn u₀ (Ω : Set E) μ) (hu_lim : Tendsto (fun k ↦ ∫ x in (Ω : Set E),
    |u k x - u₀ x| ∂μ) atTop (𝓝 0)) : (totalVariationOn μ Ω u₀).toEReal ≤ liminf (fun k ↦
    ((nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (Ω : Set E) (u k) : ℝ) : EReal))
    atTop := by
  classical
  have hC_pos := nonlocalConstant_pos hG_nn hG_int hG_one hG_mom he₀
  by_cases htop : liminf (fun k ↦
      ((nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (Ω : Set E) (u k) : ℝ) : EReal))
      atTop = ⊤
  · rw [htop]; exact le_top
  have hne_bot : liminf (fun k ↦
      ((nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (Ω : Set E) (u k) : ℝ) : EReal))
      atTop ≠ ⊥ := by
    intro hbot
    have h0 : (0 : EReal) ≤ liminf (fun k ↦
        ((nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (Ω : Set E) (u k) : ℝ) : EReal))
        atTop := le_liminf_of_le (by isBoundedDefault) (.of_forall fun k ↦ EReal.coe_nonneg.2
      (mul_nonneg hC_pos.le (nonlocalPerimeter_nonneg hG_nn (ε k) (Ω : Set E) (u k))))
    rw [hbot] at h0; exact absurd h0 (by decide)
  set L : EReal := liminf (fun k ↦
    ((nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (Ω : Set E) (u k) : ℝ) : EReal)) atTop
  set c : ℝ := L.toReal
  have hc_nn : 0 ≤ c := EReal.toReal_nonneg (le_liminf_of_le (by isBoundedDefault) (.of_forall
    fun k ↦ EReal.coe_nonneg.2 (mul_nonneg hC_pos.le
      (nonlocalPerimeter_nonneg hG_nn (ε k) (Ω : Set E) (u k)))))
  have hL_eq : (c : EReal) = L := EReal.coe_toReal htop hne_bot
  rw [← hL_eq]
  let idx := {V : Opens E // IsCompact (closure (V : Set E)) ∧ closure (V : Set E) ⊆ (Ω : Set E)}
  have hdir : Directed (· ≤ ·) (fun V : idx ↦ V.1) := fun ⟨V₁, hc₁, hs₁⟩ ⟨V₂, hc₂, hs₂⟩ ↦
    ⟨⟨V₁ ⊔ V₂, by rw [Opens.coe_sup, closure_union]; exact hc₁.union hc₂, by
      rw [Opens.coe_sup, closure_union]; exact union_subset hs₁ hs₂⟩, le_sup_left, le_sup_right⟩
  have hsup_eq : ⨆ V : idx, V.1 = Ω := by
    refine le_antisymm (iSup_le fun V ↦ subset_closure.trans V.2.2) fun x hxΩ ↦ ?_
    obtain ⟨V, hxV, hVΩ, hVcpt⟩ := Opens.exists_between_and_isCompact_closure isCompact_singleton
      (singleton_subset_iff.2 hxΩ)
    exact Opens.mem_iSup.2 ⟨⟨V, hVcpt, hVΩ⟩, hxV (mem_singleton x)⟩
  have hV_bd : ∀ V : idx, totalVariationOn μ V.1 u₀ ≤ ENNReal.ofReal c := by
    rintro ⟨V, hV_cpt, hV_sub⟩
    obtain ⟨W, hVW, hWΩ, hW_cpt⟩ := Opens.exists_between_and_isCompact_closure hV_cpt hV_sub
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hW_cpt.exists_cthickening_subset_open Ω.isOpen hWΩ
    let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hr₀_pos
    have hφ_lim : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking hr₀_pos
    let u₀_ext : E → ℝ := (Ω : Set E).indicator u₀
    have hu₀_ext : Integrable u₀_ext μ := (integrable_indicator_iff Ω.isOpen.measurableSet).2
      hu₀_int
    let u_ext : ℕ → E → ℝ := fun k ↦ (Ω : Set E).indicator (u k)
    have hu_ext : ∀ k, Integrable (u_ext k) μ := fun k ↦
      (integrable_indicator_iff Ω.isOpen.measurableSet).2 (hu_int k)
    have hL1_ext : Tendsto (fun k ↦ ∫ x, |u_ext k x - u₀_ext x| ∂μ) atTop (𝓝 0) := by
      have hcongr : ∀ k, ∫ x, |u_ext k x - u₀_ext x| ∂μ = ∫ x in (Ω : Set E), |u k x - u₀ x| ∂μ :=
        fun k ↦ by
        rw [← integral_indicator Ω.isOpen.measurableSet]
        exact integral_congr_ae (.of_forall fun x ↦ by
          by_cases hx : x ∈ (Ω : Set E) <;> simp [u_ext, u₀_ext, hx])
      simp_rw [hcongr]; exact hu_lim
    have hball_W : ∀ n : ℕ, ∀ x ∈ (W : Set E), closedBall x (φ n).rOut ⊆ (Ω : Set E) := by
      intro n x hxW y hy
      refine hr₀_sub (closedBall_subset_cthickening (subset_closure hxW) r₀ ?_)
      have hrn : (φ n).rOut ≤ r₀ := by
        rw [ContDiffBump.rOut_shrinking]
        exact div_le_self hr₀_pos.le (by exact_mod_cast Nat.le_add_left 1 n)
      exact closedBall_subset_closedBall hrn hy
    have hmol_le : ∀ n : ℕ, totalVariationOn μ V ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u₀_ext) ≤
        ENNReal.ofReal c := by
      intro n
      let ρ := (φ n).normed μ
      let w : ℕ → E → ℝ := fun k ↦ ρ ⋆[lsmul ℝ ℝ, μ] (u_ext k)
      let w₀ : E → ℝ := ρ ⋆[lsmul ℝ ℝ, μ] u₀_ext
      have hρ_c : ContDiff ℝ 1 ρ := ((φ n).contDiff_normed (n := 1)).of_le le_rfl
      have hρ_supp : HasCompactSupport ρ := (φ n).hasCompactSupport_normed
      have hwc : ∀ k, ContDiff ℝ 1 (w k) := fun k ↦
        hρ_supp.contDiff_convolution_left (lsmul ℝ ℝ) hρ_c (hu_ext k).locallyIntegrable
      have hw₀c : ContDiff ℝ 1 w₀ :=
        hρ_supp.contDiff_convolution_left (lsmul ℝ ℝ) hρ_c hu₀_ext.locallyIntegrable
      have hw_int : ∀ k, IntegrableOn (w k) (W : Set E) μ := fun k ↦
        ((φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) (hu_ext k)).integrableOn
      have hDf_unif : TendstoUniformlyOn (fun k x ↦ fderiv ℝ (w k) x) (fderiv ℝ w₀) atTop
          (W : Set E) := by
        have hK_supp : IsCompact (tsupport (fderiv ℝ ρ)) := (hρ_supp.fderiv ℝ).isCompact
        have hM_d : BddAbove ((fun y ↦ ‖fderiv ℝ ρ y‖) '' tsupport (fderiv ℝ ρ)) :=
          (hK_supp.image_of_continuousOn
            ((hρ_c.continuous_fderiv one_ne_zero).norm.continuousOn)).bddAbove
        have hM_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖fderiv ℝ ρ y‖ ≤ M := by
          by_cases hne : (tsupport (fderiv ℝ ρ)).Nonempty
          · refine ⟨sSup ((fun y ↦ ‖fderiv ℝ ρ y‖) '' tsupport (fderiv ℝ ρ)), ?_, fun y ↦ ?_⟩
            · obtain ⟨y₀, hy₀⟩ := hne
              exact (norm_nonneg _).trans (le_csSup hM_d ⟨y₀, hy₀, rfl⟩)
            · by_cases hy : y ∈ tsupport (fderiv ℝ ρ)
              · exact le_csSup hM_d ⟨y, hy, rfl⟩
              · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
                obtain ⟨y₀, hy₀⟩ := hne
                exact (norm_nonneg _).trans (le_csSup hM_d ⟨y₀, hy₀, rfl⟩)
          · rw [not_nonempty_iff_eq_empty] at hne
            refine ⟨0, le_rfl, fun y ↦ ?_⟩
            have hy : y ∉ tsupport (fderiv ℝ ρ) := by simp [hne]
            rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
        obtain ⟨M, hM_nn, hM_bd⟩ := hM_bound
        rw [Metric.tendstoUniformlyOn_iff]
        intro η hη
        have hk_small : ∀ᶠ k in atTop, (1 + M) * ∫ x, |u_ext k x - u₀_ext x| ∂μ < η := by
          have ht : Tendsto (fun k ↦ (1 + M) * ∫ x, |u_ext k x - u₀_ext x| ∂μ) atTop (𝓝 0) := by
            simpa using hL1_ext.const_mul (1 + M)
          exact ht.eventually (gt_mem_nhds hη)
        filter_upwards [hk_small] with k hk x _
        let L' := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E
        have hderiv_k : fderiv ℝ (w k) x = (fderiv ℝ ρ ⋆[L', μ] u_ext k) x :=
          (hρ_supp.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ_c (hu_ext k).locallyIntegrable
            x).fderiv
        have hderiv_0 : fderiv ℝ w₀ x = (fderiv ℝ ρ ⋆[L', μ] u₀_ext) x :=
          (hρ_supp.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ_c hu₀_ext.locallyIntegrable
            x).fderiv
        have hk_conv : ConvolutionExistsAt (fderiv ℝ ρ) (u_ext k) x L' μ :=
          (hρ_supp.fderiv ℝ).convolutionExists_left L' (hρ_c.continuous_fderiv one_ne_zero)
            (hu_ext k).locallyIntegrable x
        have h0_conv : ConvolutionExistsAt (fderiv ℝ ρ) u₀_ext x L' μ :=
          (hρ_supp.fderiv ℝ).convolutionExists_left L' (hρ_c.continuous_fderiv one_ne_zero)
            hu₀_ext.locallyIntegrable x
        rw [dist_comm, dist_eq_norm, hderiv_k, hderiv_0, convolution_def, convolution_def,
          ← integral_sub hk_conv.integrable h0_conv.integrable]
        have hsub_eq : (fun t ↦ L' (fderiv ℝ ρ t) (u_ext k (x - t)) -
            L' (fderiv ℝ ρ t) (u₀_ext (x - t))) =
            fun t ↦ L' (fderiv ℝ ρ t) (u_ext k (x - t) - u₀_ext (x - t)) := funext fun t ↦ by
          rw [map_sub]
        rw [hsub_eq]
        have hmaj_int : Integrable (fun t ↦ M * |u_ext k (x - t) - u₀_ext (x - t)|) μ :=
          (((hu_ext k).sub hu₀_ext).norm.comp_sub_left x).const_mul M |>.congr
            (.of_forall fun t ↦ by simp [Real.norm_eq_abs])
        have hnorm_le : ‖∫ t, L' (fderiv ℝ ρ t) (u_ext k (x - t) - u₀_ext (x - t)) ∂μ‖ ≤
            ∫ t, M * |u_ext k (x - t) - u₀_ext (x - t)| ∂μ := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono
            (hk_conv.integrable.sub h0_conv.integrable |>.congr (.of_forall fun t ↦ by
              simp only [Pi.sub_apply, map_sub])).norm hmaj_int fun t ↦ ?_)
          have hL'_bd : ‖L' (fderiv ℝ ρ t) (u_ext k (x - t) - u₀_ext (x - t))‖ ≤
              ‖fderiv ℝ ρ t‖ * ‖u_ext k (x - t) - u₀_ext (x - t)‖ := by
            refine ((L' (fderiv ℝ ρ t)).le_opNorm _).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact ((L'.le_opNorm (fderiv ℝ ρ t)).trans (mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.norm_precompL_le E
                (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).trans opNorm_lsmul_le)
              (norm_nonneg _))).trans_eq (one_mul _)
          exact hL'_bd.trans (mul_le_mul_of_nonneg_right (hM_bd t) (norm_nonneg _) |>.trans_eq
            (by rw [Real.norm_eq_abs]))
        have heval_maj : ∫ t, M * |u_ext k (x - t) - u₀_ext (x - t)| ∂μ =
            M * ∫ y, |u_ext k y - u₀_ext y| ∂μ := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ |u_ext k y - u₀_ext y|) μ x]
        refine hnorm_le.trans_lt (heval_maj ▸ ?_)
        have hnn : 0 ≤ ∫ y, |u_ext k y - u₀_ext y| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
        linarith [mul_le_mul_of_nonneg_right (show M ≤ 1 + M by linarith) hnn]
      have hsmooth := liminf_smooth_nonlocalPerimeter_ge hG hG_nn hG_int hG_one hG_mom he₀ hV_cpt
        hVW hε_pos hε_lim hwc hw₀c hw_int hDf_unif
      have hcon_le : ∀ k, nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (W : Set E) (w k)
          ≤ nonlocalConstant μ G e₀ * nonlocalPerimeter μ G (ε k) (Ω : Set E) (u k) := fun k ↦ by
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        have heq_W : EqOn (w k) (ρ ⋆[lsmul ℝ ℝ, μ] u k) (W : Set E) := fun x hxW ↦ by
          dsimp only [w, convolution_def, lsmul_apply, smul_eq_mul]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ closedBall (0 : E) (φ n).rOut
          · have hxt : x - t ∈ (Ω : Set E) := hball_W n x hxW (by
              simpa [mem_closedBall, dist_eq_norm, norm_neg] using ht)
            simp [u_ext, indicator_of_mem hxt]
          · have ht' : t ∉ tsupport ρ := by rwa [(φ n).tsupport_normed_eq]
            simp [image_eq_zero_of_notMem_tsupport ht']
        have hW_eq := nonlocalPerimeter_congr_ae (μ := μ) (G := G) (ε := ε k) (Ω := (W : Set E))
          (ae_restrict_of_forall_mem W.isOpen.measurableSet heq_W)
        rw [hW_eq]
        exact ContDiffBump.nonlocalPerimeter_normed_convolution_le (φ n) hG_nn hG_int (hε_pos k)
          W.isOpen.measurableSet Ω.isOpen.measurableSet (hball_W n) (hu_int k)
      have hliminf_ereal : ((totalVariationOn μ V w₀).toReal : EReal) ≤ c := by
        calc ((totalVariationOn μ V w₀).toReal : EReal)
            ≤ liminf (fun k ↦ ((nonlocalConstant μ G e₀ *
                nonlocalPerimeter μ G (ε k) (W : Set E) (w k) : ℝ) : EReal)) atTop := hsmooth
          _ ≤ liminf (fun k ↦ ((nonlocalConstant μ G e₀ *
                nonlocalPerimeter μ G (ε k) (Ω : Set E) (u k) : ℝ) : EReal)) atTop :=
              liminf_le_liminf (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.2 (hcon_le k))
          _ = (c : EReal) := hL_eq.symm
      rw [EReal.coe_le_coe_iff] at hliminf_ereal
      have htv_w₀_lt : totalVariationOn μ V w₀ < ⊤ := by
        have hw₀_loc : LocallyLipschitzOn (V : Set E) w₀ := hw₀c.locallyLipschitz.locallyLipschitzOn
        rw [hw₀_loc.totalVariationOn_eq_setLIntegral_enorm_fderiv]
        have hi_norm : IntegrableOn (fun x ↦ ‖fderiv ℝ w₀ x‖) (V : Set E) μ :=
          ((hw₀c.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact
            hV_cpt).mono_set subset_closure
        have hi_eq : (∫⁻ x in (V : Set E), ‖fderiv ℝ w₀ x‖ₑ ∂μ) =
            ∫⁻ x in (V : Set E), ENNReal.ofReal ‖fderiv ℝ w₀ x‖ ∂μ :=
          setLIntegral_congr_fun V.isOpen.measurableSet fun x _ ↦ (ofReal_norm _).symm
        rw [hi_eq]; exact hi_norm.setLIntegral_lt_top
      rw [← ENNReal.ofReal_toReal htv_w₀_lt.ne]
      exact ENNReal.ofReal_le_ofReal hliminf_ereal
    have hlsc : totalVariationOn μ V u₀ ≤ liminf (fun n ↦ totalVariationOn μ V
        ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u₀_ext)) atTop := by
      refine totalVariationOn_le_liminf (.of_forall fun n ↦
        ((φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ)
          hu₀_ext).locallyIntegrable.locallyIntegrableOn _)
        (hu₀_int.locallyIntegrableOn.mono_set (subset_closure.trans hV_sub)) fun K hK hKV ↦ ?_
      have hK_eq : ∀ n : ℕ, ∫⁻ x in K, ‖((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u₀_ext) x - u₀ x‖ₑ ∂μ =
          ∫⁻ x in K, ‖((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u₀_ext) x - u₀_ext x‖ₑ ∂μ := fun n ↦
        setLIntegral_congr_fun hK.measurableSet fun x hxK ↦ by
          simp [u₀_ext, indicator_of_mem ((hKV.trans subset_closure |>.trans hV_sub) hxK)]
      simp_rw [hK_eq]
      exact tendsto_setLIntegral_enorm_normed_convolution_sub hφ_lim hu₀_ext.locallyIntegrable hK
    exact hlsc.trans (liminf_le_of_frequently_le' (Frequently.of_forall hmol_le))
  rw [← hsup_eq, totalVariationOn_iSup hdir]
  refine (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iSup_le fun V ↦ hV_bd V)).trans_eq ?_
  rw [EReal.coe_ennreal_ofReal, max_eq_left hc_nn]

end GammaLiminf

section GammaConvergence

/-- **Pointwise convergence of scaled nonlocal perimeters on bounded Lipschitz domains.** -/
theorem tendsto_nonlocalPerimeter_of_isBoundedLipschitzDomain {d : ℕ} {Ω : Opens (EuclideanSpace ℝ
    (Fin d))} (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {G :
    EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z) (hG_int :
    Integrable G volume) (hG_one : ∫ z, G z ∂volume = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖)
    volume) {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IntegrableOn u Ω volume) (hfin : totalVariationOn volume Ω u < ⊤) : Tendsto (fun ε ↦
    nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u) (𝓝[>] (0 : ℝ)) (𝓝
    (totalVariationOn volume Ω u).toReal) := by
  have hC_pos := nonlocalConstant_pos hG_nn hG_int hG_one hG_mom he₀
  have hlimsup : limsup (fun ε ↦ nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u)
      (𝓝[>] (0 : ℝ)) ≤ (totalVariationOn volume Ω u).toReal :=
    limsup_nonlocalPerimeter_le_of_isBoundedLipschitzDomain hΩ hG hG_nn hG_int hG_one hG_mom he₀ hu
      hfin
  have h_bdd_above : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ε ↦ nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u) :=
    isBoundedUnder_of_eventually_le (eventually_nonlocalPerimeter_le_add_of_isBoundedLipschitzDomain
      hΩ hG hG_nn hG_int hG_one hG_mom he₀ hu hfin zero_lt_one)
  have h_bdd_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun ε ↦ nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun ε ↦
      mul_nonneg hC_pos.le (nonlocalPerimeter_nonneg hG_nn ε Ω u))
  have hliminf : (totalVariationOn volume Ω u).toReal ≤ liminf (fun ε ↦ nonlocalConstant volume G e₀
      * nonlocalPerimeter volume G ε Ω u) (𝓝[>] (0 : ℝ)) := by
    by_contra hlt; push Not at hlt
    set f : ℝ → ℝ := fun ε ↦ nonlocalConstant volume G e₀ * nonlocalPerimeter volume G ε Ω u
    set L0 : ℝ := liminf f (𝓝[>] (0 : ℝ))
    set r : ℝ := (L0 + (totalVariationOn volume Ω u).toReal) / 2
    have hLr : L0 < r := by dsimp [r]; linarith
    have hrT : r < (totalVariationOn volume Ω u).toReal := by dsimp [r]; linarith
    have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), f ε < r :=
      frequently_lt_of_liminf_lt h_bdd_above.isCoboundedUnder_flip hLr
    have hmem : ∀ k : ℕ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) (((k : ℝ) + 1)⁻¹) ∧ f ε < r := fun k ↦ by
      have hs : Ioo (0 : ℝ) (((k : ℝ) + 1)⁻¹) ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.2 ⟨ball (0 : ℝ) (((k : ℝ) + 1)⁻¹), isOpen_ball,
          mem_ball_self (by positivity),
          fun x hx ↦ ⟨hx.2, (abs_lt.1 (by simpa [Real.dist_eq] using hx.1)).2⟩⟩
      exact Filter.frequently_iff.1 hfreq hs
    choose ε hε_mem hε_lt using hmem
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ (hε_mem k).1
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (fun k ↦ (hε_mem k).1.le) (fun k ↦ (hε_mem k).2.le)
    have h_lsc := le_liminf_nonlocalPerimeter hG hG_nn hG_int hG_one hG_mom he₀ Ω hε_pos hε_lim
      (fun _ ↦ hu) hu (by simp)
    have h_ub : liminf (fun k ↦ ((f (ε k) : ℝ) : EReal)) atTop ≤ (r : EReal) :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦
        EReal.coe_le_coe_iff.2 (hε_lt k).le)
    have h_tot := h_lsc.trans h_ub
    have htv_eq : ((totalVariationOn volume Ω u).toReal : EReal) =
        (totalVariationOn volume Ω u : EReal) := by
      simpa using EReal.coe_toReal
        (x := (totalVariationOn volume Ω u : EReal)) (by simpa using hfin.ne)
        (ne_of_gt (lt_of_lt_of_le (by decide : (⊥ : EReal) < 0) (EReal.coe_ennreal_nonneg _)))
    rw [← htv_eq, EReal.coe_le_coe_iff] at h_tot
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup h_bdd_above h_bdd_below

private lemma limsup_nonlocalPerimeter_const_le {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_int : Integrable G volume) (hG_one : ∫ z, G z ∂volume = 1)
    (hG_mom : Integrable (fun z ↦ G z * ‖z‖) volume)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    limsup (fun k ↦ ((nonlocalConstant volume G e₀ *
        nonlocalPerimeter volume G (ε k) (Ω : Set _) (u : _ → ℝ) : ℝ) : EReal)) atTop ≤
      (totalVariationOn volume Ω (u : _ → ℝ)).toEReal := by
  by_cases hfin : totalVariationOn volume Ω (u : _ → ℝ) < ⊤
  · have hpt := (tendsto_nonlocalPerimeter_of_isBoundedLipschitzDomain hΩ hG hG_nn hG_int hG_one
      hG_mom he₀ (L1.integrable_coeFn u) hfin).comp
      (tendsto_nhdsWithin_iff.2 ⟨hε_lim, Filter.Eventually.of_forall hε_pos⟩)
    have hE : Tendsto (fun k ↦ ((nonlocalConstant volume G e₀ * nonlocalPerimeter volume G (ε k)
        (Ω : Set _) (u : _ → ℝ) : ℝ) : EReal)) atTop
        (𝓝 ((totalVariationOn volume Ω (u : _ → ℝ)).toReal : EReal)) :=
      EReal.tendsto_coe.2 hpt
    have htv_eq : ((totalVariationOn volume Ω (u : _ → ℝ)).toReal : EReal) =
        (totalVariationOn volume Ω (u : _ → ℝ) : EReal) := by
      simpa using EReal.coe_toReal
        (x := (totalVariationOn volume Ω (u : _ → ℝ) : EReal)) (by simpa using hfin.ne)
        (ne_of_gt (lt_of_lt_of_le (by decide : (⊥ : EReal) < 0) (EReal.coe_ennreal_nonneg _)))
    rw [htv_eq] at hE
    exact hE.limsup_eq.le
  · have htop : (totalVariationOn volume Ω (u : _ → ℝ)).toEReal = ⊤ := by
      rw [not_lt, top_le_iff] at hfin; simp [hfin]
    rw [htop]; exact le_top

/-- **Sequential $L^1(\Omega)$ $\Gamma$-convergence on bounded Lipschitz domains.** -/
theorem tendstoGamma_nonlocalPerimeter_of_isBoundedLipschitzDomain {d : ℕ} {Ω : Opens
    (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z) (hG_int :
    Integrable G volume) (hG_one : ∫ z, G z ∂volume = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖)
    volume) {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0)) : TendstoGamma (fun k (u : Lp ℝ 1 (volume.restrict (Ω : Set
    (EuclideanSpace ℝ (Fin d))))) ↦ ((nonlocalConstant volume G e₀ * nonlocalPerimeter volume G (ε
    k) (Ω : Set _) u : ℝ) : EReal)) (fun u ↦ (totalVariationOn volume Ω u).toEReal) := by
  refine ⟨fun u v hv ↦ ?_, fun u ↦ ⟨fun _ ↦ u, tendsto_const_nhds,
    limsup_nonlocalPerimeter_const_le hΩ hG hG_nn hG_int hG_one hG_mom he₀ hε_pos hε_lim u⟩⟩
  have hv_L1 : Tendsto (fun k ↦ ∫ x in (Ω : Set _), |(v k : _ → ℝ) x - (u : _ → ℝ) x| ∂volume)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ‖v k - u‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv)
    refine hnorm.congr fun k ↦ ?_
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((Lp.coeFn_sub (v k) u).mono fun x hx ↦ by
      dsimp only; rw [Real.norm_eq_abs, hx, Pi.sub_apply])
  exact le_liminf_nonlocalPerimeter hG hG_nn hG_int hG_one hG_mom he₀ Ω hε_pos hε_lim
    (fun k ↦ L1.integrable_coeFn (v k)) (L1.integrable_coeFn u) hv_L1

/-- **Sequential $L^1(\Omega)$ $\Gamma$-convergence on arbitrary constrained subtypes.** -/
theorem tendstoGamma_nonlocalPerimeter_subtype_of_isBoundedLipschitzDomain {d : ℕ} {Ω : Opens
    (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : IsRadialKernel G) (hG_nn : ∀ z, 0 ≤ G z) (hG_int :
    Integrable G volume) (hG_one : ∫ z, G z ∂volume = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖)
    volume) {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0)) (P : Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ
    (Fin d)))) → Prop) : TendstoGamma (fun k (u : {u : Lp ℝ 1 (volume.restrict (Ω : Set
    (EuclideanSpace ℝ (Fin d)))) // P u}) ↦ ((nonlocalConstant volume G e₀ * nonlocalPerimeter
    volume G (ε k) (Ω : Set _) (u.1 : _ → ℝ) : ℝ) : EReal)) (fun u ↦ (totalVariationOn volume Ω
    (u.1 : _ → ℝ)).toEReal) := by
  have hfull := tendstoGamma_nonlocalPerimeter_of_isBoundedLipschitzDomain hΩ hG hG_nn hG_int hG_one
    hG_mom he₀ hε_pos hε_lim
  refine ⟨fun u v hv ↦ hfull.le_liminf (continuous_subtype_val.continuousAt.tendsto.comp hv),
    fun u ↦ ⟨fun _ ↦ u, tendsto_const_nhds,
      limsup_nonlocalPerimeter_const_le hΩ hG hG_nn hG_int hG_one hG_mom he₀ hε_pos hε_lim u.1⟩⟩

/-- **Concrete one-dimensional jump-discontinuity $\Gamma$-convergence witness on $B(0, 1) \subset
\mathbb{R}^1$.** -/
theorem nonlocalPerimeter_gamma_witness :
    let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨B₁, isOpen_ball⟩
    let G : EuclideanSpace ℝ (Fin 1) → ℝ := B₁.indicator (fun _ ↦ (volume.real B₁)⁻¹)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := {x | 0 < x 0}.indicator 1
    let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    totalVariationOn volume Ω u = 1 ∧ Tendsto (fun δ ↦ nonlocalConstant volume G e₀ *
      nonlocalPerimeter volume G δ Ω u) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧ TendstoGamma (fun k (v : Lp ℝ 1
      (volume.restrict B₁)) ↦ ((nonlocalConstant volume G e₀ * nonlocalPerimeter volume G (ε k) B₁
      v : ℝ) : EReal)) (fun v ↦ (totalVariationOn volume Ω v).toEReal) := by
  intro B₁ Ω G e₀ u ε
  have hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isBoundedLipschitzDomain_ball_fin_one 0 zero_lt_one
  have hB_pos : 0 < volume B₁ := measure_ball_pos volume 0 zero_lt_one
  have hB_fin : volume B₁ < ⊤ := measure_ball_lt_top
  have hBr_pos : 0 < volume.real B₁ := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  have hrad : IsRadialKernel G := fun x y hxy ↦ by
    have hmem : x ∈ B₁ ↔ y ∈ B₁ := by simp [B₁, hxy]
    by_cases hx : x ∈ B₁ <;> simp [G, hx, hmem.mp, mt hmem.mpr]
  have hG_nn : ∀ z, 0 ≤ G z := fun z ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.2 hBr_pos.le) z
  have hG_int : Integrable G volume :=
    (integrableOn_const (hs := hB_fin.ne)).integrable_indicator isOpen_ball.measurableSet
  have hG_one : ∫ z, G z ∂volume = 1 := by
    rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ hBr_pos.ne']
  have hG_mom : Integrable (fun z ↦ G z * ‖z‖) volume := by
    rw [show (fun z ↦ G z * ‖z‖) = B₁.indicator (fun z ↦ (volume.real B₁)⁻¹ * ‖z‖) by
      ext z; by_cases hz : z ∈ B₁ <;> simp [G, hz],
      integrable_indicator_iff isOpen_ball.measurableSet]
    exact ((continuous_const.mul continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hu_int : IntegrableOn u Ω volume := (integrableOn_const (C := (1 : ℝ))
    (hs := hB_fin.ne)).indicator (isOpen_lt continuous_const
      (EuclideanSpace.proj 0).continuous).measurableSet
  have htv_eq : totalVariationOn volume Ω u = 1 := by
    have hper := perimeter_ball_setOf_inner_lt (ν := -e₀) (by simp [he₀]) 0 zero_lt_one
    have h0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1 = 0 := by simp
    have : IsEmpty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1)) := by
      rw [h0]; infer_instance
    have hball0 : ball (0 : EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1))) 1 = univ := by
      ext y; simp [Subsingleton.elim y 0]
    have hvol0 : volume (ball (0 : EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1))) 1) = 1 := by
      rw [hball0, volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (mem_univ 0)]
    rw [ENNReal.ofReal_one, one_pow, one_mul, hvol0] at hper
    rw [show u = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}.indicator 1 by rfl, ← perimeter_def,
      show {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} = {y | ⟪y, -e₀⟫ < ⟪(0 : _), -e₀⟫} by
        ext y; simp [e₀, inner_neg_right, EuclideanSpace.inner_single_right]]
    exact hper
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨htv_eq, ?_, tendstoGamma_nonlocalPerimeter_of_isBoundedLipschitzDomain (Ω := Ω) hΩ hrad
      hG_nn hG_int hG_one hG_mom he₀ hε_pos hε_lim⟩
  have hpt := tendsto_nonlocalPerimeter_of_isBoundedLipschitzDomain hΩ hrad hG_nn hG_int hG_one
    hG_mom he₀ hu_int (htv_eq ▸ ENNReal.one_lt_top)
  simpa [htv_eq] using hpt

end GammaConvergence

end MeasureTheory
