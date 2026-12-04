module

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth and Composition Semismoothness, Norm/Hinge Jacobians, and Qi–Sun Local Newton Convergence

Foundational semismoothness bridges, explicit strongly semismooth generalized Jacobians, and the
classical Qi–Sun (1993) local Q-superlinear convergence theorem for semismooth Newton:

- **Smooth maps and $C^1$-outer composition**: every $C^1$ map at $x$ is semismooth with
  respect to `{fderiv ℝ f}` and with respect to `VariationalAnalysis.clarkeJacobian f` in
  arbitrary real normed spaces (`Optimization.isSemismoothWrtAt_fderiv_of_contDiffAt`,
  `Optimization.isSemismoothWrtAt_of_contDiffAt`), and semismoothness is preserved under
  post-composition with a $C^1$ map (`Optimization.IsSemismoothWrtAt.comp_contDiffAt`).
- **Euclidean norm and hinge strong semismoothness**: explicit generalized Jacobian
  `Optimization.normJacobian` of `norm` on finite-dimensional real inner product spaces with
  strong semismoothness everywhere (`Optimization.isStronglySemismoothWrtAt_norm`), and strong
  semismoothness of the scalar hinge `t ↦ max t 0` via piecewise-affine reduction
  (`Optimization.isStronglySemismoothWrtAt_posPart`).
- **Qi–Sun (1993) local Q-superlinear convergence**: for a semismooth equation $F(x) = 0$ with
  uniformly bounded generalized Jacobian inverses near a root $x^\star$, the semismooth Newton
  iteration remains in a neighborhood of $x^\star$, converges to $x^\star$, and converges
  Q-superlinearly (`Optimization.semismoothNewton_local_superlinear`).

## Main declarations

- `Optimization.IsSemismoothWrtAt.congr_jacobian`,
  `Optimization.isSemismoothWrtAt_fderiv_of_contDiffAt`,
  `Optimization.isSemismoothWrtAt_of_contDiffAt`,
  `Optimization.IsSemismoothWrtAt.comp_contDiffAt`.
- `Optimization.normJacobian`, `Optimization.normJacobian_def`,
  `Optimization.normJacobian_zero`, `Optimization.normJacobian_of_ne_zero`,
  `Optimization.isStronglySemismoothWrtAt_norm`,
  `Optimization.isStronglySemismoothWrtAt_posPart`.
- `Optimization.semismoothNewton_local_superlinear`.
-/

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Optimization

/-! ### Section 1: $C^1$ Semismoothness and $C^1$-Outer Composition -/

section SmoothAndComposition

variable {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Semismoothness at `x` depends only on the germ of the generalized Jacobian multifunction in a
neighborhood of `x`. -/
public theorem IsSemismoothWrtAt.congr_jacobian {f : E → F}
    {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)} {x : E}
    (hf : IsSemismoothWrtAt f 𝓜₁ x) (h𝓜 : 𝓜₁ =ᶠ[𝓝 x] 𝓜₂) :
    IsSemismoothWrtAt f 𝓜₂ x := by
  obtain ⟨hlip, husc, hdir, hrem⟩ := hf
  have hx_eq : 𝓜₁ x = 𝓜₂ x := h𝓜.eq_of_nhds
  refine ⟨hlip, ⟨hx_eq ▸ husc.1, fun ε hε ↦ ?_⟩, hdir, fun ε hε ↦ ?_⟩
  · filter_upwards [h𝓜, husc.2 ε hε] with y hy h1
    rw [← hy, ← hx_eq]
    exact h1
  · have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 0))
    filter_upwards [hshift.eventually h𝓜, hrem ε hε] with h hh h2 M hM
    exact h2 M (hh.symm ▸ hM)

/-- Every `C¹` map at `x` between real normed spaces is semismooth at `x` with respect to the
singleton Fréchet-derivative multifunction `y ↦ {fderiv ℝ f y}`. -/
public theorem isSemismoothWrtAt_fderiv_of_contDiffAt {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    IsSemismoothWrtAt f (fun y ↦ {fderiv ℝ f y}) x := by
  obtain ⟨U₀, hU₀_nhds, hU₀_c1⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨U, hUU₀, hUo, hxU⟩ := mem_nhds_iff.1 hU₀_nhds
  have hUc1 : ContDiffOn ℝ 1 f U := hU₀_c1.mono hUU₀
  have hfc : ContinuousAt (fderiv ℝ f) x :=
    (hUc1.continuousOn_fderiv_of_isOpen hUo le_rfl).continuousAt (hUo.mem_nhds hxU)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hxU)
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhds_iff.1 (hfc.eventually (Metric.ball_mem_nhds (fderiv ℝ f x) zero_lt_one))
  let r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let K : ℝ≥0 := ‖fderiv ℝ f x‖₊ + 1
  have hlip : LipschitzOnWith K f (Metric.ball x r) := by
    have hdiff_ball : ∀ w ∈ Metric.ball x r, DifferentiableAt ℝ f w := fun w hw ↦
      (hUc1.differentiableOn one_ne_zero w
        (hball₀ (Metric.ball_subset_ball (min_le_left _ _) hw))).differentiableAt
          (hUo.mem_nhds (hball₀ (Metric.ball_subset_ball (min_le_left _ _) hw)))
    have hbound_ball : ∀ w ∈ Metric.ball x r, ‖fderiv ℝ f w‖ ≤ (K : ℝ) :=
      fun w hw ↦ by
        have hwb : ‖fderiv ℝ f w - fderiv ℝ f x‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using
            hball₁ (Metric.ball_subset_ball (min_le_right _ _) hw)
        calc ‖fderiv ℝ f w‖
            = ‖(fderiv ℝ f w - fderiv ℝ f x) + fderiv ℝ f x‖ := by abel_nf
          _ ≤ ‖fderiv ℝ f w - fderiv ℝ f x‖ + ‖fderiv ℝ f x‖ := norm_add_le _ _
          _ ≤ 1 + ‖fderiv ℝ f x‖ := add_le_add hwb.le le_rfl
          _ = (K : ℝ) := by simp [K, add_comm]
    refine lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hdiff_ball hbound_ball hz hy
  have husc : IsCompactUSCAt (fun y ↦ {fderiv ℝ f y}) x := by
    refine ⟨isCompact_singleton, fun ε hε ↦ ?_⟩
    filter_upwards [hfc.eventually (Metric.ball_mem_nhds (fderiv ℝ f x) hε)] with y hy
    refine ⟨singleton_nonempty _, fun M hM ↦ ?_⟩
    rw [mem_singleton_iff.1 hM]
    exact ⟨fderiv ℝ f x, mem_singleton _, by simpa [Metric.mem_ball, dist_eq_norm] using hy⟩
  have hdir : ∃ D, HasRightDirDerivAt f D x :=
    ⟨fderiv ℝ f x, (hf.differentiableAt one_ne_zero).hasFDerivAt.hasRightDirDerivAt⟩
  refine ⟨⟨K, Metric.ball x r, Metric.ball_mem_nhds x hr, hlip⟩,
    husc, hdir, fun ε hε ↦ ?_⟩
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.mem_nhds_iff.1 (hfc.eventually (Metric.closedBall_mem_nhds _ (half_pos hε)))
  let ρ : ℝ := min r₀ r₂
  have hρ : 0 < ρ := lt_min hr₀ hr₂
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 0))
  filter_upwards [hshift.eventually (Metric.ball_mem_nhds x hρ)] with h hh M hM
  rw [mem_singleton_iff.1 hM]
  set M₀ := fderiv ℝ f (x + h)
  let g : E → F := fun z ↦ f z - M₀ z
  have hdiff : ∀ z ∈ Metric.ball x ρ, DifferentiableAt ℝ g z := fun z hz ↦ by
    have hzU : z ∈ U := hball₀ (Metric.ball_subset_ball (min_le_left _ _) hz)
    exact ((hUc1.differentiableOn one_ne_zero z hzU).differentiableAt
      (hUo.mem_nhds hzU)).sub M₀.differentiableAt
  have hbound : ∀ z ∈ Metric.ball x ρ, ‖fderiv ℝ g z‖ ≤ ε := fun z hz ↦ by
    have hzd : DifferentiableAt ℝ f z := by
      have hzU : z ∈ U := hball₀ (Metric.ball_subset_ball (min_le_left _ _) hz)
      exact (hUc1.differentiableOn one_ne_zero z hzU).differentiableAt (hUo.mem_nhds hzU)
    have hfderiv_g : fderiv ℝ g z = fderiv ℝ f z - M₀ :=
      (hzd.hasFDerivAt.sub M₀.hasFDerivAt).fderiv
    rw [hfderiv_g]
    have h1 : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        hball₂ (Metric.ball_subset_ball (min_le_right _ _) hz)
    have h2 : ‖M₀ - fderiv ℝ f x‖ ≤ ε / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm, M₀] using
        hball₂ (Metric.ball_subset_ball (min_le_right _ _) hh)
    calc ‖fderiv ℝ f z - M₀‖
        = ‖(fderiv ℝ f z - fderiv ℝ f x) - (M₀ - fderiv ℝ f x)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ f z - fderiv ℝ f x‖ + ‖M₀ - fderiv ℝ f x‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  have hmvt := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (Metric.mem_ball_self hρ) hh
  have heq : g (x + h) - g x = f (x + h) - f x - M₀ h := by
    simp only [g, map_add]; abel
  have hdist : ‖x + h - x‖ = ‖h‖ := by simp
  rwa [heq, hdist] at hmvt

/-- Every `C¹` map at `x` between real normed spaces is semismooth at `x` with respect to its
Clarke generalized Jacobian `VariationalAnalysis.clarkeJacobian f`. -/
public theorem isSemismoothWrtAt_of_contDiffAt {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x) :
    IsSemismoothWrtAt f (VariationalAnalysis.clarkeJacobian f) x := by
  obtain ⟨U₀, hU₀_nhds, hU₀_c1⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨U, hUU₀, hUo, hxU⟩ := mem_nhds_iff.1 hU₀_nhds
  have hev : (fun y ↦ {fderiv ℝ f y}) =ᶠ[𝓝 x] VariationalAnalysis.clarkeJacobian f := by
    refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy ↦ ?_
    have hy_c1 : ContDiffAt ℝ 1 f y :=
      (hU₀_c1.mono hUU₀).contDiffAt (hUo.mem_nhds hy)
    exact hy_c1.clarkeJacobian_eq_singleton.symm
  exact (isSemismoothWrtAt_fderiv_of_contDiffAt hf).congr_jacobian hev

/-- Post-composition with a `C¹` map preserves semismoothness with the chain-rule generalized
Jacobian multifunction `y ↦ (fun M ↦ (fderiv ℝ φ (g y)).comp M) '' 𝓜_g y`. -/
public theorem IsSemismoothWrtAt.comp_contDiffAt {g : E → F} {𝓜_g : E → Set (E →L[ℝ] F)}
    {φ : F → G'} {x : E}
    (hg : IsSemismoothWrtAt g 𝓜_g x) (hφ : ContDiffAt ℝ 1 φ (g x)) :
    IsSemismoothWrtAt (φ ∘ g)
      (fun y ↦ (fun M ↦ (fderiv ℝ φ (g y)).comp M) '' 𝓜_g y) x := by
  obtain ⟨⟨Kg, Ug, hUg, hg_lip⟩, hg_usc, ⟨Dg, hg_dir⟩, hg_rem⟩ := hg
  have hg_cont : ContinuousAt g x :=
    (hg_lip.continuousOn.continuousWithinAt (mem_of_mem_nhds hUg)).continuousAt hUg
  have hφ_ss := isSemismoothWrtAt_fderiv_of_contDiffAt hφ
  obtain ⟨Kφ, Uφ, hUφ, hφ_lip⟩ := hφ_ss.1
  have hφ_c1_fderiv : ContinuousAt (fderiv ℝ φ) (g x) := by
    obtain ⟨U₀, hU₀_nhds, hU₀_c1⟩ := hφ.contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨V, hVU₀, hVo, hxV⟩ := mem_nhds_iff.1 hU₀_nhds
    exact ((hU₀_c1.mono hVU₀).continuousOn_fderiv_of_isOpen hVo le_rfl).continuousAt
      (hVo.mem_nhds hxV)
  have hφ_diff : HasFDerivAt φ (fderiv ℝ φ (g x)) (g x) :=
    (hφ.differentiableAt one_ne_zero).hasFDerivAt
  have hlip : ∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K (φ ∘ g) U := by
    refine ⟨Kφ * Kg, Ug ∩ g ⁻¹' Uφ,
      Filter.inter_mem hUg (hg_cont.preimage_mem_nhds hUφ), ?_⟩
    exact (hφ_lip.mono (fun _ hy ↦ hy)).comp (hg_lip.mono inter_subset_left)
      (fun _ hy ↦ hy.2)
  have husc : IsCompactUSCAt
      (fun y ↦ (fun M ↦ (fderiv ℝ φ (g y)).comp M) '' 𝓜_g y) x := by
    refine ⟨hg_usc.isCompact.image
      (ContinuousLinearMap.compL ℝ E F G' (fderiv ℝ φ (g x))).continuous,
      fun ε hε ↦ ?_⟩
    obtain ⟨Bg, hBg, hg_bd⟩ := hg_usc.exists_bound
    set L : ℝ := ‖fderiv ℝ φ (g x)‖
    have hBg1 : 0 < Bg + 1 := by positivity
    have hL1 : 0 < L + 1 := by positivity
    have hfc_comp : ContinuousAt (fun y ↦ fderiv ℝ φ (g y)) x := hφ_c1_fderiv.comp hg_cont
    have hfd_close : ∀ᶠ y in 𝓝 x,
        ‖fderiv ℝ φ (g y) - fderiv ℝ φ (g x)‖ < ε / (2 * (Bg + 1)) :=
      (hfc_comp.eventually
        (Metric.ball_mem_nhds _ (ε := ε / (2 * (Bg + 1))) (div_pos hε (by positivity)))).mono
        fun _ hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hy
    filter_upwards [hg_bd, hfd_close, hg_usc.2 (ε / (2 * (L + 1))) (div_pos hε (by positivity))]
      with y hy_bd hy_fd hy_usc
    refine ⟨hy_usc.1.image _, fun T hT ↦ ?_⟩
    obtain ⟨M, hM, rfl⟩ := hT
    obtain ⟨M₀, hM₀, hM_dist⟩ := hy_usc.2 M hM
    refine ⟨(fderiv ℝ φ (g x)).comp M₀, mem_image_of_mem _ hM₀, ?_⟩
    have hdecomp : (fderiv ℝ φ (g y)).comp M - (fderiv ℝ φ (g x)).comp M₀ =
        (fderiv ℝ φ (g y) - fderiv ℝ φ (g x)).comp M +
          (fderiv ℝ φ (g x)).comp (M - M₀) := by
      ext v; simp
    rw [hdecomp]
    have h1 : ‖(fderiv ℝ φ (g y) - fderiv ℝ φ (g x)).comp M‖ ≤
        ‖fderiv ℝ φ (g y) - fderiv ℝ φ (g x)‖ * ‖M‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h2 : ‖(fderiv ℝ φ (g x)).comp (M - M₀)‖ ≤ L * ‖M - M₀‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have ht1 : ‖fderiv ℝ φ (g y) - fderiv ℝ φ (g x)‖ * ‖M‖ < ε / 2 := by
      by_cases hBg0 : Bg = 0
      · have hM0 : ‖M‖ = 0 := le_antisymm (hBg0 ▸ hy_bd M hM) (norm_nonneg _)
        simp [hM0, half_pos hε]
      · calc ‖fderiv ℝ φ (g y) - fderiv ℝ φ (g x)‖ * ‖M‖
            ≤ ‖fderiv ℝ φ (g y) - fderiv ℝ φ (g x)‖ * Bg :=
              mul_le_mul_of_nonneg_left (hy_bd M hM) (norm_nonneg _)
          _ < (ε / (2 * (Bg + 1))) * Bg :=
              mul_lt_mul_of_pos_right hy_fd (lt_of_le_of_ne hBg (Ne.symm hBg0))
          _ ≤ ε / 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              nlinarith
    have ht2 : L * ‖M - M₀‖ < ε / 2 := by
      calc L * ‖M - M₀‖
          ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hM_dist.le (norm_nonneg _)
        _ < (L + 1) * (ε / (2 * (L + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp [hL1.ne']
    calc ‖(fderiv ℝ φ (g y) - fderiv ℝ φ (g x)).comp M +
            (fderiv ℝ φ (g x)).comp (M - M₀)‖
        ≤ ‖(fderiv ℝ φ (g y) - fderiv ℝ φ (g x)).comp M‖ +
            ‖(fderiv ℝ φ (g x)).comp (M - M₀)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h1.trans ht1.le) (h2.trans_lt ht2)
      _ = ε := add_halves ε
  have hdir : ∃ D, HasRightDirDerivAt (φ ∘ g) D x := by
    refine ⟨fun v ↦ fderiv ℝ φ (g x) (Dg v), fun v ↦ ?_⟩
    have hmain : Tendsto
        (fun t : ℝ ↦ fderiv ℝ φ (g x) (t⁻¹ • (g (x + t • v) - g x)))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ (g x) (Dg v))) :=
      ((fderiv ℝ φ (g x)).continuous.tendsto (Dg v)).comp (hg_dir v)
    have hrem_zero : Tendsto (fun t : ℝ ↦
        t⁻¹ • (φ (g (x + t • v)) - φ (g x) -
          fderiv ℝ φ (g x) (g (x + t • v) - g x)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hdenom : 0 < (Kg : ℝ) * ‖v‖ + 1 := by positivity
      have hlo := hφ_diff.isLittleO.bound (div_pos hε hdenom)
      have ht_line : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const v)
      have hgt_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ Ug := ht_line.eventually hUg
      have hgz_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ‖φ (g (x + t • v)) - φ (g x) - fderiv ℝ φ (g x) (g (x + t • v) - g x)‖ ≤
            (ε / ((Kg : ℝ) * ‖v‖ + 1)) * ‖g (x + t • v) - g x‖ :=
        (hg_cont.tendsto.comp ht_line).eventually hlo
      filter_upwards [self_mem_nhdsWithin, hgt_mem, hgz_mem] with t (ht0 : 0 < t) hxt hrem
      have hlip_t : ‖g (x + t • v) - g x‖ ≤ (Kg : ℝ) * (t * ‖v‖) := by
        have hl := (lipschitzOnWith_iff_dist_le_mul.1 hg_lip) _ hxt _ (mem_of_mem_nhds hUg)
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht0.le] at hl
        exact hl
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
      calc t⁻¹ *
            ‖φ (g (x + t • v)) - φ (g x) - fderiv ℝ φ (g x) (g (x + t • v) - g x)‖
          ≤ t⁻¹ * ((ε / ((Kg : ℝ) * ‖v‖ + 1)) * ((Kg : ℝ) * (t * ‖v‖))) := by
            refine mul_le_mul_of_nonneg_left (hrem.trans ?_) (inv_nonneg.2 ht0.le)
            exact mul_le_mul_of_nonneg_left hlip_t (div_nonneg hε.le hdenom.le)
        _ = ε * ((Kg : ℝ) * ‖v‖ / ((Kg : ℝ) * ‖v‖ + 1)) := by
            field_simp [ht0.ne', hdenom.ne']
        _ < ε := by
            have hlt1 : (Kg : ℝ) * ‖v‖ / ((Kg : ℝ) * ‖v‖ + 1) < 1 :=
              (div_lt_one hdenom).2 (by linarith)
            nlinarith
    have hsum := hmain.add hrem_zero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_def, map_smul, ← smul_add, add_sub_cancel]
  refine ⟨hlip, husc, hdir, fun ε hε ↦ ?_⟩
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 0))
  have hKg1 : 0 < (Kg : ℝ) + 1 := by positivity
  set L₁ : ℝ := ‖fderiv ℝ φ (g x)‖ + 1
  have hL₁ : 0 < L₁ := by positivity
  have h1_ev : ∀ᶠ h in 𝓝 (0 : E),
      ‖φ (g (x + h)) - φ (g x) - fderiv ℝ φ (g x) (g (x + h) - g x)‖ ≤
        (ε / (3 * ((Kg : ℝ) + 1))) * ‖g (x + h) - g x‖ := by
    have hlo := hφ_diff.isLittleO.bound
      (c := ε / (3 * ((Kg : ℝ) + 1))) (div_pos hε (by positivity))
    exact (hg_cont.tendsto.comp hshift).eventually hlo
  have h2_ev : ∀ᶠ h in 𝓝 (0 : E),
      ‖fderiv ℝ φ (g x) - fderiv ℝ φ (g (x + h))‖ ≤ ε / (3 * ((Kg : ℝ) + 1)) := by
    have hfc : Tendsto (fun h : E ↦ fderiv ℝ φ (g (x + h)))
        (𝓝 0) (𝓝 (fderiv ℝ φ (g x))) :=
      (hφ_c1_fderiv.comp hg_cont).tendsto.comp hshift
    exact (hfc.eventually
      (Metric.closedBall_mem_nhds _ (ε := ε / (3 * ((Kg : ℝ) + 1)))
        (div_pos hε (by positivity)))).mono
      fun h hh ↦ by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hh
  have h3_ev : ∀ᶠ h in 𝓝 (0 : E), ‖fderiv ℝ φ (g (x + h))‖ ≤ L₁ := by
    have hfc : Tendsto (fun h : E ↦ fderiv ℝ φ (g (x + h)))
        (𝓝 0) (𝓝 (fderiv ℝ φ (g x))) :=
      (hφ_c1_fderiv.comp hg_cont).tendsto.comp hshift
    exact (hfc.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)).mono fun h hh ↦ by
      have hdist : ‖fderiv ℝ φ (g (x + h)) - fderiv ℝ φ (g x)‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hh
      calc ‖fderiv ℝ φ (g (x + h))‖
          = ‖(fderiv ℝ φ (g (x + h)) - fderiv ℝ φ (g x)) +
              fderiv ℝ φ (g x)‖ := by abel_nf
        _ ≤ ‖fderiv ℝ φ (g (x + h)) - fderiv ℝ φ (g x)‖ +
              ‖fderiv ℝ φ (g x)‖ := norm_add_le _ _
        _ ≤ 1 + ‖fderiv ℝ φ (g x)‖ := add_le_add hdist le_rfl
        _ = L₁ := add_comm _ _
  filter_upwards [hshift.eventually hUg, h1_ev, h2_ev, h3_ev,
    hg_rem (ε / (3 * L₁)) (div_pos hε (by positivity))] with h hxhU h1 h2 h3 hg_r T hT
  obtain ⟨M, hM, rfl⟩ := hT
  have hglip : ‖g (x + h) - g x‖ ≤ (Kg : ℝ) * ‖h‖ := by
    have hl := (lipschitzOnWith_iff_dist_le_mul.1 hg_lip) _ hxhU _ (mem_of_mem_nhds hUg)
    simpa [dist_eq_norm] using hl
  have hsplit : (φ ∘ g) (x + h) - (φ ∘ g) x - ((fderiv ℝ φ (g (x + h))).comp M) h =
      (φ (g (x + h)) - φ (g x) - fderiv ℝ φ (g x) (g (x + h) - g x)) +
        (fderiv ℝ φ (g x) - fderiv ℝ φ (g (x + h))) (g (x + h) - g x) +
        fderiv ℝ φ (g (x + h)) (g (x + h) - g x - M h) := by
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    abel
  rw [hsplit]
  have hmul_bnd :
      (ε / (3 * ((Kg : ℝ) + 1))) * ((Kg : ℝ) * ‖h‖) ≤ (ε / 3) * ‖h‖ := by
    have hle : (Kg : ℝ) / ((Kg : ℝ) + 1) ≤ 1 := (div_le_one hKg1).2 (by linarith)
    have heq : (ε / (3 * ((Kg : ℝ) + 1))) * ((Kg : ℝ) * ‖h‖) =
        (ε / 3) * ((Kg : ℝ) / ((Kg : ℝ) + 1)) * ‖h‖ := by
      field_simp [hKg1.ne']
    rw [heq]
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (div_nonneg hε.le (by norm_num))) (norm_nonneg h)
  have b1 : ‖φ (g (x + h)) - φ (g x) - fderiv ℝ φ (g x) (g (x + h) - g x)‖ ≤
      (ε / 3) * ‖h‖ :=
    (h1.trans (mul_le_mul_of_nonneg_left hglip (by positivity))).trans hmul_bnd
  have b2 : ‖(fderiv ℝ φ (g x) - fderiv ℝ φ (g (x + h))) (g (x + h) - g x)‖ ≤
      (ε / 3) * ‖h‖ := by
    have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ φ (g x) - fderiv ℝ φ (g (x + h)))
      (g (x + h) - g x)
    exact (hop.trans (mul_le_mul h2 hglip (norm_nonneg _) (by positivity))).trans hmul_bnd
  have b3 : ‖fderiv ℝ φ (g (x + h)) (g (x + h) - g x - M h)‖ ≤ (ε / 3) * ‖h‖ := by
    have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ φ (g (x + h))) (g (x + h) - g x - M h)
    calc ‖fderiv ℝ φ (g (x + h)) (g (x + h) - g x - M h)‖
        ≤ L₁ * ((ε / (3 * L₁)) * ‖h‖) :=
          hop.trans (mul_le_mul h3 (hg_r M hM) (norm_nonneg _) hL₁.le)
      _ = (ε / 3) * ‖h‖ := by field_simp [hL₁.ne']
  calc ‖(φ (g (x + h)) - φ (g x) - fderiv ℝ φ (g x) (g (x + h) - g x)) +
          (fderiv ℝ φ (g x) - fderiv ℝ φ (g (x + h))) (g (x + h) - g x) +
          fderiv ℝ φ (g (x + h)) (g (x + h) - g x - M h)‖
      ≤ ‖φ (g (x + h)) - φ (g x) - fderiv ℝ φ (g x) (g (x + h) - g x) +
          (fderiv ℝ φ (g x) - fderiv ℝ φ (g (x + h))) (g (x + h) - g x)‖ +
          ‖fderiv ℝ φ (g (x + h)) (g (x + h) - g x - M h)‖ := norm_add_le _ _
    _ ≤ (‖φ (g (x + h)) - φ (g x) - fderiv ℝ φ (g x) (g (x + h) - g x)‖ +
          ‖(fderiv ℝ φ (g x) - fderiv ℝ φ (g (x + h))) (g (x + h) - g x)‖) +
          ‖fderiv ℝ φ (g (x + h)) (g (x + h) - g x - M h)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((ε / 3) * ‖h‖ + (ε / 3) * ‖h‖) + (ε / 3) * ‖h‖ :=
        add_le_add (add_le_add b1 b2) b3
    _ = ε * ‖h‖ := by ring

end SmoothAndComposition

/-! ### Section 2: Strong Semismoothness of Euclidean Norm and Scalar Hinge -/

section ConcreteStronglySemismooth

section NormJacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized Jacobian multifunction of the Euclidean norm `y ↦ ‖y‖` on a real inner product
space: the closed unit dual ball at `0`, and the singleton unit-radial dual functional
`innerSL ℝ (‖y‖⁻¹ • y)` for `y ≠ 0`. -/
@[expose] public noncomputable def normJacobian (y : E) : Set (E →L[ℝ] ℝ) := by
  classical
  exact if y = 0 then {L : E →L[ℝ] ℝ | ‖L‖ ≤ 1}
    else {innerSL ℝ (‖y‖⁻¹ • y)}

/-- Definitional unfolding of `normJacobian`. -/
public theorem normJacobian_def (y : E) :
    normJacobian y = by
      classical
      exact if y = 0 then {L : E →L[ℝ] ℝ | ‖L‖ ≤ 1}
        else {innerSL ℝ (‖y‖⁻¹ • y)} := rfl

@[simp, grind =]
public theorem normJacobian_zero : normJacobian (0 : E) = {L : E →L[ℝ] ℝ | ‖L‖ ≤ 1} := by
  classical simp [normJacobian]

@[simp, grind =]
public theorem normJacobian_of_ne_zero {y : E} (hy : y ≠ 0) :
    normJacobian y = {innerSL ℝ (‖y‖⁻¹ • y)} := by
  classical simp [normJacobian, hy]

/-- The Euclidean norm `norm : E → ℝ` is strongly semismooth everywhere on any
finite-dimensional real inner product space with respect to `normJacobian`. -/
public theorem isStronglySemismoothWrtAt_norm [FiniteDimensional ℝ E] (x : E) :
    IsStronglySemismoothWrtAt (norm : E → ℝ) normJacobian x := by
  classical
  have hlip :
      ∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K (norm : E → ℝ) U :=
    ⟨1, Set.univ, Filter.univ_mem,
      (LipschitzWith.of_dist_le_mul fun y z ↦ by
        simpa [dist_eq_norm] using abs_norm_sub_norm_le y z).lipschitzOnWith⟩
  have husc : IsCompactUSCAt normJacobian x := by
    refine isCompactUSCAt_of_closed_graph (.of_forall fun y ↦ ?_) (B := 1)
      (.of_forall fun y M hM ↦ ?_) fun z Ms M hz hMs hM ↦ ?_
    · by_cases hy : y = 0
      · exact ⟨0, by simp [hy]⟩
      · exact ⟨innerSL ℝ (‖y‖⁻¹ • y), by simp [hy]⟩
    · by_cases hy : y = 0
      · simpa [hy] using hM
      · simp only [normJacobian_of_ne_zero hy, mem_singleton_iff] at hM
        subst hM
        rw [innerSL_apply_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    · by_cases hx : x = 0
      · subst hx
        rw [normJacobian_zero, Set.mem_ofPred_eq]
        refine le_of_tendsto hM.norm (.of_forall fun n ↦ ?_)
        by_cases hzn : z n = 0
        · simpa [hzn] using hMs n
        · have hmn := hMs n
          simp only [normJacobian_of_ne_zero hzn, mem_singleton_iff] at hmn
          rw [hmn, innerSL_apply_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hzn)]
      · have hev : ∀ᶠ n in atTop, z n ≠ 0 := hz.eventually_ne hx
        have hev_eq : ∀ᶠ n in atTop, Ms n = innerSL ℝ (‖z n‖⁻¹ • z n) :=
          hev.mono fun n hn ↦ by simpa [hn] using hMs n
        have hcont : Tendsto (fun y : E ↦ innerSL ℝ (‖y‖⁻¹ • y)) (𝓝 x)
            (𝓝 (innerSL ℝ (‖x‖⁻¹ • x))) :=
          ((innerSL ℝ : E →L⋆[ℝ] (E →L[ℝ] ℝ)).continuous.tendsto _).comp
            ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id).tendsto
        have hMeq : M = innerSL ℝ (‖x‖⁻¹ • x) :=
          tendsto_nhds_unique hM ((hcont.comp hz).congr' (hev_eq.mono fun _ h ↦ h.symm))
        simp [hx, hMeq]
  by_cases hx : x = 0
  · subst hx
    have hdir : ∃ D, HasRightDirDerivAt (norm : E → ℝ) D 0 := by
      refine ⟨norm, fun v ↦ ?_⟩
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      simp [norm_smul, Real.norm_of_nonneg ht0.le, inv_mul_cancel_left₀ ht0.ne']
    refine ⟨hlip, husc, hdir, 0, le_rfl, .of_forall fun h M hM ↦ ?_⟩
    by_cases hh : h = 0
    · simp [hh]
    · simp only [zero_add, normJacobian_of_ne_zero hh, mem_singleton_iff] at hM
      rw [hM, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hh0 : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh
      have hval : ‖h‖ - ‖h‖⁻¹ * ‖h‖ ^ 2 = 0 := by field_simp [hh0]; ring
      simp [hval]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hid (z : E) (hz : z ≠ 0) (y : E) :
        ‖z‖ - ‖y‖ - innerSL ℝ (‖z‖⁻¹ • z) (z - y) =
          ((‖z‖ - ‖y‖) ^ 2 - ‖z - y‖ ^ 2) / (2 * ‖z‖) := by
      have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      have hsq : ‖y‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, z - y⟫ + ‖z - y‖ ^ 2 := by
        simpa [sub_sub_cancel] using norm_sub_sq_real z (z - y)
      have hinner : ⟪z, z - y⟫ = (‖z‖ ^ 2 - ‖y‖ ^ 2 + ‖z - y‖ ^ 2) / 2 := by
        linarith
      simp only [innerSL_apply_apply, real_inner_smul_left, hinner]
      field_simp [hz0]
      ring
    have hdir : ∃ D, HasRightDirDerivAt (norm : E → ℝ) D x := by
      refine ⟨innerSL ℝ (‖x‖⁻¹ • x), fun v ↦ ?_⟩
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          t⁻¹ • (‖x + t • v‖ - ‖x‖) =
            innerSL ℝ (‖x‖⁻¹ • x) v +
              t⁻¹ * (‖x + t • v‖ - ‖x‖ -
                innerSL ℝ (‖x‖⁻¹ • x) (t • v)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
        simp only [smul_eq_mul, map_smul]
        field_simp [ht0.ne']
        ring
      have hrem : Tendsto (fun t : ℝ ↦
          t⁻¹ * (‖x + t • v‖ - ‖x‖ - innerSL ℝ (‖x‖⁻¹ • x) (t • v)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
        have hpos : 0 < (2 * ‖x‖) := by positivity
        have hδ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * ‖v‖ ^ 2 / (2 * ‖x‖) < ε := by
          have ht0 : Tendsto (fun t : ℝ ↦ t * ‖v‖ ^ 2 / (2 * ‖x‖))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using (h0.mul_const (‖v‖ ^ 2)).div_const (2 * ‖x‖)
          exact ht0.eventually (Iio_mem_nhds hε)
        filter_upwards [self_mem_nhdsWithin, hδ] with t (ht0 : 0 < t) hlt
        have hid_x : ‖x + t • v‖ - ‖x‖ - innerSL ℝ (‖x‖⁻¹ • x) (t • v) =
            (‖t • v‖ ^ 2 - (‖x + t • v‖ - ‖x‖) ^ 2) / (2 * ‖x‖) := by
          have h := hid x hx (x + t • v)
          have heq1 : x - (x + t • v) = -(t • v) := by abel
          rw [heq1, map_neg, sub_neg_eq_add, norm_neg, sub_sq_comm ‖x‖ ‖x + t • v‖] at h
          rw [← neg_sub (‖t • v‖ ^ 2), neg_div] at h
          linarith
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht0), hid_x,
          abs_div, abs_of_pos hpos]
        have htri :
            |‖t • v‖ ^ 2 - (‖x + t • v‖ - ‖x‖) ^ 2| ≤ ‖t • v‖ ^ 2 := by
          have h1 : |‖x + t • v‖ - ‖x‖| ≤ ‖t • v‖ := by
            simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (x + t • v) x
          have h2 : (‖x + t • v‖ - ‖x‖) ^ 2 ≤ ‖t • v‖ ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [abs_le]
          exact ⟨by linarith [sq_nonneg (‖x + t • v‖ - ‖x‖)],
            by linarith [sq_nonneg (‖x + t • v‖ - ‖x‖)]⟩
        have htv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
        calc t⁻¹ * (|‖t • v‖ ^ 2 - (‖x + t • v‖ - ‖x‖) ^ 2| / (2 * ‖x‖))
            ≤ t⁻¹ * (‖t • v‖ ^ 2 / (2 * ‖x‖)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri hpos.le)
                (inv_nonneg.2 ht0.le)
          _ = t * ‖v‖ ^ 2 / (2 * ‖x‖) := by rw [htv]; field_simp [ht0.ne']
          _ < ε := hlt
      simpa using (tendsto_const_nhds.add hrem).congr' (hev.mono fun _ h ↦ h.symm)
    refine ⟨hlip, husc, hdir, ‖x‖⁻¹, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : E) (half_pos hxpos)] with h hh M hM
    have hh_lt : ‖h‖ < ‖x‖ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hz_ge : ‖x‖ / 2 < ‖x + h‖ := by
      have htri := norm_le_norm_add_norm_sub' x (x + h)
      rw [show x - (x + h) = -h by abel, norm_neg] at htri
      linarith
    have hz_pos : 0 < ‖x + h‖ := (half_pos hxpos).trans hz_ge
    have hz_ne : x + h ≠ 0 := norm_ne_zero_iff.1 hz_pos.ne'
    simp only [normJacobian_of_ne_zero hz_ne, mem_singleton_iff] at hM
    rw [hM]
    have hid_z := hid (x + h) hz_ne x
    rw [show x + h - x = h by abel] at hid_z
    have h2z : 0 < 2 * ‖x + h‖ := by positivity
    rw [Real.norm_eq_abs, hid_z, abs_div, abs_of_pos h2z]
    have htri : |((‖x + h‖ - ‖x‖) ^ 2 - ‖h‖ ^ 2)| ≤ ‖h‖ ^ 2 := by
      have h1 : |‖x + h‖ - ‖x‖| ≤ ‖h‖ := by
        simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (x + h) x
      have h2 : (‖x + h‖ - ‖x‖) ^ 2 ≤ ‖h‖ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [abs_le]
      exact ⟨by linarith [sq_nonneg (‖x + h‖ - ‖x‖)],
        by linarith [sq_nonneg (‖x + h‖ - ‖x‖)]⟩
    calc |((‖x + h‖ - ‖x‖) ^ 2 - ‖h‖ ^ 2)| / (2 * ‖x + h‖)
        ≤ ‖h‖ ^ 2 / (2 * ‖x + h‖) :=
          div_le_div_of_nonneg_right htri h2z.le
      _ ≤ ‖h‖ ^ 2 / ‖x‖ :=
          div_le_div_of_nonneg_left (sq_nonneg _) hxpos (by linarith)
      _ = ‖x‖⁻¹ * ‖h‖ ^ 2 := by ring

end NormJacobian

/-- The scalar positive-part hinge `t ↦ max t 0` is strongly semismooth everywhere on `ℝ` with
respect to its Clarke/active-piece generalized Jacobian, proved via
`isStronglySemismoothWrtAt_of_piecewiseAffine`. -/
public theorem isStronglySemismoothWrtAt_posPart (x : ℝ) :
    IsStronglySemismoothWrtAt (fun t : ℝ ↦ max t 0)
      (fun t ↦ if 0 < t then {ContinuousLinearMap.id ℝ ℝ}
        else if t < 0 then {0}
        else (fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1) x := by
  let P : Fin 2 → Set ℝ := ![Iic 0, Ici 0]
  let A : Fin 2 → ℝ →L[ℝ] ℝ := ![0, ContinuousLinearMap.id ℝ ℝ]
  let b : Fin 2 → ℝ := ![0, 0]
  have hPc : ∀ i, IsClosed (P i) := fun i ↦ by
    fin_cases i <;> [exact isClosed_Iic; exact isClosed_Ici]
  have hPv : ∀ i, Convex ℝ (P i) := fun i ↦ by
    fin_cases i <;> [exact convex_Iic 0; exact convex_Ici 0]
  have hPu : ⋃ i, P i = Set.univ := by
    ext t
    simp only [mem_iUnion, Fin.exists_fin_two, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Iic, mem_Ici, mem_univ, iff_true]
    exact le_total t 0
  have hG : ∀ i, ∀ y ∈ P i, max y (0 : ℝ) = A i y + b i := fun i y hy ↦ by
    fin_cases i
    · simpa [A, b] using max_eq_right hy
    · simpa [A, b] using max_eq_left hy
  have hcont : Continuous (fun t : ℝ ↦ max t (0 : ℝ)) := continuous_id.max continuous_const
  refine isStronglySemismoothWrtAt_of_piecewiseAffine hcont hPc hPu A b hG
    (hasRightDirDerivAt_of_piecewiseAffine_convex hPc hPv hPu A b hG x)
    (isCompactUSCAt_of_closed_graph (.of_forall fun y ↦ ?_) (B := 1)
      (.of_forall fun y T hT ↦ ?_) fun z Ms M hz hMs hM ↦ ?_)
    (.of_forall fun y T hT ↦ ?_)
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ⟨0, by simp [hy, hy.not_gt]⟩
    · refine ⟨0, ?_⟩
      simp only [lt_irrefl, ↓reduceIte, mem_image, mem_Icc]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact ⟨ContinuousLinearMap.id ℝ ℝ, by simp [hy]⟩
  · split_ifs at hT with h1 h2
    · simp only [mem_singleton_iff] at hT; simp [hT]
    · simp only [mem_singleton_iff] at hT; simp [hT]
    · rcases hT with ⟨c, hc, rfl⟩
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [hc.1], hc.2⟩
  · have hqlim : Tendsto (fun n ↦ Ms n 1) atTop (𝓝 (M 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.tendsto _).comp hM
    have hM_eq : M = (M 1) • ContinuousLinearMap.id ℝ ℝ := by ext; simp
    have hbd (n : ℕ) : Ms n 1 ∈ Icc (0 : ℝ) 1 := by
      have hmn := hMs n
      split_ifs at hmn with h1 h2
      · simp only [mem_singleton_iff] at hmn; simp [hmn]
      · simp only [mem_singleton_iff] at hmn; simp [hmn]
      · rcases hmn with ⟨c, hc, hce⟩
        rw [← hce]
        simpa using hc
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : ∀ᶠ n in atTop, Ms n 1 = 0 :=
        (hz.eventually (Iio_mem_nhds hx)).mono fun n hn ↦ by
          have hmn := hMs n
          simp only [hn.not_gt, ↓reduceIte, hn, mem_singleton_iff] at hmn
          simp [hmn]
      have hval : M 1 = 0 :=
        tendsto_nhds_unique hqlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      simp only [hx.not_gt, ↓reduceIte, hx, mem_singleton_iff]
      rw [hM_eq, hval, zero_smul]
    · simp only [lt_irrefl, ↓reduceIte, mem_image, mem_Icc]
      refine ⟨M 1, isClosed_Icc.mem_of_tendsto hqlim (.of_forall hbd), hM_eq.symm⟩
    · have hev : ∀ᶠ n in atTop, Ms n 1 = 1 :=
        (hz.eventually (Ioi_mem_nhds hx)).mono fun n hn ↦ by
          have hmn := hMs n
          simp only [hn, ↓reduceIte, mem_singleton_iff] at hmn
          simp [hmn]
      have hval : M 1 = 1 :=
        tendsto_nhds_unique hqlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      simp only [hx, ↓reduceIte, mem_singleton_iff]
      rw [hM_eq, hval, one_smul]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp only [hy.not_gt, ↓reduceIte, hy, mem_singleton_iff] at hT
      rw [hT]
      exact subset_convexHull _ _ ⟨(0 : Fin 2), hy.le, rfl⟩
    · simp only [lt_irrefl, ↓reduceIte, mem_image, mem_Icc] at hT
      rcases hT with ⟨c, hc, rfl⟩
      have h0in :
          (0 : ℝ →L[ℝ] ℝ) ∈ {T | ∃ i : Fin 2, (0 : ℝ) ∈ P i ∧ A i = T} :=
        ⟨0, le_rfl, rfl⟩
      have h1in :
          ContinuousLinearMap.id ℝ ℝ ∈ {T | ∃ i : Fin 2, (0 : ℝ) ∈ P i ∧ A i = T} :=
        ⟨1, le_rfl, rfl⟩
      have hcomb : c • ContinuousLinearMap.id ℝ ℝ =
          (1 - c) • (0 : ℝ →L[ℝ] ℝ) + c • ContinuousLinearMap.id ℝ ℝ := by simp
      rw [hcomb]
      exact convex_convexHull _ _ (subset_convexHull _ _ h0in) (subset_convexHull _ _ h1in)
        (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel _ _)
    · simp only [hy, ↓reduceIte, mem_singleton_iff] at hT
      rw [hT]
      exact subset_convexHull _ _ ⟨(1 : Fin 2), hy.le, rfl⟩

end ConcreteStronglySemismooth

/-! ### Section 3: Qi–Sun Local Q-Superlinear Convergence -/

section LocalNewton

/-- **Qi–Sun (1993) Local Q-Superlinear Convergence of Semismooth Newton**:
If `F xStar = 0`, `F` is semismooth at `xStar` with respect to `𝓜`, and every `M ∈ 𝓜 y` for
`y` near `xStar` is invertible with uniformly bounded inverse `‖M⁻¹‖ ≤ C`, then there
exists `δ > 0` such that every semismooth Newton sequence starting in `Metric.ball xStar δ`
stays in `Metric.ball xStar δ`, converges to `xStar`, and converges Q-superlinearly. -/
public theorem semismoothNewton_local_superlinear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {xStar : E}
    (hFx : F xStar = 0) (hFss : IsSemismoothWrtAt F 𝓜 xStar)
    {C r₀ : ℝ} (hC : 0 < C) (hr₀ : 0 < r₀)
    (hinv : ∀ y ∈ Metric.ball xStar r₀, ∀ M ∈ 𝓜 y,
      ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = M ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C) :
    ∃ δ > 0, ∀ (x : ℕ → E) (M : ℕ → E →L[ℝ] E),
      x 0 ∈ Metric.ball xStar δ →
      (∀ k, M k ∈ 𝓜 (x k) ∧ (M k) (x (k + 1) - x k) = -F (x k)) →
      (∀ k, x k ∈ Metric.ball xStar δ) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ ε * ‖x k - xStar‖) := by
  have hstep_bound : ∀ {y y' : E} {M : E →L[ℝ] E} {η : ℝ}, 0 ≤ η →
      y ∈ Metric.ball xStar r₀ → M ∈ 𝓜 y → M (y' - y) = -F y →
      ‖F y - F xStar - M (y - xStar)‖ ≤ η * ‖y - xStar‖ →
      ‖y' - xStar‖ ≤ C * η * ‖y - xStar‖ := by
    intro y y' M η _ hy hM hnewton hrem
    obtain ⟨e, he_coe, he_symm⟩ := hinv y hy M hM
    have hstep1 : e (y' - y) = -F y := by
      have hrew : (e : E →L[ℝ] E) (y' - y) = -F y := by rw [he_coe]; exact hnewton
      exact hrew
    have hstep2 : y' - y = e.symm (-F y) := by
      have := congrArg e.symm hstep1
      simpa using this
    have hdiff : y' - xStar = -e.symm (F y - F xStar - M (y - xStar)) := by
      have h1 : y' - xStar = (y - xStar) - e.symm (F y) := by
        rw [show y' - xStar = (y - xStar) + (y' - y) by abel, hstep2, map_neg]
        abel
      have h2 : e.symm (M (y - xStar)) = y - xStar := by
        have hrew : (e : E →L[ℝ] E) (y - xStar) = M (y - xStar) := by rw [he_coe]
        rw [← hrew]
        exact e.symm_apply_apply (y - xStar)
      rw [h1, hFx, sub_zero, map_sub, h2]
      abel
    rw [hdiff, norm_neg]
    calc ‖e.symm (F y - F xStar - M (y - xStar))‖
        ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖F y - F xStar - M (y - xStar)‖ :=
          (e.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ C * (η * ‖y - xStar‖) := mul_le_mul he_symm hrem (norm_nonneg _) hC.le
      _ = C * η * ‖y - xStar‖ := by ring
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhds_iff.1 (hFss.2.2.2 (1 / (2 * C)) (by positivity))
  let δ : ℝ := min r₀ r₁
  have hδ : 0 < δ := lt_min hr₀ hr₁
  refine ⟨δ, hδ, fun x M hx0 hiter ↦ ?_⟩
  have hhalf (k : ℕ) :
      x k ∈ Metric.ball xStar δ ∧
        ‖x (k + 1) - xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - xStar‖ := by
    induction k with
    | zero =>
      refine ⟨hx0, ?_⟩
      have hx0_r₀ : x 0 ∈ Metric.ball xStar r₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hx0
      have hh0_r₁ : x 0 - xStar ∈ Metric.ball (0 : E) r₁ := by
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
        exact (Metric.mem_ball.1 hx0).trans_le (min_le_right _ _)
      have hrem0 : ‖F (x 0) - F xStar - M 0 (x 0 - xStar)‖ ≤
          (1 / (2 * C)) * ‖x 0 - xStar‖ := by
        have h := hball₁ hh0_r₁ (M 0) (by simpa [add_sub_cancel] using (hiter 0).1)
        simpa [add_sub_cancel] using h
      have hbd := hstep_bound (by positivity) hx0_r₀ (hiter 0).1 (hiter 0).2 hrem0
      rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp [hC.ne']] at hbd
      exact hbd
    | succ k ih =>
      have hk1 : x (k + 1) ∈ Metric.ball xStar δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hk_norm : ‖x k - xStar‖ < δ := by
          simpa [dist_eq_norm] using Metric.mem_ball.1 ih.1
        calc ‖x (k + 1) - xStar‖
            ≤ (1 / 2 : ℝ) * ‖x k - xStar‖ := ih.2
          _ ≤ ‖x k - xStar‖ := by linarith [norm_nonneg (x k - xStar)]
          _ < δ := hk_norm
      refine ⟨hk1, ?_⟩
      have hk1_r₀ : x (k + 1) ∈ Metric.ball xStar r₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hk1
      have hh1_r₁ : x (k + 1) - xStar ∈ Metric.ball (0 : E) r₁ := by
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
        exact (Metric.mem_ball.1 hk1).trans_le (min_le_right _ _)
      have hrem1 : ‖F (x (k + 1)) - F xStar - M (k + 1) (x (k + 1) - xStar)‖ ≤
          (1 / (2 * C)) * ‖x (k + 1) - xStar‖ := by
        have h := hball₁ hh1_r₁ (M (k + 1))
          (by simpa [add_sub_cancel] using (hiter (k + 1)).1)
        simpa [add_sub_cancel] using h
      have hbd := hstep_bound (by positivity) hk1_r₀ (hiter (k + 1)).1 (hiter (k + 1)).2 hrem1
      rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp [hC.ne']] at hbd
      exact hbd
  have hball_all : ∀ k, x k ∈ Metric.ball xStar δ := fun k ↦ (hhalf k).1
  have hgeom : ∀ k, ‖x k - xStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖x 0 - xStar‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖x (k + 1) - xStar‖
          ≤ (1 / 2 : ℝ) * ‖x k - xStar‖ := (hhalf k).2
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x 0 - xStar‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x 0 - xStar‖ := by ring
  have hlim : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hgeom ?_
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using hpow.mul_const ‖x 0 - xStar‖
  refine ⟨hball_all, hlim, fun ε hε ↦ ?_⟩
  obtain ⟨rε, hrε, hballε⟩ :=
    Metric.mem_nhds_iff.1 (hFss.2.2.2 (ε / C) (div_pos hε hC))
  have hev : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar (min r₀ rε) :=
    hlim.eventually (Metric.ball_mem_nhds xStar (lt_min hr₀ hrε))
  refine hev.mono fun k hk ↦ ?_
  have hk_r₀ : x k ∈ Metric.ball xStar r₀ := Metric.ball_subset_ball (min_le_left _ _) hk
  have hh_rε : x k - xStar ∈ Metric.ball (0 : E) rε := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hk).trans_le (min_le_right _ _)
  have hrem : ‖F (x k) - F xStar - M k (x k - xStar)‖ ≤ (ε / C) * ‖x k - xStar‖ := by
    have h := hballε hh_rε (M k) (by simpa [add_sub_cancel] using (hiter k).1)
    simpa [add_sub_cancel] using h
  have hbd := hstep_bound (div_pos hε hC).le hk_r₀ (hiter k).1 (hiter k).2 hrem
  rw [show C * (ε / C) = ε by field_simp [hC.ne']] at hbd
  exact hbd

end LocalNewton

end Optimization
