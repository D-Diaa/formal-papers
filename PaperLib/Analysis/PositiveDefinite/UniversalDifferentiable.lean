/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

import PaperLib.Analysis.Bochner.PolyaCriterion
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentiability of Scalar RKHS Functions on Normed Spaces and Manifolds

Steinwart–Christmann Lemma 4.34 and Corollary 4.36 on arbitrary real normed spaces (without
finite-dimensionality or completeness assumptions on the domain) and boundaryless $C^2$ manifolds,
plus Gaussian positive and Ornstein–Uhlenbeck/Laplace diagonal sharpness witnesses.

## Main declarations

* `RKHS.kerFDeriv`, `RKHS.contDiffOn_kerFun_one`, `RKHS.contDiffOn_of_contDiffOn_kernel`,
  `RKHS.inner_kerFDeriv_eq_fderiv_on`, `RKHS.inner_kerFDeriv_kerFDeriv_eq_on`,
  `RKHS.abs_fderiv_le_norm_mul_sqrt_inner_kerFDeriv_on`, `RKHS.contDiff_kerFun_one`,
  `RKHS.contDiff_of_contDiff_kernel`, `RKHS.inner_kerFDeriv_eq_fderiv`,
  `RKHS.inner_kerFDeriv_kerFDeriv_eq`, `RKHS.abs_fderiv_le_norm_mul_sqrt_inner_kerFDeriv`.
* `RKHS.kerDeriv`, `RKHS.contMDiff_kerFun_one`, `RKHS.contMDiff_of_contMDiff_kernel`,
  `RKHS.inner_kerDeriv_eq_mvfderiv`, `RKHS.inner_kerDeriv_eq_mfderiv`,
  `RKHS.inner_kerDeriv_kerDeriv_eq`, `RKHS.abs_mvfderiv_le_norm_mul_sqrt_inner_kerDeriv`,
  `RKHS.continuous_kerDeriv_of_continuous`, `RKHS.continuous_kerDeriv_of_contMDiff`.
* `RKHS.unitGaussianKernel`, `RKHS.posSemidef_unitGaussianKernel`, `RKHS.GaussianSpace`,
  `RKHS.contDiff_of_gaussianSpace`, `RKHS.inner_kerFDeriv_gaussianSpace_zero`,
  `RKHS.kerFDeriv_gaussianSpace_ne_zero`, `RKHS.nontrivial_gaussianSpace`.
* `RKHS.laplaceKernel`, `RKHS.posSemidef_laplaceKernel`, `RKHS.LaplaceSpace`,
  `RKHS.continuous_of_laplaceSpace`, `RKHS.not_differentiableAt_kerFun_laplaceSpace`,
  `RKHS.not_differentiableAt_kernel_laplaceSpace_diag`, `RKHS.not_contDiffOn_kernel_laplaceSpace`.
-/

public section

open Filter InnerProductSpace Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace RKHS

private lemma inner_kerFun_one {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (f : H) (x : X) : ⟪f, kerFun H x 1⟫_ℝ = f x := by
  simp [inner_kerFun]

private lemma inner_kerFun_one_kerFun_one {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    ⟪kerFun H x 1, kerFun H y 1⟫_ℝ = kernel H x y 1 := by
  rw [kerFun_inner, RCLike.inner_apply, RCLike.conj_to_real, mul_one, kerFun_apply]

/-! ### 1. Normed-space $C^2$ kernel theorem -/

section KerFDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H E ℝ]

/-- Directional Fréchet derivative `kerFDeriv H x v = fderiv ℝ (fun y ↦ kerFun H y 1) x v` of the
scalar reproducing kernel feature map on a real normed space `E`. -/
noncomputable def kerFDeriv (x v : E) : H := fderiv ℝ (fun y ↦ kerFun H y 1) x v

/-- Unfolding formula for `RKHS.kerFDeriv`. -/
theorem kerFDeriv_def (x v : E) : kerFDeriv H x v = fderiv ℝ (fun y ↦ kerFun H y 1) x v := by rfl

@[simp] theorem kerFDeriv_add (x v w : E) :
    kerFDeriv H x (v + w) = kerFDeriv H x v + kerFDeriv H x w := by
  simp only [kerFDeriv_def, map_add]

@[simp] theorem kerFDeriv_smul (x : E) (c : ℝ) (v : E) :
    kerFDeriv H x (c • v) = c • kerFDeriv H x v := by
  simp only [kerFDeriv_def, map_smul]

@[simp] theorem kerFDeriv_zero (x : E) : kerFDeriv H x 0 = 0 := by
  simp only [kerFDeriv_def, map_zero]
end KerFDeriv

private noncomputable def mixedKernelFDeriv (H : Type*) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H E ℝ] (a b : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) a) b

section NormedSpaceC2
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]

private lemma mixedKernelFDeriv_def (a b : E) :
    mixedKernelFDeriv H a b = fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) a) b := rfl

private lemma norm_smul_lt_of_abs_lt {δ M t : ℝ} (hM : 0 < M) (ht : |t| < δ / M)
    {w : E} (hw : ‖w‖ ≤ M) : ‖t • w‖ < δ := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |t| * ‖w‖ ≤ |t| * M := by gcongr
    _ < (δ / M) * M := mul_lt_mul_of_pos_right ht hM
    _ = δ := div_mul_cancel₀ δ hM.ne'

private lemma eventually_ne_zero_norm_smul_lt {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {w : E} (hw : ‖w‖ ≤ M) : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ ‖t • w‖ < δ := by
  filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℝ)
    (Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hM))] with t ⟨htn, htb⟩
  exact ⟨by simpa using htn,
    norm_smul_lt_of_abs_lt (M := M) hM (by simpa [Metric.mem_ball, dist_eq_norm] using htb) hw⟩

private lemma scaled_kerFun_diff_inner_sub_le (x : E) {δ ε' : ℝ}
    (hbd : ∀ h₁ h₂ : E, ‖h₁‖ < δ → ‖h₂‖ < δ →
      |⟪kerFun H (x + h₁) 1 - kerFun H x 1, kerFun H (x + h₂) 1 - kerFun H x 1⟫_ℝ -
        mixedKernelFDeriv H x x h₂ h₁| ≤ ε' * ‖h₁‖ * ‖h₂‖)
    {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) {u w : E} (hu : ‖t • u‖ < δ) (hw : ‖s • w‖ < δ) :
    |⟪t⁻¹ • (kerFun H (x + t • u) 1 - kerFun H x 1),
        s⁻¹ • (kerFun H (x + s • w) 1 - kerFun H x 1)⟫_ℝ - mixedKernelFDeriv H x x w u| ≤
      ε' * ‖u‖ * ‖w‖ := by
  have heq : ⟪t⁻¹ • (kerFun H (x + t • u) 1 - kerFun H x 1),
        s⁻¹ • (kerFun H (x + s • w) 1 - kerFun H x 1)⟫_ℝ - mixedKernelFDeriv H x x w u =
      t⁻¹ * s⁻¹ * (⟪kerFun H (x + t • u) 1 - kerFun H x 1,
        kerFun H (x + s • w) 1 - kerFun H x 1⟫_ℝ - mixedKernelFDeriv H x x (s • w) (t • u)) := by
    simp only [inner_smul_left, inner_smul_right, map_smul, smul_apply, smul_eq_mul,
      RCLike.conj_to_real]; field_simp [ht, hs]
  rw [heq, abs_mul, abs_mul, abs_inv, abs_inv]
  calc |t|⁻¹ * |s|⁻¹ * |⟪kerFun H (x + t • u) 1 - kerFun H x 1,
        kerFun H (x + s • w) 1 - kerFun H x 1⟫_ℝ - mixedKernelFDeriv H x x (s • w) (t • u)|
      ≤ |t|⁻¹ * |s|⁻¹ * (ε' * ‖t • u‖ * ‖s • w‖) := by gcongr; exact hbd (t • u) (s • w) hu hw
    _ = ε' * ‖u‖ * ‖w‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        field_simp [abs_ne_zero.mpr ht, abs_ne_zero.mpr hs]

section Helpers
variable {U : Set E} (hU : IsOpen U)
  (hk : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1) (U ×ˢ U))
include hU hk

private lemma contDiffOn_fderiv_left_one :
    ContDiffOn ℝ 1 (fun p : E × E ↦ fderiv ℝ (fun x' ↦ kernel H x' p.2 1) p.1) (U ×ˢ U) := by
  have h12 : (1 : ℕ∞ω) + 1 = 2 := by norm_num
  exact (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry fun x y : E ↦ kernel H x y 1)
    (U ×ˢ U) from h12.symm ▸ hk).fderiv_left hU

private lemma continuousOn_mixedKernelFDeriv :
    ContinuousOn (Function.uncurry (mixedKernelFDeriv H)) (U ×ˢ U) := by
  have h01 : (0 : ℕ∞ω) + 1 = 1 := zero_add 1
  exact (show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (Function.uncurry fun a b : E ↦
    fderiv ℝ (fun x' ↦ kernel H x' b 1) a) (U ×ˢ U) from
      h01.symm ▸ contDiffOn_fderiv_left_one hU hk).fderiv_right hU |>.continuousOn

private lemma differentiableAt_kernel_left {a b : E} (ha : a ∈ U) (hb : b ∈ U) :
    DifferentiableAt ℝ (fun x' ↦ kernel H x' b 1) a :=
  (((hk.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ ⟨hx, hb⟩) a ha).contDiffAt
    (hU.mem_nhds ha)).differentiableAt (by norm_num)

private lemma differentiableAt_fderiv_left_right {a b : E} (ha : a ∈ U) (hb : b ∈ U) :
    DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) a) b :=
  ((((contDiffOn_fderiv_left_one hU hk).comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hy ↦ ⟨ha, hy⟩) b hb).contDiffAt (hU.mem_nhds hb)).differentiableAt one_ne_zero

private lemma inner_kerFun_diff_sub_le {x : E} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball x δ ⊆ U ∧ ∀ h₁ h₂ : E, ‖h₁‖ < δ → ‖h₂‖ < δ →
      |⟪kerFun H (x + h₁) 1 - kerFun H x 1, kerFun H (x + h₂) 1 - kerFun H x 1⟫_ℝ -
        mixedKernelFDeriv H x x h₂ h₁| ≤ ε * ‖h₁‖ * ‖h₂‖ := by
  have hG_ca : ContinuousAt (Function.uncurry (mixedKernelFDeriv H)) (x, x) :=
    (continuousOn_mixedKernelFDeriv hU hk).continuousAt ((hU.prod hU).mem_nhds ⟨hx, hx⟩)
  obtain ⟨δ₁, hδ₁, hUx⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨δ₂, hδ₂, hGball⟩ := Metric.continuousAt_iff.mp hG_ca ε hε
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ_U : Metric.ball x δ ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hUx
  refine ⟨δ, hδ, hδ_U, fun h₁ h₂ hh₁ hh₂ ↦ ?_⟩
  have hx_m : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hx1 : x + h₁ ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh₁
  have hx2 : x + h₂ ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh₂
  have hG_bd (a b : E) (ha : a ∈ Metric.ball x δ) (hb : b ∈ Metric.ball x δ) :
      ‖mixedKernelFDeriv H a b - mixedKernelFDeriv H x x‖ ≤ ε := by
    have hd := hGball (show dist (a, b) (x, x) < δ₂ from max_lt
      ((Metric.mem_ball.mp ha).trans_le (min_le_right _ _))
      ((Metric.mem_ball.mp hb).trans_le (min_le_right _ _)))
    rw [dist_eq_norm] at hd; exact hd.le
  have hF_bd (a : E) (ha : a ∈ Metric.ball x δ) :
      ‖fderiv ℝ (fun x' ↦ kernel H x' (x + h₂) 1) a -
        fderiv ℝ (fun x' ↦ kernel H x' x 1) a - mixedKernelFDeriv H x x h₂‖ ≤ ε * ‖h₂‖ := by
    have hm := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le'
      (fun b hb ↦ differentiableAt_fderiv_left_right hU hk (hδ_U ha) (hδ_U hb))
      (fun b hb ↦ hG_bd a b ha hb) hx_m hx2
    rw [add_sub_cancel_left] at hm; exact hm
  let g : E → ℝ := fun x' ↦ kernel H x' (x + h₂) 1 - kernel H x' x 1
  have hmvt := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le' (f := g) (fun a ha ↦
    (differentiableAt_kernel_left hU hk (hδ_U ha) (hδ_U hx2)).sub
      (differentiableAt_kernel_left hU hk (hδ_U ha) (hδ_U hx_m)))
    (fun a ha ↦ by
      change ‖fderiv ℝ (fun x' ↦ kernel H x' (x + h₂) 1 - kernel H x' x 1) a -
        mixedKernelFDeriv H x x h₂‖ ≤ ε * ‖h₂‖
      rw [fderiv_fun_sub (differentiableAt_kernel_left hU hk (hδ_U ha) (hδ_U hx2))
        (differentiableAt_kernel_left hU hk (hδ_U ha) (hδ_U hx_m))]
      exact hF_bd a ha) hx_m hx1
  dsimp [g] at hmvt; rw [add_sub_cancel_left] at hmvt
  have hid : ⟪kerFun H (x + h₁) 1 - kerFun H x 1, kerFun H (x + h₂) 1 - kerFun H x 1⟫_ℝ =
      (kernel H (x + h₁) (x + h₂) 1 - kernel H (x + h₁) x 1) -
        (kernel H x (x + h₂) 1 - kernel H x x 1) := by
    simp only [inner_sub_left, inner_sub_right, inner_kerFun_one_kerFun_one]; ring
  rw [hid, ← Real.norm_eq_abs]; exact hmvt.trans_eq (by ring)

private lemma exists_tendsto_dir_kerFun {x : E} (hx : x ∈ U) (v : E) :
    ∃ L : H, Tendsto (fun t : ℝ ↦ t⁻¹ • (kerFun H (x + t • v) 1 - kerFun H x 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  let D : ℝ → H := fun t ↦ t⁻¹ • (kerFun H (x + t • v) 1 - kerFun H x 1)
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
  let M := ‖v‖ + 1
  have hM : 0 < M := by positivity
  let ε' := (ε / (3 * M)) ^ 2
  obtain ⟨δ, hδ, _, hbd⟩ := inner_kerFun_diff_sub_le hU hk hx (by positivity : 0 < ε')
  refine ⟨D '' (({0}ᶜ : Set ℝ) ∩ Metric.ball (0 : ℝ) (δ / M)),
    Filter.image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hM))),
    ?_⟩
  rintro _ ⟨t, ⟨htn, htb⟩, rfl⟩ _ ⟨s, ⟨hsn, hsb⟩, rfl⟩
  have htn' : t ≠ 0 := by simpa using htn
  have hsn' : s ≠ 0 := by simpa using hsn
  have ht_n := norm_smul_lt_of_abs_lt (M := M) (w := v) hM
    (by simpa [Metric.mem_ball, dist_eq_norm] using htb) (by dsimp [M]; linarith)
  have hs_n := norm_smul_lt_of_abs_lt (M := M) (w := v) hM
    (by simpa [Metric.mem_ball, dist_eq_norm] using hsb) (by dsimp [M]; linarith)
  have htt := scaled_kerFun_diff_inner_sub_le (H := H) x hbd htn' htn' ht_n ht_n
  have hts := scaled_kerFun_diff_inner_sub_le (H := H) x hbd htn' hsn' ht_n hs_n
  have hss := scaled_kerFun_diff_inner_sub_le (H := H) x hbd hsn' hsn' hs_n hs_n
  have hsq : ‖D t - D s‖ ^ 2 ≤ 4 * ε' * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (D t), ← real_inner_self_eq_norm_sq (D s)]
    rw [show ε' * ‖v‖ * ‖v‖ = ε' * ‖v‖ ^ 2 by ring] at htt hts hss
    linarith [(abs_le.mp htt).2, (abs_le.mp hts).1, (abs_le.mp hss).2]
  have hlt : 4 * ε' * ‖v‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖v‖ ^ 2 ≤ M ^ 2 := by dsimp [M]; nlinarith [norm_nonneg v]
    have h2 : 4 * ε' * ‖v‖ ^ 2 ≤ 4 / 9 * ε ^ 2 :=
      (by gcongr : 4 * ε' * ‖v‖ ^ 2 ≤ 4 * ε' * M ^ 2).trans_eq (by dsimp [ε']; field_simp; ring)
    nlinarith [sq_nonneg ε]
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (hsq.trans_lt hlt)

private noncomputable def dirKerLim {x : E} (hx : x ∈ U) (v : E) : H :=
  Classical.choose (exists_tendsto_dir_kerFun hU hk hx v)

private lemma tendsto_dirKerLim {x : E} (hx : x ∈ U) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (kerFun H (x + t • v) 1 - kerFun H x 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (dirKerLim hU hk hx v)) :=
  Classical.choose_spec (exists_tendsto_dir_kerFun hU hk hx v)

private lemma norm_sq_dirKerLim {x : E} (hx : x ∈ U) (v : E) :
    ‖dirKerLim hU hk hx v‖ ^ 2 = mixedKernelFDeriv H x x v v := by
  let Φ : E → H := fun y ↦ kerFun H y 1; refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]; have hv1 : (0 : ℝ) < ‖v‖ ^ 2 + 1 := by positivity
  obtain ⟨δ, hδ, _, hbd⟩ := inner_kerFun_diff_sub_le hU hk hx (div_pos hε hv1)
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |⟪t⁻¹ • (Φ (x + t • v) - Φ x),
      t⁻¹ • (Φ (x + t • v) - Φ x)⟫_ℝ - mixedKernelFDeriv H x x v v| ≤
        ε / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 := by
    filter_upwards [eventually_ne_zero_norm_smul_lt hδ (M := ‖v‖ + 1) (by positivity)
      (by linarith)] with t ⟨htn, ht_n⟩
    simpa [mul_assoc, sq] using scaled_kerFun_diff_inner_sub_le (H := H) x hbd htn htn ht_n ht_n
  have htend : Tendsto (fun t : ℝ ↦ |⟪t⁻¹ • (Φ (x + t • v) - Φ x),
      t⁻¹ • (Φ (x + t • v) - Φ x)⟫_ℝ - mixedKernelFDeriv H x x v v|) (𝓝[≠] (0 : ℝ))
      (𝓝 |‖dirKerLim hU hk hx v‖ ^ 2 - mixedKernelFDeriv H x x v v|) := by
    have h1 := (tendsto_dirKerLim hU hk hx v).inner (𝕜 := ℝ) (tendsto_dirKerLim hU hk hx v)
    rw [real_inner_self_eq_norm_sq] at h1; exact (h1.sub_const _).abs
  exact (le_of_tendsto htend hnear).trans (by
    have hle : ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + 1 := by linarith
    calc ε / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 ≤ ε / (‖v‖ ^ 2 + 1) * (‖v‖ ^ 2 + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε hv1.ne')

private lemma dirKerLim_add {x : E} (hx : x ∈ U) (v₁ v₂ : E) :
    dirKerLim hU hk hx (v₁ + v₂) = dirKerLim hU hk hx v₁ + dirKerLim hU hk hx v₂ := by
  let Φ : E → H := fun y ↦ kerFun H y 1; let G := mixedKernelFDeriv H x x
  rw [← sub_eq_zero, ← norm_eq_zero]; refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let M := ‖v₁‖ + ‖v₂‖ + 1
  have hM : 0 < M := by positivity
  let ε' := ε ^ 2 / (16 * M ^ 2)
  obtain ⟨δ, hδ, _, hbd⟩ := inner_kerFun_diff_sub_le hU hk hx (by positivity : 0 < ε')
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (Φ (x + t • (v₁ + v₂)) - Φ x) -
      t⁻¹ • (Φ (x + t • v₁) - Φ x) - t⁻¹ • (Φ (x + t • v₂) - Φ x)‖ ^ 2 ≤ ε ^ 2 := by
    filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℝ)
      (Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hM))] with t ⟨htn, htb⟩
    have htn' : t ≠ 0 := by simpa using htn
    have ht_lt : |t| < δ / M := by simpa [Metric.mem_ball, dist_eq_norm] using htb
    have hm12 : ‖v₁ + v₂‖ ≤ M := (norm_add_le v₁ v₂).trans (by dsimp [M]; linarith)
    have hm1 : ‖v₁‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₂]
    have hm2 : ‖v₂‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₁]
    have hterm (u w : E) (hu : ‖u‖ ≤ M) (hw : ‖w‖ ≤ M) :
        |⟪t⁻¹ • (Φ (x + t • u) - Φ x), t⁻¹ • (Φ (x + t • w) - Φ x)⟫_ℝ - G w u| ≤ ε' * M ^ 2 :=
      (scaled_kerFun_diff_inner_sub_le (H := H) x hbd htn' htn'
        (norm_smul_lt_of_abs_lt hM ht_lt hu) (norm_smul_lt_of_abs_lt hM ht_lt hw)).trans
        (by have hle : ε' * ‖u‖ * ‖w‖ ≤ ε' * M * M := by gcongr
            linarith [hle, show ε' * M * M = ε' * M ^ 2 by ring])
    let d12 := t⁻¹ • (Φ (x + t • (v₁ + v₂)) - Φ x)
    let d1 := t⁻¹ • (Φ (x + t • v₁) - Φ x); let d2 := t⁻¹ • (Φ (x + t • v₂) - Φ x)
    have hbilin : G (v₁ + v₂) (v₁ + v₂) + G v₁ v₁ + G v₂ v₂ - (G v₁ (v₁ + v₂) + G (v₁ + v₂) v₁) -
        (G v₂ (v₁ + v₂) + G (v₁ + v₂) v₂) + (G v₂ v₁ + G v₁ v₂) = 0 := by
      simp only [map_add, add_apply]; ring
    have hnorm_id : ‖d12 - d1 - d2‖ ^ 2 = (⟪d12, d12⟫_ℝ - G (v₁ + v₂) (v₁ + v₂)) +
        (⟪d1, d1⟫_ℝ - G v₁ v₁) + (⟪d2, d2⟫_ℝ - G v₂ v₂) - ((⟪d12, d1⟫_ℝ - G v₁ (v₁ + v₂)) +
        (⟪d1, d12⟫_ℝ - G (v₁ + v₂) v₁)) - ((⟪d12, d2⟫_ℝ - G v₂ (v₁ + v₂)) +
        (⟪d2, d12⟫_ℝ - G (v₁ + v₂) v₂)) + ((⟪d1, d2⟫_ℝ - G v₂ v₁) + (⟪d2, d1⟫_ℝ - G v₁ v₂)) := by
      have h1 := real_inner_comm d12 d1; have h2 := real_inner_comm d12 d2
      have h3 := real_inner_comm d1 d2
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
      linarith [hbilin, h1, h2, h3]
    have hle9 : ‖d12 - d1 - d2‖ ^ 2 ≤ 9 * (ε' * M ^ 2) := by
      rw [hnorm_id]
      linarith [(abs_le.mp (hterm (v₁ + v₂) (v₁ + v₂) hm12 hm12)).2,
        (abs_le.mp (hterm v₁ v₁ hm1 hm1)).2, (abs_le.mp (hterm v₂ v₂ hm2 hm2)).2,
        (abs_le.mp (hterm (v₁ + v₂) v₁ hm12 hm1)).1, (abs_le.mp (hterm v₁ (v₁ + v₂) hm1 hm12)).1,
        (abs_le.mp (hterm (v₁ + v₂) v₂ hm12 hm2)).1, (abs_le.mp (hterm v₂ (v₁ + v₂) hm2 hm12)).1,
        (abs_le.mp (hterm v₁ v₂ hm1 hm2)).2, (abs_le.mp (hterm v₂ v₁ hm2 hm1)).2]
    calc ‖d12 - d1 - d2‖ ^ 2 ≤ 9 * (ε' * M ^ 2) := hle9
      _ = 9 / 16 * ε ^ 2 := by dsimp [ε']; field_simp
      _ ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have htend := (((tendsto_dirKerLim hU hk hx (v₁ + v₂)).sub
    (tendsto_dirKerLim hU hk hx v₁)).sub (tendsto_dirKerLim hU hk hx v₂)).norm.pow 2
  rw [sub_add_eq_sub_sub, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_le_sqrt (le_of_tendsto htend hnear)

private lemma dirKerLim_smul {x : E} (hx : x ∈ U) (c : ℝ) (v : E) :
    dirKerLim hU hk hx (c • v) = c • dirKerLim hU hk hx v := by
  let Φ : E → H := fun y ↦ kerFun H y 1
  rcases eq_or_ne c 0 with rfl | hc
  · have h0' : (fun t : ℝ ↦ t⁻¹ • (Φ (x + t • (0 : E)) - Φ x)) = fun _ ↦ 0 := by funext t; simp
    simp only [zero_smul]
    exact tendsto_nhds_unique (tendsto_dirKerLim hU hk hx 0) (h0'.symm ▸ tendsto_const_nhds)
  · have hcont : Continuous (fun t : ℝ ↦ t * c) := by fun_prop
    have ht_mul : Tendsto (fun t : ℝ ↦ t * c) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun t : ℝ ↦ t * c) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_mul, by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero ht hc⟩
    have hlim := ((tendsto_dirKerLim hU hk hx v).comp hcomp).const_smul c
    have heq : (fun t : ℝ ↦ t⁻¹ • (Φ (x + t • (c • v)) - Φ x)) =
        fun t : ℝ ↦ c • ((t * c)⁻¹ • (Φ (x + (t * c) • v) - Φ x)) := by
      funext t; rw [smul_smul, smul_smul, mul_inv, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
    exact tendsto_nhds_unique (tendsto_dirKerLim hU hk hx (c • v)) (heq.symm ▸ hlim)

private noncomputable def dirKerCLM {x : E} (hx : x ∈ U) : E →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := dirKerLim hU hk hx
      map_add' := dirKerLim_add hU hk hx
      map_smul' := dirKerLim_smul hU hk hx }
    √‖mixedKernelFDeriv H x x‖ fun v ↦ by
    have h1 : ‖dirKerLim hU hk hx v‖ ^ 2 ≤ ‖mixedKernelFDeriv H x x‖ * ‖v‖ ^ 2 := by
      rw [norm_sq_dirKerLim]
      calc mixedKernelFDeriv H x x v v ≤ |mixedKernelFDeriv H x x v v| := le_abs_self _
        _ = ‖mixedKernelFDeriv H x x v v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖mixedKernelFDeriv H x x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖mixedKernelFDeriv H x x‖ * ‖v‖) * ‖v‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖mixedKernelFDeriv H x x‖ * ‖v‖ ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
      (norm_nonneg v)), mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h1

private lemma hasFDerivAt_kerFun_one_of_contDiffOn {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ kerFun H y 1) (dirKerCLM hU hk hx) x := by
  let Φ : E → H := fun y ↦ kerFun H y 1
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε; let ε' := (ε / 2) ^ 2
  obtain ⟨δ, hδ, _, hbd⟩ := inner_kerFun_diff_sub_le hU hk hx (by positivity : 0 < ε')
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hh' : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have h1 := hbd h h hh' hh'
  have hcross : |⟪Φ (x + h) - Φ x, dirKerLim hU hk hx h⟫_ℝ - mixedKernelFDeriv H x x h h| ≤
      ε' * ‖h‖ ^ 2 := by
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |⟪Φ (x + h) - Φ x, t⁻¹ • (Φ (x + t • h) - Φ x)⟫_ℝ -
        mixedKernelFDeriv H x x h h| ≤ ε' * ‖h‖ ^ 2 := by
      filter_upwards [eventually_ne_zero_norm_smul_lt hδ (M := ‖h‖ + 1) (by positivity)
        (by linarith)] with t ⟨htn, ht_n⟩
      have heq : ⟪Φ (x + h) - Φ x, t⁻¹ • (Φ (x + t • h) - Φ x)⟫_ℝ - mixedKernelFDeriv H x x h h =
          t⁻¹ * (⟪Φ (x + h) - Φ x, Φ (x + t • h) - Φ x⟫_ℝ - mixedKernelFDeriv H x x (t • h) h) := by
        simp only [Φ, inner_smul_right, map_smul, smul_apply, smul_eq_mul]; field_simp [htn]
      rw [heq, abs_mul, abs_inv]
      calc |t|⁻¹ * |⟪Φ (x + h) - Φ x, Φ (x + t • h) - Φ x⟫_ℝ - mixedKernelFDeriv H x x (t • h) h|
          ≤ |t|⁻¹ * (ε' * ‖h‖ * ‖t • h‖) := by gcongr; exact hbd h (t • h) hh' ht_n
        _ = ε' * ‖h‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs]; field_simp [abs_ne_zero.mpr htn]
    exact le_of_tendsto (((tendsto_const_nhds.inner (tendsto_dirKerLim hU hk hx h)).sub_const
      _).abs) hnear
  have hsq : ‖Φ (x + h) - Φ x - dirKerCLM hU hk hx h‖ ^ 2 ≤ 3 * ε' * ‖h‖ ^ 2 := by
    change ‖Φ (x + h) - Φ x - dirKerLim hU hk hx h‖ ^ 2 ≤ _
    rw [norm_sub_sq_real, norm_sq_dirKerLim]
    have h1' : ‖Φ (x + h) - Φ x‖ ^ 2 - mixedKernelFDeriv H x x h h ≤ ε' * ‖h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; exact (abs_le.mp h1).2.trans_eq (by ring)
    linarith [(abs_le.mp hcross).1]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hε.le (norm_nonneg h))]
  refine Real.sqrt_le_sqrt (hsq.trans ?_)
  have h34 : 3 * ε' ≤ ε ^ 2 := by dsimp [ε']; nlinarith [sq_nonneg ε]
  calc 3 * ε' * ‖h‖ ^ 2 ≤ ε ^ 2 * ‖h‖ ^ 2 := by gcongr
    _ = (ε * ‖h‖) ^ 2 := by ring

private lemma inner_dirKerLim_kerFun {x z : E} (hx : x ∈ U) (hz : z ∈ U) (v : E) :
    ⟪dirKerLim hU hk hx v, kerFun H z 1⟫_ℝ = fderiv ℝ (fun x' ↦ kernel H x' z 1) x v := by
  let Φ : E → H := fun y ↦ kerFun H y 1
  have htend := (tendsto_dirKerLim hU hk hx v).inner (𝕜 := ℝ) (tendsto_const_nhds (x := Φ z))
  have hdx : HasFDerivAt (fun x' ↦ kernel H x' z 1) (fderiv ℝ (fun x' ↦ kernel H x' z 1) x)
      (x + (0 : ℝ) • v) := by simpa using (differentiableAt_kernel_left hU hk hx hz).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hderiv : Tendsto (fun t : ℝ ↦ t⁻¹ * (kernel H (x + t • v) z 1 - kernel H x z 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ (fun x' ↦ kernel H x' z 1) x v)) := by
    simpa [slope_def_module, smul_eq_mul, zero_add] using
      (hdx.comp_hasDerivAt 0 hline).tendsto_slope_zero
  have heq : (fun t : ℝ ↦ ⟪t⁻¹ • (Φ (x + t • v) - Φ x), Φ z⟫_ℝ) =
      fun t : ℝ ↦ t⁻¹ * (kernel H (x + t • v) z 1 - kernel H x z 1) := by
    ext t; simp only [Φ, inner_smul_left, inner_sub_left, inner_kerFun_one_kerFun_one,
      RCLike.conj_to_real]
  exact tendsto_nhds_unique htend (heq ▸ hderiv)

private lemma inner_fderiv_kerFun_mixed {x y : E} (hx : x ∈ U) (hy : y ∈ U) (v w : E) :
    ⟪fderiv ℝ (fun y' ↦ kerFun H y' 1) x v, fderiv ℝ (fun y' ↦ kerFun H y' 1) y w⟫_ℝ =
      mixedKernelFDeriv H x y w v := by
  let Φ : E → H := fun y' ↦ kerFun H y' 1
  rw [(hasFDerivAt_kerFun_one_of_contDiffOn hU hk hx).fderiv,
    (hasFDerivAt_kerFun_one_of_contDiffOn hU hk hy).fderiv]
  change ⟪dirKerLim hU hk hx v, dirKerLim hU hk hy w⟫_ℝ = _
  have htend := (tendsto_const_nhds (x := dirKerLim hU hk hx v)).inner (𝕜 := ℝ)
    (tendsto_dirKerLim hU hk hy w)
  have hdy : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ v) ∘
      fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) x)
      (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘
        fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) x) y) (y + (0 : ℝ) • w) := by
    simpa using ((ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp y
      (differentiableAt_fderiv_left_right hU hk hx hy)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hcomp : fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘
      fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) x) y =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (mixedKernelFDeriv H x y) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
      (differentiableAt_fderiv_left_right hU hk hx hy).hasFDerivAt).fderiv
  have hderiv : Tendsto (fun s : ℝ ↦ s⁻¹ * (fderiv ℝ (fun x' ↦ kernel H x' (y + s • w) 1) x v -
      fderiv ℝ (fun x' ↦ kernel H x' y 1) x v)) (𝓝[≠] (0 : ℝ))
      (𝓝 (mixedKernelFDeriv H x y w v)) := by
    simpa [slope_def_module, smul_eq_mul, zero_add, hcomp] using
      (hdy.comp_hasDerivAt 0 hline).tendsto_slope_zero
  have heq : (fun s : ℝ ↦ ⟪dirKerLim hU hk hx v, s⁻¹ • (Φ (y + s • w) - Φ y)⟫_ℝ) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun s : ℝ ↦ s⁻¹ * (fderiv ℝ (fun x' ↦ kernel H x' (y + s • w) 1) x v -
        fderiv ℝ (fun x' ↦ kernel H x' y 1) x v)) := by
    have hc : Continuous (fun s : ℝ ↦ y + s • w) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds hy))] with s hs
    rw [inner_smul_right, inner_sub_right,
      inner_dirKerLim_kerFun hU hk hx hs v, inner_dirKerLim_kerFun hU hk hx hy v]
  exact tendsto_nhds_unique (htend.congr' heq) hderiv

private lemma continuousOn_fderiv_kerFun : ContinuousOn (fderiv ℝ fun y ↦ kerFun H y 1) U := by
  let Φ : E → H := fun y ↦ kerFun H y 1
  intro x hx; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hG_ca : ContinuousAt (Function.uncurry (mixedKernelFDeriv H)) (x, x) :=
    (continuousOn_mixedKernelFDeriv hU hk).continuousAt ((hU.prod hU).mem_nhds ⟨hx, hx⟩)
  obtain ⟨δ, hδ, hGball⟩ := Metric.continuousAt_iff.mp hG_ca (ε ^ 2 / 4) (by positivity)
  have hG_bd (a b : E) (ha : dist a x < δ) (hb : dist b x < δ) :
      ‖mixedKernelFDeriv H a b - mixedKernelFDeriv H x x‖ < ε ^ 2 / 4 := by
    have hd : dist (Function.uncurry (mixedKernelFDeriv H) (a, b))
        (Function.uncurry (mixedKernelFDeriv H) (x, x)) < ε ^ 2 / 4 := hGball (max_lt ha hb)
    change dist (mixedKernelFDeriv H a b) (mixedKernelFDeriv H x x) < ε ^ 2 / 4 at hd
    rwa [dist_eq_norm] at hd
  refine ⟨δ, hδ, fun y hyU hy ↦ ?_⟩
  have hG1 := hG_bd y y hy hy; have hG2 := hG_bd y x hy (by simpa [dist_self] using hδ)
  have hG3 := hG_bd x y (by simpa [dist_self] using hδ) hy
  have hsum_lt : ‖mixedKernelFDeriv H y y - mixedKernelFDeriv H x x‖ +
      ‖mixedKernelFDeriv H y x - mixedKernelFDeriv H x x‖ +
      ‖mixedKernelFDeriv H x y - mixedKernelFDeriv H x x‖ < ε ^ 2 := by linarith [sq_nonneg ε]
  have hbound : ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤
      √(‖mixedKernelFDeriv H y y - mixedKernelFDeriv H x x‖ +
        ‖mixedKernelFDeriv H y x - mixedKernelFDeriv H x x‖ +
        ‖mixedKernelFDeriv H x y - mixedKernelFDeriv H x x‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hbilin (A : E →L[ℝ] (E →L[ℝ] ℝ)) : |A v v| ≤ ‖A‖ * ‖v‖ ^ 2 := by
      calc |A v v| = ‖A v v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖A v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖A‖ * ‖v‖ ^ 2 := by ring
    have hsq : ‖(fderiv ℝ Φ y - fderiv ℝ Φ x) v‖ ^ 2 ≤
        (‖mixedKernelFDeriv H y y - mixedKernelFDeriv H x x‖ +
          ‖mixedKernelFDeriv H y x - mixedKernelFDeriv H x x‖ +
          ‖mixedKernelFDeriv H x y - mixedKernelFDeriv H x x‖) * ‖v‖ ^ 2 := by
      rw [sub_apply, norm_sub_sq_real]
      have hcomm := real_inner_comm (fderiv ℝ Φ x v) (fderiv ℝ Φ y v)
      have h1 := inner_fderiv_kerFun_mixed hU hk hyU hyU v v
      have h2 := inner_fderiv_kerFun_mixed hU hk hyU hx v v
      have h3 := inner_fderiv_kerFun_mixed hU hk hx hyU v v
      have h4 := inner_fderiv_kerFun_mixed hU hk hx hx v v
      have hrew : ‖fderiv ℝ Φ y v‖ ^ 2 - 2 * ⟪fderiv ℝ Φ y v, fderiv ℝ Φ x v⟫_ℝ +
            ‖fderiv ℝ Φ x v‖ ^ 2 = (mixedKernelFDeriv H y y - mixedKernelFDeriv H x x) v v -
          (mixedKernelFDeriv H y x - mixedKernelFDeriv H x x) v v -
          (mixedKernelFDeriv H x y - mixedKernelFDeriv H x x) v v := by
        simp only [sub_apply]
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (fderiv ℝ Φ x v)]
        linarith [hcomm, h1, h2, h3, h4]
      rw [hrew]
      linarith [(abs_le.mp (hbilin (mixedKernelFDeriv H y y - mixedKernelFDeriv H x x))).2,
        (abs_le.mp (hbilin (mixedKernelFDeriv H y x - mixedKernelFDeriv H x x))).1,
        (abs_le.mp (hbilin (mixedKernelFDeriv H x y - mixedKernelFDeriv H x x))).1]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
      (norm_nonneg v)), mul_pow, Real.sq_sqrt (by positivity)]
    exact Real.sqrt_le_sqrt hsq
  rw [dist_eq_norm, ← Real.sqrt_sq hε.le]
  exact hbound.trans_lt (Real.sqrt_lt_sqrt (by positivity) hsum_lt)
end Helpers

/-- **Steinwart–Christmann Lemma 4.34 (normed-space feature regularity on open sets)**: if
`(x, y) ↦ kernel H x y 1` is `C²` on `U ×ˢ U` for open `U ⊆ E` in an arbitrary real normed space
`E`, then `x ↦ kerFun H x 1` is `C¹` on `U`. -/
theorem contDiffOn_kerFun_one {U : Set E} (hU : IsOpen U)
    (hk : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1) (U ×ˢ U)) :
    ContDiffOn ℝ 1 (fun x : E ↦ kerFun H x 1) U := by
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦
    (hasFDerivAt_kerFun_one_of_contDiffOn hU hk hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]; exact continuousOn_fderiv_kerFun hU hk

/-- Fréchet differentiability of `x ↦ kerFun H x 1` on `U` when `kernel H` is `C²` on `U ×ˢ U`. -/
theorem differentiableAt_kerFun_one_of_contDiffOn {U : Set E} (hU : IsOpen U)
    (hk : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1) (U ×ˢ U))
    {x : E} (hx : x ∈ U) : DifferentiableAt ℝ (fun y ↦ kerFun H y 1) x :=
  (hasFDerivAt_kerFun_one_of_contDiffOn hU hk hx).differentiableAt

/-- **Steinwart–Christmann Lemma 4.34 (normed-space function regularity on open sets)**: if
`(x, y) ↦ kernel H x y 1` is `C²` on `U ×ˢ U` for open `U ⊆ E`, then every `f : H` is `C¹` on
`U`. -/
theorem contDiffOn_of_contDiffOn_kernel {U : Set E} (hU : IsOpen U)
    (hk : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1) (U ×ˢ U)) (f : H) :
    ContDiffOn ℝ 1 f U := by
  have heq : ⇑f = (innerSL ℝ f) ∘ (fun x ↦ kerFun H x 1) := by
    ext x; exact (inner_kerFun_one f x).symm
  rw [heq]; exact (innerSL ℝ f).contDiff.comp_contDiffOn (contDiffOn_kerFun_one hU hk)

/-- Derivative reproducing formula on open sets: `⟪f, kerFDeriv H x v⟫_ℝ = fderiv ℝ f x v`. -/
theorem inner_kerFDeriv_eq_fderiv_on {U : Set E} (hU : IsOpen U)
    (hk : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1) (U ×ˢ U))
    {x : E} (hx : x ∈ U) (f : H) (v : E) : ⟪f, kerFDeriv H x v⟫_ℝ = fderiv ℝ f x v := by
  have heq : ⇑f = (innerSL ℝ f) ∘ (fun y ↦ kerFun H y 1) := by
    ext y; exact (inner_kerFun_one f y).symm
  have hd := differentiableAt_kerFun_one_of_contDiffOn hU hk hx
  rw [heq, kerFDeriv_def, ((innerSL ℝ f).hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Mixed-derivative inner product formula on open sets for
`⟪kerFDeriv H x v, kerFDeriv H y w⟫_ℝ`. -/
theorem inner_kerFDeriv_kerFDeriv_eq_on {U : Set E} (hU : IsOpen U)
    (hk : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1) (U ×ˢ U))
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (v w : E) :
    ⟪kerFDeriv H x v, kerFDeriv H y w⟫_ℝ =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) x v) y w := by
  rw [kerFDeriv_def, kerFDeriv_def, inner_fderiv_kerFun_mixed hU hk hx hy v w,
    mixedKernelFDeriv_def]
  have hdy := differentiableAt_fderiv_left_right hU hk hx hy
  have hcomp : fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘
      fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) x) y =
      (ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) x) y) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hdy.hasFDerivAt).fderiv
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hcomp).symm

/-- **Steinwart–Christmann Corollary 4.36 (normed-space gradient bound on open sets)**:
`|fderiv ℝ f x v| ≤ ‖f‖ * √⟪kerFDeriv H x v, kerFDeriv H x v⟫_ℝ`. -/
theorem abs_fderiv_le_norm_mul_sqrt_inner_kerFDeriv_on {U : Set E} (hU : IsOpen U)
    (hk : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1) (U ×ˢ U))
    {x : E} (hx : x ∈ U) (f : H) (v : E) :
    |fderiv ℝ f x v| ≤ ‖f‖ * √⟪kerFDeriv H x v, kerFDeriv H x v⟫_ℝ := by
  rw [← inner_kerFDeriv_eq_fderiv_on hU hk hx f v, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm f (kerFDeriv H x v)

/-- Global normed-space feature `C¹` regularity when `(x, y) ↦ kernel H x y 1` is `C²`. -/
theorem contDiff_kerFun_one (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) :
    ContDiff ℝ 1 (fun x : E ↦ kerFun H x 1) := by
  rw [← contDiffOn_univ, ← Set.univ_prod_univ] at hk
  exact contDiffOn_univ.mp (contDiffOn_kerFun_one isOpen_univ hk)

/-- Global normed-space `C¹` regularity of all `f : H` when `(x, y) ↦ kernel H x y 1` is `C²`. -/
theorem contDiff_of_contDiff_kernel
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (f : H) : ContDiff ℝ 1 f := by
  rw [← contDiffOn_univ, ← Set.univ_prod_univ] at hk
  exact contDiffOn_univ.mp (contDiffOn_of_contDiffOn_kernel isOpen_univ hk f)

/-- Global derivative reproducing formula `⟪f, kerFDeriv H x v⟫_ℝ = fderiv ℝ f x v`. -/
theorem inner_kerFDeriv_eq_fderiv
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (f : H) (x v : E) :
    ⟪f, kerFDeriv H x v⟫_ℝ = fderiv ℝ f x v := by
  rw [← contDiffOn_univ, ← Set.univ_prod_univ] at hk
  exact inner_kerFDeriv_eq_fderiv_on isOpen_univ hk (Set.mem_univ x) f v

/-- Global mixed-derivative inner product formula for `⟪kerFDeriv H x v, kerFDeriv H y w⟫_ℝ`. -/
theorem inner_kerFDeriv_kerFDeriv_eq
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (x y v w : E) :
    ⟪kerFDeriv H x v, kerFDeriv H y w⟫_ℝ =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ kernel H x' y' 1) x v) y w := by
  rw [← contDiffOn_univ, ← Set.univ_prod_univ] at hk
  exact inner_kerFDeriv_kerFDeriv_eq_on isOpen_univ hk (Set.mem_univ x) (Set.mem_univ y) v w

/-- Global Steinwart–Christmann Corollary 4.36 bound on normed spaces. -/
theorem abs_fderiv_le_norm_mul_sqrt_inner_kerFDeriv
    (hk : ContDiff ℝ 2 (fun p : E × E ↦ kernel H p.1 p.2 1)) (f : H) (x v : E) :
    |fderiv ℝ f x v| ≤ ‖f‖ * √⟪kerFDeriv H x v, kerFDeriv H x v⟫_ℝ := by
  rw [← contDiffOn_univ, ← Set.univ_prod_univ] at hk
  exact abs_fderiv_le_norm_mul_sqrt_inner_kerFDeriv_on isOpen_univ hk (Set.mem_univ x) f v
end NormedSpaceC2

/-! ### 2. Smooth manifold $C^2$ kernel theorem -/

section KerDeriv
variable {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H M ℝ]

/-- Manifold directional derivative `kerDeriv H x v = mfderiv I 𝓘(ℝ, H) (fun y ↦ kerFun H y 1) x v`
of the scalar reproducing kernel feature map at `x : M` along `v : TangentSpace I x`. -/
noncomputable def kerDeriv (x : M) (v : TangentSpace I x) : H :=
  mfderiv I 𝓘(ℝ, H) (fun y ↦ kerFun H y 1) x v

/-- Unfolding formula for `RKHS.kerDeriv`. -/
theorem kerDeriv_def (x : M) (v : TangentSpace I x) :
    kerDeriv H (I := I) x v = mfderiv I 𝓘(ℝ, H) (fun y ↦ kerFun H y 1) x v := by rfl

/-- Vector-valued manifold derivative form of `RKHS.kerDeriv`. -/
theorem kerDeriv_eq_mvfderiv (x : M) (v : TangentSpace I x) :
    kerDeriv H (I := I) x v = mvfderiv I (fun y ↦ kerFun H y 1) x v :=
  (mvfderiv_apply_eq_mfderiv_apply (fun y ↦ kerFun H y 1) x v).symm

@[simp] theorem kerDeriv_add (x : M) (v w : TangentSpace I x) :
    kerDeriv H (I := I) x (v + w) = kerDeriv H (I := I) x v + kerDeriv H (I := I) x w := by
  simp only [kerDeriv_eq_mvfderiv, map_add]

@[simp] theorem kerDeriv_smul (x : M) (c : ℝ) (v : TangentSpace I x) :
    kerDeriv H (I := I) x (c • v) = c • kerDeriv H (I := I) x v := by
  simp only [kerDeriv_eq_mvfderiv, map_smul]

@[simp] theorem kerDeriv_zero (x : M) : kerDeriv H (I := I) x 0 = 0 := by
  simp only [kerDeriv_eq_mvfderiv, map_zero]
end KerDeriv

section ManifoldC2
variable {E H₀ M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I 2 M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H M ℝ]

/-- **Steinwart–Christmann Lemma 4.34 (manifold feature regularity)**: on a boundaryless $C^2$
manifold `M` (with no finite-dimensionality assumption on `E`), if `(x, y) ↦ kernel H x y 1` is
`C²`, then `x ↦ kerFun H x 1` is `C¹`. -/
theorem contMDiff_kerFun_one
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1)) :
    ContMDiff I 𝓘(ℝ, H) 1 (fun x : M ↦ kerFun H x 1) := by
  intro x₀
  let φ : E → M := (extChartAt I x₀).symm; let U : Set E := (extChartAt I x₀).target
  have hU : IsOpen U := isOpen_extChartAt_target x₀
  have hφ : ContMDiffOn 𝓘(ℝ, E) I 2 φ U := contMDiffOn_extChartAt_symm x₀
  let H' := PullbackSpace H φ
  have hk_pull : ContDiffOn ℝ 2 (fun p : E × E ↦ kernel H' p.1 p.2 1) (U ×ˢ U) := by
    have heq : (fun p : E × E ↦ kernel H' p.1 p.2 1) =
        (fun p : M × M ↦ kernel H p.1 p.2 1) ∘ (fun p : E × E ↦ (φ p.1, φ p.2)) := by
      ext p; simp [H', kernel_pullbackSpace]
    rw [heq, ← contMDiffOn_iff_contDiffOn, ← contMDiffOn_prod_modelWithCornersSelf_iff]
    exact hk.comp_contMDiffOn ((hφ.comp contMDiffOn_fst (prod_subset_preimage_fst _ _)).prodMk
      (hφ.comp contMDiffOn_snd (prod_subset_preimage_snd _ _)))
  let Kperp : Submodule ℝ H := (pullbackKer H φ)ᗮ
  let T : H' →L[ℝ] H := Kperp.subtypeL.comp
    (pullbackKer H φ).quotientEquivOrthogonal.toLinearIsometry.toContinuousLinearMap
  have hT_eq (u : E) : T (kerFun H' u 1) = kerFun H (φ u) 1 := by
    have hmem : kerFun H (φ u) 1 ∈ (pullbackKer H φ)ᗮ := fun g hg ↦ by
      rw [inner_kerFun, mem_pullbackKer_iff.mp hg u, inner_zero_left]
    change Kperp.subtypeL ((pullbackKer H φ).quotientEquivOrthogonal (kerFun H' u 1)) = _
    rw [kerFun_pullbackSpace_apply_eq_mk H φ u 1]
    change (((pullbackKer H φ).quotientEquivOrthogonal
      (Submodule.Quotient.mk (kerFun H (φ u) 1)) : ↥(pullbackKer H φ)ᗮ) : H) = kerFun H (φ u) 1
    rw [(pullbackKer H φ).quotientEquivOrthogonal_mk (kerFun H (φ u) 1) hmem]
  have hchart_c1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, H) 1 (fun u : E ↦ kerFun H (φ u) 1) U := by
    have heq : (fun u : E ↦ kerFun H (φ u) 1) = T ∘ (fun u : E ↦ kerFun H' u 1) := by
      funext u; exact (hT_eq u).symm
    rw [heq, contMDiffOn_iff_contDiffOn]
    exact T.contDiff.comp_contDiffOn (contDiffOn_kerFun_one hU hk_pull)
  have hext_c1 : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I x₀) (chartAt H₀ x₀).source :=
    (contMDiffOn_extChartAt (I := I) (n := 2) (x := x₀)).of_le (by norm_num)
  have hmaps : MapsTo (extChartAt I x₀) (chartAt H₀ x₀).source U := fun y hy ↦
    (extChartAt I x₀).map_source (by simpa [extChartAt_source] using hy)
  have hcomp : ContMDiffOn I 𝓘(ℝ, H) 1 (fun y : M ↦ kerFun H y 1) (chartAt H₀ x₀).source := by
    refine (hchart_c1.comp hext_c1 hmaps).congr fun y hy ↦ ?_
    have hy' : y ∈ (extChartAt I x₀).source := by simpa [extChartAt_source] using hy
    change kerFun H y 1 = kerFun H ((extChartAt I x₀).symm (extChartAt I x₀ y)) 1
    rw [(extChartAt I x₀).left_inv hy']
  exact hcomp.contMDiffAt ((chartAt H₀ x₀).open_source.mem_nhds (mem_chart_source H₀ x₀))

/-- **Steinwart–Christmann Lemma 4.34 (manifold function regularity)**: on a boundaryless $C^2$
manifold `M`, if `(x, y) ↦ kernel H x y 1` is `C²`, then every `f : H` is `C¹` on `M`. -/
theorem contMDiff_of_contMDiff_kernel
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1)) (f : H) :
    ContMDiff I 𝓘(ℝ) 1 f := by
  have heq : ⇑f = (innerSL ℝ f) ∘ (fun x ↦ kerFun H x 1) := by
    ext x; exact (inner_kerFun_one f x).symm
  rw [heq]; exact (innerSL ℝ f).contDiff.contMDiff.comp (contMDiff_kerFun_one hk)

/-- Manifold derivative reproducing formula `⟪f, kerDeriv H x v⟫_ℝ = mvfderiv I f x v`. -/
theorem inner_kerDeriv_eq_mvfderiv
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1))
    (f : H) (x : M) (v : TangentSpace I x) : ⟪f, kerDeriv H (I := I) x v⟫_ℝ = mvfderiv I f x v := by
  have heq : ⇑f = (innerSL ℝ f) ∘ (fun y ↦ kerFun H y 1) := by
    ext y; exact (inner_kerFun_one f y).symm
  have hd := (contMDiff_kerFun_one hk x).mdifferentiableAt one_ne_zero
  rw [heq, kerDeriv_eq_mvfderiv, (innerSL ℝ f).mvfderiv_comp_apply hd v, innerSL_apply_apply]

/-- Manifold derivative reproducing formula `⟪f, kerDeriv H x v⟫_ℝ = mfderiv I 𝓘(ℝ) f x v`. -/
theorem inner_kerDeriv_eq_mfderiv
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1))
    (f : H) (x : M) (v : TangentSpace I x) :
    ⟪f, kerDeriv H (I := I) x v⟫_ℝ = mfderiv I 𝓘(ℝ) f x v := by
  rw [inner_kerDeriv_eq_mvfderiv hk, mvfderiv_apply_eq_mfderiv_apply]

/-- Manifold mixed-derivative inner product formula for `⟪kerDeriv H x v, kerDeriv H y w⟫_ℝ`. -/
theorem inner_kerDeriv_kerDeriv_eq
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1))
    (x y : M) (v : TangentSpace I x) (w : TangentSpace I y) :
    ⟪kerDeriv H (I := I) x v, kerDeriv H (I := I) y w⟫_ℝ =
      mvfderiv I (fun y' ↦ mvfderiv I (fun x' ↦ kernel H x' y' 1) x v) y w := by
  have hd : ∀ z : M, MDifferentiableAt I 𝓘(ℝ, H) (fun t ↦ kerFun H t 1) z := fun z ↦
    (contMDiff_kerFun_one hk z).mdifferentiableAt one_ne_zero
  have hfirst (y' : M) :
      mvfderiv I (fun x' ↦ kernel H x' y' 1) x v = ⟪kerDeriv H (I := I) x v, kerFun H y' 1⟫_ℝ := by
    have heq : (fun x' ↦ kernel H x' y' 1) =
        (innerSL ℝ (kerFun H y' 1)) ∘ (fun x' ↦ kerFun H x' 1) := by
      ext x'; rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm,
        inner_kerFun_one_kerFun_one]
    rw [heq, (innerSL ℝ (kerFun H y' 1)).mvfderiv_comp_apply (hd x) v, innerSL_apply_apply,
      ← kerDeriv_eq_mvfderiv, real_inner_comm]
  simp_rw [hfirst]
  have heq2 : (fun y' ↦ ⟪kerDeriv H (I := I) x v, kerFun H y' 1⟫_ℝ) =
      (innerSL ℝ (kerDeriv H (I := I) x v)) ∘ (fun y' ↦ kerFun H y' 1) := rfl
  rw [heq2, (innerSL ℝ (kerDeriv H (I := I) x v)).mvfderiv_comp_apply (hd y) w,
    innerSL_apply_apply, ← kerDeriv_eq_mvfderiv]

/-- **Steinwart–Christmann Corollary 4.36 (manifold gradient bound)**:
`|mvfderiv I f x v| ≤ ‖f‖ * √⟪kerDeriv H x v, kerDeriv H x v⟫_ℝ`. -/
theorem abs_mvfderiv_le_norm_mul_sqrt_inner_kerDeriv
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1))
    (f : H) (x : M) (v : TangentSpace I x) :
    |mvfderiv I f x v| ≤ ‖f‖ * √⟪kerDeriv H (I := I) x v, kerDeriv H (I := I) x v⟫_ℝ := by
  rw [← inner_kerDeriv_eq_mvfderiv hk f x v, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm f (kerDeriv H (I := I) x v)

/-- Continuity of `x ↦ kerDeriv H x (X x)` along a continuous vector field `X`. -/
theorem continuous_kerDeriv_of_continuous
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1))
    {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (Bundle.TotalSpace.mk' E x (X x) : TangentBundle I M))) :
    Continuous fun x ↦ kerDeriv H (I := I) x (X x) := by
  have hX0 : ContMDiff I I.tangent 0
      (fun x ↦ (Bundle.TotalSpace.mk' E x (X x) : TangentBundle I M)) := contMDiff_zero_iff.mpr hX
  simpa only [← kerDeriv_eq_mvfderiv] using
    ((contMDiff_kerFun_one hk).mvfderiv hX0 le_rfl).continuous

/-- Continuity of `x ↦ kerDeriv H x (X x)` along a `C¹` vector field `X`. -/
theorem continuous_kerDeriv_of_contMDiff
    (hk : ContMDiff (I.prod I) 𝓘(ℝ) 2 (fun p : M × M ↦ kernel H p.1 p.2 1))
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1
      (fun x ↦ (Bundle.TotalSpace.mk' E x (X x) : TangentBundle I M))) :
    Continuous fun x ↦ kerDeriv H (I := I) x (X x) :=
  continuous_kerDeriv_of_continuous hk hX.continuous
end ManifoldC2

/-! ### 3. Gaussian positive witness and Ornstein–Uhlenbeck/Laplace sharpness witness -/

section Witnesses

/-- The one-dimensional unit Gaussian kernel
`unitGaussianKernel x y = Real.exp (-(x - y) ^ 2)`. -/
noncomputable def unitGaussianKernel (x y : ℝ) : ℝ := Real.exp (-(x - y) ^ 2)

/-- Unfolding formula for `RKHS.unitGaussianKernel`. -/
theorem unitGaussianKernel_def (x y : ℝ) :
    unitGaussianKernel x y = Real.exp (-(x - y) ^ 2) := by rfl

/-- Evaluation formula for `RKHS.unitGaussianKernel`. -/
@[simp] theorem unitGaussianKernel_apply (x y : ℝ) :
    unitGaussianKernel x y = Real.exp (-(x - y) ^ 2) := by rfl

/-- The unit Gaussian kernel `exp (-(x - y) ^ 2)` is positive semidefinite on `ℝ`. -/
theorem posSemidef_unitGaussianKernel : Matrix.PosSemidef unitGaussianKernel := by
  have hrank : Matrix.PosSemidef (fun x y : ℝ ↦ Real.exp (-x ^ 2) * Real.exp (-y ^ 2)) := by
    simpa [RCLike.star_def] using TauCeti.posSemidef_rankOne (fun x : ℝ ↦ Real.exp (-x ^ 2))
  have hcross : Matrix.PosSemidef (fun x y : ℝ ↦ Real.exp (2 * x * y)) := by
    have hmul : Matrix.PosSemidef (fun x y : ℝ ↦ (Real.sqrt 2 * x) * (Real.sqrt 2 * y)) := by
      simpa [RCLike.star_def] using TauCeti.posSemidef_rankOne (fun x : ℝ ↦ Real.sqrt 2 * x)
    have heq : (fun x y : ℝ ↦ Real.exp ((Real.sqrt 2 * x) * (Real.sqrt 2 * y))) =
        fun x y : ℝ ↦ Real.exp (2 * x * y) := by
      ext x y; congr 1
      calc (Real.sqrt 2 * x) * (Real.sqrt 2 * y) =
          (Real.sqrt 2 * Real.sqrt 2) * (x * y) := by ring
        _ = 2 * x * y := by rw [Real.mul_self_sqrt zero_le_two]; ring
    exact heq ▸ hmul.real_exp
  have heq : Matrix.hadamard (fun x y : ℝ ↦ Real.exp (-x ^ 2) * Real.exp (-y ^ 2))
      (fun x y : ℝ ↦ Real.exp (2 * x * y)) = unitGaussianKernel := by
    ext x y
    change Real.exp (-x ^ 2) * Real.exp (-y ^ 2) * Real.exp (2 * x * y) = Real.exp (-(x - y) ^ 2)
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact heq ▸ hrank.hadamard hcross

/-- `Fact` instance for positive semidefiniteness of the operator lift of `unitGaussianKernel`. -/
instance instFactPosSemidefUnitGaussianKernel :
    Fact (TauCeti.positiveDefiniteKernelOperator unitGaussianKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_unitGaussianKernel⟩

/-- The canonical scalar RKHS on `ℝ` generated by `unitGaussianKernel` via `RKHS.OfKernel`. -/
noncomputable abbrev GaussianSpace :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator unitGaussianKernel)

/-- The reproducing kernel of `GaussianSpace` is jointly `C²` on `ℝ × ℝ`. -/
theorem contDiff_unitGaussianKernel :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ kernel GaussianSpace p.1 p.2 1) := by
  have heq : (fun p : ℝ × ℝ ↦ kernel GaussianSpace p.1 p.2 1) =
      fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - p.2) ^ 2) := by
    ext p; rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply,
      unitGaussianKernel_apply, mul_one]
  rw [heq]; exact ((contDiff_fst.sub contDiff_snd).pow 2).neg.exp

/-- Every function `f : GaussianSpace` is `C¹` on `ℝ`. -/
theorem contDiff_of_gaussianSpace (f : GaussianSpace) : ContDiff ℝ 1 f :=
  contDiff_of_contDiff_kernel contDiff_unitGaussianKernel f

/-- The Gaussian RKHS derivative feature vector at `0` has squared norm `2`. -/
theorem inner_kerFDeriv_gaussianSpace_zero :
    ⟪kerFDeriv GaussianSpace 0 1, kerFDeriv GaussianSpace 0 1⟫_ℝ = 2 := by
  have hker (x y : ℝ) : kernel GaussianSpace x y 1 = Real.exp (-(x - y) ^ 2) := by
    rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply,
      unitGaussianKernel_apply, mul_one]
  have hdx : (fun y' : ℝ ↦ fderiv ℝ (fun x' : ℝ ↦ kernel GaussianSpace x' y' 1) 0 1) =
      fun y' : ℝ ↦ 2 * y' * Real.exp (-y' ^ 2) := by
    ext y'; simp_rw [hker]
    have hs : HasDerivAt (fun x' : ℝ ↦ (x' - y') ^ 2) (2 * (0 - y') ^ (2 - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).sub_const y').fun_pow 2
    rw [hs.fun_neg.exp.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, zero_sub,
      Nat.add_one_sub_one, pow_one, even_two, Even.neg_pow]; ring
  rw [inner_kerFDeriv_kerFDeriv_eq contDiff_unitGaussianKernel, hdx]
  have hmul : HasDerivAt (fun y' : ℝ ↦ 2 * y') 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hexp : HasDerivAt (fun y' : ℝ ↦ Real.exp (-y' ^ 2)) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).fun_neg.exp
  simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hmul.fun_mul hexp).hasFDerivAt.fderiv

/-- The Gaussian RKHS derivative feature vector `kerFDeriv GaussianSpace 0 1` is nonzero. -/
theorem kerFDeriv_gaussianSpace_ne_zero : kerFDeriv GaussianSpace 0 1 ≠ 0 := fun h0 ↦ by
  have h := inner_kerFDeriv_gaussianSpace_zero; rw [h0, inner_zero_left] at h; norm_num at h

/-- `GaussianSpace` is nontrivial. -/
theorem nontrivial_gaussianSpace : Nontrivial GaussianSpace :=
  ⟨⟨kerFDeriv GaussianSpace 0 1, 0, kerFDeriv_gaussianSpace_ne_zero⟩⟩

/-- The one-dimensional Ornstein–Uhlenbeck / Laplace kernel
`laplaceKernel x y = Real.exp (-|x - y|)`. -/
noncomputable def laplaceKernel (x y : ℝ) : ℝ := Real.exp (-|x - y|)

/-- Unfolding formula for `RKHS.laplaceKernel`. -/
theorem laplaceKernel_def (x y : ℝ) : laplaceKernel x y = Real.exp (-|x - y|) := by rfl

/-- Evaluation formula for `RKHS.laplaceKernel`. -/
@[simp] theorem laplaceKernel_apply (x y : ℝ) :
    laplaceKernel x y = Real.exp (-|x - y|) := by rfl

open scoped ComplexOrder in
/-- The Ornstein–Uhlenbeck / Laplace kernel `exp (-|x - y|)` is positive semidefinite on `ℝ`. -/
theorem posSemidef_laplaceKernel : Matrix.PosSemidef laplaceKernel := by
  have hC : Matrix.PosSemidef fun x y : ℝ ↦ (laplaceKernel x y : ℂ) := by
    simpa [laplaceKernel_apply] using TauCeti.isPositiveDefiniteSub_exp_neg_abs.posSemidef
  exact Matrix.posSemidef_ofReal_iff.mp hC

/-- `Fact` instance witnessing positive semidefiniteness of the operator lift of `laplaceKernel`. -/
instance instFactPosSemidefLaplaceKernel :
    Fact (TauCeti.positiveDefiniteKernelOperator laplaceKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_laplaceKernel⟩

/-- The canonical scalar RKHS on `ℝ` generated by `laplaceKernel` via `RKHS.OfKernel`. -/
noncomputable abbrev LaplaceSpace :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator laplaceKernel)

/-- Every function `f : LaplaceSpace` is continuous on `ℝ`. -/
theorem continuous_of_laplaceSpace (f : LaplaceSpace) : Continuous f := by
  refine continuous_of_continuous_kernel ?_ f
  have heq : (fun p : ℝ × ℝ ↦ kernel LaplaceSpace p.1 p.2) =
      fun p : ℝ × ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (Real.exp (-|p.1 - p.2|)) := by
    funext p; apply ContinuousLinearMap.ext_ring
    rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply,
      ContinuousLinearMap.mul_apply', laplaceKernel_apply]
  rw [heq]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp
    (Real.continuous_exp.comp (continuous_abs.comp (continuous_fst.sub continuous_snd)).neg)

/-- **Sharpness witness (section non-differentiability)**: for every `x₀ : ℝ`, the kernel section
`kerFun LaplaceSpace x₀ 1` is an element of `LaplaceSpace` failing differentiability at `x₀`. -/
theorem not_differentiableAt_kerFun_laplaceSpace (x₀ : ℝ) :
    ¬ DifferentiableAt ℝ (kerFun LaplaceSpace x₀ 1) x₀ := by
  intro hd
  have heq : ⇑(kerFun LaplaceSpace x₀ 1) = fun x : ℝ ↦ Real.exp (-|x - x₀|) := by
    ext x; rw [kerFun_apply, OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply,
      laplaceKernel_apply, mul_one]
  rw [heq] at hd; let f : ℝ → ℝ := fun x ↦ Real.exp (-|x - x₀|)
  have hsym : ∀ t : ℝ, f (x₀ + t) = f (x₀ - t) := fun t ↦ by simp [f, abs_neg]
  have hd0_add : HasDerivAt f (deriv f x₀) (x₀ + 0) := by simpa using hd.hasDerivAt
  have hd0_sub : HasDerivAt f (deriv f x₀) (x₀ - 0) := by simpa using hd.hasDerivAt
  have hd_add : HasDerivAt (fun t : ℝ ↦ f (x₀ + t)) (deriv f x₀) 0 := by
    simpa [Function.comp_def] using hd0_add.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add x₀)
  have hd_sub : HasDerivAt (fun t : ℝ ↦ f (x₀ - t)) (-deriv f x₀) 0 := by
    simpa [Function.comp_def] using hd0_sub.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub x₀)
  have hzero : deriv f x₀ = 0 := by
    have heq' : deriv f x₀ = -deriv f x₀ := hd_add.unique ((funext hsym) ▸ hd_sub); linarith
  have hIci : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-(x - x₀))) (-1) (Set.Ici x₀) x₀ := by
    simpa using ((hasDerivAt_id x₀).sub_const x₀).fun_neg.exp.hasDerivWithinAt
  have hcongr : Set.EqOn f (fun x : ℝ ↦ Real.exp (-(x - x₀))) (Set.Ici x₀) := fun x hx ↦ by
    simp [f, abs_of_nonneg (sub_nonneg.mpr hx)]
  have hIci' := (hzero ▸ hd.hasDerivAt.hasDerivWithinAt).congr
    hcongr.symm (hcongr (Set.mem_Ici.mpr le_rfl)).symm
  have h0 := hIci'.derivWithin (uniqueDiffWithinAt_Ici x₀)
  have h1 := hIci.derivWithin (uniqueDiffWithinAt_Ici x₀)
  linarith

/-- **Sharpness witness (diagonal kernel non-differentiability)**:
`(x, y) ↦ kernel LaplaceSpace x y 1` is not differentiable at any diagonal point `(x₀, x₀)`. -/
theorem not_differentiableAt_kernel_laplaceSpace_diag (x₀ : ℝ) :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ kernel LaplaceSpace p.1 p.2 1) (x₀, x₀) := by
  intro hd; refine not_differentiableAt_kerFun_laplaceSpace x₀ ?_
  have heq : ⇑(kerFun LaplaceSpace x₀ 1) =
      (fun p : ℝ × ℝ ↦ kernel LaplaceSpace p.1 p.2 1) ∘ fun x : ℝ ↦ (x, x₀) := by
    ext x; simp [kerFun_apply]
  rw [heq]; exact hd.comp (f := fun x : ℝ ↦ (x, x₀)) x₀
    (differentiableAt_fun_id.prodMk (differentiableAt_const x₀))

/-- **Sharpness witness (`C²` failure on every diagonal neighborhood)**: on every open
neighborhood `U` of `x₀ : ℝ`, `kernel LaplaceSpace` fails to be `C²` on `U ×ˢ U`. -/
theorem not_contDiffOn_kernel_laplaceSpace {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    ¬ ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ kernel LaplaceSpace p.1 p.2 1) (U ×ˢ U) := fun hc ↦
  not_differentiableAt_kernel_laplaceSpace_diag x₀
    (((hc (x₀, x₀) ⟨hx₀, hx₀⟩).contDiffAt ((hU.prod hU).mem_nhds ⟨hx₀, hx₀⟩)).differentiableAt
      (by norm_num))

end Witnesses

end RKHS
