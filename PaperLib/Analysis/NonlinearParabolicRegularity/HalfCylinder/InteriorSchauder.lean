/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.PDE.Regularity.Hessian.Interior
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Interior `C^{2,1/2}` Schauder Estimates for Drift-Reaction Equations

Under standard Lean axioms, on an interior ball `ball x₀ (2 * r)`, a `C²` solution `w` of
`stationaryDriftOp k w = f ∘ w` with `w ∈ [0, 1]` and uniform `C^{1,1/2}` gradient bounds on
`closedBall x₀ (3 * r / 2)` satisfies uniform `C^{2,1/2}` bounds on `closedBall x₀ r`.

The proof combines:
1. the interior `W^{2,2}` Calderón–Zygmund estimate
   (`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq`)
   to bound `‖D² w‖_{L²(ball x₀ (5 * r / 4))}` uniformly;
2. the classical interior Schauder estimate for Poisson's equation
   (`TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_of_laplacian`) to upgrade the `1/2`-Hölder
   bound on `Δ w = ⟪k, ∇ w⟫ - f ∘ w` to a uniform `1/2`-Hölder bound on `D² w` over
   `closedBall x₀ r`;
3. an `L²` averaging inequality to obtain a uniform pointwise bound on `‖D² w x‖`.

## Main declarations

* `PDE.InteriorSchauder.exists_interior_c2Half_ball_bounds`: uniform interior `C^{2,1/2}` Schauder
  bound for `fderiv ℝ (fderiv ℝ w)` on `closedBall x₀ r` from `C^{1,1/2}` gradient bounds on
  `closedBall x₀ (3 * r / 2)`.
-/

namespace PDE.InteriorSchauder

open Filter Metric MeasureTheory Set TauCeti TauCeti.PDE Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace InnerProductSpace Laplacian ContDiff

section Helpers

private lemma thickening_closedBall_subset_ball {E : Type*} [PseudoMetricSpace E]
    {x₀ : E} {r δ : ℝ} : thickening δ (closedBall x₀ r) ⊆ ball x₀ (r + δ) := by
  intro y hy
  rw [mem_thickening_iff] at hy
  rcases hy with ⟨z, hz, hyz⟩
  rw [mem_closedBall] at hz
  rw [mem_ball]
  linarith [dist_triangle y z x₀]

private lemma lpNorm_le_const_mul_measure_rpow {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {s : Set E} {g : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hs : μ s ≠ ⊤) (hg_meas : AEStronglyMeasurable g (μ.restrict s))
    (hg : ∀ᵐ x ∂(μ.restrict s), ‖g x‖ ≤ M) :
    lpNorm g 2 (μ.restrict s) ≤ M * (μ s).toReal ^ (1 / 2 : ℝ) := by
  rw [lpNorm]
  have hle : eLpNorm g 2 (μ.restrict s) ≤ eLpNorm (fun _ : E ↦ M) 2 (μ.restrict s) :=
    eLpNorm_mono_ae_real hg_meas hg
  have hconst : eLpNorm (fun _ : E ↦ M) 2 (μ.restrict s) =
      ENNReal.ofReal M * (μ s) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_const' M (by norm_num) (by norm_num)]
    simp [Real.eNorm_eq_ofReal hM]
  have hfin : ENNReal.ofReal M * (μ s) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hs)
  calc (eLpNorm g 2 (μ.restrict s)).toReal
      ≤ (ENNReal.ofReal M * (μ s) ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hfin (hle.trans_eq hconst)
    _ = M * (μ s).toReal ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_rpow]

private lemma norm_le_of_holderOnWith_and_eLpNorm_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {x₀ : EuclideanSpace ℝ (Fin (d + 2))} {r B : ℝ} {K : ℝ≥0} (hr : 0 < r) (hB : 0 ≤ B)
    {g : EuclideanSpace ℝ (Fin (d + 2)) → F}
    (hhol : HolderOnWith K (1 / 2) g (closedBall x₀ r))
    (hL2 : (eLpNorm g 2 (volume.restrict (ball x₀ r))).toReal ≤ B)
    (hfin : eLpNorm g 2 (volume.restrict (ball x₀ r)) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin (d + 2))} (hx : x ∈ closedBall x₀ r) :
    ‖g x‖ ≤ B / (volume (ball x₀ r)).toReal ^ (1 / 2 : ℝ) + K * (2 * r) ^ (1 / 2 : ℝ) := by
  have hvol_pos : 0 < (volume (ball x₀ r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hpow_pos : 0 < (volume (ball x₀ r)).toReal ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hvol_pos _
  set c : ℝ := ‖g x‖ - K * (2 * r) ^ (1 / 2 : ℝ)
  by_cases hc : c ≤ 0
  · have h1 : ‖g x‖ ≤ K * (2 * r) ^ (1 / 2 : ℝ) := sub_nonpos.1 hc
    have h2 : 0 ≤ B / (volume (ball x₀ r)).toReal ^ (1 / 2 : ℝ) := div_nonneg hB hpow_pos.le
    linarith
  · push Not at hc
    have hpt : ∀ y ∈ ball x₀ r, c ≤ ‖g y‖ := by
      intro y hy
      have hdist : dist x y ≤ 2 * r := by
        have h1 : dist x x₀ ≤ r := mem_closedBall.1 hx
        have h2 : dist y x₀ ≤ r := (mem_ball.1 hy).le
        linarith [dist_triangle_right x y x₀]
      have hsub : ‖g x - g y‖ ≤ K * (2 * r) ^ (1 / 2 : ℝ) := by
        calc ‖g x - g y‖ = dist (g x) (g y) := (dist_eq_norm _ _).symm
          _ ≤ K * dist x y ^ (1 / 2 : ℝ) := by
            simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
              hhol.dist_le hx (ball_subset_closedBall hy)
          _ ≤ K * (2 * r) ^ (1 / 2 : ℝ) := by
            gcongr
      have htri : ‖g x‖ ≤ ‖g y‖ + ‖g x - g y‖ := by
        simpa [sub_add_cancel] using norm_add_le (g y) (g x - g y)
      dsimp only [c]
      linarith
    have he : eLpNorm (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦ c) 2
        (volume.restrict (ball x₀ r)) ≤ eLpNorm g 2 (volume.restrict (ball x₀ r)) := by
      refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
      filter_upwards [self_mem_ae_restrict isOpen_ball.measurableSet] with y hy
      simpa [Real.norm_of_nonneg hc.le] using hpt y hy
    have hconst : (eLpNorm (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦ c) 2
        (volume.restrict (ball x₀ r))).toReal =
        c * (volume (ball x₀ r)).toReal ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_const' c (by norm_num) (by norm_num)]
      simp [Real.eNorm_eq_ofReal hc.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_rpow]
    have hmul : c * (volume (ball x₀ r)).toReal ^ (1 / 2 : ℝ) ≤ B := by
      rw [← hconst]
      exact (ENNReal.toReal_mono hfin he).trans hL2
    have hdiv : c ≤ B / (volume (ball x₀ r)).toReal ^ (1 / 2 : ℝ) :=
      (le_div_iff₀ hpow_pos).2 hmul
    dsimp only [c] at hdiv
    linarith

private lemma holderOnWith_half_laplacian_of_pde {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (d + 2))} {r M_k L_f0 M_g : ℝ} {K_g : ℝ≥0}
    (hr : 0 < r) (hM_k : 0 ≤ M_k) (hL_f0 : 0 ≤ L_f0) (hM_g : 0 ≤ M_g)
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    {f : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hw_cd : ContDiffOn ℝ 2 w (ball x₀ (2 * r)))
    (hpde : ∀ x ∈ ball x₀ (2 * r), stationaryDriftOp k w x = f (w x))
    (hk_cd : ContDiffOn ℝ 1 k (ball x₀ (2 * r)))
    (hk_val : ∀ x ∈ ball x₀ (2 * r), ‖k x‖ ≤ M_k)
    (hk_fd : ∀ x ∈ ball x₀ (2 * r), ‖fderiv ℝ k x‖ ≤ M_k)
    (hf_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ L_f0 * |s - t|)
    (hw_mem : ∀ x ∈ ball x₀ (2 * r), w x ∈ Icc (0 : ℝ) 1)
    (hg_bdd : ∀ x ∈ closedBall x₀ (3 * r / 2), ‖∇ w x‖ ≤ M_g)
    (hg_hol : HolderOnWith K_g (1 / 2) (∇ w) (closedBall x₀ (3 * r / 2))) :
    let K_lap : ℝ≥0 :=
      (M_k * (3 * r) ^ (1 / 2 : ℝ) * M_g + M_k * K_g +
        L_f0 * M_g * (3 * r) ^ (1 / 2 : ℝ)).toNNReal
    HolderOnWith K_lap (1 / 2) (Δ w) (thickening (r / 4) (closedBall x₀ r)) := by
  intro K_lap
  have hsub1 : thickening (r / 4) (closedBall x₀ r) ⊆ closedBall x₀ (3 * r / 2) :=
    thickening_closedBall_subset_ball.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))
  have hsub2 : closedBall x₀ (3 * r / 2) ⊆ ball x₀ (2 * r) :=
    closedBall_subset_ball (by linarith)
  have hK_nonneg : 0 ≤ M_k * (3 * r) ^ (1 / 2 : ℝ) * M_g + M_k * K_g +
      L_f0 * M_g * (3 * r) ^ (1 / 2 : ℝ) := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hx1 : x ∈ closedBall x₀ (3 * r / 2) := hsub1 hx
  have hy1 : y ∈ closedBall x₀ (3 * r / 2) := hsub1 hy
  have hx2 : x ∈ ball x₀ (2 * r) := hsub2 hx1
  have hy2 : y ∈ ball x₀ (2 * r) := hsub2 hy1
  have hΔx : Δ w x = ⟪k x, ∇ w x⟫_ℝ - f (w x) := by
    have h := hpde x hx2; rw [stationaryDriftOp_apply] at h; linarith
  have hΔy : Δ w y = ⟪k y, ∇ w y⟫_ℝ - f (w y) := by
    have h := hpde y hy2; rw [stationaryDriftOp_apply] at h; linarith
  have hdist_le : dist x y ≤ 3 * r := by
    have hx' : dist x x₀ ≤ 3 * r / 2 := mem_closedBall.1 hx1
    have hy' : dist y x₀ ≤ 3 * r / 2 := mem_closedBall.1 hy1
    linarith [dist_triangle_right x y x₀]
  have hdist_half : dist x y ≤ (3 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
    have hsq : dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) = dist x y := by
      rw [← Real.rpow_add' dist_nonneg (by norm_num)]; norm_num
    calc dist x y = dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := hsq.symm
      _ ≤ (3 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by gcongr
  have hk_diff : ‖k x - k y‖ ≤ M_k * dist x y := by
    have hlip := (convex_ball x₀ (2 * r)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := k) (C := M_k)
      (fun z hz ↦ (hk_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero)
      (fun z hz ↦ hk_fd z hz) hy2 hx2
    simpa [dist_eq_norm, norm_sub_rev] using hlip
  have hw_diff : |w x - w y| ≤ M_g * dist x y := by
    have hlip := (convex_closedBall x₀ (3 * r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := w) (C := M_g)
      (fun z hz ↦ (hw_cd.contDiffAt (isOpen_ball.mem_nhds (hsub2 hz))).differentiableAt
        (by norm_num))
      (fun z hz ↦ by rw [← norm_gradient_eq_norm_fderiv]; exact hg_bdd z hz) hy1 hx1
    simpa [Real.norm_eq_abs, dist_eq_norm, norm_sub_rev] using hlip
  have hgw_diff : ‖∇ w x - ∇ w y‖ ≤ K_g * dist x y ^ (1 / 2 : ℝ) := by
    simpa [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hg_hol.dist_le hx1 hy1
  have hinner : |⟪k x, ∇ w x⟫_ℝ - ⟪k y, ∇ w y⟫_ℝ| ≤
      (M_k * (3 * r) ^ (1 / 2 : ℝ) * M_g + M_k * K_g) * dist x y ^ (1 / 2 : ℝ) := by
    have hsplit : ⟪k x, ∇ w x⟫_ℝ - ⟪k y, ∇ w y⟫_ℝ =
        ⟪k x - k y, ∇ w x⟫_ℝ + ⟪k y, ∇ w x - ∇ w y⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have h1 : |⟪k x - k y, ∇ w x⟫_ℝ| ≤ M_k * (3 * r) ^ (1 / 2 : ℝ) * M_g * dist x y ^ (1 / 2 : ℝ) :=
      calc |⟪k x - k y, ∇ w x⟫_ℝ| ≤ ‖k x - k y‖ * ‖∇ w x‖ := abs_real_inner_le_norm _ _
        _ ≤ (M_k * dist x y) * M_g :=
          mul_le_mul hk_diff (hg_bdd x hx1) (norm_nonneg _) (by positivity)
        _ ≤ (M_k * ((3 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ))) * M_g := by gcongr
        _ = M_k * (3 * r) ^ (1 / 2 : ℝ) * M_g * dist x y ^ (1 / 2 : ℝ) := by ring
    have h2 : |⟪k y, ∇ w x - ∇ w y⟫_ℝ| ≤ M_k * K_g * dist x y ^ (1 / 2 : ℝ) :=
      calc |⟪k y, ∇ w x - ∇ w y⟫_ℝ| ≤ ‖k y‖ * ‖∇ w x - ∇ w y‖ := abs_real_inner_le_norm _ _
        _ ≤ M_k * (K_g * dist x y ^ (1 / 2 : ℝ)) :=
          mul_le_mul (hk_val y hy2) hgw_diff (norm_nonneg _) hM_k
        _ = M_k * K_g * dist x y ^ (1 / 2 : ℝ) := by ring
    linarith [abs_add_le ⟪k x - k y, ∇ w x⟫_ℝ ⟪k y, ∇ w x - ∇ w y⟫_ℝ]
  have hf_diff : |f (w x) - f (w y)| ≤
      L_f0 * M_g * (3 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
    calc |f (w x) - f (w y)| ≤ L_f0 * |w x - w y| :=
          hf_lip (w x) (hw_mem x hx2) (w y) (hw_mem y hy2)
      _ ≤ L_f0 * (M_g * dist x y) := mul_le_mul_of_nonneg_left hw_diff hL_f0
      _ ≤ L_f0 * (M_g * ((3 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ))) := by gcongr
      _ = L_f0 * M_g * (3 * r) ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by ring
  rw [Real.dist_eq, hΔx, hΔy, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hcoe : (K_lap : ℝ) = M_k * (3 * r) ^ (1 / 2 : ℝ) * M_g + M_k * K_g +
      L_f0 * M_g * (3 * r) ^ (1 / 2 : ℝ) := Real.coe_toNNReal _ hK_nonneg
  rw [hcoe]
  have htri : |(⟪k x, ∇ w x⟫_ℝ - f (w x)) - (⟪k y, ∇ w y⟫_ℝ - f (w y))| ≤
      |⟪k x, ∇ w x⟫_ℝ - ⟪k y, ∇ w y⟫_ℝ| + |f (w x) - f (w y)| := by
    have heq : (⟪k x, ∇ w x⟫_ℝ - f (w x)) - (⟪k y, ∇ w y⟫_ℝ - f (w y)) =
        (⟪k x, ∇ w x⟫_ℝ - ⟪k y, ∇ w y⟫_ℝ) - (f (w x) - f (w y)) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

end Helpers

public section

/-- **Uniform interior `C^{2,1/2}` Schauder estimate on balls.**
Given `r > 0`, `M_k ≥ 0`, `M_f ≥ 0`, `L_f0 ≥ 0`, `M_g ≥ 0`, and `K_g : ℝ≥0`, there exist `M₂ ≥ 0`
and `K₂ : ℝ≥0` (independent of `k`, `f`, `w`) such that for any `C²` solution `w` of
`stationaryDriftOp k w = f ∘ w` on `ball x₀ (2 * r)` taking values in `[0, 1]`, with `C¹` drift
`k` satisfying `‖k‖ ≤ M_k` and `‖fderiv ℝ k‖ ≤ M_k` on `ball x₀ (2 * r)`, reaction `f` bounded by
`M_f` and `L_f0`-Lipschitz on `[0, 1]`, and gradient bounds `‖∇ w‖ ≤ M_g` and
`HolderOnWith K_g (1 / 2) (∇ w) (closedBall x₀ (3 * r / 2))`, the second derivative satisfies
`HolderOnWith K₂ (1 / 2) (fderiv ℝ (fderiv ℝ w)) (closedBall x₀ r)` and
`‖fderiv ℝ (fderiv ℝ w) x‖ ≤ M₂` for all `x ∈ closedBall x₀ r`. -/
theorem exists_interior_c2Half_ball_bounds
    {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin (d + 2))} {r : ℝ} (hr : 0 < r)
    {M_k M_f L_f0 M_g : ℝ} {K_g : ℝ≥0}
    (hM_k : 0 ≤ M_k) (hM_f : 0 ≤ M_f) (hL_f0 : 0 ≤ L_f0) (hM_g : 0 ≤ M_g) :
    ∃ (M₂ : ℝ) (K₂ : ℝ≥0), 0 ≤ M₂ ∧
      ∀ {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
        {f : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin (d + 2)) → ℝ},
        ContDiffOn ℝ 2 w (ball x₀ (2 * r)) →
        (∀ x ∈ ball x₀ (2 * r), w x ∈ Icc (0 : ℝ) 1) →
        (∀ x ∈ ball x₀ (2 * r), stationaryDriftOp k w x = f (w x)) →
        ContDiffOn ℝ 1 k (ball x₀ (2 * r)) →
        (∀ x ∈ ball x₀ (2 * r), ‖k x‖ ≤ M_k) →
        (∀ x ∈ ball x₀ (2 * r), ‖fderiv ℝ k x‖ ≤ M_k) →
        (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M_f) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ L_f0 * |s - t|) →
        (∀ x ∈ closedBall x₀ (3 * r / 2), ‖∇ w x‖ ≤ M_g) →
        HolderOnWith K_g (1 / 2) (∇ w) (closedBall x₀ (3 * r / 2)) →
        HolderOnWith K₂ (1 / 2) (fderiv ℝ (fderiv ℝ w)) (closedBall x₀ r) ∧
        (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ M₂) := by
  let E := EuclideanSpace ℝ (Fin (d + 2))
  obtain ⟨C_cz, δ_cz, hδ_cz, hcz⟩ :=
    exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq
      (n := d + 2) (p := 2) (by norm_num) (by norm_num)
  obtain ⟨C_sch, hC_sch, hsch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_of_laplacian (n := d + 1) (α := 1 / 2)
      (by norm_num) (by norm_num)
  set V_big : ℝ := (volume (ball x₀ (3 * r / 2))).toReal ^ (1 / 2 : ℝ)
  set V_sm : ℝ := (volume (ball x₀ r)).toReal ^ (1 / 2 : ℝ)
  have hV_big_nonneg : 0 ≤ V_big := by positivity
  have hV_sm_pos : 0 < V_sm :=
    Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne) _
  set B_L2 : ℝ :=
    ((C_cz : ℝ) * ((3 * r / 2) ^ 2 * (M_f * V_big) +
      (1 + (1 + M_k * (3 * r / 2) + 0 * (3 * r / 2) ^ 2)) ^ 2 * (1 * V_big))) / (r / 4) ^ 2
  have hB_L2_nonneg : 0 ≤ B_L2 := by positivity
  set K_lap : ℝ≥0 :=
    (M_k * (3 * r) ^ (1 / 2 : ℝ) * M_g + M_k * K_g +
      L_f0 * M_g * (3 * r) ^ (1 / 2 : ℝ)).toNNReal
  set K₂_real : ℝ :=
    C_sch * ((K_lap : ℝ) + (r / 4) ^ (-(((d + 1 : ℝ) + 1) / 2 + ((1 / 2 : ℝ≥0) : ℝ))) * B_L2)
  set K₂ : ℝ≥0 := K₂_real.toNNReal
  set M₂ : ℝ := B_L2 / V_sm + (K₂ : ℝ) * (2 * r) ^ (1 / 2 : ℝ)
  have hM₂_nonneg : 0 ≤ M₂ := by positivity
  refine ⟨M₂, K₂, hM₂_nonneg, fun {k f w} hw_cd hw_mem hpde hk_cd hk_val hk_fd hf_bdd hf_lip
      hg_bdd hg_hol ↦ ?_⟩
  -- Step 1: Build the `W^{2,2}` representative of `w` on `ball x₀ (7 * r / 4)` and bound
  -- `‖D² w‖_{L²(ball x₀ (5 * r / 4))}` via the interior Calderón–Zygmund estimate.
  let Ω_sob : TopologicalSpace.Opens E := ⟨ball x₀ (7 * r / 4), isOpen_ball⟩
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω_sob) (p := 2) 2 isOpen_ball hw_cd (isCompact_closedBall x₀ (7 * r / 4))
    ball_subset_closedBall (closedBall_subset_ball (by linarith))
  have hsub_sob : (Ω_sob : Set E) ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  have hsub_32 : ball x₀ (3 * r / 2) ⊆ (Ω_sob : Set E) := ball_subset_ball (by linarith)
  have hsub_54 : ball x₀ (5 * r / 4) ⊆ (Ω_sob : Set E) := ball_subset_ball (by linarith)
  have hD2_ae : (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) =ᵐ[volume.restrict Ω_sob]
      iteratedGradientChain w 1 :=
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u (hw_cd.mono hsub_sob) hu
  have hD1_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E) =ᵐ[volume.restrict Ω_sob]
      iteratedGradientChain w 0 :=
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 u)
      ((hw_cd.of_le one_le_two).mono hsub_sob) (by simpa only [Wkp.value_succ] using hu)
  have hA1 : ∀ ξ : E, 1 * ‖ξ‖ ^ 2 ≤ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ).toQuadraticForm' ξ :=
    fun ξ ↦ by rw [one_mul, toQuadraticForm'_one]
  have hpde_ae : ∀ᵐ x ∂(volume.restrict (ball x₀ (3 * r / 2))),
      ∑ i : Fin (d + 2), ∑ j : Fin (d + 2),
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) i j *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
        ⟪-k x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
        (0 : ℝ) * Wkp.value 2 u x = -(f (w x)) := by
    have hD2_res := ae_restrict_of_ae_restrict_of_subset hsub_32 hD2_ae
    have hD1_res := ae_restrict_of_ae_restrict_of_subset hsub_32 hD1_ae
    filter_upwards [self_mem_ae_restrict isOpen_ball.measurableSet, hD2_res, hD1_res]
      with x hx h2 h1
    have h2' : (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E) x = iteratedGradientChain w 1 x := h2
    have h1' : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E) x =
        iteratedGradientChain w 0 x := h1
    have hsum : ∑ i : Fin (d + 2), ∑ j : Fin (d + 2),
        (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) i j *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = Δ w x := by
      have hdiag : ∀ i : Fin (d + 2), ∑ j : Fin (d + 2),
          (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ =
          ⟪iteratedGradientChain w 1 x (EuclideanSpace.single i 1),
            EuclideanSpace.single i 1⟫_ℝ := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq, one_mul, h2']
        · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hdiag]
      rw [laplacian_eq_trace_iteratedGradientChain_one w x,
        LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (d + 2)) ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [EuclideanSpace.basisFun_apply, real_inner_comm]
    rw [hsum, h1', iteratedGradientChain_zero, inner_neg_left, zero_mul, add_zero]
    have h := hpde x (hsub_sob (hsub_32 hx))
    rw [stationaryDriftOp_apply] at h
    linarith
  have hcz_app := hcz (A := (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)) (lam := 1) one_pos hA1
    (Omega := Ω_sob) (x₀ := x₀) (r := 5 * r / 4) (R := 3 * r / 2) (by linarith) hsub_32
    (a := fun _ ↦ 1) (b := fun x ↦ -k x) (c := fun _ ↦ 0) (ε := 0) (Λ := 1) (β := M_k) (γ := 0)
    aestronglyMeasurable_const (by positivity)
    (ae_of_all _ fun _ _ _ _ ↦ by simp)
    (ae_of_all _ fun _ _ i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
    ((hk_cd.continuousOn.mono (hsub_32.trans hsub_sob)).neg.aestronglyMeasurable
      isOpen_ball.measurableSet)
    (ae_of_all _ fun x hx ↦ by simpa only [norm_neg] using hk_val x (hsub_sob (hsub_32 hx)))
    aestronglyMeasurable_const (ae_of_all _ fun _ _ ↦ by simp) u (fun x ↦ -(f (w x))) hpde_ae
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := L_f0.toNNReal) fun s hs t ht ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal _ hL_f0] using hf_lip s hs t ht).continuousOn
  have hlp_f : lpNorm (fun x ↦ -(f (w x))) 2 (volume.restrict (ball x₀ (3 * r / 2))) ≤
      M_f * V_big :=
    lpNorm_le_const_mul_measure_rpow hM_f measure_ball_lt_top.ne
      (((hf_cont.comp (hw_cd.continuousOn.mono (hsub_32.trans hsub_sob))
        (fun x hx ↦ hw_mem x (hsub_sob (hsub_32 hx)))).neg).aestronglyMeasurable
          isOpen_ball.measurableSet) <| by
      filter_upwards [self_mem_ae_restrict isOpen_ball.measurableSet] with x hx
      simpa [Real.norm_eq_abs] using hf_bdd (w x) (hw_mem x (hsub_sob (hsub_32 hx)))
  have hlp_u : lpNorm (Wkp.value 2 u) 2 (volume.restrict (ball x₀ (3 * r / 2))) ≤ 1 * V_big :=
    lpNorm_le_const_mul_measure_rpow zero_le_one measure_ball_lt_top.ne
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hsub_32 le_rfl)) <| by
      filter_upwards [self_mem_ae_restrict isOpen_ball.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hsub_32 hu] with x hx hux
      rw [hux, Real.norm_eq_abs]
      have hm := hw_mem x (hsub_sob (hsub_32 hx))
      exact abs_le.2 ⟨by linarith [hm.1], hm.2⟩
  have hit2_cont : ContinuousOn (iteratedFDeriv ℝ 2 w) (ball x₀ (2 * r)) :=
    ContinuousOn.continuousOn_iteratedFDeriv hw_cd isOpen_ball le_rfl
  have hlp_eq : lpNorm (Wkp.iteratedGradient 1 u) 2 (volume.restrict (ball x₀ (5 * r / 4))) =
      (eLpNorm (iteratedFDeriv ℝ 2 w) 2 (volume.restrict (ball x₀ (5 * r / 4)))).toReal := by
    rw [lpNorm]
    congr 1
    refine eLpNorm_congr_norm_ae
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hsub_54 le_rfl))
      ((hit2_cont.mono (hsub_54.trans hsub_sob)).aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_54 hD2_ae] with x hx
    rw [hx, norm_iteratedGradientChain]
  have hL2_54 : (eLpNorm (iteratedFDeriv ℝ 2 w) 2
      (volume.restrict (ball x₀ (5 * r / 4)))).toReal ≤ B_L2 := by
    rw [← hlp_eq]
    have hmul : (r / 4) ^ 2 *
        lpNorm (Wkp.iteratedGradient 1 u) 2 (volume.restrict (ball x₀ (5 * r / 4))) ≤
        (C_cz : ℝ) * ((3 * r / 2) ^ 2 * (M_f * V_big) +
          (1 + (1 + M_k * (3 * r / 2) + 0 * (3 * r / 2) ^ 2)) ^ 2 * (1 * V_big)) := by
      have hstep : (3 * r / 2 - 5 * r / 4) ^ 2 = (r / 4) ^ 2 := by ring
      rw [hstep, div_one, div_one] at hcz_app
      exact hcz_app.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hlp_f (by positivity))
          (mul_le_mul_of_nonneg_left hlp_u (by positivity))) C_cz.coe_nonneg)
    exact (le_div_iff₀ (by positivity : 0 < (r / 4) ^ 2)).2 (by linarith)
  -- Step 2: Apply the classical interior Schauder estimate for Poisson's equation.
  have hcthick : cthickening (r / 4) (closedBall x₀ r) ⊆ ball x₀ (2 * r) :=
    (cthickening_subset_thickening' (by positivity) (by linarith) _).trans
      (thickening_closedBall_subset_ball.trans (ball_subset_ball (by linarith)))
  have hthick_sub : thickening (r / 4) (closedBall x₀ r) ⊆ ball x₀ (5 * r / 4) := by
    simpa [show r + r / 4 = 5 * r / 4 by ring] using
      thickening_closedBall_subset_ball (x₀ := x₀) (r := r) (δ := r / 4)
  have hlap_hol : HolderOnWith K_lap (1 / 2) (Δ w) (thickening (r / 4) (closedBall x₀ r)) :=
    holderOnWith_half_laplacian_of_pde hr hM_k hL_f0 hM_g hw_cd hpde hk_cd hk_val hk_fd hf_lip
      hw_mem hg_bdd hg_hol
  have hsch_app := hsch (U := ball x₀ (2 * r)) (S := closedBall x₀ r) (u := w) (K := K_lap)
    (R := r / 4) isOpen_ball hw_cd isBounded_closedBall (by positivity) hcthick hlap_hol
  have hfin_54 : eLpNorm (iteratedFDeriv ℝ 2 w) 2 (volume.restrict (ball x₀ (5 * r / 4))) ≠ ⊤ :=
    ((hit2_cont.mono (closedBall_subset_ball (by linarith : 5 * r / 4 < 2 * r)))
      |>.memLp_restrict_of_subset_isCompact (μ := volume) (isCompact_closedBall x₀ (5 * r / 4))
      isOpen_ball.measurableSet ball_subset_closedBall 2).eLpNorm_ne_top
  have hL2_thick : (eLpNorm (iteratedFDeriv ℝ 2 w) 2
      (volume.restrict (thickening (r / 4) (closedBall x₀ r)))).toReal ≤ B_L2 :=
    (ENNReal.toReal_mono hfin_54
      (eLpNorm_mono_measure _ (Measure.restrict_mono hthick_sub le_rfl))).trans hL2_54
  have hK₂_le : (C_sch * ((K_lap : ℝ) + (r / 4) ^ (-((((d + 1 : ℕ) : ℝ) + 1) / 2 +
      ((1 / 2 : ℝ≥0) : ℝ))) *
      (eLpNorm (iteratedFDeriv ℝ 2 w) 2
        (volume.restrict (thickening (r / 4) (closedBall x₀ r)))).toReal)).toNNReal ≤ K₂ := by
    refine Real.toNNReal_le_toNNReal ?_
    have hcast : (((d + 1 : ℕ) : ℝ) + 1) = (d + 1 : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    dsimp only [K₂_real]
    gcongr
  have hhol_it : HolderOnWith K₂ (1 / 2) (iteratedFDeriv ℝ 2 w) (closedBall x₀ r) :=
    fun x hx y hy ↦ (hsch_app x hx y hy).trans (by gcongr)
  -- Step 3: `L²` averaging gives the uniform pointwise bound on `closedBall x₀ r`, and currying
  -- identifies `iteratedFDeriv ℝ 2 w` with `fderiv ℝ (fderiv ℝ w)` isometrically.
  have hL2_r : (eLpNorm (iteratedFDeriv ℝ 2 w) 2 (volume.restrict (ball x₀ r))).toReal ≤ B_L2 :=
    (ENNReal.toReal_mono hfin_54 (eLpNorm_mono_measure _
      (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))).trans hL2_54
  have hfin_r : eLpNorm (iteratedFDeriv ℝ 2 w) 2 (volume.restrict (ball x₀ r)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_54
      (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))
  refine ⟨(holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two w).2 hhol_it, fun x hx ↦ ?_⟩
  rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two w x, LinearIsometryEquiv.norm_map]
  exact norm_le_of_holderOnWith_and_eLpNorm_le hr hB_L2_nonneg hhol_it hL2_r hfin_r hx

end

end PDE.InteriorSchauder
