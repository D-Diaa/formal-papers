module

public import PaperLib.Analysis.PDE.MongeAmpere.ChordLarge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Small-Distance Boundary Taylor Bounds

This module provides the defining-function upper quadratic bound, the uniform normal boundary
probe, and the Leibniz-free Taylor coefficient bounds at the chord minimizer `m₀` for
small-distance two-point chord separation (`‖p - q‖ ≤ d₀`).

## Main declarations

* `TauCeti.PDE.rho_quad_upper_on_closure` — quadratic upper bound for `ρ` on `closure Ω`.
* `TauCeti.PDE.exists_frontier_normal_probe` — normal boundary probe `y + t • ν ∈ frontier Ω`
  with `|t| ≤ C_t * d ^ 2` for `‖y - m₀‖ ≤ 2 * d` and `⟪y - m₀, ν⟫_ℝ = 0`.
* `TauCeti.PDE.chord_small_taylor_coeffs` — Leibniz-free normal subtraction and quantitative
  bounds on all 2nd-order Taylor coefficients at `m₀`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section SmallDistanceHelpers

/-- Quadratic upper bound on `closure Ω` for a `C²(W)` defining function `ρ` whose Hessian
operator norm is bounded by `C_ρ` on `closure Ω`. -/
theorem rho_quad_upper_on_closure {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩc : Convex ℝ Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {C_ρ : ℝ} (hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closure Ω) (hz : z ∈ closure Ω) :
    ρ z ≤ ρ y + ⟪∇ ρ y, z - y⟫_ℝ + (C_ρ / 2) * ‖z - y‖ ^ 2 := by
  have hcl_conv : Convex ℝ (closure Ω) := hΩc.closure
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, y + τ • (z - y) ∈ closure Ω := fun τ hτ ↦ by
    have heq : y + τ • (z - y) = (1 - τ) • y + τ • z := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact hcl_conv hy hz (by linarith only [hτ.2]) hτ.1 (by ring)
  have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := by
    have hfd := hρ2.fderiv_of_isOpen hWo (m := 1) (by norm_num)
    have heq : ∇ ρ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
        fderiv ℝ ρ := funext fun _ ↦ rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hfd
  let g : ℝ → ℝ := fun τ ↦
    ρ (y + τ • (z - y)) - ρ y - τ * ⟪∇ ρ y, z - y⟫_ℝ - (C_ρ / 2) * τ ^ 2 * ‖z - y‖ ^ 2
  have hg_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (⟪∇ ρ (y + τ • (z - y)) - ∇ ρ y, z - y⟫_ℝ - C_ρ * τ * ‖z - y‖ ^ 2) τ :=
    fun τ hτ ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ y + r • (z - y)) (z - y) τ := by
        simpa using ((hasDerivAt_id' τ).smul_const (z - y)).const_add y
      have hρd : HasGradientAt ρ (∇ ρ (y + τ • (z - y))) (y + τ • (z - y)) :=
        ((hρ2.contDiffAt (hWo.mem_nhds (hclW (hseg τ hτ)))).differentiableAt
          two_ne_zero).hasGradientAt
      have hcomp : HasDerivAt (fun r ↦ ρ (y + r • (z - y)))
          ⟪∇ ρ (y + τ • (z - y)), z - y⟫_ℝ τ := by
        have h := hρd.hasFDerivAt.comp_hasDerivAt τ hline
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
      have hlin : HasDerivAt (fun r : ℝ ↦ r * ⟪∇ ρ y, z - y⟫_ℝ) ⟪∇ ρ y, z - y⟫_ℝ τ := by
        simpa using (hasDerivAt_id' τ).mul_const ⟪∇ ρ y, z - y⟫_ℝ
      have hq : HasDerivAt (fun r : ℝ ↦ (C_ρ / 2) * r ^ 2 * ‖z - y‖ ^ 2)
          (C_ρ * τ * ‖z - y‖ ^ 2) τ := by
        have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * τ) τ := by
          have h := (hasDerivAt_id' τ).mul (hasDerivAt_id' τ)
          convert h using 1
          · funext r; dsimp; ring
          · ring
        have h2 := (hsq.const_mul (C_ρ / 2)).mul_const (‖z - y‖ ^ 2)
        convert h2 using 1; ring
      have hsub := ((hcomp.sub_const (ρ y)).sub hlin).sub hq
      convert hsub using 1
      rw [inner_sub_left]
  have hg_anti : AntitoneOn g (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun τ hτ ↦ (hg_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hg_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        have hτ' : τ ∈ Icc (0 : ℝ) 1 := interior_subset hτ
        rw [(hg_deriv τ hτ').deriv]
        have hlip := hcl_conv.norm_image_sub_le_of_norm_fderiv_le
          (fun w hw ↦ (hgrad_cd.contDiffAt (hWo.mem_nhds (hclW hw))).differentiableAt one_ne_zero)
          hρ_up hy (hseg τ hτ')
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ'.1] at hlip
        have hcs : ⟪∇ ρ (y + τ • (z - y)) - ∇ ρ y, z - y⟫_ℝ ≤ C_ρ * τ * ‖z - y‖ ^ 2 := by
          calc ⟪∇ ρ (y + τ • (z - y)) - ∇ ρ y, z - y⟫_ℝ
              ≤ ‖∇ ρ (y + τ • (z - y)) - ∇ ρ y‖ * ‖z - y‖ := real_inner_le_norm _ _
            _ ≤ (C_ρ * (τ * ‖z - y‖)) * ‖z - y‖ :=
                mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
            _ = C_ρ * τ * ‖z - y‖ ^ 2 := by ring
        linarith only [hcs])
  have h10 := hg_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = ρ z - ρ y - ⟪∇ ρ y, z - y⟫_ℝ - (C_ρ / 2) * ‖z - y‖ ^ 2 := by
    simp [g]
  linarith only [h10, hg0, hg1]

/-- Uniform normal boundary probe: given `m₀ ∈ closure Ω` with `‖∇ ρ m₀‖ ≥ g_min / 2`,
`|ρ m₀| ≤ (C_ρ / 2) * d ^ 2`, and `ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀`, every tangential point `y` with
`‖y - m₀‖ ≤ 2 * d` and `⟪y - m₀, ν⟫_ℝ = 0` hits `frontier Ω` along `ν` at some `t` with
`|t| ≤ (4 / g_min) * (C_ρ / 2 + 4 * M_ρ) * d ^ 2`. -/
theorem exists_frontier_normal_probe {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hWo : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {C_ρ g_min r_W M_ρ d : ℝ}
    (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ) (hd_pos : 0 < d)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hcbW : ∀ z ∈ closure Ω, closedBall z r_W ⊆ W)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖)
    {m₀ : EuclideanSpace ℝ (Fin n)} (hm₀_cl : m₀ ∈ closure Ω)
    (hgm₀_lo : g_min / 2 ≤ ‖∇ ρ m₀‖) (hρm₀_abs : |ρ m₀| ≤ (C_ρ / 2) * d ^ 2)
    (hd_rW : d ≤ r_W / 8) (hd_g : d ≤ g_min / (16 * M_ρ))
    (hd_probe : (C_ρ / 2 + 4 * M_ρ) * d ^ 2 <
      (g_min / 4) * min (r_W / 4) (g_min / (8 * M_ρ)))
    {y : EuclideanSpace ℝ (Fin n)}
    (hy_norm : ‖y - m₀‖ ≤ 2 * d)
    (hy_perp : ⟪y - m₀, ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀⟫_ℝ = 0) :
    ∃ t : ℝ, |t| ≤ (4 / g_min) * (C_ρ / 2 + 4 * M_ρ) * d ^ 2 ∧
      y + t • (‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀) ∈ frontier Ω := by
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM_ρ
  let ν : EuclideanSpace ℝ (Fin n) := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
  have hgm₀_pos : 0 < ‖∇ ρ m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgm₀_pos.le)]
    exact inv_mul_cancel₀ hgm₀_pos.ne'
  have hgrad_ν : ⟪∇ ρ m₀, ν⟫_ℝ = ‖∇ ρ m₀‖ := by
    simp only [ν, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgm₀_pos.ne']
  have hy_grad0 : ⟪∇ ρ m₀, y - m₀⟫_ℝ = 0 := by
    have h1 : ‖∇ ρ m₀‖⁻¹ * ⟪y - m₀, ∇ ρ m₀⟫_ℝ = 0 := by
      simpa [ν, real_inner_smul_right] using hy_perp
    have h2 : ⟪y - m₀, ∇ ρ m₀⟫_ℝ = 0 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hgm₀_pos.ne')
    rwa [real_inner_comm] at h2
  let t_max : ℝ := min (r_W / 4) (g_min / (8 * M_ρ))
  have ht_max : 0 < t_max := lt_min (by positivity) (by positivity)
  have hseg_cb : ∀ t ∈ Icc (-t_max) t_max, y + t • ν ∈ closedBall m₀ r_W := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖y + t • ν - m₀‖ ≤ ‖y - m₀‖ + ‖t • ν‖ := by
      simpa [add_sub_right_comm] using norm_add_le (y - m₀) (t • ν)
    have h2 : ‖t • ν‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
    have ht_abs : |t| ≤ t_max := abs_le.mpr ht
    have ht_rW : t_max ≤ r_W / 4 := min_le_left _ _
    linarith only [h1, h2, hy_norm, ht_abs, ht_rW, hd_rW, hr_W]
  have hsegW : ∀ t ∈ Icc (-t_max) t_max, y + t • ν ∈ W := fun t ht ↦
    hcbW m₀ hm₀_cl (hseg_cb t ht)
  have hderiv_pos : ∀ t ∈ Icc (-t_max) t_max, g_min / 4 ≤ ⟪∇ ρ (y + t • ν), ν⟫_ℝ := fun t ht ↦ by
    have hlip := (hnbhd m₀ hm₀_cl (y + t • ν) (hseg_cb t ht)).2.2.2
    have hdist : ‖y + t • ν - m₀‖ ≤ 2 * d + t_max := by
      have h1 : ‖y + t • ν - m₀‖ ≤ ‖y - m₀‖ + ‖t • ν‖ := by
        simpa [add_sub_right_comm] using norm_add_le (y - m₀) (t • ν)
      have h2 : ‖t • ν‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
      have ht_abs : |t| ≤ t_max := abs_le.mpr ht
      linarith only [h1, h2, hy_norm, ht_abs]
    have hdiff : |⟪∇ ρ (y + t • ν) - ∇ ρ m₀, ν⟫_ℝ| ≤ g_min / 4 := by
      have h1 : |⟪∇ ρ (y + t • ν) - ∇ ρ m₀, ν⟫_ℝ| ≤ M_ρ * (2 * d + t_max) := by
        calc |⟪∇ ρ (y + t • ν) - ∇ ρ m₀, ν⟫_ℝ|
            ≤ ‖∇ ρ (y + t • ν) - ∇ ρ m₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ = ‖∇ ρ (y + t • ν) - ∇ ρ m₀‖ := by rw [hν_norm, mul_one]
          _ ≤ M_ρ * ‖y + t • ν - m₀‖ := hlip
          _ ≤ M_ρ * (2 * d + t_max) := mul_le_mul_of_nonneg_left hdist hM_ρ_pos.le
      have h2 : M_ρ * (2 * d) ≤ g_min / 8 := by
        have h := mul_le_mul_of_nonneg_left hd_g hM_ρ_pos.le
        have heq : M_ρ * (g_min / (16 * M_ρ)) = g_min / 16 := by field_simp [hM_ρ_pos.ne']
        linarith only [h, heq]
      have h3 : M_ρ * t_max ≤ g_min / 8 := by
        have h := mul_le_mul_of_nonneg_left (min_le_right (r_W / 4) (g_min / (8 * M_ρ)))
          hM_ρ_pos.le
        have heq : M_ρ * (g_min / (8 * M_ρ)) = g_min / 8 := by field_simp [hM_ρ_pos.ne']
        linarith only [h, heq]
      linarith only [h1, h2, h3]
    have hsplit : ⟪∇ ρ (y + t • ν), ν⟫_ℝ =
        ⟪∇ ρ m₀, ν⟫_ℝ + ⟪∇ ρ (y + t • ν) - ∇ ρ m₀, ν⟫_ℝ := by
      rw [inner_sub_left]; ring
    linarith only [hsplit, hgrad_ν, hgm₀_lo, (abs_le.mp hdiff).1]
  -- Bound `|ρ y - ρ m₀| ≤ M_ρ * ‖y - m₀‖ ^ 2 ≤ 4 * M_ρ * d ^ 2`.
  have hρ_diff : |ρ y - ρ m₀| ≤ 4 * M_ρ * d ^ 2 := by
    let g : ℝ → ℝ := fun τ ↦ ρ (m₀ + τ • (y - m₀))
    have hseg0 : ∀ τ ∈ Icc (0 : ℝ) 1, m₀ + τ • (y - m₀) ∈ closedBall m₀ r_W := fun τ hτ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ.1]
      have h1 : τ * ‖y - m₀‖ ≤ 1 * (2 * d) :=
        mul_le_mul hτ.2 hy_norm (norm_nonneg _) zero_le_one
      linarith only [h1, hd_rW, hr_W]
    have hg_d : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ⟪∇ ρ (m₀ + τ • (y - m₀)) - ∇ ρ m₀, y - m₀⟫_ℝ τ := fun τ hτ ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ m₀ + r • (y - m₀)) (y - m₀) τ := by
        simpa using ((hasDerivAt_id' τ).smul_const (y - m₀)).const_add m₀
      have hρd : HasGradientAt ρ (∇ ρ (m₀ + τ • (y - m₀))) (m₀ + τ • (y - m₀)) :=
        ((hρ2.contDiffAt (hWo.mem_nhds (hcbW m₀ hm₀_cl (hseg0 τ hτ)))).differentiableAt
          two_ne_zero).hasGradientAt
      have hcomp := hρd.hasFDerivAt.comp_hasDerivAt τ hline
      have heq : ⟪∇ ρ (m₀ + τ • (y - m₀)) - ∇ ρ m₀, y - m₀⟫_ℝ =
          ⟪∇ ρ (m₀ + τ • (y - m₀)), y - m₀⟫_ℝ := by
        rw [inner_sub_left, hy_grad0, sub_zero]
      rw [heq]
      simpa [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hbd_deriv : ∀ τ ∈ Ico (0 : ℝ) 1,
        ‖⟪∇ ρ (m₀ + τ • (y - m₀)) - ∇ ρ m₀, y - m₀⟫_ℝ‖ ≤ M_ρ * ‖y - m₀‖ ^ 2 := fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
      have hlip := (hnbhd m₀ hm₀_cl (m₀ + τ • (y - m₀)) (hseg0 τ hτ')).2.2.2
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at hlip
      rw [Real.norm_eq_abs]
      calc |⟪∇ ρ (m₀ + τ • (y - m₀)) - ∇ ρ m₀, y - m₀⟫_ℝ|
          ≤ ‖∇ ρ (m₀ + τ • (y - m₀)) - ∇ ρ m₀‖ * ‖y - m₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (M_ρ * (τ * ‖y - m₀‖)) * ‖y - m₀‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ ≤ (M_ρ * (1 * ‖y - m₀‖)) * ‖y - m₀‖ := by
            have h1 : τ * ‖y - m₀‖ ≤ 1 * ‖y - m₀‖ :=
              mul_le_mul_of_nonneg_right hτ.2.le (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM_ρ_pos.le)
              (norm_nonneg _)
        _ = M_ρ * ‖y - m₀‖ ^ 2 := by ring
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun τ hτ ↦ (hg_d τ hτ).hasDerivWithinAt)
      hbd_deriv
    have h1 : |ρ y - ρ m₀| ≤ M_ρ * ‖y - m₀‖ ^ 2 := by
      simpa [g, Real.norm_eq_abs] using hmvt
    have hsq : ‖y - m₀‖ ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
    calc |ρ y - ρ m₀| ≤ M_ρ * ‖y - m₀‖ ^ 2 := h1
      _ ≤ M_ρ * (2 * d) ^ 2 := mul_le_mul_of_nonneg_left hsq hM_ρ_pos.le
      _ = 4 * M_ρ * d ^ 2 := by ring
  have hρy_le : |ρ y| ≤ (C_ρ / 2 + 4 * M_ρ) * d ^ 2 := by
    have htri : |ρ y| ≤ |ρ y - ρ m₀| + |ρ m₀| := by
      simpa [sub_add_cancel] using abs_add_le (ρ y - ρ m₀) (ρ m₀)
    linarith only [htri, hρ_diff, hρm₀_abs]
  have hρy_lt : |ρ y| < (g_min / 4) * t_max := lt_of_le_of_lt hρy_le hd_probe
  obtain ⟨t, ht_le, ht_fr⟩ := exists_frontier_along_normal hΩo hWo hρ2 hmem ht_max
    (by positivity : 0 < g_min / 4) hsegW hderiv_pos hρy_lt
  refine ⟨t, ?_, ht_fr⟩
  have hdiv : |ρ y| / (g_min / 4) ≤ (4 / g_min) * (C_ρ / 2 + 4 * M_ρ) * d ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hρy_le (by positivity : (0 : ℝ) ≤ g_min / 4)
    have h2 : (C_ρ / 2 + 4 * M_ρ) * d ^ 2 / (g_min / 4) =
        (4 / g_min) * (C_ρ / 2 + 4 * M_ρ) * d ^ 2 := by field_simp [hg_min.ne']
    linarith only [h1, h2]
  exact ht_le.trans hdiv

/-- Step 1 of `chord_small_taylor_coeffs`: Leibniz-free normal subtraction and 3rd-order Taylor
approximation on `frontier Ω` around the chord minimizer `m₀`. -/
private lemma chord_small_poly_approx {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {g_min r_W M_ρ D_Ω : ℝ}
    (hg_min : 0 < g_min) (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖)
    {M_all : ℝ} (hM_all : 1 ≤ M_all)
    {ut phit : EuclideanSpace ℝ (Fin n) → ℝ}
    (hphit_c : ContinuousOn phit (closure Ω)) (hphit_cd : ContDiffOn ℝ 3 phit Ω)
    (hphit_bd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all)
    (hut_eq : Set.EqOn ut phit (frontier Ω))
    {m₀ e : EuclideanSpace ℝ (Fin n)} (hm₀ : m₀ ∈ Ω)
    (he_norm : ‖e‖ = 1) (hgrad_e0 : ⟪∇ ρ m₀, e⟫_ℝ = 0)
    (hgm₀_lo : g_min / 2 ≤ ‖∇ ρ m₀‖) :
    let ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
    let M_H0 := M_all + (2 * M_all / g_min) * M_ρ
    let C_R := M_all / 6 + (2 * M_all / g_min) * (M_ρ / 6) +
      (4 * M_H0 / g_min) * (M_ρ / 2 + (M_ρ / 6) * D_Ω)
    let lam0 := fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖
    let H_0 := fderiv ℝ (fderiv ℝ phit) m₀ - lam0 • fderiv ℝ (fderiv ℝ ρ) m₀
    let lam1 := H_0 e ν / ‖∇ ρ m₀‖
    let L' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ‖∇ ρ m₀‖⁻¹ • (H_0 ν)
    let c0 := phit m₀ - lam0 * ρ m₀
    let c1 := fderiv ℝ phit m₀ e - lam1 * ρ m₀
    let c2 := (1 / 2) * H_0 e e
    let g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fderiv ℝ phit m₀ - (ρ m₀) • L'
    let h' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := H_0 e
    let q_ν := (1 / 2) * H_0 ν ν
    ‖H_0‖ ≤ M_H0 ∧ (∀ u w, H_0 u w = H_0 w u) ∧ |q_ν| ≤ M_H0 / 2 ∧
      (∀ z ∈ frontier Ω,
        |ut z - (c0 + c1 * ⟪e, z - m₀⟫_ℝ + c2 * ⟪e, z - m₀⟫_ℝ ^ 2 +
          g' ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e) +
          ⟪e, z - m₀⟫_ℝ * h' ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e) +
          q_ν * ⟪ν, z - m₀⟫_ℝ ^ 2 +
          (1 / 2) * H_0 ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e)
            ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e))| ≤
        C_R * ‖z - m₀‖ ^ 3) := by
  intro ν M_H0 C_R lam0 H_0 lam1 L' c0 c1 c2 g' h' q_ν
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM_ρ
  have hM_all_pos : 0 < M_all := lt_of_lt_of_le zero_lt_one hM_all
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hm₀_cl : m₀ ∈ closure Ω := subset_closure hm₀
  have hgm₀_pos : 0 < ‖∇ ρ m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgm₀_pos.le)]
    exact inv_mul_cancel₀ hgm₀_pos.ne'
  have hν2 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm]; ring
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; ring
  have hνe : ⟪ν, e⟫_ℝ = 0 := by
    simp only [ν, real_inner_smul_left, hgrad_e0, mul_zero]
  have heν : ⟪e, ν⟫_ℝ = 0 := by rw [real_inner_comm, hνe]
  let G_φ := fderiv ℝ phit m₀
  let H_φ := fderiv ℝ (fderiv ℝ phit) m₀
  let G_ρ := fderiv ℝ ρ m₀
  let H_ρ := fderiv ℝ (fderiv ℝ ρ) m₀
  have hGφ_bd : ‖G_φ‖ ≤ M_all := by
    simpa [G_φ, norm_iteratedFDeriv_one] using hphit_bd 1 (by omega) m₀ hm₀
  have hHφ_bd : ‖H_φ‖ ≤ M_all := by
    simpa [H_φ, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv] using
      hphit_bd 2 (by omega) m₀ hm₀
  have hHρ_bd : ‖H_ρ‖ ≤ M_ρ := by
    simpa [H_ρ, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv] using
      (hnbhd m₀ hm₀_cl m₀ (Metric.mem_closedBall_self hr_W.le)).1 2 (by omega)
  have hHφ_sym : ∀ u w, H_φ u w = H_φ w u :=
    (hphit_cd.contDiffAt (hΩ.isOpen.mem_nhds hm₀)).isSymmSndFDerivAt (by norm_num)
  have hHρ_sym : ∀ u w, H_ρ u w = H_ρ w u :=
    (hρ3.contDiffAt (hWo.mem_nhds (hclW hm₀_cl))).isSymmSndFDerivAt (by norm_num)
  have hGρ_eq : ∀ v, G_ρ v = ‖∇ ρ m₀‖ * ⟪ν, v⟫_ℝ := fun v ↦ by
    have hd : DifferentiableAt ℝ ρ m₀ :=
      (hρ2.contDiffAt (hWo.mem_nhds (hclW hm₀_cl))).differentiableAt two_ne_zero
    have h1 : G_ρ v = ⟪∇ ρ m₀, v⟫_ℝ := by
      simp only [G_ρ, hd.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    rw [h1]
    simp only [ν, real_inner_smul_left]
    field_simp [hgm₀_pos.ne']
  have hlam0_abs : |lam0| ≤ 2 * M_all / g_min := by
    have hnum : |G_φ ν| ≤ M_all := by
      calc |G_φ ν| = ‖G_φ ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖G_φ‖ * ‖ν‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖G_φ‖ := by rw [hν_norm, mul_one]
        _ ≤ M_all := hGφ_bd
    have h1 : |lam0| = |G_φ ν| / ‖∇ ρ m₀‖ := by
      simp only [lam0, G_φ, abs_div, abs_of_pos hgm₀_pos]
    rw [h1]
    calc |G_φ ν| / ‖∇ ρ m₀‖ ≤ M_all / (g_min / 2) :=
          div_le_div₀ hM_all_pos.le hnum (by positivity) hgm₀_lo
      _ = 2 * M_all / g_min := by field_simp [hg_min.ne']
  have hH0_bd : ‖H_0‖ ≤ M_H0 := by
    calc ‖H_0‖ ≤ ‖H_φ‖ + ‖lam0 • H_ρ‖ := norm_sub_le _ _
      _ = ‖H_φ‖ + |lam0| * ‖H_ρ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M_all + (2 * M_all / g_min) * M_ρ :=
          add_le_add hHφ_bd (mul_le_mul hlam0_abs hHρ_bd (norm_nonneg _) (by positivity))
  have hH0_sym : ∀ u w, H_0 u w = H_0 w u := fun u w ↦ by
    simp only [H_0, H_φ, H_ρ, sub_apply, smul_apply, smul_eq_mul, hHφ_sym u w, hHρ_sym u w]
  have htay_φ : ∀ x ∈ closure Ω,
      |phit x - (phit m₀ + G_φ (x - m₀) + (1 / 2) * H_φ (x - m₀) (x - m₀))| ≤
        (M_all / 6) * ‖x - m₀‖ ^ 3 := fun x hx ↦
    taylor3_from_interior hΩ.isOpen hΩ.convex hphit_c hphit_cd (hphit_bd 3 le_rfl) hm₀ hx
  have htay_ρ : ∀ x ∈ closure Ω,
      |ρ x - (ρ m₀ + G_ρ (x - m₀) + (1 / 2) * H_ρ (x - m₀) (x - m₀))| ≤
        (M_ρ / 6) * ‖x - m₀‖ ^ 3 := fun x hx ↦
    taylor3_from_interior hΩ.isOpen hΩ.convex (hρ3.continuousOn.mono hclW)
      (hρ3.mono (subset_closure.trans hclW))
      (fun y hy ↦ (hnbhd y (subset_closure hy) y (Metric.mem_closedBall_self hr_W.le)).1 3 le_rfl)
      hm₀ hx
  have hlam1_abs : |lam1| ≤ 2 * M_H0 / g_min := by
    have hnum : |H_0 e ν| ≤ M_H0 := by
      calc |H_0 e ν| = ‖H_0 e ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H_0 e‖ * ‖ν‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H_0‖ * ‖e‖) * ‖ν‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H_0‖ := by rw [he_norm, hν_norm, mul_one, mul_one]
        _ ≤ M_H0 := hH0_bd
    have h1 : |lam1| = |H_0 e ν| / ‖∇ ρ m₀‖ := by
      simp only [lam1, abs_div, abs_of_pos hgm₀_pos]
    rw [h1]
    calc |H_0 e ν| / ‖∇ ρ m₀‖ ≤ M_H0 / (g_min / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hgm₀_lo
      _ = 2 * M_H0 / g_min := by field_simp [hg_min.ne']
  have hL'_bd : ‖L'‖ ≤ 2 * M_H0 / g_min := by
    have h1 : ‖H_0 ν‖ ≤ M_H0 := by
      calc ‖H_0 ν‖ ≤ ‖H_0‖ * ‖ν‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖H_0‖ := by rw [hν_norm, mul_one]
        _ ≤ M_H0 := hH0_bd
    calc ‖L'‖ = ‖∇ ρ m₀‖⁻¹ * ‖H_0 ν‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgm₀_pos.le)]
      _ = ‖H_0 ν‖ / ‖∇ ρ m₀‖ := by rw [inv_mul_eq_div]
      _ ≤ M_H0 / (g_min / 2) := div_le_div₀ (by positivity) h1 (by positivity) hgm₀_lo
      _ = 2 * M_H0 / g_min := by field_simp [hg_min.ne']
  have hqν_bd : |q_ν| ≤ M_H0 / 2 := by
    have hnum : |H_0 ν ν| ≤ M_H0 := by
      calc |H_0 ν ν| = ‖H_0 ν ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H_0 ν‖ * ‖ν‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H_0‖ * ‖ν‖) * ‖ν‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H_0‖ := by rw [hν_norm, mul_one, mul_one]
        _ ≤ M_H0 := hH0_bd
    simp only [q_ν, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hnum]
  refine ⟨hH0_bd, hH0_sym, hqν_bd, fun z hz ↦ ?_⟩
  let x₁ := ⟪ν, z - m₀⟫_ℝ
  let s := ⟪e, z - m₀⟫_ℝ
  let v' := (z - m₀) - x₁ • ν - s • e
  change |ut z - (c0 + c1 * s + c2 * s ^ 2 + g' v' + s * h' v' + q_ν * x₁ ^ 2 +
    (1 / 2) * H_0 v' v')| ≤ C_R * ‖z - m₀‖ ^ 3
  have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
  have hdec : z - m₀ = x₁ • ν + s • e + v' := by simp only [v']; abel
  have hs_le : |s| ≤ ‖z - m₀‖ := by
    calc |s| ≤ ‖e‖ * ‖z - m₀‖ := abs_real_inner_le_norm _ _
      _ = ‖z - m₀‖ := by rw [he_norm, one_mul]
  have hv'_le : ‖v'‖ ≤ ‖z - m₀‖ := by
    have hsq : ‖v'‖ ^ 2 = ‖z - m₀‖ ^ 2 - x₁ ^ 2 - s ^ 2 := by
      dsimp only [v', x₁, s]
      generalize z - m₀ = u
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hν2, he2, hνe, heν, real_inner_comm u ν, real_inner_comm u e]
      rw [real_inner_self_eq_norm_sq]; ring
    have hle : ‖v'‖ ^ 2 ≤ ‖z - m₀‖ ^ 2 := by
      linarith only [hsq, sq_nonneg x₁, sq_nonneg s]
    nlinarith only [hle, norm_nonneg v', norm_nonneg (z - m₀)]
  let Tφ := phit m₀ + G_φ (z - m₀) + (1 / 2) * H_φ (z - m₀) (z - m₀)
  let Tρ := ρ m₀ + G_ρ (z - m₀) + (1 / 2) * H_ρ (z - m₀) (z - m₀)
  let Q := c0 + c1 * s + c2 * s ^ 2 + g' v' + s * h' v' + q_ν * x₁ ^ 2 + (1 / 2) * H_0 v' v'
  have hQ_eq : Tφ - lam0 * Tρ - (lam1 * s + L' v') * (ρ m₀ + G_ρ (z - m₀)) = Q := by
    have hGφ_exp : G_φ (z - m₀) = x₁ * G_φ ν + s * G_φ e + G_φ v' := by
      conv_lhs => rw [hdec]
      simp only [map_add, map_smul, smul_eq_mul]
    have hGρ_z : G_ρ (z - m₀) = ‖∇ ρ m₀‖ * x₁ := hGρ_eq (z - m₀)
    have hlam0_cancel : lam0 * ‖∇ ρ m₀‖ = G_φ ν := div_mul_cancel₀ _ hgm₀_pos.ne'
    have hlam1_cancel : lam1 * ‖∇ ρ m₀‖ = H_0 e ν := div_mul_cancel₀ _ hgm₀_pos.ne'
    have hL'_cancel : L' v' * ‖∇ ρ m₀‖ = H_0 ν v' := by
      simp only [L', smul_apply, smul_eq_mul]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hgm₀_pos.ne', one_mul]
    have hH0_diff : H_φ (z - m₀) (z - m₀) - lam0 * H_ρ (z - m₀) (z - m₀) =
        H_0 (z - m₀) (z - m₀) := by
      simp only [H_0, H_φ, H_ρ, sub_apply, smul_apply, smul_eq_mul]
    have hH0_exp : H_0 (z - m₀) (z - m₀) =
        x₁ ^ 2 * H_0 ν ν + s ^ 2 * H_0 e e + H_0 v' v' +
        2 * x₁ * s * H_0 e ν + 2 * x₁ * H_0 ν v' + 2 * s * H_0 e v' := by
      conv_lhs => rw [hdec]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hH0_sym ν e, hH0_sym v' ν, hH0_sym v' e]; ring
    have hg'_v : g' v' = G_φ v' - ρ m₀ * L' v' := by
      simp only [g', G_φ, sub_apply, smul_apply, smul_eq_mul]
    have hh'_v : h' v' = H_0 e v' := rfl
    have hcomb : Tφ - lam0 * Tρ = (phit m₀ - lam0 * ρ m₀) +
        (G_φ (z - m₀) - lam0 * G_ρ (z - m₀)) + (1 / 2) * H_0 (z - m₀) (z - m₀) := by
      simp only [Tφ, Tρ]; linarith only [hH0_diff]
    rw [hcomb, hGφ_exp, hGρ_z, hH0_exp]
    simp only [Q, c0, c1, c2, q_ν, G_φ, hg'_v, hh'_v]
    have h1 : lam0 * (‖∇ ρ m₀‖ * x₁) = x₁ * fderiv ℝ phit m₀ ν := by
      calc lam0 * (‖∇ ρ m₀‖ * x₁) = x₁ * (lam0 * ‖∇ ρ m₀‖) := by ring
        _ = x₁ * fderiv ℝ phit m₀ ν := by rw [hlam0_cancel]
    have h2 : lam1 * s * (‖∇ ρ m₀‖ * x₁) = x₁ * s * H_0 e ν := by
      calc lam1 * s * (‖∇ ρ m₀‖ * x₁) = x₁ * s * (lam1 * ‖∇ ρ m₀‖) := by ring
        _ = x₁ * s * H_0 e ν := by rw [hlam1_cancel]
    have h3 : L' v' * (‖∇ ρ m₀‖ * x₁) = x₁ * H_0 ν v' := by
      calc L' v' * (‖∇ ρ m₀‖ * x₁) = x₁ * (L' v' * ‖∇ ρ m₀‖) := by ring
        _ = x₁ * H_0 ν v' := by rw [hL'_cancel]
    linarith only [h1, h2, h3]
  have hut_z : ut z = phit z - (lam0 + lam1 * s + L' v') * ρ z := by
    rw [hut_eq hz, hρ_fr z hz, mul_zero, sub_zero]
  have hsplit : ut z - Q = (phit z - Tφ) - lam0 * (ρ z - Tρ) -
      (lam1 * s + L' v') * ((1 / 2) * H_ρ (z - m₀) (z - m₀) + (ρ z - Tρ)) := by
    rw [hut_z, ← hQ_eq]
    simp only [Tρ]; ring
  have h1 := htay_φ z hz_cl
  have h2 := htay_ρ z hz_cl
  have hcoeff : |lam1 * s + L' v'| ≤ (4 * M_H0 / g_min) * ‖z - m₀‖ := by
    have ha : |lam1 * s| ≤ (2 * M_H0 / g_min) * ‖z - m₀‖ := by
      rw [abs_mul]
      exact mul_le_mul hlam1_abs hs_le (abs_nonneg _) (by positivity)
    have hb : |L' v'| ≤ (2 * M_H0 / g_min) * ‖z - m₀‖ := by
      calc |L' v'| = ‖L' v'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖L'‖ * ‖v'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * M_H0 / g_min) * ‖z - m₀‖ :=
            mul_le_mul hL'_bd hv'_le (norm_nonneg _) (by positivity)
    calc |lam1 * s + L' v'| ≤ |lam1 * s| + |L' v'| := abs_add_le _ _
      _ ≤ (2 * M_H0 / g_min) * ‖z - m₀‖ + (2 * M_H0 / g_min) * ‖z - m₀‖ := add_le_add ha hb
      _ = (4 * M_H0 / g_min) * ‖z - m₀‖ := by ring
  have hHρ_z : |(1 / 2) * H_ρ (z - m₀) (z - m₀)| ≤ (M_ρ / 2) * ‖z - m₀‖ ^ 2 := by
    have hq : |H_ρ (z - m₀) (z - m₀)| ≤ M_ρ * ‖z - m₀‖ ^ 2 := by
      calc |H_ρ (z - m₀) (z - m₀)| = ‖H_ρ (z - m₀) (z - m₀)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H_ρ (z - m₀)‖ * ‖z - m₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H_ρ‖ * ‖z - m₀‖) * ‖z - m₀‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M_ρ * ‖z - m₀‖) * ‖z - m₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hHρ_bd (norm_nonneg _)) (norm_nonneg _)
        _ = M_ρ * ‖z - m₀‖ ^ 2 := by ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hq]
  have hzm_D : ‖z - m₀‖ ≤ D_Ω := hdiam z hz_cl m₀ hm₀_cl
  have hrem_ρ : |(1 / 2) * H_ρ (z - m₀) (z - m₀) + (ρ z - Tρ)| ≤
      (M_ρ / 2 + (M_ρ / 6) * D_Ω) * ‖z - m₀‖ ^ 2 := by
    have hcub : (M_ρ / 6) * ‖z - m₀‖ ^ 3 ≤ ((M_ρ / 6) * D_Ω) * ‖z - m₀‖ ^ 2 := by
      have hp3 : ‖z - m₀‖ ^ 3 = ‖z - m₀‖ * ‖z - m₀‖ ^ 2 := by ring
      rw [hp3]
      have ha := mul_le_mul_of_nonneg_left hzm_D (by positivity : (0 : ℝ) ≤ M_ρ / 6)
      have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖z - m₀‖)
      linarith only [hb]
    have htri := abs_add_le ((1 / 2) * H_ρ (z - m₀) (z - m₀)) (ρ z - Tρ)
    linarith only [htri, hHρ_z, h2, hcub]
  have hterm3 : |(lam1 * s + L' v') * ((1 / 2) * H_ρ (z - m₀) (z - m₀) + (ρ z - Tρ))| ≤
      ((4 * M_H0 / g_min) * (M_ρ / 2 + (M_ρ / 6) * D_Ω)) * ‖z - m₀‖ ^ 3 := by
    rw [abs_mul]
    calc |lam1 * s + L' v'| * |(1 / 2) * H_ρ (z - m₀) (z - m₀) + (ρ z - Tρ)|
        ≤ ((4 * M_H0 / g_min) * ‖z - m₀‖) *
            ((M_ρ / 2 + (M_ρ / 6) * D_Ω) * ‖z - m₀‖ ^ 2) :=
          mul_le_mul hcoeff hrem_ρ (abs_nonneg _) (by positivity)
      _ = ((4 * M_H0 / g_min) * (M_ρ / 2 + (M_ρ / 6) * D_Ω)) * ‖z - m₀‖ ^ 3 := by ring
  have hterm2 : |lam0 * (ρ z - Tρ)| ≤ ((2 * M_all / g_min) * (M_ρ / 6)) * ‖z - m₀‖ ^ 3 := by
    rw [abs_mul]
    calc |lam0| * |ρ z - Tρ| ≤ (2 * M_all / g_min) * ((M_ρ / 6) * ‖z - m₀‖ ^ 3) :=
          mul_le_mul hlam0_abs h2 (abs_nonneg _) (by positivity)
      _ = ((2 * M_all / g_min) * (M_ρ / 6)) * ‖z - m₀‖ ^ 3 := by ring
  have htri1 := abs_sub ((phit z - Tφ) - lam0 * (ρ z - Tρ))
    ((lam1 * s + L' v') * ((1 / 2) * H_ρ (z - m₀) (z - m₀) + (ρ z - Tρ)))
  have htri2 := abs_sub (phit z - Tφ) (lam0 * (ρ z - Tρ))
  change |ut z - Q| ≤ C_R * ‖z - m₀‖ ^ 3
  rw [hsplit]
  have hCR_eq : (M_all / 6) * ‖z - m₀‖ ^ 3 +
      ((2 * M_all / g_min) * (M_ρ / 6)) * ‖z - m₀‖ ^ 3 +
      ((4 * M_H0 / g_min) * (M_ρ / 2 + (M_ρ / 6) * D_Ω)) * ‖z - m₀‖ ^ 3 =
      C_R * ‖z - m₀‖ ^ 3 := by simp only [C_R]; ring
  linarith only [htri1, htri2, h1, hterm2, hterm3, hCR_eq]

/-- Step 2 of `chord_small_taylor_coeffs`: bound `|c0|, |c1|, |c2|` and `|P p_n|, |P q_n|` from
the frontier polynomial approximation and normal probes at `s = 0` and `s = q_n + d`. -/
private lemma chord_small_quad_coeffs {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ut : EuclideanSpace ℝ (Fin n) → ℝ}
    (hut_nn : ∀ x ∈ closure Ω, 0 ≤ ut x)
    {m₀ p q e ν : EuclideanSpace ℝ (Fin n)} {p_n q_n d c_s C_t M_H0 C_R : ℝ}
    (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω)
    (hd_pos : 0 < d) (hd_le1 : d ≤ 1) (hc_s : 0 < c_s)
    (hM_H0 : 0 ≤ M_H0) (hC_R : 0 ≤ C_R)
    (hd_Ct : C_t * d ≤ 1)
    (he_norm : ‖e‖ = 1) (hν_norm : ‖ν‖ = 1) (hνe : ⟪ν, e⟫_ℝ = 0)
    (hp_diff : p - m₀ = p_n • e) (hq_diff : q - m₀ = q_n • e) (hq_sub_p : q_n - p_n = d)
    (hpn_lo : c_s * d ≤ -p_n) (hpn_hi : -p_n ≤ d)
    (hqn_lo : c_s * d ≤ q_n) (hqn_hi : q_n ≤ d)
    (hM_p : ut p ≤ d ^ 3) (hM_q : ut q ≤ d ^ 3)
    (hprobe : ∀ y : EuclideanSpace ℝ (Fin n), ‖y - m₀‖ ≤ 2 * d → ⟪y - m₀, ν⟫_ℝ = 0 →
      ∃ t : ℝ, |t| ≤ C_t * d ^ 2 ∧ y + t • ν ∈ frontier Ω)
    {c0 c1 c2 q_ν : ℝ} {g' h' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {H_0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hqν_bd : |q_ν| ≤ M_H0 / 2)
    (hψ_approx : ∀ z ∈ frontier Ω,
      |ut z - (c0 + c1 * ⟪e, z - m₀⟫_ℝ + c2 * ⟪e, z - m₀⟫_ℝ ^ 2 +
        g' ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e) +
        ⟪e, z - m₀⟫_ℝ * h' ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e) +
        q_ν * ⟪ν, z - m₀⟫_ℝ ^ 2 +
        (1 / 2) * H_0 ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e)
          ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e))| ≤
      C_R * ‖z - m₀‖ ^ 3) :
    let K_3 := (M_H0 / 2) * C_t ^ 2 + C_R
    let K_4 := (M_H0 / 2) * C_t ^ 2 + 27 * C_R
    let C_c2 := max ((2 * (1 + C_R) + K_3) / c_s ^ 2) ((3 + 3 * C_R + K_4) / 2)
    let C_c1 := 2 * (1 + C_R) + C_c2
    let C_c0 := (1 + C_R) + C_c1 + C_c2
    |c0 + c1 * p_n + c2 * p_n ^ 2| ≤ (1 + C_R) * d ^ 3 ∧
      |c0 + c1 * q_n + c2 * q_n ^ 2| ≤ (1 + C_R) * d ^ 3 ∧
      |c0| ≤ C_c0 * d ^ 3 ∧ |c1| ≤ C_c1 * d ^ 2 ∧ |c2| ≤ C_c2 * d := by
  intro K_3 K_4 C_c2 C_c1 C_c0
  have hν2 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm]; ring
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; ring
  have heν : ⟪e, ν⟫_ℝ = 0 := by rw [real_inner_comm, hνe]
  have hcsd : 0 < c_s * d := mul_pos hc_s hd_pos
  have hnp_pos : 0 < -p_n := lt_of_lt_of_le hcsd hpn_lo
  have hq_pos : 0 < q_n := lt_of_lt_of_le hcsd hqn_lo
  let P : ℝ → ℝ := fun s ↦ c0 + c1 * s + c2 * s ^ 2
  have hPp_abs : |P p_n| ≤ (1 + C_R) * d ^ 3 := by
    have h := hψ_approx p hp
    have hx1 : ⟪ν, p - m₀⟫_ℝ = 0 := by rw [hp_diff, real_inner_smul_right, hνe, mul_zero]
    have hs : ⟪e, p - m₀⟫_ℝ = p_n := by rw [hp_diff, real_inner_smul_right, he2, mul_one]
    have hv : (p - m₀) - ⟪ν, p - m₀⟫_ℝ • ν - ⟪e, p - m₀⟫_ℝ • e = 0 := by
      rw [hx1, hs, zero_smul, sub_zero, hp_diff, sub_self]
    have hnorm : ‖p - m₀‖ ≤ d := by
      rw [hp_diff, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (by linarith only [hnp_pos])]
      exact hpn_hi
    have hcub : ‖p - m₀‖ ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnorm 3
    rw [hv, hx1, hs] at h
    simp only [map_zero, mul_zero, zero_pow two_ne_zero, add_zero] at h
    have h1 : |ut p - P p_n| ≤ C_R * d ^ 3 :=
      h.trans (mul_le_mul_of_nonneg_left hcub hC_R)
    have hnn := hut_nn p (frontier_subset_closure hp)
    rw [abs_le] at h1 ⊢
    constructor <;> linarith only [h1.1, h1.2, hnn, hM_p]
  have hPq_abs : |P q_n| ≤ (1 + C_R) * d ^ 3 := by
    have h := hψ_approx q hq
    have hx1 : ⟪ν, q - m₀⟫_ℝ = 0 := by rw [hq_diff, real_inner_smul_right, hνe, mul_zero]
    have hs : ⟪e, q - m₀⟫_ℝ = q_n := by rw [hq_diff, real_inner_smul_right, he2, mul_one]
    have hv : (q - m₀) - ⟪ν, q - m₀⟫_ℝ • ν - ⟪e, q - m₀⟫_ℝ • e = 0 := by
      rw [hx1, hs, zero_smul, sub_zero, hq_diff, sub_self]
    have hnorm : ‖q - m₀‖ ≤ d := by
      rw [hq_diff, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hq_pos]
      exact hqn_hi
    have hcub : ‖q - m₀‖ ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnorm 3
    rw [hv, hx1, hs] at h
    simp only [map_zero, mul_zero, zero_pow two_ne_zero, add_zero] at h
    have h1 : |ut q - P q_n| ≤ C_R * d ^ 3 :=
      h.trans (mul_le_mul_of_nonneg_left hcub hC_R)
    have hnn := hut_nn q (frontier_subset_closure hq)
    rw [abs_le] at h1 ⊢
    constructor <;> linarith only [h1.1, h1.2, hnn, hM_q]
  have hqt_bd : ∀ t : ℝ, |t| ≤ C_t * d ^ 2 → |q_ν * t ^ 2| ≤ ((M_H0 / 2) * C_t ^ 2) * d ^ 3 := by
    intro t ht
    rw [abs_mul, abs_pow]
    have ht_sq : |t| ^ 2 ≤ C_t ^ 2 * d ^ 4 := by
      have h1 : |t| ^ 2 ≤ (C_t * d ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      linarith only [h1, show (C_t * d ^ 2) ^ 2 = C_t ^ 2 * d ^ 4 by ring]
    have hd4 : d ^ 4 ≤ d ^ 3 := by
      have := mul_le_mul_of_nonneg_right hd_le1 (pow_nonneg hd_pos.le 3)
      linarith only [this, show d * d ^ 3 = d ^ 4 by ring]
    calc |q_ν| * |t| ^ 2 ≤ (M_H0 / 2) * (C_t ^ 2 * d ^ 4) :=
          mul_le_mul hqν_bd ht_sq (sq_nonneg _) (by positivity)
      _ ≤ (M_H0 / 2) * (C_t ^ 2 * d ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd4 (sq_nonneg _)) (by positivity)
      _ = ((M_H0 / 2) * C_t ^ 2) * d ^ 3 := by ring
  have hP0_lo : -K_3 * d ^ 3 ≤ P 0 := by
    obtain ⟨t₃, ht₃, hz₃⟩ := hprobe m₀ (by simp [hd_pos.le]) (by simp)
    let z₃ := m₀ + t₃ • ν
    have h := hψ_approx z₃ hz₃
    have hx1 : ⟪ν, z₃ - m₀⟫_ℝ = t₃ := by
      simp only [z₃, add_sub_cancel_left, real_inner_smul_right, hν2, mul_one]
    have hs : ⟪e, z₃ - m₀⟫_ℝ = 0 := by
      simp only [z₃, add_sub_cancel_left, real_inner_smul_right, heν, mul_zero]
    have hv : (z₃ - m₀) - ⟪ν, z₃ - m₀⟫_ℝ • ν - ⟪e, z₃ - m₀⟫_ℝ • e = 0 := by
      rw [hx1, hs, zero_smul, sub_zero]; simp only [z₃, add_sub_cancel_left, sub_self]
    have ht₃_le : |t₃| ≤ d := by
      have h1 : C_t * d ^ 2 = (C_t * d) * d := by ring
      have h2 : (C_t * d) * d ≤ 1 * d := mul_le_mul_of_nonneg_right hd_Ct hd_pos.le
      linarith only [ht₃, h1, h2]
    have hnorm3 : ‖z₃ - m₀‖ ≤ d := by
      simpa [z₃, norm_smul, Real.norm_eq_abs, hν_norm] using ht₃_le
    have hq_bd := hqt_bd t₃ ht₃
    have hcub3 : C_R * ‖z₃ - m₀‖ ^ 3 ≤ C_R * d ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm3 3) hC_R
    rw [hv, hx1, hs] at h
    simp only [map_zero, mul_zero, zero_pow two_ne_zero, add_zero] at h
    have hnn := hut_nn z₃ (frontier_subset_closure hz₃)
    have hup := (abs_le.mp h).2
    have hq_up := (abs_le.mp hq_bd).2
    have hP0 : P 0 = c0 := by simp [P]
    have hK3_eq : ((M_H0 / 2) * C_t ^ 2) * d ^ 3 + C_R * d ^ 3 = K_3 * d ^ 3 := by
      simp only [K_3]; ring
    linarith only [hnn, hup, hq_up, hcub3, hP0, hK3_eq]
  have hP4_lo : -K_4 * d ^ 3 ≤ P (q_n + d) := by
    let y₄ := m₀ + (q_n + d) • e
    have hy₄_norm : ‖y₄ - m₀‖ ≤ 2 * d := by
      rw [show y₄ - m₀ = (q_n + d) • e by simp [y₄], norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith only [hq_pos, hd_pos])]
      linarith only [hqn_hi]
    have hy₄_perp : ⟪y₄ - m₀, ν⟫_ℝ = 0 := by
      rw [show y₄ - m₀ = (q_n + d) • e by simp [y₄], real_inner_smul_left, heν, mul_zero]
    obtain ⟨t₄, ht₄, hz₄⟩ := hprobe y₄ hy₄_norm hy₄_perp
    let z₄ := y₄ + t₄ • ν
    have h := hψ_approx z₄ hz₄
    have hz4_sub : z₄ - m₀ = (q_n + d) • e + t₄ • ν := by simp only [z₄, y₄]; abel
    have hx1 : ⟪ν, z₄ - m₀⟫_ℝ = t₄ := by
      rw [hz4_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right, hνe, hν2]; ring
    have hs : ⟪e, z₄ - m₀⟫_ℝ = q_n + d := by
      rw [hz4_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right, he2, heν]; ring
    have hv : (z₄ - m₀) - ⟪ν, z₄ - m₀⟫_ℝ • ν - ⟪e, z₄ - m₀⟫_ℝ • e = 0 := by
      rw [hx1, hs, hz4_sub]; abel
    have ht₄_le : |t₄| ≤ d := by
      have h1 : C_t * d ^ 2 = (C_t * d) * d := by ring
      have h2 : (C_t * d) * d ≤ 1 * d := mul_le_mul_of_nonneg_right hd_Ct hd_pos.le
      linarith only [ht₄, h1, h2]
    have hnorm4 : ‖z₄ - m₀‖ ≤ 3 * d := by
      have h1 : ‖z₄ - m₀‖ ≤ ‖y₄ - m₀‖ + ‖t₄ • ν‖ := by
        simpa [z₄, add_sub_right_comm] using norm_add_le (y₄ - m₀) (t₄ • ν)
      have h2 : ‖t₄ • ν‖ = |t₄| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
      linarith only [h1, h2, hy₄_norm, ht₄_le]
    have hq_bd := hqt_bd t₄ ht₄
    have hcub4 : C_R * ‖z₄ - m₀‖ ^ 3 ≤ 27 * C_R * d ^ 3 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm4 3
      have h2 := mul_le_mul_of_nonneg_left h1 hC_R
      linarith only [h2, show C_R * (3 * d) ^ 3 = 27 * C_R * d ^ 3 by ring]
    rw [hv, hx1, hs] at h
    simp only [map_zero, mul_zero, add_zero] at h
    have hnn := hut_nn z₄ (frontier_subset_closure hz₄)
    have hup := (abs_le.mp h).2
    have hq_up := (abs_le.mp hq_bd).2
    have hK4_eq : ((M_H0 / 2) * C_t ^ 2) * d ^ 3 + 27 * C_R * d ^ 3 = K_4 * d ^ 3 := by
      simp only [K_4]; ring
    have hP4_def : P (q_n + d) = c0 + c1 * (q_n + d) + c2 * (q_n + d) ^ 2 := rfl
    linarith only [hnn, hup, hq_up, hcub4, hK4_eq, hP4_def]
  have hc2_abs : |c2| ≤ C_c2 * d := by
    rw [abs_le]
    constructor
    · have hmid : P p_n + P (q_n + d) - 2 * P q_n = 2 * c2 * d ^ 2 := by
        simp only [P]
        have hp_eq : p_n = q_n - d := by linarith only [hq_sub_p]
        rw [hp_eq]; ring
      have hlo : -((3 + 3 * C_R + K_4) * d ^ 3) ≤ 2 * c2 * d ^ 2 := by
        have h1 := (abs_le.mp hPp_abs).1
        have h2 := (abs_le.mp hPq_abs).2
        have halg : -((1 + C_R) * d ^ 3) + (-K_4 * d ^ 3) - 2 * ((1 + C_R) * d ^ 3) =
            -((3 + 3 * C_R + K_4) * d ^ 3) := by ring
        linarith only [hmid, h1, h2, hP4_lo, halg]
      have hdiv : -(((3 + 3 * C_R + K_4) / 2) * d) ≤ c2 := by
        have hpos : 0 < 2 * d ^ 2 := by positivity
        nlinarith only [hlo, hpos, show 2 * (-(((3 + 3 * C_R + K_4) / 2) * d)) * d ^ 2 =
          -((3 + 3 * C_R + K_4) * d ^ 3) by ring]
      have hmax : (3 + 3 * C_R + K_4) / 2 ≤ C_c2 := le_max_right _ _
      nlinarith only [hdiv, hmax, hd_pos]
    · have hlag : q_n * P p_n + (-p_n) * P q_n - d * P 0 = c2 * (-p_n) * q_n * d := by
        simp only [P]
        have hp_eq : p_n = q_n - d := by linarith only [hq_sub_p]
        rw [hp_eq]; ring
      have hup1' : q_n * P p_n ≤ (1 + C_R) * d ^ 4 := by
        calc q_n * P p_n ≤ q_n * ((1 + C_R) * d ^ 3) :=
              mul_le_mul_of_nonneg_left (abs_le.mp hPp_abs).2 hq_pos.le
          _ ≤ d * ((1 + C_R) * d ^ 3) :=
              mul_le_mul_of_nonneg_right hqn_hi (by positivity)
          _ = (1 + C_R) * d ^ 4 := by ring
      have hup2' : (-p_n) * P q_n ≤ (1 + C_R) * d ^ 4 := by
        calc (-p_n) * P q_n ≤ (-p_n) * ((1 + C_R) * d ^ 3) :=
              mul_le_mul_of_nonneg_left (abs_le.mp hPq_abs).2 hnp_pos.le
          _ ≤ d * ((1 + C_R) * d ^ 3) :=
              mul_le_mul_of_nonneg_right hpn_hi (by positivity)
          _ = (1 + C_R) * d ^ 4 := by ring
      have hup3 : -d * P 0 ≤ K_3 * d ^ 4 := by
        have h := mul_le_mul_of_nonneg_left hP0_lo hd_pos.le
        linarith only [h, show d * (-K_3 * d ^ 3) = -(K_3 * d ^ 4) by ring]
      have hsum : c2 * ((-p_n) * q_n * d) ≤ (2 * (1 + C_R) + K_3) * d ^ 4 := by
        linarith only [hlag, hup1', hup2', hup3]
      have hden_lo : c_s ^ 2 * d ^ 3 ≤ (-p_n) * q_n * d := by
        have h1 : (c_s * d) * (c_s * d) ≤ (-p_n) * q_n :=
          mul_le_mul hpn_lo hqn_lo hcsd.le hnp_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
        linarith only [h2, show (c_s * d) * (c_s * d) * d = c_s ^ 2 * d ^ 3 by ring]
      have hc2_le : c2 ≤ ((2 * (1 + C_R) + K_3) / c_s ^ 2) * d := by
        by_cases hc2_nn : 0 ≤ c2
        · have h1 : c2 * (c_s ^ 2 * d ^ 3) ≤ c2 * ((-p_n) * q_n * d) :=
            mul_le_mul_of_nonneg_left hden_lo hc2_nn
          have h2 : c2 * (c_s ^ 2 * d ^ 3) ≤ (2 * (1 + C_R) + K_3) * d ^ 4 := h1.trans hsum
          have hcs2 : 0 < c_s ^ 2 * d ^ 3 := by positivity
          have heq : (((2 * (1 + C_R) + K_3) / c_s ^ 2) * d) * (c_s ^ 2 * d ^ 3) =
              (2 * (1 + C_R) + K_3) * d ^ 4 := by field_simp [hc_s.ne']
          exact le_of_mul_le_mul_right (h2.trans_eq heq.symm) hcs2
        · push Not at hc2_nn
          exact hc2_nn.le.trans (by positivity)
      have hmax : (2 * (1 + C_R) + K_3) / c_s ^ 2 ≤ C_c2 := le_max_left _ _
      exact hc2_le.trans (mul_le_mul_of_nonneg_right hmax hd_pos.le)
  have hCc2_nn : 0 ≤ C_c2 := le_trans (by positivity) (le_max_left _ _)
  have hc1_abs : |c1| ≤ C_c1 * d ^ 2 := by
    have hdiff : c1 * d = (P q_n - P p_n) - c2 * d * (q_n + p_n) := by
      simp only [P]
      have hp_eq : p_n = q_n - d := by linarith only [hq_sub_p]
      rw [hp_eq]; ring
    have hqp_abs : |q_n + p_n| ≤ d := by
      rw [abs_le]
      constructor <;> linarith only [hpn_hi, hqn_hi, hnp_pos, hq_pos]
    have hbd : |c1| * d ≤ C_c1 * d ^ 3 := by
      have h1 : |c1 * d| ≤ |P q_n - P p_n| + |c2 * d * (q_n + p_n)| := by
        rw [hdiff]; exact abs_sub _ _
      have h2 : |P q_n - P p_n| ≤ 2 * (1 + C_R) * d ^ 3 := by
        have := abs_sub (P q_n) (P p_n)
        linarith only [this, hPq_abs, hPp_abs]
      have h3 : |c2 * d * (q_n + p_n)| ≤ C_c2 * d ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos hd_pos]
        calc |c2| * d * |q_n + p_n| ≤ (C_c2 * d) * d * d :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc2_abs hd_pos.le) hqp_abs
                (abs_nonneg _) (by positivity)
          _ = C_c2 * d ^ 3 := by ring
      rw [abs_mul, abs_of_pos hd_pos] at h1
      have hC1 : 2 * (1 + C_R) * d ^ 3 + C_c2 * d ^ 3 = C_c1 * d ^ 3 := by simp only [C_c1]; ring
      linarith only [h1, h2, h3, hC1]
    exact le_of_mul_le_mul_right (hbd.trans_eq (by ring)) hd_pos
  have hc0_abs : |c0| ≤ C_c0 * d ^ 3 := by
    have heq : c0 = P q_n - c1 * q_n - c2 * q_n ^ 2 := by simp only [P]; ring
    have hq_abs : |q_n| ≤ d := by rw [abs_of_pos hq_pos]; exact hqn_hi
    have h1 : |c1 * q_n| ≤ C_c1 * d ^ 3 := by
      rw [abs_mul]
      calc |c1| * |q_n| ≤ (C_c1 * d ^ 2) * d :=
            mul_le_mul hc1_abs hq_abs (abs_nonneg _) (by positivity)
        _ = C_c1 * d ^ 3 := by ring
    have h2 : |c2 * q_n ^ 2| ≤ C_c2 * d ^ 3 := by
      rw [abs_mul, abs_pow]
      calc |c2| * |q_n| ^ 2 ≤ (C_c2 * d) * d ^ 2 :=
            mul_le_mul hc2_abs (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2)
              (sq_nonneg _) (by positivity)
        _ = C_c2 * d ^ 3 := by ring
    have ht1 := abs_sub (P q_n - c1 * q_n) (c2 * q_n ^ 2)
    have ht2 := abs_sub (P q_n) (c1 * q_n)
    rw [heq]
    have hC0 : (1 + C_R) * d ^ 3 + C_c1 * d ^ 3 + C_c2 * d ^ 3 = C_c0 * d ^ 3 := by
      simp only [C_c0]; ring
    linarith only [ht1, ht2, hPq_abs, h1, h2, hC0]
  exact ⟨hPp_abs, hPq_abs, hc0_abs, hc1_abs, hc2_abs⟩

/-- Step 3 of `chord_small_taylor_coeffs`: transverse linear and cross-derivative bounds via
radius `d * √d` probes at `s₀ ∈ {p_n, q_n}`. -/
private lemma chord_small_transverse_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ut : EuclideanSpace ℝ (Fin n) → ℝ}
    (hut_nn : ∀ x ∈ closure Ω, 0 ≤ ut x)
    {m₀ e ν : EuclideanSpace ℝ (Fin n)} {p_n q_n d c_s C_t M_H0 C_R : ℝ}
    (hd_pos : 0 < d) (hd_le1 : d ≤ 1) (hc_s : 0 < c_s)
    (hM_H0 : 0 ≤ M_H0) (hC_R : 0 ≤ C_R)
    (hd_Ct : C_t * d ≤ 1)
    (he_norm : ‖e‖ = 1) (hν_norm : ‖ν‖ = 1) (hνe : ⟪ν, e⟫_ℝ = 0)
    (hq_sub_p : q_n - p_n = d)
    (hpn_lo : c_s * d ≤ -p_n) (hpn_hi : -p_n ≤ d)
    (hqn_lo : c_s * d ≤ q_n) (hqn_hi : q_n ≤ d)
    (hprobe : ∀ y : EuclideanSpace ℝ (Fin n), ‖y - m₀‖ ≤ 2 * d → ⟪y - m₀, ν⟫_ℝ = 0 →
      ∃ t : ℝ, |t| ≤ C_t * d ^ 2 ∧ y + t • ν ∈ frontier Ω)
    {c0 c1 c2 q_ν : ℝ} {g' h' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {H_0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hH0_bd : ‖H_0‖ ≤ M_H0) (hqν_bd : |q_ν| ≤ M_H0 / 2)
    (hPp_abs : |c0 + c1 * p_n + c2 * p_n ^ 2| ≤ (1 + C_R) * d ^ 3)
    (hPq_abs : |c0 + c1 * q_n + c2 * q_n ^ 2| ≤ (1 + C_R) * d ^ 3)
    (hψ_approx : ∀ z ∈ frontier Ω,
      |ut z - (c0 + c1 * ⟪e, z - m₀⟫_ℝ + c2 * ⟪e, z - m₀⟫_ℝ ^ 2 +
        g' ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e) +
        ⟪e, z - m₀⟫_ℝ * h' ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e) +
        q_ν * ⟪ν, z - m₀⟫_ℝ ^ 2 +
        (1 / 2) * H_0 ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e)
          ((z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e))| ≤
      C_R * ‖z - m₀‖ ^ 3) :
    let C_tr := (1 + C_R) + (M_H0 / 2) * C_t ^ 2 + M_H0 / 2 + 27 * C_R
    ∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
      |g' w| ≤ 3 * C_tr * d * Real.sqrt d * ‖w‖ ∧
      |h' w| ≤ 2 * C_tr * Real.sqrt d * ‖w‖ := by
  intro C_tr
  have hν2 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm]; ring
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; ring
  have heν : ⟪e, ν⟫_ℝ = 0 := by rw [real_inner_comm, hνe]
  have hcsd : 0 < c_s * d := mul_pos hc_s hd_pos
  have hnp_pos : 0 < -p_n := lt_of_lt_of_le hcsd hpn_lo
  have hq_pos : 0 < q_n := lt_of_lt_of_le hcsd hqn_lo
  let P : ℝ → ℝ := fun s ↦ c0 + c1 * s + c2 * s ^ 2
  have htr_probe : ∀ (w : EuclideanSpace ℝ (Fin n)), ‖w‖ = 1 → ⟪w, ν⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
      ∀ (s₀ : ℝ), |s₀| ≤ d → |P s₀| ≤ (1 + C_R) * d ^ 3 →
      |g' w + s₀ * h' w| ≤ C_tr * (d * Real.sqrt d) := by
    intro w hw_norm hwν hwe s₀ hs₀ hPs₀
    let r : ℝ := d * Real.sqrt d
    have hr_pos : 0 < r := mul_pos hd_pos (Real.sqrt_pos.mpr hd_pos)
    have hr_sq : r ^ 2 = d ^ 3 := by
      simp only [r]
      calc (d * Real.sqrt d) ^ 2 = d ^ 2 * Real.sqrt d ^ 2 := by ring
        _ = d ^ 2 * d := by rw [Real.sq_sqrt hd_pos.le]
        _ = d ^ 3 := by ring
    have hr_le : r ≤ d := by
      have hsq : Real.sqrt d ≤ 1 := by simpa using Real.sqrt_le_sqrt hd_le1
      calc r = d * Real.sqrt d := rfl
        _ ≤ d * 1 := mul_le_mul_of_nonneg_left hsq hd_pos.le
        _ = d := mul_one _
    have hsign : ∀ σ : ℝ, |σ| = 1 → -(σ * (g' w + s₀ * h' w)) * r ≤ C_tr * d ^ 3 := by
      intro σ hσ
      let y := m₀ + s₀ • e + (σ * r) • w
      have hy_sub : y - m₀ = s₀ • e + (σ * r) • w := by simp only [y]; abel
      have hy_norm : ‖y - m₀‖ ≤ 2 * d := by
        calc ‖y - m₀‖ ≤ ‖s₀ • e‖ + ‖(σ * r) • w‖ := by rw [hy_sub]; exact norm_add_le _ _
          _ = |s₀| + |σ| * r := by
              rw [norm_smul, norm_smul, he_norm, hw_norm, mul_one, mul_one, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
          _ = |s₀| + r := by rw [hσ, one_mul]
          _ ≤ d + d := add_le_add hs₀ hr_le
          _ = 2 * d := by ring
      have hy_perp : ⟪y - m₀, ν⟫_ℝ = 0 := by
        rw [hy_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, heν, hwν]; ring
      obtain ⟨t, ht, hz⟩ := hprobe y hy_norm hy_perp
      let z := y + t • ν
      have hz_sub : z - m₀ = s₀ • e + (σ * r) • w + t • ν := by simp only [z, y]; abel
      have hνw : ⟪ν, w⟫_ℝ = 0 := by rw [real_inner_comm, hwν]
      have hew : ⟪e, w⟫_ℝ = 0 := by rw [real_inner_comm, hwe]
      have hx1 : ⟪ν, z - m₀⟫_ℝ = t := by
        rw [hz_sub, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, hνe, hνw, hν2]; ring
      have hs : ⟪e, z - m₀⟫_ℝ = s₀ := by
        rw [hz_sub, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, he2, hew, heν]; ring
      have hv : (z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e = (σ * r) • w := by
        rw [hx1, hs, hz_sub]; abel
      have ht_le : |t| ≤ d := by
        have h1 : C_t * d ^ 2 = (C_t * d) * d := by ring
        have h2 : (C_t * d) * d ≤ 1 * d := mul_le_mul_of_nonneg_right hd_Ct hd_pos.le
        linarith only [ht, h1, h2]
      have hnorm : ‖z - m₀‖ ≤ 3 * d := by
        have h1 : ‖z - m₀‖ ≤ ‖y - m₀‖ + ‖t • ν‖ := by
          simpa [z, add_sub_right_comm] using norm_add_le (y - m₀) (t • ν)
        have h2 : ‖t • ν‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
        linarith only [h1, h2, hy_norm, ht_le]
      have h := hψ_approx z hz
      rw [hv, hx1, hs] at h
      simp only [map_smul, smul_apply, smul_eq_mul] at h
      have hq_bd : |q_ν * t ^ 2| ≤ ((M_H0 / 2) * C_t ^ 2) * d ^ 3 := by
        rw [abs_mul, abs_pow]
        have ht_sq : |t| ^ 2 ≤ C_t ^ 2 * d ^ 4 := by
          have h1 : |t| ^ 2 ≤ (C_t * d ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
          linarith only [h1, show (C_t * d ^ 2) ^ 2 = C_t ^ 2 * d ^ 4 by ring]
        have hd4 : d ^ 4 ≤ d ^ 3 := by
          have := mul_le_mul_of_nonneg_right hd_le1 (pow_nonneg hd_pos.le 3)
          linarith only [this, show d * d ^ 3 = d ^ 4 by ring]
        calc |q_ν| * |t| ^ 2 ≤ (M_H0 / 2) * (C_t ^ 2 * d ^ 4) :=
              mul_le_mul hqν_bd ht_sq (sq_nonneg _) (by positivity)
          _ ≤ (M_H0 / 2) * (C_t ^ 2 * d ^ 3) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd4 (sq_nonneg _)) (by positivity)
          _ = ((M_H0 / 2) * C_t ^ 2) * d ^ 3 := by ring
      have hHw_bd : |(1 / 2) * ((σ * r) * ((σ * r) * H_0 w w))| ≤ (M_H0 / 2) * d ^ 3 := by
        have h1 : |H_0 w w| ≤ M_H0 := by
          calc |H_0 w w| = ‖H_0 w w‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖H_0 w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖H_0‖ * ‖w‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖H_0‖ := by rw [hw_norm, mul_one, mul_one]
            _ ≤ M_H0 := hH0_bd
        have hσ2 : σ ^ 2 = 1 := by
          have := sq_abs σ; rw [hσ, one_pow] at this; exact this.symm
        have heq : (1 / 2) * ((σ * r) * ((σ * r) * H_0 w w)) = (1 / 2) * d ^ 3 * H_0 w w := by
          calc (1 / 2) * ((σ * r) * ((σ * r) * H_0 w w))
              = (1 / 2) * (σ ^ 2 * r ^ 2) * H_0 w w := by ring
            _ = (1 / 2) * d ^ 3 * H_0 w w := by rw [hσ2, hr_sq, one_mul]
        rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * d ^ 3)]
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2) * d ^ 3)
        linarith only [hmul, show (1 / 2) * d ^ 3 * M_H0 = (M_H0 / 2) * d ^ 3 by ring]
      have hcub : C_R * ‖z - m₀‖ ^ 3 ≤ 27 * C_R * d ^ 3 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 3
        have h2 := mul_le_mul_of_nonneg_left h1 hC_R
        linarith only [h2, show C_R * (3 * d) ^ 3 = 27 * C_R * d ^ 3 by ring]
      have hnn := hut_nn z (frontier_subset_closure hz)
      have hup := (abs_le.mp h).2
      have hPs := (abs_le.mp hPs₀).2
      have hq_up := (abs_le.mp hq_bd).2
      have hHw_up := (abs_le.mp hHw_bd).2
      have hP_eq : c0 + c1 * s₀ + c2 * s₀ ^ 2 = P s₀ := rfl
      have hlin_eq : σ * r * g' w + s₀ * (σ * r * h' w) = σ * (g' w + s₀ * h' w) * r := by ring
      have hCtr_eq : (1 + C_R) * d ^ 3 + ((M_H0 / 2) * C_t ^ 2) * d ^ 3 +
          (M_H0 / 2) * d ^ 3 + 27 * C_R * d ^ 3 = C_tr * d ^ 3 := by simp only [C_tr]; ring
      linarith only [hnn, hup, hPs, hq_up, hHw_up, hcub, hP_eq, hlin_eq, hCtr_eq]
    have hpos_bd := hsign (-1) (by norm_num)
    have hneg_bd := hsign 1 (by norm_num)
    have habs : |g' w + s₀ * h' w| * r ≤ C_tr * d ^ 3 := by
      have h1 : g' w + s₀ * h' w ≤ (C_tr * d ^ 3) / r := by
        rw [le_div_iff₀ hr_pos]; linarith only [hpos_bd]
      have h2 : -((C_tr * d ^ 3) / r) ≤ g' w + s₀ * h' w := by
        rw [← neg_div, div_le_iff₀ hr_pos]; linarith only [hneg_bd]
      have h3 : |g' w + s₀ * h' w| ≤ (C_tr * d ^ 3) / r := abs_le.mpr ⟨h2, h1⟩
      have h4 := mul_le_mul_of_nonneg_right h3 hr_pos.le
      rwa [div_mul_cancel₀ _ hr_pos.ne'] at h4
    have heq : (C_tr * (d * Real.sqrt d)) * r = C_tr * d ^ 3 := by
      calc (C_tr * (d * Real.sqrt d)) * r = C_tr * r ^ 2 := by simp only [r]; ring
        _ = C_tr * d ^ 3 := by rw [hr_sq]
    exact le_of_mul_le_mul_right (habs.trans_eq heq.symm) hr_pos
  intro w hwν hwe
  by_cases hw0 : w = 0
  · simp [hw0]
  · let u := ‖w‖⁻¹ • w
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      exact inv_mul_cancel₀ hw_pos.ne'
    have huν : ⟪u, ν⟫_ℝ = 0 := by simp only [u, real_inner_smul_left, hwν, mul_zero]
    have hue : ⟪u, e⟫_ℝ = 0 := by simp only [u, real_inner_smul_left, hwe, mul_zero]
    have hp_tr := htr_probe u hu_norm huν hue p_n
      (by rw [abs_of_nonpos (by linarith only [hnp_pos])]; exact hpn_hi) hPp_abs
    have hq_tr := htr_probe u hu_norm huν hue q_n
      (by rw [abs_of_pos hq_pos]; exact hqn_hi) hPq_abs
    have hh_u : |h' u| ≤ 2 * C_tr * Real.sqrt d := by
      have hsub : d * h' u = (g' u + q_n * h' u) - (g' u + p_n * h' u) := by
        linear_combination -h' u * hq_sub_p
      have h1 : d * |h' u| ≤ 2 * C_tr * (d * Real.sqrt d) := by
        conv_lhs => rw [← abs_of_pos hd_pos, ← abs_mul, hsub]
        have ht := abs_sub (g' u + q_n * h' u) (g' u + p_n * h' u)
        linarith only [ht, hp_tr, hq_tr]
      exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hd_pos
    have hg_u : |g' u| ≤ 3 * C_tr * d * Real.sqrt d := by
      have hq_abs : |q_n| ≤ d := by rw [abs_of_pos hq_pos]; exact hqn_hi
      have h1 : |q_n * h' u| ≤ 2 * C_tr * d * Real.sqrt d := by
        rw [abs_mul]
        calc |q_n| * |h' u| ≤ d * (2 * C_tr * Real.sqrt d) :=
              mul_le_mul hq_abs hh_u (abs_nonneg _) hd_pos.le
          _ = 2 * C_tr * d * Real.sqrt d := by ring
      have ht := abs_sub (g' u + q_n * h' u) (q_n * h' u)
      simp only [add_sub_cancel_right] at ht
      linarith only [ht, hq_tr, h1]
    have hw_eq : w = ‖w‖ • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hw_eq]
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hw_pos, mul_comm]
      calc |g' u| * ‖w‖ ≤ (3 * C_tr * d * Real.sqrt d) * ‖w‖ :=
            mul_le_mul_of_nonneg_right hg_u hw_pos.le
        _ = 3 * C_tr * d * Real.sqrt d * ‖w‖ := by ring
    · conv_lhs => rw [hw_eq]
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hw_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hh_u hw_pos.le

/-- Leibniz-free normal subtraction and quantitative 2nd-order Taylor coefficient bounds at the
chord minimizer `m₀` for small chord length `d = ‖p - q‖`. -/
theorem chord_small_taylor_coeffs {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {C_ρ g_min r_W M_ρ D_Ω c_s : ℝ}
    (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ)
    (hD_Ω : 1 ≤ D_Ω) (hc_s : 0 < c_s)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hcbW : ∀ z ∈ closure Ω, closedBall z r_W ⊆ W)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖)
    {M_all : ℝ} (hM_all : 1 ≤ M_all)
    {ut phit : EuclideanSpace ℝ (Fin n) → ℝ}
    (hut_nn : ∀ x ∈ closure Ω, 0 ≤ ut x)
    (hphit_c : ContinuousOn phit (closure Ω)) (hphit_cd : ContDiffOn ℝ 3 phit Ω)
    (hphit_bd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all)
    (hut_eq : Set.EqOn ut phit (frontier Ω))
    {p q m₀ e : EuclideanSpace ℝ (Fin n)} {p_n q_n d : ℝ}
    (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω) (hm₀ : m₀ ∈ Ω)
    (hd_pos : 0 < d) (he_norm : ‖e‖ = 1)
    (hp_diff : p - m₀ = p_n • e) (hq_diff : q - m₀ = q_n • e) (hq_sub_p : q_n - p_n = d)
    (hgrad_e0 : ⟪∇ ρ m₀, e⟫_ℝ = 0)
    (hρm₀_lo : -(C_ρ / 2) * d ^ 2 ≤ ρ m₀) (hρm₀_le0 : ρ m₀ ≤ 0)
    (hpn_lo : c_s * d ≤ -p_n) (hpn_hi : -p_n ≤ d)
    (hqn_lo : c_s * d ≤ q_n) (hqn_hi : q_n ≤ d)
    (hgm₀_lo : g_min / 2 ≤ ‖∇ ρ m₀‖)
    (hM_p : ut p ≤ d ^ 3) (hM_q : ut q ≤ d ^ 3)
    (hd_le1 : d ≤ 1) (hd_rW : d ≤ r_W / 8) (hd_g : d ≤ g_min / (16 * M_ρ))
    (hd_Ct : (4 / g_min) * (C_ρ / 2 + 4 * M_ρ) * d ≤ 1)
    (hd_probe : (C_ρ / 2 + 4 * M_ρ) * d ^ 2 <
      (g_min / 4) * min (r_W / 4) (g_min / (8 * M_ρ))) :
    let ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
    let C_t := (4 / g_min) * (C_ρ / 2 + 4 * M_ρ)
    let M_H0 := M_all + (2 * M_all / g_min) * M_ρ
    let C_R := M_all / 6 + (2 * M_all / g_min) * (M_ρ / 6) +
      (4 * M_H0 / g_min) * (M_ρ / 2 + (M_ρ / 6) * D_Ω)
    let K_3 := (M_H0 / 2) * C_t ^ 2 + C_R
    let K_4 := (M_H0 / 2) * C_t ^ 2 + 27 * C_R
    let C_c2 := max ((2 * (1 + C_R) + K_3) / c_s ^ 2) ((3 + 3 * C_R + K_4) / 2)
    let C_c1 := 2 * (1 + C_R) + C_c2
    let C_c0 := (1 + C_R) + C_c1 + C_c2
    let C_tr := (1 + C_R) + (M_H0 / 2) * C_t ^ 2 + M_H0 / 2 + 27 * C_R
    let lam0 := fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖
    let H_0 := fderiv ℝ (fderiv ℝ phit) m₀ - lam0 • fderiv ℝ (fderiv ℝ ρ) m₀
    ∃ (c0 c1 c2 q_ν : ℝ) (g' h' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      ‖H_0‖ ≤ M_H0 ∧ (∀ u w, H_0 u w = H_0 w u) ∧
      |c0| ≤ C_c0 * d ^ 3 ∧ |c1| ≤ C_c1 * d ^ 2 ∧ |c2| ≤ C_c2 * d ∧ |q_ν| ≤ M_H0 / 2 ∧
      |H_0 e e| ≤ 2 * C_c2 * d ∧
      (∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
        |g' w| ≤ 3 * C_tr * d * Real.sqrt d * ‖w‖ ∧
        |h' w| ≤ 2 * C_tr * Real.sqrt d * ‖w‖ ∧
        h' w = H_0 e w) ∧
      (∀ z ∈ frontier Ω,
        let x₁ := ⟪ν, z - m₀⟫_ℝ
        let s := ⟪e, z - m₀⟫_ℝ
        let v' := (z - m₀) - x₁ • ν - s • e
        ut z ≤ c0 + c1 * s + c2 * s ^ 2 + g' v' + s * h' v' + q_ν * x₁ ^ 2 +
          (1 / 2) * H_0 v' v' + C_R * ‖z - m₀‖ ^ 3) := by
  intro ν C_t M_H0 C_R K_3 K_4 C_c2 C_c1 C_c0 C_tr lam0 H_0
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM_ρ
  have hM_all_pos : 0 < M_all := lt_of_lt_of_le zero_lt_one hM_all
  have hD_pos : 0 < D_Ω := lt_of_lt_of_le zero_lt_one hD_Ω
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hm₀_cl : m₀ ∈ closure Ω := subset_closure hm₀
  have hgm₀_pos : 0 < ‖∇ ρ m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgm₀_pos.le)]
    exact inv_mul_cancel₀ hgm₀_pos.ne'
  have hνe : ⟪ν, e⟫_ℝ = 0 := by
    simp only [ν, real_inner_smul_left, hgrad_e0, mul_zero]
  have hρm₀_abs : |ρ m₀| ≤ (C_ρ / 2) * d ^ 2 :=
    abs_le.mpr ⟨by linarith only [hρm₀_lo], hρm₀_le0.trans (by positivity)⟩
  have hM_H0_nn : 0 ≤ M_H0 := by positivity
  have hC_R_nn : 0 ≤ C_R := by positivity
  let lam1 := H_0 e ν / ‖∇ ρ m₀‖
  let L' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ‖∇ ρ m₀‖⁻¹ • (H_0 ν)
  let c0 := phit m₀ - lam0 * ρ m₀
  let c1 := fderiv ℝ phit m₀ e - lam1 * ρ m₀
  let c2 := (1 / 2) * H_0 e e
  let g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fderiv ℝ phit m₀ - (ρ m₀) • L'
  let h' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := H_0 e
  let q_ν := (1 / 2) * H_0 ν ν
  obtain ⟨hH0_bd, hH0_sym, hqν_bd, hψ_approx⟩ :=
    chord_small_poly_approx hΩ hWo hclW hρ3 hg_min hr_W hM_ρ hdiam hρ_fr hnbhd hM_all
      hphit_c hphit_cd hphit_bd hut_eq hm₀ he_norm hgrad_e0 hgm₀_lo
  have hprobe : ∀ y : EuclideanSpace ℝ (Fin n), ‖y - m₀‖ ≤ 2 * d → ⟪y - m₀, ν⟫_ℝ = 0 →
      ∃ t : ℝ, |t| ≤ C_t * d ^ 2 ∧ y + t • ν ∈ frontier Ω := fun y hy_n hy_p ↦
    exists_frontier_normal_probe hΩ.isOpen hWo hρ2 hC_ρ hg_min hr_W hM_ρ hd_pos hmem hcbW hnbhd
      hm₀_cl hgm₀_lo hρm₀_abs hd_rW hd_g hd_probe hy_n hy_p
  obtain ⟨hPp_abs, hPq_abs, hc0_abs, hc1_abs, hc2_abs⟩ :=
    chord_small_quad_coeffs hut_nn hp hq hd_pos hd_le1 hc_s hM_H0_nn hC_R_nn hd_Ct
      he_norm hν_norm hνe hp_diff hq_diff hq_sub_p hpn_lo hpn_hi hqn_lo hqn_hi hM_p hM_q
      hprobe hqν_bd hψ_approx
  have htr :=
    chord_small_transverse_bounds hut_nn hd_pos hd_le1 hc_s hM_H0_nn hC_R_nn hd_Ct
      he_norm hν_norm hνe hq_sub_p hpn_lo hpn_hi hqn_lo hqn_hi hprobe hH0_bd hqν_bd
      hPp_abs hPq_abs hψ_approx
  refine ⟨c0, c1, c2, q_ν, g', h', hH0_bd, hH0_sym, hc0_abs, hc1_abs, hc2_abs, hqν_bd, ?_, ?_, ?_⟩
  · have heq : H_0 e e = 2 * c2 := by simp only [c2]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hc2_abs]
  · intro w hwν hwe
    exact ⟨(htr w hwν hwe).1, (htr w hwν hwe).2, rfl⟩
  · intro z hz
    exact sub_le_iff_le_add'.mp (abs_le.mp (hψ_approx z hz)).2

end SmallDistanceHelpers

end TauCeti.PDE
