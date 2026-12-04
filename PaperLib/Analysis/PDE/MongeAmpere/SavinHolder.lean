module

public import PaperLib.Analysis.PDE.MongeAmpere.SavinBarrier

import PaperLib.Analysis.PDE.MongeAmpere.SavinDomain
import PaperLib.Analysis.PDE.MongeAmpere.SavinStrict
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Non-Tangential Boundary `C^{1, β}` Gradient Estimate `(NT-C^{1, β})`

This module establishes the non-tangential boundary gradient Hölder estimate for convex `C²`
solutions of `det D²u ≤ Lam` with `C³` boundary datum `φ` on a bounded uniformly convex `C³`
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), with exponent `β = 1 / (n + 1)`:

* `exists_nontangential_boundary_grad_holder`: for every cone aperture `M_cone ≥ 1`, there exist
  universal constants `r_nt > 0` and `C_grad > 0` such that at every boundary point
  `z₀ ∈ frontier Ω` with unit inner normal `e₁ = -∇ρ(z₀) / ‖∇ρ(z₀)‖`, there exists a supporting
  slope `p₀ ∈ ℝⁿ` with `‖∇ u(x) - p₀‖ ≤ C_grad * x₁(x)^{1 / (n + 1)}` for all `x ∈ Ω` in the
  non-tangential cone `0 < x₁(x) ≤ r_nt`, `‖x'(x)‖ ≤ M_cone * x₁(x)`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section NonTangentialHolder

/-- Difference between a bounded symmetric quadratic form evaluated at `d` and at its tangential
projection `z' = d - ⟪d, e₁⟫ e₁` when `0 ≤ ⟪d, e₁⟫ ≤ (M_H / (2 c_g)) ‖d‖²`. -/
private lemma quad_form_diff_le {n : ℕ} {e₁ d : EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {M M_H c_g : ℝ}
    (he₁_norm : ‖e₁‖ = 1) (hM : 0 ≤ M) (hHM : ‖H‖ ≤ M) (_hMH_pos : 0 < M_H) (_hcg_pos : 0 < c_g)
    (hsym : ∀ a b, ⟪H a, b⟫_ℝ = ⟪a, H b⟫_ℝ)
    (hx₁_nn : 0 ≤ ⟪d, e₁⟫_ℝ) (hx₁_fr : ⟪d, e₁⟫_ℝ ≤ (M_H / (2 * c_g)) * ‖d‖ ^ 2) :
    |⟪H d, d⟫_ℝ - ⟪H (d - ⟪d, e₁⟫_ℝ • e₁), d - ⟪d, e₁⟫_ℝ • e₁⟫_ℝ| ≤
      (3 * M * M_H / (2 * c_g)) * ‖d‖ ^ 3 := by
  set x₁ : ℝ := ⟪d, e₁⟫_ℝ
  set z' := d - x₁ • e₁
  have hx₁_le_d : x₁ ≤ ‖d‖ := by
    calc x₁ ≤ |⟪d, e₁⟫_ℝ| := le_abs_self _
      _ ≤ ‖d‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
      _ = ‖d‖ := by rw [he₁_norm, mul_one]
  have hz'_le_d : ‖z'‖ ≤ ‖d‖ := by
    have hpyth : ‖d‖ ^ 2 = x₁ ^ 2 + ‖z'‖ ^ 2 := by
      have hid : d = x₁ • e₁ + z' := by dsimp only [z']; abel
      have hzo : ⟪z', e₁⟫_ℝ = 0 := by
        dsimp only [z', x₁]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
      conv_lhs => rw [hid]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hx₁_nn, he₁_norm, mul_one,
        real_inner_smul_left, real_inner_comm, hzo, mul_zero, mul_zero, add_zero]
    have hsq : ‖z'‖ ^ 2 ≤ ‖d‖ ^ 2 := by linarith only [hpyth, sq_nonneg x₁]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hid : d = z' + x₁ • e₁ := by dsimp only [z']; abel
  have hexp : ⟪H d, d⟫_ℝ - ⟪H z', z'⟫_ℝ =
      2 * x₁ * ⟪H z', e₁⟫_ℝ + x₁ ^ 2 * ⟪H e₁, e₁⟫_ℝ := by
    conv_lhs => rw [hid]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hsym e₁ z', real_inner_comm e₁ (H z')]
    ring
  have h1 : |⟪H z', e₁⟫_ℝ| ≤ M * ‖d‖ := by
    calc |⟪H z', e₁⟫_ℝ| ≤ ‖H z'‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * ‖z'‖) * 1 := by
          rw [he₁_norm]
          exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hHM (norm_nonneg _))) zero_le_one
      _ ≤ M * ‖d‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hz'_le_d hM
  have h2 : |⟪H e₁, e₁⟫_ℝ| ≤ M := by
    calc |⟪H e₁, e₁⟫_ℝ| ≤ ‖H e₁‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * 1) * 1 := by
          rw [he₁_norm]
          exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [he₁_norm]; exact mul_le_mul_of_nonneg_right hHM zero_le_one)) zero_le_one
      _ = M := by ring
  rw [hexp]
  calc |2 * x₁ * ⟪H z', e₁⟫_ℝ + x₁ ^ 2 * ⟪H e₁, e₁⟫_ℝ|
      ≤ |2 * x₁ * ⟪H z', e₁⟫_ℝ| + |x₁ ^ 2 * ⟪H e₁, e₁⟫_ℝ| := abs_add_le _ _
    _ = 2 * x₁ * |⟪H z', e₁⟫_ℝ| + x₁ ^ 2 * |⟪H e₁, e₁⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hx₁_nn,
          abs_of_nonneg (sq_nonneg x₁)]
    _ ≤ 2 * x₁ * (M * ‖d‖) + (x₁ * ‖d‖) * M := by
        refine add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
        have hx₁sq : x₁ ^ 2 ≤ x₁ * ‖d‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hx₁_le_d hx₁_nn
        exact mul_le_mul hx₁sq h2 (abs_nonneg _) (by positivity)
    _ = (3 * M) * x₁ * ‖d‖ := by ring
    _ ≤ (3 * M) * ((M_H / (2 * c_g)) * ‖d‖ ^ 2) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₁_fr (by positivity))
          (norm_nonneg _)
    _ = (3 * M * M_H / (2 * c_g)) * ‖d‖ ^ 3 := by ring

/-- **Case A** of the non-tangential value bound: when there is a unit tangent vector `w ⊥ e₁`
with `Q w ≤ δ₀ / 2`, the midpoint of the symmetric boundary chord along `±w` at tangential distance
`s = δ₀ / √c_lo` gives `v y ≤ C_A * h^{1 + β}`. -/
private lemma nontangential_value_case_A {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ v Q : EuclideanSpace ℝ (Fin n) → ℝ}
    {z₀ y : EuclideanSpace ℝ (Fin n)}
    {c c_g M_g M_H δ_W c_lo s_unif s_cap C_Q C_b M_c : ℝ}
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hWo : IsOpen W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hcg_pos : 0 < c_g) (hMg_pos : 0 < M_g) (hMH_pos : 0 < M_H) (hδW_pos : 0 < δ_W)
    (hclo_eq : c_lo = c / (2 * M_g))
    (hsunif_eq : s_unif = min (min δ_W (c_g / (4 * M_H)) / 2)
      (Real.sqrt (min δ_W (c_g / (4 * M_H)) * c_g / (2 * M_H))))
    (hscap_le_unif : s_cap ≤ s_unif) (hscap_le_cg : s_cap ≤ c_g / M_H) (hscap_pos : 0 < s_cap)
    (hCQ_pos : 0 < C_Q) (hCb_pos : 0 < C_b) (hMc_pos : 0 < M_c)
    (hsign : ∀ q ∈ W, q ∈ Ω ↔ ρ q < 0)
    (hhessρ : ∀ q ∈ W, ∀ w : EuclideanSpace ℝ (Fin n),
      c * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) q w, w⟫_ℝ)
    (hρz₀ : ρ z₀ = 0) (hg₀_ge : c_g ≤ ‖∇ ρ z₀‖)
    (hball_W : closedBall z₀ δ_W ⊆ W)
    (hball_H : ∀ q ∈ closedBall z₀ δ_W, ‖fderiv ℝ (∇ ρ) q‖ ≤ M_H)
    (hgeom_lb : ∀ q ∈ closure Ω,
      (c / (2 * M_g)) * ‖q - z₀‖ ^ 2 ≤ ⟪q - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ)
    (hgeom_fr : ∀ z ∈ frontier Ω,
      ⟪z - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ ≤ (M_H / (2 * c_g)) * ‖z - z₀‖ ^ 2)
    (hv_conv_cl : ConvexOn ℝ (closure Ω) v)
    (hv_nonneg : ∀ q ∈ closure Ω, 0 ≤ v q)
    (hv_fr_quad : ∀ z ∈ frontier Ω, v z ≤ C_b * ‖z - z₀‖ ^ 2)
    (hQ_scale : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin n)), Q (s • w) = s ^ 2 * Q w)
    (hQ_tay : ∀ z ∈ frontier Ω,
      |v z - Q ((z - z₀) - ⟪z - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ • (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)))| ≤
        C_Q * ‖z - z₀‖ ^ 3)
    (hyΩ : y ∈ Ω)
    (hh_pos : 0 < ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ)
    (hh_le_18 : ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ ≤ 1 / 8)
    (hh_le_cg : ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ ≤ c_g / M_H)
    (hh_le_scap : ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ ≤ (s_cap * Real.sqrt c_lo / 2) ^ (n + 1))
    (hy'_le : ‖(y - z₀) - ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ • (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀))‖ ≤
      M_c * ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ)
    (hA : ∃ w : EuclideanSpace ℝ (Fin n),
      ‖w‖ = 1 ∧ ⟪w, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ = 0 ∧
        Q w ≤ ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ ^ ((1 : ℝ) / ((n : ℝ) + 1)) / 2) :
    v y ≤ ((1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) +
        16 * C_b * (2 * M_g / c) + 16 * C_b * M_c ^ 2) *
      ⟪y - z₀, -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)⟫_ℝ ^ (1 + (1 : ℝ) / ((n : ℝ) + 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set g₀ : E := ∇ ρ z₀
  set e₁ : E := -(‖g₀‖⁻¹ • g₀)
  have hg₀_pos : 0 < ‖g₀‖ := lt_of_lt_of_le hcg_pos hg₀_ge
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg₀_pos.ne']
  have hclo_pos : 0 < c_lo := by rw [hclo_eq]; positivity
  set β : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hβ_pos : 0 < β := by positivity
  have hβ_lt1 : β < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set h : ℝ := ⟪y - z₀, e₁⟫_ℝ
  have hh_le1 : h ≤ 1 := by linarith
  set δ₀ : ℝ := h ^ β
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hh_pos β
  have hδ₀_mul_h : δ₀ * h = h ^ (1 + β) := by
    dsimp only [δ₀]; rw [Real.rpow_add hh_pos, Real.rpow_one, mul_comm]
  have hsq_le_h1β : h ^ 2 ≤ h ^ (1 + β) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 (by linarith)
  obtain ⟨w, hw_norm, hw_e1, hQw_le⟩ := hA
  have hw_g₀ : ⟪w, g₀⟫_ℝ = 0 := by
    dsimp only [e₁] at hw_e1
    rw [inner_neg_right, real_inner_smul_right, neg_eq_zero, mul_eq_zero] at hw_e1
    exact hw_e1.resolve_left (inv_ne_zero hg₀_pos.ne')
  set s : ℝ := δ₀ / Real.sqrt c_lo
  have hs_pos : 0 < s := by positivity
  have hs_lt_scap : s < s_cap := by
    have h2 : δ₀ ≤ s_cap * Real.sqrt c_lo / 2 := by
      have := Real.rpow_le_rpow hh_pos.le hh_le_scap hβ_pos.le
      rw [← Real.rpow_natCast (s_cap * Real.sqrt c_lo / 2) (n + 1),
        ← Real.rpow_mul (by positivity)] at this
      dsimp only [δ₀, β] at this ⊢
      push_cast at this
      rw [mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0), Real.rpow_one] at this
      exact this
    have h3 : s ≤ s_cap / 2 := by
      dsimp only [s]; rw [div_le_iff₀ (Real.sqrt_pos.2 hclo_pos)]; linarith
    linarith
  have hs_lt_unif : s < min (min δ_W (c_g / (4 * M_H)) / 2)
      (Real.sqrt (min δ_W (c_g / (4 * M_H)) * c_g / (2 * M_H))) := by
    rw [← hsunif_eq]; exact lt_of_lt_of_le hs_lt_scap hscap_le_unif
  have hs_le_cgMH : s ≤ c_g / M_H := hs_lt_scap.le.trans hscap_le_cg
  obtain ⟨t_p, htp, hzp_fr⟩ := exists_uniform_boundary_curve_point hΩo hWo hρ3 hc hcg_pos
    hMH_pos hδW_pos hsign hhessρ hρz₀ hg₀_ge hball_W hball_H hw_norm hw_g₀ hs_pos hs_lt_unif
  obtain ⟨t_m, htm, hzm_fr⟩ := exists_uniform_boundary_curve_point hΩo hWo hρ3 hc hcg_pos
    hMH_pos hδW_pos hsign hhessρ hρz₀ hg₀_ge hball_W hball_H (by rw [norm_neg, hw_norm])
    (by rw [inner_neg_left, hw_g₀, neg_zero]) hs_pos hs_lt_unif
  set z_p := z₀ + s • w + t_p • e₁
  set z_m := z₀ + s • (-w) + t_m • e₁
  set H_m : ℝ := (t_p + t_m) / 2
  set m : E := (1 / 2 : ℝ) • z_p + (1 / 2 : ℝ) • z_m
  have hm_cl : m ∈ closure Ω :=
    hΩc.closure (frontier_subset_closure hzp_fr) (frontier_subset_closure hzm_fr)
      (by norm_num) (by norm_num) (by norm_num)
  have hm_eq : m = z₀ + H_m • e₁ := by dsimp only [m, z_p, z_m, H_m]; module
  have hm_x1 : ⟪m - z₀, e₁⟫_ℝ = H_m := by
    rw [hm_eq, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he₁_norm]; ring
  have hs2_eq : c_lo * s ^ 2 = δ₀ ^ 2 := by
    dsimp only [s]; rw [div_pow, Real.sq_sqrt hclo_pos.le]; field_simp [hclo_pos.ne']
  have htp_ge : δ₀ ^ 2 ≤ t_p := by
    have h1 := hgeom_lb z_p (frontier_subset_closure hzp_fr)
    have hzp_x1 : ⟪z_p - z₀, e₁⟫_ℝ = t_p := by
      dsimp only [z_p]
      rw [show z₀ + s • w + t_p • e₁ - z₀ = s • w + t_p • e₁ by abel,
        inner_add_left, real_inner_smul_left, hw_e1, mul_zero, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hzp_sq : ‖z_p - z₀‖ ^ 2 = s ^ 2 + t_p ^ 2 := by
      dsimp only [z_p]
      rw [show z₀ + s • w + t_p • e₁ - z₀ = s • w + t_p • e₁ by abel,
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg htp.1.le, hw_norm, he₁_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hw_e1, mul_zero, mul_zero, mul_zero,
        add_zero]
    rw [hzp_x1, hzp_sq, ← hclo_eq] at h1
    have hnn : 0 ≤ c_lo * t_p ^ 2 := mul_nonneg hclo_pos.le (sq_nonneg t_p)
    linarith only [h1, hs2_eq, hnn]
  have htm_ge : δ₀ ^ 2 ≤ t_m := by
    have h1 := hgeom_lb z_m (frontier_subset_closure hzm_fr)
    have hzm_x1 : ⟪z_m - z₀, e₁⟫_ℝ = t_m := by
      dsimp only [z_m]
      rw [show z₀ + s • (-w) + t_m • e₁ - z₀ = s • (-w) + t_m • e₁ by abel,
        inner_add_left, real_inner_smul_left, inner_neg_left, hw_e1, neg_zero, mul_zero,
        zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hzm_sq : ‖z_m - z₀‖ ^ 2 = s ^ 2 + t_m ^ 2 := by
      dsimp only [z_m]
      rw [show z₀ + s • (-w) + t_m • e₁ - z₀ = s • (-w) + t_m • e₁ by abel,
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg htm.1.le, norm_neg, hw_norm, he₁_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, inner_neg_left, hw_e1, neg_zero,
        mul_zero, mul_zero, mul_zero, add_zero]
    rw [hzm_x1, hzm_sq, ← hclo_eq] at h1
    have hnn : 0 ≤ c_lo * t_m ^ 2 := mul_nonneg hclo_pos.le (sq_nonneg t_m)
    linarith only [h1, hs2_eq, hnn]
  have hHm_ge : δ₀ ^ 2 ≤ H_m := by dsimp only [H_m]; linarith
  have hHm_pos : 0 < H_m := lt_of_lt_of_le (sq_pos_of_pos hδ₀_pos) hHm_ge
  have hh_le_Hm : h ≤ H_m / 2 := by
    have hpow : 2 * h ≤ δ₀ ^ 2 := by
      have hexp : 2 * β ≤ 2 / 3 := by
        dsimp only [β]
        have hn2 : (3 : ℝ) ≤ (n : ℝ) + 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [show 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) by ring]
        exact div_le_div_of_nonneg_left zero_le_two (by norm_num) hn2
      have h1 : h ^ (2 / 3 : ℝ) ≤ δ₀ ^ 2 := by
        dsimp only [δ₀]
        rw [← Real.rpow_two, ← Real.rpow_mul hh_pos.le, show β * 2 = 2 * β by ring]
        exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 hexp
      have h2 : 2 * h ≤ h ^ (2 / 3 : ℝ) := by
        have hcub : (2 * h) ^ (3 : ℕ) ≤ (h ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast (h ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hh_pos.le,
            show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℝ) by norm_num, Real.rpow_two]
          have h8 : 8 * h ≤ 1 := by linarith
          calc (2 * h) ^ 3 = (8 * h) * h ^ 2 := by ring
            _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg h)
            _ = h ^ 2 := one_mul _
        rcases le_or_gt (2 * h) (h ^ (2 / 3 : ℝ)) with hle | hgt
        · exact hle
        · exfalso
          have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
          linarith
      exact h2.trans h1
    linarith
  have hms : (M_H / c_g) * s ≤ 1 := by
    calc (M_H / c_g) * s ≤ (M_H / c_g) * (c_g / M_H) :=
          mul_le_mul_of_nonneg_left hs_le_cgMH (by positivity)
      _ = 1 := by field_simp [hcg_pos.ne', hMH_pos.ne']
  have hms_s : (M_H / c_g) * s ^ 2 ≤ s := by
    have := mul_le_mul_of_nonneg_right hms hs_pos.le
    rw [one_mul, mul_assoc, ← sq] at this
    exact this
  have hs3 : s ^ 3 = (δ₀ / Real.sqrt c_lo) * s ^ 2 := by dsimp only [s]; ring
  have hQ_bd : s ^ 2 * Q w ≤ (1 / 2) * δ₀ * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hQw_le (sq_nonneg s); linarith
  have hv_zp : v z_p ≤ (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀ * s ^ 2 := by
    have hzp_x1 : ⟪z_p - z₀, e₁⟫_ℝ = t_p := by
      dsimp only [z_p]
      rw [show z₀ + s • w + t_p • e₁ - z₀ = s • w + t_p • e₁ by abel,
        inner_add_left, real_inner_smul_left, hw_e1, mul_zero, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hzp' : (z_p - z₀) - ⟪z_p - z₀, e₁⟫_ℝ • e₁ = s • w := by
      rw [hzp_x1]; dsimp only [z_p]; module
    have htay := (abs_le.1 (hQ_tay z_p hzp_fr)).2
    rw [hzp', hQ_scale] at htay
    have hnorm : ‖z_p - z₀‖ ≤ 2 * s := by
      dsimp only [z_p]
      rw [show z₀ + s • w + t_p • e₁ - z₀ = s • w + t_p • e₁ by abel]
      calc ‖s • w + t_p • e₁‖ ≤ ‖s • w‖ + ‖t_p • e₁‖ := norm_add_le _ _
        _ = s + t_p := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
              Real.norm_of_nonneg htp.1.le, hw_norm, he₁_norm, mul_one, mul_one]
        _ ≤ s + (M_H / c_g) * s ^ 2 := by linarith [htp.2]
        _ ≤ 2 * s := by linarith [hms_s]
    have hcub : ‖z_p - z₀‖ ^ 3 ≤ 8 * s ^ 3 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hnorm 3
      linarith [show (2 * s) ^ 3 = 8 * s ^ 3 by ring]
    have hCQ_bd : C_Q * ‖z_p - z₀‖ ^ 3 ≤ (8 * C_Q / Real.sqrt c_lo) * δ₀ * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcub hCQ_pos.le
      rw [hs3] at this
      linarith [show C_Q * (8 * (δ₀ / Real.sqrt c_lo * s ^ 2)) =
        8 * C_Q / Real.sqrt c_lo * δ₀ * s ^ 2 by ring]
    linarith
  have hv_zm : v z_m ≤ (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀ * s ^ 2 := by
    have hzm_x1 : ⟪z_m - z₀, e₁⟫_ℝ = t_m := by
      dsimp only [z_m]
      rw [show z₀ + s • (-w) + t_m • e₁ - z₀ = s • (-w) + t_m • e₁ by abel,
        inner_add_left, real_inner_smul_left, inner_neg_left, hw_e1, neg_zero, mul_zero,
        zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hzm' : (z_m - z₀) - ⟪z_m - z₀, e₁⟫_ℝ • e₁ = (-s) • w := by
      rw [hzm_x1]; dsimp only [z_m]; module
    have htay := (abs_le.1 (hQ_tay z_m hzm_fr)).2
    rw [hzm', hQ_scale, neg_sq] at htay
    have hnorm : ‖z_m - z₀‖ ≤ 2 * s := by
      dsimp only [z_m]
      rw [show z₀ + s • (-w) + t_m • e₁ - z₀ = s • (-w) + t_m • e₁ by abel]
      calc ‖s • (-w) + t_m • e₁‖ ≤ ‖s • (-w)‖ + ‖t_m • e₁‖ := norm_add_le _ _
        _ = s + t_m := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
              Real.norm_of_nonneg htm.1.le, norm_neg, hw_norm, he₁_norm, mul_one, mul_one]
        _ ≤ s + (M_H / c_g) * s ^ 2 := by linarith [htm.2]
        _ ≤ 2 * s := by linarith [hms_s]
    have hcub : ‖z_m - z₀‖ ^ 3 ≤ 8 * s ^ 3 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hnorm 3
      linarith [show (2 * s) ^ 3 = 8 * s ^ 3 by ring]
    have hCQ_bd : C_Q * ‖z_m - z₀‖ ^ 3 ≤ (8 * C_Q / Real.sqrt c_lo) * δ₀ * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcub hCQ_pos.le
      rw [hs3] at this
      linarith [show C_Q * (8 * (δ₀ / Real.sqrt c_lo * s ^ 2)) =
        8 * C_Q / Real.sqrt c_lo * δ₀ * s ^ 2 by ring]
    linarith
  have hvm : v m ≤ (1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀ * H_m := by
    have hcv := hv_conv_cl.2 (frontier_subset_closure hzp_fr) (frontier_subset_closure hzm_fr)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcv
    have hs2 : s ^ 2 = (1 / c_lo) * δ₀ ^ 2 := by
      dsimp only [s]; rw [div_pow, Real.sq_sqrt hclo_pos.le]; ring
    have h1 : v m ≤ (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀ * s ^ 2 := by
      dsimp only [m]; linarith
    rw [hs2] at h1
    have h2 : (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀ * ((1 / c_lo) * δ₀ ^ 2) ≤
        (1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀ * H_m := by
      have := mul_le_mul_of_nonneg_left hHm_ge
        (by positivity : 0 ≤ (1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀)
      linarith
    exact h1.trans h2
  have hray := convex_ray_bound_from_upper_point hΩo hΩb hv_conv_cl hv_nonneg hv_fr_quad
    he₁_norm hc hMg_pos hcg_pos hMH_pos hCb_pos.le hMc_pos.le
    hgeom_lb hgeom_fr hm_cl hyΩ hh_pos (by rw [hm_x1]; exact hh_le_Hm) hh_le_cg hy'_le
  rw [hm_x1] at hray
  have ht1 : (h / H_m) * v m ≤
      (1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * h ^ (1 + β) := by
    calc (h / H_m) * v m
        ≤ (h / H_m) * ((1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * δ₀ * H_m) :=
          mul_le_mul_of_nonneg_left hvm (by positivity)
      _ = (1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * (δ₀ * h) := by
          field_simp [hHm_pos.ne']
      _ = (1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) * h ^ (1 + β) := by rw [hδ₀_mul_h]
  have ht2 : h ^ 2 / H_m ≤ h ^ (1 + β) := by
    calc h ^ 2 / H_m ≤ h ^ 2 / δ₀ ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg h) (sq_pos_of_pos hδ₀_pos) hHm_ge
      _ = h ^ (2 - 2 * β) := by
          dsimp only [δ₀]
          rw [← Real.rpow_two h, ← Real.rpow_two (h ^ β), ← Real.rpow_mul hh_pos.le,
            ← Real.rpow_sub hh_pos, show β * 2 = 2 * β by ring]
      _ ≤ h ^ (1 + β) := by
          refine Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 ?_
          dsimp only [β]
          have hn2 : (3 : ℝ) ≤ (n : ℝ) + 1 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have h3 : 3 * (1 / ((n : ℝ) + 1)) ≤ 1 := by
            rw [show 3 * (1 / ((n : ℝ) + 1)) = 3 / ((n : ℝ) + 1) by ring,
              div_le_one (by positivity)]
            exact hn2
          linarith
  have h16a : (16 * C_b * (2 * M_g / c)) * (h ^ 2 / H_m) ≤
      (16 * C_b * (2 * M_g / c)) * h ^ (1 + β) :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  have h16b : (16 * C_b * M_c ^ 2) * h ^ 2 ≤ (16 * C_b * M_c ^ 2) * h ^ (1 + β) :=
    mul_le_mul_of_nonneg_left hsq_le_h1β (by positivity)
  linarith

/-- **Case B** of the non-tangential value bound: when `Q(w) ≥ (δ₀ / 2) ‖w‖²` on `e₁^⊥`, the
rank-one barrier cap point `p_*` at height `H₁ = c_H1 δ₀^n` yields `v y ≤ C_B * h^{1 + β}`. -/
private lemma nontangential_value_case_B {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v Q : EuclideanSpace ℝ (Fin n) → ℝ}
    {z₀ e₁ y : EuclideanSpace ℝ (Fin n)}
    {c M_g c_g M_H Lam C_Q C_b M_c c_r c_H1 : ℝ}
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hz₀_cl : z₀ ∈ closure Ω) (he₁_norm : ‖e₁‖ = 1)
    (hc : 0 < c) (hMg_pos : 0 < M_g) (hcg_pos : 0 < c_g) (hMH_pos : 0 < M_H) (hLam : 0 < Lam)
    (hCQ_pos : 0 < C_Q) (hCb_pos : 0 < C_b) (hMc_pos : 0 < M_c)
    (hcr_pos : 0 < c_r) (hcr1 : c_r ≤ c_g / M_H) (hcr2 : c_r ≤ 1 / (8 * C_Q))
    (hcH1_pos : 0 < c_H1) (hcH1_1 : c_H1 ≤ (c / (2 * M_g)) * c_r ^ 2)
    (hcH1_2 : c_H1 ≤ (c_g / (8 * M_H)) * (1 / 8 : ℝ) ^ (n - 1) / Lam)
    (hgeom_lb : ∀ q ∈ closure Ω, (c / (2 * M_g)) * ‖q - z₀‖ ^ 2 ≤ ⟪q - z₀, e₁⟫_ℝ)
    (hgeom_fr : ∀ z ∈ frontier Ω, ⟪z - z₀, e₁⟫_ℝ ≤ (M_H / (2 * c_g)) * ‖z - z₀‖ ^ 2)
    (hv_cont : ContinuousOn v (closure Ω)) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hv_conv_Ω : ConvexOn ℝ Ω v) (hv_conv_cl : ConvexOn ℝ (closure Ω) v)
    (hv_nonneg : ∀ q ∈ closure Ω, 0 ≤ v q) (hv_z₀ : v z₀ = 0)
    (hv_det : ∀ q ∈ Ω, (fderiv ℝ (∇ v) q).det ≤ Lam)
    (hv_fr_quad : ∀ z ∈ frontier Ω, v z ≤ C_b * ‖z - z₀‖ ^ 2)
    (hQ_scale : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin n)), Q (s • w) = s ^ 2 * Q w)
    (hQ_tay : ∀ z ∈ frontier Ω,
      |v z - Q ((z - z₀) - ⟪z - z₀, e₁⟫_ℝ • e₁)| ≤ C_Q * ‖z - z₀‖ ^ 3)
    (hno_pos_slope : ∀ ε : ℝ, 0 < ε → ∃ q ∈ closure Ω, v q < ε * ⟪q - z₀, e₁⟫_ℝ)
    (hyΩ : y ∈ Ω)
    (hh_pos : 0 < ⟪y - z₀, e₁⟫_ℝ) (hh_le1 : ⟪y - z₀, e₁⟫_ℝ ≤ 1)
    (hh_le_cg : ⟪y - z₀, e₁⟫_ℝ ≤ c_g / M_H)
    (hh_le_cH1 : ⟪y - z₀, e₁⟫_ℝ ≤ (c_H1 / 2) ^ (n + 1))
    (hy'_le : ‖(y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁‖ ≤ M_c * ⟪y - z₀, e₁⟫_ℝ)
    (hno_A : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → ⟪w, e₁⟫_ℝ = 0 →
      ⟪y - z₀, e₁⟫_ℝ ^ ((1 : ℝ) / ((n : ℝ) + 1)) / 2 < Q w) :
    v y ≤ (c_g / (8 * M_H) + (M_g / c) * (1 / 8) +
        (16 * C_b * (2 * M_g / c)) / c_H1 + 16 * C_b * M_c ^ 2) *
      ⟪y - z₀, e₁⟫_ℝ ^ (1 + (1 : ℝ) / ((n : ℝ) + 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set β : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hβ_pos : 0 < β := by positivity
  have hβ_lt1 : β < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set h : ℝ := ⟪y - z₀, e₁⟫_ℝ
  set δ₀ : ℝ := h ^ β
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hh_pos β
  have hδ₀_le1 : δ₀ ≤ 1 := Real.rpow_le_one hh_pos.le hh_le1 hβ_pos.le
  have hδ₀_pow_np1 : δ₀ ^ (n + 1) = h := by
    dsimp only [δ₀, β]
    rw [← Real.rpow_natCast (h ^ _) (n + 1), ← Real.rpow_mul hh_pos.le]
    push_cast
    rw [one_div_mul_cancel (by positivity : (n : ℝ) + 1 ≠ 0), Real.rpow_one]
  have hδ₀_mul_h : δ₀ * h = h ^ (1 + β) := by
    dsimp only [δ₀]; rw [Real.rpow_add hh_pos, Real.rpow_one, mul_comm]
  have hsq_le_h1β : h ^ 2 ≤ h ^ (1 + β) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 (by linarith)
  have hQ_coerc : ∀ w : E, ⟪w, e₁⟫_ℝ = 0 → (δ₀ / 2) * ‖w‖ ^ 2 ≤ Q w := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hne
    · have hQ0 : Q 0 = 0 := by
        have := hQ_scale 0 0; simpa using this
      simp [hQ0]
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hne
    set uw := ‖w‖⁻¹ • w
    have huwn : ‖uw‖ = 1 := by
      dsimp only [uw]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
    have huwo : ⟪uw, e₁⟫_ℝ = 0 := by
      dsimp only [uw]; rw [real_inner_smul_left, hw, mul_zero]
    have hgt := hno_A uw huwn huwo
    have hsc : Q w = ‖w‖ ^ 2 * Q uw := by
      have : w = ‖w‖ • uw := by dsimp only [uw]; rw [smul_inv_smul₀ hwn.ne']
      conv_lhs => rw [this]
      exact hQ_scale ‖w‖ uw
    rw [hsc]
    have := mul_le_mul_of_nonneg_left hgt.le (sq_nonneg ‖w‖)
    linarith
  set H_1 : ℝ := c_H1 * δ₀ ^ n
  have hH1_pos : 0 < H_1 := by positivity
  have hh_le_H1 : h ≤ H_1 / 2 := by
    have h2 : δ₀ ≤ c_H1 / 2 := by
      have := Real.rpow_le_rpow hh_pos.le hh_le_cH1 hβ_pos.le
      rw [← Real.rpow_natCast (c_H1 / 2) (n + 1), ← Real.rpow_mul (by positivity)] at this
      dsimp only [δ₀, β] at this ⊢
      push_cast at this
      rw [mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0), Real.rpow_one] at this
      exact this
    have h3 : h = δ₀ * δ₀ ^ n := by rw [← pow_succ', hδ₀_pow_np1]
    rw [h3]
    dsimp only [H_1]
    have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hδ₀_pos.le n)
    linarith
  obtain ⟨p_star, hp_cl, hp_x1, hvp_le⟩ := exists_coercive_cap_point_of_det_le hn hΩo hΩb hΩc
    hz₀_cl he₁_norm hc hMg_pos hcg_pos hMH_pos hLam hCQ_pos hcr_pos hcr1 hcr2
    hcH1_pos hcH1_1 hcH1_2 hδ₀_pos hδ₀_le1 hgeom_lb hgeom_fr hv_cont hv_cd hv_conv_Ω hv_z₀ hv_det
    hQ_tay hQ_coerc hno_pos_slope
  have hray := convex_ray_bound_from_upper_point hΩo hΩb hv_conv_cl hv_nonneg hv_fr_quad
    he₁_norm hc hMg_pos hcg_pos hMH_pos hCb_pos.le hMc_pos.le
    hgeom_lb hgeom_fr hp_cl hyΩ hh_pos (by rw [hp_x1]; exact hh_le_H1) hh_le_cg hy'_le
  rw [hp_x1] at hray
  set c_2 : ℝ := c_g / (8 * M_H) + (M_g / c) * (1 / 8)
  have ht1 : (h / H_1) * v p_star ≤ c_2 * h ^ (1 + β) := by
    calc (h / H_1) * v p_star ≤ (h / H_1) * (c_2 * δ₀ * H_1) :=
          mul_le_mul_of_nonneg_left hvp_le (by positivity)
      _ = c_2 * (δ₀ * h) := by field_simp [hH1_pos.ne']
      _ = c_2 * h ^ (1 + β) := by rw [hδ₀_mul_h]
  have ht2 : h ^ 2 / H_1 = (1 / c_H1) * h ^ (1 + β) := by
    have h1 : h = δ₀ * δ₀ ^ n := by rw [← pow_succ', hδ₀_pow_np1]
    have hsq_eq : h ^ 2 = h * (δ₀ * δ₀ ^ n) := by rw [sq]; exact congrArg (h * ·) h1
    dsimp only [H_1]
    calc h ^ 2 / (c_H1 * δ₀ ^ n) = (h * (δ₀ * δ₀ ^ n)) / (c_H1 * δ₀ ^ n) := by rw [hsq_eq]
      _ = (1 / c_H1) * (δ₀ * h) := by field_simp [hcH1_pos.ne', (pow_ne_zero n hδ₀_pos.ne')]
      _ = (1 / c_H1) * h ^ (1 + β) := by rw [hδ₀_mul_h]
  dsimp only [H_1] at ht2
  dsimp only at hray
  rw [ht2] at hray
  have h16b : (16 * C_b * M_c ^ 2) * h ^ 2 ≤ (16 * C_b * M_c ^ 2) * h ^ (1 + β) :=
    mul_le_mul_of_nonneg_left hsq_le_h1β (by positivity)
  have h16a : (16 * C_b * (2 * M_g / c)) * ((1 / c_H1) * h ^ (1 + β)) =
      (16 * C_b * (2 * M_g / c)) / c_H1 * h ^ (1 + β) := by ring
  dsimp only [c_2, H_1, h] at ht1 h16b h16a ⊢
  linarith only [hray, ht1, h16a, h16b]

/-- Ball-inside-cone convexity estimate converting a non-tangential value bound
`v y ≤ C_v x₁(y)^{1+β}` on the `(2 M_cone + 1, r_v)`-cone into `‖∇ v x‖ ≤ C_grad x₁(x)^β` on the
`(M_cone, r_nt)`-cone. -/
private lemma nontangential_grad_of_value_cone {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {z₀ e₁ x : EuclideanSpace ℝ (Fin n)}
    {M_cone r_v r_slice c_slice C_v β : ℝ}
    (hΩo : IsOpen Ω) (he₁_norm : ‖e₁‖ = 1) (hMcone : 1 ≤ M_cone)
    (hCv_pos : 0 < C_v) (hβ_pos : 0 < β) (hcslice_pos : 0 < c_slice)
    (hslice : ∀ δ ∈ Ioc (0 : ℝ) r_slice, ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪w, e₁⟫_ℝ = 0 → ‖w‖ ≤ c_slice * Real.sqrt δ → z₀ + δ • e₁ + w ∈ Ω)
    (hv_conv_Ω : ConvexOn ℝ Ω v) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hv_nonneg : ∀ q ∈ closure Ω, 0 ≤ v q)
    (hv_cone : ∀ y ∈ Ω, 0 < ⟪y - z₀, e₁⟫_ℝ → ⟪y - z₀, e₁⟫_ℝ ≤ r_v →
      ‖(y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁‖ ≤ (2 * M_cone + 1) * ⟪y - z₀, e₁⟫_ℝ →
      v y ≤ C_v * ⟪y - z₀, e₁⟫_ℝ ^ (1 + β))
    (hxΩ : x ∈ Ω) (hh_pos : 0 < ⟪x - z₀, e₁⟫_ℝ)
    (hh_le_rv : ⟪x - z₀, e₁⟫_ℝ ≤ r_v / 2)
    (hh_le_slice : ⟪x - z₀, e₁⟫_ℝ ≤ 2 * r_slice / 3)
    (hh_le_cap : ⟪x - z₀, e₁⟫_ℝ ≤ c_slice ^ 2 / (2 * (M_cone + 1) ^ 2))
    (hx'_le : ‖(x - z₀) - ⟪x - z₀, e₁⟫_ℝ • e₁‖ ≤ M_cone * ⟪x - z₀, e₁⟫_ℝ) :
    ‖∇ v x‖ ≤ (4 * (2 : ℝ) ^ (1 + β) * C_v) * ⟪x - z₀, e₁⟫_ℝ ^ β := by
  let E := EuclideanSpace ℝ (Fin n)
  set h : ℝ := ⟪x - z₀, e₁⟫_ℝ
  set x' : E := (x - z₀) - h • e₁
  rcases eq_or_ne (∇ v x) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  set w : E := ‖∇ v x‖⁻¹ • ∇ v x
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hne).ne']
  set y : E := x + (h / 4) • w
  have hwe : |⟪w, e₁⟫_ℝ| ≤ 1 := by
    calc |⟪w, e₁⟫_ℝ| ≤ ‖w‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hw_norm, he₁_norm, mul_one]
  have hy_x1_eq : ⟪y - z₀, e₁⟫_ℝ = h + (h / 4) * ⟪w, e₁⟫_ℝ := by
    have hsub : y - z₀ = (x - z₀) + (h / 4) • w := by dsimp only [y]; abel
    rw [hsub, inner_add_left, real_inner_smul_left]
  have hy_x1_lo : (3 / 4) * h ≤ ⟪y - z₀, e₁⟫_ℝ := by
    rw [hy_x1_eq]
    have := mul_le_mul_of_nonneg_left (abs_le.1 hwe).1 (by positivity : (0 : ℝ) ≤ h / 4)
    linarith only [this]
  have hy_x1_hi : ⟪y - z₀, e₁⟫_ℝ ≤ (5 / 4) * h := by
    rw [hy_x1_eq]
    have := mul_le_mul_of_nonneg_left (abs_le.1 hwe).2 (by positivity : (0 : ℝ) ≤ h / 4)
    linarith only [this]
  have hy_x1_pos : 0 < ⟪y - z₀, e₁⟫_ℝ := by linarith
  have hy_x1_le_rv : ⟪y - z₀, e₁⟫_ℝ ≤ r_v := by linarith
  have hy'_norm : ‖(y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁‖ ≤ (M_cone + 1 / 2) * h := by
    have hid : (y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁ =
        x' + ((h / 4) • w - ⟪(h / 4) • w, e₁⟫_ℝ • e₁) := by
      have hsub : y - z₀ = (x - z₀) + (h / 4) • w := by dsimp only [y]; abel
      rw [hsub, inner_add_left]
      dsimp only [x', h]; module
    have hproj : ‖(h / 4) • w - ⟪(h / 4) • w, e₁⟫_ℝ • e₁‖ ≤ h / 2 := by
      calc ‖(h / 4) • w - ⟪(h / 4) • w, e₁⟫_ℝ • e₁‖
          ≤ ‖(h / 4) • w‖ + ‖⟪(h / 4) • w, e₁⟫_ℝ • e₁‖ := norm_sub_le _ _
        _ = h / 4 + |⟪(h / 4) • w, e₁⟫_ℝ| := by
            rw [norm_smul (h / 4) w, norm_smul (⟪(h / 4) • w, e₁⟫_ℝ) e₁,
              Real.norm_of_nonneg (by positivity), hw_norm,
              Real.norm_eq_abs, he₁_norm, mul_one, mul_one]
        _ ≤ h / 4 + h / 4 := by
            have h1 : |⟪(h / 4) • w, e₁⟫_ℝ| ≤ h / 4 := by
              calc |⟪(h / 4) • w, e₁⟫_ℝ| ≤ ‖(h / 4) • w‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
                _ = h / 4 := by
                    rw [norm_smul (h / 4) w, Real.norm_of_nonneg (by positivity), hw_norm,
                      he₁_norm, mul_one, mul_one]
            linarith
        _ = h / 2 := by ring
    rw [hid]
    calc ‖x' + ((h / 4) • w - ⟪(h / 4) • w, e₁⟫_ℝ • e₁)‖
        ≤ ‖x'‖ + ‖(h / 4) • w - ⟪(h / 4) • w, e₁⟫_ℝ • e₁‖ := norm_add_le _ _
      _ ≤ M_cone * h + h / 2 := add_le_add hx'_le hproj
      _ = (M_cone + 1 / 2) * h := by ring
  have hyΩ : y ∈ Ω := by
    have hδ_le : ⟪y - z₀, e₁⟫_ℝ ≤ r_slice := by linarith
    have hy'_slice : ‖(y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁‖ ≤ c_slice * Real.sqrt ⟪y - z₀, e₁⟫_ℝ := by
      have hsq : ((M_cone + 1 / 2) * h) ^ 2 ≤ (c_slice * Real.sqrt ⟪y - z₀, e₁⟫_ℝ) ^ 2 := by
        rw [mul_pow c_slice, Real.sq_sqrt hy_x1_pos.le]
        have h2 : (M_cone + 1) ^ 2 * h ≤ c_slice ^ 2 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M_cone + 1) ^ 2)).1 hh_le_cap
          linarith
        have h3 : (M_cone + 1 / 2) ^ 2 ≤ (M_cone + 1) ^ 2 :=
          (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
        calc ((M_cone + 1 / 2) * h) ^ 2 = ((M_cone + 1 / 2) ^ 2 * h) * h := by ring
          _ ≤ ((M_cone + 1) ^ 2 * h) * h :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hh_pos.le) hh_pos.le
          _ ≤ (c_slice ^ 2 / 2) * h := mul_le_mul_of_nonneg_right h2 hh_pos.le
          _ = c_slice ^ 2 * ((1 / 2) * h) := by ring
          _ ≤ c_slice ^ 2 * ⟪y - z₀, e₁⟫_ℝ :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c_slice)
      refine hy'_norm.trans ?_
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
    have hmem := hslice ⟪y - z₀, e₁⟫_ℝ ⟨hy_x1_pos, hδ_le⟩
      ((y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁)
      (by rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring)
      hy'_slice
    have hid : z₀ + ⟪y - z₀, e₁⟫_ℝ • e₁ + ((y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁) = y := by abel
    rwa [hid] at hmem
  have hy'_cone : ‖(y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁‖ ≤ (2 * M_cone + 1) * ⟪y - z₀, e₁⟫_ℝ := by
    refine hy'_norm.trans ?_
    calc (M_cone + 1 / 2) * h = ((4 / 3) * M_cone + 2 / 3) * ((3 / 4) * h) := by ring
      _ ≤ (2 * M_cone + 1) * ((3 / 4) * h) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2 * M_cone + 1) * ⟪y - z₀, e₁⟫_ℝ :=
          mul_le_mul_of_nonneg_left hy_x1_lo (by linarith)
  have hvy_le : v y ≤ C_v * (2 * h) ^ (1 + β) := by
    refine (hv_cone y hyΩ hy_x1_pos hy_x1_le_rv hy'_cone).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy_x1_pos.le (by linarith) (by positivity)) hCv_pos.le
  have hsubg := fderiv_sub_le_of_convexOn hΩo hv_conv_Ω hxΩ
    ((hv_cd.contDiffAt (hΩo.mem_nhds hxΩ)).differentiableAt two_ne_zero) hyΩ
  rw [((hv_cd.contDiffAt (hΩo.mem_nhds hxΩ)).differentiableAt
    two_ne_zero).hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply] at hsubg
  have hinner_w : ⟪∇ v x, y - x⟫_ℝ = (h / 4) * ‖∇ v x‖ := by
    have : y - x = (h / 4) • w := by dsimp only [y]; abel
    rw [this, real_inner_smul_right]
    dsimp only [w]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [(norm_pos_iff.2 hne).ne']
  rw [hinner_w] at hsubg
  have hvx_nn : 0 ≤ v x := hv_nonneg x (subset_closure hxΩ)
  have hmul_le : (h / 4) * ‖∇ v x‖ ≤ C_v * (2 * h) ^ (1 + β) := by linarith
  have hsplit : (2 * h) ^ (1 + β) = (2 : ℝ) ^ (1 + β) * (h * h ^ β) := by
    rw [Real.mul_rpow zero_le_two hh_pos.le, Real.rpow_add hh_pos, Real.rpow_one]
  rw [hsplit] at hmul_le
  have hle : h * ‖∇ v x‖ ≤ h * ((4 * (2 : ℝ) ^ (1 + β) * C_v) * h ^ β) := by linarith
  exact le_of_mul_le_mul_left hle hh_pos

/-- **Non-tangential boundary `C^{1, β}` gradient estimate** (`β = 1 / (n + 1)`).
On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), for every convex
`u ∈ C(closure Ω) ∩ C²(Ω)` with `det D²u ≤ Lam` and `u = φ` on `frontier Ω` (`φ` `C³` bounded
by `Mφ`), and every cone aperture `M_cone ≥ 1`, there exist universal `r_nt > 0` and `C_grad > 0`
such that at every `z₀ ∈ frontier Ω` there is a supporting gradient `p₀ ∈ ℝⁿ` satisfying
`‖∇ u x - p₀‖ ≤ C_grad * x₁(x)^{1 / (n + 1)}` for all `x ∈ Ω` with `0 < x₁(x) ≤ r_nt` and
`‖x'(x)‖ ≤ M_cone * x₁(x)`. -/
theorem exists_nontangential_boundary_grad_holder {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {Lam Mφ M_cone : ℝ} (hLam : 0 < Lam) (hMφ : 0 ≤ Mφ) (hMcone : 1 ≤ M_cone) :
    ∃ (r_nt C_grad : ℝ), 0 < r_nt ∧ 0 < C_grad ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∀ z₀ ∈ frontier Ω,
          let e₁ := -(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)
          ∃ p₀ : EuclideanSpace ℝ (Fin n),
            ∀ x ∈ Ω,
              let x₁ := ⟪x - z₀, e₁⟫_ℝ
              let x' := (x - z₀) - x₁ • e₁
              0 < x₁ → x₁ ≤ r_nt → ‖x'‖ ≤ M_cone * x₁ →
              ‖∇ u x - p₀‖ ≤ C_grad * x₁ ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨A₀, B₀, _, _, hA₀_pos, hB₀_pos, _, _, hglob⟩ :=
    exists_global_barrier_and_grad_bounds hn_pos hΩo hΩb hΩc hWo hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign (fun z hz ↦ (hfrρ z hz).1) hhessρ hLam hMφ
  obtain ⟨c_g, M_g, M_H, M_3, δ_W, r_slice, c_slice, hcg_pos, hcg_Mg, hMH_pos, hM3_pos,
    hδW_pos, hr_slice_pos, hc_slice_pos, hcg_le, hMg_le, hball_bds, hgeom⟩ :=
    exists_uniformConvex_geometry hn_pos hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign hfrρ hhessρ
  have hMg_pos : 0 < M_g := lt_of_lt_of_le hcg_pos hcg_Mg
  set β : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hβ_pos : 0 < β := by positivity
  set K₀ : ℝ := Mφ * M_g / c + A₀ * M_g
  set K₁ : ℝ := Mφ * M_g / c + B₀ * M_g
  set K_max : ℝ := max K₀ K₁ + 1
  have hKmax_pos : 0 < K_max := by positivity
  set C_Q : ℝ := Mφ / 6 + (3 * Mφ * M_H) / (4 * c_g) +
    (K_max / c_g) * (M_3 / 6 + (3 * M_H ^ 2) / (4 * c_g)) + 1
  have hCQ_pos : 0 < C_Q := by positivity
  set C_b : ℝ := Mφ / 2 + K_max * (M_H / (2 * c_g)) + 1
  have hCb_pos : 0 < C_b := by positivity
  set c_lo : ℝ := c / (2 * M_g)
  have hclo_pos : 0 < c_lo := by positivity
  set δ₀_u : ℝ := min δ_W (c_g / (4 * M_H))
  have hδ₀u_pos : 0 < δ₀_u := lt_min hδW_pos (by positivity)
  set s_unif : ℝ := min (δ₀_u / 2) (Real.sqrt (δ₀_u * c_g / (2 * M_H)))
  have hsunif_pos : 0 < s_unif := lt_min (half_pos hδ₀u_pos) (Real.sqrt_pos.2 (by positivity))
  set s_cap : ℝ := min s_unif (c_g / M_H)
  have hscap_pos : 0 < s_cap := lt_min hsunif_pos (by positivity)
  set c_r : ℝ := min (c_g / M_H) (1 / (8 * C_Q))
  have hcr_pos : 0 < c_r := lt_min (by positivity) (by positivity)
  set c_H1 : ℝ := min (c_lo * c_r ^ 2) ((c_g / (8 * M_H)) * (1 / 8 : ℝ) ^ (n - 1) / Lam)
  have hcH1_pos : 0 < c_H1 := lt_min (by positivity) (by positivity)
  set c_2 : ℝ := c_g / (8 * M_H) + (M_g / c) * (1 / 8)
  set M_c : ℝ := 2 * M_cone + 1
  have hMc_pos : 0 < M_c := by linarith
  set r_v : ℝ := min (min (1 / 8 : ℝ) (c_g / M_H))
    (min ((s_cap * Real.sqrt c_lo / 2) ^ (n + 1)) ((c_H1 / 2) ^ (n + 1)))
  have hrv_pos : 0 < r_v := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (by positivity))
  set C_A : ℝ := (1 / c_lo) * (1 / 2 + 8 * C_Q / Real.sqrt c_lo) +
    16 * C_b * (2 * M_g / c) + 16 * C_b * M_c ^ 2
  set C_B : ℝ := c_2 + (16 * C_b * (2 * M_g / c)) / c_H1 + 16 * C_b * M_c ^ 2
  set C_v : ℝ := max C_A C_B + 1
  have hCv_pos : 0 < C_v := by positivity
  set r_nt : ℝ := min (min (r_v / 2) (2 * r_slice / 3))
    (c_slice ^ 2 / (2 * (M_cone + 1) ^ 2))
  have hrnt_pos : 0 < r_nt := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set C_grad : ℝ := 4 * (2 : ℝ) ^ (1 + β) * C_v
  have hCgrad_pos : 0 < C_grad := by positivity
  refine ⟨r_nt, C_grad, hrnt_pos, hCgrad_pos,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry z₀ hz₀_fr ↦ ?_⟩
  have hbar := (hglob hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry).1
  obtain ⟨g_φ, H_φ, -, hgφ_bd, -, hHφ_sym, hgφ_tay2, hgφ_tay3⟩ :=
    exists_grad_hess_extension_of_contDiffOn_three hΩo hΩc hMφ hφ_c hφ_cd hφ_b
  set g₀ := ∇ ρ z₀
  set e₁ := -(‖g₀‖⁻¹ • g₀)
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.2 (hfrρ z₀ hz₀_fr).2
  have hg₀_ge : c_g ≤ ‖g₀‖ := hcg_le z₀ hz₀_fr
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg₀_pos.ne']
  have hz₀_cl : z₀ ∈ closure Ω := frontier_subset_closure hz₀_fr
  have hgeom_z₀ := hgeom z₀ hz₀_fr
  set u_til : E → ℝ := fun y ↦ u y - φ z₀ - ⟪g_φ z₀, y - z₀⟫_ℝ
  have hutil_bounds : ∀ y ∈ closure Ω,
      -K₀ * ⟪y - z₀, e₁⟫_ℝ ≤ u_til y ∧ u_til y ≤ K₁ * ⟪y - z₀, e₁⟫_ℝ := fun y hy ↦ by
    have h1 := hbar y hy
    have htay := abs_le.1 (hgφ_tay2 z₀ hz₀_cl y hy)
    have hg := hgeom_z₀.1 y hy
    have hnorm_sq : ‖y - z₀‖ ^ 2 ≤ (2 * M_g / c) * ⟪y - z₀, e₁⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hg.2.2.2.1 (by positivity : (0 : ℝ) ≤ 2 * M_g / c)
      have hcan : (2 * M_g / c) * (c / (2 * M_g)) = 1 := by field_simp [hc.ne', hMg_pos.ne']
      rw [← mul_assoc, hcan, one_mul] at hmul
      exact hmul
    have hφ_err : (Mφ / 2) * ‖y - z₀‖ ^ 2 ≤ (Mφ * M_g / c) * ⟪y - z₀, e₁⟫_ℝ := by
      calc (Mφ / 2) * ‖y - z₀‖ ^ 2
          ≤ (Mφ / 2) * ((2 * M_g / c) * ⟪y - z₀, e₁⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
        _ = (Mφ * M_g / c) * ⟪y - z₀, e₁⟫_ℝ := by ring
    have hρ_lo : -(M_g * ⟪y - z₀, e₁⟫_ℝ) ≤ ρ y := by linarith [hg.2.2.1]
    have hAρ : -(A₀ * M_g * ⟪y - z₀, e₁⟫_ℝ) ≤ A₀ * ρ y := by
      have := mul_le_mul_of_nonneg_left hρ_lo hA₀_pos.le
      linarith only [this]
    have hBρ : -(B₀ * ρ y) ≤ B₀ * M_g * ⟪y - z₀, e₁⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left hρ_lo hB₀_pos.le
      linarith only [this]
    dsimp only [u_til, K₀, K₁]
    exact ⟨by linarith only [h1.1, htay.1, hφ_err, hAρ],
      by linarith only [h1.2, htay.2, hφ_err, hBρ]⟩
  set S_a : Set ℝ := {a : ℝ | ∀ y ∈ closure Ω, a * ⟪y - z₀, e₁⟫_ℝ ≤ u_til y}
  have hSa_ne : S_a.Nonempty := ⟨-K₀, fun y hy ↦ (hutil_bounds y hy).1⟩
  have hSa_bdd : BddAbove S_a := by
    obtain ⟨y₀, hy₀⟩ := hΩne
    have hy₀_x1 : 0 < ⟪y₀ - z₀, e₁⟫_ℝ := by
      have hρ_neg : ρ y₀ < 0 := (hsign y₀ (hclW (subset_closure hy₀))).1 hy₀
      have h1 := (hgeom_z₀.1 y₀ (subset_closure hy₀)).2.2.1
      have hpos : 0 < M_g * ⟪y₀ - z₀, e₁⟫_ℝ := by linarith
      exact pos_of_mul_pos_right hpos hMg_pos.le
    refine ⟨K₁, fun a ha ↦ ?_⟩
    have h1 := ha y₀ (subset_closure hy₀)
    have h2 := (hutil_bounds y₀ (subset_closure hy₀)).2
    exact le_of_mul_le_mul_right (h1.trans h2) hy₀_x1
  set a₀ : ℝ := sSup S_a
  have ha₀_lo : -K₀ ≤ a₀ := le_csSup hSa_bdd (fun y hy ↦ (hutil_bounds y hy).1)
  have ha₀_hi : a₀ ≤ K₁ := csSup_le hSa_ne fun a ha ↦ by
    obtain ⟨y₀, hy₀⟩ := hΩne
    have hy₀_x1 : 0 < ⟪y₀ - z₀, e₁⟫_ℝ := by
      have hρ_neg : ρ y₀ < 0 := (hsign y₀ (hclW (subset_closure hy₀))).1 hy₀
      have h1 := (hgeom_z₀.1 y₀ (subset_closure hy₀)).2.2.1
      have hpos : 0 < M_g * ⟪y₀ - z₀, e₁⟫_ℝ := by linarith
      exact pos_of_mul_pos_right hpos hMg_pos.le
    exact le_of_mul_le_mul_right ((ha y₀ (subset_closure hy₀)).trans
      (hutil_bounds y₀ (subset_closure hy₀)).2) hy₀_x1
  have ha₀_abs : |a₀| ≤ K_max := by
    rw [abs_le]; dsimp only [K_max]
    exact ⟨by linarith [le_max_left K₀ K₁], by linarith [le_max_right K₀ K₁]⟩
  have ha₀_mem : a₀ ∈ S_a := fun y hy ↦ by
    have hx₁_nn : 0 ≤ ⟪y - z₀, e₁⟫_ℝ := le_trans (by positivity) (hgeom_z₀.1 y hy).2.2.2.1
    rcases eq_or_lt_of_le hx₁_nn with h0 | hpos
    · rw [← h0, mul_zero]
      have hnorm0 : ‖y - z₀‖ ^ 2 ≤ 0 := by
        have h1 := (hgeom_z₀.1 y hy).2.2.2.1
        rw [← h0] at h1
        exact nonpos_of_mul_nonpos_right h1 (by positivity)
      have hyz : y = z₀ := sub_eq_zero.1 (norm_eq_zero.1
        (le_antisymm ((sq_le_sq₀ (norm_nonneg _) le_rfl).1 (by simpa using hnorm0))
          (norm_nonneg _)))
      simp [u_til, hyz, hbdry hz₀_fr]
    · have hle : a₀ ≤ u_til y / ⟪y - z₀, e₁⟫_ℝ :=
        csSup_le hSa_ne fun a ha ↦ (le_div_iff₀ hpos).2 (ha y hy)
      exact (le_div_iff₀ hpos).1 hle
  set p₀ : E := g_φ z₀ + a₀ • e₁
  refine ⟨p₀, ?_⟩
  set v : E → ℝ := fun y ↦ u_til y - a₀ * ⟪y - z₀, e₁⟫_ℝ
  have hv_eq_u : ∀ y : E, v y = u y - φ z₀ - ⟪p₀, y - z₀⟫_ℝ := fun y ↦ by
    dsimp only [v, u_til, p₀]
    rw [inner_add_left, real_inner_smul_left, real_inner_comm e₁ (y - z₀)]; ring
  have hv_z₀ : v z₀ = 0 := by simp [v, u_til, hbdry hz₀_fr]
  have hv_nonneg : ∀ y ∈ closure Ω, 0 ≤ v y := fun y hy ↦ sub_nonneg.2 (ha₀_mem y hy)
  have hv_cont : ContinuousOn v (closure Ω) :=
    ((hu_c.sub continuousOn_const).sub
      (continuousOn_const.inner (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inner continuousOn_const))
  have hv_cd : ContDiffOn ℝ 2 v Ω := by
    have hfn : v = fun y ↦ u y - φ z₀ - ⟪p₀, y - z₀⟫_ℝ := funext hv_eq_u
    rw [hfn]
    exact (hu_cd.sub contDiffOn_const).sub
      (contDiffOn_const.inner ℝ (contDiffOn_id.sub contDiffOn_const))
  have hv_conv_Ω : ConvexOn ℝ Ω v := by
    refine ⟨hΩc, fun a ha b hb s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
    have hcv := hu_conv.2 ha hb hs₁ hs₂ hsum
    have hlin : ⟪p₀, s₁ • a + s₂ • b - z₀⟫_ℝ =
        s₁ * ⟪p₀, a - z₀⟫_ℝ + s₂ * ⟪p₀, b - z₀⟫_ℝ := by
      have hid : s₁ • a + s₂ • b - z₀ = s₁ • (a - z₀) + s₂ • (b - z₀) := by
        have : z₀ = (s₁ + s₂) • z₀ := by rw [hsum, one_smul]
        conv_lhs => rw [this]
        module
      rw [hid, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [hv_eq_u, smul_eq_mul] at hcv ⊢
    have hφz : φ z₀ = s₁ * φ z₀ + s₂ * φ z₀ := by rw [← add_mul, hsum, one_mul]
    linarith
  have hv_conv_cl : ConvexOn ℝ (closure Ω) v :=
    convexOn_closure_of_continuousOn_of_convexOn hΩc hv_cont hv_conv_Ω
  have hv_grad : ∀ y ∈ Ω, ∇ v y = ∇ u y - p₀ := fun y hy ↦ by
    have hdu := (hu_cd.contDiffAt (hΩo.mem_nhds hy)).differentiableAt two_ne_zero
    have hfd : HasFDerivAt v ((InnerProductSpace.toDual ℝ E) (∇ u y - p₀)) y := by
      have hfn : v = fun p ↦ u p - φ z₀ - ⟪p₀, p - z₀⟫_ℝ := funext hv_eq_u
      rw [hfn]
      have hlin : HasFDerivAt (fun p : E ↦ ⟪p₀, p - z₀⟫_ℝ)
          ((InnerProductSpace.toDual ℝ E) p₀) y := by
        have := ((InnerProductSpace.toDual ℝ E) p₀).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub_const z₀)
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq,
          InnerProductSpace.toDual_apply_apply] using this
      convert (hdu.hasGradientAt.hasFDerivAt.sub_const (φ z₀)).sub hlin using 1
      rw [map_sub]
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hv_det : ∀ y ∈ Ω, (fderiv ℝ (∇ v) y).det ≤ Lam := fun y hy ↦ by
    have hgrad_eq : ∇ v =ᶠ[𝓝 y] fun z ↦ ∇ u z - p₀ :=
      Filter.eventually_of_mem (hΩo.mem_nhds hy) fun z hz ↦ hv_grad z hz
    have hfd_eq : fderiv ℝ (∇ v) y = fderiv ℝ (∇ u) y := by
      rw [hgrad_eq.fderiv_eq]
      exact (((hu_cd.contDiffAt (hΩo.mem_nhds hy)).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds.hasFDerivAt.sub_const p₀).fderiv
    rw [hfd_eq]; exact hdet y hy
  have hv_fr_quad : ∀ z ∈ frontier Ω, v z ≤ C_b * ‖z - z₀‖ ^ 2 := fun z hz ↦ by
    have htay := (abs_le.1 (hgφ_tay2 z₀ hz₀_cl z (frontier_subset_closure hz))).2
    have hfr := hgeom_z₀.2.1 z hz
    have hx₁_nn : 0 ≤ ⟪z - z₀, e₁⟫_ℝ :=
      le_trans (by positivity) (hgeom_z₀.1 z (frontier_subset_closure hz)).2.2.2.1
    have h1 : -a₀ * ⟪z - z₀, e₁⟫_ℝ ≤ K_max * ((M_H / (2 * c_g)) * ‖z - z₀‖ ^ 2) := by
      calc -a₀ * ⟪z - z₀, e₁⟫_ℝ ≤ K_max * ⟪z - z₀, e₁⟫_ℝ :=
            mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 ha₀_abs).1]) hx₁_nn
        _ ≤ K_max * ((M_H / (2 * c_g)) * ‖z - z₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hfr hKmax_pos.le
    have hvz : v z = (φ z - φ z₀ - ⟪g_φ z₀, z - z₀⟫_ℝ) - a₀ * ⟪z - z₀, e₁⟫_ℝ := by
      simp [v, u_til, hbdry hz]
    rw [hvz]
    have hsq := sq_nonneg ‖z - z₀‖
    dsimp only [C_b]
    linarith only [htay, h1, hsq]
  set H_ρ0 : E →L[ℝ] E := fderiv ℝ (∇ ρ) z₀
  have hHρ0_sym : ∀ v₁ v₂ : E, ⟪H_ρ0 v₁, v₂⟫_ℝ = ⟪v₁, H_ρ0 v₂⟫_ℝ := fun v₁ v₂ ↦ by
    dsimp only [H_ρ0]
    rw [TauCeti.fderiv_gradient]
    exact ((hρ3.contDiffAt (hWo.mem_nhds (hclW hz₀_cl))).of_le (m := 2)
      (by norm_num)).isSelfAdjoint_hessianOperator.isSymmetric v₁ v₂
  have hHρ0_bd : ‖H_ρ0‖ ≤ M_H := ((hball_bds z₀ hz₀_cl).2 z₀ (mem_closedBall_self hδW_pos.le)).1
  set Q : E → ℝ := fun w ↦ (1 / 2) * ⟪H_φ z₀ w, w⟫_ℝ - (a₀ / (2 * ‖g₀‖)) * ⟪H_ρ0 w, w⟫_ℝ
  have hQ_scale : ∀ (s : ℝ) (w : E), Q (s • w) = s ^ 2 * Q w := fun s w ↦ by
    dsimp only [Q]
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hQ_tay : ∀ z ∈ frontier Ω,
      |v z - Q ((z - z₀) - ⟪z - z₀, e₁⟫_ℝ • e₁)| ≤ C_Q * ‖z - z₀‖ ^ 3 := fun z hz ↦ by
    set d := z - z₀
    set x₁ := ⟪d, e₁⟫_ℝ
    set z' := d - x₁ • e₁
    have hx₁_nn : 0 ≤ x₁ :=
      le_trans (by positivity) (hgeom_z₀.1 z (frontier_subset_closure hz)).2.2.2.1
    have hx₁_fr : x₁ ≤ (M_H / (2 * c_g)) * ‖d‖ ^ 2 := hgeom_z₀.2.1 z hz
    have hφ3 := hgφ_tay3 z₀ hz₀_cl z (frontier_subset_closure hz)
    have hρ3_bd := (hgeom_z₀.1 z (frontier_subset_closure hz)).2.2.2.2
    rw [(hfrρ z hz).1, zero_add] at hρ3_bd
    have hdiff_φ := quad_form_diff_le he₁_norm hMφ (hgφ_bd z₀ hz₀_cl).2 hMH_pos hcg_pos
      (hHφ_sym z₀ hz₀_cl) hx₁_nn hx₁_fr
    have hdiff_ρ := quad_form_diff_le he₁_norm hMH_pos.le hHρ0_bd hMH_pos hcg_pos
      hHρ0_sym hx₁_nn hx₁_fr
    have hv_decomp : v z - Q z' =
        (φ z - φ z₀ - ⟪g_φ z₀, d⟫_ℝ - (1 / 2) * ⟪H_φ z₀ d, d⟫_ℝ) +
        (1 / 2) * (⟪H_φ z₀ d, d⟫_ℝ - ⟪H_φ z₀ z', z'⟫_ℝ) -
        (a₀ / ‖g₀‖) * (‖g₀‖ * x₁ - (1 / 2) * ⟪H_ρ0 d, d⟫_ℝ) -
        (a₀ / (2 * ‖g₀‖)) * (⟪H_ρ0 d, d⟫_ℝ - ⟪H_ρ0 z', z'⟫_ℝ) := by
      have hvz : v z = (φ z - φ z₀ - ⟪g_φ z₀, d⟫_ℝ) - a₀ * x₁ := by
        simp [v, u_til, d, x₁, hbdry hz]
      rw [hvz]; dsimp only [Q]; field_simp [hg₀_pos.ne']; ring
    have ha_div : |a₀ / ‖g₀‖| ≤ K_max / c_g := by
      rw [abs_div, abs_of_pos hg₀_pos]
      exact div_le_div₀ hKmax_pos.le ha₀_abs hcg_pos hg₀_ge
    rw [hv_decomp]
    calc |(φ z - φ z₀ - ⟪g_φ z₀, d⟫_ℝ - (1 / 2) * ⟪H_φ z₀ d, d⟫_ℝ) +
            (1 / 2) * (⟪H_φ z₀ d, d⟫_ℝ - ⟪H_φ z₀ z', z'⟫_ℝ) -
            (a₀ / ‖g₀‖) * (‖g₀‖ * x₁ - (1 / 2) * ⟪H_ρ0 d, d⟫_ℝ) -
            (a₀ / (2 * ‖g₀‖)) * (⟪H_ρ0 d, d⟫_ℝ - ⟪H_ρ0 z', z'⟫_ℝ)|
        ≤ |φ z - φ z₀ - ⟪g_φ z₀, d⟫_ℝ - (1 / 2) * ⟪H_φ z₀ d, d⟫_ℝ| +
            (1 / 2) * |⟪H_φ z₀ d, d⟫_ℝ - ⟪H_φ z₀ z', z'⟫_ℝ| +
            |a₀ / ‖g₀‖| * |‖g₀‖ * x₁ - (1 / 2) * ⟪H_ρ0 d, d⟫_ℝ| +
            (1 / 2) * |a₀ / ‖g₀‖| * |⟪H_ρ0 d, d⟫_ℝ - ⟪H_ρ0 z', z'⟫_ℝ| := by
          have h1 := abs_sub ((φ z - φ z₀ - ⟪g_φ z₀, d⟫_ℝ - (1 / 2) * ⟪H_φ z₀ d, d⟫_ℝ) +
            (1 / 2) * (⟪H_φ z₀ d, d⟫_ℝ - ⟪H_φ z₀ z', z'⟫_ℝ) -
            (a₀ / ‖g₀‖) * (‖g₀‖ * x₁ - (1 / 2) * ⟪H_ρ0 d, d⟫_ℝ))
            ((a₀ / (2 * ‖g₀‖)) * (⟪H_ρ0 d, d⟫_ℝ - ⟪H_ρ0 z', z'⟫_ℝ))
          have h2 := abs_sub ((φ z - φ z₀ - ⟪g_φ z₀, d⟫_ℝ - (1 / 2) * ⟪H_φ z₀ d, d⟫_ℝ) +
            (1 / 2) * (⟪H_φ z₀ d, d⟫_ℝ - ⟪H_φ z₀ z', z'⟫_ℝ))
            ((a₀ / ‖g₀‖) * (‖g₀‖ * x₁ - (1 / 2) * ⟪H_ρ0 d, d⟫_ℝ))
          have h3 := abs_add_le (φ z - φ z₀ - ⟪g_φ z₀, d⟫_ℝ - (1 / 2) * ⟪H_φ z₀ d, d⟫_ℝ)
            ((1 / 2) * (⟪H_φ z₀ d, d⟫_ℝ - ⟪H_φ z₀ z', z'⟫_ℝ))
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
          rw [abs_mul] at h2 h1
          have h4 : |a₀ / (2 * ‖g₀‖)| = (1 / 2) * |a₀ / ‖g₀‖| := by
            rw [show a₀ / (2 * ‖g₀‖) = (1 / 2) * (a₀ / ‖g₀‖) by ring, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          rw [h4] at h1
          linarith
      _ ≤ (Mφ / 6) * ‖d‖ ^ 3 +
            (1 / 2) * ((3 * Mφ * M_H / (2 * c_g)) * ‖d‖ ^ 3) +
            (K_max / c_g) * ((M_3 / 6) * ‖d‖ ^ 3) +
            (1 / 2) * (K_max / c_g) * ((3 * M_H * M_H / (2 * c_g)) * ‖d‖ ^ 3) := by
          refine add_le_add (add_le_add (add_le_add hφ3
            (mul_le_mul_of_nonneg_left hdiff_φ (by norm_num)))
            (mul_le_mul ha_div hρ3_bd (abs_nonneg _) (by positivity))) ?_
          have h1 := mul_le_mul ha_div hdiff_ρ (abs_nonneg _) (by positivity)
          linarith
      _ ≤ C_Q * ‖d‖ ^ 3 := by
          have hcub := pow_nonneg (norm_nonneg d) 3
          have hcoeff : Mφ / 6 + (1 / 2) * (3 * Mφ * M_H / (2 * c_g)) +
              (K_max / c_g) * (M_3 / 6) + (1 / 2) * (K_max / c_g) * (3 * M_H * M_H / (2 * c_g)) ≤
              C_Q := by
            dsimp only [C_Q]
            have : Mφ / 6 + (1 / 2) * (3 * Mφ * M_H / (2 * c_g)) + (K_max / c_g) * (M_3 / 6) +
                (1 / 2) * (K_max / c_g) * (3 * M_H * M_H / (2 * c_g)) =
                Mφ / 6 + (3 * Mφ * M_H) / (4 * c_g) +
                (K_max / c_g) * (M_3 / 6 + (3 * M_H ^ 2) / (4 * c_g)) := by ring
            linarith
          have := mul_le_mul_of_nonneg_right hcoeff hcub
          linarith [this]
  have hno_pos_slope : ∀ ε : ℝ, 0 < ε → ∃ q ∈ closure Ω, v q < ε * ⟪q - z₀, e₁⟫_ℝ := by
    intro ε hε
    by_contra hall
    push Not at hall
    have hmem_Sa : a₀ + ε ∈ S_a := fun q hq ↦ by
      have := hall q hq; dsimp only [v] at this; linarith
    linarith [le_csSup hSa_bdd hmem_Sa]
  have hv_cone : ∀ y ∈ Ω, 0 < ⟪y - z₀, e₁⟫_ℝ → ⟪y - z₀, e₁⟫_ℝ ≤ r_v →
      ‖(y - z₀) - ⟪y - z₀, e₁⟫_ℝ • e₁‖ ≤ (2 * M_cone + 1) * ⟪y - z₀, e₁⟫_ℝ →
      v y ≤ C_v * ⟪y - z₀, e₁⟫_ℝ ^ (1 + β) := by
    intro y hyΩ hh_pos hh_le_rv hy'_le
    have hh_le_18 : ⟪y - z₀, e₁⟫_ℝ ≤ 1 / 8 :=
      hh_le_rv.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hh_le_cg : ⟪y - z₀, e₁⟫_ℝ ≤ c_g / M_H :=
      hh_le_rv.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hh_le_scap : ⟪y - z₀, e₁⟫_ℝ ≤ (s_cap * Real.sqrt c_lo / 2) ^ (n + 1) :=
      hh_le_rv.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh_le_cH1 : ⟪y - z₀, e₁⟫_ℝ ≤ (c_H1 / 2) ^ (n + 1) :=
      hh_le_rv.trans ((min_le_right _ _).trans (min_le_right _ _))
    by_cases hA : ∃ w : E, ‖w‖ = 1 ∧ ⟪w, e₁⟫_ℝ = 0 ∧ Q w ≤ ⟪y - z₀, e₁⟫_ℝ ^ β / 2
    · have h1 := nontangential_value_case_A hn hΩo hΩb hΩc hWo hρ3 hc hcg_pos hMg_pos hMH_pos
        hδW_pos rfl rfl (min_le_left _ _) (min_le_right _ _) hscap_pos hCQ_pos hCb_pos hMc_pos
        hsign hhessρ (hfrρ z₀ hz₀_fr).1 hg₀_ge (hball_bds z₀ hz₀_cl).1
        (fun q hq ↦ ((hball_bds z₀ hz₀_cl).2 q hq).1) (fun q hq ↦ (hgeom_z₀.1 q hq).2.2.2.1)
        hgeom_z₀.2.1 hv_conv_cl hv_nonneg hv_fr_quad hQ_scale hQ_tay hyΩ hh_pos hh_le_18
        hh_le_cg hh_le_scap hy'_le hA
      have hCA_le : C_A ≤ C_v := (le_max_left C_A C_B).trans (le_add_of_nonneg_right zero_le_one)
      exact h1.trans (mul_le_mul_of_nonneg_right hCA_le (Real.rpow_nonneg hh_pos.le _))
    · push Not at hA
      have h1 := nontangential_value_case_B hn hΩo hΩb hΩc hz₀_cl he₁_norm hc hMg_pos hcg_pos
        hMH_pos hLam hCQ_pos hCb_pos hMc_pos hcr_pos (min_le_left _ _) (min_le_right _ _)
        hcH1_pos (min_le_left _ _) (min_le_right _ _) (fun q hq ↦ (hgeom_z₀.1 q hq).2.2.2.1)
        hgeom_z₀.2.1 hv_cont hv_cd hv_conv_Ω hv_conv_cl hv_nonneg hv_z₀ hv_det hv_fr_quad
        hQ_scale hQ_tay hno_pos_slope hyΩ hh_pos (by linarith) hh_le_cg hh_le_cH1 hy'_le hA
      have hCB_le : C_B ≤ C_v := (le_max_right C_A C_B).trans (le_add_of_nonneg_right zero_le_one)
      exact h1.trans (mul_le_mul_of_nonneg_right hCB_le (Real.rpow_nonneg hh_pos.le _))
  intro x hxΩ
  dsimp only
  intro hh_pos hh_le_rnt hx'_le
  rw [← hv_grad x hxΩ]
  exact nontangential_grad_of_value_cone hΩo he₁_norm hMcone hCv_pos hβ_pos hc_slice_pos
    hgeom_z₀.2.2 hv_conv_Ω hv_cd hv_nonneg hv_cone hxΩ hh_pos
    (hh_le_rnt.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hh_le_rnt.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hh_le_rnt.trans (min_le_right _ _)) hx'_le

end NonTangentialHolder

end TauCeti.PDE.MongeAmpere
