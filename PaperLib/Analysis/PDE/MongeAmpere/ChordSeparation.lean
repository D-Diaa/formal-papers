module

public import PaperLib.Analysis.PDE.MongeAmpere.ChordTaylor
import PaperLib.Analysis.PDE.MongeAmpere.ChordEndpoint
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-Point Boundary Chord Separation for Monge–Ampère Solutions

This module proves the small-distance two-point boundary chord separation lower bound
`c_S * ‖p - q‖ ^ 3 ≤ max (ut p) (ut q)` for `0 < ‖p - q‖ ≤ d₀`, combines it with
`twoPoint_chord_separation_large` to obtain the global uniform separation bound on `frontier Ω`,
and specializes it to `ut x = u x - (u y + ⟪∇ u y, x - y⟫_ℝ)` for every interior basepoint
`y ∈ Ω` using `mongeAmpere_global_c01_bounds`.

## Main declarations

* `TauCeti.PDE.twoPoint_chord_separation_small` — uniform cubic lower bound when `0 < ‖p - q‖ ≤ d₀`.
* `TauCeti.PDE.twoPoint_chord_separation` — global uniform cubic boundary separation for
  nonnegative convex classical Monge–Ampère solutions with `C³` boundary data.
* `TauCeti.PDE.twoPoint_chord_separation_interior` — uniform cubic boundary separation for every
  interior supporting tangent plane `u(y) + ⟪∇ u y, · - y⟫_ℝ` (`y ∈ Ω`).
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section SmallDistanceAndCombined

/-- Orthonormality identities for the unit normal `ν = ‖g‖⁻¹ • g` and orthogonal unit vector `e`. -/
private lemma unit_normal_orth_props {n : ℕ} {g e ν : EuclideanSpace ℝ (Fin n)}
    (hν : ν = ‖g‖⁻¹ • g) (hg : 0 < ‖g‖) (he : ‖e‖ = 1) (hge : ⟪g, e⟫_ℝ = 0) :
    ‖ν‖ = 1 ∧ ⟪ν, ν⟫_ℝ = 1 ∧ ⟪e, e⟫_ℝ = 1 ∧ ⟪ν, e⟫_ℝ = 0 ∧ ⟪e, ν⟫_ℝ = 0 := by
  have hν_norm : ‖ν‖ = 1 := by
    rw [hν, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
    exact inv_mul_cancel₀ hg.ne'
  have hν2 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm]; ring
  have he2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; ring
  have hνe : ⟪ν, e⟫_ℝ = 0 := by rw [hν, real_inner_smul_left, hge, mul_zero]
  exact ⟨hν_norm, hν2, he2, hνe, by rw [real_inner_comm, hνe]⟩

/-- Helper bound for the interior-mid normal coordinate lower bound: when `‖z - m₀‖ < K_0 * d`,
`‖z - p‖ > c_p * d`, `‖z - q‖ > c_p * d`, and `‖v'‖ < c_3 * d`, we have `|x₁| ≥ c_5 * d ^ 2`. -/
private lemma chord_small_mid_x1_lower {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {c_ρ C_ρ g_min r_W M_ρ c_s c_p : ℝ}
    (hc_ρ : 0 < c_ρ) (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ)
    (hc_s : 0 < c_s) (hc_p : 0 < c_p) (hc_p_le : c_p ≤ 1 / 2)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    (hρ_sep : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
      ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖)
    {p q m₀ e : EuclideanSpace ℝ (Fin n)} {p_n q_n d : ℝ}
    (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω) (hm₀ : m₀ ∈ Ω)
    (hd_pos : 0 < d) (hd_le1 : d ≤ 1) (hd_rW : d ≤ r_W / 2)
    (he_norm : ‖e‖ = 1) (hp_diff : p - m₀ = p_n • e) (hq_diff : q - m₀ = q_n • e)
    (hgrad_e0 : ⟪∇ ρ m₀, e⟫_ℝ = 0) (hgm₀_lo : g_min / 2 ≤ ‖∇ ρ m₀‖)
    (hpn_lo : c_s * d ≤ -p_n) (hpn_hi : -p_n ≤ d)
    (hqn_lo : c_s * d ≤ q_n) (hqn_hi : q_n ≤ d)
    (hgrad_p : ⟪∇ ρ p, e⟫_ℝ ≤ -(c_ρ * c_s / 2) * d)
    (hgrad_q : (c_ρ * c_s / 2) * d ≤ ⟪∇ ρ q, e⟫_ℝ)
    (hchord : ∀ s ∈ Icc p_n q_n,
      m₀ + s • e ∈ closure Ω ∧ ρ (m₀ + s • e) ≤ -(c_ρ / 2) * (s - p_n) * (q_n - s))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (hzp : c_p * d < ‖z - p‖) (hzq : c_p * d < ‖z - q‖)
    (hv'_lt : ‖(z - m₀) - ⟪‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀, z - m₀⟫_ℝ • (‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀) -
        ⟪e, z - m₀⟫_ℝ • e‖ <
      min (c_p / 4) (min (c_ρ * c_p ^ 2 / (32 * M_ρ)) (Real.sqrt (c_ρ * c_p ^ 2 / (16 * C_ρ)))) *
        d) :
    min (c_p / 4) (c_ρ * c_p ^ 2 / (16 * (M_ρ + C_ρ / 2))) * d ^ 2 ≤
      |⟪‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀, z - m₀⟫_ℝ| := by
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM_ρ
  have hm₀_cl : m₀ ∈ closure Ω := subset_closure hm₀
  have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
  have hgm₀_pos : 0 < ‖∇ ρ m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  let ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
  let x₁ := ⟪ν, z - m₀⟫_ℝ
  let s := ⟪e, z - m₀⟫_ℝ
  let v' := (z - m₀) - x₁ • ν - s • e
  let c_3 := min (c_p / 4)
    (min (c_ρ * c_p ^ 2 / (32 * M_ρ)) (Real.sqrt (c_ρ * c_p ^ 2 / (16 * C_ρ))))
  let c_5 := min (c_p / 4) (c_ρ * c_p ^ 2 / (16 * (M_ρ + C_ρ / 2)))
  obtain ⟨hν_norm, hν2, he2, hνe, heν⟩ :=
    unit_normal_orth_props (rfl : ν = _) hgm₀_pos he_norm hgrad_e0
  have hv'_ν : ⟪v', ν⟫_ℝ = 0 := by
    simp only [v', x₁, s, inner_sub_left, real_inner_smul_left, hν2, heν, mul_one, mul_zero,
      real_inner_comm (z - m₀) ν, sub_self]
  have hv'_e : ⟪v', e⟫_ℝ = 0 := by
    simp only [v', x₁, s, inner_sub_left, real_inner_smul_left, hνe, he2, mul_one, mul_zero,
      sub_zero, real_inner_comm (z - m₀) e, sub_self]
  have hgrad_m₀_v' : ⟪∇ ρ m₀, v'⟫_ℝ = 0 := by
    have h : ‖∇ ρ m₀‖ * ⟪ν, v'⟫_ℝ = ⟪∇ ρ m₀, v'⟫_ℝ := by
      simp only [ν, real_inner_smul_left]; field_simp [hgm₀_pos.ne']
    rw [← h, real_inner_comm v' ν, hv'_ν, mul_zero]
  have hc3_cp : c_3 ≤ c_p / 4 := min_le_left _ _
  have hc3_M : M_ρ * c_3 ≤ c_ρ * c_p ^ 2 / 32 := by
    have h1 : c_3 ≤ c_ρ * c_p ^ 2 / (32 * M_ρ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hM_ρ_pos.le
    have heq : M_ρ * (c_ρ * c_p ^ 2 / (32 * M_ρ)) = c_ρ * c_p ^ 2 / 32 := by
      field_simp [hM_ρ_pos.ne']
    linarith only [h2, heq]
  have hc3_C : (C_ρ / 2) * c_3 ^ 2 ≤ c_ρ * c_p ^ 2 / 32 := by
    have h1 : c_3 ≤ Real.sqrt (c_ρ * c_p ^ 2 / (16 * C_ρ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hc3_nn : 0 ≤ c_3 := by positivity
    have h2 : c_3 ^ 2 ≤ c_ρ * c_p ^ 2 / (16 * C_ρ) := by
      have hsq := pow_le_pow_left₀ hc3_nn h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_ρ / 2)
    have heq : (C_ρ / 2) * (c_ρ * c_p ^ 2 / (16 * C_ρ)) = c_ρ * c_p ^ 2 / 32 := by
      field_simp [hC_ρ.ne']; ring
    linarith only [h3, heq]
  -- If `|x₁| ≥ (c_p / 4) * d`, done immediately since `d ^ 2 ≤ d`.
  by_cases hx1_big : (c_p / 4) * d ≤ |x₁|
  · have h1 : c_5 * d ^ 2 ≤ (c_p / 4) * d ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg d)
    have h2 : (c_p / 4) * d ^ 2 ≤ (c_p / 4) * d := by
      have : d ^ 2 ≤ d := by nlinarith only [hd_pos, hd_le1]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    exact (h1.trans h2).trans hx1_big
  · push Not at hx1_big
    have hgv'_le : ∀ w ∈ closure Ω, ‖w - m₀‖ ≤ d → |⟪∇ ρ w, v'⟫_ℝ| ≤ M_ρ * c_3 * d ^ 2 := by
      intro w _ hw_le
      have hw_cb : w ∈ closedBall m₀ r_W := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hw_le, hd_rW, hr_W]
      have hlip := (hnbhd m₀ hm₀_cl w hw_cb).2.2.2
      have hsub : ⟪∇ ρ w, v'⟫_ℝ = ⟪∇ ρ w - ∇ ρ m₀, v'⟫_ℝ := by
        rw [inner_sub_left, hgrad_m₀_v', sub_zero]
      rw [hsub]
      calc |⟪∇ ρ w - ∇ ρ m₀, v'⟫_ℝ| ≤ ‖∇ ρ w - ∇ ρ m₀‖ * ‖v'‖ := abs_real_inner_le_norm _ _
        _ ≤ (M_ρ * ‖w - m₀‖) * ‖v'‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ ≤ (M_ρ * d) * (c_3 * d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_le hM_ρ_pos.le) hv'_lt.le (norm_nonneg _)
              (by positivity)
        _ = M_ρ * c_3 * d ^ 2 := by ring
    have hgν_le : ∀ w ∈ closure Ω, |x₁ * ⟪∇ ρ w, ν⟫_ℝ| ≤ M_ρ * |x₁| := fun w hw ↦ by
      rw [abs_mul]
      have h1 : |⟪∇ ρ w, ν⟫_ℝ| ≤ M_ρ := by
        calc |⟪∇ ρ w, ν⟫_ℝ| ≤ ‖∇ ρ w‖ * ‖ν‖ := abs_real_inner_le_norm _ _
          _ = ‖∇ ρ w‖ := by rw [hν_norm, mul_one]
          _ ≤ M_ρ := (hnbhd w hw w (Metric.mem_closedBall_self hr_W.le)).2.1
      calc |x₁| * |⟪∇ ρ w, ν⟫_ℝ| ≤ |x₁| * M_ρ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = M_ρ * |x₁| := mul_comm _ _
    have hgoal_of : (c_ρ * c_p ^ 2 / 16) * d ^ 2 ≤ (M_ρ + C_ρ / 2) * |x₁| → c_5 * d ^ 2 ≤ |x₁| :=
      fun h ↦ by
        have hden : 0 < M_ρ + C_ρ / 2 := by positivity
        have h1 : (c_ρ * c_p ^ 2 / (16 * (M_ρ + C_ρ / 2))) * d ^ 2 ≤ |x₁| := by
          have heq : (M_ρ + C_ρ / 2) * ((c_ρ * c_p ^ 2 / (16 * (M_ρ + C_ρ / 2))) * d ^ 2) =
              (c_ρ * c_p ^ 2 / 16) * d ^ 2 := by field_simp [hden.ne']
          exact le_of_mul_le_mul_left (heq.trans_le h) hden
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg d)).trans h1
    by_cases hs_hi : q_n < s
    · -- Subcase (ii): `s > q_n`, apply `hρ_sep` at `q`.
      have hsep := hρ_sep q (frontier_subset_closure hq) z hz_cl
      rw [hρ_fr q hq, hρ_fr z hz, zero_add] at hsep
      have hzq_eq : z - q = x₁ • ν + (s - q_n) • e + v' := by
        have h1 : z - q = (z - m₀) - (q - m₀) := by abel
        rw [h1, hq_diff]; simp only [v', sub_smul]; abel
      have hinner : ⟪∇ ρ q, z - q⟫_ℝ =
          x₁ * ⟪∇ ρ q, ν⟫_ℝ + (s - q_n) * ⟪∇ ρ q, e⟫_ℝ + ⟪∇ ρ q, v'⟫_ℝ := by
        rw [hzq_eq, inner_add_right, inner_add_right, real_inner_smul_right (y := ν),
          real_inner_smul_right (y := e)]
      have hterm : 0 ≤ (s - q_n) * ⟪∇ ρ q, e⟫_ℝ :=
        mul_nonneg (by linarith only [hs_hi]) (le_trans (by positivity) hgrad_q)
      have hq_norm : ‖q - m₀‖ ≤ d := by
        rw [hq_diff, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le (by positivity) hqn_lo)]
        exact hqn_hi
      have hqv := hgv'_le q (frontier_subset_closure hq) hq_norm
      have hqν := hgν_le q (frontier_subset_closure hq)
      have hsq : (c_p * d) ^ 2 ≤ ‖z - q‖ ^ 2 := pow_le_pow_left₀ (by positivity) hzq.le 2
      have h1 : (c_ρ / 2) * (c_p * d) ^ 2 ≤ (c_ρ / 2) * ‖z - q‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : M_ρ * c_3 * d ^ 2 ≤ (c_ρ * c_p ^ 2 / 32) * d ^ 2 :=
        mul_le_mul_of_nonneg_right hc3_M (sq_nonneg d)
      have h3 : M_ρ * |x₁| ≤ (M_ρ + C_ρ / 2) * |x₁| :=
        mul_le_mul_of_nonneg_right (by linarith only [hC_ρ]) (abs_nonneg x₁)
      apply hgoal_of
      have hc0 : 0 ≤ c_ρ * c_p ^ 2 * d ^ 2 := by positivity
      linarith only [hsep, hinner, hterm, (abs_le.mp hqv).1, (abs_le.mp hqν).1, h1, h2, h3, hc0,
        show (c_ρ / 2) * (c_p * d) ^ 2 = (c_ρ * c_p ^ 2 / 2) * d ^ 2 by ring]
    · push Not at hs_hi
      by_cases hs_lo : s < p_n
      · -- Subcase (iii): `s < p_n`, apply `hρ_sep` at `p`.
        have hsep := hρ_sep p (frontier_subset_closure hp) z hz_cl
        rw [hρ_fr p hp, hρ_fr z hz, zero_add] at hsep
        have hzp_eq : z - p = x₁ • ν + (s - p_n) • e + v' := by
          have h1 : z - p = (z - m₀) - (p - m₀) := by abel
          rw [h1, hp_diff]; simp only [v', sub_smul]; abel
        have hinner : ⟪∇ ρ p, z - p⟫_ℝ =
            x₁ * ⟪∇ ρ p, ν⟫_ℝ + (s - p_n) * ⟪∇ ρ p, e⟫_ℝ + ⟪∇ ρ p, v'⟫_ℝ := by
          rw [hzp_eq, inner_add_right, inner_add_right, real_inner_smul_right (y := ν),
            real_inner_smul_right (y := e)]
        have hgp_np : ⟪∇ ρ p, e⟫_ℝ ≤ 0 := hgrad_p.trans
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd_pos.le)
        have hterm : 0 ≤ (s - p_n) * ⟪∇ ρ p, e⟫_ℝ :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith only [hs_lo]) hgp_np
        have hp_norm : ‖p - m₀‖ ≤ d := by
          rw [hp_diff, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by nlinarith only [hpn_lo, hd_pos, hc_s])]
          exact hpn_hi
        have hpv := hgv'_le p (frontier_subset_closure hp) hp_norm
        have hpν := hgν_le p (frontier_subset_closure hp)
        have hsq : (c_p * d) ^ 2 ≤ ‖z - p‖ ^ 2 := pow_le_pow_left₀ (by positivity) hzp.le 2
        have h1 : (c_ρ / 2) * (c_p * d) ^ 2 ≤ (c_ρ / 2) * ‖z - p‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h2 : M_ρ * c_3 * d ^ 2 ≤ (c_ρ * c_p ^ 2 / 32) * d ^ 2 :=
          mul_le_mul_of_nonneg_right hc3_M (sq_nonneg d)
        have h3 : M_ρ * |x₁| ≤ (M_ρ + C_ρ / 2) * |x₁| :=
          mul_le_mul_of_nonneg_right (by linarith only [hC_ρ]) (abs_nonneg x₁)
        apply hgoal_of
        have hc0 : 0 ≤ c_ρ * c_p ^ 2 * d ^ 2 := by positivity
        linarith only [hsep, hinner, hterm, (abs_le.mp hpv).1, (abs_le.mp hpν).1, h1, h2, h3, hc0,
          show (c_ρ / 2) * (c_p * d) ^ 2 = (c_ρ * c_p ^ 2 / 2) * d ^ 2 by ring]
      · -- Subcase (i): `s ∈ [p_n, q_n]`, apply `rho_quad_upper_on_closure` at `y = m₀ + s • e`.
        push Not at hs_lo
        let y := m₀ + s • e
        obtain ⟨hy_cl, hρy_le⟩ := hchord s ⟨hs_lo, hs_hi⟩
        have hv'_cp : ‖v'‖ < (c_p / 4) * d :=
          hv'_lt.trans_le (mul_le_mul_of_nonneg_right hc3_cp hd_pos.le)
        have hsp_lo : (c_p / 2) * d ≤ s - p_n := by
          have hzp_eq : z - p = x₁ • ν + (s - p_n) • e + v' := by
            have h1 : z - p = (z - m₀) - (p - m₀) := by abel
            rw [h1, hp_diff]; simp only [v', sub_smul]; abel
          have htri : ‖z - p‖ ≤ |x₁| + |s - p_n| + ‖v'‖ := by
            rw [hzp_eq]
            calc ‖x₁ • ν + (s - p_n) • e + v'‖ ≤ ‖x₁ • ν + (s - p_n) • e‖ + ‖v'‖ :=
                  norm_add_le _ _
              _ ≤ ‖x₁ • ν‖ + ‖(s - p_n) • e‖ + ‖v'‖ := add_le_add (norm_add_le _ _) le_rfl
              _ = |x₁| + |s - p_n| + ‖v'‖ := by
                  rw [norm_smul x₁ ν, norm_smul (s - p_n) e, hν_norm, he_norm, mul_one, mul_one,
                    Real.norm_eq_abs, Real.norm_eq_abs]
          rw [abs_of_nonneg (a := s - p_n) (by linarith only [hs_lo])] at htri
          linarith only [hzp, htri, hx1_big, hv'_cp]
        have hqs_lo : (c_p / 2) * d ≤ q_n - s := by
          have hzq_eq : z - q = x₁ • ν + (s - q_n) • e + v' := by
            have h1 : z - q = (z - m₀) - (q - m₀) := by abel
            rw [h1, hq_diff]; simp only [v', sub_smul]; abel
          have htri : ‖z - q‖ ≤ |x₁| + |s - q_n| + ‖v'‖ := by
            rw [hzq_eq]
            calc ‖x₁ • ν + (s - q_n) • e + v'‖ ≤ ‖x₁ • ν + (s - q_n) • e‖ + ‖v'‖ :=
                  norm_add_le _ _
              _ ≤ ‖x₁ • ν‖ + ‖(s - q_n) • e‖ + ‖v'‖ := add_le_add (norm_add_le _ _) le_rfl
              _ = |x₁| + |s - q_n| + ‖v'‖ := by
                  rw [norm_smul x₁ ν, norm_smul (s - q_n) e, hν_norm, he_norm, mul_one, mul_one,
                    Real.norm_eq_abs, Real.norm_eq_abs]
          rw [abs_of_nonpos (a := s - q_n) (by linarith only [hs_hi])] at htri
          linarith only [hzq, htri, hx1_big, hv'_cp]
        have hρy_bd : ρ y ≤ -(c_ρ * c_p ^ 2 / 8) * d ^ 2 := by
          have hprod : ((c_p / 2) * d) * ((c_p / 2) * d) ≤ (s - p_n) * (q_n - s) :=
            mul_le_mul hsp_lo hqs_lo (by positivity) (by linarith only [hs_lo])
          have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ c_ρ / 2)
          linarith only [hρy_le, hmul,
            show (c_ρ / 2) * (((c_p / 2) * d) * ((c_p / 2) * d)) =
              (c_ρ * c_p ^ 2 / 8) * d ^ 2 by ring]
        have hup := rho_quad_upper_on_closure hΩ.convex hWo hclW hρ2 hρ_up hy_cl hz_cl
        rw [hρ_fr z hz] at hup
        change 0 ≤ ρ y + ⟪∇ ρ y, z - y⟫_ℝ + (C_ρ / 2) * ‖z - y‖ ^ 2 at hup
        have hzy_eq : z - y = x₁ • ν + v' := by simp only [y, v']; abel
        have hzy_sq : ‖z - y‖ ^ 2 = x₁ ^ 2 + ‖v'‖ ^ 2 := by
          rw [hzy_eq, ← real_inner_self_eq_norm_sq]
          have hνv : ⟪ν, v'⟫_ℝ = 0 := by rw [real_inner_comm, hv'_ν]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            hν2, hv'_ν, hνv]
          rw [real_inner_self_eq_norm_sq]; ring
        have hinner : ⟪∇ ρ y, z - y⟫_ℝ = x₁ * ⟪∇ ρ y, ν⟫_ℝ + ⟪∇ ρ y, v'⟫_ℝ := by
          rw [hzy_eq, inner_add_right, real_inner_smul_right (y := ν)]
        have hy_norm : ‖y - m₀‖ ≤ d := by
          rw [show y - m₀ = s • e by simp [y], norm_smul, he_norm, mul_one, Real.norm_eq_abs,
            abs_le]
          constructor <;> linarith only [hs_lo, hs_hi, hpn_hi, hqn_hi]
        have hyv := hgv'_le y hy_cl hy_norm
        have hyν := hgν_le y hy_cl
        have hx1_sq : x₁ ^ 2 ≤ |x₁| := by
          have h1 : |x₁| ≤ 1 := by nlinarith only [hx1_big, hc_p_le, hd_le1, hc_p, hd_pos]
          rw [← sq_abs]
          nlinarith only [h1, abs_nonneg x₁]
        have hv'_sq : (C_ρ / 2) * ‖v'‖ ^ 2 ≤ (c_ρ * c_p ^ 2 / 32) * d ^ 2 := by
          have h1 : ‖v'‖ ^ 2 ≤ (c_3 * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv'_lt.le 2
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C_ρ / 2)
          have h3 := mul_le_mul_of_nonneg_right hc3_C (sq_nonneg d)
          linarith only [h2, h3, show (C_ρ / 2) * (c_3 * d) ^ 2 = ((C_ρ / 2) * c_3 ^ 2) * d ^ 2
            by ring]
        have hM_term : M_ρ * c_3 * d ^ 2 ≤ (c_ρ * c_p ^ 2 / 32) * d ^ 2 :=
          mul_le_mul_of_nonneg_right hc3_M (sq_nonneg d)
        have hC_x1 : (C_ρ / 2) * x₁ ^ 2 ≤ (C_ρ / 2) * |x₁| :=
          mul_le_mul_of_nonneg_left hx1_sq (by positivity)
        have hC_zy : (C_ρ / 2) * ‖z - y‖ ^ 2 = (C_ρ / 2) * x₁ ^ 2 + (C_ρ / 2) * ‖v'‖ ^ 2 := by
          rw [hzy_sq]; ring
        have hM_add : M_ρ * |x₁| + (C_ρ / 2) * |x₁| = (M_ρ + C_ρ / 2) * |x₁| := by ring
        apply hgoal_of
        linarith only [hup, hρy_bd, hC_zy, hinner, (abs_le.mp hyv).2, (abs_le.mp hyν).2,
          hv'_sq, hM_term, hC_x1, hM_add]

/-- Boundary domination in the exterior (`‖z - m₀‖ ≥ K_0 * d`) and interior-mid
(`‖z - m₀‖ < K_0 * d`, `‖z - p‖, ‖z - q‖ > c_p * d`) regions. -/
private theorem chord_small_far_bound {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ phit ut : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {c_ρ C_ρ g_min r_W M_ρ c_s c_p M_H0 C_R C_c0 C_c1 C_c2 C_tr A C₁ M : ℝ}
    (hc_ρ : 0 < c_ρ) (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ)
    (hc_s : 0 < c_s) (hc_p : 0 < c_p) (hc_p_le : c_p ≤ 1 / 2)
    (hM_H0 : 0 < M_H0) (hC_R : 0 < C_R) (hC_c0 : 0 ≤ C_c0) (hC_c1 : 0 ≤ C_c1)
    (hC_c2 : 0 ≤ C_c2) (hM_nn : 0 ≤ M)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    (hρ_sep : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
      ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧ ‖∇ ρ x‖ ≤ M_ρ ∧
      ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧ ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖)
    {p q m₀ e : EuclideanSpace ℝ (Fin n)} {p_n q_n d : ℝ}
    (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω) (hm₀ : m₀ ∈ Ω)
    (hd_pos : 0 < d) (hd_le1 : d ≤ 1) (hd_rW2 : d ≤ r_W / 2)
    (he_norm : ‖e‖ = 1) (hp_diff : p - m₀ = p_n • e) (hq_diff : q - m₀ = q_n • e)
    (hgrad_e0 : ⟪∇ ρ m₀, e⟫_ℝ = 0) (hgm₀_lo : g_min / 2 ≤ ‖∇ ρ m₀‖)
    (hρm₀_lo : -(C_ρ / 2) * d ^ 2 ≤ ρ m₀)
    (hpn_lo : c_s * d ≤ -p_n) (hpn_hi : -p_n ≤ d)
    (hqn_lo : c_s * d ≤ q_n) (hqn_hi : q_n ≤ d)
    (hgrad_p : ⟪∇ ρ p, e⟫_ℝ ≤ -(c_ρ * c_s / 2) * d)
    (hgrad_q : (c_ρ * c_s / 2) * d ≤ ⟪∇ ρ q, e⟫_ℝ)
    (hchord : ∀ s ∈ Icc p_n q_n,
      m₀ + s • e ∈ closure Ω ∧ ρ (m₀ + s • e) ≤ -(c_ρ / 2) * (s - p_n) * (q_n - s))
    {c0 c1 c2 q_ν : ℝ} {g' h' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH0_bd : ‖fderiv ℝ (fderiv ℝ phit) m₀ -
      (fderiv ℝ phit m₀ (‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀) / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀‖ ≤ M_H0)
    (hc0_bd : |c0| ≤ C_c0 * d ^ 3) (hc1_bd : |c1| ≤ C_c1 * d ^ 2) (hc2_bd : |c2| ≤ C_c2 * d)
    (hqν_bd : |q_ν| ≤ M_H0 / 2)
    (htr_bd : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪w, ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
      |g' w| ≤ 3 * C_tr * d * Real.sqrt d * ‖w‖ ∧
      |h' w| ≤ 2 * C_tr * Real.sqrt d * ‖w‖ ∧
      h' w = (fderiv ℝ (fderiv ℝ phit) m₀ -
        (fderiv ℝ phit m₀ (‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀) / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀) e w)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (hzp : c_p * d < ‖z - p‖) (hzq : c_p * d < ‖z - q‖)
    (htay_z : let ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
      let x₁ := ⟪ν, z - m₀⟫_ℝ
      let s := ⟪e, z - m₀⟫_ℝ
      let v' := (z - m₀) - x₁ • ν - s • e
      ut z ≤ c0 + c1 * s + c2 * s ^ 2 + g' v' + s * h' v' + q_ν * x₁ ^ 2 +
        (1 / 2) * (fderiv ℝ (fderiv ℝ phit) m₀ -
          (fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀) v' v' +
        C_R * ‖z - m₀‖ ^ 3)
    (hA_ext : 2 + M_H0 / 2 + 1 ≤ A)
    (hC1_ext : M_H0 / 2 +
      (C_c0 + C_c1 + C_c2 + 9 * C_tr ^ 2 / 4 + C_tr ^ 2 + C_R) /
        ((c_ρ / (4 * M_ρ)) ^ 2 * (Real.sqrt (2 * C_ρ / c_ρ) + 2)) ≤ C₁)
    (hC1_mid : M_H0 / 2 +
      (C_c0 + C_c1 * (Real.sqrt (2 * C_ρ / c_ρ) + 2) +
        C_c2 * (Real.sqrt (2 * C_ρ / c_ρ) + 2) ^ 2 + 9 * C_tr ^ 2 / 4 +
        C_tr ^ 2 * (Real.sqrt (2 * C_ρ / c_ρ) + 2) ^ 2 +
        C_R * (Real.sqrt (2 * C_ρ / c_ρ) + 2) ^ 3) /
        (min (c_p / 4) (c_ρ * c_p ^ 2 / (16 * (M_ρ + C_ρ / 2)))) ^ 2 ≤ C₁)
    (hd_mid : (C_c0 + C_c1 * (Real.sqrt (2 * C_ρ / c_ρ) + 2) +
        C_c2 * (Real.sqrt (2 * C_ρ / c_ρ) + 2) ^ 2 + 9 * C_tr ^ 2 / 4 +
        C_tr ^ 2 * (Real.sqrt (2 * C_ρ / c_ρ) + 2) ^ 2 +
        C_R * (Real.sqrt (2 * C_ρ / c_ρ) + 2) ^ 3) * d ≤
      (min (c_p / 4) (min (c_ρ * c_p ^ 2 / (32 * M_ρ))
        (Real.sqrt (c_ρ * c_p ^ 2 / (16 * C_ρ))))) ^ 2) :
    let ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
    let x₁ := ⟪ν, z - m₀⟫_ℝ
    let s := ⟪e, z - m₀⟫_ℝ
    let v' := (z - m₀) - x₁ • ν - s • e
    ut z ≤ 4 * M + A * ‖v'‖ ^ 2 + (C₁ / d) * x₁ ^ 2 := by
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM_ρ
  have hm₀_cl : m₀ ∈ closure Ω := subset_closure hm₀
  have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
  have hgm₀_pos : 0 < ‖∇ ρ m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  let ν : EuclideanSpace ℝ (Fin n) := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
  let x₁ : ℝ := ⟪ν, z - m₀⟫_ℝ
  let s : ℝ := ⟪e, z - m₀⟫_ℝ
  let v' : EuclideanSpace ℝ (Fin n) := (z - m₀) - x₁ • ν - s • e
  let K_0 : ℝ := Real.sqrt (2 * C_ρ / c_ρ) + 2
  have hK_0_ge2 : 2 ≤ K_0 := by
    simp only [K_0]; linarith only [Real.sqrt_nonneg (2 * C_ρ / c_ρ)]
  have hK_0_pos : 0 < K_0 := by linarith only [hK_0_ge2]
  let c_1 : ℝ := c_ρ / (4 * M_ρ)
  have hc_1 : 0 < c_1 := by positivity
  let C_ext_3 : ℝ := C_c0 + C_c1 + C_c2 + 9 * C_tr ^ 2 / 4 + C_tr ^ 2 + C_R
  let A_mid : ℝ := 2 + M_H0 / 2
  let C_mid : ℝ := C_c0 + C_c1 * K_0 + C_c2 * K_0 ^ 2 + 9 * C_tr ^ 2 / 4 +
    C_tr ^ 2 * K_0 ^ 2 + C_R * K_0 ^ 3
  let c_3 : ℝ := min (c_p / 4)
    (min (c_ρ * c_p ^ 2 / (32 * M_ρ)) (Real.sqrt (c_ρ * c_p ^ 2 / (16 * C_ρ))))
  let c_5 : ℝ := min (c_p / 4) (c_ρ * c_p ^ 2 / (16 * (M_ρ + C_ρ / 2)))
  have hc_5 : 0 < c_5 := lt_min (by positivity) (by positivity)
  change A_mid + 1 ≤ A at hA_ext
  change M_H0 / 2 + C_ext_3 / (c_1 ^ 2 * K_0) ≤ C₁ at hC1_ext
  change M_H0 / 2 + C_mid / c_5 ^ 2 ≤ C₁ at hC1_mid
  change C_mid * d ≤ c_3 ^ 2 at hd_mid
  obtain ⟨hν_norm, hν2, he2, hνe, heν⟩ :=
    unit_normal_orth_props (rfl : ν = _) hgm₀_pos he_norm hgrad_e0
  have hv'_ν : ⟪v', ν⟫_ℝ = 0 := by
    simp only [v', x₁, s, inner_sub_left, real_inner_smul_left, hν2, heν, mul_one, mul_zero,
      real_inner_comm (z - m₀) ν, sub_self]
  have hv'_e : ⟪v', e⟫_ℝ = 0 := by
    simp only [v', x₁, s, inner_sub_left, real_inner_smul_left, hνe, he2, mul_one, mul_zero,
      sub_zero, real_inner_comm (z - m₀) e, sub_self]
  have hs_le : |s| ≤ ‖z - m₀‖ := by
    calc |s| ≤ ‖e‖ * ‖z - m₀‖ := abs_real_inner_le_norm _ _
      _ = ‖z - m₀‖ := by rw [he_norm, one_mul]
  have hgv' : |g' v'| ≤ (9 * C_tr ^ 2 / 4) * d ^ 3 + ‖v'‖ ^ 2 := by
    have h1 := (htr_bd v' hv'_ν hv'_e).1
    have hsq : 0 ≤ ((3 * C_tr / 2) * (d * Real.sqrt d) - ‖v'‖) ^ 2 := sq_nonneg _
    have hd3 : (d * Real.sqrt d) ^ 2 = d ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    nlinarith only [h1, hsq, hd3]
  have hshv' : |s * h' v'| ≤ C_tr ^ 2 * (d * s ^ 2) + ‖v'‖ ^ 2 := by
    have h1 := (htr_bd v' hv'_ν hv'_e).2.1
    rw [abs_mul]
    have h2 : |s| * |h' v'| ≤ 2 * (C_tr * Real.sqrt d * |s|) * ‖v'‖ := by
      calc |s| * |h' v'| ≤ |s| * (2 * C_tr * Real.sqrt d * ‖v'‖) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * (C_tr * Real.sqrt d * |s|) * ‖v'‖ := by ring
    have hsq : 0 ≤ (C_tr * Real.sqrt d * |s| - ‖v'‖) ^ 2 := sq_nonneg _
    have hds : (C_tr * Real.sqrt d * |s|) ^ 2 = C_tr ^ 2 * (d * s ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, sq_abs]; ring
    nlinarith only [h2, hsq, hds]
  have hqν_z : |q_ν * x₁ ^ 2| ≤ (M_H0 / 2) * (x₁ ^ 2 / d) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x₁)]
    have hx1_inv : x₁ ^ 2 ≤ x₁ ^ 2 / d := by
      rw [le_div_iff₀ hd_pos]
      have := mul_le_mul_of_nonneg_left hd_le1 (sq_nonneg x₁); linarith only [this]
    calc |q_ν| * x₁ ^ 2 ≤ (M_H0 / 2) * x₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hqν_bd (sq_nonneg _)
      _ ≤ (M_H0 / 2) * (x₁ ^ 2 / d) := mul_le_mul_of_nonneg_left hx1_inv (by positivity)
  have hHv' : |(1 / 2) * (fderiv ℝ (fderiv ℝ phit) m₀ -
      (fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀) v' v'| ≤
      (M_H0 / 2) * ‖v'‖ ^ 2 := by
    have h1 : |(fderiv ℝ (fderiv ℝ phit) m₀ -
        (fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀) v' v'| ≤
        M_H0 * ‖v'‖ ^ 2 := by
      calc _ = ‖(fderiv ℝ (fderiv ℝ phit) m₀ -
            (fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀) v' v'‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖(fderiv ℝ (fderiv ℝ phit) m₀ -
            (fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀) v'‖ * ‖v'‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ phit) m₀ -
            (fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖) • fderiv ℝ (fderiv ℝ ρ) m₀‖ * ‖v'‖) * ‖v'‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M_H0 * ‖v'‖) * ‖v'‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hH0_bd (norm_nonneg _)) (norm_nonneg _)
        _ = M_H0 * ‖v'‖ ^ 2 := by ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith only [h1]
  by_cases hext : K_0 * d ≤ ‖z - m₀‖
  · have hsep := hρ_sep m₀ hm₀_cl z hz_cl
    rw [hρ_fr z hz] at hsep
    have hgm₀_le : ‖∇ ρ m₀‖ ≤ M_ρ :=
      (hnbhd m₀ hm₀_cl m₀ (Metric.mem_closedBall_self hr_W.le)).2.1
    have hinner_m₀ : ⟪∇ ρ m₀, z - m₀⟫_ℝ = ‖∇ ρ m₀‖ * x₁ := by
      simp only [x₁, ν, real_inner_smul_left]; field_simp [hgm₀_pos.ne']
    have hK0_sq : 2 * C_ρ / c_ρ ≤ K_0 ^ 2 := by
      have h1 : Real.sqrt (2 * C_ρ / c_ρ) ≤ K_0 := by simp only [K_0]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hdom_d2 : (C_ρ / 2) * d ^ 2 ≤ (c_ρ / 4) * ‖z - m₀‖ ^ 2 := by
      have h1 : (K_0 * d) ^ 2 ≤ ‖z - m₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hext 2
      have h2 : (2 * C_ρ / c_ρ) * d ^ 2 ≤ K_0 ^ 2 * d ^ 2 :=
        mul_le_mul_of_nonneg_right hK0_sq (sq_nonneg d)
      have h12 : K_0 ^ 2 * d ^ 2 ≤ ‖z - m₀‖ ^ 2 := by
        linarith only [h1, show (K_0 * d) ^ 2 = K_0 ^ 2 * d ^ 2 by ring]
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h12) (by positivity : (0 : ℝ) ≤ c_ρ / 4)
      have heq : (c_ρ / 4) * ((2 * C_ρ / c_ρ) * d ^ 2) = (C_ρ / 2) * d ^ 2 := by
        field_simp [hc_ρ.ne']; ring
      linarith only [h3, heq]
    have hx1_lo : c_1 * ‖z - m₀‖ ^ 2 ≤ |x₁| := by
      have h1 : (c_ρ / 4) * ‖z - m₀‖ ^ 2 ≤ -(‖∇ ρ m₀‖ * x₁) := by
        linarith only [hsep, hρm₀_lo, hinner_m₀, hdom_d2]
      have h2 : -(‖∇ ρ m₀‖ * x₁) ≤ M_ρ * |x₁| := by
        have ha : -(‖∇ ρ m₀‖ * x₁) ≤ |‖∇ ρ m₀‖ * x₁| := neg_le_abs _
        rw [abs_mul, abs_of_pos hgm₀_pos] at ha
        exact ha.trans (mul_le_mul_of_nonneg_right hgm₀_le (abs_nonneg x₁))
      have h3 := h1.trans h2
      have heq : M_ρ * (c_1 * ‖z - m₀‖ ^ 2) = (c_ρ / 4) * ‖z - m₀‖ ^ 2 := by
        simp only [c_1]; field_simp [hM_ρ_pos.ne']
      exact le_of_mul_le_mul_left (heq.trans_le h3) hM_ρ_pos
    have hcub_x1 : ‖z - m₀‖ ^ 3 ≤ (1 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d) := by
      have hsq : c_1 ^ 2 * ‖z - m₀‖ ^ 4 ≤ x₁ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hx1_lo 2
        rw [sq_abs] at h1
        linarith only [h1, show (c_1 * ‖z - m₀‖ ^ 2) ^ 2 = c_1 ^ 2 * ‖z - m₀‖ ^ 4 by ring]
      have h4 : (K_0 * d) * ‖z - m₀‖ ^ 3 ≤ ‖z - m₀‖ ^ 4 := by
        have := mul_le_mul_of_nonneg_right hext (pow_nonneg (norm_nonneg (z - m₀)) 3)
        linarith only [this, show ‖z - m₀‖ * ‖z - m₀‖ ^ 3 = ‖z - m₀‖ ^ 4 by ring]
      have h5 : (c_1 ^ 2 * K_0) * d * ‖z - m₀‖ ^ 3 ≤ x₁ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left h4 (sq_nonneg c_1)
        linarith only [h, hsq]
      have hden : 0 < (c_1 ^ 2 * K_0) * d := by positivity
      have heq : ((c_1 ^ 2 * K_0) * d) * ((1 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d)) = x₁ ^ 2 := by
        field_simp [hc_1.ne', hK_0_pos.ne', hd_pos.ne']
      exact le_of_mul_le_mul_left (h5.trans_eq heq.symm) hden
    have hd_le_z : d ≤ ‖z - m₀‖ := by nlinarith only [hext, hK_0_ge2, hd_pos]
    have hd3_le : d ^ 3 ≤ ‖z - m₀‖ ^ 3 := pow_le_pow_left₀ hd_pos.le hd_le_z 3
    have h1 : |c1 * s| ≤ C_c1 * ‖z - m₀‖ ^ 3 := by
      rw [abs_mul]
      have h2 := mul_le_mul hc1_bd hs_le (abs_nonneg _) (by positivity)
      have h3 : d ^ 2 * ‖z - m₀‖ ≤ ‖z - m₀‖ ^ 3 := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_pos.le hd_le_z 2)
          (norm_nonneg (z - m₀))
        linarith only [this, show ‖z - m₀‖ ^ 2 * ‖z - m₀‖ = ‖z - m₀‖ ^ 3 by ring]
      have h4 := mul_le_mul_of_nonneg_left h3 hC_c1
      linarith only [h2, h4]
    have h2 : |c2 * s ^ 2| ≤ C_c2 * ‖z - m₀‖ ^ 3 := by
      rw [abs_mul, abs_pow]
      have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs_le 2
      have ha := mul_le_mul hc2_bd hs2 (sq_nonneg _) (by positivity)
      have hb : d * ‖z - m₀‖ ^ 2 ≤ ‖z - m₀‖ ^ 3 := by
        have := mul_le_mul_of_nonneg_right hd_le_z (sq_nonneg ‖z - m₀‖)
        linarith only [this, show ‖z - m₀‖ * ‖z - m₀‖ ^ 2 = ‖z - m₀‖ ^ 3 by ring]
      have hc := mul_le_mul_of_nonneg_left hb hC_c2
      linarith only [ha, hc]
    have h3 : d * s ^ 2 ≤ ‖z - m₀‖ ^ 3 := by
      have hs2 : s ^ 2 ≤ ‖z - m₀‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_le 2
      calc d * s ^ 2 ≤ ‖z - m₀‖ * ‖z - m₀‖ ^ 2 :=
            mul_le_mul hd_le_z hs2 (sq_nonneg _) (norm_nonneg _)
        _ = ‖z - m₀‖ ^ 3 := by ring
    have h0_le : C_c0 * d ^ 3 ≤ C_c0 * ‖z - m₀‖ ^ 3 := mul_le_mul_of_nonneg_left hd3_le hC_c0
    have htr_le : (9 * C_tr ^ 2 / 4) * d ^ 3 ≤ (9 * C_tr ^ 2 / 4) * ‖z - m₀‖ ^ 3 :=
      mul_le_mul_of_nonneg_left hd3_le (by positivity)
    have hs_tr : C_tr ^ 2 * (d * s ^ 2) ≤ C_tr ^ 2 * ‖z - m₀‖ ^ 3 :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have hCext : C_ext_3 * ‖z - m₀‖ ^ 3 ≤ (C_ext_3 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d) := by
      have := mul_le_mul_of_nonneg_left hcub_x1 (by positivity : (0 : ℝ) ≤ C_ext_3)
      linarith only [this, show C_ext_3 * ((1 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d)) =
        (C_ext_3 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d) by ring]
    have hA_le : A_mid * ‖v'‖ ^ 2 ≤ A * ‖v'‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hA_ext]) (sq_nonneg _)
    have hC1_le : (M_H0 / 2 + C_ext_3 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d) ≤ (C₁ / d) * x₁ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hC1_ext (by positivity : (0 : ℝ) ≤ x₁ ^ 2 / d)
      linarith only [h, show C₁ * (x₁ ^ 2 / d) = (C₁ / d) * x₁ ^ 2 by ring]
    have hsum_ext : C_c0 * ‖z - m₀‖ ^ 3 + C_c1 * ‖z - m₀‖ ^ 3 + C_c2 * ‖z - m₀‖ ^ 3 +
        (9 * C_tr ^ 2 / 4) * ‖z - m₀‖ ^ 3 + C_tr ^ 2 * ‖z - m₀‖ ^ 3 + C_R * ‖z - m₀‖ ^ 3 =
        C_ext_3 * ‖z - m₀‖ ^ 3 := by simp only [C_ext_3]; ring
    have hAmid_eq : ‖v'‖ ^ 2 + ‖v'‖ ^ 2 + (M_H0 / 2) * ‖v'‖ ^ 2 = A_mid * ‖v'‖ ^ 2 := by
      simp only [A_mid]; ring
    have hC1ext_eq : (M_H0 / 2) * (x₁ ^ 2 / d) +
        (C_ext_3 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d) =
        (M_H0 / 2 + C_ext_3 / (c_1 ^ 2 * K_0)) * (x₁ ^ 2 / d) := by ring
    linarith only [htay_z, (abs_le.mp hc0_bd).2, h0_le, (abs_le.mp h1).2, (abs_le.mp h2).2,
      (abs_le.mp hgv').2, htr_le, (abs_le.mp hshv').2, hs_tr, (abs_le.mp hqν_z).2,
      (abs_le.mp hHv').2, hsum_ext, hCext, hAmid_eq, hC1ext_eq, hA_le, hC1_le, hM_nn]
  · push Not at hext
    have hs_K0 : |s| ≤ K_0 * d := hs_le.trans hext.le
    have h1 : |c1 * s| ≤ (C_c1 * K_0) * d ^ 3 := by
      rw [abs_mul]
      calc |c1| * |s| ≤ (C_c1 * d ^ 2) * (K_0 * d) :=
            mul_le_mul hc1_bd hs_K0 (abs_nonneg _) (by positivity)
        _ = (C_c1 * K_0) * d ^ 3 := by ring
    have h2 : |c2 * s ^ 2| ≤ (C_c2 * K_0 ^ 2) * d ^ 3 := by
      rw [abs_mul, abs_pow]
      calc |c2| * |s| ^ 2 ≤ (C_c2 * d) * (K_0 * d) ^ 2 :=
            mul_le_mul hc2_bd (pow_le_pow_left₀ (abs_nonneg _) hs_K0 2) (sq_nonneg _)
              (by positivity)
        _ = (C_c2 * K_0 ^ 2) * d ^ 3 := by ring
    have h3 : C_tr ^ 2 * (d * s ^ 2) ≤ (C_tr ^ 2 * K_0 ^ 2) * d ^ 3 := by
      have hs2 : s ^ 2 ≤ (K_0 * d) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs_K0 2
      calc C_tr ^ 2 * (d * s ^ 2) ≤ C_tr ^ 2 * (d * (K_0 * d) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 hd_pos.le) (sq_nonneg _)
        _ = (C_tr ^ 2 * K_0 ^ 2) * d ^ 3 := by ring
    have h4 : C_R * ‖z - m₀‖ ^ 3 ≤ (C_R * K_0 ^ 3) * d ^ 3 := by
      have := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hext.le 3) hC_R.le
      linarith only [this, show C_R * (K_0 * d) ^ 3 = (C_R * K_0 ^ 3) * d ^ 3 by ring]
    have hmid_bd : ut z ≤ C_mid * d ^ 3 + A_mid * ‖v'‖ ^ 2 + (M_H0 / 2) * (x₁ ^ 2 / d) := by
      have hCmid_eq : C_c0 * d ^ 3 + (C_c1 * K_0) * d ^ 3 + (C_c2 * K_0 ^ 2) * d ^ 3 +
          (9 * C_tr ^ 2 / 4) * d ^ 3 + (C_tr ^ 2 * K_0 ^ 2) * d ^ 3 +
          (C_R * K_0 ^ 3) * d ^ 3 = C_mid * d ^ 3 := by simp only [C_mid]; ring
      have hAmid_eq : ‖v'‖ ^ 2 + ‖v'‖ ^ 2 + (M_H0 / 2) * ‖v'‖ ^ 2 = A_mid * ‖v'‖ ^ 2 := by
        simp only [A_mid]; ring
      linarith only [htay_z, (abs_le.mp hc0_bd).2, (abs_le.mp h1).2, (abs_le.mp h2).2,
        (abs_le.mp hgv').2, (abs_le.mp hshv').2, h3, (abs_le.mp hqν_z).2,
        (abs_le.mp hHv').2, h4, hCmid_eq, hAmid_eq]
    by_cases hv'_big : c_3 * d ≤ ‖v'‖
    · have hsq : c_3 ^ 2 * d ^ 2 ≤ ‖v'‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hv'_big 2
        linarith only [this, show (c_3 * d) ^ 2 = c_3 ^ 2 * d ^ 2 by ring]
      have habs : C_mid * d ^ 3 ≤ ‖v'‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hd_mid (sq_nonneg d)
        linarith only [h, hsq, show C_mid * d * d ^ 2 = C_mid * d ^ 3 by ring]
      have hC1_le : M_H0 / 2 ≤ C₁ := by
        have h0 : 0 ≤ C_mid / c_5 ^ 2 := by positivity
        linarith only [hC1_mid, h0]
      have hC1_term : (M_H0 / 2) * (x₁ ^ 2 / d) ≤ (C₁ / d) * x₁ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hC1_le (by positivity : (0 : ℝ) ≤ x₁ ^ 2 / d)
        linarith only [this, show C₁ * (x₁ ^ 2 / d) = (C₁ / d) * x₁ ^ 2 by ring]
      have hA_term : (A_mid + 1) * ‖v'‖ ^ 2 ≤ A * ‖v'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hA_ext (sq_nonneg _)
      linarith only [hmid_bd, habs, hA_term, hC1_term, hM_nn]
    · push Not at hv'_big
      have hx1_lo := chord_small_mid_x1_lower hΩ hWo hclW hρ2 hc_ρ hC_ρ hg_min hr_W hM_ρ
        hc_s hc_p hc_p_le hρ_fr hρ_up hρ_sep hnbhd hp hq hm₀ hd_pos hd_le1 hd_rW2
        he_norm hp_diff hq_diff hgrad_e0 hgm₀_lo hpn_lo hpn_hi hqn_lo hqn_hi hgrad_p hgrad_q
        hchord hz hzp hzq hv'_big
      have hx1_sq : c_5 ^ 2 * d ^ 4 ≤ x₁ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hx1_lo 2
        rw [sq_abs] at h
        linarith only [h, show (c_5 * d ^ 2) ^ 2 = c_5 ^ 2 * d ^ 4 by ring]
      have habs : C_mid * d ^ 3 ≤ (C_mid / c_5 ^ 2) * (x₁ ^ 2 / d) := by
        have h1 := mul_le_mul_of_nonneg_left hx1_sq (by positivity : (0 : ℝ) ≤ C_mid / c_5 ^ 2)
        have hl : (C_mid / c_5 ^ 2) * (c_5 ^ 2 * d ^ 4) = C_mid * d ^ 4 := by
          field_simp [hc_5.ne']
        have h2 : C_mid * d ^ 4 ≤ (C_mid / c_5 ^ 2) * x₁ ^ 2 := by linarith only [h1, hl]
        have h3 := div_le_div_of_nonneg_right h2 hd_pos.le
        have hl2 : C_mid * d ^ 4 / d = C_mid * d ^ 3 := by field_simp [hd_pos.ne']
        have hr2 : (C_mid / c_5 ^ 2) * x₁ ^ 2 / d = (C_mid / c_5 ^ 2) * (x₁ ^ 2 / d) := by ring
        linarith only [h3, hl2, hr2]
      have hA_le : A_mid * ‖v'‖ ^ 2 ≤ A * ‖v'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hA_ext]) (sq_nonneg _)
      have hC1_le : (M_H0 / 2 + C_mid / c_5 ^ 2) * (x₁ ^ 2 / d) ≤ (C₁ / d) * x₁ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hC1_mid (by positivity : (0 : ℝ) ≤ x₁ ^ 2 / d)
        linarith only [this, show C₁ * (x₁ ^ 2 / d) = (C₁ / d) * x₁ ^ 2 by ring]
      linarith only [hmid_bd, habs, hA_le, hC1_le, hM_nn]

/-- Existential wrapper around `chord_small_taylor_coeffs` hiding nested constant formulas. -/
private lemma chord_small_taylor_exists {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {C_ρ g_min r_W M_ρ D_Ω c_s M_all : ℝ}
    (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ)
    (hD_Ω : 1 ≤ D_Ω) (hc_s : 0 < c_s) (hM_all : 1 ≤ M_all)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hcbW : ∀ z ∈ closure Ω, closedBall z r_W ⊆ W)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖) :
    ∃ (M_H0 C_R C_c2 C_c1 C_c0 C_tr : ℝ),
      0 < M_H0 ∧ 0 < C_R ∧ 0 ≤ C_c2 ∧ 0 ≤ C_c1 ∧ 0 ≤ C_c0 ∧ 0 ≤ C_tr ∧
      ∀ {ut phit : EuclideanSpace ℝ (Fin n) → ℝ}
        {p q m₀ e : EuclideanSpace ℝ (Fin n)} {p_n q_n d : ℝ},
        (∀ x ∈ closure Ω, 0 ≤ ut x) →
        ContinuousOn phit (closure Ω) → ContDiffOn ℝ 3 phit Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all) →
        Set.EqOn ut phit (frontier Ω) →
        p ∈ frontier Ω → q ∈ frontier Ω → m₀ ∈ Ω →
        0 < d → ‖e‖ = 1 → p - m₀ = p_n • e → q - m₀ = q_n • e → q_n - p_n = d →
        ⟪∇ ρ m₀, e⟫_ℝ = 0 → -(C_ρ / 2) * d ^ 2 ≤ ρ m₀ → ρ m₀ ≤ 0 →
        c_s * d ≤ -p_n → -p_n ≤ d → c_s * d ≤ q_n → q_n ≤ d →
        g_min / 2 ≤ ‖∇ ρ m₀‖ → ut p ≤ d ^ 3 → ut q ≤ d ^ 3 →
        d ≤ 1 → d ≤ r_W / 8 → d ≤ g_min / (16 * M_ρ) →
        (4 / g_min) * (C_ρ / 2 + 4 * M_ρ) * d ≤ 1 →
        (C_ρ / 2 + 4 * M_ρ) * d ^ 2 < (g_min / 4) * min (r_W / 4) (g_min / (8 * M_ρ)) →
        let ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
        let lam0 := fderiv ℝ phit m₀ ν / ‖∇ ρ m₀‖
        let H_0 := fderiv ℝ (fderiv ℝ phit) m₀ - lam0 • fderiv ℝ (fderiv ℝ ρ) m₀
        ∃ (c0 c1 c2 q_ν : ℝ) (g' h' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          ‖H_0‖ ≤ M_H0 ∧ (∀ u w, H_0 u w = H_0 w u) ∧
          |c0| ≤ C_c0 * d ^ 3 ∧ |c1| ≤ C_c1 * d ^ 2 ∧ |c2| ≤ C_c2 * d ∧ |q_ν| ≤ M_H0 / 2 ∧
          |H_0 e e| ≤ 2 * C_c2 * d ∧
          (∀ w, ⟪w, ν⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
            |g' w| ≤ 3 * C_tr * d * Real.sqrt d * ‖w‖ ∧
            |h' w| ≤ 2 * C_tr * Real.sqrt d * ‖w‖ ∧ h' w = H_0 e w) ∧
          (∀ z ∈ frontier Ω,
            let x₁ := ⟪ν, z - m₀⟫_ℝ
            let s := ⟪e, z - m₀⟫_ℝ
            let v' := (z - m₀) - x₁ • ν - s • e
            ut z ≤ c0 + c1 * s + c2 * s ^ 2 + g' v' + s * h' v' + q_ν * x₁ ^ 2 +
              (1 / 2) * H_0 v' v' + C_R * ‖z - m₀‖ ^ 3) := by
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM_ρ
  have hM_all_pos : 0 < M_all := lt_of_lt_of_le zero_lt_one hM_all
  have hD_pos : 0 < D_Ω := lt_of_lt_of_le zero_lt_one hD_Ω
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
  have hC_c2 : 0 ≤ C_c2 := le_trans (by positivity) (le_max_left _ _)
  refine ⟨M_H0, C_R, C_c2, C_c1, C_c0, C_tr, by positivity, by positivity, hC_c2,
    by positivity, by positivity, by positivity,
    fun hut_nn hphit_c hphit_cd hphit_bd hut_eq hp hq hm₀ hd_pos he_norm hp_diff hq_diff
      hq_sub_p hgrad_e0 hρm₀_lo hρm₀_le0 hpn_lo hpn_hi hqn_lo hqn_hi hgm₀_lo hMp hMq
      hd_le1 hd_rW hd_g hd_Ct hd_probe ↦
      chord_small_taylor_coeffs hΩ hWo hclW hρ3 hC_ρ hg_min hr_W hM_ρ hD_Ω hc_s hdiam hmem
        hρ_fr hcbW hnbhd hM_all hut_nn hphit_c hphit_cd hphit_bd hut_eq hp hq hm₀ hd_pos he_norm
        hp_diff hq_diff hq_sub_p hgrad_e0 hρm₀_lo hρm₀_le0 hpn_lo hpn_hi hqn_lo hqn_hi hgm₀_lo
        hMp hMq hd_le1 hd_rW hd_g hd_Ct hd_probe⟩

/-- Existential wrapper around `PaperLib.Analysis.PDE.MongeAmpere.chord_small_near_endpoint`
hiding nested constant formulas. -/
private lemma chord_small_near_exists {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {c_ρ g_min g_max r_W M_ρ c_s C_c2 C_tr M_all : ℝ}
    (hc_ρ : 0 < c_ρ) (hg_min : 0 < g_min) (hg_max : 0 < g_max) (hr_W : 0 < r_W)
    (hM_ρ : 1 ≤ M_ρ) (hc_s : 0 < c_s) (hC_c2 : 0 ≤ C_c2) (hC_tr : 0 ≤ C_tr) (hM_all : 1 ≤ M_all)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hgrad_bd : ∀ z ∈ frontier Ω, g_min ≤ ‖∇ ρ z‖ ∧ ‖∇ ρ z‖ ≤ g_max)
    (hcbW : ∀ z ∈ closure Ω, closedBall z r_W ⊆ W)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖) :
    ∃ (A_near C₁_near : ℝ),
      ∀ {ut phit : EuclideanSpace ℝ (Fin n) → ℝ}
        {m₀ r₀ e z : EuclideanSpace ℝ (Fin n)} {s₀ d M : ℝ},
        (∀ x ∈ closure Ω, 0 ≤ ut x) →
        ContinuousOn phit (closure Ω) → ContDiffOn ℝ 3 phit Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all) →
        Set.EqOn ut phit (frontier Ω) →
        m₀ ∈ Ω → r₀ ∈ frontier Ω → 0 < d → d ≤ 1 →
        ‖e‖ = 1 → r₀ - m₀ = s₀ • e → |s₀| ≤ d →
        ⟪∇ ρ m₀, e⟫_ℝ = 0 → g_min / 2 ≤ ‖∇ ρ m₀‖ →
        (c_ρ * c_s / 2) * d ≤ |⟪∇ ρ r₀, e⟫_ℝ| →
        d ≤ r_W / 2 → d ≤ g_min / (2 * M_ρ) →
        0 ≤ M → ut r₀ ≤ M →
        M ≤ (min (r_W / 4) (g_min / (4 * M_ρ))) ^ 2 * d ^ 3 →
        |(fderiv ℝ (fderiv ℝ phit) m₀ -
          (fderiv ℝ phit m₀ (‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀) / ‖∇ ρ m₀‖) •
            fderiv ℝ (fderiv ℝ ρ) m₀) e e| ≤ 2 * C_c2 * d →
        (∀ w, ⟪w, ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀⟫_ℝ = 0 → ⟪w, e⟫_ℝ = 0 →
          |(fderiv ℝ (fderiv ℝ phit) m₀ -
            (fderiv ℝ phit m₀ (‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀) / ‖∇ ρ m₀‖) •
              fderiv ℝ (fderiv ℝ ρ) m₀) e w| ≤ 2 * C_tr * Real.sqrt d * ‖w‖) →
        z ∈ frontier Ω →
        ‖z - r₀‖ ≤ min ((c_ρ * c_s / 2) / (2 * M_ρ)) (min (1 / 2) (r_W / 2)) * d →
        let ν := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
        let x₁ := ⟪ν, z - m₀⟫_ℝ
        let s := ⟪e, z - m₀⟫_ℝ
        let v' := (z - m₀) - x₁ • ν - s • e
        ut z ≤ 4 * M + A_near * ‖v'‖ ^ 2 + (C₁_near / d) * x₁ ^ 2 := by
  let D : PaperLib.Analysis.PDE.MongeAmpere.UniformDefiningFunction Ω :=
    { nbhd := W
      rho := ρ
      gradMin := g_min
      gradMax := g_max
      nbhdRadius := r_W
      derivBound := M_ρ
      isOpen_nbhd := hWo
      closure_subset_nbhd := hclW
      contDiffOn_rho := hρ3
      gradMin_pos := hg_min
      nbhdRadius_pos := hr_W
      one_le_derivBound := hM_ρ
      mem_iff_rho_neg := hmem
      rho_eq_zero_on_frontier := hρ_fr
      norm_grad_bounds_on_frontier := hgrad_bd
      closedBall_subset_nbhd := hcbW
      nbhd_bounds := hnbhd }
  let γ := c_ρ * c_s / 2
  have hγ : 0 < γ := by positivity
  let κ_ee := 2 * C_c2
  let κ_ew := 2 * C_tr
  have hκ_ee : 0 ≤ κ_ee := by positivity
  have hκ_ew : 0 ≤ κ_ew := by positivity
  let A_near := PaperLib.Analysis.PDE.MongeAmpere.nearEndpointTangentCoeff D M_all γ κ_ee κ_ew
  let C₁_near := PaperLib.Analysis.PDE.MongeAmpere.nearEndpointNormalCoeff D M_all γ κ_ee κ_ew
  refine ⟨A_near, C₁_near, ?_⟩
  intro ut phit m₀ r₀ e z s₀ d M hut_nn hphit_c hphit_cd hphit_bd hut_eq hm₀ hr₀
    hd_pos hd_le1 he_norm hr₀_diff hs₀_abs hgrad_e0 hgm₀_lo hgr₀_e hd_rW hd_g hM_nn hut_r₀
    hM_le hH0_ee hH0_ew hz hz_near
  let B : PaperLib.Analysis.PDE.MongeAmpere.BoundaryComparison Ω :=
    { val := ut
      boundaryFun := phit
      derivBound := M_all
      one_le_derivBound := hM_all
      nonneg_on_closure := hut_nn
      continuousOn_boundaryFun := hphit_c
      contDiffOn_boundaryFun := hphit_cd
      iteratedFDeriv_le := hphit_bd
      eqOn_frontier := hut_eq }
  have _ := hg_max
  exact PaperLib.Analysis.PDE.MongeAmpere.chord_small_near_endpoint hΩ D B hm₀ hr₀
    ⟨hd_pos, le_min hd_le1 (le_min hd_rW hd_g)⟩ he_norm hr₀_diff hs₀_abs hgrad_e0 hgm₀_lo
    hγ hgr₀_e ⟨hM_nn, hM_le⟩ hut_r₀ hκ_ee hκ_ew hH0_ee hH0_ew hz hz_near

/-- Uniform two-point boundary separation lower bound for small chord lengths `0 < ‖p - q‖ ≤ d₀`. -/
theorem twoPoint_chord_separation_small {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ3 : ContDiffOn ℝ 3 ρ W)
    {c_ρ C_ρ g_min g_max r_W M_ρ D_Ω : ℝ}
    (hc_ρ : 0 < c_ρ) (hC_ρ : 0 < C_ρ) (hg_min : 0 < g_min) (hg_max : 0 < g_max)
    (hr_W : 0 < r_W) (hM_ρ : 1 ≤ M_ρ) (hD_Ω : 1 ≤ D_Ω)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω)
    (hmem : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0)
    (hρ_low : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ)
    (hρ_sep : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
      ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x)
    (hgrad_bd : ∀ z ∈ frontier Ω, g_min ≤ ‖∇ ρ z‖ ∧ ‖∇ ρ z‖ ≤ g_max)
    (hcbW : ∀ z ∈ closure Ω, closedBall z r_W ⊆ W)
    (hnbhd : ∀ z ∈ closure Ω, ∀ x ∈ closedBall z r_W,
      (∀ m ≤ 3, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      ‖∇ ρ x‖ ≤ M_ρ ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ M_ρ ∧
      ‖∇ ρ x - ∇ ρ z‖ ≤ M_ρ * ‖x - z‖)
    {lam M_all : ℝ} (hlam : 0 < lam) (hM_all : 1 ≤ M_all) :
    ∃ (d₀ c_S : ℝ), 0 < d₀ ∧ 0 < c_S ∧
      ∀ {ut phit : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn ut (closure Ω) → ContDiffOn ℝ 2 ut Ω → ConvexOn ℝ Ω ut →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet ut x) →
        (∀ x ∈ closure Ω, 0 ≤ ut x) →
        ContinuousOn phit (closure Ω) → ContDiffOn ℝ 3 phit Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all) →
        Set.EqOn ut phit (frontier Ω) →
        ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, 0 < ‖p - q‖ → ‖p - q‖ ≤ d₀ →
          c_S * ‖p - q‖ ^ 3 ≤ max (ut p) (ut q) := by
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one hM_ρ
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  let c_s : ℝ := Real.sqrt (c_ρ / (4 * C_ρ))
  have hc_s : 0 < c_s := Real.sqrt_pos.mpr (by positivity)
  let C_t : ℝ := (4 / g_min) * (C_ρ / 2 + 4 * M_ρ)
  have hC_t : 0 < C_t := by positivity
  let t_probe : ℝ := min (r_W / 4) (g_min / (8 * M_ρ))
  have ht_probe : 0 < t_probe := lt_min (by positivity) (by positivity)
  let t_gl : ℝ := min (r_W / 4) (g_min / (4 * M_ρ))
  have ht_gl : 0 < t_gl := lt_min (by positivity) (by positivity)
  let c_p : ℝ := min ((c_ρ * c_s / 2) / (2 * M_ρ)) (min (1 / 2) (r_W / 2))
  have hc_p : 0 < c_p := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hc_p_le : c_p ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨M_H0, C_R, C_c2, C_c1, C_c0, C_tr, hM_H0, hC_R, hC_c2, hC_c1, hC_c0, hC_tr, htay_ex⟩ :=
    chord_small_taylor_exists hΩ hWo hclW hρ3 hC_ρ hg_min hr_W hM_ρ hD_Ω hc_s hM_all
      hdiam hmem hρ_fr hcbW hnbhd
  obtain ⟨A_near, C₁_near, hnear_ex⟩ :=
    chord_small_near_exists hΩ hWo hclW hρ3 hc_ρ hg_min hg_max hr_W hM_ρ hc_s hC_c2 hC_tr hM_all
      hmem hρ_fr hgrad_bd hcbW hnbhd
  let K_0 : ℝ := Real.sqrt (2 * C_ρ / c_ρ) + 2
  have hK_0_ge2 : 2 ≤ K_0 := by
    simp only [K_0]; linarith only [Real.sqrt_nonneg (2 * C_ρ / c_ρ)]
  have hK_0_pos : 0 < K_0 := by linarith only [hK_0_ge2]
  let c_1 : ℝ := c_ρ / (4 * M_ρ)
  have hc_1 : 0 < c_1 := by positivity
  let C_ext_3 : ℝ := C_c0 + C_c1 + C_c2 + 9 * C_tr ^ 2 / 4 + C_tr ^ 2 + C_R
  let A_ext : ℝ := 2 + M_H0 / 2
  let C₁_ext : ℝ := M_H0 / 2 + C_ext_3 / (c_1 ^ 2 * K_0)
  let A_mid : ℝ := 2 + M_H0 / 2
  let C_mid : ℝ := C_c0 + C_c1 * K_0 + C_c2 * K_0 ^ 2 + 9 * C_tr ^ 2 / 4 +
    C_tr ^ 2 * K_0 ^ 2 + C_R * K_0 ^ 3
  have hC_mid_nn : 0 ≤ C_mid := by positivity
  let c_3 : ℝ := min (c_p / 4)
    (min (c_ρ * c_p ^ 2 / (32 * M_ρ)) (Real.sqrt (c_ρ * c_p ^ 2 / (16 * C_ρ))))
  have hc_3 : 0 < c_3 :=
    lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  let c_5 : ℝ := min (c_p / 4) (c_ρ * c_p ^ 2 / (16 * (M_ρ + C_ρ / 2)))
  have hc_5 : 0 < c_5 := lt_min (by positivity) (by positivity)
  let A : ℝ := max A_near (max A_ext (A_mid + 1))
  have hA_pos : 0 < A :=
    lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  let C₁ : ℝ := max C₁_near (max C₁_ext (M_H0 / 2 + C_mid / c_5 ^ 2))
  have hC₁_pos : 0 < C₁ :=
    lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  let D_bar : ℝ := C_ρ * (C_ρ + 2 * C₁) * (C_ρ + 2 * A) ^ (n - 2) + 1
  have hD_bar : 0 < D_bar := by positivity
  let c_ε : ℝ := min 1 (lam / D_bar)
  have hc_ε_pos : 0 < c_ε := lt_min zero_lt_one (by positivity)
  have hc_ε_le1 : c_ε ≤ 1 := min_le_left _ _
  let d₀ : ℝ := min 1 (min (r_W / 8) (min (g_min / (16 * M_ρ)) (min (1 / C_t)
    (min ((g_min / 4) * t_probe / (2 * (C_ρ / 2 + 4 * M_ρ))) (c_3 ^ 2 / (C_mid + 1))))))
  have hd₀_pos : 0 < d₀ :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  let c_S : ℝ := min 1 (min (t_gl ^ 2) (c_ε * c_ρ / 64))
  have hc_S_pos : 0 < c_S := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨d₀, c_S, hd₀_pos, hc_S_pos,
    fun {ut phit} hut_c hut_cd hut_conv hut_det hut_nn hphit_c hphit_cd hphit_bd hut_eq
      p hp q hq hd_pos hd_le_d₀ ↦ ?_⟩
  let M : ℝ := max (ut p) (ut q)
  have hM_nn : 0 ≤ M := (hut_nn p (frontier_subset_closure hp)).trans (le_max_left _ _)
  by_contra hM_lt
  push Not at hM_lt
  let d : ℝ := ‖p - q‖
  have hpq : p ≠ q := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
  let e : EuclideanSpace ℝ (Fin n) := d⁻¹ • (q - p)
  -- Extract smallness bounds on `d` from `d ≤ d₀`.
  have hd_le1 : d ≤ 1 := hd_le_d₀.trans (min_le_left _ _)
  have hd_rW8 : d ≤ r_W / 8 :=
    hd_le_d₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_rW2 : d ≤ r_W / 2 := by linarith only [hd_rW8, hr_W]
  have hd_g16 : d ≤ g_min / (16 * M_ρ) :=
    hd_le_d₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_g2 : d ≤ g_min / (2 * M_ρ) := by
    have : g_min / (16 * M_ρ) ≤ g_min / (2 * M_ρ) := by
      have h1 : 0 < g_min / M_ρ := by positivity
      nlinarith only [h1, show g_min / (16 * M_ρ) = (g_min / M_ρ) / 16 by ring,
        show g_min / (2 * M_ρ) = (g_min / M_ρ) / 2 by ring]
    exact hd_g16.trans this
  have hd_Ct : C_t * d ≤ 1 := by
    have h1 : d ≤ 1 / C_t := hd_le_d₀.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 := mul_le_mul_of_nonneg_left h1 hC_t.le
    rwa [mul_one_div_cancel hC_t.ne'] at h2
  have hd_probe : (C_ρ / 2 + 4 * M_ρ) * d ^ 2 < (g_min / 4) * t_probe := by
    have h1 : d ≤ (g_min / 4) * t_probe / (2 * (C_ρ / 2 + 4 * M_ρ)) := hd_le_d₀.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hd2 : d ^ 2 ≤ d := by nlinarith only [hd_pos, hd_le1]
    have h2 : (C_ρ / 2 + 4 * M_ρ) * d ^ 2 ≤ (g_min / 4) * t_probe / 2 := by
      have h3 := mul_le_mul_of_nonneg_left (hd2.trans h1)
        (by positivity : (0 : ℝ) ≤ C_ρ / 2 + 4 * M_ρ)
      have heq : (C_ρ / 2 + 4 * M_ρ) * ((g_min / 4) * t_probe / (2 * (C_ρ / 2 + 4 * M_ρ))) =
          (g_min / 4) * t_probe / 2 := by
        have hne : (C_ρ / 2 + 4 * M_ρ) ≠ 0 := by positivity
        field_simp [hne]
      linarith only [h3, heq]
    have hpos : 0 < (g_min / 4) * t_probe := by positivity
    linarith only [h2, hpos]
  have hd_mid : C_mid * d ≤ c_3 ^ 2 := by
    have h1 : d ≤ c_3 ^ 2 / (C_mid + 1) := hd_le_d₀.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C_mid + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    nlinarith only [h2, hd_pos]
  have hM_le_d3 : M ≤ d ^ 3 := by
    have hcS_le1 : c_S ≤ 1 := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hcS_le1 (pow_nonneg hd_pos.le 3)
    rw [one_mul] at h1
    exact hM_lt.le.trans h1
  have hM_le_gl : M ≤ t_gl ^ 2 * d ^ 3 :=
    hM_lt.le.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (pow_nonneg hd_pos.le 3))
  -- Chord minimizer geometry.
  obtain ⟨m₀, p_n, q_n, hm₀_Ω, he_norm, hp_diff, hq_diff, hq_sub_p, hgrad_e0,
    hρm₀_lo, hρm₀_le, hpn_lo, hpn_hi, hqn_lo, hqn_hi, hgrad_p, hgrad_q, hchord⟩ :=
    chord_minimizer_geometry hΩ hWo hclW hρ2 hc_ρ hC_ρ hmem hρ_fr hρ_up hρ_sep hp hq hpq
  change ‖e‖ = 1 at he_norm
  change p - m₀ = p_n • e at hp_diff
  change q - m₀ = q_n • e at hq_diff
  change ⟪∇ ρ m₀, e⟫_ℝ = 0 at hgrad_e0
  change -(C_ρ / 2) * d ^ 2 ≤ ρ m₀ at hρm₀_lo
  change ρ m₀ ≤ -(c_ρ / 8) * d ^ 2 at hρm₀_le
  change c_s * d ≤ -p_n at hpn_lo
  change c_s * d ≤ q_n at hqn_lo
  change ⟪∇ ρ p, e⟫_ℝ ≤ -(c_ρ * c_s / 2) * d at hgrad_p
  change (c_ρ * c_s / 2) * d ≤ ⟪∇ ρ q, e⟫_ℝ at hgrad_q
  have hm₀_cl : m₀ ∈ closure Ω := subset_closure hm₀_Ω
  have hρm₀_le0 : ρ m₀ ≤ 0 := hρm₀_le.trans (by nlinarith only [hc_ρ, sq_nonneg d])
  -- Lower bound `g_min / 2 ≤ ‖∇ ρ m₀‖` from `‖m₀ - p‖ ≤ d`.
  have hgm₀_lo : g_min / 2 ≤ ‖∇ ρ m₀‖ := by
    have hpm₀ : ‖m₀ - p‖ ≤ d := by
      rw [norm_sub_rev m₀ p, hp_diff, norm_smul p_n e, he_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (by nlinarith only [hpn_lo, hd_pos, hc_s])]
      exact hpn_hi
    have hm₀_cb : m₀ ∈ closedBall p r_W := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hpm₀, hd_rW2, hr_W]
    have hlip := (hnbhd p (frontier_subset_closure hp) m₀ hm₀_cb).2.2.2
    have hdiff : ‖∇ ρ m₀ - ∇ ρ p‖ ≤ g_min / 2 := by
      have h1 : M_ρ * d ≤ g_min / 16 := by
        have h := mul_le_mul_of_nonneg_left hd_g16 hM_ρ_pos.le
        have heq : M_ρ * (g_min / (16 * M_ρ)) = g_min / 16 := by field_simp [hM_ρ_pos.ne']
        linarith only [h, heq]
      have h2 := hlip.trans (mul_le_mul_of_nonneg_left hpm₀ hM_ρ_pos.le)
      linarith only [h2, h1, hg_min]
    have htri := (abs_le.mp (abs_norm_sub_norm_le (∇ ρ p) (∇ ρ m₀))).2
    rw [norm_sub_rev (∇ ρ p) (∇ ρ m₀)] at htri
    linarith only [htri, (hgrad_bd p hp).1, hdiff]
  have hgm₀_pos : 0 < ‖∇ ρ m₀‖ := lt_of_lt_of_le (by positivity) hgm₀_lo
  let ν : EuclideanSpace ℝ (Fin n) := ‖∇ ρ m₀‖⁻¹ • ∇ ρ m₀
  obtain ⟨hν_norm, hν2, he2, hνe, heν⟩ :=
    unit_normal_orth_props (rfl : ν = _) hgm₀_pos he_norm hgrad_e0
  -- Extract Taylor coefficient bounds at `m₀`.
  obtain ⟨c0, c1, c2, q_ν, g', h', hH0_bd, -, hc0_bd, hc1_bd, hc2_bd, hqν_bd, hH0_ee,
    htr_bd, htay_fr⟩ :=
    htay_ex hut_nn hphit_c hphit_cd hphit_bd hut_eq hp hq hm₀_Ω hd_pos he_norm
      hp_diff hq_diff hq_sub_p hgrad_e0 hρm₀_lo hρm₀_le0 hpn_lo hpn_hi hqn_lo hqn_hi hgm₀_lo
      ((le_max_left _ _).trans hM_le_d3) ((le_max_right _ _).trans hM_le_d3)
      hd_le1 hd_rW8 hd_g16 hd_Ct hd_probe
  -- Verify boundary domination on all of `frontier Ω`.
  have hfr_dom : ∀ z ∈ frontier Ω,
      ut z ≤ 4 * M + A * (‖z - m₀‖ ^ 2 - ⟪ν, z - m₀⟫_ℝ ^ 2 - ⟪e, z - m₀⟫_ℝ ^ 2) +
        (C₁ / d) * ⟪ν, z - m₀⟫_ℝ ^ 2 := by
    intro z hz
    let x₁ := ⟪ν, z - m₀⟫_ℝ
    let s := ⟪e, z - m₀⟫_ℝ
    let v' := (z - m₀) - x₁ • ν - s • e
    have hv'_sq : ‖v'‖ ^ 2 = ‖z - m₀‖ ^ 2 - x₁ ^ 2 - s ^ 2 := by
      change ‖(z - m₀) - ⟪ν, z - m₀⟫_ℝ • ν - ⟪e, z - m₀⟫_ℝ • e‖ ^ 2 =
        ‖z - m₀‖ ^ 2 - ⟪ν, z - m₀⟫_ℝ ^ 2 - ⟪e, z - m₀⟫_ℝ ^ 2
      generalize z - m₀ = u
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hν2, he2, hνe, heν, real_inner_comm u ν, real_inner_comm u e]
      rw [real_inner_self_eq_norm_sq]; ring
    rw [← hv'_sq]
    change ut z ≤ 4 * M + A * ‖v'‖ ^ 2 + (C₁ / d) * x₁ ^ 2
    by_cases hzp : ‖z - p‖ ≤ c_p * d
    · have hnear := hnear_ex hut_nn hphit_c hphit_cd hphit_bd hut_eq
        hm₀_Ω hp hd_pos hd_le1 he_norm hp_diff
        (abs_le.mpr ⟨by linarith only [hpn_hi], by nlinarith only [hpn_lo, hd_pos, hc_s]⟩)
        hgrad_e0 hgm₀_lo ((by linarith only [hgrad_p] : (c_ρ * c_s / 2) * d ≤ -⟪∇ ρ p, e⟫_ℝ).trans
          (neg_le_abs _)) hd_rW2 hd_g2 hM_nn (le_max_left _ _) hM_le_gl hH0_ee
        (fun w hwν hwe ↦ by
          have := htr_bd w hwν hwe
          rw [← this.2.2]; exact this.2.1) hz hzp
      have hA_le : A_near ≤ A := le_max_left _ _
      have hC1_le : C₁_near ≤ C₁ := le_max_left _ _
      have h1 : A_near * ‖v'‖ ^ 2 ≤ A * ‖v'‖ ^ 2 := mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)
      have h2 : (C₁_near / d) * x₁ ^ 2 ≤ (C₁ / d) * x₁ ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC1_le hd_pos.le) (sq_nonneg _)
      linarith only [hnear, h1, h2]
    · by_cases hzq : ‖z - q‖ ≤ c_p * d
      · have hnear := hnear_ex hut_nn hphit_c hphit_cd hphit_bd hut_eq
          hm₀_Ω hq hd_pos hd_le1 he_norm hq_diff
          (abs_le.mpr ⟨by nlinarith only [hqn_lo, hd_pos, hc_s], hqn_hi⟩)
          hgrad_e0 hgm₀_lo (hgrad_q.trans (le_abs_self _))
          hd_rW2 hd_g2 hM_nn (le_max_right _ _) hM_le_gl hH0_ee
          (fun w hwν hwe ↦ by
            have := htr_bd w hwν hwe
            rw [← this.2.2]; exact this.2.1) hz hzq
        have hA_le : A_near ≤ A := le_max_left _ _
        have hC1_le : C₁_near ≤ C₁ := le_max_left _ _
        have h1 : A_near * ‖v'‖ ^ 2 ≤ A * ‖v'‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)
        have h2 : (C₁_near / d) * x₁ ^ 2 ≤ (C₁ / d) * x₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC1_le hd_pos.le) (sq_nonneg _)
        linarith only [hnear, h1, h2]
      · push Not at hzp hzq
        exact chord_small_far_bound hΩ hWo hclW hρ2 hc_ρ hC_ρ hg_min hr_W hM_ρ hc_s hc_p hc_p_le
          hM_H0 hC_R hC_c0 hC_c1 hC_c2 hM_nn hρ_fr hρ_up hρ_sep hnbhd hp hq
          hm₀_Ω hd_pos hd_le1 hd_rW2 he_norm hp_diff hq_diff hgrad_e0 hgm₀_lo hρm₀_lo hpn_lo hpn_hi
          hqn_lo hqn_hi hgrad_p hgrad_q hchord hH0_bd hc0_bd hc1_bd hc2_bd hqν_bd htr_bd hz hzp hzq
          (htay_fr z hz) ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _)) hd_mid
  -- Apply `upper_barrier_rank2_le` with `K = 4 * M`, `B = C₁ / d`, `η = c_ε * d`.
  let η : ℝ := c_ε * d
  have hη_pos : 0 < η := mul_pos hc_ε_pos hd_pos
  have hη_le1 : η ≤ 1 := by nlinarith only [hc_ε_le1, hd_le1, hc_ε_pos, hd_pos]
  have hdet_bar : (η * C_ρ + 2 * (C₁ / d)) * (η * C_ρ) * (η * C_ρ + 2 * A) ^ (n - 2) ≤ lam := by
    have hprod : (η * C_ρ + 2 * (C₁ / d)) * (η * C_ρ) ≤ c_ε * (C_ρ * (C_ρ + 2 * C₁)) := by
      have heq : (η * C_ρ + 2 * (C₁ / d)) * (η * C_ρ) =
          c_ε * C_ρ * (c_ε * C_ρ * d ^ 2 + 2 * C₁) := by
        have hdd : d / d = 1 := div_self hd_pos.ne'
        calc (η * C_ρ + 2 * (C₁ / d)) * (η * C_ρ)
            = c_ε * C_ρ * (c_ε * C_ρ * d ^ 2 + 2 * C₁ * (d / d)) := by simp only [η]; ring
          _ = c_ε * C_ρ * (c_ε * C_ρ * d ^ 2 + 2 * C₁) := by rw [hdd, mul_one]
      rw [heq]
      have hd2 : c_ε * d ^ 2 ≤ 1 := by nlinarith only [hc_ε_le1, hd_le1, hc_ε_pos, hd_pos]
      have h1 : c_ε * C_ρ * d ^ 2 ≤ C_ρ := by
        have := mul_le_mul_of_nonneg_right hd2 hC_ρ.le
        linarith only [this, show c_ε * d ^ 2 * C_ρ = c_ε * C_ρ * d ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [h1] : c_ε * C_ρ * d ^ 2 + 2 * C₁ ≤
        C_ρ + 2 * C₁) (by positivity : (0 : ℝ) ≤ c_ε * C_ρ)
      linarith only [h2]
    have hpow : (η * C_ρ + 2 * A) ^ (n - 2) ≤ (C_ρ + 2 * A) ^ (n - 2) :=
      pow_le_pow_left₀ (by positivity)
        (by nlinarith only [hη_le1, hC_ρ]) (n - 2)
    have h1 : (η * C_ρ + 2 * (C₁ / d)) * (η * C_ρ) * (η * C_ρ + 2 * A) ^ (n - 2) ≤
        c_ε * D_bar := by
      have hmul := mul_le_mul hprod hpow (by positivity) (by positivity)
      have hD : C_ρ * (C_ρ + 2 * C₁) * (C_ρ + 2 * A) ^ (n - 2) ≤ D_bar := by
        simp only [D_bar]; linarith
      have h2 := mul_le_mul_of_nonneg_left hD hc_ε_pos.le
      linarith only [hmul, h2]
    have h2 : c_ε * D_bar ≤ lam := by
      have h := mul_le_mul_of_nonneg_right (min_le_right 1 (lam / D_bar)) hD_bar.le
      rwa [div_mul_cancel₀ _ hD_bar.ne'] at h
    exact h1.trans h2
  have hm₀_bar := upper_barrier_rank2_le hn hΩ hWo hclW hρ2 hc_ρ hρ_fr hρ_low hρ_up hρ_sep
    hut_c hut_cd hut_conv hut_det hm₀_Ω hν_norm he_norm hνe hA_pos.le (by positivity) hη_pos
    hdet_bar hfr_dom
  have hm₀_nn : 0 ≤ ut m₀ := hut_nn m₀ hm₀_cl
  have hηρ : η * ρ m₀ ≤ -(c_ε * c_ρ / 8) * d ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hρm₀_le hη_pos.le
    have heq : η * (-(c_ρ / 8) * d ^ 2) = -(c_ε * c_ρ / 8) * d ^ 3 := by simp only [η]; ring
    linarith only [h, heq]
  have hcS_le : c_S ≤ c_ε * c_ρ / 64 := (min_le_right _ _).trans (min_le_right _ _)
  have hM_small : 4 * M < (c_ε * c_ρ / 16) * d ^ 3 := by
    have h1 : c_S * d ^ 3 ≤ (c_ε * c_ρ / 64) * d ^ 3 :=
      mul_le_mul_of_nonneg_right hcS_le (pow_nonneg hd_pos.le 3)
    linarith only [hM_lt, h1]
  have hpos3 : 0 < (c_ε * c_ρ / 16) * d ^ 3 := by positivity
  linarith only [hm₀_nn, hm₀_bar, hηρ, hM_small, hpos3]

/-- **Global uniform two-point boundary chord separation** for nonnegative convex classical
Monge–Ampère solutions with `C³` boundary data on a bounded uniformly convex `C³` domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem twoPoint_chord_separation {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam M_all : ℝ} (hlam : 0 < lam) (hM_all : 1 ≤ M_all) :
    ∃ c_sep > 0, ∀ {ut phit : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn ut (closure Ω) → ContDiffOn ℝ 2 ut Ω → ConvexOn ℝ Ω ut →
      (∀ x ∈ Ω, lam ≤ mongeAmpereDet ut x) →
      (∀ x ∈ closure Ω, 0 ≤ ut x) →
      ContinuousOn phit (closure Ω) → ContDiffOn ℝ 3 phit Ω →
      (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all) →
      Set.EqOn ut phit (frontier Ω) →
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω,
        c_sep * ‖p - q‖ ^ 3 ≤ max (ut p) (ut q) := by
  obtain ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, -, -, -, hWo, hclW, hρ3, hc_ρ, hC_ρ, hg_min, hg_le,
    -, -, -, hmem, -, hfr_all, hcl_all, hρ_low, hρ_sep, -, -⟩ :=
    exists_uniformlyConvex_domain_geometry hΩ
  have hg_max : 0 < g_max := lt_of_lt_of_le hg_min hg_le
  have hρ_fr : ∀ z ∈ frontier Ω, ρ z = 0 := fun z hz ↦ (hfr_all z hz).1
  have hgrad_bd : ∀ z ∈ frontier Ω, g_min ≤ ‖∇ ρ z‖ ∧ ‖∇ ρ z‖ ≤ g_max := fun z hz ↦
    ⟨(hfr_all z hz).2.1, (hfr_all z hz).2.2⟩
  have hρ_up : ∀ x ∈ closure Ω, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ := fun x hx ↦ (hcl_all x hx).2
  obtain ⟨r_W, M_ρ, D_Ω, hr_W, hM_ρ, hD_Ω, hdiam, hcbW, hnbhd⟩ :=
    exists_defining_nbhd_bounds hΩ hWo hclW hρ3
  obtain ⟨d₀, c_S, hd₀_pos, hc_S_pos, hsmall⟩ :=
    twoPoint_chord_separation_small hn hΩ hWo hclW hρ3 hc_ρ hC_ρ hg_min hg_max hr_W hM_ρ hD_Ω
      hdiam hmem hρ_fr hρ_low hρ_up hρ_sep hgrad_bd hcbW hnbhd hlam hM_all
  obtain ⟨c_L, hc_L_pos, hlarge⟩ :=
    twoPoint_chord_separation_large hn hΩ hWo hclW hρ3 hc_ρ hC_ρ hg_min hg_max hr_W hM_ρ
      hmem hρ_fr hρ_low hρ_up hρ_sep hgrad_bd hcbW hnbhd hlam hM_all hd₀_pos
  have hD_pos : 0 < D_Ω := lt_of_lt_of_le zero_lt_one hD_Ω
  refine ⟨min c_S (c_L / D_Ω ^ 3), lt_min hc_S_pos (by positivity),
    fun {ut phit} hut_c hut_cd hut_conv hut_det hut_nn hphit_c hphit_cd hphit_bd hut_eq
      p hp q hq ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq
    simp only [sub_self, norm_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero]
    exact (hut_nn p (frontier_subset_closure hp)).trans (le_max_left _ _)
  · have hd_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    by_cases hle : ‖p - q‖ ≤ d₀
    · have h1 := hsmall hut_c hut_cd hut_conv hut_det hut_nn hphit_c hphit_cd hphit_bd hut_eq
        p hp q hq hd_pos hle
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hd_pos.le 3)).trans h1
    · push Not at hle
      have h1 := hlarge hut_c hut_cd hut_conv hut_det hut_nn hphit_c hphit_cd hphit_bd hut_eq
        hp hq hle.le
      have hdiam_pq : ‖p - q‖ ^ 3 ≤ D_Ω ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hdiam p (frontier_subset_closure hp) q (frontier_subset_closure hq)) 3
      have h2 : (c_L / D_Ω ^ 3) * ‖p - q‖ ^ 3 ≤ c_L := by
        calc (c_L / D_Ω ^ 3) * ‖p - q‖ ^ 3 ≤ (c_L / D_Ω ^ 3) * D_Ω ^ 3 :=
              mul_le_mul_of_nonneg_left hdiam_pq (by positivity)
          _ = c_L := div_mul_cancel₀ c_L (by positivity)
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hd_pos.le 3)).trans
        h2).trans h1

/-- **Uniform interior-tangent two-point boundary separation**: for every convex Monge–Ampère
solution `u ∈ C(closure Ω) ∩ C²(Ω)` with `lam ≤ det D² u ≤ Lam` and `C³` boundary datum bounded by
`Mφ`, and every interior basepoint `y ∈ Ω`, the supporting tangent plane subtraction
`ut x = u x - (u y + ⟪∇ u y, x - y⟫_ℝ)` separates every pair of boundary points `p, q ∈ frontier Ω`
by at least `c_sep * ‖p - q‖ ^ 3`. -/
theorem twoPoint_chord_separation_interior {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ c_sep > 0, ∀ {u φ_u : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
      (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
      ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
      (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
      Set.EqOn u φ_u (frontier Ω) →
      ∀ y ∈ Ω, ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω,
        c_sep * ‖p - q‖ ^ 3 ≤
          max (u p - (u y + ⟪∇ u y, p - y⟫_ℝ)) (u q - (u y + ⟪∇ u y, q - y⟫_ℝ)) := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨C₀, hC₀_pos, hC01⟩ := mongeAmpere_global_c01_bounds hΩ hLam hMφ
  let D_Ω : ℝ := max 1 (Metric.diam (closure Ω))
  have hD_Ω : 1 ≤ D_Ω := le_max_left _ _
  have hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω := fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hΩ.isBounded.closure hx hy).trans (le_max_right _ _)
  let M_all : ℝ := max 1 (Mφ + C₀ + C₀ * D_Ω)
  have hM_all : 1 ≤ M_all := le_max_left _ _
  obtain ⟨c_sep, hc_sep_pos, hsep⟩ := twoPoint_chord_separation hn hΩ hlam hM_all
  refine ⟨c_sep, hc_sep_pos,
    fun {u φ_u} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry y hy p hp q hq ↦ ?_⟩
  obtain ⟨hu_sup, hgu_sup⟩ := hC01 hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2)
    hφ_c hφ_cd hφ_bd hbdry
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u y + ⟪∇ u y, x - y⟫_ℝ
  let ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - L x
  let phit : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ_u x - L x
  have hL_cd : ContDiff ℝ ⊤ L :=
    contDiff_const.add ((innerSL ℝ (∇ u y)).contDiff.comp (contDiff_id.sub contDiff_const))
  have hL_fderiv : ∀ x, fderiv ℝ L x = innerSL ℝ (∇ u y) := fun x ↦ by
    have h1 : HasFDerivAt L (innerSL ℝ (∇ u y)) x := by
      have hsub : HasFDerivAt (fun z ↦ z - y) (ContinuousLinearMap.id ℝ _) x :=
        (hasFDerivAt_id x).sub_const y
      have hcomp := ((innerSL ℝ (∇ u y)).hasFDerivAt (x := x - y)).comp x hsub
      simpa [L, Function.comp_def] using hcomp.const_add (u y)
    exact h1.fderiv
  have hL_fderiv2 : ∀ x, fderiv ℝ (fderiv ℝ L) x = 0 := fun x ↦ by
    have heq : fderiv ℝ L = fun _ ↦ innerSL ℝ (∇ u y) := funext hL_fderiv
    rw [heq, fderiv_const_apply]
  have hL_iter : ∀ m, 2 ≤ m → ∀ x, iteratedFDeriv ℝ m L x = 0 := fun m hm x ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    clear hm
    induction k generalizing x with
    | zero =>
      ext v
      have h1 : iteratedFDeriv ℝ 2 L x v = fderiv ℝ (fderiv ℝ L) x (v 0) (v 1) := by
        simp [iteratedFDeriv_two_apply]
      rw [h1, hL_fderiv2 x]; simp
    | succ k ih =>
      have heq : iteratedFDeriv ℝ (k + 2) L = fun _ ↦ 0 := funext fun z ↦ ih z
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq, fderiv_const_apply, map_zero]
  have hut_c : ContinuousOn ut (closure Ω) := hu_c.sub hL_cd.continuous.continuousOn
  have hut_cd : ContDiffOn ℝ 2 ut Ω := hu_cd.sub (hL_cd.of_le (by norm_num)).contDiffOn
  have hut_conv : ConvexOn ℝ Ω ut := by
    refine ⟨hΩ.convex, fun a ha b hb s t hs ht hst ↦ ?_⟩
    have hconv := hu_conv.2 ha hb hs ht hst
    have hL_aff : L (s • a + t • b) = s * L a + t * L b := by
      have hsub : (s • a + t • b) - y = s • (a - y) + t • (b - y) := by
        calc (s • a + t • b) - y = (s • a + t • b) - (s + t) • y := by rw [hst, one_smul]
          _ = s • (a - y) + t • (b - y) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [L, hsub, inner_add_right, real_inner_smul_right]
      linear_combination u y * hst.symm
    simp only [ut, smul_eq_mul] at hconv ⊢
    linarith only [hconv, hL_aff]
  have hut_det : ∀ x ∈ Ω, lam ≤ mongeAmpereDet ut x := fun x hx ↦ by
    have hH_eq : mongeAmpereHessian ut x = mongeAmpereHessian u x := by
      have hfd_eq : fderiv ℝ ut =ᶠ[𝓝 x] fun z ↦ fderiv ℝ u z - innerSL ℝ (∇ u y) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with z hz
        have hdu : DifferentiableAt ℝ u z :=
          (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)).differentiableAt two_ne_zero
        have hdL : DifferentiableAt ℝ L z := hL_cd.differentiable (by simp) z
        change fderiv ℝ (fun w ↦ u w - L w) z = _
        rw [fderiv_fun_sub hdu hdL, hL_fderiv z]
      have hfd2_eq : fderiv ℝ (fderiv ℝ ut) x = fderiv ℝ (fderiv ℝ u) x := by
        rw [hfd_eq.fderiv_eq]
        have hdfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
          ((hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)).fderiv_right (by norm_num)).differentiableAt
            one_ne_zero
        rw [fderiv_fun_sub hdfu (differentiableAt_const _), fderiv_const_apply, sub_zero]
      ext i j
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hfd2_eq]
    rw [← det_mongeAmpereHessian ut x, hH_eq, det_mongeAmpereHessian u x]
    exact (hdet x hx).1
  have hut_nn : ∀ x ∈ closure Ω, 0 ≤ ut x := by
    have hΩ_nn : ∀ x ∈ Ω, 0 ≤ ut x := fun x hx ↦ by
      by_cases hxy : x = y
      · simp [ut, L, hxy]
      · have hdiff : DifferentiableAt ℝ u y :=
          (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt two_ne_zero
        have hderiv : HasDerivAt (fun r : ℝ ↦ u (y + r • (x - y))) ⟪∇ u y, x - y⟫_ℝ 0 := by
          have hline : HasDerivAt (fun r : ℝ ↦ y + r • (x - y)) (x - y) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - y)).const_add y
          have hfd0 : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (∇ u y))
              (y + (0 : ℝ) • (x - y)) := by
            simpa using hdiff.hasGradientAt.hasFDerivAt
          have h := hfd0.comp_hasDerivAt 0 hline
          simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
        have hlim : Tendsto (fun r : ℝ ↦ (u (y + r • (x - y)) - u y) / r) (𝓝[>] 0)
            (𝓝 ⟪∇ u y, x - y⟫_ℝ) := by
          simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
        have hle : ⟪∇ u y, x - y⟫_ℝ ≤ u x - u y := by
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
          have hcomb : y + r • (x - y) = (1 - r) • y + r • x := by
            rw [sub_smul, one_smul, smul_sub]; abel
          have hcv := hu_conv.2 hy hx (show (0 : ℝ) ≤ 1 - r by linarith only [hr.2]) hr.1.le
            (by ring)
          rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
          rw [div_le_iff₀ hr.1]
          linarith only [hcv]
        simp only [ut, L]; linarith only [hle]
    intro x hx
    obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
    have hlim : Tendsto (fun k ↦ ut (sx k)) atTop (𝓝 (ut x)) :=
      (hut_c.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
          (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
    exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hΩ_nn (sx k) (hsx_mem k))
  have hphit_c : ContinuousOn phit (closure Ω) := hφ_c.sub hL_cd.continuous.continuousOn
  have hphit_cd : ContDiffOn ℝ 3 phit Ω := hφ_cd.sub (hL_cd.of_le (by norm_num)).contDiffOn
  have hphit_bd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m phit x‖ ≤ M_all := fun m hm x hx ↦ by
    have hcd_φ : ContDiffAt ℝ m φ_u x :=
      (hφ_cd.of_le (by exact_mod_cast hm)).contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hcd_L : ContDiffAt ℝ m L x := (hL_cd.of_le (by exact_mod_cast le_top)).contDiffAt
    have hsub : iteratedFDeriv ℝ m phit x = iteratedFDeriv ℝ m φ_u x - iteratedFDeriv ℝ m L x := by
      change iteratedFDeriv ℝ m (φ_u - L) x = _
      exact iteratedFDeriv_sub_apply (i := m) hcd_φ hcd_L
    rw [hsub]
    have hφm : ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ := hφ_bd m hm x hx
    have hM_ge : Mφ + C₀ + C₀ * D_Ω ≤ M_all := le_max_right _ _
    have hC0D : 0 ≤ C₀ * D_Ω := by positivity
    match m with
    | 0 =>
      have hL0 : ‖iteratedFDeriv ℝ 0 L x‖ = |L x| := by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hLx : |L x| ≤ C₀ + C₀ * D_Ω := by
        have h1 : |u y| ≤ C₀ := hu_sup y (subset_closure hy)
        have h2 : |⟪∇ u y, x - y⟫_ℝ| ≤ C₀ * D_Ω := by
          calc |⟪∇ u y, x - y⟫_ℝ| ≤ ‖∇ u y‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
            _ ≤ C₀ * D_Ω :=
                mul_le_mul (hgu_sup y hy) (hdiam x (subset_closure hx) y (subset_closure hy))
                  (norm_nonneg _) hC₀_pos.le
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      exact (norm_sub_le _ _).trans (by linarith only [hφm, hL0, hLx, hM_ge])
    | 1 =>
      have hL1 : ‖iteratedFDeriv ℝ 1 L x‖ ≤ C₀ := by
        rw [norm_iteratedFDeriv_one, hL_fderiv x, innerSL_apply_norm]
        exact hgu_sup y hy
      exact (norm_sub_le _ _).trans (by linarith only [hφm, hL1, hM_ge, hC0D])
    | m + 2 =>
      rw [hL_iter (m + 2) (by omega) x, sub_zero]
      linarith only [hφm, hM_ge, hC₀_pos, hC0D]
  have hut_eq : Set.EqOn ut phit (frontier Ω) := fun z hz ↦ by
    simp only [ut, phit, hbdry hz]
  exact hsep hut_c hut_cd hut_conv hut_det hut_nn hphit_c hphit_cd hphit_bd hut_eq p hp q hq

end SmallDistanceAndCombined

end TauCeti.PDE
