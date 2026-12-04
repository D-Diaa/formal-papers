module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StolzFrostmanFactor

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Proof of the Mortini–Nicolau Stolz–Frostman CNBP Theorem

This module completes the pure-proof under standard Lean axioms of
`Complex.mortiniNicolau_stolzFrostman_cnbp`
(Mortini–Nicolau 2004, *J. Anal. Math.* 92, 285–326), building on the absence of singular inner
factors proved in `StolzFrostmanFactor`:

1. **Möbius distortion of $1 - \rho_{\mathrm{ph}}^2$**: if
   $\rho_{\mathrm{ph}}(z_0, z_1) \le r_0 < 1$, then
   $1 - \rho_{\mathrm{ph}}(a, z_0)^2 \le \frac{1 + r_0}{1 - r_0}(1 - \rho_{\mathrm{ph}}(a, z_1)^2)$.
2. **Uniform nearby non-smallness**: for a Blaschke product $B$ with zeros in a finite union of
   Stolz angles and $w \in B(0, 1) \setminus \{0\}$, there exist $r_0 \in (0, 1)$ and $c_0 > 0$ such
   that every interior zero $z_0$ of $B_w$ lies within pseudo-hyperbolic distance $r_0$ of a point
   $z_1 \in B(0, 1)$ with $\|B_w(z_1)\| \ge c_0$.
3. **Carleson zero-sum bound and greedy decomposition**: combining (1) and (2) with
   `tsum_one_sub_sq_norm_le_two_neg_log_norm` yields a uniform bound
   $\sum'_j (1 - \rho_{\mathrm{ph}}(z_j, z_k)^2) \le M$ on the zeros of $B_w$. Bounded-degree
   greedy coloring partitions the zeros into $D + 1$ separated classes, each giving an interpolating
   Blaschke factor whose finite product equals $B_w$.
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

open PaperLib.Complex

section MobiusDistortion

/-- Möbius invariance of `TauCeti.pseudoHyperbolicExpr` under the involution
$x \mapsto (x - z_0)/(1 - \bar{z}_0 x)$ for $z_0 \in B(0, 1)$. -/
private lemma pseudoHyperbolicExpr_mobius_invariance {a z₀ z₁ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (ha : a ∈ ball (0 : ℂ) 1) (hz₁ : z₁ ∈ ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr
      ((a - z₀) / (1 - starRingEnd ℂ z₀ * a))
      ((z₁ - z₀) / (1 - starRingEnd ℂ z₀ * z₁)) =
    TauCeti.pseudoHyperbolicExpr a z₁ := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₀_lt
  have hda : 1 - starRingEnd ℂ z₀ * a ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha hz₀
  have hd1 : 1 - starRingEnd ℂ z₀ * z₁ ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz₁ hz₀
  have hd1_conj : 1 - z₀ * starRingEnd ℂ z₁ ≠ 0 := by
    have heq : starRingEnd ℂ (1 - starRingEnd ℂ z₀ * z₁) = 1 - z₀ * starRingEnd ℂ z₁ := by
      simp [map_sub, map_one, map_mul]
    rw [← heq]; exact star_ne_zero.mpr hd1
  set p : ℂ := (a - z₀) / (1 - starRingEnd ℂ z₀ * a)
  set q : ℂ := (z₁ - z₀) / (1 - starRingEnd ℂ z₀ * z₁)
  have hpq : p - q = (1 - starRingEnd ℂ z₀ * z₀) * (a - z₁) /
      ((1 - starRingEnd ℂ z₀ * a) * (1 - starRingEnd ℂ z₀ * z₁)) := by
    dsimp [p, q]
    rw [div_sub_div _ _ hda hd1]
    congr 1; ring
  have hden : 1 - starRingEnd ℂ q * p = (1 - starRingEnd ℂ z₀ * z₀) * (1 - starRingEnd ℂ z₁ * a) /
      ((1 - starRingEnd ℂ z₀ * a) * (1 - z₀ * starRingEnd ℂ z₁)) := by
    have hq_conj : starRingEnd ℂ q = (starRingEnd ℂ z₁ - starRingEnd ℂ z₀) /
        (1 - z₀ * starRingEnd ℂ z₁) := by
      dsimp [q]; simp [map_div₀, map_sub, map_one, map_mul]
    rw [hq_conj]
    dsimp [p]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hd1_conj hda)]
    rw [mul_comm (1 - z₀ * starRingEnd ℂ z₁) (1 - starRingEnd ℂ z₀ * a)]
    congr 1; ring
  have hconj_norm : ‖1 - z₀ * starRingEnd ℂ z₁‖ = ‖1 - starRingEnd ℂ z₀ * z₁‖ := by
    have heq : starRingEnd ℂ (1 - starRingEnd ℂ z₀ * z₁) = 1 - z₀ * starRingEnd ℂ z₁ := by
      simp [map_sub, map_one, map_mul]
    rw [← heq, norm_conj]
  have h1z₀_norm : ‖(1 : ℂ) - starRingEnd ℂ z₀ * z₀‖ = 1 - ‖z₀‖ ^ 2 :=
    TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz₀_lt.le
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    hpq, hden, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    hconj_norm, h1z₀_norm]
  set c0 : ℝ := 1 - ‖z₀‖ ^ 2
  set da : ℝ := ‖1 - starRingEnd ℂ z₀ * a‖
  set d1 : ℝ := ‖1 - starRingEnd ℂ z₀ * z₁‖
  set da1 : ℝ := ‖1 - starRingEnd ℂ z₁ * a‖
  have hc0 : c0 ≠ 0 := h1z₀_pos.ne'
  have hda' : da ≠ 0 := (norm_pos_iff.mpr hda).ne'
  have hd1' : d1 ≠ 0 := (norm_pos_iff.mpr hd1).ne'
  have hda1' : da1 ≠ 0 :=
    (norm_pos_iff.mpr (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha hz₁)).ne'
  field_simp [hc0, hda', hd1', hda1']

/-- Quantitative distortion of $1 - \rho_{\mathrm{ph}}^2$: if
$\rho_{\mathrm{ph}}(z_0, z_1) \le r_0 < 1$, then
$1 - \rho_{\mathrm{ph}}(a, z_0)^2 \le \frac{1 + r_0}{1 - r_0}(1 - \rho_{\mathrm{ph}}(a, z_1)^2)$. -/
private lemma one_sub_sq_pseudoHyperbolicExpr_le_of_le {a z₀ z₁ : ℂ} {r₀ : ℝ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz₁ : z₁ ∈ ball (0 : ℂ) 1)
    (hr₀ : r₀ < 1) (hdist : TauCeti.pseudoHyperbolicExpr z₀ z₁ ≤ r₀) :
    1 - TauCeti.pseudoHyperbolicExpr a z₀ ^ 2 ≤
      ((1 + r₀) / (1 - r₀)) * (1 - TauCeti.pseudoHyperbolicExpr a z₁ ^ 2) := by
  set p : ℂ := (a - z₀) / (1 - starRingEnd ℂ z₀ * a)
  set q : ℂ := (z₁ - z₀) / (1 - starRingEnd ℂ z₀ * z₁)
  have hp_norm : ‖p‖ = TauCeti.pseudoHyperbolicExpr a z₀ := by
    dsimp [p]; rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_div]
  have hq_norm : ‖q‖ = TauCeti.pseudoHyperbolicExpr z₀ z₁ := by
    rw [TauCeti.pseudoHyperbolicExpr_comm]
    dsimp [q]; rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_div]
  have hp_lt : ‖p‖ < 1 := by
    rw [hp_norm]; exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball ha hz₀
  have hq_le : ‖q‖ ≤ r₀ := by rwa [hq_norm]
  have hq_lt : ‖q‖ < 1 := hq_le.trans_lt hr₀
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hp_lt.le hq_lt
  have hden_le : ‖1 - starRingEnd ℂ q * p‖ ≤ 1 + ‖q‖ := by
    refine (norm_sub_le (1 : ℂ) _).trans ?_
    rw [norm_one, norm_mul, norm_conj]
    linarith [mul_le_of_le_one_right (norm_nonneg q) hp_lt.le]
  have hinv := pseudoHyperbolicExpr_mobius_invariance hz₀ ha hz₁
  have h1a1 : 1 - TauCeti.pseudoHyperbolicExpr a z₁ ^ 2 =
      (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) / ‖1 - starRingEnd ℂ q * p‖ ^ 2 := by
    rw [← hinv, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
      one_sub_div (pow_ne_zero 2 hden_pos.ne'), TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  have h1p_nn : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq_lt
  have h1q_add_pos : 0 < 1 + ‖q‖ := by linarith [norm_nonneg q]
  have h1r_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀
  have h1r_add_pos : 0 < 1 + r₀ := by linarith [norm_nonneg q, hq_le]
  have hratio : (1 - r₀) / (1 + r₀) ≤ (1 - ‖q‖) / (1 + ‖q‖) := by
    rw [div_le_div_iff₀ h1r_add_pos h1q_add_pos]; nlinarith
  have hlow : ((1 - r₀) / (1 + r₀)) * (1 - ‖p‖ ^ 2) ≤
      1 - TauCeti.pseudoHyperbolicExpr a z₁ ^ 2 := by
    rw [h1a1]
    have hden_sq : ‖1 - starRingEnd ℂ q * p‖ ^ 2 ≤ (1 + ‖q‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hden_le 2
    have hstep1 : (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) / (1 + ‖q‖) ^ 2 ≤
        (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) / ‖1 - starRingEnd ℂ q * p‖ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg h1p_nn (by nlinarith [norm_nonneg q]))
        (pow_pos hden_pos 2) hden_sq
    have hstep2 : (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) / (1 + ‖q‖) ^ 2 =
        ((1 - ‖q‖) / (1 + ‖q‖)) * (1 - ‖p‖ ^ 2) := by
      have : 1 - ‖q‖ ^ 2 = (1 - ‖q‖) * (1 + ‖q‖) := by ring
      rw [this, sq]; field_simp [h1q_add_pos.ne']
    exact (mul_le_mul_of_nonneg_right hratio h1p_nn).trans (hstep2 ▸ hstep1)
  rw [← hp_norm]
  have hmul := mul_le_mul_of_nonneg_left hlow (div_nonneg h1r_add_pos.le h1r_pos.le)
  have hcancel : ((1 + r₀) / (1 - r₀)) * (((1 - r₀) / (1 + r₀)) * (1 - ‖p‖ ^ 2)) =
      1 - ‖p‖ ^ 2 := by
    field_simp [h1r_pos.ne', h1r_add_pos.ne']
  linarith

end MobiusDistortion

section NearbyNonSmallness

/-- For a unit complex number $\omega$ with $\|\omega - 1\| < 1$, we have
$\mathrm{Re}\,\omega > 1/2$ and $|\mathrm{Im}\,\omega| \ge \frac{1}{2}\|\omega - 1\|$. -/
private lemma re_gt_half_and_abs_im_ge_of_unit {ω : ℂ} (hω : ‖ω‖ = 1) (hdist : ‖ω - 1‖ < 1) :
    1 / 2 < ω.re ∧ (1 / 2 : ℝ) * ‖ω - 1‖ ≤ |ω.im| := by
  have hsq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have h1 : ‖ω‖ ^ 2 = 1 := by rw [hω, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    linarith
  have hd_sq : ‖ω - 1‖ ^ 2 = 2 * (1 - ω.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    linarith
  have hd_lt1 : ‖ω - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (ω - 1)]
  have hre : 1 / 2 < ω.re := by linarith
  refine ⟨hre, ?_⟩
  rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), sq_abs]
  have him_sq : ω.im ^ 2 = (1 - ω.re) * (1 + ω.re) := by nlinarith
  nlinarith

/-- Chord-length bound $\|\exp(i\theta) - 1\| \le |\theta|$ for all $\theta \in \mathbb{R}$. -/
private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
  have htrig := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Geometric shift near the boundary: given $m \ge 1$ distinct boundary vertices $\zeta_i$ with
pairwise gap $\Delta \in (0, 2]$, $\lambda \in (0, 1/2]$, and $z_0 \in B(0, 1)$ with
$d := 1 - \|z_0\| \in (0, \min(1/10, \Delta/20))$, there exists $z_1 \in B(0, 1)$ with
$\|z_1\| = 1 - \lambda d$, $\|z_1 - z_0\| \le 3 d$, and
$\frac{1}{4}\|\zeta_i - z_0\| \le \|\zeta_i - z_1\|$ for every $i$. -/
private lemma exists_boundary_shift {m : ℕ} {ζ : Fin m → ℂ} {Δ lam : ℝ}
    (hζ : ∀ i, ‖ζ i‖ = 1) (hΔ_le2 : Δ ≤ 2)
    (hΔ_gap : ∀ i j : Fin m, i ≠ j → Δ ≤ ‖ζ i - ζ j‖)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hd_small : 1 - ‖z₀‖ < min (1 / 10) (Δ / 20)) :
    ∃ z₁ : ℂ, z₁ ∈ ball (0 : ℂ) 1 ∧ ‖z₁‖ = 1 - lam * (1 - ‖z₀‖) ∧
      ‖z₁ - z₀‖ ≤ 3 * (1 - ‖z₀‖) ∧ ∀ i : Fin m, (1 / 4 : ℝ) * ‖ζ i - z₀‖ ≤ ‖ζ i - z₁‖ := by
  set d : ℝ := 1 - ‖z₀‖
  have hd_pos : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp hz₀)
  have hd_lt10 : d < 1 / 10 := lt_of_lt_of_le hd_small (min_le_left _ _)
  have hd_ltD : d < Δ / 20 := lt_of_lt_of_le hd_small (min_le_right _ _)
  have hz₀_pos : 0 < ‖z₀‖ := by linarith
  set e₀ : ℂ := z₀ / (‖z₀‖ : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [norm_div, Complex.norm_of_nonneg hz₀_pos.le, div_self hz₀_pos.ne']
  have hz₀_eq : z₀ = ((1 - d : ℝ) : ℂ) * e₀ := by
    dsimp [e₀, d]
    have h1 : (1 - (1 - ‖z₀‖) : ℝ) = ‖z₀‖ := by ring
    rw [h1, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz₀_pos.ne')]
  have h1lamd_pos : 0 < 1 - lam * d := by nlinarith
  have h1lamd_lt1 : 1 - lam * d < 1 := by nlinarith
  by_cases hfar : ∀ i : Fin m, Δ / 3 ≤ ‖ζ i - z₀‖
  · let z₁ : ℂ := ((1 - lam * d : ℝ) : ℂ) * e₀
    have hz₁_norm : ‖z₁‖ = 1 - lam * d := by
      dsimp [z₁]; rw [norm_mul, Complex.norm_of_nonneg h1lamd_pos.le, he₀_norm, mul_one]
    have hdiff : ‖z₁ - z₀‖ ≤ d := by
      have heq : z₁ - z₀ = (((1 - lam) * d : ℝ) : ℂ) * e₀ := by
        dsimp [z₁]; rw [hz₀_eq]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_of_nonneg (by nlinarith), he₀_norm, mul_one]
      nlinarith
    refine ⟨z₁, mem_ball_zero_iff.mpr (hz₁_norm.trans_lt h1lamd_lt1),
      hz₁_norm, by linarith, fun i ↦ ?_⟩
    have htri : ‖ζ i - z₀‖ - ‖z₁ - z₀‖ ≤ ‖ζ i - z₁‖ := by
      have := norm_sub_le (ζ i - z₁) (z₀ - z₁)
      rw [show (ζ i - z₁) - (z₀ - z₁) = ζ i - z₀ by ring, norm_sub_rev z₀ z₁] at this
      linarith
    have := hfar i
    linarith
  · push Not at hfar
    obtain ⟨i₀, hi₀⟩ := hfar
    set ω : ℂ := starRingEnd ℂ (ζ i₀) * e₀
    have hω_norm : ‖ω‖ = 1 := by
      dsimp [ω]; rw [norm_mul, norm_conj, hζ i₀, he₀_norm, mul_one]
    have hζ_mul : ζ i₀ * starRingEnd ℂ (ζ i₀) = 1 := by
      rw [Complex.mul_conj', hζ i₀]; norm_num
    have he₀_sub : ‖e₀ - z₀‖ = d := by
      have heq : e₀ - z₀ = (d : ℂ) * e₀ := by rw [hz₀_eq]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_of_nonneg hd_pos.le, he₀_norm, mul_one]
    have hω_sub_eq : ‖ω - 1‖ = ‖e₀ - ζ i₀‖ := by
      have heq : ω - 1 = starRingEnd ℂ (ζ i₀) * (e₀ - ζ i₀) := by
        dsimp [ω]; rw [mul_sub, mul_comm (starRingEnd ℂ (ζ i₀)) (ζ i₀), hζ_mul]
      rw [heq, norm_mul, norm_conj, hζ i₀, one_mul]
    have hω_sub_lt1 : ‖ω - 1‖ < 1 := by
      have htri : ‖e₀ - ζ i₀‖ ≤ ‖e₀ - z₀‖ + ‖z₀ - ζ i₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [he₀_sub, norm_sub_rev z₀ (ζ i₀)] at htri
      rw [hω_sub_eq]
      linarith
    obtain ⟨hω_re, hω_im⟩ := re_gt_half_and_abs_im_ge_of_unit hω_norm hω_sub_lt1
    let σ : ℝ := if 0 ≤ ω.im then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_im : σ * ω.im = |ω.im| := by
      dsimp [σ]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    let θ : ℝ := 2 * σ * d
    set ω' : ℂ := ω * Complex.exp ((θ : ℂ) * Complex.I)
    have hω'_norm : ‖ω'‖ = 1 := by
      dsimp [ω']; rw [norm_mul, hω_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hω'_diff : ‖ω' - ω‖ ≤ 2 * d := by
      have heq : ω' - ω = ω * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by dsimp [ω']; ring
      rw [heq, norm_mul, hω_norm, one_mul]
      refine (norm_exp_I_mul_sub_one_le θ).trans_eq ?_
      dsimp [θ]; rw [abs_mul, abs_mul, abs_of_pos two_pos, hσ_abs, mul_one, abs_of_pos hd_pos]
    let z₁ : ℂ := ((1 - lam * d : ℝ) : ℂ) * (ζ i₀ * ω')
    have hz₁_norm : ‖z₁‖ = 1 - lam * d := by
      dsimp [z₁]
      rw [norm_mul, Complex.norm_of_nonneg h1lamd_pos.le, norm_mul, hζ i₀, hω'_norm, mul_one,
        mul_one]
    have hz₀_ω : z₀ = ((1 - d : ℝ) : ℂ) * (ζ i₀ * ω) := by
      rw [hz₀_eq]; congr 1
      dsimp [ω]; rw [← mul_assoc, hζ_mul, one_mul]
    have hz₁_sub_z₀ : ‖z₁ - z₀‖ ≤ 3 * d := by
      have heq : z₁ - z₀ = ζ i₀ * (((1 - lam * d : ℝ) : ℂ) * (ω' - ω) +
          (((1 - lam) * d : ℝ) : ℂ) * ω) := by
        dsimp [z₁]; rw [hz₀_ω]; push_cast; ring
      rw [heq, norm_mul, hζ i₀, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_of_nonneg h1lamd_pos.le,
        norm_mul, Complex.norm_of_nonneg (mul_nonneg (by linarith only [hlam1]) hd_pos.le),
        hω_norm, mul_one]
      have h1 : (1 - lam * d) * ‖ω' - ω‖ ≤ 1 * (2 * d) :=
        mul_le_mul (by nlinarith only [hlam0, hd_pos]) hω'_diff (norm_nonneg _) zero_le_one
      have h2 : (1 - lam) * d ≤ d := by nlinarith only [hlam0, hd_pos]
      linarith only [h1, h2]
    refine ⟨z₁, mem_ball_zero_iff.mpr (hz₁_norm.trans_lt h1lamd_lt1),
      hz₁_norm, hz₁_sub_z₀, fun j ↦ ?_⟩
    by_cases hji : j = i₀
    · subst j
      have hcos_eq : Real.cos θ = Real.cos (2 * d) := by
        dsimp [θ, σ]; split_ifs
        · ring_nf
        · rw [show 2 * (-1 : ℝ) * d = -(2 * d) by ring, Real.cos_neg]
      have hsin_eq : Real.sin θ = σ * Real.sin (2 * d) := by
        dsimp [θ, σ]; split_ifs
        · ring_nf
        · rw [show 2 * (-1 : ℝ) * d = -(2 * d) by ring, Real.sin_neg]; ring
      have hcos_ge : 9 / 10 ≤ Real.cos (2 * d) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * d)
        nlinarith only [h1, hd_pos, hd_lt10]
      have hsin_ge : d ≤ Real.sin (2 * d) := by
        have h1 := Real.sin_gt_sub_cube (show (0 : ℝ) < 2 * d by positivity)
        have hd2 : d ^ 2 < 1 / 100 := by nlinarith only [hd_pos, hd_lt10]
        have h2 : (2 * d) ^ 3 / 6 ≤ d := by nlinarith only [hd_pos, hd2]
        linarith only [h1, h2]
      have hσ_ω'_im : σ * ω'.im = |ω.im| * Real.cos (2 * d) + ω.re * Real.sin (2 * d) := by
        have him : ω'.im = ω.re * Real.sin θ + ω.im * Real.cos θ := by
          dsimp [ω']
          rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        rw [him, hcos_eq, hsin_eq]
        calc σ * (ω.re * (σ * Real.sin (2 * d)) + ω.im * Real.cos (2 * d))
            = (σ * ω.im) * Real.cos (2 * d) + (σ ^ 2) * (ω.re * Real.sin (2 * d)) := by ring
          _ = |ω.im| * Real.cos (2 * d) + ω.re * Real.sin (2 * d) := by rw [hσ_im, hσ_sq, one_mul]
      have him'_ge : (9 / 20 : ℝ) * (‖ω - 1‖ + d) ≤ |ω'.im| := by
        have h1 : (9 / 20 : ℝ) * (‖ω - 1‖ + d) ≤ σ * ω'.im := by
          rw [hσ_ω'_im]
          have hterm1 : (9 / 20 : ℝ) * ‖ω - 1‖ ≤ |ω.im| * Real.cos (2 * d) := by
            have hm := mul_le_mul hω_im hcos_ge (by norm_num) (abs_nonneg _)
            linarith only [hm]
          have hterm2 : (1 / 2 : ℝ) * d ≤ ω.re * Real.sin (2 * d) :=
            mul_le_mul hω_re.le hsin_ge hd_pos.le (by linarith only [hω_re])
          linarith only [hterm1, hterm2, hd_pos]
        have h2 : σ * ω'.im ≤ |ω'.im| := by
          calc σ * ω'.im ≤ |σ * ω'.im| := le_abs_self _
            _ = |σ| * |ω'.im| := abs_mul _ _
            _ = |ω'.im| := by rw [hσ_abs, one_mul]
        exact h1.trans h2
      have hζz₁_ge : (1 - lam * d) * |ω'.im| ≤ ‖ζ i₀ - z₁‖ := by
        have heq : ζ i₀ - z₁ = ζ i₀ * (1 - ((1 - lam * d : ℝ) : ℂ) * ω') := by dsimp [z₁]; ring
        rw [heq, norm_mul, hζ i₀, one_mul]
        have h1 := Complex.abs_im_le_norm (1 - ((1 - lam * d : ℝ) : ℂ) * ω')
        simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, zero_sub, abs_neg, abs_mul,
          abs_of_pos h1lamd_pos] at h1
        exact h1
      have hζz₀_le : ‖ζ i₀ - z₀‖ ≤ ‖ω - 1‖ + d := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (ζ i₀) e₀ z₀
        rw [norm_sub_rev (ζ i₀) e₀, ← hω_sub_eq, he₀_sub] at htri
        exact htri
      have h1lamd_ge : 19 / 20 ≤ 1 - lam * d := by nlinarith only [hlam0, hlam1, hd_pos, hd_lt10]
      have hprod_ge : (1 / 4 : ℝ) * (‖ω - 1‖ + d) ≤ (1 - lam * d) * |ω'.im| := by
        have hnn : 0 ≤ ‖ω - 1‖ + d := add_nonneg (norm_nonneg _) hd_pos.le
        have hstep1 :
            (19 / 20 : ℝ) * ((9 / 20 : ℝ) * (‖ω - 1‖ + d)) ≤ (1 - lam * d) * |ω'.im| :=
          mul_le_mul h1lamd_ge him'_ge (by positivity) (by positivity)
        linarith only [hstep1, hnn]
      linarith only [hζz₁_ge, hζz₀_le, hprod_ge]
    · have hj_far : (2 / 3 : ℝ) * Δ ≤ ‖ζ j - z₀‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (ζ j) z₀ (ζ i₀)
        rw [norm_sub_rev z₀ (ζ i₀)] at htri
        have hgap := hΔ_gap j i₀ hji
        linarith
      have htri : ‖ζ j - z₀‖ - ‖z₁ - z₀‖ ≤ ‖ζ j - z₁‖ := by
        have := norm_sub_le (ζ j - z₁) (z₀ - z₁)
        rw [show (ζ j - z₁) - (z₀ - z₁) = ζ j - z₀ by ring, norm_sub_rev z₀ z₁] at this
        linarith
      linarith

/-- **Uniform nearby non-smallness**: for a Blaschke product $B_{u, a}$ whose zeros lie in a
finite union of Stolz angles and $w \in B(0, 1) \setminus \{0\}$, there exist $r_0 \in (0, 1)$ and
$c_0 > 0$ such that every zero $z_0$ of $B_w$ lies within pseudo-hyperbolic distance $r_0$ of some
$z_1 \in B(0, 1)$ with $\|B_w(z_1)\| \ge c_0$. -/
private lemma exists_nearby_norm_frostmanShift_ge {u : Circle} {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {m : ℕ} {ζ : Fin m → ℂ} {A : ℝ}
    (hζ_inj : Function.Injective ζ) (hζ : ∀ i, ‖ζ i‖ = 1) (hA : 1 ≤ A)
    (hcov : ∀ k : ℕ, ∃ i : Fin m, a k ∈ stolzAngle (ζ i) A)
    (w : ball (0 : ℂ) 1) (hw : w.1 ≠ 0) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ z₀ : ball (0 : ℂ) 1,
        (frostmanShift w (blaschkeSeqHInfty u ha)
          (norm_blaschkeSeqHInfty_le_one u ha)).1 z₀ = 0 →
        ∃ z₁ : ball (0 : ℂ) 1,
          TauCeti.pseudoHyperbolicExpr z₀.1 z₁.1 ≤ r₀ ∧
            c₀ ≤ ‖(frostmanShift w (blaschkeSeqHInfty u ha)
              (norm_blaschkeSeqHInfty_le_one u ha)).1 z₁‖ := by
  classical
  let B := blaschkeSeqHInfty u ha
  have hB_norm : ‖B‖ ≤ 1 := norm_blaschkeSeqHInfty_le_one u ha
  let Bw := frostmanShift w B hB_norm
  have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr hw
  have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
  have hlog_pos : 0 < -2 * Real.log ‖w.1‖ := by
    have := Real.log_neg hw_pos hw_lt; linarith
  have h1w2_pos : 0 < 1 - ‖w.1‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw_lt
  -- Pairwise gap Δ ∈ (0, 2] between distinct vertices ζ i
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  obtain ⟨Δ, hΔ_pos, hΔ_le2, hΔ_gap⟩ :
      ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 2 ∧ ∀ i j : Fin m, i ≠ j → Δ ≤ ‖ζ i - ζ j‖ := by
    by_cases hne : pairs.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := pairs.exists_min_image (fun p ↦ ‖ζ p.1 - ζ p.2‖) hne
      have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      refine ⟨‖ζ p₀.1 - ζ p₀.2‖, norm_sub_pos_iff.mpr fun h ↦ hp₀_ne (hζ_inj h),
        (norm_sub_le _ _).trans (by rw [hζ p₀.1, hζ p₀.2]; norm_num), fun i j hij ↦ ?_⟩
      exact hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · refine ⟨2, by norm_num, le_rfl, fun i j hij ↦
        False.elim (hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)⟩
  set δ₀ : ℝ := min (1 / 10) (Δ / 20)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set C₁ : ℝ := 2 * (128 * A ^ 2) ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  set lam : ℝ := min (1 / 2) ((1 - ‖w.1‖ ^ 2) / (2 * C₁ * (-2 * Real.log ‖w.1‖)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_le : lam ≤ 1 / 2 := min_le_left _ _
  have hlam_prod : C₁ * lam * (-2 * Real.log ‖w.1‖) ≤ (1 - ‖w.1‖ ^ 2) / 2 := by
    have h1 := min_le_right (1 / 2) ((1 - ‖w.1‖ ^ 2) / (2 * C₁ * (-2 * Real.log ‖w.1‖)))
    calc C₁ * lam * (-2 * Real.log ‖w.1‖)
        ≤ C₁ * ((1 - ‖w.1‖ ^ 2) / (2 * C₁ * (-2 * Real.log ‖w.1‖))) * (-2 * Real.log ‖w.1‖) := by
          gcongr
      _ = (1 - ‖w.1‖ ^ 2) / 2 := by
        field_simp [hC₁_pos.ne', hlog_pos.ne', (Real.log_neg hw_pos hw_lt).ne]
  set η_int : ℝ := (1 - (1 - δ₀) ^ 2) * (1 - ‖a 0‖ ^ 2) / 4
  have hη_int_pos : 0 < η_int := by
    have ha0 : 0 < 1 - ‖a 0‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha.1 0))
    have h1 : 0 < 1 - (1 - δ₀) ^ 2 := by nlinarith
    positivity
  set η₀ : ℝ := min η_int (lam / 25)
  have hη₀_pos : 0 < η₀ := lt_min hη_int_pos (by positivity)
  have hη₀_lt1 : η₀ < 1 := (min_le_right _ _).trans_lt (by linarith)
  set r₀ : ℝ := Real.sqrt (1 - η₀)
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.mpr (by linarith),
    (Real.sqrt_lt' one_pos).mpr (by linarith)⟩
  set c_bdry : ℝ := (Real.sqrt ((1 + ‖w.1‖ ^ 2) / 2) - ‖w.1‖) / 2
  have hc_bdry_pos : 0 < c_bdry := by
    have hlt : ‖w.1‖ < Real.sqrt ((1 + ‖w.1‖ ^ 2) / 2) :=
      calc ‖w.1‖ = Real.sqrt (‖w.1‖ ^ 2) := (Real.sqrt_sq hw_pos.le).symm
        _ < Real.sqrt ((1 + ‖w.1‖ ^ 2) / 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    dsimp [c_bdry]; linarith
  set c₀ : ℝ := min ‖w.1‖ c_bdry
  have hc₀_pos : 0 < c₀ := lt_min hw_pos hc_bdry_pos
  refine ⟨r₀, hr₀_mem, c₀, hc₀_pos, fun z₀ hz₀_zero ↦ ?_⟩
  have hBz₀ : B.1 z₀ = w.1 := by
    rw [coe_frostmanShift_apply] at hz₀_zero
    have hden : 1 - starRingEnd ℂ w.1 * B.1 z₀ ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        ((BoundedContinuousFunction.norm_coe_le_norm B.1 z₀).trans hB_norm) hw_lt
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz₀_zero).resolve_right hden)
  by_cases hint : ‖z₀.1‖ ≤ 1 - δ₀
  · -- Interior case: jump directly to z₁ = a 0 where B(a 0) = 0 and |Bw(a 0)| = |w|
    let z₁ : ball (0 : ℂ) 1 := ⟨a 0, ha.1 0⟩
    refine ⟨z₁, ?_, ?_⟩
    · have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp z₀.2).le (mem_ball_zero_iff.mp z₁.2)
      have hden_le2 : ‖1 - starRingEnd ℂ z₁.1 * z₀.1‖ ≤ 2 :=
        (norm_sub_le (1 : ℂ) _).trans (by
          rw [norm_one, norm_mul, norm_conj]
          have h1 : ‖z₁.1‖ ≤ 1 := (mem_ball_zero_iff.mp z₁.2).le
          have h2 : ‖z₀.1‖ ≤ 1 := (mem_ball_zero_iff.mp z₀.2).le
          nlinarith [norm_nonneg z₁.1, norm_nonneg z₀.1])
      have h1_sub_ge : η₀ ≤ 1 - TauCeti.pseudoHyperbolicExpr z₀.1 z₁.1 ^ 2 := by
        rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
          one_sub_div (pow_ne_zero 2 hden_pos.ne'),
          TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
        have h1z₀ : 1 - (1 - δ₀) ^ 2 ≤ 1 - ‖z₀.1‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg z₀.1) hint 2; linarith
        have ha0_nn : 0 ≤ 1 - ‖a 0‖ ^ 2 :=
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha.1 0))).le
        have hnum : (1 - (1 - δ₀) ^ 2) * (1 - ‖a 0‖ ^ 2) ≤ (1 - ‖z₀.1‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1z₀ ha0_nn
        have hden_sq : ‖1 - starRingEnd ℂ z₁.1 * z₀.1‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg (1 - starRingEnd ℂ z₁.1 * z₀.1)]
        refine (min_le_left _ _).trans ?_
        calc η_int = (1 - (1 - δ₀) ^ 2) * (1 - ‖a 0‖ ^ 2) / 4 := rfl
          _ ≤ (1 - ‖z₀.1‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) / 4 :=
              div_le_div_of_nonneg_right hnum (by norm_num)
          _ ≤ (1 - ‖z₀.1‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) / ‖1 - starRingEnd ℂ z₁.1 * z₀.1‖ ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg (by nlinarith) ha0_nn)
                (pow_pos hden_pos 2) hden_sq
      rw [← sq_le_sq₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hr₀_mem.1.le,
        Real.sq_sqrt (by linarith)]
      linarith
    · have hBz₁ : B.1 z₁ = 0 := (coe_blaschkeSeqHInfty_eq_zero_iff u ha z₁).mpr ⟨0, rfl⟩
      have hBw_val : Bw.1 z₁ = -w.1 := by
        dsimp [Bw]; rw [coe_frostmanShift_apply, hBz₁]; simp
      rw [hBw_val, norm_neg]
      exact min_le_left _ _
  · -- Boundary case: apply exists_boundary_shift and compare Blaschke defect series
    push Not at hint
    set d : ℝ := 1 - ‖z₀.1‖
    have hd_pos : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp z₀.2)
    have hd_small : 1 - ‖z₀.1‖ < min (1 / 10) (Δ / 20) := by dsimp [δ₀] at hint; linarith
    obtain ⟨z₁_val, hz₁_ball, hz₁_norm, hz₁_diff, hz₁_away⟩ :=
      exists_boundary_shift hζ hΔ_le2 hΔ_gap hlam_pos hlam_le z₀.2 hd_small
    let z₁ : ball (0 : ℂ) 1 := ⟨z₁_val, hz₁_ball⟩
    refine ⟨z₁, ?_, ?_⟩
    · -- Pseudo-hyperbolic distance bound: 1 - ρ(z₀, z₁)² ≥ lam/25 ≥ η₀
      have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp z₀.2).le (mem_ball_zero_iff.mp z₁.2)
      have hden_le : ‖1 - starRingEnd ℂ z₁.1 * z₀.1‖ ≤ 5 * d := by
        have heq : 1 - starRingEnd ℂ z₁.1 * z₀.1 =
            (1 - starRingEnd ℂ z₀.1 * z₀.1) + starRingEnd ℂ (z₀.1 - z₁.1) * z₀.1 := by
          rw [map_sub]; ring
        rw [heq]
        refine (norm_add_le _ _).trans ?_
        rw [TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one (mem_ball_zero_iff.mp z₀.2).le,
          norm_mul, norm_conj, norm_sub_rev]
        have h1 : 1 - ‖z₀.1‖ ^ 2 ≤ 2 * d := by
          have hid : 2 * d - (1 - ‖z₀.1‖ ^ 2) = (1 - ‖z₀.1‖) ^ 2 := by dsimp [d]; ring
          linarith only [hid, sq_nonneg (1 - ‖z₀.1‖)]
        have h2 : ‖z₁.1 - z₀.1‖ * ‖z₀.1‖ ≤ 3 * d :=
          (mul_le_of_le_one_right (norm_nonneg _)
            (mem_ball_zero_iff.mp z₀.2).le).trans hz₁_diff
        linarith only [h1, h2]
      have h1_sub_ge : η₀ ≤ 1 - TauCeti.pseudoHyperbolicExpr z₀.1 z₁.1 ^ 2 := by
        rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
          one_sub_div (pow_ne_zero 2 hden_pos.ne'),
          TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
        have hnum : lam * d ^ 2 ≤ (1 - ‖z₀.1‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) := by
          have hd_eq : d = 1 - ‖z₀.1‖ := rfl
          have h1 : d ≤ 1 - ‖z₀.1‖ ^ 2 := by nlinarith only [hd_eq, norm_nonneg z₀.1, hd_pos]
          have hld_lt1 : lam * d < 1 := by
            have hd_le1 : d ≤ 1 := by linarith only [hd_eq, norm_nonneg z₀.1]
            nlinarith only [hlam_pos, hlam_le, hd_pos, hd_le1]
          have h2 : lam * d ≤ 1 - ‖z₁.1‖ ^ 2 := by
            have hzn : ‖z₁.1‖ = 1 - lam * d := hz₁_norm
            have hid : 1 - (1 - lam * d) ^ 2 = (lam * d) * (2 - lam * d) := by ring
            rw [hzn, hid]
            exact le_mul_of_one_le_right (mul_nonneg hlam_pos.le hd_pos.le)
              (by linarith only [hld_lt1])
          calc lam * d ^ 2 = d * (lam * d) := by ring
            _ ≤ (1 - ‖z₀.1‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) :=
              mul_le_mul h1 h2 (by positivity) (by linarith only [h1, hd_pos])
        have hden_sq : ‖1 - starRingEnd ℂ z₁.1 * z₀.1‖ ^ 2 ≤ (5 * d) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hden_le 2
        refine (min_le_right _ _).trans ?_
        calc lam / 25 = (lam * d ^ 2) / (5 * d) ^ 2 := by field_simp [hd_pos.ne']; ring
          _ ≤ (1 - ‖z₀.1‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) / (5 * d) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (1 - ‖z₀.1‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) / ‖1 - starRingEnd ℂ z₁.1 * z₀.1‖ ^ 2 :=
              div_le_div_of_nonneg_left (le_trans (by positivity) hnum)
                (pow_pos hden_pos 2) hden_sq
      rw [← sq_le_sq₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hr₀_mem.1.le,
        Real.sq_sqrt (by linarith only [hη₀_lt1])]
      linarith only [h1_sub_ge]
    · -- Lower bound on ‖Bw z₁‖ via termwise comparison of Blaschke defect series
      have hterm : ∀ k : ℕ, 1 - ‖normalizedBlaschkeFactor (a k) z₁.1‖ ^ 2 ≤
          C₁ * lam * (1 - ‖normalizedBlaschkeFactor (a k) z₀.1‖ ^ 2) := fun k ↦ by
        obtain ⟨i, hi⟩ := hcov k
        rw [one_sub_sq_norm_normalizedBlaschkeFactor (ha.1 k) z₁.2,
          one_sub_sq_norm_normalizedBlaschkeFactor (ha.1 k) z₀.2]
        have hden1 := norm_one_sub_conj_mul_ge_of_mem_stolzAngle hA (hζ i) hi z₁.2
        have hden0 := norm_one_sub_conj_mul_le_add (hζ i) (a := a k) z₀.2
        have hden_cmp : (1 / (128 * A ^ 2)) * ‖1 - starRingEnd ℂ (a k) * z₀.1‖ ≤
            ‖1 - starRingEnd ℂ (a k) * z₁.1‖ := by
          have hsum_cmp : (1 / 4 : ℝ) * (‖ζ i - a k‖ + ‖ζ i - z₀.1‖) ≤
              ‖ζ i - a k‖ + ‖ζ i - z₁.1‖ := by
            have haway := hz₁_away i
            linarith only [haway, norm_nonneg (ζ i - a k)]
          calc (1 / (128 * A ^ 2)) * ‖1 - starRingEnd ℂ (a k) * z₀.1‖
              ≤ (1 / (128 * A ^ 2)) * (‖ζ i - a k‖ + ‖ζ i - z₀.1‖) :=
                mul_le_mul_of_nonneg_left hden0 (by positivity)
            _ = (1 / (32 * A ^ 2)) * ((1 / 4 : ℝ) * (‖ζ i - a k‖ + ‖ζ i - z₀.1‖)) := by ring
            _ ≤ (1 / (32 * A ^ 2)) * (‖ζ i - a k‖ + ‖ζ i - z₁.1‖) :=
                mul_le_mul_of_nonneg_left hsum_cmp (by positivity)
            _ ≤ ‖1 - starRingEnd ℂ (a k) * z₁.1‖ := hden1
        have h1z_cmp : 1 - ‖z₁.1‖ ^ 2 ≤ 2 * lam * (1 - ‖z₀.1‖ ^ 2) := by
          have hd_eq : d = 1 - ‖z₀.1‖ := rfl
          have h1 : 1 - ‖z₁.1‖ ^ 2 ≤ 2 * lam * d := by
            have hzn : ‖z₁.1‖ = 1 - lam * d := hz₁_norm
            have hsq : 0 ≤ (lam * d) ^ 2 := sq_nonneg _
            have hid : 1 - (1 - lam * d) ^ 2 = 2 * lam * d - (lam * d) ^ 2 := by ring
            rw [hzn]; linarith only [hid, hsq]
          have h2 : d ≤ 1 - ‖z₀.1‖ ^ 2 := by nlinarith only [hd_eq, norm_nonneg z₀.1, hd_pos]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have h1a_nn : 0 ≤ 1 - ‖a k‖ ^ 2 :=
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha.1 k))).le
        have h1z₀_nn : 0 ≤ 1 - ‖z₀.1‖ ^ 2 :=
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp z₀.2)).le
        have hden0_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp z₀.2).le (mem_ball_zero_iff.mp (ha.1 k))
        have hden_sq : ((1 / (128 * A ^ 2)) * ‖1 - starRingEnd ℂ (a k) * z₀.1‖) ^ 2 ≤
            ‖1 - starRingEnd ℂ (a k) * z₁.1‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hden_cmp 2
        calc (1 - ‖a k‖ ^ 2) * (1 - ‖z₁.1‖ ^ 2) / ‖1 - starRingEnd ℂ (a k) * z₁.1‖ ^ 2
            ≤ (1 - ‖a k‖ ^ 2) * (2 * lam * (1 - ‖z₀.1‖ ^ 2)) /
                ((1 / (128 * A ^ 2)) * ‖1 - starRingEnd ℂ (a k) * z₀.1‖) ^ 2 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1z_cmp h1a_nn)
                (by positivity) hden_sq
          _ = C₁ * lam * ((1 - ‖a k‖ ^ 2) * (1 - ‖z₀.1‖ ^ 2) /
                ‖1 - starRingEnd ℂ (a k) * z₀.1‖ ^ 2) := by
              dsimp [C₁]; field_simp [hden0_pos.ne', (by positivity : A ≠ 0)]
      have htsum_le : ∑' k : ℕ, (1 - ‖normalizedBlaschkeFactor (a k) z₁.1‖ ^ 2) ≤
          (1 - ‖w.1‖ ^ 2) / 2 := by
        have h1 := Summable.tsum_le_tsum hterm
          (summable_one_sub_sq_norm_normalizedBlaschkeFactor ha z₁.2)
          ((summable_one_sub_sq_norm_normalizedBlaschkeFactor ha z₀.2).mul_left (C₁ * lam))
        rw [tsum_mul_left] at h1
        have h2 := tsum_one_sub_sq_norm_le_two_neg_log_norm u ha z₀.2 (by
          change B.1 z₀ ≠ 0; rw [hBz₀]; exact hw)
        have h3 : ‖blaschkeSeqMap u a z₀.1‖ = ‖w.1‖ := by
          change ‖B.1 z₀‖ = ‖w.1‖; rw [hBz₀]
        rw [h3] at h2
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hlam_prod)
      have hBz₁_sq : (1 + ‖w.1‖ ^ 2) / 2 ≤ ‖B.1 z₁‖ ^ 2 := by
        have hlow := one_sub_tsum_le_sq_norm_blaschkeSeqMap u ha z₁.2
        change 1 - _ ≤ ‖B.1 z₁‖ ^ 2 at hlow
        linarith
      have hBz₁_ge : Real.sqrt ((1 + ‖w.1‖ ^ 2) / 2) ≤ ‖B.1 z₁‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (B.1 z₁))]
        exact Real.sqrt_le_sqrt hBz₁_sq
      have hBw_ge : c_bdry ≤ ‖Bw.1 z₁‖ := by
        dsimp [Bw]
        rw [coe_frostmanShift_apply, norm_div]
        have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          ((BoundedContinuousFunction.norm_coe_le_norm B.1 z₁).trans hB_norm) hw_lt
        have hden_le2 : ‖1 - starRingEnd ℂ w.1 * B.1 z₁‖ ≤ 2 :=
          (norm_sub_le (1 : ℂ) _).trans (by
            rw [norm_one, norm_mul, norm_conj]
            have hBz₁_le1 := (BoundedContinuousFunction.norm_coe_le_norm B.1 z₁).trans hB_norm
            nlinarith [norm_nonneg w.1, norm_nonneg (B.1 z₁)])
        have hnum_ge : Real.sqrt ((1 + ‖w.1‖ ^ 2) / 2) - ‖w.1‖ ≤ ‖B.1 z₁ - w.1‖ :=
          (sub_le_sub_right hBz₁_ge ‖w.1‖).trans (norm_sub_norm_le (B.1 z₁) w.1)
        calc c_bdry = (Real.sqrt ((1 + ‖w.1‖ ^ 2) / 2) - ‖w.1‖) / 2 := rfl
          _ ≤ ‖B.1 z₁ - w.1‖ / 2 := div_le_div_of_nonneg_right hnum_ge (by norm_num)
          _ ≤ ‖B.1 z₁ - w.1‖ / ‖1 - starRingEnd ℂ w.1 * B.1 z₁‖ :=
              div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le2
      exact (min_le_right _ _).trans hBw_ge

end NearbyNonSmallness

section GreedyDecomposition

private lemma greedyStep_exists {D : ℕ} (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (hdeg : ∀ k : ℕ, ∃ s : Finset ℕ, s.card ≤ D ∧ ∀ j, adj j k → j ∈ s)
    (n : ℕ) (f : Fin n → Fin (D + 1)) :
    ∃ c : Fin (D + 1), c ∈ Finset.univ \
      ((Finset.univ.filter (fun j : Fin n ↦ adj j.1 n)).image f) := by
  obtain ⟨s, hs_card, hs_cov⟩ := hdeg n
  set F : Finset (Fin (D + 1)) :=
    (Finset.univ.filter (fun j : Fin n ↦ adj j.1 n)).image f
  have hcard_flt : (Finset.univ.filter (fun j : Fin n ↦ adj j.1 n)).card ≤ s.card := by
    have hsub : (Finset.univ.filter (fun j : Fin n ↦ adj j.1 n)).image Fin.val ⊆ s := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact hs_cov j.1 (Finset.mem_filter.mp hj).2
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    exact Finset.card_le_card hsub
  have hcard_F : F.card < (Finset.univ : Finset (Fin (D + 1))).card := by
    calc F.card ≤ (Finset.univ.filter (fun j : Fin n ↦ adj j.1 n)).card :=
          Finset.card_image_le
      _ ≤ s.card := hcard_flt
      _ ≤ D := hs_card
      _ < D + 1 := Nat.lt_succ_self D
      _ = (Finset.univ : Finset (Fin (D + 1))).card := by simp
  exact Finset.sdiff_nonempty.mpr fun hsub ↦
    not_le_of_gt hcard_F (Finset.card_le_card hsub)

/-- Greedy prefix coloring on `Fin n` for a graph on `ℕ` whose backward neighborhoods have size
at most `D`. -/
private noncomputable def greedyPrefix {D : ℕ} (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (hdeg : ∀ k : ℕ, ∃ s : Finset ℕ, s.card ≤ D ∧ ∀ j, adj j k → j ∈ s) :
    (n : ℕ) → Fin n → Fin (D + 1)
  | 0 => Fin.elim0
  | n + 1 => fun i ↦
      if hi : i.1 < n then greedyPrefix adj hdeg n ⟨i.1, hi⟩
      else (greedyStep_exists adj hdeg n (greedyPrefix adj hdeg n)).choose

private lemma greedyPrefix_eq_of_lt {D : ℕ} {adj : ℕ → ℕ → Prop} [DecidableRel adj]
    (hdeg : ∀ k : ℕ, ∃ s : Finset ℕ, s.card ≤ D ∧ ∀ j, adj j k → j ∈ s)
    {k n : ℕ} (hkn : k < n) :
    greedyPrefix adj hdeg n ⟨k, hkn⟩ = greedyPrefix adj hdeg (k + 1) ⟨k, Nat.lt_succ_self k⟩ := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hkn)
  | succ m ih =>
    by_cases hkm : k < m
    · unfold greedyPrefix
      simp only [hkm, ↓reduceDIte]
      exact ih hkm
    · have hkeq : k = m := by omega
      subst hkeq; rfl

/-- Any symmetric irreflexive graph on `ℕ` with maximum degree at most `D` admits a proper
`(D + 1)`-coloring. -/
private lemma exists_proper_coloring {D : ℕ} {adj : ℕ → ℕ → Prop}
    (hirr : ∀ k, ¬ adj k k) (hsym : ∀ j k, adj j k → adj k j)
    (hdeg : ∀ k : ℕ, ∃ s : Finset ℕ, s.card ≤ D ∧ ∀ j, adj j k → j ∈ s) :
    ∃ c : ℕ → Fin (D + 1), ∀ j k, adj j k → c j ≠ c k := by
  classical
  let c : ℕ → Fin (D + 1) := fun k ↦ greedyPrefix adj hdeg (k + 1) ⟨k, Nat.lt_succ_self k⟩
  have hlt : ∀ {j k : ℕ}, j < k → adj j k → c j ≠ c k := fun {j k} hjk hadj hceq ↦ by
    have hck : c k = (greedyStep_exists adj hdeg k (greedyPrefix adj hdeg k)).choose := by
      change (if hi : k < k then greedyPrefix adj hdeg k ⟨k, hi⟩
        else (greedyStep_exists adj hdeg k (greedyPrefix adj hdeg k)).choose) = _
      simp only [lt_irrefl, ↓reduceDIte]
    have hnotmem : c k ∉ (Finset.univ.filter (fun i : Fin k ↦ adj i.1 k)).image
        (greedyPrefix adj hdeg k) := by
      rw [hck]
      exact (Finset.mem_sdiff.mp
        (greedyStep_exists adj hdeg k (greedyPrefix adj hdeg k)).choose_spec).2
    apply hnotmem
    rw [← hceq]
    refine Finset.mem_image.mpr ⟨⟨j, hjk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, greedyPrefix_eq_of_lt hdeg hjk⟩
  refine ⟨c, fun j k hadj ↦ ?_⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact hlt hjk hadj
  · exact False.elim (hirr j hadj)
  · exact (hlt hkj (hsym j k hadj)).symm

/-- Elementary exponential bound: for $x \in [0, 1/2]$, $\exp(-x) \le \sqrt{1 - x}$. -/
private lemma exp_neg_le_sqrt_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x) ≤ Real.sqrt (1 - x) := by
  rw [← sq_le_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  have h1 : (Real.exp (-x)) ^ 2 = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  rw [h1, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  calc (1 : ℝ) ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    _ ≤ (1 - x) * Real.exp (2 * x) := mul_le_mul_of_nonneg_left hexp (by linarith)
    _ = Real.exp (2 * x) * (1 - x) := mul_comm _ _

/-- Unimodular phase relating `normalizedBlaschkeFactor a` and `blaschkeFactor a`. -/
private noncomputable def blaschkePhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr (by
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    rw [norm_neg, norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne'])⟩

private lemma normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor (a w : ℂ) :
    normalizedBlaschkeFactor a w = (blaschkePhase a : ℂ) * blaschkeFactor a w := by
  by_cases ha0 : a = 0
  · subst ha0; simp [normalizedBlaschkeFactor_def, blaschkePhase, blaschkeFactor_def]
  · rw [normalizedBlaschkeFactor_def, blaschkeFactor_def]
    simp only [ha0, ↓reduceIte]
    have hph : (blaschkePhase a : ℂ) = -(starRingEnd ℂ a / (‖a‖ : ℂ)) := by
      simp [blaschkePhase, ha0]
    rw [hph]; ring

private lemma coe_list_prod_apply (L : List (HInftyBanachAlg (ball (0 : ℂ) 1)))
    (w : ball (0 : ℂ) 1) : L.prod.1 w = (L.map fun f ↦ f.1 w).prod := by
  induction L with
  | nil => rfl
  | cons f fs ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    change f.1 w * fs.prod.1 w = f.1 w * (fs.map fun g ↦ g.1 w).prod
    rw [ih]

/-- **Carleson-sum decomposition**: if $z : \mathbb{N} \to \mathbb{C}$ is a Blaschke sequence with
a uniform zero-sum bound $\sum'_j (1 - \rho_{\mathrm{ph}}(z_j, z_k)^2) \le M$ for every $k$, then
`blaschkeSeqHInfty u₀ hz` belongs to the Carleson–Newman Blaschke class $\mathcal{F}$. -/
private lemma isCarlesonNewmanBlaschke_of_zero_sum_bound (u₀ : Circle) {z : ℕ → ℂ}
    (hz : IsBlaschkeSeq z) {M : ℝ}
    (hbound : ∀ k : ℕ, ∑' j : ℕ, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) ≤ M) :
    IsCarlesonNewmanBlaschke (blaschkeSeqHInfty u₀ hz) := by
  classical
  have hsum_k : ∀ k : ℕ, Summable (fun j : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) :=
    fun k ↦ by
      have h := summable_one_sub_sq_norm_normalizedBlaschkeFactor hz (hz.1 k)
      refine h.congr fun j ↦ ?_
      rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr, TauCeti.pseudoHyperbolicExpr_comm]
  have hterm_nn : ∀ j k : ℕ, 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2 := fun j k ↦ by
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz.1 j) (hz.1 k)
    nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k)]
  let adj : ℕ → ℕ → Prop := fun j k ↦
    j ≠ k ∧ (1 / 2 : ℝ) < 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2
  have hirr : ∀ k, ¬ adj k k := fun k h ↦ h.1 rfl
  have hsym : ∀ j k, adj j k → adj k j := fun j k ⟨hne, hlt⟩ ↦
    ⟨hne.symm, by rwa [TauCeti.pseudoHyperbolicExpr_comm]⟩
  set D : ℕ := Nat.floor (2 * M)
  have hdeg : ∀ k : ℕ, ∃ s : Finset ℕ, s.card ≤ D ∧ ∀ j, adj j k → j ∈ s := fun k ↦ by
    have hfin : {j : ℕ | adj j k}.Finite := by
      have htend := (hsum_k k).tendsto_cofinite_zero
      have hev := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      exact (Filter.mem_cofinite.mp hev).subset fun j hj ↦ not_lt.mpr hj.2.le
    refine ⟨hfin.toFinset, ?_, fun j hj ↦ hfin.mem_toFinset.mpr hj⟩
    refine Nat.le_floor ?_
    have hsum_ge : (hfin.toFinset.card : ℝ) * (1 / 2 : ℝ) ≤
        ∑ j ∈ hfin.toFinset, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) := by
      calc (hfin.toFinset.card : ℝ) * (1 / 2 : ℝ)
          = ∑ _j ∈ hfin.toFinset, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ j ∈ hfin.toFinset, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) :=
            Finset.sum_le_sum fun j hj ↦ (hfin.mem_toFinset.mp hj).2.le
    have hsum_le := ((hsum_k k).sum_le_tsum hfin.toFinset fun j _ ↦ hterm_nn j k).trans (hbound k)
    linarith
  obtain ⟨c, hc⟩ := exists_proper_coloring hirr hsym hdeg
  have hsep_col : ∀ {j k : ℕ}, j ≠ k → c j = c k →
      1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2 ≤ 1 / 2 := fun {j k} hne hceq ↦ by
    by_contra! hgt
    exact hc j k ⟨hne, hgt⟩ hceq
  let S : Fin (D + 1) → Set ℕ := fun r ↦ {k : ℕ | c k = r}
  -- Build an interpolating Blaschke factor for each color class S r
  have hfactor : ∀ r : Fin (D + 1), ∃ B : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInterpolatingBlaschkeElement B ∧
        ∀ w : ball (0 : ℂ) 1,
          B.1 w = ∏' k : S r, normalizedBlaschkeFactor (z k.1) w.1 := fun r ↦ by
    by_cases hfin : (S r).Finite
    · let F : Finset ℕ := hfin.toFinset
      have hinj_F : Set.InjOn z (F : Set ℕ) := fun j hj k hk hzeq ↦ by
        by_contra hne
        have hjr : c j = r := hfin.mem_toFinset.mp hj
        have hkr : c k = r := hfin.mem_toFinset.mp hk
        have hle := hsep_col hne (hjr.trans hkr.symm)
        rw [hzeq, TauCeti.pseudoHyperbolicExpr_self] at hle
        norm_num at hle
      let s : Finset ℂ := F.image z
      have hs_lt : ∀ a ∈ s.val, ‖a‖ < 1 := fun a ha ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
        exact mem_ball_zero_iff.mp (hz.1 k)
      let u_r : Circle := ∏ a ∈ s, blaschkePhase a
      refine ⟨finiteBlaschkeHInfty u_r hs_lt,
        isInterpolatingBlaschkeElement_finiteBlaschkeHInfty u_r s hs_lt, fun w ↦ ?_⟩
      rw [coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def]
      have hprod_u : (u_r : ℂ) = ∏ a ∈ s, (blaschkePhase a : ℂ) :=
        map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) blaschkePhase s
      rw [hprod_u]
      change (∏ a ∈ s, (blaschkePhase a : ℂ)) * (∏ a ∈ s, blaschkeFactor a w.1) = _
      rw [← Finset.prod_mul_distrib]
      have hnorm_eq : ∏ a ∈ s, (blaschkePhase a : ℂ) * blaschkeFactor a w.1 =
          ∏ a ∈ s, normalizedBlaschkeFactor a w.1 :=
        Finset.prod_congr rfl fun a _ ↦
          (normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor a w.1).symm
      rw [hnorm_eq, Finset.prod_image hinj_F]
      rw [tprod_eq_prod (s := hfin.fintype.elems)
        (fun k hk ↦ False.elim (hk (hfin.fintype.complete k)))]
      symm
      refine Finset.prod_bij (fun (k : S r) _ ↦ k.1)
        (fun k _ ↦ hfin.mem_toFinset.mpr k.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, hfin.mem_toFinset.mp hk⟩, hfin.fintype.complete _, rfl⟩)
        (fun _ _ ↦ rfl)
    · have hinf : Infinite (S r) := Set.infinite_coe_iff.mpr hfin
      obtain ⟨e⟩ : Nonempty (S r ≃ ℕ) :=
        @nonempty_equiv_of_countable (S r) ℕ inferInstance hinf _ _
      let y : ℕ → ℂ := fun n ↦ z (e.symm n).1
      have hy_ball : ∀ n, y n ∈ ball (0 : ℂ) 1 := fun n ↦ hz.1 (e.symm n).1
      have hy_inj_idx : Function.Injective (fun n : ℕ ↦ (e.symm n).1) :=
        Subtype.val_injective.comp e.symm.injective
      have hy_bl : IsBlaschkeSeq y :=
        ⟨hy_ball, hz.2.comp_injective hy_inj_idx⟩
      have hy_sep : IsUniformlySeparatedSeq y := by
        refine ⟨hy_ball, Real.exp (-M), Real.exp_pos (-M), fun n ↦ ?_⟩
        have hy_sub_bl : IsBlaschkeSeq (fun m : {m : ℕ // m ≠ n} ↦ y m.1) :=
          ⟨fun m ↦ hy_bl.1 m.1, hy_bl.2.subtype _⟩
        have hm_sub : Multipliable
            (fun m : {m : ℕ // m ≠ n} ↦ normalizedBlaschkeFactor (y m.1) (y n)) :=
          multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq hy_sub_bl (hy_ball n)
        have hm_norm : Multipliable
            (fun m : {m : ℕ // m ≠ n} ↦ TauCeti.pseudoHyperbolicExpr (y m.1) (y n)) := by
          have hnorm_hasProd : HasProd
              (fun m : {m : ℕ // m ≠ n} ↦ ‖normalizedBlaschkeFactor (y m.1) (y n)‖)
              ‖∏' m : {m : ℕ // m ≠ n}, normalizedBlaschkeFactor (y m.1) (y n)‖ := by
            simpa only [HasProd, Function.comp_def, norm_prod] using
              continuous_norm.continuousAt.tendsto.comp hm_sub.hasProd
          refine hnorm_hasProd.multipliable.congr fun m ↦ ?_
          rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
            TauCeti.pseudoHyperbolicExpr_comm]
        refine ⟨hm_norm, ge_of_tendsto hm_norm.hasProd (Eventually.of_forall fun t ↦ ?_)⟩
        set k₀ : ℕ := (e.symm n).1
        have hterm_ge : ∀ m ∈ t,
            Real.exp (-(1 - TauCeti.pseudoHyperbolicExpr (y m.1) (y n) ^ 2)) ≤
              TauCeti.pseudoHyperbolicExpr (y m.1) (y n) := fun m _ ↦ by
          have hne_idx : (e.symm m.1).1 ≠ k₀ := fun h ↦ m.2 (hy_inj_idx h)
          have hceq : c (e.symm m.1).1 = c k₀ :=
            (e.symm m.1).2.trans (e.symm n).2.symm
          have hle_half := hsep_col hne_idx hceq
          have hnn := hterm_nn (e.symm m.1).1 k₀
          have h1 := exp_neg_le_sqrt_one_sub hnn hle_half
          rwa [sub_sub_cancel, Real.sqrt_sq (TauCeti.pseudoHyperbolicExpr_nonneg _ _)] at h1
        have hsum_t : ∑ m ∈ t, (1 - TauCeti.pseudoHyperbolicExpr (y m.1) (y n) ^ 2) ≤ M := by
          let img : Finset ℕ := t.image fun m ↦ (e.symm m.1).1
          have hinj_t : Set.InjOn (fun m : {m : ℕ // m ≠ n} ↦ (e.symm m.1).1) (t : Set _) :=
            fun m₁ _ m₂ _ h ↦ Subtype.ext (hy_inj_idx h)
          have heq_sum : ∑ m ∈ t, (1 - TauCeti.pseudoHyperbolicExpr (y m.1) (y n) ^ 2) =
              ∑ j ∈ img, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k₀) ^ 2) := by
            rw [Finset.sum_image hinj_t]
          rw [heq_sum]
          exact ((hsum_k k₀).sum_le_tsum img fun j _ ↦ hterm_nn j k₀).trans (hbound k₀)
        calc Real.exp (-M)
            ≤ Real.exp (-(∑ m ∈ t, (1 - TauCeti.pseudoHyperbolicExpr (y m.1) (y n) ^ 2))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = ∏ m ∈ t, Real.exp (-(1 - TauCeti.pseudoHyperbolicExpr (y m.1) (y n) ^ 2)) := by
              rw [← Finset.sum_neg_distrib, Real.exp_sum]
          _ ≤ ∏ m ∈ t, TauCeti.pseudoHyperbolicExpr (y m.1) (y n) :=
              Finset.prod_le_prod₀ (fun m _ ↦ (Real.exp_pos _).le) hterm_ge
      refine ⟨blaschkeSeqHInfty 1 hy_sep.isBlaschkeSeq, Or.inr ⟨1, y, hy_sep, rfl⟩, fun w ↦ ?_⟩
      rw [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul]
      exact Equiv.tprod_eq e.symm (fun k : S r ↦ normalizedBlaschkeFactor (z k.1) w.1)
  choose B hB_interp hB_eq using hfactor
  let L : List (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
    algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u₀ : ℂ) :: List.ofFn B
  refine ⟨L, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb_tl
    · exact isInterpolatingBlaschkeElement_algebraMap u₀
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hb_tl
      exact hB_interp r
  · apply Subtype.ext; ext w
    rw [coe_list_prod_apply, List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn]
    have hu₀ : (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u₀ : ℂ)).1 w = (u₀ : ℂ) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hu₀, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def]
    congr 1
    simp only [Function.comp_apply, hB_eq]
    have hdisj : ((Finset.univ : Finset (Fin (D + 1))) : Set (Fin (D + 1))).Pairwise
        (Function.onFun Disjoint S) :=
      fun r₁ _ r₂ _ hne ↦ Set.disjoint_left.mpr fun k hk1 hk2 ↦ hne (hk1.symm.trans hk2)
    have hpart := Multipliable.tprod_finset_bUnion_disjoint
      (f := fun k : ℕ ↦ normalizedBlaschkeFactor (z k) w.1) hdisj
      (fun r _ ↦ multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq
        ⟨fun k : S r ↦ hz.1 k.1, hz.2.subtype _⟩ w.2)
    rw [← hpart]
    have huniv : (⋃ r ∈ (Finset.univ : Finset (Fin (D + 1))), S r) = Set.univ := by
      ext k
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
      exact ⟨c k, rfl⟩
    let eqv : ℕ ≃ ↥(⋃ r ∈ (Finset.univ : Finset (Fin (D + 1))), S r) :=
      { toFun := fun k ↦ ⟨k, huniv ▸ Set.mem_univ k⟩
        invFun := fun k ↦ k.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact Equiv.tprod_eq eqv
      (fun k : ↥(⋃ r ∈ (Finset.univ : Finset (Fin (D + 1))), S r) ↦
        normalizedBlaschkeFactor (z k.1) w.1)

end GreedyDecomposition

section MainProof

/-- Complete proof under standard Lean axioms of the Mortini–Nicolau Stolz-angle Frostman shift
theorem
(`Complex.mortiniNicolau_stolzFrostman_cnbp`). -/
theorem mortiniNicolau_stolzFrostman_cnbp_proof (B : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hB : IsBlaschkeElement B) (hS : HasZerosInFiniteStolzUnion B)
    (w : ball (0 : ℂ) 1) (hw : w.1 ≠ 0) :
    IsCarlesonNewmanBlaschke (frostmanShift w B hB.norm_le_one) := by
  rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, a, ha, rfl⟩
  · exact isCarlesonNewmanBlaschke_frostmanShift_finite u hA w
  · have hzero : ∃ z₀ : ball (0 : ℂ) 1, (blaschkeSeqHInfty u ha).1 z₀ = 0 :=
      ⟨⟨a 0, ha.1 0⟩, (coe_blaschkeSeqHInfty_eq_zero_iff u ha _).mpr ⟨0, rfl⟩⟩
    obtain ⟨m, hm, ζ, A, hζ_inj, hζ, hA, hcov_B⟩ := exists_injective_stolz_cover hS hzero
    have hcov : ∀ k : ℕ, ∃ i : Fin m, a k ∈ stolzAngle (ζ i) A := fun k ↦
      hcov_B ⟨a k, ha.1 k⟩ ((coe_blaschkeSeqHInfty_eq_zero_iff u ha _).mpr ⟨k, rfl⟩)
    have hBw_bl := frostmanShift_isBlaschkeElement_of_stolz u ha hζ_inj hζ hA hcov w hw
    rcases hBw_bl with ⟨u₀, A₀, hA₀, hBw_eq⟩ | ⟨u₀, z, hz, hBw_eq⟩
    · rw [hBw_eq]; exact isCarlesonNewmanBlaschke_finiteBlaschkeHInfty u₀ hA₀
    · obtain ⟨r₀, hr₀, c₀, hc₀_pos, hnearby⟩ :=
        exists_nearby_norm_frostmanShift_ge ha hζ_inj hζ hA hcov w hw
      rw [hBw_eq]
      refine isCarlesonNewmanBlaschke_of_zero_sum_bound u₀ hz
        (M := ((1 + r₀) / (1 - r₀)) * (-2 * Real.log c₀)) fun k ↦ ?_
      have hzk_zero : (frostmanShift w (blaschkeSeqHInfty u ha)
          (norm_blaschkeSeqHInfty_le_one u ha)).1 ⟨z k, hz.1 k⟩ = 0 := by
        rw [hBw_eq]; exact (coe_blaschkeSeqHInfty_eq_zero_iff u₀ hz _).mpr ⟨k, rfl⟩
      obtain ⟨z₁, hdist, hnorm_ge⟩ := hnearby ⟨z k, hz.1 k⟩ hzk_zero
      have hBw_z₁_ne : blaschkeSeqMap u₀ z z₁.1 ≠ 0 := by
        intro h0
        have h1 : ‖(frostmanShift w (blaschkeSeqHInfty u ha)
            (norm_blaschkeSeqHInfty_le_one u ha)).1 z₁‖ = 0 := by
          rw [hBw_eq, coe_blaschkeSeqHInfty_apply, h0, norm_zero]
        linarith
      have hsum_z₁ := tsum_one_sub_sq_norm_le_two_neg_log_norm u₀ hz z₁.2 hBw_z₁_ne
      have hlog_le : -2 * Real.log ‖blaschkeSeqMap u₀ z z₁.1‖ ≤ -2 * Real.log c₀ := by
        have h1 : c₀ ≤ ‖blaschkeSeqMap u₀ z z₁.1‖ := by
          rwa [hBw_eq, coe_blaschkeSeqHInfty_apply] at hnorm_ge
        have h2 := Real.log_le_log hc₀_pos h1
        linarith
      have hsum_k : Summable (fun j : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) := by
        refine (summable_one_sub_sq_norm_normalizedBlaschkeFactor hz (hz.1 k)).congr fun j ↦ ?_
        rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
          TauCeti.pseudoHyperbolicExpr_comm]
      have hsum_1 : Summable (fun j : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr (z j) z₁.1 ^ 2) := by
        refine (summable_one_sub_sq_norm_normalizedBlaschkeFactor hz z₁.2).congr fun j ↦ ?_
        rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
          TauCeti.pseudoHyperbolicExpr_comm]
      have hterm_le : ∀ j : ℕ, 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2 ≤
          ((1 + r₀) / (1 - r₀)) * (1 - TauCeti.pseudoHyperbolicExpr (z j) z₁.1 ^ 2) := fun j ↦
        one_sub_sq_pseudoHyperbolicExpr_le_of_le (hz.1 j) (hz.1 k) z₁.2 hr₀.2 hdist
      have htsum_1_eq : ∑' j : ℕ, (1 - TauCeti.pseudoHyperbolicExpr (z j) z₁.1 ^ 2) =
          ∑' j : ℕ, (1 - ‖normalizedBlaschkeFactor (z j) z₁.1‖ ^ 2) :=
        tsum_congr fun j ↦ by
          rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
            TauCeti.pseudoHyperbolicExpr_comm]
      calc ∑' j : ℕ, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2)
          ≤ ∑' j : ℕ, ((1 + r₀) / (1 - r₀)) * (1 - TauCeti.pseudoHyperbolicExpr (z j) z₁.1 ^ 2) :=
            Summable.tsum_le_tsum hterm_le hsum_k (hsum_1.mul_left _)
        _ = ((1 + r₀) / (1 - r₀)) * ∑' j : ℕ, (1 - TauCeti.pseudoHyperbolicExpr (z j) z₁.1 ^ 2) :=
            tsum_mul_left
        _ ≤ ((1 + r₀) / (1 - r₀)) * (-2 * Real.log c₀) := by
            rw [htsum_1_eq]
            exact mul_le_mul_of_nonneg_left (hsum_z₁.trans hlog_le)
              (div_nonneg (by linarith [hr₀.1]) (by linarith [hr₀.2]))

end MainProof

end Complex
