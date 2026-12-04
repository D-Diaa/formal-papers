module

public import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Vertical-Line Mellin–Dirichlet Identities and Ray Fourier Transforms on $\mathbb{H}$

This module connects completed Dirichlet series $(2\pi / \lambda)^{-s} \Gamma(s) L(s)$ along
vertical lines $\mathrm{Re}(s) = \sigma_0 > 0$ to cusp-type Fourier series
$g(z / \lambda) = \sum_{n=1}^{\infty} a(n) e^{2\pi i n z / \lambda}$ on the upper half-plane
$\mathbb{H}$:

1. **Vertical integrability and exact Mellin–Dirichlet identity**: for any entire function $L$ of
   polynomial vertical growth on closed strips agreeing with an absolutely convergent Dirichlet
   series $\sum_{n=1}^{\infty} a(n) n^{-s}$ on $\mathrm{Re}(s) = \sigma_{\mathrm{conv}} > 0$, the
   completed integrand against $(-i z)^{-s}$ ($z \in \mathbb{H}$) is integrable along every vertical
   line $\mathrm{Re}(s) = \sigma_0 > 0$ (`integrable_completed_vertical`), and Cauchy–Goursat
   contour shifting combined with Cahen–Mellin evaluation yields
   $$\frac{1}{2\pi} \int_{-\infty}^{\infty} \left(\frac{2\pi}{\lambda}\right)^{-(\sigma_0 + it)}
     \Gamma(\sigma_0 + it) L(\sigma_0 + it) (-i z)^{-(\sigma_0 + it)}\,\mathrm{d}t
     = g\!\left(\frac{z}{\lambda}\right)$$
   (`mellin_vertical_dirichlet_eq_fourier`), together with its factored $(-i z)^{-it}$ form
   (`mellin_completed_mul_cpow_neg_I_mul_it`).
2. **Ray and arc Fourier identities**: along rays $z = -e^{\xi - i\varepsilon} \in \mathbb{H}$
   ($0 < \varepsilon < \pi / 2$, $\xi \in \mathbb{R}$), the exponentially weighted restriction lies
   in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ (`integrable_completed_ray`,
   `memLp_two_completed_ray`), and its Fourier transform in $\xi$ evaluates to
   $2\pi e^{\sigma_0 \xi + i \sigma_0 (\pi / 2 - \varepsilon)} g(-e^{\xi - i\varepsilon}/\lambda)$
   (`mellin_completed_ray_fourier`), specializing at $\xi = 0$ to the unit-circle arc identity
   (`mellin_completed_arc_fourier`).

## Main declarations

- `PaperLib.CriticalLineZeros.integrable_completed_vertical`
- `PaperLib.CriticalLineZeros.mellin_vertical_dirichlet_eq_fourier`
- `PaperLib.CriticalLineZeros.mellin_completed_mul_cpow_neg_I_mul_it`
- `PaperLib.CriticalLineZeros.integrable_completed_ray`,
  `PaperLib.CriticalLineZeros.memLp_two_completed_ray`
- `PaperLib.CriticalLineZeros.mellin_completed_ray_fourier`,
  `PaperLib.CriticalLineZeros.mellin_completed_arc_fourier`
- `PaperLib.CriticalLineZeros.mellin_vertical_dirichlet_const_one`
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped Interval UpperHalfPlane

namespace PaperLib.CriticalLineZeros

private lemma integrable_exp_neg_mul_abs' {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ Real.exp (-δ * |t|)) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-δ * |y|)) (Set.Iic 0) volume :=
    (integrableOn_exp_mul_Iic hδ 0).congr_fun
      (fun y hy ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-δ * |y|)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) (p : ℂ) :
    ((r : ℂ) * x) ^ p = (r : ℂ) ^ p * x ^ p := by
  have hrx : (r : ℂ) * x ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hx
  rw [cpow_def_of_ne_zero hrx, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),
    cpow_def_of_ne_zero hx, log_ofReal_mul hr hx, ofReal_log hr.le, add_mul, Complex.exp_add]

private lemma one_add_abs_pow_mul_exp_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (1 + |t|) ^ N * Real.exp (-2 * δ * |t|) ≤
      ((N.factorial : ℝ) * Real.exp δ / δ ^ N) * Real.exp (-δ * |t|) := by
  have hpow := Real.pow_div_factorial_le_exp (δ * (1 + |t|)) (by positivity) N
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N)), mul_pow,
    show δ * (1 + |t|) = δ + δ * |t| by ring, Real.exp_add] at hpow
  have h1 : (1 + |t|) ^ N ≤ ((N.factorial : ℝ) * Real.exp δ / δ ^ N) * Real.exp (δ * |t|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ N)]
    linarith
  calc (1 + |t|) ^ N * Real.exp (-2 * δ * |t|)
      ≤ (((N.factorial : ℝ) * Real.exp δ / δ ^ N) * Real.exp (δ * |t|)) *
          Real.exp (-2 * δ * |t|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ((N.factorial : ℝ) * Real.exp δ / δ ^ N) *
          (Real.exp (δ * |t|) * Real.exp (-2 * δ * |t|)) := by ring
    _ = ((N.factorial : ℝ) * Real.exp δ / δ ^ N) * Real.exp (-δ * |t|) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma differentiableAt_completed_integrand {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    {lam : ℝ} (hlam : 0 < lam) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ
      (fun u : ℂ ↦ ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-u) * Complex.Gamma u * L u * w₀ ^ (-u)) s := by
  have hclam : ((2 * Real.pi / lam : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-u)) s :=
    (differentiable_id.neg.const_cpow (Or.inl hclam)).differentiableAt
  have hd2 : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd4 : DifferentiableAt ℂ (fun u : ℂ ↦ w₀ ^ (-u)) s :=
    (differentiable_id.neg.const_cpow (Or.inl hw₀)).differentiableAt
  exact ((hd1.mul hd2).mul (hL.differentiableAt)).mul hd4

private lemma exists_completed_factor_strip_bound {L : ℂ → ℂ}
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    {lam σ₁ σ₂ : ℝ} (hlam : 0 < lam) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) :
    ∃ C > 0, ∃ N : ℕ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ,
      ‖((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * L ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          C * (1 + |t|) ^ N * Real.exp (-(Real.pi / 2) * |t|) := by
  obtain ⟨M_L, hM_L, B, _hB, hL_bd⟩ := hL_growth σ₁ σ₂ hσ₁₂
  obtain ⟨C_G, hC_G, T₀, hT₀, hGamma⟩ := exists_norm_Gamma_le_on_strip σ₁ σ₂
  have hclam_pos : 0 < 2 * Real.pi / lam := by positivity
  let M_lam : ℝ := max ((2 * Real.pi / lam) ^ (-σ₁)) ((2 * Real.pi / lam) ^ (-σ₂))
  have hM_lam_pos : 0 < M_lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hclam_pos _) (le_max_left _ _)
  have h_lam_bd : ∀ σ ∈ Set.Icc σ₁ σ₂, (2 * Real.pi / lam) ^ (-σ) ≤ M_lam := fun σ hσ ↦ by
    rcases le_total 1 (2 * Real.pi / lam) with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hσ.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hclam_pos h1 (by linarith [hσ.2])).trans
        (le_max_right _ _)
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T₀) T₀) := fun p hp ↦
    ((Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re, natCast_re] at hre
      linarith [hp.1.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * I).continuousAt
          ).continuousWithinAt
  obtain ⟨M_G, hM_G⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_cont
  let N : ℕ := ⌈B + max (σ₂ - 1 / 2) 0⌉₊
  let C : ℝ := M_lam * M_L *
      max C_G ((max M_G 0 + 1) * Real.exp ((Real.pi / 2) * T₀))
  refine ⟨C, by dsimp [C]; positivity, N, fun σ hσ t ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have h_norm_lam : ‖((2 * Real.pi / lam : ℝ) : ℂ) ^ (-s)‖ ≤ M_lam := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hclam_pos, neg_re, hs_re]
    exact h_lam_bd σ hσ
  have h_norm_L : ‖L s‖ ≤ M_L * (1 + |t|) ^ B := by
    simpa [hs_im] using hL_bd s (hs_re ▸ hσ.1) (hs_re ▸ hσ.2)
  rw [norm_mul, norm_mul]
  by_cases ht : T₀ ≤ |t|
  · have ht1 : 1 ≤ |t| := hT₀.trans ht
    have hG := hGamma s ⟨hs_re ▸ hσ.1, hs_re ▸ hσ.2⟩ (hs_im ▸ ht)
    rw [hs_re, hs_im] at hG
    have h_tpow : |t| ^ (σ - 1 / 2) * (1 + |t|) ^ B ≤ (1 + |t|) ^ N := by
      have h1 : |t| ^ (σ - 1 / 2) ≤ (1 + |t|) ^ max (σ₂ - 1 / 2) 0 :=
        (Real.rpow_le_rpow_of_exponent_le ht1
          ((by linarith [hσ.2] : σ - 1 / 2 ≤ σ₂ - 1 / 2).trans (le_max_left _ _))).trans
          (Real.rpow_le_rpow (by positivity) (by linarith) (le_max_right _ _))
      calc |t| ^ (σ - 1 / 2) * (1 + |t|) ^ B
          ≤ (1 + |t|) ^ max (σ₂ - 1 / 2) 0 * (1 + |t|) ^ B :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 + |t|) ^ (B + max (σ₂ - 1 / 2) 0) := by
            rw [← Real.rpow_add (by positivity), add_comm _ B]
        _ ≤ (1 + |t|) ^ (N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil _)
        _ = (1 + |t|) ^ N := Real.rpow_natCast _ _
    calc ‖((2 * Real.pi / lam : ℝ) : ℂ) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖L s‖
        ≤ M_lam * (C_G * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|)) *
            (M_L * (1 + |t|) ^ B) :=
          mul_le_mul (mul_le_mul h_norm_lam hG (norm_nonneg _) hM_lam_pos.le)
            h_norm_L (norm_nonneg _) (by positivity)
      _ = (M_lam * M_L * C_G) * (|t| ^ (σ - 1 / 2) * (1 + |t|) ^ B) *
            Real.exp (-(Real.pi / 2) * |t|) := by ring
      _ ≤ C * (1 + |t|) ^ N * Real.exp (-(Real.pi / 2) * |t|) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ h_tpow (by positivity) (by positivity))
            (Real.exp_pos _).le
          dsimp [C]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · push Not at ht
    have hG_cpt : ‖Complex.Gamma s‖ ≤ max M_G 0 + 1 := by
      have hmem : (σ, t) ∈ Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T₀) T₀ := ⟨hσ, abs_le.mp ht.le⟩
      linarith [hM_G (σ, t) hmem, le_max_left M_G 0]
    have hB_le : (1 + |t|) ^ B ≤ (1 + |t|) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
        ((le_add_of_nonneg_right (le_max_right _ _)).trans (Nat.le_ceil _))
    have hexp_le : 1 ≤ Real.exp ((Real.pi / 2) * T₀) * Real.exp (-(Real.pi / 2) * |t|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [Real.pi_pos, ht.le]
    calc ‖((2 * Real.pi / lam : ℝ) : ℂ) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖L s‖
        ≤ M_lam * (max M_G 0 + 1) * (M_L * (1 + |t|) ^ B) :=
          mul_le_mul (mul_le_mul h_norm_lam hG_cpt (norm_nonneg _) hM_lam_pos.le)
            h_norm_L (norm_nonneg _) (by positivity)
      _ ≤ (M_lam * M_L * (max M_G 0 + 1)) * (1 + |t|) ^ N *
            (Real.exp ((Real.pi / 2) * T₀) * Real.exp (-(Real.pi / 2) * |t|)) := by
          calc M_lam * (max M_G 0 + 1) * (M_L * (1 + |t|) ^ B)
              = (M_lam * M_L * (max M_G 0 + 1)) * (1 + |t|) ^ B * 1 := by ring
            _ ≤ (M_lam * M_L * (max M_G 0 + 1)) * (1 + |t|) ^ N *
                  (Real.exp ((Real.pi / 2) * T₀) * Real.exp (-(Real.pi / 2) * |t|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hB_le (by positivity))
                  hexp_le zero_le_one (by positivity)
      _ ≤ C * (1 + |t|) ^ N * Real.exp (-(Real.pi / 2) * |t|) := by
          rw [show (M_lam * M_L * (max M_G 0 + 1)) * (1 + |t|) ^ N *
              (Real.exp ((Real.pi / 2) * T₀) * Real.exp (-(Real.pi / 2) * |t|)) =
              (M_lam * M_L * ((max M_G 0 + 1) * Real.exp ((Real.pi / 2) * T₀))) *
              (1 + |t|) ^ N * Real.exp (-(Real.pi / 2) * |t|) by ring]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          dsimp [C]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

private lemma exists_completed_integrand_strip_decay {L : ℂ → ℂ}
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    {lam σ₁ σ₂ : ℝ} (hlam : 0 < lam) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (z : ℍ) :
    ∃ δ > 0, ∃ K > 0, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ,
      ‖((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * L ((σ : ℂ) + (t : ℂ) * I) *
        (-I * (z : ℂ)) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ K * Real.exp (-δ * |t|) := by
  obtain ⟨C, hC, N, hfac⟩ := exists_completed_factor_strip_bound hL_growth hlam hσ₁ hσ₁₂
  let w₀ : ℂ := -I * (z : ℂ)
  have hw₀_re : 0 < w₀.re := by simpa [w₀] using z.im_pos
  have hw₀_ne : w₀ ≠ 0 := Complex.ne_zero_of_re_pos hw₀_re
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have harg_lt : |w₀.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₀_re)
  let δ : ℝ := (Real.pi / 2 - |w₀.arg|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M_w : ℝ := max (‖w₀‖ ^ (-σ₁)) (‖w₀‖ ^ (-σ₂))
  have hM_w_pos : 0 < M_w := lt_of_lt_of_le (Real.rpow_pos_of_pos hw₀_pos _) (le_max_left _ _)
  let K : ℝ := C * M_w * ((N.factorial : ℝ) * Real.exp δ / δ ^ N)
  refine ⟨δ, hδ, K, by dsimp [K]; positivity, fun σ hσ t ↦ ?_⟩
  have h_w_rpow : ‖w₀‖ ^ (-σ) ≤ M_w := by
    rcases le_total 1 ‖w₀‖ with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hσ.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hw₀_pos h1 (by linarith [hσ.2])).trans
        (le_max_right _ _)
  have h_w_norm : ‖w₀ ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      M_w * Real.exp ((Real.pi / 2 - 2 * δ) * |t|) := by
    rw [Complex.cpow_def_of_ne_zero hw₀_ne, Complex.norm_exp,
      show (Complex.log w₀ * -((σ : ℂ) + (t : ℂ) * I)).re =
        Real.log ‖w₀‖ * (-σ) + t * w₀.arg by simp [Complex.log_re, Complex.log_im]; ring,
      Real.exp_add, ← Real.rpow_def_of_pos hw₀_pos]
    refine mul_le_mul h_w_rpow (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM_w_pos.le
    calc t * w₀.arg ≤ |t * w₀.arg| := le_abs_self _
      _ = |w₀.arg| * |t| := by rw [abs_mul, mul_comm]
      _ = (Real.pi / 2 - 2 * δ) * |t| := by dsimp [δ]; ring
  rw [norm_mul]
  calc ‖((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * L ((σ : ℂ) + (t : ℂ) * I)‖ *
        ‖w₀ ^ (-((σ : ℂ) + (t : ℂ) * I))‖
      ≤ (C * (1 + |t|) ^ N * Real.exp (-(Real.pi / 2) * |t|)) *
          (M_w * Real.exp ((Real.pi / 2 - 2 * δ) * |t|)) :=
        mul_le_mul (hfac σ hσ t) h_w_norm (norm_nonneg _) (by positivity)
    _ = C * M_w * ((1 + |t|) ^ N *
          (Real.exp (-(Real.pi / 2) * |t|) * Real.exp ((Real.pi / 2 - 2 * δ) * |t|))) := by ring
    _ = C * M_w * ((1 + |t|) ^ N * Real.exp (-2 * δ * |t|)) := by
        rw [← Real.exp_add]; congr 3; ring
    _ ≤ C * M_w * (((N.factorial : ℝ) * Real.exp δ / δ ^ N) * Real.exp (-δ * |t|)) :=
        mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_exp_le N hδ t) (by positivity)
    _ = K * Real.exp (-δ * |t|) := by dsimp [K]; ring

private lemma cpow_neg_I_mul_uhp (z : ℍ) (s : ℂ) :
    (-I * (z : ℂ)) ^ s = I ^ (-s) * (z : ℂ) ^ s := by
  have hz_im : 0 < (z : ℂ).im := z.im_pos
  have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
  have h_arg_pos : 0 < (z : ℂ).arg := by
    have hsin : 0 < Real.sin (z : ℂ).arg := by
      rw [Complex.sin_arg]; exact div_pos hz_im (norm_pos_iff.mpr hz_ne)
    by_contra! hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · simp [h0] at hsin
    · exact not_lt_of_gt hz_im (Complex.arg_neg_iff.mp hneg)
  have h_arg_lt_pi : (z : ℂ).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz_im.ne')
  have h_log : Complex.log (-I * (z : ℂ)) = -Complex.log I + Complex.log (z : ℂ) := by
    rw [(Complex.log_mul_eq_add_log_iff (neg_ne_zero.mpr I_ne_zero) hz_ne).mpr,
      Complex.log_neg_I, Complex.log_I, neg_mul]
    rw [Complex.arg_neg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hw₀_ne : -I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz_ne
  rw [Complex.cpow_def_of_ne_zero hw₀_ne, Complex.cpow_def_of_ne_zero I_ne_zero,
    Complex.cpow_def_of_ne_zero hz_ne, h_log, add_mul, neg_mul, mul_neg, Complex.exp_add]

/-- Vertical integrability of the completed Dirichlet integrand
`((2 * π / lam) ^ (-s) * Γ(s) * L(s)) * (-I * z) ^ (-s)` along `s = σ₀ + t * I` (`σ₀ > 0`) for
`z : ℍ` when `L` is entire of polynomial vertical growth on strips. -/
theorem integrable_completed_vertical {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    {lam σ₀ : ℝ} (hlam : 0 < lam) (hσ₀ : 0 < σ₀) (z : ℍ) :
    Integrable (fun t : ℝ ↦
      ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I) *
        (-I * (z : ℂ)) ^ (-((σ₀ : ℂ) + (t : ℂ) * I))) := by
  obtain ⟨δ, hδ, K, _, hbd⟩ :=
    exists_completed_integrand_strip_decay hL_growth hlam hσ₀ le_rfl z
  have hw₀_ne : -I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero
  have hcont : Continuous (fun t : ℝ ↦
      ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I) *
        (-I * (z : ℂ)) ^ (-((σ₀ : ℂ) + (t : ℂ) * I))) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_completed_integrand hL hlam hw₀_ne
        (by simpa using hσ₀)).continuousAt.comp
        (by fun_prop : Continuous fun u : ℝ ↦ (σ₀ : ℂ) + (u : ℂ) * I).continuousAt
  exact ((integrable_exp_neg_mul_abs' hδ).const_mul K).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ hbd σ₀ ⟨le_rfl, le_rfl⟩ t)

private lemma vertical_integral_completed_shift {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    {lam σ₁ σ₂ : ℝ} (hlam : 0 < lam) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ₁₂ : σ₁ ≤ σ₂) (z : ℍ) :
    (∫ t : ℝ, ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₁ : ℂ) + (t : ℂ) * I) * L ((σ₁ : ℂ) + (t : ℂ) * I) *
        (-I * (z : ℂ)) ^ (-((σ₁ : ℂ) + (t : ℂ) * I))) =
      ∫ t : ℝ, ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₂ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₂ : ℂ) + (t : ℂ) * I) * L ((σ₂ : ℂ) + (t : ℂ) * I) *
        (-I * (z : ℂ)) ^ (-((σ₂ : ℂ) + (t : ℂ) * I)) := by
  let Φ : ℂ → ℂ := fun s ↦
    ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * L s * (-I * (z : ℂ)) ^ (-s)
  have hw₀_ne : -I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero
  have hΦ_diff_pos : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ Φ s :=
    fun hs ↦ differentiableAt_completed_integrand hL hlam hw₀_ne hs
  have hcont : ContinuousOn Φ {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂} :=
    fun s hs ↦ (hΦ_diff_pos (lt_of_lt_of_le hσ₁ hs.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℂ Φ {s : ℂ | σ₁ < s.re ∧ s.re < σ₂} :=
    fun s hs ↦ (hΦ_diff_pos (hσ₁.trans hs.1)).differentiableWithinAt
  obtain ⟨δ, hδ, K, _, hbd⟩ := exists_completed_integrand_strip_decay hL_growth hlam hσ₁ hσ₁₂ z
  have h_horiz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖Φ ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖)
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    have h_lim : Tendsto (fun T : ℝ ↦ (σ₂ - σ₁) * (K * Real.exp (-δ * T))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp ((-δ) * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
      simpa only [neg_mul, mul_zero] using (hexp0.const_mul K).const_mul (σ₂ - σ₁)
    refine squeeze_zero' (Eventually.of_forall fun T ↦
        intervalIntegral.integral_nonneg hσ₁₂ fun _ _ ↦ norm_nonneg _) ?_ h_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h_ic : ContinuousOn (fun x : ℝ ↦ ‖Φ ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖)
        (Set.Icc σ₁ σ₂) :=
      continuous_norm.comp_continuousOn (hcont.comp
        (by fun_prop : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) _)
        fun x hx ↦ by simpa using hx)
    have h_mono := intervalIntegral.integral_mono_on (μ := volume) hσ₁₂
      (h_ic.intervalIntegrable_of_Icc hσ₁₂) (intervalIntegrable_const)
      fun x hx ↦ by
        have h1 := hbd x hx (sgn * T)
        rwa [abs_mul, hsgn, one_mul, abs_of_nonneg hT] at h1
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h_mono
  have hbot : Tendsto (fun T : ℝ ↦ ∫ x in σ₁..σ₂, ‖Φ ((x : ℂ) - (T : ℂ) * I)‖) atTop (𝓝 0) := by
    refine (h_horiz (-1) (by norm_num)).congr fun T ↦ ?_
    congr 1; ext x; push_cast; ring_nf
  exact vertical_integral_eq_of_decay hσ₁₂ hcont hdiff
    (integrable_completed_vertical hL hL_growth hlam hσ₁ z)
    (integrable_completed_vertical hL hL_growth hlam hσ₂ z)
    (by simpa only [one_mul] using h_horiz 1 (by norm_num)) hbot

/-- **Vertical-line Mellin–Dirichlet identity on $\mathbb{H}$**: shifting the completed vertical
integral from $\sigma_0 > 0$ to $\sigma_{\mathrm{conv}} > 0$ and integrating the Dirichlet series
termwise by Cahen–Mellin yields the cusp Fourier series $g(z / \lambda)$. -/
theorem mellin_vertical_dirichlet_eq_fourier {L : ℂ → ℂ} {a : ℕ → ℂ} {σ_conv lam σ₀ : ℝ}
    {z : ℍ} {g_val : ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    (hσ_conv : 0 < σ_conv)
    (ha_sum : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-σ_conv)))
    (hL_sum : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ ((σ_conv : ℂ) + (t : ℂ) * I))
        (L ((σ_conv : ℂ) + (t : ℂ) * I)))
    (hlam : 0 < lam) (hσ₀ : 0 < σ₀)
    (hg_val : HasSum (fun n : ℕ ↦
      a (n + 1) * Complex.exp (2 * Real.pi * I * (n + 1) * (z : ℂ) / lam)) g_val) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I) *
          (-I * (z : ℂ)) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) =
      g_val := by
  have hshift : (∫ t : ℝ, ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I) *
        (-I * (z : ℂ)) ^ (-((σ₀ : ℂ) + (t : ℂ) * I))) =
      ∫ t : ℝ, ((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ_conv : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ_conv : ℂ) + (t : ℂ) * I) * L ((σ_conv : ℂ) + (t : ℂ) * I) *
        (-I * (z : ℂ)) ^ (-((σ_conv : ℂ) + (t : ℂ) * I)) := by
    rcases le_total σ₀ σ_conv with hle | hle
    · exact vertical_integral_completed_shift hL hL_growth hlam hσ₀ hσ_conv hle z
    · exact (vertical_integral_completed_shift hL hL_growth hlam hσ_conv hσ₀ hle z).symm
  rw [hshift]
  let r₁ : ℝ := 2 * Real.pi / lam
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  let w₀ : ℂ := -I * (z : ℂ)
  have hw₀_re : 0 < w₀.re := by simpa [w₀] using z.im_pos
  have hw₀_ne : w₀ ≠ 0 := Complex.ne_zero_of_re_pos hw₀_re
  let u₀ : ℂ := (r₁ : ℂ) * w₀
  have hu₀_re : 0 < u₀.re := by
    have hre : u₀.re = r₁ * w₀.re := by simp [u₀]
    rw [hre]; exact mul_pos hr₁ hw₀_re
  have hu₀_ne : u₀ ≠ 0 := Complex.ne_zero_of_re_pos hu₀_re
  let w : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℝ) * u₀
  have hw_re : ∀ n : ℕ, 0 < (w n).re := fun n ↦ by
    have hre : (w n).re = ((n + 1 : ℕ) : ℝ) * u₀.re := by simp [w]
    rw [hre]; exact mul_pos (by positivity) hu₀_re
  let F : ℕ → ℝ → ℂ := fun n t ↦
    a (n + 1) * (Complex.Gamma ((σ_conv : ℂ) + (t : ℂ) * I) *
      (w n) ^ (-((σ_conv : ℂ) + (t : ℂ) * I)))
  let H : ℝ → ℝ := fun t ↦
    ‖Complex.Gamma ((σ_conv : ℂ) + (t : ℂ) * I) * u₀ ^ (-((σ_conv : ℂ) + (t : ℂ) * I))‖
  have hH_int : Integrable H volume := (integrable_Gamma_mul_cpow_neg hσ_conv hu₀_re).norm
  let bound : ℕ → ℝ → ℝ := fun n t ↦ (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-σ_conv)) * H t
  have h_wn_cpow : ∀ (n : ℕ) (s : ℂ),
      ((r₁ : ℂ) ^ (-s) * (((n + 1 : ℕ) : ℂ) ^ s)⁻¹ * w₀ ^ (-s)) = (w n) ^ (-s) := fun n s ↦ by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show (((n + 1 : ℕ) : ℂ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.cpow_neg _ s, show (r₁ : ℂ) ^ (-s) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) * w₀ ^ (-s) =
        (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) * ((r₁ : ℂ) ^ (-s) * w₀ ^ (-s)) by ring,
      ← ofReal_mul_cpow hr₁ hw₀_ne (-s), ← ofReal_mul_cpow hn_pos hu₀_ne (-s)]
  have hF_norm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ ≤ bound n t := fun n t ↦ by
    let s : ℂ := (σ_conv : ℂ) + (t : ℂ) * I
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsplit : (w n) ^ (-s) = (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) * u₀ ^ (-s) :=
      ofReal_mul_cpow hn_pos hu₀_ne (-s)
    have hnrpow : ‖(((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)‖ = ((n + 1 : ℕ) : ℝ) ^ (-σ_conv) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp [s]
    dsimp [F, bound, H, s] at hsplit hnrpow ⊢
    rw [hsplit, norm_mul, norm_mul, norm_mul, norm_mul, hnrpow]
    exact le_of_eq (by ring)
  have h_ptwise : ∀ t : ℝ, HasSum (fun n : ℕ ↦ F n t)
      (((r₁ : ℂ) ^ (-((σ_conv : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ_conv : ℂ) + (t : ℂ) * I) *
        L ((σ_conv : ℂ) + (t : ℂ) * I) * w₀ ^ (-((σ_conv : ℂ) + (t : ℂ) * I)))) := fun t ↦ by
    let s : ℂ := (σ_conv : ℂ) + (t : ℂ) * I
    have h1 := ((hL_sum t).mul_left ((r₁ : ℂ) ^ (-s) * Complex.Gamma s)).mul_right (w₀ ^ (-s))
    refine h1.congr_fun fun n ↦ ?_
    dsimp [F]
    rw [div_eq_mul_inv, show ((r₁ : ℂ) ^ (-s) * Complex.Gamma s) *
        (a (n + 1) * (((n + 1 : ℕ) : ℂ) ^ s)⁻¹) * w₀ ^ (-s) =
        a (n + 1) * (Complex.Gamma s * ((r₁ : ℂ) ^ (-s) * (((n + 1 : ℕ) : ℂ) ^ s)⁻¹ * w₀ ^ (-s)))
        by ring, h_wn_cpow n s]
  have h_int_sum := MeasureTheory.hasSum_integral_of_dominated_convergence bound
    (fun n ↦ ((integrable_Gamma_mul_cpow_neg hσ_conv (hw_re n)).const_mul
      (a (n + 1))).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall (hF_norm n))
    (Eventually.of_forall fun t ↦ ha_sum.mul_right (H t))
    (by
      have heq : (fun t : ℝ ↦ ∑' n : ℕ, bound n t) =
          fun t : ℝ ↦ (∑' n : ℕ, ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-σ_conv)) * H t :=
        funext fun t ↦ tsum_mul_right
      rw [heq]; exact hH_int.const_mul _)
    (Eventually.of_forall h_ptwise)
  have h_scaled := h_int_sum.mul_left (1 / (2 * Real.pi : ℂ))
  have h_term : ∀ n : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F n t =
      a (n + 1) * Complex.exp (2 * Real.pi * I * (n + 1) * (z : ℂ) / lam) := fun n ↦ by
    dsimp [F]
    rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)) (a (n + 1)), mul_assoc,
      cahen_mellin_complex hσ_conv (hw_re n)]
    congr 2
    dsimp [w, u₀, r₁, w₀]
    push_cast
    field_simp [ofReal_ne_zero.mpr hlam.ne']
  exact (h_scaled.congr_fun fun n ↦ (h_term n).symm).unique hg_val

/-- Factored `(-I * z) ^ (-t * I)` form of `mellin_vertical_dirichlet_eq_fourier` on
$\mathbb{H}$. -/
theorem mellin_completed_mul_cpow_neg_I_mul_it {L : ℂ → ℂ} {a : ℕ → ℂ} {σ_conv lam σ₀ : ℝ}
    {z : ℍ} {g_val : ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    (hσ_conv : 0 < σ_conv)
    (ha_sum : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-σ_conv)))
    (hL_sum : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ ((σ_conv : ℂ) + (t : ℂ) * I))
        (L ((σ_conv : ℂ) + (t : ℂ) * I)))
    (hlam : 0 < lam) (hσ₀ : 0 < σ₀)
    (hg_val : HasSum (fun n : ℕ ↦
      a (n + 1) * Complex.exp (2 * Real.pi * I * (n + 1) * (z : ℂ) / lam)) g_val) :
    ∫ t : ℝ, (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        (-I * (z : ℂ)) ^ (-(t : ℂ) * I) =
      (2 * Real.pi : ℂ) * I ^ (-(σ₀ : ℂ)) * (z : ℂ) ^ (σ₀ : ℂ) * g_val := by
  have hmain := mellin_vertical_dirichlet_eq_fourier hL hL_growth hσ_conv ha_sum hL_sum
    hlam hσ₀ hg_val
  let w₀ : ℂ := -I * (z : ℂ)
  have hw₀_ne : w₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero
  have h_split : ∀ t : ℝ,
      (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I) *
        w₀ ^ (-((σ₀ : ℂ) + (t : ℂ) * I))) =
      w₀ ^ (-(σ₀ : ℂ)) * ((((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        w₀ ^ (-(t : ℂ) * I)) := fun t ↦ by
    rw [show -((σ₀ : ℂ) + (t : ℂ) * I) = -(σ₀ : ℂ) + (-(t : ℂ) * I) by ring,
      Complex.cpow_add _ _ hw₀_ne]
    ring
  dsimp only [w₀] at h_split
  simp_rw [h_split] at hmain
  rw [integral_const_mul] at hmain
  have hw₀_pow_ne : w₀ ^ (σ₀ : ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff.mpr (Or.inl hw₀_ne))
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h_cancel : ∀ J : ℂ,
      J = (2 * Real.pi : ℂ) * w₀ ^ (σ₀ : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ((w₀ ^ (σ₀ : ℂ))⁻¹ * J)) :=
    fun J ↦ by field_simp [h2pi_ne, hw₀_pow_ne]
  rw [Complex.cpow_neg] at hmain
  calc ∫ t : ℝ, (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
          w₀ ^ (-(t : ℂ) * I)
      = (2 * Real.pi : ℂ) * w₀ ^ (σ₀ : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) * ((w₀ ^ (σ₀ : ℂ))⁻¹ *
            ∫ t : ℝ, (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
              Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
              w₀ ^ (-(t : ℂ) * I))) := h_cancel _
    _ = (2 * Real.pi : ℂ) * w₀ ^ (σ₀ : ℂ) * g_val := by rw [hmain]
    _ = (2 * Real.pi : ℂ) * I ^ (-(σ₀ : ℂ)) * (z : ℂ) ^ (σ₀ : ℂ) * g_val := by
        rw [cpow_neg_I_mul_uhp z (σ₀ : ℂ)]; ring

private lemma exists_completed_ray_bound {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    {lam σ₀ ε : ℝ} (hlam : 0 < lam) (hσ₀ : 0 < σ₀) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) :
    Continuous (fun t : ℝ ↦
        (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
          (Real.exp ((Real.pi / 2 - ε) * t) : ℂ)) ∧
      ∃ K > 0, ∀ t : ℝ,
        ‖(((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
            Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
            (Real.exp ((Real.pi / 2 - ε) * t) : ℂ)‖ ≤
          K * Real.exp (-(ε / 2) * |t|) := by
  have hcont : Continuous (fun t : ℝ ↦
      (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        (Real.exp ((Real.pi / 2 - ε) * t) : ℂ)) := by
    refine Continuous.mul ?_ (by fun_prop)
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hd := differentiableAt_completed_integrand hL hlam one_ne_zero
      (s := (σ₀ : ℂ) + (t : ℂ) * I) (by simpa using hσ₀)
    simp only [one_cpow, mul_one] at hd
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (σ₀ : ℂ) + (u : ℂ) * I) hd.continuousAt (by fun_prop)
  obtain ⟨C, hC, N, hfac⟩ := exists_completed_factor_strip_bound hL_growth hlam hσ₀ le_rfl
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε.1
  let K : ℝ := C * ((N.factorial : ℝ) * Real.exp δ / δ ^ N)
  refine ⟨hcont, K, by dsimp [K]; positivity, fun t ↦ ?_⟩
  have hexp_ray : Real.exp (-(Real.pi / 2) * |t|) * Real.exp ((Real.pi / 2 - ε) * t) ≤
      Real.exp (-2 * δ * |t|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; dsimp [δ]; linarith
    · rw [abs_of_nonpos ht]; dsimp [δ]; nlinarith [hε.2]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)‖ *
        Real.exp ((Real.pi / 2 - ε) * t)
      ≤ (C * (1 + |t|) ^ N * Real.exp (-(Real.pi / 2) * |t|)) *
          Real.exp ((Real.pi / 2 - ε) * t) :=
        mul_le_mul_of_nonneg_right (hfac σ₀ ⟨le_rfl, le_rfl⟩ t) (Real.exp_pos _).le
    _ = C * ((1 + |t|) ^ N *
          (Real.exp (-(Real.pi / 2) * |t|) * Real.exp ((Real.pi / 2 - ε) * t))) := by ring
    _ ≤ C * ((1 + |t|) ^ N * Real.exp (-2 * δ * |t|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ray (by positivity)) hC.le
    _ ≤ C * (((N.factorial : ℝ) * Real.exp δ / δ ^ N) * Real.exp (-δ * |t|)) :=
        mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_exp_le N hδ t) hC.le
    _ = K * Real.exp (-(ε / 2) * |t|) := by dsimp [K, δ]; ring

/-- $L^1(\mathbb{R})$ integrability of the exponentially weighted completed vertical restriction
for $\varepsilon \in (0, \pi / 2)$. -/
theorem integrable_completed_ray {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    {lam σ₀ ε : ℝ} (hlam : 0 < lam) (hσ₀ : 0 < σ₀) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) :
    Integrable (fun t : ℝ ↦
      (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        (Real.exp ((Real.pi / 2 - ε) * t) : ℂ)) := by
  obtain ⟨hcont, K, _, hbd⟩ := exists_completed_ray_bound hL hL_growth hlam hσ₀ hε
  exact ((integrable_exp_neg_mul_abs' (half_pos hε.1)).const_mul K).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall hbd)

/-- $L^2(\mathbb{R})$ membership (`MemLp · 2 volume`) of the exponentially weighted completed
vertical restriction for $\varepsilon \in (0, \pi / 2)$. -/
theorem memLp_two_completed_ray {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    {lam σ₀ ε : ℝ} (hlam : 0 < lam) (hσ₀ : 0 < σ₀) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) :
    MemLp (fun t : ℝ ↦
      (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        (Real.exp ((Real.pi / 2 - ε) * t) : ℂ)) 2 volume := by
  obtain ⟨hcont, K, _hK, hbd⟩ := exists_completed_ray_bound hL hL_growth hlam hσ₀ hε
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ((integrable_exp_neg_mul_abs' hε.1).const_mul (K ^ 2)).mono'
    (continuous_norm.comp hcont |>.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖(((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
          (Real.exp ((Real.pi / 2 - ε) * t) : ℂ)‖ ^ 2
      ≤ (K * Real.exp (-(ε / 2) * |t|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2
    _ = K ^ 2 * Real.exp (-ε * |t|) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- **Mellin–Fourier ray identity**: along the ray $z = -e^{\xi - i\varepsilon} \in \mathbb{H}$
($\varepsilon \in (0, \pi / 2)$, $\xi \in \mathbb{R}$), the Fourier transform of the exponentially
weighted completed vertical restriction equals
$2\pi e^{\sigma_0 \xi + \sigma_0 (\pi / 2 - \varepsilon) i} g(-e^{\xi - i\varepsilon} / \lambda)$.
-/
theorem mellin_completed_ray_fourier {L : ℂ → ℂ} {a : ℕ → ℂ} {σ_conv lam σ₀ ε : ℝ}
    {g_val : ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    (hσ_conv : 0 < σ_conv)
    (ha_sum : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-σ_conv)))
    (hL_sum : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ ((σ_conv : ℂ) + (t : ℂ) * I))
        (L ((σ_conv : ℂ) + (t : ℂ) * I)))
    (hlam : 0 < lam) (hσ₀ : 0 < σ₀) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (ξ : ℝ)
    (hg_val : HasSum (fun n : ℕ ↦ a (n + 1) *
      Complex.exp (2 * Real.pi * I * (n + 1) * (-Complex.exp ((ξ : ℂ) - (ε : ℂ) * I)) / lam))
        g_val) :
    ∫ t : ℝ, (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        (Real.exp ((Real.pi / 2 - ε) * t) : ℂ) * Complex.exp (-I * (ξ : ℂ) * (t : ℂ)) =
      (2 * Real.pi : ℂ) *
        Complex.exp ((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I) * g_val := by
  let z_c : ℂ := -Complex.exp ((ξ : ℂ) - (ε : ℂ) * I)
  have hz_im : 0 < z_c.im := by
    have him : z_c.im = Real.exp ξ * Real.sin ε := by simp [z_c, Complex.exp_im]
    rw [him]
    exact mul_pos (Real.exp_pos ξ)
      (Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos]))
  let z : ℍ := ⟨z_c, hz_im⟩
  have hw₀_eq : -I * (z : ℂ) = Complex.exp ((ξ : ℂ) + ((Real.pi / 2 - ε : ℝ) : ℂ) * I) := by
    have hI : Complex.exp ((Real.pi / 2 : ℂ) * I) = I := by
      rw [show (Real.pi / 2 : ℂ) * I = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    calc -I * (z : ℂ)
        = I * Complex.exp ((ξ : ℂ) - (ε : ℂ) * I) := by change -I * z_c = _; dsimp [z_c]; ring
      _ = Complex.exp ((Real.pi / 2 : ℂ) * I) * Complex.exp ((ξ : ℂ) - (ε : ℂ) * I) := by
          congr 1; exact hI.symm
      _ = Complex.exp ((ξ : ℂ) + ((Real.pi / 2 - ε : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hlog_w₀ : Complex.log (-I * (z : ℂ)) = (ξ : ℂ) + ((Real.pi / 2 - ε : ℝ) : ℂ) * I := by
    rw [hw₀_eq, Complex.log_exp]
    · simp; linarith [hε.2, Real.pi_pos]
    · simp; linarith [hε.1, Real.pi_pos]
  have hw₀_ne : -I * (z : ℂ) ≠ 0 := hw₀_eq ▸ Complex.exp_ne_zero _
  have hmain := mellin_vertical_dirichlet_eq_fourier hL hL_growth hσ_conv ha_sum hL_sum
    hlam hσ₀ (z := z) hg_val
  have h_cpow_it : ∀ t : ℝ, (-I * (z : ℂ)) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) =
      Complex.exp (-((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I)) *
        ((Real.exp ((Real.pi / 2 - ε) * t) : ℂ) * Complex.exp (-I * (ξ : ℂ) * (t : ℂ))) :=
    fun t ↦ by
      rw [Complex.cpow_def_of_ne_zero hw₀_ne, hlog_w₀, Complex.ofReal_exp, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1; push_cast; ring_nf; simp [I_sq]; ring
  simp_rw [h_cpow_it] at hmain
  have h_pull : ∀ t : ℝ,
      (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        (Complex.exp (-((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I)) *
          ((Real.exp ((Real.pi / 2 - ε) * t) : ℂ) * Complex.exp (-I * (ξ : ℂ) * (t : ℂ)))) =
      Complex.exp (-((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I)) *
        ((((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
          (Real.exp ((Real.pi / 2 - ε) * t) : ℂ) * Complex.exp (-I * (ξ : ℂ) * (t : ℂ))) :=
    fun _ ↦ by ring
  simp_rw [h_pull] at hmain
  rw [integral_const_mul, Complex.exp_neg] at hmain
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp_ne :
      Complex.exp ((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I) ≠ 0 :=
    Complex.exp_ne_zero _
  linear_combination (2 * Real.pi : ℂ) *
    Complex.exp ((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I) * hmain -
    (∫ t : ℝ, (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
      Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
      (Real.exp ((Real.pi / 2 - ε) * t) : ℂ) * Complex.exp (-I * (ξ : ℂ) * (t : ℂ))) *
    (by field_simp [h2pi_ne, hexp_ne] :
      (2 * Real.pi : ℂ) *
        Complex.exp ((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I) *
        (1 / (2 * Real.pi : ℂ)) *
        (Complex.exp ((σ₀ : ℂ) * (ξ : ℂ) + (σ₀ : ℂ) * ((Real.pi / 2 - ε : ℝ) : ℂ) * I))⁻¹ = 1)

/-- **Unit-circle arc specialization** ($z = -e^{-i u} \in \mathbb{H}$ for
$u \in (0, \pi / 2)$, corresponding to $\xi = 0$, $\varepsilon = u$ in
`mellin_completed_ray_fourier`). -/
theorem mellin_completed_arc_fourier {L : ℂ → ℂ} {a : ℕ → ℂ} {σ_conv lam σ₀ u : ℝ}
    {g_val : ℂ} (hL : Differentiable ℂ L)
    (hL_growth : ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → ∃ M > 0, ∃ B ≥ (0 : ℝ),
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖L s‖ ≤ M * (1 + |s.im|) ^ B)
    (hσ_conv : 0 < σ_conv)
    (ha_sum : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-σ_conv)))
    (hL_sum : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ ((σ_conv : ℂ) + (t : ℂ) * I))
        (L ((σ_conv : ℂ) + (t : ℂ) * I)))
    (hlam : 0 < lam) (hσ₀ : 0 < σ₀) (hu : u ∈ Set.Ioo 0 (Real.pi / 2))
    (hg_val : HasSum (fun n : ℕ ↦ a (n + 1) *
      Complex.exp (2 * Real.pi * I * (n + 1) * (-Complex.exp (-I * (u : ℂ))) / lam)) g_val) :
    ∫ t : ℝ, (((2 * Real.pi / lam : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * L ((σ₀ : ℂ) + (t : ℂ) * I)) *
        (Real.exp ((Real.pi / 2 - u) * t) : ℂ) =
      (2 * Real.pi : ℂ) * I ^ (σ₀ : ℂ) * Complex.exp (-(σ₀ : ℂ) * (u : ℂ) * I) * g_val := by
  have hg_ray : HasSum (fun n : ℕ ↦ a (n + 1) *
      Complex.exp (2 * Real.pi * I * (n + 1) *
        (-Complex.exp (((0 : ℝ) : ℂ) - (u : ℂ) * I)) / lam)) g_val := by
    refine hg_val.congr_fun fun n ↦ ?_
    congr 3; push_cast; ring_nf
  have hray := mellin_completed_ray_fourier hL hL_growth hσ_conv ha_sum hL_sum hlam hσ₀ hu 0
    hg_ray
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_add] at hray
  rw [hray, mul_assoc (2 * Real.pi : ℂ) (I ^ (σ₀ : ℂ)),
    Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I, ← Complex.exp_add]
  congr 2; congr 1; push_cast; ring

/-- Non-vacuity witness for `mellin_vertical_dirichlet_eq_fourier` with constant Dirichlet series
$L(s) = 1$ ($a(1) = 1$, $a(n) = 0$ for $n \ge 2$) at $\lambda = 1$, $\sigma_0 = 1$: the completed
vertical integral evaluates to $e^{2\pi i z} \neq 0$ for every $z \in \mathbb{H}$. -/
theorem mellin_vertical_dirichlet_const_one (z : ℍ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((2 * Real.pi : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * I) *
          (-I * (z : ℂ)) ^ (-((1 : ℂ) + (t : ℂ) * I)) =
      Complex.exp (2 * Real.pi * I * (z : ℂ)) ∧
    Complex.exp (2 * Real.pi * I * (z : ℂ)) ≠ 0 := by
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have ha_sum : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [a, hn0]
  have hL_sum : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) 1 :=
    fun t ↦ by
      convert hasSum_single (f := fun n : ℕ ↦
          a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) 0
        (fun n hn ↦ by simp [a, hn]) using 1
      simp [a]
  have hg_val : HasSum (fun n : ℕ ↦
      a (n + 1) * Complex.exp (2 * Real.pi * I * (n + 1) * (z : ℂ) / (1 : ℝ)))
      (Complex.exp (2 * Real.pi * I * (z : ℂ))) := by
    convert hasSum_single (f := fun n : ℕ ↦
        a (n + 1) * Complex.exp (2 * Real.pi * I * (n + 1) * (z : ℂ) / (1 : ℝ))) 0
      (fun n hn ↦ by simp [a, hn]) using 1
    simp [a]
  have hid := mellin_vertical_dirichlet_eq_fourier (L := fun _ ↦ 1) (differentiable_const 1)
    (fun _ _ _ ↦ ⟨1, zero_lt_one, 0, le_rfl, fun _ _ _ ↦ by simp⟩)
    zero_lt_one ha_sum hL_sum zero_lt_one zero_lt_one hg_val
  refine ⟨?_, Complex.exp_ne_zero _⟩
  simpa only [div_one, Complex.ofReal_one, mul_one] using hid

end PaperLib.CriticalLineZeros
