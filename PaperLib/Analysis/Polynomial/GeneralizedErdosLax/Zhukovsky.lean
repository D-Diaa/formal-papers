module

public import PaperLib.Analysis.Polynomial.GeneralizedErdosLax.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Zhukovsky Green's Function and Vandermonde Power-Sum Dichotomy

This module develops two analytic ingredients for the proof of the generalized Erdős–Lax and
Ankeny–Rivlin inequalities:

1. The Zhukovsky Green's function $g(z) = \mathrm{arcosh}((|z + 1| + |z - 1|) / 2)$ of
   $\mathbb{C} \setminus [-1, 1]$ with pole at $\infty$, together with its zero locus, growth
   bound, parallelogram identity $g((\zeta + \zeta^{-1})/2) = \log |\zeta|$, local holomorphic
   Zhukovsky inverse off $[-1, 1]$, and normal-derivative bound along $(-1, 1)$.
2. The Vandermonde power-sum dichotomy for `Complex.genCirclePoly` with pairwise distinct
   unit-circle zeros and exponents $s_k \ge 1$: either every $s_k = 1$ and the modulus reduces to
   $|1 + a z^n|$ with $|a| = 1$, or there exists a ray in the upper half-plane along which the
   modulus exceeds $1 + e^{-S y}$ for all sufficiently large $y$.

## Main declarations

- `Complex.zhukovskyGreen`, `Complex.zhukovskyGreen_def`, `Complex.zhukovskyGreen_nonneg`,
  `Complex.continuous_zhukovskyGreen`, `Complex.zhukovskyGreen_eq_zero_iff`,
  `Complex.arcosh_norm_le_zhukovskyGreen`, `Complex.zhukovskyGreen_neg_ofReal`,
  `Complex.zhukovskyGreen_le_log_two_mul_norm_add_one`, `Complex.zhukovskyGreen_zhukovsky`,
  `Complex.exists_local_zhukovsky_inv`, `Complex.zhukovskyGreen_normal_deriv_bound`.
- `Complex.genCirclePoly_eq_exp_sum_log`, `Complex.genCircle_vandermonde_dichotomy`.
-/

@[expose] public section

noncomputable section

open scoped Real Topology
open Filter Set Metric

namespace Complex

/-! ### Zhukovsky Green's Function -/

section Zhukovsky

/-- The Green's function $g(z) = \mathrm{arcosh}((|z + 1| + |z - 1|) / 2)$ of
$\mathbb{C} \setminus [-1, 1]$ with logarithmic pole at $\infty$. -/
def zhukovskyGreen (z : ℂ) : ℝ :=
  Real.arcosh ((‖z + 1‖ + ‖z - 1‖) / 2)

lemma zhukovskyGreen_def (z : ℂ) :
    zhukovskyGreen z = Real.arcosh ((‖z + 1‖ + ‖z - 1‖) / 2) := rfl

private lemma one_le_zhukovsky_arg (z : ℂ) : 1 ≤ (‖z + 1‖ + ‖z - 1‖) / 2 := by
  have htri : (2 : ℝ) ≤ ‖z + 1‖ + ‖z - 1‖ := by
    have h2 : (2 : ℝ) = ‖(z + 1) - (z - 1)‖ := by norm_num
    rw [h2]; exact norm_sub_le (z + 1) (z - 1)
  linarith

@[simp]
lemma zhukovskyGreen_nonneg (z : ℂ) : 0 ≤ zhukovskyGreen z :=
  Real.arcosh_nonneg (one_le_zhukovsky_arg z)

/-- The Zhukovsky Green's function is continuous on $\mathbb{C}$. -/
theorem continuous_zhukovskyGreen : Continuous zhukovskyGreen := by
  refine Real.continuousOn_arcosh.comp_continuous ?_ one_le_zhukovsky_arg
  fun_prop

/-- The Zhukovsky Green's function vanishes precisely on the real interval $[-1, 1]$. -/
theorem zhukovskyGreen_eq_zero_iff (z : ℂ) :
    zhukovskyGreen z = 0 ↔ z.im = 0 ∧ |z.re| ≤ 1 := by
  rw [zhukovskyGreen_def, Real.arcosh_eq_zero_iff (one_le_zhukovsky_arg z)]
  constructor
  · intro h
    have hsum : ‖z + 1‖ + ‖z - 1‖ = 2 := by linarith
    have h1 : |z.re + 1| ≤ ‖z + 1‖ := by simpa using abs_re_le_norm (z + 1)
    have h2 : |z.re - 1| ≤ ‖z - 1‖ := by simpa using abs_re_le_norm (z - 1)
    have htri : (2 : ℝ) ≤ |z.re + 1| + |z.re - 1| := by
      have := abs_sub (z.re + 1) (z.re - 1)
      have hsub : (z.re + 1) - (z.re - 1) = 2 := by ring
      rw [hsub, abs_of_pos two_pos] at this
      exact this
    have heq1 : ‖z + 1‖ = |z.re + 1| := by linarith
    have him : z.im = 0 := by
      have hsq : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; simp [sq]
      rw [heq1, sq_abs] at hsq
      nlinarith
    have hre : |z.re| ≤ 1 := by
      have habs : |z.re + 1| + |z.re - 1| = 2 := by linarith
      rw [abs_le]
      rcases le_or_gt (-1) z.re with hlo | hlo
      · rcases le_or_gt z.re 1 with hhi | hhi
        · exact ⟨hlo, hhi⟩
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at habs; linarith
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at habs; linarith
    exact ⟨him, hre⟩
  · rintro ⟨him, hre⟩
    have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hz]
    have h1 : ‖(z.re : ℂ) + 1‖ = z.re + 1 := by
      rw [← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(abs_le.mp hre).1])]
    have h2 : ‖(z.re : ℂ) - 1‖ = 1 - z.re := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [(abs_le.mp hre).2])]
      ring
    rw [h1, h2]; ring

/-- Lower bound $\mathrm{arcosh}(|z|) \le g(z)$ for $|z| \ge 1$. -/
theorem arcosh_norm_le_zhukovskyGreen {z : ℂ} (hz : 1 ≤ ‖z‖) :
    Real.arcosh ‖z‖ ≤ zhukovskyGreen z := by
  rw [zhukovskyGreen_def,
    Real.arcosh_le_arcosh (by linarith) (by linarith [one_le_zhukovsky_arg z])]
  have h2 : 2 * ‖z‖ = ‖(z + 1) + (z - 1)‖ := by
    have : (z + 1) + (z - 1) = (2 : ℂ) * z := by ring
    rw [this, norm_mul, norm_ofNat]
  linarith [norm_add_le (z + 1) (z - 1)]

/-- Evaluation of `Complex.zhukovskyGreen` on the nonpositive real ray. -/
theorem zhukovskyGreen_neg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    zhukovskyGreen (-(r : ℂ)) = Real.arcosh (max 1 r) := by
  rw [zhukovskyGreen_def]
  congr 1
  have h1 : ‖-(r : ℂ) + 1‖ = |1 - r| := by
    have : -(r : ℂ) + 1 = ((1 - r : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖-(r : ℂ) - 1‖ = 1 + r := by
    have : -(r : ℂ) - 1 = (-(1 + r : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [h1, h2]
  rcases le_or_gt r 1 with hle | hgt
  · rw [abs_of_nonneg (by linarith), max_eq_left hle]; ring
  · rw [abs_of_neg (by linarith), max_eq_right hgt.le]; ring

/-- Global logarithmic upper bound $g(z) \le \log(2(|z| + 1))$. -/
theorem zhukovskyGreen_le_log_two_mul_norm_add_one (z : ℂ) :
    zhukovskyGreen z ≤ Real.log (2 * (‖z‖ + 1)) := by
  have harg_le : (‖z + 1‖ + ‖z - 1‖) / 2 ≤ ‖z‖ + 1 := by
    have h1 : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
    have h2 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z 1
    linarith
  have hpos : 0 < ‖z‖ + 1 := by positivity
  have h1 : zhukovskyGreen z ≤ Real.arcosh (‖z‖ + 1) := by
    rw [zhukovskyGreen_def,
      Real.arcosh_le_arcosh (show (0 : ℝ) < (‖z + 1‖ + ‖z - 1‖) / 2 by
        linarith [one_le_zhukovsky_arg z]) hpos]
    exact harg_le
  refine h1.trans ?_
  rw [Real.arcosh]
  refine Real.log_le_log (by positivity) ?_
  have hsq : Real.sqrt ((‖z‖ + 1) ^ 2 - 1) ≤ ‖z‖ + 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨hpos.le, by nlinarith⟩
  linarith

/-- Pullback identity $g((\zeta + \zeta^{-1}) / 2) = \log |\zeta|$ for $|\zeta| \ge 1$. -/
theorem zhukovskyGreen_zhukovsky {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) :
    zhukovskyGreen ((ζ + ζ⁻¹) / 2) = Real.log ‖ζ‖ := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  set z := (ζ + ζ⁻¹) / 2
  have hsq_sum : ‖z + 1‖ ^ 2 + ‖z - 1‖ ^ 2 = 2 * (‖z‖ ^ 2 + 1) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, add_im, sub_im,
      one_re, one_im, add_zero, sub_zero]
    ring
  have hzsq : z ^ 2 - 1 = ((ζ - ζ⁻¹) / 2) ^ 2 := by
    dsimp only [z]; field_simp [hζ0]; ring
  have hnorm_prod : ‖z + 1‖ * ‖z - 1‖ = ‖ζ - ζ⁻¹‖ ^ 2 / 4 := by
    rw [← norm_mul, show (z + 1) * (z - 1) = z ^ 2 - 1 by ring, hzsq, norm_pow, norm_div,
      norm_ofNat, div_pow]
    norm_num
  have hpar : ‖ζ + ζ⁻¹‖ ^ 2 + ‖ζ - ζ⁻¹‖ ^ 2 = 2 * (‖ζ‖ ^ 2 + ‖ζ⁻¹‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, add_im, sub_im]
    ring
  have hnorm_z : ‖z‖ ^ 2 = ‖ζ + ζ⁻¹‖ ^ 2 / 4 := by
    dsimp only [z]; rw [norm_div, norm_ofNat, div_pow]; norm_num
  have htot : (‖z + 1‖ + ‖z - 1‖) ^ 2 = (‖ζ‖ + ‖ζ‖⁻¹) ^ 2 := by
    calc (‖z + 1‖ + ‖z - 1‖) ^ 2
        = (‖z + 1‖ ^ 2 + ‖z - 1‖ ^ 2) + 2 * (‖z + 1‖ * ‖z - 1‖) := by ring
      _ = 2 * (‖z‖ ^ 2 + 1) + 2 * (‖ζ - ζ⁻¹‖ ^ 2 / 4) := by rw [hsq_sum, hnorm_prod]
      _ = (‖ζ + ζ⁻¹‖ ^ 2 + ‖ζ - ζ⁻¹‖ ^ 2) / 2 + 2 := by rw [hnorm_z]; ring
      _ = (2 * (‖ζ‖ ^ 2 + ‖ζ⁻¹‖ ^ 2)) / 2 + 2 := by rw [hpar]
      _ = ‖ζ‖ ^ 2 + (‖ζ‖⁻¹) ^ 2 + 2 := by rw [norm_inv]; ring
      _ = (‖ζ‖ + ‖ζ‖⁻¹) ^ 2 := by field_simp [hζ_pos.ne']; ring
  have hlin : ‖z + 1‖ + ‖z - 1‖ = ‖ζ‖ + ‖ζ‖⁻¹ := by
    have hL : 0 ≤ ‖z + 1‖ + ‖z - 1‖ := by positivity
    have hR : 0 ≤ ‖ζ‖ + ‖ζ‖⁻¹ := by positivity
    nlinarith [sq_nonneg ((‖z + 1‖ + ‖z - 1‖) - (‖ζ‖ + ‖ζ‖⁻¹))]
  rw [zhukovskyGreen_def, hlin]
  have hcosh : (‖ζ‖ + ‖ζ‖⁻¹) / 2 = Real.cosh (Real.log ‖ζ‖) := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hζ_pos]
  rw [hcosh, Real.arcosh_cosh (Real.log_nonneg hζ)]

/-- Existence of a local holomorphic exterior Zhukovsky inverse $\zeta$ with $|\zeta| > 1$ and
$(\zeta + \zeta^{-1}) / 2 = z$ near every point $z_0 \in \mathbb{C} \setminus [-1, 1]$. -/
theorem exists_local_zhukovsky_inv {z₀ : ℂ} (hz₀ : ¬(z₀.im = 0 ∧ |z₀.re| ≤ 1)) :
    ∃ ζ : ℂ → ℂ, (∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ ζ z) ∧
      (∀ᶠ z in 𝓝 z₀, 1 < ‖ζ z‖) ∧
      (∀ᶠ z in 𝓝 z₀, (ζ z + (ζ z)⁻¹) / 2 = z) := by
  have hc₀ : z₀ ^ 2 - 1 ≠ 0 := by
    intro h0
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with rfl | rfl <;> simp at hz₀
  set c₀ := z₀ ^ 2 - 1
  set s₀ := c₀ ^ ((1 : ℂ) / 2)
  have hs₀_sq : s₀ ^ 2 = c₀ := by
    dsimp only [s₀]; rw [sq, ← cpow_add _ _ hc₀]; norm_num
  let s : ℂ → ℂ := fun z ↦ s₀ * ((z ^ 2 - 1) / c₀) ^ ((1 : ℂ) / 2)
  have hratio : ContinuousAt (fun z : ℂ ↦ (z ^ 2 - 1) / c₀) z₀ := by fun_prop
  have hmem : (z₀ ^ 2 - 1) / c₀ ∈ slitPlane := by rw [div_self hc₀]; exact one_mem_slitPlane
  have hslit_ev : ∀ᶠ z in 𝓝 z₀, (z ^ 2 - 1) / c₀ ∈ slitPlane :=
    hratio.eventually (isOpen_slitPlane.mem_nhds hmem)
  have hs_diff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z := by
    filter_upwards [hslit_ev] with z hz
    have hf : DifferentiableAt ℂ (fun w : ℂ ↦ (w ^ 2 - 1) / c₀) z := by fun_prop
    exact ((hf.hasDerivAt.cpow_const hz).differentiableAt).const_mul s₀
  have hs_sq : ∀ᶠ z in 𝓝 z₀, (s z) ^ 2 = z ^ 2 - 1 := by
    filter_upwards [hslit_ev] with z hz
    have hne : (z ^ 2 - 1) / c₀ ≠ 0 := slitPlane_ne_zero hz
    dsimp only [s]; rw [mul_pow, hs₀_sq, sq, ← cpow_add _ _ hne]; norm_num; field_simp [hc₀]
  let ζp : ℂ → ℂ := fun z ↦ z + s z
  let ζm : ℂ → ℂ := fun z ↦ z - s z
  have hprod_ev : ∀ᶠ z in 𝓝 z₀, ζp z * ζm z = 1 := by
    filter_upwards [hs_sq] with z hz; dsimp only [ζp, ζm]; linear_combination -hz
  have hnorm_ne_one : ‖ζp z₀‖ ≠ 1 := by
    intro h1
    set w := ζp z₀
    have hinv : w⁻¹ = starRingEnd ℂ w := by
      rw [inv_def, normSq_eq_norm_sq, h1]; simp
    have hzm : ζm z₀ = w⁻¹ := eq_inv_of_mul_eq_one_right hprod_ev.self_of_nhds
    have hz_eq : z₀ = (w + starRingEnd ℂ w) / 2 := by
      rw [← hinv, ← hzm]; dsimp only [w, ζp, ζm]; ring
    have hz_re : z₀ = (w.re : ℂ) := by
      rw [hz_eq, add_conj]; push_cast; ring
    have him0 : z₀.im = 0 := by rw [hz_re]; simp
    have hre_le : |z₀.re| ≤ 1 := by
      have : z₀.re = w.re := by rw [hz_re]; simp
      rw [this, ← h1]; exact abs_re_le_norm w
    exact hz₀ ⟨him0, hre_le⟩
  rcases lt_or_gt_of_ne hnorm_ne_one with hlt | hgt
  · refine ⟨ζm, ?_, ?_, ?_⟩
    · filter_upwards [hs_diff] with z hz using differentiableAt_id.sub hz
    · have h1lt : 1 < ‖ζm z₀‖ := by
        have hnp : ‖ζp z₀‖ * ‖ζm z₀‖ = 1 := by
          rw [← norm_mul, hprod_ev.self_of_nhds, norm_one]
        have hp_pos : 0 < ‖ζp z₀‖ := by
          by_contra h0; push Not at h0
          rw [le_antisymm h0 (norm_nonneg _), zero_mul] at hnp; norm_num at hnp
        nlinarith
      exact ((differentiableAt_id.sub hs_diff.self_of_nhds).continuousAt.norm).eventually
        (isOpen_Ioi.mem_nhds h1lt)
    · filter_upwards [hprod_ev] with z hz
      rw [← eq_inv_of_mul_eq_one_left hz]; dsimp only [ζp, ζm]; ring
  · refine ⟨ζp, ?_, ?_, ?_⟩
    · filter_upwards [hs_diff] with z hz using differentiableAt_id.add hz
    · exact ((differentiableAt_id.add hs_diff.self_of_nhds).continuousAt.norm).eventually
        (isOpen_Ioi.mem_nhds hgt)
    · filter_upwards [hprod_ev] with z hz
      rw [← eq_inv_of_mul_eq_one_right hz]; dsimp only [ζp, ζm]; ring

/-- Normal-derivative boundary comparison for `Complex.zhukovskyGreen` approaching
$r \in (0, 1)$. -/
theorem zhukovskyGreen_normal_deriv_bound {z : ℝ → ℂ} {r c S : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hS : 0 ≤ S)
    (hre : Tendsto (fun y ↦ (z y).re) (𝓝[>] 0) (𝓝 r))
    (him : Tendsto (fun y ↦ (z y).im / y) (𝓝[>] 0) (𝓝 c))
    (hle : ∀ᶠ y in 𝓝[>] 0, zhukovskyGreen (z y) ≤ S * y / 2) :
    c ^ 2 / (1 - r ^ 2) ≤ (S / 2) ^ 2 := by
  have him0 : Tendsto (fun y ↦ (z y).im) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun y ↦ ((z y).im / y) * y) (𝓝[>] 0) (𝓝 (c * 0)) :=
      him.mul (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_mul_cancel₀ _ hy.ne'
  have hu_le : ∀ᶠ y in 𝓝[>] 0,
      ((‖z y + 1‖ + ‖z y - 1‖) / 2 - 1) / y ^ 2 ≤ (Real.cosh (S * y / 2) - 1) / y ^ 2 := by
    filter_upwards [hle, self_mem_nhdsWithin] with y hy (hy_pos : 0 < y)
    have hcosh : (‖z y + 1‖ + ‖z y - 1‖) / 2 ≤ Real.cosh (S * y / 2) := by
      have h1 := one_le_zhukovsky_arg (z y)
      rw [← Real.cosh_arcosh h1, Real.cosh_le_cosh, abs_of_nonneg (Real.arcosh_nonneg h1),
        abs_of_nonneg (by positivity : 0 ≤ S * y / 2)]
      exact hy
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg y)
  have hlim_rhs : Tendsto (fun y : ℝ ↦ (Real.cosh (S * y / 2) - 1) / y ^ 2)
      (𝓝[>] 0) (𝓝 ((S / 2) ^ 2 / 2)) := by
    have hident : ∀ y : ℝ, Real.cosh (S * y / 2) - 1 = 2 * (Real.sinh (S * y / 4)) ^ 2 := by
      intro y
      rw [Real.cosh_eq, Real.sinh_eq]
      have h1 : Real.exp (S * y / 4) * Real.exp (S * y / 4) = Real.exp (S * y / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(S * y / 4)) * Real.exp (-(S * y / 4)) = Real.exp (-(S * y / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (S * y / 4) * Real.exp (-(S * y / 4)) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination -(h1 + h2) / 2 + h3
    have hsinh : Tendsto (fun y : ℝ ↦ Real.sinh (S * y / 4) / y) (𝓝[>] 0) (𝓝 (S / 4)) := by
      have hd : HasDerivAt (fun y : ℝ ↦ Real.sinh (S * y / 4)) (S / 4) 0 := by
        have hlin : HasDerivAt (fun y : ℝ ↦ S * y / 4) (S / 4) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul S).div_const 4
        have hcomp := (Real.hasDerivAt_sinh (S * 0 / 4)).comp (0 : ℝ) hlin
        simpa [Function.comp_def] using hcomp
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hsq := (hsinh.pow 2).const_mul 2
    rw [show 2 * (S / 4) ^ 2 = (S / 2) ^ 2 / 2 by ring] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [hident y]; field_simp [hy.ne']
  have hlim_lhs : Tendsto (fun y : ℝ ↦ ((‖z y + 1‖ + ‖z y - 1‖) / 2 - 1) / y ^ 2)
      (𝓝[>] 0) (𝓝 (c ^ 2 / (2 * (1 - r ^ 2)))) := by
    have hden1 : Tendsto (fun y ↦ ‖z y + 1‖ + ((z y).re + 1)) (𝓝[>] 0) (𝓝 (2 * (1 + r))) := by
      have hnorm : Tendsto (fun y ↦ ‖z y + 1‖) (𝓝[>] 0) (𝓝 (1 + r)) := by
        have hsq : Tendsto (fun y ↦ Real.sqrt (((z y).re + 1) ^ 2 + (z y).im ^ 2))
            (𝓝[>] 0) (𝓝 (Real.sqrt ((r + 1) ^ 2 + 0 ^ 2))) :=
          (((hre.add tendsto_const_nhds).pow 2).add (him0.pow 2)).sqrt
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith),
          show r + 1 = 1 + r by ring] at hsq
        refine hsq.congr fun y ↦ ?_
        rw [Complex.norm_def, normSq_apply]; simp [sq]
      have hadd := hnorm.add (hre.add (tendsto_const_nhds (x := (1 : ℝ))))
      rwa [show (1 + r) + (r + 1) = 2 * (1 + r) by ring] at hadd
    have hden2 : Tendsto (fun y ↦ ‖z y - 1‖ + (1 - (z y).re)) (𝓝[>] 0) (𝓝 (2 * (1 - r))) := by
      have hnorm : Tendsto (fun y ↦ ‖z y - 1‖) (𝓝[>] 0) (𝓝 (1 - r)) := by
        have hsq : Tendsto (fun y ↦ Real.sqrt ((1 - (z y).re) ^ 2 + (z y).im ^ 2))
            (𝓝[>] 0) (𝓝 (Real.sqrt ((1 - r) ^ 2 + 0 ^ 2))) :=
          (((tendsto_const_nhds.sub hre).pow 2).add (him0.pow 2)).sqrt
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)] at hsq
        refine hsq.congr fun y ↦ ?_
        rw [Complex.norm_def, normSq_apply]; simp [sq]; congr 1; ring
      have hadd := hnorm.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hre)
      rwa [show (1 - r) + (1 - r) = 2 * (1 - r) by ring] at hadd
    have hsum_inv : Tendsto (fun y ↦ (1 / (‖z y + 1‖ + ((z y).re + 1)) +
        1 / (‖z y - 1‖ + (1 - (z y).re))) / 2) (𝓝[>] 0) (𝓝 (1 / (2 * (1 - r ^ 2)))) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div hden1 (by linarith : 2 * (1 + r) ≠ 0)
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div hden2 (by linarith : 2 * (1 - r) ≠ 0)
      have hcomb := (h1.add h2).div_const 2
      have hlim_eq : (1 / (2 * (1 + r)) + 1 / (2 * (1 - r))) / 2 = 1 / (2 * (1 - r ^ 2)) := by
        have h1pr : 1 + r ≠ 0 := by linarith
        have h1mr : 1 - r ≠ 0 := by linarith
        have h1mr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
        field_simp [h1pr, h1mr, h1mr2]; ring
      rwa [hlim_eq] at hcomb
    have hprod := (him.pow 2).mul hsum_inv
    rw [show c ^ 2 * (1 / (2 * (1 - r ^ 2))) = c ^ 2 / (2 * (1 - r ^ 2)) by ring] at hprod
    refine hprod.congr' ?_
    have hpos1 : ∀ᶠ y in 𝓝[>] 0, 0 < ‖z y + 1‖ + ((z y).re + 1) :=
      hden1.eventually (isOpen_Ioi.mem_nhds (show (0 : ℝ) < 2 * (1 + r) by linarith))
    have hpos2 : ∀ᶠ y in 𝓝[>] 0, 0 < ‖z y - 1‖ + (1 - (z y).re) :=
      hden2.eventually (isOpen_Ioi.mem_nhds (show (0 : ℝ) < 2 * (1 - r) by linarith))
    filter_upwards [hpos1, hpos2, self_mem_nhdsWithin] with y hp1 hp2 (hy : 0 < y)
    have hsq1 : (‖z y + 1‖ - ((z y).re + 1)) * (‖z y + 1‖ + ((z y).re + 1)) = (z y).im ^ 2 := by
      have : ‖z y + 1‖ ^ 2 = ((z y).re + 1) ^ 2 + (z y).im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; simp [sq]
      nlinarith
    have hsq2 : (‖z y - 1‖ - (1 - (z y).re)) * (‖z y - 1‖ + (1 - (z y).re)) = (z y).im ^ 2 := by
      have : ‖z y - 1‖ ^ 2 = (1 - (z y).re) ^ 2 + (z y).im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; simp [sq]; ring
      nlinarith
    have hd1 := eq_div_of_mul_eq hp1.ne' hsq1
    have hd2 := eq_div_of_mul_eq hp2.ne' hsq2
    have hcomb : (‖z y + 1‖ + ‖z y - 1‖) / 2 - 1 =
        (z y).im ^ 2 * ((1 / (‖z y + 1‖ + ((z y).re + 1)) +
          1 / (‖z y - 1‖ + (1 - (z y).re))) / 2) := by
      have : (‖z y + 1‖ + ‖z y - 1‖) / 2 - 1 =
          ((‖z y + 1‖ - ((z y).re + 1)) + (‖z y - 1‖ - (1 - (z y).re))) / 2 := by ring
      rw [this, hd1, hd2]; ring
    rw [hcomb]; field_simp [hy.ne']
  have hle_lim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hu_le
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have heq : c ^ 2 / (2 * (1 - r ^ 2)) = (c ^ 2 / (1 - r ^ 2)) / 2 := by
    field_simp [h1mr2.ne']
  linarith

end Zhukovsky

/-! ### Vandermonde Power-Sum Dichotomy at the Origin -/

section Vandermonde

/-- Exponential representation of `Complex.genCirclePoly` on the open unit disk via the principal
logarithm. -/
theorem genCirclePoly_eq_exp_sum_log {n : ℕ} (θ s : Fin n → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    genCirclePoly θ s z = exp (∑ k : Fin n, (s k : ℂ) * log (1 - exp (-I * θ k) * z)) := by
  rw [genCirclePoly_def, exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hre : 0 < (1 - exp (-I * θ k) * z).re := by
    have hnorm : ‖exp (-I * θ k) * z‖ < 1 := by
      rw [norm_mul]
      have hexp : ‖exp (-I * θ k)‖ = 1 := by
        have : (-I * (θ k : ℂ)) = (-(θ k : ℝ) : ℝ) * I := by push_cast; ring
        rw [this, norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]; exact hz
    have hle : (exp (-I * θ k) * z).re ≤ ‖exp (-I * θ k) * z‖ := re_le_norm _
    simp only [sub_re, one_re]; linarith
  have hne : 1 - exp (-I * θ k) * z ≠ 0 := fun h0 ↦ by rw [h0] at hre; simp at hre
  rw [cpow_def_of_ne_zero hne, mul_comm]

private lemma norm_hasSum_le_of_le {f : ℕ → ℂ} {g : ℕ → ℝ} {a : ℂ} {b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hle : ∀ j, ‖f j‖ ≤ g j) : ‖a‖ ≤ b := by
  have hnorm_sum : Summable (fun j ↦ ‖f j‖) :=
    hg.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle hg.summable)

private lemma hasSum_genCircle_log_series {n : ℕ} (θ s : Fin n → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦
        -((∑ k : Fin n, (s k : ℂ) * exp (-I * θ k) ^ (j + 1)) / (j + 1 : ℂ) * z ^ (j + 1)))
      (∑ k : Fin n, (s k : ℂ) * log (1 - exp (-I * θ k) * z)) := by
  have hv_norm : ∀ k : Fin n, ‖exp (-I * θ k)‖ = 1 := fun k ↦ by
    have : (-I * (θ k : ℂ)) = (-(θ k : ℝ) : ℝ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have hterm : ∀ k : Fin n,
      HasSum (fun j : ℕ ↦
          -((s k : ℂ) * exp (-I * θ k) ^ (j + 1) / (j + 1 : ℂ) * z ^ (j + 1)))
        ((s k : ℂ) * log (1 - exp (-I * θ k) * z)) := by
    intro k
    have hnorm : ‖exp (-I * θ k) * z‖ < 1 := by rw [norm_mul, hv_norm k, one_mul]; exact hz
    have h1 := ((hasSum_taylorSeries_neg_log' hnorm).neg).mul_left (s k : ℂ)
    rw [neg_neg] at h1
    exact h1.congr_fun fun j ↦ by rw [mul_pow]; ring
  refine (hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).congr_fun fun j ↦ ?_
  rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]

private lemma norm_log_tail_le {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k) (m : ℕ)
    (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (hc_zero : ∀ r, 1 ≤ r → r < m → ∑ k : Fin n, (s k : ℂ) * exp (-I * θ k) ^ r = 0) :
    ‖(∑ k : Fin n, (s k : ℂ) * log (1 - exp (-I * θ k) * z)) -
      (-((∑ k : Fin n, (s k : ℂ) * exp (-I * θ k) ^ m) / (m : ℂ) * z ^ m))‖ ≤
      2 * (∑ k, s k) * ‖z‖ ^ (m + 1) := by
  set S : ℝ := ∑ k, s k
  set c : ℕ → ℂ := fun r ↦ ∑ k : Fin n, (s k : ℂ) * exp (-I * θ k) ^ r
  have hz1 : ‖z‖ < 1 := by linarith
  have hv_norm : ∀ k : Fin n, ‖exp (-I * θ k)‖ = 1 := fun k ↦ by
    have : (-I * (θ k : ℂ)) = (-(θ k : ℝ) : ℝ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have hsum := hasSum_genCircle_log_series θ s hz1
  have h1 := (hasSum_nat_add_iff' m).mpr hsum
  have hpre : ∑ i ∈ Finset.range m, -(c (i + 1) / (i + 1 : ℂ) * z ^ (i + 1)) =
      -(c m / (m : ℂ) * z ^ m) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range (m - 1), -(c (i + 1) / (i + 1 : ℂ) * z ^ (i + 1)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [show c (i + 1) = 0 from hc_zero (i + 1) (by omega) (by omega)]
        simp
    rw [h0, zero_add]
    have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by exact_mod_cast hm_eq.symm
    rw [show m - 1 + 1 = m by omega, hcast]
  rw [hpre] at h1
  have hshift : HasSum (fun j : ℕ ↦ -(c (m + 1 + j) / (m + 1 + j : ℂ) * z ^ (m + 1 + j)))
      ((∑ k : Fin n, (s k : ℂ) * log (1 - exp (-I * θ k) * z)) - (-(c m / (m : ℂ) * z ^ m))) :=
    h1.congr_fun fun j ↦ by
      have hidx : j + m + 1 = m + 1 + j := by omega
      have hcast : ((j + m : ℕ) : ℂ) + 1 = (m : ℂ) + 1 + (j : ℂ) := by push_cast; ring
      rw [hidx, hcast]
  have hgeom : HasSum (fun j : ℕ ↦ S * ‖z‖ ^ (m + 1 + j))
      (S * ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one (norm_nonneg z) hz1).mul_left (S * ‖z‖ ^ (m + 1))).congr_fun
      fun j ↦ by rw [pow_add]; ring
  have hle := norm_hasSum_le_of_le hshift hgeom fun j ↦ by
    rw [norm_neg, norm_mul, norm_div, norm_pow]
    have hc_le : ‖c (m + 1 + j)‖ ≤ S := by
      calc ‖c (m + 1 + j)‖ ≤ ∑ k : Fin n, ‖(s k : ℂ) * exp (-I * θ k) ^ (m + 1 + j)‖ :=
            norm_sum_le _ _
        _ = ∑ k : Fin n, s k := Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, norm_pow, hv_norm k, one_pow, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by linarith [hs k])]
    have hj1 : (1 : ℝ) ≤ ‖(m + 1 + j : ℂ)‖ := by
      have : (m + 1 + j : ℂ) = (((m + 1 + j : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact_mod_cast (show 1 ≤ m + 1 + j by omega)
    have hdiv : ‖c (m + 1 + j)‖ / ‖(m + 1 + j : ℂ)‖ ≤ S :=
      (div_le_self (norm_nonneg _) hj1).trans hc_le
    exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (norm_nonneg z) _)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by linarith [hs k]
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  calc ‖(∑ k : Fin n, (s k : ℂ) * log (1 - exp (-I * θ k) * z)) - (-(c m / (m : ℂ) * z ^ m))‖
      ≤ S * ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹ := hle
    _ ≤ S * ‖z‖ ^ (m + 1) * 2 := by gcongr
    _ = 2 * S * ‖z‖ ^ (m + 1) := by ring

private lemma poly_form_of_power_sums_zero {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (hc_zero : ∀ r, 1 ≤ r → r < n → ∑ k : Fin n, exp (-I * θ k) ^ r = 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      (∀ z : ℂ, genCircleMod θ (fun _ ↦ 1) z = ‖1 + a * z ^ n‖) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, genCircleDerivMod θ (fun _ ↦ 1) z = n) := by
  let v : Fin n → ℂ := fun k ↦ exp (-I * θ k)
  have hv_norm : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    have : (-I * (θ k : ℂ)) = (-(θ k : ℝ) : ℝ) * I := by push_cast; ring
    dsimp only [v]; rw [this, norm_exp_ofReal_mul_I]
  let P : Polynomial ℂ := ∏ k : Fin n, (1 - Polynomial.C (v k) * Polynomial.X)
  have hP_eval : ∀ z : ℂ, P.eval z = ∏ k : Fin n, (1 - v k * z) := fun z ↦ by
    simp [P, Polynomial.eval_prod]
  have hdeg_factor : ∀ k : Fin n, (1 - Polynomial.C (v k) * Polynomial.X).natDegree ≤ 1 := fun k ↦
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hP_deg : P.natDegree ≤ n := by
    calc P.natDegree ≤ ∑ k : Fin n, (1 - Polynomial.C (v k) * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k : Fin n, 1 := by exact Finset.sum_le_sum fun k _ ↦ hdeg_factor k
      _ = n := by simp
  have hP_zero : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP_eval 0]
    simp
  have hP_top : P.coeff n = (-1 : ℂ) ^ n * ∏ k : Fin n, v k := by
    have hlead : ∀ fs : Finset (Fin n),
        (∏ k ∈ fs, (1 - Polynomial.C (v k) * Polynomial.X)).coeff fs.card =
          (-1 : ℂ) ^ fs.card * ∏ k ∈ fs, v k := by
      intro fs
      induction fs using Finset.induction_on with
      | empty => simp
      | @insert a fs ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          Finset.prod_insert ha, pow_succ']
        set Q := ∏ k ∈ fs, (1 - Polynomial.C (v k) * Polynomial.X)
        have hQ_deg : Q.natDegree ≤ fs.card := by
          calc Q.natDegree ≤ ∑ k ∈ fs, (1 - Polynomial.C (v k) * Polynomial.X).natDegree :=
                Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _k ∈ fs, 1 := by exact Finset.sum_le_sum fun k _ ↦ hdeg_factor k
            _ = fs.card := by simp
        have hQ_gt : Q.coeff (fs.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, hQ_gt, zero_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih]
        ring
    simpa [P] using hlead Finset.univ
  set a : ℂ := P.coeff n
  have ha_norm : ‖a‖ = 1 := by
    rw [hP_top, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    exact Finset.prod_eq_one fun k _ ↦ hv_norm k
  have hL_bound : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ‖∑ k : Fin n, (1 : ℂ) * log (1 - v k * z)‖ ≤ 3 * (n : ℝ) * ‖z‖ ^ n := by
    intro z hz
    have htail := norm_log_tail_le θ (fun _ ↦ 1) (fun _ ↦ le_rfl) n hn hz
      (fun r hr1 hrn ↦ by simpa using hc_zero r hr1 hrn)
    have hS : (∑ _k : Fin n, (1 : ℝ)) = n := by simp
    simp only [hS, ofReal_one] at htail
    have hlead : ‖-((∑ k : Fin n, (1 : ℂ) * v k ^ n) / (n : ℂ) * z ^ n)‖ ≤ (n : ℝ) * ‖z‖ ^ n := by
      rw [norm_neg, norm_mul, norm_div, norm_pow]
      have hsum_le : ‖∑ k : Fin n, (1 : ℂ) * v k ^ n‖ ≤ n := by
        calc ‖∑ k : Fin n, (1 : ℂ) * v k ^ n‖ ≤ ∑ k : Fin n, ‖(1 : ℂ) * v k ^ n‖ := norm_sum_le _ _
          _ = n := by simp [hv_norm]
      have hn1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast hn
      have hdiv : ‖∑ k : Fin n, (1 : ℂ) * v k ^ n‖ / ‖(n : ℂ)‖ ≤ n :=
        (div_le_self (norm_nonneg _) hn1).trans hsum_le
      exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (norm_nonneg z) n)
    have hpow_le : ‖z‖ ^ (n + 1) ≤ ‖z‖ ^ n := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) n) (by linarith)
    have htri := norm_le_norm_sub_add (∑ k : Fin n, (1 : ℂ) * log (1 - v k * z))
      (-((∑ k : Fin n, (1 : ℂ) * v k ^ n) / (n : ℂ) * z ^ n))
    have h2 : 2 * (n : ℝ) * ‖z‖ ^ (n + 1) ≤ 2 * (n : ℝ) * ‖z‖ ^ n := by gcongr
    dsimp only [v] at hlead htri ⊢
    linarith
  have hP_o : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖P.eval (t : ℂ) - 1‖ ≤ (6 * (n : ℝ)) * t ^ n := by
    have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (by norm_num))
    have ht2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 3 * (n : ℝ) * t ^ n ≤ 1 := by
      have hlim : Tendsto (fun t : ℝ ↦ 3 * (n : ℝ) * t ^ n) (𝓝[>] 0) (𝓝 0) := by
        have hpow : Tendsto (fun t : ℝ ↦ t ^ n) (𝓝 0) (𝓝 (0 ^ n)) :=
          (continuous_pow n).tendsto 0
        rw [zero_pow hn.ne'] at hpow
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hpow.const_mul (3 * (n : ℝ)))
      exact hlim.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, ht1, ht2] with t (ht0 : 0 < t) ht_half htC
    have hnt : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
    have hL := hL_bound (t : ℂ) (by linarith)
    rw [hnt] at hL
    have hPe : P.eval (t : ℂ) = exp (∑ k : Fin n, (1 : ℂ) * log (1 - v k * (t : ℂ))) := by
      have := genCirclePoly_eq_exp_sum_log θ (fun _ ↦ 1) (z := (t : ℂ)) (by linarith)
      rw [genCirclePoly_def] at this
      rw [hP_eval]
      simpa [v] using this
    rw [hPe]
    have hexp_b := norm_exp_sub_one_le (hL.trans htC)
    linarith
  have hP_mid : ∀ j : ℕ, 1 ≤ j → j < n → P.coeff j = 0 := by
    intro j hj1 hjn
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hsum_P : ∀ t : ℝ, P.eval (t : ℂ) - 1 =
          ∑ i ∈ Finset.Icc j n, P.coeff i * (t : ℂ) ^ i := by
        intro t
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg),
          Finset.sum_range_succ', hP_zero, pow_zero, mul_one, add_sub_cancel_right]
        have hsub : Finset.Icc j n ⊆ (Finset.range n).image Nat.succ := by
          intro i hi; rw [Finset.mem_Icc] at hi
          exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
        rw [← Finset.sum_image (f := fun i ↦ P.coeff i * (t : ℂ) ^ i) (g := Nat.succ)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)]
        symm
        refine Finset.sum_subset hsub fun i hi hi' ↦ ?_
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at hi'
        rw [ih (r + 1) (by omega) (by omega) (by omega), zero_mul]
      have hlim0 : Tendsto (fun t : ℝ ↦ (P.eval (t : ℂ) - 1) / (t : ℂ) ^ j) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun t : ℝ ↦ 6 * (n : ℝ) * t ^ (n - j)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, hP_o] with t (ht : 0 < t) ho
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_div, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ (pow_pos ht j)]
          have hpow_eq : t ^ n = t ^ (n - j) * t ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjn.le]
          calc ‖P.eval (t : ℂ) - 1‖ ≤ 6 * (n : ℝ) * t ^ n := ho
            _ = 6 * (n : ℝ) * t ^ (n - j) * t ^ j := by rw [hpow_eq]; ring
        · have hpow : Tendsto (fun t : ℝ ↦ t ^ (n - j)) (𝓝 0) (𝓝 (0 ^ (n - j))) :=
            (continuous_pow (n - j)).tendsto 0
          rw [zero_pow (by omega)] at hpow
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hpow.const_mul (6 * (n : ℝ)))
      have hlim1 : Tendsto (fun t : ℝ ↦ (P.eval (t : ℂ) - 1) / (t : ℂ) ^ j)
          (𝓝[>] 0) (𝓝 (P.coeff j)) := by
        have hfin : Tendsto (fun t : ℝ ↦
            P.coeff j + ∑ i ∈ Finset.Ioc j n, P.coeff i * (t : ℂ) ^ (i - j))
            (𝓝[>] 0) (𝓝 (P.coeff j + ∑ _i ∈ Finset.Ioc j n, (0 : ℂ))) := by
          refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i hi ↦ ?_)
          have hij : 0 < i - j := by rw [Finset.mem_Ioc] at hi; omega
          have hpow : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (i - j)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (i - j))) :=
            ((continuous_pow (i - j)).comp continuous_ofReal).tendsto 0
          rw [zero_pow hij.ne'] at hpow
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hpow.const_mul (P.coeff i))
        simp only [Finset.sum_const_zero, add_zero] at hfin
        refine hfin.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
        rw [hsum_P t, Finset.sum_div]
        have hsplit : Finset.Icc j n = insert j (Finset.Ioc j n) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hsplit, Finset.sum_insert (by simp), mul_div_cancel_right₀ _ (pow_ne_zero j ht0)]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ioc] at hi
        rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ ht0 hi.1.le]
      exact tendsto_nhds_unique hlim1 hlim0
  have hP_form : P = 1 + Polynomial.C a * Polynomial.X ^ n := by
    ext i
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
    by_cases hi0 : i = 0
    · subst hi0; simp [hP_zero, hn.ne]
    · by_cases hin : i = n
      · subst hin; simp [a, hn.ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hi0 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hin h).elim), zero_add]
        rcases lt_or_gt_of_ne hin with hlt | hgt
        · exact hP_mid i (Nat.pos_of_ne_zero hi0) hlt
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg hgt)
  have hpoly_eq : ∀ u : ℂ, genCirclePoly θ (fun _ ↦ 1) u = 1 + a * u ^ n := by
    intro u
    rw [genCirclePoly_def]
    have hprod_eq : (∏ k : Fin n, (1 - exp (-I * θ k) * u) ^ ((1 : ℝ) : ℂ)) = P.eval u := by
      rw [hP_eval]; exact Finset.prod_congr rfl fun k _ ↦ by simp [v]
    rw [hprod_eq, hP_form, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨a, ha_norm, fun z ↦ by rw [← norm_genCirclePoly, hpoly_eq], fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have hderiv_eq : ∀ w ∈ ball (0 : ℂ) 1, genCircleDerivMod θ (fun _ ↦ 1) w = n * ‖w‖ ^ (n - 1) := by
    intro w hw
    rw [← norm_deriv_genCirclePoly θ (fun _ ↦ 1) hw, show genCirclePoly θ (fun _ ↦ 1) =
      fun u ↦ 1 + a * u ^ n from funext hpoly_eq]
    have hd : HasDerivAt (fun u : ℂ ↦ 1 + a * u ^ n) (a * ((n : ℂ) * w ^ (n - 1))) w := by
      have h1 := (hasDerivAt_const w (1 : ℂ)).add ((hasDerivAt_pow n w).const_mul a)
      simpa [Pi.add_def] using h1
    rw [hd.deriv, norm_mul, norm_mul, norm_pow, ha_norm, one_mul, Complex.norm_natCast]
  have htz : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * z) := by fun_prop
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun t : ℝ ↦ genCircleDerivMod θ (fun _ ↦ 1) ((t : ℂ) * z))
      (𝓝[<] 1) (𝓝 (genCircleDerivMod θ (fun _ ↦ 1) z)) :=
    ((continuous_genCircleDerivMod (fun _ ↦ le_rfl)).continuousAt (x := z)).tendsto.comp htz
  have hlim2 : Tendsto (fun t : ℝ ↦ genCircleDerivMod θ (fun _ ↦ 1) ((t : ℂ) * z))
      (𝓝[<] 1) (𝓝 (n : ℝ)) := by
    have hlim_t : Tendsto (fun t : ℝ ↦ (n : ℝ) * t ^ (n - 1)) (𝓝[<] 1) (𝓝 (n : ℝ)) := by
      simpa using (((continuous_pow (n - 1)).tendsto (1 : ℝ)).const_mul (n : ℝ)).mono_left
        nhdsWithin_le_nhds
    refine hlim_t.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)] with t (ht1 : t < 1)
      (ht0 : 0 < t)
    have hw : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      simp [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, hz_norm, ht1]
    rw [hderiv_eq _ hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, hz_norm,
      mul_one]
  exact tendsto_nhds_unique hlim1 hlim2

/-- Vandermonde power-sum dichotomy for generalized unit-circle polynomials with pairwise distinct
zeros and exponents $s_k \ge 1$. -/
theorem genCircle_vandermonde_dichotomy {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ)
    (hs : ∀ k, 1 ≤ s k) (hinj : Function.Injective (fun k ↦ exp (I * θ k))) :
    ((∀ k, s k = 1) ∧ ∃ a : ℂ, ‖a‖ = 1 ∧
        (∀ z : ℂ, genCircleMod θ s z = ‖1 + a * z ^ n‖) ∧
        (∀ z ∈ sphere (0 : ℂ) 1, genCircleDerivMod θ s z = n)) ∨
      (∃ x₁ : ℝ, ∀ᶠ y in atTop,
        1 + Real.exp (-(∑ k, s k) * y) < genCircleMod θ s (exp (I * (x₁ + I * y)))) := by
  classical
  let v : Fin n → ℂ := fun k ↦ exp (-I * θ k)
  have hv_inj : Function.Injective v := by
    intro i j hij
    apply hinj
    dsimp only
    have hi : exp (I * θ i) = (v i)⁻¹ := by dsimp only [v]; rw [← exp_neg]; congr 1; ring
    have hj : exp (I * θ j) = (v j)⁻¹ := by dsimp only [v]; rw [← exp_neg]; congr 1; ring
    rw [hi, hj, hij]
  let c : ℕ → ℂ := fun m ↦ ∑ k : Fin n, (s k : ℂ) * (v k) ^ m
  have hexists_ne : ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ c m ≠ 0 := by
    by_contra h0; push Not at h0
    have hvec : (fun k : Fin n ↦ (s k : ℂ) * v k) = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv_inj fun i ↦ ?_
      convert h0 (i.1 + 1) (by omega) (by omega) using 1
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    have h0k := congrFun hvec ⟨0, hn⟩
    simp only [Pi.zero_apply, mul_eq_zero, ofReal_eq_zero] at h0k
    rcases h0k with hs0 | hv0
    · linarith [hs ⟨0, hn⟩]
    · exact exp_ne_zero _ hv0
  let m₀ := Nat.find hexists_ne
  have hm₀_spec := Nat.find_spec hexists_ne
  have hm₀_ge : 1 ≤ m₀ := hm₀_spec.1
  have hm₀_le : m₀ ≤ n := hm₀_spec.2.1
  have hc_m₀ : c m₀ ≠ 0 := hm₀_spec.2.2
  have hc_lt : ∀ m, 1 ≤ m → m < m₀ → c m = 0 := fun m hm1 hmlt ↦ by
    by_contra hne; exact Nat.find_min hexists_ne hmlt ⟨hm1, le_trans hmlt.le hm₀_le, hne⟩
  set S : ℝ := ∑ k, s k
  have hn_le_S : (n : ℝ) ≤ S := by
    have : (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) := by simp
    rw [this]; exact Finset.sum_le_sum fun k _ ↦ hs k
  have hm₀_le_S : (m₀ : ℝ) ≤ S := le_trans (by exact_mod_cast hm₀_le) hn_le_S
  rcases eq_or_lt_of_le hm₀_le_S with hEq | hLt
  · left
    have hm₀_eq_n : m₀ = n := by
      have : (m₀ : ℝ) ≤ n := by exact_mod_cast hm₀_le
      exact_mod_cast (le_antisymm this (by linarith) : (m₀ : ℝ) = n)
    have hS_eq_n : S = n := by rw [← hEq, hm₀_eq_n]
    have hs_one : ∀ k : Fin n, s k = 1 := by
      intro k; by_contra hne
      have hsum_gt : (n : ℝ) < S := by
        have : (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
        rw [this]
        exact Finset.sum_lt_sum (fun j _ ↦ hs j)
          ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hs k) (Ne.symm hne)⟩
      linarith
    have hc_one : ∀ r, 1 ≤ r → r < n → ∑ k : Fin n, exp (-I * θ k) ^ r = 0 := by
      intro r hr1 hrn
      have := hc_lt r hr1 (hm₀_eq_n ▸ hrn)
      simpa [c, v, hs_one] using this
    obtain ⟨a, ha_norm, hmod, hderiv⟩ := poly_form_of_power_sums_zero hn θ hc_one
    have hs_fn : s = fun _ ↦ 1 := funext hs_one
    exact ⟨hs_one, a, ha_norm, by simpa [hs_fn] using hmod, by simpa [hs_fn] using hderiv⟩
  · right
    let a₀ : ℂ := -(c m₀ / (m₀ : ℂ))
    have ha₀_ne : a₀ ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc_m₀ (Nat.cast_ne_zero.mpr (by omega)))
    have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
    let x₁ : ℝ := -arg a₀ / (m₀ : ℝ)
    refine ⟨x₁, ?_⟩
    have hphase : a₀ * exp (I * (m₀ : ℂ) * (x₁ : ℂ)) = (‖a₀‖ : ℂ) := by
      have hm₀_ne : (m₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : I * (m₀ : ℂ) * (x₁ : ℂ) = -((arg a₀ : ℂ) * I) := by
        dsimp only [x₁]; push_cast; field_simp [hm₀_ne]
      rw [harg, exp_neg]
      calc a₀ * (exp ((arg a₀ : ℂ) * I))⁻¹
          = (‖a₀‖ : ℂ) * exp ((arg a₀ : ℂ) * I) * (exp ((arg a₀ : ℂ) * I))⁻¹ := by
            rw [norm_mul_exp_arg_mul_I]
        _ = (‖a₀‖ : ℂ) := mul_inv_cancel_right₀ (exp_ne_zero _) _
    have hlim_tail : Tendsto (fun y : ℝ ↦
        2 * S * Real.exp (-y) + Real.exp (-(S - (m₀ : ℝ)) * y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ 2 * S * Real.exp (-y)) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * S)
      have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-(S - (m₀ : ℝ)) * y)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        simpa using
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by linarith : 0 < S - m₀)) tendsto_id
      simpa using h1.add h2
    filter_upwards [eventually_ge_atTop (max (Real.log 2) 1),
      hlim_tail.eventually (Iio_mem_nhds ha₀_pos)] with y hy hsmall
    have hy_log : Real.log 2 ≤ y := le_trans (le_max_left _ _) hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hy)
    set z := exp (I * (x₁ + I * y))
    have hz_norm : ‖z‖ = Real.exp (-y) := by
      dsimp only [z]
      have : I * ((x₁ : ℂ) + I * (y : ℂ)) = (-y : ℝ) + (x₁ : ℝ) * I := by
        push_cast; ring_nf; simp [I_sq]; ring
      rw [this, norm_exp]; simp
    have hz_half : ‖z‖ ≤ 1 / 2 := by
      rw [hz_norm, Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos y) two_pos]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ Real.exp y := Real.exp_le_exp.mpr hy_log
    have hz_lt1 : ‖z‖ < 1 := by linarith
    have hterm_m₀ : a₀ * z ^ m₀ = (‖a₀‖ : ℂ) * (Real.exp (-((m₀ : ℝ) * y)) : ℂ) := by
      have hzpow : z ^ m₀ = exp (I * (m₀ : ℂ) * (x₁ : ℂ)) * (Real.exp (-((m₀ : ℝ) * y)) : ℂ) := by
        dsimp only [z]
        rw [← exp_nat_mul, ofReal_exp, ← exp_add]
        congr 1; push_cast; ring_nf; simp [I_sq]; ring
      rw [hzpow, ← mul_assoc, hphase]
    have htail := norm_log_tail_le θ s hs m₀ hm₀_ge hz_half hc_lt
    have hpow_exp : ‖z‖ ^ (m₀ + 1) = Real.exp (-((m₀ : ℝ) * y)) * Real.exp (-y) := by
      rw [hz_norm, pow_succ, ← Real.exp_nat_mul]; congr 2; ring
    rw [hpow_exp] at htail
    set L := ∑ k : Fin n, (s k : ℂ) * log (1 - v k * z)
    have hlead_eq : -((∑ k : Fin n, (s k : ℂ) * exp (-I * θ k) ^ m₀) / (m₀ : ℂ) * z ^ m₀) =
        (‖a₀‖ : ℂ) * (Real.exp (-((m₀ : ℝ) * y)) : ℂ) := by
      rw [← hterm_m₀]; dsimp only [a₀, c, v]; ring
    rw [hlead_eq] at htail
    have hre_ge : ‖a₀‖ * Real.exp (-((m₀ : ℝ) * y)) -
        2 * S * (Real.exp (-((m₀ : ℝ) * y)) * Real.exp (-y)) ≤ L.re := by
      have hdiff : (L - (‖a₀‖ : ℂ) * (Real.exp (-((m₀ : ℝ) * y)) : ℂ)).re =
          L.re - ‖a₀‖ * Real.exp (-((m₀ : ℝ) * y)) := by
        simp only [sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h2 := hdiff ▸ abs_re_le_norm (L - (‖a₀‖ : ℂ) * (Real.exp (-((m₀ : ℝ) * y)) : ℂ))
      linarith [(abs_le.mp (h2.trans htail)).1]
    have hexp_fact2 : Real.exp (-S * y) =
        Real.exp (-((m₀ : ℝ) * y)) * Real.exp (-(S - (m₀ : ℝ)) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hgt : Real.exp (-S * y) < L.re := by
      have hpos_m : 0 < Real.exp (-((m₀ : ℝ) * y)) := Real.exp_pos _
      rw [hexp_fact2]; nlinarith
    rw [← norm_genCirclePoly, genCirclePoly_eq_exp_sum_log θ s hz_lt1, norm_exp]
    linarith [Real.add_one_le_exp L.re]

end Vandermonde

end Complex
