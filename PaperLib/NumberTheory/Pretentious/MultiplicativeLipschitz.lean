module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Pretentious.HalaszTheorem
public import PaperLib.NumberTheory.Pretentious.PrimePhaseAveraging

import PaperLib.NumberTheory.Pretentious.Halasz
import PaperLib.NumberTheory.Pretentious.Lipschitz
import PaperLib.NumberTheory.Pretentious.ShiftedBound
import PaperLib.NumberTheory.Pretentious.ShiftedMeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multiplicative Lipschitz Decay (Granville–Soundararajan)

Unconditional proof under standard Lean axioms of Granville–Soundararajan multiplicative Lipschitz
decay
(`[GSDecay, Thm. 1 & Thm. 4]`) with sharp exponent $1 - 2/\pi$ for $1$-bounded completely
multiplicative functions $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$:

1. **Shifted comparison (`[GSDecay, Thm. 1]`)**:
   `Pretentious.exists_norm_mean_sub_rpow_I_mul_mean_le_of_isMinOn` and
   `Pretentious.exists_norm_mean_sub_rpow_I_mul_mean_le` prove that for any $x \ge 3$,
   $\lambda \in (0, 1]$, and $x^{1-\lambda} \le y \le x$, if $t_1$ minimizes
   $t \mapsto \mathbb{D}^2(f, n^{it}; x)$ on $[-T, T]$ (with $(\log x)^2 \le T$ and
   $|t_1| \le 2 (\log x)^2$), then
   $$\left\|\frac{1}{x} \sum_{1 \le n \le x} f(n)
       - \left(\frac{x}{y}\right)^{i t_1} \frac{1}{y} \sum_{1 \le n \le y} f(n)\right\|
     \le C \left(\lambda^{1 - 2/\pi} \log\frac{e}{\lambda}
       + \frac{(\log(\log x + 2))^2}{(\log x)^{1 - 2/\pi}}\right).$$
2. **Twisted and real-valued unshifted comparison (`[GSDecay, Thm. 4]`)**:
   - `Pretentious.exists_norm_mean_sub_archTwist_div_le` gives the twisted shifted comparison for
     $\frac{1}{x}\sum_{n \le x} f(n) n^{-i t_0}$ and $\frac{1}{y}\sum_{n \le y} f(n) n^{-i t_0}$.
   - `Pretentious.exists_norm_mean_sub_archTwist_div_le_of_distanceSq_le` drops the phase
     factor $(x/y)^{i s_1}$ under a pretentious-distance bound
     $\mathbb{D}^2(f, n^{it_0}; x) \le M_0$.
   - `Pretentious.exists_norm_mean_sub_mean_le` ($t_0 = 0$ minimizer specialization) and
     `Pretentious.exists_norm_mean_sub_mean_le_of_im_eq_zero` (unconditional for real-valued $f$,
     `[GSDecay, Thm. 4]`) bound the unshifted difference directly.
3. **Phase-factor necessity witness**:
   `Pretentious.exists_archTwist_norm_mean_sub_ge_one` constructs `archTwist 1` showing that the
   phase factor $(x/y)^{i t_1}$ (or a minimizer/real-valuedness hypothesis) cannot be omitted.

## Main declarations

* `Pretentious.exists_norm_mean_sub_rpow_I_mul_mean_le_of_isMinOn`
* `Pretentious.exists_norm_mean_sub_rpow_I_mul_mean_le`
* `Pretentious.exists_norm_mean_sub_archTwist_div_le`
* `Pretentious.exists_norm_mean_sub_archTwist_div_le_of_distanceSq_le`
* `Pretentious.exists_norm_mean_sub_mean_le`
* `Pretentious.exists_norm_mean_sub_mean_le_of_im_eq_zero`
* `Pretentious.exists_archTwist_norm_mean_sub_ge_one`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology ComplexConjugate

namespace Pretentious

section Helpers

private noncomputable def lipAlpha : ℝ := 1 - 2 / Real.pi

private lemma lipAlpha_pos : 0 < lipAlpha := by
  dsimp only [lipAlpha]
  have h : 2 / Real.pi < 2 / 3 := by gcongr; exact Real.pi_gt_three
  linarith

private lemma lipAlpha_lt_half : lipAlpha < 1 / 2 := by
  dsimp only [lipAlpha]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h : 1 / 2 < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  linarith

private lemma log_gt_one_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (h1.trans_le hx)

private lemma log_log_add_two_gt_one {L : ℝ} (hL : 1 < L) : 1 < Real.log (L + 2) := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith)

private lemma norm_sum_Icc_div_le_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) / u‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_le_one (by linarith)]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
    (by simpa using Nat.floor_le (by linarith))

end Helpers

/-! ### Section 1: Shifted multiplicative Lipschitz decay (`[GSDecay, Thm. 1]`) -/

section ShiftedDecay

/-- **Granville–Soundararajan shifted multiplicative Lipschitz decay**: there exists an absolute
constant $C > 0$ such that for every $1$-bounded completely multiplicative
$f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, all $x \ge 3$, $\lambda \in (0, 1]$,
$x^{1-\lambda} \le y \le x$, $T \ge (\log x)^2$, and $t_1 \in [-T, T]$ with
$|t_1| \le 2 (\log x)^2$ minimizing $t \mapsto \mathbb{D}^2(f, n^{it}; x)$ on $[-T, T]$,
$$\left\|\frac{1}{x} \sum_{1 \le n \le x} f(n)
    - \left(\frac{x}{y}\right)^{i t_1} \frac{1}{y} \sum_{1 \le n \le y} f(n)\right\|
  \le C \left(\lambda^{1 - 2/\pi} \log\frac{e}{\lambda}
    + \frac{(\log(\log x + 2))^2}{(\log x)^{1 - 2/\pi}}\right).$$ -/
theorem exists_norm_mean_sub_rpow_I_mul_mean_le_of_isMinOn :
    ∃ C > 0, ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x y lam T t₁ : ℝ}, 3 ≤ x → 0 < lam → lam ≤ 1 →
        x ^ (1 - lam) ≤ y → y ≤ x → (Real.log x) ^ 2 ≤ T →
        t₁ ∈ Set.Icc (-T) T → |t₁| ≤ 2 * (Real.log x) ^ 2 →
        IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₁ →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x -
            ((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ)) *
              ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y)‖ ≤
          C * (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
            (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  obtain ⟨C_hmt, hC_hmt, hHMT⟩ := exists_halasz_montgomery_tenenbaum_of_isMinOn
  obtain ⟨C_dy, c_cos, hC_dy, hc_cos, hdy⟩ := dyadic_integral_norm_shifted_diff_le
  set K_z0 : ℝ := max 2 (16 * c_cos)
  set C_hmt_bd : ℝ := C_hmt * (Real.exp (0 + 5) * 4 * K_z0 ^ (1 - 2 / Real.pi) + 5)
  set C_lip : ℝ := 240 * K_z0 ^ (1 - 2 / Real.pi) + 120 * C_dy +
    240 * C_dy * K_z0 ^ (1 - 2 / Real.pi) + 45000 * Real.exp 2 + 1722
  set C_all : ℝ := max (max 1000 (32 * c_cos)) (max C_hmt_bd C_lip)
  refine ⟨C_all, by positivity, fun {f} hf_cm hf {x y lam T t₁} hx hlam0 hlam1 hyx_lo hyx hT
      ht1_mem ht1_bd hmin ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hy_ge1 : 1 ≤ y :=
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (sub_nonneg.mpr hlam1)).trans hyx_lo
  have hy_pos : 0 < y := by linarith
  have hnorm_phase : ‖((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx_pos hy_pos)]; simp
  have hlhs_le2 : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x -
      ((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y)‖ ≤ 2 := by
    calc ‖_‖ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x‖ +
          ‖((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ))‖ *
            ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ 1 + 1 * 1 := by
          rw [hnorm_phase]; gcongr
          · exact norm_sum_Icc_div_le_one hf (by linarith)
          · exact norm_sum_Icc_div_le_one hf hy_ge1
      _ = 2 := by norm_num
  have hlog_elam : 1 ≤ Real.log (Real.exp 1 / lam) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hlam0.ne', Real.log_exp]
    linarith [Real.log_nonpos hlam0.le hlam1]
  have hrhs_nn : 0 ≤ lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
      (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi) := by
    have : 0 < Real.log x := zero_lt_one.trans (log_gt_one_of_three_le hx)
    positivity
  by_cases hcut : Real.log x ≤ 500 ∨ 1 / 2 < lam ∨
      Real.log x ≤ max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2)
  · exact (norm_le_two_bound_of_cutoff hlhs_le2 hx hlam0 hlam1 hc_cos hcut).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
  push Not at hcut
  rcases hcut with ⟨hL500, hlam_half, hlogz0_lt⟩
  set δ₁ : ℝ := max lam (max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) / Real.log x)
  obtain ⟨hδ1_pos, hδ1_lt1, _, _, hδ1_err⟩ :=
    delta1_props hL500 hlam0 hlam_half hlogz0_lt
  by_cases hM_large : (1 - 2 / Real.pi) * Real.log (1 / δ₁) < distanceSq f (archTwist t₁) x
  · have hnorm_sum : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x -
          ((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y)‖ ≤
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y := by
      calc ‖_‖ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x‖ +
            ‖((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ))‖ *
              ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ = ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y := by
            rw [hnorm_phase, one_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hx_pos.le, Real.norm_of_nonneg hy_pos.le]
    have hbd := hmt_large_distance_bound hC_hmt hHMT hf_cm hf hx hL500 hlam0 hlam1 hlam_half
      hyx_lo hyx hT ht1_mem hmin hδ1_pos hδ1_lt1 hδ1_err le_rfl (by linarith)
    exact hnorm_sum.trans (hbd.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hrhs_nn))
  · push Not at hM_large
    exact (dyadic_shell_decay_le hC_dy hdy hf_cm hf hx hL500 hlam0 hlam1 hlam_half hyx_lo
      hyx hlogz0_lt ht1_bd hM_large).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hrhs_nn)

/-- **Granville–Soundararajan shifted multiplicative Lipschitz decay**, existential minimizer
form. -/
theorem exists_norm_mean_sub_rpow_I_mul_mean_le :
    ∃ C > 0, ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x y lam : ℝ}, 3 ≤ x → 0 < lam → lam ≤ 1 →
        x ^ (1 - lam) ≤ y → y ≤ x →
        ∃ t₁ ∈ Set.Icc (-(Real.log x) ^ 2) ((Real.log x) ^ 2),
          IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x)
            (Set.Icc (-(Real.log x) ^ 2) ((Real.log x) ^ 2)) t₁ ∧
          ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x -
              ((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ)) *
                ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y)‖ ≤
            C * (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
              (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  obtain ⟨C, hC, hThm⟩ := exists_norm_mean_sub_rpow_I_mul_mean_le_of_isMinOn
  refine ⟨C, hC, fun {f} hf_cm hf {x y lam} hx hlam0 hlam1 hyx_lo hyx ↦ ?_⟩
  obtain ⟨t₁, ht1_mem, hmin⟩ :=
    exists_isMinOn_distanceSq_archTwist f x (T := (Real.log x) ^ 2) (by positivity)
  have ht1_bd : |t₁| ≤ 2 * (Real.log x) ^ 2 := by
    have h1 : |t₁| ≤ (Real.log x) ^ 2 := abs_le.mpr (Set.mem_Icc.mp ht1_mem)
    nlinarith [sq_nonneg (Real.log x)]
  exact ⟨t₁, ht1_mem, hmin, hThm hf_cm hf hx hlam0 hlam1 hyx_lo hyx le_rfl ht1_mem ht1_bd hmin⟩

end ShiftedDecay

/-! ### Section 2: Twisted, distance-bounded, and real-valued comparisons (`[GSDecay, Thm. 4]`) -/

section UnshiftedDecay

private lemma pmul_archTwist_norm_le_one {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (t₀ : ℝ) (n : ℕ) : ‖(f.pmul (archTwist t₀)) n‖ ≤ 1 := by
  rw [ArithmeticFunction.pmul_apply, norm_mul]
  exact (mul_le_mul (hf n) (norm_archTwist_le_one t₀ n) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

private lemma distanceSq_pmul_archTwist_eq {f : ArithmeticFunction ℂ} (t₀ s : ℝ) (x : ℝ) :
    distanceSq (f.pmul (archTwist (-t₀))) (archTwist s) x =
      distanceSq f (archTwist (t₀ + s)) x := by
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ArithmeticFunction.pmul_apply, star_archTwist, star_archTwist, mul_assoc,
    ← archTwist_add (-t₀) (-s) p, ← neg_add t₀ s]

private lemma distanceSq_pmul_archTwist_one {f : ArithmeticFunction ℂ} (t₀ : ℝ) (x : ℝ) :
    distanceSq (f.pmul (archTwist (-t₀))) (fun _ ↦ 1) x = distanceSq f (archTwist t₀) x := by
  rw [← distanceSq_archTwist_zero, distanceSq_pmul_archTwist_eq, add_zero]

private lemma sum_Icc_pmul_archTwist_eq {f : ArithmeticFunction ℂ} (t₀ : ℝ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f.pmul (archTwist (-t₀))) n =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * (t₀ : ℂ))) := by
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [ArithmeticFunction.pmul_apply, archTwist_apply_of_ne_zero (-t₀) hn0,
    Complex.ofReal_neg, mul_neg]

private lemma norm_rpow_I_sub_one_le {r s : ℝ} (hr : 1 ≤ r) :
    ‖(r : ℂ) ^ (Complex.I * (s : ℂ)) - 1‖ ≤ |s| * Real.log r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hcpow : (r : ℂ) ^ (Complex.I * (s : ℂ)) =
      Complex.exp (Complex.I * ((s * Real.log r : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_log hr_pos.le]; congr 1; push_cast; ring
  rw [hcpow, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have hsin : |Real.sin (s * Real.log r / 2)| ≤ |s| * Real.log r / 2 := by
    refine Real.abs_sin_le_abs.trans_eq ?_
    rw [abs_div, h2, abs_mul, abs_of_nonneg (Real.log_nonneg hr)]
  rw [h2]; linarith

private lemma norm_real_sub_le_two_mul_norm_sub_exp_I_mul (A B θ : ℝ) (hθ : |θ| ≤ Real.pi / 2) :
    ‖(A : ℂ) - (B : ℂ)‖ ≤ 2 * ‖(A : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (B : ℂ)‖ := by
  set z : ℂ := (A : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (B : ℂ)
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h1mcos : 1 - Real.cos θ ≤ |Real.sin θ| := by
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
    have hsq : 1 - Real.cos θ ≤ (1 - Real.cos θ) * (1 + Real.cos θ) :=
      le_mul_of_one_le_right (sub_nonneg.mpr hcos_le1) (by linarith)
    have hsin2 : (1 - Real.cos θ) * (1 + Real.cos θ) = |Real.sin θ| ^ 2 := by
      rw [sq_abs]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have hpow : |Real.sin θ| ^ 2 ≤ |Real.sin θ| := by
      rw [sq]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
    linarith
  have hz_re : z.re = A - B * Real.cos θ := by
    dsimp only [z]
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; ring
  have hz_im : z.im = -(B * Real.sin θ) := by
    dsimp only [z]
    rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]; ring
  have hre_le : |A - B * Real.cos θ| ≤ ‖z‖ := hz_re ▸ Complex.abs_re_le_norm z
  have him_le : |B * Real.sin θ| ≤ ‖z‖ := by
    rw [← abs_neg, ← hz_im]; exact Complex.abs_im_le_norm z
  have hBcos : |B * (1 - Real.cos θ)| ≤ |B * Real.sin θ| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hcos_le1)]
    exact mul_le_mul_of_nonneg_left h1mcos (abs_nonneg B)
  have hAB : |A - B| ≤ |A - B * Real.cos θ| + |B * (1 - Real.cos θ)| := by
    rw [show A - B = (A - B * Real.cos θ) - B * (1 - Real.cos θ) by ring]; exact abs_sub _ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith

private lemma distanceSqOn_archTwist_neg_eq_of_im_eq_zero {f : ℕ → ℂ}
    (hf_im : ∀ n, (f n).im = 0) (t z x : ℝ) :
    distanceSqOn f (archTwist (-t)) z x = distanceSqOn f (archTwist t) z x := by
  rw [distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [star_archTwist, star_archTwist, neg_neg]
  have hf_re : f p = ((f p).re : ℂ) := Complex.ext rfl (hf_im p)
  have hconj : ((f p).re : ℂ) * archTwist (-t) p =
      starRingEnd ℂ (((f p).re : ℂ) * archTwist t p) := by
    rw [map_mul, Complex.conj_ofReal, archTwist_neg]
  rw [hf_re, hconj, Complex.conj_re]

/-- **Twisted shifted multiplicative Lipschitz decay**: for any `t₀ : ℝ`, applying
`exists_norm_mean_sub_rpow_I_mul_mean_le` to $n \mapsto f(n) n^{-i t_0}$ compares the twisted
means $\frac{1}{x}\sum_{n \le x} f(n) n^{-it_0}$ and $\frac{1}{y}\sum_{n \le y} f(n) n^{-it_0}$
up to a phase $(x/y)^{i s_1}$ with $s_1 \in [-(\log x)^2, (\log x)^2]$ minimizing
$s \mapsto \mathbb{D}^2(f, n^{i(t_0 + s)}; x)$. -/
theorem exists_norm_mean_sub_archTwist_div_le :
    ∃ C > 0, ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x y lam : ℝ} (t₀ : ℝ), 3 ≤ x → 0 < lam → lam ≤ 1 →
        x ^ (1 - lam) ≤ y → y ≤ x →
        ∃ s₁ ∈ Set.Icc (-(Real.log x) ^ 2) ((Real.log x) ^ 2),
          IsMinOn (fun s : ℝ ↦ distanceSq f (archTwist (t₀ + s)) x)
            (Set.Icc (-(Real.log x) ^ 2) ((Real.log x) ^ 2)) s₁ ∧
          ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))) / x -
              ((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) *
                ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
                  f n * (n : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))) / y)‖ ≤
            C * (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
              (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  obtain ⟨C, hC, hThm⟩ := exists_norm_mean_sub_rpow_I_mul_mean_le
  refine ⟨C, hC, fun {f} hf_cm hf {x y lam} t₀ hx hlam0 hlam1 hyx_lo hyx ↦ ?_⟩
  let g : ArithmeticFunction ℂ := f.pmul (archTwist (-t₀))
  have hg_cm : g.IsCompletelyMultiplicative :=
    hf_cm.pmul (isCompletelyMultiplicative_archTwist (-t₀))
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := pmul_archTwist_norm_le_one hf (-t₀)
  obtain ⟨s₁, hs1_mem, hmin, hbound⟩ := hThm hg_cm hg_bd hx hlam0 hlam1 hyx_lo hyx
  dsimp only [g] at hmin hbound
  simp_rw [distanceSq_pmul_archTwist_eq] at hmin
  simp_rw [sum_Icc_pmul_archTwist_eq] at hbound
  exact ⟨s₁, hs1_mem, hmin, hbound⟩

/-- **Unshifted twisted multiplicative Lipschitz decay under bounded pretentious distance**:
for every $M_0 \ge 0$, there exists $C > 0$ depending only on $M_0$ such that whenever
$\mathbb{D}^2(f, n^{i t_0}; x) \le M_0$, the phase factor $(x/y)^{i s_1}$ can be dropped:
$$\left\|\frac{1}{x} \sum_{1 \le n \le x} f(n) n^{-it_0}
    - \frac{1}{y} \sum_{1 \le n \le y} f(n) n^{-it_0}\right\|
  \le C \left(\lambda^{1 - 2/\pi} \log\frac{e}{\lambda}
    + \frac{(\log(\log x + 2))^2}{(\log x)^{1 - 2/\pi}}\right).$$ -/
theorem exists_norm_mean_sub_archTwist_div_le_of_distanceSq_le {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ C > 0, ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x y lam t₀ : ℝ}, 3 ≤ x → 0 < lam → lam ≤ 1 →
        x ^ (1 - lam) ≤ y → y ≤ x → distanceSq f (archTwist t₀) x ≤ M₀ →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))) / x -
            (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (n : ℂ) ^ (-(Complex.I * (t₀ : ℂ)))) / y‖ ≤
          C * (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
            (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  obtain ⟨C₁, hC₁, hThm⟩ := exists_norm_mean_sub_rpow_I_mul_mean_le
  obtain ⟨X₁, hX₁, hrep⟩ := exists_quarter_log_log_le_distanceSq_one_archTwist_of_le_log_rpow 2
  obtain ⟨C100, hC100, hrep100⟩ :=
    exists_abs_le_exp_div_log_of_distanceSq_one_archTwist_le (T := 100) (by norm_num)
  set X₀ : ℝ := max X₁ (Real.exp (Real.exp (20 * M₀ + 1)))
  have hX₀3 : 3 ≤ X₀ := hX₁.trans (le_max_left _ _)
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  set C_all : ℝ := max (2 * (Real.log X₀) ^ lipAlpha) (C₁ + C100 * Real.exp (4 * M₀))
  refine ⟨C_all, by positivity, fun {f} hf_cm hf {x y lam t₀} hx hlam0 hlam1 hyx_lo hyx hdist ↦ ?_⟩
  set L : ℝ := Real.log x
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < L := log_gt_one_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlogL2_gt1 : 1 < Real.log (L + 2) := log_log_add_two_gt_one hL_gt1
  have hy_ge1 : 1 ≤ y :=
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (sub_nonneg.mpr hlam1)).trans hyx_lo
  have hy_pos : 0 < y := by linarith
  have hlog_elam : 1 ≤ Real.log (Real.exp 1 / lam) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hlam0.ne', Real.log_exp]
    linarith [Real.log_nonpos hlam0.le hlam1]
  have hrhs_nn : 0 ≤ lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
      (Real.log (L + 2)) ^ 2 / L ^ lipAlpha :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hlam0.le _) (by linarith))
      (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _))
  let g : ArithmeticFunction ℂ := f.pmul (archTwist (-t₀))
  have hg_cm : g.IsCompletelyMultiplicative :=
    hf_cm.pmul (isCompletelyMultiplicative_archTwist (-t₀))
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := pmul_archTwist_norm_le_one hf (-t₀)
  by_cases hx_lt : x < X₀
  · have hlhs_le2 : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / x -
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [norm_sum_Icc_div_le_one hg_bd (by linarith : 1 ≤ x),
          norm_sum_Icc_div_le_one hg_bd hy_ge1])
    have hL_pow_le : L ^ lipAlpha ≤ (Real.log X₀) ^ lipAlpha :=
      Real.rpow_le_rpow hL_pos.le (Real.log_le_log hx_pos hx_lt.le) lipAlpha_pos.le
    have hterm_ge : 1 ≤ (Real.log X₀) ^ lipAlpha * ((Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _), one_mul]
      calc L ^ lipAlpha ≤ (Real.log X₀) ^ lipAlpha * 1 := by linarith
        _ ≤ (Real.log X₀) ^ lipAlpha * (Real.log (L + 2)) ^ 2 := by gcongr; nlinarith
    have hres : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / x - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y‖ ≤
        C_all * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
          (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
      calc _ ≤ 2 := hlhs_le2
        _ ≤ 2 * (Real.log X₀) ^ lipAlpha * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
              (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
            nlinarith [mul_nonneg (Real.rpow_nonneg hlam0.le lipAlpha)
              (by linarith : 0 ≤ Real.log (Real.exp 1 / lam)),
              Real.rpow_nonneg hlogX₀_pos.le lipAlpha]
        _ ≤ C_all * _ := by gcongr; exact le_max_left _ _
    dsimp only [lipAlpha] at hres
    simpa only [g, sum_Icc_pmul_archTwist_eq] using hres
  push Not at hx_lt
  obtain ⟨s₁, hs1_mem, hmin, hshifted⟩ := hThm hg_cm hg_bd hx hlam0 hlam1 hyx_lo hyx
  have hdg1 : distanceSq g (fun _ ↦ 1) x ≤ M₀ := by
    simpa [g, distanceSq_pmul_archTwist_one] using hdist
  have hdg_s1 : distanceSq g (archTwist s₁) x ≤ M₀ := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-L ^ 2) (L ^ 2) := ⟨by nlinarith, by nlinarith⟩
    have h1 : distanceSq g (archTwist s₁) x ≤ distanceSq g (archTwist 0) x := hmin h0_mem
    rw [distanceSq_archTwist_zero] at h1
    exact h1.trans hdg1
  have hd_tri : distance (fun _ ↦ 1) (archTwist s₁) x ≤
      distance (fun _ ↦ 1) g x + distance g (archTwist s₁) x :=
    distance_triangle (fun p _ ↦ by simp) (fun p _ ↦ hg_bd p)
      (fun p _ ↦ norm_archTwist_le_one s₁ p)
  have hd_sq : distanceSq (fun _ ↦ 1) (archTwist s₁) x ≤ 4 * M₀ := by
    have h1 : distance (fun _ ↦ 1) g x ≤ Real.sqrt M₀ := by
      rw [distance_def, distanceOn_symm, distanceOn_def, ← distanceSq_def]
      exact Real.sqrt_le_sqrt hdg1
    have h2 : distance g (archTwist s₁) x ≤ Real.sqrt M₀ := by
      rw [distance_def, distanceOn_def, ← distanceSq_def]
      exact Real.sqrt_le_sqrt hdg_s1
    have hsq := sq_distanceOn (f := fun _ ↦ 1) (g := archTwist s₁) (y := 0) (x := x)
      (fun p _ ↦ by simp) (fun p _ ↦ norm_archTwist_le_one s₁ p)
    rw [← distance_def, ← distanceSq_def] at hsq
    calc distanceSq (fun _ ↦ 1) (archTwist s₁) x
        = (distance (fun _ ↦ 1) (archTwist s₁) x) ^ 2 := hsq.symm
      _ ≤ (2 * Real.sqrt M₀) ^ 2 := pow_le_pow_left₀ (distance_nonneg _ _ _) (by linarith) 2
      _ = 4 * M₀ := by rw [mul_pow, Real.sq_sqrt hM₀]; norm_num
  have hloglog_ge : 20 * M₀ + 1 ≤ Real.log L :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((le_max_right _ _).trans hx_lt))))
  have hs1_lt100 : |s₁| ≤ 100 := by
    by_contra! hs1_ge
    have hbig := hrep ((le_max_left _ _).trans hx_lt) hs1_ge.le
      (by simpa only [Real.rpow_two] using abs_le.mpr (Set.mem_Icc.mp hs1_mem))
    linarith
  have hs1_rep := hrep100 hs1_lt100 hx hd_sq
  have hxy_lam : Real.log (x / y) ≤ lam * L := by
    have h1 : Real.log (x ^ (1 - lam)) ≤ Real.log y := Real.log_le_log (by positivity) hyx_lo
    rw [Real.log_rpow hx_pos] at h1
    rw [Real.log_div hx_pos.ne' hy_pos.ne']; linarith
  have hphase : ‖((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) - 1‖ ≤
      C100 * Real.exp (4 * M₀) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by
    have hr1 : 1 ≤ x / y := (one_le_div hy_pos).mpr hyx
    have hlam_pow : lam ≤ lam ^ lipAlpha := by
      conv_lhs => rw [← Real.rpow_one lam]
      exact Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1 (by linarith [lipAlpha_lt_half])
    calc ‖((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) - 1‖
        ≤ |s₁| * Real.log (x / y) := norm_rpow_I_sub_one_le hr1
      _ ≤ (C100 * Real.exp (4 * M₀) / L) * (lam * L) :=
          mul_le_mul hs1_rep hxy_lam (Real.log_nonneg hr1) (by positivity)
      _ = C100 * Real.exp (4 * M₀) * lam := by field_simp
      _ ≤ C100 * Real.exp (4 * M₀) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam)) := by
          gcongr
          exact hlam_pow.trans (le_mul_of_one_le_right (Real.rpow_nonneg hlam0.le _) hlog_elam)
  have htri : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / x - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / x -
        ((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y)) +
      (((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) - 1) *
        ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y) := by ring
  have hshifted' : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / x -
        ((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y)‖ ≤
      C₁ * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) + (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) :=
    hshifted
  have hdiff : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / x - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y‖ ≤
      C_all * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
        (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
    have hSy := norm_sum_Icc_div_le_one hg_bd hy_ge1
    calc ‖_‖ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / x -
            ((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) * ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y)‖ +
          ‖((x / y : ℝ) : ℂ) ^ (Complex.I * (s₁ : ℂ)) - 1‖ *
            ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, g n) / y‖ := by
          rw [htri]; exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ C₁ * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
            (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) +
            (C100 * Real.exp (4 * M₀) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam))) * 1 := by
          gcongr
      _ ≤ (C₁ + C100 * Real.exp (4 * M₀)) * (lam ^ lipAlpha * Real.log (Real.exp 1 / lam) +
            (Real.log (L + 2)) ^ 2 / L ^ lipAlpha) := by
          have hnn : 0 ≤ (Real.log (L + 2)) ^ 2 / L ^ lipAlpha :=
            div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _)
          nlinarith [mul_nonneg hC100.le (Real.exp_pos (4 * M₀)).le]
      _ ≤ C_all * _ := by gcongr; exact le_max_right _ _
  dsimp only [lipAlpha] at hdiff
  simpa only [g, sum_Icc_pmul_archTwist_eq] using hdiff

/-- **Unshifted $t_0 = 0$ multiplicative Lipschitz decay**: when $t = 0$ minimizes
$t \mapsto \mathbb{D}^2(f, n^{it}; x)$ on $[-T, T]$ with $(\log x)^2 \le T$, the phase factor
vanishes identically and the unshifted mean-value comparison holds with an absolute constant. -/
theorem exists_norm_mean_sub_mean_le :
    ∃ C > 0, ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x y lam T : ℝ}, 3 ≤ x → 0 < lam → lam ≤ 1 →
        x ^ (1 - lam) ≤ y → y ≤ x → (Real.log x) ^ 2 ≤ T →
        IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) 0 →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ ≤
          C * (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
            (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  obtain ⟨C, hC, hThm⟩ := exists_norm_mean_sub_rpow_I_mul_mean_le_of_isMinOn
  refine ⟨C, hC, fun {f} hf_cm hf {x y lam T} hx hlam0 hlam1 hyx_lo hyx hT hmin ↦ ?_⟩
  have hT_nn : 0 ≤ T := (sq_nonneg (Real.log x)).trans hT
  simpa using hThm hf_cm hf hx hlam0 hlam1 hyx_lo hyx hT ⟨by linarith, hT_nn⟩
    (by rw [abs_zero]; positivity) hmin

/-- **Granville–Soundararajan real-valued unshifted multiplicative Lipschitz decay**: there exists
an absolute constant $C > 0$ such that for every $1$-bounded real-valued completely multiplicative
$f : \mathrm{ArithmeticFunction}\,\mathbb{C}$ (meaning `(f n).im = 0` for all $n$), all $x \ge 3$,
$\lambda \in (0, 1]$, and $x^{1 - \lambda} \le y \le x$,
$$\left\|\frac{1}{x} \sum_{1 \le n \le x} f(n) - \frac{1}{y} \sum_{1 \le n \le y} f(n)\right\|
  \le C \left(\lambda^{1 - 2/\pi} \log\frac{e}{\lambda}
    + \frac{(\log(\log x + 2))^2}{(\log x)^{1 - 2/\pi}}\right).$$ -/
theorem exists_norm_mean_sub_mean_le_of_im_eq_zero :
    ∃ C > 0, ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → (∀ n, (f n).im = 0) →
      ∀ {x y lam : ℝ}, 3 ≤ x → 0 < lam → lam ≤ 1 → x ^ (1 - lam) ≤ y → y ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ ≤
          C * (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
            (Real.log (Real.log x + 2)) ^ 2 / (Real.log x) ^ (1 - 2 / Real.pi)) := by
  obtain ⟨C₁, hC₁, hThm1⟩ := exists_norm_mean_sub_rpow_I_mul_mean_le
  obtain ⟨C_hmt, hC_hmt, hHMT⟩ := exists_halasz_montgomery_tenenbaum_of_isMinOn
  obtain ⟨c_cos, C_cos, hc_cos, hC_cos, hcos⟩ := exists_cos_repulsion_distanceSqOn_ge
  set K_z0 : ℝ := max 2 (16 * c_cos)
  set B_cos : ℝ := (1 - 2 / Real.pi) * Real.log 2 + C_cos / 2
  set C_rep_hmt : ℝ := C_hmt * (Real.exp (B_cos + 5) * 4 * K_z0 ^ (1 - 2 / Real.pi) + 5)
  set C_all : ℝ := max (max 1000 (32 * c_cos)) (max (2 * C₁) C_rep_hmt)
  refine ⟨C_all, by positivity, fun {f} hf_cm hf hf_im {x y lam} hx hlam0 hlam1 hyx_lo hyx ↦ ?_⟩
  set L : ℝ := Real.log x
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < L := log_gt_one_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlogL2_gt1 : 1 < Real.log (L + 2) := log_log_add_two_gt_one hL_gt1
  have hy_ge1 : 1 ≤ y :=
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (sub_nonneg.mpr hlam1)).trans hyx_lo
  have hy_pos : 0 < y := by linarith
  have hlhs_le2 : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_sum_Icc_div_le_one hf (by linarith : 1 ≤ x),
        norm_sum_Icc_div_le_one hf hy_ge1])
  have hlog_elam : 1 ≤ Real.log (Real.exp 1 / lam) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hlam0.ne', Real.log_exp]
    linarith [Real.log_nonpos hlam0.le hlam1]
  have hrhs_nn : 0 ≤ lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
      (Real.log (L + 2)) ^ 2 / L ^ (1 - 2 / Real.pi) := by positivity
  by_cases hcut : L ≤ 500 ∨ 1 / 2 < lam ∨ L ≤ max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
  · exact (norm_le_two_bound_of_cutoff hlhs_le2 hx hlam0 hlam1 hc_cos hcut).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
  push Not at hcut
  rcases hcut with ⟨hL500, hlam_half, hlogz0_lt⟩
  have hxy_lam : Real.log (x / y) ≤ lam * L := by
    have h1 : Real.log (x ^ (1 - lam)) ≤ Real.log y := Real.log_le_log (by positivity) hyx_lo
    rw [Real.log_rpow hx_pos] at h1
    rw [Real.log_div hx_pos.ne' hy_pos.ne']; linarith
  obtain ⟨t₁, ht1_mem, hmin, hshifted⟩ := hThm1 hf_cm hf hx hlam0 hlam1 hyx_lo hyx
  by_cases hsmall_t1 : |t₁| * lam * L ≤ Real.pi / 2
  · set A : ℝ := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n).re) / x
    set B : ℝ := (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (f n).re) / y
    have hA_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x = (A : ℂ) := by
      have hre : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n =
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun n _ ↦ Complex.ext rfl (hf_im n)
      rw [hre, Complex.ofReal_div]
    have hB_eq : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y = (B : ℂ) := by
      have hre : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n =
          ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (f n).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun n _ ↦ Complex.ext rfl (hf_im n)
      rw [hre, Complex.ofReal_div]
    set θ : ℝ := t₁ * Real.log (x / y)
    have hθ_bd : |θ| ≤ Real.pi / 2 := by
      calc |θ| = |t₁| * Real.log (x / y) := by
            dsimp only [θ]
            rw [abs_mul, abs_of_nonneg (Real.log_nonneg ((one_le_div hy_pos).mpr hyx))]
        _ ≤ |t₁| * (lam * L) := mul_le_mul_of_nonneg_left hxy_lam (abs_nonneg _)
        _ ≤ Real.pi / 2 := by linarith
    have hpow_exp : ((x / y : ℝ) : ℂ) ^ (Complex.I * (t₁ : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx_pos hy_pos).ne'),
        ← Complex.ofReal_log (div_pos hx_pos hy_pos).le]
      congr 1; dsimp only [θ]; push_cast; ring
    have h2 : ‖(A : ℂ) - (B : ℂ)‖ ≤
        (2 * C₁) * (lam ^ (1 - 2 / Real.pi) * Real.log (Real.exp 1 / lam) +
          (Real.log (L + 2)) ^ 2 / L ^ (1 - 2 / Real.pi)) := by
      refine (norm_real_sub_le_two_mul_norm_sub_exp_I_mul A B θ hθ_bd).trans ?_
      rw [← hA_eq, ← hB_eq, ← hpow_exp]
      exact (mul_le_mul_of_nonneg_left hshifted zero_le_two).trans_eq (by ring)
    rw [hA_eq, hB_eq]
    exact h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hrhs_nn)
  · push Not at hsmall_t1
    have ht1_pos : 0 < |t₁| := by
      by_contra! h0
      have h0' : |t₁| = 0 := le_antisymm h0 (abs_nonneg _)
      rw [h0', zero_mul, zero_mul] at hsmall_t1
      linarith [Real.pi_pos]
    set log_z0 : ℝ := max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
    set log_z : ℝ := max log_z0 (Real.pi / |t₁|)
    set z : ℝ := Real.exp log_z
    have hlogz_ge2 : 2 ≤ log_z := (le_max_left _ _).trans (le_max_left _ _)
    have hpi_t1_lt : Real.pi / |t₁| < 2 * lam * L := by rw [div_lt_iff₀ ht1_pos]; linarith
    have h2lamL_le : 2 * lam * L ≤ L := by nlinarith [hlam_half, hL_pos]
    have hlogz_lt_L : log_z < L := max_lt hlogz0_lt (hpi_t1_lt.trans_le h2lamL_le)
    have hpi_dtz : 2 * Real.pi ≤ |-t₁ - t₁| * Real.log z := by
      rw [show -t₁ - t₁ = -(2 * t₁) by ring, abs_neg, abs_mul, abs_of_pos zero_lt_two,
        Real.log_exp]
      have h1 : Real.pi / |t₁| ≤ log_z := le_max_right _ _
      rw [div_le_iff₀ ht1_pos] at h1; linarith
    have hcut_cos : c_cos * (Real.log (2 + |-t₁ - t₁|) + Real.log (L + 2)) ^ 2 ≤ Real.log z := by
      rw [Real.log_exp]
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_max_right (2 : ℝ) _)
      have hdt_le : |-t₁ - t₁| ≤ 2 * L ^ 2 := by
        rw [show -t₁ - t₁ = -(2 * t₁) by ring, abs_neg, abs_mul, abs_of_pos zero_lt_two]
        linarith [abs_le.mpr (Set.mem_Icc.mp ht1_mem)]
      have hlog_dt : Real.log (2 + |-t₁ - t₁|) ≤ 3 * Real.log (L + 2) := by
        calc Real.log (2 + |-t₁ - t₁|) ≤ Real.log ((L + 2) ^ 3) :=
              Real.log_le_log (by positivity) (by nlinarith [sq_nonneg L])
          _ = 3 * Real.log (L + 2) := by rw [Real.log_pow]; norm_num
      have hsum_nn : 0 ≤ Real.log (2 + |-t₁ - t₁|) + Real.log (L + 2) :=
        add_nonneg (Real.log_nonneg (by linarith [abs_nonneg (-t₁ - t₁)]))
          (zero_le_one.trans_lt hlogL2_gt1).le
      calc c_cos * (Real.log (2 + |-t₁ - t₁|) + Real.log (L + 2)) ^ 2
          ≤ c_cos * (4 * Real.log (L + 2)) ^ 2 := by gcongr; linarith
        _ = 16 * c_cos * (Real.log (L + 2)) ^ 2 := by ring
    have hcos_app := hcos (f := fun n ↦ f n) (t₁ := t₁) (t₂ := -t₁) (z := z) (x := x)
      (fun p _ ↦ hf p) (Real.exp_le_exp.mpr hlogz_ge2)
      ((Real.exp_le_exp.mpr hlogz_lt_L.le).trans_eq (Real.exp_log hx_pos))
      hpi_dtz (by simpa [L] using hcut_cos)
    rw [Real.log_exp, distanceSqOn_archTwist_neg_eq_of_im_eq_zero hf_im] at hcos_app
    set δ₁ : ℝ := max lam (log_z0 / L)
    obtain ⟨hδ1_pos, hδ1_lt1, _, _, hδ1_err⟩ :=
      delta1_props hL500 hlam0 hlam_half hlogz0_lt
    have hlogz_le_2d : log_z ≤ 2 * δ₁ * L := max_le
      (by have h1 : log_z0 ≤ δ₁ * L := (div_le_iff₀ hL_pos).mp (le_max_right _ _)
          linarith [mul_nonneg hδ1_pos.le hL_pos.le])
      (by have h1 : lam ≤ δ₁ := le_max_left _ _; nlinarith)
    have hlogz_pos : 0 < log_z := by linarith
    have hL_logz : Real.log (1 / (2 * δ₁)) ≤ Real.log (L / log_z) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) hlogz_pos]; linarith
    have hMx_lb : (1 - 2 / Real.pi) * Real.log (1 / δ₁) - B_cos ≤
        distanceSq f (archTwist t₁) x := by
      have hd_on_le : distanceSqOn f (archTwist t₁) z x ≤ distanceSq f (archTwist t₁) x := by
        rw [distanceSq_def]; exact distanceSqOn_mono (Real.exp_pos _).le le_rfl
          (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t₁ p)
      have hlog_split : Real.log (1 / (2 * δ₁)) = Real.log (1 / δ₁) - Real.log 2 := by
        rw [one_div, one_div, mul_inv,
          Real.log_mul (inv_ne_zero two_ne_zero) (inv_ne_zero hδ1_pos.ne'),
          Real.log_inv, Real.log_inv]; ring
      have h1 : 2 * (1 - 2 / Real.pi) * Real.log (1 / (2 * δ₁)) - C_cos ≤
          2 * distanceSq f (archTwist t₁) x := by
        have h2a_nn : 0 ≤ 2 * (1 - 2 / Real.pi) :=
          mul_nonneg zero_le_two (by change 0 ≤ lipAlpha; exact lipAlpha_pos.le)
        have := mul_le_mul_of_nonneg_left hL_logz h2a_nn
        linarith
      dsimp only [B_cos]; rw [hlog_split] at h1; linarith
    have hB_nn : 0 ≤ B_cos := by
      dsimp only [B_cos]
      exact add_nonneg (mul_nonneg (by change 0 ≤ lipAlpha; exact lipAlpha_pos.le)
        (Real.log_nonneg one_le_two)) (by positivity)
    have hbd := hmt_large_distance_bound hC_hmt hHMT hf_cm hf hx hL500 hlam0 hlam1 hlam_half
      hyx_lo hyx le_rfl ht1_mem hmin hδ1_pos hδ1_lt1 hδ1_err hB_nn hMx_lb
    have hnorm_sum : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ ≤
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y := by
      calc ‖_‖ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x‖ + ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ :=
            norm_sub_le _ _
        _ = ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x + ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y := by
            rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hx_pos.le, Real.norm_of_nonneg hy_pos.le]
    exact hnorm_sum.trans (hbd.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hrhs_nn))

/-- **Non-omissibility of the phase factor $(x/y)^{it_1}$**: for $f(n) = n^i$ (`archTwist 1`),
there exist arbitrarily large $x, y$ with $x^{1 - \min(\varepsilon, 1)} \le y < x$ such that
$\left\|\frac{1}{x}\sum_{n \le x} f(n) - \frac{1}{y}\sum_{n \le y} f(n)\right\| \ge 1$. -/
theorem exists_archTwist_norm_mean_sub_ge_one :
    ∃ f : ArithmeticFunction ℂ, f.IsCompletelyMultiplicative ∧ (∀ n, ‖f n‖ ≤ 1) ∧
      ∀ {X₀ ε : ℝ}, 0 < ε → ∃ x y : ℝ, X₀ ≤ x ∧ 3 ≤ x ∧ x ^ (1 - min ε 1) ≤ y ∧ y < x ∧
        1 ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x -
          (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) / y‖ := by
  obtain ⟨C, hC, hTw⟩ := exists_norm_mean_sub_archTwist_mean_le
  refine ⟨archTwist 1, isCompletelyMultiplicative_archTwist 1, norm_archTwist_le_one 1,
    fun {X₀ ε} hε ↦ ?_⟩
  set δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  set L : ℝ := max (Real.log (max 3 X₀)) (max (Real.pi / δ + Real.pi) (100 * C + 10))
  have hL_geC : 100 * C + 10 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL_ge10 : 10 ≤ L := by linarith
  set x : ℝ := Real.exp L
  set y : ℝ := x * Real.exp (-Real.pi)
  have hx_ge3 : 3 ≤ x :=
    (le_max_left 3 X₀).trans ((Real.exp_log (by positivity)).symm.trans_le
      (Real.exp_le_exp.mpr (le_max_left _ _)))
  have hx_geX₀ : X₀ ≤ x :=
    (le_max_right 3 X₀).trans ((Real.exp_log (by positivity)).symm.trans_le
      (Real.exp_le_exp.mpr (le_max_left _ _)))
  have hy_gt3 : 3 ≤ y := by
    have hL_sub : 2 ≤ L - Real.pi := by linarith [Real.pi_lt_four]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    dsimp only [y, x]; rw [← Real.exp_add, ← sub_eq_add_neg]
    exact h3.trans (Real.exp_le_exp.mpr hL_sub)
  have hy_lt_x : y < x := by
    dsimp only [y]
    exact mul_lt_of_lt_one_right (Real.exp_pos L)
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hy_lo : x ^ (1 - δ) ≤ y := by
    dsimp only [y, x]
    rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpi_L : Real.pi / δ + Real.pi ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hpi_dL : Real.pi ≤ δ * L :=
      ((div_le_iff₀ hδ_pos).mp (by linarith [Real.pi_pos, hpi_L] : Real.pi / δ ≤ L)).trans_eq
        (mul_comm _ _)
    linarith
  have happrox : ∀ {u : ℝ}, 3 ≤ u → 6 ≤ Real.log u →
      ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, archTwist 1 n) / u -
        (u : ℂ) ^ Complex.I / (1 + Complex.I)‖ ≤ 2 * C / Real.log u + 1 / u := fun {u} hu hlu ↦ by
    have hu_pos : 0 < u := by linarith
    have htw :=
      hTw (isCompletelyMultiplicative_archTwist 1) (norm_archTwist_le_one 1) (x := u) 1 hu
    have hdist0 : distance (archTwist 1) (archTwist 1) u = 0 := by
      rw [distance_def,
        distanceOn_self_of_norm_eq_one fun p hp ↦
          norm_archTwist_of_ne_zero 1 (mem_primesInRange.mp hp).1.ne_zero]
    rw [hdist0, zero_mul, Real.exp_zero, mul_one] at htw
    have hsum1 : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, archTwist 1 n * (n : ℂ) ^ (-(Complex.I * (1 : ℝ))) =
        ((⌊u⌋₊ : ℝ) : ℂ) := by
      calc _ = ∑ _ ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ) := Finset.sum_congr rfl fun n hn ↦ by
            have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
            rw [archTwist_apply_of_ne_zero 1 hn0, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0)]
            simp
        _ = ((⌊u⌋₊ : ℝ) : ℂ) := by simp
    have hsum_eq : (1 / (u : ℂ)) * ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, archTwist 1 n =
        (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, archTwist 1 n) / u := by ring
    rw [hsum_eq, hsum1, Complex.ofReal_one, mul_one] at htw
    have htail_le : ‖(u : ℂ) ^ Complex.I / (1 + Complex.I) * ((1 / (u : ℂ)) * ((⌊u⌋₊ : ℝ) : ℂ)) -
        (u : ℂ) ^ Complex.I / (1 + Complex.I)‖ ≤ 1 / u := by
      have hfac : (u : ℂ) ^ Complex.I / (1 + Complex.I) * ((1 / (u : ℂ)) * ((⌊u⌋₊ : ℝ) : ℂ)) -
          (u : ℂ) ^ Complex.I / (1 + Complex.I) =
          ((u : ℂ) ^ Complex.I / (1 + Complex.I)) * ((((⌊u⌋₊ : ℝ) - u : ℝ) : ℂ) / (u : ℂ)) := by
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
        push_cast; field_simp
      have hnorm_uI : ‖(u : ℂ) ^ Complex.I‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]; simp
      have h1I_ge1 : 1 ≤ ‖(1 : ℂ) + Complex.I‖ := by
        rw [show ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 by
          rw [Complex.norm_def, Complex.normSq_apply]; norm_num, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hfl_diff : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Nat.floor_le hu_pos.le, Nat.lt_floor_add_one u]
      rw [hfac, norm_mul, norm_div, hnorm_uI, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hu_pos.le]
      calc (1 / ‖(1 : ℂ) + Complex.I‖) * (|(⌊u⌋₊ : ℝ) - u| / u)
          ≤ (1 / 1) * (1 / u) := by gcongr
        _ = 1 / u := by ring
    have htri := norm_sub_le_norm_sub_add_norm_sub ((∑ n ∈ Finset.Icc 1 ⌊u⌋₊, archTwist 1 n) / u)
      ((u : ℂ) ^ Complex.I / (1 + Complex.I) * ((1 / (u : ℂ)) * ((⌊u⌋₊ : ℝ) : ℂ)))
      ((u : ℂ) ^ Complex.I / (1 + Complex.I))
    have htw' : ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, archTwist 1 n) / u -
        (u : ℂ) ^ Complex.I / (1 + Complex.I) * ((1 / (u : ℂ)) * ((⌊u⌋₊ : ℝ) : ℂ))‖ ≤
        2 * C / Real.log u := by
      refine htw.trans ?_
      rw [show (1 : ℝ) + |1| = 2 by norm_num]; ring_nf; rfl
    linarith
  have hlogx : 6 ≤ Real.log x := by dsimp only [x]; rw [Real.log_exp]; linarith
  have hlogy : 6 ≤ Real.log y := by
    dsimp only [y, x]; rw [← Real.exp_add, Real.log_exp]; linarith [Real.pi_lt_four]
  have hx_app := happrox hx_ge3 hlogx
  have hy_app := happrox hy_gt3 hlogy
  have hyI : (y : ℂ) ^ Complex.I = -((x : ℂ) ^ Complex.I) := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos L).ne'
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hlog_y : Real.log y = L - Real.pi := by
      dsimp only [y, x]; rw [← Real.exp_add, Real.log_exp]; ring
    rw [Complex.cpow_def_of_ne_zero hy_ne, Complex.cpow_def_of_ne_zero hx_ne,
      ← Complex.ofReal_log (by linarith : 0 ≤ y), ← Complex.ofReal_log (Real.exp_pos L).le,
      hlog_y, show Real.log x = L from Real.log_exp L,
      Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hmain_norm : ‖(x : ℂ) ^ Complex.I / (1 + Complex.I) -
      (y : ℂ) ^ Complex.I / (1 + Complex.I)‖ = Real.sqrt 2 := by
    rw [hyI, neg_div, sub_neg_eq_add, show (x : ℂ) ^ Complex.I / (1 + Complex.I) +
        (x : ℂ) ^ Complex.I / (1 + Complex.I) =
      2 * (x : ℂ) ^ Complex.I / (1 + Complex.I) by ring, norm_div, norm_mul]
    have hnorm_xI : ‖(x : ℂ) ^ Complex.I‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos L)]; simp
    have hnorm_1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [Complex.norm_ofNat, hnorm_xI, hnorm_1I, mul_one, Real.div_sqrt]
  have hdiff_id : (x : ℂ) ^ Complex.I / (1 + Complex.I) - (y : ℂ) ^ Complex.I / (1 + Complex.I) =
      ((x : ℂ) ^ Complex.I / (1 + Complex.I) - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, archTwist 1 n) / x) +
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, archTwist 1 n) / x -
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, archTwist 1 n) / y) +
      ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, archTwist 1 n) / y -
        (y : ℂ) ^ Complex.I / (1 + Complex.I)) := by ring
  have htri : Real.sqrt 2 ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, archTwist 1 n) / x -
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, archTwist 1 n) / y‖ + (2 * C / Real.log x + 1 / x) +
      (2 * C / Real.log y + 1 / y) := by
    rw [← hmain_norm, hdiff_id]
    have h1 := norm_add_le
      (((x : ℂ) ^ Complex.I / (1 + Complex.I) - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, archTwist 1 n) / x) +
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, archTwist 1 n) / x -
          (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, archTwist 1 n) / y))
      ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, archTwist 1 n) / y - (y : ℂ) ^ Complex.I / (1 + Complex.I))
    have h2 := norm_add_le
      ((x : ℂ) ^ Complex.I / (1 + Complex.I) - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, archTwist 1 n) / x)
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, archTwist 1 n) / x -
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, archTwist 1 n) / y)
    rw [norm_sub_rev] at h2; linarith
  have hsqrt2_ge : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1x : 1 / x ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by
    have h2 : 3 ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc (100 : ℝ) ≤ 3 ^ 5 := by norm_num
      _ ≤ (Real.exp 2) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ x := Real.exp_le_exp.mpr hL_ge10)
  have h1y : 1 / y ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by
    have h2 : 3 ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc (20 : ℝ) ≤ 3 ^ 3 := by norm_num
      _ ≤ (Real.exp 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ y := (Real.exp_le_exp.mpr hlogy).trans_eq (Real.exp_log (by linarith)))
  have hCx : 2 * C / Real.log x ≤ 2 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 100 * C ≤ Real.log x := by dsimp only [x]; rw [Real.log_exp]; linarith
    nlinarith
  have hCy : 2 * C / Real.log y ≤ 2 / 50 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have hly : 100 * C + 5 ≤ Real.log y := by
      dsimp only [y, x]; rw [← Real.exp_add, Real.log_exp]; linarith [Real.pi_lt_four]
    nlinarith
  refine ⟨x, y, hx_geX₀, hx_ge3, hy_lo, hy_lt_x, by linarith⟩

end UnshiftedDecay

end Pretentious
