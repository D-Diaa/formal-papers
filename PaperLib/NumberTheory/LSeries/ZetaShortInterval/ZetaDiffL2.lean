module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SobolevHatL2
public import Mathlib.Analysis.Complex.Liouville

/-!
# Cauchy Derivative and Euler–Maclaurin Vertical-Shift $L^2$ Bounds for $\zeta(s)$

This module combines `RiemannZeta.norm_riemannZeta_sub_sum_le` with Cauchy's derivative estimate
and the triangular-hat Dirichlet mean-square bound from `SobolevHatL2` to obtain:

1. **Cauchy derivative bound for Euler–Maclaurin remainder and $\zeta'(s)$**
   (`RiemannZeta.norm_deriv_riemannZeta_sub_sum_le` and
   `RiemannZeta.norm_deriv_riemannZeta_le_of_re_ge_one`):
   for $N \ge 3$, $t \ge 4$, and $\tau \in [0, 1]$,
   $$\|\zeta'(1 + \tau + i t) + \sum_{n = 1}^N (\log n) n^{-(1 + \tau + i t)}\|
     \le (2 \log N) \Bigl(\frac{4}{t} + \frac{8 (t + 3)}{N}\Bigr),$$
   and $\|\zeta'(1 + \tau + i t)\| \le 100 (\log t)^2$.
2. **Euler–Maclaurin vertical-shift $L^2$ average bound**
   (`RiemannZeta.avg_integral_zeta_shift_diff_sq_le`):
   for $\sigma \in (0, 1 / 2]$ and $U \ge 4$,
   $$U^{-1} \int_{U - 1}^{2 U + 1} \|\zeta(1 + i t) - \zeta(1 + \sigma + i t)\|^2\,dt
     \le 384 \sigma^2 + \frac{6000 (1 + \log U)^2}{U}.$$
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

/-! ### 5. Cauchy Derivative Bound for Euler–Maclaurin Remainder and $\zeta'(s)$ -/

/-- Derivative of the finite Dirichlet polynomial $s \mapsto \sum_{n = 1}^N n^{-s}$. -/
lemma hasDerivAt_sum_nat_cpow_neg (N : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc 1 N, -((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasDerivAt (fun z : ℂ ↦ (n : ℂ) ^ (-z))
        (-((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hfun : (fun z : ℂ ↦ (n : ℂ) ^ (-z)) =
        fun z : ℂ ↦ Complex.exp (-z * Complex.log (n : ℂ)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hn_ne, mul_comm]
    rw [hfun]
    have hd := (Complex.hasDerivAt_exp (-s * Complex.log (n : ℂ))).comp s
      (((hasDerivAt_id s).neg).mul_const (Complex.log (n : ℂ)))
    refine hd.congr_deriv ?_
    rw [mul_comm (-s) (Complex.log (n : ℂ)), ← Complex.cpow_def_of_ne_zero hn_ne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    ring
  exact HasDerivAt.fun_sum hterm

/-- **Cauchy derivative estimate for the Euler–Maclaurin remainder**:
for $N \ge 3$, $t \ge 4$, and $\tau \in [0, 1]$, writing $s = 1 + \tau + i t$,
$$\Bigl\|\zeta'(s) + \sum_{n = 1}^N (\log n)\,n^{-s}\Bigr\|
  \le (2 \log N) \Bigl(\frac{4}{t} + \frac{8 (t + 3)}{N}\Bigr).$$ -/
theorem norm_deriv_riemannZeta_sub_sum_le {N : ℕ} (hN : 3 ≤ N) {τ t : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ht : 4 ≤ t) :
    ‖deriv riemannZeta ((1 + τ : ℝ) + (t : ℂ) * I) +
        ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) *
          (n : ℂ) ^ (-(((1 + τ : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      (2 * Real.log N) * (4 / t + 8 * (t + 3) / (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_ge1 : 1 ≤ Real.log N := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans hN3)
  set c : ℂ := ((1 + τ : ℝ) : ℂ) + (t : ℂ) * I
  set R : ℝ := 1 / (2 * Real.log N)
  have hR_pos : 0 < R := by positivity
  have hR_le_half : R ≤ 1 / 2 := by
    dsimp only [R]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let E : ℂ → ℂ := fun z ↦ riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)
  have hderiv_E : deriv E c = deriv riemannZeta c +
      ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-c) := by
    have hc_ne1 : c ≠ 1 := by
      intro hc
      have him := congrArg Complex.im hc
      simp [c] at him; linarith
    have hd1 : HasDerivAt riemannZeta (deriv riemannZeta c) c :=
      (differentiableAt_riemannZeta hc_ne1).hasDerivAt
    have hd2 := hasDerivAt_sum_nat_cpow_neg N c
    rw [(hd1.fun_sub hd2).deriv, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hderiv_E]
  have hdiff : DiffContOnCl ℂ E (Metric.ball c R) := by
    have hdiff_cl : DifferentiableOn ℂ E (Metric.closedBall c R) := by
      intro z hz
      have hdist : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have him_z : (3 : ℝ) ≤ z.im := by
        have habs : |z.im - c.im| ≤ R := by
          have h1 : |z.im - c.im| ≤ ‖z - c‖ := by
            simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - c)
          exact h1.trans hdist
        have hc_im : c.im = t := by simp [c]
        rw [hc_im, abs_le] at habs; linarith
      have hz_ne1 : z ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
      exact ((differentiableAt_riemannZeta hz_ne1).sub
        (hasDerivAt_sum_nat_cpow_neg N z).differentiableAt).differentiableWithinAt
    exact ⟨hdiff_cl.mono Metric.ball_subset_closedBall,
      hdiff_cl.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hbd : ∀ z ∈ Metric.sphere c R, ‖E z‖ ≤ 4 / t + 8 * (t + 3) / (N : ℝ) := by
    intro z hz
    have hdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hre_diff : |z.re - (1 + τ)| ≤ R := by
      have hc_re : c.re = 1 + τ := by simp [c]
      simpa [sub_re, hc_re, hdist] using Complex.abs_re_le_norm (z - c)
    have him_diff : |z.im - t| ≤ R := by
      have hc_im : c.im = t := by simp [c]
      simpa [sub_im, hc_im, hdist] using Complex.abs_im_le_norm (z - c)
    have hz_re_ge : 1 - R ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hz_re_half : (1 / 2 : ℝ) ≤ z.re := by linarith
    have hz_re_le : z.re ≤ 5 / 2 := by linarith [(abs_le.mp hre_diff).2]
    have hz_im_ge : t / 2 ≤ z.im := by linarith [(abs_le.mp him_diff).1]
    have hz_im_le : z.im ≤ t + 1 / 2 := by linarith [(abs_le.mp him_diff).2]
    have hz_im_pos : 0 < z.im := by linarith
    have hEM := norm_riemannZeta_sub_sum_le hN1 (by linarith) hz_im_pos.ne'
    have hNrpow_R : (N : ℝ) ^ R ≤ 2 := by
      have : (N : ℝ) ^ R = Real.exp (R * Real.log N) := by
        rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      rw [this]
      have harg : R * Real.log N = 1 / 2 := by
        dsimp only [R]; field_simp [(by linarith : Real.log N ≠ 0)]
      rw [harg]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hterm1 : (N : ℝ) ^ (1 - z.re) / |z.im| ≤ 4 / t := by
      have h1 : (N : ℝ) ^ (1 - z.re) ≤ 2 := by
        calc (N : ℝ) ^ (1 - z.re)
            ≤ (N : ℝ) ^ R :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
          _ ≤ 2 := hNrpow_R
      rw [abs_of_pos hz_im_pos]
      calc (N : ℝ) ^ (1 - z.re) / z.im
          ≤ 2 / (t / 2) := div_le_div₀ (by norm_num) h1 (by positivity) hz_im_ge
        _ = 4 / t := by ring
    have hterm2 : ‖z‖ / z.re * (N : ℝ) ^ (-z.re) ≤ 8 * (t + 3) / (N : ℝ) := by
      have hz_norm : ‖z‖ ≤ t + 3 := by
        have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos (by linarith : 0 < z.re), abs_of_pos hz_im_pos] at h1
        linarith
      have hdiv_re : ‖z‖ / z.re ≤ 2 * (t + 3) := by
        calc ‖z‖ / z.re ≤ (t + 3) / (1 / 2) :=
              div_le_div₀ (by positivity) hz_norm (by norm_num) hz_re_half
          _ = 2 * (t + 3) := by ring
      have hNrpow_neg : (N : ℝ) ^ (-z.re) ≤ 2 / (N : ℝ) := by
        have h1 : (N : ℝ) ^ (-z.re) ≤ (N : ℝ) ^ (R - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
        have h2 : (N : ℝ) ^ (R - 1) = (N : ℝ) ^ R / (N : ℝ) := by
          rw [Real.rpow_sub hN_pos, Real.rpow_one]
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_right hNrpow_R hN_pos.le)
      calc ‖z‖ / z.re * (N : ℝ) ^ (-z.re)
          ≤ (2 * (t + 3)) * (2 / (N : ℝ)) :=
            mul_le_mul hdiv_re hNrpow_neg (Real.rpow_nonneg hN_pos.le _) (by positivity)
        _ = 4 * (t + 3) / (N : ℝ) := by ring
        _ ≤ 8 * (t + 3) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hN_pos.le
    exact hEM.trans (add_le_add hterm1 hterm2)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hdiff hbd
  refine hcauchy.trans_eq ?_
  dsimp only [R]; field_simp [(by linarith : Real.log N ≠ 0)]

/-- **Cauchy derivative bound for $\zeta'(1 + \tau + i t)$ on $\tau \in [0, 1]$, $t \ge 4$**:
$$\|\zeta'(1 + \tau + i t)\| \le 100 (\log t)^2.$$ -/
theorem norm_deriv_riemannZeta_le_of_re_ge_one {τ t : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ht : 4 ≤ t) :
    ‖deriv riemannZeta ((1 + τ : ℝ) + (t : ℂ) * I)‖ ≤ 100 * (Real.log t) ^ 2 := by
  set N : ℕ := ⌈t ^ 2⌉₊
  have ht_pos : 0 < t := by linarith
  have hN_ge_tsq : t ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ t ^ 2 + 1 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ t ^ 2 by positivity)
    linarith
  have hN3 : 3 ≤ N := by
    have : (16 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (3 : ℝ) ≤ N)
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans ht)
  have hlogN_le : Real.log N ≤ 3 * Real.log t := by
    have h1 : (N : ℝ) ≤ t ^ 3 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hEM := norm_deriv_riemannZeta_sub_sum_le hN3 hτ0 hτ1 ht
  set s : ℂ := ((1 + τ : ℝ) : ℂ) + (t : ℂ) * I
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      3 * Real.log t * (1 + 3 * Real.log t) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.log N * (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_nonneg hn_ge1), ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          have hs_re : (-s).re = -(1 + τ) := by simp [s]
          rw [hs_re]
          have hpow : (n : ℝ) ^ (-(1 + τ)) ≤ 1 / (n : ℝ) := by
            calc (n : ℝ) ^ (-(1 + τ))
                ≤ (n : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
              _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
          exact mul_le_mul (Real.log_le_log hn_pos (by exact_mod_cast hnN)) hpow
            (Real.rpow_nonneg hn_pos.le _)
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
      _ = Real.log N * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (3 * Real.log t) * (1 + 3 * Real.log t) := by
          have hmax : max (1 : ℝ) N = (N : ℝ) :=
            max_eq_right (by exact_mod_cast (by omega : 1 ≤ N))
          have hH := sum_inv_Icc_le_one_add_log N
          rw [hmax] at hH
          exact mul_le_mul hlogN_le (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (by positivity)
  have hrem_le : (2 * Real.log N) * (4 / t + 8 * (t + 3) / (N : ℝ)) ≤ 30 * Real.log t := by
    have h4t : 4 / t ≤ 1 := (div_le_one ht_pos).mpr ht
    have h8t : 8 * (t + 3) / (N : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (2 * Real.log N) * (4 / t + 8 * (t + 3) / (N : ℝ))
        ≤ (2 * (3 * Real.log t)) * (1 + 4) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 30 * Real.log t := by ring
  have htri : ‖deriv riemannZeta s‖ ≤
      ‖deriv riemannZeta s +
        ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ +
      ‖∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ := by
    calc ‖deriv riemannZeta s‖
        = ‖(deriv riemannZeta s +
            ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
            ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ := by abel_nf
      _ ≤ _ := norm_sub_le _ _
  have hlogt_sq : Real.log t ≤ (Real.log t) ^ 2 := by nlinarith
  nlinarith

/-! ### 6. Euler–Maclaurin Vertical-Shift $L^2$ Average Bound -/

/-- Elementary bound $\sum_{n = 1}^N (\log n)^2 / n^2 \le 48$. -/
private lemma sum_log_sq_div_sq_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (Real.log n) ^ 2 / (n : ℝ) ^ 2) ≤ 48 := by
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      (Real.log n) ^ 2 / (n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hsq : (Real.log n) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h := pow_le_pow_left₀ hlog_nn hlog 2
      have hpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      nlinarith
    calc (Real.log n) ^ 2 / (n : ℝ) ^ 2
        ≤ (16 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = 16 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
          norm_num
  have hsum32 : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    induction N with
    | zero => simp
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num
      · have hstep : ∀ m : ℕ, 1 ≤ m →
            (∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤
              3 - 2 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          intro m hm
          induction m with
          | zero => omega
          | succ j ihj =>
            by_cases hj : j = 0
            · subst hj; norm_num
            · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
              have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp)]
              have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
              have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
              have hint_le : ((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
                  ∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-(3 / 2 : ℝ)) := by
                have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
                    (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := fun t ht ↦
                  (Real.continuousAt_rpow_const t _
                    (Or.inl (by linarith [ht.1]))).continuousWithinAt
                have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
                  intervalIntegrable_const
                  (hcont.intervalIntegrable_of_Icc (by linarith)) fun t ht ↦
                    Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by norm_num)
                rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
                  one_mul] at hm
                push_cast; exact hm
              have hint_val : (∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-(3 / 2 : ℝ))) =
                  2 * (j : ℝ) ^ (-(1 / 2 : ℝ)) -
                    2 * ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
                have hd : ∀ t ∈ Set.uIcc (j : ℝ) ((j : ℝ) + 1),
                    HasDerivAt (fun x : ℝ ↦ -2 * x ^ (-(1 / 2 : ℝ)))
                      (t ^ (-(3 / 2 : ℝ))) t := by
                  intro t ht
                  rw [Set.uIcc_of_le (by linarith)] at ht
                  have ht_pos : 0 < t := by linarith [ht.1]
                  refine ((Real.hasDerivAt_rpow_const
                    (Or.inl ht_pos.ne')).const_mul (-2)).congr_deriv ?_
                  norm_num; ring
                have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
                    (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := fun t ht ↦
                  (Real.continuousAt_rpow_const t _
                    (Or.inl (by linarith [ht.1]))).continuousWithinAt
                rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                  (hcont.intervalIntegrable_of_Icc (by linarith))]
                push_cast; ring
              linarith [ihj hj1]
        have h1 := hstep (k + 1) (Nat.succ_pos k)
        have : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        linarith
  calc (∑ n ∈ Finset.Icc 1 N, (Real.log n) ^ 2 / (n : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc 1 N, 16 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := Finset.sum_le_sum hpt
    _ = 16 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 16 * 3 := mul_le_mul_of_nonneg_left hsum32 (by norm_num)
    _ = 48 := by ring

/-- **Euler–Maclaurin vertical-shift $L^2$ average bound**:
for $U \ge 4$ and $\sigma \in (0, 1 / 2]$,
$$\frac{1}{U} \int_{U - 1}^{2 U + 1}
    \|\zeta(1 + i t) - \zeta(1 + \sigma + i t)\|^2\,dt
  \le 384 \sigma^2 + \frac{6000 (1 + \log U)^2}{U}.$$ -/
theorem avg_integral_zeta_shift_diff_sq_le {U σ : ℝ} (hU : 4 ≤ U)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) :
    U⁻¹ * ∫ t in (U - 1)..(2 * U + 1),
        ‖riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      384 * σ ^ 2 + 6000 * (1 + Real.log U) ^ 2 / U := by
  have hU_pos : 0 < U := by linarith
  have hU2 : 2 ≤ U := by linarith
  set N : ℕ := ⌈U ^ 2⌉₊
  have hN_ge_Usq : U ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_le : (N : ℝ) ≤ U ^ 2 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ U ^ 2 by positivity)
    linarith
  let a : ℕ → ℂ := fun n ↦ (((1 - (n : ℝ) ^ (-σ)) / (n : ℝ) : ℝ) : ℂ)
  let P : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-((t : ℂ) * I)))
  have hP_eq : ∀ t : ℝ, P t =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + (t : ℂ) * I))) -
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))) := by
    intro t
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have h1 : (n : ℂ) ^ (-(1 + (t : ℂ) * I)) =
        (((1 / (n : ℝ) : ℝ) : ℂ)) * (n : ℂ) ^ (-((t : ℂ) * I)) := by
      rw [neg_add, Complex.cpow_add _ _ hn_ne, Complex.cpow_neg_one, one_div, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    have h2 : (n : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) =
        ((((n : ℝ) ^ (-σ) / (n : ℝ) : ℝ) : ℂ)) * (n : ℂ) ^ (-((t : ℂ) * I)) := by
      rw [neg_add, Complex.cpow_add _ _ hn_ne]
      congr 1
      have hcast : (-((1 + σ : ℝ) : ℂ)) = (((-(1 + σ) : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le,
        show (-(1 + σ) : ℝ) = -σ - 1 by ring, Real.rpow_sub hn_pos, Real.rpow_one]
    rw [h1, h2, ← sub_mul]
    congr 1
    dsimp only [a]; push_cast; ring
  -- Pointwise Euler-Maclaurin remainder bound on [U - 1, 2U + 1]
  have hrem_pt : ∀ t ∈ Set.Icc (U - 1) (2 * U + 1),
      ‖(riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) - P t‖ ≤
        12 / U := by
    intro t ht
    have ht_ge : 3 ≤ t := by linarith [ht.1]
    have ht_pos : 0 < t := by linarith
    have ht_ge_half : U / 2 ≤ t := by linarith [ht.1]
    have ht_le : t ≤ 3 * U := by linarith [ht.2]
    rw [hP_eq t]
    have hrew : (riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + (t : ℂ) * I))) -
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)))) =
        (riemannZeta (1 + (t : ℂ) * I) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + (t : ℂ) * I))) -
        (riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))) := by ring
    rw [hrew]
    refine (norm_sub_le _ _).trans ?_
    have hEM1 := norm_riemannZeta_sub_sum_le hN1 (s := 1 + (t : ℂ) * I)
      (by simp) (by simp [ht_pos.ne'])
    have hEM2 := norm_riemannZeta_sub_sum_le hN1 (s := ((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)
      (by simp; linarith) (by simp [ht_pos.ne'])
    have h1 : (N : ℝ) ^ (1 - (1 + (t : ℂ) * I).re) / |(1 + (t : ℂ) * I).im| +
        ‖1 + (t : ℂ) * I‖ / (1 + (t : ℂ) * I).re * (N : ℝ) ^ (-(1 + (t : ℂ) * I).re) ≤ 6 / U := by
      simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, sub_self, Real.rpow_zero, add_im, one_im, mul_im, zero_add, div_one,
        Real.rpow_neg_one]
      rw [abs_of_pos ht_pos]
      have ha1 : 1 / t ≤ 2 / U := by
        calc 1 / t ≤ 1 / (U / 2) := one_div_le_one_div_of_le (by positivity) ht_ge_half
          _ = 2 / U := by ring
      have hnorm_s : ‖1 + (t : ℂ) * I‖ ≤ 4 * U := by
        have := Complex.norm_le_abs_re_add_abs_im (1 + (t : ℂ) * I)
        simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, abs_one, add_im, one_im, mul_im, zero_add, abs_of_pos ht_pos] at this
        linarith
      have ha2 : ‖1 + (t : ℂ) * I‖ * (N : ℝ)⁻¹ ≤ 4 / U := by
        calc ‖1 + (t : ℂ) * I‖ * (N : ℝ)⁻¹
            ≤ (4 * U) * (U ^ 2)⁻¹ :=
              mul_le_mul hnorm_s (inv_anti₀ (sq_pos_of_pos hU_pos) hN_ge_Usq)
                (by positivity) (by positivity)
          _ = 4 / U := by field_simp [hU_pos.ne']
      have h6 : 2 / U + 4 / U = 6 / U := by ring
      linarith
    have h2 : (N : ℝ) ^ (1 - (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I).re) /
          |(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I).im| +
        ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I).re *
          (N : ℝ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I).re) ≤ 6 / U := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      rw [abs_of_pos ht_pos]
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hr1 : (N : ℝ) ^ (1 - (1 + σ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith : 1 - (1 + σ) ≤ 0)
      have ha1 : (N : ℝ) ^ (1 - (1 + σ)) / t ≤ 2 / U := by
        calc (N : ℝ) ^ (1 - (1 + σ)) / t ≤ 1 / (U / 2) :=
              div_le_div₀ zero_le_one hr1 (by positivity) ht_ge_half
          _ = 2 / U := by ring
      have hnorm_s : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ 4 * U := by
        have := Complex.norm_le_abs_re_add_abs_im (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add, abs_of_pos (by linarith : 0 < 1 + σ),
          abs_of_pos ht_pos] at this
        linarith
      have hr2 : (N : ℝ) ^ (-(1 + σ)) ≤ (U ^ 2)⁻¹ := by
        calc (N : ℝ) ^ (-(1 + σ))
            ≤ (N : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
          _ = (N : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ (U ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hU_pos) hN_ge_Usq
      have hdiv_re : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) ≤ 4 * U := by
        exact (div_le_self (norm_nonneg _) (by linarith)).trans hnorm_s
      have ha2 : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ)) ≤ 4 / U := by
        calc ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ))
            ≤ (4 * U) * (U ^ 2)⁻¹ :=
              mul_le_mul hdiv_re hr2 (Real.rpow_nonneg hN_pos.le _) (by positivity)
          _ = 4 / U := by field_simp [hU_pos.ne']
      have h6 : 2 / U + 4 / U = 6 / U := by ring
      linarith
    have h12 : 6 / U + 6 / U = 12 / U := by ring
    linarith
  -- Pointwise |a n| <= 1 / n and |a n| <= σ * log n / n
  have ha_le1 : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hpow_le : (n : ℝ) ^ (-σ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
        (by linarith : -σ ≤ 0)
    have hpow_nn : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg hn_pos.le _
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hn_pos.le)]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have ha_le_sig : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ σ * Real.log n / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hpow_le : (n : ℝ) ^ (-σ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
        (by linarith : -σ ≤ 0)
    have h1sub : 1 - (n : ℝ) ^ (-σ) ≤ σ * Real.log n := by
      rw [Real.rpow_def_of_pos hn_pos]
      have := Real.add_one_le_exp (-(σ * Real.log n))
      rw [show Real.log n * -σ = -(σ * Real.log n) by ring]
      linarith
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hn_pos.le)]
    exact div_le_div_of_nonneg_right h1sub hn_pos.le
  -- Bound the diagonal sum ∑ ‖a n‖^2 <= 48 * σ^2
  have hdiag : (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ≤ 48 * σ ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
        ≤ ∑ n ∈ Finset.Icc 1 N, σ ^ 2 * ((Real.log n) ^ 2 / (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have h := pow_le_pow_left₀ (norm_nonneg _) (ha_le_sig n hn) 2
          exact h.trans_eq (by ring)
      _ = σ ^ 2 * ∑ n ∈ Finset.Icc 1 N, (Real.log n) ^ 2 / (n : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ σ ^ 2 * 48 := mul_le_mul_of_nonneg_left (sum_log_sq_div_sq_le N) (sq_nonneg σ)
      _ = 48 * σ ^ 2 := by ring
  -- Apply avg_integral_dirichlet_poly_sq_le_of_bound to P
  have hP_l2 := avg_integral_dirichlet_poly_sq_le_of_bound hU2 zero_le_one hN1 ha_le1
  -- Combine via ‖f‖^2 <= 2 ‖P‖^2 + 2 ‖f - P‖^2
  have hcont_f : ContinuousOn (fun t : ℝ ↦
      riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))
      (Set.Icc (U - 1) (2 * U + 1)) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hc1 : ContinuousAt (fun u : ℝ ↦ riemannZeta (1 + (u : ℂ) * I)) t :=
      ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta h1).continuousAt
        (by fun_prop : Continuous fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I).continuousAt
    have hc2 : ContinuousAt (fun u : ℝ ↦ riemannZeta (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) t :=
      ContinuousAt.comp (g := riemannZeta)
        (f := fun u : ℝ ↦ (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I))
        (differentiableAt_riemannZeta h2).continuousAt
        (by fun_prop : Continuous fun u : ℝ ↦ (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)).continuousAt
    exact (hc1.sub hc2).continuousWithinAt
  have hP_cont : Continuous P := by
    refine continuous_finset_sum_c (Finset.Icc 1 N) _ fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by
      have := (Finset.mem_Icc.mp hn).1; omega)).ne'
    have hfun : (fun t : ℝ ↦ a n * ((n : ℂ) ^ (-((t : ℂ) * I)))) =
        fun t : ℝ ↦ a n * Complex.exp (Complex.log (n : ℂ) * -((t : ℂ) * I)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hn_ne]
    rw [hfun]; fun_prop
  have hint_split : (∫ t in (U - 1)..(2 * U + 1),
        ‖riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      2 * (∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2) + 2 * ((U + 2) * (12 / U) ^ 2) := by
    have hle_int : U - 1 ≤ 2 * U + 1 := by linarith
    have hint_lhs : IntervalIntegrable (fun t : ℝ ↦
        ‖riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2)
        volume (U - 1) (2 * U + 1) :=
      (hcont_f.norm.pow 2).intervalIntegrable_of_Icc hle_int
    have hint_P : IntervalIntegrable (fun t : ℝ ↦ ‖P t‖ ^ 2) volume (U - 1) (2 * U + 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ ‖P t‖ ^ 2).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on hle_int hint_lhs
      ((hint_P.const_mul 2).add (intervalIntegrable_const (c := 2 * (12 / U) ^ 2))) fun t ht ↦ by
        have htri : ‖riemannZeta (1 + (t : ℂ) * I) -
              riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ ‖P t‖ + 12 / U := by
          have hr := hrem_pt t ht
          have h1 : ‖riemannZeta (1 + (t : ℂ) * I) -
                riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
              ‖P t‖ + ‖(riemannZeta (1 + (t : ℂ) * I) -
                riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) - P t‖ := by
            calc _ = ‖P t + ((riemannZeta (1 + (t : ℂ) * I) -
                  riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) - P t)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          linarith
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2ab : (‖P t‖ + 12 / U) ^ 2 ≤ 2 * ‖P t‖ ^ 2 + 2 * (12 / U) ^ 2 := by
          nlinarith [sq_nonneg (‖P t‖ - 12 / U)]
        linarith
    rw [intervalIntegral.integral_add (hint_P.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : 2 * U + 1 - (U - 1) = U + 2 := by ring
    rw [hlen] at hm; linarith
  -- Final arithmetic
  have hlogN_le : 1 + Real.log N ≤ 3 * (1 + Real.log U) := by
    have h1 : (N : ℝ) ≤ U ^ 3 := by nlinarith
    have h2 := Real.log_le_log hN_pos h1
    rw [Real.log_pow] at h2; push_cast at h2
    have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    linarith
  have hlogN_sq : (1 + Real.log N) ^ 2 ≤ 9 * (1 + Real.log U) ^ 2 := by
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log N)
      hlogN_le 2
    linarith
  have hU_rem : U⁻¹ * (2 * ((U + 2) * (12 / U) ^ 2)) ≤ 1000 * (1 + Real.log U) ^ 2 / U := by
    have h1 : U + 2 ≤ 2 * U := by linarith
    have hlogU_ge : 1 ≤ (1 + Real.log U) ^ 2 := by
      have : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
      nlinarith
    calc U⁻¹ * (2 * ((U + 2) * (12 / U) ^ 2))
        ≤ U⁻¹ * (2 * ((2 * U) * (12 / U) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (by positivity)) zero_le_two) (by positivity)
      _ = 576 / U ^ 2 := by field_simp [hU_pos.ne']; ring
      _ ≤ 576 / U := div_le_div_of_nonneg_left (by norm_num) hU_pos (by nlinarith)
      _ ≤ 1000 * (1 + Real.log U) ^ 2 / U :=
          div_le_div_of_nonneg_right (by nlinarith) hU_pos.le
  have hP_l2' : U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2 ≤
      192 * σ ^ 2 + 1800 * (1 + Real.log U) ^ 2 / U := by
    have h1 : 200 * (1 : ℝ) ^ 2 * (1 + Real.log N) ^ 2 / U ≤
        1800 * (1 + Real.log U) ^ 2 / U :=
      div_le_div_of_nonneg_right (by nlinarith) hU_pos.le
    linarith
  have hmul_split := mul_le_mul_of_nonneg_left hint_split (inv_nonneg.mpr hU_pos.le)
  have hrew2 : U⁻¹ * (2 * (∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2) +
      2 * ((U + 2) * (12 / U) ^ 2)) =
      2 * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖P t‖ ^ 2) +
      U⁻¹ * (2 * ((U + 2) * (12 / U) ^ 2)) := by ring
  rw [hrew2] at hmul_split
  have hcomb_final : 2 * (192 * σ ^ 2 + 1800 * (1 + Real.log U) ^ 2 / U) +
      1000 * (1 + Real.log U) ^ 2 / U ≤ 384 * σ ^ 2 + 6000 * (1 + Real.log U) ^ 2 / U := by
    have h1 : 2 * (192 * σ ^ 2 + 1800 * (1 + Real.log U) ^ 2 / U) +
        1000 * (1 + Real.log U) ^ 2 / U =
        384 * σ ^ 2 + 4600 * ((1 + Real.log U) ^ 2 / U) := by ring
    have h2 : 384 * σ ^ 2 + 6000 * (1 + Real.log U) ^ 2 / U =
        384 * σ ^ 2 + 6000 * ((1 + Real.log U) ^ 2 / U) := by ring
    rw [h1, h2]
    linarith [show 0 ≤ (1 + Real.log U) ^ 2 / U by positivity]
  linarith

end RiemannZeta
