module

public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import PaperLib.NumberTheory.RiemannHypothesis.ZetaCriticalRatio
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.Complex.BorelCaratheodory
import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.DirichletBlaschke
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Subpower Vertical Growth on Zero-Free Half-Planes for $\zeta$ and Dirichlet $L$-Functions

This module establishes uniform subpower vertical growth bounds for both $\zeta(s)$ and
$\zeta(s)^{-1}$ under `QuasiRiemannHypothesis θ`, and for both $L(s, \chi)$ and $L(s, \chi)^{-1}$
under `DirichletCharacter.QuasiRiemannHypothesis χ θ` for nonprincipal Dirichlet characters
$\chi \neq 1$, together with holomorphy of the reciprocal functions on $\mathrm{Re}(s) > \theta$
and the twisted Möbius Dirichlet series identity on $\mathrm{Re}(s) > 1$.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `QuasiRiemannHypothesis.exists_norm_riemannZeta_add_inv_le`:
  under `QuasiRiemannHypothesis θ` ($1/2 \le \theta < 1$), for every $b > \theta$ and $\nu > 0$,
  $\|\zeta(\sigma + it)\| + \|\zeta(\sigma + it)^{-1}\| \le C (1 + |t|)^\nu$ uniformly for
  $\sigma \ge b$ and $|t| \ge 4$.
- `QuasiRiemannHypothesis.differentiableOn_invZeta_of_lt_re`,
  `QuasiRiemannHypothesis.differentiableOn_invZeta`,
  `QuasiRiemannHypothesis.exists_norm_invZeta_le_of_lt_re`:
  holomorphy and half-plane subpower growth of `(w - 1) / riemannZeta₁ w`
  (`RiemannHypothesis.invZeta`) on $\mathrm{Re}(w) > \theta$ for $\theta \ge 0$.
- `DirichletCharacter.QuasiRiemannHypothesis.exists_norm_LFunction_add_inv_le`:
  under `χ.QuasiRiemannHypothesis θ` ($\chi \neq 1$, $1/2 \le \theta < 1$), for every $b > \theta$
  and $\nu > 0$, $\|L(\sigma + it, \chi)\| + \|L(\sigma + it, \chi)^{-1}\| \le C (1 + |t|)^\nu$
  uniformly for $\sigma \ge b$ and $|t| \ge 4$.
- `DirichletCharacter.LSeries_moebius_mul_eq_inv_LFunction`:
  Dirichlet series identity $\sum_{n \ge 1} \mu(n) \chi(n) n^{-s} = L(s, \chi)^{-1}$ for
  $\mathrm{Re}(s) > 1$.
- `DirichletCharacter.QuasiRiemannHypothesis.differentiableOn_inv_LFunction`,
  `DirichletCharacter.QuasiRiemannHypothesis.exists_norm_inv_LFunction_le`:
  holomorphy and half-plane subpower growth of $L(w, \chi)^{-1}$ on $\mathrm{Re}(w) > \theta$ for
  $\chi \neq 1$.
-/

public section

open Complex Filter Metric Real Set Topology

private lemma norm_LSeries_le_three_of_bounded {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖LSeries f s‖ ≤ 3 := by
  have hs1 : 1 < s.re := by linarith
  have hs0 : (0 : ℝ) < (s.re : ℂ).re := by simp; linarith
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf n) hs1
  have hsum_re : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s.re) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hs1
  have hterm_le : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ s.re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      exact div_le_div_of_nonneg_right (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hre_ne : (s.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hre_eq : ∑' n : ℕ, ((1 : ℝ) / (n : ℝ) ^ s.re) = (riemannZeta (s.re : ℂ)).re := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs1), Complex.re_tsum]
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Complex.zero_cpow hre_ne, Real.zero_rpow (by linarith : s.re ≠ 0)]
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    · have h1 := (LSeriesSummable_one_iff (s := (s.re : ℂ))).mpr (by simpa using hs1)
      refine h1.congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, Complex.zero_cpow hre_ne]
      · simp [LSeries.term_of_ne_zero hn]
  have hne1 : (s.re : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hzeta_le : ‖riemannZeta (s.re : ℂ)‖ ≤ 3 := by
    have h1 := ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos hs0 hne1
    have hsub_eq : ‖(s.re : ℂ) - 1‖ = s.re - 1 := by
      rw [show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hinv_le : ‖(s.re : ℂ) - 1‖⁻¹ ≤ 2 := by
      rw [hsub_eq, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hdiv_eq : ‖(s.re : ℂ)‖ / (s.re : ℂ).re = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), ofReal_re,
        div_self (by linarith)]
    linarith
  calc ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s.re := hsum.norm.tsum_le_tsum hterm_le hsum_re
    _ = (riemannZeta (s.re : ℂ)).re := hre_eq
    _ ≤ ‖riemannZeta (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ 3 := hzeta_le

private lemma exists_exp_rpow_log_le {C a ν : ℝ}
    (hC : 0 < C) (ha0 : 0 < a) (ha1 : a < 1) (hν : 0 < ν) :
    ∃ C' > 0, ∀ t : ℝ, 4 ≤ |t| →
      Real.exp (C * (Real.log (2 + |t|)) ^ a) ≤ C' * (1 + |t|) ^ ν := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let U₀ : ℝ := (C / ν) ^ (1 / (1 - a))
  have hU₀_pos : 0 < U₀ := Real.rpow_pos_of_pos (div_pos hC hν) _
  let K : ℝ := C * U₀ ^ a
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨Real.exp K * (2 : ℝ) ^ ν, by positivity, fun t ht ↦ ?_⟩
  let u : ℝ := Real.log (2 + |t|)
  have hu_pos : 0 < u := Real.log_pos (by linarith [abs_nonneg t])
  have hsublin : C * u ^ a ≤ ν * u + K := by
    rcases le_or_gt u U₀ with hle | hgt
    · have h1 : C * u ^ a ≤ K :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le hle ha0.le) hC.le
      linarith [mul_nonneg hν.le hu_pos.le]
    · have hexp_neg : a - 1 < 0 := by linarith
      have hpow_le : u ^ (a - 1) ≤ U₀ ^ (a - 1) :=
        Real.rpow_le_rpow_of_nonpos hU₀_pos hgt.le hexp_neg.le
      have hU₀_pow : U₀ ^ (a - 1) = ν / C := by
        dsimp only [U₀]
        rw [← Real.rpow_mul (div_pos hC hν).le,
          show (1 / (1 - a)) * (a - 1) = -1 by field_simp [h1a.ne']; ring,
          Real.rpow_neg (div_pos hC hν).le, Real.rpow_one, inv_div]
      have hu_split : u ^ a = u ^ (a - 1) * u := by
        calc u ^ a = u ^ (a - 1 + 1) := by ring_nf
          _ = u ^ (a - 1) * u ^ (1 : ℝ) := Real.rpow_add hu_pos _ _
          _ = u ^ (a - 1) * u := by rw [Real.rpow_one]
      have h1 : C * u ^ a ≤ ν * u := by
        calc C * u ^ a = C * u ^ (a - 1) * u := by rw [hu_split]; ring
          _ ≤ C * (ν / C) * u := by gcongr; rw [← hU₀_pow]; exact hpow_le
          _ = ν * u := by field_simp [hC.ne']
      linarith
  calc Real.exp (C * u ^ a)
      ≤ Real.exp (ν * u + K) := Real.exp_le_exp.mpr hsublin
    _ = Real.exp K * Real.exp (u * ν) := by rw [Real.exp_add]; ring_nf
    _ = Real.exp K * (2 + |t|) ^ ν := by rw [Real.rpow_def_of_pos (by positivity)]
    _ ≤ Real.exp K * (2 * (1 + |t|)) ^ ν := by gcongr; linarith [abs_nonneg t]
    _ = (Real.exp K * (2 : ℝ) ^ ν) * (1 + |t|) ^ ν := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        ring

private lemma holomorphicLogOnBall_log_rpow_bound
    {L L_log : ℂ → ℂ} {θ b K_poly K_log : ℝ}
    (hθ_lo : 1 / 2 ≤ θ) (hb_lo : θ < b) (hb_hi : b < 1)
    (hK_poly : 1 ≤ K_poly) (hK_log : 1 ≤ K_log)
    (hL_diff : DifferentiableOn ℂ L {s : ℂ | θ < s.re ∧ 2 ≤ |s.im|})
    (hL_ne : ∀ s : ℂ, θ < s.re → 2 ≤ |s.im| → L s ≠ 0)
    (hL_poly : ∀ s : ℂ, θ + (b - θ) / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
      ‖L s‖ ≤ K_poly * (1 + |s.im|))
    (hL_log_diff : DifferentiableOn ℂ L_log {s : ℂ | 1 < s.re})
    (hL_log_exp : ∀ s : ℂ, 1 < s.re → Complex.exp (L_log s) = L s)
    (hL_log_bound : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖L_log s‖ ≤ K_log) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ C₃ > 0, ∀ t : ℝ, 4 ≤ |t| →
      let s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
      let R₃ : ℝ := 2 - θ - (b - θ) / 8
      let g : ℂ → ℂ := fun z ↦ Complex.holomorphicLogOnBall (fun w ↦ L (s₀ + w)) (L_log s₀) z
      (∀ z ∈ Metric.closedBall (0 : ℂ) (2 - b), z ∈ Metric.ball (0 : ℂ) R₃) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R₃, Complex.exp (g z) = L (s₀ + z)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (2 - b), ‖g z‖ ≤ C₃ * (Real.log (2 + |t|)) ^ a) := by
  let δ : ℝ := b - θ
  have hδ_pos : 0 < δ := sub_pos.mpr hb_lo
  let r₀ : ℝ := 1 / 2
  let r : ℝ := 2 - b
  let R₁ : ℝ := 2 - θ - δ / 2
  let R₂ : ℝ := 2 - θ - δ / 4
  let R₃ : ℝ := 2 - θ - δ / 8
  have hr₀_pos : 0 < r₀ := by norm_num [r₀]
  have h34_lt_r : (3 / 4 : ℝ) < r := by dsimp only [r]; linarith
  have hr₀_lt_r : r₀ < r := (by norm_num [r₀] : r₀ < 3 / 4).trans h34_lt_r
  have hr_lt_R₁ : r < R₁ := by dsimp only [r, R₁, δ]; linarith
  have hR₁_lt_R₂ : R₁ < R₂ := by dsimp only [R₁, R₂]; linarith
  have hR₂_lt_R₃ : R₂ < R₃ := by dsimp only [R₂, R₃]; linarith
  have hR₃_lt_32 : R₃ < 3 / 2 := by dsimp only [R₃, r₀] at *; linarith
  have hR₁_pos : 0 < R₁ := hr₀_pos.trans (hr₀_lt_r.trans hr_lt_R₁)
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans hR₁_lt_R₂
  have hR₃_pos : 0 < R₃ := hR₂_pos.trans hR₂_lt_R₃
  have h34_lt_R₃ : (3 / 4 : ℝ) < R₃ :=
    h34_lt_r.trans (hr_lt_R₁.trans (hR₁_lt_R₂.trans hR₂_lt_R₃))
  let a : ℝ := Complex.annulusExponent r₀ R₁ r
  have ha_mem : a ∈ Set.Ioo 0 1 :=
    Complex.annulusExponent_mem_Ioo hr₀_pos ⟨hr₀_lt_r, hr_lt_R₁⟩
  have ha_pos : 0 < a := ha_mem.1
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_mem.2.le
  have hK_poly_pos : 0 < K_poly := by linarith
  have hK_log_pos : 0 < K_log := by linarith
  have hlog_poly_nonneg : 0 ≤ Real.log (2 * K_poly) := Real.log_nonneg (by linarith)
  let C₂ : ℝ := 2 * R₁ / (R₂ - R₁) * (Real.log (2 * K_poly) + 1) +
    (R₂ + R₁) / (R₂ - R₁) * K_log
  have hR₂₁_pos : 0 < R₂ - R₁ := sub_pos.mpr hR₁_lt_R₂
  have hC₂_pos : 0 < C₂ := by
    have h1 : 0 < 2 * R₁ / (R₂ - R₁) * (Real.log (2 * K_poly) + 1) := by positivity
    have h2 : 0 < (R₂ + R₁) / (R₂ - R₁) * K_log := by positivity
    linarith
  let C₃ : ℝ := K_log ^ (1 - a) * C₂ ^ a
  have hC₃_pos : 0 < C₃ :=
    mul_pos (Real.rpow_pos_of_pos hK_log_pos _) (Real.rpow_pos_of_pos hC₂_pos _)
  refine ⟨a, ha_mem, C₃, hC₃_pos, fun t ht ↦ ?_⟩
  let s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  let g : ℂ → ℂ := fun z ↦ Complex.holomorphicLogOnBall (fun w ↦ L (s₀ + w)) (L_log s₀) z
  have hs₀_re : ∀ u : ℂ, (s₀ + u).re = 2 + u.re := fun u ↦ by simp [s₀]
  have hs₀_im : ∀ u : ℂ, (s₀ + u).im = t + u.im := fun u ↦ by simp [s₀]
  have hball_mem : ∀ w ∈ Metric.ball (0 : ℂ) R₃,
      θ < (s₀ + w).re ∧ (s₀ + w).re ≤ 4 ∧ 2 ≤ |(s₀ + w).im| ∧ |(s₀ + w).im| ≤ 2 * |t| := by
    intro w hw
    have hw_norm : ‖w‖ < R₃ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_re : |w.re| < R₃ := (Complex.abs_re_le_norm w).trans_lt hw_norm
    have hw_im : |w.im| < R₃ := (Complex.abs_im_le_norm w).trans_lt hw_norm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs₀_re]
      have := (abs_lt.mp hw_re).1
      dsimp only [R₃] at this
      linarith
    · rw [hs₀_re]
      have := (abs_lt.mp hw_re).2
      linarith
    · rw [hs₀_im]
      have htri : |t| ≤ |t + w.im| + |w.im| := by
        simpa [sub_eq_add_neg] using abs_add_le (t + w.im) (-w.im)
      linarith
    · rw [hs₀_im]
      have htri : |t + w.im| ≤ |t| + |w.im| := abs_add_le t w.im
      linarith
  have hQ_diff : DifferentiableOn ℂ (fun w ↦ L (s₀ + w)) (Metric.ball 0 R₃) :=
    hL_diff.comp (differentiable_const s₀ |>.add differentiable_id).differentiableOn
      fun w hw ↦ ⟨(hball_mem w hw).1, (hball_mem w hw).2.2.1⟩
  have hQ_ne : ∀ w ∈ Metric.ball (0 : ℂ) R₃, L (s₀ + w) ≠ 0 :=
    fun w hw ↦ hL_ne (s₀ + w) (hball_mem w hw).1 (hball_mem w hw).2.2.1
  have hL₀_exp : Complex.exp (L_log s₀) = L (s₀ + 0) := by
    rw [add_zero]
    exact hL_log_exp s₀ (by simp [s₀])
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R₃) :=
    Complex.differentiableOn_holomorphicLogOnBall hQ_diff hQ_ne hL₀_exp
  have hg_exp : ∀ z ∈ Metric.ball (0 : ℂ) R₃, Complex.exp (g z) = L (s₀ + z) :=
    fun z hz ↦ Complex.exp_holomorphicLogOnBall hQ_diff hQ_ne hL₀_exp hz
  have hg_zero : g 0 = L_log s₀ := Complex.holomorphicLogOnBall_zero _ _
  have h34_re : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 4), 1 < (s₀ + z).re := by
    intro z hz
    have hz_norm : ‖z‖ < 3 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz_re : |z.re| < 3 / 4 := (Complex.abs_re_le_norm z).trans_lt hz_norm
    have := (abs_lt.mp hz_re).1
    rw [hs₀_re]
    linarith
  have hg_eq_log : EqOn g (fun z ↦ L_log (s₀ + z)) (Metric.ball 0 (3 / 4)) :=
    TauCeti.eqOn_of_eqOn_exp_comp Metric.isOpen_ball
      (convex_ball (0 : ℂ) (3 / 4)).isPreconnected
      (hg_diff.mono (Metric.ball_subset_ball h34_lt_R₃.le))
      (hL_log_diff.comp (differentiable_const s₀ |>.add differentiable_id).differentiableOn
        fun z hz ↦ h34_re z hz)
      (fun z hz ↦ hg_exp z (Metric.ball_subset_ball h34_lt_R₃.le hz))
      (fun z hz ↦ hL_log_exp (s₀ + z) (h34_re z hz))
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4))
      (by simp [hg_zero])
  have hg_inner : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖g z‖ ≤ K_log := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (3 / 4) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz_norm.trans_lt (by norm_num [r₀])
    rw [hg_eq_log hz_ball]
    have hz_re : |z.re| ≤ r₀ := (Complex.abs_re_le_norm z).trans hz_norm
    have hs_re : 3 / 2 ≤ (s₀ + z).re := by
      have := (abs_le.mp hz_re).1
      rw [hs₀_re]
      dsimp only [r₀] at this
      linarith
    exact hL_log_bound (s₀ + z) hs_re
  have hlog_ge_one : 1 < Real.log (2 + |t|) := by
    have hexp : Real.exp 1 < 2 + |t| := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp
  let M : ℝ := (Real.log (2 * K_poly) + 1) * Real.log (2 + |t|)
  have hg_re_M : ∀ w ∈ Metric.ball (0 : ℂ) R₂, (g w).re ≤ M := by
    intro w hw
    have hw_R₃ : w ∈ Metric.ball (0 : ℂ) R₃ := Metric.ball_subset_ball hR₂_lt_R₃.le hw
    have hw_norm : ‖w‖ < R₂ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_re_lo : θ + δ / 8 ≤ (s₀ + w).re := by
      have h1 := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw_norm)).1
      rw [hs₀_re]
      dsimp only [R₂] at h1
      linarith
    have hw_re_hi : (s₀ + w).re ≤ 4 := (hball_mem w hw_R₃).2.1
    have hw_im_lo : 2 ≤ |(s₀ + w).im| := (hball_mem w hw_R₃).2.2.1
    have hw_im_hi : |(s₀ + w).im| ≤ 2 * |t| := (hball_mem w hw_R₃).2.2.2
    have hL_le : ‖L (s₀ + w)‖ ≤ (2 * K_poly) * (2 + |t|) := by
      calc ‖L (s₀ + w)‖
          ≤ K_poly * (1 + |(s₀ + w).im|) := hL_poly (s₀ + w) hw_re_lo hw_re_hi hw_im_lo
        _ ≤ K_poly * (1 + 2 * |t|) := by gcongr
        _ ≤ (2 * K_poly) * (2 + |t|) := by
            have h2 : 1 + 2 * |t| ≤ 2 * (2 + |t|) := by linarith [abs_nonneg t]
            nlinarith
    have hL_pos : 0 < ‖L (s₀ + w)‖ := by
      rw [← hg_exp w hw_R₃, Complex.norm_exp]
      exact Real.exp_pos _
    have hre_eq : (g w).re = Real.log ‖L (s₀ + w)‖ := by
      rw [← hg_exp w hw_R₃, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    calc Real.log ‖L (s₀ + w)‖
        ≤ Real.log ((2 * K_poly) * (2 + |t|)) := Real.log_le_log hL_pos hL_le
      _ = Real.log (2 * K_poly) + Real.log (2 + |t|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (2 * K_poly) * Real.log (2 + |t|) + Real.log (2 + |t|) := by nlinarith
      _ = M := by dsimp only [M]; ring
  have hg_outer : ∀ z ∈ Metric.closedBall (0 : ℂ) R₁, ‖g z‖ ≤ C₂ * Real.log (2 + |t|) := by
    intro z hz
    have hbc := Complex.norm_le_borelCaratheodory_closedBall hR₁_pos.le hR₁_lt_R₂
      (hg_diff.mono (Metric.ball_subset_ball hR₂_lt_R₃.le)) hg_re_M hz
    have h0 : ‖g 0‖ ≤ K_log * Real.log (2 + |t|) := by
      have h0_le : ‖g 0‖ ≤ K_log := hg_inner 0 (Metric.mem_closedBall_self hr₀_pos.le)
      nlinarith
    have hcoeff_pos : 0 ≤ (R₂ + R₁) / (R₂ - R₁) := by positivity
    calc ‖g z‖ ≤ 2 * R₁ / (R₂ - R₁) * M + (R₂ + R₁) / (R₂ - R₁) * ‖g 0‖ := hbc
      _ ≤ 2 * R₁ / (R₂ - R₁) * M +
            (R₂ + R₁) / (R₂ - R₁) * (K_log * Real.log (2 + |t|)) := by gcongr
      _ = C₂ * Real.log (2 + |t|) := by dsimp only [C₂, M]; ring
  have hsub_ann_R₃ : Complex.closedAnnulusAt (0 : ℂ) r₀ R₁ ⊆ Metric.ball (0 : ℂ) R₃ := by
    intro z hz
    rw [Complex.mem_closedAnnulusAt, sub_zero] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.2.trans_lt (hR₁_lt_R₂.trans hR₂_lt_R₃)
  have hsub_open_R₃ : Complex.openAnnulusAt (0 : ℂ) r₀ R₁ ⊆ Metric.ball (0 : ℂ) R₃ :=
    (Complex.openAnnulusAt_subset_closedAnnulusAt 0 r₀ R₁).trans hsub_ann_R₃
  have hcont_ann : ContinuousOn g (Complex.closedAnnulusAt 0 r₀ R₁) :=
    hg_diff.continuousOn.mono hsub_ann_R₃
  have hdiff_ann : DifferentiableOn ℂ g (Complex.openAnnulusAt 0 r₀ R₁) :=
    hg_diff.mono hsub_open_R₃
  have h_three := Complex.circleMaxNorm_le_rpow_annulusExponent hr₀_pos
    (hr₀_lt_r.trans hr_lt_R₁) hcont_ann hdiff_ann ⟨hr₀_lt_r.le, hr_lt_R₁.le⟩
  have h_cm_r₀ : Complex.circleMaxNorm g 0 r₀ ≤ K_log :=
    (Complex.circleMaxNorm_le_iff hr₀_pos.le
      (hcont_ann.mono (Complex.sphere_subset_closedAnnulusAt ⟨le_rfl,
        (hr₀_lt_r.trans hr_lt_R₁).le⟩))).mpr
      fun w hw ↦ hg_inner w (Metric.sphere_subset_closedBall hw)
  have h_cm_R₁ : Complex.circleMaxNorm g 0 R₁ ≤ C₂ * Real.log (2 + |t|) :=
    (Complex.circleMaxNorm_le_iff hR₁_pos.le
      (hcont_ann.mono (Complex.sphere_subset_closedAnnulusAt
        ⟨(hr₀_lt_r.trans hr_lt_R₁).le, le_rfl⟩))).mpr
      fun w hw ↦ hg_outer w (Metric.sphere_subset_closedBall hw)
  have h_cm_r₀_nonneg : 0 ≤ Complex.circleMaxNorm g 0 r₀ :=
    Complex.circleMaxNorm_nonneg hr₀_pos.le
      (hcont_ann.mono (Complex.sphere_subset_closedAnnulusAt ⟨le_rfl,
        (hr₀_lt_r.trans hr_lt_R₁).le⟩))
  have h_cm_R₁_nonneg : 0 ≤ Complex.circleMaxNorm g 0 R₁ :=
    Complex.circleMaxNorm_nonneg hR₁_pos.le
      (hcont_ann.mono (Complex.sphere_subset_closedAnnulusAt
        ⟨(hr₀_lt_r.trans hr_lt_R₁).le, le_rfl⟩))
  have h_cm_r : Complex.circleMaxNorm g 0 r ≤ C₃ * (Real.log (2 + |t|)) ^ a := by
    calc Complex.circleMaxNorm g 0 r
        ≤ Complex.circleMaxNorm g 0 r₀ ^ (1 - a) *
            Complex.circleMaxNorm g 0 R₁ ^ a := h_three
      _ ≤ K_log ^ (1 - a) * (C₂ * Real.log (2 + |t|)) ^ a := by gcongr
      _ = C₃ * (Real.log (2 + |t|)) ^ a := by
          rw [Real.mul_rpow hC₂_pos.le (by positivity)]
          dsimp only [C₃]
          ring
  have hsub_r_R₃ : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R₃ :=
    (Metric.closedBall_subset_ball hr_lt_R₁).trans
      (Metric.ball_subset_ball (hR₁_lt_R₂.trans hR₂_lt_R₃).le)
  refine ⟨fun z hz ↦ hsub_r_R₃ hz, hg_exp, fun z hz ↦ ?_⟩
  have hle_cm := Complex.norm_le_circleMaxNorm_of_mem_closedBall
    (hg_diff.continuousOn.mono hsub_r_R₃)
    (hg_diff.mono (Metric.ball_subset_ball (hr_lt_R₁.trans (hR₁_lt_R₂.trans hR₂_lt_R₃)).le))
    hz
  exact hle_cm.trans h_cm_r

private theorem exists_subpower_of_zeroFree_eulerLog
    {L L_log : ℂ → ℂ} {θ b ν C_poly C_log C_right : ℝ}
    (hθ_lo : 1 / 2 ≤ θ) (hb_lo : θ < b) (hb_hi : b < 1) (hν : 0 < ν)
    (hL_diff : DifferentiableOn ℂ L {s : ℂ | θ < s.re ∧ 2 ≤ |s.im|})
    (hL_ne : ∀ s : ℂ, θ < s.re → 2 ≤ |s.im| → L s ≠ 0)
    (hL_poly : ∀ s : ℂ, θ + (b - θ) / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
      ‖L s‖ ≤ C_poly * (1 + |s.im|))
    (hL_log_diff : DifferentiableOn ℂ L_log {s : ℂ | 1 < s.re})
    (hL_log_exp : ∀ s : ℂ, 1 < s.re → Complex.exp (L_log s) = L s)
    (hL_log_bound : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖L_log s‖ ≤ C_log)
    (hL_right : ∀ s : ℂ, 2 ≤ s.re → ‖L s‖ + ‖(L s)⁻¹‖ ≤ C_right) :
    ∃ C > 0, ∀ σ t : ℝ, b ≤ σ → 4 ≤ |t| →
      ‖L ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖(L ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C * (1 + |t|) ^ ν := by
  let K_poly : ℝ := max C_poly 1
  have hK_poly_ge : 1 ≤ K_poly := le_max_right _ _
  let K_log : ℝ := max C_log 1
  have hK_log_ge : 1 ≤ K_log := le_max_right _ _
  let K_right : ℝ := max C_right 1
  have hK_right_ge : 1 ≤ K_right := le_max_right _ _
  have hK_right_pos : 0 < K_right := by linarith
  have hL_poly' : ∀ s : ℂ, θ + (b - θ) / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
      ‖L s‖ ≤ K_poly * (1 + |s.im|) := fun s h1 h2 h3 ↦
    (hL_poly s h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hL_log' : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖L_log s‖ ≤ K_log := fun s hs ↦
    (hL_log_bound s hs).trans (le_max_left _ _)
  obtain ⟨a, ⟨ha0, ha1⟩, C₃, hC₃_pos, hlog_bound⟩ :=
    holomorphicLogOnBall_log_rpow_bound hθ_lo hb_lo hb_hi hK_poly_ge hK_log_ge
      hL_diff hL_ne hL_poly' hL_log_diff hL_log_exp hL_log'
  obtain ⟨C₄, hC₄_pos, hexp_bound⟩ := exists_exp_rpow_log_le hC₃_pos ha0 ha1 hν
  let C : ℝ := max (2 * C₄) K_right
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun σ t hσ ht ↦ ?_⟩
  by_cases hσ2 : 2 ≤ σ
  · have hs_re : 2 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ2]
    have hpow : (1 : ℝ) ≤ (1 + |t|) ^ ν :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) hν.le
    calc ‖L ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖(L ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
        ≤ C_right := hL_right _ hs_re
      _ ≤ K_right := le_max_left _ _
      _ ≤ K_right * (1 + |t|) ^ ν := le_mul_of_one_le_right hK_right_pos.le hpow
      _ ≤ C * (1 + |t|) ^ ν := by gcongr; exact le_max_right _ _
  · push Not at hσ2
    obtain ⟨hsub_ball, hg_exp, hg_le⟩ := hlog_bound t ht
    let s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    let z : ℂ := ((σ - 2 : ℝ) : ℂ)
    have hz_norm : ‖z‖ = 2 - σ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    have hz_mem_r : z ∈ Metric.closedBall (0 : ℂ) (2 - b) := by
      rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
      linarith
    have hz_mem_R₃ := hsub_ball z hz_mem_r
    have hg_z_le := hg_le z hz_mem_r
    have hs_eq : (σ : ℂ) + (t : ℂ) * Complex.I = s₀ + z := by
      apply Complex.ext <;> simp [s₀, z]
    have hexp_L :
        Complex.exp (Complex.holomorphicLogOnBall (fun w ↦ L (s₀ + w)) (L_log s₀) z) =
          L ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      rw [hs_eq]
      exact hg_exp z hz_mem_R₃
    have hnorm_L : ‖L ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (C₃ * (Real.log (2 + |t|)) ^ a) := by
      rw [← hexp_L, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hg_z_le)
    have hnorm_inv : ‖(L ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤
        Real.exp (C₃ * (Real.log (2 + |t|)) ^ a) := by
      rw [← hexp_L, ← Complex.exp_neg, Complex.norm_exp]
      exact Real.exp_le_exp.mpr
        (((Complex.re_le_norm _).trans (by rw [norm_neg])).trans hg_z_le)
    have hexp_t := hexp_bound t ht
    calc ‖L ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖(L ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
        ≤ 2 * Real.exp (C₃ * (Real.log (2 + |t|)) ^ a) := by linarith
      _ ≤ 2 * (C₄ * (1 + |t|) ^ ν) := by gcongr
      _ = (2 * C₄) * (1 + |t|) ^ ν := by ring
      _ ≤ C * (1 + |t|) ^ ν := by gcongr; exact le_max_left _ _

namespace QuasiRiemannHypothesis

/-- Under `QuasiRiemannHypothesis θ` with $1/2 \le \theta < 1$, for every $b > \theta$ and
$\nu > 0$, there exists $C > 0$ such that
$\|\zeta(\sigma + it)\| + \|\zeta(\sigma + it)^{-1}\| \le C (1 + |t|)^\nu$
uniformly for all $\sigma \ge b$ and $|t| \ge 4$. -/
theorem exists_norm_riemannZeta_add_inv_le
    {θ b ν : ℝ} (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1)
    (hQRH : QuasiRiemannHypothesis θ) (hb : θ < b) (hν : 0 < ν) :
    ∃ C > 0, ∀ σ t : ℝ, b ≤ σ → 4 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C * (1 + |t|) ^ ν := by
  set b' : ℝ := min b ((θ + 1) / 2)
  have hb'_lo : θ < b' := lt_min hb (by linarith)
  have hb'_hi : b' < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hb'_le : b' ≤ b := min_le_left _ _
  set χ₁ : DirichletCharacter ℂ 1 := 1
  have hL_diff : DifferentiableOn ℂ riemannZeta {s : ℂ | θ < s.re ∧ 2 ≤ |s.im|} := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by
      have := hs.2
      rw [h, one_im, abs_zero] at this
      norm_num at this
    exact (differentiableAt_riemannZeta hs1).differentiableWithinAt
  have hL_ne : ∀ s : ℂ, θ < s.re → 2 ≤ |s.im| → riemannZeta s ≠ 0 := by
    intro s hs_re hs_im
    have hs1 : s ≠ 1 := fun h ↦ by
      rw [h, one_im, abs_zero] at hs_im
      norm_num at hs_im
    exact hQRH.riemannZeta_ne_zero_of_lt_re (by linarith) hs_re hs1
  have hL_poly : ∀ s : ℂ, θ + (b' - θ) / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ (9 : ℝ) * (1 + |s.im|) := by
    intro s hs_lo hs_hi hs_im
    have hδ_pos : 0 < b' - θ := sub_pos.mpr hb'_lo
    have hs_half : 1 / 2 < s.re := by linarith
    have hs_pos : 0 < s.re := by linarith
    have hs1 : s ≠ 1 := fun h ↦ by
      rw [h, one_im, abs_zero] at hs_im
      norm_num at hs_im
    have h1 := ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos hs_pos hs1
    have hsub_ge : 2 ≤ ‖s - 1‖ := by
      have h2 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at h2
      exact hs_im.trans h2
    have hinv_le : ‖s - 1‖⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      linarith
    have hnorm_le : ‖s‖ ≤ 4 + |s.im| := by
      have htri := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hs_pos] at htri
      linarith
    have hdiv_le : ‖s‖ / s.re ≤ 2 * (4 + |s.im|) := by
      calc ‖s‖ / s.re ≤ (4 + |s.im|) / (1 / 2) :=
            div_le_div₀ (by positivity) hnorm_le (by norm_num) hs_half.le
        _ = 2 * (4 + |s.im|) := by ring
    linarith
  have hL_log_exp : ∀ s : ℂ, 1 < s.re →
      Complex.exp (LSeries χ₁.eulerLogCoeff s) = riemannZeta s := by
    intro s hs
    simpa [χ₁, DirichletCharacter.LFunction_modOne_eq] using χ₁.exp_LSeries_eulerLogCoeff hs
  have hL_log_bound : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖LSeries χ₁.eulerLogCoeff s‖ ≤ 3 :=
    fun _ hs ↦ norm_LSeries_le_three_of_bounded χ₁.norm_eulerLogCoeff_le_one hs
  have hL_right : ∀ s : ℂ, 2 ≤ s.re → ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ 4 := by
    intro s hs
    have h1 := ExplicitPrimeAbundancy.norm_riemannZeta_le_two_of_two_le_re hs
    have h2 := DirichletCharacter.inv_norm_riemannZeta_le (by linarith : 1 < s.re)
    have hinv : 1 / (s.re - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_subpower_of_zeroFree_eulerLog hθ_lo hb'_lo hb'_hi hν
    hL_diff hL_ne hL_poly χ₁.differentiableOn_LSeries_eulerLogCoeff hL_log_exp
    hL_log_bound hL_right
  exact ⟨C, hC, fun σ t hσ ht ↦ hbound σ t (hb'_le.trans hσ) ht⟩

/-- Under `QuasiRiemannHypothesis θ` with $\theta \ge 0$, the holomorphic continuation
$(w - 1) / \zeta_1(w)$ of $\zeta(w)^{-1}$ is complex differentiable on the half-plane
$\{w \in \mathbb{C} : \mathrm{Re}(w) > \theta\}$. -/
theorem differentiableOn_invZeta_of_lt_re
    {θ : ℝ} (hθ : 0 ≤ θ) (hQRH : QuasiRiemannHypothesis θ) :
    DifferentiableOn ℂ (fun w ↦ (w - 1) / riemannZeta₁ w) {w : ℂ | θ < w.re} := by
  intro w hw
  have hnz : riemannZeta₁ w ≠ 0 := by
    by_cases hw1 : w = 1
    · subst hw1
      simp [riemannZeta₁_one]
    · exact (RiemannZeta.riemannZeta₁_eq_zero_iff hw1).not.mpr
        (hQRH.riemannZeta_ne_zero_of_lt_re (hθ.trans_lt hw) hw hw1)
  exact ((differentiableAt_id.sub_const 1).div
    (differentiable_riemannZeta₁ w) hnz).differentiableWithinAt

/-- Under `QuasiRiemannHypothesis θ` with $\theta \ge 0$, `RiemannHypothesis.invZeta` is complex
differentiable on the half-plane $\{w \in \mathbb{C} : \mathrm{Re}(w) > \theta\}$. -/
theorem differentiableOn_invZeta
    {θ : ℝ} (hθ : 0 ≤ θ) (hQRH : QuasiRiemannHypothesis θ) :
    DifferentiableOn ℂ RiemannHypothesis.invZeta {w : ℂ | θ < w.re} :=
  (differentiableOn_invZeta_of_lt_re hθ hQRH).congr fun w _ ↦
    RiemannHypothesis.invZeta_def w

/-- Under `QuasiRiemannHypothesis θ` with $1/2 \le \theta < 1$, for every $b > \theta$ and
$\nu > 0$, `RiemannHypothesis.invZeta` satisfies
$\|\mathrm{invZeta}(w)\| \le C (1 + |\mathrm{Im}(w)|)^\nu$ uniformly on the entire closed
half-plane $\{w \in \mathbb{C} : b \le \mathrm{Re}(w)\}$. -/
theorem exists_norm_invZeta_le_of_lt_re
    {θ b ν : ℝ} (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1)
    (hQRH : QuasiRiemannHypothesis θ) (hb : θ < b) (hν : 0 < ν) :
    ∃ C > 0, ∀ w : ℂ, b ≤ w.re → ‖RiemannHypothesis.invZeta w‖ ≤ C * (1 + |w.im|) ^ ν := by
  set b' : ℝ := min b 2
  have hb'_lo : θ < b' := lt_min hb (by linarith)
  have hb'_le2 : b' ≤ 2 := min_le_right _ _
  have hb'_le : b' ≤ b := min_le_left _ _
  obtain ⟨C₁, hC₁, hvert⟩ := hQRH.exists_norm_riemannZeta_add_inv_le hθ_lo hθ_hi hb'_lo hν
  set K : Set ℂ := (Complex.re ⁻¹' Set.Icc b' 2) ∩ ((abs ∘ Complex.im) ⁻¹' Set.Iic 4)
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Iic.preimage (continuous_abs.comp Complex.continuous_im))
  have hK_sub_ball : K ⊆ Metric.closedBall (0 : ℂ) 6 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw_re_pos : 0 < w.re := by linarith [hw.1.1]
    have him4 : |w.im| ≤ 4 := hw.2
    have htri := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw_re_pos] at htri
    linarith [hw.1.2]
  have hK_compact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 6) hK_closed hK_sub_ball
  have hK_sub_dom : K ⊆ {w : ℂ | θ < w.re} := fun w hw ↦ hb'_lo.trans_le hw.1.1
  have hK_cont : ContinuousOn RiemannHypothesis.invZeta K :=
    (hQRH.differentiableOn_invZeta (by linarith)).continuousOn.mono hK_sub_dom
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  set C : ℝ := max C₁ (max 2 M)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC_pos, fun w hw_re ↦ ?_⟩
  have hw_re' : b' ≤ w.re := hb'_le.trans hw_re
  have hpow : (1 : ℝ) ≤ (1 + |w.im|) ^ ν :=
    Real.one_le_rpow (by linarith [abs_nonneg w.im]) hν.le
  by_cases him : 4 ≤ |w.im|
  · have hw1 : w ≠ 1 := fun h ↦ by
      rw [h, one_im, abs_zero] at him
      norm_num at him
    rw [RiemannHypothesis.invZeta_eq_inv_riemannZeta hw1]
    have h_add := hvert w.re w.im hw_re' him
    rw [Complex.re_add_im w] at h_add
    have hle_C₁ : ‖(riemannZeta w)⁻¹‖ ≤ C₁ * (1 + |w.im|) ^ ν := by
      linarith [norm_nonneg (riemannZeta w)]
    exact hle_C₁.trans (by gcongr; exact le_max_left _ _)
  · push Not at him
    by_cases hw2 : 2 ≤ w.re
    · have hw1 : w ≠ 1 := fun h ↦ by
        rw [h, one_re] at hw2
        linarith
      rw [RiemannHypothesis.invZeta_eq_inv_riemannZeta hw1]
      have hinv := DirichletCharacter.inv_norm_riemannZeta_le (by linarith : 1 < w.re)
      have hinv_le : ‖(riemannZeta w)⁻¹‖ ≤ 2 := by
        have h1 : 1 / (w.re - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      calc ‖(riemannZeta w)⁻¹‖ ≤ 2 := hinv_le
        _ ≤ 2 * (1 + |w.im|) ^ ν := le_mul_of_one_le_right (by norm_num) hpow
        _ ≤ C * (1 + |w.im|) ^ ν := by
            gcongr
            exact (le_max_left 2 M).trans (le_max_right C₁ _)
    · push Not at hw2
      have hwK : w ∈ K := ⟨⟨hw_re', hw2.le⟩, him.le⟩
      have hwM : ‖RiemannHypothesis.invZeta w‖ ≤ M := hM w hwK
      have hM_le_C : M ≤ C := (le_max_right 2 M).trans (le_max_right C₁ _)
      have hC_nonneg : 0 ≤ C := hC_pos.le
      calc ‖RiemannHypothesis.invZeta w‖ ≤ M := hwM
        _ ≤ C := hM_le_C
        _ ≤ C * (1 + |w.im|) ^ ν := le_mul_of_one_le_right hC_nonneg hpow

end QuasiRiemannHypothesis

namespace DirichletCharacter

/-- Under `DirichletCharacter.QuasiRiemannHypothesis χ θ` for a nonprincipal character
$\chi \neq 1$ with $1/2 \le \theta < 1$, for every $b > \theta$ and $\nu > 0$, there exists
$C > 0$ such that
$\|L(\sigma + it, \chi)\| + \|L(\sigma + it, \chi)^{-1}\| \le C (1 + |t|)^\nu$
uniformly for all $\sigma \ge b$ and $|t| \ge 4$. -/
theorem QuasiRiemannHypothesis.exists_norm_LFunction_add_inv_le
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {θ b ν : ℝ} (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1)
    (hQRH : χ.QuasiRiemannHypothesis θ) (hb : θ < b) (hν : 0 < ν) :
    ∃ C > 0, ∀ σ t : ℝ, b ≤ σ → 4 ≤ |t| →
      ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖(χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ C * (1 + |t|) ^ ν := by
  set b' : ℝ := min b ((θ + 1) / 2)
  have hb'_lo : θ < b' := lt_min hb (by linarith)
  have hb'_hi : b' < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hb'_le : b' ≤ b := min_le_left _ _
  have hL_diff : DifferentiableOn ℂ χ.LFunction {s : ℂ | θ < s.re ∧ 2 ≤ |s.im|} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hL_ne : ∀ s : ℂ, θ < s.re → 2 ≤ |s.im| → χ.LFunction s ≠ 0 :=
    fun s hs_re _ ↦ hQRH.LFunction_ne_zero_of_ne_one hχ hs_re
  have hL_poly : ∀ s : ℂ, θ + (b' - θ) / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ (8 * (N : ℝ)) * (1 + |s.im|) := by
    intro s hs_lo hs_hi _
    have hδ_pos : 0 < b' - θ := sub_pos.mpr hb'_lo
    have hs_half : 1 / 2 < s.re := by linarith
    have hs_pos : 0 < s.re := by linarith
    have h1 := DirichletCharacter.norm_LFunction_le_level_mul_norm_div_re χ hχ hs_pos
    have hnorm_le : ‖s‖ ≤ 4 * (1 + |s.im|) := by
      have htri := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hs_pos] at htri
      linarith
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc ‖χ.LFunction s‖ ≤ (N : ℝ) * ‖s‖ / s.re := h1
      _ ≤ (N : ℝ) * (4 * (1 + |s.im|)) / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_le hN_nonneg)
            (by norm_num) hs_half.le
      _ = (8 * (N : ℝ)) * (1 + |s.im|) := by ring
  have hL_log_bound : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖LSeries χ.eulerLogCoeff s‖ ≤ 3 :=
    fun _ hs ↦ norm_LSeries_le_three_of_bounded χ.norm_eulerLogCoeff_le_one hs
  have hL_right : ∀ s : ℂ, 2 ≤ s.re → ‖χ.LFunction s‖ + ‖(χ.LFunction s)⁻¹‖ ≤ 5 := by
    intro s hs
    have hs1 : 1 < s.re := by linarith
    have hL_eq : χ.LFunction s = LSeries (fun n : ℕ ↦ χ n) s := χ.LFunction_eq_LSeries hs1
    have hL_le : ‖χ.LFunction s‖ ≤ 3 := by
      rw [hL_eq]
      exact norm_LSeries_le_three_of_bounded (fun n ↦ χ.norm_le_one n) (by linarith)
    have hinv_le : ‖(χ.LFunction s)⁻¹‖ ≤ 2 := by
      have h1 := DirichletCharacter.inv_norm_LFunction_le χ hs1
      have h2 : 1 / (s.re - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_subpower_of_zeroFree_eulerLog hθ_lo hb'_lo hb'_hi hν
    hL_diff hL_ne hL_poly χ.differentiableOn_LSeries_eulerLogCoeff
    (fun _ hs ↦ χ.exp_LSeries_eulerLogCoeff hs) hL_log_bound hL_right
  exact ⟨C, hC, fun σ t hσ ht ↦ hbound σ t (hb'_le.trans hσ) ht⟩

/-- On the half-plane $\mathrm{Re}(s) > 1$, the Dirichlet series of the twisted Möbius function
$n \mapsto \mu(n) \chi(n)$ equals $L(s, \chi)^{-1}$. -/
theorem LSeries_moebius_mul_eq_inv_LFunction
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ) * χ n) s = (χ.LFunction s)⁻¹ := by
  have hmul : LSeries (fun n ↦ χ n) s *
      LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ) * χ n) s = 1 := by
    have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    have hfun : (fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) =
        (fun n ↦ (ArithmeticFunction.moebius n : ℂ) * χ n) := by
      ext n
      simp [mul_comm]
    rwa [hfun] at h
  rw [← χ.LFunction_eq_LSeries hs] at hmul
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Under `DirichletCharacter.QuasiRiemannHypothesis χ θ` for a nonprincipal character
$\chi \neq 1$, the reciprocal $w \mapsto L(w, \chi)^{-1}$ is complex differentiable on
$\{w \in \mathbb{C} : \mathrm{Re}(w) > \theta\}$. -/
theorem QuasiRiemannHypothesis.differentiableOn_inv_LFunction
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {θ : ℝ} (hQRH : χ.QuasiRiemannHypothesis θ) :
    DifferentiableOn ℂ (fun w ↦ (χ.LFunction w)⁻¹) {w : ℂ | θ < w.re} :=
  fun w hw ↦ ((DirichletCharacter.differentiable_LFunction hχ w).inv
    (hQRH.LFunction_ne_zero_of_ne_one hχ hw)).differentiableWithinAt

/-- Under `DirichletCharacter.QuasiRiemannHypothesis χ θ` for a nonprincipal character
$\chi \neq 1$ with $1/2 \le \theta < 1$, for every $b > \theta$ and $\nu > 0$,
$L(w, \chi)^{-1}$ satisfies $\|L(w, \chi)^{-1}\| \le C (1 + |\mathrm{Im}(w)|)^\nu$
uniformly on the entire closed half-plane $\{w \in \mathbb{C} : b \le \mathrm{Re}(w)\}$. -/
theorem QuasiRiemannHypothesis.exists_norm_inv_LFunction_le
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {θ b ν : ℝ} (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1)
    (hQRH : χ.QuasiRiemannHypothesis θ) (hb : θ < b) (hν : 0 < ν) :
    ∃ C > 0, ∀ w : ℂ, b ≤ w.re → ‖(χ.LFunction w)⁻¹‖ ≤ C * (1 + |w.im|) ^ ν := by
  set b' : ℝ := min b 2
  have hb'_lo : θ < b' := lt_min hb (by linarith)
  have hb'_le2 : b' ≤ 2 := min_le_right _ _
  have hb'_le : b' ≤ b := min_le_left _ _
  obtain ⟨C₁, hC₁, hvert⟩ := hQRH.exists_norm_LFunction_add_inv_le hχ hθ_lo hθ_hi hb'_lo hν
  set K : Set ℂ := (Complex.re ⁻¹' Set.Icc b' 2) ∩ ((abs ∘ Complex.im) ⁻¹' Set.Iic 4)
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Iic.preimage (continuous_abs.comp Complex.continuous_im))
  have hK_sub_ball : K ⊆ Metric.closedBall (0 : ℂ) 6 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw_re_pos : 0 < w.re := by linarith [hw.1.1]
    have him4 : |w.im| ≤ 4 := hw.2
    have htri := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw_re_pos] at htri
    linarith [hw.1.2]
  have hK_compact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 6) hK_closed hK_sub_ball
  have hK_sub_dom : K ⊆ {w : ℂ | θ < w.re} := fun w hw ↦ hb'_lo.trans_le hw.1.1
  have hK_cont : ContinuousOn (fun w ↦ (χ.LFunction w)⁻¹) K :=
    (hQRH.differentiableOn_inv_LFunction hχ).continuousOn.mono hK_sub_dom
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  set C : ℝ := max C₁ (max 2 M)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC_pos, fun w hw_re ↦ ?_⟩
  have hw_re' : b' ≤ w.re := hb'_le.trans hw_re
  have hpow : (1 : ℝ) ≤ (1 + |w.im|) ^ ν :=
    Real.one_le_rpow (by linarith [abs_nonneg w.im]) hν.le
  by_cases him : 4 ≤ |w.im|
  · have h_add := hvert w.re w.im hw_re' him
    rw [Complex.re_add_im w] at h_add
    have hle_C₁ : ‖(χ.LFunction w)⁻¹‖ ≤ C₁ * (1 + |w.im|) ^ ν := by
      linarith [norm_nonneg (χ.LFunction w)]
    exact hle_C₁.trans (by gcongr; exact le_max_left _ _)
  · push Not at him
    by_cases hw2 : 2 ≤ w.re
    · have hinv := DirichletCharacter.inv_norm_LFunction_le χ (by linarith : 1 < w.re)
      have hinv_le : ‖(χ.LFunction w)⁻¹‖ ≤ 2 := by
        have h1 : 1 / (w.re - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      calc ‖(χ.LFunction w)⁻¹‖ ≤ 2 := hinv_le
        _ ≤ 2 * (1 + |w.im|) ^ ν := le_mul_of_one_le_right (by norm_num) hpow
        _ ≤ C * (1 + |w.im|) ^ ν := by
            gcongr
            exact (le_max_left 2 M).trans (le_max_right C₁ _)
    · push Not at hw2
      have hwK : w ∈ K := ⟨⟨hw_re', hw2.le⟩, him.le⟩
      have hwM : ‖(χ.LFunction w)⁻¹‖ ≤ M := hM w hwK
      have hM_le_C : M ≤ C := (le_max_right 2 M).trans (le_max_right C₁ _)
      have hC_nonneg : 0 ≤ C := hC_pos.le
      calc ‖(χ.LFunction w)⁻¹‖ ≤ M := hwM
        _ ≤ C := hM_le_C
        _ ≤ C * (1 + |w.im|) ^ ν := le_mul_of_one_le_right hC_nonneg hpow

end DirichletCharacter

end
