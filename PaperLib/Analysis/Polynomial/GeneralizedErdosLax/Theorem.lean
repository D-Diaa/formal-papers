module

public import PaperLib.Analysis.Polynomial.GeneralizedErdosLax.Basic

import PaperLib.Analysis.Polynomial.GeneralizedErdosLax.Zhukovsky
import PaperLib.Analysis.Polynomial.GeneralizedErdosLax.UpperHalfPlane
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Generalized Erdős–Lax, Schaeffer–Szegő, and Ankeny–Rivlin Theorems

This module completes the proof of Theorem 4.1 of Bergman and Rubin (2024): for any generalized
polynomial with all zeros on the unit circle and real exponents $s_k \ge 1$, the supremum of its
derivative modulus on the unit circle equals $(\sum_k s_k / 2)$ times the supremum of its modulus.
It also proves the trigonometric Schaeffer–Szegő inequality, the Ankeny–Rivlin disk bound, the
lower bound $M \ge 2$ on the unit-circle supremum, exact singleton equality witnesses, and a sharp
counterexample when an exponent satisfies $s_k < 1$.

## Main declarations

- `Complex.two_le_sSup_genCircleMod_sphere`: for $n > 0$ and $s_k \ge 1$, the unit-circle
  supremum $M$ satisfies $M \ge 2$.
- `Complex.norm_genCirclePoly_le_ankeny_rivlin`: the Ankeny–Rivlin disk bound
  $|f(z)| \le \frac{1 + |z|^S}{2} M$ for $|z| \le 1$.
- `Complex.sq_deriv_genTrigMod_add_le`: the trigonometric Schaeffer–Szegő inequality
  $(F'(x))^2 + (S/2)^2 F(x)^2 \le (S/2)^2 M^2$.
- `Complex.genCircleDerivMod_le_of_mem_sphere`: pointwise generalized Erdős–Lax upper bound on
  the unit circle.
- `Complex.sSup_genCircleDerivMod_sphere_eq`: the generalized Erdős–Lax equality.
- `Complex.norm_deriv_genCirclePoly_le_of_mem_ball`: disk derivative bound for
  `Complex.genCirclePoly`.
- `Complex.sSup_genCircleMod_sphere_singleton`,
  `Complex.sSup_genCircleDerivMod_sphere_singleton`,
  `Complex.counterexample_genCircleDerivMod_gt`,
  `Complex.exists_counterexample_genCircleDerivMod_gt`: sharpness and counterexample witnesses.
-/

@[expose] public section

noncomputable section

open scoped Real Topology
open Filter Set Metric

namespace Complex

/-! ### Auxiliary Maximum-Modulus and Bootstrap Lemmas -/

section Bootstrap

private lemma genCircleMod_le_sSup_of_norm_le_one {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 0 < s k)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    genCircleMod θ s z ≤ sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ (hs k).le
  have hdiff : DiffContOnCl ℂ (genCirclePoly θ s) (ball (0 : ℂ) 1) := by
    refine ⟨differentiableOn_genCirclePoly θ s, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact continuousOn_genCirclePoly hs
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) 1),
      ‖genCirclePoly θ s w‖ ≤ sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    rw [norm_genCirclePoly]
    exact le_csSup (bddAbove_genCircleMod_sphere hs0) ⟨w, hw, rfl⟩
  have hz_cl : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact hz
  rw [← norm_genCirclePoly]
  exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront hz_cl

private lemma exists_top_height_lt {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    {M K B : ℝ} (hM : 0 < M) (hK : 0 < K) (hB : 2 / (K * M) < Real.exp B) (Y₀ : ℝ) :
    ∃ Y : ℝ, Y₀ < Y ∧ 0 < Y ∧
      ∀ β : ℝ, ∀ w : ℂ, w.im = Y →
        zhukovskyGreen (exp (genCircleLog θ s M w - I * β) / (K : ℂ)) -
          (∑ k, s k) * w.im / 2 < B := by
  set S : ℝ := ∑ k, s k
  have hS_pos : 0 < S := by
    calc (0 : ℝ) < 1 := zero_lt_one
      _ ≤ s ⟨0, hn⟩ := hs ⟨0, hn⟩
      _ ≤ S := Finset.single_le_sum (fun k _ ↦ by linarith [hs k]) (Finset.mem_univ _)
  set ε : ℝ := (Real.exp B - 2 / (K * M)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hcont0 : ContinuousAt (genCircleMod θ s) 0 :=
    (continuous_genCircleMod (fun k ↦ by linarith [hs k])).continuousAt
  have hval0 : genCircleMod θ s 0 = 1 := by
    rw [← norm_genCirclePoly, genCirclePoly_zero, norm_one]
  have hη : 0 < ε * (K * M) / 4 := by positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont0 (ε * (K * M) / 4) hη
  have hlim1 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim2 : Tendsto (fun y : ℝ ↦ Real.exp (-(S * y / 2))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have := Tendsto.const_mul_atTop_of_neg (show -(S / 2) < 0 by linarith) tendsto_id
    simpa [show ∀ y : ℝ, -(S / 2) * y = -(S * y / 2) by intro y; ring] using this
  have hev1 : ∀ᶠ y in atTop, Real.exp (-y) < δ := hlim1.eventually (gt_mem_nhds hδ)
  have hev2 : ∀ᶠ y in atTop, Real.exp (-(S * y / 2)) < ε / 4 :=
    hlim2.eventually (gt_mem_nhds (by positivity))
  have hev3 : ∀ᶠ y in atTop, max Y₀ 0 < y := eventually_gt_atTop (max Y₀ 0)
  obtain ⟨Y, hY1, hY2, hY3⟩ := (hev1.and (hev2.and hev3)).exists
  refine ⟨Y, lt_of_le_of_lt (le_max_left _ _) hY3, lt_of_le_of_lt (le_max_right _ _) hY3, ?_⟩
  intro β w hwY
  have hw_pos : 0 < w.im := by rw [hwY]; exact lt_of_le_of_lt (le_max_right _ _) hY3
  have htop := zhukovskyGreen_exp_genCircleLog_top_bound θ s hM hK β hw_pos
  have hnorm_e : ‖exp (I * w)‖ = Real.exp (-Y) := by
    rw [norm_exp, mul_re, I_re, I_im, hwY]; simp
  have hmod_close : genCircleMod θ s (exp (I * w)) < 1 + ε * (K * M) / 4 := by
    have hdist : dist (exp (I * w)) 0 < δ := by
      rw [dist_zero_right, hnorm_e]; exact hY1
    have hspec := hδ_spec hdist
    rw [hval0, Real.dist_eq] at hspec
    linarith [(abs_lt.mp hspec).2]
  have hsum_lt : 2 / (K * M) * genCircleMod θ s (exp (I * w)) +
      2 * Real.exp (-(S * w.im / 2)) < Real.exp B := by
    rw [hwY]
    have hterm1 : 2 / (K * M) * genCircleMod θ s (exp (I * w)) < 2 / (K * M) + ε / 2 := by
      have hposKM : 0 < 2 / (K * M) := by positivity
      have hmul := mul_lt_mul_of_pos_left hmod_close hposKM
      have hsimp : 2 / (K * M) * (1 + ε * (K * M) / 4) = 2 / (K * M) + ε / 2 := by
        field_simp [hK.ne', hM.ne']; ring
      linarith
    have hterm2 : 2 * Real.exp (-(S * Y / 2)) < ε / 2 := by linarith
    dsimp only [ε] at hterm1 hterm2 ⊢
    linarith
  have hsum_pos : 0 < 2 / (K * M) * genCircleMod θ s (exp (I * w)) +
      2 * Real.exp (-(S * w.im / 2)) :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (by positivity) (genCircleMod_nonneg _ _ _)) (by positivity)
  have hlog_lt : Real.log (2 / (K * M) * genCircleMod θ s (exp (I * w)) +
      2 * Real.exp (-(S * w.im / 2))) < B := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log hsum_pos hsum_lt
  linarith

private lemma exp_I_mul_eq_one_iff {t : ℝ} :
    exp ((t : ℂ) * I) = 1 ↔ ∃ m : ℤ, t = m * (2 * π) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmul : (t : ℂ) * I = (((m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
      push_cast; linear_combination hm
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero hmul)
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

private lemma distinct_k_eq_one {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    (hx₁ : ∃ x₁ : ℝ, ∀ᶠ y in atTop,
      1 + Real.exp (-(∑ k, s k) * y) < genCircleMod θ s (exp (I * (x₁ + I * y)))) :
    let S : ℝ := ∑ k, s k
    let M : ℝ := sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)
    2 < M ∧
      ∀ w : ℂ, 0 < w.im →
        Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) ≤
          M * Real.cosh (S * w.im / 2) := by
  intro S M
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ by linarith [hs k]
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by linarith [hs k]
  have hS_pos : 0 < S := by
    calc (0 : ℝ) < 1 := zero_lt_one
      _ ≤ s ⟨0, hn⟩ := hs ⟨0, hn⟩
      _ ≤ S := Finset.single_le_sum (fun k _ ↦ by linarith [hs k]) (Finset.mem_univ _)
  have hM : 0 < M := sSup_genCircleMod_sphere_pos hs0
  have hM_ge : ∀ z ∈ sphere (0 : ℂ) 1, genCircleMod θ s z ≤ M := fun z hz ↦
    le_csSup (bddAbove_genCircleMod_sphere hs0) ⟨z, hz, rfl⟩
  let R : ℂ → ℝ := fun w ↦
    Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) / (M * Real.cosh (S * w.im / 2))
  let K : ℝ := sSup (R '' {w : ℂ | 0 < w.im})
  have hR_le2 : ∀ w : ℂ, 0 ≤ w.im → R w ≤ 2 := by
    intro w hw
    dsimp only [R]
    have hnorm_le : ‖exp (I * w)‖ ≤ 1 := by
      rw [norm_exp, mul_re, I_re, I_im]; simp [Real.exp_le_one_iff]; linarith
    have hmod_le : genCircleMod θ s (exp (I * w)) ≤ M :=
      genCircleMod_le_sSup_of_norm_le_one θ s hs_pos hnorm_le
    have hcosh_pos : 0 < Real.cosh (S * w.im / 2) := Real.cosh_pos _
    have hexp_le : Real.exp (S * w.im / 2) ≤ 2 * Real.cosh (S * w.im / 2) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(S * w.im / 2))]
    rw [div_le_iff₀ (mul_pos hM hcosh_pos)]
    calc Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w))
        ≤ (2 * Real.cosh (S * w.im / 2)) * M :=
          mul_le_mul hexp_le hmod_le (genCircleMod_nonneg _ _ _) (by positivity)
      _ = 2 * (M * Real.cosh (S * w.im / 2)) := by ring
  have hR_bdd : BddAbove (R '' {w : ℂ | 0 < w.im}) :=
    ⟨2, by rintro _ ⟨w, hw, rfl⟩; exact hR_le2 w hw.le⟩
  have hR_cont : Continuous R := by
    have h1 : Continuous (genCircleMod θ s) := continuous_genCircleMod hs0
    have hden : ∀ w : ℂ, M * Real.cosh (S * w.im / 2) ≠ 0 := fun w ↦
      (mul_pos hM (Real.cosh_pos _)).ne'
    dsimp only [R]
    fun_prop (disch := assumption)
  have hK_ge1 : 1 ≤ K := by
    obtain ⟨z₀, hz₀, hmax₀⟩ := exists_max_genCircleMod_sphere hs0
    have hz₀_norm : ‖z₀‖ = 1 := by simpa [mem_sphere_iff_norm] using hz₀
    have hz₀_eq : exp (I * (arg z₀ : ℂ)) = z₀ := by
      have := norm_mul_exp_arg_mul_I z₀
      rw [hz₀_norm, ofReal_one, one_mul, mul_comm] at this; exact this
    have hR0 : R (arg z₀ : ℂ) = 1 := by
      dsimp only [R]
      rw [ofReal_im, mul_zero, zero_div, Real.exp_zero, Real.cosh_zero, one_mul, mul_one,
        hz₀_eq, hmax₀, div_self hM.ne']
    have hlim : Tendsto (fun y : ℝ ↦ R ((arg z₀ : ℂ) + I * y)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hR0]
      have hc : Continuous (fun y : ℝ ↦ R ((arg z₀ : ℂ) + I * y)) :=
        hR_cont.comp (continuous_const.add (continuous_const.mul continuous_ofReal))
      simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hle : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), R ((arg z₀ : ℂ) + I * y) ≤ K := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact le_csSup hR_bdd ⟨(arg z₀ : ℂ) + I * y, by simpa using hy, rfl⟩
    exact le_of_tendsto hlim hle
  have h2divM_lt_K : 2 / M < K := by
    rcases hx₁ with ⟨x₁, hx₁⟩
    obtain ⟨y, hy_pos, hy_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hx₁).exists
    have hmem : (x₁ : ℂ) + I * y ∈ {w : ℂ | 0 < w.im} := by simpa using hy_pos
    have hcosh_eq : Real.exp (S * y / 2) * (1 + Real.exp (-S * y)) = 2 * Real.cosh (S * y / 2) := by
      rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
      have : S * y / 2 + -S * y = -(S * y / 2) := by ring
      rw [this]; ring
    have hR_gt : 2 / M < R ((x₁ : ℂ) + I * y) := by
      dsimp only [R]
      have him : ((x₁ : ℂ) + I * y).im = y := by simp
      rw [him, div_lt_div_iff₀ hM (mul_pos hM (Real.cosh_pos _))]
      have hmul := mul_lt_mul_of_pos_left hy_gt (Real.exp_pos (S * y / 2))
      rw [hcosh_eq] at hmul
      nlinarith
    exact lt_of_lt_of_le hR_gt (le_csSup hR_bdd ⟨_, hmem, rfl⟩)
  have hK_le1 : K ≤ 1 := by
    by_contra hK_gt1
    push Not at hK_gt1
    have hK_pos : 0 < K := by linarith
    -- Uniform bound at large height: R w ≤ (2/M + K)/2 < K for w.im ≥ Y₁
    set c_top : ℝ := (2 / M + K) / 2
    have hc_lt : c_top < K := by dsimp only [c_top]; linarith
    have hη : 0 < (K * M / 2 - 1) / 2 := by
      have : 2 < K * M := (div_lt_iff₀ hM).mp h2divM_lt_K
      linarith
    have hcont0 : ContinuousAt (genCircleMod θ s) 0 := (continuous_genCircleMod hs0).continuousAt
    have hval0 : genCircleMod θ s 0 = 1 := by
      rw [← norm_genCirclePoly, genCirclePoly_zero, norm_one]
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont0 ((K * M / 2 - 1) / 2) hη
    obtain ⟨Y₁, hY₁_pos, hY₁_exp⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hδ))).exists
    have hR_top : ∀ w : ℂ, Y₁ ≤ w.im → R w ≤ c_top := by
      intro w hw
      have hnorm : ‖exp (I * w)‖ < δ := by
        rw [norm_exp, mul_re, I_re, I_im]; simp only [zero_mul, one_mul, zero_sub]
        exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hY₁_exp
      have hmod_lt : genCircleMod θ s (exp (I * w)) ≤ 1 + (K * M / 2 - 1) / 2 := by
        have hspec := hδ_spec (show dist (exp (I * w)) 0 < δ by simpa [dist_zero_right] using hnorm)
        rw [hval0, Real.dist_eq] at hspec
        linarith [(abs_lt.mp hspec).2]
      have hexp_le : Real.exp (S * w.im / 2) ≤ 2 * Real.cosh (S * w.im / 2) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(S * w.im / 2))]
      dsimp only [R, c_top]
      rw [div_le_iff₀ (mul_pos hM (Real.cosh_pos _))]
      have h1 : Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) ≤
          (2 * Real.cosh (S * w.im / 2)) * (1 + (K * M / 2 - 1) / 2) :=
        mul_le_mul hexp_le hmod_lt (genCircleMod_nonneg _ _ _) (by positivity)
      have h2 : (2 * Real.cosh (S * w.im / 2)) * (1 + (K * M / 2 - 1) / 2) =
          (2 / M + K) / 2 * (M * Real.cosh (S * w.im / 2)) := by
        field_simp [hM.ne']; ring
      linarith
    -- Maximize R on compact rectangle [0, 2π] × [0, Y₁]
    let Rect : Set ℂ := Icc (0 : ℝ) (2 * π) ×ℂ Icc (0 : ℝ) Y₁
    have hRect_comp : IsCompact Rect := isCompact_Icc.reProdIm isCompact_Icc
    have hRect_ne : Rect.Nonempty := ⟨0, ⟨by simp [Real.pi_pos.le], by simp [hY₁_pos.le]⟩⟩
    obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hRect_comp.exists_isMaxOn hRect_ne hR_cont.continuousOn
    have hK_le_R0 : K ≤ R w₀ := by
      have hle_max : K ≤ max (R w₀) c_top := by
        refine csSup_le ⟨R I, ⟨I, by simp, rfl⟩⟩ ?_
        rintro _ ⟨w, hw_pos, rfl⟩
        by_cases hw_hi : Y₁ ≤ w.im
        · exact le_trans (hR_top w hw_hi) (le_max_right _ _)
        · push Not at hw_hi
          set m : ℤ := ⌊w.re / (2 * π)⌋
          let w' : ℂ := w - (m : ℂ) * (2 * (π : ℂ))
          have h2pi : (0 : ℝ) < 2 * π := by positivity
          have hw'_re0 : 0 ≤ w'.re := by
            have := Int.floor_le (w.re / (2 * π))
            have h1 : (m : ℝ) * (2 * π) ≤ w.re := (le_div_iff₀ h2pi).mp this
            dsimp only [w']; simp; linarith
          have hw'_re1 : w'.re ≤ 2 * π := by
            have := Int.lt_floor_add_one (w.re / (2 * π))
            have h1 : w.re < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp this
            dsimp only [w']; simp; linarith
          have hw'_im : w'.im = w.im := by dsimp only [w']; simp
          have hw'_mem : w' ∈ Rect :=
            ⟨⟨hw'_re0, hw'_re1⟩, ⟨by rw [hw'_im]; exact hw_pos.le, by rw [hw'_im]; exact hw_hi.le⟩⟩
          have hR_eq : R w' = R w := by
            have hexp_eq : exp (I * w') = exp (I * w) := by
              have : I * w' = I * w + ((-m : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
                dsimp only [w']; push_cast; ring
              rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
            dsimp only [R]; rw [hw'_im, hexp_eq]
          rw [← hR_eq]
          exact le_trans (hw₀_max hw'_mem) (le_max_left _ _)
      rcases le_max_iff.mp hle_max with h1 | h2
      · exact h1
      · linarith
    have hw₀_im_pos : 0 < w₀.im := by
      refine lt_of_le_of_ne hw₀_mem.2.1 fun h0 ↦ ?_
      have hR0_le1 : R w₀ ≤ 1 := by
        dsimp only [R]
        rw [← h0, mul_zero, zero_div, Real.exp_zero, Real.cosh_zero, one_mul, mul_one,
          div_le_one hM]
        refine hM_ge (exp (I * w₀)) ?_
        simp only [mem_sphere_iff_norm, sub_zero, norm_exp, mul_re, I_re, I_im, ← h0]
        simp
      linarith
    have hR0_eq_K : R w₀ = K :=
      le_antisymm (le_csSup hR_bdd ⟨w₀, hw₀_im_pos, rfl⟩) hK_le_R0
    -- Choose β so w₀ lies inside the open phase strip Ω
    have hβ_exists : ∃ β : ℝ,
        ((∃ x_b : ℝ, β = genCircleStep θ s x_b) ∨ (∀ x : ℝ, π ≤ |genCircleStep θ s x - β|)) ∧
        β - π < (genCircleLog θ s M w₀).im ∧ (genCircleLog θ s M w₀).im < β + π := by
      by_cases hnear : ∃ x_b : ℝ, |genCircleStep θ s x_b - (genCircleLog θ s M w₀).im| < π
      · rcases hnear with ⟨x_b, hx_b⟩
        have habs := abs_lt.mp hx_b
        exact ⟨genCircleStep θ s x_b, Or.inl ⟨x_b, rfl⟩, by linarith, by linarith⟩
      · push Not at hnear
        exact ⟨(genCircleLog θ s M w₀).im, Or.inr hnear,
          by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rcases hβ_exists with ⟨β, hβ, hw₀_lo, hw₀_hi⟩
    have h2divKM_lt1 : 2 / (K * M) < Real.exp 0 := by
      rw [Real.exp_zero, div_lt_one (mul_pos hK_pos hM)]
      exact (div_lt_iff₀ hM).mp h2divM_lt_K
    obtain ⟨Y, hY_gt, _, hY_top⟩ := exists_top_height_lt hn θ s hs hM hK_pos h2divKM_lt1 w₀.im
    have hK_bound : ∀ w : ℂ, 0 < w.im →
        Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) / M ≤
          K * Real.cosh (S * w.im / 2) := by
      intro w hw
      have hRw : R w ≤ K := le_csSup hR_bdd ⟨w, hw, rfl⟩
      dsimp only [R] at hRw
      have hcosh : 0 < Real.cosh (S * w.im / 2) := Real.cosh_pos _
      rw [div_le_iff₀ (mul_pos hM hcosh)] at hRw
      rw [div_le_iff₀ hM]; linarith
    let h : ℂ → ℝ := fun u ↦
      zhukovskyGreen (exp (genCircleLog θ s M u - I * β) / (K : ℂ)) - S * u.im / 2
    have hh_le0 : ∀ u : ℂ, 0 < u.im → u.im < Y →
        β - π < (genCircleLog θ s M u).im → (genCircleLog θ s M u).im < β + π → h u ≤ 0 :=
      fun u hu0 huY hlo hhi ↦
        strip_max_le hn θ s hs hM hM_ge hK_ge1 hK_bound le_rfl hβ (hY_top β) h2divKM_lt1
          hu0 huY hlo hhi
    -- At w₀, ‖Z w₀‖ = cosh (S * w₀.im / 2), so h w₀ ≥ 0, hence h w₀ = 0 and IsLocalMax h w₀
    have hnormZ₀ : ‖exp (genCircleLog θ s M w₀ - I * β) / (K : ℂ)‖ =
        Real.cosh (S * w₀.im / 2) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK_pos, exp_sub, norm_div]
      have hIβ : ‖exp (I * β)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I β
      rw [hIβ, div_one, norm_exp_genCircleLog θ s hM
        (fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hw₀_im_pos)]
      have hEq : Real.exp (S * w₀.im / 2) * genCircleMod θ s (exp (I * w₀)) =
          K * (M * Real.cosh (S * w₀.im / 2)) := by
        have := hR0_eq_K; dsimp only [R] at this
        exact (div_eq_iff (mul_pos hM (Real.cosh_pos _)).ne').mp this
      rw [show (∑ k, s k) = S from rfl, hEq]
      field_simp [hK_pos.ne', hM.ne']
    have hh0_ge0 : 0 ≤ h w₀ := by
      have hge := arcosh_norm_le_zhukovskyGreen
        (show 1 ≤ ‖exp (genCircleLog θ s M w₀ - I * β) / (K : ℂ)‖ by
          rw [hnormZ₀]; exact Real.one_le_cosh _)
      rw [hnormZ₀, Real.arcosh_cosh (by positivity)] at hge
      dsimp only [h]; linarith
    have hh0_eq0 : h w₀ = 0 := le_antisymm (hh_le0 w₀ hw₀_im_pos hY_gt hw₀_lo hw₀_hi) hh0_ge0
    have hloc : IsLocalMax h w₀ := by
      have hW_cont : ContinuousAt (genCircleLog θ s M) w₀ :=
        (differentiableAt_genCircleLog_of_re_pos θ s M
          fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hw₀_im_pos).continuousAt
      have h1 := continuous_im.continuousAt.eventually (isOpen_Ioi.mem_nhds hw₀_im_pos)
      have h2 := continuous_im.continuousAt.eventually (isOpen_Iio.mem_nhds hY_gt)
      have h3 := (continuous_im.continuousAt.comp hW_cont).eventually (isOpen_Ioi.mem_nhds hw₀_lo)
      have h4 := (continuous_im.continuousAt.comp hW_cont).eventually (isOpen_Iio.mem_nhds hw₀_hi)
      filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
      rw [hh0_eq0]; exact hh_le0 u hu1 hu2 hu3 hu4
    have hrigid := interior_max_exp_eq_two_div hn θ s hs hM hK_pos β hw₀_im_pos hloc hh0_ge0
    rw [show (exp (genCircleLog θ s M w₀ - I * β) / (K : ℂ)).zhukovskyGreen -
      (∑ k, s k) * w₀.im / 2 = h w₀ from rfl, hh0_eq0] at hrigid
    linarith
  have hK_eq1 : K = 1 := le_antisymm hK_le1 hK_ge1
  refine ⟨by rw [hK_eq1] at h2divM_lt_K; exact (div_lt_one hM).mp h2divM_lt_K, fun w hw ↦ ?_⟩
  have hRw : R w ≤ 1 := by rw [← hK_eq1]; exact le_csSup hR_bdd ⟨w, hw, rfl⟩
  dsimp only [R] at hRw
  have := (div_le_one (mul_pos hM (Real.cosh_pos _))).mp hRw
  exact this

private lemma distinct_schaeffer_szego_of_k_one {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ)
    (hs : ∀ k, 1 ≤ s k)
    (hM_gt2 : 2 < sSup (genCircleMod θ s '' sphere (0 : ℂ) 1))
    (hupper : ∀ w : ℂ, 0 < w.im →
      Real.exp ((∑ k, s k) * w.im / 2) * genCircleMod θ s (exp (I * w)) ≤
        sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) * Real.cosh ((∑ k, s k) * w.im / 2))
    {x : ℝ} (hx : ∀ k : Fin n, exp (I * x) ≠ exp (I * θ k)) :
    (deriv (genTrigMod θ s) x) ^ 2 + ((∑ k, s k) / 2) ^ 2 * (genTrigMod θ s x) ^ 2 ≤
      ((∑ k, s k) / 2) ^ 2 * (sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)) ^ 2 := by
  set S : ℝ := ∑ k, s k
  set M : ℝ := sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ by linarith [hs k]
  have hM : 0 < M := by linarith
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hs0 k
  have hM_ge : ∀ z ∈ sphere (0 : ℂ) 1, genCircleMod θ s z ≤ M := fun z hz ↦
    le_csSup (bddAbove_genCircleMod_sphere hs0) ⟨z, hz, rfl⟩
  have hFx_le : genTrigMod θ s x ≤ M := by
    rw [← genCircleMod_exp_eq_genTrigMod]
    exact hM_ge (exp (I * x)) (by simp [mem_sphere_iff_norm])
  rcases eq_or_lt_of_le hFx_le with hFx_eq | hFx_lt
  · have hloc : IsLocalMax (genTrigMod θ s) x := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [hFx_eq, ← genCircleMod_exp_eq_genTrigMod]
      exact hM_ge (exp (I * t)) (by simp [mem_sphere_iff_norm])
    rw [hloc.deriv_eq_zero, zero_pow two_ne_zero, zero_add, hFx_eq]
  · have hFx_pos : 0 < genTrigMod θ s x := by
      rw [← genCircleMod_exp_eq_genTrigMod, genCircleMod_def]
      refine Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos ?_ _
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hx k))
    set β : ℝ := genCircleStep θ s x
    let Z : ℂ → ℂ := fun w ↦ exp (genCircleLog θ s M w - I * β)
    have hre_x : ∀ k : Fin n, 0 < (1 - exp (I * ((x : ℂ) - θ k))).re := fun k ↦
      one_sub_exp_I_sub_re_pos_of_real (θ k) x (hx k)
    have hW_diff : DifferentiableAt ℂ (genCircleLog θ s M) (x : ℂ) :=
      differentiableAt_genCircleLog_of_re_pos θ s M hre_x
    have hZ_diff : DifferentiableAt ℂ Z (x : ℂ) :=
      (hW_diff.sub (differentiableAt_const _)).cexp
    have hK_bound : ∀ w : ℂ, 0 < w.im →
        Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) / M ≤
          1 * Real.cosh (S * w.im / 2) := fun w hw ↦ by
      rw [one_mul, div_le_iff₀ hM]; linarith [hupper w hw]
    -- For sufficiently small y > 0, zhukovskyGreen (Z (x + I * y)) ≤ S * y / 2
    have hle_ev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), zhukovskyGreen (Z ((x : ℂ) + I * y)) ≤ S * y / 2 := by
      have hα_x : (genCircleLog θ s M (x : ℂ)).im = β := genCircleLog_real_im θ s M hx
      have hcont_im : ContinuousAt (fun y : ℝ ↦ (genCircleLog θ s M ((x : ℂ) + I * y)).im)
          (0 : ℝ) := by
        have h1 : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + I * (y : ℂ)) (0 : ℝ) := by fun_prop
        have h2 : ContinuousAt (genCircleLog θ s M) (x : ℂ) := hW_diff.continuousAt
        exact continuous_im.continuousAt.comp (h2.comp_of_eq h1 (by simp))
      have hlo_ev : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), β - π < (genCircleLog θ s M ((x : ℂ) + I * y)).im := by
        refine hcont_im.eventually (isOpen_Ioi.mem_nhds ?_)
        simpa [hα_x] using Real.pi_pos
      have hhi_ev : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), (genCircleLog θ s M ((x : ℂ) + I * y)).im < β + π := by
        refine hcont_im.eventually (isOpen_Iio.mem_nhds ?_)
        simpa [hα_x] using Real.pi_pos
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlo_ev,
        nhdsWithin_le_nhds hhi_ev] with y (hy : 0 < y) hlo hhi
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h2div_lt : 2 / (1 * M) < Real.exp ε := by
        have h1 : 2 / (1 * M) < 1 := by rw [one_mul, div_lt_one hM]; exact hM_gt2
        have h2 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
        linarith
      obtain ⟨Y, hY_gt, _, hY_top⟩ :=
        exists_top_height_lt hn θ s hs hM zero_lt_one h2div_lt y
      have hstrip := strip_max_le hn θ s hs hM hM_ge le_rfl hK_bound hε.le
        (Or.inl ⟨x, rfl⟩) (hY_top β) h2div_lt (w := (x : ℂ) + I * y)
        (by simpa using hy) (by simpa using hY_gt) hlo hhi
      have hdiv1 : exp (genCircleLog θ s M ((x : ℂ) + I * y) - I * β) / ((1 : ℝ) : ℂ) =
          Z ((x : ℂ) + I * y) := by simp [Z]
      rw [hdiv1] at hstrip
      have him_y : ((x : ℂ) + I * y).im = y := by simp
      rw [him_y] at hstrip
      linarith
    -- On ℝ near x, Z (t : ℂ) = ((genTrigMod θ s t / M : ℝ) : ℂ)
    have hZ_real_ev : ∀ᶠ t : ℝ in 𝓝 x, Z (t : ℂ) = ((genTrigMod θ s t / M : ℝ) : ℂ) := by
      have hnot_int : ∀ k : Fin n, ∀ m : ℤ, (x - θ k) / (2 * π) ≠ m := by
        intro k m hm
        apply hx k
        have hdiff : x - θ k = (m : ℝ) * (2 * π) :=
          (div_eq_iff (show (2 * π : ℝ) ≠ 0 by positivity)).mp hm
        have hsplit : I * (x : ℂ) = I * θ k + (m : ℂ) * (2 * (π : ℂ) * I) := by
          have : (x : ℂ) - θ k = (m : ℂ) * (2 * (π : ℂ)) := by exact_mod_cast hdiff
          linear_combination I * this
        rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      have hfl_const : ∀ k : Fin n,
          ∀ᶠ t : ℝ in 𝓝 x, ⌊(t - θ k) / (2 * π)⌋ = ⌊(x - θ k) / (2 * π)⌋ ∧
            exp (I * t) ≠ exp (I * θ k) := by
        intro k
        set q := (x - θ k) / (2 * π)
        have hq_gt : (⌊q⌋ : ℝ) < q :=
          lt_of_le_of_ne (Int.floor_le q) (fun h ↦ hnot_int k ⌊q⌋ h.symm)
        have hq_lt : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
        have hcont_q : Continuous (fun t : ℝ ↦ (t - θ k) / (2 * π)) := by fun_prop
        have h1 := hcont_q.continuousAt.eventually (isOpen_Ioi.mem_nhds hq_gt)
        have h2 := hcont_q.continuousAt.eventually (isOpen_Iio.mem_nhds hq_lt)
        filter_upwards [h1, h2] with t ht1 ht2
        refine ⟨Int.floor_eq_iff.mpr ⟨ht1.le, ht2⟩, ?_⟩
        intro heq
        have h1eq : exp (((t - θ k : ℝ) : ℂ) * I) = 1 := by
          have : ((t - θ k : ℝ) : ℂ) * I = I * t - I * θ k := by push_cast; ring
          rw [this, exp_sub, heq, div_self (exp_ne_zero _)]
        rw [exp_I_mul_eq_one_iff] at h1eq
        rcases h1eq with ⟨m, hm⟩
        have hq_m : (t - θ k) / (2 * π) = (m : ℝ) := by
          have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
          rw [div_eq_iff h2pi]; linarith
        have hm1 : (⌊q⌋ : ℝ) < (m : ℝ) := hq_m ▸ ht1
        have hm2 : (m : ℝ) < (⌊q⌋ : ℝ) + 1 := hq_m ▸ ht2
        have hm1' : ⌊q⌋ < m := by exact_mod_cast hm1
        have hm2' : m < ⌊q⌋ + 1 := by exact_mod_cast hm2
        omega
      have hall : ∀ᶠ t : ℝ in 𝓝 x, ∀ k : Fin n,
          ⌊(t - θ k) / (2 * π)⌋ = ⌊(x - θ k) / (2 * π)⌋ ∧ exp (I * t) ≠ exp (I * θ k) :=
        eventually_all.mpr hfl_const
      filter_upwards [hall] with t ht
      have hre_t : ∀ k : Fin n, 0 < (1 - exp (I * ((t : ℂ) - θ k))).re := fun k ↦
        one_sub_exp_I_sub_re_pos_of_real (θ k) t (ht k).2
      have him_t : (genCircleLog θ s M (t : ℂ) - I * β).im = 0 := by
        simp only [sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
        rw [genCircleLog_real_im θ s M (fun k ↦ (ht k).2)]
        have hstep_eq : genCircleStep θ s t = β := by
          dsimp only [β]; rw [genCircleStep_def, genCircleStep_def]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [(ht k).1]
        linarith
      have hre_exp : Real.exp (genCircleLog θ s M (t : ℂ) - I * β).re = genTrigMod θ s t / M := by
        have h1 := norm_exp_genCircleLog θ s hM hre_t
        rw [norm_exp, ofReal_im, mul_zero, zero_div, Real.exp_zero, one_mul,
          genCircleMod_exp_eq_genTrigMod] at h1
        have hre_eq : (genCircleLog θ s M (t : ℂ) - I * β).re = (genCircleLog θ s M (t : ℂ)).re :=
          by simp
        rw [hre_eq, h1]
      dsimp only [Z]
      apply Complex.ext
      · rw [exp_re, him_t, Real.cos_zero, mul_one, hre_exp, ofReal_re]
      · rw [exp_im, him_t, Real.sin_zero, mul_zero, ofReal_im]
    -- Compute HasDerivAt for Z along real and vertical directions at x
    have hZ_real_deriv : HasDerivAt (fun t : ℝ ↦ Z (t : ℂ)) (deriv Z (x : ℂ)) x := by
      have h1 : HasDerivAt Z (deriv Z (x : ℂ)) (x : ℂ) := hZ_diff.hasDerivAt
      simpa using h1.comp_ofReal
    have hF_deriv : HasDerivAt (fun t : ℝ ↦ ((genTrigMod θ s t / M : ℝ) : ℂ))
        (deriv Z (x : ℂ)) x :=
      hZ_real_deriv.congr_of_eventuallyEq (hZ_real_ev.mono fun _ h ↦ h.symm)
    have hF_real_deriv : HasDerivAt (fun t : ℝ ↦ genTrigMod θ s t / M) (deriv Z (x : ℂ)).re x := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hF_deriv
      change HasDerivAt (fun t : ℝ ↦ ((genTrigMod θ s t / M : ℝ) : ℂ).re)
        (deriv Z (x : ℂ)).re x at h1
      simpa using h1
    have hderiv_re_eq : (deriv Z (x : ℂ)).re = deriv (genTrigMod θ s) x / M := by
      have h1 : HasDerivAt (genTrigMod θ s) ((deriv Z (x : ℂ)).re * M) x := by
        have hmul := hF_real_deriv.mul_const M
        simpa [div_mul_cancel₀ _ hM.ne'] using hmul
      rw [h1.deriv, mul_div_cancel_right₀ _ hM.ne']
    have hZx : Z (x : ℂ) = ((genTrigMod θ s x / M : ℝ) : ℂ) :=
      Filter.Eventually.self_of_nhds
        (p := fun t : ℝ ↦ Z (t : ℂ) = ((genTrigMod θ s t / M : ℝ) : ℂ)) hZ_real_ev
    have hre_tendsto : Tendsto (fun y : ℝ ↦ (Z ((x : ℂ) + I * y)).re) (𝓝[>] (0 : ℝ))
        (𝓝 (genTrigMod θ s x / M)) := by
      have hc : ContinuousAt (fun y : ℝ ↦ (Z ((x : ℂ) + I * y)).re) (0 : ℝ) := by
        have h1 : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + I * (y : ℂ)) (0 : ℝ) := by fun_prop
        have h2 : ContinuousAt Z (x : ℂ) := hZ_diff.continuousAt
        exact continuous_re.continuousAt.comp (h2.comp_of_eq h1 (by simp))
      have hval : (Z ((x : ℂ) + I * ((0 : ℝ) : ℂ))).re = genTrigMod θ s x / M := by simp [hZx]
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have him_tendsto : Tendsto (fun y : ℝ ↦ (Z ((x : ℂ) + I * y)).im / y) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv (genTrigMod θ s) x / M)) := by
      have hline : HasDerivAt (fun y : ℝ ↦ (x : ℂ) + I * (y : ℂ)) I (0 : ℝ) := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 (0 : ℝ) := ofRealCLM.hasDerivAt
        have h2 := (hasDerivAt_const (0 : ℝ) (x : ℂ)).add (h1.const_mul I)
        convert h2 using 1
        ring
      have hZ_vert : HasDerivAt (fun y : ℝ ↦ Z ((x : ℂ) + I * y))
          (I * deriv Z (x : ℂ)) (0 : ℝ) := by
        have h1 : HasDerivAt Z (deriv Z (x : ℂ)) ((x : ℂ) + I * ((0 : ℝ) : ℂ)) := by
          simpa using hZ_diff.hasDerivAt
        have h2 := h1.scomp (0 : ℝ) hline
        simpa [Function.comp_def, smul_eq_mul] using h2
      have hZ_im_vert : HasDerivAt (fun y : ℝ ↦ (Z ((x : ℂ) + I * y)).im)
          (deriv (genTrigMod θ s) x / M) (0 : ℝ) := by
        have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hZ_vert
        change HasDerivAt (fun y : ℝ ↦ (Z ((x : ℂ) + I * y)).im) (I * deriv Z (x : ℂ)).im (0 : ℝ)
          at h1
        have hval : (I * deriv Z (x : ℂ)).im = deriv (genTrigMod θ s) x / M := by
          simp [hderiv_re_eq]
        rwa [hval] at h1
      have hslope := hasDerivAt_iff_tendsto_slope.mp hZ_im_vert
      have hlim := hslope.mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
        fun y hy ↦ ne_of_gt hy))
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simp [slope, hZx, div_eq_inv_mul]
    have hbound := zhukovskyGreen_normal_deriv_bound (div_pos hFx_pos hM)
      ((div_lt_one hM).mpr hFx_lt) hS_nn hre_tendsto him_tendsto hle_ev
    have hdenom_pos : 0 < 1 - (genTrigMod θ s x / M) ^ 2 := by
      have hlt : genTrigMod θ s x / M < 1 := (div_lt_one hM).mpr hFx_lt
      have hnn : 0 ≤ genTrigMod θ s x / M := (div_pos hFx_pos hM).le
      nlinarith
    have hmul1 : (deriv (genTrigMod θ s) x / M) ^ 2 ≤
        (S / 2) ^ 2 * (1 - (genTrigMod θ s x / M) ^ 2) := (div_le_iff₀ hdenom_pos).mp hbound
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg M)
    have hlhs : (deriv (genTrigMod θ s) x / M) ^ 2 * M ^ 2 = (deriv (genTrigMod θ s) x) ^ 2 := by
      field_simp [hM.ne']
    have hrhs : (S / 2) ^ 2 * (1 - (genTrigMod θ s x / M) ^ 2) * M ^ 2 =
        (S / 2) ^ 2 * M ^ 2 - (S / 2) ^ 2 * (genTrigMod θ s x) ^ 2 := by
      field_simp [hM.ne']
    linarith

private lemma distinct_main_bounds {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    (hinj : Function.Injective (fun k ↦ exp (I * θ k))) :
    let S : ℝ := ∑ k, s k
    let M : ℝ := sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)
    2 ≤ M ∧
      (∀ w : ℂ, 0 < w.im →
        Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) ≤ M * Real.cosh (S * w.im / 2)) ∧
      (∀ x : ℝ, (∀ k : Fin n, exp (I * x) ≠ exp (I * θ k)) →
        (deriv (genTrigMod θ s) x) ^ 2 + (S / 2) ^ 2 * (genTrigMod θ s x) ^ 2 ≤
          (S / 2) ^ 2 * M ^ 2) := by
  intro S M
  rcases genCircle_vandermonde_dichotomy hn θ s hs hinj with
    ⟨hs1, a, ha_norm, hmod_eq, hderiv_eq⟩ | hx₁
  · have hS_eq : S = (n : ℝ) := by
      dsimp only [S]; simp [hs1]
    have hM_eq2 : M = 2 := by
      apply le_antisymm
      · refine csSup_le ⟨genCircleMod θ s 1, ⟨1, by simp, rfl⟩⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [hmod_eq]
        have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
        calc ‖1 + a * z ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖a * z ^ n‖ := norm_add_le _ _
          _ = 2 := by
              rw [norm_one, norm_mul, norm_pow, ha_norm, hz_norm, one_pow, mul_one]; norm_num
      · let z₀ : ℂ := exp (-I * ((arg a / n : ℝ) : ℂ))
        have hz₀_mem : z₀ ∈ sphere (0 : ℂ) 1 := by
          simp only [mem_sphere_iff_norm, sub_zero, z₀]
          rw [show -I * ((arg a / n : ℝ) : ℂ) = ((-(arg a / n) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I]
        have hz₀_pow : a * z₀ ^ n = 1 := by
          have ha_eq : a = exp ((arg a : ℂ) * I) := by
            have := norm_mul_exp_arg_mul_I a
            rw [ha_norm, ofReal_one, one_mul] at this; exact this.symm
          rw [ha_eq, ← exp_nat_mul, ← exp_add]
          have hzero : (arg a : ℂ) * I + (n : ℂ) * (-I * ((arg a / n : ℝ) : ℂ)) = 0 := by
            have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            push_cast; field_simp [hn_ne]; ring
          rw [hzero, exp_zero]
        have hval : genCircleMod θ s z₀ = 2 := by
          rw [hmod_eq, hz₀_pow]; norm_num
        rw [← hval]
        exact le_csSup (bddAbove_genCircleMod_sphere (fun k ↦ by linarith [hs k]))
          ⟨z₀, hz₀_mem, rfl⟩
    refine ⟨by linarith, fun w hw ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hM_eq2, hS_eq, hmod_eq]
      have hnorm_e : ‖exp (I * w)‖ = Real.exp (-w.im) := by
        rw [norm_exp, mul_re, I_re, I_im]; simp
      have hle : ‖1 + a * (exp (I * w)) ^ n‖ ≤ 1 + Real.exp (-(n * w.im)) := by
        calc ‖1 + a * (exp (I * w)) ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖a * (exp (I * w)) ^ n‖ := norm_add_le _ _
          _ = 1 + Real.exp (-(n * w.im)) := by
              rw [norm_one, norm_mul, ha_norm, one_mul, norm_pow, hnorm_e,
                ← Real.exp_nat_mul]
              congr 2; ring
      have hcosh : Real.exp ((n : ℝ) * w.im / 2) * (1 + Real.exp (-((n : ℝ) * w.im))) =
          2 * Real.cosh ((n : ℝ) * w.im / 2) := by
        rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
        have : (n : ℝ) * w.im / 2 + -((n : ℝ) * w.im) = -((n : ℝ) * w.im / 2) := by ring
        rw [this]; ring
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos ((n : ℝ) * w.im / 2)).le
      linarith
    · rw [sq_deriv_genTrigMod_add_sq_eq_sq_genCircleDerivMod θ s hx,
        hderiv_eq (exp (I * x)) (by simp [mem_sphere_iff_norm]), hS_eq, hM_eq2]
      ring_nf; rfl
  · obtain ⟨hM_gt2, hupper⟩ := distinct_k_eq_one hn θ s hs hx₁
    exact ⟨hM_gt2.le, hupper,
      fun x hx ↦ distinct_schaeffer_szego_of_k_one hn θ s hs hM_gt2 hupper hx⟩

end Bootstrap

/-! ### Main Theorems -/

section MainTheorems

/-- For a generalized polynomial with `n > 0` unit-circle zeros and real exponents `s k ≥ 1`, the
supremum of its modulus on the unit circle is at least `2`. -/
theorem two_le_sSup_genCircleMod_sphere {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ)
    (hs : ∀ k, 1 ≤ s k) :
    2 ≤ sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  obtain ⟨m, hm, θ', s', hs', hinj, _, hmod, _⟩ := exists_distinct_genCircle_reduction hn θ s hs
  have hEq : sSup (genCircleMod θ' s' '' sphere (0 : ℂ) 1) =
      sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
    congr 1; ext y; simp [hmod]
  rw [← hEq]
  exact (distinct_main_bounds hm θ' s' hs' hinj).1

/-- Generalized Ankeny–Rivlin disk bound: for any generalized polynomial with unit-circle zeros and
real exponents `s k ≥ 1`, its modulus on the closed unit disk satisfies
`‖genCirclePoly θ s z‖ ≤ ((1 + ‖z‖ ^ ∑ k, s k) / 2) * M`. -/
theorem norm_genCirclePoly_le_ankeny_rivlin {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖genCirclePoly θ s z‖ ≤
      ((1 + ‖z‖ ^ (∑ k, s k)) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hM : sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) = 1 := by
      have himg : genCircleMod θ s '' sphere (0 : ℂ) 1 = {1} := by
        ext y; constructor
        · rintro ⟨w, _, rfl⟩; simp
        · rintro rfl; exact ⟨1, by simp, by simp⟩
      rw [himg, csSup_singleton]
    rw [genCirclePoly_zero_dim, norm_one, Finset.univ_eq_empty, Finset.sum_empty,
      Real.rpow_zero, hM]
    norm_num
  · obtain ⟨m, hm, θ', s', hs', hinj, hsum, hmod, _⟩ :=
      exists_distinct_genCircle_reduction hn θ s hs
    obtain ⟨hM_ge2, hupper, _⟩ := distinct_main_bounds hm θ' s' hs' hinj
    have hEqM : sSup (genCircleMod θ' s' '' sphere (0 : ℂ) 1) =
        sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
      congr 1; ext y; simp [hmod]
    set S : ℝ := ∑ k, s k
    set M : ℝ := sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)
    have hS_pos : 0 < S := by
      calc (0 : ℝ) < 1 := zero_lt_one
        _ ≤ s ⟨0, hn⟩ := hs ⟨0, hn⟩
        _ ≤ S := Finset.single_le_sum (fun k _ ↦ by linarith [hs k]) (Finset.mem_univ _)
    rw [norm_genCirclePoly]
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero, Real.zero_rpow hS_pos.ne', add_zero]
      have h0 : genCircleMod θ s 0 = 1 := by rw [← norm_genCirclePoly, genCirclePoly_zero, norm_one]
      rw [h0]
      have h2M : 2 ≤ M := hEqM ▸ hM_ge2
      linarith
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rcases eq_or_lt_of_le hz with hz1 | hz_lt1
      · rw [hz1, Real.one_rpow]
        have hmem : z ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_iff_norm] using hz1
        have hle : genCircleMod θ s z ≤ M :=
          le_csSup (bddAbove_genCircleMod_sphere (fun k ↦ by linarith [hs k])) ⟨z, hmem, rfl⟩
        linarith
      · let y : ℝ := -Real.log ‖z‖
        have hy_pos : 0 < y := by
          dsimp only [y]; linarith [Real.log_neg hz_pos hz_lt1]
        let w : ℂ := (arg z : ℂ) + I * y
        have hw_im : w.im = y := by dsimp only [w]; simp
        have hexp_w : exp (I * w) = z := by
          have h1 : I * w = (Real.log ‖z‖ : ℂ) + (arg z : ℂ) * I := by
            dsimp only [w, y]; push_cast; ring_nf; simp [I_sq]
          rw [h1, exp_add, ← ofReal_exp, Real.exp_log hz_pos, norm_mul_exp_arg_mul_I]
        have hup := hupper w (by rw [hw_im]; exact hy_pos)
        rw [hsum, hEqM, hw_im, hexp_w, hmod] at hup
        have hmul := mul_le_mul_of_nonneg_left hup (Real.exp_pos (-(S * y / 2))).le
        have hlhs : Real.exp (-(S * y / 2)) * (Real.exp (S * y / 2) * genCircleMod θ s z) =
            genCircleMod θ s z := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        have hrhs : Real.exp (-(S * y / 2)) * (M * Real.cosh (S * y / 2)) =
            ((1 + ‖z‖ ^ S) / 2) * M := by
          have hrpow : Real.exp (-(S * y)) = ‖z‖ ^ S := by
            rw [Real.rpow_def_of_pos hz_pos]; congr 1; dsimp only [y]; ring
          rw [Real.cosh_eq, ← hrpow]
          have he1 : Real.exp (-(S * y / 2)) * Real.exp (S * y / 2) = 1 := by
            rw [← Real.exp_add]; simp
          have he2 : Real.exp (-(S * y / 2)) * Real.exp (-(S * y / 2)) = Real.exp (-(S * y)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (M / 2) * he1 + (M / 2) * he2
        linarith

/-- Trigonometric Schaeffer–Szegő inequality for generalized polynomials with unit-circle zeros
and real exponents `s k ≥ 1`. -/
theorem sq_deriv_genTrigMod_add_le {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    {x : ℝ} (hx : ∀ k : Fin n, exp (I * x) ≠ exp (I * θ k)) :
    (deriv (genTrigMod θ s) x) ^ 2 + ((∑ k, s k) / 2) ^ 2 * (genTrigMod θ s x) ^ 2 ≤
      ((∑ k, s k) / 2) ^ 2 * (sSup (Set.range (genTrigMod θ s))) ^ 2 := by
  rw [range_genTrigMod_eq_image_sphere]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : genTrigMod θ s = fun _ ↦ 1 := by ext t; exact genTrigMod_zero_dim θ s t
    simp [hconst]
  · obtain ⟨m, hm, θ', s', hs', hinj, hsum, hmod, _⟩ :=
      exists_distinct_genCircle_reduction hn θ s hs
    have htrig : genTrigMod θ' s' = genTrigMod θ s := by
      ext t; rw [← genCircleMod_exp_eq_genTrigMod, ← genCircleMod_exp_eq_genTrigMod, hmod]
    have hEqM : sSup (genCircleMod θ' s' '' sphere (0 : ℂ) 1) =
        sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
      congr 1; ext y; simp [hmod]
    have hx' : ∀ i : Fin m, exp (I * x) ≠ exp (I * θ' i) := by
      intro i heq
      have h0 : genCircleMod θ' s' (exp (I * x)) = 0 := by
        rw [genCircleMod_def]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [heq, sub_self, norm_zero]
        exact Real.zero_rpow (show s' i ≠ 0 by linarith [hs' i])
      rw [hmod, genCircleMod_def] at h0
      have hpos : 0 < ∏ k : Fin n, ‖exp (I * x) - exp (I * θ k)‖ ^ s k :=
        Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx k))) _
      linarith
    have hbd := (distinct_main_bounds hm θ' s' hs' hinj).2.2 x hx'
    rwa [hsum, htrig, hEqM] at hbd

/-- Pointwise generalized Erdős–Lax upper bound on the unit circle for generalized polynomials
with unit-circle zeros and real exponents `s k ≥ 1`. -/
theorem genCircleDerivMod_le_of_mem_sphere {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    genCircleDerivMod θ s z ≤
      ((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  set S : ℝ := ∑ k, s k
  set M : ℝ := sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by linarith [hs k]
  have hM_nn : 0 ≤ M := (sSup_genCircleMod_sphere_pos (fun k ↦ by linarith [hs k])).le
  -- First prove the bound away from the zeros {exp (I * θ k)}
  have haway : ∀ w ∈ sphere (0 : ℂ) 1, (∀ k : Fin n, w ≠ exp (I * θ k)) →
      genCircleDerivMod θ s w ≤ (S / 2) * M := by
    intro w hw hne
    have hw_norm : ‖w‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
    have hw_eq : exp (I * (arg w : ℂ)) = w := by
      have := norm_mul_exp_arg_mul_I w
      rw [hw_norm, ofReal_one, one_mul, mul_comm] at this; exact this
    have hx : ∀ k : Fin n, exp (I * (arg w : ℂ)) ≠ exp (I * θ k) := fun k ↦ hw_eq.symm ▸ hne k
    have hsq := sq_deriv_genTrigMod_add_le θ s hs hx
    rw [range_genTrigMod_eq_image_sphere,
      sq_deriv_genTrigMod_add_sq_eq_sq_genCircleDerivMod θ s hx, hw_eq] at hsq
    have hsq' : (genCircleDerivMod θ s w) ^ 2 ≤ ((S / 2) * M) ^ 2 := by
      calc (genCircleDerivMod θ s w) ^ 2 ≤ (S / 2) ^ 2 * M ^ 2 := hsq
        _ = ((S / 2) * M) ^ 2 := by ring
    exact le_of_sq_le_sq hsq' (by positivity)
  -- Extend to all z ∈ sphere 0 1 by continuity along exp (I * (arg z + t)) as t → 0⁺
  have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have hz_eq : exp (I * (arg z : ℂ)) = z := by
    have := norm_mul_exp_arg_mul_I z
    rw [hz_norm, ofReal_one, one_mul, mul_comm] at this; exact this
  have hlim : Tendsto (fun t : ℝ ↦ genCircleDerivMod θ s (exp (I * ((arg z + t : ℝ) : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (genCircleDerivMod θ s z)) := by
    have hc : Continuous (fun t : ℝ ↦ genCircleDerivMod θ s (exp (I * ((arg z + t : ℝ) : ℂ)))) :=
      (continuous_genCircleDerivMod hs).comp (by fun_prop)
    have h0 : genCircleDerivMod θ s (exp (I * ((arg z + 0 : ℝ) : ℂ))) = genCircleDerivMod θ s z :=
      by simp [hz_eq]
    rw [← h0]
    exact (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      genCircleDerivMod θ s (exp (I * ((arg z + t : ℝ) : ℂ))) ≤ (S / 2) * M := by
    have hall : ∀ k : Fin n, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        exp (I * ((arg z + t : ℝ) : ℂ)) ≠ exp (I * θ k) := by
      intro k
      by_cases hhit : exp (I * (arg z : ℂ)) = exp (I * θ k)
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * π by positivity)] with t ht heq
        have h1 : exp (((t : ℝ) : ℂ) * I) = 1 := by
          have : ((t : ℝ) : ℂ) * I = I * ((arg z + t : ℝ) : ℂ) - I * (arg z : ℂ) := by
            push_cast; ring
          rw [this, exp_sub, heq, hhit, div_self (exp_ne_zero _)]
        rw [exp_I_mul_eq_one_iff] at h1
        rcases h1 with ⟨m, hm⟩
        have hm0 : (0 : ℝ) < (m : ℝ) := by nlinarith [ht.1, Real.pi_pos]
        have hm1 : (m : ℝ) < 1 := by nlinarith [ht.2, Real.pi_pos]
        have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
        have hm1' : m < (1 : ℤ) := by exact_mod_cast hm1
        omega
      · have hc : ContinuousAt (fun t : ℝ ↦ exp (I * ((arg z + t : ℝ) : ℂ))) (0 : ℝ) := by
          fun_prop
        have hopen : IsOpen {w : ℂ | w ≠ exp (I * θ k)} := isOpen_ne
        have hmem : exp (I * ((arg z + 0 : ℝ) : ℂ)) ∈ {w : ℂ | w ≠ exp (I * θ k)} := by
          simpa using hhit
        exact nhdsWithin_le_nhds (hc.eventually (hopen.mem_nhds hmem))
    filter_upwards [eventually_all.mpr hall] with t ht
    refine haway _ ?_ ht
    simp only [mem_sphere_iff_norm, sub_zero]
    rw [mul_comm]; exact norm_exp_ofReal_mul_I (arg z + t)
  exact le_of_tendsto hlim hev

/-- Generalized Erdős–Lax equality: for any generalized polynomial with unit-circle zeros and
real exponents `s k ≥ 1`, the supremum of its derivative modulus on the unit circle equals
`(∑ k, s k) / 2` times the supremum of its modulus on the unit circle. -/
theorem sSup_genCircleDerivMod_sphere_eq {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k) :
    sSup (genCircleDerivMod θ s '' sphere (0 : ℂ) 1) =
      ((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  apply le_antisymm
  · refine csSup_le ⟨genCircleDerivMod θ s 1, ⟨1, by simp, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact genCircleDerivMod_le_of_mem_sphere θ s hs hz
  · exact half_sum_mul_sSup_le_sSup_genCircleDerivMod hs

/-- Disk derivative bound for `Complex.genCirclePoly`: for any generalized polynomial with
unit-circle zeros and real exponents `s k ≥ 1`, its complex derivative on the open unit disk is
bounded in norm by `((∑ k, s k) / 2) * M`. -/
theorem norm_deriv_genCirclePoly_le_of_mem_ball {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (genCirclePoly θ s) z‖ ≤
      ((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  -- Construct continuous extension D of deriv (genCirclePoly θ s) to closedBall 0 1
  let D : ℂ → ℂ := fun w ↦
    -(∑ k : Fin n, (s k : ℂ) * exp (-I * θ k) *
      (1 - exp (-I * θ k) * w) ^ ((s k - 1 : ℝ) : ℂ) *
      ∏ j ∈ Finset.univ.erase k, (1 - exp (-I * θ j) * w) ^ (s j : ℂ))
  have hfac_cont : ∀ (φ r : ℝ), 0 ≤ r →
      ContinuousOn (fun w : ℂ ↦ (1 - exp (-I * φ) * w) ^ (r : ℂ)) (closedBall (0 : ℂ) 1) := by
    intro φ r hr
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp only [ofReal_zero, cpow_zero]; exact continuousOn_const
    · intro w hw
      have hnorm_le : ‖exp (-I * φ) * w‖ ≤ 1 := by
        rw [norm_mul, show -I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, one_mul]
        simpa [mem_closedBall_zero_iff] using hw
      have hre_nn : 0 ≤ (1 - exp (-I * φ) * w).re := by
        simp only [sub_re, one_re]; linarith [re_le_norm (exp (-I * φ) * w)]
      have hcpow : ContinuousAt (fun u : ℂ ↦ u ^ (r : ℂ)) (1 - exp (-I * φ) * w) :=
        continuousAt_cpow_const_of_re_pos (Or.inl hre_nn) (by simpa using hr_pos)
      have hlin : ContinuousAt (fun u : ℂ ↦ 1 - exp (-I * φ) * u) w := by fun_prop
      exact (hcpow.comp_of_eq hlin rfl).continuousWithinAt
  have hD_cont : ContinuousOn D (closedBall (0 : ℂ) 1) := by
    dsimp only [D]
    refine (continuousOn_finsetSum _ fun k _ ↦ ?_).neg
    refine ((continuousOn_const.mul (hfac_cont (θ k) (s k - 1) (by linarith [hs k]))).mul ?_)
    exact continuousOn_finsetProd _ fun j _ ↦ hfac_cont (θ j) (s j) (by linarith [hs j])
  have hD_eq : Set.EqOn D (deriv (genCirclePoly θ s)) (ball (0 : ℂ) 1) := by
    intro w hw
    rw [deriv_genCirclePoly θ s hw, genCirclePoly_def, Finset.mul_sum]
    dsimp only [D]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnorm_lt : ‖exp (-I * θ k) * w‖ < 1 := by
      rw [norm_mul, show -I * (θ k : ℂ) = ((-θ k : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      simpa [mem_ball_zero_iff] using hw
    have hw_ne : 1 - exp (-I * θ k) * w ≠ 0 := by
      intro h0
      have : exp (-I * θ k) * w = 1 := sub_eq_zero.mp h0 |>.symm
      rw [this, norm_one] at hnorm_lt; exact lt_irrefl 1 hnorm_lt
    have hsplit : (1 - exp (-I * θ k) * w) ^ (s k : ℂ) =
        (1 - exp (-I * θ k) * w) ^ ((s k - 1 : ℝ) : ℂ) * (1 - exp (-I * θ k) * w) := by
      have : (s k : ℂ) = ((s k - 1 : ℝ) : ℂ) + 1 := by push_cast; ring
      rw [this, cpow_add _ _ hw_ne, cpow_one]
    have hprod_split : (∏ j : Fin n, (1 - exp (-I * θ j) * w) ^ (s j : ℂ)) =
        (1 - exp (-I * θ k) * w) ^ (s k : ℂ) *
          ∏ j ∈ Finset.univ.erase k, (1 - exp (-I * θ j) * w) ^ (s j : ℂ) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    have hden_eq : -(exp (-I * θ k) * (w - exp (I * θ k))) = 1 - exp (-I * θ k) * w := by
      have hmul : exp (-I * θ k) * exp (I * θ k) = 1 := by rw [← exp_add]; simp
      linear_combination hmul
    have hz_ne : w - exp (I * θ k) ≠ 0 := fun h0 ↦ hw_ne (by rw [← hden_eq, h0, mul_zero, neg_zero])
    have hquot : (1 - exp (-I * θ k) * w) / (w - exp (I * θ k)) = -exp (-I * θ k) := by
      rw [div_eq_iff hz_ne]; linear_combination -hden_eq
    rw [hprod_split, hsplit]
    calc -((s k : ℂ) * exp (-I * θ k) * (1 - exp (-I * θ k) * w) ^ ((s k - 1 : ℝ) : ℂ) *
            ∏ j ∈ Finset.univ.erase k, (1 - exp (-I * θ j) * w) ^ (s j : ℂ))
        = (1 - exp (-I * θ k) * w) ^ ((s k - 1 : ℝ) : ℂ) * (-exp (-I * θ k)) *
            (∏ j ∈ Finset.univ.erase k, (1 - exp (-I * θ j) * w) ^ (s j : ℂ)) * (s k : ℂ) := by
              ring
      _ = (1 - exp (-I * θ k) * w) ^ ((s k - 1 : ℝ) : ℂ) *
            ((1 - exp (-I * θ k) * w) / (w - exp (I * θ k))) *
            (∏ j ∈ Finset.univ.erase k, (1 - exp (-I * θ j) * w) ^ (s j : ℂ)) * (s k : ℂ) := by
              rw [hquot]
      _ = (1 - exp (-I * θ k) * w) ^ ((s k - 1 : ℝ) : ℂ) * (1 - exp (-I * θ k) * w) *
            (∏ j ∈ Finset.univ.erase k, (1 - exp (-I * θ j) * w) ^ (s j : ℂ)) *
            ((s k : ℂ) / (w - exp (I * θ k))) := by ring
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) := by
    have hderiv_diff : DifferentiableOn ℂ (deriv (genCirclePoly θ s)) (ball (0 : ℂ) 1) :=
      (differentiableOn_genCirclePoly θ s).deriv isOpen_ball
    exact hderiv_diff.congr hD_eq
  have hD_norm_cl : ∀ w ∈ closedBall (0 : ℂ) 1, ‖D w‖ = genCircleDerivMod θ s w := by
    intro w hw
    have hcl : w ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball (0 : ℂ) one_ne_zero]
    have hne : (𝓝[ball (0 : ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hlim1 : Tendsto (fun u ↦ ‖D u‖) (𝓝[ball (0 : ℂ) 1] w) (𝓝 ‖D w‖) :=
      (hD_cont.norm w hw).tendsto.mono_left (nhdsWithin_mono w ball_subset_closedBall)
    have hlim2 : Tendsto (genCircleDerivMod θ s) (𝓝[ball (0 : ℂ) 1] w)
        (𝓝 (genCircleDerivMod θ s w)) :=
      ((continuous_genCircleDerivMod hs).tendsto w).mono_left nhdsWithin_le_nhds
    have hlim1' : Tendsto (genCircleDerivMod θ s) (𝓝[ball (0 : ℂ) 1] w) (𝓝 ‖D w‖) := by
      refine hlim1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ∈ ball (0 : ℂ) 1)
      rw [hD_eq hu, norm_deriv_genCirclePoly θ s hu]
    exact tendsto_nhds_unique hlim1' hlim2
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) 1),
      ‖D w‖ ≤ ((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    rw [hD_norm_cl w (sphere_subset_closedBall hw)]
    exact genCircleDerivMod_le_of_mem_sphere θ s hs hw
  have hdiff_cl : DiffContOnCl ℂ D (ball (0 : ℂ) 1) :=
    ⟨hD_diff, (closure_ball (0 : ℂ) one_ne_zero).symm ▸ hD_cont⟩
  rw [← hD_eq hz]
  exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront (subset_closure hz)

end MainTheorems

/-! ### Sharpness Witnesses and Counterexample for Exponents Below One -/

section Sharpness

/-- Singleton modulus supremum: for `n = 1` and `0 ≤ s₀`, the supremum of `‖z - e^{i θ₀}‖ ^ s₀`
on the unit circle equals `2 ^ s₀`. -/
theorem sSup_genCircleMod_sphere_singleton (θ₀ s₀ : ℝ) (hs₀ : 0 ≤ s₀) :
    sSup (genCircleMod (fun _ : Fin 1 ↦ θ₀) (fun _ : Fin 1 ↦ s₀) '' sphere (0 : ℂ) 1) =
      2 ^ s₀ := by
  apply le_antisymm
  · refine csSup_le ⟨genCircleMod (fun _ : Fin 1 ↦ θ₀) (fun _ : Fin 1 ↦ s₀) 1, ⟨1, by simp, rfl⟩⟩
      ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [genCircleMod_def, Fin.prod_univ_one]
    have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
    have he_norm : ‖exp (I * θ₀)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I θ₀
    have hle : ‖z - exp (I * θ₀)‖ ≤ 2 := by
      calc ‖z - exp (I * θ₀)‖ ≤ ‖z‖ + ‖exp (I * θ₀)‖ := norm_sub_le _ _
        _ = 2 := by rw [hz_norm, he_norm]; norm_num
    exact Real.rpow_le_rpow (norm_nonneg _) hle hs₀
  · let z₀ : ℂ := -exp (I * θ₀)
    have hz₀ : z₀ ∈ sphere (0 : ℂ) 1 := by
      simp only [mem_sphere_iff_norm, sub_zero, z₀, norm_neg]
      rw [mul_comm]; exact norm_exp_ofReal_mul_I θ₀
    have hval : genCircleMod (fun _ : Fin 1 ↦ θ₀) (fun _ : Fin 1 ↦ s₀) z₀ = 2 ^ s₀ := by
      rw [genCircleMod_def, Fin.prod_univ_one]
      have hsub : z₀ - exp (I * θ₀) = -(2 : ℂ) * exp (I * θ₀) := by dsimp only [z₀]; ring
      rw [hsub, norm_mul, norm_neg, norm_ofNat, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
    rw [← hval]
    exact le_csSup (bddAbove_genCircleMod_sphere (fun _ ↦ hs₀)) ⟨z₀, hz₀, rfl⟩

/-- Singleton derivative modulus supremum: for `n = 1` and `1 ≤ s₀`, the supremum of the derivative
modulus on the unit circle equals `(s₀ / 2) * 2 ^ s₀`. -/
theorem sSup_genCircleDerivMod_sphere_singleton (θ₀ s₀ : ℝ) (hs₀ : 1 ≤ s₀) :
    sSup (genCircleDerivMod (fun _ : Fin 1 ↦ θ₀) (fun _ : Fin 1 ↦ s₀) '' sphere (0 : ℂ) 1) =
      (s₀ / 2) * 2 ^ s₀ := by
  rw [sSup_genCircleDerivMod_sphere_eq _ _ (fun _ ↦ hs₀), Fin.sum_univ_one,
    sSup_genCircleMod_sphere_singleton θ₀ s₀ (by linarith)]

/-- Sharp counterexample for an exponent strictly below `1`: with `n = 2`, `θ = ![0, π]`, and
`s = ![1, 1 / 2]`, the generalized Erdős–Lax upper bound fails strictly at `z = 1`. -/
theorem counterexample_genCircleDerivMod_gt :
    ((∑ k : Fin 2, (![1, (1 : ℝ) / 2] k)) / 2) *
        sSup (genCircleMod ![0, π] ![1, (1 : ℝ) / 2] '' sphere (0 : ℂ) 1) <
      genCircleDerivMod ![0, π] ![1, (1 : ℝ) / 2] 1 := by
  let θ : Fin 2 → ℝ := ![0, π]
  let s : Fin 2 → ℝ := ![1, (1 : ℝ) / 2]
  have hs0 : ∀ k : Fin 2, 0 ≤ s k := by
    intro k; fin_cases k <;> simp [s]
  have hS : ∑ k : Fin 2, s k = 3 / 2 := by
    rw [Fin.sum_univ_two]; simp [s]; norm_num
  have hexp0 : exp (I * (θ 0 : ℂ)) = 1 := by simp [θ]
  have hexp1 : exp (I * (θ 1 : ℂ)) = -1 := by
    simp only [θ, Matrix.cons_val_one]
    rw [mul_comm]; exact exp_pi_mul_I
  -- Evaluate RHS at z = 1: genCircleDerivMod θ s 1 = √2
  have hrhs : genCircleDerivMod θ s 1 = Real.sqrt 2 := by
    rw [genCircleDerivMod_def, Fin.prod_univ_two, Fin.sum_univ_two, hexp0, hexp1]
    have hs0_val : s 0 = 1 := rfl
    have hs1_val : s 1 = 1 / 2 := rfl
    rw [hs0_val, hs1_val, sub_self, norm_zero, sub_self, Real.rpow_zero, one_mul, ofReal_one]
    have h2 : (1 : ℂ) - (-1) = 2 := by ring
    rw [h2, norm_ofNat]
    have hsum : (1 : ℂ) * ∏ j ∈ Finset.univ.erase (0 : Fin 2), (1 - exp (I * θ j)) +
        ((1 / 2 : ℝ) : ℂ) * ∏ j ∈ Finset.univ.erase (1 : Fin 2), (1 - exp (I * θ j)) = 2 := by
      have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton, hexp0, hexp1]
      ring
    rw [hsum, norm_ofNat]
    have h2rpow : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * 2 = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]
      have h2pos : (0 : ℝ) < 2 := by norm_num
      calc (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * 2
          = (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (((1 : ℝ) / 2 - 1) + 1) := (Real.rpow_add h2pos _ _).symm
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by ring_nf
    exact h2rpow
  -- Bound M^4 ≤ 256 / 27 via exact identity 256/27 - u^2*(4 - u) = (u - 8/3)^2*(u + 4/3) ≥ 0
  set M : ℝ := sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)
  have hM_nn : 0 ≤ M := (sSup_genCircleMod_sphere_pos hs0).le
  have hM_le : M ^ 4 ≤ 256 / 27 := by
    have hpoint : ∀ z ∈ sphere (0 : ℂ) 1, (genCircleMod θ s z) ^ 4 ≤ 256 / 27 := by
      intro z hz
      have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
      have hpara : ‖z - 1‖ ^ 2 + ‖z + 1‖ ^ 2 = 4 := by
        have h1 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
        have h2 : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
        have h3 : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := normSq_eq_norm_sq z; rw [hz_norm, one_pow, normSq_apply] at this; linarith
        linarith
      have hmod_z : genCircleMod θ s z = ‖z - 1‖ * ‖z + 1‖ ^ ((1 : ℝ) / 2) := by
        rw [genCircleMod_def, Fin.prod_univ_two, hexp0, hexp1]
        have hs0_val : s 0 = 1 := rfl
        have hs1_val : s 1 = 1 / 2 := rfl
        rw [hs0_val, hs1_val, Real.rpow_one, sub_neg_eq_add]
      set u : ℝ := ‖z - 1‖ ^ 2
      have hu_nn : 0 ≤ u := sq_nonneg _
      have hpow4 : (genCircleMod θ s z) ^ 4 = u ^ 2 * (4 - u) := by
        rw [hmod_z, mul_pow]
        have h1 : (‖z + 1‖ ^ ((1 : ℝ) / 2)) ^ 4 = ‖z + 1‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        rw [h1]
        have h4u : ‖z + 1‖ ^ 2 = 4 - u := by dsimp only [u]; linarith
        rw [h4u]; dsimp only [u]; ring
      rw [hpow4]
      have hident : 256 / 27 - u ^ 2 * (4 - u) = (u - 8 / 3) ^ 2 * (u + 4 / 3) := by ring
      have hnn : 0 ≤ (u - 8 / 3) ^ 2 * (u + 4 / 3) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hM_bound : M ≤ (256 / 27 : ℝ) ^ ((1 : ℝ) / 4) := by
      refine csSup_le ⟨genCircleMod θ s 1, ⟨1, by simp, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have h4 := hpoint z hz
      have hnn := genCircleMod_nonneg θ s z
      calc genCircleMod θ s z = ((genCircleMod θ s z) ^ 4) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
        _ ≤ (256 / 27 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    calc M ^ 4 ≤ ((256 / 27 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
            pow_le_pow_left₀ hM_nn hM_bound 4
      _ = 256 / 27 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  -- ((3/4) * M)^4 = (81/256) * M^4 ≤ 3 < 4 = (√2)^4
  change ((∑ k : Fin 2, s k) / 2) * M < genCircleDerivMod θ s 1
  rw [hS, hrhs]
  have hlhs_nn : 0 ≤ (3 / 2 / 2 : ℝ) * M := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlt4 : ((3 / 2 / 2 : ℝ) * M) ^ 4 < (Real.sqrt 2) ^ 4 := by
    have h1 : ((3 / 2 / 2 : ℝ) * M) ^ 4 = (81 / 256 : ℝ) * M ^ 4 := by ring
    have h2 : (Real.sqrt 2) ^ 4 = 4 := by
      have : (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h1, h2]; linarith
  by_contra hge
  push Not at hge
  have := pow_le_pow_left₀ hsqrt_nn hge 4
  linarith

/-- Existential witness that the hypothesis `∀ k, 1 ≤ s k` in the generalized Erdős–Lax
inequality cannot be weakened to `∀ k, 0 < s k`. -/
theorem exists_counterexample_genCircleDerivMod_gt :
    ∃ (n : ℕ) (θ s : Fin n → ℝ), (∀ k, 0 < s k) ∧
      ∃ z ∈ sphere (0 : ℂ) 1,
        ((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) <
          genCircleDerivMod θ s z :=
  ⟨2, ![0, π], ![1, (1 : ℝ) / 2],
    fun k ↦ by fin_cases k <;> norm_num,
    1, by simp, counterexample_genCircleDerivMod_gt⟩

end Sharpness

end Complex
