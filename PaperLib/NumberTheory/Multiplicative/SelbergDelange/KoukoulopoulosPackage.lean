module

public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosEuler

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Uniform Euler-Product Package and Limit Coefficients

This module assembles the uniform derivative, vertical-strip, Cauchy convergence, and
Taylor-coefficient approximation package `PaperLib.exists_hTrunc_uniform_package` from the
component estimates proved in
`PaperLib.NumberTheory.Multiplicative.SelbergDelange.KoukoulopoulosEuler`.

## Main declarations

- `PaperLib.exists_hTrunc_uniform_package`
-/

public section

open Filter Finset Complex
open scoped Topology

namespace PaperLib

private lemma norm_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℂ) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ ‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ := by
  have h : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [h]
  simpa [norm_mul] using norm_add_le ((a₁ - a₂) * b₁) (a₂ * (b₁ - b₂))

private lemma iteratedDeriv_tailLogSum_add {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {N₀ M₁ M₂ : ℕ} (hN₀ : ⌊pMin k⌋₊ ≤ N₀) (h01 : N₀ ≤ M₁) (h12 : M₁ ≤ M₂)
    (b : ℕ) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    iteratedDeriv b (tailLogSum α f N₀ M₂) s =
      iteratedDeriv b (tailLogSum α f N₀ M₁) s +
        iteratedDeriv b (tailLogSum α f M₁ M₂) s := by
  let U_half : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U_half := isOpen_lt continuous_const Complex.continuous_re
  have heq : tailLogSum α f N₀ M₂ =
      fun z ↦ tailLogSum α f N₀ M₁ z + tailLogSum α f M₁ M₂ z :=
    funext fun z ↦ tailLogSum_split h01 h12 z
  rw [heq]
  have hcd1 : ContDiffAt ℂ (b : WithTop ℕ∞) (tailLogSum α f N₀ M₁) s :=
    (((differentiableOn_tailLogSum hk hmul hf hα hN₀).contDiffOn hU_open).contDiffAt
      (hU_open.mem_nhds hs)).of_le le_top
  have hcd2 : ContDiffAt ℂ (b : WithTop ℕ∞) (tailLogSum α f M₁ M₂) s :=
    (((differentiableOn_tailLogSum hk hmul hf hα (hN₀.trans h01)).contDiffOn hU_open).contDiffAt
      (hU_open.mem_nhds hs)).of_le le_top
  exact iteratedDeriv_fun_add hcd1 hcd2

/-- Step 1 helper: Cauchy convergence, rate bound, and norm bound for
`iteratedDeriv b (tailLogSum α f N₀ M) 1` as `M → ∞`. -/
private lemma tailLogSum_limit_exists {k A₀ B₁ : ℝ} (hk : 0 < k) (hB₁ : 0 < B₁)
    (N : ℕ) (hA₀ : (N : ℝ) + 4 ≤ A₀)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {N₀ : ℕ} (hN₀_min : ⌊pMin k⌋₊ ≤ N₀) (hN₀_ge1 : 1 ≤ N₀)
    (hlogN₀ : (2 : ℝ) ≤ Real.log (N₀ : ℝ))
    (hE_nat : ∀ n : ℕ, N₀ ≤ n →
      ‖∑ p ∈ Nat.primesLE n,
          ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ)‖ ≤
        B₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A₀) :
    let K_ab := B₁ * (1 + (2 : ℝ) ^ (N + 1) + (2 : ℝ) ^ (N + 1) * ((N + 1 : ℝ) + 3))
    let K_rem := ((N + 1).factorial : ℝ) * (8 : ℝ) ^ (N + 1) * (24 * (2 * k + 1) ^ 2)
    let M_tail := 1 + K_ab * (Real.exp 1 + (2 : ℝ) ^ A₀) + 2 * K_rem
    ∃ L_inf : ℕ → ℂ,
      (∀ b ≤ N, Tendsto (fun M : ℕ ↦ iteratedDeriv b (tailLogSum α f N₀ M) 1)
        atTop (𝓝 (L_inf b))) ∧
      (∀ {b : ℕ}, b ≤ N → ∀ {M₁ : ℕ}, N₀ ≤ M₁ →
        ‖iteratedDeriv b (tailLogSum α f N₀ M₁) 1 - L_inf b‖ ≤
          K_ab / (Real.log (M₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) +
            K_rem * (M₁ : ℝ) ^ (-(1 / 4 : ℝ))) ∧
      (∀ b ≤ N, ‖L_inf b‖ ≤ M_tail) := by
  intro K_ab K_rem M_tail
  have h1_re : (1 / 2 : ℝ) < (1 : ℂ).re := by simp; norm_num
  have hstep : ∀ {b : ℕ}, b ≤ N + 1 → ∀ {M₁ M₂ : ℕ}, N₀ ≤ M₁ → M₁ ≤ M₂ →
      ‖iteratedDeriv b (tailLogSum α f M₁ M₂) 1‖ ≤
        K_ab / (Real.log (M₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) +
          K_rem * (M₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro b hb M₁ M₂ h01 h12
    have hA₀_b : (b : ℝ) + 2 ≤ A₀ := by
      have : (b : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hb
      linarith
    have hbd := norm_iteratedDeriv_tailLogSum_le hk hB₁.le hA₀_b hmul hf hα
      (hN₀_min.trans h01) h12 (fun n hn1 _ ↦ hE_nat n (h01.trans hn1))
      (s := 1) (by simp; norm_num)
    simp only [Complex.one_re, sub_self, max_self, Real.rpow_zero, mul_one, norm_one] at hbd
    refine hbd.trans (add_le_add ?_ ?_)
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hpow2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hb
      have hb_le : (b : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hb
      have hmul2 : (2 : ℝ) ^ b * ((b : ℝ) + 1 + 1) ≤ (2 : ℝ) ^ (N + 1) * ((N + 1 : ℝ) + 3) :=
        mul_le_mul hpow2 (by linarith) (by positivity) (by positivity)
      dsimp only [K_ab]
      exact mul_le_mul_of_nonneg_left (by linarith) hB₁.le
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hfac : (b.factorial : ℝ) ≤ ((N + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hb
      have hpow8 : (8 : ℝ) ^ b ≤ (8 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hb
      dsimp only [K_rem]; gcongr
  have hexists_L : ∀ b : ℕ, b ≤ N →
      ∃ L : ℂ, Tendsto (fun M : ℕ ↦ iteratedDeriv b (tailLogSum α f N₀ M) 1) atTop (𝓝 L) := by
    intro b hb
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    have hexp_pos : 0 < A₀ - (b : ℝ) - 1 := by
      have : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb
      linarith
    have hlim_a : Tendsto (fun M : ℕ ↦ K_ab / (Real.log (M : ℝ)) ^ (A₀ - (b : ℝ) - 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ)) ^ (A₀ - (b : ℝ) - 1)) atTop atTop :=
        (tendsto_rpow_atTop hexp_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1.inv_tendsto_atTop
    have hlim_b : Tendsto (fun M : ℕ ↦ K_rem * (M : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun M : ℕ ↦ K_rem * ((M : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul h1.inv_tendsto_atTop
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M _
      rw [Real.rpow_neg (Nat.cast_nonneg M)]
    have hlim_sum : Tendsto (fun M : ℕ ↦
        K_ab / (Real.log (M : ℝ)) ^ (A₀ - (b : ℝ) - 1) + K_rem * (M : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      simpa using hlim_a.add hlim_b
    obtain ⟨M_η, hMη⟩ := Metric.tendsto_atTop.mp hlim_sum η hη
    refine ⟨max N₀ M_η, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    wlog hmn : m ≤ n generalizing m n
    · rw [norm_sub_rev]; exact this n hn m hm (le_of_not_ge hmn)
    have hdiff : iteratedDeriv b (tailLogSum α f N₀ m) 1 -
        iteratedDeriv b (tailLogSum α f N₀ n) 1 =
        -iteratedDeriv b (tailLogSum α f m n) 1 := by
      rw [iteratedDeriv_tailLogSum_add hk hmul hf hα hN₀_min ((le_max_left _ _).trans hm) hmn
        b h1_re]
      ring
    rw [hdiff, norm_neg]
    have hbd := hstep (hb.trans (Nat.le_succ N)) ((le_max_left _ _).trans hm) hmn
    have hlt := hMη m ((le_max_right _ _).trans hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hbd.trans_lt hlt
  let L_inf : ℕ → ℂ := fun b ↦ if h : b ≤ N then Classical.choose (hexists_L b h) else 0
  have hL_tendsto : ∀ b ≤ N,
      Tendsto (fun M : ℕ ↦ iteratedDeriv b (tailLogSum α f N₀ M) 1) atTop (𝓝 (L_inf b)) := by
    intro b hb
    simp only [L_inf, hb, ↓reduceDIte]
    exact Classical.choose_spec (hexists_L b hb)
  have hL_rate : ∀ {b : ℕ}, b ≤ N → ∀ {M₁ : ℕ}, N₀ ≤ M₁ →
      ‖iteratedDeriv b (tailLogSum α f N₀ M₁) 1 - L_inf b‖ ≤
        K_ab / (Real.log (M₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) +
          K_rem * (M₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro b hb M₁ h01
    have htend : Tendsto (fun M₂ : ℕ ↦
        ‖iteratedDeriv b (tailLogSum α f N₀ M₁) 1 -
          iteratedDeriv b (tailLogSum α f N₀ M₂) 1‖)
        atTop (𝓝 ‖iteratedDeriv b (tailLogSum α f N₀ M₁) 1 - L_inf b‖) :=
      (tendsto_const_nhds.sub (hL_tendsto b hb)).norm
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop M₁] with M₂ h12
    have hdiff : iteratedDeriv b (tailLogSum α f N₀ M₁) 1 -
        iteratedDeriv b (tailLogSum α f N₀ M₂) 1 =
        -iteratedDeriv b (tailLogSum α f M₁ M₂) 1 := by
      rw [iteratedDeriv_tailLogSum_add hk hmul hf hα hN₀_min h01 h12 b h1_re]; ring
    rw [hdiff, norm_neg]
    exact hstep (hb.trans (Nat.le_succ N)) h01 h12
  have hL_norm : ∀ b ≤ N, ‖L_inf b‖ ≤ M_tail := by
    intro b hb
    have h0 : iteratedDeriv b (tailLogSum α f N₀ N₀) 1 = 0 := by
      have heq : tailLogSum α f N₀ N₀ = fun _ ↦ 0 := by ext z; rw [tailLogSum_def]; simp
      rw [heq]; exact iteratedDeriv_const_zero
    have h1 := hL_rate hb le_rfl
    rw [h0, zero_sub, norm_neg] at h1
    refine h1.trans ?_
    have hbN : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb
    have hlog_ge1 : (1 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (A₀ - (b : ℝ) - 1) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have hN0_le1 : (N₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN₀_ge1) (by norm_num)
    have hdiv : K_ab / (Real.log (N₀ : ℝ)) ^ (A₀ - (b : ℝ) - 1) ≤ K_ab :=
      div_le_self (by positivity) hlog_ge1
    have hmul_r : K_rem * (N₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ K_rem := by
      simpa using mul_le_mul_of_nonneg_left hN0_le1 (by positivity : 0 ≤ K_rem)
    have h1le : (1 : ℝ) ≤ Real.exp 1 + (2 : ℝ) ^ A₀ := by
      have hexp : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2A : (0 : ℝ) ≤ (2 : ℝ) ^ A₀ := by positivity
      linarith
    have hKab_le : K_ab ≤ K_ab * (Real.exp 1 + (2 : ℝ) ^ A₀) := by
      simpa using mul_le_mul_of_nonneg_left h1le (by positivity : 0 ≤ K_ab)
    dsimp only [M_tail]
    linarith [show (0 : ℝ) ≤ K_rem by positivity]
  exact ⟨L_inf, hL_tendsto, hL_rate, hL_norm⟩

/-- Part A helper: uniform derivative bound on `tailLogSum α f N₀ ⌊X⌋₊` on `closedBall 1 δ`. -/
private lemma tailLogSum_ball_deriv_bound {k C₀ A₀ B₁ X V δ : ℝ} (hk : 0 < k) (hC₀ : 0 < C₀)
    (hB₁ : 0 < B₁) (N : ℕ) (hA₀ : 2 * (C₀ + (N : ℝ) + 1) + 10 ≤ A₀)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {N₀ : ℕ} (hN₀_min : ⌊pMin k⌋₊ ≤ N₀) (hN₀_ge1 : 1 ≤ N₀)
    (hlogN₀ : (2 : ℝ) ≤ Real.log (N₀ : ℝ))
    (hE_nat : ∀ n : ℕ, N₀ ≤ n →
      ‖∑ p ∈ Nat.primesLE n,
          ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ)‖ ≤
        B₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A₀)
    (hδ_pos : 0 < δ) (h4δ : 4 * δ ≤ 1 / 4) (hlogX4 : 4 ≤ Real.log X)
    (hV_ge4 : 4 ≤ V) (hX_ge4 : 4 ≤ X) (hN₀_le_V : N₀ ≤ ⌊V⌋₊) (hV_le_NX : ⌊V⌋₊ ≤ ⌊X⌋₊)
    (hlogV_fl : (Real.log X) ^ (1 / 2 : ℝ) / 2 ≤ Real.log (⌊V⌋₊ : ℝ))
    (hV_rpow_δ : V ^ δ = Real.exp 1) (hX_rpow_δ : X ^ δ = (Real.log X) ^ C₀)
    {s : ℂ} (hs : s ∈ Metric.closedBall (1 : ℂ) δ) {b : ℕ} (hb : b ≤ N + 1) :
    let K_ab := B₁ * (1 + (2 : ℝ) ^ (N + 1) + (2 : ℝ) ^ (N + 1) * ((N + 1 : ℝ) + 3))
    let K_rem := ((N + 1).factorial : ℝ) * (8 : ℝ) ^ (N + 1) * (24 * (2 * k + 1) ^ 2)
    ‖iteratedDeriv b (tailLogSum α f N₀ ⌊X⌋₊) s‖ ≤
      1 + K_ab * (Real.exp 1 + (2 : ℝ) ^ A₀) + 2 * K_rem := by
  intro K_ab K_rem
  have hdist : ‖s - 1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hs_re_ge : 1 - δ ≤ s.re := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hdist)).1
    rw [Complex.sub_re, Complex.one_re] at hre; linarith
  have hs34 : (3 / 4 : ℝ) ≤ s.re := by linarith
  have hs_norm : ‖s‖ ≤ 2 := by
    have h1 : ‖s‖ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (s - 1) 1
    rw [norm_one] at h1; linarith
  have hA₀_b : (b : ℝ) + 2 ≤ A₀ := by
    have : (b : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hb
    linarith
  have hmax_le : max 0 (1 - s.re) ≤ δ := max_le hδ_pos.le (by linarith)
  have hK_ab_le : B₁ * (1 + (2 : ℝ) ^ b + (2 : ℝ) ^ b * ((b : ℝ) + 1 + ‖s‖)) ≤ K_ab := by
    have hpow2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hb
    have hb_le : (b : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hb
    have hmul2 : (2 : ℝ) ^ b * ((b : ℝ) + 1 + ‖s‖) ≤ (2 : ℝ) ^ (N + 1) * ((N + 1 : ℝ) + 3) :=
      mul_le_mul hpow2 (by linarith) (by positivity) (by positivity)
    dsimp only [K_ab]
    exact mul_le_mul_of_nonneg_left (by linarith) hB₁.le
  have hK_rem_le : (b.factorial : ℝ) * (8 : ℝ) ^ b * (24 * (2 * k + 1) ^ 2) ≤ K_rem := by
    have hfac : (b.factorial : ℝ) ≤ ((N + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hb
    have hpow8 : (8 : ℝ) ^ b ≤ (8 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hb
    dsimp only [K_rem]; gcongr
  have hV_pos : 0 < V := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogV_pos : 0 < Real.log (⌊V⌋₊ : ℝ) := by
    have h1 : 0 < (Real.log X) ^ (1 / 2 : ℝ) / 2 := by positivity
    linarith
  -- Piece 1: `(N₀, ⌊V⌋₊]`
  have hp1 : ‖iteratedDeriv b (tailLogSum α f N₀ ⌊V⌋₊) s‖ ≤ K_ab * Real.exp 1 + K_rem := by
    have hbd := norm_iteratedDeriv_tailLogSum_le hk hB₁.le hA₀_b hmul hf hα hN₀_min
      hN₀_le_V (fun n hn1 _ ↦ hE_nat n hn1) hs34
    refine hbd.trans (add_le_add ?_ ?_)
    · have hnum : (⌊V⌋₊ : ℝ) ^ max 0 (1 - s.re) ≤ Real.exp 1 := by
        calc (⌊V⌋₊ : ℝ) ^ max 0 (1 - s.re)
          _ ≤ V ^ max 0 (1 - s.re) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hV_pos.le) (le_max_left _ _)
          _ ≤ V ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith) hmax_le
          _ = Real.exp 1 := hV_rpow_δ
      have hden : (1 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (A₀ - (b : ℝ) - 1) :=
        Real.one_le_rpow (by linarith) (by linarith)
      calc B₁ * (1 + (2 : ℝ) ^ b + (2 : ℝ) ^ b * ((b : ℝ) + 1 + ‖s‖)) *
            (⌊V⌋₊ : ℝ) ^ max 0 (1 - s.re) / (Real.log (N₀ : ℝ)) ^ (A₀ - (b : ℝ) - 1)
        _ ≤ B₁ * (1 + (2 : ℝ) ^ b + (2 : ℝ) ^ b * ((b : ℝ) + 1 + ‖s‖)) *
              (⌊V⌋₊ : ℝ) ^ max 0 (1 - s.re) := div_le_self (by positivity) hden
        _ ≤ K_ab * Real.exp 1 := mul_le_mul hK_ab_le hnum (by positivity) (by positivity)
    · have hN0_le1 : (N₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN₀_ge1) (by norm_num)
      calc (b.factorial : ℝ) * 8 ^ b * (24 * (2 * k + 1) ^ 2) * (N₀ : ℝ) ^ (-(1 / 4 : ℝ))
        _ ≤ K_rem * 1 := mul_le_mul hK_rem_le hN0_le1 (by positivity) (by positivity)
        _ = K_rem := mul_one _
  -- Piece 2: `(⌊V⌋₊, ⌊X⌋₊]`
  have hp2 : ‖iteratedDeriv b (tailLogSum α f ⌊V⌋₊ ⌊X⌋₊) s‖ ≤ K_ab * (2 : ℝ) ^ A₀ + K_rem := by
    have hbd := norm_iteratedDeriv_tailLogSum_le hk hB₁.le hA₀_b hmul hf hα
      (hN₀_min.trans hN₀_le_V) hV_le_NX (fun n hn1 _ ↦ hE_nat n (hN₀_le_V.trans hn1)) hs34
    refine hbd.trans (add_le_add ?_ ?_)
    · have hnum : (⌊X⌋₊ : ℝ) ^ max 0 (1 - s.re) ≤ (Real.log X) ^ C₀ := by
        calc (⌊X⌋₊ : ℝ) ^ max 0 (1 - s.re)
          _ ≤ X ^ max 0 (1 - s.re) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hX_pos.le) (le_max_left _ _)
          _ ≤ X ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith) hmax_le
          _ = (Real.log X) ^ C₀ := hX_rpow_δ
      have hden : (Real.log X) ^ C₀ / (2 : ℝ) ^ A₀ ≤
          (Real.log (⌊V⌋₊ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
        have hexp_ge : C₀ ≤ (A₀ - (b : ℝ) - 1) / 2 := by
          have : (b : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hb
          linarith
        have h2le : (2 : ℝ) ^ (A₀ - (b : ℝ) - 1) ≤ (2 : ℝ) ^ A₀ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc (Real.log X) ^ C₀ / (2 : ℝ) ^ A₀
          _ ≤ (Real.log X) ^ ((A₀ - (b : ℝ) - 1) / 2) / (2 : ℝ) ^ (A₀ - (b : ℝ) - 1) :=
              div_le_div₀ (by positivity)
                (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge) (by positivity) h2le
          _ = ((Real.log X) ^ (1 / 2 : ℝ) / 2) ^ (A₀ - (b : ℝ) - 1) := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by linarith)]
              congr 2; ring
          _ ≤ (Real.log (⌊V⌋₊ : ℝ)) ^ (A₀ - (b : ℝ) - 1) :=
              Real.rpow_le_rpow (by positivity) hlogV_fl (by linarith)
      have hquot : (⌊X⌋₊ : ℝ) ^ max 0 (1 - s.re) /
            (Real.log (⌊V⌋₊ : ℝ)) ^ (A₀ - (b : ℝ) - 1) ≤ (2 : ℝ) ^ A₀ := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogV_pos _)]
        have h1 := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ A₀)
        rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ A₀ ≠ 0)] at h1
        exact hnum.trans h1
      rw [mul_div_assoc]
      exact mul_le_mul hK_ab_le hquot (by positivity) (by positivity)
    · have hV_ge1 : (1 : ℝ) ≤ (⌊V⌋₊ : ℝ) := by exact_mod_cast (hN₀_ge1.trans hN₀_le_V)
      have hV_le1 : (⌊V⌋₊ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hV_ge1 (by norm_num)
      calc (b.factorial : ℝ) * 8 ^ b * (24 * (2 * k + 1) ^ 2) * (⌊V⌋₊ : ℝ) ^ (-(1 / 4 : ℝ))
        _ ≤ K_rem * 1 := mul_le_mul hK_rem_le hV_le1 (by positivity) (by positivity)
        _ = K_rem := mul_one _
  rw [iteratedDeriv_tailLogSum_add hk hmul hf hα hN₀_min hN₀_le_V hV_le_NX b (by linarith)]
  have hsum := (norm_add_le _ _).trans (add_le_add hp1 hp2)
  linarith

/-- Part D helper: vertical strip bound on `eulerProdSmall α f ⌊X⌋₊`. -/
private lemma eulerProdSmall_strip_bound {k C₀ B A₀ B₁ C_M C_sm Q X V δ : ℝ}
    (hk : 0 < k) (hC₀ : 0 < C₀) (hB : 1 ≤ B) (hB₁ : 0 < B₁) (hCsm : 0 < C_sm) (hQ : 2 < Q)
    (hA₀ : 2 * (B + C₀) + 10 ≤ A₀)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    (hCM : ∀ x : ℝ, 3 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ - Real.log (Real.log x)| ≤ C_M)
    (hsm0 : ∀ s : ℂ, 1 - 1 / (2 * Real.log (qEff k Q)) ≤ s.re →
      ‖eulerProdSmall α f ⌊qEff k Q⌋₊ s‖ ≤ C_sm * (Real.log Q) ^ (2 * k))
    (hE_nat : ∀ n : ℕ, ⌊qEff k Q⌋₊ ≤ n →
      ‖∑ p ∈ Nat.primesLE n,
          ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ)‖ ≤
        B₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A₀)
    (hδ_pos : 0 < δ) (h4δ : 4 * δ ≤ 1 / 4)
    (hδ_Qeff : δ ≤ 1 / (2 * Real.log (qEff k Q)))
    (hlogX4 : 4 ≤ Real.log X) (hV_ge4 : 4 ≤ V) (hV_le_X : V ≤ X)
    (hQeff_le_V : qEff k Q ≤ V)
    (hlogV_fl : (Real.log X) ^ (1 / 2 : ℝ) / 2 ≤ Real.log (⌊V⌋₊ : ℝ))
    (hV_rpow_δ : V ^ δ = Real.exp 1) (hX_rpow_δ : X ^ δ = (Real.log X) ^ C₀)
    {s : ℂ} (hs : s ∈ Set.Icc (1 - δ) 2 ×ℂ Set.Icc (-((Real.log X) ^ B)) ((Real.log X) ^ B)) :
    let C_mid := Real.exp (2 * k * Real.exp 1 * C_M + 24 * (2 * k + 1) ^ 2)
    let C_far := B₁ * 8 * (2 : ℝ) ^ A₀ + 24 * (2 * k + 1) ^ 2
    ‖eulerProdSmall α f ⌊X⌋₊ s‖ ≤
      C_sm * C_mid * Real.exp C_far * (Real.log Q) ^ (2 * k) *
        (Real.log X) ^ (2 * Real.exp 1 * k) := by
  intro C_mid C_far
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (one_lt_two.trans hQ)
  let N₀ : ℕ := ⌊qEff k Q⌋₊
  set T : ℝ := (Real.log X) ^ B
  have hN₀_min : ⌊pMin k⌋₊ ≤ N₀ := Nat.floor_mono (pMin_le_qEff k Q)
  have hN₀_ge4 : (4 : ℝ) ≤ qEff k Q := by
    have : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact this.trans ((pMin_ge_exp4 k).trans (pMin_le_qEff k Q))
  have hN₀_ge1 : 1 ≤ N₀ := Nat.le_floor (by norm_cast; linarith)
  have hN₀_le_V : N₀ ≤ ⌊V⌋₊ := Nat.floor_mono hQeff_le_V
  have hV_le_NX : ⌊V⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hV_le_X
  have hN₀_le_NX : N₀ ≤ ⌊X⌋₊ := hN₀_le_V.trans hV_le_NX
  have hV_pos : 0 < V := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogV_fl_pos : 0 < Real.log (⌊V⌋₊ : ℝ) := by
    have h1 : 0 < (Real.log X) ^ (1 / 2 : ℝ) / 2 := by positivity
    linarith
  have hs_re1 : 1 - δ ≤ s.re := hs.1.1
  have hs_re2 : s.re ≤ 2 := hs.1.2
  have hs_im : |s.im| ≤ T := abs_le.mpr hs.2
  have hs34 : (3 / 4 : ℝ) ≤ s.re := by linarith
  have hs_Qeff : 1 - 1 / (2 * Real.log (qEff k Q)) ≤ s.re := by linarith
  rw [eulerProdSmall_eq_mul_tail α f hN₀_le_NX s,
    eulerProdTail_eq_exp_tailLogSum hk hmul hf hα hN₀_min (by linarith),
    tailLogSum_split hN₀_le_V hV_le_NX s, Complex.exp_add, norm_mul, norm_mul]
  have hf1 : ‖eulerProdSmall α f N₀ s‖ ≤ C_sm * (Real.log Q) ^ (2 * k) := hsm0 s hs_Qeff
  -- Factor 2: `N₀ < p ≤ ⌊V⌋₊`
  have hf2 : ‖Complex.exp (tailLogSum α f N₀ ⌊V⌋₊ s)‖ ≤
      C_mid * (Real.log X) ^ (2 * Real.exp 1 * k) := by
    rw [Complex.norm_exp]
    have hre_le : (tailLogSum α f N₀ ⌊V⌋₊ s).re ≤
        2 * k * Real.exp 1 * (Real.log (Real.log X) + C_M) + 24 * (2 * k + 1) ^ 2 := by
      have htri : (tailLogSum α f N₀ ⌊V⌋₊ s).re ≤
          ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀,
            (2 * k * (p : ℝ) ^ (-s.re) + 6 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(5 / 4 : ℝ))) := by
        rw [tailLogSum_def, Complex.re_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_mem := (Finset.mem_sdiff.mp hp).1
        have hp_not := (Finset.mem_sdiff.mp hp).2
        have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
        have hp_gt : N₀ < p := by
          by_contra hle; exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hp_prime⟩)
        have hp_real_gt : pMin k < (p : ℝ) :=
          (Nat.lt_floor_add_one (pMin k)).trans_le (by exact_mod_cast (hN₀_min.trans_lt hp_gt))
        have hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ) := by linarith [pMin_ge_sq k]
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
        have hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 4 := by
          have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hp_one (by linarith)
          have hsqrt : 4 * (2 * k + 1) ≤ Real.sqrt (p : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (2 * k + 1))]
            exact Real.sqrt_le_sqrt hp_large
          have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (p : ℝ))⁻¹ := by
            rw [Real.rpow_neg hp_pos.le, Real.sqrt_eq_rpow]
          have h3 : (2 * k + 1) * (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 4 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hp_pos)]; linarith
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h2 ▸ h3)
        refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
          have hg_bd : ‖ArithmeticFunction.selbergDelangeCofactor α f p‖ ≤ 2 * k := by
            have := norm_selbergDelangeCofactor_le_divisorPow hk hf hα p
            rwa [ArithmeticFunction.divisorPow_prime _ hp_prime] at this
          exact mul_le_mul_of_nonneg_right hg_bd (by positivity)
        · exact (norm_localCofactorLogRem_le hk hmul hf hα hp_prime (by linarith) hsmall).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hp_one (by linarith)) (by positivity))
      have hp_le_e : ∀ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀,
          (p : ℝ) ^ (-s.re) ≤ Real.exp 1 * (p : ℝ)⁻¹ := by
        intro p hp
        have hp_mem := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.2.pos
        have hp_leV : (p : ℝ) ≤ V := (Nat.cast_le.mpr hp_mem.1).trans (Nat.floor_le hV_pos.le)
        have hp_pow : (p : ℝ) ^ (1 - s.re) ≤ Real.exp 1 := by
          calc (p : ℝ) ^ (1 - s.re)
            _ ≤ (p : ℝ) ^ δ :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_mem.2.one_le) (by linarith)
            _ ≤ V ^ δ := Real.rpow_le_rpow hp_pos.le hp_leV hδ_pos.le
            _ = Real.exp 1 := hV_rpow_δ
        have heq : (p : ℝ) ^ (-s.re) = (p : ℝ) ^ (1 - s.re) * (p : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]; congr 1; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hp_pow (by positivity)
      have hsum_inv : ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀, (p : ℝ)⁻¹ ≤
          Real.log (Real.log X) + C_M := by
        have h1 : ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀, (p : ℝ)⁻¹ ≤
            ∑ p ∈ Nat.primesLE ⌊V⌋₊, (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
        have h2 := (abs_le.mp (hCM V (by linarith))).2
        have hlogV_pos : 0 < Real.log V := Real.log_pos (by linarith)
        have hll : Real.log (Real.log V) ≤ Real.log (Real.log X) :=
          Real.log_le_log hlogV_pos (Real.log_le_log hV_pos hV_le_X)
        linarith
      have hsum_54 : ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀, (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 := by
        have h1 := sum_primes_sdiff_rpow_neg_five_fourths_le (N₂ := ⌊V⌋₊) hN₀_ge1
        have h2 : (N₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN₀_ge1) (by norm_num)
        linarith
      refine htri.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsum1 : ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀, (p : ℝ) ^ (-s.re) ≤
          Real.exp 1 * (Real.log (Real.log X) + C_M) := by
        calc ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀, (p : ℝ) ^ (-s.re)
          _ ≤ ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀, Real.exp 1 * (p : ℝ)⁻¹ :=
              Finset.sum_le_sum hp_le_e
          _ = Real.exp 1 * ∑ p ∈ Nat.primesLE ⌊V⌋₊ \ Nat.primesLE N₀, (p : ℝ)⁻¹ := by
              rw [← Finset.mul_sum]
          _ ≤ Real.exp 1 * (Real.log (Real.log X) + C_M) :=
              mul_le_mul_of_nonneg_left hsum_inv (Real.exp_pos 1).le
      have hp1 := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℝ) ≤ 2 * k)
      have hp2 := mul_le_mul_of_nonneg_left hsum_54
        (by positivity : (0 : ℝ) ≤ 6 * (2 * k + 1) ^ 2)
      linarith
    calc Real.exp (tailLogSum α f N₀ ⌊V⌋₊ s).re
      _ ≤ Real.exp (2 * k * Real.exp 1 * (Real.log (Real.log X) + C_M) + 24 * (2 * k + 1) ^ 2) :=
          Real.exp_le_exp.mpr hre_le
      _ = C_mid * Real.exp (Real.log (Real.log X) * (2 * Real.exp 1 * k)) := by
          dsimp only [C_mid]; rw [← Real.exp_add]; congr 1; ring
      _ = C_mid * (Real.log X) ^ (2 * Real.exp 1 * k) := by
          rw [Real.rpow_def_of_pos (by linarith)]
  -- Factor 3: `⌊V⌋₊ < p ≤ ⌊X⌋₊`
  have hf3 : ‖Complex.exp (tailLogSum α f ⌊V⌋₊ ⌊X⌋₊ s)‖ ≤ Real.exp C_far := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    have hbd := norm_iteratedDeriv_tailLogSum_le hk hB₁.le (b := 0) (by push_cast; linarith)
      hmul hf hα (hN₀_min.trans hN₀_le_V) hV_le_NX
      (fun n hn1 _ ↦ hE_nat n (hN₀_le_V.trans hn1)) hs34
    simp only [iteratedDeriv_zero, pow_zero, Nat.cast_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, one_mul, sub_zero] at hbd
    refine hbd.trans (add_le_add ?_ ?_)
    · have hT_ge4 : 4 ≤ T := by
        dsimp only [T]
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
          _ ≤ (Real.log X) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogX4 zero_le_one
          _ ≤ (Real.log X) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
      have hs_norm : ‖s‖ ≤ 2 * T := by
        have h1 := Complex.norm_le_abs_re_add_abs_im s
        have hre_abs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hfac_s : B₁ * (1 + 1 + (1 + ‖s‖)) ≤ B₁ * 8 * T := by
        have : 1 + 1 + (1 + ‖s‖) ≤ 8 * T := by linarith
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left this hB₁.le
      have hnum : (⌊X⌋₊ : ℝ) ^ max 0 (1 - s.re) ≤ (Real.log X) ^ C₀ := by
        calc (⌊X⌋₊ : ℝ) ^ max 0 (1 - s.re)
          _ ≤ X ^ max 0 (1 - s.re) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hX_pos.le) (le_max_left _ _)
          _ ≤ X ^ δ :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (max_le hδ_pos.le (by linarith))
          _ = (Real.log X) ^ C₀ := hX_rpow_δ
      have hden : T * (Real.log X) ^ C₀ / (2 : ℝ) ^ A₀ ≤
          (Real.log (⌊V⌋₊ : ℝ)) ^ (A₀ - 1) := by
        have hexp_ge : B + C₀ ≤ (A₀ - 1) / 2 := by linarith
        have h2le : (2 : ℝ) ^ (A₀ - 1) ≤ (2 : ℝ) ^ A₀ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc T * (Real.log X) ^ C₀ / (2 : ℝ) ^ A₀
          _ = (Real.log X) ^ (B + C₀) / (2 : ℝ) ^ A₀ := by
              dsimp only [T]; rw [← Real.rpow_add (by linarith)]
          _ ≤ (Real.log X) ^ ((A₀ - 1) / 2) / (2 : ℝ) ^ (A₀ - 1) :=
              div_le_div₀ (by positivity)
                (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge) (by positivity) h2le
          _ = ((Real.log X) ^ (1 / 2 : ℝ) / 2) ^ (A₀ - 1) := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by linarith)]
              congr 2; ring
          _ ≤ (Real.log (⌊V⌋₊ : ℝ)) ^ (A₀ - 1) :=
              Real.rpow_le_rpow (by positivity) hlogV_fl (by linarith)
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogV_fl_pos _)]
      calc B₁ * (1 + 1 + (1 + ‖s‖)) * (⌊X⌋₊ : ℝ) ^ max 0 (1 - s.re)
        _ ≤ (B₁ * 8 * T) * (Real.log X) ^ C₀ :=
            mul_le_mul hfac_s hnum (by positivity) (by positivity)
        _ = B₁ * 8 * (2 : ℝ) ^ A₀ * (T * (Real.log X) ^ C₀ / (2 : ℝ) ^ A₀) := by
            field_simp [show (2 : ℝ) ^ A₀ ≠ 0 by positivity]
        _ ≤ B₁ * 8 * (2 : ℝ) ^ A₀ * (Real.log (⌊V⌋₊ : ℝ)) ^ (A₀ - 1) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    · have hV_ge1 : (1 : ℝ) ≤ (⌊V⌋₊ : ℝ) := by exact_mod_cast (hN₀_ge1.trans hN₀_le_V)
      have hV_le1 : (⌊V⌋₊ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hV_ge1 (by norm_num)
      simpa using mul_le_mul_of_nonneg_left hV_le1 (by positivity : (0 : ℝ) ≤ 24 * (2 * k + 1) ^ 2)
  rw [← mul_assoc]
  calc ‖eulerProdSmall α f N₀ s‖ * ‖Complex.exp (tailLogSum α f N₀ ⌊V⌋₊ s)‖ *
        ‖Complex.exp (tailLogSum α f ⌊V⌋₊ ⌊X⌋₊ s)‖
    _ ≤ (C_sm * (Real.log Q) ^ (2 * k)) * (C_mid * (Real.log X) ^ (2 * Real.exp 1 * k)) *
        Real.exp C_far :=
        mul_le_mul (mul_le_mul hf1 hf2 (norm_nonneg _) (by positivity)) hf3
          (norm_nonneg _) (by positivity)
    _ = C_sm * C_mid * Real.exp C_far * (Real.log Q) ^ (2 * k) *
          (Real.log X) ^ (2 * Real.exp 1 * k) := by ring

/-- Part E helper: Taylor coefficient approximation bound at $s = 1$. -/
private lemma hTrunc_diff_limit_bound {k A₀ Q X C_sm C_expv C_expl C_z M_tail K_ab K_rem : ℝ}
    (hk : 0 < k) (hQ : 2 < Q) (N : ℕ) (hA₀ : (N : ℝ) + 4 ≤ A₀)
    (hCsm : 0 < C_sm) (hCexpv : 0 < C_expv) (hCexpl : 0 < C_expl) (hCz : 0 < C_z)
    (hMtail : 1 ≤ M_tail) (hKab_nn : 0 ≤ K_ab) (hKrem_nn : 0 ≤ K_rem)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) (hα : ‖α‖ ≤ k)
    {L_inf : ℕ → ℂ} {j : ℕ} (hj : j ≤ N)
    (hlogX4 : 4 ≤ Real.log X) (hX_ge4 : 4 ≤ X) (hN₀_le_NX : ⌊qEff k Q⌋₊ ≤ ⌊X⌋₊)
    (hXpow : (Real.log X) ^ A₀ / X ^ (1 / 4 : ℝ) < 1 / 2)
    (hsm : ∀ i ≤ N + 1,
      ‖iteratedDeriv i (eulerProdSmall α f ⌊qEff k Q⌋₊) 1‖ ≤
        C_sm * (Real.log Q) ^ (2 * k + (i : ℝ)))
    (hexpv : ∀ l ≤ N + 1, ∀ (u : ℕ → ℂ), (∀ i ≤ l, ‖u i‖ ≤ M_tail) →
      ‖expDerivSeq u l‖ ≤ C_expv * M_tail ^ l)
    (hexpl : ∀ l ≤ N + 1, ∀ (u v : ℕ → ℂ) (ε_X : ℝ), 0 ≤ ε_X →
      (∀ i ≤ l, ‖u i‖ ≤ M_tail ∧ ‖v i‖ ≤ M_tail ∧ ‖u i - v i‖ ≤ ε_X) →
      ‖expDerivSeq u l - expDerivSeq v l‖ ≤ C_expl * M_tail ^ l * ε_X)
    (hz0_anal : AnalyticAt ℂ (zetaFactor α 0) 1)
    (hz0_bd : ∀ l ≤ N + 1, ‖iteratedDeriv l (zetaFactor α 0) 1‖ ≤ C_z)
    (htail1 : ∀ b ≤ N + 1, ‖iteratedDeriv b (tailLogSum α f ⌊qEff k Q⌋₊ ⌊X⌋₊) 1‖ ≤ M_tail)
    (hL_norm : ∀ b ≤ N, ‖L_inf b‖ ≤ M_tail)
    (hL_rate : ∀ b ≤ N,
      ‖iteratedDeriv b (tailLogSum α f ⌊qEff k Q⌋₊ ⌊X⌋₊) 1 - L_inf b‖ ≤
        K_ab / (Real.log (⌊X⌋₊ : ℝ)) ^ (A₀ - (b : ℝ) - 1) +
          K_rem * (⌊X⌋₊ : ℝ) ^ (-(1 / 4 : ℝ))) :
    let N₀ := ⌊qEff k Q⌋₊
    let L_log2 := max (1 : ℝ) (Real.log 2)⁻¹
    let K_rate := K_ab * (2 : ℝ) ^ A₀ + 2 * K_rem
    let C_Gdiff := (2 : ℝ) ^ (N + 1) * C_sm * L_log2 ^ (N + 1) *
      ((C_expl * M_tail ^ (N + 1) + C_expv * M_tail ^ (N + 1)) * Real.exp M_tail * K_rate)
    let C_diff := (2 : ℝ) ^ (N + 1) * C_Gdiff * C_z * L_log2 ^ (N + 1)
    let G_inf_deriv : ℕ → ℂ := fun a ↦
      ∑ i ∈ Finset.range (a + 1),
        (a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
          (expDerivSeq L_inf (a - i) * Complex.exp (L_inf 0))
    let c_j : ℂ :=
      (∑ a ∈ Finset.range (j + 1),
        (j.choose a : ℂ) * G_inf_deriv a * iteratedDeriv (j - a) (zetaFactor α 0) 1) /
          (j.factorial : ℂ)
    ‖iteratedDeriv j (hTrunc α f 0 X) 1 / (j.factorial : ℂ) - c_j‖ ≤
      C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
  intro N₀ L_log2 K_rate C_Gdiff C_diff G_inf_deriv c_j
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (one_lt_two.trans hQ)
  have hLlog2_ge1 : 1 ≤ L_log2 := le_max_left _ _
  have hN₀_min : ⌊pMin k⌋₊ ≤ N₀ := Nat.floor_mono (pMin_le_qEff k Q)
  have hX_pos : 0 < X := by linarith
  have hMtail_pos : 0 < M_tail := lt_of_lt_of_le zero_lt_one hMtail
  have hKrate_nn : 0 ≤ K_rate := by positivity
  have hCGdiff_nn : 0 ≤ C_Gdiff := by positivity
  let U_half : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  have hU_half_open : IsOpen U_half := isOpen_lt continuous_const Complex.continuous_re
  have h1_mem : (1 : ℂ) ∈ U_half := by simp [U_half]; norm_num
  have hpow_X : (⌊X⌋₊ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
    have hX_inv : X ^ (-(1 / 4 : ℝ)) ≤ 1 / (Real.log X) ^ A₀ := by
      rw [Real.rpow_neg hX_pos.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hXpow
      have hXq_pos : 0 < X ^ (1 / 4 : ℝ) := by positivity
      linarith
    have hfl_ge : X / 2 ≤ (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
    have hfl_rpow : (⌊X⌋₊ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * X ^ (-(1 / 4 : ℝ)) := by
      calc (⌊X⌋₊ : ℝ) ^ (-(1 / 4 : ℝ))
        _ ≤ (X / 2) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hfl_ge (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hX_pos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
        _ ≤ 2 * X ^ (-(1 / 4 : ℝ)) := by
            have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h24
            exact mul_le_mul_of_nonneg_right h24 (by positivity)
    have hlog_mono : (Real.log X) ^ (A₀ - (j : ℝ) - 1) ≤ (Real.log X) ^ A₀ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    calc (⌊X⌋₊ : ℝ) ^ (-(1 / 4 : ℝ))
      _ ≤ 2 * (1 / (Real.log X) ^ A₀) :=
          hfl_rpow.trans (mul_le_mul_of_nonneg_left hX_inv (by norm_num))
      _ = 2 / (Real.log X) ^ A₀ := by ring
      _ ≤ 2 / (Real.log X) ^ (A₀ - (j : ℝ) - 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_mono
  have hL_diff_X : ∀ b ≤ j,
      ‖iteratedDeriv b (tailLogSum α f N₀ ⌊X⌋₊) 1 - L_inf b‖ ≤
        K_rate / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
    intro b hb
    have h1 := hL_rate b (hb.trans hj)
    have hden : (Real.log X) ^ (A₀ - (j : ℝ) - 1) / (2 : ℝ) ^ A₀ ≤
        (Real.log (⌊X⌋₊ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
      have hbj_nat : (b : ℝ) ≤ (j : ℝ) := by exact_mod_cast hb
      have hbN_nat : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hb.trans hj)
      have hbj : A₀ - (j : ℝ) - 1 ≤ A₀ - (b : ℝ) - 1 := by linarith
      have h2le : (2 : ℝ) ^ (A₀ - (b : ℝ) - 1) ≤ (2 : ℝ) ^ A₀ :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (Real.log X) ^ (A₀ - (j : ℝ) - 1) / (2 : ℝ) ^ A₀
        _ ≤ (Real.log X) ^ (A₀ - (b : ℝ) - 1) / (2 : ℝ) ^ (A₀ - (b : ℝ) - 1) :=
            div_le_div₀ (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hbj) (by positivity) h2le
        _ = (Real.log X / 2) ^ (A₀ - (b : ℝ) - 1) := by
            rw [Real.div_rpow (by linarith) (by norm_num)]
        _ ≤ (Real.log (⌊X⌋₊ : ℝ)) ^ (A₀ - (b : ℝ) - 1) :=
            Real.rpow_le_rpow (by positivity) (log_floor_ge_half_log hX_ge4) (by linarith)
    have hpart1 : K_ab / (Real.log (⌊X⌋₊ : ℝ)) ^ (A₀ - (b : ℝ) - 1) ≤
        K_ab * (2 : ℝ) ^ A₀ / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
      have hlogfl_pos : 0 < Real.log (⌊X⌋₊ : ℝ) := by linarith [log_floor_ge_half_log hX_ge4]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogfl_pos _) (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ K_ab * (2 : ℝ) ^ A₀)
      have hcancel : K_ab * (2 : ℝ) ^ A₀ * ((Real.log X) ^ (A₀ - (j : ℝ) - 1) / (2 : ℝ) ^ A₀) =
          K_ab * (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
        field_simp [show (2 : ℝ) ^ A₀ ≠ 0 by positivity]
      linarith
    have hpart2 : K_rem * (⌊X⌋₊ : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        2 * K_rem / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
      calc K_rem * (⌊X⌋₊ : ℝ) ^ (-(1 / 4 : ℝ))
        _ ≤ K_rem * (2 / (Real.log X) ^ (A₀ - (j : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hpow_X hKrem_nn
        _ = 2 * K_rem / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by ring
    have hsum := h1.trans (add_le_add hpart1 hpart2)
    dsimp only [K_rate]; rw [add_div]; linarith
  -- Bound `‖iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 - G_inf_deriv a‖` for `a ≤ j`
  have hG_diff : ∀ a ≤ j,
      ‖iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 - G_inf_deriv a‖ ≤
        C_Gdiff * (Real.log Q) ^ (2 * k + (a : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
    intro a ha
    let U_strip : Set ℂ := {z : ℂ | (5 / 8 : ℝ) < z.re}
    have hUs_open : IsOpen U_strip := isOpen_lt continuous_const Complex.continuous_re
    have h1_Us : (1 : ℂ) ∈ U_strip := by change (5 / 8 : ℝ) < (1 : ℂ).re; simp; norm_num
    have hUs_sub : U_strip ⊆ U_half := fun z hz ↦ by
      change (1 / 2 : ℝ) < z.re; change (5 / 8 : ℝ) < z.re at hz; linarith
    have hev : eulerProdSmall α f ⌊X⌋₊ =ᶠ[𝓝 (1 : ℂ)]
        (eulerProdSmall α f N₀) * (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) := by
      filter_upwards [hUs_open.mem_nhds h1_Us] with z hz
      change eulerProdSmall α f ⌊X⌋₊ z =
        eulerProdSmall α f N₀ z * Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)
      rw [eulerProdSmall_eq_mul_tail α f hN₀_le_NX z,
        eulerProdTail_eq_exp_tailLogSum hk hmul hf hα hN₀_min (le_of_lt hz)]
    rw [hev.iteratedDeriv_eq a]
    have hcd1 : ContDiffAt ℂ (a : WithTop ℕ∞) (eulerProdSmall α f N₀) 1 :=
      ((((differentiableOn_eulerProdSmall hk hf hα N₀).mono hUs_sub).contDiffOn hUs_open).contDiffAt
        (hUs_open.mem_nhds h1_Us)).of_le le_top
    have hL_diff : DifferentiableOn ℂ (tailLogSum α f N₀ ⌊X⌋₊) U_strip :=
      (differentiableOn_tailLogSum hk hmul hf hα hN₀_min).mono hUs_sub
    have hcd2 : ContDiffAt ℂ (a : WithTop ℕ∞)
        (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) 1 :=
      ((Complex.contDiff_exp.comp_contDiffOn (hL_diff.contDiffOn hUs_open)).contDiffAt
        (hUs_open.mem_nhds h1_Us)).of_le le_top
    rw [iteratedDeriv_mul hcd1 hcd2]
    dsimp only [G_inf_deriv]
    rw [← Finset.sum_sub_distrib]
    let ε_X : ℝ := K_rate / (Real.log X) ^ (A₀ - (j : ℝ) - 1)
    have hεX_nn : 0 ≤ ε_X := by positivity
    calc ‖∑ i ∈ Finset.range (a + 1),
            ((a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
                iteratedDeriv (a - i) (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) 1 -
             (a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
                (expDerivSeq L_inf (a - i) * Complex.exp (L_inf 0)))‖
      _ ≤ ∑ i ∈ Finset.range (a + 1),
            ‖(a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
                iteratedDeriv (a - i) (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) 1 -
             (a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
                (expDerivSeq L_inf (a - i) * Complex.exp (L_inf 0))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (a + 1),
            (a.choose i : ℝ) * (C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) *
              ((C_expl * M_tail ^ (N + 1) + C_expv * M_tail ^ (N + 1)) *
                Real.exp M_tail * ε_X)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedDeriv_comp_exp hUs_open hL_diff (a - i) h1_Us,
            ← mul_sub, norm_mul, norm_mul, Complex.norm_natCast]
          have hsm2 := (hsm i (by omega)).trans (mul_le_mul_of_nonneg_left
            (rpow_log_Q_mono_up (k := k) hQ hi_le) hCsm.le)
          have hLpow : L_log2 ^ a ≤ L_log2 ^ (N + 1) := pow_le_pow_right₀ hLlog2_ge1 (by omega)
          have hsm3 : ‖iteratedDeriv i (eulerProdSmall α f N₀) 1‖ ≤
              C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
            calc ‖iteratedDeriv i (eulerProdSmall α f N₀) 1‖
              _ ≤ C_sm * (L_log2 ^ a * (Real.log Q) ^ (2 * k + (a : ℝ))) := hsm2
              _ ≤ C_sm * (L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by gcongr
              _ = C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) := by ring
          have hseq_lip2 :
              ‖expDerivSeq (fun l ↦ iteratedDeriv l (tailLogSum α f N₀ ⌊X⌋₊) 1) (a - i) -
                expDerivSeq L_inf (a - i)‖ ≤ C_expl * M_tail ^ (N + 1) * ε_X :=
            (hexpl (a - i) (by omega) _ L_inf ε_X hεX_nn fun l hl ↦
              ⟨htail1 l (by omega), hL_norm l (by omega), hL_diff_X l (by omega)⟩).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMtail (by omega)) hCexpl.le) hεX_nn)
          have hseq_v2 : ‖expDerivSeq L_inf (a - i)‖ ≤ C_expv * M_tail ^ (N + 1) :=
            (hexpv (a - i) (by omega) L_inf fun l hl ↦ hL_norm l (by omega)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMtail (by omega)) hCexpv.le)
          have hexp_norm : ‖Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ 1)‖ ≤ Real.exp M_tail := by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
              (by simpa using htail1 0 (Nat.zero_le _)))
          have hexp_lip : ‖Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ 1) - Complex.exp (L_inf 0)‖ ≤
              Real.exp M_tail * ε_X := by
            have h0_norm : ‖tailLogSum α f N₀ ⌊X⌋₊ 1‖ ≤ M_tail := by
              simpa using htail1 0 (Nat.zero_le _)
            exact (norm_exp_sub_exp_le h0_norm (hL_norm 0 (Nat.zero_le N))).trans
              (mul_le_mul_of_nonneg_left (by simpa using hL_diff_X 0 (Nat.zero_le j))
                (Real.exp_pos _).le)
          have hprod_diff :
              ‖expDerivSeq (fun l ↦ iteratedDeriv l (tailLogSum α f N₀ ⌊X⌋₊) 1) (a - i) *
                  Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ 1) -
                expDerivSeq L_inf (a - i) * Complex.exp (L_inf 0)‖ ≤
                (C_expl * M_tail ^ (N + 1) + C_expv * M_tail ^ (N + 1)) *
                  Real.exp M_tail * ε_X := by
            calc _ ≤ ‖expDerivSeq (fun l ↦ iteratedDeriv l (tailLogSum α f N₀ ⌊X⌋₊) 1) (a - i) -
                      expDerivSeq L_inf (a - i)‖ * ‖Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ 1)‖ +
                    ‖expDerivSeq L_inf (a - i)‖ *
                      ‖Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ 1) - Complex.exp (L_inf 0)‖ :=
                  norm_mul_sub_mul_le _ _ _ _
              _ ≤ (C_expl * M_tail ^ (N + 1) * ε_X) * Real.exp M_tail +
                  (C_expv * M_tail ^ (N + 1)) * (Real.exp M_tail * ε_X) :=
                  add_le_add
                    (mul_le_mul hseq_lip2 hexp_norm (norm_nonneg _) (by positivity))
                    (mul_le_mul hseq_v2 hexp_lip (norm_nonneg _) (by positivity))
              _ = (C_expl * M_tail ^ (N + 1) + C_expv * M_tail ^ (N + 1)) *
                  Real.exp M_tail * ε_X := by ring
          have hcomb := mul_le_mul hsm3 hprod_diff (norm_nonneg _) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
      _ = (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ)) *
            (C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) *
              ((C_expl * M_tail ^ (N + 1) + C_expv * M_tail ^ (N + 1)) *
                Real.exp M_tail * ε_X)) := by rw [← Finset.sum_mul]
      _ ≤ C_Gdiff * (Real.log Q) ^ (2 * k + (a : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
          have hbin : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) = (2 : ℝ) ^ a := by
            exact_mod_cast Nat.sum_range_choose a
          rw [hbin]
          have h2le : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hrewrite : (2 : ℝ) ^ (N + 1) *
              (C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) *
                ((C_expl * M_tail ^ (N + 1) + C_expv * M_tail ^ (N + 1)) *
                  Real.exp M_tail * ε_X)) =
              C_Gdiff * (Real.log Q) ^ (2 * k + (a : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
            dsimp only [C_Gdiff, ε_X]; ring
          rw [← hrewrite]
          exact mul_le_mul_of_nonneg_right h2le (by positivity)
  -- Combine via `hTrunc α f 0 X = eulerProdSmall α f ⌊X⌋₊ * zetaFactor α 0`
  have hH_eq : hTrunc α f 0 X = (eulerProdSmall α f ⌊X⌋₊) * (zetaFactor α 0) :=
    funext fun s ↦ hTrunc_def α f 0 X s
  have hcd1 : ContDiffAt ℂ (j : WithTop ℕ∞) (eulerProdSmall α f ⌊X⌋₊) 1 :=
    (((differentiableOn_eulerProdSmall hk hf hα ⌊X⌋₊).contDiffOn hU_half_open).contDiffAt
      (hU_half_open.mem_nhds h1_mem)).of_le le_top
  have hcd2 : ContDiffAt ℂ (j : WithTop ℕ∞) (zetaFactor α 0) 1 :=
    hz0_anal.contDiffAt.of_le le_top
  dsimp only [c_j]
  rw [← sub_div, norm_div, Complex.norm_natCast]
  have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  refine (div_le_self (norm_nonneg _) hfac1).trans ?_
  rw [hH_eq, iteratedDeriv_mul hcd1 hcd2, ← Finset.sum_sub_distrib]
  calc ‖∑ a ∈ Finset.range (j + 1),
          ((j.choose a : ℂ) * iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 *
              iteratedDeriv (j - a) (zetaFactor α 0) 1 -
           (j.choose a : ℂ) * G_inf_deriv a *
              iteratedDeriv (j - a) (zetaFactor α 0) 1)‖
    _ ≤ ∑ a ∈ Finset.range (j + 1),
          ‖(j.choose a : ℂ) * iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 *
              iteratedDeriv (j - a) (zetaFactor α 0) 1 -
           (j.choose a : ℂ) * G_inf_deriv a *
              iteratedDeriv (j - a) (zetaFactor α 0) 1‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.range (j + 1),
          (j.choose a : ℝ) * (C_Gdiff * C_z * L_log2 ^ (N + 1) *
            (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1)) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hfact : (j.choose a : ℂ) * iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 *
              iteratedDeriv (j - a) (zetaFactor α 0) 1 -
            (j.choose a : ℂ) * G_inf_deriv a *
              iteratedDeriv (j - a) (zetaFactor α 0) 1 =
            (j.choose a : ℂ) * (iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 - G_inf_deriv a) *
              iteratedDeriv (j - a) (zetaFactor α 0) 1 := by ring
        rw [hfact, norm_mul, norm_mul, Complex.norm_natCast]
        have hg := hG_diff a ha_le
        have hQup := rpow_log_Q_mono_up (k := k) hQ ha_le
        have hLpow : L_log2 ^ j ≤ L_log2 ^ (N + 1) := pow_le_pow_right₀ hLlog2_ge1 (by omega)
        have hz := hz0_bd (j - a) (by omega)
        have hg2 : ‖iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 - G_inf_deriv a‖ ≤
            C_Gdiff * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ)) /
              (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
          refine hg.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          calc C_Gdiff * (Real.log Q) ^ (2 * k + (a : ℝ))
            _ ≤ C_Gdiff * (L_log2 ^ j * (Real.log Q) ^ (2 * k + (j : ℝ))) :=
                mul_le_mul_of_nonneg_left hQup hCGdiff_nn
            _ ≤ C_Gdiff * (L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ))) := by gcongr
            _ = C_Gdiff * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ)) := by ring
        calc (j.choose a : ℝ) * ‖iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) 1 - G_inf_deriv a‖ *
              ‖iteratedDeriv (j - a) (zetaFactor α 0) 1‖
          _ ≤ (j.choose a : ℝ) *
              (C_Gdiff * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ)) /
                (Real.log X) ^ (A₀ - (j : ℝ) - 1)) * C_z :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg _)) hz
                (norm_nonneg _) (by positivity)
          _ = (j.choose a : ℝ) * (C_Gdiff * C_z * L_log2 ^ (N + 1) *
              (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1)) := by ring
    _ = (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ)) *
          (C_Gdiff * C_z * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ)) /
            (Real.log X) ^ (A₀ - (j : ℝ) - 1)) := by rw [← Finset.sum_mul]
    _ ≤ C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
        have hbin : ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hbin]
        have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hrew : (2 : ℝ) ^ (N + 1) *
            (C_Gdiff * C_z * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ)) /
              (Real.log X) ^ (A₀ - (j : ℝ) - 1)) =
            C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
          dsimp only [C_diff]; ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right h2le (by positivity)

/-- Master uniform Euler-product and limit-coefficient package for Koukoulopoulos's theorem:
for every $k > 0$, $\varepsilon > 0$, $C_0 > 0$, $B \ge 1$, $m, N \in \mathbb{N}$,
$A_0 \ge 2(B + C_0 + N + 1) + 10$, and $B_{\mathrm{prime}} > 0$, there exist uniform constants
$X_{\min}, C_H, C_{\mathrm{strip}}, C_{\mathrm{coeff}}, C_{\mathrm{diff}} > 0$ such that for
every $Q > 2$, multiplicative $f$ with $\|f(n)\| \le \tau_k(n)$, and $\|\alpha\| \le k$ satisfying
the prime-sum bound with $(B_{\mathrm{prime}}, A_0)$ on $y \ge Q$, there exist limit coefficients
$c \colon \mathbb{N} \to \mathbb{C}$ (independent of $X$) with ordered Euler-product convergence
to $c_0$, coefficient bounds $\|c_j\| \le C_{\mathrm{coeff}} (\log Q)^{2k + j}$, uniform disk
derivative bounds on `hTrunc α f r X` ($r \le m$, $j \le N + 1$), vertical-strip bounds on
`eulerProdSmall α f ⌊X⌋₊`, and Taylor-coefficient approximation bounds at $s = 1$. -/
theorem exists_hTrunc_uniform_package {k ε C₀ B : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hC₀ : 0 < C₀) (hB : 1 ≤ B) (m N : ℕ) {A₀ B_prime : ℝ}
    (hA₀ : 2 * (B + C₀ + (N : ℝ) + 1) + 10 ≤ A₀) (hBp : 0 < B_prime) :
    ∃ X_min C_H C_strip C_coeff C_diff : ℝ,
      Real.exp 4 ≤ X_min ∧ 0 < C_H ∧ 0 < C_strip ∧ 0 < C_coeff ∧ 0 < C_diff ∧
      ∀ {Q : ℝ}, 2 < Q →
      ∀ (f : ArithmeticFunction ℂ) (α : ℂ),
        f.IsMultiplicative →
        (∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n) →
        ‖α‖ ≤ k →
        (∀ y : ℝ, Q ≤ y →
          ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ ≤
            B_prime * y / (Real.log y) ^ A₀) →
        ∃ c : ℕ → ℂ,
          Tendsto (fun M : ℕ ↦ ∏ p ∈ Nat.primesLE M, localCofactor α f p 1) atTop (𝓝 (c 0)) ∧
          (∀ j ≤ N, ‖c j‖ ≤ C_coeff * (Real.log Q) ^ (2 * k + (j : ℝ))) ∧
          (∀ X : ℝ, max X_min (Real.exp ((Real.log Q) ^ (1 + ε))) ≤ X →
            let δ := C₀ * Real.log (Real.log X) / Real.log X
            let T := (Real.log X) ^ B
            0 < δ ∧ 4 * δ ≤ 1 / 4 ∧
            (∀ r ≤ m, AnalyticOnNhd ℂ (hTrunc α f r X) (Metric.closedBall (1 : ℂ) δ) ∧
              ∀ s ∈ Metric.closedBall (1 : ℂ) δ, ∀ j ≤ N + 1,
                ‖iteratedDeriv j (hTrunc α f r X) s‖ ≤
                  C_H * (Real.log Q) ^ (2 * k + (j : ℝ))) ∧
            (∀ s ∈ Set.Icc (1 - δ) 2 ×ℂ Set.Icc (-T) T,
              ‖eulerProdSmall α f ⌊X⌋₊ s‖ ≤
                C_strip * (Real.log Q) ^ (2 * k) * (Real.log X) ^ (2 * Real.exp 1 * k)) ∧
            (∀ j ≤ N,
              ‖iteratedDeriv j (hTrunc α f 0 X) 1 / (j.factorial : ℂ) - c j‖ ≤
                C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) /
                  (Real.log X) ^ (A₀ - (j : ℝ) - 1))) := by
  have hA₀_pos : 0 < A₀ := by linarith
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := exists_cofactor_prime_log_sum_bound hk hA₀_pos hBp
  obtain ⟨C_M, hCM_pos, hCM⟩ := ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le
  -- Uniform `zetaFactor` bounds over `r ≤ m` and `j ≤ N + 1`
  choose ρ_r C_zr hρr_pos _ hCzr_pos hCzr using
    fun r : ℕ ↦ exists_zetaFactor_deriv_bound hk r (N + 1)
  have hne_m : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  let ρ₁ : ℝ := (Finset.range (m + 1)).inf' hne_m ρ_r
  have hρ₁_pos : 0 < ρ₁ :=
    (Finset.lt_inf'_iff hne_m).mpr fun r _ ↦ hρr_pos r
  have hρ₁_le : ∀ r ≤ m, ρ₁ ≤ ρ_r r := fun r hr ↦
    Finset.inf'_le ρ_r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  let C_z : ℝ := 1 + ∑ r ∈ Finset.range (m + 1), C_zr r
  have hCz_pos : 0 < C_z := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range (m + 1)) ↦ (hCzr_pos r).le]
  have hCz_ge : ∀ r ≤ m, C_zr r ≤ C_z := fun r hr ↦ by
    have h1 := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (m + 1)) ↦ (hCzr_pos i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    linarith
  -- Uniform small-prime derivative bounds over `a ≤ N + 1`
  choose C_sm_a hCsma_pos hCsma using fun a : ℕ ↦ exists_eulerProdSmall_deriv_bound hk a
  let C_sm : ℝ := 1 + ∑ a ∈ Finset.range (N + 2), C_sm_a a
  have hCsm_pos : 0 < C_sm := by
    linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.range (N + 2)) ↦ (hCsma_pos a).le]
  have hCsm_ge : ∀ a ≤ N + 1, C_sm_a a ≤ C_sm := fun a ha ↦ by
    have h1 := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (N + 2)) ↦ (hCsma_pos i).le)
      (Finset.mem_range.mpr (by omega : a < N + 2))
    linarith
  -- Uniform `expDerivSeq` value and Lipschitz constants over `j ≤ N + 1`
  choose C_ev hCev_pos hCev using fun j : ℕ ↦ exists_expDerivSeq_bound j
  choose C_el hCel_pos hCel using fun j : ℕ ↦ exists_expDerivSeq_sub_bound j
  let C_expv : ℝ := 1 + ∑ j ∈ Finset.range (N + 2), C_ev j
  let C_expl : ℝ := 1 + ∑ j ∈ Finset.range (N + 2), C_el j
  have hCexpv_pos : 0 < C_expv := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (N + 2)) ↦ (hCev_pos j).le]
  have hCexpl_pos : 0 < C_expl := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (N + 2)) ↦ (hCel_pos j).le]
  have hCexpv_ge : ∀ j ≤ N + 1, C_ev j ≤ C_expv := fun j hj ↦ by
    have h1 := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (N + 2)) ↦ (hCev_pos i).le)
      (Finset.mem_range.mpr (by omega : j < N + 2))
    linarith
  have hCexpl_ge : ∀ j ≤ N + 1, C_el j ≤ C_expl := fun j hj ↦ by
    have h1 := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (N + 2)) ↦ (hCel_pos i).le)
      (Finset.mem_range.mpr (by omega : j < N + 2))
    linarith
  -- Threshold `X_min` for splitting and for `(⌊X⌋₊)^(-1/4) ≤ 2 / (log X)^A₀`
  obtain ⟨X_min₀, hXmin0_ge, hsplit⟩ := exists_X_threshold_for_split (k := k) hε hC₀ hρ₁_pos
  have hlim_pow : Tendsto (fun x : ℝ ↦ (Real.log x) ^ A₀ / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / (4 * A₀))) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / (4 * A₀)) |>.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / (4 * A₀))) ^ A₀)
        atTop (𝓝 ((0 : ℝ) ^ A₀)) :=
      (Real.continuousAt_rpow_const 0 A₀ (Or.inr hA₀_pos.le)).tendsto.comp h1
    rw [Real.zero_rpow hA₀_pos.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlogx_nn : 0 ≤ Real.log x :=
      Real.log_nonneg ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hx)
    rw [Real.div_rpow hlogx_nn (by positivity), ← Real.rpow_mul hx_pos.le,
      show 1 / (4 * A₀) * A₀ = 1 / 4 by field_simp [hA₀_pos.ne']]
  obtain ⟨X_pow, hXpow⟩ := Metric.tendsto_atTop.mp hlim_pow (1 / 2) (by norm_num)
  let X_min : ℝ := max (max X_min₀ X_pow) (Real.exp 4)
  have hXmin_ge : Real.exp 4 ≤ X_min := le_max_right _ _
  -- Uniform constants
  let K_ab : ℝ := B₁ * (1 + 2 ^ (N + 1) + 2 ^ (N + 1) * ((N + 1 : ℝ) + 3))
  let K_rem : ℝ := ((N + 1).factorial : ℝ) * 8 ^ (N + 1) * (24 * (2 * k + 1) ^ 2)
  let M_tail : ℝ := 1 + K_ab * (Real.exp 1 + (2 : ℝ) ^ A₀) + 2 * K_rem
  have hMtail_ge1 : 1 ≤ M_tail := by
    have : 0 ≤ K_ab * (Real.exp 1 + (2 : ℝ) ^ A₀) + 2 * K_rem := by positivity
    linarith
  have hMtail_pos : 0 < M_tail := lt_of_lt_of_le zero_lt_one hMtail_ge1
  let K_rate : ℝ := K_ab * (2 : ℝ) ^ A₀ + 2 * K_rem
  let C_mid : ℝ := Real.exp (2 * k * Real.exp 1 * C_M + 24 * (2 * k + 1) ^ 2)
  let C_far : ℝ := B₁ * 8 * (2 : ℝ) ^ A₀ + 24 * (2 * k + 1) ^ 2
  let C_strip : ℝ := C_sm * C_mid * Real.exp C_far
  let L_log2 : ℝ := max 1 (Real.log 2)⁻¹
  have hLlog2_ge1 : 1 ≤ L_log2 := le_max_left _ _
  let C_G : ℝ := (2 : ℝ) ^ (N + 1) * C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
    L_log2 ^ (N + 1)
  let C_H : ℝ := (2 : ℝ) ^ (N + 1) * C_G * C_z * L_log2 ^ (N + 1)
  let C_coeff : ℝ := C_H
  let C_Gdiff : ℝ := (2 : ℝ) ^ (N + 1) * C_sm * L_log2 ^ (N + 1) *
    ((C_expl * M_tail ^ (N + 1) + C_expv * M_tail ^ (N + 1)) * Real.exp M_tail * K_rate)
  let C_diff : ℝ := (2 : ℝ) ^ (N + 1) * C_Gdiff * C_z * L_log2 ^ (N + 1)
  refine ⟨X_min, C_H, C_strip, C_coeff, C_diff, hXmin_ge, by positivity, by positivity,
    by positivity, by positivity, fun {Q} hQ f α hmul hf hα hprime ↦ ?_⟩
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (one_lt_two.trans hQ)
  have hlogQeff_pos : 0 < Real.log (qEff k Q) := by linarith [log_qEff_ge_four k Q]
  have hE_all := hB₁ hQ f α hmul hα hprime
  let N₀ : ℕ := ⌊qEff k Q⌋₊
  have hN₀_min : ⌊pMin k⌋₊ ≤ N₀ := Nat.floor_mono (pMin_le_qEff k Q)
  have hN₀_ge4 : (4 : ℝ) ≤ qEff k Q := by
    have : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact this.trans ((pMin_ge_exp4 k).trans (pMin_le_qEff k Q))
  have hlogN₀_ge2 : (2 : ℝ) ≤ Real.log (N₀ : ℝ) := by
    have h1 := log_floor_ge_half_log hN₀_ge4
    linarith [log_qEff_ge_four k Q]
  have hN₀_ge1 : 1 ≤ N₀ := Nat.le_floor (by norm_cast; linarith)
  have hE_nat : ∀ n : ℕ, N₀ ≤ n →
      ‖∑ p ∈ Nat.primesLE n,
          ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ)‖ ≤
        B₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A₀ := by
    intro n hn
    have hQ_le_n : Q ≤ (n : ℝ) := (Q_le_floor_qEff k Q).trans (by exact_mod_cast hn)
    simpa [Nat.floor_natCast] using hE_all (n : ℝ) hQ_le_n
  -- Step 1: Limit `L_inf` of `iteratedDeriv b (tailLogSum α f N₀ M) 1`
  obtain ⟨L_inf, hL_tendsto, hL_rate, hL_norm⟩ :=
    tailLogSum_limit_exists hk hB₁_pos N (by linarith) hmul hf hα hN₀_min hN₀_ge1 hlogN₀_ge2 hE_nat
  -- Limit derivatives `G_inf_deriv` and Selberg--Delange coefficients `c`
  let G_inf_deriv : ℕ → ℂ := fun a ↦
    ∑ i ∈ Finset.range (a + 1),
      (a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
        (expDerivSeq L_inf (a - i) * Complex.exp (L_inf 0))
  let c : ℕ → ℂ := fun j ↦
    (∑ a ∈ Finset.range (j + 1),
      (j.choose a : ℂ) * G_inf_deriv a * iteratedDeriv (j - a) (zetaFactor α 0) 1) /
        (j.factorial : ℂ)
  -- Ordered Euler product convergence to `c 0`
  have hc0_eq : c 0 = eulerProdSmall α f N₀ 1 * Complex.exp (L_inf 0) := by
    simp [c, G_inf_deriv, expDerivSeq_zero, zetaFactor_zero_one]
  have heuler_tendsto : Tendsto (fun M : ℕ ↦ ∏ p ∈ Nat.primesLE M, localCofactor α f p 1)
      atTop (𝓝 (c 0)) := by
    rw [hc0_eq]
    have hcont : Tendsto (fun M : ℕ ↦
        eulerProdSmall α f N₀ 1 * Complex.exp (tailLogSum α f N₀ M 1))
        atTop (𝓝 (eulerProdSmall α f N₀ 1 * Complex.exp (L_inf 0))) := by
      refine tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp ?_)
      simpa using hL_tendsto 0 (Nat.zero_le N)
    refine hcont.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with M hM
    rw [← eulerProdTail_eq_exp_tailLogSum hk hmul hf hα hN₀_min (by simp; norm_num),
      ← eulerProdSmall_eq_mul_tail α f hM 1, eulerProdSmall_def]
  -- Uniform bound on `G_inf_deriv a` for `a ≤ N`
  have hGinf_bd : ∀ a ≤ N, ‖G_inf_deriv a‖ ≤ C_G * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
    intro a ha
    have h1_re : 1 - 1 / (2 * Real.log (qEff k Q)) ≤ (1 : ℂ).re := by
      rw [Complex.one_re]; exact sub_le_self 1 (by positivity)
    dsimp only [G_inf_deriv]
    calc ‖∑ i ∈ Finset.range (a + 1),
            (a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
              (expDerivSeq L_inf (a - i) * Complex.exp (L_inf 0))‖
      _ ≤ ∑ i ∈ Finset.range (a + 1),
            ‖(a.choose i : ℂ) * iteratedDeriv i (eulerProdSmall α f N₀) 1 *
              (expDerivSeq L_inf (a - i) * Complex.exp (L_inf 0))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (a + 1),
            (a.choose i : ℝ) * (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
              L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp]
          have hsm := (hCsma i hQ f α hmul hf hα 1 h1_re).trans
            (mul_le_mul_of_nonneg_right (hCsm_ge i (by omega)) (by positivity))
          have hsm2 := hsm.trans (mul_le_mul_of_nonneg_left
            (rpow_log_Q_mono_up (k := k) hQ hi_le) hCsm_pos.le)
          have hLpow : L_log2 ^ a ≤ L_log2 ^ (N + 1) := pow_le_pow_right₀ hLlog2_ge1 (by omega)
          have hexpv := hCev (a - i) L_inf M_tail hMtail_ge1
            (fun j _ hj2 ↦ hL_norm j (by omega))
          have hexpv2 : ‖expDerivSeq L_inf (a - i)‖ ≤ C_expv * M_tail ^ (N + 1) :=
            hexpv.trans (mul_le_mul (hCexpv_ge (a - i) (by omega))
              (pow_le_pow_right₀ hMtail_ge1 (by omega)) (by positivity) hCexpv_pos.le)
          have hexp0 : Real.exp (L_inf 0).re ≤ Real.exp M_tail :=
            Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hL_norm 0 (Nat.zero_le N)))
          have hprod1 : ‖iteratedDeriv i (eulerProdSmall α f N₀) 1‖ ≤
              C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
            calc ‖iteratedDeriv i (eulerProdSmall α f N₀) 1‖
              _ ≤ C_sm * (L_log2 ^ a * (Real.log Q) ^ (2 * k + (a : ℝ))) := hsm2
              _ ≤ C_sm * (L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by gcongr
              _ = C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) := by ring
          have hprod2 := mul_le_mul hexpv2 hexp0 (Real.exp_pos _).le (by positivity)
          have hcomb := mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
          calc (a.choose i : ℝ) * ‖iteratedDeriv i (eulerProdSmall α f N₀) 1‖ *
                (‖expDerivSeq L_inf (a - i)‖ * Real.exp (L_inf 0).re)
            _ = (a.choose i : ℝ) * (‖iteratedDeriv i (eulerProdSmall α f N₀) 1‖ *
                (‖expDerivSeq L_inf (a - i)‖ * Real.exp (L_inf 0).re)) := by ring
            _ ≤ (a.choose i : ℝ) * ((C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) *
                (C_expv * M_tail ^ (N + 1) * Real.exp M_tail)) :=
                mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
            _ = (a.choose i : ℝ) * (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
                L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by ring
      _ = (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ)) *
            (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
              L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by rw [← Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ (N + 1) * (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
            L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by
          have hbin : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) = (2 : ℝ) ^ a := by
            exact_mod_cast Nat.sum_range_choose a
          rw [hbin]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
            (by positivity)
      _ = C_G * (Real.log Q) ^ (2 * k + (a : ℝ)) := by dsimp only [C_G]; ring
  -- Uniform bound on `‖c j‖` for `j ≤ N`
  have hc_bd : ∀ j ≤ N, ‖c j‖ ≤ C_coeff * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
    intro j hj
    dsimp only [c]
    rw [norm_div, Complex.norm_natCast]
    have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    refine (div_le_self (norm_nonneg _) hfac1).trans ?_
    have hz0 := (hCzr 0 hα).2 1 (Metric.mem_closedBall_self (hρr_pos 0).le)
    calc ‖∑ a ∈ Finset.range (j + 1),
            (j.choose a : ℂ) * G_inf_deriv a * iteratedDeriv (j - a) (zetaFactor α 0) 1‖
      _ ≤ ∑ a ∈ Finset.range (j + 1),
            ‖(j.choose a : ℂ) * G_inf_deriv a * iteratedDeriv (j - a) (zetaFactor α 0) 1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range (j + 1),
            (j.choose a : ℝ) * (C_G * C_z * L_log2 ^ (N + 1) *
              (Real.log Q) ^ (2 * k + (j : ℝ))) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hg := (hGinf_bd a (by omega)).trans
            (mul_le_mul_of_nonneg_left (rpow_log_Q_mono_up (k := k) hQ ha_le) (by positivity))
          have hLpow : L_log2 ^ j ≤ L_log2 ^ (N + 1) := pow_le_pow_right₀ hLlog2_ge1 (by omega)
          have hz := (hz0 (j - a) (by omega)).trans (hCz_ge 0 (Nat.zero_le m))
          calc (j.choose a : ℝ) * ‖G_inf_deriv a‖ * ‖iteratedDeriv (j - a) (zetaFactor α 0) 1‖
            _ ≤ (j.choose a : ℝ) * (C_G * (L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ)))) *
                C_z := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (hg.trans (by gcongr)) (Nat.cast_nonneg _)) hz (norm_nonneg _) (by positivity)
            _ = (j.choose a : ℝ) * (C_G * C_z * L_log2 ^ (N + 1) *
                (Real.log Q) ^ (2 * k + (j : ℝ))) := by ring
      _ = (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ)) *
            (C_G * C_z * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ))) := by
          rw [← Finset.sum_mul]
      _ ≤ C_coeff * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
          have hbin : ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hbin]
          have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hrew : (2 : ℝ) ^ (N + 1) *
              (C_G * C_z * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ))) =
              C_coeff * (Real.log Q) ^ (2 * k + (j : ℝ)) := by dsimp only [C_coeff, C_H]; ring
          rw [← hrew]
          exact mul_le_mul_of_nonneg_right h2le (by positivity)
  -- Step 2: Uniform estimates for each `X ≥ max X_min (exp ((log Q)^(1 + ε)))`
  refine ⟨c, heuler_tendsto, hc_bd, fun X hX ↦ ?_⟩
  have hX_ge_min0 : max X_min₀ (Real.exp ((Real.log Q) ^ (1 + ε))) ≤ X :=
    (max_le_max_right _ ((le_max_left _ _).trans (le_max_left _ _))).trans hX
  have hX_ge_pow : X_pow ≤ X :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hX)
  have hX_ge_exp4 : Real.exp 4 ≤ X := hXmin_ge.trans ((le_max_left _ _).trans hX)
  have hX_pos : 0 < X := (Real.exp_pos 4).trans_le hX_ge_exp4
  obtain ⟨hlogX4, hllX1, hδ_pos, hδ_le_min, hδ_le_Qeff, hQeff_le_V, hV_le_X, hlogV_half, _⟩ :=
    hsplit hQ hX_ge_min0
  set δ : ℝ := C₀ * Real.log (Real.log X) / Real.log X
  set T : ℝ := (Real.log X) ^ B
  set V : ℝ := Real.exp (Real.log X / (C₀ * Real.log (Real.log X)))
  have hδ_le_ρ₁ : δ ≤ ρ₁ / 2 := hδ_le_min.trans (min_le_left _ _)
  have h4δ_le : 4 * δ ≤ 1 / 4 := by linarith [hδ_le_min.trans (min_le_right _ _)]
  have hN₀_le_V : N₀ ≤ ⌊V⌋₊ := Nat.floor_mono hQeff_le_V
  have hV_le_NX : ⌊V⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hV_le_X
  have hN₀_le_NX : N₀ ≤ ⌊X⌋₊ := hN₀_le_V.trans hV_le_NX
  have hV_ge4 : 4 ≤ V := hN₀_ge4.trans hQeff_le_V
  have hX_ge4 : 4 ≤ X := hV_ge4.trans hV_le_X
  have hV_pos : 0 < V := by linarith
  have hlogV_fl : (Real.log X) ^ (1 / 2 : ℝ) / 2 ≤ Real.log (⌊V⌋₊ : ℝ) := by
    have h1 := log_floor_ge_half_log hV_ge4; linarith
  have hV_rpow_δ : V ^ δ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hV_pos, Real.log_exp]
    congr 1; dsimp only [δ]
    have h1 : Real.log X ≠ 0 := by linarith
    have h2 : C₀ * Real.log (Real.log X) ≠ 0 := by positivity
    field_simp
  have hX_rpow_δ : X ^ δ = (Real.log X) ^ C₀ := by
    rw [Real.rpow_def_of_pos hX_pos, Real.rpow_def_of_pos (by linarith : 0 < Real.log X)]
    congr 1; dsimp only [δ]
    have h1 : Real.log X ≠ 0 := by linarith
    field_simp
  -- Part A: Uniform derivative bound on `tailLogSum α f N₀ ⌊X⌋₊` on `closedBall 1 δ`
  have htail_ball : ∀ s ∈ Metric.closedBall (1 : ℂ) δ, ∀ b ≤ N + 1,
      ‖iteratedDeriv b (tailLogSum α f N₀ ⌊X⌋₊) s‖ ≤ M_tail :=
    fun s hs b hb ↦ tailLogSum_ball_deriv_bound hk hC₀ hB₁_pos N (by linarith) hmul hf hα
      hN₀_min hN₀_ge1 hlogN₀_ge2 hE_nat hδ_pos h4δ_le hlogX4 hV_ge4 hX_ge4
      hN₀_le_V hV_le_NX hlogV_fl hV_rpow_δ hX_rpow_δ hs hb
  -- Part B: Uniform derivative bound on `eulerProdSmall α f ⌊X⌋₊` on `closedBall 1 δ`
  let U_half : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  have hU_half_open : IsOpen U_half := isOpen_lt continuous_const Complex.continuous_re
  have heuler_deriv_ball : ∀ s ∈ Metric.closedBall (1 : ℂ) δ, ∀ a ≤ N + 1,
      ‖iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) s‖ ≤
        C_G * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
    intro s hs a ha
    let U_strip : Set ℂ := {z : ℂ | (5 / 8 : ℝ) < z.re}
    have hUs_open : IsOpen U_strip := isOpen_lt continuous_const Complex.continuous_re
    have hdist : ‖s - 1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have hs_re_ge : 1 - δ ≤ s.re := by
      have hre := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hdist)).1
      rw [Complex.sub_re, Complex.one_re] at hre; linarith
    have hs_Us : s ∈ U_strip := by change (5 / 8 : ℝ) < s.re; linarith
    have hev : eulerProdSmall α f ⌊X⌋₊ =ᶠ[𝓝 s]
        (eulerProdSmall α f N₀) * (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) := by
      filter_upwards [hUs_open.mem_nhds hs_Us] with z hz
      change eulerProdSmall α f ⌊X⌋₊ z =
        eulerProdSmall α f N₀ z * Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)
      rw [eulerProdSmall_eq_mul_tail α f hN₀_le_NX z,
        eulerProdTail_eq_exp_tailLogSum hk hmul hf hα hN₀_min (le_of_lt hz)]
    rw [hev.iteratedDeriv_eq a]
    have hUs_sub : U_strip ⊆ U_half := fun z hz ↦ by
      change (1 / 2 : ℝ) < z.re; change (5 / 8 : ℝ) < z.re at hz; linarith
    have hcd1 : ContDiffAt ℂ (a : WithTop ℕ∞) (eulerProdSmall α f N₀) s :=
      ((((differentiableOn_eulerProdSmall hk hf hα N₀).mono hUs_sub).contDiffOn hUs_open).contDiffAt
        (hUs_open.mem_nhds hs_Us)).of_le le_top
    have hL_diff : DifferentiableOn ℂ (tailLogSum α f N₀ ⌊X⌋₊) U_strip :=
      (differentiableOn_tailLogSum hk hmul hf hα hN₀_min).mono hUs_sub
    have hcd2 : ContDiffAt ℂ (a : WithTop ℕ∞)
        (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) s :=
      ((Complex.contDiff_exp.comp_contDiffOn (hL_diff.contDiffOn hUs_open)).contDiffAt
        (hUs_open.mem_nhds hs_Us)).of_le le_top
    rw [iteratedDeriv_mul hcd1 hcd2]
    calc ‖∑ i ∈ Finset.range (a + 1), (a.choose i : ℂ) *
            iteratedDeriv i (eulerProdSmall α f N₀) s *
            iteratedDeriv (a - i) (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) s‖
      _ ≤ ∑ i ∈ Finset.range (a + 1), ‖(a.choose i : ℂ) *
            iteratedDeriv i (eulerProdSmall α f N₀) s *
            iteratedDeriv (a - i) (fun z ↦ Complex.exp (tailLogSum α f N₀ ⌊X⌋₊ z)) s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (a + 1),
            (a.choose i : ℝ) * (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
              L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedDeriv_comp_exp hUs_open hL_diff (a - i) hs_Us,
            norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp]
          have hsm := (hCsma i hQ f α hmul hf hα s (by linarith)).trans
            (mul_le_mul_of_nonneg_right (hCsm_ge i (by omega)) (by positivity))
          have hsm2 := hsm.trans (mul_le_mul_of_nonneg_left
            (rpow_log_Q_mono_up (k := k) hQ hi_le) hCsm_pos.le)
          have hLpow : L_log2 ^ a ≤ L_log2 ^ (N + 1) := pow_le_pow_right₀ hLlog2_ge1 (by omega)
          have hexpv := hCev (a - i) (fun j ↦ iteratedDeriv j (tailLogSum α f N₀ ⌊X⌋₊) s)
            M_tail hMtail_ge1 (fun j _ hj2 ↦ htail_ball s hs j (by omega))
          have hexpv2 : ‖expDerivSeq (fun j ↦ iteratedDeriv j (tailLogSum α f N₀ ⌊X⌋₊) s)
                (a - i)‖ ≤ C_expv * M_tail ^ (N + 1) :=
            hexpv.trans (mul_le_mul (hCexpv_ge (a - i) (by omega))
              (pow_le_pow_right₀ hMtail_ge1 (by omega)) (by positivity) hCexpv_pos.le)
          have hexp0 : Real.exp (tailLogSum α f N₀ ⌊X⌋₊ s).re ≤ Real.exp M_tail :=
            Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
              (by simpa using htail_ball s hs 0 (Nat.zero_le _)))
          have hprod1 : ‖iteratedDeriv i (eulerProdSmall α f N₀) s‖ ≤
              C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
            calc ‖iteratedDeriv i (eulerProdSmall α f N₀) s‖
              _ ≤ C_sm * (L_log2 ^ a * (Real.log Q) ^ (2 * k + (a : ℝ))) := hsm2
              _ ≤ C_sm * (L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by gcongr
              _ = C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ)) := by ring
          have hprod2 := mul_le_mul hexpv2 hexp0 (Real.exp_pos _).le (by positivity)
          have hcomb := mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
          calc (a.choose i : ℝ) * ‖iteratedDeriv i (eulerProdSmall α f N₀) s‖ *
                (‖expDerivSeq (fun j ↦ iteratedDeriv j (tailLogSum α f N₀ ⌊X⌋₊) s) (a - i)‖ *
                  Real.exp (tailLogSum α f N₀ ⌊X⌋₊ s).re)
            _ = (a.choose i : ℝ) * (‖iteratedDeriv i (eulerProdSmall α f N₀) s‖ *
                (‖expDerivSeq (fun j ↦ iteratedDeriv j (tailLogSum α f N₀ ⌊X⌋₊) s) (a - i)‖ *
                  Real.exp (tailLogSum α f N₀ ⌊X⌋₊ s).re)) := by ring
            _ ≤ (a.choose i : ℝ) * ((C_sm * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) *
                (C_expv * M_tail ^ (N + 1) * Real.exp M_tail)) :=
                mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
            _ = (a.choose i : ℝ) * (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
                L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by ring
      _ = (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ)) *
            (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
              L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) := by rw [← Finset.sum_mul]
      _ ≤ C_G * (Real.log Q) ^ (2 * k + (a : ℝ)) := by
          have hbin : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) = (2 : ℝ) ^ a := by
            exact_mod_cast Nat.sum_range_choose a
          rw [hbin]
          have h2le : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) ha
          have hrew : (2 : ℝ) ^ (N + 1) *
              (C_sm * C_expv * M_tail ^ (N + 1) * Real.exp M_tail *
                L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (a : ℝ))) =
              C_G * (Real.log Q) ^ (2 * k + (a : ℝ)) := by dsimp only [C_G]; ring
          rw [← hrew]
          exact mul_le_mul_of_nonneg_right h2le (by positivity)
  -- Part C: Analyticity and derivative bounds for `hTrunc α f r X` on `closedBall 1 δ`
  have hH_ball : ∀ r ≤ m, AnalyticOnNhd ℂ (hTrunc α f r X) (Metric.closedBall (1 : ℂ) δ) ∧
      ∀ s ∈ Metric.closedBall (1 : ℂ) δ, ∀ j ≤ N + 1,
        ‖iteratedDeriv j (hTrunc α f r X) s‖ ≤ C_H * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
    intro r hr
    have hδ_le_ρr : δ ≤ ρ_r r := hδ_le_ρ₁.trans ((half_le_self hρ₁_pos.le).trans (hρ₁_le r hr))
    have hball_sub_half : Metric.closedBall (1 : ℂ) δ ⊆ U_half := fun w hw ↦ by
      have hd : ‖w - 1‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hre := (abs_le.mp ((Complex.abs_re_le_norm (w - 1)).trans hd)).1
      rw [Complex.sub_re, Complex.one_re] at hre
      change (1 / 2 : ℝ) < w.re; linarith
    have hanal_E : AnalyticOnNhd ℂ (eulerProdSmall α f ⌊X⌋₊) (Metric.closedBall (1 : ℂ) δ) :=
      ((differentiableOn_eulerProdSmall hk hf hα ⌊X⌋₊).analyticOnNhd hU_half_open).mono
        hball_sub_half
    have hanal_Z : AnalyticOnNhd ℂ (zetaFactor α r) (Metric.closedBall (1 : ℂ) δ) :=
      (hCzr r hα).1.mono (Metric.closedBall_subset_closedBall hδ_le_ρr)
    have hH_eq : hTrunc α f r X = (eulerProdSmall α f ⌊X⌋₊) * (zetaFactor α r) :=
      funext fun s ↦ hTrunc_def α f r X s
    refine ⟨by rw [hH_eq]; exact hanal_E.mul hanal_Z, fun s hs j hj ↦ ?_⟩
    rw [hH_eq]
    have hcd1 : ContDiffAt ℂ (j : WithTop ℕ∞) (eulerProdSmall α f ⌊X⌋₊) s :=
      (hanal_E s hs).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (j : WithTop ℕ∞) (zetaFactor α r) s :=
      (hanal_Z s hs).contDiffAt.of_le le_top
    rw [iteratedDeriv_mul hcd1 hcd2]
    have hs_ρr : s ∈ Metric.closedBall (1 : ℂ) (ρ_r r) :=
      Metric.closedBall_subset_closedBall hδ_le_ρr hs
    calc ‖∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) *
            iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) s *
            iteratedDeriv (j - a) (zetaFactor α r) s‖
      _ ≤ ∑ a ∈ Finset.range (j + 1), ‖(j.choose a : ℂ) *
            iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) s *
            iteratedDeriv (j - a) (zetaFactor α r) s‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range (j + 1),
            (j.choose a : ℝ) * (C_G * C_z * L_log2 ^ (N + 1) *
              (Real.log Q) ^ (2 * k + (j : ℝ))) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hg := (heuler_deriv_ball s hs a (by omega)).trans
            (mul_le_mul_of_nonneg_left (rpow_log_Q_mono_up (k := k) hQ ha_le) (by positivity))
          have hLpow : L_log2 ^ j ≤ L_log2 ^ (N + 1) := pow_le_pow_right₀ hLlog2_ge1 (by omega)
          have hz := ((hCzr r hα).2 s hs_ρr (j - a) (by omega)).trans (hCz_ge r hr)
          calc (j.choose a : ℝ) * ‖iteratedDeriv a (eulerProdSmall α f ⌊X⌋₊) s‖ *
                ‖iteratedDeriv (j - a) (zetaFactor α r) s‖
            _ ≤ (j.choose a : ℝ) * (C_G * (L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ)))) *
                C_z := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (hg.trans (by gcongr)) (Nat.cast_nonneg _)) hz (norm_nonneg _) (by positivity)
            _ = (j.choose a : ℝ) * (C_G * C_z * L_log2 ^ (N + 1) *
                (Real.log Q) ^ (2 * k + (j : ℝ))) := by ring
      _ = (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ)) *
            (C_G * C_z * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ))) := by
          rw [← Finset.sum_mul]
      _ ≤ C_H * (Real.log Q) ^ (2 * k + (j : ℝ)) := by
          have hbin : ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hbin]
          have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hj
          have hrew : (2 : ℝ) ^ (N + 1) *
              (C_G * C_z * L_log2 ^ (N + 1) * (Real.log Q) ^ (2 * k + (j : ℝ))) =
              C_H * (Real.log Q) ^ (2 * k + (j : ℝ)) := by dsimp only [C_H]; ring
          rw [← hrew]
          exact mul_le_mul_of_nonneg_right h2le (by positivity)
  -- Part D: Vertical strip bound
  have hstrip : ∀ s ∈ Set.Icc (1 - δ) 2 ×ℂ Set.Icc (-T) T,
      ‖eulerProdSmall α f ⌊X⌋₊ s‖ ≤
        C_strip * (Real.log Q) ^ (2 * k) * (Real.log X) ^ (2 * Real.exp 1 * k) := by
    intro s hs
    have hsm0 : ∀ z : ℂ, 1 - 1 / (2 * Real.log (qEff k Q)) ≤ z.re →
        ‖eulerProdSmall α f ⌊qEff k Q⌋₊ z‖ ≤ C_sm * (Real.log Q) ^ (2 * k) := by
      intro z hz
      have h0 := hCsma 0 hQ f α hmul hf hα z hz
      simp only [iteratedDeriv_zero, Nat.cast_zero, add_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (hCsm_ge 0 (Nat.zero_le _)) (by positivity))
    exact eulerProdSmall_strip_bound hk hC₀ hB hB₁_pos hCsm_pos hQ (by linarith) hmul hf hα
      hCM hsm0 hE_nat hδ_pos h4δ_le hδ_le_Qeff hlogX4 hV_ge4 hV_le_X hQeff_le_V
      hlogV_fl hV_rpow_δ hX_rpow_δ hs
  -- Part E: Difference bound at `s = 1`
  have hdiff_c : ∀ j ≤ N,
      ‖iteratedDeriv j (hTrunc α f 0 X) 1 / (j.factorial : ℂ) - c j‖ ≤
        C_diff * (Real.log Q) ^ (2 * k + (j : ℝ)) / (Real.log X) ^ (A₀ - (j : ℝ) - 1) := by
    intro j hj
    have hXpow_lt : (Real.log X) ^ A₀ / X ^ (1 / 4 : ℝ) < 1 / 2 := by
      have h1 := hXpow X hX_ge_pow
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h1_re : 1 - 1 / (2 * Real.log (qEff k Q)) ≤ (1 : ℂ).re := by
      rw [Complex.one_re]; exact sub_le_self 1 (by positivity)
    exact hTrunc_diff_limit_bound hk hQ N (by linarith) hCsm_pos hCexpv_pos hCexpl_pos hCz_pos
      hMtail_ge1 (by positivity) (by positivity) hmul hf hα hj hlogX4 hX_ge4 hN₀_le_NX hXpow_lt
      (fun i hi ↦ (hCsma i hQ f α hmul hf hα 1 h1_re).trans
        (mul_le_mul_of_nonneg_right (hCsm_ge i hi) (by positivity)))
      (fun l hl u hu ↦ (hCev l u M_tail hMtail_ge1 fun i _ hi2 ↦ hu i hi2).trans
        (mul_le_mul_of_nonneg_right (hCexpv_ge l hl) (by positivity)))
      (fun l hl u v ε_X hεX huv ↦ (hCel l u v M_tail ε_X hMtail_ge1 hεX
        fun i _ hi2 ↦ huv i hi2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCexpl_ge l hl) (by positivity))
          hεX))
      ((hCzr 0 hα).1 1 (Metric.mem_closedBall_self (hρr_pos 0).le))
      (fun l hl ↦ ((hCzr 0 hα).2 1 (Metric.mem_closedBall_self (hρr_pos 0).le) l hl).trans
        (hCz_ge 0 (Nat.zero_le m)))
      (fun b hb ↦ htail_ball 1 (Metric.mem_closedBall_self hδ_pos.le) b hb)
      hL_norm (fun b hb ↦ hL_rate hb hN₀_le_NX)
  exact ⟨hδ_pos, h4δ_le, hH_ball, hstrip, hdiff_c⟩

end PaperLib
