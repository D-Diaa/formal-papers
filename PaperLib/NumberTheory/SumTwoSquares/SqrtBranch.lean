module

public import PaperLib.NumberTheory.SumTwoSquares.ZeroFreeBranch

import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Fixed-Ball Holomorphic Square-Root Bridge for $\zeta_1 \cdot L(\cdot, \chi_4)$

Constructs a fixed-radius holomorphic square root $h_0$ of $\zeta_1(s) L(s, \chi_4)$ around
$s = 1$ with $h_0(1) = \sqrt{\pi} / 2$, proves uniqueness on overlaps with rectangle branches
positive at $s = 2$, and establishes the factorization `LSeries sumTwoSquaresInd s =`
`eulerCofactor s * h s * (s - 1) ^ (-(1 / 2 : ℂ))` for $\mathrm{Re}(s) > 1$.

## Main declarations

- `SumTwoSquares.exists_fixed_ball_sqrt_zeta_chi4`: fixed-radius holomorphic square-root branch
  $h_0$ on `Metric.ball 1 (2 * ρ₀)` (analytic on `Metric.closedBall 1 ρ₀`) agreeing with any
  positive-at-`2` holomorphic branch $h$ on `openRect (1 - c) 3 (T + 1)` and factoring
  `LSeries sumTwoSquaresInd` on `openRect 1 3 (T + 1)`.
-/

public section

open Complex Real Filter Set MeasureTheory Metric
open scoped Interval Topology

namespace SumTwoSquares

private lemma eqOn_of_sq_eqOn {V : Set ℂ} (hV : IsPreconnected V) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : ContinuousOn f₁ V) (hf₂ : ContinuousOn f₂ V) {s₀ : ℂ} (hs₀ : s₀ ∈ V)
    (heq₀ : f₁ s₀ = f₂ s₀) (hsq : ∀ s ∈ V, f₁ s ^ 2 = f₂ s ^ 2 ∧ f₂ s ≠ 0) :
    EqOn f₁ f₂ V := by
  let inst := Subtype.preconnectedSpace hV
  let A : Set V := (V.domRestrict f₁ - V.domRestrict f₂) ⁻¹' {0}
  let B : Set V := (V.domRestrict f₁ + V.domRestrict f₂) ⁻¹' {0}
  have hAc : Aᶜ = B := by
    ext ⟨s, hs⟩
    have hsq_s := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq s hs).1
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Pi.sub_apply,
      Pi.add_apply, Set.domRestrict_apply, sub_eq_zero, add_eq_zero_iff_eq_neg, A, B]
    refine ⟨fun hne ↦ hsq_s.resolve_left hne, fun hneg heq ↦ ?_⟩
    have hz : (2 : ℂ) * f₂ s = 0 := by linear_combination heq.symm.trans hneg
    exact (hsq s hs).2 ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
  have hA_clopen : IsClopen A :=
    ⟨isClosed_singleton.preimage (hf₁.domRestrict.sub hf₂.domRestrict), by
      rw [← isClosed_compl_iff, hAc]
      exact isClosed_singleton.preimage (hf₁.domRestrict.add hf₂.domRestrict)⟩
  have hA_univ : A = Set.univ := @IsClopen.eq_univ _ _ inst _ hA_clopen
    ⟨⟨s₀, hs₀⟩, by simp [A, heq₀]⟩
  intro s hs
  have hmem : (⟨s, hs⟩ : V) ∈ A := hA_univ.symm ▸ Set.mem_univ _
  simpa [A, sub_eq_zero] using hmem

private lemma riemannZeta₁_mul_chi4_real_pos {t : ℝ} (ht₁ : 1 ≤ t) :
    0 < (riemannZeta₁ t * chi4.LFunction t).re ∧ (riemannZeta₁ t * chi4.LFunction t).im = 0 := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht_gt
  · rw [Complex.ofReal_one, riemannZeta₁_one, one_mul, chi4_LFunction_one_eq]
    norm_num [Real.pi_pos]
  · have htc : 1 < (t : ℂ).re := by simpa using ht_gt
    let S : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ t
    have hz_tsum : riemannZeta (t : ℂ) = (S : ℂ) := by
      dsimp only [S]; rw [zeta_eq_tsum_one_div_nat_cpow htc, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [show t ≠ 0 by linarith]
      · rw [Complex.ofReal_div, Complex.ofReal_one, ← Complex.ofReal_natCast,
          Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ t) := by
      simpa only [one_div] using Real.summable_nat_rpow_inv.mpr ht_gt
    have hz_pos : 1 ≤ S := by simpa [S] using hsum.le_tsum 1 fun n _ ↦ by positivity
    have hL_pos := LSeries_sumTwoSquaresInd_real_pos ht_gt
    have hcof_pos := eulerCofactor_real_pos (by linarith : 1 / 2 < t)
    have hsq := LSeries_sumTwoSquaresInd_sq htc
    have hz₁_eq : riemannZeta₁ (t : ℂ) = (((t - 1) * S : ℝ) : ℂ) := by
      have ht1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht_gt.ne'
      rw [← one_mul (riemannZeta₁ (t : ℂ)),
        show (1 : ℂ) = ((t : ℂ) - 1) * ((t : ℂ) - 1)⁻¹ from
          (mul_inv_cancel₀ (sub_ne_zero.mpr ht1)).symm,
        mul_assoc, ← riemannZeta_eq_inv_sub_mul ht1, hz_tsum]
      push_cast; ring
    have hL_real : LSeries sumTwoSquaresInd (t : ℂ) =
        ((LSeries sumTwoSquaresInd (t : ℂ)).re : ℂ) := Complex.ext rfl hL_pos.2
    have hcof_real : eulerCofactor (t : ℂ) = ((eulerCofactor (t : ℂ)).re : ℂ) :=
      Complex.ext rfl hcof_pos.2
    have hχ_eq : chi4.LFunction (t : ℂ) =
        ((((LSeries sumTwoSquaresInd (t : ℂ)).re /
          (eulerCofactor (t : ℂ)).re) ^ 2 / S : ℝ) : ℂ) := by
      have hcof_c_ne : ((eulerCofactor (t : ℂ)).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hcof_pos.1.ne'
      have hS_c_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [hL_real, hcof_real, hz_tsum] at hsq
      push_cast; field_simp; linear_combination -hsq
    rw [hz₁_eq, hχ_eq, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨mul_pos (mul_pos (sub_pos.mpr ht_gt) (by linarith)) ?_, rfl⟩
    exact div_pos (sq_pos_of_ne_zero (div_ne_zero hL_pos.1.ne' hcof_pos.1.ne')) (by linarith)

/-- **Fixed-ball holomorphic square-root bridge** for $\zeta_1(s) L(s, \chi_4)$: produces a fixed
radius $\rho_0 \in (0, 1/4]$ and a fixed holomorphic branch $h_0$ on `Metric.ball 1 (2 * ρ₀)`
(analytic on `Metric.closedBall 1 ρ₀`) with `h₀ 1 = √π / 2`, agreeing with every positive-at-`2`
holomorphic square root $h$ on `openRect (1 - c) 3 (T + 1)` and factoring
`LSeries sumTwoSquaresInd` on `openRect 1 3 (T + 1)`. -/
theorem exists_fixed_ball_sqrt_zeta_chi4 :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ ∃ h₀ : ℂ → ℂ,
      AnalyticOnNhd ℂ h₀ (Metric.closedBall 1 ρ₀) ∧
      (∀ s ∈ Metric.ball (1 : ℂ) (2 * ρ₀),
        h₀ s ^ 2 = riemannZeta₁ s * chi4.LFunction s) ∧
      h₀ 1 = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) ∧
      ∀ (T c : ℝ) (h : ℂ → ℂ), 2 ≤ T → 0 < c →
        DifferentiableOn ℂ h (openRect (1 - c) 3 (T + 1)) →
        (∀ s ∈ openRect (1 - c) 3 (T + 1),
          h s ^ 2 = riemannZeta₁ s * chi4.LFunction s) →
        0 < (h 2).re → (h 2).im = 0 →
        EqOn h h₀ (openRect (1 - c) 3 (T + 1) ∩ Metric.ball 1 (2 * ρ₀)) ∧
          ∀ s ∈ openRect 1 3 (T + 1),
            LSeries sumTwoSquaresInd s =
              eulerCofactor s * h s * (s - 1) ^ (-(1 / 2 : ℂ)) := by
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, hzf_ball⟩ := exists_zeta_chi4_zero_free_closedBall
  let B : Set ℂ := Metric.ball (1 : ℂ) (2 * ρ₀)
  let g : ℂ → ℂ := fun s ↦ riemannZeta₁ s * chi4.LFunction s
  have hB_sc : IsSimplyConnected B := by
    have : ContractibleSpace B :=
      (convex_ball (1 : ℂ) (2 * ρ₀)).contractibleSpace ⟨1, Metric.mem_ball_self (by positivity)⟩
    exact SimplyConnectedSpace.ofContractible _
  have hg_diff : DifferentiableOn ℂ g B :=
    (differentiable_riemannZeta₁.mul
      (DirichletCharacter.differentiable_LFunction chi4_ne_one)).differentiableOn
  have hg_ne : (0 : ℂ) ∉ g '' B := by
    rintro ⟨s, hs, hs0⟩
    obtain ⟨hζ_ne, hL_ne⟩ := hzf_ball s (Metric.ball_subset_closedBall hs)
    exact mul_ne_zero hζ_ne hL_ne hs0
  obtain ⟨h₁, hh₁_diff, hh₁_sq⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hB_sc Metric.isOpen_ball hg_diff hg_ne two_ne_zero
  let c_pi : ℝ := Real.sqrt Real.pi / 2
  have hc_pi_sq : (c_pi : ℂ) ^ 2 = g 1 := by
    dsimp only [g, c_pi]
    rw [riemannZeta₁_one, one_mul, chi4_LFunction_one_eq, ← Complex.ofReal_pow, div_pow,
      Real.sq_sqrt Real.pi_pos.le]
    push_cast; ring
  have h1_mem : (1 : ℂ) ∈ B := Metric.mem_ball_self (by positivity)
  let h₀ : ℂ → ℂ := if h₁ 1 = (c_pi : ℂ) then h₁ else fun s ↦ -h₁ s
  have hh₀_diff : DifferentiableOn ℂ h₀ B := by
    dsimp only [h₀]; split_ifs <;> [exact hh₁_diff; exact hh₁_diff.neg]
  have hh₀_sq : ∀ s ∈ B, h₀ s ^ 2 = g s := fun s hs ↦ by
    dsimp only [h₀]; split_ifs <;> simp [hh₁_sq hs]
  have hh₀_one : h₀ 1 = (c_pi : ℂ) := by
    dsimp only [h₀]; split_ifs with hpos
    · exact hpos
    · exact neg_eq_iff_eq_neg.mpr
        ((sq_eq_sq_iff_eq_or_eq_neg.mp ((hh₁_sq h1_mem).trans hc_pi_sq.symm)).resolve_left hpos)
  refine ⟨ρ₀, hρ₀_pos, hρ₀_le, h₀,
    (hh₀_diff.analyticOnNhd Metric.isOpen_ball).mono
      (Metric.closedBall_subset_ball (by linarith)),
    hh₀_sq, hh₀_one, fun T c h hT hc hh_diff hh_sq hh2_re hh2_im ↦ ?_⟩
  have hIcc_sub : ∀ t ∈ Icc (1 : ℝ) 2, (t : ℂ) ∈ openRect (1 - c) 3 (T + 1) := fun t ht ↦
    mem_openRect.mpr ⟨by simpa using by linarith [ht.1], by simpa using by linarith [ht.2],
      by simpa using by linarith⟩
  have h_nz_im : ∀ t ∈ Icc (1 : ℝ) 2, (h (t : ℂ)).re ≠ 0 ∧ (h (t : ℂ)).im = 0 := by
    intro t ht
    obtain ⟨_, hg_im⟩ := riemannZeta₁_mul_chi4_real_pos ht.1
    have hsq_t : h (t : ℂ) ^ 2 = ((g (t : ℂ)).re : ℂ) :=
      (hh_sq (t : ℂ) (hIcc_sub t ht)).trans (Complex.ext rfl hg_im)
    have him_eq : 2 * (h (t : ℂ)).re * (h (t : ℂ)).im = 0 := by
      have him := congrArg Complex.im hsq_t
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at him; linarith
    have hre_eq : (h (t : ℂ)).re ^ 2 - (h (t : ℂ)).im ^ 2 = (g (t : ℂ)).re := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hsq_t
    rcases mul_eq_zero.mp him_eq with h2r | him0
    · have hre0 : (h (t : ℂ)).re = 0 := (mul_eq_zero.mp h2r).resolve_left two_ne_zero
      rw [hre0, zero_pow two_ne_zero, zero_sub] at hre_eq; linarith [sq_nonneg (h (t : ℂ)).im]
    · rw [him0, zero_pow two_ne_zero, sub_zero] at hre_eq
      exact ⟨fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hre_eq; linarith, him0⟩
  have hh1_pos : 0 < (h 1).re := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (h (t : ℂ)).re) (Icc (1 : ℝ) 2) :=
      Complex.continuous_re.comp_continuousOn
        (hh_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hIcc_sub)
    by_contra hle; push Not at hle
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont
      ⟨(lt_of_le_of_ne (by simpa using hle) (h_nz_im 1 ⟨le_rfl, by norm_num⟩).1).le,
        by simpa using hh2_re.le⟩
    exact (h_nz_im u hu).1 hu0
  have hh1_eq : h 1 = (c_pi : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by simpa using (hh_sq 1 (hIcc_sub 1 ⟨le_rfl, by norm_num⟩)).trans hc_pi_sq.symm :
          h 1 ^ 2 = (c_pi : ℂ) ^ 2) with hpos | hneg
    · exact hpos
    · have hre_neg : (h 1).re = -c_pi := by rw [hneg]; simp
      linarith [show 0 < c_pi by positivity]
  have hEq_ball : EqOn h h₀ (openRect (1 - c) 3 (T + 1) ∩ Metric.ball 1 (2 * ρ₀)) := by
    have hcon :=
      (convex_openRect (1 - c) 3 (T + 1)).inter (convex_ball (1 : ℂ) (2 * ρ₀))
    refine eqOn_of_sq_eqOn hcon.isPreconnected
      (hh_diff.continuousOn.mono Set.inter_subset_left)
      (hh₀_diff.continuousOn.mono Set.inter_subset_right)
      ⟨hIcc_sub 1 ⟨le_rfl, by norm_num⟩, h1_mem⟩ (hh1_eq.trans hh₀_one.symm)
      fun s hs ↦ ⟨(hh_sq s hs.1).trans (hh₀_sq s hs.2).symm, fun h0 ↦
        hg_ne ⟨s, hs.2, by rw [← hh₀_sq s hs.2, h0, zero_pow two_ne_zero]⟩⟩
  refine ⟨hEq_ball, fun s hs ↦ ?_⟩
  let W : Set ℂ := openRect 1 3 (T + 1)
  have hW_sub : W ⊆ openRect (1 - c) 3 (T + 1) := fun w hw ↦ by
    rw [mem_openRect] at hw ⊢; exact ⟨by linarith [hw.1], hw.2.1, hw.2.2⟩
  let f₂ : ℂ → ℂ := fun w ↦ eulerCofactor w * h w * (w - 1) ^ (-(1 / 2 : ℂ))
  have hf₁_cont : ContinuousOn (LSeries sumTwoSquaresInd) W := by
    have habsc : LSeries.abscissaOfAbsConv sumTwoSquaresInd ≤ 1 :=
      LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ norm_sumTwoSquaresInd_le_one n⟩
    exact (LSeries_differentiableOn sumTwoSquaresInd).continuousOn.mono fun w hw ↦
      habsc.trans_lt (mod_cast (mem_openRect.mp hw).1)
  have hf₂_cont : ContinuousOn f₂ W := by
    have hcof : ContinuousOn eulerCofactor W :=
      differentiableOn_eulerCofactor.continuousOn.mono fun w hw ↦ by
        change 1 / 2 < w.re; linarith [(mem_openRect.mp hw).1]
    have hpow : ContinuousOn (fun w : ℂ ↦ (w - 1) ^ (-(1 / 2 : ℂ))) W :=
      ContinuousOn.cpow_const (continuous_id.sub continuous_const).continuousOn fun w hw ↦
        Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simpa using by linarith [(mem_openRect.mp hw).1]))
    exact (hcof.mul (hh_diff.continuousOn.mono hW_sub)).mul hpow
  have h2_W : (2 : ℂ) ∈ W :=
    mem_openRect.mpr ⟨by norm_num, by norm_num, by simpa using by linarith⟩
  have h_sq_W : ∀ w ∈ W, (LSeries sumTwoSquaresInd w) ^ 2 = f₂ w ^ 2 ∧ f₂ w ≠ 0 := by
    intro w hw
    have hw_re : 1 < w.re := (mem_openRect.mp hw).1
    have hw_sub1 : w - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
      rw [h1, Complex.one_re] at hw_re; linarith
    have hpow_sq : ((w - 1) ^ (-(1 / 2 : ℂ))) ^ 2 = (w - 1)⁻¹ := by
      rw [← Complex.cpow_nat_mul,
        show (2 : ℕ) * (-(1 / 2 : ℂ)) = (-1 : ℂ) by push_cast; ring, Complex.cpow_neg_one]
    have hζ₁_eq : riemannZeta₁ w = (w - 1) * riemannZeta w := by
      rw [riemannZeta_eq_inv_sub_mul (sub_ne_zero.mp hw_sub1), ← mul_assoc,
        mul_inv_cancel₀ hw_sub1, one_mul]
    have hh_ne : h w ≠ 0 := fun h0 ↦ by
      have hprod0 := hh_sq w (hW_sub hw)
      rw [h0, zero_pow two_ne_zero, hζ₁_eq] at hprod0
      exact mul_ne_zero (mul_ne_zero hw_sub1 (riemannZeta_ne_zero_of_one_lt_re hw_re))
        (chi4.LFunction_ne_zero_of_one_le_re (Or.inl chi4_ne_one) hw_re.le) hprod0.symm
    have hsq_eq : (LSeries sumTwoSquaresInd w) ^ 2 = f₂ w ^ 2 := by
      dsimp only [f₂]
      rw [LSeries_sumTwoSquaresInd_sq hw_re, mul_pow, mul_pow, hh_sq w (hW_sub hw),
        hpow_sq, hζ₁_eq]
      have hinv : (w - 1) * (w - 1)⁻¹ = 1 := mul_inv_cancel₀ hw_sub1
      linear_combination -(eulerCofactor w ^ 2 * riemannZeta w * chi4.LFunction w) * hinv
    have hpow_ne : (w - 1) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hw_sub1]; exact Complex.exp_ne_zero _
    exact ⟨hsq_eq, mul_ne_zero (mul_ne_zero (eulerCofactor_ne_zero (by linarith)) hh_ne) hpow_ne⟩
  have heq2 : LSeries sumTwoSquaresInd 2 = f₂ 2 := by
    have hL2 := LSeries_sumTwoSquaresInd_real_pos (by norm_num : (1 : ℝ) < 2)
    have hcof2 := eulerCofactor_real_pos (by norm_num : (1 / 2 : ℝ) < 2)
    have hf2_eq : f₂ 2 = (((eulerCofactor 2).re * (h 2).re : ℝ) : ℂ) := by
      dsimp only [f₂]
      rw [show ((2 : ℂ) - 1) ^ (-(1 / 2 : ℂ)) = 1 by norm_num, mul_one]
      apply Complex.ext <;> simp [show (eulerCofactor 2).im = 0 by simpa using hcof2.2, hh2_im]
    have hf2_pos : 0 < (f₂ 2).re := by
      rw [hf2_eq, Complex.ofReal_re]; exact mul_pos (by simpa using hcof2.1) hh2_re
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h_sq_W 2 h2_W).1 with hpos | hneg
    · exact hpos
    · have hre_eq := congrArg Complex.re hneg
      rw [Complex.neg_re] at hre_eq; linarith [show 0 < (LSeries sumTwoSquaresInd 2).re by
        simpa using hL2.1]
  exact eqOn_of_sq_eqOn (convex_openRect 1 3 (T + 1)).isPreconnected hf₁_cont hf₂_cont
    h2_W heq2 h_sq_W hs

end SumTwoSquares
