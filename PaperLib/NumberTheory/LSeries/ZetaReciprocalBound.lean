module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

/-!
# Quantitative Log-Derivative and Reciprocal Bounds for `riemannZeta` in the Zero-Free Region

Montgomery–Vaughan bounds for `logDeriv riemannZeta s` and `(riemannZeta s)⁻¹` in the classical
zero-free region `1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re`, together with the regularized
extension `(s - 1) / riemannZeta₁ s` across `s = 1` and its holomorphicity on strips and boxes.

## Main declarations

- `RiemannZeta.exists_riemannZeta_zeroFree_logDeriv_le`: `‖logDeriv riemannZeta s‖ ≪ log |s.im|`.
- `RiemannZeta.exists_riemannZeta_zeroFree_inv_norm_le`: `‖(riemannZeta s)⁻¹‖ ≪ log |s.im|`.
- `RiemannZeta.differentiableOn_sub_one_div_riemannZeta₁_of_ne_zero`,
  `RiemannZeta.exists_riemannZeta₁_zeroFree_inv_norm_le`,
  `RiemannZeta.differentiableOn_sub_one_div_riemannZeta₁`,
  `RiemannZeta.exists_riemannZeta₁_zeroFree_box`: regularized reciprocal bound across `s = 1`,
  strip/box holomorphicity on `[1 - r, 2] × [-T, T]`.
- `RiemannZeta.riemannZeta_two_add_I_witness` and `RiemannZeta.exists_zeroFree_witnesses`:
  concrete non-vacuity witnesses at `s = 2 + I`, `s = 1`, and strictly left of `Re s = 1`.
-/

@[expose] public section

open Complex MeasureTheory Metric Real Set
open scoped Topology

namespace RiemannZeta

private lemma norm_inv_sub_one_le_one {s : ℂ} (him : 1 ≤ |s.im|) : ‖(s - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]; exact inv_le_one_of_one_le₀ (him.trans
    ((show |(s - 1).im| = |s.im| by simp) ▸ Complex.abs_im_le_norm _))

private lemma logDeriv_riemannZeta_add_inv_sub_one_eq {s : ℂ} (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s + (s - 1)⁻¹ = logDeriv riemannZeta₁ s := by
  rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1,
    riemannZeta_eq_inv_sub_mul hs1]
  field_simp [sub_ne_zero.mpr hs1, (riemannZeta₁_eq_zero_iff hs1).not.mpr hζ]; ring

private lemma norm_riemannZeta₁_le_exp_mul_center {η t : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) :
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
    ∀ z ∈ closedBall s₀ (1 / 2),
      ‖riemannZeta₁ z‖ ≤ Real.exp (2 * Real.log (6 * (|t| + 4) / η)) * ‖riemannZeta₁ s₀‖ := by
  intro s₀ z hz
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by simp [h] at hs₀_gt1
  have hζ₁_ne : riemannZeta₁ s₀ ≠ 0 :=
    (riemannZeta₁_eq_zero_iff hs₀_ne1).not.mpr (riemannZeta_ne_zero_of_one_lt_re hs₀_gt1)
  have hinv_s₀ : ‖(riemannZeta₁ s₀)⁻¹‖ ≤ 2 / η ^ 2 := by
    rw [show riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ by rw [riemannZeta_eq_inv_sub_mul hs₀_ne1,
      ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs₀_ne1), one_mul], mul_inv, norm_mul, norm_inv]
    have ha : ‖s₀ - 1‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη0
      ((le_abs_self η).trans (by simpa [s₀] using Complex.abs_re_le_norm (s₀ - 1)))
    have hbd := PolynomialSiegelWalfisz.norm_inv_riemannZeta_le hs₀_gt1
    rw [hs₀_re, add_sub_cancel_left] at hbd
    have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη0]; linarith
    have hb : ‖(riemannZeta s₀)⁻¹‖ ≤ 2 / η := by linarith [show 2 / η = η⁻¹ + η⁻¹ by ring]
    exact (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ 1 / 2 := by
    have := (Complex.abs_re_le_norm (z - s₀)).trans hdz; rwa [Complex.sub_re, hs₀_re] at this
  have hz_re : 1 / 2 ≤ z.re ∧ z.re ≤ 2 :=
    ⟨by linarith [(abs_le.mp hre_d).1], by linarith [(abs_le.mp hre_d).2]⟩
  have hz_im : |z.im| ≤ |t| + 1 / 2 := by
    have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
    rw [Complex.sub_im, show s₀.im = t by simp [s₀]] at this
    linarith [abs_sub_abs_le_abs_sub z.im t]
  have hzn : ‖z‖ ≤ |t| + 3 := by
    linarith [Complex.norm_le_abs_re_add_abs_im z, abs_of_nonneg (by linarith : 0 ≤ z.re)]
  have hz1n : ‖z - 1‖ ≤ |t| + 2 := by
    have := Complex.norm_le_abs_re_add_abs_im (z - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith [abs_le.mpr (by constructor <;> linarith : -1 ≤ z.re - 1 ∧ z.re - 1 ≤ 1)]
  have hζ1_le : ‖riemannZeta₁ z‖ ≤ 18 * (|t| + 4) ^ 2 := by
    have hz_pos : 0 < z.re := by linarith [hz_re.1]
    have h0 := PolynomialSiegelWalfisz.norm_riemannZeta₁_le hz_pos
    have hdiv : ‖z‖ / z.re ≤ 2 * (|t| + 3) := by rw [div_le_iff₀ hz_pos]; nlinarith [abs_nonneg t]
    have h2 : ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ (|t| + 2) * (2 * |t| + 7) :=
      mul_le_mul hz1n (by linarith) (by positivity) (by positivity)
    nlinarith [abs_nonneg t]
  rw [show Real.exp (2 * Real.log (6 * (|t| + 4) / η)) = (6 * (|t| + 4) / η) ^ 2 by
    rw [show (2 : ℝ) * Real.log (6 * (|t| + 4) / η) = ((2 : ℕ) : ℝ) *
      Real.log (6 * (|t| + 4) / η) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)],
    ← div_le_iff₀ (norm_pos_iff.mpr hζ₁_ne), div_eq_mul_inv, ← norm_inv]
  calc ‖riemannZeta₁ z‖ * ‖(riemannZeta₁ s₀)⁻¹‖
      ≤ (18 * (|t| + 4) ^ 2) * (2 / η ^ 2) :=
        mul_le_mul hζ1_le hinv_s₀ (norm_nonneg _) (by positivity)
    _ = (6 * (|t| + 4) / η) ^ 2 := by ring

private lemma norm_inv_sub_sub_inv_le_re {η : ℝ} {s s₀ ρ : ℂ} (hη : 0 < η)
    (hs_lo : 1 - η ≤ s.re) (hs_hi : s.re ≤ 1 + η) (hs₀_re : s₀.re = 1 + η)
    (hsim : s.im = s₀.im) (hρ_re : ρ.re < 1 - 10 * η) :
    ‖(s - ρ)⁻¹ - (s₀ - ρ)⁻¹‖ ≤ ((s₀ - ρ)⁻¹).re := by
  have hsρ_norm : 9 * η < ‖s - ρ‖ := (by linarith : 9 * η < s.re - ρ.re).trans_le
    ((le_abs_self _).trans (Complex.abs_re_le_norm (s - ρ)))
  have hs₀ρ_norm : 11 * η < ‖s₀ - ρ‖ := (by linarith : 11 * η < s₀.re - ρ.re).trans_le
    ((le_abs_self _).trans (Complex.abs_re_le_norm (s₀ - ρ)))
  have hs₀ρ_pos : 0 < ‖s₀ - ρ‖ := by linarith
  have hs₀s_norm : ‖s₀ - s‖ ≤ 2 * η := by
    have heq : s₀ - s = (((1 + η - s.re : ℝ) : ℂ)) := by apply Complex.ext <;> simp [hs₀_re, hsim]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hsρ_ge : (9 / 11 : ℝ) * ‖s₀ - ρ‖ ≤ ‖s - ρ‖ := by
    linarith [norm_add_le (s₀ - s) (s - ρ) |> (by simpa only [sub_add_sub_cancel] using ·)]
  rw [show (s - ρ)⁻¹ - (s₀ - ρ)⁻¹ = (s₀ - s) / ((s - ρ) * (s₀ - ρ)) by
    field_simp [show s - ρ ≠ 0 from fun h ↦ by rw [h, norm_zero] at hsρ_norm; linarith,
      show s₀ - ρ ≠ 0 from fun h ↦ by rw [h, norm_zero] at hs₀ρ_norm; linarith]; ring,
    norm_div, norm_mul]
  calc ‖s₀ - s‖ / (‖s - ρ‖ * ‖s₀ - ρ‖)
      ≤ (2 * η) / (((9 / 11 : ℝ) * ‖s₀ - ρ‖) * ‖s₀ - ρ‖) := div_le_div₀ (by positivity)
        hs₀s_norm (by positivity) (mul_le_mul_of_nonneg_right hsρ_ge (norm_nonneg _))
    _ = ((22 / 9 : ℝ) * η) / ‖s₀ - ρ‖ ^ 2 := by ring
    _ ≤ (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 := by gcongr; linarith
    _ = ((s₀ - ρ)⁻¹).re := by rw [Complex.inv_re, Complex.sub_re, Complex.normSq_eq_norm_sq]

private lemma logDeriv_riemannZeta_strip_near_one_le {c_zf C₀ A : ℝ}
    (hc_zf_pos : 0 < c_zf) (hC₀_nn : 0 ≤ C₀)
    (hzf : ∀ z : ℂ, 1 - c_zf / (Real.log (|z.im| + 3) + 2) ≤ z.re → riemannZeta z ≠ 0)
    (hC₀ : ∀ z : ℂ, 1 < z.re → ‖logDeriv riemannZeta z‖ ≤ (z.re - 1)⁻¹ + C₀)
    (hA_pos : 0 < A) {s : ℂ} (him : 1 ≤ |s.im|) (hζ_ne : riemannZeta s ≠ 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_le32 : η ≤ 1 / 32)
    (hη_le_zf : 10 * η ≤ c_zf / (Real.log (|s.im| + 4) + 2))
    (hs_lo : 1 - η ≤ s.re) (hs_hi : s.re < 1 + η)
    (hη_inv_le : η⁻¹ ≤ A * (Real.log (|s.im| + 3) + 2))
    (hL₃_ge2 : 2 ≤ Real.log (|s.im| + 3) + 2)
    (hL₄_le : Real.log (|s.im| + 4) + 2 ≤ 2 * (Real.log (|s.im| + 3) + 2)) :
    ‖logDeriv riemannZeta s‖ ≤
      (300 * (12 + A) + 2 * A + C₀ + 2) * (Real.log (|s.im| + 3) + 2) := by
  classical
  let t : ℝ := s.im
  let L₃ : ℝ := Real.log (|t| + 3) + 2
  let L₄ : ℝ := Real.log (|t| + 4) + 2
  let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  let M : ℝ := 2 * Real.log (6 * (|t| + 4) / η)
  have hM_pos : 0 < M :=
    mul_pos two_pos (Real.log_pos (by rw [one_lt_div hη_pos]; linarith [abs_nonneg t]))
  have hM_le : M ≤ (12 + A) * L₃ := by
    have h6 : Real.log 6 ≤ 3 * L₃ := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
    have ht4 : Real.log (|t| + 4) ≤ 2 * L₃ := by dsimp only [L₃, L₄] at hL₄_le ⊢; linarith
    have hη_log : Real.log η⁻¹ ≤ (A / 2 + 1) * L₃ := by
      have h1 := (Real.log_le_log (by positivity) hη_inv_le).trans_eq
        (Real.log_mul hA_pos.ne' (by positivity))
      have hA2 := ((Real.log_le_sub_one_of_pos hA_pos).trans (by linarith : A - 1 ≤ A)).trans
        (by nlinarith : A ≤ (A / 2) * L₃)
      linarith [(Real.log_le_sub_one_of_pos (by positivity : 0 < L₃)).trans
        (by linarith : L₃ - 1 ≤ L₃)]
    dsimp only [M]; rw [div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]; linarith
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by simp [h] at hs₀_gt1
  have hs₁_ne1 : s ≠ 1 := fun h ↦ by simp [h] at him; norm_num at him
  have hs₀_ζne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs₀_gt1
  have hζ₁_s₀_ne : riemannZeta₁ s₀ ≠ 0 := (riemannZeta₁_eq_zero_iff hs₀_ne1).not.mpr hs₀_ζne
  have hs₀_ld_norm : ‖logDeriv riemannZeta₁ s₀‖ ≤ η⁻¹ + C₀ + 1 := by
    rw [← logDeriv_riemannZeta_add_inv_sub_one_eq hs₀_ne1 hs₀_ζne]
    exact (norm_add_le _ _).trans (add_le_add (by simpa [hs₀_re] using hC₀ s₀ hs₀_gt1)
      (norm_inv_sub_one_le_one (by simpa [hs₀_im] using him)))
  have hζ₁_an : AnalyticOnNhd ℂ riemannZeta₁ (closedBall s₀ (1 / 2)) :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hs_ball : s ∈ closedBall s₀ ((1 / 2 : ℝ) / 4) := by
    rw [mem_closedBall, dist_eq_norm, show s - s₀ = (((s.re - (1 + η) : ℝ) : ℂ)) by
      apply Complex.ext <;> simp [s₀, t], Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; linarith
  let D := MeromorphicOn.divisor riemannZeta₁ (closedBall s₀ ((1 / 2 : ℝ) / 2))
  have hD_fin := D.finiteSupport (isCompact_closedBall s₀ ((1 / 2 : ℝ) / 2))
  let S : Finset ℂ := hD_fin.toFinset
  have hlandau : ∀ z ∈ closedBall s₀ ((1 / 2 : ℝ) / 4), riemannZeta₁ z ≠ 0 →
      ‖logDeriv riemannZeta₁ z - ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ)‖ ≤ 100 * M := fun z hz hzn ↦ by
    have h := PolynomialSiegelWalfisz.landau_logDeriv_bound (by norm_num : (0 : ℝ) < 1 / 2)
      hM_pos hζ₁_an hζ₁_s₀_ne (norm_riemannZeta₁_le_exp_mul_center hη_pos (by linarith)) z hz hzn
    have hf : ∑ᶠ ρ, (D ρ : ℂ) / (z - ρ) = ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) :=
      finsum_eq_sum_of_support_subset _ fun ρ hρ ↦ (Set.Finite.mem_toFinset hD_fin).mpr
        fun h0 ↦ (Function.mem_support.mp hρ) (by simp [h0])
    rw [hf] at h; linarith
  have hζ₁_half :=
    hζ₁_an.mono (closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) / 2 ≤ 1 / 2))
  have hS_prop : ∀ ρ ∈ S, 0 ≤ D ρ ∧ ‖(s - ρ)⁻¹ - (s₀ - ρ)⁻¹‖ ≤ ((s₀ - ρ)⁻¹).re := fun ρ hρS ↦ by
    refine ⟨MeromorphicOn.AnalyticOnNhd.divisor_nonneg hζ₁_half ρ, ?_⟩
    have hρB := D.supportWithinDomain ((Set.Finite.mem_toFinset hD_fin).mp hρS)
    have hρ0 : riemannZeta₁ ρ = 0 := by
      by_contra hne; exact (Set.Finite.mem_toFinset hD_fin).mp hρS (by
        rw [hζ₁_half.meromorphicOn.divisor_apply hρB,
          (hζ₁_half ρ hρB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]; rfl)
    have hdz : ‖ρ - s₀‖ ≤ 1 / 4 := by
      linarith [(by simpa [mem_closedBall, dist_eq_norm] using hρB : ‖ρ - s₀‖ ≤ (1 / 2 : ℝ) / 2)]
    have hρ_im_diff : |ρ.im - t| ≤ 1 / 4 := by
      have := (Complex.abs_im_le_norm (ρ - s₀)).trans hdz; rwa [Complex.sub_im, hs₀_im] at this
    have hρ_im_ge : 3 / 4 ≤ |ρ.im| := by
      linarith [abs_sub_abs_le_abs_sub t ρ.im, abs_sub_comm t ρ.im]
    have hρ_re_lt : ρ.re < 1 - c_zf / (Real.log (|ρ.im| + 3) + 2) := by
      by_contra hge; push Not at hge
      exact hzf ρ hge ((riemannZeta₁_eq_zero_iff (fun h ↦ by
        simp [h] at hρ_im_ge; norm_num at hρ_im_ge)).mp hρ0)
    have hlog_ρ_le : Real.log (|ρ.im| + 3) + 2 ≤ L₄ := by
      have h1 := Real.log_le_log (by positivity : 0 < |ρ.im| + 3)
        (by linarith [abs_sub_abs_le_abs_sub ρ.im t] : |ρ.im| + 3 ≤ |t| + 4)
      dsimp only [L₄]; linarith
    have hdiv_le : c_zf / L₄ ≤ c_zf / (Real.log (|ρ.im| + 3) + 2) :=
      div_le_div_of_nonneg_left hc_zf_pos.le (by
        linarith [Real.log_nonneg (by linarith [abs_nonneg ρ.im] : (1 : ℝ) ≤ |ρ.im| + 3)]) hlog_ρ_le
    exact norm_inv_sub_sub_inv_le_re hη_pos hs_lo hs_hi.le hs₀_re hs₀_im.symm (by linarith)
  set sumS : ℂ := ∑ ρ ∈ S, (D ρ : ℂ) / (s - ρ)
  set sum0 : ℂ := ∑ ρ ∈ S, (D ρ : ℂ) / (s₀ - ρ)
  have hsum_diff : ‖sumS - sum0‖ ≤ ‖logDeriv riemannZeta₁ s₀‖ + 100 * M := by
    have hre_eq : ∑ ρ ∈ S, (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re = sum0.re := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [div_eq_mul_inv (D ρ : ℂ), Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero]
    have h1 := (Complex.abs_re_le_norm _).trans (hlandau s₀ (mem_closedBall_self (by norm_num))
      hζ₁_s₀_ne)
    rw [Complex.sub_re, abs_sub_comm] at h1
    have hsum_re : ∑ ρ ∈ S, (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re ≤ ‖logDeriv riemannZeta₁ s₀‖ + 100 * M :=
      hre_eq ▸ by linarith [le_abs_self (sum0.re - (logDeriv riemannZeta₁ s₀).re),
        (le_abs_self _).trans (Complex.abs_re_le_norm (logDeriv riemannZeta₁ s₀))]
    rw [show sumS - sum0 = ∑ ρ ∈ S, (D ρ : ℂ) * ((s - ρ)⁻¹ - (s₀ - ρ)⁻¹) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ρ hρS ↦ by
      rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (hS_prop ρ hρS).1)]
      exact mul_le_mul_of_nonneg_left (hS_prop ρ hρS).2 (by exact_mod_cast (hS_prop ρ hρS).1)).trans
      hsum_re)
  have hld₁_s : ‖logDeriv riemannZeta₁ s‖ ≤ 300 * M + 2 * ‖logDeriv riemannZeta₁ s₀‖ := by
    have hlandau_s := hlandau s hs_ball ((riemannZeta₁_eq_zero_iff hs₁_ne1).not.mpr hζ_ne)
    have hlandau_s₀ := hlandau s₀ (mem_closedBall_self (by norm_num)) hζ₁_s₀_ne
    rw [show logDeriv riemannZeta₁ s = (logDeriv riemannZeta₁ s - sumS) + ((sumS - sum0) +
        ((sum0 - logDeriv riemannZeta₁ s₀) + logDeriv riemannZeta₁ s₀)) by ring]
    linarith [norm_add_le (logDeriv riemannZeta₁ s - sumS) ((sumS - sum0) +
        ((sum0 - logDeriv riemannZeta₁ s₀) + logDeriv riemannZeta₁ s₀)),
      norm_add_le (sumS - sum0) ((sum0 - logDeriv riemannZeta₁ s₀) + logDeriv riemannZeta₁ s₀),
      norm_sub_rev sum0 (logDeriv riemannZeta₁ s₀) ▸
        norm_add_le (sum0 - logDeriv riemannZeta₁ s₀) (logDeriv riemannZeta₁ s₀)]
  have hld_s : ‖logDeriv riemannZeta s‖ ≤ 300 * M + 2 * η⁻¹ + 2 * C₀ + 3 := by
    rw [show logDeriv riemannZeta s = logDeriv riemannZeta₁ s - (s - 1)⁻¹ by
      rw [← logDeriv_riemannZeta_add_inv_sub_one_eq hs₁_ne1 hζ_ne]; ring]
    linarith [norm_sub_le (logDeriv riemannZeta₁ s) (s - 1)⁻¹, norm_inv_sub_one_le_one him]
  calc ‖logDeriv riemannZeta s‖ ≤ 300 * ((12 + A) * L₃) + 2 * (A * L₃) + C₀ * L₃ +
        (3 / 2 : ℝ) * L₃ := by linarith [hM_le, hη_inv_le, (by nlinarith : C₀ ≤ (C₀ / 2) * L₃),
          (by linarith : (3 : ℝ) ≤ (3 / 2 : ℝ) * L₃)]
    _ ≤ (300 * (12 + A) + 2 * A + C₀ + 2) * L₃ := by linarith [hL₃_ge2]

/-- **Montgomery–Vaughan logarithmic-derivative bound** in the classical zero-free region:
there exist constants `0 < c ≤ 1 / 4` and `0 < C` such that for all `s : ℂ` with `1 ≤ |s.im|`
and `1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re ≤ 2`, we have `riemannZeta s ≠ 0` and
`‖logDeriv riemannZeta s‖ ≤ C * (Real.log (|s.im| + 3) + 2)`. -/
theorem exists_riemannZeta_zeroFree_logDeriv_le :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s : ℂ, 1 ≤ |s.im| → 1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 →
        riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ C * (Real.log (|s.im| + 3) + 2) := by
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ := PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  let c : ℝ := min (1 / 16) (c_zf / 20)
  let A : ℝ := 16 + 20 / c_zf
  let C : ℝ := 300 * (12 + A) + 2 * A + C₀ + 2
  refine ⟨c, C, lt_min (by norm_num) (by positivity),
    by linarith [min_le_left (1 / 16 : ℝ) (c_zf / 20)], by positivity, fun s him hs_lo _ ↦ ?_⟩
  let t : ℝ := s.im
  let L₃ : ℝ := Real.log (|t| + 3) + 2
  let L₄ : ℝ := Real.log (|t| + 4) + 2
  have hL₃_ge2 : 2 ≤ L₃ := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ |t| + 3)]
  have hL₄_le : L₄ ≤ 2 * L₃ := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h1 := (Real.log_le_log (by positivity) (by linarith [abs_nonneg t] :
      |t| + 4 ≤ 2 * (|t| + 3))).trans_eq (Real.log_mul two_ne_zero (by positivity))
    dsimp only [L₃, L₄]; linarith
  have hL₄_pos : 0 < L₄ := by linarith [hL₃_ge2, (by linarith [Real.log_nonneg (by
    linarith [abs_nonneg t] : (1 : ℝ) ≤ |t| + 4)] : 2 ≤ L₄)]
  have hζ_ne : riemannZeta s ≠ 0 := hzf s (by
    have hdiv : c / L₃ ≤ c_zf / L₃ := div_le_div_of_nonneg_right
      (by linarith [min_le_right (1 / 16 : ℝ) (c_zf / 20)]) (by positivity)
    dsimp only [t, L₃] at hdiv; linarith)
  refine ⟨hζ_ne, ?_⟩
  let η : ℝ := min (1 / 32) (c_zf / (10 * L₄))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_zf : 10 * η ≤ c_zf / L₄ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by field_simp)
  have hc_div_le_η : c / L₃ ≤ η := by
    refine le_min ?_ ?_
    · calc c / L₃ ≤ (1 / 16) / 2 :=
              div_le_div₀ (by norm_num) (min_le_left _ _) zero_lt_two hL₃_ge2
        _ = 1 / 32 := by norm_num
    · calc c / L₃ ≤ (c_zf / 20) / (L₄ / 2) :=
              div_le_div₀ (by positivity) (min_le_right _ _) (by positivity) (by linarith)
        _ = c_zf / (10 * L₄) := by field_simp; ring
  have h1_sub_η : 1 - η ≤ s.re := by dsimp only [t, L₃] at hc_div_le_η; linarith
  have hη_inv_le : η⁻¹ ≤ A * L₃ := by
    have hlow : (A * L₃)⁻¹ ≤ η := le_min (by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [(by dsimp only [A]; linarith [div_pos (by norm_num : (0 : ℝ) < 20) hc_zf_pos] :
        16 ≤ A)]) (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h20 : 20 / c_zf ≤ A := by dsimp only [A]; linarith
      have h1 : c_zf * (20 / c_zf * L₃) = 20 * L₃ := by field_simp
      nlinarith)
    exact (inv_anti₀ (by positivity) hlow).trans_eq (inv_inv _)
  have hC₀' : ∀ z : ℂ, 1 < z.re → ‖logDeriv riemannZeta z‖ ≤ (z.re - 1)⁻¹ + C₀ := fun z hz ↦ by
    simpa [DirichletCharacter.LFunction_modOne_eq] using hC₀ 1 1 z hz
  by_cases hright : 1 + η ≤ s.re
  · have hCA : A + C₀ / 2 ≤ C := by dsimp only [C]; linarith [(by positivity : 0 < A)]
    exact (by linarith [hC₀' s (by linarith), inv_anti₀ hη_pos (by linarith : η ≤ s.re - 1),
      (by nlinarith : C₀ ≤ (C₀ / 2) * L₃)] : ‖logDeriv riemannZeta s‖ ≤ (A + C₀ / 2) * L₃).trans
      (mul_le_mul_of_nonneg_right hCA (by positivity))
  · exact logDeriv_riemannZeta_strip_near_one_le hc_zf_pos hC₀_nn hzf hC₀' (by positivity)
      him hζ_ne hη_pos (min_le_left _ _) hη_le_zf h1_sub_η (not_le.mp hright)
      hη_inv_le hL₃_ge2 hL₄_le

private lemma hasDerivAt_log_normSq_riemannZeta {t u : ℝ} (ht : 1 ≤ |t|)
    (hζ : riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log (Complex.normSq (riemannZeta ((y : ℂ) + (t : ℂ) * I))))
      (2 * (logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)).re) u := by
  let z : ℝ → ℂ := fun y ↦ (y : ℂ) + (t : ℂ) * I
  have hz_ne1 : z u ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp only [z, add_im, ofReal_im, mul_im, I_re, mul_zero,
      ofReal_re, I_im, mul_one, zero_add, add_zero, one_im] at this
    rw [this, abs_zero] at ht; linarith
  have hcomp_c : HasDerivAt (fun w : ℂ ↦ riemannZeta (w + (t : ℂ) * I))
      (deriv riemannZeta (z u)) (u : ℂ) := by
    simpa only [z, Function.comp_def, mul_one] using!
      (differentiableAt_riemannZeta hz_ne1).hasDerivAt.comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).add_const _)
  have hf_d : HasDerivAt (fun y : ℝ ↦ riemannZeta (z y)) (deriv riemannZeta (z u)) u :=
    hcomp_c.comp_ofReal
  have hre_d : HasDerivAt (fun y : ℝ ↦ (riemannZeta (z y)).re) (deriv riemannZeta (z u)).re u := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hf_d
  have him_d : HasDerivAt (fun y : ℝ ↦ (riemannZeta (z y)).im) (deriv riemannZeta (z u)).im u := by
    simpa only [Function.comp_def, Complex.imCLM_apply] using!
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hf_d
  have hns_d := (((hre_d.mul hre_d).add (him_d.mul him_d)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ Complex.normSq_apply (riemannZeta (z y)))).congr_deriv
    (by ring : _ = 2 * ((riemannZeta (z u)).re * (deriv riemannZeta (z u)).re +
      (riemannZeta (z u)).im * (deriv riemannZeta (z u)).im))
  refine (hns_d.log (Complex.normSq_pos.mpr hζ).ne').congr_deriv ?_
  rw [logDeriv_apply, Complex.div_re]; ring

private lemma norm_inv_riemannZeta_le_exp_mul_of_logDeriv {t a b K : ℝ} (ht : 1 ≤ |t|)
    (hab : a ≤ b)
    (hstrip : ∀ u ∈ Set.Icc a b, riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      ‖logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ ≤ K) :
    ‖(riemannZeta ((a : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
      Real.exp (K * (b - a)) * ‖(riemannZeta ((b : ℂ) + (t : ℂ) * I))⁻¹‖ := by
  let h : ℝ → ℝ := fun y ↦ Real.log (Complex.normSq (riemannZeta ((y : ℂ) + (t : ℂ) * I)))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b) (C := 2 * K)
    (fun u hu ↦ (hasDerivAt_log_normSq_riemannZeta ht (hstrip u hu).1).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans (hstrip u (Set.Ico_subset_Icc_self hu)).2) zero_le_two)
    b (Set.right_mem_Icc.mpr hab)
  have hlog_eq : ∀ x : ℝ, h x = 2 * Real.log ‖riemannZeta ((x : ℂ) + (t : ℂ) * I)‖ := fun x ↦ by
    dsimp only [h]; rw [Complex.normSq_eq_norm_sq, Real.log_pow]; norm_num
  have hdiff_le : h b - h a ≤ 2 * K * (b - a) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hmvt)
  have hexp := Real.exp_le_exp.mpr (show Real.log ‖(riemannZeta ((a : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
      K * (b - a) + Real.log ‖(riemannZeta ((b : ℂ) + (t : ℂ) * I))⁻¹‖ by
    rw [hlog_eq a, hlog_eq b] at hdiff_le; rw [norm_inv, norm_inv, Real.log_inv, Real.log_inv]
    linarith)
  rwa [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (inv_ne_zero (hstrip a
    (Set.left_mem_Icc.mpr hab)).1)), Real.exp_log (norm_pos_iff.mpr (inv_ne_zero (hstrip b
    (Set.right_mem_Icc.mpr hab)).1))] at hexp

/-- **Montgomery–Vaughan reciprocal bound** in the classical zero-free region: there exist
constants `0 < c ≤ 1 / 4` and `0 < C` such that for all `s : ℂ` with `1 ≤ |s.im|` and
`1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re`, we have `riemannZeta s ≠ 0` and
`‖(riemannZeta s)⁻¹‖ ≤ C * (Real.log (|s.im| + 3) + 2)`. -/
theorem exists_riemannZeta_zeroFree_inv_norm_le :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s : ℂ, 1 ≤ |s.im| → 1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re →
        riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ C * (Real.log (|s.im| + 3) + 2) := by
  obtain ⟨c, C₁, hc_pos, hc_le4, hC₁_pos, hld⟩ := exists_riemannZeta_zeroFree_logDeriv_le
  let C : ℝ := Real.exp (2 * C₁ * c) * max 2 (1 / c + 1)
  refine ⟨c, C, hc_pos, hc_le4, mul_pos (Real.exp_pos _) (by positivity), fun s him hs_lo ↦ ?_⟩
  let t : ℝ := s.im
  let L : ℝ := Real.log (|t| + 3) + 2
  have hL_ge2 : 2 ≤ L := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ |t| + 3)]
  let η : ℝ := c / L
  have hη_pos : 0 < η := div_pos hc_pos (by positivity)
  have hη_le8 : η ≤ 1 / 8 := by
    calc c / L ≤ (1 / 4) / 2 := div_le_div₀ (by norm_num) hc_le4 zero_lt_two hL_ge2
      _ = 1 / 8 := by norm_num
  have hexp_ge1 : 1 ≤ Real.exp (2 * C₁ * c) := Real.one_le_exp (by positivity)
  have hge_bd : ∀ z : ℂ, 1 + η ≤ z.re → ‖(riemannZeta z)⁻¹‖ ≤ (1 / c + 1) * L := fun z hz ↦ by
    have hbd := PolynomialSiegelWalfisz.norm_inv_riemannZeta_le (s := z) (by linarith)
    have hinv : (z.re - 1)⁻¹ ≤ η⁻¹ := inv_anti₀ hη_pos (by linarith)
    have hη_inv : η⁻¹ = (1 / c) * L := by dsimp only [η]; field_simp
    linarith
  by_cases hre2 : 2 ≤ s.re
  · refine ⟨riemannZeta_ne_zero_of_one_le_re (by linarith), ?_⟩
    have h2le : 2 ≤ C := by
      dsimp only [C]; simpa using mul_le_mul hexp_ge1 (le_max_left 2 (1 / c + 1)) zero_le_two
        (by positivity)
    rw [norm_inv]; exact (inv_norm_riemannZeta_le_four_of_two_le_re hre2).trans (by nlinarith)
  · by_cases hre1 : 1 + η ≤ s.re
    · refine ⟨riemannZeta_ne_zero_of_one_le_re (by linarith), ?_⟩
      have h1le : 1 / c + 1 ≤ C := by
        dsimp only [C]; simpa using mul_le_mul hexp_ge1 (le_max_right 2 (1 / c + 1))
          (by positivity) (by positivity)
      exact (hge_bd s hre1).trans (by gcongr)
    · push Not at hre1
      have hstrip : ∀ u ∈ Set.Icc s.re (1 + η), riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0 ∧
          ‖logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * L := fun u hu ↦ by
        have hlo_u : 1 - c / (Real.log (|((u : ℂ) + (t : ℂ) * I).im| + 3) + 2) ≤
            ((u : ℂ) + (t : ℂ) * I).re := by simpa [t, L] using hs_lo.trans hu.1
        simpa [t, L] using hld ((u : ℂ) + (t : ℂ) * I) (by simpa [t] using him) hlo_u
          (by simp; linarith [hu.2, hη_le8])
      have hs_eq : (s.re : ℂ) + (t : ℂ) * I = s := by apply Complex.ext <;> simp [t]
      refine ⟨hs_eq ▸ (hstrip s.re (Set.left_mem_Icc.mpr hre1.le)).1, ?_⟩
      have hmvt := hs_eq ▸ norm_inv_riemannZeta_le_exp_mul_of_logDeriv (t := t) him hre1.le hstrip
      have hexp_bd : Real.exp (C₁ * L * (1 + η - s.re)) ≤ Real.exp (2 * C₁ * c) := by
        refine Real.exp_le_exp.mpr ?_
        calc C₁ * L * (1 + η - s.re) ≤ C₁ * L * (2 * η) :=
              mul_le_mul_of_nonneg_left (by dsimp only [η]; linarith)
                (mul_nonneg hC₁_pos.le (by positivity))
          _ = 2 * C₁ * c := by dsimp only [η]; field_simp
      calc ‖(riemannZeta s)⁻¹‖
          ≤ Real.exp (C₁ * L * (1 + η - s.re)) *
              ‖(riemannZeta (((1 + η : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ := hmvt
        _ ≤ Real.exp (2 * C₁ * c) * ((1 / c + 1) * L) := mul_le_mul hexp_bd
            (hge_bd (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (by simp)) (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (2 * C₁ * c) * (max 2 (1 / c + 1) * L) := by gcongr; exact le_max_right _ _
        _ = C * L := by dsimp only [C]; ring

/-- Holomorphicity of `(s - 1) / riemannZeta₁ s` on any set where `riemannZeta₁` is nonvanishing. -/
theorem differentiableOn_sub_one_div_riemannZeta₁_of_ne_zero {U : Set ℂ}
    (hne : ∀ s ∈ U, riemannZeta₁ s ≠ 0) :
    DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) / riemannZeta₁ s) U :=
  (differentiable_id.sub_const 1).differentiableOn.div
    differentiable_riemannZeta₁.differentiableOn hne

/-- **Regularized reciprocal bound across `s = 1`**: there exist constants `0 < c ≤ 1 / 4` and
`0 < C` such that for all `s : ℂ` with `1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re ≤ 2`, we have
`riemannZeta₁ s ≠ 0`, `‖(s - 1) / riemannZeta₁ s‖ ≤ C * (Real.log (|s.im| + 3) + 2)`, and
`(s - 1) / riemannZeta₁ s = (riemannZeta s)⁻¹` whenever `s ≠ 1`. -/
theorem exists_riemannZeta₁_zeroFree_inv_norm_le :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s : ℂ, 1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 →
        riemannZeta₁ s ≠ 0 ∧
        ‖(s - 1) / riemannZeta₁ s‖ ≤ C * (Real.log (|s.im| + 3) + 2) ∧
        (s ≠ 1 → (s - 1) / riemannZeta₁ s = (riemannZeta s)⁻¹) := by
  obtain ⟨c₂, C₂, hc₂_pos, hc₂_le4, hC₂_pos, hinv⟩ := exists_riemannZeta_zeroFree_inv_norm_le
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ := PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region
  let c : ℝ := min c₂ (c_zf / 2)
  have hc_pos : 0 < c := lt_min hc₂_pos (by positivity)
  let δ₀ : ℝ := c / (Real.log 3 + 2)
  have hlog4_le : Real.log 4 + 2 ≤ 2 * (Real.log 3 + 2) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos zero_lt_two, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  have hδ₀_le : δ₀ ≤ c_zf / (Real.log 4 + 2) := by
    calc c / (Real.log 3 + 2) ≤ (c_zf / 2) / ((Real.log 4 + 2) / 2) :=
          div_le_div₀ (by positivity) (min_le_right _ _) (by positivity) (by linarith)
      _ = c_zf / (Real.log 4 + 2) := by field_simp
  let K : Set ℂ := Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-1 : ℝ) 1
  have hK_ne : ∀ z ∈ K, riemannZeta₁ z ≠ 0 := fun z hz ↦ by
    rcases eq_or_ne z 1 with rfl | hz1
    · simp
    · rw [Complex.mem_reProdIm] at hz
      have hlog_le : Real.log (|z.im| + 3) ≤ Real.log 4 :=
        Real.log_le_log (by positivity) (by linarith [abs_le.mpr hz.2])
      have hdiv : c_zf / (Real.log 4 + 2) ≤ c_zf / (Real.log (|z.im| + 3) + 2) :=
        div_le_div_of_nonneg_left hc_zf_pos.le (by
          linarith [Real.log_nonneg (by linarith [abs_nonneg z.im] : (1 : ℝ) ≤ |z.im| + 3)])
          (by linarith)
      exact (riemannZeta₁_eq_zero_iff hz1).not.mpr (hzf z (by linarith [hz.1.1]))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    ((continuous_id.sub continuous_const).continuousOn.div
      differentiable_riemannZeta₁.continuous.continuousOn hK_ne)
  let C : ℝ := max C₂ (max 1 M₁ / 2)
  refine ⟨c, C, hc_pos, (min_le_left _ _).trans hc₂_le4, lt_max_of_lt_left hC₂_pos,
    fun s hs_lo hs_hi ↦ ?_⟩
  have hdiv_eq : s ≠ 1 → (s - 1) / riemannZeta₁ s = (riemannZeta s)⁻¹ := fun hs1 ↦ by
    rw [riemannZeta_eq_inv_sub_mul hs1, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have hL_ge2 : 2 ≤ Real.log (|s.im| + 3) + 2 := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ |s.im| + 3)]
  by_cases him : 1 ≤ |s.im|
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at him; norm_num at him
    have hdiv : c / (Real.log (|s.im| + 3) + 2) ≤ c₂ / (Real.log (|s.im| + 3) + 2) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
    obtain ⟨hζ_ne, hbd⟩ := hinv s him (by linarith)
    refine ⟨(riemannZeta₁_eq_zero_iff hs1).not.mpr hζ_ne, ?_, hdiv_eq⟩
    rw [hdiv_eq hs1]; exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · push Not at him
    have hsK : s ∈ K := by
      rw [Complex.mem_reProdIm]
      have hlog3 : Real.log 3 ≤ Real.log (|s.im| + 3) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
      have hdiv : c / (Real.log (|s.im| + 3) + 2) ≤ δ₀ :=
        div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith)
      exact ⟨⟨by linarith, hs_hi⟩, abs_le.mp him.le⟩
    refine ⟨hK_ne s hsK, ?_, hdiv_eq⟩
    calc ‖(s - 1) / riemannZeta₁ s‖ ≤ M₁ := hM₁ s hsK
      _ ≤ (max 1 M₁ / 2) * 2 := by linarith [le_max_right (1 : ℝ) M₁]
      _ ≤ C * (Real.log (|s.im| + 3) + 2) :=
          mul_le_mul (le_max_right _ _) hL_ge2 zero_le_two (by positivity)

/-- Complex differentiability of `(s - 1) / riemannZeta₁ s` on an open zero-free strip
`{s : ℂ | 1 - c / (Real.log (|s.im| + 3) + 2) < s.re ∧ s.re < 2}`. -/
theorem differentiableOn_sub_one_div_riemannZeta₁ :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
      DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) / riemannZeta₁ s)
        {s : ℂ | 1 - c / (Real.log (|s.im| + 3) + 2) < s.re ∧ s.re < 2} := by
  obtain ⟨c, _, hc, hc4, _, hbd⟩ := exists_riemannZeta₁_zeroFree_inv_norm_le
  exact ⟨c, hc, hc4, differentiableOn_sub_one_div_riemannZeta₁_of_ne_zero fun s hs ↦
    (hbd s hs.1.le hs.2.le).1⟩

/-- Combined box form of `exists_riemannZeta₁_zeroFree_inv_norm_le`: for `T ≥ 0` and
`r ≤ c / (Real.log (T + 3) + 2)`, `(s - 1) / riemannZeta₁ s` is complex-differentiable and
bounded by `C * (Real.log (T + 3) + 2)` on the closed rectangle `[1 - r, 2] × [-T, T]`. -/
theorem exists_riemannZeta₁_zeroFree_box :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < C ∧
      ∀ T r : ℝ, 0 ≤ T → r ≤ c / (Real.log (T + 3) + 2) →
        DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) / riemannZeta₁ s)
          (Set.Icc (1 - r) 2 ×ℂ Set.Icc (-T) T) ∧
        ∀ s ∈ Set.Icc (1 - r) 2 ×ℂ Set.Icc (-T) T,
          riemannZeta₁ s ≠ 0 ∧
          ‖(s - 1) / riemannZeta₁ s‖ ≤ C * (Real.log (T + 3) + 2) ∧
          (s ≠ 1 → (s - 1) / riemannZeta₁ s = (riemannZeta s)⁻¹) := by
  obtain ⟨c, C, hc_pos, hc_le4, hC_pos, hbd⟩ := exists_riemannZeta₁_zeroFree_inv_norm_le
  refine ⟨c, C, hc_pos, hc_le4, hC_pos, fun T r _ hr ↦ ?_⟩
  have hmem : ∀ s ∈ Set.Icc (1 - r) 2 ×ℂ Set.Icc (-T) T,
      1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re ∧ s.re ≤ 2 ∧
      Real.log (|s.im| + 3) + 2 ≤ Real.log (T + 3) + 2 := fun s hs ↦ by
    rw [Complex.mem_reProdIm] at hs
    have hlog_le : Real.log (|s.im| + 3) ≤ Real.log (T + 3) :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith [abs_le.mpr hs.2])
    have hdiv : c / (Real.log (T + 3) + 2) ≤ c / (Real.log (|s.im| + 3) + 2) :=
      div_le_div_of_nonneg_left hc_pos.le (by
        linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ |s.im| + 3)])
        (by linarith)
    exact ⟨by linarith [hs.1.1], hs.1.2, by linarith⟩
  refine ⟨differentiableOn_sub_one_div_riemannZeta₁_of_ne_zero fun s hs ↦
    (hbd s (hmem s hs).1 (hmem s hs).2.1).1, fun s hs ↦ ?_⟩
  obtain ⟨hne, hnorm, heq⟩ := hbd s (hmem s hs).1 (hmem s hs).2.1
  exact ⟨hne, hnorm.trans (mul_le_mul_of_nonneg_left (hmem s hs).2.2 hC_pos.le), heq⟩

/-- Non-vacuity witness at `s = 2 + I` for all `0 < c`: `ζ(2 + I) ≠ 0` and `‖ζ(2 + I)⁻¹‖ ≤ 4`. -/
theorem riemannZeta_two_add_I_witness {c : ℝ} (hc : 0 < c) :
    1 ≤ |((2 : ℂ) + I).im| ∧
      1 - c / (Real.log (|((2 : ℂ) + I).im| + 3) + 2) ≤ ((2 : ℂ) + I).re ∧
      ((2 : ℂ) + I).re ≤ 2 ∧ riemannZeta ((2 : ℂ) + I) ≠ 0 ∧
      ‖(riemannZeta ((2 : ℂ) + I))⁻¹‖ ≤ 4 := by
  have him : |((2 : ℂ) + I).im| = 1 := by simp
  have hdiv : 0 ≤ c / (Real.log (1 + 3 : ℝ) + 2) := div_nonneg hc.le
    (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 + 3)])
  refine ⟨by linarith, by rw [him]; simp; linarith, by simp,
    riemannZeta_ne_zero_of_one_le_re (by simp), ?_⟩
  rw [norm_inv]; exact inv_norm_riemannZeta_le_four_of_two_le_re (by simp)

/-- Joint domain inhabitation witness across all regimes: exhibits points strictly inside the
critical strip (`Re s < 1`, `|Im s| = 1`) and at the pole regularization point `s = 1` inside
the box `[1 - r, 2] × [-1, 1]`. -/
theorem exists_zeroFree_witnesses :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < C ∧
      let r : ℝ := c / (Real.log 4 + 2)
      let s_strip : ℂ := ((1 - r : ℝ) : ℂ) + I
      s_strip.re < 1 ∧ 1 ≤ |s_strip.im| ∧
        1 - c / (Real.log (|s_strip.im| + 3) + 2) ≤ s_strip.re ∧ s_strip.re ≤ 2 ∧
        riemannZeta s_strip ≠ 0 ∧
        ‖(riemannZeta s_strip)⁻¹‖ ≤ C * (Real.log (|s_strip.im| + 3) + 2) ∧
        ((1 : ℂ) ∈ Set.Icc (1 - r) 2 ×ℂ Set.Icc (-1 : ℝ) 1) ∧
        riemannZeta₁ 1 = 1 ∧ ((1 : ℂ) - 1) / riemannZeta₁ 1 = 0 := by
  obtain ⟨c, C, hc_pos, hc_le4, hC_pos, hbd⟩ := exists_riemannZeta₁_zeroFree_inv_norm_le
  let r : ℝ := c / (Real.log 4 + 2)
  have hr_pos : 0 < r := div_pos hc_pos (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  let s_strip : ℂ := ((1 - r : ℝ) : ℂ) + I
  have hre : s_strip.re = 1 - r := by simp [s_strip]
  have him : s_strip.im = 1 := by simp [s_strip]
  have hne1 : s_strip ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s_strip] at this
  have hs_lo : 1 - c / (Real.log (|s_strip.im| + 3) + 2) ≤ s_strip.re := by
    rw [hre, him, abs_one]; dsimp only [r]; norm_num
  obtain ⟨hζ₁_ne, hnorm, heq⟩ := hbd s_strip hs_lo (by linarith)
  refine ⟨c, C, hc_pos, hc_le4, hC_pos, ?_⟩; dsimp only
  refine ⟨by linarith, by rw [him, abs_one], hs_lo, by linarith, (riemannZeta₁_eq_zero_iff
    hne1).not.mp hζ₁_ne, by rwa [← heq hne1], ?_, riemannZeta₁_one, by simp⟩
  rw [Complex.mem_reProdIm]; exact ⟨⟨by simp; linarith, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end RiemannZeta
