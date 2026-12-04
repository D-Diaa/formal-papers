/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.LSeries.DirichletPolyMoments

import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.NumberTheory.ZetaMoments.PerronLogShift
import all PaperLib.NumberTheory.LSeries.SelbergZeroDensity
import all PaperLib.NumberTheory.ZetaMoments.HadamardShift

/-!
# Truncated Perron-Hadamard Formulas and Selberg's Local Zero-Free Abscissa

This module establishes the truncated Perron difference formula, the symmetric Hadamard
partial-fraction bound, Selberg's local zero-free abscissa `selbergLocalSigma`, and the paired
Hadamard kernel absorption inequalities on `[T - 1, 2 * T + 1]` in `namespace PaperLib.LSeries`.

## Main definitions

- `PaperLib.LSeries.hadamardPairedKernel`: symmetric Hadamard real-part kernel.
- `PaperLib.LSeries.selbergLocalSigma`: Selberg's local zero-free abscissa `σ₁(T, x, t)`.
- `PaperLib.LSeries.selbergZeroWeight`: positive domination weight `W(u₁, d, Δ)`.

## Main results

- `PaperLib.LSeries.exists_truncated_perron_logDeriv_diff`: truncated Perron difference formula.
- `PaperLib.LSeries.exists_truncated_hadamard_re_logDeriv`: symmetric Hadamard representation.
- `PaperLib.LSeries.selbergLocalSigma_bounds`, `PaperLib.LSeries.abs_im_sub_gt_of_dist_gt_half`:
  range, measurability, and zero-separation properties of `selbergLocalSigma`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §§6–7.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §§14.20–14.22.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.LSeries

/-! ### 1. Zero Reflection Involution `ρ ↦ 1 - conj ρ` and `1 / ‖w σ‖ ^ 3` Integral -/

private noncomputable def zeroReflConj (ρ : ℂ) : ℂ :=
  1 - conj ρ

private lemma zeroReflConj_involutive (ρ : ℂ) : zeroReflConj (zeroReflConj ρ) = ρ := by
  dsimp [zeroReflConj]
  rw [map_sub, map_one, conj_conj]
  ring

private lemma zeroReflConj_re (ρ : ℂ) : (zeroReflConj ρ).re = 1 - ρ.re := by
  simp [zeroReflConj]

private lemma zeroReflConj_im (ρ : ℂ) : (zeroReflConj ρ).im = ρ.im := by
  simp [zeroReflConj]

private lemma riemannZeta_eq_zero_of_zeroReflConj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hζ : riemannZeta ρ = 0) : riemannZeta (zeroReflConj ρ) = 0 := by
  have hρ_ne0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at h0; linarith
  have h1_ne0 : 1 - ρ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hΛ : completedRiemannZeta ρ = 0 := by
    have hdef := riemannZeta_def_of_ne_zero hρ_ne0
    rw [hζ] at hdef
    exact (div_eq_zero_iff.mp hdef.symm).resolve_right
      (Complex.Gammaℝ_ne_zero_of_re_pos h0)
  have hΛ1 : completedRiemannZeta (1 - ρ) = 0 := by
    rwa [completedRiemannZeta_one_sub]
  have hζ1 : riemannZeta (1 - ρ) = 0 := by
    rw [riemannZeta_def_of_ne_zero h1_ne0, hΛ1, zero_div]
  have heq : zeroReflConj ρ = conj (1 - ρ) := by
    dsimp [zeroReflConj]; rw [map_sub, map_one]
  rw [heq, riemannZeta_conj, hζ1, _root_.map_zero]

private lemma mem_zetaZerosInBox_zeroReflConj {H : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 H) :
    zeroReflConj ρ ∈ RiemannZeta.zetaZerosInBox 0 H := by
  obtain ⟨h0, h1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
  exact RiemannZeta.mem_zetaZerosInBox.mpr
    ⟨riemannZeta_eq_zero_of_zeroReflConj h0 h1 hζ,
      by rw [zeroReflConj_re]; linarith,
      by rw [zeroReflConj_re]; linarith,
      by rwa [zeroReflConj_im]⟩

private lemma zetaZeroOrder_zeroReflConj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    RiemannZeta.zetaZeroOrder (zeroReflConj ρ) = RiemannZeta.zetaZeroOrder ρ := by
  have heq : zeroReflConj ρ = conj (1 - ρ) := by
    dsimp [zeroReflConj]; rw [map_sub, map_one]
  have h1_lo : 0 < (1 - ρ).re := by simp; linarith
  have h1_hi : (1 - ρ).re < 1 := by simp; linarith
  rw [heq, zetaZeroOrder_conj, ← RiemannZeta.zetaZeroMult_eq_zetaZeroOrder h1_lo h1_hi,
    Nat.ExplicitPrimeAbundancy.zetaZeroMult_one_sub,
    RiemannZeta.zetaZeroMult_eq_zetaZeroOrder h0 h1]

private lemma re_pos_of_mem_closedBall_zetaZeros {t : ℝ} (ht : 10 ≤ |t|) {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4) :
    0 < ρ.re ∧ ρ.re < 1 := by
  obtain ⟨hball, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
  rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | hstrip
  · exfalso
    have him_diff : |ρ.im - t| ≤ 4 := by
      have h := Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (t : ℂ) * I))
      have hd : ‖ρ - ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 4 := by
        simpa only [mem_closedBall, dist_eq_norm] using hball
      simpa using h.trans hd
    have him_ne : ρ.im ≠ 0 := fun h0 ↦ by
      rw [h0, zero_sub, abs_neg] at him_diff; linarith
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h] at hle; norm_num at hle
    have hζ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁
    set w : ℂ := 1 - ρ
    have hw_re : 3 ≤ w.re := by simp [w]; linarith
    have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [show 1 - w = ρ by simp [w], hζ] at hfe
    have hζw := riemannZeta_ne_zero_of_one_le_re (s := w) (by linarith)
    have hΓw := Complex.Gamma_ne_zero_of_re_pos (s := w) (by linarith)
    have hpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := fun hc ↦ by
      rw [Complex.cos_eq_zero_iff] at hc
      rcases hc with ⟨k, hk⟩
      have him := congrArg Complex.im hk
      have him0 : ρ.im = 0 := by
        simpa [w, Complex.div_ofNat_im, Real.pi_ne_zero] using him
      exact him_ne him0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓw) hcos)
      hζw hfe.symm
  · exact hstrip

private lemma integral_inv_norm_sub_cube_le {a b : ℝ} (_hab : a ≤ b) (ρ : ℂ) (t : ℝ)
    (hΔ : t - ρ.im ≠ 0) :
    (∫ σ in a..b, (1 : ℝ) / ‖ρ - ((σ : ℂ) + (t : ℂ) * I)‖ ^ 3) ≤ 2 / (t - ρ.im) ^ 2 := by
  set β : ℝ := ρ.re
  set Δ : ℝ := t - ρ.im
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hnorm_eq : ∀ σ : ℝ,
      ‖ρ - ((σ : ℂ) + (t : ℂ) * I)‖ = Real.sqrt ((σ - β) ^ 2 + Δ ^ 2) := fun σ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add, β, Δ]
    ring
  let F : ℝ → ℝ := fun σ ↦ (σ - β) / (Δ ^ 2 * Real.sqrt ((σ - β) ^ 2 + Δ ^ 2))
  have hF_deriv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt F ((1 : ℝ) / (Real.sqrt ((σ - β) ^ 2 + Δ ^ 2)) ^ 3) σ := by
    intro σ _
    set D : ℝ := (σ - β) ^ 2 + Δ ^ 2
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hsq_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hd_num : HasDerivAt (fun x : ℝ ↦ x - β) 1 σ := (hasDerivAt_id' σ).sub_const β
    have hd_D : HasDerivAt (fun x : ℝ ↦ (x - β) ^ 2 + Δ ^ 2) (2 * (σ - β)) σ := by
      simpa [mul_one] using ((hd_num.pow 2).add_const (Δ ^ 2))
    have hd_sq : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((x - β) ^ 2 + Δ ^ 2))
        ((σ - β) / Real.sqrt D) σ := by
      refine (hd_D.sqrt hD_pos.ne').congr_deriv ?_
      dsimp [D]; field_simp [hsq_pos.ne']
    have hd_den : HasDerivAt (fun x : ℝ ↦ Δ ^ 2 * Real.sqrt ((x - β) ^ 2 + Δ ^ 2))
        (Δ ^ 2 * ((σ - β) / Real.sqrt D)) σ := hd_sq.const_mul (Δ ^ 2)
    refine (hd_num.div hd_den (mul_ne_zero hΔ2_pos.ne' hsq_pos.ne')).congr_deriv ?_
    have hsq2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    dsimp only [D] at hsq_pos hsq2 ⊢
    field_simp [hΔ2_pos.ne', hsq_pos.ne']
    rw [hsq2]
    ring
  have hc_int : Continuous (fun σ : ℝ ↦ (1 : ℝ) / (Real.sqrt ((σ - β) ^ 2 + Δ ^ 2)) ^ 3) := by
    refine continuous_const.div ?_ fun σ ↦ pow_ne_zero 3
      (Real.sqrt_pos.mpr (by positivity)).ne'
    fun_prop
  have hcongr : (∫ σ in a..b, (1 : ℝ) / ‖ρ - ((σ : ℂ) + (t : ℂ) * I)‖ ^ 3) =
      ∫ σ in a..b, (1 : ℝ) / (Real.sqrt ((σ - β) ^ 2 + Δ ^ 2)) ^ 3 :=
    intervalIntegral.integral_congr fun σ _ ↦ by rw [hnorm_eq σ]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hc_int.intervalIntegrable a b)]
  have hF_bd : ∀ σ : ℝ, |F σ| ≤ 1 / Δ ^ 2 := fun σ ↦ by
    have hrt_pos : 0 < Real.sqrt ((σ - β) ^ 2 + Δ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hΔ2_pos)
    dsimp [F]
    rw [abs_div, abs_mul, abs_of_pos hΔ2_pos, abs_of_pos hrt_pos]
    have hle : |σ - β| ≤ Real.sqrt ((σ - β) ^ 2 + Δ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Δ])
    calc |σ - β| / (Δ ^ 2 * Real.sqrt ((σ - β) ^ 2 + Δ ^ 2))
        ≤ Real.sqrt ((σ - β) ^ 2 + Δ ^ 2) / (Δ ^ 2 * Real.sqrt ((σ - β) ^ 2 + Δ ^ 2)) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = 1 / Δ ^ 2 := by field_simp [hΔ2_pos.ne', hrt_pos.ne']
  calc F b - F a ≤ |F b - F a| := le_abs_self _
    _ ≤ |F b| + |F a| := abs_sub _ _
    _ ≤ 1 / Δ ^ 2 + 1 / Δ ^ 2 := add_le_add (hF_bd b) (hF_bd a)
    _ = 2 / Δ ^ 2 := by ring

/-! ### 2. Truncated Perron Log-Derivative Difference Formula -/

private lemma norm_perron_zero_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T H y : ℝ) (s : ℂ),
      100 ≤ T → 8 * T ≤ H → y ∈ Set.Icc (2 : ℝ) (T ^ (1 / 2 : ℝ)) →
      1 / 2 < s.re → |s.im| ≤ 3 * T →
      ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 H \ RiemannZeta.zetaZerosInBox 0 (8 * T),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (y : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖ ≤ C := by
  obtain ⟨C_ball, hC_ball, hball⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨128 * C_ball + 1, by positivity, fun T H y s hT hH ⟨hy2, hyT⟩ hs_re hs_im ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hy_pos : 0 < y := by linarith
  set S_tail := RiemannZeta.zetaZerosInBox 0 H \ RiemannZeta.zetaZerosInBox 0 (8 * T)
  set M : ℕ := ⌊8 * T⌋₊
  set K : ℕ := ⌈H⌉₊
  have hM_ge : 800 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hmaps : ∀ ρ ∈ S_tail, ⌊|ρ.im|⌋₊ ∈ Finset.Icc M K := fun ρ hρ ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hζ, hlo, hhi, himH⟩ := RiemannZeta.mem_zetaZerosInBox.mp h1
    have hgt : 8 * T < |ρ.im| := by
      by_contra hle; push Not at hle
      exact h2 (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
    exact Finset.mem_Icc.mpr ⟨Nat.floor_mono hgt.le,
      (Nat.floor_mono himH).trans (Nat.floor_le_ceil H)⟩
  have hterm_bd : ∀ ρ ∈ S_tail,
      ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (y : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖ ≤
        4 * y ^ (1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|ρ.im|⌋₊ : ℝ) ^ 2 := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp h1
    have hgt : 8 * T < |ρ.im| := by
      by_contra hle; push Not at hle
      exact h2 (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
    have hpow_le : ‖(y : ℂ) ^ (ρ - s)‖ ≤ y ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, sub_re]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have him_ge : |ρ.im| / 2 ≤ ‖ρ - s‖ := by
      have htri := abs_sub_abs_le_abs_sub ρ.im s.im
      have him_le : |ρ.im - s.im| ≤ ‖ρ - s‖ := by
        simpa only [sub_im] using Complex.abs_im_le_norm (ρ - s)
      linarith
    have hk_pos : (0 : ℝ) < (⌊|ρ.im|⌋₊ : ℝ) := by
      have hkM : M ≤ ⌊|ρ.im|⌋₊ := (Finset.mem_Icc.mp (hmaps ρ hρ)).1
      exact_mod_cast (by omega : 0 < ⌊|ρ.im|⌋₊)
    have hk_le : (⌊|ρ.im|⌋₊ : ℝ) / 2 ≤ ‖ρ - s‖ := by
      have := Nat.floor_le (abs_nonneg ρ.im)
      linarith
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
    calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖(y : ℂ) ^ (ρ - s)‖ / ‖ρ - s‖ ^ 2
        ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * y ^ (1 / 2 : ℝ) / ((⌊|ρ.im|⌋₊ : ℝ) / 2) ^ 2 := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
            (by positivity) (pow_le_pow_left₀ (by positivity) hk_le 2)
      _ = 4 * y ^ (1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|ρ.im|⌋₊ : ℝ) ^ 2 := by
          field_simp [hk_pos.ne']; ring
  have hshell_cnt : ∀ k ∈ Finset.Icc M K,
      ∑ ρ ∈ S_tail.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        2 * C_ball * Real.log ((k : ℝ) + 2) := by
    intro k hk
    set B_pos := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (k : ℂ) * I) 4
    set B_neg := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((-((k : ℝ)) : ℝ) : ℂ) * I) 4
    have hcov : S_tail.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k) ⊆ B_pos ∪ B_neg := by
      intro ρ hρ
      obtain ⟨hρ_tail, hk_eq⟩ := Finset.mem_filter.mp hρ
      have hρ_box := (Finset.mem_sdiff.mp hρ_tail).1
      obtain ⟨h0, h1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ_box
      have hζ := (RiemannZeta.mem_zetaZerosInBox.mp hρ_box).1
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at h1; linarith
      have hζ₁ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
      have hk_lo : (k : ℝ) ≤ |ρ.im| := hk_eq ▸ Nat.floor_le (abs_nonneg _)
      have hk_hi : |ρ.im| < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one _
      rw [Finset.mem_union, RiemannZeta.mem_zetaZerosInClosedBall,
        RiemannZeta.mem_zetaZerosInClosedBall]
      rcases le_or_gt 0 ρ.im with hnn | hneg
      · left
        refine ⟨mem_closedBall.mpr ?_, hζ₁⟩
        rw [dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + (k : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, mul_re, natCast_re, I_re, mul_zero, natCast_im,
            I_im, mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him : |(ρ - ((2 : ℂ) + (k : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, mul_im, natCast_re, I_im, mul_one, natCast_im,
            I_re, mul_zero, add_zero, zero_add]
          rw [abs_of_nonneg hnn] at hk_lo hk_hi
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      · right
        refine ⟨mem_closedBall.mpr ?_, hζ₁⟩
        rw [dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + ((-((k : ℝ)) : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him : |(ρ - ((2 : ℂ) + ((-((k : ℝ)) : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          rw [abs_of_neg hneg] at hk_lo hk_hi
          rw [abs_le]; constructor <;> linarith
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hunion_le : ∑ ρ ∈ S_tail.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k), RiemannZeta.zetaZeroOrder ρ ≤
        (∑ ρ ∈ B_pos, RiemannZeta.zetaZeroOrder ρ) +
          (∑ ρ ∈ B_neg, RiemannZeta.zetaZeroOrder ρ) := by
      have h1 := Finset.sum_le_sum_of_subset (f := RiemannZeta.zetaZeroOrder) hcov
      have h2 := Finset.sum_union_inter (s₁ := B_pos) (s₂ := B_neg) (f := RiemannZeta.zetaZeroOrder)
      omega
    have hcast : ∑ ρ ∈ S_tail.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        ((∑ ρ ∈ B_pos, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
          ((∑ ρ ∈ B_neg, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hunion_le
    have hb1 := hball (k : ℝ)
    have hb2 := hball (-(k : ℝ))
    rw [abs_neg] at hb2
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at hb1 hb2
    rw [Complex.ofReal_natCast] at hb1
    dsimp [B_pos, B_neg] at hcast
    linarith
  have hlog_div_k2 : ∀ k ∈ Finset.Icc M K,
      Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2 ≤
        8 * (1 / Real.sqrt (((k - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hkM : 800 ≤ k := hM_ge.trans (Finset.mem_Icc.mp hk).1
    have hk_ge : (800 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      have hc : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
      linarith
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by rw [hk1_eq]; linarith
    set a : ℝ := Real.sqrt (((k - 1 : ℕ) : ℝ))
    set b : ℝ := Real.sqrt (k : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hk1_pos
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hk_pos
    have ha_le_b : a ≤ b := Real.sqrt_le_sqrt (by rw [hk1_eq]; linarith)
    have hb2_sub : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le, hk1_eq]
      ring
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ 4 * b := by
      have hle_sq : (k : ℝ) + 2 ≤ (2 * b) ^ 2 := by
        dsimp [b]; rw [mul_pow, Real.sq_sqrt hk_pos.le]; linarith
      calc Real.log ((k : ℝ) + 2)
          ≤ Real.log ((2 * b) ^ 2) := Real.log_le_log (by positivity) hle_sq
        _ = 2 * Real.log (2 * b) := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ 2 * (2 * b) :=
            mul_le_mul_of_nonneg_left
              ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) zero_le_two
        _ = 4 * b := by ring
    have htele_step : 1 / ((k : ℝ) * b) ≤ 2 * (1 / a - 1 / b) := by
      have hdiff : 1 / a - 1 / b = 1 / (a * b * (b + a)) := by
        calc 1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
          _ = ((b - a) * (b + a)) / (a * b * (b + a)) := by
              field_simp [(by positivity : b + a ≠ 0)]
          _ = 1 / (a * b * (b + a)) := by
              rw [show (b - a) * (b + a) = b ^ 2 - a ^ 2 by ring, hb2_sub]
      rw [hdiff, show (2 : ℝ) * (1 / (a * b * (b + a))) = 2 / (a * b * (b + a)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hb2_k : b ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      nlinarith [mul_nonneg ha_pos.le hb_pos.le]
    calc Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2
        ≤ (4 * b) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 4 * (1 / ((k : ℝ) * b)) := by
          have hb2_k : b ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
          field_simp [hk_pos.ne', hb_pos.ne']
          nlinarith [hb2_k]
      _ ≤ 4 * (2 * (1 / a - 1 / b)) := mul_le_mul_of_nonneg_left htele_step (by norm_num)
      _ = 8 * (1 / a - 1 / b) := by ring
  have hsum_tele : ∑ k ∈ Finset.Icc M K,
      (1 / Real.sqrt (((k - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (k : ℝ)) ≤
        1 / Real.sqrt (((M - 1 : ℕ) : ℝ)) := by
    by_cases hMK : M ≤ K
    · have hpar : ∀ N : ℕ, M ≤ N →
          ∑ k ∈ Finset.Icc M N,
            (1 / Real.sqrt (((k - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (k : ℝ)) =
            1 / Real.sqrt (((M - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (N : ℝ) := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show Finset.Icc M (m + 1) = insert (m + 1) (Finset.Icc M m) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
          ring
      rw [hpar K hMK]
      linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (K : ℝ) by positivity]
    · rw [Finset.Icc_eq_empty hMK, Finset.sum_empty]
      positivity
  have hy_div_M : y ^ (1 / 2 : ℝ) * (1 / Real.sqrt (((M - 1 : ℕ) : ℝ))) ≤ 1 := by
    have hM_gt : 8 * T - 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (8 * T); linarith
    have hM1_eq : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      have : M - 1 + 1 = M := Nat.sub_add_cancel (by omega)
      have hc : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by exact_mod_cast this
      linarith
    have hT_le_M1 : T ≤ ((M - 1 : ℕ) : ℝ) := by rw [hM1_eq]; linarith
    have hy_le_sqT : y ^ (1 / 2 : ℝ) ≤ Real.sqrt T := by
      calc y ^ (1 / 2 : ℝ) ≤ (T ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hy_pos.le hyT (by norm_num)
        _ = T ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; norm_num
        _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.sqrt T := (Real.sqrt_eq_rpow T).symm
    have hsq_le : Real.sqrt T ≤ Real.sqrt (((M - 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hT_le_M1
    rw [mul_one_div, div_le_one (Real.sqrt_pos.mpr (by linarith))]
    exact hy_le_sqT.trans hsq_le
  calc ‖∑ ρ ∈ S_tail, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (y : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖
      ≤ ∑ ρ ∈ S_tail, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (y : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S_tail,
          4 * y ^ (1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|ρ.im|⌋₊ : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm_bd
    _ = ∑ k ∈ Finset.Icc M K, ∑ ρ ∈ S_tail.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
          4 * y ^ (1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|ρ.im|⌋₊ : ℝ) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.Icc M K,
          4 * y ^ (1 / 2 : ℝ) * (2 * C_ball * Real.log ((k : ℝ) + 2)) / (k : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hcongr : ∑ ρ ∈ S_tail.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k),
              4 * y ^ (1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|ρ.im|⌋₊ : ℝ) ^ 2 =
            (4 * y ^ (1 / 2 : ℝ) / (k : ℝ) ^ 2) *
              ∑ ρ ∈ S_tail.filter (fun ρ ↦ ⌊|ρ.im|⌋₊ = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          rw [(Finset.mem_filter.mp hρ).2]; ring
        rw [hcongr, show 4 * y ^ (1 / 2 : ℝ) * (2 * C_ball * Real.log ((k : ℝ) + 2)) / (k : ℝ) ^ 2 =
          (4 * y ^ (1 / 2 : ℝ) / (k : ℝ) ^ 2) * (2 * C_ball * Real.log ((k : ℝ) + 2)) by ring]
        exact mul_le_mul_of_nonneg_left (hshell_cnt k hk) (by positivity)
    _ = 8 * C_ball * y ^ (1 / 2 : ℝ) *
          ∑ k ∈ Finset.Icc M K, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ 8 * C_ball * y ^ (1 / 2 : ℝ) *
          (8 * ∑ k ∈ Finset.Icc M K,
            (1 / Real.sqrt (((k - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (k : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hlog_div_k2
    _ ≤ 8 * C_ball * y ^ (1 / 2 : ℝ) * (8 * (1 / Real.sqrt (((M - 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_tele (by norm_num))
          (by positivity)
    _ = 64 * C_ball * (y ^ (1 / 2 : ℝ) * (1 / Real.sqrt (((M - 1 : ℕ) : ℝ)))) := by ring
    _ ≤ 64 * C_ball * 1 := mul_le_mul_of_nonneg_left hy_div_M (by positivity)
    _ ≤ 128 * C_ball + 1 := by linarith

/-- **Truncated Perron log-derivative difference formula**: subtracting the smoothed Perron
formulas at `x ^ 2` and `x` leaves the `selbergLambdaWeight` Dirichlet polynomial and the finite
zero sum over `zetaZerosInBox 0 (8 * T)` up to error `O(1 / Real.log x)` uniformly on
`1 / 2 < s.re ≤ 2`, `T - 1 ≤ s.im ≤ 2 * T + 1`. -/
theorem exists_truncated_perron_logDeriv_diff :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ (1 / 4 : ℝ)),
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → T - 1 ≤ s.im → s.im ≤ 2 * T + 1 →
        riemannZeta s ≠ 0 →
        ‖(-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
            ((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((1 / Real.log x : ℝ) : ℂ) *
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                ((x : ℂ) ^ (2 * (ρ - s)) - (x : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2‖ ≤
          C / Real.log x := by
  obtain ⟨C_p, hC_p, hperron⟩ := RiemannZeta.exists_smoothed_perron_logDeriv_formula
  obtain ⟨C_t, hC_t, htail⟩ := norm_perron_zero_tail_le
  refine ⟨2 * C_p + 2 * C_t + 1, by positivity,
    fun T hT x ⟨hx2, hxT4⟩ s hs_lo hs_hi him_lo him_hi hζs ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_le_T2 : x ≤ T ^ (1 / 2 : ℝ) :=
    hxT4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hx2_le_T2 : x ^ 2 ≤ T ^ (1 / 2 : ℝ) := by
    calc x ^ 2 ≤ (T ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hx_pos.le hxT4 2
      _ = T ^ ((1 / 4 : ℝ) * (2 : ℕ)) := (Real.rpow_mul_natCast hT_pos.le _ 2).symm
      _ = T ^ (1 / 2 : ℝ) := by congr 1; push_cast; norm_num
  have hT_half_le_sq : T ^ (1 / 2 : ℝ) ≤ T ^ 2 := by
    calc T ^ (1 / 2 : ℝ) ≤ T ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = T ^ 2 := Real.rpow_two T
  obtain ⟨H₁, hH₁_lo, _, hP₁⟩ := hperron T (by linarith) x ⟨hx2, hx_le_T2.trans hT_half_le_sq⟩
  obtain ⟨H₂, hH₂_lo, _, hP₂⟩ := hperron T (by linarith) (x ^ 2)
    ⟨by nlinarith, hx2_le_T2.trans hT_half_le_sq⟩
  have hb₁ := hP₁ s hs_lo hs_hi (by linarith) (by linarith) hζs
  have hb₂ := hP₂ s hs_lo hs_hi (by linarith) (by linarith) hζs
  have h8T_lt_exp : 8 * T ≤ Real.exp (2 * Real.log T + 4) := by
    have h1 : T ^ 2 ≤ Real.exp (2 * Real.log T + 4) := by
      calc T ^ 2 = Real.exp (Real.log (T ^ 2)) := (Real.exp_log (by positivity)).symm
        _ = Real.exp (2 * Real.log T) := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ Real.exp (2 * Real.log T + 4) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hH₁_8T : 8 * T ≤ H₁ := by linarith [show 0 ≤ x ^ 4 by positivity]
  have hH₂_8T : 8 * T ≤ H₂ := by linarith [show 0 ≤ (x ^ 2) ^ 4 by positivity]
  have hs_im_abs : |s.im| ≤ 3 * T := by rw [abs_of_nonneg (by linarith)]; linarith
  have ht₁ := htail T H₁ x s hT hH₁_8T ⟨hx2, hx_le_T2⟩ hs_lo hs_im_abs
  have ht₂ := htail T H₂ (x ^ 2) s hT hH₂_8T ⟨by nlinarith, hx2_le_T2⟩ hs_lo hs_im_abs
  have hdir_diff :
      (∑ n ∈ Finset.Icc 1 ⌊x ^ 2⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s *
            (Real.log (x ^ 2 / (n : ℝ)) : ℂ)) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s *
            (Real.log (x / (n : ℝ)) : ℂ)) =
      (Real.log x : ℂ) * ∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
        ((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s := by
    have hN1_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hN2_ge1 : 1 ≤ ⌊x ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
    have hN1_le_N2 : ⌊x⌋₊ ≤ ⌊x ^ 2⌋₊ := Nat.floor_mono (by nlinarith)
    have hins1 : ∀ N : ℕ, 1 ≤ N → Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := fun N hN ↦ by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hΛ1 : ArithmeticFunction.vonMangoldt 1 = 0 := by simp
    rw [hins1 ⌊x ^ 2⌋₊ hN2_ge1, hins1 ⌊x⌋₊ hN1_ge1,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [hΛ1, Complex.ofReal_zero, zero_div, zero_mul, zero_add]
    have hext1 : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s *
            (Real.log (x / (n : ℝ)) : ℂ)) =
        ∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
          if n ≤ ⌊x⌋₊ then
            (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s *
              (Real.log (x / (n : ℝ)) : ℂ)
          else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hext1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn2, hnN2⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le_x2 : (n : ℝ) ≤ x ^ 2 :=
      (Nat.cast_le.mpr hnN2).trans (Nat.floor_le (by positivity))
    by_cases hn_le : n ≤ ⌊x⌋₊
    · have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hx_pos.le)
      simp only [hn_le, ↓reduceIte, selbergLambdaWeight_of_le hnx, one_mul]
      have hlog_eq : Real.log (x ^ 2 / (n : ℝ)) - Real.log (x / (n : ℝ)) = Real.log x := by
        rw [Real.log_div (by positivity) hn_pos.ne', Real.log_div hx_pos.ne' hn_pos.ne',
          Real.log_pow]
        push_cast; ring
      rw [← mul_sub, ← Complex.ofReal_sub, hlog_eq]
      ring
    · have hnx : ¬ ((n : ℝ) ≤ x) := fun h ↦ hn_le (Nat.le_floor h)
      simp only [hn_le, ↓reduceIte, sub_zero, selbergLambdaWeight_def, hnx, hn_le_x2]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hlogx.ne']
  have hx2_cpow : ∀ ρ : ℂ, ((x ^ 2 : ℝ) : ℂ) ^ (ρ - s) = (x : ℂ) ^ (2 * (ρ - s)) := fun ρ ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hx_pos.le, Real.log_pow]
    congr 1; push_cast; ring
  have hsub₁ : RiemannZeta.zetaZerosInBox 0 (8 * T) ⊆ RiemannZeta.zetaZerosInBox 0 H₁ :=
    fun ρ hρ ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, h4.trans hH₁_8T⟩
  have hsub₂ : RiemannZeta.zetaZerosInBox 0 (8 * T) ⊆ RiemannZeta.zetaZerosInBox 0 H₂ :=
    fun ρ hρ ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, h4.trans hH₂_8T⟩
  have hsplit₁ := (Finset.sum_sdiff (s₁ := RiemannZeta.zetaZerosInBox 0 (8 * T))
    (s₂ := RiemannZeta.zetaZerosInBox 0 H₁)
    (f := fun ρ : ℂ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2)
    hsub₁).symm
  have hsplit₂ := (Finset.sum_sdiff (s₁ := RiemannZeta.zetaZerosInBox 0 (8 * T))
    (s₂ := RiemannZeta.zetaZerosInBox 0 H₂)
    (f := fun ρ : ℂ ↦
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((x ^ 2 : ℝ) : ℂ) ^ (ρ - s) / (ρ - s) ^ 2)
    hsub₂).symm
  set E₁ := (-logDeriv riemannZeta s) * (Real.log x : ℂ) + deriv (-logDeriv riemannZeta) s -
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s * (Real.log (x / (n : ℝ)) : ℂ)) -
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 H₁,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2
  set E₂ := (-logDeriv riemannZeta s) * (Real.log (x ^ 2) : ℂ) + deriv (-logDeriv riemannZeta) s -
    (∑ n ∈ Finset.Icc 1 ⌊x ^ 2⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s * (Real.log (x ^ 2 / (n : ℝ)) : ℂ)) -
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 H₂,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((x ^ 2 : ℝ) : ℂ) ^ (ρ - s) / (ρ - s) ^ 2
  set T₁ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 H₁ \ RiemannZeta.zetaZerosInBox 0 (8 * T),
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2
  set T₂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 H₂ \ RiemannZeta.zetaZerosInBox 0 (8 * T),
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((x ^ 2 : ℝ) : ℂ) ^ (ρ - s) / (ρ - s) ^ 2
  have hbox_diff :
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((x ^ 2 : ℝ) : ℂ) ^ (ρ - s) / (ρ - s) ^ 2) -
        (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2) =
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ (2 * (ρ - s)) - (x : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [hx2_cpow ρ]; ring
  have hlog_x2_c : (Real.log (x ^ 2) : ℂ) = 2 * (Real.log x : ℂ) := by
    rw [Real.log_pow]; push_cast; ring
  have halg_comb :
      (Real.log x : ℂ) *
        ((-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 2⌋₊,
            ((selbergLambdaWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((1 / Real.log x : ℝ) : ℂ) *
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                ((x : ℂ) ^ (2 * (ρ - s)) - (x : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2) =
      E₂ - E₁ + T₂ - T₁ := by
    have hlog_inv : (Real.log x : ℂ) * ((1 / Real.log x : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel hlogx.ne', Complex.ofReal_one]
    dsimp only [E₁, E₂]
    rw [hsplit₁, hsplit₂, hlog_x2_c]
    linear_combination hdir_diff + hbox_diff -
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ (2 * (ρ - s)) - (x : ℂ) ^ (ρ - s)) / (ρ - s) ^ 2) * hlog_inv
  have hnorm_prod := congrArg norm halg_comb
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogx.le] at hnorm_prod
  have htot_norm : ‖E₂ - E₁ + T₂ - T₁‖ ≤ 2 * C_p + 2 * C_t := by
    have h1 := norm_sub_le (E₂ - E₁ + T₂) T₁
    have h2 := norm_add_le (E₂ - E₁) T₂
    have h3 := norm_sub_le E₂ E₁
    linarith [hb₁, hb₂, ht₁, ht₂]
  rw [le_div_iff₀ hlogx, mul_comm]
  linarith [hnorm_prod, htot_norm]

/-! ### 3. Symmetric Hadamard Paired Kernel and Truncated Representation -/

/-- Symmetric Hadamard paired kernel at horizontal offset `u = σ - 1 / 2`, critical-line
distance `d = |Re ρ - 1 / 2|`, and vertical separation `Δ = t - Im ρ`. -/
@[expose] noncomputable def hadamardPairedKernel (u d Δ : ℝ) : ℝ :=
  (u - d) / ((u - d) ^ 2 + Δ ^ 2) + (u + d) / ((u + d) ^ 2 + Δ ^ 2)

/-- `hadamardPairedKernel` is even in the vertical separation `Δ`. -/
@[simp]
theorem hadamardPairedKernel_neg_right (u d Δ : ℝ) :
    hadamardPairedKernel u d (-Δ) = hadamardPairedKernel u d Δ := by
  simp [hadamardPairedKernel]

/-- Continuity of `σ ↦ hadamardPairedKernel (σ - c) d Δ` when `Δ ≠ 0`. -/
theorem continuous_hadamardPairedKernel_sub_left (c d Δ : ℝ) (hΔ : Δ ≠ 0) :
    Continuous (fun σ : ℝ ↦ hadamardPairedKernel (σ - c) d Δ) := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  unfold hadamardPairedKernel
  exact Continuous.add
    ((by fun_prop : Continuous fun σ : ℝ ↦ σ - c - d).div (by fun_prop) fun _ ↦ by positivity)
    ((by fun_prop : Continuous fun σ : ℝ ↦ σ - c + d).div (by fun_prop) fun _ ↦ by positivity)

/-- **Truncated symmetric Hadamard representation for `-Re (ζ'/ζ)`**: on `1 / 2 < σ ≤ 2` and
`T - 1 ≤ t ≤ 2 * T + 1` (`T ≥ 100`), pairing critical-strip zeros in `zetaZerosInBox 0 (8 * T)`
via `ρ ↦ 1 - conj ρ` approximates `-(logDeriv riemannZeta (σ + t * I)).re` up to `O(Real.log T)`. -/
theorem exists_truncated_hadamard_re_logDeriv :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T → ∀ σ ∈ Set.Ioc (1 / 2 : ℝ) 2,
      ∀ t ∈ Set.Icc (T - 1) (2 * T + 1),
        riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 →
        |-(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
          (1 / 2 : ℝ) * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im)| ≤
          C * Real.log T := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hball⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨3 * C₁ + 16 * C₂ + 2, by positivity,
    fun T hT σ ⟨hσ_lo, hσ_hi⟩ t ⟨ht_lo, ht_hi⟩ hζs ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hexp1 : Real.exp 1 ≤ 100 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hT))
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set c_t : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_ball : s ∈ closedBall c_t 3 := by
    have hdiff_sc : s - c_t = ((σ - 2 : ℝ) : ℂ) := by dsimp [s, c_t]; push_cast; ring
    rw [mem_closedBall, dist_eq_norm, hdiff_sc, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp [s] at this; linarith
  have hpf_s := hpf t s hs_ball hs_ne1 hζs
  have hre_pf : |-(logDeriv riemannZeta s).re +
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| ≤
      1 + 3 * C₁ * Real.log T := by
    have h1 := (Complex.abs_re_le_norm _).trans hpf_s
    have hre_eq : (logDeriv riemannZeta s + (s - 1)⁻¹ -
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re =
        (logDeriv riemannZeta s).re + ((s - 1)⁻¹).re -
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re := by
      simp only [sub_re, add_re, Complex.re_sum, div_eq_mul_inv]
      congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [hre_eq] at h1
    have hpole : |((s - 1)⁻¹).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have him : |(s - 1).im| = t := by
        simp [s, abs_of_pos (by linarith : 0 < t)]
      calc (1 : ℝ) ≤ t := by linarith
        _ = |(s - 1).im| := him.symm
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have hlog_t : Real.log (|t| + 2) ≤ 3 * Real.log T := by
      rw [abs_of_pos (by linarith : 0 < t)]
      have hlt : t + 2 ≤ T ^ (3 : ℕ) := by rw [pow_three]; nlinarith
      exact (Real.log_le_log (by linarith) hlt).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
    have htri : |-(logDeriv riemannZeta s).re +
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| ≤
        |(logDeriv riemannZeta s).re + ((s - 1)⁻¹).re -
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| + |((s - 1)⁻¹).re| := by
      have hid : -(logDeriv riemannZeta s).re +
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re =
        -((logDeriv riemannZeta s).re + ((s - 1)⁻¹).re -
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re) + ((s - 1)⁻¹).re := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [mul_le_mul_of_nonneg_left hlog_t hC₁.le]
  have hsub_box : RiemannZeta.zetaZerosInClosedBall c_t 4 ⊆
      RiemannZeta.zetaZerosInBox 0 (8 * T) := fun ρ hρ ↦ by
    obtain ⟨h0, h1⟩ := re_pos_of_mem_closedBall_zetaZeros
      (by rw [abs_of_pos (by linarith : 0 < t)]; linarith) hρ
    obtain ⟨hb, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at h1; linarith
    have him_diff : |ρ.im - t| ≤ 4 := by
      have h := Complex.abs_im_le_norm (ρ - c_t)
      have hd : ‖ρ - c_t‖ ≤ 4 := by simpa only [mem_closedBall, dist_eq_norm] using hb
      simpa [c_t] using h.trans hd
    exact RiemannZeta.mem_zetaZerosInBox.mpr
      ⟨(RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁, h0.le, h1.le,
        by rw [abs_le]; constructor <;> linarith [(abs_le.mp him_diff).1, (abs_le.mp him_diff).2]⟩
  set S_rem := RiemannZeta.zetaZerosInBox 0 (8 * T) \ RiemannZeta.zetaZerosInClosedBall c_t 4
  have hrem_bd : |∑ ρ ∈ S_rem, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| ≤
      16 * C₂ * Real.log T := by
    set K_top : ℕ := ⌈11 * T⌉₊
    have hmaps : ∀ ρ ∈ S_rem, ⌊|t - ρ.im|⌋₊ ∈ Finset.Icc 2 K_top := fun ρ hρ ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨h0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl h1
      obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp h1
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
      have hζ₁ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
      have hdist_gt : 4 < ‖ρ - c_t‖ := by
        by_contra hle; push Not at hle
        exact h2 (RiemannZeta.mem_zetaZerosInClosedBall.mpr
          ⟨mem_closedBall.mpr (by rwa [dist_eq_norm]), hζ₁⟩)
      have him_gt2 : 2 ≤ |t - ρ.im| := by
        have hsq : 16 < (ρ.re - 2) ^ 2 + (ρ.im - t) ^ 2 := by
          have h := pow_lt_pow_left₀ hdist_gt (by norm_num) two_ne_zero
          rw [Complex.sq_norm, Complex.normSq_apply] at h
          simp only [c_t, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
            I_im, mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add] at h
          nlinarith
        have hre4 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
        have him12 : 12 < (t - ρ.im) ^ 2 := by nlinarith
        by_contra hlt2; push Not at hlt2
        have : (t - ρ.im) ^ 2 < 4 := by nlinarith [abs_nonneg (t - ρ.im), sq_abs (t - ρ.im)]
        linarith
      have him_ub : |t - ρ.im| ≤ 11 * T := by
        have := abs_sub t ρ.im
        rw [abs_of_pos (by linarith : 0 < t)] at this
        linarith
      exact Finset.mem_Icc.mpr ⟨Nat.le_floor him_gt2,
        (Nat.floor_mono him_ub).trans (Nat.floor_le_ceil _)⟩
    have hterm_le : ∀ ρ ∈ S_rem,
        |(RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| ≤
          2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2 := by
      intro ρ hρ
      have hbox := (Finset.mem_sdiff.mp hρ).1
      obtain ⟨h0, h1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hbox
      have hk2 : 2 ≤ ⌊|t - ρ.im|⌋₊ := (Finset.mem_Icc.mp (hmaps ρ hρ)).1
      have hk_pos : (0 : ℝ) < (⌊|t - ρ.im|⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < _)
      have hk_le : (⌊|t - ρ.im|⌋₊ : ℝ) ≤ |t - ρ.im| := Nat.floor_le (abs_nonneg _)
      have hden_ge : (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2 ≤ Complex.normSq (s - ρ) := by
        rw [Complex.normSq_apply]
        have him_eq : (s - ρ).im = t - ρ.im := by simp [s]
        rw [him_eq]
        calc (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2 ≤ |t - ρ.im| ^ 2 :=
              pow_le_pow_left₀ hk_pos.le hk_le 2
          _ = (t - ρ.im) ^ 2 := sq_abs _
          _ ≤ (s - ρ).re * (s - ρ).re + (t - ρ.im) * (t - ρ.im) := by
              nlinarith [sq_nonneg (s - ρ).re]
      have hnum_le : |(s - ρ).re| ≤ 2 := by
        simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Complex.inv_re, abs_div,
        abs_of_nonneg (Complex.normSq_nonneg _)]
      calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * (|(s - ρ).re| / Complex.normSq (s - ρ))
          ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * (2 / (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ zero_le_two hnum_le (by positivity) hden_ge) (Nat.cast_nonneg _)
        _ = 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2 := by ring
    have hshell : ∀ k ∈ Finset.Icc 2 K_top,
        ∑ ρ ∈ S_rem.filter (fun ρ ↦ ⌊|t - ρ.im|⌋₊ = k), (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
          8 * C₂ * Real.log T := by
      intro k hk
      obtain ⟨hk2, hk_hi⟩ := Finset.mem_Icc.mp hk
      set B_p := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t + k : ℝ) : ℂ) * I) 4
      set B_m := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t - k : ℝ) : ℂ) * I) 4
      have hcov : S_rem.filter (fun ρ ↦ ⌊|t - ρ.im|⌋₊ = k) ⊆ B_p ∪ B_m := by
        intro ρ hρ
        obtain ⟨hρ_rem, hk_eq⟩ := Finset.mem_filter.mp hρ
        have hbox := (Finset.mem_sdiff.mp hρ_rem).1
        obtain ⟨h0, h1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hbox
        have hζ := (RiemannZeta.mem_zetaZerosInBox.mp hbox).1
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at h1; linarith
        have hζ₁ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
        have hk_lo : (k : ℝ) ≤ |t - ρ.im| := hk_eq ▸ Nat.floor_le (abs_nonneg _)
        have hk_lt : |t - ρ.im| < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one _
        rw [Finset.mem_union, RiemannZeta.mem_zetaZerosInClosedBall,
          RiemannZeta.mem_zetaZerosInClosedBall]
        rcases le_or_gt 0 (t - ρ.im) with hnn | hneg
        · right
          refine ⟨mem_closedBall.mpr ?_, hζ₁⟩
          rw [dist_eq_norm]
          have hre : |(ρ - ((2 : ℂ) + ((t - k : ℝ) : ℂ) * I)).re| ≤ 2 := by
            simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
              I_im, mul_one, sub_self, add_zero]
            rw [abs_le]; constructor <;> linarith
          have him : |(ρ - ((2 : ℂ) + ((t - k : ℝ) : ℂ) * I)).im| ≤ 1 := by
            simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
              I_im, mul_one, zero_add, add_zero]
            rw [abs_of_nonneg hnn] at hk_lo hk_lt
            rw [abs_le]; constructor <;> linarith
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
        · left
          refine ⟨mem_closedBall.mpr ?_, hζ₁⟩
          rw [dist_eq_norm]
          have hre : |(ρ - ((2 : ℂ) + ((t + k : ℝ) : ℂ) * I)).re| ≤ 2 := by
            simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
              I_im, mul_one, sub_self, add_zero]
            rw [abs_le]; constructor <;> linarith
          have him : |(ρ - ((2 : ℂ) + ((t + k : ℝ) : ℂ) * I)).im| ≤ 1 := by
            simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
              I_im, mul_one, zero_add, add_zero]
            rw [abs_of_neg hneg] at hk_lo hk_lt
            rw [abs_le]; constructor <;> linarith
          exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      have hunion_le : ∑ ρ ∈ S_rem.filter (fun ρ ↦ ⌊|t - ρ.im|⌋₊ = k),
            RiemannZeta.zetaZeroOrder ρ ≤
          (∑ ρ ∈ B_p, RiemannZeta.zetaZeroOrder ρ) +
            (∑ ρ ∈ B_m, RiemannZeta.zetaZeroOrder ρ) := by
        have h1 := Finset.sum_le_sum_of_subset (f := RiemannZeta.zetaZeroOrder) hcov
        have h2 := Finset.sum_union_inter (s₁ := B_p) (s₂ := B_m) (f := RiemannZeta.zetaZeroOrder)
        omega
      have hcast : ∑ ρ ∈ S_rem.filter (fun ρ ↦ ⌊|t - ρ.im|⌋₊ = k),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
          ((∑ ρ ∈ B_p, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
            ((∑ ρ ∈ B_m, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hunion_le
      have hk_real_le : (k : ℝ) ≤ 11 * T + 1 := by
        have h1 : (k : ℝ) ≤ (K_top : ℝ) := by exact_mod_cast hk_hi
        have h2 : (K_top : ℝ) < 11 * T + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hT4_all : 15 * T ≤ T ^ (4 : ℕ) := by
        have hT2 : 100 * T ≤ T * T := by nlinarith
        have hT4' : (100 * T) * 1 ≤ (T * T) * (T * T) :=
          mul_le_mul hT2 (by nlinarith) zero_le_one (by positivity)
        rw [show T ^ (4 : ℕ) = (T * T) * (T * T) by ring]
        linarith
      have hlog_p : Real.log (|t + (k : ℝ)| + 2) ≤ 4 * Real.log T := by
        have hub : |t + (k : ℝ)| + 2 ≤ T ^ (4 : ℕ) := by
          have := (abs_add_le t (k : ℝ)).trans (by rw [abs_of_pos (by linarith : 0 < t),
            abs_of_nonneg (Nat.cast_nonneg k)])
          linarith
        exact (Real.log_le_log (by positivity) hub).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
      have hlog_m : Real.log (|t - (k : ℝ)| + 2) ≤ 4 * Real.log T := by
        have hub : |t - (k : ℝ)| + 2 ≤ T ^ (4 : ℕ) := by
          have := (abs_sub t (k : ℝ)).trans (by rw [abs_of_pos (by linarith : 0 < t),
            abs_of_nonneg (Nat.cast_nonneg k)])
          linarith
        exact (Real.log_le_log (by positivity) hub).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
      have hb1 := (hball (t + k)).trans (mul_le_mul_of_nonneg_left hlog_p hC₂.le)
      have hb2 := (hball (t - k)).trans (mul_le_mul_of_nonneg_left hlog_m hC₂.le)
      dsimp [B_p, B_m] at hcast
      linarith
    have hsum_inv_sq : ∑ k ∈ Finset.Icc 2 K_top, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 :=
      RiemannZeta.sum_Icc_two_inv_sq_le_one K_top
    calc |∑ ρ ∈ S_rem, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re|
        ≤ ∑ ρ ∈ S_rem, |(RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ ∈ S_rem, 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = ∑ k ∈ Finset.Icc 2 K_top, ∑ ρ ∈ S_rem.filter (fun ρ ↦ ⌊|t - ρ.im|⌋₊ = k),
            2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2 :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ k ∈ Finset.Icc 2 K_top, (2 / (k : ℝ) ^ 2) * (8 * C₂ * Real.log T) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hcongr : ∑ ρ ∈ S_rem.filter (fun ρ ↦ ⌊|t - ρ.im|⌋₊ = k),
                2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) / (⌊|t - ρ.im|⌋₊ : ℝ) ^ 2 =
              (2 / (k : ℝ) ^ 2) *
                ∑ ρ ∈ S_rem.filter (fun ρ ↦ ⌊|t - ρ.im|⌋₊ = k),
                  (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
            rw [(Finset.mem_filter.mp hρ).2]; ring
          rw [hcongr]
          exact mul_le_mul_of_nonneg_left (hshell k hk) (by positivity)
      _ = (16 * C₂ * Real.log T) * ∑ k ∈ Finset.Icc 2 K_top, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (16 * C₂ * Real.log T) * 1 :=
          mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
      _ = 16 * C₂ * Real.log T := mul_one _
  have hpair_eq :
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re =
        (1 / 2 : ℝ) * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im) := by
    set Z := RiemannZeta.zetaZerosInBox 0 (8 * T)
    have hbij : ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re =
        ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - zeroReflConj ρ)⁻¹).re := by
      refine Finset.sum_bij (fun ρ _ ↦ zeroReflConj ρ)
        (fun ρ hρ ↦ mem_zetaZerosInBox_zeroReflConj hρ)
        (fun ρ₁ _ ρ₂ _ h ↦ by
          have := congrArg zeroReflConj h
          rwa [zeroReflConj_involutive, zeroReflConj_involutive] at this)
        (fun ρ hρ ↦ ⟨zeroReflConj ρ, mem_zetaZerosInBox_zeroReflConj hρ,
          zeroReflConj_involutive ρ⟩)
        fun ρ hρ ↦ ?_
      obtain ⟨h0, h1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
      rw [zetaZeroOrder_zeroReflConj h0 h1, zeroReflConj_involutive]
    have hdouble : 2 * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re =
        ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          (((s - ρ)⁻¹).re + ((s - zeroReflConj ρ)⁻¹).re) := by
      calc 2 * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re
          = (∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re) +
              ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - zeroReflConj ρ)⁻¹).re := by
            rw [← hbij]; ring
        _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hkern : ∀ ρ ∈ Z,
        ((s - ρ)⁻¹).re + ((s - zeroReflConj ρ)⁻¹).re =
          hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im) := fun ρ _ ↦ by
      have hre1 : (s - ρ).re = (σ - 1 / 2) - (ρ.re - 1 / 2) := by
        simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]; ring
      have him1 : (s - ρ).im = t - ρ.im := by simp [s]
      have hre2 : (s - zeroReflConj ρ).re = (σ - 1 / 2) + (ρ.re - 1 / 2) := by
        simp only [s, zeroReflConj, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, one_re, conj_re]; ring
      have him2 : (s - zeroReflConj ρ).im = t - ρ.im := by simp [s, zeroReflConj]
      rw [Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply,
        hre1, him1, hre2, him2, hadamardPairedKernel]
      simp only [← sq]
      rcases le_or_gt 0 (ρ.re - 1 / 2) with hnn | hneg
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg]
        ring
    have hcongr := Finset.sum_congr rfl fun ρ hρ ↦
      congrArg ((RiemannZeta.zetaZeroOrder ρ : ℝ) * ·) (hkern ρ hρ)
    linarith [hdouble, hcongr]
  have hsplit_sum := (Finset.sum_sdiff (f := fun ρ : ℂ ↦
    (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re) hsub_box).symm
  rw [← hpair_eq, hsplit_sum]
  have htri : |-(logDeriv riemannZeta s).re +
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T) \ RiemannZeta.zetaZerosInClosedBall c_t 4,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re +
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re)| ≤
      |-(logDeriv riemannZeta s).re +
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| +
      |∑ ρ ∈ S_rem, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re| := by
    dsimp [S_rem]
    convert abs_add_le
      (-(logDeriv riemannZeta s).re +
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c_t 4,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re)
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T) \ RiemannZeta.zetaZerosInClosedBall c_t 4,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((s - ρ)⁻¹).re) using 2
    ring
  nlinarith [htri, hre_pf, hrem_bd, hlogT_ge1]

/-! ### 4. Selberg Local Abscissa `selbergLocalSigma` and Positive Zero-Absorption Weight -/

/-- Selberg's local zero-free abscissa `σ₁(T, x, t)` with exponent `6`. -/
@[expose] noncomputable def selbergLocalSigma (T x t : ℝ) : ℝ :=
  (insert (1 / 2 + 8 / Real.log x)
    (((RiemannZeta.zetaZerosInBox (1 / 2) (8 * T)).filter
      (fun ρ : ℂ ↦ |t - ρ.im| ≤ x ^ (6 * (ρ.re - 1 / 2)) / Real.log x)).image
      (fun ρ : ℂ ↦ 1 / 2 + 2 * (ρ.re - 1 / 2)))).max' (Finset.insert_nonempty _ _)



/-- Positive domination weight `W(u₁, d, Δ)` absorbing both good and bad Hadamard kernels on
`[σ₁, σ₂]`. -/
@[expose] noncomputable def selbergZeroWeight (u₁ d Δ : ℝ) : ℝ :=
  if d ≤ u₁ / 2 then u₁ / (u₁ ^ 2 + Δ ^ 2) else u₁ / Δ ^ 2

/-- `selbergZeroWeight` is even in the vertical separation `Δ`. -/
@[simp]
theorem selbergZeroWeight_neg_right (u₁ d Δ : ℝ) :
    selbergZeroWeight u₁ d (-Δ) = selbergZeroWeight u₁ d Δ := by
  simp [selbergZeroWeight]

/-- Evaluation of `selbergZeroWeight u₁ d Δ` in the good-zero regime `d ≤ u₁ / 2`. -/
theorem selbergZeroWeight_of_le {u₁ d : ℝ} (hd : d ≤ u₁ / 2) (Δ : ℝ) :
    selbergZeroWeight u₁ d Δ = u₁ / (u₁ ^ 2 + Δ ^ 2) := by
  simp [selbergZeroWeight, hd]

/-- Evaluation of `selbergZeroWeight u₁ d Δ` in the off-critical regime `u₁ / 2 < d`. -/
theorem selbergZeroWeight_of_gt {u₁ d : ℝ} (hd : u₁ / 2 < d) (Δ : ℝ) :
    selbergZeroWeight u₁ d Δ = u₁ / Δ ^ 2 := by
  simp [selbergZeroWeight, not_le.mpr hd]

/-- Nonnegativity of `selbergZeroWeight u₁ d Δ` when `0 ≤ u₁`. -/
theorem selbergZeroWeight_nonneg {u₁ : ℝ} (hu₁ : 0 ≤ u₁) (d Δ : ℝ) :
    0 ≤ selbergZeroWeight u₁ d Δ := by
  rw [selbergZeroWeight]
  split_ifs <;> positivity

/-- At each `t`, `selbergLocalSigma T x t` either equals `1 / 2 + 8 / Real.log x` or equals
`1 / 2 + 2 * (ρ.re - 1 / 2)` for an active zero `ρ ∈ zetaZerosInBox (1 / 2) (8 * T)`. -/
theorem selbergLocalSigma_eq_or_exists_zero (T x t : ℝ) :
    selbergLocalSigma T x t = 1 / 2 + 8 / Real.log x ∨
      ∃ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (8 * T),
        |t - ρ.im| ≤ x ^ (6 * (ρ.re - 1 / 2)) / Real.log x ∧
          selbergLocalSigma T x t = 1 / 2 + 2 * (ρ.re - 1 / 2) := by
  have hmem := Finset.max'_mem (insert (1 / 2 + 8 / Real.log x)
    (((RiemannZeta.zetaZerosInBox (1 / 2) (8 * T)).filter
      (fun ρ : ℂ ↦ |t - ρ.im| ≤ x ^ (6 * (ρ.re - 1 / 2)) / Real.log x)).image
      (fun ρ : ℂ ↦ 1 / 2 + 2 * (ρ.re - 1 / 2)))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with hbase | himg
  · rw [← selbergLocalSigma] at hbase
    exact Or.inl hbase
  · obtain ⟨ρ, hflt, heq⟩ := Finset.mem_image.mp himg
    obtain ⟨hρZ, hdist⟩ := Finset.mem_filter.mp hflt
    rw [← selbergLocalSigma] at heq
    exact Or.inr ⟨ρ, hρZ, hdist, heq.symm⟩

/-- Range bounds for `selbergLocalSigma T x t` when `Real.exp 16 ≤ x`. -/
theorem selbergLocalSigma_bounds {T x : ℝ} (hx : Real.exp 16 ≤ x) (t : ℝ) :
    1 / 2 + 8 / Real.log x ≤ selbergLocalSigma T x t ∧
      selbergLocalSigma T x t < 3 / 2 ∧
      1 / 2 + (4 / 3 : ℝ) * (selbergLocalSigma T x t - 1 / 2) < 2 := by
  have hlogx : 16 ≤ Real.log x :=
    (Real.log_exp 16).symm.le.trans (Real.log_le_log (Real.exp_pos 16) hx)
  have hlog_pos : 0 < Real.log x := by linarith
  have hlb : 1 / 2 + 8 / Real.log x ≤ selbergLocalSigma T x t :=
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hub : selbergLocalSigma T x t < 3 / 2 := by
    rw [selbergLocalSigma, Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | himg
    · have : 8 / Real.log x ≤ 1 / 2 := by rw [div_le_iff₀ hlog_pos]; linarith
      linarith
    · obtain ⟨ρ, hρ_flt, rfl⟩ := Finset.mem_image.mp himg
      have hρ_box := (Finset.mem_filter.mp hρ_flt).1
      have h1 := (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ_box).2
      linarith
  exact ⟨hlb, hub, by linarith⟩

/-- Measurability of `t ↦ selbergLocalSigma T x t`. -/
@[fun_prop]
theorem measurable_selbergLocalSigma (T x : ℝ) : Measurable (selbergLocalSigma T x) := by
  set σ₀ : ℝ := 1 / 2 + 8 / Real.log x
  set Z := RiemannZeta.zetaZerosInBox (1 / 2) (8 * T)
  let stepFn : ℂ → ℝ → ℝ := fun ρ t ↦
    if |t - ρ.im| ≤ x ^ (6 * (ρ.re - 1 / 2)) / Real.log x then
      max σ₀ (1 / 2 + 2 * (ρ.re - 1 / 2))
    else σ₀
  have h_eq : selbergLocalSigma T x =
      fun t ↦ (insert σ₀ (Z.image (fun ρ ↦ stepFn ρ t))).max' (Finset.insert_nonempty _ _) := by
    ext t
    apply le_antisymm
    · rw [selbergLocalSigma, Finset.max'_le_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | himg
      · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      · obtain ⟨ρ, hρ_flt, rfl⟩ := Finset.mem_image.mp himg
        obtain ⟨hρZ, hcond⟩ := Finset.mem_filter.mp hρ_flt
        refine le_trans (le_max_right σ₀ _) ?_
        have hstep : stepFn ρ t = max σ₀ (1 / 2 + 2 * (ρ.re - 1 / 2)) := by
          dsimp only [stepFn]
          exact ite_eq_left hcond
        rw [← hstep]
        exact Finset.le_max' (insert σ₀ (Z.image (fun ρ ↦ stepFn ρ t))) (stepFn ρ t)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun ρ ↦ stepFn ρ t) hρZ))
    · rw [Finset.max'_le_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | himg
      · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      · obtain ⟨ρ, hρZ, rfl⟩ := Finset.mem_image.mp himg
        dsimp [stepFn]
        split_ifs with hcond
        · refine max_le (Finset.le_max' _ _ (Finset.mem_insert_self _ _)) ?_
          rw [selbergLocalSigma]
          exact Finset.le_max' _ (1 / 2 + 2 * (ρ.re - 1 / 2))
            (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (fun ρ : ℂ ↦ 1 / 2 + 2 * (ρ.re - 1 / 2))
                (Finset.mem_filter.mpr ⟨hρZ, hcond⟩)))
        · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  rw [h_eq]
  have hstep_meas : ∀ ρ : ℂ, Measurable (stepFn ρ) := fun ρ ↦ by
    dsimp [stepFn]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (by fun_prop : Measurable fun t : ℝ ↦ |t - ρ.im|) measurable_const
  suffices hfin : ∀ S : Finset ℂ,
      Measurable (fun t : ℝ ↦
        (insert σ₀ (S.image (fun ρ ↦ stepFn ρ t))).max' (Finset.insert_nonempty _ _)) from
    hfin Z
  intro S
  induction S using Finset.cons_induction with
  | empty =>
    have : (fun t : ℝ ↦ (insert σ₀ ((∅ : Finset ℂ).image (fun ρ ↦ stepFn ρ t))).max'
        (Finset.insert_nonempty _ _)) = fun _ ↦ σ₀ := by ext; simp
    rw [this]; exact measurable_const
  | cons a s has ih =>
    have hfun : (fun t : ℝ ↦ (insert σ₀ ((Finset.cons a s has).image
          (fun ρ ↦ stepFn ρ t))).max' (Finset.insert_nonempty _ _)) =
        fun t ↦ max (stepFn a t)
          ((insert σ₀ (s.image (fun ρ ↦ stepFn ρ t))).max' (Finset.insert_nonempty _ _)) := by
      ext t
      rw [Finset.cons_eq_insert, Finset.image_insert]
      have hcomm : insert σ₀ (insert (stepFn a t) (s.image (fun ρ ↦ stepFn ρ t))) =
          insert (stepFn a t) (insert σ₀ (s.image (fun ρ ↦ stepFn ρ t))) := Finset.insert_comm _ _ _
      simp_rw [hcomm]
      exact Finset.max'_insert _ _ _
    rw [hfun]
    exact (hstep_meas a).max ih

/-- Every critical-strip zero `ρ ∈ zetaZerosInBox 0 (8 * T)` with
`|ρ.re - 1 / 2| > (selbergLocalSigma T x t - 1 / 2) / 2` satisfies
`|t - ρ.im| > x ^ (6 * |ρ.re - 1 / 2|) / Real.log x`, as well as `|t - ρ.im| > 15 * |ρ.re - 1 / 2|`
and `|t - ρ.im| > 7 * (selbergLocalSigma T x t - 1 / 2)` when `Real.exp 16 ≤ x`. -/
theorem abs_im_sub_gt_of_dist_gt_half {T x t : ℝ} (hx : Real.exp 16 ≤ x) {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T))
    (hd : (selbergLocalSigma T x t - 1 / 2) / 2 < |ρ.re - 1 / 2|) :
    x ^ (6 * |ρ.re - 1 / 2|) / Real.log x < |t - ρ.im| ∧
      15 * |ρ.re - 1 / 2| < |t - ρ.im| ∧
      7 * (selbergLocalSigma T x t - 1 / 2) < |t - ρ.im| := by
  have hlogx : 16 ≤ Real.log x :=
    (Real.log_exp 16).symm.le.trans (Real.log_le_log (Real.exp_pos 16) hx)
  have hlog_pos : 0 < Real.log x := by linarith
  have hx_pos' : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hu1_ge : 8 / Real.log x ≤ selbergLocalSigma T x t - 1 / 2 := by
    linarith [(selbergLocalSigma_bounds (T := T) hx t).1]
  have hsep : x ^ (6 * |ρ.re - 1 / 2|) / Real.log x < |t - ρ.im| := by
    by_contra hle
    push Not at hle
    set ρ_pos : ℂ := if 1 / 2 ≤ ρ.re then ρ else zeroReflConj ρ
    have hρ_pos_box : ρ_pos ∈ RiemannZeta.zetaZerosInBox (1 / 2) (8 * T) := by
      dsimp [ρ_pos]
      split_ifs with hge
      · obtain ⟨hζ, _, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hge, hhi, him⟩
      · have hrefl := mem_zetaZerosInBox_zeroReflConj hρ
        obtain ⟨hζ, _, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hrefl
        exact RiemannZeta.mem_zetaZerosInBox.mpr
          ⟨hζ, by rw [zeroReflConj_re]; linarith, hhi, him⟩
    have hρ_pos_d : ρ_pos.re - 1 / 2 = |ρ.re - 1 / 2| := by
      dsimp [ρ_pos]
      split_ifs with hge
      · exact (abs_of_nonneg (by linarith)).symm
      · rw [zeroReflConj_re, abs_of_neg (by linarith)]; ring
    have hρ_pos_im : ρ_pos.im = ρ.im := by
      dsimp [ρ_pos]; split_ifs <;> simp [zeroReflConj_im]
    have hmem_flt : ρ_pos ∈ (RiemannZeta.zetaZerosInBox (1 / 2) (8 * T)).filter
        (fun z : ℂ ↦ |t - z.im| ≤ x ^ (6 * (z.re - 1 / 2)) / Real.log x) := by
      refine Finset.mem_filter.mpr ⟨hρ_pos_box, ?_⟩
      rwa [hρ_pos_im, hρ_pos_d]
    have hle_sig : 1 / 2 + 2 * (ρ_pos.re - 1 / 2) ≤ selbergLocalSigma T x t := by
      rw [selbergLocalSigma]
      exact Finset.le_max' _ (1 / 2 + 2 * (ρ_pos.re - 1 / 2))
        (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (fun z : ℂ ↦ 1 / 2 + 2 * (z.re - 1 / 2)) hmem_flt))
    rw [hρ_pos_d] at hle_sig
    linarith
  have hy_gt4 : 4 < |ρ.re - 1 / 2| * Real.log x := by
    have hdiv4 : 4 / Real.log x < |ρ.re - 1 / 2| :=
      calc (4 : ℝ) / Real.log x = (8 / Real.log x) / 2 := by ring
        _ ≤ (selbergLocalSigma T x t - 1 / 2) / 2 := by linarith
        _ < |ρ.re - 1 / 2| := hd
    exact (div_lt_iff₀ hlog_pos).mp hdiv4
  have hexp_15 : 15 * |ρ.re - 1 / 2| < x ^ (6 * |ρ.re - 1 / 2|) / Real.log x := by
    rw [lt_div_iff₀ hlog_pos, Real.rpow_def_of_pos hx_pos']
    set y : ℝ := |ρ.re - 1 / 2| * Real.log x
    have hsq_le : (6 * y) ^ 2 / 2 ≤ Real.exp (6 * y) := by
      have h := Real.sum_le_exp_of_nonneg (by linarith [hy_gt4] : 0 ≤ 6 * y) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at h
      push_cast at h
      linarith [hy_gt4]
    rw [show Real.log x * (6 * |ρ.re - 1 / 2|) = 6 * y by dsimp [y]; ring,
      show 15 * |ρ.re - 1 / 2| * Real.log x = 15 * y by dsimp [y]; ring]
    nlinarith [hy_gt4]
  have h15 : 15 * |ρ.re - 1 / 2| < |t - ρ.im| := hexp_15.trans hsep
  have hu1_pos : 0 < selbergLocalSigma T x t - 1 / 2 := lt_of_lt_of_le (by positivity) hu1_ge
  exact ⟨hsep, h15, by linarith⟩

/-! ### 5. Hadamard Kernel Absorption Lemmas and Pointwise Strip Bound -/

private lemma hadamardPairedKernel_ge_weight {u₁ u d Δ : ℝ} (hu₁ : 0 < u₁) (hd0 : 0 ≤ d)
    (hu_lo : u₁ ≤ u) (hu_hi : u ≤ (4 / 3 : ℝ) * u₁)
    (hsep : d ≤ u₁ / 2 ∨ (7 * u₁ < |Δ| ∧ 15 * d < |Δ|)) :
    (3 / 16 : ℝ) * selbergZeroWeight u₁ d Δ ≤ hadamardPairedKernel u d Δ := by
  rw [hadamardPairedKernel, selbergZeroWeight]
  split_ifs with hd_good
  · have hud_pos : u₁ / 2 ≤ u - d := by linarith
    have hterm2_nn : 0 ≤ (u + d) / ((u + d) ^ 2 + Δ ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    have hden1_le : (u - d) ^ 2 + Δ ^ 2 ≤ 2 * (u₁ ^ 2 + Δ ^ 2) := by
      have : (u - d) ^ 2 ≤ (16 / 9 : ℝ) * u₁ ^ 2 := by nlinarith
      linarith [sq_nonneg u₁, sq_nonneg Δ]
    have hden1_pos : 0 < (u - d) ^ 2 + Δ ^ 2 := by nlinarith
    have hden_pos : 0 < u₁ ^ 2 + Δ ^ 2 := by positivity
    have hterm1 : (1 / 4 : ℝ) * (u₁ / (u₁ ^ 2 + Δ ^ 2)) ≤ (u - d) / ((u - d) ^ 2 + Δ ^ 2) := by
      calc (1 / 4 : ℝ) * (u₁ / (u₁ ^ 2 + Δ ^ 2))
          = (u₁ / 2) / (2 * (u₁ ^ 2 + Δ ^ 2)) := by field_simp [hden_pos.ne']; ring
        _ ≤ (u - d) / ((u - d) ^ 2 + Δ ^ 2) :=
            div_le_div₀ (by linarith) hud_pos hden1_pos hden1_le
    linarith [div_nonneg hu₁.le hden_pos.le]
  · rcases hsep with hd_le | ⟨h7, h15⟩
    · exact absurd hd_le hd_good
    have hΔ2_pos : 0 < Δ ^ 2 := by
      have : 0 < |Δ| := by linarith
      exact sq_pos_of_pos (abs_pos.mp this |> sq_pos_of_ne_zero) |> fun _ ↦ by
        rw [← sq_abs]; positivity
    have hΔ_7 : 49 * u₁ ^ 2 < Δ ^ 2 := by
      have := pow_lt_pow_left₀ h7 (by positivity) two_ne_zero
      rw [sq_abs] at this; linarith
    have hΔ_15 : 225 * d ^ 2 < Δ ^ 2 := by
      have := pow_lt_pow_left₀ h15 (by positivity) two_ne_zero
      rw [sq_abs] at this; linarith
    have hD1_pos : 0 < (u - d) ^ 2 + Δ ^ 2 := by positivity
    have hD2_pos : 0 < (u + d) ^ 2 + Δ ^ 2 := by positivity
    have hcomb : (u - d) / ((u - d) ^ 2 + Δ ^ 2) + (u + d) / ((u + d) ^ 2 + Δ ^ 2) =
        2 * u * (u ^ 2 + Δ ^ 2 - d ^ 2) /
          (((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2)) := by
      field_simp [hD1_pos.ne', hD2_pos.ne']; ring
    rw [hcomb]
    have hD1_le : (u - d) ^ 2 + Δ ^ 2 ≤ 2 * Δ ^ 2 := by nlinarith
    have hD2_le : (u + d) ^ 2 + Δ ^ 2 ≤ 2 * Δ ^ 2 := by nlinarith
    have hnum_ge : (3 / 2 : ℝ) * u₁ * Δ ^ 2 ≤ 2 * u * (u ^ 2 + Δ ^ 2 - d ^ 2) := by nlinarith
    have hden_le : ((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2) ≤ 4 * Δ ^ 4 := by
      calc ((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2)
          ≤ (2 * Δ ^ 2) * (2 * Δ ^ 2) := mul_le_mul hD1_le hD2_le (by positivity) (by positivity)
        _ = 4 * Δ ^ 4 := by ring
    calc (3 / 16 : ℝ) * (u₁ / Δ ^ 2)
        ≤ (3 / 8 : ℝ) * (u₁ / Δ ^ 2) := by
          have : 0 ≤ u₁ / Δ ^ 2 := by positivity
          linarith
      _ = ((3 / 2 : ℝ) * u₁ * Δ ^ 2) / (4 * Δ ^ 4) := by field_simp [hΔ2_pos.ne']; ring
      _ ≤ (2 * u * (u ^ 2 + Δ ^ 2 - d ^ 2)) /
            (((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2)) :=
          div_le_div₀ (by nlinarith) hnum_ge (by positivity) hden_le

private lemma abs_integral_mul_hadamardPairedKernel_le {u₁ d Δ : ℝ} (hu₁ : 0 < u₁)
    (hd0 : 0 ≤ d) (hΔ : Δ ≠ 0)
    (hsep : d ≤ u₁ / 2 ∨ (7 * u₁ < |Δ| ∧ 15 * d < |Δ|)) :
    |∫ u in (0 : ℝ)..((4 / 3 : ℝ) * u₁), u * hadamardPairedKernel u d Δ| ≤
      12 * u₁ ^ 2 * selbergZeroWeight u₁ d Δ := by
  set U : ℝ := (4 / 3 : ℝ) * u₁
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hc_int : Continuous (fun u : ℝ ↦ u * hadamardPairedKernel u d Δ) := by
    unfold hadamardPairedKernel
    refine continuous_id.mul (Continuous.add ?_ ?_)
    · exact (continuous_id.sub continuous_const).div (by fun_prop) fun u ↦ by positivity
    · exact (continuous_id.add continuous_const).div (by fun_prop) fun u ↦ by positivity
  rw [selbergZeroWeight]
  split_ifs with hd_good
  · by_cases hΔ_big : u₁ ≤ |Δ|
    · have hden_pos : 0 < u₁ ^ 2 + Δ ^ 2 := by positivity
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) U,
          |u * hadamardPairedKernel u d Δ| ≤ (19 / 3 : ℝ) * u₁ * U / (u₁ ^ 2 + Δ ^ 2) := by
        intro u ⟨hu0, huU⟩
        have hden_ge : ∀ v : ℝ, (1 / 2 : ℝ) * (u₁ ^ 2 + Δ ^ 2) ≤ v ^ 2 + Δ ^ 2 := fun v ↦ by
          have : u₁ ^ 2 ≤ Δ ^ 2 := by
            have := pow_le_pow_left₀ hu₁.le hΔ_big 2; rwa [sq_abs] at this
          nlinarith [sq_nonneg v]
        have hD1 : 0 < (u - d) ^ 2 + Δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hΔ2_pos
        have hD2 : 0 < (u + d) ^ 2 + Δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hΔ2_pos
        have hnum1 : |u - d| ≤ (4 / 3 : ℝ) * u₁ := by
          rw [abs_le]; constructor <;> dsimp [U] at huU <;> linarith
        have hnum2 : |u + d| ≤ (11 / 6 : ℝ) * u₁ := by
          rw [abs_le]; constructor <;> dsimp [U] at huU <;> linarith
        have hk1 : |(u - d) / ((u - d) ^ 2 + Δ ^ 2)| ≤ (8 / 3 : ℝ) * u₁ / (u₁ ^ 2 + Δ ^ 2) := by
          rw [abs_div, abs_of_pos hD1]
          calc |u - d| / ((u - d) ^ 2 + Δ ^ 2)
              ≤ ((4 / 3 : ℝ) * u₁) / ((1 / 2 : ℝ) * (u₁ ^ 2 + Δ ^ 2)) :=
                div_le_div₀ (by positivity) hnum1 (by positivity) (hden_ge _)
            _ = (8 / 3 : ℝ) * u₁ / (u₁ ^ 2 + Δ ^ 2) := by field_simp [hden_pos.ne']; ring
        have hk2 : |(u + d) / ((u + d) ^ 2 + Δ ^ 2)| ≤ (11 / 3 : ℝ) * u₁ / (u₁ ^ 2 + Δ ^ 2) := by
          rw [abs_div, abs_of_pos hD2]
          calc |u + d| / ((u + d) ^ 2 + Δ ^ 2)
              ≤ ((11 / 6 : ℝ) * u₁) / ((1 / 2 : ℝ) * (u₁ ^ 2 + Δ ^ 2)) :=
                div_le_div₀ (by positivity) hnum2 (by positivity) (hden_ge _)
            _ = (11 / 3 : ℝ) * u₁ / (u₁ ^ 2 + Δ ^ 2) := by field_simp [hden_pos.ne']; ring
        have hk : |hadamardPairedKernel u d Δ| ≤ (19 / 3 : ℝ) * u₁ / (u₁ ^ 2 + Δ ^ 2) := by
          rw [hadamardPairedKernel]
          exact (abs_add_le _ _).trans ((add_le_add hk1 hk2).trans_eq (by ring))
        rw [abs_mul, abs_of_nonneg hu0]
        calc u * |hadamardPairedKernel u d Δ|
            ≤ U * ((19 / 3 : ℝ) * u₁ / (u₁ ^ 2 + Δ ^ 2)) :=
              mul_le_mul huU hk (abs_nonneg _) hU_pos.le
          _ = (19 / 3 : ℝ) * u₁ * U / (u₁ ^ 2 + Δ ^ 2) := by ring
      calc |∫ u in (0 : ℝ)..U, u * hadamardPairedKernel u d Δ|
          ≤ ∫ u in (0 : ℝ)..U, |u * hadamardPairedKernel u d Δ| :=
            intervalIntegral.abs_integral_le_integral_abs hU_pos.le
        _ ≤ ∫ _u in (0 : ℝ)..U, ((19 / 3 : ℝ) * u₁ * U / (u₁ ^ 2 + Δ ^ 2)) :=
            intervalIntegral.integral_mono_on hU_pos.le (hc_int.abs.intervalIntegrable 0 U)
              intervalIntegrable_const fun u hu ↦ hpt u hu
        _ = U * ((19 / 3 : ℝ) * u₁ * U / (u₁ ^ 2 + Δ ^ 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ ≤ 12 * u₁ ^ 2 * (u₁ / (u₁ ^ 2 + Δ ^ 2)) := by
            dsimp [U]
            rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right (by nlinarith [pow_pos hu₁ 3]) hden_pos.le
    · push Not at hΔ_big
      -- Decompose `u * K(u, d, Δ) = g_bdd u + g_log' u` where `|g_bdd u| ≤ 2` and `g_log` is
      -- `(d / 2) * log ((u - d)^2 + Δ^2) - (d / 2) * log ((u + d)^2 + Δ^2)`.
      let g_bdd : ℝ → ℝ := fun u ↦
        (u - d) ^ 2 / ((u - d) ^ 2 + Δ ^ 2) + (u + d) ^ 2 / ((u + d) ^ 2 + Δ ^ 2)
      let g_der : ℝ → ℝ := fun u ↦
        d * (u - d) / ((u - d) ^ 2 + Δ ^ 2) - d * (u + d) / ((u + d) ^ 2 + Δ ^ 2)
      let G_log : ℝ → ℝ := fun u ↦
        (d / 2) * Real.log ((u - d) ^ 2 + Δ ^ 2) - (d / 2) * Real.log ((u + d) ^ 2 + Δ ^ 2)
      have hdecomp : ∀ u : ℝ, u * hadamardPairedKernel u d Δ = g_bdd u + g_der u := fun u ↦ by
        dsimp [hadamardPairedKernel, g_bdd, g_der]
        ring
      have hc_bdd : Continuous g_bdd := by
        dsimp [g_bdd]
        exact (((continuous_id.sub continuous_const).pow 2).div (by fun_prop)
          fun _ ↦ by positivity).add
          (((continuous_id.add continuous_const).pow 2).div (by fun_prop)
          fun _ ↦ by positivity)
      have hc_der : Continuous g_der := by
        dsimp [g_der]
        exact ((continuous_const.mul (continuous_id.sub continuous_const)).div (by fun_prop)
          fun _ ↦ by positivity).sub
          ((continuous_const.mul (continuous_id.add continuous_const)).div (by fun_prop)
          fun _ ↦ by positivity)
      have hG_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) U, HasDerivAt G_log (g_der u) u := by
        intro u _
        have hd1 : HasDerivAt (fun x : ℝ ↦ (x - d) ^ 2 + Δ ^ 2) (2 * (u - d)) u := by
          simpa [mul_one] using (((hasDerivAt_id' u).sub_const d).pow 2).add_const (Δ ^ 2)
        have hd2 : HasDerivAt (fun x : ℝ ↦ (x + d) ^ 2 + Δ ^ 2) (2 * (u + d)) u := by
          simpa [mul_one] using (((hasDerivAt_id' u).add_const d).pow 2).add_const (Δ ^ 2)
        have hl1 := (hd1.log (by positivity)).const_mul (d / 2)
        have hl2 := (hd2.log (by positivity)).const_mul (d / 2)
        refine (hl1.sub hl2).congr_deriv ?_
        dsimp [g_der]
        field_simp [(by positivity : (u - d) ^ 2 + Δ ^ 2 ≠ 0),
          (by positivity : (u + d) ^ 2 + Δ ^ 2 ≠ 0)]
      have hint_bdd : |∫ u in (0 : ℝ)..U, g_bdd u| ≤ 2 * U := by
        have hnn : 0 ≤ ∫ u in (0 : ℝ)..U, g_bdd u :=
          intervalIntegral.integral_nonneg hU_pos.le fun u _ ↦ by dsimp [g_bdd]; positivity
        rw [abs_of_nonneg hnn]
        calc (∫ u in (0 : ℝ)..U, g_bdd u)
            ≤ ∫ _u in (0 : ℝ)..U, (2 : ℝ) :=
              intervalIntegral.integral_mono_on hU_pos.le (hc_bdd.intervalIntegrable 0 U)
                intervalIntegrable_const fun u _ ↦ by
                  dsimp [g_bdd]
                  have h1 : (u - d) ^ 2 / ((u - d) ^ 2 + Δ ^ 2) ≤ 1 :=
                    (div_le_one (by positivity)).mpr (by linarith)
                  have h2 : (u + d) ^ 2 / ((u + d) ^ 2 + Δ ^ 2) ≤ 1 :=
                    (div_le_one (by positivity)).mpr (by linarith)
                  linarith
          _ = 2 * U := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      have hint_der : |∫ u in (0 : ℝ)..U, g_der u| ≤ 2 * u₁ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
          (hc_der.intervalIntegrable 0 U)]
        have hG0 : G_log 0 = 0 := by dsimp [G_log]; simp
        rw [hG0, sub_zero]
        have hG_U : G_log U =
            -(d / 2) * Real.log (((U + d) ^ 2 + Δ ^ 2) / ((U - d) ^ 2 + Δ ^ 2)) := by
          dsimp [G_log]
          rw [Real.log_div (by positivity) (by positivity)]
          ring
        rw [hG_U, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ d / 2)]
        have hrat_ge1 : 1 ≤ ((U + d) ^ 2 + Δ ^ 2) / ((U - d) ^ 2 + Δ ^ 2) :=
          (one_le_div (by positivity)).mpr (by dsimp [U]; nlinarith)
        have hrat_le9 : ((U + d) ^ 2 + Δ ^ 2) / ((U - d) ^ 2 + Δ ^ 2) ≤ 9 := by
          rw [div_le_iff₀ (by positivity)]
          dsimp [U]
          nlinarith
        rw [abs_of_nonneg (Real.log_nonneg hrat_ge1)]
        have hlog9 : Real.log (((U + d) ^ 2 + Δ ^ 2) / ((U - d) ^ 2 + Δ ^ 2)) ≤ 8 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        calc (d / 2) * Real.log (((U + d) ^ 2 + Δ ^ 2) / ((U - d) ^ 2 + Δ ^ 2))
            ≤ (u₁ / 4) * 8 := mul_le_mul (by linarith) hlog9 (Real.log_nonneg hrat_ge1)
                (by positivity)
          _ = 2 * u₁ := by ring
      have hu₁_lb : u₁ / 2 ≤ u₁ ^ 2 * (u₁ / (u₁ ^ 2 + Δ ^ 2)) := by
        have hΔ_sq : Δ ^ 2 ≤ u₁ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg Δ) hΔ_big.le 2; rwa [sq_abs] at this
        calc u₁ / 2 = u₁ ^ 3 / (2 * u₁ ^ 2) := by field_simp [hu₁.ne']
          _ ≤ u₁ ^ 3 / (u₁ ^ 2 + Δ ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ = u₁ ^ 2 * (u₁ / (u₁ ^ 2 + Δ ^ 2)) := by ring
      rw [intervalIntegral.integral_congr fun u _ ↦ hdecomp u,
        intervalIntegral.integral_add (hc_bdd.intervalIntegrable 0 U)
          (hc_der.intervalIntegrable 0 U)]
      calc |(∫ u in (0 : ℝ)..U, g_bdd u) + (∫ u in (0 : ℝ)..U, g_der u)|
          ≤ |∫ u in (0 : ℝ)..U, g_bdd u| + |∫ u in (0 : ℝ)..U, g_der u| := abs_add_le _ _
        _ ≤ 2 * U + 2 * u₁ := add_le_add hint_bdd hint_der
        _ = (14 / 3 : ℝ) * u₁ := by dsimp [U]; ring
        _ ≤ 12 * (u₁ / 2) := by linarith
        _ ≤ 12 * (u₁ ^ 2 * (u₁ / (u₁ ^ 2 + Δ ^ 2))) :=
            mul_le_mul_of_nonneg_left hu₁_lb (by norm_num)
        _ = 12 * u₁ ^ 2 * (u₁ / (u₁ ^ 2 + Δ ^ 2)) := by ring
  · rcases hsep with hd_le | ⟨h7, h15⟩
    · exact absurd hd_le hd_good
    have hΔ_7 : 49 * u₁ ^ 2 < Δ ^ 2 := by
      have := pow_lt_pow_left₀ h7 (by positivity) two_ne_zero
      rw [sq_abs] at this; linarith
    have hΔ_15 : 225 * d ^ 2 < Δ ^ 2 := by
      have := pow_lt_pow_left₀ h15 (by positivity) two_ne_zero
      rw [sq_abs] at this; linarith
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) U,
        0 ≤ u * hadamardPairedKernel u d Δ ∧
          u * hadamardPairedKernel u d Δ ≤ 4 * U ^ 2 / Δ ^ 2 := by
      intro u ⟨hu0, huU⟩
      have hD1_pos : 0 < (u - d) ^ 2 + Δ ^ 2 := by positivity
      have hD2_pos : 0 < (u + d) ^ 2 + Δ ^ 2 := by positivity
      have hcomb : hadamardPairedKernel u d Δ =
          2 * u * (u ^ 2 + Δ ^ 2 - d ^ 2) /
            (((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2)) := by
        rw [hadamardPairedKernel]; field_simp [hD1_pos.ne', hD2_pos.ne']; ring
      rw [hcomb]
      have hnum_nn : 0 ≤ u ^ 2 + Δ ^ 2 - d ^ 2 := by nlinarith
      refine ⟨mul_nonneg hu0 (div_nonneg (by positivity) (by positivity)), ?_⟩
      have hnum_le : 2 * u * (u ^ 2 + Δ ^ 2 - d ^ 2) ≤ 4 * U * Δ ^ 2 := by
        have hu2 : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu0 huU 2
        have hU2_le : U ^ 2 ≤ Δ ^ 2 := by dsimp [U]; nlinarith
        nlinarith
      have hden_ge : Δ ^ 4 ≤ ((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2) := by
        calc Δ ^ 4 = Δ ^ 2 * Δ ^ 2 := by ring
          _ ≤ ((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2) :=
              mul_le_mul (by linarith [sq_nonneg (u - d)]) (by linarith [sq_nonneg (u + d)])
                (by positivity) (by positivity)
      calc u * (2 * u * (u ^ 2 + Δ ^ 2 - d ^ 2) /
              (((u - d) ^ 2 + Δ ^ 2) * ((u + d) ^ 2 + Δ ^ 2)))
          ≤ U * ((4 * U * Δ ^ 2) / Δ ^ 4) :=
            mul_le_mul huU (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge)
              (div_nonneg (by positivity) (by positivity)) hU_pos.le
        _ = 4 * U ^ 2 / Δ ^ 2 := by field_simp [hΔ2_pos.ne']
    have hnn_int : 0 ≤ ∫ u in (0 : ℝ)..U, u * hadamardPairedKernel u d Δ :=
      intervalIntegral.integral_nonneg hU_pos.le fun u hu ↦ (hpt u hu).1
    rw [abs_of_nonneg hnn_int]
    calc (∫ u in (0 : ℝ)..U, u * hadamardPairedKernel u d Δ)
        ≤ ∫ _u in (0 : ℝ)..U, (4 * U ^ 2 / Δ ^ 2) :=
          intervalIntegral.integral_mono_on hU_pos.le (hc_int.intervalIntegrable 0 U)
            intervalIntegrable_const fun u hu ↦ (hpt u hu).2
      _ = U * (4 * U ^ 2 / Δ ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ 12 * u₁ ^ 2 * (u₁ / Δ ^ 2) := by
          dsimp [U]
          rw [mul_div_assoc', mul_div_assoc']
          exact div_le_div_of_nonneg_right (by nlinarith) hΔ2_pos.le

end PaperLib.LSeries
