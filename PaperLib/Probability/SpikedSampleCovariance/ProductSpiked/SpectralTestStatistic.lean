/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.HelfferSjostrand
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinStability

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expected Linear Spectral Statistics via Helffer–Sjöstrand

This file lifts the scalar Helffer–Sjöstrand resolvent recovery formula
(`ProbabilityTheory.helfferSjostrand_resolvent_eq`) and holomorphic vanishing principle
(`ProbabilityTheory.helfferSjostrand_holomorphic_vanish`) to traces of anisotropic sample
covariance resolvents, yielding a split-scale expectation bound for smooth compactly supported
linear spectral statistics.

## Main results

* `ProbabilityTheory.helfferSjostrand_spectral_sum_eq`: exact recovery of `∑ i, f (λ_i(M))` for
  any real Hermitian matrix `M`.
* `ProbabilityTheory.helfferSjostrand_expectation_split_bound`: split-scale upper bound on
  `𝔼[∑ i, f (λ_i(M_n))]` in terms of a low-`y` `O(η_n^q)` piece and a high-`y` error bound on
  `n (𝔼[companionStieltjes] - m₀) - g`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix ComplexConjugate BigOperators ContDiff
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

section SpectralTestStatistic

private lemma trace_inv_ofRealMat_sub_smul_one {p : ℕ} [Nonempty (Fin p)]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    (ofRealMat M - z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹.trace =
      ∑ i : Fin p, ((hM.eigenvalues i : ℂ) - z)⁻¹ := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have h1 := resolventTransform_spectralMeasure_real hM hz
  rw [resolventTransform_apply, Matrix.integral_spectralMeasure, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast] at h1
  have h2 := mul_left_cancel₀ (inv_ne_zero hp_ne) h1
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [resolvent, Ring.inverse_eq_inv']

/-- **Helffer–Sjöstrand spectral sum identity** for any real Hermitian matrix `M`. -/
theorem helfferSjostrand_spectral_sum_eq {p : ℕ} [Nonempty (Fin p)]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian)
    {f χ : ℝ → ℝ} {A B η₀ : ℝ} (hAB : A ≤ B) (hη₀ : 0 < η₀)
    (hf : ContDiff ℝ ∞ f) (hf_supp : tsupport f ⊆ Ioo A B)
    (hχ : ContDiff ℝ ∞ χ) (hχ_one : ∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ y = 1)
    (hχη₀ : χ η₀ = 0) {q : ℕ} (hq : 1 ≤ q) :
    ∑ i : Fin p, f (hM.eigenvalues i) =
      Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in A..B,
        (dbarAlmostAnalyticExt f χ q x y *
          (ofRealMat M - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹.trace).re := by
  have htr_eq : ∀ x y : ℝ, 0 < y →
      (ofRealMat M - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹.trace =
        ∑ i : Fin p, ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹ := fun x y hy ↦
    trace_inv_ofRealMat_sub_smul_one hM (by simp [hy.ne'])
  obtain ⟨C₁, C₂, hC₁, hC₂, hdbar_small, hdbar_all⟩ :=
    norm_dbarAlmostAnalyticExt_le hAB hη₀ hf hχ hχ_one q
  have hdbar_cont : Continuous (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.1 p.2) :=
    continuous_dbarAlmostAnalyticExt hf hχ q
  have hterm_int_x : ∀ (i : Fin p) (y : ℝ), 0 < y → IntervalIntegrable
      (fun x : ℝ ↦ (dbarAlmostAnalyticExt f χ q x y *
        ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re) volume A B := fun i y hy ↦ by
    have hcont_x : Continuous (fun x : ℝ ↦ (dbarAlmostAnalyticExt f χ q x y *
        ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re) :=
      Complex.continuous_re.comp <|
        (hdbar_cont.comp (continuous_id.prodMk continuous_const)).mul
          ((continuous_const.sub (Complex.continuous_ofReal.add continuous_const)).inv₀
            fun x h ↦ by
              have : y = 0 := by simpa using congrArg Complex.im h
              exact hy.ne' this)
    exact hcont_x.intervalIntegrable A B
  have hterm_int_y : ∀ i : Fin p, IntervalIntegrable (fun y : ℝ ↦ ∫ x in A..B,
      (dbarAlmostAnalyticExt f χ q x y *
        ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re) volume 0 η₀ := fun i ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₀.le]
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ ∫ x in A..B,
        (dbarAlmostAnalyticExt f χ q x y *
          ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re)
        (volume.restrict (Ioc 0 η₀)) := by
      have hz_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (p.1 : ℂ) * I)
          (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B) :=
        (Complex.continuous_ofReal.comp continuous_snd).continuousOn.add
          ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_const)
      have hcont_p : ContinuousOn (fun p : ℝ × ℝ ↦
          (dbarAlmostAnalyticExt f χ q p.2 p.1 *
            ((hM.eigenvalues i : ℂ) - ((p.2 : ℂ) + (p.1 : ℂ) * I))⁻¹).re)
          (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B) :=
        Complex.continuous_re.comp_continuousOn
          ((hdbar_cont.comp continuous_swap).continuousOn.mul
            (ContinuousOn.inv₀ (continuousOn_const.sub hz_cont) fun p hp h ↦ by
              have : p.1 = 0 := by simpa using congrArg Complex.im h
              exact hp.1.1.ne' this))
      have hm_p : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          (dbarAlmostAnalyticExt f χ q p.2 p.1 *
            ((hM.eigenvalues i : ℂ) - ((p.2 : ℂ) + (p.1 : ℂ) * I))⁻¹).re)
          ((volume.prod volume).restrict (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B)) :=
        hcont_p.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
      rw [← Measure.prod_restrict] at hm_p
      simp_rw [intervalIntegral.integral_of_le hAB]
      exact hm_p.integral_prod_right'
    refine Integrable.of_bound hmeas
      ((B - A) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_)
    have hbd_in : ∀ x ∈ uIoc A B,
        ‖(dbarAlmostAnalyticExt f χ q x y *
          ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re‖ ≤
          max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)) := fun x hx ↦ by
      have hx' : x ∈ Icc A B := Ioc_subset_Icc_self (by simpa [uIoc_of_le hAB] using hx)
      have him : y ≤ ‖(hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ := by
        have h1 : ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I)).im = -y := by simp
        have h2 := Complex.abs_im_le_norm ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))
        rw [h1, abs_neg, abs_of_pos hy.1] at h2; exact h2
      have hinv : ‖((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ y⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ hy.1 him
      rw [Real.norm_eq_abs]
      have hbase : |(dbarAlmostAnalyticExt f χ q x y *
          ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re| ≤
          ‖dbarAlmostAnalyticExt f χ q x y‖ * y⁻¹ :=
        (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left hinv (norm_nonneg _)))
      by_cases hy2 : y ≤ η₀ / 2
      · refine hbase.trans ((mul_le_mul_of_nonneg_right
            (hdbar_small x hx' y ⟨hy.1.le, hy2⟩) (inv_nonneg.mpr hy.1.le)).trans ?_)
        have hpow : y ^ q * y⁻¹ = y ^ (q - 1) := by
          cases q with
          | zero => omega
          | succ m => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hy.1.ne']
        rw [mul_assoc, hpow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy2 (q - 1)) hC₁).trans
          (le_max_left _ _)
      · push Not at hy2
        refine hbase.trans ((mul_le_mul_of_nonneg_right
            (hdbar_all x hx' y ⟨hy.1.le, hy.2⟩) (inv_nonneg.mpr hy.1.le)).trans ?_)
        rw [← div_eq_mul_inv]
        exact (div_le_div_of_nonneg_left hC₂ (half_pos hη₀) hy2.le).trans (le_max_right _ _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_in
    simpa [abs_of_nonneg (sub_nonneg.mpr hAB), mul_comm] using h1
  calc ∑ i : Fin p, f (hM.eigenvalues i)
      = ∑ i : Fin p, Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in A..B,
          (dbarAlmostAnalyticExt f χ q x y *
            ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re :=
        Finset.sum_congr rfl fun i _ ↦
          (helfferSjostrand_resolvent_eq hAB hη₀ hf hf_supp hχ hχ_one hχη₀ hq _).symm
    _ = Real.pi⁻¹ * ∑ i : Fin p, ∫ y in (0 : ℝ)..η₀, ∫ x in A..B,
          (dbarAlmostAnalyticExt f χ q x y *
            ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re := by
        rw [Finset.mul_sum]
    _ = Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∑ i : Fin p, ∫ x in A..B,
          (dbarAlmostAnalyticExt f χ q x y *
            ((hM.eigenvalues i : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re := by
        rw [intervalIntegral.integral_finsetSum fun i _ ↦ hterm_int_y i]
    _ = Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in A..B,
          (dbarAlmostAnalyticExt f χ q x y *
            (ofRealMat M - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹.trace).re := by
        congr 1
        rw [intervalIntegral.integral_of_le hη₀.le, intervalIntegral.integral_of_le hη₀.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hterm_int_x i y hy.1]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [htr_eq x y hy.1, Finset.mul_sum, Complex.re_sum]

/-- **Expected linear spectral statistic representation & split-scale bound**: for `0 < A ≤ B`,
`0 < η_n ≤ η₀ / 2`, `1 ≤ q`, and holomorphic real-on-`[A, B]` functions `m₀, g`, the expected
spectral sum `𝔼[∑ f(λ_i)]` is bounded by a low-`y` `O((p + n M₀ + M_g) η_n^q)` piece plus a
high-`y` bound on `‖n (𝔼[companionStieltjes] - m₀) - g‖` over `[η_n, η₀]`. -/
theorem helfferSjostrand_expectation_split_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    (A_mat : Matrix (Fin p) (Fin p) ℝ) {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW_meas : AEMeasurable W P)
    {f χ : ℝ → ℝ} {A B η₀ η_n : ℝ}
    (hA_pos : 0 < A) (hAB : A ≤ B) (hη₀ : 0 < η₀) (hη_n_pos : 0 < η_n) (hη_n_lt : η_n ≤ η₀ / 2)
    (hf : ContDiff ℝ ∞ f) (hf_supp : tsupport f ⊆ Ioo A B)
    (hχ : ContDiff ℝ ∞ χ) (hχ_one : ∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), χ y = 1)
    (hχη₀ : χ η₀ = 0) {q : ℕ} (hq : 1 ≤ q)
    {m₀ g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hm₀_hol : DifferentiableOn ℂ m₀ U) (hg_hol : DifferentiableOn ℂ g U)
    (hrect : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀, (x : ℂ) + (y : ℂ) * I ∈ U)
    (hm₀_real : ∀ x ∈ Icc A B, (m₀ (x : ℂ)).im = 0)
    (hg_real : ∀ x ∈ Icc A B, (g (x : ℂ)).im = 0)
    {C₁ C₂ M₀ M_g E_hi : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hdbar_small : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) (η₀ / 2),
      ‖dbarAlmostAnalyticExt f χ q x y‖ ≤ C₁ * y ^ q)
    (hdbar_all : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀,
      ‖dbarAlmostAnalyticExt f χ q x y‖ ≤ C₂)
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g) (hE_hi : 0 ≤ E_hi)
    (hm₀_bd : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀, ‖m₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤ M₀)
    (hg_bd : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀, ‖g ((x : ℂ) + (y : ℂ) * I)‖ ≤ M_g)
    (hE_bd : ∀ x ∈ Icc A B, ∀ y ∈ Icc η_n η₀,
      ‖(n : ℂ) * ((∫ v, companionStieltjes A_mat (W v) ((x : ℂ) + (y : ℂ) * I) ∂P) -
          m₀ ((x : ℂ) + (y : ℂ) * I)) - g ((x : ℂ) + (y : ℂ) * I)‖ ≤ E_hi) :
    ∫ v, (∑ i : Fin p,
        f ((Matrix.isHermitian_anisotropicSampleCovariance A_mat (W v)).eigenvalues i)) ∂P ≤
      Real.pi⁻¹ * (B - A) *
        (C₁ * ((p : ℝ) * η_n ^ q +
            ((p : ℝ) + (n : ℝ)) * A⁻¹ * η_n ^ (q + 1) +
            ((n : ℝ) * M₀ + M_g) * η_n ^ (q + 1)) +
          C₂ * η₀ * E_hi) := by
  have hA_supp : A ∉ tsupport f := fun h ↦ (hf_supp h).1.ne rfl
  have hB_supp : B ∉ tsupport f := fun h ↦ (hf_supp h).2.ne rfl
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let F_tr : Ω → ℝ × ℝ → ℝ := fun v p_xy ↦
    (dbarAlmostAnalyticExt f χ q p_xy.2 p_xy.1 *
      (anisotropicResolvent A_mat (W v) ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I)).trace).re
  have hdbar_cont : Continuous (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.1 p.2) :=
    continuous_dbarAlmostAnalyticExt hf hχ q
  let μ_xy : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) η₀)).prod (volume.restrict (Ioc A B))
  have hF_bd : ∀ v : Ω, ∀ p_xy ∈ Ioc (0 : ℝ) η₀ ×ˢ Ioc A B,
      ‖F_tr v p_xy‖ ≤ (p : ℝ) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)) := fun v p_xy hp ↦ by
    have hy_pos : 0 < p_xy.1 := hp.1.1
    have hz_im : 0 < ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I).im := by simp [hy_pos]
    have htr_le : ‖(anisotropicResolvent A_mat (W v) ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I)).trace‖ ≤
        (p : ℝ) * p_xy.1⁻¹ := by
      have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm
        (anisotropicResolvent A_mat (W v) ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I))
      simp only [Fintype.card_fin] at h1
      have h2 := l2_opNorm_anisotropicResolvent_le A_mat (W v) hz_im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_add] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg p))
    have hbase : ‖F_tr v p_xy‖ ≤
        ‖dbarAlmostAnalyticExt f χ q p_xy.2 p_xy.1‖ * ((p : ℝ) * p_xy.1⁻¹) :=
      (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left htr_le (norm_nonneg _)))
    by_cases hy2 : p_xy.1 ≤ η₀ / 2
    · refine hbase.trans ((mul_le_mul_of_nonneg_right
          (hdbar_small p_xy.2 (Ioc_subset_Icc_self hp.2) p_xy.1 ⟨hy_pos.le, hy2⟩)
          (by positivity)).trans ?_)
      have hpow : p_xy.1 ^ q * p_xy.1⁻¹ = p_xy.1 ^ (q - 1) := by
        cases q with
        | zero => omega
        | succ m => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hy_pos.ne']
      calc C₁ * p_xy.1 ^ q * ((p : ℝ) * p_xy.1⁻¹)
          = (p : ℝ) * (C₁ * (p_xy.1 ^ q * p_xy.1⁻¹)) := by ring
        _ = (p : ℝ) * (C₁ * p_xy.1 ^ (q - 1)) := by rw [hpow]
        _ ≤ (p : ℝ) * (C₁ * (η₀ / 2) ^ (q - 1)) := by gcongr
        _ ≤ (p : ℝ) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)) := by
            gcongr; exact le_max_left _ _
    · push Not at hy2
      refine hbase.trans ((mul_le_mul_of_nonneg_right
          (hdbar_all p_xy.2 (Ioc_subset_Icc_self hp.2) p_xy.1 ⟨hy_pos.le, hp.1.2⟩)
          (by positivity)).trans ?_)
      calc C₂ * ((p : ℝ) * p_xy.1⁻¹)
          = (p : ℝ) * (C₂ / p_xy.1) := by rw [div_eq_mul_inv]; ring
        _ ≤ (p : ℝ) * (C₂ / (η₀ / 2)) := by gcongr
        _ ≤ (p : ℝ) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)) := by
            gcongr; exact le_max_right _ _
  have hμ_eq : μ_xy = (volume.prod volume).restrict (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B) :=
    Measure.prod_restrict _ _
  have hF_meas : AEStronglyMeasurable (fun q_ω : Ω × (ℝ × ℝ) ↦ F_tr q_ω.1 q_ω.2)
      (P.prod μ_xy) := by
    have hmat_meas : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × (ℝ × ℝ) ↦
        (dbarAlmostAnalyticExt f χ q q_m.2.2 q_m.2.1 *
          (anisotropicResolvent A_mat q_m.1 ((q_m.2.2 : ℂ) + (q_m.2.1 : ℂ) * I)).trace).re) := by
      have hsub_meas : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × (ℝ × ℝ) ↦
          ofRealMat (Matrix.anisotropicSampleCovariance A_mat q_m.1) -
            ((q_m.2.2 : ℂ) + (q_m.2.1 : ℂ) * I) • (1 : Matrix (Fin p) (Fin p) ℂ)) := by
        have hcov : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × (ℝ × ℝ) ↦
            ofRealMat (Matrix.anisotropicSampleCovariance A_mat q_m.1)) :=
          (measurable_ofRealMat.comp (Matrix.measurable_anisotropicSampleCovariance A_mat)).comp
            measurable_fst
        have hz_m : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × (ℝ × ℝ) ↦
            (q_m.2.2 : ℂ) + (q_m.2.1 : ℂ) * I) :=
          (Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_snd)).add
            ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)).mul
              measurable_const)
        refine Measurable.of_eval_matrix _ fun i j ↦ ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact (Matrix.measurable_apply.comp hcov).sub (hz_m.mul measurable_const)
      have hres_tr : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × (ℝ × ℝ) ↦
          (anisotropicResolvent A_mat q_m.1 ((q_m.2.2 : ℂ) + (q_m.2.1 : ℂ) * I)).trace) :=
        Finset.measurable_sum _ fun i _ ↦
          Matrix.measurable_apply.comp (TauCeti.measurable_matrix_inv.comp hsub_meas)
      exact Complex.continuous_re.measurable.comp <|
        ((hdbar_cont.comp continuous_swap).measurable.comp measurable_snd).mul hres_tr
    exact (hmat_meas.comp_aemeasurable
      ((hW_meas.comp_fst).prodMk measurable_snd.aemeasurable)).aestronglyMeasurable
  have hF_int : Integrable (fun q_ω : Ω × (ℝ × ℝ) ↦ F_tr q_ω.1 q_ω.2) (P.prod μ_xy) := by
    refine Integrable.of_bound hF_meas
      ((p : ℝ) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2))) ?_
    have hae_xy : ∀ᵐ p_xy ∂μ_xy, p_xy ∈ Ioc (0 : ℝ) η₀ ×ˢ Ioc A B :=
      hμ_eq ▸ ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    exact (Measure.quasiMeasurePreserving_snd.ae hae_xy).mono fun q_ω hp ↦
      hF_bd q_ω.1 q_ω.2 hp
  have hsum_eq : ∀ v : Ω,
      ∑ i : Fin p,
        f ((Matrix.isHermitian_anisotropicSampleCovariance A_mat (W v)).eigenvalues i) =
      Real.pi⁻¹ * ∫ p_xy, F_tr v p_xy ∂μ_xy := fun v ↦ by
    rw [helfferSjostrand_spectral_sum_eq
      (Matrix.isHermitian_anisotropicSampleCovariance A_mat (W v))
      hAB hη₀ hf hf_supp hχ hχ_one hχη₀ hq]
    congr 1
    have hF_ω : Integrable (F_tr v) μ_xy := by
      have hcont_p : ContinuousOn (F_tr v) (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B) := by
        have hinv : ContinuousOn (fun p_xy : ℝ × ℝ ↦
            (anisotropicResolvent A_mat (W v) ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I)).trace)
            (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B) := by
          have heq : EqOn (fun p_xy : ℝ × ℝ ↦
              (anisotropicResolvent A_mat (W v) ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I)).trace)
              (fun p_xy : ℝ × ℝ ↦ ∑ i : Fin p,
                (((Matrix.isHermitian_anisotropicSampleCovariance A_mat (W v)).eigenvalues i :
                  ℂ) - ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I))⁻¹)
              (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B) := fun p_xy hp ↦ by
            have hM := Matrix.isHermitian_anisotropicSampleCovariance A_mat (W v)
            have hz_im : ((p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I).im ≠ 0 := by simp [hp.1.1.ne']
            simpa [anisotropicResolvent_def] using trace_inv_ofRealMat_sub_smul_one hM hz_im
          have hz_c : ContinuousOn (fun p_xy : ℝ × ℝ ↦ (p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I)
              (Ioc (0 : ℝ) η₀ ×ˢ Ioc A B) :=
            (Complex.continuous_ofReal.comp continuous_snd).continuousOn.add
              ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_const)
          refine ContinuousOn.congr (continuousOn_finsetSum _ fun i _ ↦
            ContinuousOn.inv₀ (continuousOn_const.sub hz_c) fun p_xy hp h ↦ by
              have : p_xy.1 = 0 := by simpa using congrArg Complex.im h
              exact hp.1.1.ne' this) heq
        exact Complex.continuous_re.comp_continuousOn
          ((hdbar_cont.comp continuous_swap).continuousOn.mul hinv)
      have hmeas_ω : AEStronglyMeasurable (F_tr v) μ_xy :=
        hμ_eq ▸ hcont_p.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
      have hae_ω : ∀ᵐ p_xy ∂μ_xy, ‖F_tr v p_xy‖ ≤
          (p : ℝ) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2)) :=
        (hμ_eq ▸ ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p_xy hp ↦
          hF_bd v p_xy hp
      exact Integrable.of_bound hmeas_ω _ hae_ω
    rw [integral_prod (F_tr v) hF_ω, intervalIntegral.integral_of_le hη₀.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [intervalIntegral.integral_of_le hAB]; rfl
  let h_bg : ℂ → ℂ := fun z ↦ (n : ℂ) * m₀ z + g z - ((p : ℂ) - (n : ℂ)) / z
  let Φ : ℝ → ℝ → ℝ := fun y x ↦ ∫ v, F_tr v (y, x) ∂P
  let Ψ : ℝ → ℝ → ℝ := fun y x ↦
    (dbarAlmostAnalyticExt f χ q x y * h_bg ((x : ℂ) + (y : ℂ) * I)).re
  have hswap : ∫ v, (∑ i : Fin p,
      f ((Matrix.isHermitian_anisotropicSampleCovariance A_mat (W v)).eigenvalues i)) ∂P =
      Real.pi⁻¹ * ∫ y in (0 : ℝ)..η₀, ∫ x in A..B, Φ y x := by
    simp_rw [hsum_eq]
    rw [integral_const_mul, integral_integral_swap hF_int,
      integral_prod _ hF_int.integral_prod_right, intervalIntegral.integral_of_le hη₀.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [intervalIntegral.integral_of_le hAB]
  have hΨ_zero : ∫ y in (0 : ℝ)..η₀, ∫ x in A..B, Ψ y x = 0 := by
    have hU' : IsOpen (U ∩ {z : ℂ | z ≠ 0}) := hU.inter isOpen_ne
    have hbg_hol : DifferentiableOn ℂ h_bg (U ∩ {z : ℂ | z ≠ 0}) := by
      refine ((hm₀_hol.mono Set.inter_subset_left).const_mul (n : ℂ)).add
        (hg_hol.mono Set.inter_subset_left) |>.sub ?_
      exact differentiableOn_const _ |>.div differentiableOn_id fun z hz ↦ hz.2
    have hrect' : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀,
        (x : ℂ) + (y : ℂ) * I ∈ U ∩ {z : ℂ | z ≠ 0} := fun x hx y hy ↦
      ⟨hrect x hx y hy, fun h ↦ by
        have hx0 : x = 0 := by simpa using congrArg Complex.re h
        linarith [hx.1]⟩
    have hbg_real : ∀ x ∈ Icc A B, (h_bg (x : ℂ)).im = 0 := fun x hx ↦ by
      simp only [h_bg, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, hm₀_real x hx, hg_real x hx, mul_zero, zero_mul, add_zero]
      have hdiv : (((p : ℂ) - (n : ℂ)) / (x : ℂ)) = (((p : ℝ) - (n : ℝ)) / x : ℝ) := by
        push_cast; rfl
      rw [hdiv, Complex.ofReal_im, sub_zero]
    exact helfferSjostrand_holomorphic_vanish hAB hη₀ hf hχ hA_supp hB_supp
      (hχ_one 0 ⟨by linarith, by linarith⟩) hχη₀ hU' hbg_hol hrect' hbg_real q
  have hΦ_int : Integrable (fun p_xy : ℝ × ℝ ↦ Φ p_xy.1 p_xy.2) μ_xy := hF_int.integral_prod_right
  have hΦ_y_int : IntervalIntegrable (fun y ↦ ∫ x in A..B, Φ y x) volume 0 η₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₀.le]
    simp_rw [intervalIntegral.integral_of_le hAB]
    exact hΦ_int.integral_prod_left
  have hbg_bd : ∀ x ∈ Icc A B, ∀ y ∈ Icc (0 : ℝ) η₀,
      ‖h_bg ((x : ℂ) + (y : ℂ) * I)‖ ≤ ((p : ℝ) + (n : ℝ)) * A⁻¹ + ((n : ℝ) * M₀ + M_g) := by
    intro x hx y hy
    have hz_ge : A ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
      have h1 := Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
      rw [hre, abs_of_pos (lt_of_lt_of_le hA_pos hx.1)] at h1
      exact hx.1.trans h1
    have hdiv_le : ‖((p : ℂ) - (n : ℂ)) / ((x : ℂ) + (y : ℂ) * I)‖ ≤
        ((p : ℝ) + (n : ℝ)) * A⁻¹ := by
      rw [norm_div, div_eq_mul_inv]
      refine mul_le_mul ?_ (inv_anti₀ hA_pos hz_ge) (inv_nonneg.mpr (norm_nonneg _))
        (by positivity)
      exact (norm_sub_le _ _).trans (by simp)
    have h1 : ‖(n : ℂ) * m₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤ (n : ℝ) * M₀ := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hm₀_bd x hx y hy) (Nat.cast_nonneg n)
    have h2 : ‖g ((x : ℂ) + (y : ℂ) * I)‖ ≤ M_g := hg_bd x hx y hy
    have htri := (norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hdiv_le)
    linarith
  have hΨ_cont : ContinuousOn (fun p_xy : ℝ × ℝ ↦ Ψ p_xy.1 p_xy.2)
      (Icc (0 : ℝ) η₀ ×ˢ Icc A B) := by
    have hbg_cont : ContinuousOn h_bg (U ∩ {z : ℂ | z ≠ 0}) :=
      ((((hm₀_hol.mono Set.inter_subset_left).const_mul (n : ℂ)).add
        (hg_hol.mono Set.inter_subset_left)).sub
        (differentiableOn_const _ |>.div differentiableOn_id fun _ hz ↦ hz.2)).continuousOn
    have hz_c : ContinuousOn (fun p_xy : ℝ × ℝ ↦ (p_xy.2 : ℂ) + (p_xy.1 : ℂ) * I)
        (Icc (0 : ℝ) η₀ ×ˢ Icc A B) :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn.add
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_const)
    refine Complex.continuous_re.comp_continuousOn
      ((hdbar_cont.comp continuous_swap).continuousOn.mul
        (hbg_cont.comp hz_c fun p_xy hp ↦ ⟨hrect p_xy.2 hp.2 p_xy.1 hp.1, fun h ↦ by
          have hx0 : p_xy.2 = 0 := by simpa using congrArg Complex.re h
          linarith [hp.2.1]⟩))
  have hΨ_y_int : IntervalIntegrable (fun y ↦ ∫ x in A..B, Ψ y x) volume 0 η₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₀.le]
    have hΨ_int : Integrable (fun p_xy : ℝ × ℝ ↦ Ψ p_xy.1 p_xy.2) μ_xy := by
      have hmeas_Ψ : AEStronglyMeasurable (fun p_xy : ℝ × ℝ ↦ Ψ p_xy.1 p_xy.2) μ_xy :=
        hμ_eq ▸ (hΨ_cont.mono (Set.prod_mono Ioc_subset_Icc_self
          Ioc_subset_Icc_self)).aestronglyMeasurable
          (measurableSet_Ioc.prod measurableSet_Ioc)
      have hae_Ψ : ∀ᵐ p_xy ∂μ_xy, ‖Ψ p_xy.1 p_xy.2‖ ≤
          C₂ * (((p : ℝ) + (n : ℝ)) * A⁻¹ + ((n : ℝ) * M₀ + M_g)) :=
        (hμ_eq ▸ ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p_xy hp ↦ by
          refine (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans ?_)
          exact mul_le_mul (hdbar_all p_xy.2 (Ioc_subset_Icc_self hp.2) p_xy.1
            (Ioc_subset_Icc_self hp.1)) (hbg_bd p_xy.2 (Ioc_subset_Icc_self hp.2) p_xy.1
            (Ioc_subset_Icc_self hp.1)) (norm_nonneg _) hC₂
      exact Integrable.of_bound hmeas_Ψ _ hae_Ψ
    simp_rw [intervalIntegral.integral_of_le hAB]
    exact hΨ_int.integral_prod_left
  have hη_n_le : η_n ≤ η₀ := hη_n_lt.trans (half_le_self hη₀.le)
  have hΦ_lo_int : IntervalIntegrable (fun y ↦ ∫ x in A..B, Φ y x) volume 0 η_n :=
    hΦ_y_int.mono_set (uIcc_subset_uIcc_left (by simp [hη_n_pos.le, hη_n_le, hη₀.le]))
  have hΦ_hi_int : IntervalIntegrable (fun y ↦ ∫ x in A..B, Φ y x) volume η_n η₀ :=
    hΦ_y_int.mono_set (uIcc_subset_uIcc_right (by simp [hη_n_pos.le, hη_n_le, hη₀.le]))
  have hΨ_lo_int : IntervalIntegrable (fun y ↦ ∫ x in A..B, Ψ y x) volume 0 η_n :=
    hΨ_y_int.mono_set (uIcc_subset_uIcc_left (by simp [hη_n_pos.le, hη_n_le, hη₀.le]))
  have hΨ_hi_int : IntervalIntegrable (fun y ↦ ∫ x in A..B, Ψ y x) volume η_n η₀ :=
    hΨ_y_int.mono_set (uIcc_subset_uIcc_right (by simp [hη_n_pos.le, hη_n_le, hη₀.le]))
  have hsplit_int : ∫ y in (0 : ℝ)..η₀, ∫ x in A..B, Φ y x =
      (∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Φ y x) -
      (∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Ψ y x) +
      (∫ y in η_n..η₀, ((∫ x in A..B, Φ y x) - (∫ x in A..B, Ψ y x))) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hΦ_lo_int hΦ_hi_int).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals hΨ_lo_int hΨ_hi_int).symm
    rw [intervalIntegral.integral_sub hΦ_hi_int hΨ_hi_int]
    linarith [hΨ_zero]
  have hbd_Φ_lo : ∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Φ y x ≤
      (B - A) * (C₁ * ((p : ℝ) * η_n ^ q)) := by
    have hpt : ∀ y ∈ Ioc (0 : ℝ) η_n, ∫ x in A..B, Φ y x ≤
        (B - A) * (C₁ * (p : ℝ) * y ^ (q - 1)) := fun y hy ↦ by
      have hy0 : 0 < y := hy.1
      have hy2 : y ≤ η₀ / 2 := hy.2.trans hη_n_lt
      have hx_bd : ∀ x ∈ uIoc A B, ‖Φ y x‖ ≤ C₁ * (p : ℝ) * y ^ (q - 1) := fun x hx ↦ by
        have hx' : x ∈ Icc A B := Ioc_subset_Icc_self (by simpa [uIoc_of_le hAB] using hx)
        have hF_le : ∀ v, ‖F_tr v (y, x)‖ ≤ C₁ * (p : ℝ) * y ^ (q - 1) := fun v ↦ by
          have hz_im : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy0]
          have htr : ‖(anisotropicResolvent A_mat (W v) ((x : ℂ) + (y : ℂ) * I)).trace‖ ≤
              (p : ℝ) * y⁻¹ := by
            have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm
              (anisotropicResolvent A_mat (W v) ((x : ℂ) + (y : ℂ) * I))
            simp only [Fintype.card_fin] at h1
            have h2 := l2_opNorm_anisotropicResolvent_le A_mat (W v) hz_im
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h2
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg p))
          have hpow : y ^ q * y⁻¹ = y ^ (q - 1) := by
            cases q with
            | zero => omega
            | succ m => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hy0.ne']
          calc ‖F_tr v (y, x)‖
              ≤ ‖dbarAlmostAnalyticExt f χ q x y‖ * ((p : ℝ) * y⁻¹) :=
                (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
                  (mul_le_mul_of_nonneg_left htr (norm_nonneg _)))
            _ ≤ C₁ * y ^ q * ((p : ℝ) * y⁻¹) :=
                mul_le_mul_of_nonneg_right (hdbar_small x hx' y ⟨hy0.le, hy2⟩) (by positivity)
            _ = C₁ * (p : ℝ) * (y ^ q * y⁻¹) := by ring
            _ = C₁ * (p : ℝ) * y ^ (q - 1) := by rw [hpow]
        exact (norm_integral_le_of_norm_le_const (ae_of_all P hF_le)).trans
          (by rw [probReal_univ, mul_one])
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hx_bd
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hAB)] at h1
      exact (le_abs_self _).trans (by simpa [mul_comm] using h1)
    have hrhs_int : IntervalIntegrable (fun y : ℝ ↦ (B - A) * (C₁ * (p : ℝ) * y ^ (q - 1)))
        volume 0 η_n := ((continuous_pow (q - 1)).const_mul _ |>.const_mul _).intervalIntegrable _ _
    have hle : ∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Φ y x ≤
        ∫ y in (0 : ℝ)..η_n, (B - A) * (C₁ * (p : ℝ) * y ^ (q - 1)) := by
      rw [intervalIntegral.integral_of_le hη_n_pos.le, intervalIntegral.integral_of_le hη_n_pos.le]
      exact setIntegral_mono_on
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_n_pos.le |>.1 hΦ_lo_int)
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_n_pos.le |>.1 hrhs_int)
        measurableSet_Ioc hpt
    have heval : ∫ y in (0 : ℝ)..η_n, (B - A) * (C₁ * (p : ℝ) * y ^ (q - 1)) =
        (B - A) * (C₁ * ((p : ℝ) * (η_n ^ q / (q : ℝ)))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (by omega), sub_zero]
      have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
      have hq1_r : (q - 1 : ℕ) + (1 : ℝ) = (q : ℝ) := by exact_mod_cast hq1
      rw [hq1, hq1_r]; ring
    refine hle.trans (heval.le.trans ?_)
    have hdiv_le : η_n ^ q / (q : ℝ) ≤ η_n ^ q :=
      div_le_self (pow_nonneg hη_n_pos.le q) (by exact_mod_cast hq)
    have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
    gcongr
  have hbd_Ψ_lo : -(∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Ψ y x) ≤
      (B - A) * (C₁ * (((p : ℝ) + (n : ℝ)) * A⁻¹ * η_n ^ (q + 1) +
        ((n : ℝ) * M₀ + M_g) * η_n ^ (q + 1))) := by
    set M_bg : ℝ := ((p : ℝ) + (n : ℝ)) * A⁻¹ + ((n : ℝ) * M₀ + M_g)
    have hM_bg : 0 ≤ M_bg := by positivity
    have hpt : ∀ y ∈ Ioc (0 : ℝ) η_n,
        -(∫ x in A..B, Ψ y x) ≤ (B - A) * (C₁ * M_bg * y ^ q) := by
      intro y hy
      have hy0 : 0 < y := hy.1
      have hx_bd : ∀ x ∈ uIoc A B, ‖Ψ y x‖ ≤ C₁ * M_bg * y ^ q := fun x hx ↦ by
        have hx' : x ∈ Icc A B := Ioc_subset_Icc_self (by simpa [uIoc_of_le hAB] using hx)
        have h1 := hdbar_small x hx' y ⟨hy0.le, hy.2.trans hη_n_lt⟩
        have h2 := hbg_bd x hx' y ⟨hy0.le, hy.2.trans hη_n_le⟩
        calc ‖Ψ y x‖ ≤ ‖dbarAlmostAnalyticExt f χ q x y‖ * ‖h_bg ((x : ℂ) + (y : ℂ) * I)‖ :=
              (Complex.abs_re_le_norm _).trans (norm_mul _ _).le
          _ ≤ (C₁ * y ^ q) * M_bg := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C₁ * M_bg * y ^ q := by ring
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hx_bd
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hAB)] at h1
      exact (neg_le_abs _).trans (by simpa [mul_comm] using h1)
    have hrhs_int : IntervalIntegrable (fun y : ℝ ↦ (B - A) * (C₁ * M_bg * y ^ q)) volume 0 η_n :=
      ((continuous_pow q).const_mul _ |>.const_mul _).intervalIntegrable _ _
    have hle : -(∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Ψ y x) ≤
        ∫ y in (0 : ℝ)..η_n, (B - A) * (C₁ * M_bg * y ^ q) := by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hη_n_pos.le,
        intervalIntegral.integral_of_le hη_n_pos.le]
      exact setIntegral_mono_on
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_n_pos.le |>.1 hΨ_lo_int.neg)
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_n_pos.le |>.1 hrhs_int)
        measurableSet_Ioc hpt
    have heval : ∫ y in (0 : ℝ)..η_n, (B - A) * (C₁ * M_bg * y ^ q) =
        (B - A) * (C₁ * (M_bg * (η_n ^ (q + 1) / ((q + 1 : ℕ) : ℝ)))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (Nat.succ_ne_zero q), sub_zero]
      push_cast; ring
    refine hle.trans (heval.le.trans ?_)
    have hdiv_le : η_n ^ (q + 1) / ((q + 1 : ℕ) : ℝ) ≤ η_n ^ (q + 1) :=
      div_le_self (pow_nonneg hη_n_pos.le _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le q))
    have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
    calc (B - A) * (C₁ * (M_bg * (η_n ^ (q + 1) / ((q + 1 : ℕ) : ℝ))))
        ≤ (B - A) * (C₁ * (M_bg * η_n ^ (q + 1))) := by gcongr
      _ = (B - A) * (C₁ * (((p : ℝ) + (n : ℝ)) * A⁻¹ * η_n ^ (q + 1) +
            ((n : ℝ) * M₀ + M_g) * η_n ^ (q + 1))) := by dsimp only [M_bg]; ring
  have hbd_hi : ∫ y in η_n..η₀, ((∫ x in A..B, Φ y x) - (∫ x in A..B, Ψ y x)) ≤
      (B - A) * (C₂ * η₀ * E_hi) := by
    have hpt_y : ∀ y ∈ uIoc η_n η₀,
        ‖(∫ x in A..B, Φ y x) - (∫ x in A..B, Ψ y x)‖ ≤ (B - A) * (C₂ * E_hi) := fun y hy ↦ by
      have hy' : y ∈ Icc η_n η₀ := Ioc_subset_Icc_self (by simpa [uIoc_of_le hη_n_le] using hy)
      have hy_pos : 0 < y := lt_of_lt_of_le hη_n_pos hy'.1
      have hΦx_int : IntervalIntegrable (Φ y) volume A B := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
        have hF_y : Integrable (fun q_x : Ω × ℝ ↦ F_tr q_x.1 (y, q_x.2))
            (P.prod (volume.restrict (Ioc A B))) := by
          have hmeas_y : AEStronglyMeasurable (fun q_x : Ω × ℝ ↦ F_tr q_x.1 (y, q_x.2))
              (P.prod (volume.restrict (Ioc A B))) := by
            have hmat_y : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
                (dbarAlmostAnalyticExt f χ q q_m.2 y *
                  (anisotropicResolvent A_mat q_m.1
                    ((q_m.2 : ℂ) + (y : ℂ) * I)).trace).re) := by
              have hsub_y : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
                  ofRealMat (Matrix.anisotropicSampleCovariance A_mat q_m.1) -
                    ((q_m.2 : ℂ) + (y : ℂ) * I) • (1 : Matrix (Fin p) (Fin p) ℂ)) := by
                have hcov : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
                    ofRealMat (Matrix.anisotropicSampleCovariance A_mat q_m.1)) :=
                  (measurable_ofRealMat.comp
                    (Matrix.measurable_anisotropicSampleCovariance A_mat)).comp measurable_fst
                have hz_m : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
                    (q_m.2 : ℂ) + (y : ℂ) * I) :=
                  (Complex.continuous_ofReal.measurable.comp measurable_snd).add measurable_const
                refine Measurable.of_eval_matrix _ fun i j ↦ ?_
                simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
                exact (Matrix.measurable_apply.comp hcov).sub (hz_m.mul measurable_const)
              have htr_y : Measurable (fun q_m : Matrix (Fin p) (Fin n) ℝ × ℝ ↦
                  (anisotropicResolvent A_mat q_m.1 ((q_m.2 : ℂ) + (y : ℂ) * I)).trace) :=
                Finset.measurable_sum _ fun i _ ↦
                  Matrix.measurable_apply.comp (TauCeti.measurable_matrix_inv.comp hsub_y)
              exact Complex.continuous_re.measurable.comp <|
                ((hdbar_cont.comp (continuous_id.prodMk continuous_const)).measurable.comp
                  measurable_snd).mul htr_y
            exact (hmat_y.comp_aemeasurable
              ((hW_meas.comp_fst).prodMk measurable_snd.aemeasurable)).aestronglyMeasurable
          refine Integrable.of_bound hmeas_y
            ((p : ℝ) * max (C₁ * (η₀ / 2) ^ (q - 1)) (C₂ / (η₀ / 2))) ?_
          exact (Measure.quasiMeasurePreserving_snd.ae
            (ae_restrict_mem measurableSet_Ioc)).mono fun q_x hx ↦
              hF_bd q_x.1 (y, q_x.2) ⟨⟨hy_pos, hy'.2⟩, hx⟩
        exact hF_y.integral_prod_right
      have hΨx_int : IntervalIntegrable (Ψ y) volume A B :=
        (hΨ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
          ⟨⟨hy_pos.le, hy'.2⟩, by simpa [uIcc_of_le hAB] using hx⟩).intervalIntegrable
      rw [← intervalIntegral.integral_sub hΦx_int hΨx_int]
      have hdiff_bd : ∀ x ∈ uIoc A B, ‖Φ y x - Ψ y x‖ ≤ C₂ * E_hi := fun x hx ↦ by
        have hx' : x ∈ Icc A B := Ioc_subset_Icc_self (by simpa [uIoc_of_le hAB] using hx)
        set z : ℂ := (x : ℂ) + (y : ℂ) * I
        have hz_im : 0 < z.im := by simp [z, hy_pos]
        have hz_ne : z ≠ 0 := fun h ↦ by
          have : y = 0 := by simpa [z] using congrArg Complex.im h
          exact hy_pos.ne' this
        have hint_tr : Integrable (fun v ↦ (anisotropicResolvent A_mat (W v) z).trace) P := by
          simpa using integrable_trace_mul_anisotropicResolvent A_mat hW_meas 1 hz_im
        have hΦ_eq : Φ y x = (dbarAlmostAnalyticExt f χ q x y *
            ∫ v, (anisotropicResolvent A_mat (W v) z).trace ∂P).re := by
          dsimp only [Φ, F_tr]
          have h1 := Complex.reCLM.integral_comp_comm
            (hint_tr.const_mul (dbarAlmostAnalyticExt f χ q x y))
          simpa only [Complex.reCLM_apply, integral_const_mul, z] using h1
        have htr_id : ∫ v, (anisotropicResolvent A_mat (W v) z).trace ∂P =
            (n : ℂ) * (∫ v, companionStieltjes A_mat (W v) z ∂P) - ((p : ℂ) - (n : ℂ)) / z := by
          have hpt_tr : ∀ v, (anisotropicResolvent A_mat (W v) z).trace =
              (n : ℂ) * companionStieltjes A_mat (W v) z - ((p : ℂ) - (n : ℂ)) / z := fun v ↦ by
            rw [companionStieltjes_def]; field_simp [hn_ne, hz_ne]; ring
          have hint_cs : Integrable (fun v ↦ companionStieltjes A_mat (W v) z) P := by
            have hrew : (fun v ↦ companionStieltjes A_mat (W v) z) = fun v ↦
                ((n : ℂ)⁻¹) * (anisotropicResolvent A_mat (W v) z).trace +
                  (((p : ℂ) / (n : ℂ)) - 1) / z := funext fun v ↦ companionStieltjes_def _ _ _
            rw [hrew]; exact (hint_tr.const_mul _).add (integrable_const _)
          simp_rw [hpt_tr]
          rw [integral_sub (hint_cs.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
        have hsub_eq : Φ y x - Ψ y x = (dbarAlmostAnalyticExt f χ q x y *
            ((n : ℂ) * ((∫ v, companionStieltjes A_mat (W v) z ∂P) - m₀ z) - g z)).re := by
          rw [hΦ_eq, htr_id]
          dsimp only [Ψ, h_bg]
          rw [← Complex.sub_re, ← mul_sub]
          congr 2; ring
        rw [hsub_eq]
        exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans
          (mul_le_mul (hdbar_all x hx' y ⟨hy_pos.le, hy'.2⟩) (hE_bd x hx' y hy') (norm_nonneg _)
            hC₂))
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hdiff_bd
      simpa [abs_of_nonneg (sub_nonneg.mpr hAB), mul_comm] using h1
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt_y
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hη_n_le)] at h1
    have hle_diff : η₀ - η_n ≤ η₀ := by linarith
    calc ∫ y in η_n..η₀, ((∫ x in A..B, Φ y x) - (∫ x in A..B, Ψ y x))
        ≤ |∫ y in η_n..η₀, ((∫ x in A..B, Φ y x) - (∫ x in A..B, Ψ y x))| := le_abs_self _
      _ ≤ (B - A) * (C₂ * E_hi) * (η₀ - η_n) := h1
      _ ≤ (B - A) * (C₂ * E_hi) * η₀ := by
            have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
            gcongr
      _ = (B - A) * (C₂ * η₀ * E_hi) := by ring
  rw [hswap, hsplit_int]
  have hpi : (0 : ℝ) ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hcomb : (∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Φ y x) -
      (∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Ψ y x) +
      (∫ y in η_n..η₀, ((∫ x in A..B, Φ y x) - (∫ x in A..B, Ψ y x))) ≤
      (B - A) * (C₁ * ((p : ℝ) * η_n ^ q +
        ((p : ℝ) + (n : ℝ)) * A⁻¹ * η_n ^ (q + 1) +
        ((n : ℝ) * M₀ + M_g) * η_n ^ (q + 1)) + C₂ * η₀ * E_hi) := by
    linarith [hbd_Φ_lo, hbd_Ψ_lo, hbd_hi]
  calc Real.pi⁻¹ * ((∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Φ y x) -
          (∫ y in (0 : ℝ)..η_n, ∫ x in A..B, Ψ y x) +
          (∫ y in η_n..η₀, ((∫ x in A..B, Φ y x) - (∫ x in A..B, Ψ y x))))
      ≤ Real.pi⁻¹ * ((B - A) * (C₁ * ((p : ℝ) * η_n ^ q +
          ((p : ℝ) + (n : ℝ)) * A⁻¹ * η_n ^ (q + 1) +
          ((n : ℝ) * M₀ + M_g) * η_n ^ (q + 1)) + C₂ * η₀ * E_hi)) :=
        mul_le_mul_of_nonneg_left hcomb hpi
    _ = Real.pi⁻¹ * (B - A) * (C₁ * ((p : ℝ) * η_n ^ q +
          ((p : ℝ) + (n : ℝ)) * A⁻¹ * η_n ^ (q + 1) +
          ((n : ℝ) * M₀ + M_g) * η_n ^ (q + 1)) + C₂ * η₀ * E_hi) := by ring

end SpectralTestStatistic

end ProbabilityTheory
