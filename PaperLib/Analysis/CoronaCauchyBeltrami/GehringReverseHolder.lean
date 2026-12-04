module

public import PaperLib.Analysis.CoronaCauchyBeltrami.QuasiconformalDoubling
public import PaperLib.Analysis.Complex.GehringReverseHolder

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Gehring

/-!
# Gehring's Reverse Hölder Inequality and Higher Integrability for Quasiconformal Homeomorphisms

This module proves `Complex.gehring_quasiconformal_higherIntegrability_proved`, establishing
Gehring's 1973 higher-integrability theorem for analytic $K$-quasiconformal homeomorphisms
`f : ℂ → ℂ` on open planar domains `Ω ⊆ ℂ`:

1. **Weak `(2, 1)` reverse Hölder inequality on balls**: combining the concentric-square
   isoperimetric area bound (`IsQuasiconformalHomeomorphOn.isoperimetric_axisSquare_lintegral`),
   the Jacobian area bound, and the dilatation bound `‖Df‖ ≤ √K · √J_f` yields
   `⨍⁻_{B(y, ρ)} g² ≤ (1024 K) · (⨍⁻_{B(y, 2ρ)} g)²` for `g = √(max J_f 0)` on every ball with
   `B(y, 2ρ) ⊆ Ω`.
2. **Gehring self-improvement and 9-ball square covering**: invoking
   `TauCeti.exists_setLAverage_rpow_add_le` at `q = 2` yields an exponent `p > 1` and a constant
   `A > 0` depending only on `K` such that `|J_f|^p` is integrable on `Q(z₀, ℓ)` and
   `(ℓ⁻² ∫_{Q(z₀, ℓ)} |J_f|^p)^{1/p} ≤ A · ℓ⁻² ∫_{Q(z₀, (5/3)ℓ)} J_f`.
3. **Assembly with concentric doubling**: combining (2) with
   `IsQuasiconformalHomeomorphOn.integral_complexJacobian_five_thirds_le` yields
   `SatisfiesGehringReverseHolder p C_G f Ω` with `p > 1` and `C_G > 0` depending only on `K`.
-/

public section

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Real Topology

namespace Complex

open PaperLib.Complex

/-! ### 1. Weak Reverse Hölder `(2, 1)` Inequality on Balls and 9-Ball Covering -/

section WeakReverseHolder

private noncomputable def qcRootJac (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (max (complexJacobian f z) 0))

private lemma measurable_qcRootJac (f : ℂ → ℂ) : Measurable (qcRootJac f) :=
  ((measurable_complexJacobian f).max measurable_const).sqrt.ennreal_ofReal

private lemma qcRootJac_rpow_two (f : ℂ → ℂ) (z : ℂ) :
    qcRootJac f z ^ (2 : ℝ) = ENNReal.ofReal (complexJacobian f z) := by
  simp only [qcRootJac]
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
    Real.rpow_two, Real.sq_sqrt (le_max_right _ _)]
  rcases le_total (complexJacobian f z) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

private lemma qcRootJac_rpow_two_mul {f : ℂ → ℂ} {p : ℝ} (hp : 0 ≤ p) (z : ℂ) :
    qcRootJac f z ^ (2 * p) = ENNReal.ofReal (max (complexJacobian f z) 0 ^ p) := by
  rw [ENNReal.rpow_mul, qcRootJac_rpow_two]
  rcases le_total (complexJacobian f z) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h]
    rcases eq_or_lt_of_le hp with rfl | hpos
    · simp
    · simp [Real.zero_rpow hpos.ne', ENNReal.zero_rpow_of_pos hpos]
  · rw [max_eq_left h, ENNReal.ofReal_rpow_of_nonneg h hp]

private lemma volume_ball_eq_ofReal (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma ball_subset_axisSquare_two_mul (y : ℂ) (ρ : ℝ) :
    ball y ρ ⊆ axisSquare y (2 * ρ) := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  rw [mem_axisSquare_iff]
  have hre : |(z - y).re| ≤ ‖z - y‖ := Complex.abs_re_le_norm (z - y)
  have him : |(z - y).im| ≤ ‖z - y‖ := Complex.abs_im_le_norm (z - y)
  exact ⟨by linarith, by linarith⟩

private lemma axisSquare_five_halves_subset_ball_two_mul (y : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    axisSquare y ((5 / 2) * ρ) ⊆ ball y (2 * ρ) := by
  intro z hz
  rw [mem_axisSquare_iff] at hz
  rw [mem_ball, dist_eq_norm]
  have hsq : ‖z - y‖ ^ 2 < (2 * ρ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : (z - y).re * (z - y).re ≤ (5 / 4 * ρ) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hz.1]) 2
    have h2 : (z - y).im * (z - y).im ≤ (5 / 4 * ρ) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hz.2]) 2
    nlinarith [sq_pos_of_pos hρ]
  nlinarith [norm_nonneg (z - y)]

private lemma setLIntegral_biUnion_finset_le {ι : Type*} (F : Finset ι)
    (s : ι → Set ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in ⋃ i ∈ F, s i, g z ≤ ∑ i ∈ F, ∫⁻ z in s i, g z := by
  classical
  refine Finset.induction_on F (by simp) fun a s' ha ih ↦ ?_
  rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
  exact (lintegral_mono' (Measure.restrict_union_le _ _) le_rfl).trans
    (by rw [lintegral_add_measure]; gcongr)

/-- Weak `(2, 1)` reverse Hölder inequality on Euclidean balls for `g = √(max J_f 0)`. -/
private lemma laverage_qcRootJac_sq_le {K : ℝ} (hK : 1 ≤ K) {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') {y : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ball y (2 * ρ) ⊆ Ω) :
    ⨍⁻ z in ball y ρ, qcRootJac f z ^ (2 : ℝ) ∂volume ≤
      ((1024 * K).toNNReal : ℝ≥0∞) *
        (⨍⁻ z in ball y (2 * ρ), qcRootJac f z ∂volume) ^ (2 : ℝ) := by
  let Q₁ := axisSquare y (2 * ρ)
  let Q₂ := axisSquare y ((5 / 2) * ρ)
  have hBQ₁ : ball y ρ ⊆ Q₁ := ball_subset_axisSquare_two_mul y ρ
  have hQ₂B : Q₂ ⊆ ball y (2 * ρ) := axisSquare_five_halves_subset_ball_two_mul y hρ
  have hQ₂Ω : Q₂ ⊆ Ω := hQ₂B.trans hB
  have hB₁Ω : ball y ρ ⊆ Ω := (ball_subset_ball (by linarith)).trans hB
  have harea : ∫⁻ z in ball y ρ, qcRootJac f z ^ (2 : ℝ) ≤ volume (f '' Q₁) := by
    simp_rw [qcRootJac_rpow_two]
    exact (hf.lintegral_complexJacobian_le_volume_image measurableSet_ball hB₁Ω).trans
      (measure_mono (image_mono hBQ₁))
  have hiso := hf.isoperimetric_axisSquare_lintegral (by positivity : 0 < 2 * ρ)
    (by linarith : 2 * ρ < (5 / 2) * ρ) hQ₂Ω
  have hgrad : ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ ≤
      ENNReal.ofReal (Real.sqrt K) * ∫⁻ z in ball y (2 * ρ), qcRootJac f z := by
    have hae : ∀ᵐ z : ℂ ∂volume.restrict Q₂,
        ‖fderiv ℝ f z‖ₑ ≤ ENNReal.ofReal (Real.sqrt K) * qcRootJac f z := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ₂Ω
        hf.ae_norm_fderiv_le_sqrt_mul_sqrt_complexJacobian] with z hz
      have h1 : ‖fderiv ℝ f z‖ ≤ Real.sqrt K * Real.sqrt (max (complexJacobian f z) 0) :=
        hz.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _))
          (Real.sqrt_nonneg K))
      rw [← ofReal_norm, qcRootJac, ← ENNReal.ofReal_mul (Real.sqrt_nonneg K)]
      exact ENNReal.ofReal_le_ofReal h1
    exact (lintegral_mono_ae hae).trans
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le.trans
        (mul_le_mul_right (lintegral_mono_set hQ₂B) _))
  have hiso' : ENNReal.ofReal (ρ / 2) *
      (ENNReal.ofReal (4 * Real.pi) * volume (f '' Q₁)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (8 * Real.sqrt K) * ∫⁻ z in ball y (2 * ρ), qcRootJac f z := by
    have hsub : (5 / 2 : ℝ) * ρ - 2 * ρ = ρ / 2 := by ring
    rw [hsub] at hiso
    refine hiso.trans ?_
    calc
      8 * ∫⁻ z in Q₂, ‖fderiv ℝ f z‖ₑ
        ≤ 8 * (ENNReal.ofReal (Real.sqrt K) * ∫⁻ z in ball y (2 * ρ), qcRootJac f z) :=
          mul_le_mul_right hgrad 8
      _ = ENNReal.ofReal (8 * Real.sqrt K) * ∫⁻ z in ball y (2 * ρ), qcRootJac f z := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
          simp
  have hsq := ENNReal.rpow_le_rpow hiso' (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.rpow_two, Real.rpow_two, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _)] at hsq
  have hlhs_coef : (ρ / 2) ^ 2 * (4 * Real.pi) = Real.pi * ρ ^ 2 := by ring
  have hrhs_coef : (8 * Real.sqrt K) ^ 2 = 64 * K := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [hlhs_coef, hrhs_coef, ← volume_ball_eq_ofReal y hρ.le] at hsq
  have hmain : volume (ball y ρ) * ∫⁻ z in ball y ρ, qcRootJac f z ^ (2 : ℝ) ≤
      ENNReal.ofReal (64 * K) * (∫⁻ z in ball y (2 * ρ), qcRootJac f z) ^ (2 : ℝ) :=
    (mul_le_mul_right harea _).trans hsq
  have hvol1_pos : volume (ball y ρ) ≠ 0 := by
    rw [volume_ball_eq_ofReal y hρ.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvol1_fin : volume (ball y ρ) ≠ ∞ := by
    rw [volume_ball_eq_ofReal y hρ.le]; exact ENNReal.ofReal_ne_top
  have hvol2 : volume (ball y (2 * ρ)) = 4 * volume (ball y ρ) := by
    rw [volume_ball_eq_ofReal y (by linarith), volume_ball_eq_ofReal y hρ.le,
      show Real.pi * (2 * ρ) ^ 2 = 4 * (Real.pi * ρ ^ 2) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    simp
  have hvol2_pos : volume (ball y (2 * ρ)) ≠ 0 := by
    rw [hvol2]; exact mul_ne_zero (by norm_num) hvol1_pos
  have hvol2_fin : volume (ball y (2 * ρ)) ≠ ∞ := by
    rw [hvol2]; exact ENNReal.mul_ne_top (by norm_num) hvol1_fin
  have hlhs_avg : ∫⁻ z in ball y ρ, qcRootJac f z ^ (2 : ℝ) =
      volume (ball y ρ) * ⨍⁻ z in ball y ρ, qcRootJac f z ^ (2 : ℝ) ∂volume := by
    rw [setLAverage_eq, div_eq_mul_inv, mul_comm _ (volume (ball y ρ))⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel hvol1_pos hvol1_fin, one_mul]
  have hrhs_avg : ∫⁻ z in ball y (2 * ρ), qcRootJac f z =
      4 * volume (ball y ρ) * ⨍⁻ z in ball y (2 * ρ), qcRootJac f z ∂volume := by
    rw [setLAverage_eq, ← hvol2, div_eq_mul_inv, mul_comm _ (volume (ball y (2 * ρ)))⁻¹,
      ← mul_assoc, ENNReal.mul_inv_cancel hvol2_pos hvol2_fin, one_mul]
  rw [hlhs_avg, hrhs_avg] at hmain
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hmain
  have h4sq : (4 : ℝ≥0∞) ^ (2 : ℝ) = 16 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
  have hvsq : volume (ball y ρ) * volume (ball y ρ) = volume (ball y ρ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  rw [← mul_assoc, hvsq, h4sq] at hmain
  have hcoef : ENNReal.ofReal (64 * K) * 16 = ((1024 * K).toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hmain' : volume (ball y ρ) ^ (2 : ℝ) *
      ⨍⁻ z in ball y ρ, qcRootJac f z ^ (2 : ℝ) ∂volume ≤
      volume (ball y ρ) ^ (2 : ℝ) *
        (((1024 * K).toNNReal : ℝ≥0∞) *
          (⨍⁻ z in ball y (2 * ρ), qcRootJac f z ∂volume) ^ (2 : ℝ)) := by
    refine hmain.trans_eq ?_
    rw [← hcoef]
    ring
  have hvsq_pos : volume (ball y ρ) ^ (2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hvol1_pos) hvol1_fin).ne'
  have hvsq_fin : volume (ball y ρ) ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol1_fin
  exact (ENNReal.mul_le_mul_iff_right hvsq_pos hvsq_fin).mp hmain'

private lemma axisSquare_subset_nine_balls (z₀ : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    axisSquare z₀ ℓ ⊆
      ⋃ q ∈ (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)),
        ball (z₀ + (((q.1 : ℝ) / 3 * ℓ : ℝ) : ℂ) + (((q.2 : ℝ) / 3 * ℓ : ℝ) : ℂ) * I)
          (ℓ / 4) := by
  intro z hz
  rw [mem_axisSquare_iff, abs_le, abs_le] at hz
  have hcoord : ∀ t : ℝ, -(ℓ / 2) ≤ t → t ≤ ℓ / 2 →
      ∃ k ∈ ({-1, 0, 1} : Finset ℤ), |t - (k : ℝ) / 3 * ℓ| ≤ ℓ / 6 := by
    intro t ht1 ht2
    by_cases h1 : t ≤ -(ℓ / 6)
    · refine ⟨-1, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · by_cases h2 : t ≤ ℓ / 6
      · refine ⟨0, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · refine ⟨1, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  obtain ⟨i, hi, hre⟩ := hcoord (z - z₀).re hz.1.1 hz.1.2
  obtain ⟨j, hj, him⟩ := hcoord (z - z₀).im hz.2.1 hz.2.2
  refine mem_iUnion₂.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
  rw [mem_ball, dist_eq_norm]
  let c : ℂ := z₀ + (((i : ℝ) / 3 * ℓ : ℝ) : ℂ) + (((j : ℝ) / 3 * ℓ : ℝ) : ℂ) * I
  have hd_re : |(z - c).re| ≤ ℓ / 6 := by
    have : (z - c).re = (z - z₀).re - (i : ℝ) / 3 * ℓ := by
      simp only [c, sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero]
      ring
    rwa [this]
  have hd_im : |(z - c).im| ≤ ℓ / 6 := by
    have : (z - c).im = (z - z₀).im - (j : ℝ) / 3 * ℓ := by
      simp only [c, sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        mul_one, add_zero]
      ring
    rwa [this]
  have hsq : ‖z - c‖ ^ 2 < (ℓ / 4) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : (z - c).re * (z - c).re ≤ (ℓ / 6) ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_re 2
    have h2 : (z - c).im * (z - c).im ≤ (ℓ / 6) ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_im 2
    nlinarith [sq_pos_of_pos hℓ]
  nlinarith [norm_nonneg (z - c)]

private lemma nine_ball_double_subset_five_thirds (z₀ : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {q : ℤ × ℤ} (hq : q ∈ ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)) :
    ball (z₀ + (((q.1 : ℝ) / 3 * ℓ : ℝ) : ℂ) + (((q.2 : ℝ) / 3 * ℓ : ℝ) : ℂ) * I) (ℓ / 2) ⊆
      axisSquare z₀ ((5 / 3) * ℓ) := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  rw [mem_axisSquare_iff]
  rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
  have habs1 : |(q.1 : ℝ)| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
    rcases hq1 with h | h | h <;> rw [h] <;> norm_num
  have habs2 : |(q.2 : ℝ)| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq2
    rcases hq2 with h | h | h <;> rw [h] <;> norm_num
  let c : ℂ := z₀ + (((q.1 : ℝ) / 3 * ℓ : ℝ) : ℂ) + (((q.2 : ℝ) / 3 * ℓ : ℝ) : ℂ) * I
  have h1 : |(w - c).re| < ℓ / 2 := (Complex.abs_re_le_norm (w - c)).trans_lt hw
  have h2 : |(w - c).im| < ℓ / 2 := (Complex.abs_im_le_norm (w - c)).trans_lt hw
  have hre_eq : (w - z₀).re = (w - c).re + (q.1 : ℝ) / 3 * ℓ := by
    simp only [c, sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero]
    ring
  have him_eq : (w - z₀).im = (w - c).im + (q.2 : ℝ) / 3 * ℓ := by
    simp only [c, sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, add_zero]
    ring
  have hre_q : |(q.1 : ℝ) / 3 * ℓ| ≤ ℓ / 3 := by
    rw [abs_mul, abs_div, abs_of_pos hℓ, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have him_q : |(q.2 : ℝ) / 3 * ℓ| ≤ ℓ / 3 := by
    rw [abs_mul, abs_div, abs_of_pos hℓ, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hre_eq]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [him_eq]
    exact (abs_add_le _ _).trans (by linarith)

/-- Higher integrability with concentric `(5 / 3)` enlargement via Gehring's lemma on balls and
the 9-ball square covering. -/
theorem exists_gehring_five_thirds_reverseHolder {K : ℝ} (hK : 1 ≤ K) :
    ∃ p A : ℝ, 1 < p ∧ 0 < A ∧
      ∀ (Ω Ω' : Set ℂ), IsOpen Ω → ∀ f : ℂ → ℂ,
        IsQuasiconformalHomeomorphOn K f Ω Ω' →
        ∀ (z₀ : ℂ) (ℓ : ℝ), 0 < ℓ → axisSquare z₀ (2 * ℓ) ⊆ Ω →
          IntegrableOn (fun z : ℂ ↦ |complexJacobian f z| ^ p) (axisSquare z₀ ℓ) volume ∧
            ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, |complexJacobian f z| ^ p) ^ (1 / p) ≤
              A * ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ((5 / 3) * ℓ), complexJacobian f z) := by
  obtain ⟨δ₀, hδ₀, hG⟩ :=
    TauCeti.exists_setLAverage_rpow_add_le (E := ℂ) (μ := volume) one_lt_two (1024 * K).toNNReal
  obtain ⟨C₁, hC₁⟩ := hG δ₀ hδ₀ le_rfl
  let p : ℝ := 1 + δ₀ / 2
  have hp : 1 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  let M₀ : ℝ := 9 * (Real.pi / 16) * (C₁ : ℝ) * (4 / Real.pi) ^ p
  let A : ℝ := M₀ ^ (1 / p) + 1
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hA_pos : 0 < A := by positivity
  refine ⟨p, A, hp, hA_pos, fun Ω Ω' _ f hf z₀ ℓ hℓ hQ ↦ ?_⟩
  let F₉ : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)
  let c : ℤ × ℤ → ℂ :=
    fun q ↦ z₀ + (((q.1 : ℝ) / 3 * ℓ : ℝ) : ℂ) + (((q.2 : ℝ) / 3 * ℓ : ℝ) : ℂ) * I
  let Q₁ := axisSquare z₀ ℓ
  let Q₂ := axisSquare z₀ ((5 / 3) * ℓ)
  have hQ₂_sub : Q₂ ⊆ axisSquare z₀ (2 * ℓ) := axisSquare_mono (by linarith)
  have hQ₁_sub : Q₁ ⊆ Q₂ := axisSquare_mono (by linarith)
  have hQ₂Ω : Q₂ ⊆ Ω := hQ₂_sub.trans hQ
  have hQ₁Ω : Q₁ ⊆ Ω := hQ₁_sub.trans hQ₂Ω
  have hball_gehring : ∀ q ∈ F₉,
      ∫⁻ z in ball (c q) (ℓ / 4), qcRootJac f z ^ (2 * p) ≤
        ENNReal.ofReal ((Real.pi / 16) * (C₁ : ℝ) * (4 / Real.pi) ^ p) *
          ENNReal.ofReal (ℓ ^ 2) *
          ((ENNReal.ofReal (ℓ ^ 2))⁻¹ * ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ)) ^ p := by
    intro q hq
    have hBsub : ball (c q) (ℓ / 2) ⊆ Q₂ := nine_ball_double_subset_five_thirds z₀ hℓ hq
    have hBΩ : ball (c q) (ℓ / 2) ⊆ Ω := hBsub.trans hQ₂Ω
    have hstep := hC₁ (g := qcRootJac f) (h := fun _ ↦ 0) (x₀ := c q) (R := ℓ / 2)
      (measurable_qcRootJac f).aemeasurable aemeasurable_const
      fun y ρ hρ hyB ↦ by
        simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), laverage_zero, add_zero]
        exact laverage_qcRootJac_sq_le hK hf hρ (hyB.trans hBΩ)
    have hhalf : (ℓ / 2) / 2 = ℓ / 4 := by ring
    have hexp1 : (2 : ℝ) + δ₀ = 2 * p := by simp only [p]; ring
    have hexp2 : ((2 : ℝ) + δ₀) / 2 = p := by simp only [p]; ring
    rw [hhalf, hexp2, hexp1] at hstep
    simp only [ENNReal.zero_rpow_of_pos (by positivity : 0 < 2 * p), laverage_zero,
      add_zero] at hstep
    have hvol_small : volume (ball (c q) (ℓ / 4)) =
        ENNReal.ofReal (Real.pi / 16) * ENNReal.ofReal (ℓ ^ 2) := by
      rw [volume_ball_eq_ofReal _ (by positivity),
        show Real.pi * (ℓ / 4) ^ 2 = (Real.pi / 16) * ℓ ^ 2 by ring,
        ENNReal.ofReal_mul (by positivity)]
    have hvol_big : volume (ball (c q) (ℓ / 2)) =
        ENNReal.ofReal (Real.pi / 4) * ENNReal.ofReal (ℓ ^ 2) := by
      rw [volume_ball_eq_ofReal _ (by positivity),
        show Real.pi * (ℓ / 2) ^ 2 = (Real.pi / 4) * ℓ ^ 2 by ring,
        ENNReal.ofReal_mul (by positivity)]
    have hvol_small_pos : volume (ball (c q) (ℓ / 4)) ≠ 0 := by
      rw [hvol_small]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hℓ)).ne'
    have hvol_small_fin : volume (ball (c q) (ℓ / 4)) ≠ ∞ := by
      rw [hvol_small]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hlhs_eq : ∫⁻ z in ball (c q) (ℓ / 4), qcRootJac f z ^ (2 * p) =
        volume (ball (c q) (ℓ / 4)) *
          ⨍⁻ z in ball (c q) (ℓ / 4), qcRootJac f z ^ (2 * p) ∂volume := by
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hvol_small_pos hvol_small_fin, one_mul]
    have hinv_big : (volume (ball (c q) (ℓ / 2)))⁻¹ =
        ENNReal.ofReal (4 / Real.pi) * (ENNReal.ofReal (ℓ ^ 2))⁻¹ := by
      rw [hvol_big, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < Real.pi / 4),
        show (Real.pi / 4)⁻¹ = 4 / Real.pi by field_simp]
    rw [hlhs_eq]
    calc
      volume (ball (c q) (ℓ / 4)) *
          ⨍⁻ z in ball (c q) (ℓ / 4), qcRootJac f z ^ (2 * p) ∂volume
        ≤ volume (ball (c q) (ℓ / 4)) *
            ((C₁ : ℝ≥0∞) *
              (⨍⁻ z in ball (c q) (ℓ / 2), qcRootJac f z ^ (2 : ℝ) ∂volume) ^ p) :=
          mul_le_mul_right hstep _
      _ ≤ volume (ball (c q) (ℓ / 4)) *
            ((C₁ : ℝ≥0∞) * ((volume (ball (c q) (ℓ / 2)))⁻¹ *
              ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ)) ^ p) := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
          gcongr
      _ = ENNReal.ofReal ((Real.pi / 16) * (C₁ : ℝ) * (4 / Real.pi) ^ p) *
            ENNReal.ofReal (ℓ ^ 2) *
            ((ENNReal.ofReal (ℓ ^ 2))⁻¹ * ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ)) ^ p := by
          rw [hvol_small, hinv_big, mul_assoc (ENNReal.ofReal (4 / Real.pi)),
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
            ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
  have hcov_lint : ∫⁻ z in Q₁, qcRootJac f z ^ (2 * p) ≤
      ENNReal.ofReal M₀ * ENNReal.ofReal (ℓ ^ 2) *
        ((ENNReal.ofReal (ℓ ^ 2))⁻¹ * ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ)) ^ p := by
    have hcov := axisSquare_subset_nine_balls z₀ hℓ
    have hM0_eq : ENNReal.ofReal M₀ =
        9 * ENNReal.ofReal ((Real.pi / 16) * (C₁ : ℝ) * (4 / Real.pi) ^ p) := by
      have h1 : M₀ = 9 * ((Real.pi / 16) * (C₁ : ℝ) * (4 / Real.pi) ^ p) := by
        simp only [M₀]; ring
      rw [h1, ENNReal.ofReal_mul (by norm_num)]
      simp
    calc
      ∫⁻ z in Q₁, qcRootJac f z ^ (2 * p)
        ≤ ∫⁻ z in ⋃ q ∈ F₉, ball (c q) (ℓ / 4), qcRootJac f z ^ (2 * p) :=
          lintegral_mono_set hcov
      _ ≤ ∑ q ∈ F₉, ∫⁻ z in ball (c q) (ℓ / 4), qcRootJac f z ^ (2 * p) :=
          setLIntegral_biUnion_finset_le F₉ _ _
      _ ≤ ∑ _q ∈ F₉, ENNReal.ofReal ((Real.pi / 16) * (C₁ : ℝ) * (4 / Real.pi) ^ p) *
            ENNReal.ofReal (ℓ ^ 2) *
            ((ENNReal.ofReal (ℓ ^ 2))⁻¹ * ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ)) ^ p :=
          Finset.sum_le_sum hball_gehring
      _ = ENNReal.ofReal M₀ * ENNReal.ofReal (ℓ ^ 2) *
            ((ENNReal.ofReal (ℓ ^ 2))⁻¹ * ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ)) ^ p := by
          rw [Finset.sum_const]
          have hcard : F₉.card = 9 := by decide
          rw [hcard, nsmul_eq_mul, hM0_eq]
          simp only [Nat.cast_ofNat]
          ring
  have hJ2_int : IntegrableOn (complexJacobian f) Q₂ volume :=
    hf.integrableOn_complexJacobian_of_isCompact (isCompact_axisSquare _ _) hQ₂Ω
  have hJ2_nn : 0 ≤ᵐ[volume.restrict Q₂] complexJacobian f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ₂Ω hf.ae_complexJacobian_pos] with z hz
    exact hz.le
  have hJ2_lint : ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ) =
      ENNReal.ofReal (∫ z in Q₂, complexJacobian f z) := by
    simp_rw [qcRootJac_rpow_two]
    exact (ofReal_integral_eq_lintegral_ofReal hJ2_int hJ2_nn).symm
  have hJ2_int_nn : 0 ≤ ∫ z in Q₂, complexJacobian f z := integral_nonneg_of_ae hJ2_nn
  have hQ₁_ae : (fun z : ℂ ↦ qcRootJac f z ^ (2 * p)) =ᵐ[volume.restrict Q₁]
      fun z : ℂ ↦ ENNReal.ofReal (|complexJacobian f z| ^ p) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ₁Ω hf.ae_complexJacobian_pos] with z hz
    rw [qcRootJac_rpow_two_mul hp_pos.le, max_eq_left hz.le, abs_of_pos hz]
  have hlhs_eq : ∫⁻ z in Q₁, ENNReal.ofReal (|complexJacobian f z| ^ p) =
      ∫⁻ z in Q₁, qcRootJac f z ^ (2 * p) :=
    lintegral_congr_ae hQ₁_ae.symm
  have hrhs_eq : ENNReal.ofReal M₀ * ENNReal.ofReal (ℓ ^ 2) *
      ((ENNReal.ofReal (ℓ ^ 2))⁻¹ * ∫⁻ z in Q₂, qcRootJac f z ^ (2 : ℝ)) ^ p =
      ENNReal.ofReal (M₀ * ℓ ^ 2 * ((ℓ ^ 2)⁻¹ * ∫ z in Q₂, complexJacobian f z) ^ p) := by
    rw [hJ2_lint, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hℓ),
      ← ENNReal.ofReal_mul hM₀_nn,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg ℓ)),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have hbound_ofReal : ∫⁻ z in Q₁, ENNReal.ofReal (|complexJacobian f z| ^ p) ≤
      ENNReal.ofReal (M₀ * ℓ ^ 2 * ((ℓ ^ 2)⁻¹ * ∫ z in Q₂, complexJacobian f z) ^ p) := by
    rw [hlhs_eq, ← hrhs_eq]
    exact hcov_lint
  have hint_p : IntegrableOn (fun z : ℂ ↦ |complexJacobian f z| ^ p) Q₁ volume := by
    have hmeas : Measurable (fun z : ℂ ↦ |complexJacobian f z| ^ p) :=
      (continuous_abs.measurable.comp (measurable_complexJacobian f)).pow_const p
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have heq : (fun z : ℂ ↦ ‖|complexJacobian f z| ^ p‖ₑ) =
        fun z : ℂ ↦ ENNReal.ofReal (|complexJacobian f z| ^ p) := by
      ext z; rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
    change ∫⁻ z in Q₁, ‖|complexJacobian f z| ^ p‖ₑ < ∞
    rw [heq]
    exact hbound_ofReal.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_p, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_p
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hbound_ofReal
  have hreal_bound : ∫ z in Q₁, |complexJacobian f z| ^ p ≤
      M₀ * ℓ ^ 2 * ((ℓ ^ 2)⁻¹ * ∫ z in Q₂, complexJacobian f z) ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_ofReal
  have hdiv_bound : (ℓ ^ 2)⁻¹ * ∫ z in Q₁, |complexJacobian f z| ^ p ≤
      M₀ * ((ℓ ^ 2)⁻¹ * ∫ z in Q₂, complexJacobian f z) ^ p := by
    have hmul := mul_le_mul_of_nonneg_left hreal_bound (inv_nonneg.mpr (sq_nonneg ℓ))
    have hcancel : (ℓ ^ 2)⁻¹ * (M₀ * ℓ ^ 2 * ((ℓ ^ 2)⁻¹ * ∫ z in Q₂, complexJacobian f z) ^ p) =
        M₀ * ((ℓ ^ 2)⁻¹ * ∫ z in Q₂, complexJacobian f z) ^ p := by
      field_simp [hℓ.ne']
    rwa [hcancel] at hmul
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg ℓ))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    hdiv_bound (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [Real.mul_rpow hM₀_nn (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
  exact hrpow.trans (mul_le_mul_of_nonneg_right (by simp only [A]; linarith) (by positivity))

end WeakReverseHolder

/-! ### 2. Gehring's Higher-Integrability Theorem -/

section GehringHigherIntegrability

/-- Complete proof under standard Lean axioms of Gehring's higher-integrability theorem
(`Complex.gehring_quasiconformal_higherIntegrability`): for every `K ≥ 1`, there exist `p > 1`
and `C_G > 0` depending only on `K` such that every analytic `K`-quasiconformal homeomorphism
`f : Ω → Ω'` on an open planar domain `Ω` satisfies `SatisfiesGehringReverseHolder p C_G f Ω`. -/
theorem gehring_quasiconformal_higherIntegrability_proved {K : ℝ} (hK : 1 ≤ K) :
    ∃ p C_G : ℝ, 1 < p ∧ 0 < C_G ∧
      ∀ (Ω Ω' : Set ℂ), IsOpen Ω → ∀ f : ℂ → ℂ,
        IsQuasiconformalHomeomorphOn K f Ω Ω' → SatisfiesGehringReverseHolder p C_G f Ω := by
  obtain ⟨p, A, hp, hA, h53⟩ := exists_gehring_five_thirds_reverseHolder hK
  refine ⟨p, A * Real.exp (1296 * Real.pi * K), hp, mul_pos hA (Real.exp_pos _),
    fun Ω Ω' hΩ f hf ↦ ⟨hp, mul_pos hA (Real.exp_pos _), fun z₀ ℓ hℓ hQ ↦ ?_⟩⟩
  obtain ⟨hint, hle⟩ := h53 Ω Ω' hΩ f hf z₀ ℓ hℓ hQ
  refine ⟨hint, hle.trans ?_⟩
  have hdbl := hf.integral_complexJacobian_five_thirds_le hK hΩ hℓ hQ
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdbl (inv_nonneg.mpr (sq_nonneg ℓ))) hA.le
  calc
    A * ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ((5 / 3) * ℓ), complexJacobian f z)
      ≤ A * ((ℓ ^ 2)⁻¹ * (Real.exp (1296 * Real.pi * K) *
          ∫ z in axisSquare z₀ ℓ, complexJacobian f z)) := hmul
    _ = A * Real.exp (1296 * Real.pi * K) *
          ((ℓ ^ 2)⁻¹ * ∫ z in axisSquare z₀ ℓ, complexJacobian f z) := by ring

end GehringHigherIntegrability

end Complex
