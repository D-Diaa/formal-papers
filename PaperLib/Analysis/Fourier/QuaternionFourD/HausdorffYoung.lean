module

public import PaperLib.Analysis.Fourier.QuaternionFourD.Basic
import TauCeti.Analysis.Fourier.HausdorffYoung
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Four-Dimensional Two-Sided QFT: Hausdorff–Young Inequalities

This module establishes the Hausdorff–Young inequality for the four-dimensional two-sided
Quaternionic Fourier Transform `Quaternion.twoSidedQFT4D` via its orthogonal complex splitting into
rescaled 4D complex Fourier transforms, together with elementary analytic comparisons showing that
the resulting scaling-splitting constant is bounded above by the squared Babenko–Beckner constant
`(p ^ (1/p) / q ^ (1/q)) ^ 2` and by `1`.

## Main declarations

* `Quaternion.eLpNorm_twoSidedQFT4D_le`: Hausdorff–Young bound with explicit scaling-splitting
  constant `2 ^ (1/2 - 1/q) * (2π) ^ (2/q - 2/p)`.
* `Quaternion.two_pow_mul_two_pi_pow_le_babenkoBeckner`, `Quaternion.babenkoBeckner_sq_le_one`:
  Babenko–Beckner comparison and unit-constant inequalities for `1 ≤ p ≤ 2` and `1/p + 1/q = 1`.
* `Quaternion.eLpNorm_twoSidedQFT4D_le_babenkoBeckner`, `Quaternion.eLpNorm_twoSidedQFT4D_le_one`,
  `Quaternion.memLp_twoSidedQFT4D_of_memLp`: Babenko–Beckner and unit-constant Hausdorff–Young
  inequalities and `L^{p'}` membership for `twoSidedQFT4D`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped Quaternion FourierTransform InnerProductSpace RealInnerProductSpace ENNReal

namespace Quaternion

private abbrev E4 := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))

private lemma eLpNorm_norm_sq_eq {E : Type*} [NormedAddCommGroup E]
    (g : E4 → E) (hg : AEStronglyMeasurable g volume) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq_top : q ≠ ∞) :
    eLpNorm (fun ω ↦ ‖g ω‖ ^ 2) (q / 2) volume = (eLpNorm g q volume) ^ 2 := by
  have hq2_0 : q / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hq0, ENNReal.ofNat_ne_top⟩
  have hq2_top : q / 2 ≠ ∞ := ENNReal.div_ne_top hq_top two_ne_zero
  have hsq_meas : AEStronglyMeasurable (fun ω ↦ ‖g ω‖ ^ 2) volume := hg.norm.pow 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq2_0 hq2_top hsq_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg,
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [show 1 / (q.toReal / 2) = (1 / q.toReal) * 2 by field_simp [hqpos.ne']]
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast ‖g ω‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqpos.le,
    ofReal_norm]

private lemma rpow_add_le_add_rpow_of_one_le {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 1 ≤ r) : u ^ r + v ^ r ≤ (u + v) ^ r := by
  have hr1 : 0 ≤ r - 1 := sub_nonneg.2 hr
  have h1 : u ^ r ≤ (u + v) ^ (r - 1) * u := by
    calc u ^ r = u ^ (r - 1 + 1) := by ring_nf
      _ = u ^ (r - 1) * u := Real.rpow_add_one' hu (by linarith)
      _ ≤ (u + v) ^ (r - 1) * u :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu (le_add_of_nonneg_right hv) hr1) hu
  have h2 : v ^ r ≤ (u + v) ^ (r - 1) * v := by
    calc v ^ r = v ^ (r - 1 + 1) := by ring_nf
      _ = v ^ (r - 1) * v := Real.rpow_add_one' hv (by linarith)
      _ ≤ (u + v) ^ (r - 1) * v :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv (le_add_of_nonneg_left hu) hr1) hv
  calc u ^ r + v ^ r ≤ (u + v) ^ (r - 1) * u + (u + v) ^ (r - 1) * v := add_le_add h1 h2
    _ = (u + v) ^ (r - 1 + 1) := by
        rw [← mul_add, Real.rpow_add_one' (add_nonneg hu hv) (by linarith)]
    _ = (u + v) ^ r := by ring_nf

private lemma rpow_add_rpow_le_two_rpow {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    α ^ s + β ^ s ≤ 2 ^ (1 - s) * (α + β) ^ s := by
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with h0 | hpos
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp [hα0, hβ0]; norm_num
    · simp [hα0, hβ0, hs_pos.ne']
  have hw : s + (1 - s) = 1 := by ring
  have hmid : 0 ≤ (α + β) / 2 := div_nonneg hpos.le zero_le_two
  have h1 := Real.geom_mean_le_arith_mean2_weighted hs0 (sub_nonneg.2 hs1) hα hmid hw
  have h2 := Real.geom_mean_le_arith_mean2_weighted hs0 (sub_nonneg.2 hs1) hβ hmid hw
  have hsum : (α ^ s + β ^ s) * ((α + β) / 2) ^ (1 - s) ≤ α + β := by nlinarith
  have hden : 0 < ((α + β) / 2) ^ (1 - s) := Real.rpow_pos_of_pos (div_pos hpos zero_lt_two) _
  rw [← le_div_iff₀ hden] at hsum
  refine hsum.trans_eq ?_
  rw [Real.div_rpow hpos.le zero_le_two, div_div_eq_mul_div,
    show (α + β) * 2 ^ (1 - s) / (α + β) ^ (1 - s) =
      2 ^ (1 - s) * ((α + β) ^ (1 : ℝ) / (α + β) ^ (1 - s)) by rw [Real.rpow_one]; ring,
    ← Real.rpow_sub hpos, sub_sub_cancel]

private lemma eLpNorm_split_sq_le {f : E4 → ℍ} (hf : Integrable f volume)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hpq : p.HolderConjugate q)
    (hp_r1 : 1 < p.toReal) (hp_r2 : p.toReal ≤ 2) (hfp_top : eLpNorm f p volume < ∞) :
    (eLpNorm (splitPlusCLM ∘ f) p volume) ^ 2 + (eLpNorm (splitMinusCLM ∘ f) p volume) ^ 2 ≤
      ENNReal.ofReal (2 ^ (1 - 2 / q.toReal)) * (eLpNorm f p volume) ^ 2 := by
  let fp : E4 → ℂ := splitPlusCLM ∘ f
  let fm : E4 → ℂ := splitMinusCLM ∘ f
  have hfp_le : eLpNorm fp p volume ≤ eLpNorm f p volume := by
    refine eLpNorm_mono (splitPlusCLM.continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hfm_le : eLpNorm fm p volume ≤ eLpNorm f p volume := by
    refine eLpNorm_mono (splitMinusCLM.continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hfp_lt : eLpNorm fp p volume < ∞ := hfp_le.trans_lt hfp_top
  have hfm_lt : eLpNorm fm p volume < ∞ := hfm_le.trans_lt hfp_top
  have hppos : 0 < p.toReal := zero_lt_one.trans hp_r1
  have h12 : (eLpNorm fp p volume) ^ 2 + (eLpNorm fm p volume) ^ 2 ≤
      ((eLpNorm fp p volume) ^ p.toReal + (eLpNorm fm p volume) ^ p.toReal) ^
        (2 / p.toReal) := by
    rw [← ENNReal.ofReal_toReal hfp_lt.ne, ← ENNReal.ofReal_toReal hfm_lt.ne]
    have ha : 0 ≤ (eLpNorm fp p volume).toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ (eLpNorm fm p volume).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_pow ha 2, ← ENNReal.ofReal_pow hb 2,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg ha hppos.le, ENNReal.ofReal_rpow_of_nonneg hb hppos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := rpow_add_le_add_rpow_of_one_le
      (Real.rpow_nonneg ha p.toReal) (Real.rpow_nonneg hb p.toReal)
      ((one_le_div hppos).2 hp_r2)
    rw [← Real.rpow_mul ha, ← Real.rpow_mul hb,
      show p.toReal * (2 / p.toReal) = 2 by field_simp [hppos.ne'],
      Real.rpow_two, Real.rpow_two] at h
    exact h
  have hp_mem : MemLp fp p volume := memLp_iff.2 hfp_lt
  have hm_mem : MemLp fm p volume := memLp_iff.2 hfm_lt
  have hf_mem : MemLp f p volume := memLp_iff.2 hfp_top
  have h_lp_sum : (eLpNorm fp p volume) ^ p.toReal + (eLpNorm fm p volume) ^ p.toReal ≤
      ENNReal.ofReal (2 ^ (1 - p.toReal / 2)) * (eLpNorm f p volume) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hp_mem.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm_mem.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf_mem.aestronglyMeasurable,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hppos.ne', ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one,
      ← lintegral_add_left' (hp_mem.aestronglyMeasurable.eNorm.pow_const p.toReal),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hppos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hppos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hppos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := rpow_add_rpow_le_two_rpow (sq_nonneg ‖fp x‖) (sq_nonneg ‖fm x‖)
      (by positivity : 0 ≤ p.toReal / 2) (by linarith : p.toReal / 2 ≤ 1)
    have hpt_sq : ‖fp x‖ ^ 2 + ‖fm x‖ ^ 2 = ‖f x‖ ^ 2 :=
      (norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)).symm
    rw [hpt_sq, ← Real.rpow_natCast ‖fp x‖ 2, ← Real.rpow_natCast ‖fm x‖ 2,
      ← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at h
    exact h
  refine h12.trans ?_
  have hpow_le := ENNReal.rpow_le_rpow h_lp_sum (by positivity : 0 ≤ 2 / p.toReal)
  refine hpow_le.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show p.toReal * (2 / p.toReal) = 2 by field_simp [hppos.ne'], ENNReal.rpow_two,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2
  have hpq_r := hpq.toReal hp_r1
  have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := hpq_r.inv_add_inv_eq_one
  have h1 : (1 - p.toReal * 2⁻¹) * (2 * p.toReal⁻¹) = 2 * p.toReal⁻¹ - 1 := by
    calc (1 - p.toReal * 2⁻¹) * (2 * p.toReal⁻¹)
        = 2 * p.toReal⁻¹ - p.toReal * p.toReal⁻¹ := by ring
      _ = 2 * p.toReal⁻¹ - 1 := by rw [mul_inv_cancel₀ hppos.ne']
  simp only [div_eq_mul_inv]; rw [h1]; congr 1; linarith

/-- Hausdorff–Young inequality for `twoSidedQFT4D` with explicit scaling and splitting
constant `2 ^ (1/2 - 1/q) * (2π) ^ (2/q - 2/p)` (at `p = 1, q = ∞`, `q.toReal = 0` gives
`2 ^ (1/2) * (2π) ^ (-2)`). -/
theorem eLpNorm_twoSidedQFT4D_le
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (twoSidedQFT4D f) p.conjExponent volume ≤
      ENNReal.ofReal (2 ^ (1 / 2 - 1 / p.conjExponent.toReal) *
        (2 * Real.pi) ^ (2 / p.conjExponent.toReal - 2 / p.toReal)) *
        eLpNorm f p volume := by
  set q := p.conjExponent
  rcases eq_or_lt_of_le hp₁ with rfl | hp_gt
  · have hq_inf : q = ∞ := ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
    simp only [hq_inf, ENNReal.toReal_top, div_zero, sub_zero, ENNReal.toReal_one, div_one]
    have hle : eLpNorm (twoSidedQFT4D f) ∞ volume ≤
        ENNReal.ofReal (1 / (2 * Real.pi) ^ 2) * eLpNorm f 1 volume := by
      rw [eLpNorm_exponent_top (continuous_twoSidedQFT4D hf).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm (hf := hf.aestronglyMeasurable),
        ← ENNReal.ofReal_toReal hf.2.ne]
      rw [← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable,
        ← ENNReal.ofReal_mul (by positivity)]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (norm_twoSidedQFT4D_le f))
    refine hle.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h1le : (1 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hpi : 0 ≤ (2 * Real.pi) ^ (0 - 2 : ℝ) := by positivity
    calc 1 / (2 * Real.pi) ^ 2
        = 1 * (2 * Real.pi) ^ (0 - 2 : ℝ) := by
          rw [one_mul, zero_sub, one_div, ← Real.rpow_natCast (2 * Real.pi) 2,
            ← Real.rpow_neg (by positivity)]; norm_num
      _ ≤ 2 ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (0 - 2 : ℝ) := mul_le_mul_of_nonneg_right h1le hpi
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt).ne'
    have hpt : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
    have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent
      (by exact_mod_cast hp_gt.le)
    have hq0 : q ≠ 0 := hpq.symm.ne_zero
    have hqt : q ≠ ∞ := (hpq.symm.lt_top_iff_one_lt.2 hp_gt).ne
    have hp_r1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpt hp_gt
    have hpq_r : p.toReal.HolderConjugate q.toReal := hpq.toReal hp_r1
    have hp_r2 : p.toReal ≤ 2 := by
      have h := (ENNReal.toReal_le_toReal hpt ENNReal.ofNat_ne_top).2 hp₂
      rwa [ENNReal.toReal_ofNat] at h
    have hq_r2 : 2 ≤ q.toReal := by
      have hqpos : 0 < q.toReal := hpq_r.symm.pos
      have hinv := hpq_r.inv_add_inv_eq_one
      have h2 : (1 : ℝ) / 2 ≤ 1 / p.toReal :=
        (one_div_le_one_div zero_lt_two (by positivity)).2 hp_r2
      simp only [one_div] at h2
      rw [← one_div_le_one_div hqpos zero_lt_two, one_div, one_div]; linarith
    have hCpos : 0 < 2 ^ (1 / 2 - 1 / q.toReal) * (2 * Real.pi) ^ (2 / q.toReal - 2 / p.toReal) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    rcases eq_or_ne (eLpNorm f p volume) ∞ with hinf | hfin
    · rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']; exact le_top
    have hfp_top : eLpNorm f p volume < ∞ := lt_top_iff_ne_top.2 hfin
    let F : E4 → ℍ := twoSidedQFT4D f
    let Fp : E4 → ℂ := fun ω ↦ splitPlusCLM (F ω)
    let Fm : E4 → ℂ := fun ω ↦ splitMinusCLM (F ω)
    have hFc : Continuous F := continuous_twoSidedQFT4D hf
    have hFpc : Continuous Fp := splitPlusCLM.continuous.comp hFc
    have hFmc : Continuous Fm := splitMinusCLM.continuous.comp hFc
    have hq2_le : (1 : ℝ≥0∞) ≤ q / 2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_toReal hqt]
      exact ENNReal.ofReal_le_ofReal hq_r2
    have h_out : (eLpNorm F q volume) ^ 2 ≤
        (eLpNorm Fp q volume) ^ 2 + (eLpNorm Fm q volume) ^ 2 := by
      rw [← eLpNorm_norm_sq_eq F hFc.aestronglyMeasurable hq0 hqt,
        ← eLpNorm_norm_sq_eq Fp hFpc.aestronglyMeasurable hq0 hqt,
        ← eLpNorm_norm_sq_eq Fm hFmc.aestronglyMeasurable hq0 hqt]
      have hpt_sq : (fun ω ↦ ‖F ω‖ ^ 2) = (fun ω ↦ ‖Fp ω‖ ^ 2) + (fun ω ↦ ‖Fm ω‖ ^ 2) :=
        funext fun ω ↦ norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (F ω)
      rw [hpt_sq]; exact eLpNorm_add_le hq2_le
    have hpi_exp : 4 / q.toReal - 2 = 2 / q.toReal - 2 / p.toReal := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; linarith [hpq_r.inv_add_inv_eq_one]
    have hFp_hy : eLpNorm Fp q volume ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (2 / q.toReal - 2 / p.toReal)) *
          eLpNorm (splitPlusCLM ∘ f) p volume := by
      have hFp_eq : Fp = (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) •
          𝓕 (splitPlusCLM ∘ f) ((1 / (2 * Real.pi)) • ω)) ∘ reflectSnd4D := by
        ext ω; change splitPlusCLM (twoSidedQFT4D f ω) = _
        rw [splitPlusCLM_twoSidedQFT4D hf ω]
        exact congrArg ((1 / (2 * Real.pi) ^ 2 : ℝ) • ·)
          (congrArg (𝓕 (splitPlusCLM ∘ f)) (WithLp.ofLp_injective 2 <| by ext <;> simp))
      have hm1 : AEStronglyMeasurable
          (fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) •
            𝓕 (splitPlusCLM ∘ f) ((1 / (2 * Real.pi)) • ω)) volume :=
        (((MeasureTheory.Integrable.continuous_fourier
          (splitPlusCLM.integrable_comp hf)).comp
          (continuous_id.const_smul (1 / (2 * Real.pi) : ℝ))).const_smul
          (1 / (2 * Real.pi) ^ 2 : ℝ)).aestronglyMeasurable
      rw [hFp_eq, eLpNorm_comp_measurePreserving hm1 measurePreserving_reflectSnd4D,
        eLpNorm_scale4DFun (𝓕 (splitPlusCLM ∘ f)) q, hpi_exp]
      exact mul_le_mul_right
        (MeasureTheory.Integrable.eLpNorm_fourier_le (splitPlusCLM.integrable_comp hf) hp₁ hp₂) _
    have hFm_hy : eLpNorm Fm q volume ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (2 / q.toReal - 2 / p.toReal)) *
          eLpNorm (splitMinusCLM ∘ f) p volume := by
      have hFm_eq : Fm = fun ω ↦ (1 / (2 * Real.pi) ^ 2 : ℝ) •
          𝓕 (splitMinusCLM ∘ f) ((1 / (2 * Real.pi)) • ω) := by
        ext ω; change splitMinusCLM (twoSidedQFT4D f ω) = _
        rw [splitMinusCLM_twoSidedQFT4D hf ω]
        exact congrArg ((1 / (2 * Real.pi) ^ 2 : ℝ) • ·)
          (congrArg (𝓕 (splitMinusCLM ∘ f)) (WithLp.ofLp_injective 2 <| by ext <;> simp))
      rw [hFm_eq, eLpNorm_scale4DFun (𝓕 (splitMinusCLM ∘ f)) q, hpi_exp]
      exact mul_le_mul_right
        (MeasureTheory.Integrable.eLpNorm_fourier_le (splitMinusCLM.integrable_comp hf) hp₁ hp₂) _
    have h_in := eLpNorm_split_sq_le hf hp0 hpt hpq hp_r1 hp_r2 hfp_top
    have hsq_bound : (eLpNorm F q volume) ^ 2 ≤
        (ENNReal.ofReal (2 ^ (1 / 2 - 1 / q.toReal) *
          (2 * Real.pi) ^ (2 / q.toReal - 2 / p.toReal)) * eLpNorm f p volume) ^ 2 := by
      set Cπ := ENNReal.ofReal ((2 * Real.pi) ^ (2 / q.toReal - 2 / p.toReal))
      calc (eLpNorm F q volume) ^ 2
          ≤ (eLpNorm Fp q volume) ^ 2 + (eLpNorm Fm q volume) ^ 2 := h_out
        _ ≤ (Cπ * eLpNorm (splitPlusCLM ∘ f) p volume) ^ 2 +
              (Cπ * eLpNorm (splitMinusCLM ∘ f) p volume) ^ 2 :=
            add_le_add (pow_le_pow_left' hFp_hy 2) (pow_le_pow_left' hFm_hy 2)
        _ = Cπ ^ 2 * ((eLpNorm (splitPlusCLM ∘ f) p volume) ^ 2 +
              (eLpNorm (splitMinusCLM ∘ f) p volume) ^ 2) := by ring
        _ ≤ Cπ ^ 2 * (ENNReal.ofReal (2 ^ (1 - 2 / q.toReal)) * (eLpNorm f p volume) ^ 2) :=
            mul_le_mul_right h_in _
        _ = (ENNReal.ofReal (2 ^ (1 / 2 - 1 / q.toReal) *
              (2 * Real.pi) ^ (2 / q.toReal - 2 / p.toReal)) * eLpNorm f p volume) ^ 2 := by
            rw [mul_pow, ← ENNReal.ofReal_pow (by positivity) 2,
              ← ENNReal.ofReal_pow (by positivity) 2, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [mul_pow, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by positivity),
              show (1 / 2 - 1 / q.toReal) * (2 : ℕ) = 1 - 2 / q.toReal by norm_num; ring,
              mul_comm]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at hsq_bound
    have hhalf := ENNReal.rpow_le_rpow hsq_bound (by positivity : 0 ≤ (1 / 2 : ℝ))
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hhalf
    norm_num at hhalf; simpa only [one_div] using hhalf

/-- Elementary calculus comparison between the 4D two-sided QFT Hausdorff–Young constant
`2 ^ (1/2 - 1/q) * (2π) ^ (2/q - 2/p)` and the squared Babenko–Beckner constant
`(p ^ (1/p) / q ^ (1/q)) ^ 2` for `1 ≤ p ≤ 2` and `1/p + 1/q = 1`. At the endpoint `p = 1`,
`1/p + 1/q = 1` holds via `q = 0` in `ℝ`, matching `ENNReal.toReal ⊤ = 0` and the
`q → ∞` limit `q ^ (1/q) → 1`. -/
theorem two_pow_mul_two_pi_pow_le_babenkoBeckner
    {p q : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hpq : 1 / p + 1 / q = 1) :
    2 ^ (1 / 2 - 1 / q) * (2 * Real.pi) ^ (2 / q - 2 / p) ≤
      (p ^ (1 / p) / q ^ (1 / q)) ^ 2 := by
  rcases eq_or_lt_of_le hp₁ with rfl | hp_gt
  · have hq0 : 1 / q = 0 := by linarith
    simp only [hq0, div_one, sub_zero, Real.rpow_zero, Real.rpow_one, one_pow]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsq : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
    have hpi_inv : (2 * Real.pi) ^ (-2 : ℝ) ≤ 1 / 36 := by
      rw [show (-2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, one_div]
      exact inv_anti₀ (by norm_num) hsq
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (2 / q - 2)
        = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * (1 / q) - 2) := by ring_nf
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-2 : ℝ) := by rw [hq0]; norm_num
      _ ≤ 2 * (1 / 36) := mul_le_mul h2 hpi_inv (by positivity) (by positivity)
      _ ≤ 1 := by norm_num
  · set t := 1 / q
    have h1mt : 1 - t = 1 / p := by linarith
    have ht_pos : 0 < t := by have hlt : 1 / p < 1 := (div_lt_one (by positivity)).2 hp_gt; linarith
    have ht_le : t ≤ 1 / 2 := by
      have hle : 1 / 2 ≤ 1 / p := by gcongr
      linarith
    have hq_pos : 0 < q := one_div_pos.1 ht_pos
    have hp_pos : 0 < p := by positivity
    have hLHS_pos : 0 < 2 ^ (1 / 2 - t) * (2 * Real.pi) ^ (2 * t - 2 * (1 - t)) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    have hRHS_pos : 0 < (p ^ (1 / p) / q ^ (1 / q)) ^ 2 :=
      sq_pos_of_pos (div_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hq_pos _))
    rw [show 2 / q - 2 / p = 2 * t - 2 * (1 - t) by rw [h1mt]; ring,
      ← Real.log_le_log_iff hLHS_pos hRHS_pos]
    have hlog_LHS : Real.log (2 ^ (1 / 2 - t) * (2 * Real.pi) ^ (2 * t - 2 * (1 - t))) =
        (1 / 2 - t) * (Real.log 2 - 4 * Real.log (2 * Real.pi)) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity), Real.log_rpow (by positivity)]; ring
    have hlog_RHS : Real.log ((p ^ (1 / p) / q ^ (1 / q)) ^ 2) =
        2 * (-(1 - t) * Real.log (1 - t) + t * Real.log t) := by
      rw [Real.log_pow, Real.log_div (Real.rpow_pos_of_pos hp_pos _).ne'
        (Real.rpow_pos_of_pos hq_pos _).ne', Real.log_rpow hp_pos, Real.log_rpow hq_pos, ← h1mt]
      have hp_eq : p = (1 - t)⁻¹ := by rw [h1mt, one_div, inv_inv]
      have hq_eq : q = t⁻¹ := by simp [t]
      rw [hp_eq, hq_eq, Real.log_inv, Real.log_inv]; norm_num; ring
    have hb1 : Real.log (2 * (1 - t)) ≤ 1 - 2 * t := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * (1 - t))]
    have hb2 : -(1 - 2 * t) / (2 * t) ≤ Real.log (2 * t) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 (by positivity : 0 < 2 * t))
      rw [Real.log_inv] at h
      have heq : (2 * t)⁻¹ - 1 = -(-(1 - 2 * t) / (2 * t)) := by field_simp
      linarith
    have hRHS_lb : (1 / 2 - t) * (4 * Real.log 2 - 6) ≤
        2 * (-(1 - t) * Real.log (1 - t) + t * Real.log t) := by
      have hsplit : -(1 - t) * Real.log (1 - t) + t * Real.log t =
          (1 - 2 * t) * Real.log 2 - (1 - t) * Real.log (2 * (1 - t)) +
            t * Real.log (2 * t) := by
        rw [Real.log_mul (by positivity) (by linarith : 0 < 1 - t).ne',
          Real.log_mul (by positivity) ht_pos.ne']; ring
      have hterm1 : (1 - t) * Real.log (2 * (1 - t)) ≤ (1 - t) * (1 - 2 * t) :=
        mul_le_mul_of_nonneg_left hb1 (by linarith)
      have hterm2 : -(1 - 2 * t) / 2 ≤ t * Real.log (2 * t) := by
        calc -(1 - 2 * t) / 2 = t * (-(1 - 2 * t) / (2 * t)) := by field_simp [ht_pos.ne']
          _ ≤ t * Real.log (2 * t) := mul_le_mul_of_nonneg_left hb2 ht_pos.le
      nlinarith
    have hslope : Real.log 2 - 4 * Real.log (2 * Real.pi) ≤ 4 * Real.log 2 - 6 := by
      have hexp : Real.exp 6 < 2 ^ 3 * (2 * Real.pi) ^ 4 := by
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hpi : 3 < Real.pi := Real.pi_gt_three
        calc Real.exp 6 = Real.exp ((6 : ℕ) * 1) := by norm_num
          _ = (Real.exp 1) ^ 6 := Real.exp_nat_mul 1 6
          _ < 3 ^ 6 := pow_lt_pow_left₀ he (by positivity) (by decide : (6 : ℕ) ≠ 0)
          _ < 2 ^ 3 * (2 * Real.pi) ^ 4 := by
            nlinarith [pow_pos (by positivity : 0 < Real.pi) 2,
              pow_pos (by positivity : 0 < Real.pi) 3]
      have hlog : 6 < Real.log (2 ^ 3 * (2 * Real.pi) ^ 4) := by
        rw [← Real.log_exp 6]; exact Real.log_lt_log (Real.exp_pos 6) hexp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog; linarith
    rw [hlog_LHS, hlog_RHS]
    exact (mul_le_mul_of_nonneg_left hslope (sub_nonneg.2 ht_le)).trans hRHS_lb

/-- The squared Babenko–Beckner constant `(p ^ (1/p) / q ^ (1/q)) ^ 2` is at most `1` for
`1 ≤ p ≤ 2` and `1/p + 1/q = 1`. At the endpoint `p = 1`, `1/p + 1/q = 1` holds via `q = 0` in
`ℝ`, matching `ENNReal.toReal ⊤ = 0` and the `q → ∞` limit `q ^ (1/q) → 1`. -/
theorem babenkoBeckner_sq_le_one
    {p q : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hpq : 1 / p + 1 / q = 1) :
    (p ^ (1 / p) / q ^ (1 / q)) ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le hp₁ with rfl | hp_gt
  · have hq0 : 1 / q = 0 := by linarith
    rw [hq0, div_one, Real.rpow_zero, div_one, Real.rpow_one, one_pow]
  · have hp_pos : 0 < p := by positivity
    have hq_inv_pos : 0 < 1 / q := by
      have hlt : 1 / p < 1 := (div_lt_one hp_pos).2 hp_gt; linarith
    have hq_pos : 0 < q := one_div_pos.1 hq_inv_pos
    have hp_le_q : p ≤ q := by
      have hle : 1 / 2 ≤ 1 / p := by gcongr
      have h1 : 1 / q ≤ 1 / p := by linarith
      simpa only [one_div, inv_inv] using one_div_le_one_div_of_le hq_inv_pos h1
    set r := q / p
    have hr1 : 1 ≤ r := (one_le_div hp_pos).2 hp_le_q
    have hr_pos : 0 < r := by positivity
    have hr_add : r + 1 = q := by
      have hmul := congrArg (q * ·) hpq
      rw [mul_add, mul_one, mul_one_div, mul_one_div_cancel hq_pos.ne'] at hmul; exact hmul
    have hp_eq : p = (r + 1) / r := by
      rw [hr_add]; simp only [r]; field_simp [hp_pos.ne', hq_pos.ne']
    have hb1 : Real.log (r + 1) - Real.log r ≤ 1 / r := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < r + 1) hr_pos)
      rw [Real.log_div (by positivity) hr_pos.ne'] at h
      have heq : (r + 1) / r - 1 = 1 / r := by field_simp [hr_pos.ne']; ring
      linarith
    have hb2 : -Real.log r ≤ 1 / r - 1 := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hr_pos)
      rw [Real.log_inv, ← one_div] at h; exact h
    have hkey : (r - 1) * Real.log (r + 1) ≤ r * Real.log r := by
      have h1 : (r - 1) * Real.log (r + 1) ≤ (r - 1) * (Real.log r + 1 / r) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hr1)
      have h2 : (r - 1) * (Real.log r + 1 / r) = r * Real.log r - Real.log r + (1 - 1 / r) := by
        field_simp
      linarith
    have hlog_le : (1 / p) * Real.log p ≤ (1 / q) * Real.log q := by
      have hdiff : 0 ≤ q * ((1 / q) * Real.log q - (1 / p) * Real.log p) := by
        have hq_mul : q * ((1 / q) * Real.log q - (1 / p) * Real.log p) =
            Real.log (r + 1) - r * Real.log ((r + 1) / r) := by
          rw [mul_sub, ← mul_assoc, mul_one_div_cancel hq_pos.ne', one_mul, ← mul_assoc,
            mul_one_div, show q / p = r from rfl, ← hr_add, hp_eq]
        rw [hq_mul, Real.log_div (by positivity) hr_pos.ne']; linarith
      have hdiv := div_nonneg hdiff hq_pos.le
      rw [mul_div_cancel_left₀ _ hq_pos.ne'] at hdiv; linarith
    have hpow_le : p ^ (1 / p) ≤ q ^ (1 / q) := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hq_pos _),
        Real.log_rpow hp_pos, Real.log_rpow hq_pos]
      exact hlog_le
    have hdiv_le : p ^ (1 / p) / q ^ (1 / q) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hq_pos _)).2 hpow_le
    nlinarith [div_nonneg (Real.rpow_nonneg hp_pos.le (1 / p)) (Real.rpow_nonneg hq_pos.le (1 / q))]

private lemma toReal_conjExponent_facts {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    1 ≤ p.toReal ∧ p.toReal ≤ 2 ∧ 1 / p.toReal + 1 / p.conjExponent.toReal = 1 := by
  have htop : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_r1 : 1 ≤ p.toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).2 hp₁
    rwa [ENNReal.toReal_one] at h
  have hp_r2 : p.toReal ≤ 2 := by
    have h := (ENNReal.toReal_le_toReal htop ENNReal.ofNat_ne_top).2 hp₂
    rwa [ENNReal.toReal_ofNat] at h
  refine ⟨hp_r1, hp_r2, ?_⟩
  rcases eq_or_lt_of_le hp₁ with rfl | hp_gt
  · have hq_inf : (1 : ℝ≥0∞).conjExponent = ∞ :=
      ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
    simp [hq_inf]
  · have hpq : p.HolderConjugate p.conjExponent :=
      ENNReal.HolderConjugate.conjExponent (by exact_mod_cast hp_gt.le)
    have hp_gt_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono htop hp_gt
    simpa only [one_div] using (hpq.toReal hp_gt_r).inv_add_inv_eq_one

/-- Hausdorff–Young inequality for `twoSidedQFT4D` with the Babenko–Beckner constant
`(p ^ (1/p) / q ^ (1/q)) ^ 2` (which evaluates to `1` at the endpoint `p = 1, q = ∞` via
`ENNReal.toReal ⊤ = 0` and `0 ^ 0 = 1`). -/
theorem eLpNorm_twoSidedQFT4D_le_babenkoBeckner
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (twoSidedQFT4D f) p.conjExponent volume ≤
      ENNReal.ofReal ((p.toReal ^ (1 / p.toReal) /
        p.conjExponent.toReal ^ (1 / p.conjExponent.toReal)) ^ 2) *
        eLpNorm f p volume := by
  obtain ⟨hp_r1, hp_r2, hpq_r⟩ := toReal_conjExponent_facts hp₁ hp₂
  exact (eLpNorm_twoSidedQFT4D_le hf hp₁ hp₂).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (two_pow_mul_two_pi_pow_le_babenkoBeckner hp_r1 hp_r2 hpq_r)) _)

/-- Unit-constant Hausdorff–Young inequality `eLpNorm (twoSidedQFT4D f) q ≤ eLpNorm f p` for
`1 ≤ p ≤ 2` and conjugate exponent `q = p.conjExponent`. -/
theorem eLpNorm_twoSidedQFT4D_le_one
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf : Integrable f volume) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (twoSidedQFT4D f) p.conjExponent volume ≤ eLpNorm f p volume := by
  obtain ⟨hp_r1, hp_r2, hpq_r⟩ := toReal_conjExponent_facts hp₁ hp₂
  calc eLpNorm (twoSidedQFT4D f) p.conjExponent volume
      ≤ ENNReal.ofReal ((p.toReal ^ (1 / p.toReal) /
          p.conjExponent.toReal ^ (1 / p.conjExponent.toReal)) ^ 2) *
          eLpNorm f p volume := eLpNorm_twoSidedQFT4D_le_babenkoBeckner hf hp₁ hp₂
    _ ≤ ENNReal.ofReal 1 * eLpNorm f p volume :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (babenkoBeckner_sq_le_one hp_r1 hp_r2 hpq_r)) _
    _ = eLpNorm f p volume := by rw [ENNReal.ofReal_one, one_mul]

/-- If `f ∈ L¹ ∩ Lᵖ` (`1 ≤ p ≤ 2`), then `twoSidedQFT4D f ∈ L^{p'}` for `p' = p.conjExponent`. -/
theorem memLp_twoSidedQFT4D_of_memLp
    {f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℍ}
    (hf₁ : Integrable f volume) {p : ℝ≥0∞} (hf₂ : MemLp f p volume)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    MemLp (twoSidedQFT4D f) p.conjExponent volume :=
  memLp_iff.2 ((eLpNorm_twoSidedQFT4D_le_one hf₁ hp₁ hp₂).trans_lt hf₂.eLpNorm_lt_top)

end Quaternion
