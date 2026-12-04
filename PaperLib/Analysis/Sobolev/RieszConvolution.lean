/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow

import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Riesz–Polynomial Convolution Bounds and Self-Bound Bootstrap

On a finite-dimensional real normed space `E` of dimension `d = Module.finrank ℝ E` equipped with
an additive Haar measure `ν`, this module develops the quantitative integrability and pointwise
convolution theory for Riesz kernels `‖x - y‖ ^ (α - d)` (`0 < α < d`) against polynomial weights
`(1 + ‖y‖) ^ (-γ)` (`α < γ`).

## Main declarations

* `MeasureTheory.integrable_one_add_norm_rpow_neg_iff`: exact integrability characterization
  `Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-s)) ν ↔ (Module.finrank ℝ E : ℝ) < s` on a nontrivial
  space `E`.
* `MeasureTheory.integral_norm_rpow_compl_closedBall`: exact exterior radial integral of
  `x ↦ ‖x‖ ^ s` over `(Metric.closedBall 0 R)ᶜ` for `s < -d` and `0 < R`.
* `MeasureTheory.integrable_riesz_mul_one_add_norm_rpow_neg`: global integrability of
  `y ↦ ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ)` for `0 < α < d`, `α < γ`, and every `x : E`.
* `MeasureTheory.exists_riesz_poly_conv_le_of_lt`, `MeasureTheory.exists_riesz_poly_conv_le_of_eq`,
  `MeasureTheory.exists_riesz_poly_conv_le_log_two_add_of_eq`,
  `MeasureTheory.exists_riesz_poly_conv_le_of_gt`, `MeasureTheory.exists_riesz_poly_conv_le`:
  the three-regime Metafune–Spina convolution upper bounds (subcritical `γ < d`, critical `γ = d`
  in both `1 + log (1 + ‖x‖)` and `log (2 + ‖x‖)` forms, supercritical `d < γ`, and unified
  trichotomy).
* `MeasureTheory.exists_riesz_ball_integral_ge`, `MeasureTheory.exists_poly_lower_of_riesz_ball`:
  polynomial lower bound `(1 + ‖x‖) ^ (α - d)` from a Riesz integral over a centred ball.
* `MeasureTheory.exists_poly_upper_log_indicator_of_riesz_self_bound`,
  `MeasureTheory.exists_poly_upper_of_riesz_self_bound`: iterated Riesz–polynomial bootstrap from a
  bounded self-bound `φ x ≤ C₀ * ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * φ y ∂ν`, yielding both
  the stopping-step bound with critical logarithmic indicator and the unconditional log-free sharp
  bound `φ x ≤ C * (1 + ‖x‖) ^ (α - d)`.
* `MeasureTheory.integrable_one_add_norm_rpow_neg_two_real`,
  `MeasureTheory.not_integrable_one_add_norm_rpow_neg_one_real`,
  `MeasureTheory.integrable_riesz_half_mul_one_add_norm_rpow_neg_one_real`: concrete non-vacuity
  and sharpness witnesses on `ℝ`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Metric Set Filter

section Auxiliary

private lemma nontrivial_of_lt_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (hαd : α < (Module.finrank ℝ E : ℝ)) : Nontrivial E := by
  have hd : 0 < Module.finrank ℝ E := by exact_mod_cast hα.trans hαd
  exact not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    simp [Module.finrank_zero_of_subsingleton] at hd

private lemma div_pos_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a / b) ^ s = b ^ (-s) * a ^ s := by
  rw [div_eq_mul_inv, Real.mul_rpow ha (by positivity), Real.inv_rpow hb.le,
    ← Real.rpow_neg hb.le, mul_comm]

private lemma const_le_mul_one_add_rpow_of_le_two {C r s : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hr : r ≤ 2) (hs : 0 ≤ s) :
    C ≤ C * (3 : ℝ) ^ s * (1 + r) ^ (-s) := by
  have h1 : (3 : ℝ) ^ (-s) ≤ (1 + r) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  calc C = C * (3 : ℝ) ^ s * (3 : ℝ) ^ (-s) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ C * (3 : ℝ) ^ s * (1 + r) ^ (-s) := by gcongr

private lemma rpow_neg_le_two_rpow_mul_one_add {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s) :
    r ^ (-s) ≤ (2 : ℝ) ^ s * (1 + r) ^ (-s) := by
  have h1 : (2 * r) ^ (-s) ≤ (1 + r) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.mul_rpow zero_le_two (by linarith)] at h1
  calc r ^ (-s) = (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s) * r ^ (-s)) := by
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ s * (1 + r) ^ (-s) := by gcongr

private lemma riesz_poly_le_scale_mul_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {α d γ k : ℝ} {x y : E} (hαd : α ≤ d) (hγ : 0 ≤ γ) (hk : 0 < k) (hy : 0 < ‖y‖)
    (hxy : ‖y‖ / k ≤ ‖x - y‖) :
    ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ≤ k ^ (d - α) * ‖y‖ ^ (α - d - γ) := by
  have h1 : ‖x - y‖ ^ (α - d) ≤ (‖y‖ / k) ^ (α - d) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith)
  have h2 : (1 + ‖y‖) ^ (-γ) ≤ ‖y‖ ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
  calc ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ)
      ≤ (‖y‖ / k) ^ (α - d) * ‖y‖ ^ (-γ) := by gcongr
    _ = k ^ (d - α) * (‖y‖ ^ (α - d) * ‖y‖ ^ (-γ)) := by
        rw [div_pos_rpow hy.le hk, neg_sub, mul_assoc]
    _ = k ^ (d - α) * ‖y‖ ^ (α - d - γ) := by rw [← Real.rpow_add hy, ← sub_eq_add_neg]

private lemma closedBall_subset_ball_add {E : Type*} [NormedAddCommGroup E] {R : ℝ} (x : E) :
    closedBall (0 : E) R ⊆ ball x (R + ‖x‖ + 1) := fun y hy ↦ by
  rw [mem_closedBall, dist_zero_right] at hy
  rw [mem_ball, dist_eq_norm]
  calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
    _ < R + ‖x‖ + 1 := by linarith

end Auxiliary

section RieszConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

omit [BorelSpace E] in
private lemma measureReal_ball_pos {R : ℝ} (hR : 0 < R) : 0 < ν.real (ball (0 : E) R) :=
  ENNReal.toReal_pos (isOpen_ball.measure_ne_zero ν ⟨0, by simp [hR]⟩) measure_ball_lt_top.ne

private lemma integrableOn_one_add_norm_rpow_closedBall {s R : ℝ} :
    IntegrableOn (fun y : E ↦ (1 + ‖y‖) ^ s) (closedBall (0 : E) R) ν :=
  (Continuous.rpow_const (by fun_prop) fun y ↦
    Or.inl (by positivity)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- On a nontrivial finite-dimensional real normed space `E` with an additive Haar measure `ν`,
the polynomial weight `x ↦ (1 + ‖x‖) ^ (-s)` is integrable if and only if `dim E < s`. -/
theorem integrable_one_add_norm_rpow_neg_iff [Nontrivial E] {s : ℝ} :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-s)) ν ↔ (Module.finrank ℝ E : ℝ) < s := by
  refine ⟨fun h ↦ ?_, fun hs ↦ integrable_one_add_norm hs⟩
  by_contra hns
  have hs : s ≤ (Module.finrank ℝ E : ℝ) := not_lt.mp hns
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hint : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-d)) (closedBall (0 : E) 1)ᶜ ν := by
    refine ((h.integrableOn.const_mul ((2 : ℝ) ^ d)).mono'
      (by fun_prop : Measurable fun x : E ↦ ‖x‖ ^ (-d)).aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hx1 : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    have h1 : (1 + ‖x‖) ^ (-d) ≤ (1 + ‖x‖) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact (rpow_neg_le_two_rpow_mul_one_add hx1.le (Nat.cast_nonneg _)).trans (by gcongr)
  exact lt_irrefl (-d)
    ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := ν) one_pos).mp hint)

/-- The exact exterior radial integral of `x ↦ ‖x‖ ^ s` over `(closedBall 0 R)ᶜ` for `s < -dim E`
and `0 < R` on a nontrivial finite-dimensional real normed space `E`. -/
theorem integral_norm_rpow_compl_closedBall [Nontrivial E] {s R : ℝ}
    (hs : s < -(Module.finrank ℝ E : ℝ)) (hR : 0 < R) :
    ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂ν =
      (Module.finrank ℝ E : ℝ) * ν.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / -((Module.finrank ℝ E : ℝ) + s)) := by
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let f : ℝ → ℝ := (Ioi R).indicator fun r ↦ r ^ s
  have hconv : ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂ν = ∫ x : E, f ‖x‖ ∂ν := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    congr 1; funext x
    simp [f, Set.indicator, mem_closedBall, dist_zero_right]
  have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
      ((Ioi R).indicator fun r ↦ r ^ ((d : ℝ) - 1 + s)) (Ioi 0) := by
    intro r hr
    by_cases h : R < r
    · simp only [f, indicator_of_mem (show r ∈ Ioi R from h), smul_eq_mul]
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
    · simp [f, h]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      R ^ ((d : ℝ) + s) / -((d : ℝ) + s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt (by linarith) hR]
    have hexp : (d : ℝ) - 1 + s + 1 = (d : ℝ) + s := by ring
    rw [hexp, neg_div, ← div_neg]
  rw [hconv, integral_fun_norm_addHaar ν f, hrad]
  simp only [nsmul_eq_mul, smul_eq_mul]
  simp [d, mul_assoc]

private lemma integral_norm_rpow_annulus_neg_finrank [Nontrivial E] {R : ℝ} (hR : 1 ≤ R) :
    ∫ x in ball (0 : E) R \ ball (0 : E) 1, ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) ∂ν =
      (Module.finrank ℝ E : ℝ) * ν.real (ball (0 : E) 1) * Real.log R := by
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let f : ℝ → ℝ := (Ico 1 R).indicator fun r ↦ r ^ (-(d : ℝ))
  have hconv : ∫ x in ball (0 : E) R \ ball (0 : E) 1, ‖x‖ ^ (-(d : ℝ)) ∂ν =
      ∫ x : E, f ‖x‖ ∂ν := by
    rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball)]
    congr 1; funext x
    simp [f, Set.indicator, mem_ball, dist_zero_right, mem_Ico, and_comm]
  have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r) ((Ico 1 R).indicator fun r ↦ r⁻¹) (Ioi 0) := by
    intro r hr
    by_cases h : r ∈ Ico 1 R
    · simp only [f, indicator_of_mem h, smul_eq_mul]
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
      have : (d : ℝ) - 1 + -(d : ℝ) = -1 := by ring
      rw [this, Real.rpow_neg_one]
    · simp [f, h]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r = Real.log R := by
    have hsub : Ico (1 : ℝ) R ⊆ Ioi 0 := fun r hr ↦ zero_lt_one.trans_le hr.1
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr hsub,
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR), div_one]
  rw [hconv, integral_fun_norm_addHaar ν f, hrad]
  simp only [nsmul_eq_mul, smul_eq_mul]
  simp [mul_assoc]

/-- For `0 < α < dim E` and `α < γ`, the Riesz–polynomial product kernel
`y ↦ ‖x - y‖ ^ (α - dim E) * (1 + ‖y‖) ^ (-γ)` is globally integrable on `E` for every `x : E`. -/
theorem integrable_riesz_mul_one_add_norm_rpow_neg {α γ : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hαγ : α < γ) (x : E) :
    Integrable (fun y : E ↦
      ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-γ)) ν := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα hαd
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set R : ℝ := max 1 (2 * ‖x‖)
  have hRpos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hγpos : 0 < γ := hα.trans hαγ
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ)) ν :=
    (by fun_prop : Measurable fun y : E ↦ ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ)).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) R), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := ν) (s := α - d)
      (by linarith) x (R := R + ‖x‖ + 1)).mono_set (closedBall_subset_ball_add x)).mono'
      hmeas.restrict ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    have hle1 : (1 + ‖y‖) ^ (-γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
    simpa using mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (norm_nonneg (x - y)) _)
  · have htail : IntegrableOn (fun y : E ↦ (2 : ℝ) ^ (d - α) * ‖y‖ ^ (α - d - γ))
        (closedBall (0 : E) R)ᶜ ν :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := ν) hRpos).mpr
        (by linarith)).const_mul _
    refine htail.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hyR : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hy2x : 2 * ‖x‖ < ‖y‖ := (le_max_right _ _).trans_lt hyR
    have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by simpa [norm_sub_rev] using norm_sub_norm_le y x
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact riesz_poly_le_scale_mul_norm_rpow hαd.le hγpos.le zero_lt_two (hRpos.trans hyR) hxy

private lemma integral_riesz_poly_le_const_of_norm_le_two {α γ : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hαγ : α < γ) :
    ∃ C > 0, ∀ x : E, ‖x‖ ≤ 2 →
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-γ) ∂ν ≤ C := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα hαd
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hdpos : 0 < d := hα.trans hαd
  have hγpos : 0 < γ := hα.trans hαγ
  have hγα : 0 < γ - α := by linarith
  have hball_pos : 0 < ν.real (ball (0 : E) 1) := measureReal_ball_pos zero_lt_one
  set C₁ : ℝ := d * ν.real (ball (0 : E) 1) * ((7 : ℝ) ^ α / α)
  set C₂ : ℝ := (2 : ℝ) ^ (d - α) *
    (d * ν.real (ball (0 : E) 1) * ((4 : ℝ) ^ (α - γ) / (γ - α)))
  refine ⟨C₁ + C₂, by positivity, fun x hx ↦ ?_⟩
  have hint := integrable_riesz_mul_one_add_norm_rpow_neg (ν := ν) hα hαd hαγ x
  rw [← integral_add_compl (isClosed_closedBall (x := (0 : E)) (ε := 4)).measurableSet hint]
  refine add_le_add ?_ ?_
  · have hsub : closedBall (0 : E) 4 ⊆ ball x 7 :=
      (closedBall_subset_ball_add x).trans (ball_subset_ball (by linarith))
    have hball_int : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (α - d)) (ball x 7) ν :=
      TauCeti.integrableOn_norm_sub_rpow_ball (by linarith) x
    calc ∫ y in closedBall (0 : E) 4, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν
        ≤ ∫ y in closedBall (0 : E) 4, ‖x - y‖ ^ (α - d) ∂ν := by
          refine setIntegral_mono_on hint.integrableOn (hball_int.mono_set hsub)
            isClosed_closedBall.measurableSet fun y _ ↦ ?_
          have hle1 : (1 + ‖y‖) ^ (-γ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
          simpa using mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (norm_nonneg (x - y)) _)
      _ ≤ ∫ y in ball x 7, ‖x - y‖ ^ (α - d) ∂ν :=
          setIntegral_mono_set hball_int
            (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
      _ = C₁ := by
          rw [TauCeti.integral_norm_sub_rpow_ball (by linarith) (by positivity) x]
          have : d + (α - d) = α := by ring
          simp only [C₁, d, this]
  · have htail_int : IntegrableOn (fun y : E ↦ (2 : ℝ) ^ (d - α) * ‖y‖ ^ (α - d - γ))
        (closedBall (0 : E) 4)ᶜ ν :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := ν) (by norm_num)).mpr
        (by linarith)).const_mul _
    calc ∫ y in (closedBall (0 : E) 4)ᶜ, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν
        ≤ ∫ y in (closedBall (0 : E) 4)ᶜ, (2 : ℝ) ^ (d - α) * ‖y‖ ^ (α - d - γ) ∂ν := by
          refine setIntegral_mono_on hint.integrableOn htail_int
            isClosed_closedBall.measurableSet.compl fun y hy ↦ ?_
          have hy4 : 4 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
          have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
            have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by simpa [norm_sub_rev] using norm_sub_norm_le y x
            linarith
          exact riesz_poly_le_scale_mul_norm_rpow hαd.le hγpos.le zero_lt_two (by linarith) hxy
      _ = C₂ := by
          rw [integral_const_mul, integral_norm_rpow_compl_closedBall (by linarith) (by norm_num)]
          have h1 : d + (α - d - γ) = α - γ := by ring
          simp only [C₂, d, h1, neg_sub]

private lemma integral_riesz_poly_le_inner_add_rpow {α γ : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hαγ : α < γ) :
    ∃ C > 0, ∀ x : E, 2 < ‖x‖ →
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-γ) ∂ν ≤
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - α) * ‖x‖ ^ (α - (Module.finrank ℝ E : ℝ)) *
          (∫ y in ball (0 : E) (‖x‖ / 2), (1 + ‖y‖) ^ (-γ) ∂ν) +
        C * ‖x‖ ^ (α - γ) := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα hαd
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hdpos : 0 < d := hα.trans hαd
  have hγpos : 0 < γ := hα.trans hαγ
  have hγα : 0 < γ - α := by linarith
  have hball_pos : 0 < ν.real (ball (0 : E) 1) := measureReal_ball_pos zero_lt_one
  set C₂ : ℝ := (2 : ℝ) ^ (γ - α) * (d * ν.real (ball (0 : E) 1) / α)
  set C₃ : ℝ := (3 : ℝ) ^ (d - α) * (2 : ℝ) ^ (γ - α) *
    (d * ν.real (ball (0 : E) 1) / (γ - α))
  refine ⟨C₂ + C₃, by positivity, fun x hx ↦ ?_⟩
  set R : ℝ := ‖x‖
  have hRpos : 0 < R := by linarith
  have hR2pos : 0 < R / 2 := by positivity
  set A₁ : Set E := closedBall (0 : E) (R / 2)
  set A₂ : Set E := ball x (R / 2)
  have hA₁m : MeasurableSet A₁ := isClosed_closedBall.measurableSet
  have hA₂m : MeasurableSet A₂ := measurableSet_ball
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_closedBall, dist_zero_right] at hy₁
    rw [mem_ball, dist_eq_norm] at hy₂
    have htri : R ≤ ‖y‖ + ‖y - x‖ := by
      simpa [R, norm_sub_rev] using norm_le_norm_add_norm_sub' x y
    linarith
  have hint := integrable_riesz_mul_one_add_norm_rpow_neg (ν := ν) hα hαd hαγ x
  rw [← integral_add_compl (hA₁m.union hA₂m) hint,
    setIntegral_union hdisj hA₂m hint.integrableOn hint.integrableOn,
    add_assoc, add_mul]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · have hw_int : IntegrableOn (fun y : E ↦ (1 + ‖y‖) ^ (-γ)) A₁ ν :=
      integrableOn_one_add_norm_rpow_closedBall
    calc ∫ y in A₁, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν
        ≤ ∫ y in A₁, ((2 : ℝ) ^ (d - α) * R ^ (α - d)) * (1 + ‖y‖) ^ (-γ) ∂ν := by
          refine setIntegral_mono_on hint.integrableOn (hw_int.const_mul _) hA₁m fun y hy ↦ ?_
          rw [mem_closedBall, dist_zero_right] at hy
          have hxy : R / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
          have h1 : ‖x - y‖ ^ (α - d) ≤ (R / 2) ^ (α - d) :=
            Real.rpow_le_rpow_of_nonpos hR2pos hxy (by linarith)
          rw [div_pos_rpow hRpos.le zero_lt_two, neg_sub] at h1
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (d - α) * R ^ (α - d) * ∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-γ) ∂ν := by
          rw [integral_const_mul, setIntegral_congr_set (ν.addHaar_closedBall_ae_eq_ball 0 (R / 2))]
  · have hker_int : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (α - d)) A₂ ν :=
      TauCeti.integrableOn_norm_sub_rpow_ball (by linarith) x
    calc ∫ y in A₂, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν
        ≤ ∫ y in A₂, (R / 2) ^ (-γ) * ‖x - y‖ ^ (α - d) ∂ν := by
          refine setIntegral_mono_on hint.integrableOn (hker_int.const_mul _) hA₂m fun y hy ↦ ?_
          rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
          have hyR : R / 2 ≤ ‖y‖ := by
            have htri : R - ‖x - y‖ ≤ ‖y‖ := by simpa [R] using norm_sub_norm_le x (x - y)
            linarith
          have h1 : (1 + ‖y‖) ^ (-γ) ≤ (R / 2) ^ (-γ) :=
            Real.rpow_le_rpow_of_nonpos hR2pos (by linarith) (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (R / 2) ^ (-γ) * (d * ν.real (ball (0 : E) 1) * ((R / 2) ^ α / α)) := by
          rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball (by linarith) hR2pos.le x]
          have : d + (α - d) = α := by ring
          simp only [d, this]
      _ = C₂ * R ^ (α - γ) := by
          have hpow : (R / 2) ^ (-γ) * (R / 2) ^ α = (2 : ℝ) ^ (γ - α) * R ^ (α - γ) := by
            rw [← Real.rpow_add hR2pos, show -γ + α = α - γ by ring,
              div_pos_rpow hRpos.le zero_lt_two, neg_sub]
          simp only [C₂]
          calc (R / 2) ^ (-γ) * (d * ν.real (ball (0 : E) 1) * ((R / 2) ^ α / α))
              = (d * ν.real (ball (0 : E) 1) / α) * ((R / 2) ^ (-γ) * (R / 2) ^ α) := by ring
            _ = _ := by rw [hpow]; ring
  · have hsub : (A₁ ∪ A₂)ᶜ ⊆ A₁ᶜ := compl_subset_compl.mpr subset_union_left
    have htail_int : IntegrableOn (fun y : E ↦ (3 : ℝ) ^ (d - α) * ‖y‖ ^ (α - d - γ)) A₁ᶜ ν :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := ν) hR2pos).mpr
        (by linarith)).const_mul _
    calc ∫ y in (A₁ ∪ A₂)ᶜ, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν
        ≤ ∫ y in (A₁ ∪ A₂)ᶜ, (3 : ℝ) ^ (d - α) * ‖y‖ ^ (α - d - γ) ∂ν := by
          refine setIntegral_mono_on hint.integrableOn (htail_int.mono_set hsub)
            (hA₁m.union hA₂m).compl fun y hy ↦ ?_
          have hy₁ : R / 2 < ‖y‖ := by
            have : y ∉ A₁ := fun h ↦ hy (Or.inl h)
            simpa [A₁, mem_closedBall, dist_zero_right] using this
          have hy₂ : R / 2 ≤ ‖x - y‖ := by
            have : y ∉ A₂ := fun h ↦ hy (Or.inr h)
            simpa [A₂, mem_ball, dist_eq_norm, norm_sub_rev] using this
          have hxy : ‖y‖ / 3 ≤ ‖x - y‖ := by
            have htri : ‖y‖ ≤ R + ‖x - y‖ := by simpa [R] using norm_sub_le x (x - y)
            linarith
          exact riesz_poly_le_scale_mul_norm_rpow hαd.le hγpos.le (by norm_num)
            (hR2pos.trans hy₁) hxy
      _ ≤ ∫ y in A₁ᶜ, (3 : ℝ) ^ (d - α) * ‖y‖ ^ (α - d - γ) ∂ν :=
          setIntegral_mono_set htail_int
            (ae_of_all _ fun y ↦ by positivity) hsub.eventuallySubset
      _ = C₃ * R ^ (α - γ) := by
          rw [integral_const_mul, integral_norm_rpow_compl_closedBall (by linarith) hR2pos]
          have h1 : d + (α - d - γ) = α - γ := by ring
          have h3 : (R / 2) ^ (α - γ) = (2 : ℝ) ^ (γ - α) * R ^ (α - γ) := by
            rw [div_pos_rpow hRpos.le zero_lt_two, neg_sub]
          simp only [C₃, d, h1, neg_sub, h3]
          ring

/-- **Subcritical Riesz–polynomial convolution bound** (`α < γ < dim E`):
there exists `C > 0` such that
`∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν ≤ C * (1 + ‖x‖) ^ (α - γ)` for all `x : E`. -/
theorem exists_riesz_poly_conv_le_of_lt {α γ : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hαγ : α < γ)
    (hγd : γ < (Module.finrank ℝ E : ℝ)) :
    ∃ C > 0, ∀ x : E,
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-γ) ∂ν ≤
        C * (1 + ‖x‖) ^ (α - γ) := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα hαd
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hball_pos : 0 < ν.real (ball (0 : E) 1) := measureReal_ball_pos zero_lt_one
  obtain ⟨C_sm, hC_sm, hsm⟩ := integral_riesz_poly_le_const_of_norm_le_two (ν := ν) hα hαd hαγ
  obtain ⟨C_out, hC_out, hout⟩ := integral_riesz_poly_le_inner_add_rpow (ν := ν) hα hαd hαγ
  set C_in : ℝ := (2 : ℝ) ^ (d - α) * (d * ν.real (ball (0 : E) 1) *
    ((2 : ℝ) ^ (γ - d) / (d - γ)))
  set C : ℝ := max (C_sm * (3 : ℝ) ^ (γ - α)) ((C_in + C_out) * (2 : ℝ) ^ (γ - α))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · have hle := const_le_mul_one_add_rpow_of_le_two hC_sm.le (norm_nonneg x) hx
      (show 0 ≤ γ - α by linarith)
    rw [neg_sub] at hle
    exact (hsm x hx).trans <| hle.trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hx
    set R : ℝ := ‖x‖
    have hRpos : 0 < R := by linarith
    have hinner : ∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-γ) ∂ν ≤
        d * ν.real (ball (0 : E) 1) * ((R / 2) ^ (d - γ) / (d - γ)) := by
      have hw_int : IntegrableOn (fun y : E ↦ (1 + ‖y‖) ^ (-γ)) (ball (0 : E) (R / 2)) ν :=
        integrableOn_one_add_norm_rpow_closedBall.mono_set ball_subset_closedBall
      calc ∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-γ) ∂ν
          ≤ ∫ y in ball (0 : E) (R / 2), ‖y‖ ^ (-γ) ∂ν := by
            refine setIntegral_mono_ae hw_int (TauCeti.integrableOn_norm_rpow_ball (by linarith)) ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := ν) (0 : E))] with y hy
            exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) (by linarith) (by linarith)
        _ = d * ν.real (ball (0 : E) 1) * ((R / 2) ^ (d - γ) / (d - γ)) := by
            rw [TauCeti.integral_norm_rpow_ball (by linarith) (by positivity)]
            simp only [d, ← sub_eq_add_neg]
    have hterm1 : (2 : ℝ) ^ (d - α) * R ^ (α - d) *
        (∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-γ) ∂ν) ≤ C_in * R ^ (α - γ) := by
      have hpow : R ^ (α - d) * R ^ (d - γ) = R ^ (α - γ) := by
        rw [← Real.rpow_add hRpos]; congr 1; ring
      have heq : (2 : ℝ) ^ (d - α) * R ^ (α - d) *
          (d * ν.real (ball (0 : E) 1) * ((R / 2) ^ (d - γ) / (d - γ))) = C_in * R ^ (α - γ) := by
        simp only [C_in]
        rw [div_pos_rpow hRpos.le zero_lt_two, neg_sub, ← hpow]; ring
      exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq heq
    have hrpow : R ^ (α - γ) ≤ (2 : ℝ) ^ (γ - α) * (1 + R) ^ (α - γ) := by
      simpa [neg_sub] using rpow_neg_le_two_rpow_mul_one_add (r := R) (s := γ - α)
        (by linarith) (by linarith)
    calc ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν
        ≤ (C_in + C_out) * R ^ (α - γ) := (hout x hx).trans (by linarith)
      _ ≤ ((C_in + C_out) * (2 : ℝ) ^ (γ - α)) * (1 + R) ^ (α - γ) := by rw [mul_assoc]; gcongr
      _ ≤ C * (1 + R) ^ (α - γ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Critical Riesz–polynomial convolution bound** (`γ = dim E`), in `1 + log (1 + ‖x‖)` form:
there exists `C > 0` such that
`∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-d) ∂ν ≤ C * (1 + ‖x‖) ^ (α - d) * (1 + log (1 + ‖x‖))`
for all `x : E`. -/
theorem exists_riesz_poly_conv_le_of_eq {α : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) :
    ∃ C > 0, ∀ x : E,
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) *
          (1 + ‖y‖) ^ (-(Module.finrank ℝ E : ℝ)) ∂ν ≤
        C * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + Real.log (1 + ‖x‖)) := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα hαd
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hball_pos : 0 < ν.real (ball (0 : E) 1) := measureReal_ball_pos zero_lt_one
  obtain ⟨C_sm, hC_sm, hsm⟩ := integral_riesz_poly_le_const_of_norm_le_two (ν := ν) hα hαd hαd
  obtain ⟨C_out, hC_out, hout⟩ := integral_riesz_poly_le_inner_add_rpow (ν := ν) hα hαd hαd
  set C_in : ℝ := (2 : ℝ) ^ (d - α) * (d * ν.real (ball (0 : E) 1))
  set C : ℝ := max (C_sm * (3 : ℝ) ^ (d - α)) ((C_in + C_out) * (2 : ℝ) ^ (d - α))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x ↦ ?_⟩
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
  have hlog_ge1 : 1 ≤ 1 + Real.log (1 + ‖x‖) := by linarith
  by_cases hx : ‖x‖ ≤ 2
  · have hle := const_le_mul_one_add_rpow_of_le_two hC_sm.le (norm_nonneg x) hx
      (show 0 ≤ d - α by linarith)
    rw [neg_sub] at hle
    calc ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-d) ∂ν
        ≤ C_sm * (3 : ℝ) ^ (d - α) * (1 + ‖x‖) ^ (α - d) := (hsm x hx).trans hle
      _ ≤ C_sm * (3 : ℝ) ^ (d - α) * (1 + ‖x‖) ^ (α - d) * (1 + Real.log (1 + ‖x‖)) := by
          simpa using mul_le_mul_of_nonneg_left hlog_ge1
            (by positivity : 0 ≤ C_sm * (3 : ℝ) ^ (d - α) * (1 + ‖x‖) ^ (α - d))
      _ ≤ C * (1 + ‖x‖) ^ (α - d) * (1 + Real.log (1 + ‖x‖)) := by gcongr; exact le_max_left _ _
  · push Not at hx
    set R : ℝ := ‖x‖
    have hR2ge1 : 1 ≤ R / 2 := by linarith
    have hinner : ∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-d) ∂ν ≤
        d * ν.real (ball (0 : E) 1) * (1 + Real.log (1 + R)) := by
      have hw_int : IntegrableOn (fun y : E ↦ (1 + ‖y‖) ^ (-d)) (ball (0 : E) (R / 2)) ν :=
        integrableOn_one_add_norm_rpow_closedBall.mono_set ball_subset_closedBall
      have hsub1 : ball (0 : E) 1 ⊆ ball (0 : E) (R / 2) := ball_subset_ball hR2ge1
      rw [← union_sdiff_cancel hsub1, setIntegral_union disjoint_sdiff_self_right
        (measurableSet_ball.diff measurableSet_ball)
        (hw_int.mono_set hsub1) (hw_int.mono_set sdiff_subset)]
      have hpart1 : ∫ y in ball (0 : E) 1, (1 + ‖y‖) ^ (-d) ∂ν ≤ ν.real (ball (0 : E) 1) := by
        calc ∫ y in ball (0 : E) 1, (1 + ‖y‖) ^ (-d) ∂ν
            ≤ ∫ _ in ball (0 : E) 1, (1 : ℝ) ∂ν :=
              setIntegral_mono_on (hw_int.mono_set hsub1)
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun y _ ↦
                  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
          _ = ν.real (ball (0 : E) 1) := by simp
      have hpart2 : ∫ y in ball (0 : E) (R / 2) \ ball (0 : E) 1, (1 + ‖y‖) ^ (-d) ∂ν ≤
          d * ν.real (ball (0 : E) 1) * Real.log (1 + R) := by
        have hann_int : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-d))
            (ball (0 : E) (R / 2) \ ball (0 : E) 1) ν := by
          refine (integrableOn_const (C := (1 : ℝ))
            (hs := (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne)).mono'
            (by fun_prop : Measurable fun y : E ↦ ‖y‖ ^ (-d)).aestronglyMeasurable.restrict ?_
          filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
          have hy1 : 1 ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
        calc ∫ y in ball (0 : E) (R / 2) \ ball (0 : E) 1, (1 + ‖y‖) ^ (-d) ∂ν
            ≤ ∫ y in ball (0 : E) (R / 2) \ ball (0 : E) 1, ‖y‖ ^ (-d) ∂ν := by
              refine setIntegral_mono_on (hw_int.mono_set sdiff_subset) hann_int
                (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
              have hy1 : 1 ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
              exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
          _ = d * ν.real (ball (0 : E) 1) * Real.log (R / 2) :=
              integral_norm_rpow_annulus_neg_finrank hR2ge1
          _ ≤ d * ν.real (ball (0 : E) 1) * Real.log (1 + R) := by gcongr; linarith
      have h1le : ν.real (ball (0 : E) 1) ≤ d * ν.real (ball (0 : E) 1) := by
        simpa using mul_le_mul_of_nonneg_right hd1 hball_pos.le
      linarith
    have hrpow : R ^ (α - d) ≤ (2 : ℝ) ^ (d - α) * (1 + R) ^ (α - d) := by
      simpa [neg_sub] using rpow_neg_le_two_rpow_mul_one_add (r := R) (s := d - α)
        (by linarith) (by linarith)
    calc ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-d) ∂ν
        ≤ (2 : ℝ) ^ (d - α) * R ^ (α - d) *
            (∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-d) ∂ν) + C_out * R ^ (α - d) := hout x hx
      _ ≤ (2 : ℝ) ^ (d - α) * R ^ (α - d) *
            (d * ν.real (ball (0 : E) 1) * (1 + Real.log (1 + R))) +
          C_out * R ^ (α - d) * (1 + Real.log (1 + R)) := by
          refine add_le_add (by gcongr) ?_
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlog_ge1
            (by positivity : 0 ≤ C_out * R ^ (α - d))
      _ = (C_in + C_out) * R ^ (α - d) * (1 + Real.log (1 + R)) := by simp only [C_in]; ring
      _ ≤ ((C_in + C_out) * (2 : ℝ) ^ (d - α)) * (1 + R) ^ (α - d) * (1 + Real.log (1 + R)) := by
          have hmul : (C_in + C_out) * R ^ (α - d) ≤
              ((C_in + C_out) * (2 : ℝ) ^ (d - α)) * (1 + R) ^ (α - d) := by rw [mul_assoc]; gcongr
          gcongr
      _ ≤ C * (1 + R) ^ (α - d) * (1 + Real.log (1 + R)) := by gcongr; exact le_max_right _ _

/-- **Critical Riesz–polynomial convolution bound** (`γ = dim E`), in `log (2 + ‖x‖)` form:
there exists `C > 0` such that
`∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-d) ∂ν ≤ C * (1 + ‖x‖) ^ (α - d) * log (2 + ‖x‖)`
for all `x : E`. -/
theorem exists_riesz_poly_conv_le_log_two_add_of_eq {α : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) :
    ∃ C > 0, ∀ x : E,
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) *
          (1 + ‖y‖) ^ (-(Module.finrank ℝ E : ℝ)) ∂ν ≤
        C * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) * Real.log (2 + ‖x‖) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_riesz_poly_conv_le_of_eq (ν := ν) hα hαd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ * ((Real.log 2)⁻¹ + 1), by positivity, fun x ↦ ?_⟩
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 + ‖x‖) := by
    rw [inv_mul_eq_div, one_le_div hlog2]
    exact Real.log_le_log zero_lt_two (by linarith [norm_nonneg x])
  have h2 : Real.log (1 + ‖x‖) ≤ Real.log (2 + ‖x‖) :=
    Real.log_le_log (by positivity) (by linarith [norm_nonneg x])
  calc ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) *
        (1 + ‖y‖) ^ (-(Module.finrank ℝ E : ℝ)) ∂ν
      ≤ C₀ * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + Real.log (1 + ‖x‖)) := hbound x
    _ ≤ C₀ * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) *
        (((Real.log 2)⁻¹ + 1) * Real.log (2 + ‖x‖)) := by gcongr; linarith
    _ = C₀ * ((Real.log 2)⁻¹ + 1) * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) *
        Real.log (2 + ‖x‖) := by ring

/-- **Supercritical Riesz–polynomial convolution bound** (`dim E < γ`):
there exists `C > 0` such that
`∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν ≤ C * (1 + ‖x‖) ^ (α - d)` for all `x : E`. -/
theorem exists_riesz_poly_conv_le_of_gt {α γ : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hdγ : (Module.finrank ℝ E : ℝ) < γ) :
    ∃ C > 0, ∀ x : E,
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-γ) ∂ν ≤
        C * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hαγ : α < γ := hαd.trans hdγ
  obtain ⟨C_sm, hC_sm, hsm⟩ := integral_riesz_poly_le_const_of_norm_le_two (ν := ν) hα hαd hαγ
  obtain ⟨C_out, hC_out, hout⟩ := integral_riesz_poly_le_inner_add_rpow (ν := ν) hα hαd hαγ
  have hint_w : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-γ)) ν := integrable_one_add_norm hdγ
  set I_w : ℝ := ∫ y : E, (1 + ‖y‖) ^ (-γ) ∂ν
  have hI_w : 0 ≤ I_w := integral_nonneg fun y ↦ by positivity
  set C_in : ℝ := (2 : ℝ) ^ (d - α) * I_w
  set C : ℝ := max (C_sm * (3 : ℝ) ^ (d - α)) ((C_in + C_out) * (2 : ℝ) ^ (d - α))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · have hle := const_le_mul_one_add_rpow_of_le_two hC_sm.le (norm_nonneg x) hx
      (show 0 ≤ d - α by linarith)
    rw [neg_sub] at hle
    exact (hsm x hx).trans <| hle.trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hx
    set R : ℝ := ‖x‖
    have hinner : ∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-γ) ∂ν ≤ I_w :=
      setIntegral_le_integral hint_w (ae_of_all _ fun y ↦ by positivity)
    have hrpow_cmp : R ^ (α - γ) ≤ R ^ (α - d) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hrpow : R ^ (α - d) ≤ (2 : ℝ) ^ (d - α) * (1 + R) ^ (α - d) := by
      simpa [neg_sub] using rpow_neg_le_two_rpow_mul_one_add (r := R) (s := d - α)
        (by linarith) (by linarith)
    calc ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν
        ≤ (2 : ℝ) ^ (d - α) * R ^ (α - d) *
            (∫ y in ball (0 : E) (R / 2), (1 + ‖y‖) ^ (-γ) ∂ν) + C_out * R ^ (α - γ) := hout x hx
      _ ≤ (2 : ℝ) ^ (d - α) * R ^ (α - d) * I_w + C_out * R ^ (α - d) := by gcongr
      _ = (C_in + C_out) * R ^ (α - d) := by simp only [C_in]; ring
      _ ≤ ((C_in + C_out) * (2 : ℝ) ^ (d - α)) * (1 + R) ^ (α - d) := by rw [mul_assoc]; gcongr
      _ ≤ C * (1 + R) ^ (α - d) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Unified three-regime Riesz–polynomial convolution bound** (Metafune–Spina):
for `0 < α < dim E` and `α < γ`, there exists `C > 0` such that for every `x : E`,
`∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-γ) ∂ν` is bounded by `C * (1 + ‖x‖) ^ (α - γ)` when
`γ < d`, by `C * (1 + ‖x‖) ^ (α - d) * log (2 + ‖x‖)` when `γ = d`, and by
`C * (1 + ‖x‖) ^ (α - d)` when `d < γ`. -/
theorem exists_riesz_poly_conv_le {α γ : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hαγ : α < γ) :
    ∃ C > 0, ∀ x : E,
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-γ) ∂ν ≤
        C * if γ < (Module.finrank ℝ E : ℝ) then (1 + ‖x‖) ^ (α - γ)
            else if γ = (Module.finrank ℝ E : ℝ) then
              (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) * Real.log (2 + ‖x‖)
            else (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) := by
  rcases lt_trichotomy γ (Module.finrank ℝ E : ℝ) with hlt | heq | hgt
  · obtain ⟨C, hC, hbound⟩ := exists_riesz_poly_conv_le_of_lt (ν := ν) hα hαd hαγ hlt
    exact ⟨C, hC, fun x ↦ by simpa [hlt] using hbound x⟩
  · subst heq
    obtain ⟨C, hC, hbound⟩ := exists_riesz_poly_conv_le_log_two_add_of_eq (ν := ν) hα hαd
    exact ⟨C, hC, fun x ↦ by simpa [mul_assoc] using hbound x⟩
  · obtain ⟨C, hC, hbound⟩ := exists_riesz_poly_conv_le_of_gt (ν := ν) hα hαd hgt
    exact ⟨C, hC, fun x ↦ by simpa [not_lt.mpr hgt.le, hgt.ne'] using hbound x⟩

/-- For `0 < α < dim E` and `0 < R`, the Riesz kernel integrated over `ball 0 R` satisfies the
uniform polynomial lower bound `C * (1 + ‖x‖) ^ (α - dim E) ≤ ∫ y in ball 0 R, ‖x - y‖ ^ (α - d) ∂ν`
for a positive constant `C` independent of `x : E`. -/
theorem exists_riesz_ball_integral_ge {α R : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hR : 0 < R) :
    ∃ C > 0, ∀ x : E,
      C * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) ≤
        ∫ y in ball (0 : E) R, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂ν := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα hαd
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set K : ℝ := max 1 R
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKR : R ≤ K := le_max_right _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hball_pos : 0 < ν.real (ball (0 : E) R) := measureReal_ball_pos hR
  refine ⟨ν.real (ball (0 : E) R) * K ^ (α - d), by positivity, fun x ↦ ?_⟩
  have hker_int : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (α - d)) (ball (0 : E) R) ν :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (by linarith) x (R := R + ‖x‖ + 1)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_ball_add x))
  have hconst_int : IntegrableOn (fun _ : E ↦ (K * (1 + ‖x‖)) ^ (α - d)) (ball (0 : E) R) ν :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  calc ν.real (ball (0 : E) R) * K ^ (α - d) * (1 + ‖x‖) ^ (α - d)
      = ν.real (ball (0 : E) R) * (K * (1 + ‖x‖)) ^ (α - d) := by
        rw [Real.mul_rpow hKpos.le (by positivity), mul_assoc]
    _ = ∫ _ in ball (0 : E) R, (K * (1 + ‖x‖)) ^ (α - d) ∂ν := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in ball (0 : E) R, ‖x - y‖ ^ (α - d) ∂ν := by
        refine setIntegral_mono_ae_restrict hconst_int hker_int ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := ν) x))] with y hy hne
        rw [mem_ball, dist_zero_right] at hy
        have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne h.symm)
        have hxy_le : ‖x - y‖ ≤ K * (1 + ‖x‖) := by
          have h1 : ‖x‖ ≤ K * ‖x‖ := le_mul_of_one_le_left (norm_nonneg x) hK1
          linarith [norm_sub_le x y]
        exact Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by linarith)

/-- Any function `g : E → ℝ` dominating a positive multiple of the Riesz integral over a centred
ball `ball 0 R` (`0 < R`) obeys a global polynomial lower bound
`C * (1 + ‖x‖) ^ (α - dim E) ≤ g x`. -/
theorem exists_poly_lower_of_riesz_ball {α R c : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hR : 0 < R) (hc : 0 < c) {g : E → ℝ}
    (hg : ∀ x : E, c * ∫ y in ball (0 : E) R, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂ν ≤ g x) :
    ∃ C > 0, ∀ x : E, C * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) ≤ g x := by
  obtain ⟨C₀, hC₀, hlow⟩ := exists_riesz_ball_integral_ge (ν := ν) hα hαd hR
  refine ⟨c * C₀, mul_pos hc hC₀, fun x ↦ ?_⟩
  calc c * C₀ * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ))
      = c * (C₀ * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ))) := by ring
    _ ≤ c * ∫ y in ball (0 : E) R, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂ν :=
        mul_le_mul_of_nonneg_left (hlow x) hc.le
    _ ≤ g x := hg x

private lemma riesz_self_bound_step {α β M C₀ A p : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hαβ : α < β) (hC₀ : 0 < C₀) (hp : 0 ≤ p)
    {φ : E → ℝ} (hφ_meas : AEStronglyMeasurable φ ν) (hφ_bound : ∀ x : E, 0 ≤ φ x ∧ φ x ≤ M)
    (hφ_self : ∀ x : E,
      φ x ≤ C₀ * ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-β) * φ y ∂ν)
    (hφ_decay : ∀ y : E, φ y ≤ A * (1 + ‖y‖) ^ (-p)) (x : E) :
    φ x ≤ (C₀ * A) *
      ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-(β + p)) ∂ν := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hint_lhs : Integrable (fun y : E ↦ ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * φ y) ν := by
    refine ((integrable_riesz_mul_one_add_norm_rpow_neg (ν := ν) hα hαd hαβ x).const_mul M).mono'
      ?_ (ae_of_all _ fun y ↦ ?_)
    · exact ((by fun_prop : Measurable fun y : E ↦
        ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β)).aestronglyMeasurable).mul hφ_meas
    · have h0 := (hφ_bound y).1
      have hM := (hφ_bound y).2
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * φ y
          ≤ ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * M := by gcongr
        _ = M * (‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β)) := by ring
  have hint_rhs : Integrable (fun y : E ↦
      A * (‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-(β + p)))) ν :=
    (integrable_riesz_mul_one_add_norm_rpow_neg (ν := ν) hα hαd (by linarith) x).const_mul A
  have hmono : ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * φ y ∂ν ≤
      A * ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-(β + p)) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
    have hpow : (1 + ‖y‖) ^ (-β) * (1 + ‖y‖) ^ (-p) = (1 + ‖y‖) ^ (-(β + p)) := by
      rw [← Real.rpow_add (by positivity), neg_add]
    calc ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * φ y
        ≤ ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * (A * (1 + ‖y‖) ^ (-p)) := by
          gcongr; exact hφ_decay y
      _ = A * (‖x - y‖ ^ (α - d) * ((1 + ‖y‖) ^ (-β) * (1 + ‖y‖) ^ (-p))) := by ring
      _ = A * (‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-(β + p))) := by rw [hpow]
  calc φ x ≤ C₀ * ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * φ y ∂ν := hφ_self x
    _ ≤ C₀ * (A * ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-(β + p)) ∂ν) :=
        mul_le_mul_of_nonneg_left hmono hC₀.le
    _ = (C₀ * A) * ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-(β + p)) ∂ν := by ring

private lemma exists_subcritical_iterate_bound {α β M C₀ : ℝ} (hα : 0 < α)
    (hαd : α < (Module.finrank ℝ E : ℝ)) (hαβ : α < β) (hM : 0 ≤ M) (hC₀ : 0 < C₀)
    {φ : E → ℝ} (hφ_meas : AEStronglyMeasurable φ ν) (hφ_bound : ∀ x : E, 0 ≤ φ x ∧ φ x ≤ M)
    (hφ_self : ∀ x : E,
      φ x ≤ C₀ * ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-β) * φ y ∂ν) :
    ∀ k : ℕ, (∀ j < k, β + (j : ℝ) * (β - α) < (Module.finrank ℝ E : ℝ)) →
      ∃ A > 0, ∀ x : E, φ x ≤ A * (1 + ‖x‖) ^ (-((k : ℝ) * (β - α))) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨M + 1, by linarith, fun x ↦ ?_⟩
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one]
    linarith [(hφ_bound x).2]
  | succ k ih =>
    intro hk
    obtain ⟨A, hA, hdec⟩ := ih fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hγlt : β + (k : ℝ) * (β - α) < (Module.finrank ℝ E : ℝ) := hk k (Nat.lt_succ_self k)
    have hαγ : α < β + (k : ℝ) * (β - α) := by
      have : 0 ≤ (k : ℝ) * (β - α) := by positivity
      linarith
    obtain ⟨C₁, hC₁, hconv⟩ := exists_riesz_poly_conv_le_of_lt (ν := ν) hα hαd hαγ hγlt
    refine ⟨C₀ * A * C₁, by positivity, fun x ↦ ?_⟩
    have hstep := riesz_self_bound_step hα hαd hαβ hC₀ (by positivity) hφ_meas hφ_bound
      hφ_self hdec x
    have hexp : α - (β + (k : ℝ) * (β - α)) = -(((k + 1 : ℕ) : ℝ) * (β - α)) := by
      push_cast; ring
    calc φ x ≤ (C₀ * A) *
          ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) *
            (1 + ‖y‖) ^ (-(β + (k : ℝ) * (β - α))) ∂ν := hstep
      _ ≤ (C₀ * A) * (C₁ * (1 + ‖x‖) ^ (α - (β + (k : ℝ) * (β - α)))) := by
          gcongr; exact hconv x
      _ = C₀ * A * C₁ * (1 + ‖x‖) ^ (-(((k + 1 : ℕ) : ℝ) * (β - α))) := by
          rw [hexp]; ring

/-- **Iterated Riesz–polynomial bootstrap with exact critical logarithmic indicator**:
if a bounded measurable function `φ ≥ 0` satisfies the weighted Riesz self-bound
`φ x ≤ C₀ * ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-β) * φ y ∂ν` with `0 < α < dim E` and `α < β`,
then stopping at the first integer `k` with `β + k (β - α) ≥ dim E` yields
`φ x ≤ C * (1 + ‖x‖) ^ (α - d) * (1 + 𝟙_{(d - β)/(β - α) ∈ ℕ} * log (2 + ‖x‖))`. -/
theorem exists_poly_upper_log_indicator_of_riesz_self_bound {α β M C₀ : ℝ}
    (hα : 0 < α) (hαd : α < (Module.finrank ℝ E : ℝ)) (hαβ : α < β)
    (hM : 0 ≤ M) (hC₀ : 0 < C₀) {φ : E → ℝ}
    (hφ_meas : AEStronglyMeasurable φ ν)
    (hφ_bound : ∀ x : E, 0 ≤ φ x ∧ φ x ≤ M)
    (hφ_self : ∀ x : E,
      φ x ≤ C₀ * ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-β) * φ y ∂ν) :
    ∃ C > 0, ∀ x : E,
      φ x ≤ C * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) *
        (1 + Set.indicator (Set.range ((↑) : ℕ → ℝ)) (fun _ ↦ (1 : ℝ))
          (((Module.finrank ℝ E : ℝ) - β) / (β - α)) * Real.log (2 + ‖x‖)) := by
  classical
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hβα : 0 < β - α := by linarith
  have hex : ∃ k : ℕ, d ≤ β + (k : ℝ) * (β - α) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((d - β) / (β - α))
    exact ⟨k, by linarith [(div_lt_iff₀ hβα).mp hk]⟩
  set k₀ : ℕ := Nat.find hex
  have hk₀_ge : d ≤ β + (k₀ : ℝ) * (β - α) := Nat.find_spec hex
  have hk₀_lt : ∀ j < k₀, β + (j : ℝ) * (β - α) < d := fun j hj ↦
    not_le.mp (Nat.find_min hex hj)
  obtain ⟨A, hA, hdec⟩ := exists_subcritical_iterate_bound (ν := ν) hα hαd hαβ hM hC₀
    hφ_meas hφ_bound hφ_self k₀ hk₀_lt
  rcases eq_or_lt_of_le hk₀_ge with heq | hgt
  · have hmem : (d - β) / (β - α) ∈ Set.range ((↑) : ℕ → ℝ) :=
      ⟨k₀, by rw [eq_div_iff hβα.ne']; linarith⟩
    obtain ⟨C₁, hC₁, hconv⟩ := exists_riesz_poly_conv_le_log_two_add_of_eq (ν := ν) hα hαd
    refine ⟨C₀ * A * C₁, by positivity, fun x ↦ ?_⟩
    have hstep := riesz_self_bound_step hα hαd hαβ hC₀ (by positivity) hφ_meas hφ_bound
      hφ_self hdec x
    rw [← heq] at hstep
    rw [Set.indicator_of_mem hmem, one_mul]
    calc φ x ≤ (C₀ * A) * ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-d) ∂ν := hstep
      _ ≤ (C₀ * A) * (C₁ * (1 + ‖x‖) ^ (α - d) * Real.log (2 + ‖x‖)) := by
          gcongr; exact hconv x
      _ = (C₀ * A * C₁) * (1 + ‖x‖) ^ (α - d) * Real.log (2 + ‖x‖) := by ring
      _ ≤ (C₀ * A * C₁) * (1 + ‖x‖) ^ (α - d) * (1 + Real.log (2 + ‖x‖)) := by gcongr; linarith
  · obtain ⟨C₁, hC₁, hconv⟩ := exists_riesz_poly_conv_le_of_gt (ν := ν) hα hαd hgt
    refine ⟨C₀ * A * C₁, by positivity, fun x ↦ ?_⟩
    have hstep := riesz_self_bound_step hα hαd hαβ hC₀ (by positivity) hφ_meas hφ_bound
      hφ_self hdec x
    have hind_nonneg : 0 ≤ Set.indicator (Set.range ((↑) : ℕ → ℝ)) (fun _ ↦ (1 : ℝ))
        ((d - β) / (β - α)) * Real.log (2 + ‖x‖) :=
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (Real.log_nonneg (by linarith [norm_nonneg x]))
    calc φ x ≤ (C₀ * A) *
          ∫ y, ‖x - y‖ ^ (α - d) * (1 + ‖y‖) ^ (-(β + (k₀ : ℝ) * (β - α))) ∂ν := hstep
      _ ≤ (C₀ * A) * (C₁ * (1 + ‖x‖) ^ (α - d)) := by gcongr; exact hconv x
      _ = (C₀ * A * C₁) * (1 + ‖x‖) ^ (α - d) * 1 := by ring
      _ ≤ (C₀ * A * C₁) * (1 + ‖x‖) ^ (α - d) *
            (1 + Set.indicator (Set.range ((↑) : ℕ → ℝ)) (fun _ ↦ (1 : ℝ))
              ((d - β) / (β - α)) * Real.log (2 + ‖x‖)) := by gcongr; linarith

/-- **Unconditional log-free Riesz–polynomial bootstrap**:
under the same hypotheses as `exists_poly_upper_log_indicator_of_riesz_self_bound`, one additional
supercritical iteration absorbs any critical logarithmic factor via
`log (2 + ‖y‖) ≤ C_ε (1 + ‖y‖) ^ ε` (`ε = (β - α) / 2`), yielding the sharp unconditional decay
bound `φ x ≤ C * (1 + ‖x‖) ^ (α - dim E)`. -/
theorem exists_poly_upper_of_riesz_self_bound {α β M C₀ : ℝ}
    (hα : 0 < α) (hαd : α < (Module.finrank ℝ E : ℝ)) (hαβ : α < β)
    (hM : 0 ≤ M) (hC₀ : 0 < C₀) {φ : E → ℝ}
    (hφ_meas : AEStronglyMeasurable φ ν)
    (hφ_bound : ∀ x : E, 0 ≤ φ x ∧ φ x ≤ M)
    (hφ_self : ∀ x : E,
      φ x ≤ C₀ * ∫ y, ‖x - y‖ ^ (α - (Module.finrank ℝ E : ℝ)) * (1 + ‖y‖) ^ (-β) * φ y ∂ν) :
    ∃ C > 0, ∀ x : E, φ x ≤ C * (1 + ‖x‖) ^ (α - (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨C₁, hC₁, hlog_bound⟩ := exists_poly_upper_log_indicator_of_riesz_self_bound (ν := ν)
    hα hαd hαβ hM hC₀ hφ_meas hφ_bound hφ_self
  set ε : ℝ := min ((β - α) / 2) (d - α)
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hεle1 : ε ≤ (β - α) / 2 := min_le_left _ _
  have hεle2 : ε ≤ d - α := min_le_right _ _
  set A : ℝ := C₁ * (2 + ε⁻¹)
  have hApos : 0 < A := by positivity
  have hdec : ∀ y : E, φ y ≤ A * (1 + ‖y‖) ^ (-(d - α - ε)) := by
    intro y
    have hypos : 0 < 1 + ‖y‖ := by positivity
    have hlog2 : Real.log (2 + ‖y‖) ≤ 1 + Real.log (1 + ‖y‖) := by
      have h1 : Real.log (2 + ‖y‖) ≤ Real.log (2 * (1 + ‖y‖)) :=
        Real.log_le_log (by positivity) (by linarith [norm_nonneg y])
      rw [Real.log_mul two_ne_zero hypos.ne'] at h1
      linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hlog_rpow : Real.log (1 + ‖y‖) ≤ ε⁻¹ * (1 + ‖y‖) ^ ε := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hypos ε)
      rw [Real.log_rpow hypos] at hsub
      rw [inv_mul_eq_div, le_div_iff₀' hεpos]; linarith
    have h1_le_rpow : 1 ≤ (1 + ‖y‖) ^ ε := Real.one_le_rpow (by linarith [norm_nonneg y]) hεpos.le
    have hind_le1 : Set.indicator (Set.range ((↑) : ℕ → ℝ)) (fun _ ↦ (1 : ℝ))
        ((d - β) / (β - α)) ≤ 1 := by
      by_cases hmem : (d - β) / (β - α) ∈ Set.range ((↑) : ℕ → ℝ)
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]; norm_num
    have hfactor : 1 + Set.indicator (Set.range ((↑) : ℕ → ℝ)) (fun _ ↦ (1 : ℝ))
        ((d - β) / (β - α)) * Real.log (2 + ‖y‖) ≤ (2 + ε⁻¹) * (1 + ‖y‖) ^ ε := by
      have hlog_nonneg : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
      have h1 : 1 + Set.indicator (Set.range ((↑) : ℕ → ℝ)) (fun _ ↦ (1 : ℝ))
          ((d - β) / (β - α)) * Real.log (2 + ‖y‖) ≤ 1 + 1 * Real.log (2 + ‖y‖) := by gcongr
      linarith
    calc φ y ≤ C₁ * (1 + ‖y‖) ^ (α - d) * ((2 + ε⁻¹) * (1 + ‖y‖) ^ ε) :=
          (hlog_bound y).trans (by gcongr)
      _ = A * ((1 + ‖y‖) ^ (α - d) * (1 + ‖y‖) ^ ε) := by simp only [A]; ring
      _ = A * (1 + ‖y‖) ^ (-(d - α - ε)) := by rw [← Real.rpow_add hypos]; congr 2; ring
  obtain ⟨C₂, hC₂, hconv⟩ := exists_riesz_poly_conv_le_of_gt (ν := ν) hα hαd
    (by linarith : d < β + (d - α - ε))
  refine ⟨C₀ * A * C₂, by positivity, fun x ↦ ?_⟩
  have hstep := riesz_self_bound_step hα hαd hαβ hC₀ (by linarith) hφ_meas hφ_bound hφ_self hdec x
  calc φ x ≤ (C₀ * A) * (C₂ * (1 + ‖x‖) ^ (α - d)) := hstep.trans (by gcongr; exact hconv x)
    _ = C₀ * A * C₂ * (1 + ‖x‖) ^ (α - d) := by ring

end RieszConvolution

section RealWitnesses

/-- Positive integrability witness on `ℝ` (`dim ℝ = 1`): `(1 + ‖x‖) ^ (-2)` is Lebesgue
integrable. -/
theorem integrable_one_add_norm_rpow_neg_two_real :
    Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-2 : ℝ)) volume := by
  simpa using (integrable_one_add_norm_rpow_neg_iff (E := ℝ) (ν := volume) (s := 2)).mpr (by simp)

/-- Borderline non-integrability witness on `ℝ` (`dim ℝ = 1`): `(1 + ‖x‖) ^ (-1)` fails to be
Lebesgue integrable, showing the sharpness of `dim E < s`. -/
theorem not_integrable_one_add_norm_rpow_neg_one_real :
    ¬ Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-1 : ℝ)) volume := by
  simpa using (integrable_one_add_norm_rpow_neg_iff (E := ℝ) (ν := volume) (s := 1)).not.mpr
    (by simp)

/-- Concrete Riesz–polynomial integrability witness on `ℝ` (`dim ℝ = 1`, `α = 1/2`, `γ = 1`). -/
theorem integrable_riesz_half_mul_one_add_norm_rpow_neg_one_real (x : ℝ) :
    Integrable (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - 1) * (1 + ‖y‖) ^ (-1 : ℝ)) volume := by
  simpa using integrable_riesz_mul_one_add_norm_rpow_neg (E := ℝ) (ν := volume)
    (α := 1 / 2) (γ := 1) (by norm_num) (by simp; norm_num) (by norm_num) x

end RealWitnesses

end MeasureTheory
