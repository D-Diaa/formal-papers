module

public import PaperLib.Analysis.FractionalSobolev.Embedding

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Singular Norm-Weighted Power Integrability and Fractional Sobolev `L^m` Embedding

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E` and
fractional order `s`, this module develops the local/exterior integrability of singular radial
power weights `x ↦ ‖x‖ ^ (-b)` and the singular weighted power `L^m` embedding on
`PaperLib.RealFracSobolev E s`:

1. **Singular power local and exterior integrability, plus global non-integrability witnesses**:
   local integrability of `x ↦ ‖x‖ ^ (-α)` on `Metric.ball 0 R` for `α < N` (and `L^p` ball
   membership when `b * p < N`), exterior integrability on `(Metric.ball 0 R)ᶜ` for `N < α`
   (and `L^p` exterior membership when `N < b * p`), together with global failure of integrability
   on any nontrivial finite-dimensional space `E` (and concretely on `EuclideanSpace ℝ (Fin 2)`)
   for every real exponent and failure of `L^m(E)` membership at zero power `q = 0` for every
   `0 < m < ∞`.
2. **Singular weighted power `L^m` embedding**:
   splitting estimates across `Metric.ball 0 1` and `(Metric.ball 0 1)ᶜ`
   (`eLpNorm_le_add_restrict_ball_compl`), weighted Hölder bounds
   (`eLpNorm_abs_rpow_mul_weight_restrict_le`), and for `0 < s`, `2 * s < N`, `0 < b`, `0 < q`, and
   `2 * N / (N * q + 2 * b) < m < critExp E s * N / (N * q + critExp E s * b)`, membership
   `x ↦ |w x| ^ q * ‖x‖ ^ (-b) ∈ L^m(E)` for every `w : RealFracSobolev E s` with uniform norm bound
   `(eLpNorm (fun x ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) volume).toReal ≤ C * ‖w‖ ^ q`.

## Main declarations

* `TauCeti.RealFracSobolev.integrableOn_norm_neg_rpow_ball`,
  `TauCeti.RealFracSobolev.memLp_norm_neg_rpow_ball`,
  `TauCeti.RealFracSobolev.integrableOn_norm_neg_rpow_compl_ball`,
  `TauCeti.RealFracSobolev.memLp_norm_neg_rpow_compl_ball`,
  `TauCeti.RealFracSobolev.not_integrable_norm_neg_rpow`,
  `TauCeti.RealFracSobolev.not_integrable_norm_neg_rpow_fin2`,
  `TauCeti.RealFracSobolev.not_memLp_zero_rpow_mul_norm_neg_rpow`:
  local/exterior singular power integrability and sharpness witnesses.
* `TauCeti.RealFracSobolev.eLpNorm_le_add_restrict_ball_compl`,
  `TauCeti.RealFracSobolev.eLpNorm_abs_rpow_mul_weight_restrict_le`,
  `TauCeti.RealFracSobolev.exists_eLpNorm_abs_rpow_mul_norm_neg_rpow_le`,
  `TauCeti.RealFracSobolev.memLp_abs_rpow_mul_norm_neg_rpow`:
  ball/exterior `L^m` splitting, weighted Hölder bound, singular weighted power `L^m` embedding,
  and uniform `‖w‖ ^ q` norm bound.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Singular Power Integrability and Sharpness Witnesses -/

section SingularPowerIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The singular kernel `x ↦ ‖x‖ ^ (-α)` is integrable on `Metric.ball 0 R` whenever
`α < dim E`. -/
theorem integrableOn_norm_neg_rpow_ball {R α : ℝ} (hαN : α < Module.finrank ℝ E) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ (-α)) (ball (0 : E) R) volume :=
  TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := -α) (by linarith)

/-- The singular kernel `x ↦ ‖x‖ ^ (-b)` belongs to `L^p(Metric.ball 0 R)` whenever `0 < p` and
`b * p < dim E`. -/
theorem memLp_norm_neg_rpow_ball {R b p : ℝ} (hp : 0 < p) (hbp : b * p < Module.finrank ℝ E) :
    MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal p) (volume.restrict (ball (0 : E) R)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [← integrable_norm_rpow_iff (measurable_norm.pow_const (-b)).aestronglyMeasurable hp0
    ENNReal.ofReal_ne_top]
  have heq : (fun x : E ↦ ‖‖x‖ ^ (-b)‖ ^ (ENNReal.ofReal p).toReal) =
      fun x : E ↦ ‖x‖ ^ (-(b * p)) := by
    ext x
    rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      ← Real.rpow_mul (norm_nonneg x), neg_mul]
  rw [heq]
  exact integrableOn_norm_neg_rpow_ball hbp

/-- On a nontrivial finite-dimensional space `E`, `x ↦ ‖x‖ ^ (-α)` is integrable on
`(Metric.ball 0 R)ᶜ` for `0 < R` and `dim E < α`. -/
theorem integrableOn_norm_neg_rpow_compl_ball [Nontrivial E] {R α : ℝ} (hR : 0 < R)
    (hNα : (Module.finrank ℝ E : ℝ) < α) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ (-α)) (ball (0 : E) R)ᶜ volume := by
  have hint_closed : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-α)) (closedBall (0 : E) R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).mpr (by linarith)
  exact hint_closed.congr_set_ae (volume.addHaar_closedBall_ae_eq_ball (0 : E) R).compl.symm

/-- On a nontrivial finite-dimensional space `E`, `x ↦ ‖x‖ ^ (-b)` belongs to
`L^p((Metric.ball 0 R)ᶜ)` for `0 < R`, `0 < p`, and `dim E < b * p`. -/
theorem memLp_norm_neg_rpow_compl_ball [Nontrivial E] {R b p : ℝ} (hR : 0 < R) (hp : 0 < p)
    (hbp : (Module.finrank ℝ E : ℝ) < b * p) :
    MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal p) (volume.restrict (ball (0 : E) R)ᶜ) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [← integrable_norm_rpow_iff (measurable_norm.pow_const (-b)).aestronglyMeasurable hp0
    ENNReal.ofReal_ne_top]
  have heq : (fun x : E ↦ ‖‖x‖ ^ (-b)‖ ^ (ENNReal.ofReal p).toReal) =
      fun x : E ↦ ‖x‖ ^ (-(b * p)) := by
    ext x
    rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      ← Real.rpow_mul (norm_nonneg x), neg_mul]
  rw [heq]
  exact integrableOn_norm_neg_rpow_compl_ball hR hbp

/-- Global non-integrability of `x ↦ ‖x‖ ^ (-α)` on any nontrivial finite-dimensional space `E`
for every real exponent `α`. -/
theorem not_integrable_norm_neg_rpow [Nontrivial E] (α : ℝ) :
    ¬ Integrable (fun x : E ↦ ‖x‖ ^ (-α)) volume := by
  intro hint
  rcases le_or_gt (Module.finrank ℝ E : ℝ) α with hle | hlt
  · have hball := hint.integrableOn (s := ball (0 : E) 1)
    rw [TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) zero_lt_one] at hball
    linarith
  · have hcompl := hint.integrableOn (s := (closedBall (0 : E) 1)ᶜ)
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) zero_lt_one] at hcompl
    linarith

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the singular weight `x ↦ ‖x‖ ^ (-b)` is not
globally integrable on `ℝ²` for any `b : ℝ`. -/
theorem not_integrable_norm_neg_rpow_fin2 (b : ℝ) :
    ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-b)) volume :=
  not_integrable_norm_neg_rpow b

/-- Sharpness witness at `q = 0`: on any nontrivial space `E`, for every `u : E → ℝ`, `b : ℝ`, and
`0 < m`, `x ↦ |u x| ^ (0 : ℝ) * ‖x‖ ^ (-b) = ‖x‖ ^ (-b)` does not belong to `L^m(E)`. -/
theorem not_memLp_zero_rpow_mul_norm_neg_rpow [Nontrivial E] (u : E → ℝ) (b : ℝ) {m : ℝ}
    (hm : 0 < m) :
    ¬ MemLp (fun x : E ↦ |u x| ^ (0 : ℝ) * ‖x‖ ^ (-b)) (ENNReal.ofReal m) (volume : Measure E) := by
  intro hmem
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hint := hmem.integrable_norm_rpow hm0 ENNReal.ofReal_ne_top
  have heq : (fun x : E ↦ ‖|u x| ^ (0 : ℝ) * ‖x‖ ^ (-b)‖ ^ (ENNReal.ofReal m).toReal) =
      fun x : E ↦ ‖x‖ ^ (-(b * m)) := by
    ext x
    rw [Real.rpow_zero, one_mul, ENNReal.toReal_ofReal hm.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      ← Real.rpow_mul (norm_nonneg x), neg_mul]
  rw [heq] at hint
  exact not_integrable_norm_neg_rpow (b * m) hint

end SingularPowerIntegrability

/-! ### 2. Singular Weighted Power `L^m` Embedding -/

section SingularWeightedEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Splitting bound for `eLpNorm f (ENNReal.ofReal m) volume` across `Metric.ball 0 1` and its
complement for `0 < m`. -/
theorem eLpNorm_le_add_restrict_ball_compl {f : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal m) volume ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ (1 / m))) *
        (eLpNorm f (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)) +
          eLpNorm f (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ)) := by
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have h1 : eLpNorm f (ENNReal.ofReal m) volume =
      (∫⁻ x, ‖f x‖ₑ ^ m) ^ (1 / m) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hm.le]
  have hB : eLpNorm f (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)) ^ m =
      ∫⁻ x in ball (0 : E) 1, ‖f x‖ₑ ^ m := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 ENNReal.ofReal_ne_top hf.restrict,
      ENNReal.toReal_ofReal hm.le, ← ENNReal.rpow_mul, one_div_mul_cancel hm.ne', ENNReal.rpow_one]
  have hC : eLpNorm f (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ) ^ m =
      ∫⁻ x in (ball (0 : E) 1)ᶜ, ‖f x‖ₑ ^ m := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 ENNReal.ofReal_ne_top hf.restrict,
      ENNReal.toReal_ofReal hm.le, ← ENNReal.rpow_mul, one_div_mul_cancel hm.ne', ENNReal.rpow_one]
  rw [h1, ← lintegral_add_compl (fun x : E ↦ ‖f x‖ₑ ^ m) isOpen_ball.measurableSet, ← hB, ← hC]
  set A := eLpNorm f (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1))
  set B := eLpNorm f (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ)
  rcases le_or_gt (1 / m) 1 with hle1 | hgt1
  · calc (A ^ m + B ^ m) ^ (1 / m)
        ≤ (A ^ m) ^ (1 / m) + (B ^ m) ^ (1 / m) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by positivity) hle1
      _ = 1 * (A + B) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hm.ne',
            ENNReal.rpow_one, ENNReal.rpow_one, one_mul]
      _ ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (1 / m))) * (A + B) := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · calc (A ^ m + B ^ m) ^ (1 / m)
        ≤ (2 : ℝ≥0∞) ^ (1 / m) * ((A ^ m) ^ (1 / m) + (B ^ m) ^ (1 / m)) :=
          ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / m)) * (A + B) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hm.ne',
            ENNReal.rpow_one, ENNReal.rpow_one,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ENNReal.ofReal_rpow_of_pos zero_lt_two]
      _ ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (1 / m))) * (A + B) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _))
            zero_le

/-- Weighted Hölder bound on any measurable set `S`: if `0 < q`, `0 < m`, `0 < β < 1`, and
`r = (1 - β)⁻¹`, `r' = β⁻¹`, then
`eLpNorm (|u| ^ q * ‖·‖ ^ (-b)) (ofReal m) (volume.restrict S)` is bounded by
`eLpNorm (‖·‖ ^ (-b)) (ofReal (m * r)) (volume.restrict S) *
 eLpNorm u (ofReal (q * m * r')) (volume.restrict S) ^ q`. -/
theorem eLpNorm_abs_rpow_mul_weight_restrict_le {S : Set E}
    {u : E → ℝ} (hu : AEStronglyMeasurable u volume) (b : ℝ) {q m β : ℝ}
    (hq : 0 < q) (hm : 0 < m) (hβ0 : 0 < β) (hβ1 : β < 1) :
    eLpNorm (fun x : E ↦ |u x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) (volume.restrict S) ≤
      eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β)⁻¹)) (volume.restrict S) *
        eLpNorm u (ENNReal.ofReal (q * m * β⁻¹)) (volume.restrict S) ^ q := by
  set μS := volume.restrict S
  set r₁ : ℝ := (1 - β)⁻¹
  set r₂ : ℝ := β⁻¹
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hr₁_pos : 0 < r₁ := inv_pos.mpr h1mβ
  have hr₂_pos : 0 < r₂ := inv_pos.mpr hβ0
  have hmr₁_pos : 0 < m * r₁ := mul_pos hm hr₁_pos
  have hqmr₂_pos : 0 < q * m * r₂ := by positivity
  have hp₁_pos : 0 < m * r₁ := hmr₁_pos
  have hp₂_pos : 0 < m * r₂ := mul_pos hm hr₂_pos
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (m * r₁)) (ENNReal.ofReal (m * r₂))
      (ENNReal.ofReal m) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hp₁_pos, ← ENNReal.ofReal_inv_of_pos hp₂_pos,
      ← ENNReal.ofReal_inv_of_pos hm,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp₁_pos.le) (inv_nonneg.mpr hp₂_pos.le)]
    congr 1
    dsimp [r₁, r₂]
    field_simp [hm.ne', h1mβ.ne', hβ0.ne']
    ring
  have hw_meas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ (-b)) μS :=
    (measurable_norm.pow_const (-b)).aestronglyMeasurable
  have huq_meas : AEStronglyMeasurable (fun x : E ↦ |u x| ^ q) μS :=
    (hu.restrict.norm.aemeasurable.pow_const q).aestronglyMeasurable
  have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μS)
    (p := ENNReal.ofReal (m * r₁)) (q := ENNReal.ofReal (m * r₂)) (r := ENNReal.ofReal m)
    (fun a c : ℝ ↦ c * a) (1 : ℝ≥0) (by fun_prop) hw_meas huq_meas
    (.of_forall fun x ↦ by simp [norm_mul, mul_comm])
  simp only [ENNReal.coe_one, one_mul] at hhold
  have huq_norm : eLpNorm (fun x : E ↦ |u x| ^ q) (ENNReal.ofReal (m * r₂)) μS =
      eLpNorm u (ENNReal.ofReal (q * m * r₂)) μS ^ q := by
    have hm2_0 : ENNReal.ofReal (m * r₂) ≠ 0 := (ENNReal.ofReal_pos.mpr hp₂_pos).ne'
    have hqmr₂_0 : ENNReal.ofReal (q * m * r₂) ≠ 0 := (ENNReal.ofReal_pos.mpr hqmr₂_pos).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm2_0 ENNReal.ofReal_ne_top huq_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqmr₂_0 ENNReal.ofReal_ne_top hu.restrict,
      ENNReal.toReal_ofReal hp₂_pos.le, ENNReal.toReal_ofReal hqmr₂_pos.le,
      ← ENNReal.rpow_mul, show 1 / (q * m * r₂) * q = 1 / (m * r₂) by
        field_simp [hq.ne', hm.ne', hr₂_pos.ne']]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) q),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, ← Real.eNorm_eq_ofReal_abs,
      ← ENNReal.rpow_mul, ← mul_assoc]
  exact hhold.trans_eq (by rw [huq_norm])

/-- Exterior `(ball 0 1)ᶜ` bound for `|w x| ^ q * ‖x‖ ^ (-b)` in `L^m` when `0 < s`,
`2 * s < dim E`, `0 < b`, `0 < q`, `0 < m`, `q * m < critExp E s`, and
`2 * dim E / (dim E * q + 2 * b) < m`. -/
private lemma exists_eLpNorm_compl_ball_abs_rpow_mul_norm_neg_rpow_le [Nontrivial E]
    {s b q m : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hq : 0 < q) (hm_pos : 0 < m)
    (hqm_lt_crit : q * m < critExp E s)
    (hm_low : 2 * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E : ℝ) * q + 2 * b) < m) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ w : RealFracSobolev E s,
      eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
        (volume.restrict (ball (0 : E) 1)ᶜ) ≤ ENNReal.ofReal (C₂ * ‖w‖ ^ q) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hden_low : 0 < N * q + 2 * b := by positivity
  rcases le_or_gt 2 (q * m) with hqm_ge2 | hqm_lt2
  · obtain ⟨C_sub, hC_sub_pos, hC_sub⟩ :=
      exists_eLpNorm_le_mul_norm (E := E) hs hN hqm_ge2 hqm_lt_crit.le
    refine ⟨C_sub ^ q, Real.rpow_pos_of_pos hC_sub_pos q, fun w ↦ ?_⟩
    have hmeas_prod : AEStronglyMeasurable (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b))
        (volume.restrict (ball (0 : E) 1)ᶜ) :=
      (((Lp.aestronglyMeasurable w.toLp).restrict.norm.aemeasurable.pow_const q).mul
        (measurable_norm.pow_const (-b)).aemeasurable).aestronglyMeasurable
    have hle_pt : ∀ᵐ x ∂volume.restrict (ball (0 : E) 1)ᶜ,
        ‖|w x| ^ q * ‖x‖ ^ (-b)‖ ≤ ‖|w x| ^ q‖ := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
      have hw1 : ‖x‖ ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
      rw [Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) q) hw1
    have hdom : eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
        (volume.restrict (ball (0 : E) 1)ᶜ) ≤
        eLpNorm (fun x : E ↦ |w x| ^ q) (ENNReal.ofReal m) volume :=
      (eLpNorm_mono_ae hmeas_prod hle_pt).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hpow_eq : eLpNorm (fun x : E ↦ |w x| ^ q) (ENNReal.ofReal m) volume =
        eLpNorm w.toLp (ENNReal.ofReal (q * m)) volume ^ q := by
      have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
      have hqm_pos : 0 < q * m := by linarith
      have hqm0 : ENNReal.ofReal (q * m) ≠ 0 := (ENNReal.ofReal_pos.mpr hqm_pos).ne'
      have huq_meas : AEStronglyMeasurable (fun x : E ↦ |w x| ^ q) volume :=
        ((Lp.aestronglyMeasurable w.toLp).norm.aemeasurable.pow_const q).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 ENNReal.ofReal_ne_top huq_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hqm0 ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable w.toLp),
        ENNReal.toReal_ofReal hm_pos.le, ENNReal.toReal_ofReal hqm_pos.le,
        ← ENNReal.rpow_mul, show 1 / (q * m) * q = 1 / m by field_simp [hq.ne', hm_pos.ne']]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [coe_apply, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) q),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, ← Real.eNorm_eq_ofReal_abs,
        ← ENNReal.rpow_mul]
    calc eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
            (volume.restrict (ball (0 : E) 1)ᶜ)
        ≤ eLpNorm w.toLp (ENNReal.ofReal (q * m)) volume ^ q := hdom.trans_eq hpow_eq
      _ ≤ (ENNReal.ofReal C_sub * ENNReal.ofReal ‖w‖) ^ q :=
          ENNReal.rpow_le_rpow (hC_sub w) hq.le
      _ = ENNReal.ofReal (C_sub ^ q * ‖w‖ ^ q) := by
          rw [← ENNReal.ofReal_mul hC_sub_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_sub_pos.le (norm_nonneg w)) hq.le,
            Real.mul_rpow hC_sub_pos.le (norm_nonneg w)]
  · set β₂ : ℝ := m * q / 2
    have hβ₂_pos : 0 < β₂ := by positivity
    have hβ₂_lt1 : β₂ < 1 := by dsimp [β₂]; linarith
    have hm_sum_low : 2 * N < m * (N * q + 2 * b) := (div_lt_iff₀ hden_low).mp hm_low
    have hmb_compl : N < b * (m * (1 - β₂)⁻¹) := by
      have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂_lt1
      rw [← mul_assoc, ← div_eq_mul_inv, lt_div_iff₀ h1mβ₂]
      dsimp [β₂]; nlinarith
    have hr₂_pos : 0 < m * (1 - β₂)⁻¹ := mul_pos hm_pos (inv_pos.mpr (sub_pos.mpr hβ₂_lt1))
    have hmem_w_compl : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₂)⁻¹))
        (volume.restrict (ball (0 : E) 1)ᶜ) :=
      memLp_norm_neg_rpow_compl_ball zero_lt_one hr₂_pos hmb_compl
    set W₂ : ℝ := (eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₂)⁻¹))
      (volume.restrict (ball (0 : E) 1)ᶜ)).toReal
    have hqmr₂' : q * m * β₂⁻¹ = 2 := by dsimp [β₂]; field_simp [hm_pos.ne', hq.ne']
    refine ⟨W₂ + 1, by positivity, fun w ↦ ?_⟩
    have h1 := eLpNorm_abs_rpow_mul_weight_restrict_le (S := (ball (0 : E) 1)ᶜ)
      (Lp.aestronglyMeasurable w.toLp) b hq hm_pos hβ₂_pos hβ₂_lt1
    rw [hqmr₂', ENNReal.ofReal_ofNat] at h1
    have hw_le : eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₂)⁻¹))
        (volume.restrict (ball (0 : E) 1)ᶜ) ≤ ENNReal.ofReal (W₂ + 1) := by
      rw [← ENNReal.ofReal_toReal hmem_w_compl.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp [W₂]; linarith)
    have hu_le : eLpNorm w.toLp 2 (volume.restrict (ball (0 : E) 1)ᶜ) ≤
        ENNReal.ofReal ‖w‖ := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_toLp_le w)
    calc eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
            (volume.restrict (ball (0 : E) 1)ᶜ)
        ≤ ENNReal.ofReal (W₂ + 1) * ENNReal.ofReal ‖w‖ ^ q :=
          h1.trans (mul_le_mul hw_le (ENNReal.rpow_le_rpow hu_le hq.le)
            zero_le zero_le)
      _ = ENNReal.ofReal ((W₂ + 1) * ‖w‖ ^ q) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg w) hq.le,
            ← ENNReal.ofReal_mul (by positivity)]

/-- **Uniform singular weighted power `L^m` embedding bound**:
for `0 < s`, `2 * s < dim E`, `0 < b`, `0 < q`, and `m` strictly inside
`(2 * N / (N * q + 2 * b), critExp E s * N / (N * q + critExp E s * b))` (which automatically
forces `b < dim E`), there exists `C > 0` such that every `w : RealFracSobolev E s` satisfies
`x ↦ |w x| ^ q * ‖x‖ ^ (-b) ∈ L^m(E)` and
`(eLpNorm (fun x ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) volume).toReal ≤ C * ‖w‖ ^ q`. -/
theorem exists_eLpNorm_abs_rpow_mul_norm_neg_rpow_le {s b q m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hq : 0 < q)
    (hm_low : 2 * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E : ℝ) * q + 2 * b) < m)
    (hm_high : m < critExp E s * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E : ℝ) * q + critExp E s * b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : RealFracSobolev E s,
      eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) volume ≤
        ENNReal.ofReal (C * ‖w‖ ^ q) ∧
      (eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) volume).toReal ≤
        C * ‖w‖ ^ q := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hfin_pos : 0 < Module.finrank ℝ E := Nat.cast_pos.mp hN_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  have hcrit_gt2 : 2 < critExp E s := two_lt_critExp hs hN
  have hcrit_pos : 0 < critExp E s := zero_lt_two.trans hcrit_gt2
  have hden_low : 0 < N * q + 2 * b := by positivity
  have hden_high : 0 < N * q + critExp E s * b := by positivity
  have hm_pos : 0 < m := (div_pos (by positivity) hden_low).trans hm_low
  set β₁ : ℝ := m * q / critExp E s
  have hβ₁_pos : 0 < β₁ := by positivity
  have hm_sum_high : m * (N * q + critExp E s * b) < critExp E s * N :=
    (lt_div_iff₀ hden_high).mp hm_high
  have hmb_ball : b * (m * (1 - β₁)⁻¹) < N := by
    have h1mβ₁ : 0 < 1 - β₁ := by
      rw [sub_pos, div_lt_one hcrit_pos]
      have : critExp E s * b > 0 := by positivity
      nlinarith
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ h1mβ₁]
    dsimp [β₁]
    have h1 : N * (1 - m * q / critExp E s) = (critExp E s * N - m * N * q) / critExp E s := by
      field_simp [hcrit_pos.ne']
    rw [h1, lt_div_iff₀ hcrit_pos]; linarith
  have hβ₁_lt1 : β₁ < 1 := by
    rw [div_lt_one hcrit_pos]
    have : 0 < m * critExp E s * b := by positivity
    nlinarith
  have hqm_lt_crit : q * m < critExp E s := by
    have := mul_lt_mul_of_pos_left hβ₁_lt1 hcrit_pos
    dsimp [β₁] at this; field_simp [hcrit_pos.ne'] at this; linarith
  have hqmr₁' : q * m * β₁⁻¹ = critExp E s := by
    dsimp [β₁]; field_simp [hm_pos.ne', hq.ne', hcrit_pos.ne']
  have hr₁_pos : 0 < m * (1 - β₁)⁻¹ := mul_pos hm_pos (inv_pos.mpr (sub_pos.mpr hβ₁_lt1))
  have hmem_w_ball : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₁)⁻¹))
      (volume.restrict (ball (0 : E) 1)) :=
    memLp_norm_neg_rpow_ball hr₁_pos hmb_ball
  set W₁ : ℝ := (eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₁)⁻¹))
    (volume.restrict (ball (0 : E) 1))).toReal
  obtain ⟨C_crit, hC_crit_pos, hC_crit⟩ := exists_eLpNorm_critExp_le_norm (E := E) hs hN
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_eLpNorm_compl_ball_abs_rpow_mul_norm_neg_rpow_le hs hN hb0 hq hm_pos hqm_lt_crit hm_low
  set K : ℝ := max 1 ((2 : ℝ) ^ (1 / m))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C₁ : ℝ := (W₁ + 1) * C_crit ^ q
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ W₁ := ENNReal.toReal_nonneg
    positivity
  refine ⟨K * (C₁ + C₂), by positivity, fun w ↦ ?_⟩
  have hball_le : eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
      (volume.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal (C₁ * ‖w‖ ^ q) := by
    have h1 := eLpNorm_abs_rpow_mul_weight_restrict_le (S := ball (0 : E) 1)
      (Lp.aestronglyMeasurable w.toLp) b hq hm_pos hβ₁_pos hβ₁_lt1
    rw [hqmr₁', ← critExpENN_def] at h1
    have hw_le : eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₁)⁻¹))
        (volume.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal (W₁ + 1) := by
      rw [← ENNReal.ofReal_toReal hmem_w_ball.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp [W₁]; linarith)
    have hu_le : eLpNorm w.toLp (critExpENN E s) (volume.restrict (ball (0 : E) 1)) ≤
        ENNReal.ofReal C_crit * ENNReal.ofReal ‖w‖ :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC_crit w)
    calc eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
            (volume.restrict (ball (0 : E) 1))
        ≤ ENNReal.ofReal (W₁ + 1) * (ENNReal.ofReal C_crit * ENNReal.ofReal ‖w‖) ^ q :=
          h1.trans (mul_le_mul hw_le (ENNReal.rpow_le_rpow hu_le hq.le)
            zero_le zero_le)
      _ = ENNReal.ofReal (C₁ * ‖w‖ ^ q) := by
          dsimp [C₁]
          rw [← ENNReal.ofReal_mul hC_crit_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_crit_pos.le (norm_nonneg w)) hq.le,
            Real.mul_rpow hC_crit_pos.le (norm_nonneg w),
            ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hmeas_full : AEStronglyMeasurable (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) volume :=
    (((Lp.aestronglyMeasurable w.toLp).norm.aemeasurable.pow_const q).mul
      (measurable_norm.pow_const (-b)).aemeasurable).aestronglyMeasurable
  have htot : eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) volume ≤
      ENNReal.ofReal (K * (C₁ + C₂) * ‖w‖ ^ q) := by
    calc eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) volume
        ≤ ENNReal.ofReal K *
            (eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
              (volume.restrict (ball (0 : E) 1)) +
             eLpNorm (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
              (volume.restrict (ball (0 : E) 1)ᶜ)) :=
          eLpNorm_le_add_restrict_ball_compl hm_pos hmeas_full
      _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal (C₁ * ‖w‖ ^ q) + ENNReal.ofReal (C₂ * ‖w‖ ^ q)) :=
          mul_le_mul_of_nonneg_left (add_le_add hball_le (hC₂ w)) zero_le
      _ = ENNReal.ofReal (K * (C₁ + C₂) * ‖w‖ ^ q) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hK_pos.le]
          congr 1; ring
  refine ⟨htot, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- **Singular weighted power `L^m` membership**:
for `0 < s`, `2 * s < dim E`, `0 < b`, `0 < q`, and
`2 * N / (N * q + 2 * b) < m < critExp E s * N / (N * q + critExp E s * b)`, every
`w : RealFracSobolev E s` satisfies `x ↦ |w x| ^ q * ‖x‖ ^ (-b) ∈ L^m(E)`. -/
theorem memLp_abs_rpow_mul_norm_neg_rpow {s b q m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hq : 0 < q)
    (hm_low : 2 * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E : ℝ) * q + 2 * b) < m)
    (hm_high : m < critExp E s * (Module.finrank ℝ E : ℝ) /
      ((Module.finrank ℝ E : ℝ) * q + critExp E s * b))
    (w : RealFracSobolev E s) :
    MemLp (fun x : E ↦ |w x| ^ q * ‖x‖ ^ (-b)) (ENNReal.ofReal m) volume := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_abs_rpow_mul_norm_neg_rpow_le hs hN hb0 hq hm_low hm_high
  exact memLp_iff.mpr ((hC w).1.trans_lt ENNReal.ofReal_lt_top)

end SingularWeightedEmbedding

end TauCeti.RealFracSobolev
