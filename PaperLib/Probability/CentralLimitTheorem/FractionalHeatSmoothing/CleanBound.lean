module

public import PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.EpochLocalization

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Log
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Logarithm-Free Linear Berry–Esseen Bound for Clean Fractional-Moment Martingales

Combining the linear Gaussian spatial de-smoothing inequality
(`PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.Desmoothing`) with cubic
heat-step telescoping and predictable dyadic epoch localization
(`PaperLib.Probability.CentralLimitTheorem.FractionalHeatSmoothing.EpochLocalization`), this
module proves the logarithm-free linear bound
`haeuslerCleanSup δ B τ ≤ haeuslerCleanConst δ B * τ` for every `0 < δ`, `0 < B`, and `0 < τ`.

## Main declarations

* `ProbabilityTheory.haeuslerCleanSup_le`: logarithm-free linear bound on
  `ProbabilityTheory.haeuslerCleanSup`.
* `ProbabilityTheory.kolmogorovSmirnovDist_clean_fractional_martingale_le`: universe-polymorphic
  corollary for clean `(2 * τ)`-bounded unit-QV martingales with strict `(2 + 2 * δ)`-moment budget.
* `ProbabilityTheory.exists_nontrivial_fractionalHeatSmoothing_bool`: fair-coin non-vacuity witness
  across both regimes `δ = 1 / 4 ≤ 1 / 2` and `δ = 1 > 1 / 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section CleanBound

private lemma integral_mul_bdd_condExp_eq_local {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {F X Y : Ω → ℝ} {C : ℝ}
    (hF : StronglyMeasurable[m] F) (hFb : ∀ ω, |F ω| ≤ C) (hX : Integrable X μ)
    (hY : μ[X | m] =ᵐ[μ] Y) :
    Integrable (fun ω ↦ F ω * X ω) μ ∧ ∫ ω, F ω * X ω ∂μ = ∫ ω, F ω * Y ω ∂μ := by
  have hnorm (ω : Ω) : ‖F ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hFb ω)
  refine ⟨Integrable.bdd_mul hX (hF.mono hm).aestronglyMeasurable (.of_forall hnorm), ?_⟩
  have hpull : μ[fun ω ↦ F ω * X ω | m] =ᵐ[μ] fun ω ↦ F ω * Y ω :=
    (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) hm hF hX C (.of_forall hnorm)).trans
      (hY.mono fun ω hω ↦ by dsimp only [ContinuousLinearMap.mul_apply']; rw [hω])
  rw [← integral_condExp hm, integral_congr_ae hpull]

private lemma pow_three_le_scalar_split {u α δ : ℝ} (hu : 0 ≤ u) (hα : 0 < α) (hδ : 1 / 2 < δ) :
    u ^ 3 ≤ α * u ^ 2 + α ^ (-(2 * δ - 1)) * u ^ (2 + 2 * δ) := by
  have h1 : 0 ≤ α * u ^ 2 := by positivity
  have h2 : 0 ≤ α ^ (-(2 * δ - 1)) * u ^ (2 + 2 * δ) := by positivity
  rcases le_or_gt u α with hle | hgt
  · have hm : u ^ 3 ≤ α * u ^ 2 := by
      rw [show u ^ 3 = u * u ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg u)
    linarith
  · have hu_pos : 0 < u := hα.trans hgt
    have hp : α ^ (2 * δ - 1) ≤ u ^ (2 * δ - 1) :=
      Real.rpow_le_rpow hα.le hgt.le (by linarith)
    have hmul_u : u ^ (2 * δ - 1) * u ^ 3 = u ^ (2 + 2 * δ) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_add hu_pos]
      congr 1; push_cast; ring
    have hm : u ^ 3 ≤ α ^ (-(2 * δ - 1)) * u ^ (2 + 2 * δ) := by
      rw [← hmul_u, Real.rpow_neg hα.le, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    linarith

private lemma haeuslerCleanSup_le_low {δ B τ : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hτ : 0 < τ)
    (hδ_low : δ ≤ 1 / 2)
    (hconst_ge_base : (10 ^ 14 : ℝ) + 2240 * B ≤ haeuslerCleanConst δ B) :
    haeuslerCleanSup δ B τ ≤ haeuslerCleanConst δ B * τ := by
  have hconst_pos := haeuslerCleanConst_pos δ B
  refine haeuslerCleanSup_le_of_forall (by positivity) ?_
  intro m Ω mΩ ν hprob ℱ d v hclean hmom
  rcases (isCleanUnitQVMartingale_iff m (2 * τ) ν ℱ d v).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, _⟩
  let δ_sm : ℝ := 8 * τ
  have hδ_sm_pos : 0 < δ_sm := by dsimp [δ_sm]; positivity
  have hδ4 : 4 * (2 * τ) ≤ δ_sm := by dsimp [δ_sm]; linarith
  let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d i ω
  let R : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.Ico j m, v i ω
  let σ : ℕ → Ω → ℝ := fun j ω ↦ Real.sqrt (R (j + 1) ω + δ_sm ^ 2)
  have hSm_meas : Measurable (S m) :=
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable
  have hsmooth (y : ℝ) :
      |∫ x, cdf (gaussianReal 0 1) ((y - x) / δ_sm) ∂(ν.map (S m)) -
        cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ_sm ^ 2))| ≤ B * τ := by
    have hcdf_aem : AEStronglyMeasurable
        (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((y - x) / δ_sm)) (ν.map (S m)) :=
      ((cdf (gaussianReal 0 1)).mono.measurable.comp
        ((measurable_const.sub measurable_id).div_const δ_sm)).aestronglyMeasurable
    rw [integral_map hSm_meas.aemeasurable hcdf_aem]
    refine (abs_integral_cdf_smooth_sub_cubic_le (by positivity) hδ4 hclean y).trans ?_
    have hstep_j (j : ℕ) (hj : j < m) :
        ∫ ω, ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
          Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν ≤
          (4 / δ_sm ^ 3) * τ ^ (1 - 2 * δ) *
            ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν := by
      have hd_int_2δ : Integrable (fun ω ↦ |d j ω| ^ (2 + 2 * δ)) ν :=
        Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
          continuous_abs).comp_stronglyMeasurable ((hd_sm j hj).mono (ℱ.le _))
          ).aestronglyMeasurable ((2 * τ) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact Real.rpow_le_rpow (abs_nonneg _) (hd_bdd j hj ω) (by positivity))
      obtain ⟨hv_q_int, hv_q_le⟩ := integral_condExp_sq_rpow_le_rpow
        (q := 1 + δ) (by linarith) ((hd_sm j hj).mono (ℱ.le _))
        (by simpa [show 2 * (1 + δ) = 2 + 2 * δ by ring] using hd_int_2δ)
        ((hv_sm j hj).mono (ℱ.le j)) (fun ω ↦ (hv_bdd j hj ω).1) (hv_cond j hj)
      simp only [show 2 * (1 + δ) = 2 + 2 * δ by ring] at hv_q_le
      have hker_int : Integrable (fun ω ↦
          ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
            Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) ν := by
        have hS_amb : StronglyMeasurable (S j) := Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
          (hd_sm i ((Finset.mem_range.mp hi).trans hj)).mono (ℱ.le _)
        have hR1_amb : StronglyMeasurable (R (j + 1)) :=
          Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
            (hv_sm i (Finset.mem_Ico.mp hi).2).mono (ℱ.le _)
        have hσ_amb : StronglyMeasurable (σ j) :=
          Real.continuous_sqrt.comp_stronglyMeasurable (hR1_amb.add stronglyMeasurable_const)
        have hz_amb : StronglyMeasurable (fun ω ↦ (y - S j ω) / σ j ω) :=
          (stronglyMeasurable_const.sub hS_amb).div hσ_amb
        have hsm_k : StronglyMeasurable (fun ω ↦
            ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
              Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) :=
          ((((continuous_abs.comp_stronglyMeasurable
            ((hd_sm j hj).mono (ℱ.le _))).pow 3).add
            ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 3 / 2)
              ).comp_stronglyMeasurable
              ((hv_sm j hj).mono (ℱ.le j)))).div (hσ_amb.pow 3)).mul
            (Real.continuous_exp.comp_stronglyMeasurable
              (((hz_amb.pow 2).neg).div stronglyMeasurable_const))
        refine Integrable.of_bound hsm_k.aestronglyMeasurable
          (2 * (2 * τ) ^ 3 / δ_sm ^ 3) (.of_forall fun ω ↦ ?_)
        have hσ_ge : δ_sm ≤ σ j ω := (Real.sqrt_sq hδ_sm_pos.le).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left
            (Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1)))
        have hσ_p : 0 < σ j ω := hδ_sm_pos.trans_le hσ_ge
        have hnum_nn : 0 ≤ |d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ) :=
          add_nonneg (pow_nonneg (abs_nonneg _) 3) (Real.rpow_nonneg (hv_bdd j hj ω).1 _)
        rw [Real.norm_of_nonneg
          (mul_nonneg (div_nonneg hnum_nn (pow_pos hσ_p 3).le) (Real.exp_pos _).le)]
        have hex1 : Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((y - S j ω) / σ j ω)])
        have hv32 : v j ω ^ (3 / 2 : ℝ) ≤ (2 * τ) ^ 3 := by
          calc v j ω ^ (3 / 2 : ℝ) ≤ ((2 * τ) ^ 2) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (hv_bdd j hj ω).1 (hv_bdd j hj ω).2 (by positivity)
            _ = (2 * τ) ^ 3 := by
                rw [← Real.rpow_natCast (2 * τ) 2, ← Real.rpow_mul (by positivity),
                  show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
        have hd3 : |d j ω| ^ 3 ≤ (2 * τ) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 3
        refine (mul_le_of_le_one_right (div_nonneg hnum_nn (pow_pos hσ_p 3).le) hex1).trans ?_
        rw [div_le_div_iff₀ (pow_pos hσ_p 3) (pow_pos hδ_sm_pos 3)]
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ hδ_sm_pos.le hσ_ge 3)
          (pow_nonneg hδ_sm_pos.le 3) (by positivity)
      have h2_le : (2 * τ) ^ (1 - 2 * δ) ≤ 2 * τ ^ (1 - 2 * δ) := by
        rw [Real.mul_rpow zero_le_two hτ.le]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
            (Real.rpow_one 2)) (Real.rpow_nonneg hτ.le _)
      have hpt (ω : Ω) :
          ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
            Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤
            ((2 / δ_sm ^ 3) * τ ^ (1 - 2 * δ)) *
              (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ)) := by
        have hσ_ge : δ_sm ≤ σ j ω := (Real.sqrt_sq hδ_sm_pos.le).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left
            (Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1)))
        have hσ_p : 0 < σ j ω := hδ_sm_pos.trans_le hσ_ge
        have hex1 : Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((y - S j ω) / σ j ω)])
        have hcub_le (u : ℝ) (hu0 : 0 ≤ u) (hu_le : u ≤ 2 * τ) :
            u ^ 3 ≤ 2 * τ ^ (1 - 2 * δ) * u ^ (2 + 2 * δ) := by
          rcases eq_or_lt_of_le hu0 with rfl | hu_pos
          · rw [zero_pow (by norm_num), Real.zero_rpow (by positivity), mul_zero]
          · calc u ^ 3 = u ^ (1 - 2 * δ) * u ^ (2 + 2 * δ) := by
                  rw [← Real.rpow_add hu_pos,
                    show (1 - 2 * δ) + (2 + 2 * δ) = ((3 : ℕ) : ℝ) by ring, Real.rpow_natCast]
              _ ≤ (2 * τ) ^ (1 - 2 * δ) * u ^ (2 + 2 * δ) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hu0 hu_le (by linarith)) (by positivity)
              _ ≤ 2 * τ ^ (1 - 2 * δ) * u ^ (2 + 2 * δ) :=
                  mul_le_mul_of_nonneg_right h2_le (by positivity)
        have hd3 := hcub_le |d j ω| (abs_nonneg _) (hd_bdd j hj ω)
        have hv_sq := hcub_le (Real.sqrt (v j ω)) (Real.sqrt_nonneg _)
          (Real.sqrt_le_iff.mpr ⟨by positivity, (hv_bdd j hj ω).2⟩)
        have hv_lhs : Real.sqrt (v j ω) ^ 3 = v j ω ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
            ← Real.rpow_mul (hv_bdd j hj ω).1]
          congr 1; norm_num
        have hv_rhs : Real.sqrt (v j ω) ^ (2 + 2 * δ) = v j ω ^ (1 + δ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hv_bdd j hj ω).1]
          congr 1; ring
        rw [hv_lhs, hv_rhs] at hv_sq
        have hnum_nn : 0 ≤ |d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ) :=
          add_nonneg (pow_nonneg (abs_nonneg _) 3) (Real.rpow_nonneg (hv_bdd j hj ω).1 _)
        calc ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
              Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
            ≤ (|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3 :=
              mul_le_of_le_one_right (div_nonneg hnum_nn (pow_pos hσ_p 3).le) hex1
          _ ≤ (|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / δ_sm ^ 3 := by
              rw [div_le_div_iff₀ (pow_pos hσ_p 3) (pow_pos hδ_sm_pos 3)]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hδ_sm_pos.le hσ_ge 3) hnum_nn
          _ ≤ ((2 * τ ^ (1 - 2 * δ)) *
                (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ))) / δ_sm ^ 3 :=
              div_le_div_of_nonneg_right (by linarith) (pow_nonneg hδ_sm_pos.le 3)
          _ = ((2 / δ_sm ^ 3) * τ ^ (1 - 2 * δ)) *
                (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ)) := by ring
      have hm_int := integral_mono hker_int
        ((hd_int_2δ.add hv_q_int).const_mul ((2 / δ_sm ^ 3) * τ ^ (1 - 2 * δ))) hpt
      rw [integral_const_mul] at hm_int
      have had := integral_add hd_int_2δ hv_q_int
      simp only [Pi.add_apply] at hm_int had
      have hcoef_nn : 0 ≤ (2 / δ_sm ^ 3) * τ ^ (1 - 2 * δ) := by positivity
      have hsum_le : ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν + ∫ ω, v j ω ^ (1 + δ) ∂ν ≤
          2 * ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν := by linarith [hv_q_le]
      calc ∫ ω, ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
            Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν
          ≤ ((2 / δ_sm ^ 3) * τ ^ (1 - 2 * δ)) *
              (2 * ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) :=
            hm_int.trans (by rw [had]; exact mul_le_mul_of_nonneg_left hsum_le hcoef_nn)
        _ = (4 / δ_sm ^ 3) * τ ^ (1 - 2 * δ) * ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν := by ring
    calc 35 * ∑ j ∈ Finset.range m, ∫ ω,
          ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
            Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ∂ν
        ≤ 35 * ∑ j ∈ Finset.range m, ((4 / δ_sm ^ 3) * τ ^ (1 - 2 * δ) *
            ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j hj ↦ hstep_j j (Finset.mem_range.mp hj))
            (by norm_num)
      _ = (140 / δ_sm ^ 3) * τ ^ (1 - 2 * δ) *
            ∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (140 / δ_sm ^ 3) * τ ^ (1 - 2 * δ) * (B * τ ^ (3 + 2 * δ)) :=
          mul_le_mul_of_nonneg_left hmom.le (by positivity)
      _ = (140 / 512) * B * τ := by
          dsimp only [δ_sm]
          have hpow_comb : τ ^ (1 - 2 * δ) * τ ^ (3 + 2 * δ) = τ ^ 4 := by
            rw [← Real.rpow_add hτ,
              show (1 - 2 * δ) + (3 + 2 * δ) = ((4 : ℕ) : ℝ) by ring, Real.rpow_natCast]
          rw [show (140 / (8 * τ) ^ 3) * τ ^ (1 - 2 * δ) * (B * τ ^ (3 + 2 * δ)) =
            (140 / (8 * τ) ^ 3) * B * (τ ^ (1 - 2 * δ) * τ ^ (3 + 2 * δ)) by ring, hpow_comb]
          field_simp [hτ.ne']; ring
      _ ≤ B * τ := by nlinarith
  have hdesm := kolmogorovSmirnovDist_le_of_gaussian_smooth_linear hδ_sm_pos hsmooth
  exact hdesm.trans (by dsimp [δ_sm]; nlinarith [hconst_ge_base])

private lemma haeuslerCleanSup_self_bound_high {δ B τ : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hτ : 0 < τ)
    (hsmall : τ < (32 * 10 ^ 12 : ℝ)⁻¹) (hδ_high : 1 / 2 < δ) :
    haeuslerCleanSup δ B τ ≤
      (1 / 2 : ℝ) * haeuslerCleanSup δ B τ +
        ((8 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ (1 / (2 * δ)) - 1) + 1120 * B + 48 * 10 ^ 12) * τ := by
  set β : ℝ := 1 / (2 * δ)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_lt1 : β < 1 := by dsimp [β]; rw [div_lt_one (by positivity)]; linarith
  have hβ_2δ : β * (2 * δ) = 1 := one_div_mul_cancel (by positivity)
  let M₀ : ℝ := 8 * 10 ^ 12
  have hM₀_pos : 0 < M₀ := by norm_num [M₀]
  let δ_sm : ℝ := M₀ * τ
  have hδ_sm_pos : 0 < δ_sm := mul_pos hM₀_pos hτ
  have hδ_sm_lt : δ_sm < 1 / 4 := by
    dsimp only [δ_sm, M₀]
    calc (8 * 10 ^ 12 : ℝ) * τ < (8 * 10 ^ 12 : ℝ) * (32 * 10 ^ 12 : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left hsmall (by positivity)
      _ = 1 / 4 := by norm_num
  have hδ4 : 4 * (2 * τ) ≤ δ_sm := by dsimp [δ_sm, M₀]; linarith
  set S_sup : ℝ := haeuslerCleanSup δ B τ
  have hS_nn : 0 ≤ S_sup := haeuslerCleanSup_nonneg δ B τ
  set C_half : ℝ := (8 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ β - 1) + 1120 * B + 48 * 10 ^ 12
  have h2β_gt1 : 1 < (2 : ℝ) ^ β := Real.one_lt_rpow one_lt_two hβ_pos
  have h2β_sub_pos : 0 < (2 : ℝ) ^ β - 1 := sub_pos.mpr h2β_gt1
  have hChalf_pos : 0 < C_half := by dsimp [C_half]; positivity
  refine haeuslerCleanSup_le_of_forall (by positivity) ?_
  intro m Ω mΩ ν hprob ℱ d v hclean hmom
  rcases (isCleanUnitQVMartingale_iff m (2 * τ) ν ℱ d v).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  let N_fl : ℕ := Nat.floor δ_sm⁻¹
  have hNfl_ge : 4 ≤ N_fl := Nat.le_floor (by
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, le_inv_comm₀ zero_lt_four hδ_sm_pos]; linarith)
  let K : ℕ := Nat.log 2 N_fl + 1
  have hK_pos : 1 ≤ K := Nat.succ_pos _
  have h2K1_le : (2 ^ (K - 1) : ℝ) ≤ δ_sm⁻¹ := by
    have h1 : 2 ^ Nat.log 2 N_fl ≤ N_fl := Nat.pow_log_le_self 2 (by omega)
    have h2 : (N_fl : ℝ) ≤ δ_sm⁻¹ := Nat.floor_le (by positivity)
    exact (show (2 ^ (K - 1) : ℝ) = ((2 ^ Nat.log 2 N_fl : ℕ) : ℝ) by
      dsimp [K]; push_cast; rfl).trans_le ((Nat.cast_le.mpr h1).trans h2)
  have h2K_gt : δ_sm⁻¹ < (2 ^ K : ℝ) := by
    have h1 : N_fl + 1 ≤ 2 ^ K := Nat.lt_pow_succ_log_self one_lt_two N_fl
    have h2 : δ_sm⁻¹ < (N_fl : ℝ) + 1 := Nat.lt_floor_add_one δ_sm⁻¹
    exact h2.trans_le (by exact_mod_cast h1)
  let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d i ω
  let R : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.Ico j m, v i ω
  let σ : ℕ → Ω → ℝ := fun j ω ↦ Real.sqrt (R (j + 1) ω + δ_sm ^ 2)
  have hSm_meas : Measurable (S m) :=
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable
  let h_sc : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ k)⁻¹
  let a_th : ℕ → ℝ := fun k ↦ if k < K then h_sc k ^ 2 else 0
  have ha_anti {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) : a_th k₂ ≤ a_th k₁ := by
    dsimp only [a_th, h_sc]; split_ifs with h2 h1 h1
    · exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hle)) 2
    · omega
    · positivity
    · exact le_rfl
  have hR_m (ω : Ω) : R m ω = 0 := by dsimp [R]; simp
  have hR_eq_sub (j : ℕ) (hj : j ≤ m) (ω : Ω) :
      R j ω = 1 - ∑ i ∈ Finset.range j, v i ω := by
    have := Finset.sum_range_add_sum_Ico (fun i ↦ v i ω) hj
    dsimp [R]; linarith [hv_sum ω]
  have hR_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (R j) := by
    rw [funext (hR_eq_sub j hj)]
    let _ : MeasurableSpace Ω := ℱ j
    exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hv_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
        (ℱ.mono (Finset.mem_range.mp hi).le))
  have hR_anti {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (ω : Ω) : R j₂ ω ≤ R j₁ ω := by
    dsimp only [R]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨hle.trans (Finset.mem_Ico.mp hi).1,
        (Finset.mem_Ico.mp hi).2⟩)
      fun i hi _ ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1
  classical
  let S_adm (k : ℕ) (ω : Ω) : Finset ℕ :=
    (Finset.range (m + 1)).filter (fun j ↦ R j ω ≤ a_th k)
  have hSadm_ne (k : ℕ) (ω : Ω) : (S_adm k ω).Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), by
      rw [hR_m ω]; dsimp [a_th]; split_ifs <;> positivity⟩⟩
  let τ_ep : ℕ → Ω → ℕ := fun k ω ↦ (S_adm k ω).min' (hSadm_ne k ω)
  have hτ_mem (k : ℕ) (ω : Ω) : τ_ep k ω ≤ m ∧ R (τ_ep k ω) ω ≤ a_th k := by
    rcases Finset.mem_filter.mp (Finset.min'_mem (S_adm k ω) (hSadm_ne k ω)) with ⟨hr, hle⟩
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), hle⟩
  have hτ_min (k j : ℕ) (hj : j ≤ m) (ω : Ω) (hRj : R j ω ≤ a_th k) : τ_ep k ω ≤ j :=
    Finset.min'_le _ j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hRj⟩)
  have hτ_mono (k : ℕ) (ω : Ω) : τ_ep k ω ≤ τ_ep (k + 1) ω :=
    hτ_min k (τ_ep (k + 1) ω) (hτ_mem (k + 1) ω).1 ω
      ((hτ_mem (k + 1) ω).2.trans (ha_anti (Nat.le_succ k)))
  have hτ0_zero (ω : Ω) : τ_ep 0 ω = 0 :=
    Nat.eq_zero_of_le_zero <| hτ_min 0 0 (Nat.zero_le m) ω (by
      rw [hR_eq_sub 0 (Nat.zero_le m) ω, Finset.range_zero, Finset.sum_empty, sub_zero]
      simp [a_th, h_sc, show 0 < K by omega])
  have hτ_le_iff (k j : ℕ) (hj : j ≤ m) (ω : Ω) : τ_ep k ω ≤ j ↔ R j ω ≤ a_th k :=
    ⟨fun hle ↦ (hR_anti hle ω).trans (hτ_mem k ω).2, hτ_min k j hj ω⟩
  have hτ_meas (k j : ℕ) (hj : j ≤ m) : MeasurableSet[ℱ j] {ω | τ_ep k ω ≤ j} := by
    rw [show {ω : Ω | τ_ep k ω ≤ j} = {ω | R j ω ≤ a_th k} by
      ext ω; exact hτ_le_iff k j hj ω]
    exact (hR_sm j hj).measurable measurableSet_Iic
  have hmono_gen {a b : ℕ} (hab : a ≤ b) (ω : Ω) : τ_ep a ω ≤ τ_ep b ω := by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hτ_mono _ ω)
  have hind_sum_eq (j : ℕ) (ω : Ω) :
      (∑ k ∈ Finset.range K,
        if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then (1 : ℝ) else 0) =
        if j < τ_ep K ω then 1 else 0 := by
    by_cases hltK : j < τ_ep K ω
    · have h0 : τ_ep 0 ω ≤ j := by rw [hτ0_zero ω]; exact Nat.zero_le j
      let B_set : Finset ℕ := (Finset.range K).filter (fun k ↦ τ_ep k ω ≤ j)
      have hB_ne : B_set.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, h0⟩⟩
      let k₀ : ℕ := B_set.max' hB_ne
      have hk₀_mem : k₀ ∈ B_set := Finset.max'_mem B_set hB_ne
      rcases Finset.mem_filter.mp hk₀_mem with ⟨hk₀_r, hk₀_le⟩
      have hk₀_lt : k₀ < K := Finset.mem_range.mp hk₀_r
      have hk₀_2 : j < τ_ep (k₀ + 1) ω := by
        by_contra hge
        have hle1 : τ_ep (k₀ + 1) ω ≤ j := not_lt.mp hge
        rcases (Nat.add_one_le_iff.mpr hk₀_lt).eq_or_lt with heqK | hlt1
        · rw [heqK] at hle1; omega
        · have hk1_le : k₀ + 1 ≤ k₀ := Finset.le_max' B_set (k₀ + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, hle1⟩)
          omega
      rw [ite_eq_left hltK, Finset.sum_eq_single k₀]
      · simp [hk₀_le, hk₀_2]
      · intro k _ hk_ne
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have := hmono_gen (Nat.add_one_le_iff.mpr hlt) ω
          simp [show ¬j < τ_ep (k + 1) ω by omega]
        · have := hmono_gen (Nat.add_one_le_iff.mpr hgt) ω
          simp [show ¬τ_ep k ω ≤ j by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
    · rw [ite_eq_right hltK]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := hmono_gen (Nat.add_one_le_iff.mpr (Finset.mem_range.mp hk)) ω
        simp [show ¬j < τ_ep (k + 1) ω by omega]
  have htail_ae_zero (j : ℕ) (hj : j < m) :
      ∀ᵐ ω ∂ν, τ_ep K ω ≤ j → d j ω = 0 ∧ v j ω = 0 := by
    have hvj0 (ω : Ω) (hge : τ_ep K ω ≤ j) : v j ω = 0 := by
      have hRj_0 : R j ω ≤ 0 := by
        have := (hR_anti hge ω).trans (hτ_mem K ω).2
        simpa [a_th] using this
      have hvj_le : v j ω ≤ R j ω := by
        dsimp only [R]
        exact Finset.single_le_sum (fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1)
          (Finset.mem_Ico.mpr ⟨le_rfl, hj⟩)
      exact le_antisymm (hvj_le.trans hRj_0) (hv_bdd j hj ω).1
    let E_tail : Set Ω := {ω | τ_ep K ω ≤ j}
    have hE_m : MeasurableSet[ℱ j] E_tail := hτ_meas K j hj.le
    have hF_sm : StronglyMeasurable[ℱ j] (E_tail.indicator (fun _ ↦ (1 : ℝ))) := by
      let _ : MeasurableSpace Ω := ℱ j; exact stronglyMeasurable_const.indicator hE_m
    have hF_bdd (ω : Ω) : |E_tail.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      by_cases h : ω ∈ E_tail <;> simp [h]
    have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
      Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable
        ((2 * τ) ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
    obtain ⟨hint_prod, heq_prod⟩ := integral_mul_bdd_condExp_eq_local (ℱ.le j) hF_sm hF_bdd
      hd2_int (hv_cond j hj)
    have hrhs0 : ∫ ω, E_tail.indicator (fun _ ↦ (1 : ℝ)) ω * v j ω ∂ν = 0 :=
      integral_eq_zero_of_ae (.of_forall fun ω ↦ by
        by_cases h : ω ∈ E_tail
        · simp [h, hvj0 ω h]
        · simp [h])
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _))
      hint_prod).mp (heq_prod.trans hrhs0)
    filter_upwards [hae0] with ω hω hge
    have hmem : ω ∈ E_tail := hge
    have hd2_0 : d j ω ^ 2 = 0 := by
      have : E_tail.indicator (fun _ ↦ (1 : ℝ)) ω * d j ω ^ 2 = 0 := hω
      simpa [hmem] using this
    exact ⟨sq_eq_zero_iff.mp hd2_0, hvj0 ω hge⟩
  have hσ_ep_bd (k : ℕ) (hk : k < K) (j : ℕ) (hj : j < m) (ω : Ω)
      (h1 : τ_ep k ω ≤ j) (h2 : j < τ_ep (k + 1) ω) :
      h_sc k / 2 ≤ σ j ω ∧ σ j ω ≤ 2 * h_sc k := by
    have hδ_le_h : δ_sm ≤ h_sc k := by
      dsimp only [h_sc]
      have hpow : (2 : ℝ) ^ k ≤ δ_sm⁻¹ :=
        (pow_le_pow_right₀ one_le_two (by omega : k ≤ K - 1)).trans h2K1_le
      rwa [le_inv_comm₀ hδ_sm_pos (by positivity)]
    have hR_gt : a_th (k + 1) < R j ω := by
      by_contra hle; exact absurd (hτ_min (k + 1) j hj.le ω (not_lt.mp hle)) (by omega)
    have hR_step : R j ω = v j ω + R (j + 1) ω := by
      dsimp only [R]; rw [← Finset.sum_Ico_consecutive (f := fun i ↦ v i ω)
        (Nat.le_succ j) (Nat.succ_le_of_lt hj), Nat.Ico_succ_singleton,
        Finset.sum_singleton]
    have hv_le_δ2 : v j ω ≤ δ_sm ^ 2 :=
      (hv_bdd j hj ω).2.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have ht_ge : (h_sc k / 2) ^ 2 ≤ R (j + 1) ω + δ_sm ^ 2 := by
      by_cases hk1 : k + 1 < K
      · have ha_eq : a_th (k + 1) = (h_sc k / 2) ^ 2 := by
          simp only [a_th, hk1, ↓reduceIte, h_sc, pow_succ]; ring
        linarith
      · have hk_top : k = K - 1 := by omega
        have hh_lt : h_sc k < 2 * δ_sm := by
          rw [hk_top]; dsimp only [h_sc]
          have hlt : δ_sm⁻¹ < 2 * (2 : ℝ) ^ (K - 1) := by
            have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
            linarith [h2K_gt]
          rw [inv_lt_iff_one_lt_mul₀ hδ_sm_pos] at hlt
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
          linarith [show 2 * δ_sm * (2 : ℝ) ^ (K - 1) = 2 * (2 : ℝ) ^ (K - 1) * δ_sm by ring]
        have hsq_lt : (h_sc k / 2) ^ 2 ≤ δ_sm ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hR1_nn : 0 ≤ R (j + 1) ω :=
          Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1
        linarith
    have ht_le : R (j + 1) ω + δ_sm ^ 2 ≤ (2 * h_sc k) ^ 2 := by
      have hR1_le : R (j + 1) ω ≤ h_sc k ^ 2 := by
        have := (hR_anti (h1.trans (Nat.le_succ j)) ω).trans (hτ_mem k ω).2
        simpa [a_th, hk] using this
      have hδ2_le : δ_sm ^ 2 ≤ h_sc k ^ 2 := pow_le_pow_left₀ hδ_sm_pos.le hδ_le_h 2
      nlinarith
    exact ⟨(Real.sqrt_sq (by positivity : (0 : ℝ) ≤ h_sc k / 2)).symm.trans_le
      (Real.sqrt_le_sqrt ht_ge),
      (Real.sqrt_le_sqrt ht_le).trans_eq (Real.sqrt_sq (by positivity))⟩
  have hsmooth (y : ℝ) :
      |∫ x, cdf (gaussianReal 0 1) ((y - x) / δ_sm) ∂(ν.map (S m)) -
        cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ_sm ^ 2))| ≤
        (1 / 4 : ℝ) * S_sup +
          ((4 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ β - 1) + 560 * B) * τ := by
    have hcdf_aem : AEStronglyMeasurable
        (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((y - x) / δ_sm)) (ν.map (S m)) :=
      ((cdf (gaussianReal 0 1)).mono.measurable.comp
        ((measurable_const.sub measurable_id).div_const δ_sm)).aestronglyMeasurable
    rw [integral_map hSm_meas.aemeasurable hcdf_aem]
    refine (abs_integral_cdf_smooth_sub_cubic_le (by positivity) hδ4 hclean y).trans ?_
    let α_ep : ℕ → ℝ := fun k ↦ τ ^ (1 + β) * ((2 : ℝ) ^ β) ^ k
    have hα_pos (k : ℕ) : 0 < α_ep k := by dsimp [α_ep]; positivity
    let ker_cub (j : ℕ) (ω : Ω) : ℝ :=
      ((|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) / σ j ω ^ 3) *
        Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
    let ker_v (j : ℕ) (ω : Ω) : ℝ :=
      (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
    have hα_tail_le (k : ℕ) (hk : k < K) :
        35 * α_ep k ^ (-(2 * δ - 1)) * (8 / h_sc k ^ 3) ≤
          280 * τ ^ (-(2 + 2 * δ)) := by
      have hδ_le_h : δ_sm ≤ h_sc k := by
        dsimp only [h_sc]
        have hpow : (2 : ℝ) ^ k ≤ δ_sm⁻¹ :=
          (pow_le_pow_right₀ one_le_two (by omega : k ≤ K - 1)).trans h2K1_le
        rwa [le_inv_comm₀ hδ_sm_pos (by positivity)]
      have hh_pos : 0 < h_sc k := hδ_sm_pos.trans_le hδ_le_h
      have hpow_hk : ((2 : ℝ) ^ β) ^ k = h_sc k ^ (-β) := by
        dsimp only [h_sc]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ β) k, ← Real.rpow_mul zero_le_two,
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have hα_rpow : α_ep k ^ (-(2 * δ - 1)) =
          τ ^ (-(2 * δ - β)) * h_sc k ^ (1 - β) := by
        dsimp only [α_ep]
        rw [hpow_hk, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hτ.le, ← Real.rpow_mul hh_pos.le]
        have he1 : (1 + β) * -(2 * δ - 1) = -(2 * δ - β) := by
          linear_combination -hβ_2δ
        have he2 : -β * -(2 * δ - 1) = 1 - β := by linear_combination hβ_2δ
        rw [he1, he2]
      have hhk_3 : h_sc k ^ (1 - β) / h_sc k ^ 3 = h_sc k ^ (-(2 + β)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast (h_sc k) 3, ← Real.rpow_neg hh_pos.le,
          ← Real.rpow_add hh_pos]
        congr 1; push_cast; ring
      have hhk_le : h_sc k ^ (-(2 + β)) ≤ τ ^ (-(2 + β)) := by
        calc h_sc k ^ (-(2 + β)) ≤ δ_sm ^ (-(2 + β)) := by
              rw [Real.rpow_neg hh_pos.le, Real.rpow_neg hδ_sm_pos.le]
              exact inv_anti₀ (by positivity)
                (Real.rpow_le_rpow hδ_sm_pos.le hδ_le_h (by positivity))
          _ = M₀ ^ (-(2 + β)) * τ ^ (-(2 + β)) := by
              dsimp only [δ_sm]; rw [Real.mul_rpow hM₀_pos.le hτ.le]
          _ ≤ 1 * τ ^ (-(2 + β)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num [M₀]) (by linarith)
          _ = τ ^ (-(2 + β)) := one_mul _
      calc 35 * α_ep k ^ (-(2 * δ - 1)) * (8 / h_sc k ^ 3)
          = 280 * τ ^ (-(2 * δ - β)) * (h_sc k ^ (1 - β) / h_sc k ^ 3) := by
            rw [hα_rpow]; ring
        _ = 280 * τ ^ (-(2 * δ - β)) * h_sc k ^ (-(2 + β)) := by rw [hhk_3]
        _ ≤ 280 * τ ^ (-(2 * δ - β)) * τ ^ (-(2 + β)) :=
            mul_le_mul_of_nonneg_left hhk_le (by positivity)
        _ = 280 * τ ^ (-(2 + 2 * δ)) := by
            rw [mul_assoc, ← Real.rpow_add hτ]; congr 2; ring
    have hj_decomp (j : ℕ) (hj : j < m) :
        35 * ∫ ω, ker_cub j ω ∂ν ≤
          (∑ k ∈ Finset.range K, 70 * α_ep k *
            ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) +
          280 * τ ^ (-(2 + 2 * δ)) * (2 * ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) := by
      have hd_int_2δ : Integrable (fun ω ↦ |d j ω| ^ (2 + 2 * δ)) ν :=
        Integrable.of_bound (((Real.continuous_rpow_const (by positivity)).comp
          continuous_abs).comp_stronglyMeasurable ((hd_sm j hj).mono (ℱ.le _))
          ).aestronglyMeasurable ((2 * τ) ^ (2 + 2 * δ)) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact Real.rpow_le_rpow (abs_nonneg _) (hd_bdd j hj ω) (by positivity))
      obtain ⟨hv_q_int, hv_q_le⟩ := integral_condExp_sq_rpow_le_rpow
        (q := 1 + δ) (by linarith) ((hd_sm j hj).mono (ℱ.le _))
        (by simpa [show 2 * (1 + δ) = 2 + 2 * δ by ring] using hd_int_2δ)
        ((hv_sm j hj).mono (ℱ.le j)) (fun ω ↦ (hv_bdd j hj ω).1) (hv_cond j hj)
      simp only [show 2 * (1 + δ) = 2 + 2 * δ by ring] at hv_q_le
      have hR1_sm : StronglyMeasurable[ℱ j] (R (j + 1)) := by
        rw [funext (hR_eq_sub (j + 1) (Nat.succ_le_of_lt hj))]
        let _ : MeasurableSpace Ω := ℱ j
        exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
          (hv_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
            (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
      have hσ_sm : StronglyMeasurable[ℱ j] (σ j) := by
        let _ : MeasurableSpace Ω := ℱ j
        exact Real.continuous_sqrt.comp_stronglyMeasurable
          (hR1_sm.add stronglyMeasurable_const)
      have hz_sm : StronglyMeasurable[ℱ j] (fun ω ↦ (y - S j ω) / σ j ω) := by
        let _ : MeasurableSpace Ω := ℱ j
        have hSj : StronglyMeasurable[ℱ j] (S j) :=
          Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
            (hd_sm i ((Finset.mem_range.mp hi).trans hj)).mono
              (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
        exact (stronglyMeasurable_const.sub hSj).div hσ_sm
      have hF3_sm : StronglyMeasurable[ℱ j]
          (fun ω ↦ (1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) := by
        let _ : MeasurableSpace Ω := ℱ j
        exact (stronglyMeasurable_const.div (hσ_sm.pow 3)).mul
          (Real.continuous_exp.comp_stronglyMeasurable
            (((hz_sm.pow 2).neg).div stronglyMeasurable_const))
      have hσ_ge_all (ω : Ω) : δ_sm ≤ σ j ω := (Real.sqrt_sq hδ_sm_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left
          (Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1)))
      have hF3_bdd (ω : Ω) :
          |(1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)| ≤ (δ_sm ^ 3)⁻¹ := by
        have hσ_p : 0 < σ j ω := hδ_sm_pos.trans_le (hσ_ge_all ω)
        have hex1 : Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((y - S j ω) / σ j ω)])
        rw [abs_mul, one_div, abs_inv, abs_of_pos (pow_pos hσ_p 3),
          abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (by positivity) hex1).trans
          (inv_anti₀ (pow_pos hδ_sm_pos 3) (pow_le_pow_left₀ hδ_sm_pos.le (hσ_ge_all ω) 3))
      have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
        Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable
          ((2 * τ) ^ 2) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
      have hv_int : Integrable (v j) ν :=
        Integrable.of_bound ((hv_sm j hj).mono (ℱ.le j)).aestronglyMeasurable
          ((2 * τ) ^ 2) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hv_bdd j hj ω).1]; exact (hv_bdd j hj ω).2)
      have hep_d2_eq (k : ℕ) :
          Integrable (fun ω ↦ if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then
            ((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
              Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0) ν ∧
          Integrable (fun ω ↦ if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ν ∧
          ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then
            ((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
              Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0) ∂ν =
          2 * ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν := by
        let E_k : Set Ω := {ω | τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω}
        have hEk_m : MeasurableSet[ℱ j] E_k := by
          rw [show E_k = {ω | τ_ep k ω ≤ j} ∩ {ω | τ_ep (k + 1) ω ≤ j}ᶜ by ext ω; simp [E_k]]
          exact (hτ_meas k j hj.le).inter (hτ_meas (k + 1) j hj.le).compl
        let Fk : Ω → ℝ := fun ω ↦
          if ω ∈ E_k then (1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0
        have hFk_sm : StronglyMeasurable[ℱ j] Fk :=
          hF3_sm.piecewise hEk_m stronglyMeasurable_const
        have hFk_bdd (ω : Ω) : |Fk ω| ≤ (δ_sm ^ 3)⁻¹ := by
          dsimp only [Fk]; split_ifs
          · exact hF3_bdd ω
          · rw [abs_zero]; positivity
        obtain ⟨hi_d, he_d⟩ := integral_mul_bdd_condExp_eq_local (ℱ.le j) hFk_sm hFk_bdd
          hd2_int (hv_cond j hj)
        obtain ⟨hi_v, _⟩ := integral_mul_bdd_condExp_eq_local (ℱ.le j) hFk_sm hFk_bdd
          hv_int Filter.EventuallyEq.rfl
        have hfn_sum : (fun ω ↦ if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then
            ((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
              Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0) =
            fun ω ↦ Fk ω * d j ω ^ 2 + Fk ω * v j ω := by
          ext ω; by_cases h : τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω <;>
            simp [Fk, E_k, h]; ring
        have hfn_v : (fun ω ↦ if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) =
            fun ω ↦ Fk ω * v j ω := by
          ext ω; by_cases h : τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω <;>
            simp [Fk, E_k, ker_v, h]; ring
        rw [hfn_sum, hfn_v]
        refine ⟨hi_d.add hi_v, hi_v, ?_⟩
        rw [integral_add hi_d hi_v, he_d]; ring
      have hker_cub_int : Integrable (ker_cub j) ν := by
        have hsm_k : StronglyMeasurable (ker_cub j) := by
          have h1 : StronglyMeasurable (fun ω ↦ |d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) :=
            ((continuous_abs.comp_stronglyMeasurable ((hd_sm j hj).mono (ℱ.le _))).pow 3).add
              ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 3 / 2)
                ).comp_stronglyMeasurable ((hv_sm j hj).mono (ℱ.le j)))
          have heq_kc : ker_cub j = fun ω ↦ (|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) *
              ((1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) := by
            ext ω; dsimp [ker_cub]; ring
          rw [heq_kc]; exact h1.mul (hF3_sm.mono (ℱ.le j))
        refine Integrable.of_bound hsm_k.aestronglyMeasurable
          (2 * (2 * τ) ^ 3 * (δ_sm ^ 3)⁻¹) (.of_forall fun ω ↦ ?_)
        have hd3 : |d j ω| ^ 3 ≤ (2 * τ) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 3
        have hv32 : v j ω ^ (3 / 2 : ℝ) ≤ (2 * τ) ^ 3 := by
          calc v j ω ^ (3 / 2 : ℝ) ≤ ((2 * τ) ^ 2) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (hv_bdd j hj ω).1 (hv_bdd j hj ω).2 (by positivity)
            _ = (2 * τ) ^ 3 := by
                rw [← Real.rpow_natCast (2 * τ) 2, ← Real.rpow_mul (by positivity),
                  show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
        have hnn : 0 ≤ |d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ) :=
          add_nonneg (pow_nonneg (abs_nonneg _) 3) (Real.rpow_nonneg (hv_bdd j hj ω).1 _)
        have hrew : ker_cub j ω = (|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) *
            ((1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) := by
          dsimp [ker_cub]; ring
        rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul (by linarith) (hF3_bdd ω) (abs_nonneg _) (by positivity)
      have hae_pt : ∀ᵐ ω ∂ν, 35 * ker_cub j ω ≤
          (∑ k ∈ Finset.range K, 35 * α_ep k *
            (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then
              ((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
                Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0)) +
          280 * τ ^ (-(2 + 2 * δ)) * (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ)) := by
        filter_upwards [htail_ae_zero j hj] with ω htail_ω
        by_cases hltK : j < τ_ep K ω
        · have hsum1 := hind_sum_eq j ω
          rw [ite_eq_left hltK] at hsum1
          have hlhs_eq : 35 * ker_cub j ω =
              ∑ k ∈ Finset.range K,
                if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then 35 * ker_cub j ω else 0 := by
            calc 35 * ker_cub j ω = (∑ k ∈ Finset.range K,
                  if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then (1 : ℝ) else 0) *
                  (35 * ker_cub j ω) := by rw [hsum1, one_mul]
              _ = _ := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
                  split_ifs <;> ring
          have hrhs_ind : 280 * τ ^ (-(2 + 2 * δ)) *
              (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ)) =
              ∑ k ∈ Finset.range K,
                if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then
                  280 * τ ^ (-(2 + 2 * δ)) * (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ))
                else 0 := by
            calc 280 * τ ^ (-(2 + 2 * δ)) * (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ))
                = (∑ k ∈ Finset.range K,
                    if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then (1 : ℝ) else 0) *
                    (280 * τ ^ (-(2 + 2 * δ)) *
                      (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ))) := by
                  rw [hsum1, one_mul]
              _ = _ := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
                  split_ifs <;> ring
          rw [hlhs_eq, hrhs_ind, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt := Finset.mem_range.mp hk
          split_ifs with hep
          · have hd_sp := pow_three_le_scalar_split (abs_nonneg (d j ω)) (hα_pos k) hδ_high
            rw [sq_abs] at hd_sp
            have hv_sp := pow_three_le_scalar_split (Real.sqrt_nonneg (v j ω))
              (hα_pos k) hδ_high
            rw [Real.sq_sqrt (hv_bdd j hj ω).1,
              show Real.sqrt (v j ω) ^ 3 = v j ω ^ (3 / 2 : ℝ) by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
                  ← Real.rpow_mul (hv_bdd j hj ω).1]; congr 1; norm_num,
              show Real.sqrt (v j ω) ^ (2 + 2 * δ) = v j ω ^ (1 + δ) by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hv_bdd j hj ω).1]
                congr 1; ring] at hv_sp
            have hσ_lo := (hσ_ep_bd k hk_lt j hj ω hep.1 hep.2).1
            have hh_pos : 0 < h_sc k := by dsimp [h_sc]; positivity
            have hσ_p : 0 < σ j ω := by linarith
            have hex1 : Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((y - S j ω) / σ j ω)])
            have hker_bd : (1 / σ j ω ^ 3) *
                Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 8 / h_sc k ^ 3 := by
              have h1 : (1 / σ j ω ^ 3) *
                  Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 / σ j ω ^ 3 :=
                mul_le_of_le_one_right (by positivity) hex1
              refine h1.trans ?_
              rw [div_le_div_iff₀ (pow_pos hσ_p 3) (pow_pos hh_pos 3)]
              have hp3 : (h_sc k / 2) ^ 3 ≤ σ j ω ^ 3 :=
                pow_le_pow_left₀ (by positivity) hσ_lo 3
              linarith
            have hnn_F : 0 ≤ (1 / σ j ω ^ 3) *
                Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) := by positivity
            have hnn_mom : 0 ≤ |d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ) :=
              add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (hv_bdd j hj ω).1 _)
            calc 35 * ker_cub j ω
                = 35 * (|d j ω| ^ 3 + v j ω ^ (3 / 2 : ℝ)) *
                    ((1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) := by
                  dsimp [ker_cub]; ring
              _ ≤ 35 * (α_ep k * (d j ω ^ 2 + v j ω) +
                    α_ep k ^ (-(2 * δ - 1)) * (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ))) *
                    ((1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) :=
                  mul_le_mul_of_nonneg_right (by linarith) hnn_F
              _ = 35 * α_ep k * (((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
                    Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) +
                  (35 * α_ep k ^ (-(2 * δ - 1)) *
                    ((1 / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8))) *
                    (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ)) := by ring
              _ ≤ 35 * α_ep k * (((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
                    Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) +
                  (280 * τ ^ (-(2 + 2 * δ))) *
                    (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ)) := by
                  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hnn_mom)
                  exact (mul_le_mul_of_nonneg_left hker_bd (by positivity)).trans
                    (hα_tail_le k hk_lt)
          · simp
        · rcases htail_ω (not_lt.mp hltK) with ⟨hd0, hv0⟩
          have hcub0 : ker_cub j ω = 0 := by
            dsimp [ker_cub]; rw [hd0, hv0, abs_zero, zero_pow (by norm_num),
              Real.zero_rpow (by positivity), add_zero, zero_div, zero_mul]
          rw [hcub0, mul_zero]
          refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (by positivity)
          split_ifs
          · refine mul_nonneg (by positivity) ?_
            have hσ_p : 0 < σ j ω := hδ_sm_pos.trans_le (hσ_ge_all ω)
            exact mul_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (hv_bdd j hj ω).1)
              (pow_pos hσ_p 3).le) (Real.exp_pos _).le
          · simp
      have hsum_ep_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, 35 * α_ep k *
          (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then
            ((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
              Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0)) ν :=
        integrable_finsetSum _ fun k _ ↦ (hep_d2_eq k).1.const_mul _
      have htail_int : Integrable (fun ω ↦
          280 * τ ^ (-(2 + 2 * δ)) * (|d j ω| ^ (2 + 2 * δ) + v j ω ^ (1 + δ))) ν :=
        (hd_int_2δ.add hv_q_int).const_mul _
      have hm_int := integral_mono_ae (hker_cub_int.const_mul 35)
        (hsum_ep_int.add htail_int) hae_pt
      rw [integral_const_mul] at hm_int
      have had1 := integral_add hsum_ep_int htail_int
      simp only [Pi.add_apply] at hm_int had1
      rw [had1, integral_finsetSum _ fun k _ ↦ (hep_d2_eq k).1.const_mul _,
        integral_const_mul, integral_add hd_int_2δ hv_q_int] at hm_int
      have hsum_eq : (∑ k ∈ Finset.range K, ∫ ω, 35 * α_ep k *
          (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then
            ((d j ω ^ 2 + v j ω) / σ j ω ^ 3) *
              Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0) ∂ν) =
          ∑ k ∈ Finset.range K, 70 * α_ep k *
            ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, (hep_d2_eq k).2.2]; ring
      rw [hsum_eq] at hm_int
      refine hm_int.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_left (by linarith [hv_q_le]) (by positivity)
    have hsum_all : 35 * ∑ j ∈ Finset.range m, ∫ ω, ker_cub j ω ∂ν ≤
        (∑ k ∈ Finset.range K, 70 * α_ep k * ∑ j ∈ Finset.range m,
          ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) +
        560 * B * τ := by
      calc 35 * ∑ j ∈ Finset.range m, ∫ ω, ker_cub j ω ∂ν
          = ∑ j ∈ Finset.range m, 35 * ∫ ω, ker_cub j ω ∂ν := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.range m,
              ((∑ k ∈ Finset.range K, 70 * α_ep k *
                  ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) +
                280 * τ ^ (-(2 + 2 * δ)) * (2 * ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν)) :=
            Finset.sum_le_sum fun j hj ↦ hj_decomp j (Finset.mem_range.mp hj)
        _ = (∑ k ∈ Finset.range K, 70 * α_ep k * ∑ j ∈ Finset.range m,
              ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) +
            560 * τ ^ (-(2 + 2 * δ)) * ∑ j ∈ Finset.range m,
              ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1
            · exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (∑ k ∈ Finset.range K, 70 * α_ep k * ∑ j ∈ Finset.range m,
              ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) +
            560 * τ ^ (-(2 + 2 * δ)) * (B * τ ^ (3 + 2 * δ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hmom.le (by positivity))
        _ = _ := by
            congr 1
            rw [show 560 * τ ^ (-(2 + 2 * δ)) * (B * τ ^ (3 + 2 * δ)) =
              560 * B * (τ ^ (-(2 + 2 * δ)) * τ ^ (3 + 2 * δ)) by ring,
              ← Real.rpow_add hτ,
              show -(2 + 2 * δ) + (3 + 2 * δ) = (1 : ℝ) by ring, Real.rpow_one]
    have hep_k_le (k : ℕ) (hk : k < K) :
        70 * α_ep k * (∑ j ∈ Finset.range m,
          ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) ≤
        1146600000000 * τ ^ (1 + β) * ((2 : ℝ) ^ β) ^ k +
          327600000000 * S_sup * τ ^ (1 + β) * ((2 : ℝ) ^ (1 + β)) ^ k := by
      have hh_pos : 0 < h_sc k := by dsimp [h_sc]; positivity
      have hδ_le_h : δ_sm ≤ h_sc k := by
        dsimp only [h_sc]
        have hpow : (2 : ℝ) ^ k ≤ δ_sm⁻¹ :=
          (pow_le_pow_right₀ one_le_two (by omega : k ≤ K - 1)).trans h2K1_le
        rwa [le_inv_comm₀ hδ_sm_pos (by positivity)]
      have h2τ_h : 2 * τ ≤ h_sc k := (by linarith : 2 * τ ≤ δ_sm).trans hδ_le_h
      have hbd := sum_epoch_integral_le_fractional hδ hτ hh_pos h2τ_h hclean hmom y
        (τ_ep k) (τ_ep (k + 1)) (fun ω ↦ ⟨hτ_mono k ω, (hτ_mem (k + 1) ω).1⟩)
        (hτ_meas k) (hτ_meas (k + 1))
        (fun ω ↦ by have := (hτ_mem k ω).2; simpa [a_th, hk] using this)
        (hσ_ep_bd k hk)
      have hmul_bd := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 70 * α_ep k)
      refine hmul_bd.trans_eq ?_
      dsimp only [α_ep, h_sc, S_sup]
      have h21β : ((2 : ℝ) ^ β) ^ k * (2 : ℝ) ^ k = ((2 : ℝ) ^ (1 + β)) ^ k := by
        rw [← mul_pow, show (2 : ℝ) ^ β * 2 = (2 : ℝ) ^ β * (2 : ℝ) ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add two_pos, add_comm]
      have hinv_k := mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0))
      rw [div_inv_eq_mul]
      linear_combination
        (327600000000 * haeuslerCleanSup δ B τ * τ ^ (1 + β)) * h21β +
          (1146600000000 * τ ^ (1 + β) * ((2 : ℝ) ^ β) ^ k) * hinv_k
    have hgeom1 : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ β) ^ k ≤
        (2 / ((2 : ℝ) ^ β - 1)) * τ ^ (-β) := by
      have hg := geom_sum_eq (x := (2 : ℝ) ^ β) (ne_of_gt h2β_gt1) K
      rw [hg, show (2 / ((2 : ℝ) ^ β - 1)) * τ ^ (-β) =
        (2 * τ ^ (-β)) / ((2 : ℝ) ^ β - 1) by ring,
        div_le_div_iff_of_pos_right h2β_sub_pos]
      have hpowK : ((2 : ℝ) ^ β) ^ K = (2 : ℝ) ^ β * (((2 : ℝ) ^ (K - 1)) ^ β) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
        rw [← Real.rpow_natCast ((2 : ℝ) ^ β) (K - 1), ← Real.rpow_mul zero_le_two,
          mul_comm β, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hle_δ : ((2 : ℝ) ^ (K - 1)) ^ β ≤ (δ_sm⁻¹) ^ β :=
        Real.rpow_le_rpow (by positivity) h2K1_le hβ_pos.le
      have h2β_le2 : (2 : ℝ) ^ β ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hβ_lt1.le).trans_eq (Real.rpow_one 2)
      have hδ_inv_β : (δ_sm⁻¹) ^ β ≤ τ ^ (-β) := by
        dsimp only [δ_sm]
        rw [mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
        have hm0 : (M₀⁻¹) ^ β ≤ 1 :=
          Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (by norm_num [M₀]))
            hβ_pos.le
        nlinarith [Real.rpow_pos_of_pos hτ (-β)]
      calc ((2 : ℝ) ^ β) ^ K - 1 ≤ ((2 : ℝ) ^ β) ^ K := by linarith
        _ = (2 : ℝ) ^ β * (((2 : ℝ) ^ (K - 1)) ^ β) := hpowK
        _ ≤ 2 * τ ^ (-β) := mul_le_mul h2β_le2 (hle_δ.trans hδ_inv_β) (by positivity)
            zero_le_two
    have hgeom2 : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (1 + β)) ^ k ≤
        4 * M₀⁻¹ * τ ^ (-(1 + β)) := by
      have h21β_gt2 : 2 < (2 : ℝ) ^ (1 + β) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ < (2 : ℝ) ^ (1 + β) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      have hg := geom_sum_eq (x := (2 : ℝ) ^ (1 + β)) (by linarith) K
      have hden_ge1 : 1 ≤ (2 : ℝ) ^ (1 + β) - 1 := by linarith
      have hpowK : ((2 : ℝ) ^ (1 + β)) ^ K =
          (2 : ℝ) ^ (1 + β) * (((2 : ℝ) ^ (K - 1)) ^ (1 + β)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + β)) (K - 1), ← Real.rpow_mul zero_le_two,
          mul_comm (1 + β), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have h21β_le4 : (2 : ℝ) ^ (1 + β) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + β) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 4 := by norm_num
      have hle_δ : ((2 : ℝ) ^ (K - 1)) ^ (1 + β) ≤ (δ_sm⁻¹) ^ (1 + β) :=
        Real.rpow_le_rpow (by positivity) h2K1_le (by positivity)
      have hδ_inv : (δ_sm⁻¹) ^ (1 + β) ≤ M₀⁻¹ * τ ^ (-(1 + β)) := by
        dsimp only [δ_sm]
        rw [mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le,
          Real.inv_rpow hM₀_pos.le, ← Real.rpow_neg hM₀_pos.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num [M₀]) (by linarith)).trans_eq
          (Real.rpow_neg_one M₀)
      calc ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (1 + β)) ^ k
          = (((2 : ℝ) ^ (1 + β)) ^ K - 1) / ((2 : ℝ) ^ (1 + β) - 1) := hg
        _ ≤ ((2 : ℝ) ^ (1 + β)) ^ K - 1 :=
            div_le_self (sub_nonneg.mpr
              (one_le_pow₀ (by linarith : 1 ≤ (2 : ℝ) ^ (1 + β)))) hden_ge1
        _ ≤ ((2 : ℝ) ^ (1 + β)) ^ K := by linarith
        _ = (2 : ℝ) ^ (1 + β) * (((2 : ℝ) ^ (K - 1)) ^ (1 + β)) := hpowK
        _ ≤ 4 * (M₀⁻¹ * τ ^ (-(1 + β))) :=
            mul_le_mul h21β_le4 (hle_δ.trans hδ_inv) (by positivity) (by positivity)
        _ = 4 * M₀⁻¹ * τ ^ (-(1 + β)) := by ring
    have hsum_k_tot :
        (∑ k ∈ Finset.range K, 70 * α_ep k * ∑ j ∈ Finset.range m,
          ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) ≤
          ((4 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ β - 1)) * τ + (1 / 4 : ℝ) * S_sup := by
      have h1 : (∑ k ∈ Finset.range K, 70 * α_ep k * ∑ j ∈ Finset.range m,
          ∫ ω, (if τ_ep k ω ≤ j ∧ j < τ_ep (k + 1) ω then ker_v j ω else 0) ∂ν) ≤
          1146600000000 * τ ^ (1 + β) * (∑ k ∈ Finset.range K, ((2 : ℝ) ^ β) ^ k) +
          327600000000 * S_sup * τ ^ (1 + β) *
            (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (1 + β)) ^ k) := by
        calc _ ≤ ∑ k ∈ Finset.range K,
              (1146600000000 * τ ^ (1 + β) * ((2 : ℝ) ^ β) ^ k +
                327600000000 * S_sup * τ ^ (1 + β) * ((2 : ℝ) ^ (1 + β)) ^ k) :=
            Finset.sum_le_sum fun k hk ↦ hep_k_le k (Finset.mem_range.mp hk)
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have ht1 : 1146600000000 * τ ^ (1 + β) *
          (∑ k ∈ Finset.range K, ((2 : ℝ) ^ β) ^ k) ≤
          ((4 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ β - 1)) * τ := by
        calc 1146600000000 * τ ^ (1 + β) * (∑ k ∈ Finset.range K, ((2 : ℝ) ^ β) ^ k)
            ≤ 1146600000000 * τ ^ (1 + β) * ((2 / ((2 : ℝ) ^ β - 1)) * τ ^ (-β)) :=
              mul_le_mul_of_nonneg_left hgeom1 (by positivity)
          _ = (2293200000000 / ((2 : ℝ) ^ β - 1)) * (τ ^ (1 + β) * τ ^ (-β)) := by ring
          _ = (2293200000000 / ((2 : ℝ) ^ β - 1)) * τ := by
              rw [← Real.rpow_add hτ, show (1 + β) + -β = (1 : ℝ) by ring, Real.rpow_one]
          _ ≤ ((4 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ β - 1)) * τ := by
              refine mul_le_mul_of_nonneg_right ?_ hτ.le
              exact div_le_div_of_nonneg_right (by norm_num) h2β_sub_pos.le
      have ht2 : 327600000000 * S_sup * τ ^ (1 + β) *
          (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (1 + β)) ^ k) ≤ (1 / 4 : ℝ) * S_sup := by
        calc 327600000000 * S_sup * τ ^ (1 + β) *
              (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (1 + β)) ^ k)
            ≤ 327600000000 * S_sup * τ ^ (1 + β) * (4 * M₀⁻¹ * τ ^ (-(1 + β))) :=
              mul_le_mul_of_nonneg_left hgeom2 (by positivity)
          _ = (1310400000000 * M₀⁻¹) * S_sup * (τ ^ (1 + β) * τ ^ (-(1 + β))) := by ring
          _ = (1310400000000 * M₀⁻¹) * S_sup := by
              rw [← Real.rpow_add hτ, show (1 + β) + -(1 + β) = (0 : ℝ) by ring,
                Real.rpow_zero, mul_one]
          _ ≤ (1 / 4 : ℝ) * S_sup := by
              refine mul_le_mul_of_nonneg_right ?_ hS_nn
              norm_num [M₀]
      linarith
    linarith [hsum_all, hsum_k_tot]
  have hdesm := kolmogorovSmirnovDist_le_of_gaussian_smooth_linear hδ_sm_pos hsmooth
  exact hdesm.trans_eq (by dsimp only [C_half, δ_sm, M₀]; ring)

/-- **Logarithm-free linear bound on `ProbabilityTheory.haeuslerCleanSup`**: for every `0 < δ`,
`0 < B`, and `0 < τ`, `haeuslerCleanSup δ B τ ≤ haeuslerCleanConst δ B * τ`. -/
theorem haeuslerCleanSup_le {δ B τ : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hτ : 0 < τ) :
    haeuslerCleanSup δ B τ ≤ haeuslerCleanConst δ B * τ := by
  have hconst_pos := haeuslerCleanConst_pos δ B
  have hconst_ge_base : (10 ^ 14 : ℝ) + 2240 * B ≤ haeuslerCleanConst δ B := by
    rw [haeuslerCleanConst_def, ite_eq_right (not_le.mpr hδ), max_eq_left hB.le]
    have hexp_pos : 0 < 1 / (2 * max δ (1 / 2)) := by positivity
    have hsub_pos : 0 < (2 : ℝ) ^ (1 / (2 * max δ (1 / 2))) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow one_lt_two hexp_pos)
    have hterm_nn : 0 ≤ (16 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ (1 / (2 * max δ (1 / 2))) - 1) := by
      positivity
    linarith
  rcases le_or_gt ((32 * 10 ^ 12 : ℝ)⁻¹) τ with hlarge | hsmall
  · calc haeuslerCleanSup δ B τ ≤ 1 := haeuslerCleanSup_le_one δ B τ
      _ = (32 * 10 ^ 12 : ℝ) * (32 * 10 ^ 12 : ℝ)⁻¹ := by norm_num
      _ ≤ haeuslerCleanConst δ B * τ := by
          refine mul_le_mul ?_ hlarge (by positivity) hconst_pos.le
          linarith
  · rcases le_or_gt δ (1 / 2) with hδ_low | hδ_high
    · exact haeuslerCleanSup_le_low hδ hB hτ hδ_low hconst_ge_base
    · have hself_bd := haeuslerCleanSup_self_bound_high hδ hB hτ hsmall hδ_high
      set C_half : ℝ :=
        (8 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ (1 / (2 * δ)) - 1) + 1120 * B + 48 * 10 ^ 12
      have hS_le_2C : haeuslerCleanSup δ B τ ≤ 2 * C_half * τ := by linarith [hself_bd]
      refine hS_le_2C.trans (mul_le_mul_of_nonneg_right ?_ hτ.le)
      dsimp only [C_half]
      rw [haeuslerCleanConst_def, ite_eq_right (not_le.mpr hδ), max_eq_left hδ_high.le,
        max_eq_left hB.le]
      have hdiv_eq : 2 * ((8 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ (1 / (2 * δ)) - 1)) =
          (16 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ (1 / (2 * δ)) - 1) := by ring
      linarith

/-- **Clean fractional-moment martingale Berry–Esseen inequality**: for any clean `(2 * τ)`-bounded
unit-predictable-QV martingale difference sequence `(d, v)` on an arbitrary probability space
`Ω : Type*` (`0 < δ`, `0 < B`, `0 < τ`) satisfying
`∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν < B * τ ^ (3 + 2 * δ)`, the Kolmogorov–Smirnov
distance of `∑ j < m, d j` to `gaussianReal 0 1` is at most `haeuslerCleanConst δ B * τ`. -/
theorem kolmogorovSmirnovDist_clean_fractional_martingale_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ} {m : ℕ} {δ B τ : ℝ}
    (hδ : 0 < δ) (hB : 0 < B) (hτ : 0 < τ)
    (hclean : IsCleanUnitQVMartingale m (2 * τ) ν ℱ d v)
    (hmom : (∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) < B * τ ^ (3 + 2 * δ)) :
    kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) (gaussianReal 0 1) ≤
      haeuslerCleanConst δ B * τ :=
  (kolmogorovSmirnovDist_le_haeuslerCleanSup hδ hclean hmom).trans
    (haeuslerCleanSup_le hδ hB hτ)

end CleanBound

/-! ### Section 4: Non-vacuity witness on `Bool` across both regimes `δ ≤ 1 / 2` and `δ > 1 / 2` -/

section Witness

/-- Non-vacuity witness on `Bool`: a non-constant centered Rademacher step on `Bool` satisfies
`IsCleanUnitQVMartingale` and the strict fractional-moment hypothesis of
`ProbabilityTheory.kolmogorovSmirnovDist_clean_fractional_martingale_le` simultaneously across both
the direct low-moment regime (`δ = 1 / 4`) and the dyadic epoch regime (`δ = 1`) with strictly
positive Kolmogorov–Smirnov distance. -/
theorem exists_nontrivial_fractionalHeatSmoothing_bool :
    ∃ (ν : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d v : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure ν ∧
      (∃ b₁ b₂ : Bool, d 0 b₁ ≠ d 0 b₂) ∧
      IsCleanUnitQVMartingale 1 (2 * 1) ν ℱ d v ∧
      0 < kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, d j ω))
        (gaussianReal 0 1) ∧
      ∀ δ ∈ ({(1 / 4 : ℝ), (1 : ℝ)} : Set ℝ),
        (∑ j ∈ Finset.range 1, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) < 2 * (1 : ℝ) ^ (3 + 2 * δ) ∧
        kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, d j ω))
          (gaussianReal 0 1) ≤ haeuslerCleanConst δ 2 * 1 := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, ← two_mul, ENNReal.mul_inv_cancel]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with h1 h2
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let d : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then (if b then 1 else -1) else 0
  let v : ℕ → Bool → ℝ := fun n _ ↦ if n = 0 then 1 else 0
  have hclean : IsCleanUnitQVMartingale 1 (2 * 1) ν ℱ d v := by
    refine (isCleanUnitQVMartingale_iff 1 (2 * 1) ν ℱ d v).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j _; have htop : ℱ (j + 1) = ⊤ := by simp [ℱ]
      rw [htop]; exact StronglyMeasurable.of_discrete
    · intro j hj b; obtain rfl := Nat.lt_one_iff.mp hj; cases b <;> norm_num [d]
    · intro j hj; obtain rfl := Nat.lt_one_iff.mp hj
      change ν[d 0 | ⊥] =ᵐ[ν] 0; rw [condExp_bot]
      have hint0 : ∫ b, d 0 b ∂ν = 0 := by
        rw [integral_fintype .of_finite, Fintype.sum_bool]
        simp [ν, d, Measure.real_def]
      rw [hint0]; exact EventuallyEq.rfl
    · intro j hj; obtain rfl := Nat.lt_one_iff.mp hj
      exact stronglyMeasurable_const
    · intro j hj _; obtain rfl := Nat.lt_one_iff.mp hj; norm_num [v]
    · intro j hj; obtain rfl := Nat.lt_one_iff.mp hj
      have hsq : (fun b : Bool ↦ d 0 b ^ 2) = fun _ ↦ (1 : ℝ) := by ext b; cases b <;> simp [d]
      rw [hsq, show v 0 = fun _ ↦ (1 : ℝ) from rfl, condExp_const (ℱ.le 0) (1 : ℝ)]
    · intro _; simp [v]
  have hks_pos : 0 < kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, d j ω))
      (gaussianReal 0 1) := by
    have hcdf_map0 : cdf (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, d j ω)) (1 / 2) = 1 / 2 := by
      rw [cdf_eq_real, map_measureReal_apply (Measurable.of_discrete) measurableSet_Iic]
      have hpre : ((fun ω : Bool ↦ ∑ j ∈ Finset.range 1, d j ω) ⁻¹' Set.Iic (1 / 2 : ℝ)) =
          {false} := by ext b; cases b <;> simp [d] <;> norm_num
      rw [hpre]; simp [ν, Measure.real_def]
    have hcdf_g_gt : 1 / 2 < cdf (gaussianReal 0 1) (1 / 2) := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (ν.map (fun ω ↦ ∑ j ∈ Finset.range 1, d j ω)) (gaussianReal 0 1) (1 / 2)
    rw [hcdf_map0] at hle
    have : 0 < |1 / 2 - cdf (gaussianReal 0 1) (1 / 2)| := abs_pos.mpr (by linarith)
    linarith
  refine ⟨ν, ℱ, d, v, inferInstance, hprob, ⟨true, false, by simp [d]; norm_num⟩,
    hclean, hks_pos, ?_⟩
  intro δ hδ_mem
  have hδ_pos : 0 < δ := by rcases hδ_mem with rfl | rfl <;> norm_num
  have hmom :
      (∑ j ∈ Finset.range 1, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) < 2 * (1 : ℝ) ^ (3 + 2 * δ) := by
    rw [Finset.sum_range_one, Real.one_rpow, mul_one]
    have hfn : (fun ω : Bool ↦ |d 0 ω| ^ (2 + 2 * δ)) = fun _ ↦ (1 : ℝ) := by
      ext b; cases b <;> simp [d]
    rw [hfn, integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  exact ⟨hmom, kolmogorovSmirnovDist_clean_fractional_martingale_le hδ_pos two_pos one_pos
    hclean hmom⟩

end Witness

end ProbabilityTheory

end
