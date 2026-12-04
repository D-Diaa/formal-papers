module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.HeatSmoothing
public import PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.Reduction
public import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference

import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Quantitative Kolmogorov–Smirnov Gaussian Approximation for Martingale Difference Arrays

This module completes the proof of the Bolthausen–Fan quantitative martingale Berry–Esseen theorem
building on `PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.Reduction` and
`PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.HeatSmoothing`. It establishes
Bolthausen's inductive $O(\varepsilon \log(2 + \varepsilon^{-1}))$ Kolmogorov–Smirnov bound for
clean unit-predictable-quadratic-variation $\varepsilon$-bounded martingale difference sequences via
dyadic predictable stopping epochs and weighted Doob–Burkholder $L^4$ localization, and combines it
with the Stage 1 $L^4$ truncation and Rademacher-padding reduction to obtain explicit quantitative
Berry–Esseen rates for general bounded martingale difference sequences and
`ProbabilityTheory.IsMartingaleDiffArray` rows, together with a `[Nontrivial]` Rademacher
non-vacuity witness.

## Main declarations

- `ProbabilityTheory.bolthausenSup_le`: Bolthausen's inductive bound
  `bolthausenSup ε ≤ (2 * 10 ^ 13) * ε * Real.log (2 + ε⁻¹)` for every `0 < ε`.
- `ProbabilityTheory.kolmogorovSmirnovDist_martingale_sum_gaussianReal_le_of_ae_eq_one`: unit
  predictable quadratic variation martingale Berry–Esseen inequality with rate
  `O(ε * log (2 + ε⁻¹))`.
- `ProbabilityTheory.kolmogorovSmirnovDist_martingale_sum_gaussianReal_le`: general quantitative
  martingale Berry–Esseen theorem (Bolthausen 1982 / Fan 2019 at `p = 2` for bounded increments)
  with explicit quadratic-variation and maximal fourth-moment error terms.
- `ProbabilityTheory.kolmogorovSmirnovDist_martingale_sum_gaussianReal_le_of_bdd`: simplified
  corollary replacing the maximal fourth-moment integral by `ε ^ 4`.
- `ProbabilityTheory.IsMartingaleDiffArray.kolmogorovSmirnovDist_sum_gaussianReal_le`: row-level
  corollary for `ProbabilityTheory.IsMartingaleDiffArray` expressed via
  `ProbabilityTheory.rowPredictableQuadVar`.
- `ProbabilityTheory.exists_nontrivial_martingale_berry_esseen_witness`: `[Nontrivial]` Rademacher
  non-vacuity witness verifying all hypotheses of the unit-QV and general martingale Berry–Esseen
  theorems simultaneously.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Stage 2: Dyadic Predictable Epochs and Bolthausen's Inductive Bound -/

section BolthausenInduction

private lemma exp_neg_div_eight_le {y s σ h : ℝ} (hh : 0 < h) (hσ_lo : h / 2 ≤ σ)
    (hσ_hi : σ ≤ 2 * h) :
    Real.exp (-((y - s) / σ) ^ 2 / 8) ≤ 2048 * (1 + ((y - s) / h) ^ 4)⁻¹ := by
  have hσ_pos : 0 < σ := by linarith
  set u : ℝ := |y - s| / h
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hz_ge : u / 2 ≤ |(y - s) / σ| := by
    dsimp only [u]; rw [abs_div, abs_of_pos hσ_pos, div_div, div_le_div_iff₀ (by positivity) hσ_pos]
    nlinarith [abs_nonneg (y - s)]
  have hexp_ge : 1 + u ^ 4 / 2048 ≤ Real.exp (((y - s) / σ) ^ 2 / 8) := by
    have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (u ^ 2 / 32)) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h1
    have h2 : 1 + u ^ 4 / 2048 ≤ Real.exp (u ^ 2 / 32) := by
      have hsq : (u ^ 2 / 32) ^ 2 / (2 : ℕ) = u ^ 4 / 2048 := by push_cast; ring
      linarith [show (0 : ℝ) ≤ u ^ 2 / 32 by positivity]
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hz2 : (u / 2) ^ 2 ≤ ((y - s) / σ) ^ 2 := by
      rw [← sq_abs ((y - s) / σ)]; exact pow_le_pow_left₀ (by positivity) hz_ge 2
    linarith
  have h1u : 1 + u ^ 4 = 1 + ((y - s) / h) ^ 4 := by
    dsimp only [u]; rw [div_pow, show |y - s| ^ 4 = (|y - s| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [← h1u, show -((y - s) / σ) ^ 2 / 8 = -(((y - s) / σ) ^ 2 / 8) by ring, Real.exp_neg,
    le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.exp_pos (((y - s) / σ) ^ 2 / 8)]

private lemma inv_one_add_pow_four_shift_le {a b : ℝ} (ha : 0 ≤ a) :
    (1 + (a - b) ^ 4)⁻¹ ≤ 16 * (1 + a ^ 4)⁻¹ + 16 * (1 + a ^ 4)⁻¹ * b ^ 4 := by
  have hb4 : 0 ≤ b ^ 4 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring]; positivity
  rcases le_or_gt b (a / 2) with hle | hgt
  · have hdiff : a / 2 ≤ |a - b| := by rw [le_abs]; left; linarith
    have hp4 : (a / 2) ^ 4 ≤ (a - b) ^ 4 := by
      rw [show (a - b) ^ 4 = (|a - b| ^ 2) ^ 2 by rw [sq_abs]; ring, ← pow_mul]
      exact pow_le_pow_left₀ (by positivity) hdiff 4
    have h1 : (1 + (a - b) ^ 4)⁻¹ ≤ 16 * (1 + a ^ 4)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith
    have hnn : 0 ≤ 16 * (1 + a ^ 4)⁻¹ * b ^ 4 := by positivity
    linarith
  · have hp4 : a ^ 4 ≤ 16 * b ^ 4 := by
      have h2b : a ≤ 2 * b := by linarith
      calc a ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ ha h2b 4
        _ = 16 * b ^ 4 := by ring
    have h1 : (1 + (a - b) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      linarith [pow_nonneg (sq_nonneg (a - b)) 2,
        show (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 by ring])
    have h2 : (1 : ℝ) ≤ (1 + a ^ 4)⁻¹ + 16 * (1 + a ^ 4)⁻¹ * b ^ 4 := by
      have hpos : (0 : ℝ) < 1 + a ^ 4 := by positivity
      rw [show (1 + a ^ 4)⁻¹ + 16 * (1 + a ^ 4)⁻¹ * b ^ 4 =
        (1 + 16 * b ^ 4) / (1 + a ^ 4) by ring, one_le_div hpos]
      linarith
    linarith [show (0 : ℝ) ≤ (1 + a ^ 4)⁻¹ by positivity]

private lemma sum_epoch_integral_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ}
    {m : ℕ} {ε δ h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hε_h : ε ≤ h)
    (hclean : IsCleanUnitQVMartingale m ε ν ℱ d v) (y : ℝ)
    (τ₀ τ₁ : Ω → ℕ) (hτ_le : ∀ ω, τ₀ ω ≤ τ₁ ω ∧ τ₁ ω ≤ m)
    (hτ₀_meas : ∀ j ≤ m, MeasurableSet[ℱ j] {ω | τ₀ ω ≤ j})
    (hτ₁_meas : ∀ j ≤ m, MeasurableSet[ℱ j] {ω | τ₁ ω ≤ j})
    (hR_τ₀ : ∀ ω, (∑ i ∈ Finset.Ico (τ₀ ω) m, v i ω) ≤ h ^ 2)
    (hσ_bd : ∀ j < m, ∀ ω, τ₀ ω ≤ j → j < τ₁ ω →
      h / 2 ≤ Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) m, v i ω) + δ ^ 2) ∧
      Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) m, v i ω) + δ ^ 2) ≤ 2 * h) :
    let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d i ω
    let σ : ℕ → Ω → ℝ := fun j ω ↦ Real.sqrt ((∑ i ∈ Finset.Ico (j + 1) m, v i ω) + δ ^ 2)
    ∑ j ∈ Finset.range m, ∫ ω,
      (if τ₀ ω ≤ j ∧ j < τ₁ ω then
        (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0) ∂ν ≤
      (390000000 / h) * (42 * h + 12 * bolthausenSup ε) := by
  intro S σ
  rcases (isCleanUnitQVMartingale_iff m ε ν ℱ d v).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  have hlt_τ₀ (j : ℕ) (hj : j < m) : MeasurableSet[ℱ j] {ω | j < τ₀ ω} := by
    rw [show {ω : Ω | j < τ₀ ω} = {ω | τ₀ ω ≤ j}ᶜ by ext ω; simp]
    exact (hτ₀_meas j hj.le).compl
  have hep_meas (j : ℕ) (hj : j < m) : MeasurableSet[ℱ j] {ω | τ₀ ω ≤ j ∧ j < τ₁ ω} := by
    rw [show {ω : Ω | τ₀ ω ≤ j ∧ j < τ₁ ω} = {ω | τ₀ ω ≤ j} ∩ {ω | τ₁ ω ≤ j}ᶜ by ext ω; simp]
    exact (hτ₀_meas j hj.le).inter (hτ₁_meas j hj.le).compl
  let d_pre : ℕ → Ω → ℝ := fun j ω ↦ if j < τ₀ ω then d j ω else 0
  let v_pre : ℕ → Ω → ℝ := fun j ω ↦ if j < τ₀ ω then v j ω else 0
  have hd_pre_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ (j + 1)] (d_pre j) :=
    (hd_sm j hj).piecewise (ℱ.mono (Nat.le_succ j) _ (hlt_τ₀ j hj)) stronglyMeasurable_const
  have hv_pre_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (v_pre j) :=
    (hv_sm j hj).piecewise (hlt_τ₀ j hj) stronglyMeasurable_const
  have hind_mul (j : ℕ) (hj : j < m) :
      ν[d_pre j | ℱ j] =ᵐ[ν] 0 ∧ ν[fun ω ↦ d_pre j ω ^ 2 | ℱ j] =ᵐ[ν] v_pre j := by
    let ind : Ω → ℝ := {ω | j < τ₀ ω}.indicator (fun _ ↦ (1 : ℝ))
    have hind_sm : StronglyMeasurable[ℱ j] ind := by
      let _ : MeasurableSpace Ω := ℱ j; exact stronglyMeasurable_const.indicator (hlt_τ₀ j hj)
    have hind_bdd (ω : Ω) : ‖ind ω‖ ≤ 1 := by
      dsimp only [ind]; by_cases h : j < τ₀ ω <;> simp [h]
    have hd_int : Integrable (d j) ν :=
      Integrable.of_bound ((hd_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable ε
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd j hj ω))
    have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
      Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable (ε ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
    have heq1 : d_pre j = fun ω ↦ ind ω * d j ω := by
      ext ω; dsimp only [d_pre, ind]; by_cases h : j < τ₀ ω <;> simp [h]
    have heq2 : (fun ω ↦ d_pre j ω ^ 2) = fun ω ↦ ind ω * d j ω ^ 2 := by
      ext ω; dsimp only [d_pre, ind]; by_cases h : j < τ₀ ω <;> simp [h]
    refine ⟨?_, ?_⟩
    · rw [heq1]
      exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) hind_sm hd_int 1
        (.of_forall hind_bdd)).trans ((hd_cond j hj).mono fun _ hω ↦ by simp [hω])
    · rw [heq2]
      exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) hind_sm hd2_int 1
        (.of_forall hind_bdd)).trans ((hv_cond j hj).mono fun ω hω ↦ by
          dsimp only [ContinuousLinearMap.mul_apply', v_pre, ind]
          by_cases h : j < τ₀ ω <;> simp [h, hω])
  have hS_τ₀_eq (ω : Ω) : S (τ₀ ω) ω = ∑ j ∈ Finset.range m, d_pre j ω := by
    have hτm : τ₀ ω ≤ m := (hτ_le ω).1.trans (hτ_le ω).2
    rw [← Finset.sum_range_add_sum_Ico _ hτm]
    have h1 : ∑ j ∈ Finset.range (τ₀ ω), d_pre j ω = S (τ₀ ω) ω :=
      Finset.sum_congr rfl fun j hj ↦ by simp [d_pre, Finset.mem_range.mp hj]
    have h2 : ∑ j ∈ Finset.Ico (τ₀ ω) m, d_pre j ω = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [d_pre, not_lt.mpr (Finset.mem_Ico.mp hj).1]
    rw [h1, h2, add_zero]
  have hv_pre_sum (ω : Ω) :
      1 - ∑ j ∈ Finset.range m, v_pre j ω = ∑ i ∈ Finset.Ico (τ₀ ω) m, v i ω := by
    have hτm : τ₀ ω ≤ m := (hτ_le ω).1.trans (hτ_le ω).2
    have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ v i ω) hτm
    have hpre_eq : ∑ j ∈ Finset.range m, v_pre j ω = ∑ j ∈ Finset.range (τ₀ ω), v j ω := by
      rw [← Finset.sum_range_add_sum_Ico _ hτm]
      have h1 : ∑ j ∈ Finset.range (τ₀ ω), v_pre j ω = ∑ j ∈ Finset.range (τ₀ ω), v j ω :=
        Finset.sum_congr rfl fun j hj ↦ by simp [v_pre, Finset.mem_range.mp hj]
      have h2 : ∑ j ∈ Finset.Ico (τ₀ ω) m, v_pre j ω = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [v_pre, not_lt.mpr (Finset.mem_Ico.mp hj).1]
      rw [h1, h2, add_zero]
    linarith [hv_sum ω]
  let G : Ω → ℝ := fun ω ↦ (1 + ((y - ∑ j ∈ Finset.range m, d_pre j ω) / h) ^ 4)⁻¹
  have hG_int_le : ∫ ω, G ω ∂ν ≤ 42 * h + 12 * bolthausenSup ε :=
    integral_inv_one_add_pow_four_le_of_pad hε hh hd_pre_sm
      (fun j hj ω ↦ by dsimp [d_pre]; split_ifs <;> [exact hd_bdd j hj ω; simp [hε.le]])
      (fun j hj ↦ (hind_mul j hj).1) hv_pre_sm
      (fun j hj ω ↦ by
        dsimp [v_pre]; split_ifs <;> [exact hv_bdd j hj ω; exact ⟨le_rfl, sq_nonneg ε⟩])
      (fun j hj ↦ (hind_mul j hj).2)
      (fun ω ↦ by
        have hnn : 0 ≤ ∑ i ∈ Finset.Ico (τ₀ ω) m, v i ω :=
          Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1
        linarith [hv_pre_sum ω])
      (fun ω ↦ (hv_pre_sum ω).trans_le (hR_τ₀ ω)) y
  let S_pre_step : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d_pre i ω
  have hSpre_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (S_pre_step j) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hd_pre_sm i ((Finset.mem_range.mp hi).trans_le hj)).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  let G_step : ℕ → Ω → ℝ := fun j ω ↦ (1 + ((y - S_pre_step j ω) / h) ^ 4)⁻¹
  have hGstep_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (G_step j) := by
    let _ : MeasurableSpace Ω := ℱ j
    exact ((((stronglyMeasurable_const.sub (hSpre_sm j hj)).div
      stronglyMeasurable_const).pow 4).const_add 1).inv₀
  have hGstep_eq (j : ℕ) (hj : j ≤ m) (ω : Ω) (hτ : τ₀ ω ≤ j) : G_step j ω = G ω := by
    dsimp only [G_step, G, S_pre_step]
    congr 4
    rw [← Finset.sum_range_add_sum_Ico _ hj]
    have h2 : ∑ i ∈ Finset.Ico j m, d_pre i ω = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [d_pre, not_lt.mpr (hτ.trans (Finset.mem_Ico.mp hi).1)]
    rw [h2, add_zero]
  have hG_sm : StronglyMeasurable G := (hGstep_sm m le_rfl).mono (ℱ.le m)
  have hG_bdd (ω : Ω) : 0 < G ω ∧ G ω ≤ 1 := ⟨by dsimp [G]; positivity,
    inv_le_one_of_one_le₀ (by
      linarith [pow_nonneg (sq_nonneg ((y - ∑ j ∈ Finset.range m, d_pre j ω) / h)) 2,
        show ((y - ∑ j ∈ Finset.range m, d_pre j ω) / h) ^ 4 =
          (((y - ∑ j ∈ Finset.range m, d_pre j ω) / h) ^ 2) ^ 2 by ring])⟩
  have hG_int : Integrable G ν :=
    Integrable.of_bound hG_sm.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hG_bdd ω).1.le]; exact (hG_bdd ω).2)
  let q_wt : ℕ → Ω → ℝ := fun j ω ↦
    if τ₀ ω ≤ j ∧ j < τ₁ ω then G_step j ω ^ (1 / 4 : ℝ) else 0
  have hq_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (q_wt j) := by
    let _ : MeasurableSpace Ω := ℱ j
    exact ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 4)).comp_stronglyMeasurable
      (hGstep_sm j hj.le)).piecewise (hep_meas j hj) stronglyMeasurable_const
  have hq_eq (j : ℕ) (hj : j < m) (ω : Ω) :
      q_wt j ω = if τ₀ ω ≤ j ∧ j < τ₁ ω then G ω ^ (1 / 4 : ℝ) else 0 := by
    dsimp only [q_wt]; split_ifs with hep
    · rw [hGstep_eq j hj.le ω hep.1]
    · rfl
  have hq_bdd (j : ℕ) (hj : j < m) (ω : Ω) : 0 ≤ q_wt j ω ∧ q_wt j ω ≤ 1 := by
    rw [hq_eq j hj ω]; split_ifs
    · exact ⟨Real.rpow_nonneg (hG_bdd ω).1.le _, Real.rpow_le_one (hG_bdd ω).1.le (hG_bdd ω).2
        (by positivity)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let d_ep : ℕ → Ω → ℝ := fun j ω ↦ q_wt j ω * d j ω
  let w_ep : ℕ → Ω → ℝ := fun j ω ↦ q_wt j ω ^ 2 * v j ω
  have hd_ep_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ (j + 1)] (d_ep j) :=
    ((hq_sm j hj).mono (ℱ.mono (Nat.le_succ j))).mul (hd_sm j hj)
  have hd_ep_bdd (j : ℕ) (hj : j < m) (ω : Ω) : |d_ep j ω| ≤ ε := by
    dsimp only [d_ep]; rw [abs_mul, abs_of_nonneg (hq_bdd j hj ω).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq_bdd j hj ω).2).trans (hd_bdd j hj ω)
  have hd_ep_cond (j : ℕ) (hj : j < m) : ν[d_ep j | ℱ j] =ᵐ[ν] 0 := by
    have hd_int : Integrable (d j) ν :=
      Integrable.of_bound ((hd_sm j hj).mono (ℱ.le (j + 1))).aestronglyMeasurable ε
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd j hj ω))
    exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) (hq_sm j hj) hd_int 1
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hq_bdd j hj ω).1]; exact (hq_bdd j hj ω).2)
      ).trans ((hd_cond j hj).mono fun _ hω ↦ by simp [hω])
  have hw_ep_ae (j : ℕ) (hj : j < m) : w_ep j =ᵐ[ν] ν[fun ω ↦ d_ep j ω ^ 2 | ℱ j] := by
    have hd2_int : Integrable (fun ω ↦ d j ω ^ 2) ν :=
      Integrable.of_bound (((hd_sm j hj).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable (ε ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2)
    have hsq_eq : (fun ω ↦ d_ep j ω ^ 2) = fun ω ↦ (q_wt j ω ^ 2) * d j ω ^ 2 := by
      ext ω; dsimp [d_ep]; ring
    rw [hsq_eq]
    exact ((condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (ℱ.le j) ((hq_sm j hj).pow 2)
      hd2_int 1 (.of_forall fun ω ↦ by
        rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hq_bdd j hj ω).1 (hq_bdd j hj ω).2)).trans
      ((hv_cond j hj).mono fun _ hω ↦ by simp [w_ep, hω])).symm
  let M_ep : ℕ → Ω → ℝ := fun p ω ↦ ∑ i ∈ Finset.range p, if i < m then d_ep i ω else 0
  have hMep_sm (p : ℕ) : StronglyMeasurable[ℱ p] (M_ep p) :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ by
      by_cases him : i < m
      · simpa [him] using
          (hd_ep_sm i him).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
      · simpa [him] using (stronglyMeasurable_const : StronglyMeasurable[ℱ p] fun _ ↦ (0 : ℝ))
  have hMep_bdd (p : ℕ) (ω : Ω) : |M_ep p ω| ≤ p * ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε) fun i _ ↦ by
      by_cases him : i < m
      · simpa [him] using hd_ep_bdd i him ω
      · simp [him, hε.le]).trans_eq (by simp))
  have hMep_mem (p : ℕ) (r : ℝ≥0∞) : MemLp (M_ep p) r ν :=
    MemLp.of_bound ((hMep_sm p).mono (ℱ.le p)).aestronglyMeasurable (p * ε)
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMep_bdd p ω))
  have hMep_mart : Martingale M_ep ℱ ν :=
    martingale_of_condExp_sub_eq_zero_nat hMep_sm (fun p ↦ (hMep_mem p 1).integrable le_rfl)
      fun p ↦ by
        rw [show M_ep (p + 1) - M_ep p = fun ω ↦ if p < m then d_ep p ω else 0 by
          ext ω; simp [M_ep, Finset.sum_range_succ]]
        by_cases hp : p < m
        · simpa [hp] using hd_ep_cond p hp
        · simp only [hp, ↓reduceIte]; change ν[(0 : Ω → ℝ) | ℱ p] =ᵐ[ν] 0; rw [condExp_zero]
  have hNep_sub : Submartingale (fun p ω ↦ |M_ep p ω|) ℱ ν := by
    simpa only [Real.norm_eq_abs] using hMep_mart.submartingale_norm
  let M_star : Ω → ℝ := fun ω ↦ partialSups (fun p ω' ↦ |M_ep p ω'|) m ω
  have hMstar_l4 : ∫ ω, M_star ω ^ 4 ∂ν ≤ 1400 * h ^ 4 * ∫ ω, G ω ∂ν := by
    have hdoob := hNep_sub.integral_rpow_partialSups_le_of_nonneg (p := 4)
      (.of_forall fun _ ↦ abs_nonneg _) m (.of_forall fun _ ↦ abs_nonneg _) (by norm_num)
      (by simpa using (hMep_mem m (ENNReal.ofReal 4)).norm)
    have hlhs : ∫ ω, partialSups (fun p ω' ↦ |M_ep p ω'|) m ω ^ (4 : ℝ) ∂ν =
        ∫ ω, M_star ω ^ 4 ∂ν := by
      congr 1 with ω; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : ∫ ω, |M_ep m ω| ^ (4 : ℝ) ∂ν = ∫ ω, (∑ j ∈ Finset.range m, d_ep j ω) ^ 4 ∂ν := by
      congr 1 with ω
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |M_ep m ω| ^ 4 = (|M_ep m ω| ^ 2) ^ 2 by ring, sq_abs,
        show (M_ep m ω ^ 2) ^ 2 = M_ep m ω ^ 4 by ring]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    have hburk := integral_martingale_sum_pow_four_le (w := w_ep) hε.le hd_ep_sm
      (fun j hj ↦ .of_forall (hd_ep_bdd j hj)) hd_ep_cond
      (fun j hj ↦ ((hq_sm j hj).pow 2).mul (hv_sm j hj)) hw_ep_ae
      (fun j hj ω ↦ mul_nonneg (sq_nonneg _) (hv_bdd j hj ω).1)
      (fun j hj ω ↦ (mul_le_of_le_one_left (hv_bdd j hj ω).1
        (pow_le_one₀ (hq_bdd j hj ω).1 (hq_bdd j hj ω).2)).trans (hv_bdd j hj ω).2)
    have hw_sum_le (ω : Ω) : (∑ j ∈ Finset.range m, w_ep j ω) ^ 2 ≤ h ^ 4 * G ω := by
      have h1 : ∑ j ∈ Finset.range m, w_ep j ω ≤ G ω ^ (1 / 2 : ℝ) * h ^ 2 := by
        have hq2 (j : ℕ) (hj : j < m) :
            w_ep j ω = if τ₀ ω ≤ j ∧ j < τ₁ ω then G ω ^ (1 / 2 : ℝ) * v j ω else 0 := by
          dsimp only [w_ep]; rw [hq_eq j hj ω]; split_ifs
          · rw [← Real.rpow_natCast (G ω ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (hG_bdd ω).1.le]
            norm_num
          · ring
        calc ∑ j ∈ Finset.range m, w_ep j ω
            = ∑ j ∈ Finset.range m,
                if τ₀ ω ≤ j ∧ j < τ₁ ω then G ω ^ (1 / 2 : ℝ) * v j ω else 0 :=
              Finset.sum_congr rfl fun j hj ↦ hq2 j (Finset.mem_range.mp hj)
          _ ≤ ∑ j ∈ Finset.Ico (τ₀ ω) m, G ω ^ (1 / 2 : ℝ) * v j ω := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j hj _ ↦
                mul_nonneg (Real.rpow_nonneg (hG_bdd ω).1.le _)
                  (hv_bdd j (Finset.mem_Ico.mp hj).2 ω).1
              rcases Finset.mem_filter.mp hj with ⟨hjm, hτ0, _⟩
              exact Finset.mem_Ico.mpr ⟨hτ0, Finset.mem_range.mp hjm⟩
          _ = G ω ^ (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico (τ₀ ω) m, v j ω := (Finset.mul_sum _ _ _).symm
          _ ≤ G ω ^ (1 / 2 : ℝ) * h ^ 2 :=
              mul_le_mul_of_nonneg_left (hR_τ₀ ω) (Real.rpow_nonneg (hG_bdd ω).1.le _)
      have hnn : 0 ≤ ∑ j ∈ Finset.range m, w_ep j ω :=
        Finset.sum_nonneg fun j hj ↦
          mul_nonneg (sq_nonneg _) (hv_bdd j (Finset.mem_range.mp hj) ω).1
      calc (∑ j ∈ Finset.range m, w_ep j ω) ^ 2
          ≤ (G ω ^ (1 / 2 : ℝ) * h ^ 2) ^ 2 := pow_le_pow_left₀ hnn h1 2
        _ = (G ω ^ (1 / 2 : ℝ)) ^ (2 : ℕ) * h ^ 4 := by ring
        _ = h ^ 4 * G ω := by
            rw [← Real.rpow_natCast (G ω ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (hG_bdd ω).1.le]
            norm_num; ring
    have hw_int_le : ∫ ω, (∑ j ∈ Finset.range m, w_ep j ω) ^ 2 ∂ν ≤ h ^ 4 * ∫ ω, G ω ∂ν := by
      have hw_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range m, w_ep j ω) ^ 2) ν :=
        Integrable.of_bound ((Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          (((hq_sm j (Finset.mem_range.mp hj)).pow 2).mul
            (hv_sm j (Finset.mem_range.mp hj))).mono (ℱ.le j)).pow 2).aestronglyMeasurable
          (h ^ 4) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact (hw_sum_le ω).trans (mul_le_of_le_one_right (by positivity) (hG_bdd ω).2))
      exact (integral_mono hw_int (hG_int.const_mul (h ^ 4)) hw_sum_le).trans_eq
        (integral_const_mul _ _)
    have hmax_le (ω : Ω) :
        (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4) ≤ h ^ 4 * G ω := by
      have hpt_j : ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
          s.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4) ≤ h ^ 4 * G ω := by
        intro s; induction s using Finset.induction with
        | empty => intro _; simp only [Finset.fold_empty]; positivity
        | insert a t hat ih =>
          intro hsub; rw [Finset.fold_insert hat]
          refine max_le ?_ (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
          have ha := hsub a (Finset.mem_insert_self a t)
          dsimp only [d_ep]; rw [mul_pow, hq_eq a ha ω]
          split_ifs
          · rw [← Real.rpow_natCast (G ω ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (hG_bdd ω).1.le]
            norm_num
            have hd4 : d a ω ^ 4 ≤ h ^ 4 := by
              rw [show d a ω ^ 4 = (|d a ω| ^ 2) ^ 2 by rw [sq_abs]; ring, ← pow_mul]
              exact pow_le_pow_left₀ (abs_nonneg _) ((hd_bdd a ha ω).trans hε_h) 4
            nlinarith [(hG_bdd ω).1]
          · rw [zero_pow (by norm_num), zero_mul]; positivity
      exact hpt_j _ fun _ hj ↦ Finset.mem_range.mp hj
    have hfold_sm : StronglyMeasurable (fun ω ↦
        (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4)) := by
      suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
          StronglyMeasurable (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4)) from
        this _ fun _ hj ↦ Finset.mem_range.mp hj
      intro s; induction s using Finset.induction with
      | empty => exact fun _ ↦ stronglyMeasurable_const
      | insert a t hat ih =>
        intro hsub
        have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4)) =
            fun ω ↦ max (d_ep a ω ^ 4) (t.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4)) :=
          funext fun _ ↦ Finset.fold_insert hat
        exact heq ▸ (((hd_ep_sm a (hsub a (Finset.mem_insert_self a t))).mono (ℱ.le _)).pow 4).sup
          (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
    have hmax_int_le :
        ∫ ω, (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4) ∂ν ≤ h ^ 4 * ∫ ω, G ω ∂ν := by
      have hf_int : Integrable (fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4)) ν :=
        Integrable.of_bound hfold_sm.aestronglyMeasurable (h ^ 4) (.of_forall fun ω ↦ by
          have hnn : 0 ≤ (Finset.range m).fold max 0 (fun j ↦ d_ep j ω ^ 4) := by
            suffices ∀ s : Finset ℕ, 0 ≤ s.fold max (0 : ℝ) (fun j ↦ d_ep j ω ^ 4) from this _
            intro s; induction s using Finset.induction with
            | empty => simp
            | insert a t hat ih => rw [Finset.fold_insert hat]; exact ih.trans (le_max_right _ _)
          rw [Real.norm_of_nonneg hnn]
          exact (hmax_le ω).trans (mul_le_of_le_one_right (by positivity) (hG_bdd ω).2))
      exact (integral_mono hf_int (hG_int.const_mul (h ^ 4)) hmax_le).trans_eq
        (integral_const_mul _ _)
    have h43 : ((4 : ℝ) / (4 - 1)) ^ (4 : ℝ) = (4 / 3 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have h43_num : (4 / 3 : ℝ) ^ 4 * 424 ≤ 1400 := by norm_num
    have hG_int_nn : 0 ≤ ∫ ω, G ω ∂ν := integral_nonneg fun ω ↦ (hG_bdd ω).1.le
    rw [hlhs, hrhs, h43] at hdoob
    have hsum4_le : ∫ ω, (∑ j ∈ Finset.range m, d_ep j ω) ^ 4 ∂ν ≤
        424 * h ^ 4 * ∫ ω, G ω ∂ν := by
      linarith only [hburk, hw_int_le, hmax_int_le]
    calc ∫ ω, M_star ω ^ 4 ∂ν
        ≤ (4 / 3 : ℝ) ^ 4 * ∫ ω, (∑ j ∈ Finset.range m, d_ep j ω) ^ 4 ∂ν := hdoob
      _ ≤ (4 / 3 : ℝ) ^ 4 * (424 * h ^ 4 * ∫ ω, G ω ∂ν) :=
          mul_le_mul_of_nonneg_left hsum4_le (by positivity)
      _ = ((4 / 3 : ℝ) ^ 4 * 424) * (h ^ 4 * ∫ ω, G ω ∂ν) := by ring
      _ ≤ 1400 * (h ^ 4 * ∫ ω, G ω ∂ν) :=
          mul_le_mul_of_nonneg_right h43_num (mul_nonneg (by positivity) hG_int_nn)
      _ = 1400 * h ^ 4 * ∫ ω, G ω ∂ν := by ring
  let ep_term : ℕ → Ω → ℝ := fun j ω ↦
    if τ₀ ω ≤ j ∧ j < τ₁ ω then
      (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) else 0
  have hep_term_int (j : ℕ) (hj : j < m) : Integrable (ep_term j) ν := by
    have hS_amb : StronglyMeasurable (S j) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hd_sm i ((Finset.mem_range.mp hi).trans hj)).mono (ℱ.le _)
    have hR1_amb : StronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.Ico (j + 1) m, v i ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hv_sm i (Finset.mem_Ico.mp hi).2).mono (ℱ.le _)
    have hσ_amb : StronglyMeasurable (σ j) :=
      Real.continuous_sqrt.comp_stronglyMeasurable (hR1_amb.add stronglyMeasurable_const)
    have hfn_sm : StronglyMeasurable
        (fun ω ↦ (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)) := by
      have hz_amb : StronglyMeasurable (fun ω ↦ (y - S j ω) / σ j ω) :=
        (stronglyMeasurable_const.sub hS_amb).div hσ_amb
      exact (((hv_sm j hj).mono (ℱ.le j)).div (hσ_amb.pow 3)).mul
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hz_amb.pow 2).neg).div stronglyMeasurable_const))
    have hsm : StronglyMeasurable (ep_term j) :=
      hfn_sm.piecewise (ℱ.le j _ (hep_meas j hj)) stronglyMeasurable_const
    refine Integrable.of_bound hsm.aestronglyMeasurable (8 * ε ^ 2 / h ^ 3) (.of_forall fun ω ↦ ?_)
    dsimp only [ep_term]; split_ifs with hep
    · have hbd := hσ_bd j hj ω hep.1 hep.2
      have hσ_p : 0 < σ j ω := by dsimp [σ]; linarith
      have hdiv_nn : 0 ≤ v j ω / σ j ω ^ 3 := div_nonneg (hv_bdd j hj ω).1 (pow_pos hσ_p 3).le
      rw [Real.norm_of_nonneg (mul_nonneg hdiv_nn (Real.exp_pos _).le)]
      have hex1 : Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((y - S j ω) / σ j ω)])
      calc (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
          ≤ v j ω / σ j ω ^ 3 := mul_le_of_le_one_right hdiv_nn hex1
        _ ≤ ε ^ 2 / (h / 2) ^ 3 := by
            rw [div_le_div_iff₀ (pow_pos hσ_p 3) (by positivity)]
            exact mul_le_mul (hv_bdd j hj ω).2 (pow_le_pow_left₀ (by positivity) hbd.1 3)
              (by positivity) (sq_nonneg ε)
        _ = 8 * ε ^ 2 / h ^ 3 := by ring
    · rw [norm_zero]; positivity
  have hpt_sum (ω : Ω) :
      ∑ j ∈ Finset.range m, ep_term j ω ≤
        (262144 / h) * G ω + (262144 / h ^ 5) * M_star ω ^ 4 := by
    have hterm_le (j : ℕ) (hj : j < m) :
        ep_term j ω ≤
          (if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) *
            ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) := by
      dsimp only [ep_term]; split_ifs with hep
      · rcases hσ_bd j hj ω hep.1 hep.2 with ⟨hlo, hhi⟩
        have hσ_pos : 0 < σ j ω := by dsimp [σ]; linarith
        have hex := exp_neg_div_eight_le hh hlo hhi (y := y) (s := S j ω)
        have hS_diff : G ω ^ (1 / 4 : ℝ) * |S j ω - S (τ₀ ω) ω| ≤ M_star ω := by
          have heq_mep : M_ep j ω = G ω ^ (1 / 4 : ℝ) * (S j ω - S (τ₀ ω) ω) := by
            dsimp only [M_ep, S]
            rw [← Finset.sum_range_add_sum_Ico _ hep.1,
              ← Finset.sum_range_add_sum_Ico (fun i ↦ d i ω) hep.1]
            have h1 : ∑ i ∈ Finset.range (τ₀ ω), (if i < m then d_ep i ω else 0) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                have hilt : i < m := ((Finset.mem_range.mp hi).trans_le hep.1).trans hj
                simp [hilt, d_ep, hq_eq i hilt ω, not_le.mpr (Finset.mem_range.mp hi)]
            have h2 : ∑ i ∈ Finset.Ico (τ₀ ω) j, (if i < m then d_ep i ω else 0) =
                G ω ^ (1 / 4 : ℝ) * ∑ i ∈ Finset.Ico (τ₀ ω) j, d i ω := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              rcases Finset.mem_Ico.mp hi with ⟨h1i, h2i⟩
              have him : i < m := h2i.trans hj
              have hit1 : i < τ₁ ω := h2i.trans hep.2
              simp [him, d_ep, hq_eq i him ω, h1i, hit1]
            rw [h1, zero_add, h2]; ring
          have hle_sup : |M_ep j ω| ≤ M_star ω := by
            dsimp only [M_star]; rw [Pi.partialSups_apply]
            exact le_partialSups_of_le (fun p ↦ |M_ep p ω|) hj.le
          rwa [heq_mep, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hG_bdd ω).1.le _)] at hle_sup
        have hB4 : G ω * |S j ω - S (τ₀ ω) ω| ^ 4 ≤ M_star ω ^ 4 := by
          have hpow := pow_le_pow_left₀ (by positivity) hS_diff 4
          rwa [mul_pow, ← Real.rpow_natCast (G ω ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul (hG_bdd ω).1.le, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
            Real.rpow_one] at hpow
        let a : ℝ := |y - S (τ₀ ω) ω| / h
        let b : ℝ := |S j ω - S (τ₀ ω) ω| / h
        have htri : |a - b| ≤ |y - S j ω| / h := by
          dsimp only [a, b]; rw [← sub_div, abs_div, abs_of_pos hh]
          refine div_le_div_of_nonneg_right ?_ hh.le
          have hsub := abs_abs_sub_abs_le (y - S (τ₀ ω) ω) (S j ω - S (τ₀ ω) ω)
          rwa [show (y - S (τ₀ ω) ω) - (S j ω - S (τ₀ ω) ω) = y - S j ω by ring] at hsub
        have hinv_loc : (1 + ((y - S j ω) / h) ^ 4)⁻¹ ≤
            16 * G ω + (16 / h ^ 4) * M_star ω ^ 4 := by
          have h1 : (1 + ((y - S j ω) / h) ^ 4)⁻¹ ≤ (1 + (a - b) ^ 4)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            have hp4 : |a - b| ^ 4 ≤ (|y - S j ω| / h) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) htri 4
            have hl : |a - b| ^ 4 = (a - b) ^ 4 := by
              rw [show |a - b| ^ 4 = (|a - b| ^ 2) ^ 2 by ring, sq_abs]; ring
            have hr : (|y - S j ω| / h) ^ 4 = ((y - S j ω) / h) ^ 4 := by
              rw [div_pow, div_pow, show |y - S j ω| ^ 4 = (|y - S j ω| ^ 2) ^ 2 by ring,
                sq_abs]; ring
            linarith
          have h2 := inv_one_add_pow_four_shift_le (a := a) (b := b) (by dsimp [a]; positivity)
          have haG : (1 + a ^ 4)⁻¹ = G ω := by
            dsimp only [a, G]; rw [← hS_τ₀_eq ω, div_pow, div_pow,
              show |y - S (τ₀ ω) ω| ^ 4 = (|y - S (τ₀ ω) ω| ^ 2) ^ 2 by ring, sq_abs]; ring_nf
          rw [haG] at h2
          have hbM : G ω * b ^ 4 ≤ M_star ω ^ 4 / h ^ 4 := by
            dsimp only [b]; rw [div_pow, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right hB4 (pow_nonneg hh.le 4)
          calc (1 + ((y - S j ω) / h) ^ 4)⁻¹
              ≤ 16 * G ω + 16 * G ω * b ^ 4 := h1.trans h2
            _ = 16 * G ω + 16 * (G ω * b ^ 4) := by ring
            _ ≤ 16 * G ω + 16 * (M_star ω ^ 4 / h ^ 4) := by gcongr
            _ = 16 * G ω + (16 / h ^ 4) * M_star ω ^ 4 := by ring
        have hv_div : v j ω / σ j ω ^ 3 ≤ (8 / h ^ 3) * v j ω := by
          rw [div_le_iff₀ (pow_pos hσ_pos 3)]
          have h3 : (h / 2) ^ 3 ≤ σ j ω ^ 3 := pow_le_pow_left₀ (by positivity) hlo 3
          calc v j ω = (8 / h ^ 3) * v j ω * (h / 2) ^ 3 := by field_simp [hh.ne']; ring
            _ ≤ (8 / h ^ 3) * v j ω * σ j ω ^ 3 :=
                mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) (hv_bdd j hj ω).1)
        calc (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
            ≤ ((8 / h ^ 3) * v j ω) * (2048 * (1 + ((y - S j ω) / h) ^ 4)⁻¹) :=
              mul_le_mul hv_div hex (Real.exp_pos _).le
                (mul_nonneg (by positivity) (hv_bdd j hj ω).1)
          _ = v j ω * ((16384 / h ^ 3) * (1 + ((y - S j ω) / h) ^ 4)⁻¹) := by ring
          _ ≤ v j ω * ((16384 / h ^ 3) * (16 * G ω + (16 / h ^ 4) * M_star ω ^ 4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hinv_loc (by positivity)) (hv_bdd j hj ω).1
          _ = v j ω * ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) := by ring
      · simp
    have hv_ep_sum : ∑ j ∈ Finset.range m, (if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) ≤ h ^ 2 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j hj _ ↦
        (hv_bdd j (Finset.mem_Ico.mp hj).2 ω).1).trans (hR_τ₀ ω)
      rcases Finset.mem_filter.mp hj with ⟨hjm, h1, _⟩
      exact Finset.mem_Ico.mpr ⟨h1, Finset.mem_range.mp hjm⟩
    calc ∑ j ∈ Finset.range m, ep_term j ω
        ≤ ∑ j ∈ Finset.range m, (if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) *
            ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) :=
          Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range m, if τ₀ ω ≤ j ∧ j < τ₁ ω then v j ω else 0) *
            ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ h ^ 2 * ((262144 / h ^ 3) * G ω + (262144 / h ^ 7) * M_star ω ^ 4) :=
          mul_le_mul_of_nonneg_right hv_ep_sum
            (add_nonneg (mul_nonneg (by positivity) (hG_bdd ω).1.le) (by positivity))
      _ = (262144 / h) * G ω + (262144 / h ^ 5) * M_star ω ^ 4 := by field_simp [hh.ne']
  have hMstar4_int : Integrable (fun ω ↦ M_star ω ^ 4) ν := by
    have hsm_sup : StronglyMeasurable M_star :=
      (hNep_sub.stronglyAdapted.partialSups m).mono (ℱ.le m)
    refine Integrable.of_bound (hsm_sup.pow 4).aestronglyMeasurable ((m * ε) ^ 4)
      (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ M_star ω := by
      dsimp only [M_star]; rw [Pi.partialSups_apply]
      exact (abs_nonneg (M_ep 0 ω)).trans
        (le_partialSups_of_le (fun p ↦ |M_ep p ω|) (Nat.zero_le m))
    have hle : M_star ω ≤ m * ε := by
      dsimp only [M_star]; rw [Pi.partialSups_apply]
      exact partialSups_le (fun p ↦ |M_ep p ω|) m (m * ε) fun p hp ↦
        (hMep_bdd p ω).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hε.le)
    rw [Real.norm_of_nonneg (pow_nonneg hnn 4)]
    exact pow_le_pow_left₀ hnn hle 4
  have hint_sum_le :
      ∑ j ∈ Finset.range m, ∫ ω, ep_term j ω ∂ν ≤
        (262144 / h) * ∫ ω, G ω ∂ν + (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν := by
    rw [← integral_finsetSum _ fun j hj ↦ hep_term_int j (Finset.mem_range.mp hj)]
    have hr_int := (hG_int.const_mul (262144 / h)).add (hMstar4_int.const_mul (262144 / h ^ 5))
    exact (integral_mono (integrable_finsetSum _ fun j hj ↦ hep_term_int j (Finset.mem_range.mp hj))
      hr_int hpt_sum).trans_eq
      ((integral_add (hG_int.const_mul _) (hMstar4_int.const_mul _)).trans
        (by rw [integral_const_mul, integral_const_mul]))
  have hcomb : (262144 / h) * ∫ ω, G ω ∂ν + (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν ≤
      (390000000 / h) * ∫ ω, G ω ∂ν := by
    have h1 : (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν ≤
        (262144 * 1400 / h) * ∫ ω, G ω ∂ν := by
      calc (262144 / h ^ 5) * ∫ ω, M_star ω ^ 4 ∂ν
          ≤ (262144 / h ^ 5) * (1400 * h ^ 4 * ∫ ω, G ω ∂ν) :=
            mul_le_mul_of_nonneg_left hMstar_l4 (by positivity)
        _ = (262144 * 1400 / h) * ∫ ω, G ω ∂ν := by field_simp [hh.ne']
    have hG_nn : 0 ≤ ∫ ω, G ω ∂ν := integral_nonneg fun ω ↦ (hG_bdd ω).1.le
    have hnum : (262144 : ℝ) + 262144 * 1400 ≤ 390000000 := by norm_num
    have hdiv_le : 262144 / h + 262144 * 1400 / h ≤ 390000000 / h := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hnum hh.le
    nlinarith
  exact (hint_sum_le.trans hcomb).trans
    (mul_le_mul_of_nonneg_left hG_int_le (by positivity))

private lemma abs_integral_cdf_smooth_map_sub_le {m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ}
    {ε δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_eq : δ = (14 * 10 ^ 11 : ℝ) * ε)
    (hδ_lt : δ < 1 / 4) (hclean : IsCleanUnitQVMartingale m ε ν ℱ d v) (y : ℝ) :
    |∫ x, cdf (gaussianReal 0 1) ((y - x) / δ)
        ∂(ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) -
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2))| ≤
      (1 / 4 : ℝ) * bolthausenSup ε +
        (12 * 10 ^ 11 : ℝ) * ε * Real.log (2 + ε⁻¹) := by
  let M₀ : ℝ := 14 * 10 ^ 11
  have hM₀_pos : 0 < M₀ := by norm_num [M₀]
  have hδ4 : 4 * ε ≤ δ := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hm : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp_half)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + ε⁻¹) :=
    hlog2.trans (Real.log_le_log zero_lt_two (by linarith [inv_pos.mpr hε]))
  let N_fl : ℕ := Nat.floor δ⁻¹
  have hNfl_ge : 4 ≤ N_fl := Nat.le_floor (by
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, le_inv_comm₀ zero_lt_four hδ_pos]; linarith)
  let K : ℕ := Nat.log 2 N_fl + 1
  have hK_pos : 1 ≤ K := Nat.succ_pos _
  have h2K1_le : (2 ^ (K - 1) : ℝ) ≤ δ⁻¹ := by
    have h1 : 2 ^ Nat.log 2 N_fl ≤ N_fl := Nat.pow_log_le_self 2 (by omega)
    have h2 : (N_fl : ℝ) ≤ δ⁻¹ := Nat.floor_le (by positivity)
    exact (show (2 ^ (K - 1) : ℝ) = ((2 ^ Nat.log 2 N_fl : ℕ) : ℝ) by
      dsimp [K]; push_cast; rfl).trans_le ((Nat.cast_le.mpr h1).trans h2)
  have h2K_gt : δ⁻¹ < (2 ^ K : ℝ) := by
    have h1 : N_fl + 1 ≤ 2 ^ K := Nat.lt_pow_succ_log_self one_lt_two N_fl
    have h2 : δ⁻¹ < (N_fl : ℝ) + 1 := Nat.lt_floor_add_one δ⁻¹
    exact h2.trans_le (by exact_mod_cast h1)
  have hK_le_log : (K : ℝ) ≤ 2 * Real.log (2 + ε⁻¹) := by
    have hpow_le : (2 : ℝ) ^ K ≤ 2 + ε⁻¹ := by
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
      have hδ_inv : δ⁻¹ ≤ (2 * ε)⁻¹ := inv_anti₀ (by positivity) (by linarith [hδ4])
      rw [show (2 * ε)⁻¹ = 2⁻¹ * ε⁻¹ from mul_inv 2 ε] at hδ_inv
      linarith [h2K1_le, inv_pos.mpr hε]
    have hlog_pow : (K : ℝ) * Real.log 2 ≤ Real.log (2 + ε⁻¹) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg K)
    linarith
  have hgeom_sum : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k ≤ 2 * δ⁻¹ := by
    have hsum : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k = (2 : ℝ) ^ K - 1 := by
      have hg := geom_sum_eq (x := (2 : ℝ)) (by norm_num) K
      linarith
    have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
    linarith
  rcases (isCleanUnitQVMartingale_iff m ε ν ℱ d v).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  let S : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, d i ω
  let R : ℕ → Ω → ℝ := fun j ω ↦ ∑ i ∈ Finset.Ico j m, v i ω
  let σ : ℕ → Ω → ℝ := fun j ω ↦ Real.sqrt (R (j + 1) ω + δ ^ 2)
  have hSm_meas : Measurable (S m) :=
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable
  have hmap_int :
      ∫ x, cdf (gaussianReal 0 1) ((y - x) / δ) ∂(ν.map (S m)) =
        ∫ ω, cdf (gaussianReal 0 1) ((y - S m ω) / δ) ∂ν :=
    integral_map hSm_meas.aemeasurable
      ((cdf (gaussianReal 0 1)).mono.measurable.comp
        ((measurable_const.sub measurable_id).div_const δ)).aestronglyMeasurable
  rw [show (fun ω ↦ ∑ j ∈ Finset.range m, d j ω) = S m from rfl, hmap_int]
  have htel := abs_integral_cdf_smooth_sub_le hε hδ4 hclean y
  let h_sc : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ k)⁻¹
  let a_th : ℕ → ℝ := fun k ↦ if k < K then h_sc k ^ 2 else 0
  have ha_anti {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) : a_th k₂ ≤ a_th k₁ := by
    dsimp only [a_th, h_sc]; split_ifs with h2 h1 h1
    · refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hle)
    · omega
    · positivity
    · exact le_rfl
  have hR_m (ω : Ω) : R m ω = 0 := by dsimp [R]; simp
  have hR_eq_sub (j : ℕ) (hj : j ≤ m) (ω : Ω) : R j ω = 1 - ∑ i ∈ Finset.range j, v i ω := by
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
  let τ : ℕ → Ω → ℕ := fun k ω ↦ (S_adm k ω).min' (hSadm_ne k ω)
  have hτ_mem (k : ℕ) (ω : Ω) : τ k ω ≤ m ∧ R (τ k ω) ω ≤ a_th k := by
    have hm_f := Finset.min'_mem (S_adm k ω) (hSadm_ne k ω)
    rcases Finset.mem_filter.mp hm_f with ⟨hr, hle⟩
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), hle⟩
  have hτ_min (k j : ℕ) (hj : j ≤ m) (ω : Ω) (hRj : R j ω ≤ a_th k) : τ k ω ≤ j :=
    Finset.min'_le _ j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hRj⟩)
  have hτ_mono (k : ℕ) (ω : Ω) : τ k ω ≤ τ (k + 1) ω :=
    hτ_min k (τ (k + 1) ω) (hτ_mem (k + 1) ω).1 ω
      ((hτ_mem (k + 1) ω).2.trans (ha_anti (Nat.le_succ k)))
  have hτ0_zero (ω : Ω) : τ 0 ω = 0 :=
    Nat.eq_zero_of_le_zero <| hτ_min 0 0 (Nat.zero_le m) ω (by
      rw [hR_eq_sub 0 (Nat.zero_le m) ω, Finset.range_zero, Finset.sum_empty, sub_zero]
      have h0K : 0 < K := by omega
      simp [a_th, h_sc, h0K])
  have hτ_le_iff (k j : ℕ) (hj : j ≤ m) (ω : Ω) : τ k ω ≤ j ↔ R j ω ≤ a_th k :=
    ⟨fun hle ↦ (hR_anti hle ω).trans (hτ_mem k ω).2, hτ_min k j hj ω⟩
  have hτ_meas (k j : ℕ) (hj : j ≤ m) : MeasurableSet[ℱ j] {ω | τ k ω ≤ j} := by
    rw [show {ω : Ω | τ k ω ≤ j} = {ω | R j ω ≤ a_th k} by ext ω; exact hτ_le_iff k j hj ω]
    exact (hR_sm j hj).measurable measurableSet_Iic
  let term : ℕ → Ω → ℝ := fun j ω ↦
    (v j ω / σ j ω ^ 3) * Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8)
  have hterm_pt (j : ℕ) (hj : j < m) (ω : Ω) :
      term j ω = ∑ k ∈ Finset.range K,
        if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0 := by
    by_cases hltK : j < τ K ω
    · have hex : ∃ k < K, τ k ω ≤ j ∧ j < τ (k + 1) ω := by
        have h0 : τ 0 ω ≤ j := by rw [hτ0_zero ω]; exact Nat.zero_le j
        let B_set : Finset ℕ := (Finset.range K).filter (fun k ↦ τ k ω ≤ j)
        have hB_ne : B_set.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, h0⟩⟩
        let k₀ := B_set.max' hB_ne
        rcases Finset.mem_filter.mp (Finset.max'_mem B_set hB_ne) with ⟨hk₀_r, hk₀_le⟩
        have hk₀_lt : k₀ < K := Finset.mem_range.mp hk₀_r
        refine ⟨k₀, hk₀_lt, hk₀_le, ?_⟩
        by_contra hge
        have hle1 : τ (k₀ + 1) ω ≤ j := not_lt.mp hge
        rcases (Nat.add_one_le_iff.mpr hk₀_lt).eq_or_lt with heqK | hlt1
        · rw [heqK] at hle1; omega
        · exact absurd (Finset.le_max' B_set (k₀ + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, hle1⟩)) (by omega)
      rcases hex with ⟨k₀, hk₀K, hk₀_1, hk₀_2⟩
      symm; rw [Finset.sum_eq_single k₀]
      · simp [hk₀_1, hk₀_2]
      · intro k _ hk_ne
        have hmono_gen : ∀ a b : ℕ, a ≤ b → τ a ω ≤ τ b ω := by
          intro a b hab; induction hab with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (hτ_mono _ ω)
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have := hmono_gen (k + 1) k₀ (Nat.succ_le_of_lt hlt)
          simp [show ¬j < τ (k + 1) ω by omega]
        · have := hmono_gen (k₀ + 1) k (Nat.succ_le_of_lt hgt)
          simp [show ¬τ k ω ≤ j by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk₀K) hnot
    · have hgeK : τ K ω ≤ j := not_lt.mp hltK
      have hRj_0 : R j ω ≤ 0 := by
        have := (hR_anti hgeK ω).trans (hτ_mem K ω).2
        simpa [a_th] using this
      have hvj_le : v j ω ≤ R j ω := by
        dsimp only [R]
        exact Finset.single_le_sum (fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1)
          (Finset.mem_Ico.mpr ⟨le_rfl, hj⟩)
      have hvj0 : v j ω = 0 := le_antisymm (hvj_le.trans hRj_0) (hv_bdd j hj ω).1
      have ht0 : term j ω = 0 := by dsimp [term]; rw [hvj0, zero_div, zero_mul]
      rw [ht0]; simp
  have hep_bd (k : ℕ) (hk : k < K) :
      ∑ j ∈ Finset.range m, ∫ ω,
        (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν ≤
        (390000000 / h_sc k) * (42 * h_sc k + 12 * bolthausenSup ε) := by
    have hh_pos : 0 < h_sc k := by dsimp [h_sc]; positivity
    have hδ_le_h : δ ≤ h_sc k := by
      dsimp only [h_sc]
      have hk_le : k ≤ K - 1 := by omega
      have hpow : (2 : ℝ) ^ k ≤ δ⁻¹ :=
        (pow_le_pow_right₀ one_le_two hk_le).trans h2K1_le
      rwa [le_inv_comm₀ hδ_pos (by positivity)]
    have hε_le_h : ε ≤ h_sc k := (by linarith : ε ≤ δ).trans hδ_le_h
    exact sum_epoch_integral_le hε hh_pos hε_le_h hclean y (τ k) (τ (k + 1))
      (fun ω ↦ ⟨hτ_mono k ω, (hτ_mem (k + 1) ω).1⟩) (hτ_meas k) (hτ_meas (k + 1))
      (fun ω ↦ by have := (hτ_mem k ω).2; simpa [a_th, hk] using this)
      (fun j hj ω h1 h2 ↦ by
        have hR_gt : a_th (k + 1) < R j ω := by
          by_contra hle; exact absurd (hτ_min (k + 1) j hj.le ω (not_lt.mp hle)) (by omega)
        have hR_step : R j ω = v j ω + R (j + 1) ω := by
          dsimp only [R]; rw [← Finset.sum_Ico_consecutive (f := fun i ↦ v i ω)
            (Nat.le_succ j) (Nat.succ_le_of_lt hj), Nat.Ico_succ_singleton,
            Finset.sum_singleton]
        have hv_le_δ2 : v j ω ≤ δ ^ 2 :=
          (hv_bdd j hj ω).2.trans (pow_le_pow_left₀ hε.le (by linarith) 2)
        have ht_ge : (h_sc k / 2) ^ 2 ≤ R (j + 1) ω + δ ^ 2 := by
          by_cases hk1 : k + 1 < K
          · have ha_eq : a_th (k + 1) = (h_sc k / 2) ^ 2 := by
              simp only [a_th, hk1, ↓reduceIte, h_sc, pow_succ]; ring
            linarith
          · have hk_top : k = K - 1 := by omega
            have hh_lt : h_sc k < 2 * δ := by
              rw [hk_top]; dsimp only [h_sc]
              have hlt : δ⁻¹ < 2 * (2 : ℝ) ^ (K - 1) := by
                have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
                linarith [h2K_gt]
              rw [inv_lt_iff_one_lt_mul₀ hδ_pos] at hlt
              rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
              linarith [show 2 * δ * (2 : ℝ) ^ (K - 1) = 2 * (2 : ℝ) ^ (K - 1) * δ by ring]
            have hsq_lt : (h_sc k / 2) ^ 2 ≤ δ ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hR1_nn : 0 ≤ R (j + 1) ω :=
              Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1
            linarith
        have ht_le : R (j + 1) ω + δ ^ 2 ≤ (2 * h_sc k) ^ 2 := by
          have hR1_le : R (j + 1) ω ≤ h_sc k ^ 2 := by
            have := (hR_anti (h1.trans (Nat.le_succ j)) ω).trans (hτ_mem k ω).2
            simpa [a_th, hk] using this
          have hδ2_le : δ ^ 2 ≤ h_sc k ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le_h 2
          nlinarith
        exact ⟨(Real.sqrt_sq (by positivity : (0 : ℝ) ≤ h_sc k / 2)).symm.trans_le
          (Real.sqrt_le_sqrt ht_ge),
          (Real.sqrt_le_sqrt ht_le).trans_eq (Real.sqrt_sq (by positivity))⟩)
  have hep_int (k j : ℕ) (hj : j < m) :
      Integrable (fun ω ↦ if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ν := by
    have hS_amb : StronglyMeasurable (S j) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hd_sm i ((Finset.mem_range.mp hi).trans hj)).mono (ℱ.le _)
    have hR1_amb : StronglyMeasurable (R (j + 1)) := (hR_sm (j + 1) hj).mono (ℱ.le _)
    have hσ_amb : StronglyMeasurable (σ j) :=
      Real.continuous_sqrt.comp_stronglyMeasurable (hR1_amb.add stronglyMeasurable_const)
    have hσ_ge (ω : Ω) : δ ≤ σ j ω :=
      (Real.sqrt_sq hδ_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left
          (Finset.sum_nonneg fun i hi ↦ (hv_bdd i (Finset.mem_Ico.mp hi).2 ω).1)))
    have hz_amb : StronglyMeasurable (fun ω ↦ (y - S j ω) / σ j ω) :=
      (stronglyMeasurable_const.sub hS_amb).div hσ_amb
    have hterm_sm : StronglyMeasurable (term j) :=
      (((hv_sm j hj).mono (ℱ.le j)).div (hσ_amb.pow 3)).mul
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hz_amb.pow 2).neg).div stronglyMeasurable_const))
    have hm_ep : MeasurableSet {ω : Ω | τ k ω ≤ j ∧ j < τ (k + 1) ω} := by
      have := (hτ_meas k j hj.le).inter (hτ_meas (k + 1) j hj.le).compl
      exact ℱ.le j _ (by convert this using 1; ext ω; simp)
    refine Integrable.of_bound
      (hterm_sm.piecewise hm_ep stronglyMeasurable_const).aestronglyMeasurable
      (ε ^ 2 / δ ^ 3) (.of_forall fun ω ↦ ?_)
    split_ifs
    · dsimp only [term]
      have hσ_pos : 0 < σ j ω := hδ_pos.trans_le (hσ_ge ω)
      have hdiv_nn : 0 ≤ v j ω / σ j ω ^ 3 :=
        div_nonneg (hv_bdd j hj ω).1 (pow_pos hσ_pos 3).le
      rw [Real.norm_of_nonneg (mul_nonneg hdiv_nn (Real.exp_pos _).le)]
      have hex1 : Real.exp (-((y - S j ω) / σ j ω) ^ 2 / 8) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ((y - S j ω) / σ j ω)])
      refine (mul_le_of_le_one_right hdiv_nn hex1).trans ?_
      rw [div_le_div_iff₀ (pow_pos hσ_pos 3) (pow_pos hδ_pos 3)]
      exact mul_le_mul (hv_bdd j hj ω).2 (pow_le_pow_left₀ hδ_pos.le (hσ_ge ω) 3)
        (pow_nonneg hδ_pos.le 3) (sq_nonneg ε)
    · rw [norm_zero]; positivity
  have hsum_swap :
      ∑ j ∈ Finset.range m, ∫ ω, term j ω ∂ν =
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m,
          ∫ ω, (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν := by
    calc ∑ j ∈ Finset.range m, ∫ ω, term j ω ∂ν
        = ∑ j ∈ Finset.range m, ∫ ω, (∑ k ∈ Finset.range K,
            if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν :=
          Finset.sum_congr rfl fun j hj ↦
            integral_congr_ae (.of_forall (hterm_pt j (Finset.mem_range.mp hj)))
      _ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range K,
            ∫ ω, (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν :=
          Finset.sum_congr rfl fun j hj ↦
            integral_finsetSum _ fun k _ ↦ hep_int k j (Finset.mem_range.mp hj)
      _ = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m,
            ∫ ω, (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν :=
          Finset.sum_comm
  have htot_ep :
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m,
        ∫ ω, (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν ≤
        (1638 * 10 ^ 7 : ℝ) * (K : ℝ) +
          (468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (2 * δ⁻¹) := by
    have hstep_k (k : ℕ) (hk : k ∈ Finset.range K) :
        ∑ j ∈ Finset.range m,
          ∫ ω, (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν ≤
          (1638 * 10 ^ 7 : ℝ) + (468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (2 : ℝ) ^ k := by
      have hb := hep_bd k (Finset.mem_range.mp hk)
      have hh_pos : 0 < h_sc k := by dsimp [h_sc]; positivity
      have hinv_h : (h_sc k)⁻¹ = (2 : ℝ) ^ k := inv_inv _
      calc ∑ j ∈ Finset.range m,
            ∫ ω, (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν
          ≤ (390000000 / h_sc k) * (42 * h_sc k + 12 * bolthausenSup ε) := hb
        _ = (1638 * 10 ^ 7 : ℝ) + (468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (h_sc k)⁻¹ := by
            field_simp [hh_pos.ne']; ring
        _ = (1638 * 10 ^ 7 : ℝ) + (468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (2 : ℝ) ^ k := by
            rw [hinv_h]
    calc ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m,
          ∫ ω, (if τ k ω ≤ j ∧ j < τ (k + 1) ω then term j ω else 0) ∂ν
        ≤ ∑ k ∈ Finset.range K,
            ((1638 * 10 ^ 7 : ℝ) +
              (468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (2 : ℝ) ^ k) :=
          Finset.sum_le_sum hstep_k
      _ = (1638 * 10 ^ 7 : ℝ) * (K : ℝ) +
            (468 * 10 ^ 7 : ℝ) * bolthausenSup ε * ∑ k ∈ Finset.range K, (2 : ℝ) ^ k := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_comm (K : ℝ), ← Finset.mul_sum]
      _ ≤ (1638 * 10 ^ 7 : ℝ) * (K : ℝ) +
            (468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (2 * δ⁻¹) := by
          have hB_nn := bolthausenSup_nonneg ε; gcongr
  have hB_coeff : 35 * ε * ((468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (2 * δ⁻¹)) ≤
      (1 / 4 : ℝ) * bolthausenSup ε := by
    have heq : 35 * ε * ((468 * 10 ^ 7 : ℝ) * bolthausenSup ε * (2 * δ⁻¹)) =
        (35 * 2 * 468 * 10 ^ 7 / M₀) * bolthausenSup ε := by
      rw [hδ_eq]; dsimp only [M₀]; field_simp [hε.ne']
    rw [heq]
    have hnum : (35 : ℝ) * 2 * 468 * 10 ^ 7 / M₀ ≤ 1 / 4 := by
      change (35 : ℝ) * 2 * 468 * 10 ^ 7 / (14 * 10 ^ 11) ≤ 1 / 4; norm_num
    exact mul_le_mul_of_nonneg_right hnum (bolthausenSup_nonneg ε)
  have hlog_coeff : 35 * ε * ((1638 * 10 ^ 7 : ℝ) * (K : ℝ)) ≤
      (12 * 10 ^ 11 : ℝ) * ε * Real.log (2 + ε⁻¹) := by
    calc 35 * ε * ((1638 * 10 ^ 7 : ℝ) * (K : ℝ))
        ≤ 35 * ε * ((1638 * 10 ^ 7 : ℝ) * (2 * Real.log (2 + ε⁻¹))) := by gcongr
      _ = (11466 * 10 ^ 8 : ℝ) * (ε * Real.log (2 + ε⁻¹)) := by ring
      _ ≤ (12 * 10 ^ 11 : ℝ) * ε * Real.log (2 + ε⁻¹) := by
          have hlog_pos : 0 < Real.log (2 + ε⁻¹) := by linarith
          have hεlog : 0 ≤ ε * Real.log (2 + ε⁻¹) := mul_nonneg hε.le hlog_pos.le
          have hnum : (11466 * 10 ^ 8 : ℝ) ≤ 12 * 10 ^ 11 := by norm_num
          linarith [mul_le_mul_of_nonneg_right hnum hεlog]
  change |∫ ω, cdf (gaussianReal 0 1) ((y - S m ω) / δ) ∂ν -
    cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2))| ≤ _
  have htel' : |∫ ω, cdf (gaussianReal 0 1) ((y - S m ω) / δ) ∂ν -
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2))| ≤
      35 * ε * ∑ j ∈ Finset.range m, ∫ ω, term j ω ∂ν := htel
  rw [hsum_swap] at htel'
  have hmul_tot := mul_le_mul_of_nonneg_left htot_ep (by positivity : (0 : ℝ) ≤ 35 * ε)
  linarith

/-- **Bolthausen's inductive unit-quadratic-variation bound**: for every `0 < ε`, the supremum
`bolthausenSup ε` of Kolmogorov–Smirnov distances to `gaussianReal 0 1` over all clean
`ε`-bounded martingale difference sequences with deterministic unit predictable quadratic variation
satisfies `bolthausenSup ε ≤ (2 * 10 ^ 13) * ε * Real.log (2 + ε⁻¹)`. -/
theorem bolthausenSup_le {ε : ℝ} (hε : 0 < ε) :
    bolthausenSup ε ≤ (2 * 10 ^ 13 : ℝ) * ε * Real.log (2 + ε⁻¹) := by
  let M₀ : ℝ := 14 * 10 ^ 11
  have hM₀_pos : 0 < M₀ := by norm_num [M₀]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hm : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp_half)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + ε⁻¹) :=
    hlog2.trans (Real.log_le_log zero_lt_two (by linarith [inv_pos.mpr hε]))
  rcases le_or_gt ((4 * M₀)⁻¹) ε with hbig | hsmall
  · calc bolthausenSup ε ≤ 1 := bolthausenSup_le_one ε
      _ ≤ (8 * M₀) * ε * (1 / 2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ 8 * M₀)
          rw [show (8 * M₀) * (4 * M₀)⁻¹ = 2 by field_simp [hM₀_pos.ne']; ring] at this
          linarith
      _ ≤ (8 * M₀) * ε * Real.log (2 + ε⁻¹) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ ≤ (2 * 10 ^ 13 : ℝ) * ε * Real.log (2 + ε⁻¹) := by
          have hlog_pos : 0 < Real.log (2 + ε⁻¹) := by linarith
          have hnum : 8 * M₀ ≤ (2 * 10 ^ 13 : ℝ) := by change 8 * (14 * 10 ^ 11 : ℝ) ≤ _; norm_num
          nlinarith
  · set δ : ℝ := M₀ * ε
    have hδ_pos : 0 < δ := mul_pos hM₀_pos hε
    have hδ_lt : δ < 1 / 4 := by
      dsimp only [δ]
      have := mul_lt_mul_of_pos_left hsmall (by positivity : (0 : ℝ) < 4 * M₀)
      rw [mul_inv_cancel₀ (by positivity)] at this; linarith
    have hε_lt_quarter : ε < 1 / 4 := by dsimp [M₀] at hsmall; linarith
    set B_sup : ℝ := (1 / 2 : ℝ) * bolthausenSup ε +
      (10 ^ 13 : ℝ) * ε * Real.log (2 + ε⁻¹)
    have hBsup_nn : 0 ≤ B_sup := by
      dsimp only [B_sup]; have := bolthausenSup_nonneg ε; positivity
    suffices bolthausenSup ε ≤ B_sup by dsimp only [B_sup] at this; linarith
    refine bolthausenSup_le_of_forall hBsup_nn ?_
    intro m Ω mΩ ν hprob ℱ d v hclean
    rcases (isCleanUnitQVMartingale_iff m ε ν ℱ d v).mp hclean with
      ⟨hd_sm, -, -, -, -, -, -⟩
    have hsmooth_all (y : ℝ) :
        |∫ x, cdf (gaussianReal 0 1) ((y - x) / δ)
            ∂(ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) -
          cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2))| ≤
          (1 / 4 : ℝ) * bolthausenSup ε +
            (12 * 10 ^ 11 : ℝ) * ε * Real.log (2 + ε⁻¹) :=
      abs_integral_cdf_smooth_map_sub_le hε hδ_pos rfl hδ_lt hclean y
    have hlog_gt1 : 1 ≤ Real.log (2 + ε⁻¹) := by
      have h6 : (6 : ℝ) ≤ 2 + ε⁻¹ := by
        have : (4 : ℝ) < ε⁻¹ := by
          rw [lt_inv_comm₀ zero_lt_four hε]; linarith
        linarith
      have h4 : Real.exp 1 ≤ 6 := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / 2)
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hm : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hexp1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (h4.trans h6))
    let L : ℝ := 2 * Real.sqrt (Real.log (2 + ε⁻¹))
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hL_exp : Real.exp (-L ^ 2 / 2) = ((2 + ε⁻¹) ^ 2)⁻¹ := by
      have hl2 : -L ^ 2 / 2 = -(2 * Real.log (2 + ε⁻¹)) := by
        dsimp only [L]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [hl2, Real.exp_neg, show 2 * Real.log (2 + ε⁻¹) = Real.log ((2 + ε⁻¹) ^ 2) by
        rw [Real.log_pow]; push_cast; rfl, Real.exp_log (by positivity)]
    have hL_tail_quarter : Real.exp (-L ^ 2 / 2) ≤ 1 / 4 := by
      rw [hL_exp, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ zero_lt_four ?_
      have : (2 : ℝ) ≤ 2 + ε⁻¹ := by linarith [inv_pos.mpr hε]
      nlinarith
    have hL_tail_eps : Real.exp (-L ^ 2 / 2) ≤ ε := by
      rw [hL_exp, inv_le_comm₀ (by positivity) hε]
      have : ε⁻¹ ≤ 2 + ε⁻¹ := by linarith
      have : (1 : ℝ) ≤ ε⁻¹ := by rw [one_le_inv₀ hε]; linarith
      nlinarith
    have hSm_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range m, d j ω) ν :=
      (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hd_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).aemeasurable
    have : IsProbabilityMeasure (ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) :=
      (Measure.isProbabilityMeasure_map_iff hSm_aem).mpr hprob
    have hdesm := kolmogorovSmirnovDist_le_of_gaussian_smooth hδ_pos hL_pos hL_tail_quarter
      hsmooth_all
    have hsqrt_le : Real.sqrt (Real.log (2 + ε⁻¹)) ≤ Real.log (2 + ε⁻¹) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hδL_le : 2 * δ * L ≤ 4 * M₀ * ε * Real.log (2 + ε⁻¹) := by
      dsimp only [δ, L]; nlinarith [mul_nonneg hM₀_pos.le hε.le]
    have hδ2_le : 4 * δ ^ 2 ≤ M₀ * ε * Real.log (2 + ε⁻¹) := by
      have h1 : 4 * δ ^ 2 ≤ δ := by nlinarith [hδ_pos, hδ_lt]
      have h2 : δ ≤ δ * Real.log (2 + ε⁻¹) := le_mul_of_one_le_right hδ_pos.le hlog_gt1
      dsimp only [δ] at h1 h2 ⊢; linarith
    have hexp_le : 4 * Real.exp (-L ^ 2 / 2) ≤ 4 * ε * Real.log (2 + ε⁻¹) :=
      (mul_le_mul_of_nonneg_left hL_tail_eps (by norm_num)).trans
        (le_mul_of_one_le_right (mul_nonneg (by norm_num) hε.le) hlog_gt1)
    set C_sm : ℝ := 12 * 10 ^ 11
    set C_tot : ℝ := 10 ^ 13
    have hnum_tot : 2 * C_sm + 4 * M₀ + M₀ + 4 ≤ C_tot := by
      change (2 : ℝ) * (12 * 10 ^ 11) + 4 * (14 * 10 ^ 11) + (14 * 10 ^ 11) + 4 ≤ (10 ^ 13 : ℝ)
      norm_num
    have hεlog_nn : 0 ≤ ε * Real.log (2 + ε⁻¹) := mul_nonneg hε.le (by linarith)
    have hB_eq : (1 / 2 : ℝ) * bolthausenSup ε + C_tot * (ε * Real.log (2 + ε⁻¹)) = B_sup := by
      change (1 / 2 : ℝ) * bolthausenSup ε + C_tot * (ε * Real.log (2 + ε⁻¹)) =
        (1 / 2 : ℝ) * bolthausenSup ε + C_tot * ε * Real.log (2 + ε⁻¹)
      rw [← mul_assoc]
    calc kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) (gaussianReal 0 1)
        ≤ 2 * ((1 / 4 : ℝ) * bolthausenSup ε + C_sm * ε * Real.log (2 + ε⁻¹)) +
            2 * δ * L + 4 * δ ^ 2 + 4 * Real.exp (-L ^ 2 / 2) := hdesm
      _ ≤ 2 * ((1 / 4 : ℝ) * bolthausenSup ε + C_sm * ε * Real.log (2 + ε⁻¹)) +
            4 * M₀ * ε * Real.log (2 + ε⁻¹) + M₀ * ε * Real.log (2 + ε⁻¹) +
            4 * ε * Real.log (2 + ε⁻¹) :=
          add_le_add (add_le_add (add_le_add le_rfl hδL_le) hδ2_le) hexp_le
      _ = (1 / 2 : ℝ) * bolthausenSup ε +
            (2 * C_sm + 4 * M₀ + M₀ + 4) * (ε * Real.log (2 + ε⁻¹)) := by ring
      _ ≤ (1 / 2 : ℝ) * bolthausenSup ε +
            C_tot * (ε * Real.log (2 + ε⁻¹)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hnum_tot hεlog_nn)
      _ = B_sup := hB_eq

end BolthausenInduction

/-! ### Quantitative Martingale Berry–Esseen Theorems and Rademacher Witness -/

section MartingaleBerryEsseen

/-- **Unit predictable quadratic variation martingale Berry–Esseen inequality**
(Bolthausen 1982, Lemma 2): for any `ε`-bounded martingale difference sequence `ξ` (`0 < ε`) on a
probability space `(Ω, P)` with filtration `ℱ` whose predictable quadratic variation satisfies
`∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] =ᵐ[P] 1`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω)) (gaussianReal 0 1) ≤
  (2 * 10 ^ 13) * ε * Real.log (2 + ε⁻¹)`. -/
theorem kolmogorovSmirnovDist_martingale_sum_gaussianReal_le_of_ae_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hξ_sm : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_bdd : ∀ j < m, ∀ᵐ ω ∂P, |ξ j ω| ≤ ε) (hξ_cond : ∀ j < m, P[ξ j | ℱ j] =ᵐ[P] 0)
    (hV1 : (fun ω ↦ ∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) =ᵐ[P] 1) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω)) (gaussianReal 0 1) ≤
      (2 * 10 ^ 13 : ℝ) * ε * Real.log (2 + ε⁻¹) :=
  ((kolmogorovSmirnovDist_le_bolthausenSup_add_l4 hε hξ_sm hξ_bdd hξ_cond).2 hV1).trans
    (bolthausenSup_le hε)

/-- **Quantitative Martingale Berry–Esseen Theorem** (Bolthausen 1982 / Fan 2019 at `p = 2` for
bounded increments): for any `ε`-bounded martingale difference sequence `ξ` (`0 < ε`) on a
probability space `(Ω, P)` with filtration `ℱ` and any random variable `V` equal `P`-a.e. to the
predictable quadratic variation `∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω)) (gaussianReal 0 1) ≤
  (2 * 10 ^ 13) * ε * Real.log (2 + ε⁻¹) +
    12 * (∫ ω, (V ω - 1) ^ 2 ∂P +
      ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P) ^ (1 / 5 : ℝ)`. -/
theorem kolmogorovSmirnovDist_martingale_sum_gaussianReal_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m : ℕ} {ε : ℝ} {V : Ω → ℝ} (hε : 0 < ε)
    (hξ_sm : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_bdd : ∀ j < m, ∀ᵐ ω ∂P, |ξ j ω| ≤ ε) (hξ_cond : ∀ j < m, P[ξ j | ℱ j] =ᵐ[P] 0)
    (hV : V =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω)) (gaussianReal 0 1) ≤
      (2 * 10 ^ 13 : ℝ) * ε * Real.log (2 + ε⁻¹) +
        12 * (∫ ω, (V ω - 1) ^ 2 ∂P +
          ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P) ^ (1 / 5 : ℝ) :=
  ((kolmogorovSmirnovDist_le_bolthausenSup_add_l4 hε hξ_sm hξ_bdd hξ_cond).1 V hV).trans
    (by have hb := bolthausenSup_le hε; gcongr)

/-- **Quantitative Martingale Berry–Esseen Corollary** replacing the maximal fourth-moment integral
by `ε ^ 4`: since `(ε ^ 4) ^ (1 / 5) = ε ^ (4 / 5)` is already absorbed into `O(ε * log(2 + ε⁻¹))`
up to `(∫ (V - 1)^2 + ε^4) ^ (1/5)`, this form requires only `∫ ω, (V ω - 1) ^ 2 ∂P` in downstream
applications. -/
theorem kolmogorovSmirnovDist_martingale_sum_gaussianReal_le_of_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m : ℕ} {ε : ℝ} {V : Ω → ℝ} (hε : 0 < ε)
    (hξ_sm : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_bdd : ∀ j < m, ∀ᵐ ω ∂P, |ξ j ω| ≤ ε) (hξ_cond : ∀ j < m, P[ξ j | ℱ j] =ᵐ[P] 0)
    (hV : V =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω)) (gaussianReal 0 1) ≤
      (2 * 10 ^ 13 : ℝ) * ε * Real.log (2 + ε⁻¹) +
        12 * (∫ ω, (V ω - 1) ^ 2 ∂P + ε ^ 4) ^ (1 / 5 : ℝ) := by
  refine (kolmogorovSmirnovDist_martingale_sum_gaussianReal_le hε hξ_sm hξ_bdd hξ_cond hV).trans ?_
  have hfold_sm : StronglyMeasurable (fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4)) := by
    suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
        StronglyMeasurable (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ ξ j ω ^ 4)) from
      this _ fun _ hj ↦ Finset.mem_range.mp hj
    intro s; induction s using Finset.induction with
    | empty => exact fun _ ↦ stronglyMeasurable_const
    | insert a t hat ih =>
      intro hsub
      have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ ξ j ω ^ 4)) =
          fun ω ↦ max (ξ a ω ^ 4) (t.fold max (0 : ℝ) (fun j ↦ ξ j ω ^ 4)) :=
        funext fun _ ↦ Finset.fold_insert hat
      exact heq ▸ (((hξ_sm a (hsub a (Finset.mem_insert_self a t))).mono (ℱ.le _)).pow 4).sup
        (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
  have hfold_nn (ω : Ω) : 0 ≤ (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) := by
    suffices ∀ s : Finset ℕ, 0 ≤ s.fold max (0 : ℝ) (fun j ↦ ξ j ω ^ 4) from this _
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a t hat ih => rw [Finset.fold_insert hat]; exact ih.trans (le_max_right _ _)
  have hfold_ae : ∀ᵐ ω ∂P, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ≤ ε ^ 4 := by
    filter_upwards [eventually_all.mpr fun j : Fin m ↦ hξ_bdd j.1 j.2] with ω hω
    suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
        s.fold max (0 : ℝ) (fun j ↦ ξ j ω ^ 4) ≤ ε ^ 4 from
      this _ fun _ hj ↦ Finset.mem_range.mp hj
    intro s; induction s using Finset.induction with
    | empty => intro _; rw [Finset.fold_empty]; positivity
    | insert a t hat ih =>
      intro hsub; rw [Finset.fold_insert hat]
      refine max_le ?_ (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
      rw [show ξ a ω ^ 4 = (|ξ a ω| ^ 2) ^ 2 by rw [sq_abs]; ring, ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (hω ⟨a, hsub a (Finset.mem_insert_self a t)⟩) 4
  have hfold_int : Integrable (fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4)) P :=
    Integrable.of_bound hfold_sm.aestronglyMeasurable (ε ^ 4)
      (hfold_ae.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (hfold_nn ω)]; exact hω)
  have hint_le : ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P ≤ ε ^ 4 :=
    (integral_mono_ae hfold_int (integrable_const (ε ^ 4)) hfold_ae).trans_eq
      (by simp [probReal_univ])
  have hnn : 0 ≤ ∫ ω, (V ω - 1) ^ 2 ∂P +
      ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg hfold_nn)
  gcongr

/-- **Row-level Quantitative Martingale Berry–Esseen Inequality** for a square-integrable
martingale difference triangular array `ProbabilityTheory.IsMartingaleDiffArray` whose row `n` has
`P n`-a.e. `ε`-bounded active increments (`0 < ε`). -/
theorem IsMartingaleDiffArray.kolmogorovSmirnovDist_sum_gaussianReal_le
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (h : IsMartingaleDiffArray ξ ℱ k P) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hbdd : ∀ j < k n, ∀ᵐ ω ∂P n, |ξ n j ω| ≤ ε) :
    kolmogorovSmirnovDist ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω))
      (gaussianReal 0 1) ≤
      (2 * 10 ^ 13 : ℝ) * ε * Real.log (2 + ε⁻¹) +
        12 * (∫ ω, (rowPredictableQuadVar ξ ℱ k P n ω - 1) ^ 2 ∂P n +
          ∫ ω, (Finset.range (k n)).fold max 0 (fun j ↦ ξ n j ω ^ 4) ∂P n) ^ (1 / 5 : ℝ) :=
  kolmogorovSmirnovDist_martingale_sum_gaussianReal_le hε
    (fun j hj ↦ h.stronglyMeasurable n (j := j) hj) hbdd
    (fun j hj ↦ h.condExp_ae_eq_zero n (j := j) hj)
    (.of_forall fun ω ↦ rowPredictableQuadVar_def ξ ℱ k P n ω)

/-- `[Nontrivial]` non-vacuity witness on `ℝ` equipped with
`TauCeti.Probability.rademacherMeasure` and `ProbabilityTheory.rademacherStepFiltration`: a
single symmetric Rademacher increment (`m = 1`, `ε = 1`) is non-constant, satisfies all adaptedness,
boundedness, martingale-difference, and deterministic unit-predictable-quadratic-variation
hypotheses simultaneously, and achieves finite positive Kolmogorov–Smirnov distance strictly less
than `1` to `gaussianReal 0 1`. -/
theorem exists_nontrivial_martingale_berry_esseen_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ),
      (∀ j < 1, StronglyMeasurable[ℱ (j + 1)] (ξ j)) ∧
      (∀ j < 1, ∀ᵐ ω ∂P, |ξ j ω| ≤ 1) ∧
      (∀ j < 1, P[ξ j | ℱ j] =ᵐ[P] 0) ∧
      ((fun ω ↦ ∑ j ∈ Finset.range 1, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) =ᵐ[P] 1) ∧
      (∃ ω₁ ω₂ : Ω, ξ 0 ω₁ ≠ ξ 0 ω₂) ∧
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range 1, ξ j ω)) (gaussianReal 0 1) ≤
        (2 * 10 ^ 13 : ℝ) * 1 * Real.log (2 + (1 : ℝ)⁻¹) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ℱ := rademacherStepFiltration
  let ξ : ℕ → ℝ → ℝ := fun _ x ↦ x
  have hae : ∀ᵐ x ∂P, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (by simp [P] : P.map id = TauCeti.Probability.rademacherMeasure)
  have hsm : ∀ j < 1, StronglyMeasurable[ℱ (j + 1)] (ξ j) := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [rademacherStepFiltration_succ]; exact stronglyMeasurable_id
  have hbdd : ∀ j < 1, ∀ᵐ ω ∂P, |ξ j ω| ≤ 1 := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    filter_upwards [hae] with x hx
    rcases hx with rfl | rfl <;> norm_num [ξ]
  have hcond : ∀ j < 1, P[ξ j | ℱ j] =ᵐ[P] 0 := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    dsimp only [ℱ, ξ]
    rw [rademacherStepFiltration_zero, condExp_bot]
    simp [P, TauCeti.Probability.integral_id_rademacherMeasure]; rfl
  have hV1 : (fun ω ↦ ∑ j ∈ Finset.range 1, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) =ᵐ[P] 1 := by
    have hsq_ae : (fun ω' : ℝ ↦ ξ 0 ω' ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae] with x hx
      rcases hx with rfl | rfl <;> norm_num [ξ]
    have hce : P[fun ω' : ℝ ↦ ξ 0 ω' ^ 2 | ℱ 0] =ᵐ[P] 1 :=
      (condExp_congr_ae hsq_ae).trans (by rw [condExp_const (ℱ.le 0)]; rfl)
    filter_upwards [hce] with ω hω
    simpa using hω
  exact ⟨ℝ, inferInstance, inferInstance, P, inferInstance, ℱ, ξ, hsm, hbdd, hcond, hV1,
    ⟨1, -1, by norm_num [ξ]⟩,
    kolmogorovSmirnovDist_martingale_sum_gaussianReal_le_of_ae_eq_one zero_lt_one hsm hbdd hcond
      hV1⟩

end MartingaleBerryEsseen

end ProbabilityTheory

end
