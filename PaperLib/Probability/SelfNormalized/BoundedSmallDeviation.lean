module

public import PaperLib.Probability.SelfNormalized.ConjugateTilt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure

/-!
# Self-Normalized Moderate Deviations for Bounded-Support Increments (Small Deviations)

This module provides Berry–Esseen utilities on transformed i.i.d. product spaces together with
the small-deviation regime (`0 < x ≤ 6`) of the Jing–Shao–Wang bounded-support self-normalized
moderate deviation estimate:

1. **Sample-size and $L^2$ sum-of-squares bounds**:
   `ProbabilityTheory.bounded_sampleSize_cube_bound`,
   `ProbabilityTheory.bounded_sqSum_L2_le`.
2. **Berry–Esseen utilities on transformed product spaces**:
   `ProbabilityTheory.pi_map_interval_prob_le`,
   `ProbabilityTheory.pi_map_cdf_sub_gaussian_le`.
3. **Small-deviation regime (`0 < x ≤ 6`)**:
   `ProbabilityTheory.bounded_selfNorm_moderate_deviation_small_x`, proved via the AM–GM
   linearization `T_n = S_n - (x / 2) * (V_n^2 - 1)` and half-sample Berry–Esseen gap control.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

private lemma exp_neg_32_le_inv_2048 : Real.exp (-32) ≤ 1 / 2048 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h11 : (2048 : ℝ) ≤ Real.exp 32 := by
    calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h2 11
      _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 32 := Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h11

public section

/-- Sample-size lower bound `(1 + x) ^ 6 ≤ 32 * n * R ^ 2` and `128 ≤ n` for a probability
measure `μ` supported on `[-(1 + x)⁻¹, (1 + x)⁻¹]` with nearly normalized variance and third
moment. -/
theorem bounded_sampleSize_cube_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx : 0 ≤ x) (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3) :
    (1 + x) ^ 6 ≤ 32 * (n : ℝ) * R ^ 2 ∧ 128 ≤ n := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1x_ge1 : 1 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  set a := (1 + x)⁻¹
  have hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ :=
    Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
  set m2 := ∫ u, u ^ 2 ∂μ
  set m3 := ∫ u, |u| ^ 3 ∂μ
  have hm2_nonneg : 0 ≤ m2 := integral_nonneg fun u ↦ sq_nonneg u
  have hm3_nonneg : 0 ≤ m3 := integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3
  have hm2_ge : (1 : ℝ) / 2 ≤ (n : ℝ) * m2 := by
    have h1 : -((2 * R) / (1 + x) ^ 2) ≤ (n : ℝ) * m2 - 1 := (abs_le.mp hm2).1
    have h2' : (2 * R) / (1 + x) ^ 2 ≤ 2 * R :=
      div_le_self (by positivity) (by nlinarith)
    linarith only [h1, h2', hR_2048]
  have hlyap : (Real.sqrt m2) ^ 3 ≤ m3 := sqrt_integral_sq_pow_three_le hint3
  have hm2_cube : m2 ^ 3 ≤ m3 ^ 2 := by
    have hsq := pow_le_pow_left₀ (pow_nonneg (Real.sqrt_nonneg m2) 3) hlyap 2
    have hlhs : ((Real.sqrt m2) ^ 3) ^ 2 = m2 ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hm2_nonneg]
    linarith only [hsq, hlhs]
  have h1 : (1 : ℝ) / 8 ≤ (n : ℝ) * ((n : ℝ) * m3) ^ 2 := by
    calc (1 : ℝ) / 8 = ((1 : ℝ) / 2) ^ 3 := by norm_num
      _ ≤ ((n : ℝ) * m2) ^ 3 := pow_le_pow_left₀ (by norm_num) hm2_ge 3
      _ = (n : ℝ) ^ 3 * m2 ^ 3 := by ring
      _ ≤ (n : ℝ) ^ 3 * m3 ^ 2 := mul_le_mul_of_nonneg_left hm2_cube (by positivity)
      _ = (n : ℝ) * ((n : ℝ) * m3) ^ 2 := by ring
  have h2' : ((n : ℝ) * m3) ^ 2 ≤ (2 * R / (1 + x) ^ 3) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hn_pos.le hm3_nonneg) hm3 2
  have h2_eq : (n : ℝ) * (2 * R / (1 + x) ^ 3) ^ 2 = 4 * (n : ℝ) * R ^ 2 / (1 + x) ^ 6 := by
    rw [div_pow, mul_pow, ← pow_mul]; ring
  have h3 : (1 : ℝ) / 8 ≤ 4 * (n : ℝ) * R ^ 2 / (1 + x) ^ 6 := by
    calc (1 : ℝ) / 8 ≤ (n : ℝ) * ((n : ℝ) * m3) ^ 2 := h1
      _ ≤ (n : ℝ) * (2 * R / (1 + x) ^ 3) ^ 2 := mul_le_mul_of_nonneg_left h2' hn_pos.le
      _ = 4 * (n : ℝ) * R ^ 2 / (1 + x) ^ 6 := h2_eq
  have hcube : (1 + x) ^ 6 ≤ 32 * (n : ℝ) * R ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + x) ^ 6)] at h3
    linarith only [h3]
  have hn128 : 128 ≤ n := by
    have h1x6 : (1 : ℝ) ≤ (1 + x) ^ 6 := one_le_pow₀ h1x_ge1
    have hR2 : R ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ hR0.le hR_2048 2
    have hnr : (128 : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ 32 * (n : ℝ) * (1 / 2048 : ℝ) ^ 2 :=
        h1x6.trans (hcube.trans (mul_le_mul_of_nonneg_left hR2 (by positivity)))
      linarith only [this]
    exact_mod_cast hnr
  exact ⟨hcube, hn128⟩

/-- Berry–Esseen interval probability bound for a transformed i.i.d. sum `∑ i, f (y i)` on
`(Fin k → ℝ, Measure.pi (fun _ ↦ ν))`. -/
theorem pi_map_interval_prob_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : Measurable f) {B0 : ℝ}
    (hsupp : ∀ᵐ u ∂ν, |f u| ≤ B0) (hvar : 0 < Var[f; ν]) {δ : ℝ} (hδ : 0 < δ) (u0 : ℝ) :
    let Pν := Measure.pi (fun _ : Fin k ↦ ν)
    let σ := Real.sqrt ((k : ℝ) * Var[f; ν])
    Pν.real {y : Fin k → ℝ | u0 ≤ ∑ i, f (y i) ∧ ∑ i, f (y i) < u0 + δ} ≤
      δ / σ + 54 * ((k : ℝ) * ∫ u, |f u - ν[f]| ^ 3 ∂ν) / σ ^ 3 := by
  intro Pν σ
  let νf : Measure ℝ := ν.map f
  have hprob : IsProbabilityMeasure νf :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp := measurePreserving_piMap (ν := ν) k hf
  have hA_meas : MeasurableSet
      {z : Fin k → ℝ | u0 ≤ ∑ i, z i ∧ ∑ i, z i < u0 + δ} := by
    have hsum : Measurable (fun z : Fin k → ℝ ↦ ∑ i, z i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    exact (measurableSet_le measurable_const hsum).inter
      (measurableSet_lt hsum measurable_const)
  have hpi_meas : Measurable (fun y : Fin k → ℝ ↦ fun i : Fin k ↦ f (y i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
  have hprob_eq : Pν.real {y : Fin k → ℝ | u0 ≤ ∑ i, f (y i) ∧ ∑ i, f (y i) < u0 + δ} =
      (Measure.pi (fun _ : Fin k ↦ νf)).real
        {z : Fin k → ℝ | u0 ≤ ∑ i, z i ∧ ∑ i, z i < u0 + δ} := by
    rw [Measure.real_def, Measure.real_def, ← hmp.map_eq, Measure.map_apply hpi_meas hA_meas]
    rfl
  have hsupp_f : ∀ᵐ z ∂νf, |z| ≤ B0 := by
    rw [ae_map_iff hf.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
    exact hsupp
  have hmean_eq : νf[id] = ν[f] :=
    integral_map hf.aemeasurable aestronglyMeasurable_id
  have hvar_eq : Var[id; νf] = Var[f; ν] := by
    rw [variance_eq_integral aemeasurable_id, variance_eq_integral hf.aemeasurable, hmean_eq]
    exact integral_map hf.aemeasurable
      ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
  have hmom3_eq : ∫ z, |z - νf[id]| ^ 3 ∂νf = ∫ u, |f u - ν[f]| ^ 3 ∂ν := by
    rw [hmean_eq]
    exact integral_map hf.aemeasurable
      (((continuous_id.sub continuous_const).abs).pow 3).aestronglyMeasurable
  rw [hprob_eq]
  have hbe := pi_interval_prob_le_berryEsseen (ν := νf) hk hsupp_f (hvar_eq.symm ▸ hvar) hδ u0
  simpa only [hvar_eq, hmom3_eq] using hbe

/-- Berry–Esseen CDF comparison for a transformed i.i.d. sum `∑ i, f (y i)` on
`(Fin k → ℝ, Measure.pi (fun _ ↦ ν))`. -/
theorem pi_map_cdf_sub_gaussian_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : Measurable f) {B0 : ℝ}
    (hsupp : ∀ᵐ u ∂ν, |f u| ≤ B0) (hvar : 0 < Var[f; ν]) (t : ℝ) :
    let Pν := Measure.pi (fun _ : Fin k ↦ ν)
    let m := ν[f]
    let σ := Real.sqrt ((k : ℝ) * Var[f; ν])
    |Pν.real {y : Fin k → ℝ | (∑ i, f (y i) - (k : ℝ) * m) / σ ≤ t} -
        cdf (gaussianReal 0 1) t| ≤
      27 * ((k : ℝ) * ∫ u, |f u - m| ^ 3 ∂ν) / σ ^ 3 := by
  intro Pν m σ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hk_pos hvar)
  set B1 := max B0 0
  let W : ℕ → (Fin k → ℝ) → ℝ := fun j y ↦ if h : j < k then f (y ⟨j, h⟩) - m else 0
  have hW_eq : ∀ j (hj : j < k), W j = fun y ↦ f (y ⟨j, hj⟩) - m := fun j hj ↦ by
    ext y; simp only [W, hj, ↓reduceDIte]
  have hW_aem : ∀ j < k, AEMeasurable (W j) Pν := fun j hj ↦ by
    rw [hW_eq j hj]
    exact ((hf.comp (measurable_pi_apply (⟨j, hj⟩ : Fin k))).sub_const m).aemeasurable
  have hW_ind : iIndepFun ((Finset.range k).restrict W) Pν := by
    have hind_pi : iIndepFun (fun (i : Fin k) (y : Fin k → ℝ) ↦ f (y i) - m) Pν :=
      iIndepFun_pi (X := fun _ (u : ℝ) ↦ f u - m)
        (fun _ ↦ (hf.sub_const m).aemeasurable)
    have heq : (Finset.range k).restrict W =
        fun j : Finset.range k ↦
          (fun (y : Fin k → ℝ) ↦ f (y ⟨j.val, Finset.mem_range.mp j.2⟩) - m) := by
      funext j; change W j.val = _; exact hW_eq j.val (Finset.mem_range.mp j.2)
    rw [heq]
    exact hind_pi.precomp (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
  have hmp_coord : ∀ i : Fin k, MeasurePreserving (fun y : Fin k → ℝ ↦ y i) Pν ν :=
    fun i ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ ν) i
  have hf_int1 : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B1
      (hsupp.mono fun u hu ↦ by rw [Real.norm_eq_abs]; exact hu.trans (le_max_left _ _))
  have hf_int3 : Integrable (fun u : ℝ ↦ |f u - m| ^ 3) ν :=
    Integrable.of_bound
      ((continuous_abs.measurable.comp (hf.sub_const m)).pow_const 3).aestronglyMeasurable
      ((B1 + |m|) ^ 3) (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub (f u) m).trans (add_le_add (hu.trans (le_max_left _ _)) le_rfl)) 3)
  have hW_int3 : ∀ j < k, Integrable (fun y ↦ |W j y| ^ 3) Pν := fun j hj ↦ by
    simp_rw [hW_eq j hj]
    exact (hmp_coord ⟨j, hj⟩).integrable_comp_of_integrable hf_int3
  have hW_mean : ∀ j < k, ∫ y, W j y ∂Pν = 0 := fun j hj ↦ by
    simp_rw [hW_eq j hj]
    have hcomp : ∫ y : Fin k → ℝ, (f (y ⟨j, hj⟩) - m) ∂Pν = ∫ u : ℝ, (f u - m) ∂ν := by
      have hm := integral_map (μ := Pν) (φ := fun y : Fin k → ℝ ↦ y ⟨j, hj⟩)
        (f := fun u : ℝ ↦ f u - m) (measurable_pi_apply _).aemeasurable
        (hf.sub_const m).aestronglyMeasurable
      rw [(hmp_coord ⟨j, hj⟩).map_eq] at hm
      exact hm.symm
    rw [hcomp, integral_sub hf_int1 (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  have hW_var : ∀ j ∈ Finset.range k, ∫ y, W j y ^ 2 ∂Pν = Var[f; ν] := fun j hj ↦ by
    have hj' := Finset.mem_range.mp hj
    simp_rw [hW_eq j hj']
    have hcomp : ∫ y : Fin k → ℝ, (f (y ⟨j, hj'⟩) - m) ^ 2 ∂Pν = ∫ u : ℝ, (f u - m) ^ 2 ∂ν := by
      have hm := integral_map (μ := Pν) (φ := fun y : Fin k → ℝ ↦ y ⟨j, hj'⟩)
        (f := fun u : ℝ ↦ (f u - m) ^ 2) (measurable_pi_apply _).aemeasurable
        ((hf.sub_const m).pow_const 2).aestronglyMeasurable
      rw [(hmp_coord ⟨j, hj'⟩).map_eq] at hm
      exact hm.symm
    rw [hcomp, variance_eq_integral hf.aemeasurable]
  have hsum_var : ∑ j ∈ Finset.range k, ∫ y, W j y ^ 2 ∂Pν = (k : ℝ) * Var[f; ν] := by
    rw [Finset.sum_congr rfl hW_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hW_mom3 : ∀ j ∈ Finset.range k, ∫ y, |W j y| ^ 3 ∂Pν = ∫ u, |f u - m| ^ 3 ∂ν :=
    fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      simp_rw [hW_eq j hj']
      have hm := integral_map (μ := Pν) (φ := fun y : Fin k → ℝ ↦ y ⟨j, hj'⟩)
        (f := fun u : ℝ ↦ |f u - m| ^ 3) (measurable_pi_apply _).aemeasurable
        ((continuous_abs.measurable.comp (hf.sub_const m)).pow_const 3).aestronglyMeasurable
      rw [(hmp_coord ⟨j, hj'⟩).map_eq] at hm
      exact hm.symm
  have hsum_mom3 : ∑ j ∈ Finset.range k, ∫ y, |W j y| ^ 3 ∂Pν =
      (k : ℝ) * ∫ u, |f u - m| ^ 3 ∂ν := by
    rw [Finset.sum_congr rfl hW_mom3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_W : ∀ y : Fin k → ℝ, ∑ j ∈ Finset.range k, W j y = ∑ i : Fin k, f (y i) - (k : ℝ) * m :=
    fun y ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ W j y) k]
      have hterm : ∀ i : Fin k, W i.val y = f (y i) - m := fun i ↦ by
        simp only [W, i.isLt, ↓reduceDIte]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hW_aem hW_ind hW_int3 hW_mean
    (hsum_var.symm ▸ mul_pos hk_pos hvar) t
  have hset_eq : {y : Fin k → ℝ | (√(∑ j ∈ Finset.range k, ∫ y', W j y' ^ 2 ∂Pν))⁻¹ *
      ∑ j ∈ Finset.range k, W j y ≤ t} =
      {y : Fin k → ℝ | (∑ i, f (y i) - (k : ℝ) * m) / σ ≤ t} := by
    ext y
    simp only [Set.mem_ofPred_eq, hsum_var, hsum_W, σ, div_eq_inv_mul]
  have hrhs_eq : 27 * (∑ j ∈ Finset.range k, ∫ y, W j y ^ 2 ∂Pν) ^ (-(3 / 2 : ℝ)) *
      ∑ j ∈ Finset.range k, ∫ y, |W j y| ^ 3 ∂Pν =
      27 * ((k : ℝ) * ∫ u, |f u - m| ^ 3 ∂ν) / σ ^ 3 := by
    rw [hsum_var, hsum_mom3]
    have hpos : 0 < (k : ℝ) * Var[f; ν] := mul_pos hk_pos hvar
    have hrpow : ((k : ℝ) * Var[f; ν]) ^ (-(3 / 2 : ℝ)) = (σ ^ 3)⁻¹ := by
      rw [Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / 2 by norm_num,
        Real.rpow_div_two_eq_sqrt _ hpos.le, Real.rpow_natCast]
    rw [hrpow]; ring
  rwa [hset_eq, hrhs_eq] at hbe

/-- $L^2$ deviation bound for partial sums of squares of bounded-support increments:
`∫ y : Fin k → ℝ, (∑ i, y i ^ 2 - k / n) ^ 2 ≤ 3 * R`. -/
theorem bounded_sqSum_L2_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) {x R : ℝ} (hx : 0 ≤ x) (hR0 : 0 < R)
    (hR_le : R ≤ Real.exp (-32)) (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3) :
    ∫ y : Fin k → ℝ, (∑ i : Fin k, y i ^ 2 - (k : ℝ) / (n : ℝ)) ^ 2
      ∂(Measure.pi (fun _ : Fin k ↦ μ)) ≤ 3 * R := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1x_ge1 : 1 ≤ 1 + x := by linarith
  set a := (1 + x)⁻¹
  have ha_le1 : a ≤ 1 := inv_le_one_of_one_le₀ h1x_ge1
  have hint2 : Integrable (fun u : ℝ ↦ u ^ 2) μ :=
    Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable (a ^ 2)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have hint3_abs : Integrable (fun u : ℝ ↦ |u| ^ 3) μ :=
    Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
  have hint4 : Integrable (fun u : ℝ ↦ u ^ 4) μ :=
    Integrable.of_bound (continuous_id.pow 4).aestronglyMeasurable (a ^ 4)
      (hsupp.mono fun u hu ↦ by
        have h4 : u ^ 4 = |u| ^ 4 := by
          calc u ^ 4 = (u ^ 2) ^ 2 := by ring
            _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |u| ^ 4 := by ring
        rw [Real.norm_of_nonneg (by positivity), h4]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 4)
  set m2 := ∫ u, u ^ 2 ∂μ
  set m3 := ∫ u, |u| ^ 3 ∂μ
  have hm3_le : (n : ℝ) * m3 ≤ 2 * R :=
    hm3.trans (div_le_self (by positivity) (one_le_pow₀ h1x_ge1))
  have hm4_le : (n : ℝ) * (∫ u, u ^ 4 ∂μ) ≤ 2 * R := by
    have hpt : ∀ᵐ u ∂μ, u ^ 4 ≤ a * |u| ^ 3 := hsupp.mono fun u hu ↦ by
      have h4 : u ^ 4 = |u| * |u| ^ 3 := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |u| * |u| ^ 3 := by ring
      rw [h4]; exact mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg _) 3)
    have hmono := integral_mono_ae hint4 (hint3_abs.const_mul a) hpt
    rw [integral_const_mul] at hmono
    calc (n : ℝ) * (∫ u, u ^ 4 ∂μ) ≤ (n : ℝ) * (a * m3) :=
          mul_le_mul_of_nonneg_left hmono hn_pos.le
      _ = a * ((n : ℝ) * m3) := by ring
      _ ≤ 1 * (2 * R) := mul_le_mul ha_le1 hm3_le
          (mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)) (by norm_num)
      _ = 2 * R := one_mul _
  let Pk := Measure.pi (fun _ : Fin k ↦ μ)
  have hsq_memLp : MemLp (fun u : ℝ ↦ u ^ 2) 2 μ :=
    MemLp.of_bound (continuous_id.pow 2).aestronglyMeasurable (a ^ 2)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have hS_var :
      Var[fun y : Fin k → ℝ ↦ ∑ i, y i ^ 2; Pk] = (k : ℝ) * Var[fun u : ℝ ↦ u ^ 2; μ] := by
    have hpi := variance_sum_pi (μ := fun _ : Fin k ↦ μ) (X := fun _ (u : ℝ) ↦ u ^ 2)
      (fun _ ↦ hsq_memLp)
    have hsum_fn : (∑ i : Fin k, fun y : Fin k → ℝ ↦ y i ^ 2) = fun y ↦ ∑ i, y i ^ 2 := by
      ext y; simp
    rw [hsum_fn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
    exact hpi
  have hmp : ∀ i : Fin k, MeasurePreserving (fun y : Fin k → ℝ ↦ y i) Pk μ :=
    fun i ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ) i
  have hS_int : Integrable (fun y : Fin k → ℝ ↦ ∑ i, y i ^ 2) Pk :=
    integrable_finsetSum _ fun i _ ↦ (hmp i).integrable_comp_of_integrable hint2
  have hS_memLp : MemLp (fun y : Fin k → ℝ ↦ ∑ i, y i ^ 2) 2 Pk :=
    memLp_finsetSum _ fun i _ ↦ hsq_memLp.comp_measurePreserving (hmp i)
  have hS_mean : ∫ y : Fin k → ℝ, ∑ i, y i ^ 2 ∂Pk = (k : ℝ) * m2 := by
    rw [integral_finsetSum (f := fun (i : Fin k) (y : Fin k → ℝ) ↦ y i ^ 2) _
      fun i _ ↦ (hmp i).integrable_comp_of_integrable hint2]
    have hterm : ∀ i : Fin k, ∫ y : Fin k → ℝ, y i ^ 2 ∂Pk = m2 := fun i ↦ by
      have hm := integral_map (μ := Pk) (φ := fun y : Fin k → ℝ ↦ y i)
        (f := fun u : ℝ ↦ u ^ 2) (measurable_pi_apply i).aemeasurable
        (continuous_id.pow 2).aestronglyMeasurable
      rw [(hmp i).map_eq] at hm
      exact hm.symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set bias := (k : ℝ) * (m2 - 1 / (n : ℝ))
  have hdecomp : ∫ y : Fin k → ℝ, (∑ i, y i ^ 2 - (k : ℝ) / (n : ℝ)) ^ 2 ∂Pk =
      Var[fun y : Fin k → ℝ ↦ ∑ i, y i ^ 2; Pk] + bias ^ 2 := by
    rw [variance_eq_integral hS_memLp.aestronglyMeasurable.aemeasurable, hS_mean]
    have h1 : (fun y : Fin k → ℝ ↦ (∑ i, y i ^ 2 - (k : ℝ) / (n : ℝ)) ^ 2) =
        fun y ↦ (∑ i, y i ^ 2 - (k : ℝ) * m2) ^ 2 +
          2 * bias * (∑ i, y i ^ 2 - (k : ℝ) * m2) + bias ^ 2 := by
      ext y
      have : ∑ i, y i ^ 2 - (k : ℝ) / (n : ℝ) = (∑ i, y i ^ 2 - (k : ℝ) * m2) + bias := by
        simp only [bias]; ring
      rw [this]; ring
    have hc_int : Integrable (fun y : Fin k → ℝ ↦ ∑ i, y i ^ 2 - (k : ℝ) * m2) Pk :=
      hS_int.sub (integrable_const _)
    have hcsq_int : Integrable (fun y : Fin k → ℝ ↦ (∑ i, y i ^ 2 - (k : ℝ) * m2) ^ 2) Pk :=
      (hS_memLp.sub (memLp_const _)).integrable_sq
    have h12_int : Integrable (fun y : Fin k → ℝ ↦
        (∑ i, y i ^ 2 - (k : ℝ) * m2) ^ 2 + 2 * bias * (∑ i, y i ^ 2 - (k : ℝ) * m2)) Pk :=
      hcsq_int.add (hc_int.const_mul _)
    rw [h1, integral_add h12_int (integrable_const _),
      integral_add hcsq_int (hc_int.const_mul _), integral_const_mul,
      integral_sub hS_int (integrable_const _), hS_mean, integral_const, probReal_univ, one_smul,
      sub_self, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hvar_u2 : Var[fun u : ℝ ↦ u ^ 2; μ] ≤ ∫ u, u ^ 4 ∂μ := by
    rw [variance_eq_sub hsq_memLp]
    have h1 : (fun u : ℝ ↦ (u ^ 2) ^ 2) = fun u ↦ u ^ 4 := by ext u; ring
    change (∫ u, (u ^ 2) ^ 2 ∂μ) - m2 ^ 2 ≤ ∫ u, u ^ 4 ∂μ
    rw [h1]; linarith only [sq_nonneg m2]
  have hbias_le : |bias| ≤ 2 * R := by
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have h1 : bias = ((k : ℝ) / (n : ℝ)) * ((n : ℝ) * m2 - 1) := by
      simp only [bias]; field_simp
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    have hkn1 : (k : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hkn_r hn_pos.le
    have hm2_le : |(n : ℝ) * m2 - 1| ≤ 2 * R :=
      hm2.trans (div_le_self (by positivity) (one_le_pow₀ h1x_ge1))
    calc (k : ℝ) / (n : ℝ) * |(n : ℝ) * m2 - 1| ≤ 1 * (2 * R) :=
          mul_le_mul hkn1 hm2_le (abs_nonneg _) (by norm_num)
      _ = 2 * R := one_mul _
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hterm1 : (k : ℝ) * Var[fun u : ℝ ↦ u ^ 2; μ] ≤ 2 * R :=
    calc (k : ℝ) * Var[fun u : ℝ ↦ u ^ 2; μ] ≤ (k : ℝ) * ∫ u, u ^ 4 ∂μ :=
          mul_le_mul_of_nonneg_left hvar_u2 (Nat.cast_nonneg k)
      _ ≤ (n : ℝ) * ∫ u, u ^ 4 ∂μ :=
          mul_le_mul_of_nonneg_right hkn_r (integral_nonneg fun _ ↦ by positivity)
      _ ≤ 2 * R := hm4_le
  have hterm2 : bias ^ 2 ≤ R := by
    rw [← sq_abs]
    have hsq : |bias| ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbias_le 2
    have hr : (2 * R) ^ 2 ≤ R := by nlinarith only [hR0, hR_2048]
    linarith only [hsq, hr]
  rw [hdecomp, hS_var]
  linarith only [hterm1, hterm2]

end

/-! ### Small-deviation bounded moderate deviation (`0 < x ≤ 6`) -/

private lemma small_x_linear_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx0 : 0 < x) (hx6 : x ≤ 6)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm1 : (n : ℝ) * |∫ u, u ∂μ| ≤ 2 * R / (1 + x))
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3) :
    let f : ℝ → ℝ := fun u ↦ u - (x / 2) * (u ^ 2 - 1 / (n : ℝ))
    (∀ᵐ u ∂μ, |f u| ≤ 7) ∧
    (n : ℝ) * |μ[f]| ≤ 3 * R ∧
    |(n : ℝ) * Var[f; μ] - 1| ≤ 9 * R ∧
    (n : ℝ) * (∫ u, |f u - μ[f]| ^ 3 ∂μ) ≤ 45 * R := by
  intro f
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048
  obtain ⟨hcube, _⟩ := bounded_sampleSize_cube_bound hn hx0.le hR0 hR_le hsupp hm2 hm3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx0]
  have h1x_pos : 0 < 1 + x := by linarith only [hx0]
  set a := (1 + x)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr h1x_pos
  have ha_le1 : a ≤ 1 := inv_le_one_of_one_le₀ h1x_ge1
  have hinv_n : (1 : ℝ) / (n : ℝ) ≤ 32 * R ^ 2 := by
    have h1 : (1 : ℝ) ≤ (1 + x) ^ 6 := one_le_pow₀ h1x_ge1
    rw [div_le_iff₀ hn_pos]; linarith only [h1, hcube]
  have hint1 : Integrable (fun u : ℝ ↦ u) μ :=
    Integrable.of_bound aestronglyMeasurable_id a
      (hsupp.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
  have hint2 : Integrable (fun u : ℝ ↦ u ^ 2) μ :=
    Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable (a ^ 2)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have hint3_abs : Integrable (fun u : ℝ ↦ |u| ^ 3) μ :=
    Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
  have hint3 : Integrable (fun u : ℝ ↦ u ^ 3) μ :=
    Integrable.of_bound (continuous_id.pow 3).aestronglyMeasurable (a ^ 3)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 3)
  have hint4 : Integrable (fun u : ℝ ↦ u ^ 4) μ :=
    Integrable.of_bound (continuous_id.pow 4).aestronglyMeasurable (a ^ 4)
      (hsupp.mono fun u hu ↦ by
        have h4 : u ^ 4 = |u| ^ 4 := by
          calc u ^ 4 = (u ^ 2) ^ 2 := by ring
            _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |u| ^ 4 := by ring
        rw [Real.norm_of_nonneg (by positivity), h4]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 4)
  set m1 := ∫ u, u ∂μ
  set m2 := ∫ u, u ^ 2 ∂μ
  set m3 := ∫ u, |u| ^ 3 ∂μ
  have hm3_le : (n : ℝ) * m3 ≤ 2 * R :=
    hm3.trans (div_le_self (by positivity) (one_le_pow₀ h1x_ge1))
  have hf_meas : Measurable f :=
    measurable_id.sub (measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const))
  have hf_supp : ∀ᵐ u ∂μ, |f u| ≤ 7 := hsupp.mono fun u hu ↦ by
    have hu1 : |u| ≤ 1 := hu.trans ha_le1
    have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [abs_nonneg u, hu1]
    have hinv1 : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    calc |f u| ≤ |u| + |(x / 2) * (u ^ 2 - 1 / (n : ℝ))| := abs_sub _ _
      _ = |u| + (x / 2) * |u ^ 2 - 1 / (n : ℝ)| := by rw [abs_mul, abs_of_pos (half_pos hx0)]
      _ ≤ 1 + (6 / 2) * (|u ^ 2| + |1 / (n : ℝ)|) := by
          have := abs_sub (u ^ 2) (1 / (n : ℝ))
          nlinarith only [hu1, hx6, this, abs_nonneg (u ^ 2 - 1 / (n : ℝ))]
      _ ≤ 7 := by
          rw [abs_of_nonneg (sq_nonneg u), abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
          linarith only [hu2, hinv1]
  set mf := ∫ u, f u ∂μ
  have hmf_eq : mf = m1 - (x / 2) * (m2 - 1 / (n : ℝ)) := by
    have hsub_int : Integrable (fun u : ℝ ↦ u ^ 2 - 1 / (n : ℝ)) μ :=
      hint2.sub (integrable_const _)
    have hmul_int : Integrable (fun u : ℝ ↦ (x / 2) * (u ^ 2 - 1 / (n : ℝ))) μ :=
      hsub_int.const_mul _
    simp only [mf, f]
    rw [integral_sub hint1 hmul_int, integral_const_mul,
      integral_sub hint2 (integrable_const _), integral_const, probReal_univ, one_smul]
  have hnmf_le : (n : ℝ) * |mf| ≤ 3 * R := by
    have heq : (n : ℝ) * mf = (n : ℝ) * m1 - (x / 2) * ((n : ℝ) * m2 - 1) := by
      rw [hmf_eq]; field_simp
    rw [← abs_of_pos hn_pos, ← abs_mul, heq]
    calc |(n : ℝ) * m1 - (x / 2) * ((n : ℝ) * m2 - 1)|
        ≤ |(n : ℝ) * m1| + |(x / 2) * ((n : ℝ) * m2 - 1)| := abs_sub _ _
      _ = (n : ℝ) * |m1| + (x / 2) * |(n : ℝ) * m2 - 1| := by
          rw [abs_mul, abs_of_pos hn_pos, abs_mul, abs_of_pos (half_pos hx0)]
      _ ≤ 2 * R / (1 + x) + (x / 2) * (2 * R / (1 + x) ^ 2) := add_le_add hm1
          (mul_le_mul_of_nonneg_left hm2 (half_pos hx0).le)
      _ ≤ 2 * R + 1 * R := by
          have h1 : 2 * R / (1 + x) ≤ 2 * R := div_le_self (by positivity) h1x_ge1
          have h2' : x / (1 + x) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith only [hx0]
          have h3' : (x / 2) * (2 * R / (1 + x) ^ 2) = R * (x / (1 + x) ^ 2) := by ring
          have h4 : R * (x / (1 + x) ^ 2) ≤ R := mul_le_of_le_one_right hR0.le h2'
          linarith only [h1, h3', h4]
      _ = 3 * R := by ring
  have hnf2_diff : |(n : ℝ) * (∫ u, f u ^ 2 ∂μ) - 1| ≤ 8 * R := by
    have hexp : (fun u : ℝ ↦ f u ^ 2) = fun u ↦
        u ^ 2 - x * u ^ 3 + (x / (n : ℝ)) * u + (x ^ 2 / 4) * (u ^ 2 - 1 / (n : ℝ)) ^ 2 := by
      ext u; simp only [f]; ring
    have hrem_int : Integrable (fun u : ℝ ↦ (u ^ 2 - 1 / (n : ℝ)) ^ 2) μ := by
      have : (fun u : ℝ ↦ (u ^ 2 - 1 / (n : ℝ)) ^ 2) =
          fun u ↦ u ^ 4 - (2 / (n : ℝ)) * u ^ 2 + (1 / (n : ℝ)) ^ 2 := by ext u; ring
      rw [this]; exact (hint4.sub (hint2.const_mul _)).add (integrable_const _)
    have h23 : Integrable (fun u : ℝ ↦ u ^ 2 - x * u ^ 3) μ := hint2.sub (hint3.const_mul _)
    have h123 : Integrable (fun u : ℝ ↦ u ^ 2 - x * u ^ 3 + (x / (n : ℝ)) * u) μ :=
      h23.add (hint1.const_mul _)
    have hrem_cm : Integrable (fun u : ℝ ↦ (x ^ 2 / 4) * (u ^ 2 - 1 / (n : ℝ)) ^ 2) μ :=
      hrem_int.const_mul _
    have hint_part : ∫ u, f u ^ 2 ∂μ =
        m2 - x * (∫ u, u ^ 3 ∂μ) + (x / (n : ℝ)) * m1 +
          (x ^ 2 / 4) * (∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ) := by
      rw [hexp, integral_add h123 hrem_cm, integral_add h23 (hint1.const_mul _),
        integral_sub hint2 (hint3.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have h3_bound : (n : ℝ) * (x * |∫ u, u ^ 3 ∂μ|) ≤ 2 * R := by
      have hle : |∫ u, u ^ 3 ∂μ| ≤ m3 := by
        have h1 : ‖∫ u, u ^ 3 ∂μ‖ ≤ ∫ u, ‖u ^ 3‖ ∂μ :=
          norm_integral_le_integral_norm (μ := μ) (fun u : ℝ ↦ u ^ 3)
        simp only [Real.norm_eq_abs, abs_pow] at h1
        exact h1
      have hx_div : x / (1 + x) ^ 3 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : (1 + x) ^ 3 = 1 + 3 * x + 3 * x ^ 2 + x ^ 3 := by ring
        have h2 : 0 ≤ x ^ 2 := sq_nonneg x
        have h3 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
        linarith only [hx0, h1, h2, h3]
      calc (n : ℝ) * (x * |∫ u, u ^ 3 ∂μ|) = x * ((n : ℝ) * |∫ u, u ^ 3 ∂μ|) := by ring
        _ ≤ x * ((n : ℝ) * m3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hn_pos.le) hx0.le
        _ ≤ x * (2 * R / (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hm3 hx0.le
        _ = 2 * R * (x / (1 + x) ^ 3) := by ring
        _ ≤ 2 * R := mul_le_of_le_one_right (by positivity) hx_div
    have h1_bound : (n : ℝ) * ((x / (n : ℝ)) * |m1|) ≤ 2 * R := by
      have h1 : (n : ℝ) * ((x / (n : ℝ)) * |m1|) = x * |m1| := by field_simp
      rw [h1]
      have h2' : |m1| ≤ 2 * R / (1 + x) :=
        (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hn)).trans hm1
      have h3' : x / (1 + x) ≤ 1 := by rw [div_le_one h1x_pos]; linarith only [hx0]
      calc x * |m1| ≤ x * (2 * R / (1 + x)) := mul_le_mul_of_nonneg_left h2' hx0.le
        _ = 2 * R * (x / (1 + x)) := by ring
        _ ≤ 2 * R := mul_le_of_le_one_right (by positivity) h3'
    have hrem_bound : (n : ℝ) * ((x ^ 2 / 4) * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ) ≤ 2 * R := by
      have hpt : ∀ u : ℝ, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ≤ u ^ 4 + (1 / (n : ℝ)) ^ 2 := fun u ↦ by
        have hcross : 0 ≤ 2 * u ^ 2 * (1 / (n : ℝ)) := by positivity
        nlinarith only [hcross]
      have hmono : ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ ≤ (∫ u, u ^ 4 ∂μ) + (1 / (n : ℝ)) ^ 2 := by
        have h1 : ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ ≤ ∫ u, (u ^ 4 + (1 / (n : ℝ)) ^ 2) ∂μ :=
          integral_mono hrem_int (hint4.add (integrable_const _)) hpt
        have h2 : ∫ u, (u ^ 4 + (1 / (n : ℝ)) ^ 2) ∂μ = (∫ u, u ^ 4 ∂μ) + (1 / (n : ℝ)) ^ 2 := by
          rw [integral_add hint4 (integrable_const _), integral_const, probReal_univ, one_smul]
        exact h1.trans_eq h2
      have h4_tight : (n : ℝ) * (∫ u, u ^ 4 ∂μ) ≤ 2 * R / (1 + x) ^ 4 := by
        have hpt4 : ∀ᵐ u ∂μ, u ^ 4 ≤ a * |u| ^ 3 := hsupp.mono fun u hu ↦ by
          have h4 : u ^ 4 = |u| * |u| ^ 3 := by
            calc u ^ 4 = (u ^ 2) ^ 2 := by ring
              _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |u| * |u| ^ 3 := by ring
          rw [h4]; exact mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg _) 3)
        have hmo := integral_mono_ae hint4 (hint3_abs.const_mul a) hpt4
        rw [integral_const_mul] at hmo
        calc (n : ℝ) * (∫ u, u ^ 4 ∂μ) ≤ (n : ℝ) * (a * m3) :=
              mul_le_mul_of_nonneg_left hmo hn_pos.le
          _ = a * ((n : ℝ) * m3) := by ring
          _ ≤ a * (2 * R / (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hm3 ha_pos.le
          _ = 2 * R / (1 + x) ^ 4 := by simp only [a]; field_simp
      have hx2_div : x ^ 2 / (1 + x) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : (1 + x) ^ 4 = 1 + 4 * x + 6 * x ^ 2 + 4 * x ^ 3 + x ^ 4 := by ring
        have h2 : 0 ≤ x ^ 2 := sq_nonneg x
        have h3 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
        have h4 : 0 ≤ x ^ 4 := pow_nonneg hx0.le 4
        linarith only [hx0, h1, h2, h3, h4]
      have hnsum : (n : ℝ) * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ ≤
          2 * R / (1 + x) ^ 4 + 32 * R ^ 2 := by
        have h1 : (n : ℝ) * ((∫ u, u ^ 4 ∂μ) + (1 / (n : ℝ)) ^ 2) =
            (n : ℝ) * (∫ u, u ^ 4 ∂μ) + 1 / (n : ℝ) := by field_simp
        have h2' : (n : ℝ) * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ ≤
            (n : ℝ) * ((∫ u, u ^ 4 ∂μ) + (1 / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hmono hn_pos.le
        linarith only [h1, h2', h4_tight, hinv_n]
      calc (n : ℝ) * ((x ^ 2 / 4) * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ)
          = (x ^ 2 / 4) * ((n : ℝ) * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ) := by ring
        _ ≤ (x ^ 2 / 4) * (2 * R / (1 + x) ^ 4 + 32 * R ^ 2) :=
            mul_le_mul_of_nonneg_left hnsum (by positivity)
        _ = (R / 2) * (x ^ 2 / (1 + x) ^ 4) + 8 * x ^ 2 * R ^ 2 := by ring
        _ ≤ R / 2 + 8 * 36 * (R * (1 / 2048)) := by
            have h1 : (R / 2) * (x ^ 2 / (1 + x) ^ 4) ≤ R / 2 :=
              mul_le_of_le_one_right (by positivity) hx2_div
            have h2' : x ^ 2 ≤ 36 := by nlinarith only [hx0, hx6]
            have h3' : R ^ 2 ≤ R * (1 / 2048) := by nlinarith only [hR0, hR_2048]
            nlinarith only [h1, h2', h3', hR0]
        _ ≤ 2 * R := by linarith only [hR0]
    have hm2_le : |(n : ℝ) * m2 - 1| ≤ 2 * R :=
      hm2.trans (div_le_self (by positivity) (one_le_pow₀ h1x_ge1))
    rw [hint_part]
    have hsplit : (n : ℝ) * (m2 - x * (∫ u, u ^ 3 ∂μ) + x / (n : ℝ) * m1 +
        x ^ 2 / 4 * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ) - 1 =
        ((n : ℝ) * m2 - 1) + -((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ)) +
          ((n : ℝ) * (x / (n : ℝ) * m1)) +
          ((n : ℝ) * (x ^ 2 / 4 * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ)) := by ring
    rw [hsplit]
    have hrem_nn : 0 ≤ (n : ℝ) * (x ^ 2 / 4 * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ) :=
      mul_nonneg hn_pos.le (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    have ha1 : |-((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ))| = (n : ℝ) * (x * |∫ u, u ^ 3 ∂μ|) := by
      rw [abs_neg, abs_mul, abs_of_pos hn_pos, abs_mul, abs_of_pos hx0]
    have ha2 : |(n : ℝ) * (x / (n : ℝ) * m1)| = (n : ℝ) * (x / (n : ℝ) * |m1|) := by
      rw [abs_mul, abs_of_pos hn_pos, abs_mul, abs_of_pos (div_pos hx0 hn_pos)]
    have htri :
        |((n : ℝ) * m2 - 1) + -((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ)) +
            ((n : ℝ) * (x / (n : ℝ) * m1)) +
            ((n : ℝ) * (x ^ 2 / 4 * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ))| ≤
          |(n : ℝ) * m2 - 1| + (n : ℝ) * (x * |∫ u, u ^ 3 ∂μ|) +
            (n : ℝ) * (x / (n : ℝ) * |m1|) +
            (n : ℝ) * (x ^ 2 / 4 * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ) := by
      have h12 : |((n : ℝ) * m2 - 1) + -((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ))| ≤
          |(n : ℝ) * m2 - 1| + |-((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ))| := abs_add_le _ _
      have h123 : |((n : ℝ) * m2 - 1) + -((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ)) +
            ((n : ℝ) * (x / (n : ℝ) * m1))| ≤
          |((n : ℝ) * m2 - 1) + -((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ))| +
            |(n : ℝ) * (x / (n : ℝ) * m1)| := abs_add_le _ _
      have h1234 : |((n : ℝ) * m2 - 1) + -((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ)) +
            ((n : ℝ) * (x / (n : ℝ) * m1)) +
            ((n : ℝ) * (x ^ 2 / 4 * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ))| ≤
          |((n : ℝ) * m2 - 1) + -((n : ℝ) * (x * ∫ u, u ^ 3 ∂μ)) +
            ((n : ℝ) * (x / (n : ℝ) * m1))| +
            |(n : ℝ) * (x ^ 2 / 4 * ∫ u, (u ^ 2 - 1 / (n : ℝ)) ^ 2 ∂μ)| := abs_add_le _ _
      rw [ha1] at h12
      rw [ha2] at h123
      rw [abs_of_nonneg hrem_nn] at h1234
      linarith only [h12, h123, h1234]
    linarith only [htri, hm2_le, h3_bound, h1_bound, hrem_bound]
  have hvar_eq : Var[f; μ] = (∫ u, f u ^ 2 ∂μ) - mf ^ 2 := by
    have hmem : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable 7
      (hf_supp.mono fun u hu ↦ by rwa [Real.norm_eq_abs])
    rw [variance_eq_sub hmem]; rfl
  have hnmf_sq : (n : ℝ) * mf ^ 2 ≤ R := by
    have h1 : ((n : ℝ) * |mf|) ^ 2 ≤ (3 * R) ^ 2 := pow_le_pow_left₀ (by positivity) hnmf_le 2
    have h2' : (n : ℝ) * mf ^ 2 = ((n : ℝ) * |mf|) ^ 2 / (n : ℝ) := by
      rw [mul_pow, sq_abs]; field_simp
    rw [h2']
    calc ((n : ℝ) * |mf|) ^ 2 / (n : ℝ) ≤ (3 * R) ^ 2 / 1 := by gcongr; exact_mod_cast hn
      _ = 9 * R ^ 2 := by ring
      _ ≤ R := by nlinarith only [hR0, hR_2048]
  have hnvar_diff : |(n : ℝ) * Var[f; μ] - 1| ≤ 9 * R := by
    rw [hvar_eq, mul_sub]
    have hsplit : (n : ℝ) * (∫ u, f u ^ 2 ∂μ) - (n : ℝ) * mf ^ 2 - 1 =
        ((n : ℝ) * (∫ u, f u ^ 2 ∂μ) - 1) - (n : ℝ) * mf ^ 2 := by ring
    rw [hsplit]
    have hnn : 0 ≤ (n : ℝ) * mf ^ 2 := mul_nonneg hn_pos.le (sq_nonneg mf)
    calc |((n : ℝ) * (∫ u, f u ^ 2 ∂μ) - 1) - (n : ℝ) * mf ^ 2|
        ≤ |(n : ℝ) * (∫ u, f u ^ 2 ∂μ) - 1| + |(n : ℝ) * mf ^ 2| := abs_sub _ _
      _ = |(n : ℝ) * (∫ u, f u ^ 2 ∂μ) - 1| + (n : ℝ) * mf ^ 2 := by rw [abs_of_nonneg hnn]
      _ ≤ 8 * R + R := add_le_add hnf2_diff hnmf_sq
      _ = 9 * R := by ring
  have hf_mom3 : (n : ℝ) * (∫ u, |f u - mf| ^ 3 ∂μ) ≤ 45 * R := by
    set c := x / (2 * (n : ℝ)) + |mf|
    have hc_le : c ≤ 6 / (n : ℝ) := by
      have hmf1 : |mf| ≤ 3 * R / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith only [hnmf_le])
      have h1 : x / (2 * (n : ℝ)) ≤ 3 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hx6, hn_pos]
      have h2' : 3 * R / (n : ℝ) ≤ 3 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hR_2048]) hn_pos.le
      have h36 : (3 : ℝ) / (n : ℝ) + 3 / (n : ℝ) = 6 / (n : ℝ) := by ring
      dsimp only [c]; linarith only [hmf1, h1, h2', h36]
    have hpt : ∀ᵐ u ∂μ, |f u - mf| ^ 3 ≤ 9 * (|u| ^ 3 + |u| ^ 3 + c ^ 3) :=
      hsupp.mono fun u hu ↦ by
        have h1 : |f u - mf| ≤ |u| + (x / 2) * u ^ 2 + c := by
          have hid : f u - mf = u - (x / 2) * u ^ 2 + (x / (2 * (n : ℝ)) - mf) := by
            simp only [f]; field_simp; ring
          rw [hid]
          calc |u - (x / 2) * u ^ 2 + (x / (2 * (n : ℝ)) - mf)|
              ≤ |u - (x / 2) * u ^ 2| + |x / (2 * (n : ℝ)) - mf| := abs_add_le _ _
            _ ≤ (|u| + |(x / 2) * u ^ 2|) + (|x / (2 * (n : ℝ))| + |mf|) :=
                add_le_add (abs_sub _ _) (abs_sub _ _)
            _ = |u| + (x / 2) * u ^ 2 + c := by
                rw [abs_mul, abs_of_pos (half_pos hx0), abs_of_nonneg (sq_nonneg u),
                  abs_of_pos (div_pos hx0 (by positivity))]
        have h2' : (x / 2) * u ^ 2 ≤ |u| := by
          have hx_a : (x / 2) * a ≤ 1 := by
            simp only [a]; rw [mul_inv_le_iff₀ h1x_pos]; linarith only [hx0]
          calc (x / 2) * u ^ 2 = (x / 2) * (|u| * |u|) := by rw [← sq, sq_abs]
            _ ≤ (x / 2) * (a * |u|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (abs_nonneg u))
                  (half_pos hx0).le
            _ = ((x / 2) * a) * |u| := by ring
            _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hx_a (abs_nonneg u)
            _ = |u| := one_mul _
        have h3' : |f u - mf| ≤ |u| + |u| + c := by linarith only [h1, h2']
        have hcube_ineq : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
            (p + q + r) ^ 3 ≤ 9 * (p ^ 3 + q ^ 3 + r ^ 3) := fun p q r hp hq hr ↦ by
          nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (r - p),
            mul_nonneg hp (sq_nonneg (q - r)), mul_nonneg hq (sq_nonneg (r - p)),
            mul_nonneg hr (sq_nonneg (p - q))]
        calc |f u - mf| ^ 3 ≤ (|u| + |u| + c) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h3' 3
          _ ≤ 9 * (|u| ^ 3 + |u| ^ 3 + c ^ 3) :=
              hcube_ineq |u| |u| c (abs_nonneg _) (abs_nonneg _) (by positivity)
    have hint_lhs : Integrable (fun u : ℝ ↦ |f u - mf| ^ 3) μ :=
      Integrable.of_bound
        ((continuous_abs.measurable.comp (hf_meas.sub_const mf)).pow_const 3).aestronglyMeasurable
        ((7 + |mf|) ^ 3) (hf_supp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hu le_rfl)) 3)
    have hint_rhs : Integrable (fun u : ℝ ↦ 9 * (|u| ^ 3 + |u| ^ 3 + c ^ 3)) μ :=
      ((hint3_abs.add hint3_abs).add (integrable_const _)).const_mul 9
    have hmono : ∫ u, |f u - mf| ^ 3 ∂μ ≤ 9 * (2 * m3 + c ^ 3) := by
      have h1 : Integrable (fun u : ℝ ↦ |u| ^ 3 + |u| ^ 3) μ := hint3_abs.add hint3_abs
      have h2 : ∫ u, 9 * (|u| ^ 3 + |u| ^ 3 + c ^ 3) ∂μ = 9 * (2 * m3 + c ^ 3) := by
        rw [integral_const_mul, integral_add h1 (integrable_const _),
          integral_add hint3_abs hint3_abs, integral_const, probReal_univ, one_smul]
        ring
      exact (integral_mono_ae hint_lhs hint_rhs hpt).trans_eq h2
    have hnc3 : (n : ℝ) * c ^ 3 ≤ R := by
      have hc_nn : 0 ≤ c := by positivity
      calc (n : ℝ) * c ^ 3 ≤ (n : ℝ) * (6 / (n : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_nn hc_le 3) hn_pos.le
        _ = 216 * (1 / (n : ℝ)) ^ 2 := by field_simp; ring
        _ ≤ 216 * (32 * R ^ 2) ^ 2 := by gcongr
        _ = 221184 * R ^ 4 := by ring
        _ ≤ R := by
            have hR3 : R ^ 3 ≤ (1 / 2048 : ℝ) ^ 3 := pow_le_pow_left₀ hR0.le hR_2048 3
            nlinarith only [hR0, hR3]
    calc (n : ℝ) * ∫ u, |f u - mf| ^ 3 ∂μ ≤ 9 * (2 * ((n : ℝ) * m3) + (n : ℝ) * c ^ 3) := by
          nlinarith only [hn_pos, hmono]
      _ ≤ 9 * (2 * (2 * R) + R) := by linarith only [hm3_le, hnc3]
      _ = 45 * R := by ring
  exact ⟨hf_supp, hnmf_le, hnvar_diff, hf_mom3⟩

private lemma small_x_half_gap_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k1 k2 : ℕ} (hn : 1 ≤ n) (hk2 : 1 ≤ k2)
    (hk1_le : k1 ≤ n) (hk2_le : k2 ≤ n) (hk2_third : (n : ℝ) / 3 ≤ (k2 : ℝ))
    {x R : ℝ} (hx0 : 0 < x) (hx6 : x ≤ 6) (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_supp : ∀ᵐ u ∂μ, |f u| ≤ 7)
    (hvar_pos : 0 < Var[f; μ]) (hnvar_ge : (1 : ℝ) / 2 ≤ (n : ℝ) * Var[f; μ])
    (hf_mom3 : (n : ℝ) * (∫ u, |f u - μ[f]| ^ 3 ∂μ) ≤ 45 * R) (c0 : ℝ) :
    let P1 := Measure.pi (fun _ : Fin k1 ↦ μ)
    let P2 := Measure.pi (fun _ : Fin k2 ↦ μ)
    let H1 : (Fin k1 → ℝ) → ℝ := fun y1 ↦ (x / 2) * (∑ i, y1 i ^ 2 - (k1 : ℝ) / (n : ℝ)) ^ 2
    (P1.prod P2).real
        {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) |
          0 < H1 p.1 ∧ c0 - 2 * H1 p.1 ≤ ∑ i, f (p.1 i) + ∑ j, f (p.2 j) ∧
            ∑ i, f (p.1 i) + ∑ j, f (p.2 j) < c0} ≤ 67000 * R := by
  intro P1 P2 H1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set a := (1 + x)⁻¹
  let T1 : (Fin k1 → ℝ) → ℝ := fun y1 ↦ ∑ i, f (y1 i)
  let T2 : (Fin k2 → ℝ) → ℝ := fun y2 ↦ ∑ j, f (y2 j)
  let E : Set ((Fin k1 → ℝ) × (Fin k2 → ℝ)) :=
    {p | 0 < H1 p.1 ∧ c0 - 2 * H1 p.1 ≤ T1 p.1 + T2 p.2 ∧ T1 p.1 + T2 p.2 < c0}
  have hH1_meas : Measurable H1 :=
    measurable_const.mul (((Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).sub_const _).pow_const 2)
  have hT1_meas : Measurable T1 :=
    Finset.measurable_sum _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
  have hT2_meas : Measurable T2 :=
    Finset.measurable_sum _ fun j _ ↦ hf_meas.comp (measurable_pi_apply j)
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) | 0 < H1 p.1} :=
      measurableSet_lt measurable_const (hH1_meas.comp measurable_fst)
    have h2 : MeasurableSet
        {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) | c0 - 2 * H1 p.1 ≤ T1 p.1 + T2 p.2} :=
      measurableSet_le
        (measurable_const.sub (measurable_const.mul (hH1_meas.comp measurable_fst)))
        ((hT1_meas.comp measurable_fst).add (hT2_meas.comp measurable_snd))
    have h3 : MeasurableSet {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) | T1 p.1 + T2 p.2 < c0} :=
      measurableSet_lt
        ((hT1_meas.comp measurable_fst).add (hT2_meas.comp measurable_snd)) measurable_const
    exact h1.inter (h2.inter h3)
  have hprob_eq : (P1.prod P2).real E = ∫ y1, P2.real {y2 | (y1, y2) ∈ E} ∂P1 := by
    rw [← integral_indicator_one hE_meas]
    have hfp := integral_prod (μ := P1) (ν := P2)
      (f := E.indicator (fun _ : (Fin k1 → ℝ) × (Fin k2 → ℝ) ↦ (1 : ℝ)))
      ((integrable_const (1 : ℝ)).indicator hE_meas)
    refine hfp.trans ?_
    congr 1; ext y1
    have hsec_meas : MeasurableSet {y2 | (y1, y2) ∈ E} :=
      hE_meas.preimage (measurable_const.prodMk measurable_id)
    have hind : (fun y2 ↦ E.indicator (fun _ ↦ (1 : ℝ)) (y1, y2)) =
        {y2 | (y1, y2) ∈ E}.indicator 1 := by
      ext y2; by_cases h : (y1, y2) ∈ E <;> simp [h]
    rw [hind, integral_indicator_one hsec_meas]
  rw [hprob_eq]
  set σ2 := Real.sqrt ((k2 : ℝ) * Var[f; μ])
  have hσ2_ge : (1 : ℝ) / 3 ≤ σ2 := by
    have hk_var : (n : ℝ) * Var[f; μ] / 3 ≤ (k2 : ℝ) * Var[f; μ] := by
      nlinarith only [hk2_third, hvar_pos]
    have h2 : ((1 : ℝ) / 3) ^ 2 ≤ (k2 : ℝ) * Var[f; μ] := by linarith only [hnvar_ge, hk_var]
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)).symm.trans_le (Real.sqrt_le_sqrt h2)
  have hpt : ∀ y1 : Fin k1 → ℝ, P2.real {y2 | (y1, y2) ∈ E} ≤ 6 * H1 y1 + 66000 * R := fun y1 ↦ by
    by_cases hH : 0 < H1 y1
    · have hsec_eq : {y2 | (y1, y2) ∈ E} =
          {y2 : Fin k2 → ℝ | c0 - 2 * H1 y1 - T1 y1 ≤ ∑ j, f (y2 j) ∧
            ∑ j, f (y2 j) < (c0 - 2 * H1 y1 - T1 y1) + 2 * H1 y1} := by
        ext y2; simp only [E, Set.mem_ofPred_eq, T2, hH, true_and]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
      rw [hsec_eq]
      have hbe := pi_map_interval_prob_le (ν := μ) hk2 hf_meas hf_supp hvar_pos
        (by linarith only [hH] : 0 < 2 * H1 y1) (c0 - 2 * H1 y1 - T1 y1)
      have h1 : 2 * H1 y1 / σ2 ≤ 6 * H1 y1 := by
        calc 2 * H1 y1 / σ2 ≤ (2 * H1 y1) / (1 / 3) :=
              div_le_div_of_nonneg_left (by linarith only [hH]) (by norm_num) hσ2_ge
          _ = 6 * H1 y1 := by ring
      have h2 : 54 * ((k2 : ℝ) * ∫ u, |f u - μ[f]| ^ 3 ∂μ) / σ2 ^ 3 ≤ 66000 * R := by
        have hk2_m : (k2 : ℝ) * ∫ u, |f u - μ[f]| ^ 3 ∂μ ≤ 45 * R := by
          have hnn : 0 ≤ ∫ u, |f u - μ[f]| ^ 3 ∂μ :=
            integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
          have hle : (k2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2_le
          exact (mul_le_mul_of_nonneg_right hle hnn).trans hf_mom3
        have hσ3 : (1 : ℝ) / 27 ≤ σ2 ^ 3 := by
          calc (1 : ℝ) / 27 = (1 / 3 : ℝ) ^ 3 := by norm_num
            _ ≤ σ2 ^ 3 := pow_le_pow_left₀ (by norm_num) hσ2_ge 3
        calc 54 * ((k2 : ℝ) * ∫ u, |f u - μ[f]| ^ 3 ∂μ) / σ2 ^ 3
            ≤ (54 * (45 * R)) / (1 / 27) :=
              div_le_div₀ (by positivity) (by linarith only [hk2_m]) (by norm_num) hσ3
          _ = 65610 * R := by ring
          _ ≤ 66000 * R := by linarith only [hR0]
      exact hbe.trans (add_le_add h1 h2)
    · have hempty : {y2 | (y1, y2) ∈ E} = ∅ := by ext y2; simp [E, hH]
      rw [hempty, measureReal_empty]
      have hH1_nn : 0 ≤ H1 y1 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith only [hH1_nn, hR0]
  have hH1_int : Integrable H1 P1 := by
    have hbd : ∀ᵐ y1 ∂P1, |H1 y1| ≤ (x / 2) * ((k1 : ℝ) * a ^ 2 + 1) ^ 2 := by
      have hall : ∀ᵐ y1 ∂P1, ∀ i : Fin k1, |y1 i| ≤ a :=
        ae_all_iff.mpr fun i ↦
          (MeasureTheory.measurePreserving_eval (fun _ : Fin k1 ↦ μ) i).quasiMeasurePreserving.ae
            hsupp
      exact hall.mono fun y1 hy1 ↦ by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sq_abs]
        have h1 : |∑ i : Fin k1, y1 i ^ 2 - (k1 : ℝ) / (n : ℝ)| ≤ (k1 : ℝ) * a ^ 2 + 1 := by
          calc |∑ i : Fin k1, y1 i ^ 2 - (k1 : ℝ) / (n : ℝ)|
              ≤ |∑ i : Fin k1, y1 i ^ 2| + |(k1 : ℝ) / (n : ℝ)| := abs_sub _ _
            _ ≤ (∑ _i : Fin k1, a ^ 2) + 1 := by
                rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
                  abs_of_nonneg (by positivity)]
                refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
                  (div_le_one_of_le₀ (by exact_mod_cast hk1_le) hn_pos.le)
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy1 i) 2
            _ = (k1 : ℝ) * a ^ 2 + 1 := by simp
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact Integrable.of_bound hH1_meas.aestronglyMeasurable
      ((x / 2) * ((k1 : ℝ) * a ^ 2 + 1) ^ 2)
      (hbd.mono fun y1 hy1 ↦ by rwa [Real.norm_eq_abs])
  have hsec_int : Integrable (fun y1 ↦ P2.real {y2 | (y1, y2) ∈ E}) P1 := by
    have h1 := ((integrable_const (μ := P1.prod P2) (1 : ℝ)).indicator hE_meas).integral_prod_left
    refine h1.congr (Eventually.of_forall fun y1 ↦ ?_)
    have hsec_meas : MeasurableSet {y2 | (y1, y2) ∈ E} :=
      hE_meas.preimage (measurable_const.prodMk measurable_id)
    change ∫ y2, E.indicator (fun _ ↦ (1 : ℝ)) (y1, y2) ∂P2 = P2.real {y2 | (y1, y2) ∈ E}
    have hind : (fun y2 ↦ E.indicator (fun _ ↦ (1 : ℝ)) (y1, y2)) =
        {y2 | (y1, y2) ∈ E}.indicator 1 := by
      ext y2; by_cases h : (y1, y2) ∈ E <;> simp [h]
    rw [hind, integral_indicator_one hsec_meas]
  have h_rhs_int : Integrable (fun y1 ↦ 6 * H1 y1 + 66000 * R) P1 :=
    (hH1_int.const_mul 6).add (integrable_const _)
  have hEH1 : ∫ y1, H1 y1 ∂P1 ≤ 9 * R := by
    simp only [H1]
    rw [integral_const_mul]
    have hL2 := bounded_sqSum_L2_le hn hk1_le hx0.le hR0 hR_le hsupp hm2 hm3
    have hnn : 0 ≤ ∫ y1, (∑ i, y1 i ^ 2 - (k1 : ℝ) / (n : ℝ)) ^ 2 ∂P1 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith only [hx6, hL2, hnn]
  have hm_int : ∫ y1, P2.real {y2 | (y1, y2) ∈ E} ∂P1 ≤ ∫ y1, (6 * H1 y1 + 66000 * R) ∂P1 :=
    integral_mono hsec_int h_rhs_int hpt
  have hrhs_eq : ∫ y1, (6 * H1 y1 + 66000 * R) ∂P1 = 6 * (∫ y1, H1 y1 ∂P1) + 66000 * R := by
    rw [integral_add (hH1_int.const_mul 6) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  linarith only [hm_int, hrhs_eq, hEH1, hR0]

private lemma small_x_main_term_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx0 : 0 < x) (hx6 : x ≤ 6)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_supp : ∀ᵐ u ∂μ, |f u| ≤ 7)
    (hnmf_le : (n : ℝ) * |μ[f]| ≤ 3 * R)
    (hnvar_diff : |(n : ℝ) * Var[f; μ] - 1| ≤ 9 * R)
    (hf_mom3 : (n : ℝ) * (∫ u, |f u - μ[f]| ^ 3 ∂μ) ≤ 45 * R) :
    |(Measure.pi (fun _ : Fin n ↦ μ)).real {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} - gaussianQ x| ≤
      4000 * R := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnvar_ge : (1 : ℝ) / 2 ≤ (n : ℝ) * Var[f; μ] := by
    linarith only [(abs_le.mp hnvar_diff).1, hR_2048]
  have hvar_pos : 0 < Var[f; μ] := by nlinarith only [hnvar_ge, hn_pos]
  set mf := μ[f]
  let g : ℝ → ℝ := fun u ↦ -f u
  have hg_meas : Measurable g := hf_meas.neg
  have hg_supp : ∀ᵐ u ∂μ, |g u| ≤ 7 := hf_supp.mono fun u hu ↦ by simpa [g] using hu
  have hmg : μ[g] = -mf := by simp [g, integral_neg, mf]
  have hvarg : Var[g; μ] = Var[f; μ] := by
    rw [variance_eq_integral hg_meas.aemeasurable, variance_eq_integral hf_meas.aemeasurable, hmg]
    congr 1; ext u; simp only [g]; ring
  have hmom3g : ∫ u, |g u - -mf| ^ 3 ∂μ = ∫ u, |f u - mf| ^ 3 ∂μ := by
    congr 1; ext u
    simp only [g, sub_neg_eq_add, show -f u + mf = -(f u - mf) by ring, abs_neg]
  set σ := Real.sqrt ((n : ℝ) * Var[f; μ])
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith only [hnvar_ge])
  have hσ_ge : (1 : ℝ) / 2 ≤ σ := by
    have : ((1 : ℝ) / 2) ^ 2 ≤ (n : ℝ) * Var[f; μ] := by linarith only [hnvar_ge]
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt this)
  have hσ_sub : |σ - 1| ≤ 9 * R := by
    have hsq : σ ^ 2 - 1 = (n : ℝ) * Var[f; μ] - 1 := by
      rw [Real.sq_sqrt (by linarith only [hnvar_ge])]
    have hfac : |σ - 1| * (σ + 1) = |σ ^ 2 - 1| := by
      have h1 : σ ^ 2 - 1 = (σ - 1) * (σ + 1) := by ring
      have hpos : 0 < σ + 1 := by linarith only [hσ_pos]
      rw [h1, abs_mul, abs_of_pos hpos]
    have hle : |σ - 1| ≤ |σ ^ 2 - 1| := by nlinarith only [abs_nonneg (σ - 1), hσ_pos, hfac]
    exact hle.trans (hsq.symm ▸ hnvar_diff)
  set t := (-x + (n : ℝ) * mf) / σ
  have hbe := pi_map_cdf_sub_gaussian_le (ν := μ) hn hg_meas hg_supp (hvarg.symm ▸ hvar_pos) t
  simp only [hmg, hvarg, hmom3g] at hbe
  have hset_eq : {y : Fin n → ℝ | (∑ i, g (y i) - (n : ℝ) * -mf) / σ ≤ t} =
      {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} := by
    ext y
    simp only [Set.mem_ofPred_eq, g, Finset.sum_neg_distrib, t, div_le_div_iff_of_pos_right hσ_pos]
    constructor <;> intro h <;> linarith only [h]
  rw [hset_eq] at hbe
  have hbe_num : 27 * ((n : ℝ) * ∫ u, |f u - mf| ^ 3 ∂μ) / σ ^ 3 ≤ 3700 * R := by
    have hσ3 : (1 : ℝ) / 3 ≤ σ ^ 3 := by
      have h1 : (1 / 2 : ℝ) ≤ σ ^ 2 := by
        rw [Real.sq_sqrt (by linarith only [hnvar_ge])]; exact hnvar_ge
      have h3 : (1 / 3 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 3 := by norm_num
      have h4 : (1 / 2 : ℝ) ^ 3 ≤ (σ ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      have h5 : (1 / 3 : ℝ) ^ 2 ≤ (σ ^ 3) ^ 2 := by
        calc (1 / 3 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 3 := h3
          _ ≤ (σ ^ 2) ^ 3 := h4
          _ = (σ ^ 3) ^ 2 := by ring
      have hnn : 0 ≤ σ ^ 3 := pow_nonneg hσ_pos.le 3
      nlinarith only [h5, hnn]
    have hnum : 27 * ((n : ℝ) * ∫ u, |f u - mf| ^ 3 ∂μ) ≤ 27 * (45 * R) := by
      linarith only [hf_mom3]
    calc 27 * ((n : ℝ) * ∫ u, |f u - mf| ^ 3 ∂μ) / σ ^ 3
        ≤ (27 * (45 * R)) / (1 / 3) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hσ3
      _ = 3645 * R := by ring
      _ ≤ 3700 * R := by linarith only [hR0]
  have hcdf_eq : cdf (gaussianReal 0 1) t = gaussianQ (-t) := by
    simpa using (gaussianQ_eq_cdf_neg (-t)).symm
  have hq_diff : |gaussianQ (-t) - gaussianQ x| ≤ 120 * R := by
    have htdiff : |-t - x| ≤ 120 * R := by
      have heq : -t - x = (x * (1 - σ) - (n : ℝ) * mf) / σ := by
        simp only [t]; field_simp; ring
      rw [heq, abs_div, abs_of_pos hσ_pos]
      have hnum : |x * (1 - σ) - (n : ℝ) * mf| ≤ 57 * R := by
        calc |x * (1 - σ) - (n : ℝ) * mf|
            ≤ |x * (1 - σ)| + |(n : ℝ) * mf| := abs_sub _ _
          _ = x * |σ - 1| + (n : ℝ) * |mf| := by
              rw [abs_mul, abs_of_pos hx0, abs_sub_comm, abs_mul, abs_of_pos hn_pos]
          _ ≤ 6 * (9 * R) + 3 * R := by
              nlinarith only [hx0, hx6, hσ_sub, hnmf_le, abs_nonneg (σ - 1)]
          _ = 57 * R := by ring
      calc |x * (1 - σ) - (n : ℝ) * mf| / σ ≤ (57 * R) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hσ_ge
        _ ≤ 120 * R := by linarith only [hR0]
    exact (abs_gaussianQ_sub_le x (-t)).trans htdiff
  rw [hcdf_eq] at hbe
  calc |(Measure.pi (fun _ : Fin n ↦ μ)).real {y | x ≤ ∑ i, f (y i)} - gaussianQ x|
      ≤ |(Measure.pi (fun _ : Fin n ↦ μ)).real {y | x ≤ ∑ i, f (y i)} - gaussianQ (-t)| +
          |gaussianQ (-t) - gaussianQ x| := abs_sub_le _ _ _
    _ ≤ 3700 * R + 120 * R := add_le_add (hbe.trans hbe_num) hq_diff
    _ ≤ 4000 * R := by linarith only [hR0]

public section

/-- **Bounded-support self-normalized moderate deviation in the small-deviation regime
(`0 < x ≤ 6`)**: for a probability measure `μ` supported on `[-(1 + x)⁻¹, (1 + x)⁻¹]` with
nearly normalized moments controlled by `R ≤ exp (-32)`,
`|(Measure.pi (fun _ : Fin n ↦ μ)).real {y | x * √(∑ y i ^ 2) ≤ ∑ y i} - gaussianQ x|` is
at most `140000 * R`. -/
theorem bounded_selfNorm_moderate_deviation_small_x {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx0 : 0 < x) (hx6 : x ≤ 6)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm1 : (n : ℝ) * |∫ u, u ∂μ| ≤ 2 * R / (1 + x))
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3) :
    |(Measure.pi (fun _ : Fin n ↦ μ)).real
        {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} - gaussianQ x| ≤
      140000 * R := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048
  obtain ⟨_, hn128⟩ := bounded_sampleSize_cube_bound hn hx0.le hR0 hR_le hsupp hm2 hm3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set a := (1 + x)⁻¹
  let f : ℝ → ℝ := fun u ↦ u - (x / 2) * (u ^ 2 - 1 / (n : ℝ))
  have hf_meas : Measurable f :=
    measurable_id.sub (measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const))
  obtain ⟨hf_supp, hnmf_le, hnvar_diff, hf_mom3⟩ :=
    small_x_linear_moments hn hx0 hx6 hR0 hR_le hsupp hm1 hm2 hm3
  have hnvar_ge : (1 : ℝ) / 2 ≤ (n : ℝ) * Var[f; μ] := by
    linarith only [(abs_le.mp hnvar_diff).1, hR_2048]
  have hvar_pos : 0 < Var[f; μ] := by nlinarith only [hnvar_ge, hn_pos]
  let Pμ := Measure.pi (fun _ : Fin n ↦ μ)
  have hmain := small_x_main_term_le hn hx0 hx6 hR0 hR_le hf_meas hf_supp hnmf_le hnvar_diff hf_mom3
  have hsub_main : {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} ⊆
      {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hTf : ∑ i, f (y i) = (∑ i, y i) - (x / 2) * ((∑ i, y i ^ 2) - 1) := by
      simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hv_nn : 0 ≤ ∑ i : Fin n, y i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hamgm : Real.sqrt (∑ i, y i ^ 2) ≤ ((∑ i, y i ^ 2) + 1) / 2 := by
      have := sq_nonneg (Real.sqrt (∑ i, y i ^ 2) - 1)
      rw [sub_sq, Real.sq_sqrt hv_nn] at this; linarith only [this]
    rw [hTf] at hy
    nlinarith only [hy, hamgm, hx0]
  have hT_meas : MeasurableSet {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦
      hf_meas.comp (measurable_pi_apply i))
  set G := {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i ∧ ∑ i, f (y i) < x}
  have hG_eq : G = {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} \
      {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} := by
    ext y; simp [G, not_le]
  have hprob_gap : Pμ.real {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} -
      Pμ.real {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} = Pμ.real G := by
    rw [hG_eq, measureReal_sdiff hsub_main hT_meas]
  have hG_bound : Pμ.real G ≤ 136000 * R := by
    let Bbad := {y : Fin n → ℝ | (1 : ℝ) / 2 < |∑ i, y i ^ 2 - 1|}
    have hBbad_meas : MeasurableSet Bbad :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).sub_const 1))
    have hBbad_le : Pμ.real Bbad ≤ 12 * R := by
      have hint_sq : Integrable (fun y : Fin n → ℝ ↦ (∑ i, y i ^ 2 - 1) ^ 2) Pμ := by
        have hbd : ∀ᵐ y ∂Pμ, |(∑ i, y i ^ 2 - 1) ^ 2| ≤ ((n : ℝ) * a ^ 2 + 1) ^ 2 := by
          have hall : ∀ᵐ y ∂Pμ, ∀ i : Fin n, |y i| ≤ a :=
            ae_all_iff.mpr fun i ↦
              (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae
                hsupp
          exact hall.mono fun y hy ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 : |∑ i : Fin n, y i ^ 2 - 1| ≤ (n : ℝ) * a ^ 2 + 1 := by
              calc |∑ i : Fin n, y i ^ 2 - 1| ≤ |∑ i : Fin n, y i ^ 2| + |(1 : ℝ)| := abs_sub _ _
                _ = (∑ i : Fin n, y i ^ 2) + 1 := by
                    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), abs_one]
                _ ≤ (∑ _i : Fin n, a ^ 2) + 1 := by
                    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
                _ = (n : ℝ) * a ^ 2 + 1 := by simp
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hmeas_sq : Measurable (fun y : Fin n → ℝ ↦ (∑ i, y i ^ 2 - 1) ^ 2) :=
          ((Finset.measurable_sum _ fun i _ ↦
            (measurable_pi_apply i).pow_const 2).sub_const 1).pow_const 2
        exact Integrable.of_bound hmeas_sq.aestronglyMeasurable
          (((n : ℝ) * a ^ 2 + 1) ^ 2) (hbd.mono fun y hy ↦ by rwa [Real.norm_eq_abs])
      have hmarkov : (1 / 4 : ℝ) * Pμ.real Bbad ≤ ∫ y, (∑ i, y i ^ 2 - 1) ^ 2 ∂Pμ := by
        calc (1 / 4 : ℝ) * Pμ.real Bbad
            = ∫ _y in Bbad, (1 / 4 : ℝ) ∂Pμ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in Bbad, (∑ i, y i ^ 2 - 1) ^ 2 ∂Pμ :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Pμ Bbad))
                hint_sq.integrableOn hBbad_meas fun y hy ↦ by
                  simp only [Bbad, Set.mem_ofPred_eq] at hy
                  rw [← sq_abs]; nlinarith only [hy, abs_nonneg (∑ i : Fin n, y i ^ 2 - 1)]
          _ ≤ ∫ y, (∑ i, y i ^ 2 - 1) ^ 2 ∂Pμ :=
              setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hL2 := bounded_sqSum_L2_le hn le_rfl hx0.le hR0 hR_le hsupp hm2 hm3
      rw [div_self hn_pos.ne'] at hL2
      linarith only [hmarkov, hL2]
    let m1_n : ℕ := n / 2
    let m2_n : ℕ := n - m1_n
    have hmn_eq : m1_n + m2_n = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
    have hm1_ge : 1 ≤ m1_n := by omega
    have hm2_ge : 1 ≤ m2_n := by omega
    have hm1_third : (n : ℝ) / 3 ≤ (m1_n : ℝ) := by
      have : (n : ℝ) ≤ 3 * (m1_n : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m1_n)
      linarith only [this]
    have hm2_third : (n : ℝ) / 3 ≤ (m2_n : ℝ) := by
      have : (n : ℝ) ≤ 3 * (m2_n : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m2_n)
      linarith only [this]
    have hm1_le_n : m1_n ≤ n := by omega
    have hm2_le_n : m2_n ≤ n := by omega
    let P1 := Measure.pi (fun _ : Fin m1_n ↦ μ)
    let P2 := Measure.pi (fun _ : Fin m2_n ↦ μ)
    let H1 : (Fin m1_n → ℝ) → ℝ := fun y1 ↦ (x / 2) * (∑ i, y1 i ^ 2 - (m1_n : ℝ) / (n : ℝ)) ^ 2
    let H2 : (Fin m2_n → ℝ) → ℝ := fun y2 ↦ (x / 2) * (∑ j, y2 j ^ 2 - (m2_n : ℝ) / (n : ℝ)) ^ 2
    let T1 : (Fin m1_n → ℝ) → ℝ := fun y1 ↦ ∑ i, f (y1 i)
    let T2 : (Fin m2_n → ℝ) → ℝ := fun y2 ↦ ∑ j, f (y2 j)
    let E1 : Set ((Fin m1_n → ℝ) × (Fin m2_n → ℝ)) :=
      {p | 0 < H1 p.1 ∧ x - 2 * H1 p.1 ≤ T1 p.1 + T2 p.2 ∧ T1 p.1 + T2 p.2 < x}
    let E2 : Set ((Fin m1_n → ℝ) × (Fin m2_n → ℝ)) :=
      {p | 0 < H2 p.2 ∧ x - 2 * H2 p.2 ≤ T1 p.1 + T2 p.2 ∧ T1 p.1 + T2 p.2 < x}
    have hH1_meas : Measurable H1 :=
      measurable_const.mul (((Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).pow_const 2).sub_const _).pow_const 2)
    have hH2_meas : Measurable H2 :=
      measurable_const.mul (((Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).pow_const 2).sub_const _).pow_const 2)
    have hT1_meas : Measurable T1 :=
      Finset.measurable_sum _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
    have hT2_meas : Measurable T2 :=
      Finset.measurable_sum _ fun j _ ↦ hf_meas.comp (measurable_pi_apply j)
    have hE1_meas : MeasurableSet E1 := by
      have h1 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | 0 < H1 p.1} :=
        measurableSet_lt measurable_const (hH1_meas.comp measurable_fst)
      have h2 : MeasurableSet
          {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | x - 2 * H1 p.1 ≤ T1 p.1 + T2 p.2} :=
        measurableSet_le
          (measurable_const.sub (measurable_const.mul (hH1_meas.comp measurable_fst)))
          ((hT1_meas.comp measurable_fst).add (hT2_meas.comp measurable_snd))
      have h3 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | T1 p.1 + T2 p.2 < x} :=
        measurableSet_lt
          ((hT1_meas.comp measurable_fst).add (hT2_meas.comp measurable_snd)) measurable_const
      exact h1.inter (h2.inter h3)
    have hE2_meas : MeasurableSet E2 := by
      have h1 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | 0 < H2 p.2} :=
        measurableSet_lt measurable_const (hH2_meas.comp measurable_snd)
      have h2 : MeasurableSet
          {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | x - 2 * H2 p.2 ≤ T1 p.1 + T2 p.2} :=
        measurableSet_le
          (measurable_const.sub (measurable_const.mul (hH2_meas.comp measurable_snd)))
          ((hT1_meas.comp measurable_fst).add (hT2_meas.comp measurable_snd))
      have h3 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | T1 p.1 + T2 p.2 < x} :=
        measurableSet_lt
          ((hT1_meas.comp measurable_fst).add (hT2_meas.comp measurable_snd)) measurable_const
      exact h1.inter (h2.inter h3)
    let split : (Fin n → ℝ) → (Fin m1_n → ℝ) × (Fin m2_n → ℝ) :=
      fun y ↦ (fun i ↦ y ⟨i.1, by omega⟩, fun j ↦ y ⟨m1_n + j.1, by omega⟩)
    have hmp_split : MeasurePreserving split Pμ (P1.prod P2) :=
      measurePreserving_finSplit (μ := μ) hmn_eq
    have hsplit_meas : Measurable split :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hsum_split : ∀ (g : ℝ → ℝ) (y : Fin n → ℝ),
        ∑ i : Fin n, g (y i) =
          (∑ i : Fin m1_n, g ((split y).1 i)) + (∑ j : Fin m2_n, g ((split y).2 j)) := fun g y ↦ by
      let e : Fin (m1_n + m2_n) ≃ Fin n := finCongr hmn_eq
      rw [← Equiv.sum_comp e (fun i ↦ g (y i)), Fin.sum_univ_add]
      rfl
    have hG_sub : G ⊆ Bbad ∪ split ⁻¹' (E1 ∪ E2) := by
      intro y hy
      by_cases hbad : y ∈ Bbad
      · exact Or.inl hbad
      · right
        simp only [Bbad, Set.mem_ofPred_eq, not_lt] at hbad
        obtain ⟨hS, hT⟩ := hy
        set V2 := ∑ i : Fin n, y i ^ 2
        have hV2_ge : (1 : ℝ) / 2 ≤ V2 := by linarith only [(abs_le.mp hbad).1]
        have hV_ge : (1 : ℝ) / 2 ≤ Real.sqrt V2 := by
          have : ((1 : ℝ) / 2) ^ 2 ≤ V2 := by linarith only [hV2_ge]
          exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
            (Real.sqrt_le_sqrt this)
        have hTf : ∑ i, f (y i) = (∑ i, y i) - (x / 2) * (V2 - 1) := by
          simp only [f, V2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        have hdiff_le : x - ∑ i, f (y i) ≤ (x / 4) * (V2 - 1) ^ 2 := by
          have h1 : x - ∑ i, f (y i) ≤ (x / 2) * (Real.sqrt V2 - 1) ^ 2 := by
            have hsq : (Real.sqrt V2) ^ 2 = V2 := Real.sq_sqrt (by linarith only [hV2_ge])
            have hident : (x / 2) * (Real.sqrt V2 - 1) ^ 2 =
                x * (1 + V2) / 2 - x * Real.sqrt V2 := by
              rw [sub_sq, hsq]; ring
            linarith only [hTf, hS, hident]
          have h2' : (Real.sqrt V2 - 1) ^ 2 * (Real.sqrt V2 + 1) ^ 2 = (V2 - 1) ^ 2 := by
            have hsq : (Real.sqrt V2) ^ 2 = V2 := Real.sq_sqrt (by linarith only [hV2_ge])
            calc (Real.sqrt V2 - 1) ^ 2 * (Real.sqrt V2 + 1) ^ 2
                = ((Real.sqrt V2) ^ 2 - 1) ^ 2 := by ring
              _ = (V2 - 1) ^ 2 := by rw [hsq]
          have h3' : (Real.sqrt V2 - 1) ^ 2 ≤ (V2 - 1) ^ 2 / 2 := by
            have : (2 : ℝ) ≤ (Real.sqrt V2 + 1) ^ 2 := by nlinarith only [hV_ge]
            nlinarith only [sq_nonneg (Real.sqrt V2 - 1), h2', this]
          nlinarith only [hx0, h1, h3']
        have hV2_split : V2 - 1 =
            (∑ i : Fin m1_n, (split y).1 i ^ 2 - (m1_n : ℝ) / (n : ℝ)) +
            (∑ j : Fin m2_n, (split y).2 j ^ 2 - (m2_n : ℝ) / (n : ℝ)) := by
          have hsum := hsum_split (fun u ↦ u ^ 2) y
          have hmn_r : ((m1_n : ℝ) + (m2_n : ℝ)) / (n : ℝ) = 1 := by
            rw [← Nat.cast_add, hmn_eq, div_self hn_pos.ne']
          have : (m1_n : ℝ) / (n : ℝ) + (m2_n : ℝ) / (n : ℝ) = 1 := by rw [← add_div, hmn_r]
          linarith only [hsum, this]
        have hsum_H : (x / 4) * (V2 - 1) ^ 2 ≤ H1 (split y).1 + H2 (split y).2 := by
          simp only [H1, H2]
          rw [hV2_split]
          nlinarith only [hx0, sq_nonneg
            ((∑ i : Fin m1_n, (split y).1 i ^ 2 - (m1_n : ℝ) / (n : ℝ)) -
              (∑ j : Fin m2_n, (split y).2 j ^ 2 - (m2_n : ℝ) / (n : ℝ)))]
        have hT_split : ∑ i, f (y i) = T1 (split y).1 + T2 (split y).2 := hsum_split f y
        rcases le_total (H2 (split y).2) (H1 (split y).1) with h12 | h21
        · left; refine ⟨?_, ?_, ?_⟩ <;> linarith only [hT, hdiff_le, hsum_H, hT_split, h12]
        · right; refine ⟨?_, ?_, ?_⟩ <;> linarith only [hT, hdiff_le, hsum_H, hT_split, h21]
    have hE1_le : (P1.prod P2).real E1 ≤ 67000 * R :=
      small_x_half_gap_le hn hm2_ge hm1_le_n hm2_le_n hm2_third hx0 hx6 hR0 hR_le
        hsupp hm2 hm3 hf_meas hf_supp hvar_pos hnvar_ge hf_mom3 x
    have hE2_le : (P1.prod P2).real E2 ≤ 67000 * R := by
      have hswap : (Measure.prod P1 P2).map Prod.swap = Measure.prod P2 P1 := Measure.prod_swap
      have hE2_swap_meas : MeasurableSet
          {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) |
            0 < H2 p.1 ∧ x - 2 * H2 p.1 ≤ T2 p.1 + T1 p.2 ∧ T2 p.1 + T1 p.2 < x} := by
        have h1 : MeasurableSet {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) | 0 < H2 p.1} :=
          measurableSet_lt measurable_const (hH2_meas.comp measurable_fst)
        have h2 : MeasurableSet
            {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) | x - 2 * H2 p.1 ≤ T2 p.1 + T1 p.2} :=
          measurableSet_le
            (measurable_const.sub (measurable_const.mul (hH2_meas.comp measurable_fst)))
            ((hT2_meas.comp measurable_fst).add (hT1_meas.comp measurable_snd))
        have h3 : MeasurableSet {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) | T2 p.1 + T1 p.2 < x} :=
          measurableSet_lt
            ((hT2_meas.comp measurable_fst).add (hT1_meas.comp measurable_snd)) measurable_const
        exact h1.inter (h2.inter h3)
      have hE2_eq : (P1.prod P2).real E2 =
          (P2.prod P1).real
            {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) |
              0 < H2 p.1 ∧ x - 2 * H2 p.1 ≤ T2 p.1 + T1 p.2 ∧ T2 p.1 + T1 p.2 < x} := by
        rw [Measure.real_def, Measure.real_def, ← hswap,
          Measure.map_apply measurable_swap hE2_swap_meas]
        congr 2; ext ⟨y1, y2⟩
        simp only [Set.mem_preimage, Prod.swap_prod_mk, E2, Set.mem_ofPred_eq, add_comm]
      rw [hE2_eq]
      exact small_x_half_gap_le hn hm1_ge hm2_le_n hm1_le_n hm1_third hx0 hx6 hR0 hR_le
        hsupp hm2 hm3 hf_meas hf_supp hvar_pos hnvar_ge hf_mom3 x
    have hsplit_prob : Pμ.real (split ⁻¹' (E1 ∪ E2)) = (P1.prod P2).real (E1 ∪ E2) := by
      rw [Measure.real_def, Measure.real_def, ← hmp_split.map_eq,
        Measure.map_apply hsplit_meas (hE1_meas.union hE2_meas)]
    calc Pμ.real G ≤ Pμ.real (Bbad ∪ split ⁻¹' (E1 ∪ E2)) := measureReal_mono hG_sub
      _ ≤ Pμ.real Bbad + Pμ.real (split ⁻¹' (E1 ∪ E2)) := measureReal_union_le _ _
      _ = Pμ.real Bbad + (P1.prod P2).real (E1 ∪ E2) := by rw [hsplit_prob]
      _ ≤ Pμ.real Bbad + ((P1.prod P2).real E1 + (P1.prod P2).real E2) :=
          add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ 12 * R + (67000 * R + 67000 * R) := by linarith only [hBbad_le, hE1_le, hE2_le]
      _ ≤ 136000 * R := by linarith only [hR0]
  have hG_nn : 0 ≤ Pμ.real G := measureReal_nonneg
  have hdiff : Pμ.real {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} - gaussianQ x =
      (Pμ.real {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} - gaussianQ x) + Pμ.real G := by
    linarith only [hprob_gap]
  rw [hdiff]
  calc |(Pμ.real {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} - gaussianQ x) + Pμ.real G|
      ≤ |Pμ.real {y : Fin n → ℝ | x ≤ ∑ i, f (y i)} - gaussianQ x| + |Pμ.real G| :=
        abs_add_le _ _
    _ ≤ 4000 * R + 136000 * R := by
        rw [abs_of_nonneg hG_nn]; linarith only [hmain, hG_bound]
    _ = 140000 * R := by ring

end

end ProbabilityTheory
