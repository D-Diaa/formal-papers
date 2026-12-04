/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.TwoResolventBounded

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost-Sure Two-Resolvent Trace Limit for Anisotropic Sample Covariance Matrices

This module proves the standard Lean axioms almost-sure Chen–Hachem / Rubio–Mestre two-resolvent
trace limit
for general standardized fourth-moment anisotropic sample covariance matrices
`S_k(ω) = A_k^{1/2} S(Z_k(ω)) A_k^{1/2}`:

1. **Polynomial truncation bridge at `B_k = (n k) ^ 3`**:
   truncating at `B_k = (n k) ^ 3`, recentering, and variance-rescaling yields bounded standardized
   arrays `W_k` with `‖S(Z_k(ω)) - S(W_k(ω))‖ → 0` almost surely under `∑_k (n k)⁻² < ∞`.
2. **Almost-sure two-resolvent trace limit on `ℂ⁺`**:
   `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_twoResolventTrace_uhp`, transferring
   bounded-array convergence from `TwoResolventBounded` via the first resolvent identity.
3. **Vitali continuation to the negative real axis**:
   `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_twoResolventTrace_real`, giving
   simultaneous a.s. convergence of `p_k⁻¹ tr((A_k (S_k(ω) + λ I)⁻¹)²)` to
   `(v'(λ) - v(λ)²) / (c λ² v(λ)⁴)` for all `λ > 0`.

## Main declarations

- `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_twoResolventTrace_uhp`,
  `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_twoResolventTrace_real`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal Real Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Polynomial truncation bridge at `B_k = (n k) ^ 3` -/

section PolynomialTruncation

private lemma exists_polyTrunc_approximation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ C_A : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hA_psd : ∀ k, (A k).PosSemidef) (hA_norm : ∀ k, ‖A k‖ ≤ C_A)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∃ W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ,
      (∀ᶠ k in atTop, IsBoundedStandardizedArray (W k) P (4 * (n k : ℝ) ^ 3) (32 * (M₄ + 1))) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun k ↦ ‖Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
          Matrix.anisotropicSampleCovariance (A k) (W k ω)‖)
        atTop (𝓝 0)) := by
  let B (k : ℕ) : ℝ := (n k : ℝ) ^ 3
  have hB_pos (k : ℕ) : 0 < B k := pow_pos (Nat.cast_pos.mpr (hS.sampleSize_pos k)) 3
  let T (k : ℕ) (ω : Ω) (i : Fin (p k)) (j : Fin (n k)) : ℝ :=
    if |Z k ω i j| ≤ B k then Z k ω i j else 0
  let μ (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) : ℝ := ∫ ω, T k ω i j ∂P
  let v (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) : ℝ := ∫ ω, (T k ω i j - μ k i j) ^ 2 ∂P
  let σ (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) : ℝ :=
    if 0 < v k i j then Real.sqrt (v k i j) else 1
  let f (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) (x : ℝ) : ℝ :=
    ((if |x| ≤ B k then x else 0) - μ k i j) / σ k i j
  have hf_meas (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) : Measurable (f k i j) :=
    ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).sub measurable_const).div_const _
  let W (k : ℕ) (ω : Ω) : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
    fun i j ↦ f k i j (Z k ω i j)
  have hW_apply (k : ℕ) (ω : Ω) (i : Fin (p k)) (j : Fin (n k)) :
      W k ω i j = (T k ω i j - μ k i j) / σ k i j := rfl
  have hT_int (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) : Integrable (fun ω ↦ T k ω i j) P := by
    have hm : AEMeasurable (fun ω ↦ T k ω i j) P :=
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).comp_aemeasurable ((hZ k).aemeasurable_entry i j)
    refine Integrable.of_bound hm.aestronglyMeasurable (B k) (.of_forall fun ω ↦ ?_)
    dsimp only [T]; rw [Real.norm_eq_abs]; split_ifs with h
    · exact h
    · rw [abs_zero]; exact (hB_pos k).le
  have hT_sq_int (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) :
      Integrable (fun ω ↦ (T k ω i j) ^ 2) P :=
    Integrable.of_bound ((hT_int k i j).aestronglyMeasurable.pow 2) ((B k) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [T]; split_ifs with h
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        · rw [zero_pow two_ne_zero]; positivity)
  have hμ_bd (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) : |μ k i j| ≤ M₄ / (B k) ^ 3 :=
    abs_integral_trunc_le ((hZ k).integrable_entry i j) ((hZ k).integral_entry i j)
      ((hZ k).integrable_pow_four_entry i j) (hB_pos k) ((hZ k).integral_pow_four_entry_le i j)
  have hv_eq (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) :
      v k i j = (∫ ω, (T k ω i j) ^ 2 ∂P) - (μ k i j) ^ 2 := by
    have hrew : (fun ω ↦ (T k ω i j - μ k i j) ^ 2) =
        fun ω ↦ ((T k ω i j) ^ 2 - (2 * μ k i j) * T k ω i j) + (μ k i j) ^ 2 :=
      funext fun ω ↦ by ring
    dsimp only [v]
    rw [hrew]
    have hsub_int : Integrable (fun ω ↦ (T k ω i j) ^ 2 - (2 * μ k i j) * T k ω i j) P :=
      (hT_sq_int k i j).sub ((hT_int k i j).const_mul (2 * μ k i j))
    rw [integral_add hsub_int (integrable_const _),
      integral_sub (hT_sq_int k i j) ((hT_int k i j).const_mul (2 * μ k i j)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω, (T k ω i j) ^ 2 ∂P) - 2 * μ k i j * μ k i j + (μ k i j) ^ 2 = _
    ring
  have hv_def (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) :
      0 ≤ 1 - v k i j ∧ 1 - v k i j ≤ M₄ / (B k) ^ 2 + (M₄ / (B k) ^ 3) ^ 2 := by
    have hsq := one_sub_integral_trunc_sq_le ((hZ k).integrable_entry i j)
      ((hZ k).integral_sq_entry i j) ((hZ k).integrable_pow_four_entry i j) (hB_pos k)
      ((hZ k).integral_pow_four_entry_le i j)
    have hμsq : (μ k i j) ^ 2 ≤ (M₄ / (B k) ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ_bd k i j) 2
    rw [hv_eq]
    exact ⟨by linarith [hsq.1, sq_nonneg (μ k i j)], by linarith [hsq.2, hμsq]⟩
  have hB_atTop : Tendsto B atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hev_good : ∀ᶠ k in atTop,
      1 ≤ B k ∧ M₄ / (B k) ^ 3 ≤ 1 ∧ M₄ / (B k) ^ 2 + (M₄ / (B k) ^ 3) ^ 2 ≤ 1 / 2 := by
    have h1 := hB_atTop.eventually_ge_atTop (1 : ℝ)
    have h2 : Tendsto (fun k ↦ M₄ / (B k) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hB_atTop)
    have h3 : Tendsto (fun k ↦ M₄ / (B k) ^ 2 + (M₄ / (B k) ^ 3) ^ 2) atTop (𝓝 0) := by
      have ha : Tendsto (fun k ↦ M₄ / (B k) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hB_atTop)
      simpa using ha.add (h2.pow 2)
    exact (h1.and (h2.eventually (Iic_mem_nhds (by norm_num)))).and
      (h3.eventually (Iic_mem_nhds (by norm_num))) |>.mono fun _ ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩
  refine ⟨W, ?_, ?_⟩
  · -- Part 1: eventually `IsBoundedStandardizedArray (W k) P (4 * (n k)^3) (32 * (M₄ + 1))`
    filter_upwards [hev_good] with k ⟨hB1, hμ1, hv_half⟩
    have hv_ge (i : Fin (p k)) (j : Fin (n k)) : 1 / 2 ≤ v k i j := by
      linarith [(hv_def k i j).2]
    have hσ_eq (i : Fin (p k)) (j : Fin (n k)) : σ k i j = Real.sqrt (v k i j) := by
      dsimp only [σ]; exact ite_eq_left (by linarith [hv_ge i j])
    have hσ_ge (i : Fin (p k)) (j : Fin (n k)) : 1 / 2 ≤ σ k i j := by
      rw [hσ_eq]
      exact (show (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num).trans
          (Real.sqrt_le_sqrt (hv_ge i j))
    have hW_bdd (ω : Ω) (i : Fin (p k)) (j : Fin (n k)) : |W k ω i j| ≤ 4 * B k := by
      have hσ_pos : 0 < σ k i j := by linarith [hσ_ge i j]
      rw [hW_apply, abs_div, abs_of_pos hσ_pos]
      have hT_le : |T k ω i j| ≤ B k := by
        dsimp only [T]; split_ifs with h
        · exact h
        · rw [abs_zero]; exact (hB_pos k).le
      have hnum : |T k ω i j - μ k i j| ≤ B k + 1 :=
        (abs_sub _ _).trans (add_le_add hT_le ((hμ_bd k i j).trans hμ1))
      rw [div_le_iff₀ hσ_pos]
      nlinarith [hσ_ge i j]
    have hW_indep : iIndepFun (fun (ij : Fin (p k) × Fin (n k)) ω ↦ W k ω ij.1 ij.2) P :=
      (hZ k).iIndepFun.comp
        (fun ij ↦ f k ij.1 ij.2)
        (fun ij ↦ hf_meas k ij.1 ij.2)
    have hW_aem (i : Fin (p k)) (j : Fin (n k)) : AEMeasurable (fun ω ↦ W k ω i j) P :=
      (hf_meas k i j).comp_aemeasurable ((hZ k).aemeasurable_entry i j)
    have hW_int (i : Fin (p k)) (j : Fin (n k)) : Integrable (fun ω ↦ W k ω i j) P :=
      Integrable.of_bound (hW_aem i j).aestronglyMeasurable (4 * B k)
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hW_bdd ω i j)
    have hW_mean (i : Fin (p k)) (j : Fin (n k)) : ∫ ω, W k ω i j ∂P = 0 := by
      simp_rw [hW_apply]
      rw [integral_div, integral_sub (hT_int k i j) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      change (μ k i j - μ k i j) / σ k i j = 0; simp
    have hW_var (i : Fin (p k)) (j : Fin (n k)) : ∫ ω, (W k ω i j) ^ 2 ∂P = 1 := by
      simp_rw [hW_apply, div_pow]
      rw [integral_div, hσ_eq, Real.sq_sqrt (by linarith [hv_ge i j])]
      exact div_self (by linarith [hv_ge i j])
    have hW_int4 (i : Fin (p k)) (j : Fin (n k)) : Integrable (fun ω ↦ (W k ω i j) ^ 4) P :=
      Integrable.of_bound ((hW_aem i j).pow_const 4).aestronglyMeasurable ((4 * B k) ^ 4)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          have h4 : (W k ω i j) ^ 4 = |W k ω i j| ^ 4 := by
            calc _ = ((W k ω i j) ^ 2) ^ 2 := by ring
              _ = (|W k ω i j| ^ 2) ^ 2 := by rw [sq_abs]
              _ = _ := by ring
          rw [h4]; exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd ω i j) 4)
    have hW_m4 (i : Fin (p k)) (j : Fin (n k)) :
        ∫ ω, (W k ω i j) ^ 4 ∂P ≤ 32 * (M₄ + 1) := by
      have hpw (ω : Ω) : (W k ω i j) ^ 4 ≤ 32 * ((Z k ω i j) ^ 4 + 1) := by
        rw [hW_apply, div_pow]
        have hσ4 : (1 / 4 : ℝ) ≤ (σ k i j) ^ 4 := by
          rw [hσ_eq, show (Real.sqrt (v k i j)) ^ 4 = ((Real.sqrt (v k i j)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (by linarith [hv_ge i j])]
          nlinarith [hv_ge i j]
        have hTle : |T k ω i j| ≤ |Z k ω i j| := by dsimp only [T]; split_ifs <;> simp
        have hμle : |μ k i j| ≤ 1 := (hμ_bd k i j).trans hμ1
        have habs4 : (T k ω i j - μ k i j) ^ 4 ≤ 8 * ((Z k ω i j) ^ 4 + 1) := by
          set a := |Z k ω i j|
          have ha4 : a ^ 4 = (Z k ω i j) ^ 4 := by
            calc a ^ 4 = (a ^ 2) ^ 2 := by ring
              _ = ((Z k ω i j) ^ 2) ^ 2 := by rw [sq_abs]
              _ = _ := by ring
          have htri : |T k ω i j - μ k i j| ≤ a + 1 :=
            (abs_sub _ _).trans (add_le_add hTle hμle)
          have h1 : (T k ω i j - μ k i j) ^ 4 ≤ (a + 1) ^ 4 := by
            have h2 := pow_le_pow_left₀ (abs_nonneg _) htri 4
            rwa [show |T k ω i j - μ k i j| ^ 4 = (T k ω i j - μ k i j) ^ 4 by
              calc _ = (|T k ω i j - μ k i j| ^ 2) ^ 2 := by ring
                _ = ((T k ω i j - μ k i j) ^ 2) ^ 2 := by rw [sq_abs]
                _ = _ := by ring] at h2
          have h3 : (a + 1) ^ 2 ≤ 2 * (a ^ 2 + 1) := by nlinarith [sq_nonneg (a - 1)]
          have h4 : (a + 1) ^ 4 ≤ 4 * (a ^ 2 + 1) ^ 2 := by
            calc (a + 1) ^ 4 = ((a + 1) ^ 2) ^ 2 := by ring
              _ ≤ (2 * (a ^ 2 + 1)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h3 2
              _ = 4 * (a ^ 2 + 1) ^ 2 := by ring
          have h5 : (a ^ 2 + 1) ^ 2 ≤ 2 * (a ^ 4 + 1) := by nlinarith [sq_nonneg (a ^ 2 - 1)]
          rw [← ha4]; linarith
        have hZ4 : 0 ≤ (Z k ω i j) ^ 4 := by positivity
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc ∫ ω, (W k ω i j) ^ 4 ∂P
          ≤ ∫ ω, 32 * ((Z k ω i j) ^ 4 + 1) ∂P :=
            integral_mono (hW_int4 i j)
              (((hZ k).integrable_pow_four_entry i j).add (integrable_const 1) |>.const_mul 32) hpw
        _ = 32 * ((∫ ω, (Z k ω i j) ^ 4 ∂P) + 1) := by
            rw [integral_const_mul,
              integral_add ((hZ k).integrable_pow_four_entry i j) (integrable_const 1),
              integral_const, probReal_univ, one_smul]
        _ ≤ 32 * (M₄ + 1) := by gcongr; exact (hZ k).integral_pow_four_entry_le i j
    exact ⟨(isStandardizedFourthMomentMatrix_iff _ _ _).mpr
      ⟨hW_indep, hW_int, hW_mean, hW_var, hW_int4, hW_m4⟩, hW_bdd⟩
  · -- Part 2: a.s. `‖S(Z_k ω) - S(W_k ω)‖ → 0`
    have hev_rat : ∀ᶠ k in atTop, (p k : ℝ) / (n k : ℝ) ≤ c + 1 :=
      hS.tendsto_aspectRatio.eventually (Iic_mem_nhds (lt_add_one c))
    have hbc1 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        ∀ (i : Fin (p k)) (j : Fin (n k)), |Z k ω i j| ≤ B k := by
      let E₁ (k : ℕ) : Set Ω := {ω | ∃ (i : Fin (p k)) (j : Fin (n k)), B k < |Z k ω i j|}
      have hsum1 : Summable (fun k ↦ P.real (E₁ k)) := by
        refine Summable.of_norm_bounded_eventually
          (g := fun k ↦ ((c + 1) * M₄) * ((n k : ℝ) ^ 2)⁻¹) (hsum.mul_left _) ?_
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [hev_rat] with k hk
        rw [Real.norm_of_nonneg measureReal_nonneg]
        have hnk1 : (1 : ℝ) ≤ (n k : ℝ) := Nat.one_le_cast.mpr (hS.sampleSize_pos k)
        have hnk_pos : (0 : ℝ) < (n k : ℝ) := by linarith
        have hsub : E₁ k ⊆ ⋃ i : Fin (p k), ⋃ j : Fin (n k), {ω | B k < |Z k ω i j|} := by
          intro ω ⟨i, j, hij⟩; exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij⟩⟩
        have hle : P (E₁ k) ≤ ENNReal.ofReal ((p k : ℝ) * (n k : ℝ) * (M₄ / (B k) ^ 4)) := by
          calc P (E₁ k)
              ≤ P (⋃ i : Fin (p k), ⋃ j : Fin (n k), {ω | B k < |Z k ω i j|}) := measure_mono hsub
            _ ≤ ∑ i : Fin (p k), P (⋃ j : Fin (n k), {ω | B k < |Z k ω i j|}) :=
                measure_iUnion_fintype_le _ _
            _ ≤ ∑ i : Fin (p k), ∑ j : Fin (n k), P {ω | B k < |Z k ω i j|} :=
                Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le _ _
            _ ≤ ∑ _i : Fin (p k), ∑ _j : Fin (n k), ENNReal.ofReal (M₄ / (B k) ^ 4) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                  measure_abs_gt_le_of_pow_four ((hZ k).integrable_pow_four_entry i j) (hB_pos k)
                    ((hZ k).integral_pow_four_entry_le i j)
            _ = ENNReal.ofReal ((p k : ℝ) * (n k : ℝ) * (M₄ / (B k) ^ 4)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rw [← mul_assoc, ← ENNReal.ofReal_natCast (p k), ← ENNReal.ofReal_natCast (n k),
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        have hreal : P.real (E₁ k) ≤ (p k : ℝ) * (n k : ℝ) * (M₄ / (B k) ^ 4) := by
          rw [measureReal_def]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        have hpk_le : (p k : ℝ) ≤ (c + 1) * (n k : ℝ) := (div_le_iff₀ hnk_pos).mp hk
        have hB4 : (B k) ^ 4 = (n k : ℝ) ^ 12 := by dsimp only [B]; ring
        have hpow_ge : (n k : ℝ) ^ 4 ≤ (n k : ℝ) ^ 12 := pow_le_pow_right₀ hnk1 (by norm_num)
        calc P.real (E₁ k)
            ≤ ((c + 1) * (n k : ℝ)) * (n k : ℝ) * (M₄ / (n k : ℝ) ^ 12) := by
              rw [← hB4]; exact hreal.trans (by gcongr)
          _ = ((c + 1) * M₄) * ((n k : ℝ) ^ 2 / (n k : ℝ) ^ 12) := by ring
          _ ≤ ((c + 1) * M₄) * ((n k : ℝ) ^ 2 / (n k : ℝ) ^ 4) := by
              have hc1 : 0 ≤ (c + 1) * M₄ := mul_nonneg (by linarith [hS.aspectRatio_pos]) hM₄.le
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hnk_pos 4) hpow_ge) hc1
          _ = ((c + 1) * M₄) * ((n k : ℝ) ^ 2)⁻¹ := by field_simp [hnk_pos.ne']
      have htsum : (∑' k, P (E₁ k)) ≠ ∞ := by
        have heq : (fun k ↦ P (E₁ k)) = fun k ↦ ENNReal.ofReal (P.real (E₁ k)) :=
          funext fun k ↦ (ofReal_measureReal (s := E₁ k)).symm
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum1]
        exact ENNReal.ofReal_ne_top
      filter_upwards [ae_eventually_notMem htsum] with ω hω
      refine hω.mono fun k hk i j ↦ not_lt.mp fun hlt ↦ hk ⟨i, j, hlt⟩
    have hbc2 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        ∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j) ^ 2 ≤ (n k : ℝ) ^ 4 := by
      let E₂ (k : ℕ) : Set Ω :=
        {ω | (n k : ℝ) ^ 4 ≤ ∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j) ^ 2}
      have hsum2 : Summable (fun k ↦ P.real (E₂ k)) := by
        refine Summable.of_norm_bounded_eventually
          (g := fun k ↦ (c + 1) * ((n k : ℝ) ^ 2)⁻¹) (hsum.mul_left _) ?_
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [hev_rat] with k hk
        rw [Real.norm_of_nonneg measureReal_nonneg]
        have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
        have hsq_int (i : Fin (p k)) (j : Fin (n k)) :
            Integrable (fun ω ↦ (Z k ω i j) ^ 2) P :=
          (((hZ k).integrable_pow_four_entry i j).add (integrable_const (1 : ℝ))).mono'
            (((hZ k).integrable_entry i j).aestronglyMeasurable.pow 2) (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              change (Z k ω i j) ^ 2 ≤ (Z k ω i j) ^ 4 + 1
              nlinarith [sq_nonneg ((Z k ω i j) ^ 2 - 1)])
        have hf_int : Integrable (fun ω ↦ ∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j) ^ 2) P :=
          integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsq_int i j
        have hf_mean : ∫ ω, (∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j) ^ 2) ∂P =
            (p k : ℝ) * (n k : ℝ) := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsq_int i j]
          simp_rw [integral_finsetSum _ fun j _ ↦ hsq_int _ j, (hZ k).integral_sq_entry]
          simp [Finset.sum_const, nsmul_eq_mul]
        have hmk := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all P fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          hf_int ((n k : ℝ) ^ 4)
        rw [hf_mean] at hmk
        have hreal : P.real (E₂ k) ≤ ((p k : ℝ) / (n k : ℝ)) * ((n k : ℝ) ^ 2)⁻¹ := by
          rw [show ((p k : ℝ) / (n k : ℝ)) * ((n k : ℝ) ^ 2)⁻¹ =
              (p k : ℝ) * (n k : ℝ) / (n k : ℝ) ^ 4 by field_simp [hnk_pos.ne'],
            le_div_iff₀' (pow_pos hnk_pos 4)]
          exact hmk
        exact hreal.trans (mul_le_mul_of_nonneg_right hk (by positivity))
      have htsum : (∑' k, P (E₂ k)) ≠ ∞ := by
        have heq : (fun k ↦ P (E₂ k)) = fun k ↦ ENNReal.ofReal (P.real (E₂ k)) :=
          funext fun k ↦ (ofReal_measureReal (s := E₂ k)).symm
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum2]
        exact ENNReal.ofReal_ne_top
      filter_upwards [ae_eventually_notMem htsum] with ω hω
      exact hω.mono fun k hk ↦ le_of_lt (lt_of_not_ge hk)
    let K₀ : ℝ := √(8 * ((M₄ + M₄ ^ 2) ^ 2 + (c + 1) * M₄ ^ 2))
    have hK₀_nn : 0 ≤ K₀ := Real.sqrt_nonneg _
    have hdom : Tendsto (fun k ↦ C_A * (2 * K₀ + K₀ ^ 2) * ((n k : ℝ)⁻¹) ^ 3) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
      simpa using (hinv.pow 3).const_mul (C_A * (2 * K₀ + K₀ ^ 2))
    filter_upwards [hbc1, hbc2] with ω hω1 hω2
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hω1, hω2, hev_good, hev_rat] with k hno hZf ⟨_, _, hv_half⟩ hrat
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hnk1 : (1 : ℝ) ≤ (n k : ℝ) := Nat.one_le_cast.mpr (hS.sampleSize_pos k)
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := by linarith
    have hpk_le : (p k : ℝ) ≤ (c + 1) * (n k : ℝ) := (div_le_iff₀ hnk_pos).mp hrat
    have hentry_sq (i : Fin (p k)) (j : Fin (n k)) :
        (Z k ω i j - W k ω i j) ^ 2 ≤
          8 * ((M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ 12 * (Z k ω i j) ^ 2 + M₄ ^ 2 / (n k : ℝ) ^ 18) := by
      have hv_ge : 1 / 2 ≤ v k i j := by linarith [(hv_def k i j).2]
      have hv_le1 : v k i j ≤ 1 := by linarith [(hv_def k i j).1]
      have hσ_eq : σ k i j = Real.sqrt (v k i j) := by
        dsimp only [σ]; exact ite_eq_left (by linarith)
      have hσ_ge : 1 / 2 ≤ σ k i j := by
        rw [hσ_eq]
        exact (show (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num).trans (Real.sqrt_le_sqrt hv_ge)
      have hσ_le1 : σ k i j ≤ 1 := by rw [hσ_eq]; exact Real.sqrt_le_one.mpr hv_le1
      have hσ_pos : 0 < σ k i j := by linarith
      have h1mσ : 1 - σ k i j ≤ (M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 := by
        have h1 : 1 - (σ k i j) ^ 2 ≤ (M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 := by
          rw [hσ_eq, Real.sq_sqrt (by linarith)]
          have hB2 : (B k) ^ 2 = (n k : ℝ) ^ 6 := by dsimp only [B]; ring
          have hB6 : ((B k) ^ 3) ^ 2 = (n k : ℝ) ^ 18 := by dsimp only [B]; ring
          have hle_pow : (n k : ℝ) ^ 6 ≤ (n k : ℝ) ^ 18 := pow_le_pow_right₀ hnk1 (by norm_num)
          have h2 : (M₄ / (B k) ^ 3) ^ 2 ≤ M₄ ^ 2 / (n k : ℝ) ^ 6 := by
            rw [div_pow, hB6]
            exact div_le_div_of_nonneg_left (sq_nonneg M₄) (pow_pos hnk_pos 6) hle_pow
          have hdef_k := (hv_def k i j).2
          rw [hB2] at hdef_k
          linarith [show M₄ / (n k : ℝ) ^ 6 + M₄ ^ 2 / (n k : ℝ) ^ 6 =
            (M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 by ring]
        nlinarith
      have hμ_le : |μ k i j| ≤ M₄ / (n k : ℝ) ^ 9 := by
        simpa [B, ← pow_mul] using hμ_bd k i j
      have hW_eq : W k ω i j = (Z k ω i j - μ k i j) / σ k i j := by
        rw [hW_apply]; dsimp only [T]; rw [ite_eq_left (hno i j)]
      have hdiff_eq : Z k ω i j - W k ω i j =
          ((σ k i j - 1) * Z k ω i j + μ k i j) / σ k i j := by
        rw [hW_eq]; field_simp [hσ_pos.ne']; ring
      have htri : |Z k ω i j - W k ω i j| ≤
          2 * ((M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 * |Z k ω i j| + M₄ / (n k : ℝ) ^ 9) := by
        rw [hdiff_eq, abs_div, abs_of_pos hσ_pos]
        have hnum : |(σ k i j - 1) * Z k ω i j + μ k i j| ≤
            (M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 * |Z k ω i j| + M₄ / (n k : ℝ) ^ 9 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ hμ_le)
          rw [abs_mul, show |σ k i j - 1| = 1 - σ k i j by
            rw [← neg_sub, abs_neg, abs_of_nonneg (by linarith)]]
          exact mul_le_mul_of_nonneg_right h1mσ (abs_nonneg _)
        rw [div_le_iff₀ hσ_pos]
        have hnn_rhs : 0 ≤ (M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 * |Z k ω i j| + M₄ / (n k : ℝ) ^ 9 := by
          positivity
        nlinarith
      have hsq1 : (Z k ω i j - W k ω i j) ^ 2 ≤
          4 * ((M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 * |Z k ω i j| + M₄ / (n k : ℝ) ^ 9) ^ 2 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans_eq (by ring)
      have hsq2 : ((M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 * |Z k ω i j| + M₄ / (n k : ℝ) ^ 9) ^ 2 ≤
          2 * (((M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 * |Z k ω i j|) ^ 2 + (M₄ / (n k : ℝ) ^ 9) ^ 2) := by
        nlinarith [sq_nonneg ((M₄ + M₄ ^ 2) / (n k : ℝ) ^ 6 * |Z k ω i j| - M₄ / (n k : ℝ) ^ 9)]
      refine hsq1.trans ((mul_le_mul_of_nonneg_left hsq2 (by norm_num)).trans_eq ?_)
      rw [mul_pow, div_pow, div_pow, sq_abs]
      ring
    have hFrob_diff : ∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j - W k ω i j) ^ 2 ≤
        K₀ ^ 2 / (n k : ℝ) ^ 8 := by
      have hK₀_sq : K₀ ^ 2 = 8 * ((M₄ + M₄ ^ 2) ^ 2 + (c + 1) * M₄ ^ 2) :=
        Real.sq_sqrt (by have := hS.aspectRatio_pos; positivity)
      rw [hK₀_sq]
      calc ∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j - W k ω i j) ^ 2
          ≤ ∑ i : Fin (p k), ∑ j : Fin (n k),
              8 * ((M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ 12 * (Z k ω i j) ^ 2 +
                M₄ ^ 2 / (n k : ℝ) ^ 18) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_sq i j
        _ = 8 * ((M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ 12 *
              (∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j) ^ 2) +
              (p k : ℝ) * (n k : ℝ) * (M₄ ^ 2 / (n k : ℝ) ^ 18)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ 8 * ((M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ 12 * (n k : ℝ) ^ 4 +
              ((c + 1) * (n k : ℝ)) * (n k : ℝ) * (M₄ ^ 2 / (n k : ℝ) ^ 18)) := by gcongr
        _ = 8 * ((M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ 8 + (c + 1) * M₄ ^ 2 / (n k : ℝ) ^ 16) := by
            field_simp [hnk_pos.ne']
        _ ≤ 8 * ((M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ 8 + (c + 1) * M₄ ^ 2 / (n k : ℝ) ^ 8) := by
            have hpow : (n k : ℝ) ^ 8 ≤ (n k : ℝ) ^ 16 := pow_le_pow_right₀ hnk1 (by norm_num)
            have hc1 : 0 ≤ (c + 1) * M₄ ^ 2 := by have := hS.aspectRatio_pos; positivity
            gcongr
        _ = 8 * ((M₄ + M₄ ^ 2) ^ 2 + (c + 1) * M₄ ^ 2) / (n k : ℝ) ^ 8 := by ring
    have hZW_op : ‖Z k ω - W k ω‖ ≤ K₀ / (n k : ℝ) ^ 4 := by
      refine (Matrix.l2_opNorm_le_sqrt_sum_sq (Z k ω - W k ω)).trans ?_
      refine (Real.sqrt_le_sqrt hFrob_diff).trans_eq ?_
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hK₀_nn,
        show (n k : ℝ) ^ 8 = ((n k : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hZWT_op : ‖(Z k ω - W k ω)ᵀ‖ ≤ K₀ / (n k : ℝ) ^ 4 := by
      refine (Matrix.l2_opNorm_le_sqrt_sum_sq (Z k ω - W k ω)ᵀ).trans ?_
      have hcomm : ∑ j : Fin (n k), ∑ i : Fin (p k), ((Z k ω - W k ω)ᵀ j i) ^ 2 =
          ∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j - W k ω i j) ^ 2 := by
        rw [Finset.sum_comm]; rfl
      rw [hcomm]
      refine (Real.sqrt_le_sqrt hFrob_diff).trans_eq ?_
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hK₀_nn,
        show (n k : ℝ) ^ 8 = ((n k : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hZ_op : ‖Z k ω‖ ≤ (n k : ℝ) ^ 2 := by
      refine (Matrix.l2_opNorm_le_sqrt_sum_sq (Z k ω)).trans ?_
      refine (Real.sqrt_le_sqrt hZf).trans_eq ?_
      rw [show (n k : ℝ) ^ 4 = ((n k : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hZT_op : ‖(Z k ω)ᵀ‖ ≤ (n k : ℝ) ^ 2 := by
      refine (Matrix.l2_opNorm_le_sqrt_sum_sq (Z k ω)ᵀ).trans ?_
      have hcomm : ∑ j : Fin (n k), ∑ i : Fin (p k), ((Z k ω)ᵀ j i) ^ 2 =
          ∑ i : Fin (p k), ∑ j : Fin (n k), (Z k ω i j) ^ 2 := by
        rw [Finset.sum_comm]; rfl
      rw [hcomm]
      refine (Real.sqrt_le_sqrt hZf).trans_eq ?_
      rw [show (n k : ℝ) ^ 4 = ((n k : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hW_op : ‖W k ω‖ ≤ (n k : ℝ) ^ 2 + K₀ := by
      have h1 : W k ω = Z k ω - (Z k ω - W k ω) := by abel
      rw [h1]
      have hpow4 : (1 : ℝ) ≤ (n k : ℝ) ^ 4 := one_le_pow₀ hnk1
      exact (norm_sub_le _ _).trans (add_le_add hZ_op (hZW_op.trans (div_le_self hK₀_nn hpow4)))
    have hS_diff : Matrix.anisotropicSampleCovariance (A k) (Z k ω) -
        Matrix.anisotropicSampleCovariance (A k) (W k ω) =
        ((n k : ℝ)⁻¹) • (CFC.sqrt (A k) *
          ((Z k ω - W k ω) * (Z k ω)ᵀ + W k ω * (Z k ω - W k ω)ᵀ) * CFC.sqrt (A k)) := by
      rw [Matrix.anisotropicSampleCovariance_def, Matrix.anisotropicSampleCovariance_def,
        Matrix.sampleCovariance_def, Matrix.sampleCovariance_def, Fintype.card_fin, one_div]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul,
        ← smul_sub]
      congr 1
      have hinner : Z k ω * (Z k ω)ᵀ - W k ω * (W k ω)ᵀ =
          (Z k ω - W k ω) * (Z k ω)ᵀ + W k ω * (Z k ω - W k ω)ᵀ := by
        rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hinner]
    rw [hS_diff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsqrt_sq : ‖CFC.sqrt (A k)‖ ^ 2 ≤ C_A :=
      (hA_psd k).l2_opNorm_sqrt_sq.le.trans (hA_norm k)
    have hmid : ‖(Z k ω - W k ω) * (Z k ω)ᵀ + W k ω * (Z k ω - W k ω)ᵀ‖ ≤
        (2 * K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2 := by
      have h1 : ‖(Z k ω - W k ω) * (Z k ω)ᵀ‖ ≤ K₀ / (n k : ℝ) ^ 2 :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul hZW_op hZT_op (norm_nonneg _) (by positivity)).trans_eq <| by
            field_simp [hnk_pos.ne']
      have h2 : ‖W k ω * (Z k ω - W k ω)ᵀ‖ ≤ (K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2 := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine (mul_le_mul hW_op hZWT_op (norm_nonneg _) (by positivity)).trans ?_
        have hle2 : ((n k : ℝ) ^ 2 + K₀) * (K₀ / (n k : ℝ) ^ 4) =
            K₀ / (n k : ℝ) ^ 2 + K₀ ^ 2 / (n k : ℝ) ^ 4 := by field_simp [hnk_pos.ne']
        rw [hle2, add_div]
        have hpow : (n k : ℝ) ^ 2 ≤ (n k : ℝ) ^ 4 := pow_le_pow_right₀ hnk1 (by norm_num)
        gcongr
      exact (norm_add_le _ _).trans (by linarith [show (2 * K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2 =
        K₀ / (n k : ℝ) ^ 2 + (K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2 by ring])
    have hprod_le : ‖CFC.sqrt (A k) *
        ((Z k ω - W k ω) * (Z k ω)ᵀ + W k ω * (Z k ω - W k ω)ᵀ) * CFC.sqrt (A k)‖ ≤
        C_A * ((2 * K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2) := by
      have h1 : ‖CFC.sqrt (A k) *
          ((Z k ω - W k ω) * (Z k ω)ᵀ + W k ω * (Z k ω - W k ω)ᵀ) * CFC.sqrt (A k)‖ ≤
          ‖CFC.sqrt (A k)‖ * ‖(Z k ω - W k ω) * (Z k ω)ᵀ + W k ω * (Z k ω - W k ω)ᵀ‖ *
            ‖CFC.sqrt (A k)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      calc _ ≤ ‖CFC.sqrt (A k)‖ * ((2 * K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2) * ‖CFC.sqrt (A k)‖ :=
            h1.trans (by gcongr)
        _ = ‖CFC.sqrt (A k)‖ ^ 2 * ((2 * K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2) := by ring
        _ ≤ C_A * ((2 * K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hsqrt_sq (by positivity)
    calc (n k : ℝ)⁻¹ * ‖_‖
        ≤ (n k : ℝ)⁻¹ * (C_A * ((2 * K₀ + K₀ ^ 2) / (n k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = C_A * (2 * K₀ + K₀ ^ 2) * ((n k : ℝ)⁻¹) ^ 3 := by field_simp [hnk_pos.ne']

/-- **Almost-sure Chen–Hachem / Rubio–Mestre two-resolvent trace limit on `ℂ⁺`**:
for every `z` with `0 < z.im`,
`p_k⁻¹ tr((A_k (S_k(ω) - z I)⁻¹)²) → twoResolventLimit c H z` almost surely. -/
theorem anisotropic_sampleCovariance_tendsto_ae_twoResolventTrace_uhp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hA : IsAnisotropicPopulation A H)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (p k : ℂ)⁻¹ *
        ((ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹) ^ 2).trace)
      atTop (𝓝 (twoResolventLimit c H z)) := by
  obtain ⟨hH, ⟨C, hC, hAnorm⟩, hpsd, hspec⟩ := (isAnisotropicPopulation_iff A H).mp hA
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hAnorm
  let C_A : ℝ := C + ∑ k ∈ Finset.range N, ‖A k‖
  have hCA : 0 ≤ C_A := add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hA_norm : ∀ k, ‖A k‖ ≤ C_A := fun k ↦ by
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
      exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem).trans (le_add_of_nonneg_left hC)
  obtain ⟨W, hW_bdd, hS_diff_ae⟩ := exists_polyTrunc_approximation hS hsum hM₄ hpsd hA_norm hZ
  have hM4'_nn : 0 ≤ 32 * (M₄ + 1) := by positivity
  have hW_mean := tendsto_integral_twoResolventTrace_of_bounded hS hM4'_nn hCA hpsd hA_norm hH
    hspec hW_bdd hz
  have hW_conc := ae_tendsto_twoResOfCols_sub_mean hS hsum A hCA hA_norm
    (hW_bdd.mono fun _ h ↦ h.1) hz
  have hrat_C : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ))) atTop (𝓝 (c : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp hS.tendsto_aspectRatio
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using h1
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.aspectRatio_pos.ne'
  filter_upwards [hW_conc, hS_diff_ae] with ω hω_conc hω_diff
  have hW_ae : Tendsto
      (fun k ↦ (p k : ℂ)⁻¹ *
        ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z) ^ 2).trace)
      atTop (𝓝 (twoResolventLimit c H z)) := by
    have hscaled : Tendsto
        (fun k ↦ ((p k : ℂ) / (n k : ℂ))⁻¹ *
          (((n k : ℂ)⁻¹) * ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z) ^ 2).trace -
            ∫ ω', ((n k : ℂ)⁻¹) *
              ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω') z) ^ 2).trace ∂P))
        atTop (𝓝 0) := by simpa using (hrat_C.inv₀ hc0).mul hω_conc
    have hsum_tend := hscaled.add hW_mean
    rw [zero_add] at hsum_tend
    refine hsum_tend.congr fun k ↦ ?_
    have hp0 : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
    have hn0 : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
    rw [integral_const_mul, mul_sub, ← mul_assoc, ← mul_assoc]
    have hcoef : ((p k : ℂ) / (n k : ℂ))⁻¹ * (n k : ℂ)⁻¹ = (p k : ℂ)⁻¹ := by field_simp [hp0, hn0]
    rw [hcoef, sub_add_cancel]
  have htr_diff : Tendsto
      (fun k ↦ (p k : ℂ)⁻¹ * ((ofRealMat (A k) * anisotropicResolvent (A k) (Z k ω) z) ^ 2).trace -
        (p k : ℂ)⁻¹ * ((ofRealMat (A k) * anisotropicResolvent (A k) (W k ω) z) ^ 2).trace)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun k ↦ ?_)
      (by simpa using hω_diff.const_mul (2 * C_A ^ 2 / z.im ^ 3))
    set S₁ := Matrix.anisotropicSampleCovariance (A k) (Z k ω)
    set S₂ := Matrix.anisotropicSampleCovariance (A k) (W k ω)
    set R₁ := anisotropicResolvent (A k) (Z k ω) z
    set R₂ := anisotropicResolvent (A k) (W k ω) z
    have hH₁ : (ofRealMat S₁).IsHermitian :=
      isHermitian_ofRealMat (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω))
    have hH₂ : (ofRealMat S₂).IsHermitian :=
      isHermitian_ofRealMat (Matrix.isHermitian_anisotropicSampleCovariance (A k) (W k ω))
    have hRdiff : R₁ - R₂ = R₁ * ofRealMat (S₂ - S₁) * R₂ := by
      have h1 := hH₁.inv_sub_smul_one_sub_inv_sub_smul_one hH₂ (by simpa using hz.ne')
        (by simpa using hz.ne')
      simpa only [R₁, R₂, S₁, S₂, anisotropicResolvent_def, sub_self, zero_smul, add_zero,
        ofRealMat_sub] using h1
    have hR1 : ‖R₁‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le (A k) (Z k ω) hz
    have hR2 : ‖R₂‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le (A k) (W k ω) hz
    have hRdiff_op : ‖R₁ - R₂‖ ≤ ‖S₁ - S₂‖ / z.im ^ 2 := by
      rw [hRdiff]
      have h1 : ‖R₁ * ofRealMat (S₂ - S₁) * R₂‖ ≤ ‖R₁‖ * ‖ofRealMat (S₂ - S₁)‖ * ‖R₂‖ :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      have hSWZ : ‖ofRealMat (S₂ - S₁)‖ ≤ ‖S₁ - S₂‖ :=
        (l2_opNorm_ofRealMat_le (S₂ - S₁)).trans_eq (norm_sub_rev S₂ S₁)
      calc ‖R₁ * ofRealMat (S₂ - S₁) * R₂‖
          ≤ z.im⁻¹ * ‖S₁ - S₂‖ * z.im⁻¹ := h1.trans (by gcongr)
        _ = ‖S₁ - S₂‖ / z.im ^ 2 := by field_simp [hz.ne']
    have hsq_diff : (ofRealMat (A k) * R₁) ^ 2 - (ofRealMat (A k) * R₂) ^ 2 =
        ofRealMat (A k) * (R₁ - R₂) * ofRealMat (A k) * R₁ +
          ofRealMat (A k) * R₂ * ofRealMat (A k) * (R₁ - R₂) := by
      simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    have hAℂ : ‖ofRealMat (A k)‖ ≤ C_A := (l2_opNorm_ofRealMat_le (A k)).trans (hA_norm k)
    have hop_sq : ‖(ofRealMat (A k) * R₁) ^ 2 - (ofRealMat (A k) * R₂) ^ 2‖ ≤
        2 * C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ := by
      rw [hsq_diff]
      have ht1 : ‖ofRealMat (A k) * (R₁ - R₂) * ofRealMat (A k) * R₁‖ ≤
          C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ := by
        have h1 : ‖ofRealMat (A k) * (R₁ - R₂) * ofRealMat (A k) * R₁‖ ≤
            ‖ofRealMat (A k)‖ * ‖R₁ - R₂‖ * ‖ofRealMat (A k)‖ * ‖R₁‖ :=
          (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans <|
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
        calc _ ≤ C_A * (‖S₁ - S₂‖ / z.im ^ 2) * C_A * z.im⁻¹ := h1.trans (by gcongr)
          _ = C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ := by field_simp [hz.ne']
      have ht2 : ‖ofRealMat (A k) * R₂ * ofRealMat (A k) * (R₁ - R₂)‖ ≤
          C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ := by
        have h1 : ‖ofRealMat (A k) * R₂ * ofRealMat (A k) * (R₁ - R₂)‖ ≤
            ‖ofRealMat (A k)‖ * ‖R₂‖ * ‖ofRealMat (A k)‖ * ‖R₁ - R₂‖ :=
          (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans <|
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
        calc _ ≤ C_A * z.im⁻¹ * C_A * (‖S₁ - S₂‖ / z.im ^ 2) := h1.trans (by gcongr)
          _ = C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ := by field_simp [hz.ne']
      have h2eq : 2 * C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ =
          C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ + C_A ^ 2 / z.im ^ 3 * ‖S₁ - S₂‖ := by ring
      rw [h2eq]
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    rw [← mul_sub, ← Matrix.trace_sub]
    have htr := Matrix.norm_normalized_trace_le_l2_opNorm
      ((ofRealMat (A k) * R₁) ^ 2 - (ofRealMat (A k) * R₂) ^ 2)
    rw [Fintype.card_fin] at htr
    exact htr.trans hop_sq
  simpa only [sub_add_cancel, zero_add, anisotropicResolvent_def] using htr_diff.add hW_ae

end PolynomialTruncation

/-! ### Almost-sure Chen–Hachem / Rubio–Mestre real-axis two-resolvent trace limit -/

section RealTwoResolventLimit

/-- **Almost-sure Chen–Hachem / Rubio–Mestre two-resolvent trace limit on the negative real axis**:
under a Marchenko–Pastur schedule with `∑_k (n k)⁻² < ∞`, anisotropic population `A k`, and
standardized fourth-moment arrays `Z k`, on a single full-measure event, for every `lam > 0`,
`p_k⁻¹ tr((A_k (S_k(ω) + lam • 1)⁻¹)²) → (v'(lam) - v(lam)²) / (c * lam² * v(lam)⁴)`. -/
theorem anisotropic_sampleCovariance_tendsto_ae_twoResolventTrace_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hA : IsAnisotropicPopulation A H)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, ∀ lam > 0,
      Tendsto
        (fun k ↦ (p k : ℝ)⁻¹ *
          ((A k * (Matrix.anisotropicSampleCovariance (A k) (Z k ω) + lam • 1)⁻¹) ^ 2).trace)
        atTop
        (𝓝 ((realCompanionMPStieltjesDeriv c H lam - realCompanionMPStieltjes c H lam ^ 2) /
          (c * lam ^ 2 * realCompanionMPStieltjes c H lam ^ 4))) := by
  have hH := hA.isCompactNonnegProbMeasure
  have hc := hS.aspectRatio_pos
  obtain ⟨C, hC, hAnorm⟩ := hA.exists_l2_opNorm_le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hAnorm
  let C_all : ℝ := C + ∑ k ∈ Finset.range N, ‖A k‖
  have hC_all_nn : 0 ≤ C_all := add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hA_all : ∀ k, ‖A k‖ ≤ C_all := fun k ↦ by
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
      exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem).trans
        (le_add_of_nonneg_left hC)
  let F (ω : Ω) (k : ℕ) (z : ℂ) : ℂ :=
    (p k : ℂ)⁻¹ *
      ((ofRealMat (A k) *
        (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹) ^ 2).trace
  have hseq : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k ↦ F ω k (vitaliTestPt m)) atTop
      (𝓝 (twoResolventLimit c H (vitaliTestPt m))) := fun m ↦
    anisotropic_sampleCovariance_tendsto_ae_twoResolventTrace_uhp
      hS hsum hM₄ hA hZ (im_vitaliTestPt_pos m)
  filter_upwards [ae_all_iff.mpr hseq] with ω hω
  have hF_diff : ∀ k, DifferentiableOn ℂ (F ω k) leftOrUpperHalfPlane := fun k ↦ by
    have hS_psd : (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω))).PosSemidef :=
      posSemidef_ofRealMat (Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k ω))
    have hAR_diff (i j : Fin (p k)) : DifferentiableOn ℂ
        (fun z : ℂ ↦ (ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹) i j)
        leftOrUpperHalfPlane := by
      simp only [Matrix.mul_apply]
      refine DifferentiableOn.fun_sum fun l _ ↦ ?_
      exact (differentiableOn_const _).mul
        (differentiableOn_inv_sub_smul_one_apply_leftOrUpperHalfPlane hS_psd l j)
    refine (differentiableOn_const _).mul ?_
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.fun_sum fun j _ ↦ ?_
    exact (hAR_diff i j).mul (hAR_diff j i)
  have hF_bdd : TauCeti.IsLocallyBoundedOn (F ω) leftOrUpperHalfPlane :=
    TauCeti.isLocallyBoundedOn_def.mpr fun K hK_sub hK ↦ by
      obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_le_max_neg_re_im_of_isCompact hK_sub hK
      refine ⟨(C_all * δ⁻¹) ^ 2, fun k z hzK ↦ ?_⟩
      have hS_psd : (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω))).PosSemidef :=
        posSemidef_ofRealMat (Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k ω))
      have htr := Matrix.norm_normalized_trace_le_l2_opNorm
        ((ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹) ^ 2)
      rw [Fintype.card_fin] at htr
      have hR := (l2_opNorm_inv_sub_smul_one_le_of_mem_leftOrUpperHalfPlane hS_psd
        (hK_sub hzK)).trans (inv_anti₀ hδ (hδ_le z hzK))
      have hAR : ‖ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹‖ ≤
          C_all * δ⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul ((l2_opNorm_ofRealMat_le (A k)).trans (hA_all k)) hR
            (norm_nonneg _) hC_all_nn
      have hsq : ‖(ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹) ^ 2‖ ≤
          (C_all * δ⁻¹) ^ 2 := by
        rw [sq, sq]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hAR hAR (norm_nonneg _) (by positivity))
      exact htr.trans hsq
  have hvitali := vitali_transfer_to_negRealAxis hF_diff hF_bdd
    (differentiableOn_twoResolventLimit hc hH) hω
    (fun lam hlam ↦ tendsto_twoResolventLimit_neg_add_I_nhdsGT_zero hc hH hlam)
  intro lam hlam
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (hvitali lam hlam)
  simp only [Complex.ofReal_re] at hre
  refine hre.congr fun k ↦ ?_
  dsimp only [Function.comp_apply, F]
  rw [ofRealMat_inv_add_smul_one (Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k ω)) hlam,
    ← ofRealMat_mul, sq, ← ofRealMat_mul, ← sq, ofRealMat_trace]
  simp

end RealTwoResolventLimit

end ProbabilityTheory
