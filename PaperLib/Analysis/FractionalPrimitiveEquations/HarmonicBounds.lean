module

public import PaperLib.Analysis.FractionalPrimitiveEquations.KatoPonce

import Mathlib.Analysis.PSeries

/-!
# Canonical Periodic Harmonic-Analytic Megatheorems, Endpoints, and Obstructions

Global periodic harmonic-analytic statements on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
(`UnitAddCircle`) with normalized Haar probability measure, full-space endpoint estimates,
unconditional validity on `cosModeSpan`, and sharp parameter and endpoint obstructions.

## Main declarations

- `cosModeSpan`, `cosMode_one_mem_cosModeSpan`, `not_ae_eq_zero_cosMode_one`: span of $\phi_1$.
- `MRieszPeriodicHilbertStatement`, `periodicHilbertLpBoundednessOn_univ_two`,
  `periodicHilbertLpBoundedness_cosModeSpan`, `not_periodicHilbertLpBoundednessOn_univ_top`.
- `KenigPonceVegaPeriodicLeibnizStatement`, `periodicKatoPonceLeibniz_cosModeSpan`,
  `not_periodicKatoPonceLeibnizAt_univ_neg_one`.
- `BrezisMironescuPeriodicGNStatement`, `periodicFractionalGNAt_univ_zero`,
  `periodicFractionalGagliardoNirenberg_cosModeSpan`, `not_periodicFractionalGNAt_univ_two_one`.
- `HardyLittlewoodPeriodicSobolevStatement`,
  `HardyLittlewoodPeriodicSobolevStatement.exists_fracLaplacian_bound`,
  `periodicFractionalSobolevEmbeddingAt_univ_two`,
  `periodicFractionalSobolevEmbedding_cosModeSpan`,
  `not_periodicFractionalSobolevEmbeddingAt_univ_one`.
-/

@[expose] public section

section HarmonicBounds

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal

/-- Real linear span $\mathcal{E}_1 = \{c\,\phi_1 : c \in \mathbb{R}\}$ on `UnitAddCircle`. -/
def cosModeSpan : Set (UnitAddCircle → ℝ) := {f | ∃ c : ℝ, f = c • cosMode 1}

/-- Definitional equality for `cosModeSpan`. -/
lemma cosModeSpan_def : cosModeSpan = {f | ∃ c : ℝ, f = c • cosMode 1} := rfl

/-- Membership characterization for `cosModeSpan`. -/
@[simp, grind =] lemma mem_cosModeSpan_iff (f : UnitAddCircle → ℝ) :
    f ∈ cosModeSpan ↔ ∃ c : ℝ, f = c • cosMode 1 := Iff.rfl

/-- The fundamental cosine mode $\phi_1(x) = \cos(2\pi x)$ belongs to `cosModeSpan`. -/
theorem cosMode_one_mem_cosModeSpan : cosMode 1 ∈ cosModeSpan := ⟨1, (one_smul ℝ (cosMode 1)).symm⟩

/-- Non-degeneracy of $\phi_1$: `cosMode 1` does not vanish almost everywhere on `UnitAddCircle`. -/
theorem not_ae_eq_zero_cosMode_one : ¬ (cosMode 1 =ᵐ[volume] 0) := fun hae ↦
  (lpNorm_cosMode_pos 1 two_ne_zero).ne' ((lpNorm_eq_zero (memLp_cosMode 1 2) two_ne_zero).mpr hae)

private lemma abs_cosMode_le_one (n : ℤ) (x : UnitAddCircle) : |cosMode n x| ≤ 1 := by
  simpa [cosMode_apply, fourier_apply] using Complex.abs_re_le_norm (fourier (T := 1) n x)

/-! ### M. Riesz Periodic Hilbert Transform Boundedness and Endpoint Obstruction -/

/-- Global M. Riesz periodic Hilbert transform $L^p(\mathbb{T})$ boundedness on `Set.univ`. -/
def MRieszPeriodicHilbertStatement : Prop := PeriodicHilbertLpBoundedness Set.univ

/-- Definitional equality for `MRieszPeriodicHilbertStatement`. -/
lemma mRieszPeriodicHilbertStatement_def :
    MRieszPeriodicHilbertStatement = PeriodicHilbertLpBoundedness Set.univ := rfl

/-- Unfolding characterization of `MRieszPeriodicHilbertStatement`. -/
@[simp, grind =] lemma mRieszPeriodicHilbertStatement_iff :
    MRieszPeriodicHilbertStatement ↔ PeriodicHilbertLpBoundedness Set.univ := Iff.rfl

/-- Restriction of `MRieszPeriodicHilbertStatement` to any profile class $\mathcal{F}$. -/
theorem MRieszPeriodicHilbertStatement.periodicHilbertLpBoundedness
    (hMR : MRieszPeriodicHilbertStatement) (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicHilbertLpBoundedness ℱ :=
  (mRieszPeriodicHilbertStatement_iff.mp hMR).mono (subset_univ ℱ)

/-- Fixed-exponent specialization of `MRieszPeriodicHilbertStatement` for $1 < p < \infty$. -/
theorem MRieszPeriodicHilbertStatement.periodicHilbertLpBoundednessOn
    (hMR : MRieszPeriodicHilbertStatement) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ∞) :
    PeriodicHilbertLpBoundednessOn Set.univ p :=
  (periodicHilbertLpBoundedness_iff Set.univ).mp (mRieszPeriodicHilbertStatement_iff.mp hMR)
    p hp1 hptop

/-- Unconditional $L^2(\mathbb{T})$ boundedness of the periodic Hilbert transform on `Set.univ`. -/
theorem periodicHilbertLpBoundednessOn_univ_two : PeriodicHilbertLpBoundednessOn Set.univ 2 := by
  rw [periodicHilbertLpBoundednessOn_iff]; refine ⟨1, one_pos, fun f _ _ hf ↦ ⟨?_, ?_⟩⟩
  · rw [circleHilbertTransform_def]; exact memLp_circleMultiplier_two hilbertTransformSymbol f
  · rw [one_mul]; exact lpNorm_circleHilbertTransform_two_le hf

/-- Unconditional reflexive-range M. Riesz $L^p(\mathbb{T})$ boundedness on `cosModeSpan`. -/
theorem periodicHilbertLpBoundedness_cosModeSpan :
    PeriodicHilbertLpBoundedness cosModeSpan := by
  rw [periodicHilbertLpBoundedness_iff]; intro p _ _; rw [periodicHilbertLpBoundednessOn_iff]
  refine ⟨1, one_pos, ?_⟩; rintro f ⟨c, rfl⟩ _ _
  have hH : circleHilbertTransform (c • cosMode 1) = c • sinMode 1 := by
    rw [circleHilbertTransform_def, circleMultiplier_smul_of_summable c
      (summableCircleMultiplier_cosMode hilbertTransformSymbol one_ne_zero),
      ← circleHilbertTransform_def, circleHilbertTransform_cosMode one_pos]
  refine ⟨hH ▸ (memLp_sinMode 1 p).const_smul c, ?_⟩
  rw [hH, one_mul, lpNorm_const_smul, lpNorm_const_smul, lpNorm_sinMode_one_eq_lpNorm_cosMode_one]

private lemma abs_sin_nat_mul_le (k : ℕ) (β : ℝ) :
    |Real.sin ((k : ℝ) * β)| ≤ (k : ℝ) * |Real.sin β| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * β = (k : ℝ) * β + β by push_cast; ring, Real.sin_add]
    calc |Real.sin ((k : ℝ) * β) * Real.cos β + Real.cos ((k : ℝ) * β) * Real.sin β|
        ≤ |Real.sin ((k : ℝ) * β)| * |Real.cos β| + |Real.cos ((k : ℝ) * β)| * |Real.sin β| := by
          simpa only [abs_mul] using abs_add_le
            (Real.sin ((k : ℝ) * β) * Real.cos β) (Real.cos ((k : ℝ) * β) * Real.sin β)
      _ ≤ ((k : ℝ) * |Real.sin β|) * 1 + 1 * |Real.sin β| := by
          gcongr <;> exact Real.abs_cos_le_one _
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin β| := by push_cast; ring

private lemma two_sin_mul_sum_sin (m : ℕ) (α : ℝ) :
    2 * Real.sin α * ∑ j ∈ Finset.range m, Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α)) =
      Real.cos α - Real.cos (((2 * m + 1 : ℕ) : ℝ) * α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Real.cos_sub (((2 * m + 2 : ℕ) : ℝ) * α) α
    have h2 := Real.cos_add (((2 * m + 2 : ℕ) : ℝ) * α) α
    rw [show ((2 * m + 2 : ℕ) : ℝ) * α - α = ((2 * m + 1 : ℕ) : ℝ) * α by push_cast; ring] at h1
    rw [show ((2 * m + 2 : ℕ) : ℝ) * α + α = ((2 * (m + 1) + 1 : ℕ) : ℝ) * α by push_cast; ring]
      at h2
    rw [show ((m + 1 : ℕ) : ℝ) * (2 * α) = ((2 * m + 2 : ℕ) : ℝ) * α by push_cast; ring]; linarith

private lemma abel_sum_diff_identity (D : ℕ → ℝ) (M K : ℕ) :
    (∑ j ∈ Finset.Ico M (M + K), ((j + 1 : ℝ))⁻¹ * (D (j + 1) - D j)) =
      ((M + K + 1 : ℝ))⁻¹ * D (M + K) - ((M + 1 : ℝ))⁻¹ * D M +
        ∑ j ∈ Finset.Ico M (M + K), (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹) * D (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right M K),
      Finset.sum_Ico_succ_top (Nat.le_add_right M K), ih]; push_cast; ring

private lemma abs_sawtooth_sum_le_four (N : ℕ) (α : ℝ) :
    |∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ * Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))| ≤ 4 := by
  by_cases hs : Real.sin α = 0
  · have hterm (j : ℕ) : Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α)) = 0 := by
      have hle := abs_sin_nat_mul_le (2 * (j + 1)) α
      rw [show ((2 * (j + 1) : ℕ) : ℝ) * α = ((j + 1 : ℕ) : ℝ) * (2 * α) by push_cast; ring, hs,
        abs_zero, mul_zero, abs_nonpos_iff] at hle; exact hle
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hterm j, mul_zero], abs_zero]; norm_num
  · have hpos : 0 < |Real.sin α| := abs_pos.mpr hs
    let M : ℕ := ⌊|Real.sin α|⁻¹⌋₊
    have hM_le : (M : ℝ) * |Real.sin α| ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hpos.le).trans_eq
        (inv_mul_cancel₀ hpos.ne')
    have hM_gt : 1 < ((M + 1 : ℕ) : ℝ) * |Real.sin α| :=
      (inv_mul_cancel₀ hpos.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right (by simpa [M] using Nat.lt_floor_add_one |Real.sin α|⁻¹) hpos)
    have hhead (L : ℕ) (hLM : L ≤ M) :
        |∑ j ∈ Finset.range L, ((j + 1 : ℝ))⁻¹ * Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ : ℕ ↦ 2 * |Real.sin α|) fun j _ ↦ ?_).trans ?_)
      · have hj1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
        rw [abs_mul, abs_of_pos (inv_pos.mpr hj1)]
        have hle := abs_sin_nat_mul_le (2 * (j + 1)) α
        rw [show ((2 * (j + 1) : ℕ) : ℝ) * α = ((j + 1 : ℕ) : ℝ) * (2 * α) by push_cast; ring]
          at hle
        calc (j + 1 : ℝ)⁻¹ * |Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))|
            ≤ (j + 1 : ℝ)⁻¹ * (((2 * (j + 1) : ℕ) : ℝ) * |Real.sin α|) := by gcongr
          _ = 2 * |Real.sin α| := by push_cast; field_simp [hj1.ne']
      · calc (∑ _ ∈ Finset.range L, 2 * |Real.sin α|)
            = 2 * ((L : ℝ) * |Real.sin α|) := by simp [mul_left_comm]
          _ ≤ 2 * ((M : ℝ) * |Real.sin α|) := by gcongr
          _ ≤ 2 := by linarith
    by_cases hNM : N ≤ M
    · exact (hhead N hNM).trans (by norm_num)
    · push Not at hNM
      let D : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))
      have hD_bd (m : ℕ) : |D m| ≤ |Real.sin α|⁻¹ := by
        have hid := two_sin_mul_sum_sin m α
        have hc1 := Real.abs_cos_le_one α
        have hc2 := Real.abs_cos_le_one (((2 * m + 1 : ℕ) : ℝ) * α)
        have hcos : |Real.cos α - Real.cos (((2 * m + 1 : ℕ) : ℝ) * α)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith)
        have hmul : 2 * |Real.sin α| * |D m| ≤ 2 := by
          calc 2 * |Real.sin α| * |D m| = |2 * Real.sin α * D m| := by
                rw [abs_mul (2 * Real.sin α), abs_mul 2, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            _ ≤ 2 := hid ▸ hcos
        simpa [mul_inv_cancel_right₀ hpos.ne'] using
          mul_le_mul_of_nonneg_right (by linarith : |D m| * |Real.sin α| ≤ 1)
            (inv_nonneg.mpr hpos.le)
      let K : ℕ := N - M
      rw [← Nat.add_sub_of_le hNM.le, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right M K)]
      have htail : |∑ j ∈ Finset.Ico M (M + K),
          ((j + 1 : ℝ))⁻¹ * Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))| ≤ 2 := by
        simp_rw [show ∀ j : ℕ, Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α)) = D (j + 1) - D j from
          fun j ↦ by simp [D, Finset.sum_range_succ]]
        rw [abel_sum_diff_identity D M K]
        have htele (k : ℕ) : (∑ j ∈ Finset.Ico M (M + k), (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹)) =
            ((M + 1 : ℝ))⁻¹ - ((M + k + 1 : ℝ))⁻¹ := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right M k), ih]
            push_cast; ring
        have h1 : |((M + K + 1 : ℝ))⁻¹ * D (M + K) - ((M + 1 : ℝ))⁻¹ * D M +
            ∑ j ∈ Finset.Ico M (M + K), (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹) * D (j + 1)| ≤
            ((M + K + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ + ((M + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ +
              ∑ j ∈ Finset.Ico M (M + K),
                (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹) * |Real.sin α|⁻¹ := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_of_pos (by positivity)]; gcongr; exact hD_bd _
          · rw [abs_mul, abs_of_pos (by positivity)]; gcongr; exact hD_bd _
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            have hnn : 0 ≤ ((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹ :=
              sub_nonneg.mpr (by gcongr; linarith)
            rw [abs_mul, abs_of_nonneg hnn]; gcongr; exact hD_bd _
        rw [← Finset.sum_mul, htele K, show ((M + K + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ +
          ((M + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ +
          (((M + 1 : ℝ))⁻¹ - ((M + K + 1 : ℝ))⁻¹) * |Real.sin α|⁻¹ =
          2 / (((M + 1 : ℕ) : ℝ) * |Real.sin α|) by push_cast; field_simp [hpos.ne']; ring] at h1
        exact h1.trans (div_le_self zero_le_two hM_gt.le)
      exact (abs_add_le _ _).trans (by linarith [hhead M le_rfl, htail])

private lemma sawtooth_hilbert_package (N : ℕ) :
    let fN : UnitAddCircle → ℝ := ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ • sinMode ((j + 1 : ℕ) : ℤ)
    SummableCircleMultiplier hilbertTransformSymbol fN ∧ Continuous fN ∧ circleHilbertTransform fN =
      -(∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ • cosMode ((j + 1 : ℕ) : ℤ)) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, neg_zero]
    exact ⟨by rw [summableCircleMultiplier_iff]; simp, continuous_const,
      circleHilbertTransform_zero_right⟩
  | succ k ih =>
    rcases ih with ⟨hsk, hck, hHk⟩
    let m : ℤ := ((k + 1 : ℕ) : ℤ)
    have hsum_m := summableCircleMultiplier_sinMode hilbertTransformSymbol (by omega : m ≠ 0)
    have hsk_int : Integrable (∑ j ∈ Finset.range k,
        ((j + 1 : ℝ))⁻¹ • sinMode ((j + 1 : ℕ) : ℤ)) volume :=
      MemLp.integrable one_le_two (MemLp.of_bound hck.aestronglyMeasurable _
        (Eventually.of_forall fun x ↦ (isCompact_univ.exists_bound_of_continuousOn
          hck.continuousOn).choose_spec x (mem_univ x)))
    have htk_cont : Continuous (((k + 1 : ℝ))⁻¹ • sinMode m) :=
      continuous_const.smul (continuous_sinMode m)
    have htk_int := ((memLp_sinMode m 2).integrable one_le_two).smul ((k + 1 : ℝ))⁻¹
    have htk_sum := hsum_m.smul ((k + 1 : ℝ))⁻¹
    simp only [Finset.sum_range_succ]
    refine ⟨hsk.add hsk_int htk_int htk_sum, hck.add htk_cont, ?_⟩
    rw [circleHilbertTransform_def, circleMultiplier_add_of_summable hsk_int htk_int hsk htk_sum,
      ← circleHilbertTransform_def, hHk, circleMultiplier_smul_of_summable ((k + 1 : ℝ))⁻¹ hsum_m,
      ← circleHilbertTransform_def, circleHilbertTransform_sinMode (by omega : 0 < m), smul_neg,
      neg_add]

/-- Endpoint failure of M. Riesz boundedness at $p = \infty$ on `Set.univ`. -/
theorem not_periodicHilbertLpBoundednessOn_univ_top :
    ¬ PeriodicHilbertLpBoundednessOn Set.univ ∞ := by
  rw [periodicHilbertLpBoundednessOn_iff]; rintro ⟨C, hC, hbd⟩
  have hharm (N : ℕ) : ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ ≤ 4 * C := by
    let fN : UnitAddCircle → ℝ := ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ • sinMode ((j + 1 : ℕ) : ℤ)
    have hH_fN := sawtooth_hilbert_package N
    have hfN_bd (x : UnitAddCircle) : ‖fN x‖ ≤ 4 := by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [Real.norm_eq_abs, show fN (y : UnitAddCircle) =
          ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ *
            Real.sin (((j + 1 : ℕ) : ℝ) * (2 * (Real.pi * y))) by
        simp only [fN, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sinMode_apply,
          fourier_coe_apply]
        refine Finset.sum_congr rfl fun j _ ↦ congr_arg _ ?_
        rw [show (2 : ℂ) * Real.pi * Complex.I * (((j + 1 : ℕ) : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ) =
          ((((j + 1 : ℕ) : ℝ) * (2 * (Real.pi * y)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]]
      exact abs_sawtooth_sum_le_four N (Real.pi * y)
    have hfN_mem : MemLp fN ∞ (volume : Measure UnitAddCircle) :=
      MemLp.of_bound hH_fN.2.1.aestronglyMeasurable 4 (Eventually.of_forall hfN_bd)
    have hfN_norm : lpNorm fN ∞ (volume : Measure UnitAddCircle) ≤ 4 := by
      refine (lpNorm_mono_real (p := ∞) (MemLp.of_bound aestronglyMeasurable_const 4
        (Eventually.of_forall fun _ ↦ by norm_num)) hfN_bd).trans_eq ?_
      rw [lpNorm_const ENNReal.top_ne_zero (NeZero.ne _)]
      simp [AddCircle.volume_eq_smul_haarAddCircle, Measure.real]
    rcases hbd fN (mem_univ fN) hH_fN.1.memCircleMultiplierDomain hfN_mem with ⟨hH_mem, hH_le⟩
    have h0_val : ‖circleHilbertTransform fN 0‖ = ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ := by
      rw [hH_fN.2.2, Pi.neg_apply, norm_neg, Finset.sum_apply]
      have hpos_sum : 0 ≤ ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      simp [cosMode_apply, abs_of_nonneg hpos_sum]
    have hH_cont : Continuous (circleHilbertTransform fN) := by
      rw [circleHilbertTransform_def]; exact continuous_circleMultiplier_of_summable hH_fN.1
    calc ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹
        = ‖circleHilbertTransform fN 0‖ := h0_val.symm
      _ ≤ lpNorm (circleHilbertTransform fN) ∞ volume :=
            norm_eval_le_lpNorm_top_of_continuous hH_cont hH_mem 0
      _ ≤ C * lpNorm fN ∞ volume := hH_le
      _ ≤ C * 4 := by gcongr
      _ = 4 * C := mul_comm C 4
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
    (summable_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ by simpa using hharm N))

/-! ### Kenig–Ponce–Vega Periodic Fractional Leibniz Statement and Paraproduct Obstruction -/

/-- Global Kenig–Ponce–Vega periodic Kato–Ponce fractional Leibniz statement on `Set.univ`. -/
def KenigPonceVegaPeriodicLeibnizStatement : Prop := PeriodicKatoPonceLeibniz Set.univ

/-- Definitional equality for `KenigPonceVegaPeriodicLeibnizStatement`. -/
lemma kenigPonceVegaPeriodicLeibnizStatement_def :
    KenigPonceVegaPeriodicLeibnizStatement = PeriodicKatoPonceLeibniz Set.univ := rfl

/-- Unfolding characterization of `KenigPonceVegaPeriodicLeibnizStatement`. -/
@[simp, grind =] lemma kenigPonceVegaPeriodicLeibnizStatement_iff :
    KenigPonceVegaPeriodicLeibnizStatement ↔ PeriodicKatoPonceLeibniz Set.univ := Iff.rfl

/-- Restriction of `KenigPonceVegaPeriodicLeibnizStatement` to any profile class $\mathcal{F}$. -/
theorem KenigPonceVegaPeriodicLeibnizStatement.periodicKatoPonceLeibniz
    (hKP : KenigPonceVegaPeriodicLeibnizStatement) (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicKatoPonceLeibniz ℱ :=
  (kenigPonceVegaPeriodicLeibnizStatement_iff.mp hKP).mono (subset_univ ℱ)

/-- Fixed-parameter specialization of `KenigPonceVegaPeriodicLeibnizStatement` for $s > 0$. -/
theorem KenigPonceVegaPeriodicLeibnizStatement.periodicKatoPonceLeibnizAt
    (hKP : KenigPonceVegaPeriodicLeibnizStatement) {s : ℝ} {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] (hs : 0 < s) :
    PeriodicKatoPonceLeibnizAt Set.univ s r p₁ q₁ p₂ q₂ :=
  (kenigPonceVegaPeriodicLeibnizStatement_iff.mp hKP).periodicKatoPonceLeibnizAt hs

private lemma circleFracLaplacian_cosMode_one_sq (s a b : ℝ) (hs : s ≠ 0) :
    circleFracLaplacian s ((a • cosMode 1) * (b • cosMode 1)) =
      ((a * b / 2) * fracLaplacianSymbol s 2) • cosMode 2 := by
  have hprod : (a • cosMode 1) * (b • cosMode 1) =
      (a * b / 2) • (fun _ : UnitAddCircle ↦ (1 : ℝ)) + (a * b / 2) • cosMode 2 := by
    ext x; have h11 := congr_fun (cosMode_mul_cosMode 1 1) x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_self,
      (by norm_num : (1 : ℤ) + 1 = 2)] at h11 ⊢
    rw [show cosMode 0 x = 1 by simp [cosMode_apply]] at h11
    calc a * cosMode 1 x * (b * cosMode 1 x) = a * b * (cosMode 1 x * cosMode 1 x) := by ring
      _ = a * b / 2 * 1 + a * b / 2 * cosMode 2 x := by rw [h11]; ring
  have hsum_1 := summableCircleMultiplier_const (fun k ↦ (fracLaplacianSymbol s k : ℂ)) 1
  have hsum_c2 := (summableCircleMultiplier_cosMode
    (fun k ↦ (fracLaplacianSymbol s k : ℂ)) (by norm_num : (2 : ℤ) ≠ 0)).smul (a * b / 2)
  have hint_c1 : Integrable ((a * b / 2) • (fun _ : UnitAddCircle ↦ (1 : ℝ))) volume :=
    integrable_const _
  have hint_c2 := ((memLp_cosMode 2 2).integrable one_le_two).smul (a * b / 2)
  rw [hprod, circleFracLaplacian_def, circleMultiplier_add_of_summable hint_c1
    hint_c2 (hsum_1.smul (a * b / 2)) hsum_c2, circleMultiplier_smul_of_summable (a * b / 2)
    hsum_1, ← circleFracLaplacian_def, circleFracLaplacian_const_of_ne_zero hs, smul_zero,
    zero_add, circleMultiplier_smul_of_summable (a * b / 2)
    (summableCircleMultiplier_cosMode _ (by norm_num)), ← circleFracLaplacian_def,
    circleFracLaplacian_cosMode s (by norm_num)]; ext x; simp [mul_assoc]

/-- Unconditional periodic Kato–Ponce fractional Leibniz property on `cosModeSpan`. -/
theorem periodicKatoPonceLeibniz_cosModeSpan : PeriodicKatoPonceLeibniz cosModeSpan := by
  rw [periodicKatoPonceLeibniz_iff]; intro s r p₁ q₁ p₂ q₂ hexp hs
  rcases (isKatoPonceExponents_iff r p₁ q₁ p₂ q₂).mp hexp with ⟨_, _, hp₁1, hq₁1, _, _, _, _, _, _⟩
  have hp1_pos := lpNorm_cosMode_pos 1 (zero_lt_one.trans_le hp₁1).ne'
  have hq1_pos := lpNorm_cosMode_pos 1 (zero_lt_one.trans hq₁1).ne'
  have hden_pos := mul_pos hp1_pos hq1_pos
  rw [periodicKatoPonceLeibnizAt_iff]
  refine ⟨2 ^ s / (lpNorm (cosMode 1) p₁ volume * lpNorm (cosMode 1) q₁ volume) + 1,
    by positivity, ?_⟩
  rintro f ⟨a, rfl⟩ g ⟨b, rfl⟩ _ _ _ _ _ _ _
  have hL_prod := circleFracLaplacian_cosMode_one_sq s a b hs.ne'
  refine ⟨hL_prod ▸ (memLp_cosMode 2 r).const_smul _, ?_⟩
  rw [hL_prod, circleFracLaplacian_smul_cosMode s b one_ne_zero, lpNorm_const_smul,
    lpNorm_const_smul, lpNorm_const_smul]; simp only [coe_nnNorm, Real.norm_eq_abs]
  have hsym2 : fracLaplacianSymbol s 2 = 2 ^ s * fracLaplacianSymbol s 1 := by
    simp only [fracLaplacianSymbol_apply, Int.cast_ofNat, Int.cast_one,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_one, mul_one]
    rw [show 2 * Real.pi * 2 = 2 * (2 * Real.pi) by ring,
      Real.mul_rpow two_pos.le (by positivity)]
  have hsym1_nn : 0 ≤ fracLaplacianSymbol s 1 := fracLaplacianSymbol_nonneg s 1
  rw [show |a * b / 2 * fracLaplacianSymbol s 2| =
      |a| * |b| * (2 ^ s * fracLaplacianSymbol s 1) / 2 by
      rw [hsym2, abs_mul, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two s) hsym1_nn)]; ring,
    abs_mul b, abs_of_nonneg hsym1_nn]
  have hterm1_nn : 0 ≤ |a| * lpNorm (cosMode 1) p₁ volume *
      (|b| * fracLaplacianSymbol s 1 * lpNorm (cosMode 1) q₁ volume) :=
    mul_nonneg (mul_nonneg (abs_nonneg a) lpNorm_nonneg)
      (mul_nonneg (mul_nonneg (abs_nonneg b) hsym1_nn) lpNorm_nonneg)
  have hnonneg_t2 : 0 ≤ lpNorm (circleFracLaplacian s (a • cosMode 1)) p₂ volume *
      lpNorm (b • cosMode 1) q₂ volume := mul_nonneg lpNorm_nonneg lpNorm_nonneg
  have hC_nn : 0 ≤ 2 ^ s / (lpNorm (cosMode 1) p₁ volume * lpNorm (cosMode 1) q₁ volume) + 1 :=
    add_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two s) hden_pos.le) zero_le_one
  calc |a| * |b| * (2 ^ s * fracLaplacianSymbol s 1) / 2 * lpNorm (cosMode 2) r volume
      ≤ |a| * |b| * (2 ^ s * fracLaplacianSymbol s 1) / 2 * 1 :=
          mul_le_mul_of_nonneg_left (lpNorm_cosMode_le_one 2 r)
            (div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b))
              (mul_nonneg (Real.rpow_nonneg zero_le_two s) hsym1_nn)) zero_le_two)
    _ ≤ |a| * |b| * (2 ^ s * fracLaplacianSymbol s 1) := by
        linarith [mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b))
          (mul_nonneg (Real.rpow_nonneg zero_le_two s) hsym1_nn)]
    _ = (2 ^ s / (lpNorm (cosMode 1) p₁ volume * lpNorm (cosMode 1) q₁ volume)) *
          (|a| * lpNorm (cosMode 1) p₁ volume *
            (|b| * fracLaplacianSymbol s 1 * lpNorm (cosMode 1) q₁ volume)) := by
        field_simp [hp1_pos.ne', hq1_pos.ne']
    _ ≤ (2 ^ s / (lpNorm (cosMode 1) p₁ volume * lpNorm (cosMode 1) q₁ volume) + 1) *
          (|a| * lpNorm (cosMode 1) p₁ volume *
            (|b| * fracLaplacianSymbol s 1 * lpNorm (cosMode 1) q₁ volume) +
            lpNorm (circleFracLaplacian s (a • cosMode 1)) p₂ volume *
              lpNorm (b • cosMode 1) q₂ volume) :=
        (mul_le_mul_of_nonneg_right (by linarith) hterm1_nn).trans
          (mul_le_mul_of_nonneg_left (by linarith) hC_nn)

private lemma paraproduct_neg_one_low_bound {n : ℤ} (hn : 0 < n) :
    MemCircleMultiplierDomain
      (fun k ↦ (fracLaplacianSymbol (-1) k : ℂ)) (cosMode n * cosMode (n + 1)) ∧
    (2 * Real.pi)⁻¹ / 4 ≤
      lpNorm (circleFracLaplacian (-1) (cosMode n * cosMode (n + 1))) 2 volume := by
  have h2n10 : 2 * n + 1 ≠ 0 := by omega
  have hprod : cosMode n * cosMode (n + 1) =
      (1 / 2 : ℝ) • cosMode 1 + (1 / 2 : ℝ) • cosMode (2 * n + 1) := by
    simpa only [show n + 1 - n = 1 by ring, show n + 1 + n = 2 * n + 1 by ring] using
      cosMode_mul_cosMode n (n + 1)
  have hsum1 := (summableCircleMultiplier_cosMode
    (fun k ↦ (fracLaplacianSymbol (-1) k : ℂ)) one_ne_zero).smul (1 / 2 : ℝ)
  have hsum2 := (summableCircleMultiplier_cosMode
    (fun k ↦ (fracLaplacianSymbol (-1) k : ℂ)) h2n10).smul (1 / 2 : ℝ)
  have hint1 := ((memLp_cosMode 1 2).integrable one_le_two).smul (1 / 2 : ℝ)
  have hint2 := ((memLp_cosMode (2 * n + 1) 2).integrable one_le_two).smul (1 / 2 : ℝ)
  have hdom_prod : MemCircleMultiplierDomain
      (fun k ↦ (fracLaplacianSymbol (-1) k : ℂ)) (cosMode n * cosMode (n + 1)) := by
    rw [hprod]; exact (hsum1.add hint1 hint2 hsum2).memCircleMultiplierDomain
  have hfc1 : circleFourierCoeff (cosMode n * cosMode (n + 1)) 1 = 1 / 4 := by
    rw [hprod, circleFourierCoeff_add hint1 hint2 1, circleFourierCoeff_smul,
      circleFourierCoeff_smul, circleFourierCoeff_cosMode one_ne_zero 1,
      circleFourierCoeff_cosMode h2n10 1,
      ite_eq_right_iff.mpr fun h ↦ (by omega : (1 : ℤ) ≠ 2 * n + 1) h |>.elim,
      ite_eq_right_iff.mpr fun h ↦ (by omega : (1 : ℤ) ≠ -(2 * n + 1)) h |>.elim]
    simp; norm_num
  refine ⟨hdom_prod, nonneg_le_nonneg_of_sq_le_sq lpNorm_nonneg ?_⟩; simp_rw [← sq]
  rw [circleFracLaplacian_def,
    lpNorm_circleMultiplier_two_sq (fracLaplacianSymbol_conj_symm (-1)) hdom_prod]
  have hsm : Summable (fun k : ℤ ↦ ‖(fracLaplacianSymbol (-1) k : ℂ)‖ ^ 2 *
      ‖circleFourierCoeff (cosMode n * cosMode (n + 1)) k‖ ^ 2) := by
    rw [memCircleMultiplierDomain_iff, memℓp_gen_iff
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hdom_prod
    simpa [norm_mul, mul_pow] using hdom_prod
  have h1term := hsm.sum_le_tsum ({1} : Finset ℤ) (fun _ _ ↦ by positivity)
  rw [Finset.sum_singleton, hfc1] at h1term
  calc ((2 * Real.pi)⁻¹ / 4) ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * (1 / 16) := by ring
    _ ≤ ‖(fracLaplacianSymbol (-1) 1 : ℂ)‖ ^ 2 * ‖(1 / 4 : ℂ)‖ ^ 2 := by
          simp [fracLaplacianSymbol_apply, Real.rpow_neg_one]; norm_num
    _ ≤ _ := h1term

/-- High-high-to-low frequency paraproduct obstruction at negative order $s = -1$:
`PeriodicKatoPonceLeibnizAt` fails on `Set.univ` at $s = -1$ for $(2, \infty, 2, 2, \infty)$. -/
theorem not_periodicKatoPonceLeibnizAt_univ_neg_one :
    ¬ PeriodicKatoPonceLeibnizAt Set.univ (-1) 2 ∞ 2 2 ∞ := by
  rw [periodicKatoPonceLeibnizAt_iff]; rintro ⟨C, hC, hbd⟩
  have hLm_le {m : ℤ} (hm : 0 < m) :
      lpNorm (circleFracLaplacian (-1) (cosMode m)) 2 volume ≤ (2 * Real.pi * (m : ℝ))⁻¹ := by
    rw [show circleFracLaplacian (-1) (cosMode m) = fracLaplacianSymbol (-1) m • cosMode m from
      circleFracLaplacian_cosMode (-1) hm.ne', lpNorm_const_smul]
    simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (fracLaplacianSymbol_nonneg (-1) m)]
    calc fracLaplacianSymbol (-1) m * lpNorm (cosMode m) 2 volume
        ≤ fracLaplacianSymbol (-1) m * 1 :=
            mul_le_mul_of_nonneg_left (lpNorm_cosMode_le_one m 2)
              (fracLaplacianSymbol_nonneg (-1) m)
      _ = (2 * Real.pi * (m : ℝ))⁻¹ := by
            rw [mul_one, fracLaplacianSymbol_apply, abs_of_pos (Int.cast_pos.mpr hm),
              Real.rpow_neg_one]
  have hcontra (N : ℕ) (hN : 0 < N) :
      (2 * Real.pi)⁻¹ / 4 ≤ C * (2 * (2 * Real.pi * (N : ℝ))⁻¹) := by
    let n : ℤ := N
    have hn_pos : 0 < n := Int.natCast_pos.mpr hN
    have hn1_pos : 0 < n + 1 := by omega
    have hdom {m : ℤ} (hm : 0 < m) := (summableCircleMultiplier_cosMode
      (fun k ↦ (fracLaplacianSymbol (-1) k : ℂ)) hm.ne').memCircleMultiplierDomain
    have hmemL (m : ℤ) : MemLp (circleFracLaplacian (-1) (cosMode m)) 2 volume := by
      rw [circleFracLaplacian_def]; exact memLp_circleMultiplier_two _ _
    rcases paraproduct_neg_one_low_bound hn_pos with ⟨hdom_prod, hlow⟩
    rcases hbd (cosMode n) (mem_univ _) (cosMode (n + 1)) (mem_univ _)
      (memLp_cosMode n ∞) (hdom hn_pos) (memLp_cosMode (n + 1) ∞) (hdom hn1_pos)
      (hmemL (n + 1)) (hmemL n) hdom_prod with ⟨_, hkp⟩
    rw [lpNorm_cosMode_top, lpNorm_cosMode_top, one_mul, mul_one] at hkp
    have hn_le_n1 : (2 * Real.pi * ((n + 1 : ℤ) : ℝ))⁻¹ ≤ (2 * Real.pi * (n : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by push_cast; nlinarith [Real.pi_pos])
    calc (2 * Real.pi)⁻¹ / 4
        ≤ lpNorm (circleFracLaplacian (-1) (cosMode n * cosMode (n + 1))) 2 volume := hlow
      _ ≤ C * (lpNorm (circleFracLaplacian (-1) (cosMode (n + 1))) 2 volume +
            lpNorm (circleFracLaplacian (-1) (cosMode n)) 2 volume) := hkp
      _ ≤ C * ((2 * Real.pi * ((n + 1 : ℤ) : ℝ))⁻¹ + (2 * Real.pi * (n : ℝ))⁻¹) := by
            gcongr; exacts [hLm_le hn1_pos, hLm_le hn_pos]
      _ ≤ C * ((2 * Real.pi * (n : ℝ))⁻¹ + (2 * Real.pi * (n : ℝ))⁻¹) := by gcongr
      _ = C * (2 * (2 * Real.pi * (N : ℝ))⁻¹) := by
            have hnR : (n : ℝ) = (N : ℝ) := rfl; rw [hnR]; ring
  let K : ℝ := (2 * Real.pi)⁻¹ / 4
  have hK_pos : 0 < K := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * C / (2 * Real.pi * K))
  have hN_pos : 0 < N :=
    Nat.cast_pos.mp ((by positivity : 0 < 2 * C / (2 * Real.pi * K)).trans hN_gt)
  have hNR_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlt : C * (2 * (2 * Real.pi * (N : ℝ))⁻¹) < K := by
    have h1 : 2 * C < (N : ℝ) * (2 * Real.pi * K) := (div_lt_iff₀ (by positivity)).mp hN_gt
    rw [show C * (2 * (2 * Real.pi * (N : ℝ))⁻¹) = 2 * C / (2 * Real.pi * (N : ℝ)) by ring,
      div_lt_iff₀ (by positivity)]; linarith
  exact hlt.not_ge (hcontra N hN_pos)

/-! ### Brezis–Mironescu Periodic Fractional Gagliardo–Nirenberg Statement and Obstruction -/

/-- Global Brezis–Mironescu periodic fractional Gagliardo–Nirenberg statement on `Set.univ`. -/
def BrezisMironescuPeriodicGNStatement : Prop := PeriodicFractionalGagliardoNirenberg Set.univ

/-- Definitional equality for `BrezisMironescuPeriodicGNStatement`. -/
lemma brezisMironescuPeriodicGNStatement_def :
    BrezisMironescuPeriodicGNStatement = PeriodicFractionalGagliardoNirenberg Set.univ := rfl

/-- Unfolding characterization of `BrezisMironescuPeriodicGNStatement`. -/
@[simp, grind =] lemma brezisMironescuPeriodicGNStatement_iff :
    BrezisMironescuPeriodicGNStatement ↔ PeriodicFractionalGagliardoNirenberg Set.univ := Iff.rfl

/-- Restriction of `BrezisMironescuPeriodicGNStatement` to any profile class $\mathcal{F}$. -/
theorem BrezisMironescuPeriodicGNStatement.periodicFractionalGagliardoNirenberg
    (hGN : BrezisMironescuPeriodicGNStatement) (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicFractionalGagliardoNirenberg ℱ :=
  (brezisMironescuPeriodicGNStatement_iff.mp hGN).mono (subset_univ ℱ)

/-- Positive-order specialization of `BrezisMironescuPeriodicGNStatement` for $0 < j < m$. -/
theorem BrezisMironescuPeriodicGNStatement.periodicFractionalGNAt_of_pos
    (hGN : BrezisMironescuPeriodicGNStatement) {j m : ℝ} (hj : 0 < j) (hjm : j < m) :
    PeriodicFractionalGNAt Set.univ j m (ENNReal.ofReal (2 * m / j)) := by
  have h := (periodicFractionalGagliardoNirenberg_iff Set.univ).mp
    (brezisMironescuPeriodicGNStatement_iff.mp hGN) j m hj.le hjm
  rwa [ite_eq_right_iff.mpr fun hj0 ↦ (hj.ne' hj0).elim] at h

/-- Unconditional endpoint $j = 0$, $p = \infty$ of `PeriodicFractionalGNAt` on `Set.univ`. -/
theorem periodicFractionalGNAt_univ_zero (m : ℝ) : PeriodicFractionalGNAt Set.univ 0 m ∞ := by
  rw [periodicFractionalGNAt_iff]; refine ⟨1, one_pos, fun ω _ htop _ _ ↦ ?_⟩
  have hae := circleFracLaplacian_zero_ae_eq (htop.mono_exponent le_top)
  have hnorm : lpNorm (circleFracLaplacian 0 ω) ∞ volume = lpNorm ω ∞ volume :=
    congr_arg ENNReal.toReal (eLpNorm_congr_ae hae)
  exact ⟨htop.ae_eq hae.symm, by rw [hnorm]; simp⟩

/-- Unconditional Brezis–Mironescu periodic fractional Gagliardo–Nirenberg on `cosModeSpan`. -/
theorem periodicFractionalGagliardoNirenberg_cosModeSpan :
    PeriodicFractionalGagliardoNirenberg cosModeSpan := by
  rw [periodicFractionalGagliardoNirenberg_iff]; intro j m hj hjm
  have hm_pos : 0 < m := hj.trans_lt hjm
  let p : ℝ≥0∞ := if j = 0 then ∞ else ENNReal.ofReal (2 * m / j)
  rw [periodicFractionalGNAt_iff]; refine ⟨(Real.sqrt 2) ^ (j / m), by positivity, ?_⟩
  rintro ω ⟨c, rfl⟩ _ _ _
  have hLj := circleFracLaplacian_smul_cosMode j c one_ne_zero
  refine ⟨hLj ▸ (memLp_cosMode 1 p).const_smul _, ?_⟩
  rw [hLj, circleFracLaplacian_smul_cosMode m c one_ne_zero, lpNorm_const_smul, lpNorm_const_smul,
    lpNorm_const_smul, lpNorm_cosMode_top, lpNorm_cosMode_two one_ne_zero]
  simp only [coe_nnNorm, Real.norm_eq_abs, mul_one, abs_mul,
    abs_of_nonneg (fracLaplacianSymbol_nonneg j 1),
    abs_of_nonneg (fracLaplacianSymbol_nonneg m 1)]
  by_cases hc0 : c = 0
  · subst hc0; simp [Real.zero_rpow (sub_ne_zero.mpr ((div_lt_one hm_pos).mpr hjm).ne')]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc0
    have hsym_pow : (fracLaplacianSymbol m 1) ^ (j / m) = fracLaplacianSymbol j 1 := by
      simp only [fracLaplacianSymbol_apply, Int.cast_one, abs_one, mul_one]
      rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hm_pos.ne']
    have hsym_m_nn : 0 ≤ fracLaplacianSymbol m 1 := fracLaplacianSymbol_nonneg m 1
    calc |c| * fracLaplacianSymbol j 1 * lpNorm (cosMode 1) p volume
        ≤ |c| * fracLaplacianSymbol j 1 * 1 :=
            mul_le_mul_of_nonneg_left (lpNorm_cosMode_le_one 1 p)
              (mul_nonneg (abs_nonneg c) (fracLaplacianSymbol_nonneg j 1))
      _ = (Real.sqrt 2) ^ (j / m) * |c| ^ (1 - j / m) *
            (|c| * fracLaplacianSymbol m 1 * (Real.sqrt 2)⁻¹) ^ (j / m) := by
          rw [mul_one, mul_assoc |c| (fracLaplacianSymbol m 1) _,
            Real.mul_rpow hc_pos.le (mul_nonneg hsym_m_nn (by positivity)),
            Real.mul_rpow hsym_m_nn (by positivity), hsym_pow, Real.inv_rpow (by positivity)]
          have hc_combine : |c| ^ (1 - j / m) * |c| ^ (j / m) = |c| := by
            rw [← Real.rpow_add hc_pos, sub_add_cancel, Real.rpow_one]
          have hsqrt_cancel : (Real.sqrt 2) ^ (j / m) * ((Real.sqrt 2) ^ (j / m))⁻¹ = 1 :=
            mul_inv_cancel₀ (by positivity)
          calc |c| * fracLaplacianSymbol j 1
              = 1 * (|c| ^ (1 - j / m) * |c| ^ (j / m)) * fracLaplacianSymbol j 1 := by
                  rw [hc_combine, one_mul]
            _ = _ := by rw [← hsqrt_cancel]; ring

/-- Order-inversion obstruction ($j = 2 > 1 = m$): `PeriodicFractionalGNAt` fails on `Set.univ`
at $(j, m, p) = (2, 1, 2)$, demonstrated on $\omega_N(x) = 1 + N^{-1}\cos(2\pi N^2 x)$. -/
theorem not_periodicFractionalGNAt_univ_two_one :
    ¬ PeriodicFractionalGNAt Set.univ 2 1 2 := by
  rw [periodicFractionalGNAt_iff]; rintro ⟨C, hC, hbd⟩
  have hcontra (N : ℕ) (hN : 0 < N) :
      (4 * Real.pi ^ 2 * (N : ℝ) ^ 3) * (Real.sqrt 2)⁻¹ ≤ C * (2 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
    let n2 : ℤ := ((N ^ 2 : ℕ) : ℤ)
    have hn2_pos : 0 < n2 := Int.natCast_pos.mpr (pow_pos hN 2)
    let ωN : UnitAddCircle → ℝ := (fun _ ↦ (1 : ℝ)) + ((N : ℝ))⁻¹ • cosMode n2
    have hω_cont : Continuous ωN :=
      continuous_const.add (continuous_const.smul (continuous_cosMode n2))
    have hω_top : MemLp ωN ∞ volume :=
      MemLp.of_bound hω_cont.aestronglyMeasurable (1 + ((N : ℝ))⁻¹) (Eventually.of_forall fun x ↦ by
        simp only [ωN, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_; rw [abs_one, abs_mul, abs_of_pos (by positivity)]
        exact add_le_add_right (mul_le_of_le_one_right (by positivity) (abs_cosMode_le_one n2 x)) 1)
    have hω_top_ge : 1 ≤ lpNorm ωN ∞ volume :=
      (show 1 ≤ ‖ωN 0‖ by
        rw [show ωN 0 = 1 + ((N : ℝ))⁻¹ by simp [ωN, cosMode_apply], Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        linarith [inv_nonneg.mpr (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]).trans
        (norm_eval_le_lpNorm_top_of_continuous hω_cont hω_top 0)
    have hsum_ωN (s : ℝ) : SummableCircleMultiplier (fun k ↦ (fracLaplacianSymbol s k : ℂ)) ωN :=
      (summableCircleMultiplier_const _ 1).add (integrable_const 1)
        (((memLp_cosMode n2 2).integrable one_le_two).smul _)
        ((summableCircleMultiplier_cosMode _ hn2_pos.ne').smul ((N : ℝ))⁻¹)
    have hL_ωN (s : ℝ) (hs : s ≠ 0) :
        circleFracLaplacian s ωN = (((N : ℝ))⁻¹ * fracLaplacianSymbol s n2) • cosMode n2 := by
      rw [circleFracLaplacian_def, circleMultiplier_add_of_summable (integrable_const 1)
        (((memLp_cosMode n2 2).integrable one_le_two).smul _)
        (summableCircleMultiplier_const _ 1)
        ((summableCircleMultiplier_cosMode _ hn2_pos.ne').smul ((N : ℝ))⁻¹),
        ← circleFracLaplacian_def, circleFracLaplacian_const_of_ne_zero hs, zero_add,
        circleMultiplier_smul_of_summable ((N : ℝ))⁻¹
          (summableCircleMultiplier_cosMode _ hn2_pos.ne'),
        ← circleFracLaplacian_def, circleFracLaplacian_cosMode s hn2_pos.ne']
      ext x; simp [mul_assoc]
    have hcos_n2 := lpNorm_cosMode_two hn2_pos.ne'
    rcases hbd ωN (mem_univ _) hω_top (hsum_ωN 1).memCircleMultiplierDomain
      (hsum_ωN 2).memCircleMultiplierDomain with ⟨_, hgn⟩
    have hNR_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hn2_cast : (n2 : ℝ) = (N : ℝ) ^ 2 := by simp [n2]
    have hL2_norm : lpNorm (circleFracLaplacian 2 ωN) 2 volume =
        (4 * Real.pi ^ 2 * (N : ℝ) ^ 3) * (Real.sqrt 2)⁻¹ := by
      rw [hL_ωN 2 two_ne_zero, lpNorm_const_smul, hcos_n2, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hNR_pos.le) (fracLaplacianSymbol_nonneg 2 n2)),
        fracLaplacianSymbol_apply, abs_of_pos (Int.cast_pos.mpr hn2_pos), hn2_cast, Real.rpow_two]
      field_simp [hNR_pos.ne']; ring
    have hL1_norm : lpNorm (circleFracLaplacian 1 ωN) 2 volume =
        (2 * Real.pi * (N : ℝ)) * (Real.sqrt 2)⁻¹ := by
      rw [hL_ωN 1 one_ne_zero, lpNorm_const_smul, hcos_n2, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hNR_pos.le) (fracLaplacianSymbol_nonneg 1 n2)),
        fracLaplacianSymbol_apply, abs_of_pos (Int.cast_pos.mpr hn2_pos), hn2_cast, Real.rpow_one]
      field_simp [hNR_pos.ne']
    rw [hL2_norm, hL1_norm, show (1 : ℝ) - 2 / 1 = -1 by norm_num,
      show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_neg_one, Real.rpow_two] at hgn
    have hinv_le : (lpNorm ωN ∞ volume)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hω_top_ge
    calc (4 * Real.pi ^ 2 * (N : ℝ) ^ 3) * (Real.sqrt 2)⁻¹
        ≤ C * (lpNorm ωN ∞ volume)⁻¹ * ((2 * Real.pi * (N : ℝ) * (Real.sqrt 2)⁻¹) ^ 2) := hgn
      _ ≤ C * 1 * ((2 * Real.pi * (N : ℝ) * (Real.sqrt 2)⁻¹) ^ 2) := by gcongr
      _ = C * (2 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
          rw [mul_one, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]; ring
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (C * Real.sqrt 2)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((by positivity : 0 < C * Real.sqrt 2).trans hN_gt)
  have hNR_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlt : C * (2 * Real.pi ^ 2 * (N : ℝ) ^ 2) <
      (4 * Real.pi ^ 2 * (N : ℝ) ^ 3) * (Real.sqrt 2)⁻¹ := by
    have h1 : C < 2 * (N : ℝ) * (Real.sqrt 2)⁻¹ := by
      rw [show 2 * (N : ℝ) * (Real.sqrt 2)⁻¹ = 2 * (N : ℝ) / Real.sqrt 2 by ring,
        lt_div_iff₀ (by positivity)]; linarith
    have hfac : 0 < 2 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by positivity
    calc C * (2 * Real.pi ^ 2 * (N : ℝ) ^ 2)
        < (2 * (N : ℝ) * (Real.sqrt 2)⁻¹) * (2 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by gcongr
      _ = (4 * Real.pi ^ 2 * (N : ℝ) ^ 3) * (Real.sqrt 2)⁻¹ := by ring
  exact hlt.not_ge (hcontra N hN_pos)

/-! ### Hardy–Littlewood–Sobolev Critical Periodic Sobolev Embedding and Obstruction -/

/-- Global Hardy–Littlewood–Sobolev critical periodic fractional Sobolev statement on `Set.univ`. -/
def HardyLittlewoodPeriodicSobolevStatement : Prop := PeriodicFractionalSobolevEmbedding Set.univ

/-- Definitional equality for `HardyLittlewoodPeriodicSobolevStatement`. -/
lemma hardyLittlewoodPeriodicSobolevStatement_def :
    HardyLittlewoodPeriodicSobolevStatement = PeriodicFractionalSobolevEmbedding Set.univ := rfl

/-- Unfolding characterization of `HardyLittlewoodPeriodicSobolevStatement`. -/
@[simp, grind =] lemma hardyLittlewoodPeriodicSobolevStatement_iff :
    HardyLittlewoodPeriodicSobolevStatement ↔ PeriodicFractionalSobolevEmbedding Set.univ :=
  Iff.rfl

/-- Restriction of `HardyLittlewoodPeriodicSobolevStatement` to any profile class $\mathcal{F}$. -/
theorem HardyLittlewoodPeriodicSobolevStatement.periodicFractionalSobolevEmbedding
    (hSob : HardyLittlewoodPeriodicSobolevStatement) (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicFractionalSobolevEmbedding ℱ :=
  (hardyLittlewoodPeriodicSobolevStatement_iff.mp hSob).mono (subset_univ ℱ)

/-- Nonzero-order critical periodic fractional Sobolev embedding ($s > 0$, $q \ge 2$) without a
zero-mean hypothesis: under `HardyLittlewoodPeriodicSobolevStatement`,
$\|\Lambda_h^s g\|_{L^q(\mathbb{T})} \le C\,\|\Lambda_h^{s + 1/2 - 1/q} g\|_{L^2(\mathbb{T})}$ for
every $g \in \mathcal{D}(\Lambda_h^s) \cap \mathcal{D}(\Lambda_h^{s + 1/2 - 1/q})$. -/
theorem HardyLittlewoodPeriodicSobolevStatement.exists_fracLaplacian_bound
    (hSob : HardyLittlewoodPeriodicSobolevStatement) {s q : ℝ} (hs : 0 < s) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : UnitAddCircle → ℝ,
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol (s + (1 / 2 - 1 / q)) k : ℂ)) g →
      MemLp (circleFracLaplacian s g) (ENNReal.ofReal q) (volume : Measure UnitAddCircle) ∧
        lpNorm (circleFracLaplacian s g) (ENNReal.ofReal q) (volume : Measure UnitAddCircle) ≤
          C * lpNorm (circleFracLaplacian (s + (1 / 2 - 1 / q)) g) 2
            (volume : Measure UnitAddCircle) := by
  have hAt := (periodicFractionalSobolevEmbedding_iff Set.univ).mp
    (hardyLittlewoodPeriodicSobolevStatement_iff.mp hSob) q hq
  rcases (periodicFractionalSobolevEmbeddingAt_iff Set.univ q).mp hAt with ⟨C, hC, hbd⟩
  have h12_nonneg : 0 ≤ 1 / 2 - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hq)
  have hs12_pos : 0 < s + (1 / 2 - 1 / q) := by linarith
  refine ⟨C, hC, fun g hdom1 hdom12 ↦ ?_⟩
  have hmean := integral_circleFracLaplacian_eq_zero_of_ne_zero hs.ne' g
  have hmem2 : MemLp (circleFracLaplacian s g) 2 volume := by
    rw [circleFracLaplacian_def]; exact memLp_circleMultiplier_two _ _
  have hdom_comp := memCircleMultiplierDomain_fracLaplacian_comp hs.ne' hs12_pos.ne' hdom1 hdom12
  rcases hbd (circleFracLaplacian s g) (mem_univ _) hmean hmem2 hdom_comp with ⟨hmq, hnorm⟩
  rw [lpNorm_circleFracLaplacian_comp_two_eq hs.ne' hs12_pos.ne' hdom1 hdom12] at hnorm
  exact ⟨hmq, hnorm⟩

/-- Unconditional endpoint $q = 2$ of `PeriodicFractionalSobolevEmbeddingAt` on `Set.univ`. -/
theorem periodicFractionalSobolevEmbeddingAt_univ_two :
    PeriodicFractionalSobolevEmbeddingAt Set.univ 2 := by
  rw [periodicFractionalSobolevEmbeddingAt_iff]; refine ⟨1, one_pos, fun f _ _ hf2 _ ↦ ?_⟩
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, show (1 : ℝ) / 2 - 1 / 2 = 0 by ring,
    one_mul, lpNorm_circleFracLaplacian_zero_two hf2]; exact ⟨hf2, le_rfl⟩

/-- Unconditional critical periodic fractional Sobolev embedding on `cosModeSpan` for $q \ge 2$. -/
theorem periodicFractionalSobolevEmbedding_cosModeSpan :
    PeriodicFractionalSobolevEmbedding cosModeSpan := by
  rw [periodicFractionalSobolevEmbedding_iff]; intro q hq
  have h12_nonneg : 0 ≤ 1 / 2 - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hq)
  rw [periodicFractionalSobolevEmbeddingAt_iff]; refine ⟨Real.sqrt 2, by positivity, ?_⟩
  rintro f ⟨c, rfl⟩ _ _ _
  refine ⟨(memLp_cosMode 1 (ENNReal.ofReal q)).const_smul c, ?_⟩
  rw [circleFracLaplacian_smul_cosMode (1 / 2 - 1 / q) c one_ne_zero, lpNorm_const_smul,
    lpNorm_const_smul, lpNorm_cosMode_two one_ne_zero]
  simp only [coe_nnNorm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (fracLaplacianSymbol_nonneg _ 1)]
  have hsym_ge_one : 1 ≤ fracLaplacianSymbol (1 / 2 - 1 / q) 1 := by
    simp only [fracLaplacianSymbol_apply, Int.cast_one, abs_one, mul_one]
    exact Real.one_le_rpow (by linarith [Real.two_le_pi]) h12_nonneg
  calc |c| * lpNorm (cosMode 1) (ENNReal.ofReal q) volume
      ≤ |c| * 1 := mul_le_mul_of_nonneg_left (lpNorm_cosMode_le_one 1 _) (abs_nonneg c)
    _ = Real.sqrt 2 * (|c| * 1 * (Real.sqrt 2)⁻¹) := by field_simp
    _ ≤ Real.sqrt 2 * (|c| * fracLaplacianSymbol (1 / 2 - 1 / q) 1 * (Real.sqrt 2)⁻¹) := by
          gcongr

private lemma half_le_lpNorm_cosMode_one {n : ℤ} (hn : n ≠ 0) :
    (1 : ℝ) / 2 ≤ lpNorm (cosMode n) 1 volume := by
  rw [lpNorm_one_eq_integral_norm (continuous_cosMode n).aestronglyMeasurable,
    show (1 : ℝ) / 2 = ∫ x : UnitAddCircle, ‖cosMode n x‖ ^ 2 by
      have h := lpNorm_cosMode_two_sq hn
      rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        (continuous_cosMode n).aestronglyMeasurable, ENNReal.toReal_ofNat,
        ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        inv_mul_cancel₀ two_ne_zero, Real.rpow_one] at h
      simpa [Real.rpow_two] using h.symm]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
    ((memLp_cosMode n 1).integrable le_rfl).norm (Eventually.of_forall fun x ↦ ?_)
  have hb : ‖cosMode n x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using abs_cosMode_le_one n x
  nlinarith [norm_nonneg (cosMode n x)]

/-- Sub-$L^2$ exponent obstruction ($q = 1$): `PeriodicFractionalSobolevEmbeddingAt` fails on
`Set.univ` at $q = 1$. -/
theorem not_periodicFractionalSobolevEmbeddingAt_univ_one :
    ¬ PeriodicFractionalSobolevEmbeddingAt Set.univ 1 := by
  rw [periodicFractionalSobolevEmbeddingAt_iff]; rintro ⟨C, hC, hbd⟩
  have hcontra (N : ℕ) (hN : 0 < N) :
      (1 : ℝ) / 2 ≤ C * ((2 * Real.pi * (N : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹) := by
    let n : ℤ := N
    have hn_pos : 0 < n := Int.natCast_pos.mpr hN
    have hdom := (summableCircleMultiplier_cosMode
      (fun k ↦ (fracLaplacianSymbol (1 / 2 - 1 / (1 : ℝ)) k : ℂ)) hn_pos.ne'
        |>.memCircleMultiplierDomain)
    rcases hbd (cosMode n) (mem_univ _) (integral_cosMode_eq_zero hn_pos.ne')
      (memLp_cosMode n 2) hdom with ⟨_, hle⟩
    rw [show ENNReal.ofReal 1 = (1 : ℝ≥0∞) by norm_num,
      show (1 : ℝ) / 2 - 1 / (1 : ℝ) = -(1 / 2 : ℝ) by ring] at hle
    have hL_norm : lpNorm (circleFracLaplacian (-(1 / 2 : ℝ)) (cosMode n)) 2 volume =
        (2 * Real.pi * (N : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹ := by
      rw [show circleFracLaplacian (-(1 / 2 : ℝ)) (cosMode n) =
        fracLaplacianSymbol (-(1 / 2 : ℝ)) n • cosMode n from
          circleFracLaplacian_cosMode _ hn_pos.ne', lpNorm_const_smul,
        lpNorm_cosMode_two hn_pos.ne', coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (fracLaplacianSymbol_nonneg _ n), fracLaplacianSymbol_apply,
        abs_of_pos (Int.cast_pos.mpr hn_pos)]; rfl
    exact (half_le_lpNorm_cosMode_one hn_pos.ne').trans (hle.trans_eq (by rw [hL_norm]))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * C) ^ 2)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((by positivity : 0 < (2 * C) ^ 2).trans hN_gt)
  have hle := hcontra N hN_pos
  have hNR_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hpiN_gt : (2 * C) ^ 2 < 2 * Real.pi * (N : ℝ) * 2 := by nlinarith [Real.two_le_pi]
  rw [show (2 * Real.pi * (N : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹ =
      (Real.sqrt (2 * Real.pi * (N : ℝ) * 2))⁻¹ by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← mul_inv,
      ← Real.sqrt_mul (by positivity)]] at hle
  have hsqrt_gt : 2 * C < Real.sqrt (2 * Real.pi * (N : ℝ) * 2) :=
    (Real.lt_sqrt (by positivity)).mpr hpiN_gt
  have hlt : C * (Real.sqrt (2 * Real.pi * (N : ℝ) * 2))⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith
  exact hlt.not_ge hle

end FractionalPrimitiveEquations

end HarmonicBounds
