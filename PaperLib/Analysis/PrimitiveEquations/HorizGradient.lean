module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicGradient

/-!
# Cao–Titi Stage 3b: Uniform-in-`T` Horizontal Gradient and Full `H¹` / `L²(0, T; H²)` Bounds

This module completes **Cao–Titi Stage 3**: testing the primitive equations momentum system against
`-Δ_h v`, integrating the barotropic convection by parts horizontally (using 2D divergence-freeness
of `v̄`), bounding the baroclinic convection directly by `integral_periodicBox_trilinear_le` with
Stage 2, and bounding the vertical convection `w ∂_z v` via `integral_periodicBox_vertAdvect_le`
with Stage 3a (`peLocalSol_vertDeriv_bound`). Combining Stages 3a and 3b yields the uniform-in-`T`
`H¹` and `L²(0, T; H²)` a priori estimate `peLocalSol_h1_bound`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

@[expose] public section

noncomputable section

section Stage3b

/-- Horizontal wavenumber squared `ξ₀² + ξ₁²`. -/
private def horizFreqSq (L₁ L₂ h : ℝ) (k : Mode3) : ℝ :=
  modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2

private lemma horizFreqSq_nonneg (L₁ L₂ h : ℝ) (k : Mode3) : 0 ≤ horizFreqSq L₁ L₂ h k :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma horizFreqSq_add_vert (L₁ L₂ h : ℝ) (k : Mode3) :
    horizFreqSq L₁ L₂ h k + modeFreq L₁ L₂ h k 2 ^ 2 = modeFreqSq L₁ L₂ h k := by
  simp only [horizFreqSq, modeFreqSq_def, Fin.sum_univ_three]

private lemma modeFreqSq_le_modeWeight_three (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k := by
  have hmf := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
  have h1 : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k := by
    rw [modeWeight_def, pow_one]; linarith
  have h13 : modeWeight L₁ L₂ h 1 k ≤ modeWeight L₁ L₂ h 3 k := by
    rw [modeWeight_def, modeWeight_def]
    exact pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 3)
  exact h1.trans h13

private lemma modeFreqSq_sq_le_modeWeight_four (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 4 k := by
  have hmf := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
  have h2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
    rw [modeWeight_def]; nlinarith
  have h24 : modeWeight L₁ L₂ h 2 k ≤ modeWeight L₁ L₂ h 4 k := by
    rw [modeWeight_def, modeWeight_def]
    exact pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)
  exact h2.trans h24

/-- Pointwise Stage 3b differential inequality for
`-2 ∑_i ∑'_k (ξ₀² + ξ₁²) Re(convect_i · conj(a_i))`. -/
private lemma peStage3b_step {ν₁ ν₂ ν₃ L₁ L₂ h M₆ C₃a : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hC₃a : 0 ≤ C₃a)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_even : ∀ j k, a j (modeVertReflect k) = a j k)
    (ha4 : ∀ j, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (hM6 : ∀ j : Fin 2,
      ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (modeBaroclinic (a j)) x ^ 6 ≤ M₆)
    (hZ_le : (∑ j : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2) ≤ C₃a) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let η : ℝ := νmin / 48
    let vol : ℝ := boxVolume L₁ L₂ h
    let KA : ℝ := (2 * h * vol) * (L₂⁻¹ + 2)
    let KA2 : ℝ := 2 * (2 * h * vol) ^ 2 * C₃a * (L₂⁻¹ ^ 2 + 4)
    let Cc : ℝ := 16 * ((L₁⁻¹ + L₂⁻¹) ^ 2 + η +
      27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * η ^ 3))
    let Cg : ℝ := 16 * ((1 + 2 / η) * (L₁ * L₂))
    let Cz : ℝ := 16 * ((L₁⁻¹ / (2 * η)) * KA + (27 / (8 * η ^ 3)) * KA2)
    let H : ℝ := ∑ j : Fin 2, ∑' k : Mode3, horizFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let Dh : ℝ := ∑ j : Fin 2, ∑' k : Mode3,
      horizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let Z : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2
    let Dz : ℝ := ∑ j : Fin 2, ∑' k : Mode3,
      modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    2 * (-∑ i : Fin 2, ∑' k : Mode3, horizFreqSq L₁ L₂ h k *
        (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
          starRingEnd ℂ (a i k)).re) ≤
      νmin * Dh + (Cc + Cg * G1 + Cz * (Z + Dz)) * H := by
  intro νmin η vol KA KA2 Cc Cg Cz H Dh Z Dz G1
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hvol : 0 < vol := boxVolume_pos hL₁ hL₂ hh
  have hvol_nn : 0 ≤ vol := hvol.le
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (horizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _)
  have hDh_nn : 0 ≤ Dh := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (horizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k)) (sq_nonneg _)
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDz_nn : 0 ≤ Dz := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _)
  have hG1_nn : 0 ≤ G1 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)
  have ha3 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
  have hw_herm := baroclinicCoeff_herm (L₁ := L₁) (L₂ := L₂) (h := h) ha_herm
  have hw3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖w k‖ ^ 2 :=
    baroclinic_h3_le_h4 hh ha4
  have hw2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖w k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) hw3
  let dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (a j))
  let d2V : Fin 2 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r s ↦ fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r (a j)))
  let Wf : EuclideanSpace ℝ (Fin 3) → ℝ := fourierEval L₁ L₂ h w
  let dWf : EuclideanSpace ℝ (Fin 3) → ℝ := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 w)
  let d0dWf : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 2 w))
  have hdV_p : ∀ j : Fin 2, ∀ r : Fin 3, Continuous (dV j r) ∧ IsBoxPeriodic L₁ L₂ h (dV j r) :=
    fun j r ↦
      have hp := fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm r (ha_herm j))
        (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j))
      ⟨hp.2.1, hp.2.2.1⟩
  have hd2V_c : ∀ j : Fin 2, ∀ r s : Fin 3, Continuous (d2V j r s) := fun j r s ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm s (fourierDerivCoeff_herm r (ha_herm j)))
      (summable_modeWeight_fourierDerivCoeff (s := 2) s
        (summable_modeWeight_fourierDerivCoeff (s := 3) r (ha4 j)))).2.1
  have hdVd : ∀ j : Fin 2, ∀ r s : Fin 3, ∀ x t,
      HasDerivAt (fun u ↦ dV j r (replaceCoord x s u)) (d2V j r s (replaceCoord x s t)) t :=
    fun j r s x t ↦ hasDerivAt_fourierEval_axis s
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j)))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) s
          (summable_modeWeight_fourierDerivCoeff (s := 3) r (ha4 j)))) x t
  have hd2_comm : ∀ j : Fin 2, ∀ r s : Fin 3, d2V j r s = d2V j s r := fun j r s ↦ by
    ext x
    have hc : fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r (a j)) =
        fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h s (a j)) := by
      ext k; simp only [fourierDerivCoeff_def]; ring
    simp only [d2V, hc]
  have hW_c : Continuous Wf := (fourierEval_props hL₁ hL₂ hh le_rfl hw_herm hw2).2.1
  have hdW_c : Continuous dWf :=
    (fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm 2 hw_herm)
      (summable_modeWeight_fourierDerivCoeff (s := 2) 2 hw3)).2.1
  have hdw_eq : fourierDerivCoeff L₁ L₂ h 2 w =
      -(fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) := by
    ext k
    simp only [Pi.neg_apply, Pi.add_apply, fourierDerivCoeff_def, w]
    by_cases hk2 : k 2 = 0
    · have hξ2 : modeFreq L₁ L₂ h k 2 = 0 := by rw [modeFreq_two, hk2]; simp
      have h0 := hdiv k hk2
      rw [hξ2]; simp only [Complex.ofReal_zero, mul_zero, zero_mul]
      linear_combination Complex.I * h0
    · have hξ2 : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
        rw [modeFreq_two]
        exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne')
      rw [baroclinicCoeff_def]
      simp only [hk2, ↓reduceIte]
      field_simp [hξ2]
  have hd0dw_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
      ‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 2 w) k‖ ^ 2 := by
    have h0 := summable_modeWeight_fourierDerivCoeff (s := 2) 0
      (summable_modeWeight_fourierDerivCoeff (s := 3) 0 (ha4 0))
    have h1 := summable_modeWeight_fourierDerivCoeff (s := 2) 0
      (summable_modeWeight_fourierDerivCoeff (s := 3) 1 (ha4 1))
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (modeWeight_pos 2 _).le (sq_nonneg _))
      (fun k ↦ ?_) ((h0.add h1).mul_left 2)
    have hpt : fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 2 w) k =
        -(fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) k +
          fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)) k) := by
      have h := congrFun hdw_eq k
      simp only [fourierDerivCoeff_def, Pi.neg_apply, Pi.add_apply] at h ⊢
      rw [h]; ring
    rw [hpt, norm_neg]
    have htri : ‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) k +
        fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)) k‖ ^ 2 ≤
        2 * (‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) k‖ ^ 2 +
          ‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)) k‖ ^ 2) := by
      have hna := norm_add_le
        (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) k)
        (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)) k)
      have hsq : (‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) k‖ +
          ‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)) k‖) ^ 2 ≤
          2 * (‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) k‖ ^ 2 +
            ‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)) k‖ ^ 2) := by
        nlinarith [sq_nonneg
          (‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) k‖ -
           ‖fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1)) k‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hna 2).trans hsq
    have hmul := mul_le_mul_of_nonneg_left htri
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    linarith
  have hd0dW_c : Continuous d0dWf :=
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm 0 (fourierDerivCoeff_herm 2 hw_herm)) hd0dw_h2).2.1
  have hdm_sq_comp : ∀ j : Fin 2, ∀ m : Fin 2,
      ∫ x in periodicBox L₁ L₂ h, dV j m.castSucc x ^ 2 ≤
        vol * ∑' k : Mode3, horizFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 := fun j m ↦ by
    rw [setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh m.castSucc (ha_herm j) (ha3 j)]
    refine mul_le_mul_of_nonneg_left ?_ hvol_nn
    have hsH : Summable fun k : Mode3 ↦ horizFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (horizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (by
          have h1 : horizFreqSq L₁ L₂ h k ≤ modeFreqSq L₁ L₂ h k := by
            linarith [horizFreqSq_add_vert L₁ L₂ h k, sq_nonneg (modeFreq L₁ L₂ h k 2)]
          exact h1.trans (modeFreqSq_le_modeWeight_three L₁ L₂ h k)) (sq_nonneg _)) (ha3 j)
    have hmf_le : ∀ k : Mode3, modeFreq L₁ L₂ h k m.castSucc ^ 2 ≤ horizFreqSq L₁ L₂ h k :=
      fun k ↦ by
        match m with
        | 0 =>
          simp only [horizFreqSq, Fin.castSucc_zero]
          linarith [sq_nonneg (modeFreq L₁ L₂ h k 1)]
        | 1 =>
          simp only [horizFreqSq, Fin.castSucc_one]
          linarith [sq_nonneg (modeFreq L₁ L₂ h k 0)]
    have hsm : Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k m.castSucc ^ 2 * ‖a j k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hmf_le k) (sq_nonneg _)) hsH
    exact hsm.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hmf_le k) (sq_nonneg _)) hsH
  have hdm_sq_le : ∀ j : Fin 2, ∀ m : Fin 2,
      ∫ x in periodicBox L₁ L₂ h, dV j m.castSucc x ^ 2 ≤ vol * H := fun j m ↦
    (hdm_sq_comp j m).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i : Fin 2 ↦ ∑' k, horizFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2)
      (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (horizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _))
      (Finset.mem_univ j)) hvol_nn)
  have hd2m_sq_sum_comp : ∀ j : Fin 2, ∀ m : Fin 2,
      (∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc 0 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc 1 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc 2 x ^ 2) ≤
        vol * ∑' k : Mode3, horizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
    fun j m ↦ by
      have h0 := setIntegral_periodicBox_fourierDerivCoeff2_sq hL₁ hL₂ hh 0 m.castSucc
        (ha_herm j) (ha4 j)
      have h1 := setIntegral_periodicBox_fourierDerivCoeff2_sq hL₁ hL₂ hh 1 m.castSucc
        (ha_herm j) (ha4 j)
      have h2 := setIntegral_periodicBox_fourierDerivCoeff2_sq hL₁ hL₂ hh 2 m.castSucc
        (ha_herm j) (ha4 j)
      have hs : ∀ s : Fin 3, Summable fun k : Mode3 ↦
          modeFreq L₁ L₂ h k s ^ 2 * modeFreq L₁ L₂ h k m.castSucc ^ 2 * ‖a j k‖ ^ 2 := fun s ↦ by
        have h := summable_modeWeight_mono (by decide : 0 ≤ 2)
          (summable_modeWeight_fourierDerivCoeff (s := 2) s
            (summable_modeWeight_fourierDerivCoeff (s := 3) m.castSucc (ha4 j)))
        refine h.congr fun k ↦ ?_
        simp only [modeWeight_def, pow_zero, one_mul, fourierDerivCoeff_def, norm_mul,
          Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [h0, h1, h2, ← mul_add, ← mul_add, ← (hs 0).tsum_add (hs 1),
        ← ((hs 0).add (hs 1)).tsum_add (hs 2)]
      refine mul_le_mul_of_nonneg_left ?_ hvol_nn
      have hsDh : Summable fun k : Mode3 ↦
          horizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (horizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k))
            (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (by
            have h1 : horizFreqSq L₁ L₂ h k ≤ modeFreqSq L₁ L₂ h k := by
              linarith [horizFreqSq_add_vert L₁ L₂ h k, sq_nonneg (modeFreq L₁ L₂ h k 2)]
            have h2 : horizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k ≤ modeFreqSq L₁ L₂ h k ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_right h1 (modeFreqSq_nonneg k)
            exact h2.trans (modeFreqSq_sq_le_modeWeight_four L₁ L₂ h k)) (sq_nonneg _)) (ha4 j)
      exact (((hs 0).add (hs 1)).add (hs 2)).tsum_le_tsum (fun k ↦ by
        have hm_le : modeFreq L₁ L₂ h k m.castSucc ^ 2 ≤ horizFreqSq L₁ L₂ h k := by
          match m with
          | 0 =>
            simp only [horizFreqSq, Fin.castSucc_zero]
            linarith [sq_nonneg (modeFreq L₁ L₂ h k 1)]
          | 1 =>
            simp only [horizFreqSq, Fin.castSucc_one]
            linarith [sq_nonneg (modeFreq L₁ L₂ h k 0)]
        have hrew : modeFreq L₁ L₂ h k 0 ^ 2 * modeFreq L₁ L₂ h k m.castSucc ^ 2 * ‖a j k‖ ^ 2 +
            modeFreq L₁ L₂ h k 1 ^ 2 * modeFreq L₁ L₂ h k m.castSucc ^ 2 * ‖a j k‖ ^ 2 +
            modeFreq L₁ L₂ h k 2 ^ 2 * modeFreq L₁ L₂ h k m.castSucc ^ 2 * ‖a j k‖ ^ 2 =
            modeFreq L₁ L₂ h k m.castSucc ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 := by
          rw [modeFreqSq_def, Fin.sum_univ_three]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm_le (modeFreqSq_nonneg k)) (sq_nonneg _)) hsDh
  have hd2m_sq_sum_le : ∀ j : Fin 2, ∀ m : Fin 2,
      (∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc 0 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc 1 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc 2 x ^ 2) ≤ vol * Dh := fun j m ↦
    (hd2m_sq_sum_comp j m).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i : Fin 2 ↦ ∑' k, horizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2)
      (fun _ _ ↦ tsum_nonneg fun k ↦
        mul_nonneg (mul_nonneg (horizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k)) (sq_nonneg _))
      (Finset.mem_univ j)) hvol_nn)
  have hd2m_sq_le : ∀ j : Fin 2, ∀ m : Fin 2, ∀ s : Fin 3,
      ∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc s x ^ 2 ≤ vol * Dh := fun j m s ↦ by
    have hsum := hd2m_sq_sum_le j m
    have hnn : ∀ s' : Fin 3, 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V j m.castSucc s' x ^ 2 :=
      fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    match s with
    | 0 => linarith [hnn 1, hnn 2]
    | 1 => linarith [hnn 0, hnn 2]
    | 2 => linarith [hnn 0, hnn 1]
  have hdz_sq_le : ∀ j : Fin 2, ∫ x in periodicBox L₁ L₂ h, dV j 2 x ^ 2 ≤ vol * Z := fun j ↦ by
    rw [setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh 2 (ha_herm j) (ha3 j)]
    refine mul_le_mul_of_nonneg_left ?_ hvol_nn
    exact Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a i k‖ ^ 2)
      (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
  have hd1z_sq_le : ∀ j : Fin 2, ∫ x in periodicBox L₁ L₂ h, d2V j 2 1 x ^ 2 ≤ vol * Dz :=
    fun j ↦ by
      rw [setIntegral_periodicBox_fourierDerivCoeff2_sq hL₁ hL₂ hh 1 2 (ha_herm j) (ha4 j)]
      refine mul_le_mul_of_nonneg_left ?_ hvol_nn
      have hsDz : Summable fun k : Mode3 ↦
          modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (by
            have h1 : modeFreq L₁ L₂ h k 2 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
              rw [modeFreqSq_def, Fin.sum_univ_three]
              linarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1)]
            have h2 : modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k ≤
                modeFreqSq L₁ L₂ h k ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_right h1
                (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
              rwa [← sq] at hmul
            exact h2.trans (modeFreqSq_sq_le_modeWeight_four L₁ L₂ h k)) (sq_nonneg _)) (ha4 j)
      have hs1 : Summable fun k : Mode3 ↦
          modeFreq L₁ L₂ h k 1 ^ 2 * modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2 :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (fun k ↦ by
            have h1 : modeFreq L₁ L₂ h k 1 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
              rw [modeFreqSq_def, Fin.sum_univ_three]
              linarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 2)]
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (sq_nonneg (modeFreq L₁ L₂ h k 2))) (sq_nonneg ‖a j k‖)
            linarith) hsDz
      have hle1 : ∑' k, modeFreq L₁ L₂ h k 1 ^ 2 * modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2 ≤
          ∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
        hs1.tsum_le_tsum (fun k ↦ by
          have h1 : modeFreq L₁ L₂ h k 1 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
            rw [modeFreqSq_def, Fin.sum_univ_three]
            linarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 2)]
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (sq_nonneg (modeFreq L₁ L₂ h k 2))) (sq_nonneg ‖a j k‖)
          linarith) hsDz
      exact hle1.trans (Finset.single_le_sum
        (f := fun i : Fin 2 ↦ ∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun k ↦
          mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (Finset.mem_univ j))
  have hpair_le : ∀ i : Fin 2, ∀ r : Fin 2,
      boxVolume L₁ L₂ h * (-∑' k : Mode3, modeFreq L₁ L₂ h k r.castSucc ^ 2 *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re) ≤
      6 * η * (vol * Dh) +
      (2 * ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / η) * (L₁ * L₂ * G1)) +
       2 * (η + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * η ^ 3)) +
       2 * ((L₁⁻¹ / (2 * η)) * KA + (27 / (8 * η ^ 3)) * KA2) * (Z + Dz)) * (vol * H) := by
    intro i r
    rw [boxVolume_mul_neg_tsum_modeFreq_sq_convect hL₁ hL₂ hh ha_herm ha4 i r.castSucc]
    let vbF : Fin 2 → Mode3 → ℂ := fun m k ↦ if k 2 = 0 then a m k else 0
    let vt : Fin 2 → Mode3 → ℂ := fun m ↦ modeBaroclinic (a m)
    have hvbF_herm : ∀ m k, vbF m (-k) = starRingEnd ℂ (vbF m k) := fun m k ↦ by
      simp only [vbF, Pi.neg_apply, neg_eq_zero]
      split_ifs
      · exact ha_herm m k
      · simp
    have hvbF3 : ∀ m, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖vbF m k‖ ^ 2 := fun m ↦
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (modeWeight_pos 3 _).le (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_left (by
          dsimp only [vbF]; split_ifs <;> simp) (modeWeight_pos 3 k).le) (ha3 m)
    have hvbF2 : ∀ m, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖vbF m k‖ ^ 2 :=
      fun m ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hvbF3 m)
    have hvt2 : ∀ m, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖vt m k‖ ^ 2 :=
      fun m ↦ summable_modeWeight_modeBaroclinic (ha2 m)
    have hsplit_a : ∀ m, a m = vbF m + vt m := fun m ↦ by
      ext k; simp only [vbF, vt, Pi.add_apply, modeBaroclinic_apply]
      split_ifs <;> simp
    let Vb : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun m ↦ fourierEval L₁ L₂ h (vbF m)
    let dVb : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun m s ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h s.castSucc (vbF m))
    let Vt : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun m ↦ fourierEval L₁ L₂ h (vt m)
    have hVb_p : ∀ m, Continuous (Vb m) ∧ IsBoxPeriodic L₁ L₂ h (Vb m) := fun m ↦
      have hp := fourierEval_props hL₁ hL₂ hh le_rfl (hvbF_herm m) (hvbF2 m)
      ⟨hp.2.1, hp.2.2.1⟩
    have hdVb_c : ∀ m s, Continuous (dVb m s) := fun m s ↦
      (fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm s.castSucc (hvbF_herm m))
        (summable_modeWeight_fourierDerivCoeff (s := 2) s.castSucc (hvbF3 m))).2.1
    have hVt_c : ∀ m, Continuous (Vt m) := fun m ↦
      (fourierEval_props hL₁ hL₂ hh le_rfl (modeBaroclinic_herm (ha_herm m)) (hvt2 m)).2.1
    have hVbd : ∀ m (s : Fin 2) x t,
        HasDerivAt (fun u ↦ Vb m (replaceCoord x s.castSucc u))
          (dVb m s (replaceCoord x s.castSucc t)) t := fun m s x t ↦
      hasDerivAt_fourierEval_axis s.castSucc
        (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvbF2 m))
        (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
          (summable_modeWeight_fourierDerivCoeff (s := 2) s.castSucc (hvbF3 m))) x t
    have hsplit_int : ∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h (convect3DCoeff L₁ L₂ h a w (a i)) x * d2V i r.castSucc r.castSucc x =
        (∫ x in periodicBox L₁ L₂ h,
          (Vb 0 x * dV i 0 x + Vb 1 x * dV i 1 x) * d2V i r.castSucc r.castSucc x) +
        (∫ x in periodicBox L₁ L₂ h, Vt 0 x * dV i 0 x * d2V i r.castSucc r.castSucc x) +
        (∫ x in periodicBox L₁ L₂ h, Vt 1 x * dV i 1 x * d2V i r.castSucc r.castSucc x) +
        (∫ x in periodicBox L₁ L₂ h, Wf x * dV i 2 x * d2V i r.castSucc r.castSucc x) := by
      have hi1 : IntegrableOn (fun x ↦
            (Vb 0 x * dV i 0 x + Vb 1 x * dV i 1 x) * d2V i r.castSucc r.castSucc x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          ((((hVb_p 0).1.mul (hdV_p i 0).1).add ((hVb_p 1).1.mul (hdV_p i 1).1)).mul
            (hd2V_c i r.castSucc r.castSucc))
      have hi2 : IntegrableOn (fun x ↦ Vt 0 x * dV i 0 x * d2V i r.castSucc r.castSucc x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          (((hVt_c 0).mul (hdV_p i 0).1).mul (hd2V_c i r.castSucc r.castSucc))
      have hi3 : IntegrableOn (fun x ↦ Vt 1 x * dV i 1 x * d2V i r.castSucc r.castSucc x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          (((hVt_c 1).mul (hdV_p i 1).1).mul (hd2V_c i r.castSucc r.castSucc))
      have hi4 : IntegrableOn (fun x ↦ Wf x * dV i 2 x * d2V i r.castSucc r.castSucc x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          ((hW_c.mul (hdV_p i 2).1).mul (hd2V_c i r.castSucc r.castSucc))
      have hi12 : IntegrableOn (fun x ↦
            (Vb 0 x * dV i 0 x + Vb 1 x * dV i 1 x) * d2V i r.castSucc r.castSucc x +
              Vt 0 x * dV i 0 x * d2V i r.castSucc r.castSucc x)
          (periodicBox L₁ L₂ h) volume := hi1.add hi2
      have hi123 : IntegrableOn (fun x ↦
            ((Vb 0 x * dV i 0 x + Vb 1 x * dV i 1 x) * d2V i r.castSucc r.castSucc x +
              Vt 0 x * dV i 0 x * d2V i r.castSucc r.castSucc x) +
              Vt 1 x * dV i 1 x * d2V i r.castSucc r.castSucc x)
          (periodicBox L₁ L₂ h) volume := hi12.add hi3
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
      refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
      rw [fourierEval_convect3DCoeff hL₁ hL₂ hh ha_herm hw_herm (ha_herm i) ha2 hw2 (ha3 i) x]
      have h0 : fourierEval L₁ L₂ h (a 0) x = Vb 0 x + Vt 0 x := by
        conv_lhs => rw [hsplit_a 0]
        exact fourierEval_add (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvbF2 0))
          (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvt2 0)) x
      have h1 : fourierEval L₁ L₂ h (a 1) x = Vb 1 x + Vt 1 x := by
        conv_lhs => rw [hsplit_a 1]
        exact fourierEval_add (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvbF2 1))
          (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvt2 1)) x
      rw [h0, h1]; ring
    have hbaro_part : ∫ x in periodicBox L₁ L₂ h,
          (Vb 0 x * dV i 0 x + Vb 1 x * dV i 1 x) * d2V i r.castSucc r.castSucc x ≤
        2 * η * (vol * Dh) +
          2 * ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / η) * (L₁ * L₂ * G1)) * (vol * H) := by
      let Fb : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Vb 0 x * dV i 0 x + Vb 1 x * dV i 1 x
      let dFb : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
        (dVb 0 r x * dV i 0 x + Vb 0 x * d2V i 0 r.castSucc x) +
        (dVb 1 r x * dV i 1 x + Vb 1 x * d2V i 1 r.castSucc x)
      have hFb_c : Continuous Fb :=
        ((hVb_p 0).1.mul (hdV_p i 0).1).add ((hVb_p 1).1.mul (hdV_p i 1).1)
      have hdFb_c : Continuous dFb :=
        (((hdVb_c 0 r).mul (hdV_p i 0).1).add ((hVb_p 0).1.mul (hd2V_c i 0 r.castSucc))).add
          (((hdVb_c 1 r).mul (hdV_p i 1).1).add ((hVb_p 1).1.mul (hd2V_c i 1 r.castSucc)))
      have hFb_per : IsBoxPeriodic L₁ L₂ h Fb :=
        ⟨fun x ↦ by dsimp only [Fb]; rw [(hVb_p 0).2.1, (hdV_p i 0).2.1, (hVb_p 1).2.1,
              (hdV_p i 1).2.1],
          fun x ↦ by dsimp only [Fb]; rw [(hVb_p 0).2.2.1, (hdV_p i 0).2.2.1, (hVb_p 1).2.2.1,
              (hdV_p i 1).2.2.1],
          fun x ↦ by dsimp only [Fb]; rw [(hVb_p 0).2.2.2, (hdV_p i 0).2.2.2, (hVb_p 1).2.2.2,
              (hdV_p i 1).2.2.2]⟩
      have hibp := setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh r.castSucc
        (f := dV i r.castSucc) (f' := d2V i r.castSucc r.castSucc) (g := Fb) (g' := dFb)
        (hdV_p i r.castSucc).1 (hd2V_c i r.castSucc r.castSucc) hFb_c hdFb_c
        (hdV_p i r.castSucc).2 hFb_per (hdVd i r.castSucc r.castSucc)
        (fun x t ↦ ((hVbd 0 r x t).mul (hdVd i 0 r.castSucc x t)).add
          ((hVbd 1 r x t).mul (hdVd i 1 r.castSucc x t)))
      have hdiv2D : ∀ x, dVb 0 0 x + dVb 1 1 x = 0 := fun x ↦ by
        have hsum_c : fourierDerivCoeff L₁ L₂ h 0 (vbF 0) +
            fourierDerivCoeff L₁ L₂ h 1 (vbF 1) = 0 := by
          ext k
          simp only [Pi.add_apply, Pi.zero_apply, fourierDerivCoeff_def, vbF]
          by_cases hk2 : k 2 = 0
          · simp only [hk2, ↓reduceIte]
            linear_combination Complex.I * hdiv k hk2
          · simp [hk2]
        have hl0 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
          (summable_modeWeight_fourierDerivCoeff (s := 2) 0 (hvbF3 0))
        have hl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
          (summable_modeWeight_fourierDerivCoeff (s := 2) 1 (hvbF3 1))
        have h0 : fourierEval L₁ L₂ h (0 : Mode3 → ℂ) x = 0 := by simp [fourierEval_def]
        rw [← h0, ← hsum_c, fourierEval_add hl0 hl1 x]; rfl
      have hadv0 : ∫ x in periodicBox L₁ L₂ h,
          (Vb 0 x * d2V i 0 r.castSucc x + Vb 1 x * d2V i 1 r.castSucc x) *
            dV i r.castSucc x = 0 := by
        let U3 : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := ![Vb 0, Vb 1, fun _ ↦ 0]
        let dU3 : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := ![dVb 0 0, dVb 1 1, fun _ ↦ 0]
        have h0 := setIntegral_periodicBox_advect_mul_self_eq_zero hL₁ hL₂ hh
          (U := U3) (dU := dU3) (g := dV i r.castSucc) (dg := fun s ↦ d2V i r.castSucc s)
          (fun s ↦ match s with | 0 => (hVb_p 0).1 | 1 => (hVb_p 1).1 | 2 => continuous_const)
          (fun s ↦ match s with | 0 => hdVb_c 0 0 | 1 => hdVb_c 1 1 | 2 => continuous_const)
          (fun s ↦ by
            fin_cases s
            · exact (hVb_p 0).2
            · exact (hVb_p 1).2
            · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩)
          (hdV_p i r.castSucc).1 (fun s ↦ hd2V_c i r.castSucc s) (hdV_p i r.castSucc).2
          (fun s x t ↦ by
            fin_cases s
            · exact hVbd 0 0 x t
            · exact hVbd 1 1 x t
            · exact hasDerivAt_const t (0 : ℝ))
          (fun s x t ↦ hdVd i r.castSucc s x t)
          (fun x ↦ by
            simp only [Fin.sum_univ_three, dU3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, add_zero]
            exact hdiv2D x)
        refine h0.symm ▸ setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet
          fun x _ ↦ ?_
        simp only [Fin.sum_univ_three, U3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, add_zero]
        rw [hd2_comm i 0 r.castSucc, hd2_comm i 1 r.castSucc]
      have hterm_b : ∀ m : Fin 2,
          |∫ x in periodicBox L₁ L₂ h, dVb m r x * dV i m.castSucc x * dV i r.castSucc x| ≤
          η * (vol * Dh) + ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / η) * (L₁ * L₂ * G1)) * (vol * H) :=
        fun m ↦ by
          have hc_eq : fourierDerivCoeff L₁ L₂ h r.castSucc (vbF m) =
              barotropicZeroMean (fourierDerivCoeff L₁ L₂ h r.castSucc (a m)) := by
            ext k
            simp only [fourierDerivCoeff_def, vbF, barotropicZeroMean_apply]
            by_cases hk0 : k = 0
            · subst hk0; simp [modeFreq_def]
            · by_cases hk2 : k 2 = 0 <;> simp [hk0, hk2]
          let ahor : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ dVb m r (slabJoin y 0)
          have hahor_c : Continuous ahor :=
            (hdVb_c m r).comp
              (slabHomeomorph.continuous.comp (continuous_id.prodMk continuous_const))
          have hahor_eq : ∀ x, dVb m r x = ahor (slabHoriz x) := fun x ↦ by
            have hx : x = slabJoin (slabHoriz x) (x 2) := by
              ext j; fin_cases j <;> simp
            dsimp only [ahor, dVb]
            rw [hc_eq]
            conv_lhs => rw [hx]
            exact fourierEval_barotropicZeroMean_slabJoin (slabHoriz x) (x 2)
          have hahor_sq : ∫ y in periodicRect L₁ L₂, ahor y ^ 2 ≤ L₁ * L₂ * G1 := by
            have h1 : ∫ y in periodicRect L₁ L₂, ahor y ^ 2 =
                ∫ y in periodicRect L₁ L₂, fourierEval L₁ L₂ h
                  (barotropicZeroMean (fourierDerivCoeff L₁ L₂ h r.castSucc (a m)))
                  (slabJoin y 0) ^ 2 := by
              dsimp only [ahor, dVb]; rw [hc_eq]
            rw [h1]
            have h2 := setIntegral_periodicRect_barotropicZeroMean_sq_le hL₁ hL₂ hh
              (fourierDerivCoeff_herm r.castSucc (ha_herm m))
              (summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc (ha3 m))
            have hts : ∑' k : Mode3, ‖fourierDerivCoeff L₁ L₂ h r.castSucc (a m) k‖ ^ 2 ≤ G1 := by
              have hsm : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2 :=
                Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
                  (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_three L₁ L₂ h k)
                    (sq_nonneg _)) (ha3 m)
              have hsr : Summable fun k : Mode3 ↦
                  ‖fourierDerivCoeff L₁ L₂ h r.castSucc (a m) k‖ ^ 2 := by
                have h0 := summable_modeWeight_mono (by decide : 0 ≤ 2)
                  (summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc (ha3 m))
                simpa only [modeWeight_def, pow_zero, one_mul] using h0
              exact (hsr.tsum_le_tsum (fun k ↦ by
                rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                rw [modeFreqSq_def]
                exact Finset.single_le_sum (f := fun j : Fin 3 ↦ modeFreq L₁ L₂ h k j ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r.castSucc)) hsm).trans
                (Finset.single_le_sum
                  (f := fun j : Fin 2 ↦ ∑' k, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2)
                  (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
                  (Finset.mem_univ m))
            exact h2.trans (mul_le_mul_of_nonneg_left hts (by positivity))
          have habs : |∫ x in periodicBox L₁ L₂ h,
              dVb m r x * dV i m.castSucc x * dV i r.castSucc x| ≤
              ∫ x in periodicBox L₁ L₂ h,
                |ahor (slabHoriz x)| * |dV i m.castSucc x| * |dV i r.castSucc x| :=
            (abs_integral_le_integral_abs).trans_eq (setIntegral_congr_fun
              (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by
                rw [hahor_eq x, abs_mul, abs_mul])
          exact habs.trans (integral_periodicBox_barotropic_mul_mul_le (h := h) hL₁ hL₂ hη
            (mul_nonneg (by positivity) hG1_nn) (mul_nonneg hvol_nn hH_nn)
            (mul_nonneg hvol_nn hDh_nn) hahor_c
            (hdV_p i m.castSucc).1 (hd2V_c i m.castSucc 0) (hd2V_c i m.castSucc 1)
            (hdV_p i r.castSucc).1 (hd2V_c i r.castSucc 0) (hd2V_c i r.castSucc 1)
            (hdVd i m.castSucc 0) (hdVd i m.castSucc 1)
            (hdVd i r.castSucc 0) (hdVd i r.castSucc 1)
            hahor_sq (hdm_sq_le i m) (hd2m_sq_le i m 0) (hd2m_sq_le i m 1)
            (hdm_sq_le i r) (hd2m_sq_le i r 0) (hd2m_sq_le i r 1))
      have hswap : ∫ x in periodicBox L₁ L₂ h, Fb x * d2V i r.castSucc r.castSucc x =
          -∫ x in periodicBox L₁ L₂ h, dFb x * dV i r.castSucc x := by
        have h1 : (fun x ↦ d2V i r.castSucc r.castSucc x * Fb x) =
            fun x ↦ Fb x * d2V i r.castSucc r.castSucc x := by ext x; ring
        have h2 : (fun x ↦ dV i r.castSucc x * dFb x) =
            fun x ↦ dFb x * dV i r.castSucc x := by ext x; ring
        rw [h1, h2] at hibp; exact hibp
      have hsplit_b : ∫ x in periodicBox L₁ L₂ h, dFb x * dV i r.castSucc x =
          (∫ x in periodicBox L₁ L₂ h, dVb 0 r x * dV i 0 x * dV i r.castSucc x) +
          (∫ x in periodicBox L₁ L₂ h, dVb 1 r x * dV i 1 x * dV i r.castSucc x) := by
        have hi0 : IntegrableOn (fun x ↦
              (Vb 0 x * d2V i 0 r.castSucc x + Vb 1 x * d2V i 1 r.castSucc x) *
                dV i r.castSucc x) (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous
            ((((hVb_p 0).1.mul (hd2V_c i 0 r.castSucc)).add
              ((hVb_p 1).1.mul (hd2V_c i 1 r.castSucc))).mul (hdV_p i r.castSucc).1)
        have hi1 : IntegrableOn (fun x ↦ dVb 0 r x * dV i 0 x * dV i r.castSucc x)
            (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous
            (((hdVb_c 0 r).mul (hdV_p i 0).1).mul (hdV_p i r.castSucc).1)
        have hi2 : IntegrableOn (fun x ↦ dVb 1 r x * dV i 1 x * dV i r.castSucc x)
            (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous
            (((hdVb_c 1 r).mul (hdV_p i 1).1).mul (hdV_p i r.castSucc).1)
        have hi01 : IntegrableOn (fun x ↦
              (Vb 0 x * d2V i 0 r.castSucc x + Vb 1 x * d2V i 1 r.castSucc x) *
                dV i r.castSucc x + dVb 0 r x * dV i 0 x * dV i r.castSucc x)
            (periodicBox L₁ L₂ h) volume := hi0.add hi1
        have hrew : ∫ x in periodicBox L₁ L₂ h, dFb x * dV i r.castSucc x =
            (∫ x in periodicBox L₁ L₂ h,
              (Vb 0 x * d2V i 0 r.castSucc x + Vb 1 x * d2V i 1 r.castSucc x) *
                dV i r.castSucc x) +
            (∫ x in periodicBox L₁ L₂ h, dVb 0 r x * dV i 0 x * dV i r.castSucc x) +
            (∫ x in periodicBox L₁ L₂ h, dVb 1 r x * dV i 1 x * dV i r.castSucc x) := by
          rw [← integral_add hi0 hi1, ← integral_add hi01 hi2]
          refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by
            dsimp only [dFb]; ring
        rw [hrew, hadv0, zero_add]
      change ∫ x in periodicBox L₁ L₂ h, Fb x * d2V i r.castSucc r.castSucc x ≤ _
      rw [hswap, hsplit_b]
      have hb0 := hterm_b 0
      have hb1 := hterm_b 1
      simp only [Fin.castSucc_zero, Fin.castSucc_one] at hb0 hb1
      linarith [hb0, hb1,
        neg_le_abs (∫ x in periodicBox L₁ L₂ h, dVb 0 r x * dV i 0 x * dV i r.castSucc x),
        neg_le_abs (∫ x in periodicBox L₁ L₂ h, dVb 1 r x * dV i 1 x * dV i r.castSucc x)]
    have hcl_part : ∀ m : Fin 2,
        ∫ x in periodicBox L₁ L₂ h, Vt m x * dV i m.castSucc x * d2V i r.castSucc r.castSucc x ≤
        η * (vol * Dh) +
          (η + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * η ^ 3)) * (vol * H) :=
      fun m ↦ by
        have hdm_l6 : ∫ x in periodicBox L₁ L₂ h, dV i m.castSucc x ^ 6 ≤
            loomisSixConst L₁ L₂ h * (vol * H + vol * Dh) ^ 3 := by
          have hl := integral_periodicBox_pow_six_le_h1 hL₁ hL₂ hh (hdV_p i m.castSucc).1
            (hd2V_c i m.castSucc 0) (hd2V_c i m.castSucc 1) (hd2V_c i m.castSucc 2)
            (hdVd i m.castSucc 0) (hdVd i m.castSucc 1) (hdVd i m.castSucc 2)
          have hsum : (∫ x in periodicBox L₁ L₂ h, dV i m.castSucc x ^ 2) +
              (∫ x in periodicBox L₁ L₂ h, d2V i m.castSucc 0 x ^ 2) +
              (∫ x in periodicBox L₁ L₂ h, d2V i m.castSucc 1 x ^ 2) +
              (∫ x in periodicBox L₁ L₂ h, d2V i m.castSucc 2 x ^ 2) ≤ vol * H + vol * Dh := by
            linarith [hdm_sq_le i m, hd2m_sq_sum_le i m]
          exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
            have h0 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, dV i m.castSucc x ^ 2 :=
              integral_nonneg fun _ ↦ sq_nonneg _
            have h1 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V i m.castSucc 0 x ^ 2 :=
              integral_nonneg fun _ ↦ sq_nonneg _
            have h2 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V i m.castSucc 1 x ^ 2 :=
              integral_nonneg fun _ ↦ sq_nonneg _
            have h3 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V i m.castSucc 2 x ^ 2 :=
              integral_nonneg fun _ ↦ sq_nonneg _
            linarith) hsum 3) (loomisSixConst_nonneg L₁ L₂ h))
        have habs : ∫ x in periodicBox L₁ L₂ h,
            Vt m x * dV i m.castSucc x * d2V i r.castSucc r.castSucc x ≤
            ∫ x in periodicBox L₁ L₂ h,
              |Vt m x| * |dV i m.castSucc x| * |d2V i r.castSucc r.castSucc x| :=
          (le_abs_self _).trans ((abs_integral_le_integral_abs).trans_eq
            (setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by
              rw [abs_mul, abs_mul]))
        have htri := integral_periodicBox_trilinear_le (hVt_c m) (hdV_p i m.castSucc).1
          (hd2V_c i r.castSucc r.castSucc) (mul_nonneg hvol_nn hH_nn)
          (loomisSixConst_nonneg L₁ L₂ h) (mul_nonneg hvol_nn hDh_nn) hη
          (hM6 m) (hdm_sq_le i m) hdm_l6 (hd2m_sq_le i r r.castSucc)
        linarith [habs.trans htri]
    have hvert_part : ∫ x in periodicBox L₁ L₂ h,
          Wf x * dV i 2 x * d2V i r.castSucc r.castSucc x ≤
        2 * η * (vol * Dh) +
          2 * ((L₁⁻¹ / (2 * η)) * KA + (27 / (8 * η ^ 3)) * KA2) * (Z + Dz) * (vol * H) := by
      have hdW_sq : ∫ x in periodicBox L₁ L₂ h, dWf x ^ 2 ≤ 2 * (vol * H) := by
        have hpt : ∀ x, dWf x ^ 2 ≤ 2 * (dV 0 0 x ^ 2 + dV 1 1 x ^ 2) := fun x ↦ by
          have hl0 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
            (summable_modeWeight_fourierDerivCoeff (s := 2) 0 (ha3 0))
          have hl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
            (summable_modeWeight_fourierDerivCoeff (s := 2) 1 (ha3 1))
          have heq : dWf x = -(dV 0 0 x + dV 1 1 x) := by
            dsimp only [dWf, dV]
            rw [hdw_eq]
            have hneg : -(fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) =
                fun k ↦ ((-1 : ℝ) : ℂ) *
                  (fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) k := by
              ext k; simp
            rw [hneg, fourierEval_const_mul (-1) x, fourierEval_add hl0 hl1 x]; ring
          rw [heq]; nlinarith [sq_nonneg (dV 0 0 x - dV 1 1 x)]
        have hi0 : IntegrableOn (fun x ↦ dV 0 0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous ((hdV_p 0 0).1.pow 2)
        have hi1 : IntegrableOn (fun x ↦ dV 1 1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous ((hdV_p 1 1).1.pow 2)
        have hi01 : IntegrableOn (fun x ↦ dV 0 0 x ^ 2 + dV 1 1 x ^ 2)
            (periodicBox L₁ L₂ h) volume := hi0.add hi1
        have hi01_2 : IntegrableOn (fun x ↦ 2 * (dV 0 0 x ^ 2 + dV 1 1 x ^ 2))
            (periodicBox L₁ L₂ h) volume := hi01.const_mul 2
        have hiW : IntegrableOn (fun x ↦ dWf x ^ 2) (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous (hdW_c.pow 2)
        have hi := integral_mono hiW hi01_2 hpt
        rw [integral_const_mul, integral_add hi0 hi1] at hi
        have h0 := hdm_sq_comp 0 0
        have h1 := hdm_sq_comp 1 1
        simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
        have hHsum : H = (∑' k : Mode3, horizFreqSq L₁ L₂ h k * ‖a 0 k‖ ^ 2) +
            (∑' k : Mode3, horizFreqSq L₁ L₂ h k * ‖a 1 k‖ ^ 2) := by
          dsimp only [H]; rw [Fin.sum_univ_two]
        rw [hHsum, mul_add]; linarith
      have hd0dW_sq : ∫ x in periodicBox L₁ L₂ h, d0dWf x ^ 2 ≤ 2 * (vol * Dh) := by
        have hpt : ∀ x, d0dWf x ^ 2 ≤ 2 * (d2V 0 0 0 x ^ 2 + d2V 1 1 0 x ^ 2) := fun x ↦ by
          have hl0 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
            (summable_modeWeight_fourierDerivCoeff (s := 2) 0
              (summable_modeWeight_fourierDerivCoeff (s := 3) 0 (ha4 0)))
          have hl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
            (summable_modeWeight_fourierDerivCoeff (s := 2) 0
              (summable_modeWeight_fourierDerivCoeff (s := 3) 1 (ha4 1)))
          have hc0 : fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 2 w) =
              fun k ↦ ((-1 : ℝ) : ℂ) *
                (fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (a 0)) +
                  fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 1 (a 1))) k := by
            ext k
            have h := congrFun hdw_eq k
            simp only [fourierDerivCoeff_def, Pi.neg_apply, Pi.add_apply] at h ⊢
            rw [h]; push_cast; ring
          have heq : d0dWf x = -(d2V 0 0 0 x + d2V 1 1 0 x) := by
            dsimp only [d0dWf, d2V]
            rw [hc0, fourierEval_const_mul (-1) x, fourierEval_add hl0 hl1 x]; ring
          rw [heq]; nlinarith [sq_nonneg (d2V 0 0 0 x - d2V 1 1 0 x)]
        have hi0 : IntegrableOn (fun x ↦ d2V 0 0 0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous ((hd2V_c 0 0 0).pow 2)
        have hi1 : IntegrableOn (fun x ↦ d2V 1 1 0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous ((hd2V_c 1 1 0).pow 2)
        have hi01 : IntegrableOn (fun x ↦ d2V 0 0 0 x ^ 2 + d2V 1 1 0 x ^ 2)
            (periodicBox L₁ L₂ h) volume := hi0.add hi1
        have hi01_2 : IntegrableOn (fun x ↦ 2 * (d2V 0 0 0 x ^ 2 + d2V 1 1 0 x ^ 2))
            (periodicBox L₁ L₂ h) volume := hi01.const_mul 2
        have hi0dW : IntegrableOn (fun x ↦ d0dWf x ^ 2) (periodicBox L₁ L₂ h) volume :=
          integrableOn_periodicBox_of_continuous (hd0dW_c.pow 2)
        have hi := integral_mono hi0dW hi01_2 hpt
        rw [integral_const_mul, integral_add hi0 hi1] at hi
        have h0 := hd2m_sq_sum_comp 0 0
        have h1 := hd2m_sq_sum_comp 1 1
        simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
        have hnn01 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V 0 0 1 x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hnn02 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V 0 0 2 x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hnn11 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V 1 1 1 x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hnn12 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2V 1 1 2 x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hDhsum : Dh =
            (∑' k : Mode3, horizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a 0 k‖ ^ 2) +
            (∑' k : Mode3, horizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a 1 k‖ ^ 2) := by
          dsimp only [Dh]; rw [Fin.sum_univ_two]
        rw [hDhsum, mul_add]; linarith
      have hk_le : ∫ x in periodicBox L₁ L₂ h, d2V i r.castSucc r.castSucc x ^ 2 ≤
          2 * (vol * Dh) := by
        linarith [hd2m_sq_le i r r.castSucc, mul_nonneg hvol_nn hDh_nn]
      have hbase := integral_periodicBox_vertAdvect_le hL₁ hL₂ hh hη
        (mul_nonneg (by norm_num) (mul_nonneg hvol_nn hH_nn))
        (mul_nonneg (by norm_num) (mul_nonneg hvol_nn hDh_nn))
        (mul_nonneg hvol_nn hZ_nn)
        hW_c hdW_c hd0dW_c (hdV_p i 2).1 (hd2V_c i 2 1) (hd2V_c i r.castSucc r.castSucc)
        (fun y ↦ fourierEval_odd_at_zero (baroclinicCoeff_odd ha_even) y)
        (fun x t ↦ hasDerivAt_fourierEval_axis 2
          (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hw2)
          (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
            (summable_modeWeight_fourierDerivCoeff (s := 2) 2 hw3)) x t)
        (fun x t ↦ hasDerivAt_fourierEval_axis 0
          (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
            (summable_modeWeight_fourierDerivCoeff (s := 2) 2 hw3))
          (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hd0dw_h2) x t)
        (hdVd i 2 1) hdW_sq hd0dW_sq (hdz_sq_le i) (hd1z_sq_le i) hk_le
      set A : ℝ := (2 * h) * (L₂⁻¹ * (vol * Z) +
        2 * Real.sqrt (vol * Z) * Real.sqrt (vol * Dz))
      have hA_le : A ≤ KA * (Z + Dz) := by
        have ham : 2 * Real.sqrt (vol * Z) * Real.sqrt (vol * Dz) ≤ vol * Z + vol * Dz := by
          have h1 := sq_nonneg (Real.sqrt (vol * Z) - Real.sqrt (vol * Dz))
          rw [sub_sq, Real.sq_sqrt (mul_nonneg hvol_nn hZ_nn),
            Real.sq_sqrt (mul_nonneg hvol_nn hDz_nn)] at h1
          linarith
        have h1 : L₂⁻¹ * (vol * Z) + 2 * Real.sqrt (vol * Z) * Real.sqrt (vol * Dz) ≤
            vol * (L₂⁻¹ + 2) * (Z + Dz) := by
          have hL2 : 0 ≤ L₂⁻¹ := inv_nonneg.mpr hL₂.le
          have hzd : 0 ≤ L₂⁻¹ * (vol * Dz) := mul_nonneg hL2 (mul_nonneg hvol_nn hDz_nn)
          have hzv : 0 ≤ vol * Z := mul_nonneg hvol_nn hZ_nn
          have hdzv : 0 ≤ vol * Dz := mul_nonneg hvol_nn hDz_nn
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * h)
        dsimp only [A, KA] at h2 ⊢
        linarith
      have hA2_le : A ^ 2 ≤ KA2 * (Z + Dz) := by
        have hsq_r : (2 * Real.sqrt (vol * Z) * Real.sqrt (vol * Dz)) ^ 2 =
            4 * (vol * Z) * (vol * Dz) := by
          calc (2 * Real.sqrt (vol * Z) * Real.sqrt (vol * Dz)) ^ 2
              = 4 * Real.sqrt (vol * Z) ^ 2 * Real.sqrt (vol * Dz) ^ 2 := by ring
            _ = 4 * (vol * Z) * (vol * Dz) := by
                rw [Real.sq_sqrt (mul_nonneg hvol_nn hZ_nn),
                  Real.sq_sqrt (mul_nonneg hvol_nn hDz_nn)]
        have hinner : (L₂⁻¹ * (vol * Z) + 2 * Real.sqrt (vol * Z) * Real.sqrt (vol * Dz)) ^ 2 ≤
            2 * (L₂⁻¹ ^ 2 * (vol * Z) ^ 2 + 4 * (vol * Z) * (vol * Dz)) := by
          have h1 := sq_nonneg (L₂⁻¹ * (vol * Z) - 2 * Real.sqrt (vol * Z) * Real.sqrt (vol * Dz))
          rw [sub_sq, hsq_r, mul_pow] at h1
          rw [add_sq, hsq_r, mul_pow]
          linarith
        have hZ2 : Z ^ 2 ≤ C₃a * Z := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hZ_le hZ_nn
        have hZDz : Z * Dz ≤ C₃a * Dz := mul_le_mul_of_nonneg_right hZ_le hDz_nn
        have hpoly : 2 * (L₂⁻¹ ^ 2 * (vol * Z) ^ 2 + 4 * (vol * Z) * (vol * Dz)) ≤
            2 * vol ^ 2 * C₃a * (L₂⁻¹ ^ 2 + 4) * (Z + Dz) := by
          have ht1 : L₂⁻¹ ^ 2 * (vol * Z) ^ 2 ≤ L₂⁻¹ ^ 2 * vol ^ 2 * (C₃a * Z) := by
            have h1 := mul_le_mul_of_nonneg_left hZ2 (mul_nonneg (sq_nonneg L₂⁻¹) (sq_nonneg vol))
            linarith
          have ht2 : 4 * (vol * Z) * (vol * Dz) ≤ 4 * vol ^ 2 * (C₃a * Dz) := by
            have h1 := mul_le_mul_of_nonneg_left hZDz
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg vol))
            linarith
          have hextra : 0 ≤ L₂⁻¹ ^ 2 * vol ^ 2 * (C₃a * Dz) + 4 * vol ^ 2 * (C₃a * Z) :=
            add_nonneg
              (mul_nonneg (mul_nonneg (sq_nonneg L₂⁻¹) (sq_nonneg vol)) (mul_nonneg hC₃a hDz_nn))
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg vol))
                (mul_nonneg hC₃a hZ_nn))
          linarith
        have hmul := mul_le_mul_of_nonneg_left (hinner.trans hpoly) (sq_nonneg (2 * h))
        dsimp only [A, KA2] at hmul ⊢
        rw [mul_pow]
        linarith
      have habs : ∫ x in periodicBox L₁ L₂ h, Wf x * dV i 2 x * d2V i r.castSucc r.castSucc x ≤
          ∫ x in periodicBox L₁ L₂ h, |Wf x| * |dV i 2 x| * |d2V i r.castSucc r.castSucc x| :=
        (le_abs_self _).trans ((abs_integral_le_integral_abs).trans_eq
          (setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by
            rw [abs_mul, abs_mul]))
      have hcomb : ((L₁⁻¹ / (2 * η)) * A + (27 / (8 * η ^ 3)) * A ^ 2) * (2 * (vol * H)) ≤
          2 * ((L₁⁻¹ / (2 * η)) * KA + (27 / (8 * η ^ 3)) * KA2) * (Z + Dz) * (vol * H) := by
        have hc1 : 0 ≤ L₁⁻¹ / (2 * η) := div_nonneg (inv_nonneg.mpr hL₁.le) (by positivity)
        have hc2 : 0 ≤ 27 / (8 * η ^ 3) := div_nonneg (by norm_num) (by positivity)
        have hsum : (L₁⁻¹ / (2 * η)) * A + (27 / (8 * η ^ 3)) * A ^ 2 ≤
            ((L₁⁻¹ / (2 * η)) * KA + (27 / (8 * η ^ 3)) * KA2) * (Z + Dz) := by
          have h1 := mul_le_mul_of_nonneg_left hA_le hc1
          have h2 := mul_le_mul_of_nonneg_left hA2_le hc2
          linarith
        have hmul := mul_le_mul_of_nonneg_right hsum
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hvol_nn hH_nn))
        linarith
      linarith [habs.trans hbase]
    rw [hsplit_int]
    have hc0 := hcl_part 0
    have hc1 := hcl_part 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hc0 hc1
    linarith [hbaro_part, hc0, hc1, hvert_part]
  have hcomp_eq : ∀ i : Fin 2,
      ∑' k : Mode3, horizFreqSq L₁ L₂ h k *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re =
      (∑' k : Mode3, modeFreq L₁ L₂ h k 0 ^ 2 *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re) +
      (∑' k : Mode3, modeFreq L₁ L₂ h k 1 ^ 2 *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re) := fun i ↦ by
    obtain ⟨hc2, _⟩ := convect3DCoeff_h2_bound hL₁ hL₂ hh ha2 hw2 (ha3 i)
    have hsum_r : ∀ r : Fin 2, Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k r.castSucc ^ 2 *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re := fun r ↦ by
      refine Summable.of_norm_bounded ((hc2.add (ha4 i)).mul_left (1 / 2)) fun k ↦ ?_
      have hre : |(convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re| ≤
          ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ * ‖a i k‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
      have hfr : modeFreq L₁ L₂ h k r.castSucc ^ 2 ≤ modeWeight L₁ L₂ h 3 k := by
        have h1 : modeFreq L₁ L₂ h k r.castSucc ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
          rw [modeFreqSq_def]
          exact Finset.single_le_sum (f := fun j : Fin 3 ↦ modeFreq L₁ L₂ h k j ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r.castSucc)
        exact h1.trans (modeFreqSq_le_modeWeight_three L₁ L₂ h k)
      have hmw3 : modeWeight L₁ L₂ h 3 k *
          (‖convect3DCoeff L₁ L₂ h a w (a i) k‖ * ‖a i k‖) ≤
          (1 / 2) * (modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ ^ 2 +
            modeWeight L₁ L₂ h 4 k * ‖a i k‖ ^ 2) := by
        have hw2_nn := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
        have hw4_nn := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 4 k).le
        have hsq : Real.sqrt (modeWeight L₁ L₂ h 2 k) * Real.sqrt (modeWeight L₁ L₂ h 4 k) =
            modeWeight L₁ L₂ h 3 k := by
          rw [← Real.sqrt_mul hw2_nn, show modeWeight L₁ L₂ h 2 k * modeWeight L₁ L₂ h 4 k =
            modeWeight L₁ L₂ h 3 k ^ 2 by simp only [modeWeight_def]; ring,
            Real.sqrt_sq (modeWeight_pos 3 k).le]
        have h1 := sq_nonneg (Real.sqrt (modeWeight L₁ L₂ h 2 k) *
            ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ - Real.sqrt (modeWeight L₁ L₂ h 4 k) * ‖a i k‖)
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hw2_nn, Real.sq_sqrt hw4_nn] at h1
        have hmid : Real.sqrt (modeWeight L₁ L₂ h 2 k) * ‖convect3DCoeff L₁ L₂ h a w (a i) k‖ *
            (Real.sqrt (modeWeight L₁ L₂ h 4 k) * ‖a i k‖) =
            modeWeight L₁ L₂ h 3 k * (‖convect3DCoeff L₁ L₂ h a w (a i) k‖ * ‖a i k‖) := by
          rw [← hsq]; ring
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul hfr hre (abs_nonneg _) (modeWeight_pos 3 k).le).trans hmw3
    have hs0 := hsum_r 0
    have hs1 := hsum_r 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hs0 hs1
    rw [← hs0.tsum_add hs1]
    refine tsum_congr fun k ↦ by simp only [horizFreqSq]; ring
  have h00 := hpair_le 0 0; have h01 := hpair_le 0 1
  have h10 := hpair_le 1 0; have h11 := hpair_le 1 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h00 h01 h10 h11
  have h48 : 48 * η = νmin := by dsimp only [η]; ring
  have hmul : vol * (2 * (-∑ i : Fin 2, ∑' k : Mode3, horizFreqSq L₁ L₂ h k *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re)) ≤
      vol * (νmin * Dh + (Cc + Cg * G1 + Cz * (Z + Dz)) * H) := by
    have hlhs : vol * (2 * (-∑ i : Fin 2, ∑' k : Mode3, horizFreqSq L₁ L₂ h k *
          (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re)) =
        2 * (vol * (-∑' k : Mode3, modeFreq L₁ L₂ h k 0 ^ 2 *
            (convect3DCoeff L₁ L₂ h a w (a 0) k * starRingEnd ℂ (a 0 k)).re) +
          vol * (-∑' k : Mode3, modeFreq L₁ L₂ h k 1 ^ 2 *
            (convect3DCoeff L₁ L₂ h a w (a 0) k * starRingEnd ℂ (a 0 k)).re) +
          vol * (-∑' k : Mode3, modeFreq L₁ L₂ h k 0 ^ 2 *
            (convect3DCoeff L₁ L₂ h a w (a 1) k * starRingEnd ℂ (a 1 k)).re) +
          vol * (-∑' k : Mode3, modeFreq L₁ L₂ h k 1 ^ 2 *
            (convect3DCoeff L₁ L₂ h a w (a 1) k * starRingEnd ℂ (a 1 k)).re)) := by
      rw [Fin.sum_univ_two, hcomp_eq 0, hcomp_eq 1]; ring
    have hrhs : 2 * (4 * (6 * η * (vol * Dh) +
        (2 * ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / η) * (L₁ * L₂ * G1)) +
         2 * (η + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * η ^ 3)) +
         2 * ((L₁⁻¹ / (2 * η)) * KA + (27 / (8 * η ^ 3)) * KA2) * (Z + Dz)) * (vol * H))) =
        vol * (νmin * Dh + (Cc + Cg * G1 + Cz * (Z + Dz)) * H) := by
      calc _ = vol * ((48 * η) * Dh + (Cc + Cg * G1 + Cz * (Z + Dz)) * H) := by
            dsimp only [Cc, Cg, Cz]; ring
        _ = vol * (νmin * Dh + (Cc + Cg * G1 + Cz * (Z + Dz)) * H) := by rw [h48]
    rw [hlhs]
    dsimp only [vol] at h00 h01 h10 h11 hrhs ⊢
    linarith [h00, h01, h10, h11, hrhs]
  exact le_of_mul_le_mul_left hmul hvol

/-- **Cao–Titi Stage 3b + Combined `H¹` / `L²(0, T; H²)` Bound**: uniform-in-`T` a priori bound on
`sup_{t ∈ [0, T]} ‖∇ v(t)‖₂²` and `∫₀ᵀ ‖∇² v‖₂²` for every spectral local strong solution with
initial datum `a₀`. -/
theorem peLocalSol_h1_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a₀ : Fin 2 → Mode3 → ℂ} :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (T : ℝ), 0 ≤ T → ∀ (a : ℝ → Fin 2 → Mode3 → ℂ),
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a →
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a t i k‖ ^ 2) ≤ C₁) ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) ≤ C₁ := by
  obtain ⟨C₃a, hC₃a_nn, h3a⟩ :=
    peLocalSol_vertDeriv_bound (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  let η : ℝ := νmin / 48
  have hη : 0 < η := by dsimp only [η]; positivity
  let vol : ℝ := boxVolume L₁ L₂ h
  have hvol_nn : 0 ≤ vol := (boxVolume_pos hL₁ hL₂ hh).le
  let E0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
  let Y0 : ℝ := ∫ x in periodicBox L₁ L₂ h,
    (fourierEval L₁ L₂ h (modeBaroclinic (a₀ 0)) x ^ 2 +
      fourierEval L₁ L₂ h (modeBaroclinic (a₀ 1)) x ^ 2) ^ 3
  let M₆ : ℝ := Y0 * Real.exp (l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h * (1 + vol * E0) *
    vol * (E0 / (2 * νmin)))
  let KA : ℝ := (2 * h * vol) * (L₂⁻¹ + 2)
  let KA2 : ℝ := 2 * (2 * h * vol) ^ 2 * C₃a * (L₂⁻¹ ^ 2 + 4)
  let Cc : ℝ := 16 * ((L₁⁻¹ + L₂⁻¹) ^ 2 + η +
    27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * η ^ 3))
  let Cg : ℝ := 16 * ((1 + 2 / η) * (L₁ * L₂))
  let Cz : ℝ := 16 * ((L₁⁻¹ / (2 * η)) * KA + (27 / (8 * η ^ 3)) * KA2)
  let H0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, horizFreqSq L₁ L₂ h k * ‖a₀ i k‖ ^ 2
  have hE0_nn : 0 ≤ E0 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by
    split_ifs <;> positivity
  have hH0_nn : 0 ≤ H0 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (horizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _)
  have hCc_nn : 0 ≤ Cc := by
    have hKS := loomisSixConst_nonneg L₁ L₂ h
    dsimp only [Cc]; positivity
  have hCg_nn : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hCz_nn : 0 ≤ Cz := by dsimp only [Cz, KA, KA2]; positivity
  let B3b : ℝ := (H0 + Cc * (E0 / (2 * νmin))) *
    Real.exp (Cg * (E0 / (2 * νmin)) + Cz * (E0 / (2 * νmin) + C₃a))
  have hB3b_nn : 0 ≤ B3b :=
    mul_nonneg (add_nonneg hH0_nn (mul_nonneg hCc_nn (div_nonneg hE0_nn (by positivity))))
      (Real.exp_nonneg _)
  refine ⟨max (B3b + C₃a) (B3b / νmin + C₃a),
    le_trans (add_nonneg hB3b_nn hC₃a_nn) (le_max_left _ _), fun T hT a hsol ↦ ?_⟩
  let W : Mode3 → ℝ := fun k ↦ horizFreqSq L₁ L₂ h k
  have hW : ∀ k, 0 ≤ W k := horizFreqSq_nonneg L₁ L₂ h
  have hW_le_freq : ∀ k, W k ≤ modeFreqSq L₁ L₂ h k := fun k ↦ by
    linarith [horizFreqSq_add_vert L₁ L₂ h k, sq_nonneg (modeFreq L₁ L₂ h k 2)]
  have hW_le : ∀ k, W k ≤ 1 * modeWeight L₁ L₂ h 3 k := fun k ↦ by
    rw [one_mul]
    exact (hW_le_freq k).trans (modeFreqSq_le_modeWeight_three L₁ L₂ h k)
  obtain ⟨hH_cont, hH_eq, hvisc_int, hconv_int⟩ :=
    peLocalSol_weighted_energy hν₁ hν₂ hν₃ hL₁ hL₂ hh hT zero_le_one hsol hW hW_le
  obtain ⟨_, hG1_int, hG1_le, _⟩ :=
    peLocalSol_zeroMean_l2_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  obtain ⟨hZ_bd, hDz_int, hDz_le⟩ := h3a T hT a hsol
  have hM6_t := peLocalSol_baroclinic_l6_comp_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  let H : ℝ → ℝ := fun t ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a t i k‖ ^ 2
  let Dh : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  let Z : ℝ → ℝ := fun t ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a t i k‖ ^ 2
  let Dz : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
    modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  let G1 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  have hDh_int_i : ∀ i : Fin 2, IntegrableOn
      (fun s ↦ ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume :=
    fun i ↦ by
      have hmeas : ∀ N : ℕ, AEStronglyMeasurable
          (fun s ↦ ∑ k ∈ modeBox N, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
          (volume.restrict (Icc 0 T)) := fun N ↦
        Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
          (((hsol.cont i k).norm.pow 2).const_mul _).aestronglyMeasurable measurableSet_Icc
      have hle4 : ∀ k : Mode3, W k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 4 k := fun k ↦ by
        have h1 : W k * modeFreqSq L₁ L₂ h k ≤ modeFreqSq L₁ L₂ h k ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hW_le_freq k) (modeFreqSq_nonneg k)
        exact h1.trans (modeFreqSq_sq_le_modeWeight_four L₁ L₂ h k)
      have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
          Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
            atTop (𝓝 (∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)) := by
        filter_upwards [hsol.h4_ae] with s ha4
        exact tendsto_sum_modeBox (Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (hle4 k) (sq_nonneg _)) (ha4 i))
      refine Integrable.mono' (hsol.h4_int i)
        (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) ?_
      filter_upwards [hsol.h4_ae] with s ha4
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦
        mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))]
      exact (Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hle4 k) (sq_nonneg _)) (ha4 i)).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (hle4 k) (sq_nonneg _)) (ha4 i)
  have hDh_int : IntegrableOn Dh (Icc 0 T) volume := by
    change IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume
    simp_rw [Fin.sum_univ_two]
    exact (hDh_int_i 0).add (hDh_int_i 1)
  have hH_bdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, H t ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
    exact ⟨M, fun t ht ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM t ht)⟩
  obtain ⟨MH, hMH⟩ := hH_bdd
  have hH_nn : ∀ t, 0 ≤ H t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (hW k) (sq_nonneg _)
  have hDh_nn : ∀ s, 0 ≤ Dh s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _)
  have hZ_nn : ∀ s, 0 ≤ Z s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDz_nn : ∀ s, 0 ≤ Dz s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _)
  have hG1_nn : ∀ s, 0 ≤ G1 s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)
  have hHZ_eq_G1 : ∀ s ∈ Icc 0 T, H s + Z s = G1 s := fun s hs ↦ by
    dsimp only [H, Z, G1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1s : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_three L₁ L₂ h k)
          (sq_nonneg _)) (hsol.h3 s hs i)
    have hHs : Summable fun k ↦ W k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hW_le_freq k) (sq_nonneg _)) h1s
    have hZs : Summable fun k ↦ modeFreq L₁ L₂ h k 2 ^ 2 * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (by
          rw [modeFreqSq_def, Fin.sum_univ_three]
          linarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1)])
          (sq_nonneg _)) h1s
    rw [← hHs.tsum_add hZs]
    refine tsum_congr fun k ↦ by rw [← add_mul, horizFreqSq_add_vert]
  have hH_int : IntegrableOn H (Icc 0 T) volume := hH_cont.integrableOn_Icc
  have hZ_int : IntegrableOn Z (Icc 0 T) volume :=
    (hG1_int.sub hH_int).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [Pi.sub_apply]
      linarith [hHZ_eq_G1 s hs])
  let agron : ℝ → ℝ := fun s ↦ Cg * G1 s + Cz * (Z s + Dz s)
  have ha0 : ∀ s ∈ Icc 0 T, 0 ≤ agron s := fun s _ ↦
    add_nonneg (mul_nonneg hCg_nn (hG1_nn s)) (mul_nonneg hCz_nn (add_nonneg (hZ_nn s) (hDz_nn s)))
  have ha_int : IntegrableOn agron (Icc 0 T) volume :=
    (hG1_int.const_mul Cg).add ((hZ_int.add hDz_int).const_mul Cz)
  have haH_int : IntegrableOn (fun s ↦ agron s * H s) (Icc 0 T) volume := by
    refine Integrable.mono' (ha_int.const_mul (max MH 0))
      (ha_int.aestronglyMeasurable.mul hH_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0 s hs) (hH_nn s)), mul_comm (max MH 0)]
    exact mul_le_mul_of_nonneg_left ((hMH s hs).trans (le_max_left _ _)) (ha0 s hs)
  have hvisc_ge : ∀ s ∈ Icc 0 T,
      (∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2) →
      νmin * Dh s ≤ ∑ i : Fin 2, ∑' k : Mode3,
        W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := fun s _ ha4 ↦ by
    dsimp only [Dh]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    have hvs : Summable fun k ↦ W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k))
          (sq_nonneg _))
        (fun k ↦ by
          have hv1 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 1 k := by
            rw [anisoViscCoeff_def, modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]
            have h0 : ν₁ ≤ νmax := le_max_left _ _
            have h1 : ν₂ ≤ νmax := (le_max_left _ _).trans (le_max_right _ _)
            have h2 : ν₃ ≤ νmax := (le_max_right _ _).trans (le_max_right _ _)
            nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1),
              sq_nonneg (modeFreq L₁ L₂ h k 2)]
          have h1 := mul_le_mul (hW_le k) hv1
            (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k)
            (mul_nonneg zero_le_one (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le)
          have hmw : modeWeight L₁ L₂ h 3 k * modeWeight L₁ L₂ h 1 k = modeWeight L₁ L₂ h 4 k := by
            simp only [modeWeight_def]; ring
          have h2 : W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 4 k :=
            calc W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k
                ≤ 1 * modeWeight L₁ L₂ h 3 k * (νmax * modeWeight L₁ L₂ h 1 k) := h1
              _ = νmax * (modeWeight L₁ L₂ h 3 k * modeWeight L₁ L₂ h 1 k) := by ring
              _ = νmax * modeWeight L₁ L₂ h 4 k := by rw [hmw]
          have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖a s i k‖)
          linarith) ((ha4 i).mul_left νmax)
    have hdh_s : Summable fun k ↦ W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ by
          have hlo := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
            L₁ L₂ h k
          have hmul := mul_le_mul_of_nonneg_left hlo (hW k)
          have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖a s i k‖)
          have hdiv := (le_div_iff₀' hνmin).mpr (by linarith :
            νmin * (W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤
              W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2)
          simpa [div_eq_inv_mul] using hdiv) (hvs.mul_left νmin⁻¹)
    rw [← tsum_mul_left]
    refine (hdh_s.mul_left νmin).tsum_le_tsum (fun k ↦ ?_) hvs
    have hlo := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
    have h1 := mul_le_mul_of_nonneg_left hlo (hW k)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a s i k‖)
    linarith
  have hineq : ∀ t ∈ Icc 0 T,
      H t + ∫ s in Ioo 0 t, νmin * Dh s ≤
        H 0 + (∫ s in Ioo 0 t, Cc * H s) + ∫ s in Ioo 0 t, agron s * H s := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hEq := hH_eq t ht
    have hv_le : ∫ s in Ioo 0 t, νmin * Dh s ≤
        ∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3,
          W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
      refine integral_mono_ae ((hDh_int.mono_set hsub).const_mul νmin)
        (hvisc_int.mono_set hsub) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hsol.h4_ae] with s hs ha4
      exact hvisc_ge s (hsub hs) ha4
    have h12_int : IntegrableOn (fun s ↦ νmin * Dh s + Cc * H s) (Ioo 0 t) volume :=
      ((hDh_int.mono_set hsub).const_mul νmin).add ((hH_int.mono_set hsub).const_mul Cc)
    have hc_le : -2 * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
          W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re) ≤
        ∫ s in Ioo 0 t, (νmin * Dh s + Cc * H s + agron s * H s) := by
      have hlhs : -2 * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
            W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
              starRingEnd ℂ (a s i k)).re) =
          ∫ s in Ioo 0 t, 2 * (-∑ i : Fin 2, ∑' k : Mode3,
            W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
              starRingEnd ℂ (a s i k)).re) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      rw [hlhs]
      refine integral_mono_ae (((hconv_int.mono_set hsub).neg).const_mul 2)
        (h12_int.add (haH_int.mono_set hsub)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hsol.h4_ae] with s hs ha4
      have hsT : s ∈ Icc 0 T := hsub hs
      have hst := peStage3b_step hν₁ hν₂ hν₃ hL₁ hL₂ hh hC₃a_nn (hsol.herm s hsT)
        (hsol.even s hsT) ha4 (hsol.div s hsT) (hM6_t s hsT) (hZ_bd s hsT)
      have hrew : νmin * Dh s + (Cc + Cg * G1 s + Cz * (Z s + Dz s)) * H s =
          νmin * Dh s + Cc * H s + agron s * H s := by dsimp only [agron]; ring
      dsimp only [H, Dh, Z, Dz, G1, W, νmin, η, vol, KA, KA2, Cc, Cg, Cz, M₆, Y0, E0, agron]
        at hst hrew ⊢
      linarith
    rw [integral_add h12_int (haH_int.mono_set hsub),
      integral_add ((hDh_int.mono_set hsub).const_mul νmin) ((hH_int.mono_set hsub).const_mul Cc)]
      at hc_le
    dsimp only [H] at hEq ⊢
    linarith
  have hgron := gronwall_integral_with_dissipation hMH
    (fun s _ ↦ mul_nonneg hνmin.le (hDh_nn s)) ha0
    (fun s _ ↦ mul_nonneg hCc_nn (hH_nn s)) ha_int (hH_int.const_mul Cc) haH_int hineq
  have hbound : ∀ t ∈ Icc 0 T, H t + ∫ s in Ioo 0 t, νmin * Dh s ≤ B3b := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hH0_eq : H 0 = H0 := by simp only [H, H0, W, hsol.init]
    have hb_le : ∫ s in Ioo 0 t, Cc * H s ≤ Cc * (E0 / (2 * νmin)) := by
      calc ∫ s in Ioo 0 t, Cc * H s
          ≤ ∫ s in Icc 0 T, Cc * H s :=
            setIntegral_mono_set (hH_int.const_mul Cc)
              (Eventually.of_forall fun s ↦ mul_nonneg hCc_nn (hH_nn s)) hsub.eventuallySubset
        _ ≤ ∫ s in Icc 0 T, Cc * G1 s :=
            setIntegral_mono_on (hH_int.const_mul Cc) (hG1_int.const_mul Cc) measurableSet_Icc
              fun s hs ↦ mul_le_mul_of_nonneg_left (by linarith [hHZ_eq_G1 s hs, hZ_nn s]) hCc_nn
        _ = Cc * ∫ s in Icc 0 T, G1 s := integral_const_mul _ _
        _ ≤ Cc * (E0 / (2 * νmin)) := mul_le_mul_of_nonneg_left hG1_le hCc_nn
    have ha_le : ∫ s in Ioo 0 t, agron s ≤
        Cg * (E0 / (2 * νmin)) + Cz * (E0 / (2 * νmin) + C₃a) := by
      have hZ_int_le : ∫ s in Icc 0 T, Z s ≤ E0 / (2 * νmin) := by
        calc ∫ s in Icc 0 T, Z s
            ≤ ∫ s in Icc 0 T, G1 s :=
              setIntegral_mono_on hZ_int hG1_int measurableSet_Icc
                fun s hs ↦ by linarith [hHZ_eq_G1 s hs, hH_nn s]
          _ ≤ E0 / (2 * νmin) := hG1_le
      calc ∫ s in Ioo 0 t, agron s
          ≤ ∫ s in Icc 0 T, agron s :=
            setIntegral_mono_set ha_int
              (ae_restrict_of_forall_mem measurableSet_Icc ha0) hsub.eventuallySubset
        _ = Cg * (∫ s in Icc 0 T, G1 s) +
              Cz * ((∫ s in Icc 0 T, Z s) + (∫ s in Icc 0 T, Dz s)) := by
            have hCgG1 : IntegrableOn (fun s ↦ Cg * G1 s) (Icc 0 T) volume :=
              hG1_int.const_mul Cg
            have hZD : IntegrableOn (fun s ↦ Z s + Dz s) (Icc 0 T) volume :=
              hZ_int.add hDz_int
            have hCzZD : IntegrableOn (fun s ↦ Cz * (Z s + Dz s)) (Icc 0 T) volume :=
              hZD.const_mul Cz
            dsimp only [agron]
            rw [integral_add hCgG1 hCzZD, integral_const_mul, integral_const_mul,
              integral_add hZ_int hDz_int]
        _ ≤ Cg * (E0 / (2 * νmin)) + Cz * (E0 / (2 * νmin) + C₃a) := by
            have h1 := mul_le_mul_of_nonneg_left hG1_le hCg_nn
            have h2 := mul_le_mul_of_nonneg_left (add_le_add hZ_int_le hDz_le) hCz_nn
            linarith
    have hg := hgron t ht
    rw [hH0_eq] at hg
    refine hg.trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ha_le) (Real.exp_nonneg _)
      (add_nonneg hH0_nn (mul_nonneg hCc_nn (div_nonneg hE0_nn (by positivity)))))
  have hD2_ae : (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2)
      =ᵐ[volume.restrict (Icc 0 T)] fun s ↦ Dh s + Dz s := by
    filter_upwards [hsol.h4_ae] with s ha4
    dsimp only [Dh, Dz]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs2 : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_sq_le_modeWeight_four L₁ L₂ h k)
          (sq_nonneg _)) (ha4 i)
    have hsdh : Summable fun k : Mode3 ↦ W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (by
          have h1 := mul_le_mul_of_nonneg_right (hW_le_freq k)
            (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
          rwa [← sq] at h1) (sq_nonneg _)) hs2
    have hsdz : Summable fun k : Mode3 ↦
        modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (by
          have hz_le : modeFreq L₁ L₂ h k 2 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
            rw [modeFreqSq_def, Fin.sum_univ_three]
            linarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1)]
          have h1 := mul_le_mul_of_nonneg_right hz_le
            (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
          rwa [← sq] at h1) (sq_nonneg _)) hs2
    rw [← hsdh.tsum_add hsdz]
    refine tsum_congr fun k ↦ by
      have hsum := horizFreqSq_add_vert L₁ L₂ h k
      have hsq : modeFreqSq L₁ L₂ h k ^ 2 =
          W k * modeFreqSq L₁ L₂ h k + modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k := by
        dsimp only [W]; linear_combination -modeFreqSq L₁ L₂ h k * hsum
      rw [hsq, add_mul]
  have hD2_int : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2) (Icc 0 T) volume :=
    (hDh_int.add hDz_int).congr hD2_ae.symm
  refine ⟨fun t ht ↦ ?_, hD2_int, ?_⟩
  · have hnn : 0 ≤ ∫ s in Ioo 0 t, νmin * Dh s :=
      integral_nonneg fun s ↦ mul_nonneg hνmin.le (hDh_nn s)
    have hHt : H t ≤ B3b := by linarith [hbound t ht]
    have hGt : G1 t ≤ B3b + C₃a := by linarith [hHZ_eq_G1 t ht, hZ_bd t ht]
    exact hGt.trans (le_max_left _ _)
  · have hT_b := hbound T ⟨hT, le_rfl⟩
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Icc] at hT_b
    have hDh_le : ∫ s in Icc 0 T, Dh s ≤ B3b / νmin := by
      rw [le_div_iff₀' hνmin]; linarith [hH_nn T]
    rw [integral_congr_ae hD2_ae, integral_add hDh_int hDz_int]
    exact (add_le_add hDh_le hDz_le).trans (le_max_right _ _)

end Stage3b

end
end
end TauCeti.PDE
