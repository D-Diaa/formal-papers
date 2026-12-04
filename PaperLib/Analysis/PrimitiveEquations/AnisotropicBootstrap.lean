module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicFlow

/-!
# Pointwise Li–Titi Difference Bound and Spectral $H^1$ RHS Bounds

This module proves the uniform-in-$(\varepsilon, T)$ pointwise $H^2$ difference energy
differential inequality `TauCeti.PDE.anisoDiff_pointwise_bound` between a 3D
$\varepsilon$-anisotropic Navier–Stokes state and the baroclinic lift `peToAniso3 L₁ L₂ h u`,
together with the `modeBox`-truncation measurability helper
`TauCeti.PDE.aestronglyMeasurable_tsum_of_modeBox` and the $H^1$ raw-RHS estimate
`TauCeti.PDE.anisoRawTerm_h1_bound`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal

/-! ### 1. Pointwise $H^2$ difference energy bound -/

section AnisoDiffPointwise

/-- Pointwise $\varepsilon$-weighted $H^2$ difference energy differential inequality between a 3D
$\varepsilon$-anisotropic state `a` and the baroclinic lift `peToAniso3 L₁ L₂ h u` of a 2D
horizontal PE state `u`, with all constants independent of $\varepsilon \in (0, 1]$. -/
theorem anisoDiff_pointwise_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h ε M₃ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM₃ : 0 ≤ M₃)
    {a : Fin 3 → Mode3 → ℂ} {u : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (ha_odd2 : ∀ k, a 2 (modeVertReflect k) = -a 2 k)
    (ha_div : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a 2 k = 0)
    (ha_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2)
    (hu_herm : ∀ i k, u i (-k) = starRingEnd ℂ (u i k))
    (hu_even : ∀ i k, u i (modeVertReflect k) = u i k)
    (hu_div : ∀ k, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * u 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * u 1 k = 0)
    (hu_h4 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖u i k‖ ^ 2)
    (hu3_le : (∑ i : Fin 2, ∑' k : Mode3,
      modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2) ≤ M₃) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    let S : ℝ := sobolevConst L₁ L₂ h
    let C_P : ℝ := 1 + (poincareFreqSq L₁ L₂ h)⁻¹
    let C_a : ℝ := (120 * S * (1 + h ^ 2) +
      4 * C_P * (48 * S * (1 + h ^ 2) + 12 * S * (2 + h ^ 2) * h ^ 2)) / νmin
    let K_nl : ℝ := 12 * Real.sqrt (24 * S * (1 + h ^ 2)) + 1
    let C_b1 : ℝ := (4 / νmin) * C_P *
      (3 * νmax ^ 2 * h ^ 2 + 72 * S * (1 + h ^ 2) * h ^ 2 * M₃)
    let C_b2 : ℝ := (4 / νmin) * C_P * (3 * h ^ 2)
    let v := peToAniso3 L₁ L₂ h u
    let U : Fin 3 → Mode3 → ℂ := fun i k ↦ a i k - v i k
    let E : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2
    let D : ℝ := ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2
    let gPE : ℝ := ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2
    let dtPE : ℝ := ∑ i : Fin 2, ∑' k : Mode3,
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u i k‖ ^ 2
    (∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
      ((anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
        peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
        starRingEnd ℂ (U i k)).re) →
    (2 * ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
      ((anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
        peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
        starRingEnd ℂ (U i k)).re) ≤
      -νmin * D + C_a * gPE * E + K_nl * Real.sqrt E * D +
        ε ^ 2 * (C_b1 * gPE + C_b2 * dtPE) := by
  intro νmin νmax S C_P C_a K_nl C_b1 C_b2 v U E D gPE dtPE hsum_lhs
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hCP_pos : 0 < C_P := by positivity
  have hu3 : ∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (hu_h4 i)
  have hu_g3 : ∀ i : Fin 2, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 3 k)
        (sq_nonneg _)) (hu_h4 i)
  obtain ⟨hv2_h3, _⟩ := baroclinic_modeWeight_le_grad (L₁ := L₁) (L₂ := L₂) hh 3 hu_g3
  obtain ⟨hv2_g2, hv2_g2_raw⟩ := baroclinic_grad_modeWeight_le (L₁ := L₁) (L₂ := L₂) hh 2 hu_g3
  have hv2_g2_le : (∑' k,
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2) ≤ h ^ 2 * gPE :=
    hv2_g2_raw
  have hv_h3 : ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖v i k‖ ^ 2 := fun i ↦ by
    fin_cases i
    · exact hu3 0
    · exact hu3 1
    · exact hv2_h3
  have hv_h2 : ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖v i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hv_h3 i)
  have hv_l2 : ∀ i : Fin 3, Summable fun k ↦ ‖v i k‖ ^ 2 := fun i ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) (hv_h2 i)
  have hv_g2 : ∀ i : Fin 3, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v i k‖ ^ 2 := fun i ↦ by
    have hsub : ∀ j : Fin 2, Summable fun k ↦
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖u j k‖ ^ 2 := fun j ↦
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
          (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 2 ≤ 3) k)
            (modeFreqSq_nonneg k)) (sq_nonneg _)) (hu_g3 j)
    fin_cases i
    · exact hsub 0
    · exact hsub 1
    · exact hv2_g2
  have hv_f1 : ∀ i : Fin 3, Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖v i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (fun k ↦ by
        have h1 : 1 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]
          exact one_le_pow₀ (by linarith only [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
        nlinarith only [mul_le_mul_of_nonneg_left h1
          (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k), sq_nonneg ‖v i k‖]) (hv_g2 i)
  have hU_herm : ∀ i k, U i (-k) = starRingEnd ℂ (U i k) := fun i k ↦ by
    dsimp only [U, v]; rw [ha_herm i k, peToAniso3_herm hu_herm i k, map_sub]
  have hU_odd2 : ∀ k, U 2 (modeVertReflect k) = -U 2 k := fun k ↦ by
    dsimp only [U, v]; rw [ha_odd2 k, peToAniso3_odd2 hu_even k]; ring
  have hU_div : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * U 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * U 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * U 2 k = 0 := fun k ↦ by
    dsimp only [U, v]; linear_combination ha_div k - peToAniso3_div hh hu_div k
  have hU_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖U i k‖ ^ 2 := fun i ↦ by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
      (fun k ↦ ?_) (((ha_h3 i).mul_left 2).add ((hv_h3 i).mul_left 2))
    have h1 := norm_sub_le (a i k) (v i k)
    have h2 : ‖U i k‖ ^ 2 ≤ 2 * ‖a i k‖ ^ 2 + 2 * ‖v i k‖ ^ 2 := by
      dsimp only [U]
      nlinarith only [h1, sq_nonneg (‖a i k‖ - ‖v i k‖), norm_nonneg (a i k - v i k)]
    have hm := mul_le_mul_of_nonneg_left h2
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le
    linarith only [hm]
  have hU_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hU_h3 i)
  have hU_h1 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖U i k‖ ^ 2 :=
    fun i ↦ summable_modeWeight_mono (by decide : 1 ≤ 2) (hU_h2 i)
  have hU_l2 : ∀ i, Summable fun k ↦ ‖U i k‖ ^ 2 := fun i ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) (hU_h2 i)
  have hU_g2 : ∀ i, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k)
        (sq_nonneg _)) (hU_h3 i)
  have hU_f1 : ∀ i, Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖U i k‖ ^ 2 := fun i ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (fun k ↦ by
        have h1 : 1 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]
          exact one_le_pow₀ (by linarith only [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
        nlinarith only [mul_le_mul_of_nonneg_left h1
          (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k), sq_nonneg ‖U i k‖]) (hU_g2 i)
  have hU2_eq : U 2 = baroclinicCoeff L₁ L₂ h (anisoHoriz U) :=
    funext (eq_baroclinicCoeff_of_div3D_odd hh hU_div hU_odd2).2
  have hU2_0 : U 2 0 = 0 := by
    have h1 := hU_odd2 0
    have hmr : modeVertReflect (0 : Mode3) = 0 := by
      ext j; fin_cases j <;> simp [modeVertReflect_zero, modeVertReflect_one, modeVertReflect_two]
    rw [hmr] at h1
    linear_combination (1 / 2 : ℂ) * h1
  let r3 : Mode3 → ℂ := fun k ↦
    anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 2 k -
      baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) k
  obtain ⟨hr3_h1, hr3_bd⟩ := anisoDiff_res3_h1_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hM₃ hu_h4 hu3_le
  obtain ⟨hr3_in_s, hr3_in_bd⟩ :=
    aniso_w2_inner_zero_bound hL₁ hL₂ hh (by positivity : 0 < νmin / 4)
      (Or.inr hU2_0) hr3_h1 (hU_g2 2)
  obtain ⟨hD1_s, hD1_bd⟩ :=
    anisoDiff_convect_U_U_bound (ε := ε) hL₁ hL₂ hh hU_herm hU_odd2 hU_div hU_h3
  have hu_g2 : ∀ j : Fin 2, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖u j k‖ ^ 2 := fun j ↦ by
    fin_cases j
    · simpa only [Fin.zero_eta, v, peToAniso3_zero] using hv_g2 0
    · simpa only [Fin.mk_one, v, peToAniso3_one] using hv_g2 1
  have hv_g2_tot :
      (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 0 k‖ ^ 2) +
      (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 1 k‖ ^ 2) +
      (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2) ≤
      (1 + h ^ 2) * gPE := by
    have h01 : ∀ j : Fin 2,
        (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖u j k‖ ^ 2) ≤
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u j k‖ ^ 2 := fun j ↦
      (hu_g2 j).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 2 ≤ 3) k)
          (modeFreqSq_nonneg k)) (sq_nonneg _)) (hu_g3 j)
    dsimp only [gPE] at hv2_g2_le ⊢
    rw [Fin.sum_univ_two] at hv2_g2_le ⊢
    have hv0 : v 0 = u 0 := rfl
    have hv1 : v 1 = u 1 := rfl
    rw [hv0, hv1]; linarith only [h01 0, h01 1, hv2_g2_le]
  have hD2 : ∀ i : Fin 3,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re) ∧
      2 * epsCompWeight ε i * |∑' k, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re| ≤
        (νmin / 4) * (epsCompWeight ε i *
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2) +
        (120 * S * (1 + h ^ 2) / νmin) * gPE *
          (epsCompWeight ε i * ∑' k, modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2) := fun i ↦ by
    obtain ⟨hs, hsq⟩ := convect3DCoeff_w1_comm_sq_le
      (uh := anisoHoriz v) (u3 := v 2) (g := U i) hL₁ hL₂ hh
      (fun j k ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hu_herm, v])
      (peToAniso3_herm hu_herm 2)
      (fun k ↦ by simpa only [anisoHoriz_zero, anisoHoriz_one] using peToAniso3_div hh hu_div k)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hv_h2])
      (hv_h2 2)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hv_g2])
      (hv_g2 2) (hU_h2 i) (hU_g2 i)
    refine ⟨hs, ?_⟩
    set X := |∑' k, modeWeight L₁ L₂ h 2 k *
      (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re|
    set Gi := epsCompWeight ε i *
      ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2
    set Ei := epsCompWeight ε i * ∑' k, modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2
    have hGi_nn : 0 ≤ Gi := mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        (sq_nonneg _))
    have hEi_nn : 0 ≤ Ei := mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
    have hgPE_nn : 0 ≤ gPE := Finset.sum_nonneg fun j _ ↦
      tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le)
        (sq_nonneg _)
    simp only [anisoHoriz_zero, anisoHoriz_one] at hsq
    have hXsq : (2 * epsCompWeight ε i * X) ^ 2 ≤
        4 * ((νmin / 4) * Gi) * ((120 * S * (1 + h ^ 2) / νmin) * gPE * Ei) := by
      have h1 : (2 * epsCompWeight ε i * X) ^ 2 =
          4 * epsCompWeight ε i ^ 2 * (∑' k, modeWeight L₁ L₂ h 2 k *
            (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k *
              starRingEnd ℂ (U i k)).re) ^ 2 := by
        dsimp only [X]; rw [mul_pow, mul_pow, sq_abs]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * epsCompWeight ε i ^ 2)
      have h3 : 4 * epsCompWeight ε i ^ 2 * (30 * S *
            ((∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 0 k‖ ^ 2) +
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 1 k‖ ^ 2) +
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2)) *
            (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2) *
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2)) ≤
          120 * S * ((1 + h ^ 2) * gPE) * Gi * Ei := by
        have hrew : 4 * epsCompWeight ε i ^ 2 * (30 * S *
              ((∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 0 k‖ ^ 2) +
                (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 1 k‖ ^ 2) +
                (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2)) *
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2) *
              (∑' k, modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2)) =
            120 * S * ((∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 0 k‖ ^ 2) +
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 1 k‖ ^ 2) +
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2)) * Gi * Ei := by
          dsimp only [Gi, Ei]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv_g2_tot (by positivity)) hGi_nn) hEi_nn
      have h4 : 4 * ((νmin / 4) * Gi) * ((120 * S * (1 + h ^ 2) / νmin) * gPE * Ei) =
          120 * S * ((1 + h ^ 2) * gPE) * Gi * Ei := by field_simp [hν_pos.ne']
      exact (h2.trans h3).trans_eq h4.symm
    have h4 : (2 * epsCompWeight ε i * X) ^ 2 ≤
        ((νmin / 4) * Gi + (120 * S * (1 + h ^ 2) / νmin) * gPE * Ei) ^ 2 := by
      have hdiff : ((νmin / 4) * Gi + (120 * S * (1 + h ^ 2) / νmin) * gPE * Ei) ^ 2 -
          4 * ((νmin / 4) * Gi) * ((120 * S * (1 + h ^ 2) / νmin) * gPE * Ei) =
          ((νmin / 4) * Gi - (120 * S * (1 + h ^ 2) / νmin) * gPE * Ei) ^ 2 := by ring
      exact hXsq.trans (sub_nonneg.mp (hdiff ▸ sq_nonneg _))
    exact le_of_sq_le_sq h4 (add_nonneg (by positivity) (by positivity))
  have hU_h1_tot : (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 2 k‖ ^ 2) ≤ (1 + h ^ 2) * E := by
    have h12 : ∀ j : Fin 2, (∑' k, modeWeight L₁ L₂ h 1 k * ‖U j.castSucc k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 2 k * ‖U j.castSucc k‖ ^ 2 := fun j ↦
      (hU_h1 j.castSucc).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (modeWeight_mono_order (by decide : 1 ≤ 2) k) (sq_nonneg _)) (hU_h2 j.castSucc)
    have hUh_h2_le : (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2) ≤ E := by
      dsimp only [E]
      rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, one_mul, one_mul]
      have hU2_nn : 0 ≤ epsCompWeight ε 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2 :=
        mul_nonneg (epsCompWeight_nonneg ε 2)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      linarith only [hU2_nn]
    have hU2_h1_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 2 k‖ ^ 2) ≤ h ^ 2 * E := by
      rw [hU2_eq]
      have hU_g1 : ∀ j : Fin 2, Summable fun k ↦
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖anisoHoriz U j k‖ ^ 2 := fun j ↦
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le)
            (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k)
            (sq_nonneg _)) (by
              fin_cases j
              · simpa only [Fin.zero_eta, anisoHoriz_zero] using hU_h2 0
              · simpa only [Fin.mk_one, anisoHoriz_one] using hU_h2 1)
      have hb := (baroclinic_modeWeight_le_grad (L₁ := L₁) (L₂ := L₂) hh 1 (u := anisoHoriz U)
        hU_g1).2
      rw [Fin.sum_univ_two, anisoHoriz_zero, anisoHoriz_one] at hb
      have hg0 : Summable fun k ↦
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2 := by
        simpa only [anisoHoriz_zero] using hU_g1 0
      have hg1 : Summable fun k ↦
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2 := by
        simpa only [anisoHoriz_one] using hU_g1 1
      have hle0 : (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2 :=
        hg0.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k) (sq_nonneg _)) (hU_h2 0)
      have hle1 : (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2 :=
        hg1.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k) (sq_nonneg _)) (hU_h2 1)
      exact hb.trans (mul_le_mul_of_nonneg_left (by linarith only [hle0, hle1, hUh_h2_le])
        (sq_nonneg h))
    have h12_0 : (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2 := by
      simpa only [Fin.castSucc_zero] using h12 0
    have h12_1 : (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2 := by
      simpa only [Fin.castSucc_one] using h12 1
    linarith only [h12_0, h12_1, hUh_h2_le, hU2_h1_le]
  have hD3 : ∀ i : Fin 3,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re) ∧
      2 * epsCompWeight ε i * |∑' k, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re| ≤
        (νmin / 4) * (epsCompWeight ε i *
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2) +
        (4 / νmin) * C_P *
          (if i = 2 then 12 * S * (2 + h ^ 2) * h ^ 2
            else 24 * S * (1 + h ^ 2)) * gPE * E := by
    intro i
    have hzero : convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) 0 = 0 :=
      convect3DCoeff_zero_eq_zero_of_div3D
        (by simpa [anisoHoriz_zero, anisoHoriz_one] using hU_div)
        (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_l2])
        (hU_l2 2) (hv_f1 i)
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (epsCompWeight_nonneg ε j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
    have hgPE_nn : 0 ≤ gPE := Finset.sum_nonneg fun j _ ↦
      tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le)
        (sq_nonneg _)
    have hD3_horiz : ∀ j : Fin 2,
        Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (u j) k‖ ^ 2) ∧
        (∑' k, modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (u j) k‖ ^ 2) ≤
          24 * S * (1 + h ^ 2) * gPE * E := fun j ↦ by
      obtain ⟨hs, hbd⟩ := convect3DCoeff_h1_bound_l2_h3 (uh := anisoHoriz U) (u3 := U 2)
        (g := u j) hL₁ hL₂ hh
        (fun m ↦ by fin_cases m <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_h1])
        (hU_h1 2) (hu_g3 j)
      refine ⟨hs, ?_⟩
      simp only [anisoHoriz_zero, anisoHoriz_one] at hbd
      have hl2_le : (∑' k, ‖U 0 k‖ ^ 2) + (∑' k, ‖U 1 k‖ ^ 2) + (∑' k, ‖U 2 k‖ ^ 2) ≤
          (1 + h ^ 2) * E := by
        have h01 : ∀ m : Fin 3, (∑' k, ‖U m k‖ ^ 2) ≤
            ∑' k, modeWeight L₁ L₂ h 1 k * ‖U m k‖ ^ 2 := fun m ↦
          (hU_l2 m).tsum_le_tsum (fun k ↦ by
            have h1 : 1 ≤ modeWeight L₁ L₂ h 1 k := by
              rw [modeWeight_def, pow_one]
              linarith only [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
            nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖U m k‖)]) (hU_h1 m)
        linarith only [h01 0, h01 1, h01 2, hU_h1_tot]
      have hg3_le : (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u j k‖ ^ 2) ≤
          gPE :=
        Finset.single_le_sum
          (f := fun m ↦ ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u m k‖ ^ 2)
          (fun m _ ↦ tsum_nonneg fun k ↦ mul_nonneg
            (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le) (sq_nonneg _))
          (Finset.mem_univ j)
      have hg2_le : (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖u j k‖ ^ 2) ≤
          gPE :=
        ((hu_g2 j).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 2 ≤ 3) k)
            (modeFreqSq_nonneg k)) (sq_nonneg _)) (hu_g3 j)).trans hg3_le
      have h1 := mul_le_mul hU_h1_tot hg2_le
        (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
          (sq_nonneg _)) (by positivity)
      have h2 := mul_le_mul hl2_le hg3_le
        (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le)
          (sq_nonneg _)) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 12 * S)
      dsimp only [S] at h3 ⊢
      linarith only [hbd, h3]
    have hch1 : Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k‖ ^ 2) ∧
        epsCompWeight ε i * (∑' k, modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k‖ ^ 2) ≤
        (if i = 2 then 12 * S * (2 + h ^ 2) * h ^ 2
          else 24 * S * (1 + h ^ 2)) * gPE * E := by
      fin_cases i
      · simpa only [Fin.zero_eta, epsCompWeight_zero, one_mul, Fin.reduceEq, ↓reduceIte, v,
          peToAniso3_zero] using hD3_horiz 0
      · simpa only [Fin.mk_one, epsCompWeight_one, one_mul, Fin.reduceEq, ↓reduceIte, v,
          peToAniso3_one] using hD3_horiz 1
      · obtain ⟨hs, hbd⟩ := convect3DCoeff_h1_bound_h1_h2 (uh := anisoHoriz U) (u3 := U 2)
          (g := v 2) hL₁ hL₂ hh
          (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_h2])
          (hU_h2 2) hv2_g2
        refine ⟨hs, ?_⟩
        simp only [Fin.reduceFinMk, epsCompWeight_two, ↓reduceIte, anisoHoriz_zero,
          anisoHoriz_one] at hbd ⊢
        have hεsq_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
        have hεU_h2 : ε ^ 2 * ((∑' k, modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2)) ≤ E := by
          dsimp only [E]
          rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
            one_mul, one_mul]
          have hn0 : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2 :=
            tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
          have hn1 : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2 :=
            tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
          nlinarith only [hεsq_le1, hn0, hn1]
        have hU1_nn : 0 ≤ (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 2 k‖ ^ 2) :=
          add_nonneg (add_nonneg
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)))
            (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
        have hεU_h1 : ε ^ 2 * ((∑' k, modeWeight L₁ L₂ h 1 k * ‖U 0 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 1 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 1 k * ‖U 2 k‖ ^ 2)) ≤ (1 + h ^ 2) * E :=
          (mul_le_of_le_one_left hU1_nn hεsq_le1).trans hU_h1_tot
        have hv2_g1 : Summable fun k ↦
            modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖v 2 k‖ ^ 2 :=
          Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le)
              (sq_nonneg _))
            (fun k ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 1 ≤ 2) k)
                (modeFreqSq_nonneg k)) (sq_nonneg _)) hv2_g2
        have hv2_g1_le : (∑' k,
            modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖v 2 k‖ ^ 2) ≤ h ^ 2 * gPE :=
          (hv2_g1.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 1 ≤ 2) k)
              (modeFreqSq_nonneg k)) (sq_nonneg _)) hv2_g2).trans hv2_g2_le
        have h1 := mul_le_mul hεU_h1 hv2_g2_le
          (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
            (sq_nonneg _)) (by positivity)
        have h2 := mul_le_mul hεU_h2 hv2_g1_le
          (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le)
            (sq_nonneg _)) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left hbd (sq_nonneg ε)
        have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 12 * S)
        dsimp only [S] at h4 ⊢
        linarith only [h3, h4]
    obtain ⟨hs_in, hbd_in⟩ :=
      aniso_w2_inner_zero_bound hL₁ hL₂ hh (by positivity : 0 < νmin / 4)
        (Or.inl hzero) hch1.1 (hU_g2 i)
    refine ⟨hs_in, ?_⟩
    have hm := mul_le_mul_of_nonneg_left hbd_in (epsCompWeight_nonneg ε i)
    have hinv : (νmin / 4)⁻¹ = 4 / νmin := by field_simp [hν_pos.ne']
    rw [hinv] at hm
    have h2 := mul_le_mul_of_nonneg_left hch1.2 (by positivity : 0 ≤ (4 / νmin) * C_P)
    have hhm : 2 * epsCompWeight ε i * |∑' k, modeWeight L₁ L₂ h 2 k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re| ≤
        (νmin / 4) * (epsCompWeight ε i *
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2) +
        (4 / νmin) * C_P * (epsCompWeight ε i * ∑' k, modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k‖ ^ 2) := by
      dsimp only [C_P]
      convert hm using 1 <;> ring
    exact hhm.trans ((add_le_add le_rfl h2).trans_eq (by ring))
  have hvisc_s : ∀ i : Fin 3, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k *
        starRingEnd ℂ (U i k)).re := fun i ↦ by
    have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
    refine Summable.of_norm_bounded ((hU_g2 i).mul_left νmax) fun k ↦ ?_
    have heq : (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k * starRingEnd ℂ (U i k)).re =
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖U i k‖ ^ 2) := by
      have hmul : U i k * starRingEnd ℂ (U i k) = ((‖U i k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hmul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (modeWeight_pos 2 k).le, abs_neg,
      abs_of_nonneg (mul_nonneg (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)
        (sq_nonneg _))]
    have hvc : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeFreqSq L₁ L₂ h k :=
      anisoViscCoeff_le_max_mul_modeFreqSq L₁ L₂ h k
    have h1 := mul_le_mul_of_nonneg_right hvc (sq_nonneg ‖U i k‖)
    have h2 := mul_le_mul_of_nonneg_left h1
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    linarith only [h2]
  have hcor_s : ∀ i : Fin 3, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k *
        (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re := fun i ↦ by
    refine Summable.of_norm_bounded ((((hU_h2 0).add (hU_h2 1)).add (hU_h2 i)).mul_left |γ|)
      fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (modeWeight_pos 2 k).le]
    have hre : |(coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re| ≤
        ‖coriolis3DCoeff γ U i k‖ * ‖U i k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    have hcb : ‖coriolis3DCoeff γ U i k‖ ≤ |γ| * (‖U 0 k‖ + ‖U 1 k‖) := by
      fin_cases i
      · simp only [Fin.zero_eta, coriolis3DCoeff_zero, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_eq_abs]
        nlinarith only [abs_nonneg γ, norm_nonneg (U 0 k)]
      · simp only [Fin.mk_one, coriolis3DCoeff_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith only [abs_nonneg γ, norm_nonneg (U 1 k)]
      · simp only [Fin.reduceFinMk, coriolis3DCoeff_two, norm_zero]
        exact mul_nonneg (abs_nonneg γ) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have h2 : (‖U 0 k‖ + ‖U 1 k‖) * ‖U i k‖ ≤ ‖U 0 k‖ ^ 2 + ‖U 1 k‖ ^ 2 + ‖U i k‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖U 0 k‖ - ‖U i k‖), sq_nonneg (‖U 1 k‖ - ‖U i k‖)]
    have h3 : ‖coriolis3DCoeff γ U i k‖ * ‖U i k‖ ≤
        |γ| * (‖U 0 k‖ ^ 2 + ‖U 1 k‖ ^ 2 + ‖U i k‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right hcb (norm_nonneg _)).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg γ))
    have h4 := mul_le_mul_of_nonneg_left (hre.trans h3)
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    linarith only [h4]
  have hconv_split : ∀ (i : Fin 3) (k : Mode3),
      convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k -
        convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (v i) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k := fun i k ↦ by
    have ha_h : anisoHoriz a = anisoHoriz v + anisoHoriz U := by
      ext j m; fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, U]
    have ha2 : a 2 = v 2 + U 2 := funext fun m ↦ by simp [U]
    have hai : a i = v i + U i := funext fun m ↦ by simp [U]
    have ha_l2 : ∀ j : Fin 3, Summable fun m ↦ ‖a j m‖ ^ 2 := fun j ↦ by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (Nat.zero_le 3) (ha_h3 j)
    have h1 := convect3DCoeff_add_right (L₁ := L₁) (L₂ := L₂) (h := h)
      (uh := anisoHoriz a) (u3 := a 2) (g₁ := v i) (g₂ := U i)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, ha_l2])
      (ha_l2 2) (hv_f1 i) (hU_f1 i) k
    have h2 := convect3DCoeff_add_vel (L₁ := L₁) (L₂ := L₂) (h := h)
      (uh₁ := anisoHoriz v) (uh₂ := anisoHoriz U) (u3₁ := v 2) (u3₂ := U 2) (g := v i)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hv_l2])
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_l2])
      (hv_l2 2) (hU_l2 2) (hv_f1 i) k
    have h3 := convect3DCoeff_add_vel (L₁ := L₁) (L₂ := L₂) (h := h)
      (uh₁ := anisoHoriz v) (uh₂ := anisoHoriz U) (u3₁ := v 2) (u3₂ := U 2) (g := U i)
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hv_l2])
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hU_l2])
      (hv_l2 2) (hU_l2 2) (hU_f1 i) k
    rw [hai, h1, ha_h, ha2, h2, h3]; ring
  have hterm_eq : ∀ k : Mode3,
      (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        ((anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
          peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
          starRingEnd ℂ (U i k)).re)) =
      (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k * starRingEnd ℂ (U i k)).re)) -
      (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re)) -
      (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re)) -
      (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re)) -
      (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re)) +
      ε ^ 2 * (modeWeight L₁ L₂ h 2 k * (r3 k * starRingEnd ℂ (U 2 k)).re) := fun k ↦ by
    have hid := congrArg Complex.re
      (anisoDiff_epsInner_identity (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
        hh hε0 ha_div ha_odd2 hu_even hu_div k)
    simp only [← Complex.ofReal_pow, mul_assoc, Complex.add_re, Complex.re_sum,
      Complex.re_ofReal_mul] at hid
    have hrew_raw : ∀ i : Fin 3,
        anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i k - anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v i k =
          -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k - coriolis3DCoeff γ U i k -
            convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k -
            convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k -
            convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k := fun i ↦ by
      simp only [anisoRawTerm_apply]
      have hcor : coriolis3DCoeff γ a i k - coriolis3DCoeff γ v i k =
          coriolis3DCoeff γ U i k := by
        fin_cases i <;>
          simp [coriolis3DCoeff_zero, coriolis3DCoeff_one, coriolis3DCoeff_two, U] <;> ring
      have hcs := hconv_split i k
      dsimp only [U] at hcor hcs ⊢
      linear_combination -hcor - hcs
    have hmul_w : modeWeight L₁ L₂ h 2 k * (∑ i : Fin 3, epsCompWeight ε i *
          ((anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
            peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
            starRingEnd ℂ (U i k)).re) =
        modeWeight L₁ L₂ h 2 k * ((∑ i : Fin 3, epsCompWeight ε i *
          ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i k -
            anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v i k) * starRingEnd ℂ (U i k)).re) +
          ε ^ 2 * (r3 k * starRingEnd ℂ (U 2 k)).re) := by
      congr 1
    rw [Finset.mul_sum] at hmul_w
    have hL : (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
          ((anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
            peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
            starRingEnd ℂ (U i k)).re)) =
        ∑ i : Fin 3, modeWeight L₁ L₂ h 2 k * (epsCompWeight ε i *
          ((anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
            peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
            starRingEnd ℂ (U i k)).re) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hL, hmul_w, mul_add, Finset.mul_sum]
    have hR : (∑ i : Fin 3, modeWeight L₁ L₂ h 2 k * (epsCompWeight ε i *
          ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i k -
            anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v i k) * starRingEnd ℂ (U i k)).re)) =
        (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
          (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k * starRingEnd ℂ (U i k)).re)) -
        (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
          (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re)) -
        (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re)) -
        (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re)) -
        (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
          (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re)) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrew_raw i]
      simp only [sub_mul, Complex.sub_re]; ring
    rw [hR]; ring
  have hsum_comm : ∀ (F : Fin 3 → Mode3 → ℝ), (∀ i, Summable (F i)) →
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, F i k) =
        ∑' k : Mode3, ∑ i : Fin 3, epsCompWeight ε i * F i k := fun F hF ↦ by
    have h1 : ∀ i, epsCompWeight ε i * ∑' k, F i k = ∑' k, epsCompWeight ε i * F i k :=
      fun i ↦ tsum_mul_left.symm
    simp_rw [h1]
    exact (Summable.tsum_finsetSum fun i _ ↦ (hF i).mul_left _).symm
  have hsplit_tsum : (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        ((anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k -
          peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u) i k) *
          starRingEnd ℂ (U i k)).re) =
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k * starRingEnd ℂ (U i k)).re) -
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re) -
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re) -
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re) -
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re) +
      ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (r3 k * starRingEnd ℂ (U 2 k)).re := by
    have sA : Summable fun k ↦ ∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k * starRingEnd ℂ (U i k)).re) :=
      summable_sum fun i _ ↦ (hvisc_s i).mul_left _
    have sB : Summable fun k ↦ ∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re) :=
      summable_sum fun i _ ↦ (hcor_s i).mul_left _
    have sC : Summable fun k ↦ ∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re) :=
      summable_sum fun i _ ↦ (hD1_s i).mul_left _
    have sD : Summable fun k ↦ ∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re) :=
      summable_sum fun i _ ↦ ((hD2 i).1).mul_left _
    have sE : Summable fun k ↦ ∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re) :=
      summable_sum fun i _ ↦ ((hD3 i).1).mul_left _
    have sR : Summable fun k ↦ ε ^ 2 * (modeWeight L₁ L₂ h 2 k *
        (r3 k * starRingEnd ℂ (U 2 k)).re) := hr3_in_s.mul_left _
    rw [hsum_comm _ hsum_lhs, hsum_comm _ hvisc_s, hsum_comm _ hcor_s, hsum_comm _ hD1_s,
      hsum_comm _ (fun i ↦ (hD2 i).1), hsum_comm _ (fun i ↦ (hD3 i).1)]
    have heq_f := funext hterm_eq
    rw [heq_f, (((sA.sub sB).sub sC).sub sD).sub sE |>.tsum_add sR,
      ((sA.sub sB).sub sC).sub sD |>.tsum_sub sE,
      (sA.sub sB).sub sC |>.tsum_sub sD,
      (sA.sub sB).tsum_sub sC, sA.tsum_sub sB, tsum_mul_left]
  rw [hsplit_tsum]
  have hneg_abs_le : ∀ F : Fin 3 → ℝ,
      -(2 * ∑ i : Fin 3, epsCompWeight ε i * F i) ≤
        ∑ i : Fin 3, 2 * epsCompWeight ε i * |F i| := fun F ↦ by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hm := mul_le_mul_of_nonneg_left (neg_le_abs (F i))
      (mul_nonneg zero_le_two (epsCompWeight_nonneg ε i))
    linarith only [hm]
  have hA_le : 2 * (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k * starRingEnd ℂ (U i k)).re) ≤
      -2 * νmin * D := by
    have hi : ∀ i : Fin 3,
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
          (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k * starRingEnd ℂ (U i k)).re) ≤
        -νmin * ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2 :=
      fun i ↦ by
        rw [← tsum_mul_left]
        refine (hvisc_s i).tsum_le_tsum (fun k ↦ ?_) ((hU_g2 i).mul_left (-νmin))
        have heq : (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * U i k *
              starRingEnd ℂ (U i k)).re =
            -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖U i k‖ ^ 2) := by
          have hmul : U i k * starRingEnd ℂ (U i k) = ((‖U i k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [mul_assoc, hmul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
        rw [heq]
        have hvc : νmin * modeFreqSq L₁ L₂ h k ≤ anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k :=
          min_mul_modeFreqSq_le_anisoViscCoeff L₁ L₂ h k
        have hm := mul_le_mul_of_nonneg_right hvc (sq_nonneg ‖U i k‖)
        have hm2 := mul_le_mul_of_nonneg_left hm
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
        linarith only [hm2]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hi i) (epsCompWeight_nonneg ε i)
    have hrew : (∑ i : Fin 3, epsCompWeight ε i * (-νmin *
          ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U i k‖ ^ 2)) =
        -νmin * D := by
      dsimp only [D]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith only [hsum, hrew]
  have hB_eq : (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re) = 0 := by
    rw [hsum_comm _ hcor_s]
    have h0 : ∀ k : Mode3, (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
          (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re)) = 0 := fun k ↦ by
      have hc0 := coriolis3DCoeff_epsInner_re_eq_zero γ ε U k
      have hfac : (∑ i : Fin 3, epsCompWeight ε i * (modeWeight L₁ L₂ h 2 k *
            (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re)) =
          modeWeight L₁ L₂ h 2 k * ∑ i : Fin 3, epsCompWeight ε i *
            (coriolis3DCoeff γ U i k * starRingEnd ℂ (U i k)).re := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, hc0, mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hC_le : -(2 * ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (U i) k * starRingEnd ℂ (U i k)).re) ≤
      K_nl * Real.sqrt E * D :=
    (hneg_abs_le _).trans hD1_bd
  have hD2_le : -(2 * ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz v) (v 2) (U i) k * starRingEnd ℂ (U i k)).re) ≤
      (νmin / 4) * D + (120 * S * (1 + h ^ 2) / νmin) * gPE * E := by
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hD2 i).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    exact (hneg_abs_le _).trans h2
  have hD3_le : -(2 * ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz U) (U 2) (v i) k * starRingEnd ℂ (U i k)).re) ≤
      (νmin / 4) * D +
        (4 / νmin) * C_P * (48 * S * (1 + h ^ 2) + 12 * S * (2 + h ^ 2) * h ^ 2) * gPE * E := by
    have h20 := (hD3 0).2
    have h21 := (hD3 1).2
    have h22 := (hD3 2).2
    simp only [show ((0 : Fin 3) = 2) = False by decide,
      show ((1 : Fin 3) = 2) = False by decide, ↓reduceIte] at h20 h21 h22
    have hD_exp : D = epsCompWeight ε 0 *
          (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 0 k‖ ^ 2) +
        epsCompWeight ε 1 *
          (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 1 k‖ ^ 2) +
        epsCompWeight ε 2 *
          (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2) :=
      Fin.sum_univ_three _
    refine (hneg_abs_le _).trans ?_
    rw [Fin.sum_univ_three, hD_exp]
    exact (add_le_add (add_le_add h20 h21) h22).trans_eq (by ring)
  have hR_le : 2 * (ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (r3 k * starRingEnd ℂ (U 2 k)).re) ≤
      (νmin / 4) * D + ε ^ 2 * (C_b1 * gPE + C_b2 * dtPE) := by
    have h1 : 2 * (ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * (r3 k * starRingEnd ℂ (U 2 k)).re) ≤
        ε ^ 2 * (2 * |∑' k, modeWeight L₁ L₂ h 2 k * (r3 k * starRingEnd ℂ (U 2 k)).re|) := by
      have hm := mul_le_mul_of_nonneg_left
        (le_abs_self (∑' k, modeWeight L₁ L₂ h 2 k * (r3 k * starRingEnd ℂ (U 2 k)).re))
        (by positivity : 0 ≤ 2 * ε ^ 2)
      linarith only [hm]
    have h2 := mul_le_mul_of_nonneg_left hr3_in_bd (sq_nonneg ε)
    have hinv : (νmin / 4)⁻¹ = 4 / νmin := by field_simp [hν_pos.ne']
    rw [hinv] at h2
    have hD2_le' : ε ^ 2 * (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2) ≤
        D :=
      Finset.single_le_sum
        (f := fun j ↦ epsCompWeight ε j *
          ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U j k‖ ^ 2)
        (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
          (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
            (sq_nonneg _))) (Finset.mem_univ 2)
    have h3 := mul_le_mul_of_nonneg_left hr3_bd (by positivity : 0 ≤ ε ^ 2 * ((4 / νmin) * C_P))
    have h4 := mul_le_mul_of_nonneg_left hD2_le' (by positivity : 0 ≤ νmin / 4)
    have h2' : ε ^ 2 * (2 * |∑' k, modeWeight L₁ L₂ h 2 k * (r3 k * starRingEnd ℂ (U 2 k)).re|) ≤
        (νmin / 4) * (ε ^ 2 * ∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U 2 k‖ ^ 2) +
        ε ^ 2 * ((4 / νmin) * C_P) * ∑' k, modeWeight L₁ L₂ h 1 k * ‖r3 k‖ ^ 2 := by
      dsimp only [C_P]
      convert h2 using 1; ring
    exact (h1.trans h2').trans
      ((add_le_add h4 h3).trans_eq (by dsimp only [C_b1, C_b2, C_P, S, νmax]; ring))
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (epsCompWeight_nonneg ε j)
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        (sq_nonneg _))
  have hCa_eq : (120 * S * (1 + h ^ 2) / νmin) * gPE * E +
      (4 / νmin) * C_P * (48 * S * (1 + h ^ 2) + 12 * S * (2 + h ^ 2) * h ^ 2) * gPE * E =
      C_a * gPE * E := by
    dsimp only [C_a]; field_simp [hν_pos.ne']
  have hD_neg : -2 * νmin * D + (νmin / 4) * D + (νmin / 4) * D + (νmin / 4) * D ≤ -νmin * D := by
    have hdiff : -νmin * D - (-2 * νmin * D + (νmin / 4) * D + (νmin / 4) * D + (νmin / 4) * D) =
        (1 / 4 : ℝ) * νmin * D := by ring
    exact sub_nonneg.mp (hdiff ▸ by positivity)
  have hcomb := add_le_add (add_le_add (add_le_add (add_le_add hA_le hC_le) hD2_le) hD3_le) hR_le
  have hstep : (-2 * νmin * D + K_nl * Real.sqrt E * D +
      ((νmin / 4) * D + (120 * S * (1 + h ^ 2) / νmin) * gPE * E) +
      ((νmin / 4) * D +
        (4 / νmin) * C_P * (48 * S * (1 + h ^ 2) + 12 * S * (2 + h ^ 2) * h ^ 2) * gPE * E) +
      ((νmin / 4) * D + ε ^ 2 * (C_b1 * gPE + C_b2 * dtPE))) ≤
      -νmin * D + C_a * gPE * E + K_nl * Real.sqrt E * D +
        ε ^ 2 * (C_b1 * gPE + C_b2 * dtPE) := by
    rw [← hCa_eq]
    have hadd := add_le_add_right (add_le_add_right (add_le_add_right hD_neg
      ((120 * S * (1 + h ^ 2) / νmin) * gPE * E +
        (4 / νmin) * C_P * (48 * S * (1 + h ^ 2) + 12 * S * (2 + h ^ 2) * h ^ 2) * gPE * E))
      (K_nl * Real.sqrt E * D)) (ε ^ 2 * (C_b1 * gPE + C_b2 * dtPE))
    convert hadd using 1 <;> ring
  rw [hB_eq]
  convert hcomb.trans hstep using 1
  ring

end AnisoDiffPointwise

/-! ### 2. Measurability and $H^1$ raw-RHS helpers -/

section AnisoRawH1Helpers

/-- Measurability of an a.e. summable `Mode3`-indexed series from mode-wise measurability. -/
theorem aestronglyMeasurable_tsum_of_modeBox {T : ℝ} {f : ℝ → Mode3 → ℝ}
    (hf_meas : ∀ k : Mode3, AEStronglyMeasurable (fun s ↦ f s k) (volume.restrict (Icc 0 T)))
    (hf_sum : ∀ᵐ s ∂volume.restrict (Icc 0 T), Summable (f s)) :
    AEStronglyMeasurable (fun s ↦ ∑' k : Mode3, f s k) (volume.restrict (Icc 0 T)) := by
  have hpart : ∀ N : ℕ, AEStronglyMeasurable (fun s ↦ ∑ k ∈ modeBox N, f s k)
      (volume.restrict (Icc 0 T)) :=
    fun N ↦ Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦ hf_meas k
  refine aestronglyMeasurable_of_tendsto_ae atTop hpart ?_
  filter_upwards [hf_sum] with s hs
  exact tendsto_sum_modeBox hs

/-- Spectral $H^1$ estimate for the unprojected 3D anisotropic right-hand side `anisoRawTerm`. -/
theorem anisoRawTerm_h1_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h Bw : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hBw : 0 ≤ Bw)
    {w : Fin 3 → Mode3 → ℂ}
    (hw3 : ∀ m : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖w m k‖ ^ 2)
    (hw2_le : ∀ m : Fin 3, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖w m k‖ ^ 2) ≤ Bw)
    (j : Fin 3) :
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    let S : ℝ := sobolevConst L₁ L₂ h
    let H3 : ℝ := ∑ m : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖w m k‖ ^ 2
    (Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h w j k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h w j k‖ ^ 2) ≤
      3 * ((νmax ^ 2 + γ ^ 2 + 36 * S * Bw) * H3 + 36 * S * Bw ^ 2) := by
  intro νmax S H3
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hH3_nn : 0 ≤ H3 := Finset.sum_nonneg fun m _ ↦
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
  have hw2 : ∀ m : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖w m k‖ ^ 2 :=
    fun m ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hw3 m)
  have hw1 : ∀ m : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖w m k‖ ^ 2 :=
    fun m ↦ summable_modeWeight_mono (by decide : 1 ≤ 2) (hw2 m)
  have hw1_le : ∀ m : Fin 3, (∑' k, modeWeight L₁ L₂ h 1 k * ‖w m k‖ ^ 2) ≤ Bw := fun m ↦
    ((hw1 m).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (modeWeight_mono_order (by decide : 1 ≤ 2) k) (sq_nonneg _)) (hw2 m)).trans (hw2_le m)
  have hw_g2 : Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖w j k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k)
        (sq_nonneg _)) (hw3 j)
  have hw_g2_le : (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖w j k‖ ^ 2) ≤ H3 :=
    (hw_g2.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k) (sq_nonneg _)) (hw3 j)).trans
      (Finset.single_le_sum (f := fun m ↦ ∑' k, modeWeight L₁ L₂ h 3 k * ‖w m k‖ ^ 2)
        (fun m _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        (Finset.mem_univ j))
  have hw_g1 : Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖w j k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le)
        (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k)
        (sq_nonneg _)) (hw2 j)
  have hw_g1_le : (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖w j k‖ ^ 2) ≤ Bw :=
    (hw_g1.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k) (sq_nonneg _)) (hw2 j)).trans (hw2_le j)
  have hvisc_pt : ∀ k, modeWeight L₁ L₂ h 1 k *
        ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * w j k‖ ^ 2 ≤
      νmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖w j k‖ ^ 2) := fun k ↦ by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg
      (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k), mul_pow]
    have hvc : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤ νmax ^ 2 * modeFreqSq L₁ L₂ h k ^ 2 := by
      have h1 := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
      have h2 := pow_le_pow_left₀ (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k) h1 2
      simpa only [mul_pow] using h2
    have hmw : modeWeight L₁ L₂ h 1 k * modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 3 k := by
      have h1 := modeFreqSq_mul_modeWeight_le L₁ L₂ h 1 k
      have h2 := modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k
      have h3 := mul_le_mul_of_nonneg_left h1 (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
      nlinarith
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvc (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le)
      (sq_nonneg ‖w j k‖)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmw (sq_nonneg νmax)) (sq_nonneg ‖w j k‖)
    linarith
  have hvisc_s : Summable fun k ↦ modeWeight L₁ L₂ h 1 k *
      ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * w j k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
      hvisc_pt ((hw3 j).mul_left (νmax ^ 2))
  have hvisc_le : (∑' k, modeWeight L₁ L₂ h 1 k *
        ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * w j k‖ ^ 2) ≤ νmax ^ 2 * H3 := by
    have h1 := hvisc_s.tsum_le_tsum hvisc_pt ((hw3 j).mul_left (νmax ^ 2))
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m ↦ ∑' k, modeWeight L₁ L₂ h 3 k * ‖w m k‖ ^ 2)
        (fun m _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        (Finset.mem_univ j)) (sq_nonneg νmax))
  have hcor_pt : ∀ k, modeWeight L₁ L₂ h 1 k * ‖coriolis3DCoeff γ w j k‖ ^ 2 ≤
      γ ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖w 0 k‖ ^ 2 +
        modeWeight L₁ L₂ h 3 k * ‖w 1 k‖ ^ 2) := fun k ↦ by
    have hc : ‖coriolis3DCoeff γ w j k‖ ^ 2 ≤ γ ^ 2 * (‖w 0 k‖ ^ 2 + ‖w 1 k‖ ^ 2) := by
      fin_cases j
      · simp only [Fin.zero_eta, coriolis3DCoeff_zero, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith only [sq_nonneg γ, sq_nonneg ‖w 0 k‖]
      · simp only [Fin.mk_one, coriolis3DCoeff_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith only [sq_nonneg γ, sq_nonneg ‖w 1 k‖]
      · simp only [Fin.reduceFinMk, coriolis3DCoeff_two, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        positivity
    have h1 := mul_le_mul_of_nonneg_left hc (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
    have h13 := modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h) (by decide : 1 ≤ 3) k
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h13 (sq_nonneg γ))
      (add_nonneg (sq_nonneg ‖w 0 k‖) (sq_nonneg ‖w 1 k‖))
    linarith
  have hcor_s : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖coriolis3DCoeff γ w j k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
      hcor_pt (((hw3 0).add (hw3 1)).mul_left (γ ^ 2))
  have hcor_le : (∑' k, modeWeight L₁ L₂ h 1 k * ‖coriolis3DCoeff γ w j k‖ ^ 2) ≤ γ ^ 2 * H3 := by
    have h1 := hcor_s.tsum_le_tsum hcor_pt (((hw3 0).add (hw3 1)).mul_left (γ ^ 2))
    rw [tsum_mul_left, (hw3 0).tsum_add (hw3 1)] at h1
    have hsum01 : (∑' k, modeWeight L₁ L₂ h 3 k * ‖w 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 3 k * ‖w 1 k‖ ^ 2) ≤ H3 := by
      dsimp only [H3]; rw [Fin.sum_univ_three]
      have h2_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 3 k * ‖w 2 k‖ ^ 2 :=
        tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
      linarith only [h2_nn]
    exact h1.trans (mul_le_mul_of_nonneg_left hsum01 (sq_nonneg γ))
  obtain ⟨hconv_s, hconv_raw⟩ := convect3DCoeff_h1_bound_h1_h2 (uh := anisoHoriz w) (u3 := w 2)
    (g := w j) hL₁ hL₂ hh
    (fun m ↦ by
      fin_cases m
      · simpa only [Fin.zero_eta, anisoHoriz_zero] using hw2 0
      · simpa only [Fin.mk_one, anisoHoriz_one] using hw2 1) (hw2 2) hw_g2
  have hconv_le : (∑' k, modeWeight L₁ L₂ h 1 k *
        ‖convect3DCoeff L₁ L₂ h (anisoHoriz w) (w 2) (w j) k‖ ^ 2) ≤
      36 * S * Bw * H3 + 36 * S * Bw ^ 2 := by
    have h1 : (∑' k, modeWeight L₁ L₂ h 1 k * ‖anisoHoriz w 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖anisoHoriz w 1 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖w 2 k‖ ^ 2) ≤ 3 * Bw := by
      simp only [anisoHoriz_zero, anisoHoriz_one]
      linarith only [hw1_le 0, hw1_le 1, hw1_le 2]
    have h2 : (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz w 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz w 1 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖w 2 k‖ ^ 2) ≤ 3 * Bw := by
      simp only [anisoHoriz_zero, anisoHoriz_one]
      linarith only [hw2_le 0, hw2_le 1, hw2_le 2]
    have hp1 := mul_le_mul h1 hw_g2_le
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
        (sq_nonneg _)) (by positivity)
    have hp2 := mul_le_mul h2 hw_g1_le
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le)
        (sq_nonneg _)) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity : 0 ≤ 12 * S)
    linarith only [hconv_raw.trans h3]
  have hpt : ∀ k, modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h w j k‖ ^ 2 ≤
      3 * (modeWeight L₁ L₂ h 1 k * ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * w j k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖coriolis3DCoeff γ w j k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz w) (w 2) (w j) k‖ ^ 2) := fun k ↦ by
    rw [anisoRawTerm_apply]
    set z₀ : ℂ := -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * w j k
    set z₁ : ℂ := coriolis3DCoeff γ w j k
    set z₂ : ℂ := convect3DCoeff L₁ L₂ h (anisoHoriz w) (w 2) (w j) k
    have hn : ‖z₀ - z₁ - z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hsq : ‖z₀ - z₁ - z₂‖ ^ 2 ≤ 3 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith only [h1, sq_nonneg (‖z₀‖ - ‖z₁‖), sq_nonneg (‖z₀‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₂‖)]
    have hm := mul_le_mul_of_nonneg_left hsq
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
    linarith only [hm]
  have hdom := ((hvisc_s.add hcor_s).add hconv_s).mul_left 3
  have hs := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
    hpt hdom
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, (hvisc_s.add hcor_s).tsum_add hconv_s, hvisc_s.tsum_add hcor_s] at hle
  linarith only [hle, hvisc_le, hcor_le, hconv_le]


end AnisoRawH1Helpers

end TauCeti.PDE

end

end
