module

public import PaperLib.Analysis.PrimitiveEquations.LaplacianStep

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Cao–Titi Stage 4: Global `H²` and `L²(0, T; H³)` Bounds for Spectral PE Solutions

This module completes the uniform-in-`T` Cao–Titi a priori regularity hierarchy for spectral local
strong solutions `IsSpectralPELocalSol` of the 3D viscous periodic primitive equations:

1. **Stage 4 (`peLocalSol_h2_bound`)**: uniform-in-`T` bounds on `sup_{t ∈ [0, T]} ‖Δ v(t)‖₂²` and
   `∫₀ᵀ ‖∇ Δ v‖₂²`, proved by extending `peStage4_conv_h1_of_supp` from finite-mode truncations to
   all `H⁴` velocity profiles via dominated convergence and `gronwall_integral_with_dissipation`.
2. **Stage 5 (`peLocalSol_h3_bound`)**: uniform-in-`T` bounds on `sup_{t ∈ [0, T]} ‖∇ Δ v(t)‖₂²`
   and `∫₀ᵀ ‖Δ² v‖₂²` via the sharp derivative-weighted `H²` algebra estimate.
3. **Global a priori bundle (`peLocalSol_global_aPriori`)**: uniform-in-`T` constants `M₃` and
   `C_glob` controlling `sup ‖a‖_{H³}²`, `∫₀ᵀ ‖∇ a‖_{H³}²`, and the zero-mean `∫₀ᵀ ‖∂_t a‖_{H²}²`
   forcing.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology PaperLib.Analysis.PDE
open scoped BigOperators ENNReal

section Stage4H2

/-- Exhaustion of `Mode3` by finite boxes `modeBox N`. -/
theorem tendsto_modeBox_finset : Tendsto (fun N : ℕ ↦ modeBox N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun S ↦ by
    obtain ⟨M, hM⟩ := Finset.bddAbove (S.image fun k : Mode3 ↦
      max (|k 0|).toNat (max (|k 1|).toNat (|k 2|).toNat))
    refine ⟨M, fun N hN k hk ↦ ?_⟩
    rw [mem_modeBox_iff]
    intro j
    have hle : max (|k 0|).toNat (max (|k 1|).toNat (|k 2|).toNat) ≤ N :=
      (hM (Finset.mem_image_of_mem _ hk)).trans hN
    have hj : (|k j|).toNat ≤ N := by
      fin_cases j
      · exact (le_max_left _ _).trans hle
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hle
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hle
    have hnn : 0 ≤ |k j| := abs_nonneg _
    have hcast : |k j| ≤ (N : ℤ) := by omega
    exact abs_le.mp hcast


private lemma tendsto_fourierConv_trunc {u v : Mode3 → ℂ}
    (hu : Summable fun m : Mode3 ↦ ‖u m‖) (hv : Summable fun m : Mode3 ↦ ‖v m‖) (k : Mode3) :
    Tendsto (fun N : ℕ ↦
        fourierConv (fun m ↦ if m ∈ modeBox N then u m else 0)
          (fun m ↦ if m ∈ modeBox N then v m else 0) k)
      atTop (𝓝 (fourierConv u v k)) := by
  have hv_bdd : ∀ n : Mode3, ‖v n‖ ≤ ∑' m : Mode3, ‖v m‖ := fun n ↦
    hv.le_tsum n fun m _ ↦ norm_nonneg _
  have hbound : Summable fun m : Mode3 ↦ ‖u m‖ * ∑' n : Mode3, ‖v n‖ :=
    hu.mul_right _
  simp_rw [fourierConv_def]
  refine tendsto_tsum_of_dominated_convergence hbound (fun m ↦ ?_)
    (Eventually.of_forall fun N m ↦ ?_)
  · let N₀ : ℕ :=
      max (max (|m 0|).toNat (max (|m 1|).toNat (|m 2|).toNat))
        (max (|(k - m) 0|).toNat (max (|(k - m) 1|).toNat (|(k - m) 2|).toNat))
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hmem : ∀ q : Mode3,
        max (|q 0|).toNat (max (|q 1|).toNat (|q 2|).toNat) ≤ N → q ∈ modeBox N := fun q hq ↦ by
      rw [mem_modeBox_iff]
      intro j
      have hle : (|q j|).toNat ≤ N := by
        fin_cases j
        · exact (le_max_left _ _).trans hq
        · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hq
        · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hq
      have hnn : 0 ≤ |q j| := abs_nonneg _
      have hcast : |q j| ≤ (N : ℤ) := by omega
      exact abs_le.mp hcast
    have hm1 : m ∈ modeBox N := hmem m ((le_max_left _ _).trans hN)
    have hm2 : k - m ∈ modeBox N := hmem (k - m) ((le_max_right _ _).trans hN)
    simp only [hm1, hm2, ↓reduceIte]
  · rw [norm_mul]
    have h1 : ‖if m ∈ modeBox N then u m else 0‖ ≤ ‖u m‖ := by split_ifs <;> simp
    have h2 : ‖if k - m ∈ modeBox N then v (k - m) else 0‖ ≤ ∑' n : Mode3, ‖v n‖ := by
      split_ifs
      · exact hv_bdd (k - m)
      · rw [norm_zero]; exact tsum_nonneg fun _ ↦ norm_nonneg _
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- Pointwise-in-time Cao–Titi Stage 4 step for any `H⁴` velocity mode profile `a`: bounds the
`modeFreqSq k ^ 2`-weighted convective inner product via `(νmin) * D3` plus forcing and
`G1 + Y2`-linear terms in `Y2`. -/
theorem peStage4_step {ν₁ ν₂ ν₃ L₁ L₂ h M0 C₁ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_even : ∀ j k, a j (modeVertReflect k) = a j k)
    (ha4 : ∀ j, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (hM0_le : (∑ j : Fin 2, ∑' k : Mode3, ‖a j k‖ ^ 2) ≤ M0)
    (hG1_le : (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤ C₁) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let vol : ℝ := boxVolume L₁ L₂ h
    let η : ℝ := νmin ^ 2 * vol / 240
    let L6 : ℝ := Real.sqrt (loomisSixConst L₁ L₂ h)
    let K1 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ * (L₂⁻¹ + 1) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * L₂⁻¹ ^ 2
    let K2 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
    let K3 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ * (L₁⁻¹ + 1) +
      32 * h ^ 2 * vol ^ 4 * C₁ / η * L₁⁻¹ ^ 2
    let K4 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let Y2 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a j k‖ ^ 2
    let D3 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a j k‖ ^ 2
    2 * ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k ^ 2 *
          |(convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
            starRingEnd ℂ (a i k)).re| ≤
      νmin * D3 +
        (12 / (νmin * vol)) *
          ((40 * L6 * vol ^ 2 * C₁) * G1 +
            (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 +
            ((4 * K1 + 6 * K3) * G1 +
              (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) *
              Y2) := by
  intro νmin vol η L6 K1 K2 K3 K4 G1 Y2 D3
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hvol : 0 < vol := boxVolume_pos hL₁ hL₂ hh
  have hη : 0 < η := by dsimp only [η]; positivity
  have hG1_nn : 0 ≤ G1 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)
  have hY2_nn : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD3_nn : 0 ≤ D3 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)
  have hC₁_nn : 0 ≤ C₁ := hG1_nn.trans hG1_le
  have hM0_nn : 0 ≤ M0 := (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _).trans hM0_le
  have ha3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  have ha0 : ∀ j, Summable fun k ↦ ‖a j k‖ ^ 2 := fun j ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (by decide : 0 ≤ 4) (ha4 j)
  have ha_p : ∀ (p : ℕ), p ≤ 3 → ∀ j,
      Summable fun k ↦ modeFreqSq L₁ L₂ h k ^ p * ‖a j k‖ ^ 2 := fun p hp j ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) p) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h hp k) (sq_nonneg _)) (ha3 j)
  have hw3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 :=
    baroclinic_h3_le_h4 hh ha4
  have hw2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) hw3
  let B_rhs : ℝ := (νmin / 2) * D3 +
    (12 / (νmin * vol)) *
      ((40 * L6 * vol ^ 2 * C₁) * G1 +
        (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 +
        ((4 * K1 + 6 * K3) * G1 +
          (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) * Y2)
  have hconv_h1 : (2 / νmin) * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
      ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2) ≤ B_rhs := by
    let aN : ℕ → Fin 2 → Mode3 → ℂ := fun N j k ↦ if k ∈ modeBox N then a j k else 0
    have hfin_le : ∀ S : Finset Mode3,
        (2 / νmin) * (∑ i : Fin 2, ∑ k ∈ S, modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2) ≤ B_rhs := by
      intro S
      have hconv_tendsto : ∀ (i : Fin 2) (k : Mode3),
          Tendsto (fun N : ℕ ↦
            convect3DCoeff L₁ L₂ h (aN N) (baroclinicCoeff L₁ L₂ h (aN N)) (aN N i) k)
          atTop (𝓝 (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k)) := fun i k ↦ by
        have hwN_eq : ∀ N m, baroclinicCoeff L₁ L₂ h (aN N) m =
            if m ∈ modeBox N then baroclinicCoeff L₁ L₂ h a m else 0 := fun N m ↦ by
          by_cases hm : m ∈ modeBox N
          · simp only [hm, ↓reduceIte, baroclinicCoeff_def, aN]
          · simp only [hm, ↓reduceIte, baroclinicCoeff_def, aN]
            split_ifs <;> simp
        have hdN_eq : ∀ (r : Fin 3) (N : ℕ) (m : Mode3),
            fourierDerivCoeff L₁ L₂ h r (aN N i) m =
              if m ∈ modeBox N then fourierDerivCoeff L₁ L₂ h r (a i) m else 0 := fun r N m ↦ by
          by_cases hm : m ∈ modeBox N <;> simp [fourierDerivCoeff_def, aN, hm]
        have hl1_a : ∀ j, Summable fun m ↦ ‖a j m‖ := fun j ↦
          summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha2 j)
        have hl1_da : ∀ r, Summable fun m ↦ ‖fourierDerivCoeff L₁ L₂ h r (a i) m‖ := fun r ↦
          summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
            (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 i))
        have hl1_w : Summable fun m ↦ ‖baroclinicCoeff L₁ L₂ h a m‖ :=
          summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hw2
        have ht0 := tendsto_fourierConv_trunc (hl1_a 0) (hl1_da 0) k
        have ht1 := tendsto_fourierConv_trunc (hl1_a 1) (hl1_da 1) k
        have ht2 := tendsto_fourierConv_trunc hl1_w (hl1_da 2) k
        have heq_N : ∀ N : ℕ,
            convect3DCoeff L₁ L₂ h (aN N) (baroclinicCoeff L₁ L₂ h (aN N)) (aN N i) k =
              fourierConv (fun m ↦ if m ∈ modeBox N then a 0 m else 0)
                (fun m ↦ if m ∈ modeBox N then fourierDerivCoeff L₁ L₂ h 0 (a i) m else 0) k +
              fourierConv (fun m ↦ if m ∈ modeBox N then a 1 m else 0)
                (fun m ↦ if m ∈ modeBox N then fourierDerivCoeff L₁ L₂ h 1 (a i) m else 0) k +
              fourierConv (fun m ↦ if m ∈ modeBox N then baroclinicCoeff L₁ L₂ h a m else 0)
                (fun m ↦ if m ∈ modeBox N then fourierDerivCoeff L₁ L₂ h 2 (a i) m else 0) k :=
          fun N ↦ by
            rw [convect3DCoeff_def]
            have h0 : fourierDerivCoeff L₁ L₂ h 0 (aN N i) =
                fun m ↦ if m ∈ modeBox N then fourierDerivCoeff L₁ L₂ h 0 (a i) m else 0 :=
              funext (hdN_eq 0 N)
            have h1 : fourierDerivCoeff L₁ L₂ h 1 (aN N i) =
                fun m ↦ if m ∈ modeBox N then fourierDerivCoeff L₁ L₂ h 1 (a i) m else 0 :=
              funext (hdN_eq 1 N)
            have h2 : fourierDerivCoeff L₁ L₂ h 2 (aN N i) =
                fun m ↦ if m ∈ modeBox N then fourierDerivCoeff L₁ L₂ h 2 (a i) m else 0 :=
              funext (hdN_eq 2 N)
            have hw' : baroclinicCoeff L₁ L₂ h (aN N) =
                fun m ↦ if m ∈ modeBox N then baroclinicCoeff L₁ L₂ h a m else 0 :=
              funext (hwN_eq N)
            rw [h0, h1, h2, hw']
        simp_rw [heq_N, convect3DCoeff_def]
        exact (ht0.add ht1).add ht2
      have hS_tendsto : Tendsto (fun N : ℕ ↦
          (2 / νmin) * (∑ i : Fin 2, ∑ k ∈ S, modeFreqSq L₁ L₂ h k *
            ‖convect3DCoeff L₁ L₂ h (aN N) (baroclinicCoeff L₁ L₂ h (aN N)) (aN N i) k‖ ^ 2))
          atTop (𝓝 ((2 / νmin) * (∑ i : Fin 2, ∑ k ∈ S, modeFreqSq L₁ L₂ h k *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2))) := by
        refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦
          tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul (((hconv_tendsto i k).norm).pow 2))
      refine le_of_tendsto hS_tendsto (Eventually.of_forall fun N ↦ ?_)
      have hM0_N : (∑ j : Fin 2, ∑' k : Mode3, ‖aN N j k‖ ^ 2) ≤ M0 := by
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hM0_le
        refine Summable.tsum_le_tsum (fun k ↦ by dsimp only [aN]; split_ifs <;> simp)
          (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [aN, hk]) (ha0 j)
      have hG1_N : (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖aN N j k‖ ^ 2) ≤ G1 :=
        Finset.sum_le_sum fun j _ ↦ Summable.tsum_le_tsum
          (fun k ↦ by
            dsimp only [aN]; by_cases hk : k ∈ modeBox N
            · simp only [hk, ↓reduceIte, le_rfl]
            · simp only [hk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, mul_zero]
              exact mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
          (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [aN, hk])
          (by simpa only [pow_one] using ha_p 1 (by decide) j)
      have hY2_N : (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖aN N j k‖ ^ 2) ≤ Y2 :=
        Finset.sum_le_sum fun j _ ↦ Summable.tsum_le_tsum
          (fun k ↦ by
            dsimp only [aN]; by_cases hk : k ∈ modeBox N
            · simp only [hk, ↓reduceIte, le_rfl]
            · simp only [hk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, mul_zero]
              positivity)
          (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [aN, hk])
          (ha_p 2 (by decide) j)
      have hD3_N : (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖aN N j k‖ ^ 2) ≤ D3 :=
        Finset.sum_le_sum fun j _ ↦ Summable.tsum_le_tsum
          (fun k ↦ by
            dsimp only [aN]; by_cases hk : k ∈ modeBox N
            · simp only [hk, ↓reduceIte, le_rfl]
            · simp only [hk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, mul_zero]
              exact mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _))
          (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [aN, hk])
          (ha_p 3 (by decide) j)
      have hbd_N := peStage4_conv_h1_of_supp (M0 := M0) (C₁ := C₁) hν₁ hν₂ hν₃ hL₁ hL₂ hh
        (N := N) (a := aN N) (fun j k hk ↦ by simp [aN, hk])
        (fun j k ↦ by
          dsimp only [aN]
          by_cases hk : k ∈ modeBox N
          · simp only [hk, neg_mem_modeBox hk, ↓reduceIte, ha_herm]
          · have hnk : -k ∉ modeBox N := fun h' ↦ hk (by simpa using neg_mem_modeBox h')
            simp only [hk, hnk, ↓reduceIte, map_zero])
        (fun j k ↦ by
          dsimp only [aN]
          by_cases hk : k ∈ modeBox N
          · simp only [hk, vertReflect_mem_modeBox hk, ↓reduceIte, ha_even]
          · have hrk : modeVertReflect k ∉ modeBox N :=
              fun h' ↦ hk (by simpa [modeVertReflect_invol] using vertReflect_mem_modeBox h')
            simp only [hk, hrk, ↓reduceIte])
        (fun k hk2 ↦ by
          dsimp only [aN]; by_cases hk : k ∈ modeBox N
          · simp only [hk, ↓reduceIte]; exact hdiv k hk2
          · simp [hk])
        hM0_N (hG1_N.trans hG1_le)
      have hs_N : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h (aN N) (baroclinicCoeff L₁ L₂ h (aN N)) (aN N i) k‖ ^ 2 :=
        fun i ↦ by
          have haN4 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖aN N j k‖ ^ 2 := fun j ↦
            summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [aN, hk]
          have haN2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖aN N j k‖ ^ 2 := fun j ↦
            summable_modeWeight_mono (by decide : 2 ≤ 4) (haN4 j)
          have hwN2 : Summable fun k ↦
              modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (aN N) k‖ ^ 2 :=
            summable_modeWeight_mono (by decide : 2 ≤ 3) (baroclinic_h3_le_h4 hh haN4)
          have hc2 := (convect3DCoeff_h2_bound hL₁ hL₂ hh haN2 hwN2
            (summable_modeWeight_mono (by decide : 3 ≤ 4) (haN4 i))).1
          refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
            (fun k ↦ ?_) hc2
          have hle1 : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 2 k := by
            have h1 := modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 1 ≤ 2) k
            rwa [pow_one] at h1
          exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      have hS_le_N : (2 / νmin) * (∑ i : Fin 2, ∑ k ∈ S, modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h (aN N) (baroclinicCoeff L₁ L₂ h (aN N)) (aN N i) k‖ ^ 2) ≤
          (2 / νmin) * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
            ‖convect3DCoeff L₁ L₂ h (aN N) (baroclinicCoeff L₁ L₂ h (aN N)) (aN N i) k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hs_N i).sum_le_tsum S
          fun k _ ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)) (by positivity)
      have hK_nn : 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ K3 ∧ 0 ≤ K4 ∧ 0 ≤ L6 := by
        refine ⟨?_, ?_, ?_, ?_, Real.sqrt_nonneg _⟩ <;> dsimp only [K1, K2, K3, K4] <;> positivity
      have hsc_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
      have hG1N_nn : 0 ≤ ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖aN N j k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)
      have hY2N_nn : 0 ≤ ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖aN N j k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hmono : (νmin / 2) *
            (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖aN N j k‖ ^ 2) +
          (12 / (νmin * vol)) *
            ((40 * L6 * vol ^ 2 * C₁) *
                (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖aN N j k‖ ^ 2) +
              (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) *
                (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖aN N j k‖ ^ 2) +
              ((4 * K1 + 6 * K3) *
                  (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖aN N j k‖ ^ 2) +
                (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) *
                  (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖aN N j k‖ ^ 2)) *
                (∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖aN N j k‖ ^ 2)) ≤
          B_rhs := by
        dsimp only [B_rhs]
        gcongr
      exact (hS_le_N.trans hbd_N).trans hmono
    have hcs : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2 := fun i ↦ by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
        (fun k ↦ ?_) (convect3DCoeff_h2_bound hL₁ hL₂ hh ha2 hw2 (ha3 i)).1
      have h1 := modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 1 ≤ 2) k
      rw [pow_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hlim : Tendsto (fun M : ℕ ↦
        (2 / νmin) * (∑ i : Fin 2, ∑ k ∈ modeBox M, modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2))
        atTop (𝓝 ((2 / νmin) * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2))) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦ ?_)
      have hhas := (hcs i).hasSum
      exact hhas.comp tendsto_modeBox_finset
    exact le_of_tendsto hlim (Eventually.of_forall fun M ↦ hfin_le (modeBox M))
  have hcs : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k *
      ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2 := fun i ↦ by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
      (fun k ↦ ?_) (convect3DCoeff_h2_bound hL₁ hL₂ hh ha2 hw2 (ha3 i)).1
    have h1 := modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 1 ≤ 2) k
    rw [pow_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hamgm_i : ∀ i : Fin 2,
      2 * (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 *
          |(convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
            starRingEnd ℂ (a i k)).re|) ≤
        (νmin / 2) * (∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a i k‖ ^ 2) +
          (2 / νmin) * (∑' k : Mode3, modeFreqSq L₁ L₂ h k *
            ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2) := fun i ↦ by
    have hpt : ∀ k : Mode3,
        2 * (modeFreqSq L₁ L₂ h k ^ 2 *
          |(convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
            starRingEnd ℂ (a i k)).re|) ≤
          (νmin / 2) * (modeFreqSq L₁ L₂ h k ^ 3 * ‖a i k‖ ^ 2) +
            (2 / νmin) * (modeFreqSq L₁ L₂ h k *
              ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2) := fun k ↦ by
      set x : ℝ := modeFreqSq L₁ L₂ h k
      set u : ℝ := ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖
      set v : ℝ := ‖a i k‖
      have hx : 0 ≤ x := modeFreqSq_nonneg k
      have hre : |(convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
          starRingEnd ℂ (a i k)).re| ≤ u * v := by
        calc _ ≤ ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
              starRingEnd ℂ (a i k)‖ := Complex.abs_re_le_norm _
          _ = u * v := by rw [norm_mul, Complex.norm_conj]
      have hsq := sq_nonneg ((νmin / 2) * (x * v) - u)
      have h1 : 2 * (x * v) * u ≤ (νmin / 2) * (x * v) ^ 2 + (2 / νmin) * u ^ 2 := by
        have hmul : νmin * (2 * (x * v) * u) ≤
            νmin * ((νmin / 2) * (x * v) ^ 2 + (2 / νmin) * u ^ 2) := by
          have hc : νmin * (2 / νmin * u ^ 2) = 2 * u ^ 2 := by field_simp [hνmin.ne']
          nlinarith [hsq, hc]
        exact le_of_mul_le_mul_left hmul hνmin
      have h2 := mul_le_mul_of_nonneg_left h1 hx
      have h3 := mul_le_mul_of_nonneg_left hre (show 0 ≤ 2 * x ^ 2 by positivity)
      linarith
    have hdom := ((ha_p 3 (by decide) i).mul_left (νmin / 2)).add ((hcs i).mul_left (2 / νmin))
    have hlhs := Summable.of_nonneg_of_le (fun k ↦ by positivity) hpt hdom
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((ha_p 3 (by decide) i).mul_left (νmin / 2)).tsum_add ((hcs i).mul_left (2 / νmin))]
    exact hlhs.tsum_le_tsum hpt hdom
  have hsum_amgm : 2 * ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k ^ 2 *
        |(convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
          starRingEnd ℂ (a i k)).re| ≤
      (νmin / 2) * D3 +
        (2 / νmin) * (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2) := by
    rw [Finset.mul_sum, Fin.sum_univ_two]
    have hD3_eq : D3 = (∑' k, modeFreqSq L₁ L₂ h k ^ 3 * ‖a 0 k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k ^ 3 * ‖a 1 k‖ ^ 2) := by dsimp only [D3]; rw [Fin.sum_univ_two]
    have hC_eq : (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k *
        ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2) =
        (∑' k, modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 0) k‖ ^ 2) +
        (∑' k, modeFreqSq L₁ L₂ h k *
          ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a 1) k‖ ^ 2) := by
      rw [Fin.sum_univ_two]
    rw [hD3_eq, hC_eq]
    linarith [hamgm_i 0, hamgm_i 1]
  have hcomb : (νmin / 2) * D3 + B_rhs =
      νmin * D3 +
        (12 / (νmin * vol)) *
          ((40 * L6 * vol ^ 2 * C₁) * G1 +
            (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 +
            ((4 * K1 + 6 * K3) * G1 +
              (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2) *
              Y2) := by
    dsimp only [B_rhs]; ring
  linarith

theorem integrableOn_weighted_sum_of_le_h4 {ν₁ ν₂ ν₃ γ L₁ L₂ h T C_W : ℝ}
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a)
    {W : Mode3 → ℝ} (hW_nn : ∀ k, 0 ≤ W k)
    (hW_le : ∀ k, W k ≤ C_W * modeWeight L₁ L₂ h 4 k) :
    IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a s i k‖ ^ 2) (Icc 0 T) volume := by
  have hi : ∀ i : Fin 2,
      IntegrableOn (fun s ↦ ∑' k : Mode3, W k * ‖a s i k‖ ^ 2) (Icc 0 T) volume := fun i ↦ by
    have hmeas : ∀ N : ℕ, AEStronglyMeasurable
        (fun s ↦ ∑ k ∈ modeBox N, W k * ‖a s i k‖ ^ 2) (volume.restrict (Icc 0 T)) := fun N ↦
      Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
        (((hsol.cont i k).norm.pow 2).const_mul (W k)).aestronglyMeasurable measurableSet_Icc
    have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N, W k * ‖a s i k‖ ^ 2) atTop
          (𝓝 (∑' k : Mode3, W k * ‖a s i k‖ ^ 2)) := by
      filter_upwards [hsol.h4_ae] with s hs
      have hWs : Summable fun k : Mode3 ↦ W k * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW_nn k) (sq_nonneg _))
          (fun k ↦ by
            have hm := mul_le_mul_of_nonneg_right (hW_le k) (sq_nonneg ‖a s i k‖)
            linarith) ((hs i).mul_left C_W)
      exact hWs.hasSum.comp tendsto_modeBox_finset
    refine Integrable.mono' ((hsol.h4_int i).const_mul C_W)
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) ?_
    filter_upwards [hsol.h4_ae] with s hs
    rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg (hW_nn k) (sq_nonneg _))]
    have hWs : Summable fun k : Mode3 ↦ W k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW_nn k) (sq_nonneg _))
        (fun k ↦ by
          have hm := mul_le_mul_of_nonneg_right (hW_le k) (sq_nonneg ‖a s i k‖)
          linarith) ((hs i).mul_left C_W)
    calc ∑' k : Mode3, W k * ‖a s i k‖ ^ 2
        ≤ ∑' k : Mode3, C_W * (modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2) :=
          hWs.tsum_le_tsum (fun k ↦ by
            have hm := mul_le_mul_of_nonneg_right (hW_le k) (sq_nonneg ‖a s i k‖)
            linarith) ((hs i).mul_left C_W)
      _ = C_W * ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2 := tsum_mul_left
  have hsum : (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a s i k‖ ^ 2) =
      (fun s ↦ ∑' k : Mode3, W k * ‖a s 0 k‖ ^ 2) +
        (fun s ↦ ∑' k : Mode3, W k * ‖a s 1 k‖ ^ 2) := by
    ext s; simp only [Fin.sum_univ_two, Pi.add_apply]
  rw [hsum]
  exact (hi 0).add (hi 1)

private lemma neg_convect_freqSq2_le_abs {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u : Fin 2 → Mode3 → ℂ}
    (hu4 : ∀ j, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖u j k‖ ^ 2) :
    -(∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 *
        (convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k *
          starRingEnd ℂ (u i k)).re) ≤
      ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 *
        |(convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k *
          starRingEnd ℂ (u i k)).re| := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hu3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (hu4 j)
  have hu2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hu3 j)
  have hw2 : Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) (baroclinic_h3_le_h4 hh hu4)
  have hcs := (convect3DCoeff_h2_bound hL₁ hL₂ hh hu2 hw2 (hu3 i)).1
  have hdom : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 2 *
      |(convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k *
        starRingEnd ℂ (u i k)).re| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((hu4 i).add hcs).mul_left (1 / 2))
    have hre : |(convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k *
        starRingEnd ℂ (u i k)).re| ≤
        ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k‖ * ‖u i k‖ := by
      calc _ ≤ ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k *
            starRingEnd ℂ (u i k)‖ := Complex.abs_re_le_norm _
        _ = _ := by rw [norm_mul, Complex.norm_conj]
    have hsq := sq_nonneg (modeFreqSq L₁ L₂ h k ^ 2 * ‖u i k‖ -
      ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k‖)
    have hm4 : modeFreqSq L₁ L₂ h k ^ 4 ≤ modeWeight L₁ L₂ h 4 k :=
      modeFreqSq_pow_le_modeWeight L₁ L₂ h 4 k
    have hm2 : 1 ≤ modeWeight L₁ L₂ h 2 k := modeWeight_ge_one 2 k
    have h1 := mul_le_mul_of_nonneg_left hre (sq_nonneg (modeFreqSq L₁ L₂ h k))
    have h2 := mul_le_mul_of_nonneg_right hm4 (sq_nonneg ‖u i k‖)
    have h3 := mul_le_mul_of_nonneg_right hm2
      (sq_nonneg ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k‖)
    have h4 : (modeFreqSq L₁ L₂ h k ^ 2 * ‖u i k‖ -
        ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k‖) ^ 2 =
        modeFreqSq L₁ L₂ h k ^ 4 * ‖u i k‖ ^ 2 -
          2 * (modeFreqSq L₁ L₂ h k ^ 2 *
            (‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k‖ * ‖u i k‖)) +
          1 * ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k‖ ^ 2 := by ring
    linarith only [hsq, h1, h2, h3, h4]
  have hneg_s : Summable fun k : Mode3 ↦ -(modeFreqSq L₁ L₂ h k ^ 2 *
      (convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u i) k *
        starRingEnd ℂ (u i k)).re) :=
    Summable.of_norm_bounded hdom fun k ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [← tsum_neg]
  exact hneg_s.tsum_le_tsum (fun k ↦ by
    have habs := neg_le_abs ((convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u)
      (u i) k * starRingEnd ℂ (u i k)).re)
    have hm := mul_le_mul_of_nonneg_left habs (sq_nonneg (modeFreqSq L₁ L₂ h k))
    linarith only [hm]) hdom

/-- **Cao–Titi Stage 4**: uniform-in-`T` a priori bound on `sup_{t ∈ [0, T]} ‖Δ v(t)‖₂²` and
`∫₀ᵀ ‖∇ Δ v‖₂²` for every spectral local strong solution with initial datum `a₀`. -/
theorem peLocalSol_h2_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a₀ : Fin 2 → Mode3 → ℂ} :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (T : ℝ), 0 ≤ T → ∀ (a : ℝ → Fin 2 → Mode3 → ℂ),
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a →
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a t i k‖ ^ 2) ≤ C₂) ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2) (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2) ≤ C₂ := by
  obtain ⟨C₁, hC₁_nn, h1⟩ :=
    peLocalSol_h1_bound (γ := γ) (a₀ := a₀) hν₁ hν₂ hν₃ hL₁ hL₂ hh
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  let vol : ℝ := boxVolume L₁ L₂ h
  have hvol : 0 < vol := boxVolume_pos hL₁ hL₂ hh
  let η : ℝ := νmin ^ 2 * vol / 240
  have hη : 0 < η := by dsimp only [η]; positivity
  let L6 : ℝ := Real.sqrt (loomisSixConst L₁ L₂ h)
  have hL6_nn : 0 ≤ L6 := Real.sqrt_nonneg _
  have hsc_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  let E0_zm : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
  let M0_mean : ℝ := ∑ i : Fin 2, ‖a₀ i 0‖ ^ 2
  let M0 : ℝ := M0_mean + E0_zm
  have hE0_nn : 0 ≤ E0_zm := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by
    split_ifs <;> positivity
  have hM0_nn : 0 ≤ M0 := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE0_nn
  let Y2_0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a₀ i k‖ ^ 2
  have hY2_0_nn : 0 ≤ Y2_0 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  let K1 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ * (L₂⁻¹ + 1) +
    32 * h ^ 2 * vol ^ 4 * C₁ / η * L₂⁻¹ ^ 2
  let K2 : ℝ := 4 * h * vol ^ 2 * L₁⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
  let K3 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ * (L₁⁻¹ + 1) +
    32 * h ^ 2 * vol ^ 4 * C₁ / η * L₁⁻¹ ^ 2
  let K4 : ℝ := 4 * h * vol ^ 2 * L₂⁻¹ + 128 * h ^ 2 * vol ^ 4 * C₁ / η
  have hK1_nn : 0 ≤ K1 := by dsimp only [K1]; positivity
  have hK2_nn : 0 ≤ K2 := by dsimp only [K2]; positivity
  have hK3_nn : 0 ≤ K3 := by dsimp only [K3]; positivity
  have hK4_nn : 0 ≤ K4 := by dsimp only [K4]; positivity
  let Cb1 : ℝ := (12 / (νmin * vol)) * (40 * L6 * vol ^ 2 * C₁)
  let Cb2 : ℝ := (12 / (νmin * vol)) * (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁))
  let Ca1 : ℝ := (12 / (νmin * vol)) * (4 * K1 + 6 * K3)
  let Ca2 : ℝ := (12 / (νmin * vol)) *
    (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4)
  have hCb1_nn : 0 ≤ Cb1 := by dsimp only [Cb1]; positivity
  have hCb2_nn : 0 ≤ Cb2 := by dsimp only [Cb2]; positivity
  have hCa1_nn : 0 ≤ Ca1 := by dsimp only [Ca1]; positivity
  have hCa2_nn : 0 ≤ Ca2 := by dsimp only [Ca2]; positivity
  let B_b : ℝ := Cb1 * (E0_zm / (2 * νmin)) + Cb2 * C₁
  let B_a : ℝ := Ca1 * (E0_zm / (2 * νmin)) + Ca2 * C₁
  let M₂ : ℝ := (Y2_0 + B_b) * Real.exp B_a
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂, B_b]; positivity
  refine ⟨max M₂ (M₂ / νmin), le_trans hM₂_nn (le_max_left _ _), fun T hT a hsol ↦ ?_⟩
  obtain ⟨hG1_bdd, hY2_int, hY2_int_le⟩ := h1 T hT a hsol
  have hmean := peLocalSol_mean_energy_eq hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  obtain ⟨hzm_bdd, hG1_int, hG1_int_le, _⟩ :=
    peLocalSol_zeroMean_l2_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  let G1 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  let Y2 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2
  let D3 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2
  have hD3_int : IntegrableOn D3 (Icc 0 T) volume :=
    integrableOn_weighted_sum_of_le_h4 (C_W := 1) hsol
      (fun k ↦ pow_nonneg (modeFreqSq_nonneg k) 3)
      (fun k ↦ by
        rw [one_mul]; exact modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 3 ≤ 4) k)
  obtain ⟨_, hE, hvisc_int, hconv_int⟩ := peLocalSol_weighted_energy hν₁ hν₂ hν₃ hL₁ hL₂ hh
    hT zero_le_one hsol (W := fun k ↦ modeFreqSq L₁ L₂ h k ^ 2)
    (fun k ↦ sq_nonneg _)
    (fun k ↦ by
      rw [one_mul]; exact modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 2 ≤ 3) k)
  have hM0_t : ∀ s ∈ Icc 0 T, (∑ i : Fin 2, ∑' k : Mode3, ‖a s i k‖ ^ 2) ≤ M0 := fun s hs ↦ by
    have hsplit : ∀ i : Fin 2, (∑' k : Mode3, ‖a s i k‖ ^ 2) =
        ‖a s i 0‖ ^ 2 + ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a s i k‖ ^ 2 := fun i ↦ by
      have hs0 : Summable fun k : Mode3 ↦ ‖a s i k‖ ^ 2 := by
        simpa only [modeWeight_def, pow_zero, one_mul] using
          summable_modeWeight_mono (by decide : 0 ≤ 3) (hsol.h3 s hs i)
      have hs1 : Summable fun k : Mode3 ↦ (if k = 0 then (1 : ℝ) else 0) * ‖a s i k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk; simp [hk]
      have hs2 : Summable fun k : Mode3 ↦ (if k = 0 then (0 : ℝ) else 1) * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> linarith [sq_nonneg ‖a s i k‖]) hs0
      have h1 : (∑' k : Mode3, (if k = 0 then (1 : ℝ) else 0) * ‖a s i k‖ ^ 2) =
          ‖a s i 0‖ ^ 2 := by
        rw [tsum_eq_single (0 : Mode3)]
        · simp
        · intro k hk; simp [hk]
      rw [← h1, ← hs1.tsum_add hs2]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k = 0 <;> simp [hk]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 := hmean s hs
    have h2 := hzm_bdd s hs
    dsimp only [M0, M0_mean, E0_zm] at h1 h2 ⊢
    linarith only [h1, h2]
  let bFun : ℝ → ℝ := fun s ↦ Cb1 * G1 s + Cb2 * Y2 s
  let aFun : ℝ → ℝ := fun s ↦ Ca1 * G1 s + Ca2 * Y2 s
  have hb_int : IntegrableOn bFun (Icc 0 T) volume :=
    (hG1_int.const_mul Cb1).add (hY2_int.const_mul Cb2)
  have ha_int : IntegrableOn aFun (Icc 0 T) volume :=
    (hG1_int.const_mul Ca1).add (hY2_int.const_mul Ca2)
  have hY2_bdd_s : ∃ MY : ℝ, ∀ s ∈ Icc 0 T, Y2 s ≤ MY := by
    obtain ⟨B, hB⟩ := hsol.h3_bdd
    refine ⟨B, fun s hs ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans (hB s hs)⟩
    have hs2 : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 2 * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 2 ≤ 3) k) (sq_nonneg _))
        (hsol.h3 s hs i)
    exact hs2.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 2 ≤ 3) k) (sq_nonneg _))
      (hsol.h3 s hs i)
  obtain ⟨MY, hMY⟩ := hY2_bdd_s
  have haY2_int : IntegrableOn (fun s ↦ aFun s * Y2 s) (Icc 0 T) volume := by
    refine Integrable.mono' (ha_int.const_mul (max MY 0))
      (ha_int.aestronglyMeasurable.mul hY2_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have ha_nn : 0 ≤ aFun s := add_nonneg
      (mul_nonneg hCa1_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hCa2_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hY_nn : 0 ≤ Y2 s := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg ha_nn hY_nn)]
    have h1 := mul_le_mul_of_nonneg_left ((hMY s hs).trans (le_max_left MY 0)) ha_nn
    linarith only [h1]
  have hstep_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      2 * (-(∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 *
          (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re)) ≤
        νmin * D3 s + (bFun s + aFun s * Y2 s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs hs4
    have hst := peStage4_step (M0 := M0) (C₁ := C₁) hν₁ hν₂ hν₃ hL₁ hL₂ hh
      (hsol.herm s hs) (hsol.even s hs) hs4 (hsol.div s hs) (hM0_t s hs) (hG1_bdd s hs)
    have hneg_le := neg_convect_freqSq2_le_abs hL₁ hL₂ hh hs4
    change 2 * ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 *
        |(convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
          starRingEnd ℂ (a s i k)).re| ≤
      νmin * D3 s + (12 / (νmin * vol)) *
        ((40 * L6 * vol ^ 2 * C₁) * G1 s +
          (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 s +
          ((4 * K1 + 6 * K3) * G1 s +
            (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2 s) *
            Y2 s) at hst
    have hrhs_eq : (12 / (νmin * vol)) *
        ((40 * L6 * vol ^ 2 * C₁) * G1 s +
          (12 * sobolevConst L₁ L₂ h * vol * (M0 + 2 * C₁)) * Y2 s +
          ((4 * K1 + 6 * K3) * G1 s +
            (40 * L6 * vol ^ 2 + 12 * sobolevConst L₁ L₂ h * vol + 4 * K2 + 6 * K4) * Y2 s) *
            Y2 s) = bFun s + aFun s * Y2 s := by
      dsimp only [bFun, aFun, Cb1, Cb2, Ca1, Ca2]; ring
    linarith only [hst, hneg_le, hrhs_eq]
  have hvisc_ge : ∀ s ∈ Icc 0 T,
      νmin * D3 s ≤ ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k ^ 2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
    fun s hs ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hD3_s : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k ^ 3 * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right
            (modeFreqSq_pow_le_modeWeight_of_le L₁ L₂ h (by decide : 3 ≤ 3) k) (sq_nonneg _))
          (hsol.h3 s hs i)
      have hvisc_s : Summable fun k : Mode3 ↦
          modeFreqSq L₁ L₂ h k ^ 2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
          (mul_nonneg (sq_nonneg _) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k))
          (sq_nonneg _)) (fun k ↦ ?_) (hD3_s.mul_left (max ν₁ (max ν₂ ν₃)))
        have hhi := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
        have hm := mul_le_mul_of_nonneg_left hhi (sq_nonneg (modeFreqSq L₁ L₂ h k))
        have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖a s i k‖)
        have h3 : modeFreqSq L₁ L₂ h k ^ 3 = modeFreqSq L₁ L₂ h k ^ 2 * modeFreqSq L₁ L₂ h k := by
          ring
        rw [h3]; linarith only [hm2]
      rw [← tsum_mul_left]
      refine (hD3_s.mul_left νmin).tsum_le_tsum (fun k ↦ ?_) hvisc_s
      have hlo := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
      have hm := mul_le_mul_of_nonneg_left hlo (sq_nonneg (modeFreqSq L₁ L₂ h k))
      have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖a s i k‖)
      have h3 : modeFreqSq L₁ L₂ h k ^ 3 = modeFreqSq L₁ L₂ h k ^ 2 * modeFreqSq L₁ L₂ h k := by
        ring
      rw [h3]; linarith only [hm2]
  have hineq : ∀ t ∈ Icc 0 T,
      Y2 t + ∫ s in Ioo 0 t, (νmin * D3 s) ≤
        Y2 0 + (∫ s in Ioo 0 t, bFun s) + ∫ s in Ioo 0 t, aFun s * Y2 s := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hEt := hE t ht
    have hD3_sub : IntegrableOn (fun s ↦ νmin * D3 s) (Ioo 0 t) volume :=
      (hD3_int.mono_set hsub).const_mul νmin
    have hb_sub : IntegrableOn bFun (Ioo 0 t) volume := hb_int.mono_set hsub
    have haY2_sub : IntegrableOn (fun s ↦ aFun s * Y2 s) (Ioo 0 t) volume := haY2_int.mono_set hsub
    have hba_sub : IntegrableOn (fun s ↦ bFun s + aFun s * Y2 s) (Ioo 0 t) volume :=
      hb_sub.add haY2_sub
    have hI_visc : ∫ s in Ioo 0 t, (νmin * D3 s) ≤
        ∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k ^ 2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      setIntegral_mono_on hD3_sub (hvisc_int.mono_set hsub)
        measurableSet_Ioo fun s hs ↦ hvisc_ge s (hsub hs)
    have hI_conv : 2 * -(∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k ^ 2 *
          (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re) ≤
        ∫ s in Ioo 0 t, (νmin * D3 s + (bFun s + aFun s * Y2 s)) := by
      rw [← integral_neg, ← integral_const_mul]
      exact integral_mono_ae ((hconv_int.mono_set hsub).neg.const_mul 2)
        (hD3_sub.add hba_sub)
        (ae_restrict_of_ae_restrict_of_subset hsub hstep_ae)
    rw [integral_add hD3_sub hba_sub, integral_add hb_sub haY2_sub] at hI_conv
    dsimp only [Y2] at hEt ⊢
    linarith only [hEt, hI_visc, hI_conv]
  have hgron := gronwall_integral_with_dissipation hMY
    (fun s _ ↦ mul_nonneg hνmin.le (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _)))
    (fun s _ ↦ add_nonneg
      (mul_nonneg hCa1_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hCa2_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    (fun s _ ↦ add_nonneg
      (mul_nonneg hCb1_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hCb2_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    ha_int hb_int haY2_int hineq
  have hint_b : ∫ s in Icc 0 T, bFun s ≤ B_b := by
    rw [integral_add (hG1_int.const_mul Cb1) (hY2_int.const_mul Cb2),
      integral_const_mul, integral_const_mul]
    dsimp only [B_b]; gcongr
  have hint_a : ∫ s in Icc 0 T, aFun s ≤ B_a := by
    rw [integral_add (hG1_int.const_mul Ca1) (hY2_int.const_mul Ca2),
      integral_const_mul, integral_const_mul]
    dsimp only [B_a]; gcongr
  have hbound : ∀ t ∈ Icc 0 T,
      (Y2 0 + ∫ s in Ioo 0 t, bFun s) * Real.exp (∫ s in Ioo 0 t, aFun s) ≤ M₂ := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hb_t : ∫ s in Ioo 0 t, bFun s ≤ B_b :=
      (setIntegral_mono_set hb_int (ae_of_all _ fun s ↦ add_nonneg
        (mul_nonneg hCb1_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hCb2_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _)))) hsub.eventuallySubset).trans hint_b
    have ha_t : ∫ s in Ioo 0 t, aFun s ≤ B_a :=
      (setIntegral_mono_set ha_int (ae_of_all _ fun s ↦ add_nonneg
        (mul_nonneg hCa1_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hCa2_nn (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _)))) hsub.eventuallySubset).trans hint_a
    have hY0_eq : Y2 0 = Y2_0 := by dsimp only [Y2, Y2_0]; rw [hsol.init]
    rw [hY0_eq]
    dsimp only [M₂]
    refine mul_le_mul (add_le_add le_rfl hb_t) (Real.exp_le_exp.mpr ha_t)
      (Real.exp_pos _).le (add_nonneg hY2_0_nn (by dsimp only [B_b]; positivity))
  refine ⟨fun t ht ↦ ?_, hD3_int, ?_⟩
  · have h1 := (hgron t ht).trans (hbound t ht)
    have hD_nn : 0 ≤ ∫ s in Ioo 0 t, (νmin * D3 s) :=
      integral_nonneg fun _ ↦ mul_nonneg hνmin.le (Finset.sum_nonneg fun _ _ ↦
        tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg (modeFreqSq_nonneg _) 3) (sq_nonneg _))
    exact (by linarith only [h1, hD_nn] : Y2 t ≤ M₂).trans (le_max_left _ _)
  · have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have h1 := (hgron T hT_mem).trans (hbound T hT_mem)
    have hY_nn : 0 ≤ Y2 T := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hI_eq : ∫ s in Ioo 0 T, (νmin * D3 s) = νmin * ∫ s in Icc 0 T, D3 s := by
      rw [← integral_Icc_eq_integral_Ioo, integral_const_mul]
    rw [hI_eq] at h1
    have hdiv : ∫ s in Icc 0 T, D3 s ≤ M₂ / νmin :=
      (le_div_iff₀' hνmin).mpr (by linarith only [h1, hY_nn])
    exact hdiv.trans (le_max_right _ _)

end Stage4H2

end TauCeti.PDE

end

end
