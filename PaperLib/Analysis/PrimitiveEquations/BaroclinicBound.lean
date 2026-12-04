module

import Mathlib.MeasureTheory.Integral.Prod
public import PaperLib.Analysis.PrimitiveEquations.BaroclinicSixth

/-!
# Cao–Titi Stage 2 Completion: Global Uniform-in-`T` Baroclinic `L⁶` A Priori Bound

This module combines the baroclinic Fourier identity and physical-space termwise estimates from
`BaroclinicSixth` with `sum_sq_pow_sub_eq_integral`, Fubini's theorem, and
`gronwall_integral_with_dissipation` to establish the uniform-in-`T` baroclinic `L⁶` a priori
estimate `peLocalSol_baroclinic_l6_bound` for every `IsSpectralPELocalSol`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.PrimitiveEquations

@[expose] public section

noncomputable section

section BaroclinicStep

/-- `H⁴` control of `u` implies `H³` summability of the diagnostic vertical velocity
`baroclinicCoeff L₁ L₂ h u`. -/
theorem baroclinic_h3_le_h4 {L₁ L₂ h : ℝ} (hh : 0 < h) {u : Fin 2 → Mode3 → ℂ}
    (hs4 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖u i k‖ ^ 2) :
    Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) := by
  have hdom := ((hs4 0).add (hs4 1)).mul_left (h ^ 2)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)) (fun k ↦ ?_) hdom
  have hb := baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh u k
  have hmw4 : modeWeight L₁ L₂ h 3 k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 4 k := by
    have heq : modeWeight L₁ L₂ h 4 k =
        modeWeight L₁ L₂ h 3 k * (1 + modeFreqSq L₁ L₂ h k) := by
      rw [modeWeight_def, modeWeight_def, pow_succ]
    nlinarith [modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k]
  have h1 := mul_le_mul_of_nonneg_left hb (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le
  have h2 := mul_le_mul_of_nonneg_right hmw4
    (show 0 ≤ ‖u 0 k‖ ^ 2 + ‖u 1 k‖ ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
  nlinarith

/-- Shared `L²`, Poincaré, and `∂₀` energy bounds for any zero-mean spectral projection `c`
dominated modewise by `a i`. -/
private lemma l6_proj_l2_poinc_d0_bounds {L₁ L₂ h E0 : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a : Fin 2 → Mode3 → ℂ} {c : Mode3 → ℂ} (i : Fin 2)
    (ha3 : ∀ j : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2)
    (hc_herm : ∀ k, c (-k) = starRingEnd ℂ (c k))
    (hc0 : c 0 = 0) (hc_le : ∀ k, ‖c k‖ ≤ ‖a i k‖)
    (hE0 : (∑ j : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a j k‖ ^ 2) ≤ E0) :
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h c x ^ 2 ≤ boxVolume L₁ L₂ h * E0) ∧
    (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h c x ^ 2 ≤
      (poincareFreqSq L₁ L₂ h)⁻¹ * (boxVolume L₁ L₂ h * G1)) ∧
    (∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 c) x ^ 2 ≤
      boxVolume L₁ L₂ h * G1) := by
  intro G1
  have hvol_nn : 0 ≤ boxVolume L₁ L₂ h := (boxVolume_pos hL₁ hL₂ hh).le
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hc3 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖c k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc_le k) 2)
        (modeWeight_pos 3 k).le) (ha3 i)
  have hc2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖c k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) hc3
  have hdc2 : Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h 0 c k‖ ^ 2 :=
    summable_modeWeight_fourierDerivCoeff (s := 2) 0 hc3
  have ha0 : ∀ j : Fin 2, Summable fun k : Mode3 ↦
      (if k = 0 then (0 : ℝ) else 1) * ‖a j k‖ ^ 2 := fun j ↦
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by
        split_ifs
        · rw [zero_mul]; exact mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
        · rw [one_mul]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (modeWeight_ge_one (L₁ := L₁) (L₂ := L₂) (h := h) 3 k)
              (sq_nonneg ‖a j k‖)) (ha3 j)
  have ha1 : ∀ j : Fin 2, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 := fun j ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (by rw [modeWeight_def, pow_one]; linarith)
        (sq_nonneg _)) (summable_modeWeight_mono (by decide : 1 ≤ 3) (ha3 j))
  have hc_l2 : Summable fun k : Mode3 ↦ ‖c k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (by decide : 0 ≤ 2) hc2
  have hdc_l2 : Summable fun k : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h 0 c k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (by decide : 0 ≤ 2) hdc2
  have hpars_c := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh hc_herm hc2
  have hpars_dc := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh
    (fourierDerivCoeff_herm 0 hc_herm) hdc2
  have hi_E0 : (∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a i k‖ ^ 2) ≤ E0 :=
    (Finset.single_le_sum (f := fun j : Fin 2 ↦
        ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a j k‖ ^ 2)
      (fun j _ ↦ tsum_nonneg fun k ↦ by split_ifs <;> positivity) (Finset.mem_univ i)).trans hE0
  have hi_G1 : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2) ≤ G1 :=
    Finset.single_le_sum (f := fun j : Fin 2 ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2)
      (fun j _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_⟩
  · rw [hpars_c]
    refine mul_le_mul_of_nonneg_left ((hc_l2.tsum_le_tsum (fun k ↦ ?_) (ha0 i)).trans hi_E0) hvol_nn
    by_cases hk : k = 0
    · subst hk; simp [hc0]
    · simp only [hk, ↓reduceIte, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc_le k) 2
  · rw [hpars_c, ← mul_assoc, mul_comm (poincareFreqSq L₁ L₂ h)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hvol_nn
    have hts : (∑' k : Mode3, ‖c k‖ ^ 2) ≤
        (poincareFreqSq L₁ L₂ h)⁻¹ * ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine hc_l2.tsum_le_tsum (fun k ↦ ?_) ((ha1 i).mul_left _)
      by_cases hk : k = 0
      · subst hk
        simp only [hc0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (inv_nonneg.mpr hP_pos.le) (mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
      · have hP_le := poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk
        have h1 : 1 ≤ (poincareFreqSq L₁ L₂ h)⁻¹ * modeFreqSq L₁ L₂ h k := by
          rw [← div_eq_inv_mul, one_le_div hP_pos]; exact hP_le
        calc ‖c k‖ ^ 2 ≤ 1 * ‖a i k‖ ^ 2 := by
              rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (hc_le k) 2
          _ ≤ ((poincareFreqSq L₁ L₂ h)⁻¹ * modeFreqSq L₁ L₂ h k) * ‖a i k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = (poincareFreqSq L₁ L₂ h)⁻¹ * (modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2) := by ring
    exact hts.trans (mul_le_mul_of_nonneg_left hi_G1 (inv_nonneg.mpr hP_pos.le))
  · rw [hpars_dc]
    refine mul_le_mul_of_nonneg_left
      ((hdc_l2.tsum_le_tsum (fun k ↦ ?_) (ha1 i)).trans hi_G1) hvol_nn
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have h0_le : modeFreq L₁ L₂ h k 0 ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
      rw [modeFreqSq_def, Fin.sum_univ_three]
      linarith [sq_nonneg (modeFreq L₁ L₂ h k 1), sq_nonneg (modeFreq L₁ L₂ h k 2)]
    exact mul_le_mul h0_le (pow_le_pow_left₀ (norm_nonneg _) (hc_le k) 2) (sq_nonneg _)
      (modeFreqSq_nonneg k)

/-- Instantaneous Cao–Titi baroclinic `L⁶` differential inequality at any Hermitian `H⁴`
barotropic-divergence-free state `a`. -/
theorem peBaroclinic_l6_step {ν₁ ν₂ ν₃ γ L₁ L₂ h E0 : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hE0_nn : 0 ≤ E0)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (ha4 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a i k‖ ^ 2)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (hE0 : (∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a i k‖ ^ 2) ≤ E0) :
    let V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun i ↦ fourierEval L₁ L₂ h (modeBaroclinic (a i))
    let B : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun i ↦ fourierEval L₁ L₂ h (modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i))
    let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ V 0 x ^ 2 + V 1 x ^ 2
    let G1 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2
    6 * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (V 0 x * B 0 x + V 1 x * B 1 x) ≤
      l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h * (1 + boxVolume L₁ L₂ h * E0) *
        (boxVolume L₁ L₂ h * G1) * ∫ x in periodicBox L₁ L₂ h, R x ^ 3 := by
  intro V B R G1
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hη : 0 < νmin / 2 := half_pos hνmin
  have hvol_nn : 0 ≤ boxVolume L₁ L₂ h := (boxVolume_pos hL₁ hL₂ hh).le
  have hE₀_nn : 0 ≤ boxVolume L₁ L₂ h * E0 := mul_nonneg hvol_nn hE0_nn
  have hG1_nn : 0 ≤ G1 := Finset.sum_nonneg fun i _ ↦
    tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)
  have hG₁_nn : 0 ≤ boxVolume L₁ L₂ h * G1 := mul_nonneg hvol_nn hG1_nn
  let vt : Fin 2 → Mode3 → ℂ := fun j ↦ modeBaroclinic (a j)
  let vb : Fin 2 → Mode3 → ℂ := fun j ↦ barotropicZeroMean (a j)
  let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
  let νr : Fin 3 → ℝ := fun r ↦ match r with | 0 => ν₁ | 1 => ν₂ | 2 => ν₃
  have ha3 : ∀ j : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  have hvt_herm : ∀ j k, vt j (-k) = starRingEnd ℂ (vt j k) :=
    fun j ↦ modeBaroclinic_herm (ha_herm j)
  have hvb_herm : ∀ j k, vb j (-k) = starRingEnd ℂ (vb j k) :=
    fun j ↦ barotropicZeroMean_herm (ha_herm j)
  have hw_herm : ∀ k, w (-k) = starRingEnd ℂ (w k) := baroclinicCoeff_herm ha_herm
  have hvt4 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖vt j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_modeBaroclinic (ha4 j)
  have hvt3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖vt j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (hvt4 j)
  have hvt2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖vt j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hvt3 j)
  have hvb4 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖vb j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_barotropicZeroMean (ha4 j)
  have hvb3 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖vb j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (hvb4 j)
  have hvb2 : ∀ j, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖vb j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hvb3 j)
  have hw3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖w k‖ ^ 2 := baroclinic_h3_le_h4 hh ha4
  have hw2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖w k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) hw3
  let dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun i r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (vt i))
  let d2V : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun i r ↦ fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h r (vt i)))
  let Vb : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i ↦ fourierEval L₁ L₂ h (vb i)
  let dVb : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun i r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r.castSucc (vb i))
  let u3D : Fin 3 → Mode3 → ℂ := fun r ↦ match r with | 0 => a 0 | 1 => a 1 | 2 => w
  let U : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ fourierEval L₁ L₂ h (u3D r)
  let dU : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (u3D r))
  let Rri : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun r i ↦ fourierEval L₁ L₂ h (reynoldsCoeff vt r i)
  let dRri : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun r i ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r.castSucc (reynoldsCoeff vt r i))
  have hV_p : ∀ i, Continuous (V i) ∧ IsBoxPeriodic L₁ L₂ h (V i) := fun i ↦
    let h := fourierEval_props hL₁ hL₂ hh le_rfl (hvt_herm i) (hvt2 i)
    ⟨h.2.1, h.2.2.1⟩
  have hdvt3 : ∀ i r, Summable fun k ↦
      modeWeight L₁ L₂ h 3 k * ‖fourierDerivCoeff L₁ L₂ h r (vt i) k‖ ^ 2 :=
    fun i r ↦ summable_modeWeight_fourierDerivCoeff (s := 3) r (hvt4 i)
  have hdvt2 : ∀ i r, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h r (vt i) k‖ ^ 2 :=
    fun i r ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hdvt3 i r)
  have hd2vt2 : ∀ i r, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k *
        ‖fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h r (vt i)) k‖ ^ 2 :=
    fun i r ↦ summable_modeWeight_fourierDerivCoeff (s := 2) r (hdvt3 i r)
  have hdV_p : ∀ i r, Continuous (dV i r) ∧ IsBoxPeriodic L₁ L₂ h (dV i r) := fun i r ↦
    let h := fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm r (hvt_herm i))
      (hdvt2 i r)
    ⟨h.2.1, h.2.2.1⟩
  have hd2V_c : ∀ i r, Continuous (d2V i r) := fun i r ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm r (fourierDerivCoeff_herm r (hvt_herm i))) (hd2vt2 i r)).2.1
  have hVd : ∀ i r x t, HasDerivAt (fun s ↦ V i (replaceCoord x r s))
      (dV i r (replaceCoord x r t)) t := fun i r x t ↦
    hasDerivAt_fourierEval_axis r (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvt2 i))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdvt2 i r)) x t
  have hdVd : ∀ i r x t, HasDerivAt (fun s ↦ dV i r (replaceCoord x r s))
      (d2V i r (replaceCoord x r t)) t := fun i r x t ↦
    hasDerivAt_fourierEval_axis r (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdvt2 i r))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hd2vt2 i r)) x t
  have hVb_p : ∀ i, Continuous (Vb i) ∧ IsBoxPeriodic L₁ L₂ h (Vb i) := fun i ↦
    let h := fourierEval_props hL₁ hL₂ hh le_rfl (hvb_herm i) (hvb2 i)
    ⟨h.2.1, h.2.2.1⟩
  have hdvb2 : ∀ i (r : Fin 2), Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h r.castSucc (vb i) k‖ ^ 2 :=
    fun i r ↦ summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc (hvb3 i)
  have hdVb_c : ∀ i r, Continuous (dVb i r) := fun i r ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm r.castSucc (hvb_herm i)) (hdvb2 i r)).2.1
  have hVbd : ∀ i (r : Fin 2) x t, HasDerivAt (fun s ↦ Vb i (replaceCoord x r.castSucc s))
      (dVb i r (replaceCoord x r.castSucc t)) t := fun i r x t ↦
    hasDerivAt_fourierEval_axis r.castSucc
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvb2 i))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdvb2 i r)) x t
  have hu3D_herm : ∀ r k, u3D r (-k) = starRingEnd ℂ (u3D r k) := fun r k ↦ by
    fin_cases r
    · exact ha_herm 0 k
    · exact ha_herm 1 k
    · exact hw_herm k
  have hu3D_3 : ∀ r, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u3D r k‖ ^ 2 := fun r ↦ by
    fin_cases r
    · exact ha3 0
    · exact ha3 1
    · exact hw3
  have hu3D_2 : ∀ r, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u3D r k‖ ^ 2 :=
    fun r ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hu3D_3 r)
  have hdu3D_2 : ∀ r, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h r (u3D r) k‖ ^ 2 :=
    fun r ↦ summable_modeWeight_fourierDerivCoeff (s := 2) r (hu3D_3 r)
  have hU_p : ∀ r, Continuous (U r) ∧ IsBoxPeriodic L₁ L₂ h (U r) := fun r ↦
    let h := fourierEval_props hL₁ hL₂ hh le_rfl (hu3D_herm r) (hu3D_2 r)
    ⟨h.2.1, h.2.2.1⟩
  have hdU_c : ∀ r, Continuous (dU r) := fun r ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm r (hu3D_herm r))
      (hdu3D_2 r)).2.1
  have hUd : ∀ r x t, HasDerivAt (fun s ↦ U r (replaceCoord x r s))
      (dU r (replaceCoord x r t)) t := fun r x t ↦
    hasDerivAt_fourierEval_axis r (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hu3D_2 r))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdu3D_2 r)) x t
  have hU_div : ∀ x, dU 0 x + dU 1 x + dU 2 x = 0 := fun x ↦ by
    have hl1 : ∀ r : Fin 3, Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h r (u3D r) k‖ :=
      fun r ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdu3D_2 r)
    have h01 : Summable fun k ↦
        ‖(fourierDerivCoeff L₁ L₂ h 0 (u3D 0) + fourierDerivCoeff L₁ L₂ h 1 (u3D 1)) k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_add_le _ _)
        ((hl1 0).add (hl1 1))
    dsimp only [dU]
    rw [← fourierEval_add (hl1 0) (hl1 1) x, ← fourierEval_add h01 (hl1 2) x]
    have hzero : (fourierDerivCoeff L₁ L₂ h 0 (u3D 0) + fourierDerivCoeff L₁ L₂ h 1 (u3D 1)) +
        fourierDerivCoeff L₁ L₂ h 2 (u3D 2) = 0 := by
      ext k
      simp only [Pi.add_apply, Pi.zero_apply, fourierDerivCoeff_def, u3D]
      have hd := baroclinic_div3D_eq_zero hh hdiv k
      linear_combination Complex.I * hd
    rw [hzero, fourierEval_def]
    simp
  have hrey3 : ∀ r i, Summable fun k ↦
      modeWeight L₁ L₂ h 3 k * ‖reynoldsCoeff vt r i k‖ ^ 2 := fun r i ↦ by
    have hconv3 := (summable_and_tsum_modeWeight_fourierConv_tame hL₁ hL₂ hh (by decide : 2 ≤ 3)
      (hvt3 r) (hvt3 i)).1
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left ?_ (modeWeight_pos 3 k).le) hconv3
    simp only [reynoldsCoeff_apply]
    split_ifs
    · exact le_rfl
    · simp
  have hrey2 : ∀ r i, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * ‖reynoldsCoeff vt r i k‖ ^ 2 :=
    fun r i ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hrey3 r i)
  have hdrey2 : ∀ r i, Summable fun k ↦
      modeWeight L₁ L₂ h 2 k *
        ‖fourierDerivCoeff L₁ L₂ h r.castSucc (reynoldsCoeff vt r i) k‖ ^ 2 :=
    fun r i ↦ summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc (hrey3 r i)
  have hRri_p : ∀ r i, Continuous (Rri r i) ∧ IsBoxPeriodic L₁ L₂ h (Rri r i) := fun r i ↦
    let h := fourierEval_props hL₁ hL₂ hh le_rfl (reynoldsCoeff_herm hvt_herm r i) (hrey2 r i)
    ⟨h.2.1, h.2.2.1⟩
  have hdRri_c : ∀ r i, Continuous (dRri r i) := fun r i ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm r.castSucc (reynoldsCoeff_herm hvt_herm r i)) (hdrey2 r i)).2.1
  have hRrid : ∀ r i x t, HasDerivAt (fun s ↦ Rri r i (replaceCoord x r.castSucc s))
      (dRri r i (replaceCoord x r.castSucc t)) t := fun r i x t ↦
    hasDerivAt_fourierEval_axis r.castSucc
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hrey2 r i))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdrey2 r i)) x t
  have hB_decomp : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)),
      B i x =
        (∑ r : Fin 3, νr r * d2V i r x) -
        fourierEval L₁ L₂ h (coriolisCoeff γ vt i) x -
        (∑ r : Fin 3, U r x * dV i r x) -
        (V 0 x * dVb i 0 x + V 1 x * dVb i 1 x) +
        dRri 0 i x + dRri 1 i x := fun i x ↦ by
    let cVisc : Mode3 → ℂ := fun k ↦ -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * vt i k
    let cCor : Mode3 → ℂ := coriolisCoeff γ vt i
    let cAdv : Mode3 → ℂ := convect3DCoeff L₁ L₂ h a w (vt i)
    let cStr : Mode3 → ℂ := convect3DCoeff L₁ L₂ h vt 0 (vb i)
    let cR0 : Mode3 → ℂ := fourierDerivCoeff L₁ L₂ h 0 (reynoldsCoeff vt 0 i)
    let cR1 : Mode3 → ℂ := fourierDerivCoeff L₁ L₂ h 1 (reynoldsCoeff vt 1 i)
    have hV_l1 : Summable fun k ↦ ‖cVisc k‖ := by
      have hrew : ∀ k, cVisc k =
          (ν₁ : ℂ) * fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (vt i)) k +
          (ν₂ : ℂ) * fourierDerivCoeff L₁ L₂ h 1 (fourierDerivCoeff L₁ L₂ h 1 (vt i)) k +
          (ν₃ : ℂ) * fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h 2 (vt i)) k :=
        fun k ↦ by
          simp only [cVisc, fourierDerivCoeff_def, anisoViscCoeff_def]
          push_cast
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -((modeFreq L₁ L₂ h k 0 : ℂ) ^ 2 * (ν₁ : ℂ) +
            (modeFreq L₁ L₂ h k 1 : ℂ) ^ 2 * (ν₂ : ℂ) +
            (modeFreq L₁ L₂ h k 2 : ℂ) ^ 2 * (ν₃ : ℂ)) * vt i k * hI2
      have hd_l1 : ∀ r : Fin 3, Summable fun k ↦
          ‖fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h r (vt i)) k‖ :=
        fun r ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hd2vt2 i r)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((((hd_l1 0).mul_left |ν₁|).add ((hd_l1 1).mul_left |ν₂|)).add ((hd_l1 2).mul_left |ν₃|))
      rw [hrew k]
      calc ‖_‖ ≤ ‖(ν₁ : ℂ) * _ + (ν₂ : ℂ) * _‖ + ‖(ν₃ : ℂ) * _‖ := norm_add_le _ _
        _ ≤ (‖(ν₁ : ℂ) * _‖ + ‖(ν₂ : ℂ) * _‖) + ‖(ν₃ : ℂ) * _‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hCor_l1 : Summable fun k ↦ ‖cCor k‖ := by
      have hvt_l1 : ∀ j, Summable fun k ↦ ‖vt j k‖ :=
        fun j ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvt2 j)
      fin_cases i
      · exact ((hvt_l1 1).mul_left |γ|).congr fun k ↦ by
          simp [cCor, coriolisCoeff_zero, Complex.norm_real]
      · exact ((hvt_l1 0).mul_left |γ|).congr fun k ↦ by
          simp [cCor, coriolisCoeff_one, Complex.norm_real]
    have hAdv_l1 : Summable fun k ↦ ‖cAdv k‖ :=
      summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (convect3DCoeff_h2_bound hL₁ hL₂ hh ha2 hw2 (hvt3 i)).1
    have h02 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖(0 : Mode3 → ℂ) k‖ ^ 2 := by
      simp
    have hStr_l1 : Summable fun k ↦ ‖cStr k‖ :=
      summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (convect3DCoeff_h2_bound hL₁ hL₂ hh hvt2 h02 (hvb3 i)).1
    have hR0_l1 : Summable fun k ↦ ‖cR0 k‖ :=
      summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdrey2 0 i)
    have hR1_l1 : Summable fun k ↦ ‖cR1 k‖ :=
      summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hdrey2 1 i)
    have hs1 : Summable fun k ↦ ‖(cVisc - cCor) k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_le _ _)
        (hV_l1.add hCor_l1)
    have hs2 : Summable fun k ↦ ‖(cVisc - cCor - cAdv) k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_le _ _)
        (hs1.add hAdv_l1)
    have hs3 : Summable fun k ↦ ‖(cVisc - cCor - cAdv - cStr) k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_le _ _)
        (hs2.add hStr_l1)
    have hs4 : Summable fun k ↦ ‖(cVisc - cCor - cAdv - cStr + cR0) k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_add_le _ _)
        (hs3.add hR0_l1)
    have hmode_fn : modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i) =
        cVisc - cCor - cAdv - cStr + cR0 + cR1 := by
      ext k
      exact peBaroclinic_mode_eq hh ha3 hdiv i k
    have hVisc_ev : fourierEval L₁ L₂ h cVisc x = ∑ r : Fin 3, νr r * d2V i r x := by
      let f0 : Mode3 → ℂ := fun k ↦
        (ν₁ : ℂ) * fourierDerivCoeff L₁ L₂ h 0 (fourierDerivCoeff L₁ L₂ h 0 (vt i)) k
      let f1 : Mode3 → ℂ := fun k ↦
        (ν₂ : ℂ) * fourierDerivCoeff L₁ L₂ h 1 (fourierDerivCoeff L₁ L₂ h 1 (vt i)) k
      let f2 : Mode3 → ℂ := fun k ↦
        (ν₃ : ℂ) * fourierDerivCoeff L₁ L₂ h 2 (fourierDerivCoeff L₁ L₂ h 2 (vt i)) k
      have hd_l1 : ∀ r : Fin 3, Summable fun k ↦
          ‖fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h r (vt i)) k‖ :=
        fun r ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hd2vt2 i r)
      have hf0 : Summable fun k ↦ ‖f0 k‖ := ((hd_l1 0).mul_left |ν₁|).congr fun k ↦ by
        simp [f0, Complex.norm_real]
      have hf1 : Summable fun k ↦ ‖f1 k‖ := ((hd_l1 1).mul_left |ν₂|).congr fun k ↦ by
        simp [f1, Complex.norm_real]
      have hf2 : Summable fun k ↦ ‖f2 k‖ := ((hd_l1 2).mul_left |ν₃|).congr fun k ↦ by
        simp [f2, Complex.norm_real]
      have hf01 : Summable fun k ↦ ‖(f0 + f1) k‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_add_le _ _) (hf0.add hf1)
      have hceq : cVisc = f0 + f1 + f2 := by
        ext k
        simp only [cVisc, f0, f1, f2, Pi.add_apply, fourierDerivCoeff_def, anisoViscCoeff_def]
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -((modeFreq L₁ L₂ h k 0 : ℂ) ^ 2 * (ν₁ : ℂ) +
          (modeFreq L₁ L₂ h k 1 : ℂ) ^ 2 * (ν₂ : ℂ) +
          (modeFreq L₁ L₂ h k 2 : ℂ) ^ 2 * (ν₃ : ℂ)) * vt i k * hI2
      rw [hceq, fourierEval_add hf01 hf2 x, fourierEval_add hf0 hf1 x,
        fourierEval_const_mul ν₁ x, fourierEval_const_mul ν₂ x, fourierEval_const_mul ν₃ x,
        Fin.sum_univ_three]
    have hAdv_ev : fourierEval L₁ L₂ h cAdv x = ∑ r : Fin 3, U r x * dV i r x := by
      rw [fourierEval_convect3DCoeff hL₁ hL₂ hh ha_herm hw_herm (hvt_herm i) ha2 hw2 (hvt3 i) x,
        Fin.sum_univ_three]
    have hStr_ev : fourierEval L₁ L₂ h cStr x = V 0 x * dVb i 0 x + V 1 x * dVb i 1 x := by
      have h0_herm : ∀ k : Mode3, (0 : Mode3 → ℂ) (-k) = starRingEnd ℂ ((0 : Mode3 → ℂ) k) := by
        intro k; simp
      rw [fourierEval_convect3DCoeff hL₁ hL₂ hh hvt_herm h0_herm (hvb_herm i) hvt2 h02 (hvb3 i) x]
      have hz : fourierEval L₁ L₂ h (0 : Mode3 → ℂ) x = 0 := by simp [fourierEval_def]
      rw [hz, zero_mul, add_zero]; rfl
    dsimp only [B]
    rw [hmode_fn, fourierEval_add hs4 hR1_l1 x, fourierEval_add hs3 hR0_l1 x,
      fourierEval_sub hs2 hStr_l1 x, fourierEval_sub hs1 hAdv_l1 x,
      fourierEval_sub hV_l1 hCor_l1 x, hVisc_ev, hAdv_ev, hStr_ev]
    rfl
  have hCor_zero : ∀ x, V 0 x * fourierEval L₁ L₂ h (coriolisCoeff γ vt 0) x +
      V 1 x * fourierEval L₁ L₂ h (coriolisCoeff γ vt 1) x = 0 := fun x ↦ by
    have h0 : coriolisCoeff γ vt 0 = fun k ↦ ((-γ : ℝ) : ℂ) * vt 1 k := by
      ext k; simp [coriolisCoeff_zero]
    have h1 : coriolisCoeff γ vt 1 = fun k ↦ (γ : ℂ) * vt 0 k := by
      ext k; simp [coriolisCoeff_one]
    rw [h0, h1, fourierEval_const_mul (-γ) x, fourierEval_const_mul γ x]
    ring
  have hR_c : Continuous R := ((hV_p 0).1.pow 2).add ((hV_p 1).1.pow 2)
  let fVisc : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ R x ^ 2 * (∑ i : Fin 2, V i x * (∑ r : Fin 3, νr r * d2V i r x))
  let fAdv : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ R x ^ 2 * (∑ i : Fin 2, V i x * (∑ r : Fin 3, U r x * dV i r x))
  let fStr : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun i r x ↦ R x ^ 2 * V i x * V r x * dVb i r x
  let fRey : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun i r x ↦ R x ^ 2 * V i x * dRri r i x
  have hsplit : (fun x ↦ R x ^ 2 * (V 0 x * B 0 x + V 1 x * B 1 x)) =
      fun x ↦ fVisc x - fAdv x -
        fStr 0 0 x - fStr 0 1 x - fStr 1 0 x - fStr 1 1 x +
        fRey 0 0 x + fRey 0 1 x + fRey 1 0 x + fRey 1 1 x := by
    ext x
    rw [hB_decomp 0 x, hB_decomp 1 x]
    have hc := hCor_zero x
    dsimp only [fVisc, fAdv, fStr, fRey]
    simp only [Fin.sum_univ_two]
    linear_combination -R x ^ 2 * hc
  have hiVisc : IntegrableOn fVisc (periodicBox L₁ L₂ h) volume := by
    have heq : fVisc = fun x ↦ R x ^ 2 *
        (V 0 x * (ν₁ * d2V 0 0 x + ν₂ * d2V 0 1 x + ν₃ * d2V 0 2 x) +
         V 1 x * (ν₁ * d2V 1 0 x + ν₂ * d2V 1 1 x + ν₃ * d2V 1 2 x)) := by
      ext x; dsimp only [fVisc]; simp only [Fin.sum_univ_two, Fin.sum_univ_three, νr]
    rw [heq]
    exact integrableOn_periodicBox_of_continuous ((hR_c.pow 2).mul
      (((hV_p 0).1.mul (((continuous_const.mul (hd2V_c 0 0)).add
        (continuous_const.mul (hd2V_c 0 1))).add (continuous_const.mul (hd2V_c 0 2)))).add
      ((hV_p 1).1.mul (((continuous_const.mul (hd2V_c 1 0)).add
        (continuous_const.mul (hd2V_c 1 1))).add (continuous_const.mul (hd2V_c 1 2))))))
  have hiAdv : IntegrableOn fAdv (periodicBox L₁ L₂ h) volume := by
    have heq : fAdv = fun x ↦ R x ^ 2 *
        (V 0 x * (U 0 x * dV 0 0 x + U 1 x * dV 0 1 x + U 2 x * dV 0 2 x) +
         V 1 x * (U 0 x * dV 1 0 x + U 1 x * dV 1 1 x + U 2 x * dV 1 2 x)) := by
      ext x; dsimp only [fAdv]; simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    rw [heq]
    exact integrableOn_periodicBox_of_continuous ((hR_c.pow 2).mul
      (((hV_p 0).1.mul ((((hU_p 0).1.mul (hdV_p 0 0).1).add
        ((hU_p 1).1.mul (hdV_p 0 1).1)).add ((hU_p 2).1.mul (hdV_p 0 2).1))).add
      ((hV_p 1).1.mul ((((hU_p 0).1.mul (hdV_p 1 0).1).add
        ((hU_p 1).1.mul (hdV_p 1 1).1)).add ((hU_p 2).1.mul (hdV_p 1 2).1)))))
  have hiStr : ∀ i r, IntegrableOn (fStr i r) (periodicBox L₁ L₂ h) volume := fun i r ↦
    integrableOn_periodicBox_of_continuous
      ((((hR_c.pow 2).mul (hV_p i).1).mul (hV_p r).1).mul (hdVb_c i r))
  have hiRey : ∀ i r, IntegrableOn (fRey i r) (periodicBox L₁ L₂ h) volume := fun i r ↦
    integrableOn_periodicBox_of_continuous (((hR_c.pow 2).mul (hV_p i).1).mul (hdRri_c r i))
  have h1 : IntegrableOn (fun x ↦ fVisc x - fAdv x) (periodicBox L₁ L₂ h) volume :=
    hiVisc.sub hiAdv
  have h2 : IntegrableOn (fun x ↦ fVisc x - fAdv x - fStr 0 0 x) (periodicBox L₁ L₂ h) volume :=
    h1.sub (hiStr 0 0)
  have h3 : IntegrableOn (fun x ↦ fVisc x - fAdv x - fStr 0 0 x - fStr 0 1 x)
      (periodicBox L₁ L₂ h) volume := h2.sub (hiStr 0 1)
  have h4 : IntegrableOn (fun x ↦ fVisc x - fAdv x - fStr 0 0 x - fStr 0 1 x - fStr 1 0 x)
      (periodicBox L₁ L₂ h) volume := h3.sub (hiStr 1 0)
  have h5 : IntegrableOn (fun x ↦
      fVisc x - fAdv x - fStr 0 0 x - fStr 0 1 x - fStr 1 0 x - fStr 1 1 x)
      (periodicBox L₁ L₂ h) volume := h4.sub (hiStr 1 1)
  have h6 : IntegrableOn (fun x ↦
      fVisc x - fAdv x - fStr 0 0 x - fStr 0 1 x - fStr 1 0 x - fStr 1 1 x + fRey 0 0 x)
      (periodicBox L₁ L₂ h) volume := h5.add (hiRey 0 0)
  have h7 : IntegrableOn (fun x ↦
      fVisc x - fAdv x - fStr 0 0 x - fStr 0 1 x - fStr 1 0 x - fStr 1 1 x +
        fRey 0 0 x + fRey 0 1 x) (periodicBox L₁ L₂ h) volume := h6.add (hiRey 0 1)
  have h8 : IntegrableOn (fun x ↦
      fVisc x - fAdv x - fStr 0 0 x - fStr 0 1 x - fStr 1 0 x - fStr 1 1 x +
        fRey 0 0 x + fRey 0 1 x + fRey 1 0 x) (periodicBox L₁ L₂ h) volume := h7.add (hiRey 1 0)
  have hint_eq : 6 * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (V 0 x * B 0 x + V 1 x * B 1 x) =
      (6 * ∫ x in periodicBox L₁ L₂ h, fVisc x) +
      ((-6) * ∫ x in periodicBox L₁ L₂ h, fAdv x) +
      ((-6) * ∫ x in periodicBox L₁ L₂ h, fStr 0 0 x) +
      ((-6) * ∫ x in periodicBox L₁ L₂ h, fStr 0 1 x) +
      ((-6) * ∫ x in periodicBox L₁ L₂ h, fStr 1 0 x) +
      ((-6) * ∫ x in periodicBox L₁ L₂ h, fStr 1 1 x) +
      (6 * ∫ x in periodicBox L₁ L₂ h, fRey 0 0 x) +
      (6 * ∫ x in periodicBox L₁ L₂ h, fRey 0 1 x) +
      (6 * ∫ x in periodicBox L₁ L₂ h, fRey 1 0 x) +
      (6 * ∫ x in periodicBox L₁ L₂ h, fRey 1 1 x) := by
    rw [hsplit, integral_add h8 (hiRey 1 1), integral_add h7 (hiRey 1 0),
      integral_add h6 (hiRey 0 1), integral_add h5 (hiRey 0 0),
      integral_sub h4 (hiStr 1 1), integral_sub h3 (hiStr 1 0),
      integral_sub h2 (hiStr 0 1), integral_sub h1 (hiStr 0 0),
      integral_sub hiVisc hiAdv]
    ring
  let Y6 : ℝ := ∫ x in periodicBox L₁ L₂ h, R x ^ 3
  let D6 : ℝ := ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2)
  have hY6_nn : 0 ≤ Y6 := integral_nonneg fun x ↦
    pow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) 3
  have hD6_nn : 0 ≤ D6 := integral_nonneg fun x ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hVisc_le : 6 * ∫ x in periodicBox L₁ L₂ h, fVisc x ≤ -6 * νmin * D6 :=
    l6_visc_term_le hν₁ hν₂ hν₃ hL₁ hL₂ hh (fun i ↦ (hV_p i).1) (fun i r ↦ (hdV_p i r).1)
      hd2V_c (fun i ↦ (hV_p i).2) (fun i r ↦ (hdV_p i r).2) hVd hdVd
  have hAdv_eq : (-6) * ∫ x in periodicBox L₁ L₂ h, fAdv x = 0 :=
    l6_advect_term_eq_zero hL₁ hL₂ hh (fun r ↦ (hU_p r).1) hdU_c (fun r ↦ (hU_p r).2) hUd hU_div
      (fun i ↦ (hV_p i).1) (fun i r ↦ (hdV_p i r).1) (fun i ↦ (hV_p i).2) hVd
  have hVb_bds : ∀ i,
      (∫ x in periodicBox L₁ L₂ h, Vb i x ^ 2 ≤ boxVolume L₁ L₂ h * E0) ∧
      (∫ x in periodicBox L₁ L₂ h, Vb i x ^ 2 ≤
        (poincareFreqSq L₁ L₂ h)⁻¹ * (boxVolume L₁ L₂ h * G1)) ∧
      (∫ x in periodicBox L₁ L₂ h, dVb i 0 x ^ 2 ≤ boxVolume L₁ L₂ h * G1) := fun i ↦
    l6_proj_l2_poinc_d0_bounds hL₁ hL₂ hh i ha3 (hvb_herm i) (barotropicZeroMean_zero (a i))
      (barotropicZeroMean_norm_le (a i)) hE0
  have hV_bds : ∀ j,
      (∫ x in periodicBox L₁ L₂ h, V j x ^ 2 ≤ boxVolume L₁ L₂ h * E0) ∧
      (∫ x in periodicBox L₁ L₂ h, V j x ^ 2 ≤
        (poincareFreqSq L₁ L₂ h)⁻¹ * (boxVolume L₁ L₂ h * G1)) ∧
      (∫ x in periodicBox L₁ L₂ h, dV j 0 x ^ 2 ≤ boxVolume L₁ L₂ h * G1) := fun j ↦
    l6_proj_l2_poinc_d0_bounds hL₁ hL₂ hh j ha3 (hvt_herm j) (modeBaroclinic_zero (a j))
      (modeBaroclinic_norm_le (a j)) hE0
  let P : ℝ := poincareFreqSq L₁ L₂ h
  let K : ℝ → ℝ := fun C ↦
    C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / νmin +
    243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (νmin / 2) ^ 3
  have hK_le : ∀ C : ℝ, 0 ≤ C →
      (C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / (2 * (νmin / 2)) +
        (243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / ((νmin / 2) ^ 3)) *
          (boxVolume L₁ L₂ h * E0)) * (boxVolume L₁ L₂ h * G1) * Y6 ≤
      K C * (1 + boxVolume L₁ L₂ h * E0) * (boxVolume L₁ L₂ h * G1) * Y6 := fun C hC ↦ by
    have hP_pos : 0 < P := poincareFreqSq_pos hL₁ hL₂ hh
    have hA1 : 0 ≤ C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / νmin := by positivity
    have hA2 : 0 ≤ 243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (νmin / 2) ^ 3 := by positivity
    have hcoef : C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / (2 * (νmin / 2)) +
          (243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / ((νmin / 2) ^ 3)) *
            (boxVolume L₁ L₂ h * E0) ≤
        K C * (1 + boxVolume L₁ L₂ h * E0) := by
      have h2η : 2 * (νmin / 2) = νmin := by ring
      rw [h2η]; dsimp only [K]
      nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hG₁_nn) hY6_nn
  have hStr_le : ∀ i r : Fin 2,
      (-6) * ∫ x in periodicBox L₁ L₂ h, fStr i r x ≤
        (νmin / 2) * D6 +
          K (5760 / h) * (1 + boxVolume L₁ L₂ h * E0) * (boxVolume L₁ L₂ h * G1) * Y6 :=
    fun i r ↦
      (l6_stretching_term_le hL₁ hL₂ hh hη hE₀_nn hG₁_nn i r (fun j ↦ (hV_p j).1)
        (fun j s ↦ (hdV_p j s).1) (fun j ↦ (hV_p j).2) hVd
        (hVb_p i).1 (hdVb_c i 0) (hdVb_c i r) (hVb_p i).2
        (fun y z ↦ fourierEval_barotropicZeroMean_slabJoin y z)
        (hVbd i 0) (hVbd i r) (hVb_bds i).1 (hVb_bds i).2.1 (hVb_bds i).2.2).trans
        (add_le_add le_rfl (hK_le (5760 / h) (by positivity)))
  have hRey_le : ∀ i r : Fin 2,
      6 * ∫ x in periodicBox L₁ L₂ h, fRey i r x ≤
        (νmin / 2) * D6 +
          K (19584 / h) * (1 + boxVolume L₁ L₂ h * E0) * (boxVolume L₁ L₂ h * G1) * Y6 :=
    fun i r ↦
      (l6_reynolds_term_le hL₁ hL₂ hh hη hE₀_nn hG₁_nn i r (fun j ↦ (hV_p j).1)
        (fun j s ↦ (hdV_p j s).1) (fun j ↦ (hV_p j).2) hVd
        (hRri_p r i).1 (hdRri_c r i) (hRri_p r i).2 (hRrid r i)
        (fun y z ↦ fourierEval_reynoldsCoeff_slabJoin hL₁ hL₂ hh hvt_herm hvt2 r i y z)
        (fun j ↦ (hV_bds j).1) (fun j ↦ (hV_bds j).2.1) (fun j ↦ (hV_bds j).2.2)).trans
        (add_le_add le_rfl (hK_le (19584 / h) (by positivity)))
  have hrate : l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h = 4 * K (5760 / h) + 4 * K (19584 / h) := rfl
  rw [hint_eq, hAdv_eq, hrate]
  have hD_drop : 0 ≤ 2 * νmin * D6 := mul_nonneg (mul_nonneg (by norm_num) hνmin.le) hD6_nn
  linarith [hVisc_le, hStr_le 0 0, hStr_le 0 1, hStr_le 1 0, hStr_le 1 1,
    hRey_le 0 0, hRey_le 0 1, hRey_le 1 0, hRey_le 1 1]

end BaroclinicStep

section BaroclinicGlobal

/-- `AEStronglyMeasurable` on a product measure for a real Fourier series whose coefficients are
`AEStronglyMeasurable` in time and a.e. `ℓ¹`-summable. -/
private lemma aestronglyMeasurable_fourierEval_prod {L₁ L₂ h : ℝ}
    {μs : Measure ℝ} {μx : Measure (EuclideanSpace ℝ (Fin 3))}
    {c : ℝ → Mode3 → ℂ}
    (hc_meas : ∀ k : Mode3, AEStronglyMeasurable (fun s ↦ c s k) μs)
    (hc_l1 : ∀ᵐ s ∂μs, Summable fun k : Mode3 ↦ ‖c s k‖) :
    AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      fourierEval L₁ L₂ h (c p.1) p.2) (μs.prod μx) := by
  have hpart : ∀ N : ℕ, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      (∑ k ∈ modeBox N, c p.1 k * perMode L₁ L₂ h k p.2).re) (μs.prod μx) := fun N ↦ by
    refine Complex.continuous_re.comp_aestronglyMeasurable ?_
    refine Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦ ?_
    exact ((hc_meas k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (((contDiff_perMode k).continuous.aestronglyMeasurable).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  refine aestronglyMeasurable_of_tendsto_ae atTop hpart ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μs) (ν := μx)).ae hc_l1] with p hp
  have hsum : Summable fun k : Mode3 ↦ c p.1 k * perMode L₁ L₂ h k p.2 :=
    Summable.of_norm_bounded hp fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
  exact (Complex.continuous_re.continuousAt.tendsto).comp (tendsto_sum_modeBox hsum)

/-- Product-space integrability of the baroclinic `L⁶` time-evolution identity:
for any `IsSpectralPELocalSol`, the spatial integral `Y₆(t) = ∫_Ω (V₀² + V₁²)³` satisfies
`Y₆(t) - Y₆(0) = ∫₀ᵗ 6 ∫_Ω R² (V₀ B₀ + V₁ B₁)`, is `AEStronglyMeasurable`, and is uniformly
bounded on `[0, T]`. -/
theorem peLocalSol_baroclinic_l6_identity {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a) :
    let V : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun t i ↦ fourierEval L₁ L₂ h (modeBaroclinic (a t i))
    let B : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun s i ↦ fourierEval L₁ L₂ h (modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i))
    let R : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ V t 0 x ^ 2 + V t 1 x ^ 2
    let Y6 : ℝ → ℝ := fun t ↦ ∫ x in periodicBox L₁ L₂ h, R t x ^ 3
    (AEStronglyMeasurable Y6 (volume.restrict (Icc 0 T))) ∧
    (∃ M : ℝ, ∀ t ∈ Icc 0 T, Y6 t ≤ M) ∧
    (∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ 6 * ∫ x in periodicBox L₁ L₂ h,
        R s x ^ 2 * (V s 0 x * B s 0 x + V s 1 x * B s 1 x)) (Ioo 0 t) volume ∧
      Y6 t - Y6 0 = ∫ s in Ioo 0 t,
        6 * ∫ x in periodicBox L₁ L₂ h, R s x ^ 2 * (V s 0 x * B s 0 x + V s 1 x * B s 1 x)) := by
  intro V B R Y6
  obtain ⟨B₀, hB₀⟩ := hsol.h3_bdd
  let B3 : ℝ := max B₀ 0
  have hB3_nn : 0 ≤ B3 := le_max_right _ _
  have hB3 : ∀ s ∈ Icc 0 T,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) ≤ B3 :=
    fun s hs ↦ (hB₀ s hs).trans (le_max_left _ _)
  let CV : ℝ := Real.sqrt (sobolevConst L₁ L₂ h * B3)
  have hCV_nn : 0 ≤ CV := Real.sqrt_nonneg _
  have hS_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  have hV_l1_le : ∀ s ∈ Icc 0 T, ∀ i : Fin 2,
      Summable (fun k : Mode3 ↦ ‖modeBaroclinic (a s i) k‖) ∧
      (∑' k : Mode3, ‖modeBaroclinic (a s i) k‖) ≤ CV := fun s hs i ↦ by
    have h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖modeBaroclinic (a s i) k‖ ^ 2 :=
      summable_modeWeight_mono (by decide : 2 ≤ 3)
        (summable_modeWeight_modeBaroclinic (hsol.h3 s hs i))
    have hl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh h2
    refine ⟨hl1, ?_⟩
    have hsq := tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh h2
    have h2_le_3 : (∑' k : Mode3,
        modeWeight L₁ L₂ h 2 k * ‖modeBaroclinic (a s i) k‖ ^ 2) ≤ B3 := by
      have h1 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖modeBaroclinic (a s i) k‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2 :=
        h2.tsum_le_tsum (fun k ↦ mul_le_mul (modeWeight_mono_order (by decide : 2 ≤ 3) k)
          (pow_le_pow_left₀ (norm_nonneg _) (modeBaroclinic_norm_le _ k) 2) (sq_nonneg _)
          (modeWeight_pos 3 k).le) (hsol.h3 s hs i)
      exact h1.trans ((Finset.single_le_sum
        (f := fun j : Fin 2 ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s j k‖ ^ 2)
        (fun j _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        (Finset.mem_univ i)).trans (hB3 s hs))
    have hsq' : (∑' k : Mode3, ‖modeBaroclinic (a s i) k‖) ^ 2 ≤ CV ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hS_nn hB3_nn)]
      exact hsq.trans (mul_le_mul_of_nonneg_left h2_le_3 hS_nn)
    have habs := sq_le_sq.mp hsq'
    rwa [abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _), abs_of_nonneg hCV_nn] at habs
  have hV_abs : ∀ s ∈ Icc 0 T, ∀ i x, |V s i x| ≤ CV := fun s hs i x ↦ by
    obtain ⟨hl1, hle⟩ := hV_l1_le s hs i
    have hsum : Summable fun k ↦ modeBaroclinic (a s i) k * perMode L₁ L₂ h k x :=
      Summable.of_norm_bounded hl1 fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
    calc |V s i x| ≤ ‖∑' k : Mode3, modeBaroclinic (a s i) k * perMode L₁ L₂ h k x‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑' k : Mode3, ‖modeBaroclinic (a s i) k * perMode L₁ L₂ h k x‖ :=
          norm_tsum_le_tsum_norm hsum.norm
      _ = ∑' k : Mode3, ‖modeBaroclinic (a s i) k‖ :=
          tsum_congr fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
      _ ≤ CV := hle
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  let Crhs : ℝ := 6 * νmax ^ 2 + 6 * γ ^ 2 + 1152 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B3 ^ 2
  let g : ℝ → ℝ := fun s ↦
    (sobolevConst L₁ L₂ h + Crhs *
      (1 + ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2)) / 2
  have hg_int : IntegrableOn g (Icc 0 T) volume := by
    have h4sum : IntegrableOn (fun s ↦
        ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2) (Icc 0 T) volume := by
      have heq : (fun s ↦ ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2) =
          fun s ↦ (∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s 0 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s 1 k‖ ^ 2) := by
        ext s; rw [Fin.sum_univ_two]
      rw [heq]; exact (hsol.h4_int 0).add (hsol.h4_int 1)
    exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add h4sum).const_mul Crhs)).div_const 2
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by
    have hCrhs : 0 ≤ Crhs := by dsimp only [Crhs]; positivity
    have h4nn : 0 ≤ ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun k ↦
        mul_nonneg (modeWeight_pos 4 k).le (sq_nonneg _)
    dsimp only [g]
    nlinarith
  have hB_l1_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i : Fin 2,
      Summable (fun k : Mode3 ↦ ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖) ∧
      (∑' k : Mode3, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖) ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.h4_ae] with s hs h4 i
    obtain ⟨h2s, h2le⟩ := peModalRHS_h2_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hB3_nn h4 (hB3 s hs) i
    have h2b := summable_modeWeight_modeBaroclinic h2s
    have hl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh h2b
    refine ⟨hl1, ?_⟩
    have hsq := tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh h2b
    have h2b_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖ ^ 2) ≤
        Crhs * (1 + ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2) :=
      (h2b.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (modeBaroclinic_norm_le _ k) 2)
        (modeWeight_pos 2 k).le) h2s).trans h2le
    have hsq' : (∑' k : Mode3, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖) ^ 2 ≤
        g s ^ 2 := by
      have h1 := hsq.trans (mul_le_mul_of_nonneg_left h2b_le hS_nn)
      have h2 : sobolevConst L₁ L₂ h *
          (Crhs * (1 + ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2)) ≤
          g s ^ 2 := by
        dsimp only [g]
        nlinarith [sq_nonneg (sobolevConst L₁ L₂ h -
          Crhs * (1 + ∑ j : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a s j k‖ ^ 2))]
      exact h1.trans h2
    have habs := sq_le_sq.mp hsq'
    rwa [abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _), abs_of_nonneg (hg_nn s)] at habs
  have hbr_int : ∀ i k, IntegrableOn
      (fun s ↦ modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k) (Icc 0 T) volume :=
    fun i k ↦ by
      by_cases hk : k 2 = 0
      · simp only [modeBaroclinic_apply, hk, ↓reduceIte]; exact integrableOn_zero
      · simp only [modeBaroclinic_apply, hk, ↓reduceIte]; exact hsol.rhs_int i k
  have hB_abs_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ i x, |B s i x| ≤ g s := by
    filter_upwards [hB_l1_ae] with s hs i x
    obtain ⟨hl1, hle⟩ := hs i
    have hsum : Summable fun k ↦
        modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x :=
      Summable.of_norm_bounded hl1 fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
    calc |B s i x| ≤ ‖∑' k : Mode3,
          modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑' k : Mode3,
          ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x‖ :=
          norm_tsum_le_tsum_norm hsum.norm
      _ = ∑' k : Mode3, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖ :=
          tsum_congr fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
      _ ≤ g s := hle
  have hB_meas_x : ∀ i x, AEStronglyMeasurable (fun s ↦ B s i x) (volume.restrict (Icc 0 T)) := by
    intro i x
    have hpart : ∀ N : ℕ, AEStronglyMeasurable (fun s ↦
        (∑ k ∈ modeBox N, modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
          perMode L₁ L₂ h k x).re) (volume.restrict (Icc 0 T)) := fun N ↦
      Complex.continuous_re.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          (hbr_int i k).aestronglyMeasurable.mul aestronglyMeasurable_const)
    refine aestronglyMeasurable_of_tendsto_ae atTop hpart ?_
    filter_upwards [hB_l1_ae] with s hs
    have hsum : Summable fun k ↦
        modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x :=
      Summable.of_norm_bounded (hs i).1 fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
    exact (Complex.continuous_re.continuousAt.tendsto).comp (tendsto_sum_modeBox hsum)
  have hB_int_x : ∀ i x, IntegrableOn (fun s ↦ B s i x) (Icc 0 T) volume := fun i x ↦
    Integrable.mono' hg_int (hB_meas_x i x) (by
      filter_upwards [hB_abs_ae] with s hs; simpa only [Real.norm_eq_abs] using hs i x)
  have hV_eq_int : ∀ i x, ∀ t ∈ Icc 0 T, V t i x = V 0 i x + ∫ s in Ioo 0 t, B s i x := by
    intro i x t ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    let μt : Measure ℝ := volume.restrict (Ioo 0 t)
    have hterm_int : ∀ k : Mode3, Integrable
        (fun s ↦ modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
          perMode L₁ L₂ h k x) μt := fun k ↦
      ((hbr_int i k).mono_set hsub).mul_const _
    have htsum_norm : Summable fun k : Mode3 ↦
        ∫ s, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
          perMode L₁ L₂ h k x‖ ∂μt := by
      refine summable_of_sum_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (c := ∫ s in Icc 0 T, g s) fun S ↦ ?_
      rw [← integral_finsetSum S fun k _ ↦ (hterm_int k).norm]
      have hae_le : (fun s ↦ ∑ k ∈ S, ‖modeBaroclinic
          (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x‖) ≤ᵐ[μt] g := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hB_l1_ae] with s hs
        calc ∑ k ∈ S, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
              perMode L₁ L₂ h k x‖
            = ∑ k ∈ S, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖ :=
              Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_perMode, mul_one]
          _ ≤ ∑' k : Mode3, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖ :=
              (hs i).1.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)
          _ ≤ g s := (hs i).2
      exact (integral_mono_ae (integrable_finsetSum S fun k _ ↦ (hterm_int k).norm)
        (hg_int.mono_set hsub) hae_le).trans
        (setIntegral_mono_set hg_int (Eventually.of_forall hg_nn) hsub.eventuallySubset)
    have hswap := integral_tsum_of_summable_integral_norm hterm_int htsum_norm
    have htsum_int : Integrable (fun s ↦ ∑' k : Mode3,
        modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x) μt := by
      have hmeas : AEStronglyMeasurable (fun s ↦ ∑' k : Mode3,
          modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x) μt := by
        refine aestronglyMeasurable_of_tendsto_ae atTop (fun (N : ℕ) ↦
          Finset.aestronglyMeasurable_fun_sum (modeBox N)
            fun k _ ↦ (hterm_int k).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hB_l1_ae] with s hs
        have hsum : Summable fun k ↦
            modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x :=
          Summable.of_norm_bounded (hs i).1 fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
        exact tendsto_sum_modeBox hsum
      refine Integrable.mono' (hg_int.mono_set hsub) hmeas ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hB_l1_ae] with s hs
      have hsum : Summable fun k ↦
          modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k * perMode L₁ L₂ h k x :=
        Summable.of_norm_bounded (hs i).1 fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
      calc ‖∑' k : Mode3, modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
            perMode L₁ L₂ h k x‖
          ≤ ∑' k : Mode3, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
            perMode L₁ L₂ h k x‖ := norm_tsum_le_tsum_norm hsum.norm
        _ = ∑' k : Mode3, ‖modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k‖ :=
            tsum_congr fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
        _ ≤ g s := (hs i).2
    have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM htsum_int
    have hterm_eq : ∀ k : Mode3,
        (∫ s, modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
          perMode L₁ L₂ h k x ∂μt) =
        modeBaroclinic (a t i) k * perMode L₁ L₂ h k x -
          modeBaroclinic (a 0 i) k * perMode L₁ L₂ h k x := fun k ↦ by
      dsimp only [μt]
      rw [integral_mul_const]
      by_cases hk : k 2 = 0
      · simp [modeBaroclinic_apply, hk]
      · simp only [modeBaroclinic_apply, hk, ↓reduceIte, hsol.init]
        rw [hsol.eq_int t ht i k]; ring
    have hst : Summable fun k ↦ modeBaroclinic (a t i) k * perMode L₁ L₂ h k x :=
      Summable.of_norm_bounded (hV_l1_le t ht i).1 fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
    have hs0 : Summable fun k ↦ modeBaroclinic (a 0 i) k * perMode L₁ L₂ h k x :=
      Summable.of_norm_bounded (hV_l1_le 0 ⟨le_rfl, hT⟩ i).1 fun k ↦ by
        rw [norm_mul, norm_perMode, mul_one]
    have hint_eq : ∫ s in Ioo 0 t, B s i x = V t i x - V 0 i x := by
      calc ∫ s in Ioo 0 t, B s i x
          = (∫ s, ∑' k : Mode3, modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
              perMode L₁ L₂ h k x ∂μt).re := by
            simpa only [μt, B, fourierEval_def, Complex.reCLM_apply] using hre
        _ = (∑' k : Mode3, ∫ s, modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i) k *
              perMode L₁ L₂ h k x ∂μt).re := by rw [← hswap]
        _ = (∑' k : Mode3, (modeBaroclinic (a t i) k * perMode L₁ L₂ h k x -
              modeBaroclinic (a 0 i) k * perMode L₁ L₂ h k x)).re := by simp_rw [hterm_eq]
        _ = V t i x - V 0 i x := by rw [hst.tsum_sub hs0, Complex.sub_re]; rfl
    linarith
  have hV_prod_meas : ∀ i : Fin 2, AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ V p.1 i p.2)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (periodicBox L₁ L₂ h))) := fun i ↦
    aestronglyMeasurable_fourierEval_prod (c := fun s ↦ modeBaroclinic (a s i))
      (fun k ↦ by
        by_cases hk : k 2 = 0
        · simp only [modeBaroclinic_apply, hk, ↓reduceIte]; exact aestronglyMeasurable_const
        · simp only [modeBaroclinic_apply, hk, ↓reduceIte]
          exact (hsol.cont i k).aestronglyMeasurable measurableSet_Icc)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hV_l1_le s hs i).1)
  have hB_prod_meas : ∀ i : Fin 2, AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ B p.1 i p.2)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (periodicBox L₁ L₂ h))) := fun i ↦
    aestronglyMeasurable_fourierEval_prod
      (c := fun s ↦ modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i))
      (fun k ↦ (hbr_int i k).aestronglyMeasurable)
      (by filter_upwards [hB_l1_ae] with s hs; exact (hs i).1)
  have hY6_meas : AEStronglyMeasurable Y6 (volume.restrict (Icc 0 T)) :=
    ((((hV_prod_meas 0).pow 2).add ((hV_prod_meas 1).pow 2)).pow 3).integral_prod_right'
  have hY6_bdd : ∀ t ∈ Icc 0 T,
      Y6 t ≤ volume.real (periodicBox L₁ L₂ h) * (2 * CV ^ 2) ^ 3 := fun t ht ↦ by
    have hV_c : ∀ i, Continuous (V t i) := fun i ↦
      (fourierEval_props hL₁ hL₂ hh le_rfl (modeBaroclinic_herm (hsol.herm t ht i))
        (summable_modeWeight_mono (by decide : 2 ≤ 3)
          (summable_modeWeight_modeBaroclinic (hsol.h3 t ht i)))).2.1
    have hle : ∫ x in periodicBox L₁ L₂ h, R t x ^ 3 ≤
        ∫ _ in periodicBox L₁ L₂ h, (2 * CV ^ 2) ^ 3 := by
      refine integral_mono
        (integrableOn_periodicBox_of_continuous ((((hV_c 0).pow 2).add ((hV_c 1).pow 2)).pow 3))
        (integrableOn_periodicBox_of_continuous continuous_const) fun x ↦ ?_
      have h0 : V t 0 x ^ 2 ≤ CV ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV_abs t ht 0 x) 2
      have h1 : V t 1 x ^ 2 ≤ CV ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV_abs t ht 1 x) 2
      exact pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (by dsimp only [R]; linarith) 3
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
  refine ⟨hY6_meas, ⟨volume.real (periodicBox L₁ L₂ h) * (2 * CV ^ 2) ^ 3, hY6_bdd⟩, fun t ht ↦ ?_⟩
  have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hpt : ∀ x, R t x ^ 3 - R 0 x ^ 3 =
      6 * ∫ s in Ioo 0 t, R s x ^ 2 * (V s 0 x * B s 0 x + V s 1 x * B s 1 x) := fun x ↦ by
    have h := sum_sq_pow_sub_eq_integral (ι := Fin 2)
      (fun i ↦ hB_int_x i x) (fun i ↦ hV_eq_int i x) 2 t ht
    simp only [Fin.sum_univ_two] at h
    norm_num at h
    exact h
  have hV_c_t : ∀ s ∈ Icc 0 T, ∀ i, Continuous (V s i) := fun s hs i ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl (modeBaroclinic_herm (hsol.herm s hs i))
      (summable_modeWeight_mono (by decide : 2 ≤ 3)
        (summable_modeWeight_modeBaroclinic (hsol.h3 s hs i)))).2.1
  have hRt_int : IntegrableOn (fun x ↦ R t x ^ 3) (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous
      ((((hV_c_t t ht 0).pow 2).add ((hV_c_t t ht 1).pow 2)).pow 3)
  have hR0_int : IntegrableOn (fun x ↦ R 0 x ^ 3) (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous
      ((((hV_c_t 0 ⟨le_rfl, hT⟩ 0).pow 2).add ((hV_c_t 0 ⟨le_rfl, hT⟩ 1).pow 2)).pow 3)
  let μt : Measure ℝ := volume.restrict (Ioo 0 t)
  let μx : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict (periodicBox L₁ L₂ h)
  let F : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ R p.1 p.2 ^ 2 * (V p.1 0 p.2 * B p.1 0 p.2 + V p.1 1 p.2 * B p.1 1 p.2)
  have hF_meas : AEStronglyMeasurable F (μt.prod μx) := by
    have hV_m : ∀ i, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ V p.1 i p.2)
        (μt.prod μx) := fun i ↦
      (hV_prod_meas i).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hB_m : ∀ i, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ B p.1 i p.2)
        (μt.prod μx) := fun i ↦
      (hB_prod_meas i).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    exact ((((hV_m 0).pow 2).add ((hV_m 1).pow 2)).pow 2).mul
      (((hV_m 0).mul (hB_m 0)).add ((hV_m 1).mul (hB_m 1)))
  have hF_dom : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (8 * CV ^ 5) * g p.1)
      (μt.prod μx) := by
    have h1 : Integrable (fun s ↦ (8 * CV ^ 5) * g s) μt := (hg_int.mono_set hsub).const_mul _
    have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) μx :=
      integrableOn_periodicBox_of_continuous continuous_const
    simpa only [mul_one] using h1.mul_prod h2
  have hF_int : Integrable F (μt.prod μx) := by
    refine Integrable.mono' hF_dom hF_meas ?_
    have hae_s : ∀ᵐ s ∂μt, s ∈ Icc 0 T ∧ ∀ i x, |B s i x| ≤ g s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hB_abs_ae] with s hs hB
      exact ⟨hsub hs, hB⟩
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μx)).ae hae_s] with
      p ⟨hp, hBp⟩
    have h0 : |V p.1 0 p.2| ≤ CV := hV_abs p.1 hp 0 p.2
    have h1 : |V p.1 1 p.2| ≤ CV := hV_abs p.1 hp 1 p.2
    have hRle : R p.1 p.2 ≤ 2 * CV ^ 2 := by
      have hs0 : V p.1 0 p.2 ^ 2 ≤ CV ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hs1 : V p.1 1 p.2 ^ 2 ≤ CV ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      dsimp only [R]; linarith
    have hRnn : 0 ≤ R p.1 p.2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hR2 : R p.1 p.2 ^ 2 ≤ 4 * CV ^ 4 := by
      calc R p.1 p.2 ^ 2 ≤ (2 * CV ^ 2) ^ 2 := pow_le_pow_left₀ hRnn hRle 2
        _ = 4 * CV ^ 4 := by ring
    have hVB : |V p.1 0 p.2 * B p.1 0 p.2 + V p.1 1 p.2 * B p.1 1 p.2| ≤ 2 * CV * g p.1 := by
      have ha0 : |V p.1 0 p.2 * B p.1 0 p.2| ≤ CV * g p.1 := by
        rw [abs_mul]; exact mul_le_mul h0 (hBp 0 p.2) (abs_nonneg _) hCV_nn
      have ha1 : |V p.1 1 p.2 * B p.1 1 p.2| ≤ CV * g p.1 := by
        rw [abs_mul]; exact mul_le_mul h1 (hBp 1 p.2) (abs_nonneg _) hCV_nn
      exact (abs_add_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc R p.1 p.2 ^ 2 * |V p.1 0 p.2 * B p.1 0 p.2 + V p.1 1 p.2 * B p.1 1 p.2|
        ≤ (4 * CV ^ 4) * (2 * CV * g p.1) :=
          mul_le_mul hR2 hVB (abs_nonneg _) (by positivity)
      _ = (8 * CV ^ 5) * g p.1 := by ring
  refine ⟨(hF_int.integral_prod_left).const_mul 6, ?_⟩
  have hswap := MeasureTheory.integral_integral_swap (f := fun s x ↦ F (s, x)) hF_int
  calc Y6 t - Y6 0
      = ∫ x in periodicBox L₁ L₂ h, (R t x ^ 3 - R 0 x ^ 3) := (integral_sub hRt_int hR0_int).symm
    _ = ∫ x in periodicBox L₁ L₂ h, 6 * ∫ s in Ioo 0 t, F (s, x) := by
        refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ hpt x
    _ = 6 * ∫ x in periodicBox L₁ L₂ h, ∫ s in Ioo 0 t, F (s, x) := integral_const_mul _ _
    _ = 6 * ∫ s in Ioo 0 t, ∫ x in periodicBox L₁ L₂ h, F (s, x) := by rw [← hswap]
    _ = ∫ s in Ioo 0 t, 6 * ∫ x in periodicBox L₁ L₂ h, F (s, x) := (integral_const_mul _ _).symm

/-- **Cao–Titi Stage 2**: uniform-in-`T` baroclinic `L⁶` a priori bound for any spectral local
strong solution of the 3D viscous periodic primitive equations. -/
theorem peLocalSol_baroclinic_l6_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let E0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
    let Y0 : ℝ := ∫ x in periodicBox L₁ L₂ h,
      (fourierEval L₁ L₂ h (modeBaroclinic (a₀ 0)) x ^ 2 +
        fourierEval L₁ L₂ h (modeBaroclinic (a₀ 1)) x ^ 2) ^ 3
    ∀ t ∈ Icc 0 T,
      ∫ x in periodicBox L₁ L₂ h,
          (fourierEval L₁ L₂ h (modeBaroclinic (a t 0)) x ^ 2 +
            fourierEval L₁ L₂ h (modeBaroclinic (a t 1)) x ^ 2) ^ 3 ≤
        Y0 * Real.exp (l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h * (1 + boxVolume L₁ L₂ h * E0) *
          boxVolume L₁ L₂ h * (E0 / (2 * νmin))) := by
  intro νmin E0 Y0
  obtain ⟨hE0_t, hG1_int, hG1_le, _⟩ :=
    peLocalSol_zeroMean_l2_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  obtain ⟨hY6_meas, ⟨MY, hMY⟩, hY6_id⟩ :=
    peLocalSol_baroclinic_l6_identity hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  let V : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun t i ↦ fourierEval L₁ L₂ h (modeBaroclinic (a t i))
  let B : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun s i ↦ fourierEval L₁ L₂ h (modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i))
  let R : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ V t 0 x ^ 2 + V t 1 x ^ 2
  let Y6 : ℝ → ℝ := fun t ↦ ∫ x in periodicBox L₁ L₂ h, R t x ^ 3
  let K0 : ℝ := l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h * (1 + boxVolume L₁ L₂ h * E0) * boxVolume L₁ L₂ h
  let agron : ℝ → ℝ := fun s ↦ K0 * ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  have hE0_nn : 0 ≤ E0 := Finset.sum_nonneg fun i _ ↦
    tsum_nonneg fun k ↦ by split_ifs <;> positivity
  have hvol_nn : 0 ≤ boxVolume L₁ L₂ h := (boxVolume_pos hL₁ hL₂ hh).le
  have hK0_nn : 0 ≤ K0 :=
    mul_nonneg (mul_nonneg (l6GrowthRate_nonneg hν₁ hν₂ hν₃ hL₁ hL₂ hh)
      (by linarith [mul_nonneg hvol_nn hE0_nn])) hvol_nn
  have ha0 : ∀ s ∈ Icc 0 T, 0 ≤ agron s := fun s _ ↦
    mul_nonneg hK0_nn (Finset.sum_nonneg fun i _ ↦
      tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
  have ha_int : IntegrableOn agron (Icc 0 T) volume := hG1_int.const_mul K0
  have hY6_nn : ∀ s, 0 ≤ Y6 s := fun s ↦
    integral_nonneg fun x ↦ pow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) 3
  have hay_int : IntegrableOn (fun s ↦ agron s * Y6 s) (Icc 0 T) volume := by
    refine Integrable.mono' (ha_int.const_mul (max MY 0))
      (ha_int.aestronglyMeasurable.mul hY6_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0 s hs) (hY6_nn s)), mul_comm (max MY 0)]
    exact mul_le_mul_of_nonneg_left ((hMY s hs).trans (le_max_left _ _)) (ha0 s hs)
  have hineq : ∀ t ∈ Icc 0 T,
      Y6 t + (∫ _ in Ioo 0 t, (0 : ℝ)) ≤
        Y6 0 + (∫ _ in Ioo 0 t, (0 : ℝ)) + ∫ s in Ioo 0 t, agron s * Y6 s := by
    intro t ht
    rw [integral_zero, add_zero, add_zero]
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    obtain ⟨hlhs_int, hid⟩ := hY6_id t ht
    have hstep_ae : (fun s ↦ 6 * ∫ x in periodicBox L₁ L₂ h,
        R s x ^ 2 * (V s 0 x * B s 0 x + V s 1 x * B s 1 x)) ≤ᵐ[volume.restrict (Ioo 0 t)]
        fun s ↦ agron s * Y6 s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hsol.h4_ae] with s hs h4
      have hsT : s ∈ Icc 0 T := hsub hs
      have hst := peBaroclinic_l6_step (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hE0_nn (hsol.herm s hsT) h4
        (hsol.div s hsT) (hE0_t s hsT)
      simpa only [agron, K0, Y6, mul_assoc] using hst
    have hint_le : (∫ s in Ioo 0 t, 6 * ∫ x in periodicBox L₁ L₂ h,
          R s x ^ 2 * (V s 0 x * B s 0 x + V s 1 x * B s 1 x)) ≤
        ∫ s in Ioo 0 t, agron s * Y6 s :=
      integral_mono_ae hlhs_int (hay_int.mono_set hsub) hstep_ae
    linarith
  have hgron := gronwall_integral_with_dissipation hMY (fun _ _ ↦ le_rfl) ha0 (fun _ _ ↦ le_rfl)
    ha_int integrableOn_zero hay_int hineq
  intro t ht
  have hgt : Y6 t ≤ Y6 0 * Real.exp (∫ s in Ioo 0 t, agron s) := by
    simpa only [integral_zero, add_zero] using hgron t ht
  have hY0_eq : Y6 0 = Y0 := by simp only [Y6, R, V, hsol.init]; rfl
  rw [hY0_eq] at hgt
  have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hint_agron : ∫ s in Ioo 0 t, agron s ≤ K0 * (E0 / (2 * νmin)) := by
    calc ∫ s in Ioo 0 t, agron s
        ≤ ∫ s in Icc 0 T, agron s :=
          setIntegral_mono_set ha_int (ae_restrict_of_forall_mem measurableSet_Icc ha0)
            hsub.eventuallySubset
      _ = K0 * ∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ K0 * (E0 / (2 * νmin)) := mul_le_mul_of_nonneg_left hG1_le hK0_nn
  exact hgt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_agron)
    (by rw [← hY0_eq]; exact hY6_nn 0))

/-- Componentwise uniform-in-`T` baroclinic `L⁶` a priori bound `∫_Ω (ṽᵢ)⁶ ≤ M₆`. -/
theorem peLocalSol_baroclinic_l6_comp_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hT : 0 ≤ T)
    {a₀ : Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hsol : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let E0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
    let Y0 : ℝ := ∫ x in periodicBox L₁ L₂ h,
      (fourierEval L₁ L₂ h (modeBaroclinic (a₀ 0)) x ^ 2 +
        fourierEval L₁ L₂ h (modeBaroclinic (a₀ 1)) x ^ 2) ^ 3
    ∀ t ∈ Icc 0 T, ∀ i : Fin 2,
      ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (modeBaroclinic (a t i)) x ^ 6 ≤
        Y0 * Real.exp (l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h * (1 + boxVolume L₁ L₂ h * E0) *
          boxVolume L₁ L₂ h * (E0 / (2 * νmin))) := by
  intro νmin E0 Y0 t ht i
  have hmain := peLocalSol_baroclinic_l6_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol t ht
  have hV_c : ∀ j : Fin 2, Continuous (fourierEval L₁ L₂ h (modeBaroclinic (a t j))) := fun j ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl (modeBaroclinic_herm (hsol.herm t ht j))
      (summable_modeWeight_mono (by decide : 2 ≤ 3)
        (summable_modeWeight_modeBaroclinic (hsol.h3 t ht j)))).2.1
  have hmono : ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (modeBaroclinic (a t i)) x ^ 6 ≤
      ∫ x in periodicBox L₁ L₂ h,
        (fourierEval L₁ L₂ h (modeBaroclinic (a t 0)) x ^ 2 +
          fourierEval L₁ L₂ h (modeBaroclinic (a t 1)) x ^ 2) ^ 3 := by
    refine integral_mono (integrableOn_periodicBox_of_continuous ((hV_c i).pow 6))
      (integrableOn_periodicBox_of_continuous ((((hV_c 0).pow 2).add ((hV_c 1).pow 2)).pow 3))
      fun x ↦ ?_
    have hsq : fourierEval L₁ L₂ h (modeBaroclinic (a t i)) x ^ 2 ≤
        fourierEval L₁ L₂ h (modeBaroclinic (a t 0)) x ^ 2 +
          fourierEval L₁ L₂ h (modeBaroclinic (a t 1)) x ^ 2 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [sq_nonneg
        (fourierEval L₁ L₂ h (modeBaroclinic (a t 0)) x),
        sq_nonneg (fourierEval L₁ L₂ h (modeBaroclinic (a t 1)) x)]
    calc fourierEval L₁ L₂ h (modeBaroclinic (a t i)) x ^ 6
        = (fourierEval L₁ L₂ h (modeBaroclinic (a t i)) x ^ 2) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hsq 3
  exact hmono.trans hmain

end BaroclinicGlobal

end
end
end TauCeti.PDE
