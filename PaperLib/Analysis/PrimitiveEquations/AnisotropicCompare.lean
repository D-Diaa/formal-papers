module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicContinuity

/-!
# Interior $L^2$ Comparison for Periodic 3D $\varepsilon$-Anisotropic Strong Velocity Solutions

This module establishes the interior $L^2$ comparison lemma (`aniso_strong_vel_l2_diff_eq_zero`):
any spectral strong velocity solution `(a', b')` with strong $\ell^2$ continuity that is locally
$H^2$-bounded on every compact subinterval `[p, q] ⊂ (r, s)` coincides identically on `[r, s]`
with any `IsSpectralAnisoLocalSol` starting from `a' r`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section AnisoUniquenessHelpers

/-- Uniform $L^2$ spectral bound on `anisoModalRHS` from an $H^2$ bound alone (no $H^3$ needed). -/
private lemma anisoModalRHS_l2_bound_of_h2 {ν₁ ν₂ ν₃ γ L₁ L₂ h ε B : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B)
    {a : Fin 3 → Mode3 → ℂ}
    (ha2 : ∀ j : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2)
    (ha2_le : ∀ j : Fin 3, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2) ≤ B)
    (i : Fin 3) :
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    let S : ℝ := sobolevConst L₁ L₂ h
    (Summable fun k : Mode3 ↦ ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖ ^ 2) ∧
    (∑' k : Mode3, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖ ^ 2) ≤
      (ε ^ 2)⁻¹ * (9 * (νmax ^ 2 * B + 2 * γ ^ 2 * B + 9 * S * B ^ 2)) := by
  intro νmax S
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have ha1 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 := fun j ↦ by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)) (fun k ↦ ?_) (ha2 j)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
  have ha1_le : ∀ j : Fin 3, (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤ B := fun j ↦ by
    refine ((ha1 j).tsum_le_tsum (fun k ↦ ?_) (ha2 j)).trans (ha2_le j)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
  have hraw : ∀ j : Fin 3,
      (Summable fun k : Mode3 ↦ ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2) ∧
      (∑' k : Mode3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2) ≤
        3 * (νmax ^ 2 * B + 2 * γ ^ 2 * B + 9 * S * B ^ 2) := fun j ↦ by
    have hvisc_pt : ∀ k : Mode3,
        ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ ^ 2 ≤
          νmax ^ 2 * (modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2) := fun k ↦ by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg
        (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k), mul_pow]
      have hv_le : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeFreqSq L₁ L₂ h k :=
        anisoViscCoeff_le_max_mul_modeFreqSq L₁ L₂ h k
      have hv_sq : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤ νmax ^ 2 * modeWeight L₁ L₂ h 2 k := by
        have h1 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ^ 2 ≤ (νmax * modeFreqSq L₁ L₂ h k) ^ 2 :=
          pow_le_pow_left₀ (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k) hv_le 2
        rw [mul_pow] at h1
        have h2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg νmax))
      have h3 := mul_le_mul_of_nonneg_right hv_sq (sq_nonneg ‖a j k‖)
      linarith only [h3]
    have hvisc_sum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hvisc_pt
      ((ha2 j).mul_left (νmax ^ 2))
    have hvisc_le : (∑' k : Mode3, ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ ^ 2) ≤
        νmax ^ 2 * B := by
      refine (hvisc_sum.tsum_le_tsum hvisc_pt ((ha2 j).mul_left (νmax ^ 2))).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ha2_le j) (sq_nonneg νmax)
    have hcor_pt : ∀ k : Mode3, ‖coriolis3DCoeff γ a j k‖ ^ 2 ≤
        γ ^ 2 * (modeWeight L₁ L₂ h 2 k * ‖a 0 k‖ ^ 2 +
          modeWeight L₁ L₂ h 2 k * ‖a 1 k‖ ^ 2) := fun k ↦ by
      have hw0 : 1 ≤ modeWeight L₁ L₂ h 2 k := by
        rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
      have h0 : ‖a 0 k‖ ^ 2 ≤ modeWeight L₁ L₂ h 2 k * ‖a 0 k‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hw0
      have h1 : ‖a 1 k‖ ^ 2 ≤ modeWeight L₁ L₂ h 2 k * ‖a 1 k‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hw0
      fin_cases j
      · change ‖coriolis3DCoeff γ a 0 k‖ ^ 2 ≤ _
        rw [coriolis3DCoeff_zero]
        simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith only [h0, h1, sq_nonneg γ, sq_nonneg ‖a 0 k‖]
      · change ‖coriolis3DCoeff γ a 1 k‖ ^ 2 ≤ _
        rw [coriolis3DCoeff_one]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith only [h0, h1, sq_nonneg γ, sq_nonneg ‖a 1 k‖]
      · change ‖coriolis3DCoeff γ a 2 k‖ ^ 2 ≤ _
        rw [coriolis3DCoeff_two]
        simp only [norm_zero, zero_pow two_ne_zero]
        nlinarith only [h0, h1, sq_nonneg γ, sq_nonneg ‖a 0 k‖, sq_nonneg ‖a 1 k‖]
    have hcor_dom := ((ha2 0).add (ha2 1)).mul_left (γ ^ 2)
    have hcor_sum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcor_pt hcor_dom
    have hcor_le : (∑' k : Mode3, ‖coriolis3DCoeff γ a j k‖ ^ 2) ≤ 2 * γ ^ 2 * B := by
      refine (hcor_sum.tsum_le_tsum hcor_pt hcor_dom).trans ?_
      rw [tsum_mul_left, (ha2 0).tsum_add (ha2 1)]
      nlinarith only [ha2_le 0, ha2_le 1, sq_nonneg γ]
    have ha2_horiz : ∀ m : Fin 2,
        Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖anisoHoriz a m k‖ ^ 2 := fun m ↦ by
        fin_cases m
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha2 0
        · simpa only [Fin.mk_one, anisoHoriz_one] using ha2 1
    obtain ⟨hconv_sum, hconv_le0⟩ := convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
      ha2_horiz (ha2 2) (ha1 j)
    have hconv_le : (∑' k : Mode3,
        ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k‖ ^ 2) ≤ 9 * S * B ^ 2 := by
      have hsum3 : (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz a 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz a 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 2 k‖ ^ 2) ≤ 3 * B := by
        simp only [anisoHoriz_zero, anisoHoriz_one]
        linarith only [ha2_le 0, ha2_le 1, ha2_le 2]
      have h1 : 3 * S * ((∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz a 0 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz a 1 k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖a 2 k‖ ^ 2)) *
          (∑' k, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2) ≤ 3 * S * (3 * B) * B := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsum3 (by positivity)) (ha1_le j)
          (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)) (by positivity)
      have h2 : 3 * S * (3 * B) * B = 9 * S * B ^ 2 := by ring
      exact hconv_le0.trans (h1.trans_eq h2)
    have hpt : ∀ k : Mode3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2 ≤
        3 * (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ ^ 2 +
          ‖coriolis3DCoeff γ a j k‖ ^ 2 +
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k‖ ^ 2) := fun k ↦ by
      rw [anisoRawTerm_apply, sub_eq_add_neg, sub_eq_add_neg]
      have htri : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k +
            (-coriolis3DCoeff γ a j k) +
            (-convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k)‖ ≤
          ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ +
            ‖coriolis3DCoeff γ a j k‖ +
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k‖ := by
        have h1 := norm_add_le
          (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k + -coriolis3DCoeff γ a j k)
          (-convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k)
        have h2 := norm_add_le (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k)
          (-coriolis3DCoeff γ a j k)
        simp only [norm_neg] at h1 h2
        linarith only [h1, h2]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq,
        sq_nonneg (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ - ‖coriolis3DCoeff γ a j k‖),
        sq_nonneg (‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k‖ -
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k‖),
        sq_nonneg (‖coriolis3DCoeff γ a j k‖ -
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a j) k‖)]
    have hdom := ((hvisc_sum.add hcor_sum).add hconv_sum).mul_left 3
    have hss := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
    refine ⟨hss, ?_⟩
    refine (hss.tsum_le_tsum hpt hdom).trans ?_
    rw [tsum_mul_left, (hvisc_sum.add hcor_sum).tsum_add hconv_sum, hvisc_sum.tsum_add hcor_sum]
    linarith only [hvisc_le, hcor_le, hconv_le]
  have heps_lb : ε ^ 2 ≤ epsCompWeight ε i := by
    fin_cases i
    · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
  have heps_ub : ∀ j : Fin 3, epsCompWeight ε j ≤ 1 := fun j ↦ by
    fin_cases j
    · change epsCompWeight ε 0 ≤ 1; rw [epsCompWeight_zero]
    · change epsCompWeight ε 1 ≤ 1; rw [epsCompWeight_one]
    · change epsCompWeight ε 2 ≤ 1; rw [epsCompWeight_two]; nlinarith only [hε0, hε1]
  have hpt : ∀ k : Mode3, ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖ ^ 2 ≤
      (ε ^ 2)⁻¹ * ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2 := fun k ↦ by
    have hler := leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k
      (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k)
    have hl1 := mul_le_mul_of_nonneg_right heps_lb
      (sq_nonneg ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k‖)
    have hl2 := Finset.single_le_sum
      (f := fun j ↦ epsCompWeight ε j * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a j k‖ ^ 2)
      (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i)
    have hr2 : (∑ j : Fin 3, epsCompWeight ε j * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2) ≤
        ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        have hm := mul_le_mul_of_nonneg_right (heps_ub j)
          (sq_nonneg ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖)
        linarith only [hm]
    have h1 := hl1.trans (hl2.trans (hler.trans hr2))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h2
  have hsum_raw : Summable fun k : Mode3 ↦
      ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k‖ ^ 2 :=
    summable_sum fun j _ ↦ (hraw j).1
  have hdom := hsum_raw.mul_left ((ε ^ 2)⁻¹)
  have hss := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
  refine ⟨hss, ?_⟩
  refine (hss.tsum_le_tsum hpt hdom).trans ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ (hraw j).1, Fin.sum_univ_three]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg ε))
  linarith only [(hraw 0).2, (hraw 1).2, (hraw 2).2]

/-- Strong $\ell^2(\mathrm{Mode3})$ continuity of any `IsSpectralAnisoLocalSol` on `[0, T]`. -/
private lemma anisoLocalSol_l2_tendsto_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {w : ℝ → Fin 3 → Mode3 → ℂ}
    (hw : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ w)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (i : Fin 3) :
    Tendsto (fun t ↦ ∑' k : Mode3, ‖w t i k - w t₀ i k‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  let v : ℝ → Mode3 → ℂ := fun t k ↦ w t i k - w t₀ i k
  let b : ℝ → Mode3 → ℂ := fun s k ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w s) i k
  obtain ⟨B_raw, hB_raw⟩ := hw.h2_bdd
  let B : ℝ := max B_raw 0
  let Ba : ℝ := (ε ^ 2)⁻¹ * B
  have hBa_nn : 0 ≤ Ba := by positivity
  have heps_lb : ε ^ 2 ≤ epsCompWeight ε i := by
    fin_cases i
    · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
  have hw_l2 : ∀ t ∈ Icc 0 T, (Summable fun k : Mode3 ↦ ‖w t i k‖ ^ 2) ∧
      (∑' k : Mode3, ‖w t i k‖ ^ 2) ≤ Ba := fun t ht ↦ by
    have hpt : ∀ k : Mode3, ‖w t i k‖ ^ 2 ≤ modeWeight L₁ L₂ h 2 k * ‖w t i k‖ ^ 2 := fun k ↦
      le_mul_of_one_le_left (sq_nonneg _) (by
        rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
    have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hw.h2 t ht i)
    refine ⟨hs, (hs.tsum_le_tsum hpt (hw.h2 t ht i)).trans ?_⟩
    have h1 := Finset.single_le_sum
      (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖w t m k‖ ^ 2)
      (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      (Finset.mem_univ i)
    have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖w t i k‖ ^ 2 ≤ B :=
      (mul_le_mul_of_nonneg_right heps_lb
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
        (h1.trans ((hB_raw t ht).trans (le_max_left _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
  have hv_l2 : ∀ t ∈ Icc 0 T, (Summable fun k : Mode3 ↦ ‖v t k‖ ^ 2) ∧
      (∑' k : Mode3, ‖v t k‖ ^ 2) ≤ 4 * Ba := fun t ht ↦ by
    have hpt : ∀ k : Mode3, ‖v t k‖ ^ 2 ≤ 2 * (‖w t i k‖ ^ 2 + ‖w t₀ i k‖ ^ 2) := fun k ↦ by
      have h1 : ‖w t i k - w t₀ i k‖ ≤ ‖w t i k‖ + ‖w t₀ i k‖ := norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith only [h2, sq_nonneg (‖w t i k‖ - ‖w t₀ i k‖)]
    have hdom := ((hw_l2 t ht).1.add (hw_l2 t₀ ht₀).1).mul_left 2
    have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
    refine ⟨hs, (hs.tsum_le_tsum hpt hdom).trans ?_⟩
    rw [tsum_mul_left, (hw_l2 t ht).1.tsum_add (hw_l2 t₀ ht₀).1]
    linarith only [(hw_l2 t ht).2, (hw_l2 t₀ ht₀).2]
  have hb_l2_int : IntegrableOn (fun s ↦ ∑' k : Mode3, ‖b s k‖ ^ 2) (Icc 0 T) volume :=
    anisoLocalSol_rhs_l2_int hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hw i
  have hw2_all : ∀ t ∈ Icc 0 T, ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖w t j k‖ ^ 2) ≤ Ba := fun t ht j ↦ by
    have heps_j : ε ^ 2 ≤ epsCompWeight ε j := by
      fin_cases j
      · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
      · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
      · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
    have h1 := Finset.single_le_sum
      (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖w t m k‖ ^ 2)
      (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      (Finset.mem_univ j)
    have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖w t j k‖ ^ 2 ≤ B :=
      (mul_le_mul_of_nonneg_right heps_j
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
        (h1.trans ((hB_raw t ht).trans (le_max_left _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
  have hb_sum : ∀ s ∈ Icc 0 T, Summable fun k : Mode3 ↦ ‖b s k‖ ^ 2 := fun s hs ↦
    (anisoModalRHS_l2_bound_of_h2 (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hBa_nn
      (hw.h2 s hs) (hw2_all s hs) i).1
  have hprod_sum : ∀ s ∈ Icc 0 T, Summable fun k : Mode3 ↦ (1 : ℝ) * ‖b s k‖ * ‖v s k‖ :=
    fun s hs ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((hb_sum s hs).add (hv_l2 s hs).1)
      rw [one_mul]; nlinarith only [sq_nonneg (‖b s k‖ - ‖v s k‖)]
  have hprod_meas : AEStronglyMeasurable (fun s ↦ ∑' k : Mode3, (1 : ℝ) * ‖b s k‖ * ‖v s k‖)
      (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_tsum_of_modeBox (fun k ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Icc hprod_sum)
    have hv_cont : ContinuousOn (fun s ↦ v s k) (Icc 0 T) := (hw.cont i k).sub continuousOn_const
    exact (((hw.rhs_int i k).aestronglyMeasurable.norm.const_mul 1).mul
      (hv_cont.norm.aestronglyMeasurable measurableSet_Icc))
  have hprod_int : IntegrableOn (fun s ↦ ∑' k : Mode3, (1 : ℝ) * ‖b s k‖ * ‖v s k‖)
      (Icc 0 T) volume := by
    refine Integrable.mono'
      (hb_l2_int.add (integrableOn_const (C := 4 * Ba) (hs := measure_Icc_lt_top.ne)))
      hprod_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    have hle := (hprod_sum s hs).tsum_le_tsum (fun k ↦ by
        rw [one_mul]; nlinarith only [sq_nonneg (‖b s k‖ - ‖v s k‖)])
      ((hb_sum s hs).add (hv_l2 s hs).1)
    rw [(hb_sum s hs).tsum_add (hv_l2 s hs).1] at hle
    dsimp only [Pi.add_apply]
    linarith only [hle, (hv_l2 s hs).2]
  have hcont := (weighted_tsum_norm_sq_sub_eq (W := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (fun t ht ↦ by simpa only [one_mul] using (hv_l2 t ht).1)
    (fun k ↦ hw.rhs_int i k)
    (fun k t ht ↦ by
      dsimp only [v, b]
      rw [hw.eq_int t ht i k, hw.init]
      ring)
    (ae_restrict_of_forall_mem measurableSet_Icc hprod_sum) hprod_int).1
  have h0 : (∑' k : Mode3, (1 : ℝ) * ‖v t₀ k‖ ^ 2) = 0 := by simp [v]
  have htend : Tendsto (fun t ↦ ∑' k : Mode3, (1 : ℝ) * ‖v t k‖ ^ 2)
      (𝓝[Icc 0 T] t₀) (𝓝 (∑' k : Mode3, (1 : ℝ) * ‖v t₀ k‖ ^ 2)) := hcont t₀ ht₀
  rw [h0] at htend
  simpa only [one_mul] using htend

/-- Square-root-free AM–GM bound `2 x y ≤ (1 + H)⁻¹ x² + (1 + H) y²` for `H ≥ 0`. -/
private lemma aniso_am_gm_inv_one_add {H x y : ℝ} (hH : 0 ≤ H) :
    2 * x * y ≤ (1 + H)⁻¹ * x ^ 2 + (1 + H) * y ^ 2 := by
  have hpos : 0 < 1 + H := by linarith only [hH]
  have hsq : 0 ≤ (1 + H)⁻¹ * (x - (1 + H) * y) ^ 2 := by positivity
  have hid : (1 + H)⁻¹ * (x - (1 + H) * y) ^ 2 =
      (1 + H)⁻¹ * x ^ 2 + (1 + H) * y ^ 2 - 2 * x * y := by
    field_simp [hpos.ne']
    ring
  linarith only [hsq, hid]

/-- Shifted integrability on `[0, L]` from integrability on `[c, c + L]`. -/
private lemma aniso_integrableOn_add_left {E : Type*} [NormedAddCommGroup E]
    {c L : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Icc c (c + L)) volume) :
    IntegrableOn (fun τ ↦ f (c + τ)) (Icc 0 L) volume := by
  have hcomp := (measurePreserving_add_left volume c).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft c).measurableEmbedding |>.mpr hf
  have hpre : (fun x : ℝ ↦ c + x) ⁻¹' Icc c (c + L) = Icc 0 L := by
    ext x; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [hpre] at hcomp

/-- Shifted integral increment on `Ioo`: `(∫_0^{c+τ} f) - (∫_0^c f) = ∫_0^τ f(c + u)`. -/
private lemma aniso_integral_Ioo_sub_eq_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) {f : ℝ → E}
    (hf : IntegrableOn f (Icc 0 (c + τ)) volume) :
    (∫ u in Ioo 0 (c + τ), f u) - (∫ u in Ioo 0 c, f u) = ∫ u in Ioo 0 τ, f (c + u) := by
  have h1 : (∫ u in Ioo 0 (c + τ), f u) = ∫ u in (0 : ℝ)..(c + τ), f u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have h2 : (∫ u in Ioo 0 c, f u) = ∫ u in (0 : ℝ)..c, f u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc]
  have h3 : (∫ u in Ioo 0 τ, f (c + u)) = ∫ u in c..(c + τ), f u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_comp_add_left f c, add_zero]
  have hint1 : IntervalIntegrable f volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc).mpr
      (hf.mono_set (Icc_subset_Icc_right (by linarith)))
  have hint2 : IntervalIntegrable f volume c (c + τ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hf.mono_set (Icc_subset_Icc_left hc))
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [h1, h2, h3, ← hadj]
  abel

end AnisoUniquenessHelpers

section AnisoComparison

/-- **Comparison Lemma A**: if a spectral strong solution `(a', b')` on `[0, T]` with strong
$\ell^2$ continuity is locally $H^2$-bounded on every compact subinterval `[p, q] ⊂ (r, s)` and
`w` is an `IsSpectralAnisoLocalSol` on `[0, s - r]` starting from `a' r`, then `a' t = w (t - r)`
for all `t ∈ [r, s]`. -/
theorem aniso_strong_vel_l2_diff_eq_zero {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T r s : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr0 : 0 ≤ r) (hrs : r < s) (hsT : s ≤ T)
    {a' b' : ℝ → Fin 3 → Mode3 → ℂ} {w : ℝ → Fin 3 → Mode3 → ℂ}
    (ha'_herm : ∀ t ∈ Icc 0 T, ∀ i k, a' t i (-k) = starRingEnd ℂ (a' t i k))
    (ha'_div : ∀ t ∈ Icc 0 T, ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a' t 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a' t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a' t 2 k = 0)
    (ha'_h2 : ∀ t ∈ Icc 0 T, ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2)
    (ha'_l2_cont : ∀ t₀ ∈ Icc 0 T, ∀ i,
      Tendsto (fun t ↦ ∑' k : Mode3, ‖a' t i k - a' t₀ i k‖ ^ 2) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hb'_int : ∀ i k, IntegrableOn (fun τ ↦ b' τ i k) (Icc 0 T) volume)
    (ha'_eq : ∀ t ∈ Icc 0 T, ∀ i k, a' t i k = a' 0 i k + ∫ τ in Ioo 0 t, b' τ i k)
    (hb'_eq : ∀ᵐ τ ∂volume.restrict (Icc 0 T), ∀ i k,
      b' τ i k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' τ) i k)
    (hw : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε (s - r) (a' r) w)
    (hU : ∀ p q : ℝ, r < p → p ≤ q → q < s → ∃ M : ℝ, ∀ t ∈ Icc p q,
      (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a' t i k‖ ^ 2) ≤ M) :
    ∀ t ∈ Icc r s, a' t = w (t - r) := by
  let S : ℝ := sobolevConst L₁ L₂ h
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  let h3w : ℝ → ℝ := fun u ↦
    9 * S * (ε ^ 2)⁻¹ + 3 +
      ∑ i : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖w u i k‖ ^ 2
  have hh3w_nn : ∀ u, 0 ≤ h3w u := fun u ↦ by
    have hsum : 0 ≤ ∑ i : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖w u i k‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
    have h1 : 0 ≤ 9 * S * (ε ^ 2)⁻¹ := by positivity
    linarith only [h1, hsum]
  have hh3w_int : IntegrableOn h3w (Icc 0 (s - r)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (integrable_finsetSum _ fun i _ ↦ hw.h3_int i)
  let C_exp : ℝ := Real.exp (∫ u in Icc 0 (s - r), h3w u)
  have hC_exp_pos : 0 < C_exp := Real.exp_pos _
  let Ediff : ℝ → ℝ := fun t ↦
    ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖a' t i k - w (t - r) i k‖ ^ 2
  have heps_lb : ∀ j : Fin 3, ε ^ 2 ≤ epsCompWeight ε j := fun j ↦ by
    fin_cases j
    · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
  have heps_ub : ∀ j : Fin 3, epsCompWeight ε j ≤ 1 := fun j ↦ by
    fin_cases j
    · change epsCompWeight ε 0 ≤ 1; rw [epsCompWeight_zero]
    · change epsCompWeight ε 1 ≤ 1; rw [epsCompWeight_one]
    · change epsCompWeight ε 2 ≤ 1; rw [epsCompWeight_two]; nlinarith only [hε0, hε1]
  have hstep : ∀ {p q : ℝ}, r < p → p ≤ q → q < s → Ediff q ≤ Ediff p * C_exp := by
    intro p q hrp hpq hqs
    let L : ℝ := q - p
    have hL_nn : 0 ≤ L := by linarith
    obtain ⟨M_raw, hM_raw⟩ := hU p q hrp hpq hqs
    obtain ⟨Bw_raw, hBw_raw⟩ := hw.h2_bdd
    let Ba : ℝ := (ε ^ 2)⁻¹ * max M_raw 0
    let Bw : ℝ := (ε ^ 2)⁻¹ * max Bw_raw 0
    have hBa_nn : 0 ≤ Ba := by positivity
    have hBw_nn : 0 ≤ Bw := by positivity
    let d : ℝ → Fin 3 → Mode3 → ℂ := fun τ i k ↦ a' (p + τ) i k - w (p - r + τ) i k
    let bd : ℝ → Fin 3 → Mode3 → ℂ := fun τ i k ↦
      b' (p + τ) i k - anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + τ)) i k
    have hpτ_mem : ∀ {τ : ℝ}, τ ∈ Icc 0 L → p + τ ∈ Icc 0 T := fun {τ} hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hpτ_pq : ∀ {τ : ℝ}, τ ∈ Icc 0 L → p + τ ∈ Icc p q := fun {τ} hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hwτ_mem : ∀ {τ : ℝ}, τ ∈ Icc 0 L → p - r + τ ∈ Icc 0 (s - r) := fun {τ} hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hwτ_oc : ∀ {τ : ℝ}, τ ∈ Icc 0 L → p - r + τ ∈ Ioc 0 (s - r) := fun {τ} hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have ha_h2_le : ∀ τ ∈ Icc 0 L, ∀ j : Fin 3,
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a' (p + τ) j k‖ ^ 2) ≤ Ba := fun τ hτ j ↦ by
      have h1 := Finset.single_le_sum
        (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a' (p + τ) m k‖ ^ 2)
        (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
        (Finset.mem_univ j)
      have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a' (p + τ) j k‖ ^ 2 ≤ max M_raw 0 :=
        (mul_le_mul_of_nonneg_right (heps_lb j)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
          (h1.trans ((hM_raw (p + τ) (hpτ_pq hτ)).trans (le_max_left _ _)))
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
    have hw_h2_le : ∀ τ ∈ Icc 0 L, ∀ j : Fin 3,
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖w (p - r + τ) j k‖ ^ 2) ≤ Bw := fun τ hτ j ↦ by
      have h1 := Finset.single_le_sum
        (f := fun m ↦ epsCompWeight ε m *
          ∑' k, modeWeight L₁ L₂ h 2 k * ‖w (p - r + τ) m k‖ ^ 2)
        (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
        (Finset.mem_univ j)
      have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖w (p - r + τ) j k‖ ^ 2 ≤ max Bw_raw 0 :=
        (mul_le_mul_of_nonneg_right (heps_lb j)
          (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
          (h1.trans ((hBw_raw (p - r + τ) (hwτ_mem hτ)).trans (le_max_left _ _)))
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
    have hd_l2 : ∀ τ ∈ Icc 0 L, ∀ j : Fin 3,
        (Summable fun k : Mode3 ↦ ‖d τ j k‖ ^ 2) ∧
        (∑' k : Mode3, ‖d τ j k‖ ^ 2) ≤ 2 * (Ba + Bw) := fun τ hτ j ↦ by
      have h1 : ∀ k : Mode3, ‖d τ j k‖ ^ 2 ≤
          2 * (modeWeight L₁ L₂ h 2 k * ‖a' (p + τ) j k‖ ^ 2 +
            modeWeight L₁ L₂ h 2 k * ‖w (p - r + τ) j k‖ ^ 2) := fun k ↦ by
        have hw1 : 1 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
        have ha_le : ‖a' (p + τ) j k‖ ^ 2 ≤ modeWeight L₁ L₂ h 2 k * ‖a' (p + τ) j k‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) hw1
        have hw_le : ‖w (p - r + τ) j k‖ ^ 2 ≤ modeWeight L₁ L₂ h 2 k * ‖w (p - r + τ) j k‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) hw1
        have htri : ‖d τ j k‖ ≤ ‖a' (p + τ) j k‖ + ‖w (p - r + τ) j k‖ := norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hsq, ha_le, hw_le, sq_nonneg (‖a' (p + τ) j k‖ - ‖w (p - r + τ) j k‖)]
      have hdom :=
        ((ha'_h2 (p + τ) (hpτ_mem hτ) j).add (hw.h2 (p - r + τ) (hwτ_mem hτ) j)).mul_left 2
      have hss := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h1 hdom
      refine ⟨hss, (hss.tsum_le_tsum h1 hdom).trans ?_⟩
      rw [tsum_mul_left,
        (ha'_h2 (p + τ) (hpτ_mem hτ) j).tsum_add (hw.h2 (p - r + τ) (hwτ_mem hτ) j)]
      linarith only [ha_h2_le τ hτ j, hw_h2_le τ hτ j]
    have hbd_int : ∀ i k, IntegrableOn (fun τ ↦ bd τ i k) (Icc 0 L) volume := fun i k ↦ by
      have h1 : IntegrableOn (fun τ ↦ b' (p + τ) i k) (Icc 0 L) volume :=
        aniso_integrableOn_add_left
          ((hb'_int i k).mono_set (Icc_subset_Icc (by linarith) (by linarith)))
      have h2 : IntegrableOn (fun τ ↦
          anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + τ)) i k) (Icc 0 L) volume :=
        aniso_integrableOn_add_left
          ((hw.rhs_int i k).mono_set (Icc_subset_Icc (by linarith) (by linarith)))
      exact h1.sub h2
    have hd_eq : ∀ i k, ∀ τ ∈ Icc 0 L, d τ i k = d 0 i k + ∫ u in Ioo 0 τ, bd u i k := by
      intro i k τ hτ
      have ha1 := ha'_eq (p + τ) (hpτ_mem hτ) i k
      have ha0 := ha'_eq p ⟨by linarith, by linarith⟩ i k
      have hda : a' (p + τ) i k - a' p i k = ∫ u in Ioo 0 τ, b' (p + u) i k := by
        have hsub : a' (p + τ) i k - a' p i k =
            (∫ u in Ioo 0 (p + τ), b' u i k) - ∫ u in Ioo 0 p, b' u i k := by
          rw [ha1, ha0]; ring
        rw [hsub]
        exact aniso_integral_Ioo_sub_eq_shift (by linarith) hτ.1
          ((hb'_int i k).mono_set (Icc_subset_Icc_right (by linarith [hτ.2])))
      have hw1 := hw.eq_int (p - r + τ) (hwτ_mem hτ) i k
      have hw0 := hw.eq_int (p - r) ⟨by linarith, by linarith⟩ i k
      have hdw : w (p - r + τ) i k - w (p - r) i k =
          ∫ u in Ioo 0 τ, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + u)) i k := by
        have hsub : w (p - r + τ) i k - w (p - r) i k =
            (∫ u in Ioo 0 (p - r + τ), anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w u) i k) -
              ∫ u in Ioo 0 (p - r), anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w u) i k := by
          rw [hw1, hw0]; ring
        rw [hsub]
        exact aniso_integral_Ioo_sub_eq_shift (by linarith) hτ.1
          ((hw.rhs_int i k).mono_set (Icc_subset_Icc_right (by linarith [hτ.2])))
      have h1i : IntegrableOn (fun u ↦ b' (p + u) i k) (Ioo 0 τ) volume :=
        (aniso_integrableOn_add_left
          ((hb'_int i k).mono_set (Icc_subset_Icc (by linarith) (by linarith)))).mono_set
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2))
      have h2i : IntegrableOn
          (fun u ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + u)) i k) (Ioo 0 τ) volume :=
        (aniso_integrableOn_add_left
          ((hw.rhs_int i k).mono_set (Icc_subset_Icc (by linarith) (by linarith)))).mono_set
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2))
      have hint_sub : (∫ u in Ioo 0 τ, bd u i k) =
          (∫ u in Ioo 0 τ, b' (p + u) i k) -
            ∫ u in Ioo 0 τ, anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + u)) i k :=
        integral_sub h1i h2i
      dsimp only [d]
      rw [add_zero, add_zero, hint_sub, ← hda, ← hdw]
      ring
    have hb'_ae_shift : ∀ᵐ τ ∂volume.restrict (Icc 0 L), ∀ i k,
        b' (p + τ) i k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' (p + τ)) i k := by
      have hae_pq : ∀ᵐ τ ∂volume.restrict (Icc p q), ∀ i k,
          b' τ i k = anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' τ) i k :=
        ae_mono (Measure.restrict_mono
          (Icc_subset_Icc (a₁ := p) (b₁ := q) (by linarith) (by linarith)) le_rfl) hb'_eq
      rw [ae_restrict_iff' measurableSet_Icc] at hae_pq ⊢
      filter_upwards [(measurePreserving_add_left volume p).quasiMeasurePreserving.ae hae_pq]
        with τ hτ hτ_mem
      exact hτ ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    let C_a : ℝ := (ε ^ 2)⁻¹ * (9 * (νmax ^ 2 * Ba + 2 * γ ^ 2 * Ba + 9 * S * Ba ^ 2))
    let C_w : ℝ := (ε ^ 2)⁻¹ * (9 * (νmax ^ 2 * Bw + 2 * γ ^ 2 * Bw + 9 * S * Bw ^ 2))
    have hbd_l2_ae : ∀ i : Fin 3, ∀ᵐ τ ∂volume.restrict (Icc 0 L),
        (Summable fun k : Mode3 ↦ ‖bd τ i k‖ ^ 2) ∧
        (∑' k : Mode3, ‖bd τ i k‖ ^ 2) ≤ 2 * (C_a + C_w) := fun i ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hb'_ae_shift] with τ hτ hbeq
      obtain ⟨hsa, hba⟩ := anisoModalRHS_l2_bound_of_h2 (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
        hBa_nn (ha'_h2 (p + τ) (hpτ_mem hτ)) (ha_h2_le τ hτ) i
      obtain ⟨hsw, hbw⟩ := anisoModalRHS_l2_bound_of_h2 (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
        hBw_nn (hw.h2 (p - r + τ) (hwτ_mem hτ)) (hw_h2_le τ hτ) i
      have hpt : ∀ k : Mode3, ‖bd τ i k‖ ^ 2 ≤
          2 * (‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' (p + τ)) i k‖ ^ 2 +
            ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + τ)) i k‖ ^ 2) := fun k ↦ by
        dsimp only [bd]
        rw [hbeq i k]
        have htri := norm_sub_le (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' (p + τ)) i k)
          (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + τ)) i k)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hsq, sq_nonneg
          (‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' (p + τ)) i k‖ -
            ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + τ)) i k‖)]
      have hdom := (hsa.add hsw).mul_left 2
      have hss := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
      refine ⟨hss, (hss.tsum_le_tsum hpt hdom).trans ?_⟩
      rw [tsum_mul_left, hsa.tsum_add hsw]
      dsimp only [C_a, C_w, νmax, S]
      linarith only [hba, hbw]
    have hcomp_id : ∀ i : Fin 3,
        ContinuousOn (fun τ ↦ ∑' k : Mode3, ‖d τ i k‖ ^ 2) (Icc 0 L) ∧
        ∀ τ ∈ Icc 0 L,
          (∑' k : Mode3, ‖d τ i k‖ ^ 2) - (∑' k : Mode3, ‖d 0 i k‖ ^ 2) =
            2 * ∫ u in Ioo 0 τ, ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re := fun i ↦ by
      have hprod_ae : ∀ᵐ u ∂volume.restrict (Icc 0 L),
          (Summable fun k : Mode3 ↦ (1 : ℝ) * ‖bd u i k‖ * ‖d u i k‖) ∧
          (∑' k : Mode3, (1 : ℝ) * ‖bd u i k‖ * ‖d u i k‖) ≤
            2 * (C_a + C_w) + 2 * (Ba + Bw) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hbd_l2_ae i] with u hu hbd
        have hpt : ∀ k : Mode3, (1 : ℝ) * ‖bd u i k‖ * ‖d u i k‖ ≤
            ‖bd u i k‖ ^ 2 + ‖d u i k‖ ^ 2 := fun k ↦ by
          rw [one_mul]; nlinarith only [sq_nonneg (‖bd u i k‖ - ‖d u i k‖)]
        have hdom := hbd.1.add (hd_l2 u hu i).1
        have hss := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hdom
        refine ⟨hss, (hss.tsum_le_tsum hpt hdom).trans ?_⟩
        rw [hbd.1.tsum_add (hd_l2 u hu i).1]
        linarith only [hbd.2, (hd_l2 u hu i).2]
      have hprod_meas : AEStronglyMeasurable
          (fun u ↦ ∑' k : Mode3, (1 : ℝ) * ‖bd u i k‖ * ‖d u i k‖)
          (volume.restrict (Icc 0 L)) := by
        refine aestronglyMeasurable_tsum_of_modeBox (fun k ↦ ?_) (hprod_ae.mono fun _ h ↦ h.1)
        have hd_cont : ContinuousOn (fun u ↦ d u i k) (Icc 0 L) :=
          continuousOn_of_eq_add_integral (hbd_int i k) (hd_eq i k)
        exact ((hbd_int i k).aestronglyMeasurable.norm.const_mul 1).mul
          (hd_cont.norm.aestronglyMeasurable measurableSet_Icc)
      have hprod_int : IntegrableOn (fun u ↦ ∑' k : Mode3, (1 : ℝ) * ‖bd u i k‖ * ‖d u i k‖)
          (Icc 0 L) volume := by
        refine Integrable.mono'
          (integrableOn_const (C := 2 * (C_a + C_w) + 2 * (Ba + Bw))
            (hs := measure_Icc_lt_top.ne)) hprod_meas ?_
        filter_upwards [hprod_ae] with u hu
        rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
        exact hu.2
      simpa only [one_mul] using weighted_tsum_norm_sq_sub_eq (W := fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_le_one)
        (fun τ hτ ↦ by simpa only [one_mul] using (hd_l2 τ hτ i).1)
        (fun k ↦ hbd_int i k) (fun k τ hτ ↦ hd_eq i k τ hτ)
        (hprod_ae.mono fun _ h ↦ h.1) hprod_int
    let y : ℝ → ℝ := fun τ ↦ ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖d τ i k‖ ^ 2
    have hy_cont : ContinuousOn y (Icc 0 L) :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hcomp_id i).1
    have hy_bdd : ∀ τ ∈ Icc 0 L, y τ ≤ 6 * (Ba + Bw) := fun τ hτ ↦ by
      have h1 : y τ ≤ ∑ i : Fin 3, 2 * (Ba + Bw) :=
        Finset.sum_le_sum fun i _ ↦
          (mul_le_mul_of_nonneg_right (heps_ub i)
            (tsum_nonneg fun _ ↦ sq_nonneg _)).trans
            (by simpa only [one_mul] using (hd_l2 τ hτ i).2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at h1
      linarith only [h1]
    let aG : ℝ → ℝ := fun τ ↦ h3w (p - r + τ)
    have haG_nn : ∀ τ ∈ Icc 0 L, 0 ≤ aG τ := fun τ _ ↦ hh3w_nn _
    have haG_int : IntegrableOn aG (Icc 0 L) volume :=
      aniso_integrableOn_add_left
        (hh3w_int.mono_set (Icc_subset_Icc (by linarith) (by linarith)))
    have hay_int : IntegrableOn (fun τ ↦ aG τ * y τ) (Icc 0 L) volume := by
      refine Integrable.mono' (haG_int.const_mul (6 * (Ba + Bw)))
        (haG_int.aestronglyMeasurable.mul (hy_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hy_nn : 0 ≤ y τ := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (epsCompWeight_nonneg ε i) (tsum_nonneg fun _ ↦ sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (haG_nn τ hτ) hy_nn)]
      have hle := mul_le_mul_of_nonneg_left (hy_bdd τ hτ) (haG_nn τ hτ)
      linarith only [hle]
    have hpt_ae : ∀ᵐ u ∂volume.restrict (Icc 0 L),
        2 * (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re) ≤ aG u * y u := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hb'_ae_shift] with u hu hbeq
      let ua := a' (p + u)
      let uw := w (p - r + u)
      let ud := d u
      have hua2 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖ua j k‖ ^ 2 :=
        ha'_h2 (p + u) (hpτ_mem hu)
      have huw3 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖uw j k‖ ^ 2 :=
        hw.h3_pos (p - r + u) (hwτ_oc hu)
      have huw2 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖uw j k‖ ^ 2 :=
        hw.h2 (p - r + u) (hwτ_mem hu)
      have hud_l2 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ ‖ud j k‖ ^ 2 := fun j ↦ (hd_l2 u hu j).1
      have hua_l2 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ ‖ua j k‖ ^ 2 := fun j ↦
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (by
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]))
          (hua2 j)
      have huw_l2 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ ‖uw j k‖ ^ 2 := fun j ↦
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (by
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]))
          (huw2 j)
      have hua_h1 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖ua j k‖ ^ 2 :=
        fun j ↦ Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (by
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
            (sq_nonneg _)) (hua2 j)
      have huw_h1 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖uw j k‖ ^ 2 :=
        fun j ↦ Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (by
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
            (sq_nonneg _)) (huw2 j)
      have hud_h1 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖ud j k‖ ^ 2 :=
        fun j ↦ Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ by
            have htri : ‖ud j k‖ ≤ ‖ua j k‖ + ‖uw j k‖ := norm_sub_le _ _
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            have h2 : ‖ud j k‖ ^ 2 ≤ 2 * (‖ua j k‖ ^ 2 + ‖uw j k‖ ^ 2) := by
              nlinarith only [hsq, sq_nonneg (‖ua j k‖ - ‖uw j k‖)]
            have hm := mul_le_mul_of_nonneg_left h2
              (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
            linarith only [hm])
          (((hua_h1 j).add (huw_h1 j)).mul_left 2)
      have hud_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * ud 0 k +
          (modeFreq L₁ L₂ h k 1 : ℂ) * ud 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * ud 2 k = 0 := by
        intro k
        have h1 := ha'_div (p + u) (hpτ_mem hu) k
        have h2 := hw.div (p - r + u) (hwτ_mem hu) k
        dsimp only [ud, d]
        linear_combination h1 - h2
      have hbd_sum_l2 : ∀ i : Fin 3, Summable fun k : Mode3 ↦ ‖bd u i k‖ ^ 2 := fun i ↦ by
        obtain ⟨hsa, _⟩ := anisoModalRHS_l2_bound_of_h2 (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
          hBa_nn hua2 (ha_h2_le u hu) i
        obtain ⟨hsw, _⟩ := anisoModalRHS_l2_bound_of_h2 (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
          hBw_nn huw2 (hw_h2_le u hu) i
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          ((hsa.add hsw).mul_left 2)
        dsimp only [bd, ua, uw]; rw [hbeq i k]
        have htri := norm_sub_le (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a' (p + u)) i k)
          (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (w (p - r + u)) i k)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hd_sq := sq_nonneg (‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε ua i k‖ -
          ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε uw i k‖)
        dsimp only [ua, uw] at hd_sq
        nlinarith only [hsq, hd_sq]
      have hre_sum : ∀ i : Fin 3,
          Summable fun k : Mode3 ↦ (bd u i k * starRingEnd ℂ (ud i k)).re := fun i ↦ by
        refine Summable.of_norm_bounded ((hbd_sum_l2 i).add (hud_l2 i)) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        calc |(bd u i k * starRingEnd ℂ (ud i k)).re|
            ≤ ‖bd u i k * starRingEnd ℂ (ud i k)‖ := Complex.abs_re_le_norm _
          _ = ‖bd u i k‖ * ‖ud i k‖ := by rw [norm_mul, RCLike.norm_conj]
          _ ≤ ‖bd u i k‖ ^ 2 + ‖ud i k‖ ^ 2 := by nlinarith only [sq_nonneg (‖bd u i k‖ - ‖ud i k‖)]
      -- Pull finite sum over `i` inside `tsum` and strip `leray3DEps` using `hud_div`
      have hstrip_k : ∀ k : Mode3,
          (∑ i : Fin 3, epsCompWeight ε i * (bd u i k * starRingEnd ℂ (ud i k)).re) =
          ∑ i : Fin 3, epsCompWeight ε i *
            ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
              anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re := fun k ↦ by
        have hler_a := leray3DEps_epsInner_eq hε0.ne' k
          (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua j k) (fun j ↦ ud j k) (hud_div k)
        have hler_w := leray3DEps_epsInner_eq hε0.ne' k
          (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw j k) (fun j ↦ ud j k) (hud_div k)
        have hsub_lhs : (∑ i : Fin 3, epsCompWeight ε i *
              (bd u i k * starRingEnd ℂ (ud i k)).re) =
            (∑ i : Fin 3, epsCompWeight ε i *
              (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε ua i k * starRingEnd ℂ (ud i k)).re) -
            (∑ i : Fin 3, epsCompWeight ε i *
              (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε uw i k * starRingEnd ℂ (ud i k)).re) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [bd, ua, uw]; rw [hbeq i k, sub_mul, Complex.sub_re]; ring
        have hsub_rhs : (∑ i : Fin 3, epsCompWeight ε i *
              ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
                anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re) =
            (∑ i : Fin 3, epsCompWeight ε i *
              (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k * starRingEnd ℂ (ud i k)).re) -
            (∑ i : Fin 3, epsCompWeight ε i *
              (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k * starRingEnd ℂ (ud i k)).re) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_mul, Complex.sub_re]; ring
        have hre_a := congrArg Complex.re hler_a
        have hre_w := congrArg Complex.re hler_w
        simp only [Complex.re_sum, mul_assoc, Complex.re_ofReal_mul] at hre_a hre_w
        rw [hsub_lhs, hsub_rhs]
        exact congrArg₂ (· - ·) hre_a hre_w
      have hswap : (∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, (bd u i k * starRingEnd ℂ (ud i k)).re) =
          ∑' k : Mode3, ∑ i : Fin 3, epsCompWeight ε i *
            ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
              anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re := by
        have h1 : (∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, (bd u i k * starRingEnd ℂ (ud i k)).re) =
            ∑' k : Mode3, ∑ i : Fin 3,
              epsCompWeight ε i * (bd u i k * starRingEnd ℂ (ud i k)).re := by
          simp_rw [← tsum_mul_left]
          exact (Summable.tsum_finsetSum fun i _ ↦ (hre_sum i).mul_left _).symm
        rw [h1]
        exact tsum_congr hstrip_k
      have hua2_h : ∀ j : Fin 2,
          Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖anisoHoriz ua j k‖ ^ 2 := fun j ↦ by
          fin_cases j
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using hua2 0
          · simpa only [Fin.mk_one, anisoHoriz_one] using hua2 1
      have hua_l2_h : ∀ j : Fin 2, Summable fun k ↦ ‖anisoHoriz ua j k‖ ^ 2 := fun j ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using hua_l2 0
        · simpa only [Fin.mk_one, anisoHoriz_one] using hua_l2 1
      have huw_l2_h : ∀ j : Fin 2, Summable fun k ↦ ‖anisoHoriz uw j k‖ ^ 2 := fun j ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using huw_l2 0
        · simpa only [Fin.mk_one, anisoHoriz_one] using huw_l2 1
      have hud_l2_h : ∀ j : Fin 2, Summable fun k ↦ ‖anisoHoriz ud j k‖ ^ 2 := fun j ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using hud_l2 0
        · simpa only [Fin.mk_one, anisoHoriz_one] using hud_l2 1
      -- Bilinear convection split: `conv(ua, ua) - conv(uw, uw) = conv(ua, ud) + conv(ud, uw)`
      have hconv_diff : ∀ i : Fin 3, ∀ k : Mode3,
          convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ua i) k -
            convect3DCoeff L₁ L₂ h (anisoHoriz uw) (uw 2) (uw i) k =
          convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k +
            convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k := fun i k ↦ by
        have hua_eq_sum : ua i = uw i + ud i := by ext m; dsimp only [ud, d, Pi.add_apply]; ring
        have huh_eq_sum : anisoHoriz ua = anisoHoriz uw + anisoHoriz ud := by
          ext j m; fin_cases j
          · change anisoHoriz ua 0 m = anisoHoriz uw 0 m + anisoHoriz ud 0 m
            simp only [anisoHoriz_zero, ud, d, ua, uw]; ring
          · change anisoHoriz ua 1 m = anisoHoriz uw 1 m + anisoHoriz ud 1 m
            simp only [anisoHoriz_one, ud, d, ua, uw]; ring
        have hu3_eq_sum : ua 2 = uw 2 + ud 2 := by ext m; dsimp only [ud, d, Pi.add_apply]; ring
        have h1 : convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ua i) k =
            convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (uw i) k +
              convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k := by
          conv_lhs => rw [hua_eq_sum]
          exact convect3DCoeff_add_right hua_l2_h (hua_l2 2) (huw_h1 i) (hud_h1 i) k
        have h2 : convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (uw i) k =
            convect3DCoeff L₁ L₂ h (anisoHoriz uw) (uw 2) (uw i) k +
              convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k := by
          conv_lhs => rw [huh_eq_sum, hu3_eq_sum]
          exact convect3DCoeff_add_vel huw_l2_h hud_l2_h (huw_l2 2) (hud_l2 2) (huw_h1 i) k
        rw [h1, h2]; ring
      -- Summability of each term in `anisoRawTerm ua - anisoRawTerm uw` paired with `conj(ud)`
      have hc1_sum : ∀ i : Fin 3, Summable fun k : Mode3 ↦
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k‖ ^ 2 := fun i ↦
        (convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh hua2_h (hua2 2) (hud_h1 i)).1
      have hc2_bound : ∀ i : Fin 3,
          (Summable fun k : Mode3 ↦
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ ^ 2) ∧
          (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ ^ 2) ≤
            3 * S * ((∑' k, ‖ud 0 k‖ ^ 2) + (∑' k, ‖ud 1 k‖ ^ 2) + (∑' k, ‖ud 2 k‖ ^ 2)) *
              (∑' k, modeWeight L₁ L₂ h 3 k * ‖uw i k‖ ^ 2) := fun i ↦ by
        simpa only [anisoHoriz_zero, anisoHoriz_one] using
          convect3DCoeff_l2_bound_grad_h2 hL₁ hL₂ hh hud_l2_h (hud_l2 2) (huw3 i)
      have hc1_re_sum : ∀ i : Fin 3, Summable fun k : Mode3 ↦
          (convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k * starRingEnd ℂ (ud i k)).re :=
        fun i ↦ Summable.of_norm_bounded ((hc1_sum i).add (hud_l2 i)) fun k ↦ by
          rw [Real.norm_eq_abs]
          calc |(convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
                  starRingEnd ℂ (ud i k)).re|
              ≤ ‖convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
                  starRingEnd ℂ (ud i k)‖ := Complex.abs_re_le_norm _
            _ = ‖convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k‖ * ‖ud i k‖ := by
                rw [norm_mul, RCLike.norm_conj]
            _ ≤ _ := by
                have hq := sq_nonneg
                  (‖convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k‖ - ‖ud i k‖)
                nlinarith only [hq]
      have hc2_re_sum : ∀ i : Fin 3, Summable fun k : Mode3 ↦
          (convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k * starRingEnd ℂ (ud i k)).re :=
        fun i ↦ Summable.of_norm_bounded ((hc2_bound i).1.add (hud_l2 i)) fun k ↦ by
          rw [Real.norm_eq_abs]
          calc |(convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                  starRingEnd ℂ (ud i k)).re|
              ≤ ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                  starRingEnd ℂ (ud i k)‖ := Complex.abs_re_le_norm _
            _ = ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ * ‖ud i k‖ := by
                rw [norm_mul, RCLike.norm_conj]
            _ ≤ _ := by
                have hq := sq_nonneg
                  (‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ - ‖ud i k‖)
                nlinarith only [hq]
      -- Pointwise bound at mode `k`: viscosity ≤ 0, Coriolis = 0
      have hmode_le : ∀ k : Mode3,
          (∑ i : Fin 3, epsCompWeight ε i *
            ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
              anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re) ≤
          ∑ i : Fin 3, epsCompWeight ε i *
            (-(convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
                starRingEnd ℂ (ud i k)).re -
              (convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                starRingEnd ℂ (ud i k)).re) := fun k ↦ by
        have hcor_sub : ∀ i : Fin 3,
            coriolis3DCoeff γ ua i k - coriolis3DCoeff γ uw i k = coriolis3DCoeff γ ud i k := by
          intro i
          fin_cases i
          · change coriolis3DCoeff γ ua 0 k - coriolis3DCoeff γ uw 0 k = coriolis3DCoeff γ ud 0 k
            simp only [coriolis3DCoeff_zero, ud, d, ua, uw]; ring
          · change coriolis3DCoeff γ ua 1 k - coriolis3DCoeff γ uw 1 k = coriolis3DCoeff γ ud 1 k
            simp only [coriolis3DCoeff_one, ud, d, ua, uw]; ring
          · change coriolis3DCoeff γ ua 2 k - coriolis3DCoeff γ uw 2 k = coriolis3DCoeff γ ud 2 k
            simp only [coriolis3DCoeff_two, sub_zero]
        have hraw_eq : ∀ i : Fin 3,
            ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
              anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re =
            -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖ud i k‖ ^ 2) -
              (coriolis3DCoeff γ ud i k * starRingEnd ℂ (ud i k)).re -
              (convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
                starRingEnd ℂ (ud i k)).re -
              (convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                starRingEnd ℂ (ud i k)).re := fun i ↦ by
          have hd_raw : anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
              anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k =
              -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * ud i k - coriolis3DCoeff γ ud i k -
              convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k -
              convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k := by
            simp only [anisoRawTerm_apply]
            have hc := hconv_diff i k
            have hcr := hcor_sub i
            dsimp only [ud, d, ua, uw] at hc hcr ⊢
            linear_combination -hcr - hc
          rw [hd_raw]
          simp only [sub_mul, Complex.sub_re]
          have hv : (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * ud i k *
              starRingEnd ℂ (ud i k)).re =
              -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖ud i k‖ ^ 2) := by
            rw [mul_assoc, Complex.mul_conj', neg_mul, Complex.neg_re, ← Complex.ofReal_pow,
              ← Complex.ofReal_mul, Complex.ofReal_re]
          rw [hv]
        have hcor_zero := coriolis3DCoeff_epsInner_re_eq_zero γ ε ud k
        have hsum_eq : (∑ i : Fin 3, epsCompWeight ε i *
              ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
                anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re) =
            -(∑ i : Fin 3, epsCompWeight ε i *
              (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖ud i k‖ ^ 2)) -
            (∑ i : Fin 3, epsCompWeight ε i *
              (coriolis3DCoeff γ ud i k * starRingEnd ℂ (ud i k)).re) +
            ∑ i : Fin 3, epsCompWeight ε i *
              (-(convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
                  starRingEnd ℂ (ud i k)).re -
                (convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                  starRingEnd ℂ (ud i k)).re) := by
          simp_rw [hraw_eq, Fin.sum_univ_three]; ring
        rw [hsum_eq, hcor_zero]
        have hvisc_nn : 0 ≤ ∑ i : Fin 3, epsCompWeight ε i *
            (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖ud i k‖ ^ 2) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
            (mul_nonneg (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k) (sq_nonneg _))
        linarith only [hvisc_nn]
      have htsum_lhs_sum : Summable fun k : Mode3 ↦
          ∑ i : Fin 3, epsCompWeight ε i *
            ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
              anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re := by
        have heq_fn : (fun k : Mode3 ↦ ∑ i : Fin 3, epsCompWeight ε i *
              ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h ua i k -
                anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uw i k) * starRingEnd ℂ (ud i k)).re) =
            fun k : Mode3 ↦ ∑ i : Fin 3, epsCompWeight ε i *
              (bd u i k * starRingEnd ℂ (ud i k)).re := funext fun k ↦ (hstrip_k k).symm
        rw [heq_fn]
        exact summable_sum fun i _ ↦ (hre_sum i).mul_left _
      have htsum_rhs_sum : Summable fun k : Mode3 ↦ ∑ i : Fin 3, epsCompWeight ε i *
          (-(convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
              starRingEnd ℂ (ud i k)).re -
            (convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
              starRingEnd ℂ (ud i k)).re) :=
        summable_sum fun i _ ↦ (((hc1_re_sum i).neg).sub (hc2_re_sum i)).mul_left _
      have hstep1 : (∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, (bd u i k * starRingEnd ℂ (ud i k)).re) ≤
          ∑ i : Fin 3, epsCompWeight ε i *
            (-(∑' k : Mode3, (convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
                starRingEnd ℂ (ud i k)).re) -
              (∑' k : Mode3, (convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                starRingEnd ℂ (ud i k)).re)) := by
        rw [hswap]
        refine (htsum_lhs_sum.tsum_le_tsum hmode_le htsum_rhs_sum).trans_eq ?_
        rw [Summable.tsum_finsetSum fun i _ ↦ (((hc1_re_sum i).neg).sub (hc2_re_sum i)).mul_left _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tsum_mul_left, (hc1_re_sum i).neg.tsum_sub (hc2_re_sum i), tsum_neg]
      -- Skew-symmetry kills `convect(ua, ud)`
      have hskew : ∀ i : Fin 3,
          (∑' k : Mode3, (convect3DCoeff L₁ L₂ h (anisoHoriz ua) (ua 2) (ud i) k *
            starRingEnd ℂ (ud i k)).re) = 0 := fun i ↦
        tsum_convect3DCoeff_re_mul_conj_eq_zero
          (fun j k ↦ by
            fin_cases j
            · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha'_herm (p + u) (hpτ_mem hu) 0 k
            · simpa only [Fin.mk_one, anisoHoriz_one] using ha'_herm (p + u) (hpτ_mem hu) 1 k)
          (fun k ↦ ha'_herm (p + u) (hpτ_mem hu) 2 k)
          (by simpa only [anisoHoriz_zero, anisoHoriz_one] using ha'_div (p + u) (hpτ_mem hu))
          (fun j ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hua2_h j))
          (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hua2 2))
          (hud_l2 i) (hud_h1 i)
      -- Bound `-2 * ∑ i, eps_i * Re⟨convect(ud, uw_i), ud_i⟩` via `λ = 1 + H3_i`
      have hsum_ud_le : (∑' k : Mode3, ‖ud 0 k‖ ^ 2) + (∑' k : Mode3, ‖ud 1 k‖ ^ 2) +
          (∑' k : Mode3, ‖ud 2 k‖ ^ 2) ≤ (ε ^ 2)⁻¹ * y u := by
        have h1 : ε ^ 2 * ((∑' k, ‖ud 0 k‖ ^ 2) + (∑' k, ‖ud 1 k‖ ^ 2) +
            (∑' k, ‖ud 2 k‖ ^ 2)) ≤ y u := by
          dsimp only [y, ud]
          rw [Fin.sum_univ_three]
          have h0 := mul_le_mul_of_nonneg_right (heps_lb 0)
            (show (0 : ℝ) ≤ ∑' k : Mode3, ‖d u 0 k‖ ^ 2 from tsum_nonneg fun _ ↦ sq_nonneg _)
          have h1' := mul_le_mul_of_nonneg_right (heps_lb 1)
            (show (0 : ℝ) ≤ ∑' k : Mode3, ‖d u 1 k‖ ^ 2 from tsum_nonneg fun _ ↦ sq_nonneg _)
          have h2' := mul_le_mul_of_nonneg_right (heps_lb 2)
            (show (0 : ℝ) ≤ ∑' k : Mode3, ‖d u 2 k‖ ^ 2 from tsum_nonneg fun _ ↦ sq_nonneg _)
          linarith only [h0, h1', h2']
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))
        rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h2
      have hcomp_bound : ∀ i : Fin 3,
          2 * (epsCompWeight ε i *
            -(∑' k : Mode3, (convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
              starRingEnd ℂ (ud i k)).re)) ≤
          (3 * S * (ε ^ 2)⁻¹ + 1 +
            ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uw i k‖ ^ 2) * y u := fun i ↦ by
        let H3i : ℝ := ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uw i k‖ ^ 2
        have hH3i_nn : 0 ≤ H3i :=
          tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
        have h1H : 0 < 1 + H3i := by linarith only [hH3i_nn]
        have hpt_am : ∀ k : Mode3,
            2 * (-(convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
              starRingEnd ℂ (ud i k)).re) ≤
            (1 + H3i)⁻¹ * ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ ^ 2 +
              (1 + H3i) * ‖ud i k‖ ^ 2 := fun k ↦ by
          have habs : -(convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
              starRingEnd ℂ (ud i k)).re ≤
              ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ * ‖ud i k‖ := by
            calc -(convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                    starRingEnd ℂ (ud i k)).re
                ≤ |(convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                    starRingEnd ℂ (ud i k)).re| := neg_le_abs _
              _ ≤ ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
                    starRingEnd ℂ (ud i k)‖ := Complex.abs_re_le_norm _
              _ = ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ * ‖ud i k‖ := by
                  rw [norm_mul, RCLike.norm_conj]
          have h2 : 2 * (-(convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
              starRingEnd ℂ (ud i k)).re) ≤
              2 * ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ * ‖ud i k‖ := by
            linarith only [habs]
          exact h2.trans (aniso_am_gm_inv_one_add hH3i_nn)
        have hsum_l : Summable fun k : Mode3 ↦ 2 *
            (-(convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k *
              starRingEnd ℂ (ud i k)).re) := ((hc2_re_sum i).neg).mul_left 2
        have hsum_r : Summable fun k : Mode3 ↦
            (1 + H3i)⁻¹ * ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ ^ 2 +
              (1 + H3i) * ‖ud i k‖ ^ 2 :=
          ((hc2_bound i).1.mul_left _).add ((hud_l2 i).mul_left _)
        have htsum_am := hsum_l.tsum_le_tsum hpt_am hsum_r
        rw [tsum_mul_left, tsum_neg,
          ((hc2_bound i).1.mul_left _).tsum_add ((hud_l2 i).mul_left _),
          tsum_mul_left, tsum_mul_left] at htsum_am
        have hterm1 : (1 + H3i)⁻¹ *
            (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ ^ 2) ≤
            3 * S * (ε ^ 2)⁻¹ * y u := by
          have hfrac : (1 + H3i)⁻¹ * H3i ≤ 1 := by
            rw [inv_mul_le_iff₀ h1H]; linarith only [hH3i_nn]
          have hc2 := (hc2_bound i).2
          have hy_nn : 0 ≤ y u := Finset.sum_nonneg fun j _ ↦
            mul_nonneg (epsCompWeight_nonneg ε j) (tsum_nonneg fun _ ↦ sq_nonneg _)
          have hstep_a : (1 + H3i)⁻¹ *
              (∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ ^ 2) ≤
              ((1 + H3i)⁻¹ * H3i) * (3 * S *
                ((∑' k, ‖ud 0 k‖ ^ 2) + (∑' k, ‖ud 1 k‖ ^ 2) + (∑' k, ‖ud 2 k‖ ^ 2))) := by
            have hmul := mul_le_mul_of_nonneg_left hc2 (inv_nonneg.mpr h1H.le)
            linarith only [hmul]
          have hstep_b : ((1 + H3i)⁻¹ * H3i) * (3 * S *
                ((∑' k, ‖ud 0 k‖ ^ 2) + (∑' k, ‖ud 1 k‖ ^ 2) + (∑' k, ‖ud 2 k‖ ^ 2))) ≤
              1 * (3 * S * ((ε ^ 2)⁻¹ * y u)) :=
            mul_le_mul hfrac (mul_le_mul_of_nonneg_left hsum_ud_le (by positivity))
              (mul_nonneg (by positivity)
                (add_nonneg (add_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)
                  (tsum_nonneg fun _ ↦ sq_nonneg _)) (tsum_nonneg fun _ ↦ sq_nonneg _)))
              zero_le_one
          exact hstep_a.trans (by linarith only [hstep_b])
        have hterm2 : epsCompWeight ε i * ((1 + H3i) * ∑' k : Mode3, ‖ud i k‖ ^ 2) ≤
            (1 + H3i) * y u := by
          have hsingle : epsCompWeight ε i * ∑' k : Mode3, ‖ud i k‖ ^ 2 ≤ y u :=
            Finset.single_le_sum
              (f := fun j ↦ epsCompWeight ε j * ∑' k : Mode3, ‖d u j k‖ ^ 2)
              (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
                (tsum_nonneg fun _ ↦ sq_nonneg _)) (Finset.mem_univ i)
          have hmul := mul_le_mul_of_nonneg_left hsingle h1H.le
          linarith only [hmul]
        have hmul_eps := mul_le_mul_of_nonneg_left htsum_am (epsCompWeight_nonneg ε i)
        have hterm1_eps : epsCompWeight ε i * ((1 + H3i)⁻¹ *
            ∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz ud) (ud 2) (uw i) k‖ ^ 2) ≤
            3 * S * (ε ^ 2)⁻¹ * y u := by
          have hy_nn : 0 ≤ y u := Finset.sum_nonneg fun j _ ↦
            mul_nonneg (epsCompWeight_nonneg ε j) (tsum_nonneg fun _ ↦ sq_nonneg _)
          exact (mul_le_mul_of_nonneg_left hterm1 (epsCompWeight_nonneg ε i)).trans
            (mul_le_of_le_one_left (by positivity) (heps_ub i))
        linarith only [hmul_eps, hterm1_eps, hterm2]
      have hstep2 : 2 * (∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, (bd u i k * starRingEnd ℂ (ud i k)).re) ≤
          ∑ i : Fin 3, (3 * S * (ε ^ 2)⁻¹ + 1 +
            ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uw i k‖ ^ 2) * y u := by
        have h1 := mul_le_mul_of_nonneg_left hstep1 zero_le_two
        conv_rhs at h1 => rw [Finset.mul_sum]
        refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [hskew i, neg_zero, zero_sub]
        exact hcomp_bound i
      refine hstep2.trans_eq ?_
      rw [← Finset.sum_mul, Fin.sum_univ_three]
      dsimp only [aG, h3w, uw]
      rw [Fin.sum_univ_three]
      ring
    -- Integral inequality for `y` and Grönwall
    have hint_comp_Icc : ∀ i : Fin 3, IntegrableOn
        (fun u ↦ epsCompWeight ε i * ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re)
        (Icc 0 L) volume := fun i ↦ by
      have hmeas : AEStronglyMeasurable
          (fun u ↦ ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re)
          (volume.restrict (Icc 0 L)) := by
        refine aestronglyMeasurable_tsum_of_modeBox (fun k ↦ ?_) ?_
        · have hd_cont : ContinuousOn (fun u ↦ d u i k) (Icc 0 L) :=
            continuousOn_of_eq_add_integral (hbd_int i k) (hd_eq i k)
          exact Complex.reCLM.continuous.comp_aestronglyMeasurable
            ((hbd_int i k).aestronglyMeasurable.mul
              ((Complex.conjCLE.continuous.comp_continuousOn hd_cont).aestronglyMeasurable
                measurableSet_Icc))
        · filter_upwards [ae_restrict_mem measurableSet_Icc, hbd_l2_ae i] with u hu hbd
          refine Summable.of_norm_bounded (hbd.1.add (hd_l2 u hu i).1) fun k ↦ ?_
          rw [Real.norm_eq_abs]
          calc |(bd u i k * starRingEnd ℂ (d u i k)).re|
              ≤ ‖bd u i k * starRingEnd ℂ (d u i k)‖ := Complex.abs_re_le_norm _
            _ = ‖bd u i k‖ * ‖d u i k‖ := by rw [norm_mul, RCLike.norm_conj]
            _ ≤ _ := by nlinarith only [sq_nonneg (‖bd u i k‖ - ‖d u i k‖)]
      have hint_Icc : IntegrableOn
          (fun u ↦ ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re)
          (Icc 0 L) volume := by
        refine Integrable.mono'
          (integrableOn_const (C := 2 * (C_a + C_w) + 2 * (Ba + Bw))
            (hs := measure_Icc_lt_top.ne)) hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hbd_l2_ae i] with u hu hbd
        have hle_k : ∀ k : Mode3, |(bd u i k * starRingEnd ℂ (d u i k)).re| ≤
            ‖bd u i k‖ ^ 2 + ‖d u i k‖ ^ 2 := fun k ↦ by
          calc |(bd u i k * starRingEnd ℂ (d u i k)).re|
              ≤ ‖bd u i k * starRingEnd ℂ (d u i k)‖ := Complex.abs_re_le_norm _
            _ = ‖bd u i k‖ * ‖d u i k‖ := by rw [norm_mul, RCLike.norm_conj]
            _ ≤ _ := by nlinarith only [sq_nonneg (‖bd u i k‖ - ‖d u i k‖)]
        have hdom := hbd.1.add (hd_l2 u hu i).1
        have habs_s := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle_k hdom
        have habs_s_norm : Summable fun k : Mode3 ↦ ‖(bd u i k * starRingEnd ℂ (d u i k)).re‖ := by
          simpa only [Real.norm_eq_abs] using habs_s
        rw [Real.norm_eq_abs]
        calc |∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re|
            ≤ ∑' k : Mode3, |(bd u i k * starRingEnd ℂ (d u i k)).re| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_s_norm
          _ ≤ ∑' k : Mode3, (‖bd u i k‖ ^ 2 + ‖d u i k‖ ^ 2) :=
              habs_s.tsum_le_tsum hle_k hdom
          _ = (∑' k : Mode3, ‖bd u i k‖ ^ 2) + ∑' k : Mode3, ‖d u i k‖ ^ 2 :=
              hbd.1.tsum_add (hd_l2 u hu i).1
          _ ≤ 2 * (C_a + C_w) + 2 * (Ba + Bw) := add_le_add hbd.2 (hd_l2 u hu i).2
      exact hint_Icc.const_mul (epsCompWeight ε i)
    have hineq : ∀ τ ∈ Icc 0 L, y τ + (∫ u in Ioo 0 τ, (0 : ℝ)) ≤
        y 0 + (∫ u in Ioo 0 τ, (0 : ℝ)) + ∫ u in Ioo 0 τ, aG u * y u := by
      intro τ hτ
      simp only [integral_zero, add_zero]
      have hsub_t : Ioo 0 τ ⊆ Icc 0 L := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)
      have hsum_id : y τ - y 0 = 2 * ∫ u in Ioo 0 τ,
          ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re := by
        have hsub : y τ - y 0 = ∑ i : Fin 3, epsCompWeight ε i *
            ((∑' k : Mode3, ‖d τ i k‖ ^ 2) - (∑' k : Mode3, ‖d 0 i k‖ ^ 2)) := by
          dsimp only [y]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsub]
        have hsum_int : (∑ i : Fin 3, epsCompWeight ε i *
              (2 * ∫ u in Ioo 0 τ, ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re)) =
            2 * ∫ u in Ioo 0 τ, ∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re := by
          rw [integral_finsetSum _ fun i _ ↦ (hint_comp_Icc i).mono_set hsub_t, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul]; ring
        rw [← hsum_int]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [(hcomp_id i).2 τ hτ]
      have hpt_t := ae_mono (Measure.restrict_mono hsub_t le_rfl) hpt_ae
      have hlhs_int : IntegrableOn (fun u ↦ 2 * ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, (bd u i k * starRingEnd ℂ (d u i k)).re) (Ioo 0 τ) volume :=
        (integrable_finsetSum _ fun i _ ↦ (hint_comp_Icc i).mono_set hsub_t).const_mul 2
      have hmono := integral_mono_ae hlhs_int (hay_int.mono_set hsub_t) hpt_t
      rw [integral_const_mul] at hmono
      linarith only [hsum_id, hmono]
    have hgron := gronwall_integral_with_dissipation (y := y) (d := fun _ ↦ 0) (a := aG)
      (b := fun _ ↦ 0) (T := L) (M := 6 * (Ba + Bw))
      hy_bdd (fun _ _ ↦ le_rfl) haG_nn (fun _ _ ↦ le_rfl)
      haG_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) hay_int hineq L ⟨hL_nn, le_rfl⟩
    simp only [integral_zero, add_zero] at hgron
    have hyL : y L = Ediff q := by
      dsimp only [y, Ediff, d, L]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; apply tsum_congr; intro k
      have h1 : p + (q - p) = q := by ring
      have h2 : p - r + (q - p) = q - r := by ring
      rw [h1, h2]
    have hy0 : y 0 = Ediff p := by
      dsimp only [y, Ediff, d]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; apply tsum_congr; intro k
      rw [add_zero, add_zero]
    have hexp_le : (∫ u in Ioo 0 L, aG u) ≤ ∫ u in Icc 0 (s - r), h3w u := by
      have hsh : (∫ u in Ioo 0 L, aG u) = ∫ u in Ioc (p - r) (q - r), h3w u := by
        dsimp only [aG]
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL_nn,
          intervalIntegral.integral_comp_add_left h3w (p - r), add_zero]
        have heq : p - r + L = q - r := by dsimp only [L]; ring
        rw [heq, intervalIntegral.integral_of_le (by linarith)]
      rw [hsh]
      exact setIntegral_mono_set hh3w_int (ae_of_all _ hh3w_nn)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))).eventuallySubset
    rw [hyL, hy0] at hgron
    have hy0_nn : 0 ≤ Ediff p := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (epsCompWeight_nonneg ε i) (tsum_nonneg fun _ ↦ sq_nonneg _)
    exact hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hy0_nn)
  -- Let `p → r⁺` to conclude `Ediff q = 0` for every `q ∈ Ioo r s`
  have hEdiff_zero : ∀ q ∈ Ioo r s, Ediff q = 0 := by
    intro q hq
    have hEdiff_tendsto : Tendsto Ediff (𝓝[Ioo r q] r) (𝓝 0) := by
      have h0_sum : (∑ i : Fin 3, epsCompWeight ε i * (0 : ℝ)) = 0 := by simp
      have hcomp_lim : ∀ i : Fin 3,
          Tendsto (fun p ↦ ∑' k : Mode3, ‖a' p i k - w (p - r) i k‖ ^ 2)
            (𝓝[Ioo r q] r) (𝓝 0) := fun i ↦ by
        have h1 : Tendsto (fun p ↦ ∑' k : Mode3, ‖a' p i k - a' r i k‖ ^ 2)
            (𝓝[Ioo r q] r) (𝓝 0) :=
          (ha'_l2_cont r ⟨hr0, hrs.le.trans hsT⟩ i).mono_left
            (nhdsWithin_mono r fun p hp ↦ ⟨hr0.trans hp.1.le, hp.2.le.trans (hq.2.le.trans hsT)⟩)
        have h2_raw := anisoLocalSol_l2_tendsto_zero hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hw
          ⟨le_rfl, sub_nonneg.mpr hrs.le⟩ i
        have hsub_map : Tendsto (fun p : ℝ ↦ p - r) (𝓝[Ioo r q] r) (𝓝[Icc 0 (s - r)] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa only [sub_self] using
              ((continuous_sub_right r).continuousAt (x := r)).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with p hp
            exact ⟨sub_nonneg.mpr hp.1.le, by linarith [hp.2, hq.2]⟩
        have h2 : Tendsto (fun p ↦ ∑' k : Mode3, ‖w (p - r) i k - w 0 i k‖ ^ 2)
            (𝓝[Ioo r q] r) (𝓝 0) := h2_raw.comp hsub_map
        have hub_lim : Tendsto (fun p ↦ 2 * ((∑' k : Mode3, ‖a' p i k - a' r i k‖ ^ 2) +
            ∑' k : Mode3, ‖w (p - r) i k - w 0 i k‖ ^ 2)) (𝓝[Ioo r q] r) (𝓝 0) := by
          simpa only [add_zero, mul_zero] using (h1.add h2).const_mul 2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
          (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp_mem : p ∈ Icc 0 T := ⟨hr0.trans hp.1.le, hp.2.le.trans (hq.2.le.trans hsT)⟩
        have hpr_mem : p - r ∈ Icc 0 (s - r) := ⟨sub_nonneg.mpr hp.1.le, by linarith [hp.2, hq.2]⟩
        have h1s : Summable fun k : Mode3 ↦ ‖a' p i k - a' r i k‖ ^ 2 := by
          have ha_l2 : ∀ t ∈ Icc 0 T, Summable fun k : Mode3 ↦ ‖a' t i k‖ ^ 2 := fun t ht ↦
            Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
              (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (by
                rw [modeWeight_def]
                nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]))
              (ha'_h2 t ht i)
          refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
            (((ha_l2 p hp_mem).add (ha_l2 r ⟨hr0, hrs.le.trans hsT⟩)).mul_left 2)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a' p i k) (a' r i k)) 2
          nlinarith only [hsq, sq_nonneg (‖a' p i k‖ - ‖a' r i k‖)]
        have h2s : Summable fun k : Mode3 ↦ ‖w (p - r) i k - w 0 i k‖ ^ 2 := by
          have hw_l2 : ∀ t ∈ Icc 0 (s - r), Summable fun k : Mode3 ↦ ‖w t i k‖ ^ 2 := fun t ht ↦
            Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
              (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (by
                rw [modeWeight_def]
                nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]))
              (hw.h2 t ht i)
          refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
            (((hw_l2 (p - r) hpr_mem).add (hw_l2 0 ⟨le_rfl, sub_nonneg.mpr hrs.le⟩)).mul_left 2)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (w (p - r) i k) (w 0 i k)) 2
          nlinarith only [hsq, sq_nonneg (‖w (p - r) i k‖ - ‖w 0 i k‖)]
        have hpt : ∀ k : Mode3, ‖a' p i k - w (p - r) i k‖ ^ 2 ≤
            2 * (‖a' p i k - a' r i k‖ ^ 2 + ‖w (p - r) i k - w 0 i k‖ ^ 2) := fun k ↦ by
          have htri : ‖a' p i k - w (p - r) i k‖ ≤
              ‖a' p i k - a' r i k‖ + ‖w (p - r) i k - w 0 i k‖ := by
            have heq : a' p i k - w (p - r) i k =
                (a' p i k - a' r i k) - (w (p - r) i k - w 0 i k) := by
              rw [hw.init]; ring
            rw [heq]; exact norm_sub_le _ _
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith only [hsq, sq_nonneg (‖a' p i k - a' r i k‖ - ‖w (p - r) i k - w 0 i k‖)]
        have hdom := (h1s.add h2s).mul_left 2
        have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
        refine (hs.tsum_le_tsum hpt hdom).trans_eq ?_
        rw [tsum_mul_left, h1s.tsum_add h2s]
      rw [← h0_sum]
      exact tendsto_finsetSum _ fun i _ ↦ (hcomp_lim i).const_mul (epsCompWeight ε i)
    have hmul_lim : Tendsto (fun p ↦ Ediff p * C_exp) (𝓝[Ioo r q] r) (𝓝 0) := by
      simpa only [zero_mul] using hEdiff_tendsto.mul_const C_exp
    have hne : (𝓝[Ioo r q] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hq.1.ne]; exact ⟨le_rfl, hq.1.le⟩)
    have hle0 : Ediff q ≤ 0 := by
      refine ge_of_tendsto (hx := hne) hmul_lim ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact hstep hp.1 hp.2.le hq.2
    have hge0 : 0 ≤ Ediff q := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (epsCompWeight_nonneg ε i) (tsum_nonneg fun _ ↦ sq_nonneg _)
    exact le_antisymm hle0 hge0
  -- Deduce `a' t = w (t - r)` for `t ∈ Ioo r s`, then extend to `r` and `s`
  have hIoo : ∀ t ∈ Ioo r s, a' t = w (t - r) := fun t ht ↦ by
    have h0 := hEdiff_zero t ht
    ext i k
    have hterm_i : epsCompWeight ε i * ∑' m : Mode3, ‖a' t i m - w (t - r) i m‖ ^ 2 = 0 := by
      have hge := Finset.single_le_sum
        (f := fun j ↦ epsCompWeight ε j * ∑' m : Mode3, ‖a' t j m - w (t - r) j m‖ ^ 2)
        (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (tsum_nonneg fun _ ↦ sq_nonneg _))
        (Finset.mem_univ i)
      have hnn : 0 ≤ epsCompWeight ε i * ∑' m : Mode3, ‖a' t i m - w (t - r) i m‖ ^ 2 :=
        mul_nonneg (epsCompWeight_nonneg ε i) (tsum_nonneg fun _ ↦ sq_nonneg _)
      linarith only [h0, hge, hnn]
    have heps_pos : 0 < epsCompWeight ε i := lt_of_lt_of_le (sq_pos_of_pos hε0) (heps_lb i)
    have htsum0 : (∑' m : Mode3, ‖a' t i m - w (t - r) i m‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hterm_i).resolve_left heps_pos.ne'
    have hsumm : Summable fun m : Mode3 ↦ ‖a' t i m - w (t - r) i m‖ ^ 2 := by
      have ha_l2 : Summable fun m : Mode3 ↦ ‖a' t i m‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun m ↦ le_mul_of_one_le_left (sq_nonneg _) (by
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m]))
          (ha'_h2 t ⟨hr0.trans ht.1.le, ht.2.le.trans hsT⟩ i)
      have hw_l2 : Summable fun m : Mode3 ↦ ‖w (t - r) i m‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun m ↦ le_mul_of_one_le_left (sq_nonneg _) (by
            rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m]))
          (hw.h2 (t - r) ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩ i)
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
        ((ha_l2.add hw_l2).mul_left 2)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a' t i m) (w (t - r) i m)) 2
      nlinarith only [hsq, sq_nonneg (‖a' t i m‖ - ‖w (t - r) i m‖)]
    have hk0 : ‖a' t i k - w (t - r) i k‖ ^ 2 = 0 :=
      le_antisymm (htsum0 ▸ hsumm.le_tsum k fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk0))
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hrt
  · rw [sub_self, hw.init]
  · rcases ht.2.eq_or_lt with hts_eq | hts
    · rw [hts_eq]
      ext i k
      have ha_cont : ContinuousOn (fun τ ↦ a' τ i k) (Icc 0 T) :=
        continuousOn_of_eq_add_integral (hb'_int i k) fun τ hτ ↦ ha'_eq τ hτ i k
      have h1 : Tendsto (fun τ ↦ a' τ i k) (𝓝[Ioo r s] s) (𝓝 (a' s i k)) :=
        (ha_cont s ⟨hr0.trans hrs.le, hsT⟩).mono_left
          (nhdsWithin_mono s fun τ hτ ↦ ⟨hr0.trans hτ.1.le, hτ.2.le.trans hsT⟩)
      have hsub_map : Tendsto (fun τ : ℝ ↦ τ - r) (𝓝[Ioo r s] s) (𝓝[Icc 0 (s - r)] (s - r)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_sub_right r).continuousAt (x := s)).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact ⟨sub_nonneg.mpr hτ.1.le, sub_le_sub_right hτ.2.le r⟩
      have h2 : Tendsto (fun τ ↦ w (τ - r) i k) (𝓝[Ioo r s] s) (𝓝 (w (s - r) i k)) :=
        (hw.cont i k (s - r) ⟨sub_nonneg.mpr hrs.le, le_rfl⟩).tendsto.comp hsub_map
      have heq_ev : (fun τ ↦ a' τ i k) =ᶠ[𝓝[Ioo r s] s] fun τ ↦ w (τ - r) i k := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact congrFun (congrFun (hIoo τ hτ) i) k
      have hne : (𝓝[Ioo r s] s).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hrs.ne]; exact ⟨hrs.le, le_rfl⟩)
      exact tendsto_nhds_unique' hne h1 (h2.congr' heq_ev.symm)
    · exact hIoo t ⟨hrt, hts⟩


end AnisoComparison

end TauCeti.PDE

end
